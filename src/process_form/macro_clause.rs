//! Source-ordered macro checkpoint preparation and publication.

use cranelisp_types::{
    CallableArmDraft, CallableOrigin, CranelispError, Decl, ErrorLocation, FQTypeName, Life,
    MacroClauseDraft, ModuleFullPath, Realization, Scheme, Span, Symbol, TopLevel, Type, TypeName,
    Visibility, macro_clause_name,
};

pub(super) struct MacroClauseEnv<'a> {
    pub symbol_tables: &'a dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    pub module_aliases: &'a cranelisp_types::ModuleAliases,
    pub prelude_fallback: &'a cranelisp_typecheck::PreludeFallback,
    pub shared_state: Option<&'a crate::session_v4::SharedState>,
    /// The registration of the pool pass checking the macro, if one is.
    pub registration: Option<crate::scheduler::Registration>,
}

pub(super) enum MacroCheckpoint {
    Published,
    Gap(cranelisp_types::ResolutionGap),
    /// A member of the checkpoint's covered set has not yet published
    /// (`design/int/int.md` §7.6.4).
    AwaitMember(ModuleFullPath),
}

/// Compile and immediately publish one complete parent-plus-clause generation.
///
/// The publication records the attempt's macro-head modules and the clause
/// bodies' own lookup dependencies (`design/int/int.md` §7.6.2), and is
/// refused when it would close a module cycle (§6.11). It carries the
/// macro's `written_origin`, when its form was read from the module's file,
/// so the origin publishes with the macro and a gap records nothing
/// (`design/int/io-integration.md` §1.4).
pub(super) fn compile_macro_checkpoint(
    env: &MacroClauseEnv<'_>,
    module: &ModuleFullPath,
    info: &cranelisp_frontend::DefmacroInfo,
    macro_sexp: &cranelisp_types::Sexp,
    written_origin: Option<Span>,
    attempt: &super::AttemptFacts,
    order: Option<u64>,
) -> Result<MacroCheckpoint, CranelispError> {
    let span = macro_sexp.span();
    let shared = env.shared_state.ok_or_else(|| CranelispError::MacroError {
        message: format!(
            "macro checkpoint for '{}/{}' has no live publication owner",
            module, info.name
        ),
        location: ErrorLocation::from_span(span),
    })?;
    let clauses = build_clauses(info, span)?;
    let clause_names: Vec<_> = clauses.iter().map(|clause| clause.name.clone()).collect();
    // Generated clause keys are a typecheck-local ledger only. They make the
    // ordinary body checker reusable, then disappear before any publication,
    // cache write, search pass, or backend call.
    let mut clause_staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    // A checkpoint takes the module's next declaration order; a restore
    // (`design/int/s130-src-defects.md` §11.3) takes the prior's.
    let seq = order.unwrap_or_else(|| {
        env.symbol_tables
            .get(module)
            .map_or(0, |table| table.next_seq)
    });
    let visibility = if info.is_private {
        Visibility::Private
    } else {
        Visibility::Public
    };
    let abi = macro_clause_scheme();
    declare_clauses(&mut clause_staging, &clauses, &abi, seq)
        .map_err(|error| lifecycle_error(&info.name, span, error))?;
    let program: Vec<_> = clauses.into_iter().map(TopLevel::Defn).collect();

    let mut access = cranelisp_typecheck::SymbolTableAccess::cluster(
        env.symbol_tables,
        &mut clause_staging,
        module.clone(),
    );
    let checked = cranelisp_typecheck::check_forms(
        crate::worker::top_level_to_parsed_entries(&program),
        &mut access,
        env.symbol_tables,
        env.module_aliases,
        env.prelude_fallback,
    );
    drop(access);
    let checked = match checked {
        Ok(result) => result,
        Err(cranelisp_typecheck::CheckError::Gap(gap)) => return Ok(MacroCheckpoint::Gap(gap)),
        Err(error) => {
            let error = crate::worker::check_error_to_cranelisp_error(error);
            return Err(checkpoint_capacity(
                naming_the_macro(&info.name, error),
                span,
            ));
        }
    };
    refuse_own_definitions(env, &clause_staging, module, &info.name, &clause_names)?;
    #[cfg(test)]
    AT_CHECKED_CLAUSES.with(|hook| {
        if let Some(observe) = hook.borrow_mut().as_mut() {
            observe(&clause_staging);
        }
    });
    let clause_drafts = checked_clause_drafts(&clause_staging, info, &clause_names, &abi, span)?;
    let mut staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    retain_checked_instances(&clause_staging, &mut staging, span)?;
    staging
        .install_macro(
            info.name.clone(),
            info.docstring.clone(),
            seq,
            macro_sexp.clone(),
            clause_drafts,
            visibility,
        )
        .map_err(|error| lifecycle_error(&info.name, span, error))?;
    if let Some(origin) = written_origin {
        staging.record_written_origin(info.name.clone(), origin);
    }
    staging.next_seq = seq.saturating_add(1);
    // The clause bodies were checked in the scratch table, which is not
    // published, so their lookup dependencies move to the macro's table.
    let lookup_dependencies: std::collections::BTreeSet<ModuleFullPath> = clause_staging
        .lookup_dependencies()
        .chain(&attempt.macro_lookup_dependencies)
        .cloned()
        .collect();
    let planned = crate::worker::plan_staging_commit(
        env.symbol_tables,
        module,
        staging,
        shared,
        &crate::worker::PublicationCheck {
            lookup_dependencies: &lookup_dependencies,
            later_members: attempt.later_members(),
            working: &program,
            registration: env.registration,
        },
    )?;
    let mut prepared = match planned {
        Ok(prepared) => prepared,
        Err(crate::worker::UnpublishedMember(member)) => {
            return Ok(MacroCheckpoint::AwaitMember(member));
        }
    };
    prepared.unresolved_dispatch = checked.unresolved_dispatch;
    prepared.record_lookup_dependencies(&lookup_dependencies);
    let mut processed =
        crate::cluster::ProcessedCluster::from_parts(Vec::new(), Vec::new(), Vec::new());
    processed.set_prepared(prepared);
    crate::worker::compile_and_publish_processed_without_notify(
        &mut processed,
        shared,
        env.registration,
    )?;
    if let Some((published_module, names)) = processed.pending_codegen_notification.take() {
        for name in names {
            shared
                .scheduler
                .notify_inmem_codegen_complete(&published_module, &name);
        }
    }
    Ok(MacroCheckpoint::Published)
}

/// A clause's check error, prefixed with the macro it belongs to (§34).
fn naming_the_macro(name: &Symbol, error: CranelispError) -> CranelispError {
    match error {
        CranelispError::TypeError { message, location } => CranelispError::TypeError {
            message: format!("macro `{name}`: {message}"),
            location,
        },
        other => other,
    }
}

/// A definition of the macro's own module that a checked clause uses.
enum OwnUse {
    /// A function, constructor or field accessor, by its name.
    Name(Symbol),
    /// A type the module defines.
    Type(cranelisp_types::TypeName),
    /// An `impl` of the module, reached through a trait method: its trait,
    /// type and method.
    Impl(
        cranelisp_types::FQTraitName,
        cranelisp_types::FQTypeName,
        Symbol,
    ),
}

/// Refuse the macro when a checked clause uses a non-macro definition of its
/// own module while it expands (spec §9.3.4; `design/int/s130-src-defects.md`
/// §34): a global reference, a dispatched target, or a type of the module
/// anywhere in a node's type. An instance is judged by the template it was
/// minted from. A template's names are data here, so generated code passes.
fn refuse_own_definitions(
    env: &MacroClauseEnv<'_>,
    staging: &crate::code::SessionSymbolTable,
    module: &ModuleFullPath,
    name: &Symbol,
    clauses: &[Symbol],
) -> Result<(), CranelispError> {
    for clause in clauses {
        let Some(Life::Concrete {
            realization: Realization::Body { view, .. },
            ..
        }) = staging
            .get(clause.as_ref())
            .and_then(|b| b.callable())
            .map(|c| &c.arm.life)
        else {
            continue;
        };
        let own = OwnModule {
            env,
            staging,
            module,
        };
        if let Some((used, at)) = own.first_use(&view.body) {
            let (head, named) = match used {
                OwnUse::Name(symbol) => {
                    (format!("undefined variable: {symbol}"), symbol.to_string())
                }
                OwnUse::Type(type_name) => {
                    (format!("unknown type `{type_name}`"), type_name.to_string())
                }
                OwnUse::Impl(trait_name, impl_type, method) => (
                    format!("no impl of trait {trait_name} for type {impl_type}"),
                    method.to_string(),
                ),
            };
            return Err(CranelispError::TypeError {
                message: format!(
                    "macro `{name}`: {head} — macro expansion may not reference same-module \
                     non-macro definitions; define `{named}` in a dependency module (or import it)"
                ),
                location: ErrorLocation::from_span(at),
            });
        }
    }
    Ok(())
}

struct OwnModule<'a, 'e> {
    env: &'a MacroClauseEnv<'e>,
    staging: &'a crate::code::SessionSymbolTable,
    module: &'a ModuleFullPath,
}

impl OwnModule<'_, '_> {
    /// The first use of the module's own definitions in `expr`, in source
    /// order, with its place.
    fn first_use(&self, expr: &cranelisp_types::MonoExpr) -> Option<(OwnUse, Span)> {
        use cranelisp_types::{ApplyRef, MonoExpr as E, VarRef};
        let resolved = match expr {
            E::Var { resolved_call, .. } | E::Apply { resolved_call, .. } => {
                resolved_call.as_deref()
            }
            _ => None,
        };
        let method = match resolved {
            Some(cranelisp_types::ResolvedCall::TraitMethod {
                trait_name,
                method_name,
                impl_type,
                impl_module,
                ..
            }) if impl_module == self.module => Some(OwnUse::Impl(
                trait_name.clone(),
                impl_type.clone(),
                method_name.clone(),
            )),
            _ => None,
        };
        let named = match expr {
            E::Var {
                resolution: VarRef::Global(target),
                ..
            }
            | E::Apply {
                dispatch: ApplyRef::Dispatch(target),
                ..
            } => self.definition(target),
            E::ConstrADT { type_name, .. } if type_name.module == *self.module => {
                Some(OwnUse::Type(type_name.name.clone()))
            }
            _ => None,
        };
        if let Some(used) = method.or(named).or_else(|| self.own_type(expr.ty())) {
            return Some((used, expr.span()));
        }
        let children: Vec<&E> = match expr {
            E::Let { bindings, body, .. } | E::ParBind { bindings, body, .. } => bindings
                .iter()
                .map(|(_, value)| value)
                .chain([&**body])
                .collect(),
            E::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                vec![&**cond, &**then_branch, &**else_branch]
            }
            E::Lambda { body, .. } | E::Trace { body, .. } => vec![&**body],
            E::Apply { callee, args, .. } => [&**callee].into_iter().chain(args).collect(),
            E::Match {
                scrutinee, arms, ..
            } => [&**scrutinee]
                .into_iter()
                .chain(arms.iter().map(|arm| &arm.body))
                .collect(),
            E::VecLit { elements, .. } => elements.iter().collect(),
            E::LaunchContinue {
                launched,
                continuation,
                ..
            } => vec![&**launched, &**continuation],
            E::ConstrADT { fields, .. } => fields.iter().collect(),
            _ => Vec::new(),
        };
        children.into_iter().find_map(|child| self.first_use(child))
    }

    /// What a global `target` names, when it is a definition of the module:
    /// an instance counts by its template's module.
    fn definition(&self, target: &cranelisp_types::FQSymbol) -> Option<OwnUse> {
        if target.module != *self.module {
            return None;
        }
        let read = |binding: &cranelisp_types::Binding<_>| {
            binding
                .callable()
                .map(|c| (c.origin.clone(), template_of(&c.arm.life)))
        };
        let lookup = |symbol: &Symbol| {
            self.staging
                .get(symbol.as_ref())
                .and_then(read)
                .or_else(|| {
                    self.env
                        .symbol_tables
                        .get(self.module)
                        .and_then(|table| table.get(symbol.as_ref()).and_then(read))
                })
        };
        let Some((origin, template)) = lookup(&target.symbol) else {
            return Some(OwnUse::Name(target.symbol.clone()));
        };
        // An instance is the module's own only when its template is; what it
        // is, a trait method or a constructor, is its template's authored kind.
        let (origin, named) = match template {
            Some(template) if template.module != *self.module => return None,
            Some(template) => match origin {
                CallableOrigin::TraitMethod { .. } | CallableOrigin::Ctor { .. } => {
                    (origin, template.symbol)
                }
                _ => (
                    lookup(&template.symbol).map_or(origin, |(o, _)| o),
                    template.symbol,
                ),
            },
            None => (origin, target.symbol.clone()),
        };
        Some(match origin {
            CallableOrigin::TraitMethod {
                trait_name,
                impl_type,
                ..
            } => {
                let method = authored_method(&trait_name, &impl_type, &named);
                OwnUse::Impl(trait_name, impl_type, method)
            }
            CallableOrigin::Ctor { type_name, .. } => OwnUse::Type(type_name.name),
            _ => OwnUse::Name(named),
        })
    }

    fn own_type(&self, ty: &cranelisp_types::ConcreteType) -> Option<OwnUse> {
        use cranelisp_types::ConcreteType as T;
        match ty {
            T::ADT(name, _) if name.module == *self.module => Some(OwnUse::Type(name.name.clone())),
            T::ADT(_, args) => args.iter().find_map(|arg| self.own_type(arg)),
            T::Fn(params, result) => params
                .iter()
                .chain([&**result])
                .find_map(|part| self.own_type(part)),
            _ => None,
        }
    }
}

/// The method a trait-method entry implements, from its storage key
/// `Trait.method$Type$TraitModule` (typecheck's `mangle_trait_method`); the key
/// itself when it has another shape.
fn authored_method(
    trait_name: &cranelisp_types::FQTraitName,
    impl_type: &cranelisp_types::FQTypeName,
    key: &Symbol,
) -> Symbol {
    let head = format!("{}.", trait_name.name);
    let tail = format!("${impl_type}${}", trait_name.module);
    key.as_ref()
        .strip_prefix(&head)
        .and_then(|rest| rest.strip_suffix(&tail))
        .map_or_else(|| key.clone(), Symbol::from)
}

/// The template an instance was minted from.
fn template_of<C: cranelisp_types::CodeStore>(life: &Life<C>) -> Option<cranelisp_types::FQSymbol> {
    let Life::Concrete {
        minted_from: Some(link),
        ..
    } = life
    else {
        return None;
    };
    match &link.template {
        cranelisp_types::CallableTarget::Binding(target) => Some(target.clone()),
        cranelisp_types::CallableTarget::OverloadArm { owner, .. }
        | cranelisp_types::CallableTarget::MacroClause { owner, .. } => Some(owner.clone()),
        // A target this check does not know is judged as the module's own.
        _ => None,
    }
}

/// What withdrawing a plan did: the macros withdrawn, and the first
/// withdrawal that failed, whose macro stays as the turn left it.
pub(crate) struct WithdrawalOutcome {
    pub(crate) withdrawn: Vec<cranelisp_types::FQSymbol>,
    pub(crate) failure: Option<CranelispError>,
}

/// Withdraw the checkpoints of `plan`, in its order
/// (`design/int/s130-src-defects.md` §11.3): a macro that was absent is
/// retired, one that was bound is restored. Every withdrawal is attempted.
pub(crate) fn withdraw_checkpoints(
    ctx: &mut super::ModuleCompiler<'_>,
    plan: Vec<super::begin_split::Withdrawal>,
) -> WithdrawalOutcome {
    use super::begin_split::Withdrawal;
    let mut outcome = WithdrawalOutcome {
        withdrawn: Vec::new(),
        failure: None,
    };
    for withdrawal in plan {
        let name = withdrawal.name().clone();
        let withdrawn = match withdrawal {
            Withdrawal::Retire(name) => retire_macro(ctx, &name),
            Withdrawal::Restore(name, prior) => restore_macro(ctx, &name, *prior),
        };
        match withdrawn {
            Ok(()) => outcome.withdrawn.push(name),
            Err(error) => {
                outcome.failure.get_or_insert(error);
            }
        }
    }
    outcome
}

/// Retire `name`, a macro the turn published where none was bound: one
/// publication of an empty generation with an absent-key `ChangeAbi`. Its
/// slots become tombstones and its owners enter the retention pool before the
/// guard is released; its introspection entry is removed.
fn retire_macro(
    ctx: &mut super::ModuleCompiler<'_>,
    name: &cranelisp_types::FQSymbol,
) -> Result<(), CranelispError> {
    let shared = withdrawal_owner(ctx, name)?;
    let prepared = crate::worker::plan_retirement(
        ctx.symbol_tables,
        &name.module,
        name.symbol.clone(),
        shared,
    )?
    .map_err(|crate::worker::UnpublishedMember(member)| {
        withdrawal_error(name, &format!("module '{member}' has not published"))
    })?;
    let mut processed =
        crate::cluster::ProcessedCluster::from_parts(Vec::new(), Vec::new(), Vec::new());
    processed.set_prepared(prepared);
    crate::worker::compile_and_publish_processed_without_notify(
        &mut processed,
        shared,
        ctx.registration,
    )?;
    if let Some(introspection) = ctx.introspection {
        introspection.remove(name);
    }
    Ok(())
}

/// Restore `name` to `prior` by checkpointing the prior form again, with its
/// written origin and declaration order: the ordinary redefinition path, so
/// shared clause indices keep their slots. It passes neither the
/// generated-redefinition guard nor the introspection writer; the prior
/// introspection entry is reinstated from the record.
fn restore_macro(
    ctx: &mut super::ModuleCompiler<'_>,
    name: &cranelisp_types::FQSymbol,
    prior: super::begin_split::BoundMacro,
) -> Result<(), CranelispError> {
    let info = cranelisp_frontend::parse_defmacro(&prior.form)?;
    let empty = crate::scheduler::SourceContinuation::source(Vec::new());
    let attempt =
        super::ExpandedPrefix::resuming(&empty, ctx.scheduler.readiness_observation()).attempt;
    let env = MacroClauseEnv {
        symbol_tables: ctx.symbol_tables,
        module_aliases: ctx.module_aliases,
        prelude_fallback: ctx.prelude_fallback,
        shared_state: ctx.shared_state,
        registration: ctx.registration,
    };
    match compile_macro_checkpoint(
        &env,
        &name.module,
        &info,
        &prior.form,
        prior.written_origin,
        &attempt,
        Some(prior.seq),
    )
    // A restore's capacity refusal belongs to the prior's form, which every
    // key it mints belongs to (§11.3, the capacity path; §5.2).
    .map_err(|error| checkpoint_capacity(error, prior.form.span()))?
    {
        MacroCheckpoint::Published => {}
        MacroCheckpoint::Gap(_) | MacroCheckpoint::AwaitMember(_) => {
            return Err(withdrawal_error(name, "its prior did not compile"));
        }
    }
    if let Some(introspection) = ctx.introspection {
        match prior.introspection {
            Some(entry) => {
                introspection.insert(name.clone(), entry);
            }
            None => {
                introspection.remove(name);
            }
        }
    }
    Ok(())
}

fn withdrawal_owner<'s>(
    ctx: &super::ModuleCompiler<'s>,
    name: &cranelisp_types::FQSymbol,
) -> Result<&'s crate::session_v4::SharedState, CranelispError> {
    ctx.shared_state
        .ok_or_else(|| withdrawal_error(name, "it has no live publication owner"))
}

fn withdrawal_error(name: &cranelisp_types::FQSymbol, why: &str) -> CranelispError {
    CranelispError::MacroError {
        message: format!(
            "the macro '{}/{}' could not be withdrawn: {why}",
            name.module, name.symbol
        ),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// Preserve concrete instances synthesized while checking the private clause
/// bodies. The generated clause bindings themselves are deliberately replaced
/// by the owned macro family, but their monomorphised constructor/helper
/// dependencies remain ordinary executable bindings needed by those bodies.
fn retain_checked_instances(
    checked: &crate::code::SessionSymbolTable,
    target: &mut crate::code::SessionSymbolTable,
    span: Span,
) -> Result<(), CranelispError> {
    for (name, binding) in checked.all_symbols() {
        let Decl::Callable(callable) = &binding.declaration else {
            continue;
        };
        let Life::Concrete {
            realization: Realization::Body { view, code: None },
            minted_from: Some(link),
            ast,
            callees,
            value_use,
            mode_summary,
            ..
        } = &callable.arm.life
        else {
            continue;
        };
        let (installed, _) = target
            .install_instance(
                link.clone(),
                callable.arm.scheme.clone(),
                callable.arm.param_names.clone(),
                callable.docstring.clone(),
                callable.seq,
                callable.origin.clone(),
                Realization::Body {
                    view: view.clone(),
                    code: None,
                },
                ast.clone(),
                callees.clone(),
            )
            .map_err(|error| lifecycle_error(name, span, error))?;
        let installed_target =
            cranelisp_types::CallableTarget::Binding(cranelisp_types::FQSymbol {
                module: target.path.clone(),
                symbol: installed.clone(),
            });
        if let Some(summary) = mode_summary {
            target
                .publish_body_ownership(&installed_target, summary.clone(), view.clone())
                .map_err(|error| lifecycle_error(&installed, span, error))?;
        }
        if *value_use {
            target
                .set_value_use(&installed, true)
                .map_err(|error| lifecycle_error(&installed, span, error))?;
        }
    }
    Ok(())
}

/// The macro's clauses, each built under its table key, by position.
fn build_clauses(
    info: &cranelisp_frontend::DefmacroInfo,
    span: Span,
) -> Result<Vec<cranelisp_types::Defn>, CranelispError> {
    info.clauses
        .iter()
        .enumerate()
        .map(|(index, clause)| {
            let name = macro_clause_name(info.name.as_ref(), index);
            cranelisp_frontend::synthesize_macro_clause_defn(name, clause, span)
        })
        .collect()
}

/// Declare each clause under its key, with the parameters it was built with.
fn declare_clauses(
    staging: &mut crate::code::SessionSymbolTable,
    clauses: &[cranelisp_types::Defn],
    abi: &Scheme,
    seq: u64,
) -> Result<(), cranelisp_types::LifecycleError> {
    for clause in clauses {
        staging.declare(
            clause.name.clone(),
            abi.clone(),
            clause
                .params()
                .iter()
                .map(|(param, _)| param.clone())
                .collect(),
            None,
            seq,
            CallableOrigin::Plain,
            Visibility::Private,
        )?;
    }
    Ok(())
}

#[cfg(test)]
type CheckedClauses = Box<dyn FnMut(&crate::code::SessionSymbolTable)>;

#[cfg(test)]
thread_local! {
    /// Observes the scratch table once a macro's clauses are checked in it.
    pub(super) static AT_CHECKED_CLAUSES: std::cell::RefCell<Option<CheckedClauses>> =
        const { std::cell::RefCell::new(None) };
}

/// The one type of a macro clause, `(Fn [(SList Sexp) String] Sexp)`: the
/// argument list and the call's identity.
pub(super) fn macro_clause_scheme() -> Scheme {
    let macros = ModuleFullPath::from("macros");
    let sexp = Type::ADT(
        FQTypeName::new(macros.clone(), TypeName::from("Sexp")),
        Vec::new(),
    );
    let args = Type::ADT(
        FQTypeName::new(macros, TypeName::from("SList")),
        vec![sexp.clone()],
    );
    Scheme {
        type_vars: Vec::new(),
        constraints: std::collections::HashMap::new(),
        ty: Type::Fn(vec![args, Type::String], Box::new(sexp)),
    }
}

fn checked_clause_drafts(
    staging: &crate::code::SessionSymbolTable,
    info: &cranelisp_frontend::DefmacroInfo,
    names: &[Symbol],
    abi: &Scheme,
    span: Span,
) -> Result<Vec<MacroClauseDraft>, CranelispError> {
    let mut drafts = Vec::with_capacity(names.len());
    for (name, parsed) in names.iter().zip(&info.clauses) {
        let binding = staging
            .get(name.as_ref())
            .ok_or_else(|| invalid_clause(&info.name, span, "missing after typecheck"))?;
        if binding.visibility != Visibility::Private {
            return Err(invalid_clause(&info.name, span, "clause is not private"));
        }
        let callable = binding
            .callable()
            .ok_or_else(|| invalid_clause(&info.name, span, "clause is not callable"))?;
        if !same_macro_abi(&callable.arm.scheme, abi) {
            return Err(invalid_clause(
                &info.name,
                span,
                "clause ABI is not canonical",
            ));
        }
        let Life::Concrete {
            realization: Realization::Body { view, code: None },
            ast: Some(ast),
            callees,
            ..
        } = &callable.arm.life
        else {
            return Err(invalid_clause(
                &info.name,
                span,
                "clause is not an uncompiled concrete body",
            ));
        };
        let view = pin_macro_clause_ownership(view.clone());
        drafts.push(MacroClauseDraft::new(
            parsed.fixed_params.clone(),
            parsed.rest_param.clone(),
            CallableArmDraft::concrete_body(
                callable.arm.scheme.clone(),
                callable.arm.param_names.clone(),
                ast.clone(),
                view,
                callees.clone(),
            ),
        ));
    }
    Ok(drafts)
}

/// Pin a synthesized macro clause to its declared consuming ABI.
fn pin_macro_clause_ownership(
    mut view: cranelisp_types::MonoDefnVariant,
) -> cranelisp_types::MonoDefnVariant {
    // Macro clauses cross the fixed consuming `SexpListAndIdentityToSexpI64V2`
    // boundary. Clearing the generated body's inferred summary pins the
    // backend to its all-Owned convention for every clause shape.
    view.mode_summary = None;
    view
}

/// Cache metadata is accepted only when every owned macro clause has the
/// canonical expansion argument ABI, a concrete result, and a concrete body.
/// Macro bodies retain their inferred concrete result type: definition alone
/// does not require it to be `Sexp`; invocation validates the produced value.
/// Family roster identity and lifecycle shape are validated by the types-owned
/// deserialization gate.
pub(crate) fn cached_clauses_keep_the_abi(table: &cranelisp_types::SymbolTable) -> bool {
    let abi = macro_clause_scheme();
    for (_, binding) in table.all_symbols() {
        let Decl::Macro(declaration) = &binding.declaration else {
            continue;
        };
        for clause in &declaration.clauses {
            if !same_macro_abi(&clause.callable.scheme, &abi)
                || !matches!(
                    clause.callable.life,
                    Life::Concrete {
                        realization: Realization::Body { .. },
                        ..
                    }
                )
            {
                return false;
            }
        }
    }
    true
}

pub(super) fn same_macro_abi(actual: &Scheme, expected: &Scheme) -> bool {
    let (Type::Fn(actual_params, actual_ret), Type::Fn(expected_params, _)) =
        (&actual.ty, &expected.ty)
    else {
        return false;
    };
    actual.type_vars.is_empty()
        && actual.constraints.is_empty()
        && actual_params == expected_params
        && actual_ret.is_concrete()
}

fn lifecycle_error(
    name: &Symbol,
    span: Span,
    error: cranelisp_types::LifecycleError,
) -> CranelispError {
    match error {
        cranelisp_types::LifecycleError::SlotMint(cranelisp_types::SlotMintError::Exhausted(
            exhausted,
        )) => checkpoint_capacity(crate::worker::module_capacity_error(exhausted), span),
        error => invalid_clause(name, span, &error.to_string()),
    }
}

/// A capacity refusal raised by the checkpoint's own check or installs is
/// located at the `defmacro`: every key it mints belongs to that one form
/// (`design/int/s130-src-defects.md` §5.2).
fn checkpoint_capacity(error: CranelispError, span: Span) -> CranelispError {
    match error {
        CranelispError::ModuleCapacity { exhausted, .. } => CranelispError::ModuleCapacity {
            exhausted,
            location: ErrorLocation::from_span(span),
        },
        other => other,
    }
}

fn invalid_clause(name: &Symbol, span: Span, reason: &str) -> CranelispError {
    CranelispError::MacroError {
        message: format!("invalid macro clause '{name}': {reason}"),
        location: ErrorLocation::from_span(span),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelisp_types::{
        CallableTarget, ConcreteType, FQSymbol, InstanceLink, Mode, ModeSummary, MonoDefnVariant,
        MonoExpr, ParamFlow, ResultMode,
    };

    // spec: repl/spec/05-error-presentation.md §5.1; design/int/s130-src-defects.md
    // §5.2, §5.6 cell 9 (b), the install route — an exhaustion raised by the
    // checkpoint's own installs is the capacity variant at the `defmacro`'s
    // span, not "invalid macro clause".
    #[test]
    fn a_checkpoint_install_past_capacity_is_a_capacity_refusal_at_the_defmacro() {
        let span = Span::new(3, 40);
        let exhausted = crate::worker::exhaustion_for_test("user", "mm");
        let error = lifecycle_error(
            &Symbol::from("mm"),
            span,
            cranelisp_types::LifecycleError::SlotMint(cranelisp_types::SlotMintError::Exhausted(
                exhausted,
            )),
        );
        let CranelispError::ModuleCapacity { location, .. } = &error else {
            panic!("expected the capacity variant: {error}");
        };
        assert_eq!(location.span, span);
        assert!(
            !error.to_string().contains("invalid macro clause"),
            "{error}"
        );
    }

    // spec: spec/01-lexical.md §1.4.1 — row AG10 of
    // `design/int/expansion-qualification-scope.md` §6.4: each clause is
    // declared under its key with the two parameters it was built with, the
    // argument list and the call's identity, in that order.
    #[test]
    fn a_clause_is_declared_with_the_parameters_it_was_built_with() {
        let form = cranelisp_frontend::parse("(defmacro two ([] `20) ([x] x))")
            .unwrap()
            .remove(0);
        let info = cranelisp_frontend::parse_defmacro(&form).unwrap();
        let clauses = build_clauses(&info, form.span()).unwrap();
        let mut staging = crate::code::SessionSymbolTable::new_with_params("user".into());
        declare_clauses(&mut staging, &clauses, &macro_clause_scheme(), 1).unwrap();
        for index in [0, 1] {
            let name = macro_clause_name("two", index);
            let declared = staging.get(name.as_ref()).unwrap().callable().unwrap();
            assert_eq!(
                declared.arm.param_names,
                ["clause0-args", "clause0-call"].map(Symbol::from)
            );
        }
    }

    // Row AG10, the restore gate's half: a stored clause of the type clauses
    // had before S130 is refused, whatever its cache's schema number.
    #[test]
    fn a_stored_clause_without_the_identity_parameter_is_refused() {
        let table = |scheme: Scheme| {
            let view = MonoDefnVariant {
                name: macro_clause_name("m", 0),
                params: vec![Symbol::from("args")],
                body: MonoExpr::IntLit {
                    value: 1,
                    span: Span::SYNTHETIC,
                    ty: ConcreteType::Int,
                },
                span: Span::SYNTHETIC,
                mode_summary: None,
            };
            let ast = cranelisp_types::DefnVariant {
                params: Vec::new(),
                body: cranelisp_types::Expr::IntLit {
                    value: 1,
                    span: Span::SYNTHETIC,
                    inferred_type: Some(Box::new(Type::Int)),
                },
                span: Span::SYNTHETIC,
            };
            let clause = MacroClauseDraft::new(
                Vec::new(),
                None,
                CallableArmDraft::concrete_body(scheme, Vec::new(), ast, view, Vec::new()),
            );
            let mut table = cranelisp_types::SymbolTable::new("user".into());
            table
                .install_macro(
                    "m".into(),
                    None,
                    0,
                    cranelisp_types::Sexp::Int(1, Span::SYNTHETIC),
                    vec![clause],
                    Visibility::Public,
                )
                .unwrap();
            table
        };
        assert!(cached_clauses_keep_the_abi(&table(macro_clause_scheme())));
        let mut old = macro_clause_scheme();
        let Type::Fn(params, _) = &mut old.ty else {
            panic!("a clause is a function: {:?}", old.ty);
        };
        params.pop();
        assert!(!cached_clauses_keep_the_abi(&table(old)));
    }

    // spec: design/int/macro-turn-ownership.md Rule 0 / D4 — every synthesized
    // clause is compiled under the all-Owned fallback, independent of the
    // ownership result inferred for its body.
    #[test]
    fn macro_clause_preparation_clears_inferred_ownership_summary() {
        let mut view = MonoDefnVariant {
            name: macro_clause_name("m", 0),
            params: vec![Symbol::from("__args__")],
            body: MonoExpr::IntLit {
                value: 1,
                span: Span::SYNTHETIC,
                ty: ConcreteType::Int,
            },
            span: Span::SYNTHETIC,
            mode_summary: None,
        };
        view.mode_summary = Some(ModeSummary {
            param_modes: vec![Mode::Borrowed],
            result: ResultMode::Fresh,
            param_flow: vec![ParamFlow::Consumed],
            spark_ops: vec![false],
            result_unique: false,
        });

        let pinned = pin_macro_clause_ownership(view);
        assert!(pinned.mode_summary.is_none());
    }

    // spec: spec/03-types.md §3.3.4 — complete substitutions distinguish
    // independent result-context specializations across publication.
    #[test]
    fn retained_instances_preserve_result_substitutions_and_distinct_slots() {
        let module = ModuleFullPath::from("user");
        let mut checked = crate::code::SessionSymbolTable::new_with_params(module.clone());
        let mut target = crate::code::SessionSymbolTable::new_with_params(module.clone());
        let template = CallableTarget::Binding(FQSymbol {
            module,
            symbol: Symbol::from("g"),
        });
        let template_scheme = Scheme {
            type_vars: vec![0],
            constraints: Default::default(),
            ty: Type::Fn(
                Vec::new(),
                Box::new(Type::Fn(vec![Type::Var(0)], Box::new(Type::Int))),
            ),
        };
        let links = [ConcreteType::Int, ConcreteType::String]
            .map(|arg| InstanceLink::from_type_args(template.clone(), vec![arg]));
        for link in &links {
            let result = ConcreteType::Fn(link.type_args.clone(), Box::new(ConcreteType::Int));
            let view = MonoDefnVariant {
                name: link.instance_key(&template_scheme).unwrap(),
                params: Vec::new(),
                body: MonoExpr::Lambda {
                    params: vec![Symbol::from("y")],
                    body: Box::new(MonoExpr::IntLit {
                        value: 100,
                        span: Span::SYNTHETIC,
                        ty: ConcreteType::Int,
                    }),
                    span: Span::SYNTHETIC,
                    ty: result.clone(),
                    escapes: None,
                    confined: None,
                    unique_static: None,
                },
                span: Span::SYNTHETIC,
                mode_summary: None,
            };
            checked
                .install_instance(
                    link.clone(),
                    Scheme {
                        type_vars: Vec::new(),
                        constraints: Default::default(),
                        ty: Type::Fn(Vec::new(), Box::new(result.to_type())),
                    },
                    Vec::new(),
                    None,
                    0,
                    CallableOrigin::Plain,
                    Realization::Body { view, code: None },
                    None,
                    Vec::new(),
                )
                .unwrap();
        }

        retain_checked_instances(&checked, &mut target, Span::SYNTHETIC).unwrap();
        assert_ne!(
            links[0].instance_key(&template_scheme).unwrap(),
            links[1].instance_key(&template_scheme).unwrap()
        );
        let slots = links.map(|link| {
            let key = link.instance_key(&template_scheme).unwrap();
            let original = checked.get(key.as_ref()).unwrap().callable().unwrap();
            let retained = target.get(key.as_ref()).unwrap().callable().unwrap();
            assert_eq!(retained.arm.scheme.ty, original.arm.scheme.ty);
            assert!(retained.arm.scheme.type_vars.is_empty());
            assert!(retained.arm.scheme.constraints.is_empty());
            let Life::Concrete {
                minted_from, slot, ..
            } = &retained.arm.life
            else {
                unreachable!("retained instance is concrete");
            };
            assert_eq!(minted_from.as_ref(), Some(&link));
            slot.index()
        });
        assert_ne!(slots[0], slots[1]);
    }
}
