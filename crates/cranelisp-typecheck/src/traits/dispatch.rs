use cranelisp_types::{
    CranelispError, Decl, ErrorLocation, FQSymbol, FQTraitName, JitSymbol, Span, Symbol,
    TraitMethodRecord, TraitMethodSig, Type,
};

use super::*;
use crate::checker::{CheckState, DottedMember, TypeCheckEnv};
use crate::program::{PendingDispatch, SelectedMethod};

// ---------------------------------------------------------------------------
// Method Resolution
// ---------------------------------------------------------------------------

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Try to resolve a call as a trait method.
    ///
    /// Returns Some(ResolvedCall::TraitMethod) if the callee is a trait method
    /// and its type at this use fixes a receiver with an impl.
    /// Returns None if the callee is not a trait method.
    ///
    /// Any written spelling of the method (`w`, `HasW.w`, `m/w`) resolves
    /// once to its canonical declaration, and dispatch reads only that
    /// declaration (spec §7.4.2a). A dotted spelling resolves only through the
    /// dotted core, so a rejected parent (ambiguous or inaccessible) is an
    /// error rather than a dispatch through the literal `Trait.method` key.
    ///
    /// `callee_type` is the method's type at this use, the one
    /// [`Self::settle_dispatch`] is given: selection reads nothing else
    /// (traits §7.0.6).
    pub(crate) fn try_resolve_trait_method(
        &self,
        state: &mut CheckState,
        callee_name: &Symbol,
        callee_type: &Type,
        span: Span,
    ) -> Result<Option<PendingDispatch>, CranelispError> {
        let resolved = match DottedMember::parse(callee_name.as_ref()) {
            Some(dotted) => self.dotted_member_identity(
                state,
                &cranelisp_types::ReferenceScope::Enclosing,
                dotted,
                span,
            )?,
            None => self
                .resolve_terminal_fq_scoped(state, callee_name.as_ref())
                .map(|resolved| (resolved.canonical, resolved.entry)),
        };
        let Some((canonical, entry)) = resolved else {
            return Ok(None);
        };
        let Decl::TraitMethod(record) = entry.declaration else {
            return Ok(None);
        };
        self.try_resolve_trait_method_decl(state, &canonical, &record, callee_type, span)
    }

    /// Resolve an already-selected canonical trait-method declaration without
    /// re-running cardinality on its contested source spelling.
    pub(crate) fn try_resolve_selected_trait_method(
        &self,
        state: &mut CheckState,
        selected: &FQSymbol,
        callee_type: &Type,
        span: Span,
    ) -> Result<Option<PendingDispatch>, CranelispError> {
        let Some(binding) =
            self.probe_module_entry_owned(&selected.module, selected.symbol.as_ref())
        else {
            return Ok(None);
        };
        let Decl::TraitMethod(record) = binding.declaration else {
            return Ok(None);
        };
        self.try_resolve_trait_method_decl(state, selected, &record, callee_type, span)
    }

    /// What the method's scheme binds its `self` variable to at a use
    /// (`traits.md` §7 step 2, §7.0.6): the record's receiver, matched in the
    /// whole declared scheme against the method's type at the use. The
    /// receiver is read, never derived from the bounds, so a method that
    /// bounds a caller-chosen variable by its own trait still dispatches on
    /// its receiver (§3.3.5). The use instantiated the scheme once, so every
    /// occurrence of `self` agrees. `None`, or a variable, defers the use.
    pub(super) fn self_binding(record: &TraitMethodRecord, used: &Type) -> Option<Type> {
        bind_var(record.receiver(), &record.scheme.ty, used)
    }

    /// The member name and declared signature of the trait method stored at
    /// `canonical`. The name is the member segment of its `Trait.method` key;
    /// the signature is read off the trait declaration at the trait's home.
    pub(super) fn trait_method_member(
        &self,
        canonical: &FQSymbol,
        record: &TraitMethodRecord,
    ) -> (Symbol, Option<TraitMethodSig>) {
        let trait_name = &record.trait_name.name;
        let member_key = canonical.symbol.as_ref();
        let member = Symbol::from(
            member_key
                .strip_prefix(trait_name.as_ref())
                .and_then(|member| member.strip_prefix('.'))
                .unwrap_or(member_key),
        );
        let sig = self
            .probe_module_entry_owned(&record.trait_name.module, trait_name.as_ref())
            .and_then(|binding| match binding.declaration {
                Decl::Trait(trait_record) => trait_record
                    .info
                    .methods
                    .into_iter()
                    .find(|method| method.name == member),
                _ => None,
            });
        (member, sig)
    }

    /// Dispatch the trait-method declaration stored at `canonical`. The method
    /// name is the member segment of its `Trait.method` key, so the impl lookup
    /// is rooted at the trait's home named by `record`, never re-resolved.
    fn try_resolve_trait_method_decl(
        &self,
        state: &mut CheckState,
        canonical: &FQSymbol,
        record: &TraitMethodRecord,
        callee_type: &Type,
        span: Span,
    ) -> Result<Option<PendingDispatch>, CranelispError> {
        // A default's reading consults no implementation: the use waits
        // (traits §3.6, "No implementation is consulted"). Both entries
        // reach this one guard.
        if state.reading.is_some() {
            return Ok(None);
        }
        let used = self.apply_subst(state, callee_type);
        let trait_name = &record.trait_name.name;
        let trait_defining_module = &record.trait_name.module;
        let (callee_name, method_sig) = self.trait_method_member(canonical, record);
        let callee_name = &callee_name;
        // Step 2 (defect 1076): a higher-kinded method dispatches on its
        // recorded constructor-bearing parameter; any other method on what its
        // own scheme binds `self` to at this use. No default position.
        let resolved_arg = match method_sig
            .as_ref()
            .and_then(|method| method.hkt_param_index)
        {
            Some(index) => match &used {
                Type::Fn(params, _) => params.get(index).cloned(),
                _ => None,
            },
            None => Self::self_binding(record, &used),
        };
        let Some(resolved_arg) = resolved_arg else {
            return Ok(None);
        };

        // A non-nominal head (still a variable) defers resolution; batch mode
        // catches it during monomorphisation.
        let Some(receiver) = receiver_identity(&resolved_arg) else {
            return Ok(None);
        };
        let impl_type_name = receiver.name.clone();
        self.normalise_bounds(state, span)?;

        // D2: the method reference already names the trait's home, where D45
        // writes every impl shell, so the impl is one keyed read there — no
        // bare re-resolution of the trait (a method-only import has no
        // in-scope trait name, §7.11.2(e)).
        let fq_trait_name = FQTraitName::new(trait_defining_module.clone(), trait_name.clone());
        let Some(impl_module) = self.implementation_writer(&fq_trait_name, &receiver) else {
            // Render both halves fully-qualified so the message disambiguates
            // a missing impl under two same-named ADTs from different modules
            // (S87-1). The trait name is on `trait_origin` and thus available
            // even when the trait itself is not in scope (§7.11.2(c), F-D2-7).
            let fq_impl_type = self.fq_type_name_for_diagnostics(state, &impl_type_name, span);
            return Err(CranelispError::TypeError {
                message: format!("no impl of trait {fq_trait_name} for type {fq_impl_type}"),
                location: ErrorLocation::from_span(span),
            });
        };

        // No primitive short-circuit (defect 1103, `traits.md` §7 step 5): no
        // trait is known to the compiler, so every trait method dispatches to
        // its implementation's body, whose own body calls any primitive.

        // The receiver identity is the mangle's `FQTypeName`, so dispatch and
        // the impl-method definition in `impl_check` mint the same symbol
        // (name-path == definition-path). The storage module of that `Def` is
        // the impl writer's, read off the shell (S110 W0.1b, §1.1.1);
        // consumers (`dispatch_target_fq`, `resolved_call_to_fqsymbol`) read
        // it, never re-derive.
        let mangled = mangle_trait_method(&fq_trait_name, callee_name.as_ref(), &receiver);

        Ok(Some(PendingDispatch::method(SelectedMethod {
            trait_name: fq_trait_name,
            method_name: callee_name.clone(),
            impl_type: receiver,
            mangled_name: JitSymbol::from(mangled.as_str()),
            impl_module,
        })))
    }
}

/// The type `actual` holds at `var`'s first occurrence in `declared`,
/// matched structurally.
fn bind_var(var: cranelisp_types::TypeId, declared: &Type, actual: &Type) -> Option<Type> {
    match (declared, actual) {
        (Type::Var(id), _) if *id == var => Some(actual.clone()),
        (Type::Fn(declared_params, declared_result), Type::Fn(params, result))
            if declared_params.len() == params.len() =>
        {
            declared_params
                .iter()
                .zip(params)
                .chain(std::iter::once((declared_result.as_ref(), result.as_ref())))
                .find_map(|(declared, actual)| bind_var(var, declared, actual))
        }
        (Type::ADT(declared_name, declared_args), Type::ADT(name, args))
            if declared_name == name && declared_args.len() == args.len() =>
        {
            declared_args
                .iter()
                .zip(args)
                .find_map(|(declared, actual)| bind_var(var, declared, actual))
        }
        _ => None,
    }
}

// Continuation impl for the original trait-method block — split by the
// primitive_for_trait_method dispatch table inserted above per FIXME 0185.
impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Check if a callee name is a trait method (via trait_origin on ModuleEntry::Def).
    /// Default-rooted to `user` — for state-aware callers use
    /// [`Self::is_trait_method_with_state`].
    #[allow(dead_code)]
    pub(crate) fn is_trait_method(&self, name: &Symbol) -> bool {
        self.method_to_trait(name).is_some()
    }

    /// State-rooted variant of [`Self::is_trait_method`]. Chain-follows from
    /// `state.current_module` per Principle 17.
    pub(crate) fn is_trait_method_with_state(&self, state: &CheckState, name: &Symbol) -> bool {
        self.method_to_trait_with_state(state, name).is_some()
    }
}

#[cfg(test)]
thread_local! {
    static REVERSE_BOUND_ORDER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Hand the bounds to normalisation in the reverse of their order, for a row
/// that observes both orders (traits §7.0.11, R2).
#[cfg(test)]
pub(crate) fn reverse_bound_order(reversed: bool) {
    REVERSE_BOUND_ORDER.with(|cell| cell.set(reversed));
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Normalise the bounds of the body being checked (traits §3.3.4): all
    /// bindings of one trait on one receiver are unified, and an impl-fixed
    /// bound on a nominal receiver has its binding unified with that
    /// receiver's impl binding. A receiver with no impl is left to the no-impl
    /// routes. Repeated until it decides nothing, since one binding can make
    /// two receivers equal; returns whether it decided anything. Bounds are
    /// taken in source order of their introduction spans
    /// (traits §1.5): a step-1 refusal is located at the bound unified second,
    /// a step-2 refusal at the bound's introduction span; `site`, the site
    /// running normalisation, locates a bound that carries no span.
    pub(crate) fn normalise_bounds(
        &self,
        state: &mut CheckState,
        site: Span,
    ) -> Result<bool, CranelispError> {
        let mut decided = false;
        while self.normalise_bounds_once(state, site)? {
            decided = true;
        }
        Ok(decided)
    }

    fn normalise_bounds_once(
        &self,
        state: &mut CheckState,
        site: Span,
    ) -> Result<bool, CranelispError> {
        let mut decided = false;
        let mut bound: Vec<(cranelisp_types::TypeId, FQTraitName, Type, Span)> = state
            .active_constraints
            .all_with_spans()
            .chain(state.body_constraints.all_with_spans())
            .filter_map(|(var, trait_bound, span)| {
                let binding = trait_bound.binding.clone()?;
                let at = if span == Span::SYNTHETIC { site } else { span };
                Some((var, trait_bound.trait_name.clone(), binding, at))
            })
            .collect();
        // One order, whatever the stores' (traits §7.0.11, R2).
        bound.sort_by_cached_key(|(var, trait_name, _, at)| {
            (at.start, at.end, trait_name.to_string(), *var)
        });
        #[cfg(test)]
        if REVERSE_BOUND_ORDER.with(std::cell::Cell::get) {
            bound.reverse();
        }
        let mut first: Vec<(Type, FQTraitName, Type, Span, cranelisp_types::TypeId)> = Vec::new();
        for (var, trait_name, binding, at) in bound {
            let receiver = self.apply_subst(state, &Type::Var(var));
            match first
                .iter()
                .find(|(seen, name, ..)| *seen == receiver && *name == trait_name)
            {
                Some((_, _, merged, ..)) => {
                    let merged = merged.clone();
                    let bindings = state.subst.len();
                    state.rigid_where_written(at, |state| {
                        self.unify_bindings(state, &trait_name, &receiver, &merged, &binding, at)
                    })?;
                    decided |= state.subst.len() != bindings;
                }
                None => first.push((receiver, trait_name, binding, at, var)),
            }
        }
        for (receiver, trait_name, binding, at, var) in first {
            let receiver = self.apply_subst(state, &receiver);
            decided |= state.rigid_where_written(at, |state| {
                self.meet_impl_binding(state, (var, &trait_name), &receiver, &binding, at)
            })?;
        }
        Ok(decided)
    }

    /// Unify `binding` with the one the impl of `trait_name` for `receiver`
    /// fixes. Returns whether that decided anything of the bound, or of what an
    /// open group shares, which the read holds as it stands; when it did not,
    /// and the read owes nothing new, nothing is kept, so a repeated
    /// normalisation neither grows the substitution nor owes twice.
    fn meet_impl_binding(
        &self,
        state: &mut CheckState,
        (var, trait_name): (cranelisp_types::TypeId, &FQTraitName),
        receiver: &Type,
        binding: &Type,
        at: Span,
    ) -> Result<bool, CranelispError> {
        let Some(read) = self.impl_binding_in(state, trait_name, receiver) else {
            return Ok(false);
        };
        // A bound that has read an undecided binding is not met again: a
        // second read would only copy the copy (traits §7.0.11, R2).
        let key = (var, trait_name.clone());
        let read_before = state
            .use_obligations
            .iter()
            .any(|obligation| obligation.bound.as_ref() == Some(&key));
        if !read.undecided.is_empty() && read_before {
            return Ok(false);
        }
        // This bound owes the binding's undecided part from its first read.
        let owed = !read.undecided.is_empty();
        let before = state.subst.clone();
        let shared = self.group_shared_vars(state);
        let seen = (
            self.apply_subst(state, receiver),
            self.apply_subst(state, binding),
        );
        let obligations = state.use_obligations.len();
        let withheld = (!read.undecided.is_empty()).then(|| state.drain_withheld.clone());
        // The binding of the implementation whose method is being checked.
        let own = state
            .body_frame
            .conformance
            .as_ref()
            .is_some_and(|identity| {
                identity.trait_name == trait_name.name
                    && receiver_identity(receiver).as_ref() == Some(&identity.impl_type)
            });
        let fixed = self.commit_binding_read(state, read, at);
        for obligation in &mut state.use_obligations[obligations..] {
            obligation.bound = Some(key.clone());
        }
        // A requirement on the binding of the implementation being checked,
        // against its held target variable, is left to the rule that refuses
        // it, at its own place (traits §7.0.11, "Wave B, two results ruled").
        // Another implementation's binding keeps §7.8's text.
        if own && self.held_side(state, &fixed, binding) {
            state.subst = before;
            state.use_obligations.truncate(obligations);
            if let Some(withheld) = withheld {
                state.drain_withheld = withheld;
            }
            return Ok(false);
        }
        self.unify_bindings(state, trait_name, receiver, &fixed, binding, at)?;
        let decided =
            seen != (
                self.apply_subst(state, receiver),
                self.apply_subst(state, binding),
            ) || shared != self.group_shared_vars(state);
        if !decided && !owed {
            state.subst = before;
            state.use_obligations.truncate(obligations);
            if let Some(withheld) = withheld {
                state.drain_withheld = withheld;
            }
        }
        Ok(decided)
    }

    /// Whether one side is a variable held abstract in the implementation
    /// being checked.
    fn held_side(&self, state: &CheckState, fixed: &Type, used: &Type) -> bool {
        use crate::unify::RigidVars;
        let rigid = state.rigidity();
        [fixed, used].into_iter().any(|side| {
            matches!(self.apply_subst(state, side), Type::Var(var) if rigid.held(var).is_some())
        })
    }

    /// A requirement met against the binding (traits §7.0.11 rule 8, point 5):
    /// §7.8's text, unless one side is a held target variable, which keeps the
    /// rigid-target refusal.
    pub(crate) fn unify_requirement(
        &self,
        state: &mut CheckState,
        trait_name: &FQTraitName,
        receiver: &Type,
        fixed: &Type,
        used: &Type,
        span: Span,
    ) -> Result<(), CranelispError> {
        if !self.held_side(state, fixed, used) {
            return self.unify_bindings(state, trait_name, receiver, fixed, used, span);
        }
        let rigid = crate::checker::rigidity(
            &state.body_frame,
            &state.pending_impls,
            &state.abstract_vars,
        );
        crate::unify::unify_in(&mut state.subst, &rigid, fixed, used)
            .map_err(|refused| crate::unify::located(refused, span))
    }

    pub(crate) fn unify_bindings(
        &self,
        state: &mut CheckState,
        trait_name: &FQTraitName,
        receiver: &Type,
        fixed: &Type,
        binding: &Type,
        span: Span,
    ) -> Result<(), CranelispError> {
        crate::unify::unify_in(
            &mut state.subst,
            &crate::checker::rigidity(
                &state.body_frame,
                &state.pending_impls,
                &state.abstract_vars,
            ),
            fixed,
            binding,
        )
        .map_err(|refused| match refused {
            refused if crate::unify::is_settled_refusal(&refused) => {
                crate::unify::located(refused, span)
            }
            _ => {
                let receiver = self.apply_subst(state, receiver);
                let fixed = self.apply_subst(state, fixed);
                let used = self.apply_subst(state, binding);
                let rigid = crate::checker::rigidity(
                    &state.body_frame,
                    &state.pending_impls,
                    &state.abstract_vars,
                );
                // A lone letter would not say which argument it is.
                let message = if receiver_identity(&receiver).is_some() {
                    let ([on], [fixed, used]) =
                        crate::message_types::opposed_types(&rigid, [&receiver], [&fixed, &used]);
                    format!(
                        "trait `{trait_name}` on `{on}` is fixed to {fixed}, but this use \
                         fixes it to {used} (spec §7.8)"
                    )
                } else {
                    let ([], [fixed, used]) =
                        crate::message_types::opposed_types(&rigid, [], [&fixed, &used]);
                    format!(
                        "trait `{trait_name}` is fixed to two types for one argument: \
                         {fixed} and {used} (spec §7.8)"
                    )
                };
                CranelispError::TypeError {
                    message,
                    location: ErrorLocation::from_span(span),
                }
            }
        })
    }

    /// The binding the impl of `trait_name` for the nominal `receiver` fixes,
    /// instantiated at `receiver` (traits §3.3.3): this cluster's pending
    /// entry first, its target variables renamed fresh and what the drain has
    /// still to decide read through [`Self::copy_undecided`]; else the record
    /// at the impl's writer. `None` for a variable receiver, a receiver with
    /// no impl, or a trait that is not impl-fixed.
    pub(crate) fn impl_binding_at(
        &self,
        state: &mut CheckState,
        trait_name: &FQTraitName,
        receiver: &Type,
        span: Span,
    ) -> Option<Type> {
        let read = self.impl_binding_in(state, trait_name, receiver)?;
        Some(self.commit_binding_read(state, read, span))
    }

    fn commit_binding_read(&self, state: &mut CheckState, read: BindingRead, span: Span) -> Type {
        state.subst = read.subst;
        if read.undecided.is_empty() {
            return read.fixed;
        }
        let copies = self.copy_undecided(state, [&read.fixed], read.renaming, span);
        cranelisp_types::apply(&copies, &read.fixed)
    }

    /// The binding of [`Self::impl_binding_at`], read without recording
    /// anything: what the drain has still to decide in it is left in place and
    /// named.
    fn impl_binding_in(
        &self,
        state: &CheckState,
        trait_name: &FQTraitName,
        receiver: &Type,
    ) -> Option<BindingRead> {
        // A default's reading consults no implementation's binding.
        if state.reading.is_some() {
            return None;
        }
        let identity = receiver_identity(receiver)?;
        let mut undecided = Vec::new();
        let (target_args, binding, renamed) =
            match PendingImpl::binding_in(state, trait_name, &identity) {
                Some((args, binding)) => {
                    // A variable of the binding outside the target is one the
                    // drain still decides, or one it left free, which
                    // settlement refuses and a reader renames. One an open
                    // group shares is the reader's as it stands.
                    let mut renamed: Vec<_> =
                        args.iter().flat_map(cranelisp_types::free_vars).collect();
                    let withheld = self.drain_withheld_vars(state);
                    let group = self.group_shared_vars(state);
                    let (open, free): (Vec<_>, Vec<_>) = cranelisp_types::free_vars(&binding)
                        .into_iter()
                        .filter(|var| !renamed.contains(var) && !group.contains(var))
                        .partition(|var| withheld.contains(var));
                    undecided = open;
                    renamed.extend(free);
                    (args, binding, renamed)
                }
                None => {
                    let writer = self.implementation_writer(trait_name, &identity)?;
                    let record =
                        self.written_trait_impl_at(state, &writer, &identity, trait_name)?;
                    let binding = record.binding?;
                    let args = binding.target_args().to_vec();
                    let fixed = binding.binding().clone();
                    let renamed: Vec<_> = args
                        .iter()
                        .chain(std::iter::once(&fixed))
                        .flat_map(cranelisp_types::free_vars)
                        .collect();
                    (args, fixed, renamed)
                }
            };
        let mut renaming = cranelisp_types::Subst::new();
        for var in renamed {
            renaming.insert(var, self.fresh_var());
        }
        let receiver_args = match receiver {
            Type::ADT(_, args) => args.clone(),
            _ => Vec::new(),
        };
        let mut subst = state.subst.clone();
        for (written, actual) in target_args.iter().zip(&receiver_args) {
            crate::unify::unify_in(
                &mut subst,
                &state.rigidity(),
                &cranelisp_types::apply(&renaming, written),
                actual,
            )
            .ok()?;
        }
        Some(BindingRead {
            fixed: cranelisp_types::apply(&renaming, &binding),
            subst,
            renaming,
            undecided,
        })
    }

    /// The binding the settled implementation of `trait_name` for `receiver`
    /// fixes at that receiver. `None` for a trait without one.
    pub(super) fn impl_binding_type(
        &self,
        state: &CheckState,
        trait_name: &FQTraitName,
        receiver: &Type,
    ) -> Option<Type> {
        let read = self.impl_binding_in(state, trait_name, receiver)?;
        Some(cranelisp_types::apply(&read.subst, &read.fixed))
    }

    /// Whether `binding` can be the one the implementation of `trait_name` for
    /// `receiver` fixes at that receiver, judged on a copy of the
    /// substitution (traits §3.3.4, "Settlement judges; it does not infer").
    /// True for a trait that is not impl-fixed.
    pub(super) fn binding_agrees(
        &self,
        state: &CheckState,
        trait_name: &FQTraitName,
        binding: &Type,
        receiver: &Type,
    ) -> bool {
        let Some(BindingRead {
            fixed, mut subst, ..
        }) = self.impl_binding_in(state, trait_name, receiver)
        else {
            return true;
        };
        crate::unify::unify_in(&mut subst, &state.rigidity(), &fixed, binding).is_ok()
    }

    /// The written record of `(impl_type, trait_name)` at its writer
    /// `module`: the staging table when the writer is this cluster's module,
    /// else its live table.
    fn written_trait_impl_at(
        &self,
        state: &CheckState,
        module: &cranelisp_types::ModuleFullPath,
        impl_type: &cranelisp_types::FQTypeName,
        trait_name: &FQTraitName,
    ) -> Option<cranelisp_types::WrittenTraitImpl> {
        if module == state.write_module() {
            return match self.current_symbol_table(state) {
                crate::cluster::SymbolTableRead::Live(live) => {
                    live.written_trait_impl(impl_type, trait_name).cloned()
                }
                crate::cluster::SymbolTableRead::Cluster { staging, live } => staging
                    .written_trait_impl(impl_type, trait_name)
                    .or_else(|| live.written_trait_impl(impl_type, trait_name))
                    .cloned(),
            };
        }
        self.modules
            .get(module)?
            .written_trait_impl(impl_type, trait_name)
            .cloned()
    }
}

// ---------------------------------------------------------------------------
// Self-in-return predicate (D-default dispatch — stays with try_resolve_trait_method)
// ---------------------------------------------------------------------------

/// Whether a `TypeExpr` references the trait's `Self` type anywhere within it.
/// Used to decide whether a nullary trait method is return-type-polymorphic
/// (its `self` is in the return position) so the call context can fix the
/// dispatch type. `TypeExpr::Applied` is NOT treated as Self-bearing unless one
/// of its arguments is `Self` — a `(Vec self)` return still dispatches on the
/// element, which is the structural-Self case handled here recursively.
pub(super) fn type_expr_references_self(texpr: &cranelisp_types::TypeExpr) -> bool {
    use cranelisp_types::TypeExpr;
    match texpr {
        TypeExpr::SelfType => true,
        TypeExpr::FnType(params, ret) => {
            params.iter().any(type_expr_references_self) || type_expr_references_self(ret)
        }
        TypeExpr::Applied(_, args) => args.iter().any(type_expr_references_self),
        _ => false,
    }
}

/// Whether a trait method's declared result references `Self`, making a call
/// with no dispatch argument return-type-polymorphic.
fn returns_self(method: &TraitMethodSig) -> bool {
    method_result_constraint(method).is_some_and(type_expr_references_self)
}

// ---------------------------------------------------------------------------
// HKT Method Resolution Helpers (on TypeChecker)
// ---------------------------------------------------------------------------

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// The type that selects an implementation for a use of a trait method
    /// whose `self` lives in its result (`(zed [] self)`), or `None` when the
    /// method is no such method or nothing at the use fixes `self`.
    ///
    /// It is what dispatch reads, from the same place: the method's type
    /// recorded at its `reference` (traits §7.0.6), so the ambiguity scan and
    /// dispatch cannot disagree.
    ///
    /// `selected` is the canonical declaration the callee resolved to, so every
    /// spelling of the method (`z`, `Zero.z`, `m/z`) reads the same declaration
    /// (spec §8.6.5).
    pub(crate) fn method_return_dispatch_type(
        &self,
        state: &CheckState,
        selected: &FQSymbol,
        reference: Span,
    ) -> Option<Type> {
        if !self.method_self_in_return(selected) {
            return None;
        }
        let record = match self
            .probe_module_entry_owned(&selected.module, selected.symbol.as_ref())?
            .declaration
        {
            Decl::TraitMethod(record) => record,
            _ => return None,
        };
        let used = self.apply_subst(state, state.expr_types.get(&reference)?);
        Self::self_binding(&record, &used).filter(|binding| receiver_identity(binding).is_some())
    }

    /// Whether the trait-method declaration stored at `selected` has `Self` in
    /// its return position. Any other declaration answers `false`.
    pub(crate) fn method_self_in_return(&self, selected: &FQSymbol) -> bool {
        self.probe_module_entry_owned(&selected.module, selected.symbol.as_ref())
            .and_then(|binding| match binding.declaration {
                Decl::TraitMethod(record) => self.trait_method_member(selected, &record).1,
                _ => None,
            })
            .is_some_and(|method| returns_self(&method))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod normalise_tests;

#[cfg(test)]
mod selection_tests;

/// A binding read at a receiver ([`TypeCheckEnv::impl_binding_at`]), with
/// nothing recorded.
struct BindingRead {
    /// The binding, the target's variables renamed and those the drain has
    /// still to decide left in place.
    fixed: Type,
    /// The substitution with the renamed target met with the receiver.
    subst: crate::unify::ClusterSubst,
    /// The read's renaming of the target's variables.
    renaming: cranelisp_types::Subst,
    undecided: Vec<cranelisp_types::TypeId>,
}
