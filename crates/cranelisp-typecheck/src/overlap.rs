//! Overlap at registration (spec §8.6.4; typecheck §5.3, row OV-1): whether
//! two value declarations under one spelling have schemes that unify on type
//! structure, bounds disregarded. A multi-signature family contributes every
//! clause through the constituent projection use-site trials also read
//! ([`ValueDeclaration`]), and one unifying pair of constituents suffices.

use std::collections::{BTreeMap, HashSet};

use cranelisp_types::{
    Binding, CodeStore, CranelispError, ErrorLocation, FQSymbol, FQTypeName, LinkerStore,
    ModuleFullPath, Scheme, Span, Subst, Symbol, SymbolTables, TopLevel, Type, TypeId, apply,
    free_vars, member_key,
};

use crate::candidate_selection::ValueDeclaration;
use crate::checker::{CheckState, PRELUDE_MODULE, PreludeFallback, TypeCheckEnv};

/// The first pair of constituent signatures, in declaration order, that
/// unify once every type variable of both is renamed apart. Reads no
/// inference state and writes nothing: the unification runs on a scratch
/// substitution with no rigid variable, and no bound is discharged.
pub(crate) fn overlapping_constituents<'a>(
    left: &[&'a Scheme],
    right: &[&'a Scheme],
) -> Option<(&'a Scheme, &'a Scheme)> {
    left.iter()
        .flat_map(|l| right.iter().map(move |r| (*l, *r)))
        .find(|(l, r)| signatures_unify(l, r))
}

fn signatures_unify(left: &Scheme, right: &Scheme) -> bool {
    unify_renamed_apart(
        std::slice::from_ref(&left.ty),
        std::slice::from_ref(&right.ty),
    )
}

/// Whether two parameter tuples unify as wholes once each tuple's variables
/// are renamed apart from the other's: the overlap of two same-arity clauses
/// (monomorphisation §11.3.3) and the selection of a clause for a call's
/// arguments (§11.4). A variable written twice in one tuple stays one type.
/// Reads no inference state; no variable is rigid and no bound is discharged.
pub(crate) fn parameter_tuples_unify(left: &[Type], right: &[Type]) -> bool {
    left.len() == right.len() && unify_renamed_apart(left, right)
}

fn unify_renamed_apart(left: &[Type], right: &[Type]) -> bool {
    let mut taken: HashSet<TypeId> = left.iter().chain(right).flat_map(free_vars).collect();
    let mut next = TypeId::MAX;
    let mut rename_apart = |tuple: &[Type]| {
        let mut renaming = Subst::new();
        for var in tuple.iter().flat_map(free_vars) {
            if renaming.contains_key(&var) {
                continue;
            }
            while taken.contains(&next) {
                next -= 1;
            }
            taken.insert(next);
            renaming.insert(var, Type::Var(next));
        }
        tuple
            .iter()
            .map(|ty| apply(&renaming, ty))
            .collect::<Vec<_>>()
    };
    let left = rename_apart(left);
    let right = rename_apart(right);
    let mut scratch = crate::unify::ClusterSubst::new();
    left.iter()
        .zip(&right)
        .all(|(l, r)| crate::unify::unify_with_rigid(&mut scratch, &HashSet::new(), l, r).is_ok())
}

/// Whether two bindings of one trait's impl-fixed variable, for one
/// (trait, type) pair, agree (traits §3.3.2, "Agreement with the committed
/// implementation of the pair"; spec §7.3.6, REPL §18.7). The two
/// target-argument lists are renamed apart and unified on a scratch
/// substitution: targets that share no type impose nothing, and otherwise the
/// unifier must make the bindings identical. Reads no inference state.
pub(crate) fn impl_bindings_agree(
    prior: &cranelisp_types::ImplBinding,
    candidate: &cranelisp_types::ImplBinding,
) -> bool {
    if prior.target_args().len() != candidate.target_args().len() {
        return true;
    }
    let mut taken: HashSet<TypeId> = prior
        .target_args()
        .iter()
        .chain(std::iter::once(prior.binding()))
        .chain(candidate.target_args())
        .chain(std::iter::once(candidate.binding()))
        .flat_map(free_vars)
        .collect();
    let mut next = TypeId::MAX;
    let mut renaming = Subst::new();
    for var in candidate
        .target_args()
        .iter()
        .chain(std::iter::once(candidate.binding()))
        .flat_map(free_vars)
    {
        if renaming.contains_key(&var) {
            continue;
        }
        while taken.contains(&next) {
            next -= 1;
        }
        taken.insert(next);
        renaming.insert(var, Type::Var(next));
    }
    let mut unifier = crate::unify::ClusterSubst::new();
    let no_rigid = HashSet::new();
    for (left, right) in prior.target_args().iter().zip(candidate.target_args()) {
        let right = apply(&renaming, right);
        if crate::unify::unify_with_rigid(&mut unifier, &no_rigid, left, &right).is_err() {
            return true;
        }
    }
    apply(&unifier, prior.binding()) == apply(&unifier, &apply(&renaming, candidate.binding()))
}

/// A trait method's type with what decides it at one use: its implementing
/// type and, for an impl-fixed trait, the binding. Each is a part of the type,
/// not a claim about it.
#[derive(Clone, Debug)]
pub(crate) struct AnchoredType {
    pub(crate) receiver: Type,
    pub(crate) binding: Option<Type>,
    pub(crate) params: Vec<Type>,
    pub(crate) result: Type,
}

impl AnchoredType {
    pub(crate) fn map(self, part: impl Fn(&Type) -> Type) -> Self {
        Self {
            receiver: part(&self.receiver),
            binding: self.binding.as_ref().map(&part),
            params: self.params.iter().map(&part).collect(),
            result: part(&self.result),
        }
    }

    /// The type's anchors: everything but its result.
    fn anchors(&self) -> impl Iterator<Item = &Type> {
        std::iter::once(&self.receiver)
            .chain(&self.binding)
            .chain(&self.params)
    }

    pub(crate) fn free_vars(&self) -> HashSet<TypeId> {
        self.anchors()
            .chain(std::iter::once(&self.result))
            .flat_map(free_vars)
            .collect()
    }

    fn held_anchors(&self) -> Held {
        Held {
            vars: self.anchors().flat_map(free_vars).collect(),
            name: Symbol::from("_"),
        }
    }
}

/// Variables no unification binds or merges.
struct Held {
    vars: HashSet<TypeId>,
    name: Symbol,
}

impl crate::unify::RigidVars for Held {
    fn is_rigid(&self, id: TypeId) -> bool {
        self.vars.contains(&id)
    }

    fn held(&self, id: TypeId) -> Option<&Symbol> {
        self.vars.contains(&id).then_some(&self.name)
    }
}

/// The result `default` fixes at the anchors of `at` (traits §3.6, step 1):
/// its implementing type, binder and written variables replaced by those of
/// `at`. The default's type is closed, so its result depends on nothing else;
/// a written parameter whose type `at` does not have replaces nothing. The
/// two share no variable.
pub(crate) fn default_result_at(default: &AnchoredType, at: &AnchoredType) -> Type {
    let mut fixed = crate::unify::ClusterSubst::new();
    let held = at.held_anchors();
    let anchors = std::iter::once((&default.receiver, &at.receiver))
        .chain(default.binding.iter().zip(&at.binding))
        .chain(default.params.iter().zip(&at.params));
    for (own, met) in anchors {
        let mut trial = fixed.clone();
        if crate::unify::unify_in(&mut trial, &held, own, met).is_ok() {
            fixed = trial;
        }
    }
    apply(&fixed, &default.result)
}

/// Whether `method` has the result `default` fixes at its anchors (traits
/// §3.6, step 2). An open part of the default matches anything, and a method
/// more general in its result alone conforms. The two share no variable.
pub(crate) fn method_conforms(default: &AnchoredType, method: &AnchoredType) -> bool {
    crate::unify::unify_in(
        &mut crate::unify::ClusterSubst::new(),
        &method.held_anchors(),
        &default_result_at(default, method),
        &method.result,
    )
    .is_ok()
}

/// One value declaration's constituent signatures.
#[derive(Clone)]
struct Constituents {
    terminal: FQSymbol,
    schemes: Vec<Scheme>,
}

impl Constituents {
    /// `None` for a declaration that is not a value: types, traits and
    /// macros are never compared.
    fn of<C: CodeStore>(terminal: &FQSymbol, binding: &Binding<C>) -> Option<Self> {
        let declaration = ValueDeclaration::of(binding)?;
        Some(Self {
            terminal: terminal.clone(),
            schemes: declaration
                .constituents()
                .iter()
                .map(|scheme| (*scheme).clone())
                .collect(),
        })
    }
}

/// Refuse a batch of import or export exposures for `module` that would give
/// one of its spellings two value declarations whose schemes overlap (spec
/// §8.6.4). Each exposure is a local spelling and the terminal it binds. It is
/// compared with the module's live candidates of that spelling, with the
/// prelude's public candidates when `prelude_fallback` gives `module` the
/// fallback, and with the rest of the batch. A terminal reached twice is one
/// declaration. Types, traits and macros are never compared.
///
/// Caller obligations: call it before any exposure of the batch is written,
/// and hold no guard on any table across the call. Every terminal's home must
/// have published its declaration. `span` only attributes the refusal.
///
/// # Errors
///
/// [`CranelispError::TypeError`] at `span`: the overlap that names the least
/// spelling, then the least pair of terminals, in display order, whatever
/// the batch order; or, internally, a terminal whose home holds no
/// declaration for it.
pub fn check_exposure_overlap<C: CodeStore, L: LinkerStore>(
    symbol_tables: &SymbolTables<C, L>,
    module: &ModuleFullPath,
    prelude_fallback: &PreludeFallback,
    exposures: &[(Symbol, FQSymbol)],
    span: Span,
) -> Result<(), CranelispError> {
    let mut batch: BTreeMap<String, Vec<&FQSymbol>> = BTreeMap::new();
    for (spelling, terminal) in exposures {
        batch
            .entry(spelling.as_ref().to_string())
            .or_default()
            .push(terminal);
    }
    let prelude = (module.as_ref() != PRELUDE_MODULE
        && prelude_fallback.get(module).is_some_and(|bit| *bit))
    .then(|| ModuleFullPath::from(PRELUDE_MODULE));

    for (spelling, incoming) in batch {
        let symbol = Symbol::from(spelling.as_str());
        let mut existing = held_terminals(symbol_tables, module, &symbol, false);
        if let Some(prelude) = &prelude {
            existing.extend(held_terminals(symbol_tables, prelude, &symbol, true));
        }
        let mut incoming: Vec<FQSymbol> = incoming
            .into_iter()
            .filter(|terminal| !existing.contains(terminal))
            .cloned()
            .collect();
        sort_by_display(&mut incoming);
        incoming.dedup();
        sort_by_display(&mut existing);
        existing.dedup();

        let incoming = value_constituents(symbol_tables, &incoming, span)?;
        let existing = value_constituents(symbol_tables, &existing, span)?;
        let mut overlaps = Vec::new();
        for (index, new) in incoming.iter().enumerate() {
            for other in incoming[index + 1..].iter().chain(&existing) {
                if let Some(pair) = overlap_of(new, other) {
                    overlaps.push(pair);
                }
            }
        }
        if let Some(pair) = overlaps
            .into_iter()
            .min_by(|a, b| (&a.0, &a.1).cmp(&(&b.0, &b.1)))
        {
            return Err(refusal(&spelling, pair, span));
        }
    }
    Ok(())
}

/// The located refusal of an overlapping pair, shared by both askers.
fn refusal(spelling: &str, pair: (String, String, String, String), span: Span) -> CranelispError {
    let (first, second, first_type, second_type) = pair;
    CranelispError::TypeError {
        message: format!(
            "`{spelling}` names two declarations whose types overlap: \
             {first} :{first_type} and {second} :{second_type}; \
             a module may not hold both under one name"
        ),
        location: ErrorLocation::from_span(span),
    }
}

/// The terminals `module`'s live table holds under `spelling`; only its
/// public ones when `public_only`.
fn held_terminals<C: CodeStore, L: LinkerStore>(
    symbol_tables: &SymbolTables<C, L>,
    module: &ModuleFullPath,
    spelling: &Symbol,
    public_only: bool,
) -> Vec<FQSymbol> {
    symbol_tables
        .get(module)
        .map(|table| {
            table
                .name_candidates(spelling)
                .into_iter()
                .filter(|candidate| {
                    !public_only || candidate.visibility == cranelisp_types::Visibility::Public
                })
                .map(|candidate| candidate.source)
                .collect()
        })
        .unwrap_or_default()
}

fn sort_by_display(terminals: &mut [FQSymbol]) {
    terminals.sort_by_key(ToString::to_string);
}

/// The value declarations among `terminals`, each read from its home table
/// under a guard that is dropped before the next read.
fn value_constituents<C: CodeStore, L: LinkerStore>(
    symbol_tables: &SymbolTables<C, L>,
    terminals: &[FQSymbol],
    span: Span,
) -> Result<Vec<Constituents>, CranelispError> {
    let mut values = Vec::new();
    for terminal in terminals {
        let schemes = {
            let table = symbol_tables.get(&terminal.module);
            let binding = table
                .as_ref()
                .and_then(|table| table.get(terminal.symbol.as_ref()))
                .ok_or_else(|| CranelispError::TypeError {
                    message: format!(
                        "internal error: `{terminal}` has no published declaration to compare for overlap"
                    ),
                    location: ErrorLocation::from_span(span),
                })?;
            Constituents::of(terminal, binding)
        };
        values.extend(schemes);
    }
    Ok(values)
}

/// The pair's terminals in display order with the overlapping signatures.
fn overlap_of(a: &Constituents, b: &Constituents) -> Option<(String, String, String, String)> {
    let left: Vec<&Scheme> = a.schemes.iter().collect();
    let right: Vec<&Scheme> = b.schemes.iter().collect();
    let (left_scheme, right_scheme) = overlapping_constituents(&left, &right)?;
    // One letter map each: the two declarations share no variable.
    let render = |scheme: &Scheme| {
        let [ty] = crate::message_types::message_types([&scheme.ty]);
        ty
    };
    let mut pair = [
        (a.terminal.to_string(), render(left_scheme)),
        (b.terminal.to_string(), render(right_scheme)),
    ];
    pair.sort();
    let [(first, first_type), (second, second_type)] = pair;
    Some((first, second, first_type, second_type))
}

/// A value declaration a cluster registers, under one spelling the module
/// holds it, located at its defining form.
pub(crate) struct ClusterDeclaration {
    spelling: Symbol,
    pub(crate) terminal: FQSymbol,
    pub(crate) span: Span,
}

impl<C: CodeStore, L: LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Asker 1 of the overlap rule (spec §8.6.4; typecheck §5.3): refuse the
    /// cluster when a value declaration it registers overlaps another value
    /// candidate of one of its spellings — a cluster sibling, an earlier
    /// declaration, an import or export, or a prelude name. Called once
    /// every cluster declaration's scheme is settled. It reads the module's
    /// view and changes nothing: `state` is borrowed shared, and the
    /// comparison mints no variable.
    ///
    /// The refusal is located at the first cluster declaration in source
    /// order that overlaps, and names the other terminal least in display
    /// order.
    pub(crate) fn check_cluster_overlaps(
        &self,
        state: &CheckState,
        program: &[TopLevel],
    ) -> Result<(), CranelispError> {
        let families = self.cluster_families(state, program);
        for declaration in self.cluster_declarations(state, program) {
            let Ok(candidates) = self.scope_resolve_candidates(
                state,
                declaration.spelling.as_ref(),
                declaration.span,
            ) else {
                continue;
            };
            let family = families
                .get(&declaration.spelling)
                .filter(|family| family.terminal == declaration.terminal);
            let own = match family {
                Some(family) => Some(family.clone()),
                None => candidates
                    .iter()
                    .find(|candidate| candidate.canonical == declaration.terminal)
                    .and_then(|candidate| Constituents::of(&candidate.canonical, &candidate.entry)),
            };
            let Some(own) = own else { continue };
            // A cluster family replaces any live declaration of its terminal:
            // its settled clauses are compared, never the stale live ones.
            let family = families.get(&declaration.spelling);
            let replaced = |terminal: &FQSymbol| {
                *terminal == own.terminal || family.is_some_and(|f| f.terminal == *terminal)
            };
            let mut others: Vec<Constituents> = candidates
                .iter()
                .filter(|candidate| !replaced(&candidate.canonical))
                .filter_map(|candidate| Constituents::of(&candidate.canonical, &candidate.entry))
                .chain(family.filter(|f| f.terminal != own.terminal).cloned())
                .collect();
            others.sort_by_key(|other| other.terminal.to_string());
            others.dedup_by(|a, b| a.terminal == b.terminal);
            if let Some(pair) = others.iter().find_map(|other| overlap_of(&own, other)) {
                return Err(refusal(
                    declaration.spelling.as_ref(),
                    pair,
                    declaration.span,
                ));
            }
        }
        Ok(())
    }

    /// The cluster's multi-signature families, by name. Until publication
    /// the table holds no family under its own name, so each family is
    /// projected from its clause signatures, settled by the drain, under the
    /// current substitution.
    fn cluster_families(
        &self,
        state: &CheckState,
        program: &[TopLevel],
    ) -> BTreeMap<Symbol, Constituents> {
        program
            .iter()
            .filter_map(|form| match form {
                TopLevel::Defn(defn) if defn.is_multi_sig() => Some(defn),
                _ => None,
            })
            .filter_map(|defn| {
                let clauses = state.resolved_overloads.get(&defn.name)?;
                let schemes = clauses
                    .iter()
                    .map(|(params, ret, _)| {
                        self.settled_scheme(state, &Type::Fn(params.clone(), Box::new(ret.clone())))
                    })
                    .collect();
                let terminal = FQSymbol {
                    module: state.current_module.clone(),
                    symbol: defn.name.clone(),
                };
                Some((defn.name.clone(), Constituents { terminal, schemes }))
            })
            .collect()
    }

    /// The value declarations `program` registers, in source order: each
    /// definition under its name, a type's constructors and accessors under
    /// their bare spellings, and a trait's methods under theirs.
    pub(crate) fn cluster_declarations(
        &self,
        state: &CheckState,
        program: &[TopLevel],
    ) -> Vec<ClusterDeclaration> {
        let module = &state.current_module;
        let mut declarations = Vec::new();
        for form in program {
            match form {
                TopLevel::Defn(defn) => declarations.push(ClusterDeclaration {
                    spelling: defn.name.clone(),
                    terminal: FQSymbol {
                        module: module.clone(),
                        symbol: defn.name.clone(),
                    },
                    span: defn.span,
                }),
                TopLevel::TypeDef {
                    name,
                    constructors,
                    span,
                    ..
                } => {
                    let owner = FQTypeName::new(module.clone(), name.clone());
                    let spellings = constructors.iter().flat_map(|constructor| {
                        std::iter::once(constructor.name.clone())
                            .chain(constructor.fields.iter().map(|field| field.name.clone()))
                    });
                    for spelling in spellings {
                        let members = self
                            .scope_resolve_candidates(state, spelling.as_ref(), *span)
                            .unwrap_or_default()
                            .into_iter()
                            .filter(|candidate| {
                                candidate.canonical.module == *module
                                    && crate::adt::committed_member_owner(&candidate.entry).as_ref()
                                        == Some(&owner)
                            });
                        for member in members {
                            declarations.push(ClusterDeclaration {
                                spelling: spelling.clone(),
                                terminal: member.canonical,
                                span: *span,
                            });
                        }
                    }
                }
                TopLevel::TraitDecl(decl) => {
                    for method in &decl.methods {
                        declarations.push(ClusterDeclaration {
                            spelling: method.name.clone(),
                            terminal: FQSymbol {
                                module: module.clone(),
                                symbol: member_key(decl.name.as_ref(), method.name.as_ref()),
                            },
                            span: decl.span,
                        });
                    }
                }
                TopLevel::Expr(_) | TopLevel::TraitImpl(_) => {}
            }
        }
        declarations
    }
}

#[cfg(test)]
mod tests;
