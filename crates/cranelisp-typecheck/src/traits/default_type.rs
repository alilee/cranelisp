//! The type a default fixes, and the conformance of implementations to it
//! (`design/typecheck/traits.md` §2 "A default keeps its inferred type", step
//! 1, and §3.6).
//!
//! An unannotated default has no declared result: what its body fixes, for
//! every implementing type, is inferred here. Nothing of the inference
//! reaches the cluster: each default is read in a state of its own, and only
//! its type leaves it.

use std::collections::{HashMap, HashSet};

use cranelisp_types::{
    CranelispError, Decl, Defn, DefnVariant, ErrorLocation, Expr, FQSymbol, FQTraitName,
    FQTypeName, ModuleFullPath, Span, Symbol, TopLevel, TraitDeclInfo, TraitHead,
    TraitMethodRecord, TraitMethodSig, Type, TypeId, VarRef, Visibility, apply, member_key,
};

use super::impl_check::{ImplTarget, SettledImpl, impl_conformance_error};
use super::{method_default_body, method_result_constraint};
use crate::checker::{CheckState, TypeCheckEnv};
use crate::overlap::AnchoredType;
use crate::program::{BodyLedger, Reference};

/// Why a part of a default's result is unknown (traits §2, "One reading").
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Unknown {
    /// A requirement on a value that a held type did not meet, at an argument
    /// or an annotation: what the requirement would have decided.
    Required,
    /// A pattern a held type was matched against: a part of the implementing
    /// type.
    PartOfImplementingType,
}

/// The state of one default's reading: what it holds, and what it found
/// unknown. Its presence is also the mark that no implementation is consulted
/// (traits §3.6, "No implementation is consulted").
#[derive(Clone, Debug, Default)]
pub(crate) struct DefaultReading {
    /// The implementing type, the binder and the written variables.
    pub(crate) held: HashSet<TypeId>,
    /// Each unknown part, and why.
    pub(crate) unknown: HashMap<TypeId, Unknown>,
    /// The whole result is unknown.
    pub(crate) whole: bool,
    /// The result of each trait-method use the reading could not determine,
    /// and why.
    pub(crate) open_uses: Vec<(Type, Reason)>,
}

/// Why nothing in the trait determines what a default returns (traits §2,
/// "The message").
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Reason {
    /// The result of a method of another trait, which each of its
    /// implementations decides.
    OtherTrait {
        method: Symbol,
        trait_name: String,
    },
    PartOfImplementingType,
    /// A default that only calls `called`, whose own default returns what
    /// `own` returns.
    Cycle {
        called: Symbol,
        own: Symbol,
    },
    NothingFixes,
}

impl std::fmt::Display for Reason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Reason::OtherTrait { method, trait_name } => write!(
                f,
                "it is the result of `{method}`, which each implementation of `{trait_name}` decides"
            ),
            Reason::PartOfImplementingType => write!(f, "it is part of the implementing type"),
            Reason::Cycle { called, own } => write!(
                f,
                "it is the result of `{called}`, whose default returns what `{own}` returns"
            ),
            Reason::NothingFixes => write!(f, "nothing in the body fixes it"),
        }
    }
}

/// What the one reading of a default found (traits §2).
#[derive(Clone, Debug)]
enum Read {
    /// Its type, closed but for the held variables.
    Determined(AnchoredType),
    /// Its result has another variable.
    Undetermined(Reason),
    /// An overloaded call whose clause the implementing type would choose.
    Ambiguous { call: Span, family: Symbol },
    /// An error of the body's own, as its text and place.
    Failed { message: String, at: Span },
}

impl DefaultReading {
    /// Whether `id` drops what is required of it: a held type or an unknown
    /// part.
    pub(crate) fn holds(&self, id: TypeId) -> bool {
        self.held.contains(&id) || self.unknown.contains_key(&id)
    }

    pub(crate) fn leave_whole_unknown(&mut self) {
        self.whole = true;
    }
}

/// A trait method by its trait's identity and its own name.
type MethodKey = (FQTraitName, Symbol);

/// The types of defaults read for one cluster, each inferred once.
struct DefaultTypes<'c> {
    cluster: &'c CheckState,
    bodies: &'c BodyLedger,
    settled: HashMap<MethodKey, Option<Read>>,
    /// The defaults being read, outermost first.
    reading: Vec<MethodKey>,
    /// The least index in `reading` met again since it was last reset.
    met: usize,
    /// The gap that stopped a reading, for the cluster's state.
    gap: Option<cranelisp_types::ResolutionGap>,
}

/// A live implementation's method that its trait's default no longer fits,
/// with the two types as a message shows them.
struct Disagreement {
    method_type: String,
    fixed_type: String,
}

/// A trait method that has a default with no written result, as the tables
/// hold its declaration.
fn unannotated_default<'m>(decl: &'m TraitDeclInfo, method: &Symbol) -> Option<&'m TraitMethodSig> {
    decl.methods
        .iter()
        .find(|sig| sig.name == *method)
        .filter(|sig| default_without_result(sig).is_some())
}

fn default_without_result(sig: &TraitMethodSig) -> Option<&Expr> {
    method_default_body(sig).filter(|_| method_result_constraint(sig).is_none())
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Refuse the cluster where an implementation would not have the type its
    /// trait's unannotated default fixes (spec §7.1.5; traits §3.6): first the
    /// methods the cluster's own implementations write, then every live
    /// implementation whose default the cluster changes. Called once every
    /// scheme of the cluster is final.
    pub(crate) fn check_default_conformance(
        &self,
        state: &mut CheckState,
        bodies: &BodyLedger,
        program: &[TopLevel],
        settled: &[SettledImpl],
    ) -> Result<(), CranelispError> {
        let mut types = DefaultTypes {
            cluster: state,
            bodies,
            settled: HashMap::new(),
            reading: Vec::new(),
            met: usize::MAX,
            gap: None,
        };
        // What a default's body looks up is its trait's dependency, recorded
        // when the trait was checked.
        let checked = self.without_lookup_dependencies(|| {
            self.check_determined_defaults(&mut types, program)?;
            self.check_reentered_defaults(&mut types, program)?;
            self.check_written_methods(&mut types, settled)?;
            self.check_live_implementations(&mut types, program, settled)
        });
        if let Some(gap) = types.gap.take() {
            state.pending_gap = Some(gap);
        }
        checked
    }

    /// Refuse the cluster where one of its `deftrait` forms has an
    /// unannotated default whose result the trait does not determine (traits
    /// §2): the forms in declaration order, each one's defaults in its order.
    fn check_determined_defaults(
        &self,
        types: &mut DefaultTypes<'_>,
        program: &[TopLevel],
    ) -> Result<(), CranelispError> {
        let module = types.cluster.current_module.clone();
        for form in program {
            let TopLevel::TraitDecl(written) = form else {
                continue;
            };
            let trait_name = FQTraitName::new(module.clone(), written.name.clone());
            let Some(decl) = self.trait_declaration(&trait_name) else {
                continue;
            };
            for sig in &decl.methods {
                if default_without_result(sig).is_none() {
                    continue;
                }
                let key = (trait_name.clone(), sig.name.clone());
                if let Some(read) = self.default_read(types, &key)? {
                    undetermined_error(&decl, sig, &read).map_or(Ok(()), Err)?;
                }
            }
        }
        Ok(())
    }

    /// Refuse the cluster where one of its `deftrait` forms enters a live
    /// trait again and gives an unannotated default another type (traits §2,
    /// "A default keeps its inferred type"): the two declarations are each
    /// read once, against the same definitions, and compared. The first
    /// changed method in declaration order is reported, at the new body.
    fn check_reentered_defaults(
        &self,
        types: &mut DefaultTypes<'_>,
        program: &[TopLevel],
    ) -> Result<(), CranelispError> {
        let module = types.cluster.current_module.clone();
        for form in program {
            let TopLevel::TraitDecl(written) = form else {
                continue;
            };
            let trait_name = FQTraitName::new(module.clone(), written.name.clone());
            let Some(live) = self.live_trait_declaration(&trait_name) else {
                continue;
            };
            let Some(decl) = self.trait_declaration(&trait_name) else {
                continue;
            };
            for sig in &decl.methods {
                let Some(body) = default_without_result(sig) else {
                    continue;
                };
                let Some(declared) = unannotated_default(&live, &sig.name) else {
                    continue;
                };
                let key = (trait_name.clone(), sig.name.clone());
                // A new body that is not determined is refused by its own
                // rule; the declared one is determined, or it is not live.
                let Some(Read::Determined(new)) = self.default_read(types, &key)? else {
                    continue;
                };
                let Some(Read::Determined(old)) =
                    self.read_declared_default(types, &key, &live, declared)?
                else {
                    continue;
                };
                if same_default_type(&old, &new) {
                    continue;
                }
                let of =
                    |ty: &AnchoredType| Type::Fn(ty.params.clone(), Box::new(ty.result.clone()));
                let [old_type] = crate::message_types::message_types([&of(&old)]);
                let [new_type] = crate::message_types::message_types([&of(&new)]);
                return Err(CranelispError::TypeError {
                    message: format!(
                        "trait `{}` already defined: its default `{}` has the type \
                         `{old_type}`, and this one has `{new_type}`. Keep that type, use a \
                         new trait and method name, or edit the trait and its callers in the \
                         source file",
                        trait_name.name, sig.name
                    ),
                    location: ErrorLocation::from_span(body.span()),
                });
            }
        }
        Ok(())
    }

    /// The live declaration of `trait_name` that this cluster's staging table
    /// replaces. `None` without a staging table, or where only the staging
    /// table declares it: a retry, or a repeat in one input.
    fn live_trait_declaration(&self, trait_name: &FQTraitName) -> Option<TraitDeclInfo> {
        let identity = FQSymbol {
            module: trait_name.module.clone(),
            symbol: Symbol::from(trait_name.name.as_ref()),
        };
        if !self.replaces_live(&identity) {
            return None;
        }
        match &self
            .modules
            .get(&trait_name.module)?
            .get(trait_name.name.as_ref())?
            .declaration
        {
            Decl::Trait(record) => Some(record.info.clone()),
            _ => None,
        }
    }

    fn check_written_methods(
        &self,
        types: &mut DefaultTypes<'_>,
        settled: &[SettledImpl],
    ) -> Result<(), CranelispError> {
        for impl_ in settled {
            for (method, span) in &impl_.written {
                let Some(found) = self.default_disagreement(
                    types,
                    &(impl_.trait_name.clone(), method.clone()),
                    &impl_.impl_type,
                )?
                else {
                    continue;
                };
                return Err(impl_conformance_error(
                    CranelispError::TypeError {
                        message: format!(
                            "its type is `{}`, but the trait's default fixes `{}`",
                            found.method_type, found.fixed_type
                        ),
                        location: ErrorLocation::from_span(*span),
                    },
                    &impl_.trait_name.name,
                    method,
                    &impl_.impl_type,
                ));
            }
        }
        Ok(())
    }

    /// A cluster that gives a live default another type refuses itself when a
    /// live implementation, written or inherited, would no longer conform: the
    /// saved file could not load again. A first load replaces nothing.
    fn check_live_implementations(
        &self,
        types: &mut DefaultTypes<'_>,
        program: &[TopLevel],
        settled: &[SettledImpl],
    ) -> Result<(), CranelispError> {
        let replaced: HashMap<FQSymbol, Span> = self
            .cluster_declarations(types.cluster, program)
            .into_iter()
            .filter(|declaration| self.replaces_live(&declaration.terminal))
            .map(|declaration| (declaration.terminal, declaration.span))
            .collect();
        if replaced.is_empty() {
            return Ok(());
        }
        let mut causes = DefaultCauses {
            replaced: &replaced,
            scopes: HashMap::new(),
        };
        for (trait_name, decl) in self.loaded_traits() {
            for sig in &decl.methods {
                let key = (trait_name.clone(), sig.name.clone());
                let Some(at) = self.default_cause(types.cluster, &mut causes, &key) else {
                    continue;
                };
                // Judged again for being determined, also where the trait has
                // no implementation (traits §2, "A later cluster can undo it").
                if let Some(read) = self.default_read(types, &key)?
                    && let Some(error) = undetermined_error(&decl, sig, &read)
                {
                    return Err(CranelispError::TypeError {
                        message: error.message().to_string(),
                        location: ErrorLocation::from_span(at),
                    });
                }
                for impl_type in self.implementing_types(&trait_name) {
                    let implemented_again = settled
                        .iter()
                        .any(|new| new.trait_name == trait_name && new.impl_type == impl_type);
                    if implemented_again {
                        continue;
                    }
                    if let Some(found) = self.default_disagreement(types, &key, &impl_type)? {
                        return Err(CranelispError::TypeError {
                            message: format!(
                                "the default `{}` of trait `{}` would have the type `{}`, but \
                                 the implementation for `{impl_type}` has `{}`",
                                sig.name, trait_name.name, found.fixed_type, found.method_type
                            ),
                            location: ErrorLocation::from_span(at),
                        });
                    }
                }
            }
        }
        Ok(())
    }

    /// Every trait the session holds that has a default with no written
    /// result, in display order.
    fn loaded_traits(&self) -> Vec<(FQTraitName, TraitDeclInfo)> {
        let modules: Vec<ModuleFullPath> = self
            .modules
            .iter()
            .map(|table| table.key().clone())
            .collect();
        let mut traits = Vec::new();
        for module in modules {
            self.for_each_in_module(&module, |_, binding| {
                if let Decl::Trait(record) = &binding.declaration
                    && record
                        .info
                        .methods
                        .iter()
                        .any(|sig| default_without_result(sig).is_some())
                {
                    traits.push((
                        FQTraitName::new(module.clone(), record.info.name.clone()),
                        record.info.clone(),
                    ));
                }
            });
        }
        traits.sort_by_key(|(name, _)| name.to_string());
        traits
    }

    /// The types the trait is implemented for, in display order.
    fn implementing_types(&self, trait_name: &FQTraitName) -> Vec<FQTypeName> {
        let mut types = Vec::new();
        self.for_each_in_module(&trait_name.module, |_, binding| {
            if let Decl::ImplShell(shell) = &binding.declaration
                && shell.trait_name == *trait_name
            {
                types.push(shell.impl_type.clone());
            }
        });
        types.sort_by_key(ToString::to_string);
        types
    }

    /// Where the cluster may have changed the type of the default `key`: the
    /// default's own body when its trait is entered again, or the declaration
    /// that replaces a live one the body names, directly or through the trait
    /// methods it names whose own defaults have no written result.
    fn default_cause(
        &self,
        cluster: &CheckState,
        causes: &mut DefaultCauses<'_>,
        key: &MethodKey,
    ) -> Option<Span> {
        let mut seen = HashSet::from([key.clone()]);
        let mut next = vec![key.clone()];
        while let Some(key) = next.pop() {
            let Some(decl) = self.trait_declaration(&key.0) else {
                continue;
            };
            let Some(sig) = unannotated_default(&decl, &key.1) else {
                continue;
            };
            let Some(body) = method_default_body(sig) else {
                continue;
            };
            if causes.replaced.contains_key(&method_identity(&key)) {
                return Some(body.span());
            }
            let home = &key.0.module;
            let state = if *home == cluster.current_module {
                cluster
            } else {
                causes
                    .scopes
                    .entry(home.clone())
                    .or_insert_with(|| CheckState::new(home.clone()))
            };
            let params: Vec<Symbol> = sig.params.iter().map(|(name, _)| name.clone()).collect();
            for reference in crate::program::free_references(&params, body) {
                let (Reference::Value(name, scope, span)
                | Reference::Constructor(name, scope, span)) = reference;
                let spelling = self.normalize_self_qualified(state, name.as_ref(), &scope);
                let Ok(terminals) = self.free_value_terminals(state, spelling, span) else {
                    continue;
                };
                for terminal in terminals.identities() {
                    let method = self.trait_method_key(&terminal);
                    let followed = method.as_ref().is_some_and(|(trait_name, member)| {
                        self.trait_declaration(trait_name)
                            .is_some_and(|decl| unannotated_default(&decl, member).is_some())
                    });
                    match method {
                        Some(method) if followed => {
                            if seen.insert(method.clone()) {
                                next.push(method);
                            }
                        }
                        _ => {
                            if let Some(at) = causes.replaced.get(&terminal) {
                                return Some(*at);
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn trait_declaration(&self, trait_name: &FQTraitName) -> Option<TraitDeclInfo> {
        match self
            .probe_module_entry_owned(&trait_name.module, trait_name.name.as_ref())?
            .declaration
        {
            Decl::Trait(record) => Some(record.info),
            _ => None,
        }
    }

    fn trait_method_record(&self, method: &FQSymbol) -> Option<TraitMethodRecord> {
        self.probe_module_entry_owned(&method.module, method.symbol.as_ref())?
            .trait_method()
            .cloned()
    }

    fn trait_method_key(&self, method: &FQSymbol) -> Option<MethodKey> {
        let record = self.trait_method_record(method)?;
        let (member, _) = self.trait_method_member(method, &record);
        Some((record.trait_name, member))
    }

    /// How the method `key` of the implementation for `impl_type` differs from
    /// the type its trait's default fixes there. `None` when it conforms, or
    /// when the default has a written result or fixes nothing.
    fn default_disagreement(
        &self,
        types: &mut DefaultTypes<'_>,
        key: &MethodKey,
        impl_type: &FQTypeName,
    ) -> Result<Option<Disagreement>, CranelispError> {
        let Some(default) = self.default_type(types, key)? else {
            return Ok(None);
        };
        let Some(method) = self.implementation_method_type(types.cluster, key, impl_type) else {
            return Ok(None);
        };
        if crate::overlap::method_conforms(&default, &method) {
            return Ok(None);
        }
        let of = |result: Type| Type::Fn(method.params.clone(), Box::new(result));
        let [method_type, fixed_type] = crate::message_types::message_types([
            &of(method.result.clone()),
            &of(crate::overlap::default_result_at(&default, &method)),
        ]);
        Ok(Some(Disagreement {
            method_type,
            fixed_type,
        }))
    }

    /// The settled type of an implementation's method, with what its target
    /// and its binding are in it.
    fn implementation_method_type(
        &self,
        state: &CheckState,
        key: &MethodKey,
        impl_type: &FQTypeName,
    ) -> Option<AnchoredType> {
        let (trait_name, method) = key;
        let record = self.trait_method_record(&method_identity(key))?;
        let writer = self.implementation_writer(trait_name, impl_type)?;
        let mangled = super::mangle_trait_method(trait_name, method.as_ref(), impl_type);
        let binding = self.probe_module_entry_owned(&writer, &mangled)?;
        let ty = &binding.callable()?.arm.scheme.ty;
        let receiver = Self::self_binding(&record, ty)?;
        let Type::Fn(params, result) = ty else {
            return None;
        };
        Some(AnchoredType {
            binding: self.impl_binding_type(state, trait_name, &receiver),
            receiver,
            params: params.clone(),
            result: (**result).clone(),
        })
    }

    /// The type the unannotated default `key` fixes (traits §2, step 1), its
    /// variables fresh. `None` when the method has no such default or the
    /// trait does not determine it.
    fn default_type(
        &self,
        types: &mut DefaultTypes<'_>,
        key: &MethodKey,
    ) -> Result<Option<AnchoredType>, CranelispError> {
        let Some(Read::Determined(ty)) = self.default_read(types, key)? else {
            return Ok(None);
        };
        let vars: Vec<TypeId> = ty.free_vars().into_iter().collect();
        let renaming = self.fresh_instantiation_subst(&vars);
        Ok(Some(ty.map(|part| apply(&renaming, part))))
    }

    /// The one reading of the default `key`, once for the cluster. `None`
    /// for a method with no unannotated default, and for one still being
    /// read: what a default calls only through itself stays open.
    fn default_read(
        &self,
        types: &mut DefaultTypes<'_>,
        key: &MethodKey,
    ) -> Result<Option<Read>, CranelispError> {
        if let Some(settled) = types.settled.get(key) {
            return Ok(settled.clone());
        }
        if let Some(index) = types.reading.iter().position(|reading| reading == key) {
            types.met = types.met.min(index);
            return Ok(None);
        }
        self.read_default(types, key)
    }

    /// Read the default `key`, and keep the answer unless it depends on one
    /// still being read.
    fn read_default(
        &self,
        types: &mut DefaultTypes<'_>,
        key: &MethodKey,
    ) -> Result<Option<Read>, CranelispError> {
        let depth = types.reading.len();
        let outer = std::mem::replace(&mut types.met, usize::MAX);
        types.reading.push(key.clone());
        let read = self.infer_default(types, key);
        types.reading.pop();
        let met = std::mem::replace(&mut types.met, outer);
        let read = read?;
        if met < depth {
            types.met = types.met.min(met);
        } else {
            types.settled.insert(key.clone(), read.clone());
        }
        Ok(read)
    }

    fn infer_default(
        &self,
        types: &mut DefaultTypes<'_>,
        key: &MethodKey,
    ) -> Result<Option<Read>, CranelispError> {
        let Some(decl) = self.trait_declaration(&key.0) else {
            return Ok(None);
        };
        let Some(sig) = unannotated_default(&decl, &key.1) else {
            return Ok(None);
        };
        self.infer_default_of(types, key, &decl, sig)
    }

    /// The live declaration `sig` of the default `key`, read as its new
    /// declaration is and against the same definitions, and not kept: the
    /// key names the new one.
    fn read_declared_default(
        &self,
        types: &mut DefaultTypes<'_>,
        key: &MethodKey,
        decl: &TraitDeclInfo,
        sig: &TraitMethodSig,
    ) -> Result<Option<Read>, CranelispError> {
        let outer = std::mem::replace(&mut types.met, usize::MAX);
        types.reading.push(key.clone());
        let read = self.infer_default_of(types, key, decl, sig);
        types.reading.pop();
        types.met = outer;
        read
    }

    fn infer_default_of(
        &self,
        types: &mut DefaultTypes<'_>,
        key: &MethodKey,
        decl: &TraitDeclInfo,
        sig: &TraitMethodSig,
    ) -> Result<Option<Read>, CranelispError> {
        let mut state = self.default_state(types.cluster, &key.0.module);
        match self.infer_default_in(types, &mut state, key, decl, sig) {
            Ok(read) => Ok(Some(read)),
            // A module to load is not an error of the body.
            Err(error) if state.pending_gap.is_some() || types.gap.is_some() => {
                types.gap = types.gap.take().or(state.pending_gap.take());
                Err(error)
            }
            Err(error @ CranelispError::TypeError { .. }) => Ok(Some(Read::Failed {
                message: error.message().to_string(),
                at: super::default_copy::template_span(&state, error.span()),
            })),
            Err(error) => Err(error),
        }
    }

    /// A state to read a default of `home` in: the cluster's definitions as
    /// they are settled when `home` is its module, and otherwise `home`'s own.
    fn default_state(&self, cluster: &CheckState, home: &ModuleFullPath) -> CheckState {
        let mut state = if *home == cluster.current_module {
            CheckState::over_cluster(cluster)
        } else {
            let mut state = CheckState::new(home.clone());
            self.rehydrate_live_overloads(&mut state);
            state
        };
        // The mark: no implementation is consulted (traits §3.6).
        state.reading = Some(super::DefaultReading::default());
        state
    }

    /// The one reading of a default (traits §2, "One reading"): its body
    /// inferred once, the implementing type, the binder and the written
    /// variables held, its work drained, and its verdict.
    fn infer_default_in(
        &self,
        types: &mut DefaultTypes<'_>,
        state: &mut CheckState,
        key: &MethodKey,
        decl: &TraitDeclInfo,
        sig: &TraitMethodSig,
    ) -> Result<Read, CranelispError> {
        let (receiver, receiver_var) = self.fresh_var_id();
        let binding = match &decl.head {
            TraitHead::ImplFixed(binder) => Some((binder.clone(), self.fresh_var_id().1)),
            TraitHead::Plain | TraitHead::Constructor(_) => None,
        };
        let target = ImplTarget::of_default(receiver.clone(), binding.clone());
        let signature = self.impl_method_signature(state, sig, &target, sig.span)?;
        let binder = binding.map(|(_, var)| var);
        let mut bounds = signature.bounds.clone();
        bounds.push((
            receiver_var,
            cranelisp_types::TraitBound {
                trait_name: key.0.clone(),
                binding: binder.map(Type::Var),
            },
        ));
        let held: HashSet<TypeId> = signature
            .scope
            .values()
            .copied()
            .chain(signature.bounds.iter().map(|(subject, _)| *subject))
            .chain(binder)
            .chain([receiver_var])
            .collect();
        for (subject, bound) in bounds {
            state
                .active_constraints
                .add(subject, bound.clone(), sig.span);
            state.body_constraints.add(subject, bound, sig.span);
        }
        state.abstract_vars.extend(held.iter().copied());
        if let Some(reading) = state.reading.as_mut() {
            reading.held.extend(held.iter().copied());
        }

        let Some(body) = method_default_body(sig) else {
            return Err(CranelispError::TypeError {
                message: format!("internal: `{}` has no default body", sig.name),
                location: ErrorLocation::from_span(sig.span),
            });
        };
        let mut body = body.clone();
        super::default_copy::respan_copy(&mut body, &mut state.default_copy_spans);
        let mut defn = Defn {
            name: sig.name.clone(),
            docstring: None,
            variants: vec![DefnVariant {
                params: sig
                    .params
                    .iter()
                    .map(|(name, _)| (name.clone(), None))
                    .collect(),
                body,
                span: sig.span,
            }],
            visibility: Visibility::Public,
            span: sig.span,
        };
        self.check_defn_body_with_types(
            state,
            &mut defn,
            &signature.param_types,
            &signature.ret_ty,
            crate::candidate_selection::BodySettlementScope::TopLevel,
            super::ExplicitTypesFrame::ImplementationMethod {
                written_var_scope: signature.scope,
                rigid_vars: held.clone(),
                held_vars: HashMap::new(),
                conformance: None,
            },
        )?;
        let bodies = (state.current_module == types.cluster.current_module).then_some(types.bodies);
        let mut read = HashSet::new();
        loop {
            self.settle_drain(state, bodies)?;
            if !self.read_waiting_defaults(types, state, key, &mut read)? {
                break;
            }
        }
        if let Some(ambiguous) = self.ambiguous_default_call(state) {
            return Ok(ambiguous);
        }
        let ty = AnchoredType {
            receiver,
            binding: binder.map(Type::Var),
            params: signature.param_types,
            result: signature.ret_ty,
        }
        .map(|part| apply(&state.subst, part));
        Ok(Self::verdict(state, ty))
    }

    /// An overloaded call left waiting with an argument the reading holds:
    /// the implementing type would choose its clause (traits §2, "An
    /// overloaded call"). The first in the text.
    fn ambiguous_default_call(&self, state: &CheckState) -> Option<Read> {
        let reading = state.reading.as_ref()?;
        state
            .pending_overload_resolutions
            .iter()
            .filter(|pending| {
                let args: Vec<Type> = pending
                    .arg_types
                    .iter()
                    .map(|arg| apply(&state.subst, arg))
                    .collect();
                let variants = state
                    .resolved_overloads
                    .get(&pending.base_name)
                    .map_or(&[][..], Vec::as_slice);
                matches!(
                    crate::program::select_unique_overload_variant(variants, &args),
                    crate::program::OverloadSelection::Ambiguous(_)
                ) && args.iter().any(|arg| {
                    cranelisp_types::free_vars(arg)
                        .iter()
                        .any(|var| reading.holds(*var))
                })
            })
            .map(|pending| {
                (
                    super::default_copy::template_span(state, pending.span),
                    pending,
                )
            })
            .min_by_key(|(call, _)| call.start)
            .map(|(call, pending)| Read::Ambiguous {
                call,
                family: Symbol::from(
                    pending
                        .base_name
                        .as_ref()
                        .rsplit('/')
                        .next()
                        .unwrap_or(pending.base_name.as_ref()),
                ),
            })
    }

    /// The verdict (traits §2): determined when the result holds no variable
    /// but the held ones.
    fn verdict(state: &CheckState, ty: AnchoredType) -> Read {
        let Some(reading) = state.reading.as_ref() else {
            return Read::Determined(ty);
        };
        let open: HashSet<TypeId> = cranelisp_types::free_vars(&ty.result)
            .into_iter()
            .filter(|var| !reading.held.contains(var))
            .collect();
        if open.is_empty() && !reading.whole {
            return Read::Determined(ty);
        }
        if reading.whole {
            return Read::Undetermined(Reason::NothingFixes);
        }
        let from_use = reading.open_uses.iter().find(|(result, _)| {
            cranelisp_types::free_vars(&apply(&state.subst, result))
                .iter()
                .any(|var| open.contains(var))
        });
        if let Some((_, reason)) = from_use {
            return Read::Undetermined(reason.clone());
        }
        let part = open
            .iter()
            .any(|var| reading.unknown.get(var) == Some(&super::Unknown::PartOfImplementingType));
        Read::Undetermined(if part {
            Reason::PartOfImplementingType
        } else {
            Reason::NothingFixes
        })
    }

    /// Give each trait-method use the drain left the result its declaration
    /// or its own default fixes, at any receiver: no implementation is read
    /// (traits §3.6). Each use is read once; returns whether any was. A use
    /// whose result neither fixes is recorded with the reason.
    fn read_waiting_defaults(
        &self,
        types: &mut DefaultTypes<'_>,
        state: &mut CheckState,
        own: &MethodKey,
        read: &mut HashSet<Span>,
    ) -> Result<bool, CranelispError> {
        let waiting: Vec<Span> = state
            .waiting_trait_uses
            .iter()
            .map(|use_| use_.reference)
            .chain(
                state
                    .pending_auto_curry
                    .iter()
                    .chain(&state.deferred_auto_curry)
                    .filter_map(|curry| curry.6),
            )
            .filter(|reference| !read.contains(reference))
            .collect();
        for reference in &waiting {
            read.insert(*reference);
            let Some(VarRef::Global(method)) = state.method_resolutions.var_refs.get(reference)
            else {
                continue;
            };
            let Some(record) = self.trait_method_record(method) else {
                continue;
            };
            let (member, _) = self.trait_method_member(method, &record);
            let key = (record.trait_name.clone(), member.clone());
            let used = |state: &CheckState| self.use_type(state, *reference, &record);
            let Some(at) = used(state) else {
                continue;
            };
            let before = types.met;
            let found = self.default_read(types, &key)?;
            let reason = match found {
                Some(Read::Determined(_)) => None,
                // What this default reaches only through a default still
                // being read, and nothing else fixes: a cycle.
                _ if types.met < before => Some(Reason::Cycle {
                    called: member.clone(),
                    own: own.1.clone(),
                }),
                // Neither the declaration nor a default of its own: what
                // the method returns is the declaration's.
                None => Some(Reason::OtherTrait {
                    method: member.clone(),
                    trait_name: record.trait_name.name.to_string(),
                }),
                Some(Read::Undetermined(reason)) => Some(reason),
                Some(Read::Ambiguous { .. } | Read::Failed { .. }) => Some(Reason::NothingFixes),
            };
            if let Some(reason) = reason {
                if let Some(reading) = state.reading.as_mut() {
                    reading.open_uses.push((at.result, reason));
                }
                continue;
            }
            let Some(default) = self.default_type(types, &key)? else {
                continue;
            };
            let Some(used) = used(state) else { continue };
            self.unify(
                state,
                crate::checker::Expected(&crate::overlap::default_result_at(&default, &used)),
                crate::checker::Actual(&used.result),
                *reference,
            )?;
        }
        Ok(!waiting.is_empty())
    }

    /// The type of the trait-method use at `reference`, with its receiver and
    /// the binding a bound holds for it.
    fn use_type(
        &self,
        state: &CheckState,
        reference: Span,
        record: &TraitMethodRecord,
    ) -> Option<AnchoredType> {
        let ty = self.apply_subst(state, state.expr_types.get(&reference)?);
        let receiver = Self::self_binding(record, &ty)?;
        let binding = match receiver {
            Type::Var(subject) => self.held_binding(state, subject, &record.trait_name),
            _ => None,
        };
        let Type::Fn(params, result) = ty else {
            return None;
        };
        Some(AnchoredType {
            receiver,
            binding,
            params,
            result: *result,
        })
    }

    /// The uses in `body` of a trait method with an unannotated default whose
    /// receiver is still a variable (traits §3.8). None in a default's
    /// reading, which reads such uses itself.
    pub(crate) fn default_result_uses(
        &self,
        state: &CheckState,
        body: &Expr,
    ) -> Vec<crate::checker::WaitingTraitUse> {
        if state.reading.is_some() {
            return Vec::new();
        }
        crate::infer::references_with_sites(body)
            .into_iter()
            .filter(|(_, _, reference)| {
                let Some(VarRef::Global(method)) = state.method_resolutions.var_refs.get(reference)
                else {
                    return false;
                };
                self.unannotated_method(method).is_some_and(|record| {
                    self.use_type(state, *reference, &record)
                        .is_some_and(|used| matches!(used.receiver, Type::Var(_)))
                })
            })
            .map(|(name, site, reference)| crate::checker::WaitingTraitUse {
                name,
                site,
                reference,
            })
            .collect()
    }

    /// The record of `method` when it is a trait method with an unannotated
    /// default.
    fn unannotated_method(&self, method: &FQSymbol) -> Option<TraitMethodRecord> {
        let record = self.trait_method_record(method)?;
        let (member, _) = self.trait_method_member(method, &record);
        let decl = self.trait_declaration(&record.trait_name)?;
        unannotated_default(&decl, &member)?;
        Some(record)
    }

    /// The drain's step between its first and second (traits §3.8): each use
    /// of a method with an unannotated default whose receiver nothing has
    /// decided has the result that default fixes. All are judged before any
    /// is changed; one whose default is not yet determined waits. Returns
    /// whether any was given its result.
    pub(crate) fn read_default_results(
        &self,
        state: &mut CheckState,
        bodies: Option<&BodyLedger>,
    ) -> Result<bool, CranelispError> {
        if state.reading.is_some() || state.default_result_uses.is_empty() {
            return Ok(false);
        }
        let uses = std::mem::take(&mut state.default_result_uses);
        let snapshot = CheckState::over_cluster(state);
        let empty = BodyLedger::default();
        let mut types = DefaultTypes {
            cluster: &snapshot,
            bodies: bodies.unwrap_or(&empty),
            settled: HashMap::new(),
            reading: Vec::new(),
            met: usize::MAX,
            gap: None,
        };
        let mut fixed = Vec::new();
        let mut waiting = Vec::new();
        for use_ in uses {
            let Some(VarRef::Global(method)) = state
                .method_resolutions
                .var_refs
                .get(&use_.reference)
                .cloned()
            else {
                continue;
            };
            let Some(record) = self.unannotated_method(&method) else {
                continue;
            };
            let Some(used) = self.use_type(state, use_.reference, &record) else {
                continue;
            };
            // A receiver the drain decided selects its implementation.
            if !matches!(used.receiver, Type::Var(_)) {
                continue;
            }
            let (member, _) = self.trait_method_member(&method, &record);
            let read = self.without_lookup_dependencies(|| {
                self.default_type(&mut types, &(record.trait_name.clone(), member))
            });
            match read {
                Ok(Some(default)) => fixed.push((
                    crate::overlap::default_result_at(&default, &used),
                    used.result,
                    use_.reference,
                )),
                Ok(None) | Err(_) => waiting.push(use_),
            }
        }
        state.default_result_uses = waiting;
        let progress = !fixed.is_empty();
        for (fixed, result, reference) in fixed {
            state.rigid_where_written(reference, |state| {
                self.unify(
                    state,
                    crate::checker::Expected(&fixed),
                    crate::checker::Actual(&result),
                    reference,
                )
            })?;
        }
        Ok(progress)
    }

    /// The binding a bound by `trait_name` holds for the variable `subject`.
    fn held_binding(
        &self,
        state: &CheckState,
        subject: TypeId,
        trait_name: &FQTraitName,
    ) -> Option<Type> {
        // One order, whatever the stores' (traits §7.0.11).
        let mut held: Vec<_> = state
            .active_constraints
            .all()
            .chain(state.body_constraints.all())
            .filter(|(var, _)| apply(&state.subst, &Type::Var(**var)) == Type::Var(subject))
            .collect();
        held.sort_by_key(|(var, _)| **var);
        held.into_iter()
            .flat_map(|(_, bounds)| bounds)
            .find(|bound| bound.trait_name == *trait_name)
            .and_then(|bound| bound.binding.as_ref())
            .map(|binding| apply(&state.subst, binding))
    }
}

/// The refusal of a default the trait does not determine (traits §2, "The
/// message"), or `None` for one it does.
fn undetermined_error(
    decl: &TraitDeclInfo,
    sig: &TraitMethodSig,
    read: &Read,
) -> Option<CranelispError> {
    let refusal = |message: String, at: Span| CranelispError::TypeError {
        message,
        location: ErrorLocation::from_span(at),
    };
    let trait_name = &decl.name;
    let method = &sig.name;
    match read {
        Read::Determined(_) => None,
        Read::Failed { message, at } => Some(refusal(message.clone(), *at)),
        Read::Ambiguous { call, family } => Some(refusal(
            format!(
                "trait `{trait_name}`: its default `{method}` calls `{family}`, whose clause \
                 would be chosen by the implementing type, so the trait cannot choose it. \
                 Write the type of the argument, as `({family} :primitives/Int …)`, or \
                 qualify a clause's function"
            ),
            *call,
        )),
        Read::Undetermined(reason) => {
            let params: Vec<&str> = sig.params.iter().map(|(name, _)| name.as_ref()).collect();
            let repair = match &decl.head {
                TraitHead::ImplFixed(binder) => format!("write its parameter `:{binder}`"),
                TraitHead::Plain | TraitHead::Constructor(_) => {
                    "give the trait a parameter and write that".to_string()
                }
            };
            let at = method_default_body(sig).map_or(sig.span, Expr::span);
            Some(refusal(
                format!(
                    "trait `{trait_name}`: nothing in the trait determines what its default \
                     `{method}` returns: {reason}. Write the type before the body, as \
                     `({method} [{}] :primitives/String …)`, or {repair}",
                    params.join(" ")
                ),
                at,
            ))
        }
    }
}

/// Whether two readings of a default have one type: equal after the
/// implementing type, the binder and the written variables of the one are
/// renamed to those of the other (traits §2, "What is compared"). Bounds are
/// not compared: what a body requires is each implementation's.
fn same_default_type(old: &AnchoredType, new: &AnchoredType) -> bool {
    let mut renaming = super::registry::Renaming::default();
    renaming.types(&old.receiver, &new.receiver)
        && match (&old.binding, &new.binding) {
            (Some(old), Some(new)) => renaming.types(old, new),
            (None, None) => true,
            _ => false,
        }
        && old.params.len() == new.params.len()
        && old
            .params
            .iter()
            .zip(&new.params)
            .all(|(old, new)| renaming.types(old, new))
        && renaming.types(&old.result, &new.result)
}

/// The identity a trait method's declaration has in the trait's home.
fn method_identity((trait_name, method): &MethodKey) -> FQSymbol {
    FQSymbol {
        module: trait_name.module.clone(),
        symbol: member_key(trait_name.name.as_ref(), method.as_ref()),
    }
}

/// The search for the defaults a cluster may have changed.
struct DefaultCauses<'r> {
    /// Each live declaration the cluster writes again, and where.
    replaced: &'r HashMap<FQSymbol, Span>,
    /// A state to resolve names in, for each trait's home but the cluster's.
    scopes: HashMap<ModuleFullPath, CheckState>,
}

#[cfg(test)]
mod caller_tests;
#[cfg(test)]
mod determined_tests;
#[cfg(test)]
mod tests;
