use cranelisp_types::{
    CranelispError, Decl, ErrorLocation, FQSymbol, FQTraitName, JitSymbol, ResolvedCall, Span,
    Symbol, TraitMethodRecord, TraitMethodSig, Type,
};

use super::*;
use crate::checker::{CheckState, DottedMember, PendingDispatch, TypeCheckEnv};

// ---------------------------------------------------------------------------
// Method Resolution
// ---------------------------------------------------------------------------

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Try to resolve a call as a trait method.
    ///
    /// Returns Some(ResolvedCall::TraitMethod) if the callee is a trait method
    /// and the argument types resolve to a concrete impl.
    /// Returns None if the callee is not a trait method.
    ///
    /// Any written spelling of the method (`w`, `HasW.w`, `m/w`) resolves
    /// once to its canonical declaration, and dispatch reads only that
    /// declaration (spec §7.4.2a). A dotted spelling resolves only through the
    /// dotted core, so a rejected parent (ambiguous or inaccessible) is an
    /// error rather than a dispatch through the literal `Trait.method` key.
    pub(crate) fn try_resolve_trait_method(
        &self,
        state: &mut CheckState,
        callee_name: &Symbol,
        arg_types: &[Type],
        span: Span,
    ) -> Result<Option<PendingDispatch>, CranelispError> {
        let resolved = match DottedMember::parse(callee_name.as_ref()) {
            Some(dotted) => self.dotted_member_identity(state, dotted, span)?,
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
        self.try_resolve_trait_method_decl(state, &canonical, &record, arg_types, span)
    }

    /// Resolve an already-selected canonical trait-method declaration without
    /// re-running cardinality on its contested source spelling.
    pub(crate) fn try_resolve_selected_trait_method(
        &self,
        state: &mut CheckState,
        selected: &FQSymbol,
        arg_types: &[Type],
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
        self.try_resolve_trait_method_decl(state, selected, &record, arg_types, span)
    }

    /// What the method's scheme binds its `self` variable to at this call
    /// (`traits.md` §7 step 2): the scheme's one variable constrained by its
    /// own trait, matched against the argument types present, position by
    /// position, then against the call's recorded result type. A binding with
    /// a receiver identity is preferred; `None` defers the call.
    fn self_binding(
        &self,
        state: &CheckState,
        record: &TraitMethodRecord,
        arg_types: &[Type],
        span: Span,
    ) -> Option<Type> {
        let mut self_vars = record
            .scheme
            .constraints
            .iter()
            .filter(|(_, traits)| traits.contains(&record.trait_name))
            .map(|(var, _)| *var);
        let self_var = self_vars.next()?;
        if self_vars.next().is_some() {
            return None;
        }
        let Type::Fn(params, result) = &record.scheme.ty else {
            return None;
        };
        let recorded_result = state
            .expr_types
            .get(&span)
            .map(|ty| self.apply_subst(state, ty));
        params
            .iter()
            .zip(
                arg_types
                    .iter()
                    .map(|argument| self.apply_subst(state, argument)),
            )
            .chain(recorded_result.map(|ty| (result.as_ref(), ty)))
            .filter_map(|(declared, actual)| bind_var(self_var, declared, &actual))
            .find(|binding| receiver_identity(binding).is_some())
    }

    /// The member name and declared signature of the trait method stored at
    /// `canonical`. The name is the member segment of its `Trait.method` key;
    /// the signature is read off the trait declaration at the trait's home.
    fn trait_method_member(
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
        arg_types: &[Type],
        span: Span,
    ) -> Result<Option<PendingDispatch>, CranelispError> {
        let trait_name = &record.trait_name.name;
        let trait_defining_module = &record.trait_name.module;
        let (callee_name, method_sig) = self.trait_method_member(canonical, record);
        let callee_name = &callee_name;
        // Step 2 (defect 1076): a higher-kinded method dispatches on its
        // recorded constructor-bearing parameter; any other method on what its
        // own scheme binds `self` to at this call. No default position.
        let resolved_arg = match method_sig
            .as_ref()
            .and_then(|method| method.hkt_param_index)
        {
            Some(index) => match arg_types.get(index) {
                Some(argument) => self.apply_subst(state, argument),
                None => return Ok(None),
            },
            None => match self.self_binding(state, record, arg_types, span) {
                Some(binding) => binding,
                None => return Ok(None),
            },
        };

        // A non-nominal head (still a variable) defers resolution; batch mode
        // catches it during monomorphisation.
        let Some(receiver) = receiver_identity(&resolved_arg) else {
            return Ok(None);
        };
        let impl_type_name = receiver.name.clone();

        // D2: the method reference already names the trait's home, where D45
        // writes every impl shell, so the impl is one keyed read there — no
        // bare re-resolution of the trait (a method-only import has no
        // in-scope trait name, §7.11.2(e)).
        let fq_trait_name = FQTraitName::new(trait_defining_module.clone(), trait_name.clone());
        let Some(shell) = self.impl_shell(&fq_trait_name, &receiver) else {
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
        let mangled = mangle_trait_method(trait_name.as_ref(), callee_name.as_ref(), &receiver);

        Ok(Some(PendingDispatch::Resolved(ResolvedCall::TraitMethod {
            trait_name: fq_trait_name,
            method_name: callee_name.clone(),
            impl_type: receiver,
            mangled_name: JitSymbol::from(mangled.as_str()),
            impl_module: shell.impl_module,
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

    /// Whether a settled type satisfies `fq_trait`, judged by the type's head
    /// (`design/typecheck/typecheck.md` §9.2.1). A nominal head satisfies it
    /// exactly when the trait's home holds an impl shell keyed by that head's
    /// identity (§9.1.1); a function type implements no trait (spec §3.3.3); a
    /// variable or constructor-variable head is not yet determined. The
    /// declared-bound settlement check and instance verification both judge
    /// through this step.
    pub(crate) fn trait_satisfaction(
        &self,
        fq_trait: &FQTraitName,
        ty: &Type,
    ) -> TraitSatisfaction {
        match ty {
            Type::Int | Type::Bool | Type::String | Type::Float | Type::ADT(..) => {
                match receiver_identity(ty)
                    .and_then(|receiver| self.impl_shell(fq_trait, &receiver))
                {
                    Some(_) => TraitSatisfaction::Satisfied,
                    None => TraitSatisfaction::Unsatisfied,
                }
            }
            Type::Fn(..) => TraitSatisfaction::Unsatisfied,
            Type::Var(_) | Type::TyConApp(..) => TraitSatisfaction::Undetermined,
        }
    }
}

/// The verdict of [`TypeCheckEnv::trait_satisfaction`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TraitSatisfaction {
    Satisfied,
    Unsatisfied,
    /// The head is still a variable; an instantiation decides it later.
    Undetermined,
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
    /// Return the dispatch type for a **nullary return-type-polymorphic** trait
    /// method — one with no parameter to dispatch on, whose `self` lives in the
    /// return position (e.g. `(deftrait T (z [] self))`, `(default)`, `(zero)`).
    ///
    /// Returns `Some(concrete_return_type)` ONLY when BOTH hold:
    /// 1. the method's declared `ret_type` references `Self` (so the return type
    ///    *is* the impl type — dispatching on it is sound), AND
    /// 2. the call's return type recorded at `span` is concrete after subst.
    ///
    /// Returns `None` otherwise (not a Self-returning method, or the return type
    /// is still an unresolved var). The caller treats `None` as "cannot resolve
    /// here, defer". This is what lets the call-context type (`(add-i64 (z) 5)`
    /// fixing `(z)` to `Int`) select the concrete impl when there is no argument
    /// to dispatch on.
    ///
    /// `selected` is the canonical declaration the callee resolved to, so every
    /// spelling of the method (`z`, `Zero.z`, `m/z`) reads the same declaration
    /// (spec §8.6.5).
    pub(crate) fn method_return_dispatch_type(
        &self,
        state: &CheckState,
        selected: &FQSymbol,
        span: Span,
    ) -> Option<Type> {
        if !self.method_self_in_return(selected) {
            return None;
        }
        // The same structural binding dispatch reads (`traits.md` §7 step 2,
        // defect 1076): `self` matched in the recorded result wherever it
        // occurs, `(Fn [self] Int)` included. A still-unbound `self` means the
        // call context has not fixed it yet — defer.
        let record = match self
            .probe_module_entry_owned(&selected.module, selected.symbol.as_ref())?
            .declaration
        {
            Decl::TraitMethod(record) => record,
            _ => return None,
        };
        self.self_binding(state, &record, &[], span)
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
