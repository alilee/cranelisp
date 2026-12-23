//! A new default is refused when a live implementation could not inherit it
//! (`design/typecheck/traits.md` §3.10).
//!
//! When a cluster enters a live `deftrait` again, each live implementation
//! that inherits one of its defaults makes the copy again and checks it as its
//! `impl` would: a trial, by the ordinary steps of one cluster, in a fresh
//! state whose writes go to a copy of the cluster's staging table, which is
//! dropped. Nothing of a trial is published.

use std::cell::RefCell;

use cranelisp_types::{
    Decl, FQSymbol, FQTraitName, FQTypeName, ImplMethodSource, ModuleFullPath, ReferenceScope,
    Span, Symbol, TopLevel, TraitBound, TraitDeclInfo, TraitHead, TraitImpl, TraitName, TraitRef,
    Type, TypeExpr, TypeName, TypeRef, WrittenTraitImpl,
};

use super::method_default_body;
use crate::checker::{CheckState, LookupDependencyCollector, TypeCheckEnv};
use crate::program::ModuleCheckAccumulator;
use crate::result::CheckError;

/// The live implementation a trial makes one inherited default of again,
/// read where it is: its target and bounds, its binding, and its record.
#[derive(Clone, Debug)]
pub(crate) struct InheritanceTrial {
    /// The inherited method whose default is made again.
    pub(super) method: Symbol,
    /// The live target, with the bounds its methods' schemes put on it.
    pub(super) target: Type,
    pub(super) bounds: Vec<(Type, TraitBound)>,
    /// For an impl-fixed trait, the binding the implementation fixes.
    pub(super) binding: Option<Type>,
    /// The implementation's record, from its writer.
    pub(super) record: WrittenTraitImpl,
}

/// One live inheritor of a re-entered trait.
struct Inheritor {
    impl_type: FQTypeName,
    writer: ModuleFullPath,
    record: WrittenTraitImpl,
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Refuse the cluster where a `deftrait` it enters again has a default
    /// that a live implementation inherits and could not inherit as it is
    /// now (traits §3.10). With no staging table there is nothing to check.
    /// The first failure is reported, by module path, then target, then
    /// method order.
    pub(crate) fn check_live_inheritors(
        &self,
        state: &CheckState,
        program: &[TopLevel],
    ) -> Result<(), CheckError> {
        let Some(staging) = &self.staging else {
            return Ok(());
        };
        let home = state.current_module.clone();
        for form in program {
            let TopLevel::TraitDecl(written) = form else {
                continue;
            };
            let trait_name = FQTraitName::new(home.clone(), written.name.clone());
            let identity = FQSymbol {
                module: home.clone(),
                symbol: Symbol::from(written.name.as_ref()),
            };
            if !self.replaces_live(&identity) {
                continue;
            }
            let Some(decl) = self.staged_trait(&trait_name) else {
                continue;
            };
            if matches!(decl.head, TraitHead::Constructor(_)) {
                continue;
            }
            for inheritor in self.live_inheritors(state, &trait_name) {
                for sig in &decl.methods {
                    let inherits = inheritor.record.methods.iter().any(|method| {
                        method.name == sig.name && method.source == ImplMethodSource::Inherited
                    });
                    let Some(body) = method_default_body(sig).filter(|_| inherits) else {
                        continue;
                    };
                    let Some((target, bounds)) =
                        self.live_target_and_bounds(&trait_name, &inheritor.impl_type)
                    else {
                        continue;
                    };
                    let binding = match &decl.head {
                        TraitHead::ImplFixed(_) => {
                            self.impl_binding_type(state, &trait_name, &target)
                        }
                        TraitHead::Plain | TraitHead::Constructor(_) => None,
                    };
                    let trial = InheritanceTrial {
                        method: sig.name.clone(),
                        target,
                        bounds,
                        binding,
                        record: inheritor.record.clone(),
                    };
                    let copy = (**staging.cell.borrow()).clone();
                    self.try_inheritance(state, copy, &trait_name, trial, body.span())
                        .map_err(|error| {
                            inheritance_refusal(
                                &trait_name,
                                &inheritor,
                                &sig.name,
                                &home,
                                body.span(),
                                error,
                            )
                        })?;
                }
            }
        }
        Ok(())
    }

    /// The trait as this cluster declares it: the staging table's record.
    fn staged_trait(&self, trait_name: &FQTraitName) -> Option<TraitDeclInfo> {
        match self
            .probe_module_entry_owned(&trait_name.module, trait_name.name.as_ref())?
            .declaration
        {
            Decl::Trait(record) => Some(record.info),
            _ => None,
        }
    }

    /// The live implementations of `trait_name` that this cluster does not
    /// enter again, by their writer's module path, then their target.
    fn live_inheritors(&self, state: &CheckState, trait_name: &FQTraitName) -> Vec<Inheritor> {
        let mut shells = Vec::new();
        if let Some(live) = self.modules.get(&trait_name.module) {
            for (_, binding) in live.all_symbols() {
                if let Decl::ImplShell(shell) = &binding.declaration
                    && shell.trait_name == *trait_name
                {
                    shells.push((shell.impl_type.clone(), shell.impl_module.clone()));
                }
            }
        }
        let mut inheritors: Vec<Inheritor> = shells
            .into_iter()
            .filter(|(impl_type, _)| {
                !state
                    .cluster_targets
                    .iter()
                    .any(|held| held.trait_name == *trait_name && held.constructor == *impl_type)
            })
            .filter_map(|(impl_type, writer)| {
                let record = self
                    .modules
                    .get(&writer)?
                    .written_trait_impl(&impl_type, trait_name)
                    .cloned()?;
                Some(Inheritor {
                    impl_type,
                    writer,
                    record,
                })
            })
            .collect();
        inheritors.sort_by_key(|inheritor| {
            (
                inheritor.writer.to_string(),
                inheritor.impl_type.to_string(),
            )
        });
        inheritors
    }

    /// Make one inherited default of a live implementation again and check
    /// it as its `impl` would, in a fresh state whose current module is the
    /// trait's home and whose writes go to `copy`, which is dropped.
    fn try_inheritance(
        &self,
        cluster: &CheckState,
        mut copy: cranelisp_types::SymbolTable<C, L>,
        trait_name: &FQTraitName,
        trial: InheritanceTrial,
        span: Span,
    ) -> Result<(), CheckError> {
        let home = trait_name.module.clone();
        let impl_type = trial.record.impl_type.clone();
        let form = TopLevel::TraitImpl(TraitImpl {
            trait_name: TraitRef {
                module: Some(home.clone()),
                name: TraitName::from(trait_name.name.as_ref()),
                scope: ReferenceScope::Enclosing,
            },
            head_con_var: None,
            target: TypeExpr::Named(TypeRef {
                module: Some(impl_type.module.clone()),
                name: TypeName::from(impl_type.name.as_ref()),
                scope: ReferenceScope::Enclosing,
            }),
            type_constraints: Vec::new(),
            methods: Vec::new(),
            span,
        });
        let outcome = {
            let cell = RefCell::new(&mut copy);
            let dependencies = LookupDependencyCollector::default();
            let env = TypeCheckEnv::new_with_staging(
                self.modules,
                self.next_id,
                home.clone(),
                &cell,
                &dependencies,
                self.module_aliases,
                self.prelude_fallback,
            );
            // The cluster's own families with the live ones: the copy is
            // checked against the cluster's definitions as they are settled.
            let mut state = CheckState::over_cluster(cluster);
            state.inheritance_trial = Some(trial);
            let mut accumulator = ModuleCheckAccumulator::new();
            let mut frame = super::ImplShellFrame::default();
            let program = [form];
            let outcome = crate::form::check_cluster(
                &env,
                &mut state,
                &mut accumulator,
                &program,
                &mut frame,
            );
            // Nothing of a trial is kept.
            let closed = env.close_impl_shell_frame(&mut state, frame, false);
            let outcome = match (outcome, closed) {
                (Err(error), _) => Err(error),
                (Ok(_), Err(refusal)) => Err(crate::form::map_cranelisp_error(refusal)),
                (Ok(result), Ok(())) => Ok(result),
            };
            super::relocate_check_outcome(&state, outcome).map(|_| ())
        };
        for shell in copy.take_staged_impl_shells() {
            let _ = copy.rollback_trait_impl_shell(shell);
        }
        outcome
    }
}

/// The refusal of a trait edit that `inheritor` could not inherit, at the
/// place in the new default's body where its trial failed, or at the body.
fn inheritance_refusal(
    trait_name: &FQTraitName,
    inheritor: &Inheritor,
    method: &Symbol,
    home: &ModuleFullPath,
    body: Span,
    error: CheckError,
) -> CheckError {
    let (reason, at) = match error {
        CheckError::TypeError { message, location } => (message, location.span),
        other => return other,
    };
    let at = if at.start >= body.start && at.end <= body.end && at != Span::SYNTHETIC {
        at
    } else {
        body
    };
    let place = if inheritor.writer == *home {
        String::new()
    } else {
        format!(" in module `{}`", inheritor.writer)
    };
    CheckError::TypeError {
        message: format!(
            "trait `{}` cannot take this default: the implementation for `{}`{place} \
             inherits `{method}` and could not inherit this one: {reason}. The trait and its \
             implementations are unchanged. Write `{method}` in that implementation first, \
             or keep a default that it can inherit",
            trait_name.name, inheritor.impl_type
        ),
        location: cranelisp_types::ErrorLocation::from_span(at),
    }
}

#[cfg(test)]
mod tests;
