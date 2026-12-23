//! Declaration-time check of default method bodies (spec §7.1.5, S127-Q6).
//!
//! An undefined name in a default body is an error at the `deftrait`, once
//! the trait's module or REPL turn completes, wherever the trait is
//! implemented, inherited, overridden or not at all. The cluster is that
//! completed unit, so the check runs when its registration is complete
//! (`program/register.rs::register_cluster`), before any body is checked:
//! every name the cluster defines is in scope, a later REPL turn's are not,
//! and no inheriting implementation is checked before the declaration
//! refuses, so the name is reported once, at the declaration. Names resolve
//! in the trait's own module (S127-Q5), by inference's own classifiers: a
//! free value by [`TypeCheckEnv::classify_free_value`], the one decision
//! `infer_var` acts on, and a pattern's constructor by
//! [`TypeCheckEnv::classify_pattern_constructor`]. Binders scope as the
//! body-check order scopes them ([`crate::program::free_references`]).
//! Typing stays per implementation: only definedness is checked here.

use cranelisp_types::{CranelispError, Decl, ErrorLocation, Symbol, TopLevel, TraitRecord};

use super::method_default_body;
use crate::checker::{CheckState, TypeCheckEnv};
use crate::infer::{FreeValue, PatternConstructor};
use crate::program::Reference;

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Refuse the first undefined name, in form and source order, in the
    /// default bodies of the cluster's trait declarations.
    pub(crate) fn check_default_body_names(
        &self,
        state: &mut CheckState,
        forms: &[TopLevel],
    ) -> Result<(), CranelispError> {
        for form in forms {
            let TopLevel::TraitDecl(decl) = form else {
                continue;
            };
            let Some(cranelisp_types::Binding {
                declaration: Decl::Trait(TraitRecord { info, .. }),
                ..
            }) = self.probe_module_entry_owned(&state.current_module, decl.name.as_ref())
            else {
                continue;
            };
            for method in &info.methods {
                let Some(body) = method_default_body(method) else {
                    continue;
                };
                let params: Vec<Symbol> =
                    method.params.iter().map(|(name, _)| name.clone()).collect();
                for reference in crate::program::free_references(&params, body) {
                    let (name, span, gap) = match reference {
                        Reference::Value(name, scope, span) => {
                            let spelling =
                                self.normalize_self_qualified(state, name.as_ref(), &scope);
                            match self.classify_free_value(state, spelling, span) {
                                FreeValue::Undefined => (name, span, None),
                                FreeValue::Gap(gap) => (name, span, Some(gap)),
                                _ => continue,
                            }
                        }
                        Reference::Constructor(name, scope, span) => {
                            match self.classify_pattern_constructor(
                                state,
                                &scope,
                                name.as_ref(),
                                span,
                            ) {
                                PatternConstructor::Undefined => (name, span, None),
                                PatternConstructor::Gap(gap) => (name, span, Some(gap)),
                                PatternConstructor::Defined => continue,
                            }
                        }
                    };
                    // A gap lifts the error to a load and a retry.
                    if gap.is_some() {
                        state.pending_gap = gap;
                    }
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "undefined name `{name}` in the default body of `{}.{}`",
                            decl.name, method.name
                        ),
                        location: ErrorLocation::from_span(span),
                    });
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
