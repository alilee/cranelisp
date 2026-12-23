//! `#[cfg(test)]` in-crate pipeline driver (`check_via_forms`) — retains
//! the display-bearing `CheckResult` for in-crate test assertions; the
//! production path routes through `check_forms` in `form.rs`.

use super::*;
use cranelisp_types::{CompileContext, DisplayInfo, EXPRESSION_WRAPPER};

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Drive the cluster pipeline over a `TopLevel` slice and return the
    /// display-bearing `CheckResult`.
    ///
    /// Mirrors `check_forms`'s internal Pass 1 / Pass 2 / finalize ordering.
    /// `Expr` variants are wrapped in a synthetic zero-arg `Defn` named
    /// [`EXPRESSION_WRAPPER`] so they flow through the same passes as regular definitions.
    /// Used by in-crate test fixtures only — the production path is the
    /// `check_forms` free function in `form.rs`.
    #[cfg(test)]
    #[must_use = "check result contains display info needed by REPL-display tests"]
    pub(crate) fn check_via_forms(
        &self,
        state: &mut CheckState,
        program: &[TopLevel],
        ctx: &CompileContext,
        strategy: ModuleStrategy,
    ) -> Result<CheckResult, CranelispError> {
        // The cluster frame, closed on the one exit as `check_forms` closes
        // it (row SH-1). The driver then stands in for the binary and
        // publishes the held shells of a live-mode check; a staging table it
        // was handed keeps them, for its caller.
        let mut frame = crate::traits::ImplShellFrame::default();
        let outcome = self.check_via_forms_in_frame(state, program, ctx, strategy, &mut frame);
        let outcome = self.close_impl_shell_frame_with(state, frame, outcome);
        // As at `check_forms`' exit: a diagnostic inside an inherited
        // default's copy is reported at its template (traits.md §4.2).
        let outcome = match outcome {
            Ok(mut result) => {
                crate::traits::relocate_warnings(state, &mut result.warnings);
                Ok(result)
            }
            Err(error) => Err(crate::traits::relocate_to_template(state, error)),
        };
        if outcome.is_ok() && self.staging.is_none() {
            crate::checker::test_support::publish_held_impl_shells(
                &mut self.current_symbol_table_mut(state),
            );
        }
        outcome
    }

    #[cfg(test)]
    fn check_via_forms_in_frame(
        &self,
        state: &mut CheckState,
        program: &[TopLevel],
        ctx: &CompileContext,
        strategy: ModuleStrategy,
        frame: &mut crate::traits::ImplShellFrame<C>,
    ) -> Result<CheckResult, CranelispError> {
        // Ensure the module's symbol table exists (DashMap interior mutation).
        self.ensure_module_exists(&ctx.module);

        // Set the module on the caller-owned state.
        state.current_module = ctx.module.clone();

        // Build a working copy of the program with Expr variants wrapped
        // as synthetic zero-arg Defns.
        let working_program = Self::wrap_exprs_as_defns(program);

        // Create per-module accumulator
        let mut accumulator = ModuleCheckAccumulator::new();

        let pending = self.register_cluster(state, &working_program, &mut accumulator, frame)?;

        // Pass 2, as `check_forms`: bodies in dependency order, each group's
        // implementations first.
        self.check_cluster_bodies(state, &working_program, pending, &mut accumulator, frame)?;

        // Finalize: run post-passes (generalization, overload resolution, monomorphisation,
        // auto-curry) and build CheckResult.
        let mut result =
            self.finalize_check_result_inner(state, &mut accumulator, &working_program, strategy)?;

        // Populate display info
        result.display = self.compute_display_info(state, program);

        Ok(result)
    }

    /// Wrap `Expr` variants as synthetic zero-arg `Defn` named
    /// [`EXPRESSION_WRAPPER`].
    /// Used only by the `check_via_forms` test driver.
    #[cfg(test)]
    pub(super) fn wrap_exprs_as_defns(program: &[TopLevel]) -> Vec<TopLevel> {
        let mut working_program = Vec::with_capacity(program.len());
        for top in program {
            match top {
                TopLevel::Expr(expr) => {
                    let span = expr.span();
                    let wrapper_span =
                        Span::new(span.start.saturating_sub(1), span.end.saturating_add(1));
                    let synthetic_defn = Defn {
                        name: Symbol::from(EXPRESSION_WRAPPER),
                        docstring: None,
                        variants: vec![DefnVariant {
                            params: vec![],
                            body: expr.clone(),
                            span,
                        }],
                        visibility: Visibility::Public,
                        span: wrapper_span,
                    };
                    working_program.push(TopLevel::Defn(synthetic_defn));
                }
                other => {
                    working_program.push(other.clone());
                }
            }
        }
        working_program
    }

    /// Compute DisplayInfo from the last form in the program.
    ///
    /// Populated when the input has 1-2 elements (REPL-like input).
    /// For batch programs (many forms), returns None.
    /// Used only by the `check_via_forms` test driver.
    #[cfg(test)]
    pub(super) fn compute_display_info(
        &self,
        state: &CheckState,
        original_program: &[TopLevel],
    ) -> Option<DisplayInfo> {
        if original_program.len() > 2 {
            return None;
        }

        let last = original_program.last()?;
        match last {
            TopLevel::Expr(_expr) => {
                // The synthetic wrapper was registered — look up its type.
                let r = self.current_symbol_table(state);
                if let Some(Type::Fn(_, ret_ty)) = r
                    .view()
                    .lookup(&Symbol::from(EXPRESSION_WRAPPER))
                    .and_then(Binding::callable)
                    .map(|callable| &callable.arm.scheme.ty)
                {
                    let resolved = self.apply_subst(state, ret_ty);
                    Some(DisplayInfo {
                        ty: resolved,
                        scheme: None,
                    })
                } else {
                    None
                }
            }
            TopLevel::Defn(defn) => {
                // Look up the defn's generalized scheme from the symbol table.
                let r = self.current_symbol_table(state);
                if let Some(callable) = r.view().lookup(&defn.name).and_then(Binding::callable) {
                    let scheme = &callable.arm.scheme;
                    Some(DisplayInfo {
                        ty: scheme.ty.clone(),
                        scheme: Some(scheme.clone()),
                    })
                } else {
                    None
                }
            }
            TopLevel::TypeDef { name, .. } => {
                let fqtn =
                    cranelisp_types::FQTypeName::new(state.current_module.clone(), name.clone());
                let ty = Type::ADT(fqtn, vec![]);
                Some(DisplayInfo { ty, scheme: None })
            }
            TopLevel::TraitDecl(_) => Some(DisplayInfo {
                ty: Type::Bool,
                scheme: None,
            }),
            TopLevel::TraitImpl(_) => Some(DisplayInfo {
                ty: Type::Bool,
                scheme: None,
            }),
        }
    }
}
