//! An inherited default's copy has its own node identity
//! (`design/typecheck/traits.md` §4.2).
//!
//! Every implementation that inherits a default receives a copy of the
//! template body, and inside a cluster a span is a node's identity: every
//! check-time record is keyed by it. So each copy is re-spanned as it is made,
//! every span taking a fresh value from the session's one synthetic-span
//! allocator, and each fresh span is recorded against the template span it
//! replaced, so a diagnostic at a copy span is reported where the default is
//! written.

use std::collections::HashMap;

use cranelisp_types::{Expr, MatchArm, Pattern, Span};

use crate::checker::CheckState;

/// Give every span in `expr` a fresh synthetic span, recording each against
/// the span it replaced in `copies` (copy → template).
///
/// Every `Expr` and `Pattern` variant is destructured without `..`, so a
/// span-bearing field added later fails to compile here until the walk
/// covers it.
pub(crate) fn respan_copy(expr: &mut Expr, copies: &mut HashMap<Span, Span>) {
    match expr {
        Expr::IntLit {
            value: _,
            span,
            inferred_type: _,
        }
        | Expr::FloatLit {
            value: _,
            span,
            inferred_type: _,
        }
        | Expr::BoolLit {
            value: _,
            span,
            inferred_type: _,
        }
        | Expr::StringLit {
            value: _,
            span,
            inferred_type: _,
        }
        | Expr::Var {
            name: _,
            span,
            scope: _,
            resolved_call: _,
            inferred_type: _,
        } => fresh(span, copies),
        Expr::Let {
            bindings,
            body,
            span,
            inferred_type: _,
        }
        | Expr::ParBind {
            bindings,
            body,
            span,
            inferred_type: _,
        } => {
            fresh(span, copies);
            for (_, value) in bindings {
                respan_copy(value, copies);
            }
            respan_copy(body, copies);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            span,
            inferred_type: _,
        } => {
            fresh(span, copies);
            respan_copy(cond, copies);
            respan_copy(then_branch, copies);
            respan_copy(else_branch, copies);
        }
        Expr::Lambda {
            params: _,
            body,
            span,
            inferred_type: _,
        }
        | Expr::Trace {
            body,
            span,
            inferred_type: _,
        } => {
            fresh(span, copies);
            respan_copy(body, copies);
        }
        Expr::Apply {
            callee,
            args,
            span,
            resolved_call: _,
            inferred_type: _,
        } => {
            fresh(span, copies);
            respan_copy(callee, copies);
            for arg in args {
                respan_copy(arg, copies);
            }
        }
        Expr::Match {
            scrutinee,
            arms,
            span,
            compiler_generated: _,
            inferred_type: _,
        } => {
            fresh(span, copies);
            respan_copy(scrutinee, copies);
            for MatchArm {
                pattern,
                body,
                span,
            } in arms
            {
                fresh(span, copies);
                match pattern {
                    Pattern::Constructor {
                        name: _,
                        bindings: _,
                        span,
                    }
                    | Pattern::Wildcard { span }
                    | Pattern::Var { name: _, span } => fresh(span, copies),
                }
                respan_copy(body, copies);
            }
        }
        Expr::Annotate {
            annotation: _,
            expr: inner,
            span,
            inferred_type: _,
        } => {
            fresh(span, copies);
            respan_copy(inner, copies);
        }
        Expr::VecLit {
            elements,
            span,
            inferred_type: _,
        }
        | Expr::ConstrADT {
            type_name: _,
            tag: _,
            fields: elements,
            span,
            inferred_type: _,
        } => {
            fresh(span, copies);
            for element in elements {
                respan_copy(element, copies);
            }
        }
        Expr::LaunchContinue {
            launched,
            continuation,
            span,
            inferred_type: _,
        } => {
            fresh(span, copies);
            respan_copy(launched, copies);
            respan_copy(continuation, copies);
        }
    }
}

/// Replace `span` with a fresh synthetic span, recorded against it.
fn fresh(span: &mut Span, copies: &mut HashMap<Span, Span>) {
    let copy = cranelisp_frontend::next_synthetic_span();
    copies.insert(copy, *span);
    *span = copy;
}

/// The source position of `span`: its template's when it is a copy's.
pub(crate) fn template_span(state: &CheckState, span: Span) -> Span {
    state.default_copy_spans.get(&span).copied().unwrap_or(span)
}

/// Relocate a located error at a copy span to its template span: the test
/// driver's exit, which returns the error before `check_forms` lifts it.
#[cfg(test)]
pub(crate) fn relocate_to_template(
    state: &CheckState,
    mut error: cranelisp_types::CranelispError,
) -> cranelisp_types::CranelispError {
    use cranelisp_types::CranelispError;
    match &mut error {
        CranelispError::ParseError { location, .. }
        | CranelispError::TypeError { location, .. }
        | CranelispError::CodegenError { location, .. }
        | CranelispError::ModuleError { location, .. }
        | CranelispError::MacroError { location, .. } => {
            location.span = template_span(state, location.span);
        }
        _ => {}
    }
    error
}

/// `check_forms`' exit: relocate an error, or every warning of a result, at
/// a copy span to its template span. A gap carries no location.
pub(crate) fn relocate_check_outcome(
    state: &CheckState,
    outcome: Result<crate::result::CheckResult, crate::result::CheckError>,
) -> Result<crate::result::CheckResult, crate::result::CheckError> {
    match outcome {
        Ok(mut result) => {
            relocate_warnings(state, &mut result.warnings);
            Ok(result)
        }
        Err(crate::result::CheckError::TypeError {
            message,
            mut location,
        }) => {
            location.span = template_span(state, location.span);
            Err(crate::result::CheckError::TypeError { message, location })
        }
        Err(other) => Err(other),
    }
}

/// Relocate every warning at a copy span to its template span.
pub(crate) fn relocate_warnings(state: &CheckState, warnings: &mut [cranelisp_types::Warning]) {
    for warning in warnings {
        warning.span = template_span(state, warning.span);
    }
}
