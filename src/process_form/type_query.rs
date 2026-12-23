//! `/type`: the turn's own per-form steps, stopped before publication
//! (`design/int/s125-binary-clean.md` §2).
//!
//! The form is expanded by the evaluated turn's expansion, must build to one
//! expression, and is checked into a staging table that is dropped: nothing is
//! committed, and no module is loaded.

use cranelisp_types::{
    CranelispError, ErrorLocation, ModuleFullPath, ResolutionGap, Sexp, Span, TopLevel, Type,
};

use crate::scheduler::OriginatedForm;
use crate::worker::{ModuleCompiler, build_program_compat, check_cluster_to_staging};

use super::dependency::{GapVerdict, gap_member, gap_target_module, gap_verdict};
use super::form_dispatch::wrap_exprs_as_defns;
use super::macro_resolution::{ExpandOutcome, try_expand_sexp};
use super::{
    AuthoredForm, GapReference, gap_reference_span, module_has_no_member_error,
    place_finalize_error, reanchor_expansion_diagnostic,
};
use crate::scheduler::ReadinessObservation;

/// The type `sexp` would have if `module` evaluated it, without evaluating,
/// defining or loading anything. A definition, `defmacro` or structural form,
/// before or after expansion, is a located error.
pub(crate) fn type_of_expression(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    sexp: &Sexp,
) -> Result<Type, CranelispError> {
    // Observed before the check reads any table (`design/int/int.md` §6.3.2).
    let readiness = ctx.scheduler.readiness_observation();
    refuse_definition_head(sexp)?;
    let (expanded, is_expansion) = match try_expand_sexp(ctx, module, sexp)? {
        ExpandOutcome::Expanded {
            sexp: Some(expanded),
            ..
        } => (expanded, true),
        ExpandOutcome::Expanded { sexp: None, .. } => (sexp.clone(), false),
        ExpandOutcome::BlockedOnFqModule { dep, .. } => {
            return Err(module_not_loaded_error(&dep, sexp.span()));
        }
    };
    for form in cranelisp_frontend::flatten_begin(expanded.clone()) {
        // An expansion carries synthetic spans; the authored form locates.
        refuse_definition_head(&form).map_err(|_| definition_error(sexp.span()))?;
    }
    // Build and check errors are re-anchored exactly as the evaluated turn
    // re-anchors them (`form_walk`'s build, `finalize_cluster`).
    let program = match build_program_compat(std::slice::from_ref(&expanded)) {
        Ok(program) => program,
        Err(error) if is_expansion => {
            return Err(reanchor_expansion_diagnostic(error, sexp.span(), sexp));
        }
        Err(error) => return Err(error),
    };
    if !matches!(program.as_slice(), [TopLevel::Expr(_)]) {
        return Err(definition_error(sexp.span()));
    }
    let working = wrap_exprs_as_defns(&program);
    match check_cluster_to_staging(
        ctx.symbol_tables,
        ctx.module_aliases,
        ctx.prelude_fallback,
        module,
        &working,
        ctx.shared_state,
    )
    .map_err(|error| {
        let pair = OriginatedForm {
            form: expanded.clone(),
            authored: sexp.clone(),
            expansion: None,
        };
        let authored = AuthoredForm {
            identity: None,
            span: sexp.span(),
        };
        place_finalize_error(error, module, &[authored], &[pair])
    })? {
        Some(Ok(prepared)) => prepared
            .staging
            .get(cranelisp_types::EXPRESSION_WRAPPER)
            .and_then(|binding| binding.callable())
            .map(|callable| crate::pipeline::zero_arg_result(&callable.arm.scheme.ty).clone())
            .ok_or_else(|| missing_expr_error(sexp.span())),
        Some(Err(gap)) => Err(gap_error(
            ctx,
            &readiness,
            module,
            &GapSite {
                program: &program,
                gap: &gap,
                form_span: sexp.span(),
            },
        )),
        None => Err(missing_expr_error(sexp.span())),
    }
}

/// What the evaluated turn's expansion makes of an argument to `/time` or
/// `/mem` (`repl/spec/03-slash-commands.md` §3.1), decided before anything is
/// evaluated, installed or loaded for it.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum MeasuredForm {
    /// No top-level definition, written or expanded: it is measured.
    Expression,
    /// A definition or structural form at the top level, or inside a `begin`
    /// cluster, written or emitted by a macro: it is refused.
    Definition,
    /// The expansion met a qualified head in a module the session has not
    /// loaded, and the drive started its load: wait for this module, then
    /// classify the form again.
    Wait(ModuleFullPath),
}

/// Classify `sexp` as `/time` and `/mem` admit it: by its written forms, then
/// by the forms the turn's own expansion of it yields.
pub(crate) fn measured_form(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    sexp: &Sexp,
) -> Result<MeasuredForm, CranelispError> {
    let has_definition = |form: &Sexp| {
        cranelisp_frontend::flatten_begin(form.clone())
            .iter()
            .any(|member| refuse_definition_head(member).is_err())
    };
    if has_definition(sexp) {
        return Ok(MeasuredForm::Definition);
    }
    match try_expand_sexp(ctx, module, sexp)? {
        ExpandOutcome::Expanded {
            sexp: Some(expanded),
            ..
        } if has_definition(&expanded) => Ok(MeasuredForm::Definition),
        ExpandOutcome::Expanded { .. } => Ok(MeasuredForm::Expression),
        ExpandOutcome::BlockedOnFqModule { dep, .. } => {
            super::dependency::drive_module_dep(ctx, module, &dep, sexp.span())
                .map(MeasuredForm::Wait)
        }
    }
}

/// Refuse a form whose head makes it a definition or a structural form.
fn refuse_definition_head(sexp: &Sexp) -> Result<(), CranelispError> {
    let Sexp::List(items, span) = sexp else {
        return Ok(());
    };
    match items.first() {
        Some(Sexp::Symbol(head, _, _))
            if matches!(
                head.as_str(),
                "defn"
                    | "defn-"
                    | "defmacro"
                    | "defmacro-"
                    | "deftype"
                    | "deftype-"
                    | "deftrait"
                    | "deftrait-"
                    | "impl"
                    | "import"
                    | "export"
                    | "mod"
                    | "mod-"
                    | "platform"
            ) =>
        {
            Err(definition_error(*span))
        }
        _ => Ok(()),
    }
}

fn definition_error(span: Span) -> CranelispError {
    CranelispError::TypeError {
        message: "a definition form has no type: `/type` takes one expression".into(),
        location: ErrorLocation::from_span(span),
    }
}

/// A clean check of one expression stages its `(expression)`; this reports the
/// invariant's violation at the query rather than defaulting a type
/// (`design/int/result-owner.md` §4.3.1).
fn missing_expr_error(span: Span) -> CranelispError {
    CranelispError::TypeError {
        message: "`/type` staged no expression to read a type from".into(),
        location: ErrorLocation::from_span(span),
    }
}

fn module_not_loaded_error(module: &ModuleFullPath, span: Span) -> CranelispError {
    CranelispError::ModuleError {
        message: format!("module '{module}' is not loaded, and `/type` loads no module"),
        location: ErrorLocation::from_span(span),
    }
}

/// The gap `/type`'s check returned, with what locates it.
struct GapSite<'p> {
    program: &'p [TopLevel],
    gap: &'p ResolutionGap,
    form_span: Span,
}

/// A gap the evaluated turn would load and retry. `/type` reports it at the
/// reference site instead: a module loaded when the check began, and still,
/// lacks the member; any other is not loaded, which is true of what the check
/// read (`design/int/int.md` §6.3.2).
fn gap_error(
    ctx: &ModuleCompiler,
    readiness: &ReadinessObservation,
    module: &ModuleFullPath,
    site: &GapSite<'_>,
) -> CranelispError {
    let GapSite {
        program,
        gap,
        form_span,
    } = *site;
    let Some(dep) = gap_target_module(gap) else {
        return CranelispError::TypeError {
            message: super::unresolved_reference_message(gap),
            location: ErrorLocation::from_span(form_span),
        };
    };
    let member = gap_member(gap);
    let reference_span = gap_reference_span(
        program,
        &GapReference {
            module: &dep,
            member: &member,
            referring_module: module,
            module_aliases: ctx.module_aliases,
        },
    );
    let span = if reference_span == Span::SYNTHETIC {
        form_span
    } else {
        reference_span
    };
    if gap_verdict(ctx, readiness, &dep) == GapVerdict::Absent {
        module_has_no_member_error(&dep, &member, span)
    } else {
        module_not_loaded_error(&dep, span)
    }
}
