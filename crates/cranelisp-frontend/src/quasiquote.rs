//! Quasiquote expansion: Sexp-to-Sexp transformation.
//!
//! Converts template syntax (`` ` ``, `~`, `~@`) into explicit `Sexp`
//! constructor calls using `macros/`-qualified references. This runs at
//! the Sexp level, before AST building.
//!
//! Also handles `(quote ...)` forms (pure structural quotation without
//! unquote).
//!
//! Pub-at-root items ([`expand_quasiquotes`], [`next_synthetic_span`]) are the **standing public quasiquote API**
//! per the crate-root preamble §"Macro-resolver helpers" — used by
//! user-authored macros at expansion time and by REPL `/expand`. Unlike
//! the [`crate::defmacro`] helpers, these do NOT narrow back at FIXME
//! 0098 Phase 2 close.

use std::collections::HashMap;
use std::sync::atomic::{AtomicU32, Ordering};

use cranelisp_types::{CranelispError, ErrorLocation, QuoteHead, Sexp, Span, quote_head};

use crate::nesting::Descent;
use crate::synth;

/// Global counter for unique synthetic spans. Starts well above any realistic
/// source file size to avoid collisions with real source spans.
///
/// Shared by quasiquote and defmacro modules — all synthetic spans use this
/// single counter to guarantee uniqueness.
static SYNTHETIC_SPAN_COUNTER: AtomicU32 = AtomicU32::new(1_000_000);

/// Allocate a fresh synthetic span with a unique value.
///
/// Synthetic-span allocator for forms produced by macro expansion.
/// Reused across the session — span uniqueness is a frontend invariant
/// (BC invariant #4: synthetic spans are unique). Monotonically
/// increasing; no two synthetic spans collide within a session.
///
/// Pub at the crate root and via this module per the standing
/// quasiquote API. Shared by [`crate::defmacro`] through a thin
/// delegating wrapper so the counter is single-sourced here.
pub fn next_synthetic_span() -> Span {
    let v = SYNTHETIC_SPAN_COUNTER.fetch_add(1, Ordering::Relaxed);
    Span::new(v, v)
}

// ---------------------------------------------------------------------------
// Sexp constructor builders (all macros/-qualified)
//
// These are the quasiquote-specific COMPOSITES — `macros/`-qualified ctor
// calls — layered on the shared `crate::synth` primitives (audit R4, FIXME
// 0679). The primitive `Sexp::{Symbol,List,…}` + span construction lives in
// `synth`; these name the ctor vocabulary.
// ---------------------------------------------------------------------------

/// Build `(macros/SexpSym "name")`.
fn make_sexp_sym(name: &str) -> Sexp {
    synth::list(vec![synth::sym("macros/SexpSym"), synth::str(name)])
}

/// Build `(macros/SexpInt val)`.
fn make_sexp_int(val: i64) -> Sexp {
    synth::list(vec![synth::sym("macros/SexpInt"), synth::int(val)])
}

/// Build `(macros/SexpFloat val)`.
fn make_sexp_float(val: f64) -> Sexp {
    synth::list(vec![synth::sym("macros/SexpFloat"), synth::float(val)])
}

/// Build `(macros/SexpBool val)`.
fn make_sexp_bool(val: bool) -> Sexp {
    synth::list(vec![synth::sym("macros/SexpBool"), synth::bool(val)])
}

/// Build `(macros/SexpStr "val")`.
fn make_sexp_str(val: &str) -> Sexp {
    synth::list(vec![synth::sym("macros/SexpStr"), synth::str(val)])
}

/// Build `(ctor items_sexp)` where `ctor` is `macros/SexpList` or `macros/SexpBracket`.
fn make_sexp_container(ctor: &str, items_sexp: Sexp) -> Sexp {
    synth::list(vec![synth::sym(ctor), items_sexp])
}

/// Build `(macros/SexpAnnotated annotation subject)`.
fn make_sexp_annotated(annotation: Sexp, subject: Sexp) -> Sexp {
    synth::list(vec![
        synth::sym("macros/SexpAnnotated"),
        annotation,
        subject,
    ])
}

/// Build nested `(macros/SCons e0 (macros/SCons e1 ... macros/SNil))`.
fn make_slist(elements: Vec<Sexp>) -> Sexp {
    elements
        .into_iter()
        .rev()
        .fold(synth::nil(), |acc, elem| synth::cons(elem, acc))
}

/// Build `(macros/sconcat a b)`.
fn make_sconcat(a: Sexp, b: Sexp) -> Sexp {
    synth::list(vec![synth::sym("macros/sconcat"), a, b])
}

// ---------------------------------------------------------------------------
// Auto-gensym
// ---------------------------------------------------------------------------

/// Generate a unique gensym name for an auto-gensym symbol like `x#`.
///
/// Strips the trailing `#` and appends `__auto_NNNN` where NNNN is a unique
/// counter value.
fn make_gensym_name(base: &str) -> String {
    let counter = SYNTHETIC_SPAN_COUNTER.fetch_add(1, Ordering::Relaxed);
    let stem = &base[..base.len() - 1];
    format!("{stem}__auto_{counter}")
}

// ---------------------------------------------------------------------------
// Top-level entry: expand_quasiquotes
// ---------------------------------------------------------------------------

/// Walk a Sexp tree and expand any `(quasiquote ...)` and `(quote ...)`
/// forms into explicit `macros/`-qualified constructor calls.
///
/// Pure Sexp-to-Sexp transformation with no typechecker or backend
/// access needed. [`crate::build_forms`] and [`crate::build_form`] invoke it
/// after macro expansion and before AST dispatch, so user macros receive the
/// reader's raw quote forms. (Post-S76 W-Macro the frontend no longer hosts an
/// `expand` entry; quasiquote desugaring is its only syntactic-rewrite step.)
///
/// Each lowered container carries the span of the written list, vector or
/// annotated form it replaces, and a lowered quote's root the span of the
/// quote form.
///
/// # Errors
///
/// Refuses, located per [`crate::COMPILATION_NESTING_LIMIT`], a form that
/// nests past the limit as walked, or a quote whose lowered tree would.
///
/// Pub at the crate root per the standing quasiquote API (used by REPL
/// `/expand` and by user-authored macros at expansion time).
pub fn expand_quasiquotes(sexp: &Sexp) -> Result<Sexp, CranelispError> {
    fold(sexp, Descent::ROOT).map(|folded| folded.sexp)
}

/// A tree the fold produced, with the depth the lowering itself emits, in
/// the levels the AST build counts. Active expressions inside it count none.
struct Lowered {
    sexp: Sexp,
    depth: usize,
}

impl Lowered {
    /// A lowered atom: one constructor application over literals.
    fn atom(sexp: Sexp) -> Lowered {
        Lowered { sexp, depth: 1 }
    }

    /// An unquoted or spliced expression, emitted as written. It adds no
    /// emitted depth (row NL-1): the descent holds its bracket nesting and
    /// the gate its built nesting.
    fn active(folded: Lowered) -> Lowered {
        Lowered {
            sexp: folded.sexp,
            depth: 0,
        }
    }
}

/// Lowers every quote and quasiquote in `sexp`, a child of the position
/// `above`.
fn fold(sexp: &Sexp, above: Descent) -> Result<Lowered, CranelispError> {
    let here = above.enter(sexp)?;
    match sexp {
        Sexp::List(children, span) => match quote_head(children) {
            Some(QuoteHead::Quasiquote) => {
                let mut gensyms = HashMap::new();
                expand_qq_template(&children[1], here, Some(*span), 0, &mut gensyms)
            }
            Some(QuoteHead::Quote) => lower_quote(&children[1], here, Some(*span)),
            Some(QuoteHead::Unquote) | Some(QuoteHead::UnquoteSplicing) | None => {
                let (items, depth) = fold_all(children, here)?;
                Ok(Lowered {
                    sexp: Sexp::List(items, *span),
                    depth,
                })
            }
        },
        Sexp::Bracket(children, span) => {
            let (items, depth) = fold_all(children, here)?;
            Ok(Lowered {
                sexp: Sexp::Bracket(items, *span),
                depth,
            })
        }
        Sexp::Annotated {
            annotation,
            subject,
            span,
        } => {
            let annotation = fold(annotation, here)?;
            let subject = fold(subject, here)?;
            Ok(Lowered {
                depth: 1 + annotation.depth.max(subject.depth),
                sexp: Sexp::Annotated {
                    annotation: Box::new(annotation.sexp),
                    subject: Box::new(subject.sexp),
                    span: *span,
                },
            })
        }
        Sexp::Symbol(..)
        | Sexp::Int(..)
        | Sexp::Float(..)
        | Sexp::Bool(..)
        | Sexp::Str(..)
        | Sexp::Comment(..) => Ok(Lowered {
            sexp: sexp.clone(),
            depth: 0,
        }),
    }
}

/// Folds the children of a list or vector at `here`; returns them and the
/// depth of the form that holds them.
fn fold_all(children: &[Sexp], here: Descent) -> Result<(Vec<Sexp>, usize), CranelispError> {
    let mut depth = 0;
    let mut items = Vec::with_capacity(children.len());
    for child in children {
        let folded = fold(child, here)?;
        depth = depth.max(folded.depth);
        items.push(folded.sexp);
    }
    Ok((items, 1 + depth))
}

/// A lowered node takes the span of the written form it replaces.
fn carrying(lowered: Lowered, span: Span) -> Lowered {
    let sexp = match lowered.sexp {
        Sexp::List(items, _) => Sexp::List(items, span),
        other => other,
    };
    Lowered {
        sexp,
        depth: lowered.depth,
    }
}

/// A lowered atom: synthetic, unless it is a quote's root.
fn lowered_atom(sexp: Sexp, root: Option<Span>) -> Lowered {
    let atom = Lowered::atom(sexp);
    match root {
        Some(span) => carrying(atom, span),
        None => atom,
    }
}

// ---------------------------------------------------------------------------
// Containers: the emitted depth is checked before the chain is built
// ---------------------------------------------------------------------------

/// A run of a container's items: lowered elements, or a spliced expression.
enum Segment {
    Elements(Vec<Lowered>),
    Spliced(Lowered),
}

impl Segment {
    /// `(SCons e0 (SCons e1 … SNil))` nests one level for each element.
    fn depth(&self) -> usize {
        match self {
            Segment::Elements(elements) => elements
                .iter()
                .rev()
                .fold(0, |tail, element| 1 + element.depth.max(tail)),
            Segment::Spliced(expr) => expr.depth,
        }
    }

    fn build(self) -> Sexp {
        match self {
            Segment::Elements(elements) => {
                make_slist(elements.into_iter().map(|e| e.sexp).collect())
            }
            Segment::Spliced(expr) => expr.sexp,
        }
    }
}

/// `(ctor chain)` in place of the written form spanning `span`, at `here`.
/// The segments join as `(sconcat s0 (sconcat s1 …))`. Refused, before any
/// chain is built, when the container would nest past the limit.
fn container(
    ctor: &str,
    mut segments: Vec<Segment>,
    span: Span,
    here: Descent,
) -> Result<Lowered, CranelispError> {
    let Some(last) = segments.pop() else {
        unreachable!("invariant: a container has at least one segment");
    };
    let chain_depth = segments
        .iter()
        .rev()
        .fold(last.depth(), |tail, segment| 1 + segment.depth().max(tail));
    let depth = 1 + chain_depth;
    here.check_emitted(depth, span)?;
    let mut chain = last.build();
    while let Some(segment) = segments.pop() {
        chain = make_sconcat(segment.build(), chain);
    }
    Ok(carrying(
        Lowered {
            sexp: make_sexp_container(ctor, chain),
            depth,
        },
        span,
    ))
}

/// `(macros/SexpAnnotated annotation subject)` in place of the written
/// annotated form spanning `span`, at `here`.
fn annotated(
    annotation: Lowered,
    subject: Lowered,
    span: Span,
    here: Descent,
) -> Result<Lowered, CranelispError> {
    let depth = 1 + annotation.depth.max(subject.depth);
    here.check_emitted(depth, span)?;
    Ok(carrying(
        Lowered {
            sexp: make_sexp_annotated(annotation.sexp, subject.sexp),
            depth,
        },
        span,
    ))
}

// ---------------------------------------------------------------------------
// Quote expansion (pure structural quotation)
// ---------------------------------------------------------------------------

/// Lowers `template`, a child of the position `above`. A quote's root
/// carries the span of the quote form, given as `root`.
fn lower_quote(
    template: &Sexp,
    above: Descent,
    root: Option<Span>,
) -> Result<Lowered, CranelispError> {
    let here = above.enter(template)?;
    let replaces = root.unwrap_or(template.span());
    match template {
        Sexp::Symbol(s, _) => Ok(lowered_atom(make_sexp_sym(s), root)),
        Sexp::Int(v, _) => Ok(lowered_atom(make_sexp_int(*v), root)),
        Sexp::Float(v, _) => Ok(lowered_atom(make_sexp_float(*v), root)),
        Sexp::Bool(v, _) => Ok(lowered_atom(make_sexp_bool(*v), root)),
        Sexp::Str(s, _) => Ok(lowered_atom(make_sexp_str(s), root)),
        Sexp::List(children, _) | Sexp::Bracket(children, _) => {
            let ctor = if matches!(template, Sexp::List(..)) {
                "macros/SexpList"
            } else {
                "macros/SexpBracket"
            };
            let elements = children
                .iter()
                .map(|child| lower_quote(child, here, None))
                .collect::<Result<Vec<_>, _>>()?;
            container(ctor, vec![Segment::Elements(elements)], replaces, here)
        }
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => annotated(
            lower_quote(annotation, here, None)?,
            lower_quote(subject, here, None)?,
            replaces,
            here,
        ),
        // Comments are not meaningful in quoted forms; pass through as-is.
        Sexp::Comment(_, _) => Ok(Lowered {
            sexp: template.clone(),
            depth: 0,
        }),
    }
}

// ---------------------------------------------------------------------------
// Quasiquote template expansion
// ---------------------------------------------------------------------------

/// Recursively expand a quasiquote template, a child of the position
/// `above`, at quasiquote level `depth`. The template's root carries the
/// span of the quasiquote form, given as `root`.
///
/// At depth 0, `(unquote expr)` passes `expr` through, folded, and
/// `(unquote-splicing expr)` generates `sconcat` calls. At depth > 0 (nested
/// quasiquote), forms are structurally quoted with depth adjustments.
fn expand_qq_template(
    template: &Sexp,
    above: Descent,
    root: Option<Span>,
    depth: usize,
    gensym_map: &mut HashMap<String, String>,
) -> Result<Lowered, CranelispError> {
    let here = above.enter(template)?;
    let replaces = root.unwrap_or(template.span());
    match template {
        // Atoms -> constructor calls
        Sexp::Symbol(s, _) => {
            // Auto-gensym: at depth 0, symbols ending in '#' get unique names.
            if depth == 0 && s.ends_with('#') && s.len() > 1 {
                let generated = gensym_map
                    .entry(s.clone())
                    .or_insert_with(|| make_gensym_name(s))
                    .clone();
                Ok(lowered_atom(make_sexp_sym(&generated), root))
            } else {
                Ok(lowered_atom(make_sexp_sym(s), root))
            }
        }
        Sexp::Int(v, _) => Ok(lowered_atom(make_sexp_int(*v), root)),
        Sexp::Float(v, _) => Ok(lowered_atom(make_sexp_float(*v), root)),
        Sexp::Bool(v, _) => Ok(lowered_atom(make_sexp_bool(*v), root)),
        Sexp::Str(s, _) => Ok(lowered_atom(make_sexp_str(s), root)),

        // Lists -- check for special forms first
        Sexp::List(children, _) => expand_qq_list(
            children,
            here,
            depth,
            replaces,
            "macros/SexpList",
            gensym_map,
        ),

        // Brackets -- same as lists but with macros/SexpBracket constructor
        Sexp::Bracket(children, _) => expand_qq_list(
            children,
            here,
            depth,
            replaces,
            "macros/SexpBracket",
            gensym_map,
        ),

        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => annotated(
            expand_qq_template(annotation, here, None, depth, gensym_map)?,
            expand_qq_template(subject, here, None, depth, gensym_map)?,
            replaces,
            here,
        ),

        // Comments are not meaningful in quasiquoted forms; pass through as-is.
        Sexp::Comment(_, _) => Ok(Lowered {
            sexp: template.clone(),
            depth: 0,
        }),
    }
}

/// Handle list/bracket forms within quasiquote expansion; `here` is the
/// written form's own position and `span` the span its container carries.
///
/// Checks for `unquote`, `unquote-splicing`, and nested `quasiquote` before
/// falling through to the general children expansion.
fn expand_qq_list(
    children: &[Sexp],
    here: Descent,
    depth: usize,
    span: Span,
    ctor: &str,
    gensym_map: &mut HashMap<String, String>,
) -> Result<Lowered, CranelispError> {
    if children.is_empty() {
        return container(ctor, vec![Segment::Elements(vec![])], span, here);
    }

    // Only check for unquote/quasiquote special forms in true lists,
    // not brackets (brackets cannot contain these as head forms).
    if ctor == "macros/SexpList" {
        let quoted_head = |name: &str, inner: Lowered| {
            container(
                ctor,
                vec![Segment::Elements(vec![
                    Lowered::atom(make_sexp_sym(name)),
                    inner,
                ])],
                span,
                here,
            )
        };
        match quote_head(children) {
            Some(QuoteHead::Unquote) => {
                if depth == 0 {
                    return fold(&children[1], here).map(Lowered::active);
                }
                let inner = expand_qq_template(&children[1], here, None, depth - 1, gensym_map)?;
                return quoted_head("unquote", inner);
            }
            Some(QuoteHead::UnquoteSplicing) => {
                if depth == 0 {
                    return Err(CranelispError::ParseError {
                        message: "unquote-splicing (~@) not valid at top level of quasiquote"
                            .to_string(),
                        location: ErrorLocation::from_span(span),
                    });
                }
                let inner = expand_qq_template(&children[1], here, None, depth - 1, gensym_map)?;
                return quoted_head("unquote-splicing", inner);
            }
            Some(QuoteHead::Quasiquote) => {
                let inner = expand_qq_template(&children[1], here, None, depth + 1, gensym_map)?;
                return quoted_head("quasiquote", inner);
            }
            Some(QuoteHead::Quote) | None => {}
        }
    }

    // General case: expand children, handling splicing
    let segments = expand_qq_children(children, here, depth, gensym_map)?;
    container(ctor, segments, span, here)
}

/// The spliced expression of a child `(unquote-splicing expr)` at quasiquote
/// level 0.
fn spliced(child: &Sexp, depth: usize) -> Option<&Sexp> {
    let Sexp::List(items, _) = child else {
        return None;
    };
    match quote_head(items) {
        Some(QuoteHead::UnquoteSplicing) if depth == 0 => Some(&items[1]),
        Some(QuoteHead::UnquoteSplicing)
        | Some(QuoteHead::Quote)
        | Some(QuoteHead::Quasiquote)
        | Some(QuoteHead::Unquote)
        | None => None,
    }
}

/// Expand children of a list/bracket form within quasiquote.
///
/// Without `~@` the children are one run of elements. With it, the elements
/// between splices are grouped into runs and each spliced expression is its
/// own segment, folded in place.
fn expand_qq_children(
    children: &[Sexp],
    here: Descent,
    depth: usize,
    gensym_map: &mut HashMap<String, String>,
) -> Result<Vec<Segment>, CranelispError> {
    let mut segments: Vec<Segment> = Vec::new();
    let mut current_group: Vec<Lowered> = Vec::new();

    for child in children {
        if let Some(expr) = spliced(child, depth) {
            if !current_group.is_empty() {
                segments.push(Segment::Elements(std::mem::take(&mut current_group)));
            }
            segments.push(Segment::Spliced(Lowered::active(fold(
                expr,
                here.enter(child)?,
            )?)));
            continue;
        }
        current_group.push(expand_qq_template(child, here, None, depth, gensym_map)?);
    }
    if !current_group.is_empty() || segments.is_empty() {
        segments.push(Segment::Elements(current_group));
    }
    Ok(segments)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests;
