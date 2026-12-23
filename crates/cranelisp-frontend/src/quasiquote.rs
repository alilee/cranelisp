//! Quasiquote expansion: Sexp-to-Sexp transformation.
//!
//! Converts template syntax (`` ` ``, `~`, `~@`) into explicit `Sexp`
//! constructor calls using `macros/`-qualified references. This runs at
//! the Sexp level, before AST building.
//!
//! Also handles `(quote ...)` forms (pure structural quotation without
//! unquote).
//!
//! [`next_synthetic_span`] is the one public item. The lowering is reached
//! through [`crate::build_form`] and [`crate::build_forms`], and for a macro
//! clause through [`crate::synthesize_macro_clause_defn`].

use std::sync::atomic::{AtomicU32, Ordering};

use cranelisp_types::{CranelispError, ErrorLocation, QuoteHead, Sexp, Span, quote_head};

use crate::ast_builder::is_function_head;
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
/// Shared by [`crate::defmacro`] through a thin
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
    synth::list(vec![
        synth::reference("macros", "SexpSym"),
        synth::str(name),
    ])
}

/// Build `(macros/SexpInt val)`.
fn make_sexp_int(val: i64) -> Sexp {
    synth::list(vec![synth::reference("macros", "SexpInt"), synth::int(val)])
}

/// Build `(macros/SexpFloat val)`.
fn make_sexp_float(val: f64) -> Sexp {
    synth::list(vec![
        synth::reference("macros", "SexpFloat"),
        synth::float(val),
    ])
}

/// Build `(macros/SexpBool val)`.
fn make_sexp_bool(val: bool) -> Sexp {
    synth::list(vec![
        synth::reference("macros", "SexpBool"),
        synth::bool(val),
    ])
}

/// Build `(macros/SexpStr "val")`.
fn make_sexp_str(val: &str) -> Sexp {
    synth::list(vec![synth::reference("macros", "SexpStr"), synth::str(val)])
}

/// Build `(macros/<ctor> items_sexp)` where `ctor` is `SexpList` or `SexpBracket`.
fn make_sexp_container(ctor: &str, items_sexp: Sexp) -> Sexp {
    synth::list(vec![synth::reference("macros", ctor), items_sexp])
}

/// Build `(macros/SexpAnnotated annotation subject)`.
fn make_sexp_annotated(annotation: Sexp, subject: Sexp) -> Sexp {
    synth::list(vec![
        synth::reference("macros", "SexpAnnotated"),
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
    synth::list(vec![synth::reference("macros", "sconcat"), a, b])
}

// ---------------------------------------------------------------------------
// Generated names (design/frontend/quasiquote-fold.md §9)
// ---------------------------------------------------------------------------

/// What an `x#` gives in a template met here.
#[derive(Clone, Copy)]
enum GeneratedNames<'a> {
    /// In a macro clause's body, outside any function: a template here is used
    /// at most once in a macro call. The name is built from the clause's local
    /// `call`, which holds the call's identity.
    FromCall { call: &'a str },
    /// In any other form, or in a function.
    Refused,
}

/// The outer templates of one form given to the fold: how many it has met, and
/// what an `x#` gives at the active code it has reached.
struct Templates<'a> {
    generated_names: GeneratedNames<'a>,
    met: usize,
}

impl Templates<'_> {
    /// The place of the next template among the form's.
    fn next_place(&mut self) -> usize {
        let place = self.met;
        self.met += 1;
        place
    }

    /// Runs `fold` over the children of a function, which may run more than
    /// once in a macro call and so refuses `x#` throughout.
    fn in_function<T>(&mut self, fold: impl FnOnce(&mut Self) -> T) -> T {
        let around = std::mem::replace(&mut self.generated_names, GeneratedNames::Refused);
        let folded = fold(self);
        self.generated_names = around;
        folded
    }

    /// The one maker of a generated name, for the `x#` written at `span` in the
    /// template at `place`: `(macros/SexpSym (primitives/str-concat
    /// "x__auto_<place>_" CALL))`. Refused where `x#` is not legal (spec §9.8.1).
    fn generated_name(
        &self,
        written: &str,
        place: usize,
        span: Span,
    ) -> Result<Lowered, CranelispError> {
        match self.generated_names {
            GeneratedNames::FromCall { call } => {
                let stem = &written[..written.len() - 1];
                let name = synth::list(vec![
                    synth::reference("primitives", "str-concat"),
                    synth::str(&format!("{stem}__auto_{place}_")),
                    synth::sym(call),
                ]);
                Ok(Lowered {
                    sexp: synth::list(vec![synth::reference("macros", "SexpSym"), name]),
                    depth: 2,
                })
            }
            GeneratedNames::Refused => Err(CranelispError::ParseError {
                message: format!(
                    "generated name `{written}` is allowed only in a template directly in \
                     the body of a `defmacro`, not in a `fn` there or in any other form — \
                     a function that needs the name takes it as an argument from the macro"
                ),
                location: ErrorLocation::from_span(span),
            }),
        }
    }
}

// ---------------------------------------------------------------------------
// Entries
// ---------------------------------------------------------------------------

/// Lowers every `(quasiquote …)` and `(quote …)` in a form that is not a macro
/// clause into explicit `macros/`-qualified constructor calls.
///
/// Each lowered container carries the span of the written list, vector or
/// annotated form it replaces, and a lowered quote's root the span of the
/// quote form.
///
/// # Errors
///
/// Refuses, located per [`crate::COMPILATION_NESTING_LIMIT`], a form that
/// nests past the limit as walked, or a quote whose lowered tree would; and an
/// `x#` at the outer level of any template, at the symbol.
pub(crate) fn expand_quasiquotes(sexp: &Sexp) -> Result<Sexp, CranelispError> {
    expand(sexp, GeneratedNames::Refused)
}

/// [`expand_quasiquotes`] for a synthesised macro clause whose parameter `call`
/// holds the identity of the macro call. An `x#` at the outer level of a
/// template gives a name built from it, and is refused only in a function.
pub(crate) fn expand_clause(sexp: &Sexp, call: &str) -> Result<Sexp, CranelispError> {
    expand(sexp, GeneratedNames::FromCall { call })
}

/// Refuses what [`expand_clause`] refuses in the clauses of a written
/// `defmacro`.
pub(crate) fn check_macro(sexp: &Sexp) -> Result<(), CranelispError> {
    // The lowered tree is dropped, so the parameter's name is never read.
    expand_clause(sexp, "call").map(drop)
}

fn expand(sexp: &Sexp, generated_names: GeneratedNames<'_>) -> Result<Sexp, CranelispError> {
    let mut templates = Templates {
        generated_names,
        met: 0,
    };
    fold(sexp, Descent::ROOT, &mut templates).map(|folded| folded.sexp)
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
fn fold(
    sexp: &Sexp,
    above: Descent,
    templates: &mut Templates<'_>,
) -> Result<Lowered, CranelispError> {
    let here = above.enter(sexp)?;
    match sexp {
        Sexp::List(children, span) => match quote_head(children) {
            Some(QuoteHead::Quasiquote) => {
                let place = templates.next_place();
                expand_qq_template(&children[1], here, Some(*span), 0, templates, place)
            }
            Some(QuoteHead::Quote) => lower_quote(&children[1], here, Some(*span)),
            Some(QuoteHead::Unquote) | Some(QuoteHead::UnquoteSplicing) | None => {
                let (items, depth) = if is_function_form(children) {
                    templates.in_function(|templates| fold_all(children, here, templates))?
                } else {
                    fold_all(children, here, templates)?
                };
                Ok(Lowered {
                    sexp: Sexp::List(items, *span),
                    depth,
                })
            }
        },
        Sexp::Bracket(children, span) => {
            let (items, depth) = fold_all(children, here, templates)?;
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
            let annotation = fold(annotation, here, templates)?;
            let subject = fold(subject, here, templates)?;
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

/// True for the children of a list the builder makes a function from.
fn is_function_form(children: &[Sexp]) -> bool {
    matches!(children.first(), Some(Sexp::Symbol(head, _, _)) if is_function_head(head))
}

/// Folds the children of a list or vector at `here`; returns them and the
/// depth of the form that holds them.
fn fold_all(
    children: &[Sexp],
    here: Descent,
    templates: &mut Templates<'_>,
) -> Result<(Vec<Sexp>, usize), CranelispError> {
    let mut depth = 0;
    let mut items = Vec::with_capacity(children.len());
    for child in children {
        let folded = fold(child, here, templates)?;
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

/// `lowered`, synthetic unless it is a quote's root.
fn rooted(lowered: Lowered, root: Option<Span>) -> Lowered {
    match root {
        Some(span) => carrying(lowered, span),
        None => lowered,
    }
}

fn lowered_atom(sexp: Sexp, root: Option<Span>) -> Lowered {
    rooted(Lowered::atom(sexp), root)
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
        Sexp::Symbol(s, _, _) => Ok(lowered_atom(make_sexp_sym(s), root)),
        Sexp::Int(v, _) => Ok(lowered_atom(make_sexp_int(*v), root)),
        Sexp::Float(v, _) => Ok(lowered_atom(make_sexp_float(*v), root)),
        Sexp::Bool(v, _) => Ok(lowered_atom(make_sexp_bool(*v), root)),
        Sexp::Str(s, _) => Ok(lowered_atom(make_sexp_str(s), root)),
        Sexp::List(children, _) | Sexp::Bracket(children, _) => {
            let ctor = if matches!(template, Sexp::List(..)) {
                "SexpList"
            } else {
                "SexpBracket"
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
/// `above`, at quasiquote level `depth` of the outer template at `place`. The
/// template's root carries the span of the quasiquote form, given as `root`.
///
/// At depth 0, `(unquote expr)` passes `expr` through, folded, and
/// `(unquote-splicing expr)` generates `sconcat` calls. At depth > 0 (nested
/// quasiquote), forms are structurally quoted with depth adjustments.
fn expand_qq_template(
    template: &Sexp,
    above: Descent,
    root: Option<Span>,
    depth: usize,
    templates: &mut Templates<'_>,
    place: usize,
) -> Result<Lowered, CranelispError> {
    let here = above.enter(template)?;
    let replaces = root.unwrap_or(template.span());
    match template {
        // Atoms -> constructor calls
        Sexp::Symbol(s, span, _) => {
            // Under a nested quasiquote `x#` is data, and stays as written.
            if depth == 0 && s.ends_with('#') && s.len() > 1 {
                templates
                    .generated_name(s, place, *span)
                    .map(|name| rooted(name, root))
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
            children, here, depth, replaces, "SexpList", templates, place,
        ),

        // Brackets -- same as lists but with macros/SexpBracket constructor
        Sexp::Bracket(children, _) => expand_qq_list(
            children,
            here,
            depth,
            replaces,
            "SexpBracket",
            templates,
            place,
        ),

        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => annotated(
            expand_qq_template(annotation, here, None, depth, templates, place)?,
            expand_qq_template(subject, here, None, depth, templates, place)?,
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
    templates: &mut Templates<'_>,
    place: usize,
) -> Result<Lowered, CranelispError> {
    if children.is_empty() {
        return container(ctor, vec![Segment::Elements(vec![])], span, here);
    }

    // Only check for unquote/quasiquote special forms in true lists,
    // not brackets (brackets cannot contain these as head forms).
    if ctor == "SexpList" {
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
                    return fold(&children[1], here, templates).map(Lowered::active);
                }
                let inner =
                    expand_qq_template(&children[1], here, None, depth - 1, templates, place)?;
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
                let inner =
                    expand_qq_template(&children[1], here, None, depth - 1, templates, place)?;
                return quoted_head("unquote-splicing", inner);
            }
            Some(QuoteHead::Quasiquote) => {
                let inner =
                    expand_qq_template(&children[1], here, None, depth + 1, templates, place)?;
                return quoted_head("quasiquote", inner);
            }
            Some(QuoteHead::Quote) | None => {}
        }
    }

    // General case: expand children, handling splicing
    let segments = expand_qq_children(children, here, depth, templates, place)?;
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
    templates: &mut Templates<'_>,
    place: usize,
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
                templates,
            )?)));
            continue;
        }
        current_group.push(expand_qq_template(
            child, here, None, depth, templates, place,
        )?);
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
