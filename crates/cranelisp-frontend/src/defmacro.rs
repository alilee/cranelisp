//! `defmacro` parsing and body synthesis — macro-resolver helpers.
//!
//! Parses `defmacro` forms from Sexp, extracts name/docstring/clauses,
//! and synthesizes a function for each clause, with argument
//! destructuring via nested match expressions. Also provides shape
//! recognisers ([`is_defmacro`], [`is_begin`]) and the
//! [`flatten_begin`] orchestration helper.
//!
//! These items are **internal-but-exposed** per the crate-root preamble
//! §"Macro-resolver helpers": pub at the crate root and via this module,
//! but not part of the four-free-function form-by-form boundary. They are
//! called directly by `int` (`src/process_form.rs`, `src/repl/commands.rs`,
//! `src/session_v4/index_worker.rs`) — a settled, permanent part of the
//! surface (`design/frontend/frontend.md` §2.2: `lib.rs` is correct, there
//! is NO "narrow back"). The former "narrow to `pub(crate)` at FIXME 0098
//! Phase 2 close" plan was withdrawn by S76 W-Macro, which DELETED `expand`
//! rather than migrating it — the conditioning event never happens.

use cranelisp_types::{CranelispError, Defn, ErrorLocation, MacroParam, Sexp, Span, Symbol};

use std::collections::HashSet;

use crate::synth;

// ---------------------------------------------------------------------------
// Public types
// ---------------------------------------------------------------------------

// `DefmacroInfo` and `MacroClause` are defined in `cranelisp_types::parsed`
// per FIXME 0156 (Sprint 66 Wave 0). They are re-exported through this
// module's public surface and through `cranelisp_frontend::lib.rs`.

pub use cranelisp_types::{DefmacroInfo, ParsedMacroClause as MacroClause};

// ---------------------------------------------------------------------------
// Form detection
// ---------------------------------------------------------------------------

/// Returns true if the sexp is `(defmacro ...)` or `(defmacro- ...)`.
///
/// Shape recogniser used by the orchestrator to route forms to the
/// correct per-shape handler before invoking [`parse_defmacro`].
///
/// Delegates to the ONE head-vocabulary classifier (FIXME 0678/0703 (1)) — this
/// is a **public**, int-consumed predicate, so a re-derived `head == "defmacro"`
/// list here would mis-route real dispatch, not just tests (Principle 7).
pub fn is_defmacro(sexp: &Sexp) -> bool {
    if let Sexp::List(children, _) = sexp
        && let Some(Sexp::Symbol(head, _, _)) = children.first()
    {
        return matches!(
            crate::ast_builder::classify_head(head),
            crate::ast_builder::HeadKind::Defmacro
        );
    }
    false
}

/// Returns true if the sexp is `(begin ...)`.
///
/// Shape recogniser. `begin` forms are pre-AST: they must be flattened
/// by [`flatten_begin`] before per-form `build_form` dispatch. The
/// `build_form` entry point rejects `begin` directly to surface the
/// missing flatten step early.
/// Delegates to the ONE head-vocabulary classifier (FIXME 0678/0703 (2)) so the
/// `begin` arm cannot drift from `build_form`'s must-be-flattened reject.
pub fn is_begin(sexp: &Sexp) -> bool {
    if let Sexp::List(children, _) = sexp
        && let Some(Sexp::Symbol(head, _, _)) = children.first()
    {
        return matches!(
            crate::ast_builder::classify_head(head),
            crate::ast_builder::HeadKind::Begin
        );
    }
    false
}

/// Flatten nested `(begin ...)` forms into individual top-level forms.
/// Non-begin forms are returned as-is in a single-element vec.
///
/// Orchestrator-side helper: `build_form` does NOT accept `begin` forms
/// (it errors out to surface the missing flatten step). The orchestrator
/// must call `flatten_begin` on each parsed source form before per-form
/// dispatch; this allows nested `(begin (begin ...))` to fully unfold to
/// a flat sequence of definitions.
pub fn flatten_begin(sexp: Sexp) -> Vec<Sexp> {
    if is_begin(&sexp)
        && let Sexp::List(children, _) = sexp
    {
        return children
            .into_iter()
            .skip(1) // skip the `begin` symbol
            .flat_map(flatten_begin)
            .collect();
    }
    vec![sexp]
}

// ---------------------------------------------------------------------------
// Macro parameter parsing
// ---------------------------------------------------------------------------

/// Parse a clause's top-level parameter list: names and bracket patterns, then
/// an optional rest name.
fn parse_param_items(items: &[Sexp]) -> Result<(Vec<MacroParam>, Option<Symbol>), CranelispError> {
    parse_param_sequence(items, |item| match item {
        Sexp::Bracket(inner, _) => {
            let (fixed, rest) = parse_param_sequence(inner, |item| {
                parse_param_name(item, "bracket destructuring param must be a symbol")
            })?;
            Ok(MacroParam::Bracket { fixed, rest })
        }
        other => parse_param_name(other, "defmacro param must be a symbol or bracket pattern")
            .map(MacroParam::Name),
    })
}

/// The one parameter-sequence rule (spec §9.2.2), shared by the top-level list
/// and a bracket pattern: fixed items, then at most one rest parameter, which
/// must be last. The reader spells `&rest` and `& rest` as one symbol `"&rest"`.
fn parse_param_sequence<T>(
    items: &[Sexp],
    mut fixed_item: impl FnMut(&Sexp) -> Result<T, CranelispError>,
) -> Result<(Vec<T>, Option<Symbol>), CranelispError> {
    let mut fixed = Vec::new();
    for (i, item) in items.iter().enumerate() {
        if let Sexp::Symbol(s, span, _) = item
            && let Some(rest_name) = s.strip_prefix('&')
            && !rest_name.is_empty()
        {
            if let Some(after) = items.get(i + 1) {
                return Err(CranelispError::ParseError {
                    message: format!(
                        "defmacro rest parameter '{rest_name}' must be the last parameter, \
                         but '{}' follows it",
                        after.format_flat()
                    ),
                    location: ErrorLocation::from_span(after.span()),
                });
            }
            crate::ast_builder::reject_reserved_binder_name(rest_name, *span)?;
            // A defmacro param is a local binder (spec §5 binder-positions
            // table) — a qualified spelling rejects.
            crate::ast_builder::reject_qualified_binder_head(rest_name, *span)?;
            return Ok((fixed, Some(rest_name.into())));
        }
        fixed.push(fixed_item(item)?);
    }
    Ok((fixed, None))
}

/// A fixed parameter name, checked as a binder.
fn parse_param_name(item: &Sexp, not_a_symbol: &str) -> Result<Symbol, CranelispError> {
    match item {
        Sexp::Symbol(pname, span, _) => {
            crate::ast_builder::reject_reserved_binder_name(pname, *span)?;
            crate::ast_builder::reject_qualified_binder_head(pname, *span)?;
            Ok(pname.as_str().into())
        }
        other => Err(CranelispError::ParseError {
            message: not_a_symbol.to_string(),
            location: ErrorLocation::from_span(other.span()),
        }),
    }
}

// ---------------------------------------------------------------------------
// defmacro parsing
// ---------------------------------------------------------------------------

/// Parse a `(defmacro name ...)` or `(defmacro- name ...)` form into
/// a [`DefmacroInfo`] carrier.
///
/// Handles both single-clause `(defmacro name [params] body)` and
/// multi-clause `(defmacro name ([params] body) ([params] body))`
/// syntax, with optional docstring.
///
/// Internal-but-exposed: pub at the crate root, called directly by `int`
/// (`src/process_form.rs`, `src/repl/commands.rs`, index worker) — a settled
/// part of the surface (`frontend.md` §2.2: no "narrow back").
///
/// `MacroParam`, `MacroClauseInfo`, and `DefmacroInfo` live in
/// `cranelisp-types` (they cross the typecheck boundary).
/// `DefmacroInfo` joined them per FIXME 0156 resolution.
pub fn parse_defmacro(sexp: &Sexp) -> Result<DefmacroInfo, CranelispError> {
    let (children, span) = match sexp {
        Sexp::List(children, span) => (children, *span),
        _ => {
            return Err(CranelispError::ParseError {
                message: "defmacro requires a list form".to_string(),
                location: ErrorLocation::from_span(sexp.span()),
            });
        }
    };

    if children.len() < 3 {
        return Err(CranelispError::ParseError {
            message: "defmacro requires at least name and one clause".to_string(),
            location: ErrorLocation::from_span(span),
        });
    }

    // Detect visibility from head form.
    let is_private = matches!(&children[0], Sexp::Symbol(head, _, _) if head == "defmacro-");

    // Extract name.
    let name: Symbol = match &children[1] {
        Sexp::Symbol(n, n_span, _) => {
            crate::ast_builder::reject_reserved_binder_name(n, *n_span)?;
            // A `defmacro`/`defmacro-` head is a binder (spec §5; S4) — reject a
            // qualified spelling.
            crate::ast_builder::reject_invalid_definition_name(n, *n_span)?;
            n.as_str().into()
        }
        _ => {
            return Err(CranelispError::ParseError {
                message: "defmacro name must be a symbol".to_string(),
                location: ErrorLocation::from_span(children[1].span()),
            });
        }
    };

    // Optional docstring after name.
    let (docstring, next_idx) = match &children[2] {
        Sexp::Str(s, _) => (Some(s.clone()), 3),
        _ => (None, 2),
    };

    if next_idx >= children.len() {
        return Err(CranelispError::ParseError {
            message: "defmacro requires params or clauses after name".to_string(),
            location: ErrorLocation::from_span(span),
        });
    }

    // Detect single-clause vs multi-clause.
    let clauses = match &children[next_idx] {
        Sexp::Bracket(items, _) => {
            // Single clause: (defmacro name [params] body)
            if next_idx + 1 >= children.len() {
                return Err(CranelispError::ParseError {
                    message: "defmacro requires a body after params".to_string(),
                    location: ErrorLocation::from_span(span),
                });
            }
            if let Some(extra) = children.get(next_idx + 2) {
                return Err(CranelispError::ParseError {
                    message: "defmacro: unexpected trailing form after body".to_string(),
                    location: ErrorLocation::from_span(extra.span()),
                });
            }
            let (fixed_params, rest_param) = parse_param_items(items)?;
            vec![MacroClause {
                fixed_params,
                rest_param,
                body_sexp: children[next_idx + 1].clone(),
            }]
        }
        Sexp::List(..) => {
            // Multi-clause: (defmacro name ([params] body) ([params] body) ...)
            children[next_idx..]
                .iter()
                .map(parse_single_clause)
                .collect::<Result<Vec<_>, _>>()?
        }
        _ => {
            return Err(CranelispError::ParseError {
                message: "expected bracket params or clause list after defmacro name".to_string(),
                location: ErrorLocation::from_span(children[next_idx].span()),
            });
        }
    };

    Ok(DefmacroInfo::new(
        name, is_private, docstring, clauses, span,
    ))
}

/// Parse a single clause from `([params] body)`.
fn parse_single_clause(sexp: &Sexp) -> Result<MacroClause, CranelispError> {
    let (children, span) = match sexp {
        Sexp::List(children, span) => (children, *span),
        _ => {
            return Err(CranelispError::ParseError {
                message: "defmacro clause must be a list ([params] body)".to_string(),
                location: ErrorLocation::from_span(sexp.span()),
            });
        }
    };

    if children.len() != 2 {
        return Err(CranelispError::ParseError {
            message: "defmacro clause requires params and body".to_string(),
            location: ErrorLocation::from_span(span),
        });
    }

    let bracket_items = match &children[0] {
        Sexp::Bracket(items, _) => items,
        _ => {
            return Err(CranelispError::ParseError {
                message: "defmacro clause params must be a bracket list".to_string(),
                location: ErrorLocation::from_span(children[0].span()),
            });
        }
    };

    let (fixed_params, rest_param) = parse_param_items(bracket_items)?;
    Ok(MacroClause {
        fixed_params,
        rest_param,
        body_sexp: children[1].clone(),
    })
}

// ---------------------------------------------------------------------------
// Macro clause defn synthesis
// ---------------------------------------------------------------------------

/// The name at the head of every clause's form, replaced on the built function:
/// a definition's head refuses the clause's own key (spec §1.4.9).
const MACRO_CLAUSE_HEAD: &str = "macro-clause";

/// A local the synthesised clause binds beside the program's own names. The
/// number tells apart the locals of one role within a clause.
///
/// [`ClauseLocals::name`] is the one place these are spelled
/// (`design/frontend/defmacro-synthesis.md` §2.4).
#[derive(Debug, Clone, Copy)]
enum ClauseLocal {
    /// The first parameter, the list of arguments.
    Args,
    /// The second parameter, the identity of the macro call.
    Call,
    /// The arguments after a fixed parameter.
    Tail(usize),
    /// The argument that a bracket pattern opens.
    Bracket(usize),
    /// The items of that bracket.
    Items(usize),
    /// The items after a fixed name inside a bracket pattern.
    InnerTail(usize),
}

/// The prefix of one clause's locals, `clause<n>-`, with the smallest `n` for
/// which no symbol of the clause's parameters and body starts so. The locals
/// then meet no name the clause holds, written or built by a macro, and depend
/// on the clause's text alone.
struct ClauseLocals {
    prefix: String,
}

impl ClauseLocals {
    fn for_clause(clause: &MacroClause) -> Self {
        let mut held = HashSet::new();
        let mut note = |name: &str| {
            if name.starts_with("clause") {
                held.insert(name.to_string());
            }
        };
        for param in &clause.fixed_params {
            match param {
                MacroParam::Name(name) => note(name),
                MacroParam::Bracket { fixed, rest } => {
                    fixed.iter().chain(rest).for_each(|n| note(n))
                }
            }
        }
        clause.rest_param.iter().for_each(|n| note(n));
        note_symbols(&clause.body_sexp, &mut note);
        let prefix = (0..)
            .map(|n| format!("clause{n}-"))
            .find(|prefix| !held.iter().any(|name| name.starts_with(prefix.as_str())))
            .unwrap_or_default();
        ClauseLocals { prefix }
    }

    fn name(&self, local: ClauseLocal) -> String {
        let prefix = &self.prefix;
        match local {
            ClauseLocal::Args => format!("{prefix}args"),
            ClauseLocal::Call => format!("{prefix}call"),
            ClauseLocal::Tail(n) => format!("{prefix}tail-{n}"),
            ClauseLocal::Bracket(n) => format!("{prefix}bracket-{n}"),
            ClauseLocal::Items(n) => format!("{prefix}items-{n}"),
            ClauseLocal::InnerTail(n) => format!("{prefix}inner-tail-{n}"),
        }
    }
}

/// Calls `note` with every symbol in `sexp`, quoted data included.
fn note_symbols(sexp: &Sexp, note: &mut impl FnMut(&str)) {
    match sexp {
        Sexp::Symbol(name, _, _) => note(name),
        Sexp::List(items, _) | Sexp::Bracket(items, _) => {
            items.iter().for_each(|item| note_symbols(item, note));
        }
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => {
            note_symbols(annotation, note);
            note_symbols(subject, note);
        }
        Sexp::Int(..) | Sexp::Float(..) | Sexp::Bool(..) | Sexp::Str(..) | Sexp::Comment(..) => {}
    }
}

/// Synthesise the function that runs one clause of a macro, and give it `name`.
///
/// The function takes the macro's arguments as a list and the identity of the
/// macro call, and returns the expansion. Its type is
/// `(Fn [(macros/SList macros/Sexp) primitives/String] macros/Sexp)`, for every
/// clause, whether or not the clause holds an `x#`. It owns both arguments.
///
/// `name` is the caller's key for the clause
/// ([`cranelisp_types::macro_clause_name`]), which no definition written in
/// source can have.
///
/// `clause` must hold its body as written, as [`parse_defmacro`] and
/// [`crate::build_form`] give it. `span` is the `defmacro` form's.
///
/// # The identity of a macro call
///
/// Each `x#` in the clause gives the name `x__auto_<n>_<identity>`, where `n` is
/// the template's place in the clause. The caller passes one identity at each
/// invocation, such that:
///
/// - it is not empty, holds only characters that may stand inside a symbol, and
///   starts with a letter or a digit;
/// - it never holds `__auto_`, so a name reads back to one stem, one template
///   and one call;
/// - it differs between two invocations made for one written form, and between
///   different written calls;
/// - it is the same when one written call is expanded again.
///
/// # Errors
///
/// What the clause's body is refused for, located in the `defmacro` form: a body
/// that does not build, or an `x#` in a template inside a `fn`.
pub fn synthesize_macro_clause_defn(
    name: Symbol,
    clause: &MacroClause,
    span: Span,
) -> Result<Defn, CranelispError> {
    let lowered = ClauseForm::of(clause, span).lowered()?;
    let mut defn = crate::ast_builder::build_lowered_defn(&lowered)?;
    defn.name = name;
    Ok(defn)
}

/// The function of one clause, as a form.
///
/// ```text
/// (defn- macro-clause
///   [:(macros/SList macros/Sexp) ARGS :primitives/String CALL]
///   (match ARGS
///     [(macros/SCons param1 TAIL1)
///       (match TAIL1
///         [(macros/SCons param2 TAIL0)
///           :macros/Sexp <body>]
///         [_ (macros/SexpInt 0)])]
///     [_ (macros/SexpInt 0)]))
/// ```
///
/// - `ARGS`, `CALL` and `TAILn` are the clause's own locals ([`ClauseLocals`]).
/// - Names of types and constructors are qualified, because the function lands in
///   the user's module, which need not import `macros` (Principle 17).
/// - The wildcard arms never run, since arity is checked before invocation; the
///   type checker requires them.
pub(crate) struct ClauseForm {
    pub(crate) form: Sexp,
    /// The parameter that holds the identity of the call.
    call: String,
}

impl ClauseForm {
    pub(crate) fn of(clause: &MacroClause, span: Span) -> ClauseForm {
        let locals = ClauseLocals::for_clause(clause);
        let args = locals.name(ClauseLocal::Args);
        let call = locals.name(ClauseLocal::Call);
        let body = build_macro_param_chain(
            &locals,
            &args,
            &clause.fixed_params,
            &clause.rest_param,
            constrain_to_sexp(&clause.body_sexp),
        );
        let args_type = synth::list(vec![
            synth::reference("macros", "SList"),
            synth::reference("macros", "Sexp"),
        ]);
        let params = synth::bracket(vec![
            synth::annotated(args_type, synth::sym(&args)),
            synth::annotated(synth::reference("primitives", "String"), synth::sym(&call)),
        ]);
        let form = Sexp::List(
            vec![
                synth::sym("defn-"),
                synth::sym(MACRO_CLAUSE_HEAD),
                params,
                body,
            ],
            span,
        );
        ClauseForm { form, call }
    }

    /// The form with its templates lowered.
    pub(crate) fn lowered(&self) -> Result<Sexp, CranelispError> {
        crate::quasiquote::expand_clause(&self.form, &self.call)
    }
}

/// `:macros/Sexp <body>`, carrying the body's own source span.
///
/// This one node constrains every clause shape to return `Sexp` (spec §9.2.3),
/// and typecheck reports a mismatch at the annotation's span, so the error
/// names the offending body inside the `defmacro` form (§9.9.1). It is the one
/// synthesised node with a source span; the dead match arms keep synthetic
/// spans and agree with it.
fn constrain_to_sexp(body: &Sexp) -> Sexp {
    Sexp::Annotated {
        annotation: Box::new(synth::reference("macros", "Sexp")),
        subject: Box::new(body.clone()),
        span: body.span(),
    }
}

// ---------------------------------------------------------------------------
// Match chain building (Sexp-level)
// ---------------------------------------------------------------------------

/// Build nested match Sexps to destructure the argument SList.
///
/// Each fixed param peels one `(macros/SCons param tail)` from the list.
/// A rest param binds the remaining tail directly.
fn build_macro_param_chain(
    locals: &ClauseLocals,
    scrutinee_name: &str,
    params: &[MacroParam],
    rest_param: &Option<Symbol>,
    body: Sexp,
) -> Sexp {
    if params.is_empty() {
        if let Some(rest_name) = rest_param {
            // Bind remaining list to rest_name via a var pattern.
            return make_match_sexp(scrutinee_name, make_var_pattern(rest_name), body);
        }
        return body;
    }

    let param = &params[0];
    let is_last = params.len() == 1;

    match param {
        MacroParam::Name(pname) => {
            let tail_binding = compute_tail_binding(locals, is_last, rest_param, params.len());
            let inner = if is_last && rest_param.is_some() {
                body
            } else {
                build_macro_param_chain(locals, &tail_binding, &params[1..], rest_param, body)
            };
            make_scons_match(scrutinee_name, pname, &tail_binding, inner)
        }
        MacroParam::Bracket { fixed, rest } => {
            let tail_binding = compute_tail_binding(locals, is_last, rest_param, params.len());
            let bracket = params.len();
            let continuation = if is_last && rest_param.is_some() {
                body
            } else {
                build_macro_param_chain(locals, &tail_binding, &params[1..], rest_param, body)
            };
            let bracket_inner =
                build_bracket_destructure_sexp(locals, bracket, fixed, rest, continuation);
            make_scons_match(
                scrutinee_name,
                &locals.name(ClauseLocal::Bracket(bracket)).into(),
                &tail_binding,
                bracket_inner,
            )
        }
    }
}

/// Compute the tail binding name for a param chain step.
fn compute_tail_binding(
    locals: &ClauseLocals,
    is_last: bool,
    rest_param: &Option<Symbol>,
    remaining: usize,
) -> String {
    if is_last {
        if let Some(rest_name) = rest_param {
            return rest_name.to_string();
        }
        locals.name(ClauseLocal::Tail(0))
    } else {
        locals.name(ClauseLocal::Tail(remaining - 1))
    }
}

/// Build a match Sexp that peels one SCons:
/// ```text
/// (match <scrutinee>
///   [(macros/SCons <head> <tail>) <body>]
///   [_ (macros/SexpInt 0)])
/// ```
///
/// The wildcard arm is unreachable — macro arity is validated before invocation —
/// but the typechecker requires exhaustive match coverage on SList.
fn make_scons_match(scrutinee_name: &str, head_name: &Symbol, tail_name: &str, body: Sexp) -> Sexp {
    // The SCons DESTRUCTURING pattern shares the `(macros/SCons head tail)` shape
    // that `synth::cons` builds for construction (audit R4).
    let pattern = synth::cons(synth::sym(head_name), synth::sym(tail_name));
    make_match_sexp_exhaustive(scrutinee_name, pattern, body)
}

/// Build `(match <scrutinee> [<pattern> <body>])`.
///
/// The arms bracket uses `Sexp::Bracket` per the AST builder's `build_match`
/// expectation (it calls `expect_bracket` on the third element).
fn make_match_sexp(scrutinee_name: &str, pattern: Sexp, body: Sexp) -> Sexp {
    let arm = synth::bracket(vec![pattern, body]);
    synth::list(vec![synth::sym("match"), synth::sym(scrutinee_name), arm])
}

/// Build `(match <scrutinee> [<pattern> <body> _ <dead>])`.
///
/// Like `make_match_sexp` but adds a wildcard arm for exhaustiveness. The dead
/// arm body is `(macros/SexpInt 0)` — a valid Sexp value that will never execute
/// because macro arity is validated before invocation.
///
/// The AST builder expects match syntax as `(match scrutinee [pat1 body1 pat2 body2 ...])`
/// with all pattern-body pairs in a single bracket.
fn make_match_sexp_exhaustive(scrutinee_name: &str, pattern: Sexp, body: Sexp) -> Sexp {
    // Dead arm body: (macros/SexpInt 0)
    let dead_body = synth::list(vec![synth::reference("macros", "SexpInt"), synth::int(0)]);

    // All arms in a single bracket: [pattern body _ dead_body]
    let arms = synth::bracket(vec![pattern, body, synth::sym("_"), dead_body]);

    synth::list(vec![synth::sym("match"), synth::sym(scrutinee_name), arms])
}

/// Build a var pattern (just a symbol that binds the whole scrutinee).
fn make_var_pattern(name: &Symbol) -> Sexp {
    synth::sym(name)
}

/// Build bracket destructuring: match against SexpBracket, then destructure inner SList.
///
/// Generates:
/// ```text
/// (match BRACKET
///   [(macros/SexpBracket ITEMS)
///     (match ITEMS
///       [(macros/SCons x INNER-TAIL1)
///         (match INNER-TAIL1
///           [(macros/SCons y INNER-TAIL0) <continuation>])])])
/// ```
///
/// The inner tails have a role of their own: with the outer tails' names they
/// would shadow a tail the chain has still to open.
fn build_bracket_destructure_sexp(
    locals: &ClauseLocals,
    bracket: usize,
    fixed: &[Symbol],
    rest: &Option<Symbol>,
    continuation: Sexp,
) -> Sexp {
    let inner_name = locals.name(ClauseLocal::Items(bracket));

    // Build the inner destructuring of the SList.
    let inner_body = build_inner_slist_chain(locals, &inner_name, fixed, rest, continuation);

    // Outer match: (match BRACKET [(macros/SexpBracket ITEMS) <inner_body>] [_ ...])
    // Wildcard arm needed for exhaustiveness — Sexp has 7 constructors.
    let bracket_pattern = synth::list(vec![
        synth::reference("macros", "SexpBracket"),
        synth::sym(&inner_name),
    ]);

    make_match_sexp_exhaustive(
        &locals.name(ClauseLocal::Bracket(bracket)),
        bracket_pattern,
        inner_body,
    )
}

/// Build nested SCons match chain for bracket destructuring inner elements.
fn build_inner_slist_chain(
    locals: &ClauseLocals,
    scrutinee_name: &str,
    fixed: &[Symbol],
    rest: &Option<Symbol>,
    body: Sexp,
) -> Sexp {
    if fixed.is_empty() {
        if let Some(rest_name) = rest {
            return make_match_sexp(scrutinee_name, make_var_pattern(rest_name), body);
        }
        return body;
    }

    let head = &fixed[0];
    let is_last = fixed.len() == 1;
    let tail_binding = if is_last {
        if let Some(rest_name) = rest {
            rest_name.to_string()
        } else {
            locals.name(ClauseLocal::InnerTail(0))
        }
    } else {
        locals.name(ClauseLocal::InnerTail(fixed.len() - 1))
    };

    let inner = if is_last && rest.is_some() {
        body
    } else {
        build_inner_slist_chain(locals, &tail_binding, &fixed[1..], rest, body)
    };

    make_scons_match(scrutinee_name, head, &tail_binding, inner)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests;
