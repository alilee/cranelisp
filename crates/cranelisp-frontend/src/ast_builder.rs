//! AST builder: converts S-expressions to per-form parser-stage entries.
//!
//! Post-FIXME-0156 (Wave 3a-β) the public surface is two free functions:
//!   - `build_form(&Sexp) -> Result<Vec<ParsedEntry>, CranelispError>` —
//!     dispatches on the top-level form head (`defn` / `deftype` /
//!     `deftrait` / `impl` / `defmacro`) and yields one or more
//!     transient `ParsedEntry` values for the orchestrator to feed into
//!     the cluster-atomic typecheck.
//!   - `build_expr(&Sexp) -> Result<Expr, CranelispError>` — pure
//!     structural transform of a single S-expression into an `Expr`,
//!     used by REPL eval of bare expressions and recursively by the
//!     per-shape parsers when lowering bodies.
//!
//! Per-shape parsers (`parse_defn`, `parse_deftype`, `parse_deftrait`,
//! `parse_impl`) are `pub(crate)` helpers invoked from `build_form`.
//! Pre-AST forms (`begin`, `mod`/`mod-`, `import`, `export`, `platform`)
//! are rejected — the orchestrator must peel them off before calling
//! `build_form`. Callers must expand macros before calling either
//! function.

use std::collections::HashSet;

use cranelisp_types::{
    BoundRef, ConstructorDef, CranelispError, Defn, DefnVariant, ErrorLocation, Expr, FieldDef,
    MatchArm, ModuleFullPath, ParsedEntry, Pattern, ReferenceScope, Sexp, Span, Symbol, SymbolRef,
    TopLevel, TraitDecl, TraitHead, TraitImpl, TraitName, TraitRef, TypeExpr, TypeName, TypeRef,
    UnresolvedTraitMethodSig, Visibility,
};

use crate::reader::SymbolSpelling;

// `(trace ...)` build is mode-agnostic and works in ALL build modes including
// `--link` — the trace bodies are ordinary intrinsics resolved in every mode
// (see design/arch/tracing.md §2.5). `trace` is a root special form: its name
// is reserved and cannot be defined or bound (see `reject_reserved_binder_name`
// + spec/02-grammar.md §2.9).
// `Defn` is used by `build_impl_method` to package a method into the
// `TraitImpl.methods` list. `TopLevel` is named by `build_forms` (S81, BC §1
// invariant 9) — the form-sequence builder that pairs a leading `:Type` with
// the following top-level form and yields the bare-expression `TopLevel::Expr`
// shape int's orchestration consumes. `Program` remains unnamed by frontend
// code.

use crate::defmacro::parse_defmacro;
use crate::nesting::GateLevel;

// ---------------------------------------------------------------------------
// Error helpers
// ---------------------------------------------------------------------------

fn parse_err(message: &str, span: Span) -> CranelispError {
    CranelispError::ParseError {
        message: message.to_string(),
        location: ErrorLocation::from_span(span),
    }
}

/// The ONE qualified-name splitter for the frontend (audit R2, FIXME 0677).
///
/// A written name is qualified **iff** splitting at the LAST `/` yields two
/// NON-EMPTY halves — `Some((module, bare))`. A bare name, a bare `/` operator,
/// and a degenerate `foo/` / `/bar` all return `None` (Principle 16: punctuation
/// symbols are not special; a bare `/` is the legitimate division-operator
/// name). This is the frontend twin of `cranelisp_types::resolve::split_qualified`
/// (crate-private there — the frontend keeps its own copy rather than widen the
/// types-crate surface, no cross-crate need). Every place that used to hand-roll
/// `name.rsplit_once('/')` with the both-halves-non-empty guard
/// (`reject_qualified_binder_head`, `type_ref_from_name`, `trait_ref_from_name`
/// and `module_extract`'s import/export entry classification) delegates here so the split grammar
/// cannot drift across sites.
pub(crate) fn split_qualified_name(name: &str) -> Option<(&str, &str)> {
    name.rsplit_once('/')
        .filter(|(module, bare)| !module.is_empty() && !bare.is_empty())
}

/// The ONE dotted-name splitter (`design/frontend/binder-head-reject.md` §2.2;
/// 0702 Ruling 1; `design/frontend/modules.md` §2.2).
///
/// A written name is a dotted spelling **iff** splitting at the LAST `.` yields
/// two NON-EMPTY halves — the exact both-halves-non-empty discipline
/// [`split_qualified_name`] uses (Principle 16). `.` is reserved for type/trait
/// qualification (spec/05-definitions.md §5, `[S115]`); a binder never carries
/// one. The reader only ever forms a dotted SYMBOL with non-empty segments
/// (`read_dotted_name` requires a valid member after each `.`), so a
/// lone/leading/trailing `.` is not a dotted spelling — mirroring how a bare `/`
/// is not qualified.
///
/// Deliberately **NOT** a widening of [`split_qualified_name`]: that one serves
/// **references** (`type_ref_from_name` / `trait_ref_from_name`), where a dotted
/// spelling is LEGAL (`Maybe.Some`, a dotted module path in an import) and
/// splitting it would corrupt the reference.
///
/// Two readers, and only two. For binder checks it is consumed **only** inside
/// [`reject_qualified_binder_head`] — the single-source property the 0703
/// no-new-mirror constraint requires (Principle 7): there is no second
/// `.`-checking predicate for binder purposes anywhere in the crate. The one
/// reference reader is `module_extract`'s import/export entry classification,
/// which derives a dotted entry's bound local name (`Type.member` binds
/// `member`) and recognises a non-bare member-glob parent.
pub(crate) fn split_dotted_name(name: &str) -> Option<(&str, &str)> {
    name.rsplit_once('.')
        .filter(|(head, member)| !head.is_empty() && !member.is_empty())
}

/// The reserved words of spec §2.9, in the specification's order: the one
/// set every binder and definition position refuses. A reserved word is
/// recognised by the parser and cannot be shadowed, so no program may define
/// or bind it. `begin` and `lambda` are recognised too but are not in §2.9, so
/// they stay bindable.
pub(crate) const RESERVED_BINDER_NAMES: &[&str] = &[
    "defn",
    "defn-",
    "deftype",
    "deftype-",
    "deftrait",
    "deftrait-",
    "impl",
    "defmacro",
    "defmacro-",
    "mod",
    "mod-",
    "import",
    "export",
    "platform",
    "let",
    "if",
    "fn",
    "match",
    "trace",
];

/// Reject `name` in a binder or definition position when it is a reserved
/// word (spec §2.9). Single-sourced (Principle 7) so every binder site — a
/// definition, method or product-field name, a parameter, a `let`, `fn` or pattern
/// binder, a type-variable binder, a macro name or parameter, a module or
/// platform declaration's name, a module alias, a renamed import's local —
/// enforces the identical rule. A sum payload label is not a binder (spec
/// §5.2.2) and is not checked.
///
/// Reference and head position is NOT a binder: `(trace expr)` stays the
/// special-form dispatch and never reaches this check. Constructor names in
/// patterns are references, not binders.
pub(crate) fn reject_reserved_binder_name(name: &str, span: Span) -> Result<(), CranelispError> {
    if RESERVED_BINDER_NAMES.contains(&name) {
        return Err(parse_err(
            &format!("'{name}' is a reserved word and cannot be defined or bound (spec §2.9)"),
            span,
        ));
    }
    Ok(())
}

/// Reject a qualified (`/`-bearing) **or dotted (`.`-bearing)** spelling in a
/// BINDER position.
///
/// A binder is not a reference (spec/05-definitions.md §5, "Declaration heads
/// are binders") — it introduces a NEW name into the CURRENT module or scope and
/// MUST be a bare (unqualified) symbol. A qualified spelling (`fmt/foo`,
/// `fmt/Foo`) is a compile-time error; there is no mechanism for declaring a
/// name into another module. This is the exact dual of the §8.5 reference
/// splitters (`type_ref_from_name` / `trait_ref_from_name`) that split a
/// *reference* at the last `/`: a reference reaches across modules; a binder
/// never does.
///
/// A **dotted** spelling (`a.b`, `A.B`) is equally a compile-time error (user
/// ruling 2026-07-21, spec §5 `[S115]`; 0702 Ruling 1): `.` is reserved for
/// type/trait qualification — a *reference* device — and the language has no
/// notion of defining a name into a nested path, so a dotted binder has no
/// meaning to give. **Reference** positions keep their dots (the `Maybe.Some`
/// ctor-pattern head §6.2.1, `Type.field` accessors, dotted type/trait refs
/// §8.5, dotted module paths in imports) — the rule is drawn at the
/// binder/reference line, identically for both separators.
///
/// Single-sourced (Principle 7) so every binder site — the §5 declaration heads
/// AND the value-level locals (`let`/`match`/params) — enforces the identical
/// rule on BOTH axes; the sibling of [`reject_reserved_binder_name`]: one gates
/// reserved names (`trace`), one gates qualified/dotted spellings; both fire
/// where binder-ness is decided (Principle 18). Widening the `.` axis is exactly
/// this one predicate plus the one delegated-to [`split_dotted_name`] — never a
/// per-position `contains('.')` gate (0703's no-new-mirror constraint).
///
/// A name is qualified iff splitting at the LAST `/` yields two NON-EMPTY halves
/// (and dotted iff the same holds at the last `.`) — the exact guard the §8.5
/// reference splitters use, so this is their precise dual. The both-halves-
/// non-empty condition is load-bearing (Principle 16): a bare `/` is the
/// legitimate division-operator name (`(deftrait Num (/ [a b] self) …)`,
/// `stdlib/num/num.cl`), and `/`, `foo/`, `/bar` all split to an empty half and
/// are therefore NOT qualified — a coarse `contains('/')` would wrongly reject
/// the `/` operator binder, and a coarse `contains('.')` would wrongly reject a
/// degenerate lone/leading/trailing `.`.
///
/// The `/` arm is checked first, so a `module/…` binder reports the qualifier
/// fault. The message is deliberately **position-neutral** ("a binder must be a
/// bare (unqualified) name", FIXME 0711): the one string is shared by head and
/// value-level positions, so it must not say "definition head" at a `let`/
/// `match`/param binder. No position noun is threaded through the ~20 call sites
/// (Principle 6).
pub(crate) fn reject_qualified_binder_head(name: &str, span: Span) -> Result<(), CranelispError> {
    if let Some((_module, bare)) = split_qualified_name(name) {
        return Err(parse_err(
            &format!(
                "'{name}' is a qualified name, but a binder must be a bare (unqualified) name — \
                 write '{bare}' (a binder introduces a name into the current module or scope; use \
                 an import or qualified reference to reach another module)"
            ),
            span,
        ));
    }
    if let Some((_head, member)) = split_dotted_name(name) {
        return Err(parse_err(
            &format!(
                "'{name}' is a dotted name, but a binder must be a bare (unqualified) name — \
                 write '{member}' ('.' is reserved for type/trait qualification)"
            ),
            span,
        ));
    }
    Ok(())
}

/// How the reader reads the whole of `name` as a definition's name, or `None`
/// when source cannot spell it (spec §1.4.9).
///
/// The test is the reader itself, less the marked symbols it accepts that are
/// not names (`$x`, `x#`, `%1`, `&x`). A qualified or dotted spelling is one
/// symbol to the reader, so each caller refuses that first.
pub(crate) fn spelled_definition_name(name: &str) -> Option<SymbolSpelling> {
    reject_non_ring0_symbol(name, Span::SYNTHETIC).ok()?;
    crate::reader::read_whole_symbol(name)
}

/// `name` as a diagnostic shows it. A macro can build a name from any text, so
/// its control characters are escaped.
pub(crate) fn shown_definition_name(name: &str) -> String {
    name.chars().fold(String::new(), |mut shown, c| {
        if c.is_control() {
            shown.extend(c.escape_debug());
        } else {
            shown.push(c);
        }
        shown
    })
}

/// Reject a name that no definition may have: a qualified or dotted spelling
/// (by [`reject_qualified_binder_head`]), then any text source cannot spell as
/// one bare name (spec §1.4.9).
///
/// Every definition head calls this, whether its form was written or built by
/// a macro, so no program can define a key of the compiler's own, such as
/// `(macro m 0)`. A local binder calls the qualified reject alone: its name is
/// never a table key and is never saved by itself
/// (`design/frontend/binder-head-reject.md` §7.2).
pub(crate) fn reject_invalid_definition_name(name: &str, span: Span) -> Result<(), CranelispError> {
    reject_qualified_binder_head(name, span)?;
    if spelled_definition_name(name).is_none() {
        return Err(parse_err(
            &format!(
                "`{}` is not a valid name for a definition: a name starts with a letter or `_` \
                 and goes on with letters, digits, `_`, `-`, `?` or `!`, or it is an operator \
                 such as `+` or `->`",
                shown_definition_name(name)
            ),
            span,
        ));
    }
    Ok(())
}

/// Reject `self` at a type-variable binder: a `deftrait` or `impl` head's
/// constructor variable, a bracketed impl-fixed variable, and a `deftype`
/// parameter (`design/frontend/trait-impl-head-parse.md` §3.1).
///
/// Every lowercase symbol is a type variable except `self`, which names the
/// implementing type (spec §2.4.2, §2.4.3), so a binder spelled `self` would
/// bind a variable no annotation can name. Value binders keep `self`
/// (`(defn show [self] …)`), so the name is not a reserved binder name. Each
/// site calls this after its symbol, case and bare checks.
pub(crate) fn reject_self_type_variable(name: &str, span: Span) -> Result<(), CranelispError> {
    if name == "self" {
        return Err(parse_err(
            "`self` names the implementing type and cannot be a type variable — write another \
             lowercase name, such as `a`",
            span,
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Sexp inspection helpers
// ---------------------------------------------------------------------------

fn expect_symbol(sexp: &Sexp) -> Result<(&str, Span), CranelispError> {
    match sexp {
        Sexp::Symbol(s, span, _) => Ok((s.as_str(), *span)),
        _ => Err(parse_err("expected symbol", sexp.span())),
    }
}

/// A symbol at a reference position: its spelling, span and reference scope,
/// read together so a reference node cannot be built without its scope
/// (`design/frontend/reference-scope.md` §4).
fn expect_reference_symbol(sexp: &Sexp) -> Result<(&str, Span, &ReferenceScope), CranelispError> {
    match sexp {
        Sexp::Symbol(s, span, scope) => Ok((s.as_str(), *span, scope)),
        _ => Err(parse_err("expected symbol", sexp.span())),
    }
}

fn expect_list(sexp: &Sexp) -> Result<(&[Sexp], Span), CranelispError> {
    match sexp {
        Sexp::List(children, span) => Ok((children.as_slice(), *span)),
        _ => Err(parse_err("expected list", sexp.span())),
    }
}

fn expect_bracket(sexp: &Sexp) -> Result<(&[Sexp], Span), CranelispError> {
    match sexp {
        Sexp::Bracket(children, span) => Ok((children.as_slice(), *span)),
        _ => Err(parse_err("expected bracket", sexp.span())),
    }
}

/// Extract an optional docstring from `children[start]`. Returns `(docstring, next_pos)`.
fn extract_optional_docstring(children: &[Sexp], start: usize) -> (Option<String>, usize) {
    if start < children.len()
        && let Sexp::Str(s, _) = &children[start]
    {
        return (Some(s.clone()), start + 1);
    }
    (None, start)
}

fn is_uppercase_start(s: &str) -> bool {
    // For module-qualified names like `macros/Sexp`, the type-vs-variable
    // distinction is on the name part AFTER the final slash. `macros/Sexp`
    // is a named type (uppercase after slash); `a` or `module/a` would be
    // a type variable. The slash itself is rejected by the reader for
    // type-variable names (they're bare lowercase identifiers).
    let bare = s.rsplit('/').next().unwrap_or(s);
    bare.starts_with(|c: char| c.is_uppercase())
}

/// The kind of a top-level form head. The ONE head-vocabulary classifier (audit
/// R3, FIXME 0678): every site that dispatches on a form head — `build_form_inner`
/// (per-form dispatch), `is_top_level_form_sexp` (build_form-vs-bare-expr
/// routing), and the test adapter — consumes [`classify_head`], so adding a
/// top-level head is exactly ONE edit here and the test router cannot drift from
/// the prod router (Principle 7).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum HeadKind {
    /// A definition form (`defn`/`deftype`/`deftrait`, with `-` = private):
    /// its `base` name (suffix stripped) and visibility.
    Def {
        base: &'static str,
        visibility: Visibility,
    },
    /// `defmacro` / `defmacro-`.
    Defmacro,
    /// `impl` (no visibility variant).
    Impl,
    /// `begin` — a cluster the orchestrator must flatten before per-form dispatch.
    Begin,
    /// A module-phase structural declaration (`mod`/`mod-`/`import`/`export`/
    /// `platform`) the orchestrator must peel before per-form dispatch. The
    /// payload names WHICH declaration so `module_extract`'s peel dispatch
    /// consumes this classification instead of re-listing the same vocabulary
    /// (FIXME 0703 (3), Principle 7).
    StructuralDecl(StructuralKind),
    /// Not a recognised top-level head — a bare expression / unknown form.
    Expr,
}

/// Which module-phase structural declaration a [`HeadKind::StructuralDecl`] head
/// names. The peel dispatch (`module_extract::extract_module_declarations`) needs
/// per-decl routing that [`classify_head`] would otherwise collapse; carrying it
/// as a payload keeps the vocabulary single-sourced (FIXME 0703 (3)).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StructuralKind {
    /// `mod` / `mod-` (visibility from the suffix).
    Mod(Visibility),
    /// `import`.
    Import,
    /// `export`.
    Export,
    /// `platform`.
    Platform,
}

/// Classify a form head symbol. The single source of the top-level head
/// vocabulary (FIXME 0678).
pub(crate) fn classify_head(head: &str) -> HeadKind {
    match head {
        "defn" => HeadKind::Def {
            base: "defn",
            visibility: Visibility::Public,
        },
        "defn-" => HeadKind::Def {
            base: "defn",
            visibility: Visibility::Private,
        },
        "deftype" => HeadKind::Def {
            base: "deftype",
            visibility: Visibility::Public,
        },
        "deftype-" => HeadKind::Def {
            base: "deftype",
            visibility: Visibility::Private,
        },
        "deftrait" => HeadKind::Def {
            base: "deftrait",
            visibility: Visibility::Public,
        },
        "deftrait-" => HeadKind::Def {
            base: "deftrait",
            visibility: Visibility::Private,
        },
        "defmacro" | "defmacro-" => HeadKind::Defmacro,
        "impl" => HeadKind::Impl,
        "begin" => HeadKind::Begin,
        "mod" => HeadKind::StructuralDecl(StructuralKind::Mod(Visibility::Public)),
        "mod-" => HeadKind::StructuralDecl(StructuralKind::Mod(Visibility::Private)),
        "import" => HeadKind::StructuralDecl(StructuralKind::Import),
        "export" => HeadKind::StructuralDecl(StructuralKind::Export),
        "platform" => HeadKind::StructuralDecl(StructuralKind::Platform),
        _ => HeadKind::Expr,
    }
}

/// True when `head` names a top-level definition/impl/macro form — the routing
/// predicate that sends a sexp to [`build_form`] rather than [`build_expr`].
/// Structural decls and `begin` are NOT included: they are peeled/flattened by
/// the orchestrator before dispatch (they answer `false` here). Single-sourced
/// via [`classify_head`] (FIXME 0678) so `build_forms` and the test adapter
/// share the ONE router.
pub(crate) fn head_is_top_level_form(head: &str) -> bool {
    matches!(
        classify_head(head),
        HeadKind::Def { .. } | HeadKind::Defmacro | HeadKind::Impl
    )
}

// ---------------------------------------------------------------------------
// Public API — `build_form` and `build_expr` (per FIXME 0156 + facade)
// ---------------------------------------------------------------------------

/// Build per-form [`ParsedEntry`] values from a single top-level
/// S-expression.
///
/// Dispatches on form head and returns a `Vec<ParsedEntry>` because
/// some shapes yield more than one entry per source form (notably
/// `defmacro` with multiple clauses, and `deftype` whose constructors
/// register independently via the ctor-as-Def synthesis path — see
/// crate-root preamble §"Deftype expander").
///
/// `build_form` is the **single public per-form dispatcher** for
/// top-level shapes (`defn` / `deftype` / `deftrait` / `impl` /
/// `defmacro`). Internally dispatches to per-shape `pub(crate)`
/// helpers (`parse_defn`, `parse_deftype`, `parse_deftrait`,
/// `parse_impl`, `parse_defmacro`).
///
/// # Caller contract
///
/// Bare expressions, structural decls (`mod`/`mod-`/`import`/`export`/
/// `platform`), and `begin` clusters must be handled by the orchestrator
/// BEFORE calling `build_form`:
/// - structural decls are peeled by
///   [`extract_module_declarations`](crate::extract_module_declarations);
/// - `begin` is flattened by [`flatten_begin`](crate::flatten_begin);
/// - bare expressions go through [`build_expr`].
///
/// `build_form` rejects these head shapes directly with a diagnostic
/// message to surface the missing orchestration step early. The integration
/// layer must expand macros before calling `build_form`; an unexpanded macro
/// call becomes a generic application and fails later with a confusing
/// diagnostic.
///
/// A form nesting past [`crate::COMPILATION_NESTING_LIMIT`], as built, is
/// refused at its deepest written node.
///
/// An `x#` at the outer level of a template is refused at the symbol, unless
/// the template is directly in a clause of a `defmacro`, outside any `fn`. A
/// `defmacro` yields its clause bodies as written, their templates not lowered.
///
/// See `design/frontend/ast-builder.md` §2.3 for the detailed
/// design.
pub fn build_form(sexp: &Sexp) -> Result<Vec<ParsedEntry>, CranelispError> {
    // Desugar the reader-quote family (`quote`/`quasiquote`/`unquote`/
    // `unquote-splicing`) as the FIRST step, before head-shape dispatch, so
    // quote/quasiquote are legal wherever an expression is legal (spec §9.4.4;
    // `design/frontend/quasiquote-fold.md` §1). Idempotent fixpoint (§2): one
    // pass leaves no quote head, so a form that was already desugared is
    // desugared again harmlessly.
    let desugared = desugar_form(sexp)?;
    build_form_inner(&desugared)
}

/// The tree the builder dispatches on for `sexp`: the fold's output, or a
/// `defmacro` as written. A `defmacro` is folded as clause synthesis folds its
/// clauses, for the refusals alone, because synthesis reads the written body
/// (`design/frontend/quasiquote-fold.md` §1.1).
fn desugar_form(sexp: &Sexp) -> Result<Sexp, CranelispError> {
    if crate::defmacro::is_defmacro(sexp) {
        crate::quasiquote::check_macro(sexp)?;
        return Ok(sexp.clone());
    }
    crate::quasiquote::expand_quasiquotes(sexp)
}

/// Builds the one function `form` defines, a synthesised `defn-` whose templates
/// are lowered.
pub(crate) fn build_lowered_defn(form: &Sexp) -> Result<Defn, CranelispError> {
    let entry = build_form_inner(form)?.pop();
    match entry.and_then(parsed_entry_to_top_level) {
        Some(TopLevel::Defn(defn)) => Ok(defn),
        other => unreachable!("invariant: a `defn-` builds one function, got {other:?}"),
    }
}

/// The per-form dispatch core. Assumes its input came from [`desugar_form`]
/// (the public [`build_form`] calls it first; [`build_forms`] maps it over the
/// whole slice up front and calls this directly). A surviving
/// `quote`/`quasiquote`/`unquote`/`unquote-splicing` head reaching the AST
/// builder via this core is caught by the [`build_list_expr`] backstop (§3).
fn build_form_inner(sexp: &Sexp) -> Result<Vec<ParsedEntry>, CranelispError> {
    let _level = GateLevel::enter(sexp)?;
    let (children, span) = match sexp {
        Sexp::List(c, s) if !c.is_empty() => (c.as_slice(), *s),
        Sexp::Comment(_, span) => {
            return Err(parse_err(
                "build_form: comment forms must be filtered by the caller",
                *span,
            ));
        }
        _ => {
            return Err(parse_err(
                "build_form expects a top-level form (list with a head symbol)",
                sexp.span(),
            ));
        }
    };

    let (head, head_span) = match &children[0] {
        Sexp::Symbol(s, sp, _) => (s.as_str(), *sp),
        _ => {
            return Err(parse_err(
                "build_form: top-level form head must be a symbol",
                children[0].span(),
            ));
        }
    };

    // Dispatch on the ONE head classifier (FIXME 0678). Pre-AST forms
    // (`begin` / structural decls) are the orchestrator's responsibility and
    // are rejected here to surface the missing peel/flatten step early.
    match classify_head(head) {
        HeadKind::Begin => Err(parse_err(
            "build_form: `(begin …)` must be flattened by the orchestrator before per-form dispatch",
            head_span,
        )),
        HeadKind::StructuralDecl(_) => Err(parse_err(
            "build_form: structural declarations must be peeled by `extract_module_declarations` before per-form dispatch",
            head_span,
        )),
        HeadKind::Defmacro => {
            let info = parse_defmacro(sexp)?;
            Ok(vec![ParsedEntry::Macro { info }])
        }
        HeadKind::Impl => parse_impl(children, span).map(|e| vec![e]),
        HeadKind::Def { base, visibility } => match base {
            "defn" => parse_defn(children, span, visibility).map(|e| vec![e]),
            "deftype" => parse_deftype(children, span, visibility),
            "deftrait" => parse_deftrait(children, span, visibility).map(|e| vec![e]),
            _ => unreachable!("invariant: classify_head returns a known Def base"),
        },
        HeadKind::Expr => Err(parse_err(
            &format!("unknown top-level form: `{head}`"),
            head_span,
        )),
    }
}

/// Build a sequence of top-level forms, consuming reader-folded annotations.
///
/// This is the **form-sequence boundary** (S81, BC §1 invariant 9): the
/// top-level consumer of `Sexp::Annotated`. The reader has already folded the
/// annotation and subject into one node, which builds as an `Expr::Annotate`
/// surfaced through `TopLevel::Expr`.
/// Every other sexp is delegated per-form:
/// - a top-level form (`defn`/`deftype`/`deftrait`/`impl`/`defmacro` and their
///   `-` variants) goes through [`build_form`], each resulting `ParsedEntry`
///   converted to its `TopLevel` shape; `Macro` and `Constructor` entries are
///   dropped (handled by the macro pipeline and ADT-constructor synthesis
///   respectively, outside the `TopLevel` typecheck dispatch — matching the
///   orchestrator's prior `build_program_compat` behaviour);
/// - any other sexp is a bare expression, built via [`build_expr`] and wrapped
///   as `TopLevel::Expr`.
///
/// # Caller contract
///
/// `sexps` MUST already be begin-flattened and have structural declarations
/// (`mod`/`mod-`/`import`/`export`/`platform`) peeled off — those are the
/// orchestrator's responsibility (via `flatten_begin` /
/// [`extract_module_declarations`](crate::extract_module_declarations)), the
/// same precondition [`build_form`] documents. Macros MUST be expanded before
/// calling `build_forms`.
///
/// A form nesting past [`crate::COMPILATION_NESTING_LIMIT`], as built, is
/// refused at its deepest written node.
///
/// An `x#` in a template is refused as [`build_form`] refuses it.
///
/// This is the entry the orchestrator (`int`) calls in place of driving a
/// per-sexp `build_form`/`build_expr` loop itself. Annotation folding remains
/// single-sourced in the reader (BC §1 invariant 9; Principle 7).
pub fn build_forms(sexps: &[Sexp]) -> Result<Vec<TopLevel>, CranelispError> {
    // Desugar the reader-quote family over the whole slice ONCE, up front —
    // before per-form dispatch (spec §9.4.4;
    // `design/frontend/quasiquote-fold.md` §1.1). `desugar_form`
    // preserves structure (each slice element maps to exactly one element, and
    // an `Sexp::Annotated` remains one node), so desugar-then-build is
    // order-safe (BC §1 invariant 9). Dispatch below runs on the desugared vec
    // and calls `build_form_inner` (already desugared — no redundant re-walk).
    let desugared: Vec<Sexp> = sexps
        .iter()
        .map(desugar_form)
        .collect::<Result<Vec<_>, _>>()?;
    let mut out: Vec<TopLevel> = Vec::with_capacity(desugared.len());
    for sexp in &desugared {
        if matches!(sexp, Sexp::Comment(_, _)) {
            continue;
        }
        if is_top_level_form_sexp(sexp) {
            for entry in build_form_inner(sexp)? {
                if let Some(tl) = parsed_entry_to_top_level(entry) {
                    out.push(tl);
                }
            }
        } else {
            out.push(TopLevel::Expr(build_expr(sexp)?));
        }
    }
    Ok(out)
}

/// Detect a top-level form head (`defn`/`deftype`/`deftrait`/`impl`/`defmacro`
/// and their `-` variants) so [`build_forms`] knows whether to route a sexp to
/// [`build_form`] or treat it as a bare expression. The head vocabulary is
/// single-sourced via [`head_is_top_level_form`] → [`classify_head`].
pub(crate) fn is_top_level_form_sexp(sexp: &Sexp) -> bool {
    if let Sexp::List(children, _) = sexp
        && let Some(Sexp::Symbol(head, _, _)) = children.first()
    {
        return head_is_top_level_form(head);
    }
    false
}

/// Convert a `ParsedEntry` to its `TopLevel` shape for [`build_forms`].
/// `Macro` and `Constructor` entries return `None` — they are handled by the
/// macro pipeline and ADT-constructor synthesis respectively, not by the
/// `TopLevel` typecheck dispatch (matching the orchestrator's prior
/// `build_program_compat`).
fn parsed_entry_to_top_level(entry: ParsedEntry) -> Option<TopLevel> {
    match entry {
        ParsedEntry::Def {
            name,
            variants,
            visibility,
            docstring,
            span,
        } => Some(TopLevel::Defn(Defn {
            name,
            docstring,
            variants,
            visibility,
            span,
        })),
        ParsedEntry::TypeDef {
            name,
            type_params,
            constructors,
            visibility,
            docstring,
            span,
        } => {
            // `TopLevel::TypeDef.type_params` is `Vec<Symbol>` — pass through
            // (both `ParsedEntry::TypeDef` and `TopLevel::TypeDef` carry
            // `Vec<Symbol>` per the S70 Phase 3 newtype fix).
            Some(TopLevel::TypeDef {
                name,
                docstring,
                type_params,
                constructors,
                visibility,
                span,
            })
        }
        ParsedEntry::TraitDecl { decl } => Some(TopLevel::TraitDecl(decl)),
        ParsedEntry::TraitImpl { impl_ } => Some(TopLevel::TraitImpl(impl_)),
        ParsedEntry::Macro { .. } | ParsedEntry::Constructor { .. } => None,
        // `ParsedEntry` is `#[non_exhaustive]`; any future parser-only entry
        // not surfaced as a `TopLevel` is dropped here, consistent with the
        // Macro/Constructor disposition.
        _ => None,
    }
}

// `build_expr` is the public per-form expression builder (see the function
// definition further below — promoted from internal helper to `pub` per
// FIXME 0156 + the Wave 3a facade).

// ---------------------------------------------------------------------------
// Rejection helpers
// ---------------------------------------------------------------------------

/// Reject reader-accepted symbol forms the builder does not yet lower.
fn reject_non_ring0_symbol(name: &str, span: Span) -> Result<(), CranelispError> {
    if name.starts_with('%') {
        return Err(parse_err(
            "percent parameters (`%1`, `%&`) are not yet supported — write an \
             explicit `(fn [x] …)` with named parameters",
            span,
        ));
    }
    if name.starts_with('$') {
        return Err(parse_err(
            "gensym (`$name`) is not yet supported — use a `let`-bound name",
            span,
        ));
    }
    if name.starts_with('&') {
        return Err(parse_err(
            "rest parameters (`&rest`) are not yet supported in expression \
             position — write explicit fixed parameters",
            span,
        ));
    }
    if name.ends_with('#') {
        return Err(parse_err(
            &format!(
                "`{name}` stands for a generated name, and is written only in a template \
                 directly in the body of a `defmacro`; use an ordinary name here"
            ),
            span,
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Per-shape parsers (pub(crate) helpers for build_form)
// ---------------------------------------------------------------------------

pub(crate) fn parse_defn(
    children: &[Sexp],
    span: Span,
    visibility: Visibility,
) -> Result<ParsedEntry, CranelispError> {
    // (defn name "doc"? [params] body)      -- single
    // (defn name "doc"? ([p] b) ([p] b))    -- multi
    if children.len() < 3 {
        return Err(parse_err("defn requires name and body", span));
    }

    let name = get_defn_name(&children[1])?;
    let (docstring, next) = extract_optional_docstring(children, 2);

    if next >= children.len() {
        return Err(parse_err("defn missing params or variants", span));
    }

    // Detect single vs multi: Bracket -> single, List -> multi
    let variants = match &children[next] {
        Sexp::Bracket(..) => {
            let params = build_annotated_params(&children[next])?;
            let body_start = next + 1;
            if body_start >= children.len() {
                return Err(parse_err("defn missing body", span));
            }
            if body_start + 1 != children.len() {
                return Err(parse_err("defn has extra forms after body", span));
            }
            let body = build_expr(&children[body_start])?;
            vec![DefnVariant { params, body, span }]
        }
        Sexp::List(..) => children[next..]
            .iter()
            .map(build_defn_variant)
            .collect::<Result<Vec<_>, _>>()?,
        _ => {
            return Err(parse_err(
                "defn: expected params [...] or variant (...)",
                children[next].span(),
            ));
        }
    };

    Ok(ParsedEntry::Def {
        name,
        variants,
        visibility,
        docstring,
        span,
    })
}

fn get_defn_name(sexp: &Sexp) -> Result<Symbol, CranelispError> {
    match sexp {
        Sexp::Symbol(name, span, _) => {
            reject_reserved_binder_name(name, *span)?;
            // A `defn`/`defn-` head — and, via `build_impl_method`, an impl-body
            // method-defn head — is a binder, so a qualified spelling is a
            // compile-time error (spec §5; S1). One seam covers both callers.
            reject_invalid_definition_name(name, *span)?;
            Ok(name.as_str().into())
        }
        _ => Err(parse_err("expected function name", sexp.span())),
    }
}

fn build_defn_variant(sexp: &Sexp) -> Result<DefnVariant, CranelispError> {
    let (children, span) = expect_list(sexp)?;
    if children.len() < 2 {
        return Err(parse_err("defn variant requires params and body", span));
    }
    if children.len() != 2 {
        return Err(parse_err("defn variant requires params and body", span));
    }
    let params = build_annotated_params(&children[0])?;
    let body = build_expr(&children[1])?;
    Ok(DefnVariant { params, body, span })
}

// ---------------------------------------------------------------------------
// deftype builder
// ---------------------------------------------------------------------------

enum TypeParamMode {
    Omitted,
    Written(Vec<Symbol>),
}

struct ParsedTypeHead {
    name: TypeName,
    mode: TypeParamMode,
}

struct ParsedFieldDef {
    name: Symbol,
    written_type: Option<TypeExpr>,
    span: Span,
}

struct ParsedConstructorDef {
    name: Symbol,
    docstring: Option<String>,
    fields: Vec<ParsedFieldDef>,
    span: Span,
}

pub(crate) fn parse_deftype(
    children: &[Sexp],
    span: Span,
    visibility: Visibility,
) -> Result<Vec<ParsedEntry>, CranelispError> {
    // (deftype Head "doc"? [:Type field ...])                    -- product
    // (deftype Head "doc"? Ctor1 (Ctor2 [:Type field ...]) ...) -- sum/enum
    //
    // Yields one ParsedEntry::TypeDef followed by one ParsedEntry::Constructor
    // per declared variant in source-declaration order.
    if children.len() < 2 {
        return Err(parse_err("deftype requires a type head", span));
    }

    let type_head = build_type_head(&children[1])?;
    let type_name = &type_head.name;
    let (docstring, next) = extract_optional_docstring(children, 2);

    if next >= children.len() {
        return Err(parse_err("deftype missing constructors", span));
    }

    // Detect product vs sum: Bracket -> product shorthand, otherwise constructors
    let is_product = matches!(&children[next], Sexp::Bracket(..));
    let (resolved_params, constructors) = match &children[next] {
        Sexp::Bracket(..) => {
            if next + 1 != children.len() {
                return Err(parse_err(
                    "product deftype has an unexpected trailing form after its field list",
                    children[next + 1].span(),
                ));
            }
            let fields = build_field_list(&children[next], FieldKind::ProductField)?;
            let ctor = ParsedConstructorDef {
                name: Symbol::from(type_name.as_ref()),
                docstring: None,
                fields,
                span,
            };
            resolve_type_def(&type_head.mode, vec![ctor])?
        }
        _ => {
            let mut seen = HashSet::new();
            let mut ctors = Vec::new();
            for form in &children[next..] {
                let ctor = build_constructor_def(form)?;
                if !seen.insert(ctor.name.clone()) {
                    let duplicate_span = match form {
                        Sexp::Symbol(_, span, _) => *span,
                        Sexp::List(items, _) => items[0].span(),
                        _ => form.span(),
                    };
                    return Err(parse_err(
                        &format!("duplicate constructor name '{}'", ctor.name),
                        duplicate_span,
                    ));
                }
                ctors.push(ctor);
            }
            resolve_type_def(&type_head.mode, ctors)?
        }
    };

    for ctor in &constructors {
        if !is_product && ctor.fields.is_empty() && ctor.name.as_ref() == type_name.as_ref() {
            return Err(parse_err(
                "a nullary constructor must have a name distinct from its type",
                ctor.span,
            ));
        }
        // Product field names mint accessors and must be unique. Sum payload
        // labels are constructor-local metadata: they may repeat across arms,
        // but a duplicate within one arm remains a malformed declaration.
        let mut field_names = HashSet::new();
        for field in &ctor.fields {
            if !field_names.insert(field.name.clone()) {
                return Err(parse_err(
                    &format!("duplicate field name '{}' in deftype", field.name),
                    field.span,
                ));
            }
        }
    }

    // ParsedEntry::TypeDef carries type_params as `Vec<Symbol>` per the
    // canonical types-crate shape (S70 Phase 3 step 2A); pass through.
    let mut out = Vec::with_capacity(constructors.len() + 1);
    out.push(ParsedEntry::TypeDef {
        name: type_name.clone(),
        type_params: resolved_params.clone(),
        constructors: constructors.clone(),
        visibility,
        docstring,
        span,
    });
    for ctor in &constructors {
        out.push(ParsedEntry::Constructor {
            name: ctor.name.clone(),
            of_type: type_name.clone(),
            fields: ctor.fields.clone(),
            span: ctor.span,
        });
    }
    Ok(out)
}

fn build_type_head(sexp: &Sexp) -> Result<ParsedTypeHead, CranelispError> {
    // Before the case rule, whose text does not show the name (spec §1.4.9).
    if let Sexp::Symbol(name, span, _) = sexp {
        reject_invalid_definition_name(name, *span)?;
    }
    match sexp {
        Sexp::Symbol(name, ..) if is_uppercase_start(name) => Ok(ParsedTypeHead {
            name: TypeName::from(name.as_str()),
            mode: TypeParamMode::Omitted,
        }),
        Sexp::List(children, span) => {
            if children.is_empty() {
                return Err(parse_err("empty type head", *span));
            }
            let (name, name_span) = expect_symbol(&children[0])?;
            // The head NAME of the `(Name params…)` arm is the binder (spec §5;
            // S2, list arm) — reject a qualified spelling before it re-roots
            // under the current module via `TypeName::from`.
            reject_invalid_definition_name(name, name_span)?;
            // The parenthesized head name must start uppercase, the SAME rule the
            // bare `Symbol` arm enforces via its match guard (spec §5.2 — a type
            // name is uppercase). Without this the list arm silently accepted a
            // lowercase head `(deftype (point a) …)` while the bare form
            // `(deftype point …)` was correctly rejected (audit S113 finding 2).
            if !is_uppercase_start(name) {
                return Err(parse_err("type name must start with uppercase", name_span));
            }
            if children.len() == 1 {
                return Err(parse_err(
                    &format!(
                        "parenthesized type head `({name})` must list at least one parameter; \
                         write the bare head `{name}` to omit the parameter list"
                    ),
                    *span,
                ));
            }
            let params: Vec<Symbol> = children[1..]
                .iter()
                .map(|s| {
                    let (n, n_span) = expect_symbol(s)?;
                    // A `deftype` type parameter is a BINDER (spec §5 binder table,
                    // `[S115]`) — it introduces a type variable into the type's
                    // scope — so a qualified/dotted spelling rejects here, located
                    // at the param span. Checked BEFORE the lowercase gate (the
                    // same qualified-before-case order the ctor-name arm uses):
                    // `is_uppercase_start` keys on the after-separator segment, so
                    // `prim/a` would otherwise pass the case gate and die
                    // downstream as an incidental `module 'prim' … not found` at a
                    // degenerate `0..0` span (0702 §3.2 rider). This is the ONE
                    // binder site that was never routed onto the shared helper; it
                    // is a routing call, not a copy of the predicate (Principle 7).
                    reject_reserved_binder_name(n, n_span)?;
                    reject_qualified_binder_head(n, n_span)?;
                    // A `deftype` type parameter is a type VARIABLE and MUST be a
                    // lowercase symbol (spec §2.2.2 `type_param = SYMBOL
                    // (* lowercase *)`; §2.4.2 — an uppercase symbol is a
                    // named-type reference, not a parameter binder). This
                    // converges deftype onto the SAME case rule
                    // `parse_trait_head_shape` already enforces for deftrait
                    // con-vars (M2-TP1/M2-TP2, audit R1 Done criterion). A
                    // silently-accepted uppercase param was the §2.2.2
                    // `class=silent-accept` defect.
                    if is_uppercase_start(n) {
                        return Err(parse_err(
                            &format!(
                                "type parameter `{n}` must be a lowercase symbol (a type \
                                 variable); an uppercase name is a named-type reference, not a \
                                 parameter (spec §2.2.2)"
                            ),
                            n_span,
                        ));
                    }
                    reject_self_type_variable(n, n_span)?;
                    Ok(n.into())
                })
                .collect::<Result<Vec<_>, CranelispError>>()?;
            Ok(ParsedTypeHead {
                name: TypeName::from(name),
                mode: TypeParamMode::Written(params),
            })
        }
        _ => Err(parse_err(
            "expected type name or (Name params...)",
            sexp.span(),
        )),
    }
}

fn build_constructor_def(sexp: &Sexp) -> Result<ParsedConstructorDef, CranelispError> {
    // Before the case rule, whose text does not show the name (spec §1.4.9).
    if let Sexp::Symbol(name, span, _) = sexp {
        reject_invalid_definition_name(name, *span)?;
    }
    match sexp {
        // Nullary: bare UpperName
        Sexp::Symbol(name, span, _) if is_uppercase_start(name) => Ok(ParsedConstructorDef {
            name: name.as_str().into(),
            docstring: None,
            fields: vec![],
            span: *span,
        }),
        // Data or nullary-with-doc: (UpperName "doc"? [fields]?)
        Sexp::List(children, span) => {
            if children.is_empty() {
                return Err(parse_err("empty constructor", *span));
            }
            let (name, name_span) = expect_symbol(&children[0])?;
            // A constructor name is a binder (spec §5.2.2) — a qualified spelling
            // `(deftype Shape (fmt/Circle …))` rejects here, span at the ctor name
            // (0660 cell (b)). Checked BEFORE the uppercase rule so a qualified
            // name names the qualified fault regardless of its after-slash case.
            reject_invalid_definition_name(name, name_span)?;
            // A constructor name must start uppercase (spec §5.2), the SAME rule
            // the bare-nullary arm enforces via its match guard. Without this the
            // list arm silently accepted a lowercase parenthesized constructor
            // `(deftype Shape (circle [:Int r]))` — callable but UNMATCHABLE in
            // patterns (patterns dispatch on uppercase constructor names). Located
            // at the name element, fix-naming (0660 cell (a)).
            if !is_uppercase_start(name) {
                let cap = {
                    let mut chars = name.chars();
                    match chars.next() {
                        Some(first) => first.to_uppercase().collect::<String>() + chars.as_str(),
                        None => name.to_string(),
                    }
                };
                return Err(parse_err(
                    &format!(
                        "constructor name `{name}` must start with uppercase so it is \
                         matchable in patterns (spec §5.2) — write `{cap}`"
                    ),
                    name_span,
                ));
            }
            let (docstring, next) = extract_optional_docstring(children, 1);

            if next == children.len() && docstring.is_none() {
                return Err(parse_err(
                    "parenthesized nullary constructor is invalid; write the bare constructor name",
                    *span,
                ));
            }

            let fields = if next < children.len() {
                match &children[next] {
                    Sexp::Bracket(..) => {
                        let fields = build_field_list(&children[next], FieldKind::SumLabel)?;
                        if fields.is_empty() {
                            return Err(parse_err(
                                "fielded constructor requires a non-empty field list; write a bare name for a nullary constructor",
                                children[next].span(),
                            ));
                        }
                        // A constructor is `( name docstring? field_list )` —
                        // NOTHING follows the field bracket (spec §5.2 grammar).
                        // A form after a VALID `[:Type name]` bracket was silently
                        // dropped (`(deftype Box (Box [:Int n] extra))` collapsed
                        // to a one-field `Box`). Reject it located — the
                        // constructor-position sibling of BD-A2, mirroring the
                        // `other =>` arm below and `parse_defn`'s trailing reject.
                        if next + 1 != children.len() {
                            return Err(parse_err(
                                &format!(
                                    "constructor `{name}` has an unexpected trailing form after \
                                     its field list — a constructor is `({name} [:Type name])` \
                                     with nothing after the field bracket (spec §5.2)"
                                ),
                                children[next + 1].span(),
                            ));
                        }
                        fields
                    }
                    // A trailing form that is neither a docstring nor a
                    // `[:Type name]` bracket is malformed (spec §5.2 requires
                    // constructor fields to be a bracketed list). Historically
                    // this fell through to `vec![]`, silently dropping the field
                    // and collapsing e.g. `(L :Int)` to a NULLARY constructor
                    // (a silent enum). Reject it with a self-documenting error.
                    other => {
                        return Err(parse_err(
                            &format!(
                                "constructor `{name}` field must be a bracketed `[:Type name]` \
                                 list; found a bare form with no field name. Write \
                                 `({name} [:Type name])` — e.g. `({name} [:Int n])`"
                            ),
                            other.span(),
                        ));
                    }
                }
            } else {
                vec![]
            };

            Ok(ParsedConstructorDef {
                name: name.into(),
                docstring,
                fields,
                span: *span,
            })
        }
        _ => Err(parse_err("expected constructor definition", sexp.span())),
    }
}

/// What a field's name is (spec §5.2.2).
#[derive(Clone, Copy)]
enum FieldKind {
    /// A product field: a binder that mints the accessor `Type.field`.
    ProductField,
    /// A sum payload label: match-only metadata that mints no name, so it is
    /// not a binder and a reserved word is accepted.
    SumLabel,
}

fn build_field_list(sexp: &Sexp, kind: FieldKind) -> Result<Vec<ParsedFieldDef>, CranelispError> {
    // Both kinds are saved, so both take the definition rule; only a product
    // field binds, so only it refuses a reserved word.
    let check_name = |name: &str, span: Span| -> Result<(), CranelispError> {
        if let FieldKind::ProductField = kind {
            reject_reserved_binder_name(name, span)?;
        }
        reject_invalid_definition_name(name, span)
    };
    let (items, _) = expect_bracket(sexp)?;
    let mut fields = Vec::new();
    for item in items {
        if let Sexp::Annotated {
            annotation,
            subject,
            ..
        } = item
        {
            let te = build_type_expr(annotation)?;
            let (name, name_span) = expect_symbol(subject)?;
            check_name(name, name_span)?;
            fields.push(ParsedFieldDef {
                name: name.into(),
                written_type: Some(te),
                span: name_span,
            });
        } else {
            // Preserve a missing type only long enough to issue the precise
            // §5.2.4 error below.
            let (name, name_span) = expect_symbol(item)?;
            check_name(name, name_span)?;
            fields.push(ParsedFieldDef {
                name: name.into(),
                written_type: None,
                span: name_span,
            });
        }
    }

    Ok(fields)
}

fn resolve_type_def(
    mode: &TypeParamMode,
    constructors: Vec<ParsedConstructorDef>,
) -> Result<(Vec<Symbol>, Vec<ConstructorDef>), CranelispError> {
    let type_params = match mode {
        TypeParamMode::Omitted => Vec::new(),
        TypeParamMode::Written(params) => params.clone(),
    };

    let bound_params: HashSet<Symbol> = match mode {
        TypeParamMode::Omitted => HashSet::new(),
        TypeParamMode::Written(params) => params.iter().cloned().collect(),
    };

    let constructors = constructors
        .into_iter()
        .map(|ctor| {
            let fields = ctor
                .fields
                .into_iter()
                .map(|field| {
                    let Some(type_expr) = field.written_type else {
                        return Err(parse_err(
                            &format!(
                                "field `{}` requires a written type; write `:Type {}`",
                                field.name, field.name
                            ),
                            field.span,
                        ));
                    };
                    if let Some(variable) =
                        first_unbound_type_variable(&type_expr, &bound_params)
                    {
                        return Err(parse_err(
                            &format!(
                                "type variable `{variable}` is not declared by the type head; add it to a parenthesized type head"
                            ),
                            field.span,
                        ));
                    };
                    Ok(FieldDef {
                        name: field.name,
                        type_expr,
                        span: field.span,
                    })
                })
                .collect::<Result<Vec<_>, CranelispError>>()?;
            Ok(ConstructorDef {
                name: ctor.name,
                docstring: ctor.docstring,
                fields,
                span: ctor.span,
            })
        })
        .collect::<Result<Vec<_>, CranelispError>>()?;

    Ok((type_params, constructors))
}

fn first_unbound_type_variable<'a>(
    type_expr: &'a TypeExpr,
    bound: &HashSet<Symbol>,
) -> Option<&'a Symbol> {
    match type_expr {
        TypeExpr::TypeVar(variable) if !bound.contains(variable) => Some(variable),
        TypeExpr::TypeVar(_) | TypeExpr::Named(_) | TypeExpr::SelfType | TypeExpr::Bounds(_) => {
            None
        }
        TypeExpr::FnType(params, return_type) => params
            .iter()
            .find_map(|param| first_unbound_type_variable(param, bound))
            .or_else(|| first_unbound_type_variable(return_type, bound)),
        TypeExpr::Applied(_, args) => args
            .iter()
            .find_map(|arg| first_unbound_type_variable(arg, bound)),
        // A field's bound variable is still an occurrence of a type variable
        // (`design/frontend/ast-builder.md` §4.3), and so is a variable in a
        // bound's arguments; typecheck refuses the bound itself in a field.
        TypeExpr::BoundedVar(bounds, variable) => {
            if bound.contains(variable) {
                bounds
                    .iter()
                    .flat_map(|b| &b.args)
                    .find_map(|arg| first_unbound_type_variable(arg, bound))
            } else {
                Some(variable)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// deftrait builder
// ---------------------------------------------------------------------------

pub(crate) fn parse_deftrait(
    children: &[Sexp],
    span: Span,
    visibility: Visibility,
) -> Result<ParsedEntry, CranelispError> {
    // (deftrait Head "doc"? method_sig+)
    // Head = TraitName | (TraitName con_var) | (TraitName [var])
    if children.len() < 3 {
        return Err(parse_err(
            "deftrait requires a trait head and at least one method",
            span,
        ));
    }

    let (trait_name, head) = build_trait_head(&children[1])?;
    let (docstring, next) = extract_optional_docstring(children, 2);

    if next >= children.len() {
        return Err(parse_err(
            "deftrait requires at least one method signature",
            span,
        ));
    }

    let methods = children[next..]
        .iter()
        .map(|s| build_method_sig(s, &head))
        .collect::<Result<Vec<_>, _>>()?;

    Ok(ParsedEntry::TraitDecl {
        decl: TraitDecl {
            name: trait_name,
            docstring,
            head,
            methods,
            visibility,
            span,
        },
    })
}

/// The structural shape of a trait head, as [`parse_trait_head_shape`] reads it.
struct TraitHeadShape<'a> {
    /// The head name, unsplit; each caller applies its own name policy.
    name: &'a str,
    name_span: Span,
    name_scope: &'a ReferenceScope,
    head: TraitHead,
    /// The bracket's span when `head` is `ImplFixed`, where an `impl` refuses it.
    bracket_span: Option<Span>,
}

/// Parse the STRUCTURAL shape of a trait head — the `deftrait` head (spec §7.1)
/// AND the `impl` slot-1 echoed head (spec §7.3). Single-sourced so
/// `build_trait_head` and `parse_impl` cannot drift on what a legal head *looks
/// like* (Principle 7): spec §7.3 states the `impl` slot-1 shape **is** the
/// `deftrait` head shape, so one grammar governs both
/// (`design/frontend/trait-impl-head-parse.md` §3).
///
/// Accepts exactly three shapes:
///   - bare uppercase `Symbol`           → `TraitHead::Plain`
///   - `(UpperSymbol con_var)`           → `TraitHead::Constructor(con_var)`
///   - `(UpperSymbol [var])`             → `TraitHead::ImplFixed(var)`
///
/// Structural ONLY — it enforces the shape, the uppercase-head rule, and the
/// binder rules for the con_var or bracketed variable: a symbol, lowercase,
/// bare, and not `self`. It does NO name-resolution and NO kind classification:
/// it returns the raw head name **unsplit**, and each caller applies its own
/// §8.5 policy (`build_trait_head` keeps the name in its home module;
/// `parse_impl` applies the D-qual splitter and refuses `ImplFixed`).
///
/// Diagnostics say "trait head", so one message reads correctly for both
/// callers. Every rejection is located and names the fix.
fn parse_trait_head_shape(sexp: &Sexp) -> Result<TraitHeadShape<'_>, CranelispError> {
    match sexp {
        Sexp::Symbol(name, span, scope) => {
            if !is_uppercase_start(name) {
                return Err(parse_err("trait name must start with uppercase", *span));
            }
            Ok(TraitHeadShape {
                name: name.as_str(),
                name_span: *span,
                name_scope: scope,
                head: TraitHead::Plain,
                bracket_span: None,
            })
        }
        Sexp::List(children, span) => {
            if children.is_empty() {
                return Err(parse_err(
                    "empty trait head — write the bare trait name, `(Trait con_var)` or \
                     `(Trait [var])`",
                    *span,
                ));
            }
            // The head element must be a bare uppercase symbol — checked BEFORE
            // arity so a non-symbol head (`((Functor f))`) names that fault
            // rather than an arity one (design §4 table).
            let (name, name_span, name_scope) = match &children[0] {
                Sexp::Symbol(n, sp, scope) => (n.as_str(), *sp, scope),
                _ => {
                    return Err(parse_err(
                        "trait name must be a bare symbol",
                        children[0].span(),
                    ));
                }
            };
            if !is_uppercase_start(name) {
                return Err(parse_err("trait name must start with uppercase", name_span));
            }
            let (head, bracket_span) = match children.len() {
                1 => {
                    return Err(parse_err(
                        "trait head is missing its constructor variable or bracketed variable — \
                         write `(Trait con_var)`, e.g. `(Functor f)`, or `(Trait [var])`, e.g. \
                         `(Lookup [a])`",
                        *span,
                    ));
                }
                2 => match &children[1] {
                    Sexp::Bracket(items, bracket_span) => (
                        TraitHead::ImplFixed(impl_fixed_variable(items, *bracket_span)?),
                        Some(*bracket_span),
                    ),
                    other => (TraitHead::Constructor(constructor_variable(other)?), None),
                },
                _ => {
                    return Err(parse_err(
                        "too many elements in trait head — a head is `(Trait con_var)` or \
                         `(Trait [var])`",
                        *span,
                    ));
                }
            };
            Ok(TraitHeadShape {
                name,
                name_span,
                name_scope,
                head,
                bracket_span,
            })
        }
        _ => Err(parse_err(
            "expected trait name, `(Trait con_var)` or `(Trait [var])`",
            sexp.span(),
        )),
    }
}

/// The constructor variable of `(Trait con_var)` (spec §7.1 `con_var =
/// lowercase_symbol`). It is a binder in both `deftrait` and the `impl` echoed
/// head, so its rules live in the shared shape parser.
fn constructor_variable(sexp: &Sexp) -> Result<Symbol, CranelispError> {
    let Sexp::Symbol(var, var_span, _) = sexp else {
        return Err(parse_err(
            "constructor variable must be a symbol — write a name, e.g. `(Functor f)`",
            sexp.span(),
        ));
    };
    if is_uppercase_start(var) {
        return Err(parse_err(
            "constructor variable must start with lowercase — write `(Trait con_var)`, e.g. \
             `(Functor f)`",
            *var_span,
        ));
    }
    // The uppercase gate keys on the after-slash segment, so a slash-bearing
    // con_var (`prim/x`) slips past it — reject it as a qualified binder.
    reject_reserved_binder_name(var, *var_span)?;
    reject_qualified_binder_head(var, *var_span)?;
    reject_self_type_variable(var, *var_span)?;
    Ok(Symbol::from(var.as_str()))
}

/// The one impl-fixed variable of `(Trait [var])` (spec §7.1). The bracket
/// holds exactly one bare lowercase symbol, under the binder rules the
/// constructor variable takes; several binders are not specified.
fn impl_fixed_variable(items: &[Sexp], bracket_span: Span) -> Result<Symbol, CranelispError> {
    let var_sexp = match items {
        [] => {
            return Err(parse_err(
                "empty bracket in trait head — write one variable, e.g. `(Lookup [a])`",
                bracket_span,
            ));
        }
        [only] => only,
        [_, second, ..] => {
            return Err(parse_err(
                "a trait head takes one impl-fixed variable only — write `(Trait [var])`",
                second.span(),
            ));
        }
    };
    let Sexp::Symbol(var, var_span, _) = var_sexp else {
        return Err(parse_err(
            "impl-fixed variable must be a symbol — write a name, e.g. `(Lookup [a])`",
            var_sexp.span(),
        ));
    };
    if is_uppercase_start(var) {
        return Err(parse_err(
            "impl-fixed variable must start with lowercase — write `(Trait [var])`, e.g. \
             `(Lookup [a])`",
            *var_span,
        ));
    }
    reject_reserved_binder_name(var, *var_span)?;
    reject_qualified_binder_head(var, *var_span)?;
    reject_self_type_variable(var, *var_span)?;
    Ok(Symbol::from(var.as_str()))
}

/// Parse a `deftrait` head into its home-module name and its [`TraitHead`].
///
/// Shares the head-shape grammar with `parse_impl` via
/// [`parse_trait_head_shape`] (Principle 7); the deftrait-specific name policy —
/// keep the name in its home module (`TraitName::from`, no §8.5 split) — stays
/// here.
fn build_trait_head(sexp: &Sexp) -> Result<(TraitName, TraitHead), CranelispError> {
    // The definition rule is checked here and not in the shared shape parser,
    // because `impl` slot 1 is a trait REFERENCE, where a qualified spelling is
    // legal (see `parse_impl`). It comes before the parser, whose case rule
    // does not show the name (spec §1.4.9).
    let name = match sexp {
        Sexp::List(children, _) => children.first(),
        bare => Some(bare),
    };
    if let Some(Sexp::Symbol(name, span, _)) = name {
        reject_invalid_definition_name(name, *span)?;
    }
    let shape = parse_trait_head_shape(sexp)?;
    Ok((TraitName::from(shape.name), shape.head))
}

/// Parse a method signature within a deftrait.
///
/// Settled syntax: `(method_name "doc"? [param_name+] tail)`.
///
/// `tail` stays raw here. Typecheck alone decides whether it is a required
/// return type or a default body, so frontend has no parallel classification
/// path to drift from that authoritative judgment.
fn build_method_sig(
    sexp: &Sexp,
    head: &TraitHead,
) -> Result<UnresolvedTraitMethodSig, CranelispError> {
    let (children, span) = expect_list(sexp)?;
    if children.len() < 3 {
        return Err(parse_err(
            "method signature requires name, params, and one trailing form",
            span,
        ));
    }

    let (name, name_span) = expect_symbol(&children[0])?;
    // A deftrait method-signature name introduces a method name into scope
    // (spec §5.3.3; S5) — it is a binder, so a qualified spelling is rejected.
    reject_reserved_binder_name(name, name_span)?;
    reject_invalid_definition_name(name, name_span)?;
    let (docstring, next) = extract_optional_docstring(children, 1);

    expect_bracket(&children[next])?;
    let tail_pos = next + 1;
    if tail_pos >= children.len() {
        return Err(parse_err("method signature missing trailing form", span));
    }
    if tail_pos + 1 != children.len() {
        return Err(parse_err(
            "method signature accepts exactly one trailing type or default body",
            children[tail_pos + 1].span(),
        ));
    }

    // Both required and default methods carry named params per spec §5.3
    // EBNF (`param = ':' type_expr symbol | symbol`). Bare names default
    // to `TypeExpr::SelfType` per spec §5.3.1; annotated names use the
    // annotation.
    let annotated = build_annotated_params(&children[next])?;
    let params: Vec<(Symbol, TypeExpr)> = annotated
        .into_iter()
        .map(|(name, annotation)| (name, annotation.unwrap_or(TypeExpr::SelfType)))
        .collect();

    // The higher-kinded receiver: the parameter whose annotation applies the
    // constructor variable, `:(f a) x` (spec §5.3.2). Only a `Constructor` head
    // has one; under `ImplFixed(a)` an annotation `:(a Int)` is not the
    // receiver, and typecheck judges it.
    let hkt_param_index = match head {
        TraitHead::Constructor(hkt_var) => params.iter().position(|(_, ty)| {
            matches!(ty, TypeExpr::Applied(head, _)
                if head.module.is_none() && head.name.as_ref() == hkt_var.as_ref())
        }),
        TraitHead::Plain | TraitHead::ImplFixed(_) => None,
    };

    Ok(UnresolvedTraitMethodSig {
        name: name.into(),
        docstring,
        params,
        tail: children[tail_pos].clone(),
        span,
        hkt_param_index,
    })
}

// ---------------------------------------------------------------------------
// impl builder
// ---------------------------------------------------------------------------

pub(crate) fn parse_impl(children: &[Sexp], span: Span) -> Result<ParsedEntry, CranelispError> {
    // (impl <head> impl_target impl_method*)
    //   <head>      = TraitName | (TraitName con_var)   -- spec §7.3
    //   impl_target = Type | (Type :Constraint var ...) -- slot 2, unchanged
    //
    // Slot 1 admits the bare head and the higher-kinded echo `(Functor f)`,
    // whose written con_var is recorded verbatim as a shape bit. The parser does
    // NO kind classification and NO echo validation against the trait
    // declaration: typecheck's §7.3.5 seam, the one site holding the
    // declaration, checks both (Principle 24). An impl of an impl-fixed trait
    // names the trait bare (spec §7.3.6), so the bracketed head is refused here
    // by grammar, whatever the named trait declares. Zero methods is legal:
    // every method is then inherited from the trait's defaults, and typecheck
    // refuses a method left without one (spec §7.1.5).
    if children.len() < 3 {
        return Err(parse_err("impl requires trait name and target type", span));
    }

    // Slot 1 is a trait REFERENCE, not a binder: a qualified echoed head
    // (`(fmt/Functor f)`) is legal and the §8.5 D-qual splitter re-homes it, so
    // NO `reject_qualified_binder_head` on the name. The con_var's binder rules
    // inside `parse_trait_head_shape` DO apply.
    let shape = parse_trait_head_shape(&children[1])?;
    let trait_name = trait_ref_from_name(shape.name, shape.name_scope);
    let head_con_var = match shape.head {
        TraitHead::Plain => None,
        TraitHead::Constructor(con_var) => Some(con_var),
        TraitHead::ImplFixed(_) => {
            return Err(parse_err(
                &format!(
                    "an impl names the trait bare — write `(impl {} …)`",
                    shape.name
                ),
                shape.bracket_span.unwrap_or(shape.name_span),
            ));
        }
    };

    let (target, type_constraints) = build_impl_target(&children[2])?;

    let methods = children[3..]
        .iter()
        .map(build_impl_method)
        .collect::<Result<Vec<_>, _>>()?;

    Ok(ParsedEntry::TraitImpl {
        impl_: TraitImpl {
            head_con_var,
            trait_name,
            target,
            type_constraints,
            methods,
            span,
        },
    })
}

/// Parsed impl target: (target type expression, trait constraints).
///
/// Every name position routes through the §8.5 splitters (`type_ref_from_name`
/// / the bound conversion) so a qualified `module/Name` is canonicalised into
/// `Some(module)` rather than left whole with `module: None` (which would
/// re-root it under the current module — the D-qual defect class, S91):
/// - `Type` (or `module/Type`) lowers to `TypeExpr::Named`
/// - `(Type :Constraint var ...)` / `(Type var ...)` lowers to
///   `TypeExpr::Applied(head, args)` where each bare-symbol arg becomes
///   `TypeExpr::TypeVar(name)` (or, if it names a type, `TypeExpr::Named`);
///   each constraint carries on the side as the variable's [`BoundRef`].
type ImplTarget = (TypeExpr, Vec<(Symbol, BoundRef)>);

/// Parse an impl target. Three forms:
///   - `Type` — concrete: bare type name
///   - `(Type :Constraint var ...)` — polymorphic ADT with constraints
///   - `(Type var ...)` — parameterized concrete (e.g., `(Option Int)`)
fn build_impl_target(sexp: &Sexp) -> Result<ImplTarget, CranelispError> {
    match sexp {
        Sexp::Symbol(name, _, scope) if is_uppercase_start(name) => {
            let target = TypeExpr::Named(type_ref_from_name(name, scope));
            Ok((target, vec![]))
        }
        Sexp::List(children, span) => {
            if children.is_empty() {
                return Err(parse_err("empty impl target", *span));
            }
            let (type_name, _, type_scope) = expect_reference_symbol(&children[0])?;
            if !is_uppercase_start(type_name) {
                return Err(parse_err(
                    "impl target type must start with uppercase",
                    children[0].span(),
                ));
            }

            let mut type_args: Vec<TypeExpr> = Vec::new();
            let mut type_constraints: Vec<(Symbol, BoundRef)> = Vec::new();

            for child in &children[1..] {
                match child {
                    Sexp::Annotated {
                        annotation,
                        subject,
                        ..
                    } => {
                        let (var_name, var_span) = expect_symbol(subject)?;
                        // The constrained type variable in `(Type :Constraint var)`
                        // is a type-var BINDER (the constraint binds to it), so a
                        // qualified spelling (`:Eq mod/a`) is rejected exactly as a
                        // slash-bearing con_var is. The constraint pair below must
                        // be keyed on a BARE var name.
                        reject_reserved_binder_name(var_name, var_span)?;
                        reject_qualified_binder_head(var_name, var_span)?;
                        type_args.push(TypeExpr::TypeVar(Symbol::from(var_name)));
                        type_constraints
                            .push((Symbol::from(var_name), bound_from_annotation(annotation)?));
                    }
                    Sexp::Symbol(s, _, scope) => {
                        // A bare type arg: a type name becomes `Named`, a bare
                        // lowercase name a `TypeVar`. A qualified-lowercase arg
                        // (`(Pair mod/x)`) is NOT a bare type var (spec §3.3), so it
                        // routes to `Named` (Principle 18, FIXME 0589).
                        let arg = if names_a_type(s) {
                            TypeExpr::Named(type_ref_from_name(s, scope))
                        } else {
                            TypeExpr::TypeVar(Symbol::from(s.as_str()))
                        };
                        type_args.push(arg);
                    }
                    other => {
                        return Err(parse_err("expected symbol in impl target", other.span()));
                    }
                }
            }

            let target = TypeExpr::Applied(type_ref_from_name(type_name, type_scope), type_args);
            Ok((target, type_constraints))
        }
        _ => Err(parse_err("expected impl target type", sexp.span())),
    }
}

/// Parse a method definition inside an impl block.
/// (defn method_name [params] body)
fn build_impl_method(sexp: &Sexp) -> Result<Defn, CranelispError> {
    let (children, span) = expect_list(sexp)?;
    if children.is_empty() {
        return Err(parse_err("empty method definition", span));
    }
    let (head, _) = expect_symbol(&children[0])?;
    if head != "defn" {
        return Err(parse_err(
            "impl methods must use (defn name [params] body)",
            span,
        ));
    }
    if children.len() < 4 {
        return Err(parse_err(
            "method defn requires name, params, and body",
            span,
        ));
    }
    let name = get_defn_name(&children[1])?;
    let params = build_annotated_params(&children[2])?;
    // The impl-method body is a single-body operand position: `:Type body`
    // ascription valid (spec §2.3.8), a trailing form rejected located (mirrors
    // `parse_defn`, closing the BD-A2 silent-drop). ONE seam.
    let body = build_body_to_end(children, 3, "impl method body")?;

    Ok(Defn {
        name,
        docstring: None,
        variants: vec![DefnVariant { params, body, span }],
        visibility: Visibility::Public,
        span,
    })
}

// ---------------------------------------------------------------------------
// Expression builders
// ---------------------------------------------------------------------------

/// Build an [`Expr`] from a single S-expression.
///
/// Pure structural transform — no symbol-tables lookup, no gap returns.
/// One of the four free-function entries of the frontend boundary (see
/// crate-root preamble). Used by the REPL eval path for bare-expression
/// evals and recursively by the per-shape parsers when lowering bodies.
///
/// # Caller contract
///
/// Callers must expand macros via `expand` before
/// calling `build_expr`. Unexpanded macro calls become silent generic
/// applications and fail later with confusing diagnostics.
///
/// A node nesting past [`crate::COMPILATION_NESTING_LIMIT`] is refused at
/// the innermost written node on its path. Called within another build, the
/// count continues from the caller's level.
///
/// `build_expr` is mode-agnostic. `(trace ...)` works in ALL build modes
/// including `--link` — the trace bodies are ordinary intrinsics resolved
/// in every mode (see `design/arch/tracing.md` §2.5); no frontend pre-pass
/// check is needed.
pub fn build_expr(sexp: &Sexp) -> Result<Expr, CranelispError> {
    let _level = GateLevel::enter(sexp)?;
    match sexp {
        Sexp::Annotated {
            annotation,
            subject,
            span,
        } => Ok(Expr::Annotate {
            annotation: build_type_expr(annotation)?,
            expr: Box::new(build_expr(subject)?),
            span: *span,
            inferred_type: None,
        }),
        Sexp::Int(v, span) => Ok(Expr::IntLit {
            value: *v,
            span: *span,
            inferred_type: None,
        }),
        Sexp::Float(v, span) => Ok(Expr::FloatLit {
            value: *v,
            span: *span,
            inferred_type: None,
        }),
        Sexp::Bool(v, span) => Ok(Expr::BoolLit {
            value: *v,
            span: *span,
            inferred_type: None,
        }),
        Sexp::Str(v, span) => Ok(Expr::StringLit {
            value: v.clone(),
            span: *span,
            inferred_type: None,
        }),
        Sexp::Symbol(name, span, scope) => {
            // Colon annotations cannot reach this arm: the reader represents
            // them structurally as `Sexp::Annotated`.
            reject_non_ring0_symbol(name, *span)?;
            Ok(Expr::Var {
                name: name.as_str().into(),
                span: *span,
                scope: scope.clone(),
                inferred_type: None,
                resolved_call: None,
            })
        }
        Sexp::List(children, span) => build_list_expr(children, *span),
        Sexp::Bracket(children, span) => build_vec_lit(children, *span),
        Sexp::Comment(_, span) => Err(CranelispError::ParseError {
            message: "unexpected comment in expression position".to_string(),
            location: ErrorLocation::from_span(*span),
        }),
    }
}

/// The heads that make a list a function. The quote fold asks the same
/// question, because an `x#` in a function is refused (spec §9.8.1).
pub(crate) fn is_function_head(head: &str) -> bool {
    matches!(head, "fn" | "lambda")
}

fn build_list_expr(children: &[Sexp], span: Span) -> Result<Expr, CranelispError> {
    if children.is_empty() {
        return Err(parse_err("empty application", span));
    }

    // Check if first child is a keyword symbol
    if let Sexp::Symbol(head, head_span, _) = &children[0] {
        match head.as_str() {
            "let" => return build_let(children, span),
            "if" => return build_if(children, span),
            head if is_function_head(head) => return build_fn(children, span),
            "match" => return build_match(children, span),
            // Reader-macro forms — should be handled by the expander before reaching AST builder
            "quote" => {
                return Err(parse_err(
                    "unexpected quote form — should have been expanded",
                    *head_span,
                ));
            }
            "quasiquote" => {
                return Err(parse_err(
                    "unexpected quasiquote form — should have been expanded",
                    *head_span,
                ));
            }
            "unquote" => {
                return Err(parse_err(
                    "unexpected unquote form — should have been expanded",
                    *head_span,
                ));
            }
            "unquote-splicing" => {
                return Err(parse_err(
                    "unexpected unquote-splicing form — should have been expanded",
                    *head_span,
                ));
            }
            "anon-fn" => {
                return Err(parse_err(
                    "anonymous-function shorthand `#(…)` is not yet supported — \
                     write an explicit `(fn [x] …)`",
                    *head_span,
                ));
            }
            // Reader-accepted forms the builder does not yet lower
            "trace" => return build_trace(children, span),
            // `discover-tests` and `run-test` are NOT special forms. Under the
            // settled test-discovery design (design/arch/test-discovery.md
            // §"Frontend — nothing (zero special-casing)"), `discover-tests` is
            // an ordinary `primitives` PrimitiveExtern and `run-test` is retired
            // entirely. Both build as plain `Expr::Apply` here and resolve
            // through the symbol table like any other name.
            // "vec" is handled by the prelude vec macro — no AST intercept needed.
            "par-let" => {
                return Err(parse_err(
                    "`par-let` is not yet supported — use a sequential `let`",
                    *head_span,
                ));
            }
            // If an unexpanded macro call reaches here, it will be treated as a
            // regular function application and fail at typecheck. All callers
            // should expand macros before calling the AST builder.
            _ => {}
        }
    }

    // Generic Apply
    build_apply(children, span)
}

// ---------------------------------------------------------------------------
// trace expression
// ---------------------------------------------------------------------------

fn build_trace(children: &[Sexp], span: Span) -> Result<Expr, CranelispError> {
    // (trace expr)
    //
    // `trace` is a root special form (Principle 10's two-category amendment;
    // design/arch/tracing.md §3.1) — recognised here in head position, always
    // available with no import and no module path. Build is mode-agnostic and
    // `(trace ...)` works in ALL build modes including `--link`: the 12 trace
    // bodies are ordinary intrinsics published through `intrinsics_table()` and
    // resolve everywhere (JIT symbol registration for REPL/`--run`, the
    // `cranelisp-intrinsics` archive for `--link`). See tracing.md §2.5. The
    // earlier `--link` missing-symbol rejection is retracted (D40 trace-half
    // retracted 2026-06-04).
    //
    // The reserved-name enforcement that rejects `trace` in binder/definition
    // positions lives at the binder sites (`reject_reserved_binder_name`), not
    // here — this is the legitimate head/reference position.
    //
    // Quoted occurrences (`'(trace x)`, `` `(trace x) ``) are desugared by the
    // expander into `Sexp` constructor calls before reaching this builder, so
    // they appear as `Expr::Apply` to those constructors (not `Expr::Trace`).
    // The traced operand is a single-body operand position: it may carry a
    // `:Type body` ascription (spec §2.3.8 — `(trace :Int 5)`) and rejects a
    // trailing form. Route through the ONE seam; a missing operand `(trace)`
    // reports "trace: missing body expression", a trailing `(trace x y)`
    // reports "trace: unexpected trailing form after body" (clearer than the
    // former blanket arity error).
    let body = build_body_to_end(children, 1, "trace")?;
    Ok(Expr::Trace {
        body: Box::new(body),
        span,
        inferred_type: None,
    })
}

fn build_apply(children: &[Sexp], span: Span) -> Result<Expr, CranelispError> {
    // A leading `:Type` annotates the callee element only, never the whole list
    // (spec §2.3.8): the reader has already folded it into that one node.
    let callee = build_expr(&children[0])?;
    let args = build_args(&children[1..])?;
    Ok(Expr::Apply {
        callee: Box::new(callee),
        args,
        span,
        resolved_call: None,
        inferred_type: None,
    })
}

// ---------------------------------------------------------------------------
// let expression
// ---------------------------------------------------------------------------

fn build_let(children: &[Sexp], span: Span) -> Result<Expr, CranelispError> {
    // (let [name val name val ...] body)
    if children.len() < 3 {
        return Err(parse_err("let requires bindings and body", span));
    }
    let (bracket_items, _) = expect_bracket(&children[1])?;
    let bindings = build_let_bindings(bracket_items)?;
    // The let BODY is a single-body operand position: it may carry a `:Type body`
    // ascription (spec §2.3.8 — `(let [x 1] :Int x)`) and rejects a trailing form
    // located. ONE seam (`build_body_to_end`) for every single-body position.
    let body = build_body_to_end(children, 2, "let body")?;
    Ok(Expr::Let {
        bindings,
        body: Box::new(body),
        span,
        inferred_type: None,
    })
}

fn build_let_bindings(
    items: &[Sexp],
) -> Result<Vec<(cranelisp_types::Symbol, Expr)>, CranelispError> {
    let mut bindings = Vec::new();
    let mut i = 0;
    while i < items.len() {
        let (name, name_span) = expect_symbol(&items[i])?;
        reject_reserved_binder_name(name, name_span)?;
        // A `let` binding name is a value-level binder (spec §5 binder-positions
        // table) — a qualified spelling `[a/b 5]` is a compile-time error. Sound
        // since 0670 (int's expansion pass skips binder slots), so the reject
        // fires only on the user's WRITTEN qualified spelling, never int's
        // output. Re-landed S114 W-D2 (same helper, Principle 7).
        reject_qualified_binder_head(name, name_span)?;
        i += 1;
        if i >= items.len() {
            return Err(parse_err("let binding missing value", items[i - 1].span()));
        }
        let value = build_expr(&items[i])?;
        i += 1;
        bindings.push((name.into(), value));
    }
    Ok(bindings)
}

// ---------------------------------------------------------------------------
// if expression
// ---------------------------------------------------------------------------

fn build_if(children: &[Sexp], span: Span) -> Result<Expr, CranelispError> {
    // (if cond then else)
    let [_, cond, then_branch, else_branch] = children else {
        return Err(parse_err(
            "if requires condition, then, and else branches",
            span,
        ));
    };
    Ok(Expr::If {
        cond: Box::new(build_expr(cond)?),
        then_branch: Box::new(build_expr(then_branch)?),
        else_branch: Box::new(build_expr(else_branch)?),
        span,
        inferred_type: None,
    })
}

// ---------------------------------------------------------------------------
// fn / lambda expression
// ---------------------------------------------------------------------------

fn build_fn(children: &[Sexp], span: Span) -> Result<Expr, CranelispError> {
    // (fn [params] body) or (lambda [params] body) — single-arity ONLY
    // (spec §4.5). A `[params]` is a `Sexp::Bracket`; when the first operand is
    // instead a `Sexp::List` `([params] body)` the user wrote the parenthesised
    // MULTI-ARITY clause form, which is `defn`-only. Name the real constraint
    // (0575) rather than the misleading "requires param list and body" (which
    // reads as if `fn` got no params).
    if children.len() >= 2 && matches!(&children[1], Sexp::List(..)) {
        return Err(parse_err(
            "fn is single-arity: it takes one [params] bracket and a body. The \
             parenthesised multi-arity clause form `(fn ([p] …) ([p q] …))` is \
             defn-only — use defn for multiple arities (spec §4.5)",
            span,
        ));
    }
    if children.len() < 3 {
        return Err(parse_err(
            "fn is single-arity: it takes one [params] bracket and a body \
             (use defn for multiple arities, spec §4.5)",
            span,
        ));
    }
    if children.len() != 3 {
        return Err(parse_err(
            "fn is single-arity: it takes one [params] bracket and a body \
             (use defn for multiple arities, spec §4.5)",
            span,
        ));
    }
    let params = build_annotated_params(&children[1])?;
    let body = build_expr(&children[2])?;
    Ok(Expr::Lambda {
        params,
        body: Box::new(body),
        span,
        inferred_type: None,
    })
}

// ---------------------------------------------------------------------------
// match expression
// ---------------------------------------------------------------------------

fn build_match(children: &[Sexp], span: Span) -> Result<Expr, CranelispError> {
    // (match scrutinee [pattern body pattern body ...])
    let [_, scrutinee, arms] = children else {
        return Err(parse_err("match requires scrutinee and arms", span));
    };
    let scrutinee = build_expr(scrutinee)?;
    let (bracket_items, _bracket_span) = expect_bracket(arms)?;
    let arms = build_match_arms(bracket_items)?;
    Ok(Expr::Match {
        scrutinee: Box::new(scrutinee),
        arms,
        span,
        compiler_generated: false,
        inferred_type: None,
    })
}

fn build_match_arms(items: &[Sexp]) -> Result<Vec<MatchArm>, CranelispError> {
    let mut arms = Vec::new();
    let mut i = 0;
    while i < items.len() {
        let pat_span = items[i].span();
        let pattern = build_pattern(&items[i])?;
        i += 1;
        if i >= items.len() {
            return Err(parse_err("match arm missing body", pat_span));
        }
        let body = build_expr(&items[i])?;
        let arm_span = Span::new(pat_span.start, items[i].span().end);
        i += 1;
        arms.push(MatchArm {
            pattern,
            body,
            span: arm_span,
        });
    }
    Ok(arms)
}

fn build_pattern(sexp: &Sexp) -> Result<Pattern, CranelispError> {
    let _level = GateLevel::enter(sexp)?;
    match sexp {
        Sexp::Symbol(name, span, scope) => {
            if name == "_" {
                Ok(Pattern::Wildcard { span: *span })
            } else if is_uppercase_start(name) {
                // Nullary constructor
                Ok(Pattern::Constructor {
                    name: SymbolRef::new(None, Symbol::from(name.as_str()), scope.clone()),
                    bindings: vec![],
                    span: *span,
                })
            } else {
                // A bare lowercase pattern symbol is a variable binder (spec
                // §6.2.4) — a qualified spelling `a/b` is a compile-time error.
                // Sound since 0670 (int's expansion pass skips binder slots), so
                // the reject fires only on the user's WRITTEN qualified spelling,
                // never int's output. Re-landed S114 W-D2.
                reject_reserved_binder_name(name, *span)?;
                reject_qualified_binder_head(name, *span)?;
                Ok(Pattern::Var {
                    name: name.as_str().into(),
                    span: *span,
                })
            }
        }
        Sexp::List(children, span) => {
            // (Constructor var1 var2 ...)
            if children.is_empty() {
                return Err(parse_err("empty pattern", *span));
            }
            if children.len() == 1 {
                return Err(parse_err(
                    "parenthesized constructor pattern requires at least one subpattern; write a \
                     nullary constructor pattern as a bare name",
                    *span,
                ));
            }
            let (name, _, scope) = expect_reference_symbol(&children[0])?;
            // children[0] is the constructor name (a REFERENCE, not a binder —
            // qualifier permitted, spec §6.2.1). The remaining symbols are variable
            // binders (spec §6.2.4): a qualified spelling `a/b` is a compile-time
            // error (re-landed S114 W-D2; sound since 0670 skips binder slots in
            // int's expansion pass — fires only on the written qualified spelling).
            let bindings = children[1..]
                .iter()
                .map(|s| {
                    let (n, n_span) = expect_symbol(s)?;
                    reject_reserved_binder_name(n, n_span)?;
                    reject_qualified_binder_head(n, n_span)?;
                    Ok(n.into())
                })
                .collect::<Result<Vec<_>, CranelispError>>()?;
            Ok(Pattern::Constructor {
                name: SymbolRef::new(None, Symbol::from(name), scope.clone()),
                bindings,
                span: *span,
            })
        }
        _ => Err(parse_err("invalid pattern", sexp.span())),
    }
}

// ---------------------------------------------------------------------------
// Vec literal
// ---------------------------------------------------------------------------

fn build_vec_lit(children: &[Sexp], span: Span) -> Result<Expr, CranelispError> {
    let elements = build_args(children)?;
    Ok(Expr::VecLit {
        elements,
        span,
        inferred_type: None,
    })
}

// ---------------------------------------------------------------------------
// Trace
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Annotation-aware expression building
// ---------------------------------------------------------------------------

/// Split an as-written type name `module/Name` into its `(module, name)`
/// parts for a `TypeRef`, mirroring [`trait_ref_from_name`] and
/// `split_qualified` in `cranelisp_types::resolve`. The reference carries
/// `scope`, the scope of the symbol it is built from.
///
/// A qualified name (`t/Box`, `a.b/Box`) splits at the LAST `/` — module is
/// everything before, name is everything after — only when BOTH halves are
/// non-empty. A bare `Name` (no `/`), or any name that fails the non-empty
/// guard, stays `module: None`. This is the frontend half of FIXME 0362: a
/// self-qualified type reference `:t/Box` written inside module `t` must
/// arrive at typecheck as `TypeRef { module: Some("t"), name: "Box" }`, not
/// as the un-split `TypeRef { module: None, name: "t/Box" }`.
fn type_ref_from_name(name: &str, scope: &ReferenceScope) -> TypeRef {
    match split_qualified_name(name) {
        Some((m, n)) => TypeRef::new(
            Some(ModuleFullPath::from(m)),
            TypeName::from(n),
            scope.clone(),
        ),
        None => TypeRef::new(None, TypeName::from(name), scope.clone()),
    }
}

/// Split an as-written trait name `module/Trait` into its `(module, name)` parts
/// for a `TraitRef`, mirroring [`type_ref_from_name`]. This is the §8.5
/// canonicalisation rule applied at the **trait-name** position of an `impl`:
/// a qualified trait (`(impl primitives/Num Int …)`) must arrive at typecheck as
/// `TraitRef { module: Some("primitives"), name: "Num" }`, not as the un-split
/// `TraitRef { module: None, name: "primitives/Num" }` (which would re-root the
/// trait under the current module the same way the impl-target defect did).
fn trait_ref_from_name(name: &str, scope: &ReferenceScope) -> TraitRef {
    match split_qualified_name(name) {
        Some((m, n)) => TraitRef::new(
            Some(ModuleFullPath::from(m)),
            TraitName::from(n),
            scope.clone(),
        ),
        None => TraitRef::new(None, TraitName::from(name), scope.clone()),
    }
}

/// Build the body at `children[pos]` and require it to be the last child, so
/// `(form … body junk)` is an error located at `junk` rather than a silent drop.
///
/// The one seam for every single-body operand position — let body, impl-method
/// body, `trace` operand (`design/frontend/enforcement-matrices.md` §1).
fn build_body_to_end(children: &[Sexp], pos: usize, ctx: &str) -> Result<Expr, CranelispError> {
    let Some(body) = children.get(pos) else {
        return Err(parse_err(
            &format!("{ctx}: missing body expression"),
            children.last().map(Sexp::span).unwrap_or(Span::SYNTHETIC),
        ));
    };
    if let Some(extra) = children.get(pos + 1) {
        return Err(parse_err(
            &format!("{ctx}: unexpected trailing form after body"),
            extra.span(),
        ));
    }
    build_expr(body)
}

/// Build every item as one expression; an annotated operand is one node.
fn build_args(items: &[Sexp]) -> Result<Vec<Expr>, CranelispError> {
    items.iter().map(build_expr).collect()
}

// ---------------------------------------------------------------------------
// Parameter list builders
// ---------------------------------------------------------------------------

/// Build annotated parameter list from a Bracket sexp.
///
/// Returns the fused `Vec<(Symbol, Option<TypeExpr>)>` shape per S69
/// Submission 23 / 24 (Principle 18 — enforce invariants structurally;
/// the prior parallel-vec `(Vec<Symbol>, Vec<Option<TypeExpr>>)` shape
/// carried an unenforced `len()` lockstep invariant).
fn build_annotated_params(sexp: &Sexp) -> Result<Vec<(Symbol, Option<TypeExpr>)>, CranelispError> {
    let (items, _) = expect_bracket(sexp)?;
    let mut params: Vec<(Symbol, Option<TypeExpr>)> = Vec::new();
    for item in items {
        if matches!(item, Sexp::Annotated { .. }) {
            // Accumulate the RUN of consecutive annotations preceding the binder
            // name. A `:Type`/`:Trait` annotation is reader-macro-like — it binds
            // the immediately-following form (FIXME 0341,
            // `memory/annotation-reader-macro-binds-following-form.md`), so a run
            // of stacked annotations all attach to the one binder that terminates
            // the run. The single-annotation case is the run-of-length-1.
            let (run, subject) = peel_annotation_run(item);
            let (name, name_span) = expect_symbol(subject)?;
            reject_reserved_binder_name(name, name_span)?;
            // A `defn`/`fn`/`defmacro` param is a value-level binder (spec §5
            // binder-positions table) — a qualified spelling `[a/b]` is a
            // compile-time error, same seam/helper as the §5 native heads. Sound
            // to enforce here since 0670 (int's expansion pass now SKIPS binder
            // slots, so int never mangles a colliding binder into a qualified
            // name — a bare `name` reaches here unmangled; the reject fires only
            // on the user's WRITTEN qualified spelling). Re-landed S114 W-D2.
            reject_qualified_binder_head(name, name_span)?;
            params.push((name.into(), Some(annotation_run_carrier(&run)?)));
        } else {
            let (name, name_span) = expect_symbol(item)?;
            reject_reserved_binder_name(name, name_span)?;
            reject_qualified_binder_head(name, name_span)?;
            params.push((name.into(), None));
        }
    }

    // Check for duplicate parameter names (spec §5.1.1 — defn params must be distinct,
    // except `_` which is a discard parameter exempt from the uniqueness check)
    let mut seen = HashSet::new();
    for (name, _) in &params {
        if name == "_" {
            continue;
        }
        if !seen.insert(name.as_ref()) {
            return Err(parse_err(
                &format!("duplicate parameter name '{}'", name),
                sexp.span(),
            ));
        }
    }

    Ok(params)
}

/// Peel a run of stacked annotations, `:Eq :Show a`, into its annotations in
/// written order and the innermost subject. `:` binds the following form, so
/// the whole run belongs to that one subject.
fn peel_annotation_run(mut sexp: &Sexp) -> (Vec<&Sexp>, &Sexp) {
    let mut run = Vec::new();
    while let Sexp::Annotated {
        annotation,
        subject,
        ..
    } = sexp
    {
        run.push(annotation.as_ref());
        sexp = subject;
    }
    (run, sexp)
}

/// Choose the carrier `TypeExpr` for a parameter's run of annotations
/// (`design/frontend/ast-builder.md` §4.2).
///
/// A run of one is either a concrete-type annotation (`:Int x`) or a single
/// trait bound (`:Eq a`), so it stays the type expression it builds to and
/// typecheck tries the type reading first (spec §3.9.3). A run of two or more
/// can only be bounds and is carried as `TypeExpr::Bounds`.
fn annotation_run_carrier(run: &[&Sexp]) -> Result<TypeExpr, CranelispError> {
    match run {
        [only] => build_type_expr(only),
        _ => Ok(TypeExpr::Bounds(
            run.iter()
                .map(|annotation| bound_from_annotation(annotation))
                .collect::<Result<_, _>>()?,
        )),
    }
}

/// The one conversion from an annotation in a bound's place to a [`BoundRef`]
/// (`design/frontend/ast-builder.md` §4.1): each element of a parameter's
/// stacked run, of a bound type variable's run, and an impl target's
/// constraint.
///
/// A name gives a bound with no arguments; an application keeps its arguments
/// as written, for typecheck to judge. A shape that cannot name a trait —
/// `self`, an `Fn` type, a vector, a list with a non-symbol head, a literal —
/// is refused at the annotation. A lowercase name is kept: a renamed import
/// may bind a trait to any bare name, and only resolution can tell.
fn bound_from_annotation(annotation: &Sexp) -> Result<BoundRef, CranelispError> {
    let not_a_trait = || {
        parse_err(
            &format!(
                "`{}` cannot be a trait bound — a bound names a trait, `:Trait` or `:(Trait arg)`",
                annotation.format_flat()
            ),
            annotation.span(),
        )
    };
    match annotation {
        Sexp::Symbol(name, _, scope) if name != "self" => Ok(BoundRef {
            trait_ref: trait_ref_from_name(name, scope),
            args: Vec::new(),
        }),
        Sexp::List(children, _) => match children.split_first() {
            Some((Sexp::Symbol(head, _, scope), args)) if head != "Fn" => Ok(BoundRef {
                trait_ref: trait_ref_from_name(head, scope),
                args: args.iter().map(build_type_expr).collect::<Result<_, _>>()?,
            }),
            _ => Err(not_a_trait()),
        },
        _ => Err(not_a_trait()),
    }
}

// ---------------------------------------------------------------------------
// Type expression builders
// ---------------------------------------------------------------------------

/// True when a symbol in a type position names a type rather than a type
/// variable: uppercase, or qualified (spec §3.3 — a type variable is a bare
/// lowercase name, so `mod/x` is not one). `self` is neither.
fn names_a_type(name: &str) -> bool {
    is_uppercase_start(name) || name.contains('/')
}

/// Build one raw type-expression form: an annotation, an `Fn` parameter or
/// result, an applied type's argument, a field type, and `parse_type_expr`'s
/// one form (`design/frontend/ast-builder.md` §4).
fn build_type_expr(sexp: &Sexp) -> Result<TypeExpr, CranelispError> {
    let _level = GateLevel::enter(sexp)?;
    match sexp {
        Sexp::Symbol(name, _, scope) => {
            if name == "self" {
                Ok(TypeExpr::SelfType)
            } else if names_a_type(name) {
                // The type-var decision point (FIXME 0589): a qualified-lowercase
                // name routes through the §8.5 splitter to `Named`, so a
                // `TypeVar` never carries a `/` (Principle 18).
                Ok(TypeExpr::Named(type_ref_from_name(name, scope)))
            } else {
                Ok(TypeExpr::TypeVar(name.as_str().into()))
            }
        }
        Sexp::List(children, span) => build_type_expr_from_list(children, *span),
        Sexp::Annotated { .. } => build_bounded_var(sexp),
        _ => Err(parse_err("invalid type expression", sexp.span())),
    }
}

/// A bound type variable in a type position, `:(Lookup a) b` or `:Eq :Show a`
/// (`design/frontend/ast-builder.md` §4.3). An annotated form has no type
/// reading here, so a run of one is a bound too. The subject goes through the
/// type-variable decision of [`build_type_expr`] and must come back a
/// variable. Which positions admit the form is typecheck's.
fn build_bounded_var(sexp: &Sexp) -> Result<TypeExpr, CranelispError> {
    let (run, subject) = peel_annotation_run(sexp);
    let bounds = run
        .iter()
        .map(|annotation| bound_from_annotation(annotation))
        .collect::<Result<Vec<_>, _>>()?;
    match build_type_expr(subject)? {
        TypeExpr::TypeVar(variable) => Ok(TypeExpr::BoundedVar(bounds, variable)),
        _ => Err(parse_err(
            &format!(
                "a bound in a type applies to a type variable, but `{}` is not one — write a \
                 bare lowercase name, such as `:Eq a`",
                subject.format_flat()
            ),
            subject.span(),
        )),
    }
}

fn build_type_expr_from_list(children: &[Sexp], span: Span) -> Result<TypeExpr, CranelispError> {
    if children.is_empty() {
        return Err(parse_err("empty type expression", span));
    }
    if let Sexp::Symbol(head, _, scope) = &children[0] {
        if head == "Fn" {
            // (Fn [param_types] ret_type)
            if children.len() != 3 {
                return Err(parse_err("Fn requires param types and return type", span));
            }
            let (param_items, _) = expect_bracket(&children[1])?;
            let params = param_items
                .iter()
                .map(build_type_expr)
                .collect::<Result<Vec<_>, _>>()?;
            let ret = build_type_expr(&children[2])?;
            return Ok(TypeExpr::FnType(params, Box::new(ret)));
        }
        // (Name arg1 arg2 ...) -> Applied. A head that is a type variable by
        // spelling, the `f` of `(f a)`, is read in its enclosing scope: read at
        // a module's top level it would miss its own signature's binding
        // (`design/frontend/reference-scope.md` §3.1).
        let head_scope = if names_a_type(head) {
            scope.clone()
        } else {
            ReferenceScope::Enclosing
        };
        let args = children[1..]
            .iter()
            .map(build_type_expr)
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(TypeExpr::Applied(
            type_ref_from_name(head, &head_scope),
            args,
        ));
    }
    Err(parse_err("invalid type expression", span))
}

/// Parse a single type-expression S-expression into the canonical
/// `TypeExpr` AST shape.
///
/// Bounded: **string in, one `TypeExpr` out**. The source must be a single
/// type-expression form (a bare type name, a `(Fn [..] R)`, an applied
/// `(Name arg..)`, or a bound type variable `:Trait a`) — NOT a program form,
/// NOT a sequence. More than one form, or zero forms, is a `CranelispError`.
/// A bound type variable builds `TypeExpr::BoundedVar`; typecheck's
/// `check_type_expr` refuses it, because a resolved `Type` holds no bound.
///
/// Returns `TypeExpr` (syntactic), NOT `Type` (resolution is typecheck's
/// `check_type_expr`). Reuses the existing `parse` reader + the
/// type-expression production already in this module (`build_type_expr`).
/// No new grammar.
pub fn parse_type_expr(source: &str) -> Result<TypeExpr, CranelispError> {
    let sexps = crate::reader::parse(source)?;
    match sexps.as_slice() {
        [sexp] => build_type_expr(sexp),
        other => Err(parse_err(
            &format!(
                "type expression must be a single form, found {}",
                other.len()
            ),
            other.first().map(Sexp::span).unwrap_or(Span::SYNTHETIC),
        )),
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests;

#[cfg(test)]
mod definition_name_tests;

#[cfg(test)]
mod nesting_tests;

#[cfg(test)]
mod scope_tests;
