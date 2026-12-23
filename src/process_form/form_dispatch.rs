//! Form classification + source-presentation recording (S87 §1.1 extraction from
//! `process_form.rs`).
//!
//! The pre-typecheck shaping of a cluster's forms: classify raw sexps into
//! `FormKind`, write the structural-decl Vecs onto the table
//! (`record_*_on_symbol_table`), record already-published macro introspection,
//! and wrap bare exprs as synthetic defns. One concern: turning raw sexps into
//! the shapes the source walk and
//! `check_forms` consume.

use cranelisp_types::{
    CranelispError, Defn, ErrorLocation, ExportSpec, FQSymbol, ImportSpec, ModuleFullPath,
    PlatformSpec, Sexp, Span, Symbol, TopLevel,
};

use crate::session_v4::{AuthoredPosition, DefinitionOrigin, EntryKey};
use crate::worker::ModuleCompiler;

// ---------------------------------------------------------------------------
// FormKind — per-sexp form classification for Pass 2
// ---------------------------------------------------------------------------

/// Classification of a top-level sexp for Pass 2 dispatch.
pub(crate) enum FormKind {
    Import(Vec<ImportSpec>),
    Export(Vec<ExportSpec>),
    Mod(cranelisp_types::ModDecl),
    Platform(PlatformSpec),
    Defmacro,
    Regular,
}

// ---------------------------------------------------------------------------
// Structural-decl writers (Sprint 58 Step 5a / Decision 33)
// ---------------------------------------------------------------------------
//
// Append the user-authored `(import …)` / `(export …)` / `(platform …)` /
// `(mod …)` declarations onto the module's `SymbolTable.{imports,exports,
// platforms,submodules}` Vec in source order.
//
// Implicit-prelude disposition (CP3 / `design/int/int.md` §6.5
// open-question resolution): chose **option (b)** — `imports` records only
// user-authored `(import …)` forms. The implicit prelude `ImportSpec`
// constructed at `inject_prelude_if_needed` is NOT recorded here. Rationale:
// `imports` is the source-of-truth for `.cl` regeneration (`src/save.rs`)
// and the regenerator does not emit the implicit prelude form (`save.rs:142`
// already filters it). Keeping `imports` user-authored matches what the
// regenerator emits and what the user reads in their `.cl` file. The
// per-symbol `ModuleEntry::Import` entries on the symbol table still record
// the resolved effects of the implicit prelude.

pub(crate) fn record_imports_on_symbol_table(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    specs: &[ImportSpec],
) {
    if specs.is_empty() {
        return;
    }
    if let Some(mut st) = ctx.symbol_tables.get_mut(module) {
        st.imports.extend(specs.iter().cloned());
    }
}

pub(super) fn record_exports_on_symbol_table(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    specs: &[ExportSpec],
) {
    if specs.is_empty() {
        return;
    }
    if let Some(mut st) = ctx.symbol_tables.get_mut(module) {
        st.exports.extend(specs.iter().cloned());
    }
}

pub(super) fn record_platform_on_symbol_table(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    spec: &PlatformSpec,
) {
    if let Some(mut st) = ctx.symbol_tables.get_mut(module) {
        st.platforms.push(spec.clone());
    }
}

/// Record a `mod` form Pass 0 handled. A module's table already holds every
/// declaration of the source it was loaded from (row SM-1 item 1), so this
/// adds only a declaration the table lacks: a REPL turn's own.
pub(crate) fn record_submodule_on_symbol_table(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    decl: &cranelisp_types::ModDecl,
) {
    if let Some(mut st) = ctx.symbol_tables.get_mut(module)
        && !st.submodules.iter().any(|held| held.name == decl.name)
    {
        st.submodules.push(decl.clone());
    }
}

/// Leave no trace of `refused`, the children a refused unit's `mod` forms
/// declared in `module` and did not complete (`design/int/s130-src-defects.md`
/// §33): each name has the declaration it had before the unit, in its place, or
/// none. A file the turn wrote for a child stays (Q-0087, rule 2 as ruled).
pub(crate) fn withdraw_refused_children(
    tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    refused: Vec<crate::session_v4::DeclaredChild>,
) {
    for child in refused {
        if let Some(mut table) = tables.get_mut(module)
            && let Some(at) = table
                .submodules
                .iter()
                .position(|held| held.name == child.decl.name)
        {
            match child.before {
                Some(before) => table.submodules[at] = before,
                None => drop(table.submodules.remove(at)),
            }
        }
    }
}

/// The head of a module-phase declaration (language §2.1, §8.12.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ModulePhaseHead {
    Import,
    Export,
    Mod,
    Platform,
}

/// The module-phase declaration `form`'s head spells, if any. Only the
/// spelling is read: the head's scope is ignored, and a malformed
/// declaration still answers.
pub(crate) fn module_phase_head(form: &Sexp) -> Option<ModulePhaseHead> {
    let Sexp::List(items, _) = form else {
        return None;
    };
    let Some(Sexp::Symbol(head, _, _)) = items.first() else {
        return None;
    };
    match head.as_str() {
        "import" => Some(ModulePhaseHead::Import),
        "export" => Some(ModulePhaseHead::Export),
        "mod" | "mod-" => Some(ModulePhaseHead::Mod),
        "platform" => Some(ModulePhaseHead::Platform),
        _ => None,
    }
}

/// Classify a top-level sexp for Pass 2 dispatch.
///
/// Recognizes import/export/mod/platform/defmacro forms. Everything else
/// is Regular (defn, deftype, deftrait, impl, expr).
///
/// `containing_module` is the module path whose source contains this form;
/// the frontend needs it to rewrite `super` imports per spec §8.3.7.
pub(crate) fn classify_form(
    sexp: &Sexp,
    containing_module: &ModuleFullPath,
) -> Result<FormKind, CranelispError> {
    let Some(head) = module_phase_head(sexp) else {
        let defmacro = matches!(
            sexp,
            Sexp::List(items, _) if matches!(items.first(), Some(Sexp::Symbol(name, _, _)) if name == "defmacro")
        );
        return Ok(if defmacro {
            FormKind::Defmacro
        } else {
            FormKind::Regular
        });
    };
    // `extract_module_declarations` peels one form's declaration into the
    // typed shape the worker needs (Decision 44, FIXME 0156).
    let (decls, _remaining) = cranelisp_frontend::extract_module_declarations(
        containing_module,
        std::slice::from_ref(sexp),
    )?;
    let absent = |what: &str| CranelispError::ParseError {
        message: format!("classify_form: no {what} produced"),
        location: ErrorLocation::from_span(sexp.span()),
    };
    Ok(match head {
        ModulePhaseHead::Import => FormKind::Import(decls.import_specs),
        ModulePhaseHead::Export => FormKind::Export(decls.export_specs),
        ModulePhaseHead::Mod => FormKind::Mod(
            decls
                .mod_decls
                .into_iter()
                .next()
                .ok_or_else(|| absent("mod decl"))?,
        ),
        ModulePhaseHead::Platform => FormKind::Platform(
            decls
                .platform_specs
                .into_iter()
                .next()
                .ok_or_else(|| absent("platform spec"))?,
        ),
    })
}

/// Record presentation for a macro whose complete checkpoint is already live.
///
/// `authored` is the turn's ORIGINAL authored form — the regeneration
/// authority (S102 CS-D1, `design/int/s102-defect-wave.md` §4.2 rule 1:
/// origin-uniform recording). For a direct top-level `(defmacro …)` it is the
/// defmacro form itself (same as `sexp`); for a macro-expansion-produced
/// defmacro (a macro-defining macro like stdlib `def`) it is the outer call
/// form (e.g. `(mdef x 1)`), so ALL introspection records created by one turn
/// carry the SAME authored sexp and `save::generate_definitions` can dedup
/// to a single emission. The expanded `(defmacro …)` artifact stays on
/// `.expanded` (introspection) and on the entry's `macro_sexp` (the
/// clause-recompile authority — that role is unchanged); persisting it as
/// regen source alongside the original was the D1 directory poison (the two
/// forms do not co-load).
///
/// Every caller runs after the checkpoint published this generation, so the
/// record's form, expansion and text are REPLACED: a replacement is what
/// regeneration persists (`repl/spec/18-redefinition.md` §18.8), and an
/// expansion the new generation lacks is cleared
/// (`design/int/session-persistence.md` §2.4.1). A REPL turn's verbatim text
/// still overrides `source` afterwards (`eval::record_defining_turn_source`).
pub(crate) fn record_macro_introspection(
    introspection: Option<&dashmap::DashMap<FQSymbol, crate::session_v4::Introspection>>,
    module: &ModuleFullPath,
    name: &Symbol,
    sexp: &Sexp,
    authored: &Sexp,
    authored_source: Option<String>,
    facts: AuthoredFacts,
) {
    // `introspection` is `Some` only in REPL mode. The expansion is kept when
    // the expander recognised the authored form as a macro call: the origin
    // records that fact (`design/int/s125-binary-clean.md` §4.4).
    if let Some(intr_map) = introspection {
        let fq = FQSymbol {
            module: module.clone(),
            symbol: name.clone(),
        };
        let generated = matches!(facts.origin, DefinitionOrigin::Generated(_));
        let staged = crate::session_v4::Introspection {
            sexp: Some(authored.clone()),
            expanded: generated.then(|| sexp.clone()),
            source: Some(
                authored_source.unwrap_or_else(|| crate::pretty::pretty_print_plain(authored)),
            ),
            position: Some(facts.position),
            origin: facts.origin,
            entry_keys: facts.entry_keys,
            ..Default::default()
        };
        let mut entry = intr_map.entry(fq).or_default();
        let ast = entry.ast.take();
        entry.install_authored(staged, None);
        entry.ast = ast;
    }
}

/// What the expander and the turn know about one authored form when its
/// record is written: where it stands, whether a macro call produced it, and
/// for a call, every key its expansion defines.
pub(crate) struct AuthoredFacts {
    pub(crate) position: AuthoredPosition,
    pub(crate) origin: DefinitionOrigin,
    pub(crate) entry_keys: Vec<EntryKey>,
}

impl AuthoredFacts {
    /// The facts of a written form at `position`.
    pub(crate) fn written(position: AuthoredPosition) -> Self {
        AuthoredFacts {
            position,
            origin: DefinitionOrigin::Written,
            entry_keys: Vec::new(),
        }
    }
}

/// Wrap `Expr` variants as synthetic zero-arg `Defn` named `(expression)`.
/// Mirrors `TypeChecker::wrap_exprs_as_defns`.
pub(crate) fn wrap_exprs_as_defns(program: &[TopLevel]) -> Vec<TopLevel> {
    use cranelisp_types::{DefnVariant, Visibility};

    let mut working = Vec::with_capacity(program.len());
    for top in program {
        match top {
            TopLevel::Expr(expr) => {
                let span = expr.span();
                let wrapper_span =
                    Span::new(span.start.saturating_sub(1), span.end.saturating_add(1));
                let synthetic_defn = Defn {
                    name: Symbol::from(cranelisp_types::EXPRESSION_WRAPPER),
                    docstring: None,
                    variants: vec![DefnVariant {
                        params: vec![],
                        body: expr.clone(),
                        span,
                    }],
                    // No other module may import it.
                    visibility: Visibility::Private,
                    span: wrapper_span,
                };
                working.push(TopLevel::Defn(synthetic_defn));
            }
            other => working.push(other.clone()),
        }
    }
    working
}
