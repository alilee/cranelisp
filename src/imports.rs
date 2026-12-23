//! Int-side import/export installer (int plan §1.4; FIXME 0242 §S76-addendum
//! (2); BC §2 invariants 2 + 8).
//!
//! Import/export registration is an int-side alias-installer concern, NOT
//! typecheck's: typecheck's `register_imports` / `register_exports` were
//! struck from its public surface (BC §2). This module reconstructs the
//! per-symbol binding installation directly against the session symbol
//! tables:
//!
//! - resolved per-entry exposures → terminal `NameCandidate` references in the
//!   current module's symbol table (`Private` for imports, `Public` for exports),
//!   each bound under the entry's `local` name;
//! - module-path routes → `ModuleAliases` keyed by `<owner>.<alias>`: import
//!   aliases (`(import [(target alias) …])`, `Private`) and export mounts
//!   (`(export [(target alias) …])`, `Public`), both written through
//!   [`ModuleRoutes`] (`design/int/int.md` §6.13).
//!
//! typecheck reads `module_aliases` read-only and surfaces unresolved
//! dependencies as `CheckError::Gap`; the installer is the *producer*.
//!
//! The resolution semantics (glob, per-entry names and member globs; visibility
//! checks) operate directly on `SessionSymbolTable` values.

use std::collections::HashSet;

use cranelisp_typecheck::PreludeFallback;
use cranelisp_types::{
    CranelispError, ErrorLocation, ExportSpec, FQSymbol, ImportEntry, ImportNames, ImportSpec,
    ModDecl, ModuleAliasEntry, ModuleAliases, ModuleFullPath, ModuleName, ModuleReference,
    ResolveError, Span, Symbol, Visibility,
};

/// The session-side declared-export closure map (FIXME 0604 §2.2): `M → D(M)`,
/// where `D(M)` is the union of the names `M`'s own `(export …)` specs bring in.
/// A **separate** `DashMap` from `symbol_tables` (so a read never re-enters a
/// `get_mut` shard the caller holds — the deadlock hazard) and **unserialized**,
/// recomputed per session (modelled on `prelude_fallback`). Candidate exposure
/// checks key on `D(M)`, not on the source-provider heuristic the S114 predicate used.
pub(crate) type DeclaredExports = dashmap::DashMap<ModuleFullPath, HashSet<Symbol>>;

use crate::code::SessionSymbolTable;

type SessionTables = dashmap::DashMap<ModuleFullPath, SessionSymbolTable>;

#[derive(Debug, Clone)]
struct CandidateExposure {
    local_name: Symbol,
    source: FQSymbol,
    visibility: Visibility,
}

/// The resolver of one module's `import` and `export` specs (spec §8.11.2.1;
/// `design/int/int.md` §6.9, §6.9.7). A written path starts at the top level:
/// a `mod` declaration installs no short name. A `Path` whose leading segment
/// is one of the module's own routes — an import alias or a mount it declares —
/// has that segment substituted once with the route's target, the reading the
/// alias walk gives a qualified reference of the same path
/// ([Principle 24](../design/arch/principles/24-resolve-once.md)). `super` is
/// the parent and reads through no route.
///
/// The declared children's names are kept for one reader, the mount refusal
/// of [`ModuleRoutes`]: a mount named like a declared child would put two
/// modules at `<parent>.<name>`.
#[derive(Debug, Clone)]
pub(crate) struct SpecResolver {
    names: HashSet<ModuleName>,
    /// In declaration order: the imports' aliases, then the exports' mounts.
    routes: Vec<ResolvedRoute>,
}

/// One route of the module, with its target resolved through the routes
/// declared before it.
#[derive(Debug, Clone)]
struct ResolvedRoute {
    alias: ModuleName,
    written: ModuleReference,
    span: Span,
    target: ModuleFullPath,
}

/// An `import` or `export` spec paired with the module it names. Only
/// [`SpecResolver`] constructs one, so an installer receives the resolved
/// module and cannot re-resolve the spelling.
#[derive(Debug)]
pub(crate) struct ResolvedSpec<'s, S> {
    spec: &'s S,
    /// The module the spec names, which a mount targets.
    named: ModuleFullPath,
    /// The module the names install from.
    module: ModuleFullPath,
}

impl<'s, S> ResolvedSpec<'s, S> {
    fn naming(spec: &'s S, module: ModuleFullPath) -> Self {
        ResolvedSpec {
            spec,
            named: module.clone(),
            module,
        }
    }

    pub(crate) fn module(&self) -> &ModuleFullPath {
        &self.module
    }

    /// The same spec, answered by `module`: the target the load drive reached
    /// a path through an export mount as (spec §8.4.4), else the module the
    /// spec names.
    pub(crate) fn reached_as<'r>(&self, module: ModuleFullPath) -> ResolvedSpec<'r, S>
    where
        's: 'r,
    {
        ResolvedSpec {
            spec: self.spec,
            named: self.named.clone(),
            module,
        }
    }
}

impl SpecResolver {
    /// The resolver of a module whose declarations are `declarations`,
    /// `imports` and `exports`. A route's target reads through the routes
    /// declared before it — the imports' aliases in order, then the exports'
    /// mounts — so no route resolves through itself or a later one.
    pub(crate) fn of<'d>(
        declarations: impl IntoIterator<Item = &'d ModDecl>,
        imports: &[ImportSpec],
        exports: &[ExportSpec],
    ) -> Self {
        let declared = imports
            .iter()
            .map(|spec| (&spec.alias, &spec.module, spec.span))
            .chain(
                exports
                    .iter()
                    .map(|spec| (&spec.alias, &spec.module, spec.span)),
            );
        let mut routes: Vec<ResolvedRoute> = Vec::new();
        for (alias, written, span) in declared {
            let Some(alias) = alias else {
                continue;
            };
            let target = resolve_through(&routes, written);
            routes.push(ResolvedRoute {
                alias: alias.clone(),
                written: written.clone(),
                span,
                target,
            });
        }
        SpecResolver {
            names: declarations
                .into_iter()
                .map(|decl| decl.name.clone())
                .collect(),
            routes,
        }
    }

    /// Each alias of the module with the module it names, in declaration
    /// order: what a save compares between two places of a new form
    /// (`design/int/s130-src-defects.md` §22.4, *A new import goes at the top*).
    pub(crate) fn alias_targets(&self) -> Vec<(ModuleName, ModuleFullPath)> {
        self.routes
            .iter()
            .map(|route| (route.alias.clone(), route.target.clone()))
            .collect()
    }

    /// The module a written spec names. A spec that declares a route answers
    /// that route's target, read through the routes declared before it; any
    /// other reads through every route of the module.
    fn resolve_spec(
        &self,
        alias: Option<&ModuleName>,
        written: &ModuleReference,
        span: Span,
    ) -> ModuleFullPath {
        let Some(alias) = alias else {
            return resolve_through(&self.routes, written);
        };
        let own = self
            .routes
            .iter()
            .find(|route| route.alias == *alias && route.written == *written && route.span == span);
        match own {
            Some(route) => route.target.clone(),
            None => {
                let others: Vec<ResolvedRoute> = self
                    .routes
                    .iter()
                    .filter(|route| route.alias != *alias)
                    .cloned()
                    .collect();
                resolve_through(&others, written)
            }
        }
    }

    pub(crate) fn resolve_import<'s>(&self, spec: &'s ImportSpec) -> ResolvedSpec<'s, ImportSpec> {
        ResolvedSpec::naming(
            spec,
            self.resolve_spec(spec.alias.as_ref(), &spec.module, spec.span),
        )
    }

    pub(crate) fn resolve_export<'s>(&self, spec: &'s ExportSpec) -> ResolvedSpec<'s, ExportSpec> {
        ResolvedSpec::naming(
            spec,
            self.resolve_spec(spec.alias.as_ref(), &spec.module, spec.span),
        )
    }

    /// Whether the parent declares a child named `name`.
    fn declares(&self, name: &str) -> bool {
        self.names.contains(name)
    }
}

/// The module `written` names, its leading segment substituted once through
/// the first of `routes` aliased by it. `super` reads through no route.
fn resolve_through(routes: &[ResolvedRoute], written: &ModuleReference) -> ModuleFullPath {
    let path = match written {
        ModuleReference::Parent(parent) => return parent.clone(),
        ModuleReference::Path(path) => path,
    };
    let (leading, rest) = match path.as_ref().split_once('.') {
        Some((leading, rest)) => (leading, Some(rest)),
        None => (path.as_ref(), None),
    };
    match routes.iter().find(|route| route.alias.as_ref() == leading) {
        Some(route) => match rest {
            Some(rest) => ModuleFullPath::from(format!("{}.{rest}", route.target)),
            None => route.target.clone(),
        },
        None => path.clone(),
    }
}

/// Whether a declaration with this names list loads its module: every list
/// except the empty one (spec §8.3.6, §8.3.7, §8.4.0). The import and export
/// handlers, the reload edges, the static closure and test selection all read
/// this one answer, so the two forms cannot differ (`design/int/int.md` §6.13).
pub(crate) fn names_load(names: &ImportNames) -> bool {
    match names {
        ImportNames::Specific(entries) => !entries.is_empty(),
        ImportNames::Glob => true,
        ImportNames::None => false,
    }
}

/// The module path of `parent`'s declared child `name`.
pub(crate) fn declared_child_path(parent: &ModuleFullPath, name: &str) -> ModuleFullPath {
    ModuleFullPath::from(format!("{parent}.{name}"))
}

/// Install resolved import bindings for `specs` into `current_module`'s symbol
/// table, and each spec's import alias through `routes`.
///
/// The specs are one form, or the whole of a module's: every one is checked
/// before any is written, so a refusal leaves nothing of the others (repl
/// §15.4; `design/int/s130-src-defects.md` §24). Each is checked at its own
/// place. Its names come from the module it was resolved to, through the
/// access rule ([`cranelisp_types::exposed_terminals`]; spec §8.2.3, §8.7.3),
/// and may not give a spelling two overlapping declarations, with the names of
/// the specs before it as with those the module holds
/// ([`cranelisp_typecheck::check_exposure_overlap`]; spec §8.6.4). The module
/// installed from is recorded as a lookup dependency of the current module, in
/// the same write as its exposures. A spec whose names list loads nothing
/// installs only its alias.
pub(crate) fn install_imports(
    symbol_tables: &SessionTables,
    current_module: &ModuleFullPath,
    module_aliases: &ModuleAliases,
    routes: &mut ModuleRoutes,
    prelude_fallback: &PreludeFallback,
    specs: &[ResolvedSpec<'_, ImportSpec>],
) -> Result<(), CranelispError> {
    let mut aliases = Vec::new();
    let mut batch = Vec::new();
    let mut exposed: Vec<CandidateExposure> = Vec::new();
    for resolved in specs {
        let spec = resolved.spec;
        aliases.extend(routes.check_import_alias(current_module, resolved)?);
        if !names_load(&spec.names) {
            continue;
        }
        let to_add = collect_bindings(
            symbol_tables,
            current_module,
            &resolved.module,
            &spec.names,
            InstallSite::new(spec.span, Visibility::Private),
        )?;
        // FIXME 0604 chokepoint: `import` edges are Private, so the closure
        // gate is a no-op here; routing uniformly keeps the guard greppable.
        for exposure in &to_add {
            check_candidate_closure(current_module, exposure, spec.span, None)?;
        }
        exposed.extend(to_add.iter().cloned());
        refuse_overlap(
            symbol_tables,
            current_module,
            prelude_fallback,
            &exposed,
            spec.span,
        )?;
        batch.push((resolved, to_add));
    }

    for alias in aliases {
        alias.write(module_aliases);
    }
    for (resolved, to_add) in batch {
        install_candidates(
            symbol_tables,
            current_module,
            &resolved.module,
            to_add,
            resolved.spec.span,
        )?;
    }
    Ok(())
}

/// Install re-export bindings for `specs` into `current_module`'s symbol
/// table: `Public` exposures from the module each spec was resolved to, by
/// the access rule, as one batch; and each spec's mount through `mounts`, which
/// is `None` for the index path, whose private maps hold no mount. A spec whose
/// names list loads nothing installs only its mount.
///
/// The batch is refused before any write, a mount's included, when a mount is
/// refused ([`ModuleRoutes::check_export_mount`]), an exposure overlaps another
/// declaration under its spelling (spec §8.6.4, [`refuse_overlap`]) or would
/// sit beside the module's own definition of that spelling
/// ([`check_definition_export`]).
///
/// `export` populates the inner scope identically to `import` (§8.4.0), so it
/// runs through the same candidate-install path as `import`.
///
/// `declared_exports` (FIXME 0604 §2.2) is the session-side `M → D(M)` map. When
/// `Some`, the names this seam installs are RECORDED into `D(current_module)` —
/// the authoritative declared-export set `commit_staging_to_live` later gates
/// against (recorded from the specs at INSTALL time, before any phantom write
/// could be injected, so the check is not circular against the entries it
/// validates). The BACKGROUND index path (isolated private tables, R13) passes
/// `None` — it must never write live session state.
pub(crate) fn install_exports(
    symbol_tables: &SessionTables,
    current_module: &ModuleFullPath,
    mut mounts: Option<(&mut ModuleRoutes, &ModuleAliases)>,
    prelude_fallback: &PreludeFallback,
    declared_exports: Option<&DeclaredExports>,
    specs: &[ResolvedSpec<'_, ExportSpec>],
) -> Result<(), CranelispError> {
    let mut aliases = Vec::new();
    let mut batch = Vec::new();
    for resolved in specs {
        let spec = resolved.spec;
        if let Some((routes, _)) = &mut mounts {
            aliases.extend(routes.check_export_mount(current_module, resolved)?);
        }
        if !names_load(&spec.names) {
            continue;
        }
        let to_add = collect_bindings(
            symbol_tables,
            current_module,
            &resolved.module,
            &spec.names,
            InstallSite::new(spec.span, Visibility::Public),
        )?;
        refuse_definition_beside_exports(symbol_tables, current_module, &to_add, spec.span)?;
        batch.push((resolved, to_add));
    }
    let all: Vec<CandidateExposure> = batch
        .iter()
        .flat_map(|(_, to_add)| to_add.iter().cloned())
        .collect();
    let batch_span = batch
        .first()
        .map_or(Span::SYNTHETIC, |(resolved, _)| resolved.spec.span);
    refuse_overlap(
        symbol_tables,
        current_module,
        prelude_fallback,
        &all,
        batch_span,
    )?;

    if let Some((_, module_aliases)) = mounts {
        for alias in aliases {
            alias.write(module_aliases);
        }
    }
    for (resolved, to_add) in batch {
        let span = resolved.spec.span;
        // FIXME 0604 §2.2: RECORD this module's declared exports `D(M)` from the
        // names its own `(export …)` specs bring in — the settled surface
        // `commit_staging_to_live` gates against. Recorded at install time (before
        // any phantom write), keyed by the destination module.
        let spec_names: HashSet<Symbol> = to_add
            .iter()
            .map(|exposure| exposure.local_name.clone())
            .collect();
        if let Some(de) = declared_exports {
            de.entry(current_module.clone())
                .or_default()
                .extend(spec_names.iter().cloned());
        }
        // FIXME 0604 chokepoint: `export` edges are Public — the gate routes here
        // too. `D(M)` for these entries is exactly the names being installed (this
        // seam DEFINES the declared exports), so every entry passes by
        // construction; the routing keeps the structural census closed (Principle
        // 18) — a phantom out-of-closure public write is caught at the LIVE commit
        // seam (`commit_staging_to_live`), where `D(M)` is already recorded.
        for exposure in &to_add {
            check_candidate_closure(current_module, exposure, span, Some(&spec_names))?;
        }
        install_candidates(
            symbol_tables,
            current_module,
            &resolved.module,
            to_add,
            span,
        )?;
    }
    Ok(())
}

/// Ask the overlap rule (row OV-1) about a batch not yet written: each
/// exposure against the spellings the module already holds, the prelude's
/// public candidates when the module has the fallback, and the rest of the
/// batch. No table guard is held across the call.
fn refuse_overlap(
    symbol_tables: &SessionTables,
    module: &ModuleFullPath,
    prelude_fallback: &PreludeFallback,
    exposures: &[CandidateExposure],
    span: Span,
) -> Result<(), CranelispError> {
    let pairs: Vec<(Symbol, FQSymbol)> = exposures
        .iter()
        .map(|exposure| (exposure.local_name.clone(), exposure.source.clone()))
        .collect();
    cranelisp_typecheck::check_exposure_overlap(
        symbol_tables,
        module,
        prelude_fallback,
        &pairs,
        span,
    )
}

/// The export writer's call of [`check_definition_export`]: each exposure
/// against the definition `module`'s live table holds under its spelling.
fn refuse_definition_beside_exports(
    symbol_tables: &SessionTables,
    module: &ModuleFullPath,
    exposures: &[CandidateExposure],
    span: Span,
) -> Result<(), CranelispError> {
    let Some(table) = symbol_tables.get(module) else {
        return Err(missing_current_module(module, span));
    };
    for exposure in exposures {
        let defined = table.get(exposure.local_name.as_ref()).is_some();
        check_definition_export(
            module,
            &exposure.local_name,
            defined,
            std::iter::once(&exposure.source),
            span,
        )?;
    }
    Ok(())
}

/// Spec §8.6.4's definition/export restriction (condition 48;
/// `design/int/s127-module-load-drive.md` §3.1): a module that defines `name`,
/// under any visibility, may not also expose under `name` publicly a terminal
/// declared in another module. A public exposure of the module's own
/// declaration, such as a constructor's bare spelling, is not refused. Unlike
/// the overlap rule, the types are not compared.
///
/// The two writers that can complete the pair call it before any write: the
/// export installer, against the module's live definitions, and publication,
/// for each staged definition against the module's live and staged public
/// exposures. Whichever form comes second is refused, at `span`.
pub(crate) fn check_definition_export<'t>(
    module: &ModuleFullPath,
    name: &Symbol,
    defined: bool,
    public_terminals: impl IntoIterator<Item = &'t FQSymbol>,
    span: Span,
) -> Result<(), CranelispError> {
    if !defined {
        return Ok(());
    }
    let Some(other) = public_terminals
        .into_iter()
        .find(|terminal| terminal.module != *module)
    else {
        return Ok(());
    };
    Err(CranelispError::ModuleError {
        message: format!(
            "module '{module}' defines `{name}` and also exports `{other}` under `{name}`; \
             a module may not hold its own definition and an export of another \
             declaration under one name (spec §8.6.4)"
        ),
        location: ErrorLocation::from_span_file(span, None),
    })
}

// ===========================================================================
// FIXME 0604 — the foreground public-write CHOKEPOINT (design/int/int.md §6.7).
// Isolation by construction: every foreground writer that can
// insert a PUBLIC name candidate into a module's live symbol table routes through
// the ONE `check_exposed_candidate_closure` gate (below) or carries a named
// legal-skip.
//
// ─────────────────────────── FOREGROUND WRITER CENSUS (§2.1) ───────────────
//
// | Writer seam                              | Public? | Disposition            |
// |------------------------------------------|---------|------------------------|
// | imports.rs::install_exports (Public)     | yes     | ROUTE through gate     |
// | imports.rs::install_imports (Private)    | no      | route (no-op: !public) |
// | imports.rs::install_candidates           | yes     | candidate exposures are|
// |                                          |         | vetted by the install  |
// |                                          |         | seam above              |
// | cluster.rs::insert_cluster (commit gate) | yes     | ROUTE (normally empty) |
// | worker::commit_staging_to_live (the REAL | yes     | ROUTE through gate     |
// |   staging→live commit; S115 missed-row)  |         | (D(M) precomputed      |
// |                                          |         | before the get_mut)    |
// | process_form/form_dispatch (defmacro reg)| yes     | ROUTE (own-def → Ok,   |
// |                                          |         | no map read, D=None)   |
// | Code-install sites (mutate existing)     | no new  | legal-skip (no new     |
// |                                          | entry   | public table entry)    |
// | process_form/cache_restore.rs            | yes     | off the recipe path    |
// |                                          |         | (--no-cache); its own  |
// |                                          |         | restore guard          |
// | worker::inject_prelude_if_needed /       | n/a     | legal-skip (session-   |
// |   install_module_session_env             |         | side maps: fallback    |
// |                                          |         | bit + aliases, NOT a   |
// |                                          |         | symbol-table entry)    |
// | bootstrap.rs::mount_synthetic_modules    | yes     | LEGAL-SKIP, ASSERTED   |
// |   (session-init synthetic seeds; S115    |         | (see note below)       |
// |    W6, FIXME 0740 disposition)           |         |                        |
// | lifecycle.rs PRIMITIVES_TABLE whole-table| yes     | named legal-skip: own  |
// |   session-init mount                     |         | definitions before pool|
// | platform.rs::StagedPlatform::retain      | yes     | named legal-skip:      |
// |   (DLL-load orchestration)               |         | canonical own-def only |
//
// **bootstrap legal-skip, with a detection proof (not an argument).**
// `mount_synthetic_modules` runs ONCE at session init, single-threaded, BEFORE
// any worker is spawned — it is outside the foreground concurrent-compile path
// entirely — and it seeds only (a) own definitions (special forms at root,
// intrinsic types / TypeDefs / synthetic ADT ctors + Defs in `primitives`, the
// `macros` ADTs) and (b) same-module public bare-constructor aliases
// (`primitives/Some → primitives/Option.Some`, `register_synth_adt`). The four
// `macros`-module edges to `primitives` (`Int`/`Bool`/`Float`/`String`) are
// `Visibility::Private`, so they are not public writes at all. Making the whole
// init path fallible to route an unreachable rejection would buy no soundness
// (Principle 6/8); instead the skip is ASSERTED by
// `bootstrap::tests::bootstrap_public_candidate_exposures_are_self_aliases_or_private`,
// which sweeps every seeded name candidate through
// `check_exposed_candidate_closure` under the strictest closure `D(M) = {}` —
// so a future cross-module PUBLIC exposure (the phantom shape) turns that test
// RED.
//
// The census's job is to prove the set is CLOSED: no OTHER foreground seam can
// insert a public table entry without routing through the gate. The greppable
// structural guard (Principle 18): a public-insert seam that bypasses
// `check_exposed_candidate_closure` is a `/review` finding.
// ===========================================================================

/// The ONE terminal-table export-closure chokepoint (FIXME 0604, §2.2).
///
/// **Invariant:** a module never accepts a new PUBLIC entry outside its declared
/// export closure `D(M)`. Supersedes the retired S113 prelude-only PS-R7
/// `debug_assert!` with an **unconditional, generalized, DIAGNOSED
/// error** — it fires in EVERY build, for ANY module (not just `prelude`), and a
/// firing NAMES its caller in production (module, name, source edge), turning the
/// next phantom occurrence anywhere (`bit-and → primitives/bit-and`, FIXME 0604)
/// into a located defect instead of another quiet-environment hunt. The message
/// self-identifies as an internal R7 invariant breach (never mistakable for a
/// user diagnostic — /arch Phase-2 §4 sub-form ruling).
///
/// Keys on the DESTINATION module's DECLARED EXPORTS `D(M)` (Principle 26 — read
/// the settled `(export …)` surface, NOT the source-provider heuristic the S114
/// predicate mistook for it). The S114 predicate was **provider-existence** shaped
/// and BLIND to the live phantom by construction: `bit-and` IS a bundled public
/// primitive (`crates/cranelisp-primitives/src/declarations.rs`), so a phantom
/// `bit-and → primitives/bit-and` names a genuine provider and provider-existence
/// returned `true` (/qa S114 re-attribution; /arch Phase-2 §4). The distinguishing
/// fact is that `bit-and` is **outside prelude's declared export closure**
/// (`stdlib/prelude.cl` re-exports a curated primitive set, not a glob).
///
/// - a module's own public definition is exported by §8.4 → **Ok with NO map
///   read** (keeps definition staging safe under its module guard);
/// - a public re-export `Import` edge whose `name ∈ D(M)` → Ok; `name ∉ D(M)`
///   (the phantom shape) → rejected + diagnosed;
/// - `declared_exports == None` (D(M) unknown/not-yet-recorded) → PERMIT — a
///   foreign write racing ahead of `M`'s own export processing is permitted; the
///   guard catches it once `D(M)` is recorded (the diagnostic must NEVER
///   false-fire).
///
/// Non-public writes are always Ok (isolation is a PUBLIC-write invariant).
fn check_candidate_closure(
    module: &ModuleFullPath,
    exposure: &CandidateExposure,
    span: Span,
    declared_exports: Option<&HashSet<Symbol>>,
) -> Result<(), CranelispError> {
    check_exposed_candidate_closure(
        module,
        &exposure.local_name,
        &exposure.source,
        exposure.visibility,
        span,
        declared_exports,
    )
}

/// Check one candidate exposure against the destination module's declared
/// export closure. This value-parameter form is shared by import installation
/// and staged publication without exposing the import installer's carrier.
pub(crate) fn check_exposed_candidate_closure(
    module: &ModuleFullPath,
    local_name: &Symbol,
    source: &FQSymbol,
    visibility: Visibility,
    span: Span,
    declared_exports: Option<&HashSet<Symbol>>,
) -> Result<(), CranelispError> {
    if visibility != Visibility::Public
        || source.module == *module
        || declared_exports.is_none_or(|names| names.contains(local_name))
    {
        return Ok(());
    }
    Err(CranelispError::TypeError {
        message: format!(
            "internal: rejected out-of-closure public binding `{}` into module `{module}` \
             (source `{}`) — not in the module's declared export closure \
             (FIXME 0604 terminal-table write isolation / R7 invariant breach)",
            local_name, source
        ),
        location: ErrorLocation::from_span(span),
    })
}

/// Establish a module's session-env companions (prelude-fallback bit, import
/// aliases, export mounts) from its
/// **already-installed** symbol table's structural fields (S102 CS-D3a;
/// `design/int/s102-defect-wave.md` §6.2). These companions are session-side and
/// UNSERIALIZED, so a module that enters the session by any route OTHER than the
/// fresh-typecheck path (cache restore, blank `/mod` creation) would otherwise
/// have none of them — its next `/mod`-namespace turn typechecks with no prelude
/// fallback (bare `+`/`:Int` unresolved) and no aliases.
///
/// **Invariant (Principle 18/20):** the companions are computed at INSTALL time,
/// uniformly across every route, from the table's OWN structural representation
/// — never as a side effect of one route's Pass 0. This is the structural mirror
/// of the fresh path's `inject_prelude_if_needed` (`!sexps_reference_prelude`),
/// and the Pass-0 alias and mount writers.
///
/// Idempotent: re-running for an already-established module recomputes the same
/// bit + aliases (DashMap insert overwrites with the same values).
pub(crate) fn install_module_session_env(
    symbol_tables: &SessionTables,
    module: &ModuleFullPath,
    module_aliases: &ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
) -> Result<(), CranelispError> {
    let Some(table) = symbol_tables.get(module) else {
        return Ok(());
    };

    // (a) Prelude-fallback bit. ON for every non-prelude module that does not
    //     explicitly reference `prelude` in its imports/exports — the structural
    //     equivalent of the fresh path's `!sexps_reference_prelude` gate
    //     (§8.8.1). A module that imports prelude explicitly keeps the bit OFF
    //     (absence-is-OFF), exactly as `inject_prelude_if_needed`'s early return
    //     leaves it.
    if gets_prelude_fallback(module, &table.imports, &table.exports) {
        prelude_fallback.insert(module.clone(), true);
    }

    // (b)+(c) The module-path routes its declarations make (the per-symbol
    //     Import bindings themselves were serialized in the restored table;
    //     only the session-side alias map needs re-populating).
    install_declared_aliases(
        module,
        module_aliases,
        &table.imports,
        &table.exports,
        &table.submodules,
    )
}

/// Install the module-path routes `module`'s declarations make: each import
/// alias and each export mount, targeting the module its spec resolves to.
/// Every entry is keyed by `module`; a `mod` declaration writes none
/// (spec §8.11.2.1). This is the restore route of the writers Pass 0 calls, so
/// it raises the same refusals.
pub(crate) fn install_declared_aliases(
    module: &ModuleFullPath,
    module_aliases: &ModuleAliases,
    imports: &[ImportSpec],
    exports: &[ExportSpec],
    submodules: &[ModDecl],
) -> Result<(), CranelispError> {
    let declared = SpecResolver::of(submodules, imports, exports);
    let mut routes = ModuleRoutes::declared(declared.clone(), &[], &[]);
    for spec in imports {
        if let Some(alias) = routes.check_import_alias(module, &declared.resolve_import(spec))? {
            alias.write(module_aliases);
        }
    }
    for spec in exports {
        if let Some(mount) = routes.check_export_mount(module, &declared.resolve_export(spec))? {
            mount.write(module_aliases);
        }
    }
    Ok(())
}

/// Whether a module with these structural declarations gets the prelude
/// fallback: every module except the prelude itself that does not import or
/// export `prelude` explicitly (§8.8.1). The structural equivalent of
/// `dependency::sexps_reference_prelude`, for callers without the source sexps.
pub(crate) fn gets_prelude_fallback(
    module: &ModuleFullPath,
    imports: &[ImportSpec],
    exports: &[ExportSpec],
) -> bool {
    let is_prelude = |path: &ModuleFullPath| path.as_ref() == "prelude";
    let spelled_prelude = |reference: &ModuleReference| matches!(reference, ModuleReference::Path(path) if is_prelude(path));
    !is_prelude(module)
        && !imports.iter().any(|s| spelled_prelude(&s.module))
        && !exports.iter().any(|s| spelled_prelude(&s.module))
}

/// Which declaration family a module-path route came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RouteFamily {
    /// `(import [(m alias) …])`: private to the declaring module (§8.3.4).
    ImportAlias,
    /// `(export [(m alias) …])`: part of the declaring module's public
    /// namespace (§8.4.4).
    Mount,
}

#[derive(Debug, Clone)]
struct ModuleRoute {
    alias: ModuleName,
    target: ModuleFullPath,
    family: RouteFamily,
}

/// The module-path routes one module has declared under its own alias names,
/// each with the module its spec resolves to (`design/int/int.md` §6.13; alias
/// contract §5.1).
///
/// Its two methods check an import alias and a mount, and answer the entry to
/// write ([`CheckedRoute`]). The fresh route (Pass 0) and the restore route
/// ([`install_declared_aliases`]) share them. Import aliases and mounts of one
/// module share the key `module_alias_key(<module>, <alias>)`, and the lookup
/// holds one entry per key, so each refuses a spelling the module's
/// declarations already route to a different module, whichever family declared
/// it and whichever came first. Each then records its own route here, so a
/// later declaration of the same form sees it. Targets are compared as resolved modules, never
/// as spellings.
pub(crate) struct ModuleRoutes {
    children: SpecResolver,
    routes: Vec<ModuleRoute>,
}

/// A module-path route its check accepted, not yet written. Only
/// [`ModuleRoutes`] makes one, so no alias is written unchecked.
#[must_use]
pub(crate) struct CheckedRoute {
    key: ModuleFullPath,
    entry: ModuleAliasEntry,
}

impl CheckedRoute {
    pub(crate) fn write(self, module_aliases: &ModuleAliases) {
        module_aliases.insert(self.key, self.entry);
    }
}

impl ModuleRoutes {
    /// The routes `imports` and `exports` already declare, resolved against
    /// `children`: the module's recorded declarations from earlier forms and
    /// turns.
    pub(crate) fn declared(
        children: SpecResolver,
        imports: &[ImportSpec],
        exports: &[ExportSpec],
    ) -> Self {
        let import_routes = imports.iter().filter_map(|spec| {
            let alias = spec.alias.clone()?;
            Some(ModuleRoute {
                alias,
                target: children.resolve_import(spec).module,
                family: RouteFamily::ImportAlias,
            })
        });
        let mount_routes = exports.iter().filter_map(|spec| {
            let alias = spec.alias.clone()?;
            Some(ModuleRoute {
                alias,
                target: children.resolve_export(spec).module,
                family: RouteFamily::Mount,
            })
        });
        let routes = import_routes.chain(mount_routes).collect();
        ModuleRoutes { children, routes }
    }

    /// The routes `module`'s live table records, for a Pass-0 handler.
    pub(crate) fn recorded(
        symbol_tables: &SessionTables,
        module: &ModuleFullPath,
        children: &SpecResolver,
    ) -> Self {
        match symbol_tables.get(module) {
            Some(table) => Self::declared(children.clone(), &table.imports, &table.exports),
            None => Self::declared(children.clone(), &[], &[]),
        }
    }

    /// Check a resolved import spec's module-path alias (§8.3.4, §8.3.6),
    /// if it has one, targeting the module the spec names. It needs no loaded
    /// target: a name-less alias-only import registers its alias without
    /// loading anything.
    ///
    /// Refuses an alias the module already routes to a different module, by
    /// an import alias (§8.6.4) or a mount (§8.4.4). An alias the module
    /// mounts to the same module stays the mount's `Public` entry, and has
    /// nothing to write.
    pub(crate) fn check_import_alias(
        &mut self,
        current_module: &ModuleFullPath,
        resolved: &ResolvedSpec<'_, ImportSpec>,
    ) -> Result<Option<CheckedRoute>, CranelispError> {
        let spec = resolved.spec;
        let Some(alias) = &spec.alias else {
            return Ok(None);
        };
        self.refuse_rerouted(alias, &resolved.module, RouteFamily::ImportAlias, spec.span)?;
        let mounted = self
            .routes
            .iter()
            .any(|route| route.alias == *alias && route.family == RouteFamily::Mount);
        self.record(alias, &resolved.module, RouteFamily::ImportAlias);
        Ok((!mounted).then(|| CheckedRoute {
            key: cranelisp_types::module_alias_key(current_module, alias.as_ref()),
            entry: ModuleAliasEntry::new(resolved.module.clone(), Visibility::Private, spec.span),
        }))
    }

    /// Check a resolved export spec's mount (§8.4.4), if it has one: a
    /// `Public` alias entry targeting the module the spec names.
    ///
    /// Refuses a mount alias equal to a child the module declares, and one the
    /// module already routes to a different module, by a mount or an import
    /// alias (§8.6.4). A repeated mount to the same module is idempotent, and
    /// an import alias to the same module becomes this one `Public` entry.
    pub(crate) fn check_export_mount(
        &mut self,
        current_module: &ModuleFullPath,
        resolved: &ResolvedSpec<'_, ExportSpec>,
    ) -> Result<Option<CheckedRoute>, CranelispError> {
        let spec = resolved.spec;
        let Some(alias) = &spec.alias else {
            return Ok(None);
        };
        if self.children.declares(alias.as_ref()) {
            return Err(route_refusal(
                format!(
                    "export: mount alias `{alias}` names the submodule `{}` that module                      '{current_module}' declares; a mount cannot reuse a child's name                      (spec §8.4.4, §8.6.4)",
                    declared_child_path(current_module, alias.as_ref())
                ),
                spec.span,
            ));
        }
        self.refuse_rerouted(alias, &resolved.named, RouteFamily::Mount, spec.span)?;
        self.record(alias, &resolved.named, RouteFamily::Mount);
        Ok(Some(CheckedRoute {
            key: cranelisp_types::module_alias_key(current_module, alias.as_ref()),
            entry: ModuleAliasEntry::new(resolved.named.clone(), Visibility::Public, spec.span),
        }))
    }

    fn refuse_rerouted(
        &self,
        alias: &ModuleName,
        target: &ModuleFullPath,
        family: RouteFamily,
        span: Span,
    ) -> Result<(), CranelispError> {
        let Some(existing) = self
            .routes
            .iter()
            .find(|route| route.alias == *alias && route.target != *target)
        else {
            return Ok(());
        };
        let declared_as = |family: RouteFamily| match family {
            RouteFamily::ImportAlias => "an import alias",
            RouteFamily::Mount => "an export mount",
        };
        let section = match (existing.family, family) {
            (RouteFamily::ImportAlias, RouteFamily::ImportAlias) => "spec §8.6.4",
            _ => "spec §8.4.4, §8.6.4",
        };
        Err(route_refusal(
            format!(
                "`{alias}` is already {} for module '{}'; {} cannot also route it to \
                 module '{target}' ({section})",
                declared_as(existing.family),
                existing.target,
                declared_as(family),
            ),
            span,
        ))
    }

    fn record(&mut self, alias: &ModuleName, target: &ModuleFullPath, family: RouteFamily) {
        self.routes.push(ModuleRoute {
            alias: alias.clone(),
            target: target.clone(),
            family,
        });
    }
}

fn route_refusal(message: String, span: Span) -> CranelispError {
    CranelispError::ModuleError {
        message,
        location: ErrorLocation::from_span_file(span, None),
    }
}

fn missing_current_module(current_module: &ModuleFullPath, span: Span) -> CranelispError {
    CranelispError::TypeError {
        message: format!("current module '{current_module}' has no symbol table"),
        location: ErrorLocation::from_span(span),
    }
}

/// Where one spec's exposures install: the span they are attributed to and the
/// visibility they install with, `Private` for an import and `Public` for a
/// re-export.
#[derive(Debug, Clone, Copy)]
struct InstallSite {
    span: Span,
    visibility: Visibility,
}

impl InstallSite {
    fn new(span: Span, visibility: Visibility) -> Self {
        InstallSite { span, visibility }
    }

    fn noun(self) -> &'static str {
        match self.visibility {
            Visibility::Private => "import",
            Visibility::Public => "export",
        }
    }
}

/// Collect the exposures a single import/export spec produces from `module`
/// for `current_module`, by the access rule. No table guard is held across a
/// call of the rule.
fn collect_bindings(
    symbol_tables: &SessionTables,
    current_module: &ModuleFullPath,
    module: &ModuleFullPath,
    names: &ImportNames,
    site: InstallSite,
) -> Result<Vec<CandidateExposure>, CranelispError> {
    match names {
        ImportNames::Glob => {
            check_reachable(symbol_tables, current_module, module, site)?;
            public_exposures(symbol_tables, module, site, |_| true)
        }
        ImportNames::Specific(entries) => {
            let mut exposures = Vec::new();
            for entry in entries {
                exposures.extend(collect_entry(
                    symbol_tables,
                    current_module,
                    module,
                    entry,
                    site,
                )?);
            }
            Ok(exposures)
        }
        ImportNames::None => Ok(Vec::new()),
    }
}

/// Rule 1 of the access rule alone, for a glob, which has no spelling to ask
/// about (spec §8.2.3, §8.7.3).
fn check_reachable(
    symbol_tables: &SessionTables,
    current_module: &ModuleFullPath,
    module: &ModuleFullPath,
    site: InstallSite,
) -> Result<(), CranelispError> {
    cranelisp_types::check_module_reachable(symbol_tables, module, current_module, site.span)
        .map_err(|error| access_refusal(error, module, site, None))
}

/// Every public exposure of `module` whose terminal `keep` admits, each bound
/// under its own spelling (spec §8.7.3: a glob takes the public exposures
/// only).
fn public_exposures(
    symbol_tables: &SessionTables,
    module: &ModuleFullPath,
    site: InstallSite,
    keep: impl Fn(&FQSymbol) -> bool,
) -> Result<Vec<CandidateExposure>, CranelispError> {
    let table = symbol_tables
        .get(module)
        .ok_or_else(|| unknown_module(module, site))?;
    Ok(table
        .public_name_candidates()
        .filter(|(_, candidate)| keep(&candidate.source))
        .map(|(name, candidate)| CandidateExposure {
            local_name: name.clone(),
            source: candidate.source,
            visibility: site.visibility,
        })
        .collect())
}

/// The exposures of one names-list entry, each bound under the name the
/// frontend derived for it (`design/int/int.md` §6.13). The written `source`
/// is only looked up, never bound.
fn collect_entry(
    symbol_tables: &SessionTables,
    current_module: &ModuleFullPath,
    module: &ModuleFullPath,
    entry: &ImportEntry,
    site: InstallSite,
) -> Result<Vec<CandidateExposure>, CranelispError> {
    match entry {
        ImportEntry::Name { source, local } => {
            let terminals = cranelisp_types::exposed_terminals(
                symbol_tables,
                module,
                source,
                current_module,
                site.span,
            )
            .map_err(|error| access_refusal(error, module, site, Some(source)))?;
            Ok(terminals
                .into_iter()
                .map(|terminal| CandidateExposure {
                    local_name: local.clone(),
                    source: terminal,
                    visibility: site.visibility,
                })
                .collect())
        }
        ImportEntry::MemberGlob(parent) => {
            check_reachable(symbol_tables, current_module, module, site)?;
            let prefix = format!("{}.", parent.as_ref());
            let members = public_exposures(symbol_tables, module, site, |terminal| {
                terminal.symbol.as_ref().starts_with(&prefix)
            })?;
            Ok(members
                .into_iter()
                .map(|member| CandidateExposure {
                    local_name: Symbol::from(cranelisp_types::bare_member_name(
                        member.source.symbol.as_ref(),
                    )),
                    ..member
                })
                .collect())
        }
        other => Err(CranelispError::ModuleError {
            message: format!("names-list entry {other:?} from module '{module}' has no installer"),
            location: ErrorLocation::from_span_file(site.span, None),
        }),
    }
}

/// The installer's wording of an access-rule refusal of a name from `module`.
/// The installer's refusal for an access-rule error; `subject` is the name a
/// named entry asked for, which a private-submodule refusal names.
fn access_refusal(
    error: ResolveError,
    module: &ModuleFullPath,
    site: InstallSite,
    subject: Option<&Symbol>,
) -> CranelispError {
    let message = match &error {
        ResolveError::QualifiedModuleUnknown { .. } => {
            return unknown_module(module, site);
        }
        ResolveError::PrivateSubmodule { .. } => {
            let subject = subject
                .map(|name| format!("; cannot {} `{name}`", site.noun()))
                .unwrap_or_default();
            return CranelispError::ModuleError {
                message: format!("{}{subject} (spec §8.2.3)", error.message()),
                location: ErrorLocation::from_span_file(site.span, None),
            };
        }
        ResolveError::PrivateInaccessible { name, .. } => {
            format!("'{name}' is not public in '{module}'")
        }
        ResolveError::TypeNotFound { name, .. } => {
            format!("'{name}' not found in module '{module}'")
        }
        _ => error.message(),
    };
    CranelispError::TypeError {
        message,
        location: ErrorLocation::from_span(site.span),
    }
}

fn unknown_module(module: &ModuleFullPath, site: InstallSite) -> CranelispError {
    CranelispError::TypeError {
        message: format!("unknown module '{module}' in {}", site.noun()),
        location: ErrorLocation::from_span(site.span),
    }
}

/// Install every terminal exposure produced by an import or export, and
/// record `source_module` as a lookup dependency of `current_module` in the
/// same write (`design/int/s127-module-load-drive.md` §5, *Who records*).
///
/// Candidate coexistence is deliberate: duplicate sources deduplicate inside
/// `SymbolTable::expose_candidate`, while distinct sources remain available to
/// type-directed resolution. Ambiguity is diagnosed only if several candidates
/// remain viable at the use site.
fn install_candidates(
    symbol_tables: &SessionTables,
    current_module: &ModuleFullPath,
    source_module: &ModuleFullPath,
    exposures: Vec<CandidateExposure>,
    span: Span,
) -> Result<(), CranelispError> {
    let mut table = symbol_tables
        .get_mut(current_module)
        .ok_or_else(|| missing_current_module(current_module, span))?;
    for exposure in exposures {
        table
            .expose_candidate(exposure.local_name, exposure.source, exposure.visibility)
            .map_err(|error| CranelispError::TypeError {
                message: error.to_string(),
                location: ErrorLocation::from_span(span),
            })?;
    }
    table.record_lookup_dependency(source_module.clone());
    Ok(())
}

/// A plain names-list entry: `name`, bound under itself.
#[cfg(test)]
pub(crate) fn plain_entry(name: &str) -> ImportEntry {
    ImportEntry::Name {
        source: Symbol::from(name),
        local: Symbol::from(name),
    }
}

#[cfg(test)]
mod tests;
