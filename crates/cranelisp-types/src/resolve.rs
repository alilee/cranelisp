//! Symbol-table resolution primitive — the one query that turns a name into
//! a resolved symbol-table entry, following imports/reexports, module-path
//! aliases, visibility, and Principle-17 chain-following.
//!
//! ## Why this lives in `cranelisp-types`
//!
//! Resolving a name — "in this table set, what does `name` mean when looked
//! up from `current_module`, after following import/reexport chains, applying
//! §8.6.6 module-path aliases, and honouring visibility?" — is a **query over
//! the symbol-table data structure**. It performs no inference, no
//! unification, no substitution; it reads `symbol_tables` + `module_aliases`
//! (both types-owned) and returns an entry. By Principle 15 (behaviour lives
//! with the type it operates on) and Principle 7 (single source of truth) it
//! belongs here, extending the precedent set by [`crate::ensure_module_exists`],
//! [`crate::SymbolTable::got_data_symbol`], and the chain-follow family
//! ([`crate::resolve_terminal_entry_and_home`] et al.).
//!
//! It has two callers: the binary's macro-head recognition, before a macro
//! runs, and typecheck's name resolution. Its typed [`ResolveError`] lives
//! here with it, as a boundary type with two consumers.
//!
//! ## The primitive-vs-view split (the load-bearing line)
//!
//! The **search primitive is types-owned**: pure over `symbol_tables` +
//! `module_aliases`, generic over `<C, L>`, carrying **no `CheckState`**, no
//! substitution, no inference state. Compatible with "types is data-only" —
//! it is a query, not execution logic.
//!
//! The **choice of which view to search stays with the caller**, supplied as
//! the first-hop [`View`] over the *current* module:
//!
//! - **int's Pass-1 macro recognition** searches the **committed** tables —
//!   it constructs the first-hop view with [`View::single`] over the live
//!   `symbol_tables[current_module]` entry. No staging exists during Pass 1
//!   (the expand phase precedes `check_forms`).
//! - **typecheck's Pass-2/3 body resolution** searches the **staging ∪ live**
//!   union — its `SymbolTableAccess` hands a [`View::union`] over the
//!   orchestrator-owned staging table and live (staging-first).
//!
//! Same primitive, different first-hop view supplied by the caller. The
//! *cross-module* hops (following a name's candidate references to a dependency
//! module, and the alias-resolved FQ target module) always land in **other,
//! already-committed** modules — staging only ever holds the *current*
//! cluster's module (Principle 17 + Decision 44), so beyond the first hop the
//! search reads `symbol_tables` directly. This is why the view parameterises
//! only the entry point, not the whole walk.
//!
//! See `design/arch/bounded-contexts.md` §7 (types — the resolution-primitive
//! responsibility), §2 (typecheck, a caller), §6 (int —
//! Pass-1 recognition via this primitive), and `design/arch/interfaces.md`
//! §"Resolution primitive".

use crate::ast::Visibility;
use crate::error::{CranelispError, ErrorLocation};
use crate::module::{
    CHAIN_FOLLOW_DEPTH_LIMIT, CodeStore, LinkerStore, ModuleAliases, ModuleReference, SymbolTables,
};
use crate::newtype::{FQSymbol, ModuleFullPath, Symbol, TraitName, TypeName};
use crate::span::Span;
use crate::view::View;
use crate::{Binding, Decl, NameCandidate};

/// The reference-resolution scope — a name lookup with the implicit-prelude
/// **fallback intrinsic to the scope**, decided ONCE at construction, never at
/// a call site (`design/arch/prelude-import-convergence.md`
/// §3). Per Principles 18/20 the forgettable per-call fallback flag is made
/// unrepresentable: there is no public resolution entry that takes a per-call
/// fallback bool and no public fallback-less entry point at all. A caller that
/// genuinely must not fall back constructs a scope with `prelude: None` — an
/// explicit, single, reviewable decision at construction.
///
/// The scope carries the caller-supplied first-hop [`View`] over the *current*
/// module (`View::single(live)` for committed search, `View::union(staging,
/// live)` for staging-aware search) plus the two types-owned collections
/// (`symbol_tables`, `module_aliases`), the calling module, and the prelude
/// path to fall back to (`Some` iff the module's fallback bit is ON **and**
/// `current_module != prelude`). Consumed by typecheck (the `TypeCheckEnv`
/// scope constructor) and int (macro recognition, the defmacro gate) with zero
/// cross-crate dependency, exactly like the resolution walk it wraps.
pub struct ResolutionScope<'a, C: CodeStore = (), L: LinkerStore = ()> {
    symbol_tables: &'a SymbolTables<C, L>,
    module_aliases: &'a ModuleAliases,
    first_hop: &'a View<'a, C, L>,
    current_module: &'a ModuleFullPath,
    prelude: Option<&'a ModuleFullPath>,
}

impl<'a, C: CodeStore, L: LinkerStore> ResolutionScope<'a, C, L> {
    /// Construct a resolution scope. `prelude` is `Some(prelude_path)` iff the
    /// module's fallback bit is ON **and** `current_module != prelude` (the
    /// caller-side role datum, resolved ONCE here); `None` ⇒ no fallback for
    /// this scope (a suppressed-prelude module, the prelude itself, platform
    /// sig checks). A `prelude == current_module` is defensively collapsed to
    /// `None` — a module never falls back onto itself.
    pub fn new(
        symbol_tables: &'a SymbolTables<C, L>,
        module_aliases: &'a ModuleAliases,
        first_hop: &'a View<'a, C, L>,
        current_module: &'a ModuleFullPath,
        prelude: Option<&'a ModuleFullPath>,
    ) -> Self {
        let prelude = match prelude {
            Some(p) if p == current_module => None,
            other => other,
        };
        ResolutionScope {
            symbol_tables,
            module_aliases,
            first_hop,
            current_module,
            prelude,
        }
    }

    /// THE reference lookup. Inner (first-hop view) walk; on a
    /// not-found-class miss of an UNQUALIFIED name, prelude retry (public-only
    /// I-1 terminal filter); chain-follow; §8.7.3 visibility; §8.6.6 alias
    /// substitution for qualified names. A qualified `mod/sym` NEVER takes the
    /// prelude retry (it names its module — made explicit inside the walk).
    pub fn resolve(&self, name: &str, span: Span) -> Result<Resolved<C>, ResolveError> {
        let candidates = self.resolve_candidates(name, span)?;
        match candidates.as_slice() {
            [resolved] => Ok(resolved.clone()),
            _ => Err(ResolveError::Ambiguous {
                name: Symbol::from(name),
                from_module: self.current_module.clone(),
                candidates: candidates
                    .into_iter()
                    .map(|resolved| resolved.canonical)
                    .collect(),
                span,
            }),
        }
    }

    /// Return every terminal declaration exposed by `name`. The resolver
    /// performs scope, qualification and visibility work only; typecheck
    /// applies isolated HM constraints to this complete set.
    pub fn resolve_candidates(
        &self,
        name: &str,
        span: Span,
    ) -> Result<Vec<Resolved<C>>, ResolveError> {
        resolve_candidates_with_prelude(
            self.symbol_tables,
            self.module_aliases,
            self.first_hop,
            self.current_module,
            name,
            self.prelude,
            span,
        )
    }

    /// Typed projection retained on the scope (macro-head recognition). Resolve
    /// `name`, succeed with `Some(fq)` only if the canonical entry is a macro
    /// ([`Decl::Macro`]); a resolved non-macro entry or a not-found-class miss
    /// yields `Ok(None)` (a bare forward reference is not yet known to be a
    /// macro); a hard failure (private, unknown qualified module, `super` with
    /// no parent) surfaces as `Err`. A head `(super/m …)` in a top-level
    /// module is refused here and not answered as not-a-macro: it cannot yet
    /// prove to be a macro, and its arguments would otherwise be read as
    /// expressions first. The prelude fallback is intrinsic (same as [`Self::resolve`]),
    /// replacing int's hand-rolled `recognize_macro_head` retry.
    pub fn resolve_macro_head(
        &self,
        name: &str,
        span: Span,
    ) -> Result<Option<FQSymbol>, ResolveError> {
        match self.resolve_candidates(name, span) {
            Ok(candidates) => {
                let macro_candidates = candidates
                    .into_iter()
                    .filter(|resolved| matches!(&resolved.entry.declaration, Decl::Macro(_)))
                    .collect::<Vec<_>>();
                match macro_candidates.as_slice() {
                    [] => Ok(None),
                    [resolved] => Ok(Some(resolved.canonical.clone())),
                    _ => Err(ResolveError::Ambiguous {
                        name: Symbol::from(name),
                        from_module: self.current_module.clone(),
                        candidates: macro_candidates
                            .into_iter()
                            .map(|resolved| resolved.canonical)
                            .collect(),
                        span,
                    }),
                }
            }
            Err(ResolveError::TraitNotFound { .. })
            | Err(ResolveError::TypeNotFound { .. })
            | Err(ResolveError::ConstructorNotFound { .. }) => Ok(None),
            Err(e @ ResolveError::PrivateInaccessible { .. })
            | Err(e @ ResolveError::PrivateSubmodule { .. })
            | Err(e @ ResolveError::QualifiedModuleUnknown { .. })
            | Err(e @ ResolveError::NoParentModule { .. })
            | Err(e @ ResolveError::Ambiguous { .. }) => Err(e),
        }
    }
}

/// Error returned by the resolution primitive and its typed wrappers.
///
/// Each variant carries enough context to produce a user-facing message
/// without further lookups: the name being resolved, the calling module (so
/// messages can say "from `<module>`"), and the source span. Grounded in
/// Principle 17 (module locality — resolution failures are scoped to the
/// calling module's import frontier) and Principle 2 (narrow interfaces —
/// one Result-shaped surface per resolution kind).
///
/// It lives here because the primitive it reports for has two consumers, the
/// binary and typecheck (Principle 15).
///
/// **Error-projection placement.** `ResolveError` projects to the types-owned
/// [`CranelispError`] here (the neutral session error). The
/// `From<ResolveError> for CheckError` projection lives in
/// `cranelisp-typecheck`, which owns its target. Both projections produce
/// the same message and location.
#[non_exhaustive]
#[derive(Debug, Clone)]
pub enum ResolveError {
    /// Several distinct terminal declarations remain viable for one use.
    Ambiguous {
        name: Symbol,
        from_module: ModuleFullPath,
        candidates: Vec<FQSymbol>,
        span: Span,
    },
    /// Trait name is not reachable from the calling module's import scope,
    /// nor anywhere on its chain-follow path.
    TraitNotFound {
        // FQTypeName exception 1 (display: echoes the as-written bare name for the diagnostic; lookup failed so no FQ exists)
        name: TraitName,
        from_module: ModuleFullPath,
        span: Span,
    },
    /// Type name is not reachable from the calling module's import scope.
    /// Includes the intrinsic short-names (`Int`/`Bool`/`Float`/`String`) —
    /// there is no hardcoded fallback; intrinsics are reached through the
    /// `primitives` module's import bindings like any other name.
    TypeNotFound {
        // FQTypeName exception 1 (display: echoes the as-written bare name for the diagnostic; lookup failed so no FQ exists)
        name: TypeName,
        from_module: ModuleFullPath,
        span: Span,
    },
    /// Constructor name is not reachable, OR is reachable but is not a
    /// constructor entry (e.g., a regular `Def` of the same name shadows it).
    ConstructorNotFound {
        name: Symbol,
        from_module: ModuleFullPath,
        span: Span,
    },
    /// FQ reference like `module/name` where `module` doesn't exist or
    /// isn't loaded. Distinct from `*NotFound` because the failure is at
    /// module-resolution, not name-resolution — the orchestrator promotes
    /// this to a `ResolutionGap` and loads the named module.
    QualifiedModuleUnknown {
        module: ModuleFullPath,
        name: Symbol,
        span: Span,
    },
    /// Name exists in `defining_module` but its visibility forbids access
    /// from `from_module`. Lets the user-facing message say "X is private
    /// to module Y" instead of "X not found".
    PrivateInaccessible {
        name: Symbol,
        defining_module: ModuleFullPath,
        from_module: ModuleFullPath,
        visibility_found: Visibility,
        span: Span,
    },
    /// The module named lies beneath a submodule an ancestor declares with
    /// `mod-`, and `from_module` is outside that ancestor's subtree
    /// (spec §8.2.3).
    PrivateSubmodule {
        /// The submodule declared `mod-`: the named module or an ancestor of it.
        module: ModuleFullPath,
        /// The module whose `mod-` declaration closes `module`.
        declared_in: ModuleFullPath,
        /// The accessing module.
        from_module: ModuleFullPath,
        /// The reference the refusal is attributed to.
        span: Span,
    },
    /// `super` written as a qualifier in a top-level module (spec §8.3.8).
    ///
    /// Apart from [`Self::QualifiedModuleUnknown`], which is the signal to
    /// load the named module: nothing is to be loaded here.
    NoParentModule {
        /// The top-level module the reference is read in.
        from_module: ModuleFullPath,
        /// The name written after `super/`.
        name: Symbol,
        span: Span,
    },
}

impl std::fmt::Display for ResolveError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message())
    }
}

impl std::error::Error for ResolveError {}

impl ResolveError {
    /// The source span the failure is attributed to.
    pub fn span(&self) -> Span {
        match self {
            ResolveError::Ambiguous { span, .. }
            | ResolveError::TraitNotFound { span, .. }
            | ResolveError::TypeNotFound { span, .. }
            | ResolveError::ConstructorNotFound { span, .. }
            | ResolveError::QualifiedModuleUnknown { span, .. }
            | ResolveError::PrivateInaccessible { span, .. }
            | ResolveError::PrivateSubmodule { span, .. }
            | ResolveError::NoParentModule { span, .. } => *span,
        }
    }

    /// The user-facing message. Shared by `Display` and the `CranelispError`
    /// projection so the two never drift.
    pub fn message(&self) -> String {
        match self {
            ResolveError::Ambiguous {
                name,
                from_module,
                candidates,
                ..
            } => format!(
                "ambiguous name `{name}` from module `{from_module}`; qualify one of: {}",
                candidates
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ResolveError::TraitNotFound {
                name, from_module, ..
            } => {
                format!("unknown trait `{name}` (from module `{from_module}`)")
            }
            ResolveError::TypeNotFound {
                name, from_module, ..
            } => {
                format!("unknown type `{name}` (from module `{from_module}`)")
            }
            ResolveError::ConstructorNotFound {
                name, from_module, ..
            } => {
                format!("unknown constructor `{name}` (from module `{from_module}`)")
            }
            ResolveError::QualifiedModuleUnknown { module, name, .. } => {
                format!("module `{module}` referenced by `{module}/{name}` is not loaded")
            }
            ResolveError::PrivateInaccessible {
                name,
                defining_module,
                from_module,
                ..
            } => {
                format!(
                    "`{name}` is private to module `{defining_module}`; not accessible from `{from_module}`"
                )
            }
            ResolveError::PrivateSubmodule {
                module,
                declared_in,
                from_module,
                ..
            } => format!(
                "module `{module}` is a private submodule of `{declared_in}` (declared with `mod-`); not accessible from `{from_module}`"
            ),
            ResolveError::NoParentModule {
                from_module, name, ..
            } => format!(
                "'super' in `super/{name}` used in top-level module '{from_module}' (no parent)"
            ),
        }
    }
}

/// Projection to the types-owned neutral session error. The typecheck-side
/// `From<ResolveError> for CheckError` is a thin re-projection of this form
/// (it lives in `cranelisp-typecheck` because `CheckError` is owned there).
impl From<ResolveError> for CranelispError {
    fn from(e: ResolveError) -> CranelispError {
        CranelispError::TypeError {
            message: e.message(),
            location: ErrorLocation::from_span(e.span()),
        }
    }
}

/// A successfully resolved terminal declaration and its canonical identity.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub struct Resolved<C: CodeStore = ()> {
    /// The terminal declaration binding.
    pub entry: Binding<C>,
    /// The one terminal storage identity for the declaration.
    pub canonical: FQSymbol,
    /// For a qualified spelling answered by another module's table, that
    /// module after alias substitution; otherwise `None`. It names the table
    /// that was probed, which may be a re-exporter rather than
    /// `canonical.module`. Provenance, not an identity.
    pub lookup_module: Option<ModuleFullPath>,
}

/// The single general resolution primitive: resolve `name` from
/// `current_module` against the table set, following imports/reexports,
/// applying §8.6.6 module-path aliases for qualified references, honouring
/// visibility, and chain-following per Principle 17.
///
/// **The view-vs-primitive split.** `first_hop` is the caller-supplied
/// [`View`] over the *current* module — `View::single(live)` for committed
/// search (int Pass-1 recognition), `View::union(staging, live)` for the
/// staging-aware search (typecheck Pass-2/3). The primitive consults
/// `first_hop` for current-module candidates. Terminal candidates in other
/// modules are read directly from `symbol_tables`; those modules are
/// dependencies, always already committed (Principle 17 + Decision 44), so no
/// staging view applies to them.
///
/// **Inputs are types-owned only.** `symbol_tables` and `module_aliases` are
/// both `cranelisp-types` collections; there is no `CheckState`, no
/// substitution, no inference. This is what keeps the primitive in the
/// data-only crate.
///
/// **Resolution algorithm** (per spec §8.6.6 + Principle 17 shapes 1–2):
///
/// 1. If `name` contains a `/` it is a **qualified** reference `mod/sym`:
///    apply the scoped keyed module-alias walk to `mod` (via `module_aliases`),
///    then answer `sym` from the alias-resolved module by the access rule,
///    [`exposed_terminals`]; the returned identity is each exposed terminal.
///    A missing target module yields [`ResolveError::QualifiedModuleUnknown`]
///    (the orchestrator promotes this to a load-and-retry gap). A qualifier
///    that names the current module names only what that module defines or
///    exports (§8.6.5 rule 1), a dotted member through such a parent included.
///    An import alone does not define the qualified name, and the current
///    module never yields a load gap.
/// 2. Otherwise it is an **unqualified short name**: union every candidate in
///    `first_hop` with every public candidate exposed by the implicit prelude.
///    Candidates naming the same canonical terminal are deduplicated.
/// 3. Current-module candidates retain local/private visibility; only public
///    prelude exposures participate in the implicit set.
///
/// Returns the terminal [`Resolved`] candidates on success. The typed projections on
/// [`ResolutionScope`] ([`ResolutionScope::resolve_macro_head`], the checker's
/// `resolve_trait`-shaped kind projections, etc.) layer kind-specific
/// success/error projection on top of this one walk (Principle 6 — one
/// general primitive + thin typed wrappers, not many bespoke walkers).
///
/// `span` is carried only for error attribution; it does not affect the walk.
///
/// **Private.** The public entry point is [`ResolutionScope::resolve`], whose
/// fallback is fixed at construction; no resolve without that decision is
/// public.
fn resolve_candidates_with_prelude<C, L>(
    symbol_tables: &SymbolTables<C, L>,
    module_aliases: &ModuleAliases,
    first_hop: &View<'_, C, L>,
    current_module: &ModuleFullPath,
    name: &str,
    prelude: Option<&ModuleFullPath>,
    span: Span,
) -> Result<Vec<Resolved<C>>, ResolveError>
where
    C: CodeStore,
    L: LinkerStore,
{
    if let Some((module_part, symbol_part)) = split_qualified(name) {
        return resolve_qualified_candidates(
            symbol_tables,
            module_aliases,
            first_hop,
            current_module,
            &module_part,
            &symbol_part,
            span,
        );
    }

    let mut candidates = match resolve_unqualified_candidates(
        symbol_tables,
        first_hop,
        current_module,
        name,
        false,
        span,
    ) {
        Ok(candidates) => candidates,
        Err(ResolveError::TraitNotFound { .. })
        | Err(ResolveError::TypeNotFound { .. })
        | Err(ResolveError::ConstructorNotFound { .. }) => Vec::new(),
        Err(error) => return Err(error),
    };

    if let Some(prelude) = prelude.filter(|prelude| *prelude != current_module)
        && let Some(table) = symbol_tables.get(prelude)
    {
        let view = View::single(&table);
        match resolve_unqualified_candidates(symbol_tables, &view, prelude, name, true, span) {
            Ok(prelude_candidates) => {
                for candidate in prelude_candidates {
                    if !candidates
                        .iter()
                        .any(|existing| existing.canonical == candidate.canonical)
                    {
                        candidates.push(candidate);
                    }
                }
            }
            Err(ResolveError::TraitNotFound { .. })
            | Err(ResolveError::TypeNotFound { .. })
            | Err(ResolveError::ConstructorNotFound { .. }) => {}
            Err(error) => return Err(error),
        }
    }

    if candidates.is_empty() {
        Err(not_found(name, current_module, span))
    } else {
        Ok(candidates)
    }
}

fn resolve_unqualified_candidates<C, L>(
    symbol_tables: &SymbolTables<C, L>,
    view: &View<'_, C, L>,
    exposure_module: &ModuleFullPath,
    name: &str,
    public_only: bool,
    span: Span,
) -> Result<Vec<Resolved<C>>, ResolveError>
where
    C: CodeStore,
    L: LinkerStore,
{
    let candidates = view.name_candidates(&Symbol::from(name));
    let mut resolved = Vec::with_capacity(candidates.len());
    for candidate in candidates {
        if public_only && candidate.visibility != Visibility::Public {
            continue;
        }
        if let Some(candidate) =
            resolve_candidate(symbol_tables, view, exposure_module, candidate.source, None)
        {
            resolved.push(candidate);
        }
    }
    if resolved.is_empty() {
        Err(not_found(name, exposure_module, span))
    } else {
        Ok(resolved)
    }
}

fn resolve_candidate<C, L>(
    symbol_tables: &SymbolTables<C, L>,
    view: &View<'_, C, L>,
    exposure_module: &ModuleFullPath,
    canonical: FQSymbol,
    lookup_module: Option<&ModuleFullPath>,
) -> Option<Resolved<C>>
where
    C: CodeStore,
    L: LinkerStore,
{
    let entry = if canonical.module == *exposure_module {
        view.lookup(&canonical.symbol).cloned()
    } else {
        symbol_tables
            .get(&canonical.module)
            .and_then(|table| table.get(canonical.symbol.as_ref()).cloned())
    }?;
    Some(Resolved {
        entry,
        canonical,
        lookup_module: lookup_module.cloned(),
    })
}

/// Resolve `module_part/symbol_part` after module-alias substitution.
///
/// Another module answers by the access rule, [`exposed_terminals`], asked
/// from `current_module`.
///
/// Own-module rule (§8.6.5 rule 1, §8.6.1): when the qualifier names
/// `current_module`, the staged-plus-live candidate set is read and answered
/// in order:
///
/// 1. the candidates whose terminal home is `current_module`, selected by home
///    rather than by storage key so an exposure such as `Some` → `Option.Some`
///    still resolves;
/// 2. otherwise the [`Visibility::Public`] exposures (exports), whose terminals
///    live elsewhere;
/// 3. otherwise, for a dotted `P.member`, the member `h/Q.member` of each
///    parent `h/Q` that steps 1 and 2 give for `P`, where `h` holds it
///    (§8.5.2), read through the staged view for the current module;
/// 4. otherwise a not-found miss, never [`ResolveError::QualifiedModuleUnknown`].
///
/// A private exposure (an import) never answers the qualified spelling; the
/// bare name still reaches it.
fn resolve_qualified_candidates<C, L>(
    symbol_tables: &SymbolTables<C, L>,
    module_aliases: &ModuleAliases,
    first_hop: &View<'_, C, L>,
    current_module: &ModuleFullPath,
    module_part: &ModuleFullPath,
    symbol_part: &str,
    span: Span,
) -> Result<Vec<Resolved<C>>, ResolveError>
where
    C: CodeStore,
    L: LinkerStore,
{
    let Some(module) = substitute_module_alias(module_aliases, current_module, module_part) else {
        return Err(ResolveError::NoParentModule {
            from_module: current_module.clone(),
            name: Symbol::from(symbol_part),
            span,
        });
    };
    if module == *current_module {
        let own_answer = |name: &Symbol| -> Vec<Resolved<C>> {
            let (own_home, exposures): (Vec<_>, Vec<_>) = first_hop
                .name_candidates(name)
                .into_iter()
                .partition(|candidate| candidate.source.module == *current_module);
            let resolve_all = |candidates: Vec<NameCandidate>| -> Vec<Resolved<C>> {
                candidates
                    .into_iter()
                    .filter_map(|candidate| {
                        resolve_candidate(
                            symbol_tables,
                            first_hop,
                            current_module,
                            candidate.source,
                            None,
                        )
                    })
                    .collect()
            };
            let own_home = resolve_all(own_home);
            if !own_home.is_empty() {
                return own_home;
            }
            resolve_all(
                exposures
                    .into_iter()
                    .filter(|candidate| candidate.visibility == Visibility::Public)
                    .collect(),
            )
        };
        let direct = own_answer(&Symbol::from(symbol_part));
        if !direct.is_empty() {
            return Ok(direct);
        }
        let members: Vec<Resolved<C>> = split_member(symbol_part)
            .map(|(parent, member)| {
                own_answer(&parent)
                    .into_iter()
                    .filter_map(|parent| {
                        let canonical = FQSymbol {
                            symbol: member_key(&parent.canonical.symbol, member),
                            module: parent.canonical.module,
                        };
                        resolve_candidate(symbol_tables, first_hop, current_module, canonical, None)
                    })
                    .collect()
            })
            .unwrap_or_default();
        return if members.is_empty() {
            Err(not_found(symbol_part, current_module, span))
        } else {
            Ok(members)
        };
    }

    let resolved: Vec<Resolved<C>> = exposed_terminals(
        symbol_tables,
        &module,
        &Symbol::from(symbol_part),
        current_module,
        span,
    )?
    .into_iter()
    .filter_map(|canonical| {
        resolve_candidate(
            symbol_tables,
            first_hop,
            current_module,
            canonical,
            Some(&module),
        )
    })
    .collect();
    if resolved.is_empty() {
        Err(not_found(symbol_part, &module, span))
    } else {
        Ok(resolved)
    }
}

/// The access rule (spec §8.2.3, §8.7.3): the terminals `module` exposes
/// under `name` to `accessor`, for a qualified reference, an `import` or an
/// `export` alike.
///
/// - The reach of `module` is checked first, by [`check_module_reachable`].
/// - A public exposure of `name` in `module` (a public definition or an
///   export) is exposed to every accessor; the terminal's own visibility and
///   home are not consulted again, so a re-exported private name is reached
///   through its exporter.
/// - A private definition of `module`, including a short member spelling of
///   one, is exposed to an accessor in `module`'s subtree.
/// - An import held by `module` is exposed to no accessor.
/// - When those expose nothing under a dotted `P.member`, the answer is the
///   member `h/Q.member` of each terminal `h/Q` they expose for `P`, where `h`
///   holds it (spec §8.5.2, §8.5.3).
///
/// `Ok` is never empty; terminals are deduplicated. The refusals:
///
/// - [`ResolveError::PrivateSubmodule`] from the reach check;
/// - [`ResolveError::QualifiedModuleUnknown`] when `module` has no table;
/// - [`ResolveError::PrivateInaccessible`] when `module` defines `name`
///   privately and `accessor` is outside its subtree;
/// - otherwise the not-found class. An import alone does not define `name`.
///
/// `module` is the path after module-alias substitution
/// ([`substitute_module_alias`]). The caller holds no guard on any table
/// across the call: it reads `module`'s table, the tables of `module`'s
/// ancestors outside `accessor`'s line, and the tables of the parents' homes
/// for a dotted member. `span` only attributes a refusal.
pub fn exposed_terminals<C: CodeStore, L: LinkerStore>(
    symbol_tables: &SymbolTables<C, L>,
    module: &ModuleFullPath,
    name: &Symbol,
    accessor: &ModuleFullPath,
    span: Span,
) -> Result<Vec<FQSymbol>, ResolveError> {
    check_module_reachable(symbol_tables, module, accessor, span)?;
    let candidates_of = |spelling: &Symbol| {
        symbol_tables
            .get(module)
            .map(|table| table.name_candidates(spelling))
    };
    let candidates = candidates_of(name).ok_or_else(|| ResolveError::QualifiedModuleUnknown {
        module: module.clone(),
        name: name.clone(),
        span,
    })?;
    let direct = DirectExposure::of(module, accessor, candidates);
    if !direct.terminals.is_empty() {
        return Ok(direct.terminals);
    }
    if let Some((parent, member)) = split_member(name) {
        let parents =
            DirectExposure::of(module, accessor, candidates_of(&parent).unwrap_or_default());
        let mut members = Vec::new();
        for parent in parents.terminals {
            let key = member_key(&parent.symbol, member);
            let held = symbol_tables
                .get(&parent.module)
                .is_some_and(|table| table.get(key.as_ref()).is_some());
            let terminal = FQSymbol {
                module: parent.module,
                symbol: key,
            };
            if held && !members.contains(&terminal) {
                members.push(terminal);
            }
        }
        if !members.is_empty() {
            return Ok(members);
        }
    }
    if direct.private_refused {
        Err(ResolveError::PrivateInaccessible {
            name: name.clone(),
            defining_module: module.clone(),
            from_module: accessor.clone(),
            visibility_found: Visibility::Private,
            span,
        })
    } else {
        Err(not_found(name, module, span))
    }
}

/// Whether `accessor` may reach `module` at all (spec §8.2.3): refused when an
/// ancestor of `module` whose subtree does not hold `accessor` declares the
/// next segment of `module`'s path with `mod-`. An ancestor whose subtree
/// holds `accessor` is not read; an ancestor with no table, or no declaration
/// of that segment, constrains nothing. `module` itself need not be loaded.
///
/// [`exposed_terminals`] applies this itself; a glob, which has no spelling to
/// ask about, calls it directly. The caller obligations are
/// [`exposed_terminals`]'.
pub fn check_module_reachable<C: CodeStore, L: LinkerStore>(
    symbol_tables: &SymbolTables<C, L>,
    module: &ModuleFullPath,
    accessor: &ModuleFullPath,
    span: Span,
) -> Result<(), ResolveError> {
    let path: &str = module.as_ref();
    for (end, _) in path.match_indices('.') {
        let ancestor = ModuleFullPath::from(&path[..end]);
        if accessor.is_in_subtree_of(&ancestor) {
            continue;
        }
        let segment = path[end + 1..].split('.').next().unwrap_or_default();
        let declared_private = symbol_tables.get(&ancestor).is_some_and(|table| {
            table
                .submodules
                .iter()
                .any(|decl| decl.name == segment && decl.visibility == Visibility::Private)
        });
        if declared_private {
            return Err(ResolveError::PrivateSubmodule {
                module: module_alias_key(&ancestor, segment),
                declared_in: ancestor,
                from_module: accessor.clone(),
                span,
            });
        }
    }
    Ok(())
}

/// What one module's own exposures of a spelling give an accessor, before the
/// dotted-member rule.
struct DirectExposure {
    /// Terminals exposed to the accessor, deduplicated, in candidate order.
    terminals: Vec<FQSymbol>,
    /// A private definition of the module was withheld from an accessor
    /// outside its subtree.
    private_refused: bool,
}

impl DirectExposure {
    fn of(
        module: &ModuleFullPath,
        accessor: &ModuleFullPath,
        candidates: Vec<NameCandidate>,
    ) -> Self {
        let mut exposure = DirectExposure {
            terminals: Vec::new(),
            private_refused: false,
        };
        for candidate in candidates {
            let exposed = match candidate.visibility {
                Visibility::Public => true,
                Visibility::Private if candidate.source.module == *module => {
                    let in_subtree = accessor.is_in_subtree_of(module);
                    exposure.private_refused |= !in_subtree;
                    in_subtree
                }
                Visibility::Private => false,
            };
            if exposed && !exposure.terminals.contains(&candidate.source) {
                exposure.terminals.push(candidate.source);
            }
        }
        exposure
    }
}

/// Split a dotted `Parent.member` spelling at its first `.`, both parts
/// non-empty, so a punctuation member such as `Num..` keeps its operator
/// (Principle 16).
fn split_member(name: &str) -> Option<(Symbol, &str)> {
    name.split_once('.')
        .filter(|(parent, member)| !parent.is_empty() && !member.is_empty())
        .map(|(parent, member)| (Symbol::from(parent), member))
}

// --- Internal helpers ---

/// A qualified name carries exactly one `/` separating a non-empty module
/// path from a non-empty symbol (trait-method symbols like `Display.show` use
/// `.`, never `/`). A name whose module part OR symbol part is empty — a bare
/// punctuation operator like `/` or `//`, or a leading/trailing `foo/` / `/bar`
/// — is NOT qualified; it is a literal bare name (Principle 16 — punctuation
/// symbols are not special). Returning `None` for those routes them to the
/// unqualified short-name path.
fn split_qualified(name: &str) -> Option<(ModuleFullPath, String)> {
    name.split_once('/')
        .filter(|(m, s)| !m.is_empty() && !s.is_empty())
        .map(|(m, s)| (ModuleFullPath::from(m), s.to_string()))
}

/// Mint the owner-scoped key used for one module-alias segment.
///
/// The one key mint for [`ModuleAliases`](crate::ModuleAliases): an import
/// alias or an export mount named `alias`, declared by `owner`, is stored and
/// probed under this key. [`substitute_module_alias`] is the reader; a
/// consumer that writes an alias mints its key here and keeps no copy of the
/// key grammar (Principle 7).
pub fn module_alias_key(owner: &ModuleFullPath, alias: &str) -> ModuleFullPath {
    if owner.as_ref().is_empty() {
        ModuleFullPath::from(alias)
    } else {
        ModuleFullPath::from(format!("{owner}.{alias}"))
    }
}

/// The module a written `module_path` names from `referring_module`: the one
/// reading of a written qualifier.
///
/// `None` when `module_path` is `super` and `referring_module` is a
/// top-level module: the path names no module (spec §8.3.8). A caller then
/// has no path in hand, so it cannot look up or load a module named `super`.
///
/// `module_path` is first read through [`ModuleReference::read`]:
///
/// - `super` in a module that has a parent answers the parent, with no alias
///   applied;
/// - any other path is walked through the aliases visible from
///   `referring_module`.
///
/// In the walk, the first segment is looked up in the referring module's
/// private namespace. Each later segment is looked up under the path resolved
/// so far and may only traverse a public mount, for every reader: a module's
/// own import alias is a first segment and has no claim on a later one, so
/// its full path followed by the alias's name is its child of that name
/// (spec §8.11.2.1). This is a keyed walk:
/// resolution never scans the alias map and therefore cannot accidentally
/// borrow another module's local alias by matching its textual suffix. A path
/// whose alias chain passes the depth limit is answered unchanged.
pub fn substitute_module_alias(
    module_aliases: &ModuleAliases,
    referring_module: &ModuleFullPath,
    module_path: &ModuleFullPath,
) -> Option<ModuleFullPath> {
    match ModuleReference::read(referring_module, module_path.as_ref())? {
        ModuleReference::Parent(parent) => Some(parent),
        ModuleReference::Path(path) => {
            Some(walk_module_aliases(module_aliases, referring_module, &path))
        }
    }
}

fn walk_module_aliases(
    module_aliases: &ModuleAliases,
    referring_module: &ModuleFullPath,
    module_path: &ModuleFullPath,
) -> ModuleFullPath {
    let original = module_path.clone();
    let mut segments = module_path.as_ref().split('.');
    let Some(first) = segments.next().filter(|segment| !segment.is_empty()) else {
        return original;
    };

    let leading_key = module_alias_key(referring_module, first);
    let (mut resolved, mut traversed) = match module_aliases.get(&leading_key) {
        Some(entry) => (entry.target.clone(), 1usize),
        None => (ModuleFullPath::from(first), 0usize),
    };

    for segment in segments {
        let key = module_alias_key(&resolved, segment);
        let target = module_aliases.get(&key).and_then(|entry| {
            (entry.visibility == Visibility::Public).then(|| entry.target.clone())
        });
        if let Some(target) = target {
            traversed += 1;
            if traversed > CHAIN_FOLLOW_DEPTH_LIMIT {
                return original;
            }
            resolved = target;
        } else {
            resolved = module_alias_key(&resolved, segment);
        }
    }
    resolved
}

/// The table key of the function that wraps an expression entered at the
/// prompt.
///
/// The compiler makes this function and finds it again by this key. The text
/// is a list to the reader, so no definition written in source has it
/// (language §1.4.9).
pub const EXPRESSION_WRAPPER: &str = "(expression)";

/// Mint the table key of clause `index` of the macro `macro_name`, for
/// example `(macro m 0)`.
///
/// The one mint of a clause's key: the binary names each built clause with it
/// and every reader recognises one through [`is_macro_clause_name`]. Like
/// [`EXPRESSION_WRAPPER`], the text is a list to the reader, so no definition
/// written in source has it.
pub fn macro_clause_name(macro_name: &str, index: usize) -> Symbol {
    Symbol::from(format!("(macro {macro_name} {index})"))
}

/// Whether `name` is a key [`macro_clause_name`] mints: true exactly for the
/// text that mint gives for some macro name and index.
pub fn is_macro_clause_name(name: &str) -> bool {
    name.strip_prefix("(macro ")
        .and_then(|rest| rest.strip_suffix(')'))
        .and_then(|rest| rest.rsplit_once(' '))
        .is_some_and(|(macro_name, index)| {
            !macro_name.is_empty()
                && index
                    .parse::<usize>()
                    .is_ok_and(|parsed| macro_clause_name(macro_name, parsed).as_ref() == name)
        })
}

/// Mint the canonical `Parent.member` symbol-table key for a type- or
/// trait-owned member.
///
/// The inverted member model (spec §8.5.2, `bounded-contexts.md` §7) stores a
/// type's members as real `Def` entries under a **dotted canonical key** in
/// the type's home module — `Box.v` for the field accessor and `Maybe.Some`
/// for a constructor — with the bare member name as a convenience exposure
/// that §8.6.5 makes ambiguous on a distinct-terminal collision. This function is
/// the ONE mint point for that key shape (Principle 7): registration
/// (`cranelisp-typecheck::adt`), the checker's canonical-key probes, and the
/// dotted-reference resolver all call it instead of hand-rolling
/// `format!("{}.{}", …)`, so the key grammar cannot drift per site.
///
/// The `.` separator is deliberate and distinct from the `/` module
/// separator: `mod/Type.member` splits at `/` into (module, `Type.member`)
/// via the qualified-name splitter, and the dotted remainder is then a member key in
/// the home module's table. Both arguments are `&str` so type names, trait
/// names and member symbols can dereference into the single mint.
pub fn member_key(parent_name: &str, member: &str) -> Symbol {
    Symbol::from(format!("{parent_name}.{member}").as_str())
}

/// Mint the synthetic `impl$FQType$FQTrait` storage key under which a trait
/// impl's **discovery shell** (`Decl::ImplShell`) is stored in the
/// trait's home module (Decision 45).
///
/// The ONE mint point for the `impl$` key grammar (the [`member_key`]
/// pattern; `design/arch/trait-impl-cache-carrier.md` §4):
/// fresh registration (`cranelisp-typecheck::traits::impl_check`), dispatch's
/// home probe (`traits::dispatch`), and cache-restore enrolment
/// (`crate::enrol_written_trait_impl`) all route here.
/// Injective by construction over canonical FQ inputs, which discharges the
/// safety-register R4 census obligation for the `impl$` family. Both halves
/// render as `module/Name`. A module path holds no `/`, and a type or trait
/// name holds neither `/` nor `$` (language §1.4.9: a definition's name is one
/// source can spell), so the text after `impl$` has exactly two
/// `/`: the first ends the type's module, the next `$` ends the type, and the
/// second `/` ends the trait's module. A module path may itself hold `$`
/// (an entry file `a$b.cl` is module `a$b`); the division does not need
/// otherwise.
pub fn trait_impl_key(impl_type: &crate::FQTypeName, trait_name: &crate::FQTraitName) -> Symbol {
    Symbol::from(format!("impl${impl_type}${trait_name}").as_str())
}

/// The projection **inverse of [`member_key`]** — the bare member name of a
/// (possibly `/`-qualified, possibly `.`-dotted) constructor / member
/// reference or storage key: `Maybe.Some` → `Some`, `macros/SCons` → `SCons`,
/// `m/Maybe.Some` → `Some`, bare `Some` → `Some`.
///
/// The ONE home for the terminal-segment grammar (Principle 7) shared by
/// every site that compares a *written form or storage key* against a *bare
/// display name* — typecheck's exhaustiveness covered-set normaliser
/// (`adt.rs`) and backend sparkability's ctor-exclusion comparison
/// (`sparkability.rs` against `collect_module_constructors`'s storage
/// keys). A per-site `rsplit` copy is how the two sides of that comparison
/// drift.
///
/// Mirrors `split_qualified`/`canonical_symbol`'s Principle-16 guards: a
/// segment is stripped only when BOTH sides of its separator are non-empty,
/// so bare punctuation operators (`/`, `//`, `.`, `->`) and empty-part shapes
/// (`foo.`, `.foo`) stay literal.
pub fn bare_member_name(name: &str) -> &str {
    let after_slash = name
        .rsplit_once('/')
        .filter(|(m, s)| !m.is_empty() && !s.is_empty())
        .map(|(_, s)| s)
        .unwrap_or(name);
    after_slash
        .rsplit_once('.')
        .filter(|(t, m)| !t.is_empty() && !m.is_empty())
        .map(|(_, m)| m)
        .unwrap_or(after_slash)
}

/// Generic not-found projection used before the kind is known. The typed
/// wrappers re-project to the kind-specific variant where they have the
/// expected kind in hand; the bare primitive uses `TypeNotFound`-shaped
/// messaging only as the neutral fallback (callers that care about the kind
/// use a wrapper).
fn not_found(name: &str, from_module: &ModuleFullPath, span: Span) -> ResolveError {
    ResolveError::TypeNotFound {
        name: TypeName::from(name),
        from_module: from_module.clone(),
        span,
    }
}

#[cfg(test)]
mod tests;
