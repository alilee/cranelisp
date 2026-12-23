//! The module cache's dependency record and the current-hash source that
//! validates it (`design/int/int.md` §7.6).
//!
//! A module's manifest entry records the source hash of every module in its
//! transitive dependency closure, as compiled against. Under-recording is the
//! silent failure — a stale artefact restores — so a record is written only
//! from fully settled session state, and never as an empty or partial
//! stand-in.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::path::{Path, PathBuf};

use cranelisp_types::{
    CallableTarget, CodeStore, ExportSpec, ImportSpec, Life, LinkerStore, ModDecl, ModuleFullPath,
    SymbolTable,
};

use crate::callee_edges::binding_callees;
use crate::code::SessionSymbolTable;
use crate::imports::{SpecResolver, names_load};
use crate::session_v4::SharedState;

const PRELUDE: &str = "prelude";
const PRIMITIVES: &str = "primitives";
const MACROS: &str = "macros";

/// The derivation key of every module in one module's transitive dependency
/// closure, keyed by module path (`design/int/int.md` §7.6.3). The module
/// itself is never a member.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct DependencyRecord(BTreeMap<ModuleFullPath, String>);

impl DependencyRecord {
    /// The record a manifest entry stores (`CachedModuleRef::dependency_hashes`).
    pub(crate) fn from_manifest(stored: &HashMap<String, String>) -> Self {
        DependencyRecord(
            stored
                .iter()
                .map(|(module, hash)| (ModuleFullPath::from(module.as_str()), hash.clone()))
                .collect(),
        )
    }

    pub(crate) fn into_manifest(self) -> HashMap<String, String> {
        self.0
            .into_iter()
            .map(|(module, hash)| (module.to_string(), hash))
            .collect()
    }

    pub(crate) fn members(&self) -> impl Iterator<Item = (&ModuleFullPath, &str)> {
        self.0.iter().map(|(module, hash)| (module, hash.as_str()))
    }
}

/// The slot assignments another module's object can embed: each codegen
/// target of a table and its GOT slot, excluding minted instances and the
/// synthetic `(expression)`, which no other module calls
/// (`design/int/int.md` §7.6.3). Retired
/// slots are not part of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AuthoredSlotLayout(BTreeMap<String, usize>);

impl AuthoredSlotLayout {
    pub(crate) fn of<C: CodeStore, L: LinkerStore>(table: &SymbolTable<C, L>) -> Self {
        let synthetic = cranelisp_types::EXPRESSION_WRAPPER;
        let mut ordinals: BTreeMap<String, usize> = BTreeMap::new();
        let mut layout = BTreeMap::new();
        for (target, arm) in table.codegen_targets() {
            let (owner, kind) = match &target {
                CallableTarget::Binding(owner) => (owner, "fn"),
                CallableTarget::OverloadArm { owner, .. } => (owner, "arm"),
                CallableTarget::MacroClause { owner, .. } => (owner, "clause"),
                _ => continue,
            };
            if owner.symbol.as_ref() == synthetic {
                continue;
            }
            let Life::Concrete {
                slot, minted_from, ..
            } = &arm.life
            else {
                continue;
            };
            if minted_from.is_some() {
                continue;
            }
            // Arm and clause ids are generation-local; their order within
            // the declaration is what a rebuild of the same text reproduces.
            let owner_key = format!("{kind} {owner}");
            let ordinal = ordinals.entry(owner_key.clone()).or_default();
            layout.insert(format!("{owner_key} #{ordinal}"), slot.index());
            *ordinal += 1;
        }
        AuthoredSlotLayout(layout)
    }

    /// The member's derivation key under this layout. Its form is private and
    /// never equals a bare source hash, so a record written before keys
    /// carried the layout is a miss.
    pub(crate) fn derivation_key(&self, source_hash: &str) -> String {
        let rendered = self
            .0
            .iter()
            .map(|(target, slot)| format!("{target}={slot}\n"))
            .collect::<String>();
        format!(
            "{source_hash}+slots:{}",
            cranelisp_backend::cache::manifest::hash_source(&rendered)
        )
    }
}

/// A module's direct dependency edges: every import or re-export that names
/// something (a name-less one reads nothing of its target, spec §8.3.7, so
/// it is no edge; `design/int/s130-src-defects.md` §18), the prelude
/// when the module's prelude-fallback bit is set, every callee module and
/// every lookup dependency. A child is an edge by these alone: its declaration
/// reads nothing of it (§29, *A dotted entry's parent*). Compiler-owned modules are excluded — the build
/// identity keys `primitives` and `macros`. The second set holds the
/// `platform.<name>` modules the table declares or calls, set aside before
/// that filter: a record keys each by its published interface
/// (`design/int/s130-src-defects.md` §7.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ModuleEdges(BTreeSet<ModuleFullPath>, BTreeSet<ModuleFullPath>);

impl ModuleEdges {
    /// The declared edges alone. Import and re-export targets are read by the
    /// module's spec resolver (`design/int/int.md` §6.9).
    fn of_declarations(
        module: &ModuleFullPath,
        imports: &[ImportSpec],
        exports: &[ExportSpec],
        children: &[ModDecl],
        prelude_fallback: bool,
    ) -> Self {
        let declared = SpecResolver::of(children, imports, exports);
        let targets = imports
            .iter()
            .filter(|spec| names_load(&spec.names))
            .map(|spec| declared.resolve_import(spec).module().clone())
            .chain(
                exports
                    .iter()
                    .filter(|spec| names_load(&spec.names))
                    .map(|spec| declared.resolve_export(spec).module().clone()),
            )
            .chain(prelude_fallback.then(|| ModuleFullPath::from(PRELUDE)));
        let (platforms, targets): (BTreeSet<_>, BTreeSet<_>) = targets.partition(is_platform);
        ModuleEdges(
            targets
                .into_iter()
                .filter(|target| is_edge(module, target))
                .collect(),
            platforms,
        )
    }

    pub(crate) fn of_table(
        module: &ModuleFullPath,
        table: &SessionSymbolTable,
        prelude_fallback: bool,
    ) -> Self {
        Self::of_declarations(
            module,
            &table.imports,
            &table.exports,
            &table.submodules,
            prelude_fallback,
        )
        .with_recorded_edges(module, table)
    }

    fn with_recorded_edges(mut self, module: &ModuleFullPath, table: &SessionSymbolTable) -> Self {
        self.0.extend(recorded_edges(module, table));
        self.1.extend(
            table
                .platforms
                .iter()
                .map(|spec| crate::platform::platform_module_path(&spec.name))
                .chain(
                    every_callee_module(table)
                        .filter(|target| is_platform(target))
                        .cloned(),
                ),
        );
        let ancestors: Vec<ModuleFullPath> = table
            .lookup_dependencies()
            .flat_map(|asked| derived_ancestors(module, asked))
            .collect();
        self.0.extend(ancestors);
        self
    }
}

/// The proper ancestors of `asked`, the module a lookup dependency or failure
/// dependency of `reader` names, when `asked` is itself an edge; other than
/// `reader` itself and filtered as every other edge is (`design/int/s127-module-load-drive.md` §5). Each is an
/// input to `reader`'s acceptance: it decides whether `asked` is a module at
/// all, and one outside `reader`'s line decides its reach (spec §8.1.1,
/// §8.2.3). They are a function of the path, so nothing stores them.
///
/// Reload selection and the cache closure read them. Reload order, the
/// publication cycle check and the completion graph must not: an ancestor is
/// no dependency (spec §8.10.1), and an edge to one would make an acyclic
/// program circular.
pub(crate) fn derived_ancestors(
    reader: &ModuleFullPath,
    asked: &ModuleFullPath,
) -> impl Iterator<Item = ModuleFullPath> {
    let path: &str = if is_edge(reader, asked) {
        asked.as_ref()
    } else {
        ""
    };
    path.match_indices('.')
        .map(|(end, _)| ModuleFullPath::from(&path[..end]))
        .filter(|ancestor| is_edge(reader, ancestor))
        .collect::<Vec<_>>()
        .into_iter()
}

/// The edges `table` records from its compile: callee modules and lookup
/// dependencies (§7.6.1, §7.6.2), filtered like every other edge. Generic
/// over the code store so a decoded table can be read before it is installed.
pub(crate) fn recorded_edges<C: CodeStore, L: LinkerStore>(
    module: &ModuleFullPath,
    table: &SymbolTable<C, L>,
) -> BTreeSet<ModuleFullPath> {
    let mut edges = callee_modules(module, table);
    edges.extend(
        table
            .lookup_dependencies()
            .filter(|target| is_edge(module, target))
            .cloned(),
    );
    edges
}

/// The module each `import` and `export` of `table` loads, resolved by the
/// table's own spec resolver (`design/int/int.md` §6.9). A name-less spec loads
/// nothing (spec §8.3.7, §8.4.0); `names_load` is that rule's one source.
fn loading_spec_targets<C: CodeStore, L: LinkerStore>(
    table: &SymbolTable<C, L>,
) -> Vec<ModuleFullPath> {
    let declared = SpecResolver::of(&table.submodules, &table.imports, &table.exports);
    let imports = table
        .imports
        .iter()
        .filter(|spec| names_load(&spec.names))
        .map(|spec| declared.resolve_import(spec).module().clone());
    let exports = table
        .exports
        .iter()
        .filter(|spec| names_load(&spec.names))
        .map(|spec| declared.resolve_export(spec).module().clone());
    imports.chain(exports).collect()
}

/// Whether a module's prelude edge exists: its fallback bit is on and the
/// session holds a prelude table, the record's prelude rule (§7.6, *Prelude
/// edge*).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PreludeEdge {
    Present,
    Absent,
}

impl PreludeEdge {
    pub(crate) fn of(
        prelude_fallback: bool,
        tables: &dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
    ) -> Self {
        if prelude_fallback && tables.contains_key(&ModuleFullPath::from(PRELUDE)) {
            PreludeEdge::Present
        } else {
            PreludeEdge::Absent
        }
    }
}

/// A module's reference edges: the modules its image makes a load
/// (`design/int/int.md` §7.6.4). They are each `import` and `export` that
/// loads, resolved through its declared children; every callee module,
/// compiler-owned and platform modules included; and the prelude when
/// `prelude` is present. Never the module itself; a `mod` declaration alone
/// adds no edge. Generic over the code store so a decoded table and a session
/// table answer alike.
pub(crate) fn reference_edges<C: CodeStore, L: LinkerStore>(
    module: &ModuleFullPath,
    table: &SymbolTable<C, L>,
    prelude: PreludeEdge,
) -> BTreeSet<ModuleFullPath> {
    let mut edges: BTreeSet<ModuleFullPath> = loading_spec_targets(table).into_iter().collect();
    edges.extend(every_callee_module(table).cloned());
    if prelude == PreludeEdge::Present {
        edges.insert(ModuleFullPath::from(PRELUDE));
    }
    edges.remove(module);
    edges
}

/// A covered-set derivation's result (`design/int/int.md` §7.6.4), or the
/// member that keeps it from being settled.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Covered<T> {
    Covered(T),
    /// The first member, in walk order, that has not yet published a
    /// generation. A set read through it would depend on scheduling.
    Unpublished(ModuleFullPath),
}

/// The modules a trace form in a root module covers besides the root.
pub(crate) type CoveredSet = Covered<BTreeSet<ModuleFullPath>>;

/// A codegen batch's targets, each paired with the covered set of its module
/// of origin (`design/int/int.md` §7.6.4, *The form's home*).
///
/// A target's module of origin is its arm's template module, and the batch's
/// module for an authored arm. One set is held per module of origin, the
/// batch's module always among them, and each set lists its own module of
/// origin, because the backend adds none (row B10-C2).
#[derive(Debug)]
pub(crate) struct CoveredBatch {
    targets: Vec<CallableTarget>,
    /// Parallel to `targets`; every entry is a key of `sets`.
    origins: Vec<ModuleFullPath>,
    sets: BTreeMap<ModuleFullPath, BTreeSet<ModuleFullPath>>,
    /// Some set reached the prelude while it had not published and read it
    /// as it stands, without its edges (`design/int/s125-binary-clean.md`
    /// §6.2).
    read_an_unpublished_prelude: bool,
}

impl CoveredBatch {
    /// Derive one covered set per module of origin among `targets` from
    /// `tables`, each by [`covered_set`] with the same prelude rule and
    /// published predicate. `root`'s table answers each target's origin.
    pub(crate) fn derive(
        root: &ModuleFullPath,
        targets: Vec<CallableTarget>,
        tables: &dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
        prelude_fallback: &cranelisp_typecheck::PreludeFallback,
        unpublished_prelude: UnpublishedPrelude,
        published: impl Fn(&ModuleFullPath) -> bool,
    ) -> Covered<Self> {
        let origins: Vec<ModuleFullPath> = {
            let table = tables.get(root);
            targets
                .iter()
                .map(|target| {
                    table
                        .as_deref()
                        .and_then(|table| table.callable_target(target))
                        .and_then(|arm| arm.template_module())
                        .unwrap_or(root)
                        .clone()
                })
                .collect()
        };
        let mut sets = BTreeMap::new();
        for origin in std::iter::once(root).chain(&origins) {
            if sets.contains_key(origin) {
                continue;
            }
            let mut set = match covered_set(
                origin,
                tables,
                prelude_fallback,
                unpublished_prelude,
                &published,
            ) {
                Covered::Covered(set) => set,
                Covered::Unpublished(member) => return Covered::Unpublished(member),
            };
            set.insert(origin.clone());
            sets.insert(origin.clone(), set);
        }
        let prelude = ModuleFullPath::from(PRELUDE);
        let read_an_unpublished_prelude = unpublished_prelude == UnpublishedPrelude::ReadAsItStands
            && sets.values().any(|set| set.contains(&prelude))
            && !(tables.contains_key(&prelude) && published(&prelude));
        Covered::Covered(CoveredBatch {
            targets,
            origins,
            sets,
            read_an_unpublished_prelude,
        })
    }

    /// Whether some set read an unpublished prelude as it stands.
    pub(crate) fn read_an_unpublished_prelude(&self) -> bool {
        self.read_an_unpublished_prelude
    }

    pub(crate) fn targets(&self) -> &[CallableTarget] {
        &self.targets
    }

    /// Each target paired with the covered set of its module of origin.
    pub(crate) fn codegen_targets(&self) -> Vec<cranelisp_backend::CodegenTarget<'_>> {
        self.pairs()
            .map(|(target, set)| cranelisp_backend::CodegenTarget::new(target, set))
            .collect()
    }

    fn pairs(&self) -> impl Iterator<Item = (&CallableTarget, &BTreeSet<ModuleFullPath>)> {
        self.targets
            .iter()
            .zip(&self.origins)
            .map(|(target, origin)| {
                let Some(set) = self.sets.get(origin) else {
                    unreachable!("invariant: every module of origin has a derived covered set")
                };
                (target, set)
            })
    }

    /// The pairs [`Self::codegen_targets`] builds.
    #[cfg(test)]
    pub(crate) fn paired(&self) -> Vec<(&CallableTarget, &BTreeSet<ModuleFullPath>)> {
        self.pairs().collect()
    }

    /// The covered set derived for `origin`, if it is a module of origin.
    #[cfg(test)]
    pub(crate) fn set_of(&self, origin: &ModuleFullPath) -> Option<&BTreeSet<ModuleFullPath>> {
        self.sets.get(origin)
    }

    /// The modules of origin with a derived set.
    #[cfg(test)]
    pub(crate) fn origins(&self) -> impl Iterator<Item = &ModuleFullPath> {
        self.sets.keys()
    }

    /// Mark the batch as one planned over an unpublished prelude.
    #[cfg(test)]
    pub(crate) fn mark_read_an_unpublished_prelude(&mut self) {
        self.read_an_unpublished_prelude = true;
    }

    #[cfg(test)]
    pub(crate) fn set_of_mut(
        &mut self,
        origin: &ModuleFullPath,
    ) -> Option<&mut BTreeSet<ModuleFullPath>> {
        self.sets.get_mut(origin)
    }
}

/// How a covered-set walk treats a prelude that has not published
/// (`design/int/int.md` §7.6.4, *The object pass waits*).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnpublishedPrelude {
    /// Covered as it stands, its edges not followed. Commit planning cannot
    /// wait on the prelude: `prelude → parent → child → prelude` would
    /// deadlock.
    ReadAsItStands,
    /// Answered like any other unpublished member. The object pass is off
    /// every publication path, so it can wait.
    Answer,
}

/// The covered set of `root` in `tables`: the transitive closure of reference
/// edges from `root`, each member's edges read from its own table, plus
/// `primitives`, less `root` and `macros` (`design/int/int.md` §7.6.4).
///
/// A member is unpublished when it has no table or `published` denies it; the
/// walk answers the first such member. A compiler-owned module, which no load
/// publishes, is never answered; the caller chooses, by `unpublished_prelude`,
/// whether an unpublished prelude is.
pub(crate) fn covered_set(
    root: &ModuleFullPath,
    tables: &dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    unpublished_prelude: UnpublishedPrelude,
    published: impl Fn(&ModuleFullPath) -> bool,
) -> CoveredSet {
    let prelude = ModuleFullPath::from(PRELUDE);
    let answers = |member: &ModuleFullPath| {
        !is_compiler_owned(member)
            && (*member != prelude || unpublished_prelude == UnpublishedPrelude::Answer)
    };
    let prelude_table = tables.contains_key(&prelude);
    let mut covered = BTreeSet::new();
    let mut seen = BTreeSet::from([root.clone(), ModuleFullPath::from(MACROS)]);
    let mut walk = VecDeque::from([root.clone()]);
    while let Some(member) = walk.pop_front() {
        if member != *root {
            let settled = tables.contains_key(&member) && published(&member);
            if !settled && answers(&member) {
                return CoveredSet::Unpublished(member);
            }
            covered.insert(member.clone());
            if !settled && member == prelude {
                continue;
            }
        }
        let fallback = prelude_fallback.get(&member).is_some_and(|bit| *bit);
        let prelude_edge = if fallback && prelude_table {
            PreludeEdge::Present
        } else {
            PreludeEdge::Absent
        };
        let Some(edges) = tables
            .get(&member)
            .map(|table| reference_edges(&member, &table, prelude_edge))
        else {
            continue;
        };
        for edge in edges {
            let edge = through_mounts(tables, edge);
            if seen.insert(edge.clone()) {
                walk.push_back(edge);
            }
        }
    }
    covered.insert(ModuleFullPath::from(PRIMITIVES));
    CoveredSet::Covered(covered)
}

/// The module a spec's path names: the path itself when it has a table, else
/// the module an export mount places there (spec §8.4.4). The longest prefix
/// with a table is the owner; its export whose alias is the next segment
/// names the target, resolved through the owner's declared children, and the
/// rest of the path follows from there. A path no mount reaches is returned
/// unchanged, so the walk answers it as an absent member.
fn through_mounts(
    tables: &dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
    path: ModuleFullPath,
) -> ModuleFullPath {
    let mut current = path.clone();
    for _ in 0..cranelisp_types::CHAIN_FOLLOW_DEPTH_LIMIT {
        if tables.contains_key(&current) {
            return current;
        }
        let segments: Vec<&str> = current.as_ref().split('.').collect();
        let mounted = (1..segments.len()).rev().find_map(|owned| {
            let owner = ModuleFullPath::from(segments[..owned].join(".").as_str());
            let table = tables.get(&owner)?;
            let declared = SpecResolver::of(&table.submodules, &table.imports, &table.exports);
            let target = table
                .exports
                .iter()
                .find(|spec| {
                    spec.alias
                        .as_ref()
                        .is_some_and(|a| a.as_ref() == segments[owned])
                })
                .map(|spec| declared.resolve_export(spec).module().clone())?;
            let rest = &segments[owned + 1..];
            Some(if rest.is_empty() {
                target
            } else {
                ModuleFullPath::from(format!("{target}.{}", rest.join(".")).as_str())
            })
        });
        match mounted {
            Some(next) => current = next,
            None => return path,
        }
    }
    path
}

/// A module's reload edges as `table` records them: each `import` and `export`
/// that loads, resolved through its declared children; `prelude` when
/// `prelude_fallback` holds; and its callee modules and lookup dependencies. A
/// name-less import or export loads nothing (spec §8.3.7, §8.4.0) and is no
/// edge; a use through it is recorded as a callee or lookup dependency. Declared
/// children are not reload edges: a `mod` declaration compiles no reference
/// into the child. Reload selection and order and the publication cycle check
/// read this one predicate, each supplying the fallback bit of the generation
/// it reads (`design/int/repl-lifecycle.md` §1.2, `design/int/int.md` §6.12).
pub(crate) fn reload_edges(
    module: &ModuleFullPath,
    table: &SessionSymbolTable,
    prelude_fallback: bool,
) -> BTreeSet<ModuleFullPath> {
    let mut edges: BTreeSet<ModuleFullPath> = loading_spec_targets(table).into_iter().collect();
    if prelude_fallback {
        edges.insert(ModuleFullPath::from(PRELUDE));
    }
    edges.extend(recorded_edges(module, table));
    edges.remove(module);
    edges
}

/// The module of every callee recorded on `table`'s callables, overload arms
/// and macro clauses (§7.6.1), other than `module` itself and compiler-owned
/// modules. Generic over the code store so a decoded table can be read before
/// it is installed.
pub(crate) fn callee_modules<C: CodeStore, L: LinkerStore>(
    module: &ModuleFullPath,
    table: &SymbolTable<C, L>,
) -> BTreeSet<ModuleFullPath> {
    every_callee_module(table)
        .filter(|target| is_edge(module, target))
        .cloned()
        .collect()
}

fn every_callee_module<C: CodeStore, L: LinkerStore>(
    table: &SymbolTable<C, L>,
) -> impl Iterator<Item = &ModuleFullPath> {
    table
        .all_symbols()
        .flat_map(|(_, binding)| binding_callees(binding))
        .map(|callee| &callee.module)
}

fn is_edge(module: &ModuleFullPath, target: &ModuleFullPath) -> bool {
    target != module && !is_compiler_owned(target)
}

fn is_platform(module: &ModuleFullPath) -> bool {
    module.as_ref().starts_with("platform.")
}

pub(crate) fn is_compiler_owned(module: &ModuleFullPath) -> bool {
    let path: &str = module.as_ref();
    path == PRIMITIVES || path == MACROS || path.starts_with("platform.")
}

/// Whether a record could be built from settled session state.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum RecordOutcome {
    Settled(DependencyRecord),
    /// `member` is not loaded, not yet typechecked, or has no stashed hash.
    /// No entry is written until the record settles.
    Unsettled {
        member: ModuleFullPath,
    },
}

/// Build `module`'s record from the versions this session loaded (Principle
/// 26): a restored member contributes itself and its own validated record
/// without its table's edges being walked; a fresh member contributes the
/// edges of its typechecked table. Each walked member is keyed by its stashed
/// source hash and the authored slot layout of its live table now; an
/// inherited member keeps the key its restored record holds.
///
/// A prelude edge whose table the session never loaded is dropped: no prelude
/// file resolved, so the fallback had no table to consult.
pub(crate) fn build_dependency_record(
    shared: &SharedState,
    module: &ModuleFullPath,
    edges: ModuleEdges,
) -> RecordOutcome {
    let prelude = ModuleFullPath::from(PRELUDE);
    let mut walked: BTreeMap<ModuleFullPath, String> = BTreeMap::new();
    let mut inherited: BTreeMap<ModuleFullPath, String> = BTreeMap::new();
    let mut pending: Vec<ModuleFullPath> = edges.0.into_iter().collect();
    if let Err(member) = record_platforms(shared, module, edges.1, &mut walked, &mut pending) {
        return RecordOutcome::Unsettled { member };
    }

    while let Some(member) = pending.pop() {
        if member == *module || walked.contains_key(&member) {
            continue;
        }
        if member == prelude && !shared.symbol_tables.contains_key(&prelude) {
            continue;
        }
        match shared.cache.loaded_source(&member) {
            Some(LoadedSource::Restored {
                source_hash,
                record,
            }) => {
                let Some(table) = shared.symbol_tables.get(&member) else {
                    return RecordOutcome::Unsettled { member };
                };
                let key = AuthoredSlotLayout::of(&table).derivation_key(&source_hash);
                drop(table);
                for (inner, hash) in record.0 {
                    inherited.entry(inner).or_insert(hash);
                }
                walked.insert(member, key);
            }
            Some(LoadedSource::Fresh { source_hash }) => {
                let typechecked = shared
                    .scheduler
                    .module_pool(&member)
                    .is_some_and(|pool| pool.is_terminal_typecheck());
                let Some(table) = shared.symbol_tables.get(&member).filter(|_| typechecked) else {
                    return RecordOutcome::Unsettled { member };
                };
                let fallback = shared.prelude_fallback.get(&member).is_some_and(|bit| *bit);
                let ModuleEdges(edges, platforms) =
                    ModuleEdges::of_table(&member, &table, fallback);
                pending.extend(edges);
                if let Err(platform) =
                    record_platforms(shared, &member, platforms, &mut walked, &mut pending)
                {
                    return RecordOutcome::Unsettled { member: platform };
                }
                let key = AuthoredSlotLayout::of(&table).derivation_key(&source_hash);
                drop(table);
                walked.insert(member, key);
            }
            None => return RecordOutcome::Unsettled { member },
        }
    }

    // A member reached through a walked edge keeps the hash this session
    // loaded; a restored member's record fills in the rest.
    inherited.remove(module);
    inherited.extend(walked);
    RecordOutcome::Settled(DependencyRecord(inherited))
}

/// Key each platform `module` reaches by the interface the session published
/// for it, and queue its signature modules as members. A platform with no
/// published interface leaves the record unsettled: answered as `Err`.
fn record_platforms(
    shared: &SharedState,
    module: &ModuleFullPath,
    platforms: BTreeSet<ModuleFullPath>,
    walked: &mut BTreeMap<ModuleFullPath, String>,
    pending: &mut Vec<ModuleFullPath>,
) -> Result<(), ModuleFullPath> {
    for platform in platforms {
        let Some(interface) = shared.platform_interfaces.get(&platform) else {
            return Err(platform);
        };
        pending.extend(
            interface
                .signature_modules()
                .iter()
                .filter(|target| is_edge(module, target))
                .cloned(),
        );
        walked.insert(platform, interface.key().to_string());
    }
    Ok(())
}

/// A manifest entry whose record was unsettled when its module was written.
#[derive(Debug, Clone)]
pub(crate) struct DeferredEntry {
    pub(crate) module: ModuleFullPath,
    /// The object generation of the pass that wrote the entry.
    pub(crate) generation: u64,
    pub(crate) source_hash: String,
    pub(crate) edges: ModuleEdges,
}

/// Write `module`'s manifest entry if its record settles. Otherwise defer it
/// to [`record_deferred_entries`]; an entry still unsettled when the session
/// ends is never written, so the next session rebuilds `module`. Every cache
/// writer goes through here.
pub(crate) fn record_manifest_entry(
    shared: &SharedState,
    module: &ModuleFullPath,
    generation: u64,
    source_hash: String,
    edges: ModuleEdges,
) {
    match build_dependency_record(shared, module, edges.clone()) {
        RecordOutcome::Settled(record) => {
            shared
                .cache
                .record_compiled(module, generation, source_hash, record)
        }
        RecordOutcome::Unsettled { member } => {
            if std::env::var("CRANELISP_MODULE_TRACE").is_ok() {
                eprintln!("module-trace: manifest entry for {module} deferred: {member} unsettled");
            }
            shared.cache.defer_entry(DeferredEntry {
                module: module.clone(),
                generation,
                source_hash,
                edges,
            });
        }
    }
}

/// Retry the entries deferred because a member was still settling — a declared
/// child that imports its parent is written while the parent still waits on
/// it. Runs before the manifest flush, once object codegen has drained.
pub(crate) fn record_deferred_entries(shared: &SharedState) {
    for entry in shared.cache.take_deferred_entries() {
        record_manifest_entry(
            shared,
            &entry.module,
            entry.generation,
            entry.source_hash,
            entry.edges,
        );
    }
}

/// How the session holds a loaded module's source, for the record builder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum LoadedSource {
    Fresh {
        source_hash: String,
    },
    /// Restored from the cache under `record`, which validated against the
    /// current sources when it was restored.
    Restored {
        source_hash: String,
        record: DependencyRecord,
    },
}

impl LoadedSource {
    pub(crate) fn source_hash(&self) -> &str {
        match self {
            LoadedSource::Fresh { source_hash } | LoadedSource::Restored { source_hash, .. } => {
                source_hash
            }
        }
    }
}

/// The current sources and stored files a validity query reads: each
/// module's file, resolved exactly as the loading handlers resolve it, the
/// session's live tables and the stored `.meta` decodes.
pub(crate) struct ModuleSources<'a> {
    project_root: &'a Path,
    lib_dirs: &'a [PathBuf],
    tables: &'a dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
    cache: &'a crate::cache::ObjectCache,
    platforms: &'a crate::platform::PlatformInterfaces,
}

impl<'a> ModuleSources<'a> {
    /// `tables` is read one member at a time under a read guard; the caller
    /// must hold no mutable guard on it.
    pub(crate) fn new(
        project_root: &'a Path,
        lib_dirs: &'a [PathBuf],
        tables: &'a dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
        cache: &'a crate::cache::ObjectCache,
        platforms: &'a crate::platform::PlatformInterfaces,
    ) -> Self {
        ModuleSources {
            project_root,
            lib_dirs,
            tables,
            cache,
            platforms,
        }
    }

    /// The hash of the file `module` would load from now; `None` when it
    /// cannot be resolved or read.
    fn plain_hash(&self, module: &ModuleFullPath) -> Option<String> {
        let file = if module.as_ref() == PRELUDE {
            crate::session_setup::resolve_prelude(self.project_root, self.lib_dirs)
        } else {
            crate::pipeline::resolve_module_file(module, self.project_root, self.lib_dirs)
        }?;
        let source = std::fs::read_to_string(file).ok()?;
        Some(cranelisp_backend::cache::manifest::hash_source(&source))
    }

    /// The layout of `module`'s live table: a terminal or restored
    /// table, or a fresh build's incomplete one, which matches
    /// nothing.
    fn live_layout(&self, module: &ModuleFullPath) -> Option<AuthoredSlotLayout> {
        self.tables
            .get(module)
            .map(|table| AuthoredSlotLayout::of(&table))
    }
}

/// A module's restore verdict within one query (`design/int/int.md` §7.6.5).
/// A restoring module carries its current key under its stored layout.
enum Verdict {
    /// Being decided; met again, the module counts as restoring, so mutual
    /// imports terminate.
    InProgress {
        stored_key: String,
    },
    Restores {
        stored_key: String,
    },
    DoesNotRestore,
}

/// One validity query: the current-key source every validity reader goes
/// through (`design/int/int.md` §7.6.3), and the restore verdict a member's
/// stored layout depends on (§7.6.5). It reads the manifest its caller
/// already holds, never the cache state, and computes each module's verdict,
/// plain hash and live-table key once. It has no session effect.
pub(crate) struct ValidityQuery<'q, 'a> {
    manifest: &'q cranelisp_backend::cache::manifest::CacheManifest,
    sources: &'q ModuleSources<'a>,
    plain_hashes: HashMap<ModuleFullPath, Option<String>>,
    verdicts: HashMap<ModuleFullPath, Verdict>,
    live_keys: HashMap<ModuleFullPath, String>,
}

impl<'q, 'a> ValidityQuery<'q, 'a> {
    pub(crate) fn new(
        manifest: &'q cranelisp_backend::cache::manifest::CacheManifest,
        sources: &'q ModuleSources<'a>,
    ) -> Self {
        ValidityQuery {
            manifest,
            sources,
            plain_hashes: HashMap::new(),
            verdicts: HashMap::new(),
            live_keys: HashMap::new(),
        }
    }

    /// `module`'s validated record when its manifest entry matches: the
    /// global keys, `current_source_hash`, and the current key of exactly
    /// the members its entry records. A member with no current key is a
    /// miss.
    pub(crate) fn validate_entry(
        &mut self,
        module: &ModuleFullPath,
        current_source_hash: &str,
    ) -> Option<DependencyRecord> {
        let manifest = self.manifest;
        let entry = manifest.get_module(module)?;
        let record = DependencyRecord::from_manifest(&entry.dependency_hashes);
        let mut current = HashMap::new();
        for (member, _) in record.members() {
            current.insert(member.clone(), self.current_key(member)?);
        }
        match cranelisp_backend::cache::manifest::check_manifest(
            manifest,
            module,
            current_source_hash,
            &current,
        ) {
            Ok(true) => Some(record),
            Ok(false) | Err(_) => None,
        }
    }

    /// `module`'s validated record when `try_cache_hit_load` would restore
    /// it from the stored files: its stored `.meta` passes the restore gates
    /// and its entry validates.
    pub(crate) fn restore_verdict(
        &mut self,
        module: &ModuleFullPath,
        current_source_hash: &str,
    ) -> Option<DependencyRecord> {
        // The decode map's guard is released before the entry's members are
        // decided.
        let Some(layout) = self.sources.cache.restorable_layout(module) else {
            self.verdicts
                .insert(module.clone(), Verdict::DoesNotRestore);
            return None;
        };
        let stored_key = layout.derivation_key(current_source_hash);
        self.verdicts.insert(
            module.clone(),
            Verdict::InProgress {
                stored_key: stored_key.clone(),
            },
        );
        let record = self.validate_entry(module, current_source_hash);
        let verdict = match record {
            Some(_) => Verdict::Restores { stored_key },
            None => Verdict::DoesNotRestore,
        };
        self.verdicts.insert(module.clone(), verdict);
        record
    }

    /// `member`'s current derivation key: its file's plain hash and the
    /// layout of the version the session would link an importer against —
    /// its live table's when the session holds one (§7.6.3 rule 1),
    /// otherwise its stored layout's when it restores (rule 2). `None` is a
    /// miss.
    pub(crate) fn current_key(&mut self, member: &ModuleFullPath) -> Option<String> {
        // A platform the session holds answers from its published interface,
        // before any file resolution (`design/int/s130-src-defects.md` §7.1).
        if let Some(interface) = self.sources.platforms.get(member) {
            return Some(interface.key().to_string());
        }
        let hash = self.plain_hash(member)?;
        if let Some(key) = self.live_key(member, &hash) {
            return Some(key);
        }
        if !self.verdicts.contains_key(member) {
            self.restore_verdict(member, &hash);
        }
        match self.verdicts.get(member) {
            Some(Verdict::InProgress { stored_key } | Verdict::Restores { stored_key }) => {
                Some(stored_key.clone())
            }
            Some(Verdict::DoesNotRestore) | None => None,
        }
    }

    fn live_key(&mut self, member: &ModuleFullPath, hash: &str) -> Option<String> {
        if let Some(key) = self.live_keys.get(member) {
            return Some(key.clone());
        }
        let key = self.sources.live_layout(member)?.derivation_key(hash);
        self.live_keys.insert(member.clone(), key.clone());
        Some(key)
    }

    fn plain_hash(&mut self, module: &ModuleFullPath) -> Option<String> {
        if let Some(hash) = self.plain_hashes.get(module) {
            return hash.clone();
        }
        let hash = self.sources.plain_hash(module);
        self.plain_hashes.insert(module.clone(), hash.clone());
        hash
    }
}

#[cfg(test)]
mod tests;
