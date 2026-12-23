// CompileScheduler — scheduler-driven compilation coordination.
//
// Implements the module lifecycle, priority ladder, waiter/unblock logic
// from design/arch/concurrent-pipeline.md. State is behind a Mutex with
// condvars for nice worker parking (Step 10) and future priority worker
// parking (Step 11).

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::{Condvar, Mutex, MutexGuard};

use cranelisp_types::{CranelispError, ErrorLocation, ModuleFullPath, Sexp, Span, Symbol};

use crate::observability::{self, SchedulerTraceTag};
use crate::source_text::{ReadSource, SourceText};

/// The source a cluster attempt resumes from, together with the modules whose
/// qualified macro heads were recognised while expanding its already-expanded
/// prefix (`design/int/int.md` §7.6.2), and what that source stands for. The
/// expanded prefix no longer names those modules, so they travel as one value
/// through every holder; a fresh continuation starts from an empty set.
#[derive(Debug, Clone)]
pub struct SourceContinuation {
    forms: std::sync::Arc<[Sexp]>,
    /// The written top-level form each of `forms` came from, one per form, when
    /// the attempt already expanded some of them; empty for unexpanded source,
    /// whose forms are their own origin (`design/int/io-integration.md` §1,
    /// the definition-origin span).
    authored_origins: std::sync::Arc<[Sexp]>,
    /// What expanding each of `forms` established, one per form, under the
    /// same rule as `authored_origins`.
    expansions: std::sync::Arc<[Option<std::sync::Arc<Expansion>>]>,
    /// How many leading forms the attempt already expanded: they are built
    /// as they stand, and the rest are walked
    /// (`design/int/s127-module-load-drive.md` §2.7).
    expanded: usize,
    /// How many emitted calls each form after the expanded ones stands below
    /// its written form, so the expansion limit holds across a yield.
    walk_depths: std::sync::Arc<[usize]>,
    /// The call entry the walk had open when it yielded, with the index among
    /// `forms` at which its end stands.
    open_entry: Option<(usize, std::sync::Arc<OpenEntry>)>,
    macro_lookup_dependencies: BTreeSet<ModuleFullPath>,
    provenance: SourceProvenance,
    /// The text the forms were read from. A registration takes it onto the
    /// module's state, so only a registering continuation carries one.
    text: Option<std::sync::Arc<SourceText>>,
}

/// A form of a resumed continuation with the written top-level form it came
/// from, which is the form itself unless an expansion produced it.
#[derive(Debug, Clone)]
pub(crate) struct OriginatedForm {
    pub(crate) form: Sexp,
    pub(crate) authored: Sexp,
    /// What expanding `authored` established, once it has expanded; `None`
    /// for a form not yet expanded.
    pub(crate) expansion: Option<std::sync::Arc<Expansion>>,
}

/// What expanding one written form established, carried with each form it
/// produced, so an attempt that resumes or partitions them never expands
/// them again and never records a generated definition as written
/// (`design/int/s127-module-load-drive.md` §2.3, item 2).
#[derive(Debug, Clone)]
pub(crate) struct Expansion {
    /// The call's whole expansion, for its record; `None` for a written form.
    pub(crate) expanded: Option<Sexp>,
    pub(crate) origin: crate::session_v4::DefinitionOrigin,
    /// For a macro call, every key its expansion defines.
    pub(crate) entry_keys: Vec<crate::session_v4::EntryKey>,
    /// The form's own module's macros its expansion recognised.
    pub(crate) macros_used: Vec<cranelisp_types::FQSymbol>,
    /// The modules of the qualified macro heads its expansion recognised
    /// (`design/int/int.md` §7.6.2), so a form kept after a later refusal
    /// publishes with them.
    pub(crate) macro_heads: BTreeSet<ModuleFullPath>,
    /// The authored form's entry position, once one was given.
    pub(crate) position: Option<crate::session_v4::AuthoredPosition>,
}

/// A macro call's entry that the walk has opened and not yet ended
/// (`design/int/s127-module-load-drive.md` §2.7): what the walk has
/// accumulated for it. Its key set is complete only at its end.
#[derive(Debug, Clone)]
pub(crate) struct OpenEntry {
    /// The written call.
    pub(crate) authored: Sexp,
    pub(crate) call: crate::session_v4::MacroCall,
    /// The expansion every emitted form of the entry carries until it ends:
    /// its origin and position, with no keys yet.
    pub(crate) expansion: std::sync::Arc<Expansion>,
    /// The keys the live entry it re-enters owned; empty for a first entry.
    pub(crate) previous: Vec<crate::session_v4::EntryKey>,
    /// Whether §9.6.1's guard has run.
    pub(crate) guarded: bool,
    /// The keys its forms have defined so far, in source order.
    pub(crate) keys: Vec<crate::session_v4::EntryKey>,
    pub(crate) macros_used: Vec<cranelisp_types::FQSymbol>,
    pub(crate) macro_heads: BTreeSet<ModuleFullPath>,
    /// The generated `defmacro`s it has checkpointed.
    pub(crate) published: Vec<cranelisp_types::FQSymbol>,
    /// The expansion ids its written call's walk began
    /// (`design/int/expansion-qualification-scope.md` §5.2, §6.2): every form
    /// of its output steps with them, and the pass reads them at its end
    /// (§5.7), so a yield inside it keeps them.
    pub(crate) expansion_ids: crate::expander::template_scope::ExpansionIds,
    /// Its checkpoints not yet recorded for the turn, in walk order (§5.7
    /// step 4).
    pub(crate) pending_checkpoints: Vec<crate::process_form::PendingCheckpoint>,
}

/// What a continuation's source stands for when its generation publishes
/// (`design/int/session-transaction.md` §7.3).
#[derive(Debug, Clone)]
pub(crate) enum SourceProvenance {
    /// A module's re-read saved source, compiled into the fresh table of a
    /// whole-file rebuild. It carries the module's established reference, the
    /// comparand of the restart boundary for types (§7.3.2), and the modules
    /// its reload pass rebuilds after it, whose live tables still hold their
    /// pre-plan generation (`design/int/int.md` §6.11).
    WholeSource {
        reference: std::sync::Arc<crate::code::SessionSymbolTable>,
        later_members: std::sync::Arc<BTreeSet<ModuleFullPath>>,
    },
    /// Anything else. It merges into the live table, so it has no reference.
    Increment,
}

impl SourceContinuation {
    /// Unexpanded source that increments the live generation: a first
    /// registration, a REPL turn, or an empty placeholder.
    pub fn source(forms: impl Into<std::sync::Arc<[Sexp]>>) -> Self {
        SourceContinuation {
            forms: forms.into(),
            authored_origins: std::sync::Arc::from(Vec::new()),
            expansions: std::sync::Arc::from(Vec::new()),
            expanded: 0,
            walk_depths: std::sync::Arc::from(Vec::new()),
            open_entry: None,
            macro_lookup_dependencies: BTreeSet::new(),
            provenance: SourceProvenance::Increment,
            text: None,
        }
    }

    /// [`Self::source`] for a module's forms as read from its text.
    pub(crate) fn read(source: &ReadSource) -> Self {
        SourceContinuation {
            text: Some(std::sync::Arc::clone(source.text())),
            ..SourceContinuation::source(std::sync::Arc::clone(source.forms()))
        }
    }

    /// A module's whole re-read saved source, rebuilt against `reference`
    /// before the reload pass rebuilds `later_members`. Only a reload
    /// establishes it.
    pub(crate) fn whole_source(
        source: &ReadSource,
        reference: std::sync::Arc<crate::code::SessionSymbolTable>,
        later_members: BTreeSet<ModuleFullPath>,
    ) -> Self {
        SourceContinuation {
            provenance: SourceProvenance::WholeSource {
                reference,
                later_members: std::sync::Arc::new(later_members),
            },
            ..SourceContinuation::read(source)
        }
    }

    /// The remainder of an attempt that expanded part of its source; it keeps
    /// the attempt's provenance. `expanded` are the forms it expanded, built
    /// as they stand when it resumes; `walk` the forms still to walk, with the
    /// entry it had open and the index in `walk` at which that entry ends.
    /// Each form still to walk carries its expansion depth.
    pub(crate) fn resumed(
        expanded: Vec<OriginatedForm>,
        walk: Vec<(OriginatedForm, usize)>,
        open_entry: Option<(usize, std::sync::Arc<OpenEntry>)>,
        macro_lookup_dependencies: BTreeSet<ModuleFullPath>,
        provenance: SourceProvenance,
    ) -> Self {
        let expanded_count = expanded.len();
        let total = expanded_count + walk.len();
        let mut sexps = Vec::with_capacity(total);
        let mut authored_origins = Vec::with_capacity(total);
        let mut expansions = Vec::with_capacity(total);
        let walk_depths: Vec<usize> = walk.iter().map(|(_, depth)| *depth).collect();
        for originated in expanded
            .into_iter()
            .chain(walk.into_iter().map(|(form, _)| form))
        {
            sexps.push(originated.form);
            authored_origins.push(originated.authored);
            expansions.push(originated.expansion);
        }
        SourceContinuation {
            forms: sexps.into(),
            authored_origins: authored_origins.into(),
            expansions: expansions.into(),
            expanded: expanded_count,
            walk_depths: walk_depths.into(),
            open_entry: open_entry.map(|(end, entry)| (expanded_count + end, entry)),
            macro_lookup_dependencies,
            provenance,
            text: None,
        }
    }

    /// The expansion depth of `forms()[index]`, a form still to walk: how
    /// many emitted calls it stands below its written form.
    pub(crate) fn walk_depth(&self, index: usize) -> usize {
        index
            .checked_sub(self.expanded)
            .and_then(|at| self.walk_depths.get(at).copied())
            .unwrap_or(0)
    }

    /// How many leading forms are already expanded.
    pub(crate) fn expanded_count(&self) -> usize {
        self.expanded
    }

    /// The entry the walk had open, with the index of the form before which
    /// it ends (`forms().len()` when it ends after them all).
    pub(crate) fn open_entry(&self) -> Option<(usize, &std::sync::Arc<OpenEntry>)> {
        self.open_entry.as_ref().map(|(end, entry)| (*end, entry))
    }

    /// The written top-level form `forms()[index]` came from.
    pub(crate) fn authored_origin(&self, index: usize) -> &Sexp {
        self.authored_origins
            .get(index)
            .unwrap_or(&self.forms[index])
    }

    /// What expanding `forms()[index]` established; `None` when it has not
    /// expanded.
    pub(crate) fn expansion(&self, index: usize) -> Option<&std::sync::Arc<Expansion>> {
        self.expansions.get(index).and_then(Option::as_ref)
    }

    /// `forms()[from..]`, each with its written origin.
    pub(crate) fn originated_from(&self, from: usize) -> impl Iterator<Item = OriginatedForm> + '_ {
        (from..self.forms.len()).map(|index| OriginatedForm {
            form: self.forms[index].clone(),
            authored: self.authored_origin(index).clone(),
            expansion: self.expansion(index).cloned(),
        })
    }

    pub(crate) fn provenance(&self) -> &SourceProvenance {
        &self.provenance
    }

    pub fn forms(&self) -> &[Sexp] {
        &self.forms
    }

    pub(crate) fn macro_lookup_dependencies(&self) -> &BTreeSet<ModuleFullPath> {
        &self.macro_lookup_dependencies
    }
}

/// A module a failed-module reset forgot, with what its last generation
/// recorded: the modules it failed with (`design/int/repl-lifecycle.md`
/// §1.2.1), the dependency whose failure refused it and its error (§1.3.1).
#[derive(Debug)]
pub struct ResetModule {
    pub module: ModuleFullPath,
    pub failure_dependencies: BTreeSet<ModuleFullPath>,
    pub refusing_dependency: Option<ModuleFullPath>,
    pub error: Option<CranelispError>,
    pub cycle: Option<Vec<ModuleFullPath>>,
    /// The generation's requests, taken before the reset (§32 W4).
    pub missing: Vec<MissingRequest>,
}

/// A module the module search found no file for, and the form that asked
/// for it (`design/int/s130-src-defects.md` §32, *One source for requests*).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MissingRequest {
    pub(crate) module: ModuleFullPath,
    pub(crate) kind: RequestKind,
}

/// The form that asked for a missing module (§32 W6).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RequestKind {
    Import,
    Export,
    /// A mount with names, or a use through a mount: the mount's alias.
    Mount(cranelisp_types::ModuleName),
    Child(cranelisp_types::ModuleName),
    Reference,
}

// ---------------------------------------------------------------------------
// Public types
// ---------------------------------------------------------------------------

/// Map a `ModulePool` to a stable `u8` discriminant for observability
/// payloads. Kept here (rather than `#[repr(u8)]` on the enum) so the
/// enum shape stays unconstrained.
fn pool_discriminant(pool: ModulePool) -> u8 {
    match pool {
        ModulePool::TypecheckFirst => 0,
        ModulePool::TypecheckNext => 1,
        ModulePool::TypecheckWorking => 2,
        ModulePool::TypecheckBlocked => 3,
        ModulePool::TypecheckDone => 4,
        ModulePool::Failed => 5,
        ModulePool::Complete => 6,
    }
}

/// Which pool a module is in. A module is in exactly one pool at any time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModulePool {
    TypecheckFirst,
    TypecheckNext,
    TypecheckWorking,
    TypecheckBlocked,
    TypecheckDone,
    Failed,
    Complete,
}

impl ModulePool {
    /// Whether this pool is a TERMINAL typecheck state — the module's
    /// signatures are wholly published (`TypecheckDone` or `Complete`). The
    /// SINGLE definition of the terminal-typecheck predicate: the signature
    /// barrier (`signatures_ready_locked`, `is_typechecked`), the object-stale
    /// gate (`mark_object_stale`), the importable-index arm-time sweep
    /// (`terminal_typecheck_modules`), and the per-worklist branch-(a) check
    /// (`index_worker::is_terminal`) all route through here so the predicate
    /// cannot drift (Principle 7; a drifting terminal predicate reproduces the
    /// `enumeration-miss` class `resolve-home-enumeration.md` closes).
    /// **`Failed` is deliberately excluded** — a failed module's signatures are
    /// NOT published (correct for the barrier/object questions); burn-down
    /// completion handles `Failed` separately via a zero-row skip.
    pub(crate) fn is_terminal_typecheck(self) -> bool {
        matches!(self, ModulePool::TypecheckDone | ModulePool::Complete)
    }

    /// Whether a module in this pool is a load in flight, which can still run
    /// compiled code, such as its declared children's macro clauses, for its
    /// current generation (`design/int/int.md` §7.1, *No load in flight*). A
    /// module leaves the typecheck pools only after it has stopped: a fresh
    /// one notifies in-memory completion before it turns terminal, and a
    /// failure ends its attempt. Every pool is named, so a pool added later
    /// does not compile until it is classified.
    pub(crate) fn is_in_flight(self) -> bool {
        match self {
            ModulePool::TypecheckFirst
            | ModulePool::TypecheckNext
            | ModulePool::TypecheckWorking
            | ModulePool::TypecheckBlocked => true,
            ModulePool::TypecheckDone | ModulePool::Complete | ModulePool::Failed => false,
        }
    }
}

/// Per-module coordination state tracked by the scheduler.
/// The scheduler does NOT own compilation data (ASTs, CheckResults, code
/// pointers) — only coordination metadata.
#[derive(Debug)]
pub struct ModuleState {
    pub pool: ModulePool,

    /// Symbols in this module that other modules are waiting on.
    /// Key: symbol name. Value: list of waiters.
    pub waiters: HashMap<Symbol, Vec<Waiter>>,

    /// Symbols currently being JIT-compiled by a worker (prevents
    /// two workers claiming the same symbol).
    pub jit_reserved: HashSet<Symbol>,

    /// All in-memory codegen complete for this module. Set only with the
    /// module in `TypecheckDone` (`design/int/int.md` §6.1.2).
    inmem_done: bool,

    /// Who owns this module's cached-object load, if it has one
    /// (`design/int/int.md` §7.1). Read only through
    /// [`ModuleState::cached_load_state`]. `inmem_done` is set only when a
    /// claimed load completes, never at the claim.
    pub cached_object_load: CachedObjectLoad,

    /// A nice worker is currently performing object codegen for this module.
    /// Set when `take_object_codegen` claims the module; cleared when
    /// `notify_object_codegen_complete` is called. Prevents double-claim
    /// when multiple nice workers wake simultaneously.
    pub object_working: bool,

    /// The module's .o file has been written (or existed from cache).
    pub object_done: bool,

    /// Object-staleness generation (S101 R18). Bumped by `mark_object_stale`
    /// every time the module's live table changes after a defining turn /
    /// transaction; snapshotted into `object_claimed_gen` when a nice worker
    /// claims the module. `notify_object_codegen_complete` sets `object_done`
    /// only when the generations still match — a mark that lands while a
    /// write is in flight is NOT lost (the completed write observed an older
    /// table, so the module stays claimable and is rewritten).
    pub object_gen: u64,

    /// The `object_gen` value at the current/most-recent nice-worker claim.
    pub object_claimed_gen: u64,

    /// The newest generation closed: settled, its table and hash published
    /// (`design/int/int.md` §7.7, step 2). The module is claimable only while
    /// `object_closed_gen == object_gen`; an open generation is never claimed.
    object_closed_gen: u64,

    /// The unpublished member this module's object pass is held on
    /// (`design/int/int.md` §7.6.4, *The object pass waits*). The pass is
    /// claimable again once the member has published.
    object_held_on: Option<ModuleFullPath>,

    /// Error that caused this module to fail, if any.
    pub error: Option<CranelispError>,

    /// **Memoised static import closure (S93, Task-3 per-cluster cache).** The
    /// signature-body pre-pass computes this cluster's static import closure
    /// (`dependency::static_import_closure`) at the top of EVERY
    /// `process_cluster_once` pass — including every retry-from-top a dependency
    /// gap triggers. That walk does an `fs::read_to_string` + `parse` for every
    /// transitively-imported module, so recomputing it once per attempt is
    /// O(retries × closure-size) redundant IO. This memo caches the computed
    /// `ClosureOrder` keyed by a cheap fingerprint of the cluster's *direct*
    /// import declarations (the closure's root set): a cache hit reuses the walk;
    /// a fingerprint miss (a different cluster on the same module scope — e.g. a
    /// new REPL form) recomputes. Reset to `None` by `re_register_module` (source
    /// changed → closure must be re-walked). `None` = not yet computed for the
    /// current cluster.
    pub static_closure_memo: Option<(u64, ClosureOrder)>,

    /// The source continuation this module typechecks from (S78 packet model).
    /// Held here so the requeue path (`try_unblock_locked`) can reconstruct the
    /// `PriorityWork::Typecheck` packet after the dep this module blocked on
    /// completes. `None` for cache-restored modules (registered at
    /// `TypecheckDone`, never typechecked from source).
    pub continuation: Option<SourceContinuation>,

    /// True after this generation's structural/prologue work has completed.
    /// A dependency retry then consumes only `continuation`, without repeating
    /// generation setup.
    pub generation_started: bool,

    /// Module this module is currently blocked on (forward edge).
    /// Set when entering TypecheckBlocked, cleared when unblocked.
    /// Used for cycle detection.
    ///
    /// **Single-writer / exclusive-claim (S93, Invariant SW).** The former
    /// `eval_owned` role-flag (S78 §3 / B1) is RETIRED. The entry module's
    /// single-orchestrator property is now structural, not a convention flag:
    /// the eval thread (REPL) drives its entry module's body WITHOUT ever moving
    /// it to `TypecheckBlocked` — on a dependency gap it records a *cycle-check*
    /// `blocked_on` edge via [`Self::register_dep_edge_for_cycle_check`] but
    /// leaves the entry in its terminal pool (never claimable from a typecheck
    /// queue), then waits on the *dependency* itself and re-runs the cluster
    /// from the top. Because the entry never enters `TypecheckBlocked`,
    /// `try_unblock_locked`'s existing `pool != TypecheckBlocked` guard already
    /// makes a stray requeue impossible — there is no second orchestrator to
    /// suppress, so no flag is needed (claimable XOR owned, by construction).
    pub blocked_on: Option<ModuleFullPath>,

    /// The live type this generation's staged table was refused for
    /// re-establishing with a different structure (`design/int/session-transaction.md`
    /// §2.6). Every registration starts it empty; a failed reload reads it.
    pub(crate) structural_type_refusal: Option<crate::redefine::StructuralTypeChange>,

    /// The modules this generation failed with: the dependency it failed
    /// through, the next module on a cycle it closed, and a failed
    /// whole-source attempt's dependencies (`design/int/repl-lifecycle.md`
    /// §1.2.1). Every registration starts it empty; it is read only after this
    /// module's own outcome.
    pub(crate) failure_dependencies: BTreeSet<ModuleFullPath>,

    /// The modules this generation's search found no file for, each with the
    /// form that asked (`design/int/s130-src-defects.md` §32, *One source
    /// for requests*). Every registration starts it empty.
    pub(crate) missing: Vec<MissingRequest>,

    /// The dependency whose `Failed` state refused this generation's attempt
    /// (`design/int/repl-lifecycle.md` §1.3.1, Dependency refusal). Every
    /// registration starts it empty; it is read only after this module's own
    /// outcome.
    pub(crate) refusing_dependency: Option<ModuleFullPath>,

    /// Whether this generation's attempt failed on a module cycle: at a cycle
    /// site, or refused by a module whose own failure did
    /// (`design/int/repl-lifecycle.md` §1.2, Refused by a later member). A
    /// cycle is a property of the saved sources, so the recurrence stop keeps
    /// such an error. It holds the cycle, first and last its first member,
    /// when the attempt met one of its own (`design/int/s130-src-defects.md`
    /// §25.2, item 2). Every registration starts it `None`.
    pub(crate) cycle_failure: Option<Vec<ModuleFullPath>>,

    /// Whether this generation's whole cluster has published, before it drives
    /// its declared children (`design/int/int.md` §6.11, Declaration
    /// readiness). Every new whole-source attempt starts it false.
    generation_published: bool,

    /// The declared children a cache-restored parent waits on: `Some` while
    /// the parent is published and not terminal (`design/int/int.md` §6.11,
    /// *A restored parent*). Releasing the wait completes the parent rather
    /// than requeueing it, because a restored parent has no source left to
    /// process. `None` for every other module.
    awaited_children: Option<Vec<ModuleFullPath>>,

    /// Whether a [`ModuleLoadClaim`] registered this generation and has not
    /// yet ended it by publication, a fresh queueing or a failure
    /// (`design/int/int.md` §7.1, *One claim per load*).
    load_claim_open: bool,
    /// The module's current registration; a pass's report under any other
    /// is stale and is discarded.
    registration: Registration,
    /// A re-registration made while a pass was running or a load was
    /// claimed, holding its continuation: the running pass's end report, or
    /// the claim's end, dispatches the module afresh with it.
    pending_reregistration: Option<Option<SourceContinuation>>,
    /// The registration of the pool pass running for this module, from its
    /// take to its end report. One attempt is in flight per module
    /// (`design/int/int.md` §7.1, rule 6): a newer version is not dispatched
    /// while it runs, and every registration reset keeps it.
    running: Option<Registration>,
    /// The typecheck queue a resumption of the running pass was taken from
    /// while that pass ran: its end report queues it there again, if its
    /// registration is still current. A fresh state drops it.
    resume_at_end: Option<TypecheckQueue>,
    /// The text this generation's forms were read from, against which a
    /// recorded failure's position is fixed (`design/int/s130-src-defects.md`
    /// §17.3). `None` for an empty placeholder, a rebuild held before its read
    /// and a failed generation, whose errors count from no text.
    text: Option<std::sync::Arc<SourceText>>,
    /// Whether a rebuild's hold has drawn this registration and not yet
    /// installed its fresh state. Nothing is dispatched for the module
    /// meanwhile; the hold's release queues it.
    rebuild_holding: bool,
}

/// One of the two typecheck work queues.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TypecheckQueue {
    First,
    Next,
}

impl ModuleState {
    fn new(pool: ModulePool, continuation: Option<SourceContinuation>) -> Self {
        // A fresh generation starts unclaimed, with no older claim to refuse.
        let generation = next_object_generation();
        let text = continuation.as_ref().and_then(|source| source.text.clone());
        Self {
            pool,
            waiters: HashMap::new(),
            jit_reserved: HashSet::new(),
            inmem_done: false,
            cached_object_load: CachedObjectLoad::Absent,
            object_working: false,
            object_done: false,
            object_gen: generation,
            object_claimed_gen: generation,
            object_closed_gen: generation,
            object_held_on: None,
            error: None,
            static_closure_memo: None,
            continuation,
            text,
            generation_started: false,
            blocked_on: None,
            structural_type_refusal: None,
            failure_dependencies: BTreeSet::new(),
            missing: Vec::new(),
            refusing_dependency: None,
            cycle_failure: None,
            generation_published: false,
            awaited_children: None,
            load_claim_open: false,
            registration: next_registration(),
            pending_reregistration: None,
            running: None,
            resume_at_end: None,
            rebuild_holding: false,
        }
    }

    /// Install a registration's `source` on a state registered before it was
    /// read: a load claim, or a rebuild's hold.
    fn install_source(&mut self, source: SourceContinuation) {
        self.text = source.text.clone();
        self.continuation = Some(source);
    }

    fn new_cached(symbols: HashSet<Symbol>) -> Self {
        // A fresh generation starts unclaimed, with no older claim to refuse.
        let generation = next_object_generation();
        // Cache-hit modules enter TypecheckDone with object_done = true
        // and inmem_done = false (code not loaded into memory yet).
        // jit_reserved is unused since there are no active reservations.
        let _ = symbols; // Symbols are noted but not stored in scheduler
        Self {
            pool: ModulePool::TypecheckDone,
            waiters: HashMap::new(),
            jit_reserved: HashSet::new(),
            inmem_done: false,
            cached_object_load: CachedObjectLoad::Absent,
            object_working: false,
            object_done: true,
            object_gen: generation,
            object_claimed_gen: generation,
            object_closed_gen: generation,
            object_held_on: None,
            error: None,
            static_closure_memo: None,
            continuation: None,
            text: None,
            generation_started: false,
            blocked_on: None,
            structural_type_refusal: None,
            failure_dependencies: BTreeSet::new(),
            missing: Vec::new(),
            refusing_dependency: None,
            cycle_failure: None,
            generation_published: false,
            awaited_children: None,
            load_claim_open: false,
            registration: next_registration(),
            pending_reregistration: None,
            running: None,
            resume_at_end: None,
            rebuild_holding: false,
        }
    }

    /// Cache-hit constructor for a module that has NO codegen object to load
    /// (S84 Phase 4B, FIXME 0387 — a generic-only module whose sole defn is a
    /// slot-less `Polymorphic` template produces no `.o`). It enters
    /// TypecheckDone with **`inmem_done = true`** so the Level-4 `JitCodegen`
    /// scan never picks it up — there is nothing to mmap or wire (its schemes,
    /// available as mono SOURCES, are already installed into the symbol table).
    fn new_cached_no_object(symbols: HashSet<Symbol>) -> Self {
        // A fresh generation starts unclaimed, with no older claim to refuse.
        let generation = next_object_generation();
        let _ = symbols;
        Self {
            pool: ModulePool::TypecheckDone,
            waiters: HashMap::new(),
            jit_reserved: HashSet::new(),
            inmem_done: true,
            cached_object_load: CachedObjectLoad::Absent,
            object_working: false,
            object_done: true,
            object_gen: generation,
            object_claimed_gen: generation,
            object_closed_gen: generation,
            object_held_on: None,
            error: None,
            static_closure_memo: None,
            continuation: None,
            text: None,
            generation_started: false,
            blocked_on: None,
            structural_type_refusal: None,
            failure_dependencies: BTreeSet::new(),
            missing: Vec::new(),
            refusing_dependency: None,
            cycle_failure: None,
            generation_published: false,
            awaited_children: None,
            load_claim_open: false,
            registration: next_registration(),
            pending_reregistration: None,
            running: None,
            resume_at_end: None,
            rebuild_holding: false,
        }
    }

    /// The one classification of this module's cached-object load, read by
    /// the claim, the ladder's scan and the execution wait
    /// (`design/int/int.md` §7.1).
    ///
    /// A failed module's cached load is failed whatever its progress: a
    /// restored parent refused by a child may already hold its object in
    /// memory.
    fn cached_load_state(&self) -> CachedLoadState {
        if self.pool == ModulePool::Failed && self.cached_object_load != CachedObjectLoad::Absent {
            return CachedLoadState::Failed;
        }
        if self.inmem_done {
            return CachedLoadState::Loaded;
        }
        match self.cached_object_load {
            CachedObjectLoad::Absent => CachedLoadState::NotCachedObject,
            CachedObjectLoad::Loaded => CachedLoadState::Loaded,
            CachedObjectLoad::Held => CachedLoadState::Held,
            CachedObjectLoad::Released => CachedLoadState::Claimable,
            CachedObjectLoad::Claimed => CachedLoadState::Claimed,
        }
    }
}

/// The scheduler's publication state at one instant
/// ([`CompileScheduler::publication_read`]).
#[derive(Debug, Clone, Default)]
pub(crate) struct PublicationRead {
    /// Each registered module's pool.
    pub(crate) pools: std::collections::HashMap<ModuleFullPath, ModulePool>,
    /// The modules that have been loaded this session.
    pub(crate) loaded: HashSet<ModuleFullPath>,
}

/// The registered modules that had not published at one instant
/// ([`CompileScheduler::unpublished_snapshot`]).
#[derive(Debug, Clone, Default)]
pub(crate) struct UnpublishedSnapshot(HashSet<ModuleFullPath>);

impl UnpublishedSnapshot {
    /// Whether `member` had published at the snapshot and still has: a
    /// member reset since then answers as it stands now.
    pub(crate) fn has_published(
        &self,
        scheduler: &CompileScheduler,
        member: &ModuleFullPath,
    ) -> bool {
        !self.0.contains(member) && scheduler.has_published(member)
    }
}

/// Which modules were ready for declaration at one instant, taken at the
/// start of an attempt before it reads any table (`design/int/int.md`
/// §6.3.2). Only [`CompileScheduler::readiness_observation`] constructs it.
#[derive(Debug, Clone)]
pub(crate) struct ReadinessObservation {
    /// Every module [`CompileScheduler::is_loaded`] answered yes for.
    loaded: HashSet<ModuleFullPath>,
}

impl ReadinessObservation {
    /// What [`CompileScheduler::is_loaded`] answered for `module` at the
    /// observation.
    pub(crate) fn was_ready(&self, module: &ModuleFullPath) -> bool {
        self.loaded.contains(module)
    }
}

/// Ownership of a module's cached-object load.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CachedObjectLoad {
    /// No cached object to load: a fresh registration, or a restore with no
    /// object.
    Absent,
    /// The restorer has not yet installed every table the object links
    /// against (*restore before load*). Only [`CachedLoadHold`] sets and
    /// lifts it.
    Held,
    /// No one owns the load. It is claimable unless it has already ended.
    Released,
    /// A [`CachedLoadClaim`] owns the load.
    Claimed,
    /// The object is in memory. A restored parent still waiting on its
    /// declared children is not yet complete in memory.
    Loaded,
}

/// A module's cached-object-load state, derived by
/// [`ModuleState::cached_load_state`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CachedLoadState {
    NotCachedObject,
    Held,
    Claimable,
    Claimed,
    Loaded,
    Failed,
}

impl CachedLoadState {
    /// Whether a load in this state has yet to end.
    fn is_outstanding(self) -> bool {
        matches!(
            self,
            CachedLoadState::Held | CachedLoadState::Claimable | CachedLoadState::Claimed
        )
    }
}

/// A module waiting on a symbol from another module.
#[derive(Debug, Clone)]
pub struct Waiter {
    pub module: ModuleFullPath,
    pub need: WaitKind,
}

/// What a waiter needs before it can be unblocked.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WaitKind {
    /// Waiter needs the symbol's type information (satisfied on typecheck).
    Typecheck,
    /// Waiter needs the symbol compiled and callable (satisfied on codegen).
    Codegen,
}

/// Work item returned by `take_priority_work`.
///
/// (The `BlockingJitCodegen` variant + the priority-codegen queue it drove were
/// deleted in Sprint 76 W3 — see the `unblock_module` rustdoc and FIXME 0268.
/// The cross-module-FQ macro/fn work that variant was retained for is now served
/// by the synchronous dependency typecheck-and-compile in the worker loop; no
/// speculative per-symbol JIT boost is needed.)
#[derive(Debug)]
pub enum PriorityWork<'s> {
    /// Typecheck a module (from TypecheckFirst or TypecheckNext).
    ///
    /// S78 in-call-stack restructure: the source continuation rides ON the
    /// work packet, replacing the former cross-thread
    /// `SharedState.module_sexps` parking map. On a dependency gap the worker
    /// stores the gap's continuation and frees back to the pool; the scheduler
    /// requeues it via `try_unblock_locked` against now-larger live state.
    Typecheck {
        module: ModuleFullPath,
        continuation: SourceContinuation,
        generation_started: bool,
        /// The registration this pass completes, and only that one.
        registration: Registration,
    },
    /// Load a cache-restored module's object into memory.
    JitCodegen(CachedLoadClaim<'s>),
}

/// The answer to a cached-object-load claim request (`design/int/int.md`
/// §7.1).
#[derive(Debug)]
pub enum CachedLoadAnswer<'s> {
    /// The caller now owns the load and must run it.
    Claimed(CachedLoadClaim<'s>),
    /// The object is already in memory.
    Loaded,
    /// The load is held by its restorer or claimed by another caller.
    Pending,
    /// There is no cached load: the module is unregistered, fresh, or has no
    /// cached object.
    NoCachedLoad,
    /// The load will never run: it failed, or the scheduler is shutting down.
    /// The error names the module and why.
    Refused(SchedulerError),
}

/// Exclusive ownership of one module's cached-object load, granted only by
/// the scheduler (`design/int/int.md` §7.1, *one load entry*).
///
/// The claim ends exactly once: [`Self::complete_loaded`] or
/// [`Self::complete_failed`]. Dropping it uncompleted, including while
/// unwinding out of a panicking load, fails the module, because a partial
/// load may already have written GOT slots or published code owners.
#[must_use = "dropping the claim fails the module's load"]
#[derive(Debug)]
pub struct CachedLoadClaim<'s> {
    scheduler: &'s CompileScheduler,
    module: ModuleFullPath,
    ended: bool,
}

impl CachedLoadClaim<'_> {
    pub fn module(&self) -> &ModuleFullPath {
        &self.module
    }

    /// The object is in memory: `symbols` are the callables it loaded.
    pub fn complete_loaded(mut self, symbols: &[Symbol]) {
        self.ended = true;
        self.scheduler
            .notify_inmem_codegen_batch_complete(&self.module, symbols);
    }

    /// The load failed with `error`.
    pub fn complete_failed(mut self, error: CranelispError) {
        self.ended = true;
        self.scheduler.fail_claimed_load(&self.module, error);
    }
}

impl Drop for CachedLoadClaim<'_> {
    fn drop(&mut self) {
        if !self.ended {
            let error = CranelispError::CodegenError {
                message: format!(
                    "the cached object load for module '{}' was abandoned before it completed",
                    self.module
                ),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            };
            self.scheduler.fail_claimed_load(&self.module, error);
        }
    }
}

/// Proof that, when the eval thread last waited, no load was in flight that
/// could still run compiled code: no cached-object load was held, claimable or
/// claimed, none had failed, and no module sat in a typecheck pool
/// (`design/int/int.md` §7.1, *No load in flight*). Only
/// [`CompileScheduler::wait_execution_ready`] constructs it, and every step
/// that runs compiled code requires it, a REPL turn and the test child's
/// `prepare` alike, so no such step reaches the program driver while a
/// priority worker can run a macro clause.
///
/// The proof holds until the eval thread registers another load: only the eval
/// thread registers one, so a step that runs code straight after the wait
/// keeps it.
#[derive(Debug)]
pub struct ExecutionReadiness {
    _private: (),
}

/// A cache restorer's hold on one module's object load, released on drop
/// so that every exit from the restore releases it (`design/int/int.md` §7.1).
#[must_use = "dropping the hold releases the object load at once"]
pub struct CachedLoadHold<'s> {
    scheduler: &'s CompileScheduler,
    module: ModuleFullPath,
}

impl Drop for CachedLoadHold<'_> {
    fn drop(&mut self) {
        self.scheduler.release_cached_load(&self.module);
    }
}

/// How a load that claims a module will build it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LoadRoute {
    /// From source.
    Fresh,
    /// From the cache, with an object to load into memory.
    RestoreWithObject,
    /// From the cache, with no object (a generic-only module).
    RestoreWithoutObject,
}

/// The answer to [`CompileScheduler::claim_module_load`].
#[derive(Debug)]
pub(crate) enum LoadClaimAnswer<'s> {
    /// The caller is the module's one loader.
    Won(ModuleLoadClaim<'s>),
    /// The module is already registered: another load owns it, and the
    /// caller waits on it as on any module in flight.
    Lost,
}

/// Exclusive ownership of loading one module, granted only by the scheduler
/// when the module was not registered (`design/int/int.md` §7.1, *One claim
/// per load*). The module is registered, claimed and unpublished from the
/// grant: no table exists for it until the holder installs one.
///
/// The claim ends exactly once: it publishes a restore, queues a fresh
/// typecheck, or fails. Dropping it unended fails the module, so no waiter
/// on it is stranded.
#[must_use = "dropping the claim fails the module's load"]
#[derive(Debug)]
pub(crate) struct ModuleLoadClaim<'s> {
    scheduler: &'s CompileScheduler,
    module: ModuleFullPath,
    /// The registration the grant drew; the claim's end acts on the module
    /// only while it is current (`design/int/s130-src-defects.md` §1.2).
    registration: Registration,
    ended: bool,
}

impl<'s> ModuleLoadClaim<'s> {
    /// The registration this claim holds: the proof, for a step that must
    /// follow registration, that the module is registered.
    pub(crate) fn registration(&self) -> Registration {
        self.registration
    }

    /// Publish the restored module, whose table the holder has installed:
    /// its signatures are ready for declaration. Returns the restore's
    /// remaining obligation, which owns the object-load hold and the
    /// module's end (`design/int/int.md` §7.1, *A published restore owns its
    /// end*). `text` is the source the restore validated, `None` only where a
    /// test restores no file.
    pub(crate) fn publish_restored(
        mut self,
        symbols: HashSet<Symbol>,
        declared_children: Vec<ModuleFullPath>,
        text: Option<std::sync::Arc<SourceText>>,
    ) -> PublishedRestore<'s> {
        self.ended = true;
        let (hold, superseded_claim) = match self.scheduler.publish_restored_claim(
            &self.module,
            self.registration,
            symbols,
            declared_children,
            text,
        ) {
            RestorePublication::Published(hold) => (hold, None),
            RestorePublication::Superseded => (None, Some(self.registration)),
        };
        PublishedRestore {
            scheduler: self.scheduler,
            module: self.module.clone(),
            hold,
            superseded_claim,
            ended: false,
        }
    }

    /// Queue the module for a typecheck from `source`.
    pub(crate) fn register_fresh(mut self, source: &ReadSource, delays_other: bool) {
        self.ended = true;
        self.scheduler.queue_fresh_claim(
            &self.module,
            self.registration,
            SourceContinuation::read(source),
            delays_other,
        );
    }

    /// The load failed with `error`.
    pub(crate) fn fail(mut self, error: CranelispError) {
        self.fail_in_place(error);
    }

    /// End the claim as failed with `error` while its holder keeps it, as a
    /// claimant's prologue does when its read or parse fails.
    pub(crate) fn fail_in_place(&mut self, error: CranelispError) {
        self.ended = true;
        self.scheduler
            .fail_load_claim(&self.module, self.registration, error);
    }
}

impl Drop for ModuleLoadClaim<'_> {
    fn drop(&mut self) {
        if !self.ended {
            let error = CranelispError::ModuleError {
                message: format!(
                    "the load of module '{}' was abandoned before it completed",
                    self.module
                ),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            };
            self.scheduler
                .fail_load_claim(&self.module, self.registration, error);
        }
    }
}

/// A published restore's remaining obligation: its object-load hold and the
/// module's end (`design/int/int.md` §7.1, *A published restore owns its
/// end*). From the won claim to the restore's end exactly one value owns the
/// module's outcome; publication passes it from the claim to this value.
///
/// The walk borrows it, and the restore ends it by value with the walk's
/// result. Dropping it unended, including while unwinding out of the walk,
/// fails the module through the scheduler's failure path and then releases
/// the hold, so the load is never claimable against a missing table.
#[must_use = "dropping the restore unended fails the module"]
pub(crate) struct PublishedRestore<'s> {
    scheduler: &'s CompileScheduler,
    module: ModuleFullPath,
    hold: Option<CachedLoadHold<'s>>,
    /// The claim's registration, when a rebuild's hold superseded it before
    /// publication. The claim stays open until the restore ends, so the
    /// hold waits through the restore's remaining writes
    /// (`design/int/s130-src-defects.md` §1.3); the end records nothing else.
    superseded_claim: Option<Registration>,
    ended: bool,
}

/// What publishing a claimed restore did.
enum RestorePublication<'s> {
    /// Published, or replaced by a re-registration's own pass; for a restore
    /// with an object, the load's hold.
    Published(Option<CachedLoadHold<'s>>),
    /// A rebuild's hold superseded the claim, which stays open until the
    /// restore ends.
    Superseded,
}

impl<'s> PublishedRestore<'s> {
    /// End the restore with its walk's result (`design/int/int.md` §6.11,
    /// *A restored parent*). Returns the object-load hold, for a restore with
    /// an object, which releases the load when dropped: after the end, so a
    /// failed walk fails the module before its load could become claimable.
    #[must_use = "dropping the hold releases the object load at once"]
    pub(crate) fn end(mut self, walk: &Result<(), CranelispError>) -> Option<CachedLoadHold<'s>> {
        self.ended = true;
        if let Some(registration) = self.superseded_claim {
            self.scheduler
                .end_superseded_claim(&self.module, registration);
            return None;
        }
        self.scheduler.finish_restore(&self.module, walk);
        self.hold.take()
    }

    /// Detach the hold without ending the restore, for scheduler tests that
    /// drive [`CompileScheduler::end_restore`] themselves.
    #[cfg(test)]
    fn into_unended_hold(mut self) -> Option<CachedLoadHold<'s>> {
        self.ended = true;
        self.hold.take()
    }
}

impl Drop for PublishedRestore<'_> {
    fn drop(&mut self) {
        if !self.ended
            && let Some(registration) = self.superseded_claim
        {
            self.scheduler
                .end_superseded_claim(&self.module, registration);
        } else if !self.ended {
            let abandoned = CranelispError::ModuleError {
                message: format!(
                    "the restore of module '{}' was abandoned before it ended",
                    self.module
                ),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            };
            self.scheduler.finish_restore(&self.module, &Err(abandoned));
        }
        // `hold`, a field, drops after this body: the module fails first.
    }
}

// `PartialEq`/`Eq` were derived pre-S78 (the queue held bare `ModuleFullPath`).
// With the source continuation on the packet, structural equality would require
// `Sexp: Eq` AND a deep slice compare on every requeue — neither is wanted.
// No call site compares whole `PriorityWork` values; tests assert on `.module`
// / the variant shape. Manual `PartialEq` compares only the discriminant +
// module identity (cheap, sufficient for any "is this the same work item"
// check), deliberately ignoring the sexps payload.
impl PartialEq for PriorityWork<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (
                PriorityWork::Typecheck { module: a, .. },
                PriorityWork::Typecheck { module: b, .. },
            ) => a == b,
            (PriorityWork::JitCodegen(a), PriorityWork::JitCodegen(b)) => a.module == b.module,
            _ => false,
        }
    }
}
impl Eq for PriorityWork<'_> {}

// ---------------------------------------------------------------------------
// SchedulerState — all mutable state behind a Mutex.
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct SchedulerState {
    modules: HashMap<ModuleFullPath, ModuleState>,

    /// Level 1: modules known to be delaying others.
    typecheck_first: VecDeque<ModuleFullPath>,

    /// Level 3: modules ready but not known to be delaying.
    /// (Level 2 — the priority codegen queue — was deleted in S76 W3; the
    /// numbering is retained for continuity with the work-ladder comments.)
    typecheck_next: VecDeque<ModuleFullPath>,

    /// Modules in TypecheckDone. Used by priority workers (level 4)
    /// and nice workers.
    typecheck_done: VecDeque<ModuleFullPath>,

    /// Modules loaded from cache (vs. compiled from source).
    /// Tracked by the scheduler so `re_register_module` can clear
    /// the flag, preventing stale `.o` loading after a source change.
    cached_modules: HashSet<ModuleFullPath>,

    /// Every module that has been loaded this session: each that reached a
    /// terminal typecheck pool, and each whose table was installed ready
    /// without one ([`CompileScheduler::install_ready`]). It survives
    /// `reset_module` and `reset_failed_modules`, which drop the
    /// `ModuleState`, so it tells a loaded module, or one a later cascade
    /// failed, from a dependency that never completed.
    /// [`CompileScheduler::forget_module`] removes an entry.
    loaded: HashSet<ModuleFullPath>,

    /// Restored parents whose wait on their declared children has ended,
    /// completed or refused, since the last
    /// [`CompileScheduler::take_settled_restorations`]. The scheduler ends that
    /// wait inside another module's transition, so no worker pass runs the
    /// publication or failure hook for the parent itself.
    settled_restorations: Vec<ModuleFullPath>,

    /// A session is waiting for every object, so an object pass that meets
    /// an unpublished member stops rather than holds.
    objects_awaited: bool,

    /// How many calls to [`CompileScheduler::claim_or_await_cached_load`]
    /// have parked at least once, so a test can tell that a waiter is parked
    /// without a timeout.
    #[cfg(test)]
    claim_waits_parked: usize,

    /// How many calls to [`CompileScheduler::wait_execution_ready`] have
    /// parked at least once, so a test can make a transition only after its
    /// wait is parked.
    #[cfg(test)]
    execution_waits_parked: usize,
    /// How many object generations have closed, for module tests that
    /// require none closed inside a window.
    #[cfg(test)]
    closes: HashMap<ModuleFullPath, usize>,

    shutdown: bool,
}

impl SchedulerState {
    fn new() -> Self {
        Self {
            modules: HashMap::new(),
            typecheck_first: VecDeque::new(),
            typecheck_next: VecDeque::new(),
            typecheck_done: VecDeque::new(),
            cached_modules: HashSet::new(),
            loaded: HashSet::new(),
            settled_restorations: Vec::new(),
            objects_awaited: false,
            #[cfg(test)]
            claim_waits_parked: 0,
            #[cfg(test)]
            execution_waits_parked: 0,
            #[cfg(test)]
            closes: HashMap::new(),
            shutdown: false,
        }
    }
}

// ---------------------------------------------------------------------------
// CompileScheduler
// ---------------------------------------------------------------------------

/// What became of an object pass that found an unpublished member
/// ([`CompileScheduler::hold_object_pass`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ObjectHold {
    /// Back on the object queue; no completion is reported.
    Held,
    /// Objects are awaited, so the pass stops; its claim stands.
    Stop,
}

/// The one source of registrations (`design/int/int.md` §7.1, *A pass
/// completes only its own registration*).
static REGISTRATIONS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// One registration of a module: drawn at every registration and
/// re-registration, carried by the typecheck pass it dispatches and by every
/// report that pass makes. A report counts only for the current registration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Registration(u64);

fn next_registration() -> Registration {
    Registration(REGISTRATIONS.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1)
}

/// The one source of object generations (`design/int/int.md` §7.7, the
/// object-pass generation rule). Every bump draws from it, so a module
/// unloaded and registered again never reuses a generation a claim has seen.
static OBJECT_GENERATIONS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

pub(crate) fn next_object_generation() -> u64 {
    OBJECT_GENERATIONS.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1
}

/// An object pass's own claim: the module and the generation it was claimed
/// at. Every artifact the pass writes comes from this generation, or it
/// writes nothing (`design/int/int.md` §7.7).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ObjectClaim {
    pub(crate) module: ModuleFullPath,
    pub(crate) generation: u64,
}

/// What became of a pass's report ([`CompileScheduler::admit_report_locked`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReportAdmission {
    Current,
    Stale,
}

/// Proof that a module's object generation was opened
/// ([`CompileScheduler::open_object_generation`]), required by every
/// mutation of its table or recorded source hash, which reads the module
/// from it (`design/int/int.md` §7.7, step 2). Only the opener mints one.
/// Where the close falls in the opening function, [`Self::close`] consumes
/// it; elsewhere it is dropped after its mutation, and the generation's
/// settle closes it.
#[must_use = "an opened generation is proof for a mutation of its module"]
#[derive(Debug)]
pub(crate) struct OpenGeneration {
    module: ModuleFullPath,
    /// `None`: the module was unregistered, so nothing was opened.
    generation: Option<u64>,
    was_closed: bool,
}

impl OpenGeneration {
    /// The module this generation was opened for.
    pub(crate) fn module(&self) -> &ModuleFullPath {
        &self.module
    }

    /// Close the generation: the mutation is settled, and the module may be
    /// claimed again. The close compares and sets (`design/int/int.md` §7.7,
    /// *A close settles only its own generation*): if a later open has
    /// superseded this one, it does nothing, and that open's own close
    /// settles the module.
    pub(crate) fn close(self, scheduler: &CompileScheduler) {
        if let Some(generation) = self.generation {
            scheduler.close_object_generation(&self.module, generation);
        }
    }

    /// End the generation with nothing mutated: close it if it was closed
    /// before the open, and otherwise leave it as open as it was.
    pub(crate) fn restore(self, scheduler: &CompileScheduler) {
        if self.was_closed {
            self.close(scheduler);
        }
    }

    /// A token for a test's direct call to a mutation, opening nothing.
    #[cfg(test)]
    pub(crate) fn detached(module: &ModuleFullPath) -> Self {
        OpenGeneration {
            module: module.clone(),
            generation: None,
            was_closed: false,
        }
    }
}

/// An object pass held on a member that had not published when objects came
/// to be awaited ([`CompileScheduler::begin_object_wait`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct HeldObjectPass {
    pub(crate) module: ModuleFullPath,
    pub(crate) member: ModuleFullPath,
}

/// Central coordination structure for scheduler-driven compilation.
///
/// Tracks per-module lifecycle, priority codegen queue, and waiter/unblock
/// logic. Does NOT own compilation data — workers access session tables
/// for ASTs, CheckResults, and code pointers.
///
/// State is behind a Mutex with condvars for worker parking:
/// - `priority_work_available` — for Step 11 (priority worker threads)
/// - `object_work_available` — for Step 10 (nice worker threads)
/// - `completion` — for `wait_object_complete` callers
pub struct CompileScheduler {
    state: Mutex<SchedulerState>,
    /// Condvar for priority workers: woken when new work becomes available
    /// (module registered, dependency unblocked, typecheck done) or on shutdown.
    priority_work_available: Condvar,
    /// Condvar for nice workers: woken when a TypecheckDone module becomes
    /// available for object codegen, or on shutdown.
    object_work_available: Condvar,
    /// Condvar for `wait_object_complete`: woken when a module's object
    /// codegen completes, or on shutdown.
    completion: Condvar,
    /// The answer of the walk for the first module the prelude reaches that
    /// receives it, once made ([`Self::prelude_offence`]). It is held beside
    /// the state, under its own lock, because the walk reads files.
    prelude_offence: Mutex<Option<Option<PreludeOffence>>>,
    #[cfg(test)]
    prelude_walks: std::sync::atomic::AtomicUsize,
}

impl std::fmt::Debug for CompileScheduler {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CompileScheduler")
            .field("state", &"<Mutex<SchedulerState>>")
            .finish()
    }
}

impl Default for CompileScheduler {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for CompileScheduler {
    fn drop(&mut self) {
        // Defensive shutdown: wake all condvars so any parked threads
        // observe the shutdown flag and exit, preventing hangs when a
        // scheduler is dropped without an explicit shutdown() call.
        // Idempotent — safe to call even if shutdown() was already called.
        self.shutdown();
    }
}

impl CompileScheduler {
    /// Create a new scheduler with empty state.
    pub fn new() -> Self {
        Self {
            state: Mutex::new(SchedulerState::new()),
            priority_work_available: Condvar::new(),
            object_work_available: Condvar::new(),
            completion: Condvar::new(),
            prelude_offence: Mutex::new(None),
            #[cfg(test)]
            prelude_walks: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    /// The prelude's offence, from `walk` when none is kept. Modules that ask
    /// at once wait for one walk (`design/int/s130-src-defects.md` §38). A
    /// rebuild, or a load after a failure, drops the answer, since a file it
    /// was read from may have changed.
    pub(crate) fn prelude_offence(
        &self,
        walk: impl FnOnce() -> Option<PreludeOffence>,
    ) -> Option<PreludeOffence> {
        let mut kept = self
            .prelude_offence
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        kept.get_or_insert_with(|| {
            #[cfg(test)]
            self.prelude_walks
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            walk()
        })
        .clone()
    }

    fn drop_prelude_offence(&self) {
        *self
            .prelude_offence
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner()) = None;
    }

    /// How many walks [`Self::prelude_offence`] has made.
    #[cfg(test)]
    pub(crate) fn prelude_walks(&self) -> usize {
        self.prelude_walks
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Lock the scheduler state. Recovers from mutex poisoning — if a
    /// worker panicked while holding the lock, the data is still usable
    /// because scheduler state is pure coordination metadata with no
    /// complex invariants that a partial update would corrupt.
    fn lock(&self) -> MutexGuard<'_, SchedulerState> {
        self.state
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    // -----------------------------------------------------------------------
    // Module Registration (§6.1)
    // -----------------------------------------------------------------------

    /// Add a module to the scheduler.
    /// Enters TypecheckFirst if `delays_other` is true, otherwise TypecheckNext.
    ///
    /// Idempotent: if the module is already registered, this is a no-op.
    /// This handles the case where multiple import specs reference the
    /// same dependency module (F2 fix).
    ///
    /// S78 packet model: `sexps` are the module's parsed cluster forms, stored
    /// on the `ModuleState` so the work item the worker pops
    /// (`PriorityWork::Typecheck { module, sexps }`) and any requeue after a
    /// dependency block both carry them. Replaces the former
    /// `SharedState.module_sexps` cross-thread parking map.
    ///
    /// Test-only: production registers a module only through
    /// [`Self::claim_module_load`] or [`Self::hold_for_rebuild`], and queues it
    /// only through what that returned, so nothing can act on a module before
    /// it is registered (`design/int/s130-src-defects.md` §20.6).
    #[cfg(test)]
    pub fn register_module(
        &self,
        module: ModuleFullPath,
        sexps: std::sync::Arc<[Sexp]>,
        delays_other: bool,
    ) {
        self.register_module_continuation(module, SourceContinuation::source(sexps), delays_other);
    }

    /// [`Self::register_module`] with the caller's continuation, so a reload's
    /// first-seed fallback carries whole-source provenance.
    #[cfg(test)]
    pub(crate) fn register_module_continuation(
        &self,
        module: ModuleFullPath,
        continuation: SourceContinuation,
        delays_other: bool,
    ) {
        observability::record_module_event(
            SchedulerTraceTag::RegisterModuleRegister,
            module.as_ref(),
        );
        let mut state = self.lock();

        // Idempotent: skip if already registered.
        if state.modules.contains_key(&module) {
            return;
        }

        let pool = if delays_other {
            ModulePool::TypecheckFirst
        } else {
            ModulePool::TypecheckNext
        };
        state
            .modules
            .insert(module.clone(), ModuleState::new(pool, Some(continuation)));
        if delays_other {
            state.typecheck_first.push_back(module);
        } else {
            state.typecheck_next.push_back(module);
        }

        // Wake priority workers — new module available for typecheck.
        drop(state);
        self.priority_work_available.notify_all();
    }

    /// Claim `module`'s load, the one entry every load route takes before
    /// it creates or installs a table for the module (`design/int/int.md`
    /// §7.1, *One claim per load*). Under the scheduler lock, registers the
    /// module as claimed and unpublished, with its object load held for a
    /// restore with an object, if and only if it is not registered.
    pub(crate) fn claim_module_load(
        &self,
        module: &ModuleFullPath,
        route: LoadRoute,
    ) -> LoadClaimAnswer<'_> {
        let mut state = self.lock();
        if state.modules.contains_key(module) {
            return LoadClaimAnswer::Lost;
        }
        LoadClaimAnswer::Won(self.claim_locked(&mut state, module, route))
    }

    /// Register the unregistered `module` as claimed.
    fn claim_locked(
        &self,
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        route: LoadRoute,
    ) -> ModuleLoadClaim<'_> {
        let mut ms = ModuleState::new(ModulePool::TypecheckWorking, None);
        ms.load_claim_open = true;
        let registration = ms.registration;
        if route == LoadRoute::RestoreWithObject {
            ms.cached_object_load = CachedObjectLoad::Held;
        }
        state.modules.insert(module.clone(), ms);
        ModuleLoadClaim {
            scheduler: self,
            module: module.clone(),
            registration,
            ended: false,
        }
    }

    /// Put `module`'s table in the session by running `install`, and record
    /// the module as loaded, without a typecheck: a platform's table and a
    /// seeded module's are ready as they stand
    /// (`design/int/s130-src-defects.md` §20.6).
    ///
    /// The module is claimed while `install` runs, so a reader that meets the
    /// table waits. One critical section then records the module as loaded,
    /// releases its waiters and removes the registration: no reader sees the
    /// table without either. A second install of the module waits for the
    /// first. The caller holds no table guard.
    pub(crate) fn install_ready(&self, module: &ModuleFullPath, install: impl FnOnce()) {
        let mut state = self.lock();
        let claim = loop {
            match state.modules.get(module).map(|ms| ms.load_claim_open) {
                None => break Some(self.claim_locked(&mut state, module, LoadRoute::Fresh)),
                Some(true) if !state.shutdown => {
                    state = self
                        .completion
                        .wait(state)
                        .unwrap_or_else(|e| e.into_inner());
                }
                Some(_) => break None,
            }
        };
        drop(state);
        install();
        let mut state = self.lock();
        state.loaded.insert(module.clone());
        if let Some(mut claim) = claim {
            claim.ended = true;
            Self::release_declaration_waiters_locked(&mut state, module);
            state.modules.remove(module);
        }
        drop(state);
        self.notify_settled();
    }

    /// Publish a claimed restore ([`ModuleLoadClaim::publish_restored`]):
    /// the module enters its restored pool with the waiters that gathered
    /// on the claim, and every waiter its publication satisfies is released.
    fn publish_restored_claim(
        &self,
        module: &ModuleFullPath,
        registration: Registration,
        symbols: HashSet<Symbol>,
        declared_children: Vec<ModuleFullPath>,
        text: Option<std::sync::Arc<SourceText>>,
    ) -> RestorePublication<'_> {
        observability::record_module_event(
            SchedulerTraceTag::RegisterModuleCached,
            module.as_ref(),
        );
        let mut state = self.lock();
        if state.modules.get(module).is_some_and(|ms| {
            ms.load_claim_open
                && ms.registration != registration
                && ms.pending_reregistration.is_none()
        }) {
            return RestorePublication::Superseded;
        }
        let Some(claimed) = state
            .modules
            .get_mut(module)
            .filter(|ms| ms.load_claim_open)
        else {
            return RestorePublication::Published(None);
        };
        // A re-registration made while the restore was claimed gets its own
        // pass, and its source wins over the restored contents
        // (`design/int/int.md` §7.1, rule 3).
        if let Some(continuation) = claimed.pending_reregistration.take() {
            let registration = claimed.registration;
            Self::start_registration_locked(&mut state, module, continuation, registration);
            drop(state);
            self.notify_settled();
            return RestorePublication::Published(None);
        }
        let has_object = claimed.cached_object_load == CachedObjectLoad::Held;
        let waiters = std::mem::take(&mut claimed.waiters);
        let mut ms = if has_object {
            let mut ms = ModuleState::new_cached(symbols.clone());
            ms.cached_object_load = CachedObjectLoad::Held;
            ms
        } else {
            ModuleState::new_cached_no_object(symbols.clone())
        };
        ms.waiters = waiters;
        // Publication keeps the claim's registration rather than drawing one.
        ms.registration = registration;
        ms.text = text;
        state.modules.insert(module.clone(), ms);
        state.cached_modules.insert(module.clone());
        Self::enter_restored_locked(&mut state, module, declared_children);

        Self::satisfy_typecheck_waiters_for_all_symbols_locked(&mut state, module, &symbols);
        Self::release_declaration_waiters_locked(&mut state, module);
        if !has_object {
            // Already in memory: satisfy any codegen waiters and run the
            // completion transition so a `wait_*_inmem_complete` caller wakes.
            Self::satisfy_codegen_waiters_batch_locked(&mut state, module, &[]);
            Self::try_complete_locked(&mut state, module);
        }

        // Priority workers must wake as well as nice workers: the object load
        // is Level-4 priority work once released, and the waiter sweeps above
        // may have requeued blocked modules (lost wakeup otherwise).
        drop(state);
        self.notify_settled();
        RestorePublication::Published(has_object.then(|| CachedLoadHold {
            scheduler: self,
            module: module.clone(),
        }))
    }

    /// End a restore's claim that a rebuild's hold superseded, at the
    /// restore's end: the hold, which waits for it, then proceeds.
    fn end_superseded_claim(&self, module: &ModuleFullPath, registration: Registration) {
        let mut state = self.lock();
        let ended = Self::end_superseded_claim_locked(&mut state, module, registration);
        drop(state);
        if ended {
            self.notify_settled();
        }
    }

    /// Queue a claimed module for a typecheck from `continuation`
    /// ([`ModuleLoadClaim::register_fresh`]). The waiters that gathered on the
    /// claim stay and are released at its publication.
    fn queue_fresh_claim(
        &self,
        module: &ModuleFullPath,
        registration: Registration,
        continuation: SourceContinuation,
        delays_other: bool,
    ) {
        observability::record_module_event(
            SchedulerTraceTag::RegisterModuleRegister,
            module.as_ref(),
        );
        let mut state = self.lock();
        if state
            .modules
            .get(module)
            .is_some_and(|ms| ms.load_claim_open && ms.pending_reregistration.is_none())
            && Self::end_superseded_claim_locked(&mut state, module, registration)
        {
            drop(state);
            self.notify_settled();
            return;
        }
        let Some(ms) = state
            .modules
            .get_mut(module)
            .filter(|ms| ms.load_claim_open)
        else {
            return;
        };
        ms.load_claim_open = false;
        ms.cached_object_load = CachedObjectLoad::Absent;
        // A re-registration made while the load was claimed supersedes the
        // claim's source (`design/int/int.md` §7.1, rule 3).
        let pending = ms.pending_reregistration.take().flatten();
        ms.install_source(pending.unwrap_or(continuation));
        let pool = if delays_other {
            ModulePool::TypecheckFirst
        } else {
            ModulePool::TypecheckNext
        };
        Self::set_pool_locked(&mut state, module, pool);
        if delays_other {
            state.typecheck_first.push_back(module.clone());
        } else {
            state.typecheck_next.push_back(module.clone());
        }
        // `completion` too: a restore claim converted to a fresh load no
        // longer holds an object load the execution wait is parked on.
        drop(state);
        self.priority_work_available.notify_all();
        self.completion.notify_all();
    }

    /// End a claim as failed, unless something has already ended it.
    fn fail_load_claim(
        &self,
        module: &ModuleFullPath,
        registration: Registration,
        error: CranelispError,
    ) {
        let mut state = self.lock();
        if !state
            .modules
            .get(module)
            .is_some_and(|ms| ms.load_claim_open)
        {
            return;
        }
        // A re-registration made while the load was claimed gets its own
        // pass rather than the claim's failure (`design/int/int.md` §7.1,
        // rule 3).
        if let Some(ms) = state.modules.get_mut(module)
            && let Some(continuation) = ms.pending_reregistration.take()
        {
            let registration = ms.registration;
            Self::start_registration_locked(&mut state, module, continuation, registration);
            drop(state);
            self.priority_work_available.notify_all();
            return;
        }
        if Self::end_superseded_claim_locked(&mut state, module, registration) {
            drop(state);
            self.notify_settled();
            return;
        }
        Self::notify_module_failed_locked(&mut state, module, error);
        drop(state);
        self.notify_settled();
    }

    /// Register a module restored from cache with its object load held, as
    /// one claimed restore published at once.
    #[cfg(test)]
    #[must_use = "dropping the hold releases the object load at once"]
    pub fn register_module_cached(
        &self,
        module: ModuleFullPath,
        symbols: HashSet<Symbol>,
        declared_children: Vec<ModuleFullPath>,
    ) -> Option<CachedLoadHold<'_>> {
        match self.claim_module_load(&module, LoadRoute::RestoreWithObject) {
            LoadClaimAnswer::Won(claim) => claim
                .publish_restored(symbols, declared_children, None)
                .into_unended_hold(),
            LoadClaimAnswer::Lost => None,
        }
    }

    /// Lift the restorer's hold on a cached object load. Wakes priority
    /// workers, which may now claim the load, and `completion` waiters in
    /// [`Self::claim_or_await_cached_load`], which may claim it themselves.
    fn release_cached_load(&self, module: &ModuleFullPath) {
        let mut state = self.lock();
        if let Some(ms) = state.modules.get_mut(module)
            && ms.cached_object_load == CachedObjectLoad::Held
        {
            ms.cached_object_load = CachedObjectLoad::Released;
        }
        drop(state);
        self.priority_work_available.notify_all();
        self.completion.notify_all();
    }

    /// The one cached-object-load claim (`design/int/int.md` §7.1, *one load
    /// entry*), shared by the priority ladder and the macro recogniser.
    fn claim_cached_load_locked<'s>(
        &'s self,
        state: &mut SchedulerState,
        module: &ModuleFullPath,
    ) -> CachedLoadAnswer<'s> {
        let shutdown = state.shutdown;
        let Some(ms) = state.modules.get_mut(module) else {
            return CachedLoadAnswer::NoCachedLoad;
        };
        match ms.cached_load_state() {
            CachedLoadState::Loaded => CachedLoadAnswer::Loaded,
            CachedLoadState::NotCachedObject => CachedLoadAnswer::NoCachedLoad,
            CachedLoadState::Failed => CachedLoadAnswer::Refused(module_failed_error(module, ms)),
            _ if shutdown => CachedLoadAnswer::Refused(SchedulerError::InmemIncomplete {
                module: module.clone(),
            }),
            CachedLoadState::Held | CachedLoadState::Claimed => CachedLoadAnswer::Pending,
            CachedLoadState::Claimable => {
                ms.cached_object_load = CachedObjectLoad::Claimed;
                CachedLoadAnswer::Claimed(CachedLoadClaim {
                    scheduler: self,
                    module: module.clone(),
                    ended: false,
                })
            }
        }
    }

    /// Ask for `module`'s cached object load without waiting.
    #[cfg(test)]
    pub fn try_claim_cached_load(&self, module: &ModuleFullPath) -> CachedLoadAnswer<'_> {
        let mut state = self.lock();
        self.claim_cached_load_locked(&mut state, module)
    }

    /// Ask for `module`'s cached object load, waiting while it is held or
    /// claimed elsewhere. Never answers [`CachedLoadAnswer::Pending`]. The wait
    /// is bounded: a hold ends when its restorer's synchronous walk returns,
    /// and a claim ends when its load does, neither waiting on this caller.
    pub fn claim_or_await_cached_load(&self, module: &ModuleFullPath) -> CachedLoadAnswer<'_> {
        let mut state = self.lock();
        #[cfg(test)]
        let mut counted = false;
        loop {
            match self.claim_cached_load_locked(&mut state, module) {
                CachedLoadAnswer::Pending => {
                    #[cfg(test)]
                    if !counted {
                        counted = true;
                        state.claim_waits_parked += 1;
                        self.completion.notify_all();
                    }
                    state = self
                        .completion
                        .wait(state)
                        .unwrap_or_else(|e| e.into_inner());
                }
                settled => return settled,
            }
        }
    }

    /// Whether some cached-object load is still outstanding or has failed, by
    /// the classification the claim and the execution wait read. When it is
    /// not, no claim request can wait or refuse, so the macro recogniser
    /// skips its walk (`design/int/int.md` §7.1, *Load before clause
    /// execution*).
    pub(crate) fn has_unsettled_cached_load(&self) -> bool {
        self.lock().modules.values().any(|ms| {
            let load = ms.cached_load_state();
            load.is_outstanding() || load == CachedLoadState::Failed
        })
    }

    /// Wait at most `bound` for `parked` calls to
    /// [`Self::claim_or_await_cached_load`] to have parked, so a test knows
    /// its waiter is parked. Answers whether they did; a test row that needs
    /// the waiter parked fails rather than hangs when it never parks.
    #[cfg(test)]
    pub(crate) fn await_claim_waits_parked(
        &self,
        parked: usize,
        bound: std::time::Duration,
    ) -> bool {
        let deadline = std::time::Instant::now() + bound;
        let mut state = self.lock();
        while state.claim_waits_parked < parked {
            let Some(remaining) = deadline.checked_duration_since(std::time::Instant::now()) else {
                return false;
            };
            state = self
                .completion
                .wait_timeout(state, remaining)
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
        true
    }

    /// Wait until no load claim is open on `module`: it ended by the
    /// publication of a restore, a fresh load's queueing or a failure, or the
    /// module was never claimed (`design/int/int.md` §7.1, *The walk waits
    /// for a claimed table*). Every end of a claim wakes `completion`. The
    /// wait is bounded by the claimant section, which itself never waits; at
    /// shutdown it returns at once. The caller holds no symbol-table guard,
    /// because the claimant section takes table entries.
    pub(crate) fn wait_load_claim_ended(&self, module: &ModuleFullPath) {
        let mut state = self.lock();
        while !state.shutdown
            && state
                .modules
                .get(module)
                .is_some_and(|ms| ms.load_claim_open)
        {
            state = self
                .completion
                .wait(state)
                .unwrap_or_else(|e| e.into_inner());
        }
    }

    /// End a claimed load as failed, unless the module has since left the
    /// claimed state (a re-registration). Wakes every waiter.
    fn fail_claimed_load(&self, module: &ModuleFullPath, error: CranelispError) {
        let mut state = self.lock();
        let Some(ms) = state.modules.get_mut(module) else {
            return;
        };
        if ms.cached_load_state() != CachedLoadState::Claimed {
            return;
        }
        ms.cached_object_load = CachedObjectLoad::Released;
        Self::notify_module_failed_locked(&mut state, module, error);
        drop(state);
        self.priority_work_available.notify_all();
        self.completion.notify_all();
    }

    /// Wait until no load is in flight that can still run compiled code, then
    /// return the readiness that running compiled code requires
    /// (`design/int/int.md` §7.1, *No load in flight*): no cached-object load
    /// is held, claimable or claimed, and no module is queued, worked or
    /// blocked in a typecheck pool ([`ModulePool::is_in_flight`]).
    ///
    /// The one refusal is a failed cached load anywhere in the table, checked
    /// before anything in flight is waited for. It stands until that module is
    /// re-registered or a failed-module reset forgets it. A fresh module that
    /// fails, before or during the wait, has settled and refuses nothing. At
    /// shutdown, an outstanding load or a module in flight is returned as
    /// incomplete rather than waited for.
    ///
    /// The wait ends: a module in flight is driven by a priority worker or
    /// released by the sweep of the module it waits on, the eval thread's own
    /// module never leaves its terminal pool, and every transition out of an
    /// in-flight pool wakes `completion`. It lasts as long as the longest
    /// compile in flight. The caller must hold no symbol-table guard or REPL
    /// check-state lock: the loads it waits for take them.
    pub fn wait_execution_ready(&self) -> Result<ExecutionReadiness, SchedulerError> {
        let mut state = self.lock();
        #[cfg(test)]
        let mut counted = false;
        loop {
            if let Some((path, ms)) = state
                .modules
                .iter()
                .find(|(_, ms)| ms.cached_load_state() == CachedLoadState::Failed)
            {
                return Err(module_failed_error(path, ms));
            }
            let outstanding = state
                .modules
                .iter()
                .find(|(_, ms)| ms.cached_load_state().is_outstanding() || ms.pool.is_in_flight())
                .map(|(path, _)| path);
            match outstanding {
                None => return Ok(ExecutionReadiness { _private: () }),
                Some(module) if state.shutdown => {
                    return Err(SchedulerError::InmemIncomplete {
                        module: module.clone(),
                    });
                }
                Some(_) => {
                    #[cfg(test)]
                    if !counted {
                        counted = true;
                        state.execution_waits_parked += 1;
                        self.completion.notify_all();
                    }
                    state = self
                        .completion
                        .wait(state)
                        .unwrap_or_else(|e| e.into_inner());
                }
            }
        }
    }

    /// Wait until no load is outstanding and no module is in flight: the
    /// settle's wait (`design/int/s127-module-load-drive.md` §2.3). Unlike
    /// [`Self::wait_execution_ready`] it refuses nothing; the caller reads the
    /// settled pools. Returns at once at shutdown. The termination argument is
    /// `wait_execution_ready`'s, and so is the caller's obligation to hold no
    /// symbol-table guard.
    pub(crate) fn wait_no_load_in_flight(&self) {
        let mut state = self.lock();
        while !state.shutdown
            && state
                .modules
                .values()
                .any(|ms| ms.cached_load_state().is_outstanding() || ms.pool.is_in_flight())
        {
            state = self
                .completion
                .wait(state)
                .unwrap_or_else(|e| e.into_inner());
        }
    }

    /// Remove `module` from the scheduler in whatever pool it stands: the
    /// unload operation's scheduler step (`design/int/s127-module-load-drive.md`
    /// §2.6). The caller has settled the module, so nothing is in flight, and
    /// no module waits for it: this wakes nobody, so such a module would wait
    /// for ever.
    pub(crate) fn forget_module(&self, module: &ModuleFullPath) {
        self.drop_prelude_offence();
        let mut state = self.lock();
        #[cfg(debug_assertions)]
        if let Some((waiter, _)) = state.modules.iter().find(|(_, ms)| {
            ms.pool == ModulePool::TypecheckBlocked && ms.blocked_on.as_ref() == Some(module)
        }) {
            let waiter = waiter.clone();
            drop(state);
            panic!("module '{module}' is forgotten while '{waiter}' waits for it");
        }
        state.modules.remove(module);
        state.typecheck_first.retain(|m| m != module);
        state.typecheck_next.retain(|m| m != module);
        state.typecheck_done.retain(|m| m != module);
        state.loaded.remove(module);
    }

    /// How many calls to [`Self::wait_execution_ready`] have parked so far.
    #[cfg(test)]
    pub(crate) fn execution_waits_parked(&self) -> usize {
        self.lock().execution_waits_parked
    }

    /// Wait at most `bound` until `parked` calls to
    /// [`Self::wait_execution_ready`] have parked. Answers whether they did.
    /// The count rises under the lock that the parking wait releases, so a
    /// transition made after a `true` answer happens while the wait is parked
    /// and must wake it.
    #[cfg(test)]
    pub(crate) fn await_execution_waits_parked(
        &self,
        parked: usize,
        bound: std::time::Duration,
    ) -> bool {
        let deadline = std::time::Instant::now() + bound;
        let mut state = self.lock();
        while state.execution_waits_parked < parked {
            let Some(remaining) = deadline.checked_duration_since(std::time::Instant::now()) else {
                return false;
            };
            state = self
                .completion
                .wait_timeout(state, remaining)
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
        true
    }

    /// [`Self::register_module_cached`] for a restored module with no object
    /// (FIXME 0387).
    #[cfg(test)]
    pub fn register_module_cached_no_object(
        &self,
        module: ModuleFullPath,
        symbols: HashSet<Symbol>,
        declared_children: Vec<ModuleFullPath>,
    ) {
        if let LoadClaimAnswer::Won(claim) =
            self.claim_module_load(&module, LoadRoute::RestoreWithoutObject)
        {
            let none = claim
                .publish_restored(symbols, declared_children, None)
                .into_unended_hold();
            debug_assert!(
                none.is_none(),
                "invariant: a restore with no object has no hold"
            );
        }
    }

    /// Enter a just-registered cache-restored `module` into its pool
    /// (`design/int/int.md` §6.11, *A restored parent*). It is published and
    /// not terminal until its walk returns to [`Self::end_restore`], which
    /// fails it on a failed walk and otherwise waits on `declared_children`,
    /// none included; its in-memory completion is set only once it is
    /// terminal.
    fn enter_restored_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        declared_children: Vec<ModuleFullPath>,
    ) {
        if let Some(ms) = state.modules.get_mut(module) {
            ms.pool = ModulePool::TypecheckBlocked;
            ms.generation_published = true;
            ms.inmem_done = false;
            ms.awaited_children = Some(declared_children);
        }
    }

    /// [`PublishedRestore::end`] for a scheduler test that registers a
    /// restore without a restore value.
    #[cfg(test)]
    pub(crate) fn end_restore(&self, module: &ModuleFullPath, walk: &Result<(), CranelispError>) {
        self.finish_restore(module, walk);
    }

    /// End `module`'s restore once its walk has returned
    /// (`design/int/int.md` §6.11, *A restored parent*). After a walk that
    /// enrolled every declared child, the module completes when no child is
    /// still in flight and otherwise waits on them. After a failed walk, it
    /// fails with `walk`'s cause, in the words a compile of it gives: a child the walk did not enrol is not
    /// registered, so its readiness cannot be read. A no-op for a module that
    /// is not a restored parent awaiting its walk. Only a
    /// [`PublishedRestore`] ends a restore.
    fn finish_restore(&self, module: &ModuleFullPath, walk: &Result<(), CranelispError>) {
        let mut state = self.lock();
        let awaiting_walk = state.modules.get(module).is_some_and(|ms| {
            ms.pool == ModulePool::TypecheckBlocked
                && ms.awaited_children.is_some()
                && ms.blocked_on.is_none()
        });
        if awaiting_walk {
            match walk {
                Ok(()) => Self::advance_restored_parent_locked(&mut state, module),
                Err(cause) => {
                    let error = CranelispError::ModuleError {
                        message: wrapped_message(cause),
                        location: cause.location().clone(),
                    };
                    Self::notify_module_failed_locked(&mut state, module, error);
                }
            }
        }
        drop(state);
        self.notify_settled();
    }

    /// Move a restored `parent` on from its declared children: refuse it on a
    /// child that stands `Failed`, wait on the first child not yet terminal,
    /// or complete it when none is left.
    fn advance_restored_parent_locked(state: &mut SchedulerState, parent: &ModuleFullPath) {
        let children = state
            .modules
            .get(parent)
            .and_then(|ms| ms.awaited_children.clone())
            .unwrap_or_default();
        for child in &children {
            if let Err(error) =
                Self::refuse_failed_dependency_locked(state, parent, child, Span::SYNTHETIC)
            {
                Self::notify_module_failed_locked(state, parent, error);
                return;
            }
            if Self::signatures_ready_locked(state, child) {
                continue;
            }
            if let Some(ms) = state.modules.get_mut(parent) {
                ms.blocked_on = Some(child.clone());
            }
            if Self::fail_on_wait_cycle_locked(state, parent, Span::SYNTHETIC).is_ok() {
                Self::add_waiter_locked(
                    state,
                    child,
                    &Symbol::from("*"),
                    Waiter {
                        module: parent.clone(),
                        need: WaitKind::Typecheck,
                    },
                );
            }
            return;
        }
        if let Some(ms) = state.modules.get_mut(parent) {
            ms.awaited_children = None;
            ms.blocked_on = None;
            ms.inmem_done = matches!(
                ms.cached_object_load,
                CachedObjectLoad::Absent | CachedObjectLoad::Loaded
            );
        }
        observability::record_module_event(
            SchedulerTraceTag::ModuleStateTypechecked,
            parent.as_ref(),
        );
        Self::typecheck_done_locked(state, parent);
        Self::try_complete_locked(state, parent);
        state.settled_restorations.push(parent.clone());
    }

    /// Take the restored parents whose wait has ended since the last take,
    /// for the caller to run their publication or failure hook.
    pub(crate) fn take_settled_restorations(&self) -> Vec<ModuleFullPath> {
        std::mem::take(&mut self.lock().settled_restorations)
    }

    /// Re-register a module after its source file has changed.
    ///
    /// Clears the module's scheduler state and re-inserts it at
    /// TypecheckFirst for priority processing. Only modules in
    /// TypecheckDone, Complete, or Failed may be re-registered.
    /// Modules currently being typechecked (TypecheckWorking) are
    /// skipped — the watcher will catch the change on the next poll.
    ///
    /// Returns true if the module was re-registered, false if skipped.
    ///
    /// S78 packet model: `sexps` are the freshly-reparsed cluster forms,
    /// stored on the reset `ModuleState` so the worker that pops the
    /// re-registered work item (and any requeue) typechecks from the new
    /// source.
    ///
    /// Test-only, as [`Self::register_module`] is.
    #[cfg(test)]
    pub fn re_register_module(
        &self,
        module: &ModuleFullPath,
        sexps: std::sync::Arc<[Sexp]>,
    ) -> bool {
        self.re_register_module_continuation(module, SourceContinuation::source(sexps))
    }

    /// [`Self::re_register_module`] with the caller's continuation, so a
    /// reload carries whole-source provenance.
    #[cfg(test)]
    pub(crate) fn re_register_module_continuation(
        &self,
        module: &ModuleFullPath,
        continuation: SourceContinuation,
    ) -> bool {
        self.requeue_for_typecheck(module, Some(continuation))
    }

    /// Re-queue `module` for typecheck with no stored continuation, as a
    /// defensive dispatch would find it.
    #[cfg(test)]
    pub(crate) fn requeue_without_continuation(&self, module: &ModuleFullPath) -> bool {
        self.requeue_for_typecheck(module, None)
    }

    #[cfg(test)]
    fn requeue_for_typecheck(
        &self,
        module: &ModuleFullPath,
        continuation: Option<SourceContinuation>,
    ) -> bool {
        observability::record_module_event(SchedulerTraceTag::ReRegisterModule, module.as_ref());
        let mut state = self.lock();
        let Some(ms) = state.modules.get_mut(module) else {
            return false; // Unknown module.
        };

        // A re-registration never skips (`design/int/int.md` §7.1, *A pass
        // completes only its own registration*). It draws a new registration
        // at once, so every report the running pass makes is stale.
        let registration = next_registration();
        ms.registration = registration;
        if ms.running.is_some() || ms.load_claim_open {
            // A pass runs, or a load is claimed: the new continuation waits
            // for the pass's end report, or the claim's end, which dispatches
            // it (`design/int/int.md` §7.1, rule 6). A queued packet of the
            // earlier version is purged.
            ms.pending_reregistration = Some(continuation);
            state.typecheck_first.retain(|m| m != module);
            state.typecheck_next.retain(|m| m != module);
            return true;
        }
        match ms.pool {
            ModulePool::TypecheckWorking => {
                // Working with no pass running and no claim open: nothing
                // holds the module, so it is queued as a queued one.
            }
            ModulePool::TypecheckBlocked => {
                // The worker freed the module: requeue it as a queued one.
            }
            ModulePool::TypecheckFirst | ModulePool::TypecheckNext => {
                // Not yet claimed — remove from its queue and re-insert.
                state.typecheck_first.retain(|m| m != module);
                state.typecheck_next.retain(|m| m != module);
            }
            ModulePool::TypecheckDone | ModulePool::Complete | ModulePool::Failed => {
                // Remove from typecheck_done deque if present.
                state.typecheck_done.retain(|m| m != module);
            }
        }
        Self::start_registration_locked(&mut state, module, continuation, registration);

        // Wake priority workers.
        drop(state);
        self.priority_work_available.notify_all();
        true
    }

    /// Reset `module` for a fresh pass under `registration` and queue it at
    /// `TypecheckFirst`.
    ///
    /// Waiters are kept: other modules may still be waiting on this module's
    /// symbols. The watcher reload is **pool-driven but eval-synchronous**
    /// (S93, Invariant SW): a POOL worker re-typechecks the module with the
    /// uniform block/requeue discipline while the eval thread waits on
    /// `wait_inmem_complete_blocking`, so the eval thread holds no concurrent
    /// claim while the pool drives the reload.
    fn start_registration_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        continuation: Option<SourceContinuation>,
        registration: Registration,
    ) {
        Self::reset_registration_locked(state, module, continuation, registration);
        state.typecheck_first.push_back(module.clone());
    }

    /// Reset `module` for a fresh pass under `registration`, unqueued.
    fn reset_registration_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        continuation: Option<SourceContinuation>,
        registration: Registration,
    ) {
        // Clear cached-module flag so the module gets fresh JIT
        // compilation instead of stale `.o` loading (I-1).
        state.cached_modules.remove(module);
        if let Some(ms) = state.modules.get_mut(module) {
            let waiters = std::mem::take(&mut ms.waiters);
            let running = ms.running;
            let text = continuation.as_ref().and_then(|source| source.text.clone());
            *ms = ModuleState {
                pool: ModulePool::TypecheckFirst,
                waiters,
                jit_reserved: HashSet::new(),
                inmem_done: false,
                cached_object_load: CachedObjectLoad::Absent,
                object_working: false,
                object_done: false,
                // S101 R18: a new generation, so an in-flight nice-worker
                // write (claimed pre-reload) cannot mark the reloaded module
                // object-done with a pre-reload table.
                object_gen: next_object_generation(),
                object_claimed_gen: ms.object_claimed_gen,
                // Re-registration opens: the rebuild's publication closes.
                object_closed_gen: ms.object_closed_gen,
                object_held_on: None,
                error: None,
                // Source changed — the static closure must be re-walked.
                static_closure_memo: None,
                continuation,
                text,
                generation_started: false,
                blocked_on: None,
                structural_type_refusal: None,
                failure_dependencies: BTreeSet::new(),
                missing: Vec::new(),
                refusing_dependency: None,
                cycle_failure: None,
                generation_published: false,
                awaited_children: None,
                load_claim_open: false,
                registration,
                pending_reregistration: None,
                running,
                resume_at_end: None,
                rebuild_holding: false,
            };
        }
    }

    /// Whether a report of `module` under `registration` counts. A stale
    /// report counts for nothing; if a re-registration is pending, it
    /// dispatches the module afresh. Answers whether the caller must wake
    /// the priority workers.
    fn admit_report_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        registration: Registration,
    ) -> ReportAdmission {
        let Some(ms) = state.modules.get_mut(module) else {
            return ReportAdmission::Current;
        };
        if ms.registration == registration {
            return ReportAdmission::Current;
        }
        // A superseded pass's report counts for nothing; only its end report
        // dispatches the newer version (`design/int/int.md` §7.1, rule 6).
        ReportAdmission::Stale
    }

    /// End a claim whose registration a rebuild's hold superseded: the claim
    /// closes and nothing else is recorded, so the hold, which waits for it,
    /// installs the module's next generation. Answers whether it did.
    fn end_superseded_claim_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        registration: Registration,
    ) -> bool {
        let Some(ms) = state.modules.get_mut(module) else {
            return false;
        };
        if !ms.load_claim_open || ms.registration == registration {
            return false;
        }
        ms.load_claim_open = false;
        if ms.cached_object_load == CachedObjectLoad::Held {
            ms.cached_object_load = CachedObjectLoad::Absent;
        }
        true
    }

    /// The end report of the pool pass of `module` under `registration`,
    /// made once however the pass ended. It records no outcome. When the
    /// pass was superseded, the newer version is dispatched now, and not
    /// before (`design/int/int.md` §7.1, rule 6).
    pub(crate) fn end_pass(&self, module: &ModuleFullPath, registration: Registration) {
        let mut state = self.lock();
        let Some(ms) = state.modules.get_mut(module) else {
            drop(state);
            self.notify_settled();
            return;
        };
        if ms.running != Some(registration) {
            drop(state);
            self.notify_settled();
            return;
        }
        ms.running = None;
        let resumption = ms.resume_at_end.take();
        let mut dispatched = false;
        if ms.registration == registration {
            // A resumption woken while the pass ran is taken now.
            if let Some(queue) = resumption {
                match queue {
                    TypecheckQueue::First => state.typecheck_first.push_back(module.clone()),
                    TypecheckQueue::Next => state.typecheck_next.push_back(module.clone()),
                }
                dispatched = true;
            }
        } else if let Some(continuation) = ms.pending_reregistration.take() {
            let current = ms.registration;
            Self::start_registration_locked(&mut state, module, continuation, current);
            dispatched = true;
        }
        drop(state);
        if dispatched {
            self.priority_work_available.notify_all();
        }
        self.notify_settled();
    }

    /// The admission of a stale report of `module` under `registration`, or
    /// `None` when the report counts: it is current, or carries no
    /// registration because no pool pass made it.
    fn stale_report_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        registration: Option<Registration>,
    ) -> Option<ReportAdmission> {
        match Self::admit_report_locked(state, module, registration?) {
            ReportAdmission::Current => None,
            admission => Some(admission),
        }
    }

    /// Wake the priority workers when a stale report dispatched a pending
    /// re-registration.
    fn after_stale_report(&self, _admission: ReportAdmission) {}

    /// Take `module`'s registration for a rebuild (`design/int/int.md`
    /// §7.1, rule 5): draw a new registration and hold the module under it
    /// with no continuation, so no pass is dispatched for it and a drive
    /// that meets it finds it registered. Every pass already running is
    /// stale from here. [`Self::release_rebuild`] installs the source.
    ///
    /// The settle wait and the hold are one operation (§7.1, rule 5; S130
    /// band §1.3): the first critical section draws the registration, which
    /// supersedes a running pass and purges the module's queued packets, so
    /// no claim can be won from here. The hold then waits for that pass's end
    /// report, any open load claim and any cached load outstanding, and
    /// installs its registration's fresh state. The caller holds no table
    /// guard.
    pub(crate) fn hold_for_rebuild(&self, module: &ModuleFullPath) -> Registration {
        observability::record_module_event(SchedulerTraceTag::ReRegisterModule, module.as_ref());
        self.drop_prelude_offence();
        let mut state = self.lock();
        let registration = next_registration();
        let Some(ms) = state.modules.get_mut(module) else {
            let mut ms = ModuleState::new(ModulePool::TypecheckFirst, None);
            ms.registration = registration;
            state.modules.insert(module.clone(), ms);
            return registration;
        };
        ms.registration = registration;
        ms.pending_reregistration = None;
        ms.rebuild_holding = true;
        // Queued packets are purged; a cached load stays takeable, since the
        // hold waits for it to end.
        state.typecheck_first.retain(|m| m != module);
        state.typecheck_next.retain(|m| m != module);
        loop {
            let unsettled = state.modules.get(module).is_some_and(|ms| {
                ms.running.is_some()
                    || ms.load_claim_open
                    || ms.cached_load_state().is_outstanding()
            });
            if state.shutdown || !unsettled {
                break;
            }
            state = self
                .completion
                .wait(state)
                .unwrap_or_else(|e| e.into_inner());
        }
        if !state.modules.contains_key(module) {
            let mut ms = ModuleState::new(ModulePool::TypecheckFirst, None);
            ms.registration = registration;
            state.modules.insert(module.clone(), ms);
            return registration;
        }
        state.typecheck_first.retain(|m| m != module);
        state.typecheck_next.retain(|m| m != module);
        state.typecheck_done.retain(|m| m != module);
        Self::reset_registration_locked(&mut state, module, None, registration);
        registration
    }

    /// Whether `module` is held for a rebuild whose source is not yet
    /// installed: its fresh table stands with no `mod` form recorded until
    /// [`Self::release_rebuild`] (`design/int/s130-src-defects.md` §35 row 6f).
    pub(crate) fn awaits_rebuild_source(&self, module: &ModuleFullPath) -> bool {
        let state = self.lock();
        state.modules.get(module).is_some_and(|ms| {
            ms.pool == ModulePool::TypecheckFirst
                && ms.continuation.is_none()
                && !ms.load_claim_open
                && !ms.cached_load_state().is_outstanding()
                && !state.typecheck_first.contains(module)
        })
    }

    /// Release a rebuild's hold: queue `module` with `continuation` under
    /// `registration`, if that is still current. Answers whether it was.
    pub(crate) fn release_rebuild(
        &self,
        module: &ModuleFullPath,
        registration: Registration,
        continuation: SourceContinuation,
    ) -> bool {
        let mut state = self.lock();
        if !Self::is_current_locked(&state, module, registration) {
            return false;
        }
        if let Some(ms) = state.modules.get_mut(module) {
            ms.install_source(continuation);
        }
        state.typecheck_first.push_back(module.clone());
        drop(state);
        self.priority_work_available.notify_all();
        true
    }

    /// Fail a rebuild's held registration with `error`, if still current.
    pub(crate) fn fail_rebuild(
        &self,
        module: &ModuleFullPath,
        registration: Registration,
        error: CranelispError,
    ) {
        if self.is_current_registration(module, registration) {
            self.fail_generation(module, error);
        }
    }

    /// End a rebuild's held registration with nothing registered, as a
    /// refused rebuild leaves its module, if still current. A module waiting
    /// on the held one is released to drive it afresh.
    pub(crate) fn forget_rebuild(&self, module: &ModuleFullPath, registration: Registration) {
        let mut state = self.lock();
        if !Self::is_current_locked(&state, module, registration) {
            return;
        }
        Self::release_declaration_waiters_locked(&mut state, module);
        state.modules.remove(module);
        drop(state);
        self.priority_work_available.notify_all();
    }

    fn is_current_locked(
        state: &SchedulerState,
        module: &ModuleFullPath,
        registration: Registration,
    ) -> bool {
        state
            .modules
            .get(module)
            .is_some_and(|ms| ms.registration == registration)
    }

    /// How many times `module`'s object generation has closed so far.
    #[cfg(test)]
    pub(crate) fn object_closes(&self, module: &ModuleFullPath) -> usize {
        self.lock().closes.get(module).copied().unwrap_or(0)
    }

    /// Whether `module` is queued for a typecheck pass.
    #[cfg(test)]
    pub(crate) fn is_queued(&self, module: &ModuleFullPath) -> bool {
        let state = self.lock();
        state.typecheck_first.contains(module) || state.typecheck_next.contains(module)
    }

    /// `module`'s current registration.
    #[cfg(test)]
    pub(crate) fn registration_of(&self, module: &ModuleFullPath) -> Option<Registration> {
        self.lock().modules.get(module).map(|ms| ms.registration)
    }

    /// Whether `registration` is still `module`'s current one. An
    /// unregistered module has none to be stale against.
    pub(crate) fn is_current_registration(
        &self,
        module: &ModuleFullPath,
        registration: Registration,
    ) -> bool {
        self.lock()
            .modules
            .get(module)
            .is_none_or(|ms| ms.registration == registration)
    }

    // -----------------------------------------------------------------------
    // Priority Worker Interface (§6.2)
    // -----------------------------------------------------------------------

    /// Return the highest-priority work item, or None when no work available.
    ///
    /// Non-blocking: returns None immediately when all queues are empty.
    /// Used by the inline single-threaded worker loop (Steps 3-10).
    ///
    /// Checks the work lists in priority order:
    ///   1. Pop from typecheck_first -> Typecheck(module)
    ///   3. Pop from typecheck_next -> Typecheck(module)
    ///   4. Cache-hit JitCodegen for typecheck_done modules needing inmem load.
    ///
    /// (Level 2 — the priority codegen queue scan — was deleted in S76 W3.)
    pub fn take_priority_work(&self) -> Option<PriorityWork<'_>> {
        let mut state = self.lock();
        self.try_take_work_locked(&mut state)
    }

    /// Return the highest-priority work item, blocking if none available.
    ///
    /// Parks on `priority_work_available` condvar when no work is available,
    /// and only returns `None` when shutdown is signalled. Persistent
    /// priority workers (Sprint 57 Wave 4 G9) call this in their main loop
    /// and stay parked for the session lifetime — new modules may be
    /// registered at any time, so "no pending work" is not a terminal
    /// condition.
    ///
    /// Prior to Wave 4, this method also exited on `all_inmem_complete` so
    /// that scoped-thread workers could finish when the scope had no more
    /// work. Persistent workers invalidate that exit path: a session may be
    /// temporarily idle, then receive a new `register_module` /
    /// `reload_module` request, which must wake the parked worker.
    ///
    /// The inline single-threaded loop (`priority_worker_loop` in worker.rs)
    /// still uses the non-blocking `take_priority_work`.
    pub fn take_priority_work_blocking(&self) -> Option<PriorityWork<'_>> {
        let mut state = self.lock();
        loop {
            if state.shutdown {
                return None;
            }

            if let Some(work) = self.try_take_work_locked(&mut state) {
                return Some(work);
            }

            // No work available — park until woken by register_module,
            // unblock, notify_typecheck_done, or shutdown. We do NOT exit
            // on "all work complete" — see Wave 4 doc comment above.
            state = self
                .priority_work_available
                .wait(state)
                .unwrap_or_else(|e| e.into_inner());
        }
    }

    /// Whether a packet of `module` taken from `queue` starts a pass. One
    /// attempt is in flight per module (`design/int/int.md` §7.1, rules 5–6):
    /// a module the rebuild holds runs nothing, its packet purged, and a
    /// packet taken while the module's pass still runs is that pass's
    /// resumption, queued again by its end report.
    fn admit_take_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        queue: TypecheckQueue,
    ) -> bool {
        let Some(ms) = state.modules.get_mut(module) else {
            return true;
        };
        if ms.rebuild_holding {
            return false;
        }
        if ms.running.is_some() {
            ms.resume_at_end = Some(queue);
            return false;
        }
        true
    }

    /// Build a `PriorityWork::Typecheck` packet for a module popped off a
    /// typecheck queue: flip it to `TypecheckWorking`, emit the trace tag, and
    /// attach the module's stored cluster sexps (S78 packet model). If the
    /// module has no stored sexps (should not happen for a queued typecheck —
    /// `register_module`/`re_register_module` always store them, and requeue
    /// preserves them), an empty slice is attached so the worker surfaces an
    /// empty-cluster no-op rather than panicking.
    fn dispatch_typecheck_locked(
        state: &mut SchedulerState,
        module: ModuleFullPath,
    ) -> PriorityWork<'static> {
        Self::set_pool_locked(state, &module, ModulePool::TypecheckWorking);
        if let Some(ms) = state.modules.get_mut(&module) {
            ms.running = Some(ms.registration);
        }
        observability::record_module_event(
            SchedulerTraceTag::ModuleStateTypechecking,
            module.as_ref(),
        );
        let continuation = state
            .modules
            .get(&module)
            .and_then(|ms| ms.continuation.clone())
            .unwrap_or_else(|| SourceContinuation::source(Vec::new()));
        let generation_started = state
            .modules
            .get(&module)
            .is_some_and(|ms| ms.generation_started);
        let registration = state
            .modules
            .get(&module)
            .map_or(Registration(0), |ms| ms.registration);
        PriorityWork::Typecheck {
            module,
            continuation,
            generation_started,
            registration,
        }
    }

    /// Replace a blocked module's source continuation. Compilation candidates
    /// never enter scheduler state.
    pub fn set_source_continuation(
        &self,
        module: &ModuleFullPath,
        continuation: SourceContinuation,
        generation_started: bool,
    ) {
        self.set_source_continuation_as(None, module, continuation, generation_started);
    }

    /// [`Self::set_source_continuation`], reported by the pass of
    /// `registration`: a stale pass's continuation is discarded.
    pub(crate) fn set_source_continuation_as(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
        continuation: SourceContinuation,
        generation_started: bool,
    ) {
        let mut state = self.lock();
        if let Some(admission) = Self::stale_report_locked(&mut state, module, registration) {
            drop(state);
            self.after_stale_report(admission);
            return;
        }
        if let Some(module_state) = state.modules.get_mut(module) {
            module_state.continuation = Some(continuation);
            module_state.generation_started = generation_started;
        }
    }

    /// Try to take a work item from the priority ladder (locked).
    ///
    /// Shared implementation for both blocking and non-blocking variants.
    fn try_take_work_locked<'s>(&'s self, state: &mut SchedulerState) -> Option<PriorityWork<'s>> {
        if state.shutdown {
            return None;
        }

        // Level 1: TypecheckFirst, then Level 3: TypecheckNext. (Level 2, the
        // priority codegen queue, was deleted in S76 W3 — see PriorityWork.)
        for queue in [TypecheckQueue::First, TypecheckQueue::Next] {
            while let Some(module) = match queue {
                TypecheckQueue::First => state.typecheck_first.pop_front(),
                TypecheckQueue::Next => state.typecheck_next.pop_front(),
            } {
                if Self::admit_take_locked(state, &module, queue) {
                    return Some(Self::dispatch_typecheck_locked(state, module));
                }
            }
        }

        // Level 4: load a cached module's object. The claim rides on the work
        // item; only its completion sets `inmem_done`, so
        // `wait_inmem_complete` never passes a load still in flight.
        let claimable = state.typecheck_done.iter().find_map(|module| {
            state
                .modules
                .get(module)
                .filter(|ms| ms.cached_load_state() == CachedLoadState::Claimable)
                .map(|_| module.clone())
        });
        if let Some(module) = claimable
            && let CachedLoadAnswer::Claimed(claim) = self.claim_cached_load_locked(state, &module)
        {
            return Some(PriorityWork::JitCodegen(claim));
        }

        None
    }

    // `notify_symbol_typechecked` (the per-symbol signature-readiness path) was
    // RETIRED in S93 (`signature-body-prepass.md` §6 net-neutral subtraction).
    // Every live `block_for_typecheck` registers a `"*"` whole-module waiter
    // satisfied by `notify_typecheck_done`'s sweep — the per-symbol notify
    // matched no waiter and was a no-op in the live pipeline. The module-atomic
    // signature barrier (Invariant PP) is the single signature-readiness
    // protocol; keeping a second one was a Principle 7 violation.

    /// Typechecking needs a symbol from another module that hasn't
    /// been typechecked yet. Moves the current module to TypecheckBlocked.
    /// Adds a WaitKind::Typecheck waiter on the target symbol.
    /// Sets `blocked_on` for cycle detection.
    ///
    /// Returns Err if a circular dependency is detected.
    /// Immediately re-queue a module that was just blocked on an
    /// already-satisfied dependency.
    ///
    /// Used by the FQ-auto-load path (FIXME 0268): when an FQ reference names a
    /// module that is **already loaded** (e.g. a cache hit, or a peer form
    /// already imported it), the referencing module is registered as
    /// `TypecheckBlocked` via [`block_for_typecheck`] for resume-state
    /// uniformity, but there is no future `notify_typecheck_done(dep)` sweep to
    /// re-queue it (the dep finished before the block was recorded). This drives
    /// the same `try_unblock` sweep `notify_typecheck_done` performs, clearing
    /// the `blocked_on` edge and re-queuing the waiter.
    pub fn unblock_module(&self, module: &ModuleFullPath) {
        self.unblock_module_as(None, module);
    }

    /// [`Self::unblock_module`], reported by the pass of `registration`: a
    /// stale pass unblocks nothing.
    pub(crate) fn unblock_module_as(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
    ) {
        let mut state = self.lock();
        if let Some(admission) = Self::stale_report_locked(&mut state, module, registration) {
            drop(state);
            self.after_stale_report(admission);
            return;
        }
        if let Some(ms) = state.modules.get_mut(module) {
            ms.blocked_on = None;
        }
        Self::try_unblock_locked(&mut state, module);
        drop(state);
        self.priority_work_available.notify_all();
    }

    /// Fail `module`'s attempt with `dependency`'s recorded error when
    /// `dependency` stands `Failed`, recording it as `module`'s failure
    /// dependency (`design/int/int.md` §6.11, Pass-0 fail-fast). `Ok` otherwise.
    pub(crate) fn refuse_failed_dependency(
        &self,
        module: &ModuleFullPath,
        dependency: &ModuleFullPath,
        ref_span: Span,
    ) -> Result<(), CranelispError> {
        self.refuse_failed_dependency_as(None, module, dependency, ref_span)
    }

    /// [`Self::refuse_failed_dependency`], made by the pass of
    /// `registration`. A stale pass is still refused, so it stops, but
    /// records nothing on the registration that superseded it
    /// (`design/int/int.md` §7.1, rule 2).
    pub(crate) fn refuse_failed_dependency_as(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
        dependency: &ModuleFullPath,
        ref_span: Span,
    ) -> Result<(), CranelispError> {
        let mut state = self.lock();
        if let Some(admission) = Self::stale_report_locked(&mut state, module, registration) {
            let refusal = Self::failed_dependency_error_locked(&state, dependency, ref_span);
            drop(state);
            self.after_stale_report(admission);
            return refusal.map_or(Ok(()), Err);
        }
        Self::refuse_failed_dependency_locked(&mut state, module, dependency, ref_span)
    }

    fn refuse_failed_dependency_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        dependency: &ModuleFullPath,
        ref_span: Span,
    ) -> Result<(), CranelispError> {
        let Some(error) = Self::failed_dependency_error_locked(state, dependency, ref_span) else {
            return Ok(());
        };
        Self::record_refusal_locked(state, module, dependency);
        Err(error)
    }

    /// The refusal `dependency` gives `module` if it stands `Failed`.
    fn failed_dependency_error_locked(
        state: &SchedulerState,
        dependency: &ModuleFullPath,
        ref_span: Span,
    ) -> Option<CranelispError> {
        let ms = state
            .modules
            .get(dependency)
            .filter(|ms| ms.pool == ModulePool::Failed)?;
        // `CranelispError` is not `Clone`; rebuild it as the failed-module
        // report every wait gives, located at the dependency's own fault, its
        // file included (`design/int/int.md` §6.11, Diagnostic). `ref_span`
        // locates it only when the dependency recorded no error.
        Some(if ms.error.is_some() {
            CranelispError::from(module_failed_error(dependency, ms))
        } else {
            CranelispError::ModuleError {
                message: format!("module '{dependency}' failed to load"),
                location: ErrorLocation::from_span_file(ref_span, None),
            }
        })
    }

    pub fn block_for_typecheck(
        &self,
        module: &ModuleFullPath,
        needed_module: &ModuleFullPath,
        needed_symbol: &Symbol,
        ref_span: Span,
    ) -> Result<(), CranelispError> {
        self.block_for_typecheck_as(None, module, needed_module, needed_symbol, ref_span)
    }

    /// [`Self::block_for_typecheck`], reported by the pass of `registration`:
    /// a stale pass's block counts for nothing (`design/int/int.md` §7.1).
    pub(crate) fn block_for_typecheck_as(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
        needed_module: &ModuleFullPath,
        needed_symbol: &Symbol,
        ref_span: Span,
    ) -> Result<(), CranelispError> {
        observability::record_module_event(SchedulerTraceTag::ModuleStateBlocked, module.as_ref());
        let mut state = self.lock();
        if let Some(admission) = Self::stale_report_locked(&mut state, module, registration) {
            drop(state);
            self.after_stale_report(admission);
            return Ok(());
        }

        // I3 fail-fast (0571.2): a `Failed` module never reaches a terminal
        // typecheck pool, so no future `notify_typecheck_done` sweep would wake
        // a waiter registered on it — `module` would park in `TypecheckBlocked`
        // forever (the pool-path analogue of the hang `await_signature_barrier`'s
        // closure-Failed fast-path closes for the eval waiter).
        Self::refuse_failed_dependency_locked(&mut state, module, needed_module, ref_span)?;

        // S93 Invariant PP — lost-wakeup Blocker fix (mirror
        // `block_on_first_unready_closure_member`'s atomic check-and-act). The
        // per-import FQ-dependency discovery path (`dependency.rs` —
        // `handle_import` / `handle_export` / `drive_module_dep` /
        // `drive_submodule`) calls `register_module(dep, …, true)` (which enqueues
        // `dep` and fires `priority_work_available`) and THEN `block_dep` → here.
        // BETWEEN those two calls a priority worker can pop `dep`, typecheck it to
        // terminal, and run `notify_typecheck_done(dep)` — whose waiter-sweep finds
        // NO waiter for `module` yet. If we then UNCONDITIONALLY register `module`
        // as a waiter on the now-terminal `dep`, no future
        // `notify_typecheck_done(dep)` will ever fire again → `module` is stranded
        // in `TypecheckBlocked` forever (the intermittent 30 s hang). This is the
        // SAME class S93 closed for the body-boundary barrier; the discovery path
        // was never converted — closing it here.
        //
        // The cure: BEFORE registering the waiter, re-check (under THIS single
        // lock — no release between the check and the act) whether `needed_module`
        // has already published its signatures (gone terminal, per
        // `signatures_ready_locked` — the same predicate the body-boundary gate
        // uses). If so, do NOT register a dead waiter; instead requeue `module`
        // immediately via the existing `try_unblock_locked` path (exactly what the
        // already-loaded / cache-hit arms of `drive_module_dep` do with
        // `unblock_module`), so a worker re-drives `module` against the now-larger
        // live state and proceeds. With the scan and the act under one lock,
        // `notify_typecheck_done(needed_module)` either ran entirely before this
        // call (the check sees it terminal and requeues) or runs entirely after
        // (it sweeps the waiter this call registers below) — there is no gap.
        //
        // A module that is neither registered nor loaded answers *ready* to
        // that predicate, but no load of it is in progress, so a retry would
        // ask the same question again: it is refused
        // (`design/int/s130-src-defects.md` §20.3).
        //
        // Only the whole-module (`"*"`) waiter — the sole production form (every
        // `dependency.rs` caller passes `"*"`) — gets the terminal-requeue: a
        // terminal `needed_module`, or one whose generation has published
        // (`design/int/int.md` §6.11, Declaration readiness), has published ALL
        // its symbols, so a `"*"` waiter is definitively satisfiable. The specific-symbol form is
        // test-only and keeps the register-a-waiter behaviour.
        let whole_module = needed_symbol.as_ref() == "*";
        if whole_module
            && !state.modules.contains_key(needed_module)
            && !state.loaded.contains(needed_module)
        {
            let refusal = SchedulerError::NotLoaded {
                module: needed_module.clone(),
            };
            return Err(CranelispError::ModuleError {
                message: refusal.to_string(),
                location: ErrorLocation::from_span(ref_span),
            });
        }
        if whole_module && Self::ready_for_declaration_locked(&state, needed_module) {
            // Clear any stale edge, move to TypecheckBlocked so
            // `try_unblock_locked`'s `pool == TypecheckBlocked` precondition holds,
            // then immediately requeue (→ TypecheckFirst/Next). Mirrors
            // `unblock_module`, inlined under this lock.
            if let Some(ms) = state.modules.get_mut(module) {
                ms.blocked_on = None;
            }
            Self::set_pool_locked(&mut state, module, ModulePool::TypecheckBlocked);
            Self::try_unblock_locked(&mut state, module);
            drop(state);
            self.priority_work_available.notify_all();
            return Ok(());
        }

        Self::set_pool_locked(&mut state, module, ModulePool::TypecheckBlocked);

        // Record the forward edge for cycle detection.
        if let Some(ms) = state.modules.get_mut(module) {
            ms.blocked_on = Some(needed_module.clone());
        }

        // Check for cycles before adding the waiter. M2 (0571.2): attribute the
        // circular-dependency error to the REFERENCE site (the FQ/import ref
        // that closed the cycle), not the `Span::SYNTHETIC` module head.
        Self::fail_on_wait_cycle_locked(&mut state, module, ref_span)?;

        Self::add_waiter_locked(
            &mut state,
            needed_module,
            needed_symbol,
            Waiter {
                module: module.clone(),
                need: WaitKind::Typecheck,
            },
        );
        Ok(())
    }

    /// All forms in the module have been typechecked.
    /// Moves module from TypecheckWorking to TypecheckDone.
    ///
    /// Sweeps all remaining WaitKind::Typecheck waiters on this module
    /// and unblocks them. This handles glob imports where the waiter
    /// blocked on "*" and needs the whole module done.
    pub fn notify_typecheck_done(&self, module: &ModuleFullPath) {
        observability::record_module_event(
            SchedulerTraceTag::ModuleStateTypechecked,
            module.as_ref(),
        );
        let mut state = self.lock();
        Self::typecheck_done_locked(&mut state, module);
        drop(state);
        self.notify_settled();
    }

    /// A worker's source pass on `module` is complete: its definitions are
    /// published and its in-memory code for `names` is live
    /// (`design/int/int.md` §6.1.2). Under ONE acquisition of the lock this
    /// releases the pass's JIT reservations, sets in-memory completion, moves
    /// the pool to `TypecheckDone` and sweeps the typecheck waiters, so no
    /// thread can observe in-memory completion while the pass is still
    /// `TypecheckWorking`. Dependents still see in-memory completion before
    /// `TypecheckDone`. In-memory completion therefore implies a terminal
    /// pool.
    pub fn notify_source_pass_ready(&self, module: &ModuleFullPath, names: &[Symbol]) {
        self.notify_source_pass_ready_as(None, module, names);
    }

    /// [`Self::notify_source_pass_ready`], reported by the pass of
    /// `registration`: a stale pass completes nothing.
    pub(crate) fn notify_source_pass_ready_as(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
        names: &[Symbol],
    ) {
        observability::record_module_event(
            SchedulerTraceTag::ModuleStateTypechecked,
            module.as_ref(),
        );
        let mut state = self.lock();
        if let Some(admission) = Self::stale_report_locked(&mut state, module, registration) {
            drop(state);
            self.after_stale_report(admission);
            return;
        }
        let Some(ms) = state.modules.get_mut(module) else {
            return;
        };
        for name in names {
            ms.jit_reserved.remove(name);
        }
        ms.inmem_done = true;
        Self::typecheck_done_locked(&mut state, module);
        drop(state);
        self.notify_settled();
    }

    /// Move a registered `module` to `TypecheckDone` and sweep its typecheck
    /// waiters. Modules not registered with the scheduler (e.g. the REPL
    /// entry module in Additive mode) are skipped, so the `typecheck_done`
    /// deque cannot grow unbounded. (Keyed on `contains_key`, not the module
    /// name — the entry module's name is the CLI target, per S78 §1.)
    fn typecheck_done_locked(state: &mut SchedulerState, module: &ModuleFullPath) {
        if !state.modules.contains_key(module) {
            return;
        }
        Self::set_pool_locked(state, module, ModulePool::TypecheckDone);
        // The generation's typecheck has settled and everything it publishes
        // is published, so it closes (`design/int/int.md` §7.7, step 2). A
        // generation with no live publication, such as a module whose forms
        // compile nothing, is closed here or never.
        if let Some(ms) = state.modules.get_mut(module) {
            ms.object_closed_gen = ms.object_gen;
        }
        // Phase-A barrier (S93): the terminal pool transition IS the signature
        // publication edge. It runs post-`finalize_cluster` (the cluster's Defs
        // are already installed in `symbol_tables[module]`), so
        // `pool → TypecheckDone` happens-after publication — the barrier
        // predicate (`signatures_ready_locked`) reads the pool directly, with no
        // separate bit. Waking `completion` releases any barrier waiter.
        state.typecheck_done.push_back(module.clone());

        // Sweep: collect all modules waiting for typecheck on any symbol
        // in this module, then clear those waiters and unblock.
        let all_waiters: Vec<ModuleFullPath> = if let Some(ms) = state.modules.get_mut(module) {
            let waiters: Vec<ModuleFullPath> = ms
                .waiters
                .values()
                .flat_map(|ws| ws.iter())
                .filter(|w| w.need == WaitKind::Typecheck)
                .map(|w| w.module.clone())
                .collect();
            // Remove typecheck waiters (keep codegen waiters).
            ms.waiters.retain(|_, ws| {
                ws.retain(|w| w.need != WaitKind::Typecheck);
                !ws.is_empty()
            });
            waiters
        } else {
            Vec::new()
        };

        // Unblock each waiting module and clear its blocked_on edge.
        for waiter_module in all_waiters {
            if let Some(ws) = state.modules.get_mut(&waiter_module) {
                ws.blocked_on = None;
            }
            Self::try_unblock_locked(state, &waiter_module);
        }
    }

    /// Wake everything a `TypecheckDone` transition may release: nice workers
    /// get object codegen, priority workers may have unblocked modules, and
    /// `completion` wakes in-memory waiters, the barrier and callers of
    /// [`Self::wait_module_typecheck_settled`].
    fn notify_settled(&self) {
        self.priority_work_available.notify_all();
        self.object_work_available.notify_all();
        self.completion.notify_all();
    }

    /// Block until `module` is NOT in a transient typecheck state
    /// (`TypecheckWorking` / `TypecheckBlocked`) — i.e. a worker is not
    /// currently mid-pass on it. Returns when the module has settled into a
    /// queued (`TypecheckFirst`/`TypecheckNext`) or terminal
    /// (`TypecheckDone`/`Complete`/`Failed`) pool, or when the module is
    /// unknown / shutdown is signalled.
    ///
    /// A reload calls this before re-registering, because
    /// `re_register_module` refuses a module a worker is mid-pass on, and it
    /// also waits out `TypecheckBlocked`. In-memory completion already implies
    /// a terminal pool (`design/int/int.md` §6.1.2), so a caller that waited
    /// for it finds the module settled.
    ///
    /// It also waits out the module's cached load while it is held, claimable
    /// or claimed (*A reload waits out the cached load*, §7.1), so no stale
    /// load can publish into the table a reload installs next. The caller must
    /// hold no symbol-table guard or check-state lock: the load takes them.
    pub fn wait_module_typecheck_settled(&self, module: &ModuleFullPath) {
        let mut state = self.lock();
        loop {
            if state.shutdown {
                return;
            }
            let Some(ms) = state.modules.get(module) else {
                return; // Unknown module — nothing to wait on.
            };
            let mid_pass = matches!(
                ms.pool,
                ModulePool::TypecheckWorking | ModulePool::TypecheckBlocked
            );
            if !mid_pass && !ms.cached_load_state().is_outstanding() {
                return; // Settled (queued or terminal, no load outstanding).
            }
            state = self
                .completion
                .wait(state)
                .unwrap_or_else(|e| e.into_inner());
        }
    }

    /// A module has failed (parse, type, macro, or codegen error).
    /// Moves module to Failed. Stores the error. Cascades failure
    /// to any modules in TypecheckBlocked waiting on this module's symbols.
    pub fn notify_module_failed(&self, module: &ModuleFullPath, error: CranelispError) {
        self.notify_module_failed_as(None, module, error);
    }

    /// [`Self::notify_module_failed`], reported by the pass of
    /// `registration`: a stale pass's failure fails nothing.
    pub(crate) fn notify_module_failed_as(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
        error: CranelispError,
    ) {
        let mut state = self.lock();
        if let Some(admission) = Self::stale_report_locked(&mut state, module, registration) {
            drop(state);
            self.after_stale_report(admission);
            return;
        }
        Self::notify_module_failed_locked(&mut state, module, error);

        // Wake condvars — failed modules affect completion checks, and an
        // object pass held on the failed module becomes claimable.
        drop(state);
        self.priority_work_available.notify_all();
        self.object_work_available.notify_all();
        self.completion.notify_all();
    }

    /// JIT codegen of one symbol is complete: release its reservation. This
    /// never sets in-memory completion, which only a whole pass sets
    /// ([`Self::notify_source_pass_ready`]) or a cached object load.
    pub fn notify_inmem_codegen_complete(&self, module: &ModuleFullPath, symbol: &Symbol) {
        let mut state = self.lock();
        if let Some(ms) = state.modules.get_mut(module) {
            ms.jit_reserved.remove(symbol);
            Self::try_complete_locked(&mut state, module);
        }
        drop(state);
        self.completion.notify_all();
    }

    /// Batch-mark multiple symbols as inmem-codegenned: a cached object load
    /// completed ([`CachedLoadClaim::complete_loaded`]). The claim ends in
    /// the same step that sets `inmem_done`.
    ///
    /// The completion acts only while the module is still claimed
    /// (`design/int/int.md` §7.1, *A claim ends inside its registration*): a
    /// re-registration or a failure has left it with no claim, so a load that
    /// ends afterwards marks nothing in memory and touches no reservation.
    fn notify_inmem_codegen_batch_complete(&self, module: &ModuleFullPath, symbols: &[Symbol]) {
        let mut state = self.lock();
        let Some(ms) = state.modules.get_mut(module) else {
            return;
        };
        if ms.cached_load_state() != CachedLoadState::Claimed {
            drop(state);
            self.completion.notify_all();
            return;
        }
        for sym in symbols {
            ms.jit_reserved.remove(sym);
        }
        // Neither a restored parent still waiting on its children nor one a
        // child refused is complete in memory (§6.1.2).
        ms.inmem_done = ms.pool.is_terminal_typecheck();
        ms.cached_object_load = CachedObjectLoad::Loaded;
        // Evaluate waiter satisfaction for codegen waiters. This may requeue
        // blocked waiter modules into the typecheck queues via
        // `try_unblock_locked` (priority work), so `priority_work_available`
        // must be signalled alongside `completion` below — a requeue without a
        // priority-worker wake is a lost wakeup.
        Self::satisfy_codegen_waiters_batch_locked(&mut state, module, symbols);
        Self::try_complete_locked(&mut state, module);
        // Wake callers waiting for inmem completion, AND priority workers in
        // case the waiter sweep requeued typecheck work.
        drop(state);
        self.priority_work_available.notify_all();
        self.completion.notify_all();
    }

    // -----------------------------------------------------------------------
    // Nice Worker Interface (§6.3)
    // -----------------------------------------------------------------------

    /// Return a TypecheckDone module with `object_done == false` and
    /// `object_working == false`. Marks the returned module as
    /// `object_working = true` to prevent double-claim by concurrent
    /// nice workers.
    ///
    /// Parks on `object_work_available` condvar when no work is available.
    /// Returns None on shutdown.
    pub fn take_object_codegen(&self) -> Option<ModuleFullPath> {
        let mut state = self.lock();
        loop {
            if state.shutdown {
                return None;
            }
            if let Some(module) = Self::claim_object_work_locked(&mut state) {
                return Some(module);
            }
            // No work available — park until woken.
            state = self
                .object_work_available
                .wait(state)
                .unwrap_or_else(|poisoned| poisoned.into_inner());
        }
    }

    /// Non-blocking object-codegen claim (S91 — the nice-worker index
    /// interleave). Returns a claimed TypecheckDone module needing object
    /// codegen, or `None` immediately if there is none (NEVER parks). Used by
    /// the nice-worker loop to prefer object codegen, then fall to index work
    /// when no object work is pending (object codegen first, index in the slack
    /// — `design/int/agent.md §25.5` / R17). Returns `None` on shutdown.
    pub fn try_take_object_codegen(&self) -> Option<ModuleFullPath> {
        self.try_claim_object_pass().map(|claim| claim.module)
    }

    /// Non-blocking object-pass claim, carrying the generation it was
    /// claimed at (`design/int/int.md` §7.7). `None` on shutdown or when
    /// nothing is claimable.
    pub(crate) fn try_claim_object_pass(&self) -> Option<ObjectClaim> {
        let mut state = self.lock();
        if state.shutdown {
            return None;
        }
        let module = Self::claim_object_work_locked(&mut state)?;
        let generation = state.modules.get(&module)?.object_gen;
        Some(ObjectClaim { module, generation })
    }

    /// The module's current object generation, if it is registered.
    pub(crate) fn object_generation(&self, module: &ModuleFullPath) -> Option<u64> {
        self.lock().modules.get(module).map(|ms| ms.object_gen)
    }

    /// Open a new object generation for `module` before its table or source
    /// hash changes (`design/int/int.md` §7.7, step 2): a pass claimed
    /// earlier sees its snapshot superseded, and no claim is granted until
    /// the generation closes. The token is the proof every mutation of the
    /// table or hash requires, so a mutation cannot be written before its
    /// open. An unregistered module has no generation to open; its token
    /// opens nothing, and nothing can be claimed for it.
    pub(crate) fn open_object_generation(&self, module: &ModuleFullPath) -> OpenGeneration {
        let mut state = self.lock();
        let Some(ms) = state.modules.get_mut(module) else {
            return OpenGeneration {
                module: module.clone(),
                generation: None,
                was_closed: false,
            };
        };
        let was_closed = ms.object_closed_gen == ms.object_gen;
        ms.object_gen = next_object_generation();
        OpenGeneration {
            module: module.clone(),
            generation: Some(ms.object_gen),
            was_closed,
        }
    }

    /// Whether the generation of the module `open` names is open: the state
    /// a mutation under it requires (`design/int/int.md` §7.7, *One writer
    /// per module*). A later open that changed nothing may have superseded
    /// the token itself, which is safe while the generation stays open. An
    /// unregistered module has no generation to close.
    pub(crate) fn holds(&self, open: &OpenGeneration) -> bool {
        self.lock()
            .modules
            .get(&open.module)
            .is_none_or(|ms| ms.object_closed_gen != ms.object_gen)
    }

    /// Park a nice worker until object-codegen work, index work, or shutdown may
    /// be available (S91 — the index interleave). Parks on the
    /// `object_work_available` condvar (woken by `register_module*`,
    /// `wake_object_workers`, the index-enqueue wake, and `shutdown`). Returns
    /// `false` on shutdown (the worker should exit), `true` otherwise (re-scan).
    pub fn park_nice_worker(&self) -> bool {
        let state = self.lock();
        if state.shutdown {
            return false;
        }
        // S95 window-#2 lost-wakeup fix (mirror the S93/Invariant-PP window-#1
        // discipline — re-check the predicate UNDER THIS LOCK before parking, no
        // lost signal). The nice-worker loop's non-blocking `try_take_object_codegen`
        // and this park are TWO separate lock acquisitions (the S91 index
        // interleave). A `notify_typecheck_done` that, under the state lock, pushed
        // a module to `typecheck_done` (object_done == false) AND fired
        // `object_work_available.notify_all()` in the GAP between those two
        // acquisitions delivers its notify to an empty waiter set — it is LOST,
        // and the about-to-park nice worker then `wait`s forever. The module
        // strands in `TypecheckDone` with `object_done == false`, and the eval
        // thread's `wait_object_complete` (REPL `.o` cache-persist / `--link`
        // hot flush) hangs on it (the intermittent oversubscription hang, pinned
        // via the SIGUSR1 dump: `[TypecheckDone] user object_done=false` with the
        // nice worker parked). Re-scanning here closes the window: the push+notify
        // in `notify_typecheck_done` and this scan are serialized on the state
        // lock, so EITHER this scan observes the pending work (return `true`, the
        // loop re-iterates and `try_take_object_codegen` claims it) OR the notify
        // arrives after we begin `wait` below and wakes us. There is no gap.
        if Self::has_pending_object_work_locked(&state) {
            return true;
        }
        let state = self
            .object_work_available
            .wait(state)
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        !state.shutdown
    }

    /// Whether any `TypecheckDone` module still needs object codegen — the
    /// claim scan's own predicate, so [`Self::park_nice_worker`] can re-check
    /// it under the lock before parking (the S95 window-#2 lost-wakeup fix).
    fn has_pending_object_work_locked(state: &SchedulerState) -> bool {
        Self::next_object_work_locked(state).is_some()
    }

    /// The first `TypecheckDone` module whose object pass is claimable: not
    /// done, not claimed by a nice worker, and not held on a member that has
    /// yet to publish (`design/int/int.md` §7.6.4, *Deferral*).
    fn next_object_work_locked(state: &SchedulerState) -> Option<ModuleFullPath> {
        state
            .typecheck_done
            .iter()
            .find(|module| {
                state.modules.get(*module).is_some_and(|ms| {
                    !ms.object_done
                        && !ms.object_working
                        && ms.object_closed_gen == ms.object_gen
                        && ms
                            .object_held_on
                            .as_ref()
                            .is_none_or(|member| Self::has_published_locked(state, member))
                })
            })
            .cloned()
    }

    /// Claim the next claimable object pass, snapshotting the staleness
    /// generation (S101 R18 lost-update fix) and releasing any hold.
    fn claim_object_work_locked(state: &mut SchedulerState) -> Option<ModuleFullPath> {
        let module = Self::next_object_work_locked(state)?;
        if let Some(ms) = state.modules.get_mut(&module) {
            ms.object_working = true;
            ms.object_claimed_gen = ms.object_gen;
            ms.object_held_on = None;
        }
        Some(module)
    }

    /// Re-enqueue a module for nice-worker object codegen after its live
    /// symbol table changed (S101 R18 fix — the deterministic final persist).
    ///
    /// Called by the session after every defining REPL turn
    /// (`regenerate_backing_file`) and by the dependent-recompilation
    /// transaction for each touched module: clears `object_done` so the
    /// `.o`/`.meta.json` pair is rewritten from the CURRENT live table, and
    /// wakes the nice workers. The `/quit` path's existing
    /// `wait_object_complete` then genuinely waits for the rewrite, making
    /// the post-quit `.meta` deterministically reflect the last defining
    /// turns (spine §5.6 pin (ii) — faithful write after every
    /// redefinition; formerly the rewrite depended on an incidental
    /// watcher-reload race and was abandoned at shutdown).
    ///
    /// This is the close of `design/int/int.md` §7.7, step 2: the module's
    /// current generation is settled and may be claimed. Every change to the
    /// table or hash opened a newer generation first
    /// ([`Self::open_object_generation`]), so a pass claimed before the
    /// change is superseded and leaves the module not done.
    ///
    /// No-op for modules the scheduler doesn't know. A module whose typecheck
    /// has not reached a terminal pool is closed but not queued: nothing
    /// coherent to persist yet, and its typecheck's completion queues it.
    pub fn mark_object_stale(&self, module: &ModuleFullPath) {
        let generation = self.lock().modules.get(module).map(|ms| ms.object_gen);
        if let Some(generation) = generation {
            self.close_object_generation(module, generation);
        }
    }

    /// Whether `module`'s current object generation is closed.
    #[cfg(test)]
    pub(crate) fn is_object_generation_closed(&self, module: &ModuleFullPath) -> bool {
        self.lock()
            .modules
            .get(module)
            .is_some_and(|ms| ms.object_closed_gen == ms.object_gen)
    }

    /// Close `module`'s object generation if `generation` is still its
    /// current one; otherwise do nothing (`design/int/int.md` §7.7, *A close
    /// settles only its own generation*).
    fn close_object_generation(&self, module: &ModuleFullPath, generation: u64) {
        let mut state = self.lock();
        let Some(ms) = state
            .modules
            .get_mut(module)
            .filter(|ms| ms.object_gen == generation)
        else {
            return;
        };
        ms.object_closed_gen = generation;
        #[cfg(test)]
        {
            *state.closes.entry(module.clone()).or_default() += 1;
        }
        let Some(ms) = state.modules.get_mut(module) else {
            return;
        };
        if !ms.pool.is_terminal_typecheck() {
            return;
        }
        ms.object_done = false;
        // A completed module left the object-claim scan's view; restore it.
        if ms.pool == ModulePool::Complete {
            ms.pool = ModulePool::TypecheckDone;
        }
        if !state.typecheck_done.contains(module) {
            state.typecheck_done.push_back(module.clone());
        }
        drop(state);
        self.object_work_available.notify_all();
    }

    /// Whether `member` has published all a covered-set walk may read: it is
    /// ready for declaration, or it failed and stands as it is
    /// (`design/int/int.md` §7.6.4, *Settled members*). Commit planning and
    /// the object pass read members through this one predicate.
    pub(crate) fn has_published(&self, member: &ModuleFullPath) -> bool {
        Self::has_published_locked(&self.lock(), member)
    }

    /// The registered modules that had not published at this instant. Commit
    /// planning takes it before it copies the live tables, so a member
    /// counts as published only if it had published when its table was
    /// copied (`design/int/s125-binary-clean.md` §6.1): the publisher writes
    /// the live table before it marks the module published.
    pub(crate) fn unpublished_snapshot(&self) -> UnpublishedSnapshot {
        let state = self.lock();
        UnpublishedSnapshot(
            state
                .modules
                .keys()
                .filter(|module| !Self::has_published_locked(&state, module))
                .cloned()
                .collect(),
        )
    }

    /// Observe, under one lock, which modules are ready for declaration now
    /// (`design/int/int.md` §6.3.2). An attempt takes it before it reads any
    /// table: the publisher writes a live table before it marks the module
    /// published, so a module ready here was complete in every table the
    /// attempt reads.
    pub(crate) fn readiness_observation(&self) -> ReadinessObservation {
        let state = self.lock();
        ReadinessObservation {
            loaded: state
                .modules
                .keys()
                .chain(&state.loaded)
                .filter(|module| Self::is_loaded_locked(&state, module))
                .cloned()
                .collect(),
        }
    }

    fn has_published_locked(state: &SchedulerState, member: &ModuleFullPath) -> bool {
        Self::ready_for_declaration_locked(state, member)
            || state
                .modules
                .get(member)
                .is_some_and(|ms| ms.pool == ModulePool::Failed)
    }

    /// Put `module`'s claimed object pass back on the object queue, held on
    /// the unpublished `member` (`design/int/int.md` §7.6.4, *Deferral*). It
    /// reports no completion while held and is claimable again once `member`
    /// has published. While objects are awaited the pass is not held but
    /// stops: its claim stands for the caller to settle.
    pub(crate) fn hold_object_pass(
        &self,
        module: &ModuleFullPath,
        member: &ModuleFullPath,
    ) -> ObjectHold {
        let mut state = self.lock();
        if state.objects_awaited && !Self::has_published_locked(&state, member) {
            return ObjectHold::Stop;
        }
        if let Some(ms) = state.modules.get_mut(module) {
            ms.object_working = false;
            ms.object_held_on = Some(member.clone());
        }
        drop(state);
        // The member may have published since the pass read it.
        self.object_work_available.notify_all();
        ObjectHold::Held
    }

    /// Objects are now awaited: every pass still held on an unpublished
    /// member is claimed for the caller to stop, and later holds stop rather
    /// than wait (`design/int/int.md` §7.6.4, *No deadlock*). A pass held on a
    /// member that has since published stays claimable.
    pub(crate) fn begin_object_wait(&self) -> Vec<HeldObjectPass> {
        let mut state = self.lock();
        state.objects_awaited = true;
        let stopped: Vec<HeldObjectPass> = state
            .modules
            .iter()
            .filter_map(|(module, ms)| {
                let member = ms.object_held_on.as_ref()?;
                (!Self::has_published_locked(&state, member)).then(|| HeldObjectPass {
                    module: module.clone(),
                    member: member.clone(),
                })
            })
            .collect();
        for held in &stopped {
            if let Some(ms) = state.modules.get_mut(&held.module) {
                ms.object_held_on = None;
                ms.object_working = true;
                ms.object_claimed_gen = ms.object_gen;
            }
        }
        drop(state);
        self.object_work_available.notify_all();
        stopped
    }

    /// The wait [`Self::begin_object_wait`] began has returned.
    pub(crate) fn end_object_wait(&self) {
        self.lock().objects_awaited = false;
    }

    /// Object codegen for a module is complete (.o written).
    /// Clears `object_working`, sets `object_done`. If completion
    /// condition is met, moves to Complete.
    pub fn notify_object_codegen_complete(&self, module: &ModuleFullPath) {
        let generation = self
            .lock()
            .modules
            .get(module)
            .map_or(0, |ms| ms.object_claimed_gen);
        self.complete_object_claim(&ObjectClaim {
            module: module.clone(),
            generation,
        });
    }

    /// An object pass ended. Its claim is the authority: the module is
    /// object-done only if the claim's generation is still current, and the
    /// claim releases the working flag only if it is still the module's
    /// working claim, so an old pass can neither vouch for nor release a
    /// newer one (`design/int/int.md` §7.7, step 1).
    pub(crate) fn complete_object_claim(&self, claim: &ObjectClaim) {
        let module = &claim.module;
        let mut state = self.lock();
        let mut still_stale = false;
        if let Some(ms) = state.modules.get_mut(module) {
            if ms.object_claimed_gen != claim.generation {
                return;
            }
            ms.object_working = false;
            // S101 R18 lost-update fix: a `mark_object_stale` that landed
            // WHILE this write was in flight bumped `object_gen` past the
            // claim snapshot — the completed write observed an older table,
            // so the module must stay not-done (re-claimable) rather than
            // have the pending rewrite silently clobbered.
            ms.object_done = claim.generation == ms.object_gen;
            still_stale = !ms.object_done;
        }
        Self::try_complete_locked(&mut state, module);

        // Wake wait_object_complete callers — and, when the module went
        // stale mid-write, the nice workers (so the rewrite is picked up
        // even if every worker is parked).
        drop(state);
        self.completion.notify_all();
        if still_stale {
            self.object_work_available.notify_all();
        }
    }

    // -----------------------------------------------------------------------
    // Lifecycle (§6.5)
    // -----------------------------------------------------------------------

    /// Wake all nice workers parked on the `object_work_available` condvar.
    ///
    /// Used by the session to ensure workers observe a promotion flag
    /// (e.g., before blocking in `wait_object_complete`).
    pub fn wake_object_workers(&self) {
        self.object_work_available.notify_all();
    }

    /// Signal all workers to shut down. Wakes all condvars so parked
    /// workers can observe the shutdown flag and exit.
    pub fn shutdown(&self) {
        let mut state = self.lock();
        state.shutdown = true;
        drop(state);

        self.priority_work_available.notify_all();
        self.object_work_available.notify_all();
        self.completion.notify_all();
    }

    /// Check if all registered modules have inmem_done set.
    /// Returns Ok(()) if all are Complete or TypecheckDone-with-inmem_done.
    /// Returns Err with the first error if any module is Failed.
    /// Does not wait for object codegen.
    pub fn wait_inmem_complete(&self) -> Result<(), SchedulerError> {
        let state = self.lock();
        for (path, ms) in &state.modules {
            if ms.pool == ModulePool::Failed {
                return Err(module_failed_error(path, ms));
            }
            if !ms.inmem_done && ms.pool != ModulePool::Complete {
                return Err(SchedulerError::InmemIncomplete {
                    module: path.clone(),
                });
            }
        }
        Ok(())
    }

    /// Block until a single module reaches inmem_done (or is Complete).
    ///
    /// Used by REPL dep-discovery (Sprint 59 Workstream A): the eval
    /// thread calls this after the form handler suspended the user
    /// module in TypecheckBlocked, to wait for just the dep (not every
    /// registered module — user itself is blocked and must be resumed
    /// by the eval thread via its retry loop). Returns Ok when the
    /// target module has inmem_done. Returns Err on module failure or
    /// if the target module isn't registered.
    pub fn wait_module_inmem_complete_blocking(
        &self,
        target: &ModuleFullPath,
    ) -> Result<(), SchedulerError> {
        let mut state = self.lock();
        loop {
            let ms = state
                .modules
                .get(target)
                .ok_or_else(|| SchedulerError::InmemIncomplete {
                    module: target.clone(),
                })?;
            if ms.pool == ModulePool::Failed {
                return Err(module_failed_error(target, ms));
            }
            if ms.inmem_done || ms.pool == ModulePool::Complete {
                return Ok(());
            }
            if state.shutdown {
                return Ok(());
            }
            state = self
                .completion
                .wait(state)
                .unwrap_or_else(|e| e.into_inner());
        }
    }

    /// Block until all registered modules have inmem_done set.
    ///
    /// Parks on the `completion` condvar, woken by `notify_inmem_codegen_complete`,
    /// `notify_module_failed`, and `shutdown`. Returns Ok when all modules
    /// have inmem_done or are Complete. Returns Err on module failure.
    pub fn wait_inmem_complete_blocking(&self) -> Result<(), SchedulerError> {
        let mut state = self.lock();
        loop {
            if let Some(failure) = Self::root_failure_locked(&state) {
                return Err(failure);
            }
            let mut all_done = true;
            for ms in state.modules.values() {
                if !ms.inmem_done && ms.pool != ModulePool::Complete {
                    all_done = false;
                    break;
                }
            }
            if all_done || state.shutdown {
                return Ok(());
            }
            state = self
                .completion
                .wait(state)
                .unwrap_or_else(|e| e.into_inner());
        }
    }

    /// The failure a whole-world wait reports: a `Failed` module that nothing
    /// refused, whose error is the one to fix, else any `Failed` module; the
    /// least by name among equals, so the report does not depend on map order
    /// (`design/int/repl-lifecycle.md` §1.3.1, A dependency that fails before
    /// it registers, Batch).
    fn root_failure_locked(state: &SchedulerState) -> Option<SchedulerError> {
        state
            .modules
            .iter()
            .filter(|(_, ms)| ms.pool == ModulePool::Failed)
            .min_by(|(left, left_ms), (right, right_ms)| {
                (left_ms.refusing_dependency.is_some(), left.as_ref())
                    .cmp(&(right_ms.refusing_dependency.is_some(), right.as_ref()))
            })
            .map(|(module, ms)| module_failed_error(module, ms))
    }

    /// Block until all registered modules have object_done set.
    /// Returns Ok(()) when all are Complete or have object_done.
    /// Returns Err if any module is Failed.
    pub fn wait_object_complete(&self) -> Result<(), SchedulerError> {
        let mut state = self.lock();
        loop {
            let mut all_done = true;
            for (path, ms) in &state.modules {
                if ms.pool == ModulePool::Failed {
                    return Err(module_failed_error(path, ms));
                }
                if !ms.object_done {
                    all_done = false;
                    break;
                }
            }
            if all_done || state.shutdown {
                return Ok(());
            }
            // Not all done — park until a module completes or shutdown.
            state = self
                .completion
                .wait(state)
                .unwrap_or_else(|poisoned| poisoned.into_inner());
        }
    }

    // -----------------------------------------------------------------------
    // REPL Recovery (Step 9)
    // -----------------------------------------------------------------------

    /// Record that `module`'s current generation redeclared a live type with a
    /// different structure. No-op for an unregistered module.
    pub(crate) fn record_structural_type_refusal(
        &self,
        module: &ModuleFullPath,
        refusal: crate::redefine::StructuralTypeChange,
    ) {
        if let Some(ms) = self.lock().modules.get_mut(module) {
            ms.structural_type_refusal = Some(refusal);
        }
    }

    /// The structural type refusal recorded for `module`'s current generation.
    pub(crate) fn structural_type_refusal(
        &self,
        module: &ModuleFullPath,
    ) -> Option<crate::redefine::StructuralTypeChange> {
        self.lock()
            .modules
            .get(module)
            .and_then(|ms| ms.structural_type_refusal.clone())
    }

    /// Record that `module`'s current generation failed with each of
    /// `dependencies` (`design/int/repl-lifecycle.md` §1.2.1). No-op for an
    /// unregistered module.
    #[cfg(test)]
    pub(crate) fn record_failure_dependencies(
        &self,
        module: &ModuleFullPath,
        dependencies: impl IntoIterator<Item = ModuleFullPath>,
    ) {
        if let Some(ms) = self.lock().modules.get_mut(module) {
            ms.failure_dependencies.extend(
                dependencies
                    .into_iter()
                    .filter(|dependency| dependency != module),
            );
        }
    }

    fn record_failure_dependency_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        dependency: &ModuleFullPath,
    ) {
        if let Some(ms) = state.modules.get_mut(module)
            && dependency != module
        {
            ms.failure_dependencies.insert(dependency.clone());
        }
    }

    /// Record that `dependency`'s `Failed` state refused `module`'s current
    /// generation: its refusing dependency, which is also a failure dependency
    /// (`design/int/repl-lifecycle.md` §1.3.1, Dependency refusal).
    fn record_refusal_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        dependency: &ModuleFullPath,
    ) {
        Self::record_failure_dependency_locked(state, module, dependency);
        let cycle_failure = state
            .modules
            .get(dependency)
            .and_then(|ms| ms.cycle_failure.clone());
        if let Some(ms) = state.modules.get_mut(module)
            && dependency != module
        {
            ms.refusing_dependency = Some(dependency.clone());
            ms.cycle_failure = cycle_failure;
        }
    }

    /// The modules `module`'s current generation failed with.
    pub(crate) fn failure_dependencies(&self, module: &ModuleFullPath) -> BTreeSet<ModuleFullPath> {
        self.lock()
            .modules
            .get(module)
            .map(|ms| ms.failure_dependencies.clone())
            .unwrap_or_default()
    }

    /// The dependency whose `Failed` state refused `module`'s current
    /// generation, if any.
    pub(crate) fn refusing_dependency(&self, module: &ModuleFullPath) -> Option<ModuleFullPath> {
        self.lock()
            .modules
            .get(module)
            .and_then(|ms| ms.refusing_dependency.clone())
    }

    /// `module`'s recorded failure, if it stands `Failed`, without waiting.
    #[cfg(test)]
    pub(crate) fn module_failure(&self, module: &ModuleFullPath) -> Option<SchedulerError> {
        self.lock()
            .modules
            .get(module)
            .filter(|ms| ms.pool == ModulePool::Failed)
            .map(|ms| module_failed_error(module, ms))
    }

    /// Where `module`'s recorded failure is located, if it stands `Failed`.
    #[cfg(test)]
    pub(crate) fn failure_location(&self, module: &ModuleFullPath) -> Option<ErrorLocation> {
        self.lock()
            .modules
            .get(module)
            .and_then(|ms| ms.error.as_ref())
            .map(|error| error.location().clone())
    }

    /// The file `module`'s recorded failure is located in, if any.
    #[cfg(test)]
    pub(crate) fn failure_file(&self, module: &ModuleFullPath) -> Option<std::path::PathBuf> {
        self.lock()
            .modules
            .get(module)
            .and_then(|ms| ms.error.as_ref())
            .and_then(|error| error.location().file().map(std::path::Path::to_path_buf))
    }

    /// Record that `module`'s current generation failed on a module cycle.
    /// Record the failure of `module`'s attempt by the pass of
    /// `registration`: the modules it depended on and, if it failed on a
    /// module cycle, the cycle. Both are written as one, and a stale pass
    /// writes neither (`design/int/int.md` §7.1, rule 2).
    pub(crate) fn record_attempt_failure(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
        dependencies: impl IntoIterator<Item = ModuleFullPath>,
        cycle: Option<Vec<ModuleFullPath>>,
    ) {
        let mut state = self.lock();
        if let Some(admission) = Self::stale_report_locked(&mut state, module, registration) {
            drop(state);
            self.after_stale_report(admission);
            return;
        }
        if let Some(ms) = state.modules.get_mut(module) {
            ms.failure_dependencies.extend(
                dependencies
                    .into_iter()
                    .filter(|dependency| dependency != module),
            );
            if cycle.is_some() {
                ms.cycle_failure = cycle;
            }
        }
    }

    /// Record that the pass of `registration` found no file for a module
    /// `module` asked for; a stale pass records nothing.
    pub(crate) fn record_missing(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
        request: MissingRequest,
    ) {
        let mut state = self.lock();
        if let Some(ms) = state.modules.get_mut(module)
            && registration.is_none_or(|registration| ms.registration == registration)
            && !ms.missing.contains(&request)
        {
            ms.missing.push(request);
        }
    }

    /// The requests `module`'s generation recorded.
    pub(crate) fn missing_requests(&self, module: &ModuleFullPath) -> Vec<MissingRequest> {
        self.lock()
            .modules
            .get(module)
            .map(|ms| ms.missing.clone())
            .unwrap_or_default()
    }

    pub(crate) fn record_cycle_failure(&self, module: &ModuleFullPath, cycle: Vec<ModuleFullPath>) {
        if let Some(ms) = self.lock().modules.get_mut(module) {
            ms.cycle_failure = Some(cycle);
        }
    }

    /// Whether `module`'s current generation failed on a module cycle.
    pub(crate) fn cycle_failure(&self, module: &ModuleFullPath) -> bool {
        self.cycle_of(module).is_some()
    }

    /// The cycle `module`'s current generation failed on, if any.
    pub(crate) fn cycle_of(&self, module: &ModuleFullPath) -> Option<Vec<ModuleFullPath>> {
        self.lock()
            .modules
            .get(module)
            .and_then(|ms| ms.cycle_failure.clone())
    }

    /// Check whether a module is in the Failed pool.
    pub fn is_failed(&self, module: &ModuleFullPath) -> bool {
        let state = self.lock();
        state
            .modules
            .get(module)
            .is_some_and(|ms| ms.pool == ModulePool::Failed)
    }

    /// Whether `module` has been loaded this session: it reached a terminal
    /// typecheck, or its table was installed ready without one
    /// ([`Self::install_ready`]). The record survives `reset_module` and
    /// `reset_failed`, so a module the scheduler later forgot is not
    /// confused with one that never completed; only [`Self::forget_module`]
    /// ends it.
    pub fn has_loaded(&self, module: &ModuleFullPath) -> bool {
        self.lock().loaded.contains(module)
    }

    /// Every registered module's pool and the modules ever loaded, read
    /// under one lock. A reader that takes this before it reads the symbol
    /// tables finds every module this read shows published complete in them,
    /// because a terminal transition happens after its definitions are
    /// installed (`design/int/s125-binary-clean.md` §6.1).
    pub(crate) fn publication_read(&self) -> PublicationRead {
        let state = self.lock();
        PublicationRead {
            pools: state
                .modules
                .iter()
                .map(|(module, ms)| (module.clone(), ms.pool))
                .collect(),
            loaded: state.loaded.clone(),
        }
    }

    /// Check whether a module's typecheck is complete — i.e., its SymbolTable
    /// is fully populated with every Def the module will ever expose.
    ///
    /// Returns true only when the scheduler has observed the module reach a
    /// terminal typecheck state (`TypecheckDone` or `Complete`) OR the module
    /// is not in the scheduler at all (never registered — e.g. compiler-seeded
    /// synthetic modules like `primitives`, `macros`).
    ///
    /// Returns false while the module is still being processed
    /// (`TypecheckNext`, `TypecheckWorking`, `TypecheckBlocked`) — in those
    /// states `symbol_tables[module]` may exist (seeded by
    /// `ensure_module_exists`) but not yet contain the module's Defs.
    ///
    /// Sprint 60 Wave 2 Round 4 fix (publish-vs-flag race, import fast path).
    /// Used by `handle_import` to distinguish "symbol_tables entry exists AND
    /// is fully populated" from "symbol_tables entry exists BUT module
    /// typecheck is still in flight". See `design/backend/jit-object-convergence.md §1`.
    pub fn is_typechecked(&self, module: &ModuleFullPath) -> bool {
        let state = self.lock();
        let result = match state.modules.get(module) {
            Some(ms) => (ms.pool.is_terminal_typecheck(), Some(ms.pool)),
            // Not in scheduler — compiler-seeded synthetic module or a module
            // that was registered and then removed (Failed reset). Treat as
            // typechecked; the symbol table is the source of truth.
            None => (true, None),
        };
        // Drop the lock before recording to keep the critical section
        // tight. Instrumentation must not hold scheduler state.
        drop(state);
        let pool_tag = result.1.map(pool_discriminant).unwrap_or(u8::MAX);
        if result.0 {
            observability::record_module_event_with_state(
                SchedulerTraceTag::IsTypecheckedHit,
                module.as_ref(),
                pool_tag,
            );
        } else {
            observability::record_module_event_with_state(
                SchedulerTraceTag::IsTypecheckedMiss,
                module.as_ref(),
                pool_tag,
            );
        }
        result.0
    }

    /// Whether `module` is loaded, the scheduler's half of the one readiness
    /// rule (`design/int/s130-src-defects.md` §20.7): a registered module is
    /// when it is ready for declaration (`design/int/int.md` §6.11), its
    /// typecheck terminal or its current generation published and not since
    /// failed; an untracked one is when the record says it loaded. One lock
    /// answers both, so no reset can fall between them.
    pub(crate) fn is_loaded(&self, module: &ModuleFullPath) -> bool {
        Self::is_loaded_locked(&self.lock(), module)
    }

    fn is_loaded_locked(state: &SchedulerState, module: &ModuleFullPath) -> bool {
        if state.modules.contains_key(module) {
            Self::ready_for_declaration_locked(state, module)
        } else {
            state.loaded.contains(module)
        }
    }

    /// The modules among `tables` that are neither registered nor recorded as
    /// loaded: each has a table that nothing will ever make ready, so every
    /// import of it would be refused (`design/int/s130-src-defects.md` §20.7).
    #[cfg(any(test, debug_assertions))]
    pub(crate) fn untracked(
        &self,
        tables: impl IntoIterator<Item = ModuleFullPath>,
    ) -> Vec<ModuleFullPath> {
        let state = self.lock();
        tables
            .into_iter()
            .filter(|module| !state.modules.contains_key(module) && !state.loaded.contains(module))
            .collect()
    }

    /// Whether `module` is ready for declaration, or is not registered at all:
    /// the signature barrier's answer, for the tests that fix it.
    /// [`Self::is_loaded`] is the production question.
    #[cfg(test)]
    pub(crate) fn is_ready_for_declaration(&self, module: &ModuleFullPath) -> bool {
        Self::ready_for_declaration_locked(&self.lock(), module)
    }

    fn ready_for_declaration_locked(state: &SchedulerState, module: &ModuleFullPath) -> bool {
        state.modules.get(module).is_none_or(|ms| {
            ms.pool.is_terminal_typecheck()
                || (ms.generation_published && ms.pool != ModulePool::Failed)
        })
    }

    /// Record that `module`'s current generation has published, and release
    /// every module waiting on it through a whole-module dependency edge
    /// (`design/int/int.md` §6.11, Declaration readiness). Called once a whole
    /// cluster's outcome is `Done` and published, before its declared children
    /// are driven; a released waiter retries from the top.
    #[cfg(test)]
    pub(crate) fn mark_generation_published(&self, module: &ModuleFullPath) {
        self.mark_generation_published_as(None, module);
    }

    /// [`Self::mark_generation_published`], reported by the pass of
    /// `registration`: a stale pass's publication marks nothing.
    pub(crate) fn mark_generation_published_as(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
    ) {
        let mut state = self.lock();
        if let Some(admission) = Self::stale_report_locked(&mut state, module, registration) {
            drop(state);
            self.after_stale_report(admission);
            return;
        }
        let Some(ms) = state.modules.get_mut(module) else {
            return;
        };
        ms.generation_published = true;
        Self::release_declaration_waiters_locked(&mut state, module);
        drop(state);
        self.priority_work_available.notify_all();
        self.completion.notify_all();
    }

    /// Release every module waiting on `module` through a whole-module
    /// dependency edge, now that its generation has published.
    fn release_declaration_waiters_locked(state: &mut SchedulerState, module: &ModuleFullPath) {
        let released = Self::take_waiters_for_symbol_locked(
            state,
            module,
            &Symbol::from("*"),
            WaitKind::Typecheck,
        );
        for waiter in released {
            if let Some(ws) = state.modules.get_mut(&waiter) {
                ws.blocked_on = None;
            }
            Self::try_unblock_locked(state, &waiter);
        }
    }

    /// The eval thread's wait on a dependency it declared or referenced: it
    /// ends when [`Self::wait_module_inmem_complete_blocking`] would, or when
    /// `target`'s generation has published (`design/int/int.md` §6.11). A
    /// loaded module the scheduler does not track has nothing to wait for.
    pub(crate) fn wait_module_declaration_ready_blocking(
        &self,
        target: &ModuleFullPath,
    ) -> Result<(), SchedulerError> {
        let mut state = self.lock();
        loop {
            let Some(ms) = state.modules.get(target) else {
                if state.loaded.contains(target) {
                    return Ok(());
                }
                return Err(SchedulerError::NotLoaded {
                    module: target.clone(),
                });
            };
            if ms.pool == ModulePool::Failed {
                return Err(module_failed_error(target, ms));
            }
            if ms.inmem_done || ms.pool == ModulePool::Complete || ms.generation_published {
                return Ok(());
            }
            if state.shutdown {
                return Ok(());
            }
            state = self
                .completion
                .wait(state)
                .unwrap_or_else(|e| e.into_inner());
        }
    }

    /// Return true if `module` has been registered with the scheduler
    /// (i.e., has a `ModuleState` entry, regardless of pool). Used by
    /// `session_v4::register_dep_for_eval`'s hot-path gate to decide
    /// whether the defensive publish+register pair should be skipped
    /// (Sprint 61 Wave 3 step 3e / H4 race closure).
    ///
    /// Complementary to `is_typechecked` (which returns true only for
    /// `TypecheckDone` / `Complete`). This predicate answers the weaker
    /// question "is the scheduler aware of this module at all?"; a
    /// module that has advanced to `Failed` and been removed via
    /// `reset_module` is NOT registered, so a caller that gates on
    /// `is_registered` will correctly re-register the failed dep.
    ///
    /// The gate at `session_v4.rs::register_dep_for_eval` checks BOTH
    /// `shared.module_sexps.contains_key(dep)` AND `is_registered(dep)`
    /// before eliding the defensive pair — never on published alone
    /// (per /arch §3d interaction-risks mitigation: gating on
    /// published-alone would hang `wait_module_inmem_complete_blocking`
    /// if failure cleanup left the sexps behind).
    pub fn is_registered(&self, module: &ModuleFullPath) -> bool {
        let state = self.lock();
        state.modules.contains_key(module)
    }

    /// Every registered module whose signatures are published — i.e. in a
    /// TERMINAL typecheck pool (`TypecheckDone`/`Complete`). Used by the
    /// importable-index arm-time sweep (E3, `resolve-home-enumeration.md` §4): a
    /// module already loaded/registered at REPL-startup arm has its public
    /// symbols read straight from the live table into the `/search` index (the
    /// loaded-module feed). Snapshot under the state lock; the caller reads the
    /// live tables (whose publication happens-before the terminal transition per
    /// Invariant PP).
    pub(crate) fn terminal_typecheck_modules(&self) -> Vec<ModuleFullPath> {
        let state = self.lock();
        state
            .modules
            .iter()
            .filter(|(_, ms)| ms.pool.is_terminal_typecheck())
            .map(|(m, _)| m.clone())
            .collect()
    }

    // -----------------------------------------------------------------------
    // Signature pre-pass barrier (S93, `signature-body-prepass.md` §3.1)
    // -----------------------------------------------------------------------

    /// Whether module `m`'s signatures are wholly published.
    ///
    /// `true` when the module has reached a terminal typecheck state
    /// (`TypecheckDone`/`Complete`), OR is not registered with the scheduler at
    /// all (a compiler-seeded synthetic module — `primitives`, `macros` — whose
    /// Defs the symbol table already holds). Mirrors [`Self::is_typechecked`]'s
    /// None-as-ready fallthrough.
    ///
    /// **The terminal pool transition IS the publication edge (S93 / /arch
    /// ruling).** `notify_typecheck_done` runs post-`finalize_cluster`, after the
    /// cluster's Defs are installed in `symbol_tables[m]`; the
    /// release-acquire chain on the state lock carries `pool → TypecheckDone`
    /// happens-after publication. So there is no separate `signatures_ready` bit —
    /// reading the pool directly is correct (the live-dead bit + its explicit
    /// `register_module_signatures` driver were removed, FIXME 0452 / /arch
    /// option i).
    fn signatures_ready_locked(state: &SchedulerState, m: &ModuleFullPath) -> bool {
        match state.modules.get(m) {
            Some(ms) => ms.pool.is_terminal_typecheck(),
            None => true,
        }
    }

    /// Whether the barrier over `closure` may read member `m`: at its
    /// publication when it shares a cycle of the completion graph with the
    /// waiter, otherwise at its completion (`design/int/int.md` §6.11, Route
    /// independence, rule 2).
    fn barrier_member_ready_locked(
        state: &SchedulerState,
        closure: &ClosureOrder,
        m: &ModuleFullPath,
    ) -> bool {
        if closure.at_publication.contains(m) {
            Self::ready_for_declaration_locked(state, m)
        } else {
            Self::signatures_ready_locked(state, m)
        }
    }

    /// The failure of the first closure member in `Failed`, if any. Both
    /// barriers refuse on it: a failed member never publishes signatures, and
    /// its failure cascade has already drained its waiters, so a waiter
    /// registered now would never be woken (ACT-1006).
    fn failed_closure_member_locked(
        state: &SchedulerState,
        closure: &ClosureOrder,
    ) -> Option<SchedulerError> {
        closure.order.iter().find_map(|m| {
            let ms = state.modules.get(m)?;
            (ms.pool == ModulePool::Failed).then(|| module_failed_error(m, ms))
        })
    }

    /// Park the caller until **every** module in `closure` has its signatures
    /// published (the Phase-A barrier gate). Returns when the barrier opens, or
    /// `Err` if any closure module failed.
    ///
    /// Workers do NOT poll — they wait inside the scheduler on the `completion`
    /// condvar (woken by `notify_typecheck_done` / `notify_module_failed` /
    /// `shutdown`). When this returns `Ok`, the state-lock release-acquire chain
    /// carries the happens-before edge from each dependency's terminal-pool
    /// transition (its publication edge — see [`Self::signatures_ready_locked`])
    /// to here, and on to the body's read of `symbol_tables[sibling]` (§3.3). No
    /// body is admitted to Phase B until this opens, so the §3.6 publish/read
    /// window cannot occur.
    pub fn await_signature_barrier(&self, closure: &ClosureOrder) -> Result<(), SchedulerError> {
        let mut state = self.lock();
        loop {
            if state.shutdown {
                return Ok(());
            }
            if let Some(failed) = Self::failed_closure_member_locked(&state, closure) {
                return Err(failed);
            }
            let all_ready = closure
                .order
                .iter()
                .all(|m| Self::barrier_member_ready_locked(&state, closure, m));
            if all_ready {
                return Ok(());
            }
            state = self
                .completion
                .wait(state)
                .unwrap_or_else(|e| e.into_inner());
        }
    }

    /// Atomic check-and-block at the body-boundary signature barrier (S93,
    /// Invariant PP — the requeue-gate predicate; BC §6 ruling B). This is the
    /// **single-lock** operation a **pool worker** uses at the body boundary, and
    /// the structural fix for the lost-wakeup Blocker (FIXME 0452 / /review).
    ///
    /// Under ONE state-lock acquisition: scan `closure.order` for the first
    /// member whose signatures are not yet published (not terminal — see
    /// [`Self::signatures_ready_locked`]). If found, atomically register `module`
    /// as a `"*"` whole-module waiter on that member (the `block_for_typecheck`
    /// requeue-kernel transition: move `module` to `TypecheckBlocked`, record the
    /// `blocked_on` edge, run the acyclicity check) and return `Ok(Some(member))`.
    /// If every member is already terminal, return `Ok(None)` (barrier open — the
    /// body proceeds). On a transitive cycle back to `module`, fail `module` and
    /// return `Err` (the standard circular-dependency error).
    /// When a member has already failed, return its error without registering
    /// a waiter; the worker fails `module` with it.
    ///
    /// A pool worker MUST NOT park its thread on the barrier (that would
    /// re-introduce the starvation/deadlock axis the S78 free-back-to-pool model
    /// deleted): on `Some(member)` it surfaces a `Gap` and frees back to the
    /// pool; the scheduler requeues its body work when `member` reaches
    /// `notify_typecheck_done` → `try_unblock_locked`. The eval thread — the one
    /// genuine waiter, which consumes no pool slot — uses the blocking
    /// [`Self::await_signature_barrier`] instead.
    ///
    /// **Why one lock (the lost-wakeup fix).** The former two-call shape —
    /// `first_unready_closure_member` (lock, scan, release) THEN `block_dep` →
    /// `block_for_typecheck` (re-lock, register the waiter) — had a window: if
    /// `member` reached `notify_typecheck_done` *between* the two locks, its
    /// waiter-sweep ran BEFORE `module` registered as a waiter, so `module` parked
    /// in `TypecheckBlocked` on an already-terminal member that never notifies
    /// again → a permanent lost wakeup (the exact deadlock class this gate claims
    /// to eliminate by construction). Scanning and registering under the same lock
    /// closes the window: `notify_typecheck_done(member)` either runs entirely
    /// before this call (the scan sees `member` terminal and skips it) or entirely
    /// after (it sweeps the waiter this call just registered). There is no gap.
    pub fn block_on_first_unready_closure_member(
        &self,
        module: &ModuleFullPath,
        closure: &ClosureOrder,
    ) -> Result<Option<ModuleFullPath>, CranelispError> {
        self.block_on_first_unready_closure_member_as(None, module, closure)
    }

    /// [`Self::block_on_first_unready_closure_member`], reported by the pass
    /// of `registration`. A stale pass is answered with the closure's first
    /// member, so it stops, and its block counts for nothing.
    pub(crate) fn block_on_first_unready_closure_member_as(
        &self,
        registration: Option<Registration>,
        module: &ModuleFullPath,
        closure: &ClosureOrder,
    ) -> Result<Option<ModuleFullPath>, CranelispError> {
        let mut state = self.lock();
        if let Some(admission) = Self::stale_report_locked(&mut state, module, registration) {
            drop(state);
            self.after_stale_report(admission);
            return Ok(closure.order.first().cloned());
        }
        if let Some(failed) = Self::failed_closure_member_locked(&state, closure) {
            if let SchedulerError::ModuleFailed { module: member, .. } = &failed {
                Self::record_refusal_locked(&mut state, module, member);
            }
            return Err(failed.into());
        }
        let member = closure
            .order
            .iter()
            .find(|m| !Self::barrier_member_ready_locked(&state, closure, m))
            .cloned();
        let Some(member) = member else {
            return Ok(None); // barrier open — every member is terminal
        };

        observability::record_module_event(SchedulerTraceTag::ModuleStateBlocked, module.as_ref());
        // Inline the `block_for_typecheck` transition under THIS lock — the scan
        // above and this waiter registration must not have a gap.
        Self::set_pool_locked(&mut state, module, ModulePool::TypecheckBlocked);
        if let Some(ms) = state.modules.get_mut(module) {
            ms.blocked_on = Some(member.clone());
        }
        // Acyclicity check FIRST (before adding the waiter), mirroring
        // `block_for_typecheck`: a transitive cycle back to `module` fails it
        // with the standard diagnostic.
        Self::fail_on_wait_cycle_locked(&mut state, module, Span::SYNTHETIC)?;
        Self::add_waiter_locked(
            &mut state,
            &member,
            &Symbol::from("*"),
            Waiter {
                module: module.clone(),
                need: WaitKind::Typecheck,
            },
        );
        Ok(Some(member))
    }

    // -----------------------------------------------------------------------
    // Per-cluster static-closure memo (S93 Task-3 — recover redundant IO)
    // -----------------------------------------------------------------------

    /// Read the memoised static import closure for `module` if its fingerprint
    /// matches (S93 Task-3 per-cluster cache). `Some(closure)` on a hit — the
    /// same cluster (same direct-import root set) as a prior attempt — `None` on
    /// a miss (no memo yet, the fingerprint differs, or the module is
    /// unregistered).
    ///
    /// The closure walk in `dependency::static_import_closure` does an
    /// `fs::read_to_string` + `parse` for every transitively-imported module and
    /// runs at the top of EVERY `process_cluster_once` pass — including every
    /// retry-from-top a dependency gap triggers. This memo makes that walk run
    /// ONCE per cluster instead of once per attempt.
    pub fn cached_static_closure(
        &self,
        module: &ModuleFullPath,
        fingerprint: u64,
    ) -> Option<ClosureOrder> {
        let state = self.lock();
        state
            .modules
            .get(module)
            .and_then(|ms| match &ms.static_closure_memo {
                Some((fp, closure)) if *fp == fingerprint => Some(closure.clone()),
                _ => None,
            })
    }

    /// Memoise the static import closure for `module` under `fingerprint` (S93
    /// Task-3). Subsequent attempts of the same cluster (retry-from-top after a
    /// dependency gap) reuse it instead of re-walking + re-parsing the transitive
    /// import tree. Reset by `re_register_module` (source changed → re-walk).
    /// No-op for an unregistered module.
    pub fn cache_static_closure(
        &self,
        module: &ModuleFullPath,
        fingerprint: u64,
        closure: &ClosureOrder,
    ) {
        let mut state = self.lock();
        if let Some(ms) = state.modules.get_mut(module) {
            ms.static_closure_memo = Some((fingerprint, closure.clone()));
        }
    }

    /// Test accessor (S93 §6): force a registered module into `TypecheckWorking`
    /// (claimed, not yet done) without going through `take_priority_work` — so a
    /// barrier test can model an in-flight orchestrator that has NOT yet
    /// published signatures. No-op for an unregistered module.
    #[cfg(test)]
    pub fn force_typecheck_working_for_test(&self, m: &ModuleFullPath) {
        let mut state = self.lock();
        Self::set_pool_locked(&mut state, m, ModulePool::TypecheckWorking);
    }

    /// Record a `holder → dep` cycle-detection edge **without** moving `holder`
    /// to `TypecheckBlocked` (S93, Invariant SW — the structural replacement for
    /// the `eval_owned` flag).
    ///
    /// The eval thread (REPL) is the **sole** orchestrator of its entry module:
    /// it drives the entry's body itself and waits on a gapping dependency via
    /// `wait_module_inmem_complete_blocking`, then re-runs the cluster from the
    /// top. Unlike a pool worker (which moves the gapping module to
    /// `TypecheckBlocked` so the scheduler can requeue it), the eval thread must
    /// NOT let its entry become re-claimable by a pool worker — that is the B1
    /// dual-orchestration this retires. So the entry keeps its terminal pool
    /// (never enters a typecheck queue) while the eval thread drives.
    ///
    /// This call records the forward `blocked_on` edge so the **reverse**-
    /// direction cycle check still fires (if `dep`, while compiling, imports
    /// `holder` back, `block_for_typecheck(dep, holder)` will detect the cycle
    /// against this edge and fail `dep` — the eval thread's wait then surfaces a
    /// clean circular-dependency error). On a cycle it returns `Err` WITHOUT
    /// failing `holder` (the REPL entry is not a session-killer — a bad import
    /// is an eval error). The edge is cleared by the eval thread after its wait
    /// (`register_dep_for_eval`) so no stale edge lingers on the terminal entry.
    /// No-op for an unregistered module.
    pub fn register_dep_edge_for_cycle_check(
        &self,
        holder: &ModuleFullPath,
        dep: &ModuleFullPath,
        ref_span: Span,
    ) -> Result<(), CranelispError> {
        let mut state = self.lock();
        if let Some(ms) = state.modules.get_mut(holder) {
            ms.blocked_on = Some(dep.clone());
        }
        if let Some(cycle) = Self::detect_cycle_locked(&state, holder) {
            // Clear the edge — `holder` is eval-owned and is NOT failed.
            if let Some(ms) = state.modules.get_mut(holder) {
                ms.blocked_on = None;
                ms.cycle_failure = Some(cycle.clone());
            }
            // M2 (0571.2): attribute to the REFERENCE site, not `Span::SYNTHETIC`
            // — this is the eval-path FQ-cycle site (B4/B5).
            return Err(CranelispError::ModuleError {
                message: format!(
                    "circular dependency detected: {}",
                    CycleError { cycle }.render()
                ),
                location: ErrorLocation::from_span_file(ref_span, None),
            });
        }
        Ok(())
    }

    /// Clear a module's `blocked_on` cycle-check edge (S93, Invariant SW). The
    /// eval thread calls this after waiting on a dependency it recorded via
    /// [`Self::register_dep_edge_for_cycle_check`], so the terminal entry module
    /// carries no stale forward edge into the next REPL form. No-op when unset
    /// or unregistered.
    pub fn clear_dep_edge(&self, holder: &ModuleFullPath) {
        let mut state = self.lock();
        if let Some(ms) = state.modules.get_mut(holder) {
            ms.blocked_on = None;
        }
    }

    /// Drop a module's stored cluster sexps (S93, Invariant SW). Called by the
    /// REPL once the eval thread takes over the entry module: the entry sits in
    /// its terminal pool, the eval thread owns its content via its own
    /// `CheckState`, so the scheduler-held startup sexps are no longer needed —
    /// dropping them means even a stray dispatch would find an empty cluster.
    /// No-op for an unregistered module.
    pub fn release_entry_sexps(&self, module: &ModuleFullPath) {
        let mut state = self.lock();
        if let Some(ms) = state.modules.get_mut(module) {
            ms.continuation = None;
        }
    }

    /// Reset a module from Failed back to an unregistered state.
    ///
    /// Used by the REPL after a failed dependency compilation. Removes
    /// the module from the scheduler entirely so it can be re-registered
    /// and recompiled on the next attempt.
    ///
    /// Preconditions:
    /// - Module must be in the Failed pool.
    /// - TC state for the module has already been rolled back by the caller.
    ///
    /// Postconditions:
    /// - Module is removed from `state.modules`.
    /// - Module is removed from all deques.
    /// - Any priority queue entries for this module are removed.
    pub fn reset_module(&self, module: &ModuleFullPath) {
        observability::record_module_event(SchedulerTraceTag::ResetModule, module.as_ref());
        let mut state = self.lock();
        let Some(ms) = state.modules.get(module) else {
            return;
        };
        if ms.pool != ModulePool::Failed {
            return; // Only reset Failed modules.
        }

        state.modules.remove(module);

        // Clean deques (defensive — Failed modules should not be in deques,
        // but guard against inconsistency).
        state.typecheck_first.retain(|m| m != module);
        state.typecheck_next.retain(|m| m != module);
        state.typecheck_done.retain(|m| m != module);
    }

    /// Reset those of `modules` that stand `Failed`, removing each from the
    /// scheduler, and return each with what its generation recorded
    /// (`design/int/repl-lifecycle.md` §1.3.1, A failed load's record). The
    /// record of `kept` is returned too, and it stays registered `Failed`
    /// until the caller rebuilds it.
    ///
    /// The one production caller, `CompilerSession::reset_failed`, has already
    /// dropped the table of each module that never compiled, so no table
    /// stands without a registration (`design/int/s130-src-defects.md` §20.6).
    pub(crate) fn reset_failed(
        &self,
        modules: &BTreeSet<ModuleFullPath>,
        kept: Option<&ModuleFullPath>,
    ) -> Vec<ResetModule> {
        self.drop_prelude_offence();
        let mut state = self.lock();
        let failed: Vec<&ModuleFullPath> = modules
            .iter()
            .filter(|m| {
                state
                    .modules
                    .get(*m)
                    .is_some_and(|ms| ms.pool == ModulePool::Failed)
            })
            .collect();
        observability::record_bulk_event(SchedulerTraceTag::ResetAllFailed, failed.len());
        let mut reset = Vec::with_capacity(failed.len());
        for m in failed {
            if kept == Some(m) {
                if let Some(ms) = state.modules.get(m) {
                    reset.push(ResetModule {
                        module: m.clone(),
                        failure_dependencies: ms.failure_dependencies.clone(),
                        refusing_dependency: ms.refusing_dependency.clone(),
                        error: ms.error.as_ref().map(error_copy),
                        cycle: ms.cycle_failure.clone(),
                        missing: ms.missing.clone(),
                    });
                }
                continue;
            }
            let Some(ms) = state.modules.remove(m) else {
                continue;
            };
            state.typecheck_first.retain(|x| x != m);
            state.typecheck_next.retain(|x| x != m);
            state.typecheck_done.retain(|x| x != m);
            reset.push(ResetModule {
                module: m.clone(),
                failure_dependencies: ms.failure_dependencies,
                refusing_dependency: ms.refusing_dependency,
                error: ms.error,
                cycle: ms.cycle_failure,
                missing: ms.missing,
            });
        }
        reset
    }

    /// [`Self::reset_failed`] over every `Failed` module outside `held`, for a
    /// test with no session tables to drop.
    #[cfg(test)]
    pub(crate) fn reset_failed_modules(&self, held: &BTreeSet<ModuleFullPath>) -> Vec<ResetModule> {
        let modules = self.failed_modules().difference(held).cloned().collect();
        self.reset_failed(&modules, None)
    }

    /// The text `module`'s forms were read from, when its registration carried
    /// one.
    pub(crate) fn source_text(
        &self,
        module: &ModuleFullPath,
    ) -> Option<std::sync::Arc<SourceText>> {
        self.lock().modules.get(module)?.text.clone()
    }

    /// The modules standing `Failed` now: the set a load's reset must leave.
    pub(crate) fn failed_modules(&self) -> BTreeSet<ModuleFullPath> {
        self.lock()
            .modules
            .iter()
            .filter(|(_, ms)| ms.pool == ModulePool::Failed)
            .map(|(path, _)| path.clone())
            .collect()
    }

    /// Start a new generation of `module` that fails without a registration
    /// and fail it with `error`: a reload whose saved file could not be read
    /// or parsed (`design/int/session-transaction.md` §7.3.1, Failure). A
    /// module the scheduler no longer tracks is tracked again. Waiters on
    /// the module are kept, and the cascade fails them.
    pub(crate) fn fail_generation(&self, module: &ModuleFullPath, error: CranelispError) {
        let mut state = self.lock();
        Self::start_failed_generation_locked(&mut state, module);
        Self::notify_module_failed_locked(&mut state, module, error);
        drop(state);
        self.priority_work_available.notify_all();
        self.completion.notify_all();
    }

    /// Start a new generation of `module` that waits on `dependency`, which
    /// stands failed, without an attempt (`design/int/repl-lifecycle.md` §1.2,
    /// Waiting): `module` is held `Failed` with `dependency` as its refusing
    /// and failure dependency, so a later load that reaches it is refused.
    pub(crate) fn hold_waiting_generation(
        &self,
        module: &ModuleFullPath,
        dependency: &ModuleFullPath,
    ) {
        let mut state = self.lock();
        let cause = state
            .modules
            .get(dependency)
            .and_then(|ms| ms.error.as_ref())
            .map(wrapped_message)
            .unwrap_or_else(|| "unknown error".to_string());
        Self::start_failed_generation_locked(&mut state, module);
        Self::record_refusal_locked(&mut state, module, dependency);
        let error = CranelispError::ModuleError {
            message: format!("dependency '{dependency}' failed: {cause}"),
            location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
        };
        Self::notify_module_failed_locked(&mut state, module, error);
        drop(state);
        self.priority_work_available.notify_all();
        self.completion.notify_all();
    }

    /// Hold `module` `Failed` with `dependency` as its refusing and failure
    /// dependency and `error` as its recorded error, as
    /// [`Self::hold_waiting_generation`] does with a derived one: a rebuilt
    /// module that an ancestor's failure refuses
    /// (`design/int/s127-module-load-drive.md` §2.3, *The save route*).
    pub(crate) fn hold_refused_generation(
        &self,
        module: &ModuleFullPath,
        dependency: &ModuleFullPath,
        error: CranelispError,
    ) {
        let mut state = self.lock();
        Self::start_failed_generation_locked(&mut state, module);
        Self::record_refusal_locked(&mut state, module, dependency);
        Self::notify_module_failed_locked(&mut state, module, error);
        drop(state);
        self.priority_work_available.notify_all();
        self.completion.notify_all();
    }

    /// Replace `module`'s state with a fresh generation in the `Failed` pool,
    /// out of every queue, keeping its waiters and bumping its object
    /// generation so an in-flight object write cannot complete it.
    fn start_failed_generation_locked(state: &mut SchedulerState, module: &ModuleFullPath) {
        state.typecheck_first.retain(|m| m != module);
        state.typecheck_next.retain(|m| m != module);
        state.typecheck_done.retain(|m| m != module);
        state.cached_modules.remove(module);
        let mut fresh = ModuleState::new(ModulePool::Failed, None);
        if let Some(prior) = state.modules.remove(module) {
            fresh.waiters = prior.waiters;
            fresh.running = prior.running;
            fresh.object_gen = next_object_generation();
            fresh.object_claimed_gen = prior.object_claimed_gen;
            fresh.object_closed_gen = prior.object_closed_gen;
        }
        state.modules.insert(module.clone(), fresh);
    }

    // -----------------------------------------------------------------------
    // Query methods (for tests and diagnostics)
    // -----------------------------------------------------------------------

    /// Get the current pool for a module, if registered.
    pub fn module_pool(&self, module: &ModuleFullPath) -> Option<ModulePool> {
        let state = self.lock();
        state.modules.get(module).map(|ms| ms.pool)
    }

    /// Check if a module was loaded from cache (vs. compiled from source).
    ///
    /// Used by workers to determine whether a codegen work item should
    /// use the Linker-based `.o` fast path.
    pub fn is_cached_module(&self, module: &ModuleFullPath) -> bool {
        let state = self.lock();
        state.cached_modules.contains(module)
    }

    // -----------------------------------------------------------------------
    // Sprint 67 Cluster B sub-fire 2e — cached_modules public accessors
    //
    // The SharedState's pre-S67 `cached_modules: Mutex<HashSet<...>>` was a
    // duplicate of the scheduler's internal set — every write to it was
    // paired with a `register_module_cached` call that already populated the
    // scheduler's copy. The three methods below expose the scheduler's set
    // directly so the SharedState duplicate can delete.
    // -----------------------------------------------------------------------

    /// Mark a module as cache-loaded. Used by `worker.rs` cache-hit paths
    /// that record a cached dep WITHOUT going through `register_module_cached`
    /// (which also creates a `ModuleState` entry). Idempotent — repeated
    /// inserts are no-ops.
    pub fn cached_module_insert(&self, module: ModuleFullPath) {
        let mut state = self.lock();
        state.cached_modules.insert(module);
    }

    /// Check if the scheduler is in shutdown state.
    pub fn is_shutdown(&self) -> bool {
        let state = self.lock();
        state.shutdown
    }

    /// Iterate over all registered module paths (cloned).
    pub fn all_modules(&self) -> Vec<ModuleFullPath> {
        let state = self.lock();
        state.modules.keys().cloned().collect()
    }

    /// Number of registered modules.
    pub fn module_count(&self) -> usize {
        let state = self.lock();
        state.modules.len()
    }

    /// Render a full snapshot of scheduler coordination state for diagnostics
    /// (the SIGUSR1 lost-wakeup dump — `src/sched_dump.rs`). For every module:
    /// its pool, the `blocked_on` forward edge, the inmem/object flags, and the
    /// waiter list it holds (who is waiting on which of ITS symbols, and for
    /// what). Plus the three priority/done queue contents and the shutdown flag.
    ///
    /// This is the asset that pins a lost wakeup: a module stranded in
    /// `TypecheckBlocked` with a `blocked_on` edge to a module that is already
    /// terminal (`TypecheckDone`/`Complete`) — yet NOT present in that module's
    /// waiter list (the sweep already ran) and NOT in any queue — is a lost
    /// wakeup. The dump makes that triangle directly visible.
    ///
    /// Acquires the state lock — MUST be called from a normal thread (the
    /// watchdog), NEVER from inside a signal handler (the handler only flips an
    /// atomic flag; `src/sched_dump.rs §safety`).
    pub fn dump_state_to_string(&self) -> String {
        use std::fmt::Write as _;
        let state = self.lock();
        let mut s = String::with_capacity(2048);
        let _ = writeln!(
            s,
            "=== CompileScheduler state dump (shutdown={}, modules={}) ===",
            state.shutdown,
            state.modules.len(),
        );
        let _ = writeln!(
            s,
            "  queues: typecheck_first={:?} typecheck_next={:?} typecheck_done={:?}",
            state
                .typecheck_first
                .iter()
                .map(|m| m.as_ref())
                .collect::<Vec<_>>(),
            state
                .typecheck_next
                .iter()
                .map(|m| m.as_ref())
                .collect::<Vec<_>>(),
            state
                .typecheck_done
                .iter()
                .map(|m| m.as_ref())
                .collect::<Vec<_>>(),
        );
        // Stable iteration order for deterministic dumps across runs.
        let mut paths: Vec<&ModuleFullPath> = state.modules.keys().collect();
        paths.sort_by(|a, b| a.as_ref().cmp(b.as_ref()));
        for path in paths {
            let ms = &state.modules[path];
            let cached = state.cached_modules.contains(path);
            let _ = writeln!(
                s,
                "  [{:?}] {} blocked_on={:?} inmem_done={} cached_load={:?} \
                 object_done={} object_working={} cached={} sexps={} error={}",
                ms.pool,
                path.as_ref(),
                ms.blocked_on.as_ref().map(|m| m.as_ref()),
                ms.inmem_done,
                ms.cached_load_state(),
                ms.object_done,
                ms.object_working,
                cached,
                ms.continuation.is_some(),
                ms.error.is_some(),
            );
            for (sym, waiters) in &ms.waiters {
                for w in waiters {
                    let _ = writeln!(
                        s,
                        "        waiter-on-symbol {:?}: {} needs {:?}",
                        sym.as_ref(),
                        w.module.as_ref(),
                        w.need,
                    );
                }
            }
        }
        // Lost-wakeup heuristic: flag any TypecheckBlocked module whose
        // blocked_on target is already terminal AND does not list it as a
        // waiter. That triangle is the lost-wakeup signature.
        for path in state.modules.keys() {
            let ms = &state.modules[path];
            if ms.pool != ModulePool::TypecheckBlocked {
                continue;
            }
            let Some(dep) = &ms.blocked_on else { continue };
            let dep_terminal = Self::signatures_ready_locked(&state, dep);
            let listed_as_waiter = state
                .modules
                .get(dep)
                .map(|d| d.waiters.values().flatten().any(|w| &w.module == path))
                .unwrap_or(false);
            if dep_terminal && !listed_as_waiter {
                let _ = writeln!(
                    s,
                    "  !! LOST-WAKEUP SUSPECT: {} is TypecheckBlocked on {} which is \
                     terminal but does NOT list it as a waiter (sweep already ran)",
                    path.as_ref(),
                    dep.as_ref(),
                );
            }
        }
        s
    }

    // -----------------------------------------------------------------------
    // Internal helpers (all take &mut SchedulerState to avoid re-locking)
    // -----------------------------------------------------------------------

    /// Set a module's pool. Does NOT add/remove from deques — caller
    /// is responsible for deque management.
    fn set_pool_locked(state: &mut SchedulerState, module: &ModuleFullPath, pool: ModulePool) {
        if let Some(ms) = state.modules.get_mut(module) {
            ms.pool = pool;
        }
        // A terminal typecheck is a load (`SchedulerState::loaded`).
        // This is the single chokepoint for the normal typecheck→terminal and
        // Complete transitions (`notify_typecheck_done`, `notify_module_complete`),
        // and for a cache restore at the end of its walk.
        if pool.is_terminal_typecheck() {
            state.loaded.insert(module.clone());
        }
    }

    /// Take waiters for a specific symbol and wait kind from a module's
    /// waiter map. Returns the list of waiting module paths.
    fn take_waiters_for_symbol_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        symbol: &Symbol,
        kind: WaitKind,
    ) -> Vec<ModuleFullPath> {
        let Some(ms) = state.modules.get_mut(module) else {
            return Vec::new();
        };
        let Some(waiters) = ms.waiters.get_mut(symbol) else {
            return Vec::new();
        };

        let mut satisfied = Vec::new();
        waiters.retain(|w| {
            if w.need == kind {
                satisfied.push(w.module.clone());
                false // remove from list
            } else {
                true // keep
            }
        });

        // Clean up empty waiter lists.
        if waiters.is_empty() {
            ms.waiters.remove(symbol);
        }
        satisfied
    }

    /// Add a waiter to a module's waiter map for a specific symbol.
    fn add_waiter_locked(
        state: &mut SchedulerState,
        target_module: &ModuleFullPath,
        target_symbol: &Symbol,
        waiter: Waiter,
    ) {
        if let Some(ms) = state.modules.get_mut(target_module) {
            ms.waiters
                .entry(target_symbol.clone())
                .or_default()
                .push(waiter);
        }
    }

    /// Try to unblock a module. If the module is TypecheckBlocked and has no
    /// remaining wait conditions, move it to TypecheckFirst (if it has waiters
    /// itself) or TypecheckNext (if not) and requeue it for a worker.
    ///
    /// S78: this is the requeue half of the in-call-stack dependency protocol.
    /// When the dep a module blocked on completes, `notify_typecheck_done`
    /// sweeps its waiters and calls this to re-enqueue each. The worker that
    /// pops the requeued module reads its cluster sexps off `ModuleState`
    /// (`dispatch_typecheck_locked`) and re-runs the cluster from the top
    /// against now-larger live state. The former `eval_in_flight` push-gate
    /// (Sprint 61 H5 closure) is GONE — the in-call-stack model keeps each
    /// cluster's in-progress state on its owning stack frame, so there is no
    /// shared in-progress state for a racing worker to read, and the REPL-eval
    /// thread no longer needs to suppress the worker requeue (OQ-3; validated
    /// by the H5-replay gate staying green under stress after this deletion).
    fn try_unblock_locked(state: &mut SchedulerState, module: &ModuleFullPath) {
        let Some(ms) = state.modules.get(module) else {
            return;
        };
        // S93 Invariant SW: the entry module's single-orchestrator property is
        // structural, not a flag. The eval thread NEVER moves its entry to
        // `TypecheckBlocked` (it records a cycle-check edge via
        // `register_dep_edge_for_cycle_check` and drives its own retry while the
        // entry stays in its terminal pool). So this `pool != TypecheckBlocked`
        // guard already makes a stray requeue of the entry impossible — there is
        // no second orchestrator to suppress, and the retired `eval_owned`
        // early-return is gone (claimable XOR owned, by construction).
        if ms.pool != ModulePool::TypecheckBlocked {
            return;
        }
        if ms.awaited_children.is_some() {
            Self::advance_restored_parent_locked(state, module);
            return;
        }

        let has_own_waiters = !ms.waiters.is_empty();
        if has_own_waiters {
            Self::set_pool_locked(state, module, ModulePool::TypecheckFirst);
            state.typecheck_first.push_back(module.clone());
        } else {
            Self::set_pool_locked(state, module, ModulePool::TypecheckNext);
            state.typecheck_next.push_back(module.clone());
        }

        observability::record_module_event(
            SchedulerTraceTag::ModuleStateUnblocked,
            module.as_ref(),
        );
    }

    // `module_pool_for_test` / `force_typecheck_blocked_for_test` /
    // `try_unblock_for_test` — deleted in S78 Step 3. Their only callers were
    // the `eval_in_flight` push-gate unit tests, which retired with the gate.

    /// A module has failed — locked internal version, and the only writer of a
    /// module's recorded error. It fixes the error's position against the text
    /// the module's forms were read from, so every reader of the record, a
    /// waiter's refusal included, gets the position whole.
    fn notify_module_failed_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        error: CranelispError,
    ) {
        observability::record_module_event(SchedulerTraceTag::ModuleStateFailed, module.as_ref());
        Self::set_pool_locked(state, module, ModulePool::Failed);
        if let Some(ms) = state.modules.get_mut(module) {
            ms.error = Some(match &ms.text {
                Some(text) => text.located(error),
                None => error,
            });
            ms.load_claim_open = false;
            if ms.awaited_children.take().is_some() {
                state.settled_restorations.push(module.clone());
            }
        }
        Self::cascade_failure_locked(state, module);
    }

    /// Cascade failure from a failed module to all modules waiting
    /// on any of its symbols.
    fn cascade_failure_locked(state: &mut SchedulerState, failed_module: &ModuleFullPath) {
        let waiting_modules = Self::collect_waiters_for_module_locked(state, failed_module);

        let original_error_msg = state
            .modules
            .get(failed_module)
            .and_then(|ms| ms.error.as_ref())
            .map(wrapped_message)
            .unwrap_or_else(|| "unknown error".to_string());

        for waiter_module in waiting_modules {
            let error = CranelispError::ModuleError {
                message: format!(
                    "dependency '{}' failed: {}",
                    failed_module, original_error_msg,
                ),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            };
            Self::record_refusal_locked(state, &waiter_module, failed_module);
            // Recursive cascade.
            Self::notify_module_failed_locked(state, &waiter_module, error);
        }
    }

    /// Collect all modules waiting on any symbol from a given module.
    fn collect_waiters_for_module_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
    ) -> Vec<ModuleFullPath> {
        let Some(ms) = state.modules.get_mut(module) else {
            return Vec::new();
        };
        let mut result = Vec::new();
        for (_sym, waiters) in ms.waiters.drain() {
            for w in waiters {
                if !result.contains(&w.module) {
                    result.push(w.module);
                }
            }
        }
        result
    }

    /// Fail `module` with the circular-dependency error, located at
    /// `ref_span`, when its just-recorded `blocked_on` edge closes a wait
    /// cycle. Called before the waiter is added.
    fn fail_on_wait_cycle_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        ref_span: Span,
    ) -> Result<(), CranelispError> {
        let Some(cycle) = Self::detect_cycle_locked(state, module) else {
            return Ok(());
        };
        let reached = cycle[1].clone();
        if let Some(ms) = state.modules.get_mut(module) {
            ms.cycle_failure = Some(cycle.clone());
        }
        let message = format!(
            "circular dependency detected: {}",
            CycleError { cycle }.render()
        );
        Self::record_failure_dependency_locked(state, module, &reached);
        Self::notify_module_failed_locked(
            state,
            module,
            CranelispError::ModuleError {
                message: message.clone(),
                location: ErrorLocation::from_span_file(ref_span, None),
            },
        );
        Err(CranelispError::ModuleError {
            message,
            location: ErrorLocation::from_span_file(ref_span, None),
        })
    }

    /// Detect a cycle in the blocked_on graph starting from `start`.
    fn detect_cycle_locked(
        state: &SchedulerState,
        start: &ModuleFullPath,
    ) -> Option<Vec<ModuleFullPath>> {
        let mut path = vec![start.clone()];
        let mut current = start.clone();

        loop {
            let next = state
                .modules
                .get(&current)
                .and_then(|ms| ms.blocked_on.clone());
            match next {
                None => return None,
                Some(next_mod) => {
                    if next_mod == *start {
                        path.push(next_mod);
                        return Some(path);
                    }
                    if path.contains(&next_mod) {
                        return None;
                    }
                    path.push(next_mod.clone());
                    current = next_mod;
                }
            }
        }
    }

    /// Move module to Complete if inmem_done and object_done.
    fn try_complete_locked(state: &mut SchedulerState, module: &ModuleFullPath) {
        let Some(ms) = state.modules.get(module) else {
            return;
        };
        if ms.pool != ModulePool::TypecheckDone {
            return;
        }
        if ms.inmem_done && ms.object_done {
            Self::set_pool_locked(state, module, ModulePool::Complete);
            // Remove from typecheck_done deque.
            state.typecheck_done.retain(|m| m != module);
        }
    }

    /// Satisfy typecheck waiters for all symbols of a cached module.
    fn satisfy_typecheck_waiters_for_all_symbols_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        symbols: &HashSet<Symbol>,
    ) {
        for symbol in symbols {
            let waiters =
                Self::take_waiters_for_symbol_locked(state, module, symbol, WaitKind::Typecheck);
            for waiter_module in waiters {
                Self::try_unblock_locked(state, &waiter_module);
            }
        }
    }

    /// Satisfy codegen waiters for a batch of symbols.
    fn satisfy_codegen_waiters_batch_locked(
        state: &mut SchedulerState,
        module: &ModuleFullPath,
        symbols: &[Symbol],
    ) {
        for symbol in symbols {
            let waiters =
                Self::take_waiters_for_symbol_locked(state, module, symbol, WaitKind::Codegen);
            for waiter_module in waiters {
                Self::try_unblock_locked(state, &waiter_module);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Scheduler-specific error type
// ---------------------------------------------------------------------------

/// Errors returned by scheduler wait methods.
#[derive(Debug)]
pub enum SchedulerError {
    /// A module failed during compilation.
    ModuleFailed {
        module: ModuleFullPath,
        message: String,
        /// The inner error's location, whole, so its fixed position survives
        /// the `From<SchedulerError>` wrap.
        location: ErrorLocation,
    },
    /// In-memory codegen not yet complete for a module.
    InmemIncomplete { module: ModuleFullPath },
    /// Object codegen not yet complete for a module.
    ObjectIncomplete { module: ModuleFullPath },
    /// A wait on a module that is neither loaded nor being loaded, so nothing
    /// would end it (`design/int/s130-src-defects.md` §20.3).
    NotLoaded { module: ModuleFullPath },
}

impl std::fmt::Display for SchedulerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SchedulerError::ModuleFailed {
                module, message, ..
            } => {
                write!(f, "module '{}' failed: {}", module, message)
            }
            SchedulerError::InmemIncomplete { module } => {
                write!(f, "in-memory codegen incomplete for '{}'", module)
            }
            SchedulerError::ObjectIncomplete { module } => {
                write!(f, "object codegen incomplete for '{}'", module)
            }
            SchedulerError::NotLoaded { module } => write!(
                f,
                "module '{module}' is not loaded and no load of it is in progress"
            ),
        }
    }
}

impl std::error::Error for SchedulerError {}

/// The text a failed module's error contributes to a wrapping error, which
/// carries the one location itself (`design/int/int.md` §6.11, Diagnostic): a
/// module error's bare message, so the error is wrapped once; another located
/// error's category word and bare message, so the user still learns what kind
/// of fault to look for; and a platform error's own text, which has no span.
/// No arm uses `CranelispError`'s `Display`, so the text never states a
/// second position.
pub(crate) fn wrapped_message(error: &CranelispError) -> String {
    let category = match error {
        CranelispError::ModuleError { message, .. } => return message.clone(),
        CranelispError::Platform(platform) => return platform.to_string(),
        CranelispError::ModuleCapacity { exhausted, .. } => return exhausted.to_string(),
        CranelispError::ParseError { .. } => "parse error",
        CranelispError::TypeError { .. } => "type error",
        CranelispError::CodegenError { .. } => "codegen error",
        CranelispError::MacroError { .. } => "macro error",
        // `CranelispError` is `#[non_exhaustive]`: a variant added later lacks
        // its category word here until it is named above.
        _ => "error",
    };
    format!("{category}: {}", error.message())
}

/// A copy of a failure the scheduler records: `CranelispError` is not
/// `Clone`. The copy is the same variant with the same message and location.
pub(crate) fn error_copy(error: &CranelispError) -> CranelispError {
    let message = error.message().to_string();
    let location = error.location().clone();
    match error {
        CranelispError::ParseError { .. } => CranelispError::ParseError { message, location },
        CranelispError::TypeError { .. } => CranelispError::TypeError { message, location },
        CranelispError::CodegenError { .. } => CranelispError::CodegenError { message, location },
        CranelispError::MacroError { .. } => CranelispError::MacroError { message, location },
        CranelispError::Platform(platform) => CranelispError::Platform(platform.clone()),
        CranelispError::ModuleCapacity { exhausted, .. } => CranelispError::ModuleCapacity {
            exhausted: exhausted.clone(),
            location,
        },
        // `ModuleError`, and any variant the types crate has since added.
        _ => CranelispError::ModuleError { message, location },
    }
}

/// The failure a waiter reports for a failed module.
fn module_failed_error(module: &ModuleFullPath, ms: &ModuleState) -> SchedulerError {
    SchedulerError::ModuleFailed {
        module: module.clone(),
        message: ms
            .error
            .as_ref()
            .map(wrapped_message)
            .unwrap_or_else(|| "unknown error".to_string()),
        location: ms
            .error
            .as_ref()
            .map_or_else(ErrorLocation::unknown, |e| e.location().clone()),
    }
}

// ---------------------------------------------------------------------------
// Signature/body pre-pass — static dependency closure + cycle error (S93)
//
// `design/int/signature-body-prepass.md` §3.1 / §7 step 1. The barrier's
// Phase-A unit of work is the *static* import closure: the modules a cluster
// transitively imports, computed purely from Pass-0 structural import
// declarations (no inference needed to know WHICH modules the closure
// contains). A cycle in that closure has no topological order — it is the
// D0030 mutual-import disposition (§4): mutual imports are a compile-time
// cycle-error, NOT compiled.
// ---------------------------------------------------------------------------

/// A topologically ordered static import closure — leaves (deepest deps) first,
/// the root last. Computed by [`dependency_closure`] from Pass-0 import
/// declarations. The ordering guarantee: for any module `m` in `order`, every
/// module `m` imports appears *before* `m`. This is the order in which Phase-A
/// signature registration drives the closure so a dependent's body never reads
/// a not-yet-registered sibling (the §3.3 ordering guarantee).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosureOrder {
    /// Modules in dependency (topological) order: imports precede importers.
    pub order: Vec<ModuleFullPath>,
    /// The members that lie on a cycle of the completion graph with the root,
    /// which the signature barrier reads at their publication; it reads every
    /// other member at its completion (`design/int/int.md` §6.11, Route
    /// independence, rule 2).
    pub at_publication: BTreeSet<ModuleFullPath>,
}

/// A static import cycle — the closure has no topological order, so the
/// signature pre-pass cannot register it (mutual imports are not compiled;
/// `signature-body-prepass.md` §4 ratified user ruling). Carries the modules on
/// the back-edge path for a clean cycle diagnostic at the import site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CycleError {
    /// The modules forming the cycle, in discovery order, terminated by the
    /// repeated back-edge module (e.g. `[a, b, a]` for a 2-cycle).
    pub cycle: Vec<ModuleFullPath>,
}

/// The refusal of the first module the prelude reaches that receives it: its
/// cycle, and the place in its file where it is refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PreludeOffence {
    pub cycle: CycleError,
    pub place: Span,
}

impl PreludeOffence {
    /// The error, which the offender's text then locates.
    pub(crate) fn refusal(&self) -> CranelispError {
        CranelispError::ModuleError {
            message: format!("circular dependency detected: {}", self.cycle.render()),
            location: ErrorLocation::from_span(self.place),
        }
    }
}

impl CycleError {
    /// Render the cycle as `a -> b -> a` for a diagnostic message. A cycle
    /// through the prelude begins with the module that receives it,
    /// `x -> prelude -> x`, whichever module it was found from
    /// (`design/int/s130-src-defects.md` §38).
    pub fn render(&self) -> String {
        let mut cycle = self.cycle.clone();
        if let Some(at) = cycle
            .iter()
            .skip(1)
            .position(|m| m.as_ref() == crate::expander::PRELUDE_MODULE)
        {
            cycle.pop();
            cycle.rotate_left(at);
            cycle.push(cycle[0].clone());
        }
        cycle
            .iter()
            .map(|m| m.to_string())
            .collect::<Vec<_>>()
            .join(" -> ")
    }
}

/// Topologically order the static import closure rooted at `root`.
///
/// `import_decls` is the adjacency list: each entry `(m, deps)` names a module
/// `m` and the modules it directly imports (its Pass-0 import declarations).
/// Modules reachable from `root` but absent from `import_decls` are treated as
/// leaves (no outgoing edges) — e.g. already-loaded or compiler-seeded modules
/// whose decls the caller did not enumerate.
///
/// Returns [`ClosureOrder`] (leaves first, `root` last) on success, or
/// [`CycleError`] when a back-edge is found (the D0030 disposition — §4).
///
/// Pure over the edge list (no scheduler state). This is the static-graph
/// analogue of [`CompileScheduler::detect_cycle_locked`], which detects cycles
/// on the *live* `blocked_on` graph; here the graph is the *declared* import
/// graph, known before any body typechecks.
pub fn dependency_closure(
    root: &ModuleFullPath,
    import_decls: &[(ModuleFullPath, Vec<ModuleFullPath>)],
) -> Result<ClosureOrder, CycleError> {
    let adjacency: HashMap<&ModuleFullPath, &[ModuleFullPath]> = import_decls
        .iter()
        .map(|(m, deps)| (m, deps.as_slice()))
        .collect();

    // Three-colour DFS: White (unvisited) / Gray (on the current stack) /
    // Black (finished). A Gray re-visit is a back-edge → cycle. Post-order
    // emission yields a topological order with imports before importers.
    #[derive(Clone, Copy, PartialEq)]
    enum Colour {
        Gray,
        Black,
    }
    let mut colour: HashMap<ModuleFullPath, Colour> = HashMap::new();
    let mut order: Vec<ModuleFullPath> = Vec::new();
    // Explicit stack of (node, parent-path-prefix-len) to recover the cycle
    // path without recursion (deep closures must not blow the call stack).
    let mut path: Vec<ModuleFullPath> = Vec::new();
    // Work stack entries: Enter(node) pushes children; Exit(node) emits.
    enum Step {
        Enter(ModuleFullPath),
        Exit(ModuleFullPath),
    }
    let mut work: Vec<Step> = vec![Step::Enter(root.clone())];

    while let Some(step) = work.pop() {
        match step {
            Step::Enter(node) => {
                match colour.get(&node) {
                    Some(Colour::Black) => continue, // already finished
                    Some(Colour::Gray) => {
                        // Back-edge — reconstruct the cycle from `path`.
                        let start = path.iter().position(|m| *m == node).unwrap_or(0);
                        let mut cycle: Vec<ModuleFullPath> = path[start..].to_vec();
                        cycle.push(node);
                        return Err(CycleError { cycle });
                    }
                    None => {}
                }
                colour.insert(node.clone(), Colour::Gray);
                path.push(node.clone());
                work.push(Step::Exit(node.clone()));
                if let Some(deps) = adjacency.get(&node) {
                    for dep in deps.iter() {
                        if colour.get(dep) != Some(&Colour::Black) {
                            work.push(Step::Enter(dep.clone()));
                        }
                    }
                }
            }
            Step::Exit(node) => {
                // Only emit/pop on the first Exit for this node.
                if colour.get(&node) == Some(&Colour::Gray) {
                    colour.insert(node.clone(), Colour::Black);
                    // Pop the matching path entry (it is the last occurrence).
                    if let Some(pos) = path.iter().rposition(|m| *m == node) {
                        path.remove(pos);
                    }
                    order.push(node);
                }
            }
        }
    }

    Ok(ClosureOrder {
        order,
        at_publication: BTreeSet::new(),
    })
}

impl From<SchedulerError> for CranelispError {
    fn from(e: SchedulerError) -> Self {
        match e {
            SchedulerError::NotLoaded { .. } => CranelispError::ModuleError {
                message: e.to_string(),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            },
            SchedulerError::ModuleFailed {
                module,
                message,
                location,
            } => CranelispError::ModuleError {
                message: format!("module '{}' failed: {}", module, message),
                location,
            },
            SchedulerError::InmemIncomplete { module } => CranelispError::ModuleError {
                message: format!("in-memory codegen incomplete for '{}'", module),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            },
            SchedulerError::ObjectIncomplete { module } => CranelispError::ModuleError {
                message: format!("object codegen incomplete for '{}'", module),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            },
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests;
