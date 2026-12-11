//! The owner of a checked cluster's uncommitted impl-shell tokens (row SH-1;
//! `design/int/s117-conformance-recovery.md` §2.4.1).
//!
//! On `Ok`, `check_forms` leaves every shell its cluster staged live in the
//! trait home's table and uncommitted, with the token held by the staging
//! table it checked into. Each caller takes the tokens into an owner in the
//! `Ok` arm, before the staging table can be consumed or dropped. The owner
//! then has exactly two ends:
//!
//! - publication commits each token, once the generation has published;
//! - every other end rolls each token back, latest first, in the live table
//!   of its trait home: the owner's `Drop` through the session, on any exit
//!   alike, or [`ImplShells::discard_in`] where a caller without a session
//!   holds the tables.
//!
//! Through the session nothing waits. A trait home's table that is held
//! defers the rollback to the session's queue of pending rollbacks, which
//! [`drain_pending_rollbacks`] retries at the start or end of each unit of
//! work: a settle, a reload plan's end, a code turn's end, a compile
//! worker's cluster pass, and the batch wait before `main` runs or links. So a
//! token leaves its owner only by commit, by rollback or onto the queue.
//! A rollback the table refuses is reported, never dropped.

use std::sync::Weak;

use cranelisp_types::{ModuleFullPath, StagedImplShell};

use crate::code::{Code, SessionSymbolTable};
use crate::session_v4::SharedState;

type Tables = dashmap::DashMap<ModuleFullPath, SessionSymbolTable>;

/// The uncommitted impl-shell tokens of one checked cluster.
#[must_use = "impl shells must be committed with their publication or rolled back"]
pub(crate) struct ImplShells {
    tokens: Vec<StagedImplShell<Code>>,
    /// The session the tokens roll back through. `None`: built without one,
    /// so the caller discards explicitly.
    session: Option<Weak<SharedState>>,
}

impl ImplShells {
    /// An owner of no tokens.
    pub(crate) fn none() -> Self {
        Self {
            tokens: Vec::new(),
            session: None,
        }
    }

    /// Take every token `staging` holds. `session` is what a drop rolls back
    /// through; a caller without one discards explicitly.
    pub(crate) fn take(staging: &mut SessionSymbolTable, session: Option<&SharedState>) -> Self {
        Self {
            tokens: staging.take_staged_impl_shells(),
            session: session.map(|shared| shared.this.clone()),
        }
    }

    /// Move `other`'s tokens after this owner's, in staging order.
    pub(crate) fn absorb(&mut self, mut other: ImplShells) {
        self.tokens.append(&mut other.tokens);
        if self.session.is_none() {
            self.session = other.session.take();
        }
    }

    /// Take any further tokens `staging` holds, after this owner's.
    pub(crate) fn take_more(&mut self, staging: &mut SessionSymbolTable) {
        self.tokens.append(&mut staging.take_staged_impl_shells());
    }

    /// Publication: accept every shell.
    pub(crate) fn commit(mut self) {
        for token in self.tokens.drain(..) {
            token.commit();
        }
    }

    /// Roll every shell back, latest first, in the live table of its trait
    /// home, waiting for a table another thread holds. Only for a caller
    /// with no session, which holds no guard on `tables`.
    pub(crate) fn discard_in(mut self, tables: &Tables) {
        for token in std::mem::take(&mut self.tokens).into_iter().rev() {
            let home = token.trait_home().clone();
            // No session, so no scheduler and no object pass to claim the
            // home: there is no generation to open.
            if let Some(mut table) = tables.get_mut(&home) {
                undo(&mut table, token);
            }
        }
    }
}

impl Drop for ImplShells {
    fn drop(&mut self) {
        if self.tokens.is_empty() {
            return;
        }
        let tokens = std::mem::take(&mut self.tokens);
        let Some(session) = &self.session else {
            report_refused(&format!(
                "{} impl shell(s) dropped unpublished by an owner with no session",
                tokens.len()
            ));
            return;
        };
        // An expired session took its tables, and their shells, with it.
        if let Some(shared) = session.upgrade() {
            roll_back_or_defer(&shared, tokens);
        }
    }
}

/// Roll each token back, latest first, without waiting. A token whose home
/// table is held goes to the session's queue, and so does every later token
/// for that home, keeping latest-first within each home; a token for a free
/// home rolls back past it.
fn roll_back_or_defer(shared: &SharedState, tokens: Vec<StagedImplShell<Code>>) {
    let held = roll_back_free(shared, tokens.into_iter().rev());
    if !held.is_empty() {
        pending_rollbacks(shared).extend(held);
    }
}

/// Retry the queued tokens, in the order queued, where this thread provably
/// holds no table guard: the start or end of a unit of work. A token whose
/// home is still held stays queued, with every later token for that home;
/// the others roll back. Nothing waits.
pub(crate) fn drain_pending_rollbacks(shared: &SharedState) {
    let mut pending = pending_rollbacks(shared);
    if pending.is_empty() {
        return;
    }
    let queued = std::mem::take(&mut *pending);
    *pending = roll_back_free(shared, queued.into_iter());
}

/// Roll back each token in `tokens`' order whose home table is free, and
/// return, in the same order, the tokens whose home is held: the first found
/// held, and every later one for a home already found held.
fn roll_back_free(
    shared: &SharedState,
    tokens: impl Iterator<Item = StagedImplShell<Code>>,
) -> Vec<StagedImplShell<Code>> {
    let mut held_homes: Vec<ModuleFullPath> = Vec::new();
    let mut held = Vec::new();
    for token in tokens {
        let home = token.trait_home().clone();
        if held_homes.contains(&home) {
            held.push(token);
            continue;
        }
        // A shell is not persisted (IS-1), so the rollback changes no content
        // a snapshot writes and opens no generation (`design/int/int.md` §7.7,
        // *Writes into a foreign trait home's table*).
        match shared.symbol_tables.try_get_mut(&home) {
            dashmap::try_result::TryResult::Present(mut table) => undo(&mut table, token),
            // An unloaded trait home took the shell with its table.
            dashmap::try_result::TryResult::Absent => {}
            dashmap::try_result::TryResult::Locked => {
                held_homes.push(home);
                held.push(token);
            }
        }
    }
    held
}

/// The session's teardown: once no compile exists, retry the queue a last
/// time; a token still queued would outlive its session.
pub(crate) fn drain_at_teardown(shared: &SharedState) {
    drain_pending_rollbacks(shared);
    if !std::thread::panicking() {
        debug_assert!(
            pending_rollbacks(shared).is_empty(),
            "impl-shell rollbacks still queued at session teardown"
        );
    }
}

fn pending_rollbacks(
    shared: &SharedState,
) -> std::sync::MutexGuard<'_, Vec<StagedImplShell<Code>>> {
    shared
        .pending_shell_rollbacks
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Roll `token` back in `table`, its home, reporting a refusal.
fn undo(table: &mut SessionSymbolTable, token: StagedImplShell<Code>) {
    if let Err(error) = table.rollback_trait_impl_shell(token) {
        report_refused(&error.to_string());
    }
}

/// Report a refused rollback: the shell it names stays live. A compiler
/// fault, written where a `Drop` can reach.
fn report_refused(message: &str) {
    #[cfg(test)]
    REFUSALS.with(|refusals| refusals.borrow_mut().push(message.to_string()));
    eprintln!("error: internal: impl shell rollback refused: {message}");
}

#[cfg(test)]
thread_local! {
    /// The refusals reported on this thread, for module tests.
    pub(crate) static REFUSALS: std::cell::RefCell<Vec<String>> =
        const { std::cell::RefCell::new(Vec::new()) };
}
