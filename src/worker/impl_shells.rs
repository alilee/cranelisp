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
//! parks the rollback with the home (row SH-2): the key's next writer applies
//! it first, and [`drain_pending_rollbacks`] visits the homes the session
//! noted at the start or end of each unit of work: a settle, a reload plan's
//! end, a code turn's end, a compile worker's cluster pass, and the batch
//! wait before `main` runs or links. So a token leaves its owner only by
//! commit, by rollback or parked with its home. A rollback the table refuses
//! is reported, never dropped.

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
            roll_back_or_park(&shared, tokens);
        }
    }
}

/// Roll each token back, latest first, without waiting (row SH-2;
/// `design/int/s117-conformance-recovery.md` §2.4.1). A token whose home
/// table is held is parked with its home, whose next writer of the key
/// applies it, and the home joins the session's set of homes to visit. The
/// registry admits one live token per key, so each token is rolled back or
/// parked on its own.
fn roll_back_or_park(shared: &SharedState, tokens: Vec<StagedImplShell<Code>>) {
    for token in tokens.into_iter().rev() {
        let home = token.trait_home().clone();
        // A shell is not persisted (IS-1), so the rollback changes no content
        // a snapshot writes and opens no generation (`design/int/int.md` §7.7,
        // *Writes into a foreign trait home's table*).
        match shared.symbol_tables.try_get_mut(&home) {
            dashmap::try_result::TryResult::Present(mut table) => undo(&mut table, token),
            // An unloaded trait home took the shell with its table.
            dashmap::try_result::TryResult::Absent => {}
            dashmap::try_result::TryResult::Locked => {
                token.defer();
                homes_to_visit(shared).insert(home);
            }
        }
    }
}

/// Visit each home in the session's set where this thread provably holds no
/// table guard: the start or end of a unit of work. A free home applies every
/// rollback parked with it, reporting each refusal; a held one stays in the
/// set. Nothing waits.
pub(crate) fn drain_pending_rollbacks(shared: &SharedState) {
    let homes = std::mem::take(&mut *homes_to_visit(shared));
    if homes.is_empty() {
        return;
    }
    let mut still_held = std::collections::BTreeSet::new();
    for home in homes {
        match shared.symbol_tables.try_get_mut(&home) {
            dashmap::try_result::TryResult::Present(mut table) => {
                for refusal in table.roll_back_deferred_impl_shells() {
                    report_refused(&refusal.to_string());
                }
            }
            // A dropped table took its shells and their parked rollbacks.
            dashmap::try_result::TryResult::Absent => {}
            dashmap::try_result::TryResult::Locked => {
                still_held.insert(home);
            }
        }
    }
    homes_to_visit(shared).extend(still_held);
}

/// The session's teardown: once no compile exists, one last visit. A parked
/// rollback lives with its home's table and cannot outlive it, so nothing is
/// asserted.
pub(crate) fn drain_at_teardown(shared: &SharedState) {
    drain_pending_rollbacks(shared);
}

fn homes_to_visit(
    shared: &SharedState,
) -> std::sync::MutexGuard<'_, std::collections::BTreeSet<ModuleFullPath>> {
    shared
        .parked_shell_homes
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
