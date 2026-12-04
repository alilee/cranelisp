//! The compiled pieces an owner's introspection record holds: the one writer
//! both install paths call, and the one read `/clif`, `/info` and `/disasm`
//! share (`design/int/int.md` §4.3.1–§4.3.2).

use std::collections::{BTreeMap, HashMap};

use cranelisp_backend::FunctionArtifacts;
use cranelisp_types::{
    CallableTarget, FQSymbol, InstanceLink, Life, ModuleFullPath, Realization, Type,
};

use crate::code::SessionSymbolTable;

use crate::session_v4::{Introspection, SharedState};
use crate::worker::callable_target_owner;

/// One owner's compiled pieces, one per target it compiled to, in target order.
pub(crate) type Pieces = BTreeMap<CallableTarget, FunctionArtifacts>;

/// One body movement an install committed: the target it displaced, if any,
/// and the target it installed, if any.
pub(crate) struct BodyMovement {
    pub(crate) displaced: Option<CallableTarget>,
    pub(crate) installed: Option<CallableTarget>,
}

impl BodyMovement {
    /// A recompile in place: the same target displaced and installed.
    pub(crate) fn in_place(target: &CallableTarget) -> Self {
        Self {
            displaced: Some(target.clone()),
            installed: Some(target.clone()),
        }
    }
}

/// Record the pieces an install committed, after its write guard is
/// released. Every displaced and installed target first loses its piece, then
/// each installed target receives its own artifact; one with no artifact is
/// left with no piece, which the read refuses. Pieces are filed under the
/// owner each target names. `store` is `None` exactly when the session does
/// not populate introspection.
pub(crate) fn record_installed_code(
    store: Option<&dashmap::DashMap<FQSymbol, Introspection>>,
    movements: Vec<BodyMovement>,
    mut artifacts: HashMap<CallableTarget, FunctionArtifacts>,
) {
    let Some(store) = store else {
        return;
    };
    // Removal finishes before any insertion: a target identity is reused
    // across generations, so one movement may install what another displaces.
    for target in movements
        .iter()
        .flat_map(|movement| movement.displaced.iter().chain(&movement.installed))
    {
        if let Some(owner) = callable_target_owner(target)
            && let Some(mut record) = store.get_mut(owner)
        {
            record.pieces.remove(target);
        }
    }
    for target in movements
        .into_iter()
        .filter_map(|movement| movement.installed)
    {
        if let Some(owner) = callable_target_owner(&target)
            && let Some(artifact) = artifacts.remove(&target)
        {
            store
                .entry(owner.clone())
                .or_default()
                .pieces
                .insert(target, artifact);
        }
    }
}

/// What an owner's introspection can show of the code it currently runs.
pub(crate) enum OwnerCode {
    /// Every live body has a piece whose address its slot holds, in target
    /// order.
    Current(Vec<FunctionArtifacts>),
    /// A live body runs code restored from the object cache; nothing was
    /// compiled for it this session.
    Restored,
    /// The owner has no live concrete body: a template, a type, a primitive.
    NoCode,
    /// A live body has no piece, or one its slot no longer holds.
    NotRecorded,
}

/// One live body, read under its module's table guard.
struct LiveBody {
    target: CallableTarget,
    ty: Type,
    word: usize,
    restored: bool,
}

/// Read `owner`'s code: its live bodies from its module's table, each paired
/// with its recorded piece. A piece counts only while its target's slot holds
/// the piece's address, so a record an install path forgot to update is
/// refused rather than shown.
pub(crate) fn read_owner_code(shared: &SharedState, owner: &FQSymbol) -> OwnerCode {
    let bodies = match shared.symbol_tables.get(&owner.module) {
        Some(table) => live_bodies(&table, |target, _| {
            callable_target_owner(target) == Some(owner)
        }),
        None => Vec::new(),
    };
    owner_code(judge_bodies(shared, bodies))
}

/// One concrete body a name denotes, with what its introspection can show
/// of it; each body is judged on its own.
pub(crate) struct NamedBody {
    pub(crate) ty: Type,
    pub(crate) code: BodyCode,
}

/// What one live body's introspection can show of the code it runs.
pub(crate) enum BodyCode {
    /// Its piece, whose address its slot holds.
    Current(FunctionArtifacts),
    /// It runs code restored from the object cache; nothing was compiled for
    /// it this session. Names its module, which `/mod` recompiles.
    Restored(ModuleFullPath),
    /// It has no piece, or one its slot no longer holds.
    NotRecorded,
}

/// Read the code of every concrete body a name denotes (REPL §3.10): the
/// owner's own bodies and, in any module, each instance compiled from one of
/// its templates, in target order. Empty when the name has no live concrete
/// body. `/info`'s size reads the owner's own bodies only
/// (`read_owner_code`).
pub(crate) fn read_name_code(shared: &SharedState, owner: &FQSymbol) -> Vec<NamedBody> {
    judge_bodies(shared, name_live_bodies(shared, owner))
}

/// The live concrete bodies a name denotes, in every module.
fn name_live_bodies(shared: &SharedState, owner: &FQSymbol) -> Vec<LiveBody> {
    let mut bodies = Vec::new();
    for table in shared.symbol_tables.iter() {
        bodies.extend(live_bodies(&table, |target, minted_from| {
            callable_target_owner(target) == Some(owner)
                || minted_from
                    .is_some_and(|link| callable_target_owner(&link.template) == Some(owner))
        }));
    }
    bodies
}

/// The live concrete bodies of `table` whose target and template link `keep`
/// accepts.
fn live_bodies(
    table: &SessionSymbolTable,
    keep: impl Fn(&CallableTarget, Option<&InstanceLink>) -> bool,
) -> Vec<LiveBody> {
    table
        .codegen_targets()
        .filter_map(|(target, arm)| match &arm.life {
            Life::Concrete {
                slot,
                realization: Realization::Body { code, .. },
                minted_from,
                ..
            } if keep(&target, minted_from.as_ref()) => Some(LiveBody {
                word: table.got.load_slot(slot.index()) as usize,
                restored: matches!(code, Some(crate::code::Code::Linker(_))),
                ty: arm.scheme.ty.clone(),
                target,
            }),
            _ => None,
        })
        .collect()
}

/// Judge each live body against its owner's recorded piece, in target order.
fn judge_bodies(shared: &SharedState, mut bodies: Vec<LiveBody>) -> Vec<NamedBody> {
    bodies.sort_by(|a, b| a.target.cmp(&b.target));
    bodies
        .into_iter()
        .map(|body| {
            let code = judge_body(shared, &body);
            NamedBody { ty: body.ty, code }
        })
        .collect()
}

/// What one live body can show: restored code is never shown, and a piece
/// counts only while its target's slot holds the piece's address, so a
/// record an install path forgot to update is refused rather than shown.
fn judge_body(shared: &SharedState, body: &LiveBody) -> BodyCode {
    let owner = callable_target_owner(&body.target);
    if body.restored
        && let Some(owner) = owner
    {
        return BodyCode::Restored(owner.module.clone());
    }
    let piece = shared
        .introspection
        .as_ref()
        .zip(owner)
        .and_then(|(store, owner)| store.get(owner))
        .and_then(|record| record.pieces.get(&body.target).cloned());
    match piece {
        Some(piece) if piece.jit_address() == Some(body.word) => BodyCode::Current(piece),
        _ => BodyCode::NotRecorded,
    }
}

/// The owner's code as one answer: no code without a body, restored when any
/// body is, not recorded when any body is, and otherwise every body's piece.
fn owner_code(bodies: Vec<NamedBody>) -> OwnerCode {
    if bodies.is_empty() {
        return OwnerCode::NoCode;
    }
    if bodies
        .iter()
        .any(|body| matches!(body.code, BodyCode::Restored(_)))
    {
        return OwnerCode::Restored;
    }
    let mut current = Vec::with_capacity(bodies.len());
    for body in bodies {
        match body.code {
            BodyCode::Current(piece) => current.push(piece),
            _ => return OwnerCode::NotRecorded,
        }
    }
    OwnerCode::Current(current)
}

/// The pieces' CLIF in target order, one `function` per piece; `None` when a
/// piece was compiled without CLIF.
pub(crate) fn clif_text(pieces: &[FunctionArtifacts]) -> Option<String> {
    let texts: Option<Vec<&str>> = pieces.iter().map(FunctionArtifacts::clif_ir).collect();
    texts.map(|texts| texts.join("\n"))
}

#[cfg(test)]
mod tests;
