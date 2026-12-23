//! A macro call's entry (`design/int/s127-module-load-drive.md` §2.7, steps 1
//! to 4): the position it takes, §9.6.1's guard on its key set, and the
//! ownership of that set by every record the entry wrote.
//!
//! An entry opens when the walk replaces a written call by its output and
//! ends at the output's end. Its key set is complete only there, nested
//! calls included, so the guard runs at the end unless the output, holding
//! no call, already decided it at the entry.

use std::collections::BTreeSet;
use std::sync::Arc;

use cranelisp_types::{
    CranelispError, ErrorLocation, FQSymbol, ModuleFullPath, ReferenceScope, Sexp, Span,
};

use super::form_walk::WalkTarget;
use super::{AuthoredFacts, BuiltProgram, ModuleCompiler};
use crate::scheduler::{Expansion, OpenEntry, OriginatedForm};
use crate::session_v4::{AuthoredPosition, DefinitionOrigin, EntryKey, MacroCall};

/// An open entry, and where its forms begin among the attempt's kept forms
/// and staged records. Both are unknown until the attempt keeps the entry's
/// first form; a resumed attempt rebuilds them from the forms it keeps again.
pub(super) struct Open {
    pub(super) entry: OpenEntry,
    kept_from: Option<usize>,
    records_from: Option<usize>,
}

/// What one expansion step recognised: the form's own module's macros and
/// the modules of the qualified macro heads (`design/int/int.md` §7.6.2).
#[derive(Default)]
pub(super) struct Recognised {
    pub(super) macros_used: Vec<FQSymbol>,
    pub(super) macro_heads: BTreeSet<ModuleFullPath>,
}

impl Open {
    /// The entry a yielded attempt had open, resumed.
    pub(super) fn resumed(entry: &OpenEntry) -> Self {
        Open {
            entry: entry.clone(),
            kept_from: None,
            records_from: None,
        }
    }

    /// Whether `form` is one of this entry's emitted forms.
    pub(super) fn carries(&self, form: &OriginatedForm) -> bool {
        form.expansion
            .as_ref()
            .is_some_and(|expansion| Arc::ptr_eq(expansion, &self.entry.expansion))
    }

    /// A form of the entry is about to be kept at `kept` into `built`. The
    /// attempt's first such form marks where the entry's forms and records
    /// begin, and gives the attempt the entry's position, so an attempt that
    /// resumed the entry stages its records where the entry stands.
    pub(super) fn note_kept(&mut self, kept: usize, built: &mut BuiltProgram) {
        if self.records_from.is_some() {
            return;
        }
        self.kept_from = Some(kept);
        self.records_from = Some(built.records.len());
        if let Some(position) = self.entry.expansion.position {
            built.inherit_position(&self.entry.authored, position);
        }
    }

    /// The entry's forms define `key`.
    pub(super) fn define(&mut self, key: EntryKey) {
        if !self.entry.keys.contains(&key) {
            self.entry.keys.push(key);
        }
    }

    /// Join what one of the entry's expansion steps recognised.
    pub(super) fn recognise(&mut self, recognised: Recognised) {
        for fq in recognised.macros_used {
            if !self.entry.macros_used.contains(&fq) {
                self.entry.macros_used.push(fq);
            }
        }
        self.entry.macro_heads.extend(recognised.macro_heads);
    }

    /// The names of the macros the entry has checkpointed so far.
    pub(super) fn checkpointed_names(&self) -> std::collections::HashSet<String> {
        self.entry
            .published
            .iter()
            .map(|fq| fq.symbol.to_string())
            .collect()
    }

    /// The entry checkpointed `name`.
    pub(super) fn checkpointed(&mut self, name: FQSymbol) {
        if !self.entry.published.contains(&name) {
            self.entry.published.push(name);
        }
    }

    /// The facts a checkpoint of the entry publishes under: the entry's
    /// position and call, and a key set that never shrinks the live entry's,
    /// so a refusal before the end leaves it whole (step 4).
    pub(super) fn checkpoint_facts(
        &self,
        position: impl FnOnce() -> AuthoredPosition,
    ) -> AuthoredFacts {
        AuthoredFacts {
            position: self.entry.expansion.position.unwrap_or_else(position),
            origin: self.entry.expansion.origin.clone(),
            entry_keys: joined(&self.entry.previous, &self.entry.keys),
        }
    }
}

/// Step 1: enter `call`, written as `authored`, whose output's forms are
/// `emitted`, with the ids its walk began (§6.1). A call re-entering its live
/// entry takes the entry's position. When every emitted form is a definition
/// the output holds no call, so its key set is complete and §9.6.1's guard
/// decides here, before anything publishes.
pub(super) fn enter(
    ctx: &ModuleCompiler,
    target: &mut WalkTarget<'_, '_>,
    call: MacroCall,
    (authored, emitted): (&Sexp, &[Sexp]),
    expansion_ids: crate::expander::template_scope::ExpansionIds,
) -> Result<Open, CranelispError> {
    let live = if target.attempt.replaces_module_records() {
        None
    } else {
        live_macro_call_entry(ctx.introspection, target.module, &call)
    };
    let (previous, guarded) = match live {
        Some(live) => {
            if let Some(position) = live.position {
                target.built.inherit_position(authored, position);
            }
            let direct: Vec<EntryKey> = emitted
                .iter()
                .flat_map(|form| crate::save::entry_keys(form, target.module))
                .map(|(_, key)| key)
                .collect();
            let decided = direct.len() == emitted.len();
            if decided {
                guard(&call, &live.keys, &direct, &[], authored)?;
            }
            (live.keys, decided)
        }
        None => (Vec::new(), true),
    };
    let position = ctx
        .introspection
        .is_some()
        .then(|| target.built.position_of(ctx, authored));
    let expansion = Arc::new(Expansion {
        expanded: None,
        origin: DefinitionOrigin::Generated(call.clone()),
        entry_keys: Vec::new(),
        macros_used: Vec::new(),
        macro_heads: BTreeSet::new(),
        position,
    });
    Ok(Open {
        entry: OpenEntry {
            authored: authored.clone(),
            call,
            expansion,
            previous,
            guarded,
            keys: Vec::new(),
            macros_used: Vec::new(),
            macro_heads: BTreeSet::new(),
            published: Vec::new(),
            expansion_ids,
            pending_checkpoints: Vec::new(),
        },
        kept_from: None,
        records_from: None,
    })
}

/// Step 3: end `open`. Its key set is complete, so the guard runs if it has
/// not; a shrink refuses the re-entry, which keeps the macros it
/// checkpointed (§9.12.1) and publishes none of its other definitions,
/// because they publish with the cluster. A passing entry gives every form
/// and record it wrote the settled expansion and the whole key set.
pub(super) fn settle(
    ctx: &ModuleCompiler,
    target: &mut WalkTarget<'_, '_>,
    open: Open,
) -> Result<(), CranelispError> {
    let Open {
        entry,
        kept_from,
        records_from,
    } = open;
    if !entry.guarded
        && let Err(error) = guard(
            &entry.call,
            &entry.previous,
            &entry.keys,
            &entry.published,
            &entry.authored,
        )
    {
        own_settled(ctx, target.module, &entry);
        return Err(error);
    }
    let kept_from = kept_from.unwrap_or(target.kept.len());
    let carries = |form: &OriginatedForm| {
        form.expansion
            .as_ref()
            .is_some_and(|expansion| Arc::ptr_eq(expansion, &entry.expansion))
    };
    let forms: Vec<Sexp> = target.kept[kept_from..]
        .iter()
        .filter(|form| carries(form))
        .map(|form| form.form.clone())
        .collect();
    let settled = Arc::new(Expansion {
        expanded: Some(joined_forms(forms)),
        origin: entry.expansion.origin.clone(),
        entry_keys: entry.keys.clone(),
        // A macro the entry checkpointed stands at the entry's own position,
        // so it never orders the entry's records after it (repl §15.4 rule 2).
        macros_used: entry
            .macros_used
            .iter()
            .filter(|fq| !entry.published.contains(fq))
            .cloned()
            .collect(),
        macro_heads: entry.macro_heads.clone(),
        position: entry.expansion.position,
    });
    for form in &mut target.kept[kept_from..] {
        if carries(form) {
            form.expansion = Some(settled.clone());
        }
    }
    if let Some(from) = records_from {
        for (_, record) in &mut target.built.records[from..] {
            if record.origin.is_generated_by(&entry.call) {
                record.entry_keys = settled.entry_keys.clone();
                record.expanded = settled.expanded.clone();
                record.macros_used = settled.macros_used.clone();
            }
        }
    }
    // Until the cluster publishes, the live records own only what has
    // happened: the previous keys and the checkpoints that succeeded. The
    // whole set is owned at publication, so a cluster that fails claims
    // nothing it discarded.
    own_settled(ctx, target.module, &entry);
    target.built.own_at_publication(&entry.call, &entry.keys);
    Ok(())
}

/// What an entry's live records own before its cluster publishes, and after
/// a refusal (step 4): its previous key set joined with the names it
/// checkpointed, so it never shrinks and never claims a definition that has
/// not published.
pub(super) fn own_settled(ctx: &ModuleCompiler, module: &ModuleFullPath, entry: &OpenEntry) {
    let names: Vec<EntryKey> = entry
        .published
        .iter()
        .map(|fq| EntryKey::Name(fq.symbol.clone()))
        .collect();
    own(ctx, module, entry, &joined(&entry.previous, &names));
}

/// The words of §9.6.1's refusal of a re-entry, by which the session knows
/// the turn's save is withheld (`design/int/s130-src-defects.md` §22.4, rule 3).
const REENTRY_REFUSED: &str = "which the call generated; only an expansion that keeps every \
                               generated definition may replace them (spec §9.6.1)";

/// Whether `error` is §9.6.1's refusal of a re-entry.
pub(crate) fn is_reentry_refusal(error: &CranelispError) -> bool {
    error.to_string().contains(REENTRY_REFUSED)
}

/// §9.6.1's guard: a re-entry whose key set drops a key its live entry
/// owned (`previous`) is refused.
/// The refusal names the definitions the re-entry drops and, apart from
/// them, the macros it had already checkpointed, which stay in effect
/// (§9.6.1, §9.12.1). A decided refusal checkpointed none.
fn guard(
    call: &MacroCall,
    previous: &[EntryKey],
    keys: &[EntryKey],
    kept: &[cranelisp_types::FQSymbol],
    authored: &Sexp,
) -> Result<(), CranelispError> {
    let dropped: Vec<String> = previous
        .iter()
        .filter(|key| !keys.contains(key))
        .map(|key| format!("`{key}`"))
        .collect();
    if dropped.is_empty() {
        return Ok(());
    }
    let kept = match kept {
        [] => String::new(),
        [one] => format!(
            "; the macro `{}` it defined first remains in effect",
            one.symbol
        ),
        many => format!(
            "; the macros {} it defined first remain in effect",
            many.iter()
                .map(|name| format!("`{}`", name.symbol))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    };
    Err(CranelispError::TypeError {
        message: format!(
            "cannot re-enter this call of `{}`: its expansion no longer defines {}, \
             {REENTRY_REFUSED}{kept}",
            call.macro_name(),
            dropped.join(", ")
        ),
        location: ErrorLocation::from_span(authored.span()),
    })
}

/// Give every surviving record of `entry` the key set `keys`: the macros it
/// checkpointed and, for a re-entry, the live records of its call, so one
/// entry's records never disagree about what it owns and the guard reads
/// the same set from any of them (§9.6.1).
fn own(ctx: &ModuleCompiler, module: &ModuleFullPath, entry: &OpenEntry, keys: &[EntryKey]) {
    let Some(records) = ctx.introspection else {
        return;
    };
    for name in entry.published.iter().filter(|name| name.module == *module) {
        if let Some(mut record) = records.get_mut(name) {
            record.entry_keys = keys.to_vec();
        }
    }
    if entry.previous.is_empty() {
        return;
    }
    for mut record in records.iter_mut() {
        if record.key().module == *module && record.origin.is_generated_by(&entry.call) {
            record.entry_keys = keys.to_vec();
        }
    }
}

/// `first`, then each key of `then` not already in it.
fn joined(first: &[EntryKey], then: &[EntryKey]) -> Vec<EntryKey> {
    let mut keys = first.to_vec();
    keys.extend(then.iter().filter(|key| !first.contains(key)).cloned());
    keys
}

/// An entry's kept forms as one expansion: the form itself when there is
/// one, else a `begin` of them.
fn joined_forms(mut forms: Vec<Sexp>) -> Sexp {
    if forms.len() == 1
        && let Some(form) = forms.pop()
    {
        return form;
    }
    let mut items = vec![Sexp::Symbol(
        "begin".to_string(),
        Span::SYNTHETIC,
        ReferenceScope::Enclosing,
    )];
    items.extend(forms);
    Sexp::List(items, Span::SYNTHETIC)
}

/// A live macro-call entry: where it stands and the keys it owns.
struct MacroCallEntry {
    position: Option<AuthoredPosition>,
    keys: Vec<EntryKey>,
}

/// The live entry `call` generated in `module`, if any. Every record of one
/// entry carries its call, its position and its keys.
fn live_macro_call_entry(
    introspection: Option<&dashmap::DashMap<FQSymbol, crate::session_v4::Introspection>>,
    module: &ModuleFullPath,
    call: &MacroCall,
) -> Option<MacroCallEntry> {
    introspection?.iter().find_map(|record| {
        (record.key().module == *module && record.origin.is_generated_by(call)).then(|| {
            MacroCallEntry {
                position: record.position,
                keys: record.entry_keys.clone(),
            }
        })
    })
}
