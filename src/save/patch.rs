//! A save into the file's own text (`design/int/s130-src-defects.md` §22.3):
//! the table's entries replace the forms of the file that hold them, the new
//! ones are added, and every other byte stays. [`check`] then compares the two
//! texts with no knowledge of how the new one was made.

use std::ops::Range;

use cranelisp_types::{ExportSpec, ImportSpec, ModuleFullPath, Sexp, Symbol};

use crate::process_form::form_dispatch::{FormKind, classify_form};
use crate::session_v4::EntryKey;

/// One entry of the table as a save writes it.
#[derive(Debug, Clone)]
pub(crate) struct Entry {
    /// The keys its records hold: a name, or an `impl`'s identity.
    pub(crate) keys: Vec<Symbol>,
    pub(crate) text: String,
    /// The form of `text`, flat.
    pub(crate) form: String,
    /// The text is what the user typed, not one the session rendered.
    pub(crate) typed: bool,
    /// The entry's position is in the file: the file holds it.
    pub(crate) from_file: bool,
    /// The entry is a macro call's.
    pub(crate) generated: bool,
    /// The forms, flat, that its records replaced since the last write.
    pub(crate) superseded: Vec<String>,
    /// The module's own macros its form uses.
    pub(crate) macros_used: Vec<Symbol>,
}

impl Entry {
    fn name(&self) -> String {
        self.keys
            .first()
            .map_or_else(|| self.form.clone(), Symbol::to_string)
    }
}

/// One form of a text; a `begin`'s members are each one.
struct Member {
    span: Range<usize>,
    flat: String,
    defines: Vec<EntryKey>,
    /// A structural form's section, in REPL §15.4 rule 4's order.
    section: Option<u8>,
}

/// A text's top-level forms, its members, and how many `begin` forms open it.
struct Forms {
    top: Vec<Member>,
    members: Vec<Member>,
    begins: usize,
    imports: Vec<ImportSpec>,
    exports: Vec<ExportSpec>,
    mods: Vec<String>,
    platforms: Vec<String>,
}

fn forms(text: &str, module: &ModuleFullPath) -> Result<Forms, String> {
    let parsed = cranelisp_frontend::parse(text).map_err(|_| "it does not parse".to_string())?;
    let mut forms = Forms {
        top: Vec::new(),
        members: Vec::new(),
        begins: 0,
        imports: Vec::new(),
        exports: Vec::new(),
        mods: Vec::new(),
        platforms: Vec::new(),
    };
    for form in parsed {
        if cranelisp_frontend::is_begin(&form) {
            forms.begins += 1;
        }
        let top = member(&form, module, &mut forms);
        forms.top.push(top);
        for inner in cranelisp_frontend::flatten_begin(form) {
            let mut ignored = Forms {
                top: Vec::new(),
                members: Vec::new(),
                begins: 0,
                imports: Vec::new(),
                exports: Vec::new(),
                mods: Vec::new(),
                platforms: Vec::new(),
            };
            let inner = member(&inner, module, &mut ignored);
            forms.members.push(inner);
        }
    }
    Ok(forms)
}

/// `form` as a member, its declarations recorded on `into`.
fn member(form: &Sexp, module: &ModuleFullPath, into: &mut Forms) -> Member {
    let span = form.span();
    let section = match classify_form(form, module) {
        Ok(FormKind::Platform(spec)) => {
            into.platforms.push(spec.name.to_string());
            Some(0)
        }
        Ok(FormKind::Mod(decl)) => {
            into.mods.push(decl.name.to_string());
            Some(1)
        }
        Ok(FormKind::Export(specs)) => {
            into.exports.extend(specs);
            Some(2)
        }
        Ok(FormKind::Import(specs)) => {
            into.imports.extend(specs);
            Some(3)
        }
        _ => None,
    };
    let defines = if cranelisp_frontend::is_begin(form) || section.is_some() {
        Vec::new()
    } else {
        super::entry_keys(form, module)
            .into_iter()
            .map(|(_, key)| key)
            .collect()
    };
    Member {
        span: span.start as usize..span.end as usize,
        flat: form.format_flat(),
        defines,
        section,
    }
}

/// The table's structural forms a save writes where the file lacks them.
pub(crate) struct Declared<'t> {
    pub(crate) platforms: Vec<String>,
    pub(crate) mods: &'t [cranelisp_types::ModDecl],
    pub(crate) imports: Vec<&'t ImportSpec>,
    pub(crate) exports: &'t [ExportSpec],
}

/// One change to the old text: `range` becomes `text`.
struct Edit {
    range: Range<usize>,
    text: String,
}

/// `old` with `list`'s entries and `declared`'s missing forms written in.
/// `resolve` names the record a file form's key belongs to.
pub(crate) fn patch(
    old: &str,
    list: &[Entry],
    declared: &Declared<'_>,
    module: &ModuleFullPath,
    resolve: &dyn Fn(&EntryKey) -> Option<Symbol>,
) -> Result<String, String> {
    let nl = line_ending(old);
    let file = forms(old, module)?;
    let preamble = preamble_end(old);
    let keys: Vec<Vec<Symbol>> = file
        .members
        .iter()
        .map(|member| member.defines.iter().filter_map(resolve).collect())
        .collect();
    let shares = |i: usize, entry: &Entry| keys[i].iter().any(|key| entry.keys.contains(key));
    let mut used = vec![false; file.members.len()];
    let mut edits: Vec<Edit> = Vec::new();
    let mut appended: Vec<String> = Vec::new();
    for entry in list {
        // A call takes over the written forms its records name as replaced:
        // each goes, but a `defmacro` standing before the call, which the
        // forms between may use and the call redefines below them (§22.4,
        // *Takeovers that involve macros*, rule 1).
        let mut taken_over = false;
        if entry.generated {
            let call = free(&used)
                .find(|&i| {
                    let member = &file.members[i];
                    member.flat == entry.form
                        || member.defines.is_empty() && entry.superseded.contains(&member.flat)
                })
                .map_or(usize::MAX, |i| file.members[i].span.start);
            let written: Vec<usize> = free(&used)
                .filter(|&i| {
                    let member = &file.members[i];
                    entry.superseded.contains(&member.flat)
                        && !member.defines.is_empty()
                        && !(is_defmacro(&member.flat) && member.span.start < call)
                })
                .collect();
            for i in written {
                used[i] = true;
                taken_over = true;
                edits.push(Edit {
                    range: file.members[i].span.clone(),
                    text: String::new(),
                });
            }
        }
        let found = if let Some(i) = free(&used).find(|&i| file.members[i].flat == entry.form) {
            Some((
                i,
                entry.typed && old[file.members[i].span.clone()] != entry.text,
            ))
        } else if let Some(i) = free(&used).find(|&i| !entry.generated && shares(i, entry)) {
            Some((i, true))
        } else if let Some(i) =
            free(&used).find(|&i| entry.superseded.contains(&file.members[i].flat))
        {
            Some((i, true))
        } else if taken_over {
            appended.push(entry.text.clone());
            continue;
        } else {
            None
        };
        let Some((i, replace)) = found else {
            if entry.from_file {
                return Err(format!(
                    "`{}` was read from the file and is not found there; this is a defect",
                    entry.name()
                ));
            }
            if free(&used).any(|i| shares(i, entry)) {
                return Err(format!(
                    "the file still defines `{}`, which would stand twice; this is a defect",
                    entry.name()
                ));
            }
            appended.push(entry.text.clone());
            continue;
        };
        used[i] = true;
        let span = file.members[i].span.clone();
        let text = if replace {
            entry.text.clone()
        } else {
            old[span.clone()].to_string()
        };
        // A function moves to just after a later macro it uses, or to the end
        // with a macro the file does not hold yet.
        let macros: Vec<Option<usize>> = entry
            .macros_used
            .iter()
            .map(|name| (0..file.members.len()).find(|&j| keys[j].contains(name)))
            .collect();
        let target = if macros.iter().any(Option::is_none) {
            Some(None)
        } else {
            macros
                .iter()
                .flatten()
                .copied()
                .filter(|&j| file.members[j].span.start > span.start)
                .max_by_key(|&j| file.members[j].span.start)
                .map(Some)
        };
        let Some(target) = target else {
            if replace {
                edits.push(Edit { range: span, text });
            }
            continue;
        };
        let block = block(old, &span, preamble);
        let moved = format!(
            "{}{text}{}",
            &old[block.start..span.start],
            &old[span.end..block.end]
        );
        edits.push(Edit {
            range: block,
            text: String::new(),
        });
        match target {
            Some(j) => edits.push(after(old, &file.members[j].span, format!("{nl}{moved}"))),
            None => appended.push(moved),
        }
    }
    edits.extend(structural(old, &file, declared, nl, preamble));
    let mut new = apply(old, edits)?;
    for text in appended {
        append(&mut new, &text, nl);
    }
    // A comment the edit left on the first line is not read as a preamble.
    if cranelisp_frontend::capture_module_preamble(&new)
        != cranelisp_frontend::capture_module_preamble(old)
        && new.starts_with(&old[..preamble])
    {
        new.insert_str(preamble, nl);
    }
    Ok(new)
}

/// The edits that add the structural forms the table lists and the file
/// lacks, each by the placement table of §22.3.
fn structural(
    old: &str,
    file: &Forms,
    declared: &Declared<'_>,
    nl: &str,
    preamble: usize,
) -> Vec<Edit> {
    let mut missing: Vec<(u8, String, bool)> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for name in &declared.platforms {
        if !file.platforms.contains(name) && seen.insert(format!("p{name}")) {
            missing.push((0, format!("(platform {name})"), false));
        }
    }
    for decl in declared.mods {
        let name = decl.name.to_string();
        if !file.mods.contains(&name) && seen.insert(format!("m{name}")) {
            missing.push((
                1,
                super::generate_mod_decls(std::slice::from_ref(decl)),
                false,
            ));
        }
    }
    let mut imports = file.imports.clone();
    let mut exports = file.exports.clone();
    let opening = file.top.iter().take_while(|form| form.section.is_some());
    let mut top_imports = opening
        .clone()
        .filter(|form| form.section == Some(3))
        .count();
    let mut top_exports = opening.filter(|form| form.section == Some(2)).count();
    let aliases = |imports: &[ImportSpec], exports: &[ExportSpec]| {
        let mut routes =
            crate::imports::SpecResolver::of(declared.mods, imports, exports).alias_targets();
        routes.sort_by(|a, b| format!("{a:?}").cmp(&format!("{b:?}")));
        routes
    };
    let rendered_imports: Vec<String> = file.imports.iter().map(import_text).collect();
    for spec in &declared.imports {
        let text = import_text(spec);
        if rendered_imports.contains(&text) || !seen.insert(text.clone()) {
            continue;
        }
        let mut at_top = imports.clone();
        at_top.insert(top_imports, (*spec).clone());
        let mut at_end = imports.clone();
        at_end.push((*spec).clone());
        let below = aliases(&at_top, &exports) != aliases(&at_end, &exports);
        imports = if below { at_end } else { at_top };
        if !below {
            top_imports += 1;
        }
        missing.push((3, text, below));
    }
    let file_pairs: Vec<String> = file.exports.iter().map(export_pair).collect();
    let mut pairs = Vec::new();
    let mut below = false;
    for spec in declared.exports {
        let pair = export_pair(spec);
        if file_pairs.contains(&pair) || pairs.contains(&pair) {
            continue;
        }
        let mut at_top = exports.clone();
        at_top.insert(top_exports, spec.clone());
        let mut at_end = exports.clone();
        at_end.push(spec.clone());
        below |= aliases(&imports, &at_top) != aliases(&imports, &at_end);
        exports = if below { at_end } else { at_top };
        top_exports += 1;
        pairs.push(pair);
    }
    if !pairs.is_empty() {
        missing.push((2, format!("(export [{}])", pairs.join(" ")), below));
    }
    let opening: Vec<&Member> = file
        .top
        .iter()
        .take_while(|form| form.section.is_some())
        .collect();
    let mut edits = Vec::new();
    let mut first = Vec::new();
    for (section, text, below) in missing {
        let last_of = |forms: &mut dyn Iterator<Item = &Member>| {
            forms
                .filter(|form| form.section.is_some_and(|s| s <= section))
                .max_by_key(|form| (form.section == Some(section), form.span.start))
                .map(|form| form.span.clone())
        };
        let place = if below {
            file.top
                .iter()
                .filter(|form| form.section == Some(section))
                .map(|form| form.span.clone())
                .last()
        } else {
            let same = opening
                .iter()
                .filter(|form| form.section == Some(section))
                .map(|form| form.span.clone())
                .last();
            same.or_else(|| last_of(&mut opening.iter().copied()))
        };
        match place {
            Some(span) => edits.push(after(old, &span, format!("{nl}{text}"))),
            None => first.push(text),
        }
    }
    if !first.is_empty() {
        let text: String = first.iter().map(|form| format!("{form}{nl}")).collect();
        match file.top.first() {
            Some(form) => {
                let at = block(old, &form.span, preamble).start;
                edits.push(Edit {
                    range: at..at,
                    text: format!("{text}{nl}"),
                });
            }
            None => {
                let mut whole = old.to_string();
                for form in &first {
                    append(&mut whole, form, nl);
                }
                edits.push(Edit {
                    range: old.len()..old.len(),
                    text: whole[old.len()..].to_string(),
                });
            }
        }
    }
    edits
}

/// `old` with each of `mods` it does not declare added by the placement table
/// of §22.3; `None` when `old` does not parse.
pub(crate) fn declared_into(
    old: &str,
    mods: &[cranelisp_types::ModDecl],
    module: &ModuleFullPath,
) -> Option<String> {
    let file = forms(old, module).ok()?;
    let declared = Declared {
        platforms: Vec::new(),
        mods,
        imports: Vec::new(),
        exports: &[],
    };
    let edits = structural(old, &file, &declared, line_ending(old), preamble_end(old));
    apply(old, edits).ok()
}

fn import_text(spec: &ImportSpec) -> String {
    format!(
        "(import [{}])",
        super::render_pair(&spec.module, spec.alias.as_ref(), &spec.names)
    )
}

fn export_pair(spec: &ExportSpec) -> String {
    super::render_pair(&spec.module, spec.alias.as_ref(), &spec.names)
}

/// `text` inserted after the form at `span`: at the end of its line when only
/// blanks or a comment follow there, else directly after the form.
fn after(old: &str, span: &Range<usize>, text: String) -> Edit {
    let end = line_end(old, span.end);
    let at = if quiet(&old[span.end..end]) {
        end
    } else {
        span.end
    };
    Edit {
        range: at..at,
        text,
    }
}

/// `text` added at the end of `new`, after a blank line.
fn append(new: &mut String, text: &str, nl: &str) {
    if !new.is_empty() {
        if !new.ends_with('\n') {
            new.push_str(nl);
        }
        let body = new.trim_end_matches(['\n', '\r']);
        let last = &new[body.len()..];
        let last_line = body.rsplit('\n').next().unwrap_or("");
        if last.matches('\n').count() < 2 && !last_line.trim().is_empty() {
            new.push_str(nl);
        }
    }
    new.push_str(text);
    new.push_str(nl);
}

/// `old` with `edits` made; insertions at a place come before a change there.
fn apply(old: &str, mut edits: Vec<Edit>) -> Result<String, String> {
    edits.sort_by_key(|edit| (edit.range.start, edit.range.end));
    let mut new = String::with_capacity(old.len());
    let mut at = 0;
    for edit in edits {
        if edit.range.start < at {
            return Err("two of its changes overlap; this is a defect".to_string());
        }
        new.push_str(&old[at..edit.range.start]);
        new.push_str(&edit.text);
        at = edit.range.end;
    }
    new.push_str(&old[at..]);
    Ok(new)
}

/// The members no entry has taken yet.
fn free(used: &[bool]) -> impl Iterator<Item = usize> + '_ {
    (0..used.len()).filter(move |&i| !used[i])
}

/// The line ending of the text's first line.
fn line_ending(text: &str) -> &'static str {
    match text.find('\n') {
        Some(at) if text[..at].ends_with('\r') => "\r\n",
        _ => "\n",
    }
}

/// Where the line holding `at` ends, before its line ending.
fn line_end(text: &str, at: usize) -> usize {
    match text[at..].find('\n') {
        Some(offset) if text[..at + offset].ends_with('\r') => at + offset - 1,
        Some(offset) => at + offset,
        None => text.len(),
    }
}

fn line_start(text: &str, at: usize) -> usize {
    text[..at].rfind('\n').map_or(0, |newline| newline + 1)
}

/// Only blanks or a comment.
fn quiet(rest: &str) -> bool {
    let rest = rest.trim();
    rest.is_empty() || rest.starts_with(';')
}

/// Where the preamble ends: after the comment lines that open the file.
fn preamble_end(text: &str) -> usize {
    let mut end = 0;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim();
        if trimmed.is_empty() || !trimmed.starts_with(';') {
            break;
        }
        end += line.len();
    }
    end
}

/// The form at `span` with the comment lines directly above it, the preamble
/// excepted, and the comment after it on its line.
fn block(text: &str, span: &Range<usize>, preamble: usize) -> Range<usize> {
    let own = line_start(text, span.start);
    let mut start = span.start;
    if text[own..span.start].trim().is_empty() {
        start = own;
        while start > preamble && start > 0 {
            let above = line_start(text, start - 1);
            if above < preamble || !text[above..start].trim().starts_with(';') {
                break;
            }
            start = above;
        }
    }
    let end = line_end(text, span.end);
    let end = if quiet(&text[span.end..end]) {
        end
    } else {
        span.end
    };
    start..end
}

/// Whether a member's flat form is a `defmacro`.
fn is_defmacro(flat: &str) -> bool {
    flat.starts_with("(defmacro ")
}

/// Refuse `new` unless it is `old` with only `list`'s changes made (§22.3,
/// *The check before the write*). Nothing from the writer is used.
pub(crate) fn check(
    old: &str,
    new: &str,
    list: &[Entry],
    module: &ModuleFullPath,
) -> Result<(), String> {
    let before = forms(old, module)?;
    let after = forms(new, module).map_err(|error| format!("the text it would write: {error}"))?;
    // 1. Each entry once, each function after its macros, no new `begin`.
    for entry in list {
        let mut at = after.members.iter().filter(|m| m.flat == entry.form);
        let (Some(own), None) = (at.next(), at.next()) else {
            return Err(format!("`{}` would not stand once", entry.name()));
        };
        // A name stands once, but for a macro redefined in source order: every
        // definition before the entry's own form is a `defmacro` the old text
        // held, and none follows it (§22.4, rule 2).
        for key in &entry.keys {
            let earlier = |m: &Member| {
                m.span.start < own.span.start
                    && is_defmacro(&m.flat)
                    && before.members.iter().any(|b| b.flat == m.flat)
            };
            if after.members.iter().any(|m| {
                m.defines.contains(&EntryKey::Name(key.clone()))
                    && m.span != own.span
                    && !earlier(m)
            }) {
                return Err(format!("`{key}` would be defined twice"));
            }
        }
        for name in &entry.macros_used {
            let defines = |m: &&Member| m.defines.contains(&EntryKey::Name(name.clone()));
            if let Some(defining) = after.members.iter().find(defines)
                && defining.span.start > own.span.start
            {
                return Err(format!(
                    "`{}` would stand before the macro `{name}` it uses",
                    entry.name()
                ));
            }
        }
    }
    if after.begins != before.begins {
        return Err("a top-level `begin` would be added or lost".to_string());
    }
    // 4. The preamble.
    if cranelisp_frontend::capture_module_preamble(old)
        != cranelisp_frontend::capture_module_preamble(new)
    {
        return Err("its preamble would change".to_string());
    }
    // 2. What went and what arrived, form by form.
    let slice = |text: &'_ str, m: &Member| text[m.span.clone()].to_string();
    let gone = unmatched(&before.members, old, &after.members, new);
    let arrived = unmatched(&after.members, new, &before.members, old);
    for g in &gone {
        let replaced = list.iter().any(|e| e.superseded.contains(&g.flat))
            || arrived
                .iter()
                .any(|a| a.flat == g.flat || a.defines.iter().any(|k| g.defines.contains(k)));
        if !replaced {
            return Err(format!(
                "`{}` would leave the file, and nothing recorded what replaced it",
                slice(old, g)
            ));
        }
    }
    for a in &arrived {
        let held = list.iter().any(|e| e.form == a.flat)
            || (a.section.is_some() && !before.members.iter().any(|b| b.flat == a.flat));
        if !held {
            return Err(format!(
                "`{}` would be added, and no entry holds it",
                slice(new, a)
            ));
        }
    }
    // 3. Cut what went and arrived, and each moved form's block: the rest is
    // the old text, blank space aside.
    let mut cut_old: Vec<Range<usize>> = gone.iter().map(|m| m.span.clone()).collect();
    let mut cut_new: Vec<Range<usize>> = arrived.iter().map(|m| m.span.clone()).collect();
    for entry in list.iter().filter(|e| !e.macros_used.is_empty()) {
        let Some(now) = after.members.iter().find(|m| m.flat == entry.form) else {
            continue;
        };
        let was = before
            .members
            .iter()
            .find(|m| m.flat == entry.form || m.defines.iter().any(|k| now.defines.contains(k)));
        let Some(was) = was else { continue };
        let old_block = block(old, &was.span, preamble_end(old));
        let new_block = block(new, &now.span, preamble_end(new));
        let around = |text: &str, block: &Range<usize>, span: &Range<usize>| {
            format!(
                "{}{}",
                &text[block.start..span.start],
                &text[span.end..block.end]
            )
        };
        if around(old, &old_block, &was.span) != around(new, &new_block, &now.span) {
            return Err(format!("the comments of `{}` would change", entry.name()));
        }
        cut_old.push(old_block);
        cut_new.push(new_block);
    }
    if visible(old, cut_old) != visible(new, cut_new) {
        return Err("text outside the forms it changes would change".to_string());
    }
    Ok(())
}

/// The members of `these` whose text `those` lacks, counted.
fn unmatched<'m>(
    these: &'m [Member],
    text: &str,
    those: &[Member],
    other: &str,
) -> Vec<&'m Member> {
    let mut left: Vec<&str> = those.iter().map(|m| &other[m.span.clone()]).collect();
    these
        .iter()
        .filter(|m| {
            let own = &text[m.span.clone()];
            match left.iter().position(|t| *t == own) {
                Some(at) => {
                    left.swap_remove(at);
                    false
                }
                None => true,
            }
        })
        .collect()
}

/// `text` less `cuts`, with no blank space.
fn visible(text: &str, mut cuts: Vec<Range<usize>>) -> String {
    cuts.sort_by_key(|cut| cut.start);
    let mut kept = String::new();
    let mut at = 0;
    for cut in cuts {
        if cut.start > at {
            kept.push_str(&text[at..cut.start]);
        }
        at = at.max(cut.end);
    }
    kept.push_str(&text[at..]);
    kept.split_whitespace().collect()
}

#[cfg(test)]
mod tests;
