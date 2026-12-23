//! An agent's document edit of a module's file: one block changes and every
//! other byte stays (`design/int/s130-src-defects.md` §22.2).
//!
//! [`edited_source`] writes the new text and checks it before anyone saves it.
//! The check finds the edited span in the old text itself, so a writer that
//! takes too much is refused and not believed.

use std::ops::Range;

use cranelisp_frontend::capture_module_preamble;
use cranelisp_types::{ModuleFullPath, Sexp, Symbol};

use super::{generate_preamble, reconcile_docstring};
use crate::code::SessionSymbolTable;
use crate::session_v4::{EntryKey, Introspection};

/// What an edit of a module's documentation changes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DocumentEdit {
    /// The module's preamble, as prose without comment markers; `None` clears
    /// it.
    Preamble(Option<String>),
    /// The docstring of the function bound to `symbol`.
    Docstring { symbol: Symbol, text: String },
}

impl DocumentEdit {
    /// Make the edit in `table`.
    pub(crate) fn apply(&self, table: &mut SessionSymbolTable) -> Result<(), String> {
        match self {
            DocumentEdit::Preamble(text) => {
                table.module_preamble = text.clone();
                Ok(())
            }
            DocumentEdit::Docstring { symbol, text } => table
                .set_function_docstring(symbol, text.clone())
                .map_err(|error| error.to_string()),
        }
    }
}

/// `old`, the text of `module`'s file, with `edit` made in it, or why it
/// cannot be. `authored` is the form the session holds for the function a
/// docstring edit names: a file that holds another form for it is behind the
/// session, and is refused.
pub(crate) fn edited_source(
    old: &str,
    edit: &DocumentEdit,
    module: &ModuleFullPath,
    authored: Option<&Sexp>,
) -> Result<String, String> {
    let new = splice(old, edit, module, authored)?;
    check(old, &new, edit, module)?;
    Ok(new)
}

/// What the session holds of the function an edit documents, with the edit
/// made in it (`design/int/s130-src-defects.md` §22.2, *The recorded text
/// follows the edit*). A save writes the text only when it reads as the form,
/// so the two change together.
pub(crate) struct EditedRecord {
    symbol: Symbol,
    source: Option<String>,
    form: Sexp,
}

impl EditedRecord {
    /// The edit made in `record`, the record of the function `edit` names,
    /// whose authored form is `authored`. The record's own text is edited and
    /// not replaced by the file's, which may lack a comment the session holds.
    /// Text the edit cannot be made in stays, and the save writes the form.
    /// `None` for a preamble edit, which is in no record.
    pub(crate) fn of(
        record: &Introspection,
        authored: &Sexp,
        edit: &DocumentEdit,
        module: &ModuleFullPath,
    ) -> Option<Self> {
        let DocumentEdit::Docstring { symbol, text } = edit else {
            return None;
        };
        Some(EditedRecord {
            symbol: symbol.clone(),
            source: record.source.as_ref().map(|source| {
                edited_source(source, edit, module, None).unwrap_or_else(|_| source.clone())
            }),
            form: documented(authored, text),
        })
    }

    /// Put the edit in the function's record. Everything else the record
    /// holds is of the definition, which an edit does not change.
    pub(crate) fn install(
        self,
        introspection: &dashmap::DashMap<cranelisp_types::FQSymbol, Introspection>,
        module: &ModuleFullPath,
    ) {
        let function = cranelisp_types::FQSymbol {
            module: module.clone(),
            symbol: self.symbol,
        };
        if let Some(mut record) = introspection.get_mut(&function) {
            record.source = self.source;
            record.sexp = Some(self.form);
        }
    }
}

fn splice(
    old: &str,
    edit: &DocumentEdit,
    module: &ModuleFullPath,
    authored: Option<&Sexp>,
) -> Result<String, String> {
    match edit {
        DocumentEdit::Preamble(text) => {
            let lines = capture_module_preamble(old).map_or(0, |block| block.split('\n').count());
            let end = old.split_inclusive('\n').take(lines).map(str::len).sum();
            let (block, rest) = old.split_at(end);
            Ok(match text {
                None => rest.to_string(),
                Some(text) => {
                    let below = if block.is_empty() {
                        blank_line_below(rest)
                    } else {
                        line_ending(block)
                    };
                    format!("{}{below}{rest}", generate_preamble(text))
                }
            })
        }
        DocumentEdit::Docstring { symbol, text } => {
            let form = function_form(&parse(old)?, symbol, module)?;
            if authored.is_some_and(|authored| {
                documented(authored, text).format_flat() != documented(&form, text).format_flat()
            }) {
                return Err(no_form(symbol));
            }
            let slot = docstring_slot(&form).ok_or_else(|| no_form(symbol))?;
            let literal = Sexp::Str(text.clone(), form.span()).format_flat();
            let space = if slot.is_empty() { " " } else { "" };
            Ok(format!(
                "{}{space}{literal}{}",
                &old[..slot.start],
                &old[slot.end..]
            ))
        }
    }
}

/// What separates a new preamble from `rest`, the whole of a file that had
/// none: its line's end, and a blank line unless one is there.
fn blank_line_below(rest: &str) -> &'static str {
    match rest.split_inclusive('\n').next() {
        Some(first) if !first.trim().is_empty() => "\n\n",
        _ => "\n",
    }
}

/// The line ending `block` ends with, if any.
fn line_ending(block: &str) -> &str {
    &block[block.trim_end_matches(['\n', '\r']).len()..]
}

/// Refuse `new` unless it is `old` with `edit` made and nothing else changed:
/// its forms are the old ones but for the named docstring, its preamble is
/// the one asked for, and every byte outside the edited span is the old
/// file's.
fn check(old: &str, new: &str, edit: &DocumentEdit, module: &ModuleFullPath) -> Result<(), String> {
    let old_forms = parse(old)?;
    let (span, preamble, target) = match edit {
        DocumentEdit::Preamble(text) => {
            let block: Range<usize> = 0..old
                .split_inclusive('\n')
                .take_while(|line| line.trim_start().starts_with(';'))
                .map(str::len)
                .sum();
            let span = match text {
                Some(_) => 0..block.end - line_ending(&old[block.clone()]).len(),
                None => block,
            };
            (span, text.clone(), None)
        }
        DocumentEdit::Docstring { symbol, text } => {
            let form = function_form(&old_forms, symbol, module)?;
            let slot = docstring_slot(&form).ok_or_else(|| no_form(symbol))?;
            let literal =
                slot.is_empty() || matches!(parse(&old[slot.clone()])?.as_slice(), [Sexp::Str(..)]);
            if !literal {
                return Err(changed("the docstring's place holds something else"));
            }
            let target = (form.span(), documented(&form, text));
            (slot, capture_module_preamble(old), Some(target))
        }
    };

    let expected = members(old_forms).into_iter().map(|form| match &target {
        Some((at, documented)) if form.span() == *at => documented.format_flat(),
        _ => form.format_flat(),
    });
    let written = members(parse(new)?);
    if !expected.eq(written.iter().map(Sexp::format_flat)) {
        return Err(changed("the file's forms would not all be kept"));
    }
    if capture_module_preamble(new) != preamble {
        return Err(changed("the file would give back another preamble"));
    }
    let (before, after) = (&old[..span.start], &old[span.end..]);
    if new.len() < before.len() + after.len() || !new.starts_with(before) || !new.ends_with(after) {
        return Err(changed("text outside the documentation would not be kept"));
    }
    Ok(())
}

fn changed(what: &str) -> String {
    format!("the edit cannot be made in place: {what}")
}

fn no_form(symbol: &Symbol) -> String {
    format!(
        "`{symbol}` has no form of its own there as the session holds it; a macro call made it, \
         or its last save failed"
    )
}

fn parse(source: &str) -> Result<Vec<Sexp>, String> {
    cranelisp_frontend::parse(source).map_err(|_| "it cannot be parsed".to_string())
}

/// The top-level forms, each `begin` replaced by its members.
fn members(forms: Vec<Sexp>) -> Vec<Sexp> {
    forms
        .into_iter()
        .flat_map(cranelisp_frontend::flatten_begin)
        .collect()
}

/// The one form among `forms` that defines `symbol`.
fn function_form(forms: &[Sexp], symbol: &Symbol, module: &ModuleFullPath) -> Result<Sexp, String> {
    let mut defining = forms
        .iter()
        .flat_map(|form| super::entry_keys(form, module))
        .filter(|(_, key)| matches!(key, EntryKey::Name(name) if name == symbol))
        .map(|(form, _)| form);
    match (defining.next(), defining.next()) {
        (Some(form), None) => Ok(form),
        _ => Err(no_form(symbol)),
    }
}

/// Where the docstring of the function `form` defines stands: its literal, or
/// the empty place after the name.
fn docstring_slot(form: &Sexp) -> Option<Range<usize>> {
    let Sexp::List(children, _) = form else {
        return None;
    };
    let (_, name) = (children.first()?, children.get(1)?);
    Some(match children.get(2) {
        Some(Sexp::Str(_, span)) => span.start as usize..span.end as usize,
        _ => name.span().end as usize..name.span().end as usize,
    })
}

/// `form` with `text` as its docstring; a form that defines no function, as
/// it is.
fn documented(form: &Sexp, text: &str) -> Sexp {
    reconcile_docstring(form, Some(text)).unwrap_or_else(|| form.clone())
}

#[cfg(test)]
mod tests;
