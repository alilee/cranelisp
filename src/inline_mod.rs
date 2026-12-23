//! An inline `(mod name body…)` in a file that is read moves to the child's own
//! file before anything is compiled (spec §8.2.2, §8.2.5;
//! `design/int/s130-src-defects.md` §35).
//!
//! [`extract_inline`] is the step over text. [`settle`] writes what it gives
//! for a file that is read; [`settle_typed`] writes the children of a form
//! typed at the prompt, whose turn then reloads them as a save (§35, *A typed
//! form*).
//!
//! Rules of `sprints/questions/ruled/Q-0087-rules-for-an-inline-module-entered-again.md`
//! served in this file alone:
//! - rule 4, what a child's file that exists becomes, is [`child_file_step`];
//! - rule 5, two bodies of one name are a [`Duplicate`], and nothing is written;
//! - rule 6, a body that does not compile still moves: the files are written
//!   before the module is compiled, and nothing takes them back afterwards.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use cranelisp_types::{CranelispError, ErrorLocation, ModuleFullPath, Sexp, Span};

use crate::source_file::{Held, NotWritten, Prepared};
use crate::watch::FileState;

/// A module's text with each inline body taken out of it.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Extracted {
    /// The text, each `(mod name body…)` cut to `(mod name)` with its head as
    /// written.
    pub(crate) text: String,
    /// Each child at every depth with its own file's text, a parent before its
    /// children.
    pub(crate) children: Vec<(ModuleFullPath, String)>,
}

/// Two inline bodies of one name in one text: a duplicate definition (Q-0087
/// rule 5), and nothing is written.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Duplicate {
    pub(crate) child: ModuleFullPath,
    /// The second form, in the text.
    pub(crate) span: Span,
}

impl Duplicate {
    /// The error at the second form: its position is fixed in the file and
    /// text `read`, or left for the input a typed text came in with.
    pub(crate) fn error(&self, read: Option<(&Path, &str)>) -> CranelispError {
        let error = CranelispError::ModuleError {
            message: format!(
                "duplicate definition: '{}' has two inline `mod` bodies; no file is written",
                self.child
            ),
            location: ErrorLocation::from_span(self.span),
        };
        match read {
            Some((file, text)) => {
                crate::source_text::SourceText::of_file(file, text.to_string()).located(error)
            }
            None => error,
        }
    }
}

/// Take the inline bodies out of `text`, the source of `module`, at the top
/// level. A `mod` in a `begin` is refused by its unit (spec §5.13.2), so it is
/// not cut. `None` leaves the text as it is: it has no inline form, or it does
/// not parse.
pub(crate) fn extract_inline(
    module: &ModuleFullPath,
    text: &str,
) -> Result<Option<Extracted>, Duplicate> {
    if !text.contains("mod") {
        return Ok(None);
    }
    let Ok(forms) = cranelisp_frontend::parse(text) else {
        return Ok(None);
    };
    let mut bodies = Vec::new();
    inline_forms(module, &forms, &mut bodies);
    let mut extracted = Extracted {
        text: String::with_capacity(text.len()),
        children: Vec::new(),
    };
    let mut names = std::collections::BTreeSet::new();
    let mut copied = 0;
    for (name, body, span) in bodies {
        let child = crate::imports::declared_child_path(module, &name);
        if !names.insert(name) {
            return Err(Duplicate { child, span });
        }
        let (Some(body_text), Some(before)) =
            (text.get(body.clone()), text.get(copied..body.start))
        else {
            return Ok(None);
        };
        // A body that starts on the form's own line starts its file.
        let trimmed = body_text.trim_start_matches([' ', '\t']);
        let at = (body.start + body_text.len() - trimmed.len()) as u32;
        let body_text = trimmed;
        let inner = extract_inline(&child, body_text).map_err(|mut duplicate| {
            duplicate.span = Span::new(duplicate.span.start + at, duplicate.span.end + at);
            duplicate
        })?;
        match inner {
            Some(inner) => {
                extracted.children.push((child, inner.text));
                extracted.children.extend(inner.children);
            }
            None => extracted.children.push((child, body_text.to_string())),
        }
        extracted.text.push_str(before);
        copied = body.end;
    }
    if extracted.children.is_empty() {
        return Ok(None);
    }
    extracted.text.push_str(&text[copied..]);
    Ok(Some(extracted))
}

/// The name of each form of `text`: a definition or a `mod` by the name it
/// defines, whatever its head's shape, and any other as `an expression`.
pub(crate) fn form_names(text: &str) -> Vec<String> {
    let forms = cranelisp_frontend::parse(text).unwrap_or_default();
    let named = |head: &str| head.starts_with("def") || head == "mod" || head == "mod-";
    let name = |form: &Sexp| match form {
        Sexp::List(items, _) => match (items.first(), items.get(1)) {
            (Some(Sexp::Symbol(head, ..)), Some(Sexp::Symbol(name, ..))) if named(head) => {
                Some(name.to_string())
            }
            (Some(Sexp::Symbol(head, ..)), Some(Sexp::List(shape, _))) if named(head) => {
                match shape.first() {
                    Some(Sexp::Symbol(name, ..)) => Some(name.to_string()),
                    _ => None,
                }
            }
            _ => None,
        },
        _ => None,
    };
    let expression = || "an expression".to_string();
    forms
        .iter()
        .map(|form| name(form).unwrap_or_else(expression))
        .collect()
}

/// `text` cut at its first top-level form that is a save: an inline `mod`,
/// found as `extract_inline` finds them, or one that `changes` a child's
/// visibility, or gives it a head that an earlier `mod` of `text` does not.
/// `None` when it has one form alone, or two bodies of one name. The text before the form, the form, and the text after
/// it.
pub(crate) fn split_at_save(
    module: &ModuleFullPath,
    text: &str,
    changes: &dyn Fn(&Sexp) -> bool,
) -> Option<[String; 3]> {
    if !text.contains("mod") {
        return None;
    }
    extract_inline(module, text).ok()?;
    let forms = cranelisp_frontend::parse(text).ok()?;
    let mut heads = BTreeMap::new();
    let span = forms
        .iter()
        .find(|form| {
            let form = std::slice::from_ref(*form);
            let decl = crate::process_form::mod_declarations(form, module).pop();
            decl.is_some_and(|decl| {
                let first = *heads.entry(decl.name).or_insert(decl.visibility);
                decl.inline_body.is_some() || first != decl.visibility || changes(&form[0])
            })
        })?
        .span();
    let (start, end) = (span.start as usize, span.end as usize);
    let parts = [text.get(..start)?, text.get(start..end)?, text.get(end..)?];
    (forms.len() > 1).then(|| parts.map(str::to_string))
}

/// Each inline form among `forms`, in text order: the child's name, its body's bytes and the form's span.
fn inline_forms(
    module: &ModuleFullPath,
    forms: &[Sexp],
    out: &mut Vec<(String, std::ops::Range<usize>, Span)>,
) {
    for form in forms {
        if let Some((name, body)) = inline_form(module, form) {
            out.push((name, body, form.span()));
        }
    }
}

/// The child's name and the bytes between it and the closing parenthesis, when
/// `form` is an inline `mod` or `mod-`.
fn inline_form(module: &ModuleFullPath, form: &Sexp) -> Option<(String, std::ops::Range<usize>)> {
    let decl = crate::process_form::mod_declarations(std::slice::from_ref(form), module).pop()?;
    decl.inline_body.as_ref()?;
    let Sexp::List(elements, span) = form else {
        return None;
    };
    let name_end = elements.get(1)?.span().end as usize;
    Some((decl.name.to_string(), name_end..(span.end as usize) - 1))
}

/// What becomes of a child's file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ChildFileStep {
    Write,
    Leave,
    Replace,
}

/// Rule 4 of Q-0087: a file with the body's text exactly is left; any other
/// text, comments and layout included, is replaced.
fn child_file_step(held: Option<&[u8]>, body: &str) -> ChildFileStep {
    match held {
        None => ChildFileStep::Write,
        Some(held) if held == body.as_bytes() => ChildFileStep::Leave,
        Some(_) => ChildFileStep::Replace,
    }
}

/// A source whose inline bodies stand in their own files.
#[derive(Debug)]
pub(crate) struct Settled {
    /// The text to compile.
    pub(crate) text: String,
    /// The state of the source's own file.
    pub(crate) state: FileState,
    /// Each child whose file was written, with that file and its text.
    pub(crate) written: BTreeMap<ModuleFullPath, (PathBuf, String)>,
}

/// How often a move starts again when a file changes under it.
const ATTEMPTS: usize = 3;

/// Move each inline body in `text`, read from `file` as the source of `module`,
/// to its own file, and cut `file` to match. Every child's file is there when
/// this answers.
///
/// The parent is written last, so it holds every body until each is whole in its
/// own file, and no file is ever put back (§42). A file that changes meanwhile
/// starts the move again from `file` as it is then.
pub(crate) fn settle(
    project_root: &Path,
    lib_dirs: &[PathBuf],
    module: &ModuleFullPath,
    file: &Path,
    text: String,
) -> Result<Settled, CranelispError> {
    settle_source(project_root, lib_dirs, (module, file), text, Origin::Read)
}

/// The parent's file as it was read, and with a child's visibility changed.
#[derive(Debug)]
pub(crate) struct ParentText {
    pub(crate) read: String,
    pub(crate) text: String,
}

/// [`settle`] for `text` typed at the prompt in `module`. The module's own
/// file takes `parent` alone, the visibility the form changes: the turn's
/// regeneration writes the rest (§35, *A typed form*, step 2). A duplicate is
/// located in `text`.
pub(crate) fn settle_typed(
    project_root: &Path,
    lib_dirs: &[PathBuf],
    module: &ModuleFullPath,
    file: &Path,
    text: String,
    parent: Option<&ParentText>,
) -> Result<Settled, CranelispError> {
    settle_source(
        project_root,
        lib_dirs,
        (module, file),
        text,
        Origin::Typed(parent),
    )
}

/// Where a source with inline bodies came from.
#[derive(Clone, Copy)]
enum Origin<'a> {
    Read,
    /// Typed at the prompt, with what its module's file takes.
    Typed(Option<&'a ParentText>),
}

fn settle_source(
    project_root: &Path,
    lib_dirs: &[PathBuf],
    (module, file): (&ModuleFullPath, &Path),
    text: String,
    origin: Origin<'_>,
) -> Result<Settled, CranelispError> {
    let typed = matches!(origin, Origin::Typed(_));
    let mut held = text;
    let mut written = BTreeMap::new();
    for _ in 0..ATTEMPTS {
        let extracted = extract_inline(module, &held)
            .map_err(|duplicate| duplicate.error((!typed).then_some((file, held.as_str()))))?;
        let extracted = match (extracted, origin) {
            (Some(extracted), _) => extracted,
            (None, Origin::Typed(Some(_))) => Extracted {
                text: held.clone(),
                children: Vec::new(),
            },
            (None, _) => {
                return Ok(Settled {
                    state: FileState::of_source(&held),
                    text: held,
                    written,
                });
            }
        };
        let source = Source {
            module,
            file,
            held: &held,
            origin,
        };
        match source.move_bodies(project_root, lib_dirs, &extracted, &mut written)? {
            Moved::Cut => {
                return Ok(Settled {
                    state: FileState::of_source(&extracted.text),
                    text: extracted.text,
                    written,
                });
            }
            Moved::ParentUncut => {
                return Ok(Settled {
                    state: FileState::of_source(&held),
                    text: extracted.text,
                    written,
                });
            }
            Moved::StartAgain if typed => {}
            Moved::StartAgain => {
                held = crate::source_file::look_text(file)
                    .map_err(|error| located(file, format!("cannot read it again: {error}")))?;
            }
        }
    }
    Err(located(
        file,
        format!("the file of '{module}' changed while it was read, {ATTEMPTS} times"),
    ))
}

fn located(file: &Path, message: String) -> CranelispError {
    CranelispError::ModuleError {
        message,
        location: ErrorLocation::from_span_file(Span::new(0, 0), Some(file.to_path_buf())),
    }
}

/// How one attempt at a move ended.
enum Moved {
    Cut,
    /// The parent may not be written, and no child's file was to be replaced:
    /// it keeps its bodies. A replaced file would be replaced at every start,
    /// with the user's later changes to it.
    ParentUncut,
    StartAgain,
}

/// The source whose bodies are moved, as it was read or typed.
struct Source<'a> {
    module: &'a ModuleFullPath,
    file: &'a Path,
    held: &'a str,
    origin: Origin<'a>,
}

/// A child's text that waits beside its file.
struct Waiting<'a> {
    child: &'a ModuleFullPath,
    path: PathBuf,
    body: &'a str,
    held: Held,
    text: Prepared,
}

impl Source<'_> {
    fn move_bodies(
        &self,
        project_root: &Path,
        lib_dirs: &[PathBuf],
        extracted: &Extracted,
        written: &mut BTreeMap<ModuleFullPath, (PathBuf, String)>,
    ) -> Result<Moved, CranelispError> {
        let typed = matches!(self.origin, Origin::Typed(_));
        // What the module's own file holds, and is to hold.
        let own = match self.origin {
            Origin::Read => Some((self.held, extracted.text.as_str())),
            Origin::Typed(parent) => parent.map(|p| (p.read.as_str(), p.text.as_str())),
        };
        // 1. Look at every child's file, and whose it is.
        let mut left = Vec::new();
        let mut to_write = Vec::new();
        let mut replaced = false;
        let mut places = Places::of_parent(project_root, lib_dirs, self.module, self.file);
        for (child, body) in &extracted.children {
            let path = crate::pipeline::expected_module_file(child, project_root, lib_dirs);
            let (held, read) = crate::source_file::look_named(&path)
                .map_err(|error| self.not_written(child, &path, error.into()))?;
            let step = child_file_step(read.as_deref(), body);
            places
                .take(child, &path, body, step)
                .map_err(|refusal| located(self.file, refusal))?;
            match step {
                ChildFileStep::Leave => left.push((child, path, body)),
                step => {
                    replaced |= step == ChildFileStep::Replace;
                    to_write.push((child, path, body, held));
                }
            }
        }
        // 2. Write every text beside its file: until here nothing has changed.
        let mut waiting = Vec::new();
        for (child, path, body, held) in to_write {
            let prepared = || crate::source_file::prepare_named(&path, body.as_bytes());
            let text = match held {
                Held::Link(_) => prepared(),
                _ => crate::source_file::if_writable(&path, prepared),
            }
            .map_err(|error| self.not_written(child, &path, error.into()))?;
            waiting.push(Waiting {
                child,
                path,
                body,
                held,
                text,
            });
        }
        let prepared = |(read, text)| {
            let prepared = || crate::source_file::prepare_followed(self.file, text);
            crate::source_file::if_writable(self.file, prepared).map(|text| (read, text))
        };
        let parent = match own.map(prepared) {
            None => None,
            Some(Ok(parent)) => Some(parent),
            Some(Err(error)) if !typed && !replaced && may_not_be_written(&error) => None,
            Some(Err(error)) if typed => {
                return Err(self.parent_not_written(error.into(), "no file is changed"));
            }
            Some(Err(error)) => {
                return Err(self.not_written(self.module, self.file, error.into()));
            }
        };
        // 3. The children, the deepest first.
        for child in waiting.into_iter().rev() {
            match child.text.publish(&child.held) {
                Ok(()) => {
                    let entry = (child.path, child.body.to_string());
                    written.insert(child.child.clone(), entry);
                }
                // A typed form is the user's save over what they saw: a file
                // changed since it was read is not written over (§35 row 9′).
                Err(NotWritten::Changed) if !typed => return Ok(Moved::StartAgain),
                Err(error) => return Err(self.not_written(child.child, &child.path, error)),
            }
        }
        // 4. The files left alone are still there; then the parent.
        for (child, path, body) in left {
            let held = crate::source_file::look_again(&path)
                .map_err(|error| self.not_written(child, &path, error.into()))?;
            if child_file_step(held.as_deref(), body) != ChildFileStep::Leave {
                return Ok(Moved::StartAgain);
            }
        }
        let Some((read, parent)) = parent else {
            return Ok(if typed {
                Moved::Cut
            } else {
                Moved::ParentUncut
            });
        };
        match parent.publish(&Held::Text(read.into())) {
            Ok(()) => Ok(Moved::Cut),
            Err(NotWritten::Changed) if !typed => Ok(Moved::StartAgain),
            // A child's file may be written: the next poll loads what is there.
            Err(error) if typed => {
                Err(self.parent_not_written(error, "each file is loaded again as it now is"))
            }
            Err(error) => Err(self.not_written(self.module, self.file, error)),
        }
    }

    /// The module's own file did not take a typed visibility.
    fn parent_not_written(&self, error: NotWritten, then: &str) -> CranelispError {
        let file = self.file.display();
        located(
            self.file,
            format!("'{file}' cannot be written: {error}; {then}"),
        )
    }

    fn not_written(
        &self,
        module: &ModuleFullPath,
        path: &Path,
        error: NotWritten,
    ) -> CranelispError {
        located(
            self.file,
            format!(
                "cannot write the file of '{module}', for an inline `mod`, at '{}': {error}; \
                 the body is in '{}'",
                path.display(),
                self.file.display()
            ),
        )
    }
}

/// The places of the files that one move or typed form writes, so that no two
/// names lead it to one file (§42, *Two names for one file*).
pub(crate) struct Places<'a> {
    project_root: &'a Path,
    lib_dirs: &'a [PathBuf],
    /// The module, its ancestors and the children so far, with the path and the
    /// place of each one's file, and a child's text.
    taken: Vec<(ModuleFullPath, PathBuf, PathBuf, Option<&'a str>)>,
}

impl<'a> Places<'a> {
    pub(crate) fn of_parent(
        project_root: &'a Path,
        lib_dirs: &'a [PathBuf],
        module: &ModuleFullPath,
        file: &Path,
    ) -> Self {
        let read = |module, path: PathBuf| {
            let place = crate::source_file::place_read(&path);
            (module, path, place, None)
        };
        let mut taken = vec![read(module.clone(), file.to_path_buf())];
        let mut name = module.as_ref();
        while let Some((above, _)) = name.rsplit_once('.') {
            let module = ModuleFullPath::from(above);
            let path = crate::pipeline::expected_module_file(&module, project_root, lib_dirs);
            taken.push(read(module, path));
            name = above;
        }
        Places {
            project_root,
            lib_dirs,
            taken,
        }
    }

    /// Take the place of `child`'s file `path`, which is to have `body`. The
    /// refusal names both the path and the place.
    pub(crate) fn take(
        &mut self,
        child: &ModuleFullPath,
        path: &Path,
        body: &'a str,
        step: ChildFileStep,
    ) -> Result<(), String> {
        let place = crate::source_file::place(path);
        let refused = |why: String| {
            let (path, place) = (path.display(), place.display());
            Err(format!(
                "cannot write the file of '{child}', for an inline `mod`, at '{path}': that is \
                 '{place}', {why}; no file is changed"
            ))
        };
        for (module, other, taken, text) in &self.taken {
            if *taken == place && *text != Some(body) {
                let other = other.display();
                return refused(format!("which is the file of '{module}' too, at '{other}'"));
            }
        }
        if step == ChildFileStep::Replace && self.is_through_a_link(path, &place) {
            let whose = match self.module_at(&place) {
                Some(other) if other != child.as_ref() => format!("the file of '{other}', "),
                _ => String::new(),
            };
            return refused(format!(
                "{whose}where a link leads, and a file with other forms is there"
            ));
        }
        let entry = (child.clone(), path.to_path_buf(), place, Some(body));
        self.taken.push(entry);
        Ok(())
    }

    /// The module whose file `place` is, by its name below the project's
    /// folder or a library's.
    fn module_at(&self, place: &Path) -> Option<String> {
        let roots = self.lib_dirs.iter().map(PathBuf::as_path);
        let below = roots.chain([self.project_root]).find_map(|root| {
            Some(
                place
                    .strip_prefix(crate::source_file::place_read(root))
                    .ok()?
                    .with_extension(""),
            )
        })?;
        let names: Option<Vec<&str>> = below
            .components()
            .map(|part| part.as_os_str().to_str())
            .collect();
        Some(names?.join("."))
    }

    /// Whether a link below the project's folder, or a library's, leads to
    /// `place`.
    fn is_through_a_link(&self, path: &Path, place: &Path) -> bool {
        let roots = self.lib_dirs.iter().map(PathBuf::as_path);
        roots
            .chain([self.project_root])
            .filter_map(|root| Some((root, path.strip_prefix(root).ok()?)))
            .min_by_key(|(_, below)| below.components().count())
            .is_some_and(|(root, below)| crate::source_file::place_read(root).join(below) != place)
    }
}

fn may_not_be_written(error: &std::io::Error) -> bool {
    matches!(
        error.kind(),
        std::io::ErrorKind::PermissionDenied | std::io::ErrorKind::ReadOnlyFilesystem
    )
}

#[cfg(test)]
mod tests;
