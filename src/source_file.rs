//! The one writer of the project's source files
//! (`design/int/s130-src-defects.md` §42): a text is written whole beside its
//! target and renamed onto it, so the target holds its old text or its new text
//! at every moment, and a target changed since the writer read it is left.
//!
//! A link is followed for a file whose text was read and is now saved or cut:
//! [`write`], [`prepare_followed`]. The file of a child, which a body is
//! written to, is replaced by its name, and what a link there points to is left
//! as it is: [`write_new`], [`prepare_named`].
//!
//! Each access is one [`Step`], taken through [`step`], so that a test can stop
//! a write at each of them.

use std::io::{self, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};

/// The steps of a write, in order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    Look,
    Create,
    Write,
    Flush,
    Mode,
    LookAgain,
    Rename,
    FlushDirectory,
}

/// Take `step` of the work on `target`.
fn step<T>(step: Step, target: &Path, act: impl FnOnce() -> io::Result<T>) -> io::Result<T> {
    #[cfg(test)]
    hook::before(step, target)?;
    let _ = (step, target);
    act()
}

/// Why a text is not in its file.
#[derive(Debug)]
pub(crate) enum NotWritten {
    /// The file is not as the writer read it, and is left so.
    Changed,
    Failed(io::Error),
}

impl From<io::Error> for NotWritten {
    fn from(error: io::Error) -> Self {
        NotWritten::Failed(error)
    }
}

impl std::fmt::Display for NotWritten {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NotWritten::Changed => write!(f, "it changed on disk while it was being written"),
            NotWritten::Failed(error) => error.fmt(f),
        }
    }
}

/// What a name has.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Held {
    Nothing,
    Text(Vec<u8>),
    /// A link, with the path it has. What is there is another file's.
    Link(PathBuf),
}

fn held_by_name(path: &Path) -> io::Result<Held> {
    match std::fs::read_link(path) {
        Ok(to) => Ok(Held::Link(to)),
        Err(_) => Ok(held(path)?.map_or(Held::Nothing, Held::Text)),
    }
}

/// What the name `path` has, and the text that is read there, through a link.
pub(crate) fn look_named(path: &Path) -> io::Result<(Held, Option<Vec<u8>>)> {
    step(Step::Look, path, || {
        let name = held_by_name(path)?;
        let text = match &name {
            Held::Nothing => None,
            Held::Text(text) => Some(text.clone()),
            Held::Link(_) => held(path)?,
        };
        Ok((name, text))
    })
}

/// The bytes of a file that was left alone, `None` where there is none,, before what depends on it is written.
pub(crate) fn look_again(path: &Path) -> io::Result<Option<Vec<u8>>> {
    step(Step::LookAgain, path, || held(path))
}

/// The text of `path`, a file the caller may then write.
pub(crate) fn look_text(path: &Path) -> io::Result<String> {
    step(Step::Look, path, || std::fs::read_to_string(path))
}

fn held(path: &Path) -> io::Result<Option<Vec<u8>>> {
    match std::fs::read(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        // A file that cannot be opened holds no text: it is written over
        // (`design/int/s130-src-defects.md` §32).
        Err(error) if error.kind() == io::ErrorKind::PermissionDenied => Ok(None),
        Err(error) => Err(error),
    }
}

/// Write `text` to `path`, whose text was `read` when the writer looked.
pub(crate) fn write(path: &Path, text: &str, read: Option<&str>) -> Result<(), NotWritten> {
    let read = read.map_or(Held::Nothing, |read| Held::Text(read.into()));
    prepare_followed(path, text)?.publish(&read)
}

/// A text written whole beside its target. Dropped unpublished, it removes its
/// own file.
#[derive(Debug)]
pub(crate) struct Prepared {
    target: PathBuf,
    temporary: PathBuf,
    text: Vec<u8>,
    made_directory: bool,
    /// Whether its file stays when this is dropped.
    stays: bool,
}

/// Prepare `text` for the file that `path` leads to. A link to nothing is an error.
pub(crate) fn prepare_followed(path: &Path, text: &str) -> io::Result<Prepared> {
    prepare(path, text.as_bytes(), true)
}

/// Prepare `text` for the name `path`.
pub(crate) fn prepare_named(path: &Path, text: &[u8]) -> io::Result<Prepared> {
    prepare(path, text, false)
}

/// Write `text` whole to a new file beside `path` and flush it to disk.
fn prepare(path: &Path, text: &[u8], follow: bool) -> io::Result<Prepared> {
    let ((mut file, temporary), target, made_directory) = step(Step::Create, path, || {
        let target = match is_link(path) && follow {
            true => path.canonicalize()?,
            false => path.to_path_buf(),
        };
        let directory = directory_of(&target);
        let made_directory = !directory.exists();
        std::fs::create_dir_all(directory)?;
        Ok((create_beside(&target)?, target, made_directory))
    })?;
    let prepared = Prepared {
        target,
        temporary,
        text: text.to_vec(),
        made_directory,
        stays: false,
    };
    let written = step(Step::Write, path, || file.write_all(text));
    #[cfg(test)]
    hook::leave_half(&written, &mut file, text);
    written?;
    step(Step::Flush, path, || file.sync_all())?;
    step(Step::Mode, path, || {
        permissions(&prepared.target).map_or(Ok(()), |of_target| file.set_permissions(of_target))
    })?;
    Ok(prepared)
}

/// `prepared`, unless the user made the file at `path` read-only: that is one
/// that cannot be written, though its directory lets it be replaced.
pub(crate) fn if_writable(
    path: &Path,
    prepared: impl FnOnce() -> io::Result<Prepared>,
) -> io::Result<Prepared> {
    match std::fs::OpenOptions::new().write(true).open(path) {
        Err(error) if error.kind() != io::ErrorKind::NotFound => Err(error),
        _ => prepared(),
    }
}

impl Prepared {
    /// Rename the text onto its target, which must have what the writer `read`.
    /// A target that has the text already, in a file of its own, is done.
    pub(crate) fn publish(mut self, read: &Held) -> Result<(), NotWritten> {
        let target = &self.target;
        let now = step(Step::LookAgain, target, || held_by_name(target))?;
        if !matches!(&now, Held::Text(now) if *now == self.text) {
            if now != *read {
                return Err(NotWritten::Changed);
            }
            step(Step::Rename, target, || {
                std::fs::rename(&self.temporary, target)
            })?;
            self.stays = true;
        }
        step(Step::FlushDirectory, target, || {
            let directory = directory_of(target);
            flush_directory(directory)?;
            match directory.parent() {
                Some(above) if self.made_directory => flush_directory(above),
                _ => Ok(()),
            }
        })?;
        Ok(())
    }
}

impl Drop for Prepared {
    fn drop(&mut self) {
        #[cfg(test)]
        if hook::killed() {
            return;
        }
        if !self.stays {
            // One that cannot be removed is never read.
            let _ = std::fs::remove_file(&self.temporary);
        }
    }
}

fn is_link(path: &Path) -> bool {
    std::fs::symlink_metadata(path).is_ok_and(|found| found.is_symlink())
}

/// The permissions of the file `path`; a link has none of its own, and a
/// file its owner cannot read gives none, as it is written over to be read
/// (`design/int/s130-src-defects.md` §32).
fn permissions(path: &Path) -> Option<std::fs::Permissions> {
    use std::os::unix::fs::PermissionsExt;
    let found = std::fs::symlink_metadata(path).ok()?;
    (found.is_file() && found.permissions().mode() & 0o400 != 0).then(|| found.permissions())
}

/// The one place that the name `path` has: its folder with every link resolved,
/// as far as the folder exists, and its name.
pub(crate) fn place(path: &Path) -> PathBuf {
    let folder = directory_of(path);
    let here = |part: &Path| match part.as_os_str().is_empty() {
        true => Path::new(".").canonicalize(),
        false => part.canonicalize(),
    };
    let resolved = folder.ancestors().find_map(|part| {
        let below = folder.strip_prefix(part).ok()?;
        Some(here(part).ok()?.join(below))
    });
    let folder = resolved.unwrap_or_else(|| folder.to_path_buf());
    folder.join(path.file_name().unwrap_or_default())
}

/// The place of the file that is read at `path`: a link there is resolved too.
pub(crate) fn place_read(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| place(path))
}

fn directory_of(path: &Path) -> &Path {
    match path.parent() {
        Some(directory) if !directory.as_os_str().is_empty() => directory,
        _ => Path::new("."),
    }
}

/// Make a file beside `target` under a name nothing has, so that no file and no
/// link is ever opened. No loader, watcher or index reads a name of this form.
fn create_beside(target: &Path) -> io::Result<(std::fs::File, PathBuf)> {
    use std::os::unix::fs::PermissionsExt;
    let mode = permissions(target).map_or(0o666, |found| found.mode());
    loop {
        let name = name_beside(target);
        let created = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(mode)
            .open(&name);
        match created {
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            created => return created.map(|file| (file, name)),
        }
    }
}

static NEXT_NAME: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn name_beside(target: &Path) -> PathBuf {
    let number = NEXT_NAME.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    target.with_file_name(prepared_name(target, std::process::id(), number))
}

/// The start of the target's own name, then the two numbers. A name may have 255
/// bytes, and the target's may have all of them.
fn prepared_name(target: &Path, process: u32, number: u64) -> String {
    let name = target.file_name().unwrap_or_default().to_string_lossy();
    let start = &name[..name.floor_char_boundary(100)];
    format!("{start}.{process}.{number}.tmp")
}

/// Flush `directory`'s entries, where its file system can.
fn flush_directory(directory: &Path) -> io::Result<()> {
    let directory = if directory.as_os_str().is_empty() {
        Path::new(".")
    } else {
        directory
    };
    match std::fs::File::open(directory).and_then(|opened| opened.sync_all()) {
        Err(error)
            if matches!(
                error.kind(),
                io::ErrorKind::InvalidInput | io::ErrorKind::Unsupported
            ) =>
        {
            Ok(())
        }
        flushed => flushed,
    }
}

/// What a test does at a step of a write on its own thread.
#[cfg(test)]
pub(crate) mod hook {
    use super::*;
    use std::cell::{Cell, RefCell};
    use std::panic::AssertUnwindSafe;

    pub(crate) enum Act {
        Go,
        /// The step fails as on a full disk.
        Full,
        /// As `Full`; a write has then written half of its bytes.
        Half,
        /// The process ends here: nothing is cleaned up.
        Kill,
    }

    type Hook = Box<dyn FnMut(Step, &Path) -> Act + Send>;

    thread_local! {
        static HOOK: RefCell<Option<Hook>> = const { RefCell::new(None) };
        static HALF: Cell<bool> = const { Cell::new(false) };
        static KILLED: Cell<bool> = const { Cell::new(false) };
    }

    struct Killed;

    pub(super) fn killed() -> bool {
        KILLED.get()
    }

    pub(super) fn before(step: Step, target: &Path) -> io::Result<()> {
        let Some(mut hook) = HOOK.take() else {
            return Ok(());
        };
        let act = hook(step, target);
        HOOK.set(Some(hook));
        HALF.set(matches!(act, Act::Half));
        match act {
            Act::Go => Ok(()),
            Act::Full | Act::Half => Err(io::Error::from_raw_os_error(28)),
            Act::Kill => {
                KILLED.set(true);
                std::panic::resume_unwind(Box::new(Killed))
            }
        }
    }

    pub(super) fn leave_half(written: &io::Result<()>, file: &mut std::fs::File, text: &[u8]) {
        if written.is_err() && HALF.take() {
            file.write_all(&text[..text.len() / 2]).unwrap();
        }
    }

    /// Do `work` with `hook` at each of its steps on this thread. `None` when
    /// the hook ended it.
    pub(crate) fn with<T>(
        hook: impl FnMut(Step, &Path) -> Act + Send + 'static,
        work: impl FnOnce() -> T,
    ) -> Option<T> {
        HOOK.set(Some(Box::new(hook)));
        let done = std::panic::catch_unwind(AssertUnwindSafe(work));
        HOOK.set(None);
        KILLED.set(false);
        match done {
            Ok(done) => Some(done),
            Err(payload) if payload.is::<Killed>() => None,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    /// This thread's hook, for the compile thread a turn waits for.
    pub(crate) struct Carried(std::sync::Mutex<Option<Hook>>);

    impl Carried {
        pub(crate) fn from_here() -> Self {
            Carried(std::sync::Mutex::new(HOOK.take()))
        }

        /// Do `work`, on the compile thread, with the hook.
        pub(crate) fn over<T>(&self, work: impl FnOnce() -> T) -> T {
            HOOK.set(self.0.lock().unwrap().take());
            let done = work();
            *self.0.lock().unwrap() = HOOK.take();
            done
        }
    }

    impl Drop for Carried {
        fn drop(&mut self) {
            HOOK.set(self.0.lock().unwrap().take());
        }
    }

    /// Every write of a file named `name` on this thread fails from now on, as
    /// on a full disk, until [`clear`].
    pub(crate) fn fail_writes_of(name: &'static str) {
        HOOK.set(Some(Box::new(move |step, target| {
            if step == Step::Create && target.file_name() == Some(name.as_ref()) {
                Act::Full
            } else {
                Act::Go
            }
        })));
    }

    pub(crate) fn clear() {
        HOOK.set(None);
    }

    /// The number the next name beside a file takes.
    pub(crate) fn next_name(target: &Path) -> PathBuf {
        let number = NEXT_NAME.load(std::sync::atomic::Ordering::Relaxed);
        target.with_file_name(prepared_name(target, std::process::id(), number))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // spec: repl/spec/15-session-persistence.md §15.1 — WS13: the prepared name
    // of any name fits, with the longest numbers, and is cut between characters.
    #[test]
    fn a_prepared_name_is_never_too_long() {
        for name in [
            "user.cl".into(),
            "x".repeat(252) + ".cl",
            "x".repeat(99) + &"é".repeat(78),
        ] {
            let prepared = prepared_name(Path::new(&name), u32::MAX, u64::MAX);
            assert!(prepared.len() <= 255, "{prepared}");
            let start = prepared.split('.').next().unwrap();
            assert!(name.starts_with(start), "{prepared}");
        }
    }
}
