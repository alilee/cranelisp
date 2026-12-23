//! The rows of `design/int/s130-src-defects.md` §42: no write of a source file
//! loses text, whatever ends it, fails it or runs beside it.
//!
//! Each row takes the steps of a write from its own trace ([`traced`]), so a
//! step that is added gets its legs.

use std::collections::BTreeMap;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};

use super::cached_start_tests::{Cache, answer, prompt};
use super::inline_file_tests::Project;
use super::*;
use crate::inline_mod::{Settled, settle};
use crate::source_file::Step::{self, *};
use crate::source_file::hook::{self, Act};
use cranelisp_types::{CranelispError, ErrorLocation, Span};

type Files = BTreeMap<String, String>;
type Trace = Vec<(Step, String)>;

fn m(name: &str) -> ModuleFullPath {
    ModuleFullPath::from(name)
}

/// Every file under the project but the cache's, by its path there.
fn files(p: &Project) -> Files {
    fn walk(root: &Path, at: &Path, found: &mut Files) {
        for entry in std::fs::read_dir(at).unwrap() {
            let path = entry.unwrap().path();
            let name = path.strip_prefix(root).unwrap().display().to_string();
            if name.starts_with(".cranelisp") {
                continue;
            }
            if path.is_dir() {
                walk(root, &path, found);
            } else if let Ok(text) = std::fs::read_to_string(&path) {
                found.insert(name, text);
            }
        }
    }
    let mut found = Files::new();
    walk(p.root(), p.root(), &mut found);
    found
}

/// The steps `work` takes.
fn traced<T>(work: impl FnOnce() -> T) -> (Trace, T) {
    let steps = Arc::new(Mutex::new(Trace::new()));
    let seen = Arc::clone(&steps);
    let done = hook::with(
        move |step, target| {
            let name = target.file_name().unwrap().to_str().unwrap();
            seen.lock().unwrap().push((step, name.to_string()));
            Act::Go
        },
        work,
    );
    let trace = steps.lock().unwrap().clone();
    (trace, done.unwrap())
}

/// A hook that does `act` at the step numbered `at`.
fn at_step(
    at: usize,
    act: impl FnOnce() -> Act + Send + 'static,
) -> impl FnMut(Step, &Path) -> Act + Send + 'static {
    let mut act = Some(act);
    let mut number = 0;
    move |_, _| {
        number += 1;
        match act.take_if(|_| number == at + 1) {
            Some(act) => act(),
            None => Act::Go,
        }
    }
}

// ---------------------------------------------------------------------------
// The two writes: an extraction and a save at the prompt
// ---------------------------------------------------------------------------

/// `ii` has no file, its child `jj` one with other forms, and `kk` one with the
/// body's text, which is left.
const SOURCE: &str = "\
;; head
(mod ii
  (mod jj ; the new one
    (defn c [] 400))
  (defn b [] 20))
(mod kk (defn k [] 5))
(defn main [] (primitives/pure (primitives/add-i64 (user.ii.jj/c)
  (primitives/add-i64 (user.ii/b) (user.kk/k)))))
";

fn inline() -> Project {
    Project::new(&[
        ("user.cl", SOURCE),
        ("user/ii/jj.cl", "; the old one\n(defn c [] 300)\n"),
        ("user/kk.cl", "(defn k [] 5)"),
    ])
}

/// Read `user.cl` and move its bodies, as a start does.
fn extract(root: &Path) -> Result<Settled, CranelispError> {
    let file = root.join("user.cl");
    let text =
        crate::source_file::look_text(&file).map_err(|error| CranelispError::ModuleError {
            message: error.to_string(),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;
    settle(root, &[], &m("user"), &file, text)
}

/// The files before an extraction and after one that nothing disturbed.
struct Ends {
    old: Files,
    new: Files,
}

impl Ends {
    fn of_extraction() -> Self {
        let p = inline();
        let old = files(&p);
        extract(p.root()).unwrap();
        let new = files(&p);
        assert_eq!(new["user.cl"].matches("mod").count(), 2);
        Ends { old, new }
    }

    /// Each file holds its old text whole or its new text whole, and each
    /// definition is in a file the project reads.
    fn whole(&self, p: &Project, leg: &str) {
        let now = files(p);
        for (file, text) in now.iter().filter(|(file, _)| file.ends_with(".cl")) {
            assert!(
                self.old.get(file) == Some(text) || self.new.get(file) == Some(text),
                "{leg}: {file} is neither old nor new: {text:?}"
            );
        }
        for definition in ["(defn c [] 400)", "(defn b [] 20)", "(defn k [] 5)"] {
            let read = now
                .iter()
                .filter(|(file, _)| file.ends_with(".cl"))
                .any(|(_, text)| text.contains(definition));
            assert!(read, "{leg}: {definition} is in no file: {now:?}");
        }
    }

    /// [`Self::whole`], and a new start gives the value and ends at the new
    /// files.
    fn start_agrees(&self, p: &Project, leg: &str) {
        self.whole(p, leg);
        assert_eq!(p.start(RunMode::Run, Cache::Off, 1), Ok(Some(425)), "{leg}");
        let mut now = files(p);
        now.retain(|file, _| file.ends_with(".cl"));
        assert_eq!(now, self.new, "{leg}: after the start");
    }
}

const OLD: &str = "(defn old [] 1)\n";

/// Enter `(defn name [] 7)` at a prompt over the project, whose save is the
/// write; its save error.
fn save(s: &mut CompilerSession, name: &str) -> Option<String> {
    s.eval(&format!("(defn {name} [] 7)")).unwrap();
    s.take_save_error()
}

fn saved(name: &str) -> String {
    format!("{OLD}\n(defn {name} [] 7)\n")
}

fn steps(of: &[(Step, &str)]) -> Trace {
    of.iter()
        .map(|(step, name)| (*step, name.to_string()))
        .collect()
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.1 —
// WS0: every step of an extraction and of a save, in order.
#[test]
fn the_steps_of_a_write_are_these() {
    let p = inline();
    let (trace, done) = traced(|| extract(p.root()));
    done.unwrap();
    let mut expected = vec![
        (Look, "user.cl"),
        (Look, "ii.cl"),
        (Look, "jj.cl"),
        (Look, "kk.cl"),
    ];
    for file in ["ii.cl", "jj.cl", "user.cl"] {
        expected.extend([(Create, file), (Write, file), (Flush, file), (Mode, file)]);
    }
    let published = |file| [(LookAgain, file), (Rename, file), (FlushDirectory, file)];
    expected.extend(published("jj.cl"));
    expected.extend(published("ii.cl"));
    expected.push((LookAgain, "kk.cl"));
    expected.extend(published("user.cl"));
    assert_eq!(trace, steps(&expected));

    let p = Project::new(&[("user.cl", OLD)]);
    let mut s = prompt(p.root(), Cache::Off);
    let (trace, error) = traced(|| save(&mut s, "a"));
    assert_eq!(error, None);
    assert_eq!(p.read("user.cl"), Some(saved("a")));
    let expected = [
        Look,
        Create,
        Write,
        Flush,
        Mode,
        LookAgain,
        Rename,
        FlushDirectory,
    ];
    assert_eq!(trace, steps(&expected.map(|step| (step, "user.cl"))));
    s.shutdown();
}

fn extraction_trace() -> Trace {
    traced(|| extract(inline().root())).0
}

fn save_trace() -> Trace {
    let p = Project::new(&[("user.cl", OLD)]);
    let mut s = prompt(p.root(), Cache::Off);
    let (trace, _) = traced(|| save(&mut s, "a"));
    s.shutdown();
    trace
}

// spec: spec/08-modules.md §8.2.2 — WS1: the process ends at each step, nothing
// is cleaned up, and a new start follows.
#[test]
fn a_kill_at_any_step_loses_nothing() {
    let ends = Ends::of_extraction();
    let trace = extraction_trace();
    let mut legs = 0;
    for (at, step) in trace.iter().enumerate() {
        let p = inline();
        let root = p.root().to_path_buf();
        let done = hook::with(at_step(at, || Act::Kill), move || extract(&root));
        assert!(done.is_none(), "{step:?}: killed");
        ends.start_agrees(&p, &format!("killed at {at} {step:?}"));
        legs += 1;
    }
    assert_eq!(legs, trace.len());

    let trace = save_trace();
    for (at, step) in trace.iter().enumerate() {
        let p = Project::new(&[("user.cl", OLD)]);
        let mut s = prompt(p.root(), Cache::Off);
        let done = hook::with(at_step(at, || Act::Kill), || save(&mut s, "a"));
        assert!(done.is_none(), "{step:?}: killed");
        std::mem::forget(s);
        let now = p.read("user.cl").unwrap();
        assert!([OLD, &saved("a")].contains(&&*now), "{step:?}: {now:?}");
        let mut s = prompt(p.root(), Cache::Off);
        assert_eq!(answer(&mut s, "(old)"), Ok(1), "{step:?}");
        s.shutdown();
    }
}

// spec: spec/08-modules.md §8.2.2 — WS2: each step fails, as on a full disk and
// after half a write: an error is given, no prepared file is left, and before
// the first rename no file has changed. That holds with room for every text but
// the last, whose file the error names.
#[test]
fn a_failure_at_any_step_loses_nothing() {
    let ends = Ends::of_extraction();
    let trace = extraction_trace();
    let first_rename = trace.iter().position(|(step, _)| *step == Rename).unwrap();
    let last_text = trace
        .iter()
        .rposition(|(step, _)| *step == Write)
        .expect("a text is written");
    let mut legs = 0;
    for half in [false, true] {
        for (at, (step, file)) in trace.iter().enumerate() {
            let leg = format!("half={half} at {at} {step:?} {file}");
            let p = inline();
            let root = p.root().to_path_buf();
            let act = move || if half { Act::Half } else { Act::Full };
            let error = hook::with(at_step(at, act), move || extract(&root))
                .unwrap()
                .expect_err(&leg)
                .to_string();
            assert!(error.contains("No space left"), "{leg}: {error}");
            let now = files(&p);
            assert!(
                now.keys().all(|file| file.ends_with(".cl")),
                "{leg}: {now:?}"
            );
            if at <= first_rename {
                assert_eq!(now, ends.old, "{leg}");
            }
            if at == last_text {
                let named = p.file("user.cl").display().to_string();
                assert!(error.contains(&format!("at '{named}'")), "{leg}: {error}");
            }
            ends.start_agrees(&p, &leg);
            legs += 1;
        }
    }
    assert_eq!(legs, 2 * trace.len());

    for half in [false, true] {
        for (at, (step, _)) in save_trace().into_iter().enumerate() {
            let p = Project::new(&[("user.cl", OLD)]);
            let mut s = prompt(p.root(), Cache::Off);
            let act = move || if half { Act::Half } else { Act::Full };
            let error = hook::with(at_step(at, act), || save(&mut s, "a")).unwrap();
            assert!(error.is_some(), "{step:?}: the user is told");
            let expected = if step == FlushDirectory {
                saved("a")
            } else {
                OLD.to_string()
            };
            let now = files(&p);
            assert_eq!(now, Files::from([("user.cl".into(), expected)]), "{step:?}");
            assert_eq!(answer(&mut s, "(a)"), Ok(7), "{step:?}");
            s.shutdown();
        }
    }
}

/// A form typed at the prompt whose children, at two depths, are new.
const TYPED: &str = "(mod ii (mod jj (defn d [] 1)) (defn c [] 2))";

/// The steps of the typed turn over a prompt on `OLD`.
fn typed_trace() -> Trace {
    let p = Project::new(&[("user.cl", OLD)]);
    let mut s = prompt(p.root(), Cache::Off);
    let (trace, done) = traced(|| s.eval(TYPED).map(|_| ()));
    done.unwrap();
    s.shutdown();
    trace
}

/// Each file is as before the turn or as after it, whole, and a start over
/// them answers what the parent's file declares.
fn typed_ends_agree(p: &Project, leg: &str) {
    let ii = "(mod jj) (defn c [] 2)";
    for (file, after) in [("user/ii.cl", ii), ("user/ii/jj.cl", "(defn d [] 1)")] {
        let now = p.read(file);
        assert!(
            now.is_none() || now.as_deref() == Some(after),
            "{leg}: {file} {now:?}"
        );
    }
    let parent = p.read("user.cl").unwrap();
    assert!(
        parent == OLD || parent.contains("(mod ii)"),
        "{leg}: {parent}"
    );
    let mut s = prompt(p.root(), Cache::Off);
    assert_eq!(answer(&mut s, "(old)"), Ok(1), "{leg}");
    if parent.contains("(mod ii)") {
        assert_eq!(answer(&mut s, "(user.ii/c)"), Ok(2), "{leg}");
        assert_eq!(answer(&mut s, "(user.ii.jj/d)"), Ok(1), "{leg}");
    }
    s.shutdown();
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.1 —
// evidence §13.152 item 3: a typed turn whose children are new, killed at each
// of its steps, and failing at each as on a full disk and after half a write:
// every file is whole, before or after, and a start agrees; a failure is told
// and the session carries on.
#[test]
fn a_typed_turn_killed_or_failing_at_any_step_loses_nothing() {
    let trace = typed_trace();
    assert!(trace.iter().any(|(step, _)| *step == Rename), "{trace:?}");
    println!(
        "typed turn: {} steps, {} legs",
        trace.len(),
        3 * trace.len()
    );
    // After the turn's last write, the step after it looks at each file it
    // holds (§32); a look that fails there owes nothing and writes nothing.
    let last_write = trace.iter().rposition(|(step, _)| *step == Rename).unwrap();
    let mut legs = 0;
    for (at, step) in trace.iter().enumerate() {
        let leg = format!("killed at {at} {step:?}");
        let p = Project::new(&[("user.cl", OLD)]);
        let mut s = prompt(p.root(), Cache::Off);
        let done = hook::with(at_step(at, || Act::Kill), || s.eval(TYPED).map(|_| ()));
        assert!(done.is_none(), "{leg}");
        std::mem::forget(s);
        typed_ends_agree(&p, &leg);
        legs += 1;
    }
    for half in [false, true] {
        for (at, step) in trace.iter().enumerate() {
            let leg = format!("half={half} at {at} {step:?}");
            let p = Project::new(&[("user.cl", OLD)]);
            let mut s = prompt(p.root(), Cache::Off);
            let act = move || if half { Act::Half } else { Act::Full };
            let turn = hook::with(at_step(at, act), || s.eval(TYPED).map(|_| ())).unwrap();
            let told = turn.is_err() || s.take_save_error().is_some();
            let looked_after = step.0 == Look && at > last_write;
            assert!(told || looked_after, "{leg}: the user is told");
            assert!(files(&p).keys().all(|file| file.ends_with(".cl")), "{leg}");
            assert_eq!(answer(&mut s, "(old)"), Ok(1), "{leg}");
            s.shutdown();
            typed_ends_agree(&p, &leg);
            legs += 1;
        }
    }
    assert_eq!(legs, 3 * trace.len());
}

// ---------------------------------------------------------------------------
// WS3: two sessions
// ---------------------------------------------------------------------------

type Order = Arc<Mutex<Vec<(usize, Step)>>>;

/// Work on a thread of its own that stands before each of its steps until it is
/// let on.
struct Session<T> {
    on: Sender<()>,
    stands: Receiver<bool>,
    standing: bool,
    thread: std::thread::JoinHandle<T>,
}

/// Wait until a session stands before its next step (`true`) or has ended.
fn stood(stands: &Receiver<bool>) -> bool {
    stands
        .recv_timeout(std::time::Duration::from_secs(30))
        .expect("a session hung or failed: no step in 30 s")
}

impl<T: Send + 'static> Session<T> {
    /// `make` runs first, with no hook; the steps are those of the work it
    /// answers. `order` gets each step as it is let on.
    fn new<W: FnOnce() -> T>(
        id: usize,
        order: &Order,
        make: impl FnOnce() -> W + Send + 'static,
    ) -> Self {
        let (on, let_on) = channel::<()>();
        let (stand, stands) = channel();
        let order = Arc::clone(order);
        let thread = std::thread::spawn(move || {
            let work = make();
            let standing = stand.clone();
            let hook = move |step: Step, _: &Path| {
                standing.send(true).unwrap();
                let_on.recv().unwrap();
                order.lock().unwrap().push((id, step));
                Act::Go
            };
            let done = hook::with(hook, work).unwrap();
            stand.send(false).unwrap();
            done
        });
        let standing = stood(&stands);
        Session {
            on,
            stands,
            standing,
            thread,
        }
    }

    fn step(&mut self) {
        if self.standing {
            self.on.send(()).unwrap();
            self.standing = stood(&self.stands);
        }
    }

    fn steps(&mut self, count: usize) {
        for _ in 0..count {
            self.step();
        }
    }

    fn end(mut self) -> T {
        while self.standing {
            self.step();
        }
        self.thread.join().unwrap()
    }
}

/// Every way two sessions of `count` steps stand beside each other: the second
/// runs whole while the first stands at each step, and for each pair of steps
/// each passes one while the other stands. `whole` looks at the files at every
/// stand, `ended` at what both answered.
fn interleave<T: Send + 'static>(
    count: usize,
    mut start: impl FnMut(&Order) -> (Project, Session<T>, Session<T>),
    whole: impl Fn(&Project, &str),
    ended: impl Fn(&Project, [T; 2], &[(usize, Step)], &str),
) -> usize {
    let mut pairs = 0;
    for i in 0..count {
        for j in 0..=count {
            let leg = format!("first at {i}, second at {j}");
            let order = Order::default();
            let (p, mut first, mut second) = start(&order);
            first.steps(i);
            second.steps(j);
            whole(&p, &leg);
            if j < count {
                pairs += 1;
                first.step();
                whole(&p, &leg);
                second.step();
                whole(&p, &leg);
            }
            let second = if j < count {
                Err(second)
            } else {
                Ok(second.end())
            };
            whole(&p, &leg);
            let first = first.end();
            whole(&p, &leg);
            let second = second.unwrap_or_else(Session::end);
            ended(&p, [first, second], &order.lock().unwrap(), &leg);
        }
    }
    pairs
}

// spec: spec/08-modules.md §8.2.2 — WS3: two starts over the same files, at
// every pair of their steps: both succeed and nothing is lost.
#[test]
fn two_starts_at_once_lose_nothing() {
    let ends = Ends::of_extraction();
    let count = extraction_trace().len();
    let pairs = interleave(
        count,
        |order| {
            let p = inline();
            let one = |id| {
                let root = p.root().to_path_buf();
                Session::new(id, order, || {
                    move || extract(&root).map(|settled| settled.text)
                })
            };
            let (first, second) = (one(0), one(1));
            (p, first, second)
        },
        |p, leg| ends.whole(p, leg),
        |p, answers, _, leg| {
            for answer in answers {
                let text = answer.unwrap_or_else(|error| panic!("{leg}: {error}"));
                assert_eq!(text, ends.new["user.cl"], "{leg}");
            }
            ends.start_agrees(p, leg);
        },
    );
    println!("WS3 extraction: {pairs} pairs of {count} steps");
    assert_eq!(pairs, count * count);
}

// spec: repl/spec/15-session-persistence.md §15.1 — WS3: two prompts save one
// file at once, at every pair of their steps: the file is whole at every moment,
// and a session whose definition is not in it says so. The one exception is a
// save that lands between the other's last look and its rename (§42, *What does
// not hold*), which the leg measures.
#[test]
fn two_saves_at_once_lose_nothing() {
    let count = save_trace().len();
    let limit = std::cell::Cell::new(0);
    let is_whole = |text: &str| text == OLD || text == saved("a") || text == saved("b");
    let pairs = interleave(
        count,
        |order| {
            let p = Project::new(&[("user.cl", OLD)]);
            let one = |id, name: &'static str| {
                let root = p.root().to_path_buf();
                Session::new(id, order, move || {
                    let mut s = prompt(&root, Cache::Off);
                    move || {
                        let error = save(&mut s, name);
                        s.shutdown();
                        error
                    }
                })
            };
            let (first, second) = (one(0, "a"), one(1, "b"));
            (p, first, second)
        },
        |p, leg| {
            let text = p.read("user.cl").unwrap();
            assert!(is_whole(&text), "{leg}: {text:?}");
        },
        |p, errors, order, leg| {
            let text = p.read("user.cl").unwrap();
            let held = [text == saved("a"), text == saved("b")];
            let at = |id, step| order.iter().position(|seen| *seen == (id, step));
            for id in [0, 1] {
                if held[id] || errors[id].is_some() {
                    continue;
                }
                // Its save landed, and the other's rename followed unaware.
                let other = 1 - id;
                let landed = at(id, Rename);
                assert!(
                    at(other, LookAgain) < landed && landed < at(other, Rename),
                    "{leg}: a saved definition is gone, and nobody was told: {text:?} {order:?}"
                );
                limit.set(limit.get() + 1);
            }
            assert!(held.contains(&true), "{leg}: {text:?}");
        },
    );
    println!(
        "WS3 save: {pairs} pairs of {count} steps; {} in the last instant",
        limit.get()
    );
    assert_eq!(pairs, count * count);
}

// spec: spec/08-modules.md §8.2.2; repl/spec/14-file-watching.md §14.2 — WS4:
// the user saves the parent or a child at each step before the last look at it.
// The end is that of a start over the changed files.
#[test]
fn a_save_in_between_is_taken() {
    let trace = extraction_trace();
    let newer = SOURCE.replace("400", "900");
    let mut legs = 0;
    for (file, text) in [
        ("user.cl", &*newer),
        ("user/ii.cl", "(defn b [] 6)\n"),
        ("user/ii.cl", "; same\n(mod jj)\n(defn b [] 20)\n"),
        ("user/ii/jj.cl", "(defn c [] 6)\n"),
        ("user/kk.cl", "(defn k [] 6)\n"),
    ] {
        let name = file.rsplit('/').next().unwrap();
        let last_look = trace
            .iter()
            .position(|step| *step == (LookAgain, name.to_string()))
            .unwrap();
        let control = inline();
        control.write(file, text);
        extract(control.root()).unwrap();
        for (at, step) in trace.iter().enumerate().take(last_look + 1) {
            let leg = format!("{file} saved at {at} {step:?}");
            let p = inline();
            let path = p.file(file);
            let text = text.to_string();
            let save = move || {
                std::fs::write(path, text).unwrap();
                Act::Go
            };
            let root = p.root().to_path_buf();
            let done = hook::with(at_step(at, save), move || extract(&root)).unwrap();
            let settled = done.unwrap_or_else(|error| panic!("{leg}: {error}"));
            assert_eq!(settled.text, p.read("user.cl").unwrap(), "{leg}");
            assert_eq!(files(&p), files(&control), "{leg}");
            legs += 1;
        }
    }
    println!("WS4: {legs} legs");
}

// ---------------------------------------------------------------------------
// WS5 and WS6: names, links and modes
// ---------------------------------------------------------------------------

/// A source write by each of the crate's writers, with the files it writes.
type Writer = (&'static str, &'static [&'static str], fn(&Project));

const WRITERS: &[Writer] = &[
    ("the cut", &["user.cl", "user/jj.cl"], |p| {
        p.write("user.cl", "(mod jj (defn c [] 4))\n");
        extract(p.root()).unwrap();
        assert_eq!(p.read("user.cl").unwrap(), "(mod jj)\n");
    }),
    ("a save at the prompt", &["user.cl"], |p| {
        p.write("user.cl", OLD);
        let mut s = prompt(p.root(), Cache::Off);
        assert_eq!(save(&mut s, "a"), None);
        assert_eq!(p.read("user.cl"), Some(saved("a")));
        s.shutdown();
    }),
    #[cfg(feature = "agent")]
    ("a document edit", &["user.cl"], |p| {
        p.write("user.cl", OLD);
        let mut s = prompt(p.root(), Cache::Off);
        let edit = crate::save::document_edit::DocumentEdit::Preamble(Some("About.".into()));
        s.save_document_edit(&m("user"), &edit).unwrap();
        assert!(p.read("user.cl").unwrap().contains("About."));
        s.shutdown();
    }),
    ("a typed form", &["user/ii.cl", "user/ii/jj.cl"], |p| {
        p.write("user.cl", "");
        p.write("user/ii/jj.cl", "; mine\n(defn d [] 8)\n");
        let mut s = prompt(p.root(), Cache::Off);
        s.eval("(mod ii (mod jj (defn d [] 1)) (defn c [] 2))")
            .unwrap();
        assert_eq!(p.read("user/ii/jj.cl").unwrap(), "(defn d [] 1)");
        s.shutdown();
    }),
    ("the first project file", &["Cranelisp.toml"], |p| {
        assert!(crate::session_setup::scaffold_project_config(p.root()).unwrap());
    }),
];

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.1 —
// WS5: no writer opens a file or a link it did not make, though one has the name
// a save once used, or the very names it takes next.
#[test]
fn no_writer_touches_a_file_of_its_own_names() {
    for (writer, targets, write) in WRITERS {
        for link in [false, true] {
            let leg = format!("{writer} link={link}");
            let p = Project::new(&[("notes.txt", "MY NOTES\n"), ("user/ii/x.txt", "x")]);
            let mut taken = Vec::new();
            for target in *targets {
                let target = p.file(target);
                taken.push(target.with_extension("cl.tmp"));
                let next = hook::next_name(&target).display().to_string();
                let parts: Vec<&str> = next.rsplitn(3, '.').collect();
                let number: u64 = parts[1].parse().unwrap();
                let names = (number..number + 40).map(|n| format!("{}.{n}.tmp", parts[2]));
                taken.extend(names.map(PathBuf::from));
            }
            for name in &taken {
                if link {
                    symlink(p.file("notes.txt"), name).unwrap();
                } else {
                    std::fs::write(name, "MY NOTES\n").unwrap();
                }
            }
            write(&p);
            for name in &taken {
                let held = std::fs::read_to_string(name).unwrap_or_default();
                assert_eq!(held, "MY NOTES\n", "{leg}: {}", name.display());
                assert_eq!(name.is_symlink(), link, "{leg}: {}", name.display());
            }
            assert_eq!(p.read("notes.txt").unwrap(), "MY NOTES\n", "{leg}");
        }
    }
}

// spec: spec/08-modules.md §8.2.2 — WS5: a prepared file left by a kill is no
// module's file.
#[test]
fn a_file_left_by_a_kill_is_never_loaded() {
    let p = Project::new(&[
        ("user.cl", "(mod jj)\n(defn main [] (primitives/pure 1))\n"),
        ("user/jj.cl.12.0.tmp", "(defn c [] 4)\n"),
        ("user.cl.12.1.tmp", "(nope\n"),
    ]);
    let refusal = p.start(RunMode::Run, Cache::Off, 1).unwrap_err();
    assert!(refusal.contains("'user.jj' not found"), "{refusal}");
    p.write("user/jj.cl", "(defn c [] 4)\n");
    assert_eq!(p.start(RunMode::Run, Cache::Off, 1), Ok(Some(1)));
}

// spec: spec/08-modules.md §8.2.2; repl/spec/15-session-persistence.md §15.1 —
// WS6: a source that is a link stays one, its target is written and keeps its
// mode. A link to nothing is an error for a source, and is replaced for a
// child's file.
#[test]
fn a_link_stays_a_link_and_a_file_keeps_its_mode() {
    let is_private_link = |p: &Project, text: &str, leg: &str| {
        assert!(p.file("user.cl").is_symlink(), "{leg}");
        assert_eq!(p.read("real/source.cl").as_deref(), Some(text), "{leg}");
        let mode = std::fs::metadata(p.file("user.cl")).unwrap().permissions();
        assert_eq!(mode.mode() & 0o777, 0o600, "{leg}");
    };
    let linked = |text: &str| {
        let p = Project::new(&[("real/source.cl", text)]);
        let private = std::fs::Permissions::from_mode(0o600);
        std::fs::set_permissions(p.file("real/source.cl"), private).unwrap();
        symlink("real/source.cl", p.file("user.cl")).unwrap();
        p
    };
    let p = linked("(mod jj (defn c [] 4))\n");
    extract(p.root()).unwrap();
    is_private_link(&p, "(mod jj)\n", "after a cut");

    let p = linked(OLD);
    let mut s = prompt(p.root(), Cache::Off);
    assert_eq!(save(&mut s, "a"), None);
    is_private_link(&p, &saved("a"), "after a save");
    s.shutdown();

    let p = Project::new(&[("user.cl", "(mod jj (defn c [] 4))\n"), ("user/x.txt", "x")]);
    symlink("nowhere.cl", p.file("user/jj.cl")).unwrap();
    extract(p.root()).unwrap();
    assert!(!p.file("user/jj.cl").is_symlink());
    assert_eq!(p.read("user/jj.cl").unwrap(), "(defn c [] 4)");
    symlink("nowhere.cl", p.file("user/link.cl")).unwrap();
    let nowhere = crate::source_file::write(&p.file("user/link.cl"), "x", None);
    assert!(nowhere.is_err());
    assert!(p.file("user/link.cl").is_symlink());
}

// ---------------------------------------------------------------------------
// A typed form over a project
// ---------------------------------------------------------------------------

const MINE: &str = "; mine\n(defn c [] 8)\n";

/// The project over which a form is typed, with the inner child's file if `old`.
fn at_a_prompt(old: bool) -> Project {
    let p = Project::new(&[("user.cl", OLD)]);
    if old {
        p.write("user/ii/jj.cl", MINE);
    }
    p
}

// ---------------------------------------------------------------------------
// WS11: the parent that may not be written
// ---------------------------------------------------------------------------

// spec: spec/08-modules.md §8.2.2 — WS11: a parent alone that may not be written
// keeps its body: the value is given, with no error, with the cache and without.
// It is an error, and no file changes, where a child's file was to be replaced,
// where the disk is full at the parent's text, and where the child's own file may
// not be written.
#[test]
fn only_a_parent_that_may_not_be_written_keeps_its_body() {
    const PARENT: &str = "(mod jj (defn c [] 4))\n(defn main [] (primitives/pure (user.jj/c)))\n";
    let may_write = |p: &Project, file: &str, may: bool| {
        let mode = std::fs::Permissions::from_mode(if may { 0o644 } else { 0o444 });
        std::fs::set_permissions(p.file(file), mode).unwrap();
    };
    let p = Project::new(&[("user.cl", PARENT)]);
    may_write(&p, "user.cl", false);
    for cache in [Cache::On, Cache::On, Cache::Off] {
        assert_eq!(p.start(RunMode::Run, cache, 1), Ok(Some(4)), "{cache:?}");
        assert_eq!(p.read("user.cl").unwrap(), PARENT);
        assert_eq!(p.read("user/jj.cl").unwrap(), "(defn c [] 4)");
    }

    let theirs = "; mine\n(defn c [] 3)\n";
    for (read_only, full, child) in [
        (Some("user.cl"), false, Some(theirs)),
        (None, true, None),
        (None, true, Some("(defn c [] 4)\n")),
        (Some("user/jj.cl"), false, Some(theirs)),
    ] {
        let leg = format!("read_only={read_only:?} full={full} {child:?}");
        let p = Project::new(&[("user.cl", PARENT)]);
        if let Some(child) = child {
            p.write("user/jj.cl", child);
        }
        if let Some(file) = read_only {
            may_write(&p, file, false);
        }
        if full {
            hook::fail_writes_of("user.cl");
        }
        let before = files(&p);
        let error = extract(p.root()).expect_err(&leg).to_string();
        hook::clear();
        assert!(error.contains("cannot write the file of"), "{leg}: {error}");
        assert_eq!(files(&p), before, "{leg}");
    }
}

// ---------------------------------------------------------------------------
// WS12 to WS14: two names for one file, long names, two bodies of one name
// ---------------------------------------------------------------------------

/// A project with links, by the path each has.
struct Shape {
    name: &'static str,
    files: &'static [(&'static str, &'static str)],
    links: &'static [(&'static str, &'static str)],
    /// The value, or what a refusal says, with `*` for the root's place.
    outcome: Result<i64, &'static [&'static str]>,
    /// The files of the children after it; every other file but the parent's is
    /// as it was.
    own: &'static [(&'static str, &'static str)],
}

const SHAPES: &[Shape] = &[
    Shape {
        name: "a: a child's file is a link to its parent",
        files: &[(
            "p/user.cl",
            "(mod aa (defn c [] 4))\n(defn k [] 5)\n(defn main [] (primitives/pure (primitives/add-i64 (user.aa/c) (k))))\n",
        )],
        links: &[("p/user/aa.cl", "../user.cl")],
        outcome: Ok(9),
        own: &[("p/user/aa.cl", "(defn c [] 4)")],
    },
    Shape {
        name: "b: to a sibling's, a body too",
        files: &[("p/user.cl", TWO), ("p/user/bb.cl", "(defn c [] 3)\n")],
        links: &[("p/user/aa.cl", "bb.cl")],
        outcome: Ok(9),
        own: OWN,
    },
    Shape {
        name: "b: to a sibling's, with one text",
        files: &[
            (
                "p/user.cl",
                "(mod aa (defn c [] 4))\n(mod bb (defn c [] 4))\n(defn main [] (primitives/pure (primitives/add-i64 (user.aa/c) (user.bb/c))))\n",
            ),
            ("p/user/bb.cl", "(defn c [] 3)\n"),
        ],
        links: &[("p/user/aa.cl", "bb.cl")],
        outcome: Ok(8),
        own: &[
            ("p/user/aa.cl", "(defn c [] 4)"),
            ("p/user/bb.cl", "(defn c [] 4)"),
        ],
    },
    Shape {
        name: "b: to a sibling's, a file alone",
        files: &[
            (
                "p/user.cl",
                "(mod aa (defn c [] 4))\n(mod bb)\n(defn main [] (primitives/pure (primitives/add-i64 (user.aa/c) (user.bb/c))))\n",
            ),
            ("p/user/bb.cl", "(defn c [] 5) ; mine\n"),
        ],
        links: &[("p/user/aa.cl", "bb.cl")],
        outcome: Ok(9),
        own: &[("p/user/aa.cl", "(defn c [] 4)")],
    },
    Shape {
        name: "b: a chain of links, each the next one's",
        files: &[
            (
                "p/user.cl",
                "(mod aa (defn c [] 1))\n(mod bb (defn c [] 2))\n(mod cc (defn c [] 3))\n(mod dd (defn c [] 4))\n(mod ee (defn c [] 5))\n(defn main [] (primitives/pure (primitives/add-i64 (user.aa/c) (user.ee/c))))\n",
            ),
            ("p/user/ee.cl", "(defn c [] 2)\n"),
        ],
        links: &[
            ("p/user/aa.cl", "bb.cl"),
            ("p/user/bb.cl", "cc.cl"),
            ("p/user/cc.cl", "dd.cl"),
            ("p/user/dd.cl", "ee.cl"),
        ],
        outcome: Ok(6),
        own: &[
            ("p/user/aa.cl", "(defn c [] 1)"),
            ("p/user/bb.cl", "(defn c [] 2)"),
            ("p/user/cc.cl", "(defn c [] 3)"),
            ("p/user/dd.cl", "(defn c [] 4)"),
            ("p/user/ee.cl", "(defn c [] 5)"),
        ],
    },
    Shape {
        name: "c: two children to one file",
        files: &[("p/user.cl", TWO), ("p/s.cl", "(defn c [] 3)\n")],
        links: &[("p/user/aa.cl", "../s.cl"), ("p/user/bb.cl", "../s.cl")],
        outcome: Ok(9),
        own: OWN,
    },
    Shape {
        name: "d: to a file outside the project",
        files: &[("p/user.cl", TWO), ("out/x.cl", "(defn c [] 3)\n")],
        links: &[("p/user/aa.cl", "../../out/x.cl")],
        outcome: Ok(9),
        own: OWN,
    },
    Shape {
        name: "e: the folder is the parent's own",
        files: &[(
            "p/user.cl",
            "(mod user (defn c [] 4))\n(defn main [] (primitives/pure (user.user/c)))\n",
        )],
        links: &[("p/user", ".")],
        outcome: Err(&[
            "'user.user'",
            "p/user/user.cl'",
            "*/p/user.cl'",
            "of 'user' too",
        ]),
        own: &[],
    },
    Shape {
        name: "e: the same with the last name a link",
        files: &[(
            "p/real.cl",
            "(mod user (defn c [] 4))\n(defn main [] (primitives/pure (user.user/c)))\n",
        )],
        links: &[("p/user", "."), ("p/user.cl", "real.cl")],
        outcome: Err(&["'user.user'", "p/user/user.cl'", "*/p/user.cl'"]),
        own: &[],
    },
    Shape {
        name: "f: the folder is that of an ancestor",
        files: &[
            (
                "p/user.cl",
                "(mod aa)\n(defn main [] (primitives/pure (user.aa.user/c)))\n",
            ),
            ("p/user/aa.cl", "(mod user (defn c [] 4))\n"),
        ],
        links: &[("p/user/aa", "..")],
        outcome: Err(&[
            "'user.aa.user'",
            "p/user/aa/user.cl'",
            "*/p/user.cl'",
            "of 'user' too",
        ]),
        own: &[],
    },
    Shape {
        name: "g: two children with one place",
        files: &[
            (
                "p/user.cl",
                "(mod jj (defn c [] 4))\n(mod aa (mod jj (defn c [] 5)))\n(defn main [] (primitives/pure (primitives/add-i64 (user.jj/c) (user.aa.jj/c))))\n",
            ),
            ("p/user/x.txt", "x"),
        ],
        links: &[("p/user/aa", ".")],
        outcome: Err(&[
            "'user.aa.jj'",
            "p/user/aa/jj.cl'",
            "*/p/user/jj.cl'",
            "of 'user.jj' too",
        ]),
        own: &[],
    },
    Shape {
        name: "g: the same with equal texts",
        files: &[
            (
                "p/user.cl",
                "(mod jj (defn c [] 4))\n(mod aa (mod jj (defn c [] 4)))\n(defn main [] (primitives/pure (primitives/add-i64 (user.jj/c) (user.aa.jj/c))))\n",
            ),
            ("p/user/x.txt", "x"),
        ],
        links: &[("p/user/aa", ".")],
        outcome: Ok(8),
        own: &[
            ("p/user/aa.cl", "(mod jj)"),
            ("p/user/jj.cl", "(defn c [] 4)"),
        ],
    },
    Shape {
        name: "h: a file of another child is there",
        files: &[
            (
                "p/user.cl",
                "(mod aa)\n(mod bb)\n(defn main [] (primitives/pure (primitives/add-i64 (user.aa.bb/c) (user.bb/c))))\n",
            ),
            ("p/user/aa.cl", "(mod bb (defn c [] 4))\n"),
            ("p/user/bb.cl", "(defn c [] 5)\n"),
        ],
        links: &[("p/user/aa", ".")],
        outcome: Err(&[
            "'user.aa.bb'",
            "p/user/aa/bb.cl'",
            "*/p/user/bb.cl'",
            "other forms",
        ]),
        own: &[],
    },
    Shape {
        name: "h: the same with the last name a link",
        files: &[
            (
                "p/user.cl",
                "(mod aa)\n(mod bb)\n(defn main [] (primitives/pure (primitives/add-i64 (user.aa.bb/c) (user.bb/c))))\n",
            ),
            ("p/user/aa.cl", "(mod bb (defn c [] 4))\n"),
            ("else/bb.cl", "(defn c [] 5)\n"),
        ],
        links: &[("p/user/aa", "."), ("p/user/bb.cl", "../../else/bb.cl")],
        outcome: Err(&[
            "'user.aa.bb'",
            "p/user/aa/bb.cl'",
            "*/p/user/bb.cl'",
            "other forms",
        ]),
        own: &[],
    },
    Shape {
        name: "i: the parent is a link to the child's file",
        files: &[(
            "p/user/aa.cl",
            "(mod aa (defn c [] 4))\n(defn main [] (primitives/pure (user.aa/c)))\n",
        )],
        links: &[("p/user.cl", "user/aa.cl")],
        outcome: Err(&[
            "'user.aa'",
            "*/p/user/aa.cl'",
            "of 'user' too",
            "p/user.cl'",
        ]),
        own: &[],
    },
    Shape {
        name: "control: a linked folder without the file",
        files: &[
            (
                "p/user.cl",
                "(mod aa (mod jj (defn c [] 4)))\n(defn main [] (primitives/pure (user.aa.jj/c)))\n",
            ),
            ("else/x.txt", "x"),
            ("p/user/x.txt", "x"),
        ],
        links: &[("p/user/aa", "../../else")],
        outcome: Ok(4),
        own: &[
            ("p/user/aa.cl", "(mod jj)"),
            ("else/jj.cl", "(defn c [] 4)"),
        ],
    },
];

const TWO: &str = "(mod aa (defn c [] 4))\n(mod bb (defn c [] 5))\n(defn main [] (primitives/pure (primitives/add-i64 (user.aa/c) (user.bb/c))))\n";
const OWN: &[(&str, &str)] = &[
    ("p/user/aa.cl", "(defn c [] 4)"),
    ("p/user/bb.cl", "(defn c [] 5)"),
];

const MODES: [RunMode; 3] = [RunMode::Run, RunMode::Link, RunMode::Repl];

/// Every name below `p`, with its text, or with the path of a link.
fn names(p: &Project) -> Files {
    fn walk(root: &Path, at: &Path, found: &mut Files) {
        for entry in std::fs::read_dir(at).unwrap() {
            let path = entry.unwrap().path();
            let name = path.strip_prefix(root).unwrap().display().to_string();
            if name.contains(".cranelisp") {
                continue;
            }
            if let Ok(to) = std::fs::read_link(&path) {
                found.insert(name, format!("-> {}", to.display()));
            } else if path.is_dir() {
                walk(root, &path, found);
            } else {
                found.insert(name, std::fs::read_to_string(&path).unwrap());
            }
        }
    }
    let mut found = Files::new();
    walk(p.root(), p.root(), &mut found);
    found
}

impl Shape {
    fn made(&self) -> Project {
        let p = Project::new(self.files);
        for (link, to) in self.links {
            std::fs::create_dir_all(p.file(link).parent().unwrap()).unwrap();
            symlink(to, p.file(link)).unwrap();
        }
        p
    }

    /// Start the project at `root` and hold its files against the shape's.
    fn holds(&self, p: &Project, root: &Path, run_mode: RunMode) {
        let leg = format!("{} {run_mode:?}", self.name);
        let before = names(p);
        let outcome = Project::at(root).start(run_mode, Cache::Off, 1);
        let after = names(p);
        match (&self.outcome, outcome) {
            (Ok(value), Ok(answered)) => {
                let value = (!matches!(run_mode, RunMode::Link)).then_some(*value);
                assert_eq!(answered, value, "{leg}");
                let mut expected = before;
                for (file, text) in self.own {
                    expected.insert(file.to_string(), text.to_string());
                }
                expected.insert("p/user.cl".into(), after["p/user.cl"].clone());
                assert_eq!(after, expected, "{leg}");
                assert!(after["p/user.cl"].contains("(defn main []"), "{leg}");
            }
            (Err(words), Err(refusal)) => {
                let place = p.root().canonicalize().unwrap().display().to_string();
                for word in *words {
                    let word = word.replace('*', &place);
                    assert!(refusal.contains(&word), "{leg}: no {word}: {refusal}");
                }
                assert_eq!(after, before, "{leg}");
            }
            (_, outcome) => panic!("{leg}: {outcome:?}: {after:?}"),
        }
    }
}

// spec: spec/08-modules.md §8.2.2 — WS12: no file is written under two names, in
// every mode. A child whose file is a link gets a file of its own and what the
// link points to is as it was; where a linked folder leads two names to one file
// the start is refused, the refusal names both places and no file is changed.
#[test]
fn no_file_is_written_under_two_names() {
    for shape in SHAPES {
        for run_mode in MODES {
            let p = shape.made();
            shape.holds(&p, &p.file("p"), run_mode);
        }
    }
}

// spec: spec/08-modules.md §8.2.2 — WS12's controls: a project reached through a
// link is one like any other, and a child's file that is a second name of its
// parent's becomes a file of its own.
#[test]
fn a_linked_project_and_a_second_name_are_as_any_other() {
    for run_mode in MODES {
        let shape = Shape {
            name: "control: the project's folder is a link",
            files: &[("p/user.cl", TWO), ("p/user/aa.cl", "(defn c [] 3)\n")],
            links: &[("here", "p")],
            outcome: Ok(9),
            own: OWN,
        };
        let p = shape.made();
        shape.holds(&p, &p.file("here"), run_mode);

        let p = SHAPES[0].made();
        std::fs::remove_file(p.file("p/user/aa.cl")).unwrap();
        std::fs::hard_link(p.file("p/user.cl"), p.file("p/user/aa.cl")).unwrap();
        SHAPES[0].holds(&p, &p.file("p"), run_mode);
    }
}

// spec: spec/08-modules.md §8.2.2 — WS12 for a typed form: an inner child's file
// that is a link is replaced by a file, also where the form fails, and what it
// points to is as it was; a form whose file would be its parent's is refused
// with no file changed.
#[test]
fn a_typed_form_follows_no_link() {
    let p = at_a_prompt(false);
    p.write("real/theirs.cl", MINE);
    p.write("user/ii/x.txt", "x");
    symlink("../../real/theirs.cl", p.file("user/ii/jj.cl")).unwrap();
    let mut s = prompt(p.root(), Cache::Off);
    let typed = |body: &str| format!("(mod ii (mod jj (defn c [] 4)) (defn b [] {body}))");
    s.eval(&typed("(nope)")).unwrap();
    assert!(s.is_locked());
    assert_eq!(p.read("real/theirs.cl").as_deref(), Some(MINE));
    assert!(!p.file("user/ii/jj.cl").is_symlink());
    s.eval(&typed("1")).unwrap();
    assert_eq!(s.take_save_error(), None);
    assert_eq!(p.read("real/theirs.cl").as_deref(), Some(MINE));
    assert_eq!(answer(&mut s, "(user.ii.jj/c)"), Ok(4));
    s.shutdown();

    for body in ["(defn c [] 4)", "(mod user (defn c [] 4))"] {
        let p = Project::new(&[("user.cl", OLD)]);
        let typed = if body.starts_with("(mod") {
            p.write("user/x.txt", "x");
            symlink("..", p.file("user/ii")).unwrap();
            format!("(mod ii {body})")
        } else {
            symlink(".", p.file("user")).unwrap();
            format!("(mod user {body})")
        };
        let before = names(&p);
        let mut s = prompt(p.root(), Cache::Off);
        let refusal = s.eval(&typed).err().expect("refused").to_string();
        assert!(refusal.contains("of 'user' too"), "{typed}: {refusal}");
        assert_eq!(names(&p), before, "{typed}");
        s.shutdown();
    }
}

// spec: repl/spec/15-session-persistence.md §15.1; spec/08-modules.md §8.2.2 —
// WS13: a source whose name has 248 or 255 bytes is written, with a two-byte
// character at the cut.
#[test]
fn a_source_with_a_long_name_is_written() {
    for length in [248, 255] {
        let stem = "x".repeat(99) + "é" + &"y".repeat(length - 104);
        let name = format!("{stem}.cl");
        assert_eq!(name.len(), length);
        let p = Project::new(&[(&name, "(mod jj (defn c [] 4))\n")]);
        let file = p.file(&name);
        let text = p.read(&name).unwrap();
        settle(p.root(), &[], &m(&stem), &file, text).unwrap();
        assert_eq!(p.read(&name).unwrap(), "(mod jj)\n");
        assert_eq!(p.read(&format!("{stem}/jj.cl")).unwrap(), "(defn c [] 4)");
        crate::source_file::write(&file, OLD, Some("(mod jj)\n")).unwrap();
        assert_eq!(p.read(&name).unwrap(), OLD);
    }
}

// spec: spec/08-modules.md §8.2.2 — row 14, Q-0087 rule 5: two bodies of one
// name, in a file that is read in every mode and in one turn, are a
// duplicate definition, and no file is changed, nor that of another child.
#[test]
fn two_bodies_of_one_name_are_a_duplicate_and_change_no_file() {
    const MAIN: &str = "(defn main [] (primitives/pure (user.jj/c)))\n";
    let two = format!("(mod jj (defn c [] 4))\n(mod jj (defn c [] 5))\n{MAIN}");
    let third = format!("(mod aa (defn c [] 6))\n{two}");
    for text in [two, third] {
        for run_mode in MODES {
            let p = Project::new(&[("user.cl", &text), ("user/aa.cl", "(defn c [] 7)\n")]);
            let before = files(&p);
            let error = p.start(run_mode, Cache::On, 1).unwrap_err();
            assert!(
                error.contains("duplicate definition"),
                "{run_mode:?}: {error}"
            );
            assert_eq!(files(&p), before, "{run_mode:?}");
        }
    }
    let p = Project::new(&[("user.cl", OLD), ("user/aa.cl", "(defn c [] 7)\n")]);
    let before = files(&p);
    let mut s = prompt(p.root(), Cache::Off);
    let typed = "(mod aa (defn c [] 6)) (mod jj (defn c [] 4)) (mod jj (defn c [] 5))";
    let error = s.eval(typed).err().expect("refused").to_string();
    assert!(error.contains("duplicate definition"), "{error}");
    assert_eq!(files(&p), before);
    s.shutdown();
}
