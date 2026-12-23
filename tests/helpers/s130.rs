//! Sprint 130 clause-level reporting for the re-entry and group-inference cells.
#![allow(dead_code)]
use super::helpers::e2e::{CrOutput, Cranelisp, PreludeVariant};

pub fn bare() -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .expects_exit_without_reading_stdin()
        .timeout(std::time::Duration::from_secs(20))
}
pub fn text(o: &CrOutput) -> String {
    format!("{}{}", o.stdout, o.stderr)
}
pub fn clean(t: &str) -> bool {
    let t = t.to_lowercase();
    ![
        "error",
        "panicked",
        "locked",
        "internal",
        "unknown command",
        "unrecognized command",
    ]
    .iter()
    .any(|w| t.contains(w))
}
pub fn value(t: &str, n: i32) -> bool {
    ::regex::Regex::new(&format!(r"(?m)(?:^|> ):primitives/Int {n}\r?$"))
        .unwrap()
        .is_match(t)
}
pub fn turn(o: &CrOutput, index: usize) -> &str {
    ::regex::Regex::new(r"\d+\+\d+ms; \S+> ")
        .unwrap()
        .split(&o.stdout)
        .nth(index + 1)
        .unwrap_or("")
}
pub fn mismatch(t: &str) -> bool {
    let lower = t.to_lowercase();
    lower.contains("error")
        && (lower.contains("mismatch") || lower.contains("expected"))
        && !["internal", "ambiguous", "does not determine"]
            .iter()
            .any(|s| lower.contains(s))
}
#[derive(Default)]
pub struct Evidence {
    failures: Vec<String>,
}
impl Evidence {
    pub fn problem(&mut self, name: &str, detail: &str) {
        eprintln!("RED {name}: {detail}");
        self.failures.push(format!("{name}: {detail}"));
    }
    pub fn leg(&mut self, name: &str, ok: bool, o: &CrOutput) {
        let ok = ok
            && !text(o).to_lowercase().contains("unknown command")
            && !text(o).to_lowercase().contains("unrecognized command");
        eprintln!("{} {name}", if ok { "GREEN" } else { "RED" });
        if !ok {
            self.failures
                .push(format!("{name}: status={:?}\n{}", o.status, text(o)));
        }
    }
    pub fn finish(self) {
        assert!(self.failures.is_empty(), "{}", self.failures.join("\n\n"));
    }
}

// `before.cl` is a private snapshot in this case's owned temporary directory.
// Fixed turn indices keep setup failures distinct from candidate refusals.
pub fn reentry(setup: &str, before: &str, change: &str, after: &str) -> CrOutput {
    bare()
        .stdin(&format!(
            "(begin {setup})\n{before}\n/sh cp user.cl before.cl\n{change}\n{after}\n/quit\n"
        ))
        .output()
}
pub fn preserved(o: &CrOutput) -> bool {
    o.tmp_exists("before.cl") && o.read_tmp("before.cl") == o.read_tmp("user.cl")
}
pub fn restart(o: CrOutput, expr: &str) -> CrOutput {
    o.run_again().stdin(&format!("{expr}\n/quit\n")).output()
}

pub fn four_workers(cr: Cranelisp) -> Cranelisp {
    cr.cli_flag("--priority-workers").cli_flag("4")
}

pub fn full_starts() -> bool {
    std::env::var("CRANELISP_S130_FULL_STARTS").as_deref() == Ok("1")
}

pub fn start_count(cached: bool) -> usize {
    let count = match (full_starts(), cached) {
        (true, false) => 60,
        (true, true) => 20,
        (false, false) => 2,
        (false, true) => 1,
    };
    eprintln!(
        "S130 STARTS cached={cached} count={count} full={}",
        full_starts()
    );
    count
}

/// The last fresh project owns the following cached restarts; every earlier
/// fresh capture drops its private project before the next starts.
pub fn four_worker_starts(
    make: impl Fn() -> Cranelisp,
    start: impl Fn(Cranelisp) -> CrOutput,
    mut check: impl FnMut(usize, bool, &CrOutput),
    cached: bool,
) {
    let mut warm = None;
    let fresh_count = start_count(false);
    for i in 0..fresh_count {
        let o = start(four_workers(make()));
        check(i, false, &o);
        if i + 1 == fresh_count {
            warm = Some(o.run_again());
        }
    }
    if cached {
        for i in 0..start_count(true) {
            let o = start(four_workers(warm.take().unwrap()).env("CRANELISP_MODULE_TRACE", "1"));
            check(i, true, &o);
            warm = Some(o.run_again());
        }
    }
}

// The annotated-default question is open; A changes this expectation only.
pub const ANNOTATED_OVERLOAD_ACCEPTED: bool = true;

pub fn default_overload_message(trait_name: &str, method: &str, family: &str) -> String {
    format!(
        "trait `{trait_name}`: its default `{method}` calls `{family}`, whose clause would be chosen by the implementing type, so the trait cannot choose it. Write the type of the argument, as `({family} :primitives/Int …)`, or qualify a clause's function"
    )
}

pub fn default_overload_refused(
    o: &CrOutput,
    trait_name: &str,
    method: &str,
    family: &str,
) -> bool {
    let t = text(o);
    t.to_lowercase().contains("error")
        && t.contains(&default_overload_message(trait_name, method, family))
        && (t.contains(" at ") || t.contains(".cl:"))
        && !t.contains("Write the type before the body")
        && !t.to_lowercase().contains("internal")
}
