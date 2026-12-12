//! A platform whose embedded schema does not parse still loads (row SR-3c,
//! `design/platform/platform.md` §6.2): the manifest entry installs no schema
//! and returns, leaving the layout hash as the one judge of a stale artifact.
//! Its own binary, because the entry this replaces ended the process.

use cranelisp_platform::{CLAdt, CLAdtType, CLInt, HostContext, SchedulingClass, Schema};

static HOST: HostContext = HostContext::new();

/// An ABI 13 artifact: its entry has no case atom.
const STALE_ARTIFACT: &str = "\
;; layout-hash: stale
(schema
  (stale/Shade
    (Red 0 ())
    (Tint 1 ((v primitives/Int)))))";

struct Shade;
impl CLAdtType for Shade {
    const TYPE_NAME: &'static str = "stale/Shade";
}

pub extern "C" fn noop_fn() -> cranelisp_platform::CLIO<CLInt> {
    cranelisp_platform::CLIO::pure(CLInt::from(0i64))
}

cranelisp_platform::declare_platform! {
    name: "stale-schema-test",
    version: "0.1.0",
    host: HOST,
    schema: STALE_ARTIFACT,
    functions: [
        noop_fn {
            cl_name: "noop",
            sig: "(Fn [] (IO primitives/Int))",
            doc: "noop",
            params: [],
            scheduling: SchedulingClass::Commutative,
        },
    ]
}

extern "C" fn unused_alloc(_size: i64) -> i64 {
    unreachable!("the entry allocates nothing")
}

extern "C" fn unused_free(_base: i64) {
    unreachable!("the entry frees nothing")
}

extern "C" fn unused_release(_base: i64, _key: *const u8, _len: usize) {
    unreachable!("the entry releases nothing")
}

fn invoke_entry() -> cranelisp_platform::PlatformManifest {
    let callbacks = cranelisp_platform::HostCallbacks {
        alloc: unused_alloc,
        alloc_with_tag: cranelisp_platform::null_alloc_with_tag,
        free: unused_free,
        release: unused_release,
    };
    // SAFETY: `callbacks` outlives the call, which copies each entry.
    unsafe { cranelisp_platform_manifest(&callbacks) }
}

// spec: design/platform/platform.md §6.2 (row SR-3c) — the entry of a platform
// whose embedded text does not parse returns its manifest; it installs no
// schema and does not end the process.
#[test]
fn entry_returns_when_the_embedded_schema_does_not_parse() {
    assert!(
        Schema::parse(STALE_ARTIFACT).is_err(),
        "the fixture must be a text the parser refuses"
    );
    let manifest = invoke_entry();
    assert_eq!(manifest.function_count, 1);
}

const CHILD_SELECTOR: &str = "CRANELISP_PLATFORM_TEST_CHILD";

// The child body for `adt_operation_after_an_unparsed_schema_ends_the_process`.
#[test]
fn child_adt_operation_after_an_unparsed_schema() {
    if std::env::var(CHILD_SELECTOR).as_deref()
        != Ok("child_adt_operation_after_an_unparsed_schema")
    {
        return;
    }
    invoke_entry();
    let _ = CLAdt::<Shade>::from_raw(0).view();
}

// spec: design/platform/platform.md §6.2 (row SR-3c) — no schema was installed,
// so a `CLAdt` operation then ends the process with the no-schema remedy.
#[test]
fn adt_operation_after_an_unparsed_schema_ends_the_process() {
    use std::os::unix::process::ExitStatusExt;
    let name = "child_adt_operation_after_an_unparsed_schema";
    let out = std::process::Command::new(std::env::current_exe().expect("current_exe"))
        .env_clear()
        .env(CHILD_SELECTOR, name)
        .args([name, "--exact", "--nocapture", "--test-threads=1"])
        .output()
        .expect("spawn the child");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.signal(), Some(6), "SIGABRT:\n{stderr}");
    let lines: Vec<&str> = stderr
        .lines()
        .filter(|l| l.contains("stale/Shade"))
        .collect();
    assert_eq!(lines.len(), 1, "one line names the key:\n{stderr}");
    assert!(
        lines[0].contains("no schema is installed"),
        "the no-schema remedy: {}",
        lines[0]
    );
}
