//! Traits §7.0.9, *A call entered at the prompt* (EV1): a call evaluated at
//! the prompt whose value finalize leaves undecided is refused as the §3.11
//! ambiguity, at the call, before code generation.

use crate::session_v4::{CodegenBehaviour, CompilerSession, RunMode, SessionSettings};

fn session(root: &std::path::Path) -> CompilerSession {
    let mut s = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .expect("test session bootstrap");
    s.set_lib_dirs(Vec::new());
    s.register_module("user").unwrap();
    s.mark_entry_eval_owned();
    s
}

const AMBIGUOUS: &str =
    "ambiguous type; add a `:Type` annotation to pin the type of this expression (spec §3.11)";

// spec: spec/03-types.md §3.3.4, §3.11.1 — EX1, the binary's row: each call
// whose value is undecided is refused with the §3.11 text at the call, and
// none gives an internal error; an annotated call is evaluated.
#[test]
fn an_undecided_call_at_the_prompt_is_refused_as_ambiguous() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path());
    for definition in ["(defn e [x] [])", "(defn e2 [] [])"] {
        s.eval(definition)
            .unwrap_or_else(|error| panic!("{definition}: {error}"));
    }
    for call in ["(e 3)", "(e2)"] {
        let error = match s.eval(call) {
            Ok(_) => panic!("{call}: evaluated"),
            Err(error) => error.to_string(),
        };
        assert!(error.contains(AMBIGUOUS), "{call}: {error}");
        assert!(error.contains("at 0.."), "{call}: not at the call: {error}");
        assert!(!error.contains("internal"), "{call}: {error}");
    }
    let annotated = ":(primitives/Vec primitives/Int) (e 3)";
    assert!(s.eval(annotated).is_ok(), "{annotated}");
    s.shutdown();
}
