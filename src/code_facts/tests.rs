use super::*;
use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
use cranelisp_types::{CodegenBehaviour, ModuleFullPath, Symbol};
use std::sync::Arc;

/// A REPL session over an empty project, with no prelude.
fn repl_session(root: &std::path::Path) -> CompilerSession {
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 0,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    session
}

fn binding(name: &str) -> CallableTarget {
    CallableTarget::Binding(FQSymbol {
        module: ModuleFullPath::from("user"),
        symbol: Symbol::from(name),
    })
}

/// Install `owner` on `target` and retain what it displaced, as an install
/// path does, so no displaced address is reused.
fn install_owner(session: &CompilerSession, target: &CallableTarget, owner: crate::code::Code) {
    let fq = callable_target_owner(target).unwrap();
    let mut table = session.shared.symbol_tables.get_mut(&fq.module).unwrap();
    let displaced = match table.publish_compiled_owner(target, owner) {
        Ok(displaced) => displaced,
        Err(_) => panic!("{target:?} accepts a compiled owner"),
    };
    drop(table);
    if let Some(displaced) = displaced {
        session
            .shared
            .retained_code
            .lock()
            .unwrap()
            .push(crate::redefine::RetainedCode::frozen(
                &fq.module, &fq.symbol, None, displaced,
            ));
    }
}

/// Recompile `target` and install it without calling the writer: the record
/// keeps the piece of the code the slot no longer holds. Returns the
/// compile's artifacts.
fn install_without_the_writer(
    session: &CompilerSession,
    target: &CallableTarget,
) -> HashMap<CallableTarget, FunctionArtifacts> {
    let module = callable_target_owner(target).unwrap().module.clone();
    let mut jit = crate::worker::build_session_jit(&session.shared.symbol_tables).unwrap();
    let covered = std::collections::BTreeSet::from([module.clone()]);
    let compiled = cranelisp_backend::compile_to_module(
        module,
        &[cranelisp_backend::CodegenTarget::new(target, &covered)],
        &session.shared.symbol_tables,
        jit.jit_module(),
        true,
    )
    .unwrap();
    #[allow(clippy::arc_with_non_send_sync)]
    let jit = Arc::new(jit);
    install_owner(session, target, crate::code::Code::jit(jit));
    compiled.functions
}

/// `/clif`, `/info` and `/disasm` of `name`.
fn commands(session: &CompilerSession, name: &str) -> [String; 3] {
    [
        session.handle_clif(name),
        session.handle_info(name),
        session.handle_disasm(name),
    ]
}

fn assert_not_recorded(session: &CompilerSession, name: &str) {
    let [clif, info, disasm] = commands(session, name);
    assert!(
        clif.contains(&format!("no CLIF IR available for '{name}'")),
        "/clif {name}: {clif}"
    );
    assert!(
        info.lines().any(|line| line.trim() == "? bytes"),
        "/info {name}: {info}"
    );
    assert!(
        disasm.contains(&format!("no disassembly available for '{name}'")),
        "/disasm {name}: {disasm}"
    );
}

fn returns(disasm: &str) -> usize {
    disasm
        .lines()
        .filter(|line| line.trim_start().starts_with("0x"))
        .filter(|line| line.split_whitespace().any(|word| word == "ret"))
        .count()
}

// spec: design/int/int.md §4.3.2–§4.3.3 row 4 — a piece whose target's slot
// holds other code is refused by every command; a current piece answers;
// code restored from the object cache is refused, naming the cache.
#[test]
fn a_stale_piece_is_refused_by_every_command() {
    let root = tempfile::tempdir().unwrap();
    let mut session = repl_session(root.path());
    session
        .eval("(defn aa [:primitives/Int n] (primitives/add-i64 n 1))")
        .unwrap();
    let aa = binding("aa");
    let [clif, _, _] = commands(&session, "aa");
    assert!(clif.starts_with("; clif ir for aa\n"), "{clif}");

    let artifacts = install_without_the_writer(&session, &aa);
    assert_not_recorded(&session, "aa");

    record_installed_code(
        session.shared.introspection.as_ref(),
        vec![BodyMovement::in_place(&aa)],
        artifacts,
    );
    let [clif, info, disasm] = commands(&session, "aa");
    assert_eq!(
        clif.lines()
            .filter(|line| line.starts_with("function "))
            .count(),
        1,
        "/clif aa: {clif}"
    );
    let OwnerCode::Current(pieces) = read_owner_code(&session.shared, aa_owner(&aa)) else {
        panic!("aa's recorded piece is current")
    };
    assert!(
        info.contains(&format!("{} bytes", pieces[0].code_size())),
        "/info aa: {info}"
    );
    assert_eq!(returns(&disasm), 1, "/disasm aa: {disasm}");

    session
        .eval("(defn cc [:primitives/Int n] (primitives/mul-i64 n 3))")
        .unwrap();
    let linker = Arc::new(cranelisp_backend::cache::linker::Linker::new().unwrap());
    install_owner(&session, &binding("cc"), crate::code::Code::linker(linker));
    let [clif, info, disasm] = commands(&session, "cc");
    for (command, response) in [("/clif", &clif), ("/disasm", &disasm)] {
        assert!(
            response.contains("restored from the object cache"),
            "{command} cc: {response}"
        );
    }
    assert!(
        clif.contains("/mod user"),
        "/clif cc directs to the module's recompile: {clif}"
    );
    assert!(
        info.contains("? bytes (restored from the object cache)"),
        "/info cc: {info}"
    );
    session.shutdown();
}

fn aa_owner(target: &CallableTarget) -> &FQSymbol {
    callable_target_owner(target).unwrap()
}

fn functions(clif: &str) -> usize {
    clif.lines()
        .filter(|line| line.starts_with("function "))
        .count()
}

/// The body of `name` compiled at `ty`, read as `/clif` reads it.
fn named_body_at(session: &CompilerSession, name: &str, ty: &str) -> NamedBody {
    let written = session.written_type(ty).unwrap();
    read_name_code(&session.shared, &owner_named(name))
        .into_iter()
        .find(|body| body.ty == written)
        .unwrap_or_else(|| panic!("{name} has a body at {ty}"))
}

/// The current piece of `name`'s body compiled at `ty`.
fn body_at(session: &CompilerSession, name: &str, ty: &str) -> FunctionArtifacts {
    let BodyCode::Current(piece) = named_body_at(session, name, ty).code else {
        panic!("{name}'s body at {ty} is current")
    };
    piece
}

fn owner_named(name: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from("user"),
        symbol: Symbol::from(name),
    }
}

const INT_TO_INT: &str = "(Fn [primitives/Int] primitives/Int)";
const INT_INT_TO_INT: &str = "(Fn [primitives/Int primitives/Int] primitives/Int)";
const FLOAT_TO_FLOAT: &str = "(Fn [primitives/Float] primitives/Float)";

/// A session holding a two-arm overload `f`, a generic `idt` compiled at
/// `Int` and at `Float`, a macro `mm` and a concrete `aa`, with `Int`
/// imported.
fn several_bodies_session(root: &std::path::Path) -> CompilerSession {
    let mut session = repl_session(root);
    for form in [
        "(import [primitives [Int]])",
        "(defn f ([:primitives/Int n] n) \
         ([:primitives/Int a :primitives/Int b] (primitives/add-i64 a b)))",
        "(defn idt [x] x)",
        "(idt 1)",
        "(idt 1.5)",
        "(defmacro mm [x] x)",
        "(defn aa [:primitives/Int n] (primitives/add-i64 n 1))",
    ] {
        session.eval(form).unwrap();
    }
    session
}

// spec: repl/spec/03-slash-commands.md §3.10 — without a qualifier, a name
// with several concrete bodies (overload arms, or generic instances compiled
// this session) is refused by `/clif` and `/disasm`, listing each body by
// type; `/info`'s size line is unchanged.
#[test]
fn several_bodies_are_refused_and_listed_by_type() {
    let root = tempfile::tempdir().unwrap();
    let mut session = several_bodies_session(root.path());
    for (name, types) in [
        ("f", [INT_TO_INT, INT_INT_TO_INT]),
        ("idt", [INT_TO_INT, FLOAT_TO_FLOAT]),
    ] {
        let clif = session.handle_clif(name);
        let disasm = session.handle_disasm(name);
        for (command, response) in [("/clif", &clif), ("/disasm", &disasm)] {
            assert!(
                response.contains("2 compiled bodies"),
                "{command} {name}: {response}"
            );
            for ty in types {
                assert!(
                    response.contains(&format!("{command} :{ty} {name}")),
                    "{command} {name} lists {ty}: {response}"
                );
            }
        }
        assert_eq!(functions(&clif), 0, "/clif {name}: {clif}");
        assert_eq!(returns(&disasm), 0, "/disasm {name}: {disasm}");
    }

    let both = [INT_TO_INT, INT_INT_TO_INT]
        .map(|ty| body_at(&session, "f", ty).code_size())
        .iter()
        .sum::<usize>();
    let info = session.handle_info("f");
    assert!(
        info.lines()
            .any(|line| line.trim() == format!("{both} bytes")),
        "/info f: {info}"
    );
    let info = session.handle_info("idt");
    assert!(!info.contains("bytes"), "/info idt: {info}");
    session.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.10 — a type qualifier selects
// exactly that concrete body, for an overload arm and for a generic instance;
// the written type is resolved, so `Int` and `primitives/Int` select alike.
#[test]
fn a_type_qualifier_selects_exactly_that_body() {
    let root = tempfile::tempdir().unwrap();
    let mut session = several_bodies_session(root.path());
    for (name, ty) in [
        ("f", INT_INT_TO_INT),
        ("f", INT_TO_INT),
        ("idt", FLOAT_TO_FLOAT),
        ("idt", "(Fn [Int] Int)"),
    ] {
        let arg = format!(":{ty} {name}");
        let clif = session.handle_clif(&arg);
        let expected = body_at(&session, name, ty);
        assert_eq!(functions(&clif), 1, "/clif {arg}: {clif}");
        assert!(
            clif.ends_with(expected.clif_ir().unwrap()),
            "/clif {arg} shows the body at {ty}: {clif}"
        );
    }
    let arg = format!(":{INT_TO_INT} user/idt");
    assert_eq!(functions(&session.handle_clif(&arg)), 1, "/clif {arg}");
    session.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.10 — a qualifier that identifies no
// concrete body is refused rather than choosing one, listing the bodies.
#[test]
fn a_qualifier_matching_no_body_is_refused() {
    let root = tempfile::tempdir().unwrap();
    let mut session = several_bodies_session(root.path());
    for qualifier in [FLOAT_TO_FLOAT, "(Fn [a] a)", "(Fn [NoSuchType] Int)"] {
        let arg = format!(":{qualifier} f");
        let clif = session.handle_clif(&arg);
        let disasm = session.handle_disasm(&arg);
        for (command, response) in [("/clif", &clif), ("/disasm", &disasm)] {
            assert!(
                response.starts_with("Error:"),
                "{command} {arg}: {response}"
            );
        }
        assert_eq!(functions(&clif), 0, "/clif {arg}: {clif}");
        assert_eq!(returns(&disasm), 0, "/disasm {arg}: {disasm}");
    }
    let clif = session.handle_clif(&format!(":{FLOAT_TO_FLOAT} f"));
    assert!(
        clif.contains(&format!("/clif :{INT_TO_INT} f")),
        "the refusal lists the bodies: {clif}"
    );
    session.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.10 — a macro expands, so it has no
// compiled body: both commands refuse it, saying so, though its clauses run
// compiled code.
#[test]
fn a_macro_is_refused() {
    let root = tempfile::tempdir().unwrap();
    let mut session = several_bodies_session(root.path());
    let clif = session.handle_clif("mm");
    let disasm = session.handle_disasm("mm");
    for (command, response) in [("/clif", &clif), ("/disasm", &disasm)] {
        assert!(
            response.starts_with("Error:") && response.contains("macro"),
            "{command} mm: {response}"
        );
    }
    assert_eq!(functions(&clif), 0, "/clif mm: {clif}");
    assert_eq!(returns(&disasm), 0, "/disasm mm: {disasm}");
    session.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.10 — a type qualifier selects one
// overload arm, and `/disasm` shows that arm's own code: each arm
// disassembles to the code of a plain function with the same body, and the
// two arms' code differs.
#[test]
fn disasm_of_a_qualified_overload_arm_shows_that_arm() {
    let root = tempfile::tempdir().unwrap();
    let mut session = several_bodies_session(root.path());
    for form in [
        "(defn one-arg [:primitives/Int n] n)",
        "(defn two-args [:primitives/Int a :primitives/Int b] (primitives/add-i64 a b))",
    ] {
        session.eval(form).unwrap();
    }
    let mut arms = Vec::new();
    for (ty, plain) in [(INT_TO_INT, "one-arg"), (INT_INT_TO_INT, "two-args")] {
        let arg = format!(":{ty} f");
        let disasm = session.handle_disasm(&arg);
        assert!(
            disasm.starts_with(&format!("; disasm for {arg}\n")),
            "/disasm {arg}: {disasm}"
        );
        assert_eq!(returns(&disasm), 1, "/disasm {arg}: {disasm}");
        assert_eq!(
            instructions(&disasm),
            instructions(&session.handle_disasm(plain)),
            "/disasm {arg} shows the code of {plain}'s body: {disasm}"
        );
        arms.push(instructions(&disasm));
    }
    assert_ne!(arms[0], arms[1], "the two arms' code is distinguishable");
    session.shutdown();
}

/// The instruction text of each disassembled line, without its address.
fn instructions(disasm: &str) -> Vec<String> {
    disasm
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("0x"))
        .filter_map(|line| line.split_once('\t'))
        .map(|(_, instruction)| instruction.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

// spec: repl/spec/03-slash-commands.md §3.10 — "the same resolution rules
// above": an imported bare name resolves to the definition it names, so
// `/clif` and `/disasm` of it, bare and type-qualified, show the body that
// `m/f` shows; a bare name naming two definitions is refused, choosing none.
#[test]
fn an_imported_bare_name_selects_the_body_it_names() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(
        root.path().join("m.cl"),
        "(defn f [:primitives/Int n] (primitives/add-i64 n 1))\n",
    )
    .unwrap();
    let mut session = repl_session(root.path());
    session.eval("(import [m [f]])").unwrap();
    session.eval("(f 1)").unwrap();
    let qualified = session.handle_clif("m/f");
    assert_eq!(functions(&qualified), 1, "/clif m/f: {qualified}");
    let expected = qualified.strip_prefix("; clif ir for m/f\n").unwrap();
    for arg in ["f".to_string(), format!(":{INT_TO_INT} f")] {
        let clif = session.handle_clif(&arg);
        assert!(
            clif.starts_with(&format!("; clif ir for {arg}\n")) && clif.ends_with(expected),
            "/clif {arg} shows m/f's body: {clif}"
        );
        let disasm = session.handle_disasm(&arg);
        assert_eq!(
            instructions(&disasm),
            instructions(&session.handle_disasm("m/f")),
            "/disasm {arg}: {disasm}"
        );
        assert_eq!(returns(&disasm), 1, "/disasm {arg}: {disasm}");
    }

    session
        .eval("(defn f [:primitives/Int n] (primitives/mul-i64 n 3))")
        .unwrap();
    for (command, response) in [
        ("/clif", session.handle_clif("f")),
        ("/disasm", session.handle_disasm("f")),
    ] {
        assert!(
            response.starts_with("Error:")
                && response.contains("m/f")
                && response.contains("user/f"),
            "{command} f names both definitions: {response}"
        );
        assert_eq!(functions(&response), 0, "{command} f: {response}");
        assert_eq!(returns(&response), 0, "{command} f: {response}");
    }
    session.shutdown();
}

/// The live target of `name`'s body compiled at `ty`.
fn target_at(session: &CompilerSession, name: &str, ty: &str) -> CallableTarget {
    let written = session.written_type(ty).unwrap();
    name_live_bodies(&session.shared, &owner_named(name))
        .into_iter()
        .find(|body| body.ty == written)
        .unwrap_or_else(|| panic!("{name} has a body at {ty}"))
        .target
}

// spec: repl/spec/03-slash-commands.md §3.10 — the refusal of restored code
// is the selected body's: a sibling restored from the object cache neither
// blocks a current selected body nor is shown; selecting it is refused,
// naming the cache. `/info`'s size line still reads the owner's own bodies.
#[test]
fn a_restored_sibling_does_not_block_a_current_selection() {
    let root = tempfile::tempdir().unwrap();
    let mut session = several_bodies_session(root.path());
    let linker = Arc::new(cranelisp_backend::cache::linker::Linker::new().unwrap());
    for (name, ty) in [("idt", INT_TO_INT), ("f", INT_TO_INT)] {
        let target = target_at(&session, name, ty);
        install_owner(&session, &target, crate::code::Code::linker(linker.clone()));
    }
    for (name, current, restored) in [
        ("idt", FLOAT_TO_FLOAT, INT_TO_INT),
        ("f", INT_INT_TO_INT, INT_TO_INT),
    ] {
        let arg = format!(":{current} {name}");
        let clif = session.handle_clif(&arg);
        assert_eq!(functions(&clif), 1, "/clif {arg}: {clif}");
        let arg = format!(":{restored} {name}");
        let clif = session.handle_clif(&arg);
        assert!(
            clif.contains("restored from the object cache") && functions(&clif) == 0,
            "/clif {arg}: {clif}"
        );
    }
    let arg = format!(":{FLOAT_TO_FLOAT} idt");
    let disasm = session.handle_disasm(&arg);
    assert_eq!(returns(&disasm), 1, "/disasm {arg}: {disasm}");
    let info = session.handle_info("f");
    assert!(
        info.contains("? bytes (restored from the object cache)"),
        "/info f: {info}"
    );
    session.shutdown();
}

// spec: design/int/int.md §4.3.2 — a stale piece is refused for its own
// body only: a stale sibling neither blocks a current selected body nor is
// shown in its place. `/info`'s size line still reads the owner's bodies.
#[test]
fn a_stale_sibling_does_not_block_a_current_selection() {
    let root = tempfile::tempdir().unwrap();
    let mut session = several_bodies_session(root.path());
    for (name, ty) in [("idt", INT_TO_INT), ("f", INT_TO_INT)] {
        let target = target_at(&session, name, ty);
        install_without_the_writer(&session, &target);
    }
    for (name, current, stale) in [
        ("idt", FLOAT_TO_FLOAT, INT_TO_INT),
        ("f", INT_INT_TO_INT, INT_TO_INT),
    ] {
        let arg = format!(":{current} {name}");
        let clif = session.handle_clif(&arg);
        assert_eq!(functions(&clif), 1, "/clif {arg}: {clif}");
        let arg = format!(":{stale} {name}");
        let clif = session.handle_clif(&arg);
        assert!(
            clif.contains(&format!("no CLIF IR available for '{arg}'")),
            "/clif {arg}: {clif}"
        );
    }
    let arg = format!(":{FLOAT_TO_FLOAT} idt");
    assert_eq!(returns(&session.handle_disasm(&arg)), 1, "/disasm {arg}");
    let info = session.handle_info("f");
    assert!(
        info.lines().any(|line| line.trim() == "? bytes"),
        "/info f: {info}"
    );
    session.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.10 — `/disasm` with a type
// qualifier shows the selected instance's code and not its sibling's: the
// `String` instance of `sec` releases its unused argument, the `Int` one
// does not.
#[test]
fn a_type_qualifier_selects_that_bodys_disassembly() {
    let root = tempfile::tempdir().unwrap();
    let mut session = repl_session(root.path());
    for form in [r#"(defn sec [x y] y)"#, "(sec 1 2)", r#"(sec "a" "b")"#] {
        session.eval(form).unwrap();
    }
    let int = "(Fn [primitives/Int primitives/Int] primitives/Int)";
    let string = "(Fn [primitives/String primitives/String] primitives/String)";
    let disasm_at = |ty: &str| {
        let body = body_at(&session, "sec", ty);
        cranelisp_backend::produce_disasm(&body, &session.shared.symbol_tables).unwrap()
    };
    let (int_code, string_code) = (
        instructions(&disasm_at(int)),
        instructions(&disasm_at(string)),
    );
    assert_ne!(int_code, string_code, "the instances' code differs");
    for (ty, expected) in [(int, &int_code), (string, &string_code)] {
        let arg = format!(":{ty} sec");
        let disasm = session.handle_disasm(&arg);
        assert_eq!(&instructions(&disasm), expected, "/disasm {arg}: {disasm}");
    }
    session.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.10 — control: a name with exactly
// one concrete body shows it, bare, module-qualified and type-qualified.
#[test]
fn a_single_body_shows_its_code() {
    let root = tempfile::tempdir().unwrap();
    let mut session = several_bodies_session(root.path());
    for arg in [
        "aa".to_string(),
        "user/aa".to_string(),
        format!(":{INT_TO_INT} aa"),
    ] {
        let clif = session.handle_clif(&arg);
        assert!(
            clif.starts_with(&format!("; clif ir for {arg}\n")),
            "{clif}"
        );
        assert_eq!(functions(&clif), 1, "/clif {arg}: {clif}");
        assert_eq!(returns(&session.handle_disasm(&arg)), 1, "/disasm {arg}");
    }
    session.shutdown();
}

const STRING_TO_STRING: &str = "(Fn [primitives/String] primitives/String)";

/// A session where bare `f` names two definitions, both imported and
/// compiled: `ints/f` at `Int` and `strings/f` as `strings_defn` defines it.
fn two_definitions_session(root: &std::path::Path, strings_defn: &str) -> CompilerSession {
    std::fs::write(
        root.join("ints.cl"),
        "(defn f [:primitives/Int n] (primitives/add-i64 n 1))\n",
    )
    .unwrap();
    std::fs::write(root.join("strings.cl"), format!("{strings_defn}\n")).unwrap();
    let mut session = repl_session(root);
    for form in ["(import [ints [f]])", "(import [strings [f]])"] {
        session.eval(form).unwrap();
    }
    session
}

// spec: repl/spec/03-slash-commands.md §3.10, S126 Phase 3 gate
// "Introspection selection" — when a bare name denotes several definitions,
// the type qualifier is applied across all of their bodies: a type that names
// exactly one body shows that body, whichever definition owns it.
#[test]
fn a_type_qualifier_selects_across_definitions() {
    let root = tempfile::tempdir().unwrap();
    let mut session = two_definitions_session(root.path(), "(defn f [:primitives/String s] s)");
    for (ty, owner) in [(INT_TO_INT, "ints/f"), (STRING_TO_STRING, "strings/f")] {
        let arg = format!(":{ty} f");
        let expected = session.handle_clif(owner);
        let expected = expected
            .strip_prefix(&format!("; clif ir for {owner}\n"))
            .unwrap_or_else(|| panic!("/clif {owner}: {expected}"))
            .to_string();
        let clif = session.handle_clif(&arg);
        assert!(
            clif.starts_with(&format!("; clif ir for {arg}\n")) && clif.ends_with(&expected),
            "/clif {arg} shows {owner}'s body: {clif}"
        );
        let disasm = session.handle_disasm(&arg);
        assert_eq!(
            instructions(&disasm),
            instructions(&session.handle_disasm(owner)),
            "/disasm {arg} shows {owner}'s body: {disasm}"
        );
        assert_eq!(returns(&disasm), 1, "/disasm {arg}: {disasm}");
    }
    session.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.10, S126 Phase 3 gate
// "Introspection selection" — an unqualified name denoting several
// definitions is refused, listing every body by its type as a pasteable
// command; where the type alone picks out one body, the line is not
// module-qualified.
#[test]
fn an_ambiguous_name_lists_its_bodies_by_type() {
    let root = tempfile::tempdir().unwrap();
    let mut session = two_definitions_session(root.path(), "(defn f [:primitives/String s] s)");
    for (command, response) in [
        ("/clif", session.handle_clif("f")),
        ("/disasm", session.handle_disasm("f")),
    ] {
        assert!(response.starts_with("Error:"), "{command} f: {response}");
        for ty in [INT_TO_INT, STRING_TO_STRING] {
            assert!(
                response
                    .lines()
                    .any(|line| line.trim() == format!("{command} :{ty} f")),
                "{command} f lists the body at {ty}: {response}"
            );
        }
        assert_eq!(functions(&response), 0, "{command} f: {response}");
        assert_eq!(returns(&response), 0, "{command} f: {response}");
    }
    session.shutdown();
}

// spec: repl/spec/03-slash-commands.md §3.10, S126 Phase 3 gate
// "Introspection selection" — two definitions with bodies of the same type:
// the type qualifier identifies no single body, so the name stays refused,
// qualified or not, and each listed command adds the module qualification
// that picks out its body.
#[test]
fn same_typed_definitions_are_refused_and_listed_by_module() {
    let root = tempfile::tempdir().unwrap();
    let mut session = two_definitions_session(
        root.path(),
        "(defn f [:primitives/Int n] (primitives/mul-i64 n 3))",
    );
    for arg in ["f".to_string(), format!(":{INT_TO_INT} f")] {
        for (command, response) in [
            ("/clif", session.handle_clif(&arg)),
            ("/disasm", session.handle_disasm(&arg)),
        ] {
            assert!(
                response.starts_with("Error:"),
                "{command} {arg}: {response}"
            );
            for owner in ["ints/f", "strings/f"] {
                assert!(
                    response
                        .lines()
                        .any(|line| line.trim() == format!("{command} :{INT_TO_INT} {owner}")),
                    "{command} {arg} lists {owner} by type: {response}"
                );
            }
            assert_eq!(functions(&response), 0, "{command} {arg}: {response}");
            assert_eq!(returns(&response), 0, "{command} {arg}: {response}");
        }
    }
    session.shutdown();
}
