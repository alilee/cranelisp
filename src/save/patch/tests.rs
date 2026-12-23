use super::*;

fn module() -> ModuleFullPath {
    ModuleFullPath::from("user")
}

fn flat(text: &str) -> String {
    cranelisp_frontend::parse(text).unwrap()[0].format_flat()
}

fn entry(name: &str, text: &str) -> Entry {
    Entry {
        keys: vec![Symbol::from(name)],
        text: text.to_string(),
        form: flat(text),
        typed: true,
        from_file: false,
        generated: false,
        superseded: Vec::new(),
        macros_used: Vec::new(),
    }
}

fn patched(old: &str, list: &[Entry]) -> Result<String, String> {
    let declared = Declared {
        platforms: Vec::new(),
        mods: &[],
        imports: Vec::new(),
        exports: &[],
    };
    let resolve = |key: &EntryKey| match key {
        EntryKey::Name(name) => Some(name.clone()),
        EntryKey::Impl(_) => None,
    };
    patch(old, list, &declared, &module(), &resolve)
}

// spec: repl/spec/15-session-persistence.md §15.2.1 — row 13, its last leg: a
// text the session rendered from an equal form was not typed, and does not
// replace the form; the same text typed does.
#[test]
fn a_rendered_text_never_replaces_an_equal_form() {
    let old = "(defn b []\n  ; INNER\n  2)\n";
    let mut rendered = entry("b", "(defn b [] 2)");
    rendered.typed = false;
    rendered.from_file = true;
    assert_eq!(patched(old, &[rendered.clone()]).unwrap(), old);
    rendered.typed = true;
    assert_eq!(patched(old, &[rendered]).unwrap(), "(defn b [] 2)\n");
}

// spec: spec/09-macros.md §9.6.1; repl/spec/15-session-persistence.md §15.4 —
// row 15, its twin: a call whose record names no superseded form, over a file
// that still defines its name, is refused.
#[test]
fn a_takeover_with_nothing_superseded_is_refused() {
    let old = "(defn f [] 1)\n(defmacro make [] `(defn f [] 2))\n";
    let mut call = entry("f", "(make)");
    call.generated = true;
    call.macros_used = vec![Symbol::from("make")];
    let make = entry("make", "(defmacro make [] `(defn f [] 2))");
    let refusal = patched(old, &[make.clone(), call.clone()]).unwrap_err();
    assert!(refusal.contains("still defines `f`"), "{refusal}");
    call.superseded = vec![flat("(defn f [] 1)")];
    assert_eq!(
        patched(old, &[make, call]).unwrap(),
        "\n(defmacro make [] `(defn f [] 2))\n\n(make)\n"
    );
}

// spec: repl/spec/15-session-persistence.md §15.4 — an entry read from the
// file that the file does not hold is refused, never written a second time.
#[test]
fn an_entry_from_the_file_that_is_not_there_is_refused() {
    let mut gone = entry("g", "(defn g [] 1)");
    gone.from_file = true;
    let refusal = patched("(defn f [] 1)\n", &[gone]).unwrap_err();
    assert!(refusal.contains("`g` was read from the file"), "{refusal}");
}

const OLD: &str = "; HEAD-NOTE\n\n; ABOVE\n(defn a [] 1) ; BESIDE\n(defn orphan [] 9)\n\n(defmacro two [] `2)\n(defn b [] (two))\n(begin (defn c [] 3))\n";

fn list() -> Vec<Entry> {
    let mut b = entry("b", "(defn b [] (two))");
    b.macros_used = vec![Symbol::from("two")];
    vec![
        entry("a", "(defn a [] 1)"),
        entry("two", "(defmacro two [] `2)"),
        b,
        entry("c", "(defn c [] 3)"),
        entry("d", "(defn d [] 4)"),
    ]
}

// spec: repl/spec/15-session-persistence.md §15.4 — row 23: the check refuses
// each planted text for the reason it names, and accepts the right one.
#[test]
fn the_check_refuses_each_planted_text_for_its_reason() {
    let right = format!("{OLD}\n(defn d [] 4)\n");
    assert_eq!(check(OLD, &right, &list(), &module()), Ok(()));
    assert_eq!(patched(OLD, &list()).as_deref(), Ok(right.as_str()));
    let planted = [
        (
            "a lost form",
            right.replace("(defn a [] 1)", ""),
            "`a` would not stand once",
        ),
        (
            "a form whose going nothing recorded",
            right.replace("(defn orphan [] 9)\n", ""),
            "nothing recorded what replaced it",
        ),
        (
            "a changed form no entry holds",
            right.replace("(defn orphan [] 9)", "(defn orphan [] 10)"),
            "no entry holds it",
        ),
        (
            "a lost comment",
            right.replace(" ; BESIDE", ""),
            "text outside the forms",
        ),
        (
            "a comment moved",
            right.replace(
                "; ABOVE\n(defn a [] 1) ; BESIDE\n",
                "(defn a [] 1) ; BESIDE\n; ABOVE\n",
            ),
            "text outside the forms",
        ),
        (
            "a form twice",
            right.replace("(defn a [] 1) ;", "(defn a [] 1) (defn a [] 1) ;"),
            "`a` would not stand once",
        ),
        (
            "a function before its macro",
            right.replace(
                "(defmacro two [] `2)\n(defn b [] (two))",
                "(defn b [] (two))\n(defmacro two [] `2)",
            ),
            "before the macro `two`",
        ),
        (
            "a lost begin",
            right.replace("(begin (defn c [] 3))", "(defn c [] 3)"),
            "`begin`",
        ),
        (
            "an added begin",
            right.replace("\n(defn d [] 4)\n", "\n(begin (defn d [] 4))\n"),
            "`begin`",
        ),
        (
            "a changed preamble",
            right.replace("; HEAD-NOTE", "; HEAD-NOTES"),
            "its preamble would change",
        ),
    ];
    for (what, text, reason) in planted {
        let refusal = check(OLD, &text, &list(), &module()).expect_err(what);
        assert!(refusal.contains(reason), "{what}: {refusal}");
    }
}

// spec: spec/09-macros.md §9.6.1 — review e0fbc29c: a text in which a name a
// macro call now owns is still defined by a written form is refused before it
// is written; the next start would refuse the redefinition.
#[test]
fn the_check_refuses_a_name_a_call_owns_written_beside_it() {
    let old = "(defn f [] 1)\n(defmacro mk [] `(defn g [] 2))\n(mk)\n";
    let new_mk = "(defmacro mk [] `(begin (defn f [] 3) (defn g [] 4)))";
    let mut call = entry("f", "(mk)");
    call.keys.push(Symbol::from("g"));
    call.generated = true;
    call.superseded = vec![flat("(defn f [] 1)")];
    call.macros_used = vec![Symbol::from("mk")];
    let list = [entry("mk", new_mk), call];
    let kept = old.replace("(defmacro mk [] `(defn g [] 2))", new_mk);
    let refusal = check(old, &kept, &list, &module()).unwrap_err();
    assert!(
        refusal.contains("`f`") && refusal.contains("twice"),
        "{refusal}"
    );
    let right = kept.replace("(defn f [] 1)", "");
    assert_eq!(check(old, &right, &list, &module()), Ok(()));
    assert_eq!(patched(old, &list).as_deref(), Ok(right.as_str()));
}

// spec: spec/09-macros.md §9.12.1 — row 30's twin: a macro redefined in
// source order is accepted; a second `defn` of one name, or a second
// `defmacro` the old text lacked, is refused "defined twice".
#[test]
fn the_check_counts_definitions_per_name_in_source_order() {
    let old = "(defmacro k [] '1)\n(defn first [] (k))\n(defmacro k [] '2)\n(defn second [] (k))\n";
    let list = [
        entry("k", "(defmacro k [] '2)"),
        entry("fresh", "(defn fresh [] 7)"),
    ];
    let new = format!("{old}\n(defn fresh [] 7)\n");
    assert_eq!(check(old, &new, &list, &module()), Ok(()));
    assert_eq!(patched(old, &list).as_deref(), Ok(new.as_str()));
    let twice = |new: &str, list: &[Entry]| {
        let refusal = check(old, new, list, &module()).unwrap_err();
        assert!(refusal.contains("defined twice"), "{refusal}");
    };
    twice(
        &format!("(defn fresh [] 6)\n{new}"),
        &[entry("fresh", "(defn fresh [] 7)")],
    );
    twice(&format!("(defmacro k [] '0)\n{new}"), &list);
}
