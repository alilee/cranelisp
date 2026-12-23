//! The rows TM4 and TM5 of `design/typecheck/traits.md` §3.1, and the
//! wildcard import of TM2: the key of an implementation's method ends with
//! its trait's module, as the binary reads it and as the cache stores it.

use std::path::Path;

use cranelisp_types::{CallableOrigin, FQSymbol, ModuleFullPath};

use crate::session_v4::cached_start_tests::{Cache, answer, close, prompt};

const Z: &str = "(deftrait Z (zz [self] primitives/Int))\n";

fn implementation(add: i64) -> String {
    format!("(impl Z primitives/Int (defn zz [x] (primitives/add-i64 x {add})))\n")
}

fn write(root: &Path, module: &str, source: &str) {
    std::fs::write(root.join(format!("{module}.cl")), source).unwrap();
}

// spec: repl/spec/03-slash-commands.md (`/refs`) — row TM4: a method's base
// name is its trait and method alone, for both readers of the key, whatever
// module the trait is of.
#[test]
fn the_base_name_of_a_methods_key_holds_no_module() {
    let root = tempfile::tempdir().unwrap();
    write(root.path(), "b", Z);
    let mut s = prompt(root.path(), Cache::On);
    for turn in [
        "(import [b [*]])",
        "(defn f [x] x)",
        "(impl Z primitives/Int (defn zz [x] (primitives/add-i64 (f x) 1)))",
    ] {
        answer(&mut s, turn).unwrap();
    }
    let user = ModuleFullPath::from("user");
    let key = {
        let table = s.shared.symbol_tables.get(&user).unwrap();
        let method = table.all_symbols().find(|(_, binding)| {
            binding
                .callable()
                .is_some_and(|c| matches!(c.origin, CallableOrigin::TraitMethod { .. }))
        });
        method.expect("precondition: the method's body").0.clone()
    };
    assert_eq!(key.as_ref(), "Z.zz$primitives/Int$b");
    let key = FQSymbol {
        module: user.clone(),
        symbol: key,
    };
    let base = FQSymbol {
        module: user.clone(),
        symbol: "Z.zz".into(),
    };
    assert_eq!(crate::redefine::base_fq(&key), base);
    assert_eq!(
        crate::redefine::base_fq_from_tables(&s.shared.symbol_tables, &key),
        base
    );
    assert_eq!(s.collect_referers(&user, "f", false), ["user/Z.zz"]);
    s.shutdown();
}

// spec: spec/07-traits.md §7.3; spec/08-modules.md §8.3 — row TM2 at the
// prompt: two modules implement, for one type, two traits that share their
// name and their method's. Both are imported by wildcard, fresh and from the
// cache, and each trait's method answers as its own.
#[test]
fn implementations_of_two_traits_of_one_name_are_imported_together() {
    let root = tempfile::tempdir().unwrap();
    for (home, module, add) in [("a", "m", 10), ("b", "n", 20)] {
        write(root.path(), home, Z);
        let source = format!(
            "(import [{home} [Z zz]])\n{}(defn {module}1 [] ({home}/zz 1))\n",
            implementation(add)
        );
        write(root.path(), module, &source);
    }
    for leg in ["fresh", "cached"] {
        let mut s = prompt(root.path(), Cache::On);
        for turn in ["(import [m [*]])", "(import [n [*]])"] {
            assert_eq!(answer(&mut s, turn), Ok(0), "{leg}: {turn}");
        }
        for (call, value) in [
            ("(m1)", 11),
            ("(n1)", 21),
            ("(a/zz 1)", 11),
            ("(b/zz 1)", 21),
        ] {
            assert_eq!(answer(&mut s, call), Ok(value), "{leg}: {call}");
        }
        close(s);
        let _ = std::fs::remove_file(root.path().join("user.cl"));
    }
}

/// The last schema whose tables hold an implementation's method under a key
/// without the trait's module.
const BARE_KEY_SCHEMA: u32 = 49;

/// Put the method `key` of `module`'s stored table and object under `old`, as
/// the schema before stored it.
fn store_under(root: &Path, module: &str, key: &str, old: &str) {
    let cache = root.join(".cranelisp-cache");
    let path = cache.join(format!("{module}.meta.json"));
    let meta = std::fs::read_to_string(&path).unwrap();
    assert!(meta.contains(&format!("\"{key}\"")), "precondition: {key}");
    let meta = meta.replace(key, old);
    assert!(meta.contains(&format!("\"{old}\"")) && !meta.contains(key));
    std::fs::write(&path, meta).unwrap();

    // The object's symbol holds the key and its length. A shorter one ends
    // sooner in the same place.
    let symbol = |key: &str| format!("fn{}_{key}\0", key.len()).into_bytes();
    let path = cache.join(format!("{module}.o"));
    let mut object = std::fs::read(&path).unwrap();
    let (new, mut bare) = (symbol(key), symbol(old));
    bare.resize(new.len(), 0);
    let at: Vec<usize> = (0..object.len() - new.len())
        .filter(|at| object[*at..].starts_with(&new))
        .collect();
    assert!(!at.is_empty(), "precondition: the object defines {key}");
    for at in at {
        object[at..at + new.len()].copy_from_slice(&bare);
    }
    std::fs::write(&path, object).unwrap();
}

// spec: spec/07-traits.md §7.3; design/int/int.md §7 — row TM5: a table
// stored with its object under the old key is refused as stale and its module
// compiled again, so a call of the method from another module answers.
// Control: the same files under this schema are read, and that call does not
// answer.
#[test]
fn a_stored_table_with_the_old_method_key_is_stale() {
    for schema in [Some(BARE_KEY_SCHEMA), None] {
        let root = tempfile::tempdir().unwrap();
        write(root.path(), "b", &format!("{Z}{}", implementation(7)));
        let mut s = prompt(root.path(), Cache::On);
        assert_eq!(answer(&mut s, "(b/zz 1)"), Ok(8));
        close(s);
        let _ = std::fs::remove_file(root.path().join("user.cl"));
        store_under(
            root.path(),
            "b",
            "Z.zz$primitives/Int$b",
            "Z.zz$primitives/Int",
        );
        if let Some(schema) = schema {
            let path = root.path().join(".cranelisp-cache/b.meta.json");
            let mut meta: serde_json::Value =
                serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
            meta["schema_version"] = schema.into();
            std::fs::write(&path, meta.to_string()).unwrap();
        }

        let mut s = prompt(root.path(), Cache::On);
        let called = answer(&mut s, "(b/zz 1)");
        let read = s.shared.scheduler.is_cached_module(&"b".into());
        match schema {
            Some(_) => assert_eq!((called, read), (Ok(8), false)),
            None => {
                assert!(read, "control: the table is read");
                let error = called.unwrap_err();
                assert!(
                    error.contains("`b/Z.zz$primitives/Int$b` is selected and has no type"),
                    "control: {error}"
                );
            }
        }
        s.shutdown();
    }
}
