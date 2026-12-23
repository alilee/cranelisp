//! Rows RS1–RS9 of `design/typecheck/traits.md` §7.0.6: an implementation is
//! selected by the method's own type at the use, whether the method is called,
//! partly applied or used as a value.

use cranelisp_types::Type;

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::{symbol_names_containing, tc_with_prims_and_option};

/// Each method is implemented for `Int`, `String` and generically.
const WORLD: &str = "(deftype (Opt a) Nn (Sm [:a v]))\n\
     (deftrait R (zed [] self))\n\
     (deftrait K (kk [:primitives/Int a :primitives/Int b] self))\n\
     (deftrait P (pp [:primitives/Int n] (Fn [self] primitives/Int)))\n\
     (deftrait O (opt [:primitives/Int n] (primitives/Option self)))\n\
     (deftrait S (sh [self] primitives/Int))\n\
     (deftrait N (nst [:(Opt self) x] primitives/Int))\n\
     (deftrait (F f) (fm [:(Fn [a] b) g :(f a) x] (f b)))\n\
     (impl R primitives/Int (defn zed [] 5))\n\
     (impl R primitives/String (defn zed [] \"z\"))\n\
     (impl R (Opt a) (defn zed [] Nn))\n\
     (impl K primitives/Int (defn kk [a b] b))\n\
     (impl K primitives/String (defn kk [a b] \"k\"))\n\
     (impl K (Opt a) (defn kk [a b] Nn))\n\
     (impl P primitives/Int (defn pp [n] (fn [s] (primitives/add-i64 s n))))\n\
     (impl P primitives/String (defn pp [n] (fn [s] (primitives/str-len s))))\n\
     (impl O primitives/Int (defn opt [n] (primitives/Some n)))\n\
     (impl O primitives/String (defn opt [n] (primitives/Some \"o\")))\n\
     (impl S primitives/Int (defn sh [s] s))\n\
     (impl S primitives/String (defn sh [s] 2))\n\
     (impl N primitives/Int (defn nst [x] 3))\n\
     (impl N primitives/String (defn nst [x] 4))\n\
     (impl (F f) (F Opt) (defn fm [g x] (match x [Nn Nn (Sm v) (Sm (g v))])))\n\
     (defn call0 [f] (f))\n\
     (defn call1 [f] (f 2))\n\
     (defn ap [f :primitives/Int n] (f n))\n\
     (defn five [] 5)\n\
     (defn same [:a x :a y] x)\n\
     (defn use-str [:primitives/String s] (primitives/str-len s))\n\
     (defn use-bool [:primitives/Bool b] 1)\n\
     (defn unint [:(Opt primitives/Int) b] 1)\n\
     (defn some-str [:(primitives/Option primitives/String) b] 1)\n\
     (defn ov ([:primitives/Int x] x) ([:primitives/Bool x] 9))\n";

fn check(source: &str) -> Result<TestFixture, (String, String)> {
    let mut tc = tc_with_prims_and_option();
    let source = format!("{WORLD}{source}\n");
    let forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
            .expect("build");
    match tc.check_program_self(&forms) {
        Ok(_) => Ok(tc),
        Err(error) => {
            let span = error.span();
            let at = source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("<no source>");
            Err((error.message().to_string(), at.to_string()))
        }
    }
}

/// `value`, an `Int`, is accepted and each view of `u` that uses `method`
/// names the implementation for `ty`, and no other. Its twin, with the result
/// used as a `String`, is the mismatch.
fn selects(legs: &mut Legs, label: &str, extra: &str, value: &str, method: &str, ty: &str) {
    legs.run(label, || {
        let source = format!("{extra}(defn u [] {value})");
        let tc =
            check(&source).unwrap_or_else(|(message, at)| panic!("refused at `{at}`: {message}"));
        assert_eq!(result_of(&tc, "u"), Type::Int);
        assert_every_view_is_dispatched(label, &tc);
        let owner = if extra.is_empty() {
            "u".to_string()
        } else {
            let names = symbol_names_containing(&tc, "(test/g [");
            assert_eq!(names.len(), 1, "one instance: {names:?}");
            names[0].clone()
        };
        let named = format!("{:?}", carriers_of(&tc, &owner));
        assert!(named.contains(&format!("{method}${ty}")), "{named}");
        for other in ["primitives/Int", "primitives/String", "test/Opt"] {
            assert!(
                other == ty || !named.contains(&format!("{method}${other}")),
                "also names {other}: {named}"
            );
        }
    });
    legs.run(format!("{label}, twin"), || {
        let source = format!("{extra}(defn u [] (use-str {value}))");
        let (message, at) = check(&source).err().expect("accepted");
        assert_string_int_mismatch(label, &message);
        assert!(
            !message.contains("ambiguous") && !message.contains("internal"),
            "{message}"
        );
        assert!(source.contains(&at), "at `{at}`: {message}");
    });
}

const INT: &str = "primitives/Int";
const STRING: &str = "primitives/String";

// spec: spec/07-traits.md §7.4.1, §7.6 — RS1, RS2: a method used as a value
// is the implementation's at the type its uses fix.
#[test]
fn rs1_rs2_a_result_receiver_is_read_from_the_values_type() {
    let mut legs = Legs::default();
    const INSTANCE: &str = "(defn g [x] (let [f zed] (same x (f))))\n";
    for (label, extra, shape) in [
        ("bound", "", "(let [f zed] {use}(f)))"),
        ("passed", "", "{use}(call0 zed))"),
        ("annotated", "", "(let [f :(Fn [] {ty}) zed] {use}(f)))"),
        ("in an instance", INSTANCE, "{use}(g {value}))"),
    ] {
        for (ty, use_, value) in [
            (INT, "(primitives/add-i64 1 ", "3"),
            (STRING, "(use-str ", "\"s\""),
        ] {
            let value = shape
                .replace("{use}", use_)
                .replace("{ty}", ty)
                .replace("{value}", value);
            selects(
                &mut legs,
                &format!("{label} at {ty}"),
                extra,
                &value,
                "R.zed",
                ty,
            );
        }
    }
    selects(
        &mut legs,
        "in an `if` branch",
        "",
        "(let [f (if true zed five)] (primitives/add-i64 1 (f)))",
        "R.zed",
        INT,
    );
    for (label, value) in [
        ("opt bound", "(let [f opt] (some-str (f 1)))"),
        ("opt passed", "(some-str (call1 opt))"),
        ("opt called", "(some-str (opt 1))"),
    ] {
        selects(&mut legs, label, "", value, "O.opt", STRING);
    }
    legs.finish();
}

// spec: spec/05-definitions.md §5.1; spec/07-traits.md §7.4.1 — RS3: a partial
// call is the implementation's at the type the remaining call fixes.
#[test]
fn rs3_a_partial_call_is_read_from_the_methods_type() {
    let mut legs = Legs::default();
    for (label, shape) in [
        ("immediate", "{use}((kk 1) 2))"),
        ("bound", "(let [f (kk 1)] {use}(f 2)))"),
        ("passed", "{use}(call1 (kk 1)))"),
    ] {
        for (ty, use_) in [(INT, "(primitives/add-i64 1 "), (STRING, "(use-str ")] {
            let value = shape.replace("{use}", use_);
            selects(
                &mut legs,
                &format!("{label} at {ty}"),
                "",
                &value,
                "K.kk",
                ty,
            );
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1 — RS4: a receiver inside the result is not
// the argument's type.
#[test]
fn rs4_a_receiver_inside_the_result_is_not_the_argument() {
    let mut legs = Legs::default();
    for (label, shape) in [
        ("passed", "((ap pp 3) {value})"),
        ("bound", "(let [f pp] ((f 3) {value}))"),
        ("called", "((pp 3) {value})"),
    ] {
        for (ty, value) in [(INT, "7"), (STRING, "\"abcd\"")] {
            let value = shape.replace("{value}", value);
            selects(
                &mut legs,
                &format!("{label} at {ty}"),
                "",
                &value,
                "P.pp",
                ty,
            );
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.3; spec/03-types.md §3.11.1 — RS5, RS6: a use
// with no implementation, two types or no type is refused at the use.
#[test]
fn rs5_rs6_a_wrong_or_unfixed_use_is_refused() {
    let mut legs = Legs::default();
    for (label, value, at, names) in [
        (
            "no impl, a value",
            "(let [f zed] (use-bool (f)))",
            "zed",
            ["no impl of trait", "Bool"],
        ),
        (
            "no impl, a partial call",
            "(let [f (kk 1)] (use-bool (f 2)))",
            "(kk 1)",
            ["no impl of trait", "Bool"],
        ),
        (
            "two types, a value",
            "(let [f zed] (primitives/add-i64 (use-str (f)) (f)))",
            "(primitives/add-i64 (use-str (f)) (f))",
            ["String", "Int"],
        ),
        (
            "two types, a partial call",
            "(let [f (kk 1)] (primitives/add-i64 (use-str (f 2)) (f 3)))",
            "(primitives/add-i64 (use-str (f 2)) (f 3))",
            ["String", "Int"],
        ),
        ("zed unfixed", "(let [f zed] 1)", "zed", ["ambiguous", ""]),
        (
            "kk unfixed",
            "(let [f (kk 1)] 1)",
            "(kk 1)",
            ["ambiguous", ""],
        ),
        (
            "pp unfixed",
            "(let [f pp] (let [g (f 3)] 1))",
            "pp",
            ["ambiguous", ""],
        ),
        (
            "pp called, unfixed",
            "(let [g (pp 3)] 1)",
            "(pp 3)",
            ["ambiguous", ""],
        ),
    ] {
        legs.run(label, || {
            let (message, found) = check(&format!("(defn u [] {value})"))
                .err()
                .expect("accepted");
            for name in names {
                assert!(message.contains(name), "names `{name}`: {message}");
            }
            assert!(!message.contains("internal"), "{message}");
            assert!(
                names[0] == "ambiguous" || !message.contains("ambiguous"),
                "{message}"
            );
            assert_eq!(found, at, "{message}");
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.3.5, §7.4.1 — RS7, RS8: the same when the
// cluster's drain decides the receiver, and for a generic implementation.
#[test]
fn rs7_rs8_a_drained_receiver_and_a_generic_implementation() {
    let mut legs = Legs::default();
    for (label, value, method, ty) in [
        (
            "zed drained",
            "(let [f zed] (if false (ov 3) (f)))",
            "R.zed",
            INT,
        ),
        (
            "kk drained",
            "(let [f (kk 1)] (if false (ov 3) (f 2)))",
            "K.kk",
            INT,
        ),
        (
            "zed generic",
            "(let [f zed] (unint (f)))",
            "R.zed",
            "test/Opt",
        ),
        (
            "zed generic, passed",
            "(unint (call0 zed))",
            "R.zed",
            "test/Opt",
        ),
        (
            "kk generic",
            "(let [f (kk 1)] (unint (f 2)))",
            "K.kk",
            "test/Opt",
        ),
        (
            "kk generic, immediate",
            "(unint ((kk 1) 2))",
            "K.kk",
            "test/Opt",
        ),
    ] {
        selects(&mut legs, label, "", value, method, ty);
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1, §7.9 — RS9, controls: receivers in a
// parameter, nested in one, in a saturated result, and a higher-kinded method.
#[test]
fn rs9_other_receivers_select_as_before() {
    let mut legs = Legs::default();
    for (label, value, method, ty) in [
        ("parameter, called", "(sh 3)", "S.sh", INT),
        (
            "parameter, a value",
            "(let [f sh] (f \"s\"))",
            "S.sh",
            STRING,
        ),
        ("nested, called", "(nst (Sm 3))", "N.nst", INT),
        (
            "nested, a value",
            "(let [f nst] (f (Sm \"s\")))",
            "N.nst",
            STRING,
        ),
        (
            "result, called",
            "(primitives/add-i64 1 (zed))",
            "R.zed",
            INT,
        ),
        ("result, all given", "(use-str (kk 1 2))", "K.kk", STRING),
        (
            "higher-kinded, called",
            "(unint (fm five1 (Sm 1)))",
            "F.fm",
            "test/Opt",
        ),
        (
            "higher-kinded, a value",
            "(let [f fm] (unint (f five1 (Sm 1))))",
            "F.fm",
            "test/Opt",
        ),
        (
            "higher-kinded, a partial call",
            "(let [f (fm five1)] (unint (f (Sm 1))))",
            "F.fm",
            "test/Opt",
        ),
    ] {
        let value = value.replace("five1", "(fn [:primitives/Int n] n)");
        selects(&mut legs, label, "", &value, method, ty);
    }
    legs.finish();
}
