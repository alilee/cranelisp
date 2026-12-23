//! The compiler's own names are the ones `cranelisp-types` mints, and a name a
//! program writes is never one of them (`design/arch/interfaces.md` row XN-1).

use cranelisp_types::{
    EXPRESSION_WRAPPER, Symbol, TopLevel, is_macro_clause_name, macro_clause_name,
};

use super::dispatch_test_support::{Legs, accepted, binding, refusal};
use super::test_support::tc_with_prims;

const TYPES: &str = "(deftype (Opt a) Non (Som [:a v]))\n\
     (deftype (Either a b) (Lft [:a l]) (Rgt [:b r]))\n";

/// What checking `program` gives when its `NAME` is `name`: the refusal, or
/// every key of the table with its type and whether it has compiled code. The
/// name itself is written back as `NAME`.
fn outcome(program: &str, name: &str) -> Result<Vec<String>, String> {
    let source = format!("{TYPES}{}", program.replace("NAME", name));
    let forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
            .expect("build");
    let mut tc = tc_with_prims();
    let back = |text: String| text.replace(name, "NAME");
    match tc.check_program_self(&forms) {
        Err(error) => Err(back(error.message().to_string())),
        Ok(_) => {
            let table = tc.symbol_table();
            let mut keys: Vec<String> = table
                .all_symbols()
                .map(|(key, binding)| {
                    let ty = binding.callable().map(|c| c.arm.scheme.ty.to_string());
                    back(format!("{key} {ty:?} {}", binding.codegen_view().is_some()))
                })
                .collect();
            keys.sort();
            Ok(keys)
        }
    }
}

// spec: spec/01-lexical.md §1.4.9 — a program's own function named as the
// compiler once named the REPL's wrapper, or a macro's clause, is checked as
// the same function under any other name.
#[test]
fn a_program_function_of_an_old_compiler_name_is_ordinary() {
    let mut legs = Legs::default();
    for name in ["__expr", "__macro_f", "__macro_m_clause_0"] {
        for (what, program, accepts) in [
            (
                "a template is instantiated for its caller",
                "(defn NAME [x] x)\n(defn u [] (primitives/add-i64 (NAME 1) 2))",
                true,
            ),
            (
                "an open result stays a template",
                "(defn NAME [] (Lft 1))",
                true,
            ),
            (
                "a parameter's type is the caller's to choose",
                "(defn NAME [x] (let [y x] y))",
                true,
            ),
            (
                "an ambiguous value names the function",
                "(defn NAME [] (let [r Non] 1))",
                false,
            ),
            (
                "an undefined name has the plain message",
                "(defn NAME [] helper)",
                false,
            ),
        ] {
            legs.run(format!("{name}: {what}"), || {
                let plain = outcome(program, "plain-name");
                assert_eq!(plain.is_ok(), accepts, "{plain:?}");
                assert_eq!(outcome(program, name), plain);
            });
        }
    }
    legs.finish();
}

// spec: spec/03-types.md §3.11.2 — an expression's wrapper runs now: an open
// result is given a concrete view, a displayed value is not, and no message
// names the wrapper.
#[test]
fn the_expression_wrapper_is_the_one_types_names() {
    let has_view = |expression: &str| {
        let tc = accepted(&format!("{TYPES}{expression}"));
        binding(&tc, EXPRESSION_WRAPPER).codegen_view().is_some()
    };
    assert!(has_view("(Lft 1)"), "run, so compiled");
    assert!(!has_view("Non"), "displayed, so a template");

    // The second has an open result, which would hide `r` in a definition.
    for expression in ["(let [r Non] 1)", "(let [r Non] r)"] {
        let (message, _) = refusal(&format!("{TYPES}{expression}"));
        assert!(
            message.starts_with("ambiguous type; add a `:Type` annotation"),
            "{message}"
        );
        assert!(!message.contains(EXPRESSION_WRAPPER), "{message}");
    }
}

// spec: spec/09-macros.md §9.2.5 — an undefined name in a macro clause's body is
// explained by the rule for macro bodies, and the clause's key is not shown.
#[test]
fn a_macro_clause_is_known_by_the_key_types_mints() {
    let message_under = |name: Symbol| {
        let forms = cranelisp_frontend::parse("(defn c [] helper)").expect("parse");
        let mut forms = cranelisp_frontend::build_forms(&forms).expect("build");
        let [TopLevel::Defn(clause)] = forms.as_mut_slice() else {
            panic!("one definition");
        };
        clause.name = name;
        match tc_with_prims().check_program_self(&forms) {
            Ok(_) => panic!("accepted"),
            Err(error) => error.message().to_string(),
        }
    };
    for index in [0, 3] {
        let key = macro_clause_name("make-def-name", index);
        assert!(is_macro_clause_name(&key));
        let message = message_under(key.clone());
        assert!(message.contains("same-module non-macro"), "{message}");
        assert!(message.contains("`helper`"), "{message}");
        assert!(!message.contains(key.as_ref()), "{message}");
    }
    let plain = message_under(Symbol::from("macro-clause"));
    assert_eq!(plain, "undefined variable: helper");
}
