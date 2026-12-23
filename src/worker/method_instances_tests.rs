//! The rows of `design/int/s130-src-defects.md` §23.6, step 1: a re-entered
//! `impl` replaces every live instance of its methods, in the same turn and in
//! the slots they have. They cover one module; an instance that another module
//! holds is §23.5's and no row here covers it.

use super::*;
use crate::redefine::{
    InstanceRematerializationPolicy as Policy, instance_rematerialization_policy,
};
use crate::session_v4::{CompilerSession, EvalResult, RunMode, SessionSettings};
use cranelisp_intrinsics::alloc::{HeapAdt, HeapClosure, alloc_count, dealloc_count};
use cranelisp_types::{Expr, FQSymbol, Mode};

const BOX: &str = "(deftype (Box a) (Bx [:a v]))";
const DECLARED: &str = "(deftrait G (gg [self] primitives/Int))";

fn session(root: &std::path::Path, forms: &[&str]) -> CompilerSession {
    let mut session = CompilerSession::new(
        SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        },
        root.to_path_buf(),
        "user",
    )
    .unwrap();
    session.set_lib_dirs(Vec::new());
    for form in forms {
        enter(&mut session, form);
    }
    session
}

fn enter(session: &mut CompilerSession, form: &str) {
    if let Err(error) = session.eval(form) {
        panic!("{form}: {error}");
    }
}

fn answer(session: &mut CompilerSession, source: &str) -> i64 {
    let mut result = session
        .eval(source)
        .unwrap_or_else(|error| panic!("{source}: {error}"))
        .unwrap_or_else(|| panic!("{source}: no result"));
    let value = result.value();
    result.release_program_result();
    value
}

fn user() -> ModuleFullPath {
    ModuleFullPath::from("user")
}

fn program(source: &str) -> Vec<TopLevel> {
    build_program_compat(&cranelisp_frontend::parse(source).unwrap()).unwrap()
}

fn prepare(session: &CompilerSession, source: &str) -> PreparedCommit {
    prepare_cluster_commit(
        &session.shared.symbol_tables,
        &session.shared.module_aliases,
        &session.shared.prelude_fallback,
        &user(),
        &program(source),
        &session.shared,
    )
    .unwrap()
    .unwrap()
    .unwrap()
    .0
}

fn is_method(binding: &Binding<crate::code::Code>) -> bool {
    matches!(
        binding.callable().map(|callable| &callable.origin),
        Some(CallableOrigin::TraitMethod { .. })
    )
}

/// The live instances of an implementation's method, each with its slot.
fn method_instances(session: &CompilerSession) -> Vec<(Symbol, usize)> {
    let table = session.shared.symbol_tables.get(&user()).unwrap();
    let mut found: Vec<_> = capture_mono_demands(&table)
        .into_iter()
        .filter(|instance| {
            let owner = callable_target_owner(&instance.link.template).unwrap();
            table.get(owner.symbol.as_ref()).is_some_and(is_method)
        })
        .map(|instance| {
            let binding = table.get(instance.prior_key.as_ref()).unwrap();
            let slot = binding.callable_got_slot().unwrap();
            (instance.prior_key, slot)
        })
        .collect();
    found.sort();
    found
}

fn retained(session: &CompilerSession) -> usize {
    session.shared.retained_code.lock().unwrap().len()
}

/// Everything a refused turn must leave: each binding, the word in each slot,
/// and the size of the retention pool.
fn live_state(session: &CompilerSession) -> (Vec<(String, Option<usize>)>, usize) {
    let table = session.shared.symbol_tables.get(&user()).unwrap();
    let mut bindings: Vec<_> = table
        .all_symbols()
        .filter(|(name, _)| !crate::redefine::is_gate_exempt_internal(name.as_ref()))
        .map(|(name, binding)| {
            let word = binding
                .callable_got_slot()
                .map(|slot| table.got.load_slot(slot) as usize);
            (format!("{name}: {binding:?}"), word)
        })
        .collect();
    bindings.sort();
    drop(table);
    (bindings, retained(session))
}

// spec: repl/spec/18-redefinition.md §§18.1, 18.7 — row 1: two bindings of an
// implementation's method take the same-type policy. Twins: a plain function's
// two answers, and no answer for a trait's own method declaration or for a
// constructor.
#[test]
fn an_implementations_method_takes_the_same_type_policy() {
    let root = tempfile::tempdir().unwrap();
    let before = session(
        root.path(),
        &[
            BOX,
            DECLARED,
            "(impl G (Box a) (defn gg [b] 1))",
            "(defn f [x] x)",
        ],
    );
    let other = tempfile::tempdir().unwrap();
    let after = session(
        other.path(),
        &[
            BOX,
            DECLARED,
            "(impl G (Box a) (defn gg [b] 2))",
            "(defn f [x] 1)",
        ],
    );
    let binding = |session: &CompilerSession, name: &str| {
        let table = session.shared.symbol_tables.get(&user()).unwrap();
        table.get(name).expect(name).clone()
    };
    let only = |what: &str, is: fn(&Binding<crate::code::Code>) -> bool| {
        let table = before.shared.symbol_tables.get(&user()).unwrap();
        let mut found = table.all_symbols().filter(|(_, binding)| is(binding));
        let key = found.next().expect(what).0.clone();
        assert!(found.next().is_none(), "one {what}");
        key.to_string()
    };
    let method = only("implementation's method", is_method);
    let declared = only("trait method", |binding| {
        matches!(binding.declaration, Decl::TraitMethod(_))
    });
    let constructor = only("constructor", |binding| {
        matches!(
            binding.callable().map(|callable| &callable.origin),
            Some(CallableOrigin::Ctor { .. })
        )
    });
    let policy = |name: &str, prior: &CompilerSession, staged: &CompilerSession| {
        instance_rematerialization_policy(
            &before.shared.symbol_tables,
            &user(),
            &Symbol::from(name),
            &binding(prior, name),
            &binding(staged, name),
        )
    };
    assert_eq!(
        policy(&method, &before, &after),
        Some(Policy::SameLanguageType)
    );
    assert_eq!(
        policy("f", &before, &before),
        Some(Policy::SameLanguageType)
    );
    assert_eq!(
        policy("f", &before, &after),
        Some(Policy::CallerFreeLanguageTypeChange)
    );
    assert_eq!(policy(&declared, &before, &after), None);
    assert_eq!(policy(&constructor, &before, &after), None);
}

// spec: repl/spec/18-redefinition.md §18.7 — row 2: the candidate of a re-entry
// holds every instance used before, with the new body, at its key, in its slot
// and in the compile batch.
#[test]
fn a_reentered_impl_prepares_every_instance_in_its_slot() {
    let sized = "(deftrait Sz (sz [self] primitives/Int))";
    let sized_int = "(impl Sz primitives/Int (defn sz [x] 4))";
    let sized_string = "(impl Sz primitives/String (defn sz [x] 5))";
    let at_box = ["(gg (Bx 3))", "(gg (Bx \"s\"))"];
    for (what, setup, uses, change) in [
        (
            "a generic target",
            vec![BOX, DECLARED, "(impl G (Box a) (defn gg [b] 1))"],
            at_box,
            "(impl G (Box a) (defn gg [b] 2))",
        ),
        (
            "another argument",
            vec![
                "(deftrait P (pp [self :b y] primitives/Int))",
                "(impl P primitives/Int (defn pp [x y] 1))",
            ],
            ["(pp 3 4)", "(pp 3 \"s\")"],
            "(impl P primitives/Int (defn pp [x y] 2))",
        ),
        (
            "to the inherited default",
            vec![
                BOX,
                "(deftrait G (gg [self] 2))",
                "(impl G (Box a) (defn gg [b] 1))",
            ],
            at_box,
            "(impl G (Box a))",
        ),
        (
            "from the inherited default",
            vec![BOX, "(deftrait G (gg [self] 1))", "(impl G (Box a))"],
            at_box,
            "(impl G (Box a) (defn gg [b] 2))",
        ),
        (
            "a bounded target",
            vec![
                BOX,
                sized,
                sized_int,
                sized_string,
                DECLARED,
                "(impl G (Box :Sz a) (defn gg [b] 1))",
            ],
            at_box,
            "(impl G (Box :Sz a) (defn gg [b] 2))",
        ),
    ] {
        let root = tempfile::tempdir().unwrap();
        let mut session = session(root.path(), &setup);
        for source in uses {
            assert_eq!(answer(&mut session, source), 1, "{what}: {source}");
        }
        let instances = method_instances(&session);
        assert_eq!(instances.len(), 2, "{what}: {instances:?}");

        let prepared = prepare(&session, change);
        let table = prepared.tables.get(&user()).unwrap();
        for (key, slot) in &instances {
            let target = CallableTarget::Binding(FQSymbol {
                module: user(),
                symbol: key.clone(),
            });
            let Life::Concrete {
                slot: new_slot,
                ast: Some(ast),
                minted_from: Some(_),
                ..
            } = &table.callable_target(&target).unwrap().life
            else {
                panic!("{what}: {key} is no instance");
            };
            assert!(
                matches!(ast.body, Expr::IntLit { value: 2, .. }),
                "{what}: {key} has the old body: {:?}",
                ast.body
            );
            assert_eq!(new_slot.index(), *slot, "{what}: {key} moved");
            assert!(
                prepared
                    .decisions
                    .contains(&StagedPublicationDecision::PreserveAbi {
                        symbol: key.clone()
                    }),
                "{what}: {key}"
            );
            assert!(
                prepared.batch.targets().contains(&target),
                "{what}: {key} is not compiled"
            );
        }
    }
}

// spec: repl/spec/18-redefinition.md §18.7 — row 3: a refused re-entry leaves
// every binding, slot word and retained body as it was, and the old instances
// answer. One is refused by the check, for its second method; one by its
// compilation, after its instances are compiled into their slots.
#[test]
fn a_refused_reentry_leaves_every_instance() {
    const GOOD: &str = "(impl T (Box a) (defn m1 [b] 2) (defn m2 [b] 20))";
    let root = tempfile::tempdir().unwrap();
    let mut session = session(
        root.path(),
        &[
            BOX,
            "(deftrait T (m1 [self] primitives/Int) (m2 [self] primitives/Int))",
            "(impl T (Box a) (defn m1 [b] 1) (defn m2 [b] 10))",
        ],
    );
    let uses = [
        ("(m1 (Bx 3))", 1),
        ("(m1 (Bx \"s\"))", 1),
        ("(m2 (Bx 3))", 10),
    ];
    let answers = |session: &mut CompilerSession, when: &str, factor: i64| {
        for (source, value) in uses {
            assert_eq!(answer(session, source), value * factor, "{when}: {source}");
        }
    };
    answers(&mut session, "at first", 1);
    let instances = method_instances(&session);
    assert_eq!(instances.len(), 3, "{instances:?}");
    let before = live_state(&session);

    let refused = session.eval("(impl T (Box a) (defn m1 [b] 2) (defn m2 [b] \"no\"))");
    assert!(refused.is_err(), "the second method does not conform");
    assert_eq!(live_state(&session), before, "refused by the check");
    answers(&mut session, "refused by the check", 1);

    let before = live_state(&session);
    let prepared = prepare(&session, GOOD);
    let mut processed = crate::cluster::ProcessedCluster::empty();
    processed.set_prepared(prepared);
    let mut changed = Vec::new();
    compile_and_publish_prepared_with(
        &mut processed,
        &session.shared,
        false,
        |prepared, jit, _| {
            let words = || -> Vec<usize> {
                let table = prepared.tables.get(&user()).unwrap();
                instances
                    .iter()
                    .map(|(_, slot)| table.got.load_slot(*slot) as usize)
                    .collect()
            };
            let old = words();
            cranelisp_backend::compile_to_module(
                prepared.module.clone(),
                &prepared.batch.codegen_targets(),
                &prepared.tables,
                jit.jit_module(),
                false,
            )
            .map_err(CranelispError::from)?;
            changed = old
                .iter()
                .zip(words())
                .map(|(old, new)| *old != new)
                .collect();
            Err(CranelispError::ModuleError {
                message: "injected codegen failure".to_string(),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            })
        },
    )
    .expect_err("the injected failure refuses publication");
    drop(processed);
    assert_eq!(
        changed, [true; 3],
        "each instance was compiled into its slot"
    );
    assert_eq!(live_state(&session), before, "refused by the compilation");
    answers(&mut session, "refused by the compilation", 1);

    enter(&mut session, GOOD);
    answers(&mut session, "the next good re-entry", 2);
}

// spec: repl/spec/18-redefinition.md §18.7 — a re-entry that a live instance
// does not fit, for its method's type or for a bound added to its target, is
// refused and leaves every instance.
#[test]
fn a_reentry_that_an_instance_does_not_fit_is_refused() {
    for (what, change) in [
        ("another result", "(impl Z (Box a) (defn zz [b] \"no\"))"),
        ("an added bound", "(impl Z (Box :Sz a) (defn zz [b] 2))"),
    ] {
        let root = tempfile::tempdir().unwrap();
        let mut session = session(
            root.path(),
            &[
                BOX,
                "(deftrait Sz (sz [self] primitives/Int))",
                "(impl Sz primitives/Int (defn sz [x] 4))",
                "(deftrait Z (zz [self] 7))",
                "(impl Z (Box a) (defn zz [b] 1))",
            ],
        );
        for source in ["(zz (Bx 3))", "(zz (Bx true))"] {
            assert_eq!(answer(&mut session, source), 1, "{what}: {source}");
        }
        let before = live_state(&session);
        let refused = session.eval(change);
        assert!(refused.is_err(), "{what} is accepted");
        assert_eq!(live_state(&session), before, "{what}");
        for source in ["(zz (Bx 3))", "(zz (Bx true))"] {
            assert_eq!(answer(&mut session, source), 1, "{what}: {source}");
        }
        println!("{what}: {}", refused.err().unwrap());
    }
}

/// One observer of §23.3: what is entered before the re-entry, and what must
/// answer 1 before it and 2 after it.
struct Observer {
    what: &'static str,
    before: &'static [&'static str],
    uses: &'static [&'static str],
    /// Entered after the re-entry, and then answering 2.
    later: Option<(&'static str, &'static str)>,
}

// spec: repl/spec/18-redefinition.md §18.7 — row 4: each observer of a method
// at a type used before answers from the new body, whether the body is written
// or the trait's default, on each side of the re-entry.
#[test]
fn every_observer_of_a_reentered_method_answers_from_the_new_body() {
    let observers = [
        Observer {
            what: "a direct use",
            before: &[],
            uses: &["(gg (Bx 3) 0)", "(gg (Bx \"s\") 0)"],
            later: Some(("(defn newer [] (gg (Bx 3) 0))", "(newer)")),
        },
        Observer {
            what: "an older definition",
            before: &["(defn older [] (gg (Bx 3) 0))"],
            uses: &["(older)"],
            later: None,
        },
        Observer {
            what: "a value",
            before: &["(defn older [] (let [f gg] (primitives/add-i64 0 (f (Bx 3) 0))))"],
            uses: &[
                "(older)",
                "(let [f gg] (primitives/add-i64 0 (f (Bx 3) 0)))",
            ],
            later: None,
        },
        Observer {
            what: "partly applied",
            before: &["(defn older [] (let [f (gg (Bx 3))] (primitives/add-i64 0 (f 0))))"],
            uses: &[
                "(older)",
                "(let [f (gg (Bx 3))] (primitives/add-i64 0 (f 0)))",
            ],
            later: None,
        },
        Observer {
            what: "a bounded caller",
            before: &["(defn bc [:G x] (primitives/add-i64 0 (gg x 0)))"],
            uses: &["(bc (Bx 3))", "(bc (Bx \"s\"))"],
            later: None,
        },
        Observer {
            what: "another instance",
            before: &[
                "(deftrait C (cc [self] primitives/Int))",
                "(impl C (Box a) (defn cc [b] (gg b 0)))",
            ],
            uses: &["(cc (Bx 3))", "(cc (Bx \"s\"))"],
            later: None,
        },
    ];
    let declared = "(deftrait G (gg [self :primitives/Int n] primitives/Int))";
    let default = |body: i64| format!("(deftrait G (gg [self :primitives/Int n] {body}))");
    let written = |body: i64| format!("(impl G (Box a) (defn gg [b n] {body}))");
    let inherited = "(impl G (Box a))".to_string();
    let bodies = [
        ("written", declared.to_string(), written(1), written(2)),
        ("to the default", default(2), written(1), inherited.clone()),
        (
            "another default",
            default(1),
            inherited.clone(),
            format!("(begin {} {inherited})", default(2)),
        ),
    ];
    let mut wrong = Vec::new();
    let mut check = |session: &mut CompilerSession, at: &str, source: &str, value: i64| {
        let found = answer(session, source);
        if found != value {
            wrong.push(format!("{at}: {source} is {found}, not {value}"));
        }
    };
    for (body, deftrait, first, second) in &bodies {
        for observer in &observers {
            let at = format!("{body}, {}", observer.what);
            let root = tempfile::tempdir().unwrap();
            let mut session = session(root.path(), &[BOX, deftrait, first]);
            for form in observer.before {
                enter(&mut session, form);
            }
            for source in observer.uses {
                check(&mut session, &at, source, 1);
            }
            enter(&mut session, second);
            for source in observer.uses {
                check(&mut session, &at, source, 2);
            }
            if let Some((form, source)) = observer.later {
                enter(&mut session, form);
                check(&mut session, &at, source, 2);
            }
        }

        // The re-entry and a later user of it are one turn.
        let at = format!("{body}, in a `begin`");
        let root = tempfile::tempdir().unwrap();
        let mut held = session(root.path(), &[BOX, deftrait, first]);
        check(&mut held, &at, "(gg (Bx 3) 0)", 1);
        let members = second
            .strip_prefix("(begin ")
            .and_then(|members| members.strip_suffix(')'))
            .unwrap_or(second);
        enter(
            &mut held,
            &format!("(begin {members} (defn later [] (gg (Bx 3) 0)))"),
        );
        check(&mut held, &at, "(later)", 2);
        check(&mut held, &at, "(gg (Bx 3) 0)", 2);
    }

    // The trait and its type are from another module.
    for (body, default, first, second) in [
        ("written", "primitives/Int", written(1), written(2)),
        ("to the default", "2", written(1), inherited.clone()),
        ("from the default", "1", inherited.clone(), written(2)),
    ] {
        let at = format!("{body}, an imported trait");
        let root = tempfile::tempdir().unwrap();
        let mut session = session(root.path(), &[]);
        let source = format!("{BOX}\n(deftrait G (gg [self :primitives/Int n] {default}))\n");
        session
            .register_module_with_source("m", &source, &root.path().join("m.cl"))
            .unwrap();
        enter(&mut session, "(import [m [Box Bx G gg]])");
        enter(&mut session, &first);
        check(&mut session, &at, "(gg (Bx 3) 0)", 1);
        enter(&mut session, &second);
        check(&mut session, &at, "(gg (Bx 3) 0)", 2);
        check(&mut session, &at, "(gg (Bx \"s\") 0)", 2);
    }

    // The target has no parameter; the method is generic in another argument.
    for (body, result, first, second) in [
        (
            "written",
            "primitives/Int",
            "(impl P primitives/Int (defn pp [x y] 1))",
            "(impl P primitives/Int (defn pp [x y] 2))",
        ),
        (
            "to the default",
            "2",
            "(impl P primitives/Int (defn pp [x y] 1))",
            "(impl P primitives/Int)",
        ),
    ] {
        let at = format!("{body}, generic in another argument");
        let root = tempfile::tempdir().unwrap();
        let deftrait = format!("(deftrait P (pp [self :b y] {result}))");
        let mut session = session(root.path(), &[&deftrait, first]);
        check(&mut session, &at, "(pp 3 \"s\")", 1);
        enter(&mut session, second);
        check(&mut session, &at, "(pp 3 \"s\")", 2);
        check(&mut session, &at, "(pp 3 true)", 2);
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

// spec: repl/spec/18-redefinition.md §18.7 — row 5: a method that calls itself
// at a smaller instance answers from the new body at every level.
#[test]
fn every_level_of_a_nested_instance_is_replaced() {
    let nested = |step: i64| {
        format!(
            "(impl G (Box :G a) (defn gg [b] (match b [(Bx v) (primitives/add-i64 {step} (gg v))])))"
        )
    };
    let root = tempfile::tempdir().unwrap();
    let mut session = session(
        root.path(),
        &[
            BOX,
            DECLARED,
            "(impl G primitives/Int (defn gg [x] 3))",
            &nested(10),
        ],
    );
    assert_eq!(answer(&mut session, "(gg (Bx (Bx 1)))"), 23);
    enter(&mut session, &nested(20));
    assert_eq!(
        (
            answer(&mut session, "(gg (Bx (Bx 1)))"),
            answer(&mut session, "(gg (Bx (Bx (Bx 1))))"),
        ),
        (43, 63)
    );
}

// spec: repl/spec/18-redefinition.md §18.6 — row 6: a new `deftrait` with
// another default and no re-entered `impl` replaces no method, so the
// instances made before it and after it answer from the old default.
#[test]
fn another_default_alone_replaces_no_instance() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(
        root.path(),
        &[BOX, "(deftrait G (gg [self] 1))", "(impl G (Box a))"],
    );
    assert_eq!(answer(&mut session, "(gg (Bx 3))"), 1);
    enter(&mut session, "(deftrait G (gg [self] 2))");
    assert_eq!(answer(&mut session, "(gg (Bx 3))"), 1, "made before");
    assert_eq!(answer(&mut session, "(gg (Bx \"s\"))"), 1, "made after");
}

/// The method held in the first field of `structure`, called on `argument`.
fn call_held(structure: &EvalResult, argument: &EvalResult) -> i64 {
    // SAFETY: `structure` is a live `Held`, whose one field is a live closure
    // of one argument; its code word has this signature.
    unsafe {
        let field = structure.value() + i64::from(HeapAdt::field_offset(0));
        let closure = *(field as *const i64);
        let code = *((closure + i64::from(HeapClosure::CODE_PTR_OFFSET)) as *const i64);
        let call = std::mem::transmute::<usize, extern "C" fn(i64, i64) -> i64>(code as usize);
        call(closure, argument.value())
    }
}

// spec: repl/spec/18-redefinition.md §§18.1, 18.7 — row 7: a structure made
// before the re-entry, which holds the method, calls the new body. The old
// bodies stay mapped: the retention pool takes one for each instance.
#[test]
fn a_held_method_calls_the_new_body() {
    let root = tempfile::tempdir().unwrap();
    let mut session = session(
        root.path(),
        &[
            BOX,
            DECLARED,
            "(impl G (Box a) (defn gg [b] 1))",
            "(deftype Held (Hd [:(Fn [(Box primitives/Int)] primitives/Int) f]))",
        ],
    );
    assert_eq!(answer(&mut session, "(gg (Bx \"s\"))"), 1);
    let held = session.eval("(Hd gg)").unwrap().unwrap();
    // Each call may consume its argument, so each has its own, unreleased.
    let mut argument = || session.eval("(Bx 3)").unwrap().unwrap();
    let (first, second) = (argument(), argument());
    assert_eq!(call_held(&held, &first), 1);
    let instances = method_instances(&session);
    assert_eq!(instances.len(), 2, "{instances:?}");

    let before = retained(&session);
    enter(&mut session, "(impl G (Box a) (defn gg [b] 2))");
    assert_eq!(retained(&session) - before, instances.len());
    assert_eq!(method_instances(&session), instances, "the slots hold");
    assert_eq!(call_held(&held, &second), 2);
    std::mem::forget((held, first, second));
}

const CHILD_SELECTOR: &str = "CRANELISP_SRC_TEST_CHILD";
const CHILD: &str = "child_counts_a_reentry_that_changes_a_mode";

// The measured part of row 8, run by `a_reentry_that_changes_a_mode_balances`
// in a process with the count check armed.
#[test]
fn child_counts_a_reentry_that_changes_a_mode() {
    if std::env::var(CHILD_SELECTOR).as_deref() != Ok(CHILD) {
        return;
    }
    let body = |body: &str| format!("(impl P primitives/Int (defn pp [x y] {body}))");
    let takes = |value: i64| body(&format!("(match (Bx y) [(Bx w) {value}])"));
    let (mut found, mut expected) = (Vec::new(), Vec::new());
    for (what, first, second, modes) in [
        (
            "takes, then keeps",
            takes(1),
            body("2"),
            [Mode::Owned, Mode::Borrowed],
        ),
        (
            "keeps, then takes",
            body("1"),
            takes(2),
            [Mode::Borrowed, Mode::Owned],
        ),
        (
            "keeps, then keeps",
            body("1"),
            body("2"),
            [Mode::Borrowed, Mode::Borrowed],
        ),
    ] {
        let root = tempfile::tempdir().unwrap();
        let mut session = session(
            root.path(),
            &[
                BOX,
                "(deftrait P (pp [self :b y] primitives/Int))",
                &first,
                "(defn older [] (pp 1 (primitives/str-concat \"a\" \"b\")))",
                "(defn held [] (let [f pp] (primitives/add-i64 0 (f 1 (primitives/str-concat \"a\" \"b\")))))",
            ],
        );
        let uses = [
            "(older)",
            "(held)",
            "(pp 1 (primitives/str-concat \"a\" \"b\"))",
            "(let [s (primitives/str-concat \"a\" \"b\")] (primitives/add-i64 (primitives/mul-i64 0 (pp 1 s)) (pp 1 s)))",
        ];
        let balanced = |session: &mut CompilerSession, value: i64| {
            for source in uses {
                let (allocs, deallocs) = (alloc_count(), dealloc_count());
                assert_eq!(answer(session, source), value, "{what}: {source}");
                let (made, freed) = (alloc_count() - allocs, dealloc_count() - deallocs);
                assert!(made > 0, "{what}: {source} allocates");
                assert_eq!(made, freed, "{what}: {source} with body {value}");
            }
        };
        balanced(&mut session, 1);
        let mode = |session: &CompilerSession| {
            let instances = method_instances(session);
            let [(key, _)] = instances.as_slice() else {
                panic!("{what}: {instances:?}");
            };
            let table = session.shared.symbol_tables.get(&user()).unwrap();
            let summary = table.get(key.as_ref()).unwrap().mode_summary();
            summary.map_or(Mode::Owned, |summary| summary.param_mode(1))
        };
        let old = mode(&session);
        enter(&mut session, &second);
        balanced(&mut session, 2);
        println!("counted {what}");
        found.push((what, [old, mode(&session)]));
        expected.push((what, modes));
        session.shutdown();
    }
    assert_eq!(found, expected, "each leg has the modes it is for");
}

// spec: repl/spec/18-redefinition.md §18.7 — row 8: a re-entry whose new body
// keeps the argument its old body took, or takes the one it kept, balances
// under the armed count check, for callers made before it and after it. Twin:
// both bodies keep it.
#[test]
fn a_reentry_that_changes_a_mode_balances() {
    let path = format!("{}::{CHILD}", module_path!().split_once("::").unwrap().1);
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .env(CHILD_SELECTOR, CHILD)
        .env("CRANELISP_RC_DEC_CHECK", "1")
        .args([path.as_str(), "--exact", "--nocapture", "--test-threads=1"])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(stdout.matches("counted ").count(), 3, "{stdout}");
}
