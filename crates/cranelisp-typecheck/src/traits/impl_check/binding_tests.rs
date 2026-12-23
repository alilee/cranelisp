//! Row IV-1 at the impl (`design/typecheck/traits.md` §3.3.2, §3.3.3) and the
//! implementation-method frame (inference §4.3): one instantiation of the
//! target per impl, the binding's determination, publication, written
//! parameter annotations (defect I1) and caller-chosen variables (ACT-0985).
//! Each cell runs the cluster through `check_program_self`, the production
//! Pass 1 / Pass 2 / finalize pipeline.

use cranelisp_types::{FQTraitName, FQTypeName, ModuleFullPath, TraitName, Type, TypeName};

use crate::checker::TestFixture;
use crate::traits::test_helpers::*;

fn forms(source: &str) -> Vec<cranelisp_types::TopLevel> {
    cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build")
}

fn check(tc: &mut TestFixture, source: &str) -> Result<(), String> {
    tc.check_program_self(&forms(source))
        .map(|_| ())
        .map_err(|error| error.message().to_string())
}

fn accepted(source: &str) -> TestFixture {
    let mut tc = tc_with_prims();
    if let Err(message) = check(&mut tc, source) {
        panic!("refused: {message}\n{source}");
    }
    tc
}

fn refused(source: &str) -> String {
    let mut tc = tc_with_prims();
    match check(&mut tc, source) {
        Ok(()) => panic!("accepted: {source}"),
        Err(message) => message,
    }
}

const LOOKUP: &str = "(deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool))\n";
const BOXES: &str = "(deftype IntBox (IB [:primitives/Int v]))\n\
     (deftype StrBox (SB [:primitives/String v]))\n\
     (deftype (Wrap t) (W [:t v]))\n";

/// The published binding of `test/Lookup` for `test/<target>`, read through
/// the writer's keyed record.
fn published_binding(
    tc: &TestFixture,
    trait_name: &str,
    target: &str,
) -> Option<(Vec<Type>, Type)> {
    let table = tc
        .modules
        .get(&ModuleFullPath::from("test"))
        .expect("test table");
    let record = table.written_trait_impl(
        &FQTypeName::new(ModuleFullPath::from("test"), TypeName::from(target)),
        &FQTraitName::new(ModuleFullPath::from("test"), TraitName::from(trait_name)),
    )?;
    record
        .binding
        .as_ref()
        .map(|binding| (binding.target_args().to_vec(), binding.binding().clone()))
}

// spec: spec/07-traits.md §7.3.6 — traits §3.3.7 "one target per impl": every
// method of `(impl Lookup (Wrap t) …)` is checked against one instantiation of
// the target, so a binding one method determines as `t` and a second method
// that returns the binder's type where `:t` is expected agree, and the
// undetermined check reads that same `t`.
#[test]
fn one_target_per_impl_is_shared_by_every_method() {
    accepted(&format!(
        "(deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool) (first [stack] a))\n\
         {BOXES}\
         (impl Lookup (Wrap t)\n\
           (defn contains? [:t needle stack] true)\n\
           (defn first [stack] (match stack [(W v) v])))"
    ));
}

// spec: spec/07-traits.md §7.3.6 — traits §3.3.7: a binding determined by a
// body, and by a written annotation, is accepted.
#[test]
fn binding_determined_by_a_body_and_by_a_written_annotation() {
    accepted(&format!(
        "{LOOKUP}{BOXES}\
         (impl Lookup IntBox (defn contains? [needle stack] (match stack [(IB v) (primitives/eq-i64 needle v)])))\n\
         (impl Lookup StrBox (defn contains? [needle stack] (match stack [(SB v) (primitives/str-eq needle v)])))\n\
         (impl Lookup (Wrap t) (defn contains? [:t needle stack] true))"
    ));
}

// spec: spec/07-traits.md §7.3.6 — traits §3.3.2 "Undetermined, at the impl":
// a constant body determines nothing, and the impl is refused at its form,
// naming the trait and the binder. Control: the annotation `:t` determines it.
#[test]
fn an_undetermined_binding_is_refused_at_the_impl() {
    let message = refused(&format!(
        "{LOOKUP}(deftype Empty E)\n(impl Lookup Empty (defn contains? [needle stack] true))"
    ));
    assert!(
        message.contains("test/Lookup") && message.contains("`a`") && message.contains("determine"),
        "{message}"
    );
    let message = refused(&format!(
        "{LOOKUP}{BOXES}(impl Lookup (Wrap t) (defn contains? [needle stack] true))"
    ));
    assert!(message.contains("determine"), "{message}");
}

// spec: spec/07-traits.md §7.3.6 — traits §3.3.2 "Conflict": `β` is shared,
// so a second method that determines it differently is that method's
// nonconformance.
#[test]
fn two_methods_that_determine_the_binding_differently_conflict() {
    let message = refused(&format!(
        "(deftrait (Both [a]) (first [:a n s] primitives/Bool) (second [:a n s] primitives/Bool))\n\
         {BOXES}\
         (impl Both IntBox (defn first [n s] (primitives/eq-i64 n 0)) (defn second [n s] (primitives/str-eq n \"x\")))"
    ));
    assert!(
        message.starts_with(
            "impl of trait `Both` for `test/IntBox`: method `second` does not conform"
        ),
        "{message}"
    );
}

// spec: spec/07-traits.md §7.1.5, §7.3.6 — traits §3.3.7: an inherited
// default's copy resolves the binder to the impl's `β`, so a binding a written
// method determines types the default's body.
#[test]
fn an_inherited_default_sees_the_impls_binding() {
    accepted(&format!(
        "(deftrait (Defaulted [a]) (hit [:a n s] primitives/Bool) (twice [:a n s] (hit n s)))\n\
         {BOXES}\
         (impl Defaulted IntBox (defn hit [n s] (primitives/eq-i64 n 0)))"
    ));
}

// spec: spec/07-traits.md §7.1.5, §7.3.6 — traits §3.3.7: a default body that
// determines the binding under `(Wrap t)` publishes the binding `t`.
#[test]
fn a_binding_determined_by_an_inherited_default_is_published() {
    let tc = accepted(&format!(
        "{BOXES}(defn same [:x p :x q] true)\n\
         (deftrait (Holds [a]) (req [stack] primitives/Int) (holds? [:a n stack] (match stack [(W v) (same n v)])))\n\
         (impl Holds (Wrap t) (defn req [stack] 0))"
    ));
    let (args, binding) = published_binding(&tc, "Holds", "Wrap").expect("published binding");
    assert_eq!(args, vec![Type::Var(0)]);
    assert_eq!(binding, Type::Var(0));
}

// spec: spec/05-definitions.md §5.4.5 — defect I1 (S130 evidence delta
// §3.10): an implementation method's written parameter annotation conforms
// to the signature. Refused for the receiver and for a second parameter
// declared `Int`; the controls, annotations equal to the signature, are
// accepted.
#[test]
fn a_written_parameter_annotation_must_conform_to_the_signature() {
    let sizeable =
        "(deftrait Sizeable (size [x] primitives/Int))\n(deftype Box (Bx [:primitives/Int v]))\n";
    let message = refused(&format!(
        "{sizeable}(impl Sizeable Box (defn size [:primitives/String x] 12))"
    ));
    assert!(
        message
            .starts_with("impl of trait `Sizeable` for `test/Box`: method `size` does not conform"),
        "{message}"
    );
    accepted(&format!(
        "{sizeable}(impl Sizeable Box (defn size [:Box x] 12))"
    ));

    let scaled = "(deftrait Scaled (scale [x :primitives/Int k] primitives/Int))\n(deftype Box (Bx [:primitives/Int v]))\n";
    let message = refused(&format!(
        "{scaled}(impl Scaled Box (defn scale [x :primitives/String k] 12))"
    ));
    assert!(
        message.contains("method `scale` does not conform"),
        "{message}"
    );
    accepted(&format!(
        "{scaled}(impl Scaled Box (defn scale [x :primitives/Int k] k))"
    ));
}

// spec: spec/05-definitions.md §5.4.5, spec/03-types.md §3.9.2 — traits
// §3.3.4 (implementation-method parameter: checked): a written trait
// annotation is judged, never added. Accepted when the receiver's type
// implements the trait; refused, naming the trait and the parameter, on a
// signature variable that lacks the bound.
#[test]
fn a_trait_annotation_on_an_impl_parameter_is_judged() {
    let base = "(deftrait Disp (disp [x] primitives/Int))\n\
                (deftype Box (Bx [:primitives/Int v]))\n\
                (impl Disp Box (defn disp [x] 1))\n";
    accepted(&format!(
        "{base}(deftrait Sized (size [x] primitives/Int))\n(impl Sized Box (defn size [:Disp x] (disp x)))"
    ));
    let message = refused(&format!(
        "{base}(deftrait PairW (pair-with [:b other x] primitives/Int))\n\
         (impl PairW Box (defn pair-with [:Disp other x] 5))"
    ));
    assert!(
        message.contains("method `pair-with` does not conform")
            && message.contains("Disp")
            && message.contains("`other`"),
        "{message}"
    );
}

const DISP: &str = "(deftrait Disp (disp [x] primitives/Int))\n\
     (deftype IB (Ib [:primitives/Int v]))\n\
     (deftype SB (Sb [:primitives/String v]))\n\
     (impl Disp IB (defn disp [x] 1))\n\
     (impl Disp SB (defn disp [x] 2))\n";

// spec: spec/03-types.md §3.3.2, §3.9.2, spec/07-traits.md §7.3.6 — ACT-0985
// ruling "A" (traits §3.3.7 cells A1, A4): a bound on a caller-chosen method
// variable is permitted, the implementation uses the variable through its
// bound, and narrowing it is the method's nonconformance.
#[test]
fn a_bounded_method_variable_is_held_abstract_in_the_impl() {
    let show = "(deftrait ShowW (show-with [:Disp y x] primitives/Int))\n";
    accepted(&format!(
        "{DISP}{show}(impl ShowW IB (defn show-with [y x] (disp y)))"
    ));
    let message = refused(&format!(
        "{DISP}{show}(impl ShowW IB (defn show-with [y x] (match y [(Ib v) v])))"
    ));
    assert!(
        message.starts_with(
            "impl of trait `ShowW` for `test/IB`: method `show-with` does not conform"
        ),
        "{message}"
    );
}

// spec: spec/07-traits.md §7.3.6 — ACT-0985 (cell A8): a bare method variable
// of a plain trait is caller-chosen, so an impl body that narrows it is
// refused. Control: a body that ignores it is accepted.
#[test]
fn a_bare_method_variable_is_held_abstract_in_the_impl() {
    let pair = "(deftrait PairW (pair-with [:b other x] primitives/Int))\n";
    accepted(&format!(
        "{DISP}{pair}(impl PairW SB (defn pair-with [other x] 5))"
    ));
    let message = refused(&format!(
        "{DISP}{pair}(impl PairW SB (defn pair-with [other x] (match other [(Ib v) v])))"
    ));
    assert!(
        message.contains("method `pair-with` does not conform"),
        "{message}"
    );
}

// spec: spec/07-traits.md §7.1.5, §7.3.6 — ACT-0985 (cell A5): an inherited
// default that narrows a caller-chosen variable is refused at the impl that
// inherits it, naming the default method; an impl that overrides the default
// is accepted.
#[test]
fn an_inherited_default_that_narrows_a_method_variable_is_refused() {
    let show =
        "(deftrait ShowD (req [x] primitives/Int) (show-d [:Disp y x] (match y [(Ib v) v])))\n";
    let message = refused(&format!("{DISP}{show}(impl ShowD IB (defn req [x] 0))"));
    assert!(
        message.contains("method `show-d` does not conform"),
        "{message}"
    );
    accepted(&format!(
        "{DISP}{show}(impl ShowD SB (defn req [x] 0) (defn show-d [y x] (disp y)))"
    ));
}

// spec: spec/07-traits.md §7.3.6 — traits §3.3.3: the record carries the
// canonical binding, numbered over the target's arguments.
#[test]
fn the_record_carries_the_canonical_binding() {
    let tc = accepted(&format!(
        "{LOOKUP}{BOXES}\
         (impl Lookup IntBox (defn contains? [needle stack] (match stack [(IB v) (primitives/eq-i64 needle v)])))\n\
         (impl Lookup (Wrap t) (defn contains? [:t needle stack] true))"
    ));
    assert_eq!(
        published_binding(&tc, "Lookup", "IntBox"),
        Some((Vec::new(), Type::Int))
    );
    assert_eq!(
        published_binding(&tc, "Lookup", "Wrap"),
        Some((vec![Type::Var(0)], Type::Var(0)))
    );
}

// spec: spec/07-traits.md §7.1.5, §7.3.6 — traits §3.3.7 "a withheld binding
// the drain decides": a held method whose result the cluster's drain decides
// leaves `β` withheld at step 8, and the record is published from the
// settled substitution, at the settlement point.
#[test]
fn a_withheld_binding_is_published_from_the_drained_substitution() {
    let tc = accepted(&format!(
        "(defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] true))\n\
         (deftrait (Pk [a]) (val [s] a))\n\
         {BOXES}\
         (impl Pk IntBox (defn val [s] (pick 1)))"
    ));
    assert_eq!(
        published_binding(&tc, "Pk", "IntBox"),
        Some((Vec::new(), Type::Int))
    );
}

/// The fixture after `(impl Lookup (Wrap t) …)` has been published, and the
/// outcome of a later cluster that implements the pair for `(Wrap {arg})`
/// with the needle annotated `annotation`.
fn reimpl_wrap(arg: &str, annotation: &str) -> (TestFixture, Result<(), String>) {
    let mut tc = accepted(&format!(
        "{LOOKUP}{BOXES}(impl Lookup (Wrap t) (defn contains? [:t needle stack] true))"
    ));
    let outcome = check(
        &mut tc,
        &format!("(impl Lookup (Wrap {arg}) (defn contains? [:{annotation} needle stack] true))"),
    );
    (tc, outcome)
}

// spec: spec/07-traits.md §7.3.6, §7.4.3; repl/spec.md §18.7 — traits §3.3.2
// "Agreement" and §3.7: `(Wrap Int)` after `(Wrap t)` is another target, which
// is refused before any binding is compared; `(Wrap q) ↦ Int` is the same
// target with another binding, whose refusal names both bindings and comes
// before the record is written. After each the prior record stays.
#[test]
fn a_reimpl_must_agree_with_the_binding_it_replaces() {
    let assert_prior_kept = |tc: &TestFixture| {
        assert_eq!(
            published_binding(tc, "Lookup", "Wrap"),
            Some((vec![Type::Var(0)], Type::Var(0))),
            "the prior record keeps dispatching"
        );
    };

    let (mut tc, outcome) = reimpl_wrap("primitives/Int", "primitives/Int");
    let message = outcome.expect_err("another target is refused");
    assert!(
        !message.contains("disagrees")
            && message.starts_with("only one implementation per trait and type constructor")
            && message.contains("`(test/Wrap primitives/Int)` is another target"),
        "{message}"
    );
    assert_prior_kept(&tc);
    check(&mut tc, "(defn u [] (contains? \"s\" (W \"t\")))").expect("the prior method answers");
    check(&mut tc, "(defn w [] (contains? 1 (W \"t\")))").expect_err("at its own binding");

    let (tc, outcome) = reimpl_wrap("q", "primitives/Int");
    let message = outcome.expect_err("a disagreeing re-impl is refused");
    assert!(
        message.contains("disagrees") && message.contains("Int"),
        "{message}"
    );
    assert_prior_kept(&tc);
}

// spec: spec/07-traits.md §7.3.6 — traits §3.3.2: the agreement rule itself.
// Targets that share no type impose nothing; a unifier must make the
// bindings identical and may bind nothing further.
#[test]
fn binding_agreement_renames_apart_and_unifies_the_targets() {
    use cranelisp_types::ImplBinding;
    let wrap_t = ImplBinding::new(vec![Type::Var(7)], Type::Var(7)).unwrap();
    let wrap_int_int = ImplBinding::new(vec![Type::Int], Type::Int).unwrap();
    let wrap_int_string = ImplBinding::new(vec![Type::Int], Type::String).unwrap();
    let wrap_u_int = ImplBinding::new(vec![Type::Var(3)], Type::Int).unwrap();
    let wrap_bool_string = ImplBinding::new(vec![Type::Bool], Type::String).unwrap();
    assert!(crate::overlap::impl_bindings_agree(&wrap_t, &wrap_int_int));
    assert!(!crate::overlap::impl_bindings_agree(
        &wrap_t,
        &wrap_int_string
    ));
    assert!(!crate::overlap::impl_bindings_agree(&wrap_t, &wrap_u_int));
    assert!(crate::overlap::impl_bindings_agree(
        &wrap_int_int,
        &wrap_bool_string
    ));
    assert!(crate::overlap::impl_bindings_agree(&wrap_t, &wrap_t));
}

// spec: spec/07-traits.md §7.3.6 — traits §3.3.2 "Settlement" and §3.3.7
// "`ImplBinding::new` returning `None` at settlement": the drain decides a
// withheld binding as `(Opt α)` with `α` still free, outside the target, and
// the impl is refused at its form, naming the trait, the target and the
// binder. Its control's drain decides `Int`.
#[test]
fn a_binding_the_drain_leaves_free_is_refused_at_settlement() {
    let world = format!(
        "(deftype (Opt a) Non (Som [:a v]))\n\
         (deftrait (Pk [a]) (val [s] a))\n\
         {BOXES}"
    );
    let source = format!(
        "{world}(defn pick ([:primitives/Int x] Non) ([:primitives/Bool x] Non))\n\
         (impl Pk IntBox (defn val [s] (pick 1)))"
    );
    let mut tc = tc_with_prims();
    let error = tc
        .check_program_self(&forms(&source))
        .expect_err("the binding is not determined by the target");
    let message = error.message();
    assert!(
        message.contains("test/Pk") && message.contains("IntBox") && message.contains("`a`"),
        "{message}"
    );
    assert_eq!(
        error.span().start,
        source.find("(impl Pk").expect("impl") as u32,
        "{message}"
    );
    accepted(&format!(
        "{world}(defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] 42))\n\
         (impl Pk IntBox (defn val [s] (pick 1)))"
    ));
}

// spec: spec/07-traits.md §7.3.6, spec/03-types.md §3.9.2 — traits §3.3.7: an
// impl target's bound with an argument goes through the one bound resolver:
// `(Box :(Lookup primitives/Int) t)` is accepted for the impl-fixed `Lookup`
// and refused, naming the trait, for a plain one.
#[test]
fn an_impl_target_bound_with_an_argument_is_resolved_and_judged() {
    let world = format!(
        "{LOOKUP}(deftrait Plain (plain [x] primitives/Int))\n\
         (deftrait Disp (disp [x] primitives/Int))\n\
         (deftype (Box a) (Bx [:a v]))\n"
    );
    accepted(&format!(
        "{world}(impl Disp (Box :(Lookup primitives/Int) t) (defn disp [x] 1))"
    ));
    let message = refused(&format!(
        "{world}(impl Disp (Box :(Plain primitives/Int) t) (defn disp [x] 1))"
    ));
    assert!(
        message.contains("Plain") && message.contains("no argument"),
        "{message}"
    );
}

// spec: spec/05-definitions.md §5.4.5, spec/07-traits.md §7.3.6, §7.8 —
// traits §3.3.4 (implementation-method parameter: checked) with §3.3.2: a
// written binding on an impl parameter's trait annotation is judged. On a
// nominal type, it meets that type's impl binding: `IntBox` fixes `Lookup` to
// `Int`, so `:(Lookup primitives/String)` is refused and `Int` accepted. On a
// signature variable, it meets the binding the signature holds (the next
// cell).
#[test]
fn a_written_binding_on_an_impl_parameter_annotation_is_judged() {
    let world = format!(
        "{LOOKUP}{BOXES}\
         (impl Lookup IntBox (defn contains? [needle stack] (match stack [(IB v) (primitives/eq-i64 needle v)])))\n\
         (deftrait Sized (size [x] primitives/Int))\n\
         (deftrait UseL (use-l [:(Lookup primitives/Int) y x] primitives/Int))\n"
    );
    accepted(&format!(
        "{world}(impl Sized IntBox (defn size [:(Lookup primitives/Int) x] 1))"
    ));
    let message = refused(&format!(
        "{world}(impl Sized IntBox (defn size [:(Lookup primitives/String) x] 1))"
    ));
    assert!(
        message.contains("Lookup") && message.contains("String") && message.contains("`x`"),
        "{message}"
    );
}

// spec: as above — the variable leg: `y` is held to `Lookup(Int)` by the
// signature, so a written `String` binding is nonconformance; a written
// `Int`, and a letter written nowhere else, are accepted.
#[test]
fn a_written_binding_on_an_impl_parameter_meets_the_signatures_binding() {
    let world = format!(
        "{LOOKUP}{BOXES}\
         (deftrait UseL (use-l [:(Lookup primitives/Int) y x] primitives/Int))\n"
    );
    accepted(&format!(
        "{world}(impl UseL StrBox (defn use-l [:(Lookup primitives/Int) y x] 1))"
    ));
    accepted(&format!(
        "{world}(impl UseL StrBox (defn use-l [:(Lookup e) y x] 1))"
    ));
    let message = refused(&format!(
        "{world}(impl UseL StrBox (defn use-l [:(Lookup primitives/String) y x] 1))"
    ));
    assert!(
        message.contains("Lookup")
            && message.contains("String")
            && message.contains("`y`")
            && message.contains("the signature binds it to primitives/Int"),
        "{message}"
    );
}

const PICK_R: &str = "(defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] true))\n\
                      (defn r [] (pick 1))\n";
const PK: &str = "(deftype IntBox (IB [:primitives/Int v]))\n\
                  (deftrait (Pk [a]) (val [s] a))\n";

// spec: spec/07-traits.md §7.3.6; spec/03-types.md §3.5.2 — inference §3,
// traits §3 step 8: a method whose binding the cluster's drain decides through
// a callee (`r`'s closed call of `pick`) is not refused as undetermined at
// the impl; the binding settles at `Int`. Controls: the call written in the
// method itself, and `r` settled in an earlier cluster.
#[test]
fn a_binding_an_inherited_drain_item_decides_is_determined_at_settlement() {
    let int = Some((vec![], Type::Int));
    let tc = accepted(&format!("{PICK_R}{PK}(impl Pk IntBox (defn val [s] (r)))"));
    assert_eq!(published_binding(&tc, "Pk", "IntBox"), int);
    let tc = accepted(&format!(
        "{PICK_R}{PK}(impl Pk IntBox (defn val [s] (pick 1)))"
    ));
    assert_eq!(published_binding(&tc, "Pk", "IntBox"), int);
    let mut tc = tc_with_prims();
    check(&mut tc, PICK_R).expect("first cluster");
    check(&mut tc, &format!("{PK}(impl Pk IntBox (defn val [s] (r)))")).expect("later cluster");
    assert_eq!(published_binding(&tc, "Pk", "IntBox"), int);
}

// spec: spec/07-traits.md §7.3.6 — traits §3.3.3: a binding the drain leaves
// undetermined is refused at settlement. The selected clause's result is a
// function of a variable no argument reaches.
#[test]
fn a_binding_still_undetermined_after_the_drain_is_refused_at_settlement() {
    let message = refused(&format!(
        "(defn pick2 ([:primitives/Int x] (fn [y] y)) ([:primitives/Bool x] (fn [y] y)))\n\
         (defn r2 [] (pick2 1))\n{PK}(impl Pk IntBox (defn val [s] (r2)))"
    ));
    assert!(message.contains("determine"), "{message}");
}

const PICK2_R2: &str = "(defn pick2 ([:primitives/Int x] (fn [y] y)) ([:primitives/Bool x] (fn [y] y)))\n\
     (defn r2 [] (pick2 1))\n";

/// The settlement refusal of an undetermined binding, located at the impl.
fn undetermined_at_the_impl(source: &str) {
    let mut tc = tc_with_prims();
    let error = tc
        .check_program_self(&forms(source))
        .expect_err("a binding only a caller would determine");
    let message = error.message();
    assert!(
        message.contains("does not determine the trait's variable `a`"),
        "{message}\n{source}"
    );
    assert_eq!(
        error.span().start,
        source.find("(impl Pk").expect("impl") as u32,
        "located at the impl: {message}"
    );
}

// spec: spec/07-traits.md §7.3.6; spec/03-types.md §3.5.2 — traits §3.3.2 "A
// binding only a caller would determine is refused, in every mode", with
// inference §3 "Uses copy a withheld variable": `val`'s binding is a copy of
// `r2`'s withheld result, so neither a caller of `val` nor an earlier caller
// of `r2` determines it; it settles as `(Fn [y] y)` and is refused at the
// impl. The control's drain decides `Int`, and a caller adds 1 to it.
#[test]
fn a_binding_only_a_caller_would_determine_is_refused() {
    let impl_ = format!("{PK}(impl Pk IntBox (defn val [s] (r2)))\n");
    undetermined_at_the_impl(&format!("{PICK2_R2}{impl_}(defn c [] ((val (IB 0)) 5))"));
    undetermined_at_the_impl(&format!("{PICK2_R2}{impl_}"));
    undetermined_at_the_impl(&format!("{PICK2_R2}(defn z [] ((r2) 5))\n{impl_}"));

    let tc = accepted(&format!(
        "{PICK_R}{PK}(impl Pk IntBox (defn val [s] (r)))\n\
         (defn c [] (primitives/add-i64 (val (IB 0)) 1))"
    ));
    assert_eq!(
        published_binding(&tc, "Pk", "IntBox"),
        Some((vec![], Type::Int))
    );
}

// spec: spec/07-traits.md §7.3 — traits §3.10 (row WI-1): the record names
// every method of the trait in the trait's order, whatever order the form
// wrote them in, and says which of them the form wrote and which are copies of
// the trait's default.
#[test]
fn the_record_tells_written_methods_from_inherited_ones() {
    use cranelisp_types::ImplMethodSource::{Inherited, Written};

    let tc = accepted(&format!(
        "{BOXES}\
         (deftrait Sz (one [self] :primitives/Int 1) (req [self] primitives/Int)\n\
           (two [self] :primitives/Int 2))\n\
         (deftrait Dflt (dft [self] :primitives/Int 3))\n\
         (impl Sz IntBox (defn two [s] 20) (defn req [s] 0) (defn one [s] 10))\n\
         (impl Sz StrBox (defn two [s] 20) (defn req [s] 0))\n\
         (impl Dflt IntBox)"
    ));
    let sources = |trait_name: &str, target: &str| {
        let test = || ModuleFullPath::from("test");
        tc.modules
            .get(&test())
            .expect("test table")
            .written_trait_impl(
                &FQTypeName::new(test(), TypeName::from(target)),
                &FQTraitName::new(test(), TraitName::from(trait_name)),
            )
            .expect("written record")
            .methods
            .iter()
            .map(|m| (m.name.to_string(), m.source))
            .collect::<Vec<_>>()
    };
    let row = |name: &str, source| (name.to_string(), source);
    assert_eq!(
        sources("Sz", "IntBox"),
        [
            row("one", Written),
            row("req", Written),
            row("two", Written)
        ]
    );
    assert_eq!(
        sources("Sz", "StrBox"),
        [
            row("one", Inherited),
            row("req", Written),
            row("two", Written)
        ]
    );
    assert_eq!(sources("Dflt", "IntBox"), [row("dft", Inherited)]);
}
