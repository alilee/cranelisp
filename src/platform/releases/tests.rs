//! Module cells for the owed set and its settle
//! (`design/int/io-integration.md` §2.10, int cells 1–3).
//!
//! Each cell owes a hand-built `platform.fixture` table in a bootstrapped
//! session, as a retained load does, and drives the settle directly. The
//! unit a settle registers is observed through the weak handle it returns:
//! it is live exactly while the release map holds it.

use super::*;
use cranelisp_types::{FQTypeName, Scheme, Symbol, Type, TypeName, Visibility};

use crate::session_v4::CompilerSession;

const FORM: Span = Span { start: 40, end: 58 };

fn fixture_path() -> ModuleFullPath {
    ModuleFullPath::from("platform.fixture")
}

fn user_type(name: &str, args: Vec<Type>) -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from("user"), TypeName::from(name)),
        args,
    )
}

fn io_int() -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("IO")),
        vec![Type::Int],
    )
}

/// A session whose `user` module defines an owning ADT and a generic one,
/// with a `platform.fixture` table whose one effect takes `param`.
fn session_with_effect(param: Type) -> CompilerSession {
    let mut s = crate::repl::test_support::session();
    for form in [
        "(deftype Parcel [:primitives/Int weight])",
        "(deftype (Holder a) (Holder [:a held]))",
    ] {
        s.eval(form)
            .unwrap_or_else(|e| panic!("fixture form `{form}` must compile: {e}"));
    }
    let mut table = crate::code::SessionSymbolTable::new_with_params(fixture_path());
    table
        .install_platform(
            Symbol::from("take"),
            Scheme {
                type_vars: vec![],
                constraints: std::collections::HashMap::new(),
                ty: Type::Fn(vec![param], Box::new(io_int())),
            },
            vec![Symbol::from("x")],
            None,
            0,
            cranelisp_types::SchedulingClass::Sequential,
            false,
            0,
            Visibility::Public,
        )
        .expect("install the fixture effect");
    s.shared.symbol_tables.insert(fixture_path(), table);
    s
}

fn settle_session(s: &CompilerSession) -> Result<Vec<SettledPlatform>, CranelispError> {
    settle(&s.shared.owed_platform_releases, &s.shared.symbol_tables)
}

fn only_unit(settled: Vec<SettledPlatform>) -> Weak<Code> {
    assert_eq!(settled.len(), 1, "{settled:?}");
    assert_eq!(settled[0].platform, fixture_path());
    settled
        .into_iter()
        .next()
        .and_then(|p| p.unit)
        .expect("an owning schema registers a unit")
}

// spec: design/int/io-integration.md §2.10 int cell 1 — the settle registers
// what a load owed, once: the unit is held by the release map after the
// settle, the set is empty, and a second settle compiles nothing.
#[test]
fn settle_registers_owed_releases_once() {
    let s = session_with_effect(user_type("Parcel", vec![]));
    s.shared.owed_platform_releases.owe(fixture_path(), FORM);

    let unit = only_unit(settle_session(&s).expect("the fixture's releases compile"));
    assert!(
        unit.upgrade().is_some(),
        "the release map owns the registered unit"
    );
    assert!(s.shared.owed_platform_releases.owed().is_empty());

    let again = settle_session(&s).expect("nothing is owed");
    assert!(
        again.is_empty(),
        "a settled platform is not compiled again: {again:?}"
    );
    assert!(unit.upgrade().is_some(), "and its unit stays registered");
}

// spec: design/int/io-integration.md §2.7 — a load whose schema owns nothing
// is cleared without registering a unit.
#[test]
fn settle_of_a_scalar_schema_registers_nothing() {
    let s = session_with_effect(Type::Int);
    s.shared.owed_platform_releases.owe(fixture_path(), FORM);
    let settled = settle_session(&s).expect("nothing to compile");
    assert_eq!(settled.len(), 1);
    assert!(settled[0].unit.is_none(), "{settled:?}");
    assert!(s.shared.owed_platform_releases.owed().is_empty());
}

// spec: design/int/io-integration.md §2.10 int cell 2 — a second load's settle
// replaces the platform's keys, so the first unit loses its last owner.
// Control: a second load not yet settled leaves the first unit registered.
#[test]
fn a_second_load_settled_replaces_the_first_unit() {
    let s = session_with_effect(user_type("Parcel", vec![]));
    s.shared.owed_platform_releases.owe(fixture_path(), FORM);
    let first = only_unit(settle_session(&s).expect("first settle"));

    s.shared.owed_platform_releases.owe(fixture_path(), FORM);
    assert!(
        first.upgrade().is_some(),
        "control: owing again does not release the registered unit"
    );
    assert_eq!(s.shared.owed_platform_releases.owed(), vec![fixture_path()]);

    let second = only_unit(settle_session(&s).expect("second settle"));
    assert!(
        first.upgrade().is_none(),
        "the replaced unit has no owner left"
    );
    assert!(second.upgrade().is_some());
}

// spec: design/int/io-integration.md §2.10 int cell 3 — a key the release
// entry refuses is the run's error, located at the platform's form, and the
// platform stays owed so every later run refuses too.
#[test]
fn a_refused_release_is_located_at_the_form_and_stays_owed() {
    let callback = Type::Fn(vec![Type::Int], Box::new(Type::Int));
    let s = session_with_effect(user_type("Holder", vec![callback]));
    s.shared.owed_platform_releases.owe(fixture_path(), FORM);

    for attempt in 0..2 {
        match settle_session(&s) {
            Err(CranelispError::CodegenError { message, location }) => {
                assert_eq!(
                    location.span, FORM,
                    "attempt {attempt}: located at the form"
                );
                assert!(
                    message.contains("user/Holder _"),
                    "names the key: {message}"
                );
            }
            other => panic!("attempt {attempt}: expected a refusal, got {other:?}"),
        }
        assert_eq!(
            s.shared.owed_platform_releases.owed(),
            vec![fixture_path()],
            "attempt {attempt}: still owed"
        );
    }
}

// spec: design/int/io-integration.md §2.7 — a settle clears only the load it
// registered: a load that owed the platform again after the snapshot stays
// owed.
#[test]
fn finish_keeps_a_load_owed_after_the_snapshot() {
    let owed = OwedPlatformReleases::default();
    owed.owe(fixture_path(), FORM);
    let (_, first) = owed.snapshot().into_iter().next().expect("owed");
    owed.owe(fixture_path(), FORM);
    owed.finish(&fixture_path(), first);
    assert_eq!(owed.owed(), vec![fixture_path()], "the later load is owed");
    let (_, second) = owed.snapshot().into_iter().next().expect("owed");
    owed.finish(&fixture_path(), second);
    assert!(owed.owed().is_empty());
}
