//! S97 — the lenient apply-argument spark pre-pass MUST exclude the inline IO
//! combinators (`bind` / `select` / `sleep` / `pure`).
//!
//! These combinators compile their own arguments as IO sub-trees the trampoline
//! runs, so they must never enter the value-sparking pre-pass: a sparked
//! argument wrapped in a Phase-1 thunk and then recompiled by the combinator's
//! lowering re-emits an inner `(fn …)` at the same span, two
//! `__lambda_<span>__` declarations with incompatible signatures (the S97
//! `race`-with-inline-`bind`-lambda collision, when `race` was a combinator).

use super::IoCombinator;
use cranelisp_types::{ResolvedCall, Symbol};

fn builtin(name: &str) -> ResolvedCall {
    ResolvedCall::BuiltinFn {
        name: Symbol::from(name),
    }
}

/// The spark exclusion's reading of the shared classification
/// (`compile_apply`): excluded iff the carrier is an inline IO combinator.
fn is_io_combinator_call(resolved_call: Option<&ResolvedCall>) -> bool {
    IoCombinator::of_call(resolved_call).is_some()
}

#[test]
fn io_combinators_are_excluded_from_the_spark_pre_pass() {
    for name in ["bind", "select", "sleep", "pure"] {
        assert!(
            is_io_combinator_call(Some(&builtin(name))),
            "`{name}` compiles its own IO-sub-tree args and MUST be excluded from \
             the lenient apply-argument spark pre-pass (else a recompiled argument \
             collides on the `__lambda_<span>__` symbol)"
        );
    }
}

#[test]
fn non_combinator_builtins_and_other_calls_are_not_excluded() {
    // An ordinary builtin (a genuine value-arg apply) still goes through the
    // spark pre-pass — the exclusion must be narrow.
    // `race` is a library definition over `select` (ACT-1112), not a combinator.
    for name in ["add-i64", "vec-get", "foo", "str-len", "race"] {
        assert!(
            !is_io_combinator_call(Some(&builtin(name))),
            "`{name}` is not an inline IO combinator — it must NOT be excluded"
        );
    }
    // A non-BuiltinFn resolution (e.g. a sig-dispatched user fn) is never excluded.
    assert!(!is_io_combinator_call(Some(
        &crate::test_support::sig_binding("user", "user-fn$Int",)
    )));
    // No resolution at all (a closure-value call) is never excluded.
    assert!(!is_io_combinator_call(None));
}
