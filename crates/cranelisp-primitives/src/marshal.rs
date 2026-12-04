//! Runtime marshalling of Sexp and SList values: `quote-sexp` and the
//! harvest-only `sconcat`, which back quasiquote.
//!
//! Tag constants come from `cranelisp_types::marshal`. Every node built or read
//! here goes through the crate's one ADT node constructor and its readers
//! (`crate::adt`), on intrinsics' `HeapAdt` layout; this module defines no
//! heap offset of its own.

use cranelisp_intrinsics::drop::{consume_sexp, consume_slist};
use cranelisp_intrinsics::handle::{Borrowed, Owned};
use cranelisp_intrinsics::heap_string::alloc_string;
use cranelisp_types::{
    TAG_SCONS, TAG_SEXP_BOOL, TAG_SEXP_BRACKET, TAG_SEXP_FLOAT, TAG_SEXP_INT, TAG_SEXP_LIST,
    TAG_SEXP_STR, TAG_SEXP_SYM, TAG_SNIL,
};

use crate::abi_facts::adopt_produced_value;
use crate::adt::{AdtField, adt_node, child_field, scalar_field, tag_of};

/// Threshold below which values are bare nullary tags, not heap pointers.
const NULLARY_THRESHOLD: i64 = cranelisp_types::NULLARY_TAG_THRESHOLD as i64;

/// A one-field node holding an owned reference.
fn wrap(tag: i64, field: Owned) -> Owned {
    adt_node(tag, [AdtField::Owned(field)])
}

/// An `SCons` node of `head` onto `tail`.
fn scons(head: Owned, tail: Owned) -> Owned {
    adt_node(TAG_SCONS, [AdtField::Owned(head), AdtField::Owned(tail)])
}

/// Build a runtime SList from a fixed array of owned values.
/// Right-folds into SCons chain: SCons(items[0], SCons(items[1], ... SNil)).
fn build_runtime_list<const N: usize>(items: [Owned; N]) -> Owned {
    // SAFETY: `TAG_SNIL` is the canonical produced nullary list value.
    let mut list = unsafe { adopt_produced_value(TAG_SNIL) };
    for item in items.into_iter().rev() {
        list = scons(item, list);
    }
    list
}

/// Read items from a runtime SList (SCons chain) into a Vec.
///
/// # Safety
/// `list` must be a valid SList value (SNil tag or a live SCons node).
unsafe fn read_slist<'a>(mut list: Borrowed<'a>) -> Vec<Borrowed<'a>> {
    let mut result = Vec::new();
    while list.raw_for_read() >= NULLARY_THRESHOLD {
        // SAFETY: the loop guard establishes the current node is an SCons;
        // its closed layout carries reference-bearing head and tail fields.
        let (head, tail) = unsafe { (child_field(list, 0), child_field(list, 1)) };
        result.push(head);
        list = tail;
    }
    result
}

/// Allocate a runtime string from bytes.
fn alloc_runtime_string(name: &str) -> Owned {
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    unsafe { adopt_produced_value(alloc_string(name.as_bytes()) as i64) }
}

/// Build a runtime SexpSym with the given name.
fn make_sexp_sym(name: &str) -> Owned {
    wrap(TAG_SEXP_SYM, alloc_runtime_string(name))
}

// ---------------------------------------------------------------------------
// sconcat: concatenate two runtime SList values
// ---------------------------------------------------------------------------

/// Increment the reference count of a heap-allocated value (shallow).
///
/// No-op for nullary tags (bare values < NULLARY_TAG_THRESHOLD).
///
/// This is the ONLY inc these bodies perform, in both of the two roles the
/// producers have (`design/runtime/s118-structural-embedding-ownership.md`
/// §2, RE-3): one inc per **copied** reference (`sconcat`'s `xs` items, each
/// stored into a fresh `SCons`; `quote_sexp_build`'s re-used `String`
/// pointers), and exactly one inc on the node **shared** by a structural
/// embed (`sconcat`'s `ys` tail, RE-1).
///
/// Routes through the blessed `cranelisp_intrinsics::rc::rc_inc` entry point —
/// the single owner of the shallow-inc discipline (Principle 7). The
/// nullary-tag skip lives inside `rc_inc`, which is what makes it safe to
/// call on a `ys` that is `SNil`. This replaces the former *non-atomic*
/// `*rc_ptr += 1` (audit MED-1), which became a genuine data race once the S85
/// auto-IO wiring let a spark fork a callee sharing a value inc'd here.
fn shallow_rc_inc(val: Borrowed<'_>) -> Owned {
    val.to_owned()
}

/// Concatenate two runtime SList values (xs ++ ys).
///
/// Reads all items from xs, then builds a new list prepending them onto ys.
/// This is the runtime backing for quasiquote `~@` (unquote-splicing).
///
/// **RC ownership** — the result shares data from both inputs, and the two
/// halves are different producer choices with different reference rules
/// (`design/runtime/s118-structural-embedding-ownership.md` §2; the
/// primitives invariant table, `design/primitives/primitives.md` §4 #13):
///
/// - Items from `xs` are **copied**: each is stored into a fresh `SCons`
///   node, so each takes one inc — one new owner, one reference (RE-3).
/// - The `ys` chain is **shared**: it is embedded by pointer as the tail of
///   the result, so it takes exactly **ONE** inc, on the node stored (RE-1).
///   Its interior nodes are owned by their parent node and its elements by
///   the node holding them; embedding does not change those owners, so
///   re-counting them would mint references no owner holds — and tree-
///   ownership drop glue (`consume_slist`, RE-2) is structurally incapable
///   of discharging them. The inc count for the embed is 1 whatever the size
///   and depth of `ys`.
///
/// Decision 24 (Sprint 56 Step 2c): consuming convention. `sconcat` inc's
/// the items of `xs` into new SCons nodes, takes the single embed inc on
/// `ys`, then releases the original `xs` and `ys` via `consume_slist`
/// (runtime-side recursive drop glue). Callers compile args through
/// `compile_consuming_arg_list` (heap-typed Vars are inc'd at the call site
/// so the caller's binding survives our dec). The inc/consume pair is kept
/// unconditional and explicit rather than cancelled into a move: it keeps
/// the epilogue uniform with every sibling complex-heap extern and states
/// the reference taken locally at the embed site (Principle 18).
///
/// Registered in the JIT as "sconcat" and in the `macros` module typechecker
/// so that `macros/sconcat` resolves correctly.
pub(crate) fn sconcat(xs: Owned, ys: Owned) -> Owned {
    let items = unsafe { read_slist(xs.as_borrowed()) };
    let ys_borrowed = ys.as_borrowed();
    let result = if items.is_empty() {
        // No items from xs: the result IS ys. One inc on the node returned —
        // nullary-safe, so an SNil `ys` is skipped inside `rc_inc`.
        shallow_rc_inc(ys_borrowed)
    } else {
        // RE-1: one inc on the node embedded as the tail. Not a walk — the
        // interior nodes and elements already have owners, unchanged by the
        // embed.
        let mut acc = shallow_rc_inc(ys_borrowed);
        for item in items.into_iter().rev() {
            // Inc each item so it survives when the original xs chain is freed.
            let item = shallow_rc_inc(item);
            acc = scons(item, acc);
        }
        acc
    };
    // Decision 24: consume the heap arguments we did not return.
    consume_slist(xs);
    consume_slist(ys);
    result
}

// ---------------------------------------------------------------------------
// quote-sexp: convert a runtime Sexp into constructor source code
// ---------------------------------------------------------------------------

/// Quote a runtime Sexp value into constructor source code.
///
/// Takes a runtime Sexp ADT value and returns a new runtime Sexp ADT
/// that, when evaluated, would construct the original value.
///
/// Constructor names are module-qualified (`macros/SexpInt` etc.) so that
/// the generated code resolves without an explicit `(import [macros [*]])`.
///
/// Examples:
/// - `(SexpInt 42)` -> `(SexpList [(SexpSym "macros/SexpInt") (SexpInt 42)])`
/// - `(SexpSym "foo")` -> `(SexpList [(SexpSym "macros/SexpSym") (SexpStr "foo")])`
///
/// Decision 24 (Sprint 56 Step 2c): consuming convention. The extern entry
/// point builds the quoted result (sharing field pointers with appropriate
/// incs) and then releases the input via `consume_sexp` (runtime-side
/// recursive drop glue). Callers compile args through
/// `compile_consuming_arg_list`.
pub(crate) fn quote_sexp(val: Owned) -> Owned {
    let result = quote_sexp_build(val.as_borrowed());
    // Decision 24: consume the heap argument we did not return.
    consume_sexp(val);
    result
}

/// Build the quoted-form Sexp without consuming `val`. Shared between the
/// extern entry and `quote_slist` (which feeds items that are still owned
/// by the parent SList).
fn quote_sexp_build(val: Borrowed<'_>) -> Owned {
    // SAFETY: every Sexp constructor carries a field, so `val` is a live node.
    let tag = unsafe { tag_of(val) };

    match tag {
        TAG_SEXP_INT => {
            // SAFETY: this tag's field 0 is a scalar.
            let field0 = unsafe { scalar_field(val, 0) };
            let ctor = make_sexp_sym("macros/SexpInt");
            let original = adt_node(TAG_SEXP_INT, [AdtField::Scalar(field0)]);
            let items = build_runtime_list([ctor, original]);
            wrap(TAG_SEXP_LIST, items)
        }
        TAG_SEXP_FLOAT => {
            // SAFETY: this tag's field 0 is a scalar.
            let field0 = unsafe { scalar_field(val, 0) };
            let ctor = make_sexp_sym("macros/SexpFloat");
            let original = adt_node(TAG_SEXP_FLOAT, [AdtField::Scalar(field0)]);
            let items = build_runtime_list([ctor, original]);
            wrap(TAG_SEXP_LIST, items)
        }
        TAG_SEXP_BOOL => {
            // SAFETY: this tag's field 0 is a scalar.
            let field0 = unsafe { scalar_field(val, 0) };
            let ctor = make_sexp_sym("macros/SexpBool");
            let original = adt_node(TAG_SEXP_BOOL, [AdtField::Scalar(field0)]);
            let items = build_runtime_list([ctor, original]);
            wrap(TAG_SEXP_LIST, items)
        }
        TAG_SEXP_STR => {
            // The cloned ADT reuses field0 (a String pointer) — inc it so
            // both the input and the new wrapper own a reference.
            // SAFETY: this tag's field 0 is a retained String reference.
            let field0 = unsafe { child_field(val, 0) };
            let ctor = make_sexp_sym("macros/SexpStr");
            let original = wrap(TAG_SEXP_STR, field0.to_owned());
            let items = build_runtime_list([ctor, original]);
            wrap(TAG_SEXP_LIST, items)
        }
        TAG_SEXP_SYM => {
            // Symbol name (string ptr) -> wrap as SexpStr for the argument.
            // Inc so the new SexpStr owns an independent reference.
            // SAFETY: this tag's field 0 is a retained String reference.
            let field0 = unsafe { child_field(val, 0) };
            let ctor = make_sexp_sym("macros/SexpSym");
            let str_val = wrap(TAG_SEXP_STR, field0.to_owned());
            let items = build_runtime_list([ctor, str_val]);
            wrap(TAG_SEXP_LIST, items)
        }
        TAG_SEXP_LIST => {
            // SAFETY: this tag's field 0 is a retained SList reference.
            let field0 = unsafe { child_field(val, 0) };
            let ctor = make_sexp_sym("macros/SexpList");
            let quoted_list = quote_slist(field0);
            let items = build_runtime_list([ctor, quoted_list]);
            wrap(TAG_SEXP_LIST, items)
        }
        TAG_SEXP_BRACKET => {
            // SAFETY: this tag's field 0 is a retained SList reference.
            let field0 = unsafe { child_field(val, 0) };
            let ctor = make_sexp_sym("macros/SexpBracket");
            let quoted_list = quote_slist(field0);
            let items = build_runtime_list([ctor, quoted_list]);
            wrap(TAG_SEXP_LIST, items)
        }
        // Every Sexp value carries one of the closed constructor tags above, so
        // this arm is a defect, not a language failure: end the process at
        // once without unwinding (design §2.5). The diagnostic write ignores
        // its error: `eprintln!` panics, and so unwinds, when stderr fails.
        unknown => {
            use std::io::Write as _;
            let _ = writeln!(
                std::io::stderr(),
                "cranelisp: defect: quote-sexp read unknown Sexp tag {unknown}"
            );
            std::process::abort()
        }
    }
}

/// Quote an SList into constructor source code.
///
/// SNil -> SexpSym("macros/SNil")
/// SCons(head, tail) -> SexpList([SexpSym("macros/SCons"), quote_sexp(head), quote_slist(tail)])
fn quote_slist(slist: Borrowed<'_>) -> Owned {
    let items = unsafe { read_slist(slist) };
    // Use the non-consuming builder for sub-items: ownership of each item
    // stays with the parent SList, which the caller will eventually
    // release via `consume_sexp` at the top-level quote_sexp.
    let quoted: Vec<Owned> = items.into_iter().map(quote_sexp_build).collect();

    let nil = make_sexp_sym("macros/SNil");
    quoted.into_iter().rev().fold(nil, |acc, item| {
        let scons_sym = make_sexp_sym("macros/SCons");
        let list_items = build_runtime_list([scons_sym, item, acc]);
        wrap(TAG_SEXP_LIST, list_items)
    })
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests;
