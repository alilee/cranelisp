//! The `Int` operations whose result is a heap value: `int-to-string`,
//! `parse-int` and `div-i64`. The last two share one `Option Int` builder
//! (design `design/primitives/primitives.md` §2.5).

use cranelisp_intrinsics::handle::Owned;
use cranelisp_intrinsics::heap_string;
use cranelisp_intrinsics::rc;
use cranelisp_types::{OPTION_REPR, TAG_NONE, TAG_SOME};

use crate::abi_facts::adopt_produced_value;
use crate::adt::{AdtField, adt_node, fieldless_value};

/// Convert an integer to its decimal string representation.
/// Returns a new String (rc=1).
pub(crate) fn int_to_string(n: i64) -> Owned {
    let s = n.to_string();
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    unsafe { adopt_produced_value(heap_string::alloc_string(s.as_bytes()) as i64) }
}

/// Build an `Option Int`: `Some(n)` is a fresh one-field node, and `None` is
/// built as `OPTION_REPR` holds a field-less constructor (design §2.7).
fn option_int(value: Option<i64>) -> Owned {
    match value {
        Some(n) => adt_node(TAG_SOME, [AdtField::Scalar(n)]),
        // SAFETY: `TAG_NONE` is `primitives/Option`'s field-less constructor
        // and `OPTION_REPR` is that type's case.
        None => unsafe { fieldless_value(OPTION_REPR, TAG_NONE) },
    }
}

/// Parse a decimal integer, ignoring surrounding whitespace; `None` on failure.
/// Consumes its String argument (Decision 24).
pub(crate) fn parse_int(s: Owned) -> Owned {
    // SAFETY: `s` owns a live String.
    let str_val = unsafe { heap_string::read_string_as_str(s.as_borrowed()) };
    let result = option_int(str_val.trim().parse::<i64>().ok());
    rc::consume_shallow(s);
    result
}

/// `div-i64` (spec §12.7.3): the quotient truncated toward zero, or `None`
/// for a zero divisor and for `Int.MIN / -1`. This body is the operation's one
/// realisation; backend calls it through its slot.
pub(crate) fn div_i64(a: i64, b: i64) -> Owned {
    option_int(a.checked_div(b))
}

#[cfg(test)]
pub(crate) mod tests;
