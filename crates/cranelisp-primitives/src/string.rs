//! User-callable string primitives — primitives-surface presentation.
//!
//! The kebab-case string operations callable from user code (`str-concat`,
//! `str-eq`, `substring`, `split`, `to-upper`, …) belong to the **primitives**
//! bounded context — they are addressable via the synthetic `primitives`
//! module's symbol table with kebab-case JIT names.
//!
//! ## Heap representation boundaries
//!
//! These bodies hold String semantics, not the String or Vec layout. Every
//! String read goes through
//! [`cranelisp_intrinsics::heap_string::read_string_as_str`], whose text lives
//! as long as the borrow that reached it; lengths and bytes come from that
//! text. `split`/`join` cross through the owned-construction and scoped-read
//! operations in [`cranelisp_intrinsics::vec_runtime`].
//!
//! ## Unicode text
//!
//! A `String` is Unicode text whose unit is the scalar value (spec §3.1).
//! Bodies that count or take a position walk the UTF-8 text forward through
//! the one index step, `advance_scalars`, and slice only at boundaries it
//! returns, so no body cuts a scalar. Matching bodies compare encodings, which
//! for valid UTF-8 match only at scalar boundaries.
//!
//! ## Consuming convention (Decision 24)
//!
//! The generated extern wrappers take ownership of every heap argument. The
//! bodies here state that by type: each heap argument arrives as `Owned` and
//! is either discharged exactly once through the intrinsics consume funnel
//! (`rc::consume_shallow`, `drop::consume_*`) or, in `string-identity`, moved
//! into the result (design `design/primitives/primitives.md` §2.4).

use cranelisp_intrinsics::handle::Owned;
use cranelisp_intrinsics::heap_string::{alloc_string, read_string_as_str};
use cranelisp_intrinsics::vec_runtime::{vec_strings_from_owned, with_vec_strings};
use cranelisp_intrinsics::{drop as drop_glue, rc};

use crate::abi_facts::adopt_produced_value;

// ---------------------------------------------------------------------------
// Extern C interface — user-callable string primitives.
// ---------------------------------------------------------------------------

/// Concatenate two strings. Returns a new string (rc=1).
///
/// Decision 24: consuming convention — dec both heap args.
pub(crate) fn str_concat(a: Owned, b: Owned) -> Owned {
    // SAFETY: `a` owns a live String.
    let a_str = unsafe { read_string_as_str(a.as_borrowed()) };
    // SAFETY: `b` owns a live String.
    let b_str = unsafe { read_string_as_str(b.as_borrowed()) };

    let combined = format!("{a_str}{b_str}");
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    let result = unsafe { adopt_produced_value(alloc_string(combined.as_bytes()) as i64) };
    rc::consume_shallow(a);
    rc::consume_shallow(b);
    result
}

/// String equality over scalar sequences, with no normalisation. Returns 1
/// (true) or 0 (false). Comparing the UTF-8 encodings is exactly that.
///
/// Decision 24: consuming convention — dec both heap args.
pub(crate) fn str_eq(a: Owned, b: Owned) -> i64 {
    // SAFETY: `a` owns a live String.
    let a_str = unsafe { read_string_as_str(a.as_borrowed()) };
    // SAFETY: `b` owns a live String.
    let b_str = unsafe { read_string_as_str(b.as_borrowed()) };
    let result = if a_str == b_str { 1 } else { 0 };
    rc::consume_shallow(a);
    rc::consume_shallow(b);
    result
}

/// String inequality — logical negation of `str-eq`.
/// Returns 1 (true) when the strings differ, 0 (false) when equal.
/// This is the `Eq.!=` String dispatch target (`spec/07-traits.md §7.7.2`),
/// the not-equal counterpart of `str-eq` exactly as `neq-i64` is to `eq-i64`.
///
/// Decision 24: consuming convention — dec both heap args.
pub(crate) fn neq_string(a: Owned, b: Owned) -> i64 {
    // SAFETY: `a` owns a live String.
    let a_str = unsafe { read_string_as_str(a.as_borrowed()) };
    // SAFETY: `b` owns a live String.
    let b_str = unsafe { read_string_as_str(b.as_borrowed()) };
    let result = if a_str != b_str { 1 } else { 0 };
    rc::consume_shallow(a);
    rc::consume_shallow(b);
    result
}

/// The number of Unicode scalar values.
///
/// Decision 24: consuming convention — dec the heap arg.
pub(crate) fn str_len(s: Owned) -> i64 {
    // SAFETY: `s` owns a live String.
    let len = unsafe { read_string_as_str(s.as_borrowed()) }
        .chars()
        .count() as i64;
    rc::consume_shallow(s);
    len
}

/// Identity function for strings: moves the argument's owner into the result,
/// as its `AliasOf(0)` declaration states.
pub(crate) fn string_identity(s: Owned) -> Owned {
    s
}

/// `(substring s from n)`: the scalars at positions `[from, from + n)` that lie
/// within the string, as a new String; `""` when there are none.
///
/// Neither `from + n` nor `-from` is formed: for a negative `from` the
/// positions before the string use up part of `n`, and `n + from` has
/// operands of opposite sign.
///
/// Decision 24: consuming convention — dec the heap arg.
pub(crate) fn str_substring(s: Owned, from: i64, n: i64) -> Owned {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    let range = if n <= 0 {
        0..0
    } else if from >= 0 {
        let start = advance_scalars(src, 0, from);
        start..advance_scalars(src, start, n)
    } else {
        0..advance_scalars(src, 0, n + from)
    };
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    let result = unsafe { adopt_produced_value(alloc_string(src[range].as_bytes()) as i64) };
    rc::consume_shallow(s);
    result
}

/// The scalar at index `idx` as a one-scalar String; `""` when `idx` is
/// negative or at or past the length.
///
/// Decision 24: consuming convention — dec the heap arg.
pub(crate) fn str_char_at(s: Owned, idx: i64) -> Owned {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    let scalar = if idx < 0 {
        ""
    } else {
        let start = advance_scalars(src, 0, idx);
        &src[start..advance_scalars(src, start, 1)]
    };
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    let result = unsafe { adopt_produced_value(alloc_string(scalar.as_bytes()) as i64) };
    rc::consume_shallow(s);
    result
}

/// Split a string by a separator into a Vec of new Strings. A non-empty
/// separator keeps every piece, including empty ones at either end and
/// between adjacent separators. An empty separator yields the scalars only,
/// one String each, so `""` splits to `[]`; Rust's `str::split("")` would add
/// an empty piece at each end.
///
/// Decision 24: consuming convention — dec both heap args.
pub(crate) fn str_split(s: Owned, sep: Owned) -> Owned {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    // SAFETY: `sep` owns a live String.
    let sep_str = unsafe { read_string_as_str(sep.as_borrowed()) };

    let pieces: Vec<&str> = if sep_str.is_empty() {
        scalars(src).collect()
    } else {
        src.split(sep_str).collect()
    };
    let elements = pieces
        .into_iter()
        .map(|part| {
            // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
            unsafe { adopt_produced_value(alloc_string(part.as_bytes()) as i64) }
        })
        .collect::<Vec<_>>();

    // SAFETY: every element is the one owned reference to a fresh String.
    let vec_base = unsafe { vec_strings_from_owned(elements) };

    rc::consume_shallow(s);
    rc::consume_shallow(sep);
    vec_base
}

/// Join a Vec of strings with a separator. Separator is the first argument.
///
/// Decision 24: consumes the separator and the Vec-of-Strings (elements, Vec
/// header and data buffer) once each, after the result is allocated.
pub(crate) fn str_join(sep: Owned, vec: Owned) -> Owned {
    // SAFETY: `sep` owns a live String.
    let sep_str = unsafe { read_string_as_str(sep.as_borrowed()) };

    // SAFETY: `vec` owns a live Vec-of-String, which nothing mutates during
    // the callback.
    let joined = unsafe {
        with_vec_strings(vec.as_borrowed(), |elements| {
            let parts = elements
                .iter()
                .map(|&element| {
                    // SAFETY: each element borrows a live String of the Vec.
                    read_string_as_str(element)
                })
                .collect::<Vec<_>>();
            parts.join(sep_str)
        })
    };
    // The element borrows ended with the callback, before this allocation.
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    let result = unsafe { adopt_produced_value(alloc_string(joined.as_bytes()) as i64) };

    rc::consume_shallow(sep);
    drop_glue::consume_vec_of_string(vec);

    result
}

/// `(replace s from to)`, defined as `(join to (split s from))`, as a new
/// String. An empty `from` inserts `to` between scalars only; Rust's
/// `str::replace("", …)` would also insert at both ends.
///
/// Decision 24: consuming convention — dec all three heap args.
pub(crate) fn str_replace(s: Owned, from: Owned, to: Owned) -> Owned {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    // SAFETY: `from` owns a live String.
    let from_str = unsafe { read_string_as_str(from.as_borrowed()) };
    // SAFETY: `to` owns a live String.
    let to_str = unsafe { read_string_as_str(to.as_borrowed()) };
    let replaced = if from_str.is_empty() {
        scalars(src).collect::<Vec<_>>().join(to_str)
    } else {
        src.replace(from_str, to_str)
    };
    let raw = alloc_string(replaced.as_bytes()) as i64;
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    let result = unsafe { adopt_produced_value(raw) };
    rc::consume_shallow(s);
    rc::consume_shallow(from);
    rc::consume_shallow(to);
    result
}

/// Trim leading and trailing whitespace. Returns a new string.
///
/// Decision 24: consuming convention — dec the heap arg.
pub(crate) fn str_trim(s: Owned) -> Owned {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    let result = unsafe { adopt_produced_value(alloc_string(src.trim().as_bytes()) as i64) };
    rc::consume_shallow(s);
    result
}

/// Returns 1 if `s` starts with `prefix`, 0 otherwise.
///
/// Decision 24: consuming convention — dec both heap args.
pub(crate) fn str_starts_with(s: Owned, prefix: Owned) -> i64 {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    // SAFETY: `prefix` owns a live String.
    let prefix_str = unsafe { read_string_as_str(prefix.as_borrowed()) };
    let result = if src.starts_with(prefix_str) { 1 } else { 0 };
    rc::consume_shallow(s);
    rc::consume_shallow(prefix);
    result
}

/// Returns 1 if `s` ends with `suffix`, 0 otherwise.
///
/// Decision 24: consuming convention — dec both heap args.
pub(crate) fn str_ends_with(s: Owned, suffix: Owned) -> i64 {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    // SAFETY: `suffix` owns a live String.
    let suffix_str = unsafe { read_string_as_str(suffix.as_borrowed()) };
    let result = if src.ends_with(suffix_str) { 1 } else { 0 };
    rc::consume_shallow(s);
    rc::consume_shallow(suffix);
    result
}

/// Returns 1 if `s` contains `needle`, 0 otherwise.
///
/// Decision 24: consuming convention — dec both heap args.
pub(crate) fn str_contains(s: Owned, needle: Owned) -> i64 {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    // SAFETY: `needle` owns a live String.
    let needle_str = unsafe { read_string_as_str(needle.as_borrowed()) };
    let result = if src.contains(needle_str) { 1 } else { 0 };
    rc::consume_shallow(s);
    rc::consume_shallow(needle);
    result
}

/// Convert string to uppercase. Returns a new string.
///
/// Decision 24: consuming convention — dec the heap arg.
pub(crate) fn str_to_upper(s: Owned) -> Owned {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    let result =
        unsafe { adopt_produced_value(alloc_string(src.to_uppercase().as_bytes()) as i64) };
    rc::consume_shallow(s);
    result
}

/// Convert string to lowercase. Returns a new string.
///
/// Decision 24: consuming convention — dec the heap arg.
pub(crate) fn str_to_lower(s: Owned) -> Owned {
    // SAFETY: `s` owns a live String.
    let src = unsafe { read_string_as_str(s.as_borrowed()) };
    // SAFETY: `alloc_string` returned a fully initialized fresh RC=1 String.
    let result =
        unsafe { adopt_produced_value(alloc_string(src.to_lowercase().as_bytes()) as i64) };
    rc::consume_shallow(s);
    result
}

/// Each Unicode scalar value of `text` as its own slice.
fn scalars(text: &str) -> impl Iterator<Item = &str> {
    text.char_indices()
        .map(|(start, scalar)| &text[start..start + scalar.len_utf8()])
}

/// The byte boundary `count` Unicode scalar values after the boundary `from`
/// in `text`, stopping at the end of the text. A count of zero or less
/// advances nothing; the count is never converted while negative, so the
/// `Int` extremes need no special case (design §2.6).
fn advance_scalars(text: &str, from: usize, count: i64) -> usize {
    if count <= 0 {
        return from;
    }
    let rest = &text[from..];
    match rest.char_indices().nth(count as usize) {
        Some((offset, _)) => from + offset,
        None => text.len(),
    }
}

#[cfg(test)]
mod tests;
