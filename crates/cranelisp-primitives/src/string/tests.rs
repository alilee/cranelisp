use super::*;
use cranelisp_intrinsics::alloc;

// spec: appendix-a-builtins §A.3 — str-concat concatenates two strings
// Decision 24: str_concat consumes both heap args — only dealloc the result.
#[test]
fn test_str_concat() {
    let a = alloc_string(b"hello, ") as i64;
    let b = alloc_string(b"world!") as i64;
    let result = str_concat(
        crate::abi_facts::test_owned(a),
        crate::abi_facts::test_owned(b),
    );
    unsafe {
        assert_eq!(read_string_as_str(result.as_borrowed()), "hello, world!");
    }
    rc::consume_shallow(result);
}

// spec: appendix-a-builtins §A.3 — str-eq returns 1 for equal strings
#[test]
fn test_str_eq_equal() {
    let a = alloc_string(b"same") as i64;
    let b = alloc_string(b"same") as i64;
    assert_eq!(
        str_eq(
            crate::abi_facts::test_owned(a),
            crate::abi_facts::test_owned(b)
        ),
        1
    );
}

// spec: appendix-a-builtins §A.3 — str-eq returns 0 for different strings
#[test]
fn test_str_eq_not_equal() {
    let a = alloc_string(b"hello") as i64;
    let b = alloc_string(b"world") as i64;
    assert_eq!(
        str_eq(
            crate::abi_facts::test_owned(a),
            crate::abi_facts::test_owned(b)
        ),
        0
    );
}

// spec: 07-traits §7.7.2 — neq-string returns 0 (false) for equal strings
// (logical negation of str-eq; the `Eq.!=` String dispatch target).
#[test]
fn test_neq_string_equal() {
    let a = alloc_string(b"same") as i64;
    let b = alloc_string(b"same") as i64;
    assert_eq!(
        neq_string(
            crate::abi_facts::test_owned(a),
            crate::abi_facts::test_owned(b)
        ),
        0
    );
}

// spec: 07-traits §7.7.2 — neq-string returns 1 (true) for different strings.
#[test]
fn test_neq_string_not_equal() {
    let a = alloc_string(b"a") as i64;
    let b = alloc_string(b"b") as i64;
    assert_eq!(
        neq_string(
            crate::abi_facts::test_owned(a),
            crate::abi_facts::test_owned(b)
        ),
        1
    );
}

// spec: design/primitives/primitives.md §2.4 — string-identity moves its
// owner into its result: the same allocation, neither minted nor discharged,
// so the result's one discharge frees it.
#[test]
fn string_identity_moves_its_owner_into_the_result() {
    let raw = alloc_string(b"identity") as i64;
    let result = string_identity(crate::abi_facts::test_owned(raw));
    assert_eq!(result.raw_for_read(), raw);

    rc::consume_shallow(result);
    assert!(!alloc::is_live(raw as usize));
}

// spec: appendix-a-builtins §A.3 — trim removes whitespace
#[test]
fn test_str_trim() {
    let s = alloc_string(b"  hi  ") as i64;
    let result = str_trim(crate::abi_facts::test_owned(s));
    unsafe {
        assert_eq!(read_string_as_str(result.as_borrowed()), "hi");
    }
    rc::consume_shallow(result);
}

// spec: appendix-a-builtins §A.3 — starts-with? returns 1 on prefix match
#[test]
fn test_str_starts_with() {
    let s = alloc_string(b"hello world") as i64;
    let prefix = alloc_string(b"hello") as i64;
    assert_eq!(
        str_starts_with(
            crate::abi_facts::test_owned(s),
            crate::abi_facts::test_owned(prefix)
        ),
        1
    );
}

// spec: appendix-a-builtins §A.3 — replace replaces all occurrences
#[test]
fn test_str_replace() {
    let s = alloc_string(b"aaabbb") as i64;
    let from = alloc_string(b"a") as i64;
    let to = alloc_string(b"X") as i64;
    let result = str_replace(
        crate::abi_facts::test_owned(s),
        crate::abi_facts::test_owned(from),
        crate::abi_facts::test_owned(to),
    );
    unsafe {
        assert_eq!(read_string_as_str(result.as_borrowed()), "XXXbbb");
    }
    rc::consume_shallow(result);
}

// spec: appendix-a-builtins §A.3 — split returns every delimited String.
#[test]
fn split_constructs_owned_string_elements() {
    let source = alloc_string(b"alpha,,omega") as i64;
    let separator = alloc_string(b",") as i64;
    let result = str_split(
        crate::abi_facts::test_owned(source),
        crate::abi_facts::test_owned(separator),
    );

    // SAFETY: `result` is the live Vec-of-String returned by `str_split` and
    // remains immutable for the callback.
    let actual = unsafe {
        cranelisp_intrinsics::vec_runtime::with_vec_strings(result.as_borrowed(), |elements| {
            elements
                .iter()
                .map(|&element| read_string_as_str(element).to_owned())
                .collect::<Vec<_>>()
        })
    };
    assert_eq!(actual, ["alpha", "", "omega"]);

    drop_glue::consume_vec_of_string(result);
}

// spec: appendix-a-builtins §A.3 — splitting an empty String is a one-element
// Vec containing the empty String, matching Rust/Cranelisp String semantics.
#[test]
fn split_empty_string_returns_one_owned_empty_element() {
    let source = alloc_string(b"") as i64;
    let separator = alloc_string(b",") as i64;
    let result = str_split(
        crate::abi_facts::test_owned(source),
        crate::abi_facts::test_owned(separator),
    );

    // SAFETY: `result` is live and immutable for the callback.
    let actual = unsafe {
        cranelisp_intrinsics::vec_runtime::with_vec_strings(result.as_borrowed(), |elements| {
            elements
                .iter()
                .map(|&element| read_string_as_str(element).to_owned())
                .collect::<Vec<_>>()
        })
    };
    assert_eq!(actual, [""]);

    drop_glue::consume_vec_of_string(result);
}

// spec: appendix-a-builtins §A.3 — join borrows Vec elements while producing
// a fresh String, then consumes the input Vec and its owned elements.
#[test]
fn split_join_roundtrip_preserves_delimiter_and_lifetimes() {
    let source = alloc_string(b"left::middle::right") as i64;
    let split_separator = alloc_string(b"::") as i64;
    let parts = str_split(
        crate::abi_facts::test_owned(source),
        crate::abi_facts::test_owned(split_separator),
    );
    let parts_raw = parts.raw_for_read();
    // SAFETY: `parts` is live and immutable for the callback. Copying these
    // words records allocation identities only; it does not create ownership.
    let element_allocations = unsafe {
        cranelisp_intrinsics::vec_runtime::with_vec_strings(parts.as_borrowed(), |elements| {
            elements
                .iter()
                .map(|element| element.raw_for_read())
                .collect::<Vec<_>>()
        })
    };
    assert!(alloc::is_live(parts_raw as usize));
    assert!(
        element_allocations
            .iter()
            .all(|element| alloc::is_live(*element as usize))
    );
    let join_separator = alloc_string(b"::") as i64;

    let result = str_join(crate::abi_facts::test_owned(join_separator), parts);
    let result_raw = result.raw_for_read();
    assert!(alloc::is_live(result_raw as usize));
    assert!(!alloc::is_live(parts_raw as usize));
    assert!(
        element_allocations
            .iter()
            .all(|element| !alloc::is_live(*element as usize))
    );
    // SAFETY: `result` is the fresh live HeapString returned by `str_join`.
    unsafe {
        assert_eq!(
            read_string_as_str(result.as_borrowed()),
            "left::middle::right"
        );
    }
    rc::consume_shallow(result);
    assert!(!alloc::is_live(result_raw as usize));
}

// spec: appendix-a-builtins §A.3 — joining an empty Vec returns an empty
// String and consumes the Vec without touching nonexistent elements.
#[test]
fn join_empty_vec_returns_empty_string() {
    // SAFETY: the empty input transfers no HeapString owned references.
    let empty = unsafe { cranelisp_intrinsics::vec_runtime::vec_strings_from_owned(Vec::new()) };
    let separator = alloc_string(b",") as i64;

    let result = str_join(crate::abi_facts::test_owned(separator), empty);
    // SAFETY: `result` is the fresh live HeapString returned by `str_join`.
    unsafe {
        assert_eq!(read_string_as_str(result.as_borrowed()), "");
    }
    rc::consume_shallow(result);
}

#[test]
fn split_and_join_do_not_encode_vec_layout() {
    let source = include_str!("../string.rs");
    assert!(!source.contains("vec_runtime::{DATA_PTR_OFFSET"));
    assert!(!source.contains(".add(DATA_PTR_OFFSET)"));
    assert!(!source.contains(".add(LEN_OFFSET)"));
    assert!(!source.contains("vec_runtime::vec_new"));
    assert!(source.contains("vec_strings_from_owned"));
    assert!(source.contains("with_vec_strings"));
}

// spec: appendix-a-builtins §A.3 — to-upper / to-lower
#[test]
fn test_str_case() {
    let s = alloc_string(b"Hello") as i64;
    let upper = str_to_upper(crate::abi_facts::test_owned(s));
    unsafe {
        assert_eq!(read_string_as_str(upper.as_borrowed()), "HELLO");
    }
    rc::consume_shallow(upper);
    let s = alloc_string(b"Hello") as i64;
    let lower = str_to_lower(crate::abi_facts::test_owned(s));
    unsafe {
        assert_eq!(read_string_as_str(lower.as_borrowed()), "hello");
    }
    rc::consume_shallow(lower);
}

// ---------------------------------------------------------------------------
// Unicode scalar values (spec §3.1, A.3; design §2.6)
// ---------------------------------------------------------------------------

/// One-, two-, three- and four-byte scalars: 4 scalars in 10 bytes.
const MIXED: &str = "aé€😀";
const FIXTURES: [&str; 6] = ["", "a", "é", "€", "😀", MIXED];

fn owned_text(text: &str) -> Owned {
    crate::abi_facts::test_owned(alloc_string(text.as_bytes()) as i64)
}

/// Read a String result and release it.
fn take_text(result: Owned) -> String {
    // SAFETY: `result` owns a live String until the release below.
    let text = unsafe { read_string_as_str(result.as_borrowed()) }.to_owned();
    rc::consume_shallow(result);
    text
}

/// Read a Vec-of-String result and release it.
fn take_pieces(result: Owned) -> Vec<String> {
    // SAFETY: `result` is a live Vec-of-String, immutable for the callback.
    let pieces = unsafe {
        cranelisp_intrinsics::vec_runtime::with_vec_strings(result.as_borrowed(), |elements| {
            elements
                .iter()
                .map(|&element| read_string_as_str(element).to_owned())
                .collect::<Vec<_>>()
        })
    };
    drop_glue::consume_vec_of_string(result);
    pieces
}

fn len(text: &str) -> i64 {
    str_len(owned_text(text))
}

fn char_at(text: &str, idx: i64) -> String {
    take_text(str_char_at(owned_text(text), idx))
}

fn substring(text: &str, from: i64, n: i64) -> String {
    take_text(str_substring(owned_text(text), from, n))
}

fn split(text: &str, sep: &str) -> Vec<String> {
    take_pieces(str_split(owned_text(text), owned_text(sep)))
}

fn join(sep: &str, pieces: &[String]) -> String {
    let owners = pieces.iter().map(|piece| owned_text(piece)).collect();
    // SAFETY: every element is the one owned reference to a fresh String.
    let parts = unsafe { cranelisp_intrinsics::vec_runtime::vec_strings_from_owned(owners) };
    take_text(str_join(owned_text(sep), parts))
}

fn replace(text: &str, old: &str, new: &str) -> String {
    take_text(str_replace(
        owned_text(text),
        owned_text(old),
        owned_text(new),
    ))
}

// spec: design/primitives/primitives.md §2.6 — the shared index step advances
// whole scalars from a byte boundary, stops at the end of the text, and
// advances nothing for a count of zero or less, including `Int.MIN`.
#[test]
fn index_step_advances_whole_scalars_and_stops_at_the_end() {
    assert_eq!(advance_scalars(MIXED, 0, 0), 0);
    assert_eq!(advance_scalars(MIXED, 0, 1), 1);
    assert_eq!(advance_scalars(MIXED, 0, 2), 3);
    assert_eq!(advance_scalars(MIXED, 0, 3), 6);
    assert_eq!(advance_scalars(MIXED, 0, 4), 10);
    assert_eq!(advance_scalars(MIXED, 0, 5), 10);
    assert_eq!(advance_scalars(MIXED, 1, 2), 6);
    assert_eq!(advance_scalars(MIXED, 6, 1), 10);
    assert_eq!(advance_scalars(MIXED, 10, 1), 10);
    assert_eq!(advance_scalars(MIXED, 3, -1), 3);
    assert_eq!(advance_scalars(MIXED, 3, i64::MIN), 3);
    assert_eq!(advance_scalars(MIXED, 0, i64::MAX), 10);
    assert_eq!(advance_scalars("", 0, 1), 0);
    assert_eq!(advance_scalars("", 0, i64::MAX), 0);
}

// spec: spec/03-types.md §3.1; appendix-a-builtins §A.3 — str-len counts Unicode scalar values, not bytes.
#[test]
fn str_len_counts_scalar_values() {
    assert_eq!(len(""), 0);
    assert_eq!(len("hello"), 5);
    assert_eq!(len("é"), 1);
    assert_eq!(len("€"), 1);
    assert_eq!(len("😀"), 1);
    assert_eq!(len(MIXED), 4);
    // A precomposed é is one scalar; e followed by U+0301 is two.
    assert_eq!(len("e\u{301}"), 2);
}

// spec: appendix-a-builtins §A.3 — char-at indexes scalars; out of bounds, on either side, is "".
#[test]
fn char_at_indexes_scalar_values_with_empty_out_of_bounds() {
    assert_eq!(char_at(MIXED, i64::MIN), "");
    assert_eq!(char_at(MIXED, -1), "");
    assert_eq!(char_at(MIXED, 0), "a");
    assert_eq!(char_at(MIXED, 1), "é");
    assert_eq!(char_at(MIXED, 2), "€");
    assert_eq!(char_at(MIXED, 3), "😀");
    assert_eq!(char_at(MIXED, 4), "");
    assert_eq!(char_at(MIXED, i64::MAX), "");
    assert_eq!(char_at("", 0), "");
    assert_eq!(char_at("", i64::MIN), "");
}

// spec: appendix-a-builtins §A.3 — (substring x from n) takes the scalars at [from, from + n) within the string.
#[test]
fn substring_takes_scalar_range_from_and_length() {
    assert_eq!(substring("hello world", 6, 5), "world");
    assert_eq!(substring(MIXED, 0, 4), MIXED);
    assert_eq!(substring(MIXED, 1, 2), "é€");
    assert_eq!(substring(MIXED, 2, 1), "€");
    assert_eq!(substring(MIXED, 3, 1), "😀");
    assert_eq!(substring(MIXED, 1, 99), "é€😀");
}

// spec: appendix-a-builtins §A.3 — an empty intersection is "": n <= 0, from at or past the end.
#[test]
fn substring_empty_intersections_are_empty() {
    assert_eq!(substring(MIXED, 1, 0), "");
    assert_eq!(substring(MIXED, 1, -1), "");
    assert_eq!(substring(MIXED, 4, 1), "");
    assert_eq!(substring(MIXED, 5, 1), "");
    assert_eq!(substring(MIXED, -2, 2), "");
    assert_eq!(substring(MIXED, -5, 4), "");
    assert_eq!(substring("", 0, 1), "");
}

// spec: appendix-a-builtins §A.3 — a negative from counts positions before the string against n.
#[test]
fn substring_negative_from_intersects_from_the_start() {
    assert_eq!(substring(MIXED, -1, 2), "a");
    assert_eq!(substring(MIXED, -2, 4), "aé");
    assert_eq!(substring(MIXED, -1, 99), MIXED);
}

// spec: appendix-a-builtins §A.3; S126-Q9 — no overflow at the Int extremes:
// the body never forms from + n, nor -from.
#[test]
fn substring_at_int_extremes_does_not_overflow() {
    assert_eq!(substring(MIXED, i64::MAX, i64::MAX), "");
    assert_eq!(substring(MIXED, 0, i64::MAX), MIXED);
    assert_eq!(substring(MIXED, 2, i64::MAX), "€😀");
    assert_eq!(substring(MIXED, i64::MAX, 1), "");
    assert_eq!(substring(MIXED, i64::MIN, i64::MAX), "");
    assert_eq!(substring(MIXED, i64::MIN, 1), "");
    assert_eq!(substring(MIXED, 0, i64::MIN), "");
    assert_eq!(substring(MIXED, i64::MIN, i64::MIN), "");
    assert_eq!(substring(MIXED, -1, i64::MAX), MIXED);
}

// spec: appendix-a-builtins §A.3 — for every index below the length, char-at
// equals substring of length 1, and neither cuts a scalar.
#[test]
fn char_at_equals_one_scalar_substring() {
    for text in FIXTURES {
        for idx in 0..len(text) {
            let scalar = char_at(text, idx);
            assert_eq!(scalar, substring(text, idx, 1), "{text:?} at {idx}");
            assert_eq!(scalar.chars().count(), 1, "{text:?} at {idx}");
        }
    }
}

// spec: appendix-a-builtins §A.3 — a non-empty separator keeps every piece,
// including empty ones at both ends and between adjacent separators, and
// joining them with the separator gives back the input.
#[test]
fn split_keeps_every_piece_and_join_restores_the_input() {
    assert_eq!(split(",a,,b,", ","), ["", "a", "", "b", ""]);
    assert_eq!(split("", ","), [""]);
    assert_eq!(split("é€é", "€"), ["é", "é"]);
    for (text, sep) in [
        (",a,,b,", ","),
        ("", ","),
        ("é€é", "€"),
        (MIXED, "é"),
        ("::", ":"),
    ] {
        assert_eq!(join(sep, &split(text, sep)), text, "{text:?} by {sep:?}");
    }
}

// spec: appendix-a-builtins §A.3 — an empty separator yields the scalar
// values only, with no empty piece at either end; (split "" "") is [].
#[test]
fn split_on_empty_separator_yields_scalars_only() {
    assert_eq!(split("ab", ""), ["a", "b"]);
    assert_eq!(split(MIXED, ""), ["a", "é", "€", "😀"]);
    assert_eq!(split("", ""), Vec::<String>::new());
}

// spec: appendix-a-builtins §A.3 — an empty old inserts new between scalars
// only; (replace "" "" "-") is "".
#[test]
fn replace_with_empty_old_inserts_between_scalars_only() {
    assert_eq!(replace("ae", "", "-"), "a-e");
    assert_eq!(replace(MIXED, "", "|"), "a|é|€|😀");
    assert_eq!(replace("a", "", "-"), "a");
    assert_eq!(replace("", "", "-"), "");
}

// spec: appendix-a-builtins §A.3 — (replace x old new) = (join new (split x old)) on every fixture.
#[test]
fn replace_equals_join_over_split() {
    let olds = ["", ",", "é", "€😀", "missing"];
    let inputs = [",a,,b,", "", MIXED, "éé€😀é", "abc"];
    for text in inputs {
        for old in olds {
            for new in ["", "-", "😀"] {
                assert_eq!(
                    replace(text, old, new),
                    join(new, &split(text, old)),
                    "replace {text:?} {old:?} {new:?}"
                );
            }
        }
    }
}

// spec: design/primitives/primitives.md §2.4 — each scalar body discharges its
// String once and returns one fresh String, including the empty results.
#[test]
fn scalar_bodies_balance_allocations() {
    let a0 = alloc::alloc_count();
    let d0 = alloc::dealloc_count();
    let _ = len(MIXED);
    let _ = char_at(MIXED, 2);
    let _ = char_at(MIXED, -1);
    let _ = substring(MIXED, 1, 2);
    let _ = substring(MIXED, 0, 0);
    let _ = split(MIXED, "");
    let _ = replace(MIXED, "", "-");
    assert_eq!(alloc::alloc_count() - a0, alloc::dealloc_count() - d0);
}
