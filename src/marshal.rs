//! Marshal: convert between compiler Sexp and runtime Sexp ADT values.
//!
//! Used by the macro executor to pass arguments to and receive results from
//! compiled macro functions. Construction produces one owned tree. Storing a
//! child transfers its owner to the parent, and reading uses a borrow tied to
//! the live root.

use std::collections::HashMap;

use cranelisp_intrinsics::alloc::HeapAdt;
use cranelisp_intrinsics::handle::{Borrowed, Owned};

use cranelisp_types::{
    ModuleFullPath, ReferenceScope, SLIST_REPR, Sexp, Span, SumRepr, SumWord, TAG_SCONS,
    TAG_SEXP_ANNOTATED, TAG_SEXP_BOOL, TAG_SEXP_BRACKET, TAG_SEXP_FLOAT, TAG_SEXP_INT,
    TAG_SEXP_LIST, TAG_SEXP_STR, TAG_SEXP_SYM, TAG_SNIL,
};

// Sexp and SList cells are data-constructor values; their layout is
// `HeapAdt`'s (BC §4b invariant 2).
const TAG_OFFSET: usize = HeapAdt::TAG_OFFSET as usize;
const FIELD0_OFFSET: usize = HeapAdt::field_offset(0) as usize;
const FIELD1_OFFSET: usize = HeapAdt::field_offset(1) as usize;

// ---------------------------------------------------------------------------
// Sexp -> Runtime ADT (heap allocation)
// ---------------------------------------------------------------------------

/// Convert a compiler `Sexp` to a runtime Sexp ADT value (heap-allocated).
///
/// Returns the unique owner of the allocated ADT cell. Nested allocations are
/// transferred into their parent, so the returned root owns the complete tree.
#[cfg(test)]
pub fn sexp_to_runtime(sexp: &Sexp) -> Owned {
    marshal(sexp, &mut |_, _, _| {})
}

/// One macro call's marshalled argument list, and a held reference on the
/// name string of every argument symbol
/// (`design/int/expansion-qualification-scope.md` §2.7, §5.2).
pub(crate) struct ClauseCall {
    pub(crate) args: Owned,
    pub(crate) held: HeldSymbolNames,
}

/// References the host holds on argument symbol names for one clause call. A
/// held string's count is never one, so it is neither freed nor rewritten in
/// place, and its address names it alone while the call lasts. It is released
/// only by [`take_clause_result`]. Each name is kept with its argument
/// symbol's span and scope.
pub(crate) struct HeldSymbolNames(Vec<(Owned, HeldArgument)>);

/// The argument symbol a held name string came from.
#[derive(Clone)]
struct HeldArgument {
    span: Span,
    scope: ReferenceScope,
}

impl HeldSymbolNames {
    fn identities(&self) -> HashMap<i64, HeldArgument> {
        self.0
            .iter()
            .map(|(name, argument)| (name.raw_for_read(), argument.clone()))
            .collect()
    }

    fn release(self) {
        for (name, _) in self.0 {
            cranelisp_intrinsics::rc::consume_shallow(name);
        }
    }
}

/// Marshal a macro call's arguments into one owned runtime list, holding a
/// reference on each argument symbol's name.
pub(crate) fn marshal_clause_call(args: &[Sexp]) -> ClauseCall {
    let mut held = Vec::new();
    let mut hold = |name: Borrowed<'_>, span: Span, scope: &ReferenceScope| {
        held.push((
            name.to_owned(),
            HeldArgument {
                span,
                scope: scope.clone(),
            },
        ))
    };
    let marshalled = args.iter().map(|arg| marshal(arg, &mut hold)).collect();
    ClauseCall {
        args: build_runtime_slist(marshalled),
        held: HeldSymbolNames(held),
    }
}

/// A clause's result copied to a compiler `Sexp`, with fresh synthetic spans
/// and each symbol's scope (`design/int/expansion-qualification-scope.md`
/// §5.2): a symbol whose name is one of the call's held argument strings
/// takes its argument symbol's scope, and every other symbol is the
/// template's, `Module` of the macro's defining module. `caller_text` maps the
/// span of each argument's symbol to the span of the argument symbol it came
/// from.
pub(crate) struct Expansion {
    pub(crate) sexp: Sexp,
    pub(crate) caller_text: HashMap<Span, Span>,
}

/// Why a clause's result is refused.
#[derive(Debug)]
pub(crate) enum InvalidClauseResult {
    /// The result nests past `cranelisp_frontend::COMPILATION_NESTING_LIMIT`
    /// (row NL-1), counted from its root at level 1. Refused before it
    /// reaches any other walk.
    TooDeep,
}

/// Adopt a clause's result word, copy it, and release the result and the held
/// argument names exactly once, on both outcomes.
pub(crate) fn take_clause_result(
    result_word: i64,
    held: HeldSymbolNames,
    defining_module: &ModuleFullPath,
) -> Result<Expansion, InvalidClauseResult> {
    // SAFETY: the macro-clause ABI transfers one owned `Sexp` result word to
    // the host. Every `Sexp` constructor has a field, so the word is a block.
    let result = unsafe { Owned::from_abi(result_word) };
    let mut reader = Unmarshal {
        caller_names: held.identities(),
        caller_text: HashMap::new(),
        template_scope: ReferenceScope::Module(defining_module.clone()),
        span: cranelisp_frontend::next_synthetic_span,
        level: 0,
        too_deep: false,
    };
    let sexp = reader.read(result.as_borrowed());
    let outcome = if reader.too_deep {
        Err(InvalidClauseResult::TooDeep)
    } else {
        Ok(Expansion {
            sexp,
            caller_text: reader.caller_text,
        })
    };
    // The intrinsics release walks any depth in constant stack, so a result
    // refused as too deep is released like any other (spec Appendix C §C.7,
    // condition 53; `design/intrinsics/ownership-and-disposal.md` §5.1).
    cranelisp_intrinsics::drop::consume_sexp(result);
    held.release();
    outcome
}

/// Marshal `sexp`, offering each symbol's name string and span to `hold`
/// before the string is stored in its cell.
fn marshal(sexp: &Sexp, hold: &mut dyn FnMut(Borrowed<'_>, Span, &ReferenceScope)) -> Owned {
    match sexp {
        Sexp::Int(n, _) => alloc_sexp_cell(TAG_SEXP_INT, StoredField::Scalar(*n)),
        Sexp::Float(f, _) => {
            alloc_sexp_cell(TAG_SEXP_FLOAT, StoredField::Scalar(f.to_bits() as i64))
        }
        Sexp::Bool(b, _) => {
            alloc_sexp_cell(TAG_SEXP_BOOL, StoredField::Scalar(if *b { 1 } else { 0 }))
        }
        Sexp::Str(s, _) => {
            alloc_sexp_cell(TAG_SEXP_STR, StoredField::Owned(alloc_runtime_string(s)))
        }
        Sexp::Symbol(s, span, scope) => {
            let name = alloc_runtime_string(s);
            hold(name.as_borrowed(), *span, scope);
            alloc_sexp_cell(TAG_SEXP_SYM, StoredField::Owned(name))
        }
        Sexp::List(children, _) => {
            let slist = marshal_children_to_slist(children, hold);
            alloc_sexp_cell(TAG_SEXP_LIST, StoredField::Owned(slist))
        }
        Sexp::Bracket(children, _) => {
            let slist = marshal_children_to_slist(children, hold);
            alloc_sexp_cell(TAG_SEXP_BRACKET, StoredField::Owned(slist))
        }
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => alloc_sexp_pair(
            TAG_SEXP_ANNOTATED,
            marshal(annotation, hold),
            marshal(subject, hold),
        ),
        Sexp::Comment(_, _) => {
            unreachable!(
                "invariant: Comment nodes should not reach marshal (compiler pipeline uses non-preserving reader)"
            )
        }
    }
}

/// Convert a runtime Sexp ADT value back to a compiler `Sexp`.
///
/// All output spans are `Span::SYNTHETIC`.
///
/// # Preconditions
///
/// `val` must be a valid runtime Sexp ADT value: a heap pointer returned by
/// `sexp_to_runtime` or by a JIT-compiled macro function. The heap memory
/// must still be live for the duration of this borrow.
#[cfg(test)]
pub fn runtime_to_sexp(val: Borrowed<'_>) -> Sexp {
    Unmarshal {
        caller_names: HashMap::new(),
        caller_text: HashMap::new(),
        template_scope: ReferenceScope::Enclosing,
        span: || Span::SYNTHETIC,
        level: 0,
        too_deep: false,
    }
    .read(val)
}

/// One copy of a runtime Sexp tree. Each node takes a span from `span`; a
/// symbol whose name string is one of `caller_names` takes its argument's
/// scope and records its span, with its argument's, in `caller_text`, and
/// every other symbol takes `template_scope`.
struct Unmarshal {
    caller_names: HashMap<i64, HeldArgument>,
    caller_text: HashMap<Span, Span>,
    template_scope: ReferenceScope,
    span: fn() -> Span,
    /// The nesting level of the innermost list, vector or annotated form
    /// being read; a root list is level 1.
    level: usize,
    /// Set when a node passes the compilation nesting limit; the read stops
    /// descending there, so its stack stays bounded.
    too_deep: bool,
}

impl Unmarshal {
    /// Copy the live runtime Sexp `val`, which must be a heap value allocated
    /// by the marshaller or by compiled macro code.
    /// A list, a vector or an annotated form takes a level; an atom takes
    /// none, as the frontend counts (`design/frontend/frontend.md` §4).
    fn read(&mut self, val: Borrowed<'_>) -> Sexp {
        // SAFETY: as `read_node`'s: `val` is a heap Sexp cell, whose tag
        // word is at `TAG_OFFSET`.
        let tag = unsafe { read_i64(val.raw_for_read(), TAG_OFFSET) };
        let takes_level = matches!(tag, TAG_SEXP_LIST | TAG_SEXP_BRACKET | TAG_SEXP_ANNOTATED);
        if !takes_level {
            return self.read_node(val);
        }
        self.level += 1;
        let sexp = if self.level > cranelisp_frontend::COMPILATION_NESTING_LIMIT {
            self.too_deep = true;
            Sexp::List(Vec::new(), (self.span)())
        } else {
            self.read_node(val)
        };
        self.level -= 1;
        sexp
    }

    fn read_node(&mut self, val: Borrowed<'_>) -> Sexp {
        let raw = val.raw_for_read();

        // SAFETY: val is a heap pointer to a Sexp ADT cell allocated by
        // sexp_to_runtime or by a JIT-compiled macro function. The cell
        // has the `HeapAdt` layout [header | tag | field0 | ...].
        let tag = unsafe { read_i64(raw, TAG_OFFSET) };

        match tag {
            TAG_SEXP_INT => Sexp::Int(unsafe { read_i64(raw, FIELD0_OFFSET) }, (self.span)()),
            TAG_SEXP_FLOAT => Sexp::Float(
                f64::from_bits(unsafe { read_i64(raw, FIELD0_OFFSET) } as u64),
                (self.span)(),
            ),
            TAG_SEXP_BOOL => {
                Sexp::Bool(unsafe { read_i64(raw, FIELD0_OFFSET) } != 0, (self.span)())
            }
            TAG_SEXP_STR => {
                let s = read_runtime_string(unsafe { val.field(FIELD0_OFFSET) });
                Sexp::Str(s, (self.span)())
            }
            TAG_SEXP_SYM => {
                let name = unsafe { val.field(FIELD0_OFFSET) };
                let span = (self.span)();
                let scope = match self.caller_names.get(&name.raw_for_read()) {
                    Some(argument) => {
                        self.caller_text.insert(span, argument.span);
                        argument.scope.clone()
                    }
                    None => self.template_scope.clone(),
                };
                Sexp::Symbol(read_runtime_string(name), span, scope)
            }
            TAG_SEXP_LIST => {
                let children = self.read_slist(unsafe { val.field(FIELD0_OFFSET) });
                Sexp::List(children, (self.span)())
            }
            TAG_SEXP_BRACKET => {
                let children = self.read_slist(unsafe { val.field(FIELD0_OFFSET) });
                Sexp::Bracket(children, (self.span)())
            }
            TAG_SEXP_ANNOTATED => Sexp::Annotated {
                annotation: Box::new(self.read(unsafe { val.field(FIELD0_OFFSET) })),
                subject: Box::new(self.read(unsafe { val.field(FIELD1_OFFSET) })),
                span: (self.span)(),
            },
            _ => {
                unreachable!("invariant: invalid Sexp tag {tag}")
            }
        }
    }

    /// Copy a runtime SList into a Vec of compiler Sexps.
    fn read_slist(&mut self, mut slist: Borrowed<'_>) -> Vec<Sexp> {
        let mut result = Vec::new();
        loop {
            let tag = match slist.classify(SLIST_REPR) {
                SumWord::Tag(tag) => tag as i64,
                // SAFETY: a block of `SList` stores its constructor's tag.
                SumWord::Block => unsafe { read_i64(slist.raw_for_read(), TAG_OFFSET) },
            };
            if tag == TAG_SNIL {
                break;
            }
            debug_assert_eq!(tag, TAG_SCONS, "expected SCons tag, got {tag}");
            // SAFETY: an `SCons` block has the layout [header | tag | head | tail].
            let head = unsafe { slist.field(FIELD0_OFFSET) };
            let tail = unsafe { slist.field(FIELD1_OFFSET) };
            result.push(self.read(head));
            slist = tail;
        }
        result
    }
}

// ---------------------------------------------------------------------------
// SList construction and reading
// ---------------------------------------------------------------------------

/// Build a runtime `(SList Sexp)` from a slice of already-marshalled values.
pub fn build_runtime_slist(items: Vec<Owned>) -> Owned {
    let mut result = empty_slist(SLIST_REPR);
    for item in items.into_iter().rev() {
        result = alloc_scons(item, result);
    }
    result
}

/// The empty list of a list type held as `repr`: the tag `TAG_SNIL` when a
/// field-less constructor is a tag, else a block with no fields storing it.
fn empty_slist(repr: SumRepr) -> Owned {
    if repr.fieldless_is_tag() {
        // SAFETY: under this case `TAG_SNIL` is the empty list's word.
        return unsafe { Owned::from_abi(TAG_SNIL) };
    }
    let base = cranelisp_intrinsics::alloc::heap_alloc(HeapAdt::payload_size(0) as i64);
    // SAFETY: a fresh block with payload space for its tag.
    unsafe { write_i64(base, TAG_OFFSET, TAG_SNIL) };
    // SAFETY: the fresh allocation is fully initialized at RC=1.
    unsafe { Owned::from_abi(base) }
}

/// Marshal a slice of compiler Sexps into a runtime SList.
fn marshal_children_to_slist(
    children: &[Sexp],
    hold: &mut dyn FnMut(Borrowed<'_>, Span, &ReferenceScope),
) -> Owned {
    let marshalled = children.iter().map(|child| marshal(child, hold)).collect();
    build_runtime_slist(marshalled)
}

// ---------------------------------------------------------------------------
// Low-level allocation helpers
// ---------------------------------------------------------------------------

enum StoredField {
    Scalar(i64),
    Owned(Owned),
}

/// Allocate a Sexp cell with one field: `[header | tag | field]`.
fn alloc_sexp_cell(tag: i64, field: StoredField) -> Owned {
    let base = cranelisp_intrinsics::alloc::heap_alloc(HeapAdt::payload_size(1) as i64);
    // SAFETY: base is a valid heap pointer with payload space for a tag and
    // one field.
    unsafe {
        write_i64(base, TAG_OFFSET, tag);
        match field {
            StoredField::Scalar(value) => write_i64(base, FIELD0_OFFSET, value),
            StoredField::Owned(owner) => write_i64(base, FIELD0_OFFSET, owner.into_raw()),
        }
    }
    // SAFETY: the fresh allocation is fully initialized at RC=1.
    unsafe { Owned::from_abi(base) }
}

/// Allocate a two-field Sexp cell: `[header | tag | field0 | field1]`.
fn alloc_sexp_pair(tag: i64, field0: Owned, field1: Owned) -> Owned {
    let base = cranelisp_intrinsics::alloc::heap_alloc(HeapAdt::payload_size(2) as i64);
    // SAFETY: base is a valid heap pointer with payload space for a tag and
    // two fields.
    unsafe {
        write_i64(base, TAG_OFFSET, tag);
        write_i64(base, FIELD0_OFFSET, field0.into_raw());
        write_i64(base, FIELD1_OFFSET, field1.into_raw());
    }
    // SAFETY: the fresh allocation is fully initialized at RC=1.
    unsafe { Owned::from_abi(base) }
}

/// Allocate an SCons cell: `[header | tag=1 | head | tail]`.
fn alloc_scons(head: Owned, tail: Owned) -> Owned {
    let base = cranelisp_intrinsics::alloc::heap_alloc(HeapAdt::payload_size(2) as i64);
    // SAFETY: base is a valid heap pointer with payload space for a tag, the
    // head and the tail.
    unsafe {
        write_i64(base, TAG_OFFSET, TAG_SCONS);
        write_i64(base, FIELD0_OFFSET, head.into_raw());
        write_i64(base, FIELD1_OFFSET, tail.into_raw());
    }
    // SAFETY: the fresh allocation is fully initialized at RC=1.
    unsafe { Owned::from_abi(base) }
}

// ---------------------------------------------------------------------------
// String helpers
// ---------------------------------------------------------------------------

/// Allocate a runtime string from a Rust &str.
pub(crate) fn alloc_runtime_string(s: &str) -> Owned {
    let bytes = s.as_bytes();
    cranelisp_intrinsics::heap_string::heap_alloc_string(bytes.as_ptr(), bytes.len())
}

/// Read a runtime string (HeapString) back into a Rust String.
fn read_runtime_string(string: Borrowed<'_>) -> String {
    // SAFETY: every caller reaches `string` through a String-typed field of a
    // live Sexp value.
    unsafe { cranelisp_intrinsics::heap_string::read_string_as_str(string) }.to_owned()
}

// ---------------------------------------------------------------------------
// Raw memory access helpers
// ---------------------------------------------------------------------------

/// Read an i64 from a base pointer at the given byte offset.
///
/// # Safety
///
/// `base` must be a valid heap pointer, and `base + offset` must be within
/// the allocation and aligned to 8 bytes.
unsafe fn read_i64(base: i64, offset: usize) -> i64 {
    unsafe { *((base as *const u8).add(offset) as *const i64) }
}

/// Write an i64 to a base pointer at the given byte offset.
///
/// # Safety
///
/// `base` must be a valid heap pointer, and `base + offset` must be within
/// the allocation and aligned to 8 bytes.
unsafe fn write_i64(base: i64, offset: usize, value: i64) {
    unsafe { *((base as *mut u8).add(offset) as *mut i64) = value }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn read_slist_to_vec(slist: Borrowed<'_>) -> Vec<Sexp> {
        Unmarshal {
            caller_names: HashMap::new(),
            caller_text: HashMap::new(),
            template_scope: ReferenceScope::Enclosing,
            span: || Span::SYNTHETIC,
            level: 0,
            too_deep: false,
        }
        .read_slist(slist)
    }
    use cranelisp_types::HeapHeader;

    // spec: design/arch/bounded-contexts.md §4b invariant 2 — the marshaller
    // reads and writes Sexp cells at the layout owner's offsets
    #[test]
    fn cell_offsets_are_the_heap_adt_layout() {
        assert_eq!(TAG_OFFSET, HeapAdt::TAG_OFFSET as usize);
        assert_eq!(FIELD0_OFFSET, HeapAdt::field_offset(0) as usize);
        assert_eq!(FIELD1_OFFSET, HeapAdt::field_offset(1) as usize);
    }

    // spec: design/arch/bounded-contexts.md §4b invariant 2 — a marshalled
    // cell, read through the owner's layout alone, carries its size, tag and
    // fields where `HeapAdt` places them
    #[test]
    fn marshalled_cells_have_the_heap_adt_layout() {
        let word = |base: i64, offset: i32| unsafe { read_i64(base, offset as usize) };
        let alloc_size = |base: i64| word(base, HeapHeader::ALLOC_SIZE_OFFSET);

        let int = sexp_to_runtime(&Sexp::Int(42, Span::SYNTHETIC));
        let base = int.as_borrowed().raw_for_read();
        assert_eq!(
            alloc_size(base),
            (HeapHeader::SIZE + HeapAdt::payload_size(1)) as i64
        );
        assert_eq!(word(base, HeapAdt::TAG_OFFSET), TAG_SEXP_INT);
        assert_eq!(word(base, HeapAdt::field_offset(0)), 42);
        cranelisp_intrinsics::drop::consume_sexp(int);

        let list = sexp_to_runtime(&Sexp::List(
            vec![Sexp::Int(7, Span::SYNTHETIC)],
            Span::SYNTHETIC,
        ));
        let base = list.as_borrowed().raw_for_read();
        assert_eq!(word(base, HeapAdt::TAG_OFFSET), TAG_SEXP_LIST);
        let scons = word(base, HeapAdt::field_offset(0));
        assert_eq!(
            alloc_size(scons),
            (HeapHeader::SIZE + HeapAdt::payload_size(2)) as i64
        );
        assert_eq!(word(scons, HeapAdt::TAG_OFFSET), TAG_SCONS);
        let head = word(scons, HeapAdt::field_offset(0));
        assert_eq!(word(head, HeapAdt::field_offset(0)), 7);
        assert_eq!(word(scons, HeapAdt::field_offset(1)), TAG_SNIL);
        cranelisp_intrinsics::drop::consume_sexp(list);
    }

    // spec: design/arch/interfaces.md §Reader Output — the tag constants this file imports carry
    // the discriminant values the marshaller's match arms are written against.
    // (The canonical values also have their own guard in
    // `crates/cranelisp-types/src/marshal/tests.rs`; this is the point-of-use
    // witness on the compiler side.)
    #[test]
    fn imported_tag_constants_have_pinned_values() {
        assert_eq!((TAG_SNIL, TAG_SCONS), (0, 1));
        assert_eq!(
            (
                TAG_SEXP_INT,
                TAG_SEXP_FLOAT,
                TAG_SEXP_BOOL,
                TAG_SEXP_STR,
                TAG_SEXP_SYM,
                TAG_SEXP_LIST,
                TAG_SEXP_BRACKET,
            ),
            (0, 1, 2, 3, 4, 5, 6)
        );
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for Int
    #[test]
    fn roundtrip_int() {
        let sexp = Sexp::Int(42, Span::SYNTHETIC);
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        assert!(matches!(back, Sexp::Int(42, _)));
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for negative Int
    #[test]
    fn roundtrip_negative_int() {
        let sexp = Sexp::Int(-99, Span::SYNTHETIC);
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        assert!(matches!(back, Sexp::Int(-99, _)));
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for Float
    #[test]
    fn roundtrip_float() {
        let sexp = Sexp::Float(3.125, Span::SYNTHETIC);
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        if let Sexp::Float(f, _) = back {
            assert!((f - 3.125).abs() < f64::EPSILON);
        } else {
            panic!("expected Float");
        }
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for Bool true
    #[test]
    fn roundtrip_bool_true() {
        let sexp = Sexp::Bool(true, Span::SYNTHETIC);
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        assert!(matches!(back, Sexp::Bool(true, _)));
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for Bool false
    #[test]
    fn roundtrip_bool_false() {
        let sexp = Sexp::Bool(false, Span::SYNTHETIC);
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        assert!(matches!(back, Sexp::Bool(false, _)));
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for String
    #[test]
    fn roundtrip_str() {
        let sexp = Sexp::Str("hello".to_string(), Span::SYNTHETIC);
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        assert!(matches!(back, Sexp::Str(s, _) if s == "hello"));
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for empty String
    #[test]
    fn roundtrip_empty_str() {
        let sexp = Sexp::Str(String::new(), Span::SYNTHETIC);
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        assert!(matches!(back, Sexp::Str(s, _) if s.is_empty()));
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for Symbol
    #[test]
    fn roundtrip_sym() {
        let sexp = Sexp::Symbol(
            "foo".to_string(),
            Span::SYNTHETIC,
            cranelisp_types::ReferenceScope::Enclosing,
        );
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        assert!(matches!(back, Sexp::Symbol(s, _, _) if s == "foo"));
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for List
    #[test]
    fn roundtrip_list() {
        let sexp = Sexp::List(
            vec![
                Sexp::Int(1, Span::SYNTHETIC),
                Sexp::Symbol(
                    "x".to_string(),
                    Span::SYNTHETIC,
                    cranelisp_types::ReferenceScope::Enclosing,
                ),
            ],
            Span::SYNTHETIC,
        );
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        if let Sexp::List(children, _) = &back {
            assert_eq!(children.len(), 2);
            assert!(matches!(&children[0], Sexp::Int(1, _)));
            assert!(matches!(&children[1], Sexp::Symbol(s, _, _) if s == "x"));
        } else {
            panic!("expected List, got {:?}", back);
        }
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for empty List
    #[test]
    fn roundtrip_empty_list() {
        let sexp = Sexp::List(vec![], Span::SYNTHETIC);
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        if let Sexp::List(children, _) = &back {
            assert!(children.is_empty());
        } else {
            panic!("expected empty List");
        }
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip for Bracket
    #[test]
    fn roundtrip_bracket() {
        let sexp = Sexp::Bracket(
            vec![
                Sexp::Symbol(
                    "a".to_string(),
                    Span::SYNTHETIC,
                    cranelisp_types::ReferenceScope::Enclosing,
                ),
                Sexp::Symbol(
                    "b".to_string(),
                    Span::SYNTHETIC,
                    cranelisp_types::ReferenceScope::Enclosing,
                ),
            ],
            Span::SYNTHETIC,
        );
        let rt = sexp_to_runtime(&sexp);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        if let Sexp::Bracket(children, _) = &back {
            assert_eq!(children.len(), 2);
            assert!(matches!(&children[0], Sexp::Symbol(s, _, _) if s == "a"));
            assert!(matches!(&children[1], Sexp::Symbol(s, _, _) if s == "b"));
        } else {
            panic!("expected Bracket");
        }
    }

    // spec: 09-macros.md section 9.7 — SList round-trip
    #[test]
    fn roundtrip_slist() {
        let items = vec![
            sexp_to_runtime(&Sexp::Int(10, Span::SYNTHETIC)),
            sexp_to_runtime(&Sexp::Int(20, Span::SYNTHETIC)),
            sexp_to_runtime(&Sexp::Int(30, Span::SYNTHETIC)),
        ];
        let slist = build_runtime_slist(items);
        let back = read_slist_to_vec(slist.as_borrowed());
        cranelisp_intrinsics::drop::consume_slist(slist);
        assert_eq!(back.len(), 3);
        assert!(matches!(&back[0], Sexp::Int(10, _)));
        assert!(matches!(&back[1], Sexp::Int(20, _)));
        assert!(matches!(&back[2], Sexp::Int(30, _)));
    }

    // spec: 09-macros.md section 9.7 — empty SList round-trip
    #[test]
    fn roundtrip_empty_slist() {
        let slist = build_runtime_slist(Vec::new());
        assert_eq!(
            slist.as_borrowed().classify(SLIST_REPR),
            SumWord::Tag(TAG_SNIL as u64)
        );
        let back = read_slist_to_vec(slist.as_borrowed());
        cranelisp_intrinsics::drop::consume_slist(slist);
        assert!(back.is_empty());
    }

    // spec: design/int/sum-type-words.md §2 — the empty-list producer follows
    // the case: under `Blocks` it builds a block with no fields storing
    // `TAG_SNIL`, which the list reader reads as empty and the list release
    // frees, so allocation balances. Under `SLIST_REPR` it is the tag.
    #[test]
    fn empty_slist_follows_the_case() {
        let (allocs, deallocs) = (
            cranelisp_intrinsics::alloc::alloc_count(),
            cranelisp_intrinsics::alloc::dealloc_count(),
        );
        let block = empty_slist(SumRepr::Blocks);
        assert_eq!(
            block.as_borrowed().classify(SumRepr::Blocks),
            SumWord::Block
        );
        // SAFETY: a live block storing its tag at `TAG_OFFSET`.
        assert_eq!(
            unsafe { read_i64(block.raw_for_read(), TAG_OFFSET) },
            TAG_SNIL
        );
        assert!(read_slist_to_vec(block.as_borrowed()).is_empty());
        cranelisp_intrinsics::drop::consume_slist(block);
        assert_eq!(cranelisp_intrinsics::alloc::alloc_count() - allocs, 1);
        assert_eq!(cranelisp_intrinsics::alloc::dealloc_count() - deallocs, 1);

        let tag = empty_slist(SLIST_REPR);
        assert_eq!(tag.raw_for_read(), TAG_SNIL);
        cranelisp_intrinsics::drop::consume_slist(tag);
        assert_eq!(cranelisp_intrinsics::alloc::alloc_count() - allocs, 1);
    }

    // -----------------------------------------------------------------------
    // S122 — single-owner macro marshalling.
    //
    // The seam is unit-testable with no JIT session: marshal an arg, then read
    // the RC of EVERY cell the marshaller allocated. Each is born at RC=1:
    // an interior cell is owned by its unique parent and the returned handle
    // owns the root.
    // -----------------------------------------------------------------------

    fn cell_rc(base: i64) -> i64 {
        // SAFETY: `base` is a live heap cell allocated by the marshaller.
        unsafe { read_i64(base, HeapHeader::RC_OFFSET as usize) }
    }

    /// Collect the RC of every heap cell reachable in a marshalled runtime Sexp
    /// tree: the Sexp cell, both children of Annotated, its `HeapString`
    /// (Str/Sym), and every SList spine SCons cell + its element cells
    /// (recursively).
    fn collect_cell_rcs(base: i64, out: &mut Vec<(&'static str, i64)>) {
        out.push(("cell", cell_rc(base)));
        // SAFETY: `base` is a live Sexp cell with a tag and field 0.
        let tag = unsafe { read_i64(base, TAG_OFFSET) };
        let field0 = unsafe { read_i64(base, FIELD0_OFFSET) };
        match tag {
            TAG_SEXP_STR | TAG_SEXP_SYM => out.push(("string", cell_rc(field0))),
            TAG_SEXP_LIST | TAG_SEXP_BRACKET => collect_slist_rcs(field0, out),
            TAG_SEXP_ANNOTATED => {
                let field1 = unsafe { read_i64(base, FIELD1_OFFSET) };
                collect_cell_rcs(field0, out);
                collect_cell_rcs(field1, out);
            }
            _ => {}
        }
    }

    fn collect_slist_rcs(mut slist: i64, out: &mut Vec<(&'static str, i64)>) {
        // SAFETY: `slist` is a live list word.
        while unsafe { Borrowed::from_abi(&slist) }.classify(SLIST_REPR) == SumWord::Block
            && unsafe { read_i64(slist, TAG_OFFSET) } == TAG_SCONS
        {
            out.push(("scons", cell_rc(slist)));
            // SAFETY: SCons cell with a head and a tail.
            let head = unsafe { read_i64(slist, FIELD0_OFFSET) };
            let tail = unsafe { read_i64(slist, FIELD1_OFFSET) };
            collect_cell_rcs(head, out);
            slist = tail;
        }
    }

    // spec: design/int/macro-turn-ownership.md Rule 1 — one structural owner
    // exists for every cell before the argument root crosses the ABI.
    #[test]
    fn marshalled_tree_is_single_owner_at_every_depth() {
        // A nested arg exercising interior cells + spine + HeapStrings:
        // (SexpList [a (SexpList [b 1]) "d"]).
        let arg = Sexp::List(
            vec![
                Sexp::Symbol(
                    "a".to_string(),
                    Span::SYNTHETIC,
                    cranelisp_types::ReferenceScope::Enclosing,
                ),
                Sexp::List(
                    vec![
                        Sexp::Symbol(
                            "b".to_string(),
                            Span::SYNTHETIC,
                            cranelisp_types::ReferenceScope::Enclosing,
                        ),
                        Sexp::Int(1, Span::SYNTHETIC),
                    ],
                    Span::SYNTHETIC,
                ),
                Sexp::Str("d".to_string(), Span::SYNTHETIC),
            ],
            Span::SYNTHETIC,
        );
        let rt = sexp_to_runtime(&arg);
        let mut rcs = Vec::new();
        collect_cell_rcs(rt.raw_for_read(), &mut rcs);
        // The tree has interior structure (root cell, spine, element cells,
        // nested list, HeapStrings) — many cells, not just the top.
        assert!(rcs.len() >= 6, "expected a deep single-owner tree: {rcs:?}");
        for (kind, rc) in &rcs {
            assert_eq!(
                *rc, 1,
                "every marshalled {kind} cell must have exactly one owner: {rcs:?}"
            );
        }
        cranelisp_intrinsics::drop::consume_sexp(rt);
    }

    // spec: design/int/macro-turn-ownership.md Rule 1 — every runtime cell kind
    // emitted by the marshaller follows the same single-owner rule.
    #[test]
    fn single_owner_completeness_over_cell_kinds() {
        // One arg of each cell kind the marshaller can allocate.
        let args = vec![
            Sexp::Int(7, Span::SYNTHETIC),
            Sexp::Float(1.5, Span::SYNTHETIC),
            Sexp::Bool(true, Span::SYNTHETIC),
            Sexp::Str("s".to_string(), Span::SYNTHETIC),
            Sexp::Symbol(
                "y".to_string(),
                Span::SYNTHETIC,
                cranelisp_types::ReferenceScope::Enclosing,
            ),
            Sexp::List(vec![Sexp::Int(2, Span::SYNTHETIC)], Span::SYNTHETIC),
            Sexp::Bracket(
                vec![Sexp::Symbol(
                    "z".to_string(),
                    Span::SYNTHETIC,
                    cranelisp_types::ReferenceScope::Enclosing,
                )],
                Span::SYNTHETIC,
            ),
            Sexp::Annotated {
                annotation: Box::new(Sexp::Symbol(
                    "tag".to_string(),
                    Span::SYNTHETIC,
                    cranelisp_types::ReferenceScope::Enclosing,
                )),
                subject: Box::new(Sexp::Str("value".to_string(), Span::SYNTHETIC)),
                span: Span::SYNTHETIC,
            },
        ];
        for arg in &args {
            let rt = sexp_to_runtime(arg);
            let mut rcs = Vec::new();
            collect_cell_rcs(rt.raw_for_read(), &mut rcs);
            assert!(!rcs.is_empty());
            if matches!(arg, Sexp::Annotated { .. }) {
                assert_eq!(
                    rcs.len(),
                    5,
                    "Annotated completeness must visit its root, both child cells and both child strings: {rcs:?}"
                );
            }
            for (kind, rc) in &rcs {
                assert_eq!(
                    *rc, 1,
                    "cell kind {kind} of {arg:?} must have exactly one owner: {rcs:?}"
                );
            }
            cranelisp_intrinsics::drop::consume_sexp(rt);
        }
    }

    // spec: design/int/macro-turn-ownership.md Rule 1 — the argument SList spine
    // follows the same single-owner construction rule.
    #[test]
    fn args_slist_spine_is_single_owner() {
        let items = vec![
            sexp_to_runtime(&Sexp::Int(1, Span::SYNTHETIC)),
            sexp_to_runtime(&Sexp::Int(2, Span::SYNTHETIC)),
        ];
        let slist = build_runtime_slist(items);
        let mut rcs = Vec::new();
        collect_slist_rcs(slist.raw_for_read(), &mut rcs);
        assert!(
            rcs.iter().any(|(k, _)| *k == "scons"),
            "expected spine cells: {rcs:?}"
        );
        for (kind, rc) in &rcs {
            assert_eq!(
                *rc, 1,
                "args-SList {kind} cell must have exactly one owner: {rcs:?}"
            );
        }
        cranelisp_intrinsics::drop::consume_slist(slist);
    }

    // spec: 09-macros.md section 9.7 — nested List round-trip
    #[test]
    fn roundtrip_nested_list() {
        let inner = Sexp::List(
            vec![Sexp::Int(1, Span::SYNTHETIC), Sexp::Int(2, Span::SYNTHETIC)],
            Span::SYNTHETIC,
        );
        let outer = Sexp::List(vec![inner, Sexp::Int(3, Span::SYNTHETIC)], Span::SYNTHETIC);
        let rt = sexp_to_runtime(&outer);
        let back = runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        if let Sexp::List(children, _) = &back {
            assert_eq!(children.len(), 2);
            if let Sexp::List(inner_children, _) = &children[0] {
                assert_eq!(inner_children.len(), 2);
                assert!(matches!(&inner_children[0], Sexp::Int(1, _)));
                assert!(matches!(&inner_children[1], Sexp::Int(2, _)));
            } else {
                panic!("expected nested List");
            }
            assert!(matches!(&children[1], Sexp::Int(3, _)));
        } else {
            panic!("expected outer List");
        }
    }

    // spec: design/int/macro-turn-ownership.md D3 — an undisposed marshal
    // root is caught at the frame by the typed handle's debug drop bomb.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "LEAKED Owned heap handle")]
    fn undisposed_marshaled_root_triggers_the_drop_bomb() {
        let _owner = sexp_to_runtime(&Sexp::Int(1, Span::SYNTHETIC));
    }

    // --- E6: the held argument names (expansion-qualification-scope.md §2.7) ---

    fn sym(name: &str) -> Sexp {
        Sexp::Symbol(
            name.to_string(),
            Span::SYNTHETIC,
            cranelisp_types::ReferenceScope::Enclosing,
        )
    }

    /// The span of the argument symbol `x` in [`held_call`].
    const X_SPAN: Span = Span { start: 3, end: 4 };

    /// Marshal `(x)` and `(y 1)`-shaped arguments, take a probe reference on
    /// each held name so it stays observable after the turn, and return the
    /// call, the names and their probes.
    fn held_call() -> (ClauseCall, Vec<i64>, Vec<Owned>) {
        let args = [
            Sexp::Symbol(
                "x".to_string(),
                X_SPAN,
                cranelisp_types::ReferenceScope::Enclosing,
            ),
            Sexp::List(
                vec![sym("y"), Sexp::Int(1, Span::SYNTHETIC)],
                Span::SYNTHETIC,
            ),
        ];
        let call = marshal_clause_call(&args);
        let names: Vec<i64> = call
            .held
            .0
            .iter()
            .map(|(name, _)| name.raw_for_read())
            .collect();
        // SAFETY: each name is live: the argument tree and the hold own it.
        let probes = names
            .iter()
            .map(|name| unsafe { Borrowed::from_abi(name) }.to_owned())
            .collect();
        (call, names, probes)
    }

    fn release_probes(probes: Vec<Owned>) {
        for probe in probes {
            cranelisp_intrinsics::rc::consume_shallow(probe);
        }
    }

    // spec: design/int/expansion-qualification-scope.md §2.7 E6 — a clause that
    // returns its first argument: during the turn each argument name carries
    // the tree's, the hold's and the probe's references; after it, only the
    // probe's, and the returned name is recorded as caller text.
    #[test]
    fn held_argument_names_are_released_once_on_success() {
        let (call, names, probes) = held_call();
        assert_eq!(names.len(), 2);
        assert_eq!(
            names.iter().map(|&n| cell_rc(n)).collect::<Vec<_>>(),
            [3, 3]
        );

        // The clause: keep the first argument, consume the list.
        // SAFETY: `call.args` is a live SCons whose head is the first argument.
        let first = unsafe { call.args.as_borrowed().field(FIELD0_OFFSET) }.to_owned();
        cranelisp_intrinsics::drop::consume_slist(call.args);
        let expansion = take_clause_result(first.into_raw(), call.held, &home()).unwrap();

        assert!(matches!(&expansion.sexp, Sexp::Symbol(name, _, _) if name == "x"));
        let Sexp::Symbol(_, span, _) = &expansion.sexp else {
            unreachable!("invariant: checked above")
        };
        // The returned name maps to the span of the argument it came from.
        assert_eq!(expansion.caller_text, HashMap::from([(*span, X_SPAN)]));
        assert_eq!(
            names.iter().map(|&n| cell_rc(n)).collect::<Vec<_>>(),
            [1, 1]
        );
        release_probes(probes);
    }

    // spec: design/int/expansion-qualification-scope.md §2.7 E6 — a refused
    // result releases the held names too.
    #[test]
    fn held_argument_names_are_released_once_on_a_refused_result() {
        let (call, names, probes) = held_call();
        cranelisp_intrinsics::drop::consume_slist(call.args);
        let limit = cranelisp_frontend::COMPILATION_NESTING_LIMIT;
        let word = sexp_to_runtime(&nested_list(limit + 1)).into_raw();

        let outcome = take_clause_result(word, call.held, &home());

        assert!(matches!(outcome, Err(InvalidClauseResult::TooDeep)));
        assert_eq!(
            names.iter().map(|&n| cell_rc(n)).collect::<Vec<_>>(),
            [1, 1]
        );
        release_probes(probes);
    }

    fn nested_list(depth: usize) -> Sexp {
        (1..depth).fold(Sexp::List(Vec::new(), Span::SYNTHETIC), |inner, _| {
            Sexp::List(vec![inner], Span::SYNTHETIC)
        })
    }

    // spec: design/arch/interfaces.md row NL-1 — the macro-result conversion
    // admits a result nested exactly at the limit and refuses one level more.
    // spec: spec/appendix-c-nfr.md §C.7 (condition 53, a rejected expansion
    // survives its release) — a clause result far past the limit is refused
    // and released by the intrinsics release, without a stack frame per
    // level: 200,000 levels on a test thread's stack would exhaust it if the
    // release recursed.
    #[test]
    fn a_refused_clause_result_is_released_without_recursing_per_level() {
        let mut word = alloc_sexp_cell(TAG_SEXP_INT, StoredField::Scalar(42));
        for _ in 0..200_000 {
            let nil = empty_slist(SLIST_REPR);
            word = alloc_sexp_cell(TAG_SEXP_LIST, StoredField::Owned(alloc_scons(word, nil)));
        }
        let held = marshal_clause_call(&[]);
        cranelisp_intrinsics::drop::consume_slist(held.args);
        let outcome = take_clause_result(word.into_raw(), held.held, &home());
        assert!(matches!(outcome, Err(InvalidClauseResult::TooDeep)));
    }

    // spec: design/arch/interfaces.md row NL-1 — an atom takes no level: a
    // result whose lists nest exactly at the limit is admitted with an atom
    // in its innermost list.
    #[test]
    fn clause_result_conversion_counts_no_level_for_an_atom() {
        let limit = cranelisp_frontend::COMPILATION_NESTING_LIMIT;
        let leaf = Sexp::List(vec![Sexp::Int(42, Span::SYNTHETIC)], Span::SYNTHETIC);
        let result = (1..limit).fold(leaf, |inner, _| Sexp::List(vec![inner], Span::SYNTHETIC));
        let held = marshal_clause_call(&[]);
        cranelisp_intrinsics::drop::consume_slist(held.args);
        let outcome = take_clause_result(sexp_to_runtime(&result).into_raw(), held.held, &home());
        assert!(outcome.is_ok(), "an atom at the limit is admitted");
    }

    #[test]
    fn clause_result_conversion_refuses_one_level_past_the_limit() {
        let limit = cranelisp_frontend::COMPILATION_NESTING_LIMIT;
        for (depth, refused) in [(limit, false), (limit + 1, true)] {
            let held = marshal_clause_call(&[]);
            cranelisp_intrinsics::drop::consume_slist(held.args);
            let word = sexp_to_runtime(&nested_list(depth)).into_raw();
            let outcome = take_clause_result(word, held.held, &home());
            assert_eq!(
                matches!(outcome, Err(InvalidClauseResult::TooDeep)),
                refused,
                "depth {depth}"
            );
        }
    }

    fn home() -> ModuleFullPath {
        ModuleFullPath::from("h")
    }

    fn symbol(name: &str, scope: ReferenceScope) -> Sexp {
        Sexp::Symbol(name.to_string(), Span::SYNTHETIC, scope)
    }

    fn scopes(sexp: &Sexp, out: &mut Vec<(String, ReferenceScope)>) {
        match sexp {
            Sexp::Symbol(name, _, scope) => out.push((name.clone(), scope.clone())),
            Sexp::List(children, _) | Sexp::Bracket(children, _) => {
                children.iter().for_each(|child| scopes(child, out))
            }
            _ => {}
        }
    }

    /// Run a clause over `args` that returns `(f <first argument> <second
    /// argument> x)`: `f` and `x` are the clause's own symbols, built fresh;
    /// the two middle ones are the arguments' own name strings.
    fn pass_through(args: &[Sexp], defining: &ModuleFullPath) -> Vec<(String, ReferenceScope)> {
        let call = marshal_clause_call(args);
        // SAFETY: `call.args` is a live two-element SList of argument cells.
        let first = unsafe { call.args.as_borrowed().field(FIELD0_OFFSET) }.to_owned();
        let rest = unsafe { call.args.as_borrowed().field(FIELD1_OFFSET) };
        let second = unsafe { rest.field(FIELD0_OFFSET) }.to_owned();
        cranelisp_intrinsics::drop::consume_slist(call.args);
        let built = |name: &str| sexp_to_runtime(&symbol(name, ReferenceScope::Enclosing));
        let list = build_runtime_slist(vec![built("f"), first, second, built("x")]);
        let result = alloc_sexp_cell(TAG_SEXP_LIST, StoredField::Owned(list));
        let expansion = take_clause_result(result.into_raw(), call.held, defining).unwrap();
        let mut out = Vec::new();
        scopes(&expansion.sexp, &mut out);
        out
    }

    // spec: design/int/expansion-qualification-scope.md §5.9 row 1 — a clause
    // result's own symbols carry `Module(defining)`; an argument's own symbol
    // comes back with its argument's scope, `Enclosing` and `Module` both; a
    // symbol the clause builds with an argument's spelling carries `Module`.
    #[test]
    fn a_clause_results_symbols_carry_the_defining_module_and_arguments_keep_theirs() {
        let inner = ReferenceScope::Module(ModuleFullPath::from("g"));
        let defining = ReferenceScope::Module(home());
        let got = pass_through(
            &[
                symbol("x", ReferenceScope::Enclosing),
                symbol("y", inner.clone()),
            ],
            &home(),
        );
        assert_eq!(
            got,
            vec![
                ("f".to_string(), defining.clone()),
                ("x".to_string(), ReferenceScope::Enclosing),
                ("y".to_string(), inner),
                // Built by the clause, spelled as the first argument.
                ("x".to_string(), defining),
            ]
        );
    }

    // spec: design/int/expansion-qualification-scope.md §5.9 row 2 — the same
    // for a macro of the module being compiled: its own symbols are
    // `Module(current)`, so a caller's local of the spelling does not bind
    // them (§9.8).
    #[test]
    fn a_current_module_macros_symbols_carry_its_module_too() {
        let user = ModuleFullPath::from("user");
        let got = pass_through(
            &[
                symbol("a", ReferenceScope::Enclosing),
                symbol("b", ReferenceScope::Enclosing),
            ],
            &user,
        );
        assert_eq!(
            got[0],
            ("f".to_string(), ReferenceScope::Module(user.clone()))
        );
        assert_eq!(got[1].1, ReferenceScope::Enclosing);
        assert_eq!(got[3], ("x".to_string(), ReferenceScope::Module(user)));
    }
}
