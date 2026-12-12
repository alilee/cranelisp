//! The codegen-baked **value formatter** for `(trace ...)`: the
//! `DisplayDescriptor` ABI and the walk that renders a value by it.
//!
//! The walk reads a backend-baked descriptor blob against a runtime heap value,
//! with no symbol-table access and no thread-local state (BC §4b invariant 12).
//! Its callers are the trace entries in [`crate::trace`], which call it only on
//! the recording thread. The per-kind scalar formatters here are the ones those
//! entries use for `Int`, `Float` and `Bool` values, so a scalar renders the
//! same as a root, an argument or a field.
//!
//! # DisplayDescriptor — the codegen-baked, self-contained value-render contract
//!
//! This is the cross-crate ABI between backend (the emitter) and intrinsics
//! (the reader). Backend bakes one descriptor tree per traced value's static
//! type. The full layout contract is documented on the types below — read it
//! before touching either side.

use std::ptr::{self, NonNull};

use cranelisp_types::{SumRepr, SumWord};

use crate::alloc::HeapAdt;
use crate::handle::Borrowed;

/// Kind tag for a [`DisplayDescriptor`] (the `kind` field, an `i32`).
///
/// One discriminant per renderable value shape, mirroring `int`'s
/// `format_field_value` match. The numeric values are part of the cross-crate
/// ABI — backend bakes these integers; do not renumber without a coordinated
/// backend change (`design/arch/tracing.md` §3.4).
///
/// # ABI: stable discriminants
/// `#[repr(i32)]` so the discriminant is a fixed-width field backend can emit
/// as a plain `iconst`.
#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DescriptorKind {
    /// Decimal integer. No children, no payload.
    Int = 0,
    /// `true` / `false`. No children, no payload.
    Bool = 1,
    /// `d.d` float (mandatory `.0`). No children, no payload.
    Float = 2,
    /// Quoted string (`"…"`). Value is a `HeapString` pointer. No children.
    String = 3,
    /// `#closure`. No children, no payload.
    Fn = 4,
    /// `[e1 e2 …]`. Exactly ONE child descriptor (the element renderer);
    /// `child0` is its self-relative offset. Value is a `HeapVec` pointer.
    Vec = 5,
    /// `Type.Ctor` (field-less) / `(Type.Ctor f1 f2 …)` (data) per spec §1.5.
    /// Carries the type-name string + a per-constructor table baked into the
    /// blob; see [`DisplayDescriptor`] for the Adt encoding.
    Adt = 6,
    /// Residual type variable — bare `value` fallback. A monomorphic trace
    /// should not hit this (backend bakes the substituted concrete descriptor);
    /// it exists as a defensive default. No children.
    TypeVar = 7,
    /// `#io`: a nested `IO` value. No children, no payload read.
    Io = 8,
}

/// One node in a baked display descriptor (the `#[repr(C)]` cross-crate ABI).
///
/// # Encoding overview — ONE encoding for BOTH modes
///
/// A descriptor TREE is laid out as a flat, **position-independent arena blob**:
/// a contiguous byte buffer holding descriptor records and the variable-length
/// data they reference (string bytes, constructor tables). Every cross-reference
/// inside the blob is a **self-relative byte offset** — an `i32` measured from
/// the address of the offset field itself — NOT an absolute pointer. The blob
/// therefore contains no absolute addresses and needs **no intra-blob
/// relocations**; it is identical in JIT mode (leaked `Box<[u8]>`, address
/// embedded as an `iconst`) and object mode (a `.rodata` data symbol, one
/// relocation for the wrapper's reference to the blob root). This is the single
/// encoding `/arch` blessed (`tracing.md` §3.4 "arena blob with offset-relative
/// child links"). The walk receives a pointer to ONE
/// `DisplayDescriptor` record (the blob root for that value) and follows the
/// self-relative offsets to reach children/strings/ctor-tables.
///
/// **Self-relative offset convention (the single rule).** A field of type
/// "self-relative offset" holds an `i32`. The referent address is
/// `(&field as *const i32 as isize + offset as isize) as *const T`. A `0`
/// offset means "absent" (no child / no string / empty table). Because the
/// offset is measured from the field's own address, the same encoded blob
/// works no matter where the blob is loaded — JIT heap or `.rodata`.
///
/// # Record layout (`#[repr(C)]`, all fields naturally aligned)
///
/// | Offset | Field        | Type  | Meaning |
/// |-------:|--------------|-------|---------|
/// | 0      | `kind`       | `i32` | [`DescriptorKind`] discriminant. |
/// | 4      | `_pad`       | `i32` | Reserved (zero); keeps `name_off` 8-aligned-friendly and the record a round 24 bytes. |
/// | 8      | `name_off`   | `i32` | Self-relative offset to a `BlobStr` (the type name, Adt only; `0` otherwise). |
/// | 12     | `child0_off` | `i32` | Self-relative offset to the first/only child descriptor (`Vec` element; `0` otherwise). |
/// | 16     | `ctors_off`  | `i32` | Self-relative offset to a `CtorTable` (Adt only; `0` otherwise). |
/// | 20     | `_pad2`      | `i32` | Reserved (zero). |
///
/// `size_of::<DisplayDescriptor>() == 24`, `align_of == 4`. Backend MUST emit
/// records at 4-byte-aligned blob offsets.
///
/// # `BlobStr` — a length-prefixed byte string inside the blob
///
/// A `BlobStr` is `[ len: i32 | bytes: [u8; len] ]` (NOT NUL-terminated —
/// length-prefixed, so embedded NULs and exact byte counts are safe). It is
/// referenced by a self-relative offset (to the `len` field). The bytes are
/// raw UTF-8.
///
/// # `CtorTable` — the Adt per-constructor table inside the blob
///
/// Referenced from `ctors_off`. Layout:
/// `[ n_ctors: i32 | single_match: i32 | case: i32 | CtorEntry[n_ctors] ]`
/// where `single_match` is `1` iff the type has exactly one constructor whose
/// name equals the type name (the `Type.` prefix is suppressed per spec §1.5),
/// else `0`, and `case` is the type's `SumRepr::code()`: how its values are
/// held, as tags, as blocks or as either. The walk reads a value by its case
/// and refuses a code it does not know. Each `CtorEntry` is:
/// `[ tag: i32 | n_fields: i32 | name_off: i32 | fields_off: i32 ]`
/// — `tag` is the runtime constructor tag, `name_off` is a self-relative offset
/// (from the `CtorEntry`'s `name_off` field) to a `BlobStr` (ctor name), and
/// `fields_off` is a self-relative offset (from the `CtorEntry`'s `fields_off`
/// field) to an array of `n_fields` self-relative `i32` offsets, each pointing
/// to that field's child [`DisplayDescriptor`]. (The two-level indirection
/// keeps every cross-link a self-relative `i32`.)
///
/// # Lifetime
///
/// Descriptors are program-lifetime (JIT: leaked; object: static `.rodata`),
/// never freed. The walk only reads them.
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct DisplayDescriptor {
    /// [`DescriptorKind`] discriminant.
    pub kind: i32,
    /// Reserved (zero).
    pub _pad: i32,
    /// Self-relative offset to the type-name `BlobStr` (Adt only; else 0).
    pub name_off: i32,
    /// Self-relative offset to the first/only child descriptor (Vec element;
    /// else 0).
    pub child0_off: i32,
    /// Self-relative offset to the `CtorTable` (Adt only; else 0).
    pub ctors_off: i32,
    /// Reserved (zero).
    pub _pad2: i32,
}

const _: () = assert!(std::mem::size_of::<DisplayDescriptor>() == 24);
const _: () = assert!(std::mem::align_of::<DisplayDescriptor>() == 4);

// ── Self-relative-offset readers (the blob-walk primitives) ────────────────────

/// Resolve a self-relative offset stored at `field_ptr` to a typed pointer.
/// Returns `None` when the offset is 0 ("absent").
///
/// # Safety
/// `field_ptr` must point to a valid `i32` inside a descriptor blob, and the
/// referent (if the offset is non-zero) must be a valid `T` inside the same
/// blob.
unsafe fn follow_self_rel<T>(field_ptr: *const i32) -> Option<*const T> {
    let off = unsafe { *field_ptr };
    if off == 0 {
        return None;
    }
    let base = field_ptr as isize;
    Some((base + off as isize) as *const T)
}

/// Read a `BlobStr` (`[len:i32 | bytes]`) at `ptr` as a `&str`.
///
/// # Safety
/// `ptr` must point to a valid `BlobStr` inside a descriptor blob.
unsafe fn read_blob_str<'a>(ptr: *const i32) -> &'a str {
    let len = unsafe { *ptr } as usize;
    let bytes = unsafe { std::slice::from_raw_parts(ptr.add(1) as *const u8, len) };
    // Backend bakes valid UTF-8 (type/constructor names are Rust strings).
    std::str::from_utf8(bytes).unwrap_or("<bad-utf8>")
}

// ── The pure descriptor-driven formatter ───────────────────────────────────────

/// Render an `Int` (§12.9).
pub(crate) fn render_int(value: i64) -> String {
    format!("{value}")
}

/// Render a `Float` (§12.9): `d.d`, with a mandatory `.0`.
pub(crate) fn render_float(value: f64) -> String {
    let s = format!("{value}");
    if s.contains('.') { s } else { format!("{s}.0") }
}

/// Render a `Bool` (§12.9).
pub(crate) fn render_bool(value: bool) -> String {
    if value { "true" } else { "false" }.to_string()
}

/// Render `value` by the backend-baked descriptor for its static type.
///
/// **Purity (BC §4b invariant 12).** The walk performs no symbol-table access
/// and holds no thread-local state. Everything it needs (ADT constructor names,
/// field layouts, single-ctor suppression) is baked into the descriptor at
/// codegen, and it reuses only the heap-layout reads intrinsics owns.
///
/// # Safety
/// `descriptor` must be the root of a valid descriptor blob for the static type
/// of `value`, and `value` must borrow a live value of that type.
pub(crate) unsafe fn render_described(
    value: Borrowed<'_>,
    descriptor: NonNull<DisplayDescriptor>,
) -> String {
    // SAFETY: the caller's contract.
    unsafe { render_value(value, descriptor.as_ptr()) }
}

/// Render `value` per `desc` to a Rust `String` (no `:Type` prefix).
///
/// # Safety
/// `desc` must point to a valid [`DisplayDescriptor`] blob root, and `value`
/// must be consistent with that descriptor's kind (scalar or the right heap
/// shape).
unsafe fn render_value(value: Borrowed<'_>, desc: *const DisplayDescriptor) -> String {
    let kind = unsafe { (*desc).kind };
    let word = value.raw_for_read();
    match kind {
        k if k == DescriptorKind::Int as i32 => render_int(word),
        k if k == DescriptorKind::Bool as i32 => render_bool(word != 0),
        k if k == DescriptorKind::Float as i32 => render_float(f64::from_bits(word as u64)),
        k if k == DescriptorKind::String as i32 => {
            // SAFETY: the descriptor's kind says the value is a live HeapString.
            let s = unsafe { crate::heap_string::read_string_as_str(value) };
            format!("\"{s}\"")
        }
        k if k == DescriptorKind::Fn as i32 => "#closure".to_string(),
        k if k == DescriptorKind::Io as i32 => "#io".to_string(),
        k if k == DescriptorKind::Vec as i32 => unsafe { render_vec(value, desc) },
        k if k == DescriptorKind::Adt as i32 => unsafe { render_adt(value, desc) },
        // TypeVar (residual) and any unknown kind: bare value fallback.
        _ => render_int(word),
    }
}

/// Render a `HeapVec` value as `[e1 e2 …]` using the single child descriptor.
///
/// # Safety
/// `desc.kind == Vec`; `value` is a live `HeapVec` block.
unsafe fn render_vec(value: Borrowed<'_>, desc: *const DisplayDescriptor) -> String {
    let base = value.raw_for_read() as *const u8;
    // SAFETY: value is a live HeapVec block.
    let len = unsafe { *(base.add(crate::vec_runtime::LEN_OFFSET) as *const i64) } as usize;
    if len == 0 {
        return "[]".to_string();
    }
    let data_ptr =
        unsafe { *(base.add(crate::vec_runtime::DATA_PTR_OFFSET) as *const *const Borrowed<'_>) };
    if data_ptr.is_null() {
        return "[]".to_string();
    }
    // SAFETY: the borrowed Vec keeps its `len` initialized element words live;
    // `Borrowed` is a transparent word.
    let elements = unsafe { std::slice::from_raw_parts(data_ptr, len) };
    // Resolve the element child descriptor (self-relative from child0_off).
    let child0_field = unsafe { ptr::addr_of!((*desc).child0_off) };
    let elem_desc: Option<*const DisplayDescriptor> = unsafe { follow_self_rel(child0_field) };
    let elems: Vec<String> = elements
        .iter()
        .map(|&elem| match elem_desc {
            Some(ed) => unsafe { render_value(elem, ed) },
            None => render_int(elem.raw_for_read()),
        })
        .collect();
    format!("[{}]", elems.join(" "))
}

/// Render an Adt value per spec §1.5 using the baked constructor table.
///
/// Field-less: `Type.Ctor` (or bare `Ctor` if single-match). Data:
/// `(Type.Ctor f1 f2 …)` (or `(Ctor …)` if single-match). A case code the walk
/// does not know renders `<unknown-repr:N>` and reads no heap word.
///
/// # Safety
/// `desc.kind == Adt`; `value` is a value of the described type: a tag or a
/// `HeapAdt` block, as the descriptor's case says.
unsafe fn render_adt(value: Borrowed<'_>, desc: *const DisplayDescriptor) -> String {
    let word = value.raw_for_read();
    // Type name (for the Type.Ctor prefix). May be absent defensively.
    let name_field = unsafe { ptr::addr_of!((*desc).name_off) };
    let type_name: &str = match unsafe { follow_self_rel::<i32>(name_field) } {
        Some(p) => unsafe { read_blob_str(p) },
        None => "",
    };

    // Constructor table.
    let ctors_field = unsafe { ptr::addr_of!((*desc).ctors_off) };
    let Some(ctab) = (unsafe { follow_self_rel::<i32>(ctors_field) }) else {
        // No ctor table -> bare value fallback.
        return render_int(word);
    };
    // CtorTable: [ n_ctors:i32 | single_match:i32 | case:i32 | CtorEntry[n] ]
    let n_ctors = unsafe { *ctab } as usize;
    let single_match = unsafe { *ctab.add(1) } != 0;
    let case = unsafe { *ctab.add(2) };
    // CtorEntry stride = 4 i32s (tag, n_fields, name_off, fields_off).
    let entries_base = unsafe { ctab.add(3) };

    let Some(repr) = u8::try_from(case).ok().and_then(SumRepr::from_code) else {
        return format!("<unknown-repr:{case}>");
    };
    let (runtime_tag, is_block) = match value.classify(repr) {
        SumWord::Tag(tag) => (tag as i64, false),
        // SAFETY: a block of this type stores its constructor tag after its
        // header.
        SumWord::Block => (
            unsafe { *((word as *const u8).add(HeapAdt::TAG_OFFSET as usize) as *const i64) },
            true,
        ),
    };

    // Find the CtorEntry whose tag matches.
    let mut found: Option<*const i32> = None;
    for i in 0..n_ctors {
        let entry = unsafe { entries_base.add(i * 4) };
        let tag = unsafe { *entry } as i64;
        if tag == runtime_tag {
            found = Some(entry);
            break;
        }
    }
    let Some(entry) = found else {
        return format!("<unknown-tag:{runtime_tag}>");
    };
    let n_fields = unsafe { *entry.add(1) } as usize;
    let ctor_name_field = unsafe { entry.add(2) };
    let ctor_name: &str = match unsafe { follow_self_rel::<i32>(ctor_name_field) } {
        Some(p) => unsafe { read_blob_str(p) },
        None => "<ctor>",
    };

    let ctor_display = if single_match {
        ctor_name.to_string()
    } else {
        format!("{type_name}.{ctor_name}")
    };

    if n_fields == 0 || !is_block {
        // A field-less constructor, a tag or a block: no field is read.
        return ctor_display;
    }

    // Data constructor: read each field + its child descriptor.
    let fields_off_field = unsafe { entry.add(3) };
    let Some(field_offs) = (unsafe { follow_self_rel::<i32>(fields_off_field) }) else {
        return ctor_display;
    };
    let mut field_strs = Vec::with_capacity(n_fields);
    for i in 0..n_fields {
        // field_offs[i] is a self-relative offset (from its own address) to the
        // field's child DisplayDescriptor.
        let off_field = unsafe { field_offs.add(i) };
        let field_desc: Option<*const DisplayDescriptor> = unsafe { follow_self_rel(off_field) };
        // SAFETY: a data constructor's value holds `n_fields` field words.
        let field = unsafe { value.field(HeapAdt::field_offset(i) as usize) };
        let s = match field_desc {
            Some(fd) => unsafe { render_value(field, fd) },
            None => render_int(field.raw_for_read()),
        };
        field_strs.push(s);
    }
    format!("({ctor_display} {})", field_strs.join(" "))
}

#[cfg(test)]
mod tests;
