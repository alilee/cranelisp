//! `CLAdt<T>` — the platform-DLL ADT-marshalling wrapper.
//!
//! An ADT value crosses the FFI boundary as one word, and the word is one of
//! two things (`design/arch/platform-interface.md` §5.6): a field-less
//! variant is its constructor's tag, and a variant with fields is the base of
//! a tagged heap block. [`CLAdt<T>`] holds the word; [`CLAdt::view`] decides
//! which it is, answering [`CLAdtView::Tag`] or [`CLAdtView::Block`]. Field
//! reads exist only on [`CLAdtBlock<T>`], so a field read on a tag does not
//! compile.
//!
//! The marker type `T` carries the type's schema key
//! ([`CLAdtType::TYPE_NAME`]). A platform does not declare its ADTs: its data
//! types are ordinary `.cl` modules, and the DLL embeds the compiler-generated
//! schema artifact (`declare_platform! { schema: include_str!(…), … }`), which
//! the macro parses once and installs with [`set_global_schema`]. A block's
//! field read resolves the field's offset and declared [`FieldType`] from that
//! schema **by name**, with no host call. [`CLAdt::construct`] with fields
//! allocates through [`crate::HostCallbacks::alloc_with_tag`], and a block's last
//! reference goes to [`crate::HostCallbacks::release`] with the marker's key.
//!
//! See `design/platform/platform.md` §4.5 and §6.1.

use std::marker::PhantomData;
use std::sync::OnceLock;

use cranelisp_types::NULLARY_TAG_THRESHOLD;

use crate::schema::{Ctor, FieldType, Schema, render_field_type};
use crate::{CLHeap, CLOwned, CLType, HEAP_HEADER_SIZE};

// ---------------------------------------------------------------------
// Marker-type trait
// ---------------------------------------------------------------------

/// Marker trait for typed `CLAdt` parameters — carries the type's schema key.
///
/// `declare_platform!`'s `adts:` list emits one marker per bare key and checks,
/// at build time, that the embedded schema declares it. A marker for an applied
/// key is written by hand:
///
/// ```ignore
/// pub struct MaybeNamed;
/// impl cranelisp_platform::CLAdtType for MaybeNamed {
///     const TYPE_NAME: &'static str = "(probe/Maybe probe/Named)";
/// }
/// ```
///
/// The marker carries only the key; the layout comes from the embedded schema.
pub trait CLAdtType: 'static {
    /// The schema key of one concrete type, bare (`"shapes/Rectangle"`) or
    /// applied (`"(probe/Maybe probe/Named)"`), exactly as the schema
    /// generator writes it. It keys every field read and release: the lookup
    /// of this type's layout, the witness check when this type is a field's
    /// type, and the host's release of a block's last reference
    /// ([`crate::HostCallbacks::release`]). A key that is not in the
    /// platform's schema ends the process at that release.
    const TYPE_NAME: &'static str;
}

// ---------------------------------------------------------------------
// Process-global embedded schema
// ---------------------------------------------------------------------

/// The DLL's embedded, parsed schema. Installed once by the `declare_platform!`
/// `schema:` embed arm (which parses `include_str!("<name>.platform-schema")`);
/// read by `CLAdt`'s field-access methods.
///
/// Each DLL is its own compilation unit, so this static is per-DLL. The schema
/// is a single artifact per platform (the transitive closure of every ADT the
/// platform's sigs reach), so one global is the right cardinality.
static GLOBAL_SCHEMA: OnceLock<Schema> = OnceLock::new();

/// Install the DLL's parsed schema. Called by the `declare_platform!` macro's
/// `schema:` embed arm. Idempotent — a second install is ignored (the embed
/// arm runs once).
pub fn set_global_schema(schema: Schema) {
    let _ = GLOBAL_SCHEMA.set(schema);
}

/// The DLL's embedded schema. Panics if the DLL did not embed one (a
/// programmer error: `read_field` was called on a platform that declared no
/// `schema:` arm). Construction-only / scalar-only DLLs never reach this.
fn global_schema() -> &'static Schema {
    GLOBAL_SCHEMA.get().unwrap_or_else(|| {
        panic!(
            "CLAdt field access requires an embedded schema, but this platform \
             DLL did not embed one. Add `schema: include_str!(\"<name>.platform-schema\")` \
             to declare_platform! and regenerate the artifact with /platform-schema. \
             See design/arch/platform-interface.md §5.5."
        )
    })
}

// ---------------------------------------------------------------------
// CLAdt<T> wrapper
// ---------------------------------------------------------------------

/// An ADT value crossing the FFI boundary: one word that is a field-less
/// variant's tag or the base of a tagged heap block
/// (`[total_size: i64][rc: i64][tag: u32][pad: u32][fields…]`).
///
/// [`view`](Self::view) says which, and only its block offers field reads.
/// [`read_tag`](Self::read_tag), the count operations and
/// [`construct`](Self::construct) work on either case; a tag is never counted.
///
/// `#[repr(transparent)]` over `i64` plus a zero-sized `PhantomData<T>` for the
/// marker; the JIT and host see exactly one `i64`.
#[repr(transparent)]
pub struct CLAdt<T: CLAdtType>(i64, PhantomData<T>);

impl<T: CLAdtType> std::fmt::Debug for CLAdt<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "CLAdt<{}>({:#x})", T::TYPE_NAME, self.0)
    }
}

impl<T: CLAdtType> Clone for CLAdt<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: CLAdtType> Copy for CLAdt<T> {}

impl<T: CLAdtType> CLType for CLAdt<T> {
    fn to_raw(self) -> i64 {
        self.0
    }
}

impl<T: CLAdtType> CLHeap for CLAdt<T> {
    /// Increment a block's count; a tag counts nothing.
    fn inc_rc(&self) {
        if let CLAdtView::Block(block) = self.view() {
            crate::heap_inc_rc(block.base);
        }
    }

    /// Decrement a block's count; at the last reference, hand the block to
    /// the host's [`release`](crate::HostCallbacks::release) with
    /// `T::TYPE_NAME`, never to `free`, since a block can hold counted values.
    /// A tag counts nothing.
    fn dec_rc(&self) {
        if let CLAdtView::Block(block) = self.view()
            && let crate::Decrement::LastReference = crate::heap_dec_rc(block.base)
        {
            let key = T::TYPE_NAME;
            crate::get_host_release()(block.base, key.as_ptr(), key.len());
        }
    }
}

impl<T: CLAdtType> CLAdt<T> {
    /// Wrap a word handed across the FFI boundary: a field-less variant's tag
    /// or a block's base.
    pub fn from_raw(word: i64) -> Self {
        CLAdt(word, PhantomData)
    }

    /// Say whether the word is a tag or a block. The word, read as unsigned,
    /// is a tag exactly when it is below
    /// [`cranelisp_types::NULLARY_TAG_THRESHOLD`], so a tag always fits `u32`.
    /// Reads no memory.
    pub fn view(&self) -> CLAdtView<T> {
        let word = self.0 as u64;
        if word < NULLARY_TAG_THRESHOLD as u64 {
            CLAdtView::Tag(word as u32)
        } else {
            CLAdtView::Block(CLAdtBlock {
                base: self.0,
                marker: PhantomData,
            })
        }
    }

    /// The constructor's tag: the word itself for a field-less variant, the
    /// `u32` at payload+0 for a block. No schema lookup.
    pub fn read_tag(&self) -> u32 {
        match self.view() {
            CLAdtView::Tag(tag) => tag,
            CLAdtView::Block(block) => block.tag(),
        }
    }

    /// Build a value of constructor `tag` holding `fields`, and own it.
    ///
    /// With no fields the value is the tag itself and no host entry is
    /// called. With fields, the host's
    /// [`alloc_with_tag`](crate::HostCallbacks::alloc_with_tag) builds the
    /// block with a count of 1, which the returned `CLOwned` holds. Each field
    /// word is stored as given and not counted: a counted field passes its
    /// reference to the block.
    ///
    /// # Panics
    ///
    /// With no fields, when `tag` is at or above
    /// [`cranelisp_types::NULLARY_TAG_THRESHOLD`]: such a word would read
    /// back as a block's base. The language does not keep every tag below
    /// the threshold: a field-less constructor of a type with a parameter, at
    /// position 1,024 or later, receives one (safety-invariant row R25 in
    /// `design/arch/safety-invariants.md`, open with the user). This check
    /// refuses such a tag here; it does not stop the compiler emitting one.
    pub fn construct(tag: u32, fields: &[i64]) -> CLOwned<CLAdt<T>> {
        if fields.is_empty() {
            assert!(
                (tag as usize) < NULLARY_TAG_THRESHOLD,
                "CLAdt::construct: field-less tag {tag} for {} is at or above \
                 NULLARY_TAG_THRESHOLD ({NULLARY_TAG_THRESHOLD}); such a word reads \
                 as a block's base. See design/arch/platform-interface.md §5.6.",
                T::TYPE_NAME
            );
            return CLAdt::<T>::from_raw(tag as i64).into_owned_consuming();
        }
        let alloc_with_tag = crate::get_host_alloc_with_tag();
        let base = alloc_with_tag(tag, fields.len() as u32, fields.as_ptr());
        CLAdt::<T>::from_raw(base).into_owned_consuming()
    }
}

/// What a [`CLAdt<T>`] word is: a field-less variant's tag, or a block.
/// Produced only by [`CLAdt::view`].
pub enum CLAdtView<T: CLAdtType> {
    /// A field-less variant, which is its constructor's tag. It has no fields.
    Tag(u32),
    /// A variant with fields, held in a heap block.
    Block(CLAdtBlock<T>),
}

/// A [`CLAdt<T>`] word known to be a block's base — the only receiver of a
/// field read.
///
/// It exists only inside [`CLAdtView::Block`]: it has no public constructor and
/// is not a [`CLType`], so it does not cross as a value and is not a field's
/// type. It conveys no ownership: it borrows the reference the `CLAdt` it came
/// from is held by.
pub struct CLAdtBlock<T: CLAdtType> {
    base: i64,
    marker: PhantomData<T>,
}

impl<T: CLAdtType> std::fmt::Debug for CLAdtBlock<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "CLAdtBlock<{}>({:#x})", T::TYPE_NAME, self.base)
    }
}

impl<T: CLAdtType> Clone for CLAdtBlock<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: CLAdtType> Copy for CLAdtBlock<T> {}

impl<T: CLAdtType> CLAdtBlock<T> {
    fn payload_ptr(&self) -> i64 {
        self.base + HEAP_HEADER_SIZE
    }

    fn tag(&self) -> u32 {
        // SAFETY: a block's base addresses a live tagged block, whose payload
        // starts with its u32 constructor tag.
        unsafe { *(self.payload_ptr() as *const u32) }
    }

    /// Read a field **by name**, resolving its offset and declared type from
    /// the embedded schema for `T::TYPE_NAME`. Sum-type fields are named with
    /// their constructor (`"Some.val"`); product fields plain (`"w"`) or
    /// self-qualified (`"Rectangle.w"`). A field of ADT type reads as a
    /// `CLAdt`, which may itself be a tag.
    ///
    /// # Panics
    ///
    /// When the field is not in the schema; when the field names a constructor
    /// other than the one this block holds; or when `F`'s witness does not
    /// match the field's declared type, an ADT witness matching only the
    /// field type's whole schema key.
    pub fn read_field<F>(&self, field_name: &str) -> F
    where
        F: CLType + CLTypeWitness,
    {
        F::from_raw_i64(self.checked_field_word::<F>(field_name))
    }

    /// Read a counted field by name and own it: the returned [`CLOwned<F>`]
    /// holds a new reference, released on drop. Checks and panics as
    /// [`read_field`](Self::read_field).
    pub fn own_field<F: CLHeap + CLTypeWitness>(&self, field_name: &str) -> CLOwned<F> {
        F::from_raw_i64(self.checked_field_word::<F>(field_name)).own()
    }

    /// Resolve `field_name`, check the block's constructor and `F`'s witness,
    /// and read the field's word.
    fn checked_field_word<F: CLTypeWitness>(&self, field_name: &str) -> i64 {
        let field = resolve_field::<T>(field_name);
        let held = self.tag();
        if held != field.ctor.tag {
            let held_name = field
                .shape_ctors
                .iter()
                .find(|c| c.tag == held)
                .map_or("<no constructor with this tag>", |c| c.name.as_str());
            panic!(
                "CLAdt field read against another constructor:\n  \
                 type:        {}\n  \
                 field:       {field_name}\n  \
                 asked for:   {} (tag {})\n  \
                 block holds: {held_name} (tag {held})\n  \
                 cause:       match on read_tag before reading a constructor's field\n  \
                 see:         design/platform/platform.md §6.1",
                T::TYPE_NAME,
                field.ctor.name,
                field.ctor.tag,
            );
        }
        F::check_witness(T::TYPE_NAME, field_name, field.declared);
        // SAFETY: the offset comes from the embedded schema, which the compiler
        // generated from the module graph the host compiles (the layout-hash
        // gate refuses a stale one), and the check above proves the block holds
        // the constructor the offset belongs to.
        unsafe { *((self.payload_ptr() + field.offset as i64) as *const i64) }
    }
}

// ---------------------------------------------------------------------
// CLType witness trait — the bound `F: CLTypeWitness` on read_field/own_field
// ---------------------------------------------------------------------

/// Compile-time + runtime witness for the field-type `F` at a `read_field` /
/// `own_field` call site, checked against the embedded schema's declared
/// [`FieldType`].
pub trait CLTypeWitness: Sized {
    /// What schema field-type `Self` represents.
    fn expected_field_type() -> ExpectedFieldType;

    /// Build a typed value from the raw i64 read from the heap.
    fn from_raw_i64(raw: i64) -> Self;

    /// Compare the schema's declared type for a field against this witness;
    /// panic on mismatch.
    fn check_witness(type_name: &str, field_name: &str, declared: &FieldType) {
        let expected = Self::expected_field_type();
        if !expected.matches(declared) {
            panic!(
                "CLAdt field-type witness mismatch:\n  \
                 type:      {type_name}\n  \
                 field:     {field_name}\n  \
                 expected:  {expected:?}\n  \
                 declared:  {declared:?}\n  \
                 cause:     wrong type witness at the call site, or a stale schema.\n  \
                 see:       design/arch/platform-interface.md §5.5"
            )
        }
    }
}

/// Witness-side representation of a CL field type. Compared against the
/// embedded schema's [`FieldType`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExpectedFieldType {
    Int,
    Bool,
    Float,
    String,
    /// The witness is `CLAdt<T>`; this is `T::TYPE_NAME`, the whole schema
    /// key of one concrete type, bare or applied.
    Adt(&'static str),
}

impl ExpectedFieldType {
    fn matches(&self, declared: &FieldType) -> bool {
        match (self, declared) {
            (ExpectedFieldType::Int, FieldType::Scalar(n)) => n == "primitives/Int",
            (ExpectedFieldType::Bool, FieldType::Scalar(n)) => n == "primitives/Bool",
            (ExpectedFieldType::Float, FieldType::Scalar(n)) => n == "primitives/Float",
            (ExpectedFieldType::String, FieldType::Scalar(n)) => n == "primitives/String",
            // The marker's key must be the field type's whole schema key,
            // rendered as the parser renders every key.
            (ExpectedFieldType::Adt(key), declared @ FieldType::Adt(..)) => {
                *key == render_field_type(declared)
            }
            _ => false,
        }
    }
}

impl CLTypeWitness for crate::CLInt {
    fn expected_field_type() -> ExpectedFieldType {
        ExpectedFieldType::Int
    }
    fn from_raw_i64(raw: i64) -> Self {
        crate::CLInt::from(raw)
    }
}

impl CLTypeWitness for crate::CLBool {
    fn expected_field_type() -> ExpectedFieldType {
        ExpectedFieldType::Bool
    }
    fn from_raw_i64(raw: i64) -> Self {
        crate::CLBool::from(raw != 0)
    }
}

impl CLTypeWitness for crate::CLFloat {
    fn expected_field_type() -> ExpectedFieldType {
        ExpectedFieldType::Float
    }
    fn from_raw_i64(raw: i64) -> Self {
        crate::CLFloat::from(f64::from_ne_bytes(raw.to_ne_bytes()))
    }
}

impl CLTypeWitness for crate::CLString {
    fn expected_field_type() -> ExpectedFieldType {
        ExpectedFieldType::String
    }
    fn from_raw_i64(raw: i64) -> Self {
        // SAFETY: CLString is #[repr(transparent)] over i64; this is the
        // standard wrap used at FFI boundaries.
        unsafe { std::mem::transmute::<i64, crate::CLString>(raw) }
    }
}

impl<T: CLAdtType> CLTypeWitness for CLAdt<T> {
    fn expected_field_type() -> ExpectedFieldType {
        ExpectedFieldType::Adt(T::TYPE_NAME)
    }
    fn from_raw_i64(raw: i64) -> Self {
        CLAdt::<T>::from_raw(raw)
    }
}

// ---------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------

/// A field resolved against the embedded schema.
struct ResolvedField {
    /// The constructor the field belongs to.
    ctor: &'static Ctor,
    /// Every constructor of the type, to name the one a block holds.
    shape_ctors: &'static [Ctor],
    /// Byte offset from the payload.
    offset: usize,
    declared: &'static FieldType,
}

/// Resolve a field name (dot-qualified for a sum) against the embedded schema.
/// Panics on a schema miss.
fn resolve_field<T: CLAdtType>(field_name: &str) -> ResolvedField {
    let schema = global_schema();
    let type_key = T::TYPE_NAME;

    let Some(shape) = schema.lookup_type(type_key) else {
        let known = schema.known_type_keys().join(", ");
        panic!(
            "CLAdt::read_field schema type-key miss:\n  \
             type:        {type_key}\n  \
             known keys:  [{known}]\n  \
             cause:       type key not in this platform's embedded schema\n  \
             see:         design/arch/platform-interface.md §5.5"
        );
    };

    // Dot-qualified form — `"Some.val"` names a sum-type constructor; a
    // self-qualified `"Rectangle.w"` on a product strips to the bare field.
    let (ctor_name, canonical_field): (Option<&str>, &str) = match field_name.split_once('.') {
        Some((before, after)) => (Some(before), after),
        None => (None, field_name),
    };
    let ctor_for_lookup = match ctor_name {
        Some(cn) if cn == type_key_tail(type_key) => None,
        other => other,
    };

    let found = schema.select_ctor(shape, ctor_for_lookup).and_then(|ctor| {
        ctor.fields
            .iter()
            .position(|f| f.name == canonical_field)
            .map(|idx| (ctor, idx))
    });
    match found {
        Some((ctor, idx)) => ResolvedField {
            ctor,
            shape_ctors: &shape.ctors,
            offset: Schema::field_offset_of_index(idx),
            declared: &ctor.fields[idx].field_type,
        },
        None => {
            let ctors = schema.ctor_names(type_key).unwrap_or_default().join(", ");
            panic!(
                "CLAdt::read_field schema lookup miss:\n  \
                 type:        {type_key}\n  \
                 asked for:   {field_name}\n  \
                 constructors:[{ctors}]\n  \
                 cause:       field name not in this type's embedded schema (or a \
                              sum-type field was not dot-qualified)\n  \
                 see:         design/arch/platform-interface.md §5.5"
            )
        }
    }
}

/// The unqualified type name of an FQ key (`"shapes/Rectangle"` → `"Rectangle"`)
/// — used to recognise a self-qualifying field prefix on a product.
fn type_key_tail(key: &str) -> &str {
    key.rsplit('/').next().unwrap_or(key)
}

// ---------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------

#[cfg(test)]
mod tests;
