//! `CLAdt<T>` — the platform-DLL ADT-marshalling wrapper.
//!
//! An ADT value crosses the FFI boundary as one word, and the word is a
//! constructor's tag or the base of a tagged heap block
//! (`design/arch/platform-interface.md` §5.6). Which one is decided by the
//! type's case, a [`SumRepr`] the embedded schema records for each type: a
//! constructor with fields is always a block, and a field-less one is a tag
//! unless the case holds every value as a block. [`CLAdt<T>`] holds the word;
//! [`CLAdt::view`] decides which it is, answering [`CLAdtView::Tag`] or
//! [`CLAdtView::Block`]. Field reads exist only on [`CLAdtBlock<T>`], so a
//! field read on a tag does not compile.
//!
//! The marker type `T` carries the type's schema key
//! ([`CLAdtType::TYPE_NAME`]). A platform does not declare its ADTs: its data
//! types are ordinary `.cl` modules, and the DLL embeds the compiler-generated
//! schema artifact (`declare_platform! { schema: include_str!(…), … }`), which
//! the macro parses once and installs with [`set_global_schema`]. Every
//! operation but [`CLAdt::from_raw`] looks `T` up there, and a miss ends the
//! process. A block's field read resolves the field's offset and declared
//! [`FieldType`] from that schema **by name**, with no host call.
//! [`CLAdt::construct`] allocates a block through
//! [`crate::HostCallbacks::alloc_with_tag`], and a block's last reference goes
//! to [`crate::HostCallbacks::release`] with the marker's key.
//!
//! See `design/platform/platform.md` §4.5, §6.1 and §6.2.

use std::marker::PhantomData;
use std::sync::OnceLock;

use cranelisp_types::{SumRepr, SumWord};

use crate::schema::{Ctor, FieldType, Schema, TypeShape, render_field_type};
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
    /// type, the type's case, and the host's release of a block's last
    /// reference ([`crate::HostCallbacks::release`]). A key that is not in the
    /// platform's schema ends the process at the first operation that looks
    /// it up.
    const TYPE_NAME: &'static str;
}

// ---------------------------------------------------------------------
// Process-global embedded schema
// ---------------------------------------------------------------------

/// The DLL's embedded, parsed schema. Installed once by the `declare_platform!`
/// `schema:` embed arm (which parses `include_str!("<name>.platform-schema")`),
/// and left empty when the text does not parse; read by every `CLAdt`
/// operation but `from_raw`.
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

/// The installed schema, or the process ends naming `key`, the marker that
/// needed it.
fn installed_schema(key: &str) -> &'static Schema {
    match GLOBAL_SCHEMA.get() {
        Some(schema) => schema,
        None => end_on_schema_miss(&format!(
            "CLAdt: no schema is installed for {key}: this platform embeds none, or its \
             embedded schema did not parse; regenerate the artifact with \
             /platform-schema <name>, embed it with declare_platform!'s schema: arm, \
             and rebuild (design/platform/platform.md §4.5)"
        )),
    }
}

/// `T`'s entry in the installed schema and the case its values are held by,
/// or the process ends naming `T`'s key.
fn entry_of<T: CLAdtType>() -> (&'static TypeShape, SumRepr) {
    let key = T::TYPE_NAME;
    let schema = installed_schema(key);
    match schema.lookup_entry(key) {
        Some(entry) => entry,
        None => end_on_schema_miss(&format!(
            "CLAdt: the installed schema has no entry {key}; its keys are [{}]; copy the \
             marker's key from the artifact exactly (design/platform/platform.md §4.5)",
            schema.known_type_keys().join(", ")
        )),
    }
}

/// End the process with `message`, one line.
///
/// A schema miss can first be met in a capture's drop at discharge, where an
/// unwinding panic would be contained and the value leaked (§4.2). So the
/// panic is raised inside an `extern "C"` function: it cannot unwind out, and
/// the runtime aborts.
fn end_on_schema_miss(message: &str) -> ! {
    extern "C" fn end(message: *const u8, len: usize) -> ! {
        // SAFETY: the caller below passes a live `&str`'s pointer and length.
        let message =
            unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(message, len)) };
        panic!("{message}")
    }
    end(message.as_ptr(), message.len())
}

// ---------------------------------------------------------------------
// CLAdt<T> wrapper
// ---------------------------------------------------------------------

/// An ADT value crossing the FFI boundary: one word that is a constructor's
/// tag or the base of a tagged heap block
/// (`[total_size: i64][rc: i64][tag: u32][pad: u32][fields…]`), as the type's
/// case in the embedded schema decides.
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
    /// Wrap a word handed across the FFI boundary: a tag or a block's base.
    /// Reads nothing.
    pub fn from_raw(word: i64) -> Self {
        CLAdt(word, PhantomData)
    }

    /// Say whether the word is a tag or a block, from `T`'s case in the
    /// embedded schema: under `Tags` every word is a tag, under `Blocks` every
    /// word is a block, and under `TagOrBlock` the case's
    /// [`classify`](SumRepr::classify) separates them. Reads no memory.
    ///
    /// # Panics
    ///
    /// When the case calls the word a tag and it does not fit `u32`: no value
    /// of the type is such a word, and truncating it would name another
    /// constructor. A schema miss ends the process instead.
    pub fn view(&self) -> CLAdtView<T> {
        let (_, case) = entry_of::<T>();
        match case.classify(self.0 as u64) {
            SumWord::Tag(word) => match u32::try_from(word) {
                Ok(tag) => CLAdtView::Tag(tag),
                Err(_) => panic!(
                    "CLAdt::view: word {word:#x} of {} is held as a tag but does not fit \
                     a u32 tag, so it is not a value of the type \
                     (design/platform/platform.md §4.5)",
                    T::TYPE_NAME
                ),
            },
            SumWord::Block => CLAdtView::Block(CLAdtBlock {
                base: self.0,
                marker: PhantomData,
            }),
        }
    }

    /// The constructor's tag: the word itself for a tag, the `u32` at
    /// payload+0 for a block.
    pub fn read_tag(&self) -> u32 {
        match self.view() {
            CLAdtView::Tag(tag) => tag,
            CLAdtView::Block(block) => block.tag(),
        }
    }

    /// Build a value of constructor `tag` holding `fields`, and own it.
    ///
    /// A field-less constructor of a type whose case keeps field-less
    /// constructors as tags is the tag itself, and no host entry is called.
    /// Otherwise the host's
    /// [`alloc_with_tag`](crate::HostCallbacks::alloc_with_tag) builds the
    /// block, with no fields for a field-less constructor of a `Blocks` type,
    /// and with a count of 1, which the returned `CLOwned` holds. Each field
    /// word is stored as given and not counted: a counted field passes its
    /// reference to the block.
    ///
    /// # Panics
    ///
    /// Unless `tag` names a constructor of `T` in the embedded schema whose
    /// field count is `fields.len()`: a block of another size would be read
    /// past its end, or leak, at its release. The fields themselves are
    /// untyped words and are not checked. A schema miss ends the process
    /// instead.
    pub fn construct(tag: u32, fields: &[i64]) -> CLOwned<CLAdt<T>> {
        let (shape, case) = entry_of::<T>();
        let named = shape
            .ctors
            .iter()
            .any(|ctor| ctor.tag == tag && ctor.fields.len() == fields.len());
        if !named {
            let count = fields.len();
            panic!(
                "CLAdt::construct: {} has no constructor with tag {tag} and {count} field{}; \
                 construct one of the type's constructors with each of its fields \
                 (design/platform/platform.md §4.5)",
                T::TYPE_NAME,
                if count == 1 { "" } else { "s" },
            );
        }
        if fields.is_empty() && case.fieldless_is_tag() {
            return CLAdt::<T>::from_raw(i64::from(tag)).into_owned_consuming();
        }
        let alloc_with_tag = crate::get_host_alloc_with_tag();
        let base = alloc_with_tag(tag, fields.len() as u32, fields.as_ptr());
        CLAdt::<T>::from_raw(base).into_owned_consuming()
    }
}

/// What a [`CLAdt<T>`] word is: a value held as a tag, or a block.
/// Produced only by [`CLAdt::view`].
pub enum CLAdtView<T: CLAdtType> {
    /// A value held as its constructor's tag. It has no fields.
    Tag(u32),
    /// A value held in a heap block: a constructor with fields, or a
    /// field-less one of a type held as blocks.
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
/// Panics on a field-name miss; a type-key miss ends the process.
fn resolve_field<T: CLAdtType>(field_name: &str) -> ResolvedField {
    let type_key = T::TYPE_NAME;
    let (shape, _) = entry_of::<T>();
    let schema = installed_schema(type_key);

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
pub(crate) mod tests;
