//! How the values of a sum type are held: as tags, as blocks, or as either.
//!
//! One derivation ([`derive`]) decides it from a type's constructors and the
//! inline policy. Producers and readers ask the resulting [`SumRepr`]; the
//! numbers it decides from are private to this module.

use crate::{
    CallableOrigin, CodeStore, FQTypeName, LinkerStore, SymbolTable, TAG_SCONS, TAG_SNIL,
    type_ctor_names,
};

/// No block's base is below this word, so a word below it cannot be a block.
///
/// Asserted, not established here. Its falsifier is an allocation returning
/// an address below it; no supported target maps that page.
///
/// A platform and emitted code both compile this value in, through
/// [`SumRepr::classify`] and [`SumRepr::tag_bound`], and no schema text
/// carries it. Changing it steps the platform crate's `ABI_VERSION` and the
/// backend's `CACHE_SCHEMA_VERSION` in the same change-set.
const BLOCK_BASE_FLOOR: u64 = 1024;

/// The inline policy: a type with both kinds of constructor holds its
/// field-less constructors as tags only when every such tag is below this
/// limit. Zero means no such type holds a tag.
///
/// Revising the policy is an edit to this value. A revision changes emitted
/// code and descriptors, so it steps the backend's `CACHE_SCHEMA_VERSION`.
/// It does not step `ABI_VERSION`: a platform compiles in no policy, and a
/// type whose case changes has another schema text.
///
/// The runtime archive (`libcranelisp_exe_bundle.a`) compiles this value in
/// and nothing compares the archive with the compiler, so the archive is
/// rebuilt with the compiler after a revision.
const INLINE_LIMIT: u64 = 1024;

// A tag held inline must never read as a block's base.
const _: () = assert!(INLINE_LIMIT <= BLOCK_BASE_FLOOR);

/// How every value of one sum type is held in a word.
///
/// Derived from the type's constructors by [`sum_repr`]; never stored. A
/// constructor with fields is a block in every case. A type whose
/// constructors all have fields is [`Blocks`](Self::Blocks) under every
/// policy, which is what lets Rust code mirror the layout of `Sexp` and the
/// `IO` node without asking.
///
/// Closed and exhaustive on purpose: a new case must break every match.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SumRepr {
    /// Every value is a tag, with no upper bound. The type has field-less
    /// constructors only.
    Tags,
    /// Every value is a block's base. A field-less constructor is a block
    /// with no fields.
    Blocks,
    /// A field-less constructor is a tag below [`tag_bound`](Self::tag_bound);
    /// a constructor with fields is a block.
    TagOrBlock,
}

/// What a word of a sum type is, as [`SumRepr::classify`] reads it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SumWord {
    /// The word is this constructor tag. There is no block to read.
    Tag(u64),
    /// The word is a block's base; the constructor tag is stored in the block.
    Block,
}

impl SumRepr {
    /// Reads `word` as a value of a type held this way.
    ///
    /// The caller guarantees `word` is a value of such a type. No other word
    /// has a meaning here, and none is detected.
    pub const fn classify(self, word: u64) -> SumWord {
        match self {
            SumRepr::Tags => SumWord::Tag(word),
            SumRepr::Blocks => SumWord::Block,
            SumRepr::TagOrBlock if word < BLOCK_BASE_FLOOR => SumWord::Tag(word),
            SumRepr::TagOrBlock => SumWord::Block,
        }
    }

    /// Whether a producer builds a field-less constructor as its tag. When
    /// false it builds a block with no fields.
    pub const fn fieldless_is_tag(self) -> bool {
        match self {
            SumRepr::Tags | SumRepr::TagOrBlock => true,
            SumRepr::Blocks => false,
        }
    }

    /// The unsigned comparison that separates a tag from a block in emitted
    /// code: a word below the bound is a tag. `None` when every value is held
    /// one way and no comparison is needed.
    pub const fn tag_bound(self) -> Option<u64> {
        match self {
            SumRepr::TagOrBlock => Some(BLOCK_BASE_FLOOR),
            SumRepr::Tags | SumRepr::Blocks => None,
        }
    }

    /// The case's number where it is written down: a trace's display
    /// descriptor and a platform schema.
    ///
    /// A platform and its host read one schema text through these numbers,
    /// so renumbering a case steps the platform crate's `ABI_VERSION` and the
    /// backend's `CACHE_SCHEMA_VERSION` in the same change-set.
    pub const fn code(self) -> u8 {
        match self {
            SumRepr::Tags => 0,
            SumRepr::Blocks => 1,
            SumRepr::TagOrBlock => 2,
        }
    }

    /// The case [`code`](Self::code) wrote, or `None` for any other number.
    pub const fn from_code(code: u8) -> Option<Self> {
        match code {
            0 => Some(SumRepr::Tags),
            1 => Some(SumRepr::Blocks),
            2 => Some(SumRepr::TagOrBlock),
            _ => None,
        }
    }
}

/// One constructor as the derivation sees it.
#[derive(Clone, Copy)]
struct CtorShape {
    tag: u64,
    field_count: usize,
}

/// The one derivation, and the only reader of the inline limit.
///
/// A type with no field-less constructor is `Blocks`, which includes a type
/// with no constructor at all: it has no value to hold.
const fn derive(ctors: &[CtorShape], inline_limit: u64) -> SumRepr {
    let mut highest_fieldless_tag: Option<u64> = None;
    let mut has_fields = false;
    let mut i = 0;
    while i < ctors.len() {
        let ctor = ctors[i];
        if ctor.field_count == 0 {
            highest_fieldless_tag = match highest_fieldless_tag {
                Some(highest) if highest >= ctor.tag => Some(highest),
                _ => Some(ctor.tag),
            };
        } else {
            has_fields = true;
        }
        i += 1;
    }
    match highest_fieldless_tag {
        None => SumRepr::Blocks,
        Some(_) if !has_fields => SumRepr::Tags,
        Some(highest) if highest < inline_limit => SumRepr::TagOrBlock,
        Some(_) => SumRepr::Blocks,
    }
}

/// How the values of the defined type `fqtn` are held.
///
/// `table` is the table of the module that defines the type. The answer is
/// derived from each constructor's recorded tag and field count on every
/// call.
///
/// `None` is a refusal: the type is not a defined type in `table`, or one of
/// its constructors is not recorded there as a constructor of `fqtn`, as
/// when `table` is another module's. A caller reports that; it must not
/// choose a case.
pub fn sum_repr<C, L>(table: &SymbolTable<C, L>, fqtn: &FQTypeName) -> Option<SumRepr>
where
    C: CodeStore,
    L: LinkerStore,
{
    let ctors = type_ctor_names(table, fqtn)?
        .iter()
        .map(|name| match &table.get(name.as_ref())?.callable()?.origin {
            CallableOrigin::Ctor {
                type_name,
                tag,
                field_count,
                ..
            } if type_name == fqtn => Some(CtorShape {
                tag: u64::try_from(*tag).ok()?,
                field_count: *field_count,
            }),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some(derive(&ctors, INLINE_LIMIT))
}

/// How `macros/SList` is held, for Rust code that builds and reads lists
/// without a table. Derived from [`TAG_SNIL`] and [`TAG_SCONS`] by the same
/// derivation as [`sum_repr`].
pub const SLIST_REPR: SumRepr = derive(
    &[
        CtorShape {
            tag: TAG_SNIL as u64,
            field_count: 0,
        },
        CtorShape {
            tag: TAG_SCONS as u64,
            field_count: 2,
        },
    ],
    INLINE_LIMIT,
);

/// The tag of `None` in `primitives/Option`, which has no fields.
///
/// The binary's bootstrap registers the type and numbers its constructors by
/// position; this crate cannot assert that order. A producer builds `None`
/// as [`OPTION_REPR`] says a field-less constructor is built.
pub const TAG_NONE: i64 = 0;

/// The tag of `Some` in `primitives/Option`, a block with one field.
///
/// Numbered by the binary's bootstrap, as [`TAG_NONE`] is.
pub const TAG_SOME: i64 = 1;

/// How `primitives/Option` is held, for Rust code that builds and reads an
/// `Option` without a table. Derived from [`TAG_NONE`] and [`TAG_SOME`] by
/// the same derivation as [`sum_repr`].
pub const OPTION_REPR: SumRepr = derive(
    &[
        CtorShape {
            tag: TAG_NONE as u64,
            field_count: 0,
        },
        CtorShape {
            tag: TAG_SOME as u64,
            field_count: 1,
        },
    ],
    INLINE_LIMIT,
);

#[cfg(test)]
mod tests;
