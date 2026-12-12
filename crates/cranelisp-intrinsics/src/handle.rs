//! Typed ownership vocabulary for counted runtime references.
//!
//! [`Owned`] represents one obligation to discharge or transfer a counted
//! reference. [`Borrowed`] is a read-only view whose safe constructor ties it
//! to the lifetime of an existing owner.

use std::marker::PhantomData;

use cranelisp_types::{SumRepr, SumWord};

/// One owned counted reference to a Cranelisp runtime value.
///
/// This wrapper is ABI-identical to the raw runtime word. It is deliberately
/// neither [`Copy`] nor [`Clone`]: moving it into a consuming operation records
/// the single discharge obligation in Rust's type system.
///
/// In debug builds (`debug_assertions`), dropping an `Owned` without discharge,
/// storage or ABI transfer panics with a `LEAKED Owned heap handle` message
/// naming the word, unless the thread is already panicking. Release builds have
/// no `Drop` impl, so an abandoned `Owned` leaks its reference silently.
#[repr(transparent)]
#[must_use = "an Owned heap reference must be discharged (consumed, stored, or returned across the ABI shim) — dropping it on the floor leaks"]
pub struct Owned(i64);

impl Owned {
    /// Adopt a raw word whose owned reference has transferred to this frame.
    ///
    /// A tag of a type that holds a constructor as a tag is a valid owned
    /// value and carries no allocation.
    ///
    /// # Safety
    ///
    /// `raw` must represent one live transferred counted reference, or such a
    /// tag. The caller must not discharge the transferred reference after
    /// adoption.
    pub unsafe fn from_abi(raw: i64) -> Self {
        Self(raw)
    }

    /// Transfer this ownership obligation back to a raw ABI word.
    #[must_use]
    pub fn into_raw(self) -> i64 {
        let raw = self.0;
        std::mem::forget(self);
        raw
    }

    /// Borrow this reference for read-only runtime access.
    pub fn as_borrowed(&self) -> Borrowed<'_> {
        Borrowed(self.0, PhantomData)
    }

    /// Return the raw word for read-only layout access.
    pub fn raw_for_read(&self) -> i64 {
        self.0
    }
}

#[cfg(debug_assertions)]
impl Drop for Owned {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            panic!(
                "LEAKED Owned heap handle {:#x} — dropped without discharge, storage, or ABI transfer",
                self.0
            );
        }
    }
}

/// A read-only view of a counted runtime reference.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct Borrowed<'a>(i64, PhantomData<&'a ()>);

impl<'a> Borrowed<'a> {
    /// Assert a retained raw ABI reference for read-only access.
    ///
    /// The borrow cannot outlive the variable that holds the raw word.
    ///
    /// # Safety
    ///
    /// The word in `raw` must remain live for every use of the returned
    /// borrow, or be a tag of a type that holds a constructor as a tag. The
    /// ABI caller owns that lifetime assertion.
    pub unsafe fn from_abi(raw: &'a i64) -> Borrowed<'a> {
        Borrowed(*raw, PhantomData)
    }

    /// Borrow the child word stored `offset` bytes from this value's base.
    ///
    /// The child borrow lives no longer than this one: the parent keeps the
    /// child alive while it is borrowed.
    ///
    /// # Safety
    ///
    /// This value must be a live block whose layout holds a word at `offset`.
    pub unsafe fn field(self, offset: usize) -> Borrowed<'a> {
        // SAFETY: the caller asserts `offset` lies within this live value's
        // layout.
        let child = unsafe { crate::heap_access::read_i64(self.0, offset as isize) };
        Borrowed(child, PhantomData)
    }

    /// What this word is, read as a value of a type held as `repr`: a tag, or
    /// a block that stores its tag.
    ///
    /// `repr` must be the case derived for the value's type; no other case
    /// gives the word a meaning, and a wrong one is not detected.
    pub fn classify(self, repr: SumRepr) -> SumWord {
        repr.classify(self.0 as u64)
    }

    /// Acquire a new counted reference to this block.
    ///
    /// The value must be a block. A word of a sum type that may hold a tag
    /// goes through [`to_owned_as`](Self::to_owned_as) instead; a tag here is
    /// retained as if it were a block's base and faults.
    pub fn to_owned(self) -> Owned {
        crate::rc::rc_inc(self.0);
        // SAFETY: `rc_inc` just established the reference this value adopts.
        unsafe { Owned::from_abi(self.0) }
    }

    /// Acquire a new owned value of a type held as `repr`: a tag is returned
    /// with no count taken, and a block is retained.
    ///
    /// `repr` must be the case derived for the value's type, as for
    /// [`classify`](Self::classify).
    pub fn to_owned_as(self, repr: SumRepr) -> Owned {
        match self.classify(repr) {
            SumWord::Tag(_) => {}
            SumWord::Block => crate::rc::rc_inc(self.0),
        }
        // SAFETY: a tag read from a live borrow of a value of this type is a
        // valid owned value; for a block, `rc_inc` just established the
        // reference this value adopts.
        unsafe { Owned::from_abi(self.0) }
    }

    /// Return the raw word for read-only layout access.
    pub fn raw_for_read(self) -> i64 {
        self.0
    }
}

#[cfg(test)]
pub(crate) fn test_owned(raw: i64) -> Owned {
    // SAFETY: test fixtures use this only where they deliberately model an ABI
    // transfer or another independently counted reference.
    unsafe { Owned::from_abi(raw) }
}

#[cfg(test)]
mod tests;
