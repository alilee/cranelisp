//! Derivation of a catalog row's register classes from its function's type
//! (`design/intrinsics/intrinsics-table.md` §2.1).
//!
//! [`catalog_row!`] casts the function to the row's stated pointer type, so a
//! row whose type disagrees with its function does not compile, and reads both
//! fields from [`CAbiSignature`], so the classes cannot disagree with the type.
//! A parameter or result type with no [`AbiParam`] implementation does not
//! compile in a row. [`poll_leaf_row!`] builds the address-only poll-leaf row
//! (§2.2).
//!
//! This file names only `catalog::{IntrinsicEntry, AbiClass, PollFn}`: the
//! catalog's compile-fail cells compile it on its own against stand-ins.

use std::ptr::NonNull;

use crate::catalog::AbiClass;

/// A type that crosses the emitted C ABI in one register, with its class.
pub(crate) trait AbiParam {
    const CLASS: AbiClass;
}

macro_rules! word {
    ($($ty:ty),*) => { $(impl AbiParam for $ty { const CLASS: AbiClass = AbiClass::Word; })* };
}
word!(i64, usize, extern "C" fn(i64) -> i64, extern "C" fn(i64));
impl<T> AbiParam for *const T {
    const CLASS: AbiClass = AbiClass::Word;
}
impl<T> AbiParam for *mut T {
    const CLASS: AbiClass = AbiClass::Word;
}
impl<T> AbiParam for NonNull<T> {
    const CLASS: AbiClass = AbiClass::Word;
}
impl AbiParam for f64 {
    const CLASS: AbiClass = AbiClass::Float;
}
impl AbiParam for bool {
    const CLASS: AbiClass = AbiClass::Bool;
}

/// A return type the backend may declare: a class, or none.
pub(crate) trait AbiResult {
    const RESULT: Option<AbiClass>;
}
impl<T: AbiParam> AbiResult for T {
    const RESULT: Option<AbiClass> = Some(T::CLASS);
}
impl AbiResult for () {
    const RESULT: Option<AbiClass> = None;
}

/// The catalog signature of an `extern` function-pointer type.
pub(crate) trait CAbiSignature {
    const PARAMS: &'static [AbiClass];
    const RESULT: Option<AbiClass>;
}

macro_rules! impl_signature {
    ($($param:ident),*) => {
        impl_signature!(@one [extern "C" fn]; $($param),*);
        impl_signature!(@one [unsafe extern "C" fn]; $($param),*);
        impl_signature!(@one [extern "C-unwind" fn]; $($param),*);
    };
    (@one [$($fn_ty:tt)+]; $($param:ident),*) => {
        impl<R: AbiResult, $($param: AbiParam),*> CAbiSignature for $($fn_ty)+($($param),*) -> R {
            const PARAMS: &'static [AbiClass] = &[$($param::CLASS),*];
            const RESULT: Option<AbiClass> = R::RESULT;
        }
        // A diverging function declares no result.
        impl<$($param: AbiParam),*> CAbiSignature for $($fn_ty)+($($param),*) -> ! {
            const PARAMS: &'static [AbiClass] = &[$($param::CLASS),*];
            const RESULT: Option<AbiClass> = None;
        }
    };
}

impl_signature!();
impl_signature!(A);
impl_signature!(A, B);
impl_signature!(A, B, C);
impl_signature!(A, B, C, D);
impl_signature!(A, B, C, D, E);
impl_signature!(A, B, C, D, E, F);

/// One catalog row:
/// `catalog_row!(name, path::to::function, fn-pointer type)`.
macro_rules! catalog_row {
    ($name:literal, $function:path, $fn_ty:ty $(,)?) => {
        $crate::catalog::IntrinsicEntry {
            name: $name,
            ptr: ($function as $fn_ty) as *const u8,
            params: <$fn_ty as $crate::catalog::signature::CAbiSignature>::PARAMS,
            result: <$fn_ty as $crate::catalog::signature::CAbiSignature>::RESULT,
        }
    };
}
pub(crate) use catalog_row;

/// The poll-leaf row: `poll_leaf_row!(name, path::to::function)`.
///
/// Admits a function only through a cast to `PollFn`, the ABI the trampoline
/// calls a poll node's `code_ptr` through. Its three `Word` parameters and
/// `Word` result are the uniform-word declaration the backend takes the leaf's
/// address from; they do not describe a call ABI, and emitted code never calls
/// this row.
macro_rules! poll_leaf_row {
    ($name:literal, $function:path) => {
        $crate::catalog::IntrinsicEntry {
            name: $name,
            ptr: ($function as $crate::catalog::PollFn) as *const u8,
            params: &[
                $crate::catalog::AbiClass::Word,
                $crate::catalog::AbiClass::Word,
                $crate::catalog::AbiClass::Word,
            ],
            result: Some($crate::catalog::AbiClass::Word),
        }
    };
}
pub(crate) use poll_leaf_row;
