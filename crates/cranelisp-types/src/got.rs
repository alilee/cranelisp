//! Global Offset Table (GOT) — per-module runtime code-pointer array.
//!
//! `SymbolTable` owns its module's GOT. The GOT is pure data — a boxed
//! array of `AtomicPtr<u8>` — with no backend-specific dependencies.
//!
//! A call between definitions loads its callee's address from a GOT slot in
//! every mode, so redefining a function updates all call sites
//! (`design/arch/bounded-contexts.md` §3, invariants 3 and 6).
//!
//! The GOT uses `AtomicPtr<u8>` slots so that concurrent codegen workers can
//! write code pointers to disjoint slots without data races. JIT-generated
//! code reads slots via raw pointer loads (`got_base + slot * 8`) which is
//! safe because `AtomicPtr` has the same layout as `*const u8`.

use std::sync::atomic::{AtomicPtr, Ordering};

use crate::{GOT_TABLE_SIZE, LinkerSymbol};

/// What every module's GOT data symbol begins with. The cache linker
/// recognises a GOT atom by it.
pub(crate) const GOT_SYMBOL_PREFIX: &str = "__cranelisp_got_";

/// Shared GOT table: array of atomic function pointers.
///
/// Owned per-module on `SymbolTable`. Workers write to pre-assigned disjoint
/// slots using `store(Release)`. The main thread reads after a flush barrier
/// ensures happens-before. JIT code reads via raw pointer loads at
/// `got_base + slot * 8`.
///
/// # Backing (heap vs. static)
///
/// The default constructor [`GotTable::new`] owns a heap-allocated boxed array
/// — the model for every source module's per-module GOT. A module whose GOT
/// must be a **link-time symbol** supplies a `&'static` writable slab it
/// exports, and the table is built OVER it with
/// [`GotTable::with_static_backing`]: `cranelisp-primitives`
/// (`__cranelisp_got_primitives`) and each loaded platform
/// (`__cranelisp_got_platform_<name>`). A heap address can never be a link
/// symbol. The two backings are otherwise behaviourally identical — both
/// expose the same `[AtomicPtr<u8>; GOT_TABLE_SIZE]` slot array via
/// [`base_ptr`](GotTable::base_ptr), [`store_slot`](GotTable::store_slot),
/// and [`load_slot`](GotTable::load_slot).
pub struct GotTable {
    backing: GotBacking,
}

/// How a `GotTable` owns (or borrows) its slot array.
enum GotBacking {
    /// Heap-owned boxed array — the default per-module model.
    Heap(Box<[AtomicPtr<u8>; GOT_TABLE_SIZE]>),
    /// Caller-supplied `'static` slab with the link symbol it is exported
    /// under: a slab has no table without its name. See
    /// [`GotTable::with_static_backing`].
    Static {
        slab: &'static [AtomicPtr<u8>; GOT_TABLE_SIZE],
        exported_as: LinkerSymbol,
    },
}

impl GotBacking {
    #[inline]
    fn slots(&self) -> &[AtomicPtr<u8>; GOT_TABLE_SIZE] {
        match self {
            GotBacking::Heap(b) => b,
            GotBacking::Static { slab, .. } => slab,
        }
    }
}

// SAFETY: GotTable contains AtomicPtr which is inherently Send+Sync.
// The raw pointer values stored point to JIT code pages that remain
// valid for the process lifetime (Cranelift leaks code memory on drop).
unsafe impl Send for GotTable {}
unsafe impl Sync for GotTable {}

impl GotTable {
    /// Create a new GOT table with all slots initialized to null.
    pub fn new() -> Self {
        let mut slots = Vec::with_capacity(GOT_TABLE_SIZE);
        for _ in 0..GOT_TABLE_SIZE {
            slots.push(AtomicPtr::new(std::ptr::null_mut()));
        }
        let boxed: Box<[AtomicPtr<u8>; GOT_TABLE_SIZE]> = slots
            .into_boxed_slice()
            .try_into()
            .unwrap_or_else(|_| unreachable!("invariant: vec has GOT_TABLE_SIZE elements"));
        GotTable {
            backing: GotBacking::Heap(boxed),
        }
    }

    /// Construct a `GotTable` over a caller-supplied `'static` slot array
    /// that is exported as the link symbol `exported_as`.
    ///
    /// This is the construction path for a GOT that linked code resolves by
    /// name: the `primitives` module's, and each loaded platform's. The table
    /// answers `exported_as` as its module's GOT symbol
    /// ([`SymbolTable::got_data_symbol`](crate::SymbolTable::got_data_symbol)),
    /// so emitted references and the export agree by construction.
    ///
    /// # Contract — the caller guarantees:
    ///
    /// - **`exported_as` is the slab's export**: the name it wrote in the
    ///   slab's `export_name`, or looked the slab up by. It begins
    ///   `__cranelisp_got_`, the prefix by which the cache linker recognises
    ///   a GOT atom so that an object's own slab never shadows the live one.
    /// - **`'static`**: the slab outlives every `GotTable` built over it (and
    ///   every JIT/linked-code reader of `base_ptr()`). A process-lifetime
    ///   `static` satisfies this trivially.
    /// - **`GOT_TABLE_SIZE` slots**: enforced by the `&'static [_; GOT_TABLE_SIZE]`
    ///   type — the array length is part of the type.
    /// - **Writable**: the slab must live in a writable section (`__DATA`, not
    ///   `__DATA_CONST`). The `(trace …)` GOT copy-swap (`cranelisp_trace_swap_got`)
    ///   `memcpy`s the debug GOT INTO this base — a store that segfaults if the
    ///   backing is read-only. (`AtomicPtr` interior mutability already requires
    ///   the static be non-`const`; this restates the section constraint the
    ///   trace swap depends on, mirroring `define_module_got_data`'s Bug-B note.)
    /// - **Single backing**: at most one live `GotTable` is built over any given
    ///   static slab (the slab IS the module's one GOT — the "one GOT per module,
    ///   base address stable for lifetime" invariant). `cranelisp-primitives`
    ///   builds exactly one, inside `PRIMITIVES_TABLE`'s `LazyLock`.
    pub fn with_static_backing(
        slab: &'static [AtomicPtr<u8>; GOT_TABLE_SIZE],
        exported_as: LinkerSymbol,
    ) -> Self {
        debug_assert!(
            exported_as.as_ref().starts_with(GOT_SYMBOL_PREFIX),
            "a GOT export begins {GOT_SYMBOL_PREFIX}: {exported_as}"
        );
        GotTable {
            backing: GotBacking::Static { slab, exported_as },
        }
    }

    /// The link symbol this table's slab is exported under; `None` for a
    /// heap table, whose symbol is the escape of its module's path.
    pub(crate) fn exported_as(&self) -> Option<&LinkerSymbol> {
        match &self.backing {
            GotBacking::Heap(_) => None,
            GotBacking::Static { exported_as, .. } => Some(exported_as),
        }
    }

    /// Get the base address of the GOT table.
    ///
    /// Returns a raw pointer suitable for use as the `got_base_ptr` constant
    /// in JIT-generated code. The pointer is stable for the lifetime of the
    /// `GotTable` (the boxed array is never reallocated).
    pub fn base_ptr(&self) -> *const u8 {
        self.backing.slots().as_ptr() as *const u8
    }

    /// Atomically write a code pointer to a GOT slot.
    ///
    /// Uses `Release` ordering so that after a flush barrier (thread join
    /// or channel recv), the main thread sees all writes.
    pub fn store_slot(&self, slot: usize, ptr: *const u8) {
        // Always-on: with `allocate_got_slot` fallible, an
        // out-of-bounds slot in-process is a compiler-invariant breach, and the
        // honest posture for that is a located hard-fail, not release
        // UB. The only untrusted index source (cache-deserialised `got_slot`)
        // is validated at the cache-load seam and turned into a cache-stale
        // recompile there — it never reaches here out of range.
        assert!(
            slot < GOT_TABLE_SIZE,
            "invariant: GOT slot {slot} out of range"
        );
        self.backing.slots()[slot].store(ptr as *mut u8, Ordering::Release);
    }

    /// Read a code pointer from a GOT slot.
    ///
    /// Uses `Acquire` ordering to pair with worker `Release` stores.
    pub fn load_slot(&self, slot: usize) -> *const u8 {
        // Always-on — see `store_slot` for the invariant-breach vs
        // release-UB rationale.
        assert!(
            slot < GOT_TABLE_SIZE,
            "invariant: GOT slot {slot} out of range"
        );
        self.backing.slots()[slot].load(Ordering::Acquire) as *const u8
    }
}

impl Default for GotTable {
    fn default() -> Self {
        Self::new()
    }
}

// Clone creates a fresh, empty GOT (matching `#[serde(default)]` semantics).
// GOT slot pointers are runtime state that must NOT be copied across clones —
// two `SymbolTable` clones with "the same" GOT would violate the "one GOT per
// module, base address stable for module lifetime" invariant. Callers that
// need to share a GOT reference should hold a `&SymbolTable` (e.g., via a
// `DashMap` guard) and read `st.got` directly.
impl Clone for GotTable {
    fn clone(&self) -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for GotTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "GotTable {{ base: {:?} }}", self.base_ptr())
    }
}

#[cfg(test)]
mod tests;
