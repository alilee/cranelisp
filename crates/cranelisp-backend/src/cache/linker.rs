//! Mach-O / ELF object loading + per-symbol resolution — the cache submodule's
//! linker.
//!
//! Loads relocatable object files produced by `cranelift-object`, resolves
//! relocations against known symbols (intrinsics, builtins, platform DLLs,
//! GOT base addresses), and maps code into executable memory.
//!
//! This is the **only mmap-holder** in the workspace (cache invariant 1): the
//! `Linker` holds the mmap'd object memory, and per-symbol retention via
//! `Arc<Linker>` (cloned per `Code::Linker`) keeps the code pages alive until
//! the last reference drops. The public surface is `Linker::new` /
//! `Linker::get_symbol` / `Linker::register_symbol` (`get_symbol` returns the
//! typed `Result<*const u8, LinkerError>` per Decision 37); `load_object` is
//! `pub(crate)` and is reached through `cache::load_cached_object`.
//!
//! Primary target: Mach-O aarch64 (macOS ARM). Also supports ELF aarch64 (Linux ARM).
//!
//! GOT architecture: per-module GOT tables are heap-allocated during typecheck.
// Object code references them via `__cranelisp_got_{module}` data symbols.
// Decision 23 (Sprint 58 Wave 2 follow-on): the symbol address IS the GOT
// slab base directly — no extra pointer-cell indirection. In `.o` files the
// symbol is defined as `Linkage::Export` data of at least `GOT_TABLE_SIZE` slots with
// function-address relocations at each slot (`define_module_got_data`); in
// JIT mode the symbol is registered via `JITBuilder::symbol()` with
// `GotTable.base_ptr()`. Either way `global_value(__cranelisp_got_{M})`
// resolves to the slab base, after which one load+offset reaches the slot:
//
//   code:
//     ADRP x5, __cranelisp_got_user@GOTPAGE     // system GOT page for the symbol
//     LDR  x5, [x5, #__cranelisp_got_user@GOTPAGEOFF]  // x5 = slab base
//     LDR  x5, [x5, #slot*8]                    // load fn ptr from slot
//     BLR  x5                                   // call
//
// The first ADRP+LDR pair is the system-GOT (literal pool) layer: in object
// mode the system linker materialises it from `ARM64_RELOC_GOT_LOAD_*`
// relocations against an in-process slot allocated by this `Linker`; in JIT
// mode `global_value` lowers identically and resolves through the same
// system-GOT mechanism backed by the JIT's `lookup_symbol`. Same CLIF, same
// machine-code shape, both modes (Decision 23 byte-identical).
//
// See design/backend/module-caching.md §9 for crate placement rationale.

use std::collections::HashMap;

use cranelisp_types::{CranelispError, ErrorLocation, LinkerSymbol, Span};

use crate::error::LinkerError;

/// Mach-O aarch64 relocation types (from mach-o/arm64/reloc.h).
#[allow(dead_code)]
mod macho_arm64 {
    pub const ARM64_RELOC_UNSIGNED: u8 = 0;
    pub const ARM64_RELOC_SUBTRACTOR: u8 = 1;
    pub const ARM64_RELOC_BRANCH26: u8 = 2;
    pub const ARM64_RELOC_PAGE21: u8 = 3;
    pub const ARM64_RELOC_PAGEOFF12: u8 = 4;
    pub const ARM64_RELOC_GOT_LOAD_PAGE21: u8 = 5;
    pub const ARM64_RELOC_GOT_LOAD_PAGEOFF12: u8 = 6;
}

/// ELF aarch64 relocation type constants.
#[allow(dead_code)]
mod elf_aarch64 {
    pub const R_AARCH64_ABS64: u32 = 257;
    pub const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
    pub const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
    pub const R_AARCH64_CALL26: u32 = 283;
    pub const R_AARCH64_LDST64_ABS_LO12_NC: u32 = 286;
    // ELF GOT-load relocations: the ELF analogue of Mach-O's
    // `ARM64_RELOC_GOT_LOAD_PAGE21` / `ARM64_RELOC_GOT_LOAD_PAGEOFF12`. Cranelift
    // emits these when CLIF references a `Linkage::Import` data symbol (such as
    // `__cranelisp_got_{M}` cross-module GOT-base references, Decision 23) via
    // `global_value`. The load is routed through a GOT indirection slot: the
    // code does ADRP+LDR off the SLOT, then a further LDR off the loaded value.
    // The cache `Linker` resolves these the same way the Mach-O path does — by
    // allocating an in-process slot (`ensure_got_slot`) holding the symbol's
    // address and patching the relocation against the slot, not the symbol.
    pub const R_AARCH64_ADR_GOT_PAGE: u32 = 311;
    pub const R_AARCH64_LD64_GOT_LO12_NC: u32 = 312;
}

/// A minimal linker that loads `.o` files and resolves relocations.
///
/// Symbol addresses are registered externally (from the JIT symbol table)
/// before loading object files. The linker resolves relocations against
/// these known symbols and manages executable memory regions.
pub struct Linker {
    /// Known external symbol addresses (JIT name -> code/data pointer).
    symbols: HashMap<String, usize>,
    /// Defined symbols from loaded .o files (name -> address).
    defined_symbols: HashMap<String, usize>,
    /// Executable memory regions (kept alive for duration of execution).
    code_regions: Vec<ExecutableRegion>,
    /// Data memory regions (kept alive so data symbols remain valid).
    /// Holds constants, string literals, etc. from .o data sections.
    data_regions: Vec<DataRegion>,
    /// Per-symbol GOT slots for `ARM64_RELOC_GOT_LOAD_*` relocations.
    /// Maps a symbol name to the address of an 8-byte slot containing the
    /// symbol's resolved address. The standard system-linker GOT mechanism
    /// for cross-module data references implemented in-process: when
    /// Cranelift emits a GOT_LOAD_PAGE21+PAGEOFF12 pair for an
    /// `Linkage::Import` data symbol (`__cranelisp_got_{M}`), the relocations
    /// resolve against the slot's address — code does ADRP+LDR off the slot
    /// to fetch the symbol value. One slot per symbol that is not bound
    /// locally, reused across loaded `.o` files; a locally bound symbol's
    /// slot is its object's own. Backed by `got_pool` for lifetime.
    got_slots: HashMap<String, usize>,
    /// Backing storage for `got_slots` — each entry is an mmap'd page-sized
    /// region holding one or more 8-byte GOT entries. Kept alive so the slot
    /// addresses in `got_slots` remain valid for the lifetime of the linker.
    got_pool: Vec<memmap2::MmapMut>,
    /// Number of slots currently used in the most-recently-allocated page in
    /// `got_pool` (each slot is 8 bytes; a 4096-byte page holds 512 slots).
    got_pool_used: usize,
}

/// An mmap'd region that holds executable code.
struct ExecutableRegion {
    #[allow(dead_code)]
    mmap: memmap2::MmapMut,
    #[allow(dead_code)]
    base: usize,
    #[allow(dead_code)]
    size: usize,
}

/// An mmap'd region that holds one data section of a loaded object.
struct DataRegion {
    mmap: memmap2::MmapMut,
    #[allow(dead_code)]
    base: usize,
    #[allow(dead_code)]
    size: usize,
    /// The section this region copies, in the object that was loading when
    /// the region was mapped.
    section: object::SectionIndex,
    /// The `(offset, size)` of each `__cranelisp_got_` atom in the section:
    /// zeroed at load, and never relocated.
    got_ranges: Vec<(usize, usize)>,
}

/// The symbols one loaded object binds locally, by name. A locally bound
/// symbol is visible only inside its object, so two objects may each define
/// one under the same name; each object's are kept here, never in the map
/// the linker shares.
#[derive(Debug, Default)]
pub(crate) struct ObjectSymbols(HashMap<String, usize>);

impl ObjectSymbols {
    /// The address this object binds `name` to locally.
    pub(crate) fn get(&self, name: &str) -> Option<*const u8> {
        self.0.get(name).map(|&addr| addr as *const u8)
    }
}

impl Linker {
    /// Create a new linker.
    pub fn new() -> Result<Self, CranelispError> {
        Ok(Linker {
            symbols: HashMap::new(),
            defined_symbols: HashMap::new(),
            code_regions: Vec::new(),
            data_regions: Vec::new(),
            got_slots: HashMap::new(),
            got_pool: Vec::new(),
            got_pool_used: 0,
        })
    }

    /// Look up (or allocate) the in-process GOT slot for `target_name` and
    /// return the slot's address. A new slot is initialised with
    /// `symbol_addr`; later calls for the same symbol return the same slot.
    /// A symbol the loading object binds locally takes its slot from
    /// `local_slots`, that object's own map, since another object may bind
    /// the same name (compile-to-module §7.1); every other symbol shares one
    /// slot across the linker.
    ///
    /// Used by `ARM64_RELOC_GOT_LOAD_*` relocation handling: the relocation
    /// patches code to ADRP+LDR the slot address (not the symbol address);
    /// the LDR pulls the symbol value out of the slot at run time. This is
    /// the standard system-linker GOT mechanism reproduced in-process.
    fn ensure_got_slot(
        &mut self,
        target_name: &str,
        symbol_addr: usize,
        local_slots: Option<&mut HashMap<String, usize>>,
    ) -> Result<usize, CranelispError> {
        let cached = match &local_slots {
            Some(slots) => slots.get(target_name),
            None => self.got_slots.get(target_name),
        };
        if let Some(&addr) = cached {
            return Ok(addr);
        }
        let slot_addr = self.allocate_got_slot(symbol_addr)?;
        local_slots
            .unwrap_or(&mut self.got_slots)
            .insert(target_name.to_string(), slot_addr);
        Ok(slot_addr)
    }

    /// A fresh 8-byte GOT slot holding `symbol_addr`.
    fn allocate_got_slot(&mut self, symbol_addr: usize) -> Result<usize, CranelispError> {
        // Allocate a fresh page for slots if the current page is full or none
        // exists. 4096 bytes / 8 bytes per slot = 512 slots per page; far more
        // than the per-process module count.
        const PAGE_SIZE: usize = 4096;
        const SLOT_SIZE: usize = 8;
        const SLOTS_PER_PAGE: usize = PAGE_SIZE / SLOT_SIZE;

        if self.got_pool.is_empty() || self.got_pool_used >= SLOTS_PER_PAGE {
            let page = memmap2::MmapMut::map_anon(PAGE_SIZE).map_err(|e| {
                CranelispError::CodegenError {
                    message: format!("failed to mmap GOT slot page: {e}"),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                }
            })?;
            self.got_pool.push(page);
            self.got_pool_used = 0;
        }

        let page = self
            .got_pool
            .last_mut()
            .expect("got_pool just pushed a page");
        let slot_byte_offset = self.got_pool_used * SLOT_SIZE;
        let slot_addr = page.as_ptr() as usize + slot_byte_offset;
        page[slot_byte_offset..slot_byte_offset + SLOT_SIZE]
            .copy_from_slice(&(symbol_addr as u64).to_le_bytes());
        self.got_pool_used += 1;
        Ok(slot_addr)
    }

    /// Register a known external symbol (intrinsic, builtin, platform function, GOT base).
    pub fn register_symbol(&mut self, name: &str, addr: *const u8) {
        self.symbols.insert(name.to_string(), addr as usize);
    }

    /// Get a defined symbol's address (from a loaded .o file or registered externals).
    ///
    /// Per Decisions 36 + 37: bare-name lookup; returns a typed `LinkerError`
    /// (not a bare `Option`) when the symbol is absent. This makes the
    /// pre-S58 silent-NULL regression net visible at the type level — callers
    /// match on `LinkerError::SymbolNotFound` rather than seeing `None` and
    /// silently substituting a 0 pointer.
    pub fn get_symbol(&self, name: &str) -> Result<*const u8, LinkerError> {
        self.defined_symbols
            .get(name)
            .or_else(|| self.symbols.get(name))
            .map(|&addr| addr as *const u8)
            .ok_or_else(|| LinkerError::SymbolNotFound {
                name: LinkerSymbol::from(name),
            })
    }

    /// Load an object file: parse sections, copy code to executable memory,
    /// resolve relocations, and register defined symbols. Returns the symbols
    /// the object binds locally; every other defined text symbol joins the
    /// map the linker shares.
    ///
    /// `pub(crate)`: the public cache-hit entry is `cache::load_cached_object`.
    pub(crate) fn load_object(
        &mut self,
        module_name: &str,
        bytes: &[u8],
    ) -> Result<ObjectSymbols, CranelispError> {
        use object::{Object, ObjectSection, ObjectSymbol, RelocationFlags, SymbolKind};

        let obj = object::File::parse(bytes).map_err(|e| CranelispError::CodegenError {
            message: format!("failed to parse object file: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;
        // Mach-O prepends `_` to every symbol; ELF/COFF do not. Strip only on
        // Mach-O (see `canonical_symbol_name`).
        let obj_format = obj.format();

        // Find the .text section (Mach-O uses "__text" in "__TEXT" segment)
        let text_section = obj
            .section_by_name("__text")
            .or_else(|| obj.section_by_name(".text"))
            .ok_or_else(|| CranelispError::CodegenError {
                message: "object file has no text section".to_string(),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            })?;
        let text_data = text_section
            .data()
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to read text section: {e}"),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            })?;
        let text_size = text_data.len();

        if text_size == 0 {
            return Ok(ObjectSymbols::default());
        }

        // Allocate RW memory, copy code
        let mut mmap =
            memmap2::MmapMut::map_anon(text_size).map_err(|e| CranelispError::CodegenError {
                message: format!("failed to mmap code region: {e}"),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            })?;
        mmap[..text_size].copy_from_slice(text_data);
        let base_addr = mmap.as_ptr() as usize;

        // Load data sections (.Ldata* symbols live here — string constants, etc.).
        // These must be loaded before relocation resolution so text-section
        // relocations that reference data symbols can be resolved.
        let mut local_symbols: HashMap<String, usize> = HashMap::new();
        let first_data_region = self.data_regions.len();
        self.load_data_sections(&obj, &mut local_symbols)?;

        // Collect defined text symbols. sym.address() is a virtual address in the
        // object file; subtract the text section's own VA to get an offset into
        // our mmap'd copy.
        let text_section_index = text_section.index();
        let text_section_addr = text_section.address();
        for sym in obj.symbols() {
            if sym.kind() != SymbolKind::Text {
                continue;
            }
            if sym.section_index() != Some(text_section_index) {
                continue;
            }
            if let Ok(name) = sym.name()
                && !name.is_empty()
            {
                // Canonicalise to the host JIT name (Mach-O strips its `_`
                // prefix; ELF/COFF names are already canonical).
                let clean_name = canonical_symbol_name(obj_format, name);
                let offset_in_text = (sym.address() - text_section_addr) as usize;
                let addr = base_addr + offset_in_text;
                // A locally bound symbol, a reserved target label or an
                // anonymous `.Lfn*`, goes into this object's own map: another
                // object may bind the same name (compile-to-module §7.1).
                if sym.is_local() || clean_name.starts_with(".L") {
                    local_symbols.insert(clean_name.to_string(), addr);
                } else {
                    self.defined_symbols.insert(clean_name.to_string(), addr);
                }
                if !clean_name.starts_with(".L") {
                    // FIXME 0099 — emit a `LinkerWrite` GOT event for each
                    // user-defined text symbol resolved from the cached .o.
                    // The slot index is NOT known to the linker (the
                    // per-module GOT slot lives on the int-side
                    // `SymbolTable.got()`); the consumer correlates by
                    // `(module, symbol)`. The publication is for trace
                    // purposes only; the actual `got().store_slot` call still
                    // happens on the int side after `load_object` returns
                    // (Wave 3b-2 will move/duplicate that write).
                    crate::got_observer::emit(
                        crate::got_observer::GotEventTag::LinkerWrite,
                        &crate::got_observer::GotEvent {
                            module: cranelisp_types::ModuleFullPath::from(module_name),
                            symbol: cranelisp_types::Symbol::from(clean_name),
                            // Slot index is not visible at the linker
                            // boundary; consumer correlates by name. `0` is
                            // a placeholder, not a slot.
                            slot: 0,
                            ptr: addr as *const u8,
                            provenance: crate::got_observer::GotProvenance::Linker {
                                linker_addr: (self as *const Linker) as usize,
                            },
                        },
                    );
                }
            }
        }

        // A wrapper a `wrappers` buffer points at is a local text symbol, so
        // data relocations follow the text symbols' registration.
        self.relocate_data_sections(&obj, first_data_region, &local_symbols)?;

        // Resolve relocations. A locally bound target's GOT slot is this
        // object's, as its address is.
        let mut local_got_slots: HashMap<String, usize> = HashMap::new();
        for (offset, reloc) in text_section.relocations() {
            let target_name = relocation_target_name(&obj, &reloc)?;
            let raw_target_addr = self.resolve_target(&local_symbols, &target_name)?;
            let is_local = local_symbols.contains_key(&target_name);

            let patch_addr = base_addr + offset as usize;
            let addend = reloc.addend();

            // ARM64_RELOC_GOT_LOAD_* relocations: Cranelift emits these for
            // `Linkage::Import` data symbols accessed via `global_value`
            // (the `__cranelisp_got_{M}` cross-module GOT-base references
            // under Decision 23). The standard system-linker GOT mechanism
            // routes the load through an indirection slot: the code does
            // ADRP+LDR off the SLOT, then LDR off the loaded value. Allocate
            // an in-process slot containing the symbol's address and resolve
            // the relocation against the slot's address (not the symbol's
            // address). See `ensure_got_slot` for slot lifetime management.
            let target_addr = match reloc.flags() {
                RelocationFlags::MachO { r_type, .. }
                    if r_type == macho_arm64::ARM64_RELOC_GOT_LOAD_PAGE21
                        || r_type == macho_arm64::ARM64_RELOC_GOT_LOAD_PAGEOFF12 =>
                {
                    self.ensure_got_slot(
                        &target_name,
                        raw_target_addr,
                        is_local.then_some(&mut local_got_slots),
                    )?
                }
                // ELF GOT-load relocations (the analogue of the Mach-O arm
                // above): resolve against an in-process indirection slot so the
                // code's ADRP+LDR loads the slot holding the symbol's address.
                RelocationFlags::Elf { r_type }
                    if r_type == elf_aarch64::R_AARCH64_ADR_GOT_PAGE
                        || r_type == elf_aarch64::R_AARCH64_LD64_GOT_LO12_NC =>
                {
                    self.ensure_got_slot(
                        &target_name,
                        raw_target_addr,
                        is_local.then_some(&mut local_got_slots),
                    )?
                }
                _ => raw_target_addr,
            };

            match reloc.flags() {
                RelocationFlags::MachO {
                    r_type,
                    r_pcrel: _,
                    r_length,
                } => {
                    apply_macho_arm64_reloc(
                        &mut mmap,
                        offset as usize,
                        patch_addr,
                        target_addr,
                        addend,
                        r_type,
                        r_length,
                        &target_name,
                    )?;
                }
                RelocationFlags::Elf { r_type } => {
                    apply_elf_aarch64_reloc(
                        &mut mmap,
                        offset as usize,
                        patch_addr,
                        target_addr,
                        addend,
                        r_type,
                        &target_name,
                    )?;
                }
                flags => {
                    return Err(CranelispError::CodegenError {
                        message: format!(
                            "unsupported relocation flags {flags:?} for '{target_name}'"
                        ),
                        location: ErrorLocation::from_span(Span::SYNTHETIC),
                    });
                }
            }
        }

        // Mark memory executable via mprotect
        #[cfg(unix)]
        {
            let ptr = mmap.as_ptr() as *mut libc::c_void;
            let ret = unsafe { libc::mprotect(ptr, text_size, libc::PROT_READ | libc::PROT_EXEC) };
            if ret != 0 {
                return Err(CranelispError::CodegenError {
                    message: format!("mprotect failed: {}", std::io::Error::last_os_error()),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
        }

        self.code_regions.push(ExecutableRegion {
            mmap,
            base: base_addr,
            size: text_size,
        });

        Ok(ObjectSymbols(local_symbols))
    }

    /// Load data sections from an object file and register their symbols.
    ///
    /// Cranelift's ObjectModule emits string constants and other data into
    /// data sections (__data, __const on Mach-O; .data, .rodata on ELF).
    /// These are referenced by `.Ldata*` symbols from the text section.
    /// Without loading these, text relocations to data symbols fail.
    fn load_data_sections(
        &mut self,
        obj: &object::File<'_>,
        local_symbols: &mut HashMap<String, usize>,
    ) -> Result<(), CranelispError> {
        use object::{Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind};

        // Collect all data sections (read-only and read-write).
        let data_sections: Vec<_> = obj
            .sections()
            .filter(|s| matches!(s.kind(), SectionKind::Data | SectionKind::ReadOnlyData))
            .collect();

        for section in &data_sections {
            let section_data = section.data().map_err(|e| CranelispError::CodegenError {
                message: format!("failed to read data section: {e}"),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            })?;
            if section_data.is_empty() {
                continue;
            }

            // Allocate RW memory for this data section.
            let mut data_mmap = memmap2::MmapMut::map_anon(section_data.len()).map_err(|e| {
                CranelispError::CodegenError {
                    message: format!("failed to mmap data region: {e}"),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                }
            })?;
            data_mmap[..section_data.len()].copy_from_slice(section_data);
            let data_base = data_mmap.as_ptr() as usize;
            let section_addr = section.address();
            let section_index = section.index();

            // Register symbols from this data section.
            //
            // Sprint 60 Wave 2 Step A.3 (single-GOT convergence): data symbols
            // whose name matches `__cranelisp_got_{M}` are NOT registered as
            // defined symbols here. The `.o` file continues to emit them as
            // `Linkage::Export` data (for `--link` mode where the system
            // linker consumes them), but at in-process Cache-Linker load time
            // the authoritative GOT slab base is the one on
            // `SymbolTable[M].got`, pre-registered into `self.symbols` by the
            // session (see `src/worker.rs::load_cached_module_via_linker`
            // around line 3135). If we registered the `.o`'s own data-section
            // address here, `self.defined_symbols` would shadow `self.symbols`
            // (the resolution chain prefers `defined_symbols`), and loaded
            // code would read its function-pointer slots from an un-relocated
            // data region (zero bytes where addresses should be) rather than
            // from the SymbolTable GOT that the fresh-JIT path populates.
            // That dual-GOT breach is the Decision-23 convergence violation
            // reproduced by `tests/sprint60_reduction.rs`. Skipping the
            // registration funnels every GOT_LOAD resolution for
            // `__cranelisp_got_{M}` through `self.symbols` → the one and only
            // GOT slab the REPL can update (Decision 31 Scenario 2).
            //
            // Sprint 60 Wave 2 Step A.3 (defense-in-depth): record the byte
            // range of any `__cranelisp_got_{M}` symbol in this section so we
            // can zero it after registration. Per user ruling 2026-04-21: the
            // `.o`'s data-section GOT is consumed only by `--link` mode's
            // system linker; at in-process load time it's unused. Zeroing
            // ensures any accidental read (e.g., if a future relocation path
            // slipped past our filter) traps loudly on a NULL indirect call
            // rather than work-by-accident against stale pointer values.
            let mut got_ranges_to_zero: Vec<(usize, usize)> = Vec::new();
            for sym in obj.symbols() {
                if sym.kind() != SymbolKind::Data {
                    continue;
                }
                if sym.section_index() != Some(section_index) {
                    continue;
                }
                if let Ok(name) = sym.name()
                    && !name.is_empty()
                {
                    let clean_name = canonical_symbol_name(obj.format(), name);
                    let offset = (sym.address() - section_addr) as usize;
                    let addr = data_base + offset;
                    if clean_name.starts_with(".L") {
                        local_symbols.insert(clean_name.to_string(), addr);
                    } else if clean_name.starts_with("__cranelisp_got_") {
                        // Single-GOT convergence: see comment above. The `.o`
                        // exports this data symbol for `--link` compat, but at
                        // in-process load time we rely on `self.symbols` (the
                        // SymbolTable GOT) being the sole resolver.
                        let size = data_symbol_size(obj, section, &sym)?;
                        if size > 0 {
                            got_ranges_to_zero.push((offset, size));
                        }
                        continue;
                    } else {
                        self.defined_symbols.insert(clean_name.to_string(), addr);
                    }
                }
            }

            // Defense-in-depth per user ruling 2026-04-21: the .o's
            // data-section GOT is consumed only by `--link` mode's system
            // linker; at in-process load time it's unused. Zeroing ensures
            // any accidental read traps loudly. Must run BEFORE pushing the
            // DataRegion so the mmap is still accessible through `data_mmap`.
            for (offset, size) in &got_ranges_to_zero {
                // SAFETY: `data_mmap` is a freshly mmap'd, still-mutable
                // MmapMut we own exclusively; `offset + size` is within
                // `section_data.len()` because it came from the section's
                // own symbol table.
                unsafe {
                    std::ptr::write_bytes(data_mmap.as_mut_ptr().add(*offset), 0, *size);
                }
                debug_assert!(
                    data_mmap[*offset..*offset + *size].iter().all(|&b| b == 0),
                    "defense-in-depth zeroing of __cranelisp_got_ bytes \
                     at offset {offset} (size {size}) failed"
                );
            }

            self.data_regions.push(DataRegion {
                mmap: data_mmap,
                base: data_base,
                size: section_data.len(),
                section: section_index,
                got_ranges: got_ranges_to_zero,
            });
        }

        Ok(())
    }

    /// Apply the absolute relocations of each data section this object
    /// mapped from `self.data_regions[first_region..]`, resolving targets
    /// through the text loop's chain. A relocation inside a
    /// `__cranelisp_got_` atom is skipped: at cache hit the GOT is the
    /// `SymbolTable`'s slab, and the atom stays zero.
    fn relocate_data_sections(
        &mut self,
        obj: &object::File<'_>,
        first_region: usize,
        local_symbols: &HashMap<String, usize>,
    ) -> Result<(), CranelispError> {
        use object::{Object, ObjectSection};
        for region_index in first_region..self.data_regions.len() {
            let section_index = self.data_regions[region_index].section;
            let section = obj
                .section_by_index(section_index)
                .map_err(|e| codegen_error(format!("bad data section: {e}")))?;
            let section_name = section.name().unwrap_or("<unnamed>");
            for (offset, reloc) in section.relocations() {
                let offset = offset as usize;
                let region = &self.data_regions[region_index];
                if region
                    .got_ranges
                    .iter()
                    .any(|&(start, size)| (start..start + size).contains(&offset))
                {
                    continue;
                }
                let target_name = relocation_target_name(obj, &reloc)?;
                let target_addr = self.resolve_target(local_symbols, &target_name)?;
                let region = &mut self.data_regions[region_index];
                apply_data_reloc(
                    &mut region.mmap,
                    offset,
                    target_addr,
                    reloc.addend(),
                    reloc.flags(),
                    section_name,
                    &target_name,
                )?;
            }
        }
        Ok(())
    }

    /// A relocation target's address: the object's local symbols, then its
    /// defined symbols, then the registered symbols.
    fn resolve_target(
        &self,
        local_symbols: &HashMap<String, usize>,
        target_name: &str,
    ) -> Result<usize, CranelispError> {
        local_symbols
            .get(target_name)
            .or_else(|| self.defined_symbols.get(target_name))
            .or_else(|| self.symbols.get(target_name))
            .copied()
            .ok_or_else(|| codegen_error(format!("unresolved symbol: {target_name}")))
    }
}

/// The byte length of a data symbol defined in `section`, by the parsed
/// object's format. ELF records each symbol's size. Mach-O records none
/// (`object` reports 0), so the atom runs to the section's next symbol
/// address above its own, or to the section's end when it is the last.
fn data_symbol_size(
    obj: &object::File<'_>,
    section: &object::Section<'_, '_>,
    sym: &object::Symbol<'_, '_>,
) -> Result<usize, CranelispError> {
    use object::{BinaryFormat, Object, ObjectSection, ObjectSymbol};
    match obj.format() {
        BinaryFormat::Elf => Ok(sym.size() as usize),
        BinaryFormat::MachO => {
            let end = obj
                .symbols()
                .filter(|s| s.section_index() == Some(section.index()))
                .map(|s| s.address())
                .filter(|&address| address > sym.address())
                .min()
                .unwrap_or(section.address() + section.size());
            Ok((end - sym.address()) as usize)
        }
        format => Err(codegen_error(format!(
            "no data symbol extent for a {format:?} object"
        ))),
    }
}

/// The canonical name of the symbol a relocation targets.
fn relocation_target_name(
    obj: &object::File<'_>,
    reloc: &object::Relocation,
) -> Result<String, CranelispError> {
    use object::{Object, ObjectSymbol, RelocationTarget};
    let RelocationTarget::Symbol(sym_idx) = reloc.target() else {
        return Err(codegen_error("unsupported relocation target".to_string()));
    };
    let sym = obj
        .symbol_by_index(sym_idx)
        .map_err(|e| codegen_error(format!("bad relocation symbol: {e}")))?;
    let raw_name = sym
        .name()
        .map_err(|e| codegen_error(format!("bad symbol name: {e}")))?;
    Ok(canonical_symbol_name(obj.format(), raw_name).to_string())
}

/// Apply one data-section relocation. Only an absolute 64-bit address
/// (`R_AARCH64_ABS64`, `ARM64_RELOC_UNSIGNED` of length 3) is admitted; any
/// other kind is an error naming where it sits, never skipped.
fn apply_data_reloc(
    mmap: &mut memmap2::MmapMut,
    offset: usize,
    target_addr: usize,
    addend: i64,
    flags: object::RelocationFlags,
    section_name: &str,
    target_name: &str,
) -> Result<(), CranelispError> {
    use object::RelocationFlags;
    // An absolute relocation ignores the patch address.
    let patch_addr = 0;
    match flags {
        RelocationFlags::Elf {
            r_type: elf_aarch64::R_AARCH64_ABS64,
        } => apply_elf_aarch64_reloc(
            mmap,
            offset,
            patch_addr,
            target_addr,
            addend,
            elf_aarch64::R_AARCH64_ABS64,
            target_name,
        ),
        RelocationFlags::MachO {
            r_type: macho_arm64::ARM64_RELOC_UNSIGNED,
            r_length: 3,
            ..
        } => apply_macho_arm64_reloc(
            mmap,
            offset,
            patch_addr,
            target_addr,
            addend,
            macho_arm64::ARM64_RELOC_UNSIGNED,
            3,
            target_name,
        ),
        flags => Err(codegen_error(format!(
            "unsupported relocation {flags:?} at offset {offset} of data section \
             '{section_name}' against '{target_name}'"
        ))),
    }
}

fn codegen_error(message: String) -> CranelispError {
    CranelispError::CodegenError {
        message,
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// Canonicalise an object-file symbol name to its host JIT-namespace name.
///
/// Mach-O prepends a leading `_` to every symbol at assembly time; ELF and COFF
/// do not. The cache `Linker` keys its symbol tables on the bare (un-prefixed)
/// JIT name registered by int (e.g. `__cranelisp_got_primitives`), so a Mach-O
/// object's symbol must have its single leading `_` stripped before lookup,
/// while an ELF object's symbol is already canonical and MUST NOT be stripped
/// (stripping `__cranelisp_got_primitives` → `_cranelisp_got_primitives` is the
/// macOS→Linux portability bug this guards against).
///
/// Conditioned on the parsed object's own `BinaryFormat` (not a host `cfg!`)
/// so it stays correct for any object the linker is handed, cross-target or not.
fn canonical_symbol_name(format: object::BinaryFormat, name: &str) -> &str {
    match format {
        object::BinaryFormat::MachO => name.strip_prefix('_').unwrap_or(name),
        _ => name,
    }
}

/// Apply a Mach-O aarch64 relocation.
#[allow(clippy::too_many_arguments)]
fn apply_macho_arm64_reloc(
    mmap: &mut memmap2::MmapMut,
    offset: usize,
    patch_addr: usize,
    target_addr: usize,
    addend: i64,
    r_type: u8,
    r_length: u8,
    target_name: &str,
) -> Result<(), CranelispError> {
    match r_type {
        // ARM64_RELOC_BRANCH26: B/BL branch (26-bit offset, 4-byte aligned)
        //
        // Range limit: BL has ±128MB range on aarch64 (26-bit signed offset * 4).
        // If loaded .o code is far from runtime intrinsics or platform DLL functions,
        // this relocation will fail. The diagnostic below catches this with a clear
        // message.
        //
        // Fallback plan (if this ever triggers): Replace direct BL calls to external
        // functions with ADRP+LDR+BLR via literal pool entries (Export data), the
        // same pattern used for GOT base addresses. This requires changes to
        // compile_all_functions to emit indirect calls for intrinsics instead of
        // declaring them as Linkage::Import.
        macho_arm64::ARM64_RELOC_BRANCH26 => {
            let rel_offset = (target_addr as i64 + addend - patch_addr as i64) >> 2;

            // Diagnostic assertion: check ±128MB range (2^25 instructions = 2^27 bytes)
            const BL_MAX_RANGE: i64 = 1 << 25; // ±128MB in instruction units
            if !(-BL_MAX_RANGE..BL_MAX_RANGE).contains(&rel_offset) {
                return Err(CranelispError::CodegenError {
                    message: format!(
                        "BRANCH26 (BL) target '{target_name}' out of ±128MB range: \
                         offset={rel_offset} instructions ({} bytes). \
                         This means loaded .o code is too far from the target function. \
                         Fix: emit ADRP+LDR+BLR (indirect call via literal pool entry) \
                         instead of BL for external function calls.",
                        rel_offset * 4
                    ),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
            let existing = u32::from_le_bytes(mmap[offset..offset + 4].try_into().unwrap());
            let patched = (existing & 0xFC00_0000) | ((rel_offset as u32) & 0x03FF_FFFF);
            mmap[offset..offset + 4].copy_from_slice(&patched.to_le_bytes());
        }
        // ARM64_RELOC_PAGE21 / ARM64_RELOC_GOT_LOAD_PAGE21: ADRP (21-bit page offset)
        macho_arm64::ARM64_RELOC_PAGE21 | macho_arm64::ARM64_RELOC_GOT_LOAD_PAGE21 => {
            let target_page = ((target_addr as i64 + addend) >> 12) << 12;
            let patch_page = (patch_addr as i64 >> 12) << 12;
            let page_offset = ((target_page - patch_page) >> 12) as i32;

            let existing = u32::from_le_bytes(mmap[offset..offset + 4].try_into().unwrap());
            let immlo = ((page_offset as u32) & 0x3) << 29;
            let immhi = (((page_offset as u32) >> 2) & 0x7FFFF) << 5;
            let patched = (existing & 0x9F00_001F) | immhi | immlo;
            mmap[offset..offset + 4].copy_from_slice(&patched.to_le_bytes());
        }
        // ARM64_RELOC_PAGEOFF12 / ARM64_RELOC_GOT_LOAD_PAGEOFF12: page offset (12-bit)
        macho_arm64::ARM64_RELOC_PAGEOFF12 | macho_arm64::ARM64_RELOC_GOT_LOAD_PAGEOFF12 => {
            let page_off = ((target_addr as i64 + addend) & 0xFFF) as u32;
            let existing = u32::from_le_bytes(mmap[offset..offset + 4].try_into().unwrap());
            // Detect instruction type to determine scaling
            let opc = (existing >> 22) & 0x3FF;
            let shift = if opc & 0x3E0 == 0x3E0 {
                // LDR/STR 64-bit: scale by 8
                3
            } else if opc & 0x3E0 == 0x2E0 {
                // LDR/STR 32-bit: scale by 4
                2
            } else {
                // ADD: no scaling
                0
            };
            let imm12 = (page_off >> shift) & 0xFFF;
            let patched = (existing & 0xFFC0_03FF) | (imm12 << 10);
            mmap[offset..offset + 4].copy_from_slice(&patched.to_le_bytes());
        }
        // ARM64_RELOC_UNSIGNED: absolute pointer
        macho_arm64::ARM64_RELOC_UNSIGNED if r_length == 3 => {
            let abs_val = (target_addr as i64 + addend) as u64;
            mmap[offset..offset + 8].copy_from_slice(&abs_val.to_le_bytes());
        }
        _ => {
            return Err(CranelispError::CodegenError {
                message: format!(
                    "unsupported Mach-O ARM64 relocation type {r_type} for '{target_name}'"
                ),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            });
        }
    }
    Ok(())
}

/// Apply an ELF aarch64 relocation (for Linux targets).
fn apply_elf_aarch64_reloc(
    mmap: &mut memmap2::MmapMut,
    offset: usize,
    patch_addr: usize,
    target_addr: usize,
    addend: i64,
    r_type: u32,
    target_name: &str,
) -> Result<(), CranelispError> {
    match r_type {
        // R_AARCH64_CALL26: same ±128MB range limit as Mach-O BRANCH26.
        // See apply_macho_arm64_reloc for the diagnostic rationale.
        elf_aarch64::R_AARCH64_CALL26 => {
            let rel_offset = (target_addr as i64 + addend - patch_addr as i64) >> 2;
            const BL_MAX_RANGE: i64 = 1 << 25;
            if !(-BL_MAX_RANGE..BL_MAX_RANGE).contains(&rel_offset) {
                return Err(CranelispError::CodegenError {
                    message: format!(
                        "CALL26 (BL) target '{target_name}' out of ±128MB range: \
                         offset={rel_offset} instructions ({} bytes). \
                         Fix: emit ADRP+LDR+BLR for external function calls.",
                        rel_offset * 4
                    ),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
            let existing = u32::from_le_bytes(mmap[offset..offset + 4].try_into().unwrap());
            let patched = (existing & 0xFC00_0000) | ((rel_offset as u32) & 0x03FF_FFFF);
            mmap[offset..offset + 4].copy_from_slice(&patched.to_le_bytes());
        }
        // R_AARCH64_ADR_GOT_PAGE (GOT-slot variant): identical ADRP page math —
        // `target_addr` is the GOT slot address (resolved via `ensure_got_slot`
        // at the call site), so the page computation is the same as the plain
        // PREL form.
        elf_aarch64::R_AARCH64_ADR_PREL_PG_HI21 | elf_aarch64::R_AARCH64_ADR_GOT_PAGE => {
            let target_page = ((target_addr as i64 + addend) >> 12) << 12;
            let patch_page = (patch_addr as i64 >> 12) << 12;
            let page_offset = ((target_page - patch_page) >> 12) as i32;

            let existing = u32::from_le_bytes(mmap[offset..offset + 4].try_into().unwrap());
            let immlo = ((page_offset as u32) & 0x3) << 29;
            let immhi = (((page_offset as u32) >> 2) & 0x7FFFF) << 5;
            let patched = (existing & 0x9F00_001F) | immhi | immlo;
            mmap[offset..offset + 4].copy_from_slice(&patched.to_le_bytes());
        }
        elf_aarch64::R_AARCH64_ADD_ABS_LO12_NC => {
            let page_off = ((target_addr as i64 + addend) & 0xFFF) as u32;
            let existing = u32::from_le_bytes(mmap[offset..offset + 4].try_into().unwrap());
            let patched = (existing & 0xFFC0_03FF) | ((page_off & 0xFFF) << 10);
            mmap[offset..offset + 4].copy_from_slice(&patched.to_le_bytes());
        }
        // R_AARCH64_LD64_GOT_LO12_NC (GOT-slot variant): identical 64-bit LDR
        // low-12 math — `target_addr` is the GOT slot address, loaded with a
        // scale-by-8 LDR, same encoding as the plain ABS LO12 form.
        elf_aarch64::R_AARCH64_LDST64_ABS_LO12_NC | elf_aarch64::R_AARCH64_LD64_GOT_LO12_NC => {
            let page_off = ((target_addr as i64 + addend) & 0xFFF) as u32;
            let existing = u32::from_le_bytes(mmap[offset..offset + 4].try_into().unwrap());
            let imm12 = (page_off >> 3) & 0xFFF;
            let patched = (existing & 0xFFC0_03FF) | (imm12 << 10);
            mmap[offset..offset + 4].copy_from_slice(&patched.to_le_bytes());
        }
        elf_aarch64::R_AARCH64_ABS64 => {
            let abs_val = (target_addr as i64 + addend) as u64;
            mmap[offset..offset + 8].copy_from_slice(&abs_val.to_le_bytes());
        }
        _ => {
            return Err(CranelispError::CodegenError {
                message: format!(
                    "unsupported ELF aarch64 relocation type {r_type} for '{target_name}'"
                ),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
