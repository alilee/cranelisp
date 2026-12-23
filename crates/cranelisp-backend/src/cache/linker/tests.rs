use super::*;

// spec: design/backend/module-caching.md §9 — linker symbol registration and lookup
#[test]
fn test_linker_register_and_lookup() {
    let mut linker = Linker::new().unwrap();
    let addr = 0x1234usize as *const u8;
    linker.register_symbol("runtime/alloc", addr);
    assert_eq!(linker.get_symbol("runtime/alloc").ok(), Some(addr));
}

// spec: design/backend/module-caching.md §9 — linker returns LinkerError::SymbolNotFound
//       for unknown symbols (Decision 37; typed-error contract).
#[test]
fn test_linker_unknown_symbol() {
    let linker = Linker::new().unwrap();
    let result = linker.get_symbol("nonexistent");
    assert!(matches!(result, Err(LinkerError::SymbolNotFound { .. })));
}

// spec: design/backend/module-caching.md §9 — linker creation succeeds
#[test]
fn test_linker_new() {
    let linker = Linker::new().unwrap();
    assert!(linker.symbols.is_empty());
}

// spec: design/arch/AGENTS.md Decision 23 — Sprint 58 Wave 2 regression
// guard. Cranelift emits `ARM64_RELOC_GOT_LOAD_PAGE21` /
// `ARM64_RELOC_GOT_LOAD_PAGEOFF12` relocations when CLIF references an
// `Linkage::Import` data symbol (such as `__cranelisp_got_{M}` for cross-
// module GOT-base references) via `global_value`. The cache `Linker` MUST
// resolve these by allocating an in-process slot containing the
// registered symbol's address and patching the relocations to point at
// the slot (not the symbol). This test synthesizes an .o with such a
// reference, loads it via the linker, and asserts the slot contains the
// registered symbol's address.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn linker_resolves_arm64_got_load_relocations() {
    use cranelift::codegen::Context;
    use cranelift::codegen::ir::{Function, UserFuncName, types};
    use cranelift::prelude::{
        AbiParam, FunctionBuilder, FunctionBuilderContext, InstBuilder, Signature,
    };
    use cranelift_module::{Linkage, Module};
    use cranelift_object::{ObjectBuilder, ObjectModule};

    // Build an aarch64 PIC ISA — same as the cache build path.
    let isa = crate::cache::object::build_isa(true).unwrap();
    let call_conv = isa.default_call_conv();
    let builder = ObjectBuilder::new(
        isa,
        "got_load_reloc_test",
        cranelift_module::default_libcall_names(),
    )
    .unwrap();
    let mut module = ObjectModule::new(builder);

    // Declare an Import data symbol — the canonical case that triggers
    // GOT_LOAD relocations on aarch64 macOS.
    let import_data = module
        .declare_data("__cranelisp_got_imported", Linkage::Import, false, false)
        .unwrap();

    // Declare a function `get_got_base` that returns the address of the
    // import data symbol (mirroring how compile_to_module's
    // `emit_got_indirect_call_via_data_id` emits the slab base — the
    // symbol address IS the slab base, no extra pointer-cell deref).
    let mut sig = Signature::new(call_conv);
    sig.returns.push(AbiParam::new(types::I64));
    let func_id = module
        .declare_function("get_got_base", Linkage::Export, &sig)
        .unwrap();

    let mut func = Function::with_name_signature(UserFuncName::user(0, 0), sig.clone());
    let mut fbc = FunctionBuilderContext::new();
    {
        let import_gv = module.declare_data_in_func(import_data, &mut func);
        let mut fb = FunctionBuilder::new(&mut func, &mut fbc);
        let entry = fb.create_block();
        fb.switch_to_block(entry);
        fb.seal_block(entry);
        let addr = fb.ins().symbol_value(types::I64, import_gv);
        fb.ins().return_(&[addr]);
        fb.finalize();
    }

    let mut ctx = Context::for_function(func);
    module.define_function(func_id, &mut ctx).unwrap();

    let product = module.finish();
    let bytes = product.emit().unwrap();

    // Sanity: the synthesised .o must contain GOT_LOAD relocations against
    // our import symbol — otherwise the test would not exercise the new
    // code path.
    {
        use ::object::{Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget};
        let parsed = ::object::File::parse(&*bytes).unwrap();
        let text = parsed
            .section_by_name("__text")
            .or_else(|| parsed.section_by_name(".text"))
            .expect("text section must exist");
        let mut got_load_count = 0usize;
        for (_off, reloc) in text.relocations() {
            if let RelocationTarget::Symbol(sym_idx) = reloc.target() {
                let sym = parsed.symbol_by_index(sym_idx).unwrap();
                let nm = sym.name().unwrap_or("");
                let clean = nm.strip_prefix('_').unwrap_or(nm);
                if clean == "__cranelisp_got_imported"
                    && let RelocationFlags::MachO { r_type, .. } = reloc.flags()
                    && (r_type == macho_arm64::ARM64_RELOC_GOT_LOAD_PAGE21
                        || r_type == macho_arm64::ARM64_RELOC_GOT_LOAD_PAGEOFF12)
                {
                    got_load_count += 1;
                }
            }
        }
        assert!(
            got_load_count >= 2,
            "synthesised .o must emit at least one GOT_LOAD_PAGE21 + \
             GOT_LOAD_PAGEOFF12 pair against the Import symbol so this \
             test exercises the new code path; got {got_load_count}"
        );
    }

    // Use the address of a stable heap allocation as the registered
    // symbol value. The slot will be initialised with this address.
    let stable: Box<u64> = Box::new(0xDEAD_BEEF_F00D_CAFEu64);
    let stable_ptr: *const u64 = &*stable;
    let mut linker = Linker::new().unwrap();
    linker.register_symbol("__cranelisp_got_imported", stable_ptr as *const u8);

    // Load the synthesised .o — this MUST NOT error on the GOT_LOAD relocs.
    linker
        .load_object("got_load_reloc_test", &bytes)
        .expect("linker must accept GOT_LOAD relocations and resolve them via in-process slots");

    // Verify the linker allocated a GOT slot for the symbol and the slot
    // contains the registered address (the slot is the indirection that
    // the patched ADRP+LDR will load through at runtime).
    let slot_addr = *linker
        .got_slots
        .get("__cranelisp_got_imported")
        .expect("linker must allocate a GOT slot for the GOT_LOAD-referenced symbol");
    let stored = unsafe { *(slot_addr as *const u64) };
    assert_eq!(
        stored, stable_ptr as u64,
        "GOT slot must hold the registered symbol address; got {:#x}",
        stored
    );

    // Keep `stable` alive until after the assertion (drop runs at end of fn).
    drop(stable);
}

// spec: design/backend/module-caching.md §13.3.1 — object-local .L data symbols are GOT-resolvable
// regression guard. Cranelift emits `ARM64_RELOC_GOT_LOAD_*` relocations
// not only against `Linkage::Import` data symbols but also against local
// `.L*` data labels it synthesises for string-literal constants
// such as string literals. Those local symbols
// live in the per-object `local_symbols` map — not in `self.defined_symbols`
// or `self.symbols`. `ensure_got_slot` must accept the pre-resolved address
// from its caller rather than re-looking-up the symbol by name, so that
// GOT-slot allocation succeeds for local data labels too. Extends the
// Decision-23 regression-guard coverage to `.L*` locals.
#[test]
fn ensure_got_slot_accepts_preresolved_local_symbol_address() {
    let mut linker = Linker::new().unwrap();
    // Simulate a `.L`-local data symbol's address resolved by the outer
    // relocation loop from a per-object `local_symbols` map. The symbol
    // is NOT registered via `register_symbol` and is NOT in
    // `defined_symbols` — exactly the condition that caused the
    // pre-fix `undefined symbol` error.
    let stable: Box<u64> = Box::new(0xFEED_FACE_DEAD_BEEFu64);
    let stable_ptr: *const u64 = &*stable;
    let pre_resolved_addr = stable_ptr as usize;

    assert!(
        !linker.defined_symbols.contains_key(".Ldata0"),
        "precondition: .Ldata0 must not be pre-registered (that's the whole bug shape)"
    );
    assert!(
        !linker.symbols.contains_key(".Ldata0"),
        "precondition: .Ldata0 must not be in the external-symbol table either"
    );

    // A `.L` label is bound locally, so its slot is in the object's own map.
    let mut object_slots = HashMap::new();
    let slot_addr = linker
        .ensure_got_slot(".Ldata0", pre_resolved_addr, Some(&mut object_slots))
        .expect("ensure_got_slot must accept a pre-resolved local symbol address");
    let stored = unsafe { *(slot_addr as *const u64) };
    assert_eq!(
        stored, pre_resolved_addr as u64,
        "GOT slot must hold the caller-supplied address"
    );

    // Second call for the same symbol returns the same slot (idempotent).
    let slot_addr2 = linker
        .ensure_got_slot(".Ldata0", pre_resolved_addr, Some(&mut object_slots))
        .expect("second call must return cached slot");
    assert_eq!(slot_addr, slot_addr2, "repeat calls return the same slot");

    drop(stable);
}

// spec: design/arch/AGENTS.md Decision 23 + Sprint 60 Wave 2 Step A.3
// (single-GOT convergence). When a cached `.o` file is loaded,
// `load_data_sections` must NOT register the `.o`'s own
// `__cranelisp_got_{M}` export into `self.defined_symbols` — the
// authoritative GOT slab base is the in-process `SymbolTable[M].got`
// registered externally via `register_symbol`. Allowing the `.o`'s own
// data address to shadow the externally-registered symbol is the
// dual-GOT breach reproduced by `tests/sprint60_reduction.rs`. This
// unit test synthesises an `.o` whose data section exports
// `__cranelisp_got_imported`, loads it alongside an external
// registration, and asserts that the GOT slot is initialised to the
// externally-registered address — not to the `.o`'s own data section.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn loaded_object_does_not_shadow_externally_registered_got_symbol() {
    use cranelift::codegen::Context;
    use cranelift::codegen::ir::{Function, UserFuncName, types};
    use cranelift::prelude::{
        AbiParam, FunctionBuilder, FunctionBuilderContext, InstBuilder, Signature,
    };
    use cranelift_module::{DataDescription, Linkage, Module};
    use cranelift_object::{ObjectBuilder, ObjectModule};

    let isa = crate::cache::object::build_isa(true).unwrap();
    let call_conv = isa.default_call_conv();
    let builder = ObjectBuilder::new(
        isa,
        "got_convergence_test",
        cranelift_module::default_libcall_names(),
    )
    .unwrap();
    let mut module = ObjectModule::new(builder);

    // Define the GOT data symbol as Export (the shape a compiled
    // `.o` file has for its own-module GOT — the `--link` path needs
    // this symbol exported so the system linker can resolve it).
    let got_data = module
        .declare_data("__cranelisp_got_imported", Linkage::Export, false, false)
        .unwrap();
    let mut desc = DataDescription::new();
    // 16 bytes = 2 slots, zero-filled (no relocations) — simulates
    // the worst case where the `.o`'s own data section is never
    // relocated (if we trust it we segfault on indirect call).
    desc.define(vec![0u8; 16].into_boxed_slice());
    module.define_data(got_data, &desc).unwrap();

    // A tiny function so the `.o` is non-empty.
    let mut sig = Signature::new(call_conv);
    sig.returns.push(AbiParam::new(types::I64));
    let func_id = module
        .declare_function("unused", Linkage::Export, &sig)
        .unwrap();
    let mut func = Function::with_name_signature(UserFuncName::user(0, 0), sig.clone());
    let mut fbc = FunctionBuilderContext::new();
    {
        let mut fb = FunctionBuilder::new(&mut func, &mut fbc);
        let entry = fb.create_block();
        fb.switch_to_block(entry);
        fb.seal_block(entry);
        let zero = fb.ins().iconst(types::I64, 0);
        fb.ins().return_(&[zero]);
        fb.finalize();
    }
    let mut ctx = Context::for_function(func);
    module.define_function(func_id, &mut ctx).unwrap();

    let bytes = module.finish().emit().unwrap();

    // Register the authoritative GOT base externally FIRST, just as
    // `src/worker.rs::load_cached_module_via_linker` does.
    let authoritative: Box<[u64; 2]> = Box::new([0xAAAA_AAAA_AAAA_AAAA, 0xBBBB_BBBB_BBBB_BBBB]);
    let authoritative_ptr = authoritative.as_ptr() as *const u8;
    let mut linker = Linker::new().unwrap();
    linker.register_symbol("__cranelisp_got_imported", authoritative_ptr);

    linker
        .load_object("got_convergence_test", &bytes)
        .expect("linker must accept the .o");

    // Convergence invariant: the loaded `.o`'s own
    // `__cranelisp_got_imported` data-section address must NOT
    // shadow the externally-registered authoritative GOT base.
    assert!(
        !linker
            .defined_symbols
            .contains_key("__cranelisp_got_imported"),
        "loading a .o must NOT insert __cranelisp_got_* into \
         defined_symbols; the externally-registered SymbolTable.got \
         base is the sole authoritative resolver (single-GOT)"
    );
    // `get_symbol` must return the externally-registered address.
    assert_eq!(
        linker.get_symbol("__cranelisp_got_imported").ok(),
        Some(authoritative_ptr),
        "get_symbol for __cranelisp_got_* must return the \
         externally-registered SymbolTable GOT base"
    );

    drop(authoritative);
}

// spec: design/backend/per-module-got.md §5.5 row 4 — the loader knows the
// GOT atom a compiled module defines, by the prefix its table's answer
// carries: the atom is no definition, and the symbol is the live slab's.
#[test]
fn a_compiled_modules_own_got_atom_never_shadows_its_live_slab() {
    use crate::test_support::{
        compile_names_to_module, make_int_defn, make_object_module, table_with_def_and_slot,
    };
    use cranelisp_types::{ModuleFullPath, Symbol};

    let module = ModuleFullPath::from("platform.a_b");
    let tables = table_with_def_and_slot(&module, make_int_defn("answer", 42), 0);
    let mut object = make_object_module();
    compile_names_to_module(
        module.clone(),
        &[Symbol::from("answer")],
        &tables,
        &mut object,
        false,
    )
    .expect("the module compiles");
    let bytes = object.finish().emit().expect("the object emits");

    let table = tables.get(&module).expect("table");
    let mut linker = Linker::new().expect("linker");
    for entry in cranelisp_intrinsics::intrinsics_table() {
        linker.register_symbol(entry.name, entry.ptr);
    }
    linker.register_symbol(table.got_data_symbol().as_ref(), table.got.base_ptr());
    linker
        .load_object(module.as_ref(), &bytes)
        .expect("the object loads");

    assert!(
        linker.defined_symbols.is_empty(),
        "the GOT atom is the object's one export, and is not recorded as a definition: {:?}",
        linker.defined_symbols.keys()
    );
    assert_eq!(
        linker.get_symbol(table.got_data_symbol().as_ref()).ok(),
        Some(table.got.base_ptr())
    );
}

/// The object formats the cache-hit loader reads, each named by a target so
/// that every leg runs whatever the host's own format is.
const OBJECT_TARGETS: [(&str, ::object::BinaryFormat); 2] = [
    ("aarch64-unknown-linux-gnu", ::object::BinaryFormat::Elf),
    ("aarch64-apple-darwin", ::object::BinaryFormat::MachO),
];

// spec: design/backend/trace-codegen.md §5.1.1, §5.7 row 11 — the cache-hit
// loader relocates data: a read-only table of two function addresses, each
// against a different local function, reads each function's loaded address.
// The same object's `__cranelisp_got_` atom, which also carries relocations,
// reads zero over its whole extent after the load, and the writable data on
// either side of it keeps its bytes. Once per object format.
#[test]
fn load_object_relocates_data_and_leaves_the_got_atom_zero() {
    for (triple, format) in OBJECT_TARGETS {
        load_object_relocates_data_and_leaves_the_got_atom_zero_for(triple, format);
    }
}

fn load_object_relocates_data_and_leaves_the_got_atom_zero_for(
    triple: &str,
    format: ::object::BinaryFormat,
) {
    use ::object::{Object, ObjectSection, ObjectSymbol};
    use cranelift::codegen::Context;
    use cranelift::codegen::ir::{Function, UserFuncName, types};
    use cranelift::prelude::{AbiParam, FunctionBuilder, FunctionBuilderContext, InstBuilder};
    use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};
    use cranelift_object::{ObjectBuilder, ObjectModule};

    const GOT_LEN: usize = 16;
    const FENCE: [u8; 16] = [0xA5; 16];

    let isa = crate::cache::object::build_isa_for(triple).unwrap();
    let builder = ObjectBuilder::new(
        isa,
        "data_reloc_test",
        cranelift_module::default_libcall_names(),
    )
    .unwrap();
    let mut module = ObjectModule::new(builder);
    let mut sig = module.make_signature();
    sig.returns.push(AbiParam::new(types::I64));

    let define =
        |module: &mut ObjectModule, id, body: &dyn Fn(&mut ObjectModule, &mut FunctionBuilder)| {
            let mut func = Function::with_name_signature(UserFuncName::user(0, 0), sig.clone());
            let mut fbc = FunctionBuilderContext::new();
            let mut fb = FunctionBuilder::new(&mut func, &mut fbc);
            let entry = fb.create_block();
            fb.switch_to_block(entry);
            fb.seal_block(entry);
            body(module, &mut fb);
            fb.finalize();
            module
                .define_function(id, &mut Context::for_function(func))
                .unwrap();
        };
    // Functions with no name, as trace wrappers are: `.Lfn…`, local.
    let constant = |module: &mut ObjectModule, value: i64| {
        let id = module.declare_anonymous_function(&sig).unwrap();
        define(module, id, &|_, fb| {
            let v = fb.ins().iconst(types::I64, value);
            fb.ins().return_(&[v]);
        });
        id
    };
    let seven = constant(&mut module, 7);
    let eleven = constant(&mut module, 11);
    let table_of = |module: &mut ObjectModule, id: DataId, len: usize, fns: &[FuncId]| {
        let mut desc = DataDescription::new();
        desc.set_align(8);
        desc.define(vec![0u8; len].into_boxed_slice());
        for (i, &f) in fns.iter().enumerate() {
            let fref = module.declare_func_in_data(f, &mut desc);
            desc.write_function_addr(8 * i as u32, fref);
        }
        module.define_data(id, &desc).unwrap();
    };
    let table = module.declare_anonymous_data(false, false).unwrap();
    table_of(&mut module, table, 16, &[seven, eleven]);
    let getter = module
        .declare_function("table_address", Linkage::Export, &sig)
        .unwrap();
    define(&mut module, getter, &|module, fb| {
        let gv = module.declare_data_in_func(table, fb.func);
        let v = fb.ins().global_value(types::I64, gv);
        fb.ins().return_(&[v]);
    });
    // The atom's section, in definition order: a fence, the atom, a fence.
    let fence = |module: &mut ObjectModule, name: &str| {
        let id = module
            .declare_data(name, Linkage::Export, true, false)
            .unwrap();
        let mut desc = DataDescription::new();
        desc.set_align(8);
        desc.define(FENCE.into());
        module.define_data(id, &desc).unwrap();
    };
    fence(&mut module, "fence_before_got");
    let got = module
        .declare_data("__cranelisp_got_t", Linkage::Export, true, false)
        .unwrap();
    table_of(&mut module, got, GOT_LEN, &[seven, eleven]);
    fence(&mut module, "fence_after_got");
    let bytes = module.finish().emit().unwrap();

    let parsed = ::object::File::parse(&*bytes).unwrap();
    assert_eq!(parsed.format(), format, "{triple} writes {format:?}");
    let address_of = |suffix: &str| {
        let sym = parsed
            .symbols()
            .find(|s| s.name().unwrap_or("").ends_with(suffix))
            .unwrap_or_else(|| panic!("{format:?}: symbol {suffix}"));
        (sym.section_index().expect("defined"), sym.address())
    };
    let (got_section, got_addr) = address_of("__cranelisp_got_t");
    let (before_section, before_addr) = address_of("fence_before_got");
    let (after_section, after_addr) = address_of("fence_after_got");
    assert!(
        before_section == got_section
            && after_section == got_section
            && before_addr + 16 <= got_addr
            && got_addr + GOT_LEN as u64 <= after_addr,
        "{format:?}: the fixture brackets the atom in its section"
    );

    let mut linker = Linker::new().unwrap();
    linker
        .load_object("data_reloc_test", &bytes)
        .unwrap_or_else(|e| panic!("{format:?}: the object loads: {e}"));

    let getter = linker.get_symbol("table_address").unwrap();
    let getter: extern "C" fn() -> usize = unsafe { std::mem::transmute(getter) };
    let table = getter() as *const usize;
    for (i, expected) in [7, 11].into_iter().enumerate() {
        let entry = unsafe { *table.add(i) };
        assert_ne!(entry, 0, "{format:?}: entry {i}'s relocation is applied");
        let entry: extern "C" fn() -> i64 = unsafe { std::mem::transmute(entry) };
        assert_eq!(
            entry(),
            expected,
            "{format:?}: entry {i} is its local function's loaded address"
        );
    }

    let region = linker
        .data_regions
        .iter()
        .find(|r| r.section == got_section)
        .expect("the GOT atom's section is mapped");
    let section_addr = parsed.section_by_index(got_section).unwrap().address();
    let bytes_at = |addr: u64, len: usize| {
        let offset = (addr - section_addr) as usize;
        &region.mmap[offset..offset + len]
    };
    let atom = bytes_at(got_addr, GOT_LEN);
    assert!(
        atom.iter().all(|&b| b == 0),
        "{format:?}: the GOT atom is neither relocated nor left holding its bytes: {atom:?}"
    );
    for (name, addr) in [("before", before_addr), ("after", after_addr)] {
        assert_eq!(
            bytes_at(addr, 16),
            FENCE,
            "{format:?}: the datum {name} the atom keeps its bytes"
        );
    }
}

// spec: design/backend/trace-codegen.md §5.1.1 — a data section's relocation
// of a kind the loader does not implement is a located error naming the
// section and offset, never skipped; an absolute one is written (control).
#[test]
fn a_data_relocation_of_another_kind_is_a_located_error() {
    let mut mmap = memmap2::MmapMut::map_anon(16).unwrap();
    let error = apply_data_reloc(
        &mut mmap,
        8,
        0x1234,
        0,
        ::object::RelocationFlags::Elf {
            r_type: elf_aarch64::R_AARCH64_CALL26,
        },
        ".data.rel.ro",
        ".Lfn3",
    )
    .expect_err("a branch relocation in data is refused");
    let message = error.to_string();
    for part in [".data.rel.ro", "offset 8", ".Lfn3"] {
        assert!(message.contains(part), "{part} in: {message}");
    }
    assert!(mmap.iter().all(|&b| b == 0), "nothing is written");

    apply_data_reloc(
        &mut mmap,
        8,
        0x1234,
        0,
        ::object::RelocationFlags::Elf {
            r_type: elf_aarch64::R_AARCH64_ABS64,
        },
        ".data.rel.ro",
        ".Lfn3",
    )
    .expect("an absolute relocation is applied");
    assert_eq!(mmap[8..16], 0x1234u64.to_le_bytes());
}

/// An object whose function `name` has local linkage and returns `value`.
/// With a `getter`, the object also exports that function, returning
/// `name`'s address: a PIC `func_addr`, which Cranelift loads through a GOT
/// relocation.
fn object_with_local_function(
    triple: &str,
    name: &str,
    value: i64,
    getter: Option<&str>,
) -> Vec<u8> {
    use cranelift::codegen::Context;
    use cranelift::codegen::ir::{Function, UserFuncName, types};
    use cranelift::prelude::{AbiParam, FunctionBuilder, FunctionBuilderContext, InstBuilder};
    use cranelift_module::{FuncId, Linkage, Module};
    use cranelift_object::{ObjectBuilder, ObjectModule};

    let isa = crate::cache::object::build_isa_for(triple).unwrap();
    let builder = ObjectBuilder::new(
        isa,
        "local_label_test",
        cranelift_module::default_libcall_names(),
    )
    .unwrap();
    let mut module = ObjectModule::new(builder);
    let mut sig = module.make_signature();
    sig.returns.push(AbiParam::new(types::I64));
    let define = |module: &mut ObjectModule,
                  id: FuncId,
                  body: &dyn Fn(&mut ObjectModule, &mut FunctionBuilder)| {
        let mut func = Function::with_name_signature(UserFuncName::user(0, 0), sig.clone());
        let mut fbc = FunctionBuilderContext::new();
        let mut fb = FunctionBuilder::new(&mut func, &mut fbc);
        let entry = fb.create_block();
        fb.switch_to_block(entry);
        fb.seal_block(entry);
        body(module, &mut fb);
        fb.finalize();
        module
            .define_function(id, &mut Context::for_function(func))
            .unwrap();
    };
    let local = module.declare_function(name, Linkage::Local, &sig).unwrap();
    define(&mut module, local, &|_, fb| {
        let v = fb.ins().iconst(types::I64, value);
        fb.ins().return_(&[v]);
    });
    if let Some(getter) = getter {
        let id = module
            .declare_function(getter, Linkage::Export, &sig)
            .unwrap();
        define(&mut module, id, &|module, fb| {
            let local_ref = module.declare_func_in_func(local, fb.func);
            let v = fb.ins().func_addr(types::I64, local_ref);
            fb.ins().return_(&[v]);
        });
    }
    module.finish().emit().unwrap()
}

/// Load an object defining `first` (returning 1), then one defining `second`
/// (returning 2), into one linker. Returns what each object's own lookup of
/// its name runs, and whether the shared map answers either name.
fn load_two_local_functions(triple: &str, first: &str, second: &str) -> ((i64, i64), bool) {
    let mut linker = Linker::new().unwrap();
    let one = linker
        .load_object("one", &object_with_local_function(triple, first, 1, None))
        .unwrap();
    let two = linker
        .load_object("two", &object_with_local_function(triple, second, 2, None))
        .unwrap();
    let run = |ptr: Option<*const u8>, name: &str| -> i64 {
        let ptr = ptr.unwrap_or_else(|| panic!("{triple}: the object binds '{name}' locally"));
        let function: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
        function()
    };
    let answers = (run(one.get(first), first), run(two.get(second), second));
    let shared = linker.get_symbol(first).is_ok() || linker.get_symbol(second).is_ok();
    (answers, shared)
}

const LOCAL_LABEL: &str = "__cranelisp_local$fn1_f";

// spec: design/backend/compile-to-module.md §7.1 — two objects loaded into one
// linker each define the same locally bound name: each object's lookup
// answers its own body, and the shared map holds neither. Once per format.
#[test]
fn a_local_name_defined_by_two_objects_answers_each_its_own_body() {
    for (triple, _) in OBJECT_TARGETS {
        let (answers, shared) = load_two_local_functions(triple, LOCAL_LABEL, LOCAL_LABEL);
        assert_eq!(answers, (1, 2), "{triple}: each object's body");
        assert!(!shared, "{triple}: a locally bound name is not shared");
    }
}

// spec: design/backend/compile-to-module.md §7.1 control — distinct local
// names each answer their own body.
#[test]
fn distinct_local_names_answer_each_its_own_body() {
    for (triple, _) in OBJECT_TARGETS {
        let (answers, shared) =
            load_two_local_functions(triple, "__cranelisp_local$fn1_g", LOCAL_LABEL);
        assert_eq!(answers, (1, 2), "{triple}: each object's body");
        assert!(!shared, "{triple}: a locally bound name is not shared");
    }
}

/// Load an object whose exported `take-one` returns the address of its local
/// `first` (returning 1), then one whose `take-two` returns its local
/// `second` (returning 2), into one linker. Returns what each address runs.
fn run_two_local_addresses(triple: &str, first: &str, second: &str) -> (i64, i64) {
    let mut linker = Linker::new().unwrap();
    for (module, name, value, getter) in [
        ("one", first, 1, "take-one"),
        ("two", second, 2, "take-two"),
    ] {
        let object = object_with_local_function(triple, name, value, Some(getter));
        let parsed = ::object::File::parse(&*object).unwrap();
        assert!(
            has_got_load(&parsed),
            "{triple}: the fixture takes the local address through a GOT load"
        );
        linker.load_object(module, &object).unwrap();
    }
    let run = |getter: &str| -> i64 {
        let getter = linker.get_symbol(getter).unwrap();
        let getter: extern "C" fn() -> usize = unsafe { std::mem::transmute(getter) };
        let local: extern "C" fn() -> i64 = unsafe { std::mem::transmute(getter()) };
        local()
    };
    (run("take-one"), run("take-two"))
}

fn has_got_load(parsed: &::object::File) -> bool {
    use ::object::{Object, ObjectSection, RelocationFlags};
    let text = parsed
        .section_by_name("__text")
        .or_else(|| parsed.section_by_name(".text"))
        .expect("text section");
    text.relocations().any(|(_, reloc)| match reloc.flags() {
        RelocationFlags::MachO { r_type, .. } => r_type == macho_arm64::ARM64_RELOC_GOT_LOAD_PAGE21,
        RelocationFlags::Elf { r_type } => r_type == elf_aarch64::R_AARCH64_ADR_GOT_PAGE,
        _ => false,
    })
}

// spec: design/backend/compile-to-module.md §7.1 — a locally bound name's GOT
// slot is its object's: two objects that each take the address of their own
// local `f` through a GOT load each reach their own body. Once per format.
#[test]
fn a_local_address_taken_through_the_got_is_each_objects_own() {
    for (triple, _) in OBJECT_TARGETS {
        assert_eq!(
            run_two_local_addresses(triple, LOCAL_LABEL, LOCAL_LABEL),
            (1, 2),
            "{triple}: each object's address"
        );
    }
}

// spec: design/backend/compile-to-module.md §7.1 control — the same with
// distinct local names.
#[test]
fn distinct_local_addresses_taken_through_the_got_are_each_objects_own() {
    for (triple, _) in OBJECT_TARGETS {
        assert_eq!(
            run_two_local_addresses(triple, "__cranelisp_local$fn1_g", LOCAL_LABEL),
            (1, 2),
            "{triple}: each object's address"
        );
    }
}
