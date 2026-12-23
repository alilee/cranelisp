use super::*;
use cranelisp_types::{CallableOrigin, Life, Realization};

fn extern_shims() -> std::collections::HashMap<&'static str, *const u8> {
    let rows = declarations::declarations();
    declarations::harvest_shims(&rows)
}

#[test]
fn every_entry_is_a_callable_target() {
    // The invariant is *callability*, not slot-presence: every entry is a
    // call target, either slot-dispatched (extern) or directly lowered
    // (`Life::Inline`, no slot). `is_callable_target()` covers both and is
    // the stop-predicate the backend's resolution walks use.
    for (name, entry) in PRIMITIVES_TABLE.all_symbols() {
        assert!(
            entry.is_callable_target(),
            "entry {name} is not a callable target"
        );
    }
}

#[test]
fn vec_query_family_is_inline_and_has_no_slot() {
    // The four Vec query ops carry `Life::Inline` and answer
    // `callable_got_slot() == None` by construction: no allocated-but-NULL
    // phantom slot is representable (Principle 20).
    for name in ["vec-get", "vec-set", "vec-push", "vec-len"] {
        let entry = PRIMITIVES_TABLE
            .get(name)
            .unwrap_or_else(|| panic!("missing {name}"));
        let callable = entry.callable().expect("primitive must be callable");
        assert!(
            matches!(callable.arm.life, Life::Inline { .. }),
            "entry {name} must be inline; got {:?}",
            callable.arm.life
        );
        assert!(
            entry.callable_got_slot().is_none(),
            "inline {name} must carry NO got_slot (no phantom NULL slot)"
        );
        assert!(
            entry.is_callable_target(),
            "inline {name} must still be a callable target (name-resolution stop)"
        );
    }
}

#[test]
fn every_entry_is_def_kind_primitive() {
    // Primitive-ness is the callable's `CallableOrigin::RustPrimitive`, and
    // each entry is either `Life::Inline` or a concrete `ExternShim`
    // realization; no primitive carries compiled code. The GOT remains the
    // single source of truth for an extern's address (Decision 35).
    for (name, entry) in PRIMITIVES_TABLE.all_symbols() {
        let callable = entry.callable().expect("primitive must be callable");
        assert!(
            matches!(callable.origin, CallableOrigin::RustPrimitive),
            "entry {name} must carry RustPrimitive origin; got {:?}",
            callable.origin
        );
        assert!(matches!(
            callable.arm.life,
            Life::Inline { .. }
                | Life::Concrete {
                    realization: Realization::ExternShim,
                    ..
                }
        ));
    }
}

#[test]
fn got_slots_hold_extern_ptrs_for_harvested_shims() {
    // For each entry whose name appears in the shim harvest, the GOT
    // slot must hold the matching fn pointer.
    let shims = extern_shims();
    for (name, entry) in PRIMITIVES_TABLE.all_symbols() {
        // Inline primitives (the Vec query family) carry no
        // slot and no shim by construction — skip them; only slot-carrying
        // Extern entries have a GOT address to check.
        let Some(slot) = entry.callable_got_slot() else {
            continue;
        };
        let stored = PRIMITIVES_TABLE.got.load_slot(slot);
        if let Some(expected) = shims.get(name.as_ref()) {
            assert_eq!(
                stored, *expected,
                "GOT slot {slot} for {name} does not match shim address"
            );
            assert!(!stored.is_null(), "GOT slot {slot} for {name} is null");
        }
    }
}

// -----------------------------------------------------------------------
// Content harness — every user declaration row is present in the real
// `PRIMITIVES_TABLE` static with the row's scheme, parameter names, callable
// target and primitive origin; the Vec query rows are also pinned against
// independently written appendix-A schemes (`spec/appendix-a-builtins.md`
// §A.3).
// -----------------------------------------------------------------------

/// Assert one inserted entry against its expected `(ty, param_names)`.
fn assert_content_row(name: &str, expected_ty: &cranelisp_types::Type, expected_params: &[&str]) {
    let entry = PRIMITIVES_TABLE
        .get(name)
        .unwrap_or_else(|| panic!("missing PRIMITIVES_TABLE entry for {name}"));
    let callable = entry.callable().expect("primitive must be callable");
    // scheme.ty is the boundary Type::Fn per spec §A.3.
    assert_eq!(
        &callable.arm.scheme.ty, expected_ty,
        "scheme.ty mismatch for {name}"
    );
    // param_names match the spec contract.
    let actual: Vec<&str> = callable
        .arm
        .param_names
        .iter()
        .map(|p| p.as_ref())
        .collect();
    assert_eq!(
        actual.as_slice(),
        expected_params,
        "param_names mismatch for {name}"
    );
    // The entry is a callable target, either slot-dispatched (extern) or
    // directly lowered (`Life::Inline`, the Vec query family).
    assert!(
        entry.is_callable_target(),
        "entry {name} not a callable target"
    );
    // origin is the primitive discriminator.
    assert!(
        matches!(callable.origin, CallableOrigin::RustPrimitive),
        "entry {name} kind != Primitive"
    );
    // The primitive name is the symbol-table key — pinned by the
    // successful `.get(name)` lookup above.
}

#[test]
fn content_harness_declarations_round_trip() {
    for row in declarations::declarations() {
        let (name, scheme, param_names) = match row {
            declarations::PrimitiveDecl::UserExtern {
                name,
                scheme,
                param_names,
                ..
            }
            | declarations::PrimitiveDecl::UserInline {
                name,
                scheme,
                param_names,
                ..
            } => (name, scheme, param_names),
            declarations::PrimitiveDecl::HarvestExtern { .. } => continue,
        };
        let params: Vec<&str> = param_names.iter().map(|p| p.as_ref()).collect();
        assert_content_row(name, &scheme.ty, &params);
    }
}

#[test]
fn content_harness_vec_query_rows() {
    use cranelisp_types::{ModuleFullPath, Type, TypeName};
    // The Vec-query family is not in any ring builder — explicit rows.
    // Each carries the POLYMORPHIC appendix-A §A.3 scheme over a single
    // quantified element var `a` (TypeId 0 here; remapped on instantiate).
    // A boundary-erased monomorphic scheme (`(Fn [Int] …)`) fails to unify
    // against a `(Vec a)` argument at the call site — see FIXME 0277.
    let vec_a = || {
        Type::adt(
            ModuleFullPath::from("primitives"),
            TypeName::from("Vec"),
            vec![Type::Var(0)],
        )
    };
    let option = |ty| {
        Type::adt(
            ModuleFullPath::from("primitives"),
            TypeName::from("Option"),
            vec![ty],
        )
    };
    // vec-get :: forall a. (Fn [(Vec a) Int] (Option a))
    assert_content_row(
        "vec-get",
        &Type::Fn(vec![vec_a(), Type::Int], Box::new(option(Type::Var(0)))),
        &["v", "idx"],
    );
    // vec-set :: forall a. (Fn [(Vec a) Int a] (Option (Vec a)))
    assert_content_row(
        "vec-set",
        &Type::Fn(
            vec![vec_a(), Type::Int, Type::Var(0)],
            Box::new(option(vec_a())),
        ),
        &["v", "idx", "val"],
    );
    // vec-push :: forall a. (Fn [(Vec a) a] (Vec a))
    assert_content_row(
        "vec-push",
        &Type::Fn(vec![vec_a(), Type::Var(0)], Box::new(vec_a())),
        &["v", "val"],
    );
    // vec-len :: forall a. (Fn [(Vec a)] Int)
    assert_content_row(
        "vec-len",
        &Type::Fn(vec![vec_a()], Box::new(Type::Int)),
        &["v"],
    );
}

// -----------------------------------------------------------------------
// Behavioural harness (deliverable C(b)) — transmute-and-invoke the 20
// PURE scalar ops (ring0 i64/f64 arithmetic+comparison, eq-bool, not)
// against known I/O pairs. Heap/allocator-coupled ops are EXCLUDED (they
// stay e2e / in string.rs + vec.rs module-local tests).
// -----------------------------------------------------------------------

/// Load the GOT-slot fn ptr for a primitive, asserting it is populated.
fn slot_ptr(name: &str) -> *const u8 {
    let entry = PRIMITIVES_TABLE
        .get(name)
        .unwrap_or_else(|| panic!("missing entry for {name}"));
    let Some(slot) = entry.callable_got_slot() else {
        panic!("{name} must be a Def with got_slot");
    };
    let ptr = PRIMITIVES_TABLE.got.load_slot(slot);
    assert!(!ptr.is_null(), "GOT slot for {name} is null");
    ptr
}

/// Invoke an `(i64, i64) -> i64` primitive by name.
fn call_i64_i64(name: &str, a: i64, b: i64) -> i64 {
    // SAFETY: ptr is loaded from the GOT slot populated by extern_shims()
    // with the matching `extern "C" fn(i64, i64) -> i64`; we transmute back.
    let f: extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(slot_ptr(name)) };
    f(a, b)
}

/// Invoke a `(i64) -> i64` primitive by name.
fn call_i64(name: &str, a: i64) -> i64 {
    // SAFETY: as above, for `extern "C" fn(i64) -> i64`.
    let f: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(slot_ptr(name)) };
    f(a)
}

/// Invoke an `(f64, f64) -> f64` primitive by name (f64-bits ABI, Decision 10).
fn call_f64_f64(name: &str, a: f64, b: f64) -> f64 {
    f64::from_bits(call_i64_i64(name, a.to_bits() as i64, b.to_bits() as i64) as u64)
}

/// Invoke an `(f64, f64) -> i64` comparison primitive (0/1).
fn call_f64_cmp(name: &str, a: f64, b: f64) -> i64 {
    call_i64_i64(name, a.to_bits() as i64, b.to_bits() as i64)
}

#[test]
fn behavioural_ring0_int_arithmetic() {
    // spec: appendix-a-builtins §A.2 — int arithmetic.
    assert_eq!(call_i64_i64("add-i64", 2, 3), 5);
    assert_eq!(call_i64_i64("sub-i64", 7, 4), 3);
    assert_eq!(call_i64_i64("mul-i64", 6, 7), 42);
}

// spec: spec/12-runtime.md §12.7.3 — div-i64's GOT slot reaches the generated
// wrapper, whose raw result is an `Option Int`: `None` for a zero divisor and
// for `Int.MIN / -1`, otherwise a `Some` node holding the quotient, each read
// as `OPTION_REPR` says.
#[test]
fn behavioural_div_i64_through_got_slot() {
    use cranelisp_intrinsics::alloc::HeapAdt;
    use cranelisp_types::{OPTION_REPR, SumWord, TAG_NONE, TAG_SOME};
    let div = |a, b| crate::abi_facts::test_owned(call_i64_i64("div-i64", a, b));
    for (a, b) in [(1, 0), (i64::MIN, -1)] {
        let none = div(a, b);
        assert_eq!(
            none.as_borrowed().classify(OPTION_REPR),
            SumWord::Tag(TAG_NONE as u64),
            "{a} / {b} is None"
        );
        crate::int::tests::release_option_int(none);
    }
    for (a, b, quotient) in [(7, -2, -3), (6, 2, 3), (i64::MIN, 1, i64::MIN)] {
        let some = div(a, b);
        assert_eq!(
            some.as_borrowed().classify(OPTION_REPR),
            SumWord::Block,
            "{a} / {b} is a Some node"
        );
        // SAFETY: a block of `Option Int` is a live one-field Some node owned
        // here until the release below.
        let (tag, field) = unsafe {
            let base = some.raw_for_read() as *const u8;
            (
                *(base.add(HeapAdt::TAG_OFFSET as usize) as *const i64),
                *(base.add(HeapAdt::field_offset(0) as usize) as *const i64),
            )
        };
        assert_eq!((tag, field), (TAG_SOME, quotient), "{a} / {b}");
        crate::int::tests::release_option_int(some);
    }
}

// spec: spec/appendix-a-builtins.md §A.2 — div-i64 is the sole integer-division
// primitive (S126-Q2): `checked-quot` is not declared, mounted or harvested.
#[test]
fn checked_quot_is_not_a_primitive() {
    assert!(PRIMITIVES_TABLE.get("checked-quot").is_none());
    assert!(!extern_shims().contains_key("checked-quot"));
}

#[test]
fn behavioural_ring0_int_comparison() {
    // spec: appendix-a-builtins §A.2 — int comparison (0/1).
    assert_eq!(call_i64_i64("eq-i64", 3, 3), 1);
    assert_eq!(call_i64_i64("eq-i64", 3, 4), 0);
    assert_eq!(call_i64_i64("lt-i64", 2, 3), 1);
    assert_eq!(call_i64_i64("lt-i64", 3, 2), 0);
    assert_eq!(call_i64_i64("gt-i64", 3, 2), 1);
    assert_eq!(call_i64_i64("gt-i64", 2, 3), 0);
    assert_eq!(call_i64_i64("le-i64", 3, 3), 1);
    assert_eq!(call_i64_i64("le-i64", 4, 3), 0);
    assert_eq!(call_i64_i64("ge-i64", 3, 3), 1);
    assert_eq!(call_i64_i64("ge-i64", 2, 3), 0);
}

#[test]
fn behavioural_ring0_float_arithmetic() {
    // spec: appendix-a-builtins §A.2 — float arithmetic (f64-bits ABI).
    assert_eq!(call_f64_f64("add-f64", 1.5, 2.5), 4.0);
    assert_eq!(call_f64_f64("sub-f64", 5.0, 1.5), 3.5);
    assert_eq!(call_f64_f64("mul-f64", 2.0, 3.5), 7.0);
    assert_eq!(call_f64_f64("div-f64", 9.0, 3.0), 3.0);
}

#[test]
fn behavioural_ring0_float_comparison() {
    // spec: appendix-a-builtins §A.2 — float comparison (0/1).
    assert_eq!(call_f64_cmp("eq-f64", 1.5, 1.5), 1);
    assert_eq!(call_f64_cmp("eq-f64", 1.5, 2.5), 0);
    assert_eq!(call_f64_cmp("lt-f64", 1.0, 2.0), 1);
    assert_eq!(call_f64_cmp("lt-f64", 2.0, 1.0), 0);
    assert_eq!(call_f64_cmp("gt-f64", 2.0, 1.0), 1);
    assert_eq!(call_f64_cmp("gt-f64", 1.0, 2.0), 0);
    assert_eq!(call_f64_cmp("le-f64", 1.5, 1.5), 1);
    assert_eq!(call_f64_cmp("le-f64", 2.0, 1.5), 0);
    assert_eq!(call_f64_cmp("ge-f64", 1.5, 1.5), 1);
    assert_eq!(call_f64_cmp("ge-f64", 1.0, 1.5), 0);
}

#[test]
fn behavioural_ring0_boolean() {
    // spec: appendix-a-builtins §A.3 — not (Decision 0048 C1) + eq-bool.
    assert_eq!(call_i64("not", 0), 1, "(not false) = true");
    assert_eq!(call_i64("not", 1), 0, "(not true) = false");
    assert_eq!(call_i64_i64("eq-bool", 1, 1), 1);
    assert_eq!(call_i64_i64("eq-bool", 1, 0), 0);
}

// -----------------------------------------------------------------------
// Bitwise integer operations (FIXME 0416, S91). The fallback GOT shims
// (`ring0::bit_and` … `ring0::popcount`) back the mappable/by-value and
// `--link` paths; these behavioural tests drive them through the GOT slot
// exactly as the arithmetic ops above. The inline-CLIF path is unit-tested
// separately in `cranelisp-backend::primitives_inline::tests`.
// -----------------------------------------------------------------------

#[test]
fn behavioural_ring0_bitwise() {
    // spec: appendix-a-builtins §A.3 — binary bitwise + shifts.
    assert_eq!(call_i64_i64("bit-and", 12, 10), 8);
    assert_eq!(call_i64_i64("bit-or", 12, 10), 14);
    assert_eq!(call_i64_i64("bit-xor", 12, 10), 6);
    assert_eq!(call_i64_i64("shl", 1, 4), 16);
    assert_eq!(call_i64_i64("shr", 16, 2), 4);
    // Arithmetic right shift: the sign bit replicates (NOT logical).
    assert_eq!(call_i64_i64("shr", -8, 1), -4);
    assert_eq!(call_i64_i64("shr", -1, 63), -1);
    // Shift count masked mod 64 (matches the inline Cranelift path).
    assert_eq!(call_i64_i64("shl", 1, 64), 1);
    assert_eq!(call_i64_i64("shr", 256, 64), 256);
    assert_eq!(call_i64_i64("shl", 1, 65), 2);
}

#[test]
fn behavioural_ring0_bitwise_unary() {
    // spec: appendix-a-builtins §A.3 — bit-not (full 64-bit) + popcount.
    assert_eq!(call_i64("bit-not", 0), -1);
    assert_eq!(call_i64("bit-not", 5), -6);
    assert_eq!(call_i64("bit-not", -1), 0);
    assert_eq!(call_i64("popcount", 0), 0);
    assert_eq!(call_i64("popcount", 7), 3);
    assert_eq!(call_i64("popcount", -1), 64);
}

#[test]
fn registration_parity_bitwise_ops() {
    // spec: appendix-a-builtins §A.3 — each new bitwise primitive registers
    // identically to `add-i64`: a `RustPrimitive` entry with a
    // populated GOT slot and the right `(Fn …)` scheme. Mirrors the
    // `content_harness_*` / `add-i64` assertions above.
    use cranelisp_types::Type;
    let int_int_int = Type::Fn(vec![Type::Int, Type::Int], Box::new(Type::Int));
    let int_int = Type::Fn(vec![Type::Int], Box::new(Type::Int));
    assert_content_row("bit-and", &int_int_int, &["lhs", "rhs"]);
    assert_content_row("bit-or", &int_int_int, &["lhs", "rhs"]);
    assert_content_row("bit-xor", &int_int_int, &["lhs", "rhs"]);
    assert_content_row("shl", &int_int_int, &["v", "amt"]);
    assert_content_row("shr", &int_int_int, &["v", "amt"]);
    assert_content_row("bit-not", &int_int, &["x"]);
    assert_content_row("popcount", &int_int, &["x"]);

    // Each GOT slot holds its harvested extern shim address (mappable /
    // `--link` resolution), exactly as `add-i64`'s slot does.
    let shims = extern_shims();
    for name in [
        "bit-and", "bit-or", "bit-xor", "bit-not", "shl", "shr", "popcount",
    ] {
        let entry = PRIMITIVES_TABLE.get(name).unwrap();
        let slot = entry.callable_got_slot().unwrap();
        let stored = PRIMITIVES_TABLE.got.load_slot(slot);
        assert!(!stored.is_null(), "GOT slot for {name} is null");
        assert_eq!(
            stored,
            *shims.get(name).unwrap(),
            "GOT slot for {name} must hold its extern shim address"
        );
    }
}

// -----------------------------------------------------------------------
// Static-backing harness (FIXME 0280) — the primitives GOT is constructed
// over the exported `__cranelisp_got_primitives` static slab, not a heap
// allocation, so it is addressable as a link-time symbol in `--link` mode.
// -----------------------------------------------------------------------

#[test]
fn primitives_got_base_is_the_exported_static_slab() {
    // The table's GOT base_ptr() must point AT the exported static slab.
    // This is the invariant that makes `__cranelisp_got_primitives` a valid
    // link-time symbol: the symbol's address (the slab) is the same address
    // backend-emitted GOT-indirect dispatch reads at runtime.
    let slab_addr = PRIMITIVES_GOT_SLAB.as_ptr() as *const u8;
    assert_eq!(
        PRIMITIVES_TABLE.got.base_ptr(),
        slab_addr,
        "primitives GOT must be backed by the exported static slab"
    );
}

// spec: spec/08-modules.md §8.9.3 — GOT symbol encoding: the table's answer is the
// name linked code resolves to the slab.
#[test]
fn primitives_table_answers_the_symbol_its_slab_is_exported_under() {
    unsafe extern "C" {
        // Resolved by the linker, so a renamed export fails to link here.
        #[link_name = "__cranelisp_got_primitives"]
        static LINKED_SLAB: [std::sync::atomic::AtomicPtr<u8>; GOT_TABLE_SIZE];
    }
    assert_eq!(
        PRIMITIVES_TABLE.got_data_symbol().as_ref(),
        "__cranelisp_got_primitives"
    );
    assert_eq!(
        PRIMITIVES_TABLE.got.base_ptr(),
        (&raw const LINKED_SLAB).cast::<u8>(),
        "the symbol the table answers must link to the table's own slots"
    );
}

#[test]
fn static_slab_slots_populated_after_force() {
    // Forcing the LazyLock populates the slab's slots with the harvested
    // extern fn addresses. Read them directly off the static slab (not via
    // the table API) to prove the writes land in the exported memory that
    // `--link` binaries address.
    LazyLock::force(&PRIMITIVES_TABLE);
    let entry = PRIMITIVES_TABLE
        .get("add-i64")
        .expect("add-i64 must be present");
    let Some(slot) = entry.callable_got_slot() else {
        panic!("add-i64 must be a Def with got_slot");
    };
    let via_slab =
        PRIMITIVES_GOT_SLAB[slot].load(std::sync::atomic::Ordering::Acquire) as *const u8;
    assert!(
        !via_slab.is_null(),
        "static slab slot {slot} for add-i64 must hold the extern fn ptr after force"
    );
    assert_eq!(
        via_slab,
        *extern_shims().get("add-i64").unwrap(),
        "static slab slot must hold add-i64's address"
    );
}

// -----------------------------------------------------------------------
// Docstring harness — every primitive's table entry carries a non-empty
// `docstring` (the §A.5 MUST Description text) projected from its
// declaration row. `int` reads it through the symbol table for the
// `; classification - docstring` REPL suffix.
// -----------------------------------------------------------------------

#[test]
fn every_primitive_has_a_docstring() {
    // spec: appendix-a-builtins §A.5 — every primitive MUST carry its
    // Description text. Guards against a new primitive being added without
    // wiring its docstring (the field would be `None` or empty).
    for (name, entry) in PRIMITIVES_TABLE.all_symbols() {
        let doc = entry
            .callable()
            .expect("primitive must be callable")
            .docstring
            .as_deref()
            .unwrap_or_else(|| panic!("entry {name} has no docstring (None)"));
        assert!(
            !doc.trim().is_empty(),
            "entry {name} has an empty docstring"
        );
    }
}

#[test]
fn docstring_spot_check_pins_expected_text() {
    // spec: appendix-a-builtins §A.5 — pin that the wiring carries the
    // RIGHT string, not just any non-empty string. `add-i64` is an extern
    // row and `vec-len` an inline row of the declaration inventory.
    let expect = |name: &str, want: &str| {
        let entry = PRIMITIVES_TABLE
            .get(name)
            .unwrap_or_else(|| panic!("missing entry for {name}"));
        let docstring = &entry
            .callable()
            .expect("primitive must be callable")
            .docstring;
        assert_eq!(
            docstring.as_deref(),
            Some(want),
            "docstring mismatch for {name}"
        );
    };
    expect("add-i64", "Add");
    expect("vec-len", "Number of elements");
}

#[test]
fn extern_shims_harvest_covers_full_inventory() {
    // Sanity check on the extern_shims() harvest: every shim name must
    // be present as a primitives entry OR be one of the known
    // out-of-table extern shims (reachable via the harvest for GOT
    // population from other modules, but not registered in
    // `PRIMITIVES_TABLE` itself):
    //
    // - `neq-i64` / `neq-f64` / `neq-bool` — reachable through trait-method
    //   resolution (`Eq.!=`) over SCALAR args and have no table entry.
    //   (`neq-string`, the heap-arg member, is a real table entry so it
    //   carries the declared `Borrowed` facts symmetric with `str-eq`; it
    //   satisfies the `PRIMITIVES_TABLE.get(name).is_some()` leg.)
    // - `sconcat` — registered in the synthetic `macros` module per
    //   `spec/09-macros.md`, not in `primitives`.
    for name in extern_shims().keys() {
        assert!(
            PRIMITIVES_TABLE.get(name).is_some()
                || matches!(*name, "neq-i64" | "neq-f64" | "neq-bool" | "sconcat"),
            "shim {name} has no PRIMITIVES_TABLE entry"
        );
    }
    assert!(
        !extern_shims().contains_key("vec-len"),
        "inline vec-len must not be harvested as an extern shim"
    );
}

// ---- Declared ownership facts ----

// spec: design/typecheck/ownership-inference.md §13.4 — the completeness
// contract: every primitive entry with a heap-typed parameter in its scheme
// carries a declared summary at construction. No heap leaf may silently
// default to `None`.
#[test]
fn every_heap_param_primitive_carries_a_declared_summary() {
    use cranelisp_types::Type;
    fn is_scalar(t: &Type) -> bool {
        matches!(t, Type::Int | Type::Bool | Type::Float)
    }
    for (name, entry) in PRIMITIVES_TABLE.all_symbols() {
        let callable = entry.callable().expect("primitive must be callable");
        let has_heap_param =
            matches!(&callable.arm.scheme.ty, Type::Fn(ps, _) if ps.iter().any(|p| !is_scalar(p)));
        if has_heap_param {
            assert!(
                entry.mode_summary().is_some(),
                "heap-param primitive {name} must carry a declared summary (CS-B)"
            );
        }
    }
}

// spec: design/typecheck/ownership-inference.md §9.1 — the declared leaf
// reaches pass5 through the ordinary entry accessor. Spot-check the built
// table for each fact class.
#[test]
fn built_table_entries_carry_the_expected_declared_facts() {
    use cranelisp_types::{Mode, ParamFlow, ResultMode};

    // Scalar op — all-Copy / Fresh.
    let add = PRIMITIVES_TABLE
        .get("add-i64")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(add.param_modes, vec![Mode::Copy, Mode::Copy]);
    assert_eq!(add.result, ResultMode::Fresh);

    // Only-read heap — Borrowed analysis fact.
    let str_eq = PRIMITIVES_TABLE
        .get("str-eq")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(str_eq.param_modes, vec![Mode::Borrowed, Mode::Borrowed]);

    // FIXME 0510: `neq-string` is now a registered `ring1` entry carrying the
    // SAME only-read `Borrowed` facts as `str-eq` (the `==`/`!=` `Eq`-family
    // pair, Principle 7). Pre-0510 this entry did not exist (shim-only) so
    // pass5 chain-followed to the Decision-24 `Owned` default — asymmetric
    // with `str-eq`. The entry closes that asymmetry by construction.
    let neq_string = PRIMITIVES_TABLE
        .get("neq-string")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(neq_string.param_modes, vec![Mode::Borrowed, Mode::Borrowed]);

    // Transforming heap — Owned / Fresh.
    let concat = PRIMITIVES_TABLE
        .get("str-concat")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(concat.param_modes, vec![Mode::Owned, Mode::Owned]);
    assert_eq!(concat.result, ResultMode::Fresh);

    // The alias leaf.
    let ident = PRIMITIVES_TABLE
        .get("string-identity")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(ident.result, ResultMode::AliasOf(0));

    // Robust rows (design §3.2) — every result is an allocated node or the
    // canonical `None`, never a parameter or a view of one.
    let div = PRIMITIVES_TABLE
        .get("div-i64")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(div.param_modes, vec![Mode::Copy, Mode::Copy]);
    assert_eq!(div.result, ResultMode::Fresh);

    let vget = PRIMITIVES_TABLE
        .get("vec-get")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(vget.param_modes, vec![Mode::Borrowed, Mode::Copy]);
    assert_eq!(
        vget.param_flow,
        vec![ParamFlow::Consumed, ParamFlow::Consumed]
    );
    assert_eq!(vget.result, ResultMode::Fresh);

    let vset = PRIMITIVES_TABLE
        .get("vec-set")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(vset.param_modes, vec![Mode::Owned, Mode::Copy, Mode::Owned]);
    assert_eq!(
        vset.param_flow,
        vec![
            ParamFlow::IntoResult,
            ParamFlow::Consumed,
            ParamFlow::IntoResult
        ]
    );
    assert_eq!(vset.result, ResultMode::Fresh);

    let vpush = PRIMITIVES_TABLE
        .get("vec-push")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(vpush.result, ResultMode::MayAliasOf(0));

    let vlen = PRIMITIVES_TABLE
        .get("vec-len")
        .unwrap()
        .mode_summary()
        .unwrap();
    assert_eq!(vlen.param_modes, vec![Mode::Borrowed]);
}

// spec: design/typecheck/ownership-inference.md §13.4 — the named scope cut:
// a host-promised extern (slot-less by-name dispatch, pinned Decision-24
// boundary) carries no summary at all. Structural — `Life::HostPromised` has
// no `mode_summary` field, so the accessor reads `None`.
#[test]
fn primitive_extern_carries_no_summary() {
    use cranelisp_types::{ModuleFullPath, Scheme, Symbol, SymbolTable, Type, Visibility};
    use std::collections::HashMap;
    let scheme = Scheme {
        type_vars: Vec::new(),
        constraints: HashMap::new(),
        ty: Type::Fn(vec![Type::String], Box::new(Type::String)),
    };
    let mut table = SymbolTable::new(ModuleFullPath::from("test"));
    table
        .install_host_promised(
            Symbol::from("extern"),
            scheme,
            Vec::new(),
            None,
            0,
            Visibility::Public,
        )
        .unwrap();
    let entry = table.get("extern").unwrap();
    assert!(
        entry.mode_summary().is_none(),
        "PrimitiveExtern dispatches by-name and carries no declared facts"
    );
}
