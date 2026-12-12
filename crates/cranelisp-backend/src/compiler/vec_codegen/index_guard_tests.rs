//! The robust `vec-set` core (`design/backend/backend.md` §7.2, §7.8) and the
//! one Vec index guard it shares with `vec-get`.
//!
//! Each probe is a real JIT function over the production runtime: the guard
//! and the `vec-set` core, called on a Vec the test builds with the
//! intrinsics' own constructors, with `Option`'s constructors as the
//! declarations seed them. In range the updated Vec is moved into a `Some`
//! node; out of range the source and the new element are released and the
//! result is the `None` tag, before any element load, element release,
//! uniqueness probe or copy-entry call.

use cranelift::prelude::*;
use cranelift_module::{FuncId, Linkage, Module};

use crate::test_support::{raw_vec_new as vec_new, raw_vec_push as vec_push_grow};
use cranelisp_types::{
    ConcreteType, FQTypeName, HeapHeader, ModuleFullPath, Span, SymbolTable, TypeName,
};
use dashmap::DashMap;

use super::{ElementPolicy, VecSetCow, emit_vec_get_core, emit_vec_set_cow_core};
use crate::jit::{Jit, declare_intrinsics_generic};
use crate::test_support::{clif_blocks, clif_func_ref, option_result, take_option};
use crate::test_support::{vec_elem_for_test, vec_len_for_test};

/// Negative, equal to the length of a three-element Vec, and far past it.
const OUT_OF_RANGE: [i64; 3] = [-1, 3, 100_000_000];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Elem {
    Int,
    String,
    /// `(Vec String)`: an element that owns a heap graph.
    StringVec,
}

impl Elem {
    fn concrete(self) -> ConcreteType {
        match self {
            Elem::Int => ConcreteType::Int,
            Elem::String => ConcreteType::String,
            Elem::StringVec => ConcreteType::ADT(
                FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Vec")),
                vec![ConcreteType::String],
            ),
        }
    }
}

struct Probe {
    jit: Jit,
    func: FuncId,
    clif: String,
    /// The catalog's `vec-set-copy-*` entries, for locating their calls.
    copy_entries: Vec<FuncId>,
}

/// Build and finalize `probe(vec, idx, val) -> (Option (Vec elem))`: the
/// `vec-set` lowering over an owned source. Elements are scalars (`Int`),
/// always-heap (`String`) or owning (`(Vec String)`), each released through
/// the registry's canonical adapter and retained by a guarded increment.
fn build_probe(elem: Elem) -> Probe {
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT construction");
    let module = jit.jit_module();
    let ids = declare_intrinsics_generic(module).expect("declare intrinsics");
    let result = option_result(ids.alloc.expect("runtime/alloc"));
    let copy_entries = ["vec-set-copy-scalar", "vec-set-copy-counted"]
        .iter()
        .map(|name| ids.by_name[&cranelisp_types::Symbol::from(*name)])
        .collect();
    let module_path = ModuleFullPath::from("user");
    let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
    tables.insert(module_path.clone(), SymbolTable::new(module_path.clone()));
    let mut registry = crate::test_support::probe_glue_registry(module_path, &ids);
    let element = match registry
        .request_vec_elem_adapter(module, &tables, &elem.concrete(), Span::SYNTHETIC)
        .expect("element release adapter")
    {
        None => ElementPolicy::Scalar,
        Some(release) => ElementPolicy::Counted {
            retain: define_retain(module),
            release,
        },
    };

    let mut sig = module.make_signature();
    for _ in 0..3 {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));
    let func = module
        .declare_function("index_guard_probe", Linkage::Export, &sig)
        .expect("declare probe");

    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    let mut fctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let params = builder.block_params(entry).to_vec();
        let (vec_val, idx_val, new_val) = (params[0], params[1], params[2]);
        let set = emit_vec_set_cow_core(
            &mut builder,
            module,
            VecSetCow {
                vec_val,
                idx_val,
                new_val,
                element,
                result,
            },
            Span::SYNTHETIC,
        )
        .expect("emit vec-set lowering");
        builder.ins().return_(&[set]);
        builder.seal_all_blocks();
        builder.finalize();
    }
    let clif = ctx.func.display().to_string();
    module
        .define_function(func, &mut ctx)
        .expect("define probe");
    module.clear_context(&mut ctx);
    registry.finish().expect("every glue entry reached Defined");
    jit.finalize().expect("finalize probe");
    Probe {
        jit,
        func,
        clif,
        copy_entries,
    }
}

/// A guarded element increment `(i64) -> i64`, the counted copy entry's
/// retain function.
fn define_retain<M: Module>(module: &mut M) -> FuncId {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
    let id = module
        .declare_function("index_guard_probe_retain", Linkage::Local, &sig)
        .expect("declare retain");
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    let mut fctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let value = builder.block_params(entry)[0];
        crate::heap::emit_rc_inc_guarded(&mut builder, module, value);
        builder.ins().return_(&[value]);
        builder.finalize();
    }
    module.define_function(id, &mut ctx).expect("define retain");
    module.clear_context(&mut ctx);
    id
}

impl Probe {
    fn call(&self, vec: i64, idx: i64, val: i64) -> i64 {
        let code = self.jit.get_finalized_ptr(self.func);
        let f: extern "C" fn(i64, i64, i64) -> i64 = unsafe { std::mem::transmute(code) };
        f(vec, idx, val)
    }
}

fn int_vec(elems: &[i64]) -> i64 {
    elems.iter().fold(vec_new(0), |v, &e| vec_push_grow(v, e))
}

fn string(text: &str) -> i64 {
    crate::test_support::raw_string(text)
}

/// Read a heap value's reference count (`HeapHeader::RC_OFFSET`).
///
/// SAFETY: `ptr` must name a live heap allocation carrying a `HeapHeader`.
unsafe fn rc_of(ptr: i64) -> i64 {
    unsafe { *((ptr as *const u8).add(HeapHeader::RC_OFFSET as usize) as *const i64) }
}

fn string_vec(elems: &[&str]) -> i64 {
    elems
        .iter()
        .fold(vec_new(0), |v, e| vec_push_grow(v, string(e)))
}

/// Allocations minus deallocations made by `run`.
fn net_allocations(run: impl FnOnce()) -> isize {
    let allocs = cranelisp_intrinsics::alloc_count();
    let deallocs = cranelisp_intrinsics::dealloc_count();
    run();
    (cranelisp_intrinsics::alloc_count() - allocs) as isize
        - (cranelisp_intrinsics::dealloc_count() - deallocs) as isize
}

// spec: spec/12-runtime.md §12.7.2.1 — `vec-set` out of range yields `None`
// and consumes both owned arguments: a uniquely held `(Vec Int)` is torn down,
// at a negative index, at index = length and far past it.
#[test]
fn vec_set_out_of_range_is_none_and_releases_the_vector() {
    let probe = build_probe(Elem::Int);
    for idx in OUT_OF_RANGE {
        let net = net_allocations(|| {
            let result = probe.call(int_vec(&[10, 20, 30]), idx, 99);
            assert_eq!(take_option(result), None, "index {idx}");
        });
        assert_eq!(net, 0, "index {idx}: the vector is released");
    }
}

// spec: spec/12-runtime.md §12.7.2.1 — out of range with counted elements,
// the vector's teardown releases its elements and the new element is released
// through its type's canonical release; the run balances.
#[test]
fn vec_set_out_of_range_releases_both_owned_arguments_with_a_counted_element() {
    for elem in [Elem::String, Elem::StringVec] {
        let probe = build_probe(elem);
        for idx in OUT_OF_RANGE {
            let net = net_allocations(|| {
                let (source, new) = match elem {
                    Elem::String => (string_vec(&["a", "b", "c"]), string("z")),
                    _ => (
                        vec_push_grow(vec_new(0), string_vec(&["a"])),
                        string_vec(&["z"]),
                    ),
                };
                assert_eq!(take_option(probe.call(source, idx, new)), None);
            });
            assert_eq!(net, 0, "{elem:?} at index {idx}: both arguments released");
        }
    }
}

// spec: spec/12-runtime.md §12.7.2.1 (NEGATIVE) — out of range, a shared
// source loses only the reference the call consumed: the other owner's vector
// is unchanged and still live.
#[test]
fn vec_set_out_of_range_on_a_shared_source_leaves_it_unchanged_neg() {
    let probe = build_probe(Elem::Int);
    let source = int_vec(&[10, 20, 30]);
    crate::test_support::retain_block(source);
    assert_eq!(take_option(probe.call(source, 3, 99)), None);
    // SAFETY: `source` is live on the test's reference.
    assert_eq!(unsafe { rc_of(source) }, 1, "one reference consumed");
    assert_eq!(vec_len_for_test(source), 3);
    assert_eq!(vec_elem_for_test(source, 2), 30);
}

// spec: design/backend/backend.md §7.2, §7.3 — in range at count 1 the update
// is in place: the `Some` node holds the source vector itself, written.
#[test]
fn vec_set_at_count_one_updates_in_place() {
    let probe = build_probe(Elem::Int);
    let source = int_vec(&[10, 20, 30]);
    let updated = take_option(probe.call(source, 2, 99)).expect("in range is Some");
    assert_eq!(updated, source, "a uniquely held source is reused");
    assert_eq!(vec_elem_for_test(updated, 2), 99, "element written");
    assert_eq!(vec_elem_for_test(updated, 0), 10, "element kept");
}

// spec: design/backend/backend.md §7.2 (NEGATIVE) — in range at count 2 the
// update copies: the `Some` node holds a new vector and the original keeps its
// elements and its other reference.
#[test]
fn vec_set_at_count_two_copies_and_keeps_the_original_neg() {
    let probe = build_probe(Elem::Int);
    let source = int_vec(&[10, 20, 30]);
    crate::test_support::retain_block(source);
    let updated = take_option(probe.call(source, 1, 99)).expect("in range is Some");
    assert_ne!(updated, source, "a shared source is copied");
    assert_eq!(vec_elem_for_test(updated, 1), 99);
    assert_eq!(
        vec_elem_for_test(source, 1),
        20,
        "the original is unchanged"
    );
    // SAFETY: `source` is live on the test's reference.
    assert_eq!(unsafe { rc_of(source) }, 1, "the copy released its source");
}

// spec: spec/12-runtime.md §12.7.2.1 (NEGATIVE) — an in-range String write
// releases the old element once, stores the new one, and leaves the other
// elements' counts alone.
#[test]
fn in_place_vec_set_on_string_elements_writes_in_range_neg() {
    let probe = build_probe(Elem::String);
    let source = string_vec(&["a", "b", "c"]);
    let (kept, old) = (vec_elem_for_test(source, 0), vec_elem_for_test(source, 1));
    // The test's own reference keeps the old element live, so its release
    // shows as a count of one rather than a free.
    crate::test_support::retain_block(old);
    let new = string("z");
    let result = take_option(probe.call(source, 1, new)).expect("in range is Some");
    assert_eq!(vec_elem_for_test(result, 1), new, "new String stored");
    // SAFETY: `old` is live on the test's reference; `kept` and `new` are
    // held by `result`.
    let (old_rc, kept_rc, new_rc) = unsafe { (rc_of(old), rc_of(kept), rc_of(new)) };
    assert_eq!(old_rc, 1, "old String released exactly once");
    assert_eq!(kept_rc, 1, "untouched element keeps its count");
    assert_eq!(new_rc, 1, "new String's reference moves in unretained");
}

/// A one-element `(Vec String)` holding a fresh String. Returns `(vec, string)`.
fn one_string_vec(text: &str) -> (i64, i64) {
    let s = string(text);
    (vec_push_grow(vec_new(0), s), s)
}

// spec: design/backend/uniform-counting.md §3.4 item 5 — the in-place arm
// releases an overwritten element that owns a heap graph through the element
// type's canonical glue, so the last reference to `["old"]` discharges "old".
// S123 U-11 (review R1): a bare decrement freed the inner Vec's box and
// stranded its String, which this cell observed as "old" left at count 2.
#[test]
fn in_place_vec_set_releases_an_owning_old_element_through_its_glue() {
    let probe = build_probe(Elem::StringVec);
    let (old_inner, old_string) = one_string_vec("old");
    let source = vec_push_grow(vec_new(0), old_inner);
    // The test's own reference keeps "old" observable after the teardown.
    crate::test_support::retain_block(old_string);
    let (new_inner, _) = one_string_vec("new");
    let result = take_option(probe.call(source, 0, new_inner)).expect("in range is Some");
    assert_eq!(result, source, "a uniquely held source updates in place");
    assert_eq!(
        vec_elem_for_test(result, 0),
        new_inner,
        "new element stored"
    );
    // SAFETY: `old_string` is live on the test's reference.
    let old_rc = unsafe { rc_of(old_string) };
    assert_eq!(
        old_rc, 1,
        "the old inner Vec's teardown must release its String exactly once"
    );
}

// spec: design/backend/uniform-counting.md §3.4 item 5 (NEGATIVE) — an
// overwritten element that is still shared is decremented, not torn down: its
// contents keep their count and the element stays live for its other owner.
#[test]
fn in_place_vec_set_keeps_a_shared_old_element_live_neg() {
    let probe = build_probe(Elem::StringVec);
    let (old_inner, old_string) = one_string_vec("old");
    let source = vec_push_grow(vec_new(0), old_inner);
    // A second owner of the old inner Vec.
    crate::test_support::retain_block(old_inner);
    let (new_inner, _) = one_string_vec("new");
    take_option(probe.call(source, 0, new_inner)).expect("in range is Some");
    // SAFETY: `old_inner` is live on the second owner's reference, and it
    // holds `old_string`.
    let (inner_rc, string_rc) = unsafe { (rc_of(old_inner), rc_of(old_string)) };
    assert_eq!(inner_rc, 1, "the shared old element loses one reference");
    assert_eq!(string_rc, 1, "its contents are untouched");
    assert_eq!(vec_len_for_test(old_inner), 1, "and still readable");
}

// ---------------------------------------------------------------------------
// Structure: the guard opens the lowering in every case.
// ---------------------------------------------------------------------------

/// Assert the guard shape: the entry block loads the length, compares the
/// index below zero and at or above it, and branches. The entry block
/// performs no call and no store, so the element write and every helper call
/// sit behind the guard. The out-of-range arm reaches no copy entry.
fn assert_guard_opens(probe: &Probe, what: &str) {
    let clif = &probe.clif;
    let blocks = clif_blocks(clif);
    let (_, entry) = &blocks[0];
    let has = |needle: &str| entry.iter().any(|l| l.contains(needle));
    assert!(
        has("load.i64") && has("icmp slt") && has("icmp sge") && has("bor"),
        "{what}: the entry block must compare the index with zero and the loaded \
         length\n{clif}"
    );
    assert!(
        !entry
            .iter()
            .any(|l| l.contains("call ") || l.contains("store.")),
        "{what}: nothing may call or store before the guard branches\n{clif}"
    );
    let brif = entry.last().expect("entry terminator");
    let taken = brif
        .strip_prefix("brif ")
        .and_then(|rest| rest.split(", ").nth(1))
        .map(|t| t.split('(').next().unwrap_or(t).to_string())
        .unwrap_or_else(|| panic!("{what}: the entry block must end in the guard's brif\n{clif}"));
    let (_, out_of_range) = blocks
        .iter()
        .find(|(label, _)| *label == taken)
        .expect("taken block");
    for &copy in &probe.copy_entries {
        let Some(copy_ref) = crate::test_support::clif_func_refs(clif, copy)
            .into_iter()
            .next()
        else {
            continue;
        };
        assert!(
            !out_of_range
                .iter()
                .any(|l| l.contains(&format!("call {copy_ref}("))),
            "{what}: the out-of-range arm must not reach a copy entry\n{clif}"
        );
    }
}

// spec: design/backend/backend.md §7.2 — the guard precedes the element store
// and the copy-entry call, for scalar and counted elements.
#[test]
fn guard_opens_every_vec_set_lowering() {
    for elem in [Elem::Int, Elem::String] {
        assert_guard_opens(&build_probe(elem), &format!("{elem:?}"));
    }
}

// spec: design/backend/uniform-counting.md §2 (rule U2) — the lowering keeps
// the rc probe and both arms: in place at count 1, a copy call otherwise.
#[test]
fn the_vec_set_lowering_probes_and_keeps_both_arms() {
    let probe = build_probe(Elem::Int);
    let copy_ref = clif_func_ref(&probe.clif, probe.copy_entries[0]);
    assert!(
        probe.clif.contains("icmp eq")
            && probe.clif.contains("store.")
            && probe.clif.contains(&format!("call {copy_ref}(")),
        "{}",
        probe.clif
    );
}

// ---------------------------------------------------------------------------
// vec-get: the robust read's emission.
// ---------------------------------------------------------------------------

/// `vec-get` over String elements, rendered without finalizing.
fn vec_get_clif() -> String {
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT construction");
    let module = jit.jit_module();
    let ids = declare_intrinsics_generic(module).expect("declare intrinsics");
    let result = option_result(ids.alloc.expect("runtime/alloc"));
    let mut ctx = module.make_context();
    ctx.func.signature.params.push(AbiParam::new(types::I64));
    ctx.func.signature.params.push(AbiParam::new(types::I64));
    ctx.func.signature.returns.push(AbiParam::new(types::I64));
    let mut fctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let (vec_val, idx_val) = (
        builder.block_params(entry)[0],
        builder.block_params(entry)[1],
    );
    let got = emit_vec_get_core(
        &mut builder,
        module,
        result,
        crate::heap::HeapCategory::AlwaysHeap,
        vec_val,
        idx_val,
        Span::SYNTHETIC,
    )
    .expect("emit vec-get");
    builder.ins().return_(&[got]);
    builder.finalize();
    ctx.func.display().to_string()
}

/// A whole-function byte pin of `vec_get_clif()`. It covers the guard, the
/// element load and retain, the `Some` node's construction and the `None`
/// tag, so any intended change to `vec-get` emission re-baselines it. Last
/// re-baselined when the read became robust (S126).
const VEC_GET_CLIF: &str = r#"function u0:0(i64, i64) -> i64 system_v {
    sig0 = (i64) -> i64 system_v
    fn0 = u0:0 sig0

block0(v0: i64, v1: i64):
    v2 = load.i64 notrap aligned v0+16
    v3 = iconst.i64 0
    v4 = icmp slt v1, v3  ; v3 = 0
    v5 = icmp sge v1, v2
    v6 = bor v4, v5
    brif v6, block2, block1

block1:
    v8 = load.i64 notrap aligned v0+32
    v9 = iconst.i64 8
    v10 = imul.i64 v1, v9  ; v9 = 8
    v11 = iadd v8, v10
    v12 = load.i64 notrap aligned v11
    v13 = iadd_imm v12, 8
    v14 = iconst.i64 1
    v15 = atomic_rmw.i64 add v13, v14  ; v14 = 1
    v16 = iconst.i64 16
    v17 = call fn0(v16)  ; v16 = 16
    v18 = iconst.i64 1
    store notrap aligned v18, v17+16  ; v18 = 1
    store notrap aligned v12, v17+24
    jump block3(v17)

block2:
    v19 = iconst.i64 0
    jump block3(v19)  ; v19 = 0

block3(v7: i64):
    return v7
}
"#;

// spec: design/backend/backend.md §7.2 — the guard branches out of range to
// the failure tag; in range, the element is duplicated and moved into a
// success node; both arms join. No panic is called.
#[test]
fn vec_get_emission_is_pinned() {
    assert_eq!(vec_get_clif(), VEC_GET_CLIF);
}
