//! Release at any depth through the drain: `drop<T>` and `discharge<T>`
//! (`design/backend/transitive-drop-glue.md` §3.5, §10 row "`drop_glue`
//! deferral").
//!
//! The CLIF cells read the bodies the registry defined and name each callee by
//! its `FuncId`. The executing pair releases a 10^6-cell list on a thread with
//! a 256 KiB stack in a child process; the planted child calls `discharge<T>`
//! from `drop<T>`'s frame, as the glue did before the drain, and must exhaust
//! that stack. Exhaustion is read from the Rust runtime's report naming the
//! release thread, which it prints only for a fault in that thread's guard
//! page; the same plant on a short list must release cleanly.

use cranelift_module::{FuncId, FuncOrDataId, Module};
use dashmap::DashMap;

use cranelisp_types::{ConcreteType, FQTypeName, ModuleFullPath, Span, SymbolTable, Type};

use super::{DefinitionState, DropGlueRegistry};
use crate::test_child;
use crate::test_support::{clif_fn_operands, install_adt_fixture};

fn user() -> ModuleFullPath {
    ModuleFullPath::from("user")
}

fn adt(name: &FQTypeName) -> ConcreteType {
    ConcreteType::ADT(name.clone(), vec![])
}

fn vec_of(elem: ConcreteType) -> ConcreteType {
    ConcreteType::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), "Vec".into()),
        vec![elem],
    )
}

struct Types {
    tables: DashMap<ModuleFullPath, SymbolTable>,
    /// `L = Nil | (Cons [Int L])`: recursive through its last field.
    list: ConcreteType,
    /// `Box = (MkBox [String])`.
    boxed: ConcreteType,
    /// `P = (MkP [String Box])`: two owning fields of distinct types.
    pair: ConcreteType,
    /// `S = (MkS [Int])`: a constructor with fields, none owning.
    scalar: ConcreteType,
}

fn types() -> Types {
    let module = user();
    let mut table = SymbolTable::new(module.clone());
    let list_name = FQTypeName::new(module.clone(), "L".into());
    let list = install_adt_fixture(
        &mut table,
        &module,
        "L",
        &[],
        vec![
            ("Nil", 0, vec![], vec![]),
            (
                "Cons",
                1,
                vec![Type::Int, Type::ADT(list_name, vec![])],
                vec![],
            ),
        ],
    );
    let boxed = install_adt_fixture(
        &mut table,
        &module,
        "Box",
        &[],
        vec![("MkBox", 0, vec![Type::String], vec![])],
    );
    let pair = install_adt_fixture(
        &mut table,
        &module,
        "P",
        &[],
        vec![(
            "MkP",
            0,
            vec![Type::String, Type::ADT(boxed.clone(), vec![])],
            vec![],
        )],
    );
    let scalar = install_adt_fixture(
        &mut table,
        &module,
        "S",
        &[],
        vec![("MkS", 0, vec![Type::Int], vec![])],
    );
    let tables = DashMap::new();
    tables.insert(module, table);
    Types {
        tables,
        list: adt(&list),
        boxed: adt(&boxed),
        pair: adt(&pair),
        scalar: adt(&scalar),
    }
}

/// An object module with the catalog declared, and a registry over it.
struct Fixture {
    module: cranelift_object::ObjectModule,
    registry: DropGlueRegistry,
    drain: u32,
    dealloc: u32,
}

fn fixture() -> Fixture {
    let mut module = crate::test_support::make_object_module();
    let ids = crate::jit::declare_intrinsics_generic(&mut module).expect("declare intrinsics");
    let dealloc = ids.dealloc.expect("runtime/dealloc declared");
    let Some(FuncOrDataId::Func(drain)) = module.get_name("runtime/drain_discharge") else {
        panic!("the catalog declares runtime/drain_discharge");
    };
    Fixture {
        module,
        registry: DropGlueRegistry::new(user(), dealloc),
        drain: drain.as_u32(),
        dealloc: dealloc.as_u32(),
    }
}

impl Fixture {
    fn glue(&mut self, types: &Types, ty: &ConcreteType) -> FuncId {
        self.registry
            .request_if_owning(&mut self.module, &types.tables, ty.clone(), Span::SYNTHETIC)
            .expect("glue request")
            .expect("the type owns heap")
    }

    fn clif(&self, id: FuncId) -> &str {
        self.registry
            .body_clif(id)
            .expect("a body the registry defined")
    }
}

// spec: design/backend/transitive-drop-glue.md §3.5.1 steps 1–2 — `drop<T>`'s
// final branch hands the block and `discharge<T>`'s address to the drain once,
// and calls no glue and frees nothing itself.
#[test]
fn an_owning_adt_final_branch_calls_the_drain_with_its_discharge() {
    let types = types();
    let mut f = fixture();
    let glue = f.glue(&types, &types.list);
    let discharge = f
        .registry
        .discharge_of(&types.list)
        .expect("an ADT with an owning field defers");
    let clif = f.clif(glue);
    assert_eq!(
        clif_fn_operands(clif, "call"),
        vec![f.drain],
        "the final branch's only call is the drain\n{clif}"
    );
    assert_eq!(
        clif_fn_operands(clif, "func_addr.i64"),
        vec![discharge.as_u32()],
        "the drain is handed discharge<T>\n{clif}"
    );
    assert!(clif.contains("fence"), "the final branch fences\n{clif}");
    assert_eq!(clif.matches("atomic_rmw").count(), 1, "{clif}");
}

// spec: design/backend/transitive-drop-glue.md §3.5.1 step 3, §3.5.2 — a
// recursive type's `discharge<T>` releases its owning field through `drop<T>`,
// never by calling itself, then frees, with no count operation on the block.
#[test]
fn a_recursive_discharge_calls_drop_never_itself() {
    let types = types();
    let mut f = fixture();
    let glue = f.glue(&types, &types.list);
    let discharge = f
        .registry
        .discharge_of(&types.list)
        .expect("an ADT with an owning field defers");
    let clif = f.clif(discharge);
    assert_eq!(
        clif_fn_operands(clif, "call"),
        vec![glue.as_u32(), f.dealloc],
        "drop<L> on the tail, then the free\n{clif}"
    );
    assert!(clif_fn_operands(clif, "func_addr.i64").is_empty(), "{clif}");
    assert!(!clif.contains("atomic_rmw"), "no count operation\n{clif}");
}

// spec: design/backend/transitive-drop-glue.md §3.5.1 "Order of fields" — a
// constructor's owning fields are released last to first.
#[test]
fn a_discharge_releases_owning_fields_last_to_first() {
    let types = types();
    let mut f = fixture();
    f.glue(&types, &types.pair);
    let string = f.glue(&types, &ConcreteType::String);
    let boxed = f.glue(&types, &types.boxed);
    let discharge = f.registry.discharge_of(&types.pair).expect("P defers");
    assert_eq!(
        clif_fn_operands(f.clif(discharge), "call"),
        vec![boxed.as_u32(), string.as_u32(), f.dealloc],
        "{}",
        f.clif(discharge)
    );
}

// spec: design/backend/transitive-drop-glue.md §3.5.1 "Which shapes defer" —
// `String`, an ADT whose fields are all scalar and the `Vec` shape free in
// place: no discharge, no drain call.
#[test]
fn shapes_that_own_no_child_free_in_place() {
    let types = types();
    let mut f = fixture();
    for ty in [
        ConcreteType::String,
        types.scalar.clone(),
        vec_of(ConcreteType::Int),
        vec_of(ConcreteType::String),
    ] {
        let glue = f.glue(&types, &ty);
        assert_eq!(f.registry.discharge_of(&ty), None, "{ty:?}");
        let clif = f.clif(glue);
        assert!(
            !clif_fn_operands(clif, "call").contains(&f.drain),
            "{ty:?} does not defer\n{clif}"
        );
    }
    for ty in [ConcreteType::String, types.scalar.clone()] {
        let glue = f.glue(&types, &ty);
        let clif = f.clif(glue);
        assert!(
            clif_fn_operands(clif, "call").contains(&f.dealloc),
            "{ty:?} frees in place\n{clif}"
        );
        assert!(clif_fn_operands(clif, "func_addr.i64").is_empty(), "{clif}");
    }
}

// spec: design/backend/transitive-drop-glue.md §3.5.2 (NEGATIVE) — nothing but
// `drop<T>` takes a discharge's address, and no body calls a discharge.
#[test]
fn only_drop_takes_a_discharges_address_neg() {
    let types = types();
    let mut f = fixture();
    let roots = [
        types.list.clone(),
        types.pair.clone(),
        vec_of(types.list.clone()),
        ConcreteType::Fn(vec![types.list.clone()], Box::new(ConcreteType::Int)),
    ];
    for ty in &roots {
        f.glue(&types, ty);
    }
    let discharges: Vec<(u32, u32)> = f
        .registry
        .entries
        .keys()
        .filter_map(|ty| {
            let discharge = f.registry.discharge_of(ty)?;
            Some((discharge.as_u32(), f.registry.entries[ty].func_id.as_u32()))
        })
        .collect();
    assert_eq!(discharges.len(), 3, "L, P and Box defer: {discharges:?}");
    for (id, clif) in &f.registry.bodies {
        for target in clif_fn_operands(clif, "func_addr.i64") {
            if let Some((_, owner)) = discharges.iter().find(|(d, _)| *d == target) {
                assert_eq!(
                    id.as_u32(),
                    *owner,
                    "only drop<T> names discharge<T>\n{clif}"
                );
            }
        }
        for target in clif_fn_operands(clif, "call") {
            assert!(
                !discharges.iter().any(|(d, _)| *d == target),
                "no body calls a discharge\n{clif}"
            );
        }
    }
}

// spec: design/backend/transitive-drop-glue.md §3.5.2 (NEGATIVE) — an entry is
// Defined only with its discharge defined: `finish()` rejects a deferring entry
// left mid-definition, and a completed one is a defined local function.
#[test]
fn finish_rejects_an_entry_whose_discharge_is_not_defined_neg() {
    let types = types();
    let mut f = fixture();
    f.glue(&types, &types.list);
    let discharge = f.registry.discharge_of(&types.list).expect("L defers");
    assert!(f.registry.body_clif(discharge).is_some(), "defined");
    assert_eq!(
        f.module.declarations().get_function_decl(discharge).linkage,
        cranelift_module::Linkage::Local
    );
    f.registry.entries.get_mut(&types.list).unwrap().state = DefinitionState::Defining;
    let err = f.registry.finish().unwrap_err();
    assert!(
        err.to_string().contains("did not reach Defined state"),
        "{err}"
    );
}

// ── executing: a 10^6-cell list on a small stack ──────────────────────────

const CELLS: usize = 1_000_000;
const SHORT: usize = 1_000;
const CHILD: &str = "child_deep_list_release";
/// The release thread's name, which the runtime's overflow report carries.
const RELEASE_THREAD: &str = "deep-release";
/// The runtime's report reads `thread '<name>' (<id>) has overflowed its stack`.
fn overflowed_release_thread(stderr: &str) -> bool {
    stderr.lines().any(|line| {
        line.starts_with(&format!("thread '{RELEASE_THREAD}' "))
            && line.ends_with("has overflowed its stack")
    })
}

/// Release a `CELLS`-cell `L` (the `CELLS` argument) through generated glue
/// on a 256 KiB thread, with the plant set when `PLANT=direct`.
#[test]
fn child_deep_list_release() {
    if !test_child::selected(CHILD) {
        return;
    }
    if test_child::arg::<String>("PLANT") == "direct" {
        super::DIRECT_DISCHARGE_PLANT.store(true, std::sync::atomic::Ordering::SeqCst);
    }
    let cells: usize = test_child::arg("CELLS");
    let types = types();
    let mut jit = crate::jit::Jit::new_with_symbols(&[]).expect("JIT construction");
    let address = {
        let module = jit.jit_module();
        let ids = crate::jit::declare_intrinsics_generic(module).expect("declare intrinsics");
        let mut registry = DropGlueRegistry::new(user(), ids.dealloc.expect("dealloc"));
        registry
            .request_if_owning(module, &types.tables, types.list.clone(), Span::SYNTHETIC)
            .expect("glue request");
        let ids = registry.finish().expect("every entry Defined");
        use crate::CodeFinalizer;
        module.finalize_for_code_read().expect("finalize");
        crate::project_drop_glues(&*module, ids)[&types.list]
            .jit_address
            .expect("a JIT glue address")
    };
    // `Nil` is its tag word, 0.
    let mut list = 0i64;
    for i in 0..cells {
        let fields = [i as i64, list];
        list = cranelisp_intrinsics::alloc::cranelisp_alloc_with_tag(1, 2, fields.as_ptr());
    }
    let freed = cranelisp_intrinsics::dealloc_count();
    std::thread::Builder::new()
        .name(RELEASE_THREAD.into())
        .stack_size(256 * 1024)
        .spawn(move || {
            let glue: extern "C" fn(i64) =
                // SAFETY: `address` is finalized `drop<L>`, kept mapped by `jit`
                // until this thread is joined; `list` is a count-1 `L` block.
                unsafe { std::mem::transmute(address) };
            glue(list);
        })
        .expect("spawn")
        .join()
        .expect("release thread");
    assert_eq!(cranelisp_intrinsics::dealloc_count() - freed, cells);
    drop(jit);
    println!("released {cells}");
}

fn deep_list_release(plant: &str, cells: usize) -> test_child::Ending {
    let path = test_child::child_path(module_path!(), CHILD);
    test_child::run(
        &path,
        &[("PLANT", plant.to_string()), ("CELLS", cells.to_string())],
    )
}

fn released(ending: &test_child::Ending, cells: usize) -> bool {
    ending.code == Some(0) && ending.stdout.contains(&format!("released {cells}"))
}

// spec: design/backend/transitive-drop-glue.md §3.5.5 — release through
// generated glue does not grow the stack with the value's depth.
#[test]
fn a_deep_list_releases_on_a_small_stack() {
    let ending = deep_list_release("none", CELLS);
    assert!(
        released(&ending, CELLS),
        "exit {:?}\nstdout:\n{}\nstderr:\n{}",
        ending.code,
        ending.stdout,
        ending.stderr
    );
}

// spec: design/backend/transitive-drop-glue.md §3.5.5 (detection proof) — the
// same release with `drop<T>` calling `discharge<T>` directly overflows the
// release thread's stack, so the cell above can fail; on a short list the
// planted call releases every cell, so the overflow is depth, not a bad call.
#[test]
fn the_direct_discharge_plant_exhausts_the_small_stack() {
    let short = deep_list_release("direct", SHORT);
    assert!(
        released(&short, SHORT),
        "the planted release of a short list completes\nexit {:?}\nstderr:\n{}",
        short.code,
        short.stderr
    );
    let deep = deep_list_release("direct", CELLS);
    assert!(
        deep.code.is_none() && overflowed_release_thread(&deep.stderr),
        "the planted deep release overflows the release thread's stack\n\
         exit {:?}\nstdout:\n{}\nstderr:\n{}",
        deep.code,
        deep.stdout,
        deep.stderr
    );
}
