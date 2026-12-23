//! The closure free path through the drain
//! (`design/backend/transitive-drop-glue.md` §3.5.1, §10 row "Closure free
//! path deferral").
//!
//! The executing pair releases a 10^6-deep chain of closures, each capturing
//! the last, on a 256 KiB thread in a child process; the planted child calls
//! the closure discharge directly and must exhaust that stack. Exhaustion is
//! read from the Rust runtime's report naming the release thread, which it
//! prints only for a fault in that thread's guard page; the same plant on a
//! short chain must release cleanly.

use cranelift::prelude::*;
use cranelift_module::{FuncId, FuncOrDataId, Linkage, Module};
use dashmap::DashMap;

use cranelisp_intrinsics::alloc::HeapClosure;
use cranelisp_types::{ConcreteType, ModuleFullPath, Span, SymbolTable};

use crate::compiler::control_flow::{CaptureRelease, emit_capture_dec_into};
use crate::compiler::{LocalFunction, local_function_name};
use crate::drop_glue::DropGlueRegistry;
use crate::heap;
use crate::test_child;
use crate::test_support::clif_fn_operands;

fn fn_type(arg: ConcreteType) -> ConcreteType {
    ConcreteType::Fn(vec![arg], Box::new(ConcreteType::Int))
}

fn tables() -> DashMap<ModuleFullPath, SymbolTable> {
    let user = ModuleFullPath::from("user");
    let tables = DashMap::new();
    tables.insert(user.clone(), SymbolTable::new(user));
    tables
}

fn func_named<M: Module>(module: &M, name: &str) -> FuncId {
    match module.get_name(name) {
        Some(FuncOrDataId::Func(id)) => id,
        other => panic!("{name}: {other:?}"),
    }
}

/// Define a capture envelope releasing capture 0 as a closure box, the
/// production `ClosureBox` arm, and return its id and CLIF.
fn define_envelope<M: Module>(module: &mut M, dealloc: FuncId) -> (FuncId, String) {
    let name = local_function_name(LocalFunction::ClosureCaptureGlue {
        disc: "closure_deferral_tests",
        span: Span::SYNTHETIC,
    });
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(types::I64));
    let id = module
        .declare_function(&name, Linkage::Local, &sig)
        .expect("declare envelope");
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let closure = builder.block_params(entry)[0];
    let capture = heap::heap_load(&mut builder, closure, HeapClosure::capture_offset(0));
    emit_capture_dec_into(
        &mut builder,
        module,
        CaptureRelease::ClosureBox,
        capture,
        dealloc,
        Span::SYNTHETIC,
    )
    .expect("capture release");
    builder.ins().return_(&[]);
    builder.seal_all_blocks();
    builder.finalize();
    let clif = ctx.func.display().to_string();
    module
        .define_function(id, &mut ctx)
        .expect("define envelope");
    (id, clif)
}

struct Fixture {
    module: cranelift_object::ObjectModule,
    registry: DropGlueRegistry,
    dealloc: FuncId,
    drain: u32,
}

fn fixture() -> Fixture {
    let mut module = crate::test_support::make_object_module();
    let ids = crate::jit::declare_intrinsics_generic(&mut module).expect("declare intrinsics");
    let dealloc = ids.dealloc.expect("runtime/dealloc declared");
    let drain = func_named(&module, "runtime/drain_discharge").as_u32();
    Fixture {
        module,
        registry: DropGlueRegistry::new(ModuleFullPath::from("user"), dealloc),
        dealloc,
        drain,
    }
}

impl Fixture {
    fn glue_clif(&mut self, ty: ConcreteType) -> String {
        let id = self
            .registry
            .request_if_owning(&mut self.module, &tables(), ty, Span::SYNTHETIC)
            .expect("glue request")
            .expect("a closure owns its box");
        self.registry.body_clif(id).expect("defined").to_string()
    }

    fn closure_discharge(&self) -> u32 {
        func_named(
            &self.module,
            &local_function_name(LocalFunction::ClosureDischarge),
        )
        .as_u32()
    }
}

// spec: design/backend/transitive-drop-glue.md §3.5.1 "The closure free path"
// — a box with a glue pointer goes to the drain with the closure discharge; a
// box with none is freed in place; the glue is not called from this frame.
#[test]
fn a_closure_box_with_glue_goes_to_the_drain_with_the_closure_discharge() {
    let mut f = fixture();
    let clif = f.glue_clif(fn_type(ConcreteType::Int));
    assert_eq!(
        clif_fn_operands(&clif, "call"),
        vec![f.drain, f.dealloc.as_u32()],
        "the drain for a box with glue, the free for one without\n{clif}"
    );
    assert_eq!(
        clif_fn_operands(&clif, "func_addr.i64"),
        vec![f.closure_discharge()],
        "{clif}"
    );
    assert!(!clif.contains("call_indirect"), "{clif}");
}

// spec: design/backend/transitive-drop-glue.md §3.5.2 — the closure discharge
// is one function per compilation, shared by every closure release site.
#[test]
fn two_closure_release_sites_share_one_closure_discharge() {
    let mut f = fixture();
    let first = f.glue_clif(fn_type(ConcreteType::Int));
    let second = f.glue_clif(fn_type(ConcreteType::String));
    let (_, envelope) = define_envelope(&mut f.module, f.dealloc);
    let discharge = f.closure_discharge();
    for clif in [&first, &second, &envelope] {
        assert_eq!(
            clif_fn_operands(clif, "func_addr.i64"),
            vec![discharge],
            "{clif}"
        );
    }
}

// spec: design/backend/transitive-drop-glue.md §10 (NEGATIVE) — the capture
// envelope's `ClosureBox` arm calls no envelope directly: it has no indirect
// call, only the drain or the free.
#[test]
fn the_closure_box_arm_calls_no_envelope_directly_neg() {
    let mut f = fixture();
    let (_, clif) = define_envelope(&mut f.module, f.dealloc);
    assert!(!clif.contains("call_indirect"), "{clif}");
    assert_eq!(
        clif_fn_operands(&clif, "call"),
        vec![f.drain, f.dealloc.as_u32()],
        "{clif}"
    );
}

// ── executing: a 10^6-deep closure chain on a small stack ─────────────────

const DEPTH: usize = 1_000_000;
const SHORT: usize = 1_000;
const CHILD: &str = "child_deep_closure_chain_release";
/// The release thread's name, which the runtime's overflow report carries.
const RELEASE_THREAD: &str = "deep-release";
/// The runtime's report reads `thread '<name>' (<id>) has overflowed its stack`.
fn overflowed_release_thread(stderr: &str) -> bool {
    stderr.lines().any(|line| {
        line.starts_with(&format!("thread '{RELEASE_THREAD}' "))
            && line.ends_with("has overflowed its stack")
    })
}

/// Allocate a closure box with `glue` and, when given, one capture.
fn closure_box(glue: usize, capture: Option<i64>) -> i64 {
    let captures = usize::from(capture.is_some());
    let base = cranelisp_intrinsics::alloc_with_rc(HeapClosure::payload_size(captures));
    // SAFETY: `base` is a fresh zeroed block with room for the closure words
    // and `captures` captures.
    unsafe {
        *(base.add(HeapClosure::DROP_GLUE_PTR_OFFSET as usize) as *mut i64) = glue as i64;
        if let Some(c) = capture {
            *(base.add(HeapClosure::capture_offset(0) as usize) as *mut i64) = c;
        }
    }
    base as i64
}

/// Release a closure chain `DEPTH` boxes deep (the `DEPTH` argument) through
/// generated `Fn` glue on a 256 KiB thread, with the plant set when
/// `PLANT=direct`.
#[test]
fn child_deep_closure_chain_release() {
    if !test_child::selected(CHILD) {
        return;
    }
    if test_child::arg::<String>("PLANT") == "direct" {
        crate::drop_glue::DIRECT_DISCHARGE_PLANT.store(true, std::sync::atomic::Ordering::SeqCst);
    }
    let depth: usize = test_child::arg("DEPTH");
    let ty = fn_type(ConcreteType::Int);
    let mut jit = crate::jit::Jit::new_with_symbols(&[]).expect("JIT construction");
    let (glue, envelope) = {
        use crate::CodeFinalizer;
        let module = jit.jit_module();
        let ids = crate::jit::declare_intrinsics_generic(module).expect("declare intrinsics");
        let dealloc = ids.dealloc.expect("dealloc");
        let mut registry = DropGlueRegistry::new(ModuleFullPath::from("user"), dealloc);
        let glue = registry
            .request_if_owning(module, &tables(), ty.clone(), Span::SYNTHETIC)
            .expect("glue request")
            .expect("a closure owns its box");
        let (envelope, _) = define_envelope(module, dealloc);
        registry.finish().expect("every entry Defined");
        module.finalize_for_code_read().expect("finalize");
        let address = |id| module.try_get_finalized_function(id).expect("JIT address") as usize;
        (address(glue), address(envelope))
    };
    let mut chain = closure_box(0, None);
    for _ in 0..depth {
        chain = closure_box(envelope, Some(chain));
    }
    let freed = cranelisp_intrinsics::dealloc_count();
    std::thread::Builder::new()
        .name(RELEASE_THREAD.into())
        .stack_size(256 * 1024)
        .spawn(move || {
            let glue: extern "C" fn(i64) =
                // SAFETY: `glue` is finalized `Fn` glue, kept mapped by `jit`
                // until this thread is joined; `chain` is a count-1 closure box.
                unsafe { std::mem::transmute(glue) };
            glue(chain);
        })
        .expect("spawn")
        .join()
        .expect("release thread");
    assert_eq!(cranelisp_intrinsics::dealloc_count() - freed, depth + 1);
    drop(jit);
    println!("released {depth}");
}

fn deep_chain_release(plant: &str, depth: usize) -> test_child::Ending {
    let path = test_child::child_path(module_path!(), CHILD);
    test_child::run(
        &path,
        &[("PLANT", plant.to_string()), ("DEPTH", depth.to_string())],
    )
}

fn released(ending: &test_child::Ending, depth: usize) -> bool {
    ending.code == Some(0) && ending.stdout.contains(&format!("released {depth}"))
}

// spec: design/backend/transitive-drop-glue.md §3.5.5 — releasing a closure
// chain does not grow the stack with its depth.
#[test]
fn a_deep_closure_chain_releases_on_a_small_stack() {
    let ending = deep_chain_release("none", DEPTH);
    assert!(
        released(&ending, DEPTH),
        "exit {:?}\nstdout:\n{}\nstderr:\n{}",
        ending.code,
        ending.stdout,
        ending.stderr
    );
}

// spec: design/backend/transitive-drop-glue.md §3.5.5 (detection proof) — with
// the closure discharge called directly, the same release overflows the
// release thread's stack; on a short chain the planted call releases every
// box, so the overflow is depth, not a bad call.
#[test]
fn the_direct_closure_discharge_plant_exhausts_the_small_stack() {
    let short = deep_chain_release("direct", SHORT);
    assert!(
        released(&short, SHORT),
        "the planted release of a short chain completes\nexit {:?}\nstderr:\n{}",
        short.code,
        short.stderr
    );
    let deep = deep_chain_release("direct", DEPTH);
    assert!(
        deep.code.is_none() && overflowed_release_thread(&deep.stderr),
        "the planted deep release overflows the release thread's stack\n\
         exit {:?}\nstdout:\n{}\nstderr:\n{}",
        deep.code,
        deep.stdout,
        deep.stderr
    );
}
