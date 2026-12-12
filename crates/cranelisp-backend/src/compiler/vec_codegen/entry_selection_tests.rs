//! The Vec entries a site calls follow its element policy
//! (`design/backend/compile-to-module.md` §18.3, §18.6): a scalar element
//! takes the scalar copy and teardown entries with no element function; a
//! counted element takes the counted entries with its retain or release
//! adapter. Each probe runs in the JIT over the production runtime, and the
//! allocations it makes balance once every vector is released.

use cranelift::prelude::*;
use cranelift_module::{FuncId, Linkage, Module};
use dashmap::DashMap;

use cranelisp_types::{ConcreteType, ModuleFullPath, Span, SymbolTable};

use super::{
    ElementPolicy, VecSetCow, emit_vec_push_cow_core, emit_vec_rc_dec_with_drop,
    emit_vec_set_cow_core,
};
use crate::jit::{FarCallModule, Jit, declare_intrinsics_generic};
use crate::test_support::{clif_func_refs, raw_string, raw_vec_new, raw_vec_push};

#[derive(Clone, Copy, Debug)]
enum Op {
    Set,
    Push,
    Release,
}

struct Probe {
    jit: Jit,
    func: FuncId,
    clif: String,
}

/// The catalog declaration of `name` in `module`.
fn entry(module: &FarCallModule, name: &str) -> FuncId {
    match module.get_name(name) {
        Some(cranelift_module::FuncOrDataId::Func(id)) => id,
        other => panic!("{name} is not declared ({other:?})"),
    }
}

/// A probe `(vec, idx, elem) -> vec` that lowers `op` for elements of `elem`,
/// with the policy the registry's release adapter and a guarded retain give.
fn build(op: Op, elem: ConcreteType) -> Probe {
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT construction");
    let module = jit.far_call_module();
    let ids = declare_intrinsics_generic(module).expect("declare intrinsics");
    let result = crate::test_support::option_result(ids.alloc.expect("runtime/alloc"));
    let path = ModuleFullPath::from("user");
    let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
    tables.insert(path.clone(), SymbolTable::new(path.clone()));
    let mut registry = crate::test_support::probe_glue_registry(path, &ids);
    let element = match registry
        .request_vec_elem_adapter(module, &tables, &elem, Span::SYNTHETIC)
        .expect("element adapter")
    {
        None => ElementPolicy::Scalar,
        Some(release) => ElementPolicy::Counted {
            retain: define_retain(module),
            release,
        },
    };

    let mut sig = module.make_signature();
    sig.params.extend([AbiParam::new(types::I64); 3]);
    sig.returns.push(AbiParam::new(types::I64));
    let func = module
        .declare_function("entry_selection_probe", Linkage::Export, &sig)
        .expect("declare probe");
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    let mut fctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let block = builder.create_block();
        builder.append_block_params_for_function_params(block);
        builder.switch_to_block(block);
        builder.seal_block(block);
        let p = builder.block_params(block).to_vec();
        let result = match op {
            Op::Set => emit_vec_set_cow_core(
                &mut builder,
                module,
                VecSetCow {
                    vec_val: p[0],
                    idx_val: p[1],
                    new_val: p[2],
                    element,
                    result,
                },
                Span::SYNTHETIC,
            )
            .expect("emit vec-set"),
            Op::Push => {
                emit_vec_push_cow_core(&mut builder, module, p[0], p[2], element, Span::SYNTHETIC)
                    .expect("emit vec-push")
            }
            Op::Release => {
                emit_vec_rc_dec_with_drop(
                    &mut builder,
                    module,
                    p[0],
                    element.release(),
                    Span::SYNTHETIC,
                )
                .expect("emit release");
                builder.ins().iconst(types::I64, 0)
            }
        };
        builder.ins().return_(&[result]);
        builder.seal_all_blocks();
        builder.finalize();
    }
    let clif = ctx.func.display().to_string();
    module
        .define_function(func, &mut ctx)
        .expect("define probe");
    module.clear_context(&mut ctx);
    registry.finish().expect("glue defined");
    jit.finalize().expect("finalize");
    Probe { jit, func, clif }
}

/// A guarded element increment `(i64) -> i64`: the counted copy's retain.
fn define_retain(module: &mut FarCallModule) -> FuncId {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
    let id = module
        .declare_function("entry_selection_retain", Linkage::Local, &sig)
        .expect("declare retain");
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    let mut fctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let block = builder.create_block();
        builder.append_block_params_for_function_params(block);
        builder.switch_to_block(block);
        builder.seal_block(block);
        let value = builder.block_params(block)[0];
        crate::heap::emit_rc_inc_guarded(&mut builder, module, value);
        builder.ins().return_(&[value]);
        builder.finalize();
    }
    module.define_function(id, &mut ctx).expect("define retain");
    module.clear_context(&mut ctx);
    id
}

impl Probe {
    fn call(&self, vec: i64, idx: i64, elem: i64) -> i64 {
        let code = self.jit.get_finalized_ptr(self.func);
        let f: extern "C" fn(i64, i64, i64) -> i64 = unsafe { std::mem::transmute(code) };
        f(vec, idx, elem)
    }

    /// The argument lists of every call to the catalog entry `name`.
    fn calls(&mut self, name: &str) -> Vec<Vec<String>> {
        let id = entry(self.jit.far_call_module(), name);
        let refs = clif_func_refs(&self.clif, id);
        self.clif
            .lines()
            .map(str::trim)
            .filter_map(|line| {
                let r = refs.iter().find(|r| line.contains(&format!("call {r}(")))?;
                let args = line
                    .split_once(&format!("call {r}("))?
                    .1
                    .trim_end_matches(')');
                Some(args.split(", ").map(str::to_string).collect())
            })
            .collect()
    }

    /// Whether `value` is a function address in this probe.
    fn is_function_address(&self, value: &str) -> bool {
        self.clif
            .lines()
            .map(str::trim)
            .any(|line| line.starts_with(&format!("{value} = func_addr.i64 ")))
    }
}

fn int_vec() -> i64 {
    [10, 20, 30].into_iter().fold(raw_vec_new(0), raw_vec_push)
}

fn string_vec() -> i64 {
    ["a", "b", "c"]
        .into_iter()
        .map(raw_string)
        .fold(raw_vec_new(0), raw_vec_push)
}

fn balanced(run: impl FnOnce()) {
    let allocs = cranelisp_intrinsics::alloc_count();
    let deallocs = cranelisp_intrinsics::dealloc_count();
    run();
    assert_eq!(
        cranelisp_intrinsics::alloc_count() - allocs,
        cranelisp_intrinsics::dealloc_count() - deallocs,
        "every allocation is released"
    );
}

/// Copy `source` through `copy` (its count raised so the copy arm runs),
/// then release the source and the copy through `release`. A `vec-set`
/// result is the success node, which is taken apart first.
fn copy_and_release(op: Op, copy: &Probe, release: &Probe, source: i64, idx: i64, elem: i64) {
    crate::test_support::retain_block(source);
    let copied = copy.call(source, idx, elem);
    let copied = match op {
        Op::Set => crate::test_support::take_option(copied).expect("in range"),
        _ => copied,
    };
    assert_ne!(copied, source, "a shared source takes the copy arm");
    release.call(source, 0, 0);
    release.call(copied, 0, 0);
}

// spec: design/backend/compile-to-module.md §18.3, §18.6 — a `Vec Int` copy
// calls the scalar entries with no element function; a `Vec String` copy
// calls the counted entries with a function address. Each balances.
#[test]
fn a_copy_calls_the_entry_its_element_policy_selects() {
    let release_int = build(Op::Release, ConcreteType::Int);
    let release_string = build(Op::Release, ConcreteType::String);
    for (op, scalar, counted, arity) in [
        (Op::Set, "vec-set-copy-scalar", "vec-set-copy-counted", 3),
        (Op::Push, "vec-push-copy-scalar", "vec-push-copy-counted", 2),
    ] {
        let mut int_probe = build(op, ConcreteType::Int);
        let calls = int_probe.calls(scalar);
        assert_eq!(
            calls.len(),
            1,
            "{op:?} Int: one scalar copy\n{}",
            int_probe.clif
        );
        assert_eq!(calls[0].len(), arity, "{op:?} Int: no element function");
        assert!(
            int_probe.calls(counted).is_empty(),
            "{op:?} Int: no counted copy"
        );
        balanced(|| copy_and_release(op, &int_probe, &release_int, int_vec(), 1, 99));

        let mut string_probe = build(op, ConcreteType::String);
        let calls = string_probe.calls(counted);
        assert_eq!(
            calls.len(),
            1,
            "{op:?} String: one counted copy\n{}",
            string_probe.clif
        );
        let retain = calls[0].last().expect("the element function");
        assert!(
            string_probe.is_function_address(retain),
            "{op:?} String: the retain is a function address\n{}",
            string_probe.clif
        );
        assert!(
            string_probe.calls(scalar).is_empty(),
            "{op:?} String: no scalar copy"
        );
        balanced(|| {
            copy_and_release(
                op,
                &string_probe,
                &release_string,
                string_vec(),
                1,
                raw_string("z"),
            )
        });
    }
}

// spec: design/backend/compile-to-module.md §18.3, §18.6 — a `Vec Int`
// release tears down through the scalar entry, a `Vec String` release through
// the counted entry with its release adapter's address; each balances.
#[test]
fn a_release_calls_the_teardown_its_element_policy_selects() {
    let mut int_probe = build(Op::Release, ConcreteType::Int);
    assert_eq!(int_probe.calls("runtime/vec_drop_scalar"), [["v0"]]);
    assert!(int_probe.calls("runtime/vec_drop_counted").is_empty());
    balanced(|| {
        int_probe.call(int_vec(), 0, 0);
    });

    let mut string_probe = build(Op::Release, ConcreteType::String);
    let calls = string_probe.calls("runtime/vec_drop_counted");
    assert_eq!(calls.len(), 1, "{}", string_probe.clif);
    assert_eq!(calls[0][0], "v0");
    assert!(
        string_probe.is_function_address(&calls[0][1]),
        "{}",
        string_probe.clif
    );
    assert!(string_probe.calls("runtime/vec_drop_scalar").is_empty());
    balanced(|| {
        string_probe.call(string_vec(), 0, 0);
    });
}
