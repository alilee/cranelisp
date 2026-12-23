//! Shared `#[cfg(test)]` harness for the backend crate's relocated
//! crate-root tests (FIXME 0495 step 1 — harness extraction).
//!
//! The flat crate-root `src/tests.rs` held ~600 lines of shared scaffolding
//! (`TestCheckResult` + the compile-and-run drivers + side-map enrichment +
//! lifecycle fixture installers + the vec-query value-use kernel) consumed by 73
//! tests. That harness is extracted here as `pub(crate)` items so the
//! per-submodule test homes (`compiler/vec_codegen/tests.rs`,
//! `module_assembly_tests.rs`, `compiler/apply/dispatch_tests.rs`,
//! `compiler/control_flow/fn_as_value/value_use_tests.rs`, the inline
//! `mod tests` in literals/match/lambda/launch/extern_call, and
//! `jit/disasm_tests.rs`) reach it via `use crate::test_support::*`.
//!
//! The re-exports below retain the relocated tests' shared prelude; the fixture
//! builders use the current checked symbol-table lifecycle facades.

// Re-exports so per-submodule test homes get the full prelude the crate-root
// tests relied on via `use super::*` (the original `mod tests` was a child of
// the crate root, so `super::*` resolved lib.rs's scope). These `pub(crate)`
// re-exports reproduce exactly that surface for the relocated homes.
pub(crate) use crate::jit::Jit;
pub(crate) use crate::{CompilationArtifacts, build_isa, compile_to_module, produce_disasm};
pub(crate) use cranelisp_types::{
    CallableTarget, CranelispError, Defn, DefnVariant, DisplayInfo, ErrorLocation, Expr, FQSymbol,
    ModuleFullPath, MonoDefn, Program, Span, Symbol, SymbolTable, TopLevel, Type, Visibility,
};
pub(crate) use dashmap::DashMap;
pub(crate) use std::collections::{HashMap, HashSet};

pub(crate) fn binding_target(module: &ModuleFullPath, name: &Symbol) -> CallableTarget {
    CallableTarget::Binding(FQSymbol {
        module: module.clone(),
        symbol: name.clone(),
    })
}

pub(crate) fn binding_targets(module: &ModuleFullPath, names: &[Symbol]) -> Vec<CallableTarget> {
    names
        .iter()
        .map(|name| binding_target(module, name))
        .collect()
}

pub(crate) fn overload_target(
    module: &ModuleFullPath,
    owner: &str,
    ordinal: usize,
) -> CallableTarget {
    CallableTarget::OverloadArm {
        owner: FQSymbol {
            module: module.clone(),
            symbol: Symbol::from(owner),
        },
        arm: cranelisp_types::CallableArmId::from_ordinal(ordinal)
            .expect("test overload ordinal fits"),
    }
}

pub(crate) fn sig_binding(module: &str, name: &str) -> cranelisp_types::ResolvedCall {
    cranelisp_types::ResolvedCall::SigDispatch {
        target: binding_target(&ModuleFullPath::from(module), &Symbol::from(name)),
    }
}

/// Pair every target with one covered set.
pub(crate) fn targets_covering<'a>(
    targets: &'a [cranelisp_types::CallableTarget],
    trace_modules: &'a std::collections::BTreeSet<ModuleFullPath>,
) -> Vec<crate::CodegenTarget<'a>> {
    targets
        .iter()
        .map(|target| crate::CodegenTarget::new(target, trace_modules))
        .collect()
}

pub(crate) fn compile_names_to_module<M, C, L>(
    module_path: ModuleFullPath,
    names: &[Symbol],
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    module: &mut M,
    capture_clif: bool,
) -> Result<CompilationArtifacts, crate::CompilationError>
where
    M: cranelift_module::Module + crate::CodeFinalizer,
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let targets = binding_targets(&module_path, names);
    // A trace form in a fixture covers the fixture's own module.
    let covered = std::collections::BTreeSet::from([module_path.clone()]);
    compile_to_module(
        module_path,
        &targets_covering(&targets, &covered),
        symbol_tables,
        module,
        capture_clif,
    )
}

/// The captured CLIF of `targets`, joined in the order given (never map
/// order) and separated by a newline, for a test that inspects a whole
/// batch. Panics when a target has no entry or no captured CLIF.
pub(crate) fn joined_clif(artifacts: &CompilationArtifacts, targets: &[CallableTarget]) -> String {
    targets
        .iter()
        .map(|target| {
            artifacts.functions[target]
                .clif_ir()
                .unwrap_or_else(|| panic!("{target:?} was compiled without CLIF capture"))
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// Test-only aggregate bridging hand-built `Defn`s through side-map
/// enrichment to the post-Phase-2 backend API. Carries the fields that
/// the boundary `CheckResult` will retire in Wave 2 step 4 (slim-down to
/// `{ warnings, display }`).
///
/// Rationale: per `design/typecheck/ast-annotation.md` §10.2.5, the 20+
/// `#[cfg(test)]` hits that legacy-constructed `CheckResult` literals now
/// use this helper so the Wave 2 slim-down can land cleanly without a
/// red build window. The shape mirrors the current public `CheckResult`
/// field-for-field so the mechanical rewrite is a rename, not a redesign.
pub(crate) struct TestCheckResult {
    // S70: `MethodResolutions` became a struct (resolved_calls +
    // pattern_ctors). The test bridge only ever populated per-span
    // call resolutions, so this field holds the bare `resolved_calls`
    // map shape — exactly what `enrich_defn_from_side_maps` consumes.
    pub(crate) method_resolutions: HashMap<Span, cranelisp_types::ResolvedCall>,
    /// S110 W1 (KC-W0-6): the span-keyed dispatch carriers the backend keyed
    /// reads consume, threaded into each enriched defn's `codegen_view`. Keyed
    /// by the referencing `Var`/`Apply` span → the TERMINAL storage FQ (what the
    /// typecheck producer's `storage_fq()` records). Empty for fixtures whose
    /// bodies drive no keyed dispatch.
    pub(crate) resolved_targets: HashMap<Span, cranelisp_types::FQSymbol>,
    /// S110 W3 (KC-W0-6): the pattern-position ctor sidecar (mirror of the
    /// `MethodResolutions.pattern_ctors` map), keyed by the `Pattern::Constructor`
    /// span → the ctor `Def`'s TERMINAL storage FQ. Threaded into the fixture's
    /// `codegen_view` build so each match arm carries `resolved_ctor`. Required
    /// for any match fixture now that the S19 `lookup_constructor` fallback is
    /// deleted (a carrier-less ctor pattern hard-errors — the production rule).
    pub(crate) pattern_ctors: HashMap<Span, cranelisp_types::FQSymbol>,
    pub(crate) constrained_fn_names: HashSet<Symbol>,
    pub(crate) mono_defns: Vec<MonoDefn>,
    pub(crate) expr_types: HashMap<Span, Type>,
    pub(crate) default_method_defns: Vec<Defn>,
    #[allow(dead_code)]
    pub(crate) warnings: Vec<cranelisp_types::Warning>,
    #[allow(dead_code)]
    pub(crate) display: Option<DisplayInfo>,
}

pub(crate) fn empty_check() -> TestCheckResult {
    TestCheckResult {
        method_resolutions: HashMap::new(),
        resolved_targets: HashMap::new(),
        pattern_ctors: HashMap::new(),
        constrained_fn_names: HashSet::new(),
        mono_defns: Vec::new(),
        expr_types: HashMap::new(),
        default_method_defns: Vec::new(),
        warnings: Vec::new(),
        display: None,
    }
}

pub(crate) fn empty_tables() -> DashMap<ModuleFullPath, SymbolTable> {
    DashMap::new()
}

/// S111 R4 §1.3 — the CLIF-probe seam (replaces the deleted `Jit::compile_defn`
/// test front door). Compile a single hand-built probe `defn` through the
/// PRODUCTION per-body function `compile_defn_in_module` — the EXACT call
/// `compile_to_module_impl`'s Step 3 makes — and return its rendered CLIF text.
///
/// This is a thin delegator: it declares the intrinsic FuncIds + the probe fn
/// and builds a `CompileContext` the way `compile_to_module_impl` does, so the
/// probe tier stops maintaining a parallel context-assembly (the S107 A.2
/// risk 6 / S110 §2.6 drift the deleted front door caused). It captures CLIF
/// WITHOUT finalizing (matching the old `compile_defn` — no GOT-base
/// registration required for the poll/platform probes). `symbol_tables` must
/// already carry any auxiliary entries (platform effects, callees) the probe
/// body references; the probe `defn` itself is declared here. `resolved_targets`
/// threads the W1 dispatch carriers the keyed reads consume. `extra_decls` are
/// additional user functions declared into `func_ids`, but not compiled, so
/// calls to them resolve through the FuncId tail while only the probe body's
/// CLIF is returned.
pub(crate) fn probe_defn_clif<M, C, L>(
    defn: &Defn,
    extra_decls: &[&Defn],
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    module_path: ModuleFullPath,
    module: &mut M,
) -> String
where
    M: cranelift_module::Module,
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let clifs = compile_defns_in_module(
        std::slice::from_ref(&defn),
        extra_decls,
        resolved_targets,
        symbol_tables,
        module_path,
        module,
    );
    clifs.into_iter().next().expect("probe: one compiled defn")
}

/// S111 R4 §1.3 — the multi-defn production per-body seam (the core behind
/// [`probe_defn_clif`]). Compiles every defn in `compile` through
/// `compile_defn_in_module` (the EXACT Step-3 call `compile_to_module_impl`
/// makes) onto `module`, declaring `declare_only` fns as well (their FuncIds
/// enter `func_ids` so a declared-only call resolves through the FuncId tail,
/// but their bodies are not emitted). Does NOT finalize — the caller
/// finalizes + runs via its `Jit` for execution-tier tests. Returns the CLIF
/// text of each compiled defn, in order. Preserves each defn's hand-built
/// scheme and parameter types so heap-classification-sensitive tests stay
/// faithful.
pub(crate) fn compile_defns_in_module<M, C, L>(
    compile: &[&Defn],
    declare_only: &[&Defn],
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    module_path: ModuleFullPath,
    module: &mut M,
) -> Vec<String>
where
    M: cranelift_module::Module,
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    compile_defns_in_module_with_pattern_ctors(
        compile,
        declare_only,
        resolved_targets,
        &HashMap::new(),
        symbol_tables,
        module_path,
        module,
    )
}

/// The constructor-pattern-capable form of [`compile_defns_in_module`].
///
/// The production mono view carries a resolved storage identity for every
/// constructor pattern. Most fixture probes have no constructor pattern and
/// use [`compile_defns_in_module`]'s empty map; an actual pattern-match probe
/// supplies the same span-keyed carrier here rather than re-resolving a name.
pub(crate) fn compile_defns_in_module_with_pattern_ctors<M, C, L>(
    compile: &[&Defn],
    declare_only: &[&Defn],
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
    pattern_ctors: &HashMap<Span, cranelisp_types::FQSymbol>,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    module_path: ModuleFullPath,
    module: &mut M,
) -> Vec<String>
where
    M: cranelift_module::Module,
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    try_compile_defns_in_module_with_pattern_ctors(
        compile,
        declare_only,
        resolved_targets,
        pattern_ctors,
        symbol_tables,
        module_path,
        module,
        &|_| {},
    )
    .expect("probe: compile_defn_in_module")
}

/// The fallible core behind [`compile_defns_in_module`] — same production seam,
/// but it RETURNS the `CranelispError` instead of panicking, so a cell can pin
/// a codegen path whose correct outcome is a located refusal.
///
/// There is exactly ONE context assembly (this body); do NOT grow a second.
pub(crate) fn try_compile_defns_in_module<M, C, L>(
    compile: &[&Defn],
    declare_only: &[&Defn],
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    module_path: ModuleFullPath,
    module: &mut M,
) -> Result<Vec<String>, CranelispError>
where
    M: cranelift_module::Module,
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    try_compile_defns_in_module_with_pattern_ctors(
        compile,
        declare_only,
        resolved_targets,
        &HashMap::new(),
        symbol_tables,
        module_path,
        module,
        &|_| {},
    )
}

/// The fallible core with constructor-pattern carriers: [`try_compile_defns_in_module`]
/// plus the span-keyed `pattern_ctors` map of
/// [`compile_defns_in_module_with_pattern_ctors`].
///
/// `supply_site_facts` edits each built body before compilation. It stands in
/// for the typecheck site facts (`escapes`, `confined`, …) that a hand-built
/// `Expr` cannot carry.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_compile_defns_in_module_with_pattern_ctors<M, C, L>(
    compile: &[&Defn],
    declare_only: &[&Defn],
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
    pattern_ctors: &HashMap<Span, cranelisp_types::FQSymbol>,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    module_path: ModuleFullPath,
    module: &mut M,
    supply_site_facts: &dyn Fn(&mut cranelisp_types::MonoExpr),
) -> Result<Vec<String>, CranelispError>
where
    M: cranelift_module::Module,
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    use cranelift::prelude::FunctionBuilderContext;

    let intrinsic_ids =
        crate::jit::declare_intrinsics_generic(module).expect("probe: declare intrinsics");

    // Step 2, through the production declaration.
    let declared: Vec<Defn> = compile
        .iter()
        .chain(declare_only.iter())
        .map(|d| (*d).clone())
        .collect();
    let func_ids = crate::declare_module_functions(module, &declared)?;

    // The unit's slots, as `compile_to_module` collects them: every probed or
    // declared fn whose binding claims one.
    let unit_slots: HashMap<Symbol, usize> = symbol_tables
        .get(&module_path)
        .map(|table| {
            func_ids
                .keys()
                .filter_map(|name| {
                    let slot = table.get(name.as_ref())?.callable_got_slot()?;
                    Some((name.clone(), slot))
                })
                .collect()
        })
        .unwrap_or_default();

    // S0: the probe seam owns a registry for the duration of the probe, exactly
    // as `compile_to_module_impl` owns one across Step 3. Its `finish()` fence is
    // not run here — the probe does not project artifacts.
    let mut glue = crate::drop_glue::DropGlueRegistry::new(
        module_path.clone(),
        intrinsic_ids
            .dealloc
            .expect("probe: runtime/dealloc declared"),
    );

    // A trace form in a probed body covers the fixture's own module.
    let covered = std::collections::BTreeSet::from([module_path.clone()]);
    let mut func_ctx = FunctionBuilderContext::new();
    let mut clifs = Vec::with_capacity(compile.len());
    for d in compile.iter() {
        // Lenient body with the dispatch carriers — mirrors the `codegen_view`
        // `compile_to_module` builds for a hand-constructed fixture (KC-W0-6):
        // strict `from_expr` first, `lenient_from_expr` fallback. S114 carrier
        // flip: `from_expr` now takes the TOTAL typed maps, derived from the
        // fixture's `resolved_targets` (present ⇒ Global/Dispatch, absent ⇒
        // Local/ViaCallee).
        let (var_refs, apply_refs) = resolved_targets_to_typed_maps(d.body(), resolved_targets);
        let mut body =
            cranelisp_types::MonoExpr::from_expr(d.body(), pattern_ctors, &var_refs, &apply_refs)
                .unwrap_or_else(|_| {
                    cranelisp_types::test_support::lenient_from_expr(
                        d.body(),
                        pattern_ctors,
                        &var_refs,
                        &apply_refs,
                    )
                });
        supply_site_facts(&mut body);
        let compile_ctx = crate::compiler::CompileContext {
            unit_slots: &unit_slots,
            symbol_tables,
            trace_modules: &covered,
            current_module: module_path.clone(),
            alloc_func_id: intrinsic_ids.alloc,
            dealloc_func_id: intrinsic_ids
                .dealloc
                .expect("probe: runtime/dealloc declared"),
            alloc_string_func_id: intrinsic_ids.alloc_string,
            vec_new_func_id: intrinsic_ids.vec_new,
            poll_leaf: intrinsic_ids.poll_leaf,
        };
        // The frame's partition comes from its binding, as production's does.
        let census = {
            let table = symbol_tables.get(&module_path);
            let declaration = table
                .as_ref()
                .and_then(|table| table.get(d.name.as_ref()))
                .map(|entry| &entry.declaration);
            crate::compiler::census::Frame::of_target(declaration, &module_path, &d.name)
        };
        // Production carries these types from the already-selected callable
        // arm. Hand-built probes recover the same fixture-owned scheme here; a
        // probe with no binding has no scheme, so its parameters are untyped
        // and refused as production's would be.
        let scheme = symbol_tables
            .get(&module_path)
            .and_then(|table| {
                table
                    .get(d.name.as_ref())
                    .and_then(cranelisp_types::Binding::callable)
                    .map(|callable| callable.arm.scheme.ty.clone())
            })
            .unwrap_or_else(|| Type::Fn(Vec::new(), Box::new(Type::Int)));
        let param_types = crate::compiler::defn_param_types(d, &scheme, &census)?;
        let art = crate::compile_defn_in_module(
            d,
            &body,
            &param_types,
            module,
            &mut func_ctx,
            &func_ids,
            compile_ctx,
            census,
            true,
            &mut glue,
        )?;
        clifs.push(art.clif_ir.expect("probe: the body renders its CLIF"));
    }
    Ok(clifs)
}

/// S114 carrier flip (`backend-keyed-consumer.md` §1, §8): build the TOTAL typed
/// `var_refs`/`apply_refs` maps a hand-built fixture body needs for
/// `MonoExpr::from_expr` (now total-or-`ViewBuildError`), from the legacy
/// span→`FQSymbol` `resolved_targets` map every backend fixture already threads.
///
/// A `Var`/`Apply` span PRESENT in `resolved_targets` is a table-resolved
/// reference — `VarRef::Global`/`ApplyRef::Dispatch` with the recorded storage
/// FQ. An ABSENT span is a local / no-dispatch reference — `VarRef::Local
/// { binder, binding_span: SYNTHETIC }` / `ApplyRef::ViaCallee`, the neutral
/// positive verdict. This preserves the exact pre-flip dispatch semantics the
/// fixtures rely on: an absent span that is genuinely a `variables` local wins
/// the backend scope-stack read first (KC-N6); an absent unresolved global falls
/// through to the same loud carrier-miss hard error the production rule raises.
pub(crate) fn resolved_targets_to_typed_maps(
    expr: &Expr,
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
) -> (
    HashMap<Span, cranelisp_types::VarRef>,
    HashMap<Span, cranelisp_types::ApplyRef>,
) {
    let mut var_refs = HashMap::new();
    let mut apply_refs = HashMap::new();
    fill_typed_maps(expr, resolved_targets, &mut var_refs, &mut apply_refs);
    (var_refs, apply_refs)
}

fn fill_typed_maps(
    expr: &Expr,
    rt: &HashMap<Span, cranelisp_types::FQSymbol>,
    var_refs: &mut HashMap<Span, cranelisp_types::VarRef>,
    apply_refs: &mut HashMap<Span, cranelisp_types::ApplyRef>,
) {
    use cranelisp_types::{ApplyRef, VarRef};
    match expr {
        Expr::Var { name, span, .. } => {
            let vr = match rt.get(span) {
                Some(fq) => VarRef::Global(fq.clone()),
                None => VarRef::Local {
                    binder: name.clone(),
                    binding_span: Span::SYNTHETIC,
                },
            };
            var_refs.insert(*span, vr);
        }
        Expr::Apply {
            callee, args, span, ..
        } => {
            let ar = match rt.get(span) {
                Some(fq) => ApplyRef::Dispatch(fq.clone()),
                None => ApplyRef::ViaCallee,
            };
            apply_refs.insert(*span, ar);
            fill_typed_maps(callee, rt, var_refs, apply_refs);
            for a in args {
                fill_typed_maps(a, rt, var_refs, apply_refs);
            }
        }
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => {
            for (_, v) in bindings {
                fill_typed_maps(v, rt, var_refs, apply_refs);
            }
            fill_typed_maps(body, rt, var_refs, apply_refs);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            fill_typed_maps(cond, rt, var_refs, apply_refs);
            fill_typed_maps(then_branch, rt, var_refs, apply_refs);
            fill_typed_maps(else_branch, rt, var_refs, apply_refs);
        }
        Expr::Lambda { body, .. }
        | Expr::Trace { body, .. }
        | Expr::Annotate { expr: body, .. } => {
            fill_typed_maps(body, rt, var_refs, apply_refs);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            fill_typed_maps(scrutinee, rt, var_refs, apply_refs);
            for arm in arms {
                fill_typed_maps(&arm.body, rt, var_refs, apply_refs);
            }
        }
        Expr::VecLit { elements, .. } => {
            for e in elements {
                fill_typed_maps(e, rt, var_refs, apply_refs);
            }
        }
        Expr::ConstrADT { fields, .. } => {
            for f in fields {
                fill_typed_maps(f, rt, var_refs, apply_refs);
            }
        }
        Expr::LaunchContinue {
            launched,
            continuation,
            ..
        } => {
            fill_typed_maps(launched, rt, var_refs, apply_refs);
            fill_typed_maps(continuation, rt, var_refs, apply_refs);
        }
        Expr::IntLit { .. }
        | Expr::FloatLit { .. }
        | Expr::BoolLit { .. }
        | Expr::StringLit { .. } => {}
    }
}

/// Read a Vec's `len` field directly from its base pointer.
///
/// Local-only inline of the user-callable `vec-len` primitive's body —
/// kept inside the backend test module to avoid the dep edge
/// `cranelisp-backend → cranelisp-primitives` (forbidden by Decision
/// 0048 §"Structural invariant — backend dep-ban", S68 Wave 4). The Vec
/// layout is fixed by Decision 11: `[size@+0 | rc@+8 | len@+16 | cap@+24 | data_ptr@+32]`.
///
/// SAFETY: `ptr` MUST be a valid Vec base pointer (heap allocation
/// whose +16 offset is a populated `i64` len field).
pub(crate) fn vec_len_for_test(ptr: i64) -> i64 {
    unsafe { *((ptr as *const u8).add(16) as *const i64) }
}

/// A fresh empty Vec of capacity `cap`, as the raw word emitted code holds.
pub(crate) fn raw_vec_new(cap: usize) -> i64 {
    cranelisp_intrinsics::vec_runtime::vec_new(cap).into_raw()
}

/// Push `elem` onto the uniquely held `vec`, which the push takes, as
/// `vec-push-grow` does; returns the resulting Vec's raw word.
pub(crate) fn raw_vec_push(vec: i64, elem: i64) -> i64 {
    // SAFETY: the fixture holds `vec`'s one reference, which the push takes.
    let vec = unsafe { cranelisp_intrinsics::handle::Owned::from_abi(vec) };
    cranelisp_intrinsics::vec_runtime::vec_push_grow(vec, elem).into_raw()
}

/// A fresh String holding `text`, as a raw word.
pub(crate) fn raw_string(text: &str) -> i64 {
    cranelisp_intrinsics::heap_string::heap_alloc_string(text.as_ptr(), text.len()).into_raw()
}

/// Test helper: enrich a defn's AST nodes with type and resolution
/// annotations from CheckResult side maps.
///
/// Used by tests that build ASTs by hand and carry resolutions in a
/// `CheckResult`. In production, typecheck annotates the AST directly,
/// so this bridge is test-only.
pub(crate) fn enrich_defn_from_side_maps(
    defn: &mut Defn,
    resolutions: &HashMap<Span, cranelisp_types::ResolvedCall>,
    expr_types: &HashMap<Span, Type>,
) {
    for variant in &mut defn.variants {
        enrich_expr_from_side_maps(&mut variant.body, resolutions, expr_types);
        // S84 Phase 3 (FIXME 0391): the backend codegen walk is over
        // `MonoExpr`, which requires a CONCRETE type on every node. Real
        // typecheck guarantees that; these legacy test fixtures often leave
        // literal/leaf nodes un-annotated (`inferred_type: None`) or carry a
        // residual `Var`. Fill any such node with a best-effort concrete type
        // so `MonoExpr::from_expr` succeeds — test-only scaffolding that
        // stands in for the typecheck mono-population seam.
        concretize_test_body(&mut variant.body);
    }
}

/// Test-only: fill every node's `inferred_type` with a concrete `Type` so the
/// `MonoExpr` codegen view can be built. Literals take their structural type;
/// any other node lacking a concrete annotation defaults to `Type::Int` (these
/// fixtures are scalar-result i64 probes — the heap classification a node's
/// type drives is `NeverHeap` for `Int`, which is the correct default for the
/// untyped scalar paths these tests exercise; tests that need a heap type set
/// it explicitly via the side maps, which run first and are preserved).
pub(crate) fn concretize_test_body(expr: &mut Expr) {
    use cranelisp_types::Expr;
    // Recurse into children first.
    match expr {
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => {
            for (_, v) in bindings {
                concretize_test_body(v);
            }
            concretize_test_body(body);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            concretize_test_body(cond);
            concretize_test_body(then_branch);
            concretize_test_body(else_branch);
        }
        Expr::Lambda { body, .. }
        | Expr::Trace { body, .. }
        | Expr::Annotate { expr: body, .. } => {
            concretize_test_body(body);
        }
        Expr::Apply { callee, args, .. } => {
            concretize_test_body(callee);
            for a in args {
                concretize_test_body(a);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            concretize_test_body(scrutinee);
            for arm in arms {
                concretize_test_body(&mut arm.body);
            }
        }
        Expr::VecLit { elements, .. } => {
            for e in elements {
                concretize_test_body(e);
            }
        }
        Expr::ConstrADT { fields, .. } => {
            for f in fields {
                concretize_test_body(f);
            }
        }
        Expr::LaunchContinue {
            launched,
            continuation,
            ..
        } => {
            concretize_test_body(launched);
            concretize_test_body(continuation);
        }
        Expr::IntLit { .. }
        | Expr::FloatLit { .. }
        | Expr::BoolLit { .. }
        | Expr::StringLit { .. }
        | Expr::Var { .. } => {}
    }
    // Determine the structural fallback for THIS node.
    let structural = match expr {
        Expr::IntLit { .. } => Some(Type::Int),
        Expr::FloatLit { .. } => Some(Type::Float),
        Expr::BoolLit { .. } => Some(Type::Bool),
        Expr::StringLit { .. } => Some(Type::String),
        _ => None,
    };
    // Fill the node iff it has no concrete type yet (None or a residual Var).
    let needs_fill = match expr.inferred_type() {
        None => true,
        Some(ty) => !ty.is_concrete(),
    };
    if needs_fill {
        let fill = structural.unwrap_or(Type::Int);
        expr.set_inferred_type(Some(Box::new(fill)));
    }
}

/// Test helper: recursively enrich expression nodes with side map data.
pub(crate) fn enrich_expr_from_side_maps(
    expr: &mut cranelisp_types::Expr,
    resolutions: &HashMap<Span, cranelisp_types::ResolvedCall>,
    expr_types: &HashMap<Span, Type>,
) {
    use cranelisp_types::Expr;

    let span = expr.span();

    // Overlay inferred_type from side map if present.
    if let Some(ty) = expr_types.get(&span) {
        expr.set_inferred_type(Some(Box::new(ty.clone())));
    }

    // Overlay resolved_call from side map if present (Apply only).
    if let Expr::Apply {
        resolved_call,
        span: apply_span,
        ..
    } = expr
        && let Some(resolution) = resolutions.get(apply_span)
    {
        *resolved_call = Some(Box::new(resolution.clone()));
    }

    // Recurse into children.
    match expr {
        Expr::Let { bindings, body, .. } => {
            for (_, binding_expr) in bindings {
                enrich_expr_from_side_maps(binding_expr, resolutions, expr_types);
            }
            enrich_expr_from_side_maps(body, resolutions, expr_types);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            enrich_expr_from_side_maps(cond, resolutions, expr_types);
            enrich_expr_from_side_maps(then_branch, resolutions, expr_types);
            enrich_expr_from_side_maps(else_branch, resolutions, expr_types);
        }
        Expr::Lambda { body, .. } => {
            enrich_expr_from_side_maps(body, resolutions, expr_types);
        }
        Expr::Apply { callee, args, .. } => {
            enrich_expr_from_side_maps(callee, resolutions, expr_types);
            for arg in args {
                enrich_expr_from_side_maps(arg, resolutions, expr_types);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            enrich_expr_from_side_maps(scrutinee, resolutions, expr_types);
            for arm in arms {
                enrich_expr_from_side_maps(&mut arm.body, resolutions, expr_types);
            }
        }
        Expr::VecLit { elements, .. } => {
            for elem in elements {
                enrich_expr_from_side_maps(elem, resolutions, expr_types);
            }
        }
        Expr::Annotate { expr: inner, .. } => {
            enrich_expr_from_side_maps(inner, resolutions, expr_types);
        }
        Expr::Trace { body, .. } => {
            enrich_expr_from_side_maps(body, resolutions, expr_types);
        }
        Expr::ParBind { bindings, body, .. } => {
            for (_, binding_expr) in bindings {
                enrich_expr_from_side_maps(binding_expr, resolutions, expr_types);
            }
            enrich_expr_from_side_maps(body, resolutions, expr_types);
        }
        Expr::ConstrADT { fields, .. } => {
            for f in fields {
                enrich_expr_from_side_maps(f, resolutions, expr_types);
            }
        }
        Expr::LaunchContinue {
            launched,
            continuation,
            ..
        } => {
            enrich_expr_from_side_maps(launched, resolutions, expr_types);
            enrich_expr_from_side_maps(continuation, resolutions, expr_types);
        }
        // Leaf nodes: no children to recurse into.
        Expr::IntLit { .. }
        | Expr::FloatLit { .. }
        | Expr::BoolLit { .. }
        | Expr::StringLit { .. }
        | Expr::Var { .. } => {}
    }
}

/// Install a concrete body fixture through the lifecycle-owned slot mint.
pub(crate) fn install_def_entry(table: &mut SymbolTable, defn: Defn) -> usize {
    install_def_entry_inner(table, defn, None, &HashMap::new(), &HashMap::new())
}

/// Install a concrete body through the lifecycle-owned slot mint and thread W1
/// dispatch carriers (KC-W0-6) into its `codegen_view`, so keyed call reads see
/// each Apply/callee `resolved_target`.
pub(crate) fn install_def_entry_with_targets(
    table: &mut SymbolTable,
    defn: Defn,
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
) -> usize {
    install_def_entry_inner(table, defn, None, &HashMap::new(), resolved_targets)
}

/// Install a concrete body and assert that the lifecycle mint selected the
/// expected GOT slot. Used where slot order is part of the test fixture.
pub(crate) fn install_def_entry_at_slot(
    table: &mut SymbolTable,
    defn: Defn,
    expected_slot: usize,
) -> usize {
    install_def_entry_inner(
        table,
        defn,
        Some(expected_slot),
        &HashMap::new(),
        &HashMap::new(),
    )
}

/// Install a concrete body, assert its lifecycle-minted GOT slot, and thread
/// W1 dispatch carriers (KC-W0-6) into its `codegen_view`. `resolved_targets`
/// maps each call/callee span to the terminal storage FQ (for example, an
/// imported platform effect's home rather than the caller's alias).
pub(crate) fn install_def_entry_at_slot_with_targets(
    table: &mut SymbolTable,
    defn: Defn,
    expected_slot: usize,
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
) -> usize {
    install_def_entry_inner(
        table,
        defn,
        Some(expected_slot),
        &HashMap::new(),
        resolved_targets,
    )
}

pub(crate) fn install_def_entry_inner(
    table: &mut SymbolTable,
    defn: Defn,
    expected_slot: Option<usize>,
    pattern_ctors: &HashMap<Span, cranelisp_types::FQSymbol>,
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
) -> usize {
    let param_count = defn.params().len();
    let scheme = cranelisp_types::Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty: Type::Fn(
            (0..param_count).map(|_| Type::Int).collect(),
            Box::new(Type::Int),
        ),
    };
    install_def_entry_scheme(
        table,
        defn,
        scheme,
        expected_slot,
        pattern_ctors,
        resolved_targets,
    )
}

/// As [`install_def_entry_with_targets`], with the entry's `scheme` stated
/// rather than all-`Int`.
pub(crate) fn install_typed_def_entry_with_targets(
    table: &mut SymbolTable,
    defn: Defn,
    scheme: cranelisp_types::Scheme,
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
) -> usize {
    install_def_entry_scheme(table, defn, scheme, None, &HashMap::new(), resolved_targets)
}

fn install_def_entry_scheme(
    table: &mut SymbolTable,
    defn: Defn,
    scheme: cranelisp_types::Scheme,
    expected_slot: Option<usize>,
    pattern_ctors: &HashMap<Span, cranelisp_types::FQSymbol>,
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
) -> usize {
    use cranelisp_types::{CallableOrigin, MonoDefnVariant, MonoExpr, Realization, Visibility};
    // `param_names` is `Vec<Symbol>`; the fused `params` tuples carry the
    // optional annotation, so project out the names.
    let param_names: Vec<Symbol> = defn
        .variants
        .first()
        .map(|v| v.params.iter().map(|(n, _)| n.clone()).collect())
        .unwrap_or_default();
    // `ast` is `Option<DefnVariant>` post-narrowing — store the single
    // meaningful variant. Concretize the body (test scaffolding for the
    // typecheck mono-population seam — FIXME 0391) so the codegen view builds.
    let variant = defn.variants.first().cloned().map(|mut v| {
        concretize_test_body(&mut v.body);
        v
    });
    let codegen_view = variant.as_ref().map(|v| {
        // W3 (KC-W0-6): thread the `pattern_ctors` sidecar so a fixture with a
        // ctor pattern arm carries its `MonoMatchArm.resolved_ctor` — the S19
        // None-arm `lookup_constructor` fallback is deleted, so a pattern ctor
        // with no carrier now hard-errors at codegen (the production discipline).
        let (var_refs, apply_refs) = resolved_targets_to_typed_maps(&v.body, resolved_targets);
        let body = MonoExpr::from_expr(&v.body, pattern_ctors, &var_refs, &apply_refs)
            .expect("test fixture body concretizes for the codegen view (FIXME 0391)");
        MonoDefnVariant {
            name: defn.name.clone(),
            params: v.params.iter().map(|(n, _)| n.clone()).collect(),
            body,
            span: v.span,
            mode_summary: None,
        }
    });
    let variant = variant.expect("test defn has one variant");
    let slot = table
        .install_concrete(
            defn.name.clone(),
            scheme,
            param_names,
            None,
            0,
            CallableOrigin::Plain,
            Realization::Body {
                view: codegen_view.expect("concrete fixture has a codegen view"),
                code: None,
            },
            Some(variant),
            vec![],
            Visibility::Public,
        )
        .expect("install concrete test fixture")
        .index();
    if let Some(expected) = expected_slot {
        assert_eq!(slot, expected, "test fixture slot order");
    }
    slot
}

pub(crate) fn install_overloaded_entry(
    table: &mut SymbolTable,
    mut defn: Defn,
    schemes: Vec<cranelisp_types::Scheme>,
    check: &TestCheckResult,
) {
    enrich_defn_from_side_maps(&mut defn, &check.method_resolutions, &check.expr_types);
    assert_eq!(
        defn.variants.len(),
        schemes.len(),
        "each overload fixture variant needs one authoritative scheme",
    );
    let arms = defn
        .variants
        .iter()
        .cloned()
        .zip(schemes)
        .map(|(mut variant, scheme)| {
            concretize_test_body(&mut variant.body);
            let view = test_codegen_view(&defn.name, &variant, &check.resolved_targets);
            cranelisp_types::CallableArmDraft::concrete_body(
                scheme,
                variant
                    .params
                    .iter()
                    .map(|(name, _)| name.clone())
                    .collect(),
                variant,
                view,
                Vec::new(),
            )
        })
        .collect();
    table
        .install_overloaded(defn.name, defn.docstring, 0, arms, defn.visibility)
        .expect("install overloaded fixture");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn install_ctor_fixture(
    table: &mut SymbolTable,
    name: Symbol,
    scheme: cranelisp_types::Scheme,
    param_names: Vec<Symbol>,
    type_name: cranelisp_types::FQTypeName,
    tag: usize,
    field_count: usize,
    type_def: Option<Box<cranelisp_types::TypeDefInfo>>,
    ast: Option<DefnVariant>,
    view: Option<cranelisp_types::MonoDefnVariant>,
) -> usize {
    use cranelisp_types::{CallableOrigin, ConcreteType, MonoExpr, Realization};

    let view = view.unwrap_or_else(|| cranelisp_types::MonoDefnVariant {
        name: name.clone(),
        params: param_names.clone(),
        body: MonoExpr::IntLit {
            value: tag as i64,
            span: Span::SYNTHETIC,
            ty: ConcreteType::Int,
        },
        span: Span::SYNTHETIC,
        mode_summary: None,
    });
    table
        .install_concrete(
            name,
            scheme,
            param_names,
            None,
            tag as u64,
            CallableOrigin::Ctor {
                type_name,
                tag,
                field_count,
                type_def,
            },
            Realization::Body { view, code: None },
            ast,
            vec![],
            Visibility::Public,
        )
        .expect("install constructor fixture")
        .index()
}

pub(crate) fn install_type_fixture(
    table: &mut SymbolTable,
    name: Symbol,
    info: cranelisp_types::TypeDefInfo,
) {
    use cranelisp_types::{Binding, Decl, TypeRecord};
    table
        .install_binding(
            name,
            Binding::new(
                Decl::Type(TypeRecord::Defined {
                    info,
                    docstring: None,
                }),
                Visibility::Public,
            ),
        )
        .expect("install type fixture");
}

/// Install a type and its constructors into `table`, as the drop-glue
/// registry and the schema walk read them: a `TypeDef` entry naming the
/// constructors, and one constructor entry each, under its bare name, at
/// `(name, tag, fields, result type arguments)`. A constructor whose scheme is
/// not concrete is a template.
pub(crate) fn install_adt_fixture(
    table: &mut SymbolTable,
    module: &ModuleFullPath,
    name: &str,
    type_params: &[&str],
    ctors: Vec<(&str, usize, Vec<Type>, Vec<Type>)>,
) -> cranelisp_types::FQTypeName {
    use cranelisp_types::{
        CallableOrigin, Scheme, SynthSpec, TemplateBody, TemplateKind, TypeDefInfo, TypeName,
    };
    let fq = cranelisp_types::FQTypeName::new(module.clone(), TypeName::from(name));
    install_type_fixture(
        table,
        Symbol::from(name),
        TypeDefInfo {
            name: fq.clone(),
            type_params: type_params.iter().map(|p| Symbol::from(*p)).collect(),
            constructors: ctors.iter().map(|(n, ..)| Symbol::from(*n)).collect(),
        },
    );
    for (ctor_name, tag, fields, result_args) in ctors {
        let result = Type::ADT(fq.clone(), result_args);
        let scheme_ty = if fields.is_empty() {
            result
        } else {
            Type::Fn(fields.clone(), Box::new(result))
        };
        let scheme = Scheme {
            type_vars: vec![],
            constraints: HashMap::new(),
            ty: scheme_ty,
        };
        let symbol = Symbol::from(ctor_name);
        let param_names = (0..fields.len())
            .map(|i| Symbol::from(format!("f{i}")))
            .collect();
        if scheme.ty.is_concrete() {
            crate::test_support::install_ctor_fixture(
                table,
                symbol,
                scheme,
                param_names,
                fq.clone(),
                tag,
                fields.len(),
                None,
                None,
                None,
            );
        } else {
            table
                .install_template(
                    symbol,
                    scheme,
                    param_names,
                    None,
                    tag as u64,
                    CallableOrigin::Ctor {
                        type_name: fq.clone(),
                        tag,
                        field_count: fields.len(),
                        type_def: None,
                    },
                    TemplateBody::Synth(SynthSpec::new(DefnVariant {
                        params: vec![],
                        body: Expr::IntLit {
                            value: tag as i64,
                            span: Span::SYNTHETIC,
                            inferred_type: Some(Box::new(Type::Int)),
                        },
                        span: Span::SYNTHETIC,
                    })),
                    TemplateKind::Parametric,
                    vec![],
                    Visibility::Public,
                )
                .expect("install constructor-template fixture");
        }
    }
    fq
}

/// Build a `codegen_view` for a HAND-CONSTRUCTED fixture entry (KC-W0-6, S110
/// W0.b `backend-keyed-consumer.md` §4 W0.b). After the totalization flip the
/// backend hard-errors on a codegen-reached body with `codegen_view: None`, so
/// every hand-built fixture that reaches `compile_to_module` MUST carry a view —
/// the same obligation the typecheck producer satisfies for real programs.
///
/// TOTAL, mirroring `program::support::build_concrete_codegen_view`: strict
/// `MonoExpr::from_expr` first,
/// [`cranelisp_types::test_support::lenient_from_expr`] fallback — so a
/// synthetic ctor/accessor-style body (un-annotated `inferred_type: None` nodes)
/// still yields a view. `resolved_targets` threads the W1 dispatch carriers a
/// fixture computes directly from the tables it also builds (empty for
/// value-only fixtures — carriers ride unread until W1 flips the keyed reads).
pub(crate) fn test_codegen_view(
    name: &Symbol,
    variant: &cranelisp_types::DefnVariant,
    resolved_targets: &HashMap<Span, cranelisp_types::FQSymbol>,
) -> cranelisp_types::MonoDefnVariant {
    let empty_ctors = HashMap::new();
    let (var_refs, apply_refs) = resolved_targets_to_typed_maps(&variant.body, resolved_targets);
    let body =
        cranelisp_types::MonoExpr::from_expr(&variant.body, &empty_ctors, &var_refs, &apply_refs)
            .unwrap_or_else(|_| {
                cranelisp_types::test_support::lenient_from_expr(
                    &variant.body,
                    &empty_ctors,
                    &var_refs,
                    &apply_refs,
                )
            });
    cranelisp_types::MonoDefnVariant {
        name: name.clone(),
        params: variant.params.iter().map(|(n, _)| n.clone()).collect(),
        body,
        span: variant.span,
        mode_summary: None,
    }
}

/// KC-W0-6 (S110 W1): produce the span-keyed dispatch carriers a hand-built
/// CLIF-probe fixture needs after the W1 flip. Walk `body`; for every `Apply`
/// whose callee is a bare `Var` named in `user_fns`, map BOTH the `Apply` span
/// AND the callee-`Var` span to `<module>/<name>` — the FQ the fixture stored
/// the entry under. Mirrors the typecheck producer's per-reference resolution
/// for the closed world the fixture builds by hand (one module, no import
/// chains, so the storage key IS the written name). Names NOT in `user_fns`
/// (locals, inline-primitive `BuiltinFn` callees) are left un-carried.
pub(crate) fn call_carriers(
    body: &Expr,
    module: &ModuleFullPath,
    user_fns: &[&str],
) -> HashMap<Span, cranelisp_types::FQSymbol> {
    let mut out = HashMap::new();
    collect_call_carriers(body, module, user_fns, &mut out);
    out
}

fn collect_call_carriers(
    e: &Expr,
    module: &ModuleFullPath,
    user_fns: &[&str],
    out: &mut HashMap<Span, cranelisp_types::FQSymbol>,
) {
    if let Expr::Apply { callee, span, .. } = e
        && let Expr::Var {
            name, span: cspan, ..
        } = &**callee
        && user_fns.contains(&name.as_ref())
    {
        let fq = cranelisp_types::FQSymbol {
            module: module.clone(),
            symbol: name.clone(),
        };
        out.insert(*span, fq.clone());
        out.insert(*cspan, fq);
    }
    match e {
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => {
            for (_, v) in bindings {
                collect_call_carriers(v, module, user_fns, out);
            }
            collect_call_carriers(body, module, user_fns, out);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_call_carriers(cond, module, user_fns, out);
            collect_call_carriers(then_branch, module, user_fns, out);
            collect_call_carriers(else_branch, module, user_fns, out);
        }
        Expr::Lambda { body, .. }
        | Expr::Trace { body, .. }
        | Expr::Annotate { expr: body, .. } => {
            collect_call_carriers(body, module, user_fns, out);
        }
        Expr::Apply { callee, args, .. } => {
            collect_call_carriers(callee, module, user_fns, out);
            for a in args {
                collect_call_carriers(a, module, user_fns, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_call_carriers(scrutinee, module, user_fns, out);
            for arm in arms {
                collect_call_carriers(&arm.body, module, user_fns, out);
            }
        }
        Expr::VecLit { elements, .. } => {
            for el in elements {
                collect_call_carriers(el, module, user_fns, out);
            }
        }
        Expr::ConstrADT { fields, .. } => {
            for f in fields {
                collect_call_carriers(f, module, user_fns, out);
            }
        }
        Expr::LaunchContinue {
            launched,
            continuation,
            ..
        } => {
            collect_call_carriers(launched, module, user_fns, out);
            collect_call_carriers(continuation, module, user_fns, out);
        }
        _ => {}
    }
}

/// S110 W2 (KC-K8): record the carrier for every **value-position** vec-query
/// primitive `Var` (`vec-get`/`vec-set`/`vec-push` named as a value, not called)
/// — its span → `{primitives, <name>}`, the storage FQ the producer records.
/// The value seam's `is_known_function` / `is_inline_primitive_at` keyed reads
/// consume it. A vec-query name in CALLEE position keys off the Apply carrier
/// (or the `BuiltinFn` arm's self-constructed FQ) instead, so this deliberately
/// records ALL `vec-*` Var spans — a callee that also gets a carrier here is
/// harmless (the keyed read agrees).
fn collect_vec_query_value_carriers(e: &Expr, out: &mut HashMap<Span, cranelisp_types::FQSymbol>) {
    if let Expr::Var { name, span, .. } = e
        && matches!(
            name.as_ref(),
            "vec-get" | "vec-set" | "vec-push" | "vec-len"
        )
    {
        out.insert(
            *span,
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from("primitives"),
                symbol: name.clone(),
            },
        );
    }
    match e {
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => {
            for (_, v) in bindings {
                collect_vec_query_value_carriers(v, out);
            }
            collect_vec_query_value_carriers(body, out);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_vec_query_value_carriers(cond, out);
            collect_vec_query_value_carriers(then_branch, out);
            collect_vec_query_value_carriers(else_branch, out);
        }
        Expr::Lambda { body, .. }
        | Expr::Trace { body, .. }
        | Expr::Annotate { expr: body, .. } => {
            collect_vec_query_value_carriers(body, out);
        }
        Expr::Apply { callee, args, .. } => {
            collect_vec_query_value_carriers(callee, out);
            for a in args {
                collect_vec_query_value_carriers(a, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_vec_query_value_carriers(scrutinee, out);
            for arm in arms {
                collect_vec_query_value_carriers(&arm.body, out);
            }
        }
        Expr::VecLit { elements, .. } => {
            for el in elements {
                collect_vec_query_value_carriers(el, out);
            }
        }
        Expr::ConstrADT { fields, .. } => {
            for f in fields {
                collect_vec_query_value_carriers(f, out);
            }
        }
        _ => {}
    }
}

/// Install a callee the fixture calls but does not compile: a concrete,
/// slotted binding whose body is never emitted (compile-to-module §19.6). A
/// call to it is the production call, GOT-indirect through its slot; an
/// executing fixture publishes that slot.
pub(crate) fn insert_user_fn_stub(table: &mut SymbolTable, name: &str, arity: usize) {
    let params: Vec<Type> = (0..arity).map(|_| Type::Int).collect();
    insert_user_fn_stub_typed(table, name, &params, Type::Int);
}

/// [`insert_user_fn_stub`] with EXPLICIT parameter types. The all-`Int` stamp is
/// the right default for scalar dispatch probes, but the entry's `Scheme.ty` is
/// also the authoritative source `FnCompiler::bind_defn_params` reads parameter
/// types from (`defn_param_types`), so a probe whose behaviour depends on a
/// param being heap-typed MUST spell the type here — a `String` param stamped
/// `Int` is never heap-classified and every RC gate silently sits out.
pub(crate) fn insert_user_fn_stub_typed(
    table: &mut SymbolTable,
    name: &str,
    param_types: &[Type],
    return_type: Type,
) {
    let scheme = cranelisp_types::Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty: Type::Fn(param_types.to_vec(), Box::new(return_type)),
    };
    let stub = Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: (0..param_types.len())
                .map(|i| (Symbol::from(format!("p{i}")), None))
                .collect(),
            body: Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    };
    install_def_entry_scheme(table, stub, scheme, None, &HashMap::new(), &HashMap::new());
}

/// Finalize `jit` and publish each of `defns`' code into its binding's slot
/// in `module_path`'s GOT, as `compile_to_module`'s publication does
/// (compile-to-module §9.1.3), so a probed body's calls reach them. `jit`
/// must resolve that GOT (`Jit::new` over `tables`).
pub(crate) fn finalize_and_publish(
    jit: &mut Jit,
    tables: &DashMap<ModuleFullPath, SymbolTable>,
    module_path: &ModuleFullPath,
    defns: &[&Defn],
) {
    jit.finalize().expect("finalize");
    let table = tables.get(module_path).expect("the module's table");
    for defn in defns {
        let ptr = jit
            .get_ptr_by_name(&defn.name, defn.params().len())
            .expect("a finalized function");
        let slot = table
            .get(defn.name.as_ref())
            .and_then(cranelisp_types::Binding::callable_got_slot)
            .unwrap_or_else(|| panic!("'{}' claims a slot", defn.name));
        table.got.store_slot(slot, ptr);
    }
}

/// Test helper: wrap an expression in a synthetic zero-arg defn, compile via
/// `compile_to_module`, finalize JIT, execute, and return the i64 result.
///
/// The `check` parameter provides side-map data that is enriched onto the
/// defn's AST nodes before compilation (bridging old test code to the new
/// CheckResult-free API).
pub(crate) fn test_compile_and_run(
    expr: &Expr,
    check: &TestCheckResult,
    tables: &DashMap<ModuleFullPath, SymbolTable>,
) -> Result<i64, CranelispError> {
    let mut defn = Defn {
        name: Symbol::from("__expr__"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: expr.clone(),
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    };
    // Enrich the defn from CheckResult side maps (test bridge).
    enrich_defn_from_side_maps(&mut defn, &check.method_resolutions, &check.expr_types);

    let module = ModuleFullPath::from("user");
    let name = defn.name.clone();
    // Post-Phase-2: insert the defn into the shared symbol table so the
    // backend's `compile_to_module` reads its AST from there.
    {
        let mut st = tables
            .entry(module.clone())
            .or_insert_with(|| SymbolTable::new(module.clone()));
        install_def_entry_inner(
            &mut st,
            defn,
            None,
            &check.pattern_ctors,
            &check.resolved_targets,
        );
    }

    let mut jit = Jit::new(tables)?;
    let _artifacts = compile_names_to_module(
        module.clone(),
        std::slice::from_ref(&name),
        tables,
        jit.jit_module(),
        true,
    )?;
    // `compile_to_module` finalizes the JIT internally. The concrete fixture
    // owns a lifecycle-minted slot, while this helper invokes the entry symbol
    // directly by name.
    let ptr = jit.get_ptr_by_name(&name, 0)?;
    let func: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
    Ok(func())
}

/// Test helper: compile a program via `compile_to_module`, finalize JIT,
/// execute entry function, and return the i64 result.
///
/// Enriches defns from `check` side maps, settles each defn as a concrete body
/// binding with an introspection AST, then hands the name list to
/// `compile_to_module`. Bridges the test scaffolding to the backend API without
/// constructing lifecycle state directly.
pub(crate) fn test_compile_program_and_run(
    program: &[TopLevel],
    check: &TestCheckResult,
    tables: &DashMap<ModuleFullPath, SymbolTable>,
) -> Result<i64, CranelispError> {
    let module = ModuleFullPath::from("user");

    // Enrich and collect all TopLevel::Defn entries from the program,
    // plus default_method_defns and mono specialisations from the check
    // (historically injected into the program by finalize_module).
    let mut defns: Vec<Defn> = Vec::new();
    for tl in program {
        if let TopLevel::Defn(defn) = tl {
            let mut d = defn.clone();
            enrich_defn_from_side_maps(&mut d, &check.method_resolutions, &check.expr_types);
            defns.push(d);
        }
    }
    for d in &check.default_method_defns {
        let mut enriched = d.clone();
        enrich_defn_from_side_maps(&mut enriched, &check.method_resolutions, &check.expr_types);
        defns.push(enriched);
    }
    for mono in &check.mono_defns {
        // FIXME 0033 (resolved S81): `MonoDefn` no longer carries
        // `resolutions`/`expr_types` side maps — its `defn` AST is already
        // annotated by typecheck's `monomorphise_call`. Overlay only the
        // global test side maps (a no-op where the AST is already
        // annotated; keeps legacy scaffolding that pre-populates the
        // global maps working).
        let mut enriched = mono.defn.clone();
        enrich_defn_from_side_maps(&mut enriched, &check.method_resolutions, &check.expr_types);
        defns.push(enriched);
    }

    // Install ordinary defns. Multi-signature fixtures are installed by their
    // tests as one already-checked owned family, matching the production
    // typecheck boundary.
    let mut targets: Vec<CallableTarget> = Vec::new();
    let mut entry_name = None;
    {
        let mut st = tables
            .entry(module.clone())
            .or_insert_with(|| SymbolTable::new(module.clone()));
        for defn in defns {
            if defn.is_multi_sig() {
                let owner = defn.name.clone();
                targets.extend(st.codegen_targets().filter_map(|(target, _)| {
                    matches!(
                        &target,
                        CallableTarget::OverloadArm { owner: fq, .. }
                            if fq.module == module && fq.symbol == owner
                    )
                    .then_some(target)
                }));
            } else {
                let name = defn.name.clone();
                if defn
                    .variants
                    .first()
                    .is_some_and(|variant| variant.params.is_empty())
                {
                    entry_name = Some(name.clone());
                }
                install_def_entry_with_targets(&mut st, defn, &check.resolved_targets);
                targets.push(binding_target(&module, &name));
            }
        }
    }

    let mut jit = Jit::new(tables)?;
    // A trace form in a fixture covers the fixture's own module.
    let covered = std::collections::BTreeSet::from([module.clone()]);
    let _artifacts = compile_to_module(
        module.clone(),
        &targets_covering(&targets, &covered),
        tables,
        jit.jit_module(),
        true,
    )?;
    // `compile_to_module` finalizes the JIT internally. Each concrete fixture
    // owns a lifecycle-minted slot; the executed entry is the last zero-arg
    // defn and is invoked directly by its finalized JIT symbol.
    let entry_name = entry_name.ok_or_else(|| CranelispError::CodegenError {
        message: "no entry function (no zero-arg defn)".into(),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    })?;
    let ptr = jit.get_ptr_by_name(&entry_name, 0)?;
    let func: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
    Ok(func())
}

/// Build symbol tables with an Option type for ADT tests.
pub(crate) fn option_type_tables() -> DashMap<ModuleFullPath, SymbolTable> {
    sum_type_tables(&[("None", 0, 0), ("Some", 1, 1)])
}

/// Tables holding the type `main/Option` with the constructors `ctors`, each
/// `(name, tag, field count)` with `Int` fields. The tags decide the type's
/// case, so one fixture serves `Tags`, `Blocks` and `TagOrBlock`.
pub(crate) fn sum_type_tables(
    ctors: &[(&str, usize, usize)],
) -> DashMap<ModuleFullPath, SymbolTable> {
    use cranelisp_types::{
        Binding, CallableOrigin, ConcreteType, Decl, FQTypeName, MonoDefnVariant, MonoExpr,
        Realization, Scheme, Type, TypeDefInfo, TypeName, TypeRecord, Visibility,
    };

    let module = ModuleFullPath::from("main");
    let type_name = TypeName::from("Option");
    let fqtn = FQTypeName::new(module.clone(), type_name.clone());

    // Constructors are now Def entries; TypeDefInfo carries names only.
    let type_def_info = TypeDefInfo {
        name: fqtn.clone(),
        type_params: vec![],
        constructors: ctors.iter().map(|(name, ..)| Symbol::from(*name)).collect(),
    };

    let tables = DashMap::new();
    let mut st = SymbolTable::new(module.clone());

    // Insert type def
    st.install_binding(
        Symbol::from("Option"),
        Binding::new(
            Decl::Type(TypeRecord::Defined {
                info: type_def_info.clone(),
                docstring: None,
            }),
            Visibility::Public,
        ),
    )
    .expect("install Option type fixture");

    let mut install_ctor = |name: &str, tag: usize, field_count: usize, scheme_ty: Type| {
        let name = Symbol::from(name);
        st.install_concrete(
            name.clone(),
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: scheme_ty,
            },
            (0..field_count)
                .map(|i| Symbol::from(format!("f{i}")))
                .collect(),
            None,
            tag as u64,
            CallableOrigin::Ctor {
                type_name: fqtn.clone(),
                tag,
                field_count,
                type_def: None,
            },
            Realization::Body {
                view: MonoDefnVariant {
                    name,
                    params: vec![],
                    body: MonoExpr::IntLit {
                        value: tag as i64,
                        span: Span::SYNTHETIC,
                        ty: ConcreteType::Int,
                    },
                    span: Span::SYNTHETIC,
                    mode_summary: None,
                },
                code: None,
            },
            None,
            vec![],
            Visibility::Public,
        )
        .expect("install constructor fixture");
    };

    for &(name, tag, field_count) in ctors {
        let result = Type::ADT(fqtn.clone(), vec![]);
        let scheme_ty = if field_count == 0 {
            result
        } else {
            Type::Fn(vec![Type::Int; field_count], Box::new(result))
        };
        install_ctor(name, tag, field_count, scheme_ty);
    }

    tables.insert(module, st);
    tables
}

// ----- Sprint 58 Wave 2: Decision 36 + Decision 23 unit tests -----
//
// These tests cover the architectural reconciliation landed in Sprint 58
// Wave 2: bare-name + Linkage::Local function declarations uniformly across
// all modules (Decision 36), and `__cranelisp_got_{M}` defined as
// Linkage::Export data symbol in the .o (Decision 23 — Bug B fix).

/// Helper: make an ObjectModule for these tests (PIC enabled).
pub(crate) fn make_object_module() -> cranelift_object::ObjectModule {
    use cranelift_module::default_libcall_names;
    use cranelift_object::ObjectBuilder;

    let isa = crate::cache::object::build_isa(true).unwrap();
    let builder = ObjectBuilder::new(isa, "test", default_libcall_names()).unwrap();
    cranelift_object::ObjectModule::new(builder)
}

/// The GOT data symbol `module`'s table answers.
pub(crate) fn got_symbol_of(
    tables: &DashMap<ModuleFullPath, SymbolTable>,
    module: &ModuleFullPath,
) -> String {
    let table = tables.get(module).expect("the module has a table");
    table.got_data_symbol().to_string()
}

/// An empty table at `path` over a fresh leaked slab exported as
/// `exported_as`, as a loaded platform's is.
pub(crate) fn static_backed_table(path: &str, exported_as: &str) -> SymbolTable {
    use cranelisp_types::{GOT_TABLE_SIZE, GotTable, LinkerSymbol};
    use std::sync::atomic::AtomicPtr;
    let slab: &'static [AtomicPtr<u8>; GOT_TABLE_SIZE] =
        Box::leak(Box::new(std::array::from_fn(|_| {
            AtomicPtr::new(std::ptr::null_mut())
        })));
    let mut table = SymbolTable::new(ModuleFullPath::from(path));
    table.got = std::sync::Arc::new(GotTable::with_static_backing(
        slab,
        LinkerSymbol::from(exported_as),
    ));
    table
}

/// The GOT data symbols an emitted object imports and exports, each sorted.
pub(crate) struct ObjectGotSymbols {
    pub imports: Vec<String>,
    pub exports: Vec<String>,
}

/// Read every symbol of `bytes` whose name holds `cranelisp_got`, without
/// Mach-O's one added underscore.
pub(crate) fn object_got_symbols(bytes: &[u8]) -> ObjectGotSymbols {
    use ::object::{BinaryFormat, Object, ObjectSymbol};
    let object = ::object::File::parse(bytes).expect("the emitted object parses");
    let macho = object.format() == BinaryFormat::MachO;
    let mut symbols = ObjectGotSymbols {
        imports: Vec::new(),
        exports: Vec::new(),
    };
    for symbol in object.symbols() {
        let name = symbol.name().unwrap_or("");
        if !name.contains("cranelisp_got") {
            continue;
        }
        let name = if macho { &name[1..] } else { name }.to_string();
        if symbol.is_undefined() {
            symbols.imports.push(name);
        } else {
            symbols.exports.push(name);
        }
    }
    symbols.imports.sort();
    symbols.exports.sort();
    symbols
}

/// Helper: build a single-defn symbol table with `got_slot: Some(slot)` so
/// the GOT-data emission step has a slot to populate.
pub(crate) fn table_with_def_and_slot(
    module: &ModuleFullPath,
    defn: Defn,
    slot: usize,
) -> DashMap<ModuleFullPath, SymbolTable> {
    let tables = DashMap::new();
    let mut st = SymbolTable::new(module.clone());
    install_def_entry_at_slot(&mut st, defn, slot);
    tables.insert(module.clone(), st);
    tables
}

/// Helper: trivial zero-arg defn returning an int literal.
pub(crate) fn make_int_defn(name: &str, value: i64) -> Defn {
    Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    }
}

// =========================================================================
// Vec query family (vec-get/vec-set/vec-push/vec-len) as first-class
// values must inline-emit in the generated wrapper, never call through a GOT
// slot. Post S102 FIXME-0476 (change-set B1-be), these entries use
// `Life::Inline` — no slot at all, so "resolvable but not slot-callable" is a
// lifecycle state, not an allocated-but-NULL slot (Principle 20).
// (`design/backend/ownership-codegen.md` §12.7/§13.2; e2e guards:
// `tests/vec_query_value_use.rs`.)
// =========================================================================

/// Install a slotless inline Vec primitive. Value-use wrappers receive the
/// concrete element type at the reference site, not from a shared extern body.
pub(crate) fn insert_inline_vec_query_entry(
    st: &mut SymbolTable,
    name: &str,
    param_names: &[&str],
    ty: Type,
) {
    use cranelisp_types::Scheme;
    let scheme = Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty,
    };
    st.install_inline(
        Symbol::from(name),
        scheme,
        param_names.iter().map(|s| Symbol::from(*s)).collect(),
        None,
        0,
        None,
        Visibility::Public,
    )
    .expect("install inline primitive fixture");
}

/// The `(Option a)` type in `primitives`.
pub(crate) fn primitives_option(arg: Type) -> Type {
    Type::adt(
        ModuleFullPath::from("primitives"),
        cranelisp_types::TypeName::from("Option"),
        vec![arg],
    )
}

/// Install `primitives/Option` as the declarations seed it: `None` a bare tag
/// 0 and `Some` a one-field node of tag 1, each under its canonical member
/// key.
pub(crate) fn install_primitives_option(st: &mut SymbolTable) {
    install_primitives_option_tagged(st, 0, 1);
}

/// [`install_primitives_option`] with the constructors at `none_tag` and
/// `some_tag`, which decide the type's case.
pub(crate) fn install_primitives_option_tagged(
    st: &mut SymbolTable,
    none_tag: usize,
    some_tag: usize,
) {
    use cranelisp_types::{FQTypeName, Scheme, TypeDefInfo, TypeName};
    let type_name = FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Option"));
    install_type_fixture(
        st,
        Symbol::from("Option"),
        TypeDefInfo {
            name: type_name.clone(),
            type_params: vec![Symbol::from("a")],
            constructors: vec![Symbol::from("None"), Symbol::from("Some")],
        },
    );
    let option_a = primitives_option(Type::Var(0));
    for (ctor, tag, fields, ty) in [
        ("None", none_tag, vec![], option_a.clone()),
        (
            "Some",
            some_tag,
            vec![Symbol::from("value")],
            Type::Fn(vec![Type::Var(0)], Box::new(option_a.clone())),
        ),
    ] {
        let field_count = fields.len();
        st.install_template(
            cranelisp_types::member_key("Option", ctor),
            Scheme {
                type_vars: vec![0],
                constraints: HashMap::new(),
                ty,
            },
            fields,
            None,
            tag as u64,
            cranelisp_types::CallableOrigin::Ctor {
                type_name: type_name.clone(),
                tag,
                field_count,
                type_def: None,
            },
            cranelisp_types::TemplateBody::Synth(cranelisp_types::SynthSpec::new(DefnVariant {
                params: vec![],
                body: Expr::IntLit {
                    value: tag as i64,
                    span: Span::SYNTHETIC,
                    inferred_type: Some(Box::new(Type::Int)),
                },
                span: Span::SYNTHETIC,
            })),
            cranelisp_types::TemplateKind::Parametric,
            vec![],
            Visibility::Public,
        )
        .expect("install Option constructor fixture");
    }
}

/// Install slotless inline `vec-get` and `vec-set` with their robust schemes
/// over `(Vec elem)`.
pub(crate) fn install_robust_vec_primitives(st: &mut SymbolTable, elem: Type) {
    let vec = Type::adt(
        ModuleFullPath::from("primitives"),
        cranelisp_types::TypeName::from("Vec"),
        vec![elem.clone()],
    );
    insert_inline_vec_query_entry(
        st,
        "vec-get",
        &["v", "idx"],
        Type::Fn(
            vec![vec.clone(), Type::Int],
            Box::new(primitives_option(elem.clone())),
        ),
    );
    insert_inline_vec_query_entry(
        st,
        "vec-set",
        &["v", "idx", "val"],
        Type::Fn(
            vec![vec.clone(), Type::Int, elem],
            Box::new(primitives_option(vec)),
        ),
    );
}

/// Tables holding only a `primitives` module with `Option` and the robust
/// `(Vec Int)` forms: what a static `vec-get` or `vec-set` site reads.
pub(crate) fn robust_vec_tables() -> DashMap<ModuleFullPath, SymbolTable> {
    robust_vec_tables_tagged(0, 1)
}

/// [`robust_vec_tables`] with `Option`'s constructors at `none_tag` and
/// `some_tag`.
pub(crate) fn robust_vec_tables_tagged(
    none_tag: usize,
    some_tag: usize,
) -> DashMap<ModuleFullPath, SymbolTable> {
    let prims = ModuleFullPath::from("primitives");
    let mut st = SymbolTable::new(prims.clone());
    install_primitives_option_tagged(&mut st, none_tag, some_tag);
    install_robust_vec_primitives(&mut st, Type::Int);
    let tables = DashMap::new();
    tables.insert(prims, st);
    tables
}

/// Take one more counted reference to the live block `raw`, held by the test
/// until it releases it.
pub(crate) fn retain_block(raw: i64) {
    // SAFETY: the caller passes a live block, which the borrow does not outlive.
    let held = unsafe { cranelisp_intrinsics::handle::Borrowed::from_abi(&raw) }.to_owned();
    let _ = held.into_raw();
}

/// Read an `Option` value a robust form returned: `None` for the bare tag 0,
/// otherwise the field of a tag-1 node.
///
/// SAFETY of the read: a word `OPTION_REPR` reads as a block must be a live
/// ADT node.
pub(crate) fn read_option(value: i64) -> Option<i64> {
    use cranelisp_intrinsics::alloc::HeapAdt;
    if let cranelisp_types::SumWord::Tag(tag) = cranelisp_types::OPTION_REPR.classify(value as u64)
    {
        assert_eq!(tag, 0, "a bare Option value is the None tag");
        return None;
    }
    let base = value as *const u8;
    // SAFETY: per the caller's obligation, `value` is a live ADT node.
    let (tag, field) = unsafe {
        (
            *(base.add(HeapAdt::TAG_OFFSET as usize) as *const i64),
            *(base.add(HeapAdt::field_offset(0) as usize) as *const i64),
        )
    };
    assert_eq!(tag, 1, "an Option node is Some");
    Some(field)
}

/// [`read_option`] for a uniquely held result: a `Some` node is freed and its
/// field's reference passes to the caller.
pub(crate) fn take_option(value: i64) -> Option<i64> {
    let field = read_option(value)?;
    // SAFETY: `read_option` found a live node, which the caller held alone.
    unsafe { cranelisp_intrinsics::alloc::dealloc(value as *mut u8) };
    Some(field)
}

/// The robust result `Option` gives under [`install_primitives_option`]: a
/// failure tag 0 and a success tag 1, built with `alloc`.
pub(crate) fn option_result(
    alloc: cranelift_module::FuncId,
) -> crate::compiler::vec_codegen::RobustResult {
    crate::compiler::vec_codegen::RobustResult {
        sum: crate::compiler::RobustSum {
            failure_tag: 0,
            success_tag: 1,
            repr: cranelisp_types::OPTION_REPR,
        },
        alloc,
    }
}

/// Read element `idx` from a Vec base pointer (layout per Decision 11:
/// `[size@+0 | rc@+8 | len@+16 | cap@+24 | data_ptr@+32]`). Test-only inline
/// (Decision 0048 backend dep-ban — no `cranelisp-primitives` dep).
///
/// SAFETY: `ptr` must be a valid Vec base pointer with `idx < len`.
pub(crate) fn vec_elem_for_test(ptr: i64, idx: usize) -> i64 {
    unsafe {
        let data_ptr = *((ptr as *const u8).add(32) as *const *const i64);
        *data_ptr.add(idx)
    }
}

/// Shared fixture driver for the vec-query fn-as-value seam: builds a
/// `primitives` table holding slotless inline Vec-query
/// entries and a `user` module with the given consumer defn, compiles the
/// consumer, and runs it end-to-end. Returns the consumer's i64 result.
pub(crate) fn run_vec_query_value_consumer(consumer: Defn) -> i64 {
    let user = ModuleFullPath::from("user");
    let prims = ModuleFullPath::from("primitives");
    let vec_int = || {
        Type::adt(
            ModuleFullPath::from("primitives"),
            cranelisp_types::TypeName::from("Vec"),
            vec![Type::Int],
        )
    };

    let tables = empty_tables();
    {
        let mut pst = SymbolTable::new(prims.clone());
        insert_inline_vec_query_entry(
            &mut pst,
            "vec-len",
            &["v"],
            Type::Fn(vec![vec_int()], Box::new(Type::Int)),
        );
        install_primitives_option(&mut pst);
        install_robust_vec_primitives(&mut pst, Type::Int);
        insert_inline_vec_query_entry(
            &mut pst,
            "vec-push",
            &["v", "val"],
            Type::Fn(vec![vec_int(), Type::Int], Box::new(vec_int())),
        );
        tables.insert(prims.clone(), pst);
    }
    let consumer_name = consumer.name.clone();
    {
        // S110 W2 (KC-K8): the value-position vec-query primitive `Var`
        // (`(let [f vec-get] …)`) reads its carrier at the fn-as-value gate /
        // vec-query discrimination — populate it with `{primitives, <prim>}`, the
        // storage FQ the producer records for such a value ref.
        let mut resolved_targets = HashMap::new();
        for variant in &consumer.variants {
            collect_vec_query_value_carriers(&variant.body, &mut resolved_targets);
        }
        let mut st = SymbolTable::new(user.clone());
        install_def_entry_at_slot_with_targets(&mut st, consumer.clone(), 0, &resolved_targets);
        tables.insert(user.clone(), st);
    }

    // Register both GOT data symbols. The user slab backs the consumer's own
    // slot write; the primitives slab is what the DEFECTIVE path GOT-indirects
    // through (registering it makes the RED failure the production SIGSEGV,
    // not an unresolved-symbol artifact).
    let gots = [&user, &prims].map(|m| {
        let table = tables.get(m).expect("table");
        (table.got_data_symbol(), table.got.base_ptr())
    });
    let extras = gots
        .each_ref()
        .map(|(symbol, base)| (symbol.as_ref(), *base));

    let mut jit = Jit::new_with_symbols(&extras).expect("jit init");
    compile_names_to_module(
        user.clone(),
        std::slice::from_ref(&consumer_name),
        &tables,
        jit.jit_module(),
        true,
    )
    .expect("vec-query value-use consumer must compile");

    let ptr = jit
        .get_ptr_by_name(&consumer_name, 0)
        .expect("finalize consumer");
    assert!(
        !ptr.is_null(),
        "consumer must finalize to a non-null fn ptr"
    );
    let func: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
    func()
}

/// Fully-annotated `(Vec Int)` literal `[e0 e1 ...]` fixture node.
pub(crate) fn vec_int_lit(elements: &[i64], span_base: u32) -> Expr {
    let vec_int = Type::adt(
        ModuleFullPath::from("primitives"),
        cranelisp_types::TypeName::from("Vec"),
        vec![Type::Int],
    );
    Expr::VecLit {
        elements: elements
            .iter()
            .enumerate()
            .map(|(i, &v)| Expr::IntLit {
                value: v,
                span: Span::new(span_base + i as u32, span_base + i as u32 + 1),
                inferred_type: Some(Box::new(Type::Int)),
            })
            .collect(),
        span: Span::new(span_base, span_base + elements.len() as u32 + 1),
        inferred_type: Some(Box::new(vec_int)),
    }
}

/// `(let [f <prim>] (f <args...>))` consumer fixture: the vec-query primitive
/// referenced as a VALUE (resolved_call: None — the fn-as-value fall-through
/// in `compile_var`), then applied through the local closure binding.
pub(crate) fn vec_query_value_consumer(
    prim: &str,
    prim_ty: Type,
    args: Vec<Expr>,
    result_ty: Type,
) -> Defn {
    let body = Expr::Let {
        bindings: vec![(
            Symbol::from("f"),
            Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from(prim),
                span: Span::new(10, 17),
                resolved_call: None,
                inferred_type: Some(Box::new(prim_ty.clone())),
            },
        )],
        body: Box::new(Expr::Apply {
            callee: Box::new(Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("f"),
                span: Span::new(20, 21),
                resolved_call: None,
                inferred_type: Some(Box::new(prim_ty)),
            }),
            args,
            span: Span::new(19, 60),
            resolved_call: None,
            inferred_type: Some(Box::new(result_ty.clone())),
        }),
        span: Span::new(5, 61),
        inferred_type: Some(Box::new(result_ty)),
    };
    Defn {
        name: Symbol::from("use-vec-query"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body,
            span: Span::new(0, 62),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 62),
    }
}

/// A standalone canonical drop-glue registry for unit fixtures that build an
/// inner [`crate::compiler::FnCompiler`] directly (S118 slice S0). Production
/// owns exactly one registry per `compile_to_module`; a fixture that constructs
/// a compiler by hand owns one for the fixture's duration.
pub(crate) fn probe_glue_registry(
    module_path: ModuleFullPath,
    intrinsic_ids: &crate::jit::IntrinsicFuncIds,
) -> crate::drop_glue::DropGlueRegistry {
    crate::drop_glue::DropGlueRegistry::new(
        module_path,
        intrinsic_ids
            .dealloc
            .expect("probe: runtime/dealloc declared"),
    )
}

/// Count the RELEASE operations a rendered CLIF body performs on its own heap
/// values (S118 slice S6 — the shared counting instrument for the RC fence
/// cells).
///
/// After the consumer migration a release takes one of two forms, and a cell
/// that watches only one of them silently stops measuring:
///
/// - a `call` to a **canonical drop glue** — the release ABI `(i64) -> ()`, one
///   heap word in and nothing out, so its signature is unmistakable in the CLIF
///   preamble (`sigN = (i64) system_v`); this is now every scope-exit, match and
///   capture release;
/// - an **inline** `atomic_rmw.i64 sub` — the remaining per-site RC decs
///   (`heap::emit_rc_dec*`, the Vec-op temporary release) that are not type
///   glue.
///
/// The sum is "how many times does this body release something", which is the
/// question every 0781/0782-class fence actually asks.
pub(crate) fn count_release_ops(clif: &str) -> usize {
    let release_sigs: Vec<&str> = clif
        .lines()
        .filter_map(|l| {
            let l = l.trim();
            let (name, rest) = l.split_once(" = ")?;
            (name.starts_with("sig") && rest == "(i64) system_v").then_some(name)
        })
        .collect();
    let release_fns: Vec<&str> = clif
        .lines()
        .filter_map(|l| {
            let l = l.trim();
            let (name, rest) = l.split_once(" = ")?;
            let sig = rest.rsplit(' ').next()?;
            (name.starts_with("fn") && release_sigs.contains(&sig)).then_some(name)
        })
        .collect();
    let glue_calls = clif
        .lines()
        .filter(|l| {
            release_fns
                .iter()
                .any(|f| l.contains(&format!("call {f}(")))
        })
        .count();
    glue_calls + clif.matches("atomic_rmw.i64 sub").count()
}

/// Compile `(defn f [p0 ..] body)` in module `user` against `tables` and return
/// its CLIF. `params` spells each parameter's type and `result` the return
/// type; `carriers` are the span-keyed dispatch carriers the body's references
/// need (for a primitive, `{primitives, name}` on the `Apply` and callee spans).
pub(crate) fn probe_caller_clif(
    tables: &DashMap<ModuleFullPath, SymbolTable>,
    carriers: &HashMap<Span, cranelisp_types::FQSymbol>,
    params: &[Type],
    result: Type,
    body: Expr,
) -> String {
    let user = ModuleFullPath::from("user");
    let defn = Defn {
        name: Symbol::from("f"),
        docstring: None,
        variants: vec![DefnVariant {
            params: (0..params.len())
                .map(|i| (Symbol::from(format!("p{i}")), None))
                .collect(),
            body,
            span: Span::new(0, 1000),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 1000),
    };
    insert_user_fn_stub_typed(
        &mut tables
            .entry(user.clone())
            .or_insert_with(|| SymbolTable::new(user.clone())),
        "f",
        params,
        result,
    );
    let mut jit = Jit::new_with_symbols(&[]).expect("jit");
    try_compile_defns_in_module(&[&defn], &[], carriers, tables, user, jit.jit_module())
        .expect("probe: f compiles")
        .into_iter()
        .next()
        .expect("probe: one compiled defn")
}

/// A rendered CLIF function as `(label, instruction lines)` per block, in
/// layout order.
pub(crate) fn clif_blocks(clif: &str) -> Vec<(String, Vec<String>)> {
    let mut out: Vec<(String, Vec<String>)> = Vec::new();
    for line in clif.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("block") && trimmed.ends_with(':') {
            let label = trimmed
                .split(['(', ':'])
                .next()
                .unwrap_or_default()
                .to_string();
            out.push((label, Vec::new()));
        } else if let Some((_, body)) = out.last_mut()
            && !trimmed.is_empty()
            && trimmed != "}"
        {
            body.push(trimmed.to_string());
        }
    }
    out
}

/// Every `fnN` reference a rendered function declares for the module function
/// `id`. Each `declare_func_in_func` makes a fresh one.
pub(crate) fn clif_func_refs(clif: &str, id: cranelift_module::FuncId) -> Vec<String> {
    let name = format!("u0:{}", id.as_u32());
    clif.lines()
        .map(str::trim)
        .filter_map(|line| {
            let (lhs, rhs) = line.split_once(" = ")?;
            (lhs.starts_with("fn") && rhs.split_whitespace().any(|w| w == name))
                .then(|| lhs.to_string())
        })
        .collect()
}

/// The first `fnN` reference a rendered function uses for the module function
/// `id`.
pub(crate) fn clif_func_ref(clif: &str, id: cranelift_module::FuncId) -> String {
    clif_func_refs(clif, id)
        .into_iter()
        .next()
        .unwrap_or_else(|| panic!("no reference to u0:{}\n{clif}", id.as_u32()))
}

/// The module function each `op` instruction of a rendered function names, in
/// body order, by `FuncId` index: `op` is `"call"` or `"func_addr.i64"`.
pub(crate) fn clif_fn_operands(clif: &str, op: &str) -> Vec<u32> {
    let refs: HashMap<&str, u32> = clif
        .lines()
        .map(str::trim)
        .filter_map(|line| {
            let (lhs, rhs) = line.split_once(" = ")?;
            let index = rhs
                .split_whitespace()
                .find_map(|w| w.strip_prefix("u0:")?.parse().ok())?;
            lhs.starts_with("fn").then_some((lhs, index))
        })
        .collect();
    clif.lines()
        .filter_map(|line| {
            let mut words = line.split_whitespace().skip_while(|w| *w != op);
            words.next()?;
            let operand = words.next()?;
            let name = operand.split(['(', ',']).next()?;
            refs.get(name).copied()
        })
        .collect()
}
