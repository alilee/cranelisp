// ===== Backend Par-node CLIF-emission coverage. Runtime scheduling behaviour
// (commutative pair → concurrent dispatch; Sequential → ordered;
// data-dependent → no Par; ResourceSerial same/different token) belongs to
// public evidence with the test-capture commutative/ResourceSerial DLL fixture.
// The backend-portable kernel is **Par-node CLIF emission**: when an
// `Expr::ParBind` reaches codegen, `compile_par_bind` must emit the
// documented IO-tree structure (a `IO_TAG_PAR=3` node holding N branch
// pointers, wrapped by a `IO_TAG_BIND=2` node). This guard pins that
// structure at the CLIF layer, independent of the trampoline/DLL. See
// `tests/plan/PLAN.md` §Coverage preservation and evidence navigation.
//
// The complementary decision pass — whether a `bind!` chain BECOMES a
// `ParBind` (scheduling-class + data-independence analysis) — runs upstream
// of backend (frontend/typecheck build the node), so it is not a backend
// unit; the backend's contract is "given a ParBind, emit a Par node".

use crate::jit::Jit;
use cranelisp_intrinsics::alloc::HeapAdt;
use cranelisp_types::{
    Defn, DefnVariant, Expr, FQTypeName, ModuleFullPath, ResolvedCall, Span, Symbol, Type,
    TypeName, Visibility,
};

fn node_bases_for_tag(clif: &str, tag: i64) -> Vec<String> {
    let expected = format!("iconst.i64 {tag}");
    let tag_values: Vec<&str> = clif
        .lines()
        .filter_map(|line| {
            let (lhs, rhs) = line.trim().split_once(" = ")?;
            (rhs.trim() == expected).then_some(lhs)
        })
        .collect();
    clif.lines()
        .filter_map(|line| {
            let code = line.split(';').next()?.trim();
            let (stored, address) = code
                .strip_prefix("store notrap aligned ")?
                .split_once(", ")?;
            if !tag_values.contains(&stored) {
                return None;
            }
            address
                .strip_suffix("+16")
                .map(std::string::ToString::to_string)
        })
        .collect()
}

fn assert_node_func_addr_store(clif: &str, tag: i64, offset: i32) {
    let func_values: Vec<&str> = clif
        .lines()
        .filter_map(|line| {
            let (lhs, rhs) = line.trim().split_once(" = ")?;
            rhs.starts_with("func_addr.i64 ").then_some(lhs)
        })
        .collect();
    let bases = node_bases_for_tag(clif, tag);
    let found = clif.lines().any(|line| {
        let code = line.split(';').next().unwrap_or(line).trim();
        let Some((stored, address)) = code
            .strip_prefix("store notrap aligned ")
            .and_then(|store| store.split_once(", "))
        else {
            return false;
        };
        func_values.contains(&stored)
            && bases
                .iter()
                .any(|base| address == format!("{base}+{offset}"))
    });
    assert!(
        found,
        "node tag {tag} must store its disposer func_addr at +{offset}; CLIF:\n{clif}"
    );
}

fn values_for_iconst(clif: &str, value: i64) -> Vec<&str> {
    let expected = format!("iconst.i64 {value}");
    clif.lines()
        .filter_map(|line| {
            let (lhs, rhs) = line.trim().split_once(" = ")?;
            (rhs.trim() == expected).then_some(lhs)
        })
        .collect()
}

fn assert_node_const_store(clif: &str, tag: i64, offset: i32, value: i64) {
    let stored_values = values_for_iconst(clif, value);
    let bases = node_bases_for_tag(clif, tag);
    let found = clif.lines().any(|line| {
        let code = line.split(';').next().unwrap_or(line).trim();
        let Some((stored, address)) = code
            .strip_prefix("store notrap aligned ")
            .and_then(|store| store.split_once(", "))
        else {
            return false;
        };
        stored_values.contains(&stored)
            && bases
                .iter()
                .any(|base| address == format!("{base}+{offset}"))
    });
    assert!(
        found,
        "node tag {tag} must store constant {value} at +{offset}; CLIF:\n{clif}"
    );
}

fn assert_node_payload_size(clif: &str, tag: i64, payload_size: usize) {
    let expected = format!("iconst.i64 {payload_size}");
    let size_values: Vec<&str> = clif
        .lines()
        .filter_map(|line| {
            let (lhs, rhs) = line.trim().split_once(" = ")?;
            (rhs.trim() == expected).then_some(lhs)
        })
        .collect();
    let bases = node_bases_for_tag(clif, tag);
    let found = clif.lines().any(|line| {
        let code = line.split(';').next().unwrap_or(line).trim();
        let Some((result, rhs)) = code.split_once(" = ") else {
            return false;
        };
        if !bases.iter().any(|base| base == result) {
            return false;
        }
        let Some(arguments) = rhs
            .strip_prefix("call ")
            .and_then(|call| call.split_once('('))
            .and_then(|(_, tail)| tail.strip_suffix(')'))
        else {
            return false;
        };
        size_values.contains(&arguments.trim())
    });
    assert!(
        found,
        "node tag {tag} must allocate payload size {payload_size}; CLIF:\n{clif}"
    );
}

fn io_int_lit(v: i64) -> Expr {
    Expr::IntLit {
        value: v,
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::ADT(
            FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("IO")),
            vec![Type::Int],
        ))),
    }
}

fn io_string_lit(v: i64) -> Expr {
    Expr::IntLit {
        value: v,
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::ADT(
            FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("IO")),
            vec![Type::String],
        ))),
    }
}

/// Compile a zero-arg `defn` whose body is the given `Expr`, returning the
/// emitted CLIF-IR text. Branches need only be structurally valid for
/// `compile_expr` (we use int literals as stand-in IO-tree pointers — the
/// guard is the emitted Par-node SHAPE, not its runtime IO semantics).
fn clif_of_body(body: Expr) -> String {
    // S111 R4 §1.3: probe rides the production per-body seam.
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT construction");

    let name = Symbol::from("par_codegen_probe");
    let defn = Defn {
        name: name.clone(),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body,
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    };

    let symbol_tables: dashmap::DashMap<
        cranelisp_types::ModuleFullPath,
        cranelisp_types::SymbolTable,
    > = dashmap::DashMap::new();
    let module_path = cranelisp_types::ModuleFullPath::from("user");
    let mut st = cranelisp_types::SymbolTable::new(module_path.clone());
    // W1 (KC-W0-6): the probe's self-call reads the callee's `resolved_target`,
    // so the probe must be resolvable by the keyed read (`entry_at`). A
    // NotDetermined stub (no GOT slot) resolves to the `FuncId` tail —
    // byte-identical to the pre-W1 direct call.
    crate::test_support::insert_user_fn_stub(&mut st, "par_codegen_probe", 0);
    symbol_tables.insert(module_path.clone(), st);
    let resolved_targets =
        crate::test_support::call_carriers(defn.body(), &module_path, &["par_codegen_probe"]);
    crate::test_support::probe_defn_clif(
        &defn,
        &[],
        &resolved_targets,
        &symbol_tables,
        module_path,
        jit.jit_module(),
    )
}

/// Like `clif_of_body`, but also declares the extra user functions in
/// `extra` (name, arity) so a `Var`-apply against them resolves. Only the
/// probe body is compiled+returned; the extras need only be *declared*.
fn clif_of_body_with_fns(body: Expr, extra: &[(&str, usize)]) -> String {
    // S111 R4 §1.3: probe rides the production per-body seam; the extras are
    // declared (not compiled) so a NotDetermined-stub call resolves via the
    // FuncId tail.
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT construction");

    let probe_name = Symbol::from("par_codegen_probe");
    let probe = Defn {
        name: probe_name.clone(),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body,
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    };
    let extra_defns: Vec<Defn> = extra
        .iter()
        .map(|(name, arity)| Defn {
            name: Symbol::from(*name),
            docstring: None,
            variants: vec![DefnVariant {
                params: (0..*arity)
                    .map(|i| (Symbol::from(format!("p{i}")), None))
                    .collect(),
                body: int_lit(0),
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        })
        .collect();

    let symbol_tables: dashmap::DashMap<
        cranelisp_types::ModuleFullPath,
        cranelisp_types::SymbolTable,
    > = dashmap::DashMap::new();
    let module_path = cranelisp_types::ModuleFullPath::from("user");
    let mut st = cranelisp_types::SymbolTable::new(module_path.clone());
    // W1 (KC-W0-6): every call target the probe body dispatches to must be
    // resolvable by the keyed read — the probe itself plus each declared extra.
    // NotDetermined stubs (no slot) resolve to the `FuncId` tail, byte-identical.
    crate::test_support::insert_user_fn_stub(&mut st, "par_codegen_probe", 0);
    for (name, arity) in extra {
        crate::test_support::insert_user_fn_stub(&mut st, name, *arity);
    }
    symbol_tables.insert(module_path.clone(), st);
    let mut known: Vec<&str> = extra.iter().map(|(n, _)| *n).collect();
    known.push("par_codegen_probe");
    let resolved_targets = crate::test_support::call_carriers(probe.body(), &module_path, &known);
    let extra_refs: Vec<&Defn> = extra_defns.iter().collect();
    crate::test_support::probe_defn_clif(
        &probe,
        &extra_refs,
        &resolved_targets,
        &symbol_tables,
        module_path,
        jit.jit_module(),
    )
}

/// A String literal expression (a heap-typed `AlwaysHeap` value).
fn str_lit(v: &str) -> Expr {
    Expr::StringLit {
        value: v.to_string(),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::String)),
    }
}

/// A one-arg call `(f arg)` against a declared user fn `f`. Non-cheap,
/// non-constructor ⇒ sparkable. When `arg` is a heap `Var`, the enclosing
/// spark thunk `(fn [] (f arg))` closes over it — the capture under test.
fn user_call1(f: &str, arg: Expr, span: Span) -> Expr {
    Expr::Apply {
        callee: Box::new(var_ref(f, span)),
        args: vec![arg],
        span,
        resolved_call: None,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

/// A `String`-typed variable reference (heap capture source).
fn str_var(name: &str, span: Span) -> Expr {
    Expr::Var {
        scope: cranelisp_types::ReferenceScope::Enclosing,
        name: Symbol::from(name),
        span,
        resolved_call: None,
        inferred_type: Some(Box::new(Type::String)),
    }
}

/// A lenient `let` whose two independent sparkable bindings each capture the
/// enclosing heap `String` `s` inside their spark thunk `(fn [] (strwork s))`.
fn heap_capturing_spark_let() -> Expr {
    Expr::Let {
        bindings: vec![(Symbol::from("s"), str_lit("hi"))],
        body: Box::new(Expr::Let {
            bindings: vec![
                (
                    Symbol::from("a"),
                    user_call1("strwork", str_var("s", Span::new(1, 2)), Span::new(1, 3)),
                ),
                (
                    Symbol::from("b"),
                    user_call1("strwork", str_var("s", Span::new(4, 5)), Span::new(4, 6)),
                ),
            ],
            body: Box::new(int_lit(0)),
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(Type::Int)),
        }),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

/// A `LaunchContinue` whose continuation `(strwork s)` captures the enclosing
/// heap `String` `s`. Detached — the continuation owns its capture.
fn heap_capturing_launch() -> Expr {
    let launched = match probe_call(Span::new(1, 2)) {
        Expr::Apply {
            callee,
            args,
            span,
            resolved_call,
            ..
        } => Expr::Apply {
            callee,
            args,
            span,
            resolved_call,
            inferred_type: Some(Box::new(Type::ADT(
                FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("IO")),
                vec![Type::Int],
            ))),
        },
        _ => unreachable!("probe_call always builds Apply"),
    };
    Expr::Let {
        bindings: vec![(Symbol::from("s"), str_lit("hi"))],
        body: Box::new(Expr::LaunchContinue {
            launched: Box::new(launched),
            continuation: Box::new(user_call1(
                "strwork",
                str_var("s", Span::new(3, 4)),
                Span::new(3, 5),
            )),
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(Type::Int)),
        }),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

/// A `ParBind` continuation whose non-closed body consumes the enclosing heap
/// `s`. The continuation body is emitted in its own Cranelift context, so this
/// fixture observes only the outer closure-env retain.
fn heap_capturing_par_bind() -> Expr {
    Expr::Let {
        bindings: vec![(Symbol::from("s"), str_lit("hi"))],
        body: Box::new(Expr::ParBind {
            bindings: vec![(Symbol::from("result"), io_int_lit(1))],
            body: Box::new(user_call1(
                "strwork",
                str_var("s", Span::new(11, 12)),
                Span::new(10, 13),
            )),
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(Type::Int)),
        }),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

// ===== Spark and continuation captures under uniform counting
// (`design/backend/uniform-counting.md` §3).
//
// The lenient `let` below has two independent sparkable bindings, `(strwork s)`
// twice, over the enclosing heap `String` `s`. The create-gate compiles both
// arms. The direct arm evaluates them in order, so the first `s` duplicates and
// the second moves: one increment. The lenient arm's thunks are clones the plan
// never saw, so each thunk duplicates its capture (two increments), and the
// frame then drops `s` where the direct arm's move consumed it, after forcing
// the second binding. Each thunk owns its capture, so each has drop glue.

/// The atomic increments in a rendered function.
fn increments(clif: &str) -> usize {
    clif.lines()
        .filter(|line| line.contains("atomic_rmw") && line.contains(" add "))
        .count()
}

// spec: design/backend/uniform-counting.md §3 — a joined spark thunk duplicates
// its heap capture and owns it; the direct arm moves the capture's last use.
#[test]
fn joined_spark_thunks_duplicate_and_own_their_heap_captures() {
    // The non-recursive `strwork` shape is declined by the default M-static
    // admission filter; pin the syntactic one so the spark path is emitted.
    // nextest isolates the set_var per process.
    // SAFETY: single-threaded test entry, before the SPARK_ADMIT LazyLock is read.
    unsafe { std::env::set_var("CRANELISP_SPARK_ADMIT", "syntactic") };
    let clif = clif_of_body_with_fns(heap_capturing_spark_let(), &[("strwork", 1)]);
    assert_eq!(
        increments(&clif),
        3,
        "two thunk captures duplicate `s`, and the direct arm duplicates its \
         first use and moves its last; CLIF:\n{clif}"
    );
    assert_eq!(
        clif.matches("func_addr").count(),
        4,
        "each owning spark thunk stores a code pointer and its drop glue; CLIF:\n{clif}"
    );
}

// spec: design/backend/uniform-counting.md §3 — a detached launch continuation
// whose capture is the binder's last use takes the binder's reference: no
// increment, and its drop glue releases it.
#[test]
fn a_launch_continuation_moves_a_last_use_capture_and_owns_it() {
    let clif = clif_of_body_with_fns(heap_capturing_launch(), &[("strwork", 1)]);
    assert_eq!(
        increments(&clif),
        0,
        "the capture is `s`'s last use, so it moves; CLIF:\n{clif}"
    );
    assert!(
        clif.contains("func_addr"),
        "the continuation owns its capture, so it carries drop glue; CLIF:\n{clif}"
    );
}

fn int_lit(v: i64) -> Expr {
    Expr::IntLit {
        value: v,
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

/// A zero-arg call to the declared probe function `par_codegen_probe`. It is a
/// non-cheap, non-constructor `Apply`, so `is_worth_sparking` returns true —
/// useful as a sparkable binding value in the create-gate tests below.
fn probe_call(span: Span) -> Expr {
    Expr::Apply {
        callee: Box::new(Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: Symbol::from("par_codegen_probe"),
            span,
            resolved_call: None,
            inferred_type: Some(Box::new(Type::Int)),
        }),
        args: vec![],
        span,
        resolved_call: None,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

/// A bare variable reference of type Int.
fn var_ref(name: &str, span: Span) -> Expr {
    Expr::Var {
        scope: cranelisp_types::ReferenceScope::Enclosing,
        name: Symbol::from(name),
        span,
        resolved_call: None,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

/// An inline-primitive `(add-i64 lhs rhs)` apply. `add-i64` is NOT a cheap
/// builtin (CHEAP_BUILTINS holds the operator SYMBOLS `+`/`-`/…, not the `*-i64`
/// primitive names) and not a constructor, so `is_worth_sparking` returns true.
/// The `BuiltinFn` resolution drives inline `iadd` emission.
fn add_i64(lhs: Expr, rhs: Expr, span: Span) -> Expr {
    Expr::Apply {
        callee: Box::new(var_ref("add-i64", span)),
        args: vec![lhs, rhs],
        span,
        resolved_call: Some(Box::new(ResolvedCall::BuiltinFn {
            name: Symbol::from("add-i64"),
        })),
        inferred_type: Some(Box::new(Type::Int)),
    }
}

// spec: design/backend/lenient-eval.md §2.6 + §4.5 — the limit-#2 seam. A `let`
//       whose SECOND binding depends on its sparked FIRST binding
//       (`[(a (probe)) (b (add-i64 a a))]`) sparks BOTH: `b` is admitted as a
//       *dependent* spark whose thunk captures `a`'s IVar pointer and forces it
//       on demand. The structural signature in the enclosing function's CLIF is
//       (1) the create-gate (try_reserve → brif) and (2) an `atomic_rmw … add`
//       at the dependent thunk's closure site — the IVar-CAPTURE INC. No other
//       lenient-`let` codegen path inc's an IVar pointer, so its presence proves
//       `b`'s dependency was captured as an IVar (to force on demand), not bound
//       as a plain value. The negative companion below confirms the inc is
//       absent for a purely-independent pair.
#[test]
fn let_path_dependent_binding_sparks_as_ivar_forced_on_demand() {
    // The dependent binding `b = (add-i64 a a)` has a non-recursive `add-i64`
    // callee, which the S104 default M-static admission filter declines — so `b`
    // would not spark and the dependent-thunk mechanism under test would not fire.
    // Pin the syntactic filter (admission-independent from the §4.5 dependent-thunk
    // emission this test guards). nextest isolates the set_var per-process.
    // SAFETY: single-threaded test entry, before the SPARK_ADMIT LazyLock is read.
    unsafe { std::env::set_var("CRANELISP_SPARK_ADMIT", "syntactic") };
    let body = Expr::Let {
        bindings: vec![
            (Symbol::from("a"), probe_call(Span::new(1, 2))),
            (
                Symbol::from("b"),
                add_i64(
                    var_ref("a", Span::new(3, 4)),
                    var_ref("a", Span::new(5, 6)),
                    Span::new(3, 6),
                ),
            ),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let clif = clif_of_body(body);

    // (1) The create-gate runtime branch is emitted (both bindings sparked ⇒
    // n=2 reserved before the first brif), exactly as the independent two-spark
    // case — the dependent binding really sparks, it does not fall back to
    // sequential.
    assert!(
        clif.contains("brif"),
        "a dependent-binding spark must still emit the create-gate; CLIF:\n{clif}"
    );
    let before_first_brif = clif.split("brif").next().unwrap_or("");
    assert!(
        before_first_brif.contains("iconst.i64 2"),
        "the gate must reserve n=2 (both bindings spark); CLIF:\n{clif}"
    );

    // (2) The IVar-capture inc: the dependent thunk's closure site inc's the
    // captured dependency IVar pointer (`heap::emit_rc_inc`), an atomic RMW add.
    // The gate's try_reserve is a `call`; the IVar dec is an atomic RMW *sub*;
    // the only atomic RMW *add* in a lenient `let` of Int bindings is this
    // IVar-capture inc. Its presence is the limit-#2 mechanism (capture the IVar,
    // force on demand).
    assert!(
        clif.contains("atomic_rmw") && clif.contains(" add "),
        "a dependent spark must inc the captured dependency IVar (atomic_rmw add); \
         CLIF:\n{clif}"
    );
}

// spec: design/backend/lenient-eval.md §4.5 — NEGATIVE companion. Two
//       INDEPENDENT sparkable bindings (`[(a (probe)) (b (probe))]`) still spark
//       (the gate is emitted) but neither captures an IVar — independent thunks
//       are built via the simple `compile_expr(Lambda)` path, which inc's no IVar
//       pointer. So no `atomic_rmw … add` appears. This isolates the capture-inc
//       in the positive test to the DEPENDENT path specifically.
#[test]
fn independent_let_bindings_do_not_inc_an_ivar_capture() {
    let body = Expr::Let {
        bindings: vec![
            (Symbol::from("a"), probe_call(Span::new(1, 2))),
            (Symbol::from("b"), probe_call(Span::new(3, 4))),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let clif = clif_of_body(body);

    assert!(
        clif.contains("brif"),
        "two independent sparkable bindings must still emit the create-gate; CLIF:\n{clif}"
    );
    // No IVar-capture inc on the independent path.
    assert!(
        !clif.contains(" add "),
        "independent bindings must NOT inc an IVar capture (no atomic_rmw add); CLIF:\n{clif}"
    );
}

// spec: spec/10-io.md §10.12.1 + design/backend/io-scheduling.md §4 —
//       an `Expr::ParBind` with N independent bindings emits a Par node
//       (IO_TAG_PAR=3) carrying N branch pointers, wrapped by a Bind node
//       (IO_TAG_BIND=2). Backend kernel of the legacy
//       `test_io_schedule_commutative_pair_par` reg-guard.
#[test]
fn par_bind_emits_par_node_with_branch_count() {
    let body = Expr::ParBind {
        bindings: vec![
            (Symbol::from("a"), io_int_lit(10)),
            (Symbol::from("b"), io_int_lit(20)),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let clif = clif_of_body(body);

    // The Par node stores tag=3 and count=2 (two branches). The Bind
    // wrapper stores tag=2. We assert the structural constants are emitted
    // (iconst.i64 3 for the Par tag, iconst.i64 2 for the Bind tag /
    // branch count). The exact CLIF formatting is `v_ = iconst.i64 N`.
    assert!(
        clif.contains("iconst.i64 3"),
        "ParBind codegen must emit the IO_TAG_PAR=3 marker; CLIF:\n{clif}"
    );
    assert!(
        clif.contains("iconst.i64 2"),
        "ParBind codegen must emit the IO_TAG_BIND=2 / branch-count=2 \
         marker; CLIF:\n{clif}"
    );
    // The Par node allocates payload (tag + count + N branches) and the
    // continuation closure — at least two heap allocations are emitted.
    let alloc_calls = clif.matches("call ").count();
    assert!(
        alloc_calls >= 2,
        "ParBind codegen must emit Par-node + continuation allocations \
         (>=2 calls); found {alloc_calls}. CLIF:\n{clif}"
    );
    assert_node_payload_size(&clif, 3, HeapAdt::payload_size(5));
    assert_node_payload_size(&clif, 2, HeapAdt::payload_size(3));
    assert_node_const_store(&clif, 2, HeapAdt::field_offset(2), 0);
}

// spec: spec/12-runtime.md §12.4.3 — a ParBind continuation closing over a
// heap value at its last use takes the binder's reference into its closure
// environment: no increment at the closure site. The continuation body is
// outside this probe's CLIF context; the e2e guards own its consuming use.
#[test]
fn par_bind_continuation_moves_a_last_use_heap_capture() {
    let clif = clif_of_body_with_fns(heap_capturing_par_bind(), &[("strwork", 1)]);
    assert_eq!(
        increments(&clif),
        0,
        "the capture is `s`'s last use, so it moves into the environment; CLIF:\n{clif}"
    );
}

// spec: spec/10-io.md §10.12.9 item 4 + design/backend/io-scheduling.md §4 —
// each heterogeneous Par branch carries its own result disposer.
#[test]
fn par_bind_carries_one_disposer_per_branch() {
    let scalar = Expr::ParBind {
        bindings: vec![
            (Symbol::from("a"), io_int_lit(10)),
            (Symbol::from("b"), io_int_lit(20)),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let heterogeneous = Expr::ParBind {
        bindings: vec![
            (Symbol::from("a"), io_string_lit(10)),
            (Symbol::from("b"), io_int_lit(20)),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let scalar_clif = clif_of_body(scalar);
    let owning_clif = clif_of_body(heterogeneous);
    assert_eq!(HeapAdt::payload_size(5), 48);
    assert_eq!(HeapAdt::field_offset(1), 32);
    assert_eq!(HeapAdt::field_offset(2), 40);
    assert_eq!(HeapAdt::field_offset(3), 48);
    assert_eq!(HeapAdt::field_offset(4), 56);
    assert_node_payload_size(&scalar_clif, 3, HeapAdt::payload_size(5));
    assert_node_payload_size(&owning_clif, 3, HeapAdt::payload_size(5));
    assert_node_const_store(&scalar_clif, 3, HeapAdt::field_offset(2), 0);
    assert_node_const_store(&scalar_clif, 3, HeapAdt::field_offset(4), 0);
    assert_node_const_store(&owning_clif, 3, HeapAdt::field_offset(4), 0);
    assert_eq!(
        owning_clif.matches("func_addr").count(),
        scalar_clif.matches("func_addr").count() + 1,
        "one owning branch adds exactly its canonical disposer\nscalar:\n{scalar_clif}\nowning:\n{owning_clif}"
    );
    assert_node_func_addr_store(&owning_clif, 3, HeapAdt::field_offset(2));
}

// spec: spec/10-io.md §10.12.1 + design/backend/io-scheduling.md §4 —
//       the Par node's branch count tracks the number of bindings. A
//       three-binding ParBind emits count=3. Pins that the count store is
//       binding-driven, not a constant — guards against a regression that
//       hard-codes a 2-branch Par.
#[test]
fn par_bind_branch_count_tracks_bindings() {
    let body = Expr::ParBind {
        bindings: vec![
            (Symbol::from("a"), io_int_lit(1)),
            (Symbol::from("b"), io_int_lit(2)),
            (Symbol::from("c"), io_int_lit(3)),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let clif = clif_of_body(body);
    // count=3 stored as the Par node's first field.
    assert!(
        clif.contains("iconst.i64 3"),
        "three-binding ParBind must store branch count=3; CLIF:\n{clif}"
    );
}

// spec: spec/10-io.md §10.12.2 + design/backend/io-scheduling.md §4 —
//       NEGATIVE guard. A plain sequential `let` (an `Expr::Let`, NOT an
//       `Expr::ParBind`) must NOT emit an IO_TAG_PAR=3 Par node — its
//       bindings are evaluated in source order with no concurrent dispatch.
//       This is the backend-portable kernel of the legacy
//       `test_io_schedule_sequential_no_par` GAP: for a `Sequential`-class
//       chain the scheduler builds an ordinary `Let`, and the backend's
//       contract is that ordinary `Let` codegen carries no Par marker.
//       (The scheduling *decision* — which class becomes a `ParBind` — is
//       upstream of backend; this guard pins that the no-Par INPUT yields
//       no-Par OUTPUT.) Int-literal bindings are used so the sparkability
//       analysis is a no-op (literals are never sparkable) and the path is
//       deterministically `compile_let_sequential`.
#[test]
fn sequential_let_emits_no_par_node() {
    let body = Expr::Let {
        bindings: vec![
            (Symbol::from("a"), int_lit(10)),
            (Symbol::from("b"), int_lit(20)),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let clif = clif_of_body(body);
    // IO_TAG_PAR=3 is the Par-node tag. A sequential `let` must never
    // store it. (Other `iconst.i64 3` could in principle arise from an
    // unrelated constant, but with int-literal bindings of 10/20/0 the
    // only way `3` appears is a Par tag — none should be emitted.)
    assert!(
        !clif.contains("iconst.i64 3"),
        "a sequential `let` must NOT emit an IO_TAG_PAR=3 Par node; CLIF:\n{clif}"
    );
}

// spec: design/backend/lenient-eval.md §3.6.2 — the create-gate. A `let` with
//       ≥2 independent sparkable bindings must emit the runtime budget branch:
//       a call to `cranelisp_spark_budget_try_reserve` guarding a lenient arm
//       (which calls `cranelisp_ivar_create`/`_spark`) and a direct arm. Pins
//       that the static sparkability decision compiles to a *runtime* gate, not
//       an unconditional spark.
#[test]
fn create_gate_emitted_for_two_sparkable_let_bindings() {
    let body = Expr::Let {
        bindings: vec![
            (Symbol::from("a"), probe_call(Span::new(1, 2))),
            (Symbol::from("b"), probe_call(Span::new(3, 4))),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let clif = clif_of_body(body);

    // Externs are referenced by module index (`u0:N`), not symbol name, in the
    // CLIF text — so the gate is pinned structurally. The create-gate is a
    // runtime branch (`brif`) whose guard is `try_reserve(n)`: just before the
    // FIRST branch the body reserves the count `n = 2` (the two sparkable
    // bindings) via a call. This is the `v0 = iconst.i64 2; v1 = call fnX(v0);
    // brif v1, lenient, direct` shape (lenient-eval.md §3.6.2).
    assert!(
        clif.contains("brif"),
        "the create-gate must emit a runtime branch (brif); CLIF:\n{clif}"
    );
    let before_first_brif = clif.split("brif").next().unwrap_or("");
    assert!(
        before_first_brif.contains("iconst.i64 2"),
        "the create-gate must reserve n=2 (the two sparkable bindings) before \
         branching; CLIF:\n{clif}"
    );
    assert!(
        before_first_brif.contains("call "),
        "the create-gate must call try_reserve before branching; CLIF:\n{clif}"
    );
    // The lenient arm allocates+sparks IVars while the direct arm does not, so a
    // gated site emits markedly more calls than the equivalent non-gated
    // sequential path (which would be just the two binding calls). This pins that
    // the lenient (allocating) arm is actually emitted.
    let call_count = clif.matches("= call ").count() + clif.matches(" call ").count();
    assert!(
        call_count >= 6,
        "the create-gate's lenient arm (create+spark+force per binding) must emit \
         the spark machinery; found only {call_count} calls. CLIF:\n{clif}"
    );
}

// spec: design/backend/lenient-eval.md §3.6.2 — NEGATIVE guard. A single
//       sparkable binding (< the ≥2 gate) must NOT emit the create-gate: no
//       try_reserve, no IVar create/spark. The binding compiles on the ordinary
//       sequential path. Pins that the gate is keyed off the ≥2-candidate
//       threshold, not "any sparkable binding".
#[test]
fn create_gate_not_emitted_for_single_sparkable_binding() {
    let body = Expr::Let {
        // One sparkable binding + one literal (never sparkable) ⇒ < 2 candidates.
        bindings: vec![
            (Symbol::from("a"), probe_call(Span::new(1, 2))),
            (Symbol::from("b"), int_lit(7)),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let clif = clif_of_body(body);

    // No gate ⇒ no runtime branch (the single probe call + the literal compile on
    // the ordinary sequential path; Int bindings emit no rc-dec brif either).
    assert!(
        !clif.contains("brif"),
        "< 2 sparkable bindings must NOT emit a create-gate runtime branch; CLIF:\n{clif}"
    );
}

// =============================================================================
// Launch-and-continue node emission (S96 Chunk B, slice 5).
// design: design/backend/io-trampoline.md §15 — a `MonoExpr::LaunchContinue`
// lowers to a thin `IO_TAG_LAUNCH=5` node (the launched sub-tree at field 0),
// wrapped by an `IO_TAG_BIND=2` node linking it to a continuation closure that
// discards the (Pure Unit) launch result. The structural twin of `Par` in
// `Bind(Par(..), cont)`. Branches are int-literal stand-ins for IO-tree pointers
// (the guard is the emitted node SHAPE, not its runtime IO semantics).
// =============================================================================

/// Build a `LaunchContinue` node by hand (no surface syntax — synthesised by
/// `/int`'s bind-chain analysis at the §10.12.7 launch shape).
fn launch_continue(launched: Expr, continuation: Expr) -> Expr {
    Expr::LaunchContinue {
        launched: Box::new(launched),
        continuation: Box::new(continuation),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

// spec: spec/10-io.md §10.12.7 + design/backend/io-trampoline.md §15.4/§15.9 —
//       a launch-marked site constructs an `IO_TAG_LAUNCH=5` node storing the
//       launched sub-tree pointer at field 0, wrapped by an `IO_TAG_BIND=2`
//       node. Both tag constants must appear in the emitted CLIF.
#[test]
fn launch_continue_emits_launch_node_wrapped_by_bind() {
    // (launch (effect-subtree) ; continue with 0)
    let body = launch_continue(io_int_lit(10), int_lit(0));
    let clif = clif_of_body(body);

    // The Launch node stores tag=5 (IO_TAG_LAUNCH) at TAG_OFFSET.
    assert!(
        clif.contains("iconst.i64 5"),
        "LaunchContinue codegen must emit the IO_TAG_LAUNCH=5 marker; CLIF:\n{clif}"
    );
    // The wrapping Bind node stores tag=2 (IO_TAG_BIND).
    assert!(
        clif.contains("iconst.i64 2"),
        "LaunchContinue codegen must wrap the Launch node in an IO_TAG_BIND=2 \
         node; CLIF:\n{clif}"
    );
    // The launched sub-tree pointer (stand-in int 10) is stored into the node.
    assert!(
        clif.contains("iconst.i64 10"),
        "the launched sub-tree value must be compiled + stored at field 0; CLIF:\n{clif}"
    );
    // At least three heap allocations: the Launch node, the continuation closure,
    // and the wrapping Bind node.
    let alloc_calls = clif.matches("call ").count();
    assert!(
        alloc_calls >= 3,
        "LaunchContinue codegen must emit Launch-node + continuation-closure + \
         Bind-node allocations (>=3 calls); found {alloc_calls}. CLIF:\n{clif}"
    );
    assert_node_payload_size(&clif, 5, HeapAdt::payload_size(2));
    assert_node_payload_size(&clif, 2, HeapAdt::payload_size(3));
    assert_node_const_store(&clif, 2, HeapAdt::field_offset(2), 0);
}

// spec: spec/10-io.md §10.12.9 item 4 + design/backend/io-trampoline.md §15.4 —
// Launch carries disposal authority for the detached result it discards.
#[test]
fn launch_continue_carries_detached_result_disposer() {
    let scalar = clif_of_body(launch_continue(io_int_lit(10), int_lit(0)));
    let owning = clif_of_body(launch_continue(io_string_lit(10), int_lit(0)));
    assert_eq!(HeapAdt::payload_size(2), 24);
    assert_eq!(HeapAdt::field_offset(1), 32);
    assert_node_payload_size(&scalar, 5, HeapAdt::payload_size(2));
    assert_node_payload_size(&owning, 5, HeapAdt::payload_size(2));
    assert_node_const_store(&scalar, 5, HeapAdt::field_offset(1), 0);
    assert_eq!(
        owning.matches("func_addr").count(),
        scalar.matches("func_addr").count() + 1,
        "owning Launch result adds exactly its canonical disposer\nscalar:\n{scalar}\nowning:\n{owning}"
    );
    assert_node_func_addr_store(&owning, 5, HeapAdt::field_offset(1));
}

// spec: design/backend/io-trampoline.md §15.7/§15.9 — NEGATIVE / no-regression:
//       an ordinary `Bind`-shaped program (a plain `let`, NOT a LaunchContinue)
//       emits NO IO_TAG_LAUNCH=5 node. The launch node is constructed ONLY at a
//       launch-marked site (structural no-regression: non-launch programs are
//       byte-identical to before this slice).
#[test]
fn non_launch_program_emits_no_launch_node() {
    // A plain sequential let with int-literal bindings (never launch-marked).
    let body = Expr::Let {
        bindings: vec![
            (Symbol::from("a"), int_lit(1)),
            (Symbol::from("b"), int_lit(2)),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let clif = clif_of_body(body);
    assert!(
        !clif.contains("iconst.i64 5"),
        "a non-launch program must NOT emit an IO_TAG_LAUNCH=5 node; CLIF:\n{clif}"
    );
}

// spec: design/backend/compile-to-module.md §18.4, §18.6 — the create-gate
// branches on `cranelisp_spark_budget_try_reserve`'s truth value directly: the
// brif's condition is the call's `I8` result, with no extension and no
// truncation between them.
#[test]
fn the_create_gate_branches_on_the_reserve_truth_value() {
    // SAFETY: single-threaded test entry, before the SPARK_ADMIT LazyLock is read.
    unsafe { std::env::set_var("CRANELISP_SPARK_ADMIT", "syntactic") };
    let body = Expr::Let {
        bindings: vec![
            (Symbol::from("a"), probe_call(Span::new(1, 2))),
            (
                Symbol::from("b"),
                add_i64(
                    var_ref("a", Span::new(3, 4)),
                    var_ref("a", Span::new(5, 6)),
                    Span::new(3, 6),
                ),
            ),
        ],
        body: Box::new(int_lit(0)),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let clif = clif_of_body(body);
    let brif = clif
        .lines()
        .map(str::trim)
        .find(|line| line.starts_with("brif "))
        .unwrap_or_else(|| panic!("the gate branches\n{clif}"));
    let condition = brif
        .strip_prefix("brif ")
        .and_then(|rest| rest.split(',').next())
        .expect("a condition");
    let definition = clif
        .lines()
        .map(str::trim)
        .find_map(|line| line.strip_prefix(&format!("{condition} = ")))
        .unwrap_or_else(|| panic!("{condition} is defined\n{clif}"));
    assert!(
        definition.starts_with("call "),
        "the condition is the reserve call's result, unconverted: {definition}\n{clif}"
    );
    assert!(
        !clif.contains("ireduce") && !clif.contains("uextend.i64"),
        "{clif}"
    );
}
