//! KC-N value-seam keyed-miss negatives (S111 R2, `backend-keyed-consumer.md`
//! §9 / audit `cranelisp-backend-s110.md` §2.6 risk 1). The value-seam siblings
//! of `compiler/apply/keyed_miss_tests.rs`. Four cells:
//!   KC-N3 — carrier-`None` at the fn-as-value GOT seam (`emit_wrapper_call` →
//!           `got_entry_at(None)`, `fn_as_value.rs`): a genuine wrapper target
//!           whose carrier went missing.
//!   KC-N4 — `Some(fq)` fetching nothing at the same GOT seam (dangling
//!           carrier): the entry-miss family at the value read.
//!   KC-N5 — a slot-less `Polymorphic` template referenced as a value: the 0585
//!           loud backstop (`compile_var`, `literals.rs`).
//!   KC-N6 — the FALSE-POSITIVE FENCE: a local / lambda-param reference with a
//!           `None` carrier is NOT a miss (the `variables` check precedes any
//!           keyed read — §1.1 pinned invariant). A regression that treated
//!           None-on-a-local as a hard miss would break every closure body.
//!
//! KC-N3/N4 drive the GOT read through the auto-curry wrapper (`(bar 1)`),
//! which threads the Apply-span carrier straight into `emit_wrapper_call`.
//! A bare value-position `Var` reaches the same read once its carrier names a
//! callable (compile-to-module §19.6); its cells follow KC-N6.
//!
//! KC-N3/N4/N5 pin ALREADY-CORRECT hard-fail behaviour (should pass on write);
//! KC-N6 pins that the fence does NOT over-fire (a clean compile).

use crate::test_support::*;
use cranelisp_types::{FQSymbol, ResolvedCall, Scheme};

/// A `useit` defn whose body is a bare value-position `Var` naming `ref_name`
/// at `ref_span`. Whether that span carries a `resolved_target` is controlled
/// by the `resolved_targets` map threaded into the entry.
fn value_ref_defn(ref_name: &str, ref_span: Span) -> Defn {
    Defn {
        name: Symbol::from("useit"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from(ref_name),
                span: ref_span,
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(0, 200),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 200),
    }
}

/// A `useit` defn whose body is the partial application `(<target> 1)` — an
/// `AutoCurry` of a 2-arg `target` with 1 arg applied, `trait_resolution: None`
/// (a plain-fn curry). This is the genuinely-reachable driver for the
/// `emit_wrapper_call` GOT hard-miss: the curry glue's `emit_curry_target_call`
/// falls to `emit_wrapper_call(target_fq)` with the Apply-span carrier, and
/// `target` is NOT a current-unit fn so the func_ids fast path is bypassed.
fn curry_partial_defn(target: &str, apply_span: Span) -> Defn {
    Defn {
        name: Symbol::from("useit"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Apply {
                callee: Box::new(Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from(target),
                    span: Span::new(apply_span.start + 1, apply_span.start + 4),
                    resolved_call: None,
                    inferred_type: None,
                }),
                args: vec![Expr::IntLit {
                    value: 1,
                    span: Span::new(apply_span.end - 2, apply_span.end - 1),
                    inferred_type: Some(Box::new(Type::Int)),
                }],
                span: apply_span,
                resolved_call: Some(Box::new(ResolvedCall::AutoCurry {
                    target_name: Symbol::from(target),
                    applied_count: 1,
                    total_count: 2,
                    trait_resolution: None,
                })),
                inferred_type: Some(Box::new(Type::Fn(vec![Type::Int], Box::new(Type::Int)))),
            },
            span: Span::new(0, 200),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 200),
    }
}

// spec: design/arch/backend-keyed-consumer.md §1.2/§10 — a wrapper GOT read
// whose carrier is None is a hard CodegenError (no GOT-slot carrier). KC-N3.
#[test]
fn kc_n3_value_seam_carrier_none_hard_errors() {
    let apply_span = Span::new(400, 410);
    // `bar` is a 2-arg fn NOT compiled in this unit (cross-unit); the partial
    // application's Apply-span carrier is OMITTED — the keying-drift the
    // hard-miss family catches.
    let useit = curry_partial_defn("bar", apply_span);

    let user = ModuleFullPath::from("user");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(user.clone());
        // No carrier for the curry Apply span.
        let empty_targets: HashMap<Span, FQSymbol> = HashMap::new();
        install_def_entry_at_slot_with_targets(&mut st, useit.clone(), 0, &empty_targets);
        tables.insert(user.clone(), st);
    }

    let mut obj = make_object_module();
    let result = compile_names_to_module(
        user.clone(),
        std::slice::from_ref(&useit.name),
        &tables,
        &mut obj,
        true,
    );
    let err = match result {
        Ok(_) => panic!(
            "a fn-as-value wrapper with NO GOT-slot carrier MUST hard-error \
             (Rev-2 §1.2); a clean compile means a silent fallback was reintroduced"
        ),
        Err(e) => e,
    };
    let msg = format!("{err:?}");
    // S115 W3 change-set 3 (FIXME 0705) — the seam became TOTAL over the closed
    // carrier sums, which SHARPENS this miss rather than removing it. With no
    // Apply-span carrier the state is `ApplyRef::ViaCallee`, and with no callee
    // carrier the typed `VarRef` is `Local` — so the seam now takes the
    // curry-the-local-closure arm and hard-errors at the scope-stack read
    // ("binder 'bar' … absent from the backend scope stack"), which is a STRICTLY
    // more precise diagnosis of the same producer defect than the former
    // GOT-terminal message. KC-N3's invariant is unchanged and is what is
    // asserted here: a carrier-less value-seam curry HARD-ERRORS, LOCATED, NAMING
    // the reference — never a silent fallback to a name-keyed resolver (Rev-2).
    assert!(
        msg.contains("bar")
            && (msg.contains("no GOT-slot carrier")
                || msg.contains("absent from the backend scope stack")),
        "value-seam carrier-None must name the reference + the missing carrier \
         (GOT-slot carrier miss, or the VarRef::Local scope-stack miss the 0705 \
         totality arm reports); got: {msg}"
    );
}

// spec: design/arch/backend-keyed-consumer.md §1.2/§10 — a wrapper GOT read
// whose carrier fetches no entry is a hard CodegenError (entry-miss). KC-N4.
#[test]
fn kc_n4_value_seam_entry_miss_hard_errors() {
    let apply_span = Span::new(500, 510);
    let useit = curry_partial_defn("bar", apply_span);

    let user = ModuleFullPath::from("user");
    let other = ModuleFullPath::from("other");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(user.clone());
        // A carrier IS present but points at a non-existent symbol — the wrapper
        // GOT read fetches nothing.
        let mut targets: HashMap<Span, FQSymbol> = HashMap::new();
        targets.insert(
            apply_span,
            FQSymbol {
                module: other.clone(),
                symbol: Symbol::from("ghost"),
            },
        );
        install_def_entry_at_slot_with_targets(&mut st, useit.clone(), 0, &targets);
        tables.insert(user.clone(), st);
    }

    let mut obj = make_object_module();
    let result = compile_names_to_module(
        user.clone(),
        std::slice::from_ref(&useit.name),
        &tables,
        &mut obj,
        true,
    );
    let err = match result {
        Ok(_) => panic!(
            "a fn-as-value wrapper whose carrier fetches nothing MUST hard-error \
             (entry-miss §1.3); a clean compile means a silent fallback was reintroduced"
        ),
        Err(e) => e,
    };
    let msg = format!("{err:?}");
    assert!(
        msg.contains("internal invariant violation")
            && msg.contains("bar")
            && !msg.contains("carrier"),
        "value-seam entry-miss is an internal invariant failure naming the reference; got: {msg}"
    );
}

// spec: design/arch/backend-keyed-consumer.md §7 leg 2 (0585) — a slot-less
// Polymorphic template referenced in value position is the loud backstop, NOT
// a silent `undefined variable` leak. KC-N5.
#[test]
fn kc_n5_value_seam_slotless_template_hard_errors() {
    let ref_span = Span::new(600, 603);
    let useit = value_ref_defn("gen", ref_span);

    let user = ModuleFullPath::from("user");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(user.clone());
        // `gen` is a determined generic template — slot-less, EXCLUDED from
        // codegen. It is present in the table (so the carrier fetches it) but is
        // NOT compiled (not in `names`, so not in func_ids).
        let param_variant = DefnVariant {
            params: vec![(Symbol::from("a"), None)],
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("a"),
                span: Span::new(10, 11),
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(0, 20),
        };
        let scheme = Scheme {
            type_vars: vec![0u32],
            constraints: HashMap::new(),
            ty: Type::Fn(vec![Type::Var(0)], Box::new(Type::Var(0))),
        };
        st.install_template(
            Symbol::from("gen"),
            scheme,
            vec![Symbol::from("a")],
            None,
            0,
            cranelisp_types::CallableOrigin::Plain,
            cranelisp_types::TemplateBody::Ast(param_variant),
            cranelisp_types::TemplateKind::Parametric,
            vec![],
            Visibility::Public,
        )
        .expect("install polymorphic-template fixture");
        // The value ref DOES carry the template's storage key — the mint-that-
        // should-have-happened never did.
        let mut targets: HashMap<Span, FQSymbol> = HashMap::new();
        targets.insert(
            ref_span,
            FQSymbol {
                module: user.clone(),
                symbol: Symbol::from("gen"),
            },
        );
        install_def_entry_at_slot_with_targets(&mut st, useit.clone(), 0, &targets);
        tables.insert(user.clone(), st);
    }

    let mut obj = make_object_module();
    let names = vec![useit.name.clone()];
    let result = compile_names_to_module(user.clone(), &names, &tables, &mut obj, true);
    let err = match result {
        Ok(_) => panic!(
            "a slot-less Polymorphic template referenced as a value MUST hard-error \
             loudly (0585 §7 leg 2); a clean compile means the mono-mint gap leaked silently"
        ),
        Err(e) => e,
    };
    let msg = format!("{err:?}");
    assert!(
        msg.contains("without a mono instance") && msg.contains("gen"),
        "slot-less-template value read must raise the precise 0585 message, not \
         `undefined variable`; got: {msg}"
    );
}

// spec: design/arch/backend-keyed-consumer.md §1.1 (row "Local variable / lambda
// param") — a local/lambda-param reference with a None carrier is NOT a keyed
// miss: the `variables` check precedes every keyed read. KC-N6 (the fence).
#[test]
fn kc_n6_local_none_carrier_is_not_a_miss() {
    // `identity [x] x` — the body Var `x` is a param (a local), referenced with
    // NO carrier. This is the overwhelmingly common shape (every closure body),
    // and must compile cleanly — the None carrier is never consulted for a local.
    let identity = Defn {
        name: Symbol::from("identity"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("x"),
                span: Span::new(700, 701),
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(699, 702),
        }],
        visibility: Visibility::Public,
        span: Span::new(699, 702),
    };

    let user = ModuleFullPath::from("user");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(user.clone());
        install_def_entry_at_slot(&mut st, identity.clone(), 0);
        tables.insert(user.clone(), st);
    }

    let mut obj = make_object_module();
    let result = compile_names_to_module(
        user.clone(),
        std::slice::from_ref(&identity.name),
        &tables,
        &mut obj,
        true,
    );
    assert!(
        result.is_ok(),
        "a local/lambda-param reference with a None carrier is NOT a keyed miss \
         (§1.1 locals-before-keyed-read); it must compile cleanly. A hard-miss here \
         would be a false positive breaking every closure body."
    );
}

// spec: design/arch/backend-keyed-consumer.md §1.1 (unit obligation 4) — the
// NEGATIVE twin of KC-N6. A `VarRef::Local` reference whose binder is ABSENT from
// the backend scope stack is a HARD invariant failure (Principle 18) carrying the
// binder IDENTITY — never the old silent "undefined variable". The `Local`
// constructor asserts typecheck bound this reference to a local, so a backend
// scope-stack miss is a producer/backend contract breach, not an unresolved name.
// defect: class=carrier-loss locus=crates/cranelisp-backend/src/compiler/literals.rs::compile_var found=S114 owner=/dev
#[test]
fn kc_varref_local_scope_stack_miss_is_hard_invariant_failure_with_binder() {
    // (defn useit [] ghost) — `ghost` is a free Var, NOT a param, so it is absent
    // from the backend `variables` scope stack. With no carrier threaded, the test
    // harness classifies the uncarried real-span Var as `VarRef::Local { binder:
    // "ghost" }`, so codegen reaches the Local scope-miss hard-fail — exactly the
    // producer/backend contract breach §2.7.2 requires be LOUD.
    let ghost = value_ref_defn("ghost", Span::new(500, 505));

    let user = ModuleFullPath::from("user");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(user.clone());
        install_def_entry_at_slot(&mut st, ghost.clone(), 0);
        tables.insert(user.clone(), st);
    }

    let mut obj = make_object_module();
    let result = compile_names_to_module(
        user.clone(),
        std::slice::from_ref(&ghost.name),
        &tables,
        &mut obj,
        true,
    );
    let err = match result {
        Ok(_) => panic!(
            "a VarRef::Local reference absent from the backend scope stack MUST hard-error \
             (§2.7.2), not compile silently"
        ),
        Err(e) => e,
    };
    let msg = format!("{err:?}");
    assert!(
        msg.contains("invariant violation")
            && msg.contains("VarRef::Local")
            && msg.contains("ghost"),
        "the hard-fail MUST name the binder identity (§2.7.2 unit obligation 4), \
         not surface a silent `undefined variable`; got: {msg}"
    );
}

// --- compile-to-module §19.3: the value position reads the carrier -------

/// `(defn <name> [p0 … pN-1] 0)`, all `Int`.
fn int_fn(name: &str, arity: usize) -> Defn {
    Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: (0..arity)
                .map(|i| (Symbol::from(format!("p{i}")), None))
                .collect(),
            body: Expr::IntLit {
                value: 0,
                span: Span::new(10, 11),
                inferred_type: None,
            },
            span: Span::new(0, 20),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 20),
    }
}

/// Compile `[<local>, useit]` in `user`, where `useit`'s body is the value
/// `name` whose carrier is `carrier`; `other` installs what it fetches.
fn compile_value_beside_local(
    name: &str,
    local_arity: usize,
    carrier: FQSymbol,
    other: impl FnOnce(&DashMap<ModuleFullPath, SymbolTable>),
) -> (
    Result<CompilationArtifacts, String>,
    cranelift_object::ObjectModule,
) {
    let ref_span = Span::new(800, 801);
    let useit = value_ref_defn(name, ref_span);
    let user = ModuleFullPath::from("user");
    let tables = empty_tables();
    other(&tables);
    {
        let mut st = SymbolTable::new(user.clone());
        install_def_entry(&mut st, int_fn(name, local_arity));
        let targets = HashMap::from([(ref_span, carrier)]);
        install_def_entry_with_targets(&mut st, useit.clone(), &targets);
        tables.insert(user.clone(), st);
    }
    let mut obj = make_object_module();
    let names = [Symbol::from(name), useit.name.clone()];
    let outcome = compile_names_to_module(user, &names, &tables, &mut obj, true)
        .map_err(|e| format!("{e:?}"));
    (outcome, obj)
}

// spec: design/backend/compile-to-module.md §19.3 — the value form of the
// keyed miss: a carrier naming a template in another module reaches the
// template backstop, although the unit compiles a `f` of the same spelling.
// Detection proof: RED at 66561a42, where the gate admitted `f` by its
// spelling and the wrapper failed at the GOT read instead.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/control_flow/fn_as_value.rs::is_known_function found=S127 owner=/dev
#[test]
fn a_value_whose_carrier_names_a_template_reaches_the_template_backstop() {
    let carrier = FQSymbol {
        module: ModuleFullPath::from("m"),
        symbol: Symbol::from("f"),
    };
    let (outcome, _) = compile_value_beside_local("f", 1, carrier, |tables| {
        let m = ModuleFullPath::from("m");
        let mut st = SymbolTable::new(m.clone());
        st.install_template(
            Symbol::from("f"),
            Scheme {
                type_vars: vec![0u32],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![Type::Var(0)], Box::new(Type::Var(0))),
            },
            vec![Symbol::from("a")],
            None,
            0,
            cranelisp_types::CallableOrigin::Plain,
            cranelisp_types::TemplateBody::Ast(int_fn("f", 1).variants.remove(0)),
            cranelisp_types::TemplateKind::Parametric,
            vec![],
            Visibility::Public,
        )
        .expect("install the template m/f");
        tables.insert(m, st);
    });
    let Err(message) = outcome else {
        panic!("the template value is refused");
    };
    assert!(
        message.contains("without a mono instance"),
        "the template backstop fires, not the GOT refusal; got: {message}"
    );
}

// spec: design/backend/compile-to-module.md §19.3 — a wrapper for a carrier
// in another module takes that callee's arity, never the arity of the unit's
// same-spelled function. Observed on the wrapper's declared signature: env
// plus two parameters for `m/g`, where the unit's `g` takes one.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/control_flow/fn_as_value.rs::compile_fn_as_value found=S127 owner=/dev
#[test]
fn a_wrapper_takes_its_carriers_arity_not_a_local_namesakes() {
    let carrier = FQSymbol {
        module: ModuleFullPath::from("m"),
        symbol: Symbol::from("g"),
    };
    let (outcome, obj) = compile_value_beside_local("g", 1, carrier, |tables| {
        let m = ModuleFullPath::from("m");
        let mut st = SymbolTable::new(m.clone());
        install_def_entry(&mut st, int_fn("g", 2));
        tables.insert(m, st);
    });
    outcome.expect("the value compiles");
    use cranelift_module::Module;
    let local_arities: Vec<usize> = obj
        .declarations()
        .get_functions()
        .filter(|(_, decl)| decl.linkage == cranelift_module::Linkage::Local)
        .map(|(_, decl)| decl.signature.params.len())
        .collect();
    // The unit's `g` (1), `useit` (0) and the wrapper (env + the callee's 2).
    let mut sorted = local_arities.clone();
    sorted.sort_unstable();
    assert_eq!(
        sorted,
        vec![0, 1, 3],
        "the wrapper is built at m/g's arity; local signatures: {local_arities:?}"
    );
}
