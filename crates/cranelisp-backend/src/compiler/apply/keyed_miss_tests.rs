//! KC-N call-seam keyed-miss negatives (S111 R2, `backend-keyed-consumer.md`
//! §9 / audit `cranelisp-backend-s110.md` §2.6 risk 1). The design's own §9
//! acceptance surface names the keyed-read hard-miss families as *pinned*
//! `CodegenError` message families; before this file NO test asserted any of
//! them, so a regression to a silent `None`-fallback would have been caught by
//! nothing (Rev-2 no-soft-fallback; Principle 18).
//!
//! This is the CALL seam (`compile_direct_call`, `apply.rs`): the ONE keyed
//! fetch (`entry_at`) is reached after locals are filtered upstream
//! (`compile_var_apply`). Two distinct families surface here:
//!   KC-N1 — carrier-`None` on a table-reference call (`resolved_target: None`).
//!   KC-N2 — `Some(fq)` fetching nothing (an entry-miss on a present carrier).
//!
//! Both pin ALREADY-CORRECT S110 behaviour — the seam hard-fails today; these
//! tests should pass on write. The value-seam siblings (KC-N3..N6) live in
//! `compiler/control_flow/fn_as_value/keyed_miss_tests.rs`.

use crate::test_support::*;
use cranelisp_types::FQSymbol;

/// Build a `caller` defn whose body is `(helper)` — an `Apply` of a bare `Var`
/// callee with `resolved_call: None`, so dispatch reaches
/// `compile_var_apply` → `compile_direct_call` (the keyed call seam). The
/// callee `Var` carries `callee_span`; whether a carrier exists for that span
/// is controlled by the `resolved_targets` map the caller passes.
fn caller_calling(callee_name: &str, callee_span: Span, apply_span: Span) -> Defn {
    Defn {
        name: Symbol::from("caller"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Apply {
                callee: Box::new(Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from(callee_name),
                    span: callee_span,
                    resolved_call: None,
                    inferred_type: None,
                }),
                args: vec![],
                span: apply_span,
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(0, 100),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 100),
    }
}

// spec: design/arch/backend-keyed-consumer.md §1.2/§1.3 — carrier-None on a
// table-reference call is a hard CodegenError (Rev-2 no-soft-fallback). KC-N1.
#[test]
fn kc_n1_call_seam_carrier_none_hard_errors() {
    let callee_span = Span::new(200, 206);
    let caller = caller_calling("helper", callee_span, Span::new(199, 207));

    let user = ModuleFullPath::from("user");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(user.clone());
        // NO carrier recorded for `helper`'s callee span — the keying-drift the
        // hard-miss family exists to catch.
        let empty_targets: HashMap<Span, FQSymbol> = HashMap::new();
        install_def_entry_at_slot_with_targets(&mut st, caller.clone(), 0, &empty_targets);
        tables.insert(user.clone(), st);
    }

    let mut obj = make_object_module();
    let result = compile_names_to_module(
        user.clone(),
        std::slice::from_ref(&caller.name),
        &tables,
        &mut obj,
        true,
    );
    let err = match result {
        Ok(_) => panic!(
            "a table-reference call with NO resolved_target carrier MUST hard-error \
             (Rev-2 §1.2); a clean compile means a silent None-fallback was reintroduced"
        ),
        Err(e) => e,
    };
    let msg = format!("{err:?}");
    // With no carrier the harness records the callee as `VarRef::Local`, and a
    // local callee is a closure value: the miss surfaces at the binder read,
    // located and naming the reference, never as a call keyed by its spelling.
    assert!(
        msg.contains("helper") && msg.contains("absent from the backend scope stack"),
        "carrier-None call miss must name the reference + the missing binder; got: {msg}"
    );
}

// spec: design/arch/backend-keyed-consumer.md §1.3 — Some(fq) fetching no
// symbol-table entry is a hard CodegenError (entry-miss). KC-N2.
#[test]
fn kc_n2_call_seam_entry_miss_hard_errors() {
    let callee_span = Span::new(300, 306);
    let caller = caller_calling("helper", callee_span, Span::new(299, 307));

    let user = ModuleFullPath::from("user");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(user.clone());
        // A carrier IS present, but it points at a symbol that does not exist in
        // any table — the entry-miss family.
        let mut targets: HashMap<Span, FQSymbol> = HashMap::new();
        targets.insert(
            callee_span,
            FQSymbol {
                module: user.clone(),
                symbol: Symbol::from("ghost"),
            },
        );
        install_def_entry_at_slot_with_targets(&mut st, caller.clone(), 0, &targets);
        tables.insert(user.clone(), st);
    }

    let mut obj = make_object_module();
    let result = compile_names_to_module(
        user.clone(),
        std::slice::from_ref(&caller.name),
        &tables,
        &mut obj,
        true,
    );
    let err = match result {
        Ok(_) => panic!(
            "a call whose resolved_target carrier fetches nothing MUST hard-error \
             (entry-miss §1.3); a clean compile means a silent fallback was reintroduced"
        ),
        Err(e) => e,
    };
    let msg = format!("{err:?}");
    assert!(
        msg.contains("fetched no symbol-table entry") && msg.contains("user/ghost"),
        "entry-miss call must name the dangling carrier FQ + the reference; got: {msg}"
    );
}

// --- compile-to-module §19.2: the call's arms -----------------------------
//
// A unit compiles a concrete `f` in `user` beside a caller whose call carrier
// names some other entry. Each cell fixes the carrier and observes whether the
// call reaches the function the carrier names, or is refused naming it.

/// `(defn f [x] x)`: the unit's own `f`, spelled like the carrier's symbol.
fn local_f() -> Defn {
    Defn {
        name: Symbol::from("f"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("x"),
                span: Span::new(10, 11),
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(0, 20),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 20),
    }
}

/// `(defn caller [] (<callee> 5))`, the callee `Var` at `callee_span()`.
fn caller_applying(callee: &str) -> Defn {
    Defn {
        name: Symbol::from("caller"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Apply {
                callee: Box::new(Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from(callee),
                    span: callee_span(),
                    resolved_call: None,
                    inferred_type: None,
                }),
                args: vec![Expr::IntLit {
                    value: 5,
                    span: Span::new(206, 207),
                    inferred_type: None,
                }],
                span: Span::new(199, 208),
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(190, 210),
        }],
        visibility: Visibility::Public,
        span: Span::new(190, 210),
    }
}

fn callee_span() -> Span {
    Span::new(200, 201)
}

fn fq(module: &str, symbol: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(symbol),
    }
}

fn int_scheme(arity: usize) -> cranelisp_types::Scheme {
    cranelisp_types::Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty: Type::Fn(vec![Type::Int; arity], Box::new(Type::Int)),
    }
}

/// Compile `[f, caller]` in `user`, with the caller's callee carrier naming
/// `carrier`. `other` installs whatever the carrier is meant to fetch.
fn compile_beside_local_f(
    carrier: FQSymbol,
    other: impl FnOnce(&DashMap<ModuleFullPath, SymbolTable>),
) -> Result<String, String> {
    let user = ModuleFullPath::from("user");
    let tables = empty_tables();
    tables.insert(user.clone(), SymbolTable::new(user.clone()));
    other(&tables);
    let caller = caller_applying(carrier.symbol.as_ref());
    {
        let mut st = tables.get_mut(&user).expect("user table");
        install_def_entry(&mut st, local_f());
        let targets = HashMap::from([(callee_span(), carrier)]);
        install_def_entry_with_targets(&mut st, caller.clone(), &targets);
    }
    let names = [Symbol::from("f"), caller.name.clone()];
    let mut obj = make_object_module();
    let artifacts = compile_names_to_module(user.clone(), &names, &tables, &mut obj, true)
        .map_err(|e| format!("{e:?}"))?;
    Ok(joined_clif(
        &artifacts,
        &[binding_target(&user, &caller.name)],
    ))
}

fn refusal_of(outcome: Result<String, String>) -> String {
    match outcome {
        Ok(clif) => panic!("the call must be refused; it compiled to\n{clif}"),
        Err(message) => message,
    }
}

/// A refusal is about the recorded callee, never the unit's same-spelled `f`.
fn assert_names_only_the_carrier(message: &str, carrier: &str) {
    assert!(
        message.contains(carrier),
        "the refusal names the recorded callee '{carrier}'; got: {message}"
    );
    assert!(
        !message.contains("undefined function"),
        "the refusal is not a lookup of the written name; got: {message}"
    );
}

// spec: design/backend/compile-to-module.md §19.2 — a carrier naming a
// template in another module is refused at the call, naming it, and never
// reaches the unit's own `f`. Detection proof: RED at 66561a42, where the
// tail called the unit's `f`.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_direct_call found=S127 owner=/dev
#[test]
fn a_call_whose_carrier_names_a_template_is_refused_naming_it() {
    let message = refusal_of(compile_beside_local_f(fq("m", "f"), |tables| {
        let m = ModuleFullPath::from("m");
        let mut st = SymbolTable::new(m.clone());
        let variant = DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("x"),
                span: Span::new(10, 11),
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(0, 20),
        };
        st.install_template(
            Symbol::from("f"),
            cranelisp_types::Scheme {
                type_vars: vec![0u32],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![Type::Var(0)], Box::new(Type::Int)),
            },
            vec![Symbol::from("x")],
            None,
            0,
            cranelisp_types::CallableOrigin::Plain,
            cranelisp_types::TemplateBody::Ast(variant),
            cranelisp_types::TemplateKind::Parametric,
            vec![],
            Visibility::Public,
        )
        .expect("install the template m/f");
        tables.insert(m, st);
    }));
    assert_names_only_the_carrier(&message, "m/f");
    assert!(
        message.contains("no compiled instance"),
        "the refusal says the callee has no instance; got: {message}"
    );
}

// spec: design/backend/compile-to-module.md §19.2 — control: a carrier naming
// the unit's own concrete `f` calls through `f`'s GOT slot, not a direct call.
#[test]
fn a_call_whose_carrier_names_the_unit_function_goes_through_its_slot() {
    let clif = compile_beside_local_f(fq("user", "f"), |_| {}).expect("the call compiles");
    assert!(
        clif.contains("call_indirect"),
        "the call loads f's slot\n{clif}"
    );
    assert!(
        !clif.lines().any(|l| l.contains("= call fn")),
        "no direct call is emitted\n{clif}"
    );
}

// spec: design/backend/compile-to-module.md §19.2 — `Declared`: the recorded
// callee is not settled, so the call is refused naming it.
#[test]
fn a_call_whose_carrier_names_a_declared_callee_is_refused() {
    let message = refusal_of(compile_beside_local_f(fq("m", "f"), |tables| {
        let m = ModuleFullPath::from("m");
        let mut st = SymbolTable::new(m.clone());
        st.declare(
            Symbol::from("f"),
            int_scheme(1),
            vec![Symbol::from("x")],
            None,
            0,
            cranelisp_types::CallableOrigin::Plain,
            Visibility::Public,
        )
        .expect("declare m/f");
        tables.insert(m, st);
    }));
    assert_names_only_the_carrier(&message, "m/f");
    assert!(
        message.contains("not settled"),
        "the refusal says the callee is unsettled; got: {message}"
    );
}

// spec: design/backend/compile-to-module.md §19.2 — `Inline`: an inline
// primitive reaching slot dispatch means its intercept was missed; refused.
#[test]
fn a_call_whose_carrier_names_an_inline_primitive_is_refused() {
    let message = refusal_of(compile_beside_local_f(fq("primitives", "f"), |tables| {
        let p = ModuleFullPath::from("primitives");
        let mut st = SymbolTable::new(p.clone());
        st.install_inline(
            Symbol::from("f"),
            int_scheme(1),
            vec![Symbol::from("x")],
            None,
            0,
            None,
            Visibility::Public,
        )
        .expect("install inline primitive");
        tables.insert(p, st);
    }));
    assert_names_only_the_carrier(&message, "primitives/f");
    assert!(
        message.contains("inline"),
        "the refusal says an inline primitive missed its intercept; got: {message}"
    );
}

// spec: design/backend/compile-to-module.md §19.2 — not callable: the
// recorded callee is not a function, so the call is refused.
#[test]
fn a_call_whose_carrier_names_no_function_is_refused() {
    let message = refusal_of(compile_beside_local_f(fq("m", "f"), |tables| {
        let m = ModuleFullPath::from("m");
        let mut st = SymbolTable::new(m.clone());
        install_type_fixture(
            &mut st,
            Symbol::from("f"),
            cranelisp_types::TypeDefInfo {
                name: cranelisp_types::FQTypeName::new(
                    ModuleFullPath::from("m"),
                    cranelisp_types::TypeName::from("f"),
                ),
                type_params: vec![],
                constructors: vec![],
            },
        );
        tables.insert(m, st);
    }));
    assert_names_only_the_carrier(&message, "m/f");
    assert!(
        message.contains("not a function"),
        "the refusal says the callee is not a function; got: {message}"
    );
}
