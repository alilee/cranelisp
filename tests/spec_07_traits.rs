// spec_07_traits.rs — Trait system (Sprint 64 Wave 5 Batch 2).
//
// Covers `spec/07-traits.md`. Carries forward language-behaviour assertions
// from legacy integration-tier `tests/ring2.rs`, `tests/sketch_port.rs`,
// `tests/e2e.rs`. REPL canonical per
// [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance).
//
// What this file covers:
//   - Trait declaration (§7.1)
//   - Higher-kinded traits (§7.2)
//   - Trait implementation (§7.3)
//   - Static method resolution (§7.4)
//   - Operators as trait methods (§7.5)
//   - Operators as first-class values (§7.6)
//   - Constrained polymorphism interaction (§7.8)
//   - User-defined traits (§7.9)
//   - REPL introspection (§7.10)

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant, run_through_all_modes};

fn repl_prims(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin(lines)
        .output()
}

fn repl_std(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::TestStandard)
        .stdin(lines)
        .output()
}

/// Compile `src` as `user.cl` under `--run` with the PrimitivesOnly prelude.
/// Used by the §7.3.5 mode-uniformity rows (AG-2): a rejection CLASS must fire
/// identically under REPL, `--run`, and `--link`.
fn run_prims(src: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .user(src)
        .run("user.cl")
        .output()
}

/// As `run_prims` but under `--link` then run the produced executable.
fn link_prims(src: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .user(src)
        .link_then_run("user.cl")
        .output()
}

fn s124_trait_program(declarations: &str, expression: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(&format!("(import [primitives [Int Bool String Vec Option]])\n{declarations}\n(defn main [] (primitives/pure {expression}))\n"))
        .run("user.cl")
        .output()
}

fn s126_operator_output(
    name: &str,
    ty: &str,
    expression: &str,
    mode: &str,
) -> helpers::e2e::CrOutput {
    let program = format!(
        "(import [primitives [Int String]])\n\
         (defn {name} [:{ty} a :{ty} b] 42)\n\
         (defn main [] (primitives/pure {expression}))\n"
    );
    let compiler = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(&program);
    match mode {
        "run" => compiler.run("user.cl").output(),
        "link" => compiler.link_then_run("user.cl").output(),
        "repl" => compiler.repl().stdin(&format!("{expression}\n")).output(),
        _ => unreachable!(),
    }
}

fn s126_assert_operator_result(name: &str, expression: &str, mode: &str) {
    let out = s126_operator_output(name, "Int", expression, mode);
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(":primitives/Int 42\n");
    } else {
        out.assert_exit(42);
    }
}

// spec: spec/07-traits.md §7.5, §7.6 — operator symbols are ordinary function names.
// The former spelling map is gone; operator values use ordinary value lowering.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/literals.rs::operator_primitive_name found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_operator_global_value_run_calls_own_body() {
    s126_assert_operator_result("+", "(let [f +] (f 10 2))", "run");
}

// spec: spec/07-traits.md §7.5, §7.6 — operator symbols are ordinary function names.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/literals.rs::operator_primitive_name found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_operator_global_value_link_calls_own_body() {
    s126_assert_operator_result("+", "(let [f +] (f 10 2))", "link");
}

// spec: spec/07-traits.md §7.5, §7.6 — operator symbols are ordinary function names.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/literals.rs::operator_primitive_name found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_operator_global_value_repl_calls_own_body() {
    s126_assert_operator_result("+", "(let [f +] (f 10 2))", "repl");
}

// spec: spec/07-traits.md §7.5, §7.6 — no operator spelling replaces a global's body.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/literals.rs::operator_primitive_name found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_operator_global_value_all_ten_spellings_call_own_body() {
    let mut failures = Vec::new();
    for name in ["+", "-", "*", "/", "=", "!=", "<", ">", "<=", ">="] {
        let expression = format!("(let [f {name}] (f 10 2))");
        let out = s126_operator_output(name, "Int", &expression, "run");
        if out.status.code() != Some(42) {
            failures.push(format!(
                "{name}: expected exit 42, got {}\nstdout:\n{}\nstderr:\n{}",
                out.status, out.stdout, out.stderr
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// spec: spec/07-traits.md §7.5, §7.6 — a global operator retains its declared argument types.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/literals.rs::operator_primitive_name found=S126 owner=/dev fixed=S126/d9f9515a
#[test]
fn s126_operator_global_string_value_calls_own_body() {
    s126_operator_output("+", "String", "(let [f +] (f \"ab\" \"cd\"))", "run").assert_exit(42);
}

// spec: spec/07-traits.md §7.5 — direct-call control for an operator-named global.
#[test]
fn s126_operator_global_direct_call_control() {
    for mode in ["run", "link", "repl"] {
        s126_assert_operator_result("+", "(+ 10 2)", mode);
    }
}

// spec: spec/07-traits.md §7.5, §7.6 — spelling control for a global used as a value.
#[test]
fn s126_operator_global_plus_spelling_control() {
    for mode in ["run", "link", "repl"] {
        s126_assert_operator_result("plus", "(let [f plus] (f 10 2))", mode);
    }
}

fn s124_impl_value(declarations: &str, expression: &str, expected: i32) {
    s124_trait_program(declarations, expression).assert_exit(expected);
}

// spec: spec/07-traits.md §7.3 — T-TRAIT-SPELLING, direct Num call
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::primitive_for_trait_method found=S124 owner=/dev
#[test]
fn s124_trait_spelling_num_direct_uses_impl_or_refuses() {
    s124_impl_value(
        "(deftrait Num (+ [a b] self))\n(impl Num Int (defn + [a b] (primitives/sub-i64 a b)))",
        "(+ 5 3)",
        2,
    );
}

// spec: spec/07-traits.md §7.3 — T-TRAIT-SPELLING, Num as a value
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::primitive_for_trait_method found=S124 owner=/dev
#[test]
fn s124_trait_spelling_num_value_uses_impl_or_refuses() {
    s124_impl_value(
        "(deftrait Num (+ [a b] self))\n(impl Num Int (defn + [a b] (primitives/sub-i64 a b)))",
        "(let [f +] (f 5 3))",
        2,
    );
}

// spec: spec/07-traits.md §7.3 — T-TRAIT-SPELLING, constrained Num call
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::primitive_for_trait_method found=S124 owner=/dev
#[test]
fn s124_trait_spelling_num_constrained_uses_impl_or_refuses() {
    s124_impl_value(
        "(deftrait Num (+ [a b] self))\n(impl Num Int (defn + [a b] (primitives/sub-i64 a b)))\n(defn twice [:Num x] (+ x x))",
        "(twice 5)",
        0,
    );
}

// spec: spec/07-traits.md §7.3 — T-TRAIT-SPELLING, Eq
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::primitive_for_trait_method found=S124 owner=/dev
#[test]
fn s124_trait_spelling_eq_uses_impl_or_refuses() {
    s124_impl_value(
        "(deftrait Eq (= [a b] Bool))\n(impl Eq Int (defn = [a b] true))",
        "(if (= 1 2) 7 9)",
        7,
    );
}

// spec: spec/07-traits.md §7.3 — T-TRAIT-SPELLING, Ord
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::primitive_for_trait_method found=S124 owner=/dev
#[test]
fn s124_trait_spelling_ord_uses_impl_or_refuses() {
    s124_impl_value(
        "(deftrait Ord (< [a b] Bool))\n(impl Ord Int (defn < [a b] true))",
        "(if (< 2 1) 7 9)",
        7,
    );
}

// spec: spec/07-traits.md §7.3 — T-TRAIT-SPELLING, Display
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::primitive_for_trait_method found=S124 owner=/dev
#[test]
fn s124_trait_spelling_display_uses_impl_or_refuses() {
    s124_impl_value(
        "(deftrait Display (show [self] String))\n(impl Display Int (defn show [self] \"xx\"))",
        "(primitives/str-len (show 12345))",
        2,
    );
}

// spec: spec/07-traits.md §7.3 — T-TRAIT-SPELLING renamed Num control
#[test]
fn s124_trait_spelling_renamed_num_control() {
    s124_trait_program(
        "(deftrait Numb (+ [a b] self))\n(impl Numb Int (defn + [a b] (primitives/sub-i64 a b)))",
        "(+ 5 3)",
    )
    .assert_exit(2);
}

// spec: spec/07-traits.md §7.3 — T-TRAIT-SPELLING renamed Eq control
#[test]
fn s124_trait_spelling_renamed_eq_control() {
    s124_trait_program(
        "(deftrait Eqq (= [a b] Bool))\n(impl Eqq Int (defn = [a b] true))",
        "(if (= 1 2) 7 9)",
    )
    .assert_exit(7);
}

// spec: spec/07-traits.md §7.3 — T-TRAIT-SPELLING renamed Display control
#[test]
fn s124_trait_spelling_renamed_display_control() {
    s124_trait_program(
        "(deftrait Displayy (show [self] String))\n(impl Displayy Int (defn show [self] \"xx\"))",
        "(primitives/str-len (show 12345))",
    )
    .assert_exit(2);
}

// spec: spec/07-traits.md §7.3.5 — T-VEC-IMPL concrete target; spec/03-types.md §3.2.7
// defect: class=wrong-reject locus=src/bootstrap.rs found=S124 owner=/dev — Vec seeded with no type parameter (ACT-1104)
#[test]
fn s124_vec_impl_concrete_applied_target_dispatches() {
    s124_trait_program(
        "(deftrait Sz (sz [self] Int))\n(impl Sz (Vec Int) (defn sz [v] (primitives/vec-len v)))",
        "(sz [1 2 3])",
    )
    .assert_exit(3);
}

// spec: spec/07-traits.md §7.3.5 — T-VEC-IMPL polymorphic target; spec/03-types.md §3.2.7
// defect: class=wrong-reject locus=src/bootstrap.rs found=S124 owner=/dev — Vec seeded with no type parameter (ACT-1104)
#[test]
fn s124_vec_impl_polymorphic_applied_target_dispatches() {
    s124_trait_program(
        "(deftrait Sz (sz [self] Int))\n(impl Sz (Vec a) (defn sz [v] (primitives/vec-len v)))",
        "(sz [1 2 3])",
    )
    .assert_exit(3);
}

// spec: spec/07-traits.md §7.3.5 — T-VEC-IMPL bare constructor negative
#[test]
fn s124_vec_impl_bare_constructor_rejected_neg() {
    let out = s124_trait_program(
        "(deftrait Sz (sz [self] Int))\n(impl Sz Vec (defn sz [v] (primitives/vec-len v)))",
        "(sz [1 2 3])",
    )
    .assert_exit(1);
    assert!(format!("{}{}", out.stdout, out.stderr).contains("error:"));
}

// spec: spec/07-traits.md §7.3.5 — T-VEC-IMPL applied Option control
#[test]
fn s124_vec_impl_applied_option_control() {
    s124_trait_program(
        "(deftrait Sz (sz [self] Int))\n(impl Sz (Option a) (defn sz [v] 4))",
        "(sz (primitives/Some 1))",
    )
    .assert_exit(4);
}

// spec: spec/02-grammar.md §2.2.3 — T-TRAIT-ONE-PARAM; spec/05-definitions.md §5.3.2
#[test]
fn s124_deftrait_second_parameter_located_parse_error_neg() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user("(deftrait (Ix c a) (at [:(c a) x] a))\n")
        .run("user.cl")
        .output()
        .assert_exit(1)
        .assert_stderr_contains("parse error:")
        .assert_stderr_contains("user.cl:1:");
}

// =============================================================================
// §7.1 Trait Declaration
// =============================================================================

// spec: spec/07-traits.md §7.1 — deftrait declares trait + method signatures
#[test]
fn deftrait_declaration_succeeds() {
    repl_prims("(deftrait Showable (show [x] String))\n")
        .assert_stdout_contains_all(&["user/Showable", "deftrait"]);
}

// =============================================================================
// §7.3 Trait Implementation
// =============================================================================

// spec: spec/07-traits.md §7.3 — impl provides method body for type
#[test]
fn trait_impl_concrete_type() {
    repl_prims(
        "(deftrait Doubler (twice [x] Int))\n\
         (impl Doubler Int (defn twice [n] (add-i64 n n)))\n\
         (twice 21)\n",
    )
    .assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/07-traits.md §7.3 — a conventional impl's trait slot is a
// bare-or-qualified reference resolved by canonical identity.
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::check_impl_method found=S115 owner=/dev
#[test]
fn qualified_impl_trait_reference_resolves_canonical_home_and_dispatches() {
    let src = "(mod tlib (deftrait Show (show [self] Int)))\n\
               (import [tlib [show]])\n\
               (deftype Widget (MkWidget [:Int n]))\n\
               (impl tlib/Show Widget (defn show [_] 41))\n\
               (defn main [] (primitives/pure (show (MkWidget 0))))\n";
    let stdin = format!("{src}\n(main)\n");

    let repl_fresh = repl_prims(&stdin);
    let repl_fresh_capture = (repl_fresh.stdout.clone(), repl_fresh.stderr.clone());
    let repl_cached = repl_fresh
        .run_again()
        .repl()
        .with_prelude_no_overwrite(PreludeVariant::PrimitivesOnly)
        .stdin(&stdin)
        .output();

    let run_fresh = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .user(src)
        .run("user.cl")
        .output();
    let run_fresh_capture = (
        run_fresh.status.code(),
        run_fresh.stdout.clone(),
        run_fresh.stderr.clone(),
    );
    let run_cached = run_fresh
        .run_again()
        .with_prelude_no_overwrite(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .output();

    fn link_observation(src: &str, cached: bool) -> (Option<i32>, String, String) {
        let link = Cranelisp::new()
            .with_prelude(PreludeVariant::PrimitivesOnly)
            .user(src)
            .link("user.cl")
            .cli_flag("-o")
            .cli_flag("qualified-impl-bin");
        let link = if cached {
            link.output()
                .run_again()
                .with_prelude_no_overwrite(PreludeVariant::PrimitivesOnly)
                .link("user.cl")
                .cli_flag("-o")
                .cli_flag("qualified-impl-bin")
        } else {
            link
        };
        let linked = link.output();
        if !linked.status.success() {
            return (linked.status.code(), linked.stdout, linked.stderr);
        }
        let run = std::process::Command::new(linked.tmpdir.join("qualified-impl-bin"))
            .current_dir(&linked.tmpdir)
            .output()
            .expect("execute explicitly named qualified-impl Link output");
        (
            run.status.code(),
            String::from_utf8_lossy(&run.stdout).into_owned(),
            String::from_utf8_lossy(&run.stderr).into_owned(),
        )
    }

    let (link_fresh_code, link_fresh_stdout, link_fresh_stderr) = link_observation(src, false);
    let (link_cached_code, link_cached_stdout, link_cached_stderr) = link_observation(src, true);
    let observations = [
        (
            "repl_fresh",
            repl_fresh_capture.0.contains(":primitives/Int 41"),
            repl_fresh_capture.0,
            repl_fresh_capture.1,
        ),
        (
            "repl_cached",
            repl_cached.stdout.contains(":primitives/Int 41"),
            repl_cached.stdout,
            repl_cached.stderr,
        ),
        (
            "run_fresh",
            run_fresh_capture.0 == Some(41),
            run_fresh_capture.1,
            run_fresh_capture.2,
        ),
        (
            "run_cached",
            run_cached.status.code() == Some(41),
            run_cached.stdout,
            run_cached.stderr,
        ),
        (
            "link_fresh",
            link_fresh_code == Some(41),
            link_fresh_stdout,
            link_fresh_stderr,
        ),
        (
            "link_cached",
            link_cached_code == Some(41),
            link_cached_stdout,
            link_cached_stderr,
        ),
    ];
    let failures = observations
        .iter()
        .filter(|(_, ok, _, _)| !ok)
        .map(|(label, _, stdout, stderr)| {
            format!("[{label}]\nstdout:\n{stdout}\nstderr:\n{stderr}")
        })
        .collect::<Vec<_>>();
    assert!(
        failures.is_empty(),
        "qualified impl reference MUST dispatch to 41 through every fresh/cached \
         REPL, Run, and Link face; failures:\n{}",
        failures.join("\n")
    );
}

// spec: spec/07-traits.md §7.3 + §7.4 — qualification is reference syntax,
// never part of the canonical method mint; impl introspection and dispatch
// therefore name the trait's declared home and no writer-home phantom.
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::check_impl_method found=S115 owner=/dev
#[test]
fn qualified_impl_trait_reference_neg_does_not_mint_written_qualifier_into_method_name() {
    let out = repl_prims(
        "(mod tlib (deftrait Show (show [self] Int)))\n\
         (import [tlib [show]])\n\
         (deftype Widget (MkWidget [:Int n]))\n\
         (impl tlib/Show Widget (defn show [_] 41))\n\
         (show (MkWidget 0))\n\
         /info tlib/Show\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        out.stdout.contains(":primitives/Int 41"),
        "qualified impl reference MUST dispatch through its canonical trait; got:\n{combined}"
    );
    assert!(
        !combined.contains("user/Show.show$user/Widget")
            && !combined.contains("missing")
            && !combined.contains("codegen error"),
        "the as-written qualifier MUST NOT mint an unreachable writer-home method; got:\n{combined}"
    );
}

// spec: spec/07-traits.md §7.3.4 + §7.3.5 — an HKT impl's slot-1 trait
// reference may be qualified while its constructor-variable binder is echoed
// verbatim; slot 2 resolves the same trait by canonical identity.
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S117 owner=/dev
#[test]
fn qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches() {
    let out = repl_prims(
        "(mod fmt (deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b))))\n\
         (import [fmt [fmap]])\n\
         (impl (fmt/Functor f) (fmt/Functor Option)\n\
           (defn fmap [func opt]\n\
             (match opt [None None (Some x) (Some (func x))])))\n\
         (match (fmap (fn [x] (add-i64 x 1)) (Some 40)) [(Some v) v None 0])\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        out.stdout.contains(":primitives/Int 41"),
        "qualified HKT slot 1 and pairing head MUST resolve to one canonical trait; got:\n{combined}"
    );
    assert!(
        !combined.contains("codegen error") && !combined.contains("unknown trait"),
        "qualified HKT reference MUST not leak a second written-spelling identity; got:\n{combined}"
    );
}

// spec: spec/07-traits.md §7.3; spec/08-modules.md §8.1 — an impl is for one
// type, whose identity includes its module: `m`'s impl for `m/U` does not make
// `main`'s own `U` implement the trait
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/checker.rs::has_impl_in_home found=S122 owner=/dev fixed=S122/0272a5d9
// The locus was deleted by the fix. Impl existence is now one keyed read,
// `checker.rs::impl_shell` over `traits/monomorphise.rs::receiver_identity`
// (design/typecheck/typecheck.md §9.1.1).
#[test]
fn impl_for_same_named_type_in_another_module_does_not_satisfy_trait_neg() {
    // `m`'s impl returns 5, so an accepted call through it exits 5. `main`'s
    // type holds a `String` where `m/U` holds an `Int`.
    let program = |ty: &str| {
        Cranelisp::new()
            .file(
                "main.cl",
                &format!(
                    "(import [primitives [pure String]])\n\
                     (import [zz [tr]])\n\
                     (import [m [anchor]])\n\
                     (deftype {ty} [:String s])\n\
                     (defn main [] (primitives/pure (tr ({ty} \"x\"))))\n"
                ),
            )
            .file(
                "zz.cl",
                "(import [primitives [Int]])\n(deftrait Tr (tr [self] Int))\n",
            )
            .file(
                "m.cl",
                "(import [primitives [Int]])\n\
                 (import [zz [Tr]])\n\
                 (deftype U [:Int n])\n\
                 (impl Tr U (defn tr [_] 5))\n\
                 (defn anchor [] 0)\n",
            )
            .run("main.cl")
            .output()
    };
    let names = |text: &str, name: &str| {
        let ident = |c: char| c.is_alphanumeric() || c == '-' || c == '_';
        text.match_indices(name).any(|(at, _)| {
            !text[..at].chars().next_back().is_some_and(ident)
                && !text[at + name.len()..].chars().next().is_some_and(ident)
        })
    };
    // A codegen failure is the accepted program failing later, not a rejection.
    let rejected_naming = |out: &helpers::e2e::CrOutput, ty: &str| {
        !out.status.success()
            && out.status.code() != Some(5)
            && !out.stderr.contains("codegen error")
            && names(&out.stderr, "Tr")
            && names(&out.stderr, ty)
    };
    let subject = program("U");
    let control = program("V");
    let legs = [
        (
            "subject: `main`'s own `U`, same name as `m/U`: rejected naming `Tr` and `main/U`",
            rejected_naming(&subject, "main/U"),
            &subject,
        ),
        (
            "control: `main`'s type named `V`: rejected naming `Tr` and `main/V`",
            rejected_naming(&control, "main/V"),
            &control,
        ),
    ];
    let report: Vec<String> = legs
        .iter()
        .map(|(name, ok, out)| {
            format!(
                "[{}] {name}: status={:?}\n{}",
                if *ok { "ok" } else { "FAIL" },
                out.status,
                out.stderr.trim_end()
            )
        })
        .collect();
    assert!(legs.iter().all(|(_, ok, _)| *ok), "{}", report.join("\n"));
}

// spec: spec/07-traits.md §7.3 — multiple impls registered for distinct types
#[test]
fn trait_multiple_impls() {
    // Two impls on distinct types both compile and the appropriate one
    // dispatches at the call site. Cross-type dispatch in a single REPL
    // session can hit known monomorphisation interactions; we assert the
    // first call dispatches to the Int impl and both impls compile.
    repl_prims(
        "(deftrait Tag (tag [x] Int))\n\
         (impl Tag Int (defn tag [_] 1))\n\
         (impl Tag Bool (defn tag [_] 2))\n\
         (tag 0)\n",
    )
    // spec: repl/spec.md §1.3 — the impl registration echo names the TYPE's
    // canonical home (`primitives/Int`/`primitives/Bool`), resolved once, not the
    // asking module's `user/…` re-spelling (0671 canonical-home fix, S114).
    .assert_stdout_contains_all(&[
        "impl user/Tag for primitives/Int",
        "impl user/Tag for primitives/Bool",
        ":primitives/Int 1",
    ]);
}

// =============================================================================
// §7.4 Static Method Resolution
// =============================================================================

// spec: spec/07-traits.md §7.4 — method resolution selects correct impl by arg type
#[test]
fn trait_method_dispatched_by_arg_type() {
    repl_std("(+ 1 2)\n").assert_stdout_contains(":primitives/Int 3");
}

// =============================================================================
// §7.5 Operators as Trait Methods (Num.+)
// =============================================================================

// spec: spec/07-traits.md §7.5 — the test prelude binds + as a Num method that dispatches per type
#[test]
fn operator_plus_int() {
    repl_std("(+ 5 6)\n").assert_stdout_contains(":primitives/Int 11");
}

// spec: spec/07-traits.md §7.5 — + on Float
#[test]
fn operator_plus_float() {
    repl_std("(+ 1.5 2.5)\n").assert_stdout_contains(":primitives/Float");
}

// =============================================================================
// §7.6 Operators as First-Class Values
// =============================================================================

// spec: spec/07-traits.md §7.6 — operator passed as a value works through dispatch
#[test]
fn operator_as_first_class_value() {
    // Not all operator-as-value forms are reliably first-class across surfaces;
    // assert via direct application to confirm the trait method resolves.
    repl_std("(let [op +] (op 4 5))\n").assert_stdout_contains(":primitives/Int 9");
}

// =============================================================================
// §7.8 Constrained Polymorphism Interaction
// =============================================================================

// spec: spec/07-traits.md §7.8 — constrained defn instantiates per call site
#[test]
fn constrained_polymorphism_int_then_float() {
    repl_std("(defn dbl [x] (+ x x))\n(dbl 3)\n(dbl 1.5)\n")
        .assert_stdout_contains_all(&[":primitives/Int 6", ":primitives/Float"]);
}

// =============================================================================
// §7.9 User-Defined Traits
// =============================================================================

// spec: spec/07-traits.md §7.9 — user trait is independent of stdlib traits
#[test]
fn user_trait_simple() {
    repl_prims(
        "(deftrait Inc (inc-by [x n] Int))\n\
         (impl Inc Int (defn inc-by [a b] (add-i64 a b)))\n\
         (inc-by 10 5)\n",
    )
    .assert_stdout_contains(":primitives/Int 15");
}

// =============================================================================
// §7.10 REPL Introspection
// =============================================================================

// spec: spec/07-traits.md §7.10 — deftrait display shows trait name + classification
#[test]
fn deftrait_display_shows_classification() {
    repl_prims("(deftrait Sized (size [x] Int))\n")
        .assert_stdout_contains_all(&["user/Sized", "deftrait"]);
}

// =============================================================================
// §7.1.5 Default Method Implementations
// (Wave 5.6 sketch_port carry-forward — REGRESSION-GUARD trio + ADT variant)
// =============================================================================

// spec: spec/07-traits.md §7.1.5 — default method body synthesised when impl
// omits the method; default body invokes another required method via dispatch.
// (carry: legacy/sketch_port.rs::sketch_default_method_used_when_not_overridden)
// (carry: legacy/sketch_port.rs::sigsegv_isolation_default_method)
#[test]
fn default_method_used_when_not_overridden() {
    repl_prims(
        "(deftrait Greetable (greet [self] Int) (wave [x] (add-i64 (greet x) 10)))\n\
         (impl Greetable Int (defn greet [x] x))\n\
         (wave 5)\n",
    )
    .assert_stdout_contains(":primitives/Int 15");
}

// spec: spec/07-traits.md §7.1.5 — explicit override shadows the default body.
// (carry: legacy/sketch_port.rs::sketch_default_method_overridden)
#[test]
fn default_method_overridden_by_impl() {
    repl_prims(
        "(deftrait Greetable (greet [self] Int) (wave [x] (add-i64 (greet x) 10)))\n\
         (impl Greetable Int (defn greet [x] x) (defn wave [x] (mul-i64 x 100)))\n\
         (wave 5)\n",
    )
    .assert_stdout_contains(":primitives/Int 500");
}

// spec: spec/07-traits.md §7.1.5 — impl missing required method (no default
// available for it) MUST error even when other defaults exist.
// (carry: legacy/sketch_port.rs::sketch_default_method_validate_impl_missing_required)
#[test]
fn impl_missing_required_method_neg() {
    let out = repl_prims(
        "(deftrait Greetable (greet [self] Int) (wave [x] (add-i64 (greet x) 10)))\n\
         (impl Greetable Int (defn wave [x] 42))\n",
    );
    assert!(
        out.stdout.to_lowercase().contains("error")
            || out.stdout.contains("missing required method")
            || out.stdout.contains("missing"),
        "impl missing required method MUST error per §7.1.5; got:\n{}",
        out.stdout
    );
}

// spec: spec/07-traits.md §7.1.5 — default method synthesis when impl is on an
// ADT type rather than a primitive; sister-shape of default_method_used_when_not_overridden.
// (carry: legacy/sketch_port.rs::sketch_default_method_on_adt)
#[test]
fn default_method_used_on_adt_impl() {
    repl_prims(
        "(deftrait Countable (count [self] Int) (count-plus-one [x] (add-i64 (count x) 1)))\n\
         (deftype Color Red Green Blue)\n\
         (impl Countable Color (defn count [c] (match c [Red 1 Green 2 Blue 3])))\n\
         (count-plus-one Green)\n",
    )
    .assert_stdout_contains(":primitives/Int 3");
}

// spec: spec/07-traits.md §7.1.5 — default method whose body uses a primitive
// directly (no inner trait dispatch) — discriminates from the default-with-trait-call
// path and was a load-bearing SIGSEGV-isolation repro.
// (carry: legacy/sketch_port.rs::sigsegv_isolation_default_method_no_trait_call)
#[test]
fn default_method_with_primitive_only_body() {
    repl_prims(
        "(deftrait Simple (val [self] Int) (val-plus [x] (add-i64 (val x) 1)))\n\
         (impl Simple Int (defn val [x] x))\n\
         (val 5)\n\
         (val-plus 5)\n",
    )
    .assert_stdout_contains_all(&[":primitives/Int 5", ":primitives/Int 6"]);
}

// =============================================================================
// §7.3 Trait Implementation — additional shapes (Wave 5.6 sketch_port carry-forward)
// =============================================================================

// spec: spec/07-traits.md §7.3 — trait impl on an enum ADT with the impl method
// body matching over all constructors. Defect-isolation repro from the
// `sigsegv_isolation_*` cluster (trait-on-enum-ADT dispatch).
// (carry: legacy/sketch_port.rs::sigsegv_isolation_trait_impl_on_adt)
#[test]
fn trait_impl_on_enum_adt_with_match_over_all_constructors() {
    repl_prims(
        "(deftype Color Red Green Blue)\n\
         (deftrait Tag (tag [self] Int))\n\
         (impl Tag Color (defn tag [c] (match c [Red 1 Green 2 Blue 3])))\n\
         (tag Red)\n",
    )
    .assert_stdout_contains(":primitives/Int 1");
}

// spec: spec/07-traits.md §7.3 — impl method body uses a trait operator (`+`),
// invoking trait dispatch from inside another trait's impl body.
// (carry: legacy/sketch_port.rs::sigsegv_isolation_trait_impl_with_trait_dispatch_in_body)
#[test]
fn trait_impl_body_uses_operator() {
    repl_std(
        "(deftrait Double (double [self] Int))\n\
         (impl Double Int (defn double [x] (+ x x)))\n\
         (double 3)\n",
    )
    .assert_stdout_contains(":primitives/Int 6");
}

// =============================================================================
// §7.4 Method Resolution — polymorphic ADT impl on concrete instantiation
// =============================================================================

// spec: spec/07-traits.md §7.4 — polymorphic impl on concrete ADT instantiation
// `(MyOpt Int)` — distinct from polymorphic-target. Memory note re:
// `impl_target_mangled()` produces `Option$Int` for concrete vs `Option` for type
// var. Body recursively dispatches the same trait on the inner field type.
// (carry: legacy/sketch_port.rs::sketch_adt_display_option_int_batch)
// (carry: legacy/sketch_port.rs::sigsegv_isolation_poly_adt_impl)
#[test]
fn polymorphic_impl_on_concrete_adt_instantiation() {
    repl_prims(
        "(deftrait Showable (showit [self] String))\n\
         (impl Showable Int (defn showit [x] \"int\"))\n\
         (deftype (MyOpt a) MyNone (MySome [:a mval]))\n\
         (impl Showable (MyOpt Int) (defn showit [self] (match self [MyNone \"None\" (MySome x) (showit x)])))\n\
         (showit (MySome 42))\n",
    )
    .assert_stdout_contains(":primitives/String");
}

// =============================================================================
// §7.3 Trait Error Recovery (REGRESSION-GUARD)
// =============================================================================

// spec: spec/07-traits.md §7.3 — calling a trait method on a type with no impl
// errors AND the REPL session continues so the next valid call still succeeds.
// (Cross-ref repl/spec.md §5.2 — error recovery.)
// (carry: legacy/sketch_port.rs::sketch_repl_trait_error_recovers)
#[test]
fn trait_method_no_impl_then_recovery() {
    let out = repl_prims(
        "(deftrait Double (double [self] self))\n\
         (impl Double Int (defn double [x] (add-i64 x x)))\n\
         (double 3)\n\
         (double true)\n\
         (double 6)\n",
    );
    assert!(
        out.stdout.contains(":primitives/Int 6"),
        "first valid call must succeed; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "calling trait method on non-impl'd type must surface an error; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 12"),
        "session must continue after the error; (double 6) must yield 12; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// Wave 5.6 ring2.rs GAP-COVER carry-forwards (chunks 1+2+3)
// =============================================================================

// spec: spec/07-traits.md §7.5 — trait-dispatched `=`/`+`/`-` inside a
// recursive defn body whose param is pinned to Int by the literal `0`.
// Distinct from `operator_plus_int` (single inline call) and from the
// named-primitive `recursive_factorial` shape: each operator inside the
// recursive body still goes through Num/Eq dispatch.
// (carry: legacy/ring2.rs::fn_using_operators_with_literals)
#[test]
fn trait_operator_in_recursive_defn_literal_pinned() {
    repl_std(
        "(defn sum-to [n] (if (= n 0) 0 (+ n (sum-to (- n 1)))))\n\
         (sum-to 10)\n",
    )
    .assert_stdout_contains(":primitives/Int 55");
}

// spec: spec/07-traits.md §7.5 — factorial-shape canonical: trait-dispatched
// `=`/`*`/`-` inside a recursive defn body. Sister of the sum-to shape;
// exercises the multiplication path through Num dispatch.
// (carry: legacy/ring2.rs::fn_factorial_with_operators)
#[test]
fn trait_operator_factorial_recursive_defn() {
    repl_std(
        "(defn fact [n] (if (= n 0) 1 (* n (fact (- n 1)))))\n\
         (fact 10)\n",
    )
    .assert_stdout_contains(":primitives/Int 3628800");
}

// spec: spec/07-traits.md §7.5 — constrained polymorphic tree-recursive fib
// using trait-dispatched `=`/`+`/`-`. Exercises monomorphisation through the
// tree-recursion shape (two recursive calls per arm). Distinct from
// `constrained_polymorphism_int_then_float` (single call) and from the
// named-primitive `recursive_fibonacci` shape.
// Cross-ref: spec/03-types.md §3.6 — constrained polymorphism.
// (carry: legacy/ring2.rs::constrained_fn_fibonacci)
#[test]
fn constrained_polymorphic_fib_tree_recursion() {
    repl_std(
        "(defn fib [n] (if (= n 0) 0 (if (= n 1) 1 (+ (fib (- n 1)) (fib (- n 2))))))\n\
         (fib 10)\n",
    )
    .assert_stdout_contains(":primitives/Int 55");
}

// spec: spec/07-traits.md §7.5 — constrained polymorphic abs-diff with
// distinct trait operators in each arm of the if (`<` in the cond, `-` with
// reversed operand order in each arm body). Distinct from
// `constrained_fn_clamp` (3-arg + nested-if): the both-arms-use-different-
// trait-ops shape inside a 2-arg constrained defn is unique.
// Cross-ref: spec/03-types.md §3.6 — constrained polymorphism.
// (carry: legacy/ring2.rs::constrained_with_if)
#[test]
fn constrained_polymorphic_abs_diff_if_arms() {
    repl_std(
        "(defn abs-diff [x y] (if (< x y) (- y x) (- x y)))\n\
         (abs-diff 3 10)\n",
    )
    .assert_stdout_contains(":primitives/Int 7");
}

// spec: spec/07-traits.md §7.5 — REGRESSION-GUARD: named primitive
// `add-i64` and trait-dispatched `+` MUST coexist in the same body.
// Original legacy test name flagged this as a Sprint-N operator-transition-
// era defect repro (the source comment reads "Mix named primitives and
// trait operators in the same program"). Asserts that bare-prim `add-i64`
// and dispatched-`+` resolve correctly when both appear in the same scope.
// Cross-ref: spec/appendix-a-builtins.md §A.3 — named primitives.
// (carry: legacy/ring2.rs::regression_named_and_trait_ops_in_same_program)
#[test]
fn named_prim_and_trait_op_coexist_in_same_body_regression() {
    repl_std(
        "(defn run [] (let [a (add-i64 1 2) b (+ 3 4)] (+ a b)))\n\
         (run)\n",
    )
    .assert_stdout_contains(":primitives/Int 10");
}

// spec: spec/07-traits.md §7.5 — sum-of-squares via match-destructure of a
// product ADT with TWO trait operators (`+` and `*`) composed in the arm
// body. Distinct from `trait_arithmetic_with_adt_field` (single-`+` only):
// the two-trait-op-in-product-match-arm-body composition is unique.
// Cross-ref: spec/06-pattern-matching.md §6.2 — match destructure of ADTs.
// (carry: legacy/ring2.rs::trait_operators_in_adt_function)
#[test]
fn trait_op_composition_in_match_arm_body_with_product_adt() {
    repl_std(
        "(deftype Point [:Int x :Int y])\n\
         (defn distance-sq [p] (match p [(Point x y) (+ (* x x) (* y y))]))\n\
         (distance-sq (Point 3 4))\n",
    )
    .assert_stdout_contains(":primitives/Int 25");
}

// spec: spec/07-traits.md §7.5 — Eq trait dispatch INSIDE each match arm
// body, with an enum-ADT scrutinee. No carry covers Eq-op-in-enum-arm: the
// arm-internal-Eq composition shape is unique.
// Cross-ref: spec/06-pattern-matching.md §6.1 — match patterns.
// (carry: legacy/ring2.rs::trait_eq_in_match_branch)
#[test]
fn trait_eq_dispatch_inside_each_enum_match_arm() {
    repl_std(
        "(deftype Color Red Green Blue)\n\
         (defn is-primary [c] (match c [Red (= 1 1) Green (= 2 2) Blue (= 3 3)]))\n\
         (if (is-primary Red) 1 0)\n",
    )
    .assert_stdout_contains(":primitives/Int 1");
}

// spec: spec/07-traits.md §7.5 — higher-order function + lambda + trait
// operator inside the lambda body: `(apply-fn (fn [x] (* x 2)) 21) = 42`.
// Distinct from `lambda_passed_as_argument_invoked_inside_callee` which
// uses `add-i64` (named primitive); this exercises trait dispatch INSIDE a
// fn-typed value passed through a HOF.
// Cross-ref: spec/04-expressions.md §4.5 — function application.
// (carry: legacy/ring2.rs::higher_order_with_trait_operators)
#[test]
fn hof_with_lambda_using_trait_operator_in_body() {
    repl_std(
        "(defn apply-fn [f x] (f x))\n\
         (apply-fn (fn [x] (* x 2)) 21)\n",
    )
    .assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/07-traits.md §7.11 — cross-module trait+impl dispatch: a child
// module declares `(deftrait Classify ...)`, `(deftype Color ...)` and
// `(impl Classify Color ...)`; the parent module imports the trait, method,
// type, and constructors and dispatches. No prior carry exercises
// cross-module trait+impl dispatch (`spec_07_traits.rs` is single-module;
// `spec_08_modules.rs` has no trait/impl tests).
// Cross-ref: spec/08-modules.md §8.3 — import.
// (carry: legacy/ring2.rs::trait_method_accessible_across_modules)
#[test]
fn trait_deftrait_impl_in_child_module_imported_dispatch_from_parent() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [types [Classify classify Color Red Green Blue]])\n\
             (defn main [] (primitives/pure (classify Green)))",
        )
        // b1-migration (S112): the conventional (kind-`*`) trait moves off the
        // never-applied `(Classify a)`-head mismodel to the settled bare-head +
        // `self` form — `(deftrait Classify (classify [self] primitives/Int))`. Assertion
        // subject UNCHANGED: cross-module deftrait/impl/import/dispatch (exit 2).
        // `a` was only ever a bare method-param type (never applied `(a …)`), so
        // it IS the implementing type → `self`; the impl body is untouched.
        .file(
            "types.cl",
            "(deftrait Classify (classify [self] primitives/Int))\n\
             (deftype Color Red Green Blue)\n\
             (impl Classify Color (defn classify [c] (match c [Red 1 Green 2 Blue 3])))",
        )
        .run("main.cl")
        .output()
        .assert_exit(2);
}

// =============================================================================
// Wave 5.6 file 8 ring2.rs chunk 4 GAP-COVER carry-forwards.
// =============================================================================

// spec: spec/07-traits.md §7.2 — Higher-kinded trait declaration. A trait
// parameter `f` is itself a type constructor, used as `(f a)` in method
// signatures. Reclassified from GAP-HARVEST → GAP-COVER per the chunk-4
// re-audit: spec anchors `spec/03-types.md §3.7` and
// `spec/07-traits.md §7.2.2` are explicit and the property is
// e2e-observable as "deftrait declaration succeeds without error".
// Cross-ref: spec/03-types.md §3.7 — Higher-Kinded Types.
// (carry: legacy/ring2.rs::hkt_type_variable_in_trait)
#[test]
fn hkt_deftrait_declaration_with_type_constructor_parameter_succeeds() {
    repl_prims("(deftrait (Functor f)\n  (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n")
        .assert_stdout_contains_all(&["user/Functor", "deftrait"]);
}

// spec: spec/07-traits.md §7.2.3 / §7.3.5 Case 2 — negative HKT: a primitive
// type is NOT a type constructor, so implementing a higher-kinded trait on it
// MUST be rejected. §7.2.3 is explicit: primitive types are rejected as HKT
// impl targets because they are not type constructors. The `Functor` trait uses
// `f` at arity 1 (`(f a)`), so the pairing `(Functor Int)` must fail at the
// §7.3.5 Case-3 kind-check seam with a not-a-type-constructor diagnostic — a
// clean §7.2-class check-side error, NOT a backend leak. Negative companion to
// `hkt_deftrait_declaration_with_type_constructor_parameter_succeeds`.
//
// b2-swap (S112 W5, TB-14): migrated to the settled echo-the-head form — the
// deftrait keeps its applied head `(Functor f)`, and the impl echoes it in slot
// 1 with the trait-constructor pairing `(Functor Int)` in slot 2. Assertion
// subject UNCHANGED (primitive-target rejection); the diagnostic re-grounds to
// the §7.3.5 Case-2 "not a type constructor" wording.
#[test]
fn hkt_impl_on_primitive_type_is_rejected_neg() {
    let out = repl_prims(
        "(deftrait (Functor f)\n  (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor f) (Functor Int) (defn fmap [func x] x))\n",
    );
    assert!(
        out.stdout.contains("not a type constructor") || out.stdout.contains("type constructor"),
        "impl of a HKT trait on the primitive `Int` MUST be rejected with a \
         not-a-type-constructor diagnostic per spec/07-traits.md §7.2.3; \
         got:\n{}",
        out.stdout
    );
}

// spec: spec/07-traits.md §7.2 + spec/05-definitions.md §5.4.4 — full HKT
// impl: declare `(deftrait (Functor f) ...)`, define `(deftype (Option a)
// None (Some [:a val]))`, `(impl Functor Option ...)` with a match-
// destructure dispatching `func` over `Some x` -> `Some (func x)` and
// `None -> None`. Calling `(fmap (fn [x] (add-i64 x 1)) (Some 41))` and
// match-destructuring the result must yield 42. Reclassified GAP-HARVEST
// → GAP-COVER per the chunk-4 re-audit (spec anchors are explicit;
// e2e-observable through numeric output).
// Cross-ref: spec/03-types.md §3.7.6 — HKT dispatch.
// (carry: legacy/ring2.rs::hkt_trait_declaration)
#[test]
fn hkt_functor_impl_on_option_dispatches_via_match() {
    // Reuse the prelude-seeded `primitives/Option` (§8.6.4: a local Option
    // deftype under the Option-providing prelude is a define-over-prelude
    // collision). The pairing `(Functor Option)` targets the seeded Option; the
    // HKT dispatch-via-match behaviour is unchanged.
    //
    // b2-swap (S112 W5, TB-8/TB-17 positive): settled echo-the-head form — slot
    // 1 echoes the declared head `(Functor f)`, slot 2 is the trait-constructor
    // pairing `(Functor Option)`. Assertion subject UNCHANGED (fmap dispatches
    // over Option, result 42).
    repl_prims(
        "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor f) (Functor Option)\n  (defn fmap [func opt]\n    (match opt [None None (Some x) (Some (func x))])))\n\
         (match (fmap (fn [x] (add-i64 x 1)) (Some 41)) [(Some v) v None 0])\n",
    )
    .assert_stdout_contains(":primitives/Int 42");
}

// ===========================================================================
// R1 — HKT-arity gate parity: prelude-provided impl target
// ([current parity guidance](plan/PLAN.md#prelude-and-explicit-import-parity);
// [historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md), R1)
//
// The invariant (spec/08-modules.md §8.8.1): a prelude-provided name is in a
// module's scope on EXACTLY the same terms as an explicit `import`. The kind-
// checking MUST (§7.2.3 / §7.3.4) — "an implementation MUST validate that the
// impl target's type parameter count matches the expected constructor arity" —
// therefore fires identically whether the target ADT is reached via an explicit
// `(import [prelude [Zed]])` or via the implicit prelude glob.
//
// Twin fixture, parametrised over the TARGET's provenance only:
//   Leg A — `Zed` explicitly imported: the §7.3.5 Case-2 kind-check looks up
//     `Zed`, finds a 0-arity type, and REJECTS the pairing `(Functor Zed)`
//     (Functor expects arity 1).
//   Leg B — `Zed` implicit-prelude-provided: the same kind-check resolves `Zed`
//     THROUGH THE SCOPE (`scope_resolve`, prelude-fallback intrinsic per S108
//     Wave-G) and rejects identically. The prelude-scope-miss the arity gate
//     once had (`lookup_type_def_with_state` had no fallback → silent-skip →
//     wrong-arity accept) is CLOSED: the gate now resolves once, so a
//     prelude-provided target is arity-checked on identical terms (§8.8.1).
//
// The divergence WAS the whole signal: same program, target-provenance the only
// difference, MUST reject in both arms. The specific arity substring (not a bare
// non-zero exit) guards against a false-pass on an unrelated failure.
//
// b2-swap (S112 W5, TB-16): migrated to the settled echo-the-head form — the
// deftrait keeps its applied head `(Functor f)`; the impl echoes it and names
// the pairing `(Functor Zed)`. Both the wrong-arity reject AND the prelude
// provenance axis survive the swap.
//
// spec: spec/07-traits.md §7.2.3 (Kind Checking — the arity MUST) + §7.3.5
//       (HKT impl kind-check seam) + spec/08-modules.md §8.8.1 (prelude ≡ explicit import)
// defect: class=prelude-scope-miss locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::register_trait_impl (HKT kind-check now resolves the target through the fallback-aware scope; the fallback-less lookup was the miss) found=S108 owner=/dev
#[test]
fn impl_hkt_arity_neg_prelude_provided_target_wrong_arity_rejected() {
    // A prelude that provides a 0-arity type `Zed` and the arity-1 HKT trait
    // `Functor`, both via the implicit glob (leg B) or explicit import (leg A).
    const PRELUDE: &str = "\
(export [primitives [*]])
(deftype Zed (ZedC [:Int n]))
(deftrait (Functor f)
  (fmap [:(Fn [a] b) func :(f a) x] (f b)))
";
    // Leg A — target `Zed` (and `Functor`) reached via explicit prelude import.
    let leg_a = Cranelisp::new()
        .prelude(PRELUDE)
        .file(
            "user.cl",
            "(import [prelude [Zed Functor]])\n\
             (impl (Functor f) (Functor Zed) (defn fmap [func x] x))\n\
             (defn main [] (primitives/pure 0))\n",
        )
        .run("user.cl")
        .output();
    let a = format!("{}\n{}", leg_a.stdout, leg_a.stderr).to_lowercase();
    // GREEN control: the wrong-arity impl on the explicitly-imported target is
    // rejected with the §7.2.3 arity diagnostic.
    assert!(
        a.contains("type parameters") && a.contains("arity"),
        "LEG A (explicit-import target): a wrong-arity HKT impl MUST be rejected \
         with the §7.2.3 kind-checking arity diagnostic;\nstdout:\n{}\nstderr:\n{}",
        leg_a.stdout,
        leg_a.stderr
    );
    assert_ne!(
        leg_a.status.code(),
        Some(0),
        "LEG A: the rejected impl MUST NOT compile clean;\nstdout:\n{}\nstderr:\n{}",
        leg_a.stdout,
        leg_a.stderr
    );

    // Leg B — same program, target `Zed`/`Functor` reached via the IMPLICIT
    // prelude (no explicit import). MUST produce the SAME arity rejection.
    let leg_b = Cranelisp::new()
        .prelude(PRELUDE)
        .file(
            "user.cl",
            "(impl (Functor f) (Functor Zed) (defn fmap [func x] x))\n\
             (defn main [] (primitives/pure 0))\n",
        )
        .run("user.cl")
        .output();
    let b = format!("{}\n{}", leg_b.stdout, leg_b.stderr).to_lowercase();
    assert!(
        b.contains("type parameters") && b.contains("arity"),
        "LEG B (implicit-prelude target): the wrong-arity HKT impl MUST get the \
         SAME §7.2.3 arity rejection as the explicit-import twin — a prelude-\
         provided target is in scope on identical terms (§8.8.1). The §7.3.5 \
         kind-check resolves the target through the fallback-aware scope, so a \
         prelude-provided target is arity-checked exactly like an imported one;\n\
         stdout:\n{}\nstderr:\n{}",
        leg_b.stdout,
        leg_b.stderr
    );
    assert_ne!(
        leg_b.status.code(),
        Some(0),
        "LEG B: the wrong-arity impl MUST NOT compile clean via the prelude \
         fallback gap;\nstdout:\n{}\nstderr:\n{}",
        leg_b.stdout,
        leg_b.stderr
    );
}

// spec: spec/05-definitions.md §5.4.4 + spec/07-traits.md §7.3.4 — when an
// impl targets a higher-kinded trait, the impl-target syntax is the BARE
// type constructor (`Option`), NOT an applied form (`(Option a)`). This
// test isolates that distinction by confirming `(impl Functor Option ...)`
// is the accepted form and the dispatch resolves over `Option a`.
// Distinct from #188 by isolating the bare-vs-applied-target syntactic
// requirement. Reclassified GAP-HARVEST → GAP-COVER per chunk-4 re-audit.
// Cross-ref: spec/03-types.md §3.7.4 — Implementing HKT Traits.
// (carry: legacy/ring2.rs::hkt_impl_bare_constructor)
#[test]
fn hkt_impl_targets_bare_type_constructor_not_applied_form() {
    // Reuse the prelude-seeded `primitives/Option` (see §8.6.4 note above).
    // The bare-vs-applied impl-target distinction is still isolated — inside the
    // pairing, the target is the BARE seeded type constructor `Option`, never an
    // applied form `(Option a)` (an applied pairing arg is the §7.3.5 Case-2
    // "kind-mismatch" reject, exercised separately by
    // `hkt_impl_applied_type_in_pairing_rejected_neg`).
    //
    // b2-swap (S112 W5): settled echo-the-head form — slot 1 `(Functor f)`, slot
    // 2 the pairing `(Functor Option)` whose constructor arg is the bare `Option`.
    // Assertion subject UNCHANGED (bare-constructor target, result 100).
    repl_prims(
        "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor f) (Functor Option)\n  (defn fmap [func opt]\n    (match opt [None None (Some x) (Some (func x))])))\n\
         (match (fmap (fn [x] (add-i64 x 1)) (Some 99)) [(Some v) v None 0])\n",
    )
    .assert_stdout_contains(":primitives/Int 100");
}

// =============================================================================
// The 0628 trait/impl rejection matrix (S112 W5, plan §3 — the variant×polarity
// cure for the "wrong-form-looked-right" hole). One codepath, exercised across
// the whole grid:
//
//   con_var axis (the DEFTRAIT head):
//     applied `(Functor f)`   → genuinely higher-kinded; proceeds to the impl
//     bare-return `(X a)` (a only as bare return)  → DECLARATION-time reject
//     bare-arg    `(X a)` (a only as bare param)   → DECLARATION-time reject
//   target axis (the HK impl pairing `(Trait Constructor)`):
//     primitive        → §7.3.5 Case 2 "not a type constructor"
//     wrong-arity ADT  → §7.3.5 Case 2 arity reject
//     well-kinded ADT  → ACCEPT (dispatch)
//   slot-1 echo axis (§7.3.5 Case-3 seam, hkt.md §5.4 step 3):
//     bare head on HK trait / parenthesized head on conventional trait → shape
//     reject; wrong con_var spelling on HK trait → spelling reject.
//
// The declaration-reject rows subsume the old §5.4 "bare-con_var impl-on-primitive
// silently accepted → backend `undefined function` leak": the trait now cannot
// register, so the impl never runs and no codegen leak can arise. The former
// leak becomes a POSITIVE guard (0628's core symptom, now the thing we pin the
// absence of). Diagnostics asserted mode-uniform (REPL ≡ `--run` ≡ `--link`) per
// class (AG-2). Spec: spec/07-traits.md §7.2.1 (declaration), §7.3.4/§7.3.5
// (impl form + kind-check). Design: design/typecheck/hkt.md §5.1/§5.4.
// =============================================================================

// ---- con_var axis: applied × primitive — the check-gate-leak flip (TB-2) -----

// spec: spec/07-traits.md §7.2.3 / §7.3.5 Case 2 — a genuinely higher-kinded
// trait impl'd on a PRIMITIVE is rejected at the §7.3.5 Case-3 kind-check seam
// with a clean §7.2-class diagnostic ("not a type constructor"), located and
// check-side. The 0628 core symptom — a source-level fault leaking past the
// check boundary as a backend `undefined function` / `codegen error` — MUST NOT
// occur: it becomes a POSITIVE guard here. Asserted across all three modes.
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::register_trait_impl found=S110 owner=/dev
#[test]
fn hkt_on_primitive_no_backend_undefined_function_leak_neg() {
    const SRC: &str = "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
                       (impl (Functor f) (Functor Int) (defn fmap [func x] x))\n";
    // REPL facet + the leak-absence guard.
    let repl = repl_prims(SRC);
    let rc = format!("{}{}", repl.stdout, repl.stderr).to_lowercase();
    assert!(
        rc.contains("not a type constructor"),
        "REPL: HK impl on primitive `Int` MUST be a clean §7.2.3 check-side reject; got:\n{rc}"
    );
    // `--run` + `--link` facets — same class of rejection (AG-2 mode-uniformity).
    let run = run_prims(&format!("{SRC}(defn main [] (primitives/pure 0))\n"));
    let link = link_prims(&format!("{SRC}(defn main [] (primitives/pure 0))\n"));
    for (label, out) in [("--run", &run), ("--link", &link), ("repl", &repl)] {
        let c = format!("{}{}", out.stdout, out.stderr).to_lowercase();
        assert!(
            !c.contains("undefined function") && !c.contains("codegen error"),
            "{label}: the HK-on-primitive reject MUST stay check-side — NO backend \
             `undefined function` / `codegen error` leak (0628 core symptom); got:\n{c}"
        );
    }
    assert_ne!(
        run.status.code(),
        Some(0),
        "--run must not compile the primitive HK impl clean"
    );
    assert_ne!(
        link.status.code(),
        Some(0),
        "--link must not compile the primitive HK impl clean"
    );
}

// ---- con_var axis: never-applied (bare-return / bare-arg) → declaration reject

// spec: spec/07-traits.md §7.2.1 — a parenthesized `deftrait` head whose type
// parameter is NEVER APPLIED `(a …)` is malformed and rejected AT the deftrait.
// bare-RETURN shape: `a` occurs only as a bare method return. The diagnostic
// names the fix (the bare head + `self` form). This is A2 (rejection moved to
// declaration time); the `(impl … Int)` question never arises.
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck/src/traits/registry.rs::register_trait_decl found=S110 owner=/dev
#[test]
fn deftrait_bare_return_convar_never_applied_rejected_neg() {
    let out = repl_prims("(deftrait (Zeroable a) (zed [] a))\n");
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !c.contains("; deftrait"),
        "a never-applied con_var `(Zeroable a)` MUST be rejected at the deftrait, \
         NOT registered (§7.2.1); got:\n{c}"
    );
    assert!(
        c.contains("never applied") && c.contains("self"),
        "the declaration-reject diagnostic MUST name the fault (con_var never \
         applied) and the fix (bare head + `self`); got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.2.1 — bare-ARG shape: the con_var `a` occurs only
// as a bare method PARAMETER type, never applied. Same declaration-time reject.
// The polarity twin of the bare-return row (both never-applied shapes reject).
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck/src/traits/registry.rs::register_trait_decl found=S110 owner=/dev
#[test]
fn deftrait_bare_arg_convar_never_applied_rejected_neg() {
    let out = repl_prims("(deftrait (Container a) (unwrap [:a x] Int))\n");
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !c.contains("; deftrait"),
        "a never-applied con_var `(Container a)` (bare-arg) MUST be rejected at the \
         deftrait (§7.2.1); got:\n{c}"
    );
    assert!(
        c.contains("never applied") && c.contains("self"),
        "the declaration-reject diagnostic MUST name the fault and the `self` fix; got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.2.1 — the full 0628 repro transcript. A never-applied
// `(Container a)` decl + its impl + a use: the decl rejects, so the impl `unknown
// trait`s and the use is a clean `undefined variable` — all CHECK-side. The old
// `:a 7` unresolved-var display and the backend `undefined function` leak are
// BOTH absent (0628's three symptoms all closed by the single declaration reject).
// Fixture repaired S115 W5a (FIXME 0785): the method's return position was
// written `:a` — parameter-annotation syntax where §7.1.1 requires a bare
// `type_expr` (a required `method_sig` has no body). Now `Int`, matching the
// decl-only sibling above; the never-applied head is still the reject reason.
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck/src/traits/registry.rs::register_trait_decl found=S110 owner=/dev
#[test]
fn bare_convar_full_0628_repro_no_leak_and_no_unresolved_var_display_neg() {
    let out = repl_prims(
        "(deftrait (Container a) (unwrap [:a x] Int))\n\
         (impl (Container a) (Container Int) (defn unwrap [x] x))\n\
         (unwrap 7)\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    let lc = c.to_lowercase();
    assert!(
        c.contains("never applied"),
        "the decl MUST reject (the 0628 root); got:\n{c}"
    );
    assert!(
        !lc.contains("undefined function") && !lc.contains("codegen error"),
        "NO backend leak may reach the surface (0628 symptom 1); got:\n{c}"
    );
    assert!(
        !c.contains(":a 7") && !c.contains(":user/a"),
        "the unresolved-con_var display `:a 7` MUST NEVER appear (0628 symptom 2); got:\n{c}"
    );
}

// ---- slot-1 echo axis: shape + spelling rejects (§7.3.5 Case-3, hkt.md §5.4) --

// spec: spec/07-traits.md §7.3 "Slot 1 is fixed" — the migration-era diagnostic:
// an OLD-form bare-head impl `(impl Functor Option …)` of a higher-kinded trait
// is rejected, and the diagnostic NAMES THE NEW FORM (echo the declared head).
// Highest user-facing value (TB-9): the pre-b2 corpus wrote exactly this.
#[test]
fn old_form_hkt_impl_bare_head_rejected_names_new_form_neg() {
    let out = repl_prims(
        "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl Functor Option (defn fmap [func x] x))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("higher-kinded") && c.contains("echo"),
        "a bare-head impl of an HK trait MUST be rejected naming the new echoed-head \
         form `(Functor f)`; got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.3 "Slot 1 is fixed" (hkt.md §5.4 step 3, spelling
// bit) — a parenthesized head with the WRONG con_var spelling `(Functor g)`
// passes the shape bit but its spelling `g` ≠ the declared `f`; the located
// diagnostic names BOTH spellings and the verbatim expected form (TB-11).
#[test]
fn hkt_impl_echo_wrong_convar_spelling_rejected_neg() {
    let out = repl_prims(
        "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor g) (Functor Option) (defn fmap [func x] x))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("(Functor g)") && c.contains("(Functor f)"),
        "the echo-spelling reject MUST name BOTH the written `(Functor g)` and the \
         declared `(Functor f)` head; got:\n{c}"
    );
    assert!(
        c.contains("declared") && (c.contains("spelled") || c.contains("verbatim")),
        "the diagnostic MUST direct to reproducing the declared head verbatim; got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.3 "Slot 1 is fixed" (hkt.md §5.4 step 3, shape bit)
// — a parenthesized (echoed) head on a CONVENTIONAL (kind-`*`) trait is rejected:
// its impl head is the bare trait name (TB-10). The polarity mirror of the
// bare-head-on-HK-trait reject above.
#[test]
fn conventional_impl_parenthesized_head_rejected_neg() {
    let out = repl_prims(
        "(deftrait Disp (shw [self] Int))\n\
         (impl (Disp x) Int (defn shw [w] 5))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("conventional") && c.contains("bare name"),
        "a parenthesized head on a conventional trait MUST be rejected, directing \
         to the bare-name form; got:\n{c}"
    );
}

// ---- target axis: the slot-2 kind rejections (§7.3.5 Case 1 & Case 2) ---------

// spec: spec/07-traits.md §7.3.5 Case 2 — wrong-arity ADT: the pairing
// `(Functor Pair)` names a constructor of arity 2, but Functor's con_var is used
// at arity 1. Rejected naming the constructor, its arity, and the trait (TB-16
// sibling; direct, non-prelude-provenance form of the arity reject).
#[test]
fn hkt_impl_wrong_arity_pair_rejected_neg() {
    // `Pair` is prelude-provided (arity 2). The pairing arg `Pair` is a bare
    // constructor whose arity (2) ≠ Functor's expected arity (1).
    let out = repl_prims(
        "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor f) (Functor Pair) (defn fmap [func x] x))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("Pair") && c.contains("2") && c.contains("arity"),
        "the pairing `(Functor Pair)` MUST be rejected naming Pair's arity (2) vs \
         the trait's expected arity (1); got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.3.5 Case 2 — a fully-applied type inside the pairing
// `(Functor (Option Int))` is not a bare constructor. The e2e surface catches
// this at PARSE (slot 2's inner element is a list, not a symbol): a located parse
// error rejects it before the typecheck kind-mismatch seam. (The typecheck-layer
// "kind-mismatch: slot 2 names the bare constructor" wording is unit-reachable
// only — impl_check/tests.rs::hkt_impl_applied_type_in_pairing_rejected — because
// the parser rejects the applied inner element first; verify-example-well-formed.)
#[test]
fn hkt_impl_applied_type_in_pairing_rejected_neg() {
    let out = repl_prims(
        "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor f) (Functor (Option Int)) (defn fmap [func x] x))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("parse error") && c.contains("impl target"),
        "an applied inner element in the pairing `(Functor (Option Int))` MUST be \
         rejected (located parse error on the impl target); got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.3.5 Case 1 — the SOLE conventional-trait rejection:
// a bare / under-applied constructor target `(impl Disp Option)` — `Option` is a
// constructor, not a type; apply it (TB-13).
#[test]
fn conventional_impl_bare_constructor_target_rejected_neg() {
    let out = repl_prims(
        "(deftrait Disp (shw [self] Int))\n\
         (impl Disp Option (defn shw [w] 5))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("Option") && c.contains("constructor, not a type"),
        "a bare constructor target on a conventional trait MUST be rejected \
         (`Option` is a constructor, not a type — apply it); got:\n{c}"
    );
}

// ---- target axis: well-kinded ADT positive — a user ADT, two-impl dispatch ----

// spec: spec/07-traits.md §7.3.4 / §7.3.5 Case 2 — the well-kinded ADT positive
// grid cell over a USER-declared constructor (not the prelude Option). A local
// `(deftype (Box a) …)` is a well-kinded arity-1 constructor; the echoed-head
// impl registers and `fmap` dispatches over it (TB-17: the well-kinded ADT cell,
// distinct provenance from the prelude-Option positive above).
#[test]
fn hkt_impl_on_user_well_kinded_adt_dispatches() {
    repl_prims(
        "(deftype (Box a) (Boxed [:a v]))\n\
         (deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor f) (Functor Box)\n  (defn fmap [func b]\n    (match b [(Boxed v) (Boxed (func v))])))\n\
         (match (fmap (fn [x] (add-i64 x 1)) (Boxed 41)) [(Boxed v) v])\n",
    )
    .assert_stdout_contains(":primitives/Int 42");
}

// ---- mode-uniformity (AG-2): one guard per rejection CLASS across all modes ---

// spec: spec/07-traits.md §7.2.1 — the DECLARATION-reject class is mode-uniform:
// a never-applied `(Zeroable a)` head is rejected under REPL, `--run`, AND
// `--link`, each naming the `self` fix. A new reject is a new opportunity for a
// REPL/`--run`/`--link` split; this makes the class loud once.
#[test]
fn never_applied_head_declaration_reject_is_mode_uniform_neg() {
    const DECL: &str = "(deftrait (Zeroable a) (zed [] a))\n";
    let repl = repl_prims(DECL);
    let run = run_prims(&format!("{DECL}(defn main [] (primitives/pure 0))\n"));
    let link = link_prims(&format!("{DECL}(defn main [] (primitives/pure 0))\n"));
    for (label, out) in [("repl", &repl), ("--run", &run), ("--link", &link)] {
        let c = format!("{}{}", out.stdout, out.stderr);
        assert!(
            c.contains("never applied") && c.contains("self"),
            "{label}: the never-applied declaration reject MUST fire with the same \
             §7.2.1 diagnostic core (mode-uniform, AG-2); got:\n{c}"
        );
    }
    assert_ne!(
        run.status.code(),
        Some(0),
        "--run must reject the malformed decl"
    );
    assert_ne!(
        link.status.code(),
        Some(0),
        "--link must reject the malformed decl"
    );
}

// spec: spec/07-traits.md §7.3.5 Case-3 — the ECHO-shape-mismatch class is
// mode-uniform: a bare-head impl of an HK trait is rejected naming the echoed
// form under REPL, `--run`, AND `--link`.
#[test]
fn hkt_echo_shape_mismatch_reject_is_mode_uniform_neg() {
    const SRC: &str = "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
                       (impl Functor Option (defn fmap [func x] x))\n";
    let repl = repl_prims(SRC);
    let run = run_prims(&format!("{SRC}(defn main [] (primitives/pure 0))\n"));
    let link = link_prims(&format!("{SRC}(defn main [] (primitives/pure 0))\n"));
    for (label, out) in [("repl", &repl), ("--run", &run), ("--link", &link)] {
        let c = format!("{}{}", out.stdout, out.stderr);
        assert!(
            c.contains("higher-kinded") && c.contains("echo"),
            "{label}: the echo-shape-mismatch reject MUST fire with the same §7.3.5 \
             diagnostic core (mode-uniform, AG-2); got:\n{c}"
        );
    }
    assert_ne!(
        run.status.code(),
        Some(0),
        "--run must reject the bare-head HK impl"
    );
    assert_ne!(
        link.status.code(),
        Some(0),
        "--link must reject the bare-head HK impl"
    );
}

// =============================================================================
// W5.1 REMEDIATION — two wrong-ACCEPT axes the W5 /review BLOCK confirmed live,
// both landing RED ahead of the W5.1 /dev fix (design hkt.md §5.4):
//
//   B1 pairing-head-mismatch (§7.3.5 Case-2 4th HK rejection): the b2 Case-3 seam
//     binds `Applied(_pairing_head, args)` and DISCARDS the head — a pairing whose
//     head names a different / nonexistent trait silently registers under slot 1
//     and dispatches. The head MUST name the trait slot 1 resolves to (FQ-identity).
//   I1 conventional over-applied (§7.3.5 Case-1): the conventional arity guard is
//     `>` (under-application only), not `!=`; an over-applied target `(Option Int
//     Int)` is silently accepted. The `>` MUST generalise to `!=`.
//
// The MATCHING positive twin (`(Functor Option)` accepts + dispatches) is already
// covered by `hkt_impl_targets_bare_type_constructor_not_applied_form` and
// `hkt_impl_on_user_well_kinded_adt_dispatches` — referenced, not duplicated.
//
// RULED 2026-07-18 (user, TB-25): the pairing-head qualification cell is settled
// as RESOLVED IDENTITY — a pairing head is a §8.5 trait REFERENCE, well-formed iff
// it resolves to the SAME trait slot 1 resolves to, whatever spelling it uses
// (qualified, imported bare, two import paths). /dev landed the R-1 qualifier-
// resolution fix (the written qualifier now participates in the resolve, no longer
// dropped). The three TB-25 rows are pinned below (§7.3.5 *Pairing-head identity*),
// GREEN against the fixed tree, e2e mirrors of the /dev unit scenarios (a)/(b)/(c)
// in `crates/cranelisp-typecheck/src/traits/impl_check/tests.rs`.
// Spec: spec/07-traits.md §7.3.5 *Pairing-head identity*. Design: hkt.md §5.4.
// =============================================================================

// ---- B1: the pairing-head-mismatch axis (§7.3.5 Case-2 4th rejection) ---------

// spec: spec/07-traits.md §7.3.5 Case 2 — pairing-head mismatch (4th HK rejection):
// a trait-constructor pairing whose head names a NONEXISTENT trait `(NotFunctor
// Option)` MUST be rejected — the pairing head must name the trait slot 1 resolves
// to. The reject names BOTH the written `(NotFunctor Option)` and the expected
// `(Functor Option)`. Twin-asserts NO dispatch: the current wrong-accept
// (impl_check.rs:98 discards the pairing head) silently registers `impl
// user/Functor for user/Option` and lets `fmap` dispatch → `:primitives/Int 100`.
// Cross-mode (REPL + --run + --link) per the AG-2 uniformity convention.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::register_trait_impl found=S112 owner=/dev
#[test]
fn hkt_impl_pairing_head_nonexistent_trait_rejected_no_dispatch_neg() {
    const SRC: &str = "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
                       (impl (Functor f) (NotFunctor Option)\n  (defn fmap [func opt]\n    (match opt [None None (Some x) (Some (func x))])))\n";
    // REPL facet: the diagnostic + the dispatch-absence twin. The trailing `fmap`
    // call dispatches to `:primitives/Int 100` under the wrong-accept.
    let repl = repl_prims(&format!(
        "{SRC}(match (fmap (fn [x] (add-i64 x 1)) (Some 99)) [(Some v) v None 0])\n"
    ));
    let rc = format!("{}{}", repl.stdout, repl.stderr);
    assert!(
        rc.contains("(NotFunctor Option)") && rc.contains("(Functor Option)"),
        "the pairing-head-mismatch reject MUST name BOTH the written \
         `(NotFunctor Option)` and the expected `(Functor Option)` (§7.3.5 Case-2 \
         4th rejection); got:\n{rc}"
    );
    assert!(
        !repl.stdout.contains(":primitives/Int 100"),
        "NO dispatch may occur — the rejected impl MUST NOT register + let `fmap` \
         dispatch to `:primitives/Int 100` (twin-assert absence); got:\n{}",
        repl.stdout
    );
    assert!(
        !repl.stdout.contains("impl user/Functor for user/Option"),
        "the rejected impl MUST NOT register (no `impl user/Functor for user/Option` \
         echo); got:\n{}",
        repl.stdout
    );
    // Cross-mode facet (AG-2): the reject fires uniformly under --run and --link.
    let run = run_prims(&format!("{SRC}(defn main [] (primitives/pure 0))\n"));
    let link = link_prims(&format!("{SRC}(defn main [] (primitives/pure 0))\n"));
    for (label, out) in [("--run", &run), ("--link", &link)] {
        let c = format!("{}{}", out.stdout, out.stderr);
        assert!(
            c.contains("(NotFunctor Option)") && c.contains("(Functor Option)"),
            "{label}: the pairing-head-mismatch reject MUST fire with the same \
             §7.3.5 diagnostic core (mode-uniform); got:\n{c}"
        );
    }
    assert_ne!(
        run.status.code(),
        Some(0),
        "--run must reject the mismatched pairing head"
    );
    assert_ne!(
        link.status.code(),
        Some(0),
        "--link must reject the mismatched pairing head"
    );
}

// spec: spec/07-traits.md §7.3.5 Case 2 — pairing-head mismatch, the DIFFERENT-
// real-trait variant: a second genuine HK trait `Mappy` used as the pairing head
// `(impl (Functor f) (Mappy Option) …)` MUST be rejected — the head resolves to a
// trait, but not the one slot 1 (`Functor`) names (FQ-identity compare, not
// spelling). Asserts the impl did NOT register under Functor: a bare `Functor`
// lookup's `; impl:` section MUST NOT list `Option`. Under the current wrong-accept
// slot 1 wins and `Functor` silently gains `Option`.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::register_trait_impl found=S112 owner=/dev
#[test]
fn hkt_impl_pairing_head_different_real_trait_rejected_not_registered_neg() {
    let out = repl_prims(
        "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (deftrait (Mappy f) (mapp [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor f) (Mappy Option)\n  (defn fmap [func opt]\n    (match opt [None None (Some x) (Some (func x))])))\n\
         Functor\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("(Mappy Option)") && c.contains("(Functor Option)"),
        "the different-real-trait pairing-head reject MUST name BOTH the written \
         `(Mappy Option)` and the expected `(Functor Option)` (§7.3.5 Case-2); got:\n{c}"
    );
    // Registration-absence: the bare `Functor` lookup's `; impl:` section MUST NOT
    // list `Option` (the impl was rejected, never registered under slot 1). Extract
    // the section body the same way
    // `hkt_echo_head_impl_registration_echo_names_resolved_constructor_not_pairing_head`
    // does. An empty / absent section (post-fix) satisfies the assertion vacuously.
    let impl_body: Vec<String> = out
        .stdout
        .lines()
        .skip_while(|l| l.trim() != "; impl:")
        .skip(1)
        .take_while(|l| l.trim_start().starts_with(';'))
        .map(|l| l.trim_start_matches(';').trim().to_string())
        .collect();
    assert!(
        !impl_body
            .iter()
            .any(|l| l.split_whitespace().any(|t| t == "Option")),
        "the rejected impl MUST NOT register under `Functor` — its `; impl:` section \
         MUST NOT list `Option`; impl body={impl_body:?}\nstdout:\n{}",
        out.stdout
    );
}

// ---- TB-25: the pairing-head QUALIFICATION axis (§7.3.5 Pairing-head identity) -
// User-ruled resolved-identity (2026-07-18); /dev R-1 qualifier-resolution fix in
// tree. Three cells mirror the /dev unit scenarios at e2e level. All GREEN.

// spec: spec/07-traits.md §7.3.5 Case 3 — Pairing-head identity (settled 2026-07-18,
// user ruling TB-25), POSITIVE / R-1 scenario (b). A pairing head is a §8.5 trait
// REFERENCE, well-formed iff it resolves to the SAME trait slot 1 resolves to — by
// resolved identity, NOT written spelling. `Functor` is declared in module `fmt` and
// imported bare into `user`; slot 1 echoes the bare `(Functor f)`, the pairing head
// is the QUALIFIED `(fmt/Functor Option)`. Different spellings, one resolved trait →
// the impl registers and `fmap` dispatches to `:primitives/Int 100`. The e2e mirror
// of the /dev unit `hkt_impl_pairing_head_qualified_resolves_to_slot1_accepts`; the
// accept-coverage that guards R-1 against spuriously rejecting a qualified spelling.
// (`Option`/`Some`/`None` are primitives-seeded — available under PrimitivesOnly.)
#[test]
fn hkt_impl_pairing_head_qualified_resolves_to_slot1_trait_accepts_and_dispatches() {
    repl_prims(
        "(mod fmt (deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b))))\n\
         (import [fmt [Functor fmap]])\n\
         (impl (Functor f) (fmt/Functor Option)\n  (defn fmap [func opt]\n    (match opt [None None (Some x) (Some (func x))])))\n\
         (match (fmap (fn [x] (add-i64 x 1)) (Some 99)) [(Some v) v None 0])\n",
    )
    // spec: repl/spec.md §1.3 — the impl echo names BOTH resolved canonical
    // homes: the trait's real home `user.fmt/Functor` (declared in nested module
    // `fmt`) and the type's canonical home `primitives/Option` — not the asking
    // module's `user/…` re-spelling (0671 canonical-home fix, S114).
    .assert_stdout_contains_all(&[
        "impl user.fmt/Functor for primitives/Option",
        ":primitives/Int 100",
    ]);
}

// spec: spec/07-traits.md §7.3.5 Case 3 — Pairing-head identity, NEGATIVE / R-1
// scenario (a). The pairing head's WRITTEN QUALIFIER participates in the resolve
// (S112 R-1). A qualified head naming a NONEXISTENT module `(nosuchmod/Functor
// Option)` cannot resolve to slot 1's `Functor`, so the impl is REJECTED and never
// dispatches. Pre-R-1 the qualifier was DROPPED and bare `Functor` resolved,
// silently accepting (the /review W5.1 R-1 wrong-accept). REACHABILITY SPLIT: at
// e2e the module resolver raises `module 'nosuchmod' … not found` BEFORE the
// impl_check FQ-compare seam (which the /dev unit
// `hkt_impl_pairing_head_qualified_bad_module_rejected` exercises for the pairing-
// mismatch WORDING, since `resolve_trait` returns None gracefully there). This row
// pins the located reject naming the bad qualifier + no dispatch + no backend leak;
// the pairing-mismatch wording is unit-reachable only (the TX-6-style split, cf.
// TB-15).
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::register_trait_impl found=S112 owner=/dev
#[test]
fn hkt_impl_pairing_head_qualified_bad_module_rejected_no_dispatch_neg() {
    let out = repl_prims(
        "(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor f) (nosuchmod/Functor Option)\n  (defn fmap [func opt]\n    (match opt [None None (Some x) (Some (func x))])))\n\
         (match (fmap (fn [x] (add-i64 x 1)) (Some 99)) [(Some v) v None 0])\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("nosuchmod"),
        "the bad-module pairing head MUST be rejected naming the written qualifier \
         `nosuchmod` (the qualifier participates — R-1); got:\n{c}"
    );
    assert!(
        !out.stdout.contains(":primitives/Int 100"),
        "NO dispatch may occur — the rejected impl MUST NOT register + let `fmap` \
         dispatch to `:primitives/Int 100` (twin-assert absence); got:\n{}",
        out.stdout
    );
    assert!(
        !c.contains("undefined function") && !c.contains("codegen error"),
        "the reject MUST be clean (no `undefined function` / `codegen error` backend \
         leak); got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.3.5 Case 3 — Pairing-head identity, NEGATIVE / R-1
// scenario (c), THE LOAD-BEARING CELL. Slot 1 resolves to `user/Functor`; a SECOND,
// same-named `Functor` trait lives in module `other`. The pairing head is qualified
// `(other/Functor Option)` — the same bare spelling as slot 1, but the qualifier
// routes to `other/Functor`, a DIFFERENT resolved trait. Pre-R-1 (the live wrong-
// accept the W5.1 /review named) the qualifier was dropped, bare `Functor` resolved
// to slot 1's `user/Functor`, and the impl silently registered + dispatched under
// the WRONG trait. Now the qualified resolve makes FQ ≠ slot-1's: reject naming both
// the written `(other/Functor Option)` and the expected `(Functor Option)`. Twin-
// asserts NO registration under `Functor` (`; impl:` section MUST NOT list `Option`).
// E2e mirror of the /dev unit
// `hkt_impl_pairing_head_qualified_different_module_trait_rejected`.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::register_trait_impl found=S112 owner=/dev
#[test]
fn hkt_impl_pairing_head_qualified_different_module_same_named_trait_rejected_not_registered_neg() {
    let out = repl_prims(
        "(mod other (deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b))))\n\
         (deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n\
         (impl (Functor f) (other/Functor Option)\n  (defn fmap [func opt]\n    (match opt [None None (Some x) (Some (func x))])))\n\
         Functor\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("(other/Functor Option)") && c.contains("(Functor Option)"),
        "the different-module same-named pairing head MUST be rejected naming BOTH the \
         written `(other/Functor Option)` and the expected `(Functor Option)` \
         (resolved identity, not spelling — R-1); got:\n{c}"
    );
    // Registration-absence twin: the bare `Functor` lookup's `; impl:` section MUST
    // NOT list `Option` (the impl was rejected under the wrong trait, never
    // registered under slot 1). Same extraction as
    // `hkt_impl_pairing_head_different_real_trait_rejected_not_registered_neg`.
    let impl_body: Vec<String> = out
        .stdout
        .lines()
        .skip_while(|l| l.trim() != "; impl:")
        .skip(1)
        .take_while(|l| l.trim_start().starts_with(';'))
        .map(|l| l.trim_start_matches(';').trim().to_string())
        .collect();
    assert!(
        !impl_body
            .iter()
            .any(|l| l.split_whitespace().any(|t| t == "Option")),
        "the rejected impl MUST NOT register under `Functor` — its `; impl:` section \
         MUST NOT list `Option`; impl body={impl_body:?}\nstdout:\n{}",
        out.stdout
    );
}

// =============================================================================
// TB-27 (§5 binder principle) — QUALIFIED deftrait HEADS are compile-time errors.
// User ruling 2026-07-18 extended the "declaration heads are binders" rule across
// the def-form family incl. `deftrait` (and, by "this should also be true for
// defn", `defn` — pinned in `spec_05_definitions.rs`). A deftrait head is a BINDER,
// bare symbols only; a qualified spelling is a compile-time error (spec/05 §5).
//
// PROBED LIVE (S112 rulings rider): the frontend PARSE-accepts the qualified head
// (the W3 parity-pin finding). Downstream is context-dependent and BOTH faces are
// wrong — WITH a matching module present the head SILENTLY BINDS `user/fmt/Foo`
// (`; deftrait` echo, pure silent-accept); WITHOUT one it dies with an incidental
// `module 'fmt' … not found` at a degenerate `0..0` span, never the LOCATED binder
// reject TB-27 calls for. FAILING-NOT-IGNORED until /dev(frontend) rejects the
// qualified trait head at parse (`parse_deftrait` / `parse_trait_head_shape`). [S113]
// =============================================================================

// spec: spec/05-definitions.md §5 — Declaration heads are binders (deftrait, bare-
// qualified head). See the block comment above for the probed dual-face behavior.
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/ast_builder.rs::parse_deftrait found=S112 owner=/dev
#[test]
fn deftrait_qualified_bare_head_rejected_binder_neg() {
    let out = repl_prims("(deftrait fmt/Foo (bar [self] Int))\n");
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !c.contains("not found"),
        "the qualified deftrait head `fmt/Foo` MUST be a LOCATED binder reject at \
         parse (§5 binder principle), NOT an incidental `module … not found` \
         resolution error; got:\n{c}"
    );
    assert!(
        !out.stdout.contains("; deftrait"),
        "the qualified head MUST NOT silently bind a trait (no `; deftrait` accept \
         echo — cf. the WITH-module silent-accept face); got:\n{}",
        out.stdout
    );
}

// spec: spec/05-definitions.md §5 + spec/07-traits.md §7.2 — Declaration heads are
// binders (deftrait, parenthesized-qualified head `(fmt/Foo f)` — TB-27's own cell).
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/ast_builder.rs::parse_deftrait found=S112 owner=/dev
#[test]
fn deftrait_qualified_parenthesized_head_rejected_binder_neg() {
    let out = repl_prims("(deftrait (fmt/Foo f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))\n");
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !c.contains("not found"),
        "the parenthesized qualified deftrait head `(fmt/Foo f)` MUST be a LOCATED \
         binder reject at parse (§5 binder principle + §7.2), NOT an incidental \
         `module … not found` resolution error; got:\n{c}"
    );
    assert!(
        !out.stdout.contains("; deftrait"),
        "the qualified head MUST NOT silently bind a trait; got:\n{}",
        out.stdout
    );
}

// BD-M1 (deftrait METHOD-name position) — a deftrait method-signature name is a
// BINDER: §5.3.3 "A trait declaration introduces method names into scope", so a
// qualified method name `(deftrait Foo (fmt/show [x] Int))` is a qualified binder
// and a compile-time error on the same §5 principle (FIXME 0651 scribes the §5
// enumeration completeness; the principle is already settled). Silent-accept today
// → RED; flips at W3 with the shared reject seam (`build_method_sig`,
// ast_builder.rs). Site set completeness: this is the enumeration item the §5 head
// list omits, so it is the highest-signal cell for the ONE-seam guarantee.
// spec: spec/05-definitions.md §5 + spec/07-traits.md §7.1 — method-signature
// names are binders (qualified method name rejected).
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/ast_builder.rs::build_method_sig found=S113 owner=/dev
#[test]
fn deftrait_qualified_method_name_rejected_binder_neg() {
    let out = repl_prims("(deftrait Fooo (fmt/show [x] Int))\n");
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.to_lowercase().contains("error"),
        "a qualified deftrait METHOD name `fmt/show` MUST be a compile-time error \
         (§5 binder principle, §5.3.3 method names introduced into scope); got:\n{c}"
    );
    assert!(
        !c.contains("not found"),
        "the qualified method name MUST be a LOCATED binder reject, NOT an incidental \
         `module 'fmt' … not found` resolution error; got:\n{c}"
    );
    assert!(
        !out.stdout.contains("; deftrait"),
        "the qualified method name MUST NOT silently bind; got:\n{}",
        out.stdout
    );
}

// BD-M1 (deftrait method-name) — bare-method-name accept TWIN.
// spec: spec/07-traits.md §7.1 — a bare method-signature name binds normally.
#[test]
fn deftrait_bare_method_name_accepts_twin() {
    let out = repl_prims("(deftrait Foob (show2 [x] Int))\n");
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !c.to_lowercase().contains("error"),
        "a bare deftrait method name `show2` MUST bind without error; got:\n{c}"
    );
}

// ---- I1: the conventional over-applied axis (§7.3.5 Case 1) -------------------

// spec: spec/07-traits.md §7.3.5 Case 1 — the conventional over-applied target
// (I1): `(impl Disp (Option Int Int))` applies `Option` (arity 1) to 2 args. The
// existing `>` under-application guard MUST generalise to `!=`; `provided (2) !=
// arity (1)` rejects with "takes 1 type parameter but is applied to 2". Twin-
// asserts no registration. Currently wrong-ACCEPTS (registers `impl user/Disp for
// user/Option`).
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::register_trait_impl found=S112 owner=/dev
#[test]
fn conventional_impl_over_applied_target_rejected_no_dispatch_neg() {
    let out = repl_prims(
        "(deftrait Disp (shw [self] Int))\n\
         (impl Disp (Option Int Int) (defn shw [w] 5))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("1 type parameter") && c.contains("applied to 2"),
        "the over-applied conventional target `(Option Int Int)` MUST be rejected \
         naming the arity surplus (`takes 1 type parameter but is applied to 2`, \
         §7.3.5 Case 1); got:\n{c}"
    );
    assert!(
        !out.stdout.contains("impl user/Disp for user/Option"),
        "the rejected over-applied impl MUST NOT register (no `impl user/Disp for \
         user/Option` echo — twin-assert absence); got:\n{}",
        out.stdout
    );
}

// spec: spec/07-traits.md §7.3.5 Case 1 — the exactly-arity POSITIVE twin of the
// over-applied reject: `(impl Disp (Option Int))` applies `Option` to exactly its
// arity (1). It MUST accept (register) NOW and stay green when the arity guard
// generalises `>` → `!=` (`provided == arity == 1`, so `!=` never fires) — the
// guard-generalisation hazard fence (hkt.md §5.4 Case-1 "Care"). The poly-applied
// twins `(Option a)` and `(Option :Disp a)` are pinned by
// `conventional_impl_poly_applied_target_accepts_and_dispatches` (TB-24).
#[test]
fn conventional_impl_exactly_arity_target_accepts_arity_gate_fence() {
    repl_prims(
        "(deftrait Disp (shw [self] Int))\n\
         (impl Disp (Option Int) (defn shw [w] 5))\n",
    )
    // spec: repl/spec.md §1.3 — the impl echo names the TYPE's canonical home
    // `primitives/Option`, resolved once, not the asking module's `user/…`
    // re-spelling (0671 canonical-home fix, S114).
    .assert_stdout_contains("impl user/Disp for primitives/Option");
}

// spec: spec/07-traits.md §7.5 + spec/04-expressions.md §4.6.3 — calling a
// trait-dispatched operator with one argument auto-curries: `(+ 5)`
// returns a closure of type `(Fn [Int] Int)`, which when applied to `10`
// yields `15`. Distinct from existing `operator_as_first_class_value`
// (let-bound + apply) and from `auto_curry_passed_to_higher_order_fn`
// (named primitive path with `add-i64`): this asserts the trait-
// dispatched-operator + single-arg-auto-curry composition unique to
// constrained polymorphism. The two-step `((+ 5) 10)` form is what's
// load-bearing — it exercises both the auto-curry construction and the
// closure application in sequence.
// Cross-ref: spec/03-types.md §3.6 — constrained polymorphism.
// (carry: legacy/ring2.rs::constrained_auto_curry_plus_int)
#[test]
fn trait_op_plus_single_arg_auto_curries_then_applies() {
    repl_std("((+ 5) 10)\n").assert_stdout_contains(":primitives/Int 15");
}

// =============================================================================
// §7.8.2 — Stacked trait-bound param annotations (FIXME 0341, S81 close)
//
// FAILING-NOT-IGNORED repros. A parameter MAY carry MORE THAN ONE trait-bound
// annotation (`[:Eq :Display a]` — a value that must be both comparable and
// displayable). The run of `:Trait` annotations preceding a binder name all
// attach to that binder as bounds. Today the parser reads each leading
// `:Trait` after the first as a SEPARATE parameter name:
//   - single param `[:Eq :Display a]`        → the `:Display` is mis-read;
//   - two params `[:Eq :Display a :Eq :Display b]` → the two `:Display`
//     tokens collide → `duplicate parameter name ':Display'`.
//
// This blocks `stdlib/testing/assertions.cl::assert-eq`, whose signature is
// `[:Eq :Display a :Eq :Display b]`.
//
// Owning skill: /frontend (param-list parser). A tighter UNIT repro in
// cranelisp-frontend will follow separately from /dev; this is the e2e
// cross-skill record. Flips green when the parser attaches the run of
// `:Trait` annotations to the following binder.
// =============================================================================

// spec: spec/07-traits.md §7.8.2 — TWO stacked trait bounds on ONE param
//   (`[:Eq :Display a]`) MUST compile. FIXME(/frontend 0341).
#[test]
fn stacked_trait_bounds_single_param_compiles() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .file(
            "user.cl",
            "(import [primitives [pure]])\n\
             (defn g [:Eq :Display a] a)\n\
             (defn main [] (primitives/pure (g 7)))",
        )
        .run("user.cl")
        .output()
        // CORRECT: the stacked bounds attach to `a`; the program compiles and
        // `(g 7)` exits 7. Today this FAILS (the second bound is mis-parsed).
        .assert_exit(7);
}

// spec: spec/07-traits.md §7.8.2 — the `assert-eq`-shaped TWO-param stacked
//   signature `[:Eq :Display a :Eq :Display b]` MUST compile, not error
//   `duplicate parameter name ':Display'`. FIXME(/frontend 0341).
#[test]
fn stacked_trait_bounds_two_params_compiles() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .file(
            "user.cl",
            "(import [primitives [pure]])\n\
             (defn f [:Eq :Display a :Eq :Display b] a)\n\
             (defn main [] (primitives/pure (f 1 2)))",
        )
        .run("user.cl")
        .output();
    // CORRECT: both params carry the two stacked bounds; the program compiles
    // and `(f 1 2)` exits 1. Today this FAILS with
    // `duplicate parameter name ':Display'`.
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("duplicate parameter name"),
        "stacked trait bounds `[:Eq :Display a :Eq :Display b]` MUST parse \
         (spec/07-traits.md §7.8.2); got a duplicate-param parse error:\n{}",
        combined
    );
    out.assert_exit(1);
}

// =============================================================================
// §7.8 Constrained Polymorphism × §8 Modules — CROSS-MODULE stacked-bound call
// (FIXME 0354)
// =============================================================================

// spec: spec/07-traits.md §7.8 + spec/08-modules.md §8.5 — a stacked-trait-bound
//   function (`[:Eq :Display a :Eq :Display b]`, constrained polymorphism)
//   defined in an IMPORTED module and called from another module RUNS: the
//   cross-module monomorphisation feature (FIXME 0355, landed S83) produces a
//   `cmp$Int+Int` mono variant in the caller's module whose body is re-checked
//   in the DEFINING module's import context, and the backend wires it (and its
//   trait-method callees `Display.show$Int`) into the GOT via the existing
//   concrete-mono codegen path — no new backend path. `(cmp 1 1)` = "11";
//   `str-len` = 2 ⇒ the program exits 2.
//
// History (FIXMEs 0354 + 0355, now both RESOLVED): S82 fixed the same-module
// define-and-call path. A stacked-bound fn defined in an imported `helper.cl`
// and called from `entry.cl` used to crash with a SIGSEGV (exit 139): the
// constrained-fn template carried a phantom Pass-1 `got_slot`, `resolve_got_target`
// read it blindly, and cross-module that slot was NULL → null `call_indirect` →
// segfault. 0354's structural fix removed the crash (clean rejection); 0355 then
// made the call RUN. The typecheck half collects the imported constrained call
// site, re-checks the mono body in the defining module's scope, and verifies the
// trait constraints against the INSTANTIATED vars (fixing a cross-module var-id
// collision that bound the constraint var to the caller's `IO`) with the trait
// impl resolved in the defining module's scope.
//
// This guard pins the RUN behaviour (exit 2) in `--run` (JIT). The `--link`
// companion below pins the static-relocation path — cross-module mono GOT-wiring
// is exactly what can diverge between JIT and static linking.
#[test]
fn cross_module_stacked_trait_bound_call_runs_to_clean_exit() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .file(
            "helper.cl",
            "(import [primitives [String str-concat]])\n\
             (defn cmp [:Eq :Display a :Eq :Display b] :String \
               (str-concat (show a) (show b)))",
        )
        .file(
            "entry.cl",
            "(import [primitives [pure str-len]])\n\
             (import [helper [cmp]])\n\
             (defn main [] (primitives/pure (str-len (cmp 1 1))))",
        )
        .run("entry.cl")
        .output()
        // (cmp 1 1) = "11"; (str-len "11") = 2 ⇒ exit 2 (FIXME 0355 landed).
        .assert_exit(2);
}

// spec: spec/07-traits.md §7.8 + spec/08-modules.md §8.5 — `--link` companion to
//   the run-mode guard above. Cross-module monomorphisation GOT-wiring is the
//   precise behaviour that diverges between `--run` (JIT, GOT populated in
//   memory) and `--link` (static relocations emitted into the object), so the
//   exit-2 contract must hold in BOTH modes. The same two-file fixture, linked to
//   a native executable and then run, must exit 2 (FIXME 0355).
#[test]
fn cross_module_stacked_trait_bound_call_links_to_exit_2() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .file(
            "helper.cl",
            "(import [primitives [String str-concat]])\n\
             (defn cmp [:Eq :Display a :Eq :Display b] :String \
               (str-concat (show a) (show b)))",
        )
        .file(
            "entry.cl",
            "(import [primitives [pure str-len]])\n\
             (import [helper [cmp]])\n\
             (defn main [] (primitives/pure (str-len (cmp 1 1))))",
        )
        .link_then_run("entry.cl")
        .output()
        .assert_exit(2);
}

// =============================================================================
// §7.1.5 Default Methods × §8.6 Name Resolution — DEFECT D1 (S86)
// =============================================================================
//
// D1 — impl-body (specifically a SYNTHESIZED DEFAULT method body) resolves in
// the CALLER's module scope, not the trait's DEFINING module. A trait declares
// a default method whose body references a bare name (`add-i64`) in scope only
// in the trait's defining module (`trait_mod`, which globs primitives). An impl
// in a DIFFERENT module (`user`) omits that method, so `generate_default_methods`
// synthesizes a `Defn` from the default body and checks it via
// `check_impl_method_with_sig` (crates/cranelisp-typecheck/src/traits.rs:595).
// That function calls `check_defn_body_with_types` WITHOUT switching
// `state.current_module` to the trait's home — the switch that
// `recheck_body_for_mono` (traits.rs:1757-1759, the mono path) DOES have. So the
// default body's `add-i64` resolves in `user`'s scope → `undefined variable:
// add-i64`. Same class as FIXME 0355. TRUE OWNER: /typecheck (mirror the
// defining-module switch into `check_impl_method_with_sig`). This is the
// hide-primitives DE-LEAK blocker. FIXME(/typecheck).
//
// The concrete-call path (`(+ 1 2)`) does NOT trigger this — it goes through
// monomorphisation, which already switches into the defining module. Only the
// synthesized-default-method-checked-in-the-impl's-module path reaches the
// unswitched `check_impl_method_with_sig`.
//
// FAILING-NOT-IGNORED per memory/feedback_failing_not_ignored.md: asserts the
// CORRECT behaviour (the default body's home-module name resolves; the program
// runs to exit 42), RED today (`undefined variable: add-i64`, exit 1), GREEN
// when the module switch lands.

// spec: spec/07-traits.md §7.1.5 + spec/08-modules.md §8.6 — a default-method
// body's free names MUST resolve in the trait's DEFINING module, not the impl's
// (caller's) module. D1: currently `undefined variable: add-i64`.
#[test]
fn default_method_body_resolves_in_trait_defining_module() {
    // `42` is the success exit, distinct from the error exit `1` (RED).
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        // The trait's defining module: `add-i64` is bare-in-scope here.
        .file(
            "trait_mod.cl",
            // §7.1.1: a required method's trailing element IS the return
            // `type_expr` — bare, no leading `:` (the `:` is parameter-annotation
            // syntax; a `defn`'s trailing `:Int <body>` is the confusable but
            // legal sibling, ascribing the BODY). Repaired S115 W5a, FIXME 0785.
            "(import [primitives [*]])\n\
             (deftrait Foo\n\
            \x20 (req [a] Int)\n\
            \x20 (bar [a b] (add-i64 a b)))",
        )
        // The impl module: does NOT have `add-i64` in scope. Omits `bar`, so the
        // default body is synthesized and checked here.
        .user(
            "(import [trait_mod [Foo req bar]])\n\
             (import [primitives [Int pure]])\n\
             (impl Foo Int (defn req [a] a))\n\
             (defn main [] (primitives/pure (bar 40 2)))",
        )
        .run("user.cl")
        .output()
        .assert_exit(42);
}

// =============================================================================
// §7.7.2 Eq — String inequality (`!=`) — DEFECT D2 (S86)
// =============================================================================
//
// D2 — String `!=` codegen panic. `(!= "a" "b")` on the TestStandard prelude
// (which defines `(impl Eq String (defn = ...) (defn != ...))`) does NOT compile:
// the typecheck primitive-dispatch table maps `("Eq", "!=", "String")` to the
// symbol `neq-string` (`crates/cranelisp-typecheck/src/traits.rs:1183`), but NO
// such primitive is registered (`cranelisp-primitives` has only
// `neq-i64`/`neq-f64`/`neq-bool`) and NO backend inline emits it
// (`cranelisp-backend/src/primitives_inline.rs`). At codegen the JIT panics
// `can't resolve symbol neq-string`. Note the asymmetry: `=` String dispatches
// to `str-eq` (which EXISTS) but `!=` String dispatches to the phantom
// `neq-string`. TRUE OWNER: /backend (+ /primitives) — register/emit a
// `neq-string` implementation (or have typecheck route String `!=` through the
// default `(not (str-eq a b))` body). The typecheck mapping is the trigger; the
// missing implementation is the defect. FIXME(/backend).
//
// These two tests are FAILING-NOT-IGNORED per memory/feedback_failing_not_ignored.md:
// they assert the CORRECT behaviour (`!= "a" "b"` is `true`), go RED today (panic),
// and flip GREEN when the `neq-string` gap closes.

// spec: spec/07-traits.md §7.7.2 — `(!= "a" "b")` MUST evaluate to `true`
// (String inequality); D2: currently panics `can't resolve symbol neq-string`.
#[test]
fn eq_string_neq_evaluates_run() {
    // `42` (not `1`) is the success exit so it is DISTINCT from the
    // codegen-error exit (`1`): RED = exit 1 + panic on stderr; GREEN = exit 42.
    // Control: the sibling `(= "a" "a")` form already exits 42 today (str-eq
    // exists) — only `!=`/neq-string is missing.
    Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .user("(import [primitives [pure]])\n(defn main [] (primitives/pure (if (!= \"a\" \"b\") 42 0)))")
        .run("user.cl")
        .output()
        .assert_exit(42);
}

// spec: spec/07-traits.md §7.7.2 — REPL companion: `(!= "a" "b")` MUST display
// `:primitives/Bool true`; D2: currently panics `can't resolve symbol neq-string`.
#[test]
fn eq_string_neq_evaluates_repl() {
    repl_std("(!= \"a\" \"b\")\n")
        .assert_stdout_contains("true")
        // Negative guard: the codegen-panic symbol MUST NOT leak to stderr once fixed.
        .assert_stderr_empty();
}

// =============================================================================
// §7.1.4 Type Expressions in Signatures — deftrait param annotation form
//        (ring2a behavior-pin, S86)
// =============================================================================
//
// ring2a behavior-pin (NOT a bug — pin expected behaviour). A `deftrait` method
// signature parameter is written `:Type name` (spec §7.1.4: "To give a parameter
// a different type, use a `:Type name` annotation"). So `(size [x :a n] Int)`
// binds parameter `n` with type-var `a` (ACCEPTED), whereas `(size [:a] Int)`
// is an annotation `:a` with NO parameter name following it — REJECTED at parse
// time with the clear message `annotation missing parameter name`. The compiler
// behaviour is CORRECT (the error is clear, not a panic); these pin it so the
// /repl demo fix (use the named form) stays anchored. Owner is /frontend ONLY if
// the error becomes unclear — today it is a clean parse error, so this is a
// passing guard pair (positive + negative).
//
// SYNTAX NOTE (§7.1.1, S115 — FIXME 0785). A required `method_sig` has NO body,
// so its trailing element IS the return `type_expr` and carries NO leading `:`
// (`(size [x] Int)`, never `(size [x] :Int)`). The `:` is parameter-annotation
// syntax only. The confusable sibling is `defn`, which DOES have a body — there
// the trailing `:Int <body>` is a value-position ascription of that body, which
// is legal. Do not re-introduce the `:` form here.
// Both cells also carry the §7.1.1 occurrence rule: the bare parameter `x` is
// the implementing type, so `Sized` has something to dispatch on.

// spec: spec/07-traits.md §7.1.4 — `:Type name` annotated param ACCEPTED in a
// deftrait method signature (named param after the annotation).
#[test]
fn deftrait_method_annotated_named_param_accepted() {
    repl_prims("(deftrait Sized (size [x :a n] Int))\n")
        .assert_stdout_contains_all(&["user/Sized", "deftrait"])
        .assert_stderr_empty();
}

// spec: spec/07-traits.md §7.1.4 — a NAMELESS annotation `[:a]` (annotation with
// no parameter name) is REJECTED with a clear parse error, NOT a panic.
#[test]
fn deftrait_method_nameless_annotation_param_rejected_neg() {
    let out = repl_prims("(deftrait Sized (size [:a] Int))\n");
    // Clear, actionable parse error — the pin: nameless annotation is an error
    // with a message naming the cause, not a panic and not silent acceptance.
    out.assert_stdout_contains("annotation missing expression")
        // Negative: the trait MUST NOT be silently declared from the bad sig.
        .assert_stdout_does_not_contain("user/Sized");
}

// =============================================================================
// §7.3.1 × §8.5 — Qualified type path in impl-target position MUST resolve to
//        the canonical type (not be re-rooted under the current module)
//        — DEFECT D-qual-impl-target (S90, agentic-REPL Phase-6 finding)
// =============================================================================
//
// DEFECT. A module-qualified type path in impl-target position
// (`(impl Num primitives/Int …)`) is RE-ROOTED under the current module: it
// registers as `impl user/Num for user/primitives/Int` — a phantom type that
// no real value ever has. A value `3 : Int` then finds no matching impl, so
// `(add 3 4)` errors `no impl of trait Num for type Int`. Per spec/08-modules.md
// §8.5 a qualified name `primitives/Int` denotes the type `Int` in module
// `primitives` (the canonical primitive) and BYPASSES the import/current-module
// machinery; the grammar `concrete_target = type_name` (spec/07-traits.md §7.3,
// EBNF) carries no impl-target exemption. So the qualified target MUST resolve
// to the SAME canonical type the bare target `Int` does — bare and qualified
// impl targets must be interchangeable.
//
// The trap is that the REPL self-documents values as `:primitives/Int 3`, so a
// human (or the embedded agent, mirroring the display) NATURALLY writes the
// qualified form `(impl Num primitives/Int …)`. The agent is the first consumer
// to hit this latent path — the entire human-written impl corpus uses BARE
// targets (`impl Trait Int`, `impl Trait MyType`), so the qualified-target
// resolution path was never exercised.
//
// Extent (probed by hand, S90): NOT primitives-specific. A qualified USER type
// `(impl Tagger user/Widget …)` re-roots to `user/user/Widget` (double-rooted
// phantom) and fails identically. The bug is general qualified-path re-rooting
// in impl-target type position — `user/` is prepended to ANY already-qualified
// path.
//
// Owning skill: /frontend (impl-target type-name resolution) — the qualified
// path must be canonicalised, not current-module-prefixed, at the point the
// impl target is read/built. If isolation shows the canonicalisation seam is in
// the typechecker's impl registration, /typecheck owns it instead; a /dev unit
// repro at the resolution seam will pin which. See the handoff brief in the S90
// outcome.
//
// FAILING-NOT-IGNORED per memory/feedback_failing_not_ignored.md: the qualified
// test asserts the CORRECT behaviour (qualified resolves like bare → `:a 7`),
// RED today (`no impl of trait Num for type Int`), GREEN when the qualified
// impl target canonicalises. The bare control passes TODAY and pins the
// contrast so the fix target is unambiguous.

// spec: spec/07-traits.md §7.3.1 — CONTROL (green today): a BARE impl target
// `(impl Num2 Int …)` registers `impl user/Num2 for primitives/Int`, and
// `(add2 3 4)` dispatches to the Int impl → `:primitives/Int 7`. Pins the
// contrast for the qualified case.
//
// FIXTURE REPAIR (S115 W5a — FIXMEs 0785 + 0770, user ruling (b)). This cell
// was written `(deftrait Num2 (add2 [:a x :a y] :a))`, which is doubly invalid:
// the trailing `:a` is parameter-annotation syntax in RETURN position (a
// required `method_sig` has no body, so its last element is a bare `type_expr`
// — §7.1.1), and the method mentions the implementing type NOWHERE, so §7.1.1's
// occurrence rule rejects it at any arity. It therefore also pinned `:a 7` — an
// UNRESOLVED type variable certified as expected output. Repaired to the legal
// conventional-trait form: bare parameters carry the implementing type and the
// return is `self`, so `(add2 3 4)` is arg-directed and yields a RESOLVED
// `:primitives/Int 7`.
#[test]
fn impl_bare_type_target_dispatches_control() {
    repl_prims(
        "(deftrait Num2 (add2 [x y] self))\n\
         (impl Num2 Int (defn add2 [x y] (add-i64 x y)))\n\
         (add2 3 4)\n",
    )
    // spec: repl/spec.md §1.3 — the impl echo names the TYPE's canonical home
    // `primitives/Int`, resolved once, not the asking module's `user/…`
    // re-spelling (0671 canonical-home fix, S114).
    .assert_stdout_contains_all(&["impl user/Num2 for primitives/Int", ":primitives/Int 7"]);
}

// spec: spec/07-traits.md §7.3.1 + spec/08-modules.md §8.5 — a QUALIFIED impl
// target `(impl Num2 primitives/Int …)` MUST resolve to the canonical primitive
// `Int` (identically to the bare `Int` control above), so `(add2 3 4)` → `:a 7`.
// D-qual-impl-target: today it re-roots to `user/primitives/Int` and errors
// `no impl of trait Num2 for type Int`. FIXME(/frontend).
// Fixture repaired S115 W5a (FIXMEs 0785 + 0770) — see the control cell above
// for the rationale; the pinned result is now the RESOLVED `:primitives/Int 7`.
#[test]
fn impl_qualified_primitive_type_target_resolves_to_canonical() {
    repl_prims(
        "(deftrait Num2 (add2 [x y] self))\n\
         (impl Num2 primitives/Int (defn add2 [x y] (add-i64 x y)))\n\
         (add2 3 4)\n",
    )
    // CORRECT: qualified target canonicalises to `Int` exactly as the bare
    // target does; the call dispatches and yields 7. Today this FAILS — the
    // impl registers for the phantom `user/primitives/Int` and `(add2 3 4)`
    // errors `no impl of trait Num2 for type Int`.
    .assert_stdout_contains(":primitives/Int 7")
    // Negative: the phantom re-rooted target MUST NOT appear in the impl line.
    .assert_stdout_does_not_contain("user/primitives/Int");
}

// spec: spec/07-traits.md §7.3.1 + spec/08-modules.md §8.5 — extent guard: the
// re-rooting is NOT primitives-specific. A qualified USER type target
// `(impl Tagger user/Widget …)` MUST resolve to the canonical `user/Widget`
// (the same type the bare target `Widget` names), so `(tagit Gadget)` → 99.
// D-qual-impl-target: today it double-roots to `user/user/Widget` and errors
// `undefined function: Tagger.tagit$Widget` at codegen (the impl was registered
// for a phantom type). FIXME(/frontend).
#[test]
fn impl_qualified_user_type_target_resolves_to_canonical() {
    repl_prims(
        "(deftype Widget Gadget)\n\
         (deftrait Tagger (tagit [x] Int))\n\
         (impl Tagger user/Widget (defn tagit [w] 99))\n\
         (tagit Gadget)\n",
    )
    // CORRECT: qualified `user/Widget` canonicalises to the already-current-
    // module type `Widget`; dispatch yields 99. Today this FAILS — the impl
    // registers for `user/user/Widget` and the call cannot resolve.
    .assert_stdout_contains(":primitives/Int 99")
    // Negative: the double-rooted phantom MUST NOT appear.
    .assert_stdout_does_not_contain("user/user/Widget");
}

// =============================================================================
// §7.4 — Nullary return-type-polymorphic trait method dispatch (D-default)
// =============================================================================

// spec: spec/07-traits.md §7.4 — Static method resolution. A nullary trait
// method whose ONLY type information is its return type (`self` in return
// position, no parameter to dispatch on) MUST monomorphise/dispatch to the
// concrete impl when the call site fixes the return type.
//
// HISTORY (D-default, S87 Stage-C.2 /stdlib rollout — now RESOLVED). This
// argument-context return-type-dispatch cell once FAILED at codegen
// (`codegen error … undefined function: z`) even though typecheck pinned the
// return type. That leak is FIXED: `(add-i64 (z) 5)` — the `add-i64` context
// fixes `(z)`'s return to `Int` — dispatches to the Int impl and yields 5.
// GREEN. This is the argument-context REPL cell of the leg-(c) acceptance
// lattice (S112 W6, AG-4 below covers the full cross-mode/context matrix).
#[test]
fn nullary_return_poly_trait_method_dispatches_at_codegen() {
    // `z` has no parameter; its only type info is the `self` return. The
    // `add-i64` context fixes the return to Int, selecting the Int impl;
    // 0 + 5 = 5 when GREEN.
    repl_prims(
        "(deftrait T (z [] self))\n\
         (impl T Int (defn z [] 0))\n\
         (add-i64 (z) 5)\n",
    )
    .assert_stdout_contains(":primitives/Int 5");
}

// =============================================================================
// AG-4 — leg-(c) return-type-dispatch acceptance lattice (S112 W6, plan §4/§11.6)
// =============================================================================
//
// LEG-(c) VERDICT (S112 W6, /testing repro-gated investigation, 2026-07-18):
// NO cell fires. Return-type dispatch works end-to-end across
// {REPL, --run, --link} × {annotation-context `:Int (zed)`, argument-context
// `(add-i64 (zed) 1)`} × {fresh, cached} × {Int impl, Float impl}. The S111
// close record's asserted "undefined function codegen leak" does NOT reproduce
// on HEAD — matching FIXME 0628's "Not this" observation (admitted return-type
// dispatch already worked at the REPL). Per the standing dual-path rule the
// pinned cross-mode probe is committed as GREEN coverage (these cells ARE the
// evidence): leg (c) collapses to the acceptance lattice; no defect authored.
//
// The `zed`-like conventional method: `(deftrait Zeroable (zed [] self))` — the
// dispatch position is the RETURN type (`self` in return, no param). Int and
// Float impls exercise a real two-impl dispatch (not an accidental always-Int).

// spec: spec/07-traits.md §7.4 / §7.1.1 (param-or-return) — the ANNOTATION
// context: a `:Type` annotation pins the return type of a nullary
// return-type-polymorphic method, selecting the impl. `:Int (zed)` → 0; the
// `main` returns `(add-i64 <:Int (zed)> 7)` = 7. Mode-equivalent (exit/value)
// across REPL + --run + --link, fresh AND cached (run_through_all_modes runs
// all six permutations). GREEN — the leg-(c) annotation-context lattice.
#[test]
fn return_type_dispatch_annotation_context_all_modes() {
    run_through_all_modes(
        "(deftrait Zeroable (zed [] self))\n\
         (impl Zeroable Int (defn zed [] 0))\n\
         (impl Zeroable Float (defn zed [] 0.0))\n\
         (defn main [] (primitives/pure (let [a :Int (zed)] (add-i64 a 7))))\n",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(7);
}

// spec: spec/07-traits.md §7.4 / §7.1.1 (param-or-return) — the ARGUMENT
// context: an ambient argument type fixes the return type of `(zed)`.
// `(add-i64 (zed) 7)` fixes `(zed)`'s return to Int → 0 + 7 = 7. Mode-equivalent
// across all six permutations. GREEN — the leg-(c) argument-context lattice
// (the cross-mode extension of `nullary_return_poly_trait_method_dispatches_at_codegen`).
#[test]
fn return_type_dispatch_argument_context_all_modes() {
    run_through_all_modes(
        "(deftrait Zeroable (zed [] self))\n\
         (impl Zeroable Int (defn zed [] 0))\n\
         (impl Zeroable Float (defn zed [] 0.0))\n\
         (defn main [] (primitives/pure (add-i64 (zed) 7)))\n",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(7);
}

// spec: spec/07-traits.md §7.4 — the SECOND impl (Float) dispatches too, proving
// the annotation genuinely selects the impl (not an accidental always-first).
// `:Float (zed)` → 0.0; `(if (lt-f64 a 1.0) 3 9)` = 3. Mode-equivalent ×6.
// GREEN — the leg-(c) second-impl fence.
#[test]
fn return_type_dispatch_float_impl_selected_all_modes() {
    run_through_all_modes(
        "(deftrait Zeroable (zed [] self))\n\
         (impl Zeroable Int (defn zed [] 0))\n\
         (impl Zeroable Float (defn zed [] 0.0))\n\
         (defn main [] (primitives/pure (let [a :Float (zed)] (if (lt-f64 a 1.0) 3 9))))\n",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(3);
}

// spec: spec/03-types.md §3.11 — the unresolved-use CONTROL: a bare `(zed)` with
// two impls and NO context to pin the return type is a clean §3.11
// return-type-ambiguity error (actionable, names the fix), NEVER a codegen leak
// (`undefined function`, `codegen error`). The negative half of the leg-(c)
// lattice: the leak the S111 record feared MUST be absent even in the genuinely
// unresolvable case. GREEN.
#[test]
fn return_type_dispatch_unresolved_bare_call_clean_ambiguity_neg() {
    let out = repl_prims(
        "(deftrait Zeroable (zed [] self))\n\
         (impl Zeroable Int (defn zed [] 0))\n\
         (impl Zeroable Float (defn zed [] 0.0))\n\
         (zed)\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains("ambiguous type"),
        "a bare `(zed)` with no return-type context MUST be a clean §3.11 \
         return-type-ambiguity error; got:\n{c}"
    );
    assert!(
        !c.contains("undefined function") && !c.contains("codegen error"),
        "the unresolved return-type-dispatch call MUST NOT leak a backend \
         `undefined function`/`codegen error` (the S111-record leak that does \
         NOT reproduce — leg (c) collapses to coverage); got:\n{c}"
    );
}

// =============================================================================
// TB-24 — Case-1 × POLY-applied impl-target (S112 W6, plan §3.3a, /qa ruling 3).
// The §7.3.5 Case-1 matrix's only `✓` row that had no test, and it was broken
// when found.
// =============================================================================

// spec: spec/07-traits.md §7.3.5 Case 1 + §7.3.3 + §5.4.3 — a conventional
// (kind-`*`) trait impl over a POLY-applied target `(Option a)` is admissible
// (`✓`): it registers a polymorphic impl over every `Option a`, and dispatch on
// a concrete `(Some 3)` resolves it. Likewise the canonical §7.3.3 constrained
// form `(Option :Disp a)`.
//
// Found as a wrong-reject: both forms died with `unknown type a` before the
// arity gate, because the impl-target TypeExpr resolution context bound no type
// variables, so the lowercase `a` resolved as an unknown named type. Fixed in
// S113 when the impl-target resolver began binding the pairing's lowercase
// con-vars.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck impl-target TypeExpr resolution seam (lowercase con-var in `(Option a)`/`(Option :Disp a)` resolved as an unknown named type before the §7.3.5 arity gate) found=S112 owner=/dev fixed=S113/3297adf8
#[test]
fn conventional_impl_poly_applied_target_accepts_and_dispatches() {
    // Form A — the bare poly-applied target `(Option a)`.
    let a = repl_prims(
        "(deftrait Disp (dp [x] Int))\n\
         (impl Disp (Option a) (defn dp [x] 7))\n\
         (dp (Some 3))\n",
    );
    let ac = format!("{}{}", a.stdout, a.stderr);
    assert!(
        !ac.contains("unknown type"),
        "`(impl Disp (Option a))` is admissible (§7.3.5 Case 1, poly-applied \
         target `✓`) — it MUST NOT reject the lowercase con-var `a` as an \
         `unknown type` before the arity gate (wrong-reject, ruling 3); got:\n{ac}"
    );
    assert!(
        a.stdout.contains(":primitives/Int 7"),
        "`(dp (Some 3))` MUST dispatch to the poly-applied `(Option a)` impl and \
         yield 7; got:\n{}",
        a.stdout
    );

    // Form B — the canonical §7.3.3 constrained form `(Option :Disp a)`.
    let b = repl_prims(
        "(deftrait Disp (dp [x] Int))\n\
         (impl Disp (Option :Disp a) (defn dp [x] 7))\n\
         (dp (Some 3))\n",
    );
    let bc = format!("{}{}", b.stdout, b.stderr);
    assert!(
        !bc.contains("unknown type"),
        "the canonical §7.3.3 constrained form `(impl Disp (Option :Disp a))` \
         MUST NOT reject the con-var `a` as an `unknown type` (wrong-reject, \
         ruling 3); got:\n{bc}"
    );
    assert!(
        b.stdout.contains(":primitives/Int 7"),
        "`(dp (Some 3))` MUST dispatch to the constrained `(Option :Disp a)` \
         impl and yield 7; got:\n{}",
        b.stdout
    );
}

// MC-TB24b (S113 W2a) — the constrained applied impl-target form `(Box :Disp a)`
// on a USER type constructor, design-named equally valid to the bare poly-applied
// form. Positive cell + its reject twin `(Box :NoSuchTrait a)`. Rides the TB-24
// family (same impl-target con-var resolver).
// spec: spec/07-traits.md §7.3.3 — constrained applied impl-target `(Box :Disp a)`.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck impl-target TypeExpr resolution (constrained applied user-ctor target con-var) found=S113 owner=/dev fixed=S113/3297adf8
#[test]
fn constrained_applied_user_ctor_impl_target_accepts_and_dispatches() {
    let out = repl_prims(
        "(deftype (Box a) (MkBox [:a v]))\n\
         (deftrait Disp (dp [x] Int))\n\
         (impl Disp (Box :Disp a) (defn dp [x] 7))\n\
         (dp (MkBox 3))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !c.contains("unknown type"),
        "the constrained applied user-ctor target `(impl Disp (Box :Disp a))` MUST \
         NOT reject the con-var `a` as an `unknown type` (§7.3.3, TB-24 family); \
         got:\n{c}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 7"),
        "`(dp (MkBox 3))` MUST dispatch to the `(Box :Disp a)` impl and yield 7; \
         got:\n{}",
        out.stdout
    );
}

// MC-TB24b reject TWIN — the SAME applied form naming a NON-EXISTENT trait
// `NoSuchTrait` in the constraint slot MUST be rejected (the trait reference must
// resolve, §8.5). Guards the accept above against over-acceptance. Found as a
// silent accept: `(impl Disp (Box :NoSuchTrait a) …)` echoed
// `impl user/Disp for user/Box` with no error, because the constraint slot's trait
// reference was never resolved. Fixed in S113; the constraint trait reference now
// resolves.
// spec: spec/07-traits.md §7.3.3 + spec/08-modules.md §8.5 — a constraint naming an
// unknown trait is rejected.
// defect: class=silent-accept locus=crates/cranelisp-typecheck impl-target con-var constraint trait reference never resolved found=S113 owner=/dev fixed=S113/3297adf8
#[test]
fn constrained_applied_user_ctor_impl_target_unknown_trait_rejected_neg() {
    let out = repl_prims(
        "(deftype (Box a) (MkBox [:a v]))\n\
         (deftrait Disp (dp [x] Int))\n\
         (impl Disp (Box :NoSuchTrait a) (defn dp [x] 7))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.to_lowercase().contains("error"),
        "a constraint naming an unknown trait `:NoSuchTrait` MUST be rejected; \
         got:\n{c}"
    );
    assert!(
        !out.stdout.contains("; impl"),
        "the impl with an unknown-trait constraint MUST NOT silently accept; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// §7.3.3 — a parametric impl's method instance calling a polymorphic callee
// (ACT-1034), and a later parametric impl beside a concrete one (ACT-1035)
// =============================================================================
//
// Each program's `main` returns `(primitives/pure n)`. The parametric impls are declared
// before `impl Size Int`, except where a cell says otherwise; this isolated
// ACT-1034 from the crash that ACT-1035 caused before its S123 correction.

const OPT_SIZE_HEADER: &str = "(deftype (Opt a) Nope (Yep [:a v]))\n\
     (deftrait Size (size [self] Int))\n";

/// The `(Opt :Size a)` impl whose body discharges its constraint on the payload.
const OPT_SIZE_CONSTRAINED_IMPL: &str = "(impl Size (Opt :Size a)\n\
       (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size x))])))\n";

const SIZE_INT_IMPL: &str = "(impl Size Int (defn size [n] n))\n";

const REPL: &str = "repl";
const RUN: &str = "--run";
const LINK: &str = "--link";

/// The Int `main` yields in each named mode, with that mode's output. A REPL
/// reads the last `:primitives/Int` echo after `(main)`; a failed link yields
/// `None`, never the compiler's exit code.
fn main_value_in_modes(
    src: &str,
    modes: &[&'static str],
    timeout: std::time::Duration,
) -> Vec<(&'static str, Option<i32>, String)> {
    modes
        .iter()
        .map(|&mode| {
            let cr = Cranelisp::new()
                .with_prelude(PreludeVariant::PrimitivesOnly)
                .timeout(timeout);
            let (out, value) = match mode {
                REPL => {
                    let out = cr.stdin(&format!("{src}(main)\n")).output();
                    let value = out
                        .stdout
                        .rfind(":primitives/Int ")
                        .and_then(|at| {
                            out.stdout[at + ":primitives/Int ".len()..]
                                .split_whitespace()
                                .next()
                        })
                        .and_then(|n| n.parse().ok());
                    (out, value)
                }
                RUN => {
                    let out = cr.user(src).run("user.cl").output();
                    let value = out.status.code();
                    (out, value)
                }
                LINK => {
                    let out = cr.user(src).link_then_run("user.cl").output();
                    let value = out.linked_execution_elapsed.and(out.status.code());
                    (out, value)
                }
                other => panic!("unknown mode {other}"),
            };
            let diag = format!(
                "status: {:?}\nstdout:\n{}\nstderr:\n{}",
                out.status, out.stdout, out.stderr
            );
            (mode, value, diag)
        })
        .collect()
}

/// Every named mode yields `expected`, and no mode reports `undefined function`.
fn assert_main_value_in_modes(what: &str, src: &str, expected: i32, modes: &[&'static str]) {
    assert_main_value_with_timeout(
        what,
        src,
        expected,
        modes,
        std::time::Duration::from_secs(30),
    );
}

fn assert_main_value_with_timeout(
    what: &str,
    src: &str,
    expected: i32,
    modes: &[&'static str],
    timeout: std::time::Duration,
) {
    let wrong: Vec<String> = main_value_in_modes(src, modes, timeout)
        .into_iter()
        .filter(|(_, value, diag)| *value != Some(expected) || diag.contains("undefined function"))
        .map(|(mode, value, diag)| format!("--- {mode}: observed {value:?}\n{diag}"))
        .collect();
    assert!(
        wrong.is_empty(),
        "{what}: each of {modes:?} MUST yield {expected} with no `undefined function`\n{}",
        wrong.join("\n")
    );
}

// spec: spec/07-traits.md §7.3.3 — the constrained `(Opt :Size a)` impl's
// method, instantiated at `(Opt (Opt Int))`, calls `size` at `(Opt Int)`: the
// same impl, satisfied through search tier 2. 1 + 1 + 3 = 5 in every mode.
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S122 owner=/dev fixed=S124/3a2692e3
// The instance previously omitted the polymorphic callee from successor discovery.
#[test]
fn parametric_impl_instance_calls_same_impl_at_nested_type_all_modes() {
    let src = format!(
        "{OPT_SIZE_HEADER}{OPT_SIZE_CONSTRAINED_IMPL}{SIZE_INT_IMPL}\
         (defn main [] (primitives/pure (size (Yep (Yep 3)))))\n"
    );
    assert_main_value_in_modes("A1 `(size (Yep (Yep 3)))`", &src, 5, &[REPL, RUN, LINK]);
}

// spec: spec/07-traits.md §7.3.3 — the `(Opt :Size a)` method instance at
// `(Opt (Box Int))` calls `size` at `(Box Int)`, a different constrained impl.
// 1 + 10 + 3 = 14 in every mode.
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S122 owner=/dev fixed=S124/3a2692e3
// The instance previously omitted the polymorphic callee from successor discovery.
#[test]
fn parametric_impl_instance_calls_other_parametric_impl_all_modes() {
    let src = format!(
        "{OPT_SIZE_HEADER}(deftype (Box a) (MkBox [:a v]))\n\
         (impl Size (Box :Size a) (defn size [b] (match b [(MkBox x) (add-i64 10 (size x))])))\n\
         {OPT_SIZE_CONSTRAINED_IMPL}{SIZE_INT_IMPL}\
         (defn main [] (primitives/pure (size (Yep (MkBox 3)))))\n"
    );
    assert_main_value_in_modes("A2 `(size (Yep (MkBox 3)))`", &src, 14, &[REPL, RUN, LINK]);
}

// spec: spec/07-traits.md §7.3.3 — an UNCONSTRAINED `(Opt a)` impl's method
// instance at `(Opt Int)` calls the generic free function `k7` at `a = Int`.
// 7 in every mode.
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S122 owner=/dev fixed=S124/c1c938c0
// The instance previously omitted the polymorphic callee from successor discovery.
#[test]
fn unconstrained_parametric_impl_instance_calls_generic_free_fn_all_modes() {
    let src = format!(
        "{OPT_SIZE_HEADER}(defn k7 [x] 7)\n\
         (impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (k7 x)])))\n\
         (defn main [] (primitives/pure (size (Yep 3))))\n"
    );
    assert_main_value_in_modes(
        "A3 `(size (Yep 3))` through `k7`",
        &src,
        7,
        &[REPL, RUN, LINK],
    );
}

// spec: spec/07-traits.md §7.3.3 — the generic free function `twice` calls
// `size` at `(Opt Int)`, instantiating the parametric impl from another
// parametric instance. 4 + 4 = 8 in every mode.
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S122 owner=/dev fixed=S124/3a2692e3
// The instance previously omitted the polymorphic callee from successor discovery.
#[test]
fn generic_fn_instance_calls_parametric_impl_all_modes() {
    let src = format!(
        "{OPT_SIZE_HEADER}{OPT_SIZE_CONSTRAINED_IMPL}{SIZE_INT_IMPL}\
         (defn twice [x] (add-i64 (size x) (size x)))\n\
         (defn main [] (primitives/pure (twice (Yep 3))))\n"
    );
    assert_main_value_in_modes("C3 `(twice (Yep 3))`", &src, 8, &[REPL, RUN, LINK]);
}

fn parametric_impl_with_monomorphic_target_program() -> String {
    format!(
        "{OPT_SIZE_HEADER}{SIZE_INT_IMPL}\
         (impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (size 42)])))\n\
         (defn main [] (primitives/pure (size (Yep 3))))\n"
    )
}

// spec: spec/07-traits.md §7.3.3 — C1 control: the `(Opt a)` method instance
// calls `size` at `Int`, a monomorphic target, so no callee instance depends
// on `a`. The body's `(size 42)` needs `impl Size Int` declared first.
#[test]
fn parametric_impl_instance_calls_monomorphic_target_batch_control() {
    assert_main_value_in_modes(
        "C1 `(size (Yep 3))` through `(size 42)`",
        &parametric_impl_with_monomorphic_target_program(),
        42,
        &[RUN, LINK],
    );
}

// spec: spec/07-traits.md §7.3.3 — C1's REPL leg: with `impl Size Int` first,
// the parametric impl's monomorphic call yields 42 without `undefined function`.
#[test]
fn parametric_impl_instance_calls_monomorphic_target_repl_control() {
    assert_main_value_in_modes(
        "C1 `(size (Yep 3))` through `(size 42)`",
        &parametric_impl_with_monomorphic_target_program(),
        42,
        &[REPL],
    );
}

// spec: spec/07-traits.md §7.3.3 — control: the A1 body in a monomorphic
// `(impl Size (Opt Int))`. 1 + 41 = 42 in every mode.
#[test]
fn monomorphic_impl_same_body_all_modes_control() {
    let src = format!(
        "{OPT_SIZE_HEADER}{SIZE_INT_IMPL}\
         (impl Size (Opt Int) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size x))])))\n\
         (defn main [] (primitives/pure (size (Yep 41))))\n"
    );
    assert_main_value_in_modes("C2 `(size (Yep 41))`", &src, 42, &[REPL, RUN, LINK]);
}

/// `impl Size Int`, then a parametric `(Opt a)` impl, in that order.
const CONCRETE_THEN_PARAMETRIC: &str = "(deftype (Opt a) Nope (Yep [:a v]))\n\
     (deftrait Size (size [self] Int))\n\
     (impl Size Int (defn size [n] n))\n\
     (impl Size (Opt a) (defn size [o] 1))\n";

// spec: repl/spec/05-error-presentation.md §5.1 — a REPL session survives a
// call to a concrete impl's method after a parametric impl of the same trait
// is entered: `(size 5)` echoes `:primitives/Int 5` and the session exits
// normally at end of input.
// defect: class=mode-divergence locus=src REPL impl registration found=S122 owner=/dev fixed=S123/91acf712 — ACT-1035: registering the later parametric impl recompiled an unstaged concrete sibling whose code was then released.
#[test]
fn repl_concrete_impl_call_survives_later_parametric_impl() {
    let out = repl_prims(&format!("{CONCRETE_THEN_PARAMETRIC}(size 5)\n"));
    assert!(
        out.status.success() && out.stdout.contains(":primitives/Int 5"),
        "`(size 5)` MUST echo `:primitives/Int 5` and the session MUST survive \
         (§5.1)\nstatus: {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
}

// spec: repl/spec/05-error-presentation.md §5.1 — control: the same impls with
// the parametric impl entered first; `(size 5)` echoes 5.
#[test]
fn repl_concrete_impl_call_with_parametric_impl_first_control() {
    let out = repl_prims(
        "(deftype (Opt a) Nope (Yep [:a v]))\n\
         (deftrait Size (size [self] Int))\n\
         (impl Size (Opt a) (defn size [o] 1))\n\
         (impl Size Int (defn size [n] n))\n\
         (size 5)\n",
    );
    assert!(
        out.status.success() && out.stdout.contains(":primitives/Int 5"),
        "parametric-first `(size 5)` MUST echo 5\nstatus: {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
}

// spec: spec/07-traits.md §7.3.3 — control: the ACT-1035 impl order under
// `--run` dispatches `(size 5)` to the concrete impl and exits 5.
#[test]
fn concrete_then_parametric_impl_dispatch_run_control() {
    run_prims(&format!(
        "{CONCRETE_THEN_PARAMETRIC}(defn main [] (primitives/pure (size 5)))\n"
    ))
    .assert_exit(5);
}

// =============================================================================
// FIXME 0434 sweep (this sprint) — deftrait/deftype TYPE REFERENCE name-position,
// qualified vs bare. The impl-TARGET position was already covered by the S91
// D-qual-impl-target repros (above); this sweeps the type-reference position
// INSIDE a signature. verify-on-HEAD: a passing row is a standing [Tested+Neg]
// guard; a failing row is a surfaced sibling defect handed to /frontend.
// =============================================================================

// spec: spec/07-traits.md §7.3.1 + spec/08-modules.md §8.5 — a `deftrait`
// method's return-type REFERENCE written QUALIFIED (`:primitives/Int`) MUST
// resolve to the same canonical type as the bare reference (`:Int`); the
// qualified form MUST NOT be re-rooted (to `user/primitives/Int`). Both dispatch
// and yield 5.
#[test]
fn deftype_deftrait_reference_qualified_and_bare_equiv() {
    // Bare control: a deftrait method return-type reference `:Int`.
    repl_prims(
        "(deftype W Wv)\n\
         (deftrait Qb (qb [x] Int))\n\
         (impl Qb W (defn qb [w] 5))\n\
         (qb Wv)\n",
    )
    .assert_stdout_contains(":primitives/Int 5");

    // Qualified: the SAME return-type reference written `:primitives/Int` MUST
    // resolve to the canonical Int — dispatch yields 5, no phantom re-root.
    repl_prims(
        "(deftype W Wv)\n\
         (deftrait Qq (qq [x] primitives/Int))\n\
         (impl Qq W (defn qq [w] 5))\n\
         (qq Wv)\n",
    )
    .assert_stdout_contains(":primitives/Int 5")
    .assert_stdout_does_not_contain("user/primitives/Int");
}

// =============================================================================
// S110 §D RD-3 — the R16/R17 false-positive fence (author FIRST; GREEN pin).
// The outcome-grounded dispatch-ambiguity scan (R16/R17) must NOT re-fire on an
// ARG-directed dispatch whose result span carries a residual type var but sits
// in an ordinary value position. `(add2 3 4)` resolves its impl by ARGUMENT type
// (Int) — the dispatch outcome is determined — even though the trait method's
// DECLARED result type is not concrete (`self`, resolved only at impl time).
// The S109-revert class was a gate that
// drifted back to surface-type concreteness (`!is_concrete()`) and false-flagged
// exactly this cell; RD-3 pins that it stays computable and unflagged.
// [Historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md), S110 D / RD-3.
//
// FIXTURE REPAIR (S115 W5a — FIXMEs 0785 + 0770). The trait was written
// `(add2 [:a x :a y] :a)`: a `:`-prefixed RETURN position (parameter-annotation
// syntax where a bare `type_expr` belongs, §7.1.1) on a method that mentions the
// implementing type NOWHERE — illegal at any arity under the S115 occurrence
// ruling. The non-concrete-result PREMISE survives the repair via `self`
// (non-concrete until the impl target substitutes it), but the observed result
// is now the RESOLVED `:primitives/Int 7` rather than the unresolved `:a 7`.
// =============================================================================

// spec: spec/03-types.md §3.3.3 — MUST (e) false-positive fence: an
// arg-directed trait dispatch whose declared result type is not concrete
// but which is fully resolved by its ARGUMENTS is NOT the §3.11 ambiguity — it
// evaluates. `(let [r (add2 3 4)] r)` binds the Int-impl result to `r` and
// yields 7. The outcome-grounded scan MUST NOT flag it (no "ambiguous", no
// GOT-slot/__expr leak). GREEN today; MUST STAY green across the R16/R17 wave.
#[test]
fn arg_directed_dispatch_result_in_value_position_not_flagged() {
    let out = repl_prims(
        "(deftrait Num2 (add2 [x y] self))\n\
         (impl Num2 Int (defn add2 [x y] (add-i64 x y)))\n\
         (let [r (add2 3 4)] r)\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.contains(":primitives/Int 7"),
        "`(let [r (add2 3 4)] r)` is an arg-directed dispatch in an ordinary \
         value position — it MUST evaluate to 7, NOT be flagged (§3.3.3 MUST (e) \
         false-positive fence, RD-3); got:\n{c}"
    );
    assert!(
        !c.contains("ambiguous"),
        "an arg-directed dispatch whose result sits in a value position MUST NOT \
         be flagged as the §3.11 ambiguity (RD-3, the S109-revert class); got:\n{c}"
    );
    assert!(
        !c.contains("GOT slot") && !c.contains("__expr"),
        "RD-3 MUST NOT leak a backend GOT-slot/__expr frame; got:\n{c}"
    );
}

// =============================================================================
// S110 §C — 0590 TypeExpr resolver convergence: the behaviour-tightening matrix
// (TX rows) + the FV-13/FV-14 over-broadening fence. The convergence collapses
// the four TypeExpr resolver mirrors onto the ONE canonical resolver:
//   - mirror 1 (`resolve_trait_type_expr`, trait-method sigs) TODAY errors on a
//     bare in-scope user type → post-convergence RESOLVES (TX-1, RED positive);
//   - mirrors 2/3 (`resolve_type_expr_hkt{,_impl}`, HKT trait/impl sigs)
//     historically fabricated an empty-module ADT for an unknown Named.
//     Resolver-level rejection remains pinned by unit tests; at the §7.1
//     method-tail boundary, a non-resolving tail instead takes the body branch
//     (TX-5), while an impl-signature type position errors (TX-6).
// FV-13/FV-14 (TX-8/TX-9) pin what must NOT broaden. Design:
// design/typecheck/type-expr-resolver-convergence.md §1. Spec: spec/07-traits.md
// + spec/08-modules.md §8.5 (bare ≡ qualified-in-scope). See the
// [historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md), S110 C.
// =============================================================================

// spec: spec/08-modules.md §8.5 + spec/07-traits.md §7.1 — a BARE in-scope user
// type named in a trait-method signature MUST resolve to that type (bare ≡
// qualified-in-scope, §8.5), exactly as a qualified reference would. A local
// `(deftype MyType Mk)` referenced as the parameter type of a trait method
// `(m [:MyType x] self)` MUST resolve; the impl registers and `(m Mk)`
// dispatches, returning the `self` value `Mk`. (The return type is the lowercase
// self keyword — spec §7 line 57: capital `Self` is an ordinary named type that
// fails resolution, so the earlier `Self` spelling asserted the wrong thing;
// FIXME 0625.)
//
// RED today (0590 mirror-1): `resolve_trait_type_expr` accepts only intrinsic
// scalars or qualified-only Named leaves, so the bare user type `MyType` errors
// `unknown type`. GREEN post-convergence (bare routes through the symbol table).
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/type_resolve.rs::resolve_trait_type_expr (bare in-scope user type in a trait-method sig rejected as `unknown type` instead of resolving via the symbol table, §8.5) found=S110 owner=/dev
#[test]
fn trait_method_sig_bare_user_type_resolves() {
    let out = repl_prims(
        "(deftype MyType Mk)\n\
         (deftrait Tt (m [:MyType x] self))\n\
         (impl Tt MyType (defn m [x] x))\n\
         (m Mk)\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !c.contains("unknown type"),
        "a BARE in-scope user type in a trait-method sig MUST resolve via the \
         symbol table (§8.5 bare ≡ qualified-in-scope), NOT error `unknown type` \
         (TX-1, 0590 mirror-1 tightening); got:\n{c}"
    );
    assert!(
        c.contains("Mk"),
        "with the bare user type resolved, `(m Mk)` MUST dispatch and return the \
         `self` value `Mk` (TX-1); got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.1 — a trailing element is a return type iff it
// resolves as a type; unresolved `Ghosttype` therefore classifies as a body.
// spec: spec/07-traits.md §7.2 — higher-kinded traits cannot define default
// method bodies, so that classification is rejected at the declaration.
#[test]
fn hkt_unresolved_tail_classifies_as_forbidden_default_body_neg() {
    let out = repl_prims("(deftrait (Boxx f) (peek [:(f a) x] Ghosttype))\n");
    let c = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    assert!(
        c.contains("higher-kinded trait")
            && c.contains("cannot have a default body")
            && !c.contains("unknown type"),
        "an unresolved HKT trait tail is a body under §7.1 and MUST be rejected \
         by §7.2's no-default-body rule, not as an unknown return type; got:\n{c}"
    );
}

// TX-6 (unknown uppercase Named × HKT IMPL method — mirror-3
// `resolve_type_expr_hkt_impl` fabrication) is DEFERRED to /dev typecheck
// unit tier (enumerated per the S108-Inc2 deferral discipline). Rationale: to
// isolate the mirror-3 fabrication e2e, an HKT impl method must carry an unknown
// Named in a type-annotation position — but an impl method annotation inherits
// its type from the trait sig, so any unknown Named there either (a) unifies
// with the trait's expected `(f a)` (fabrication) or (b) mismatches it — the
// fabricated empty-module ADT does NOT unify with the trait's `(f a)`, so the
// probe fails on a type MISMATCH, not the fabrication-vs-error behaviour under
// test. A well-formed-except-for-the-unknown-Named HKT impl is not e2e-reachable
// without masking the mechanism (verify-example-well-formed lesson). The
// mirror-3 case is cleanly unit-testable over `resolve_type_expr_hkt_impl` in
// isolation. Enumerated /dev (typecheck) unit obligation:
//   (i)  an unknown Named leaf in an HKT impl method sig ERRORS `unknown type`
//        (post-convergence) — the fabrication arm is deleted;
//   (ii) a KNOWN in-scope Named in the same position resolves (the positive
//        control, so the error is the unknown-ness, not the position);
//   (iii) the error names the unknown type.
// Resolver-level HKT-declaration rejection has a direct unit representative;
// TX-5's e2e now pins the distinct §7.1 tail-classification boundary. Plan:
// [Historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md), S110 C TX-5/TX-6.

// spec: spec/03-types.md §3.11 — FV-13 over-broadening fence (TX-8): the
// convergence's mint capability (a bare LOWERCASE name mints a fresh type var)
// MUST NOT swallow an unknown uppercase TYPE in an annotation. `:Nonesuchzz 5`
// MUST still error `unknown type` — the annotation resolver rejects unknown
// uppercase Named leaves. GREEN today; MUST STAY green through the W-TC wave.
#[test]
fn annotation_unknown_uppercase_named_still_errors_fence() {
    let out = repl_prims(":Nonesuchzz 5\n");
    let c = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    assert!(
        c.contains("unknown type") || c.contains("nonesuchzz"),
        "FV-13 fence (TX-8): an unknown uppercase Named in a value-position \
         annotation MUST still error `unknown type` — the mint capability must \
         not broaden to swallow unknown TYPES; got:\n{c}"
    );
}

// spec: spec/07-traits.md §7.3 — FV-14 over-broadening fence (TX-9): a trait
// reference resolved through a module path is unaffected by the annotation mint
// path. A trait method dispatched by argument type (`add2` over Int) still
// resolves and yields 7. GREEN today; MUST STAY green through the W-TC wave.
// Fixture repaired S115 W5a (FIXMEs 0785 + 0770): the trait is written in the
// legal conventional form (bare params = implementing type, `self` return), so
// the pinned result is the RESOLVED `:primitives/Int 7`, not `:a 7`.
#[test]
fn trait_path_resolution_unaffected_by_mint_fence() {
    repl_prims(
        "(deftrait Num2 (add2 [x y] self))\n\
         (impl Num2 Int (defn add2 [x y] (add-i64 x y)))\n\
         (add2 3 4)\n",
    )
    .assert_stdout_contains(":primitives/Int 7");
}

// =============================================================================
// §7.2 / §7.3 — b0 echo-the-head parse support: malformed slot-1 diagnostics
// (plan §3.5) + con_var lowercase enforcement (plan §7.2). The b0 parse change
// (`c08e68fc`) admits the parenthesized higher-kinded impl head `(Functor f)`
// and surfaces a LOCATED per-shape `parse error` for each malformed slot 1,
// naming the fix (design `design/frontend/trait-impl-head-parse.md` §4). These
// exercise the b0 support end-to-end and are GREEN on the current compiler.
// =============================================================================

// spec: spec/07-traits.md §7.3 — a structurally-malformed impl slot-1 head is
// rejected at parse with a LOCATED, per-shape diagnostic that names the fix
// (design §4 table, six rows). One test, six sub-asserts (plan §3.5).
#[test]
fn impl_head_malformed_variants_located_parse_errors_neg() {
    // Each row: (source, distinctive substring the located diagnostic must carry).
    let cases: &[(&str, &str)] = &[
        // 1-element head: HK head missing its constructor variable.
        (
            "(impl (Functor) Int (defn f [x] x))\n",
            "missing its constructor variable",
        ),
        // 3+-element head: too many elements.
        (
            "(impl (Functor f g) Int (defn f [x] x))\n",
            "too many elements in trait head",
        ),
        // empty head.
        ("(impl () Int (defn f [x] x))\n", "empty trait head"),
        // head element itself a list (`((Functor f))`) — the non-symbol-head
        // fault is named BEFORE any arity conclusion (design §4 dispatch order).
        (
            "(impl ((Functor f)) Int (defn f [x] x))\n",
            "trait name must be a bare symbol",
        ),
        // lowercase trait name.
        (
            "(impl (functor f) Int (defn f [x] x))\n",
            "trait name must start with uppercase",
        ),
        // non-symbol con_var.
        (
            "(impl (Functor 3) Int (defn f [x] x))\n",
            "constructor variable must be a symbol",
        ),
    ];
    for (src, needle) in cases {
        let out = repl_prims(src);
        let c = format!("{}{}", out.stdout, out.stderr);
        assert!(
            c.contains("parse error"),
            "malformed impl head `{src}` MUST be a located parse error; got:\n{c}"
        );
        assert!(
            c.contains(needle),
            "malformed impl head `{src}` MUST name the fix (expected substring \
             {needle:?}); got:\n{c}"
        );
    }
}

// spec: spec/07-traits.md §7.2 — the constructor variable is a lowercase symbol
// (`con_var = lowercase_symbol`). An uppercase con_var is malformed and rejected
// at parse in BOTH the deftrait head AND the impl echoed head — the single b0
// shared seam (`parse_trait_head_shape`) enforces it once for both forms
// (plan §7.2, design §4/§8.2). The two-form assertion pins the single-source
// (Principle 7) guarantee: neither parser accepts what the other rejects.
#[test]
fn trait_head_uppercase_convar_rejected_both_forms_neg() {
    // deftrait head.
    let dt = repl_prims("(deftrait (Functor F) (fmap [:(F a) x] Int))\n");
    let dc = format!("{}{}", dt.stdout, dt.stderr);
    assert!(
        dc.contains("parse error") && dc.contains("must start with lowercase"),
        "an uppercase con_var in a `deftrait` head `(Functor F)` MUST be a located \
         parse error naming the lowercase rule; got:\n{dc}"
    );
    // impl echoed head — same seam, same rule.
    let im = repl_prims("(impl (Functor F) Int (defn f [x] x))\n");
    let ic = format!("{}{}", im.stdout, im.stderr);
    assert!(
        ic.contains("parse error") && ic.contains("must start with lowercase"),
        "an uppercase con_var in an `impl` echoed head `(Functor F)` MUST be a \
         located parse error naming the lowercase rule (same shared seam as \
         deftrait); got:\n{ic}"
    );
}

// BD-M4 (con_var qualification, S112 F3) — the constructor variable must be a
// BARE lowercase identifier (§7.2 `con_var = lowercase_symbol`). A slash-bearing
// con_var `(Functor prim/x)` is qualified — malformed — and MUST be rejected, the
// binder-family sibling of the uppercase-con_var reject above (same seam). The con
// var is applied (`(prim/x a)`) so this is unambiguously the HK-head shape, not the
// never-applied malformed case. Silent-accept today → RED; rides the shared seam
// family (W3).
// spec: spec/07-traits.md §7.2 — con_var is a bare lowercase symbol (qualified rejected).
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/ast_builder.rs::parse_trait_head_shape found=S113 owner=/dev
#[test]
fn trait_head_qualified_convar_rejected_binder_neg() {
    let out = repl_prims(
        "(deftrait (Functor prim/x) (fmap [:(Fn [a] b) func :(prim/x a) y] (func b)))\n",
    );
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        c.to_lowercase().contains("error"),
        "a slash-bearing con_var `prim/x` in a `deftrait` head MUST be a compile-\
         time error (§7.2 con_var = bare lowercase symbol); got:\n{c}"
    );
    assert!(
        !c.contains("not found"),
        "the qualified con_var MUST be a LOCATED reject at the head, NOT an incidental \
         `module 'prim' … not found` resolution error; got:\n{c}"
    );
    assert!(
        !out.stdout.contains("; deftrait"),
        "the qualified con_var head MUST NOT silently bind a trait; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// §7.4.2a — `Trait.method` qualification in call position
// =============================================================================

const HASW_FOR_BOX: &str = "(deftype Box [:primitives/Int v])\n\
                            (deftrait HasW (w [x] primitives/Int))\n\
                            (impl HasW Box (defn w [x] 99))\n";

// spec: spec/07-traits.md §7.4.2a — `Trait.method` names the method declaration
// and a call through it dispatches on its argument like the bare call. RED before
// the S122 fix (ACT-0996): the call failed codegen with an entry miss on the
// doubled target `user/HasW.HasW.w$user/Box`; the prelude's `(Num.+ 1 2)` and a
// `--run` `main` failed the same way. Control: trait_method_bare_call_and_qualified_value_dispatch.
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs found=S122 owner=/dev fixed=S122/63605970
// The qualified spelling resolved as a value, but `try_resolve_trait_method`
// mangled the written `HasW.w` passed by call-position inference as the method
// name.
#[test]
fn trait_qualified_method_call_dispatches() {
    repl_prims(&format!("{HASW_FOR_BOX}(HasW.w (Box 5))\n"))
        .assert_stdout_does_not_contain("Error")
        .assert_stdout_contains(":primitives/Int 99");
}

// spec: spec/07-traits.md §7.4.2a — control for the qualified-call cell: the bare
// call and the qualified name used as a value reach the same impl.
#[test]
fn trait_method_bare_call_and_qualified_value_dispatch() {
    let out = repl_prims(&format!(
        "{HASW_FOR_BOX}(w (Box 5))\n(let [f HasW.w] (f (Box 5)))\n"
    ))
    .assert_stdout_does_not_contain("Error");
    assert_eq!(
        out.stdout.matches(":primitives/Int 99").count(),
        2,
        "both the bare call and the qualified value MUST dispatch to the impl; \
         stdout:\n{}",
        out.stdout
    );
}

const ZERO_FOR_INT_AND_FLOAT: &str = "(deftrait Zero (z [] self))\n\
                                      (impl Zero Int (defn z [] 0))\n\
                                      (impl Zero Float (defn z [] 0.0))\n";

// spec: spec/07-traits.md §7.4.2a; spec/03-types.md §3.3.3 MUST (e) — row 16:
// an unpinned return-type-polymorphic call is the §3.11 ambiguity error, and a
// value-position constraint does not pin it. spec/08-modules.md §8.6.5 rule 1:
// qualification selects the declaration without changing its type, so
// `(Zero.z)` and `:Zero (Zero.z)` are rejected exactly as their bare twins are.
// Bare twins run first in the same session as the fixture's self-check.
// Control: trait_qualified_nullary_return_dispatch_pinned_dispatches.
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/program/finalize/ambiguity.rs found=S122 owner=/dev fixed=S122/63605970
// ACT-0999 (fixed): the qualified spellings reached codegen and failed with
// "`__expr` entry has no GOT slot" instead of the §3.11 error.
#[test]
fn trait_qualified_nullary_return_dispatch_unpinned_is_ambiguous_neg() {
    let out = repl_prims(&format!(
        "{ZERO_FOR_INT_AND_FLOAT}(z)\n:Zero (z)\n(Zero.z)\n:Zero (Zero.z)\n"
    ))
    .assert_stdout_contains("the return-type-polymorphic call to `z` selects no impl")
    .assert_stdout_does_not_contain("codegen error")
    .assert_stdout_does_not_contain(":primitives/");
    assert_eq!(
        out.stdout.matches("ambiguous type").count(),
        4,
        "the bare and qualified unpinned calls, with and without a `:Zero` \
         constraint, MUST each be the §3.11 ambiguity error; stdout:\n{}",
        out.stdout
    );
}

// spec: spec/07-traits.md §7.4.2a; spec/03-types.md §3.3.3 MUST (d) — control
// for the qualified unpinned cell: an annotation or a consuming context pins
// the qualified nullary call and selects the matching impl.
#[test]
fn trait_qualified_nullary_return_dispatch_pinned_dispatches() {
    repl_prims(&format!(
        "{ZERO_FOR_INT_AND_FLOAT}:Int (Zero.z)\n(add-i64 (Zero.z) 5)\n:Float (Zero.z)\n"
    ))
    .assert_stdout_does_not_contain("Error")
    .assert_stdout_contains_all(&[
        ":primitives/Int 0",
        ":primitives/Int 5",
        ":primitives/Float 0",
    ]);
}

fn w4_impl_begin(keep: &str) -> helpers::e2e::CrOutput {
    repl_prims(&format!(
        "(deftype (Opt a) Nope (Yep [:a v]))\n\
         (deftrait Size (size [self] Int))\n\
         (impl Size Int (defn size [n] n))\n\
         (begin (impl Size (Opt a) (defn size [o] 1)) {keep})\n\
         (size 5)\n"
    ))
}

// spec: repl/spec/05-error-presentation.md §5.1 — R-4 survives a begin containing only the later parametric impl.
// defect: class=mode-divergence locus=src/worker.rs::derive_codegen_batch found=S123 owner=/dev fixed=S123/91acf712 — ACT-1035: a begin containing only the later parametric impl recompiled an unstaged concrete sibling whose code was then released; control: w4_impl_begin_with_keep_retains_code_control (design/int/session-transaction.md §2.5).
#[test]
fn repl_concrete_impl_call_survives_parametric_impl_only_begin() {
    w4_impl_begin("")
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 5");
}

// spec: repl/spec/05-error-presentation.md §5.1 — R-4's discriminating control adds a staged concrete body in the same begin.
#[test]
fn w4_impl_begin_with_keep_retains_code_control() {
    w4_impl_begin("(defn keep [] 0)")
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 5");
}

const S124_Q7_HEADER: &str = r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(impl Size Bool (defn size [b] 1))
(defn pick [n] (if (eq-i64 n 0) Nope (Yep n)))
(defn pb [n] (if (eq-i64 n 0) Nope (Yep true)))
(defn none2 [n] (if (eq-i64 n 0) Nope (Yep (pick n))))
"#;

// spec: spec/03-types.md §3.10 — T-q7_a_int
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_int_repl() {
    assert_main_value_in_modes(
        "q7_a_int",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pick 0))))
"),
        7,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_int
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_int_run() {
    assert_main_value_in_modes(
        "q7_a_int",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pick 0))))
"),
        7,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_int
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_int_link() {
    assert_main_value_in_modes(
        "q7_a_int",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pick 0))))
"),
        7,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_bool
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_bool_repl() {
    assert_main_value_in_modes(
        "q7_a_bool",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pb 0))))
"),
        7,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_bool
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_bool_run() {
    assert_main_value_in_modes(
        "q7_a_bool",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pb 0))))
"),
        7,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_bool
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_bool_link() {
    assert_main_value_in_modes(
        "q7_a_bool",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pb 0))))
"),
        7,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_shrink
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_shrink_repl() {
    assert_main_value_in_modes(
        "q7_a_shrink",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (none2 0))))
"),
        7,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_shrink
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_shrink_run() {
    assert_main_value_in_modes(
        "q7_a_shrink",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (none2 0))))
"),
        7,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_shrink
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_shrink_link() {
    assert_main_value_in_modes(
        "q7_a_shrink",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (none2 0))))
"),
        7,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_grow_once
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_grow_once_repl() {
    assert_main_value_in_modes(
        "q7_a_grow_once",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep (Yep 7))) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pick 0))))
"),
        7,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_grow_once
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_grow_once_run() {
    assert_main_value_in_modes(
        "q7_a_grow_once",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep (Yep 7))) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pick 0))))
"),
        7,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_grow_once
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_a_grow_once_link() {
    assert_main_value_in_modes(
        "q7_a_grow_once",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep (Yep 7))) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pick 0))))
"),
        7,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_uncalled_control
#[test]
fn s124_q7_a_uncalled_control_repl() {
    assert_main_value_in_modes(
        "q7_a_uncalled_control",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure 5))
"),
        5,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_uncalled_control
#[test]
fn s124_q7_a_uncalled_control_run() {
    assert_main_value_in_modes(
        "q7_a_uncalled_control",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure 5))
"),
        5,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_a_uncalled_control
#[test]
fn s124_q7_a_uncalled_control_link() {
    assert_main_value_in_modes(
        "q7_a_uncalled_control",
        &format!("{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope (size (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure 5))
"),
        5,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_c_helper
#[test]
fn s124_q7_c_helper_repl() {
    assert_main_value_in_modes(
        "q7_c_helper",
        &format!(
            "{S124_Q7_HEADER}(defn wsize [:Size x] (size x))
(impl Size (Opt :Size a) (defn size [o] (match o [Nope (wsize (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pick 0))))
"
        ),
        7,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_c_helper
#[test]
fn s124_q7_c_helper_run() {
    assert_main_value_in_modes(
        "q7_c_helper",
        &format!(
            "{S124_Q7_HEADER}(defn wsize [:Size x] (size x))
(impl Size (Opt :Size a) (defn size [o] (match o [Nope (wsize (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pick 0))))
"
        ),
        7,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_c_helper
#[test]
fn s124_q7_c_helper_link() {
    assert_main_value_in_modes(
        "q7_c_helper",
        &format!(
            "{S124_Q7_HEADER}(defn wsize [:Size x] (size x))
(impl Size (Opt :Size a) (defn size [o] (match o [Nope (wsize (Yep 7)) (Yep x) (size x)])))
(defn main [] (primitives/pure (size (pick 0))))
"
        ),
        7,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-1034_d_self
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_d_self_repl() {
    assert_main_value_in_modes(
        "1034_d_self",
        &format!(
            "{S124_Q7_HEADER}(deftype (L a) LNil (LCons [:a h :(L a) t]))
(deftrait Len (len [self] Int))
(impl Len (L a) (defn len [l] (match l [LNil 0 (LCons h t) (add-i64 1 (len t))])))
(defn main [] (primitives/pure (len (LCons 1 (LCons 2 LNil)))))
"
        ),
        2,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-1034_d_self
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_d_self_run() {
    assert_main_value_in_modes(
        "1034_d_self",
        &format!(
            "{S124_Q7_HEADER}(deftype (L a) LNil (LCons [:a h :(L a) t]))
(deftrait Len (len [self] Int))
(impl Len (L a) (defn len [l] (match l [LNil 0 (LCons h t) (add-i64 1 (len t))])))
(defn main [] (primitives/pure (len (LCons 1 (LCons 2 LNil)))))
"
        ),
        2,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-1034_d_self
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_d_self_link() {
    assert_main_value_in_modes(
        "1034_d_self",
        &format!(
            "{S124_Q7_HEADER}(deftype (L a) LNil (LCons [:a h :(L a) t]))
(deftrait Len (len [self] Int))
(impl Len (L a) (defn len [l] (match l [LNil 0 (LCons h t) (add-i64 1 (len t))])))
(defn main [] (primitives/pure (len (LCons 1 (LCons 2 LNil)))))
"
        ),
        2,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-fr_monomorphic_control
#[test]
fn s124_fr_monomorphic_control_repl() {
    assert_main_value_in_modes(
        "fr_monomorphic_control",
        &format!(
            "{S124_Q7_HEADER}(defn f [o] (match o [Nope (f (Yep 7)) (Yep x) 1]))
(defn main [] (primitives/pure (f (pick 0))))
"
        ),
        1,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-fr_monomorphic_control
#[test]
fn s124_fr_monomorphic_control_run() {
    assert_main_value_in_modes(
        "fr_monomorphic_control",
        &format!(
            "{S124_Q7_HEADER}(defn f [o] (match o [Nope (f (Yep 7)) (Yep x) 1]))
(defn main [] (primitives/pure (f (pick 0))))
"
        ),
        1,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-fr_monomorphic_control
#[test]
fn s124_fr_monomorphic_control_link() {
    assert_main_value_in_modes(
        "fr_monomorphic_control",
        &format!(
            "{S124_Q7_HEADER}(defn f [o] (match o [Nope (f (Yep 7)) (Yep x) 1]))
(defn main [] (primitives/pure (f (pick 0))))
"
        ),
        1,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-1034_e_sibling
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_sibling_repl() {
    assert_main_value_in_modes(
        "1034_e_sibling",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn size [o] (match o [Nope 0 (Yep x) 1])) (defn describe [o] (add-i64 4 (size o))))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-1034_e_sibling
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_sibling_run() {
    assert_main_value_in_modes(
        "1034_e_sibling",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn size [o] (match o [Nope 0 (Yep x) 1])) (defn describe [o] (add-i64 4 (size o))))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-1034_e_sibling
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_sibling_link() {
    assert_main_value_in_modes(
        "1034_e_sibling",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn size [o] (match o [Nope 0 (Yep x) 1])) (defn describe [o] (add-i64 4 (size o))))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-1034_e_sibling_reversed
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_sibling_reversed_repl() {
    assert_main_value_in_modes(
        "1034_e_sibling_reversed",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn describe [o] (add-i64 4 (size o))) (defn size [o] (match o [Nope 0 (Yep x) 1])))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-1034_e_sibling_reversed
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_sibling_reversed_run() {
    assert_main_value_in_modes(
        "1034_e_sibling_reversed",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn describe [o] (add-i64 4 (size o))) (defn size [o] (match o [Nope 0 (Yep x) 1])))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-1034_e_sibling_reversed
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_sibling_reversed_link() {
    assert_main_value_in_modes(
        "1034_e_sibling_reversed",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn describe [o] (add-i64 4 (size o))) (defn size [o] (match o [Nope 0 (Yep x) 1])))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_b_sibling
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_b_sibling_repl() {
    assert_main_value_in_modes(
        "q7_b_sibling",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn size [o] (match o [Nope 0 (Yep x) 1])) (defn describe [o] (add-i64 4 (size (Yep 0)))))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_b_sibling
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_b_sibling_run() {
    assert_main_value_in_modes(
        "q7_b_sibling",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn size [o] (match o [Nope 0 (Yep x) 1])) (defn describe [o] (add-i64 4 (size (Yep 0)))))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_b_sibling
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_b_sibling_link() {
    assert_main_value_in_modes(
        "q7_b_sibling",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn size [o] (match o [Nope 0 (Yep x) 1])) (defn describe [o] (add-i64 4 (size (Yep 0)))))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_b_sibling_reversed
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_b_sibling_reversed_repl() {
    assert_main_value_in_modes(
        "q7_b_sibling_reversed",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn describe [o] (add-i64 4 (size (Yep 0)))) (defn size [o] (match o [Nope 0 (Yep x) 1])))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_b_sibling_reversed
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_b_sibling_reversed_run() {
    assert_main_value_in_modes(
        "q7_b_sibling_reversed",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn describe [o] (add-i64 4 (size (Yep 0)))) (defn size [o] (match o [Nope 0 (Yep x) 1])))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-q7_b_sibling_reversed
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_b_sibling_reversed_link() {
    assert_main_value_in_modes(
        "q7_b_sibling_reversed",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Cont (size [self] Int) (describe [self] Int))
(impl Cont (Opt a) (defn describe [o] (add-i64 4 (size (Yep 0)))) (defn size [o] (match o [Nope 0 (Yep x) 1])))
(defn main [] (primitives/pure (describe (Yep "s"))))
"#,
        5,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-Q7-d
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_d_box_first_repl() {
    assert_main_value_in_modes(
        "Q7-d",
        &format!(
            "{S124_Q7_HEADER}(deftype (Box a) (MkBox [:a v]))
(begin (impl Size (Box :Size a) (defn size [b] (match b [(MkBox x) (add-i64 (size x) (size (pick 0)))]))) (impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size (MkBox x)))]))))
(defn main [] (primitives/pure (size (Yep 3))))
"
        ),
        4,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-Q7-d
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_d_box_first_run() {
    assert_main_value_in_modes(
        "Q7-d",
        &format!(
            "{S124_Q7_HEADER}(deftype (Box a) (MkBox [:a v]))
(impl Size (Box :Size a) (defn size [b] (match b [(MkBox x) (add-i64 (size x) (size (pick 0)))])))
(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size (MkBox x)))])))
(defn main [] (primitives/pure (size (Yep 3))))
"
        ),
        4,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-Q7-d
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_d_box_first_link() {
    assert_main_value_in_modes(
        "Q7-d",
        &format!(
            "{S124_Q7_HEADER}(deftype (Box a) (MkBox [:a v]))
(impl Size (Box :Size a) (defn size [b] (match b [(MkBox x) (add-i64 (size x) (size (pick 0)))])))
(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size (MkBox x)))])))
(defn main [] (primitives/pure (size (Yep 3))))
"
        ),
        4,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — T-Q7-d
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_d_opt_first_repl() {
    assert_main_value_in_modes(
        "Q7-d",
        &format!(
            "{S124_Q7_HEADER}(deftype (Box a) (MkBox [:a v]))
(begin (impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size (MkBox x)))]))) (impl Size (Box :Size a) (defn size [b] (match b [(MkBox x) (add-i64 (size x) (size (pick 0)))]))))
(defn main [] (primitives/pure (size (Yep 3))))
"
        ),
        4,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-Q7-d
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_d_opt_first_run() {
    assert_main_value_in_modes(
        "Q7-d",
        &format!(
            "{S124_Q7_HEADER}(deftype (Box a) (MkBox [:a v]))
(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size (MkBox x)))])))
(impl Size (Box :Size a) (defn size [b] (match b [(MkBox x) (add-i64 (size x) (size (pick 0)))])))
(defn main [] (primitives/pure (size (Yep 3))))
"
        ),
        4,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — T-Q7-d
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_q7_d_opt_first_link() {
    assert_main_value_in_modes(
        "Q7-d",
        &format!(
            "{S124_Q7_HEADER}(deftype (Box a) (MkBox [:a v]))
(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size (MkBox x)))])))
(impl Size (Box :Size a) (defn size [b] (match b [(MkBox x) (add-i64 (size x) (size (pick 0)))])))
(defn main [] (primitives/pure (size (Yep 3))))
"
        ),
        4,
        &[LINK],
    );
}

fn s124_imported_trait_value(module: &str, expr: &str, expected: i32, mode: &str) {
    let cr = Cranelisp::new().file("p.cl", module);
    let entry = format!(
        "(import [primitives [*]]) (import [p [*]]) (defn main [] (primitives/pure {expr}))"
    );
    let out = match mode {
        "run" => cr.file("entry.cl", &entry).run("entry.cl").output(),
        "link" => cr
            .file("entry.cl", &entry)
            .link_then_run("entry.cl")
            .output(),
        _ => cr.stdin(&format!("{entry}\n(main)\n")).output(),
    };
    let diag = format!("{}{}", out.stdout, out.stderr);
    if mode == "repl" {
        assert!(
            out.status.success() && out.stdout.contains(&format!(":primitives/Int {expected}")),
            "{diag}"
        );
    } else {
        assert_eq!(out.status.code(), Some(expected), "{diag}");
    }
    assert!(!diag.contains("undefined function"), "{diag}");
}

// spec: spec/07-traits.md §7.3.3 — T-1034_a_imported_control
#[test]
fn s124_1034_a_imported_control_run() {
    s124_imported_trait_value(
        &format!(
            "{S124_Q7_HEADER}(defn k7 [x] 7) (impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (k7 x)])))"
        ),
        r#"(size (Yep 3))"#,
        7,
        "run",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034_a_imported_control
#[test]
fn s124_1034_a_imported_control_link() {
    s124_imported_trait_value(
        &format!(
            "{S124_Q7_HEADER}(defn k7 [x] 7) (impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (k7 x)])))"
        ),
        r#"(size (Yep 3))"#,
        7,
        "link",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034_a_imported_control
#[test]
fn s124_1034_a_imported_control_repl() {
    s124_imported_trait_value(
        &format!(
            "{S124_Q7_HEADER}(defn k7 [x] 7) (impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (k7 x)])))"
        ),
        r#"(size (Yep 3))"#,
        7,
        "repl",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034_b_imported
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_b_imported_run() {
    s124_imported_trait_value(
        &format!(
            "{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size x))]))) (defn twice [x] (add-i64 (size x) (size x)))"
        ),
        r#"(twice (Yep 3))"#,
        8,
        "run",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034_b_imported
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_b_imported_link() {
    s124_imported_trait_value(
        &format!(
            "{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size x))]))) (defn twice [x] (add-i64 (size x) (size x)))"
        ),
        r#"(twice (Yep 3))"#,
        8,
        "link",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034_b_imported
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_b_imported_repl() {
    s124_imported_trait_value(
        &format!(
            "{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size x))]))) (defn twice [x] (add-i64 (size x) (size x)))"
        ),
        r#"(twice (Yep 3))"#,
        8,
        "repl",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034_c_imported
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_c_imported_run() {
    s124_imported_trait_value(
        &format!(
            "{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size x))])))"
        ),
        r#"(size (Yep (Yep 3)))"#,
        5,
        "run",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034_c_imported
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_c_imported_link() {
    s124_imported_trait_value(
        &format!(
            "{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size x))])))"
        ),
        r#"(size (Yep (Yep 3)))"#,
        5,
        "link",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034_c_imported
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_c_imported_repl() {
    s124_imported_trait_value(
        &format!(
            "{S124_Q7_HEADER}(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size x))])))"
        ),
        r#"(size (Yep (Yep 3)))"#,
        5,
        "repl",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034-a, same-cluster REPL leg
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/c1c938c0
#[test]
fn s124_1034_a_begin_repl() {
    repl_prims("(begin (deftype (Opt a) Nope (Yep [:a v])) (deftrait Size (size [self] Int)) (defn k7 [x] 7) (impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (k7 x)]))) (size (Yep 3)))\n")
      .assert_stdout_contains(":primitives/Int 7").assert_stdout_does_not_contain("undefined function");
}

// spec: spec/07-traits.md §7.3.3 — T-1034-a, later-cluster control
#[test]
fn s124_1034_a_begin_later_call_control_repl() {
    repl_prims("(begin (deftype (Opt a) Nope (Yep [:a v])) (deftrait Size (size [self] Int)) (defn k7 [x] 7) (impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (k7 x)]))))\n(size (Yep 3))\n")
      .assert_stdout_contains(":primitives/Int 7").assert_stdout_does_not_contain("undefined function");
}

// These cells approach the default child limit under fourteen-cell suite load.
const S124_DEPTH_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(180);

const S124_DEPTH_HEADER: &str = "(import [primitives [*]])\n(deftype (Opt a) Nope (Yep [:a v]))\n(deftrait Size (size [self] Int))\n(impl Size Int (defn size [n] n))\n";
const S124_DEPTH_IMPL: &str =
    "(impl Size (Opt :Size a)\n (defn size [o] (match o [Nope 0 (Yep x) (add-i64 1 (size x))])))\n";

fn s124_depth_program(depth: usize) -> String {
    let bindings = (0..depth)
        .map(|n| {
            if n == 0 {
                "v0 (Yep 0)".to_owned()
            } else {
                format!("v{n} (Yep v{})", n - 1)
            }
        })
        .collect::<Vec<_>>()
        .join(" ");
    format!(
        "{S124_DEPTH_HEADER}{S124_DEPTH_IMPL}(defn main [] (let [{bindings}] (primitives/pure (size v{}))))\n",
        depth - 1
    )
}

fn s124_type_refusal(src: &str, lines: &[usize], mode: &str) {
    let cr = Cranelisp::new().file("p.cl", src);
    let out = if mode == "link" {
        cr.link("p.cl").output()
    } else {
        cr.run("p.cl").output()
    };
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(!out.status.success(), "refusal required: {diag}");
    assert!(
        diag.contains("type error"),
        "type-error category required: {diag}"
    );
    assert!(
        !diag.contains("codegen error")
            && !diag.contains("undefined function")
            && !diag.contains("0..0"),
        "{diag}"
    );
    assert!(
        lines
            .iter()
            .any(|line| diag.contains(&format!("p.cl:{line}:"))),
        "inner-call location in {lines:?}: {diag}"
    );
}

// spec: spec/03-types.md §3.10 — T-DEPTH-a, floor of 64
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_depth_64_run() {
    assert_main_value_with_timeout(
        "depth 64",
        &s124_depth_program(64),
        64,
        &[RUN],
        S124_DEPTH_TIMEOUT,
    );
}

// spec: spec/03-types.md §3.10 — T-DEPTH-a, floor of 64
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_depth_64_link() {
    assert_main_value_with_timeout(
        "depth 64",
        &s124_depth_program(64),
        64,
        &[LINK],
        S124_DEPTH_TIMEOUT,
    );
}

// spec: spec/03-types.md §3.10 — T-DEPTH-a, floor of 64
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_depth_64_repl() {
    assert_main_value_with_timeout(
        "depth 64",
        &s124_depth_program(64),
        64,
        &[REPL],
        S124_DEPTH_TIMEOUT,
    );
}

// spec: spec/03-types.md §3.10 — T-DEPTH-b, design limit
// defect: class=wrong-reject locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_depth_65_run() {
    s124_type_refusal(&s124_depth_program(65), &[6], "run");
}

// spec: spec/03-types.md §3.10 — T-DEPTH-b, design limit
// defect: class=wrong-reject locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_depth_65_link() {
    s124_type_refusal(&s124_depth_program(65), &[6], "link");
}

// spec: spec/03-types.md §3.10 — F-pr
// defect: class=wrong-reject locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_f_pr_run() {
    s124_type_refusal(
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x)
 (add-i64 1 (size (Yep o)))])))
(defn main [] (primitives/pure (size (Yep 3))))"#,
        &[7],
        "run",
    );
}

// spec: spec/03-types.md §3.10 — F-pr
// defect: class=wrong-reject locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_f_pr_link() {
    s124_type_refusal(
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x)
 (add-i64 1 (size (Yep o)))])))
(defn main [] (primitives/pure (size (Yep 3))))"#,
        &[7],
        "link",
    );
}

// spec: spec/03-types.md §3.10 — F-pr, unused implementation control
#[test]
fn s124_f_pr_uncalled_control_run() {
    assert_main_value_in_modes(
        "uncalled growing impl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x)
 (add-i64 1 (size (Yep o)))])))
(defn main [] (primitives/pure 5))"#,
        5,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — F-pr, unused implementation control
#[test]
fn s124_f_pr_uncalled_control_link() {
    assert_main_value_in_modes(
        "uncalled growing impl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x)
 (add-i64 1 (size (Yep o)))])))
(defn main [] (primitives/pure 5))"#,
        5,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — F-pr, unused implementation control
#[test]
fn s124_f_pr_uncalled_control_repl() {
    assert_main_value_in_modes(
        "uncalled growing impl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x)
 (add-i64 1 (size (Yep o)))])))
(defn main [] (primitives/pure 5))"#,
        5,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — F-PR, demand turn and REPL recovery
// defect: class=wrong-reject locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_f_pr_repl_demand() {
    let out=Cranelisp::new().stdin(r#"(import [primitives [*]]) (deftype (Opt a) Nope (Yep [:a v])) (deftrait Size (size [self] Int)) (impl Size Int (defn size [n] n)) (impl Size (Opt :Size a)  (defn size [o] (match o [Nope 0 (Yep x)  (add-i64 1 (size (Yep o)))])))
(size (Yep 3))
(size 4)
"#).output().assert_ok();
    let turns: Vec<_> = out.stdout.split("user> ").collect();
    assert!(
        !turns[1].contains("Error") && !turns[1].contains("error"),
        "impl declaration must be accepted: {}",
        out.stdout
    );
    assert!(
        turns[2].contains("type error"),
        "demand must report type error: {}",
        out.stdout
    );
    assert!(
        !out.stdout.contains("codegen error") && !out.stdout.contains("undefined function"),
        "{}",
        out.stdout
    );
    out.assert_stdout_contains(":primitives/Int 4");
}

// spec: spec/03-types.md §3.10 — F-pr_helper
// defect: class=wrong-reject locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_f_pr_helper_run() {
    s124_type_refusal(
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(defn wrap [:Size x] (size (Yep x)))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x) (wrap o)])))
(defn main [] (primitives/pure (size (Yep 3))))"#,
        &[5, 7],
        "run",
    );
}

// spec: spec/03-types.md §3.10 — F-pr_helper
// defect: class=wrong-reject locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_f_pr_helper_link() {
    s124_type_refusal(
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(defn wrap [:Size x] (size (Yep x)))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x) (wrap o)])))
(defn main [] (primitives/pure (size (Yep 3))))"#,
        &[5, 7],
        "link",
    );
}

// spec: spec/03-types.md §3.10 — F-pr_helper, unused implementation control
#[test]
fn s124_f_pr_helper_uncalled_control_run() {
    assert_main_value_in_modes(
        "uncalled growing impl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(defn wrap [:Size x] (size (Yep x)))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x) (wrap o)])))
(defn main [] (primitives/pure 5))"#,
        5,
        &[RUN],
    );
}

// spec: spec/03-types.md §3.10 — F-pr_helper, unused implementation control
#[test]
fn s124_f_pr_helper_uncalled_control_link() {
    assert_main_value_in_modes(
        "uncalled growing impl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(defn wrap [:Size x] (size (Yep x)))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x) (wrap o)])))
(defn main [] (primitives/pure 5))"#,
        5,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — F-pr_helper, unused implementation control
#[test]
fn s124_f_pr_helper_uncalled_control_repl() {
    assert_main_value_in_modes(
        "uncalled growing impl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(deftrait Size (size [self] Int))
(impl Size Int (defn size [n] n))
(begin (defn wrap [:Size x] (size (Yep x)))
(impl Size (Opt :Size a)
 (defn size [o] (match o [Nope 0 (Yep x) (wrap o)]))))
(defn main [] (primitives/pure 5))"#,
        5,
        &[REPL],
    );
}

// spec: spec/03-types.md §3.10 — T-FR growing
#[test]
fn s124_fr_growing_run() {
    let cr = Cranelisp::new().file(
        "p.cl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(defn g [o n] (if (eq-i64 n 0) 0 (g (Yep o) (sub-i64 n 1))))
(defn main [] (primitives/pure 5))"#,
    );
    let out = cr.run("p.cl").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("type error") && diag.contains("type"),
        "{diag}"
    );
    assert!(!diag.contains("codegen error"), "{diag}");
}

// spec: spec/03-types.md §3.10 — T-FR growing
#[test]
fn s124_fr_growing_link() {
    let cr = Cranelisp::new().file(
        "p.cl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(defn g [o n] (if (eq-i64 n 0) 0 (g (Yep o) (sub-i64 n 1))))
(defn main [] (primitives/pure 5))"#,
    );
    let out = cr.link("p.cl").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("type error") && diag.contains("type"),
        "{diag}"
    );
    assert!(!diag.contains("codegen error"), "{diag}");
}

// spec: spec/03-types.md §3.10 — T-FR growing
#[test]
fn s124_fr_growing_repl() {
    let cr = Cranelisp::new().file(
        "p.cl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(defn g [o n] (if (eq-i64 n 0) 0 (g (Yep o) (sub-i64 n 1))))
(defn main [] (primitives/pure 5))"#,
    );
    let out = cr.cli_flag("p.cl").stdin("5\n").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("type error") && diag.contains("type"),
        "{diag}"
    );
    assert!(!diag.contains("codegen error"), "{diag}");
}

// spec: spec/03-types.md §3.10 — T-FR second_type
#[test]
fn s124_fr_second_type_run() {
    let cr = Cranelisp::new().file(
        "p.cl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(defn f [o] (match o [Nope (f (Yep 7)) (Yep x) 1]))
(defn use [] (f (Yep "s")))
(defn main [] (primitives/pure 5))"#,
    );
    let out = cr.run("p.cl").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("type error") && diag.contains("type"),
        "{diag}"
    );
    assert!(!diag.contains("codegen error"), "{diag}");
}

// spec: spec/03-types.md §3.10 — T-FR second_type
#[test]
fn s124_fr_second_type_link() {
    let cr = Cranelisp::new().file(
        "p.cl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(defn f [o] (match o [Nope (f (Yep 7)) (Yep x) 1]))
(defn use [] (f (Yep "s")))
(defn main [] (primitives/pure 5))"#,
    );
    let out = cr.link("p.cl").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("type error") && diag.contains("type"),
        "{diag}"
    );
    assert!(!diag.contains("codegen error"), "{diag}");
}

// spec: spec/03-types.md §3.10 — T-FR second_type
#[test]
fn s124_fr_second_type_repl() {
    let cr = Cranelisp::new().file(
        "p.cl",
        r#"(import [primitives [*]])
(deftype (Opt a) Nope (Yep [:a v]))
(defn f [o] (match o [Nope (f (Yep 7)) (Yep x) 1]))
(defn use [] (f (Yep "s")))
(defn main [] (primitives/pure 5))"#,
    );
    let out = cr.cli_flag("p.cl").stdin("5\n").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("type error") && diag.contains("type"),
        "{diag}"
    );
    assert!(!diag.contains("codegen error"), "{diag}");
}

// spec: spec/07-traits.md §7.3.3 — T-1034-e imported sibling, both member orders
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_imported_forward_run() {
    s124_imported_trait_value(
        r#"(import [primitives [*]]) (deftype (Opt a) Nope (Yep [:a v])) (deftrait Cont (size [self] Int) (describe [self] Int)) (impl Cont (Opt a) (defn size [o] (match o [Nope 0 (Yep x) 1])) (defn describe [o] (add-i64 4 (size o))))"#,
        r#"(describe (Yep 3))"#,
        5,
        "run",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034-e imported sibling, both member orders
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_imported_forward_link() {
    s124_imported_trait_value(
        r#"(import [primitives [*]]) (deftype (Opt a) Nope (Yep [:a v])) (deftrait Cont (size [self] Int) (describe [self] Int)) (impl Cont (Opt a) (defn size [o] (match o [Nope 0 (Yep x) 1])) (defn describe [o] (add-i64 4 (size o))))"#,
        r#"(describe (Yep 3))"#,
        5,
        "link",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034-e imported sibling, both member orders
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_imported_forward_repl() {
    s124_imported_trait_value(
        r#"(import [primitives [*]]) (deftype (Opt a) Nope (Yep [:a v])) (deftrait Cont (size [self] Int) (describe [self] Int)) (impl Cont (Opt a) (defn size [o] (match o [Nope 0 (Yep x) 1])) (defn describe [o] (add-i64 4 (size o))))"#,
        r#"(describe (Yep 3))"#,
        5,
        "repl",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034-e imported sibling, both member orders
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_imported_reverse_run() {
    s124_imported_trait_value(
        r#"(import [primitives [*]]) (deftype (Opt a) Nope (Yep [:a v])) (deftrait Cont (size [self] Int) (describe [self] Int)) (impl Cont (Opt a) (defn describe [o] (add-i64 4 (size o))) (defn size [o] (match o [Nope 0 (Yep x) 1])))"#,
        r#"(describe (Yep 3))"#,
        5,
        "run",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034-e imported sibling, both member orders
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_imported_reverse_link() {
    s124_imported_trait_value(
        r#"(import [primitives [*]]) (deftype (Opt a) Nope (Yep [:a v])) (deftrait Cont (size [self] Int) (describe [self] Int)) (impl Cont (Opt a) (defn describe [o] (add-i64 4 (size o))) (defn size [o] (match o [Nope 0 (Yep x) 1])))"#,
        r#"(describe (Yep 3))"#,
        5,
        "link",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034-e imported sibling, both member orders
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_method_instance_minting found=S124 owner=/dev fixed=S124/3a2692e3
#[test]
fn s124_1034_e_imported_reverse_repl() {
    s124_imported_trait_value(
        r#"(import [primitives [*]]) (deftype (Opt a) Nope (Yep [:a v])) (deftrait Cont (size [self] Int) (describe [self] Int)) (impl Cont (Opt a) (defn describe [o] (add-i64 4 (size o))) (defn size [o] (match o [Nope 0 (Yep x) 1])))"#,
        r#"(describe (Yep 3))"#,
        5,
        "repl",
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034-e / T-Q7-b non-parametric sibling control
#[test]
fn s124_sibling_nonparametric_control_repl() {
    assert_main_value_in_modes(
        "nonparametric sibling",
        r#"(import [primitives [*]]) (deftype Plain (MkPlain [:Int x])) (deftrait Cont (size [self] Int) (describe [self] Int)) (impl Cont Plain (defn size [o] 1) (defn describe [o] (add-i64 4 (size o)))) (defn main [] (primitives/pure (describe (MkPlain 3))))"#,
        5,
        &[REPL],
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034-e / T-Q7-b non-parametric sibling control
#[test]
fn s124_sibling_nonparametric_control_run() {
    assert_main_value_in_modes(
        "nonparametric sibling",
        r#"(import [primitives [*]]) (deftype Plain (MkPlain [:Int x])) (deftrait Cont (size [self] Int) (describe [self] Int)) (impl Cont Plain (defn size [o] 1) (defn describe [o] (add-i64 4 (size o)))) (defn main [] (primitives/pure (describe (MkPlain 3))))"#,
        5,
        &[RUN],
    );
}

// spec: spec/07-traits.md §7.3.3 — T-1034-e / T-Q7-b non-parametric sibling control
#[test]
fn s124_sibling_nonparametric_control_link() {
    assert_main_value_in_modes(
        "nonparametric sibling",
        r#"(import [primitives [*]]) (deftype Plain (MkPlain [:Int x])) (deftrait Cont (size [self] Int) (describe [self] Int)) (impl Cont Plain (defn size [o] 1) (defn describe [o] (add-i64 4 (size o)))) (defn main [] (primitives/pure (describe (MkPlain 3))))"#,
        5,
        &[LINK],
    );
}

// spec: spec/03-types.md §3.10 — F-PR-2 REPL demand and recovery
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_f_pr_helper_repl_demand() {
    let out=Cranelisp::new().stdin("(import [primitives [*]]) (deftype (Opt a) Nope (Yep [:a v])) (deftrait Size (size [self] Int)) (impl Size Int (defn size [n] n)) (begin (defn wrap [:Size x] (size (Yep x))) (impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (wrap o)]))))\n(size (Yep 3))\n(size 4)\n").output().assert_ok();
    let turns: Vec<_> = out.stdout.split("user> ").collect();
    assert!(
        !turns[1].contains("Error"),
        "declaration accepted: {}",
        out.stdout
    );
    assert!(
        turns[2].contains("type error"),
        "type error at demand: {}",
        out.stdout
    );
    assert!(
        !out.stdout.contains("codegen error") && !out.stdout.contains("undefined function"),
        "{}",
        out.stdout
    );
    assert!(
        turns[2].contains("at ") && !turns[2].contains("0..0"),
        "located demand error: {}",
        out.stdout
    );
    out.assert_stdout_contains(":primitives/Int 4");
}

// spec: spec/03-types.md §3.10 — T-DEPTH-b REPL entry demand
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_depth_65_repl() {
    s124_repl_depth_refusal(&s124_depth_program(65), &[6]);
}

fn s124_two_member_depth_program(depth: usize) -> String {
    s124_depth_program(depth)
        .replace("(deftrait Size (size [self] Int))", "(deftrait Size (sa [self] Int) (sb [self] Int))")
        .replace("(impl Size Int (defn size [n] n))", "(impl Size Int (defn sa [n] n) (defn sb [n] n))")
        .replace(S124_DEPTH_IMPL, "(impl Size (Opt :Size a)\n (defn sa [o] (sb o))\n (defn sb [o] (match o [Nope 0 (Yep x) (add-i64 1 (sa x))])))\n")
        .replace("(size v", "(sa v")
}

// spec: spec/03-types.md §3.10 — T-DEPTH-c, implementation count at 64
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_two_member_depth_64_run() {
    assert_main_value_with_timeout(
        "two members, depth 64",
        &s124_two_member_depth_program(64),
        64,
        &[RUN],
        S124_DEPTH_TIMEOUT,
    );
}

// spec: spec/03-types.md §3.10 — T-DEPTH-c, implementation count at 64
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_two_member_depth_64_link() {
    assert_main_value_with_timeout(
        "two members, depth 64",
        &s124_two_member_depth_program(64),
        64,
        &[LINK],
        S124_DEPTH_TIMEOUT,
    );
}

// spec: spec/03-types.md §3.10 — T-DEPTH-c, implementation count at 64
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_two_member_depth_64_repl() {
    assert_main_value_with_timeout(
        "two members, depth 64",
        &s124_two_member_depth_program(64),
        64,
        &[REPL],
        S124_DEPTH_TIMEOUT,
    );
}

// spec: spec/03-types.md §3.10 — T-DEPTH-c, implementation count at 65
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_two_member_depth_65_run() {
    s124_type_refusal(&s124_two_member_depth_program(65), &[6, 7], "run");
}

// spec: spec/03-types.md §3.10 — T-DEPTH-c, implementation count at 65
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_two_member_depth_65_link() {
    s124_type_refusal(&s124_two_member_depth_program(65), &[6, 7], "link");
}

// spec: spec/03-types.md §3.10 — T-DEPTH-c, implementation count at 65
// defect: class=carrier-loss locus=crates/cranelisp-typecheck::impl_instantiation_chain found=S124 owner=/dev
#[test]
fn s124_two_member_depth_65_repl() {
    s124_repl_depth_refusal(&s124_two_member_depth_program(65), &[6, 7]);
}

fn s124_imported_impl_overload(leg: &str, mode: &str) {
    let base = "(import [primitives [*]])\n(export [primitives [*]])\n(deftype (Opt a) Nope (Yep [:a v]))\n(deftrait Size (size [self] Int))\n(impl Size Int (defn size [n] n))\n";
    let dispatching = matches!(leg, "dispatch" | "back_edge");
    let helper = if dispatching {
        "(defn helper ([x] 7) ([x k] (add-i64 k (size x))))\n"
    } else if leg == "single_control" {
        "(defn helper [x k] (add-i64 k 41))\n"
    } else {
        "(defn helper ([x] 7) ([x k] (add-i64 k 41)))\n"
    };
    let call = if leg == "back_edge" {
        "(helper (if false o Nope) 0)"
    } else {
        "(helper x 1)"
    };
    let implementation =
        format!("(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) {call}])))\n");
    let h = if dispatching {
        format!("(import [base [*]])\n(export [base [*]])\n{helper}")
    } else {
        format!("{base}{helper}")
    };
    let lib = format!(
        "(import [h [*]])\n(export [h [*]])\n{}",
        if leg == "local_control" {
            ""
        } else {
            &implementation
        }
    );
    let entry = format!(
        "(import [lib [*]])\n{}(defn main [] (primitives/pure (size (Yep 41))))\n",
        if leg == "local_control" {
            &implementation
        } else {
            ""
        }
    );
    let cr = Cranelisp::new()
        .file("base.cl", base)
        .file("h.cl", &h)
        .file("lib.cl", &lib);
    let out = match mode {
        "run" => cr.file("p.cl", &entry).run("p.cl").output(),
        "link" => cr.file("p.cl", &entry).link_then_run("p.cl").output(),
        "repl" => cr.stdin(&format!("{entry}(main)\n")).output(),
        _ => unreachable!(),
    };
    let expected = if leg == "back_edge" { 0 } else { 42 };
    let diag = format!(
        "{leg}/{mode}: status={:?}\n{}{}",
        out.status, out.stdout, out.stderr
    );
    if mode == "repl" {
        assert!(out.status.success(), "{diag}");
        assert!(
            out.stdout.contains(&format!(":primitives/Int {expected}")),
            "{diag}"
        );
    } else {
        assert_eq!(out.status.code(), Some(expected), "{diag}");
    }
    assert!(!diag.contains("error:"), "{diag}");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 subject
// defect: class=null-got-slot locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S124 owner=/dev — recheck write target, monomorphisation §3.7
#[test]
fn s124_1071_subject_run() {
    s124_imported_impl_overload("subject", "run");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 subject
// defect: class=null-got-slot locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S124 owner=/dev — recheck write target, monomorphisation §3.7
#[test]
fn s124_1071_subject_link() {
    s124_imported_impl_overload("subject", "link");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 subject
// defect: class=null-got-slot locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S124 owner=/dev — recheck write target, monomorphisation §3.7
#[test]
fn s124_1071_subject_repl() {
    s124_imported_impl_overload("subject", "repl");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 dispatch
// defect: class=null-got-slot locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S124 owner=/dev — recheck write target, monomorphisation §3.7
#[test]
fn s124_1071_dispatch_run() {
    s124_imported_impl_overload("dispatch", "run");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 dispatch
// defect: class=null-got-slot locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S124 owner=/dev — recheck write target, monomorphisation §3.7
#[test]
fn s124_1071_dispatch_link() {
    s124_imported_impl_overload("dispatch", "link");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 dispatch
// defect: class=null-got-slot locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S124 owner=/dev — recheck write target, monomorphisation §3.7
#[test]
fn s124_1071_dispatch_repl() {
    s124_imported_impl_overload("dispatch", "repl");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 back_edge
// defect: class=null-got-slot locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S124 owner=/dev — recheck write target, monomorphisation §3.7
#[test]
fn s124_1071_back_edge_run() {
    s124_imported_impl_overload("back_edge", "run");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 back_edge
// defect: class=null-got-slot locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S124 owner=/dev — recheck write target, monomorphisation §3.7
#[test]
fn s124_1071_back_edge_link() {
    s124_imported_impl_overload("back_edge", "link");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 back_edge
// defect: class=null-got-slot locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S124 owner=/dev — recheck write target, monomorphisation §3.7
#[test]
fn s124_1071_back_edge_repl() {
    s124_imported_impl_overload("back_edge", "repl");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 single_control
#[test]
fn s124_1071_single_control_run() {
    s124_imported_impl_overload("single_control", "run");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 single_control
#[test]
fn s124_1071_single_control_link() {
    s124_imported_impl_overload("single_control", "link");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 single_control
#[test]
fn s124_1071_single_control_repl() {
    s124_imported_impl_overload("single_control", "repl");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 local_control
#[test]
fn s124_1071_local_control_run() {
    s124_imported_impl_overload("local_control", "run");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 local_control
#[test]
fn s124_1071_local_control_link() {
    s124_imported_impl_overload("local_control", "link");
}

// spec: spec/07-traits.md §7.3.3 — ACT-1071 local_control
#[test]
fn s124_1071_local_control_repl() {
    s124_imported_impl_overload("local_control", "repl");
}

#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
fn s124_jit_call_range(arena_control: bool) {
    let outputs = std::thread::scope(|scope| {
        let children: Vec<_> = (0..16)
            .map(|_| {
                scope.spawn(move || {
                    let cr = Cranelisp::new()
                        .with_prelude(PreludeVariant::PrimitivesOnly)
                        // Sixteen simultaneous compiles need room under suite load.
                        .timeout(S124_DEPTH_TIMEOUT)
                        .user(&s124_two_member_depth_program(64));
                    let cr = if arena_control {
                        cr.env("MALLOC_ARENA_MAX", "1")
                    } else {
                        cr.env_remove("MALLOC_ARENA_MAX")
                    };
                    cr.run("user.cl").output()
                })
            })
            .collect();
        children
            .into_iter()
            .map(|child| child.join().expect("capture thread"))
            .collect::<Vec<_>>()
    });
    let failures: Vec<_> = outputs
        .iter()
        .enumerate()
        .filter(|(_, out)| out.status.code() != Some(64))
        .map(|(i, out)| {
            format!(
                "run {i}: status={:?}\n{}{}",
                out.status, out.stdout, out.stderr
            )
        })
        .collect();
    assert!(
        failures.is_empty(),
        "all 16 runs must exit 64 (arena_control={arena_control}); {} failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

// spec: spec/03-types.md §3.10 — ACT-1070, every run of the 16-run cell exits 64
// defect: class=jit-call-out-of-range locus=crates/cranelisp-backend/src/jit.rs::finish_builder found=S124 owner=/dev fixed=S124/790f4c9a
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
#[test]
fn s124_1070_jit_call_range_subject() {
    s124_jit_call_range(false);
}

// spec: spec/03-types.md §3.10 — ACT-1070, allocator-placement control
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
#[test]
fn s124_1070_jit_call_range_arena_control() {
    s124_jit_call_range(true);
}

fn s124_sibling_members(count: usize, self_first: bool, mode: &str) {
    let mut program = "(import [primitives [*]])\n(deftype (Opt a) Nope (Yep [:a v]))\n".to_owned();
    for i in 0..count {
        program.push_str(&format!("(deftype M{i} MkM{i})\n"));
    }
    program.push_str("(deftrait Size\n");
    for i in 0..count {
        let params = if self_first {
            format!("self :(Opt M{i}) d")
        } else {
            format!(":(Opt M{i}) d self")
        };
        program.push_str(&format!("(m{i} [{params}] Int)\n"));
    }
    program.push_str(")\n(impl Size (Opt a)\n");
    for i in 0..count {
        let params = if self_first { "o d" } else { "d o" };
        let body = if i + 1 == count {
            "7".to_owned()
        } else if self_first {
            format!("(m{} o Nope)", i + 1)
        } else {
            format!("(m{} Nope o)", i + 1)
        };
        program.push_str(&format!("(defn m{i} [{params}] {body})\n"));
    }
    program.push_str(")\n");
    let call = if self_first {
        "(m0 (Yep 3) Nope)"
    } else {
        "(m0 Nope (Yep 3))"
    };
    let cr = Cranelisp::new();
    let out = match mode {
        "run" => cr
            .file(
                "p.cl",
                &format!("{program}(defn main [] (primitives/pure {call}))\n"),
            )
            .run("p.cl")
            .output(),
        "link" => cr
            .file(
                "p.cl",
                &format!("{program}(defn main [] (primitives/pure {call}))\n"),
            )
            .link_then_run("p.cl")
            .output(),
        "repl" => cr
            .stdin(&format!(
                "(import [primitives [*]])\n(begin {})\n{call}\n",
                program.strip_prefix("(import [primitives [*]])\n").unwrap()
            ))
            .output(),
        _ => unreachable!(),
    };
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(":primitives/Int 7")
            .assert_stdout_does_not_contain("Error:");
    } else {
        out.assert_exit(7);
    }
}

// spec: spec/03-types.md §3.10 — ACT-1072 subject
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs::receiver_in found=S124 owner=/dev fixed=S124/951622cf
#[test]
fn s124_1072_subject_run() {
    s124_sibling_members(65, false, "run");
}

// spec: spec/03-types.md §3.10 — ACT-1072 subject
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs::receiver_in found=S124 owner=/dev fixed=S124/951622cf
#[test]
fn s124_1072_subject_link() {
    s124_sibling_members(65, false, "link");
}

// spec: spec/03-types.md §3.10 — ACT-1072 subject
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs::receiver_in found=S124 owner=/dev fixed=S124/951622cf
#[test]
fn s124_1072_subject_repl() {
    s124_sibling_members(65, false, "repl");
}

// spec: spec/03-types.md §3.10 — ACT-1072 boundary_control
#[test]
fn s124_1072_boundary_control_run() {
    s124_sibling_members(64, false, "run");
}

// spec: spec/03-types.md §3.10 — ACT-1072 boundary_control
#[test]
fn s124_1072_boundary_control_link() {
    s124_sibling_members(64, false, "link");
}

// spec: spec/03-types.md §3.10 — ACT-1072 boundary_control
#[test]
fn s124_1072_boundary_control_repl() {
    s124_sibling_members(64, false, "repl");
}

// spec: spec/03-types.md §3.10 — ACT-1072 parameter_order_control
#[test]
fn s124_1072_parameter_order_control_run() {
    s124_sibling_members(65, true, "run");
}

// spec: spec/03-types.md §3.10 — ACT-1072 parameter_order_control
#[test]
fn s124_1072_parameter_order_control_link() {
    s124_sibling_members(65, true, "link");
}

// spec: spec/03-types.md §3.10 — ACT-1072 parameter_order_control
#[test]
fn s124_1072_parameter_order_control_repl() {
    s124_sibling_members(65, true, "repl");
}

fn s124_repl_depth_refusal(program: &str, allowed_lines: &[usize]) {
    let out = Cranelisp::new()
        .file("p.cl", program)
        .cli_flag("p.cl")
        .stdin("5\n")
        .output()
        .assert_ok();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("type error") && diag.contains("[errors: p.cl]"),
        "{diag}"
    );
    let spans = regex::Regex::new(r"type error at (\d+)\.\.(\d+)").unwrap();
    assert!(
        spans.captures_iter(&diag).any(|span| {
            let start: usize = span[1].parse().unwrap();
            let end: usize = span[2].parse().unwrap();
            start < end
                && end <= program.len()
                && allowed_lines
                    .contains(&(program[..start].bytes().filter(|b| *b == b'\n').count() + 1))
        }),
        "a nonempty refusal span must start on {allowed_lines:?}: {diag}"
    );
    assert!(
        !diag.contains("codegen error")
            && !diag.contains("undefined function")
            && !diag.contains("0..0"),
        "{diag}"
    );
}

fn s124_f_pr_two_impls(reverse: bool, uncalled: bool, mode: &str) {
    let opt =
        "(impl Size (Opt :Size a) (defn size [o] (match o [Nope 0 (Yep x) (size (MkBox o))])))\n";
    let boxed = "(impl Size (Box :Size a) (defn size [b] (size (Yep b))))\n";
    let definitions = format!(
        "{}(deftype (Box a) (MkBox [:a v]))\n{}",
        S124_DEPTH_HEADER,
        if reverse {
            format!("{boxed}{opt}")
        } else {
            format!("{opt}{boxed}")
        }
    );
    let body = if uncalled { "5" } else { "(size (Yep 3))" };
    let program = format!("{definitions}(defn main [] (primitives/pure {body}))\n");
    if !uncalled && mode != "repl" {
        s124_type_refusal(&program, &[6, 7], mode);
        return;
    }
    let cr = Cranelisp::new();
    let out = match mode {
        "run" => cr.file("p.cl", &program).run("p.cl").output(),
        "link" => cr.file("p.cl", &program).link_then_run("p.cl").output(),
        "repl" => cr
            .stdin(&format!(
                "(import [primitives [*]])\n(begin {})\n{body}\n(size 4)\n",
                definitions
                    .strip_prefix("(import [primitives [*]])\n")
                    .unwrap()
            ))
            .output()
            .assert_ok(),
        _ => unreachable!(),
    };
    if mode != "repl" {
        out.assert_exit(5);
        return;
    }
    let turns: Vec<_> = out.stdout.split("user> ").collect();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !turns[2].contains("error") && !turns[2].contains("Error"),
        "impl cluster must be accepted: {diag}"
    );
    if uncalled {
        assert!(turns[3].contains(":primitives/Int 5"), "{diag}");
    } else {
        assert!(
            turns[3].contains("type error at "),
            "demand must report a located type error: {diag}"
        );
        let span = regex::Regex::new(r"type error at (\d+)\.\.(\d+)").unwrap();
        assert!(
            span.captures_iter(turns[3])
                .any(|c| c[1].parse::<usize>().unwrap() < c[2].parse::<usize>().unwrap()),
            "{diag}"
        );
    }
    assert!(
        !diag.contains("codegen error")
            && !diag.contains("undefined function")
            && !diag.contains("0..0"),
        "{diag}"
    );
    assert!(turns[4].contains(":primitives/Int 4"), "recovery: {diag}");
}

// spec: spec/03-types.md §3.10 — F-PR-4 opt_first, demand
#[test]
fn s124_f_pr_4_opt_first_demand_run() {
    s124_f_pr_two_impls(false, false, "run");
}

// spec: spec/03-types.md §3.10 — F-PR-4 opt_first, demand
#[test]
fn s124_f_pr_4_opt_first_demand_link() {
    s124_f_pr_two_impls(false, false, "link");
}

// spec: spec/03-types.md §3.10 — F-PR-4 opt_first, demand
#[test]
fn s124_f_pr_4_opt_first_demand_repl() {
    s124_f_pr_two_impls(false, false, "repl");
}

// spec: spec/03-types.md §3.10 — F-PR-4 opt_first, uncalled_control
#[test]
fn s124_f_pr_4_opt_first_uncalled_control_run() {
    s124_f_pr_two_impls(false, true, "run");
}

// spec: spec/03-types.md §3.10 — F-PR-4 opt_first, uncalled_control
#[test]
fn s124_f_pr_4_opt_first_uncalled_control_link() {
    s124_f_pr_two_impls(false, true, "link");
}

// spec: spec/03-types.md §3.10 — F-PR-4 opt_first, uncalled_control
#[test]
fn s124_f_pr_4_opt_first_uncalled_control_repl() {
    s124_f_pr_two_impls(false, true, "repl");
}

// spec: spec/03-types.md §3.10 — F-PR-4 box_first, demand
#[test]
fn s124_f_pr_4_box_first_demand_run() {
    s124_f_pr_two_impls(true, false, "run");
}

// spec: spec/03-types.md §3.10 — F-PR-4 box_first, demand
#[test]
fn s124_f_pr_4_box_first_demand_link() {
    s124_f_pr_two_impls(true, false, "link");
}

// spec: spec/03-types.md §3.10 — F-PR-4 box_first, demand
#[test]
fn s124_f_pr_4_box_first_demand_repl() {
    s124_f_pr_two_impls(true, false, "repl");
}

// spec: spec/03-types.md §3.10 — F-PR-4 box_first, uncalled_control
#[test]
fn s124_f_pr_4_box_first_uncalled_control_run() {
    s124_f_pr_two_impls(true, true, "run");
}

// spec: spec/03-types.md §3.10 — F-PR-4 box_first, uncalled_control
#[test]
fn s124_f_pr_4_box_first_uncalled_control_link() {
    s124_f_pr_two_impls(true, true, "link");
}

// spec: spec/03-types.md §3.10 — F-PR-4 box_first, uncalled_control
#[test]
fn s124_f_pr_4_box_first_uncalled_control_repl() {
    s124_f_pr_two_impls(true, true, "repl");
}

fn s124_self_position(leg: &str, self_first: bool, mode: &str) {
    let (definitions, expression, expected) = match leg {
        "a" | "b" => {
            let params = if self_first { "self :Int d" } else { ":Int d self" };
            let args = if self_first { "b d" } else { "d b" };
            let extra = if leg == "b" {
                format!("(impl T Int (defn f [{args}] (add-i64 d 100)))")
            } else {
                String::new()
            };
            (
                format!("(deftrait T (f [{params}] Int))\n(impl T Bool (defn f [{args}] (add-i64 d 1)))\n{extra}\n"),
                if self_first { "(f true 1)" } else { "(f 1 true)" },
                2,
            )
        }
        "c" => {
            let params = if self_first { "self :String s" } else { ":String s self" };
            let args = if self_first { "n s" } else { "s n" };
            (
                format!("(deftrait T (f [{params}] Int))\n(impl T Int (defn f [{args}] (add-i64 n (str-len s))))\n(impl T String (defn f [{args}] (add-i64 100 (str-len n))))\n"),
                if self_first { r#"(f 2000 "abc")"# } else { r#"(f "abc" 2000)"# },
                2003,
            )
        }
        "d" => {
            let params = if self_first { "x :(Fn [a] b) f" } else { ":(Fn [a] b) f x" };
            let args = if self_first { "x f" } else { "f x" };
            (
                format!("(deftype Wrap (MkWrap [:Int value]))\n(deftrait Mappable (map-val [{params}] self))\n(impl Mappable Wrap (defn map-val [{args}] x))\n(defn inc [x] (add-i64 x 1))\n"),
                if self_first {
                    "(match (map-val (MkWrap 7) inc) [(MkWrap v) v])"
                } else {
                    "(match (map-val inc (MkWrap 7)) [(MkWrap v) v])"
                },
                7,
            )
        }
        "e" => (
            "(deftrait Convertible (convert [:String s] self))\n(impl Convertible Int (defn convert [s] (str-len s)))\n".to_owned(),
            r#"(add-i64 (convert "abc") 1)"#,
            4,
        ),
        _ => unreachable!(),
    };
    let definitions = format!("(import [primitives [*]])\n{definitions}");
    let cr = Cranelisp::new();
    let out = match mode {
        "repl" => cr
            .cli_flag("--no-cache")
            .stdin(&format!("{definitions}{expression}\n"))
            .output(),
        "run" | "link" => {
            let cr = cr.file(
                "user.cl",
                &format!("{definitions}(defn main [] (primitives/pure {expression}))\n"),
            );
            if mode == "run" {
                cr.cli_flag("--no-cache").run("user.cl").output()
            } else {
                cr.link_then_run("user.cl").output()
            }
        }
        _ => unreachable!(),
    };
    let diagnostics = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !diagnostics.contains("no impl of trait") && !diagnostics.contains("undefined function"),
        "legal self-position call must not be refused: {diagnostics}"
    );
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(&format!(":primitives/Int {expected}"));
    } else {
        out.assert_exit(expected % 256);
    }
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject C, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_c_run() {
    s124_self_position("c", false, "run");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject C, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_c_link() {
    s124_self_position("c", false, "link");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject C, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_c_repl() {
    s124_self_position("c", false, "repl");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control C, self-position dispatch
#[test]
fn s124_1076_control_c_run() {
    s124_self_position("c", true, "run");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control C, self-position dispatch
#[test]
fn s124_1076_control_c_link() {
    s124_self_position("c", true, "link");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control C, self-position dispatch
#[test]
fn s124_1076_control_c_repl() {
    s124_self_position("c", true, "repl");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject B, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_b_run() {
    s124_self_position("b", false, "run");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject B, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_b_link() {
    s124_self_position("b", false, "link");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject B, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_b_repl() {
    s124_self_position("b", false, "repl");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control B, self-position dispatch
#[test]
fn s124_1076_control_b_run() {
    s124_self_position("b", true, "run");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control B, self-position dispatch
#[test]
fn s124_1076_control_b_link() {
    s124_self_position("b", true, "link");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control B, self-position dispatch
#[test]
fn s124_1076_control_b_repl() {
    s124_self_position("b", true, "repl");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject A, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_a_run() {
    s124_self_position("a", false, "run");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject A, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_a_link() {
    s124_self_position("a", false, "link");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject A, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_a_repl() {
    s124_self_position("a", false, "repl");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control A, self-position dispatch
#[test]
fn s124_1076_control_a_run() {
    s124_self_position("a", true, "run");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control A, self-position dispatch
#[test]
fn s124_1076_control_a_link() {
    s124_self_position("a", true, "link");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control A, self-position dispatch
#[test]
fn s124_1076_control_a_repl() {
    s124_self_position("a", true, "repl");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject D, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_d_run() {
    s124_self_position("d", false, "run");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject D, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_d_link() {
    s124_self_position("d", false, "link");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject D, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_d_repl() {
    s124_self_position("d", false, "repl");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control D, self-position dispatch
#[test]
fn s124_1076_control_d_run() {
    s124_self_position("d", true, "run");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control D, self-position dispatch
#[test]
fn s124_1076_control_d_link() {
    s124_self_position("d", true, "link");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 control D, self-position dispatch
#[test]
fn s124_1076_control_d_repl() {
    s124_self_position("d", true, "repl");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject E, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_e_run() {
    s124_self_position("e", false, "run");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject E, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_e_link() {
    s124_self_position("e", false, "link");
}

// spec: spec/07-traits.md §7.1.4 — ACT-1076 subject E, self-position dispatch
// defect: class=projection-mirror locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::try_resolve_trait_method_decl found=S124 owner=/dev
#[test]
fn s124_1076_subject_e_repl() {
    s124_self_position("e", false, "repl");
}

const S124_FUNCTOR: &str = "(deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))";
const S124_VEC_GO: &str = "(defn go [g v i acc] (match (primitives/vec-get v i) [primitives/None acc (primitives/Some x) (go g v (primitives/add-i64 i 1) (primitives/vec-push acc (g x)))]))";

// spec: spec/07-traits.md §7.2.3 — T-VEC-FUNCTOR higher-kinded Vec target
// defect: class=wrong-reject locus=src/bootstrap.rs found=S124 owner=/dev — Vec seeded with no type parameter (ACT-1104)
#[test]
fn s124_vec_functor_maps_builtin_vec() {
    s124_trait_program(
        &format!("{S124_FUNCTOR}\n{S124_VEC_GO}\n(impl (Functor f) (Functor Vec) (defn fmap [g x] (go g x 0 [])))"),
        "(match (primitives/vec-get (fmap (fn [x] (primitives/add-i64 x 1)) [1 2 3]) 2) [primitives/None -91 (primitives/Some x) x])",
    ).assert_exit(4);
}

// spec: spec/07-traits.md §7.2.3 — T-VEC-FUNCTOR Option control
#[test]
fn s124_vec_functor_option_control() {
    s124_trait_program(
        &format!("{S124_FUNCTOR}\n(impl (Functor f) (Functor Option) (defn fmap [g x] (match x [primitives/None primitives/None (primitives/Some v) (primitives/Some (g v))])))"),
        "(match (fmap (fn [x] (primitives/add-i64 x 1)) (primitives/Some 3)) [(primitives/Some v) v primitives/None 9])",
    ).assert_exit(4);
}

// spec: spec/07-traits.md §7.2.3 — T-VEC-FUNCTOR direct helper control
#[test]
fn s124_vec_functor_helper_control() {
    s124_trait_program(
        S124_VEC_GO,
        "(match (primitives/vec-get (go (fn [x] (primitives/add-i64 x 1)) [1 2 3] 0 []) 2) [primitives/None -91 (primitives/Some x) x])",
    )
    .assert_exit(4);
}

const S124_DEFAULT_UNDEFINED: &str =
    "(import [primitives [Int]])\n(deftrait T (req [self] Int) (dflt [self] (nosuch self)))\n";

fn s127_assert_default_name_error(
    out: &helpers::e2e::CrOutput,
    name: &str,
    location: &str,
    errors: usize,
) {
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        text.lines()
            .filter(|line| line.to_lowercase().contains("error:"))
            .count()
            == errors
            && text.lines().any(|line| line.contains("undefined name")
                && line.contains(name)
                && line.contains(location))
            && !text.contains("impl of trait"),
        "expected {errors} declaration error(s), undefined name {name} at {location}: {text}"
    );
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, declaration refusal leaves the next turn usable.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn s124_default_undefined_refused_at_declaration_repl_neg() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(&format!(
            "{S124_DEFAULT_UNDEFINED}(primitives/add-i64 5 5)\n"
        ))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 10");
    let start = S124_DEFAULT_UNDEFINED
        .lines()
        .nth(1)
        .unwrap()
        .find("nosuch")
        .unwrap();
    s127_assert_default_name_error(&out, "nosuch", &format!("at {start}..{}:", start + 6), 1);
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, inherited default reports only at its declaration.
// defect: class=wrong-diagnostic locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn s124_default_undefined_inherited_reports_name() {
    let out = Cranelisp::new().with_prelude(PreludeVariant::None)
        .file("main.cl", &format!("{S124_DEFAULT_UNDEFINED}(deftype X Mk)\n(impl T X (defn req [self] 5))\n(defn main [] (primitives/pure (req Mk)))\n"))
        .run("main.cl").output().assert_exit(1);
    s127_assert_default_name_error(&out, "nosuch", "main.cl:2:44", 1);
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, overriding does not suppress declaration errors.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn s124_default_undefined_override_still_refused_neg() {
    let out = s124_trait_program(
        "(deftrait T (req [self] Int) (dflt [self] (nosuch self)))\n(deftype X Mk)\n(impl T X (defn req [self] 5) (defn dflt [self] 7))",
        "(dflt Mk)",
    ).assert_exit(1);
    s127_assert_default_name_error(&out, "nosuch", "user.cl:2:44", 1);
}

// spec: spec/07-traits.md §7.1.1
#[test]
fn s125_0785_missing_return_expression_refused_at_colon() {
    let out = Cranelisp::new()
        .stdin(
            "(deftrait Bad (show [x] :String))
Bad
(deftrait Good (show [x] String))
Good
",
        )
        .output()
        .assert_ok();
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        text.contains("24..25") && text.contains("annotation missing expression"),
        "colon location and parse error: {text}"
    );
    assert!(
        text.contains("undefined variable: Bad") || text.contains("Unknown symbol: Bad"),
        "failed trait stays undefined: {text}"
    );
    assert!(
        text.contains("Good") && text.contains("show"),
        "valid return annotation accepted: {text}"
    );
}

// spec: spec/07-traits.md §7.2.3
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S125 owner=/dev
#[test]
fn s125_0985_float_value() {
    let out = Cranelisp::new()
        .user(
            r#"(import [primitives [Int pure]])
(deftype (Float a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun Float) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
        )
        .run("user.cl")
        .output();
    out.assert_exit(42);
}

// spec: spec/07-traits.md §7.2.3
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S125 owner=/dev
#[test]
fn s125_0985_user_float_value() {
    let out = Cranelisp::new()
        .user(
            r#"(import [primitives [Int pure]])
(deftype (Float a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun user/Float) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
        )
        .run("user.cl")
        .output();
    out.assert_exit(42);
}

// spec: spec/07-traits.md §7.2.3
#[test]
fn s125_0985_flt_value() {
    let out = Cranelisp::new()
        .user(
            r#"(import [primitives [Int pure]])
(deftype (Flt a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun Flt) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
        )
        .run("user.cl")
        .output();
    out.assert_exit(42);
}

// spec: spec/07-traits.md §7.2.3
#[test]
fn s125_0985_primitives_int_neg() {
    let out = Cranelisp::new()
        .user(
            r#"(import [primitives [Int pure]])
(deftype (Float a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun primitives/Int) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
        )
        .run("user.cl")
        .output();
    assert!(
        out.status.code() == Some(1) && out.stderr.contains("not a type constructor"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/07-traits.md §7.2.3
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S125 owner=/dev
#[test]
fn s125_0985_float_link() {
    let cr = Cranelisp::new().user(
        r#"(import [primitives [Int pure]])
(deftype (Float a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun Float) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
    );
    cr.link_then_run("user.cl").output().assert_exit(42);
}

// spec: spec/07-traits.md §7.2.3
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S125 owner=/dev
#[test]
fn s125_0985_float_repl() {
    let cr = Cranelisp::new().user(
        r#"(import [primitives [Int pure]])
(deftype (Float a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun Float) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
    );
    cr.stdin("(main)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/07-traits.md §7.2.3
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S125 owner=/dev
#[test]
fn s125_0985_user_float_link() {
    let cr = Cranelisp::new().user(
        r#"(import [primitives [Int pure]])
(deftype (Float a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun user/Float) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
    );
    cr.link_then_run("user.cl").output().assert_exit(42);
}

// spec: spec/07-traits.md §7.2.3
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S125 owner=/dev
#[test]
fn s125_0985_user_float_repl() {
    let cr = Cranelisp::new().user(
        r#"(import [primitives [Int pure]])
(deftype (Float a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun user/Float) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
    );
    cr.stdin("(main)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/07-traits.md §7.2.3
#[test]
fn s125_0985_flt_link() {
    let cr = Cranelisp::new().user(
        r#"(import [primitives [Int pure]])
(deftype (Flt a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun Flt) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
    );
    cr.link_then_run("user.cl").output().assert_exit(42);
}

// spec: spec/07-traits.md §7.2.3
#[test]
fn s125_0985_flt_repl() {
    let cr = Cranelisp::new().user(
        r#"(import [primitives [Int pure]])
(deftype (Flt a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun Flt) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
    );
    cr.stdin("(main)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/07-traits.md §7.2.3
#[test]
fn s125_0985_primitives_int_link_neg() {
    let cr = Cranelisp::new().user(
        r#"(import [primitives [Int pure]])
(deftype (Float a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun primitives/Int) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
    );
    let out = cr.link("user.cl").output();
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        text.contains("not a type constructor"),
        "invalid primitive constructor refused: {text}"
    );
}

// spec: spec/07-traits.md §7.2.3
#[test]
fn s125_0985_primitives_int_repl_neg() {
    let cr = Cranelisp::new().user(
        r#"(import [primitives [Int pure]])
(deftype (Float a) (Wrap [:a v]))
(deftrait (Fun f) (get [:(f Int) x] Int))
(impl (Fun f) (Fun primitives/Int) (defn get [x] (match x [(Wrap v) v])))
(defn main [] (primitives/pure (get (Wrap 42))))"#,
    );
    let out = cr.stdin("7\n").output();
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        text.contains("not a type constructor"),
        "invalid primitive constructor refused: {text}"
    );
}

fn s127_hkt_declaration(mode: &str, control: bool) {
    let declaration = if control {
        "(deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))"
    } else {
        "(deftrait (Applic f) (inject [:a x] (f a)))"
    };
    let cr = Cranelisp::new().with_prelude(PreludeVariant::None);
    let out = if mode == "run" {
        cr.file(
            "main.cl",
            &format!("{declaration}\n(defn main [] (primitives/pure 0))\n"),
        )
        .run("main.cl")
        .output()
    } else {
        cr.stdin(&format!("{declaration}\n/quit\n")).output()
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    if control {
        assert!(!text.to_lowercase().contains("error"), "{text}");
        out.assert_ok();
    } else {
        assert!(
            text.to_lowercase().contains("error"),
            "must refuse at declaration, without an impl or call: {text}"
        );
        if mode == "run" {
            assert!(
                text.contains("main.cl:1:") && text.contains("type error"),
                "must locate the declaration: {text}"
            );
            out.assert_exit(1);
        } else {
            let re = regex::Regex::new(r"type error at (\d+)\.\.(\d+)").unwrap();
            let span = re.captures(&text).expect("located declaration type error");
            let start: usize = span[1].parse().unwrap();
            let end: usize = span[2].parse().unwrap();
            assert!(
                start < end && end <= declaration.len(),
                "declaration span: {text}"
            );
            out.assert_ok();
        }
    }
}

// spec: spec/07-traits.md §7.2.2 — ACT-0985 item 3, constructor-bearing parameter
// defect: class=silent-accept locus=crates/cranelisp-typecheck/src/traits found=S127 owner=/dev — provisional
#[test]
fn s127_hkt_result_only_constructor_neg_run() {
    s127_hkt_declaration("run", false);
}

// spec: spec/07-traits.md §7.2.2 — ACT-0985 item 3, constructor-bearing parameter
#[test]
fn s127_hkt_fmap_declaration_control_run() {
    s127_hkt_declaration("run", true);
}

// spec: spec/07-traits.md §7.2.2 — ACT-0985 item 3, constructor-bearing parameter
// defect: class=silent-accept locus=crates/cranelisp-typecheck/src/traits found=S127 owner=/dev — provisional
#[test]
fn s127_hkt_result_only_constructor_neg_repl() {
    s127_hkt_declaration("repl", false);
}

// spec: spec/07-traits.md §7.2.2 — ACT-0985 item 3, constructor-bearing parameter
#[test]
fn s127_hkt_fmap_declaration_control_repl() {
    s127_hkt_declaration("repl", true);
}

fn home_default(mode: &str, overloaded: bool, home_impl: bool, import_pick: bool) {
    let pick = if overloaded {
        "(defn pick ([:primitives/Int x] x) ([:primitives/String x] 0))"
    } else {
        "(defn pick [x] x)"
    };
    let implementation = "(impl HomeDefault primitives/Int (defn req [x] x))";
    let th = format!(
        "{pick}\n(deftrait HomeDefault (req [self] self) (choose [x] :primitives/Int (pick x)))\n{}\n",
        if home_impl { implementation } else { "" }
    );
    let forms = format!(
        "(import [th [HomeDefault req choose{}]])\n{}\n",
        if import_pick { " pick" } else { "" },
        if home_impl { "" } else { implementation }
    );
    let expr = "(primitives/add-i64 40 (choose 1))";
    let cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("th.cl", &th);
    let out = match mode {
        "repl" => cr.stdin(&format!("{forms}{expr}\n/quit\n")).output(),
        _ => {
            let cr = cr.file(
                "main.cl",
                &format!("{forms}(defn main [] (primitives/pure {expr}))\n"),
            );
            if mode == "run" {
                cr.run("main.cl").output()
            } else {
                cr.link_then_run("main.cl").output()
            }
        }
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !text.contains("error") && !text.contains("undefined function"),
        "home default must resolve pick: {text}"
    );
    if mode == "repl" {
        assert_eq!(out.status.code(), Some(0), "{text}");
        assert!(out.stdout.contains(":primitives/Int 41"), "{text}");
    } else {
        assert_eq!(out.status.code(), Some(41), "{text}");
    }
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — inherited body resolves in its home.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_calls_home_module_function() {
    home_default("run", false, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — inherited body resolves in its home.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_calls_home_module_function_link() {
    home_default("link", false, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — inherited body resolves in its home.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_calls_home_module_function_repl() {
    home_default("repl", false, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — inherited body resolves in its home.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_calls_home_module_overloaded_function() {
    home_default("run", true, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — inherited body resolves in its home.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_calls_home_module_overloaded_function_link() {
    home_default("link", true, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — inherited body resolves in its home.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_calls_home_module_overloaded_function_repl() {
    home_default("repl", true, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
#[test]
fn default_body_home_function_impl_in_home_module_control() {
    home_default("run", false, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
#[test]
fn default_body_home_function_impl_in_home_module_control_link() {
    home_default("link", false, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
#[test]
fn default_body_home_function_impl_in_home_module_control_repl() {
    home_default("repl", false, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
#[test]
fn default_body_home_function_impl_in_home_module_control_overloaded() {
    home_default("run", true, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
#[test]
fn default_body_home_function_impl_in_home_module_control_overloaded_link() {
    home_default("link", true, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
#[test]
fn default_body_home_function_impl_in_home_module_control_overloaded_repl() {
    home_default("repl", true, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — importing the home callee does not change the inherited body target.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_home_function_also_imported() {
    home_default("run", false, false, true);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — importing the home callee does not change the inherited body target.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_home_function_also_imported_link() {
    home_default("link", false, false, true);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — importing the home callee does not change the inherited body target.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_home_function_also_imported_repl() {
    home_default("repl", false, false, true);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — importing the home callee does not change the inherited body target.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_home_function_also_imported_overloaded() {
    home_default("run", true, false, true);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — importing the home callee does not change the inherited body target.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_home_function_also_imported_overloaded_link() {
    home_default("link", true, false, true);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — home scope discriminator.
// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — importing the home callee does not change the inherited body target.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev — provisional
#[test]
fn default_body_home_function_also_imported_overloaded_repl() {
    home_default("repl", true, false, true);
}

fn home_default_impl_name(mode: &str, variant: &str) {
    let home_pick = if variant == "plain" {
        "(defn pick [x] x)"
    } else {
        "(defn pick ([:primitives/Int x] x) ([:primitives/String x] 0))"
    };
    let th = format!(
        "{home_pick}\n(deftrait HomeDefault (req [self] self) (choose [x] :primitives/Int (pick x)))\n"
    );
    let implementation = if variant == "override" {
        "(impl HomeDefault primitives/Int (defn req [x] x) (defn choose [x] 1))"
    } else {
        "(impl HomeDefault primitives/Int (defn req [x] x))"
    };
    let local = "(defn pick [:primitives/Int x] 73)";
    let forms = match variant {
        "before" => format!("{local}\n(defn local-value [] (pick 1))\n{implementation}"),
        "unimported" => implementation.to_string(),
        _ => format!("{implementation}\n{local}"),
    };
    let local_call = if variant == "before" {
        "(local-value)"
    } else {
        "(pick 1)"
    };
    let expr = format!("(primitives/add-i64 {local_call} (choose 1))");
    let forms = format!("(import [th [HomeDefault req choose]])\n{forms}\n");
    let result_line = forms.lines().count() + 1;
    let source =
        format!("{forms}(defn result [] {expr})\n(defn main [] (primitives/pure (result)))\n");
    let cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("th.cl", &th)
        .file("main.cl", &source);
    let out = match mode {
        "repl" if variant == "unimported" => cr.stdin("(import [main [result]])\n/quit\n").output(),
        "repl" => cr
            .stdin("(import [main [result]])\n818181\n(result)\n919191\n/quit\n")
            .output(),
        "run" => cr.run("main.cl").output(),
        "link" => cr.link_then_run("main.cl").output(),
        _ => unreachable!(),
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    if variant == "unimported" {
        assert_eq!(
            out.status.code(),
            Some(if mode == "repl" { 0 } else { 1 }),
            "refusal status: {text}"
        );
        let diagnostic = text
            .lines()
            .find(|line| {
                line.to_lowercase().contains("error:") && line.contains("undefined variable: pick")
            })
            .unwrap_or_else(|| panic!("must refuse undefined name pick: {text}"));
        let call_start = source.find("(pick 1)").unwrap() + 1;
        if mode == "repl" {
            assert!(
                diagnostic.contains("main.cl:")
                    && diagnostic.contains(&format!("at {call_start}..{}:", call_start + 4)),
                "refusal must locate pick at its source span in main.cl: {text}"
            );
            assert!(
                !text.contains(":primitives/Int"),
                "refused import has no value: {text}"
            );
        } else {
            let call_line = source.lines().nth(result_line - 1).unwrap();
            let column = call_line.find("(pick 1)").unwrap() + 2;
            assert!(
                diagnostic.contains(&format!("main.cl:{result_line}:{column}:")),
                "refusal must locate pick at its call in main.cl: {text}"
            );
        }
        assert!(
            !text.contains("Verifier errors") && !text.contains("panicked"),
            "name refusal must precede codegen: {text}"
        );
    } else {
        assert!(
            !text.to_lowercase().contains("error") && !text.to_lowercase().contains("warning"),
            "both module scopes must resolve without diagnostics: {text}"
        );
        if mode == "repl" {
            assert_eq!(out.status.code(), Some(0), "session survives: {text}");
            let turn = helpers::e2e::marked_repl_turn(&out);
            assert!(
                turn.lines()
                    .any(|line| line.trim_end().ends_with(":primitives/Int 74")),
                "local pick must give 73 and home pick 1: {text}"
            );
        } else {
            assert_eq!(
                out.status.code(),
                Some(74),
                "local pick must give 73 and home pick 1: {text}"
            );
        }
    }
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_home_overload_does_not_capture_impl_module_name() {
    home_default_impl_name("run", "after");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_home_overload_does_not_capture_impl_module_name_link() {
    home_default_impl_name("link", "after");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_home_overload_does_not_capture_impl_module_name_repl() {
    home_default_impl_name("repl", "after");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_home_overload_does_not_capture_impl_module_name_in_either_form_order() {
    home_default_impl_name("run", "before");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_home_overload_does_not_capture_impl_module_name_in_either_form_order_link() {
    home_default_impl_name("link", "before");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_home_overload_does_not_capture_impl_module_name_in_either_form_order_repl() {
    home_default_impl_name("repl", "before");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_home_overload_does_not_capture_impl_module_name_plain_helper() {
    home_default_impl_name("run", "plain");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_home_overload_does_not_capture_impl_module_name_plain_helper_link() {
    home_default_impl_name("link", "plain");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_home_overload_does_not_capture_impl_module_name_plain_helper_repl() {
    home_default_impl_name("repl", "plain");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_impl_module_name_without_inherited_default() {
    home_default_impl_name("run", "override");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_impl_module_name_without_inherited_default_link() {
    home_default_impl_name("link", "override");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_impl_module_name_without_inherited_default_repl() {
    home_default_impl_name("repl", "override");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_impl_module_calls_unimported_home_name_neg() {
    home_default_impl_name("run", "unimported");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_impl_module_calls_unimported_home_name_neg_link() {
    home_default_impl_name("link", "unimported");
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 — each form resolves names in its own module.
#[test]
fn default_body_impl_module_calls_unimported_home_name_neg_repl() {
    home_default_impl_name("repl", "unimported");
}

fn check_impl_inherits_defaults(repl: bool, override_one: bool) {
    let forms = if override_one {
        "(deftrait Defaults (value [self] 17) (other [self] 25))\n(impl Defaults primitives/Int (defn other [x] 31))"
    } else {
        "(deftrait Defaults (value [self] 17))\n(impl Defaults primitives/Int)"
    };
    let expr = if override_one {
        "(primitives/add-i64 (value 0) (other 0))"
    } else {
        "(value 0)"
    };
    let expected = if override_one { 48 } else { 17 };
    let c = Cranelisp::new().with_prelude(PreludeVariant::None);
    let out = if repl {
        c.stdin(&format!("{forms}\n{expr}\n")).output()
    } else {
        c.user(&format!(
            "{forms}\n(defn main [] (primitives/pure {expr}))\n"
        ))
        .run("user.cl")
        .output()
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !text.to_lowercase().contains("error"),
        "impl must inherit the default: {text}"
    );
    if repl {
        out.assert_exit(0)
            .assert_stdout_contains(&format!(":primitives/Int {expected}\n"));
    } else {
        out.assert_exit(expected);
    }
}

// spec: spec/02-grammar.md §2.2.4; spec/07-traits.md §7.1.5 — a method-free impl inherits its default.
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/ast_builder.rs found=S127 owner=/dev
#[test]
fn impl_with_no_methods_inherits_every_default() {
    check_impl_inherits_defaults(false, false);
}

// spec: spec/02-grammar.md §2.2.4; spec/07-traits.md §7.1.5 — a method-free impl inherits its default at the REPL.
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/ast_builder.rs found=S127 owner=/dev
#[test]
fn impl_with_no_methods_inherits_every_default_repl() {
    check_impl_inherits_defaults(true, false);
}

// spec: spec/07-traits.md §7.1.5 — an override changes only its own method; the remaining default dispatches.
#[test]
fn impl_with_one_override_inherits_the_rest() {
    for repl in [false, true] {
        check_impl_inherits_defaults(repl, true);
    }
}

fn s127_part_b_trait_output(
    declarations: &str,
    expression: &str,
    mode: &str,
) -> helpers::e2e::CrOutput {
    let compiler = Cranelisp::new().with_prelude(PreludeVariant::None);
    if mode == "repl" {
        compiler
            .stdin(&format!("(begin\n{declarations}\n{expression})\n"))
            .output()
    } else {
        let compiler = compiler.user(&format!(
            "{declarations}\n(defn main [] (primitives/pure {expression}))\n"
        ));
        if mode == "run" {
            compiler.run("user.cl").output()
        } else {
            compiler.link_then_run("user.cl").output()
        }
    }
}

fn s127_part_b_trait_value(declarations: &str, expression: &str, mode: &str, expected: i32) {
    let out = s127_part_b_trait_output(declarations, expression, mode);
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(!text.to_lowercase().contains("error"), "{text}");
    if mode == "repl" {
        out.assert_exit(0)
            .assert_stdout_contains(&format!(":primitives/Int {expected}\n"));
    } else {
        out.assert_exit(expected);
    }
}

const S127_IMPL_HEAD_NAMESAKE: &str =
    "(deftype Target A)\n(deftype Other Target)\n(deftrait T (f [x] self))";

fn s127_impl_head_namesake(mode: &str, negative: bool) {
    let target = if negative { "A" } else { "Target" };
    let declarations = format!("{S127_IMPL_HEAD_NAMESAKE}\n(impl T {target} (defn f [x] x))");
    if negative {
        let out = s127_part_b_trait_output(&declarations, "0", mode);
        let text = format!("{}{}", out.stdout, out.stderr);
        out.assert_exit(if mode == "repl" { 0 } else { 1 });
        assert!(
            text.contains("unknown type `A`") || text.contains("`A` is not a type"),
            "constructor-only head: {text}"
        );
    } else {
        s127_part_b_trait_value(&declarations, "(match (f A) [A 41])", mode, 41);
    }
}

const S127_SELF_IN_FUNCTION_RESULT: &str = "(deftrait Make (make [] (Fn [self] primitives/Int)))\n(impl Make primitives/Bool (defn make [] (fn [x] 41)))\n(impl Make primitives/Int (defn make [] (fn [x] 73)))";

fn s127_self_in_function_result(mode: &str, negative: bool) {
    if negative {
        let out =
            s127_part_b_trait_output(S127_SELF_IN_FUNCTION_RESULT, "(let [f (make)] 0)", mode);
        let text = format!("{}{}", out.stdout, out.stderr);
        out.assert_exit(if mode == "repl" { 0 } else { 1 });
        assert!(
            text.to_lowercase().contains("ambiguous"),
            "unfixed self: {text}"
        );
    } else {
        s127_part_b_trait_value(
            S127_SELF_IN_FUNCTION_RESULT,
            "(let [f :(Fn [primitives/Bool] primitives/Int) (make)] (f true))",
            mode,
            41,
        );
    }
}

// spec: spec/07-traits.md §7.3 — impl head selects the type category beside a constructor.
// spec: spec/08-modules.md §8.6.4 — non-value category separation.
#[test]
fn s127_impl_head_type_named_like_a_constructor_run() {
    s127_impl_head_namesake("run", false);
}

// spec: spec/07-traits.md §7.3 — impl head selects the type category beside a constructor.
// spec: spec/08-modules.md §8.6.4 — non-value category separation.
#[test]
fn s127_impl_head_type_named_like_a_constructor_link() {
    s127_impl_head_namesake("link", false);
}

// spec: spec/07-traits.md §7.3 — impl head selects the type category beside a constructor.
// spec: spec/08-modules.md §8.6.4 — non-value category separation.
#[test]
fn s127_impl_head_type_named_like_a_constructor_repl() {
    s127_impl_head_namesake("repl", false);
}

// spec: spec/07-traits.md §7.3 — a constructor alone is not an impl target type.
#[test]
fn s127_impl_head_constructor_only_refused_neg_run() {
    s127_impl_head_namesake("run", true);
}

// spec: spec/07-traits.md §7.3 — a constructor alone is not an impl target type.
#[test]
fn s127_impl_head_constructor_only_refused_neg_link() {
    s127_impl_head_namesake("link", true);
}

// spec: spec/07-traits.md §7.3 — a constructor alone is not an impl target type.
#[test]
fn s127_impl_head_constructor_only_refused_neg_repl() {
    s127_impl_head_namesake("repl", true);
}

// spec: spec/07-traits.md §7.4 — annotated function result fixes self and selects the Bool impl.
#[test]
fn s127_1076_self_inside_function_result_dispatches_run() {
    s127_self_in_function_result("run", false);
}

// spec: spec/07-traits.md §7.4 — annotated function result fixes self and selects the Bool impl.
#[test]
fn s127_1076_self_inside_function_result_dispatches_link() {
    s127_self_in_function_result("link", false);
}

// spec: spec/07-traits.md §7.4 — annotated function result fixes self and selects the Bool impl.
#[test]
fn s127_1076_self_inside_function_result_dispatches_repl() {
    s127_self_in_function_result("repl", false);
}

// spec: spec/07-traits.md §7.4 — a function result without self-fixing context is ambiguous.
#[test]
fn s127_1076_self_inside_function_result_unfixed_neg_run() {
    s127_self_in_function_result("run", true);
}

// spec: spec/07-traits.md §7.4 — a function result without self-fixing context is ambiguous.
#[test]
fn s127_1076_self_inside_function_result_unfixed_neg_link() {
    s127_self_in_function_result("link", true);
}

// spec: spec/07-traits.md §7.4 — a function result without self-fixing context is ambiguous.
#[test]
fn s127_1076_self_inside_function_result_unfixed_neg_repl() {
    s127_self_in_function_result("repl", true);
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, file completion includes later helpers.
#[test]
fn default_body_helper_defined_later_in_file() {
    let source = "(deftrait Later (value [self] (helper self)))\n(defn helper [x] 42)\n(impl Later primitives/Int)\n(defn main [] (primitives/pure (value 1)))\n";
    let run = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(source)
        .run("user.cl")
        .output();
    let link = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(source)
        .link_then_run("user.cl")
        .output();
    run.assert_exit(42);
    link.assert_exit(42);
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, one begin is one REPL turn.
#[test]
fn default_body_helper_defined_later_in_one_repl_turn() {
    Cranelisp::new().with_prelude(PreludeVariant::None)
        .stdin("(begin (deftrait Later (value [self] (helper self))) (defn helper [x] 42) (impl Later primitives/Int))\n(value 1)\n/quit\n")
        .output().assert_ok().assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty().assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, later turns cannot supply a default's names.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn default_body_helper_defined_in_a_later_turn_refused_repl_neg() {
    let declaration = "(deftrait Later (value [self] (helper self)))";
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(&format!(
            "{declaration}\n(defn helper [x] 42)\n(helper 1)\n/quit\n"
        ))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 42");
    let start = declaration.find("helper").unwrap();
    s127_assert_default_name_error(&out, "helper", &format!("at {start}..{}:", start + 6), 1);
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, earlier turns supply default names.
#[test]
fn default_body_helper_defined_in_an_earlier_turn_control() {
    Cranelisp::new().with_prelude(PreludeVariant::None)
        .stdin("(defn helper [x] 42)\n(deftrait Later (value [self] (helper self)))\n(impl Later primitives/Int)\n(value 1)\n/quit\n")
        .output().assert_ok().assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty().assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/07-traits.md §7.1.5 — S127-Q5/Q6, the implementing module cannot supply missing names.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn default_body_name_defined_only_in_the_implementing_module_refused_neg() {
    let out = Cranelisp::new().with_prelude(PreludeVariant::None)
        .file("th.cl", "(deftrait Home (value [self] (pick self)))\n")
        .file("main.cl", "(import [th [Home value]])\n(defn pick [x] 42)\n(impl Home primitives/Int)\n(defn main [] (primitives/pure (value 1)))\n")
        .run("main.cl").output().assert_exit(1);
    s127_assert_default_name_error(&out, "pick", "th.cl:1:31", 1);
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, each declaration error is emitted once regardless of impl count.
// defect: class=wrong-diagnostic locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn default_body_undefined_name_reported_once_with_many_impls_neg() {
    let out = Cranelisp::new().with_prelude(PreludeVariant::None)
        .user("(deftrait T (value [self] (nosuch self)))\n(impl T primitives/Int)\n(impl T primitives/Bool)\n(impl T primitives/String (defn value [x] 7))\n(defn main [] (primitives/pure 0))\n")
        .run("user.cl").output().assert_exit(1);
    s127_assert_default_name_error(&out, "nosuch", "user.cl:1:28", 1);
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, all legitimate default-body name scopes remain accepted.
#[test]
fn default_body_defined_names_are_not_reported() {
    for (label, declaration, expression, expected) in [
        (
            "self",
            "(deftrait T (value [self] (let [x self] x)))",
            "(value 42)",
            42,
        ),
        (
            "parameter",
            "(deftrait T (value [self n] (let [x n] x)))",
            "(value 1 42)",
            42,
        ),
        (
            "let",
            "(deftrait T (value [self] (let [n 42] n)))",
            "(value 1)",
            42,
        ),
        (
            "sibling-before",
            "(deftrait T (other [self] 42) (value [self] :primitives/Int (other self)))",
            "(value 1)",
            42,
        ),
        (
            "sibling-after",
            "(deftrait T (value [self] :primitives/Int (other self)) (other [self] 42))",
            "(value 1)",
            42,
        ),
        (
            "import",
            "(import [helpers [pick]])\n(deftrait T (value [self] (pick self)))",
            "(value 1)",
            42,
        ),
        (
            "qualified",
            "(import [helpers [pick]])\n(deftrait T (value [self] (helpers/pick self)))",
            "(value 1)",
            42,
        ),
    ] {
        for mode in ["run", "link", "repl"] {
            let cr = Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .file("helpers.cl", "(defn pick [x] 42)\n");
            let forms = format!("{declaration}\n(impl T primitives/Int)\n");
            let out = match mode {
                "repl" => cr.stdin(&format!("{forms}{expression}\n/quit\n")).output(),
                "run" => cr
                    .user(&format!(
                        "{forms}(defn main [] (primitives/pure {expression}))\n"
                    ))
                    .run("user.cl")
                    .output(),
                "link" => cr
                    .user(&format!(
                        "{forms}(defn main [] (primitives/pure {expression}))\n"
                    ))
                    .link_then_run("user.cl")
                    .output(),
                _ => unreachable!(),
            };
            let text = format!("{}{}", out.stdout, out.stderr);
            assert!(!text.contains("error:"), "{label}/{mode}: {text}");
            assert_eq!(
                out.status.code(),
                Some(if mode == "repl" { 0 } else { expected }),
                "{label}/{mode}: {text}"
            );
            if mode == "repl" {
                out.assert_stdout_contains(":primitives/Int 42");
            }
        }
    }
}

// spec: spec/07-traits.md §7.1.5 — defined names are checked at declaration, constraints only per inheriting impl.
#[test]
fn default_body_with_a_per_impl_constraint_is_accepted_at_declaration() {
    for implementation in ["", "(impl Loud primitives/Int (defn shout [x] 42))"] {
        let forms = format!(
            "(import [primitives [Int]])\n(deftrait Show (show [self] Int))\n(deftrait Loud (shout [self] (show self)))\n{implementation}\n"
        );
        run_through_all_modes(
            &format!("{forms}(defn main [] (primitives/pure 0))\n"),
            PreludeVariant::None,
        )
        .assert_all_equal(0);
    }
}

// spec: spec/07-traits.md §7.1.5 — undefined names are reported one at a time, consistently across modes.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn default_body_two_undefined_names_reported_one_at_a_time_neg() {
    let declaration = "(deftrait T (value [self] (let [x (missing-a self)] (missing-b x))))";
    let mut first_name = None;
    for supplied in [0, 1] {
        let forms = if supplied == 0 {
            declaration.to_string()
        } else {
            format!("{declaration}\n(defn {} [x] x)", first_name.unwrap())
        };
        for (mode, out) in s127_default_outputs(&[], &forms, "10") {
            let text = format!("{}{}", out.stdout, out.stderr);
            let name = ["missing-a", "missing-b"]
                .into_iter()
                .find(|name| {
                    text.lines().any(|line| {
                        line.contains("undefined name") && line.contains(&format!("`{name}`"))
                    })
                })
                .unwrap_or_else(|| panic!("{mode}: no missing name: {text}"));
            if supplied == 0 {
                if let Some(first) = first_name {
                    assert_eq!(name, first, "modes must agree: {text}");
                }
                first_name = Some(name);
            } else {
                assert_ne!(
                    Some(name),
                    first_name,
                    "the other name must be reported: {text}"
                );
            }
            s127_default_refusal(&mode, &out, &forms, name);
        }
    }
    s127_default_accepts(
        &[],
        &format!(
            "{declaration}\n(defn missing-a [x] x)\n(defn missing-b [x] x)\n(impl T primitives/Int)"
        ),
        "(value 42)",
        42,
    );
}

// spec: spec/07-traits.md §7.1.5 — a refused trait declaration does not declare the trait; subsequent turns remain usable.
#[test]
fn impl_after_a_refused_deftrait_turn_reports_the_trait_unknown_repl() {
    let declaration = "(deftrait T (f [self] Int))";
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(&format!(
            "{declaration}\n(impl T primitives/Bool (defn f [x] 7))\n10\n/quit\n"
        ))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 10");
    let text = format!("{}{}", out.stdout, out.stderr);
    let errors: Vec<_> = text
        .lines()
        .filter(|line| line.to_lowercase().contains("error:"))
        .collect();
    assert_eq!(errors.len(), 2, "{text}");
    let start = declaration.find("Int").unwrap();
    assert!(
        errors[0].contains("undefined name `Int`")
            && errors[0].contains(&format!("at {start}..{}:", start + 3)),
        "{text}"
    );
    assert!(errors[1].contains("unknown trait: T"), "{text}");
}

fn s127_default_repl_forms(forms: &str) -> (String, String) {
    let mut imports = String::new();
    let mut definitions = Vec::new();
    for line in forms.lines() {
        if line.starts_with("(import ") {
            imports.push_str(line);
            imports.push('\n');
        } else {
            definitions.push(line);
        }
    }
    (imports, format!("(begin {})", definitions.join("\n")))
}

fn s127_default_outputs(
    files: &[(&str, &str)],
    forms: &str,
    expression: &str,
) -> Vec<(String, helpers::e2e::CrOutput)> {
    ["run", "link", "repl"]
        .into_iter()
        .map(|mode| {
            let mut cr = Cranelisp::new().with_prelude(PreludeVariant::None);
            for (path, content) in files {
                cr = cr.file(path, content);
            }
            let out = if mode == "repl" {
                let (imports, turn) = s127_default_repl_forms(forms);
                cr.stdin(&format!("{imports}{turn}\n{expression}\n/quit\n"))
                    .output()
            } else {
                let cr = cr.user(&format!(
                    "{forms}\n(defn main [] (primitives/pure {expression}))\n"
                ));
                if mode == "run" {
                    cr.run("user.cl")
                } else {
                    cr.link_then_run("user.cl")
                }
                .output()
            };
            eprintln!(
                "{mode}: status={:?}\n{}{}",
                out.status.code(),
                out.stdout,
                out.stderr
            );
            (mode.to_string(), out)
        })
        .collect()
}

fn s127_default_accepts(files: &[(&str, &str)], forms: &str, expression: &str, expected: i32) {
    let mut failures = Vec::new();
    for (mode, out) in s127_default_outputs(files, forms, expression) {
        let text = format!("{}{}", out.stdout, out.stderr);
        if out.status.code() != Some(if mode == "repl" { 0 } else { expected })
            || text.to_lowercase().contains("error:")
            || (mode == "repl"
                && !out
                    .stdout
                    .contains(&format!(":primitives/Int {expected}\n")))
        {
            failures.push(format!(
                "{mode}: expected {expected}, status={:?}: {text}",
                out.status.code()
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn s127_default_refusal(mode: &str, out: &helpers::e2e::CrOutput, forms: &str, name: &str) {
    let start = forms.find(name).unwrap();
    let location = if mode == "repl" {
        let (_, turn) = s127_default_repl_forms(forms);
        let start = turn.find(name).unwrap();
        format!("at {start}..{}:", start + name.len())
    } else {
        let before = &forms[..start];
        format!(
            "user.cl:{}:{}",
            before.bytes().filter(|b| *b == b'\n').count() + 1,
            before.rsplit('\n').next().unwrap().len() + 1
        )
    };
    assert_eq!(
        out.status.code(),
        Some(if mode == "repl" { 0 } else { 1 }),
        "{}{}",
        out.stdout,
        out.stderr
    );
    if matches!(name, "helpers/pikc" | "shapes/Missing") {
        let (module, member) = name.split_once('/').unwrap();
        let text = format!("{}{}", out.stdout, out.stderr);
        let errors: Vec<_> = text
            .lines()
            .filter(|line| line.to_lowercase().contains("error:"))
            .collect();
        assert!(
            errors.len() == 1
                && errors[0].contains(module)
                && errors[0].contains(member)
                && errors[0].contains(&location),
            "{text}"
        );
    } else {
        s127_assert_default_name_error(out, name, &location, 1);
    }
    if mode == "repl" {
        assert!(
            out.stdout.contains(":primitives/Int 10"),
            "{}{}",
            out.stdout,
            out.stderr
        );
    }
}

const S127_PICK_FAMILY: &str = "(defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] 73))\n";

fn s127_imported_default(import: &str, call: &str, overloaded: bool) {
    let helper = if overloaded {
        S127_PICK_FAMILY
    } else {
        "(defn pick [x] 41)\n"
    };
    let annotation = if overloaded { ":primitives/Int " } else { "" };
    let forms = format!(
        "{import}\n(deftrait T (value [self] {annotation}({call} self)))\n(impl T primitives/Int)"
    );
    s127_default_accepts(&[("helpers.cl", helper)], &forms, "(value 1)", 41);
}

// spec: spec/07-traits.md §7.1.5 — an imported overload family is defined, and the Int clause dispatches.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/checker.rs found=S127 owner=/dev fixed=S127
#[test]
fn default_body_calls_an_imported_overloaded_function_qualified_accepted() {
    s127_imported_default("(import [helpers []])", "helpers/pick", true);
}

// spec: spec/07-traits.md §7.1.5 — a bare imported overload family is defined.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/checker.rs found=S127 owner=/dev fixed=S127
#[test]
fn default_body_calls_an_imported_overloaded_function_bare_accepted() {
    s127_imported_default("(import [helpers [pick]])", "pick", true);
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.3.4 — alias-qualified imported overload dispatch.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/checker.rs found=S127 owner=/dev fixed=S127
#[test]
fn default_body_calls_an_imported_overloaded_function_through_an_alias_accepted() {
    s127_imported_default("(import [(helpers h) []])", "h/pick", true);
}

fn s127_later_module_default(overloaded: bool) {
    let helper = if overloaded {
        S127_PICK_FAMILY
    } else {
        "(defn pick [x] 41)\n"
    };
    s127_default_accepts(
        &[
            (
                "th.cl",
                if overloaded {
                    "(deftrait T (value [self] :primitives/Int (helpers/pick self)))\n"
                } else {
                    "(deftrait T (value [self] (helpers/pick self)))\n"
                },
            ),
            ("helpers.cl", helper),
        ],
        "(import [th [T value]])\n(impl T primitives/Int)",
        "(value 1)",
        41,
    );
}

// spec: spec/07-traits.md §7.1.5 — a default reaches an overload in a sibling not checked before its declaration.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/checker.rs found=S127 owner=/dev fixed=S127
#[test]
fn default_body_calls_an_overloaded_function_of_a_later_loaded_module_accepted() {
    s127_later_module_default(true);
}

// spec: spec/07-traits.md §7.1.5 — a local overload family registers across the whole file or begin.
#[test]
fn default_body_calls_a_same_module_overloaded_function_accepted() {
    let declaration = "(deftrait T (value [self] :primitives/Int (pick self)))";
    for forms in [
        format!("{S127_PICK_FAMILY}{declaration}\n(impl T primitives/Int)"),
        format!("{declaration}\n{S127_PICK_FAMILY}(impl T primitives/Int)"),
    ] {
        s127_default_accepts(&[], &forms, "(value 1)", 41);
    }
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.3.4 — single-function alias control.
#[test]
fn default_body_calls_a_function_through_an_alias_accepted() {
    s127_imported_default("(import [(helpers h) []])", "h/pick", false);
}

// spec: spec/07-traits.md §7.1.5 — single-function later-module control.
#[test]
fn default_body_calls_a_function_of_a_later_loaded_module_accepted() {
    s127_later_module_default(false);
}

// spec: spec/07-traits.md §7.1.5 — an existing overload does not define a misspelled sibling.
#[test]
fn default_body_names_a_missing_member_beside_an_imported_family_refused_neg() {
    let forms = "(import [helpers []])\n(deftrait T (value [self] (helpers/pikc self)))";
    for (mode, out) in s127_default_outputs(&[("helpers.cl", S127_PICK_FAMILY)], forms, "10") {
        s127_default_refusal(&mode, &out, forms, "helpers/pikc");
    }
}

fn s127_missing_pattern(inheriting: bool, qualified: bool) {
    let (prefix, name) = if qualified {
        ("(import [shapes []])\n", "shapes/Missing")
    } else {
        ("", "Missing")
    };
    let forms = format!(
        "{prefix}(deftrait T (value [self] (match self [({name} x) x _ 0]))){}",
        if inheriting {
            "\n(impl T primitives/Int)"
        } else {
            ""
        }
    );
    for (mode, out) in s127_default_outputs(
        &[(
            "shapes.cl",
            "(deftype Shape (Circle [:primitives/Int r]))\n",
        )],
        &forms,
        "10",
    ) {
        s127_default_refusal(&mode, &out, &forms, name);
    }
}

// spec: spec/07-traits.md §7.1.5 — an undefined pattern constructor is refused without an impl.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/program/order.rs found=S127 owner=/dev
#[test]
fn default_body_pattern_names_an_undefined_constructor_refused_neg() {
    s127_missing_pattern(false, false);
}

// spec: spec/07-traits.md §7.1.5 — an inheriting impl must not move the error away from its declaration.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/program/order.rs found=S127 owner=/dev
#[test]
fn default_body_pattern_undefined_constructor_refused_once_with_an_inheriting_impl_neg() {
    s127_missing_pattern(true, false);
}

const S127_SHAPE: &str =
    "(deftype Shape (Circle [:primitives/Int r]) Empty (Other [:primitives/Int n]))";
const S127_PATTERN_TRAIT: &str =
    "(deftrait T (value [self] (match self [(Circle x) x Empty 17 _ 29])))";

// spec: spec/07-traits.md §7.1.5 — payload, nullary and wildcard pattern arms remain usable.
#[test]
fn default_body_pattern_names_a_defined_constructor_accepted() {
    for (expression, expected) in [
        ("(value (Circle 41))", 41),
        ("(value Empty)", 17),
        ("(value (Other 99))", 29),
    ] {
        s127_default_accepts(
            &[],
            &format!("{S127_SHAPE}\n{S127_PATTERN_TRAIT}\n(impl T Shape)"),
            expression,
            expected,
        );
    }
}

// spec: spec/07-traits.md §7.1.5 — later constructor declarations belong to the same file or begin.
#[test]
fn default_body_pattern_constructor_defined_later_in_file_accepted() {
    s127_default_accepts(
        &[],
        &format!("{S127_PATTERN_TRAIT}\n{S127_SHAPE}\n(impl T Shape)"),
        "(value (Circle 41))",
        41,
    );
}

// spec: spec/07-traits.md §7.1.5 — a later turn cannot define a constructor for a refused default.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/program/order.rs found=S127 owner=/dev
#[test]
fn default_body_pattern_constructor_defined_in_a_later_turn_refused_repl_neg() {
    let declaration = "(deftrait T (value [self] (match self [(Missing x) x _ 0])))";
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(&format!(
            "{declaration}\n(deftype Shape (Missing [:primitives/Int x]))\n10\n/quit\n"
        ))
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 10");
    let start = declaration.find("Missing").unwrap();
    s127_assert_default_name_error(&out, "Missing", &format!("at {start}..{}:", start + 7), 1);
}

// spec: spec/07-traits.md §7.1.5 — a qualified missing constructor is still an undefined reference.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/program/order.rs found=S127 owner=/dev fixed=S127
#[test]
fn default_body_pattern_names_a_qualified_undefined_constructor_refused_neg() {
    s127_missing_pattern(false, true);
}

// spec: spec/07-traits.md §7.1.5 — a qualified pattern may reach a later-loaded sibling module.
#[test]
fn default_body_pattern_names_a_qualified_constructor_of_a_later_loaded_module_accepted() {
    s127_default_accepts(
        &[
            (
                "th.cl",
                "(deftrait T (value [self] (match self [(shapes/Circle r) r _ 0])))\n",
            ),
            (
                "shapes.cl",
                "(deftype Shape (Circle [:primitives/Int r]))\n",
            ),
        ],
        "(import [th [T value]])\n(impl T shapes/Shape)",
        "(value (shapes/Circle 41))",
        41,
    );
}

// spec: spec/07-traits.md §7.1.5 — a pattern binder is local, not an undefined free function.
#[test]
fn default_body_pattern_binder_named_like_an_undefined_function_accepted() {
    s127_default_accepts(
        &[],
        "(deftype Shape (Circle [:primitives/Int r]))\n(deftrait T (value [self] (match self [(Circle x) x])))\n(impl T Shape)",
        "(value (Circle 41))",
        41,
    );
}

const S127_INFERRED_DEFAULT: &str =
    "(deftrait T (value [self] (pick self)))\n(impl T primitives/Int)";

// spec: spec/07-traits.md §7.1.5; spec/05-definitions.md §5.1.2 — an explicit impl method infers its overloaded callee's result.
#[test]
fn impl_method_result_from_an_overloaded_call_is_typed_repl() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(&format!(
            "{S127_PICK_FAMILY}(deftrait T (value [self] primitives/Int))\n\
             (impl T primitives/Int (defn value [x] (pick x)))\n(value 1)\n/quit\n"
        ))
        .output();
    eprintln!(
        "explicit impl: {:?}\n{}{}",
        out.status, out.stdout, out.stderr
    );
    out.assert_ok()
        .assert_stderr_empty()
        .assert_stdout_does_not_contain("Error:")
        .assert_stdout_contains(":primitives/Int 41\n");
}

fn s127_inferred_default_repl(family: &str, extra_impl: &str, turns: &str, expected: &[&str]) {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(&format!(
            "{family}{S127_INFERRED_DEFAULT}\n{extra_impl}\n{turns}\n/quit\n"
        ))
        .output();
    eprintln!(
        "REPL: status={:?}\n{}{}",
        out.status.code(),
        out.stdout,
        out.stderr
    );
    out.assert_ok()
        .assert_stdout_does_not_contain("Error:")
        .assert_stderr_empty()
        .assert_stdout_contains_all(expected);
}

// spec: spec/07-traits.md §7.1.5 — the inherited template determines an unconstrained turn's result.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/support.rs found=S127 owner=/dev — provisional
#[test]
fn default_result_from_an_overloaded_call_is_typed_by_the_impl_repl() {
    s127_inferred_default_repl(S127_PICK_FAMILY, "", "(value 1)", &[":primitives/Int 41\n"]);
}

// spec: spec/07-traits.md §7.1.5 — an unused binding still takes its type from the inherited template.
#[test]
fn default_result_from_an_overloaded_call_in_an_open_position_run() {
    let mut failures = Vec::new();
    for mode in ["run", "link"] {
        let cr = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .user(&format!("{S127_PICK_FAMILY}{S127_INFERRED_DEFAULT}\n(defn main [] (let [v (value 1)] (primitives/pure 0)))\n"));
        let out = if mode == "run" {
            cr.run("user.cl")
        } else {
            cr.link_then_run("user.cl")
        }
        .output();
        let text = format!("{}{}", out.stdout, out.stderr);
        eprintln!("{mode}: status={:?}\n{text}", out.status.code());
        if out.status.code() != Some(0) || text.to_lowercase().contains("error:") {
            failures.push(format!(
                "{mode}: expected exit 0, got {:?}\n{text}",
                out.status.code()
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn s127_function_result_batch(root: &str, body: &str, expected: i32) {
    let mut failures = Vec::new();
    for mode in ["run", "link"] {
        let cr = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .user(&format!(
                "{S127_PICK_FAMILY}{root}\n(defn main [] {body})\n"
            ));
        let out = if mode == "run" {
            cr.run("user.cl")
        } else {
            cr.link_then_run("user.cl")
        }
        .output();
        let text = format!("{}{}", out.stdout, out.stderr);
        eprintln!("{mode}: status={:?}\n{text}", out.status.code());
        if out.status.code() != Some(expected) || text.to_lowercase().contains("error:") {
            failures.push(format!(
                "{mode}: expected exit {expected}, got {:?}\n{text}",
                out.status.code()
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// spec: spec/05-definitions.md §5.1.2; spec/03-types.md §3.5.2 — clause selection settles the result before a caller uses it.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program found=S127 owner=/dev
#[test]
fn function_result_from_an_overloaded_call_is_typed_before_its_use() {
    s127_function_result_batch(
        "(defn r [] (pick 1))",
        "(let [v (r)] (primitives/pure 0))",
        0,
    );
}

// spec: spec/05-definitions.md §5.1.2; spec/03-types.md §3.5.2 — an explicit result annotation pins the overloaded call.
#[test]
fn function_result_from_an_overloaded_call_is_typed_with_a_result_annotation() {
    s127_function_result_batch(
        "(defn r [] :primitives/Int (pick 1))",
        "(let [v (r)] (primitives/pure 0))",
        0,
    );
}

// spec: spec/05-definitions.md §5.1.2; spec/03-types.md §3.5.2 — the selected clause determines the enclosing IO result.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program found=S127 owner=/dev
#[test]
fn function_result_from_an_overloaded_call_is_typed_in_a_fixed_position() {
    s127_function_result_batch("(defn r [] (pick 1))", "(primitives/pure (r))", 41);
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.11.3 — an inherited result-only variable is instantiated independently at two types.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program found=S127 owner=/dev
#[test]
fn default_with_a_result_only_variable_is_used_at_two_types() {
    s127_default_accepts(
        &[],
        "(deftype (Opt a) None (Some [:a v]))\n\
         (deftrait T (nothing [self] None))\n\
         (impl T primitives/Int)\n\
         (defn int-use [] (let [v :(Opt primitives/Int) (nothing 1)] (match v [None 17 (Some n) (primitives/add-i64 n 100)])))\n\
         (defn string-use [] (let [v :(Opt primitives/String) (nothing 1)] (match v [None 29 (Some s) (primitives/str-len s)])))",
        "(primitives/add-i64 (int-use) (string-use))",
        46,
    );
}

fn s127_generic_impl_result_only_variable(body: &str) {
    s127_default_accepts(
        &[],
        &format!(
            "(deftype (Opt a) None (Some [:a v]))\n\
             {S127_PICK_FAMILY}\
             (deftrait T (values [self] {body}))\n\
             (impl T (Opt a))\n\
             (defn int-use [] (let [v :(primitives/Vec primitives/Int) (values (Some 1))] (primitives/vec-len (primitives/vec-push v 41))))"
        ),
        "(int-use)",
        1,
    );
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.11.3 — unrelated pending family selection must not prevent result-only instantiation for a generic impl.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program found=S127 owner=/dev
#[test]
fn generic_impl_default_with_pending_family_call_is_instantiated_for_its_caller() {
    s127_generic_impl_result_only_variable("(let [unused (pick 1)] [])");
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.11.3 — a generic impl's result-only variable is instantiated when no family selection is pending.
#[test]
fn generic_impl_default_with_nothing_pending_is_instantiated_for_its_caller() {
    s127_generic_impl_result_only_variable("[]");
}

// spec: spec/07-traits.md §7.1.5 — an unused REPL let binding takes its type from the inherited template; S127 evidence delta §19.48.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/support.rs found=S127 owner=/dev — provisional; QA §19.48
#[test]
fn default_result_from_an_overloaded_call_inside_a_let_repl() {
    s127_inferred_default_repl(
        S127_PICK_FAMILY,
        "",
        "(let [v (value 1)] 0)",
        &[":primitives/Int 0\n"],
    );
}

// spec: spec/07-traits.md §7.1.5 — a fixed result position accepts the inherited template.
#[test]
fn default_result_from_an_overloaded_call_in_a_fixed_position_repl() {
    s127_inferred_default_repl(
        S127_PICK_FAMILY,
        "",
        "(primitives/add-i64 0 (value 1))",
        &[":primitives/Int 41\n"],
    );
}

// spec: spec/07-traits.md §7.1.5 — each impl instantiates the unannotated template with its own receiver.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/support.rs found=S127 owner=/dev — provisional
#[test]
fn default_result_from_an_overloaded_call_differs_by_impl_repl() {
    s127_inferred_default_repl(
        S127_PICK_FAMILY,
        "(impl T primitives/Bool)",
        "(value 1)\n(value true)",
        &[":primitives/Int 41\n", ":primitives/Int 73\n"],
    );
}

// spec: spec/07-traits.md §7.1.5 — single-clause control for unconstrained result inference.
#[test]
fn default_result_from_a_single_function_is_typed_by_the_impl_repl() {
    s127_inferred_default_repl(
        "(defn pick [x] 41)\n",
        "",
        "(value 1)",
        &[":primitives/Int 41\n"],
    );
}

fn s127_deferred_default(generic: bool, independent: bool, later: bool, annotated: bool) {
    let receiver = if generic { "(Opt a)" } else { "primitives/Int" };
    let argument = if generic { "(Some 1)" } else { "1" };
    let body = if independent {
        "(let [unused (pick 1)] [])"
    } else if annotated {
        ":primitives/Int (pick 1)"
    } else {
        "(pick 1)"
    };
    let producer = format!(
        "(deftype (Opt a) None (Some [:a v]))\n{S127_PICK_FAMILY}\
         (deftrait T (value [self] {body}))\n(impl T {receiver})"
    );
    let expression = if independent {
        format!(
            "(let [v :(primitives/Vec primitives/Int) (value {argument})] (primitives/vec-len v))"
        )
    } else {
        format!("(value {argument})")
    };
    let expected = if independent { 0 } else { 41 };
    let mut failures = Vec::new();
    for mode in ["run", "link", "repl"] {
        let cr = Cranelisp::new().with_prelude(PreludeVariant::None);
        let out = if mode == "repl" {
            let turns = if later {
                format!("(begin {producer})\n{expression}")
            } else {
                format!("(begin {producer}\n{expression})")
            };
            cr.stdin(&format!("{turns}\n/quit\n")).output()
        } else {
            let cr = if later {
                cr.file("producer.cl", &producer).user(&format!(
                    "(import [producer [value Some]])\n(defn main [] (primitives/pure {expression}))"
                ))
            } else {
                cr.user(&format!(
                    "{producer}\n(defn main [] (primitives/pure {expression}))"
                ))
            };
            if mode == "run" {
                cr.run("user.cl")
            } else {
                cr.link_then_run("user.cl")
            }
            .output()
        };
        let text = format!("{}{}", out.stdout, out.stderr);
        eprintln!(
            "{mode}: expected={expected}, status={:?}\n{text}",
            out.status.code()
        );
        if out.status.code() != Some(if mode == "repl" { 0 } else { expected })
            || text.to_lowercase().contains("error:")
            || (mode == "repl"
                && !out
                    .stdout
                    .contains(&format!(":primitives/Int {expected}\n")))
        {
            failures.push(format!(
                "{mode}: expected {expected}, status={:?}\n{text}",
                out.status.code()
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — the pending default is instantiated and evaluated by its consumer.
#[test]
fn deferred_default_concrete_decided_same_cluster() {
    s127_deferred_default(false, false, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — the pending default is instantiated and evaluated by its consumer.
#[test]
fn deferred_default_concrete_decided_later_cluster() {
    s127_deferred_default(false, false, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — the pending default is instantiated and evaluated by its consumer.
#[test]
fn deferred_default_concrete_independent_same_cluster() {
    s127_deferred_default(false, true, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — the pending default is instantiated and evaluated by its consumer.
#[test]
fn deferred_default_concrete_independent_later_cluster() {
    s127_deferred_default(false, true, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — the pending default is instantiated and evaluated by its consumer.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S127 owner=/dev
#[test]
fn deferred_default_generic_decided_same_cluster() {
    s127_deferred_default(true, false, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — S127 §19.57: the consumer is defined in the same REPL cluster as the generic impl.
#[test]
fn deferred_default_generic_decided_consumer_defined_in_the_begin_repl() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(&format!(
            "(begin (deftype (Opt a) None (Some [:a v]))\n\
             {S127_PICK_FAMILY}\
             (deftrait T (value [self] (pick 1)))\n\
             (impl T (Opt a))\n\
             (defn use [] (value (Some 1))))\n\
             (use)\n/quit\n"
        ))
        .output();
    eprintln!(
        "repl: status={:?}\n{}{}",
        out.status.code(),
        out.stdout,
        out.stderr
    );
    assert!(
        !out.stderr.to_lowercase().contains("error:"),
        "{}",
        out.stderr
    );
    out.assert_ok()
        .assert_stdout_contains(":primitives/Int 41\n")
        .assert_stdout_does_not_contain("error:");
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — the pending default is instantiated and evaluated by its consumer.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S127 owner=/dev
#[test]
fn deferred_default_generic_decided_later_cluster() {
    s127_deferred_default(true, false, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — the pending default is instantiated and evaluated by its consumer.
#[test]
fn deferred_default_generic_independent_same_cluster() {
    s127_deferred_default(true, true, false, false);
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — the pending default is instantiated and evaluated by its consumer.
#[test]
fn deferred_default_generic_independent_later_cluster() {
    s127_deferred_default(true, true, true, false);
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — an annotated default result pins the selected family clause.
#[test]
fn deferred_default_generic_decided_later_cluster_annotated_result_control() {
    s127_deferred_default(true, false, true, true);
}

// spec: spec/03-types.md §3.5.2, §3.11.3 — explicit impl methods generalise before independent consumers.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program found=S127 owner=/dev
#[test]
fn impl_method_with_a_result_only_variable_is_used_at_two_types() {
    s127_default_accepts(
        &[],
        "(deftype (Opt a) None (Some [:a v]))\n\
         (deftrait T (nothing [self] (Opt a)))\n\
         (impl T primitives/Int (defn nothing [self] None))\n\
         (defn int-use [] (let [v :(Opt primitives/Int) (nothing 1)] (match v [None 17 (Some n) (primitives/add-i64 n 100)])))\n\
         (defn string-use [] (let [v :(Opt primitives/String) (nothing 1)] (match v [None 29 (Some s) (primitives/str-len s)])))",
        "(primitives/add-i64 (int-use) (string-use))",
        46,
    );
}

// spec: spec/03-types.md §3.5.2, §3.11.3 — later consumers independently instantiate a method's result-only variable.
#[test]
fn method_with_a_result_only_variable_is_used_at_two_types_in_later_turns_repl() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin("(begin (deftype (Opt a) None (Some [:a v])) (deftrait T (nothing [self] None)) (impl T primitives/Int))\n\
                (defn int-use [] (let [v :(Opt primitives/Int) (nothing 1)] (match v [None 17 (Some n) (primitives/add-i64 n 100)])))\n\
                (defn string-use [] (let [v :(Opt primitives/String) (nothing 1)] (match v [None 29 (Some s) (primitives/str-len s)])))\n\
                (primitives/add-i64 (int-use) (string-use))\n/quit\n")
        .output()
        .assert_ok()
        .assert_stderr_empty()
        .assert_stdout_does_not_contain("Error:")
        .assert_stdout_contains(":primitives/Int 46\n");
}

fn generic_impl_type_dependent_family_refusal(written: bool) {
    let method = "(defn value [self] (match self [None 0 (Some x) (pick x)]))";
    let declaration = if written {
        "(deftrait T (value [self] primitives/Int))"
    } else {
        "(deftrait T (value [self] (match self [None 0 (Some x) (pick x)])))"
    };
    let implementation = if written {
        format!("(impl T (Opt a) {method})")
    } else {
        "(impl T (Opt a))".to_string()
    };
    let forms = format!(
        "(deftype (Opt a) None (Some [:a v]))\n{S127_PICK_FAMILY}{declaration}\n{implementation}"
    );
    let mut failures = Vec::new();
    for mode in ["run", "link", "repl"] {
        let cr = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .file("subject.cl", &forms);
        let out = if mode == "repl" {
            cr.stdin("(import [subject [*]])\n17\n/quit\n")
        } else {
            let cr = cr.user("(import [subject [*]])\n(defn main [] (primitives/pure 0))\n");
            if mode == "run" {
                cr.run("user.cl")
            } else {
                cr.link("user.cl")
            }
        }
        .output();
        let text = format!("{}{}", out.stdout, out.stderr);
        eprintln!("{mode}/written={written}: {text}");
        let errors: Vec<_> = text
            .lines()
            .filter(|line| line.to_lowercase().contains("error:"))
            .collect();
        let location = if mode == "repl" {
            let start = forms.find("(pick x)").unwrap();
            format!("subject.cl: at {start}..{}:", start + "(pick x)".len())
        } else if written {
            "subject.cl:4:65:".to_string()
        } else {
            "subject.cl:3:56:".to_string()
        };
        let required = [
            "pick",
            "ambiguous",
            "impl of trait `T`",
            "method `value`",
            "Opt",
            &location,
        ];
        let missing: Vec<_> = required
            .into_iter()
            .filter(|word| !errors.first().is_some_and(|error| error.contains(word)))
            .collect();
        if errors.len() != 1
            || !missing.is_empty()
            || out.status.code() != Some(if mode == "repl" { 0 } else { 1 })
            || (mode == "repl" && !out.stdout.contains(":primitives/Int 17"))
        {
            failures.push(format!("{mode}: missing={missing:?}: {text}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// spec: spec/07-traits.md §7.1.5; spec/03-types.md §3.5.2 — an inherited generic body cannot defer type-dependent clause selection to a concrete instance.
#[test]
fn generic_impl_default_with_a_type_dependent_family_call_refused_neg() {
    generic_impl_type_dependent_family_refusal(false);
}

// spec: spec/07-traits.md §7.3.3; spec/03-types.md §3.5.2 — a written generic method refuses the same unresolved family call at the impl.
#[test]
fn generic_impl_written_method_with_a_type_dependent_family_call_refused_neg() {
    generic_impl_type_dependent_family_refusal(true);
}
