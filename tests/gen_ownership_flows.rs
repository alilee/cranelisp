// gen_ownership_flows.rs — the GENERATIVE ownership/RC flow harness, v1
// (`tests/plan/memory-safety-coverage.md` §2 "Generative / property harness";
// matrix item O4, S115 W7).
//
// WHY GENERATION. Every leak this project shipped in S115 was found by hand-
// measuring `allocs == deallocs` on a shape someone thought to write (FIXME 0749,
// 0753, 0760 — all three say so in their own bodies). Hand enumeration shares the
// implementer's mental model, so it is blind to exactly the axes that model
// missed. This file does not enumerate shapes; it enumerates a PRODUCT
//
//     {owning type, incl. nesting depth} x {position} x {ownership toggle}
//                                        x {iteration count}
//
// and asserts the same four faults over every cell. A shape nobody thought of is
// a cell in the product, not a gap.
//
// WHAT IT ASSERTS (per cell, per toggle):
//   1. VALUE      — the program's answer is the expected one.
//   2. DIVERGENCE — ownership-ON and the conservative all-Owned oracle
//                   (`CRANELISP_NO_OWNERSHIP=1`) agree (the differential face).
//   3. BALANCE    — `allocs == deallocs` EXACTLY, in BOTH polarities. Not a
//                   residue allowance and not a differential: FIXME 0761 showed
//                   the standing differential RC face is structurally blind to a
//                   leak both lowerings share (four such leaks shipped under it in
//                   one wave), and W3c/W5a showed a `residue <= 8` pin cannot see
//                   a constant residue of 1. OVER-RELEASE (deallocs > allocs) is
//                   asserted as its own fault: no residue allowance in any
//                   direction ever catches that polarity.
//   4. SCALING    — the imbalance does not GROW with iteration count. Every cell
//                   runs its flow once AND `ITERS` times through a TCO repeater;
//                   a per-iteration leak is reported with its rate, separately
//                   from a constant one.
//
// THE EXCLUSION MECHANISM IS RETIRED (S118 W3 rider, `/testing`). From v1 until
// this change the harness carried a `balance_exclusion(type, position)` opt-out
// and a `balance: bool` parameter on `verdict`, so six cells — {vec_of_heap,
// adt_with_heap_field, vec_of_adt_with_heap_field} x {curried_partial_
// application, captured_in_escaping_closure} — asserted only the value and
// differential faces. It named FIXME 0760 (the capture drop glue's bare dec) and
// FIXME 0796 (auto-curry's synthesised env reaching the identical seam).
//
// W3's S4 slice routed both capture mirrors through canonical drop glue, and S6
// deleted the inline emitter and its depth cliff. `design/backend/transitive-
// drop-glue.md` §7.4 made THIS REMOVAL the acceptance for 0796 — "a fix that
// flips #11–#13 while the exclusion stays is incomplete" — so the list is gone
// in its maximal form: not the `curried_partial_application` entry alone, but
// the whole predicate, the `excluded` bookkeeping, and the `balance` opt-out
// parameter. Nothing else consumed them, so the scaffolding went with them.
// MEASURED at HEAD `7f9ea7fd`: all 60 cells x 2 iteration counts x 2 toggles
// clean, with every face asserted on every cell.
//
// If a future defect ever needs a cell to opt out again, do NOT resurrect this
// mechanism from git: an opt-out is a suppressed assertion, and the two named
// alternatives are a cell-by-cell pin in a repro file or a STRUCTURAL
// exclusion — a shape the generator cannot emit at all (see `single_program`).
//
// CAPABILITY FENCES (METHOD §2.2 — "an instrument is unverified until it is
// proven to detect"; `memory-safety-coverage.md` §4.1). The four `_capability_`
// tests at the bottom plant SYNTHETIC faults — never a live defect, per the
// §4.1 prong-2 amendment (twice now a fence planted on a live defect inverted to
// RED when someone else fixed it). Each fence takes a REAL measurement of a real
// clean program (so the fence also proves the stderr parse -> verdict wiring),
// perturbs it arithmetically, and asserts `verdict` names the right fault class.
//
// COST. 60 cells x 4 `--run` subprocesses = 240 runs, ~1.4s wall, split across
// five nextest test fns (one per owning type) so they parallelize. (45 cells in
// v1; the three ELIMINATOR positions added in S118 W1 per FIXME 0830 take the
// position axis from 9 to 12 — see `positions()`.) Stdlib-free
// (`PrimitivesOnly`); every subprocess gets its own tmpdir and its own env, so the
// lane is safe under nextest process isolation.
//
// v1 SCOPE — what is DELIBERATELY NOT GENERATED YET (a modest product that runs
// green and proves its own detection beats a large one that is unproven):
//   - the `--link` and REPL faces. v1 is `--run` x toggle only. The two `--link`
//     abort families this project has (0706/0772) are shape-specific and already
//     pinned cell-by-cell in `safety_oracle_lane.rs`, which owns the four-face
//     combinator; adding a link run per cell here would ~triple the wall for a
//     face that is covered. v2: run the product through `assert_safety_matrix`
//     behind `CRANELISP_SAFETY_FULL=1`.
//   - depth-2 COMPOSITION of positions (`returned ∘ captured`, `curried ∘
//     loop-carried`, …). v1 is depth-1: one position per cell. The strategy's
//     §2.2 target is depth-2; the product is written as two independent
//     enumerations precisely so composing them is a loop, not a rewrite.
//   - `vec-set`/`vec-push` COW operators as flow steps (the `MayAliasOf` family),
//     spark & macro-expansion flows (strategy §2.2 "v2"). The MATCH eliminator
//     steps are no longer on this list: S118 W1 added them as three positions
//     (FIXME 0830), with their own residual scope named at the row.
//   - the program-RESULT-heap face — see `single_program` below.
//
// spec: spec/12-runtime.md §12.3.1 — Requirements (a heap value MUST be freed when
// it is no longer reachable, and MUST NOT be freed while it is).

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant};

// ===========================================================================
// The generation space
// ===========================================================================

/// One owning type: what the flow threads, and how a cell reads an `Int` out of
/// it. `nesting` is the heap-object depth (1 = a leaf heap object, 3 = a Vec of
/// ADTs each owning a String) — the axis FIXME 0760's `MAX_DROP_GLUE_DEPTH`
/// cliff lives on.
struct OwningType {
    name: &'static str,
    /// Extra top-level definitions the type needs (ADT decl + its reader).
    defs: &'static str,
    /// The written type, for the parameter annotations that make every generated
    /// program well-typed BY CONSTRUCTION (annotations ASSERT — a generated
    /// program must never depend on inference finding a type nobody wrote).
    ty: &'static str,
    /// An expression constructing a fresh value of the type.
    mk: &'static str,
    /// A monomorphic `(Fn [ty] Int)` reader applied to the value.
    read: &'static str,
    /// What `read` returns for `mk`.
    expect: i32,
    nesting: u8,
    /// The `match` arm the ELIMINATOR positions (S118, FIXME 0830) use for this
    /// type, written as `"<pattern> <body>"`.
    ///
    /// `None` means "use the generic var-pattern arm `v (<read> v)`" — the only
    /// arm available for a type with no user constructor (`String`, `(Vec …)`).
    /// `Some(arm)` gives a CONSTRUCTOR-pattern arm, which is what makes the
    /// eliminator rows able to see FIXME 0810 at all: 0810 Face A is a
    /// constructor-pattern leak, and a var-pattern arm cannot express it. Every
    /// arm must still evaluate to `expect`, so the two eliminator rows stay
    /// value-comparable with the reader-based positions.
    ctor_arm: Option<&'static str>,
}

const ADT_DEFS: &str = "(deftype Bx (MkBx [:String s]))\n\
     (defn bxlen [:Bx b] (match b [(MkBx s) (str-len s)]))\n";

fn owning_types() -> Vec<OwningType> {
    vec![
        OwningType {
            name: "str",
            defs: "",
            ty: "String",
            mk: "\"abc\"",
            read: "str-len",
            expect: 3,
            nesting: 1,
            ctor_arm: None,
        },
        OwningType {
            name: "vec_of_scalars",
            defs: "",
            ty: "(Vec Int)",
            mk: "[1 2 3]",
            read: "vec-len",
            expect: 3,
            nesting: 1,
            ctor_arm: None,
        },
        OwningType {
            name: "vec_of_heap",
            defs: "",
            ty: "(Vec String)",
            mk: "[\"a\" \"b\" \"c\"]",
            read: "vec-len",
            expect: 3,
            nesting: 2,
            ctor_arm: None,
        },
        OwningType {
            name: "adt_with_heap_field",
            defs: ADT_DEFS,
            ty: "Bx",
            mk: "(MkBx \"abcd\")",
            read: "bxlen",
            expect: 4,
            nesting: 2,
            ctor_arm: Some("(MkBx s) (str-len s)"),
        },
        OwningType {
            name: "vec_of_adt_with_heap_field",
            defs: ADT_DEFS,
            ty: "(Vec Bx)",
            mk: "[(MkBx \"a\") (MkBx \"b\")]",
            read: "vec-len",
            expect: 2,
            nesting: 3,
            ctor_arm: None,
        },
    ]
}

/// One position: WHERE the owned value sits relative to the frame that made it.
/// Every position emits a nullary `cell` returning the read `Int`, so the
/// repeater below is position-agnostic.
struct Position {
    name: &'static str,
    emit: fn(&OwningType) -> String,
}

fn positions() -> Vec<Position> {
    vec![
        Position {
            name: "applied_in_place",
            emit: |t| format!("(defn cell [] ({} {}))\n", t.read, t.mk),
        },
        Position {
            name: "let_bound",
            emit: |t| format!("(defn cell [] (let [v {}] ({} v)))\n", t.mk, t.read),
        },
        Position {
            name: "borrowed_argument",
            emit: |t| {
                format!(
                    "(defn ba [:{} x] ({} x))\n(defn cell [] (ba {}))\n",
                    t.ty, t.read, t.mk
                )
            },
        },
        Position {
            name: "returned",
            emit: |t| {
                format!(
                    "(defn mkv [] {})\n(defn cell [] ({} (mkv)))\n",
                    t.mk, t.read
                )
            },
        },
        Position {
            name: "returned_through_1_let",
            emit: |t| {
                format!(
                    "(defn mkv [] (let [v {}] v))\n(defn cell [] ({} (mkv)))\n",
                    t.mk, t.read
                )
            },
        },
        Position {
            name: "returned_through_2_lets",
            emit: |t| {
                format!(
                    "(defn mkv [] (let [v {}] (let [w v] w)))\n(defn cell [] ({} (mkv)))\n",
                    t.mk, t.read
                )
            },
        },
        Position {
            name: "curried_partial_application",
            emit: |t| {
                format!(
                    "(defn cur [:{} x :Int y] (add-i64 ({} x) y))\n\
                     (defn cell [] (let [h (cur {})] (h 0)))\n",
                    t.ty, t.read, t.mk
                )
            },
        },
        Position {
            name: "captured_in_escaping_closure",
            emit: |t| {
                format!(
                    "(defn mkc [] (let [v {}] (fn [] ({} v))))\n\
                     (defn cell [] (let [h (mkc)] (h)))\n",
                    t.mk, t.read
                )
            },
        },
        Position {
            name: "loop_carried",
            emit: |t| {
                format!(
                    "(defn go [:Int n :{} x] (if (le-i64 n 0) ({} x) (go (sub-i64 n 1) x)))\n\
                     (defn cell [] (go 3 {}))\n",
                    t.ty, t.read, t.mk
                )
            },
        },
        // ===================================================================
        // THE ELIMINATOR AXIS (S118 W1, FIXME 0830 / `tests/plan/s118-test-plan.md`
        // §4.2). The two rows below are the MINIMUM change that would have
        // caught 0810 and 0782 — 0830's own "one row short" finding.
        //
        // WHY v1 COULD NOT SEE THEM. Every position above reads its owned value
        // through a fixed per-type reader (`str-len`, `vec-len`, `bxlen`), and a
        // reader is always a CALLEE taking the value as a parameter — so the
        // value is `Borrowed` at every elimination site v1 ever generated.
        // `bxlen` is itself a `match`, which makes this concrete: it is
        // `match_owned_temporary_scrutinee_0810.rs`'s GREEN control C2 ("match
        // inside a callee on a borrowed parameter"), reproduced verbatim in all
        // 45 cells. The harness generated the one match shape that works and no
        // other, and ran green while a 1-object-per-iteration leak and a SIGBUS
        // over-release sat in `match` over an OWNED TEMPORARY.
        //
        // So the missing axis is not an owning type and not quite a position: it
        // is HOW THE OWNED VALUE IS CONSUMED at its use site. `position` varies
        // where the value comes FROM; until now nothing varied what eliminates
        // it. These two rows put the value in match-SCRUTINEE position, where
        // the matching frame owns it.
        //
        // BOTH USE A VAR PATTERN so they generate over every owning type in the
        // product, not just the ADT ones — the same generality the reader-based
        // positions have. A ctor-pattern row would be ADT-only and is the v2
        // widening 0830 sketches (`eliminator` as a full third dimension).
        //
        // INSTRUMENT CAVEAT — BINDING, and honoured here (0830 §"Instrument
        // caveat"; plan §4.2). These rows cover the **0810 leak polarity only**.
        // The 0782 double-free polarity is `--link`-VISIBLE ONLY: a var-pattern
        // arm double-releasing an owned temporary exits 8 with `allocs=2
        // deallocs=2` under `--run` in BOTH toggles, and is a deterministic
        // signal only under `--link` (exit 134). This harness is `--run` ×
        // toggle by v1 scope, so a var-pattern row added here CANNOT see 0782 —
        // it is pinned cell-by-cell in
        // `match_owned_temporary_scrutinee_0810.rs::var_pattern_arm_consuming_owned_temporary_releases_it_once_linked`
        // instead. Routing these rows through `assert_safety_matrix` is the v2
        // upgrade; this note is the explicit alternative the caveat permits, and
        // it must NOT be deleted without the `--link` face actually landing.
        //
        // The rows assert EXACT balance like every other cell — never a
        // differential. The 0810 class is toggle-independent (identical exits
        // and counts ON vs OFF), so the standing differential face is
        // structurally blind to it; that is the FIXME-0761 blindness this
        // harness already exists to avoid re-introducing.
        // ===================================================================
        Position {
            // 0810 Face A — the scrutinee spelled INLINE. The matching frame
            // owns the temporary and must release it once the arm has taken
            // over.
            name: "matched_in_place",
            emit: |t| format!("(defn cell [] (match {} [{}]))\n", t.mk, elim_arm(t)),
        },
        Position {
            // 0810 Face B / control C1 — the SAME elimination with the
            // scrutinee LET-BOUND first. The spelling is the only difference,
            // and in the 0810 batch the two spellings have OPPOSITE faults
            // (inline leaks it, let-bound frees it too early), which is why
            // both are generated rather than one standing in for the other.
            name: "let_bound_then_matched",
            emit: |t| {
                format!(
                    "(defn cell [] (let [b {}] (match b [{}])))\n",
                    t.mk,
                    elim_arm(t)
                )
            },
        },
        Position {
            // THE ROW THAT ACTUALLY CATCHES 0810 (S118 W1, `/testing`).
            //
            // 0830 proposed the two rows above as "the minimum that would have
            // caught 0810". MEASURED at HEAD `e15ff20f`, they would NOT have:
            // both balance exactly for every owning type, including the ADT
            // constructor-pattern arm.
            //
            //   shape                                          allocs/deallocs
            //   (defn cell [] (match (MkBx "abcd") [(MkBx s) …]))      3 / 3
            //   x25 through the repeater                             51 / 51
            //   0810 A2's shape — the SAME match INSIDE a tail loop  11 / 1
            //
            // The discriminating ingredient is not "a match over an owned
            // temporary": it is a match over an owned temporary IN A
            // TAIL-RECURSIVE LOOP BODY, where the missing release is at the tail
            // jump. The two rows above put `cell` in its own frame and the
            // repeater calls it, so the loop and the match never share a frame
            // and the seam under test is never reached — the same shape of miss
            // 0830 diagnosed in v1 (a reader that borrows), one level in.
            //
            // This row closes it: the match IS the loop body, which is 0810
            // A1/A2 generalized over the whole product. Measured RED for
            // `adt_with_heap_field` (7/3) and GREEN for the var-pattern types,
            // which is the expected split — a var-pattern arm cannot express
            // 0810 Face A, and 0782's double-release is `--run`-invisible
            // (below).
            //
            // STILL NOT COVERED, named rather than implied: 0810 Face B (the
            // over-release, where the arm's extracted payload becomes the tail
            // loop's parameter and outlives the match) needs the loop to carry
            // the PAYLOAD rather than re-make the scrutinee, which needs a
            // wrapper ADT the generator does not have. It is pinned cell-by-cell
            // in `match_owned_temporary_scrutinee_0810.rs` and is the v2
            // widening here.
            name: "matched_in_tail_loop",
            emit: |t| {
                let (pat, body) = elim_arm_parts(t);
                format!(
                    "(defn go [:Int n] (match {} [{} (if (le-i64 n 0) {} (go (sub-i64 n 1)))]))\n\
                     (defn cell [] (go 2))\n",
                    t.mk, pat, body
                )
            },
        },
    ]
}

/// The single `match` arm the two eliminator positions destructure with: the
/// type's CONSTRUCTOR arm when it has one (the only arm shape that can express
/// FIXME 0810's Face A), otherwise the generic var-pattern arm (the only arm a
/// `String`/`(Vec …)` scrutinee admits, and the shape FIXME 0782 lives in).
fn elim_arm(t: &OwningType) -> String {
    let (pat, body) = elim_arm_parts(t);
    format!("{pat} {body}")
}

/// The same arm split into `(pattern, body)` — `matched_in_tail_loop` has to
/// wrap the BODY in the loop's `if`, so it needs the two halves separately.
/// `ctor_arm` is written as `"<pattern> <body>"` with the pattern being one
/// parenthesised form, so the split is at the close of that form.
fn elim_arm_parts(t: &OwningType) -> (String, String) {
    match t.ctor_arm {
        Some(arm) => {
            let close = arm
                .find(')')
                .expect("a ctor_arm's pattern must be a parenthesised form");
            (
                arm[..=close].to_string(),
                arm[close + 1..].trim().to_string(),
            )
        }
        None => ("v".to_string(), format!("({} v)", t.read)),
    }
}

/// How many times the scaled variant runs the flow. Any per-iteration leak is
/// multiplied by this, so a rate of 1 is unmissable in the reported numbers.
const ITERS: i64 = 25;

/// `main` ALWAYS returns `(primitives/pure <Int>)`.
///
/// STRUCTURAL EXCLUSION: there is no `pure <heap>` template, so the
/// program-RESULT-heap face — `main` returning an `IO` whose payload is a heap
/// value — is not generated here. It was excluded while that result leaked
/// (FIXME 0745, fixed in S118 by the program-result owner). Its evidence is
/// `program_result_owner_s116.rs` (run, link and REPL) and
/// `adt_drop_glue_underkey::entry_main_ioresult_heap_payload_toggle_off_leak_r2`.
/// Whether this product should gain a `main`-returns-heap variant is QA's
/// allocation.
fn single_program(t: &OwningType, p: &Position) -> String {
    format!(
        "{}{}(defn main [] (primitives/pure (cell)))\n",
        t.defs,
        (p.emit)(t)
    )
}

fn scaled_program(t: &OwningType, p: &Position) -> String {
    format!(
        "{}{}(defn rep [:Int n :Int acc] (if (le-i64 n 0) acc (rep (sub-i64 n 1) (cell))))\n\
         (defn main [] (primitives/pure (rep {} 0)))\n",
        t.defs,
        (p.emit)(t),
        ITERS
    )
}

// ===========================================================================
// Measurement
// ===========================================================================

/// One subprocess run's observable facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Measure {
    exit: Option<i32>,
    /// `None` when the run emitted no `[RC_STATS]` line at all — an unmeasured
    /// run, which is a FAULT, never a silent pass (the failure mode where an
    /// instrument reads nothing and reports green).
    rc: Option<(i64, i64)>,
}

impl Measure {
    fn imbalance(&self) -> Option<i64> {
        self.rc.map(|(a, d)| a - d)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Toggle {
    OwnershipOn,
    OwnershipOff,
}

fn measure(program: &str, toggle: Toggle) -> Measure {
    let mut b = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user(program)
        .env("CRANELISP_RC_STATS", "1")
        .env("CRANELISP_RC_DEC_CHECK", "1");
    if toggle == Toggle::OwnershipOff {
        b = b.env("CRANELISP_NO_OWNERSHIP", "1");
    }
    let out = b.output();
    helpers::e2e::assert_no_compiler_refusal(&out.stderr);
    let rc = out
        .stderr
        .lines()
        .find(|l| l.contains("[RC_STATS]"))
        .and_then(|line| {
            let field = |k: &str| -> Option<i64> {
                line.split_whitespace()
                    .find_map(|tok| tok.strip_prefix(k).and_then(|v| v.parse().ok()))
            };
            Some((field("allocs=")?, field("deallocs=")?))
        });
    Measure {
        exit: out.status.code(),
        rc,
    }
}

// ===========================================================================
// The verdict — the harness's detection logic, isolated as a PURE function so
// the capability fences can plant synthetic faults straight into it.
// ===========================================================================

#[derive(Debug, PartialEq, Eq)]
enum Fault {
    /// The program did not produce the expected answer.
    Value,
    /// Ownership-ON disagreed with the conservative all-Owned oracle.
    Divergence,
    /// `allocs > deallocs` — something the program owned was never freed.
    Leak { count: i64 },
    /// `deallocs > allocs` — the opposite polarity. NO residue allowance in any
    /// direction can see this, which is why it is its own fault class.
    OverRelease { count: i64 },
    /// The imbalance grew with the iteration count: a per-iteration leak, not a
    /// one-off residue.
    Scaling { per_iteration: i64 },
    /// A run produced no `[RC_STATS]` line — unmeasured, never "clean".
    NoMeasurement,
}

/// Faces 1–4 over one cell's four measurements. Every face is asserted on every
/// cell: there is no opt-out parameter and no exclusion list (see the file
/// header, "THE EXCLUSION MECHANISM IS RETIRED").
fn verdict(
    expect: i32,
    single_on: Measure,
    single_off: Measure,
    scaled_on: Measure,
    scaled_off: Measure,
) -> Vec<Fault> {
    let mut faults = Vec::new();
    let all = [single_on, single_off, scaled_on, scaled_off];

    // Face 1 — value.
    if all.iter().any(|m| m.exit != Some(expect)) {
        faults.push(Fault::Value);
    }
    // Face 2 — differential (ON vs the conservative oracle).
    if single_on.exit != single_off.exit || scaled_on.exit != scaled_off.exit {
        faults.push(Fault::Divergence);
    }
    // Faces 3/4 need measurements to exist.
    if all.iter().any(|m| m.rc.is_none()) {
        faults.push(Fault::NoMeasurement);
        return faults;
    }
    // Face 3 — EXACT balance, both polarities, both toggles.
    for m in all {
        match m.imbalance().unwrap() {
            0 => {}
            n if n > 0 => faults.push(Fault::Leak { count: n }),
            n => faults.push(Fault::OverRelease { count: -n }),
        }
    }
    // Face 4 — scaling. Reported even when face 3 already fired: a constant
    // residue and a per-iteration leak are different defects with different
    // owners, and the rate names the flow that leaks.
    for (s, k) in [(single_on, scaled_on), (single_off, scaled_off)] {
        let growth = k.imbalance().unwrap() - s.imbalance().unwrap();
        if growth != 0 {
            faults.push(Fault::Scaling {
                per_iteration: growth / (ITERS - 1),
            });
        }
    }
    faults
}

// ===========================================================================
// The sweep
// ===========================================================================

fn sweep(type_name: &str) {
    let types = owning_types();
    let t = types
        .iter()
        .find(|t| t.name == type_name)
        .expect("unknown owning type");
    let mut failures: Vec<String> = Vec::new();
    let mut run = 0usize;

    for p in positions() {
        let single = single_program(t, &p);
        let scaled = scaled_program(t, &p);
        let m = (
            measure(&single, Toggle::OwnershipOn),
            measure(&single, Toggle::OwnershipOff),
            measure(&scaled, Toggle::OwnershipOn),
            measure(&scaled, Toggle::OwnershipOff),
        );
        let faults = verdict(t.expect, m.0, m.1, m.2, m.3);
        run += 1;
        if !faults.is_empty() {
            failures.push(format!(
                "cell {}/{} (nesting {}) — {:?}\n  expected exit {}\n  \
                 single ON  {:?}\n  single OFF {:?}\n  x{ITERS} ON  {:?}\n  x{ITERS} OFF {:?}\n\
                 --- program (single) ---\n{}",
                t.name, p.name, t.nesting, faults, t.expect, m.0, m.1, m.2, m.3, single
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "[gen-ownership-flows] {} of {run} cells FAILED for owning type `{}` \
         (every cell asserts every face — there is no exclusion list).\n\n{}",
        failures.len(),
        t.name,
        failures.join("\n\n")
    );
}

// spec: spec/12-runtime.md §12.3.1 — Requirements (heap values freed exactly once).
#[test]
fn gen_flows_str_exact_balance_and_differential() {
    sweep("str");
}

// spec: spec/12-runtime.md §12.3.1 — Requirements (heap values freed exactly once).
#[test]
fn gen_flows_vec_of_scalars_exact_balance_and_differential() {
    sweep("vec_of_scalars");
}

// spec: spec/12-runtime.md §12.3.1 — Requirements (heap values freed exactly once).
#[test]
fn gen_flows_vec_of_heap_exact_balance_and_differential() {
    sweep("vec_of_heap");
}

// spec: spec/12-runtime.md §12.3.1 — Requirements (heap values freed exactly once).
#[test]
fn gen_flows_adt_with_heap_field_exact_balance_and_differential() {
    sweep("adt_with_heap_field");
}

// spec: spec/12-runtime.md §12.3.1 — Requirements (heap values freed exactly once).
#[test]
fn gen_flows_vec_of_adt_with_heap_field_exact_balance_and_differential() {
    sweep("vec_of_adt_with_heap_field");
}

// ===========================================================================
// Capability fences — the harness proving it detects each class it claims.
//
// All four plants are SYNTHETIC (§4.1 prong-2 amendment): each starts from a
// REAL measurement of a real, currently-clean program — so the fence also proves
// the `[RC_STATS]` parse and the measure -> verdict wiring are live — and then
// perturbs the numbers arithmetically. No fence depends on a live compiler
// defect, so none of them can expire when someone else's fix lands.
// ===========================================================================

/// A real, currently-balanced cell: `str` x `let_bound`. Measured, not asserted
/// clean by construction — if this ever stops balancing, the sweep above says so
/// first, and these fences say why their baseline moved.
fn fence_baseline() -> (Measure, Measure) {
    let types = owning_types();
    let t = types.iter().find(|t| t.name == "str").unwrap();
    let ps = positions();
    let p = ps.iter().find(|p| p.name == "let_bound").unwrap();
    (
        measure(&single_program(t, p), Toggle::OwnershipOn),
        measure(&scaled_program(t, p), Toggle::OwnershipOn),
    )
}

// The instrument reads real numbers, and reads them as CLEAN when they are clean.
// Without this, the three fault fences below could all pass against an instrument
// that reports a fault unconditionally.
// spec: spec/12-runtime.md §12.3.1 — Requirements.
#[test]
fn gen_flows_capability_measures_a_real_clean_cell_as_clean() {
    let (single, scaled) = fence_baseline();
    assert!(
        single.rc.is_some() && scaled.rc.is_some(),
        "the harness MUST parse an [RC_STATS] line out of a real run; it read \
         nothing (single {single:?}, scaled {scaled:?}) — an instrument that \
         measures nothing reports green forever"
    );
    let (allocs, _) = single.rc.unwrap();
    assert!(
        allocs > 0,
        "the baseline cell MUST actually allocate (got allocs={allocs}); a \
         zero-allocation baseline would make every balance assertion vacuous"
    );
    assert_eq!(
        verdict(3, single, single, scaled, scaled),
        vec![],
        "a real clean cell MUST verdict clean — otherwise the fault fences below \
         prove nothing"
    );
}

// PLANTED LEAK (synthetic): one allocation never freed, constant across
// iteration counts. MUST be reported as `Leak`, and MUST NOT be misreported as
// `Scaling` — a constant residue and a per-iteration leak are different defects.
// This is the class our own `residue <= 8` pins could not see at a residue of 1,
// so the plant is deliberately of size 1.
// spec: spec/12-runtime.md §12.3.1 — Requirements.
#[test]
fn gen_flows_capability_detects_planted_constant_leak() {
    let (single, scaled) = fence_baseline();
    let bump_allocs = |m: Measure, n: i64| Measure {
        rc: m.rc.map(|(a, d)| (a + n, d)),
        ..m
    };
    let faults = verdict(
        3,
        bump_allocs(single, 1),
        single,
        bump_allocs(scaled, 1),
        scaled,
    );
    assert!(
        faults.contains(&Fault::Leak { count: 1 }),
        "the harness MUST detect a planted CONSTANT leak of 1 allocation; got {faults:?}"
    );
    assert!(
        !faults.iter().any(|f| matches!(f, Fault::Scaling { .. })),
        "a constant leak MUST NOT be reported as scaling — the two classes are \
         distinguished by the iteration axis; got {faults:?}"
    );
}

// PLANTED OVER-RELEASE (synthetic): one more dealloc than alloc — the polarity
// NO residue allowance in any direction ever catches, and the direction that is
// a double-free rather than a leak. MUST be reported as `OverRelease`, never
// swallowed and never miscalled a leak.
// spec: spec/12-runtime.md §12.3.1 — Requirements (a heap value MUST NOT be freed
// while it is still reachable).
#[test]
fn gen_flows_capability_detects_planted_over_release() {
    let (single, scaled) = fence_baseline();
    let bump_deallocs = |m: Measure, n: i64| Measure {
        rc: m.rc.map(|(a, d)| (a, d + n)),
        ..m
    };
    let faults = verdict(
        3,
        bump_deallocs(single, 1),
        single,
        bump_deallocs(scaled, 1),
        scaled,
    );
    assert!(
        faults.contains(&Fault::OverRelease { count: 1 }),
        "the harness MUST detect a planted OVER-RELEASE of 1 dealloc — the \
         polarity a residue allowance is blind to in principle; got {faults:?}"
    );
    assert!(
        !faults.iter().any(|f| matches!(f, Fault::Leak { .. })),
        "an over-release MUST NOT be reported as a leak; got {faults:?}"
    );
}

// PLANTED SCALING FAULT (synthetic): the imbalance grows by 1 per iteration
// while the single-shot run stays clean. This is the shape of every leak S115
// shipped (0749, 0753, 0760 — all per-iteration), and the reason the harness
// runs each cell at two iteration counts. MUST be reported as `Scaling` with the
// right RATE, so a reader can tell a growing leak from a one-off residue.
// spec: spec/12-runtime.md §12.3.1 — Requirements.
#[test]
fn gen_flows_capability_detects_planted_per_iteration_scaling_leak() {
    let (single, scaled) = fence_baseline();
    let leaky_scaled = Measure {
        rc: scaled.rc.map(|(a, d)| (a + (ITERS - 1), d)),
        ..scaled
    };
    let faults = verdict(3, single, single, leaky_scaled, scaled);
    assert!(
        faults.contains(&Fault::Scaling { per_iteration: 1 }),
        "the harness MUST detect a planted PER-ITERATION leak of 1/iteration and \
         report its rate; got {faults:?}"
    );
    assert!(
        faults.contains(&Fault::Leak { count: ITERS - 1 }),
        "the scaled run's absolute imbalance MUST also be reported (the exact \
         balance face is asserted at every iteration count, not only at 1); got \
         {faults:?}"
    );
}

// UNMEASURED RUN (synthetic): a run that emitted no `[RC_STATS]` line MUST be a
// fault, not a silent pass. This is the instrument-reads-nothing failure mode
// that made an early probe of this very harness report 0/0 (and therefore
// "balanced") for programs that failed to compile.
// spec: spec/12-runtime.md §12.3.1 — Requirements.
#[test]
fn gen_flows_capability_detects_unmeasured_run() {
    let (single, scaled) = fence_baseline();
    let blind = Measure { rc: None, ..single };
    let faults = verdict(3, blind, single, scaled, scaled);
    assert!(
        faults.contains(&Fault::NoMeasurement),
        "a run with no [RC_STATS] line MUST be reported as unmeasured, never \
         treated as balanced; got {faults:?}"
    );
}

// S123 U-4: the four new axes form a product, rather than four unrelated probes.
// COW uses an Int vector so all three steps share a type and a value oracle.
fn uniform_product(consume: &str) {
    use helpers::marginal::{Child, MarginalPair};
    let mut failures = Vec::new();
    for tail in ["bare", "if", "let", "match"] {
        for cow in ["identity", "push", "set"] {
            for shadow in [false, true] {
                let label = format!("U-4 tail={tail} cow={cow} shadow={shadow} consume={consume}");
                let binder = if shadow { "a" } else { "b" };
                let update = match cow {
                    "identity" => "a",
                    "push" => "(vec-push a k)",
                    "set" => "(vec-set a 0 k)",
                    _ => unreachable!(),
                };
                let argument = match tail {
                    "bare" => "next".to_string(),
                    "if" => "(if (eq-i64 n 1) next next)".to_string(),
                    "let" => "(let [r next] r)".to_string(),
                    "match" => "(match next [r r])".to_string(),
                    _ => unreachable!(),
                };
                let result = match consume {
                    "builtin" => "(vec-len v)",
                    "callee" => "(read v)",
                    "constructor" => "(match (MkHold v) [(MkHold r) (vec-len r)])",
                    _ => unreachable!(),
                };
                let continuation = if cow == "set" {
                    let argument = argument.replace("next", "updated");
                    format!(
                        "(match next [primitives/None -91 (primitives/Some updated) (go (add-i64 n -1) {argument} spare)])"
                    )
                } else {
                    format!("(go (add-i64 n -1) {argument} spare)")
                };
                let program = |n: i32| {
                    format!(
                        "(import [primitives [pure Int add-i64 eq-i64 vec-len vec-push vec-set]])\n\
                     (deftype (Hold t) (MkHold [:t value]))\n\
                     (defn read [v] (vec-len v))\n\
                     (defn go [n v spare] (if (eq-i64 n 0) {result}\n\
                       (match v [a (let [k (match spare [{binder} (vec-len {binder})]) next {update}]\n\
                         {continuation})])))\n\
                     (defn main [] (primitives/pure (go {n} [7 8 9] [1 2])))\n"
                    )
                };
                for n in [1, 7] {
                    let mut outputs = Vec::new();
                    for off in [false, true] {
                        let leg = format!("{label} n={n} off={off}");
                        eprintln!("BEGIN {leg}");
                        let outcome = std::panic::catch_unwind(|| {
                            let armed = |src: &str| {
                                let child = Child::new(src).env("CRANELISP_RC_DEC_CHECK", "1");
                                if off {
                                    child.env("CRANELISP_NO_OWNERSHIP", "1")
                                } else {
                                    child
                                }
                            };
                            let pair =
                                MarginalPair::new(&leg, armed(&program(0)), armed(&program(n)))
                                    .measure();
                            eprintln!("{}", pair.report());
                            assert_eq!(
                                pair.control().exit_code(),
                                Some(3),
                                "{leg}: zero-iteration control: {}",
                                pair.control().stderr
                            );
                            let expected = if cow == "push" { 3 + n } else { 3 };
                            assert_eq!(
                                pair.subject().exit_code(),
                                Some(expected),
                                "{leg}: value: {}",
                                pair.subject().stderr
                            );
                            pair.assert_balanced(&leg);
                            (
                                pair.subject().exit_code(),
                                pair.subject().stdout.clone(),
                                pair.residual(),
                            )
                        });
                        match outcome {
                            Ok(output) => outputs.push(output),
                            Err(_) => failures.push(leg),
                        }
                    }
                    if outputs.len() == 2 && outputs[0] != outputs[1] {
                        failures.push(format!("{label} n={n}: moves on/off disagree: {outputs:?}"));
                    }
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "uniform product failed cells:\n{}",
        failures.join("\n")
    );
}

// spec: spec/12-runtime.md §12.3.1 — U-4: builtin consuming position.
#[test]
fn gen_uniform_builtin_consumption_differential() {
    uniform_product("builtin");
}

// spec: spec/12-runtime.md §12.3.1 — U-4: caller/callee consuming position.
#[test]
fn gen_uniform_callee_consumption_differential() {
    uniform_product("callee");
}

// spec: spec/12-runtime.md §12.3.1 — U-4: constructor field consuming position.
#[test]
fn gen_uniform_constructor_consumption_differential() {
    uniform_product("constructor");
}
