//! Shared `#[cfg(test)]` fixtures for the per-submodule `program/` test files
//! (S115 W4, FIXME 0722 — the `program/tests.rs` split).
//!
//! The 10,576-line pooled `program/tests.rs` was cut into per-production-submodule
//! sibling files so a RED attributes to ONE production unit by file (METHOD §2.2 /
//! Principle 23; `crates/cranelisp-typecheck/AGENTS.md` §"Testing").
//! Everything shared by more than one of those files — the world builders, the AST
//! constructors, the annotated-tree walkers, the assertion helpers — lives HERE,
//! once (Principle 7). It also RE-EXPORTS the common `cranelisp_types` surface, so
//! each test file needs exactly two glob imports (`use super::*;` for its own
//! production module, `use crate::program::test_support::*;` for the fixtures) and
//! no per-file import churn.

use super::*;
use cranelisp_types::ReferenceScope;

pub(crate) use crate::checker::TestFixture;
pub(crate) use cranelisp_types::{
    Binding, CallableArmId, CallableTarget, CompileContext, DefnVariant, Expr, FQSymbol,
    FQTypeName, Life, ModuleFullPath, MonoDefnVariant, MonoExpr, Symbol, TraitImpl, TraitName,
    TypeExpr, TypeName, Visibility,
};

pub(crate) fn binding_target(module: &str, name: &str) -> CallableTarget {
    CallableTarget::Binding(FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(name),
    })
}

pub(crate) fn overload_target(module: &str, name: &str, ordinal: usize) -> CallableTarget {
    CallableTarget::OverloadArm {
        owner: FQSymbol {
            module: ModuleFullPath::from(module),
            symbol: Symbol::from(name),
        },
        arm: CallableArmId::from_ordinal(ordinal).expect("test overload ordinal"),
    }
}

/// Seed what `(import [source [*]])` installs into the fixture's current
/// module: a private exposure of each of `source`'s public names. An import is
/// local to its module (spec §8.7.3), so nothing seeded here is an export.
pub(crate) fn seed_glob_import(tc: &mut TestFixture, source: &ModuleFullPath) {
    let candidates: Vec<(Symbol, cranelisp_types::NameCandidate)> = {
        let src = tc.modules.get(source).expect("source module exists");
        src.public_name_candidates()
            .map(|(name, candidate)| (name.clone(), candidate))
            .collect()
    };
    for (name, candidate) in candidates {
        tc.symbol_table_mut()
            .expose_candidate(name, candidate.source, Visibility::Private)
            .expect("test import must install");
    }
}

/// Seed what `(import [source [a b]])` installs into the fixture's current
/// module: a private exposure of each name. See `seed_glob_import`.
pub(crate) fn seed_specific_import(tc: &mut TestFixture, source: &ModuleFullPath, names: &[&str]) {
    for name in names {
        let candidates = tc
            .modules
            .get(source)
            .expect("source module exists")
            .name_candidates(&Symbol::from(*name));
        for candidate in candidates {
            tc.symbol_table_mut()
                .expose_candidate(Symbol::from(*name), candidate.source, Visibility::Private)
                .expect("test import must install");
        }
    }
}

/// Test helper: create an FQTypeName in the "test" module (used by tc_with_prims()).
pub(crate) fn test_fqtn(name: &str) -> FQTypeName {
    FQTypeName::new(ModuleFullPath::from("test"), TypeName::from(name))
}

pub(crate) fn span(start: u32, end: u32) -> Span {
    Span::new(start, end)
}

/// Create a single-sig Defn (convenience for tests).
///
/// Per S69 Submission 23: `DefnVariant.params: Vec<(Symbol, Option<TypeExpr>)>`
/// (fused) — the prior parallel-vec `params: Vec<Symbol>` +
/// `param_annotations: Vec<Option<TypeExpr>>` shape was eliminated.
pub(crate) fn make_defn(
    name: &str,
    params: Vec<Symbol>,
    param_annotations: Vec<Option<TypeExpr>>,
    body: Expr,
    visibility: Visibility,
    span: Span,
) -> Defn {
    assert_eq!(
        params.len(),
        param_annotations.len(),
        "params/annotations must lockstep"
    );
    let fused: Vec<(Symbol, Option<TypeExpr>)> = params
        .into_iter()
        .zip(param_annotations.into_iter())
        .collect();
    Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: fused,
            body,
            span,
        }],
        visibility,
        span,
    }
}

/// Create a TypeChecker with primitives imported into a "test" module.
///
/// Narrowed (FIXME 0243) from `TestFixture::new()` (= `full()`) to the
/// content the program-level pipeline tests in this file consume: builtin
/// type names + the Ring 0/1/3 primitive `Def`s + the synthetic `macros`
/// module + the `IO` type with `bind`/`pure`.
/// Only `with_special_forms()` is dropped — special forms are resolved at
/// the AST level, never via symbol-table name lookup, and no test in this
/// file probes the special-form entries. Bootstrap order requires
/// `with_builtin_type_names()` before primitives / macros / IO.
pub(crate) fn tc_with_prims() -> TestFixture {
    let mut tc = TestFixture::with_content(
        crate::builtins::FixtureBuilder::new()
            .with_builtin_type_names()
            .with_primitives()
            .with_macros_sexp()
            .with_io(),
    );
    tc.set_current_module(ModuleFullPath::from("test"));
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    tc
}

/// [`tc_with_prims`] plus the session's `primitives/Option` (`None` |
/// `(Some val)`), for sources that discharge an `Option`-returning primitive
/// such as `vec-get` with a `match`.
pub(crate) fn tc_with_prims_and_option() -> TestFixture {
    let mut tc = TestFixture::with_content(
        crate::builtins::FixtureBuilder::new()
            .with_builtin_type_names()
            .with_primitives()
            .with_macros_sexp()
            .with_io(),
    );
    let primitives = ModuleFullPath::from("primitives");
    tc.set_current_module(primitives.clone());
    let TopLevel::TypeDef {
        name,
        docstring,
        type_params,
        constructors,
        visibility,
        span,
        ..
    } = option_typedef()
    else {
        unreachable!("option_typedef builds a TypeDef")
    };
    tc.register_type_def_self(
        &name,
        &docstring,
        &type_params,
        &constructors,
        visibility,
        span,
    )
    .expect("primitives/Option must register");
    tc.set_current_module(ModuleFullPath::from("test"));
    seed_glob_import(&mut tc, &primitives);
    tc
}

/// Test helper: walk an Expr tree, recording whether any node carries an
/// `inferred_type` annotation and whether all annotations are resolved
/// (no `Type::Var`). Used by tests that previously inspected
/// `CheckResult.expr_types` — the post-slim equivalent is reading
/// `inferred_type` from annotated AST nodes.
pub(crate) fn walk_inferred_types(expr: &Expr, any_typed: &mut bool, all_resolved: &mut bool) {
    if let Some(ty) = expr.inferred_type() {
        *any_typed = true;
        if let Type::Var(_) = ty {
            *all_resolved = false;
        }
    }
    match expr {
        Expr::Apply { callee, args, .. } => {
            walk_inferred_types(callee, any_typed, all_resolved);
            for a in args {
                walk_inferred_types(a, any_typed, all_resolved);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            walk_inferred_types(cond, any_typed, all_resolved);
            walk_inferred_types(then_branch, any_typed, all_resolved);
            walk_inferred_types(else_branch, any_typed, all_resolved);
        }
        Expr::Let { bindings, body, .. } => {
            for (_, bexpr) in bindings {
                walk_inferred_types(bexpr, any_typed, all_resolved);
            }
            walk_inferred_types(body, any_typed, all_resolved);
        }
        Expr::Lambda { body, .. } => {
            walk_inferred_types(body, any_typed, all_resolved);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            walk_inferred_types(scrutinee, any_typed, all_resolved);
            for arm in arms {
                walk_inferred_types(&arm.body, any_typed, all_resolved);
            }
        }
        Expr::VecLit { elements, .. } => {
            for e in elements {
                walk_inferred_types(e, any_typed, all_resolved);
            }
        }
        Expr::Annotate { expr, .. } => {
            walk_inferred_types(expr, any_typed, all_resolved);
        }
        Expr::Trace { body, .. } => {
            walk_inferred_types(body, any_typed, all_resolved);
        }
        Expr::ParBind { bindings, body, .. } => {
            for (_, bexpr) in bindings {
                walk_inferred_types(bexpr, any_typed, all_resolved);
            }
            walk_inferred_types(body, any_typed, all_resolved);
        }
        _ => {}
    }
}

/// Register a minimal Num trait with `+` method, plus an impl for Int,
/// so tests using `(+ x y)` work after Decision 17 elimination.
pub(crate) fn register_num_trait_inline(tc: &mut TestFixture) {
    let num_decl =
        crate::traits::test_helpers::parse_trait_decl("(deftrait Num (+ [lhs rhs] self))");
    tc.register_trait_decl_self(&num_decl).unwrap();

    // impl Num for Int: + → add-i64
    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("Num"),
            ReferenceScope::Enclosing,
        ),
        target: cranelisp_types::TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("+"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("x"), None), (Symbol::from("y"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), Span::SYNTHETIC)),
                    args: vec![
                        Expr::var(Symbol::from("x"), Span::SYNTHETIC),
                        Expr::var(Symbol::from("y"), Span::SYNTHETIC),
                    ],
                    span: Span::SYNTHETIC,
                    resolved_call: None,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    };
    tc.register_trait_impl_self(&impl_).unwrap();
    tc.clear_transient_state();
}

// A `var_refs` map carrying a `VarRef::Global` verdict for EVERY `Var` span
// in `expr`, naming `test/{name}` — so the collectors, which take a callee's
// identity from its verdict (`callee_identity`, defect 1075), treat every
// callee as the table reference its spelling names. These tests exercise the
// collectors' walk, not selection or the shadow discipline.
pub(crate) fn all_var_carriers(expr: &Expr) -> HashMap<Span, cranelisp_types::VarRef> {
    fn walk(e: &Expr, m: &mut HashMap<Span, cranelisp_types::VarRef>) {
        if let Expr::Var { name, span, .. } = e {
            m.insert(
                *span,
                cranelisp_types::VarRef::Global(FQSymbol {
                    module: ModuleFullPath::from("test"),
                    symbol: name.clone(),
                }),
            );
        }
        crate::program::for_each_child_expr(e, |c| walk(c, m));
    }
    let mut m = HashMap::new();
    walk(expr, &mut m);
    m
}

/// Walk a `MonoExpr` collecting `(node_label, resolved_target)` for every
/// `Var` (labelled by its `name`) and `Apply` (labelled `"@apply"`) node.
///
/// **S114 carrier flip.** The `Option<FQSymbol>` carrier the pre-flip tests
/// assert against is now the typed `VarRef`/`ApplyRef` sums. This helper
/// projects the typed verdict back onto the pre-flip `Option<FQSymbol>` shape
/// so every downstream assertion (a table reference carries `Some(fq)`, a
/// local / ViaCallee carries `None`) reads unchanged: `VarRef::Global(fq)` /
/// `ApplyRef::Dispatch(fq)` → `Some(fq)`; `VarRef::Local` / `ApplyRef::ViaCallee`
/// → `None`.
/// A `Var`'s label for the collectors: a global's symbol, a local's binder.
/// After typecheck a variable has no other name (row MH-1b).
pub(crate) fn var_label(resolution: &cranelisp_types::VarRef) -> String {
    match resolution {
        cranelisp_types::VarRef::Global(fq) => fq.symbol.to_string(),
        cranelisp_types::VarRef::Local { binder, .. } => binder.to_string(),
    }
}

pub(crate) fn collect_resolved_targets(
    view: &SpelledView,
    out: &mut Vec<(String, Option<FQSymbol>)>,
) {
    collect_resolved_targets_in(view, &view.body, out)
}

fn collect_resolved_targets_in(
    view: &SpelledView,
    e: &MonoExpr,
    out: &mut Vec<(String, Option<FQSymbol>)>,
) {
    match e {
        MonoExpr::Var {
            resolution, span, ..
        } => {
            let rt = match resolution {
                cranelisp_types::VarRef::Global(fq) => Some(fq.clone()),
                cranelisp_types::VarRef::Local { .. } => None,
            };
            out.push((view.label(*span, resolution), rt));
        }
        MonoExpr::Apply {
            callee,
            args,
            dispatch,
            ..
        } => {
            let rt = match dispatch {
                cranelisp_types::ApplyRef::Dispatch(fq) => Some(fq.clone()),
                cranelisp_types::ApplyRef::ViaCallee => None,
            };
            out.push(("@apply".to_string(), rt));
            collect_resolved_targets_in(view, callee, out);
            for a in args {
                collect_resolved_targets_in(view, a, out);
            }
        }
        MonoExpr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_resolved_targets_in(view, cond, out);
            collect_resolved_targets_in(view, then_branch, out);
            collect_resolved_targets_in(view, else_branch, out);
        }
        MonoExpr::Let { bindings, body, .. } => {
            for (_, b) in bindings {
                collect_resolved_targets_in(view, b, out);
            }
            collect_resolved_targets_in(view, body, out);
        }
        MonoExpr::Lambda { body, .. } => collect_resolved_targets_in(view, body, out),
        MonoExpr::Match {
            scrutinee, arms, ..
        } => {
            collect_resolved_targets_in(view, scrutinee, out);
            for arm in arms {
                collect_resolved_targets_in(view, &arm.body, out);
            }
        }
        _ => {}
    }
}

/// A codegen view with the written spelling of each `Var`, by span, read
/// from the callable's source AST. After typecheck a view's `Var` carries only
/// its verdict (row MH-1b), so a test that asks what the reference written `X`
/// resolved to joins the two by span.
pub(crate) struct SpelledView {
    view: MonoDefnVariant,
    spellings: HashMap<Span, Symbol>,
}

impl std::ops::Deref for SpelledView {
    type Target = MonoDefnVariant;
    fn deref(&self) -> &MonoDefnVariant {
        &self.view
    }
}

impl SpelledView {
    fn new(view: MonoDefnVariant, ast: Option<&DefnVariant>) -> Self {
        fn walk(expr: &Expr, out: &mut HashMap<Span, Symbol>) {
            if let Expr::Var { name, span, .. } = expr {
                out.insert(*span, name.clone());
            }
            crate::program::for_each_child_expr(expr, |child| walk(child, out));
        }
        let mut spellings = HashMap::new();
        if let Some(ast) = ast {
            walk(&ast.body, &mut spellings);
        }
        SpelledView { view, spellings }
    }

    /// The written spelling of the `Var` at `span`, else its verdict's label.
    fn label(&self, span: Span, resolution: &cranelisp_types::VarRef) -> String {
        self.spellings
            .get(&span)
            .map(ToString::to_string)
            .unwrap_or_else(|| var_label(resolution))
    }
}

fn source_ast<C: cranelisp_types::CodeStore>(life: &Life<C>) -> Option<&DefnVariant> {
    match life {
        Life::Concrete { ast, .. } => ast.as_ref(),
        _ => None,
    }
}

pub(crate) fn main_codegen_view_of(tc: &TestFixture, name: &str) -> SpelledView {
    let table = tc.symbol_table();
    let binding = table
        .get(name)
        .unwrap_or_else(|| panic!("{name} has no codegen_view"));
    let view = binding
        .codegen_view()
        .cloned()
        .unwrap_or_else(|| panic!("{name} has no codegen_view"));
    let ast = binding
        .callable()
        .and_then(|callable| source_ast(&callable.arm.life));
    SpelledView::new(view, ast)
}

pub(crate) fn overload_arm_codegen_view(
    tc: &TestFixture,
    name: &str,
    ordinal: usize,
) -> SpelledView {
    let table = tc.symbol_table();
    let binding = table
        .get(name)
        .unwrap_or_else(|| panic!("missing overload `{name}`"));
    let Decl::Overloaded(declaration) = &binding.declaration else {
        panic!("`{name}` is not an overloaded declaration")
    };
    let arm = declaration
        .arms
        .get(ordinal)
        .unwrap_or_else(|| panic!("`{name}` has no arm {ordinal}"));
    match &arm.callable.life {
        Life::Concrete {
            realization: cranelisp_types::Realization::Body { view, .. },
            ast,
            ..
        } => SpelledView::new(view.clone(), ast.as_ref()),
        other => panic!("`{name}` arm {ordinal} has no codegen view: {other:?}"),
    }
}

/// Every current-module symbol name whose bare key CONTAINS `substr` — used
/// to locate a minted mono instance (`idpoly$Int`, `ga$Int`, …) without
/// hard-coding the home-qualified mangle grammar.
pub(crate) fn symbol_names_containing(tc: &TestFixture, substr: &str) -> Vec<String> {
    tc.symbol_table()
        .all_symbols()
        .map(|(n, _)| n.as_ref().to_string())
        .filter(|n| n.contains(substr))
        .collect()
}

/// The `codegen_view` of the first current-module symbol whose key contains
/// `substr` (the minted mono instance).
pub(crate) fn mono_instance_view_containing(tc: &TestFixture, substr: &str) -> SpelledView {
    let key = tc
        .symbol_table()
        .all_symbols()
        .find(|(n, e)| n.as_ref().contains(substr) && e.codegen_view().is_some())
        .map(|(n, _)| n.as_ref().to_string())
        .unwrap_or_else(|| panic!("no mono instance with codegen_view contains `{substr}`"));
    main_codegen_view_of(tc, &key)
}

/// Walk a `MonoExpr` collecting `(name, VarRef)` for every `Var` node — the
/// typed-carrier sibling of `collect_resolved_targets` (S114 binder-provenance
/// pins).
pub(crate) fn collect_var_resolutions(
    view: &SpelledView,
    out: &mut Vec<(String, cranelisp_types::VarRef)>,
) {
    collect_var_resolutions_in(view, &view.body, out)
}

fn collect_var_resolutions_in(
    view: &SpelledView,
    e: &MonoExpr,
    out: &mut Vec<(String, cranelisp_types::VarRef)>,
) {
    if let MonoExpr::Var {
        resolution, span, ..
    } = e
    {
        out.push((view.label(*span, resolution), resolution.clone()));
    }
    match e {
        MonoExpr::Apply { callee, args, .. } => {
            collect_var_resolutions_in(view, callee, out);
            for a in args {
                collect_var_resolutions_in(view, a, out);
            }
        }
        MonoExpr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_var_resolutions_in(view, cond, out);
            collect_var_resolutions_in(view, then_branch, out);
            collect_var_resolutions_in(view, else_branch, out);
        }
        MonoExpr::Let { bindings, body, .. } => {
            for (_, b) in bindings {
                collect_var_resolutions_in(view, b, out);
            }
            collect_var_resolutions_in(view, body, out);
        }
        MonoExpr::Lambda { body, .. } => collect_var_resolutions_in(view, body, out),
        MonoExpr::Match {
            scrutinee, arms, ..
        } => {
            collect_var_resolutions_in(view, scrutinee, out);
            for arm in arms {
                collect_var_resolutions_in(view, &arm.body, out);
            }
        }
        _ => {}
    }
}

/// The enclosing fn's own storage FQ, for the "must NOT carry this" asserts.
pub(crate) fn enclosing_test_fq(name: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from("test"),
        symbol: Symbol::from(name),
    }
}

/// Walk a `MonoExpr` collecting every reachable `MonoMatchArm.resolved_ctor`
/// (source order).
pub(crate) fn collect_resolved_ctors(e: &MonoExpr, out: &mut Vec<Option<FQSymbol>>) {
    match e {
        MonoExpr::Match {
            scrutinee, arms, ..
        } => {
            collect_resolved_ctors(scrutinee, out);
            for arm in arms {
                out.push(arm.resolved_ctor.clone());
                collect_resolved_ctors(&arm.body, out);
            }
        }
        MonoExpr::Apply { callee, args, .. } => {
            collect_resolved_ctors(callee, out);
            for a in args {
                collect_resolved_ctors(a, out);
            }
        }
        MonoExpr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_resolved_ctors(cond, out);
            collect_resolved_ctors(then_branch, out);
            collect_resolved_ctors(else_branch, out);
        }
        MonoExpr::Let { bindings, body, .. } => {
            for (_, b) in bindings {
                collect_resolved_ctors(b, out);
            }
            collect_resolved_ctors(body, out);
        }
        MonoExpr::Lambda { body, .. } => collect_resolved_ctors(body, out),
        _ => {}
    }
}

/// Find a mono-instance ctor-pattern view in `module`: scan every mangled
/// mono `Def` (name contains `mangle_frag`) whose `codegen_view` body holds
/// a ctor-pattern arm, and return that FIRST arm's `resolved_ctor`. Outer
/// `Option` = a mono ctor-pattern view was found; inner = its carrier.
pub(crate) fn mono_match_arm_ctor(
    tc: &TestFixture,
    module: &str,
    mangle_frag: &str,
) -> Option<Option<FQSymbol>> {
    let st = tc.modules.get(&ModuleFullPath::from(module))?;
    for (name, entry) in st.all_symbols() {
        if !name.as_ref().contains(mangle_frag) {
            continue;
        }
        if let Some(v) = entry.codegen_view() {
            let mut ctors = Vec::new();
            collect_resolved_ctors(&v.body, &mut ctors);
            if let Some(first) = ctors.into_iter().next() {
                return Some(first);
            }
        }
    }
    None
}

/// Helper to build a CompileContext for test module.
pub(crate) fn test_ctx() -> CompileContext {
    CompileContext {
        module: ModuleFullPath::from("test"),
        codegen: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
    }
}

/// Helper to build a multi-sig Defn.
pub(crate) fn make_multi_defn(name: &str, variants: Vec<DefnVariant>, span: Span) -> Defn {
    Defn {
        name: Symbol::from(name),
        docstring: None,
        variants,
        visibility: Visibility::Public,
        span,
    }
}

/// Helper: create a CompileContext for the "test" module (check_form tests).
pub(crate) fn cf_test_ctx() -> CompileContext {
    CompileContext {
        module: ModuleFullPath::from("test"),
        codegen: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
    }
}

/// Helper: build an "inc" defn: (defn inc [x] (add-i64 x 1))
pub(crate) fn make_inc_defn() -> Defn {
    make_defn(
        "inc",
        vec![Symbol::from("x")],
        vec![None],
        Expr::Apply {
            callee: Box::new(Expr::var(Symbol::from("add-i64"), span(16, 23))),
            args: vec![
                Expr::var(Symbol::from("x"), span(24, 25)),
                Expr::IntLit {
                    value: 1,
                    span: span(26, 27),
                    inferred_type: None,
                },
            ],
            span: span(15, 28),
            resolved_call: None,
            inferred_type: None,
        },
        Visibility::Public,
        span(0, 29),
    )
}

/// Helper: build a Color typedef with Red and Green constructors.
pub(crate) fn make_color_typedef() -> TopLevel {
    TopLevel::TypeDef {
        name: TypeName::from("Color"),
        docstring: None,
        type_params: vec![],
        constructors: vec![
            cranelisp_types::ConstructorDef {
                name: Symbol::from("Red"),
                docstring: None,
                fields: vec![],
                span: span(200, 203),
            },
            cranelisp_types::ConstructorDef {
                name: Symbol::from("Green"),
                docstring: None,
                fields: vec![],
                span: span(204, 209),
            },
        ],
        visibility: Visibility::Public,
        span: span(190, 210),
    }
}

/// Helper: build an is-red defn that matches on Color.
pub(crate) fn make_is_red_defn() -> Defn {
    Defn {
        name: Symbol::from("is-red"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("c"), None)],
            body: Expr::Match {
                scrutinee: Box::new(Expr::var(Symbol::from("c"), span(230, 231))),
                arms: vec![
                    cranelisp_types::MatchArm {
                        pattern: cranelisp_types::Pattern::Constructor {
                            name: cranelisp_types::SymbolRef::new(
                                None,
                                Symbol::from("Red"),
                                ReferenceScope::Enclosing,
                            ),
                            bindings: vec![],
                            span: span(233, 236),
                        },
                        body: Expr::BoolLit {
                            value: true,
                            span: span(237, 241),
                            inferred_type: None,
                        },
                        span: span(233, 241),
                    },
                    cranelisp_types::MatchArm {
                        pattern: cranelisp_types::Pattern::Wildcard {
                            span: span(242, 243),
                        },
                        body: Expr::BoolLit {
                            value: false,
                            span: span(244, 249),
                            inferred_type: None,
                        },
                        span: span(242, 249),
                    },
                ],
                span: span(224, 250),
                compiler_generated: false,
                inferred_type: None,
            },
            span: span(211, 251),
        }],
        visibility: Visibility::Public,
        span: span(211, 251),
    }
}

/// Helper: build the forward-reference program (double calls add-self).
pub(crate) fn make_forward_ref_program() -> Vec<TopLevel> {
    vec![
        TopLevel::Defn(Defn {
            name: Symbol::from("double"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-self"), span(318, 326))),
                    args: vec![Expr::var(Symbol::from("x"), span(327, 328))],
                    span: span(317, 329),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(300, 330),
            }],
            visibility: Visibility::Public,
            span: span(300, 330),
        }),
        TopLevel::Defn(Defn {
            name: Symbol::from("add-self"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("y"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), span(348, 355))),
                    args: vec![
                        Expr::var(Symbol::from("y"), span(356, 357)),
                        Expr::var(Symbol::from("y"), span(358, 359)),
                    ],
                    span: span(347, 360),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(331, 361),
            }],
            visibility: Visibility::Public,
            span: span(331, 361),
        }),
    ]
}

// ---- Category 1: Behavioral Identity ----

/// Walk an Expr tree and collect all (span, inferred_type) pairs.
pub(crate) fn collect_inferred_types(expr: &Expr, out: &mut Vec<(Span, Option<Type>)>) {
    out.push((expr.span(), expr.inferred_type().cloned()));
    match expr {
        Expr::Apply { callee, args, .. } => {
            collect_inferred_types(callee, out);
            for arg in args {
                collect_inferred_types(arg, out);
            }
        }
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => {
            for (_, binding_expr) in bindings {
                collect_inferred_types(binding_expr, out);
            }
            collect_inferred_types(body, out);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_inferred_types(cond, out);
            collect_inferred_types(then_branch, out);
            collect_inferred_types(else_branch, out);
        }
        Expr::Lambda { body, .. } => {
            collect_inferred_types(body, out);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_inferred_types(scrutinee, out);
            for arm in arms {
                collect_inferred_types(&arm.body, out);
            }
        }
        Expr::Annotate { expr: inner, .. } => {
            collect_inferred_types(inner, out);
        }
        Expr::VecLit { elements, .. } => {
            for elem in elements {
                collect_inferred_types(elem, out);
            }
        }
        Expr::Trace { body, .. } => {
            collect_inferred_types(body, out);
        }
        _ => {}
    }
}

/// Find the resolved_call on an Apply node with a given span.
pub(crate) fn find_resolved_call(expr: &Expr, target_span: Span) -> Option<ResolvedCall> {
    if let Expr::Apply {
        resolved_call,
        span,
        callee,
        args,
        ..
    } = expr
    {
        if *span == target_span {
            return resolved_call.as_ref().map(|rc| *rc.clone());
        }
        if let Some(rc) = find_resolved_call(callee, target_span) {
            return Some(rc);
        }
        for arg in args {
            if let Some(rc) = find_resolved_call(arg, target_span) {
                return Some(rc);
            }
        }
    }
    match expr {
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => {
            for (_, binding_expr) in bindings {
                if let Some(rc) = find_resolved_call(binding_expr, target_span) {
                    return Some(rc);
                }
            }
            find_resolved_call(body, target_span)
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => find_resolved_call(cond, target_span)
            .or_else(|| find_resolved_call(then_branch, target_span))
            .or_else(|| find_resolved_call(else_branch, target_span)),
        Expr::Lambda { body, .. } => find_resolved_call(body, target_span),
        Expr::Match {
            scrutinee, arms, ..
        } => find_resolved_call(scrutinee, target_span).or_else(|| {
            arms.iter()
                .find_map(|arm| find_resolved_call(&arm.body, target_span))
        }),
        Expr::Annotate { expr: inner, .. } | Expr::Trace { body: inner, .. } => {
            find_resolved_call(inner, target_span)
        }
        _ => None,
    }
}

/// Build a two-variant multi-sig `add` defn:
///   (defn add
///     ([:Int a :Int b]   (add-i64 a b))
///     ([:Float a :Float b] (add-f64 a b)))
pub(crate) fn make_add_multi_sig_int_float() -> Defn {
    make_multi_defn(
        "add",
        vec![
            DefnVariant {
                params: vec![
                    (
                        Symbol::from("a"),
                        Some(TypeExpr::Named(cranelisp_types::TypeRef::new(
                            None,
                            TypeName::from("Int"),
                            ReferenceScope::Enclosing,
                        ))),
                    ),
                    (
                        Symbol::from("b"),
                        Some(TypeExpr::Named(cranelisp_types::TypeRef::new(
                            None,
                            TypeName::from("Int"),
                            ReferenceScope::Enclosing,
                        ))),
                    ),
                ],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), span(510, 517))),
                    args: vec![
                        Expr::var(Symbol::from("a"), span(518, 519)),
                        Expr::var(Symbol::from("b"), span(520, 521)),
                    ],
                    span: span(509, 522),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(505, 523),
            },
            DefnVariant {
                params: vec![
                    (
                        Symbol::from("a"),
                        Some(TypeExpr::Named(cranelisp_types::TypeRef::new(
                            None,
                            TypeName::from("Float"),
                            ReferenceScope::Enclosing,
                        ))),
                    ),
                    (
                        Symbol::from("b"),
                        Some(TypeExpr::Named(cranelisp_types::TypeRef::new(
                            None,
                            TypeName::from("Float"),
                            ReferenceScope::Enclosing,
                        ))),
                    ),
                ],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-f64"), span(530, 537))),
                    args: vec![
                        Expr::var(Symbol::from("a"), span(538, 539)),
                        Expr::var(Symbol::from("b"), span(540, 541)),
                    ],
                    span: span(529, 542),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(525, 543),
            },
        ],
        span(500, 544),
    )
}

/// Register a single-method trait `name` whose method `method` takes a
/// `Self`-typed param and returns `Int`, plus an `impl name for Int` whose
/// method body is `(add-i64 self self)` — into the fixture's CURRENT module.
/// Used by the cross-module mono test so an imported constrained fn's body
/// has a trait method to dispatch (FIXME 0355). `add-i64` is a Ring-0
/// primitive (`(Fn [Int Int] Int)`); applying it to `self` twice keeps the
/// impl body trivially `(Fn [Int] Int)`-typed.
pub(crate) fn register_int_returning_trait(tc: &mut TestFixture, name: &str, method: &str) {
    let decl = crate::traits::test_helpers::parse_trait_decl(&format!(
        "(deftrait {name} ({method} [self] Int))"
    ));
    tc.register_trait_decl_self(&decl).unwrap();

    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from(name),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from(method),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("self"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), Span::SYNTHETIC)),
                    args: vec![
                        Expr::var(Symbol::from("self"), Span::SYNTHETIC),
                        Expr::var(Symbol::from("self"), Span::SYNTHETIC),
                    ],
                    span: Span::SYNTHETIC,
                    resolved_call: None,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    };
    tc.register_trait_impl_self(&impl_).unwrap();
    tc.clear_transient_state();
}

// Vec has no dedicated `Type` variant; it is encoded as
// `Type::ADT(primitives/Vec, [elem])` (see builtins.rs
// `register_builtin_type_names`). The over-unification defect stamps this
// ADT onto the accumulator var.
pub(crate) fn is_vec(t: &Type) -> bool {
    matches!(t, Type::ADT(name, _) if name.name.as_ref() == "Vec")
}

/// Register a minimal single-method trait `name` (method `method` with a
/// `Self`-typed parameter and `Bool` return) in the fixture's current
/// module, so a `Bounds([..])` param annotation can resolve it.
pub(crate) fn register_marker_trait(tc: &mut TestFixture, name: &str, method: &str) {
    let decl = crate::traits::test_helpers::parse_trait_decl(&format!(
        "(deftrait {name} ({method} [self] Bool))"
    ));
    tc.register_trait_decl_self(&decl).unwrap();
    tc.clear_transient_state();
}

/// Parse + build a whole program from source and assert it fails to check.
/// Mirrors the legacy `assert_type_error(src, "")` helper at the typecheck
/// seam (no REPL / no binary).
pub(crate) fn assert_check_rejects(src: &str) {
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse(src).expect("parse must succeed");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms must succeed");
    let result = tc.check(
        &program,
        &test_ctx(),
        cranelisp_types::ModuleStrategy::Additive,
    );
    assert!(result.is_err(), "expected a type error for {src:?}, got Ok");
}

/// Register an `Option` ADT (`None` | `(Some [v])`) in the current `test`
/// module — the result-only-var shape needs `None`. Returns the TopLevel.
pub(crate) fn option_typedef() -> TopLevel {
    TopLevel::TypeDef {
        name: TypeName::from("Option"),
        docstring: None,
        type_params: vec![Symbol::from("a")],
        constructors: vec![
            cranelisp_types::ConstructorDef {
                name: Symbol::from("None"),
                docstring: None,
                fields: vec![],
                span: Span::SYNTHETIC,
            },
            cranelisp_types::ConstructorDef {
                name: Symbol::from("Some"),
                docstring: None,
                fields: vec![cranelisp_types::FieldDef {
                    name: Symbol::from("v"),
                    type_expr: TypeExpr::TypeVar(Symbol::from("a")),
                    span: Span::SYNTHETIC,
                }],
                span: Span::SYNTHETIC,
            },
        ],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    }
}

/// `(defn identity [x] x)` — the polymorphic identity, used to produce an
/// unpinned `(Option a)` value as `(identity None)` (the call does not pin
/// the var; `identity`'s result is `a`, instantiated to `(Option a)`).
pub(crate) fn identity_defn() -> TopLevel {
    TopLevel::Defn(make_defn(
        "identity",
        vec![Symbol::from("x")],
        vec![None],
        Expr::var(Symbol::from("x"), span(20, 21)),
        Visibility::Public,
        span(10, 22),
    ))
}

/// `(identity None)` — an `Apply` producing the unpinned `(Option a)` value.
pub(crate) fn identity_none(call_span: Span) -> Expr {
    Expr::Apply {
        callee: Box::new(Expr::var(
            Symbol::from("identity"),
            span(call_span.start, call_span.start + 8),
        )),
        args: vec![Expr::var(
            Symbol::from("None"),
            span(call_span.start + 9, call_span.end),
        )],
        span: call_span,
        resolved_call: None,
        inferred_type: None,
    }
}

/// `(defn consume [y] 0)` — discards its arg, returns a concrete `Int`. Used
/// to bury an ambiguous value in a value position while keeping the enclosing
/// defn `m`'s OWN result type concrete (`(Fn [] Int)`, no free var) so the
/// offending var is genuinely free-at-root, not quantified into `m`'s scheme.
pub(crate) fn consume_defn() -> TopLevel {
    TopLevel::Defn(make_defn(
        "consume",
        vec![Symbol::from("y")],
        vec![None],
        Expr::IntLit {
            value: 0,
            span: span(30, 31),
            inferred_type: None,
        },
        Visibility::Public,
        span(28, 32),
    ))
}

/// Wrap `inner` (the value position under test) in `(consume <inner>)` so the
/// enclosing `m`'s result is concrete `Int`. Returns the wrapping body.
pub(crate) fn consume_wrap(inner: Expr) -> Expr {
    let inner_span = inner.span();
    Expr::Apply {
        callee: Box::new(Expr::var(Symbol::from("consume"), span(101, 108))),
        args: vec![inner],
        span: span(100, inner_span.end + 1),
        resolved_call: None,
        inferred_type: None,
    }
}

/// Assert checking `[Option, identity, consume, defn m with `body`]` rejects
/// with an "ambiguous" error (the §3.11.1 position-complete verdict). `m`'s
/// own result is kept concrete by `consume_wrap` so the offending var is
/// free-at-root (not a quantified scheme var).
pub(crate) fn assert_ambiguous(body: Expr, what: &str) {
    let mut tc = tc_with_prims();
    let ctx = cf_test_ctx();
    let m = TopLevel::Defn(make_defn(
        "m",
        vec![],
        vec![],
        body,
        Visibility::Public,
        span(100, 200),
    ));
    let result = tc.check(
        &[option_typedef(), identity_defn(), consume_defn(), m],
        &ctx,
        ModuleStrategy::Additive,
    );
    let err = result.err().unwrap_or_else(|| {
        panic!("an unpinned `(Option a)` value in a {what} must be rejected as ambiguous (§3.11.1)")
    });
    let msg = format!("{err}").to_lowercase();
    assert!(
        msg.contains("ambiguous"),
        "the §3.11.1 rejection at a {what} must name 'ambiguous'; got: {msg}",
    );
}

/// Read the `callees` list off a module entry (owned copy).
pub(crate) fn callees_of(tc: &TestFixture, module: &str, name: &str) -> Vec<FQSymbol> {
    let path = ModuleFullPath::from(module);
    let guard = tc.modules.get(&path).expect("module exists");
    guard
        .get(name)
        .unwrap_or_else(|| panic!("`{name}` not found in module `{module}`"))
        .callees()
        .to_vec()
}

pub(crate) fn fq_sym(module: &str, symbol: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(symbol),
    }
}

/// Parse + check `src` in the fixture's current module.
pub(crate) fn check_src(tc: &mut TestFixture, src: &str) {
    let sexps = cranelisp_frontend::parse(src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program)
        .unwrap_or_else(|e| panic!("check failed for:\n{src}\n error: {e:?}"));
}

/// Collect the authored owner of the first `SigDispatch` target found on any
/// Apply node in a body Expr tree.
pub(crate) fn first_sig_dispatch(expr: &Expr) -> Option<String> {
    if let Expr::Apply {
        callee,
        args,
        resolved_call,
        ..
    } = expr
    {
        if let Some(ResolvedCall::SigDispatch { target }) = resolved_call.as_deref() {
            let owner = match target {
                CallableTarget::Binding(owner)
                | CallableTarget::OverloadArm { owner, .. }
                | CallableTarget::MacroClause { owner, .. } => owner,
                _ => return None,
            };
            return Some(owner.symbol.as_ref().to_string());
        }
        if let Some(m) = first_sig_dispatch(callee) {
            return Some(m);
        }
        for a in args {
            if let Some(m) = first_sig_dispatch(a) {
                return Some(m);
            }
        }
    }
    None
}

/// Does any `Var` node in the tree carry the given name? (fn-value rewrite
/// witness for signature (b)).
pub(crate) fn body_has_var_named(expr: &Expr, target: &str) -> bool {
    match expr {
        Expr::Var { name, .. } => name.as_ref() == target,
        Expr::Apply { callee, args, .. } => {
            body_has_var_named(callee, target) || args.iter().any(|a| body_has_var_named(a, target))
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            body_has_var_named(cond, target)
                || body_has_var_named(then_branch, target)
                || body_has_var_named(else_branch, target)
        }
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => {
            bindings.iter().any(|(_, b)| body_has_var_named(b, target))
                || body_has_var_named(body, target)
        }
        Expr::Lambda { body, .. }
        | Expr::Annotate { expr: body, .. }
        | Expr::Trace { body, .. } => body_has_var_named(body, target),
        Expr::VecLit { elements, .. } => elements.iter().any(|e| body_has_var_named(e, target)),
        _ => false,
    }
}

/// The stored annotated body of `name` in the fixture's current module.
pub(crate) fn stored_body(tc: &TestFixture, name: &str) -> Expr {
    let table = tc.symbol_table();
    let callable = table
        .get(name)
        .and_then(Binding::callable)
        .unwrap_or_else(|| panic!("`{name}` has no stored callable"));
    match &callable.arm.life {
        Life::Concrete {
            ast: Some(variant), ..
        }
        | Life::Template {
            body: TemplateBody::Ast(variant),
            ..
        } => variant.body.clone(),
        _ => panic!("`{name}` has no stored annotated body"),
    }
}

// The signature-(c) fixture, mirroring the e2e FOLD_MODULE: a same-module
// generic fold (`vreduce`/`vreduce-loop`) whose helper threads a polymorphic
// accumulator, and `vconcat` — a fold-bodied generic passing the builtin
// `vec-push` as a VALUE into the fold.
pub(crate) const FOLD_SRC: &str = "\
    (defn vreduce [f init v] (vreduce-loop f init v (vec-len v) 0))\n\
    (defn vreduce-loop [f acc v :primitives/Int len :primitives/Int i]\n  \
      (if (ge-i64 i len) acc\n    \
        (vreduce-loop f (match (vec-get v i) [(Some x) (f acc x) None acc]) v len (add-i64 i 1))))\n\
    (defn vconcat [va vb] (vreduce vec-push va vb))";

/// An accessor view's stamps: the scrutinee's, the `match`'s and the arm
/// body's types, and the arm's constructor identity.
pub(crate) fn accessor_stamps(
    view: &cranelisp_types::MonoDefnVariant,
) -> (
    cranelisp_types::ConcreteType,
    cranelisp_types::ConcreteType,
    cranelisp_types::ConcreteType,
    Option<FQSymbol>,
) {
    let cranelisp_types::MonoExpr::Match {
        scrutinee,
        arms,
        ty,
        ..
    } = &view.body
    else {
        panic!("an accessor body is a match: {:?}", view.body)
    };
    let [arm] = arms.as_slice() else {
        panic!("one arm: {arms:?}")
    };
    (
        scrutinee.ty().clone(),
        ty.clone(),
        arm.body.ty().clone(),
        arm.resolved_ctor.clone(),
    )
}
