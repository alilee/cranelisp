//! The world and the seam table shared by the dispatch-refinement rows
//! (`design/typecheck/traits.md` §7.0.2–§7.0.4): each way a trait method is
//! used, written as a definition with a hole for what consumes its result.

use cranelisp_types::{
    ApplyRef, Binding, CallableTarget, Decl, FQSymbol, Life, ModuleFullPath, MonoDefnVariant,
    MonoExpr, ResolvedCall, Scheme, Span, Type, VarRef,
};

use super::test_support::{seed_specific_import, tc_with_prims};
use crate::checker::{CheckState, TestFixture};

/// `zz` and `m` are unannotated defaults; `z2` takes its receiver last.
pub(crate) const WORLD: &str = "(deftrait Z (zz [self] 7))\n\
     (deftrait T (m [self :primitives/Int y] (primitives/add-i64 y 1)))\n\
     (deftrait Z2 (z2 [:primitives/Int n self] (primitives/add-i64 n 6)))\n\
     (defn use-str [:primitives/String s] (primitives/str-len s))\n\
     (defn ap [f x] (f x))\n";

/// [`WORLD`] with defaults that fix no result: `pk`'s clauses differ in theirs,
/// so an override may have any type. At `Int` the two worlds agree.
pub(crate) const OPEN_WORLD: &str = "(defn pk ([:primitives/Int x] 7) ([:primitives/Bool x] \"b\"))\n\
     (deftrait (Z [r]) (zz [self] r))\n\
     (deftrait (T [r]) (m [self :primitives/Int y] r))\n\
     (deftrait (Z2 [r]) (z2 [:primitives/Int n self] r))\n\
     (defn use-str [:primitives/String s] (primitives/str-len s))\n\
     (defn ap [f x] (f x))\n";

pub(crate) const INT_IMPLS: &str =
    "(impl Z primitives/Int)\n(impl T primitives/Int)\n(impl Z2 primitives/Int)\n";

/// The `Int` implementations of [`OPEN_WORLD`]'s traits, whose methods are
/// required.
pub(crate) const OPEN_INT_IMPLS: &str = "(impl Z primitives/Int (defn zz [self] 7))\n\
     (impl T primitives/Int (defn m [self y] 7))\n\
     (impl Z2 primitives/Int (defn z2 [n self] 7))\n";

/// The overrides return their receiver, which only [`OPEN_WORLD`] lets them:
/// each trait's parameter is its result.
pub(crate) const STRING_IMPLS: &str = "(impl Z primitives/String (defn zz [self] self))\n\
     (impl T primitives/String (defn m [self y] self))\n\
     (impl Z2 primitives/String (defn z2 [n self] self))\n";

pub(crate) const BOX: &str = "(deftype (Box a) (Bx [:a v]))\n";
pub(crate) const BOX_INHERITS: &str = "(impl Z (Box a))\n(impl T (Box a))\n(impl Z2 (Box a))\n";
/// Overrides over [`OPEN_WORLD`].
pub(crate) const BOX_OVERRIDES: &str = "(impl Z (Box a) (defn zz [self] (match self [(Bx v) v])))\n\
     (impl T (Box a) (defn m [self y] (match self [(Bx v) v])))\n\
     (impl Z2 (Box a) (defn z2 [n self] (match self [(Bx v) v])))\n";

/// A receiver to use a method at: its value, and a body-level use that fixes a
/// variable `x` to its type.
#[derive(Clone, Copy)]
pub(crate) struct Receiver {
    pub(crate) value: &'static str,
    pub(crate) fixes_x: &'static str,
}

pub(crate) const INT: Receiver = Receiver {
    value: "3",
    fixes_x: "(primitives/add-i64 x 0)",
};
pub(crate) const STRING: Receiver = Receiver {
    value: "\"s\"",
    fixes_x: "(primitives/str-len x)",
};
pub(crate) const INT_BOX: Receiver = Receiver {
    value: "(Bx 3)",
    fixes_x: "(match x [(Bx w) (primitives/add-i64 w 0)])",
};
pub(crate) const STRING_BOX: Receiver = Receiver {
    value: "(Bx \"s\")",
    fixes_x: "(match x [(Bx w) (primitives/str-len w)])",
};

/// One seam that selects an implementation: its name, and the definition of
/// `u` whose use of the method is at `receiver` with its result in `consume`,
/// a template holding `{}`.
pub(crate) struct Seam {
    pub(crate) name: &'static str,
    params: &'static str,
    /// `{r}` is the receiver's value, `{fix}` fixes `x`, `{c:…}` is consumed.
    body: &'static str,
}

impl Seam {
    /// The body's expression, with its result consumed by `consume`.
    pub(crate) fn expression(&self, receiver: Receiver, consume: &str) -> String {
        let open = self.body.find("{c:").expect("a consumed result");
        let close = self.body.find(":c}").expect("a consumed result");
        let inner = &self.body[open + 3..close];
        format!(
            "{}{}{}",
            &self.body[..open],
            consume.replace("{}", inner),
            &self.body[close + 3..]
        )
        .replace("{r}", receiver.value)
        .replace("{fix}", receiver.fixes_x)
    }

    /// Whether the seam needs no parameter, so it can stand in any body.
    pub(crate) fn is_expression(&self) -> bool {
        self.params.is_empty()
    }

    pub(crate) fn definition(&self, name: &str, receiver: Receiver, consume: &str) -> String {
        format!(
            "(defn {name} [{}] {})\n",
            self.params,
            self.expression(receiver, consume)
        )
    }
}

const fn seam(name: &'static str, params: &'static str, body: &'static str) -> Seam {
    Seam { name, params, body }
}

/// Every seam, in §7.0.2's order. `expr` seams have no parameter.
pub(crate) const SEAMS: &[Seam] = &[
    seam("saturated call", "", "{c:(zz {r}):c}"),
    seam("partial call, immediate", "", "{c:((m {r}) 4):c}"),
    seam("partial call, bound", "", "(let [h (m {r})] {c:(h 4):c})"),
    seam("receiver supplied later", "", "{c:((z2 1) {r}):c}"),
    seam(
        "receiver fixed later",
        "x",
        "(let [r (zz x)] (let [fixed {fix}] {c:r:c}))",
    ),
    seam("value, bound", "", "(let [g m] {c:(g {r} 4):c})"),
    seam("value, passed", "", "{c:(ap zz {r}):c}"),
];

/// The legs of one row, run independently so a failure names every leg that
/// fails and no other.
#[derive(Default)]
pub(crate) struct Legs {
    failed: Vec<String>,
}

impl Legs {
    pub(crate) fn run(&mut self, label: impl Into<String>, leg: impl FnOnce()) {
        if let Err(cause) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(leg)) {
            let cause = cause
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| cause.downcast_ref::<&str>().map(ToString::to_string))
                .unwrap_or_default();
            self.failed.push(format!("[{}] {cause}", label.into()));
        }
    }

    pub(crate) fn finish(self) {
        assert!(self.failed.is_empty(), "LEGS\n{}", self.failed.join("\n"));
    }
}

/// Check `source` as one cluster in `module`, in a fresh cluster state: one
/// REPL turn, or one module's forms.
pub(crate) fn turn_in(tc: &mut TestFixture, module: &str, source: &str) -> Result<(), String> {
    let module = ModuleFullPath::from(module);
    tc.set_current_module(module.clone());
    tc.state = CheckState::new(module);
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.check_program_self(&forms)
        .map(|_| ())
        .map_err(|error| error.message().to_string())
}

/// Check `source` as one cluster of `module` with a staging table, as a REPL
/// turn over the live tables is checked. Nothing is published: a later turn
/// sees the world as it was.
pub(crate) fn staged_turn_in(
    tc: &TestFixture,
    module: &str,
    source: &str,
) -> Result<cranelisp_types::SymbolTable, (String, Span)> {
    let module = ModuleFullPath::from(module);
    let entries = cranelisp_frontend::parse(source)
        .expect("parse")
        .iter()
        .flat_map(|sexp| cranelisp_frontend::build_form(sexp).expect("build"))
        .collect();
    let mut staging = cranelisp_types::SymbolTable::new_with_params(module.clone());
    let checked = crate::check_forms(
        entries,
        &mut crate::SymbolTableAccess::cluster(&tc.modules, &mut staging, module),
        &tc.modules,
        &tc.module_aliases,
        &tc.prelude_fallback,
    );
    crate::checker::test_support::publish_held_impl_shells(&mut staging);
    match checked {
        Ok(_) => Ok(staging),
        Err(crate::CheckError::TypeError { message, location }) => Err((message, location.span)),
        Err(other) => panic!("{other:?}"),
    }
}

pub(crate) fn turn(tc: &mut TestFixture, source: &str) -> Result<(), String> {
    turn_in(tc, "test", source)
}

pub(crate) fn accepted(source: &str) -> TestFixture {
    let mut tc = tc_with_prims();
    if let Err(message) = turn(&mut tc, source) {
        panic!("refused: {message}\n{source}");
    }
    tc
}

/// The refusal of `source` as one cluster, with its span.
pub(crate) fn refusal(source: &str) -> (String, Span) {
    let mut tc = tc_with_prims();
    refusal_in(&mut tc, source)
}

pub(crate) fn refusal_in(tc: &mut TestFixture, source: &str) -> (String, Span) {
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.state = CheckState::new(tc.state.current_module.clone());
    match tc.check_program_self(&forms) {
        Ok(_) => panic!("accepted:\n{source}"),
        Err(error) => (error.message().to_string(), error.span()),
    }
}

/// `message` is the plain mismatch of `String` and `Int`.
pub(crate) fn assert_string_int_mismatch(label: &str, message: &str) {
    assert!(
        message.contains("String") && message.contains("Int"),
        "{label}: names both types: {message}"
    );
    assert!(
        !message.to_lowercase().contains("ambiguous") && !message.contains("internal"),
        "{label}: an ordinary mismatch: {message}"
    );
}

/// A fixture whose `test` module imports `zz` twice, `names.zz` taking two
/// arguments: the name is contested until a use settles it.
pub(crate) fn contested_zz(z: &str) -> TestFixture {
    let mut tc = tc_with_prims();
    for (module, source) in [
        ("holder", z),
        (
            "names",
            "(defn zz [:primitives/Bool x :primitives/Bool y] 8)",
        ),
    ] {
        tc.set_current_module(ModuleFullPath::from(module));
        let primitives = ModuleFullPath::from("primitives");
        super::test_support::seed_glob_import(&mut tc, &primitives);
        turn_in(&mut tc, module, source).unwrap_or_else(|e| panic!("{module}: {e}"));
    }
    tc.set_current_module(ModuleFullPath::from("test"));
    for module in ["holder", "names"] {
        seed_specific_import(&mut tc, &ModuleFullPath::from(module), &["zz"]);
    }
    tc
}

/// [`WORLD`] without `Z`, whose `zz` is imported.
pub(crate) fn contested_world() -> String {
    WORLD
        .lines()
        .filter(|line| !line.starts_with("(deftrait Z "))
        .map(|line| format!("{line}\n"))
        .collect::<String>()
        + "(impl T primitives/Int)\n(impl Z2 primitives/Int)\n"
}

pub(crate) fn binding(tc: &TestFixture, name: &str) -> Binding {
    tc.modules
        .get(&ModuleFullPath::from("test"))
        .expect("test")
        .get(name)
        .unwrap_or_else(|| panic!("{name} is registered"))
        .clone()
}

pub(crate) fn scheme(tc: &TestFixture, name: &str) -> Scheme {
    binding(tc, name)
        .callable()
        .unwrap_or_else(|| panic!("{name} is callable"))
        .arm
        .scheme
        .clone()
}

/// The published result type of `name`.
pub(crate) fn result_of(tc: &TestFixture, name: &str) -> Type {
    match scheme(tc, name).ty {
        Type::Fn(_, result) => *result,
        other => panic!("{name}: {other}"),
    }
}

/// Every concrete view in `test`, with its owner's name: definitions,
/// clauses, methods and instances.
pub(crate) fn concrete_views(tc: &TestFixture) -> Vec<(String, MonoDefnVariant)> {
    let table = tc.modules.get(&ModuleFullPath::from("test")).expect("test");
    let mut out = Vec::new();
    for (name, binding) in table.all_symbols() {
        if let Decl::Overloaded(family) = &binding.declaration {
            for (ordinal, arm) in family.arms.iter().enumerate() {
                if let Life::Concrete {
                    realization: cranelisp_types::Realization::Body { view, .. },
                    ..
                } = &arm.callable.life
                {
                    out.push((format!("{name}#{ordinal}"), view.clone()));
                }
            }
        } else if let Some(view) = binding.codegen_view() {
            out.push((name.to_string(), view.clone()));
        }
    }
    out
}

/// The view of `name`.
pub(crate) fn view(tc: &TestFixture, name: &str) -> MonoDefnVariant {
    concrete_views(tc)
        .into_iter()
        .find(|(owner, _)| owner == name)
        .unwrap_or_else(|| panic!("{name} has no concrete view"))
        .1
}

pub(crate) fn mono_children(expr: &MonoExpr) -> Vec<&MonoExpr> {
    match expr {
        MonoExpr::Let { bindings, body, .. } | MonoExpr::ParBind { bindings, body, .. } => bindings
            .iter()
            .map(|(_, value)| value)
            .chain(std::iter::once(body.as_ref()))
            .collect(),
        MonoExpr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => vec![cond, then_branch, else_branch],
        MonoExpr::Lambda { body, .. } | MonoExpr::Trace { body, .. } => vec![body],
        MonoExpr::Apply { callee, args, .. } => {
            std::iter::once(callee.as_ref()).chain(args).collect()
        }
        MonoExpr::Match {
            scrutinee, arms, ..
        } => std::iter::once(scrutinee.as_ref())
            .chain(arms.iter().map(|arm| &arm.body))
            .collect(),
        MonoExpr::VecLit { elements, .. } => elements.iter().collect(),
        MonoExpr::ConstrADT { fields, .. } => fields.iter().collect(),
        MonoExpr::LaunchContinue {
            launched,
            continuation,
            ..
        } => vec![launched, continuation],
        _ => Vec::new(),
    }
}

/// One node's carriers: what the backend keys its fetch on.
#[derive(Clone, Debug)]
pub(crate) enum Carrier {
    /// A reference in value position: its verdict and its resolution.
    Value(VarRef, Option<ResolvedCall>),
    /// A call: its dispatch verdict, its resolution and, with no dispatch of
    /// its own, its callee's verdict.
    Call(ApplyRef, Option<ResolvedCall>, Option<VarRef>),
}

/// The carriers of every reference and call of `expr`, in source order. A
/// callee reference belongs to its call.
pub(crate) fn carriers(expr: &MonoExpr, out: &mut Vec<Carrier>) {
    let plain = |call: &Option<Box<ResolvedCall>>| call.as_deref().cloned();
    match expr {
        MonoExpr::Var {
            resolution,
            resolved_call,
            ..
        } => out.push(Carrier::Value(resolution.clone(), plain(resolved_call))),
        MonoExpr::Apply {
            callee,
            args,
            resolved_call,
            dispatch,
            ..
        } => {
            let callee_ref = match callee.as_ref() {
                MonoExpr::Var { resolution, .. } => Some(resolution.clone()),
                computed => {
                    carriers(computed, out);
                    None
                }
            };
            out.push(Carrier::Call(
                dispatch.clone(),
                plain(resolved_call),
                callee_ref,
            ));
            for arg in args {
                carriers(arg, out);
            }
            return;
        }
        _ => {}
    }
    for child in mono_children(expr) {
        carriers(child, out);
    }
}

pub(crate) fn carriers_of(tc: &TestFixture, name: &str) -> Vec<Carrier> {
    let mut out = Vec::new();
    carriers(&view(tc, name).body, &mut out);
    out
}

/// What a resolution names, its inner one included.
pub(crate) fn resolution_targets(call: &ResolvedCall, out: &mut Vec<FQSymbol>) {
    match call {
        ResolvedCall::TraitMethod {
            mangled_name,
            impl_module,
            ..
        } => out.push(FQSymbol {
            module: impl_module.clone(),
            symbol: mangled_name.as_ref().into(),
        }),
        ResolvedCall::SigDispatch {
            target: CallableTarget::Binding(fq),
        } => out.push(fq.clone()),
        ResolvedCall::AutoCurry {
            trait_resolution: Some(inner),
            ..
        } => resolution_targets(inner, out),
        _ => {}
    }
}

/// The falsifiers of §7.0.3 and §7.0.4, over every concrete view of `test`:
/// no carrier names a trait's method declaration, a template or an overloaded
/// family.
pub(crate) fn assert_every_view_is_dispatched(label: &str, tc: &TestFixture) {
    for (owner, view) in concrete_views(tc) {
        let mut all = Vec::new();
        carriers(&view.body, &mut all);
        for carrier in all {
            let mut targets = Vec::new();
            match &carrier {
                Carrier::Value(verdict, call) => {
                    call.iter()
                        .for_each(|call| resolution_targets(call, &mut targets));
                    if let (VarRef::Global(fq), None) = (verdict, call) {
                        targets.push(fq.clone());
                    }
                }
                Carrier::Call(verdict, call, callee) => {
                    call.iter()
                        .for_each(|call| resolution_targets(call, &mut targets));
                    match (verdict, callee) {
                        (ApplyRef::Dispatch(fq), _) => targets.push(fq.clone()),
                        (ApplyRef::ViaCallee, Some(VarRef::Global(fq))) => targets.push(fq.clone()),
                        _ => {}
                    }
                }
            }
            if let Carrier::Value(_, Some(call)) | Carrier::Call(_, Some(call), _) = &carrier {
                assert_arm_is_concrete(label, &owner, tc, call);
            }
            // A call or value with no resolution of its own calls what its
            // verdict names, which no overloaded family can be.
            let unresolved = matches!(
                &carrier,
                Carrier::Value(_, None) | Carrier::Call(_, None, _)
            );
            for target in targets {
                let Some(binding) = tc
                    .modules
                    .get(&target.module)
                    .and_then(|table| table.get(target.symbol.as_ref()).cloned())
                else {
                    panic!("{label}: {owner} names {target}, which is not stored: {carrier:?}")
                };
                assert!(
                    !matches!(binding.declaration, Decl::TraitMethod(_)),
                    "{label}: {owner} names the declaration {target}: {carrier:?}"
                );
                assert!(
                    !(unresolved && matches!(binding.declaration, Decl::Overloaded(_))),
                    "{label}: {owner} names the family {target}: {carrier:?}"
                );
                // A nullary constructor is a value at every type.
                assert!(
                    !binding.callable().is_some_and(|callable| {
                        matches!(callable.arm.life, Life::Template { .. })
                            && !(matches!(
                                callable.origin,
                                cranelisp_types::CallableOrigin::Ctor { .. }
                            ) && !matches!(callable.arm.scheme.ty, Type::Fn(..)))
                    }),
                    "{label}: {owner} names the template {target}: {carrier:?}"
                );
            }
        }
    }
}

/// A resolution that names a clause of a family names a concrete one.
fn assert_arm_is_concrete(label: &str, owner: &str, tc: &TestFixture, call: &ResolvedCall) {
    match call {
        ResolvedCall::SigDispatch {
            target: CallableTarget::OverloadArm { owner: family, arm },
        } => {
            let concrete = tc.modules.get(&family.module).is_some_and(|table| {
                matches!(
                    table.get(family.symbol.as_ref()).map(|b| &b.declaration),
                    Some(Decl::Overloaded(family)) if family.arms.iter().any(|candidate| {
                        candidate.id == *arm
                            && matches!(candidate.callable.life, Life::Concrete { .. })
                    })
                )
            });
            assert!(
                concrete,
                "{label}: {owner} names a clause that is no instance: {call:?}"
            );
        }
        ResolvedCall::AutoCurry {
            trait_resolution: Some(inner),
            ..
        } => assert_arm_is_concrete(label, owner, tc, inner),
        _ => {}
    }
}

/// The key of `trait_name.method` for `module/ty`. A trait of another module
/// than `test` is written with it, `lib/Z`.
pub(crate) fn method_key(trait_name: &str, method: &str, module: &str, ty: &str) -> String {
    let (home, name) = trait_name.split_once('/').unwrap_or(("test", trait_name));
    crate::traits::mangle_trait_method(
        &cranelisp_types::FQTraitName::new(
            ModuleFullPath::from(home),
            cranelisp_types::TraitName::from(name),
        ),
        method,
        &cranelisp_types::FQTypeName::new(
            ModuleFullPath::from(module),
            cranelisp_types::TypeName::from(ty),
        ),
    )
    .to_string()
}
