use super::*;

fn forms(source: &str) -> Vec<TopLevel> {
    let sexps = cranelisp_frontend::parse(source).expect("parse");
    cranelisp_frontend::build_forms(&sexps).expect("build_forms")
}

/// A fixture with `primitives` and a module `test` that imports it.
fn test_world() -> crate::checker::TestFixture {
    let mut tc = crate::program::test_support::tc_with_prims();
    tc.set_current_module(ModuleFullPath::from("test"));
    crate::program::test_support::seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    tc
}

/// The groups of `forms` in module `test` of `tc`, as `check_cluster_bodies`
/// computes them: a real Pass 1 supplies the staged implementations' order
/// nodes (their shells are then abandoned) and the checker resolves method
/// spellings.
fn groups_in(tc: &crate::checker::TestFixture, forms: &[TopLevel]) -> Vec<Vec<usize>> {
    groups_in_module(tc, ModuleFullPath::from("test"), forms)
}

/// [`groups_in`] for a cluster in `module`.
fn groups_in_module(
    tc: &crate::checker::TestFixture,
    module: ModuleFullPath,
    forms: &[TopLevel],
) -> Vec<Vec<usize>> {
    let groups = body_groups_in(tc, module, forms).into_iter();
    groups.map(|group| group.forms).collect()
}

fn body_groups_in(
    tc: &crate::checker::TestFixture,
    module: ModuleFullPath,
    forms: &[TopLevel],
) -> Vec<BodyGroup> {
    let mut state = crate::checker::CheckState::new(module.clone());
    let mut accumulator = crate::program::ModuleCheckAccumulator::new();
    let mut frame = crate::traits::ImplShellFrame::default();
    let env = tc.env();
    let mut pending = env
        .register_cluster(&mut state, forms, &mut accumulator, &mut frame)
        .expect("Pass 1 registers the cluster");
    env.resolve_cluster_bounds(&mut state, &mut pending)
        .expect("the targets' bounds resolve");
    let nodes = pending.order_nodes();
    let groups = env.body_order(&state, forms, &nodes).groups;
    env.abandon_pending_trait_impls(pending, &mut frame);
    groups
}

fn label(form: &TopLevel) -> String {
    match form {
        TopLevel::Defn(defn) => defn.name.to_string(),
        TopLevel::TraitImpl(impl_) => format!("impl {}", impl_.trait_name),
        _ => "-".to_string(),
    }
}

fn labelled(forms: &[TopLevel], groups: Vec<Vec<usize>>) -> Vec<Vec<String>> {
    groups
        .into_iter()
        .map(|group| {
            group
                .into_iter()
                .map(|index| label(&forms[index]))
                .collect()
        })
        .collect()
}

fn names(source: &str) -> Vec<String> {
    groups(source).into_iter().flatten().collect()
}

fn groups(source: &str) -> Vec<Vec<String>> {
    let forms = forms(source);
    labelled(&forms, groups_in(&test_world(), &forms))
}

// spec: spec/03-types.md §3.5.2 — callees before callers, whatever the
// textual order; independent definitions keep their form order.
#[test]
fn callees_precede_callers_and_independents_keep_form_order() {
    assert_eq!(
        names("(defn a [] (id 40)) (defn b [] (test/id true)) (defn id [x] x) (defn c [] 1)"),
        ["id", "a", "b", "c"]
    );
}

// spec: spec/03-types.md §3.5.2, §3.10 — a recursive group is one component,
// its members in form order, after what it calls and before its callers.
#[test]
fn a_recursive_group_is_checked_together_in_form_order() {
    assert_eq!(
        names("(defn a [] (g 1)) (defn g [x] (f x)) (defn h [] 0) (defn f [x] (if (g x) (h) 0))"),
        ["h", "g", "f", "a"]
    );
}

// spec: spec/03-types.md §3.5.2 (review finding 2) — binders scope: a
// parameter, a `let`, a lambda or a match binder spelled like a cluster
// definition adds no edge; a free use beside it still does.
#[test]
fn locally_bound_names_add_no_edge() {
    for (shape, src) in [
        ("parameter", "(defn use [] (id 1)) (defn id [use] use)"),
        (
            "let",
            "(defn use [] (id 1)) (defn id [x] (let [use x] use))",
        ),
        (
            "lambda",
            "(defn use [] (id 1)) (defn id [x] ((fn [use] use) x))",
        ),
    ] {
        assert_eq!(names(src), ["id", "use"], "{shape}");
    }
    // Control: the binder's scope ends; a free `use` after it is an edge, so
    // the two form one group checked in form order.
    assert_eq!(
        names("(defn use [] (id 1)) (defn id [x] (let [y (let [use x] use)] (use)))"),
        ["use", "id"]
    );
}

// spec: spec/03-types.md §3.5.2; design/typecheck/typecheck.md §5.4
// "Implementations are nodes of the order" — an implementation follows the
// definitions its bodies use, inherited defaults included, and a definition
// naming one of its trait's methods follows it (the in-edge).
#[test]
fn a_definition_naming_a_trait_method_follows_the_traits_implementations() {
    assert_eq!(
        names(
            "(defn main [] (value 0)) \
             (deftrait Defaults (value [self] (helper self))) \
             (impl Defaults primitives/Int) \
             (defn helper [x] x)"
        ),
        ["-", "helper", "impl Defaults", "main"]
    );
    // Control: a definition naming no method of the trait has no edge to it.
    assert_eq!(
        names(
            "(defn main [] 0) (deftrait Defaults (value [self] 17)) \
             (impl Defaults primitives/Int)"
        ),
        ["-", "main", "impl Defaults"]
    );
}

// spec: spec/03-types.md §3.5.2, §3.10; design/typecheck/typecheck.md §5.4 —
// a cycle through dispatch is one group: the implementation calls `g`, which
// names the trait's method. Inside the group the implementation comes first.
#[test]
fn a_cycle_through_dispatch_is_one_group_implementations_first() {
    assert_eq!(
        groups(
            "(defn g [x] (f x)) \
             (deftrait T (f [x] primitives/Int)) \
             (impl T primitives/Int (defn f [x] (g x)))"
        ),
        [
            vec!["-".to_string()],
            vec!["impl T".to_string(), "g".to_string()]
        ]
    );
}

// spec: spec/08-modules.md §8.6; design/typecheck/typecheck.md §5.4 (review
// finding 1) — a method spelling is resolved to the method it names before
// matching: `v`, an import of `defs`'s `Defaults.value` under another name,
// is an edge to the cluster's implementation of `Defaults`. Control: an
// import keeping the name `value`.
#[test]
fn a_renamed_method_reference_keeps_its_implementation_edge() {
    for local in ["v", "value"] {
        let mut tc = test_world();
        let defs = ModuleFullPath::from("defs");
        tc.set_current_module(defs.clone());
        tc.check_program_self(&forms("(deftrait Defaults (value [self] 17))"))
            .expect("defs checks");
        tc.set_current_module(ModuleFullPath::from("test"));
        let candidates = tc
            .modules
            .get(&defs)
            .expect("defs exists")
            .name_candidates(&Symbol::from("Defaults.value"));
        for candidate in candidates {
            tc.symbol_table_mut()
                .expose_candidate(
                    Symbol::from(local),
                    candidate.source,
                    cranelisp_types::Visibility::Private,
                )
                .expect("the import installs");
        }
        let source = format!("(defn main [] ({local} 0)) (impl defs/Defaults primitives/Int)");
        let forms = forms(&source);
        assert_eq!(
            labelled(&forms, groups_in(&tc, &forms)),
            [
                vec!["impl defs/Defaults".to_string()],
                vec!["main".to_string()]
            ],
            "`{local}` names `defs/Defaults.value`"
        );
    }
}

// spec: design/typecheck/typecheck.md §5.4 (review finding 2) — an
// implementation occurrence is identified by its place among the cluster's
// `impl` forms, not its source offsets: two forms parsed separately carry
// equal spans, and each keeps its own order node. The first writes `g`; the
// second inherits `g`'s default, which calls `helper`, so only the second
// follows `helper`.
#[test]
fn implementations_with_equal_spans_keep_their_own_edges() {
    let first = forms("(impl T primitives/Int (defn f [x] 1) (defn g [x] 2))");
    let second = forms("(impl T primitives/Bool (defn f [x] 1))");
    let mut cluster =
        forms("(deftrait T (f [x] primitives/Int) (g [x] (helper 3))) (defn helper [x] x)");
    let (TopLevel::TraitImpl(a), TopLevel::TraitImpl(b)) = (&first[0], &second[0]) else {
        unreachable!()
    };
    assert_eq!(a.span.start, b.span.start, "the two forms share an offset");
    // Form order: the trait, the first impl, the second impl, `helper`.
    cluster.insert(1, first[0].clone());
    cluster.insert(2, second[0].clone());
    assert_eq!(
        labelled(&cluster, groups_in(&test_world(), &cluster)),
        [
            vec!["-".to_string()],
            vec!["impl T".to_string()],
            vec!["helper".to_string()],
            vec!["impl T".to_string()],
        ],
        "the first impl stays first; the second follows `helper`"
    );
}

// spec: design/typecheck/typecheck.md §5.4 (review finding 2) — a group takes
// exactly its own staged implementations, by ordinal, and leaves the rest.
#[test]
fn a_group_takes_its_implementations_by_ordinal() {
    let cluster = forms(
        "(deftrait T (f [x] primitives/Int)) \
         (impl T primitives/Int (defn f [x] 1)) (impl T primitives/Bool (defn f [x] 2))",
    );
    let tc = test_world();
    let mut state = crate::checker::CheckState::new(ModuleFullPath::from("test"));
    let mut accumulator = crate::program::ModuleCheckAccumulator::new();
    let mut frame = crate::traits::ImplShellFrame::default();
    let env = tc.env();
    let mut pending = env
        .register_cluster(&mut state, &cluster, &mut accumulator, &mut frame)
        .expect("Pass 1 registers the cluster");
    let taken = pending.take(&[1]);
    let ordinals = |p: &crate::traits::PendingTraitImpls<()>| -> Vec<usize> {
        p.order_nodes().iter().map(|node| node.ordinal).collect()
    };
    assert_eq!(ordinals(&taken), [1]);
    assert_eq!(ordinals(&pending), [0]);
    env.abandon_pending_trait_impls(taken, &mut frame);
    env.abandon_pending_trait_impls(pending, &mut frame);
}

/// `test_world` plus a module `defs` declaring `Defaults` with a default
/// `value`, and `test` importing only the trait, under `local`.
fn world_importing_defaults_as(local: &str) -> crate::checker::TestFixture {
    let mut tc = test_world();
    let defs = ModuleFullPath::from("defs");
    tc.set_current_module(defs.clone());
    tc.check_program_self(&forms("(deftrait Defaults (value [self] 17))"))
        .expect("defs checks");
    tc.set_current_module(ModuleFullPath::from("test"));
    let candidates = tc
        .modules
        .get(&defs)
        .expect("defs exists")
        .name_candidates(&Symbol::from("Defaults"));
    for candidate in candidates {
        tc.symbol_table_mut()
            .expose_candidate(
                Symbol::from(local),
                candidate.source,
                cranelisp_types::Visibility::Private,
            )
            .expect("the import installs");
    }
    tc
}

// spec: spec/08-modules.md §8.5.2, §8.3.5; design/typecheck/typecheck.md
// §5.4 (re-review) — the order resolves a spelling exactly as inference does:
// a dotted `Parent.member` through its parent, whether the trait is imported
// under its own name or renamed, and a module-qualified spelling, are each an
// edge to the cluster's implementation of `defs/Defaults`, though no
// `Defaults.value` or `value` is in scope.
#[test]
fn a_dotted_member_through_an_imported_trait_keeps_its_implementation_edge() {
    let expected = [
        vec!["impl defs/Defaults".to_string()],
        vec!["main".to_string()],
    ];
    let missed: Vec<&str> = [
        ("Defaults", "Defaults.value"),
        ("D", "D.value"),
        ("Defaults", "defs/Defaults.value"),
    ]
    .into_iter()
    .filter(|(local, call)| {
        let tc = world_importing_defaults_as(local);
        let source = format!("(defn main [] ({call} 0)) (impl defs/Defaults primitives/Int)");
        let forms = forms(&source);
        labelled(&forms, groups_in(&tc, &forms)) != expected
    })
    .map(|(_, call)| call)
    .collect();
    assert!(
        missed.is_empty(),
        "no edge from {missed:?} to `impl defs/Defaults`"
    );
    // Control: a dotted spelling whose member the trait lacks is no edge.
    let tc = world_importing_defaults_as("Defaults");
    let forms = forms("(defn main [] (Defaults.other 0)) (impl defs/Defaults primitives/Int)");
    assert_eq!(
        labelled(&forms, groups_in(&tc, &forms)),
        [
            vec!["main".to_string()],
            vec!["impl defs/Defaults".to_string()]
        ]
    );
}

// ---- The own-member reading (typecheck §5.5, U1) and scoped references (§3.10) ----

fn alias(tc: &mut crate::checker::TestFixture, name: &str, target: &str) {
    tc.module_aliases.insert(
        cranelisp_types::module_alias_key(&ModuleFullPath::from("test"), name),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from(target),
            cranelisp_types::Visibility::Public,
            Span::SYNTHETIC,
        ),
    );
}

/// The cluster `test`, with `t` an import alias of `test` and `u` one of a
/// module `n` that defines its own `k`.
fn alias_world() -> crate::checker::TestFixture {
    let mut tc = test_world();
    tc.env().ensure_module_exists(&ModuleFullPath::from("n"));
    alias(&mut tc, "t", "test");
    alias(&mut tc, "u", "n");
    tc
}

fn alias_groups(source: &str) -> Vec<Vec<String>> {
    let tc = alias_world();
    let forms = forms(source);
    labelled(&forms, groups_in(&tc, &forms))
}

// spec: 03-types §3.5.2, 08-modules §8.6.6; design typecheck §5.5 row O1 — a
// definition reached bare, by its module's name or through an alias of its
// module has one edge: `k` is checked before `w` whatever the spelling.
#[test]
fn o1_own_module_spellings_order_the_callee_first() {
    for spelling in ["k", "test/k", "t/k"] {
        let groups = alias_groups(&format!("(defn w [] ({spelling} 5)) (defn k [x] x)"));
        assert_eq!(
            groups,
            vec![vec!["k".to_string()], vec!["w".to_string()]],
            "spelling {spelling}"
        );
    }
}

// spec: §3.5.2; design §5.5 row O2 — mutual references through the alias are
// one binding group.
#[test]
fn o2_mutual_references_through_the_alias_are_one_group() {
    let groups = alias_groups("(defn f [x] (t/g x)) (defn g [x] (t/f x))");
    assert_eq!(groups, vec![vec!["f".to_string(), "g".to_string()]]);
}

// spec: §3.5.2; design §5.5 row O3 — `u/k` names another module's `k` and
// adds no edge to the cluster's `k`; a parameter named `k` adds none either.
#[test]
fn o3_foreign_alias_and_parameter_add_no_edge() {
    for body in ["(u/k 5)", "(k 5)"] {
        let params = if body == "(k 5)" { "[k]" } else { "[]" };
        let groups = alias_groups(&format!("(defn w {params} {body}) (defn k [x] x)"));
        assert_eq!(
            groups,
            vec![vec!["w".to_string()], vec!["k".to_string()]],
            "body {body}"
        );
    }
}

// spec: 09-macros §9.8; design §3.10 row S9 — a reference read at a named
// module is a free reference whatever binder shares its spelling; read at the
// cluster's own module it is an edge to the definition. Its `Enclosing`
// control under the binder adds none.
#[test]
fn s9_scoped_reference_is_never_captured_by_a_binder() {
    let tc = alias_world();
    let mut forms = forms("(defn w [k] (k 5)) (defn k [x] x)");
    let TopLevel::Defn(w) = &mut forms[0] else {
        panic!("w is a definition")
    };
    let control = crate::program::free_references(&[Symbol::from("k")], &w.variants[0].body);
    assert!(
        control.is_empty(),
        "the binder captures the Enclosing `k`: {control:?}"
    );
    let cranelisp_types::Expr::Apply { callee, .. } = &mut w.variants[0].body else {
        panic!("w's body is a call")
    };
    let cranelisp_types::Expr::Var { scope, .. } = callee.as_mut() else {
        panic!("the callee is a Var")
    };
    *scope = ReferenceScope::Module(ModuleFullPath::from("test"));
    let free = crate::program::free_references(&[Symbol::from("k")], &w.variants[0].body);
    assert!(
        matches!(free.as_slice(), [Reference::Value(name, ReferenceScope::Module(_), _)] if name.as_ref() == "k"),
        "{free:?}"
    );
    assert_eq!(
        labelled(&forms, groups_in(&tc, &forms)),
        vec![vec!["k".to_string()], vec!["w".to_string()]]
    );
}

// spec: 08-modules §8.3.8, §8.6.6 step 3; design typecheck §5.5 row O4 — the
// walk answers no module for `super/k` in the top-level `test`, and the
// parent `test` inside the child `test.c`: neither adds an edge to the
// cluster's own `k`.
#[test]
fn o4_super_adds_no_edge_to_the_clusters_own_definition() {
    let source = "(defn w [] (super/k 5)) (defn k [x] x)";
    let unordered = vec![vec!["w".to_string()], vec!["k".to_string()]];
    let tc = alias_world();
    let top = forms(source);
    assert_eq!(labelled(&top, groups_in(&tc, &top)), unordered, "in test");
    tc.env()
        .ensure_module_exists(&ModuleFullPath::from("test.c"));
    let child = forms(source);
    assert_eq!(
        labelled(
            &child,
            groups_in_module(&tc, ModuleFullPath::from("test.c"), &child)
        ),
        unordered,
        "in test.c"
    );
}

/// A world where `pk` is contested between `m1`, which bounds it by `lib/E`,
/// and `m2`; `lib/F` bounds nothing. `only` is `m1`'s alone.
fn contested_world() -> crate::checker::TestFixture {
    use crate::program::dispatch_test_support::turn_in;
    use crate::program::test_support::{seed_glob_import, seed_specific_import};
    let mut tc = crate::program::test_support::tc_with_prims();
    let lib = ModuleFullPath::from("lib");
    for (module, source) in [
        (
            "lib",
            "(deftype (Box a) (Bx [:a v]))\n(deftrait E (ee [self] primitives/Int))\n\
             (deftrait F (ff [self] primitives/Int))",
        ),
        ("m1", "(defn pk [:E x] 1)\n(defn only [:E x] 1)"),
        ("m2", "(defn pk [x] \"two\")"),
    ] {
        tc.set_current_module(ModuleFullPath::from(module));
        if module != "lib" {
            seed_glob_import(&mut tc, &lib);
        }
        turn_in(&mut tc, module, source).unwrap_or_else(|message| panic!("{module}: {message}"));
    }
    tc.set_current_module(ModuleFullPath::from("test"));
    seed_glob_import(&mut tc, &lib);
    seed_specific_import(&mut tc, &ModuleFullPath::from("m1"), &["pk", "only"]);
    seed_specific_import(&mut tc, &ModuleFullPath::from("m2"), &["pk"]);
    tc
}

fn contested_groups(source: &str) -> Vec<Vec<String>> {
    let forms = forms(source);
    labelled(&forms, groups_in(&contested_world(), &forms))
}

// spec: spec/08-modules.md §8.6.4; spec/03-types.md §3.5.2 — WE1, WE2, WE4: a
// body waits for the implementations of a trait that bounds a candidate, and
// an implementation for those of a trait that bounds its target. Neither makes
// a group: where the implementation needs the body, the body goes first.
#[test]
fn a_waiting_edge_orders_and_never_groups() {
    let u = "(defn u [x] (pk x))\n";
    let e = "(impl E primitives/Int (defn ee [x] 1))\n";
    assert_eq!(
        contested_groups(&format!("{u}{e}")),
        [["impl E"], ["u"]],
        "the body waits"
    );
    let calls = "(impl E primitives/Int (defn ee [x] (u x)))\n";
    for source in [format!("{u}{calls}"), format!("{calls}{u}")] {
        assert_eq!(contested_groups(&source), [["u"], ["impl E"]], "{source}");
    }
    assert_eq!(
        contested_groups(&format!(
            "{u}(impl E (Box :F a) (defn ee [x] 1))\n(impl F primitives/Int (defn ff [x] 1))\n"
        )),
        [["impl F"], ["impl E"], ["u"]],
        "a target's bound waits"
    );
    assert_eq!(
        contested_groups(
            "(impl E (Box :E a) (defn ee [x] 1))\n(impl E primitives/Int (defn ee [x] 1))\n"
        )
        .len(),
        2,
        "an implementation of its own bound's trait is no cycle of two"
    );
}

// spec: spec/08-modules.md §8.6.4 — WE3, WE5: what a group may read is what the
// order guarantees it: not an implementation that stands before it by chance,
// nor its own.
#[test]
fn only_a_needed_implementation_is_before_a_group() {
    let before = |source: &str, name: &str| {
        let forms = forms(source);
        let tc = contested_world();
        let groups = body_groups_in(&tc, ModuleFullPath::from("test"), &forms);
        let group = groups
            .into_iter()
            .find(|group| group.forms.iter().any(|&form| label(&forms[form]) == name))
            .expect("the group");
        group.implementations_before
    };
    let e = "(impl E primitives/Int (defn ee [x] (u x)))\n";
    let f = "(impl F primitives/Int (defn ff [x] 1))\n";
    let u = "(defn u [x] (pk x))\n";
    let w = "(defn w [x] (u2 x))\n(defn u2 [x] (pk x))\n";
    assert_eq!(
        before(&format!("{f}{e}{u}"), "u"),
        [0usize; 0],
        "the edge is dropped"
    );
    assert_eq!(
        before(&format!("{f}{e}{u}"), "impl E"),
        [0usize; 0],
        "its own"
    );
    let free = "(impl E primitives/Int (defn ee [x] 1))\n";
    assert_eq!(before(&format!("{f}{free}{w}"), "u2"), [1], "waited for");
    assert_eq!(
        before(&format!("{f}{free}{w}"), "w"),
        [1],
        "through a callee"
    );
}

// spec: spec/03-types.md §3.5.2 — WE6: where nothing waits, the order is as it
// was. A name with one candidate waits for nothing, whatever bounds it.
#[test]
fn a_cluster_without_a_waiting_edge_keeps_its_order() {
    let e = "(impl E primitives/Int (defn ee [x] 1))\n";
    assert_eq!(
        contested_groups(&format!("(defn a [x] (only x))\n(defn b [x] (a x))\n{e}")),
        [["a"], ["b"], ["impl E"]]
    );
    assert_eq!(
        contested_groups("(defn a [x] (pk x))\n(impl F primitives/Int (defn ff [x] 1))\n"),
        [["a"], ["impl F"]],
        "no candidate is bounded by `F`"
    );
}
