use super::*;
use crate::code::Code;
use cranelisp_types::{Binding, Decl, Scheme, TraitRecord, Type, Visibility};
use std::collections::HashMap as StdHashMap;

fn tables() -> SessionTables {
    SessionTables::new()
}

/// Empty prelude-fallback ⇒ every module's bit OFF (no implicit-prelude
/// outer scope). The default for import-mechanics tests that do not
/// exercise the distinct-terminal prelude-overlap poison (FIXME 0514).
fn no_pf() -> PreludeFallback {
    PreludeFallback::default()
}

fn ensure(tables: &SessionTables, path: &str) {
    let p = ModuleFullPath::from(path);
    tables
        .entry(p.clone())
        .or_insert_with(|| SessionSymbolTable::new_with_params(p));
}

fn primitive_scheme() -> Scheme {
    Scheme {
        type_vars: vec![],
        constraints: StdHashMap::new(),
        ty: Type::Fn(vec![Type::Int, Type::Int], Box::new(Type::Int)),
    }
}

/// Install a public primitive through the lifecycle funnel.
fn install_primitive(table: &mut SessionSymbolTable, name: &str) {
    install_primitive_typed(table, name, primitive_scheme());
}

/// A scheme that does not overlap [`primitive_scheme`]: one parameter.
fn unary_scheme() -> Scheme {
    Scheme {
        type_vars: vec![],
        constraints: StdHashMap::new(),
        ty: Type::Fn(vec![Type::Int], Box::new(Type::Int)),
    }
}

fn install_primitive_typed(table: &mut SessionSymbolTable, name: &str, scheme: Scheme) {
    table
        .install_extern(
            Symbol::from(name),
            scheme,
            Vec::new(),
            None,
            0,
            None,
            Visibility::Public,
        )
        .expect("primitive fixture installs");
}

fn sole_candidate(table: &SessionSymbolTable, name: &str) -> cranelisp_types::NameCandidate {
    let candidates = table.name_candidates(&Symbol::from(name));
    assert_eq!(candidates.len(), 1, "expected one candidate for {name}");
    candidates.into_iter().next().expect("length checked")
}

/// Install `specs` into `module` with no declared children, so each spelling
/// names the absolute module.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn install_import_specs(
    tables: &SessionTables,
    module: &str,
    aliases: &ModuleAliases,
    specs: &[ImportSpec],
) -> Result<(), CranelispError> {
    let module = ModuleFullPath::from(module);
    let declared = SpecResolver::of(std::iter::empty(), &[], &[]);
    let resolved: Vec<_> = specs
        .iter()
        .map(|spec| declared.resolve_import(spec))
        .collect();
    let mut routes = ModuleRoutes::declared(declared.clone(), &[], &[]);
    install_imports(tables, &module, aliases, &mut routes, &no_pf(), &resolved)
}

/// The re-export counterpart of [`install_import_specs`].
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn install_export_specs(
    tables: &SessionTables,
    module: &str,
    specs: &[ExportSpec],
) -> Result<(), CranelispError> {
    let module = ModuleFullPath::from(module);
    let declared = SpecResolver::of(std::iter::empty(), &[], &[]);
    let resolved: Vec<_> = specs
        .iter()
        .map(|spec| declared.resolve_export(spec))
        .collect();
    install_exports(tables, &module, None, &no_pf(), None, &resolved)
}

fn glob_spec(module: &str) -> ImportSpec {
    ImportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(module)),
        alias: None,
        names: ImportNames::Glob,
        span: Span::SYNTHETIC,
    }
}

fn glob_export(module: &str) -> ExportSpec {
    ExportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(module)),
        alias: None,
        names: ImportNames::Glob,
        span: Span::SYNTHETIC,
    }
}

// spec: 08-modules.md §8.7.3 — a glob import brings in only PUBLIC names.
// A primitive that arrives in `prelude` as `(import [primitives [*]])`
// (Private binding) MUST NOT flow on to `user` through the implicit
// prelude glob. This is the int-side guard for FIXME 0263: the dominant
// "undefined variable: add-i64" failure class is a fixture defect, not an
// int wiring defect — the import installer is spec-correct.
#[test]
fn glob_import_does_not_re_expose_private_imports() {
    let tables = tables();
    ensure(&tables, "primitives");
    ensure(&tables, "prelude");
    ensure(&tables, "user");
    let aliases = ModuleAliases::default();

    // primitives carries a public Def for add-i64.
    install_primitive(
        &mut tables.get_mut(&ModuleFullPath::from("primitives")).unwrap(),
        "add-i64",
    );

    // prelude does `(import [primitives [*]])` → Private bindings in prelude.
    install_import_specs(&tables, "prelude", &aliases, &[glob_spec("primitives")]).unwrap();

    // The prelude binding is present but Private.
    {
        let prelude = tables.get(&ModuleFullPath::from("prelude")).unwrap();
        let entry = sole_candidate(&prelude, "add-i64");
        assert!(
            entry.visibility == Visibility::Private,
            "an `(import …)` binding MUST be Private (spec §8.7.3)",
        );
    }

    // user does the implicit `(import [prelude [*]])`.
    install_import_specs(&tables, "user", &aliases, &[glob_spec("prelude")]).unwrap();

    // user MUST NOT have received add-i64 — prelude's binding was Private.
    let user = tables.get(&ModuleFullPath::from("user")).unwrap();
    assert!(
        user.name_candidates(&Symbol::from("add-i64")).is_empty(),
        "Private prelude import MUST NOT flow through the user glob \
             (spec §8.7.3) — this is what produces `undefined variable: add-i64` \
             when a fixture uses `import` instead of `export` (FIXME 0263)",
    );
}

// spec: 08-modules.md §8.4 + §8.8 — a re-export (`export`) makes a name
// PUBLIC in the re-exporting module, so it DOES flow through a downstream
// glob. This is the spec-conformant prelude shape; the int installer
// implements it correctly.
#[test]
fn glob_picks_up_re_exported_public_names() {
    let tables = tables();
    ensure(&tables, "primitives");
    ensure(&tables, "prelude");
    ensure(&tables, "user");
    let aliases = ModuleAliases::default();

    install_primitive(
        &mut tables.get_mut(&ModuleFullPath::from("primitives")).unwrap(),
        "add-i64",
    );

    // prelude does `(export [primitives [*]])` → Public re-export bindings.
    install_export_specs(&tables, "prelude", &[glob_export("primitives")]).unwrap();

    {
        let prelude = tables.get(&ModuleFullPath::from("prelude")).unwrap();
        let entry = sole_candidate(&prelude, "add-i64");
        assert!(
            entry.visibility == Visibility::Public,
            "an `(export …)` re-export binding MUST be Public (spec §8.4)",
        );
    }

    // user's implicit prelude glob now picks it up.
    install_import_specs(&tables, "user", &aliases, &[glob_spec("prelude")]).unwrap();

    let user = tables.get(&ModuleFullPath::from("user")).unwrap();
    let entry = sole_candidate(&user, "add-i64");
    assert_eq!(entry.source.module, ModuleFullPath::from("primitives"));
}

fn specific_spec(module: &str, name: &str) -> ImportSpec {
    ImportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(module)),
        alias: None,
        names: ImportNames::Specific(vec![plain_entry(name)]),
        span: Span::SYNTHETIC,
    }
}

fn specific_export(module: &str, name: &str) -> ExportSpec {
    ExportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(module)),
        alias: None,
        names: ImportNames::Specific(vec![plain_entry(name)]),
        span: Span::SYNTHETIC,
    }
}

// spec: 08-modules.md §8.4 — a module that first `(import [base [x]])`s a
// name (Private binding) and then `(export [base [x]])`s the SAME name MUST
// end up with a PUBLIC binding for `x`. Both edges share the same source
// (`base/x`); the installer's same-source dedup must NOT swallow the
// Public re-export and leave the name Private. Defect A repro
// (spec_09::cross_module_macro_transitive_via_reexport_chain): without the
// visibility-upgrade branch a downstream importer of the re-exporting
// module saw "'x' is not public in '<relay>'".
#[test]
fn import_then_export_same_source_upgrades_to_public() {
    let tables = tables();
    ensure(&tables, "base");
    ensure(&tables, "relay");
    ensure(&tables, "downstream");
    let aliases = ModuleAliases::default();

    // base defines a public `base-val`.
    install_primitive(
        &mut tables.get_mut(&ModuleFullPath::from("base")).unwrap(),
        "base-val",
    );

    // relay: (import [base [base-val]]) → Private binding (source base/base-val).
    install_import_specs(
        &tables,
        "relay",
        &aliases,
        &[specific_spec("base", "base-val")],
    )
    .unwrap();
    {
        let relay = tables.get(&ModuleFullPath::from("relay")).unwrap();
        assert!(
            sole_candidate(&relay, "base-val").visibility == Visibility::Private,
            "the bare import binding must start Private",
        );
    }

    // relay: (export [base [base-val]]) → same source, Public. MUST upgrade.
    install_export_specs(&tables, "relay", &[specific_export("base", "base-val")]).unwrap();
    {
        let relay = tables.get(&ModuleFullPath::from("relay")).unwrap();
        assert!(
            sole_candidate(&relay, "base-val").visibility == Visibility::Public,
            "import-then-export of the same source MUST yield a Public \
                 binding (spec §8.4) — the same-source dedup must not swallow \
                 the re-export's visibility upgrade",
        );
    }

    // Downstream module can now import the re-exported name from relay.
    install_import_specs(
        &tables,
        "downstream",
        &aliases,
        &[specific_spec("relay", "base-val")],
    )
    .expect(
        "a specific import of the re-exported name from relay MUST succeed \
             — it is now public there",
    );
}

// spec: 08-modules.md §8.4 — the reverse order (export before import, or a
// second identical import after an export) MUST NOT DOWNGRADE an
// already-public re-export back to Private. Guards the upgrade branch
// against a visibility regression on a later same-source private import.
#[test]
fn export_then_import_same_source_stays_public() {
    let tables = tables();
    ensure(&tables, "base");
    ensure(&tables, "relay");
    let aliases = ModuleAliases::default();

    install_primitive(
        &mut tables.get_mut(&ModuleFullPath::from("base")).unwrap(),
        "base-val",
    );

    // Public re-export first.
    install_export_specs(&tables, "relay", &[specific_export("base", "base-val")]).unwrap();
    // Then a (redundant) private import of the same source.
    install_import_specs(
        &tables,
        "relay",
        &aliases,
        &[specific_spec("base", "base-val")],
    )
    .unwrap();

    let relay = tables.get(&ModuleFullPath::from("relay")).unwrap();
    assert!(
        sole_candidate(&relay, "base-val").visibility == Visibility::Public,
        "a later same-source Private import MUST NOT downgrade an existing \
             Public re-export",
    );
}

// spec: 08-modules.md §8.6.4 — TERMINAL-source dedup at the installer seam.
// `prim` defines `Foo`; `reexp` re-exports `prim/Foo`. A module that imports
// `Foo` BOTH via a glob of `prim` (immediate source `prim`) AND specifically
// from `reexp` (immediate source `reexp`) brings two bindings whose chains
// terminate at the SAME `(prim, Foo)`. They MUST dedup silently — no error,
// no `Ambiguous` sentinel. This pins the terminal-resolve logic at the seam
// (the e2e proves the user path; this pins the chain-follow comparison).
#[test]
fn same_terminal_two_paths_dedup_no_ambiguity() {
    let tables = tables();
    ensure(&tables, "prim");
    ensure(&tables, "reexp");
    ensure(&tables, "main");
    let aliases = ModuleAliases::default();

    // prim defines a public `Foo`.
    install_primitive(
        &mut tables.get_mut(&ModuleFullPath::from("prim")).unwrap(),
        "Foo",
    );

    // reexp re-exports prim/Foo (Public Import edge → prim).
    install_export_specs(&tables, "reexp", &[specific_export("prim", "Foo")]).unwrap();

    // main globs prim (brings Foo, source prim) ...
    install_import_specs(&tables, "main", &aliases, &[glob_spec("prim")])
        .expect("glob of prim installs Foo");

    // ... and specifically imports Foo from reexp (source reexp, terminal prim/Foo).
    install_import_specs(&tables, "main", &aliases, &[specific_spec("reexp", "Foo")]).expect(
        "a glob + a re-export of the same terminal definition MUST dedup \
             silently (spec §8.6.4 terminal-source comparison) — NOT error",
    );

    let main = tables.get(&ModuleFullPath::from("main")).unwrap();
    let candidates = main.name_candidates(&Symbol::from("Foo"));
    assert_eq!(
        candidates.len(),
        1,
        "same terminal deduplicates: {candidates:?}"
    );
}

// spec: 08-modules.md §8.6.5; design/arch/interfaces.md row OV-1 — two
// distinct terminals under one spelling coexist for use-site selection when
// their types do not overlap; when they do, the installer refuses the second
// import, names both declarations and writes nothing.
#[test]
fn import_of_an_overlapping_terminal_is_refused_at_the_installer() {
    for (b_scheme, overlaps) in [(primitive_scheme(), true), (unary_scheme(), false)] {
        let tables = tables();
        ensure(&tables, "a");
        ensure(&tables, "b");
        ensure(&tables, "main");
        let aliases = ModuleAliases::default();
        install_primitive(
            &mut tables.get_mut(&ModuleFullPath::from("a")).unwrap(),
            "Bar",
        );
        install_primitive_typed(
            &mut tables.get_mut(&ModuleFullPath::from("b")).unwrap(),
            "Bar",
            b_scheme,
        );
        install_import_specs(&tables, "main", &aliases, &[specific_spec("a", "Bar")])
            .expect("the first import of Bar installs");
        let second = install_import_specs(&tables, "main", &aliases, &[specific_spec("b", "Bar")]);
        let main = tables.get(&ModuleFullPath::from("main")).unwrap();
        let candidates = main.name_candidates(&Symbol::from("Bar")).len();
        if overlaps {
            let message = second
                .expect_err("overlapping terminals refuse")
                .to_string();
            assert!(
                message.contains("overlap")
                    && message.contains("a/Bar")
                    && message.contains("b/Bar"),
                "{message}"
            );
            assert_eq!(candidates, 1, "the refused import writes nothing");
        } else {
            second.expect("non-overlapping terminals coexist");
            assert_eq!(candidates, 2);
        }
    }
}

// spec: 08-modules.md §8.11.2.1 — under ruling "D" a `mod` declaration installs
// no short name: inside `a`, a bare declared name and a dotted path under it
// name top-level modules, whichever form declared the child (int §6.9.8 row 1).
#[test]
fn resolver_reads_a_declared_childs_name_from_the_top_level() {
    let public = SpecResolver::of(&[mod_decl("q")], &[], &[]);
    let private_decl = cranelisp_types::ModDecl {
        visibility: Visibility::Private,
        ..mod_decl("q")
    };
    let private = SpecResolver::of(&[private_decl], &[], &[]);
    let undeclared = SpecResolver::of(std::iter::empty(), &[], &[]);
    let cases = [
        ("(mod q)", &public, "q", "q"),
        ("(mod- q)", &private, "q", "q"),
        ("dotted under a declared child", &public, "q.r", "q.r"),
        ("undeclared control", &undeclared, "q", "q"),
        ("the child's full path", &public, "a.q", "a.q"),
    ];
    for (case, declared, spelling, expected) in cases {
        let spec = specific_spec(spelling, "g");
        let resolved = declared.resolve_import(&spec);
        assert_eq!(resolved.module().as_ref(), expected, "{case}");
    }
}

fn parent_import_alias(parent: &str, alias: &str) -> ImportSpec {
    ImportSpec {
        module: cranelisp_types::ModuleReference::Parent(ModuleFullPath::from(parent)),
        ..import_alias("unused", alias)
    }
}

fn spans(mut specs: Vec<ImportSpec>) -> Vec<ImportSpec> {
    for (i, spec) in (0u32..).zip(specs.iter_mut()) {
        spec.span = Span::new(i * 10, i * 10 + 5);
    }
    specs
}

fn resolved_import(resolver: &SpecResolver, spec: &ImportSpec) -> String {
    resolver.resolve_import(spec).module().to_string()
}

// spec: 08-modules.md §8.11.2.1, §8.3.4, §8.4.4 — inside `a`, a path led by
// one of `a`'s own routes substitutes that segment once with the route's
// target, for an import alias and a mount; a path led by no route, and the
// route's own target, are unchanged (int §6.9.8 row 6).
#[test]
fn alias_row_substitutes_a_routes_leading_segment_once() {
    let by_import = SpecResolver::of(std::iter::empty(), &[import_alias("a.q", "p")], &[]);
    let by_mount = SpecResolver::of(
        std::iter::empty(),
        &[],
        &[mount("a.q", "p", ImportNames::None)],
    );
    for (case, resolver) in [("import alias", &by_import), ("mount", &by_mount)] {
        let read = |path: &str| resolved_import(resolver, &specific_spec(path, "h"));
        assert_eq!(read("p.r"), "a.q.r", "{case}: p.r");
        assert_eq!(read("p"), "a.q", "{case}: p");
        assert_eq!(read("pp.r"), "pp.r", "{case}: led by no route");
        assert_eq!(read("x.p"), "x.p", "{case}: a later segment is not a route");
    }
    let export = specific_export("p.r", "h");
    assert_eq!(
        by_import.resolve_export(&export).module().as_ref(),
        "a.q.r",
        "an export led by an alias"
    );
}

// spec: 08-modules.md §8.11.2.1 — a route's target reads through the routes
// declared before it only, so no route resolves through itself or a later one.
#[test]
fn alias_row_reads_a_routes_target_through_earlier_routes_only() {
    let p = import_alias("a.q", "p");
    let s = import_alias("p.r", "s");
    let earlier_first = spans(vec![p.clone(), s.clone()]);
    let later_first = spans(vec![s.clone(), p.clone()]);
    let read_s = |specs: &[ImportSpec]| {
        let resolver = SpecResolver::of(std::iter::empty(), specs, &[]);
        let own = specs
            .iter()
            .find(|spec| spec.alias.as_ref().unwrap().as_ref() == "s");
        resolved_import(&resolver, own.unwrap())
    };
    assert_eq!(read_s(&earlier_first), "a.q.r", "through the earlier `p`");
    assert_eq!(read_s(&later_first), "p.r", "a later `p` is not read");
    let self_led = spans(vec![import_alias("p.x", "p")]);
    let resolver = SpecResolver::of(std::iter::empty(), &self_led, &[]);
    assert_eq!(
        resolved_import(&resolver, &self_led[0]),
        "p.x",
        "not through itself"
    );
    assert_eq!(
        resolved_import(&resolver, &specific_spec("p.r", "h")),
        "p.x.r",
        "a spec without an alias reads the route"
    );
}

// spec: 08-modules.md §8.11.2.1 — routes are ordered imports, then mounts
// (int §6.9.7, ruled 2026-12-15): an import alias whose target is led by a
// mount written before it names the top-level path, and a mount whose target
// is led by an import alias written after it reads through the alias.
#[test]
fn alias_row_orders_import_aliases_before_mounts() {
    let mount_first = mount("a.q", "m", ImportNames::None);
    let import_led_by_mount = ImportSpec {
        span: Span::new(60, 70),
        ..import_alias("m.r", "s")
    };
    let resolver = SpecResolver::of(
        std::iter::empty(),
        std::slice::from_ref(&import_led_by_mount),
        std::slice::from_ref(&mount_first),
    );
    assert_eq!(
        resolved_import(&resolver, &import_led_by_mount),
        "m.r",
        "an import alias does not read a mount"
    );

    let mount_led_by_import = ExportSpec {
        span: Span::new(0, 5),
        ..mount("p.r", "n", ImportNames::None)
    };
    let import_after = ImportSpec {
        span: Span::new(60, 70),
        ..import_alias("a.q", "p")
    };
    let resolver = SpecResolver::of(
        std::iter::empty(),
        std::slice::from_ref(&import_after),
        std::slice::from_ref(&mount_led_by_import),
    );
    assert_eq!(
        resolver
            .resolve_export(&mount_led_by_import)
            .module()
            .as_ref(),
        "a.q.r",
        "a mount reads an import alias written after it"
    );
}

// spec: 08-modules.md §8.3.8, §8.11.2.1 — `super` is the parent and reads
// through no route, also beside an alias named like the parent's leading
// segment, both as a spec and as a route's target.
#[test]
fn alias_row_never_reads_super_through_an_alias() {
    let aliases = spans(vec![import_alias("x", "a"), parent_import_alias("a", "s")]);
    let resolver = SpecResolver::of(std::iter::empty(), &aliases, &[]);
    let super_spec = ImportSpec {
        alias: None,
        ..parent_import_alias("a", "unused")
    };
    assert_eq!(resolved_import(&resolver, &super_spec), "a", "as a spec");
    assert_eq!(
        resolved_import(&resolver, &aliases[1]),
        "a",
        "as a route's target"
    );
    assert_eq!(
        resolved_import(&resolver, &specific_spec("s.t", "h")),
        "a.t",
        "a path led by that route"
    );
    assert_eq!(
        resolved_import(&resolver, &specific_spec("a", "h")),
        "x",
        "control: the written path `a` reads the alias"
    );
}

/// Tables for both the root `q` and the child `a.q`, each defining a public
/// `g`, plus the importing module `a`.
fn root_and_child_q() -> SessionTables {
    let tables = tables();
    for module in ["a", "q", "a.q"] {
        ensure(&tables, module);
    }
    for module in ["q", "a.q"] {
        install_primitive(
            &mut tables.get_mut(&ModuleFullPath::from(module)).unwrap(),
            "g",
        );
    }
    tables
}

fn aliased_spec(module: &str, alias: &str) -> ImportSpec {
    ImportSpec {
        alias: Some(cranelisp_types::ModuleName::from(alias)),
        ..specific_spec(module, "g")
    }
}

// spec: 08-modules.md §8.11.2.1, §8.3.4 — with tables for both `q` and `a.q`,
// an import of `q` installs from, and its alias targets, the top-level `q`
// whether or not `a` declares `(mod q)`.
#[test]
fn import_installs_from_its_resolved_module() {
    let a = ModuleFullPath::from("a");
    for (declarations, expected) in [(vec![mod_decl("q")], "q"), (vec![], "q")] {
        let tables = root_and_child_q();
        let aliases = ModuleAliases::default();
        let declared = SpecResolver::of(&declarations, &[], &[]);
        let spec = aliased_spec("q", "qq");
        install_imports(
            &tables,
            &a,
            &aliases,
            &mut ModuleRoutes::declared(declared.clone(), &[], &[]),
            &no_pf(),
            &[declared.resolve_import(&spec)],
        )
        .expect("the resolved module's table exists");
        let table = tables.get(&a).unwrap();
        assert_eq!(sole_candidate(&table, "g").source.module.as_ref(), expected);
        let alias = aliases.get(&ModuleFullPath::from("a.qq")).unwrap();
        assert_eq!(alias.target.as_ref(), expected, "the alias target");
    }
}

// spec: 08-modules.md §8.11.2.1, §8.4 — a re-export of `q` installs from the
// top-level `q` whether or not `a` declares `(mod q)`.
#[test]
fn export_installs_from_its_resolved_module() {
    let a = ModuleFullPath::from("a");
    for (declarations, expected) in [(vec![mod_decl("q")], "q"), (vec![], "q")] {
        let tables = root_and_child_q();
        let declared = SpecResolver::of(&declarations, &[], &[]);
        let spec = specific_export("q", "g");
        install_exports(
            &tables,
            &a,
            None,
            &no_pf(),
            None,
            &[declared.resolve_export(&spec)],
        )
        .expect("the resolved module's table exists");
        let table = tables.get(&a).unwrap();
        assert_eq!(sole_candidate(&table, "g").source.module.as_ref(), expected);
    }
}

// spec: 08-modules.md §8.11.2.1, §8.5.4 edge 2 — inside `a` declaring `(mod q)`,
// a spec of `q` whose top-level table is missing is an error naming `q`; the
// child `a.q` does not stand in for it.
#[test]
fn missing_resolved_module_is_an_error_naming_it() {
    let a = ModuleFullPath::from("a");
    let tables = root_and_child_q();
    tables.remove(&ModuleFullPath::from("q"));
    let declared = SpecResolver::of(&[mod_decl("q")], &[], &[]);
    let import = specific_spec("q", "g");
    let export = specific_export("q", "g");
    let outcomes = [
        install_imports(
            &tables,
            &a,
            &ModuleAliases::default(),
            &mut ModuleRoutes::declared(declared.clone(), &[], &[]),
            &no_pf(),
            &[declared.resolve_import(&import)],
        ),
        install_exports(
            &tables,
            &a,
            None,
            &no_pf(),
            None,
            &[declared.resolve_export(&export)],
        ),
    ];
    for outcome in outcomes {
        match outcome {
            Err(CranelispError::TypeError { message, .. }) => {
                assert!(message.contains("unknown module 'q'"), "{message}")
            }
            other => panic!("expected an error naming `q`, got {other:?}"),
        }
    }
    assert!(
        tables
            .get(&a)
            .unwrap()
            .name_candidates(&Symbol::from("g"))
            .is_empty(),
        "nothing is installed from the child `a.q`"
    );
}

// -----------------------------------------------------------------------
// install_module_session_env (S102 CS-D3a) — the cache-restore / blank-mod
// env-companion recompute from a table's structural fields.
// spec: spec/08-modules.md §8.8.1 (implicit prelude suppression) + §8.3.4
// (import alias) + §8.2.6 (submodule short-name alias)
// -----------------------------------------------------------------------

fn env_maps() -> (ModuleAliases, cranelisp_typecheck::PreludeFallback) {
    (
        ModuleAliases::default(),
        cranelisp_typecheck::PreludeFallback::default(),
    )
}

fn set_imports(tables: &SessionTables, module: &str, imports: Vec<ImportSpec>) {
    let mut g = tables.get_mut(&ModuleFullPath::from(module)).unwrap();
    g.imports = imports;
}

// A plain module that does not reference prelude gets the fallback bit ON —
// the structural mirror of `inject_prelude_if_needed`'s ON path, so a
// cache-restored/blank module's next `/mod` turn compiles with the implicit
// prelude (bare `+`/`:Int` resolve).
#[test]
fn session_env_plain_module_sets_prelude_bit_on() {
    let tables = tables();
    ensure(&tables, "m");
    let (aliases, fallback) = env_maps();
    install_module_session_env(&tables, &ModuleFullPath::from("m"), &aliases, &fallback).unwrap();
    assert_eq!(
        fallback.get(&ModuleFullPath::from("m")).map(|b| *b),
        Some(true),
        "a module with no explicit prelude reference gets the fallback bit ON",
    );
}

// A module that imports prelude EXPLICITLY keeps the bit OFF (absence-is-OFF)
// — the §8.8.1 suppression, structural half. Negative cell.
#[test]
fn session_env_explicit_prelude_import_keeps_bit_off() {
    let tables = tables();
    ensure(&tables, "m");
    set_imports(&tables, "m", vec![glob_spec("prelude")]);
    let (aliases, fallback) = env_maps();
    install_module_session_env(&tables, &ModuleFullPath::from("m"), &aliases, &fallback).unwrap();
    assert!(
        fallback.get(&ModuleFullPath::from("m")).map(|b| *b) != Some(true),
        "a module importing prelude explicitly must NOT get the implicit-fallback bit",
    );
}

// The prelude module itself never gets the fallback bit (it IS the outer
// scope). Negative cell.
#[test]
fn session_env_prelude_module_never_gets_bit() {
    let tables = tables();
    ensure(&tables, "prelude");
    let (aliases, fallback) = env_maps();
    install_module_session_env(
        &tables,
        &ModuleFullPath::from("prelude"),
        &aliases,
        &fallback,
    )
    .unwrap();
    assert!(
        fallback.get(&ModuleFullPath::from("prelude")).is_none(),
        "prelude must not fall back to itself",
    );
}

// Import `as`-aliases are re-registered keyed `<module>.<alias>` — the alias
// half of `install_imports`, restored from the serialized `imports` field.
#[test]
fn session_env_reregisters_import_alias() {
    let tables = tables();
    ensure(&tables, "m");
    let aliased = ImportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from("util")),
        alias: Some(cranelisp_types::ModuleName::from("u")),
        names: ImportNames::Glob,
        span: Span::SYNTHETIC,
    };
    set_imports(&tables, "m", vec![aliased]);
    let (aliases, fallback) = env_maps();
    install_module_session_env(&tables, &ModuleFullPath::from("m"), &aliases, &fallback).unwrap();
    let entry = aliases.get(&ModuleFullPath::from("m.u"));
    assert!(
        entry.is_some(),
        "alias `<module>.<alias>` (m.u) must be registered"
    );
    assert_eq!(
        entry.unwrap().target.as_ref(),
        "util",
        "the alias must point at the imported module",
    );
}

// spec: spec/08-modules.md §8.3.4, §8.11.2.1 — a restored table's import alias
// of `q` targets the top-level `q`, with or without `(mod q)`.
#[test]
fn session_env_import_alias_targets_the_resolved_module() {
    let alias_target = |declared: bool| {
        let tables = tables();
        ensure(&tables, "a");
        {
            let mut table = tables.get_mut(&ModuleFullPath::from("a")).unwrap();
            table.imports = vec![ImportSpec {
                module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from("q")),
                alias: Some(cranelisp_types::ModuleName::from("qq")),
                names: ImportNames::None,
                span: Span::SYNTHETIC,
            }];
            if declared {
                table.submodules = vec![mod_decl("q")];
            }
        }
        let (aliases, fallback) = env_maps();
        install_module_session_env(&tables, &ModuleFullPath::from("a"), &aliases, &fallback)
            .unwrap();
        aliases
            .get(&ModuleFullPath::from("a.qq"))
            .map(|entry| entry.target.to_string())
    };
    assert_eq!(alias_target(true).as_deref(), Some("q"), "declared");
    assert_eq!(alias_target(false).as_deref(), Some("q"), "undeclared");
}

fn mod_decl(name: &str) -> cranelisp_types::ModDecl {
    cranelisp_types::ModDecl {
        name: cranelisp_types::ModuleName::from(name),
        visibility: Visibility::Private,
        inline_body: None,
        span: Span::SYNTHETIC,
    }
}

// spec: spec/08-modules.md §8.11.2.1 — a restored table with a declared child
// writes no entry under the child's name; its import alias and mount are
// written (int §6.9.8 row 2).
#[test]
fn session_env_writes_no_entry_under_a_declared_childs_name() {
    let tables = tables();
    ensure(&tables, "shell");
    {
        let mut g = tables.get_mut(&ModuleFullPath::from("shell")).unwrap();
        g.submodules = vec![mod_decl("child")];
        g.imports = vec![import_alias("util", "u")];
        g.exports = vec![mount("lib", "m", ImportNames::None)];
    }
    let (aliases, fallback) = env_maps();
    install_module_session_env(&tables, &ModuleFullPath::from("shell"), &aliases, &fallback)
        .unwrap();
    assert!(
        aliases.get(&ModuleFullPath::from("shell.child")).is_none(),
        "no entry under the declared child's name"
    );
    let target = |key: &str| {
        aliases
            .get(&ModuleFullPath::from(key))
            .map(|entry| entry.target.to_string())
    };
    assert_eq!(
        target("shell.u").as_deref(),
        Some("util"),
        "the import alias"
    );
    assert_eq!(target("shell.m").as_deref(), Some("lib"), "the mount");
}

// Idempotent: re-running yields the same bit (a cache-restore install
// followed by a `/mod` turn both call it).
#[test]
fn session_env_is_idempotent() {
    let tables = tables();
    ensure(&tables, "m");
    let (aliases, fallback) = env_maps();
    let m = ModuleFullPath::from("m");
    install_module_session_env(&tables, &m, &aliases, &fallback).unwrap();
    install_module_session_env(&tables, &m, &aliases, &fallback).unwrap();
    assert_eq!(fallback.get(&m).map(|b| *b), Some(true));
}

// design/arch/interfaces.md row OV-1 — an import whose terminal overlaps the
// module's own definition is refused at the installer; one that does not
// overlap joins the definition's candidate set.
#[test]
fn import_over_local_def_coexists_only_without_overlap() {
    for (base_scheme, overlaps) in [(primitive_scheme(), true), (unary_scheme(), false)] {
        let tables = tables();
        ensure(&tables, "base");
        ensure(&tables, "user");
        let aliases = ModuleAliases::default();
        install_primitive(
            &mut tables.get_mut(&ModuleFullPath::from("user")).unwrap(),
            "measure",
        );
        install_primitive_typed(
            &mut tables.get_mut(&ModuleFullPath::from("base")).unwrap(),
            "measure",
            base_scheme,
        );
        let outcome = install_import_specs(
            &tables,
            "user",
            &aliases,
            &[specific_spec("base", "measure")],
        );
        let user = tables.get(&ModuleFullPath::from("user")).unwrap();
        let candidates = user.name_candidates(&Symbol::from("measure")).len();
        assert!(matches!(
            user.get("measure").map(|binding| &binding.declaration),
            Some(Decl::Callable(_))
        ));
        if overlaps {
            let message = outcome
                .expect_err("an overlapping import refuses")
                .to_string();
            assert!(message.contains("overlap"), "{message}");
            assert_eq!(candidates, 1, "the refused import writes nothing");
        } else {
            outcome.expect("a non-overlapping import coexists");
            assert_eq!(candidates, 2);
        }
    }
}

// spec: 08-modules.md §8.6.4 (condition 48) — a module that defines `measure`
// may not also export another module's `measure` under that name, whatever
// the types. The control exports a different name and installs.
#[test]
fn export_beside_a_local_definition_of_the_name_is_refused() {
    for (exported, refused) in [("measure", true), ("other", false)] {
        let tables = tables();
        ensure(&tables, "base");
        ensure(&tables, "user");
        install_primitive_typed(
            &mut tables.get_mut(&ModuleFullPath::from("user")).unwrap(),
            "measure",
            unary_scheme(),
        );
        install_primitive(
            &mut tables.get_mut(&ModuleFullPath::from("base")).unwrap(),
            exported,
        );
        let outcome = install_export_specs(&tables, "user", &[specific_export("base", exported)]);
        let user = tables.get(&ModuleFullPath::from("user")).unwrap();
        let candidates = user.name_candidates(&Symbol::from(exported)).len();
        if refused {
            let message = outcome
                .expect_err("definition beside export refuses")
                .to_string();
            assert!(
                message.contains("§8.6.4") && message.contains("base/measure"),
                "{message}"
            );
            assert_eq!(candidates, 1, "the refused export writes nothing");
        } else {
            outcome.expect("an export of another name installs");
            assert_eq!(candidates, 1);
        }
    }
}

// spec: 08-modules.md §8.6.4 — the predicate itself: an own terminal or an
// undefined name is never refused; a foreign terminal beside a definition is.
#[test]
fn definition_export_predicate_refuses_only_a_foreign_terminal_beside_a_definition() {
    let m = ModuleFullPath::from("m");
    let name = Symbol::from("f");
    let own = FQSymbol {
        module: m.clone(),
        symbol: name.clone(),
    };
    let foreign = FQSymbol {
        module: ModuleFullPath::from("n"),
        symbol: name.clone(),
    };
    let check = |defined, terminals: &[FQSymbol]| {
        check_definition_export(&m, &name, defined, terminals, Span::SYNTHETIC).is_err()
    };
    assert!(check(true, std::slice::from_ref(&foreign)));
    assert!(check(true, &[own.clone(), foreign.clone()]));
    assert!(!check(true, std::slice::from_ref(&own)));
    assert!(!check(false, std::slice::from_ref(&foreign)));
}

fn trait_decl(name: &str) -> Binding<Code> {
    Binding::new(
        Decl::Trait(TraitRecord::new(
            cranelisp_types::TraitDeclInfo {
                name: cranelisp_types::TraitName::from(name),
                head: cranelisp_types::TraitHead::Plain,
                methods: vec![],
            },
            None,
        )),
        Visibility::Public,
    )
}

// Candidate retention is declaration-category independent: two same-spelling
// traits also remain available for later qualification/use-site selection.
#[test]
fn import_over_local_trait_decl_retains_both_use_site_candidates() {
    let tables = tables();
    ensure(&tables, "base");
    ensure(&tables, "user");
    let aliases = ModuleAliases::default();
    // user defines a local trait `Show`; base carries a distinct public one.
    tables
        .get_mut(&ModuleFullPath::from("user"))
        .unwrap()
        .install_binding(Symbol::from("Show"), trait_decl("Show"))
        .expect("local trait fixture installs");
    tables
        .get_mut(&ModuleFullPath::from("base"))
        .unwrap()
        .install_binding(Symbol::from("Show"), trait_decl("Show"))
        .expect("local trait fixture installs");

    install_import_specs(&tables, "user", &aliases, &[specific_spec("base", "Show")])
        .expect("local and imported traits coexist until use-site selection");
    // The local trait stays terminal and both canonical traits remain visible.
    let user = tables.get(&ModuleFullPath::from("user")).unwrap();
    assert!(matches!(
        user.get("Show"),
        Some(Binding {
            declaration: Decl::Trait(_),
            ..
        })
    ));
    assert_eq!(user.name_candidates(&Symbol::from("Show")).len(), 2);
}

// spec: 08-modules.md §8.4.0 — a module can USE a name it only EXPORTS.
// `export` populates the exporting module's OWN bare scope (a resolvable
// `ModuleEntry::Import` entry, Public), identically to `import` but Public.
// Part A: no prior `(import …)` of the name is needed for it to be usable.
#[test]
fn export_only_binds_name_in_exporting_module_scope() {
    let tables = tables();
    ensure(&tables, "base");
    ensure(&tables, "user");
    install_primitive(
        &mut tables.get_mut(&ModuleFullPath::from("base")).unwrap(),
        "helper",
    );

    // user does ONLY `(export [base [helper]])` — no import of `helper`.
    install_export_specs(&tables, "user", &[specific_export("base", "helper")]).unwrap();

    let user = tables.get(&ModuleFullPath::from("user")).unwrap();
    assert_eq!(
        sole_candidate(&user, "helper").visibility,
        Visibility::Public
    );
}

// spec: 08-modules.md §8.6.4 (terminal-source dedup) — the redundant
// `(import [base [x]]) (export [base [x]])` pair is NOT a collision: both
// edges name the same terminal (`base/x`), so they dedup (import → Public
// upgrade), never reject. The critical negative for constraint #2.
#[test]
fn redundant_import_then_export_dedups_to_public() {
    let tables = tables();
    ensure(&tables, "base");
    ensure(&tables, "user");
    let aliases = ModuleAliases::default();
    install_primitive(
        &mut tables.get_mut(&ModuleFullPath::from("base")).unwrap(),
        "x",
    );

    install_import_specs(&tables, "user", &aliases, &[specific_spec("base", "x")])
        .expect("import installs cleanly");
    // The SAME name via export — redundant, must dedup+upgrade, not reject.
    install_export_specs(&tables, "user", &[specific_export("base", "x")])
        .expect("redundant import+export of the same terminal must NOT collide");

    let user = tables.get(&ModuleFullPath::from("user")).unwrap();
    assert_eq!(sole_candidate(&user, "x").visibility, Visibility::Public);
}

fn public_import_entry(src_module: &str, src_symbol: &str) -> CandidateExposure {
    CandidateExposure {
        local_name: Symbol::from(src_symbol),
        source: FQSymbol {
            module: ModuleFullPath::from(src_module),
            symbol: src_symbol.into(),
        },
        visibility: Visibility::Public,
    }
}

// -----------------------------------------------------------------------
// FIXME 0604 — the promoted terminal-closure CHOKEPOINT (§2.2 / §4 item 1).
//
// The unconditional, generalized, DIAGNOSED sibling of the prelude-only
// observability rider above: fires in EVERY build (returns `Err`, not a
// debug-only panic) and for ANY module (not just prelude). Fail-on-revert:
// deleting the gate call at a public-insert seam lets the phantom write land.
// -----------------------------------------------------------------------

/// A declared-export set `D(M)` that does NOT include `bit-and` (mirrors
/// `stdlib/prelude.cl`'s curated specific-primitive re-export list — NOT a
/// glob; `bit-and` is in none of prelude's export specs).
fn declared_without_bit_and() -> HashSet<Symbol> {
    [
        Symbol::from("Int"),
        Symbol::from("Bool"),
        Symbol::from("Float"),
        Symbol::from("String"),
    ]
    .into_iter()
    .collect()
}

// A public re-export `bit-and → primitives/bit-and` written into a TERMINAL
// prelude table whose DECLARED export closure D(prelude) does NOT include the
// name is REJECTED + diagnosed — the chokepoint's core enforcement.
// S115 (FIXME 0604): the predicate keys on the DESTINATION's declared exports
// `D(M)`, not on source-provider existence (the S114 predicate was blind to
// the live phantom because `bit-and` IS a bundled primitive — see the
// provides-name-but-outside-declared-exports discriminating trigger below).
// spec: design/int/int.md §6.7 — declared-export-closure gate.
#[test]
fn candidate_closure_rejects_out_of_closure_public_write() {
    let entry = public_import_entry("primitives", "bit-and");
    let d = declared_without_bit_and();
    let res = check_candidate_closure(
        &ModuleFullPath::from("prelude"),
        &entry,
        cranelisp_types::Span::SYNTHETIC,
        Some(&d),
    );
    let err = res.expect_err("out-of-closure public write (bit-and ∉ D(prelude)) must be rejected");
    // Diagnosed: names the breached module + source edge (a located defect,
    // not a quiet-environment hunt).
    let msg = format!("{err:?}");
    assert!(msg.contains("bit-and"), "diagnostic names the name: {msg}");
    assert!(
        msg.contains("0604"),
        "diagnostic attributes to FIXME 0604: {msg}"
    );
}

// THE SYNTHESIZED-TRIGGER GUARD (FIXME 0604 §3.1 / tests/plan/s115-test-plan.md
// §3.1) — the DISCRIMINATING cell the corrected predicate needs. The source
// module `primitives` GENUINELY provides `bit-and` publicly (the live
// phantom's exact shape — `cranelisp-primitives/src/lib.rs:412`), so the S114
// PROVIDER-EXISTENCE predicate would PASS it. The corrected DECLARED-EXPORT-
// CLOSURE predicate rejects it because `bit-and ∉ D(prelude)`. RED against the
// old predicate by construction, GREEN with the correction, interleaving-
// independent (a direct call against constructed tables, no session, no
// threads) — the fail-on-revert guard for the CORRECTION (not just the gate).
// spec: design/int/int.md §6.7 — provides-name-but-outside-D(M).
// defect: class=shared-state-write-race locus=src/imports.rs::check_exposed_candidate_closure found=S115 owner=/dev
#[test]
fn candidate_closure_rejects_provided_name_outside_declared_exports() {
    let tables = tables();
    // primitives REALLY provides bit-and publicly (the phantom's genuine
    // provider — provider-existence would pass).
    ensure(&tables, "primitives");
    install_primitive(
        &mut tables.get_mut(&ModuleFullPath::from("primitives")).unwrap(),
        "bit-and",
    );
    // ...but bit-and is OUTSIDE prelude's declared export closure.
    let entry = public_import_entry("primitives", "bit-and");
    let d = declared_without_bit_and();
    let res = check_candidate_closure(
        &ModuleFullPath::from("prelude"),
        &entry,
        cranelisp_types::Span::SYNTHETIC,
        Some(&d),
    );
    let err = res.expect_err(
        "a public re-export whose source PROVIDES the name but whose name is \
             OUTSIDE D(prelude) must be rejected (the discriminating trigger the \
             old provider-existence predicate could not catch)",
    );
    let msg = format!("{err:?}");
    assert!(
        msg.contains("bit-and"),
        "diagnostic names the phantom: {msg}"
    );
    assert!(
        msg.contains("0604"),
        "diagnostic attributes to FIXME 0604: {msg}"
    );
}

// FALSE-FIRE FENCE (FIXME 0604 §3.1 item 2): a public re-export whose name IS
// in D(M) passes — the corrected predicate must not reject the legal declared
// population. Fail-on-revert of an over-strict correction.
// spec: design/int/int.md §6.7 — name ∈ D(M) permits.
#[test]
fn candidate_closure_permits_name_in_declared_exports() {
    let entry = public_import_entry("primitives", "Int");
    let d = declared_without_bit_and(); // includes Int
    let res = check_candidate_closure(
        &ModuleFullPath::from("prelude"),
        &entry,
        cranelisp_types::Span::SYNTHETIC,
        Some(&d),
    );
    assert!(
        res.is_ok(),
        "a declared re-export (Int ∈ D(prelude)) must pass: {res:?}"
    );
}

// The never-false-fire arm: an UNKNOWN D(M) (`None`, not yet recorded) permits
// — a foreign write racing ahead of M's own export processing must never be
// rejected on incomplete information (FIXME 0604 §2.2 unknown-permit arm).
// spec: design/int/int.md §6.7 — D(M) unknown permits.
#[test]
fn candidate_closure_permits_when_declared_exports_unknown() {
    let entry = public_import_entry("primitives", "bit-and");
    let res = check_candidate_closure(
        &ModuleFullPath::from("prelude"),
        &entry,
        cranelisp_types::Span::SYNTHETIC,
        None,
    );
    assert!(
        res.is_ok(),
        "unknown D(M) must permit (never false-fire): {res:?}"
    );
}

// GENERALIZATION vs the prelude-only rider: the phantom into a NON-prelude
// terminal module is ALSO rejected (the rider ignores non-prelude modules;
// the gate does not).
// spec: design/int/int.md §6.7 — any terminal module.
#[test]
fn candidate_closure_generalizes_beyond_prelude() {
    // A non-prelude terminal module with a recorded D(M) that lacks the name.
    let entry = public_import_entry("primitives", "bit-and");
    let d: HashSet<Symbol> = [Symbol::from("something-else")].into_iter().collect();
    let res = check_candidate_closure(
        &ModuleFullPath::from("some.terminal"),
        &entry,
        cranelisp_types::Span::SYNTHETIC,
        Some(&d),
    );
    assert!(
        res.is_err(),
        "the gate generalizes to any module, not just prelude"
    );
}

// A legitimate re-export whose name IS in the module's declared export
// closure PASSES — the gate must not false-fire the build.
// spec: design/int/int.md §6.7 — declared name permits.
#[test]
fn candidate_closure_permits_legitimate_reexport() {
    let entry = public_import_entry("primitives", "add-i64");
    let d: HashSet<Symbol> = [Symbol::from("add-i64")].into_iter().collect();
    let res = check_candidate_closure(
        &ModuleFullPath::from("prelude"),
        &entry,
        cranelisp_types::Span::SYNTHETIC,
        Some(&d),
    );
    assert!(
        res.is_ok(),
        "a declared re-export (add-i64 ∈ D) must pass: {res:?}"
    );
}

// A PRIVATE write (an `import` edge) is never a cross-module phantom — the
// isolation invariant is PUBLIC-write-only, so the gate is a no-op even when
// the source lacks the name (census legal-skip for `install_imports`).
// spec: design/int/int.md §6.7 — private-only legal-skip.
#[test]
fn candidate_closure_noop_for_private_write() {
    let entry = CandidateExposure {
        local_name: Symbol::from("bit-and"),
        source: FQSymbol {
            module: ModuleFullPath::from("primitives"),
            symbol: "bit-and".into(),
        },
        visibility: Visibility::Private,
    };
    // Private edge short-circuits on !is_public BEFORE consulting D(M); an
    // empty D(M) that would otherwise reject a public edge must be a no-op here.
    let d: HashSet<Symbol> = HashSet::new();
    let res = check_candidate_closure(
        &ModuleFullPath::from("user"),
        &entry,
        cranelisp_types::Span::SYNTHETIC,
        Some(&d),
    );
    assert!(
        res.is_ok(),
        "a private import edge is not a public phantom: {res:?}"
    );
}

// -----------------------------------------------------------------------
// Names-list entries and module-path routes (`design/int/int.md` §6.13).
// -----------------------------------------------------------------------

/// `lib` with public `Shade.Red`, `Shade.Blue`, `Hue.Dark` and `square`, and
/// an empty importer `user`.
fn entry_tables() -> SessionTables {
    let tables = tables();
    ensure(&tables, "lib");
    ensure(&tables, "user");
    let mut lib = tables.get_mut(&ModuleFullPath::from("lib")).unwrap();
    for name in ["Shade.Red", "Shade.Blue", "Hue.Dark", "square"] {
        install_primitive(&mut lib, name);
    }
    drop(lib);
    tables
}

fn entries_spec(module: &str, entries: Vec<ImportEntry>) -> ImportSpec {
    ImportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(module)),
        alias: None,
        names: ImportNames::Specific(entries),
        span: Span::SYNTHETIC,
    }
}

fn named(source: &str, local: &str) -> ImportEntry {
    ImportEntry::Name {
        source: Symbol::from(source),
        local: Symbol::from(local),
    }
}

/// The source of every candidate `user` binds under `local`.
fn bound_sources(tables: &SessionTables, local: &str) -> Vec<String> {
    let user = tables.get(&ModuleFullPath::from("user")).unwrap();
    let mut sources: Vec<String> = user
        .name_candidates(&Symbol::from(local))
        .into_iter()
        .map(|candidate| candidate.source.to_string())
        .collect();
    sources.sort();
    sources
}

// spec: spec/08-modules.md §8.3.11 — each entry of a mixed list is classified
// and installed on its own: a member glob beside named entries drops neither
// (ACT-1056, T-R2-a).
#[test]
fn mixed_entry_list_installs_every_entry() {
    let tables = entry_tables();
    let spec = entries_spec(
        "lib",
        vec![
            ImportEntry::MemberGlob(Symbol::from("Shade")),
            plain_entry("square"),
            ImportEntry::MemberGlob(Symbol::from("Hue")),
        ],
    );
    install_import_specs(&tables, "user", &ModuleAliases::default(), &[spec]).unwrap();
    for (local, source) in [
        ("Red", "lib/Shade.Red"),
        ("Blue", "lib/Shade.Blue"),
        ("Dark", "lib/Hue.Dark"),
        ("square", "lib/square"),
    ] {
        assert_eq!(bound_sources(&tables, local), vec![source], "`{local}`");
    }
}

// spec: spec/08-modules.md §8.3.11 — `Shade.Blue` binds `Blue` and not the
// dotted spelling; with `Shade.*` beside it the member is bound once (ACT-1055,
// T-DUP).
#[test]
fn dotted_entry_binds_its_member_and_not_its_dotted_spelling() {
    let tables = entry_tables();
    let spec = entries_spec("lib", vec![named("Shade.Blue", "Blue")]);
    install_import_specs(&tables, "user", &ModuleAliases::default(), &[spec]).unwrap();
    assert_eq!(bound_sources(&tables, "Blue"), vec!["lib/Shade.Blue"]);
    assert!(bound_sources(&tables, "Shade.Blue").is_empty());
    assert!(bound_sources(&tables, "Red").is_empty());

    let twin = entries_spec(
        "lib",
        vec![
            named("Shade.Blue", "Blue"),
            ImportEntry::MemberGlob(Symbol::from("Shade")),
        ],
    );
    install_import_specs(&tables, "user", &ModuleAliases::default(), &[twin]).unwrap();
    assert_eq!(bound_sources(&tables, "Blue"), vec!["lib/Shade.Blue"]);
}

// spec: spec/08-modules.md §8.3.5, §8.4.5 — a rename binds its local name
// only, for an import and a re-export alike (ACT-0997, T-R2-b, T-R2-c); a
// missing source is an error naming the source, not the local name.
#[test]
fn renamed_entry_binds_local_only() {
    let tables = entry_tables();
    let import = entries_spec("lib", vec![named("square", "sq")]);
    install_import_specs(&tables, "user", &ModuleAliases::default(), &[import]).unwrap();
    assert_eq!(bound_sources(&tables, "sq"), vec!["lib/square"]);
    assert!(bound_sources(&tables, "square").is_empty());

    let export = ExportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from("lib")),
        alias: None,
        names: ImportNames::Specific(vec![named("Shade.Red", "Crimson")]),
        span: Span::SYNTHETIC,
    };
    install_export_specs(&tables, "user", &[export]).unwrap();
    let user = tables.get(&ModuleFullPath::from("user")).unwrap();
    let crimson = sole_candidate(&user, "Crimson");
    assert_eq!(crimson.visibility, Visibility::Public);
    assert!(user.name_candidates(&Symbol::from("Red")).is_empty());
    drop(user);

    let missing = entries_spec("lib", vec![named("cube", "square")]);
    match install_import_specs(&tables, "user", &ModuleAliases::default(), &[missing]) {
        Err(CranelispError::TypeError { message, .. }) => {
            assert!(message.contains("'cube' not found"), "{message}")
        }
        other => panic!("expected the missing source to be named, got {other:?}"),
    }
}

// spec: spec/08-modules.md §8.4.0, §8.4.4 — a name-less export loads nothing:
// `(export [m []])` installs nothing and needs no table for `m`, and with no
// alias it mounts nothing (T-EXP0).
#[test]
fn name_less_export_loads_nothing_and_mounts_nothing() {
    let tables = tables();
    ensure(&tables, "user");
    let user = ModuleFullPath::from("user");
    let spec = ExportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from("absent")),
        alias: None,
        names: ImportNames::None,
        span: Span::SYNTHETIC,
    };
    assert!(!names_load(&spec.names));
    install_export_specs(&tables, "user", std::slice::from_ref(&spec))
        .expect("a name-less export reads no table");
    let aliases = ModuleAliases::default();
    let declared = SpecResolver::of(std::iter::empty(), &[], &[]);
    install_exports(
        &tables,
        &user,
        Some((
            &mut ModuleRoutes::declared(declared.clone(), &[], &[]),
            &aliases,
        )),
        &no_pf(),
        None,
        &[declared.resolve_export(&spec)],
    )
    .unwrap();
    assert!(aliases.is_empty(), "no alias, no mount");
}

fn mount(module: &str, alias: &str, names: ImportNames) -> ExportSpec {
    ExportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(module)),
        alias: Some(ModuleName::from(alias)),
        names,
        span: Span::new(40, 50),
    }
}

fn import_alias(module: &str, alias: &str) -> ImportSpec {
    ImportSpec {
        module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(module)),
        alias: Some(ModuleName::from(alias)),
        names: ImportNames::None,
        span: Span::new(10, 20),
    }
}

/// One declaration of `p`, in the order the module writes it.
enum Declared {
    Import(ImportSpec),
    Export(ExportSpec),
}

/// Write `declarations` the fresh way: each through its writer, with the
/// routes the earlier declarations recorded. Returns the first refusal.
fn fresh_routes(
    aliases: &ModuleAliases,
    children: &[cranelisp_types::ModDecl],
    declarations: &[Declared],
) -> Result<(), CranelispError> {
    let p = ModuleFullPath::from("p");
    let declared = SpecResolver::of(children, &[], &[]);
    let mut imports = Vec::new();
    let mut exports = Vec::new();
    for declaration in declarations {
        let mut routes = ModuleRoutes::declared(declared.clone(), &imports, &exports);
        match declaration {
            Declared::Import(spec) => {
                if let Some(alias) =
                    routes.check_import_alias(&p, &declared.resolve_import(spec))?
                {
                    alias.write(aliases);
                }
                imports.push(spec.clone());
            }
            Declared::Export(spec) => {
                if let Some(mount) =
                    routes.check_export_mount(&p, &declared.resolve_export(spec))?
                {
                    mount.write(aliases);
                }
                exports.push(spec.clone());
            }
        }
    }
    Ok(())
}

fn alias_entry(aliases: &ModuleAliases, alias: &str) -> Option<(String, Visibility)> {
    aliases
        .get(&ModuleFullPath::from(format!("p.{alias}")))
        .map(|entry| (entry.target.to_string(), entry.visibility))
}

fn refusal_message(outcome: Result<(), CranelispError>) -> (String, Span) {
    match outcome {
        Err(CranelispError::ModuleError { message, location }) => (message, location.span),
        other => panic!("expected a module refusal, got {other:?}"),
    }
}

// spec: spec/08-modules.md §8.4.4 — a mount installs a `Public` route on the
// fresh route and on restore, and a repeated mount to the same module is
// idempotent.
#[test]
fn mount_installs_one_public_route_on_both_routes() {
    let aliases = ModuleAliases::default();
    let spec = mount("lib", "s", ImportNames::None);
    fresh_routes(
        &aliases,
        &[],
        &[
            Declared::Export(spec.clone()),
            Declared::Export(spec.clone()),
        ],
    )
    .unwrap();
    assert_eq!(
        alias_entry(&aliases, "s"),
        Some(("lib".into(), Visibility::Public))
    );

    let tables = tables();
    ensure(&tables, "p");
    tables.get_mut(&ModuleFullPath::from("p")).unwrap().exports = vec![spec.clone(), spec];
    let restored = ModuleAliases::default();
    install_module_session_env(&tables, &ModuleFullPath::from("p"), &restored, &no_pf()).unwrap();
    assert_eq!(
        alias_entry(&restored, "s"),
        Some(("lib".into(), Visibility::Public))
    );
}

// spec: spec/08-modules.md §8.4.4, §8.6.4 — a mount alias equal to a declared
// child is refused whether the `mod` form comes before or after the `export`
// (the children are the cluster's, not the order's), located at the spec
// (T-MNT-a).
#[test]
fn mount_alias_equal_to_a_declared_child_refuses() {
    let aliases = ModuleAliases::default();
    let outcome = fresh_routes(
        &aliases,
        &[mod_decl("s")],
        &[Declared::Export(mount("lib", "s", ImportNames::Glob))],
    );
    let (message, span) = refusal_message(outcome);
    assert!(
        message.contains("`s`") && message.contains("p.s"),
        "{message}"
    );
    assert_eq!(span, Span::new(40, 50));
    assert!(alias_entry(&aliases, "s").is_none(), "nothing is mounted");
}

// spec: spec/08-modules.md §8.4.4, §8.6.4 — a second mount of one alias to a
// different module refuses, in the same form or a later one (T-MNT-b).
#[test]
fn second_mount_to_a_different_module_refuses() {
    let aliases = ModuleAliases::default();
    let outcome = fresh_routes(
        &aliases,
        &[],
        &[
            Declared::Export(mount("lib1", "s", ImportNames::None)),
            Declared::Export(mount("lib2", "s", ImportNames::None)),
        ],
    );
    let (message, _) = refusal_message(outcome);
    assert!(
        message.contains("'lib1'") && message.contains("'lib2'"),
        "{message}"
    );
    assert_eq!(
        alias_entry(&aliases, "s"),
        Some(("lib1".into(), Visibility::Public)),
        "the first mount is not rerouted"
    );
}

// spec: spec/08-modules.md §8.4.4 (S124-Q4) — an import alias and a mount of
// one spelling to the same module form one `Public` route in either order,
// on the fresh route and on restore (T-Q4-a).
#[test]
fn import_alias_and_mount_to_one_module_leave_one_public_entry() {
    let import = || Declared::Import(import_alias("lib", "s"));
    let export = || Declared::Export(mount("lib", "s", ImportNames::Glob));
    for order in [[import(), export()], [export(), import()]] {
        let aliases = ModuleAliases::default();
        fresh_routes(&aliases, &[], &order).unwrap();
        assert_eq!(
            alias_entry(&aliases, "s"),
            Some(("lib".into(), Visibility::Public))
        );
    }

    let tables = tables();
    ensure(&tables, "p");
    {
        let mut p = tables.get_mut(&ModuleFullPath::from("p")).unwrap();
        p.imports = vec![import_alias("lib", "s")];
        p.exports = vec![mount("lib", "s", ImportNames::Glob)];
    }
    let restored = ModuleAliases::default();
    install_module_session_env(&tables, &ModuleFullPath::from("p"), &restored, &no_pf()).unwrap();
    assert_eq!(
        alias_entry(&restored, "s"),
        Some(("lib".into(), Visibility::Public))
    );
}

// spec: spec/08-modules.md §8.4.4, §8.6.4 (S124-Q4) — an import alias and a
// mount of one spelling to different modules refuse in either order, at the
// second declaration, and the first route stands (T-Q4-b).
#[test]
fn import_alias_and_mount_to_different_modules_refuse_in_either_order() {
    let aliases = ModuleAliases::default();
    let (_, span) = refusal_message(fresh_routes(
        &aliases,
        &[],
        &[
            Declared::Import(import_alias("lib1", "s")),
            Declared::Export(mount("lib2", "s", ImportNames::Glob)),
        ],
    ));
    assert_eq!(span, Span::new(40, 50), "located at the mount");
    assert_eq!(
        alias_entry(&aliases, "s"),
        Some(("lib1".into(), Visibility::Private))
    );

    let aliases = ModuleAliases::default();
    let (_, span) = refusal_message(fresh_routes(
        &aliases,
        &[],
        &[
            Declared::Export(mount("lib2", "s", ImportNames::Glob)),
            Declared::Import(import_alias("lib1", "s")),
        ],
    ));
    assert_eq!(span, Span::new(10, 20), "located at the import");
    assert_eq!(
        alias_entry(&aliases, "s"),
        Some(("lib2".into(), Visibility::Public))
    );
}

// spec: spec/08-modules.md §8.6.4 — a second import alias for one spelling
// to a different module refuses, through the installer too (R-A2, T-ALIAS);
// the control with distinct aliases installs both.
#[test]
fn second_import_alias_to_a_different_module_refuses() {
    let aliases = ModuleAliases::default();
    let (message, _) = refusal_message(fresh_routes(
        &aliases,
        &[],
        &[
            Declared::Import(import_alias("lib1", "z")),
            Declared::Import(import_alias("lib2", "z")),
        ],
    ));
    assert!(message.contains("an import alias"), "{message}");
    assert_eq!(
        alias_entry(&aliases, "z"),
        Some(("lib1".into(), Visibility::Private))
    );

    let tables = tables();
    ensure(&tables, "p");
    tables.get_mut(&ModuleFullPath::from("p")).unwrap().imports =
        vec![import_alias("lib1", "z"), import_alias("lib2", "z")];
    assert!(
        install_module_session_env(
            &tables,
            &ModuleFullPath::from("p"),
            &ModuleAliases::default(),
            &no_pf()
        )
        .is_err(),
        "the restore route raises the same refusal"
    );

    let aliases = ModuleAliases::default();
    fresh_routes(
        &aliases,
        &[],
        &[
            Declared::Import(import_alias("lib1", "y")),
            Declared::Import(import_alias("lib2", "z")),
        ],
    )
    .unwrap();
    assert_eq!(alias_entry(&aliases, "y").map(|e| e.0), Some("lib1".into()));
    assert_eq!(alias_entry(&aliases, "z").map(|e| e.0), Some("lib2".into()));
}

/// `host` declares `(mod- internal)` and `(mod open)`, and `host.internal`
/// declares `(mod- deep)`. Each child defines `f`, except `deep`, which defines
/// `g`, so it can import `f` from its parent.
fn private_child_tables() -> SessionTables {
    let tables = tables();
    for path in [
        "host",
        "host.internal",
        "host.internal.deep",
        "host.open",
        "peer",
        "internal",
    ] {
        ensure(&tables, path);
    }
    {
        let mut host = tables.get_mut(&ModuleFullPath::from("host")).unwrap();
        host.submodules.push(mod_decl("internal"));
        host.submodules.push(cranelisp_types::ModDecl {
            visibility: Visibility::Public,
            ..mod_decl("open")
        });
    }
    tables
        .get_mut(&ModuleFullPath::from("host.internal"))
        .unwrap()
        .submodules
        .push(mod_decl("deep"));
    for path in ["host.internal", "host.open", "internal"] {
        install_primitive(
            &mut tables.get_mut(&ModuleFullPath::from(path)).unwrap(),
            "f",
        );
    }
    install_primitive(
        &mut tables
            .get_mut(&ModuleFullPath::from("host.internal.deep"))
            .unwrap(),
        "g",
    );
    tables
}

// spec: 08-modules.md §8.2.3, §8.7.3 — a private submodule's subtree is
// reachable by import from its parent's subtree only. Peer and root importers
// are refused, by a named and a glob import alike; the parent, the private
// child's own descendant and any importer of a public child are not; a
// top-level module spelled like the private child is unaffected.
#[test]
fn installer_refuses_a_private_submodule_outside_its_parent_subtree() {
    let cases: [(&str, ImportSpec, bool); 8] = [
        ("peer", specific_spec("host.internal", "f"), false),
        ("peer", glob_spec("host.internal"), false),
        ("peer", specific_spec("host.internal.deep", "g"), false),
        ("user", specific_spec("host.internal", "f"), false),
        ("host", specific_spec("host.internal", "f"), true),
        (
            "host.internal.deep",
            specific_spec("host.internal", "f"),
            true,
        ),
        ("peer", specific_spec("host.open", "f"), true),
        ("peer", specific_spec("internal", "f"), true),
    ];
    for (importer, spec, allowed) in cases {
        let tables = private_child_tables();
        ensure(&tables, "user");
        let label = format!("{importer} <- {}", written_module(&spec.module));
        let name = Symbol::from(if written_module(&spec.module) == "host.internal.deep" {
            "g"
        } else {
            "f"
        });
        let outcome = install_import_specs(&tables, importer, &ModuleAliases::default(), &[spec]);
        let bound = !tables
            .get(&ModuleFullPath::from(importer))
            .unwrap()
            .name_candidates(&name)
            .is_empty();
        if allowed {
            outcome.unwrap_or_else(|e| panic!("{label}: {e}"));
            assert!(bound, "{label}: f is bound");
        } else {
            let message = outcome.expect_err(&label).to_string();
            assert!(message.contains("§8.2.3"), "{label}: {message}");
            assert!(!bound, "{label}: the refused import binds nothing");
        }
    }
}

/// A spec's module as written: its path, or `super`.
fn written_module(reference: &cranelisp_types::ModuleReference) -> &str {
    match reference {
        cranelisp_types::ModuleReference::Path(path) => path.as_ref(),
        cranelisp_types::ModuleReference::Parent(_) => "super",
    }
}

// spec: spec/08-modules.md §8.8.1 — the implicit prelude import is turned off
// by a spec spelled `prelude`: a `Path(prelude)` does, a `Parent` whose path
// is `prelude` does not, and a `Path(prelude)` beside an import alias named
// `prelude` still does, because the test reads the spelling, not the alias's
// target (int §6.9.8 row 8).
#[test]
fn prelude_fallback_reads_the_spelling_of_a_path() {
    let module = ModuleFullPath::from("prelude.m");
    let spelled = specific_spec("prelude", "f");
    let parent = ImportSpec {
        module: cranelisp_types::ModuleReference::Parent(ModuleFullPath::from("prelude")),
        ..specific_spec("unused", "f")
    };
    let alias = import_alias("other", "prelude");
    assert!(!gets_prelude_fallback(
        &module,
        std::slice::from_ref(&spelled),
        &[]
    ));
    assert!(gets_prelude_fallback(
        &module,
        std::slice::from_ref(&parent),
        &[]
    ));
    assert!(!gets_prelude_fallback(
        &module,
        &[alias.clone(), spelled],
        &[]
    ));
    assert!(
        gets_prelude_fallback(&module, &[alias], &[]),
        "control: the alias alone"
    );
}

// spec: spec/08-modules.md §8.5.4 edge 5; design/int/s130-src-defects.md §24
// row 9 — the installer called with two modules at once, as the index worker
// calls it, writes no name, no alias and no lookup dependency when the second
// is refused; and the same call put right writes both.
#[test]
fn a_refused_import_batch_writes_nothing() {
    let user = ModuleFullPath::from("user");
    let tables = root_and_child_q();
    ensure(&tables, "user");
    let aliases = ModuleAliases::default();
    let first = aliased_spec("q", "qq");
    let written = |tables: &SessionTables| {
        let table = tables.get(&user).unwrap();
        (
            table.name_candidates(&Symbol::from("g")).len(),
            table.lookup_dependencies().count(),
        )
    };
    let refused = [first.clone(), specific_spec("a.q", "nosuch")];
    install_import_specs(&tables, "user", &aliases, &refused).expect_err("no such name");
    assert_eq!(written(&tables), (0, 0));
    assert!(aliases.is_empty());

    install_import_specs(&tables, "user", &aliases, &[first]).unwrap();
    assert_eq!(written(&tables), (1, 1));
    assert_eq!(aliases.len(), 1);
}
