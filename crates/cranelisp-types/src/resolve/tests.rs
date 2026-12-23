use super::*;
use crate::{
    Binding, CallableArm, CallableOrigin, Decl, Life, ModuleAliasEntry, ModuleFullPath, Scheme,
    SymbolTable, Visibility,
};
use std::collections::HashMap;

fn scheme() -> Scheme {
    Scheme {
        type_vars: Vec::new(),
        constraints: HashMap::new(),
        ty: crate::Type::Int,
    }
}

fn declared(visibility: Visibility) -> Binding {
    Binding::new(
        Decl::Callable(crate::Callable {
            docstring: None,
            seq: 0,
            origin: CallableOrigin::Plain,
            arm: CallableArm::new(scheme(), Vec::new(), Life::Declared { prior: None }),
        }),
        visibility,
    )
}

fn table(path: &str, entries: Vec<(&str, Binding)>) -> SymbolTable {
    let mut table = SymbolTable::new(ModuleFullPath::from(path));
    for (name, binding) in entries {
        if binding.callable().is_some() {
            let callable = binding.callable().unwrap();
            table
                .declare(
                    Symbol::from(name),
                    callable.arm.scheme.clone(),
                    callable.arm.param_names.clone(),
                    callable.docstring.clone(),
                    callable.seq,
                    callable.origin.clone(),
                    binding.visibility,
                )
                .unwrap();
        } else {
            table.install_binding(Symbol::from(name), binding).unwrap();
        }
    }
    table
}

fn alias_entry(target: &str, visibility: Visibility) -> ModuleAliasEntry {
    ModuleAliasEntry::new(ModuleFullPath::from(target), visibility, Span::SYNTHETIC)
}

fn expose(
    table: &mut SymbolTable,
    local_name: &str,
    module: &str,
    symbol: &str,
    visibility: Visibility,
) {
    table
        .expose_candidate(
            Symbol::from(local_name),
            FQSymbol {
                module: ModuleFullPath::from(module),
                symbol: Symbol::from(symbol),
            },
            visibility,
        )
        .unwrap();
}

#[test]
fn module_alias_key_is_owner_scoped() {
    assert_eq!(
        module_alias_key(&ModuleFullPath::from("m.n"), "u"),
        ModuleFullPath::from("m.n.u")
    );
    assert_eq!(
        module_alias_key(&ModuleFullPath::from(""), "u"),
        ModuleFullPath::from("u")
    );
}

#[test]
fn scoped_alias_exact_and_undeclared_passthrough() {
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("client"), "u"),
        alias_entry("core.util", Visibility::Private),
    );
    assert_eq!(
        substitute_module_alias(
            &aliases,
            &ModuleFullPath::from("client"),
            &ModuleFullPath::from("u")
        ),
        Some(ModuleFullPath::from("core.util"))
    );
    assert_eq!(
        substitute_module_alias(
            &aliases,
            &ModuleFullPath::from("other"),
            &ModuleFullPath::from("u")
        ),
        Some(ModuleFullPath::from("u"))
    );
}

#[test]
fn two_referrers_cannot_borrow_each_others_local_alias() {
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("a"), "u"),
        alias_entry("left", Visibility::Private),
    );
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("b"), "u"),
        alias_entry("right", Visibility::Private),
    );
    assert_eq!(
        substitute_module_alias(
            &aliases,
            &ModuleFullPath::from("a"),
            &ModuleFullPath::from("u.deep")
        ),
        Some(ModuleFullPath::from("left.deep"))
    );
    assert_eq!(
        substitute_module_alias(
            &aliases,
            &ModuleFullPath::from("b"),
            &ModuleFullPath::from("u.deep")
        ),
        Some(ModuleFullPath::from("right.deep"))
    );
}

#[test]
fn public_submodule_mount_walks_by_resolved_prefix() {
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("client"), "u"),
        alias_entry("lib", Visibility::Private),
    );
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("lib"), "sub"),
        alias_entry("mounted.target", Visibility::Public),
    );
    assert_eq!(
        substitute_module_alias(
            &aliases,
            &ModuleFullPath::from("client"),
            &ModuleFullPath::from("u.sub.deep")
        ),
        Some(ModuleFullPath::from("mounted.target.deep"))
    );
}

#[test]
fn private_submodule_mount_is_not_traversed_downstream() {
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("lib"), "hidden"),
        alias_entry("secret", Visibility::Private),
    );
    assert_eq!(
        substitute_module_alias(
            &aliases,
            &ModuleFullPath::from("client"),
            &ModuleFullPath::from("lib.hidden.deep")
        ),
        Some(ModuleFullPath::from("lib.hidden.deep"))
    );
}

/// The aliases of cell AL3: `m` imports `x.b` under the alias `a`, and also
/// declares a child `a`, whose full path `m.a` is the alias's key.
fn alias_beside_a_child() -> ModuleAliases {
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("m"), "a"),
        alias_entry("x.b", Visibility::Private),
    );
    aliases
}

// spec: spec/08-modules.md §8.11.2.1 — a written path starts at the top
// level, so a module's own import alias has no claim on a later segment.
#[test]
fn own_import_alias_is_not_traversed_through_the_modules_full_path() {
    let aliases = alias_beside_a_child();
    let m = ModuleFullPath::from("m");
    for written in ["m.a", "m.a.deep"] {
        assert_eq!(
            substitute_module_alias(&aliases, &m, &ModuleFullPath::from(written)),
            Some(ModuleFullPath::from(written)),
            "`{written}` written in `m` names the child, not the alias's target"
        );
    }
}

// spec: spec/08-modules.md §8.3.6 — an import alias is a first segment.
#[test]
fn own_import_alias_still_leads_a_path() {
    let aliases = alias_beside_a_child();
    let m = ModuleFullPath::from("m");
    assert_eq!(
        substitute_module_alias(&aliases, &m, &ModuleFullPath::from("a")),
        Some(ModuleFullPath::from("x.b"))
    );
    assert_eq!(
        substitute_module_alias(&aliases, &m, &ModuleFullPath::from("a.deep")),
        Some(ModuleFullPath::from("x.b.deep"))
    );
}

// spec: spec/08-modules.md §8.4.4 — a public mount is part of its module's
// path for every reader, the module itself included.
#[test]
fn public_mount_is_traversed_through_the_full_path_from_inside_and_outside() {
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("m"), "pub"),
        alias_entry("mounted", Visibility::Public),
    );
    for referring in ["m", "client"] {
        assert_eq!(
            substitute_module_alias(
                &aliases,
                &ModuleFullPath::from(referring),
                &ModuleFullPath::from("m.pub.deep")
            ),
            Some(ModuleFullPath::from("mounted.deep")),
            "read from `{referring}`"
        );
    }
}

#[test]
fn alias_walk_refuses_more_than_the_shared_depth_limit() {
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("client"), "u"),
        alias_entry("n0", Visibility::Private),
    );
    let mut segments = vec!["u".to_string()];
    for index in 0..CHAIN_FOLLOW_DEPTH_LIMIT {
        let segment = format!("s{index}");
        aliases.insert(
            module_alias_key(&ModuleFullPath::from(format!("n{index}")), &segment),
            alias_entry(&format!("n{}", index + 1), Visibility::Public),
        );
        segments.push(segment);
    }
    let path = ModuleFullPath::from(segments.join("."));
    assert_eq!(
        substitute_module_alias(&aliases, &ModuleFullPath::from("client"), &path),
        Some(path)
    );
}

#[test]
fn unqualified_import_chain_returns_terminal_storage_key() {
    let mut current = table("client", vec![]);
    expose(
        &mut current,
        "renamed",
        "dep",
        "actual",
        Visibility::Private,
    );
    let dep = table("dep", vec![("actual", declared(Visibility::Public))]);
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("client"), current.clone());
    tables.insert(ModuleFullPath::from("dep"), dep);
    let view = View::single(&current);
    let aliases = ModuleAliases::new();
    let current_path = ModuleFullPath::from("client");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);
    let resolved = scope.resolve("renamed", Span::SYNTHETIC).unwrap();
    assert_eq!(resolved.canonical.module, ModuleFullPath::from("dep"));
    assert_eq!(resolved.canonical.symbol, Symbol::from("actual"));
}

#[test]
fn qualified_resolution_uses_referring_module_alias() {
    let current = table("client", vec![]);
    let dep = table("dep", vec![("f", declared(Visibility::Public))]);
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("client"), current.clone());
    tables.insert(ModuleFullPath::from("dep"), dep);
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("client"), "u"),
        alias_entry("dep", Visibility::Private),
    );
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("client");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);
    assert_eq!(
        scope
            .resolve("u/f", Span::SYNTHETIC)
            .unwrap()
            .canonical
            .module,
        ModuleFullPath::from("dep")
    );
}

#[test]
fn referring_alias_precedes_same_spelled_real_module() {
    let current = table("client", vec![]);
    let alias_target = table("dep", vec![("f", declared(Visibility::Public))]);
    let same_spelled_module = table("u", vec![("f", declared(Visibility::Public))]);
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("client"), current.clone());
    tables.insert(ModuleFullPath::from("dep"), alias_target);
    tables.insert(ModuleFullPath::from("u"), same_spelled_module);
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&ModuleFullPath::from("client"), "u"),
        alias_entry("dep", Visibility::Private),
    );
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("client");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);

    assert_eq!(
        scope
            .resolve("u/f", Span::SYNTHETIC)
            .unwrap()
            .canonical
            .module,
        ModuleFullPath::from("dep")
    );
}

#[test]
fn qualified_private_terminal_is_reported_private() {
    let current = table("client", vec![]);
    let dep = table("dep", vec![("f", declared(Visibility::Private))]);
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("client"), current.clone());
    tables.insert(ModuleFullPath::from("dep"), dep);
    let aliases = ModuleAliases::new();
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("client");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);
    assert!(matches!(
        scope.resolve("dep/f", Span::SYNTHETIC),
        Err(ResolveError::PrivateInaccessible { .. })
    ));
}

// spec: spec/08-modules.md §8.9.2 and spec/09-macros.md §§9.1.3/9.4.4.
//   tests/plan/s121-test-plan.md §3.9 QR-1.
#[test]
fn qualified_short_exposure_resolves_exact_terminal_without_leaking_or_exposing_private() {
    let current = table("client", vec![]);
    let mut dep = table("dep", vec![("SList.SNil", declared(Visibility::Public))]);
    expose(&mut dep, "SNil", "dep", "SList.SNil", Visibility::Public);
    expose(
        &mut dep,
        "HiddenNil",
        "dep",
        "SList.SNil",
        Visibility::Private,
    );
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("client"), current.clone());
    tables.insert(ModuleFullPath::from("dep"), dep);
    let aliases = ModuleAliases::new();
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("client");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);
    let canonical = FQSymbol {
        module: ModuleFullPath::from("dep"),
        symbol: Symbol::from("SList.SNil"),
    };

    assert_eq!(
        scope
            .resolve("dep/SList.SNil", Span::SYNTHETIC)
            .unwrap()
            .canonical,
        canonical
    );
    assert_eq!(
        scope
            .resolve("dep/SNil", Span::SYNTHETIC)
            .unwrap()
            .canonical,
        canonical
    );
    assert!(matches!(
        scope.resolve("SNil", Span::SYNTHETIC),
        Err(ResolveError::TypeNotFound { .. })
    ));
    assert!(matches!(
        scope.resolve("dep/HiddenNil", Span::SYNTHETIC),
        Err(ResolveError::PrivateInaccessible { .. })
    ));
}

// spec: spec/08-modules.md §8.6.5.
//   tests/plan/s121-test-plan.md §3.9 QR-1.
#[test]
fn qualified_short_exposure_preserves_distinct_terminal_ambiguity() {
    let current = table("client", vec![]);
    let mut dep = table(
        "dep",
        vec![
            ("Left.value", declared(Visibility::Public)),
            ("Right.value", declared(Visibility::Public)),
        ],
    );
    let left = FQSymbol {
        module: ModuleFullPath::from("dep"),
        symbol: Symbol::from("Left.value"),
    };
    let right = FQSymbol {
        module: ModuleFullPath::from("dep"),
        symbol: Symbol::from("Right.value"),
    };
    dep.expose_candidate(Symbol::from("name"), left.clone(), Visibility::Public)
        .unwrap();
    dep.expose_candidate(Symbol::from("name"), right.clone(), Visibility::Public)
        .unwrap();
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("client"), current.clone());
    tables.insert(ModuleFullPath::from("dep"), dep);
    let aliases = ModuleAliases::new();
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("client");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);

    let Err(ResolveError::Ambiguous { candidates, .. }) =
        scope.resolve("dep/name", Span::SYNTHETIC)
    else {
        panic!("two distinct qualified candidates must remain ambiguous");
    };
    assert_eq!(candidates.len(), 2);
    assert!(candidates.contains(&left));
    assert!(candidates.contains(&right));
}

#[test]
fn macro_projection_reads_macro_declaration() {
    let mut current = table("m", Vec::new());
    current
        .install_macro(
            Symbol::from("mac"),
            None,
            0,
            crate::Sexp::List(Vec::new(), Span::SYNTHETIC),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("m"), current.clone());
    let aliases = ModuleAliases::new();
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("m");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);
    assert_eq!(
        scope
            .resolve_macro_head("mac", Span::SYNTHETIC)
            .unwrap()
            .unwrap()
            .symbol,
        Symbol::from("mac")
    );
}

#[test]
fn macro_projection_filters_nonmacro_candidates_before_deciding_ambiguity() {
    let mut current = table("m", vec![("ordinary", declared(Visibility::Public))]);
    current
        .install_macro(
            Symbol::from("macro"),
            None,
            0,
            crate::Sexp::List(Vec::new(), Span::SYNTHETIC),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    expose(&mut current, "head", "m", "ordinary", Visibility::Private);
    expose(&mut current, "head", "m", "macro", Visibility::Private);
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("m"), current.clone());
    let aliases = ModuleAliases::new();
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("m");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);

    assert!(matches!(
        scope.resolve("head", Span::SYNTHETIC),
        Err(ResolveError::Ambiguous { .. })
    ));
    assert_eq!(
        scope.resolve_macro_head("head", Span::SYNTHETIC).unwrap(),
        Some(FQSymbol {
            module: ModuleFullPath::from("m"),
            symbol: Symbol::from("macro"),
        })
    );
}

#[test]
fn prelude_fallback_remains_public_head_only() {
    let current = table("client", vec![]);
    let prelude = table("prelude", vec![("x", declared(Visibility::Public))]);
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("client"), current.clone());
    tables.insert(ModuleFullPath::from("prelude"), prelude);
    let aliases = ModuleAliases::new();
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("client");
    let prelude_path = ModuleFullPath::from("prelude");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, Some(&prelude_path));
    assert_eq!(
        scope
            .resolve("x", Span::SYNTHETIC)
            .unwrap()
            .canonical
            .module,
        prelude_path
    );
}

#[test]
fn unqualified_candidates_union_inner_and_implicit_prelude_sets() {
    let current = table("client", vec![("x", declared(Visibility::Private))]);
    let prelude = table("prelude", vec![("x", declared(Visibility::Public))]);
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("client"), current.clone());
    tables.insert(ModuleFullPath::from("prelude"), prelude);
    let aliases = ModuleAliases::new();
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("client");
    let prelude_path = ModuleFullPath::from("prelude");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, Some(&prelude_path));

    let candidates = scope.resolve_candidates("x", Span::SYNTHETIC).unwrap();
    assert_eq!(candidates.len(), 2);
    assert_eq!(candidates[0].canonical.module, current_path);
    assert_eq!(candidates[1].canonical.module, prelude_path);
    assert!(matches!(
        scope.resolve("x", Span::SYNTHETIC),
        Err(ResolveError::Ambiguous { candidates, .. }) if candidates.len() == 2
    ));
}

#[test]
fn implicit_prelude_candidate_for_same_terminal_is_deduplicated() {
    let mut current = table("client", vec![]);
    expose(
        &mut current,
        "x",
        "dependency",
        "terminal",
        Visibility::Private,
    );
    let mut prelude = table("prelude", vec![]);
    expose(
        &mut prelude,
        "x",
        "dependency",
        "terminal",
        Visibility::Public,
    );
    let dependency = table(
        "dependency",
        vec![("terminal", declared(Visibility::Public))],
    );
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("client"), current.clone());
    tables.insert(ModuleFullPath::from("prelude"), prelude);
    tables.insert(ModuleFullPath::from("dependency"), dependency);
    let aliases = ModuleAliases::new();
    let view = View::single(&current);
    let current_path = ModuleFullPath::from("client");
    let prelude_path = ModuleFullPath::from("prelude");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, Some(&prelude_path));

    let candidates = scope.resolve_candidates("x", Span::SYNTHETIC).unwrap();
    assert_eq!(candidates.len(), 1);
    assert_eq!(
        candidates[0].canonical,
        FQSymbol {
            module: ModuleFullPath::from("dependency"),
            symbol: Symbol::from("terminal"),
        }
    );
    assert_eq!(
        scope.resolve("x", Span::SYNTHETIC).unwrap().canonical,
        candidates[0].canonical
    );
}

#[test]
fn prelude_alias_head_visibility_controls_public_terminal_fallback() {
    let client_path = ModuleFullPath::from("client");
    let prelude_path = ModuleFullPath::from("prelude");
    let library_path = ModuleFullPath::from("library");
    let current = table("client", vec![]);
    let library = table("library", vec![("terminal", declared(Visibility::Public))]);
    let aliases = ModuleAliases::new();
    let view = View::single(&current);

    let mut private_prelude = table("prelude", vec![]);
    expose(
        &mut private_prelude,
        "visible_name",
        "library",
        "terminal",
        Visibility::Private,
    );
    let private_tables = SymbolTables::new();
    private_tables.insert(client_path.clone(), current.clone());
    private_tables.insert(prelude_path.clone(), private_prelude);
    private_tables.insert(library_path.clone(), library.clone());
    let private_scope = ResolutionScope::new(
        &private_tables,
        &aliases,
        &view,
        &client_path,
        Some(&prelude_path),
    );
    assert!(matches!(
        private_scope.resolve("visible_name", Span::SYNTHETIC),
        Err(ResolveError::TypeNotFound {
            name,
            from_module,
            ..
        }) if name == "visible_name" && from_module == client_path
    ));

    let mut public_prelude = table("prelude", vec![]);
    expose(
        &mut public_prelude,
        "visible_name",
        "library",
        "terminal",
        Visibility::Public,
    );
    let public_tables = SymbolTables::new();
    public_tables.insert(client_path.clone(), current.clone());
    public_tables.insert(prelude_path.clone(), public_prelude);
    public_tables.insert(library_path.clone(), library);
    let public_scope = ResolutionScope::new(
        &public_tables,
        &aliases,
        &view,
        &client_path,
        Some(&prelude_path),
    );
    let resolved = public_scope
        .resolve("visible_name", Span::SYNTHETIC)
        .unwrap();
    assert_eq!(resolved.canonical.module, library_path);
    assert_eq!(resolved.canonical.symbol, Symbol::from("terminal"));
}

#[test]
fn union_view_same_module_candidate_resolves_terminal() {
    let current_path = ModuleFullPath::from("client");
    let staging = table("client", vec![("terminal", declared(Visibility::Private))]);
    let mut staging = staging;
    expose(
        &mut staging,
        "head",
        "client",
        "terminal",
        Visibility::Private,
    );
    let live = table("client", vec![]);
    let tables = SymbolTables::new();
    tables.insert(current_path.clone(), live.clone());
    let aliases = ModuleAliases::new();
    let view = View::union(&staging, &live);
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);

    let resolved = scope.resolve("head", Span::SYNTHETIC).unwrap();
    assert_eq!(resolved.canonical.module, current_path);
    assert_eq!(resolved.canonical.symbol, Symbol::from("terminal"));
}

// spec: design/arch/interfaces.md §Qualified lookup dependencies — T5
//   (tests/plan/s122-evidence-delta.md LD-T).
#[test]
fn lookup_module_names_the_table_that_answered_a_foreign_qualified_spelling() {
    let current_path = ModuleFullPath::from("client");
    let prelude_path = ModuleFullPath::from("prelude");
    let mut current = table("client", vec![("k", declared(Visibility::Private))]);
    expose(
        &mut current,
        "renamed",
        "dep",
        "actual",
        Visibility::Private,
    );
    let mut reexporter = table("r", vec![]);
    expose(&mut reexporter, "f", "c", "f", Visibility::Public);
    let tables = SymbolTables::new();
    tables.insert(current_path.clone(), current.clone());
    for (path, names) in [
        ("dep", vec!["f", "actual"]),
        ("c", vec!["f"]),
        ("client.util", vec!["two"]),
        ("util", vec!["three"]),
        ("prelude", vec!["px"]),
    ] {
        let entries = names
            .into_iter()
            .map(|name| (name, declared(Visibility::Public)))
            .collect();
        tables.insert(ModuleFullPath::from(path), table(path, entries));
    }
    tables.insert(ModuleFullPath::from("r"), reexporter);
    let aliases = ModuleAliases::new();
    aliases.insert(
        module_alias_key(&current_path, "u"),
        alias_entry("dep", Visibility::Private),
    );
    let view = View::single(&current);
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, Some(&prelude_path));
    let answered = |name: &str| {
        let resolved = scope.resolve(name, Span::SYNTHETIC).unwrap();
        (
            resolved.canonical.module.to_string(),
            resolved.lookup_module.map(|module| module.to_string()),
        )
    };
    let named = |canonical: &str, lookup: &str| (canonical.to_string(), Some(lookup.to_string()));
    let unrecorded = |canonical: &str| (canonical.to_string(), None);

    assert_eq!(
        answered("u/f"),
        named("dep", "dep"),
        "alias target, not alias"
    );
    assert_eq!(
        answered("r/f"),
        named("c", "r"),
        "spelled hop, not terminal home"
    );
    assert_eq!(
        answered("client.util/two"),
        named("client.util", "client.util")
    );
    assert!(scope.resolve("client.util/three", Span::SYNTHETIC).is_err());
    assert_eq!(
        answered("util/three"),
        named("util", "util"),
        "absolute after child miss"
    );

    assert_eq!(answered("k"), unrecorded("client"));
    assert_eq!(answered("client/k"), unrecorded("client"));
    assert_eq!(answered("renamed"), unrecorded("dep"));
    assert_eq!(answered("px"), unrecorded("prelude"));

    let descendant_path = ModuleFullPath::from("client.util");
    let descendant = table("client.util", vec![]);
    let descendant_view = View::single(&descendant);
    let descendant_scope =
        ResolutionScope::new(&tables, &aliases, &descendant_view, &descendant_path, None);
    let private_ancestor = descendant_scope
        .resolve("client/k", Span::SYNTHETIC)
        .unwrap();
    assert_eq!(
        (
            private_ancestor.canonical.module,
            private_ancestor.lookup_module
        ),
        (current_path.clone(), Some(current_path)),
        "descendant's qualified spelling of an ancestor-private binding"
    );
}

/// `exposure_visibility` applies to every staged and live exposure:
/// `Private` models an import, `Public` an export.
fn own_module_scope_fixture(
    exposure_visibility: Visibility,
    staging_entries: Vec<(&str, Binding)>,
    staging_exposures: &[(&str, &str, &str)],
    live_exposures: &[(&str, &str, &str)],
    dependency_names: &[&str],
) -> (SymbolTables<(), ()>, SymbolTable, SymbolTable) {
    let mut staging = table("cur", staging_entries);
    for (local, module, symbol) in staging_exposures {
        expose(&mut staging, local, module, symbol, exposure_visibility);
    }
    let mut live = table("cur", vec![]);
    for (local, module, symbol) in live_exposures {
        expose(&mut live, local, module, symbol, exposure_visibility);
    }
    let tables = SymbolTables::new();
    tables.insert(ModuleFullPath::from("cur"), live.clone());
    let dependency_entries = dependency_names
        .iter()
        .map(|name| (*name, declared(Visibility::Public)))
        .collect();
    tables.insert(ModuleFullPath::from("m"), table("m", dependency_entries));
    (tables, staging, live)
}

fn fq(module: &str, symbol: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(symbol),
    }
}

// spec: spec/08-modules.md §8.6.5 rule 1, §8.6.1 — a qualifier naming the
//   current module selects that module's own declaration, not its imports
//   (tests/plan/s126-evidence-delta.md §29, condition 47).
#[test]
fn own_module_qualifier_selects_staged_local_over_private_import() {
    let (tables, staging, live) = own_module_scope_fixture(
        Visibility::Private,
        vec![("f", declared(Visibility::Private))],
        &[],
        &[("f", "m", "f")],
        &["f"],
    );
    let aliases = ModuleAliases::new();
    let view = View::union(&staging, &live);
    let current_path = ModuleFullPath::from("cur");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);

    let qualified: Vec<_> = scope
        .resolve_candidates("cur/f", Span::SYNTHETIC)
        .unwrap()
        .into_iter()
        .map(|resolved| resolved.canonical)
        .collect();
    assert_eq!(qualified, vec![fq("cur", "f")]);
    assert_eq!(
        scope.resolve("cur/f", Span::SYNTHETIC).unwrap().canonical,
        fq("cur", "f")
    );

    let bare: Vec<_> = scope
        .resolve_candidates("f", Span::SYNTHETIC)
        .unwrap()
        .into_iter()
        .map(|resolved| resolved.canonical)
        .collect();
    assert_eq!(bare, vec![fq("cur", "f"), fq("m", "f")]);
    assert!(matches!(
        scope.resolve("f", Span::SYNTHETIC),
        Err(ResolveError::Ambiguous { candidates, .. }) if candidates.len() == 2
    ));
}

// spec: spec/08-modules.md §8.6.5 rule 1 — the own-module selection is by
//   terminal home, so a local constructor whose storage key differs from its
//   spelling still resolves (arch condition C1, S126). The imported `m/Some`
//   makes a by-key selection fall back to the ambiguous whole set.
#[test]
fn own_module_qualifier_reaches_staged_local_constructor_by_terminal_home() {
    let (tables, staging, live) = own_module_scope_fixture(
        Visibility::Private,
        vec![("Option.Some", declared(Visibility::Private))],
        &[("Some", "cur", "Option.Some")],
        &[("Some", "m", "Some")],
        &["Some"],
    );
    let aliases = ModuleAliases::new();
    let view = View::union(&staging, &live);
    let current_path = ModuleFullPath::from("cur");
    let scope = ResolutionScope::new(&tables, &aliases, &view, &current_path, None);

    assert_eq!(
        scope
            .resolve("cur/Some", Span::SYNTHETIC)
            .unwrap()
            .canonical,
        fq("cur", "Option.Some")
    );
}

fn own_module_scope(
    tables: &SymbolTables<(), ()>,
    view: &View<'_, (), ()>,
    resolve: impl FnOnce(&ResolutionScope<'_, (), ()>),
) {
    let aliases = ModuleAliases::new();
    let current_path = ModuleFullPath::from("cur");
    resolve(&ResolutionScope::new(
        tables,
        &aliases,
        view,
        &current_path,
        None,
    ));
}

// spec: spec/08-modules.md §8.6.5 rule 1 — an import alone does not define a
//   qualified name: with no own-home candidate and no export, `cur/f` misses in
//   the not-found class (never a load gap), while bare `f` still reaches the
//   import (user ruling 2026-12-04, S126).
#[test]
fn own_module_qualifier_does_not_reach_an_import() {
    let (tables, staging, live) =
        own_module_scope_fixture(Visibility::Private, vec![], &[], &[("f", "m", "f")], &["f"]);
    own_module_scope(&tables, &View::union(&staging, &live), |scope| {
        assert!(matches!(
            scope.resolve("cur/f", Span::SYNTHETIC),
            Err(ResolveError::TypeNotFound { .. })
        ));
        assert_eq!(
            scope.resolve("f", Span::SYNTHETIC).unwrap().canonical,
            fq("m", "f")
        );
    });
}

// spec: spec/08-modules.md §8.6.5 rule 1 — an export defines the qualified
//   name: `cur/f` reaches the exported terminal, from live and from staging.
#[test]
fn own_module_qualifier_reaches_an_export() {
    let (tables, staging, live) =
        own_module_scope_fixture(Visibility::Public, vec![], &[], &[("f", "m", "f")], &["f"]);
    own_module_scope(&tables, &View::union(&staging, &live), |scope| {
        assert_eq!(
            scope.resolve("cur/f", Span::SYNTHETIC).unwrap().canonical,
            fq("m", "f")
        );
    });

    let (tables, staging, live) =
        own_module_scope_fixture(Visibility::Public, vec![], &[("f", "m", "f")], &[], &["f"]);
    own_module_scope(&tables, &View::union(&staging, &live), |scope| {
        assert_eq!(
            scope.resolve("cur/f", Span::SYNTHETIC).unwrap().canonical,
            fq("m", "f")
        );
    });
}

// spec: spec/08-modules.md §8.6.5 rule 1 — the own-home declaration beats an
//   export of the same spelling.
#[test]
fn own_module_qualifier_prefers_home_over_an_export() {
    let (tables, staging, live) = own_module_scope_fixture(
        Visibility::Public,
        vec![("f", declared(Visibility::Private))],
        &[],
        &[("f", "m", "f")],
        &["f"],
    );
    own_module_scope(&tables, &View::union(&staging, &live), |scope| {
        assert_eq!(
            scope.resolve("cur/f", Span::SYNTHETIC).unwrap().canonical,
            fq("cur", "f")
        );
    });
}

// --- The access rule (design/arch/interfaces.md, row AC-1) ----------------

fn declare_submodule(table: &mut SymbolTable, name: &str, visibility: Visibility) {
    table.submodules.push(crate::ModDecl {
        name: crate::ModuleName::from(name),
        visibility,
        inline_body: None,
        span: Span::SYNTHETIC,
    });
}

fn tables_of(modules: Vec<SymbolTable>) -> SymbolTables<(), ()> {
    let tables = SymbolTables::new();
    for module in modules {
        tables.insert(module.path.clone(), module);
    }
    tables
}

fn exposed(
    tables: &SymbolTables<(), ()>,
    module: &str,
    name: &str,
    accessor: &str,
) -> Result<Vec<FQSymbol>, ResolveError> {
    exposed_terminals(
        tables,
        &ModuleFullPath::from(module),
        &Symbol::from(name),
        &ModuleFullPath::from(accessor),
        Span::SYNTHETIC,
    )
}

/// `p` holds a private type's constructor and a private trait's method, each
/// exposed under its short member name, a private `hid`, and an import of
/// `z/g`; its child `p.c` exports `hid`.
fn private_subtree_fixture() -> SymbolTables<(), ()> {
    let mut p = table(
        "p",
        vec![
            ("Box.Bx", declared(Visibility::Private)),
            ("Tr.tm", declared(Visibility::Private)),
            ("hid", declared(Visibility::Private)),
        ],
    );
    declare_submodule(&mut p, "c", Visibility::Public);
    expose(&mut p, "Bx", "p", "Box.Bx", Visibility::Private);
    expose(&mut p, "tm", "p", "Tr.tm", Visibility::Private);
    expose(&mut p, "g", "z", "g", Visibility::Private);
    let mut child = table("p.c", vec![]);
    expose(&mut child, "hid", "p", "hid", Visibility::Public);
    tables_of(vec![
        p,
        child,
        table("z", vec![("g", declared(Visibility::Public))]),
        table("q", vec![]),
    ])
}

// spec: spec/08-modules.md §8.7.3 — a private definition, under its short
//   member name too, is exposed to the defining module's subtree and refused
//   as private outside it (S127 evidence delta §3.1, D1; rule 3).
#[test]
fn private_short_member_name_is_exposed_to_the_subtree_only() {
    let tables = private_subtree_fixture();
    assert_eq!(
        exposed(&tables, "p", "Bx", "p.c").unwrap(),
        vec![fq("p", "Box.Bx")]
    );
    assert_eq!(
        exposed(&tables, "p", "tm", "p.c").unwrap(),
        vec![fq("p", "Tr.tm")]
    );
    assert_eq!(
        exposed(&tables, "p", "Box.Bx", "p.c").unwrap(),
        vec![fq("p", "Box.Bx")]
    );
    for name in ["Bx", "tm", "Box.Bx", "hid"] {
        assert!(
            matches!(
                exposed(&tables, "p", name, "q"),
                Err(ResolveError::PrivateInaccessible { ref defining_module, .. })
                    if *defining_module == "p"
            ),
            "{name} from outside the subtree"
        );
    }
}

// spec: spec/08-modules.md §8.7.3, re-export rule — a public export of an
//   ancestor's private name is exposed to every accessor, the terminal's own
//   visibility and home not consulted again (S127 evidence delta §4; rule 2).
#[test]
fn public_export_of_a_private_name_is_exposed_to_every_accessor() {
    let tables = private_subtree_fixture();
    assert_eq!(
        exposed(&tables, "p.c", "hid", "q").unwrap(),
        vec![fq("p", "hid")]
    );
    assert_eq!(
        exposed(&tables, "p.c", "hid", "p").unwrap(),
        vec![fq("p", "hid")]
    );
}

// spec: spec/08-modules.md §8.7.3, "An import is local" — an import held by
//   a module is exposed to no accessor, its own child included (rule 4).
#[test]
fn an_import_is_exposed_to_no_accessor() {
    let tables = private_subtree_fixture();
    for accessor in ["p.c", "q"] {
        assert!(
            matches!(
                exposed(&tables, "p", "g", accessor),
                Err(ResolveError::TypeNotFound { .. })
            ),
            "from {accessor}"
        );
    }
}

/// `p` defines a public type `T` with constructor `T.MkT` and a public trait
/// `Tr` with method `Tr.tm`; `x` exports both parents and imports `p/Hidden`.
fn dotted_reexport_fixture() -> SymbolTables<(), ()> {
    let p = table(
        "p",
        vec![
            ("T", declared(Visibility::Public)),
            ("T.MkT", declared(Visibility::Public)),
            ("Tr", declared(Visibility::Public)),
            ("Tr.tm", declared(Visibility::Public)),
            ("Hidden", declared(Visibility::Public)),
            ("Hidden.Mk", declared(Visibility::Public)),
        ],
    );
    let mut x = table("x", vec![]);
    expose(&mut x, "T", "p", "T", Visibility::Public);
    expose(&mut x, "Tr", "p", "Tr", Visibility::Public);
    expose(&mut x, "Hidden", "p", "Hidden", Visibility::Private);
    tables_of(vec![p, x, table("main", vec![])])
}

// spec: spec/08-modules.md §8.5.2, §8.5.3 — a dotted member is answered
//   through the parent the qualifier exposes, for a constructor and a trait
//   method; an imported parent and an absent member answer nothing
//   (S127 evidence delta §5, ACT-1123's outside face; rule 5).
#[test]
fn dotted_member_is_answered_through_the_exposed_parent() {
    let tables = dotted_reexport_fixture();
    assert_eq!(
        exposed(&tables, "x", "T.MkT", "main").unwrap(),
        vec![fq("p", "T.MkT")]
    );
    assert_eq!(
        exposed(&tables, "x", "Tr.tm", "main").unwrap(),
        vec![fq("p", "Tr.tm")]
    );
    for name in ["T.Nope", "Hidden.Mk"] {
        assert!(
            matches!(
                exposed(&tables, "x", name, "main"),
                Err(ResolveError::TypeNotFound { .. })
            ),
            "{name}"
        );
    }
}

/// `p` declares `(mod- internal)` and `(mod- a)`; `p.a` declares `(mod b)`.
/// With `ancestors_loaded` false only the leaf modules have tables.
fn private_submodule_fixture(ancestors_loaded: bool) -> SymbolTables<(), ()> {
    let mut p = table("p", vec![]);
    declare_submodule(&mut p, "internal", Visibility::Private);
    declare_submodule(&mut p, "a", Visibility::Private);
    declare_submodule(&mut p, "x", Visibility::Public);
    let mut a = table("p.a", vec![]);
    declare_submodule(&mut a, "b", Visibility::Public);
    let mut modules = vec![
        table("p.internal", vec![("leaf", declared(Visibility::Public))]),
        table("p.a.b", vec![("leaf", declared(Visibility::Public))]),
    ];
    if ancestors_loaded {
        modules.extend([p, a]);
    }
    tables_of(modules)
}

fn reachable(
    tables: &SymbolTables<(), ()>,
    module: &str,
    accessor: &str,
) -> Result<(), ResolveError> {
    check_module_reachable(
        tables,
        &ModuleFullPath::from(module),
        &ModuleFullPath::from(accessor),
        Span::SYNTHETIC,
    )
}

// spec: spec/08-modules.md §8.2.3 — a private submodule, and every module
//   beneath it, is reachable only from the declaring module's subtree; every
//   ancestor level is read, not only the immediate parent (S127 evidence
//   delta §12, condition 49, wrong implementation 9; rule 1).
#[test]
fn private_submodule_is_refused_outside_the_declaring_subtree() {
    let tables = private_submodule_fixture(true);
    for (module, refused_at) in [("p.internal", "p.internal"), ("p.a.b", "p.a")] {
        let Err(ResolveError::PrivateSubmodule {
            module: private,
            declared_in,
            from_module,
            ..
        }) = reachable(&tables, module, "main")
        else {
            panic!("{module} must be refused from main");
        };
        assert_eq!(private, ModuleFullPath::from(refused_at));
        assert_eq!(declared_in, ModuleFullPath::from("p"));
        assert_eq!(from_module, ModuleFullPath::from("main"));
        assert!(matches!(
            exposed(&tables, module, "leaf", "main"),
            Err(ResolveError::PrivateSubmodule { .. })
        ));
        for accessor in ["p", "p.x", "p.internal"] {
            reachable(&tables, module, accessor).unwrap();
        }
        assert_eq!(
            exposed(&tables, module, "leaf", "p.x").unwrap(),
            vec![fq(module, "leaf")]
        );
    }
    reachable(&tables, "p.x", "main").unwrap();
}

// spec: spec/08-modules.md §8.2.3 — the refusal does not wait for the
//   submodule's own table, and an ancestor level with no table constrains
//   nothing (row SM-1, item 5).
#[test]
fn private_submodule_reach_reads_only_loaded_ancestor_levels() {
    let loaded = private_submodule_fixture(true);
    assert!(matches!(
        exposed(&loaded, "p.unloaded", "leaf", "main"),
        Err(ResolveError::QualifiedModuleUnknown { .. })
    ));
    let mut p = table("p", vec![]);
    declare_submodule(&mut p, "cold", Visibility::Private);
    let tables = tables_of(vec![p]);
    assert!(matches!(
        exposed(&tables, "p.cold", "leaf", "main"),
        Err(ResolveError::PrivateSubmodule { .. })
    ));

    let unloaded = private_submodule_fixture(false);
    reachable(&unloaded, "p.internal", "main").unwrap();
    reachable(&unloaded, "p.a.b", "main").unwrap();
}

fn scope_in<'a>(
    tables: &'a SymbolTables<(), ()>,
    aliases: &'a ModuleAliases,
    view: &'a View<'a, (), ()>,
    current: &'a ModuleFullPath,
) -> ResolutionScope<'a, (), ()> {
    ResolutionScope::new(tables, aliases, view, current, None)
}

// spec: spec/08-modules.md §8.7.3, §8.5.3, §8.2.3 — a qualified reference to
//   another module answers by the access rule: D1, the re-export's qualified
//   face, a dotted member through an exporter, and a private submodule
//   reached by its written path or through an alias.
#[test]
fn foreign_qualified_reference_answers_by_the_access_rule() {
    let tables = private_subtree_fixture();
    let aliases = ModuleAliases::new();
    let child_path = ModuleFullPath::from("p.c");
    let child = table("p.c", vec![]);
    let child_view = View::single(&child);
    let from_child = scope_in(&tables, &aliases, &child_view, &child_path);
    assert_eq!(
        from_child
            .resolve("p/Bx", Span::SYNTHETIC)
            .unwrap()
            .canonical,
        fq("p", "Box.Bx")
    );
    assert_eq!(
        from_child
            .resolve("p/tm", Span::SYNTHETIC)
            .unwrap()
            .canonical,
        fq("p", "Tr.tm")
    );
    assert!(from_child.resolve("p/g", Span::SYNTHETIC).is_err());

    let outside_path = ModuleFullPath::from("q");
    let outside = table("q", vec![]);
    let outside_view = View::single(&outside);
    let from_outside = scope_in(&tables, &aliases, &outside_view, &outside_path);
    let reexported = from_outside.resolve("p.c/hid", Span::SYNTHETIC).unwrap();
    assert_eq!(
        (reexported.canonical, reexported.lookup_module),
        (fq("p", "hid"), Some(child_path.clone()))
    );
    assert!(matches!(
        from_outside.resolve("p/Bx", Span::SYNTHETIC),
        Err(ResolveError::PrivateInaccessible { .. })
    ));

    let tables = dotted_reexport_fixture();
    let main_path = ModuleFullPath::from("main");
    let main = table("main", vec![]);
    let main_view = View::single(&main);
    let from_main = scope_in(&tables, &aliases, &main_view, &main_path);
    let member = from_main.resolve("x/T.MkT", Span::SYNTHETIC).unwrap();
    assert_eq!(
        (member.canonical, member.lookup_module),
        (fq("p", "T.MkT"), Some(ModuleFullPath::from("x")))
    );
    assert_eq!(
        from_main
            .resolve("x/Tr.tm", Span::SYNTHETIC)
            .unwrap()
            .canonical,
        fq("p", "Tr.tm")
    );

    let tables = private_submodule_fixture(true);
    aliases.insert(
        module_alias_key(&main_path, "pi"),
        alias_entry("p.internal", Visibility::Private),
    );
    let from_main = scope_in(&tables, &aliases, &main_view, &main_path);
    for spelling in ["p.internal/leaf", "pi/leaf", "p.a.b/leaf"] {
        assert!(
            matches!(
                from_main.resolve(spelling, Span::SYNTHETIC),
                Err(ResolveError::PrivateSubmodule { .. })
            ),
            "{spelling}"
        );
    }
    assert!(matches!(
        from_main.resolve_macro_head("pi/leaf", Span::SYNTHETIC),
        Err(ResolveError::PrivateSubmodule { .. })
    ));
}

// spec: spec/08-modules.md §8.5.2, §8.6.5 rule 1 — inside the exporter, the
//   own-module qualifier answers a dotted member through the parent its
//   staged view gives, in the arm's order; an imported parent gives nothing
//   (row AC-1, the own-module arm's rule 5; ACT-1123's inside face).
#[test]
fn own_module_qualifier_answers_a_dotted_member_through_its_parent() {
    let tables = dotted_reexport_fixture();
    let aliases = ModuleAliases::new();
    let x_path = ModuleFullPath::from("x");
    let live = tables.get(&x_path).unwrap().clone();
    let staging = table("x", vec![]);
    let view = View::union(&staging, &live);
    let scope = scope_in(&tables, &aliases, &view, &x_path);
    assert_eq!(
        scope.resolve("x/T.MkT", Span::SYNTHETIC).unwrap().canonical,
        fq("p", "T.MkT")
    );
    assert_eq!(
        scope.resolve("x/Tr.tm", Span::SYNTHETIC).unwrap().canonical,
        fq("p", "Tr.tm")
    );
    assert!(matches!(
        scope.resolve("x/Hidden.Mk", Span::SYNTHETIC),
        Err(ResolveError::TypeNotFound { .. })
    ));

    let staged_local = table(
        "x",
        vec![
            ("T", declared(Visibility::Private)),
            ("T.MkT", declared(Visibility::Private)),
        ],
    );
    let view = View::union(&staged_local, &live);
    let scope = scope_in(&tables, &aliases, &view, &x_path);
    assert_eq!(
        scope.resolve("x/T.MkT", Span::SYNTHETIC).unwrap().canonical,
        fq("x", "T.MkT")
    );

    let mut staged_alias = table(
        "x",
        vec![
            ("U", declared(Visibility::Private)),
            ("U.Mk", declared(Visibility::Private)),
        ],
    );
    expose(&mut staged_alias, "V", "x", "U", Visibility::Private);
    let view = View::union(&staged_alias, &live);
    let scope = scope_in(&tables, &aliases, &view, &x_path);
    assert_eq!(
        scope.resolve("x/V.Mk", Span::SYNTHETIC).unwrap().canonical,
        fq("x", "U.Mk")
    );
}

// --- Rows MP-1b and MP-1d: `super` has one reader, and the walk asks it ---

// spec: spec/08-modules.md §8.3.8, §8.11.2.1 — how a written module path reads
#[test]
fn a_written_module_path_reads_as_the_parent_a_path_or_no_module() {
    let child = ModuleFullPath::from("a.b");
    assert_eq!(
        ModuleReference::read(&child, "super"),
        Some(ModuleReference::Parent(ModuleFullPath::from("a")))
    );
    assert_eq!(
        ModuleReference::read(&ModuleFullPath::from("a.b.c"), "super"),
        Some(ModuleReference::Parent(ModuleFullPath::from("a.b")))
    );
    assert_eq!(
        ModuleReference::read(&child, "a"),
        Some(ModuleReference::Path(ModuleFullPath::from("a")))
    );
    // `super` is the whole spelling only.
    assert_eq!(
        ModuleReference::read(&child, "super.x"),
        Some(ModuleReference::Path(ModuleFullPath::from("super.x")))
    );
    assert_eq!(
        ModuleReference::read(&ModuleFullPath::from("top"), "super.x"),
        Some(ModuleReference::Path(ModuleFullPath::from("super.x")))
    );
    assert_eq!(
        ModuleReference::read(&ModuleFullPath::from("top"), "super"),
        None
    );
}

// spec: spec/08-modules.md §8.3.8, §8.6.6 step 3 — `super` is the parent and
//   is never read through an alias
#[test]
fn the_walk_reads_super_as_the_parent_under_an_alias_named_like_the_parent() {
    let aliases = ModuleAliases::new();
    let referring = ModuleFullPath::from("a.b");
    // `(import [(x a) []])` inside `a.b`: the alias `a` names `x`.
    aliases.insert(
        module_alias_key(&referring, "a"),
        alias_entry("x", Visibility::Private),
    );
    assert_eq!(
        substitute_module_alias(&aliases, &referring, &ModuleFullPath::from("super")),
        Some(ModuleFullPath::from("a"))
    );
    // The written path `a` is subject to the alias: the two are told apart.
    assert_eq!(
        substitute_module_alias(&aliases, &referring, &ModuleFullPath::from("a")),
        Some(ModuleFullPath::from("x"))
    );
    // An alias named `super` does not capture the spelling either.
    aliases.insert(
        module_alias_key(&referring, "super"),
        alias_entry("y", Visibility::Private),
    );
    assert_eq!(
        substitute_module_alias(&aliases, &referring, &ModuleFullPath::from("super")),
        Some(ModuleFullPath::from("a"))
    );
}

// spec: spec/08-modules.md §8.3.8 — `super` in a top-level module names no module
#[test]
fn the_walk_answers_no_module_for_super_in_a_top_level_module() {
    let aliases = ModuleAliases::new();
    let top = ModuleFullPath::from("top");
    assert_eq!(
        substitute_module_alias(&aliases, &top, &ModuleFullPath::from("super")),
        None
    );
    // An alias or a loaded module named `super` does not supply the parent.
    aliases.insert(
        module_alias_key(&top, "super"),
        alias_entry("elsewhere", Visibility::Private),
    );
    assert_eq!(
        substitute_module_alias(&aliases, &top, &ModuleFullPath::from("super")),
        None
    );
    // Any other path keeps the walk's answer.
    assert_eq!(
        substitute_module_alias(&aliases, &top, &ModuleFullPath::from("other.deep")),
        Some(ModuleFullPath::from("other.deep"))
    );
}

fn parent_and_child_tables() -> SymbolTables<(), ()> {
    let tables = SymbolTables::new();
    tables.insert(
        ModuleFullPath::from("a"),
        table("a", vec![("f", declared(Visibility::Public))]),
    );
    tables.insert(ModuleFullPath::from("a.b"), table("a.b", vec![]));
    // A top-level module named `super`, which the spelling must never reach.
    tables.insert(
        ModuleFullPath::from("super"),
        table("super", vec![("f", declared(Visibility::Public))]),
    );
    tables.insert(ModuleFullPath::from("top"), table("top", vec![]));
    tables
}

// spec: spec/08-modules.md §8.6.6 step 3, §8.3.8 — `super/f` addresses the
//   parent's `f`; in a top-level module it is an error and loads nothing
#[test]
fn a_super_qualifier_resolves_in_a_child_and_is_refused_in_a_top_level_module() {
    let tables = parent_and_child_tables();
    let aliases = ModuleAliases::new();

    let child = table("a.b", vec![]);
    let child_view = View::single(&child);
    let child_path = ModuleFullPath::from("a.b");
    let from_child = ResolutionScope::new(&tables, &aliases, &child_view, &child_path, None);
    assert_eq!(
        from_child
            .resolve("super/f", Span::SYNTHETIC)
            .unwrap()
            .canonical,
        FQSymbol {
            module: ModuleFullPath::from("a"),
            symbol: Symbol::from("f"),
        }
    );

    let top = table("top", vec![]);
    let top_view = View::single(&top);
    let top_path = ModuleFullPath::from("top");
    let from_top = ResolutionScope::new(&tables, &aliases, &top_view, &top_path, None);
    let span = Span::new(5, 12);
    match from_top.resolve("super/f", span) {
        Err(ResolveError::NoParentModule {
            from_module,
            name,
            span: reported,
        }) => {
            assert_eq!(from_module, top_path);
            assert_eq!(name, Symbol::from("f"));
            assert_eq!(reported, span);
        }
        other => panic!("expected NoParentModule, got {other:?}"),
    }
    let error = from_top.resolve("super/f", span).unwrap_err();
    assert_eq!(error.span(), span);
    let message = error.message();
    for part in ["super", "top-level module 'top'", "no parent"] {
        assert!(message.contains(part), "{part:?} in {message}");
    }
    assert!(!message.contains("not loaded"), "{message}");
}

// spec: spec/08-modules.md §8.3.8 — a macro head `(super/m …)` in a top-level
//   module is refused at expansion, not answered as not-a-macro
#[test]
fn a_parentless_super_macro_head_is_a_hard_error() {
    let tables = parent_and_child_tables();
    let aliases = ModuleAliases::new();
    let top = table("top", vec![]);
    let top_view = View::single(&top);
    let top_path = ModuleFullPath::from("top");
    let from_top = ResolutionScope::new(&tables, &aliases, &top_view, &top_path, None);
    assert!(matches!(
        from_top.resolve_macro_head("super/f", Span::SYNTHETIC),
        Err(ResolveError::NoParentModule { .. })
    ));

    // Control: in a child the same head reaches the parent's `f`, which is
    // not a macro, so the head may yet prove to be one elsewhere.
    let child = table("a.b", vec![]);
    let child_view = View::single(&child);
    let child_path = ModuleFullPath::from("a.b");
    let from_child = ResolutionScope::new(&tables, &aliases, &child_view, &child_path, None);
    assert_eq!(
        from_child
            .resolve_macro_head("super/f", Span::SYNTHETIC)
            .unwrap(),
        None
    );
}

// spec: spec/01-lexical.md §1.4.9; design/arch/interfaces.md row XN-1 — the
// test accepts what the mint gives and nothing else.
#[test]
fn macro_clause_name_is_recognised_exactly() {
    for (name, index) in [("m", 0), ("when-let", 12), ("->", 3), ("/", 0), ("a b", 1)] {
        let key = macro_clause_name(name, index);
        assert!(is_macro_clause_name(key.as_ref()), "{key}");
    }
    assert_eq!(macro_clause_name("m", 0).as_ref(), "(macro m 0)");
    for other in [
        "__macro_m_clause_0",
        "macro m 0",
        "(macro m 0",
        "macro m 0)",
        "(macro m)",
        "(macro  0)",
        "(macro m 00)",
        "(macro m +1)",
        "(macro m 0) ",
        "(macro m x)",
        "(macros m 0)",
        EXPRESSION_WRAPPER,
        "",
    ] {
        assert!(!is_macro_clause_name(other), "{other:?}");
    }
}

// spec: spec/01-lexical.md §1.4.9 — two macros, or two clauses, never share
// a key.
#[test]
fn macro_clause_names_are_distinct_by_macro_and_index() {
    let keys = [
        macro_clause_name("m", 0),
        macro_clause_name("m", 1),
        macro_clause_name("m", 10),
        macro_clause_name("m1", 0),
        macro_clause_name("n", 0),
    ];
    for (i, a) in keys.iter().enumerate() {
        for b in &keys[i + 1..] {
            assert_ne!(a, b);
        }
    }
}

// spec: spec/01-lexical.md §1.4.9 — neither of the compiler's names is one
// symbol of source: each holds a parenthesis, which ends a symbol.
#[test]
fn the_compilers_names_hold_what_no_source_symbol_holds() {
    for name in [
        EXPRESSION_WRAPPER.to_string(),
        macro_clause_name("m", 0).to_string(),
    ] {
        assert!(name.starts_with('(') && name.ends_with(')'), "{name}");
    }
    assert_ne!(EXPRESSION_WRAPPER, "__expr");
}
