use super::*;
use crate::test_support::{raw_string, raw_vec_new, raw_vec_push};
use cranelisp_intrinsics::handle::{Borrowed, Owned};
use cranelisp_intrinsics::heap_string::read_string_as_str;
use cranelisp_intrinsics::trace::{
    DisplayDescriptor, consume_trace_call, cranelisp_collect_trace_described, cranelisp_trace_begin,
};
use cranelisp_types::{
    CallableArmDraft, CallableOrigin, ConcreteType, DefnVariant, Expr, ModuleFullPath,
    MonoDefnVariant, MonoExpr, Realization, Scheme, Span, Symbol, SymbolTable, TemplateBody,
    TemplateKind, Type, Visibility,
};
use dashmap::DashMap;
use std::collections::{BTreeSet, HashMap};

// ── Descriptor-bake round-trip against the intrinsics walker ──────────────
//
// These build descriptor blobs with the SAME `DescriptorBlob` primitives the
// production bakers (`bake_descriptor` / `bake_vec` / `bake_adt`) use, then
// render them through the intrinsics' described collect. A pass proves the
// arena encoding backend emits is read correctly by the formatter — the
// cross-crate ABI is in agreement (FIXME 0254 + 0255).

/// Render `value` by the blob's descriptor at `root`: a form taken with the
/// public begin entry, wrapping no slot, and closed by the described collect,
/// whose root result is the rendering.
fn fmt(value: i64, blob: &DescriptorBlob, root: usize) -> String {
    let descriptor = std::ptr::NonNull::new(blob.buf[root..].as_ptr() as *mut DisplayDescriptor)
        .expect("a blob record");
    let form = cranelisp_trace_begin();
    // SAFETY: `value` is a live value of the descriptor's type, held by the
    // caller across the call.
    let node =
        cranelisp_collect_trace_described(form, unsafe { Borrowed::from_abi(&value) }, descriptor);
    let rendered = node_result(node.raw_for_read());
    consume_trace_call(node);
    rendered
}

#[test]
fn bake_int_descriptor_round_trips() {
    let mut b = DescriptorBlob::new();
    let d = b.reserve_desc();
    b.set_kind(d, DescriptorKind::Int);
    assert_eq!(fmt(42, &b, d), "42");
    assert_eq!(fmt(-7, &b, d), "-7");
}

#[test]
fn bake_bool_float_string_descriptors_round_trip() {
    let mut b = DescriptorBlob::new();
    let bd = b.reserve_desc();
    b.set_kind(bd, DescriptorKind::Bool);
    let fd = b.reserve_desc();
    b.set_kind(fd, DescriptorKind::Float);
    let sd = b.reserve_desc();
    b.set_kind(sd, DescriptorKind::String);
    assert_eq!(fmt(1, &b, bd), "true");
    assert_eq!(fmt(0, &b, bd), "false");
    assert_eq!(fmt(1.0_f64.to_bits() as i64, &b, fd), "1.0");
    let heap = raw_string("hi");
    assert_eq!(fmt(heap, &b, sd), "\"hi\"");
}

#[test]
fn bake_vec_of_int_descriptor_round_trips() {
    // Mirror `bake_vec`: root(Vec) with child0_off → child(Int).
    let mut b = DescriptorBlob::new();
    let root = b.reserve_desc();
    b.set_kind(root, DescriptorKind::Vec);
    let child = b.reserve_desc();
    b.set_kind(child, DescriptorKind::Int);
    b.set_self_rel(root + OFF_CHILD0, child);

    let v = [10, 20, 30].into_iter().fold(raw_vec_new(3), raw_vec_push);
    assert_eq!(fmt(v, &b, root), "[10 20 30]");
}

/// Build an `(Option a)` instantiated at `Int` blob by hand, mirroring the
/// exact record/ctor-table layout `bake_adt` emits, then round-trip
/// `(Some 42)` + `None` through the walker. Exercises the polymorphic-field
/// concrete-substitution outcome (Int field descriptor baked from `a := Int`)
/// and the nested data path.
#[test]
fn bake_polymorphic_adt_concrete_substitution_round_trips() {
    let mut b = DescriptorBlob::new();
    let root = b.reserve_desc();
    b.set_kind(root, DescriptorKind::Adt);
    // Some's single field, substituted a := Int.
    let int_field = b.reserve_desc();
    b.set_kind(int_field, DescriptorKind::Int);

    let type_name = b.append_str("Option");
    let none_name = b.append_str("None");
    let some_name = b.append_str("Some");
    // fields_off array for Some (1 self-rel i32 → int_field).
    b.align4();
    let some_fields = b.pos();
    b.buf.extend_from_slice(&0i32.to_le_bytes());
    b.set_self_rel(some_fields, int_field);

    // CtorTable [n=2 | single_match=0 | case | 2 entries].
    b.align4();
    let ctab = b.pos();
    b.buf.extend_from_slice(&2i32.to_le_bytes());
    b.buf.extend_from_slice(&0i32.to_le_bytes());
    let case = i32::from(cranelisp_types::SumRepr::TagOrBlock.code());
    b.buf.extend_from_slice(&case.to_le_bytes());
    let entries_at = b.pos();
    b.buf.extend_from_slice(&[0u8; 2 * 16]);
    // None tag=0 n_fields=0.
    b.write_i32(entries_at, 0);
    b.write_i32(entries_at + 4, 0);
    b.set_self_rel(entries_at + 8, none_name);
    b.write_i32(entries_at + 12, 0);
    // Some tag=1 n_fields=1.
    b.write_i32(entries_at + 16, 1);
    b.write_i32(entries_at + 16 + 4, 1);
    b.set_self_rel(entries_at + 16 + 8, some_name);
    b.set_self_rel(entries_at + 16 + 12, some_fields);

    b.set_self_rel(root + OFF_NAME, type_name);
    b.set_self_rel(root + OFF_CTORS, ctab);

    assert_eq!(fmt(0, &b, root), "Option.None");
    let some_val = alloc_adt_for_test(1, &[42]);
    assert_eq!(fmt(some_val, &b, root), "(Option.Some 42)");
}

/// Nested ADT: `(Option (Vec Int))` rendering `(Some [1 2])`. Exercises a
/// field child descriptor that is itself a Vec-of-Int (two levels of nesting
/// through the self-relative offsets).
#[test]
fn bake_nested_adt_round_trips() {
    let mut b = DescriptorBlob::new();
    let root = b.reserve_desc();
    b.set_kind(root, DescriptorKind::Adt);
    // Some's field is (Vec Int): Vec root + Int child.
    let vec_field = b.reserve_desc();
    b.set_kind(vec_field, DescriptorKind::Vec);
    let int_child = b.reserve_desc();
    b.set_kind(int_child, DescriptorKind::Int);
    b.set_self_rel(vec_field + OFF_CHILD0, int_child);

    let type_name = b.append_str("Option");
    let some_name = b.append_str("Some");
    b.align4();
    let some_fields = b.pos();
    b.buf.extend_from_slice(&0i32.to_le_bytes());
    b.set_self_rel(some_fields, vec_field);

    b.align4();
    let ctab = b.pos();
    b.buf.extend_from_slice(&1i32.to_le_bytes()); // n_ctors
    b.buf.extend_from_slice(&0i32.to_le_bytes()); // single_match
    let case = i32::from(cranelisp_types::SumRepr::Blocks.code());
    b.buf.extend_from_slice(&case.to_le_bytes());
    let entries_at = b.pos();
    b.buf.extend_from_slice(&[0u8; 16]);
    b.write_i32(entries_at, 1); // tag (Some)
    b.write_i32(entries_at + 4, 1); // n_fields
    b.set_self_rel(entries_at + 8, some_name);
    b.set_self_rel(entries_at + 12, some_fields);
    b.set_self_rel(root + OFF_NAME, type_name);
    b.set_self_rel(root + OFF_CTORS, ctab);

    let v = [1, 2].into_iter().fold(raw_vec_new(2), raw_vec_push);
    let some_val = alloc_adt_for_test(1, &[v]);
    assert_eq!(fmt(some_val, &b, root), "(Option.Some [1 2])");
}

#[test]
fn bake_recursion_depth_guard_terminates() {
    // A blob deeper than MAX_DESCRIPTOR_DEPTH degrades to TypeVar — verify
    // the TypeVar kind renders as a bare value (the degrade target). This is
    // the terminating behaviour for recursive/cyclic ADTs.
    let mut b = DescriptorBlob::new();
    let d = b.reserve_desc();
    b.set_kind(d, DescriptorKind::TypeVar);
    assert_eq!(fmt(123, &b, d), "123");
}

// Allocate a heap ADT cell `[hdr | tag | field0..]` using the runtime
// allocator, matching the base-pointer convention the walker reads.
fn alloc_adt_for_test(tag: i64, fields: &[i64]) -> i64 {
    let payload = (1 + fields.len()) * 8;
    let base = cranelisp_intrinsics::alloc_with_rc(payload) as i64;
    unsafe {
        *((base as *mut u8).add(16) as *mut i64) = tag;
        for (i, &f) in fields.iter().enumerate() {
            *((base as *mut u8).add(24 + i * 8) as *mut i64) = f;
        }
    }
    base
}

// ── Discovery-set tests (S76 §5) ──────────────────────────────────────────

fn fn_scheme(params: Vec<Type>, ret: Type) -> Scheme {
    Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty: Type::Fn(params, Box::new(ret)),
    }
}

/// Insert a Def with a GOT slot + a fake non-zero code pointer.
fn insert_fn(table: &mut SymbolTable<(), ()>, name: &str, scheme: Scheme, fake_ptr: Option<usize>) {
    let symbol = Symbol::from(name);
    let slot = table
        .install_concrete(
            symbol.clone(),
            scheme,
            vec![],
            None,
            0,
            CallableOrigin::Plain,
            Realization::Body {
                view: MonoDefnVariant {
                    name: symbol.clone(),
                    params: vec![],
                    body: MonoExpr::IntLit {
                        value: 0,
                        span: Span::SYNTHETIC,
                        ty: ConcreteType::Int,
                    },
                    span: Span::SYNTHETIC,
                    mode_summary: None,
                },
                code: None,
            },
            None,
            vec![],
            Visibility::Public,
        )
        .expect("install trace-discovery fixture")
        .index();
    if let Some(fake_ptr) = fake_ptr {
        table.got.store_slot(slot, fake_ptr as *const u8);
    }
}

fn modules(names: &[&str]) -> BTreeSet<ModuleFullPath> {
    names
        .iter()
        .map(|name| ModuleFullPath::from(*name))
        .collect()
}

fn traced_keys(traced: &[TracedFnInfo]) -> Vec<&str> {
    traced.iter().map(|t| t.key.as_str()).collect()
}

fn traced_names(traced: &[TracedFnInfo]) -> Vec<&str> {
    traced.iter().map(|t| t.frame_name.as_str()).collect()
}

/// A table holding one function whose slot is published.
fn table_with_fn(module: &str, name: &str, fake_ptr: usize) -> SymbolTable<(), ()> {
    let mut table = SymbolTable::<(), ()>::new(ModuleFullPath::from(module));
    insert_fn(
        &mut table,
        name,
        fn_scheme(vec![Type::Int], Type::Int),
        Some(fake_ptr),
    );
    table
}

// spec: design/backend/trace-codegen.md §1.3 — a form covers the listed
// modules, no other, and groups follow the set's order.
#[test]
fn discovery_covers_the_listed_modules_only() {
    let tables: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    tables.insert(
        ModuleFullPath::from("user"),
        table_with_fn("user", "fact", 0x1000),
    );
    tables.insert(
        ModuleFullPath::from("lib"),
        table_with_fn("lib", "step", 0x1100),
    );
    tables.insert(
        ModuleFullPath::from("other"),
        table_with_fn("other", "unrelated", 0x1200),
    );
    tables.insert(
        ModuleFullPath::from("macros"),
        table_with_fn("macros", "Ctor", 0x1300),
    );

    // The synthetic `primitives` module: entries carry code: None but claim a
    // GOT slot. It is covered because it is listed, not by name.
    let mut prims = SymbolTable::<(), ()>::new(ModuleFullPath::from("primitives"));
    let primitive_slot = prims
        .install_extern(
            Symbol::from("str-concat"),
            fn_scheme(vec![Type::String, Type::String], Type::String),
            vec![],
            None,
            0,
            None,
            Visibility::Public,
        )
        .expect("install primitive discovery fixture")
        .index();
    prims.got.store_slot(primitive_slot, 0x2000 as *const u8);
    tables.insert(ModuleFullPath::from("primitives"), prims);

    let user = ModuleFullPath::from("user");
    let traced = discover_traced_fns_from_tables(
        &tables,
        &user,
        &modules(&["lib", "primitives", "user"]),
        Span::SYNTHETIC,
    )
    .expect("every covered module has a table");
    assert_eq!(
        traced_names(&traced),
        vec!["lib/step", "primitives/str-concat", "user/fact"],
        "the listed modules, in the set's order"
    );
    let prim = traced
        .iter()
        .find(|t| t.key == "primitives/str-concat")
        .unwrap();
    assert_eq!(prim.arity, 2);
    assert_eq!(prim.param_types, vec![Type::String, Type::String]);
    assert_eq!(prim.result_type, Type::String);
    assert_eq!(prim.module_path, ModuleFullPath::from("primitives"));
    assert_eq!(prim.got_slot, prims_slot_of_str_concat(&tables));
}

/// Install an instance of `template_module/g` at `Int`; returns its key.
fn insert_instance_of(table: &mut SymbolTable<(), ()>, template_module: &str) -> Symbol {
    insert_instance_of_at(table, template_module, ConcreteType::Int)
}

/// Install an instance of `template_module/g : (Fn [a] a)` at `arg`; returns
/// its key.
fn insert_instance_of_at(
    table: &mut SymbolTable<(), ()>,
    template_module: &str,
    arg: ConcreteType,
) -> Symbol {
    use cranelisp_types::{CallableTarget, FQSymbol, InstanceLink};
    let arg_ty = arg.to_type();
    let link = InstanceLink::from_type_args(
        CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from(template_module),
            symbol: Symbol::from("g"),
        }),
        vec![arg],
    );
    let template_scheme = Scheme {
        type_vars: vec![0],
        constraints: HashMap::new(),
        ty: Type::Fn(vec![Type::Var(0)], Box::new(Type::Var(0))),
    };
    let key = link
        .instance_key(&template_scheme)
        .expect("instance key of the fixture template");
    let (installed, _) = table
        .install_instance(
            link,
            fn_scheme(vec![arg_ty.clone()], arg_ty),
            vec![Symbol::from("x")],
            None,
            0,
            CallableOrigin::Plain,
            Realization::Body {
                view: MonoDefnVariant {
                    name: key,
                    params: vec![Symbol::from("x")],
                    body: MonoExpr::IntLit {
                        value: 0,
                        span: Span::SYNTHETIC,
                        ty: ConcreteType::Int,
                    },
                    span: Span::SYNTHETIC,
                    mode_summary: None,
                },
                code: None,
            },
            None,
            vec![],
        )
        .expect("install instance fixture");
    installed
}

// spec: design/backend/trace-codegen.md §1.3 — the set is the whole covered
// set: a listed `module_path` is read whole, and an unlisted one contributes
// none of its ordinary claims; the backend adds no module.
#[test]
fn discovery_reads_module_path_whole_only_when_listed() {
    let tables: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    tables.insert(
        ModuleFullPath::from("user"),
        table_with_fn("user", "fact", 0x1000),
    );
    tables.insert(
        ModuleFullPath::from("lib"),
        table_with_fn("lib", "step", 0x1100),
    );
    let user = ModuleFullPath::from("user");

    let unlisted =
        discover_traced_fns_from_tables(&tables, &user, &modules(&["lib"]), Span::SYNTHETIC)
            .expect("every covered module has a table");
    assert_eq!(
        traced_names(&unlisted),
        vec!["lib/step"],
        "an unlisted module_path's ordinary claim is not selected"
    );

    let listed = discover_traced_fns_from_tables(
        &tables,
        &user,
        &modules(&["lib", "user"]),
        Span::SYNTHETIC,
    )
    .expect("every covered module has a table");
    assert_eq!(traced_names(&listed), vec!["lib/step", "user/fact"]);
}

// spec: design/backend/trace-codegen.md §1.3; design/arch/tracing.md §5.1 —
// with `module_path` unlisted, its group holds only the instances whose
// template module is listed.
#[test]
fn discovery_selects_instances_of_covered_templates_from_module_path() {
    let tables: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    tables.insert(
        ModuleFullPath::from("lib"),
        table_with_fn("lib", "step", 0x1100),
    );
    let mut user = table_with_fn("user", "fact", 0x1000);
    let covered_instance = insert_instance_of(&mut user, "lib");
    let uncovered_instance = insert_instance_of(&mut user, "other");
    tables.insert(ModuleFullPath::from("user"), user);

    let traced = discover_traced_fns_from_tables(
        &tables,
        &ModuleFullPath::from("user"),
        &modules(&["lib"]),
        Span::SYNTHETIC,
    )
    .expect("every covered module has a table");
    let covered = format!("user/{covered_instance}");
    assert_eq!(
        traced_keys(&traced),
        vec!["lib/step", covered.as_str()],
        "only the instance of a listed template module is selected from module_path \
         (not user/fact, not user/{uncovered_instance})"
    );
}

// spec: spec/04-expressions.md §4.12.4 (the `name` row);
// design/backend/trace-codegen.md §1.4 — an instance's frame is named by its
// template's qualified name; an authored entry keeps its own; instances keep
// their table-key order.
#[test]
fn discovery_names_an_instance_frame_by_its_template() {
    let tables: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    let mut user = table_with_fn("user", "fact", 0x1000);
    let at_string = insert_instance_of_at(&mut user, "m", ConcreteType::String);
    let at_int = insert_instance_of_at(&mut user, "m", ConcreteType::Int);
    tables.insert(ModuleFullPath::from("user"), user);

    let traced = discover_traced_fns_from_tables(
        &tables,
        &ModuleFullPath::from("user"),
        &modules(&["user"]),
        Span::SYNTHETIC,
    )
    .expect("the form's module has a table");

    let mut keys = [
        (at_int.to_string(), Type::Int),
        (at_string.to_string(), Type::String),
    ];
    keys.sort_by(|a, b| a.0.cmp(&b.0));
    assert!(
        keys[1].0.as_str() < "fact",
        "fixture: both instance keys order before the authored entry: {keys:?}"
    );
    assert_eq!(
        traced_names(&traced),
        vec!["m/g", "m/g", "user/fact"],
        "instances take the template's name; the authored entry keeps its own"
    );
    let instance_params: Vec<&Type> = traced[..2].iter().map(|t| &t.param_types[0]).collect();
    assert_eq!(
        instance_params,
        vec![&keys[0].1, &keys[1].1],
        "the two instances keep their table-key order"
    );
}

// spec: design/backend/trace-codegen.md §1.3 — within a group, entries are
// ordered by name, so the trace form's CLIF does not follow hash iteration.
#[test]
fn discovery_orders_each_group_by_name() {
    let tables: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    for module in ["lib", "user"] {
        let mut table = SymbolTable::<(), ()>::new(ModuleFullPath::from(module));
        for (i, name) in (0..32).rev().map(|i| (i, format!("f{i:02}"))) {
            insert_fn(
                &mut table,
                &name,
                fn_scheme(vec![Type::Int], Type::Int),
                Some(0x1000 + i),
            );
        }
        tables.insert(ModuleFullPath::from(module), table);
    }

    let traced = discover_traced_fns_from_tables(
        &tables,
        &ModuleFullPath::from("user"),
        &modules(&["lib", "user"]),
        Span::SYNTHETIC,
    )
    .expect("every covered module has a table");
    let expected: Vec<String> = ["lib", "user"]
        .iter()
        .flat_map(|module| (0..32).map(move |i| format!("{module}/f{i:02}")))
        .collect();
    assert_eq!(
        traced_names(&traced),
        expected.iter().map(String::as_str).collect::<Vec<_>>(),
        "groups in the set's order, entries within a group by name"
    );
}

// spec: design/backend/trace-codegen.md §1.3 — a covered module with no table
// is a located codegen error, not a skip.
#[test]
fn discovery_refuses_a_covered_module_with_no_table() {
    let tables: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    tables.insert(
        ModuleFullPath::from("user"),
        table_with_fn("user", "fact", 0x1000),
    );
    let form = Span::new(40, 52);

    let refused = discover_traced_fns_from_tables(
        &tables,
        &ModuleFullPath::from("user"),
        &modules(&["absent"]),
        form,
    );
    match refused {
        Err(CranelispError::CodegenError { message, location }) => {
            assert!(message.contains("absent"), "names the module: {message}");
            assert_eq!(location.span, form, "located at the trace form");
        }
        other => panic!("a listed module with no table is refused, got {other:?}"),
    }

    let own_missing = discover_traced_fns_from_tables(
        &tables,
        &ModuleFullPath::from("gone"),
        &BTreeSet::new(),
        form,
    );
    assert!(
        matches!(own_missing, Err(CranelispError::CodegenError { .. })),
        "module_path's group needs its table even when unlisted: {own_missing:?}"
    );
}

/// Read back the GOT slot the discovery should have recorded for the
/// primitive `str-concat` (the discovery records `got_slot`, not the raw
/// code pointer, since the wrapper reaches the original via a runtime
/// GOT-slot load — FIXME 0275).
fn prims_slot_of_str_concat(tables: &DashMap<ModuleFullPath, SymbolTable<(), ()>>) -> usize {
    let g = tables.get(&ModuleFullPath::from("primitives")).unwrap();
    match g.get("str-concat") {
        Some(entry) => entry
            .callable_got_slot()
            .expect("str-concat must be a got-slotted Def"),
        _ => panic!("str-concat must be a got-slotted Def"),
    }
}

#[test]
fn discovery_skips_constrained_poly_base_and_overloaded() {
    let tables: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    let mut m = SymbolTable::<(), ()>::new(ModuleFullPath::from("user"));

    // Constrained-poly base name (dispatch placeholder) — skipped.
    m.install_template(
        Symbol::from("add"),
        fn_scheme(vec![Type::Var(0), Type::Var(0)], Type::Var(0)),
        vec![],
        None,
        0,
        CallableOrigin::Plain,
        TemplateBody::Ast(template_variant()),
        TemplateKind::Constrained,
        vec![],
        Visibility::Public,
    )
    .expect("install constrained template fixture");
    // A template overload arm is a dispatch source, not a codegen body.
    m.install_overloaded(
        Symbol::from("show"),
        None,
        0,
        vec![CallableArmDraft::template(
            Scheme {
                type_vars: vec![0],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![Type::Var(0)], Box::new(Type::Var(0))),
            },
            vec![Symbol::from("x")],
            TemplateBody::Ast(template_variant()),
            TemplateKind::Parametric,
            vec![],
        )],
        Visibility::Public,
    )
    .expect("install overload fixture");
    // A real mono fn — kept.
    insert_fn(
        &mut m,
        "double",
        fn_scheme(vec![Type::Int], Type::Int),
        Some(0x3200),
    );
    tables.insert(ModuleFullPath::from("user"), m);

    let traced = discover_traced_fns_from_tables(
        &tables,
        &ModuleFullPath::from("user"),
        &modules(&["user"]),
        Span::SYNTHETIC,
    )
    .expect("the form's module has a table");
    let names = traced_names(&traced);
    assert!(names.contains(&"user/double"), "mono fn kept: {names:?}");
    assert!(
        !names.contains(&"user/add"),
        "constrained-poly base skipped: {names:?}"
    );
    assert!(
        !names.contains(&"user/show"),
        "overloaded base skipped: {names:?}"
    );
}

// spec: design/backend/trace-codegen.md §1.1 — selection reads slot claims,
// not slot contents: a claimed slot still empty at codegen is selected; a
// non-function scheme is not. (Slotless entries: the row above.)
#[test]
fn discovery_selects_claimed_slots_whatever_they_hold() {
    let tables: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    let mut m = SymbolTable::<(), ()>::new(ModuleFullPath::from("user"));
    insert_fn(
        &mut m,
        "uncompiled",
        fn_scheme(vec![Type::Int], Type::Int),
        None,
    );
    insert_fn(
        &mut m,
        "published",
        fn_scheme(vec![Type::Int], Type::Int),
        Some(0x4100),
    );
    insert_fn(
        &mut m,
        "konst",
        Scheme {
            type_vars: vec![],
            constraints: HashMap::new(),
            ty: Type::Int,
        },
        Some(0x4000),
    );
    tables.insert(ModuleFullPath::from("user"), m);

    let traced = discover_traced_fns_from_tables(
        &tables,
        &ModuleFullPath::from("user"),
        &modules(&["user"]),
        Span::SYNTHETIC,
    )
    .expect("the form's module has a table");
    let names = traced_names(&traced);
    assert!(
        names.contains(&"user/uncompiled"),
        "a claimed but empty slot is selected: {names:?}"
    );
    assert!(
        names.contains(&"user/published"),
        "a claimed, published slot is selected: {names:?}"
    );
    assert!(
        !names.contains(&"user/konst"),
        "non-Fn scheme skipped: {names:?}"
    );
}

// A minimal ConstrainedFn for the skip test. We only need the variant
// discriminator (`constrained_fn: Some(_)`), so any well-formed value works.
fn template_variant() -> DefnVariant {
    DefnVariant {
        params: vec![],
        body: Expr::IntLit {
            value: 0,
            span: Span::SYNTHETIC,
            inferred_type: None,
        },
        span: Span::SYNTHETIC,
    }
}

// ── Descriptor-bake memoization guard (FIXME 0340 timing fix) ─────────────
//
// The dominant `(trace …)` codegen cost was the EXPONENTIAL re-bake of a
// recursive / DAG-shaped ADT descriptor: `bake_descriptor` re-walked the
// whole type at every level up to `MAX_DESCRIPTOR_DEPTH`, so a recursive
// type (the `IntList = Nil | (Cons Int IntList)` shape below, exactly the
// recursion class of the `Sexp`/`SList` types every macro-clause wrapper
// carries) produced a blob whose size grew exponentially in depth — ~1.3s
// per wrapper × ~170 discovered fns ≈ 30s+ per trace form. The `BakeMemo`
// (cycle-break + DAG-share) collapses it to LINEAR in distinct types.
//
// This is a count-based guard at the bake seam: the recursive type is baked
// ONCE (its self-reference degrades to one `TypeVar` back-edge), so the blob
// stays small and bounded. Pre-fix the same input produced a blob orders of
// magnitude larger (and the bake did not terminate in reasonable time).

/// Build a recursive ADT `IntList = Nil | (Cons :Int :IntList)` into a
/// `<(), ()>` symbol table so `lookup_type_def` / `constructor_metas` can
/// resolve it. Returns the tables + the `IntList` ADT `Type`.
fn recursive_intlist_tables() -> (DashMap<ModuleFullPath, SymbolTable<(), ()>>, Type) {
    use cranelisp_types::{FQTypeName, TypeDefInfo, TypeName};

    let module = ModuleFullPath::from("user");
    let intlist_fqtn = FQTypeName {
        module: module.clone(),
        name: TypeName::from("IntList"),
    };
    let intlist_ty = Type::ADT(intlist_fqtn.clone(), vec![]);

    let mut st = SymbolTable::<(), ()>::new(module.clone());

    // The TypeDef entry (sum type: type name distinct from both ctors).
    crate::test_support::install_type_fixture(
        &mut st,
        Symbol::from("IntList"),
        TypeDefInfo {
            name: intlist_fqtn.clone(),
            type_params: vec![],
            constructors: vec![Symbol::from("Nil"), Symbol::from("Cons")],
        },
    );

    // Nil — nullary ctor (tag 0, no fields).
    crate::test_support::install_ctor_fixture(
        &mut st,
        Symbol::from("Nil"),
        fn_scheme(vec![], intlist_ty.clone()),
        vec![],
        intlist_fqtn.clone(),
        0,
        0,
        None,
        None,
        None,
    );

    // Cons — data ctor (tag 1): fields [Int, IntList] — the SECOND field is
    // the recursive self-reference that drove the exponential blow-up.
    crate::test_support::install_ctor_fixture(
        &mut st,
        Symbol::from("Cons"),
        fn_scheme(vec![Type::Int, intlist_ty.clone()], intlist_ty.clone()),
        vec![Symbol::from("head"), Symbol::from("tail")],
        intlist_fqtn,
        1,
        2,
        None,
        None,
        None,
    );

    let tables = DashMap::new();
    tables.insert(module, st);
    (tables, intlist_ty)
}

// spec: design/arch/dotted-ctor-canonical-keys.md §10.3 (BU-1, loud-miss) —
// pattern position resolves a ctor by its STORAGE `FQSymbol` through
// `CompileContext::ctor_meta_at`: a DIRECT keyed read (deterministic, no name
// resolution, no global fallback). A key that resolves to a real ctor `Def`
// yields its `(FQTypeName, CtorMeta)`; a key that resolves to NO `Def` yields
// `None` — the precondition on which `compile_constructor_pattern` raises the
// hard `CodegenError` ("keying drift") instead of silently mis-tagging (P18).
#[test]
fn ctor_meta_at_keyed_read_hits_real_def_and_misses_are_loud() {
    let (tables, _ty) = recursive_intlist_tables();
    let module = ModuleFullPath::from("user");
    let mut jit = crate::jit::Jit::new_with_symbols(&[]).unwrap();
    let iid = crate::jit::declare_intrinsics_generic(jit.jit_module()).unwrap();
    let ctx = crate::compiler::CompileContext {
        unit_slots: &std::collections::HashMap::new(),
        symbol_tables: &tables,
        trace_modules: &std::collections::BTreeSet::new(),
        current_module: module.clone(),
        alloc_func_id: iid.alloc,
        dealloc_func_id: iid.dealloc.unwrap(),
        alloc_string_func_id: iid.alloc_string,
        vec_new_func_id: iid.vec_new,
        poll_leaf: iid.poll_leaf,
    };

    // HIT: the storage key of the data ctor resolves to its `Def` — 2 fields,
    // tag 1, owned by `IntList`. The deterministic answer, no iteration order.
    let cons_fq = cranelisp_types::FQSymbol {
        module: module.clone(),
        symbol: Symbol::from("Cons"),
    };
    let (fqtn, meta) = ctx
        .ctor_meta_at(&cons_fq)
        .expect("Cons is fully declared")
        .expect("Cons storage key hits its Def");
    assert_eq!(fqtn.name.as_ref(), "IntList");
    assert_eq!(meta.tag, 1);
    assert_eq!(meta.fields.len(), 2);

    // MISS (loud-miss precondition): a key that no `Def` lives under yields
    // `None`. In `compile_constructor_pattern` a `Some(resolved_ctor)` landing
    // here is keying drift → hard `CodegenError`, never a silent mis-tag.
    let ghost = cranelisp_types::FQSymbol {
        module,
        symbol: Symbol::from("IntList.Ghost"),
    };
    assert!(
        matches!(ctx.ctor_meta_at(&ghost), Ok(None)),
        "a storage key with no Def is a None (the §10.3 hard-error precondition)"
    );
}

/// Run `body` against a real (throwaway) `FnCompiler` over a JIT module whose
/// context reads `tables` as module `user`.
fn with_bake_compiler<R>(
    tables: &DashMap<ModuleFullPath, SymbolTable<(), ()>>,
    body: impl FnOnce(&mut crate::compiler::FnCompiler<'_, crate::jit::FarCallModule, (), ()>) -> R,
) -> R {
    use cranelift::codegen::ir::{Function, UserFuncName};
    use cranelift::prelude::*;

    let mut jit = crate::jit::Jit::new_with_symbols(&[]).unwrap();
    let intrinsic_ids = crate::jit::declare_intrinsics_generic(jit.jit_module()).unwrap();

    let ctx = crate::compiler::CompileContext {
        unit_slots: &std::collections::HashMap::new(),
        symbol_tables: tables,
        trace_modules: &std::collections::BTreeSet::new(),
        current_module: ModuleFullPath::from("user"),
        alloc_func_id: intrinsic_ids.alloc,
        dealloc_func_id: intrinsic_ids.dealloc.unwrap(),
        alloc_string_func_id: intrinsic_ids.alloc_string,
        vec_new_func_id: intrinsic_ids.vec_new,
        poll_leaf: intrinsic_ids.poll_leaf,
    };

    let mut sig = jit.jit_module().make_signature();
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
    let mut func = Function::with_name_signature(UserFuncName::user(0, 0), sig);
    let mut fctx = FunctionBuilderContext::new();
    let builder = FunctionBuilder::new(&mut func, &mut fctx);

    let mut glue = crate::test_support::probe_glue_registry(
        cranelisp_types::ModuleFullPath::from("user"),
        &intrinsic_ids,
    );
    let mut compiler = crate::compiler::FnCompiler::inner(
        builder,
        jit.far_call_module(),
        ctx,
        crate::compiler::census::Frame::for_test(),
        Span::SYNTHETIC,
        &mut glue,
        1,
        crate::compiler::ownership_plan::OwnershipPlan::default(),
    );
    body(&mut compiler)
}

/// Drive `bake_descriptor_blob` for a `TracedFnInfo` whose param/result is
/// the recursive `IntList` ADT, returning the emitted blob's byte length and
/// descriptor record count.
fn bake_recursive_intlist_blob_size() -> (usize, usize) {
    let (tables, intlist_ty) = recursive_intlist_tables();
    let module_path = ModuleFullPath::from("user");
    with_bake_compiler(&tables, |compiler| {
        let tf = TracedFnInfo {
            key: "user/sum".to_string(),
            frame_name: "user/sum".to_string(),
            module_path,
            got_slot: 0,
            arity: 1,
            param_types: vec![intlist_ty.clone()],
            result_type: intlist_ty,
        };

        // Bake via the production path; then re-bake the same type set into a
        // standalone blob to count records (the production blob is consumed by
        // define_data, so re-run bake_descriptor for the count).
        let _set = compiler
            .bake_descriptor_blob(&tf, cranelisp_types::Span::SYNTHETIC)
            .expect("bake_descriptor_blob");

        // Re-bake into a standalone DescriptorBlob to measure size + record count.
        let mut blob = DescriptorBlob::new();
        let mut memo = BakeMemo::new();
        let p = compiler
            .bake_descriptor(
                &mut blob,
                &mut memo,
                &tf.param_types[0],
                0,
                cranelisp_types::Span::SYNTHETIC,
            )
            .expect("bake param");
        let _r = compiler
            .bake_descriptor(
                &mut blob,
                &mut memo,
                &tf.result_type,
                0,
                cranelisp_types::Span::SYNTHETIC,
            )
            .expect("bake result");
        // `done` records one entry per distinct ADT baked (Int/Bool/etc are not
        // memoized — only compound ADT/Vec types are). For IntList the distinct
        // ADT set is {IntList} ⇒ exactly one done-entry, and the param + result
        // (both IntList) SHARE it (DAG).
        assert_eq!(
            memo.done.len(),
            1,
            "exactly one distinct ADT baked (IntList)"
        );
        assert_eq!(
            p, _r,
            "param and result are the same type ⇒ DAG-shared (same blob offset)"
        );
        (blob.buf.len(), memo.done.len())
    })
}

// spec: design/backend/trace-codegen.md §3 — the baker turns a type whose
//       arguments do not pair with its constructors' declared parameters into
//       a keying error located at the trace form, not a mis-typed descriptor.
#[test]
fn bake_refuses_an_instantiation_whose_arguments_do_not_pair() {
    let (tables, _) = recursive_intlist_tables();
    let fqtn = cranelisp_types::FQTypeName {
        module: ModuleFullPath::from("user"),
        name: cranelisp_types::TypeName::from("IntList"),
    };
    // `IntList` declares no parameter; one argument is an arity mismatch.
    let mis_instantiated = Type::ADT(fqtn, vec![Type::Int]);
    let span = cranelisp_types::Span::new(7, 19);
    let err = with_bake_compiler(&tables, |compiler| {
        let mut blob = DescriptorBlob::new();
        let mut memo = BakeMemo::new();
        compiler
            .bake_descriptor(&mut blob, &mut memo, &mis_instantiated, 0, span)
            .expect_err("an unpairable instantiation is refused")
    });
    let CranelispError::CodegenError { message, location } = err else {
        panic!("expected a codegen error, got {err:?}");
    };
    assert!(
        message.contains("keying drift") && message.contains("user/IntList.Nil"),
        "names the constructor and the keying class: {message}"
    );
    assert_eq!(
        format!("{location:?}"),
        format!("{:?}", ErrorLocation::from_span(span)),
        "located at the trace form"
    );
}

#[test]
fn recursive_adt_descriptor_bake_is_bounded_not_exponential() {
    // The recursive IntList descriptor blob must be SMALL — the recursion
    // terminates at the self-reference back-edge (one TypeVar), not after 16
    // exponential levels. A pre-fix bake produced a blob of many KB (and ran
    // for ~1s); the memoized bake is a few hundred bytes.
    let (blob_len, distinct) = bake_recursive_intlist_blob_size();
    assert_eq!(distinct, 1, "IntList baked once (linear in distinct types)");
    assert!(
        blob_len < 1024,
        "recursive-ADT descriptor blob must stay bounded (memoized cycle-break); \
         got {blob_len} bytes — a non-memoized exponential re-bake would be far larger"
    );
}

// spec: design/backend/trace-codegen.md §2 rule 1 (M-1038, backend row) — a
// spark site inside a trace form emits the ordinary create-gate: the call to
// `cranelisp_spark_budget_try_reserve`, which declines at run time while the
// thread records. The trace takes its GOT-swap path (one published callable).
#[test]
fn trace_form_spark_site_emits_the_create_gate() {
    use cranelisp_types::{Defn, Expr};
    let probe = Symbol::from("trace_spark_probe");
    let call = |at: u32| Expr::Apply {
        callee: Box::new(Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: probe.clone(),
            span: Span::new(at, at + 1),
            resolved_call: None,
            inferred_type: Some(Box::new(Type::Int)),
        }),
        args: vec![],
        span: Span::new(at, at + 1),
        resolved_call: None,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let body = Expr::Trace {
        body: Box::new(Expr::Let {
            bindings: vec![(Symbol::from("a"), call(1)), (Symbol::from("b"), call(3))],
            body: Box::new(Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: Some(Box::new(Type::Int)),
            }),
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(Type::Int)),
        }),
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let defn = Defn {
        name: probe.clone(),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body,
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    };
    let user = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(user.clone());
    crate::test_support::insert_user_fn_stub(&mut table, "trace_spark_probe", 0);
    insert_fn(
        &mut table,
        "published",
        fn_scheme(vec![Type::Int], Type::Int),
        Some(0x4100),
    );
    let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
    tables.insert(user.clone(), table);
    let targets = crate::test_support::call_carriers(defn.body(), &user, &["trace_spark_probe"]);
    let mut jit = crate::jit::Jit::new_with_symbols(&[]).expect("JIT construction");
    let clif =
        crate::test_support::probe_defn_clif(&defn, &[], &targets, &tables, user, jit.jit_module());
    let reserve = match jit
        .jit_module()
        .get_name("cranelisp_spark_budget_try_reserve")
    {
        Some(cranelift_module::FuncOrDataId::Func(id)) => id,
        other => panic!("the create-gate's reserve is not declared ({other:?})\n{clif}"),
    };
    let reserve_ref = crate::test_support::clif_func_ref(&clif, reserve);
    assert!(
        clif.contains(&format!("call {reserve_ref}(")),
        "the trace body's spark site calls the create-gate\n{clif}"
    );
    let swap = match jit.jit_module().get_name("cranelisp_trace_swap_got") {
        Some(cranelift_module::FuncOrDataId::Func(id)) => id,
        other => panic!("the trace's GOT swap is not declared ({other:?})\n{clif}"),
    };
    let swap_ref = crate::test_support::clif_func_ref(&clif, swap);
    assert!(
        clif.contains(&format!("call {swap_ref}(")),
        "the trace takes its swap path\n{clif}"
    );
}

/// The rendered CLIF of each function in a joined CLIF text, in order.
fn split_functions(clif_ir: &str) -> Vec<String> {
    let mut functions: Vec<String> = Vec::new();
    for line in clif_ir.lines() {
        if line.starts_with("function ") {
            functions.push(String::new());
        }
        if let Some(current) = functions.last_mut() {
            current.push_str(line);
            current.push('\n');
        }
    }
    functions
}

// spec: design/backend/trace-codegen.md §1.3; design/arch/tracing.md §5.1.1 —
// the covered set travels with each target: two targets of one batch whose
// bodies each hold a form, with different sets, swap different GOTs.
#[test]
fn two_targets_with_two_sets_in_one_batch_swap_different_modules() {
    use cranelisp_types::Defn;
    let traced = |name: &str| Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Trace {
                body: Box::new(Expr::IntLit {
                    value: 0,
                    span: Span::SYNTHETIC,
                    inferred_type: Some(Box::new(Type::Int)),
                }),
                span: Span::SYNTHETIC,
                inferred_type: Some(Box::new(Type::Int)),
            },
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    };
    let user = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(user.clone());
    for name in ["first", "second"] {
        crate::test_support::install_def_entry_with_targets(
            &mut table,
            traced(name),
            &HashMap::new(),
        );
    }
    let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
    tables.insert(user.clone(), table);
    // lib traces one function and other three, so each target's traced set is
    // visible as its count of wrapper addresses.
    for (module, names) in [("lib", &["step"][..]), ("other", &["u0", "u1", "u2"][..])] {
        let mut table = SymbolTable::new(ModuleFullPath::from(module));
        for name in names {
            insert_fn(
                &mut table,
                name,
                fn_scheme(vec![Type::Int], Type::Int),
                Some(0x1100),
            );
        }
        tables.insert(ModuleFullPath::from(module), table);
    }

    let first = crate::test_support::binding_target(&user, &Symbol::from("first"));
    let second = crate::test_support::binding_target(&user, &Symbol::from("second"));
    let covers_lib = modules(&["lib"]);
    let covers_other = modules(&["other"]);
    let mut jit = crate::jit::Jit::new(&tables).expect("JIT construction");
    let artifacts = crate::compile_to_module(
        user,
        &[
            crate::CodegenTarget::new(&first, &covers_lib),
            crate::CodegenTarget::new(&second, &covers_other),
        ],
        &tables,
        jit.jit_module(),
        true,
    )
    .expect("both targets compile");

    let swap = entry_id(&mut jit, "cranelisp_trace_swap_got");
    let wrappers = |clif: &str| {
        let calls = calls_to(clif, swap);
        assert_eq!(calls.len(), 1, "one group per target\n{clif}");
        let n = definition_of(clif, &call_args(&calls[0].1)[2]);
        n.strip_prefix("iconst.i64 ")
            .and_then(|v| v.parse::<usize>().ok())
            .unwrap_or_else(|| panic!("the swap's count is a constant: {n}\n{clif}"))
    };
    let clif = crate::test_support::joined_clif(&artifacts, &[first.clone(), second.clone()]);
    let functions = split_functions(&clif);
    assert_eq!(functions.len(), 2, "{clif}");
    assert_eq!(
        wrappers(&functions[0]),
        1,
        "the first target traces lib's one function\n{}",
        functions[0]
    );
    assert_eq!(
        wrappers(&functions[1]),
        3,
        "the second target traces other's three functions\n{}",
        functions[1]
    );
}

// ── The root's result (trace-codegen.md §4, row B17) ──────────────────────

fn int_lit(value: i64) -> Expr {
    Expr::IntLit {
        value,
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

fn defn(name: &str, params: &[&str], body: Expr) -> cranelisp_types::Defn {
    cranelisp_types::Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: params.iter().map(|p| (Symbol::from(*p), None)).collect(),
            body,
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    }
}

/// `(ident 42)`, a call to `user/ident`.
fn ident_42() -> Expr {
    Expr::Apply {
        callee: Box::new(Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: Symbol::from("ident"),
            span: Span::new(1, 6),
            resolved_call: None,
            inferred_type: Some(Box::new(Type::Fn(vec![Type::Int], Box::new(Type::Int)))),
        }),
        args: vec![int_lit(42)],
        span: Span::new(0, 10),
        resolved_call: None,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

fn named_type() -> cranelisp_types::FQTypeName {
    cranelisp_types::FQTypeName::new(
        ModuleFullPath::from("user"),
        cranelisp_types::TypeName::from("Named"),
    )
}

/// `(MkNamed "hi")`: a value of `(deftype Named (MkNamed [:String s]))`,
/// whose cell owns a `String`.
fn named_hi() -> Expr {
    Expr::ConstrADT {
        type_name: named_type(),
        tag: 0,
        fields: vec![Expr::StringLit {
            value: "hi".to_string(),
            span: Span::new(20, 24),
            inferred_type: Some(Box::new(Type::String)),
        }],
        span: Span::new(12, 25),
        inferred_type: Some(Box::new(Type::ADT(named_type(), vec![]))),
    }
}

/// A unit in `user` holding `(defn ident [x] x)`, the type `Named` and
/// `(defn probe [] (trace body))`, compiled through `compile_to_module` with
/// the form covering `covers`. Returns the JIT, the probe's CLIF and the
/// tables, which must outlive the JIT's code.
fn compile_trace_probe(
    body: Expr,
    covers: &[&str],
) -> (
    crate::jit::Jit,
    String,
    DashMap<ModuleFullPath, SymbolTable>,
) {
    let tables = trace_unit_tables(&[(defn("probe", &[], trace_of(body)), None)]);
    let mut jit = crate::jit::Jit::new(&tables).expect("JIT construction");
    let artifacts = compile_trace_unit(&tables, &["probe"], covers, jit.jit_module());
    let begin = entry_id(&mut jit, "cranelisp_trace_begin");
    let user = ModuleFullPath::from("user");
    let unit: Vec<_> = ["ident", "probe"]
        .map(|name| crate::test_support::binding_target(&user, &Symbol::from(name)))
        .into();
    let clif = crate::test_support::joined_clif(&artifacts, &unit);
    let probe_clif = split_functions(&clif)
        .into_iter()
        .find(|f| !calls_to(f, begin).is_empty())
        .unwrap_or_else(|| panic!("no function begins a form\n{clif}"));
    (jit, probe_clif, tables)
}

/// `(trace body)`.
fn trace_of(body: Expr) -> Expr {
    Expr::Trace {
        body: Box::new(body),
        span: Span::new(0, 30),
        inferred_type: Some(Box::new(Type::Int)),
    }
}

/// The names `trace_unit_tables` carries calls to.
const UNIT_CALLEES: [&str; 4] = ["ident", "f", "s2", "probe"];

/// The tables of a unit in `user` holding `(defn ident [x] x)`, the type
/// `Named` and `defns`, each typed by its function type or else all-`Int`,
/// whose calls to [`UNIT_CALLEES`] go through their slots, beside a
/// `primitives` table declaring `Trace`.
fn trace_unit_tables(
    defns: &[(cranelisp_types::Defn, Option<Type>)],
) -> DashMap<ModuleFullPath, SymbolTable> {
    use crate::test_support::{
        call_carriers, install_ctor_fixture, install_def_entry, install_def_entry_with_targets,
        install_type_fixture, install_typed_def_entry_with_targets,
    };
    let user = ModuleFullPath::from("user");
    let ident = defn(
        "ident",
        &["x"],
        Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: Symbol::from("x"),
            span: Span::SYNTHETIC,
            resolved_call: None,
            inferred_type: Some(Box::new(Type::Int)),
        },
    );

    let mut table = SymbolTable::new(user.clone());
    install_type_fixture(
        &mut table,
        Symbol::from("Named"),
        cranelisp_types::TypeDefInfo {
            name: named_type(),
            type_params: vec![],
            constructors: vec![Symbol::from("MkNamed")],
        },
    );
    install_ctor_fixture(
        &mut table,
        Symbol::from("MkNamed"),
        fn_scheme(vec![Type::String], Type::ADT(named_type(), vec![])),
        vec![Symbol::from("s")],
        named_type(),
        0,
        1,
        None,
        None,
        None,
    );
    install_def_entry(&mut table, ident);
    for (d, ty) in defns {
        let carriers = call_carriers(&d.variants[0].body, &user, &UNIT_CALLEES);
        match ty {
            Some(ty) => {
                let scheme = Scheme {
                    type_vars: vec![],
                    constraints: HashMap::new(),
                    ty: ty.clone(),
                };
                install_typed_def_entry_with_targets(&mut table, d.clone(), scheme, &carriers);
            }
            None => {
                install_def_entry_with_targets(&mut table, d.clone(), &carriers);
            }
        }
    }
    let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
    tables.insert(user, table);
    tables.insert(ModuleFullPath::from("primitives"), trace_type_table());
    tables
}

/// Compile `ident` and the defns `names` of `trace_unit_tables`' unit into
/// `module`, each form covering `covers`.
fn compile_trace_unit<M: Module + crate::CodeFinalizer>(
    tables: &DashMap<ModuleFullPath, SymbolTable>,
    names: &[&str],
    covers: &[&str],
    module: &mut M,
) -> crate::CompilationArtifacts {
    let user = ModuleFullPath::from("user");
    let targets: Vec<_> = std::iter::once("ident")
        .chain(names.iter().copied())
        .map(|name| crate::test_support::binding_target(&user, &Symbol::from(name)))
        .collect();
    let covered = modules(covers);
    let targets: Vec<_> = targets
        .iter()
        .map(|t| crate::CodegenTarget::new(t, &covered))
        .collect();
    crate::compile_to_module(user, &targets, tables, module, true).expect("the trace unit compiles")
}

/// The catalog declaration of the trace entry `name`.
fn entry_id(jit: &mut crate::jit::Jit, name: &str) -> cranelift_module::FuncId {
    match jit.jit_module().get_name(name) {
        Some(cranelift_module::FuncOrDataId::Func(id)) => id,
        other => panic!("{name} is not declared ({other:?})"),
    }
}

/// The value the form's begin call defines.
fn form_value(clif: &str, jit: &mut crate::jit::Jit) -> String {
    let begin = entry_id(jit, "cranelisp_trace_begin");
    let calls = calls_to(clif, begin);
    assert_eq!(calls.len(), 1, "one begin per form\n{clif}");
    calls[0]
        .1
        .split_once(" = ")
        .map(|(lhs, _)| lhs.to_string())
        .unwrap_or_else(|| panic!("begin defines the form: {}\n{clif}", calls[0].1))
}

/// The trimmed lines of `clif` that call `id`, with their line indices.
fn calls_to(clif: &str, id: cranelift_module::FuncId) -> Vec<(usize, String)> {
    let refs = crate::test_support::clif_func_refs(clif, id);
    clif.lines()
        .map(str::trim)
        .enumerate()
        .filter(|(_, line)| refs.iter().any(|r| line.contains(&format!("call {r}("))))
        .map(|(i, line)| (i, line.to_string()))
        .collect()
}

/// The argument values of a `call fnN(a, b, ...)` line.
fn call_args(line: &str) -> Vec<String> {
    let inner = line
        .split_once('(')
        .and_then(|(_, rest)| rest.rsplit_once(')'))
        .map(|(args, _)| args)
        .unwrap_or_else(|| panic!("not a call: {line}"));
    inner
        .split(',')
        .map(|a| a.trim().to_string())
        .filter(|a| !a.is_empty())
        .collect()
}

/// The right-hand side defining `value` in `clif`.
fn definition_of<'c>(clif: &'c str, value: &str) -> &'c str {
    clif.lines()
        .map(str::trim)
        .find_map(|line| line.strip_prefix(&format!("{value} = ")))
        .unwrap_or_else(|| panic!("{value} is not defined\n{clif}"))
}

/// Assert that `collect`'s single call passes the form and `expected_value`,
/// and no descriptor: the scalar collect. Return the call's line index.
fn assert_scalar_collect_passes(
    clif: &str,
    collect: cranelift_module::FuncId,
    form: &str,
    expected_value: &str,
) -> usize {
    let calls = calls_to(clif, collect);
    assert_eq!(calls.len(), 1, "one collect call\n{clif}");
    let (at, line) = &calls[0];
    assert_eq!(
        call_args(line),
        [form, expected_value],
        "the collect takes the form and the body's value: {line}\n{clif}"
    );
    *at
}

/// Assert that `collect`'s single call passes the form, `expected_value` and
/// a descriptor data symbol's address plus an offset; return the call's line
/// index.
fn assert_described_collect_passes(
    clif: &str,
    collect: cranelift_module::FuncId,
    form: &str,
    expected_value: &str,
) -> usize {
    let calls = calls_to(clif, collect);
    assert_eq!(calls.len(), 1, "one collect call\n{clif}");
    let (at, line) = &calls[0];
    let args = call_args(line);
    assert_eq!(
        args.len(),
        3,
        "the described collect has three arguments: {line}\n{clif}"
    );
    assert_eq!(args[0], form, "the first is the form\n{clif}");
    assert_eq!(
        args[1], expected_value,
        "the second is the body's value\n{clif}"
    );
    let descriptor = definition_of(clif, &args[2]);
    let base = descriptor
        .strip_prefix("iadd_imm ")
        .and_then(|rest| rest.split(',').next())
        .unwrap_or_else(|| panic!("the descriptor is a base plus an offset: {descriptor}\n{clif}"));
    let gv = definition_of(clif, base)
        .strip_prefix("global_value.i64 ")
        .unwrap_or_else(|| panic!("the base is a global value\n{clif}"));
    let symbol = definition_of(clif, gv);
    assert!(
        symbol.starts_with("symbol "),
        "the global value is a data symbol: {symbol}\n{clif}"
    );
    *at
}

// spec: design/backend/trace-codegen.md §4.1, §4.5 row 1, §5.1 — the swap
// path passes the form and the body's value to the collect call, after the
// last restore.
#[test]
fn trace_root_swap_path_passes_the_form_and_the_value() {
    let (mut jit, clif, _tables) = compile_trace_probe(ident_42(), &["user"]);
    let collect = entry_id(&mut jit, "cranelisp_collect_trace_int");
    let form = form_value(&clif, &mut jit);
    let body_value = clif
        .lines()
        .map(str::trim)
        .find_map(|line| {
            let (lhs, rhs) = line.split_once(" = ")?;
            rhs.starts_with("call_indirect").then_some(lhs)
        })
        .unwrap_or_else(|| panic!("the body calls ident through its slot\n{clif}"));
    let at = assert_scalar_collect_passes(&clif, collect, &form, body_value);
    let restore = entry_id(&mut jit, "cranelisp_trace_restore_got");
    let last_restore = calls_to(&clif, restore)
        .last()
        .map(|(i, _)| *i)
        .unwrap_or_else(|| panic!("the swap path restores\n{clif}"));
    assert!(
        last_restore < at,
        "the collect call follows the last restore\n{clif}"
    );
}

// spec: design/backend/trace-codegen.md §4.1, §5.1, §5.7 row 2 — a form
// whose covered set selects nothing emits begin and the collect, no swap and
// no restore, and the collect is given the form.
#[test]
fn trace_root_no_swap_path_is_the_same_tail() {
    let (mut jit, clif, _tables) = compile_trace_probe(int_lit(42), &[]);
    let collect = entry_id(&mut jit, "cranelisp_collect_trace_int");
    let form = form_value(&clif, &mut jit);
    for absent in ["cranelisp_trace_swap_got", "cranelisp_trace_restore_got"] {
        if let Some(cranelift_module::FuncOrDataId::Func(id)) = jit.jit_module().get_name(absent) {
            assert!(
                calls_to(&clif, id).is_empty(),
                "no call to {absent}\n{clif}"
            );
        }
    }
    let value = clif
        .lines()
        .map(str::trim)
        .find_map(|line| {
            let (lhs, rhs) = line.split_once(" = ")?;
            (rhs == "iconst.i64 42").then_some(lhs)
        })
        .unwrap_or_else(|| panic!("the body's 42\n{clif}"));
    assert_scalar_collect_passes(&clif, collect, &form, value);
}

// spec: design/backend/trace-codegen.md §4.3, §4.5 row 3 — a heap-typed
// body's value is released by its drop glue after the collect call, and
// nothing decrements it before.
#[test]
fn trace_root_release_follows_the_collect_call() {
    let (mut jit, clif, _tables) = compile_trace_probe(named_hi(), &["user"]);
    let collect = entry_id(&mut jit, "cranelisp_collect_trace_described");
    let form = form_value(&clif, &mut jit);
    let calls = calls_to(&clif, collect);
    assert_eq!(calls.len(), 1, "one collect call\n{clif}");
    let (at, line) = &calls[0];
    let args = call_args(line);
    let value = &args[1];
    assert_described_collect_passes(&clif, collect, &form, value);
    let lines: Vec<&str> = clif.lines().map(str::trim).collect();
    let uses = |line: &str| {
        line.split(|c: char| !c.is_alphanumeric())
            .any(|w| w == value)
    };
    let decrement = |line: &str| {
        line.contains("atomic_rmw") || line.contains(" call ") || line.starts_with("call ")
    };
    for before in &lines[..*at] {
        assert!(
            !(uses(before) && decrement(before) && !before.contains(&format!("{value} = "))),
            "nothing releases the value before the collect call: {before}\n{clif}"
        );
    }
    assert!(
        lines[at + 1..]
            .iter()
            .any(|after| after.contains("call ") && uses(after)),
        "the value's release follows the collect call\n{clif}"
    );
}

/// Run the probe and return the root node it produced.
fn run_probe(jit: &mut crate::jit::Jit) -> i64 {
    let ptr = jit
        .get_ptr_by_name(&Symbol::from("probe"), 0)
        .expect("the probe is finalized");
    let probe: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
    probe()
}

/// Field `index` of the heap ADT at `node`.
fn adt_field(node: i64, index: usize) -> i64 {
    let at = node as usize + cranelisp_intrinsics::alloc::HeapAdt::field_offset(index) as usize;
    unsafe { *(at as *const i64) }
}

/// `(TraceCall name params result children nanos)`: the result string.
fn node_result(node: i64) -> String {
    let result = adt_field(node, 2);
    // SAFETY: a TraceCall's result field is a String the node holds.
    unsafe { read_string_as_str(Borrowed::from_abi(&result)) }.to_string()
}

/// `(TraceCall name params result children nanos)`: the name string.
fn node_name(node: i64) -> String {
    let name = adt_field(node, 0);
    // SAFETY: a TraceCall's name field is a String the node holds.
    unsafe { read_string_as_str(Borrowed::from_abi(&name)) }.to_string()
}

// spec: spec/04-expressions.md §4.12.2; design/backend/trace-codegen.md §4.5
// row 4 — the root's result is the display of the body's value. Control: the
// child frame of `(trace (ident 42))` reads `42`.
#[test]
fn trace_root_result_is_the_value_display() {
    let (mut jit, _clif, _tables) = compile_trace_probe(int_lit(42), &["user"]);
    let root = run_probe(&mut jit);
    assert_eq!(node_result(root), "42", "an Int body");
    consume_trace_call(unsafe { Owned::from_abi(root) });

    let string_body = Expr::StringLit {
        value: "hi".to_string(),
        span: Span::new(1, 5),
        inferred_type: Some(Box::new(Type::String)),
    };
    let (mut jit, _clif, _tables) = compile_trace_probe(string_body, &["user"]);
    let root = run_probe(&mut jit);
    assert_eq!(node_result(root), "\"hi\"", "a String body");
    consume_trace_call(unsafe { Owned::from_abi(root) });

    let (mut jit, _clif, _tables) = compile_trace_probe(ident_42(), &["user"]);
    let root = run_probe(&mut jit);
    let children = adt_field(root, 3);
    let child = adt_field(children, 0);
    assert_eq!(node_result(child), "42", "control: the child frame");
    assert_eq!(node_result(root), "42", "the root over a call");
    consume_trace_call(unsafe { Owned::from_abi(root) });
}

// spec: design/backend/trace-codegen.md §4.3, §4.5 row 5 — the body's value
// is released by its type's drop glue: a cell owning a String balances the
// allocator once the node is consumed.
#[test]
fn trace_root_release_balances_an_owning_value() {
    let (mut jit, _clif, _tables) = compile_trace_probe(named_hi(), &["user"]);
    let allocs = cranelisp_intrinsics::alloc_count();
    let deallocs = cranelisp_intrinsics::dealloc_count();
    let root = run_probe(&mut jit);
    consume_trace_call(unsafe { Owned::from_abi(root) });
    assert_eq!(
        cranelisp_intrinsics::alloc_count() - allocs,
        cranelisp_intrinsics::dealloc_count() - deallocs,
        "every allocation of the form is released"
    );
}

// ── The S126 sequence (trace-codegen.md §5) ───────────────────────────────

fn trace_type() -> cranelisp_types::FQTypeName {
    cranelisp_types::FQTypeName::new(
        ModuleFullPath::from("primitives"),
        cranelisp_types::TypeName::from("Trace"),
    )
}

/// A `primitives` table declaring `Trace` with its one constructor, so a
/// `Trace`-typed value has a descriptor and drop glue. The `params` and
/// `children` lists are declared `Int`: an unrecorded root's lists are both
/// the empty list, a bare tag that renders as its word and owns no heap.
fn trace_type_table() -> SymbolTable {
    use crate::test_support::{install_ctor_fixture, install_type_fixture};
    let mut table = SymbolTable::new(ModuleFullPath::from("primitives"));
    install_type_fixture(
        &mut table,
        Symbol::from("Trace"),
        cranelisp_types::TypeDefInfo {
            name: trace_type(),
            type_params: vec![],
            constructors: vec![Symbol::from("TraceCall")],
        },
    );
    let fields = vec![Type::String, Type::Int, Type::String, Type::Int, Type::Int];
    install_ctor_fixture(
        &mut table,
        Symbol::from("TraceCall"),
        fn_scheme(fields, Type::ADT(trace_type(), vec![])),
        ["tname", "tparams", "tresult", "tchildren", "tnanos"]
            .into_iter()
            .map(Symbol::from)
            .collect(),
        trace_type(),
        0,
        5,
        None,
        None,
        None,
    );
    table
}

// spec: design/backend/trace-codegen.md §5.1, §5.7 row 1 — begin is the
// form's first call, before any load, and its result is an argument of every
// swap and of the collect.
#[test]
fn begin_is_first_and_every_swap_and_the_collect_take_the_form() {
    let (mut jit, clif, _tables) = compile_trace_probe(ident_42(), &["user"]);
    let form = form_value(&clif, &mut jit);
    let lines: Vec<&str> = clif.lines().map(str::trim).collect();
    let begin = entry_id(&mut jit, "cranelisp_trace_begin");
    let (begin_at, _) = calls_to(&clif, begin)[0].clone();
    let first_call = lines
        .iter()
        .position(|l| l.contains("call "))
        .expect("the form calls");
    assert_eq!(first_call, begin_at, "begin is the first call\n{clif}");
    let first_load = lines
        .iter()
        .position(|l| l.contains("load.i64"))
        .expect("the body loads ident's slot");
    assert!(begin_at < first_load, "begin precedes every load\n{clif}");
    let swap = entry_id(&mut jit, "cranelisp_trace_swap_got");
    let swaps = calls_to(&clif, swap);
    assert!(!swaps.is_empty(), "the covered form swaps\n{clif}");
    for (_, line) in &swaps {
        assert_eq!(call_args(line)[0], form, "the swap takes the form: {line}");
    }
    let collect = entry_id(&mut jit, "cranelisp_collect_trace_int");
    assert_eq!(call_args(&calls_to(&clif, collect)[0].1)[0], form);
}

/// One traced function `lib/f` over `params` to `result`.
fn traced_fn(params: Vec<Type>, result: Type) -> TracedFnInfo {
    TracedFnInfo {
        key: "lib/f".to_string(),
        frame_name: "lib/f".to_string(),
        module_path: ModuleFullPath::from("lib"),
        got_slot: 0,
        arity: params.len(),
        param_types: params,
        result_type: result,
    }
}

/// The rendered CLIF of `tf`'s wrapper, and the declared ids of `names`.
fn wrapper_clif(tf: &TracedFnInfo, names: &[&str]) -> (String, Vec<cranelift_module::FuncId>) {
    let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
    tables.insert(
        ModuleFullPath::from("user"),
        SymbolTable::new(ModuleFullPath::from("user")),
    );
    with_bake_compiler(&tables, |compiler| {
        let sig = compiler.trace_wrapper_signature(tf);
        let id = compiler.module.declare_anonymous_function(&sig).unwrap();
        let originals = compiler
            .emit_zero_data(8, 8, true, "trace originals", Span::SYNTHETIC)
            .unwrap();
        let func = compiler
            .trace_wrapper_body(tf, id, originals, 0, Span::SYNTHETIC)
            .expect("the wrapper builds");
        let ids = names
            .iter()
            .map(|name| match compiler.module.get_name(name) {
                Some(cranelift_module::FuncOrDataId::Func(id)) => id,
                other => panic!("{name} is not declared ({other:?})"),
            })
            .collect();
        (func.display().to_string(), ids)
    })
}

// spec: design/backend/trace-codegen.md §5.2, §5.3, §5.7 row 3 — the static
// type selects each parameter's entry, in order; a `Float` argument is its
// bits and a `Bool` argument a comparison; the exit is the result's entry,
// after the original call.
#[test]
fn a_wrapper_selects_each_entry_by_static_type() {
    let tf = traced_fn(
        vec![Type::Int, Type::Float, Type::Bool, Type::String],
        Type::Int,
    );
    let names = [
        "cranelisp_trace_enter",
        "cranelisp_trace_param_int",
        "cranelisp_trace_param_float",
        "cranelisp_trace_param_bool",
        "cranelisp_trace_param_described",
        "cranelisp_trace_exit_int",
    ];
    let (clif, ids) = wrapper_clif(&tf, &names);
    let at: Vec<usize> = ids
        .iter()
        .zip(names)
        .map(|(&id, name)| {
            let calls = calls_to(&clif, id);
            assert_eq!(calls.len(), 1, "one call to {name}\n{clif}");
            calls[0].0
        })
        .collect();
    assert!(
        at.windows(2).all(|w| w[0] < w[1]),
        "enter, the parameters in order, then exit\n{clif}"
    );
    let original = clif
        .lines()
        .map(str::trim)
        .position(|l| l.contains("call_indirect"))
        .expect("the original call");
    assert!(
        at[4] < original && original < at[5],
        "parameters, original, exit\n{clif}"
    );
    let arg = |i: usize| call_args(&calls_to(&clif, ids[i])[0].1);
    assert_eq!(arg(1), ["v0"], "the Int word itself");
    assert!(
        definition_of(&clif, &arg(2)[0]).starts_with("bitcast.f64 v1"),
        "{clif}"
    );
    assert!(
        definition_of(&clif, &arg(3)[0]).starts_with("icmp_imm ne v2, 0"),
        "{clif}"
    );
    assert!(!clif.contains("ireduce"), "never a truncation\n{clif}");
    let described = arg(4);
    assert_eq!(described[0], "v3", "the String word, borrowed");
    assert!(
        definition_of(&clif, &described[1]).starts_with("iadd_imm"),
        "its descriptor\n{clif}"
    );
}

// spec: design/backend/trace-codegen.md §5.3, §5.7 row 3 (NEGATIVE) — a
// wrapper whose values are all scalars bakes no descriptor and passes none:
// its only data references are its name and the originals buffer.
#[test]
fn an_all_scalar_wrapper_bakes_no_descriptor_neg() {
    let (scalar, _) = wrapper_clif(&traced_fn(vec![Type::Int, Type::Bool], Type::Float), &[]);
    assert_eq!(scalar.matches("global_value.i64").count(), 2, "{scalar}");
    let (described, _) = wrapper_clif(&traced_fn(vec![Type::Int], Type::String), &[]);
    assert_eq!(
        described.matches("global_value.i64").count(),
        3,
        "control\n{described}"
    );
}

/// The kind of the descriptor baked for `ty`.
fn baked_kind(tables: &DashMap<ModuleFullPath, SymbolTable>, ty: &Type) -> i32 {
    with_bake_compiler(tables, |compiler| {
        let mut blob = DescriptorBlob::new();
        let mut memo = BakeMemo::new();
        let root = compiler
            .bake_descriptor(&mut blob, &mut memo, ty, 0, Span::SYNTHETIC)
            .expect("bake");
        i32::from_le_bytes(
            blob.buf[root + OFF_KIND..root + OFF_KIND + 4]
                .try_into()
                .unwrap(),
        )
    })
}

// spec: design/backend/trace-codegen.md §5.5, §5.7 row 4 — an `IO` value
// bakes the `Io` marker; an ADT keeps `Adt` (control).
#[test]
fn an_io_value_bakes_the_io_marker() {
    let (tables, intlist) = recursive_intlist_tables();
    let io = Type::ADT(
        cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("primitives"),
            cranelisp_types::TypeName::from("IO"),
        ),
        vec![Type::Int],
    );
    assert_eq!(baked_kind(&tables, &io), DescriptorKind::Io as i32);
    assert_eq!(baked_kind(&tables, &intlist), DescriptorKind::Adt as i32);
}

// spec: design/backend/trace-codegen.md §5.1, §5.7 row 5 — the root's result
// reaches the runtime through the collect its type selects: a `Bool` body's
// collect takes a comparison and renders `true`.
#[test]
fn a_bool_body_takes_the_bool_collect() {
    let body = Expr::BoolLit {
        value: true,
        span: Span::new(1, 5),
        inferred_type: Some(Box::new(Type::Bool)),
    };
    let (mut jit, clif, _tables) = compile_trace_probe(body, &["user"]);
    let collect = entry_id(&mut jit, "cranelisp_collect_trace_bool");
    let args = call_args(&calls_to(&clif, collect)[0].1);
    assert!(
        definition_of(&clif, &args[1]).starts_with("icmp_imm ne"),
        "{clif}"
    );
    let root = run_probe(&mut jit);
    assert_eq!(node_result(root), "true");
    consume_trace_call(unsafe { Owned::from_abi(root) });
}

// spec: design/backend/trace-codegen.md §5.7 row 6; design/arch/tracing.md §6
// — `(trace (trace (ident 42)))`: the outer form records and its child is
// the inner form's call; the inner form's own root is unrecorded.
#[test]
fn a_nested_form_is_unrecorded_inside_a_recording_one() {
    let inner = Expr::Trace {
        body: Box::new(ident_42()),
        span: Span::new(40, 60),
        inferred_type: Some(Box::new(Type::ADT(trace_type(), vec![]))),
    };
    let (mut jit, _clif, _tables) = compile_trace_probe(inner, &["user"]);
    let root = run_probe(&mut jit);
    assert_eq!(node_name(root), "::trace::", "the outer form records");
    let child = adt_field(adt_field(root, 3), 0);
    assert_eq!(
        node_name(child),
        "user/ident",
        "the inner form's call is recorded"
    );
    assert_eq!(node_result(child), "42");
    assert!(
        node_result(root).contains("\"::untraced::\""),
        "the outer result displays the inner, unrecorded root: {}",
        node_result(root)
    );
    consume_trace_call(unsafe { Owned::from_abi(root) });
}

// ── Row TR-3: the swap owns the site's buffers (trace-codegen.md §5.1) ──────

fn trace_ty() -> Type {
    Type::ADT(trace_type(), vec![])
}

fn var(name: &str, ty: Type) -> Expr {
    Expr::Var {
        scope: cranelisp_types::ReferenceScope::Enclosing,
        name: Symbol::from(name),
        span: Span::SYNTHETIC,
        resolved_call: None,
        inferred_type: Some(Box::new(ty)),
    }
}

/// A call of `callee`, of function type `callee_ty`, at `span`; a primitive
/// carries its `BuiltinFn` resolution.
fn call(callee: &str, callee_ty: Type, args: Vec<Expr>, span: Span) -> Expr {
    let Type::Fn(_, result) = &callee_ty else {
        panic!("a callee has a function type")
    };
    let builtin = !UNIT_CALLEES.contains(&callee);
    Expr::Apply {
        inferred_type: Some(result.clone()),
        callee: Box::new(Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: Symbol::from(callee),
            span: Span::new(span.start + 1, span.start + 2),
            resolved_call: None,
            inferred_type: Some(Box::new(callee_ty)),
        }),
        args,
        span,
        resolved_call: builtin.then(|| {
            Box::new(cranelisp_types::ResolvedCall::BuiltinFn {
                name: Symbol::from(callee),
            })
        }),
    }
}

/// `(defn f [n] (trace (if (= n 0) 42 (let [ignored (f (- n 1))] 42))))`,
/// typed `(Fn [Int] Trace)` (§5.1's example).
fn reentering_f() -> (cranelisp_types::Defn, Option<Type>) {
    let f_ty = Type::Fn(vec![Type::Int], Box::new(trace_ty()));
    let int2 = |result: Type| Type::Fn(vec![Type::Int, Type::Int], Box::new(result));
    let cond = call(
        "eq-i64",
        int2(Type::Bool),
        vec![var("n", Type::Int), int_lit(0)],
        Span::new(100, 110),
    );
    let pred = call(
        "sub-i64",
        int2(Type::Int),
        vec![var("n", Type::Int), int_lit(1)],
        Span::new(120, 130),
    );
    let recur = call("f", f_ty.clone(), vec![pred], Span::new(140, 150));
    let body = Expr::If {
        cond: Box::new(cond),
        then_branch: Box::new(int_lit(42)),
        else_branch: Box::new(Expr::Let {
            bindings: vec![(Symbol::from("ignored"), recur)],
            body: Box::new(int_lit(42)),
            span: Span::new(135, 160),
            inferred_type: Some(Box::new(Type::Int)),
        }),
        span: Span::new(90, 170),
        inferred_type: Some(Box::new(Type::Int)),
    };
    let form = Expr::Trace {
        body: Box::new(body),
        span: Span::new(80, 180),
        inferred_type: Some(Box::new(trace_ty())),
    };
    (defn("f", &["n"], form), Some(f_ty))
}

/// Whether a list word is the empty list, held as its tag.
fn is_nil(list: i64) -> bool {
    matches!(
        cranelisp_types::SLIST_REPR.classify(list as u64),
        cranelisp_types::SumWord::Tag(_)
    )
}

/// The one child of a `TraceCall`.
fn only_child(node: i64) -> i64 {
    let children = adt_field(node, 3);
    assert!(!is_nil(children), "{} has a child", node_name(node));
    assert!(
        is_nil(adt_field(children, 1)),
        "{} has one child",
        node_name(node)
    );
    adt_field(children, 0)
}

/// What a child body prints once every assertion has held.
const CHILD_HELD: &str = "TRACE_CHILD_ASSERTIONS_HELD";

/// Run the child body `name` of this module and assert it held: it exits
/// normally after printing [`CHILD_HELD`], rather than faulting.
fn assert_child_holds(name: &str, what: &str) {
    let path = crate::test_child::child_path(module_path!(), name);
    let ending = crate::test_child::run(&path, &[]);
    assert!(
        ending.code == Some(0) && ending.stdout.contains(CHILD_HELD),
        "{what}: the child ended {:?}\nstdout:\n{}\nstderr:\n{}",
        ending.code,
        ending.stdout,
        ending.stderr
    );
}

// Child body of row 7: `f(2)` re-enters its own site while it records.
#[test]
fn child_reenters_one_site_while_it_records() {
    if !crate::test_child::selected("child_reenters_one_site_while_it_records") {
        return;
    }
    let tables = trace_unit_tables(&[reentering_f()]);
    let mut jit = crate::jit::Jit::new(&tables).expect("JIT construction");
    compile_trace_unit(&tables, &["f"], &["user"], jit.jit_module());
    let ptr = jit
        .get_ptr_by_name(&Symbol::from("f"), 1)
        .expect("f is finalized");
    let f: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(ptr) };
    let root = f(2);
    assert_eq!(node_name(root), "::trace::", "f(2)'s form records");
    assert_eq!(node_result(root), "42");
    let f1 = only_child(root);
    assert_eq!(node_name(f1), "user/f", "the root's child is f(1)");
    assert!(
        node_result(f1).contains("::untraced::"),
        "f(1)'s form is unrecorded: {}",
        node_result(f1)
    );
    let f0 = only_child(f1);
    assert_eq!(node_name(f0), "user/f", "beneath it, f(0)");
    assert!(node_result(f0).contains("::untraced::"));
    assert!(is_nil(adt_field(f0, 3)), "f(0) calls nothing");
    consume_trace_call(unsafe { Owned::from_abi(root) });
    println!("{CHILD_HELD}");
}

// spec: spec/04-expressions.md §4.12.5; design/backend/trace-codegen.md §5.1,
// §5.7 row 7 — a site re-entered while it records: `f(2)` returns its tree,
// holding `f(1)` and beneath it `f(0)`, whose own forms are unrecorded. An
// unrecorded form that wrote the site's originals would make the wrapper call
// itself until the stack faulted, so the row runs in a child.
#[test]
fn a_site_reentered_while_it_records_calls_its_body() {
    assert_child_holds(
        "child_reenters_one_site_while_it_records",
        "same-site re-entry",
    );
}

// spec: design/backend/trace-codegen.md §5.1, §5.7 row 8 — a form that does
// not record leaves another site's buffers usable: site S2 entered inside a
// recording at S1, both covering `ident`, then S2 recording alone holds each
// call once, so S2's wrapper did not call S1's.
#[test]
fn an_unrecorded_form_leaves_another_sites_buffers_usable() {
    let s2_ty = Type::Fn(vec![], Box::new(trace_ty()));
    let s2 = defn(
        "s2",
        &[],
        Expr::Trace {
            body: Box::new(ident_42()),
            span: Span::new(200, 230),
            inferred_type: Some(Box::new(trace_ty())),
        },
    );
    let probe = defn(
        "probe",
        &[],
        Expr::Trace {
            body: Box::new(call("s2", s2_ty.clone(), vec![], Span::new(300, 310))),
            span: Span::new(290, 320),
            inferred_type: Some(Box::new(trace_ty())),
        },
    );
    let tables = trace_unit_tables(&[(s2, Some(s2_ty.clone())), (probe, Some(s2_ty))]);
    let mut jit = crate::jit::Jit::new(&tables).expect("JIT construction");
    compile_trace_unit(&tables, &["s2", "probe"], &["user"], jit.jit_module());

    let root = run_probe(&mut jit);
    let s2_frame = only_child(root);
    assert_eq!(node_name(s2_frame), "user/s2", "S1 records the call of s2");
    assert_eq!(node_name(only_child(s2_frame)), "user/ident");
    consume_trace_call(unsafe { Owned::from_abi(root) });

    let ptr = jit
        .get_ptr_by_name(&Symbol::from("s2"), 0)
        .expect("s2 is finalized");
    let s2_alone: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
    let root = s2_alone();
    assert_eq!(node_name(root), "::trace::", "S2 records alone");
    let ident = only_child(root);
    assert_eq!(node_name(ident), "user/ident");
    assert!(
        is_nil(adt_field(ident, 3)),
        "ident's call is recorded once, not through a second wrapper"
    );
    consume_trace_call(unsafe { Owned::from_abi(root) });
}

/// Whether `line` mentions the CLIF entity `token` (`v3`, `gv1`, …).
fn mentions(line: &str, token: &str) -> bool {
    line.split(|c: char| !c.is_alphanumeric())
        .any(|word| word == token)
}

// spec: design/backend/trace-codegen.md §5.1, §5.7 row 9 — the form loads no
// slot and stores nothing: its swap takes the site's `wrappers` and
// `originals` as its fifth and sixth arguments, as global values of two data
// symbols, and refers to `originals` nowhere else.
#[test]
fn a_form_loads_no_slot_and_writes_neither_buffer() {
    let (mut jit, clif, _tables) = compile_trace_probe(int_lit(42), &["user"]);
    let lines: Vec<&str> = clif.lines().map(str::trim).collect();
    for line in &lines {
        assert!(
            !line.starts_with("store") && !line.contains(" = load") && !line.contains("func_addr"),
            "the form emits no store, load or wrapper address: {line}\n{clif}"
        );
    }
    let swap = entry_id(&mut jit, "cranelisp_trace_swap_got");
    let swaps = calls_to(&clif, swap);
    assert_eq!(swaps.len(), 1, "one covered group\n{clif}");
    let args = call_args(&swaps[0].1);
    assert_eq!(args.len(), 6, "the swap takes six words\n{clif}");
    let symbol_of = |value: &str| {
        let gv = definition_of(&clif, value)
            .strip_prefix("global_value.i64 ")
            .unwrap_or_else(|| panic!("{value} is a global value\n{clif}"))
            .to_string();
        assert!(
            definition_of(&clif, &gv).starts_with("symbol "),
            "{gv} is a data symbol\n{clif}"
        );
        gv
    };
    let wrappers = symbol_of(&args[4]);
    let originals = symbol_of(&args[5]);
    assert_ne!(wrappers, originals, "two buffers\n{clif}");
    let uses = |token: &str| lines.iter().filter(|l| mentions(l, token)).count();
    assert_eq!(
        uses(&originals),
        2,
        "originals is declared and materialised once\n{clif}"
    );
    assert_eq!(
        uses(&args[5]),
        2,
        "its address is defined and passed to the swap only\n{clif}"
    );
}

// spec: design/backend/trace-codegen.md §5.1, §5.1.1, §5.7 row 10 — compiled
// to an object, a form's `wrappers` is read-only data with relocations,
// 8-byte aligned, holding one absolute relocation per entry against that
// entry's wrapper; writable data other than the GOT atom, `originals`
// among it, carries no relocation. Once per object format: a relocation
// belongs to the datum that starts nearest below it, since Mach-O records
// no symbol size, and entries are matched by offset, since Mach-O lists a
// section's relocations in descending order.
#[test]
fn wrappers_are_relocated_read_only_data() {
    for triple in ["aarch64-unknown-linux-gnu", "aarch64-apple-darwin"] {
        wrappers_are_relocated_read_only_data_for(triple);
    }
}

fn wrappers_are_relocated_read_only_data_for(triple: &str) {
    use ::object::{Object, ObjectSection, ObjectSymbol, RelocationFlags, SymbolKind};
    let tables = trace_unit_tables(&[(defn("probe", &[], trace_of(int_lit(42))), None)]);
    let isa = crate::cache::object::build_isa_for(triple).expect("isa");
    let builder = cranelift_object::ObjectBuilder::new(
        isa,
        "user",
        cranelift_module::default_libcall_names(),
    )
    .expect("object builder");
    let mut module = cranelift_object::ObjectModule::new(builder);
    compile_trace_unit(&tables, &["probe"], &["user"], &mut module);
    let bytes = module.finish().emit().expect("emit");
    let obj = ::object::File::parse(&*bytes).expect("parse");
    let format = obj.format();

    // Each data symbol's relocations: those at or above its start and below
    // the next data symbol's start in its section.
    let data: Vec<_> = obj
        .symbols()
        .filter(|s| s.kind() == SymbolKind::Data && s.section_index().is_some())
        .collect();
    let owner_of = |index, at: u64| {
        data.iter()
            .filter(|s| s.section_index() == Some(index) && s.address() <= at)
            .max_by_key(|s| s.address())
            .map(|s| s.index())
    };

    let wrappers_sections = [".data.rel.ro", "__const"];
    let mut relocated = Vec::new();
    let mut writable_bare = 0;
    for sym in &data {
        let name = sym.name().unwrap_or("");
        if name.contains("__cranelisp_got_") {
            continue;
        }
        let index = sym.section_index().expect("defined");
        let section = obj.section_by_index(index).expect("section");
        let start = sym.address();
        let mut relocs: HashMap<u64, ::object::Relocation> = HashMap::new();
        for (at, reloc) in section.relocations() {
            let at = section.address() + at;
            if owner_of(index, at) == Some(sym.index()) {
                assert!(
                    relocs.insert(at, reloc).is_none(),
                    "{format:?}: one relocation at {at:#x}"
                );
            }
        }
        let section_name = section.name().unwrap_or("");
        if relocs.is_empty() {
            if section_name == ".data" || section_name == "__data" {
                writable_bare += 1;
            }
            continue;
        }
        assert!(
            wrappers_sections.contains(&section_name),
            "{format:?}: relocated data {name} is in a read-only-with-relocations section, \
             not {section_name}"
        );
        assert_eq!(start % 8, 0, "{format:?}: {name} is 8-byte aligned");
        for i in 0..relocs.len() {
            let reloc = relocs.get(&(start + 8 * i as u64)).unwrap_or_else(|| {
                panic!(
                    "{format:?}: entry {i} of {name} is relocated at its offset; \
                     relocations at {:?}",
                    relocs.keys().collect::<Vec<_>>()
                )
            });
            match reloc.flags() {
                RelocationFlags::Elf { r_type } => {
                    assert_eq!(r_type, 257, "{format:?}: R_AARCH64_ABS64")
                }
                RelocationFlags::MachO {
                    r_type, r_length, ..
                } => assert_eq!((r_type, r_length), (0, 3), "ARM64_RELOC_UNSIGNED"),
                other => panic!("unexpected relocation {other:?}"),
            }
            let ::object::RelocationTarget::Symbol(target) = reloc.target() else {
                panic!("{format:?}: entry {i} targets a symbol");
            };
            let target = obj.symbol_by_index(target).expect("target");
            assert_eq!(
                target.kind(),
                SymbolKind::Text,
                "{format:?}: entry {i} is a function"
            );
            assert!(
                target.name().unwrap_or("").contains(".Lfn"),
                "{format:?}: entry {i} is an anonymous wrapper, not a named body: {:?}",
                target.name()
            );
        }
        relocated.push(name.to_string());
    }
    assert_eq!(
        relocated.len(),
        1,
        "{format:?}: one wrappers buffer: {relocated:?}"
    );
    assert!(writable_bare >= 1, "{format:?}: originals is writable data");
}

// spec: design/backend/trace-codegen.md §5.1, §5.3, §5.7 row 13 — a wrapper
// emits a fence immediately before its load of `originals[i]`, and loads
// nothing before the fence.
#[test]
fn a_wrapper_fences_before_loading_its_original() {
    let (clif, _) = wrapper_clif(&traced_fn(vec![Type::Int], Type::String), &[]);
    let lines: Vec<&str> = clif.lines().map(str::trim).collect();
    let loads: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| l.contains(" = load"))
        .map(|(i, _)| i)
        .collect();
    assert_eq!(loads.len(), 1, "the original is the one load\n{clif}");
    let fence = lines
        .iter()
        .position(|l| *l == "fence")
        .unwrap_or_else(|| panic!("the wrapper fences\n{clif}"));
    assert_eq!(
        fence + 1,
        loads[0],
        "the fence immediately precedes the load\n{clif}"
    );
}

// Child body of row 12: a form restored from its object records.
#[test]
fn child_runs_a_cache_restored_form() {
    if !crate::test_child::selected("child_runs_a_cache_restored_form") {
        return;
    }
    let tables = trace_unit_tables(&[(defn("probe", &[], trace_of(ident_42())), None)]);
    let isa = crate::cache::object::build_isa(true).expect("isa");
    let builder = cranelift_object::ObjectBuilder::new(
        isa,
        "user",
        cranelift_module::default_libcall_names(),
    )
    .expect("object builder");
    let mut module = cranelift_object::ObjectModule::new(builder);
    compile_trace_unit(&tables, &["probe"], &["user"], &mut module);
    let bytes = module.finish().emit().expect("emit");
    let dir = tempfile::tempdir().expect("tempdir");
    let object_path = dir.path().join("user.o");
    std::fs::write(&object_path, &bytes).expect("write the object");

    let user = ModuleFullPath::from("user");
    let (_, table) = tables.remove(&user).expect("the user table");
    let (got_symbol, got) = (table.got_data_symbol(), table.got.clone());
    let ident_slot = table
        .all_symbols()
        .find(|(name, _)| name.as_ref() == "ident")
        .and_then(|(_, entry)| entry.callable_got_slot())
        .expect("ident claims a slot");
    let cached = crate::cache::CachedModule {
        symbol_table: table,
        meta_path: dir.path().join("user.meta.json"),
        object_path,
        has_object: true,
    };
    let mut linker = crate::cache::linker::Linker::new().expect("linker");
    for entry in cranelisp_intrinsics::intrinsics_table() {
        linker.register_symbol(entry.name, entry.ptr);
    }
    linker.register_symbol(got_symbol.as_ref(), got.base_ptr());
    let addrs = crate::cache::load_cached_object(&mut linker, &cached).expect("the form restores");
    let target = |name: &str| crate::test_support::binding_target(&user, &Symbol::from(name));
    got.store_slot(ident_slot, addrs[&target("ident")]);
    let probe: extern "C" fn() -> i64 = unsafe { std::mem::transmute(addrs[&target("probe")]) };
    let root = probe();
    assert_eq!(node_name(root), "::trace::");
    assert_eq!(node_result(root), "42", "the body's value");
    let child = only_child(root);
    assert_eq!(node_name(child), "user/ident", "the callee's frame");
    assert_eq!(node_result(child), "42");
    consume_trace_call(unsafe { Owned::from_abi(root) });
    println!("{CHILD_HELD}");
}

// spec: design/backend/trace-codegen.md §5.1.1, §5.7 row 12 — a form compiled
// to an object and restored through `load_cached_object` records its callee's
// frame and returns the body's value. Unrelocated, its `wrappers` would read
// zero and the swap would install null, so the row runs in a child.
#[test]
fn a_cache_restored_form_records() {
    assert_child_holds("child_runs_a_cache_restored_form", "cache-restored form");
}

// ── The case word in a baked constructor table (sum-representation §8) ────

/// `user/Wide` with the constructors `ctors`, each `(name, tag, field count)`
/// with `Int` fields.
fn wide_tables(ctors: &[(&str, usize, usize)]) -> DashMap<ModuleFullPath, SymbolTable<(), ()>> {
    let module = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(module.clone());
    crate::test_support::install_adt_fixture(
        &mut table,
        &module,
        "Wide",
        &[],
        ctors
            .iter()
            .map(|&(name, tag, fields)| (name, tag, vec![Type::Int; fields], vec![]))
            .collect(),
    );
    let tables = DashMap::new();
    tables.insert(module, table);
    tables
}

fn wide_type(name: &str) -> Type {
    Type::ADT(
        cranelisp_types::FQTypeName {
            module: ModuleFullPath::from("user"),
            name: cranelisp_types::TypeName::from(name),
        },
        vec![],
    )
}

/// The blob baked for `ty` and the root's offset.
fn bake(
    tables: &DashMap<ModuleFullPath, SymbolTable<(), ()>>,
    ty: &Type,
) -> Result<(DescriptorBlob, usize), CranelispError> {
    with_bake_compiler(tables, |compiler| {
        let mut blob = DescriptorBlob::new();
        let mut memo = BakeMemo::new();
        let root = compiler.bake_descriptor(&mut blob, &mut memo, ty, 0, Span::new(3, 9))?;
        Ok((blob, root))
    })
}

/// The word after `single_match` in the root's constructor table.
fn case_word(blob: &DescriptorBlob, root: usize) -> i32 {
    let read = |at: usize| i32::from_le_bytes(blob.buf[at..at + 4].try_into().expect("an i32"));
    let ctab = (root + OFF_CTORS) as isize + read(root + OFF_CTORS) as isize;
    read(ctab as usize + 8)
}

// spec: design/backend/sum-representation.md §8 — the constructor table
// carries the type's case after `single_match`, under each code.
#[test]
fn the_ctor_table_carries_the_case_under_each_code() {
    for (ctors, case) in [
        (
            vec![("Lo", 0, 0), ("Hi", 1, 0)],
            cranelisp_types::SumRepr::Tags,
        ),
        (
            vec![("Held", 0, 1), ("Far", 1024, 0)],
            cranelisp_types::SumRepr::Blocks,
        ),
        (
            vec![("Held", 0, 1), ("Far", 1023, 0)],
            cranelisp_types::SumRepr::TagOrBlock,
        ),
    ] {
        let (blob, root) = bake(&wide_tables(&ctors), &wide_type("Wide")).expect("bakes");
        assert_eq!(case_word(&blob, root), i32::from(case.code()), "{case:?}");
    }
}

// spec: design/backend/sum-representation.md §8 — the walker reads a
// field-less block of a `Blocks` type by the baked case: it renders the
// constructor, not the word.
#[test]
fn a_blocks_fieldless_value_renders_as_its_constructor() {
    let (blob, root) = bake(
        &wide_tables(&[("Held", 0, 1), ("Far", 1024, 0)]),
        &wide_type("Wide"),
    )
    .expect("bakes");
    let far = alloc_adt_for_test(1024, &[]);
    assert_eq!(fmt(far, &blob, root), "Wide.Far");
}

// spec: design/backend/sum-representation.md §8 (NEGATIVE) — a type with no
// definition has no case to bake, so the baker refuses it at the trace form
// rather than baking a descriptor with no table.
#[test]
fn a_type_with_no_definition_is_refused_neg() {
    let tables = wide_tables(&[("Lo", 0, 0)]);
    let Err(err) = bake(&tables, &wide_type("Missing")) else {
        panic!("no definition, no case: the bake must be refused");
    };
    let CranelispError::CodegenError { message, location } = err else {
        panic!("a codegen error, got {err:?}");
    };
    assert!(
        message.contains("keying drift") && message.contains("user/Missing"),
        "names the type and the keying class: {message}"
    );
    assert_eq!(
        format!("{location:?}"),
        format!("{:?}", ErrorLocation::from_span(Span::new(3, 9)))
    );
}

// spec: design/backend/sum-representation.md §1 (NEGATIVE) — only
// `primitives/Vec` bakes the `Vec` descriptor: a user type named `Vec` is an
// ADT and bakes `Adt` with its constructor table.
#[test]
fn a_user_type_named_vec_bakes_an_adt_neg() {
    let module = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(module.clone());
    crate::test_support::install_adt_fixture(
        &mut table,
        &module,
        "Vec",
        &[],
        vec![("MkVec", 0, vec![Type::Int], vec![])],
    );
    let tables = DashMap::new();
    tables.insert(module, table);

    let user_vec = wide_type("Vec");
    assert_eq!(baked_kind(&tables, &user_vec), DescriptorKind::Adt as i32);
    let primitive_vec = Type::ADT(
        cranelisp_types::FQTypeName {
            module: ModuleFullPath::from("primitives"),
            name: cranelisp_types::TypeName::from("Vec"),
        },
        vec![Type::Int],
    );
    assert_eq!(
        baked_kind(&tables, &primitive_vec),
        DescriptorKind::Vec as i32,
        "control"
    );
}
