//! Every codegen site addresses a module's GOT by the symbol that module's
//! own table answers (`design/backend/per-module-got.md` §5.5 rows 1, 2, 5).

use std::collections::{BTreeSet, HashMap};

use cranelift_module::Module;
use cranelisp_types::{
    CallableTarget, Defn, DefnVariant, Expr, FQSymbol, FQTypeName, ModuleFullPath, ReferenceScope,
    ResolvedCall, SchedulingClass, Scheme, Span, Symbol, SymbolTable, Type, TypeName, Visibility,
};
use dashmap::DashMap;

use super::CompileContext;
use crate::test_support::{
    binding_target, empty_check, install_def_entry, install_def_entry_with_targets,
    install_overloaded_entry, make_int_defn, make_object_module, object_got_symbols,
    overload_target, static_backed_table, targets_covering,
};

type Tables = DashMap<ModuleFullPath, SymbolTable>;

const CALLEE_MODULE: &str = "platform.x";
const EXPORT: &str = "__cranelisp_got_platform_x";
/// What a source module at `CALLEE_MODULE` takes.
const ESCAPE: &str = "__cranelisp_got__u000070latform_dx";

const CALL: Span = Span { start: 10, end: 20 };
const CALLEE: Span = Span { start: 11, end: 12 };

fn int_fn(params: usize) -> Type {
    Type::Fn(vec![Type::Int; params], Box::new(Type::Int))
}

fn scheme(ty: Type) -> Scheme {
    Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty,
    }
}

fn reference(name: &str, span: Span) -> Expr {
    Expr::Var {
        scope: ReferenceScope::Enclosing,
        name: Symbol::from(name),
        span,
        resolved_call: None,
        inferred_type: Some(Box::new(int_fn(0))),
    }
}

fn call(
    name: &str,
    callee: Span,
    span: Span,
    args: Vec<Expr>,
    resolved: Option<ResolvedCall>,
) -> Expr {
    Expr::Apply {
        callee: Box::new(reference(name, callee)),
        args,
        span,
        resolved_call: resolved.map(Box::new),
        inferred_type: Some(Box::new(Type::Int)),
    }
}

fn zero_arg_defn(name: &str, body: Expr) -> Defn {
    Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body,
            span: Span::new(0, 60),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 60),
    }
}

/// The five places codegen addresses another module's GOT.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Site {
    OverloadArm,
    DirectCall,
    PollEffect,
    FunctionValue,
    TraceSwap,
}

const SITES: [Site; 5] = [
    Site::OverloadArm,
    Site::DirectCall,
    Site::PollEffect,
    Site::FunctionValue,
    Site::TraceSwap,
];

impl Site {
    /// Install the one callee `f` the site reaches in `callee`.
    fn install_callee(self, callee: &mut SymbolTable) {
        match self {
            Site::DirectCall | Site::FunctionValue | Site::TraceSwap => {
                install_def_entry(callee, make_int_defn("f", 3));
            }
            Site::OverloadArm => install_overloaded_entry(
                callee,
                make_int_defn("f", 3),
                vec![scheme(int_fn(0))],
                &empty_check(),
            ),
            Site::PollEffect => {
                let io_int = Type::ADT(
                    FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("IO")),
                    vec![Type::Int],
                );
                callee
                    .install_platform(
                        Symbol::from("f"),
                        scheme(Type::Fn(vec![], Box::new(io_int))),
                        vec![],
                        None,
                        0,
                        SchedulingClass::Commutative,
                        true,
                        0,
                        Visibility::Public,
                    )
                    .expect("install the poll effect");
            }
        }
    }

    /// The body of `user/probe` that reaches the site.
    fn body(self) -> Expr {
        match self {
            Site::DirectCall | Site::PollEffect => call("f", CALLEE, CALL, vec![], None),
            Site::OverloadArm => call(
                "f",
                CALLEE,
                CALL,
                vec![],
                Some(ResolvedCall::SigDispatch {
                    target: overload_target(&ModuleFullPath::from(CALLEE_MODULE), "f", 0),
                }),
            ),
            Site::FunctionValue => reference("f", CALLEE),
            Site::TraceSwap => Expr::Trace {
                body: Box::new(Expr::IntLit {
                    value: 0,
                    span: CALLEE,
                    inferred_type: Some(Box::new(Type::Int)),
                }),
                span: CALL,
                inferred_type: Some(Box::new(Type::Int)),
            },
        }
    }

    /// The GOT symbols the object of `user/probe` imports, with `callee` as
    /// the callee module's table.
    fn imports(self, mut callee: SymbolTable) -> Vec<String> {
        self.install_callee(&mut callee);
        let carrier = FQSymbol {
            module: ModuleFullPath::from(CALLEE_MODULE),
            symbol: Symbol::from("f"),
        };
        let carriers = HashMap::from([(CALL, carrier.clone()), (CALLEE, carrier)]);
        let user = ModuleFullPath::from("user");
        let mut table = SymbolTable::new(user.clone());
        install_def_entry_with_targets(&mut table, zero_arg_defn("probe", self.body()), &carriers);
        let tables = Tables::new();
        tables.insert(user.clone(), table);
        tables.insert(ModuleFullPath::from(CALLEE_MODULE), callee);

        let covers = match self {
            Site::TraceSwap => BTreeSet::from([ModuleFullPath::from(CALLEE_MODULE)]),
            _ => BTreeSet::new(),
        };
        let target = binding_target(&user, &Symbol::from("probe"));
        object_got_symbols(&object_of(user, &[target], &covers, &tables)).imports
    }
}

fn object_of(
    module: ModuleFullPath,
    targets: &[CallableTarget],
    covers: &BTreeSet<ModuleFullPath>,
    tables: &Tables,
) -> Vec<u8> {
    let mut object = make_object_module();
    crate::compile_to_module(
        module,
        &targets_covering(targets, covers),
        tables,
        &mut object,
        false,
    )
    .expect("the unit compiles");
    object.finish().emit().expect("the object emits")
}

// spec: design/backend/per-module-got.md §5.5 row 2 — a table over an
// exported slab is reached by that export, never by its path's escape.
#[test]
fn every_site_imports_the_export_of_a_static_backed_table() {
    assert_eq!(
        SITES.map(|site| (
            site,
            site.imports(static_backed_table(CALLEE_MODULE, EXPORT))
        )),
        SITES.map(|site| (site, vec![EXPORT.to_string()])),
    );
}

// spec: design/backend/per-module-got.md §5.5 row 2, negative leg — a source
// module at the same path is reached by its escape, never by the export.
#[test]
fn every_site_imports_the_escape_of_a_heap_table() {
    let heap_table = || SymbolTable::new(ModuleFullPath::from(CALLEE_MODULE));
    assert_eq!(
        SITES.map(|site| (site, site.imports(heap_table()))),
        SITES.map(|site| (site, vec![ESCAPE.to_string()])),
    );
}

/// `user/both` is `(add-i64 (f) (g))`, with `f` in `platform.a_b` answering 3
/// and `g` in `platform.a.b` answering 40, each in slot 0 of its module.
fn two_modules_under_platform() -> Tables {
    extern "C" fn three() -> i64 {
        3
    }
    extern "C" fn forty() -> i64 {
        40
    }
    let tables = Tables::new();
    let mut carriers = HashMap::new();
    let mut operands = Vec::new();
    for (i, (path, name, body)) in [
        ("platform.a_b", "f", three as *const u8),
        ("platform.a.b", "g", forty as *const u8),
    ]
    .into_iter()
    .enumerate()
    {
        let module = ModuleFullPath::from(path);
        let mut table = SymbolTable::new(module.clone());
        let slot = install_def_entry(&mut table, make_int_defn(name, 0));
        assert_eq!(slot, 0, "both callees hold the same slot");
        table.got.store_slot(slot, body);
        tables.insert(module.clone(), table);

        let at = 20 + 10 * i as u32;
        let (callee, span) = (Span::new(at, at + 1), Span::new(at, at + 5));
        for key in [callee, span] {
            carriers.insert(
                key,
                FQSymbol {
                    module: module.clone(),
                    symbol: Symbol::from(name),
                },
            );
        }
        operands.push(call(name, callee, span, vec![], None));
    }
    let sum = call(
        "add-i64",
        CALLEE,
        Span::new(10, 50),
        operands,
        Some(ResolvedCall::BuiltinFn {
            name: Symbol::from("add-i64"),
        }),
    );
    let user = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(user.clone());
    install_def_entry_with_targets(&mut table, zero_arg_defn("both", sum), &carriers);
    tables.insert(user, table);
    tables
}

// spec: spec/08-modules.md §8.9.3 — colliding encodings are kept apart
// spec: design/backend/per-module-got.md §5.5 row 1
#[test]
fn an_object_imports_one_got_for_each_module_under_platform() {
    let user = ModuleFullPath::from("user");
    let both = binding_target(&user, &Symbol::from("both"));
    let tables = two_modules_under_platform();

    let imports = object_got_symbols(&object_of(
        user,
        std::slice::from_ref(&both),
        &BTreeSet::new(),
        &tables,
    ))
    .imports;
    let mut answers = ["platform.a_b", "platform.a.b"]
        .map(|path| crate::test_support::got_symbol_of(&tables, &ModuleFullPath::from(path)));
    answers.sort();
    assert_eq!(imports, answers, "one GOT for each callee's module");
}

// spec: spec/08-modules.md §8.9.3 — colliding encodings are kept apart
// spec: design/backend/per-module-got.md §5.5 row 1, run through `Jit::new`
#[test]
fn calls_into_two_modules_under_platform_reach_their_own_functions() {
    let user = ModuleFullPath::from("user");
    let both = binding_target(&user, &Symbol::from("both"));
    let tables = two_modules_under_platform();
    let mut jit = crate::jit::Jit::new(&tables).expect("the JIT builds");
    let no_trace = BTreeSet::new();
    let artifacts = crate::compile_to_module(
        user,
        &targets_covering(std::slice::from_ref(&both), &no_trace),
        &tables,
        jit.jit_module(),
        false,
    )
    .expect("the unit compiles");
    let address = artifacts.functions[&both]
        .jit_address
        .expect("the JIT finalises the body");
    // SAFETY: `both` takes nothing and returns an `Int`, and `jit` outlives
    // the call.
    let both: extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(both(), 43, "each call reaches its own module's function");
}

/// Ask the reader for `module`'s GOT over a map that holds `main` alone.
/// Answers the outcome and how many data symbols it declared.
fn import_beside_main(module: &str) -> (Result<(), cranelisp_types::CranelispError>, usize) {
    let tables = Tables::new();
    let main = ModuleFullPath::from("main");
    tables.insert(main.clone(), SymbolTable::new(main.clone()));
    let ctx = CompileContext {
        unit_slots: &HashMap::new(),
        symbol_tables: &tables,
        trace_modules: &BTreeSet::new(),
        current_module: main,
        alloc_func_id: None,
        dealloc_func_id: cranelift_module::FuncId::from_u32(0),
        alloc_string_func_id: None,
        vec_new_func_id: None,
        poll_leaf: None,
    };
    let mut object = make_object_module();
    let outcome = ctx
        .import_module_got(&mut object, &ModuleFullPath::from(module), CALL)
        .map(|_| ());
    (outcome, object.declarations().get_data_objects().count())
}

// spec: design/backend/per-module-got.md §5.5 row 5 — no table, no symbol.
#[test]
fn a_module_with_no_table_is_refused_and_declares_nothing() {
    assert!(matches!(import_beside_main("main"), (Ok(()), 1)));

    let (outcome, declared) = import_beside_main("absent.one");
    let error = outcome.expect_err("a module with no table has no GOT symbol");
    let cranelisp_types::CranelispError::CodegenError { message, location } = &error else {
        panic!("a codegen error: {error:?}");
    };
    assert!(message.contains("'absent.one'"), "{message}");
    assert_eq!(location.span, CALL);
    assert_eq!(declared, 0, "the refusal declares no data symbol");
}
