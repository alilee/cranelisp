// Canonical value display format (spec §12.9).
//
// Migrated from cranelisp-backend in Sprint 66 Wave 3b-2a. Owned by the int
// crate as a REPL/trace concern (presentation, not codegen). Imports the heap
// layout constants from cranelisp-backend::heap; depends on cranelisp-types
// for type definitions and cranelisp-intrinsics for string access.

use std::collections::{HashMap, HashSet};

use dashmap::DashMap;

use cranelisp_types::{
    ConcreteType, FQTypeName, ModuleFullPath, PrimitiveNaming, Scheme, SumRepr, SumWord, Symbol,
    SymbolTable, TraitBound, Type, TypeDefInfo, TypeId, VarNaming, render_type, sum_repr,
};

use cranelisp_intrinsics::alloc::HeapAdt;
use cranelisp_intrinsics::handle::Borrowed;
use cranelisp_intrinsics::vec_runtime;

use crate::styled::{Role, StyledDoc, render};

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/// Format a runtime value as its canonical display string (spec §12.9).
///
/// Returns the value-only display — NO `:Type` prefix. The caller is
/// responsible for prepending the type prefix when needed (e.g., REPL
/// output uses `:Type value`; trace stores just the value string).
///
/// Dispatches by type:
///   Int    → decimal representation: "42", "-7"
///   Bool   → "true" / "false"
///   Float  → decimal with mandatory ".0" suffix: "3.14", "1.0"
///   String → quoted contents: "\"hello\""
///   Fn     → "#closure"
///   IO     → "#io"
///   ADT    → constructor dot notation (see below)
///   Vec    → "[elem1 elem2 ...]"
///
/// The plain-text value-only display (no `:Type` prefix) — the `.text()` of the
/// `push_field_value` span build. Exercised by this module's unit tests;
/// `format_result_value` is the production entry point (REPL result display).
#[allow(dead_code)]
pub fn format_value<C, L>(
    value: i64,
    ty: &Type,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
) -> String
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let mut doc = StyledDoc::new();
    push_field_value(value, ty, symbol_tables, &mut doc);
    doc.text()
}

/// Format a runtime value with `:Type value` prefix for REPL display.
///
/// Combines qualified type formatting with value formatting. This is the
/// top-level entry point for REPL result display — it builds a role-tagged
/// `StyledDoc` (the §10.3 R4 type annotation + R2/R3/R15 value spans) and
/// `render`s it. Colour-off the output is byte-identical to the role-free text.
pub fn format_result_value<C, L>(
    value: i64,
    ty: &Type,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
) -> String
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    render(&result_value_doc(value, ty, symbol_tables))
}

/// Build the `:Type value` result-value `StyledDoc`: the R4 type annotation,
/// then the value spans `push_field_value` builds, so a top-level value and a
/// field value cannot render differently.
pub(crate) fn result_value_doc<C, L>(
    value: i64,
    ty: &Type,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
) -> StyledDoc
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let mut doc = StyledDoc::new();
    envelope(&mut doc, &format!(":{}", format_type_qualified(ty)), |d| {
        push_field_value(value, ty, symbol_tables, d)
    });
    doc
}

/// Push a `:Type value` envelope: the R4 type annotation, a `Plain` space, then
/// the caller's value spans.
fn envelope(doc: &mut StyledDoc, type_ann: &str, value: impl FnOnce(&mut StyledDoc)) {
    doc.push(Role::TypeAnnotation, type_ann);
    doc.plain(" ");
    value(doc);
}

/// Convenience wrapper: format_result_value with empty symbol_tables.
///
/// Sprint 67 hack-back: callers migrated to `format_result_value` with an
/// explicit symbol-tables ref. Retained for tests + symmetry with the wider
/// formatter API; `#[allow(dead_code)]` while unused.
#[allow(dead_code)]
pub(crate) fn format_result(value: i64, ty: &Type) -> String {
    let empty: DashMap<ModuleFullPath, SymbolTable<(), ()>> = DashMap::new();
    format_result_value(value, ty, &empty)
}

/// Format a type with fully-qualified names for REPL display (spec §1.4).
///
/// Primitive types get `primitives/` prefix, ADT types get their module prefix,
/// `Fn` keyword and type variables stay unqualified.
pub fn format_type_qualified(ty: &Type) -> String {
    // Compute var names from the full type, then render through the shared walk
    // (S87 consolidation, FIXME 0420): FQ primitives + lettered vars reproduce
    // the former `format_type_qualified_inner` byte-for-byte.
    let var_names = cranelisp_types::type_var_names(ty);
    render_type(
        ty,
        PrimitiveNaming::Qualified,
        VarNaming::Lettered(&var_names),
    )
}

/// Format a constrained function's scheme for REPL display (spec §1.3).
///
/// Produces inline-constraint notation:
///   `:(Fn [:Num a :Num a] a) user/double`
///
/// Every occurrence of a constrained type variable in parameter position
/// is shown as `:TraitName var` (spec §3.5.1).
/// Unconstrained variables appear bare.
#[cfg(test)]
pub fn format_scheme_display(name: &str, scheme: &Scheme, module: &ModuleFullPath) -> String {
    format_scheme_display_doc(name, scheme, module).text()
}

/// The `:Type module/name` primary-line `StyledDoc` — R4 type annotation, R7 dim
/// `module/` prefix, R15 name. The single-source builder for the introspection
/// primary line (`format_def_entry`, `format_overloaded_variants`).
pub(crate) fn format_scheme_display_doc(
    name: &str,
    scheme: &Scheme,
    module: &ModuleFullPath,
) -> StyledDoc {
    let type_str = format_scheme_type(scheme);
    let mut d = StyledDoc::new();
    d.push(Role::TypeAnnotation, format!(":{type_str}"));
    d.plain(" ");
    d.push(Role::ModulePrefix, format!("{module}/"));
    d.plain(name);
    d
}

/// Render a `Scheme`'s type as a normalized, fully-qualified REPL type string
/// (spec §1.4) — WITHOUT the `:` prefix or `module/name` suffix.
///
/// This is the single source of truth (Principle 7) for "scheme → type
/// string" used by both the definition-display path (`format_scheme_display`
/// / `format_def_entry`) and the `/list` per-symbol line
/// (`repl.rs::handle_list`). Type variables are lettered `a`, `b`, … in the
/// order the line prints them, and primitive/ADT names are qualified
/// (`Int` → `primitives/Int`). An unconstrained scheme renders as the plain
/// qualified type; a constrained one places its bounds as
/// [`SchemeLine`] states.
pub fn format_scheme_type(scheme: &Scheme) -> String {
    if scheme.constraints.is_empty() {
        let var_names = cranelisp_types::type_var_names(&scheme.ty);
        return render_type(
            &scheme.ty,
            PrimitiveNaming::Qualified,
            VarNaming::Lettered(&var_names),
        );
    }
    SchemeLine::new(scheme).render(&scheme.ty, Position::Structural)
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

/// Where a type is printed in a scheme's line.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Position {
    /// A whole function parameter, at any depth of the function structure.
    Parameter,
    /// The function structure itself: the line's root and a result.
    Structural,
    /// Inside an applied type's arguments or a bound's binding.
    Nested,
}

/// One constrained scheme's displayed line (`design/int/s130-src-defects.md`
/// §9.1), decided in the order it prints, so its lettering is the print order.
///
/// - A bound is `:Trait`, or `:(Trait binding)` for an impl-fixed trait; one
///   variable's bounds are ordered by trait name.
/// - A bound is written on every occurrence of its variable in a parameter
///   position. A bounded variable with no such occurrence has its bounds
///   written once, at its first printed occurrence.
/// - A binding is always written (Q-0005 answer A, the current reading). A
///   bound on a constructor variable is not written (Q-0016 answer B, today's
///   output); each answer is the one predicate named for it below.
/// - The `t{id}` fallback past 26 letters is `type_var_names`'s.
struct SchemeLine<'s> {
    bounds: HashMap<TypeId, Vec<&'s TraitBound>>,
    parameter_variables: HashSet<TypeId>,
    letters: HashMap<TypeId, String>,
    placed: HashSet<TypeId>,
}

impl<'s> SchemeLine<'s> {
    fn new(scheme: &'s Scheme) -> Self {
        let bounds = scheme
            .constraints
            .iter()
            .filter(|(_, bounds)| !bounds.is_empty())
            .map(|(id, bounds)| {
                let mut bounds: Vec<&TraitBound> = bounds.iter().collect();
                bounds.sort_by_key(|bound| bound.trait_name.to_string());
                (*id, bounds)
            })
            .collect();
        let mut parameter_variables = HashSet::new();
        collect_parameter_variables(&scheme.ty, &mut parameter_variables);
        SchemeLine {
            bounds,
            parameter_variables,
            letters: HashMap::new(),
            placed: HashSet::new(),
        }
    }

    fn letter(&mut self, id: TypeId) -> String {
        let next = self.letters.len();
        self.letters
            .entry(id)
            .or_insert_with(|| match u8::try_from(next) {
                Ok(index) if index < 26 => char::from(b'a' + index).to_string(),
                _ => format!("t{id}"),
            })
            .clone()
    }

    fn render(&mut self, ty: &Type, position: Position) -> String {
        match ty {
            Type::Fn(params, ret) => {
                let parameter = match position {
                    Position::Nested => Position::Nested,
                    Position::Parameter | Position::Structural => Position::Parameter,
                };
                let result = match position {
                    Position::Nested => Position::Nested,
                    Position::Parameter | Position::Structural => Position::Structural,
                };
                let parts: Vec<String> = params.iter().map(|p| self.render(p, parameter)).collect();
                let ret_s = self.render(ret, result);
                format!("(Fn [{}] {ret_s})", parts.join(" "))
            }
            Type::Var(id) => {
                let written = self.bounds.contains_key(id)
                    && match position {
                        Position::Parameter => true,
                        Position::Structural | Position::Nested => {
                            !self.parameter_variables.contains(id) && self.placed.insert(*id)
                        }
                    };
                if written {
                    self.placed.insert(*id);
                    let bounds = self.bounds_text(*id);
                    format!("{bounds} {}", self.letter(*id))
                } else {
                    self.letter(*id)
                }
            }
            Type::ADT(fqtn, args) if !args.is_empty() => {
                let args: Vec<String> = args
                    .iter()
                    .map(|arg| self.render(arg, Position::Nested))
                    .collect();
                format!("({fqtn} {})", args.join(" "))
            }
            // Q-0016 answer B: a constructor variable's bound is not written.
            Type::TyConApp(id, args) => {
                let head = self.letter(*id);
                if args.is_empty() {
                    head
                } else {
                    let args: Vec<String> = args
                        .iter()
                        .map(|arg| self.render(arg, Position::Nested))
                        .collect();
                    format!("({head} {})", args.join(" "))
                }
            }
            Type::Int | Type::Bool | Type::String | Type::Float | Type::ADT(..) => render_type(
                ty,
                PrimitiveNaming::Qualified,
                VarNaming::Lettered(&HashMap::new()),
            ),
        }
    }

    /// `id`'s bounds, each binding rendered in turn so its variables are
    /// lettered where they print.
    fn bounds_text(&mut self, id: TypeId) -> String {
        let bounds = self.bounds.get(&id).cloned().unwrap_or_default();
        let parts: Vec<String> = bounds
            .iter()
            .map(|bound| match &bound.binding {
                None => format!(":{}", bound.trait_name),
                Some(binding) => {
                    let binding = self.render(binding, Position::Nested);
                    format!(":({} {binding})", bound.trait_name)
                }
            })
            .collect();
        parts.join(" ")
    }
}

/// The variables that are a whole function parameter somewhere in `ty`'s
/// function structure; an applied type's arguments are not that structure.
fn collect_parameter_variables(ty: &Type, out: &mut HashSet<TypeId>) {
    if let Type::Fn(params, ret) = ty {
        for param in params {
            if let Type::Var(id) = param {
                out.insert(*id);
            }
            collect_parameter_variables(param, out);
        }
        collect_parameter_variables(ret, out);
    }
}

/// Check whether a type has exactly one constructor whose name matches the type name.
///
/// Single-constructor product types like `(deftype Point [:Int x :Int y])` have
/// a redundant `Type.Constructor` display (`Point.Point`). For these types we
/// suppress the `Type.` prefix and show just the constructor name.
fn is_single_matching_constructor(type_name: &str, type_info: &TypeDefInfo) -> bool {
    type_info.constructors.len() == 1 && type_info.constructors[0].as_ref() == type_name
}

/// Format the constructor display name for an ADT value.
///
/// For single-constructor types where the constructor name matches the type name,
/// returns just the constructor name (e.g., `Point`). For multi-constructor types,
/// returns `Type.Constructor` (e.g., `Color.Red`, `Option.Some`).
pub fn format_ctor_display(type_name: &str, ctor_name: &str, type_info: &TypeDefInfo) -> String {
    if is_single_matching_constructor(type_name, type_info) {
        ctor_name.to_string()
    } else {
        format!("{type_name}.{ctor_name}")
    }
}

/// Look up a TypeDefInfo from symbol tables by FQTypeName.
///
/// Reads an entry **as a type** — the int-side mirror of typecheck's
/// `type_def_view_of` (S79 Option 3a, FIXME 0319/0321). A sum/enum type's
/// `name` key is a `ModuleEntry::TypeDef`; a single-ctor **product** type's
/// `name` key collides with its sole constructor, so the surviving entry is the
/// got-slotted ctor `Def { kind: Constructor { type_def: Some(td), .. } }` that
/// carries the type facet `td`. Both must answer here, else a product value
/// renders as a raw pointer (Root C).
fn lookup_type_def_from_tables<C, L>(
    fqtn: &FQTypeName,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
) -> Option<TypeDefInfo>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let table = symbol_tables.get(&fqtn.module)?;
    let type_key = Symbol::from(fqtn.name.as_ref());
    table
        .get(type_key.as_ref())
        .and_then(|binding| binding.type_def_info().cloned())
}

/// Push an ADT value's VALUE form (no `:Type` prefix) as role spans (spec §1.5).
///
/// Nullary constructors display as `Type.Ctor` (`Color.Red`); data constructors
/// as `(Type.Ctor field1 field2)` (`(Option.Some 42)`); single-constructor
/// product types where the ctor name matches the type name suppress the `Type.`
/// prefix (`(Point 3 4)`). The ctor dot-name and structural punctuation are R15
/// `Plain`; scalar field literals recurse to R2/R3 via `push_field_value`. This
/// is the ONE value-only ADT renderer — used by both the top-level result value
/// and by nested ADT fields.
fn push_adt_value_form<C, L>(
    value: i64,
    fqtn: &FQTypeName,
    type_args: &[Type],
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    doc: &mut StyledDoc,
) where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let type_name_str = fqtn.name.as_ref();

    if is_builtin_vec(fqtn) {
        push_vec_elements(value, type_args.first(), symbol_tables, doc);
        return;
    }

    let Some((type_info, repr)) = recorded_sum_type(fqtn, symbol_tables) else {
        // The word's meaning is the type's case; with no case, it is not read.
        doc.plain(format!("<unrecorded-type:{fqtn}>"));
        return;
    };

    // SAFETY: `value` is a live value of `fqtn`, held by the caller for the
    // whole display.
    match unsafe { Borrowed::from_abi(&value) }.classify(repr) {
        SumWord::Tag(tag) => {
            let ctor_name = find_constructor_by_tag(&type_info, tag as usize);
            doc.plain(format_ctor_display(type_name_str, &ctor_name, &type_info));
        }
        SumWord::Block => push_adt_heap_value(
            value,
            type_name_str,
            &type_info,
            type_args,
            symbol_tables,
            doc,
        ),
    }
}

/// The definition and case of `fqtn`, both read from the table of the
/// type's own module; `None` when either is not recorded there.
fn recorded_sum_type<C, L>(
    fqtn: &FQTypeName,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
) -> Option<(TypeDefInfo, SumRepr)>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let type_info = lookup_type_def_from_tables(fqtn, symbol_tables)?;
    let repr = sum_repr(&*symbol_tables.get(&fqtn.module)?, fqtn)?;
    Some((type_info, repr))
}

/// The built-in vector, by its canonical home: a user type named `Vec` is an
/// ordinary ADT and displays its own constructors.
fn is_builtin_vec(fqtn: &FQTypeName) -> bool {
    fqtn.module.as_ref() == "primitives" && fqtn.name.as_ref() == "Vec"
}

/// Find a constructor name by tag, or return a fallback string.
///
/// S70: `TypeDefInfo.constructors` is now `Vec<Symbol>` in tag order — the tag
/// IS the index. (The `ConstructorInfo` struct with explicit `tag`/`fields`
/// retired; ctor metadata lives on each ctor's `DefKind::Constructor` Def.)
fn find_constructor_by_tag(type_info: &TypeDefInfo, tag: usize) -> String {
    type_info
        .constructors
        .get(tag)
        .map(|c| c.to_string())
        .unwrap_or_else(|| format!("<tag:{tag}>"))
}

/// The storage key of `ctor_name`'s `Def`: the canonical `Type.Ctor` member
/// key of a sum constructor, else the bare key a single-constructor product
/// keeps.
pub(crate) fn ctor_storage_key<C, L>(
    table: &SymbolTable<C, L>,
    fqtn: &FQTypeName,
    ctor_name: &str,
) -> Symbol
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let canonical = cranelisp_types::member_key(&fqtn.name, ctor_name);
    if table.get(canonical.as_ref()).is_some() {
        canonical
    } else {
        Symbol::from(ctor_name)
    }
}

/// The field types of `ctor_name` at the value's type arguments, from the one
/// instantiation rule `cranelisp_types::ctor_field_types_at` (row D-1).
fn ctor_field_types<C, L>(
    fqtn: &FQTypeName,
    ctor_name: &str,
    type_args: &[Type],
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
) -> Result<Vec<ConcreteType>, FieldTypesUnavailable>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let table = symbol_tables
        .get(&fqtn.module)
        .ok_or_else(|| FieldTypesUnavailable(format!("no table for module {}", fqtn.module)))?;
    let key = ctor_storage_key(&table, fqtn, ctor_name);
    let fields_at = |placeholder: &Type| {
        let args = residual_args_at(type_args, placeholder)?;
        cranelisp_types::ctor_field_types_at(&table, &key, &args)
            .map_err(|refusal| FieldTypesUnavailable(refusal.to_string()))
    };

    // A residual argument has no representation, but a field whose type does
    // not mention it is still readable. Instantiating every residual at two
    // distinct placeholders through the one rule tells the two apart: a field
    // that differs between them has a residual type.
    let fields = fields_at(&Type::Int)?;
    let residual: Vec<_> = type_args
        .iter()
        .flat_map(cranelisp_types::free_vars)
        .collect();
    if !residual.is_empty() && fields != fields_at(&Type::Bool)? {
        let mut residual = residual;
        residual.sort_unstable();
        return Err(FieldTypesUnavailable(format!(
            "a field has a residual type ({})",
            residual
                .iter()
                .map(|id| format!("{:?}", Type::Var(*id)))
                .collect::<Vec<_>>()
                .join(", ")
        )));
    }
    Ok(fields)
}

/// The type arguments with every residual variable instantiated at
/// `placeholder`, as concrete types.
fn residual_args_at(
    type_args: &[Type],
    placeholder: &Type,
) -> Result<Vec<ConcreteType>, FieldTypesUnavailable> {
    type_args
        .iter()
        .map(|arg| {
            let subst: cranelisp_types::Subst = cranelisp_types::free_vars(arg)
                .into_iter()
                .map(|id| (id, placeholder.clone()))
                .collect();
            ConcreteType::from_type(&cranelisp_types::apply(&subst, arg))
        })
        .collect::<Result<Vec<_>, _>>()
        .map_err(|residual| FieldTypesUnavailable(format!("residual type argument {residual:?}")))
}

/// Why a constructor's field types could not be read; rendered as an explicit
/// marker in place of the fields, never as a guessed type.
#[derive(Debug)]
struct FieldTypesUnavailable(String);

/// Format a heap-allocated ADT value (data constructor with fields).
///
/// Reads the tag at `HeapAdt::TAG_OFFSET` and field `i` at `HeapAdt::field_offset(i)`,
/// and formats each field at its type under the value's type arguments.
/// Uses `Type.Constructor` dot notation per spec §1.5, suppressing the `Type.`
/// prefix for single-constructor product types where the constructor name matches
/// the type name.
fn push_adt_heap_value<C, L>(
    value: i64,
    type_name: &str,
    type_info: &TypeDefInfo,
    type_args: &[Type],
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    doc: &mut StyledDoc,
) where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    // SAFETY: value is a heap pointer to a valid HeapAdt (produced by JIT code).
    let base = value as *const u8;
    let tag = unsafe { *(base.add(HeapAdt::TAG_OFFSET as usize) as *const i64) } as usize;

    let Some(ctor_name) = type_info.constructors.get(tag).map(|s| s.to_string()) else {
        doc.plain(format!("<unknown-tag:{tag}>"));
        return;
    };
    let ctor_display = format_ctor_display(type_name, &ctor_name, type_info);
    let field_types = match ctor_field_types(&type_info.name, &ctor_name, type_args, symbol_tables)
    {
        Ok(field_types) => field_types,
        Err(FieldTypesUnavailable(reason)) => {
            doc.plain(format!(
                "({ctor_display} <field types unavailable: {reason}>)"
            ));
            return;
        }
    };

    if field_types.is_empty() {
        // A field-less constructor of a type whose case holds it as a block.
        doc.plain(ctor_display);
        return;
    }

    // `(Ctor field1 field2)` — the ctor dot-name and punctuation are R15 Plain;
    // scalar field literals recurse to R2/R3.
    doc.plain("(");
    doc.plain(ctor_display);
    for (i, field_ty) in field_types.iter().enumerate() {
        let field_offset = HeapAdt::field_offset(i) as usize;
        // SAFETY: field `i` of the constructor the tag names is in the object.
        let field_val = unsafe { *(base.add(field_offset) as *const i64) };
        doc.plain(" ");
        push_field_value(field_val, &field_ty.to_type(), symbol_tables, doc);
    }
    doc.plain(")");
}

/// Format Vec elements by reading the heap layout.
///
/// Reads the length at `vec_runtime::LEN_OFFSET` and the data buffer at
/// `vec_runtime::DATA_PTR_OFFSET`. Elements are stored in the data buffer at `data_ptr`, each 8 bytes (i64).
fn push_vec_elements<C, L>(
    value: i64,
    elem_type: Option<&Type>,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    doc: &mut StyledDoc,
) where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let base = value as *const u8;
    // SAFETY: value is a heap pointer to a valid Vec (produced by JIT code).
    let len = unsafe { *(base.add(vec_runtime::LEN_OFFSET) as *const i64) } as usize;
    if len == 0 {
        doc.plain("[]");
        return;
    }

    let data_ptr = unsafe { *(base.add(vec_runtime::DATA_PTR_OFFSET) as *const *const i64) };
    if data_ptr.is_null() {
        doc.plain("[]");
        return;
    }

    doc.plain("[");
    for i in 0..len {
        if i > 0 {
            doc.plain(" ");
        }
        let elem_val = unsafe { *data_ptr.add(i) };
        match elem_type {
            Some(ty) => push_field_value(elem_val, ty, symbol_tables, doc),
            None => doc.plain(format!("{elem_val}")),
        }
    }
    doc.plain("]");
}

/// `#[cfg(test)]`/legacy plain-text field renderer — the `.text()` of
/// `push_field_value`. `format_field_value` is exercised by this module's unit
/// tests; the production path builds spans via `push_field_value`.
#[cfg(test)]
fn format_field_value<C, L>(
    value: i64,
    ty: &Type,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
) -> String
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let mut doc = StyledDoc::new();
    push_field_value(value, ty, symbol_tables, &mut doc);
    doc.text()
}

/// Push a single field value's VALUE spans based on its type (spec §1.5).
///
/// The one per-value classifier, for a top-level value and a field alike.
/// Scalars carry their literal role (R2 num/bool, R3 string); ADT ctor
/// dot-names, the `#io` and `#closure` markers, and structural punctuation are
/// R15 `Plain`. An `IO` value is `#io` from its type alone: the word is not
/// read and no constructor table is consulted.
fn push_field_value<C, L>(
    value: i64,
    ty: &Type,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    doc: &mut StyledDoc,
) where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    if ty.is_io() {
        doc.plain("#io");
        return;
    }
    match ty {
        Type::Int => doc.push(Role::LitNumBool, format!("{value}")),
        Type::Bool => {
            doc.push(Role::LitNumBool, if value != 0 { "true" } else { "false" });
        }
        Type::Float => {
            let f = f64::from_bits(value as u64);
            let s = format!("{f}");
            let s = if s.contains('.') { s } else { format!("{s}.0") };
            doc.push(Role::LitNumBool, s);
        }
        Type::String => {
            // SAFETY: a `String` is always a block; `value` is a live
            // `HeapString` produced by compiled code.
            let s = unsafe {
                cranelisp_intrinsics::heap_string::read_string_as_str(Borrowed::from_abi(&value))
            };
            doc.push(Role::LitStr, format!("\"{s}\""));
        }
        Type::Fn(_, _) => doc.plain("#closure"),
        Type::ADT(fqtn, args) => {
            // The value-only ADT renderer handles Vec / value-layout / nullary /
            // heap uniformly (single-sourced with the top-level result value).
            push_adt_value_form(value, fqtn, args, symbol_tables, doc);
        }
        _ => doc.plain(format!("{value}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelisp_types::FQTraitName;

    // === §10.3 colour-ON byte-exact fixtures (Wave-D /dev obligation) =========
    // The `ColorGuard` forces the process-global colour gate ON (nextest gives
    // each test its own process, so the force is race-free); the fixtures pin the
    // exact SGR spans at the exact offsets (§10.3 requirement 3 determinism).

    use crate::style::test_support::ColorGuard;

    // K1 — result value (num): `(+ 1 2)` → `:primitives/Int 3`. R4 cyan type
    // annotation as a single construct + R2 yellow literal; the space is R15.
    // spec: repl/spec.md §10.3 R4/R2 (result-value colouring, NEW in Wave D).
    #[test]
    fn colour_on_k1_result_value_int() {
        let _g = ColorGuard::force(true);
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let out = format_result_value(3, &Type::Int, &empty);
        assert_eq!(out, "\x1b[36m:primitives/Int\x1b[0m \x1b[33m3\x1b[0m");
    }

    // K2 — a STRING result value: the `:primitives/String` annotation is R4 cyan,
    // the quoted literal `"hi"` is R3 green (§10.3 R3-in-value composition). The
    // heap string is a real allocation so the producer's `read_string_as_str` path
    // is exercised. Fail-on-revert pin for the string-value role composition.
    // spec: repl/spec.md §10.3 R4/R3 — string result value.
    #[test]
    fn colour_on_k2_result_value_string_green() {
        let _g = ColorGuard::force(true);
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let ptr = cranelisp_intrinsics::heap_string::alloc_string(b"hi") as i64;
        let out = format_result_value(ptr, &Type::String, &empty);
        assert_eq!(
            out,
            "\x1b[36m:primitives/String\x1b[0m \x1b[32m\"hi\"\x1b[0m"
        );
    }

    // K1 sibling — Bool literal is R2 yellow too.
    // spec: repl/spec.md §10.3 R2 — bool literal in value display.
    #[test]
    fn colour_on_k1_result_value_bool() {
        let _g = ColorGuard::force(true);
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let out = format_result_value(1, &Type::Bool, &empty);
        assert_eq!(out, "\x1b[36m:primitives/Bool\x1b[0m \x1b[33mtrue\x1b[0m");
    }

    // Colour-OFF invariant: the SAME producer emits exactly the plain text (the
    // non-TTY golden contract, §10.3 requirement 2).
    // spec: repl/spec.md §10.3 requirement 2.
    #[test]
    fn colour_off_k1_result_value_is_plain() {
        let _g = ColorGuard::force(false);
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        assert_eq!(
            format_result_value(3, &Type::Int, &empty),
            ":primitives/Int 3"
        );
    }

    // K3 primary-line building block — `:(Fn …) module/name` is R4 (whole type)
    // + Plain space + R7 (dim `module/`) + R15 (name). The introspection primary
    // line (`format_def_entry`, `/sig`, bare lookup) is built on this doc.
    // spec: repl/spec.md §10.3 R4/R7/R15 (introspection primary line).
    #[test]
    fn colour_on_k3_scheme_display_module_prefix_dim() {
        let _g = ColorGuard::force(true);
        let scheme = Scheme {
            type_vars: Vec::new(),
            constraints: HashMap::new(),
            ty: Type::Fn(vec![Type::Int], Box::new(Type::Int)),
        };
        let module = ModuleFullPath::from("user");
        let out = render(&format_scheme_display_doc("double", &scheme, &module));
        assert_eq!(
            out,
            "\x1b[36m:(Fn [primitives/Int] primitives/Int)\x1b[0m \x1b[2muser/\x1b[0mdouble"
        );
    }

    // --- nested-ADT value rendering (FIXME 0493 — nested parameterized ADT) ---
    //
    // The FIXME-0493 garbling class (a nested PARAMETERIZED ADT's `:type value`
    // string split at the first space, landing INSIDE the type) is now
    // structurally impossible: `push_field_value`/`push_adt_value_form` build the
    // VALUE form directly (no `:Type` prefix on nested fields, so nothing to
    // strip). The end-to-end guard is
    // `display_exact::display_exact_nested_parameterized_adt_wrap_in_wrap`.

    // --- constructor-name decision seams (FIXME 0496 — the ADT-render core) ---
    //
    // `format_adt_value`/`format_adt_heap_value` are generic over the heap and
    // hard to drive without a live JIT value, but the *decision* of which
    // constructor name to render (and whether to suppress the redundant
    // `Type.` prefix on a single-ctor product) is pure and is the seam the
    // 0493 garbled-render defect lived at. These pin that decision directly.

    fn type_info(type_name: &str, ctors: &[&str]) -> TypeDefInfo {
        TypeDefInfo {
            name: FQTypeName::new(
                ModuleFullPath::from("user"),
                cranelisp_types::TypeName::from(type_name),
            ),
            type_params: Vec::new(),
            constructors: ctors.iter().map(|c| Symbol::from(*c)).collect(),
        }
    }

    // spec: repl/spec.md §1.5 — data ctor at a valid tag renders its name
    #[test]
    fn find_constructor_by_tag_valid() {
        let ti = type_info("Color", &["Red", "Green", "Blue"]);
        assert_eq!(find_constructor_by_tag(&ti, 0), "Red");
        assert_eq!(find_constructor_by_tag(&ti, 2), "Blue");
    }

    // spec: repl/spec.md §1.5 — an out-of-range tag falls back to `<tag:N>`
    // rather than panicking or silently mis-indexing (negative/edge cell).
    #[test]
    fn find_constructor_by_tag_out_of_range_falls_back() {
        let ti = type_info("Color", &["Red", "Green", "Blue"]);
        assert_eq!(find_constructor_by_tag(&ti, 3), "<tag:3>");
        assert_eq!(
            find_constructor_by_tag(&type_info("Empty", &[]), 0),
            "<tag:0>"
        );
    }

    // spec: repl/spec.md §1.5 — single-ctor product (ctor name == type name)
    // is the prefix-suppression trigger.
    #[test]
    fn is_single_matching_constructor_product_true() {
        assert!(is_single_matching_constructor(
            "Point",
            &type_info("Point", &["Point"])
        ));
    }

    // spec: repl/spec.md §1.5 — a multi-ctor type is NOT prefix-suppressed
    // (negative), nor is a lone ctor whose name differs from the type.
    #[test]
    fn is_single_matching_constructor_negatives() {
        // two ctors → not a product
        assert!(!is_single_matching_constructor(
            "Color",
            &type_info("Color", &["Red", "Green"])
        ));
        // single ctor but name differs from the type
        assert!(!is_single_matching_constructor(
            "Wrap",
            &type_info("Wrap", &["MkWrap"])
        ));
    }

    // spec: repl/spec.md §1.5 — product suppresses `Type.`; sum/enum keeps it.
    #[test]
    fn format_ctor_display_product_suppresses_prefix() {
        let ti = type_info("Point", &["Point"]);
        assert_eq!(format_ctor_display("Point", "Point", &ti), "Point");
    }

    #[test]
    fn format_ctor_display_multi_ctor_keeps_prefix() {
        let ti = type_info("Option", &["Some", "None"]);
        assert_eq!(format_ctor_display("Option", "Some", &ti), "Option.Some");
        assert_eq!(format_ctor_display("Option", "None", &ti), "Option.None");
    }

    // --- format_value: scalar types ---

    #[test]
    fn format_value_int_positive() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let v = format_value(42, &Type::Int, &empty);
        assert_eq!(v, "42");
    }

    #[test]
    fn format_value_int_negative() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let v = format_value(-7, &Type::Int, &empty);
        assert_eq!(v, "-7");
    }

    #[test]
    fn format_value_int_zero() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let v = format_value(0, &Type::Int, &empty);
        assert_eq!(v, "0");
    }

    #[test]
    fn format_value_bool_true() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let v = format_value(1, &Type::Bool, &empty);
        assert_eq!(v, "true");
    }

    #[test]
    fn format_value_bool_false() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let v = format_value(0, &Type::Bool, &empty);
        assert_eq!(v, "false");
    }

    #[test]
    fn format_value_float_with_decimal() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        // 3.25, not 3.14: clippy::approx_constant (deny) rejects near-PI literals.
        let bits = 3.25_f64.to_bits() as i64;
        let v = format_value(bits, &Type::Float, &empty);
        assert!(
            v.contains('.'),
            "float display should contain a decimal point: {v}"
        );
    }

    #[test]
    fn format_value_float_whole_number_gets_dot_zero() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let bits = 1.0_f64.to_bits() as i64;
        let v = format_value(bits, &Type::Float, &empty);
        assert!(v.ends_with(".0"), "whole float should end with .0: {v}");
    }

    // --- format_type_qualified: primitive types ---

    #[test]
    fn format_type_qualified_int() {
        let s = format_type_qualified(&Type::Int);
        assert_eq!(s, "primitives/Int");
    }

    #[test]
    fn format_type_qualified_bool() {
        let s = format_type_qualified(&Type::Bool);
        assert_eq!(s, "primitives/Bool");
    }

    #[test]
    fn format_type_qualified_string() {
        let s = format_type_qualified(&Type::String);
        assert_eq!(s, "primitives/String");
    }

    #[test]
    fn format_type_qualified_float() {
        let s = format_type_qualified(&Type::Float);
        assert_eq!(s, "primitives/Float");
    }

    #[test]
    fn format_type_qualified_fn() {
        let ty = Type::Fn(vec![Type::Int, Type::Bool], Box::new(Type::String));
        let s = format_type_qualified(&ty);
        assert_eq!(s, "(Fn [primitives/Int primitives/Bool] primitives/String)");
    }

    // --- format_result_value: `:Type value` prefix ---

    #[test]
    fn format_result_value_int() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let s = format_result_value(42, &Type::Int, &empty);
        assert_eq!(s, ":primitives/Int 42");
    }

    #[test]
    fn format_result_value_bool_true() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let s = format_result_value(1, &Type::Bool, &empty);
        assert_eq!(s, ":primitives/Bool true");
    }

    #[test]
    fn format_result_value_bool_false() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let s = format_result_value(0, &Type::Bool, &empty);
        assert_eq!(s, ":primitives/Bool false");
    }

    #[test]
    fn format_result_value_float() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let bits = 2.5_f64.to_bits() as i64;
        let s = format_result_value(bits, &Type::Float, &empty);
        assert_eq!(s, ":primitives/Float 2.5");
    }

    // --- the scheme line with impl-fixed bindings (s130-src-defects.md §9.1) ---

    fn user_trait(name: &str) -> FQTraitName {
        FQTraitName::new(ModuleFullPath::from("user"), name.into())
    }

    fn bound_on(trait_name: &str, binding: Option<Type>) -> TraitBound {
        TraitBound {
            trait_name: user_trait(trait_name),
            binding,
        }
    }

    fn line(
        type_vars: Vec<TypeId>,
        constraints: Vec<(TypeId, Vec<TraitBound>)>,
        ty: Type,
    ) -> String {
        format_scheme_type(&Scheme {
            type_vars,
            constraints: constraints.into_iter().collect(),
            ty,
        })
    }

    fn opt(arg: Type) -> Type {
        Type::ADT(
            FQTypeName::new(ModuleFullPath::from("user"), "Opt".into()),
            vec![arg],
        )
    }

    // spec: repl/spec/01-display-format.md §1.4 — a binding is written as any
    // type in the line is, and variables are lettered in print order.
    #[test]
    fn impl_fixed_bindings_print_in_their_bounds() {
        let (sigma, alpha) = (900, 17);
        let lookup = |binding| vec![bound_on("Lookup", Some(binding))];
        let bool_fn = |params| Type::Fn(params, Box::new(Type::Bool));
        assert_eq!(
            line(
                vec![sigma],
                vec![(sigma, lookup(Type::Int))],
                bool_fn(vec![Type::Var(sigma)])
            ),
            "(Fn [:(user/Lookup primitives/Int) a] primitives/Bool)"
        );
        assert_eq!(
            line(
                vec![alpha, sigma],
                vec![(sigma, lookup(Type::Var(alpha)))],
                bool_fn(vec![Type::Var(alpha), Type::Var(sigma)])
            ),
            "(Fn [a :(user/Lookup a) b] primitives/Bool)"
        );
        assert_eq!(
            line(
                vec![alpha, sigma],
                vec![(sigma, lookup(Type::Var(alpha)))],
                bool_fn(vec![Type::Var(sigma), Type::Var(alpha)])
            ),
            "(Fn [:(user/Lookup a) b a] primitives/Bool)"
        );
        // A variable that occurs only in a binding is lettered where it prints
        // (Q-0005 answer A: the binding is written).
        let lone = line(
            vec![alpha, sigma],
            vec![(sigma, lookup(Type::Var(alpha)))],
            bool_fn(vec![Type::Var(sigma)]),
        );
        assert_eq!(lone, "(Fn [:(user/Lookup a) b] primitives/Bool)");
        let numbered = lone
            .as_bytes()
            .windows(2)
            .any(|pair| pair[0] == b't' && pair[1].is_ascii_digit());
        assert!(!numbered, "no `t<id>` fallback: {lone}");
    }

    // spec: repl/spec/01-display-format.md §1.4 — a bound variable with no
    // parameter occurrence has its bound written at its first printed
    // occurrence (cell V1).
    #[test]
    fn bound_inside_an_applied_parameter_is_written_once_where_it_prints() {
        let a = 5;
        let disp = vec![(a, vec![bound_on("Disp", None)])];
        assert_eq!(
            line(
                vec![a],
                disp.clone(),
                Type::Fn(
                    vec![opt(Type::Var(a)), opt(Type::Var(a))],
                    Box::new(Type::Int)
                )
            ),
            "(Fn [(user/Opt :user/Disp a) (user/Opt a)] primitives/Int)"
        );
        // Negative: a parameter-position variable keeps today's placement and
        // its other occurrences stay bare.
        assert_eq!(
            line(
                vec![a],
                disp,
                Type::Fn(
                    vec![opt(Type::Var(a)), Type::Var(a)],
                    Box::new(Type::Var(a))
                )
            ),
            "(Fn [(user/Opt a) :user/Disp a] a)"
        );
    }

    // --- format_scheme_display: constrained types ---

    fn bare_bound(trait_name: FQTraitName) -> TraitBound {
        TraitBound {
            trait_name,
            binding: None,
        }
    }

    // spec: spec/03-types.md §3.5.1 — constraint prefix repeated on every occurrence
    #[test]
    fn format_scheme_display_repeats_constraints_on_every_var_occurrence() {
        // The stored `core.num/Num` identity is rendered unchanged on both
        // occurrences; display performs no bare-name re-resolution.
        let var_id = 100;
        let scheme = Scheme {
            type_vars: vec![var_id],
            constraints: HashMap::from([(
                var_id,
                vec![bare_bound(FQTraitName::new(
                    ModuleFullPath::from("core.num"),
                    "Num".into(),
                ))],
            )]),
            ty: Type::Fn(
                vec![Type::Var(var_id), Type::Var(var_id)],
                Box::new(Type::Var(var_id)),
            ),
        };
        let module = ModuleFullPath::from("user");
        let s = format_scheme_display("add", &scheme, &module);
        assert_eq!(s, ":(Fn [:core.num/Num a :core.num/Num a] a) user/add");
    }

    // spec: spec/03-types.md §3.5.1 — multiple constraints repeated on every occurrence
    #[test]
    fn format_scheme_display_repeats_multiple_constraints() {
        // Multiple canonical identities sort by their fully-qualified text.
        let var_id = 100;
        let scheme = Scheme {
            type_vars: vec![var_id],
            constraints: HashMap::from([(
                var_id,
                vec![
                    bare_bound(FQTraitName::new(
                        ModuleFullPath::from("core.num"),
                        "Num".into(),
                    )),
                    bare_bound(FQTraitName::new(
                        ModuleFullPath::from("core.eq"),
                        "Eq".into(),
                    )),
                ],
            )]),
            ty: Type::Fn(
                vec![Type::Var(var_id), Type::Var(var_id)],
                Box::new(Type::Var(var_id)),
            ),
        };
        let module = ModuleFullPath::from("user");
        let s = format_scheme_display("bar", &scheme, &module);
        assert_eq!(
            s,
            ":(Fn [:core.eq/Eq :core.num/Num a :core.eq/Eq :core.num/Num a] a) user/bar"
        );
    }

    // --- format_result: convenience wrapper ---

    #[test]
    fn format_result_delegates_correctly() {
        let s = format_result(99, &Type::Int);
        assert_eq!(s, ":primitives/Int 99");
    }

    // --- ctor_field_types: single-ctor product (S79 Option 3a, FIXME 0319) ---

    use cranelisp_types::{
        CallableOrigin, DefnVariant, Realization, Span, Symbol, TypeDefInfo, Visibility,
    };

    fn install_ctor(
        table: &mut SymbolTable,
        name: &str,
        scheme: Scheme,
        type_name: FQTypeName,
        type_def: Option<Box<TypeDefInfo>>,
        field_count: usize,
        param_names: Vec<Symbol>,
    ) {
        let variant = DefnVariant {
            params: param_names
                .iter()
                .cloned()
                .map(|name| (name, None))
                .collect(),
            body: cranelisp_types::Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
            span: Span::SYNTHETIC,
        };
        let view = cranelisp_types::MonoDefnVariant {
            name: Symbol::from(name),
            params: param_names.clone(),
            body: cranelisp_types::test_support::lenient_from_expr(
                &variant.body,
                &Default::default(),
                &Default::default(),
                &Default::default(),
            ),
            span: Span::SYNTHETIC,
            mode_summary: None,
        };
        table
            .install_concrete(
                Symbol::from(name),
                scheme,
                param_names,
                None,
                0,
                CallableOrigin::Ctor {
                    type_name,
                    tag: 0,
                    field_count,
                    type_def,
                },
                Realization::Body { view, code: None },
                Some(variant),
                Vec::new(),
                Visibility::Private,
            )
            .expect("constructor fixture installs");
    }

    fn point_fqtn() -> FQTypeName {
        FQTypeName {
            module: ModuleFullPath::from("user"),
            name: cranelisp_types::TypeName::from("Point"),
        }
    }

    /// Build a `user` module table holding only a single-constructor product
    /// `Point` whose ctor name == type name. The `Point` key holds a got-slotted
    /// ctor `Def` carrying the field types on its own `scheme` AND a type facet
    /// (`type_def: Some(..)`), exactly as the typechecker registers it (S79
    /// Option 3a). There is no separate `TypeDef` entry.
    fn point_product_tables() -> DashMap<ModuleFullPath, SymbolTable> {
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let mut table = SymbolTable::new(ModuleFullPath::from("user"));
        let info = TypeDefInfo {
            name: point_fqtn(),
            type_params: Vec::new(),
            constructors: vec![Symbol::from("Point")],
        };
        // ctor scheme: (Fn [Int Int] Point)
        let ctor_scheme = Scheme {
            type_vars: Vec::new(),
            constraints: HashMap::new(),
            ty: Type::Fn(
                vec![Type::Int, Type::Int],
                Box::new(Type::ADT(point_fqtn(), Vec::new())),
            ),
        };
        install_ctor(
            &mut table,
            "Point",
            ctor_scheme,
            point_fqtn(),
            Some(Box::new(info)),
            2,
            vec![Symbol::from("x"), Symbol::from("y")],
        );
        tables.insert(ModuleFullPath::from("user"), table);
        tables
    }

    // spec: repl/spec.md §1.5 (line 309) — single-ctor product whose ctor name
    // matches the type name. The `Point` key holds the got-slotted ctor `Def`
    // (with a `type_def: Some(..)` facet); `ctor_field_types` reads its `scheme`
    // exactly like any other ctor — the prior `constructor_scheme` product
    // fallback (FIXME 0302) is retired (S79 Option 3a, FIXME 0319).
    #[test]
    fn ctor_field_types_reads_single_ctor_product_def_scheme() {
        let tables = point_product_tables();
        let fields = ctor_field_types(&point_fqtn(), "Point", &[], &tables).unwrap();
        assert_eq!(
            fields,
            vec![ConcreteType::Int, ConcreteType::Int],
            "single-ctor product field types come off the product ctor Def's scheme"
        );
    }

    // Negative: a multi-ctor type registers each ctor as a distinct `Def`, so
    // the `Def` arm resolves field types for sum ctors too — same arm as the
    // product case (no product special-case remains).
    #[test]
    fn ctor_field_types_reads_distinct_def_for_named_ctor() {
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let mut table = SymbolTable::new(ModuleFullPath::from("user"));
        let fqtn = FQTypeName {
            module: ModuleFullPath::from("user"),
            name: cranelisp_types::TypeName::from("Shape"),
        };
        // ctor `Circle` keyed separately from its type `Shape`.
        let ctor_scheme = Scheme {
            type_vars: Vec::new(),
            constraints: HashMap::new(),
            ty: Type::Fn(
                vec![Type::Float],
                Box::new(Type::ADT(fqtn.clone(), Vec::new())),
            ),
        };
        install_ctor(
            &mut table,
            "Circle",
            ctor_scheme,
            fqtn.clone(),
            None,
            1,
            Vec::new(),
        );
        tables.insert(ModuleFullPath::from("user"), table);
        let fields = ctor_field_types(&fqtn, "Circle", &[], &tables).unwrap();
        assert_eq!(fields, vec![ConcreteType::Float]);
    }

    // --- Root C (FIXME 0321): product-ctor value display ---

    // spec: repl/spec.md §1.5 — a single-ctor product type's `name` key is its
    // ctor `Def` carrying the `type_def` facet, NOT a `ModuleEntry::TypeDef`.
    // `lookup_type_def_from_tables` (the "entry as a type" reader) MUST extract
    // the facet for products too — else a product VALUE falls through to the raw
    // pointer fallback in `format_adt_value` (`:user/Point <rawptr>`) instead of
    // `(Point 3 4)`. Guards the Root-C value-display regression.
    #[test]
    fn lookup_type_def_resolves_product_ctor_facet() {
        let tables = point_product_tables();
        let info = lookup_type_def_from_tables(&point_fqtn(), &tables)
            .expect("a product type resolves via its ctor Def's type_def facet");
        assert_eq!(info.name, point_fqtn());
        assert_eq!(info.constructors, vec![Symbol::from("Point")]);
        // The product ctor's name matches the type name → `format_ctor_display`
        // suppresses the redundant dot, yielding bare `Point` not `Point.Point`.
        assert_eq!(format_ctor_display("Point", "Point", &info), "Point");
    }

    // --- One-word single-constructor ADTs are heap values (D4) ---

    /// Build a `user` module table holding a single-constructor, single-field
    /// ADT `(deftype {name} ({name} [:{field} v]))` — the shape
    /// `cranelisp_types::value_layout` admits, which is nonetheless a heap
    /// object at runtime.
    fn one_field_tables(name: &str, field_ty: Type) -> DashMap<ModuleFullPath, SymbolTable> {
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let mut table = SymbolTable::new(ModuleFullPath::from("user"));
        let fqtn = FQTypeName {
            module: ModuleFullPath::from("user"),
            name: cranelisp_types::TypeName::from(name),
        };
        let info = TypeDefInfo {
            name: fqtn.clone(),
            type_params: Vec::new(),
            constructors: vec![Symbol::from(name)],
        };
        let ctor_scheme = Scheme {
            type_vars: Vec::new(),
            constraints: HashMap::new(),
            ty: Type::Fn(
                vec![field_ty],
                Box::new(Type::ADT(fqtn.clone(), Vec::new())),
            ),
        };
        install_ctor(
            &mut table,
            name,
            ctor_scheme,
            fqtn.clone(),
            Some(Box::new(info)),
            1,
            vec![Symbol::from("v")],
        );
        tables.insert(ModuleFullPath::from("user"), table);
        tables
    }

    fn adt_ty(name: &str) -> Type {
        Type::ADT(
            FQTypeName {
                module: ModuleFullPath::from("user"),
                name: cranelisp_types::TypeName::from(name),
            },
            Vec::new(),
        )
    }

    /// A heap ADT object with tag 0 and one field word, laid out as the
    /// intrinsics lays out `HeapAdt`. The word to display is its base address.
    fn one_field_heap_object(field: i64) -> Vec<i64> {
        let word = std::mem::size_of::<i64>();
        let mut object = vec![0_i64; HeapAdt::field_offset(1) as usize / word];
        object[HeapAdt::TAG_OFFSET as usize / word] = 0;
        object[HeapAdt::field_offset(0) as usize / word] = field;
        object
    }

    // spec: repl/spec.md §1.5 — a one-word single-constructor ADT is a heap
    // value: the display reads its field from the object, so it renders
    // `(Box 99)`, never the address as the field.
    #[test]
    fn format_result_value_one_field_int_reads_heap_field() {
        let tables = one_field_tables("Box", Type::Int);
        let object = one_field_heap_object(99);
        let s = format_result_value(object.as_ptr() as i64, &adt_ty("Box"), &tables);
        assert_eq!(s, ":user/Box (Box 99)");
    }

    // spec: spec/12-runtime.md §12.9 — a single `:Float` field is read from the
    // heap object, not reinterpreted from the pointer's bits.
    #[test]
    fn format_result_value_one_field_float_reads_heap_field() {
        let tables = one_field_tables("F", Type::Float);
        let object = one_field_heap_object(2.5_f64.to_bits() as i64);
        let s = format_result_value(object.as_ptr() as i64, &adt_ty("F"), &tables);
        assert_eq!(s, ":user/F (F 2.5)");
    }

    // spec: repl/spec.md §1.5 — a single `:Bool` field renders the stored
    // field; `false` discriminates a display that reads the non-zero pointer.
    #[test]
    fn format_result_value_one_field_bool_reads_heap_field() {
        let tables = one_field_tables("B", Type::Bool);
        let object = one_field_heap_object(0);
        let s = format_result_value(object.as_ptr() as i64, &adt_ty("B"), &tables);
        assert_eq!(s, ":user/B (B false)");
    }

    // spec: repl/spec.md §1.5 — the same heap value nested as a field renders
    // its constructor form through `format_field_value`.
    #[test]
    fn format_field_value_one_field_nested_reads_heap_field() {
        let tables = one_field_tables("Box", Type::Int);
        let object = one_field_heap_object(5);
        let s = format_field_value(object.as_ptr() as i64, &adt_ty("Box"), &tables);
        assert_eq!(s, "(Box 5)");
    }

    // --- Field types follow declared parameters (defect 1062, row D-1) ---

    const PARAM_A: TypeId = 7001;
    const PARAM_B: TypeId = 7002;

    fn user_fqtn(name: &str) -> FQTypeName {
        FQTypeName::new(
            ModuleFullPath::from("user"),
            cranelisp_types::TypeName::from(name),
        )
    }

    fn install_type(table: &mut SymbolTable, name: &str, ctors: &[&str]) {
        table
            .install_binding(
                Symbol::from(name),
                cranelisp_types::Binding::new(
                    cranelisp_types::Decl::Type(cranelisp_types::TypeRecord::Defined {
                        info: TypeDefInfo {
                            name: user_fqtn(name),
                            type_params: vec![Symbol::from("a"), Symbol::from("b")],
                            constructors: ctors.iter().map(|c| Symbol::from(*c)).collect(),
                        },
                        docstring: None,
                    }),
                    Visibility::Private,
                ),
            )
            .expect("type fixture installs");
    }

    /// `(deftype (name a b) (ctor [fields…]))` in `user`, registered through
    /// the one ADT derivation (`build_adt_entries`), with its fields typed over
    /// the declared parameters `a` and `b`.
    fn two_param_tables(
        name: &str,
        ctor: &str,
        fields: Vec<Type>,
    ) -> DashMap<ModuleFullPath, SymbolTable> {
        let spec = cranelisp_types::AdtCtorSpec::new(
            Symbol::from(ctor),
            fields
                .into_iter()
                .enumerate()
                .map(|(i, ty)| cranelisp_types::FieldInfo {
                    name: Symbol::from(format!("f{i}").as_str()),
                    ty,
                })
                .collect(),
            None,
        );
        let entries = cranelisp_types::build_adt_entries::<()>(
            &user_fqtn(name),
            &[Symbol::from("a"), Symbol::from("b")],
            &[PARAM_A, PARAM_B],
            None,
            &[spec],
            Visibility::Private,
        );
        let mut table = SymbolTable::new(ModuleFullPath::from("user"));
        for (key, entry) in entries {
            match entry {
                cranelisp_types::AdtEntrySpec::Binding(binding) => {
                    table.install_binding(key, binding).expect("type installs");
                }
                cranelisp_types::AdtEntrySpec::Callable(spec) => table
                    .install_template(
                        key,
                        spec.scheme,
                        spec.param_names,
                        spec.docstring,
                        0,
                        spec.origin,
                        cranelisp_types::TemplateBody::Synth(spec.synth),
                        cranelisp_types::TemplateKind::Parametric,
                        Vec::new(),
                        spec.visibility,
                    )
                    .expect("generic constructor installs"),
            }
        }
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        tables.insert(ModuleFullPath::from("user"), table);
        tables
    }

    fn heap_object(fields: &[i64]) -> Vec<i64> {
        let word = std::mem::size_of::<i64>();
        let mut object = vec![0_i64; HeapAdt::field_offset(fields.len()) as usize / word];
        for (i, field) in fields.iter().enumerate() {
            object[HeapAdt::field_offset(i) as usize / word] = *field;
        }
        object
    }

    // spec: spec/12-runtime.md §12.9.1 — `(deftype (P a b) (MkP [:b y :a x]))`
    // at `(P Int Bool)`: the first field is a `Bool` and the second an `Int`.
    // Pairing arguments by first appearance in the fields would render
    // `(P.MkP 1 true)`.
    #[test]
    fn heap_value_fields_follow_declared_parameter_order() {
        let tables = two_param_tables("P", "MkP", vec![Type::Var(PARAM_B), Type::Var(PARAM_A)]);
        let object = heap_object(&[1, 2000]);
        let ty = Type::ADT(user_fqtn("P"), vec![Type::Int, Type::Bool]);
        assert_eq!(
            format_value(object.as_ptr() as i64, &ty, &tables),
            "(P.MkP true 2000)"
        );
    }

    // spec: spec/12-runtime.md §12.9.1 — a parameter no field mentions:
    // `(deftype (Ph a b) (Mk [:b v]))` at `(Ph String Int)` has an `Int` field.
    // First-appearance pairing reads it as a `String`.
    #[test]
    fn heap_value_field_of_second_parameter_when_first_is_unused() {
        let tables = two_param_tables("Ph", "Mk", vec![Type::Var(PARAM_B)]);
        let object = heap_object(&[42]);
        let ty = Type::ADT(user_fqtn("Ph"), vec![Type::String, Type::Int]);
        assert_eq!(
            format_value(object.as_ptr() as i64, &ty, &tables),
            "(Ph.Mk 42)"
        );
    }

    // spec: spec/12-runtime.md §12.9.1 — the in-order control.
    #[test]
    fn heap_value_fields_in_declared_order_control() {
        let tables = two_param_tables("Q", "MkQ", vec![Type::Var(PARAM_A), Type::Var(PARAM_B)]);
        let object = heap_object(&[2000, 0]);
        let ty = Type::ADT(user_fqtn("Q"), vec![Type::Int, Type::Bool]);
        assert_eq!(
            format_value(object.as_ptr() as i64, &ty, &tables),
            "(Q.MkQ 2000 false)"
        );
    }

    // A residual type argument has no field types: the display names the
    // refusal and never guesses a field type.
    #[test]
    fn heap_value_with_residual_type_argument_renders_refusal_marker() {
        let tables = two_param_tables("P", "MkP", vec![Type::Var(PARAM_B)]);
        let object = heap_object(&[42]);
        let ty = Type::ADT(user_fqtn("P"), vec![Type::Int, Type::Var(99)]);
        let shown = format_value(object.as_ptr() as i64, &ty, &tables);
        assert!(
            shown.starts_with("(P.MkP <field types unavailable:") && !shown.contains("42"),
            "{shown}"
        );
    }

    // spec: repl/spec.md §1.5, §1.5.1 — a residual argument the constructor's
    // fields do not mention leaves them readable: `(P Int b)` with an `a`
    // field shows its `Int`.
    #[test]
    fn heap_value_field_of_concrete_parameter_beside_residual_one_is_read() {
        let tables = two_param_tables("P", "MkP", vec![Type::Var(PARAM_A)]);
        let object = heap_object(&[42]);
        let ty = Type::ADT(user_fqtn("P"), vec![Type::Int, Type::Var(99)]);
        assert_eq!(
            format_value(object.as_ptr() as i64, &ty, &tables),
            "(P.MkP 42)"
        );
    }

    // spec: spec/03-types.md §3.11 — a field whose own type holds a residual,
    // nested inside an argument, is still refused, never guessed.
    #[test]
    fn heap_value_field_with_nested_residual_type_renders_refusal_marker() {
        let tables = two_param_tables("P", "MkP", vec![Type::Var(PARAM_A)]);
        let object = heap_object(&[0]);
        let vec_of_residual = Type::ADT(
            FQTypeName::new(
                ModuleFullPath::from("primitives"),
                cranelisp_types::TypeName::from("Vec"),
            ),
            vec![Type::Var(99)],
        );
        let ty = Type::ADT(user_fqtn("P"), vec![vec_of_residual, Type::Int]);
        let shown = format_value(object.as_ptr() as i64, &ty, &tables);
        assert!(
            shown.starts_with("(P.MkP <field types unavailable:") && !shown.contains("[]"),
            "{shown}"
        );
    }

    // --- Display markers (defect 1109) ---

    fn io_ty() -> Type {
        Type::ADT(
            FQTypeName::new(
                ModuleFullPath::from("primitives"),
                cranelisp_types::TypeName::from("IO"),
            ),
            vec![Type::Int],
        )
    }

    // spec: spec/12-runtime.md §12.9.1 — a function value is `#closure`,
    // at the top level and as a field.
    #[test]
    fn function_value_displays_closure_marker() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let ty = Type::Fn(vec![Type::Int], Box::new(Type::Int));
        assert_eq!(format_value(0, &ty, &empty), "#closure");
        assert_eq!(
            format_result_value(0, &ty, &empty),
            ":(Fn [primitives/Int] primitives/Int) #closure"
        );
    }

    // spec: spec/12-runtime.md §12.9.1 — a nested `IO` value is `#io`, decided
    // from its type before any constructor-table read: the word is not read.
    #[test]
    fn io_value_displays_io_marker_without_reading_the_word() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        assert_eq!(format_value(0x1234, &io_ty(), &empty), "#io");
    }

    // spec: spec/12-runtime.md §12.9.1 — the marker holds inside a field, and
    // the top-level document takes its value from the same classifier.
    #[test]
    fn io_field_and_top_level_share_the_marker() {
        let tables = two_param_tables("P", "MkP", vec![Type::Var(PARAM_A)]);
        let object = heap_object(&[0x1234]);
        let ty = Type::ADT(user_fqtn("P"), vec![io_ty(), Type::Int]);
        assert_eq!(
            format_result_value(object.as_ptr() as i64, &ty, &tables),
            ":(user/P (primitives/IO primitives/Int) primitives/Int) (P.MkP #io)"
        );
    }

    // --- A user type named `Vec` is not the built-in vector (D-3) ---

    // spec: repl/spec.md §1.5 — `(deftype Vec Empty Full)`: a user type whose
    // name is `Vec` displays its own constructors.
    #[test]
    fn user_type_named_vec_displays_its_constructor() {
        let tables = tables_with_adt(&user(), "Vec", &[("Empty", 0), ("Full", 0)]);
        assert_eq!(
            format_value(1, &Type::ADT(user_fqtn("Vec"), Vec::new()), &tables),
            "Vec.Full"
        );
    }

    // Control: the built-in `primitives/Vec` still renders as a vector. An
    // empty vector is a block like any other.
    #[test]
    fn builtin_vec_displays_as_vector() {
        let empty: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let ty = Type::ADT(
            FQTypeName::new(
                ModuleFullPath::from("primitives"),
                cranelisp_types::TypeName::from("Vec"),
            ),
            vec![Type::Int],
        );
        let vec = vec_runtime::vec_new(0).into_raw();
        assert_eq!(format_value(vec, &ty, &empty), "[]");
        vec_runtime::vec_drop_scalar(vec);
    }

    // --- The type's case decides tag or block (design/int/sum-type-words.md §2) ---

    use crate::result_owner::test_support::tables_with_adt;

    fn user() -> ModuleFullPath {
        ModuleFullPath::from("user")
    }

    fn user_ty(name: &str) -> Type {
        Type::ADT(user_fqtn(name), Vec::new())
    }

    /// `(deftype (name a) …)` in `user` with `ctors` as `(name, Int field
    /// count)`, registered through the one ADT derivation. Its constructors
    /// are generic templates, which take no GOT slot, so the type may have
    /// over 1,024 of them. `a` is unused; display it at `(name Int)`.
    fn wide_tables(name: &str, ctors: &[(String, usize)]) -> DashMap<ModuleFullPath, SymbolTable> {
        let specs: Vec<_> = ctors
            .iter()
            .map(|(ctor, fields)| {
                cranelisp_types::AdtCtorSpec::new(
                    Symbol::from(ctor.as_str()),
                    (0..*fields)
                        .map(|i| cranelisp_types::FieldInfo {
                            name: Symbol::from(format!("f{i}").as_str()),
                            ty: Type::Int,
                        })
                        .collect(),
                    None,
                )
            })
            .collect();
        let entries = cranelisp_types::build_adt_entries::<()>(
            &user_fqtn(name),
            &[Symbol::from("a")],
            &[PARAM_A],
            None,
            &specs,
            Visibility::Private,
        );
        let mut table = SymbolTable::new(user());
        for (key, entry) in entries {
            match entry {
                cranelisp_types::AdtEntrySpec::Binding(binding) => {
                    table.install_binding(key, binding).expect("type installs");
                }
                cranelisp_types::AdtEntrySpec::Callable(spec) => table
                    .install_template(
                        key,
                        spec.scheme,
                        spec.param_names,
                        spec.docstring,
                        0,
                        spec.origin,
                        cranelisp_types::TemplateBody::Synth(spec.synth),
                        cranelisp_types::TemplateKind::Parametric,
                        Vec::new(),
                        spec.visibility,
                    )
                    .expect("constructor installs"),
            }
        }
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        tables.insert(user(), table);
        tables
    }

    // spec: spec/12-runtime.md §12.9.1 — a type of field-less constructors
    // only holds every value as its tag, with no bound: tag 1,024 names its
    // constructor. Control: tag 1,023.
    #[test]
    fn tags_value_at_1024_displays_its_constructor() {
        let ctors: Vec<_> = (0..=1024).map(|i| (format!("C{i}"), 0)).collect();
        let tables = wide_tables("Wide", &ctors);
        let ty = Type::ADT(user_fqtn("Wide"), vec![Type::Int]);
        assert_eq!(format_value(1024, &ty, &tables), "Wide.C1024");
        assert_eq!(format_value(1023, &ty, &tables), "Wide.C1023");
    }

    // spec: spec/12-runtime.md §12.9.1 — under `Blocks` a field-less
    // constructor is a block with no fields, read through its stored tag.
    #[test]
    fn blocks_fieldless_block_displays_type_dot_ctor() {
        let mut ctors: Vec<_> = (0..1024).map(|i| (format!("F{i}"), 1)).collect();
        ctors.push(("Bare".to_string(), 0));
        let tables = wide_tables("Big", &ctors);
        let mut object = heap_object(&[]);
        object[HeapAdt::TAG_OFFSET as usize / std::mem::size_of::<i64>()] = 1024;
        assert_eq!(
            format_value(
                object.as_ptr() as i64,
                &Type::ADT(user_fqtn("Big"), vec![Type::Int]),
                &tables
            ),
            "Big.Bare"
        );
    }

    // spec: spec/12-runtime.md §12.9.1 — a `TagOrBlock` type: a tag names its
    // field-less constructor; a block is read through its stored tag.
    #[test]
    fn tag_or_block_tag_and_block_display_as_before() {
        let tables = tables_with_adt(&user(), "Shape", &[("Nil", 0), ("Box", 1)]);
        assert_eq!(format_value(0, &user_ty("Shape"), &tables), "Shape.Nil");
        let mut object = heap_object(&[7]);
        object[HeapAdt::TAG_OFFSET as usize / std::mem::size_of::<i64>()] = 1;
        assert_eq!(
            format_value(object.as_ptr() as i64, &user_ty("Shape"), &tables),
            "(Shape.Box 7)"
        );
    }

    // spec: spec/12-runtime.md §12.9.1 — a type with no case recorded in its
    // own module renders a marker naming it; the word is not read (an
    // unmapped address would fault if it were).
    #[test]
    fn refused_case_renders_the_marker_and_reads_no_word() {
        let mut table = SymbolTable::new(user());
        install_type(&mut table, "Ghost", &["Boo"]);
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        tables.insert(user(), table);
        assert_eq!(
            format_value(0x10, &user_ty("Ghost"), &tables),
            "<unrecorded-type:user/Ghost>"
        );
        assert_eq!(
            format_value(0x10, &user_ty("Ghost"), &DashMap::<_, SymbolTable>::new()),
            "<unrecorded-type:user/Ghost>"
        );
    }
}
