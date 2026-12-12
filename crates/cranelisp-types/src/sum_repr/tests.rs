use super::*;
use crate::{
    AdtCtorSpec, AdtEntrySpec, DefnVariant, Expr, FieldInfo, ModuleFullPath, Span, Symbol,
    SynthSpec, TemplateBody, TemplateKind, Type, TypeName, Visibility, build_adt_entries,
};

const M: &str = "m";

fn shapes(field_counts: &[usize]) -> Vec<CtorShape> {
    field_counts
        .iter()
        .enumerate()
        .map(|(tag, &field_count)| CtorShape {
            tag: tag as u64,
            field_count,
        })
        .collect()
}

/// Field counts of `fieldless` field-less constructors followed by one
/// constructor with a field.
fn fieldless_then_one_with_a_field(fieldless: usize) -> Vec<usize> {
    let mut counts = vec![0; fieldless];
    counts.push(1);
    counts
}

fn fq(name: &str) -> FQTypeName {
    FQTypeName::new(ModuleFullPath::from(M), TypeName::from(name))
}

/// A table holding the type `name` as `build_adt_entries` records it: one
/// constructor per element of `field_counts`, named `C0`, `C1`, … unless the
/// type is a product, whose sole constructor takes the type's name. The type
/// has one parameter, so every constructor is recorded as a template.
fn table_with(name: &str, field_counts: &[usize], product: bool) -> SymbolTable {
    let ctors: Vec<AdtCtorSpec> = field_counts
        .iter()
        .enumerate()
        .map(|(position, &count)| {
            let ctor_name = if product {
                name.to_owned()
            } else {
                format!("C{position}")
            };
            let fields = (0..count)
                .map(|field| FieldInfo {
                    name: Symbol::from(format!("f{field}")),
                    ty: Type::Var(0),
                })
                .collect();
            AdtCtorSpec::new(Symbol::from(ctor_name), fields, None)
        })
        .collect();
    let mut table = SymbolTable::new(ModuleFullPath::from(M));
    for (key, entry) in build_adt_entries::<()>(
        &fq(name),
        &[Symbol::from("a")],
        &[0],
        None,
        &ctors,
        Visibility::Public,
    ) {
        match entry {
            AdtEntrySpec::Callable(spec) => table
                .install_template(
                    key,
                    spec.scheme,
                    spec.param_names,
                    None,
                    0,
                    spec.origin,
                    TemplateBody::Synth(spec.synth),
                    TemplateKind::Parametric,
                    Vec::new(),
                    spec.visibility,
                )
                .unwrap(),
            AdtEntrySpec::Binding(binding) => {
                table.install_binding(key, binding).unwrap();
            }
        }
    }
    table
}

/// Copies the constructor recorded at `from_key` in `from` to `key` in `to`.
fn copy_ctor(to: &mut SymbolTable, key: &str, from: &SymbolTable, from_key: &str) {
    let callable = from.get(from_key).unwrap().callable().unwrap();
    to.install_template(
        Symbol::from(key),
        callable.arm.scheme.clone(),
        Vec::new(),
        None,
        0,
        callable.origin.clone(),
        TemplateBody::Synth(SynthSpec {
            variant: DefnVariant {
                params: Vec::new(),
                body: Expr::IntLit {
                    value: 0,
                    span: Span::SYNTHETIC,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            },
        }),
        TemplateKind::Parametric,
        Vec::new(),
        Visibility::Public,
    )
    .unwrap();
}

// --- The derivation's cases ---

// spec: spec/appendix-c-nfr.md §C.6.2 — an all-nullary sum type holds every constructor as a tag, without a bound
#[test]
fn fieldless_constructors_only_are_tags_at_any_count() {
    assert_eq!(derive(&shapes(&[0]), 1024), SumRepr::Tags);
    assert_eq!(derive(&shapes(&vec![0; 5000]), 1024), SumRepr::Tags);
    assert_eq!(derive(&shapes(&[0, 0]), 0), SumRepr::Tags);
}

// spec: spec/12-runtime.md §12.1.4 — constructors with fields are blocks
#[test]
fn constructors_with_fields_only_are_blocks_under_every_limit() {
    for limit in [0, 1, 1024, u64::MAX] {
        assert_eq!(derive(&shapes(&[1, 2, 3]), limit), SumRepr::Blocks);
    }
    assert_eq!(derive(&[], 1024), SumRepr::Blocks);
}

// spec: spec/appendix-c-nfr.md §C.6.2 — nullary tags that all fit the inline range are held as tags
#[test]
fn both_kinds_within_the_limit_are_tag_or_block() {
    assert_eq!(derive(&shapes(&[0, 2]), 1024), SumRepr::TagOrBlock);
    assert_eq!(derive(&shapes(&[2, 0]), 1024), SumRepr::TagOrBlock);
}

// --- The policy boundary ---

// spec: design/arch/interfaces.md §Sum-type representation — the case turns at the private inline limit, whatever its value
// spec: spec/appendix-c-nfr.md §C.6.2 — a nullary tag within the inline range is held as a tag
#[test]
fn the_highest_fieldless_tag_decides_at_the_limit() {
    for limit in [1usize, 2, 7, 1024] {
        // Highest field-less tag is `limit - 1`: fits.
        assert_eq!(
            derive(
                &shapes(&fieldless_then_one_with_a_field(limit)),
                limit as u64
            ),
            SumRepr::TagOrBlock,
            "limit {limit}"
        );
        // Highest field-less tag is `limit`: does not fit.
        assert_eq!(
            derive(
                &shapes(&fieldless_then_one_with_a_field(limit + 1)),
                limit as u64
            ),
            SumRepr::Blocks,
            "limit {limit}"
        );
    }
}

// spec: design/arch/interfaces.md §Sum-type representation — the inline limit is one private policy, read as a parameter
#[test]
fn a_limit_of_zero_holds_no_type_with_both_kinds_inline() {
    assert_eq!(derive(&shapes(&[0, 1]), 0), SumRepr::Blocks);
}

// spec: spec/appendix-c-nfr.md §C.6.2 — only a nullary constructor's tag is compared with the inline range
#[test]
fn a_constructor_with_fields_past_the_limit_does_not_count() {
    // Field-less tags 0 and 1; constructors with fields at 2..=9. A count of
    // constructors would exceed the limit of 2; the field-less tags do not.
    let mut counts = vec![0, 0];
    counts.extend([1; 8]);
    assert_eq!(derive(&shapes(&counts), 2), SumRepr::TagOrBlock);
}

// spec: spec/appendix-c-nfr.md §C.6.2 — one nullary tag outside the range holds every constructor as a block
#[test]
fn one_fieldless_tag_past_the_limit_is_enough_wherever_it_sits() {
    // The field-less constructor is last, after constructors with fields.
    assert_eq!(derive(&shapes(&[1, 1, 1, 0]), 3), SumRepr::Blocks);
    assert_eq!(derive(&shapes(&[1, 1, 1, 0]), 4), SumRepr::TagOrBlock);
    // A low field-less tag after a high one does not lower the highest.
    let unordered = [
        CtorShape {
            tag: 9,
            field_count: 0,
        },
        CtorShape {
            tag: 0,
            field_count: 0,
        },
        CtorShape {
            tag: 1,
            field_count: 1,
        },
    ];
    assert_eq!(derive(&unordered, 9), SumRepr::Blocks);
    assert_eq!(derive(&unordered, 10), SumRepr::TagOrBlock);
}

// --- The three questions ---

// spec: spec/appendix-c-nfr.md §C.6.2 — an all-nullary type has no inline-range bound
#[test]
fn a_tags_word_is_a_tag_even_at_and_past_the_bound() {
    for word in [0, 1023, 1024, 5000, u64::MAX] {
        assert_eq!(SumRepr::Tags.classify(word), SumWord::Tag(word));
    }
}

// spec: spec/appendix-c-nfr.md §C.6.2 — in the block representation a nullary constructor is a block
#[test]
fn a_blocks_word_is_a_block_even_when_small() {
    for word in [0, 1, 1023, 1024, 0x7000_0000_0000] {
        assert_eq!(SumRepr::Blocks.classify(word), SumWord::Block);
    }
}

// spec: design/arch/interfaces.md §Sum-type representation — only TagOrBlock compares the word
#[test]
fn a_tag_or_block_word_splits_at_the_bound() {
    let bound = SumRepr::TagOrBlock.tag_bound().unwrap();
    assert_eq!(SumRepr::TagOrBlock.classify(0), SumWord::Tag(0));
    assert_eq!(
        SumRepr::TagOrBlock.classify(bound - 1),
        SumWord::Tag(bound - 1)
    );
    assert_eq!(SumRepr::TagOrBlock.classify(bound), SumWord::Block);
    assert_eq!(SumRepr::TagOrBlock.classify(u64::MAX), SumWord::Block);
}

// spec: design/arch/interfaces.md §Sum-type representation — tag_bound() exists for TagOrBlock alone
#[test]
fn only_tag_or_block_has_a_bound() {
    assert_eq!(SumRepr::Tags.tag_bound(), None);
    assert_eq!(SumRepr::Blocks.tag_bound(), None);
    assert_eq!(SumRepr::TagOrBlock.tag_bound(), Some(BLOCK_BASE_FLOOR));
}

// spec: spec/appendix-c-nfr.md §C.6.2 — a nullary constructor is a tag unless the type is held as blocks
#[test]
fn a_fieldless_constructor_is_a_tag_unless_the_type_is_blocks() {
    assert!(SumRepr::Tags.fieldless_is_tag());
    assert!(SumRepr::TagOrBlock.fieldless_is_tag());
    assert!(!SumRepr::Blocks.fieldless_is_tag());
}

// spec: design/arch/platform-interface.md §5.5.2 — a schema entry carries its type's case as SumRepr::code
#[test]
fn codes_are_the_persisted_numbers_and_round_trip() {
    assert_eq!(SumRepr::Tags.code(), 0);
    assert_eq!(SumRepr::Blocks.code(), 1);
    assert_eq!(SumRepr::TagOrBlock.code(), 2);
    for repr in [SumRepr::Tags, SumRepr::Blocks, SumRepr::TagOrBlock] {
        assert_eq!(SumRepr::from_code(repr.code()), Some(repr));
    }
    assert_eq!(SumRepr::from_code(3), None);
    assert_eq!(SumRepr::from_code(u8::MAX), None);
}

// --- From a table ---

// spec: design/arch/interfaces.md §Sum-type representation — sum_repr derives the case from the recorded constructors
#[test]
fn a_recorded_type_takes_its_case_from_its_constructors() {
    assert_eq!(
        sum_repr(&table_with("Colour", &[0, 0, 0], false), &fq("Colour")),
        Some(SumRepr::Tags)
    );
    assert_eq!(
        sum_repr(&table_with("Maybe", &[1, 0], false), &fq("Maybe")),
        Some(SumRepr::TagOrBlock)
    );
    assert_eq!(
        sum_repr(&table_with("Pair", &[1, 2], false), &fq("Pair")),
        Some(SumRepr::Blocks)
    );
}

// spec: spec/12-runtime.md §12.1.4 — a product is a block
#[test]
fn a_product_is_blocks() {
    assert_eq!(
        sum_repr(&table_with("Point", &[2], true), &fq("Point")),
        Some(SumRepr::Blocks)
    );
}

// spec: spec/appendix-c-nfr.md §C.6.2 — a type whose nullary tags do not all fit is held as blocks
#[test]
fn a_recorded_type_whose_fieldless_tags_do_not_fit_is_blocks() {
    // The shape of `tests/generic_ctor_tag_threshold.rs`: field-less
    // constructors C0 to C1024, then one with a field. One fewer field-less
    // constructor is the fitting control.
    let fits = table_with("Fits", &fieldless_then_one_with_a_field(1024), false);
    assert_eq!(sum_repr(&fits, &fq("Fits")), Some(SumRepr::TagOrBlock));
    let wide = table_with("Wide", &fieldless_then_one_with_a_field(1025), false);
    assert_eq!(sum_repr(&wide, &fq("Wide")), Some(SumRepr::Blocks));
}

// spec: design/arch/interfaces.md §Sum-type representation — None is a refusal, never a default
#[test]
fn an_absent_type_is_refused() {
    let table = table_with("Maybe", &[1, 0], false);
    assert_eq!(sum_repr(&table, &fq("Other")), None);
    // A constructor's key is not a type.
    assert_eq!(sum_repr(&table, &fq("Maybe.C0")), None);
}

// spec: design/arch/interfaces.md §Sum-type representation — the case is read from the table of the type's own module
#[test]
fn another_modules_table_is_refused() {
    let table = table_with("Maybe", &[1, 0], false);
    let elsewhere = FQTypeName::new(ModuleFullPath::from("other"), TypeName::from("Maybe"));
    assert_eq!(sum_repr(&table, &elsewhere), None);
}

// spec: design/arch/interfaces.md §Sum-type representation — None is a refusal, never a default
#[test]
fn a_type_with_an_absent_constructor_is_refused() {
    // The type names C0 and C1; only C0, which has a field, is recorded.
    // Answering from C0 alone would say `Blocks`.
    let full = table_with("Maybe", &[1, 0], false);
    let mut partial = SymbolTable::new(ModuleFullPath::from(M));
    partial
        .install_binding(Symbol::from("Maybe"), full.get("Maybe").unwrap().clone())
        .unwrap();
    copy_ctor(&mut partial, "Maybe.C0", &full, "Maybe.C0");
    assert_eq!(sum_repr(&partial, &fq("Maybe")), None);
}

// spec: design/arch/interfaces.md §Sum-type representation — None is a refusal, never a default
#[test]
fn a_constructor_key_holding_another_types_constructor_is_refused() {
    // `Maybe` names C0 and C1, but the entry at `Maybe.C1` is a constructor
    // of `Other`.
    let full = table_with("Maybe", &[1, 0], false);
    let other = table_with("Other", &[0, 0], false);
    let mut mixed_up = SymbolTable::new(ModuleFullPath::from(M));
    mixed_up
        .install_binding(Symbol::from("Maybe"), full.get("Maybe").unwrap().clone())
        .unwrap();
    copy_ctor(&mut mixed_up, "Maybe.C0", &full, "Maybe.C0");
    copy_ctor(&mut mixed_up, "Maybe.C1", &other, "Other.C1");
    assert_eq!(sum_repr(&mixed_up, &fq("Maybe")), None);
}

// --- The runtime-known list ---

// spec: design/arch/interfaces.md §Sum-type representation — SLIST_REPR serves Rust code that builds macros/SList without a table
#[test]
fn the_list_holds_its_empty_case_as_a_tag() {
    assert_eq!(SLIST_REPR, SumRepr::TagOrBlock);
    assert_eq!(
        SLIST_REPR.classify(TAG_SNIL as u64),
        SumWord::Tag(TAG_SNIL as u64)
    );
}

// --- The runtime-known option ---

// spec: design/arch/interfaces.md §Sum-type representation — OPTION_REPR serves Rust code that builds primitives/Option without a table
#[test]
fn the_option_holds_none_as_a_tag_and_some_as_a_block() {
    assert_eq!(OPTION_REPR, SumRepr::TagOrBlock);
    assert!(OPTION_REPR.fieldless_is_tag());
    assert_eq!(
        OPTION_REPR.classify(TAG_NONE as u64),
        SumWord::Tag(TAG_NONE as u64)
    );
}

// spec: spec/12-runtime.md §12.1.4 — tags are assigned from 0 in definition order
#[test]
fn the_option_tags_are_the_registered_positions() {
    // `None` then `Some`, as the binary's bootstrap lists them.
    assert_eq!(TAG_NONE, 0);
    assert_eq!(TAG_SOME, 1);
}
