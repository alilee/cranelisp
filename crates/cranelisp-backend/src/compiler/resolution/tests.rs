// Unit tests for the resolution-adjacent symbol-naming primitives.
//
// **S110 W3:** the resolver-family tests (`resolve_got_target_*`,
// `resolve_vec_query_primitive_*`, `resolve_extern_target_*`,
// `resolve_platform_effect_target_*`, `resolve_poll_effect_target_*`, and their
// `ModuleEntry`-fixture helpers) were DELETED with the resolvers they exercised
// (`backend-keyed-consumer.md` §4/§5 — the backend no longer resolves names; it
// keyed-reads the `resolved_target` carrier). What remains pins the two
// surviving symbol-naming primitives: the per-mono-instance discriminator used
// for inner-fn body names (0347) and closure drop-glue names (0350).

use super::*;

fn closure_drop_glue_name(disc: &str, span: Span) -> String {
    local_function_name(LocalFunction::ClosureCaptureGlue { disc, span })
}

fn curry_drop_glue_name(disc: &str, span: Span) -> String {
    local_function_name(LocalFunction::CurryCaptureGlue { disc, span })
}

// ── inner-fn name discriminator (FIXME 0347 defect 1) ────────────────────

// spec: design/arch/fixmes/0347 — span-derived inner-fn names
//   (`__lambda_…`, `__wrap_…`) MUST be uniquified per monomorphic instance
//   of the enclosing fn, else N mono copies collide on one symbol.
#[test]
fn inner_fn_discriminator_uniquifies_per_mono_instance() {
    use cranelisp_types::Symbol;
    // Two monomorphic instances of one source fn carry distinct mangled
    // names; the discriminator must differ so a shared lambda span yields
    // distinct symbols.
    let a = inner_fn_discriminator_for(Some(&Symbol::from("reduce$Int+Vec")));
    let b = inner_fn_discriminator_for(Some(&Symbol::from("reduce$Float+Vec")));
    assert_ne!(
        a, b,
        "distinct mono instances must yield distinct discriminators"
    );

    // The composed lambda names (the actual collision surface) differ.
    let span = (305usize, 312usize);
    let lambda = |disc: &str| {
        local_function_name(LocalFunction::Lambda {
            disc,
            span: cranelisp_types::Span::new(span.0 as u32, span.1 as u32),
        })
    };
    let name_a = lambda(&a);
    let name_b = lambda(&b);
    assert_ne!(
        name_a, name_b,
        "two mono copies of one lambda span must emit distinct symbols \
         (else the 2nd define_function collides)"
    );

    // Escaping: $/+ become `_` + hex, leaving a clean Cranelift symbol.
    assert_eq!(a, "reduce_24Int_2bVec__");

    // No enclosing fn (top-level expr / nested-lambda inner compiler): empty
    // prefix — the span alone disambiguates within that scope.
    assert_eq!(inner_fn_discriminator_for(None), "");
}

// spec: spec/01-lexical.md §1.4.1 + spec/04-expressions.md §4.5.1 — symbol
//   names admit `-`, `_`, `?`, `!`, so two concrete instances of one template
//   can differ only in characters a lossy sanitizer collapses; each instance's
//   inner fn must still get its own symbol (S122 C-B).
#[test]
fn inner_fn_discriminator_separates_names_differing_only_in_escaped_chars() {
    use cranelisp_types::{Span, Symbol};
    let disc = |name: &str| inner_fn_discriminator_for(Some(&Symbol::from(name)));

    // The QA pair: concrete-signature keys differing only in `-` versus `_`.
    assert_ne!(
        disc("(user/f [user/A-B] primitives/Int)"),
        disc("(user/f [user/A_B] primitives/Int)"),
    );

    // Adversarial spellings: symbol constituents, a literal that spells an
    // escape image, a literal terminator, and non-ASCII. Every composed symbol
    // must be distinct, including against the empty (no enclosing fn) prefix.
    let names = [
        "A-B", "A_B", "A?B", "A!B", "A.B", "A/B", "AB", "A__B", "A_2dB", "A_2d", "A-", "A_", "A",
        "Aé", "A_c3_a9",
    ];
    let span = Span::new(114, 123);
    let mut composed: Vec<String> = names
        .iter()
        .map(|n| closure_drop_glue_name(&disc(n), span))
        .collect();
    let no_enclosing_fn = inner_fn_discriminator_for(None);
    composed.push(closure_drop_glue_name(&no_enclosing_fn, span));
    for (i, a) in composed.iter().enumerate() {
        for b in &composed[i + 1..] {
            assert_ne!(a, b, "collapsed inner-fn symbol");
        }
    }

    // The image stays a plain Cranelift symbol.
    for n in names {
        let d = disc(n);
        assert!(
            d.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'),
            "discriminator must be a clean symbol: {d:?}"
        );
    }
}

// ── drop-glue naming identity (S111 R6 §4.4 — the ONE consolidated test) ──
//
// Calls the PRODUCTION naming function (`local_function_name`, through the
// two local shorthands above), NOT an inline `format!`
// re-composition (the A.4 caveat: a `format!` drift in the production fn must
// FAIL this test, so it must exercise the real fn). Pins the two invariants the
// FIXME 0350 (closure) / ledger-25 (curry) defect class needs:
//   (1) distinct monos ⇒ distinct glue (different `inner_fn_discriminator` ⇒
//       different name, so the 2nd mono's `define_function` does not collide);
//   (2) one create-gate's two arms ⇒ one glue (same disc+span ⇒ the SAME name,
//       so the `emit_capture_dec_glue` `get_name` idempotency skip dedups them).

// spec: design/arch/fixmes/0350 (closure) + spec/12-runtime.md §12.3.1 — a
// closure and its capture drop glue are one object with one identity.
#[test]
fn drop_glue_naming_identity_span_keyed_mirrors() {
    use cranelisp_types::{Span, Symbol};
    // Two mono instances of one source fn — the shape that collided on the
    // lambda body name in 0347 and the drop-glue name in 0350 / ledger-25.
    let a = inner_fn_discriminator_for(Some(&Symbol::from("apply$Int+Vec")));
    let b = inner_fn_discriminator_for(Some(&Symbol::from("apply$Float+Vec")));
    assert_ne!(a, b, "distinct monos must yield distinct discriminators");
    let span = Span::new(2004, 2022);

    // (1) distinct monos ⇒ distinct glue, for BOTH span-keyed kinds.
    assert_ne!(
        closure_drop_glue_name(&a, span),
        closure_drop_glue_name(&b, span),
        "closure: two mono copies at one span must emit distinct drop-glue symbols"
    );
    assert_ne!(
        curry_drop_glue_name(&a, span),
        curry_drop_glue_name(&b, span),
        "curry: two mono copies at one span (differing capture categories) must \
         emit distinct glue names — a collision mis-drops captures"
    );

    // The drop-glue name shares the lambda body's discriminator scheme so the
    // (body, drop-glue) pair stay paired per mono instance.
    assert!(
        closure_drop_glue_name(&a, span).contains(&a),
        "closure glue must carry the discriminator (wrapper-identity keying)"
    );
    assert!(
        curry_drop_glue_name(&b, span).contains(&b),
        "curry glue must carry the discriminator (wrapper-identity keying)"
    );

    // (2) one create-gate's two arms (same disc+span) ⇒ one glue name — the
    // idempotency the `get_name` skip dedups on.
    assert_eq!(
        closure_drop_glue_name(&a, span),
        closure_drop_glue_name(&a, span),
        "same mono+span must produce one stable closure glue name (idempotency)"
    );
    assert_eq!(
        curry_drop_glue_name(&a, span),
        curry_drop_glue_name(&a, span),
        "same mono+span must produce one stable curry glue name (idempotency)"
    );

    // No enclosing fn: empty prefix, span alone disambiguates — the pre-0350
    // behaviour for top-level / nested-lambda scopes is preserved.
    let none = inner_fn_discriminator_for(None);
    assert_eq!(none, "");
    assert_eq!(
        closure_drop_glue_name(&none, span),
        "__cranelisp_local$closureglue0_4_20044_2022"
    );
}

// The ADT drop-glue INSTANTIATION-identity battery that lived here is DELETED
// with its subject (S118 slice S6, §8): `adt_drop_glue_name` /
// `adt_instantiation_mangle` / `escape_symbol` were the naming half of the
// SECOND named-glue identity home, and a second identity scheme for one concept
// is the state arch ruling 10 exists to prevent. The two claims the battery
// carried — glue identity keys on the FULL concrete instantiation (module + type
// name + concrete args), and distinct spellings never collide — are now
// properties of the types-owned `drop_glue_symbol_name` and are pinned there:
// `drop_glue::tests::glue_identity_discriminates_module_name_and_concrete_args`.

// ── R4 — the GOT data-symbol mint (S115 W3 change-set 4) ─────────────────
//
// `design/arch/safety-invariants.md` §4 R4 ("every mangle semantic-identity →
// symbol is injective, or additionally disambiguator-keyed"); census in
// `design/backend/s115-carrier-and-rc-sweep.md` §4, where `got_data_symbol_name`
// is the ONE backend-facing OWED-witness.
//
// TWO facts are pinned here, and only one of them is closable inside this crate:
//
// 1. **P7 agreement (closed).** The scheme's canonical home is
//    `cranelisp_types::got_data_symbol_name` (relocated DOWN at S76 so it is not
//    duplicated). The backend REFERENCES the symbol; **int DEFINES** it off the
//    types-owned fn. A backend-local second body is a definer/consumer
//    divergence channel — verified the hard way during this change-set: escaping
//    the path here alone made every cross-module call fail with
//    `can't resolve symbol __cranelisp_got_compare_dord` and the whole stdlib
//    stopped loading. This cell is that fence.
// 2. **Injectivity (CLOSED S119, FIXME 0748).** The types-owned mint now
//    escapes injectively (`_`→`__`, `.`→`_d`, `-`→`_h`, `_u{cp:06x}`
//    catch-all; alphanumerics fixed points; `_entry` outside the image). The
//    fix landed at the types home exactly because a one-sided change here
//    breaks the definer/consumer agreement (see 1).

// spec: design/arch/principles/07-single-source-of-truth.md — the GOT
// data-symbol scheme has ONE home (`cranelisp_types::got_data_symbol_name`); the
// backend's `got_data_symbol_name` is a forward, never a second body. A
// divergence breaks every cross-module GOT-indirect call at link time (the
// consumer emits a relocation against a name the definer never registers).
#[test]
fn got_data_symbol_name_agrees_with_the_types_owned_home() {
    use cranelisp_types::ModuleFullPath;
    for path in [
        "",
        "user",
        "prelude",
        "primitives",
        "compare.ord",
        "fn.option.test",
        "a.b",
        "a_b",
        "a-b",
        "my-lib.sub_mod.deep",
    ] {
        let m = ModuleFullPath::from(path);
        assert_eq!(
            got_data_symbol_name(&m),
            cranelisp_types::got_data_symbol_name(&m),
            "backend and types MUST mint the identical GOT data symbol for {path:?} \
             — the backend references what int defines"
        );
    }
}

// spec: design/arch/safety-invariants.md §4 R4 — the pinned link-time ABI names.
// `__cranelisp_got_primitives` is an `export_name` LITERAL in
// `cranelisp-primitives/src/lib.rs`, so this mint must agree with it exactly;
// any future injectivity fix (FIXME 0748) must keep purely-alphanumeric paths as
// fixed points or move that literal in the same change-set.
#[test]
fn got_data_symbol_name_matches_the_pinned_link_time_abi_literals() {
    use cranelisp_types::ModuleFullPath;
    assert_eq!(
        got_data_symbol_name(&ModuleFullPath::from("primitives")),
        "__cranelisp_got_primitives",
        "must match the `export_name` literal in cranelisp-primitives"
    );
    for path in ["prelude", "user", "macros"] {
        assert_eq!(
            got_data_symbol_name(&ModuleFullPath::from(path)),
            format!("__cranelisp_got_{path}")
        );
    }
    assert_eq!(
        got_data_symbol_name(&ModuleFullPath::from("")),
        "__cranelisp_got__entry"
    );
}

// spec: design/arch/safety-invariants.md §4 R4 — the R4 witness, INVERTED at
// S119 (FIXME 0748 fixed at the types home): the injective escape mints
// DISTINCT GOT slab data symbols for `a.b` and `a_b`. The types-side
// round-trip battery (`cranelisp-types/src/module/tests.rs`) carries the
// full injectivity argument; this cell is the backend-visible fence.
#[test]
fn got_data_symbol_name_collision_is_the_owed_r4_witness() {
    use cranelisp_types::ModuleFullPath;
    assert_ne!(
        got_data_symbol_name(&ModuleFullPath::from("a.b")),
        got_data_symbol_name(&ModuleFullPath::from("a_b")),
        "R4 (FIXME 0748, fixed S119): two distinct modules must never share \
         one GOT slab data symbol"
    );
}

// ── local function names and the import declaration (compile-to-module §19.4) ──

/// Decode a local function name into its tag and components, or `None` when
/// it is not one. The inverse of the encoding `local_function_name` documents.
fn decode(name: &str) -> Option<(String, Vec<String>)> {
    let rest = name.strip_prefix(LOCAL_FUNCTION_MARKER)?;
    let tag_end = rest
        .find(|c: char| c.is_ascii_digit())
        .unwrap_or(rest.len());
    let (tag, mut rest) = rest.split_at(tag_end);
    let mut parts = Vec::new();
    while !rest.is_empty() {
        let (len, after) = rest.split_once('_')?;
        let len: usize = len.parse().ok()?;
        parts.push(after.get(..len)?.to_string());
        rest = &after[len..];
    }
    Some((tag.to_string(), parts))
}

/// One input of every kind, over adversarial labels and discriminators.
fn every_kind<'a>(texts: &'a [&'a str], span: Span) -> Vec<LocalFunction<'a>> {
    let mut all = Vec::new();
    for &a in texts {
        all.push(LocalFunction::Target(a));
        all.push(LocalFunction::VecElemAdapter { glue: a });
        for &disc in texts {
            all.push(LocalFunction::ValueWrapper {
                target: a,
                disc,
                span,
            });
            all.push(LocalFunction::TraitMethodValueWrapper {
                target: a,
                disc,
                span,
            });
            all.push(LocalFunction::CurryWrapper {
                target: a,
                disc,
                span,
            });
        }
        let disc = a;
        all.extend([
            LocalFunction::Lambda { disc, span },
            LocalFunction::DependentThunk { disc, span },
            LocalFunction::LaunchContinuation { disc, span },
            LocalFunction::ParContinuation { disc, span },
            LocalFunction::ClosureCaptureGlue { disc, span },
            LocalFunction::CurryCaptureGlue { disc, span },
            LocalFunction::DependentThunkGlue { disc, span },
            LocalFunction::PollStateGlue { disc, span },
        ]);
    }
    all.push(LocalFunction::VecElemInc { guarded: true });
    all.push(LocalFunction::VecElemInc { guarded: false });
    all
}

// spec: design/backend/compile-to-module.md §19.4, §19.5 (injective naming) —
// a unit label spelled exactly like a synthesised wrapper's or lambda's name
// is given a name distinct from those bodies'. Control: an ordinary label.
#[test]
fn a_label_spelled_like_a_synthesised_body_gets_its_own_name() {
    let span = Span::new(10, 12);
    let wrapper = local_function_name(LocalFunction::ValueWrapper {
        target: "f",
        disc: "",
        span,
    });
    let lambda = local_function_name(LocalFunction::Lambda { disc: "", span });
    // The spellings the backend used before §19.4, which a user could write.
    let old_wrapper = "__wrap_f_10_12__";
    let old_lambda = "__lambda_10_12__";
    for label in [wrapper.as_str(), lambda.as_str(), old_wrapper, old_lambda] {
        let named = local_function_name(LocalFunction::Target(label));
        assert_ne!(named, wrapper, "label {label:?} collides with the wrapper");
        assert_ne!(named, lambda, "label {label:?} collides with the lambda");
    }
    assert_eq!(
        local_function_name(LocalFunction::Target("f")),
        "__cranelisp_local$fn1_f",
        "an ordinary label"
    );
}

// spec: design/backend/compile-to-module.md §19.4 — the encoding decodes to
// exactly its input, so distinct inputs never share a name, whatever a label
// contains (digits, `_`, `$`, the marker itself).
#[test]
fn local_function_names_decode_to_their_input() {
    let texts = [
        "",
        "f",
        "1",
        "1_f",
        "f1_",
        "_",
        "__",
        "$",
        "a$b",
        "f$overload-arm$0",
        "1_a1_b",
        LOCAL_FUNCTION_MARKER,
        "__cranelisp_local$fn1_f",
        "é",
        "reduce_24Int_2bVec__",
    ];
    let span = Span::new(3, 45);
    let inputs = every_kind(&texts, span);
    let mut seen = std::collections::HashMap::new();
    for input in &inputs {
        let name = local_function_name(*input);
        let (tag, parts) = decode(&name).unwrap_or_else(|| panic!("{name:?} decodes"));
        assert!(tag.chars().all(|c| c.is_ascii_lowercase()), "{name:?}");
        assert!(!parts.is_empty(), "{name:?} has components");
        if let Some(other) = seen.insert(name.clone(), *input) {
            panic!("{other:?} and {input:?} share the name {name:?}");
        }
    }
}

// spec: design/backend/compile-to-module.md §19.4, §19.5 (import names) — no
// in-tree import name begins with the local marker: the intrinsics catalog,
// the primitive keys imported by name, the trace accessors, `runtime/dealloc`.
#[test]
fn no_in_tree_import_name_carries_the_local_marker() {
    let mut names: Vec<&str> = cranelisp_intrinsics::intrinsics_table()
        .iter()
        .map(|entry| entry.name)
        .collect();
    names.extend(crate::compiler::apply::EXTERN_PRIMITIVES);
    names.extend(crate::compiler::apply::VEC_PRIMITIVES);
    names.extend(["discover-tests", "runtime/dealloc"]);
    assert!(names.len() > 40, "the census reads the catalogs: {names:?}");
    let marked: Vec<&&str> = names
        .iter()
        .filter(|name| name.starts_with(LOCAL_FUNCTION_MARKER))
        .collect();
    assert!(marked.is_empty(), "imports carrying the marker: {marked:?}");
}

fn object_module() -> cranelift_object::ObjectModule {
    crate::test_support::make_object_module()
}

fn word_signature(module: &impl Module) -> Signature {
    use cranelift::prelude::{AbiParam, types};
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
    sig
}

fn refusal(result: Result<FuncId, CranelispError>) -> String {
    match result {
        Ok(id) => panic!("the import is refused; it declared {id:?}"),
        Err(CranelispError::CodegenError { message, .. }) => message,
        Err(other) => panic!("a codegen error: {other:?}"),
    }
}

// spec: design/backend/compile-to-module.md §19.4, §19.5 (import names) — a
// platform-chosen name carrying the marker is refused at the import
// declaration, naming the import, before anything is declared.
#[test]
fn an_import_carrying_the_local_marker_is_refused_naming_it() {
    let mut module = object_module();
    let sig = word_signature(&module);
    let planted = local_function_name(LocalFunction::Target("f"));
    let message = refusal(declare_import(&mut module, &planted, &sig, Span::SYNTHETIC));
    assert!(message.contains(&planted), "names the import: {message}");
    assert!(
        module.get_name(&planted).is_none(),
        "nothing is declared under the refused name"
    );
}

// spec: design/backend/compile-to-module.md §19.4, §19.5 (the linkage check's
// detection proof) — a local function planted under an import's name before
// the import is declared makes the import declaration refuse, naming it.
#[test]
fn an_import_resolving_to_a_local_function_is_refused() {
    let mut module = object_module();
    let sig = word_signature(&module);
    module
        .declare_function("discover-tests", Linkage::Local, &sig)
        .expect("plant a local under the import's name");
    let message = refusal(declare_import(
        &mut module,
        "discover-tests",
        &sig,
        Span::SYNTHETIC,
    ));
    assert!(
        message.contains("discover-tests"),
        "names the import: {message}"
    );
    assert!(message.contains("defines"), "says it is local: {message}");
}

// spec: design/backend/compile-to-module.md §19.5 — the linkage check's
// silent leg: every import of a normal unit passes, the whole catalog
// included, and a repeated import is the same declaration.
#[test]
fn every_import_of_a_normal_unit_passes_the_import_declaration() {
    let mut module = object_module();
    crate::jit::declare_intrinsics_generic(&mut module).expect("the catalog imports");
    let sig = word_signature(&module);
    let first = declare_import(&mut module, "discover-tests", &sig, Span::SYNTHETIC)
        .expect("a host import");
    let again = declare_import(&mut module, "discover-tests", &sig, Span::SYNTHETIC)
        .expect("the same import again");
    assert_eq!(first, again);
    assert_eq!(
        module.declarations().get_function_decl(first).linkage,
        Linkage::Import
    );
}
