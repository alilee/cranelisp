// Match expression codegen.
//
// compile_match, compile_constructor_pattern
//
// Ring 1: supports data constructors with field bindings and
// mixed nullary/data ADT discrimination.

use cranelift::prelude::*;
use cranelift_module::Module;

use cranelisp_types::{
    CranelispError, ErrorLocation, MonoExpr, MonoMatchArm, Pattern, Span, SumRepr, Symbol,
};

use crate::heap;
use cranelisp_intrinsics::alloc::HeapAdt;

use super::context::keying_drift_at;
use super::ownership_plan::Intro;
use super::{FnCompiler, MatchContext};

/// The trap that ends a match's fallthrough block. Compile-time
/// exhaustiveness makes the block unreachable for an accepted program;
/// reaching it is a defect, which ends the process on its signal
/// (`design/backend/backend.md` §7.4; spec §6.5.3, §12.7.8).
const MATCH_FALLTHROUGH: TrapCode = TrapCode::unwrap_user(1);

impl<'a, M: Module, C, L> FnCompiler<'a, M, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    // --- Match expression ---

    /// Compile a match. The match owns the scrutinee value
    /// (`uniform-counting.md` §4): a variable pattern's binder takes it, a
    /// constructor arm duplicates each used field and then drops it, and a
    /// nullary or wildcard arm drops it at entry.
    pub(crate) fn compile_match(
        &mut self,
        node: &MonoExpr,
        scrutinee: &MonoExpr,
        arms: &[MonoMatchArm],
    ) -> Result<Value, CranelispError> {
        let key = crate::compiler::ownership_plan::node_key(node);
        let saved_tail = self.in_tail_position;
        self.in_tail_position = false;
        let scrut_val = self.compile_expr(scrutinee)?;
        let scrut_ty = self.counted_type(scrutinee);

        let merge_block = self.builder.create_block();
        self.builder.append_block_param(merge_block, types::I64);

        let fallthrough_block = self.builder.create_block();

        let mut arm_blocks: Vec<Block> = Vec::new();
        for _ in arms {
            arm_blocks.push(self.builder.create_block());
        }

        if arms.is_empty() {
            self.builder.ins().jump(fallthrough_block, &[]);
        } else {
            self.builder.ins().jump(arm_blocks[0], &[]);
        }

        for (i, arm) in arms.iter().enumerate() {
            let next_block = if i + 1 < arms.len() {
                arm_blocks[i + 1]
            } else {
                fallthrough_block
            };

            self.builder.switch_to_block(arm_blocks[i]);
            self.builder.seal_block(arm_blocks[i]);

            match &arm.pattern {
                Pattern::Wildcard { .. } => {
                    self.emit_typed_rc_dec(scrut_val, &scrut_ty)?;
                    self.enter_arm(key, i)?;
                    self.in_tail_position = saved_tail;
                    let body_val = self.compile_expr(&arm.body)?;
                    self.builder.ins().jump(merge_block, &[body_val]);
                }
                Pattern::Var { name, .. } => {
                    self.enter_arm(key, i)?;
                    self.push_scope();
                    self.bind_binder(
                        Intro::Arm {
                            node: key,
                            arm: i,
                            slot: 0,
                        },
                        name,
                        scrut_val,
                        scrut_ty.clone(),
                    )?;
                    self.in_tail_position = saved_tail;
                    let body_val = self.compile_expr(&arm.body)?;
                    self.pop_scope();
                    self.builder.ins().jump(merge_block, &[body_val]);
                }
                Pattern::Constructor {
                    name,
                    bindings,
                    span: pattern_span,
                } => {
                    let match_ctx = MatchContext {
                        scrut_val,
                        scrut_type: scrut_ty.clone(),
                        next_block,
                        merge_block,
                        saved_tail,
                        match_node: key,
                        arm: i,
                    };
                    let ctor_name = Symbol::from(name.to_string());
                    self.compile_constructor_pattern(
                        &ctor_name,
                        bindings,
                        arm.resolved_ctor.as_ref(),
                        &match_ctx,
                        &arm.body,
                        *pattern_span,
                    )?;
                }
            }
        }

        // Every arm's test failed. The trap ends the process, so the block
        // owes no release.
        self.builder.switch_to_block(fallthrough_block);
        self.builder.seal_block(fallthrough_block);
        self.builder.ins().trap(MATCH_FALLTHROUGH);

        self.builder.switch_to_block(merge_block);
        self.builder.seal_block(merge_block);
        Ok(self.builder.block_params(merge_block)[0])
    }

    /// The plan's arm-entry drops, once the arm has taken the scrutinee.
    fn enter_arm(&mut self, node: usize, arm: usize) -> Result<(), CranelispError> {
        self.emit_scrutinee_drops(node)?;
        self.emit_entry_drops(node, arm)
    }

    /// Compile a constructor pattern arm.
    ///
    /// Supports both nullary constructors (bare i64 tags) and data constructors
    /// with field bindings (heap-allocated values).
    fn compile_constructor_pattern(
        &mut self,
        name: &Symbol,
        bindings: &[Symbol],
        resolved_ctor: Option<&cranelisp_types::FQSymbol>,
        match_ctx: &MatchContext,
        body: &MonoExpr,
        span: Span,
    ) -> Result<(), CranelispError> {
        // **Pattern position gets exactly ONE resolver (S109 W1.2, §10.3).** The
        // arm's `resolved_ctor` is typecheck's STORAGE identity for this pattern
        // ctor (canonical `Type.Ctor` for a sum ctor; the type-name key for a
        // product; carried from `pattern_ctors`). Read the `Def` DIRECTLY under
        // that key — NO name resolution, NO import-chain walk, NO DashMap-order
        // global fallback. This is the DC-11 cure: a scrutinee-directed
        // same-named ctor resolves to exactly the candidate typecheck picked,
        // run-to-run deterministically, instead of `lookup_constructor`'s
        // context-free re-resolution (arbitrary-iteration wrong-tag / `match
        // failed` nondeterminism).
        // W3 (S19 delete — `backend-keyed-consumer.md` §4/§5): the former
        // `None`-arm `lookup_constructor` fallback is DELETED. Since W0.b
        // typecheck is the SOLE mono-view producer and populates `resolved_ctor`
        // for EVERY codegen-reached ctor pattern — user `defn` bodies via the
        // `pattern_ctors` sidecar (S109 §10), synthesised accessor bodies
        // directly at synthesis (`Span::SYNTHETIC`, structurally outside
        // span-keyed transport). A `None` here is therefore keying drift, not a
        // legitimate lenient body — fail LOUDLY (Principle 18; Rev-2
        // no-soft-fallback: no resolver remains to fall back to).
        let fq = resolved_ctor.ok_or_else(|| CranelispError::CodegenError {
            message: format!(
                "pattern constructor '{name}' reached codegen with no resolved_ctor \
                 carrier (typecheck keying drift; every ctor pattern carries its \
                 storage identity post-W0.b)"
            ),
            location: ErrorLocation::from_span(span),
        })?;
        let scrut_type = match_ctx.scrut_type.to_type();
        let (fqtn, ctor_info) =
            self.ctx
                .pattern_ctor_meta(fq, Some(&scrut_type), span, &self.census)?;
        let _type_def =
            self.ctx
                .lookup_type_def(&fqtn)
                .ok_or_else(|| CranelispError::CodegenError {
                    message: format!("unknown type: {fqtn}"),
                    location: ErrorLocation::from_span(span),
                })?;

        let tag = ctor_info.tag;
        let repr = self.ctx.sum_repr_at(&fqtn, span)?;
        if ctor_info.fields.is_empty() && bindings.is_empty() {
            return self.compile_nullary_pattern(tag, repr, match_ctx, body);
        }
        let field_types = self
            .ctx
            .ctor_field_types(fq, Some(&scrut_type), span, &self.census)?;
        if field_types.is_empty() || bindings.len() != field_types.len() {
            return Err(CranelispError::CodegenError {
                message: format!(
                    "constructor '{name}' has {} fields but pattern has {} bindings",
                    field_types.len(),
                    bindings.len()
                ),
                location: ErrorLocation::from_span(span),
            });
        }
        if repr == SumRepr::Tags {
            return Err(keying_drift_at(
                span,
                format!(
                    "pattern constructor '{name}' has fields, but its type '{fqtn}' holds \
                     field-less constructors only"
                ),
            ));
        }
        self.compile_data_pattern(tag, repr, bindings, &field_types, match_ctx, body)
    }

    /// Compile a field-less constructor pattern. A word held as a tag is
    /// compared with the tag, after a pre-test when the case holds either. A
    /// word held as a block is matched by its stored tag, and the arm releases
    /// it, as every arm releases its scrutinee (uniform counting §4).
    fn compile_nullary_pattern(
        &mut self,
        tag: usize,
        repr: SumRepr,
        match_ctx: &MatchContext,
        body: &MonoExpr,
    ) -> Result<(), CranelispError> {
        if repr.fieldless_is_tag() {
            let body_block = self.builder.create_block();
            if let Some(bound) = repr.tag_bound() {
                // The word is a tag only below the bound.
                let bound = self.builder.ins().iconst(types::I64, bound as i64);
                let is_tag =
                    self.builder
                        .ins()
                        .icmp(IntCC::UnsignedLessThan, match_ctx.scrut_val, bound);

                let tag_check_block = self.builder.create_block();
                self.builder
                    .ins()
                    .brif(is_tag, tag_check_block, &[], match_ctx.next_block, &[]);

                self.builder.switch_to_block(tag_check_block);
                self.builder.seal_block(tag_check_block);
            }
            let tag_val = self.builder.ins().iconst(types::I64, tag as i64);
            let cmp = self
                .builder
                .ins()
                .icmp(IntCC::Equal, match_ctx.scrut_val, tag_val);
            self.builder
                .ins()
                .brif(cmp, body_block, &[], match_ctx.next_block, &[]);
            self.builder.switch_to_block(body_block);
            self.builder.seal_block(body_block);
        } else {
            let body_block = self.emit_data_pattern_tag_check(tag, repr, match_ctx);
            self.builder.switch_to_block(body_block);
            self.builder.seal_block(body_block);
            self.emit_typed_rc_dec(match_ctx.scrut_val, &match_ctx.scrut_type)?;
        }

        self.enter_arm(match_ctx.match_node, match_ctx.arm)?;
        self.in_tail_position = match_ctx.saved_tail;
        let body_val = self.compile_expr(body)?;
        self.builder.ins().jump(match_ctx.merge_block, &[body_val]);
        Ok(())
    }

    /// Compile a data constructor pattern (heap-allocated, with field bindings).
    fn compile_data_pattern(
        &mut self,
        tag: usize,
        repr: SumRepr,
        bindings: &[Symbol],
        field_types: &[cranelisp_types::ConcreteType],
        match_ctx: &MatchContext,
        body: &MonoExpr,
    ) -> Result<(), CranelispError> {
        let body_block = self.emit_data_pattern_tag_check(tag, repr, match_ctx);

        self.builder.switch_to_block(body_block);
        self.builder.seal_block(body_block);

        // Duplicate each used heap field out of the scrutinee, then drop the
        // scrutinee: the arm's binders now own their fields (§4).
        let field_vals = self.load_data_pattern_fields(bindings, match_ctx);
        for (slot, &field_val) in field_vals.iter().enumerate() {
            let intro = Intro::Arm {
                node: match_ctx.match_node,
                arm: match_ctx.arm,
                slot,
            };
            if self.field_is_used(intro) {
                self.emit_dup(field_val, &field_types[slot])?;
            }
        }
        self.emit_typed_rc_dec(match_ctx.scrut_val, &match_ctx.scrut_type)?;
        self.enter_arm(match_ctx.match_node, match_ctx.arm)?;

        self.push_scope();
        for (slot, (binding_name, field_val)) in bindings.iter().zip(field_vals).enumerate() {
            let ty = field_types[slot].clone();
            self.bind_field_binder(
                Intro::Arm {
                    node: match_ctx.match_node,
                    arm: match_ctx.arm,
                    slot,
                },
                binding_name,
                field_val,
                ty,
            )?;
        }

        self.in_tail_position = match_ctx.saved_tail;
        let body_val = self.compile_expr(body)?;
        self.pop_scope();
        self.builder.ins().jump(match_ctx.merge_block, &[body_val]);
        Ok(())
    }

    /// Emit the block pre-test the case needs and the stored-tag comparison
    /// for a pattern matched by its stored tag. Returns the body block.
    fn emit_data_pattern_tag_check(
        &mut self,
        tag: usize,
        repr: SumRepr,
        match_ctx: &MatchContext,
    ) -> Block {
        let tag_check_block = self.builder.create_block();
        let body_block = self.builder.create_block();

        if let Some(bound) = repr.tag_bound() {
            // The word is a block only at or above the bound.
            let bound = self.builder.ins().iconst(types::I64, bound as i64);
            let is_heap = self.builder.ins().icmp(
                IntCC::UnsignedGreaterThanOrEqual,
                match_ctx.scrut_val,
                bound,
            );

            self.builder
                .ins()
                .brif(is_heap, tag_check_block, &[], match_ctx.next_block, &[]);
        } else {
            // Every word of the type is a block.
            self.builder.ins().jump(tag_check_block, &[]);
        }

        // Load tag from heap object and compare.
        self.builder.switch_to_block(tag_check_block);
        self.builder.seal_block(tag_check_block);

        let heap_tag = heap::heap_load(&mut self.builder, match_ctx.scrut_val, HeapAdt::TAG_OFFSET); // tag: i64
        let expected_tag = self.builder.ins().iconst(types::I64, tag as i64);
        let cmp = self
            .builder
            .ins()
            .icmp(IntCC::Equal, heap_tag, expected_tag);
        self.builder
            .ins()
            .brif(cmp, body_block, &[], match_ctx.next_block, &[]);

        body_block
    }

    /// Load the fields a data pattern binds from the scrutinee's heap object.
    fn load_data_pattern_fields(
        &mut self,
        bindings: &[Symbol],
        match_ctx: &MatchContext,
    ) -> Vec<Value> {
        (0..bindings.len())
            .map(|i| {
                heap::heap_load(
                    &mut self.builder,
                    match_ctx.scrut_val,
                    HeapAdt::field_offset(i),
                )
            })
            .collect()
    }
}

#[cfg(test)]
mod fallthrough_trap_tests;

#[cfg(test)]
mod synthetic_scrutinee_tests;

#[cfg(test)]
mod sum_case_tests;

#[cfg(test)]
mod tests {
    // Relocated crate-root tests (FIXME 0495 step 1); harness via
    // `crate::test_support`. Verbatim bodies from the former `src/tests.rs`.
    use crate::test_support::*;

    // spec: 12-runtime §12.1.4 — data constructor heap layout [tag | fields]
    #[test]
    fn test_compile_adt_data_constructor() {
        // Expression: (Some 42)
        let some_span = Span::new(0, 10);
        let expr = Expr::Apply {
            callee: Box::new(Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("Some"),
                span: Span::new(1, 5),
                resolved_call: None,
                inferred_type: None,
            }),
            args: vec![Expr::IntLit {
                value: 42,
                span: Span::new(6, 8),
                inferred_type: None,
            }],
            span: some_span,
            resolved_call: None,
            inferred_type: None,
        };

        // W1 (KC-W0-6): the S3/S4 ctor `Apply` now reads the callee Var's carrier.
        // `option_type_tables` stores `Some` bare in `main`, so the storage FQ is
        // `main/Some` — `ctor_meta_at` reads the Constructor Def there.
        let mut check = empty_check();
        check.resolved_targets.insert(
            Span::new(1, 5),
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from("main"),
                symbol: Symbol::from("Some"),
            },
        );
        let tables = option_type_tables();

        let result = test_compile_and_run(&expr, &check, &tables);
        assert!(result.is_ok(), "ADT constructor should compile: {result:?}");
        let ptr = result.unwrap();
        assert!(ptr > 1024, "expected heap pointer, got {ptr}");

        // Verify the heap layout: [header(16) | tag(1) | field(42)]
        unsafe {
            let base = ptr as *const u8;
            let tag = *(base.add(16) as *const i64);
            assert_eq!(tag, 1, "tag should be 1 for Some");
            let val = *(base.add(24) as *const i64);
            assert_eq!(val, 42, "field should be 42");
        }

        cranelisp_intrinsics::alloc::heap_dealloc(ptr);
    }

    /// `(match (Some 99) [(Some x) x (None) 0])` with every carrier typecheck
    /// records: the scrutinee's constructor call and both pattern constructors.
    fn some_none_match() -> (Expr, TestCheckResult) {
        use cranelisp_types::{MatchArm, Pattern};

        // (match (Some 99) [(Some x) x (None) 0])
        let some_span = Span::new(10, 20);
        let match_span = Span::new(0, 50);
        let scrutinee = Expr::Apply {
            callee: Box::new(Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("Some"),
                span: Span::new(11, 15),
                resolved_call: None,
                inferred_type: None,
            }),
            args: vec![Expr::IntLit {
                value: 99,
                span: Span::new(16, 18),
                inferred_type: None,
            }],
            span: some_span,
            resolved_call: None,
            inferred_type: None,
        };

        let expr = Expr::Match {
            scrutinee: Box::new(scrutinee),
            arms: vec![
                MatchArm {
                    pattern: Pattern::Constructor {
                        name: cranelisp_types::SymbolRef::new(
                            None,
                            Symbol::from("Some"),
                            cranelisp_types::ReferenceScope::Enclosing,
                        ),
                        bindings: vec![Symbol::from("x")],
                        span: Span::new(22, 30),
                    },
                    body: Expr::Var {
                        scope: cranelisp_types::ReferenceScope::Enclosing,
                        name: Symbol::from("x"),
                        span: Span::new(31, 32),
                        resolved_call: None,
                        inferred_type: None,
                    },
                    span: Span::new(22, 32),
                },
                MatchArm {
                    pattern: Pattern::Constructor {
                        name: cranelisp_types::SymbolRef::new(
                            None,
                            Symbol::from("None"),
                            cranelisp_types::ReferenceScope::Enclosing,
                        ),
                        bindings: vec![],
                        span: Span::new(34, 40),
                    },
                    body: Expr::IntLit {
                        value: 0,
                        span: Span::new(41, 42),
                        inferred_type: None,
                    },
                    span: Span::new(34, 42),
                },
            ],
            span: match_span,
            compiler_generated: false,
            inferred_type: None,
        };

        // W1 (KC-W0-6): the scrutinee `(Some 99)` ctor `Apply` reads the callee Var
        // carrier (`main/Some`, the bare storage key in `option_type_tables`).
        // W3 (KC-W0-6): the S19 `lookup_constructor` fallback is deleted, so each
        // match ARM ctor pattern now REQUIRES a `pattern_ctors` carrier keyed by the
        // pattern span → the ctor's storage FQ (both bare in `main`).
        let mut check = empty_check();
        check.resolved_targets.insert(
            Span::new(11, 15),
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from("main"),
                symbol: Symbol::from("Some"),
            },
        );
        check.pattern_ctors.insert(
            Span::new(22, 30),
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from("main"),
                symbol: Symbol::from("Some"),
            },
        );
        check.pattern_ctors.insert(
            Span::new(34, 40),
            cranelisp_types::FQSymbol {
                module: ModuleFullPath::from("main"),
                symbol: Symbol::from("None"),
            },
        );
        (expr, check)
    }

    // spec: 04-expressions §4.8 — match expression with constructor patterns and field extraction
    #[test]
    fn test_compile_match_with_fields() {
        let (expr, check) = some_none_match();
        let tables = option_type_tables();

        let result = test_compile_and_run(&expr, &check, &tables);
        assert!(
            result.is_ok(),
            "match with fields should compile: {result:?}"
        );
        assert_eq!(result.unwrap(), 99, "match should extract field value");
    }

    // spec: design/backend/backend.md §2 — a constructor pattern that reaches
    // codegen with no resolved_ctor carrier is a located codegen error, never a
    // name-resolved fallback. `test_compile_match_with_fields` is the control.
    #[test]
    fn a_constructor_pattern_with_no_carrier_is_a_codegen_error() {
        let (expr, mut check) = some_none_match();
        let some_pattern = Span::new(22, 30);
        check.pattern_ctors.remove(&some_pattern);
        let tables = option_type_tables();

        match test_compile_and_run(&expr, &check, &tables) {
            Err(CranelispError::CodegenError { message, location }) => {
                assert!(
                    message.contains("pattern constructor 'Some'")
                        && message.contains("no resolved_ctor carrier"),
                    "names the constructor and the missing carrier: {message}"
                );
                assert_eq!(location.span, some_pattern, "located at the pattern");
            }
            other => panic!("a carrier-less constructor pattern must be refused, got {other:?}"),
        }
    }
}
