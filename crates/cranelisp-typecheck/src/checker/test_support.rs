//! Test-only fixture support extracted from `checker.rs`.
//!
//! Gated by the `#[cfg(test)] pub(crate) mod test_support;` declaration in the
//! parent module, so per-item `#[cfg(test)]` attributes are unnecessary here.

use std::sync::atomic::AtomicU32;

use dashmap::DashMap;

use super::*;

/// Stand in for the binary's publication (row SH-1): take every
/// implementation-shell token `table` holds and commit it.
pub(crate) fn publish_held_impl_shells<
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
>(
    table: &mut SymbolTable<C, L>,
) {
    for shell in table.take_staged_impl_shells() {
        shell.commit();
    }
}

/// [`publish_held_impl_shells`] over every live table of `modules`: a
/// live-mode check deposits its tokens in the live table it checked into.
pub(crate) fn publish_live_impl_shells<
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
>(
    modules: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
) {
    for mut table in modules.iter_mut() {
        publish_held_impl_shells(&mut table);
    }
}

/// Bare-name-rooted impl-existence predicates for the chain-follow unit cells.
/// They re-resolve a bare trait name from a module and match a bare type name,
/// so they exist only here. Production resolves the trait once and probes by
/// receiver identity ([`TypeCheckEnv::impl_shell`]; typecheck §9.1.1).
impl TypeCheckEnv<'_> {
    /// Chain-follow `trait_name` from `user` (no prelude fallback) and match
    /// `impl_type` by bare name in the trait's home.
    pub(crate) fn has_impl(&self, trait_name: &TraitName, impl_type: &TypeName) -> bool {
        self.resolve_terminal_entry_and_home(&ModuleFullPath::from("user"), trait_name.as_ref())
            .is_some_and(|(terminal, home)| {
                matches!(terminal.declaration, Decl::Trait(_))
                    && self.has_bare_named_impl_in_home(&home, trait_name, impl_type)
            })
    }

    /// Chain-follow `trait_name` from `state.current_module`, with the
    /// implicit-prelude fallback, and match `impl_type` by bare name in the
    /// trait's home.
    pub(crate) fn has_impl_with_state(
        &self,
        state: &CheckState,
        trait_name: &TraitName,
        impl_type: &TypeName,
    ) -> bool {
        self.resolve_terminal_entry_scoped(state, trait_name.as_ref())
            .is_some_and(|(terminal, home)| {
                matches!(terminal.declaration, Decl::Trait(_))
                    && self.has_bare_named_impl_in_home(&home, trait_name, impl_type)
            })
    }

    fn has_bare_named_impl_in_home(
        &self,
        home: &ModuleFullPath,
        trait_name: &TraitName,
        impl_type: &TypeName,
    ) -> bool {
        let mut found = false;
        self.for_each_in_module(home, |_key, entry| {
            found |= matches!(
                &entry.declaration,
                Decl::ImplShell(shell)
                    if &shell.trait_name.name == trait_name && &shell.impl_type.name == impl_type
            );
        });
        found
    }
}

/// Test helper that owns the backing stores and provides a `TypeCheckEnv`
/// plus a `CheckState` for test methods. Replaces the old `TypeChecker::new()`.
pub(crate) struct TestFixture {
    pub modules: DashMap<ModuleFullPath, SymbolTable>,
    pub next_id: AtomicU32,
    pub state: CheckState,
    /// Session-level module-alias table (§8.6.6). Tests that exercise
    /// alias-resolution seed this directly; most leave it empty.
    pub module_aliases: cranelisp_types::ModuleAliases,
    /// Session-level per-module prelude-fallback flags (S78 §2.7; S108 Wave G).
    /// Tests that exercise the implicit-prelude fallback seed this directly
    /// (`module → true`); most leave it empty (all-OFF).
    pub prelude_fallback: crate::checker::PreludeFallback,
}

impl TestFixture {
    /// Create a test fixture with the FULL synthetic world registered and
    /// "user" as the current module.
    ///
    /// Production session-init no longer assembles primitives or synthetic
    /// modules in typecheck (facade §"Builtin registration — removed from
    /// typecheck"; FIXME 0242 reconstructs the mount in `int`). This composes
    /// every Tier-3 content preset (special forms + builtin type names + macros
    /// Sexp/SList + IO ADT + Ring 0/1/3 primitives) via
    /// `FixtureBuilder::full()`, which builds only on `cranelisp-types` (no
    /// `cranelisp-primitives` dep). Tests that need a narrower starting
    /// position can compose presets directly via [`TestFixture::with_content`].
    pub fn new() -> Self {
        Self::with_content(crate::builtins::FixtureBuilder::full())
    }

    /// Create a test fixture seeding exactly the composed content presets,
    /// with "user" as the current module. Use this to declare the minimal
    /// starting position a test needs, e.g.
    /// `TestFixture::with_content(FixtureBuilder::new().with_special_forms())`.
    pub fn with_content(builder: crate::builtins::FixtureBuilder) -> Self {
        let modules = DashMap::new();
        let next_id = AtomicU32::new(0);
        let current_module = ModuleFullPath::from("user");
        modules.insert(
            current_module.clone(),
            SymbolTable::new(current_module.clone()),
        );
        builder.seed(&modules, &next_id);
        TestFixture {
            modules,
            next_id,
            state: CheckState::new(current_module),
            module_aliases: cranelisp_types::ModuleAliases::new(),
            prelude_fallback: crate::checker::PreludeFallback::new(),
        }
    }

    /// Get a TypeCheckEnv borrowing this fixture's stores, including the
    /// fixture's module-alias table so alias-resolution tests see seeded
    /// aliases.
    pub fn env(&self) -> TypeCheckEnv<'_> {
        TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        )
    }

    /// Switch the active module. Creates the module's symbol table if needed.
    pub fn set_current_module(&mut self, path: ModuleFullPath) {
        self.env().ensure_module_exists(&path);
        self.state.current_module = path;
    }

    /// Get a read guard for the current module's symbol table.
    pub fn symbol_table(&self) -> dashmap::mapref::one::Ref<'_, ModuleFullPath, SymbolTable> {
        self.modules
            .get(&self.state.current_module)
            .unwrap_or_else(|| unreachable!("invariant: current_module always exists"))
    }

    /// Get a write guard for the current module's symbol table.
    pub fn symbol_table_mut(
        &self,
    ) -> dashmap::mapref::one::RefMut<'_, ModuleFullPath, SymbolTable> {
        self.modules
            .get_mut(&self.state.current_module)
            .unwrap_or_else(|| unreachable!("invariant: current_module always exists"))
    }

    /// Look up a name using current state.
    pub fn lookup(&self, name: &str) -> Option<Scheme> {
        self.env().lookup(&self.state, name).ok()?.0
    }

    /// Resolve qualified using current state.
    pub fn resolve_qualified(
        &self,
        module_path: &ModuleFullPath,
        name: &str,
    ) -> Result<Option<Scheme>, CranelispError> {
        let env = self.env();
        env.resolve_qualified(&self.state, module_path, name)
            .map_err(CranelispError::from)
            .map(|(resolved, _gap)| {
                resolved.and_then(|resolved| env.extract_scheme_from_entry_owned(&resolved.entry))
            })
    }

    /// Register a type definition (test convenience).
    pub fn register_type_def_self(
        &mut self,
        name: &cranelisp_types::TypeName,
        docstring: &Option<String>,
        type_params: &[Symbol],
        constructors: &[cranelisp_types::ConstructorDef],
        visibility: cranelisp_types::Visibility,
        span: Span,
    ) -> Result<(), CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        env.register_type_def(
            &mut self.state,
            name,
            docstring,
            type_params,
            constructors,
            visibility,
            span,
        )
    }

    /// Register a trait decl (test convenience).
    pub fn register_trait_decl_self(
        &mut self,
        decl: &cranelisp_types::TraitDecl,
    ) -> Result<(), CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        env.register_trait_decl(&mut self.state, decl)
    }

    /// Register a trait impl (test convenience).
    pub fn register_trait_impl_self(
        &mut self,
        impl_: &cranelisp_types::TraitImpl,
    ) -> Result<Vec<cranelisp_types::Defn>, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        // A cluster of one; the fixture stands in for the binary and
        // publishes its shell (row SH-1).
        let mut frame = crate::traits::ImplShellFrame::default();
        let registered = env.register_trait_impl(&mut self.state, impl_, &mut frame);
        let registered = env.close_impl_shell_frame_with(&self.state, frame, registered);
        publish_live_impl_shells(&self.modules);
        registered
    }

    /// Seed `CheckState.expr_types` at `span` (test convenience). Used to
    /// simulate the post-inference recorded call return type that
    /// return-type-polymorphic nullary trait-method dispatch reads.
    pub fn seed_expr_type(&mut self, span: Span, ty: Type) {
        self.state.expr_types.insert(span, ty);
    }

    /// Try resolve trait method (test convenience).
    pub fn try_resolve_trait_method_self(
        &mut self,
        name: &Symbol,
        arg_types: &[Type],
        span: Span,
    ) -> Result<Option<cranelisp_types::ResolvedCall>, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        env.try_resolve_trait_method(&mut self.state, name, arg_types, span)
            .map(|resolved| {
                resolved.map(|dispatch| match dispatch {
                    crate::checker::PendingDispatch::Builtin(builtin) => {
                        cranelisp_types::ResolvedCall::BuiltinFn {
                            name: builtin.jit_name,
                        }
                    }
                    crate::checker::PendingDispatch::Resolved(resolution) => resolution,
                })
            })
    }

    /// Check program (test convenience).
    ///
    /// Routes a whole-program batch through `check_via_forms` (the same Pass 1
    /// / Pass 2 / finalize pipeline as production `check_forms`) with `Additive`
    /// strategy, matching the retired `check_program`. The module is taken from
    /// the fixture's current `CheckState` (set via `set_current_module`), so
    /// helpers like `tc_with_prims` that switch to `test` resolve correctly.
    pub fn check_program_self(
        &mut self,
        program: &[cranelisp_types::TopLevel],
    ) -> Result<crate::result::CheckResult, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        let ctx = cranelisp_types::CompileContext {
            module: self.state.current_module.clone(),
            codegen: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
        };
        env.check_via_forms(
            &mut self.state,
            program,
            &ctx,
            cranelisp_types::ModuleStrategy::Additive,
        )
    }

    /// Check REPL input (test convenience).
    ///
    /// Routes a single REPL form through `check_via_forms` as a one-element
    /// slice with `Additive` strategy, matching the retired `check_repl_input`
    /// incremental path. The module is taken from the fixture's current
    /// `CheckState` (set via `set_current_module`).
    pub fn check_repl_input_self(
        &mut self,
        input: &cranelisp_types::TopLevel,
    ) -> Result<crate::result::CheckResult, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        let ctx = cranelisp_types::CompileContext {
            module: self.state.current_module.clone(),
            codegen: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
        };
        let program = std::slice::from_ref(input);
        env.check_via_forms(
            &mut self.state,
            program,
            &ctx,
            cranelisp_types::ModuleStrategy::Additive,
        )
    }

    /// Infer expression type (test convenience).
    pub fn infer_expr_for_test(
        &mut self,
        expr: &mut cranelisp_types::Expr,
    ) -> Result<Type, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        let ty = env.infer_expr(&mut self.state, expr)?;
        if let Err(error) = env.settle_body_work(
            &mut self.state,
            expr,
            crate::candidate_selection::BodySettlementScope::TopLevel,
        ) {
            self.state.body_frame.pending_name_uses.clear();
            self.state.body_frame.pending_pattern_uses.clear();
            return Err(error);
        }
        Ok(env.apply_subst(&self.state, &ty))
    }

    /// Run the value-position trait-method resolution post-pass over an
    /// already-inferred expression (test convenience). Mirrors what
    /// `check_form_body` does after `check_defn_body`.
    pub fn resolve_value_position_trait_methods_for_test(&mut self, expr: &cranelisp_types::Expr) {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        // Test convenience — the no-impl `Err` (F-D2-11) is discarded; the
        // tests using this helper exercise impl-PRESENT resolvable shapes.
        let _ = env.resolve_value_position_trait_methods(&mut self.state, expr, false);
    }

    /// Clear transient state (test convenience).
    pub fn clear_transient_state(&mut self) {
        TypeCheckEnv::<()>::clear_transient_state(&mut self.state);
    }

    /// Resolve primitive JIT name (test convenience).
    pub fn resolve_primitive_jit_name_self(&self, name: &str) -> Option<Symbol> {
        self.env()
            .resolve_builtin(&self.state, name, Span::default())
            .map(|builtin| builtin.jit_name)
    }

    /// Look up type def (test convenience). Uses `state.current_module` as the
    /// access root so tests that switch the active module via
    /// `set_current_module` see types registered there.
    pub fn lookup_type_def(&self, name: &TypeName) -> Option<TypeDefInfo> {
        self.env()
            .lookup_type_def_in_module(&self.state.current_module, name)
    }

    /// Look up type def in a specific module (test convenience).
    ///
    /// Synthetic modules (`primitives`, `macros`) have empty imports per
    /// Principle 17, so types registered there are not reachable via
    /// short-name lookup from `user`. Tests that need to inspect synthetic
    /// types call this variant with the explicit module path.
    pub fn lookup_type_def_in_module(
        &self,
        module_path: &ModuleFullPath,
        name: &TypeName,
    ) -> Option<TypeDefInfo> {
        self.env().lookup_type_def_in_module(module_path, name)
    }

    /// Read the docstring stored on a `TypeDef` entry (test convenience).
    ///
    /// Docstrings live on the `ModuleEntry` directly (not inside
    /// `TypeDefInfo`), so tests that assert a registered type's doc read it
    /// through this accessor rather than off the returned `TypeDefInfo`.
    pub fn lookup_type_def_docstring_in_module(
        &self,
        module_path: &ModuleFullPath,
        name: &TypeName,
    ) -> Option<String> {
        let binding = self
            .env()
            .resolve_entry_in_module(module_path, name.as_ref())?;
        match &binding.declaration {
            cranelisp_types::Decl::Type(cranelisp_types::TypeRecord::Defined {
                docstring, ..
            }) => docstring.clone(),
            _ => None,
        }
    }

    /// Look up constructor type (test convenience). Uses `state.current_module`.
    pub fn lookup_constructor_type(&self, ctor_name: &str) -> Option<TypeName> {
        self.env()
            .lookup_constructor_type_in_module(&self.state.current_module, ctor_name)
    }

    /// Check exhaustiveness (test convenience). Uses `state.current_module`.
    pub fn check_exhaustiveness(
        &self,
        type_name: &TypeName,
        covered: &[Symbol],
        has_wildcard: bool,
        span: Span,
    ) -> Result<(), CranelispError> {
        let fqtn =
            cranelisp_types::FQTypeName::new(self.state.current_module.clone(), type_name.clone());
        self.env()
            .check_exhaustiveness_in_module(&fqtn, covered, has_wildcard, span)
    }

    /// Fresh var (test convenience).
    pub fn fresh_var(&self) -> Type {
        self.env().fresh_var()
    }

    /// Instantiate a scheme (test convenience) — exercises the collision-free
    /// `fresh_instantiation_subst` path.
    pub fn instantiate_scheme(&self, scheme: &Scheme) -> Type {
        self.env().instantiate_scheme(scheme)
    }

    /// Force the shared `next_id` counter to a chosen value (test convenience).
    /// Used to reproduce the cross-module instantiation collision where the
    /// counter has not been advanced past an imported scheme's bound vars.
    pub fn set_next_id(&self, value: TypeId) {
        self.next_id
            .store(value, std::sync::atomic::Ordering::Relaxed);
    }

    /// Has impl (test convenience). State-rooted so tests that switch the
    /// active module via `set_current_module` honour the active module.
    pub fn has_impl(&self, trait_name: &TraitName, impl_type: &TypeName) -> bool {
        self.env()
            .has_impl_with_state(&self.state, trait_name, impl_type)
    }

    /// Lookup trait decl (test convenience). Current-module-only (NON-fallback)
    /// — the raw same-module probe the `deftrait` idempotency check now uses.
    pub fn lookup_trait_decl(
        &self,
        trait_name: &TraitName,
    ) -> Option<cranelisp_types::TraitDeclInfo> {
        self.env()
            .lookup_trait_decl_in_module(&self.state.current_module, trait_name)
    }

    /// Resolve a trait decl through the ONE scope resolve, prelude fallback
    /// intrinsic (test convenience); mirrors the `impl`-form trait-name lookup.
    pub fn resolve_trait_decl(
        &self,
        trait_name: &TraitName,
    ) -> Option<cranelisp_types::TraitDeclInfo> {
        self.env().resolve_trait_decl(&self.state, trait_name)
    }

    /// Method to trait (test convenience). State-rooted.
    pub fn method_to_trait(&self, method_name: &Symbol) -> Option<TraitName> {
        self.env()
            .method_to_trait_with_state(&self.state, method_name)
            .map(|(tn, _home)| tn)
    }

    /// Bind local (test convenience).
    pub fn bind_local_self(&mut self, name: Symbol, scheme: Scheme) {
        self.state.env.bind(name, scheme);
    }

    /// Apply subst (test convenience).
    pub fn apply_subst_self(&self, ty: &Type) -> Type {
        apply(&self.state.subst, ty)
    }

    /// Register one form, Pass 1 (test convenience). An implementation
    /// registers as a cluster of one; `check_forms` stages it instead.
    pub fn register_form(
        &mut self,
        form: &cranelisp_types::TopLevel,
        accumulator: &mut crate::program::ModuleCheckAccumulator,
    ) -> Result<crate::program::FormCheckResult, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        let registered = env.check_form_register(&mut self.state, form, accumulator);
        publish_live_impl_shells(&self.modules);
        registered
    }

    /// Check one form's body, Pass 2 (test convenience).
    pub fn check_form_body(
        &mut self,
        form: &cranelisp_types::TopLevel,
        accumulator: &mut crate::program::ModuleCheckAccumulator,
    ) -> Result<crate::program::FormCheckResult, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        env.check_form_body(&mut self.state, form, accumulator)
    }

    /// Merge form result (test convenience).
    pub fn merge_form_result(
        &mut self,
        module: &ModuleFullPath,
        accumulator: &mut crate::program::ModuleCheckAccumulator,
        result: crate::program::FormCheckResult,
    ) {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        env.merge_form_result(module, &mut self.state, accumulator, result);
    }

    /// Finalize check result (test convenience).
    pub fn finalize_check_result(
        &mut self,
        module: &ModuleFullPath,
        accumulator: &mut crate::program::ModuleCheckAccumulator,
        working_program: &[cranelisp_types::TopLevel],
        strategy: cranelisp_types::ModuleStrategy,
    ) -> Result<crate::result::CheckResult, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        env.finalize_check_result(
            module,
            &mut self.state,
            accumulator,
            working_program,
            strategy,
        )
    }

    /// Check (unified pipeline, test convenience).
    ///
    /// Routes to `check_via_forms`, which drives the same Pass 1 / Pass 2 /
    /// finalize pipeline as the production `check_forms` free function and
    /// returns the display-bearing `CheckResult` in-crate tests assert on.
    pub fn check(
        &mut self,
        program: &[cranelisp_types::TopLevel],
        ctx: &cranelisp_types::CompileContext,
        strategy: cranelisp_types::ModuleStrategy,
    ) -> Result<crate::result::CheckResult, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        env.check_via_forms(&mut self.state, program, ctx, strategy)
    }

    /// Resolve a `TypeExpr` in the `user` module (test convenience).
    pub fn resolve_type_expr_in_user(
        &self,
        texpr: &cranelisp_types::TypeExpr,
    ) -> Result<Type, cranelisp_types::ResolveError> {
        self.env()
            .resolve_type_expr_in_module(
                texpr,
                &std::collections::HashMap::new(),
                &ModuleFullPath::from("user"),
                Span::SYNTHETIC,
            )
            .map_err(|failure| failure.0)
    }

    /// Resolve a `TypeExpr` in an arbitrary module (test convenience). Used by
    /// the FIXME 0351(b) self-qualified-type isolation unit to drive
    /// `resolve_type_expr_in_module` against a non-`user` module that owns the
    /// referenced type.
    pub fn resolve_type_expr_in_module_for_test(
        &self,
        texpr: &cranelisp_types::TypeExpr,
        module: &ModuleFullPath,
    ) -> Result<Type, cranelisp_types::ResolveError> {
        self.env()
            .resolve_type_expr_in_module(
                texpr,
                &std::collections::HashMap::new(),
                module,
                Span::SYNTHETIC,
            )
            .map_err(|failure| failure.0)
    }

    /// Cluster-atomic resolution of a self-qualified type ref (FIXME 0362).
    ///
    /// Registers `(deftype (Box a) [:a v])` into an in-progress **staging** table
    /// for module `t` — leaving the COMMITTED `self.modules["t"]` empty, exactly
    /// the mid-cluster state where `Box` is built but not yet committed. Then
    /// resolves `texpr` against `t` through a staging-aware `TypeCheckEnv`
    /// (`new_with_staging`), mirroring the real cluster pipeline. This exercises
    /// the path the already-passing committed-view leaf
    /// (`self_qualified_type_resolves_to_local_product_type`) does NOT: a
    /// self-qualified `:t/Box` that must consult staging, not only the committed
    /// view. Returns the resolution result.
    pub fn resolve_type_expr_against_staged_box(
        &mut self,
        texpr: &cranelisp_types::TypeExpr,
    ) -> Result<Type, cranelisp_types::ResolveError> {
        use cranelisp_types::{ConstructorDef, FieldDef, TypeExpr, TypeName};

        let t = ModuleFullPath::from("t");
        // Committed table for `t` exists but is EMPTY (no `Box`).
        self.modules
            .entry(t.clone())
            .or_insert_with(|| SymbolTable::new(t.clone()));

        // Build `Box` into a freestanding staging table (NOT committed).
        let mut staging = SymbolTable::new(t.clone());
        let staging_cell = std::cell::RefCell::new(&mut staging);
        let lookup_dependencies = LookupDependencyCollector::default();
        let prev = self.state.current_module.clone();
        self.state.current_module = t.clone();
        {
            let env = TypeCheckEnv::new_with_staging(
                &self.modules,
                &self.next_id,
                t.clone(),
                &staging_cell,
                &lookup_dependencies,
                &self.module_aliases,
                &self.prelude_fallback,
            );
            env.register_type_def(
                &mut self.state,
                &TypeName::from("Box"),
                &None,
                &[Symbol::from("a")],
                &[ConstructorDef {
                    name: Symbol::from("Box"),
                    docstring: None,
                    fields: vec![FieldDef {
                        name: Symbol::from("v"),
                        type_expr: TypeExpr::TypeVar(Symbol::from("a")),
                        span: Span::SYNTHETIC,
                    }],
                    span: Span::SYNTHETIC,
                }],
                cranelisp_types::Visibility::Public,
                Span::SYNTHETIC,
            )
            .expect("Box registers into staging for module t");
        }

        // Now resolve `texpr` against `t` with the SAME staging visible —
        // `Box` is in staging only, never committed.
        let result = {
            let env = TypeCheckEnv::new_with_staging(
                &self.modules,
                &self.next_id,
                t.clone(),
                &staging_cell,
                &lookup_dependencies,
                &self.module_aliases,
                &self.prelude_fallback,
            );
            env.resolve_type_expr_in_module(
                texpr,
                &std::collections::HashMap::new(),
                &t,
                Span::SYNTHETIC,
            )
            .map_err(|failure| failure.0)
        };
        self.state.current_module = prev;
        result
    }

    /// Register a type def in an arbitrary module (test convenience). Sets the
    /// `CheckState::current_module` to `module` for the duration of the
    /// registration, then restores it.
    pub fn register_type_def_in_module(
        &mut self,
        module: &ModuleFullPath,
        name: &TypeName,
        type_params: &[Symbol],
        constructors: &[cranelisp_types::ConstructorDef],
    ) -> Result<(), cranelisp_types::CranelispError> {
        if !self.modules.contains_key(module) {
            self.modules
                .insert(module.clone(), SymbolTable::new(module.clone()));
        }
        let prev = self.state.current_module.clone();
        self.state.current_module = module.clone();
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        let result = env.register_type_def(
            &mut self.state,
            name,
            &None,
            type_params,
            constructors,
            cranelisp_types::Visibility::Public,
            Span::SYNTHETIC,
        );
        self.state.current_module = prev;
        result
    }

    /// Is trait method (test convenience).
    pub fn is_trait_method(&self, name: &Symbol) -> bool {
        self.env().method_to_trait(name).is_some()
    }

    /// Generate default methods (test convenience).
    /// Note: the real method takes (state, decl, impl_, fq_impl_type) but this
    /// wrapper keeps state implicit. `fq_impl_type` is the home-qualified impl
    /// target type carried in the default-method `$Type` mangle suffix (S102 —
    /// the trait-method FQ-key cure); the isolated caller supplies it directly
    /// rather than depending on the fixture having the target type in scope.
    pub fn generate_default_methods(
        &mut self,
        decl: &cranelisp_types::TraitDeclInfo,
        impl_: &cranelisp_types::TraitImpl,
        fq_impl_type: &cranelisp_types::FQTypeName,
    ) -> Result<Vec<cranelisp_types::Defn>, CranelispError> {
        let env = TypeCheckEnv::new(
            &self.modules,
            &self.next_id,
            &self.module_aliases,
            &self.prelude_fallback,
        );
        let fq_trait_name =
            cranelisp_types::FQTraitName::new(self.state.current_module.clone(), decl.name.clone());
        env.generate_default_methods(&mut self.state, decl, impl_, &fq_trait_name, fq_impl_type)
    }

    // ---------------------------------------------------------------------
    // Post-slim CheckResult accessors (Sprint 57 Wave 2 step 4).
    //
    // The `CheckResult` boundary type no longer carries `method_resolutions`,
    // `expr_types`, `constrained_fn_names`, `mono_defns`, or
    // `default_method_defns` — those live on typecheck-internal state
    // (`CheckState`, `SymbolTable`) instead. Tests that used to read those
    // fields off `CheckResult` go through these accessors now.
    // ---------------------------------------------------------------------

    /// Collect `ResolvedCall`s from annotated AST nodes across all defn bodies
    /// in the current module. Mirrors what `check()` used to publish via
    /// `CheckResult.method_resolutions` before the Sprint 57 Wave 2 slim-down.
    ///
    /// Walks `ModuleEntry::Def.ast.body` recursively, collecting
    /// `Expr::Apply.resolved_call` entries keyed by the Apply's span.
    pub fn annotated_resolutions(
        &self,
    ) -> std::collections::HashMap<Span, cranelisp_types::ResolvedCall> {
        let mut out = std::collections::HashMap::new();
        for (_name, entry) in self.symbol_table().all_symbols() {
            if let Some(variant) = entry
                .callable()
                .and_then(|callable| match &callable.arm.life {
                    cranelisp_types::Life::Concrete { ast, .. } => ast.as_ref(),
                    cranelisp_types::Life::Template {
                        body: cranelisp_types::TemplateBody::Ast(variant),
                        ..
                    } => Some(variant),
                    _ => None,
                })
            {
                collect_resolutions_from_expr(&variant.body, &mut out);
            }
        }
        out
    }

    /// Current `CheckState.expr_types` with final substitution applied.
    /// Mirrors what `check_program` used to publish via `CheckResult.expr_types`.
    pub fn state_expr_types_resolved(&self) -> std::collections::HashMap<Span, Type> {
        self.state
            .expr_types
            .iter()
            .map(|(span, ty)| (*span, apply(&self.state.subst, ty)))
            .collect()
    }

    /// Names of all constrained polymorphic functions in the current module.
    /// Mirrors what `check_program` used to publish via
    /// `CheckResult.constrained_fn_names`. Derived from `SymbolTable` —
    /// `ModuleEntry::Def { kind: UserFn { constrained_fn: Some(_) }, .. }`.
    pub fn constrained_fn_names_set(&self) -> std::collections::HashSet<Symbol> {
        self.symbol_table()
            .all_symbols()
            .filter_map(
                |(name, entry)| match entry.callable().map(|c| &c.arm.life) {
                    Some(cranelisp_types::Life::Template {
                        kind: cranelisp_types::TemplateKind::Constrained(_),
                        ..
                    }) => Some(name.clone()),
                    _ => None,
                },
            )
            .collect()
    }

    /// Names of all monomorphised specialisation entries registered in the
    /// current module. Mirrors what `check_program` used to publish via
    /// `CheckResult.mono_defns` (but only the names — mono entries now carry
    /// their annotated AST on `ModuleEntry::Def.ast`).
    ///
    /// Mono entries are concrete callables whose lifecycle backlink names the
    /// template that produced them. Ordinary concrete definitions and trait
    /// implementations have no such backlink.
    pub fn mono_defn_names(&self) -> Vec<Symbol> {
        self.symbol_table()
            .all_symbols()
            .filter_map(|(name, entry)| {
                let callable = entry.callable()?;
                matches!(
                    callable.arm.life,
                    cranelisp_types::Life::Concrete {
                        minted_from: Some(_),
                        ..
                    }
                )
                .then(|| name.clone())
            })
            .collect()
    }

    /// The concrete-boundary `MonoExpr` views (`MonoDefnVariant`) carried on the
    /// current module's codegen-bound `ModuleEntry::Def.codegen_view` entries
    /// (S84 Phase-3 — `concrete-boundary-type.md` §3.0, FIXME 0392). Reads the
    /// view OFF the entries (the single source of truth, replacing the retired
    /// transitional `CheckState.mono_variants` parallel `Vec`). Mono instances
    /// AND ordinary concrete defns carry a view; template / primitive /
    /// non-codegen entries carry `None`. Cloned out for the seam unit tests to
    /// assert each codegen-bound entry carries a fully-`ConcreteType`-annotated
    /// body.
    pub fn mono_variants(&self) -> Vec<cranelisp_types::MonoDefnVariant> {
        self.symbol_table()
            .all_symbols()
            .filter_map(|(_, entry)| entry.codegen_view().cloned())
            .collect()
    }
}

/// Test helper: walk an `Expr` tree, collecting `resolved_call` annotations
/// keyed by the Apply span. Used by `TestFixture::annotated_resolutions` to
/// recover the per-call-site resolutions that `CheckResult.method_resolutions`
/// used to carry before Sprint 57 Wave 2 step 4.
fn collect_resolutions_from_expr(
    expr: &cranelisp_types::Expr,
    out: &mut std::collections::HashMap<Span, cranelisp_types::ResolvedCall>,
) {
    use cranelisp_types::Expr;
    match expr {
        Expr::Apply {
            callee,
            args,
            span,
            resolved_call,
            ..
        } => {
            if let Some(r) = resolved_call {
                out.insert(*span, (**r).clone());
            }
            collect_resolutions_from_expr(callee, out);
            for a in args {
                collect_resolutions_from_expr(a, out);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_resolutions_from_expr(cond, out);
            collect_resolutions_from_expr(then_branch, out);
            collect_resolutions_from_expr(else_branch, out);
        }
        Expr::Let { bindings, body, .. } => {
            for (_, bexpr) in bindings {
                collect_resolutions_from_expr(bexpr, out);
            }
            collect_resolutions_from_expr(body, out);
        }
        Expr::Lambda { body, .. } => {
            collect_resolutions_from_expr(body, out);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_resolutions_from_expr(scrutinee, out);
            for arm in arms {
                collect_resolutions_from_expr(&arm.body, out);
            }
        }
        Expr::VecLit { elements, .. } => {
            for e in elements {
                collect_resolutions_from_expr(e, out);
            }
        }
        Expr::Annotate { expr, .. } => {
            collect_resolutions_from_expr(expr, out);
        }
        Expr::Trace { body, .. } => {
            collect_resolutions_from_expr(body, out);
        }
        Expr::ParBind { bindings, body, .. } => {
            for (_, bexpr) in bindings {
                collect_resolutions_from_expr(bexpr, out);
            }
            collect_resolutions_from_expr(body, out);
        }
        _ => {}
    }
}
