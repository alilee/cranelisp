use super::*;

mod multi_sig;

/// Resolved variant info: (concrete_params, concrete_ret, internal_name, variant_index).
type ResolvedVariant = (Vec<Type>, Type, Symbol, usize);

/// Mangled variant info: (concrete_params, concrete_ret, mangled_name).
type MangledVariantInfo = (Vec<Type>, Type, Symbol);

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Pass 1 over a cluster (`design/typecheck/typecheck.md` §5 item 1, §5.2
    /// items 1–2), returning the staged implementations for Pass 2,
    /// [`Self::check_cluster_bodies`].
    ///
    /// Pass 1 runs in declaration tiers, each one sweep in form order, so a
    /// written type may name any type or trait of the cluster (spec §5.13.1):
    /// type headers; trait declarations; written types (type definitions and
    /// definition signatures); implementations, whose shells are staged so
    /// any body may dispatch to them. Their bodies are checked in Pass 2, as
    /// nodes of the dependency order (§5.4). If Pass 1 fails, every staged
    /// shell is restored.
    pub(crate) fn register_cluster(
        &self,
        state: &mut CheckState,
        forms: &[TopLevel],
        accumulator: &mut ModuleCheckAccumulator,
        frame: &mut crate::traits::ImplShellFrame<C>,
    ) -> Result<crate::traits::PendingTraitImpls<C>, CranelispError> {
        let mut pending = crate::traits::PendingTraitImpls::default();
        let registered = (|| {
            // Tier 1: every type's header.
            for form in forms {
                if let TopLevel::TypeDef {
                    name,
                    type_params,
                    visibility,
                    span,
                    ..
                } = form
                {
                    self.seed_type_header(state, name, type_params, *visibility, *span)?;
                }
            }
            // Tier 2: trait declarations; tier 3: written types.
            let tier_two = |form: &&TopLevel| matches!(form, TopLevel::TraitDecl(_));
            let tier_three =
                |form: &&TopLevel| !matches!(form, TopLevel::TraitDecl(_) | TopLevel::TraitImpl(_));
            for form in forms
                .iter()
                .filter(tier_two)
                .chain(forms.iter().filter(tier_three))
            {
                let result = self.check_form_register(state, form, accumulator)?;
                self.merge_form_result_inner(state, accumulator, result);
            }
            // Tier 4: implementations, against complete traits and types.
            for form in forms {
                if let TopLevel::TraitImpl(impl_) = form {
                    self.stage_pending_trait_impl(state, impl_, &mut pending)?;
                }
            }
            // Registration is complete: a default body's names are checked
            // against everything the cluster defines (spec §7.1.5, S127-Q6).
            self.check_default_body_names(state, forms)?;
            Ok(())
        })();
        if let Err(error) = registered {
            self.abandon_pending_trait_impls(pending, frame);
            return Err(error);
        }
        Ok(pending)
    }

    /// The trait methods a free spelling names, read in `state`'s module
    /// exactly as inference resolves it ([`Self::free_value_terminals`]).
    pub(crate) fn trait_methods_named(
        &self,
        state: &CheckState,
        spelling: &Symbol,
        reference_scope: &cranelisp_types::ReferenceScope,
    ) -> Vec<FQSymbol> {
        let spelling = self.normalize_self_qualified(state, spelling.as_ref(), reference_scope);
        self.free_value_terminals(state, spelling, Span::SYNTHETIC)
            .map(|terminals| terminals.trait_methods())
            .unwrap_or_default()
    }

    /// The traits that bound a value candidate of a free spelling, read in
    /// `scope`'s module, when it has several (typecheck §5.4, "Waiting edges").
    /// A candidate of this cluster has no checked scheme yet: the bounds its
    /// signature writes are held by `state`, on its parameters' variables.
    fn contested_bounds(
        &self,
        state: &CheckState,
        scope: &CheckState,
        spelling: &Symbol,
        reference_scope: &cranelisp_types::ReferenceScope,
    ) -> Vec<cranelisp_types::FQTraitName> {
        let spelling = self.normalize_self_qualified(scope, spelling.as_ref(), reference_scope);
        let Ok(terminals) = self.free_value_terminals(scope, spelling, Span::SYNTHETIC) else {
            return Vec::new();
        };
        let candidates = terminals.value_candidates();
        if candidates.len() < 2 {
            return Vec::new();
        }
        candidates
            .iter()
            .flat_map(|declaration| declaration.constituents())
            .flat_map(|scheme| {
                let held = cranelisp_types::free_vars(&scheme.ty)
                    .into_iter()
                    .filter_map(|var| state.active_constraints.get(var));
                let held = held.flatten();
                scheme.constraints.values().flatten().chain(held)
            })
            .map(|bound| bound.trait_name.clone())
            .collect()
    }

    /// The cluster's binding groups in body-check order
    /// ([`super::body_check_groups`]), each spelling resolved to the trait
    /// methods it names exactly as inference resolves it
    /// ([`Self::free_value_terminals`]): in the cluster's module through
    /// `state`, and in a trait's home, where an inherited default body is
    /// spelled, through a fresh state for that module.
    pub(crate) fn body_order(
        &self,
        state: &CheckState,
        forms: &[TopLevel],
        impl_nodes: &[super::ImplOrderNode],
    ) -> super::BodyOrder {
        let homes: std::cell::RefCell<HashMap<ModuleFullPath, CheckState>> = Default::default();
        // Ask `read` in the scope of the module a name is spelled in.
        let in_scope = |spelled_in: &ModuleFullPath, read: &mut dyn FnMut(&CheckState)| {
            if *spelled_in == state.current_module {
                return read(state);
            }
            let mut homes = homes.borrow_mut();
            read(
                homes
                    .entry(spelled_in.clone())
                    .or_insert_with(|| CheckState::new(spelled_in.clone())),
            )
        };
        let methods_named = |spelling: &Symbol,
                             reference_scope: &cranelisp_types::ReferenceScope,
                             spelled_in: &ModuleFullPath|
         -> Vec<FQSymbol> {
            let mut named = Vec::new();
            in_scope(spelled_in, &mut |scope| {
                named = self.trait_methods_named(scope, spelling, reference_scope);
            });
            named
        };
        let contested_bounds = |spelling: &Symbol,
                                reference_scope: &cranelisp_types::ReferenceScope,
                                spelled_in: &ModuleFullPath|
         -> Vec<cranelisp_types::FQTraitName> {
            let mut bounds = Vec::new();
            in_scope(spelled_in, &mut |scope| {
                bounds = self.contested_bounds(state, scope, spelling, reference_scope);
            });
            bounds
        };
        let own_member = |spelling: &Symbol,
                          reference_scope: &cranelisp_types::ReferenceScope,
                          spelled_in: &ModuleFullPath|
         -> Option<Symbol> {
            // A definition edge is found for a body spelled in the cluster's
            // own module (typecheck §5.5); a scoped reference reads from its
            // module wherever it is spelled.
            let referring = match reference_scope {
                cranelisp_types::ReferenceScope::Enclosing
                    if *spelled_in != state.current_module =>
                {
                    return None;
                }
                cranelisp_types::ReferenceScope::Enclosing => spelled_in,
                cranelisp_types::ReferenceScope::Module(module) => module,
            };
            self.own_member(&state.current_module, referring, spelling.as_ref())
                .map(Symbol::from)
        };
        super::body_check_groups(
            forms,
            &state.current_module,
            impl_nodes,
            &super::Spellings {
                methods_named: &methods_named,
                own_member: &own_member,
                contested_bounds: &contested_bounds,
            },
        )
    }

    /// The helper-set agreement check (traits §7.0.11 rule 8): every cluster
    /// definition FD1's writer recorded as referenced from an implementation's
    /// bodies, or from its helpers' bodies, is one of its helpers.
    #[cfg(test)]
    fn assert_helpers_agree(
        state: &CheckState,
        forms: &[TopLevel],
        impl_ordinal: &HashMap<usize, usize>,
    ) {
        let defined: HashSet<&str> = forms
            .iter()
            .filter_map(|form| match form {
                TopLevel::Defn(defn) => Some(defn.name.as_ref()),
                _ => None,
            })
            .collect();
        for (&index, ordinal) in impl_ordinal {
            let TopLevel::TraitImpl(impl_) = &forms[index] else {
                continue;
            };
            let helpers = state.impl_helpers.get(ordinal).cloned().unwrap_or_default();
            let from: Vec<Span> = std::iter::once(impl_.span)
                .chain(helpers.iter().map(|(_, span)| *span))
                .collect();
            let referenced = state
                .body_references
                .iter()
                .filter(|(by, _)| from.iter().any(|form| by.contains(form)))
                .flat_map(|(_, references)| references);
            for reference in referenced {
                if reference.module == state.current_module
                    && defined.contains(reference.symbol.as_ref())
                {
                    assert!(
                        helpers.iter().any(|(name, _)| *name == reference.symbol),
                        "helper sets disagree: `{reference}` is referenced from the \
                         implementation of `{}` or its helpers, and is not its helper",
                        impl_.trait_name
                    );
                }
            }
        }
    }

    /// Pass 2 over a cluster (`design/typecheck/typecheck.md` §5.4): its
    /// bodies in dependency groups, callees first. Implementations are nodes
    /// of the order: a group checks its staged implementations first, in form
    /// order, each from the Pass-1 constraint snapshot (`traits.md` §3 steps
    /// 8–9), then its definitions in form order, and closes. The shell of
    /// every implementation that checks is held by `frame`, uncommitted, for
    /// the entry's exit (row SH-1); on any failure the implementations not yet
    /// checked are abandoned into it. The implementations' method definitions
    /// are registered once, already checked, after the last group.
    pub(crate) fn check_cluster_bodies(
        &self,
        state: &mut CheckState,
        forms: &[TopLevel],
        mut pending: crate::traits::PendingTraitImpls<C>,
        accumulator: &mut ModuleCheckAccumulator,
        frame: &mut crate::traits::ImplShellFrame<C>,
    ) -> Result<(), CranelispError> {
        state.body_references.clear();
        state.cluster_definitions = forms
            .iter()
            .filter_map(|form| match form {
                TopLevel::Defn(defn) => Some((defn.name.clone(), defn.span)),
                _ => None,
            })
            .collect();
        if let Err(error) = self.resolve_cluster_bounds(state, &mut pending) {
            self.abandon_pending_trait_impls(pending, frame);
            return Err(error);
        }
        pending.open_staged_bindings(state);
        let impl_nodes = pending.order_nodes();
        // FIXME 0354 Bug A: every group starts from the post-Pass-1 declared
        // bounds, so a prior group's body-instantiation residue cannot bleed
        // into this group's generalisation.
        let pass1_constraints = state.active_constraints.clone();
        let super::BodyOrder { groups, helpers } = self.body_order(state, forms, &impl_nodes);
        state.impl_helpers = helpers
            .iter()
            .map(|(&ordinal, reached)| {
                let named = reached.iter().filter_map(|&index| match &forms[index] {
                    TopLevel::Defn(defn) => Some((defn.name.clone(), defn.span)),
                    _ => None,
                });
                (ordinal, named.collect())
            })
            .collect();
        // The nth `impl` form is the staged occurrence with ordinal n.
        let impl_ordinal: HashMap<usize, usize> = (0..forms.len())
            .filter(|&index| matches!(forms[index], TopLevel::TraitImpl(_)))
            .enumerate()
            .map(|(ordinal, index)| (index, ordinal))
            .collect();
        let mut impl_defns = Vec::new();
        let checked = (|| -> Result<(), CranelispError> {
            for super::BodyGroup {
                forms: group,
                implementations_before,
            } in groups
            {
                state.active_constraints = pass1_constraints.clone();
                for held in &mut state.cluster_targets {
                    held.before_the_group = implementations_before.contains(&held.ordinal);
                }
                let ordinals: Vec<usize> = group
                    .iter()
                    .filter_map(|&index| impl_ordinal.get(&index).copied())
                    .collect();
                if !ordinals.is_empty() {
                    state.group_shared = Self::shared_by_definitions(forms, &group, accumulator);
                    let in_group = |(_, form): &(Symbol, Span)| {
                        group.iter().any(|&index| match &forms[index] {
                            TopLevel::Defn(defn) => defn.span == *form,
                            _ => false,
                        })
                    };
                    state.helped_in_group = ordinals
                        .iter()
                        .filter(|ordinal| {
                            state
                                .impl_helpers
                                .get(ordinal)
                                .into_iter()
                                .flatten()
                                .any(in_group)
                        })
                        .copied()
                        .collect();
                    let group_impls = pending.take(&ordinals);
                    self.check_pending_trait_impls(
                        state,
                        group_impls,
                        &pass1_constraints,
                        &mut impl_defns,
                        frame,
                    )?;
                }
                let members: Vec<usize> = group
                    .into_iter()
                    .filter(|&index| !matches!(forms[index], TopLevel::TraitImpl(_)))
                    .collect();
                Self::open_binding_group(state, members.len());
                let group_span = members
                    .first()
                    .and_then(|&index| match &forms[index] {
                        TopLevel::Defn(defn) => Some(defn.span),
                        _ => None,
                    })
                    .unwrap_or(Span::SYNTHETIC);
                let spans: Vec<Span> = members
                    .iter()
                    .filter_map(|&index| match &forms[index] {
                        TopLevel::Defn(defn) => Some(defn.span),
                        _ => None,
                    })
                    .collect();
                for index in members {
                    state.checking = match &forms[index] {
                        TopLevel::Defn(defn) => vec![defn.span],
                        _ => Vec::new(),
                    };
                    let result = self.check_form_body(state, &forms[index], accumulator)?;
                    self.merge_form_result_inner(state, accumulator, result);
                }
                state.checking = spans;
                let constrained = self.close_binding_group(state, group_span);
                state.checking.clear();
                state.helped_in_group.clear();
                let constrained = constrained?;
                accumulator.constrained_fn_names.extend(constrained);
            }
            debug_assert!(
                pending.is_empty(),
                "every staged impl is a node of the order"
            );
            Ok(())
        })();
        if let Err(error) = checked {
            self.abandon_pending_trait_impls(pending, frame);
            return Err(error);
        }
        #[cfg(test)]
        Self::assert_helpers_agree(state, forms, &impl_ordinal);

        // Every implementation is checked: an instance's choice reads them all.
        for held in &mut state.cluster_targets {
            held.before_the_group = true;
        }
        accumulator.default_method_defns.extend(impl_defns);
        let defns = std::mem::take(&mut accumulator.default_method_defns);
        for defn in &defns {
            let form = TopLevel::Defn(defn.clone());
            let result = self.check_form_register(state, &form, accumulator)?;
            self.merge_form_result_inner(state, accumulator, result);
        }
        accumulator.default_method_defns = defns;
        Ok(())
    }

    /// The Pass-1 parameter and result variables of `group`'s
    /// single-signature definitions ([`CheckState::group_shared`]). A
    /// family's clauses are withheld by the calls that select them.
    fn shared_by_definitions(
        forms: &[TopLevel],
        group: &[usize],
        accumulator: &ModuleCheckAccumulator,
    ) -> HashSet<TypeId> {
        group
            .iter()
            .filter_map(|&index| match &forms[index] {
                TopLevel::Defn(defn) if !defn.is_multi_sig() => {
                    accumulator.bodies.registration_for_publication(&defn.name)
                }
                _ => None,
            })
            .flat_map(|body| cranelisp_types::free_vars(&body.fn_type()))
            .collect()
    }

    /// Pass 1 dispatch for one form: register a type def, trait decl,
    /// implementation (as a cluster of one) or signature.
    pub(crate) fn check_form_register(
        &self,
        state: &mut CheckState,
        form: &TopLevel,
        accumulator: &mut ModuleCheckAccumulator,
    ) -> Result<FormCheckResult, CranelispError> {
        match form {
            TopLevel::TypeDef {
                name,
                docstring,
                type_params,
                constructors,
                visibility,
                span,
            } => {
                self.register_type_def(
                    state,
                    name,
                    docstring,
                    type_params,
                    constructors,
                    *visibility,
                    *span,
                )?;
                Ok(FormCheckResult::empty())
            }
            TopLevel::TraitDecl(decl) => {
                self.register_trait_decl(state, decl)?;
                Ok(FormCheckResult::empty())
            }
            TopLevel::TraitImpl(impl_) => {
                // A cluster of one: its frame closes here, on either exit,
                // and an earlier cleanup's refusal is reported, not dropped.
                let mut frame = crate::traits::ImplShellFrame::default();
                let registered = self.register_trait_impl(state, impl_, &mut frame);
                let defaults = self.close_impl_shell_frame_with(state, frame, registered)?;
                let mut result = FormCheckResult::empty();
                result.default_method_defns = defaults;
                Ok(result)
            }
            TopLevel::Defn(defn) => {
                if defn.is_multi_sig() {
                    self.check_form_register_multi_sig(state, defn, accumulator)
                } else {
                    self.check_form_register_single_defn(state, defn, accumulator)
                }
            }
            TopLevel::Expr(_) => {
                // Expr forms should be wrapped as synthetic Defn before reaching here.
                // If they somehow arrive unwrapped, treat as no-op.
                Ok(FormCheckResult::empty())
            }
        }
    }

    /// Register a single-sig defn's signature (Pass 1).
    pub(super) fn check_form_register_single_defn(
        &self,
        state: &mut CheckState,
        defn: &Defn,
        accumulator: &mut ModuleCheckAccumulator,
    ) -> Result<FormCheckResult, CranelispError> {
        let target = BodyTarget::Direct(defn.name.clone());
        accumulator
            .bodies
            .reject_duplicate(&target, &defn.name, defn.span)?;
        // The cluster's own definition replaces a live family of its name,
        // loaded before the cluster registers (`monomorphisation.md` §3.8.7).
        state.overloads.remove(&defn.name);
        state.resolved_overloads.remove(&defn.name);
        state.overload_homes.remove(&defn.name);
        let signature = self.register_defn_signature(state, defn)?;
        let already_checked_trait_method = self.impl_method_checked(state, &defn.name);
        if !already_checked_trait_method {
            accumulator.bodies.register(signature.into_registration(
                target,
                defn.name.clone(),
                defn.span,
            ))?;
        }
        Ok(FormCheckResult::empty())
    }

    /// Register a multi-sig defn: expand variants, register each, register base as Overloaded.
    pub(super) fn check_form_register_multi_sig(
        &self,
        state: &mut CheckState,
        defn: &Defn,
        accumulator: &mut ModuleCheckAccumulator,
    ) -> Result<FormCheckResult, CranelispError> {
        let mut overload_entries = Vec::new();
        let mut written: Vec<Vec<Type>> = Vec::with_capacity(defn.variants.len());
        for (i, variant) in defn.variants.iter().enumerate() {
            let internal_name = Symbol::from(format!("{}__v{}", defn.name, i));
            let target = BodyTarget::MultiSignatureClause {
                group: defn.name.clone(),
                clause: i,
            };
            accumulator
                .bodies
                .reject_duplicate(&target, &internal_name, variant.span)?;
            overload_entries.push((internal_name.clone(), variant.params.len()));

            let internal_defn = Defn {
                name: internal_name.clone(),
                docstring: defn.docstring.clone(),
                variants: vec![DefnVariant {
                    params: variant.params.clone(),
                    body: variant.body.clone(),
                    span: variant.span,
                }],
                visibility: defn.visibility,
                span: variant.span,
            };
            // Register each variant's signature
            let signature = self.register_defn_signature(state, &internal_defn)?;
            written.push(signature.param_types.clone());
            accumulator.bodies.register(signature.into_registration(
                target,
                internal_name,
                variant.span,
            ))?;
        }
        refuse_written_overlap(defn, &written)?;
        state.overloads.insert(defn.name.clone(), overload_entries);

        Ok(FormCheckResult::empty())
    }

    /// Detect constrained polymorphic functions after generalization.
    ///
    /// A function is constrained if its generalized scheme has non-empty constraints.
    /// These functions settle as constrained templates.
    pub(super) fn detect_constrained_fns(
        &self,
        state: &mut CheckState,
        defns: &[&Defn],
    ) -> HashSet<Symbol> {
        // Body checking records the constrained names; this reconstruction
        // reads the settled lifecycle rather than a parallel state marker.
        let mut names = HashSet::new();

        for defn in defns {
            let r = self.current_symbol_table(state);
            if let Some(callable) = r.view().lookup(&defn.name).and_then(Binding::callable)
                && matches!(
                    callable.arm.life,
                    Life::Template {
                        kind: TemplateKind::Constrained,
                        ..
                    }
                )
            {
                names.insert(defn.name.clone());
            }
        }

        names
    }

    /// Create fresh type variables for a function's parameters and return type,
    /// respecting any annotations, and register the signature in the symbol table.
    ///
    /// Returns the signature facts body checking and settlement read.
    /// Shared by the per-form registration path (`check_form_register_single_defn`)
    /// and the multi-sig variant registration to prevent the two paths from
    /// diverging as rings add complexity.
    pub(super) fn register_defn_signature(
        &self,
        state: &mut CheckState,
        defn: &Defn,
    ) -> Result<DefnSignature, CranelispError> {
        // Fast path for trait impl (mangled) methods: if this symbol already
        // has a checked callable entry, AND its name matches the trait-impl mangled
        // form `Trait.method$Type`, it was already type-checked by
        // `check_impl_method`. Reuse its param/ret types rather than
        // allocating fresh type vars — the fresh vars would never be unified
        // (CheckBody short-circuits on `ast: Some`) and would leave the symbol
        // with a spuriously polymorphic scheme after
        // `finalize_check_result_inner`'s generalization pass, breaking trait
        // dispatch (e.g., `(double true)` silently accepting any type).
        //
        // The name-pattern gate avoids false positives on the REPL's
        // synthetic wrapper or regular user defns whose ast was annotated by a prior
        // REPL evaluation.
        if self.impl_method_checked(state, &defn.name) {
            let r = self.current_symbol_table(state);
            if let Some(callable) = r.view().lookup(&defn.name).and_then(Binding::callable)
                && let Type::Fn(param_types, ret_ty) = &callable.arm.scheme.ty
            {
                return Ok(DefnSignature {
                    param_types: param_types.clone(),
                    ret_ty: (*ret_ty.clone()),
                    written_var_scope: HashMap::new(),
                    declared_bounds: Vec::new(),
                });
            }
        }

        // ONE var scope for the whole signature (spec §3.3.1 [S109 W6.3]): a
        // free lowercase type var the author writes in a param annotation mints a
        // fresh FLEXIBLE var carrying that display name, and a repeated name
        // (`[:a x :a y]`) resolves to the SAME var so x and y unify. This map is
        // built fresh PER CALL — multi-arity clauses each go through a separate
        // `register_defn_signature` (via their own `{name}__vN` internal defn,
        // see `check_form_register_multi_sig`), so `:a` in one clause is
        // independent of `:a` in another (fresh scope per clause). It is returned
        // with the signature facts in that occurrence's registered ledger record,
        // then installed by Pass 2 so a body/nested-`fn` `:a` CO-REFERS to the
        // param's var (§3.3.1 co-reference; 0588). A bare written var carries ONLY a name
        // — it is NOT rigid; rigidity lives on the constraint path, and
        // `check_defn_body` seeds `rigid_vars` from asserted-constraint param
        // vars, NOT from this map's values.
        let mut var_map: HashMap<Symbol, TypeId> = HashMap::new();
        let mut param_types = Vec::new();
        let mut declared_bounds = Vec::new();
        for (param, ann) in defn.params() {
            // The one parameter-annotation path (inference §4.6): a stacked
            // run, or a single annotation that names a trait and no type
            // (spec §3.9.3), is a fresh variable carrying its bounds; the
            // bounds are declared, so `generalize` lifts them onto the scheme
            // (§9.2.1). A bare written variable is flexible and only threads
            // co-reference through `var_map`; `check_defn_body` seeds rigidity
            // from the declared bounds, not from this map.
            // A bound type variable inside the annotation is declared too,
            // on its written variable (traits §3.3.4, the `defn` row).
            let param_ty = match ann {
                Some(ann) => {
                    let annotation =
                        self.resolve_param_annotation(state, ann, &mut var_map, None, defn.span)?;
                    for (subject, bound) in annotation.bounds {
                        let subject_name = if annotation.ty == Type::Var(subject) {
                            BoundSubject::Parameter(param.clone())
                        } else {
                            let written = var_map
                                .iter()
                                .find(|(_, id)| **id == subject)
                                .map(|(name, _)| name.clone())
                                .unwrap_or_else(|| param.clone());
                            BoundSubject::WrittenVariable(written)
                        };
                        state
                            .active_constraints
                            .add(subject, bound.clone(), defn.span);
                        declared_bounds.push(DeclaredBound {
                            subject,
                            subject_name,
                            bound,
                        });
                    }
                    annotation.ty
                }
                None => self.fresh_var(),
            };
            param_types.push(param_ty);
        }
        let ret_ty = self.fresh_var();

        let fn_type = Type::Fn(param_types.clone(), Box::new(ret_ty.clone()));
        let scheme = mono(fn_type);

        // Pass 1 declares only the signature. `Life::Declared { prior }` is the
        // sole redefinition carrier: it preserves any displaced concrete slot
        // and code owner until checked settlement either reuses them or the
        // enclosing transaction fails. The private body ledger independently
        // retains the source body until that final settlement window.
        let mut table = self.current_symbol_table_mut(state);
        let origin = CallableOrigin::Plain;
        table
            .declare(
                defn.name.clone(),
                scheme,
                defn.params().iter().map(|(n, _)| n.clone()).collect(),
                defn.docstring.clone(),
                0,
                origin,
                defn.visibility,
            )
            .map_err(crate::result::lifecycle_error)?;

        Ok(DefnSignature {
            param_types,
            ret_ty,
            written_var_scope: var_map,
            declared_bounds,
        })
    }

    /// Pass 4 (batch): scan all defn bodies for calls to constrained functions
    /// and generate monomorphised specializations.
    /// S84 Wave 1b (FIXME 0374/0378 issue 3, Principle 20): register discovered
    /// `test-*` entry points as monomorphisation ROOTS, like `main`.
    ///
    /// The TOTAL slot gate (`slot ⟺ is_concrete()`) makes a result-only-var test
    /// fn (`(defn test-x [] None)` → `(Fn [] (Option a))`) slot-less `Polymorphic`.
    /// But a test fn is an ENTRY POINT — the discovery readers
    /// (`discover_test_names` / `discover_eligible_tests`) need a concrete
    /// `(Fn [] (Option String))` instance to invoke. So we register each such test
    /// fn as a root: recheck its body at the expected entry type
    /// `(Fn [] (Option String))` and re-register a `Concrete{slot}` entry UNDER THE
    /// BARE NAME (no `name$T` mangling — one fixed entry type per test fn). This
    /// mirrors `main`'s `(IO t)→(IO Int)` finalisation, and keeps int's names-only
    /// discovery reader byte-identical (the slot now rides the concrete instance
    /// under the same name).
    ///
    /// Only the **degenerate** shape needs this: a well-formed test fn
    /// (`(defn test-x [] (if c None (Some "msg")))`) already pins `(Option String)`
    /// and is already `Concrete{slot}` — its scheme is concrete, so it is not
    /// `Polymorphic` and is skipped here. A param-polymorphic def is excluded
    /// by the nullary requirement.
    ///
    /// The root set is enumerated by the SAME syntactic+shape filter the discovery
    /// readers use (no int→typecheck call): bare name `test-*`, nullary, current
    /// scheme `(Fn [] (Option a))` with the result var free (the only carve-out
    /// customer). A test fn whose body forces a NON-`String` `(Option …)` (or any
    /// other concrete result) is already `Concrete` and not seen here.
    pub(super) fn register_test_fn_mono_roots(
        &self,
        state: &mut CheckState,
        bodies: &mut BodyLedger,
    ) -> Result<(), CranelispError> {
        // Enumerate eligible checked test-fn bodies plus the Option FQTypeName
        // from their declared result type. Collect first (no mutable overlap),
        // then recheck and refine the same ledger records.
        let candidates: Vec<(Symbol, DefnVariant, cranelisp_types::FQTypeName)> = bodies
            .checked_bodies()
            .filter_map(|body| {
                let name = &body.registration.publication_name;
                if !name.as_ref().starts_with("test-") {
                    return None;
                }
                let callable = self
                    .current_symbol_table(state)
                    .view()
                    .lookup(name)
                    .and_then(Binding::callable)
                    .cloned()?;
                // Must be nullary with a result-only free var — shape
                // `(Fn [] (Option a))` (a is unbound). A concrete-result test
                // fn has no free result variable and therefore does not
                // reach this shape; a parameter-polymorphic def has params.
                let Type::Fn(params, ret) = &callable.arm.scheme.ty else {
                    return None;
                };
                if !params.is_empty() {
                    return None;
                }
                // The result must be `(Option <var>)` — the degenerate
                // `(defn test-x [] None)` shape. Anything else (a bare result
                // var, a non-Option ADT) is not a test-discovery entry. Keep
                // the actual FQTypeName so the concrete instance uses Option's
                // real home module (not a hardcoded one).
                let Type::ADT(fqtn, args) = ret.as_ref() else {
                    return None;
                };
                if fqtn.name.as_ref() != "Option" || args.len() != 1 {
                    return None;
                }
                if !matches!(args[0], Type::Var(_)) {
                    return None;
                }
                Some((name.clone(), body.ast.clone(), fqtn.clone()))
            })
            .collect();

        for (name, variant, option_fqtn) in candidates {
            // Recheck the body at the expected entry type `(Fn [] (Option String))`
            // — the discovery contract's fixed entry type (`test_scheme_is_eligible`).
            // The degenerate body `None` unifies trivially (`a -> String`).
            let option_string = Type::ADT(option_fqtn, vec![Type::String]);
            let mut wrap_defn = Defn {
                name: name.clone(),
                docstring: None,
                variants: vec![variant.clone()],
                visibility: Visibility::Public,
                span: variant.span,
            };
            let recheck =
                self.recheck_body_for_mono(state, &mut wrap_defn, &[], &option_string, None, None);
            // If the body cannot be concretised at `(Option String)` (e.g. it
            // forces a different concrete `Option` instance), leave the
            // checked declaration untouched — discovery's eligibility filter will
            // correctly skip a non-`(Option String)` test fn.
            let Ok((resolutions, mono_expr_types)) = recheck else {
                continue;
            };

            // Annotate the body and apply the final substitution so the backend
            // codegens the concrete instance (mirrors `register_mono_entry`).
            let mut concrete_defn = Defn {
                name: name.clone(),
                docstring: None,
                variants: vec![DefnVariant {
                    params: variant.params.clone(),
                    body: variant.body.clone(),
                    span: variant.span,
                }],
                visibility: Visibility::Public,
                span: variant.span,
            };
            annotate_defn_from_maps(
                &mut concrete_defn,
                &mono_expr_types,
                &resolutions.resolved_calls,
            );
            apply_subst_to_defn(&state.subst, &mut concrete_defn);

            let concrete_scheme = mono(Type::Fn(vec![], Box::new(option_string.clone())));
            state
                .method_resolutions
                .resolved_calls
                .extend(resolutions.resolved_calls);
            state
                .method_resolutions
                .pattern_ctors
                .extend(resolutions.pattern_ctors);
            state
                .method_resolutions
                .var_refs
                .extend(resolutions.var_refs);
            state
                .method_resolutions
                .apply_refs
                .extend(resolutions.apply_refs);
            state.expr_types.extend(mono_expr_types);
            if let Some(ast) = concrete_defn.variants.into_iter().next() {
                if let Some(body) = bodies.checked_mut_for_publication(&name) {
                    *body.ast = ast;
                }
                self.current_symbol_table_mut(state)
                    .update_declared_scheme(&name, concrete_scheme)
                    .map_err(crate::result::lifecycle_error)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;

/// Refuse a family two of whose same-arity clauses have written signatures
/// that unify (spec §5.1.2; monomorphisation §11.3.3). `written` holds each
/// clause's registered parameter tuple, read before any body is inferred, so
/// no settled type reaches the judgment. Located at the later clause.
fn refuse_written_overlap(defn: &Defn, written: &[Vec<Type>]) -> Result<(), CranelispError> {
    for (later, params) in written.iter().enumerate() {
        if let Some(earlier) = written[..later]
            .iter()
            .position(|prior| crate::overlap::parameter_tuples_unify(prior, params))
        {
            return Err(CranelispError::TypeError {
                message: format!(
                    "ambiguous dispatch for '{}': the {}-arg arity clauses \
                     #{} and #{} have unifiable (overlapping) parameter types \
                     — a call matching one matches both signatures (spec \
                     §5.1.1 dispatch coherence); make their parameter types \
                     disjoint",
                    defn.name,
                    params.len(),
                    earlier + 1,
                    later + 1
                ),
                location: ErrorLocation::from_span(defn.variants[later].span),
            });
        }
    }
    Ok(())
}
