//! Macro recognition + source-checkpoint compilation + expansion walk (S87 §1.1
//! extraction from `process_form.rs`).
//!
//! The macro family threaded through Pass-2: `SymbolTableMacroResolver` (the
//! recognition driver for `expand_sexp_recursive`, with the prelude outer-scope
//! fallback), `try_expand_sexp` (scopes the resolver borrows to the expansion
//! phase; cross-module hygiene is the expander's), source checkpoint
//! compilation (`compile_macro_if_needed`). Single concern: recognize a macro
//! head and ensure its clause code is in memory, then expand. The clause
//! *codegen* lives in `macro_clause.rs`; this module drives it.

use std::collections::BTreeSet;

use cranelisp_types::{CranelispError, Decl, FQSymbol, ModuleFullPath, ReferenceScope, Sexp, Span};

use crate::cache::dependency_record::{PreludeEdge, reference_edges};
use crate::expander::{self, MacroInvokeError, MacroResolver};
use crate::scheduler::{CachedLoadAnswer, CompileScheduler, SchedulerError};
use crate::worker::{ModuleCompiler, handle_cached_codegen};

use super::macro_clause::{MacroCheckpoint, MacroClauseEnv, compile_macro_checkpoint};

// ---------------------------------------------------------------------------
// SymbolTableMacroResolver — on-demand macro resolution from symbol tables
// ---------------------------------------------------------------------------

/// Recognition driver for the live in-place expansion walk
/// (`expand_sexp_recursive`).
///
/// `recognize` recognizes a macro head through `expander::recognize_macro_head`.
/// It never compiles clauses from source. Its one side effect: before
/// returning a macro, it settles the cached-object load of every module the
/// macro's clauses can reach, claiming and running a load or waiting for the
/// restore or another claimant to finish it, and refuses the expansion when a
/// reached load failed (`design/int/int.md` §7.1).
/// Execution is the walk's single `JitMacroExpander`
/// (`design/int/int.md` §6.8).
pub(super) struct SymbolTableMacroResolver<'a> {
    /// Per-module symbol tables (DashMap, interior mutability).
    pub(super) symbol_tables: &'a dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    /// Current module path (starting point for symbol lookup).
    pub(super) current_module: ModuleFullPath,
    /// Module-path aliases — fed to `resolve_macro_head` for qualified refs.
    pub(super) module_aliases: &'a cranelisp_types::ModuleAliases,
    /// Per-module prelude-fallback bits — fed to `recognize_macro_head` so a
    /// prelude-provided macro (`cond`/`when`/`str`/…) is recognized from a user
    /// module via the implicit outer scope (S78 §2; public-only per I-1).
    pub(super) prelude_fallback: &'a cranelisp_typecheck::PreludeFallback,
    /// Scheduler — answers each reached module's cached-object load.
    pub(super) scheduler: &'a CompileScheduler,
    /// Shared state for running a claimed cached-object load. A session always
    /// supplies it; `None` serves only fixtures in which no load is claimable.
    pub(super) shared_state: Option<&'a crate::session_v4::SharedState>,
    /// FQ auto-loading (FIXME 0268, spec §9.3.6): set when `recognize`
    /// encounters an FQ macro head `mod/macro` whose `mod` is not yet loaded.
    /// `try_expand_sexp` reads this after the walk and signals the worker loop
    /// to load the dependency and resume the referencing form. `recognize`
    /// returns `Ok(None)` in this case (treats the head as an ordinary call for
    /// the duration of this aborted walk), so the captured module is the
    /// only signal that a block is needed.
    pub(super) blocked_on_fq_module: Option<ModuleFullPath>,
    /// The alias-substituted module of every qualified head recognised as a
    /// macro (`design/int/int.md` §7.6.2): the expansion leaves no reference
    /// to it, so typecheck cannot record it.
    pub(super) macro_lookup_dependencies: BTreeSet<ModuleFullPath>,
    /// Every macro recognised during the walk, by canonical identity.
    pub(super) recognised_macros: BTreeSet<FQSymbol>,
    /// Waits in place for a qualified head's unloaded module: drives it,
    /// waits and settles, so the walk goes on where it stands
    /// (`design/int/s127-module-load-drive.md` §2.3, *Waiting is in place*).
    /// `None` records the module in `blocked_on_fq_module` instead.
    pub(super) waiter:
        Option<&'a mut dyn FnMut(&ModuleFullPath, Span) -> Result<(), CranelispError>>,
    /// The expansion ids of the walk's template symbols (§5.2): the entry's
    /// when an emitted form is expanded, else the written form's own.
    pub(super) expansion_ids: &'a mut expander::template_scope::ExpansionIds,
}

impl MacroResolver for SymbolTableMacroResolver<'_> {
    fn symbol_tables(&self) -> &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> {
        self.symbol_tables
    }

    fn recognize(
        &mut self,
        name: &str,
        scope: &ReferenceScope,
        span: Span,
    ) -> Result<Option<FQSymbol>, CranelispError> {
        let found = self.recognize_scoped(name, scope, span);
        // A head the group's declaration returned to `Enclosing` is the
        // group's (§5.8 item 4), not a template reference the census counts.
        if let Ok(Some(fq)) = &found
            && matches!(scope, ReferenceScope::Module(_))
            && crate::template_census::enabled()
        {
            let resolution = crate::template_census::Resolution {
                symbol_tables: self.symbol_tables,
                module_aliases: self.module_aliases,
                prelude_fallback: self.prelude_fallback,
            };
            crate::template_census::observe_head(&resolution, &self.current_module, name, span, fq);
        }
        found
    }

    fn expansion_ids(&mut self) -> &mut expander::template_scope::ExpansionIds {
        self.expansion_ids
    }
}

impl SymbolTableMacroResolver<'_> {
    /// Recognition of `name`, a head symbol of `scope`, as a macro head
    /// (`design/int/expansion-qualification-scope.md` §5.3).
    fn recognize_scoped(
        &mut self,
        name: &str,
        scope: &ReferenceScope,
        span: Span,
    ) -> Result<Option<FQSymbol>, CranelispError> {
        let referring = expander::reading_module(scope, &self.current_module).clone();
        // FQ auto-loading (FIXME 0268, spec §9.3.6): an FQ head `mod/macro`
        // whose `mod` is not yet loaded cannot be recognised as a macro yet —
        // `resolve_macro_head` would surface `QualifiedModuleUnknown`. Capture
        // the unloaded module so `try_expand_sexp` can signal the worker loop
        // to load it and resume; return `Ok(None)` for this aborted walk. The
        // module is loaded with import's file-resolution rules (orchestrator-
        // owned). Once loaded, the resumed walk recognises the macro normally.
        // A `:`-prefixed symbol is a TYPE ANNOTATION (`:Int`, `:primitives/Int`,
        // `:core.option/Option`), NOT a module-qualified value reference — it
        // must never be treated as an FQ-autoload candidate. Without this skip,
        // `:primitives/Int` splits into `mod_part = ":primitives"` and the
        // recogniser registers a bogus blocked FQ-module dep `:primitives`,
        // contaminating resolution (the field type then fails with
        // `unknown type 'primitives' (from module '')`). The sibling
        // (FIXME 0322).
        let mut qualifier = None;
        if !name.starts_with(':')
            && let Some((mod_part, _sym_part)) = name.split_once('/')
        {
            // Resolve the module part through the session alias table FIRST
            // (§8.6.6). A `(mod util)` declaration registers a short-name
            // alias `util -> <parent>.util` (and `(import [(target alias)])`
            // registers `<owner>.alias -> target`); the loaded module's
            // identity is its full path (§8.1), so the verbatim `mod_part`
            // need not be a stored module path. Substituting before the
            // contains-key check means a bare submodule qualified ref
            // (`util/helper`) loads/finds `<parent>.util` rather than hunting
            // a non-existent module literally named `util` (FIXME 0121).
            //
            // `None` is `super` in a top-level module: no module to load or
            // wait on, and `resolve_macro_head` refuses it as
            // `NoParentModule` (int §6.9.2).
            qualifier = cranelisp_types::substitute_module_alias(
                self.module_aliases,
                &referring,
                &ModuleFullPath::from(mod_part),
            );
            if let Some(dep) = &qualifier
                && !self.symbol_tables.contains_key(dep)
            {
                match self.waiter.as_mut() {
                    Some(wait) => wait(dep, span)?,
                    None => {
                        self.blocked_on_fq_module = Some(dep.clone());
                        return Ok(None);
                    }
                }
            }
        }

        // Step 1: RECOGNITION via the LOCKED types primitive
        // (`cranelisp_types::ResolutionScope::resolve_macro_head` over a committed `View`,
        // `macro-availability-model.md` §5). Zero int→typecheck dependency;
        // handles imports/reexports/aliases/visibility uniformly. A non-macro
        // or forward reference yields `Ok(None)` (head flows on as an ordinary
        // call per the locked defmacro-before-use rule).
        let fq = match expander::recognize_scoped_macro_head(
            self.symbol_tables,
            self.module_aliases,
            self.prelude_fallback,
            &self.current_module,
            (name, scope),
            span,
        )? {
            Some(fq) => fq,
            None => return Ok(None),
        };
        if !is_macro_entry(self.symbol_tables, &fq) {
            return Ok(None);
        }
        self.macro_lookup_dependencies.extend(qualifier);
        self.recognised_macros.insert(fq.clone());

        // Step 2: a clause runs compiled code from its home's GOT and from
        // every module that code can call. Settle each of their cached loads
        // first. A clause still missing afterwards fails execution with
        // `MacroInvokeError::Aborted`; resolution never recompiles a clause
        // from source.
        self.settle_clause_reach(&fq, span)?;

        Ok(Some(fq))
    }
}

impl SymbolTableMacroResolver<'_> {
    /// Settle the cached-object load of every module `fq`'s clauses can
    /// reach: its home and, transitively, each reached module's reference
    /// edges (`design/int/int.md` §7.1, *Load before clause execution*).
    ///
    /// One load at a time, and a module's load settles before its edges are
    /// read, because a module still held may not have registered its own. The
    /// expanding module is fresh and is never asked, but its edges are
    /// followed. No symbol-table guard is held across a claim request, a wait
    /// or a load, because a load writes the tables.
    fn settle_clause_reach(&self, fq: &FQSymbol, span: Span) -> Result<(), CranelispError> {
        if !self.scheduler.has_unsettled_cached_load() {
            return Ok(());
        }
        let mut seen = BTreeSet::from([fq.module.clone()]);
        let mut reach = vec![fq.module.clone()];
        while let Some(module) = reach.pop() {
            if module != self.current_module {
                self.settle_cached_load(&module)
                    .map_err(|refusal| aborted_expansion(fq, span, &refusal))?;
            }
            for edge in self.reference_edges_of(&module) {
                if seen.insert(edge.clone()) {
                    reach.push(edge);
                }
            }
        }
        Ok(())
    }

    /// Claim and run `module`'s cached load, or wait while it is held or
    /// claimed elsewhere, until it is loaded or there is none to run.
    fn settle_cached_load(&self, module: &ModuleFullPath) -> Result<(), SchedulerError> {
        loop {
            match self.scheduler.claim_or_await_cached_load(module) {
                CachedLoadAnswer::Loaded | CachedLoadAnswer::NoCachedLoad => return Ok(()),
                CachedLoadAnswer::Refused(refusal) => return Err(refusal),
                CachedLoadAnswer::Claimed(claim) => match self.shared_state {
                    Some(shared) => handle_cached_codegen(claim, shared),
                    None => unreachable!(
                        "invariant: a cached load is registered only by a session's restore \
                         walk, and a session's recogniser carries its shared state"
                    ),
                },
                CachedLoadAnswer::Pending => {
                    unreachable!("invariant: claim_or_await_cached_load never answers Pending")
                }
            }
        }
    }

    /// `module`'s reference edges, read from its live table.
    fn reference_edges_of(&self, module: &ModuleFullPath) -> BTreeSet<ModuleFullPath> {
        let fallback = self.prelude_fallback.get(module).is_some_and(|bit| *bit);
        let prelude = PreludeEdge::of(fallback, self.symbol_tables);
        self.symbol_tables
            .get(module)
            .map(|table| reference_edges(module, &table, prelude))
            .unwrap_or_default()
    }
}

/// The aborted-expansion error for a clause whose reach could not load.
fn aborted_expansion(fq: &FQSymbol, span: Span, refusal: &SchedulerError) -> CranelispError {
    MacroInvokeError::Aborted {
        fq: fq.clone(),
        message: format!("its clause cannot run: {refusal}"),
        span,
    }
    .into()
}

/// Whether the **already-resolved** canonical entry `fq` is a macro. `fq`
/// addresses the home module + canonical symbol that
/// `cranelisp_types::ResolutionScope::resolve_macro_head` chain-followed to
/// (imports/aliases/visibility already applied), so this is a single direct
/// lookup. It is not when the entry is absent or another kind (a forward
/// reference or a non-macro shadowing the name).
fn is_macro_entry(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    fq: &FQSymbol,
) -> bool {
    symbol_tables.get(&fq.module).is_some_and(|table| {
        table
            .get(fq.symbol.as_ref())
            .is_some_and(|entry| matches!(entry.declaration, Decl::Macro(_)))
    })
}

/// Outcome of attempting macro expansion on a single Pass-2 form.
pub(super) enum ExpandOutcome {
    /// Expansion ran to fixpoint. `sexp` is `Some` when the result differs
    /// from the input and `None` when the input was not a macro call.
    Expanded { sexp: Option<Sexp> },
    /// Expansion encountered an FQ macro head `mod/macro` whose module is not
    /// yet loaded (FIXME 0268). The caller loads `dep` and expands the form
    /// again; the aborted walk's recognitions are discarded with it.
    BlockedOnFqModule { dep: ModuleFullPath },
}

/// Expand one form with a resolver whose borrows end before this returns.
///
/// The resolver is dropped before the caller builds or checks the expanded
/// form, so `ctx` is free again on return
/// (`design/int/int.md` §6.8).
pub(super) fn try_expand_sexp(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    sexp: &Sexp,
) -> Result<ExpandOutcome, CranelispError> {
    // The resolver borrows only the symbol tables + resolution scope (macro
    // recognition/drive); it does not touch `CheckState` or the accumulator.
    let (result, blocked_on) = {
        let mut ids = expander::template_scope::ExpansionIds::new(module, sexp);
        let mut resolver = SymbolTableMacroResolver {
            symbol_tables: ctx.symbol_tables,
            current_module: module.clone(),
            module_aliases: ctx.module_aliases,
            prelude_fallback: ctx.prelude_fallback,
            scheduler: ctx.scheduler,
            shared_state: ctx.shared_state,
            blocked_on_fq_module: None,
            macro_lookup_dependencies: BTreeSet::new(),
            recognised_macros: BTreeSet::new(),
            waiter: None,
            expansion_ids: &mut ids,
        };

        let r = expander::expand_sexp_recursive(sexp.clone(), &mut resolver, 0, None).map(
            |mut expanded| {
                expander::template_scope::pass_expansion(&mut expanded, resolver.expansion_ids);
                expanded
            },
        );
        (r, resolver.blocked_on_fq_module.take())
        // resolver dropped here, releasing its borrows of `ctx`
    };

    // An FQ macro head named an unloaded module — signal the worker loop to
    // load it and resume (FIXME 0268). Surface this before propagating any
    // expansion error, since the aborted walk may itself have errored on the
    // unrecognised FQ head.
    if let Some(dep) = blocked_on {
        return Ok(ExpandOutcome::BlockedOnFqModule { dep });
    }

    let expanded = result?;

    // Each expansion was stamped as it returned, and the pass ran above
    // (`design/int/expansion-qualification-scope.md` §5.2, §5.4).
    let expanded = (expanded != *sexp).then_some(expanded);
    Ok(ExpandOutcome::Expanded { sexp: expanded })
}

// ---------------------------------------------------------------------------
// Macro expansion for Pass 2
// ---------------------------------------------------------------------------

/// Compile and publish one complete source-ordered macro checkpoint.
///
/// No dependency pre-walk: the former transitive-callee walk was deleted in
/// S76 (see the in-body note below) — the locked macro-availability model
/// forbids a clause from calling a same-module non-macro definition at
/// expansion time, so a clause's callees are either dependency-module
/// functions (already compiled by ordinary module compilation) or same-module
/// macros (compiled in source order). The ordinary prepared-commit publisher
/// installs the parent and all active clauses together.
pub(super) fn compile_macro_if_needed(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    info: &cranelisp_frontend::DefmacroInfo,
    macro_sexp: &Sexp,
    written_origin: Option<cranelisp_types::Span>,
    facts: &super::AuthoredFacts,
    attempt: &super::AttemptFacts,
) -> Result<Option<ModuleFullPath>, CranelispError> {
    // The checkpoint is a publication point: a macro over a live
    // macro-generated definition is refused before it publishes
    // (`design/int/s125-binary-clean.md` §4.6, R2).
    super::refuse_generated_redefinition(
        ctx.introspection,
        attempt,
        &FQSymbol {
            module: module.clone(),
            symbol: info.name.clone(),
        },
        &facts.origin,
        macro_sexp.span(),
    )?;
    // S76 W-Macro (fire B): the dead `block_for_macro_codegen` dep-walk
    // (`collect_transitive_uncompiled_deps` + the notify-loop) is DELETED, not
    // wired (`macro-availability-model.md` §5). The locked decision FORBIDS a
    // macro clause from calling a same-module non-macro definition at expansion
    // time (round-trip safety, §2), so a clause's callees are dependency
    // functions (compiled before, by ordinary module compilation) or same-module
    // macros (compiled in source order) — there is no same-module-`defn`-callee
    // with an empty GOT slot to pre-compile here.

    let env = MacroClauseEnv {
        symbol_tables: ctx.symbol_tables,
        module_aliases: ctx.module_aliases,
        prelude_fallback: ctx.prelude_fallback,
        shared_state: ctx.shared_state,
        registration: ctx.registration,
    };
    match compile_macro_checkpoint(
        &env,
        module,
        info,
        macro_sexp,
        written_origin,
        attempt,
        None,
    )? {
        MacroCheckpoint::Published => Ok(None),
        MacroCheckpoint::Gap(gap) => {
            super::macro_checkpoint_gap_target(ctx, attempt, &gap, macro_sexp.span()).map(Some)
        }
        MacroCheckpoint::AwaitMember(member) => Ok(Some(member)),
    }
}
