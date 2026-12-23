//! Macro expansion: the int-side **execution** half of the two-jobs split
//! (`design/arch/macro-expansion-ownership.md` §1 "Binary").
//!
//! Per the S76 W-Macro LOCKED decision (`macro-availability-model.md` §5),
//! macro **recognition** is a `cranelisp-types` query
//! (`cranelisp_types::ResolutionScope::resolve_macro_head` over a caller-chosen [`View`]) and
//! macro **execution** is int's capability. This module provides:
//!
//! - [`JitMacroExpander`] — execution over the invocation core
//!   (JIT call + `Sexp`↔heap marshal). This is the only crate that may touch
//!   the JIT + runtime.
//! - The invocation core (`find_matching_clause`, `invoke_clause`) that it
//!   wraps.
//!
//! The binary's `process_form::process_cluster_once` drives
//! [`expand_sexp_recursive`] before typechecking. Workers enter through
//! `cluster::process_cluster`; eval and redefinition use the shared core.
//! [`MacroResolver`] recognises heads and compiles clauses on demand;
//! every invocation goes through [`JitMacroExpander`].
//!
//! [`View`]: cranelisp_types::View

use cranelisp_types::{
    CranelispError, Decl, ErrorLocation, FQSymbol, Life, MacroParam, ModuleAliases, ModuleFullPath,
    QuoteHead, Realization, ReferenceScope, ResolutionScope, Sexp, Span, Symbol, View, quote_head,
};

use crate::code::Code;
use crate::marshal;
use template_scope::Scope;

#[cfg(test)]
mod binding_tests;
#[cfg(test)]
mod caller_text_tests;
#[cfg(test)]
mod module_phase_tests;
#[cfg(test)]
mod scoped_head_tests;
pub(crate) mod template_scope;
#[cfg(test)]
mod trap_dispositions_tests;

/// Maximum recursion depth for macro expansion.
pub(crate) const EXPANSION_DEPTH_LIMIT: usize = 100;

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

/// Pre-codegen clause shape. It carries no pointer and cannot be invoked.
pub(crate) struct MacroClauseDescriptor {
    pub(crate) clause_index: usize,
    /// Fixed parameter patterns (for clause matching).
    pub(crate) params: Vec<MacroParam>,
    /// Rest parameter name, if variadic.
    pub(crate) rest_param: Option<Symbol>,
}

#[derive(Clone, Copy)]
enum MacroClauseAbi {
    /// `extern "C" fn(i64, i64) -> i64`: the argument list and the call's
    /// identity, both owned, to an owned `Sexp`.
    SexpListAndIdentityToSexpI64V2,
}

/// Published, invocable clause state. A live owner and non-null entry point
/// are required by representation.
pub(crate) struct ExecutableMacroClause {
    entry: std::ptr::NonNull<u8>,
    owner: Code,
    abi: MacroClauseAbi,
}

// ---------------------------------------------------------------------------
// JitMacroExpander
// ---------------------------------------------------------------------------

/// Why a macro invocation produced no output form. `Display` renders the
/// macro and the message and no span: the caller locates its own error, and
/// that error states the position.
#[derive(Debug)]
pub(crate) enum MacroInvokeError {
    /// The invocation could not run to completion: the macro has no executable
    /// clause, or running the clause or reading its result failed.
    Aborted {
        fq: FQSymbol,
        message: String,
        span: Span,
    },
    /// No clause of the macro matches the arguments.
    Malformed {
        fq: FQSymbol,
        message: String,
        span: Span,
    },
}

impl std::fmt::Display for MacroInvokeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MacroInvokeError::Aborted { fq, message, .. } => {
                write!(f, "macro `{fq}` aborted: {message}")
            }
            MacroInvokeError::Malformed { fq, message, .. } => {
                write!(f, "macro `{fq}` returned malformed sexp: {message}")
            }
        }
    }
}

impl From<MacroInvokeError> for CranelispError {
    fn from(error: MacroInvokeError) -> Self {
        let message = error.to_string();
        let (MacroInvokeError::Aborted { span, .. } | MacroInvokeError::Malformed { span, .. }) =
            error;
        CranelispError::MacroError {
            message,
            location: ErrorLocation::from_span(span),
        }
    }
}

/// The **execution** half of the macro two-jobs split.
///
/// Recognition (is this head a macro? which `FQSymbol`?) is done by the
/// orchestrator via `cranelisp_types::ResolutionScope::resolve_macro_head` over a committed
/// [`View`]; the orchestrator then calls [`Self::invoke_expansion`] with the
/// recognized macro's `fq`, the call's argument `Sexp`s, and the call span.
/// It:
///
/// 1. reads the macro's `clauses_meta` from `symbol_tables[fq.module][fq.symbol]`
///    (the `DefKind::Macro` entry),
/// 2. selects the matching clause by arity/bracket-shape,
/// 3. loads the matched clause's JIT'd code pointer from its GOT slot
///    (clause functions are normal per-module GOT fns named
///    after `cranelisp_types::macro_clause_name`),
/// 4. marshals the args, invokes the clause, unmarshals the
///    result, and rewrites every node's span to a fresh synthetic span.
///
/// It holds only a shared borrow of the committed code+GOT store.
pub(crate) struct JitMacroExpander<'a> {
    /// Committed per-module symbol tables — clause `clauses_meta` + GOT-stored
    /// clause code pointers are read from here.
    pub(crate) symbol_tables: &'a dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
}

impl JitMacroExpander<'_> {
    /// Run the clause of macro `fq` that matches `args` and return its output,
    /// every node carrying a fresh synthetic span, with which output symbols
    /// are the caller's text (`design/int/expansion-qualification-scope.md`
    /// §2.7). `args` are passed unexpanded, `fq` is a recognised macro's
    /// canonical identity, and `identity` is this invocation's
    /// ([`template_scope::ExpansionIds::next_identity`]). A macro with no
    /// executable clause is refused; no absent code is called.
    pub(crate) fn invoke_expansion(
        &self,
        fq: &FQSymbol,
        args: &[Sexp],
        identity: &str,
        call_span: Span,
    ) -> Result<marshal::Expansion, MacroInvokeError> {
        // Read parent metadata, select the exact clause, and lease its pointer
        // plus owner from one coherent module snapshot. The read guard is
        // released before any macro code executes.
        let (descriptors, selected) =
            self.macro_execution_snapshot(fq, args)
                .ok_or_else(|| MacroInvokeError::Aborted {
                    fq: fq.clone(),
                    message: format!(
                        "macro `{}/{}` has no compiled clauses in its home module \
                     (orchestrator-sequencing bug — clause not in memory)",
                        fq.module, fq.symbol
                    ),
                    span: call_span,
                })?;

        let selected =
            selected.ok_or_else(|| no_matching_clause_error(fq, &descriptors, args, call_span))?;
        let clause_index = selected.0;
        let executable = selected.1.ok_or_else(|| MacroInvokeError::Aborted {
            fq: fq.clone(),
            message: format!(
                "macro `{}/{}` clause {} is not in memory \
                     (orchestrator-sequencing bug)",
                fq.module, fq.symbol, clause_index
            ),
            span: call_span,
        })?;

        // 4. Marshal + invoke + unmarshal.
        invoke_clause(&executable, args, identity, &fq.module, call_span)
            .map_err(|e| macro_error_to_invoke_error(fq, call_span, e))
    }
}

/// Build the `no matching clause` diagnostic for a multi-clause macro whose
/// arguments matched no clause, anchored at the user-call span (`call_span`)
/// with the clause set's accepted arities surfaced (FIXME 0485).
///
/// `call_span` is the span threaded down the expansion recursion — the ORIGINAL
/// top-level user call, not the synthetic recursive-expansion offset, so the
/// inner [`MacroInvokeError`] `Display` renders a real source position. The
/// arity hint is derived from the actual [`MacroClauseDescriptor`] shapes (see
/// [`describe_clause_arities`]), so it is correct for ANY multi-clause macro,
/// not just `cond`.
fn no_matching_clause_error(
    fq: &FQSymbol,
    clauses: &[MacroClauseDescriptor],
    args: &[Sexp],
    call_span: Span,
) -> MacroInvokeError {
    MacroInvokeError::Malformed {
        fq: fq.clone(),
        message: format!(
            "no matching clause for macro `{}/{}` with {} argument(s); \
             clauses accept {} argument(s)",
            fq.module,
            fq.symbol,
            args.len(),
            describe_clause_arities(clauses),
        ),
        span: call_span,
    }
}

/// Describe the argument arities a macro's clause set accepts, derived from the
/// actual [`MacroClauseDescriptor`] shapes: each clause's fixed parameter
/// count, with a trailing `+` when a `rest_param` makes the clause variadic ("N
/// or more"). Duplicate arities are collapsed and the distinct descriptions
/// joined for display (e.g. `"1 or 2+"`, `"0, 1 or 3+"`, `"2"`).
///
/// General over any multi-clause macro — nothing here is `cond`-specific.
fn describe_clause_arities(clauses: &[MacroClauseDescriptor]) -> String {
    let mut descs: Vec<String> = Vec::new();
    for c in clauses {
        let n = c.params.len();
        let desc = if c.rest_param.is_some() {
            format!("{n}+")
        } else {
            format!("{n}")
        };
        if !descs.contains(&desc) {
            descs.push(desc);
        }
    }
    match descs.len() {
        0 => "no".to_string(),
        1 => descs.pop().unwrap_or_default(),
        _ => {
            let last = descs.pop().unwrap_or_default();
            format!("{} or {}", descs.join(", "), last)
        }
    }
}

impl JitMacroExpander<'_> {
    /// Snapshot parent metadata, exact clause identity, ABI, pointer, and code
    /// owner under one module read guard. The returned owner keeps the emitted
    /// code alive after the guard is dropped and during invocation.
    fn macro_execution_snapshot(
        &self,
        fq: &FQSymbol,
        args: &[Sexp],
    ) -> Option<(
        Vec<MacroClauseDescriptor>,
        Option<(usize, Option<ExecutableMacroClause>)>,
    )> {
        let table = self.symbol_tables.get(&fq.module)?;
        let Decl::Macro(declaration) = &table.get(fq.symbol.as_ref())?.declaration else {
            return None;
        };
        let descriptors: Vec<MacroClauseDescriptor> = declaration
            .clauses
            .iter()
            .enumerate()
            .map(|(clause_index, clause)| MacroClauseDescriptor {
                clause_index,
                params: clause.params.clone(),
                rest_param: clause.rest_param.clone(),
            })
            .collect();
        let Some(descriptor) = find_matching_clause(&descriptors, args) else {
            return Some((descriptors, None));
        };
        let clause_index = descriptor.clause_index;
        let clause = declaration.clauses.get(clause_index)?;
        let Life::Concrete {
            slot,
            realization: Realization::Body {
                code: Some(code), ..
            },
            ..
        } = &clause.callable.life
        else {
            return Some((descriptors, Some((clause_index, None))));
        };
        let ptr = table.got.load_slot(slot.index());
        if ptr.is_null() {
            Some((descriptors, Some((clause_index, None))))
        } else {
            let entry = std::ptr::NonNull::new(ptr.cast_mut())?;
            Some((
                descriptors,
                Some((
                    clause_index,
                    Some(ExecutableMacroClause {
                        entry,
                        owner: code.clone(),
                        abi: MacroClauseAbi::SexpListAndIdentityToSexpI64V2,
                    }),
                )),
            ))
        }
    }
}

/// Project the `CranelispError` an invocation can produce onto
/// [`MacroInvokeError`]. A `MacroError` (the variant
/// `invoke_clause` raises for runtime traps / malformed results) maps to
/// `Aborted`; anything else is also surfaced as `Aborted` with its display.
fn macro_error_to_invoke_error(fq: &FQSymbol, span: Span, e: CranelispError) -> MacroInvokeError {
    let message = match &e {
        CranelispError::MacroError { message, .. } => message.clone(),
        other => other.to_string(),
    };
    MacroInvokeError::Aborted {
        fq: fq.clone(),
        message,
        span,
    }
}

/// Construct a committed first-hop [`View`] over the live current-module table,
/// for the orchestrator's Pass-1 recognition call to
/// `cranelisp_types::ResolutionScope::resolve_macro_head`. Returns `None` when the current
/// module has no table yet (no macros are recognizable from an absent module).
///
/// This is the int-side glue for the locked recognition mechanism: the caller
/// passes the returned view to `resolve_macro_head` together with
/// `symbol_tables` + `module_aliases`. Kept here (next to the executor) so the
/// recognition + execution glue lives in one place.
pub(crate) fn committed_view<'a>(
    symbol_tables: &'a dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    current_module: &ModuleFullPath,
) -> Option<dashmap::mapref::one::Ref<'a, ModuleFullPath, crate::code::SessionSymbolTable>> {
    let _ = symbol_tables.get(current_module)?;
    symbol_tables.get(current_module)
}

/// The prelude module name — the implicit OUTER SCOPE consulted on a bare-name
/// inner-table miss when a module's `PreludeFallback` bit is ON (S78 §2).
pub(crate) const PRELUDE_MODULE: &str = "prelude";

/// The committed-first-hop resolution scope, with the implicit-prelude fallback
/// decided ONCE from the module's session-side bit (absence-is-OFF, §2.7.1;
/// `ResolutionScope::new` collapses a self-fallback defensively).
///
/// The single construction shared by macro-head recognition below and the REPL
/// candidate query (`CompilerSession::resolve_candidates`, `design/int/int.md`
/// §3.3) — one scope, so recognition and display can never disagree about what
/// is in scope (Principle 7).
pub(crate) fn committed_scope<'a>(
    symbol_tables: &'a dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &'a ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    current_module: &'a ModuleFullPath,
    first_hop: &'a View<'a, Code, ()>,
    prelude_module: &'a ModuleFullPath,
) -> ResolutionScope<'a, Code, ()> {
    let fallback_on = current_module != prelude_module
        && prelude_fallback
            .get(current_module)
            .map(|on| *on)
            .unwrap_or(false);
    ResolutionScope::new(
        symbol_tables,
        module_aliases,
        first_hop,
        current_module,
        fallback_on.then_some(prelude_module),
    )
}

/// Recognize a macro head from the committed tables, per the LOCKED decision
/// (`macro-availability-model.md` §5): a `cranelisp_types::ResolutionScope::resolve_macro_head`
/// query over a `View::single(live)` first-hop. Returns the macro's `FQSymbol`
/// when `name` resolves to a `DefKind::Macro` entry, `Ok(None)` for a non-macro
/// or forward (pre-`defmacro`) reference, `Err` only for hard resolution
/// failures (private, unknown qualified module).
///
/// The prelude fallback, its public-only filter and the rule that a qualified
/// (`mod/macro`) head never falls back are intrinsic to the `ResolutionScope`
/// that `committed_scope` builds. This function only builds the committed
/// first-hop view and derives the scope's prelude from the session-side
/// `prelude_fallback` bit; it must not re-decide the fallback or visibility.
pub(crate) fn recognize_macro_head(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    current_module: &ModuleFullPath,
    name: &str,
    span: Span,
) -> Result<Option<FQSymbol>, CranelispError> {
    // A `:`-prefixed symbol is a TYPE ANNOTATION (`:Int`, `:primitives/Int`,
    // `:core.option/Option`), never a macro head. It must not be fed to
    // `resolve_macro_head`: that primitive splits a qualified name on `/` and
    // would treat `:primitives` as a module qualifier, surfacing a spurious
    // `QualifiedModuleUnknown` hard error (`module ':primitives' referenced by
    // ':primitives/Int' is not loaded`) that aborts the cluster before the
    // field type is ever resolved (FIXME 0322).
    if name.starts_with(':') {
        return Ok(None);
    }
    let Some(table_ref) = committed_view(symbol_tables, current_module) else {
        return Ok(None);
    };
    let view: View<'_, Code, ()> = View::single(&table_ref);
    let prelude_module = ModuleFullPath::from(PRELUDE_MODULE);

    // The I-1 public-only filter on the prelude terminal and the not-found-class
    // → `Ok(None)` collapse are both intrinsic to `resolve_macro_head`; only a
    // hard failure (private, unknown qualified module) surfaces as `Err`.
    committed_scope(
        symbol_tables,
        module_aliases,
        prelude_fallback,
        current_module,
        &view,
        &prelude_module,
    )
    .resolve_macro_head(name, span)
    .map_err(CranelispError::from)
}

/// Recognize a head symbol by its scope
/// (`design/int/expansion-qualification-scope.md` §5.3): `Enclosing` is
/// [`recognize_macro_head`] from `current_module`; `Module(m)` asks it over
/// `m`'s committed scope, with `m`'s prelude bit and aliases, and judges the
/// answer's access from `current_module` (spec §9.3.4), so a private macro
/// outside its subtree is refused.
pub(crate) fn recognize_scoped_macro_head(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    current_module: &ModuleFullPath,
    (name, scope): (&str, &ReferenceScope),
    span: Span,
) -> Result<Option<FQSymbol>, CranelispError> {
    let referring = reading_module(scope, current_module);
    let found = recognize_macro_head(
        symbol_tables,
        module_aliases,
        prelude_fallback,
        referring,
        name,
        span,
    )?;
    let Some(fq) = found else {
        return Ok(None);
    };
    if referring == current_module || fq.module == *current_module {
        return Ok(Some(fq));
    }
    match cranelisp_types::exposed_terminals(
        symbol_tables,
        &fq.module,
        &fq.symbol,
        current_module,
        span,
    ) {
        Err(
            error @ (cranelisp_types::ResolveError::PrivateInaccessible { .. }
            | cranelisp_types::ResolveError::PrivateSubmodule { .. }),
        ) => Err(CranelispError::from(error)),
        _ => Ok(Some(fq)),
    }
}

/// The module a symbol of `scope` is read at: its scope's module, or the
/// module being compiled.
pub(crate) fn reading_module<'a>(
    scope: &'a ReferenceScope,
    current_module: &'a ModuleFullPath,
) -> &'a ModuleFullPath {
    match scope {
        ReferenceScope::Module(module) => module,
        ReferenceScope::Enclosing => current_module,
    }
}

// ---------------------------------------------------------------------------
// MacroResolver trait
// ---------------------------------------------------------------------------

/// Recognition driver for the in-place expansion walk
/// (`expand_sexp_recursive`).
///
/// **Recognition** uses the LOCKED types primitive
/// (`cranelisp_types::ResolutionScope::resolve_macro_head`, `macro-availability-model.md` §5)
/// — each impl's `recognize` is a thin caller of `recognize_macro_head`. No
/// impl compiles clauses from source. The `&mut self` receiver serves the
/// cluster walk's `SymbolTableMacroResolver`, which records blocked modules
/// and defining modules and may load a cache-restored home module's object;
/// the `/expand` resolver has no side effect (`design/int/int.md` §6.8).
///
/// **Execution** is uniform: once `recognize` returns the macro's `FQSymbol`,
/// the walk executes through the single [`JitMacroExpander`] — there is no per-resolver
/// executor. `expander()` hands the walk the `&SymbolTables` to build it over.
pub(crate) trait MacroResolver {
    /// Recognize `name` as a macro head; return its `FQSymbol` if so.
    ///
    /// Returns:
    /// - `Ok(Some(fq))` — `name` is a macro addressable by `fq`. Its clauses
    ///   are normally in memory; execution aborts on any that is not.
    /// - `Ok(None)` — not a macro, or a forward / not-yet-visible reference.
    /// - `Err(...)` — hard resolution failure.
    ///
    /// `scope` is the head symbol's: `Enclosing` reads `name` at the module
    /// being compiled, `Module(m)` at `m`'s top level, with access judged
    /// from the module being compiled
    /// (`design/int/expansion-qualification-scope.md` §5.3).
    fn recognize(
        &mut self,
        name: &str,
        scope: &ReferenceScope,
        span: Span,
    ) -> Result<Option<FQSymbol>, CranelispError>;

    /// The expansion ids of the walk's template symbols (§5.2), which each
    /// invocation extends.
    fn expansion_ids(&mut self) -> &mut template_scope::ExpansionIds;

    /// The committed symbol tables to execute recognized macros over.
    fn symbol_tables(&self) -> &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>;
}

// ---------------------------------------------------------------------------
// Clause matching
// ---------------------------------------------------------------------------

/// Check whether a clause's parameter pattern matches the given arguments.
///
/// - If clause has rest_param: args.len() >= clause.params.len()
/// - If no rest_param: args.len() == clause.params.len()
/// - Bracket params must receive Sexp::Bracket arguments
pub(crate) fn clause_matches(clause: &MacroClauseDescriptor, args: &[Sexp]) -> bool {
    let fixed_count = clause.params.len();
    if clause.rest_param.is_some() {
        if args.len() < fixed_count {
            return false;
        }
    } else if args.len() != fixed_count {
        return false;
    }

    // Check bracket params match Sexp::Bracket arguments.
    for (i, param) in clause.params.iter().enumerate() {
        if let MacroParam::Bracket { fixed, rest } = param {
            if i >= args.len() {
                return false;
            }
            if let Sexp::Bracket(items, _) = &args[i] {
                // Check element count compatibility.
                if rest.is_some() {
                    if items.len() < fixed.len() {
                        return false;
                    }
                } else if items.len() != fixed.len() {
                    return false;
                }
            } else {
                return false; // Bracket param requires Bracket arg
            }
        }
    }

    true
}

/// Find the first matching clause for the given arguments.
pub(crate) fn find_matching_clause<'a>(
    clauses: &'a [MacroClauseDescriptor],
    args: &[Sexp],
) -> Option<&'a MacroClauseDescriptor> {
    clauses.iter().find(|c| clause_matches(c, args))
}

// ---------------------------------------------------------------------------
// Clause invocation
// ---------------------------------------------------------------------------

/// The one clause executor: marshal arguments, transfer them to a clause, and
/// copy and release its result.
///
/// The owners of the arguments and of the call's identity cross the ABI at the
/// call. The result is observed through a borrow and consumed exactly once
/// while the clause's `Code` lease remains live. The argument names stay held
/// until the result is copied, so the copy can tell the caller's symbols from
/// the macro's.
pub(crate) fn invoke_clause(
    clause: &ExecutableMacroClause,
    args: &[Sexp],
    identity: &str,
    defining_module: &ModuleFullPath,
    span: Span,
) -> Result<marshal::Expansion, CranelispError> {
    let _code_lease = &clause.owner;
    let call = marshal::marshal_clause_call(args);
    let identity = marshal::alloc_runtime_string(identity);

    // SAFETY: `ExecutableMacroClause` is constructed only from a finalized,
    // non-null GOT entry while retaining its `Code` owner, borrowed above for
    // the whole call. `SexpListAndIdentityToSexpI64V2` witnesses the exact
    // `extern "C" fn(i64, i64) -> i64` ABI. `into_raw` transfers the argument
    // tree and the identity to the clause. A trap in clause code is not
    // recovered here: it ends the process (`design/int/s125-binary-clean.md`
    // §8.1).
    let result_i64 = unsafe {
        let func: extern "C" fn(i64, i64) -> i64 = match clause.abi {
            MacroClauseAbi::SexpListAndIdentityToSexpI64V2 => std::mem::transmute::<
                *mut u8,
                extern "C" fn(i64, i64) -> i64,
            >(clause.entry.as_ptr()),
        };
        func(call.args.into_raw(), identity.into_raw())
    };
    marshal::take_clause_result(result_i64, call.held, defining_module).map_err(|invalid| {
        match invalid {
            marshal::InvalidClauseResult::TooDeep => nesting_refusal("macro result", span),
        }
    })
}

thread_local! {
    /// The expand loop's nesting level on this thread (row NL-1): one per
    /// node `expand_scoped` or the quasiquote shield enters. It is a different
    /// quantity from the expansion `depth`, which counts expansions against
    /// spec §9.3.3's limit.
    static EXPAND_LEVEL: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// One level of the expand loop, released when the node's walk returns.
struct NestingLevel;

impl NestingLevel {
    /// Enter a node; refuse it when its level passes the limit, at the
    /// innermost written node on the path, else at the user's call.
    fn enter(span: Span, origin_span: Option<Span>) -> Result<NestingLevel, CranelispError> {
        let level = EXPAND_LEVEL.with(|level| {
            level.set(level.get() + 1);
            level.get()
        });
        let entered = NestingLevel;
        if level > cranelisp_frontend::COMPILATION_NESTING_LIMIT {
            let written = span.start < span.end;
            let at = if written {
                span
            } else {
                origin_span.unwrap_or(span)
            };
            return Err(nesting_refusal("form", at));
        }
        Ok(entered)
    }

    /// Enter `node` when it takes a level: a list, a vector or an annotated
    /// form does, and an atom takes none, as the frontend counts
    /// (`design/frontend/frontend.md` §4).
    fn enter_node(
        node: &Sexp,
        origin_span: Option<Span>,
    ) -> Result<Option<NestingLevel>, CranelispError> {
        if takes_level(node) {
            NestingLevel::enter(node.span(), origin_span).map(Some)
        } else {
            Ok(None)
        }
    }

    /// Walk a re-expanded result at the level of the call it replaces, not
    /// one deeper: it stands in the call's place.
    fn at_call_level<R>(walk: impl FnOnce() -> R) -> R {
        EXPAND_LEVEL.with(|level| level.set(level.get().saturating_sub(1)));
        let result = walk();
        EXPAND_LEVEL.with(|level| level.set(level.get() + 1));
        result
    }
}

/// Whether a node takes a level of the compilation nesting count.
fn takes_level(node: &Sexp) -> bool {
    match node {
        Sexp::List(..) | Sexp::Bracket(..) | Sexp::Annotated { .. } => true,
        Sexp::Symbol(..)
        | Sexp::Int(..)
        | Sexp::Float(..)
        | Sexp::Bool(..)
        | Sexp::Str(..)
        | Sexp::Comment(..) => false,
    }
}

impl Drop for NestingLevel {
    fn drop(&mut self) {
        EXPAND_LEVEL.with(|level| level.set(level.get().saturating_sub(1)));
    }
}

/// The binary's refusal of a form that nests past
/// [`cranelisp_frontend::COMPILATION_NESTING_LIMIT`] (row NL-1): `what` names
/// the walk's subject; the text names the limit and its value, as the
/// frontend's does, and reads apart from the expansion depth limit.
pub(crate) fn nesting_refusal(what: &str, at: Span) -> CranelispError {
    CranelispError::ParseError {
        message: format!(
            "{what} nests too deeply: it passes the compilation nesting limit of {} levels",
            cranelisp_frontend::COMPILATION_NESTING_LIMIT
        ),
        location: ErrorLocation::from_span(at),
    }
}

// ---------------------------------------------------------------------------
// Recursive expansion
// ---------------------------------------------------------------------------

/// Recursively expand macro calls in a Sexp tree.
///
/// Handles:
/// - List forms where head is a known macro -> dispatch and re-expand result
/// - Bare symbols that are zero-arg macros
/// - Recursive children expansion
///
/// `origin_span` carries the ORIGINAL user-call span down the recursion so a
/// diagnostic raised while expanding a macro's OWN output (a recursive macro
/// like `cond`, whose expansion re-invokes itself with synthetic
/// expansion-buffer spans) is anchored at the source position the user typed,
/// not the internal offset (FIXME 0485). At the top-level entry it is `None`,
/// and each recognized invocation uses the form's real span; once inside an
/// expansion result it is `Some(user_span)` and every nested invocation
/// inherits it.
pub(crate) fn expand_sexp_recursive(
    sexp: Sexp,
    resolver: &mut dyn MacroResolver,
    depth: usize,
    origin_span: Option<Span>,
) -> Result<Sexp, CranelispError> {
    // Public entry: no lexical scope yet, so no shadowed names.
    expand_scoped(sexp, resolver, depth, origin_span, &Scope::new())
}

/// Is `head` a `defmacro`/`defmacro-` head? The CS-D1 shield's structural test.
/// Deliberately NOT folded into [`is_binding_form`]: that predicate gates
/// `expand_binding_form`, whose arms do not cover `defmacro`, and the
/// expander's shield over it is narrower (head + name).
pub(crate) fn is_defmacro_head(head: &str) -> bool {
    matches!(head, "defmacro" | "defmacro-")
}

/// The quasiquote template walker (Rule QQ, `design/int/int.md` §6.6).
///
/// Holds every node of a `quasiquote` template verbatim EXCEPT the body of a
/// **live** `unquote`/`unquote-splicing` (one at the matching nesting depth),
/// which is an ordinary expression position handed back to [`expand_scoped`] for
/// normal macro expansion (§9.4.2). `qq_depth` mirrors the frontend
/// `expand_qq_template`/`expand_qq_list` depth math EXACTLY (`quasiquote.rs`):
/// the body is walked at `qq_depth = 0`; `unquote`/`unquote-splicing` are live at
/// depth 0; a nested `(quasiquote …)` increments the depth; an `(unquote …)`/
/// `(unquote-splicing …)` under a nested quasiquote decrements it. Keeping shield
/// and fold byte-identical on which unquotes are live is the durable coupling
/// (§5). The reader-quote family is recognized STRUCTURALLY (bare-symbol head +
/// `len() == 2`), consulting neither `shadows` nor the resolver.
///
/// `depth` (the macro expansion-limit counter) is threaded untouched into the
/// `expand_scoped` re-entry so the depth guard still fires for macros inside a
/// live unquote — it is distinct from `qq_depth` (§4 note).
#[allow(clippy::too_many_arguments)]
fn shield_qq(
    node: Sexp,
    resolver: &mut dyn MacroResolver,
    depth: usize,
    origin_span: Option<Span>,
    shadows: &Scope,
    qq_depth: usize,
) -> Result<Sexp, CranelispError> {
    let _level = NestingLevel::enter_node(&node, origin_span)?;
    match node {
        Sexp::List(children, span) if !children.is_empty() => {
            {
                // unquote / unquote-splicing share ONE arm — the shield never
                // errors on `~@` at qq_depth 0 (that is the fold's diagnostic);
                // it expands the body and hands the tree on (§4 note).
                // Recognition via the shared `quote_head` classifier (P7).
                match quote_head(&children) {
                    // unquote / unquote-splicing.
                    Some(QuoteHead::Unquote | QuoteHead::UnquoteSplicing) => {
                        let mut children = children;
                        let body = children.pop().expect("len == 2: unquote body");
                        let head_sym = children.pop().expect("len == 2: unquote head");
                        let inner = if qq_depth == 0 {
                            // LIVE unquote — ordinary expression position: expand.
                            expand_scoped(body, resolver, depth, origin_span, shadows)?
                        } else {
                            // Nested: decrement, stay shielded.
                            shield_qq(body, resolver, depth, origin_span, shadows, qq_depth - 1)?
                        };
                        return Ok(Sexp::List(vec![head_sym, inner], span));
                    }
                    // Nested quasiquote — increment depth, stay shielded.
                    Some(QuoteHead::Quasiquote) => {
                        let mut children = children;
                        let body = children.pop().expect("len == 2: quasiquote body");
                        let head_sym = children.pop().expect("len == 2: quasiquote head");
                        let inner =
                            shield_qq(body, resolver, depth, origin_span, shadows, qq_depth + 1)?;
                        return Ok(Sexp::List(vec![head_sym, inner], span));
                    }
                    // A nested `(quote …)` is NOT short-circuited here (§5.1) —
                    // it falls through to structural recursion at the same depth
                    // so inner live unquotes are still found.
                    Some(QuoteHead::Quote) | None => {}
                }
            }
            // Ordinary list under quasiquote (INCLUDING a nested `(quote …)`, §5.1
            // — do NOT short-circuit quote here): recurse structurally at the SAME
            // depth so inner live unquotes are still found.
            let mapped: Vec<Sexp> = children
                .into_iter()
                .map(|c| shield_qq(c, resolver, depth, origin_span, shadows, qq_depth))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Sexp::List(mapped, span))
        }
        Sexp::Bracket(children, span) => {
            // Brackets can't head an unquote but CAN contain live unquotes (`[~x]`).
            let mapped: Vec<Sexp> = children
                .into_iter()
                .map(|c| shield_qq(c, resolver, depth, origin_span, shadows, qq_depth))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Sexp::Bracket(mapped, span))
        }
        // Either half of an annotated form may hold a live unquote (§9.4.2):
        // both are walked at the same depth.
        Sexp::Annotated {
            annotation,
            subject,
            span,
        } => Ok(Sexp::Annotated {
            annotation: Box::new(shield_qq(
                *annotation,
                resolver,
                depth,
                origin_span,
                shadows,
                qq_depth,
            )?),
            subject: Box::new(shield_qq(
                *subject,
                resolver,
                depth,
                origin_span,
                shadows,
                qq_depth,
            )?),
            span,
        }),
        // Atoms, the empty list, and comments are held verbatim.
        other => Ok(other),
    }
}

/// The scope-aware expansion core.
///
/// `shadows` is the set of names lexically bound by an enclosing `let` / `fn` /
/// `defn` / `match` scope. Per §8.6.3 a local binding shadows a module-scope
/// name of the same spelling, so a bound name must NOT be macro-expanded — not
/// in its BINDER position (else a zero-arg `def`-macro binder `g` rewrites to
/// `(g-def)` and fails `ast_builder::expect_symbol`) and not in a READ within
/// the scope (else `g` in the body resolves to the top-level macro instead of
/// the local). A name that is NOT lexically bound still expands normally — a
/// free `g` read genuinely refers to the module-scope macro (do not over-shield).
fn expand_scoped(
    sexp: Sexp,
    resolver: &mut dyn MacroResolver,
    depth: usize,
    origin_span: Option<Span>,
    shadows: &Scope,
) -> Result<Sexp, CranelispError> {
    if depth > EXPANSION_DEPTH_LIMIT {
        return Err(CranelispError::MacroError {
            message: format!("macro expansion depth limit ({EXPANSION_DEPTH_LIMIT}) exceeded"),
            location: ErrorLocation::from_span(sexp.span()),
        });
    }
    let _level = NestingLevel::enter_node(&sexp, origin_span)?;

    match sexp {
        Sexp::List(children, span) if !children.is_empty() => {
            // 0. SHIELD (reader-quote family) — hold quoted DATA out of Pass-1
            //    macro expansion, so a macro-call-shaped list living inside quoted
            //    data reaches `build_form` intact and is desugared by the frontend
            //    fold (never macro-expanded first). Matched STRUCTURALLY — bare
            //    `quote`/`quasiquote` head + `len() == 2`, the SAME test the fold
            //    uses (`cranelisp_types::quote_head`); the shield
            //    consults neither `shadows` nor the resolver, keeping the two in
            //    lockstep (`design/int/int.md` §6.6). Placed FIRST: a
            //    reader-quote head is handled by the shield and nothing else.
            {
                match quote_head(&children) {
                    // Rule Q — quoted data is pure structural quotation; never
                    // expanded, no descent; the quasiquote fold lowers the whole
                    // form to data as the form is built.
                    Some(QuoteHead::Quote) => return Ok(Sexp::List(children, span)),
                    // Rule QQ — the body is walked at qq_depth 0; only the body of
                    // a LIVE unquote/unquote-splicing is re-entered for expansion.
                    Some(QuoteHead::Quasiquote) => {
                        let mut children = children;
                        let body = children.pop().expect("len == 2: quasiquote body");
                        let head_sym = children.pop().expect("len == 2: quasiquote head");
                        let inner = shield_qq(body, resolver, depth, origin_span, shadows, 0)?;
                        return Ok(Sexp::List(vec![head_sym, inner], span));
                    }
                    // A bare `(unquote X)` outside any quasiquote is not shielded
                    // here — it stays an ordinary list (the fold diagnoses it).
                    Some(QuoteHead::Unquote | QuoteHead::UnquoteSplicing) | None => {}
                }
            }
            // 1. Binding special forms establish a lexical scope (§8.6.3). Handle
            //    them BEFORE macro-head recognition so binder positions are held
            //    verbatim and body reads of a bound name resolve to the local.
            if let Some(steps) = binding_steps(&children) {
                return expand_binding_form(
                    children,
                    &steps,
                    span,
                    resolver,
                    (depth, origin_span),
                    shadows,
                );
            }
            // 2. Check if head is a macro name — unless it is lexically shadowed.
            if let Sexp::Symbol(name, sym_span, scope) = &children[0] {
                let sym_span = *sym_span;
                if !template_scope::shields(
                    shadows,
                    (name, scope, sym_span),
                    resolver.expansion_ids(),
                ) && let Some(fq) = resolver.recognize(name, scope, sym_span)?
                {
                    let args = &children[1..];
                    // Anchor errors at the original user call when we are inside
                    // an expansion; otherwise this form IS the user call.
                    let call_span = origin_span.unwrap_or(span);
                    return expand_recognized_macro(
                        RecognizedCall {
                            fq,
                            args,
                            call_span,
                            took_level: true,
                        },
                        resolver,
                        depth,
                        shadows,
                    );
                }
            }
            // 3. Not a macro call — recurse into children.
            //
            // `(defmacro name …)` shield (S102 CS-D1): the NAME position of a
            // `defmacro` form is a binder, never an expression — expanding it
            // would rewrite a zero-arg macro's own (re)definition name into its
            // expansion (`(defmacro x …)` → `(defmacro (x-def) …)`), which then
            // fails `parse_defmacro` with "defmacro name must be a symbol".
            // The shape arises whenever a macro-defining macro's expansion
            // output redefines a name that is ALREADY a registered macro
            // (poisoned-regen co-load). Hold the head + name verbatim; the clauses
            // are recursed normally.
            let is_defmacro_form = matches!(
                children.first(),
                Some(Sexp::Symbol(head, _, _)) if is_defmacro_head(head)
            );
            let hold_verbatim = if is_defmacro_form { 2 } else { 0 };
            let expanded: Vec<Sexp> = children
                .into_iter()
                .enumerate()
                .map(|(i, c)| {
                    if i < hold_verbatim {
                        Ok(c)
                    } else {
                        expand_scoped(c, resolver, depth, origin_span, shadows)
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Sexp::List(expanded, span))
        }
        Sexp::Symbol(ref name, span, ref scope) => {
            // Bare symbol: check for zero-arg macro — unless lexically shadowed
            // (a `let`/`fn`/`match`-bound local of the same name, §8.6.3).
            if !template_scope::shields(shadows, (name, scope, span), resolver.expansion_ids())
                && let Some(fq) = resolver.recognize(name, scope, span)?
            {
                let call_span = origin_span.unwrap_or(span);
                return expand_recognized_macro(
                    RecognizedCall {
                        fq,
                        args: &[],
                        call_span,
                        took_level: false,
                    },
                    resolver,
                    depth,
                    shadows,
                );
            }
            Ok(sexp)
        }
        Sexp::Bracket(children, span) => {
            let expanded: Vec<Sexp> = children
                .into_iter()
                .map(|c| expand_scoped(c, resolver, depth, origin_span, shadows))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Sexp::Bracket(expanded, span))
        }
        Sexp::Annotated {
            annotation,
            subject,
            span,
        } => Ok(Sexp::Annotated {
            annotation,
            subject: Box::new(expand_scoped(
                *subject,
                resolver,
                depth,
                origin_span,
                shadows,
            )?),
            span,
        }),
        _ => Ok(sexp),
    }
}

/// Is `head` a binding special form whose binder positions establish a lexical
/// scope the expander must shield (§8.6.3)? `defmacro`/`defmacro-` are excluded
/// — their NAME position keeps the narrower CS-D1 verbatim shield above.
///
/// **Shared binder-slot enumeration (FIXME 0670).** This predicate and its
/// siblings (`is_annotation_symbol`/`starts_uppercase`/`params_scope`/
/// `param_binders`/`pattern_binder_symbols`) are the ONE value-level
/// binder-slot enumeration, consumed by `expand_scoped` (this file) and the
/// fixed-point pass ([`template_scope`]) — a future binder-form addition must
/// update this one enumeration and both walks
/// (`expansion-qualification-scope.md` §2.3, §5.4).
pub(crate) fn is_binding_form(head: &str) -> bool {
    matches!(head, "let" | "fn" | "lambda" | "defn" | "defn-" | "match")
}

/// Is `s` a `:Type`/`:Trait` annotation symbol (reader-macro-like, binds the
/// following form)? Such symbols are held verbatim in binder brackets.
pub(crate) fn is_annotation_symbol(s: &Sexp) -> bool {
    matches!(s, Sexp::Symbol(n, _, _) if n.starts_with(':'))
}

/// Does `s` begin with an uppercase letter (a constructor name, not a binder)?
pub(crate) fn starts_uppercase(s: &str) -> bool {
    s.chars().next().is_some_and(|c| c.is_uppercase())
}

/// The binder symbols of a param bracket, each name with its span: the one
/// enumeration behind [`params_scope`]. A binder is read under every
/// annotation layer, so `[:Tr :Tr2 t]` binds `t`
/// (`design/int/expansion-qualification-scope.md` §5.4).
pub(crate) fn param_binders(param_items: &[Sexp]) -> impl Iterator<Item = (&str, Span)> {
    param_items
        .iter()
        .filter_map(|item| match template_scope::innermost(item) {
            Sexp::Symbol(n, span, _) if !n.starts_with(':') => Some((n.as_str(), *span)),
            _ => None,
        })
}

/// The variable binders of a match pattern, each name with its span: a bare
/// lowercase symbol (`g`), or the argument symbols of a constructor pattern at
/// any nesting depth (`(Box (Some g))` → `g`). A wildcard `_`, a constructor
/// (uppercase or qualified), and a constructor pattern's head bind nothing.
pub(crate) fn pattern_binder_symbols(pattern: &Sexp) -> Vec<(&str, Span)> {
    let mut paths = Vec::new();
    pattern_binder_paths(pattern, Vec::new(), &mut paths);
    paths
        .iter()
        .filter_map(
            |path| match node_at(std::slice::from_ref(pattern), &prefixed(0, path)) {
                Some(Sexp::Symbol(name, span, _)) => Some((name.as_str(), *span)),
                _ => None,
            },
        )
        .collect()
}

fn prefixed(first: usize, rest: &[usize]) -> Vec<usize> {
    std::iter::once(first).chain(rest.iter().copied()).collect()
}

/// A position inside a list's children: the child's index, then the index
/// within each nested list, vector or annotated form (`0` the annotation, `1`
/// the subject).
pub(crate) type Path = Vec<usize>;

/// One step of a binding form's scope (`design/int/expansion-qualification-scope.md`
/// §5.4, *The binding surface*), run in order over a scope that starts as the
/// enclosing one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ScopeStep {
    /// The node at the path is an expression read in the scope so far.
    Read(Path),
    /// The symbol at the path binds its name (a `&` rest marker stripped) for
    /// the steps after it.
    Bind(Path),
    /// The steps run in a copy of the scope, which ends with them.
    Within(Vec<ScopeStep>),
}

/// The name a binder symbol binds: a macro's rest parameter `&rest` binds
/// `rest`.
pub(crate) fn bound_name(spelling: &str) -> &str {
    spelling.strip_prefix('&').unwrap_or(spelling)
}

/// The scope steps of a binding form, the language's one binder enumeration
/// (§5.4's table): `defn`, `defmacro`, `fn`, `let`, `match`, `deftrait` and
/// `impl`. `None` for any other list, or a binding form whose shape the
/// frontend will refuse: its children are then walked as ordinary
/// expressions. A child no step names is no expression and no binder (a
/// head, a name a declaration introduces, a parameter's annotation, a
/// docstring) and is held as written.
pub(crate) fn binding_steps(children: &[Sexp]) -> Option<Vec<ScopeStep>> {
    let Some(Sexp::Symbol(head, _, _)) = children.first() else {
        return None;
    };
    match head.as_str() {
        "defn" | "defn-" | "defmacro" | "defmacro-" => defn_steps(children),
        "fn" | "lambda" => match children {
            [_, Sexp::Bracket(params, _), _] => Some(vec![ScopeStep::Within(
                param_steps(1, params)
                    .into_iter()
                    .chain([ScopeStep::Read(vec![2])])
                    .collect(),
            )]),
            _ => None,
        },
        "let" => let_steps(children),
        "match" => match_steps(children),
        "deftrait" | "deftrait-" => Some(
            (2..children.len())
                .filter_map(|index| method_steps(index, &children[index]))
                .collect(),
        ),
        "impl" => Some(
            (3..children.len())
                .map(|index| match &children[index] {
                    Sexp::List(items, _)
                        if matches!(items.first(), Some(Sexp::Symbol(h, _, _)) if h == "defn" || h == "defn-") =>
                    {
                        ScopeStep::Read(vec![index])
                    }
                    other => method_steps(index, other).unwrap_or(ScopeStep::Within(Vec::new())),
                })
                .collect(),
        ),
        _ => None,
    }
}

/// A parameter vector at child `index`: each parameter under every annotation
/// layer, a `&` rest marker, and a nested vector's parameters (a macro's
/// destructuring).
fn param_steps(index: usize, params: &[Sexp]) -> Vec<ScopeStep> {
    let mut steps = Vec::new();
    param_paths(params, vec![index], &mut steps);
    steps
}

fn param_paths(params: &[Sexp], at: Path, steps: &mut Vec<ScopeStep>) {
    for (position, param) in params.iter().enumerate() {
        let mut path = at.clone();
        path.push(position);
        let mut node = param;
        while let Sexp::Annotated { subject, .. } = node {
            path.push(1);
            node = subject;
        }
        match node {
            Sexp::Symbol(name, _, _) if !name.starts_with(':') && !bound_name(name).is_empty() => {
                steps.push(ScopeStep::Bind(path))
            }
            Sexp::Bracket(inner, _) => param_paths(inner, path, steps),
            _ => {}
        }
    }
}

/// `defn` and `defmacro`: the name binds in every body; one signature's
/// parameters bind its body, each further signature's its own.
fn defn_steps(children: &[Sexp]) -> Option<Vec<ScopeStep>> {
    if children.len() < 3 {
        return None;
    }
    let mut steps = vec![ScopeStep::Bind(vec![1])];
    let mut index = 2;
    if let Some(Sexp::Str(..)) = children.get(index) {
        index += 1;
    }
    match children.get(index)? {
        Sexp::Bracket(params, _) => {
            let mut body = param_steps(index, params);
            body.extend((index + 1..children.len()).map(|at| ScopeStep::Read(vec![at])));
            steps.push(ScopeStep::Within(body));
        }
        _ => {
            for (at, variant) in children.iter().enumerate().skip(index) {
                match variant {
                    Sexp::List(items, _) if matches!(items.first(), Some(Sexp::Bracket(..))) => {
                        let Some(Sexp::Bracket(params, _)) = items.first() else {
                            continue;
                        };
                        let mut body = Vec::new();
                        param_paths(params, vec![at, 0], &mut body);
                        body.extend((1..items.len()).map(|item| ScopeStep::Read(vec![at, item])));
                        steps.push(ScopeStep::Within(body));
                    }
                    _ => steps.push(ScopeStep::Read(vec![at])),
                }
            }
        }
    }
    Some(steps)
}

/// `let`: each value is read before its own name binds; the body last.
fn let_steps(children: &[Sexp]) -> Option<Vec<ScopeStep>> {
    let [_, Sexp::Bracket(bindings, _), _] = children else {
        return None;
    };
    let mut steps = Vec::new();
    let mut index = 0;
    while index < bindings.len() {
        let binder = index;
        index += 1;
        while index < bindings.len() && is_annotation_symbol(&bindings[index]) {
            index += 1;
        }
        if index < bindings.len() {
            steps.push(ScopeStep::Read(vec![1, index]));
            index += 1;
        }
        if matches!(bindings[binder], Sexp::Symbol(..)) {
            steps.push(ScopeStep::Bind(vec![1, binder]));
        }
    }
    steps.push(ScopeStep::Read(vec![2]));
    Some(steps)
}

/// `match`: the scrutinees are read; each arm's pattern variables bind its
/// body.
fn match_steps(children: &[Sexp]) -> Option<Vec<ScopeStep>> {
    let last = children.len().checked_sub(1)?;
    let (true, Sexp::Bracket(arms, _)) = (children.len() >= 3, &children[last]) else {
        return None;
    };
    if !arms.len().is_multiple_of(2) {
        return None;
    }
    let mut steps: Vec<ScopeStep> = (1..last).map(|at| ScopeStep::Read(vec![at])).collect();
    for arm in (0..arms.len()).step_by(2) {
        let mut paths = Vec::new();
        pattern_binder_paths(&arms[arm], vec![last, arm], &mut paths);
        let mut body: Vec<ScopeStep> = paths.into_iter().map(ScopeStep::Bind).collect();
        body.push(ScopeStep::Read(vec![last, arm + 1]));
        steps.push(ScopeStep::Within(body));
    }
    Some(steps)
}

fn pattern_binder_paths(pattern: &Sexp, at: Path, paths: &mut Vec<Path>) {
    match pattern {
        Sexp::Symbol(name, _, _) => {
            if name != "_" && !starts_uppercase(name) && !name.contains('/') {
                paths.push(at);
            }
        }
        Sexp::List(items, _) => {
            for (position, item) in items.iter().enumerate().skip(1) {
                pattern_binder_paths(item, prefixed_path(&at, position), paths);
            }
        }
        Sexp::Bracket(items, _) => {
            for (position, item) in items.iter().enumerate() {
                pattern_binder_paths(item, prefixed_path(&at, position), paths);
            }
        }
        _ => {}
    }
}

fn prefixed_path(at: &[usize], position: usize) -> Path {
    at.iter().copied().chain([position]).collect()
}

/// A trait or impl method `(name "doc"? [params] tail…)` at child `index`:
/// its parameters bind its tail, the default body when it has one.
fn method_steps(index: usize, method: &Sexp) -> Option<ScopeStep> {
    let Sexp::List(items, _) = method else {
        return None;
    };
    let params_at = match items.get(1)? {
        Sexp::Str(..) => 2,
        _ => 1,
    };
    let Some(Sexp::Bracket(params, _)) = items.get(params_at) else {
        return None;
    };
    let mut body = Vec::new();
    param_paths(params, vec![index, params_at], &mut body);
    body.extend((params_at + 1..items.len()).map(|at| ScopeStep::Read(vec![index, at])));
    Some(ScopeStep::Within(body))
}

/// The node at `path` among `children`.
pub(crate) fn node_at<'a>(children: &'a [Sexp], path: &[usize]) -> Option<&'a Sexp> {
    let (first, rest) = path.split_first()?;
    let mut node = children.get(*first)?;
    for index in rest {
        node = match node {
            Sexp::List(items, _) | Sexp::Bracket(items, _) => items.get(*index)?,
            Sexp::Annotated {
                annotation,
                subject,
                ..
            } => match index {
                0 => annotation,
                _ => subject,
            },
            _ => return None,
        };
    }
    Some(node)
}

/// The node at `path` among `children`, to rewrite.
pub(crate) fn node_at_mut<'a>(children: &'a mut [Sexp], path: &[usize]) -> Option<&'a mut Sexp> {
    let (first, rest) = path.split_first()?;
    let mut node = children.get_mut(*first)?;
    for index in rest {
        node = match node {
            Sexp::List(items, _) | Sexp::Bracket(items, _) => items.get_mut(*index)?,
            Sexp::Annotated {
                annotation,
                subject,
                ..
            } => match index {
                0 => annotation,
                _ => subject,
            },
            _ => return None,
        };
    }
    Some(node)
}

/// Expand a binding form by its scope steps ([`binding_steps`]): each read
/// expands in the scope its binders give it, and every other child is held
/// as written. A binder records the expansion of the template that wrote it,
/// so a template's head is shielded only by its own expansion's binder
/// (`design/int/expansion-qualification-scope.md` §5.3).
fn expand_binding_form(
    children: Vec<Sexp>,
    steps: &[ScopeStep],
    span: Span,
    resolver: &mut dyn MacroResolver,
    walk: (usize, Option<Span>),
    shadows: &Scope,
) -> Result<Sexp, CranelispError> {
    let mut children = children;
    expand_steps(&mut children, steps, resolver, walk, &mut shadows.clone())?;
    Ok(Sexp::List(children, span))
}

fn expand_steps(
    children: &mut [Sexp],
    steps: &[ScopeStep],
    resolver: &mut dyn MacroResolver,
    (depth, origin_span): (usize, Option<Span>),
    scope: &mut Scope,
) -> Result<(), CranelispError> {
    for step in steps {
        match step {
            ScopeStep::Read(path) => {
                if let Some(node) = node_at_mut(children, path) {
                    let read = std::mem::replace(node, Sexp::List(Vec::new(), Span::SYNTHETIC));
                    *node = expand_scoped(read, resolver, depth, origin_span, scope)?;
                }
            }
            ScopeStep::Bind(path) => {
                if let Some(binder) = node_at(children, path) {
                    template_scope::bind(scope, binder, resolver.expansion_ids());
                }
            }
            ScopeStep::Within(inner) => expand_steps(
                children,
                inner,
                resolver,
                (depth, origin_span),
                &mut scope.clone(),
            )?,
        }
    }
    Ok(())
}

/// Invoke the recognised macro `fq` once on `args` and return its output,
/// stamped (`design/int/expansion-qualification-scope.md` §5.2) and not yet
/// expanded itself, with the first module-phase declaration the clause wrote
/// (§5.5). The invocation takes the written form's next identity (§6.1),
/// and the output's template symbols carry `Module(fq.module)`, numbered in the
/// resolver's expansion ids; the caller's own symbols keep their scopes.
/// This is the one stamping site; `/expand` walks it too.
fn invoke_recognized(
    fq: &FQSymbol,
    args: &[Sexp],
    call_span: Span,
    resolver: &mut dyn MacroResolver,
) -> Result<Invoked, CranelispError> {
    #[cfg(test)]
    invocations::record(fq.symbol.as_ref());
    let identity = resolver.expansion_ids().next_identity(fq, call_span);
    let expansion = {
        let expander = JitMacroExpander {
            symbol_tables: resolver.symbol_tables(),
        };
        expander.invoke_expansion(fq, args, &identity, call_span)?
    };
    resolver.expansion_ids().record(&expansion);
    crate::template_census::stamp(&expansion, fq, call_span);
    let declaration = emitted_declaration(&expansion.sexp).cloned();
    Ok(Invoked {
        output: expansion.sexp,
        declaration,
    })
}

/// One invocation's output and the module-phase declaration the clause
/// wrote in it, if any.
struct Invoked {
    output: Sexp,
    declaration: Option<Sexp>,
}

/// The first module-phase declaration of a clause's output: the output
/// itself, or a member of a `begin` at any depth. A declaration-shaped form
/// inside an expression is no declaration position and is not read.
fn emitted_declaration(output: &Sexp) -> Option<&Sexp> {
    if cranelisp_frontend::is_begin(output)
        && let Sexp::List(items, _) = output
    {
        return items.iter().skip(1).find_map(emitted_declaration);
    }
    crate::process_form::form_dispatch::module_phase_head(output).map(|_| output)
}

/// The refusal of a module-phase declaration in the output of macro
/// `emitter` (language §2.1, §8.12.1), located at `location`. Names the
/// written call's macro too when another macro's call emitted it.
pub(crate) fn emitted_declaration_error(
    declaration: &Sexp,
    emitter: &FQSymbol,
    written_macro: &FQSymbol,
    location: Span,
) -> CranelispError {
    let mut text = declaration.format_flat();
    if text.chars().count() > 48 {
        text = text.chars().take(45).collect::<String>() + "…";
    }
    let called_from = if emitter == written_macro {
        String::new()
    } else {
        format!(" (called from macro `{written_macro}`)")
    };
    CranelispError::MacroError {
        message: format!(
            "module-phase declaration `{text}` may not appear in the output of macro \
             `{emitter}`{called_from}; module-phase declarations precede a module's \
             other forms (spec §2.1, §8.12.1)"
        ),
        location: ErrorLocation::from_span(location),
    }
}

/// One step of a top-level form's expansion (`design/int/s127-module-load-drive.md`
/// §2.3, *The walk*): a macro call is invoked once and its output returned
/// unexpanded, for the walk to enter; any other form expands fully.
pub(crate) enum OneStep {
    /// A call's output, and the module-phase declaration its clause wrote,
    /// which the walk refuses.
    Call {
        fq: FQSymbol,
        output: Sexp,
        declaration: Option<Sexp>,
    },
    Expanded(Sexp),
}

/// Expand `sexp` one step; `origin_span` anchors errors met inside a call's
/// output to the written member.
pub(crate) fn expand_one_step(
    sexp: Sexp,
    resolver: &mut dyn MacroResolver,
    origin_span: Option<Span>,
) -> Result<OneStep, CranelispError> {
    let call = match &sexp {
        Sexp::List(children, span) if !children.is_empty() => match &children[0] {
            Sexp::Symbol(head, head_span, scope)
                if quote_head(children).is_none() && !is_binding_form(head) =>
            {
                resolver
                    .recognize(head, scope, *head_span)?
                    .map(|fq| (fq, &children[1..], *span))
            }
            _ => None,
        },
        Sexp::Symbol(name, span, scope) => resolver
            .recognize(name, scope, *span)?
            .map(|fq| (fq, &[][..], *span)),
        _ => None,
    };
    match call {
        Some((fq, args, span)) => {
            let call_span = origin_span.unwrap_or(span);
            let Invoked {
                output,
                declaration,
            } = invoke_recognized(&fq, args, call_span, resolver)?;
            Ok(OneStep::Call {
                fq,
                output,
                declaration,
            })
        }
        None => expand_sexp_recursive(sexp, resolver, 0, origin_span).map(OneStep::Expanded),
    }
}

/// How many times each macro, by name, has been invoked, so a module test can
/// show a call expands once.
#[cfg(test)]
pub(crate) mod invocations {
    use std::collections::HashMap;
    use std::sync::Mutex;

    static COUNTS: Mutex<Option<HashMap<String, usize>>> = Mutex::new(None);

    pub(crate) fn record(name: &str) {
        let mut counts = COUNTS.lock().unwrap_or_else(|poison| poison.into_inner());
        *counts
            .get_or_insert_with(HashMap::new)
            .entry(name.to_string())
            .or_default() += 1;
    }

    pub(crate) fn count(name: &str) -> usize {
        let counts = COUNTS.lock().unwrap_or_else(|poison| poison.into_inner());
        counts
            .as_ref()
            .and_then(|map| map.get(name))
            .copied()
            .unwrap_or(0)
    }
}

/// A recognised macro call: the macro, its unexpanded arguments, the span
/// errors anchor to, and whether the call is a list, which
/// took the nesting level its result stands in; a bare symbol took none.
struct RecognizedCall<'a> {
    fq: FQSymbol,
    args: &'a [Sexp],
    call_span: Span,
    took_level: bool,
}

fn expand_recognized_macro(
    call: RecognizedCall<'_>,
    resolver: &mut dyn MacroResolver,
    depth: usize,
    shadows: &Scope,
) -> Result<Sexp, CranelispError> {
    let RecognizedCall {
        fq,
        args,
        call_span,
        took_level,
    } = call;
    let Invoked {
        output: result,
        declaration,
    } = invoke_recognized(&fq, args, call_span, resolver)?;
    // In expression position a declaration is no declaration: refused as at
    // top level.
    if let Some(declaration) = declaration {
        return Err(emitted_declaration_error(&declaration, &fq, &fq, call_span));
    }
    // Re-expand the result (may contain further macro calls); nested calls in
    // the expansion inherit the user-call span as their error-attribution origin.
    // The expansion is spliced into the current position, so it stays under the
    // enclosing lexical scope (`shadows`).
    let walk = || expand_scoped(result, resolver, depth + 1, Some(call_span), shadows);
    if took_level {
        NestingLevel::at_call_level(walk)
    } else {
        walk()
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use cranelisp_types::Span;
    use cranelisp_types::{MacroParam, ModuleAliases, Visibility};

    /// Build a one-module symbol table set with `name` registered as a macro
    /// (a `DefKind::Macro` entry with `clause_count` clauses).
    fn tables_with_macro(
        module: &str,
        name: &str,
        clause_count: usize,
    ) -> dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> {
        let path = ModuleFullPath::from(module);
        let tables = dashmap::DashMap::new();
        let mut st = crate::code::SessionSymbolTable::new_with_params(path.clone());
        crate::repl::test_support::install_macro_fixture(
            &mut st,
            name,
            cranelisp_types::Sexp::List(vec![], Span::SYNTHETIC),
            (0..clause_count)
                .map(|_| Vec::<MacroParam>::new())
                .collect(),
            Visibility::Public,
        );
        tables.insert(path, st);
        tables
    }

    /// Recognition stub that recognizes exactly one zero-arg macro name and
    /// records every name the walk asked about (the shield assertions read it).
    struct RecognizeOneStub {
        tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
        macro_name: &'static str,
        asked: Vec<String>,
        ids: template_scope::ExpansionIds,
    }
    impl MacroResolver for RecognizeOneStub {
        fn recognize(
            &mut self,
            name: &str,
            _scope: &ReferenceScope,
            _span: Span,
        ) -> Result<Option<FQSymbol>, CranelispError> {
            self.asked.push(name.to_string());
            if name == self.macro_name {
                Ok(Some(FQSymbol {
                    module: ModuleFullPath::from("user"),
                    symbol: Symbol::from(name),
                }))
            } else {
                Ok(None)
            }
        }
        fn symbol_tables(
            &self,
        ) -> &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> {
            &self.tables
        }
        fn expansion_ids(&mut self) -> &mut template_scope::ExpansionIds {
            &mut self.ids
        }
    }

    // spec: repl/spec.md §15.1 (round-trip) / design/int/s102-defect-wave.md §4.2
    // — the NAME position of a `(defmacro …)` form is a binder, never an
    // expression: the walk MUST NOT expand it even when that name is currently
    // registered as a zero-arg macro. This is the D1 co-load shape (a
    // macro-defining macro's output redefines a name that is already a macro —
    // poisoned-regen reload); without the shield the name rewrites to its expansion and
    // `parse_defmacro` dies with "defmacro name must be a symbol".
    #[test]
    fn expand_defmacro_name_position_shielded_from_zero_arg_macro() {
        let mut resolver = RecognizeOneStub {
            tables: dashmap::DashMap::new(),
            macro_name: "x",
            asked: Vec::new(),
            ids: template_scope::ExpansionIds::default(),
        };
        let form = cranelisp_frontend::parse("(defmacro x [] 1)")
            .unwrap()
            .remove(0);
        let expanded = expand_sexp_recursive(form.clone(), &mut resolver, 0, None)
            .expect("shielded name position must not attempt macro invocation");
        assert_eq!(
            expanded.format_flat(),
            form.format_flat(),
            "the defmacro form must round-trip unchanged"
        );
        assert!(
            !resolver.asked.contains(&"x".to_string()),
            "the walk must not even ASK about the name position: asked={:?}",
            resolver.asked
        );
    }

    // Negative twin: outside the shielded positions the walk still expands —
    // a bare zero-arg macro symbol in an ordinary list IS recognized (and here
    // fails at invocation, since the stub's tables hold no clause code) —
    // pinning that the shield is defmacro-name-scoped, not a blanket skip.
    // spec: design/int/s102-defect-wave.md §4.2
    #[test]
    fn expand_zero_arg_macro_outside_defmacro_name_still_recognized() {
        let mut resolver = RecognizeOneStub {
            tables: dashmap::DashMap::new(),
            macro_name: "x",
            asked: Vec::new(),
            ids: template_scope::ExpansionIds::default(),
        };
        let form = cranelisp_frontend::parse("(add-i64 x 1)")
            .unwrap()
            .remove(0);
        let result = expand_sexp_recursive(form, &mut resolver, 0, None);
        assert!(
            resolver.asked.contains(&"x".to_string()),
            "a bare symbol in an ordinary argument position is still walked: asked={:?}",
            resolver.asked
        );
        assert!(
            result.is_err(),
            "recognition led to invocation (which fails without clause code) — \
             the walk did not skip it"
        );
    }

    // --- §8.6.3 lexical-shadow shield (S103 Defect 2) ---

    fn shadow_stub(macro_name: &'static str) -> RecognizeOneStub {
        RecognizeOneStub {
            tables: dashmap::DashMap::new(),
            macro_name,
            asked: Vec::new(),
            ids: template_scope::ExpansionIds::default(),
        }
    }

    // spec: spec/08-modules.md §8.6.3 — a `let` binding named `g` lexically
    // shadows a top-level zero-arg `def`-macro `g`. Neither the BINDER `g` nor
    // the body READ `g` (which resolves to the local) may be macro-expanded; the
    // form round-trips unchanged and the walk never even attempts to invoke `g`.
    #[test]
    fn let_binder_and_body_shadow_zero_arg_macro() {
        let mut resolver = shadow_stub("g");
        let form = cranelisp_frontend::parse("(let [g 7] g)")
            .unwrap()
            .remove(0);
        let expanded = expand_sexp_recursive(form.clone(), &mut resolver, 0, None)
            .expect("a lexically-shadowed g must not be macro-invoked");
        assert_eq!(expanded.format_flat(), form.format_flat());
        assert!(
            !resolver.asked.contains(&"g".to_string()),
            "a shadowed binder/read must not be recognized: asked={:?}",
            resolver.asked
        );
    }

    // spec: spec/08-modules.md §8.6.3 — a `fn`/`defn` PARAMETER named `g` shadows
    // the top-level macro `g` in the body. The param binder (with its `:Int`
    // annotation) and the body read are both held; the form round-trips.
    #[test]
    fn defn_param_shadows_zero_arg_macro() {
        let mut resolver = shadow_stub("g");
        let form = cranelisp_frontend::parse("(defn f [:Int g] g)")
            .unwrap()
            .remove(0);
        let expanded = expand_sexp_recursive(form.clone(), &mut resolver, 0, None)
            .expect("a shadowing param g must not be macro-invoked");
        assert_eq!(expanded.format_flat(), form.format_flat());
        assert!(
            !resolver.asked.contains(&"g".to_string()),
            "asked={:?}",
            resolver.asked
        );
    }

    // spec: spec/08-modules.md §8.6.3 — a `match` PATTERN variable `g` shadows the
    // top-level macro `g` in the arm body. The pattern `(Box g)` is held verbatim
    // (its `g` is a binder, not a read) and the arm body `g` resolves to the local.
    #[test]
    fn match_pattern_var_shadows_zero_arg_macro() {
        let mut resolver = shadow_stub("g");
        let form = cranelisp_frontend::parse("(match b [(Box g) g])")
            .unwrap()
            .remove(0);
        let expanded = expand_sexp_recursive(form.clone(), &mut resolver, 0, None)
            .expect("a shadowing pattern var g must not be macro-invoked");
        assert_eq!(expanded.format_flat(), form.format_flat());
        assert!(
            !resolver.asked.contains(&"g".to_string()),
            "asked={:?}",
            resolver.asked
        );
    }

    // spec: spec/08-modules.md §8.6.3 — the defn NAME is in scope inside its own
    // body (a self-call is a reference to THIS definition), so a module-scope
    // zero-arg macro whose name collides with the `defn` being defined does NOT
    // expand in that body. `expansion-qualification-scope.md` §2.5 rules that
    // BOTH scope-aware walks seed the name; this is the EXPANDER half of that
    // mirror (the pass's half is pinned by
    // `template_scope::tests::each_binder_form_binds_its_own_expansions_reads`).
    //
    // On this side the seeded set gates macro EXPANSION, so the seeding is a real
    // behaviour change and needs its own standing guard: reverting the expander
    // half alone left the whole suite green (FIXME 0792).
    //
    // Fail-on-revert: without the seeding, `(g)` in the body is recognized, the
    // walk attempts invocation, and the stub (which holds no clause code) makes
    // `expand_sexp_recursive` return `Err` — the `.expect` below fires.
    //
    // Discriminating control IN CELL: the free, unshadowed `h` in the same body
    // IS still asked about, so a blanket "skip the whole defn body" regression
    // cannot pass this cell (it would be rescued only by sibling cells otherwise).
    #[test]
    fn defn_name_shadows_zero_arg_macro_in_its_own_body() {
        let mut resolver = shadow_stub("g");
        let form = cranelisp_frontend::parse("(defn g [] (add-i64 (g) h))")
            .unwrap()
            .remove(0);
        let expanded = expand_sexp_recursive(form.clone(), &mut resolver, 0, None)
            .expect("the defn's own name must not be macro-invoked inside its body");
        assert_eq!(expanded.format_flat(), form.format_flat());
        assert!(
            !resolver.asked.contains(&"g".to_string()),
            "the defn self-name must not even be recognized in its own body: asked={:?}",
            resolver.asked
        );
        assert!(
            resolver.asked.contains(&"h".to_string()),
            "control: a free symbol in the SAME body is still walked — the seeding \
             is defn-name-scoped, not a blanket body skip: asked={:?}",
            resolver.asked
        );
    }

    // spec: spec/08-modules.md §8.6.3 — multi-arity variant bodies share the same
    // defn self-name scope (`expansion-qualification-scope.md` §2.5).
    // Same fail-on-revert and same in-cell control as the single-arity cell.
    #[test]
    fn defn_name_shadows_zero_arg_macro_in_multi_arity_variant_bodies() {
        let mut resolver = shadow_stub("g");
        let form = cranelisp_frontend::parse("(defn g ([] (g)) ([x] (add-i64 (g) h)))")
            .unwrap()
            .remove(0);
        let expanded = expand_sexp_recursive(form.clone(), &mut resolver, 0, None)
            .expect("multi-arity variant bodies must also see the defn self-name");
        assert_eq!(expanded.format_flat(), form.format_flat());
        assert!(
            !resolver.asked.contains(&"g".to_string()),
            "the defn self-name must not be recognized in any variant body: asked={:?}",
            resolver.asked
        );
        assert!(
            resolver.asked.contains(&"h".to_string()),
            "control: a free symbol in a variant body is still walked: asked={:?}",
            resolver.asked
        );
    }

    // Negative twin (don't over-shield reads): a `g` in VALUE position — a `let`
    // binding whose VALUE reads `g` (a genuine read of the module-scope macro,
    // NOT shadowed by the unrelated binder `h`) — IS still recognized and
    // expanded. Recognition leads to invocation, which fails without clause code.
    // spec: spec/08-modules.md §8.6.3
    #[test]
    fn free_read_in_let_value_still_expands() {
        let mut resolver = shadow_stub("g");
        let form = cranelisp_frontend::parse("(let [h g] h)")
            .unwrap()
            .remove(0);
        let result = expand_sexp_recursive(form, &mut resolver, 0, None);
        assert!(
            resolver.asked.contains(&"g".to_string()),
            "a free (unshadowed) read of g must still be recognized: asked={:?}",
            resolver.asked
        );
        assert!(
            result.is_err(),
            "recognition of the free g led to invocation (fails without clause code)"
        );
    }

    // --- §9.4 quote shield (S111, design/int/int.md#66-pass-1-quote-shield) ---

    // spec: spec/09-macros.md §9.4.4 — Rule Q: a `(quote …)` form is pure data
    // held FULLY verbatim, with NO descent. A macro-call-shaped list inside the
    // quoted datum must NOT be recognized (the corruption `'(m x)` would suffer
    // without the shield); the form round-trips unchanged and the walk never
    // even ASKS about the quoted `m`.
    #[test]
    fn quote_form_held_verbatim_shields_inner_macro() {
        let mut resolver = shadow_stub("m");
        let form = cranelisp_frontend::parse("(quote (m x))")
            .unwrap()
            .remove(0);
        let expanded = expand_sexp_recursive(form.clone(), &mut resolver, 0, None)
            .expect("quoted data must not be expanded");
        assert_eq!(
            expanded.format_flat(),
            form.format_flat(),
            "quote round-trips verbatim"
        );
        assert!(
            !resolver.asked.contains(&"m".to_string()),
            "a macro under quote must not be recognized: asked={:?}",
            resolver.asked
        );
    }

    // spec: spec/09-macros.md §9.4.4 — Rule QQ, template data: a macro-call-shaped
    // list under `quasiquote` OUTSIDE any unquote is template data, held verbatim
    // — `m` is not recognized.
    #[test]
    fn quasiquote_template_data_shields_macro() {
        let mut resolver = shadow_stub("m");
        let form = cranelisp_frontend::parse("(quasiquote (m x))")
            .unwrap()
            .remove(0);
        let expanded = expand_sexp_recursive(form.clone(), &mut resolver, 0, None)
            .expect("quasiquote template data must not be expanded");
        assert_eq!(
            expanded.format_flat(),
            form.format_flat(),
            "template data round-trips"
        );
        assert!(
            !resolver.asked.contains(&"m".to_string()),
            "a macro in template data must not be recognized: asked={:?}",
            resolver.asked
        );
    }

    // spec: spec/09-macros.md §9.4.2 — Rule QQ, LIVE unquote: the body of an
    // `unquote` at the matching depth is an ordinary expression position, re-
    // entered through `expand_scoped`. The walk DOES recognize the macro `m`
    // there (and here fails at invocation without clause code — proving the
    // shield descended, not that it over-shielded).
    #[test]
    fn quasiquote_live_unquote_expands_macro() {
        let mut resolver = shadow_stub("m");
        let form = cranelisp_frontend::parse("(quasiquote (a (unquote (m))))")
            .unwrap()
            .remove(0);
        let result = expand_sexp_recursive(form, &mut resolver, 0, None);
        assert!(
            resolver.asked.contains(&"m".to_string()),
            "a macro under a LIVE unquote must be recognized: asked={:?}",
            resolver.asked
        );
        assert!(
            result.is_err(),
            "recognition led to invocation (fails without clause code) — the shield descended"
        );
    }

    // spec: spec/09-macros.md §9.4.4 (depth guard) — the shield tracks nesting
    // depth exactly: an `unquote` inside a NESTED quasiquote belongs to the inner
    // template (qq_depth 1 for the outer), so it stays shielded at outer
    // processing — the macro `m` is NOT recognized.
    #[test]
    fn nested_quasiquote_depth_shields_inner_unquote() {
        let mut resolver = shadow_stub("m");
        let form = cranelisp_frontend::parse("(quasiquote (a (quasiquote (b (unquote (m x))))))")
            .unwrap()
            .remove(0);
        let expanded = expand_sexp_recursive(form.clone(), &mut resolver, 0, None)
            .expect("an inner-quasiquote unquote stays shielded at the outer level");
        assert_eq!(
            expanded.format_flat(),
            form.format_flat(),
            "nested template round-trips"
        );
        assert!(
            !resolver.asked.contains(&"m".to_string()),
            "a depth-1 unquote must not expand at the outer level: asked={:?}",
            resolver.asked
        );
    }

    // spec: spec/09-macros.md §9.4.4 — a `(quote …)` encountered WHILE shielding a
    // quasiquote is an ORDINARY list (§5.1): shield_qq keeps walking its children
    // at the same depth, so a live unquote inside it is still found (`` `(quote ~(m)) ``
    // — the `~(m)` is live). The macro IS recognized (proving no quote
    // short-circuit inside shield_qq).
    #[test]
    fn quote_under_active_quasiquote_is_ordinary_list() {
        let mut resolver = shadow_stub("m");
        let form = cranelisp_frontend::parse("(quasiquote (quote (unquote (m))))")
            .unwrap()
            .remove(0);
        let result = expand_sexp_recursive(form, &mut resolver, 0, None);
        assert!(
            resolver.asked.contains(&"m".to_string()),
            "a live unquote inside a quoted list under quasiquote must be found: asked={:?}",
            resolver.asked
        );
        assert!(
            result.is_err(),
            "recognition led to invocation (fails without clause code)"
        );
    }

    // spec: macro-availability-model.md §5 — recognition is the types primitive
    // (`resolve_macro_head` over a committed View::single(live)).
    #[test]
    fn recognize_macro_head_finds_local_macro() {
        let tables = tables_with_macro("user", "twice", 1);
        let aliases = ModuleAliases::default();
        let pf = cranelisp_typecheck::PreludeFallback::default();
        let module = ModuleFullPath::from("user");
        let fq = recognize_macro_head(&tables, &aliases, &pf, &module, "twice", Span::SYNTHETIC)
            .expect("no hard error")
            .expect("twice is a macro head");
        assert_eq!(fq.symbol, Symbol::from("twice"));
        assert_eq!(fq.module, ModuleFullPath::from("user"));
    }

    // spec: macro-availability-model.md §1 — a forward (pre-defmacro) reference
    // is NOT a macro head: Ok(None), flows on as an ordinary reference.
    #[test]
    fn recognize_macro_head_forward_reference_is_none() {
        let tables = tables_with_macro("user", "twice", 1);
        let aliases = ModuleAliases::default();
        let pf = cranelisp_typecheck::PreludeFallback::default();
        let module = ModuleFullPath::from("user");
        let r = recognize_macro_head(
            &tables,
            &aliases,
            &pf,
            &module,
            "not-yet-defined",
            Span::SYNTHETIC,
        )
        .expect("no hard error");
        assert!(r.is_none(), "an undefined name is not a macro head");
    }

    // spec: macro-availability-model.md §5 — recognition over an absent
    // current module yields Ok(None) (no macros recognizable from nothing).
    #[test]
    fn recognize_macro_head_absent_module_is_none() {
        let tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
            dashmap::DashMap::new();
        let aliases = ModuleAliases::default();
        let pf = cranelisp_typecheck::PreludeFallback::default();
        let module = ModuleFullPath::from("ghost");
        let r = recognize_macro_head(&tables, &aliases, &pf, &module, "anything", Span::SYNTHETIC)
            .expect("no hard error");
        assert!(r.is_none());
    }

    // spec: design/int/int.md §7.6.2 — `/expand` records nothing: expanding a
    // qualified macro head changes no table's lookup dependencies.
    #[test]
    fn expand_command_of_qualified_macro_head_changes_no_table() {
        use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
        let dir = tempfile::tempdir().unwrap();
        let settings = SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        };
        let mut session = CompilerSession::new(settings, dir.path().to_path_buf(), "user")
            .expect("test session bootstrap");
        session.set_lib_dirs(Vec::new());
        session
            .register_module_with_source("b", "(defmacro m [] `11)\n", &dir.path().join("b.cl"))
            .unwrap();
        let recorded = |session: &CompilerSession| -> Vec<(String, Vec<String>)> {
            let mut all: Vec<_> = session
                .shared
                .symbol_tables
                .iter()
                .map(|table| {
                    let modules = table.lookup_dependencies().map(|m| m.to_string()).collect();
                    (table.key().to_string(), modules)
                })
                .collect();
            all.sort();
            all
        };
        let before = recorded(&session);

        let expanded = session.expand_form_sexp("(b/m)").unwrap();

        assert!(matches!(expanded, Sexp::Int(11, _)), "{expanded:?}");
        assert_eq!(recorded(&session), before);
        session.shutdown();
    }

    // spec: macro-expansion-ownership.md §1 "Binary" / §2 — JitMacroExpander surfaces a clear
    // Aborted diagnostic when a recognized macro's clause code is not in memory
    // (an orchestrator-sequencing condition), rather than misbehaving silently.
    #[test]
    fn jit_macro_expander_absent_clause_code_is_clear_abort() {
        // The macro entry exists (recognition succeeds) but its clause function
        // was never JIT-compiled, so its GOT slot is empty.
        let tables = tables_with_macro("user", "twice", 1);
        let expander = JitMacroExpander {
            symbol_tables: &tables,
        };
        let fq = FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: Symbol::from("twice"),
        };
        let err = expander
            .invoke_expansion(&fq, &[], "0_0", Span::SYNTHETIC)
            .err()
            .expect("clause code is absent");
        match err {
            MacroInvokeError::Aborted { message, .. } => {
                assert!(
                    message.contains("not in memory"),
                    "diagnostic names the in-memory condition: {message}"
                );
            }
            other => panic!("expected Aborted, got {other:?}"),
        }
    }

    fn invoke_errors(message: &str) -> [MacroInvokeError; 2] {
        let fq = || FQSymbol {
            module: "control".into(),
            symbol: "cond".into(),
        };
        let span = Span::new(12, 21);
        [
            MacroInvokeError::Aborted {
                fq: fq(),
                message: message.into(),
                span,
            },
            MacroInvokeError::Malformed {
                fq: fq(),
                message: message.into(),
                span,
            },
        ]
    }

    fn assert_names_the_macro(error: &MacroInvokeError) {
        let rendered = error.to_string();
        assert!(rendered.contains("control/cond"), "{rendered}");
        assert!(!rendered.contains("FQSymbol {"), "{rendered}");
    }

    #[test]
    fn aborted_display_uses_fq_display_not_debug() {
        assert_names_the_macro(&invoke_errors("body stopped")[0]);
    }

    #[test]
    fn malformed_display_uses_fq_display_not_debug() {
        assert_names_the_macro(&invoke_errors("not a heap pointer")[1]);
    }

    // Row EL-2: the caller's error states the position, in the unit it
    // presents; a span here would be a second one, in bytes.
    #[test]
    fn display_renders_the_macro_and_the_message_and_no_span() {
        assert_eq!(
            invoke_errors("no clause takes 2 arguments").map(|error| error.to_string()),
            [
                "macro `control/cond` aborted: no clause takes 2 arguments",
                "macro `control/cond` returned malformed sexp: no clause takes 2 arguments",
            ]
        );
    }

    /// Hand-build a `MacroClauseDescriptor` with the given fixed-param count and
    /// variadic flag; the `func_ptr` is never dereferenced by the diagnostic
    /// path (clause matching + message building read only `params`/`rest_param`).
    fn clause(fixed: usize, variadic: bool) -> MacroClauseDescriptor {
        MacroClauseDescriptor {
            clause_index: 0,
            params: (0..fixed)
                .map(|i| MacroParam::Name(Symbol::from(format!("p{i}"))))
                .collect(),
            rest_param: variadic.then(|| Symbol::from("rest")),
        }
    }

    // spec: spec/09-macros.md §9.4 (multi-clause defmacro) + AGENTS.md §Design
    // Principles (self-documenting REPL) — the clause-exhaustion diagnostic
    // anchors at the USER-CALL span (threaded down the expansion recursion, NOT
    // a synthetic ≥1_000_000 expansion-buffer offset) and surfaces the accepted
    // clause arities derived from the actual clause set. Guards FIXME 0485.
    #[test]
    fn no_matching_clause_error_reports_user_span_and_clause_arities() {
        // A `cond`-shaped clause set: `([] …)` (0, no rest) + `([t b &rest] …)`
        // (2, variadic) → accepted arities "0 or 2+".
        let clauses = vec![clause(0, false), clause(2, true)];
        let fq = FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: Symbol::from("mycond"),
        };
        // The user typed the call at a REAL source position, not synthetic.
        let user_span = Span::new(42, 63);
        // 1 argument matches neither clause (the recursion bottom).
        let args = [Sexp::Bool(false, Span::SYNTHETIC)];
        let err = no_matching_clause_error(&fq, &clauses, &args, user_span);
        match err {
            MacroInvokeError::Malformed {
                message,
                span,
                fq: efq,
            } => {
                // (a) span IS the user-call span, never a synthetic offset.
                assert_eq!(span, user_span, "must carry the user-call span");
                assert!(
                    span.start < 1_000_000 && span.end < 1_000_000,
                    "must not be a synthetic expansion-buffer span: {span}"
                );
                // (b) arity hint derived from the clause set.
                assert!(
                    message.contains("0 or 2+"),
                    "arity hint from the clause set: {message}"
                );
                assert!(
                    message.contains("1 argument(s)"),
                    "the call's grain: {message}"
                );
                assert_eq!(efq.symbol, Symbol::from("mycond"));
            }
            other => panic!("expected Malformed, got {other:?}"),
        }
    }

    // spec: spec/09-macros.md §9.4 — the arity description is derived from the
    // MacroClauseDescriptor shapes for ANY multi-clause macro, not a cond-hardcoded
    // string: fixed count, `+` for variadic, dedup, joined for display.
    #[test]
    fn describe_clause_arities_is_general_not_cond_specific() {
        // Single fixed-arity clause.
        assert_eq!(describe_clause_arities(&[clause(2, false)]), "2");
        // Single variadic clause.
        assert_eq!(describe_clause_arities(&[clause(1, true)]), "1+");
        // cond shape: 0 fixed + 2-variadic → "0 or 2+".
        assert_eq!(
            describe_clause_arities(&[clause(0, false), clause(2, true)]),
            "0 or 2+"
        );
        // A different multi-clause macro: 1, 2, 3+.
        assert_eq!(
            describe_clause_arities(&[clause(1, false), clause(2, false), clause(3, true)]),
            "1, 2 or 3+"
        );
        // Duplicate arities collapse.
        assert_eq!(
            describe_clause_arities(&[clause(2, false), clause(2, false)]),
            "2"
        );
    }

    // spec: macro-availability-model.md §5 — a name resolving to a non-macro
    // entry is not a macro head (the head flows on as an ordinary call).
    #[test]
    fn recognize_non_macro_entry_is_none() {
        let path = ModuleFullPath::from("user");
        let tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
            dashmap::DashMap::new();
        let mut st = crate::code::SessionSymbolTable::new_with_params(path.clone());
        let _ = crate::repl::test_support::install_userfn(
            &mut st,
            "plain-fn",
            None,
            Visibility::Public,
        );
        tables.insert(path, st);
        let aliases = ModuleAliases::default();
        let pf = cranelisp_typecheck::PreludeFallback::default();
        let module = ModuleFullPath::from("user");
        let r = recognize_macro_head(&tables, &aliases, &pf, &module, "plain-fn", Span::SYNTHETIC)
            .expect("no hard error");
        assert!(r.is_none(), "a regular fn is not a macro head");
    }

    /// Build a one-module symbol table set with `name` registered as a macro
    /// with the given `visibility` (for prelude-fallback public-only tests).
    fn tables_with_macro_vis(
        module: &str,
        name: &str,
        visibility: cranelisp_types::Visibility,
    ) -> dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> {
        let path = ModuleFullPath::from(module);
        let tables = dashmap::DashMap::new();
        let mut st = crate::code::SessionSymbolTable::new_with_params(path.clone());
        crate::repl::test_support::install_macro_fixture(
            &mut st,
            name,
            cranelisp_types::Sexp::List(vec![], Span::SYNTHETIC),
            vec![Vec::new()],
            visibility,
        );
        tables.insert(path, st);
        tables
    }

    // spec: design/int/int.md §6.5 — a PUBLIC prelude-provided macro
    // is recognized from a user module via the implicit outer scope when the
    // module's prelude_fallback bit is ON (the §2 regression fix).
    #[test]
    fn recognize_macro_head_falls_back_to_public_prelude_macro() {
        let tables = tables_with_macro_vis("prelude", "when", cranelisp_types::Visibility::Public);
        // The user module exists but has no `when` in its inner table.
        let user = ModuleFullPath::from("user");
        tables.insert(
            user.clone(),
            crate::code::SessionSymbolTable::new_with_params(user.clone()),
        );
        let aliases = ModuleAliases::default();
        let pf = cranelisp_typecheck::PreludeFallback::default();
        pf.insert(user.clone(), true);
        let fq = recognize_macro_head(&tables, &aliases, &pf, &user, "when", Span::SYNTHETIC)
            .expect("no hard error")
            .expect("public prelude macro is recognized via the outer scope");
        assert_eq!(fq.symbol, Symbol::from("when"));
        assert_eq!(fq.module, ModuleFullPath::from("prelude"));
    }

    // spec: design/int/int.md §6.5 / /review I-1 — a PRIVATE prelude
    // macro must NOT be recognized from a user module through the implicit outer
    // scope (public-only). It is treated as not-a-macro-head and does not leak.
    #[test]
    fn recognize_macro_head_does_not_leak_private_prelude_macro() {
        let tables =
            tables_with_macro_vis("prelude", "secret", cranelisp_types::Visibility::Private);
        let user = ModuleFullPath::from("user");
        tables.insert(
            user.clone(),
            crate::code::SessionSymbolTable::new_with_params(user.clone()),
        );
        let aliases = ModuleAliases::default();
        let pf = cranelisp_typecheck::PreludeFallback::default();
        pf.insert(user.clone(), true);
        let r = recognize_macro_head(&tables, &aliases, &pf, &user, "secret", Span::SYNTHETIC)
            .expect("no hard error");
        assert!(
            r.is_none(),
            "a private prelude macro must not leak to a user module"
        );
    }

    // spec: design/int/int.md §6.5 — absence-is-OFF: with the bit
    // OFF for the module, NO prelude fallback fires (the name stays unbound).
    #[test]
    fn recognize_macro_head_no_fallback_when_bit_off() {
        let tables = tables_with_macro_vis("prelude", "when", cranelisp_types::Visibility::Public);
        let user = ModuleFullPath::from("user");
        tables.insert(
            user.clone(),
            crate::code::SessionSymbolTable::new_with_params(user.clone()),
        );
        let aliases = ModuleAliases::default();
        // Bit absent ⇒ OFF.
        let pf = cranelisp_typecheck::PreludeFallback::default();
        let r = recognize_macro_head(&tables, &aliases, &pf, &user, "when", Span::SYNTHETIC)
            .expect("no hard error");
        assert!(
            r.is_none(),
            "no fallback when the prelude_fallback bit is OFF"
        );
    }

    // spec: 09-macros.md section 9.7 — marshal round-trip via expand
    #[test]
    fn test_marshal_roundtrip_all_variants() {
        // Test all Sexp variants through marshal round-trip.
        let cases: Vec<Sexp> = vec![
            Sexp::Int(42, Span::SYNTHETIC),
            Sexp::Int(-1, Span::SYNTHETIC),
            Sexp::Float(2.5, Span::SYNTHETIC),
            Sexp::Bool(true, Span::SYNTHETIC),
            Sexp::Bool(false, Span::SYNTHETIC),
            Sexp::Str("hello world".to_string(), Span::SYNTHETIC),
            Sexp::Symbol(
                "my-var".to_string(),
                Span::SYNTHETIC,
                cranelisp_types::ReferenceScope::Enclosing,
            ),
            Sexp::List(
                vec![Sexp::Int(1, Span::SYNTHETIC), Sexp::Int(2, Span::SYNTHETIC)],
                Span::SYNTHETIC,
            ),
            Sexp::Bracket(
                vec![Sexp::Symbol(
                    "x".to_string(),
                    Span::SYNTHETIC,
                    cranelisp_types::ReferenceScope::Enclosing,
                )],
                Span::SYNTHETIC,
            ),
        ];

        for case in &cases {
            let rt = marshal::sexp_to_runtime(case);
            let back = marshal::runtime_to_sexp(rt.as_borrowed());
            cranelisp_intrinsics::drop::consume_sexp(rt);
            match (case, &back) {
                (Sexp::Int(a, _), Sexp::Int(b, _)) => assert_eq!(a, b),
                (Sexp::Float(a, _), Sexp::Float(b, _)) => {
                    assert!((a - b).abs() < f64::EPSILON);
                }
                (Sexp::Bool(a, _), Sexp::Bool(b, _)) => assert_eq!(a, b),
                (Sexp::Str(a, _), Sexp::Str(b, _)) => assert_eq!(a, b),
                (Sexp::Symbol(a, _, _), Sexp::Symbol(b, _, _)) => assert_eq!(a, b),
                (Sexp::List(a, _), Sexp::List(b, _)) => assert_eq!(a.len(), b.len()),
                (Sexp::Bracket(a, _), Sexp::Bracket(b, _)) => assert_eq!(a.len(), b.len()),
                _ => panic!(
                    "variant mismatch: {:?} vs {:?}",
                    std::mem::discriminant(case),
                    std::mem::discriminant(&back)
                ),
            }
        }
    }

    // spec: 09-macros.md section 9.7 — SList round-trip
    #[test]
    fn test_slist_roundtrip() {
        let items = vec![
            marshal::sexp_to_runtime(&Sexp::Int(1, Span::SYNTHETIC)),
            marshal::sexp_to_runtime(&Sexp::Symbol(
                "x".to_string(),
                Span::SYNTHETIC,
                cranelisp_types::ReferenceScope::Enclosing,
            )),
            marshal::sexp_to_runtime(&Sexp::Str("hello".to_string(), Span::SYNTHETIC)),
        ];
        let slist = marshal::build_runtime_slist(items);
        cranelisp_intrinsics::drop::consume_slist(slist);

        // Read back by wrapping in a SexpList and reading.
        let wrapped = Sexp::List(
            vec![
                Sexp::Int(1, Span::SYNTHETIC),
                Sexp::Symbol(
                    "x".to_string(),
                    Span::SYNTHETIC,
                    cranelisp_types::ReferenceScope::Enclosing,
                ),
                Sexp::Str("hello".to_string(), Span::SYNTHETIC),
            ],
            Span::SYNTHETIC,
        );
        let rt = marshal::sexp_to_runtime(&wrapped);
        let back = marshal::runtime_to_sexp(rt.as_borrowed());
        cranelisp_intrinsics::drop::consume_sexp(rt);
        if let Sexp::List(children, _) = back {
            assert_eq!(children.len(), 3);
            assert!(matches!(&children[0], Sexp::Int(1, _)));
            assert!(matches!(&children[1], Sexp::Symbol(s, _, _) if s == "x"));
            assert!(matches!(&children[2], Sexp::Str(s, _) if s == "hello"));
        } else {
            panic!("expected List");
        }
    }
}

#[cfg(test)]
mod nesting_level_tests {
    use super::*;

    fn enter_nested(levels: usize) -> Result<Vec<NestingLevel>, CranelispError> {
        (0..levels)
            .map(|_| NestingLevel::enter(Span::new(4, 9), None))
            .collect()
    }

    // spec: design/arch/interfaces.md row NL-1 — the expand loop admits a node
    // at the limit and refuses one level more, naming the limit, at the
    // innermost written node; the walk's levels are released on return.
    #[test]
    fn expand_loop_refuses_one_level_past_the_limit() {
        let limit = cranelisp_frontend::COMPILATION_NESTING_LIMIT;
        let held = enter_nested(limit).expect("the limit itself is admitted");
        let refusal = NestingLevel::enter(Span::new(4, 9), None)
            .err()
            .expect("one level more is refused");
        assert!(
            refusal.to_string().contains(&limit.to_string()),
            "{refusal}"
        );
        assert_eq!(refusal.location().span, Span::new(4, 9));
        drop(held);
        assert_eq!(EXPAND_LEVEL.with(|level| level.get()), 0);
    }

    // row NL-1 — a re-expanded result stands at its call's level.
    #[test]
    fn a_re_expanded_result_takes_its_calls_level() {
        let _call = NestingLevel::enter(Span::new(0, 1), None).unwrap();
        let inside = NestingLevel::at_call_level(|| EXPAND_LEVEL.with(|level| level.get()));
        assert_eq!(inside, 0);
        assert_eq!(EXPAND_LEVEL.with(|level| level.get()), 1);
    }
}
