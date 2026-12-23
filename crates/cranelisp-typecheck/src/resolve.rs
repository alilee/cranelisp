//! Resolve TypeExpr (source annotations) to Type.
//!
//! All resolution returns Result, never panics (addresses audit HIGH-4).
//!
//! Resolution matches directly on the terminal [`Binding`] candidates returned
//! by the injected `resolve_candidates` closure — no intermediate snapshot map.
//! The closure (built by the caller, which owns the symbol table) performs the
//! scoped candidate resolution and hands back each terminal binding with its
//! canonical [`FQSymbol`]; this module keeps the type-namespace candidates,
//! requires exactly one, and reads everything it needs off that binding: ADT
//! `FQTypeName` and arity from its `TypeDefInfo`, the bare `Type` variant from
//! `TypeRecord::Intrinsic`. Keeping resolve.rs on the boundary type `Binding`
//! (rather than the checker's internals) preserves its decoupling.

use std::cell::RefCell;
use std::collections::HashMap;

use cranelisp_types::{
    Binding, BoundRef, CodeStore, Decl, FQSymbol, FQTypeName, ModuleFullPath, ReferenceScope,
    ResolveError, Span, Symbol, Type, TypeExpr, TypeId, TypeRecord, TypeRef,
};

use crate::checker::{is_type_candidate, type_def_view_of};

/// Head-resolution environment for the ONE `TypeExpr -> Type` walk (FIXME 0590).
///
/// The structural recursion, the `/`-guarded mint, the co-reference `var_map`
/// threading, and the ADT arity validation are written ONCE in
/// [`resolve_type_expr`]. What varies per call site is bundled here — this
/// object generalises the two closures the resolver historically took
/// (`resolve_terminal` + `mint_free_var`) with the head-binding *data* the four
/// former mirror resolvers each hand-rolled (Self substitution, HKT
/// constructor-variable interception). It carries NO recursion of its own — a
/// new resolution context is a new `TypeExprCtx` construction, never a second
/// `TypeExpr`-matching walk (the §5 fifth-mirror invariant).
pub(crate) struct TypeExprCtx<'a, C: CodeStore> {
    /// Resolve every terminal declaration exposed under this spelling. The
    /// resolver filters to type declarations before applying cardinality.
    pub resolve_candidates:
        &'a dyn Fn(&TypeRef) -> Result<Vec<(Binding<C>, FQSymbol)>, ResolveError>,
    /// The module whose scope `resolve_candidates` searches. A refusal of an
    /// unqualified spelling names it.
    pub module: &'a ModuleFullPath,
    /// The module a qualified spelling names, by the walk, when it is not the
    /// module being checked; `None` for a bare or own-module spelling. A
    /// member that module lacks is [`TypeExprError::MemberAbsent`]
    /// (typecheck §7.3.1).
    pub qualified_home: &'a dyn Fn(&TypeRef) -> Option<ModuleFullPath>,
    /// Mint a fresh unification var for a `TypeVar` name that misses `var_map`.
    /// `Some` in annotation / trait-sig / HKT-sig contexts; `None` in the
    /// `deftype`-field / platform-sig contexts (a free-var miss there is
    /// `TypeNotFound`, §3.9.3).
    pub mint_free_var: Option<&'a dyn Fn() -> TypeId>,
    /// The `Self` substitution. `Some` in trait/impl-method sig contexts (a var
    /// `Type::Var(self_id)` in the decl, a concrete ADT in the impl); `None`
    /// elsewhere, where `SelfType` errors. The trait's type-parameter names
    /// (`self_params`) alias it.
    pub self_type: Option<Type>,
    /// Trait type-parameter names that resolve to `self_type` (e.g. `a` in
    /// `(deftrait (Eq a) ...)`). Empty outside trait/impl-sig contexts and in
    /// HKT contexts (there the trait params are constructor variables, carried
    /// in `con_vars`).
    pub self_params: &'a [Symbol],
    /// HKT constructor-variable interception; `None` outside HKT contexts.
    pub con_vars: ConVars<'a>,
    /// What a bound type variable (`TypeExpr::BoundedVar`) means at the site
    /// (traits §3.3.4). Every entry states it; a site that admits no bound
    /// refuses, so no caller drops one silently.
    pub bounds: BoundPolicy<'a>,
}

/// The positions where a bound inside a type is refused, for its diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RefusedBoundPosition {
    /// A `deftype` field: a type definition declares no constraint.
    TypeDefinitionField,
    /// `check_type_expr`: a platform signature or a REPL search pattern,
    /// whose `Type` holds no bound.
    TypeOnly,
    /// A site that has not been given a meaning for a bound.
    Unadmitted,
}

impl std::fmt::Display for RefusedBoundPosition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::TypeDefinitionField => "a type definition's field",
            Self::TypeOnly => "a type that carries no bound",
            Self::Unadmitted => "this position",
        })
    }
}

/// A bound written on a type variable inside a type, with its subject.
#[derive(Clone, Debug)]
pub(crate) struct WrittenTypeBound {
    pub bound: BoundRef,
    pub subject_var: TypeId,
}

/// A site's policy for a bound type variable (traits §3.3.4).
pub(crate) enum BoundPolicy<'a> {
    /// The bound has no meaning here and is refused at the site.
    Refused(RefusedBoundPosition),
    /// The bound is handed to the site, which resolves it through the one
    /// bound resolver and gives it the site's meaning (declared or checked).
    Admitted(&'a RefCell<Vec<WrittenTypeBound>>),
    /// The subject is read for its name and the bound is discarded: an
    /// instance's written scope (monomorphisation §3.7.1), whose recheck
    /// judges the bound at the site's own policy.
    NameOnly,
}

/// The one resolver's failure: a resolution refusal, or a bound written where
/// the site refuses one.
#[derive(Debug)]
pub(crate) enum TypeExprError {
    Resolve(ResolveError),
    BoundRefused(Box<RefusedBound>),
    /// A qualified type that another module, present in the session, lacks:
    /// the form's failure records `gap`, which the binary decides from the
    /// module's live state (spec §8.5.4 edges 1 and 4; typecheck §7.3.1).
    /// `error` is the located refusal outside a gap loop.
    MemberAbsent(Box<MemberAbsent>),
}

/// The gap and located refusal of [`TypeExprError::MemberAbsent`].
#[derive(Debug)]
pub(crate) struct MemberAbsent {
    pub(crate) gap: cranelisp_types::FQTypeName,
    pub(crate) error: ResolveError,
}

/// A bound written where the site refuses one, with its subject.
#[derive(Debug)]
pub(crate) struct RefusedBound {
    bound: BoundRef,
    subject: Symbol,
    position: RefusedBoundPosition,
    span: Span,
}

impl From<ResolveError> for TypeExprError {
    fn from(error: ResolveError) -> Self {
        Self::Resolve(error)
    }
}

impl TypeExprError {
    /// The resolution refusal of a test that writes no bound.
    #[cfg(test)]
    pub(crate) fn expect_resolve(self) -> ResolveError {
        match self {
            Self::Resolve(error) => error,
            Self::MemberAbsent(absent) => absent.error,
            Self::BoundRefused(_) => panic!("unexpected bound refusal: {self:?}"),
        }
    }

    /// The located error for the user.
    pub(crate) fn into_cranelisp_error(self) -> cranelisp_types::CranelispError {
        match self {
            Self::Resolve(error) => error.into(),
            Self::MemberAbsent(absent) => absent.error.into(),
            Self::BoundRefused(refused) => {
                let RefusedBound {
                    bound,
                    subject,
                    position,
                    span,
                } = *refused;
                cranelisp_types::CranelispError::TypeError {
                    message: format!(
                        "the bound `:{}` on type variable `{subject}` is not allowed in {position}",
                        bound.trait_ref
                    ),
                    location: cranelisp_types::ErrorLocation::from_span(span),
                }
            }
        }
    }
}

/// The three HKT constructor-variable regimes (Principle 20 — the "no con-vars"
/// / decl-`TyConApp` / impl-target-substitution distinction is explicit and
/// exhaustive, no boolean-flag drift).
pub(crate) enum ConVars<'a> {
    /// No constructor variables (every non-HKT context).
    None,
    /// HKT trait-decl sig: a bare con-var name → `Type::Var(id)`; a con-var
    /// head `(f a)` → `Type::TyConApp(id, args)`.
    Decl(&'a HashMap<Symbol, TypeId>),
    /// HKT impl-method sig: a con-var head `(f a)` → the impl target ADT
    /// `Type::ADT(target, args)`.
    Impl {
        names: &'a [Symbol],
        target: &'a FQTypeName,
    },
}

/// Resolve a type expression to a concrete type.
///
/// `var_map` maps type variable names (e.g., `:a`) to their allocated TypeIds.
/// It is `&mut` because a type-var name may be **minted on first sight** (see
/// `mint_free_var` below) and recorded here so that a later occurrence of the
/// same name — anywhere in the same resolution (`[:a x :a y]`, `:(Box a)`) —
/// resolves to the SAME `TypeId`.
///
/// `ctx.resolve_candidates` resolves a [`TypeRef`] to its terminal [`Binding`]
/// candidates via the caller's symbol table; a name with no type-namespace
/// candidate is `TypeNotFound`, and more than one distinct candidate is
/// `Ambiguous`.
///
/// This is the SOLE `TypeExpr -> Type` walk in the crate (FIXME 0590 §5): the
/// former four mirror resolvers — trait-method sigs, HKT trait sigs, HKT impl
/// sigs, and the platform-sig pre-walk — all route here now, each supplying a
/// [`TypeExprCtx`] that varies only in head-binding *data*.
///
/// `ctx.mint_free_var` controls what happens when a `TypeVar` name misses
/// `var_map` (spec §3.3; S109):
///
/// - **`Some(alloc)` — annotation AND trait/HKT-sig contexts** (`defn`/`fn`
///   parameter, a value annotation `:a form`, a type var nested in an applied
///   annotation `:(Box a)`, or a free type var in a trait/HKT method sig). A
///   lowercase type variable the source author *writes* is implicitly
///   universally quantified at the definition boundary, *identically to an
///   inference-generated variable*. A miss therefore **mints a fresh unification
///   variable** via `alloc()` (the checker's ordinary `fresh_var_id`
///   allocator), binds it in `var_map`, and returns `Type::Var`. Whether that
///   minted var is treated as a RIGID skolem or a flexible var is the *caller's*
///   decision — this resolver only mints and records for co-reference.
/// - **`None` — type-definition context** (`deftype` field, platform sig).
///   A `TypeVar` that is not a declared type parameter is an unbound reference
///   and a miss is an error. The case discrimination is entirely on
///   `TypeExpr::TypeVar` (a lowercase-leading identifier — the frontend routes
///   an uppercase name to `TypeExpr::Named`), so an unknown UPPERCASE type still
///   errors `TypeNotFound` regardless of `mint_free_var` (§3.9.3).
///
/// **Qualified names never mint (F2/0589).** A type variable is a *bare*
/// lowercase identifier (spec §3.3: `a, b, elem, f`). A `TypeVar` name that
/// contains a `/` is a module-qualified reference (`user/int`) the frontend has
/// mis-tagged as a `TypeVar`; it can never be a type variable, so it does NOT
/// mint even in annotation context — it falls to the `TypeNotFound` error
/// naming the qualified string.
pub(crate) fn resolve_type_expr<C: CodeStore>(
    texpr: &TypeExpr,
    var_map: &mut HashMap<Symbol, TypeId>,
    ctx: &TypeExprCtx<C>,
    span: Span,
) -> Result<Type, TypeExprError> {
    match texpr {
        TypeExpr::Named(name) => Ok(resolve_named(name, ctx, span)?),

        TypeExpr::FnType(params, ret) => {
            let mut param_types = Vec::with_capacity(params.len());
            for p in params {
                param_types.push(resolve_type_expr(p, var_map, ctx, span)?);
            }
            let ret_type = resolve_type_expr(ret, var_map, ctx, span)?;
            Ok(Type::Fn(param_types, Box::new(ret_type)))
        }

        TypeExpr::TypeVar(name) => Ok(resolve_type_var(name, var_map, ctx, span)?),

        // A bound attaches to its subject variable, not to a place in the
        // type (spec §3.4): the subject resolves as that variable in the
        // site's scope, and each bound goes to the site's policy.
        TypeExpr::BoundedVar(bounds, subject) => {
            let ty = resolve_type_var(subject, var_map, ctx, span)?;
            match &ctx.bounds {
                BoundPolicy::Refused(position) => {
                    Err(TypeExprError::BoundRefused(Box::new(RefusedBound {
                        bound: bounds
                            .first()
                            .cloned()
                            .expect("a bound type variable has a bound"),
                        subject: subject.clone(),
                        position: *position,
                        span,
                    })))
                }
                BoundPolicy::Admitted(sink) => {
                    if let Type::Var(subject_var) = ty {
                        sink.borrow_mut()
                            .extend(bounds.iter().map(|bound| WrittenTypeBound {
                                bound: bound.clone(),
                                subject_var,
                            }));
                    }
                    Ok(ty)
                }
                BoundPolicy::NameOnly => Ok(ty),
            }
        }

        // `self` substitutes `ctx.self_type` in a trait/impl-method signature;
        // anywhere else it is an unknown type under the spelling written
        // (spec §2.4.3: there is no `Self`).
        TypeExpr::SelfType => match &ctx.self_type {
            Some(t) => Ok(t.clone()),
            None => Err(ResolveError::TypeNotFound {
                name: cranelisp_types::TypeName::from("self"),
                from_module: ctx.module.clone(),
                span,
            }
            .into()),
        },

        TypeExpr::Applied(name, args) => resolve_applied(name, args, var_map, ctx, span),

        // A `Bounds([..])` annotation is NOT a concrete type — it is "an
        // unspecified type satisfying these trait bounds" (spec §3.9.2/§3.9.3,
        // FIXME 0346). It resolves to a *fresh constrained type variable*, not
        // to a `Type`, and the constraint must be accumulated onto the binder's
        // `Scheme.constraints`. That requires a fresh-var allocator and a
        // constraint sink (`active_constraints`) — neither of which this pure
        // `TypeExpr -> Type` resolver owns. The owning consumer
        // (`program.rs::register_defn_signature`, the try-type-then-trait site)
        // therefore intercepts `Bounds` *before* delegating here, so a `Bounds`
        // never reaches this arm in practice. Reaching it is an internal routing
        // bug; surface it rather than silently fabricating a concrete type.
        TypeExpr::Bounds(_) => Err(ResolveError::TypeNotFound {
            name: cranelisp_types::TypeName::from("<trait-bounds>"),
            from_module: ctx.module.clone(),
            span,
        }
        .into()),
    }
}

/// The module a refusal of `name` names: its written qualifier, else the
/// module whose scope was searched — a template's module for a reference the
/// template wrote, the context's otherwise.
fn searched_module<C: CodeStore>(name: &TypeRef, ctx: &TypeExprCtx<C>) -> ModuleFullPath {
    match (&name.module, &name.scope) {
        (Some(module), _) => module.clone(),
        (None, ReferenceScope::Module(module)) => module.clone(),
        (None, ReferenceScope::Enclosing) => ctx.module.clone(),
    }
}

fn type_not_found<C: CodeStore>(name: &TypeRef, ctx: &TypeExprCtx<C>, span: Span) -> ResolveError {
    ResolveError::TypeNotFound {
        name: name.name.clone(),
        from_module: searched_module(name, ctx),
        span,
    }
}

/// A not-found refusal of `name`: [`TypeExprError::MemberAbsent`] when the
/// spelling names another module, else the plain refusal.
fn not_found<C: CodeStore>(
    name: &TypeRef,
    ctx: &TypeExprCtx<C>,
    error: ResolveError,
) -> TypeExprError {
    match (ctx.qualified_home)(name) {
        Some(module) => TypeExprError::MemberAbsent(Box::new(MemberAbsent {
            gap: cranelisp_types::FQTypeName::new(module, name.name.clone()),
            error,
        })),
        None => error.into(),
    }
}

fn resolve_type_candidate<C: CodeStore>(
    name: &TypeRef,
    ctx: &TypeExprCtx<C>,
    span: Span,
) -> Result<Binding<C>, TypeExprError> {
    let candidates = match (ctx.resolve_candidates)(name) {
        Ok(candidates) => candidates,
        Err(
            error @ (ResolveError::TypeNotFound { .. }
            | ResolveError::TraitNotFound { .. }
            | ResolveError::ConstructorNotFound { .. }),
        ) => return Err(not_found(name, ctx, error)),
        Err(error) => return Err(error.into()),
    };
    let mut type_candidates = candidates
        .into_iter()
        .filter(|(entry, _)| is_type_candidate(entry))
        .collect::<Vec<_>>();
    type_candidates.sort_by_key(|(_, canonical)| canonical.to_string());
    type_candidates.dedup_by(|(_, left), (_, right)| left == right);
    match type_candidates.len() {
        0 => Err(not_found(name, ctx, type_not_found(name, ctx, span))),
        1 => Ok(type_candidates.pop().expect("one candidate").0),
        _ => Err(ResolveError::Ambiguous {
            name: Symbol::from(name.name.as_ref()),
            from_module: searched_module(name, ctx),
            candidates: type_candidates
                .into_iter()
                .map(|(_, canonical)| canonical)
                .collect(),
            span,
        }
        .into()),
    }
}

/// Resolve a `TypeVar` name to a `Type`, dispatching the head-binding policy.
///
/// Order: (1) an HKT-decl constructor variable → `Type::Var(con_id)`;
/// (2) a trait type-parameter name aliasing `Self` → `ctx.self_type`;
/// (3) a `var_map` co-reference hit → `Type::Var(id)`; (4) a bare lowercase
/// miss under `mint_free_var` → mint + record (a `/`-qualified name is a
/// module-qualified reference, never a var — it must NOT mint, F2/0589);
/// (5) else `TypeNotFound`.
fn resolve_type_var<C: CodeStore>(
    name: &Symbol,
    var_map: &mut HashMap<Symbol, TypeId>,
    ctx: &TypeExprCtx<C>,
    span: Span,
) -> Result<Type, ResolveError> {
    // (1) An HKT-decl constructor variable used bare as a type. A con-var is
    // never a free var, so this precedes the mint.
    if let ConVars::Decl(con_map) = &ctx.con_vars
        && let Some(&con_id) = con_map.get(name)
    {
        return Ok(Type::Var(con_id));
    }
    // (2) A trait type-parameter name aliases `Self` (both resolve to
    // `self_type`; the former mirror pre-seeded `param -> self_type`).
    if ctx.self_params.contains(name)
        && let Some(self_ty) = &ctx.self_type
    {
        return Ok(self_ty.clone());
    }
    // (3) Co-reference: an earlier occurrence of this name already minted an id.
    if let Some(&id) = var_map.get(name) {
        return Ok(Type::Var(id));
    }
    // (4) Annotation / sig-context miss: mint a fresh var (spec §3.3 [S109]) and
    // record it for co-reference. Rigidity is decided by the caller.
    if let Some(alloc) = ctx.mint_free_var
        && !name.as_ref().contains('/')
    {
        let id = alloc();
        var_map.insert(name.clone(), id);
        return Ok(Type::Var(id));
    }
    Err(ResolveError::TypeNotFound {
        name: cranelisp_types::TypeName::from(name.as_ref()),
        from_module: ctx.module.clone(),
        span,
    })
}

/// Resolve a named type by matching its terminal type-namespace `Binding`.
///
/// No scalar is recognised by its spelling (defect 1097,
/// `type-expr-resolver-convergence.md` §3): a bare `Int` resolves through the
/// scope like any name, to its `IntrinsicType` declaration. A `TypeDef` (sum/enum)
/// OR a single-ctor **product**'s ctor `Def` (`Constructor { type_def: Some(..)
/// }`, S79 dual facet) resolves to `Type::ADT(info.name, [])` via
/// [`type_def_view_of`]; `IntrinsicType` returns its bare `Type` variant
/// directly. An unknown name errors — the never-error `Named` fabrication arms
/// of the former HKT mirror resolvers are DELETED (§3 ruling).
fn resolve_named<C: CodeStore>(
    name: &TypeRef,
    ctx: &TypeExprCtx<C>,
    span: Span,
) -> Result<Type, TypeExprError> {
    match resolve_type_candidate(name, ctx, span) {
        Ok(Binding {
            declaration: Decl::Type(TypeRecord::Intrinsic { ty, .. }),
            ..
        }) => Ok(ty),
        Ok(entry) => match type_def_view_of(&entry) {
            Some(info) => Ok(Type::ADT(info.name.clone(), vec![])),
            None => Err(type_not_found(name, ctx, span).into()),
        },
        Err(error) => Err(error),
    }
}

/// Resolve an applied type constructor: `(Option Int)`, `(List :a)`.
///
/// Validates that the number of type arguments matches the ADT's declared
/// type-parameter count (`info.type_params.len()`).
fn resolve_applied<C: CodeStore>(
    name: &TypeRef,
    args: &[TypeExpr],
    var_map: &mut HashMap<Symbol, TypeId>,
    ctx: &TypeExprCtx<C>,
    span: Span,
) -> Result<Type, TypeExprError> {
    // HKT constructor-variable interception precedes the symbol-table
    // resolution: a con-var head is never an ordinary ADT application. Args
    // recurse through the ONE resolver so nested con-vars are intercepted too.
    let name_sym = Symbol::from(name.name.as_ref());
    match &ctx.con_vars {
        // Decl: `(f a)` where `f` is a con-var → `TyConApp(con_id, args)`.
        ConVars::Decl(con_map) if con_map.contains_key(&name_sym) => {
            let con_id = con_map[&name_sym];
            let mut resolved_args = Vec::with_capacity(args.len());
            for a in args {
                resolved_args.push(resolve_type_expr(a, var_map, ctx, span)?);
            }
            return Ok(Type::TyConApp(con_id, resolved_args));
        }
        // Impl: `(f a)` where `f` is a con-var → the target ADT `(Option a)`.
        ConVars::Impl { names, target } if names.contains(&name_sym) => {
            let target = (*target).clone();
            let mut resolved_args = Vec::with_capacity(args.len());
            for a in args {
                resolved_args.push(resolve_type_expr(a, var_map, ctx, span)?);
            }
            return Ok(Type::ADT(target, resolved_args));
        }
        _ => {}
    }
    match resolve_type_candidate(name, ctx, span) {
        // Intrinsics are zero-arity; applied form short-circuits to the bare
        // `Type` (the parser can emit `Applied` with empty args).
        Ok(Binding {
            declaration: Decl::Type(TypeRecord::Intrinsic { ty, .. }),
            ..
        }) => Ok(ty),
        // `TypeDef` (sum/enum) OR a product ctor's type facet (S79 dual facet)
        // both answer as a type via `type_def_view_of`.
        Ok(entry) => match type_def_view_of(&entry) {
            Some(info) => {
                let expected_arity = info.type_params.len();
                if args.len() != expected_arity {
                    return Err(type_not_found(name, ctx, span).into());
                }
                let mut resolved_args = Vec::with_capacity(args.len());
                for a in args {
                    resolved_args.push(resolve_type_expr(a, var_map, ctx, span)?);
                }
                Ok(Type::ADT(info.name.clone(), resolved_args))
            }
            None => Err(type_not_found(name, ctx, span).into()),
        },
        Err(error) => Err(error),
    }
}

#[cfg(test)]
mod tests;
