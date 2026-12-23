//! The order in which Pass 2 checks a cluster's bodies (spec §3.5.2,
//! `design/typecheck/monomorphisation.md` §5.1, condition 54).
//!
//! Definitions and implementations are checked in dependency order,
//! whatever their textual order: each strongly connected component of the
//! cluster's reference graph is checked after every component it refers to,
//! its implementations first and then its definitions, each in form order
//! (`design/typecheck/typecheck.md` §5.4). A component is one binding
//! group: its members are generalised together once every member is checked,
//! so recursion inside a group stays monomorphic (§3.10). The graph is
//! syntactic: an edge is a free variable reference spelling a cluster
//! definition's name. A name bound by a parameter, `let`, lambda or match arm
//! is a local in its scope and adds no edge: a false edge would merge two
//! groups, and the grouping decides generalisation.
//!
//! A second kind of edge only orders (§5.4, "A contested name waits for an
//! implementation, and joins no group"): a contested name is settled at the end
//! of its body, and an implementation of the cluster may be what decides it.

use std::collections::{HashMap, HashSet};

use cranelisp_types::{
    Expr, FQSymbol, FQTraitName, ModuleFullPath, Pattern, ReferenceScope, Span, Symbol, TopLevel,
};

use super::for_each_child_expr;

/// What the order needs of one staged `impl` form beyond its syntax
/// (`design/typecheck/typecheck.md` §5.4, "Implementations are nodes of the
/// order"). `ordinal` is its position among the cluster's `impl` forms in
/// form order, the occurrence's identity. `trait_methods` are its trait's
/// methods by canonical identity; a body whose spelling resolves to one has
/// an edge to it. `target_bounds` are the traits that bound its target's
/// variables. `inherited` are the default bodies it inherits, with their
/// parameter names, spelled in the trait's `home`.
#[derive(Clone, Debug)]
pub(crate) struct ImplOrderNode {
    pub(crate) ordinal: usize,
    pub(crate) trait_name: FQTraitName,
    pub(crate) target_bounds: Vec<FQTraitName>,
    pub(crate) trait_methods: Vec<FQSymbol>,
    pub(crate) inherited: Vec<(Vec<Symbol>, Expr)>,
    pub(crate) home: ModuleFullPath,
}

/// The trait methods a free spelling names in a module's scope, by canonical
/// identity: the checker's own resolution, so a renamed import or
/// re-export reaches the method it names (Principle 24).
pub(crate) type MethodsNamed<'r> =
    dyn Fn(&Symbol, &ReferenceScope, &ModuleFullPath) -> Vec<FQSymbol> + 'r;

/// The member of the cluster's module a free spelling names, read from the
/// module it is spelled in (or its own module, for a scoped reference): the
/// checker's own-member reading (typecheck §5.5), which walks the qualifier.
pub(crate) type OwnMember<'r> =
    dyn Fn(&Symbol, &ReferenceScope, &ModuleFullPath) -> Option<Symbol> + 'r;

/// The traits that bound a candidate of a free spelling, when the spelling has
/// several value candidates: what its choice reads of an implementation.
pub(crate) type ContestedBounds<'r> =
    dyn Fn(&Symbol, &ReferenceScope, &ModuleFullPath) -> Vec<FQTraitName> + 'r;

/// What the order asks the checker of a free spelling.
pub(crate) struct Spellings<'r> {
    pub(crate) methods_named: &'r MethodsNamed<'r>,
    pub(crate) own_member: &'r OwnMember<'r>,
    pub(crate) contested_bounds: &'r ContestedBounds<'r>,
}

/// One binding group, in the order its members are checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BodyGroup {
    /// The members' form indices.
    pub(crate) forms: Vec<usize>,
    /// The ordinals of the implementations the order puts before the group
    /// because it needs them. One that stands before it by chance is not here:
    /// a verdict that read it would depend on the order of the forms.
    pub(crate) implementations_before: Vec<usize>,
}

/// The body-check order of a cluster: its groups and each implementation's
/// helpers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BodyOrder {
    pub(crate) groups: Vec<BodyGroup>,
    /// By implementation ordinal, the form indices of the definitions its
    /// bodies reach through definitions alone (traits §7.0.11 rule 8, point
    /// 4): a family is one definition, and a trait method's edge is not
    /// followed.
    pub(crate) helpers: HashMap<usize, Vec<usize>>,
}

/// The binding groups of `forms` in body-check order. Forms that are neither definitions nor implementations come
/// first, one per group: Pass 2 does nothing for them. Definitions and
/// `impl` forms are the nodes of the reference graph
/// (`design/typecheck/typecheck.md` §5.4):
///
/// - a definition's edges are its bodies' free references to cluster
///   definitions and to trait methods;
/// - an implementation's edges are the same references from its written
///   method bodies and from the default bodies it inherits (`impls`, the
///   nth matched to the nth `impl` form), the latter resolved in the trait's
///   home, where they are spelled;
/// - a free spelling that resolves to a trait method is an edge to every
///   cluster implementation of that method's trait: dispatch cannot be
///   resolved syntactically, and a caller's result can come from the
///   selected implementation's checked scheme.
///
/// A waiting edge orders, and never groups: it runs from a contested name to
/// each cluster implementation of a trait that bounds a candidate, and from an
/// implementation to those of a trait that bounds its target. One that would
/// close a cycle is dropped, so the groups are those of the reference edges
/// alone, and which are dropped does not depend on the order of the forms.
///
/// Inside a group, implementations come first in form order, then
/// definitions in form order. A group of more than one definition is one
/// recursive binding group (spec §3.5.2): its members' schemes are written
/// back only after every member has been checked.
pub(crate) fn body_check_groups(
    forms: &[TopLevel],
    module: &ModuleFullPath,
    impls: &[ImplOrderNode],
    spellings: &Spellings<'_>,
) -> BodyOrder {
    let nodes: Vec<usize> = (0..forms.len())
        .filter(|&index| matches!(forms[index], TopLevel::Defn(_) | TopLevel::TraitImpl(_)))
        .collect();
    // The nth `impl` form is the occurrence with ordinal n.
    let mut impl_node_of: HashMap<usize, &ImplOrderNode> = HashMap::new();
    for (ordinal, index) in (0..forms.len())
        .filter(|&index| matches!(forms[index], TopLevel::TraitImpl(_)))
        .enumerate()
    {
        if let Some(node) = impls.iter().find(|node| node.ordinal == ordinal) {
            impl_node_of.insert(index, node);
        }
    }
    let mut definition_of: HashMap<&str, usize> = HashMap::new();
    let mut implementations_of: HashMap<&FQSymbol, Vec<usize>> = HashMap::new();
    let mut implementing: HashMap<&FQTraitName, Vec<usize>> = HashMap::new();
    for (node, &index) in nodes.iter().enumerate() {
        match &forms[index] {
            TopLevel::Defn(defn) => {
                definition_of.insert(defn.name.as_ref(), node);
            }
            TopLevel::TraitImpl(_) => {
                if let Some(implementation) = impl_node_of.get(&index) {
                    for method in &implementation.trait_methods {
                        implementations_of.entry(method).or_default().push(node);
                    }
                    implementing
                        .entry(&implementation.trait_name)
                        .or_default()
                        .push(node);
                }
            }
            _ => {}
        }
    }
    // Each node's reference edges and its waiting edges.
    let (references, waits): (Vec<Vec<usize>>, Vec<Vec<usize>>) = nodes
        .iter()
        .map(|&index| {
            let mut bounds: Vec<FQTraitName> = Vec::new();
            // (free names, the module they are spelled in)
            let mut scopes: Vec<(Vec<(Symbol, ReferenceScope)>, &ModuleFullPath)> = Vec::new();
            let free_in = |params: &[Symbol], body: &Expr| -> Vec<(Symbol, ReferenceScope)> {
                free_references(params, body)
                    .into_iter()
                    .filter_map(|reference| match reference {
                        Reference::Value(name, scope, _) => Some((name, scope)),
                        Reference::Constructor(..) => None,
                    })
                    .collect()
            };
            match &forms[index] {
                TopLevel::Defn(defn) => {
                    for variant in &defn.variants {
                        let params: Vec<Symbol> = variant
                            .params
                            .iter()
                            .map(|(name, _)| name.clone())
                            .collect();
                        scopes.push((free_in(&params, &variant.body), module));
                    }
                }
                TopLevel::TraitImpl(impl_) => {
                    for variant in impl_.methods.iter().flat_map(|method| &method.variants) {
                        let params: Vec<Symbol> = variant
                            .params
                            .iter()
                            .map(|(name, _)| name.clone())
                            .collect();
                        scopes.push((free_in(&params, &variant.body), module));
                    }
                    if let Some(node) = impl_node_of.get(&index) {
                        for (params, body) in &node.inherited {
                            scopes.push((free_in(params, body), &node.home));
                        }
                        bounds.extend(node.target_bounds.iter().cloned());
                    }
                }
                _ => unreachable!("nodes hold definitions and implementations only"),
            }
            let mut out: Vec<usize> = Vec::new();
            for (names, spelled_in) in &scopes {
                for (name, reference_scope) in names {
                    bounds.extend((spellings.contested_bounds)(
                        name,
                        reference_scope,
                        spelled_in,
                    ));
                    if let Some(member) = (spellings.own_member)(name, reference_scope, spelled_in)
                    {
                        out.extend(definition_of.get(member.as_ref()).copied());
                    }
                    for method in (spellings.methods_named)(name, reference_scope, spelled_in) {
                        out.extend(
                            implementations_of
                                .get(&method)
                                .into_iter()
                                .flatten()
                                .copied(),
                        );
                    }
                }
            }
            out.sort_unstable();
            out.dedup();
            let mut waits: Vec<usize> = bounds
                .iter()
                .filter_map(|bound| implementing.get(bound))
                .flatten()
                .copied()
                .collect();
            waits.sort_unstable();
            waits.dedup();
            (out, waits)
        })
        .unzip();
    let helpers = impl_node_of
        .iter()
        .map(|(&index, implementation)| {
            let start = nodes.binary_search(&index).expect("an impl form is a node");
            let mut seen = vec![false; nodes.len()];
            let mut reached = Vec::new();
            let mut next: Vec<usize> = references[start].clone();
            while let Some(node) = next.pop() {
                if seen[node] || !matches!(forms[nodes[node]], TopLevel::Defn(_)) {
                    continue;
                }
                seen[node] = true;
                reached.push(nodes[node]);
                next.extend(references[node].iter().copied());
            }
            reached.sort_unstable();
            (implementation.ordinal, reached)
        })
        .collect();

    let mut groups: Vec<BodyGroup> = (0..forms.len())
        .filter(|&index| !matches!(forms[index], TopLevel::Defn(_) | TopLevel::TraitImpl(_)))
        .map(|index| BodyGroup {
            forms: vec![index],
            implementations_before: Vec::new(),
        })
        .collect();
    // What each ordered node is ordered after, implementations alone.
    let mut before: Vec<HashSet<usize>> = vec![HashSet::new(); nodes.len()];
    for (component, kept) in order_and_group(&references, &waits) {
        let mut after: HashSet<usize> = HashSet::new();
        for next in kept {
            after.extend(before[next].iter().copied());
            after.extend(
                impl_node_of
                    .get(&nodes[next])
                    .map(|implementation| implementation.ordinal),
            );
        }
        let mut implementations_before: Vec<usize> = after.iter().copied().collect();
        implementations_before.sort_unstable();
        for &node in &component {
            before[node].clone_from(&after);
        }
        let mut group: Vec<usize> = component.into_iter().map(|node| nodes[node]).collect();
        group.sort_by_key(|&index| (matches!(forms[index], TopLevel::Defn(_)), index));
        groups.push(BodyGroup {
            forms: group,
            implementations_before,
        });
    }
    BodyOrder { groups, helpers }
}

/// The components of `references` alone, callees first over both kinds of edge,
/// each with the nodes outside it that it needs. A waiting edge between two
/// members of a component over both kinds would close a cycle, so it is dropped.
fn order_and_group(
    references: &[Vec<usize>],
    waits: &[Vec<usize>],
) -> Vec<(Vec<usize>, Vec<usize>)> {
    let both: Vec<Vec<usize>> = references
        .iter()
        .zip(waits)
        .map(|(references, waits)| {
            let mut both = [references.as_slice(), waits].concat();
            both.sort_unstable();
            both.dedup();
            both
        })
        .collect();
    let mut groups = Vec::new();
    for mut cycle in strongly_connected_components(&both) {
        cycle.sort_unstable();
        let inside: Vec<Vec<usize>> = cycle
            .iter()
            .map(|&node| {
                references[node]
                    .iter()
                    .filter_map(|next| cycle.binary_search(next).ok())
                    .collect()
            })
            .collect();
        for group in strongly_connected_components(&inside) {
            let group: Vec<usize> = group.into_iter().map(|place| cycle[place]).collect();
            let mut needed = Vec::new();
            for &node in &group {
                needed.extend(references[node].iter().filter(|next| !group.contains(next)));
                let waits = waits[node].iter();
                needed.extend(waits.filter(|next| cycle.binary_search(next).is_err()));
            }
            groups.push((group, needed));
        }
    }
    groups
}

/// A module-scope reference a body spells, with the span of its spelling.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Reference {
    /// A free variable reference, with where it is read.
    Value(Symbol, ReferenceScope, Span),
    /// The constructor a pattern names: a reference, never a binder (spec
    /// §6.2.1). Its span is the name's own: a bare nullary pattern is the
    /// name; a parenthesised one, which the parser builds only with at least
    /// one binder, starts with it after the `(`. With where it is read.
    Constructor(Symbol, ReferenceScope, Span),
}

/// Every module-scope reference a body with parameters `params` spells, at
/// any depth, in source order: free variables and pattern constructors. The
/// order's edges and the declaration check of default bodies
/// (`traits::default_names`) read the same binder scoping.
pub(crate) fn free_references(params: &[Symbol], body: &Expr) -> Vec<Reference> {
    let mut bound: Vec<Symbol> = params.to_vec();
    let mut out = Vec::new();
    free_names(body, &mut bound, &mut out);
    out
}

/// Every variable name the expression spells free, at any depth. `bound` is
/// the stack of names in scope; each binder pushes its names for its scope
/// only, as inference binds them (`let` and `ParBind` sequentially).
fn free_names(expr: &Expr, bound: &mut Vec<Symbol>, out: &mut Vec<Reference>) {
    let mark = bound.len();
    match expr {
        // No binder captures a reference read at a named module (spec §9.8).
        Expr::Var {
            name, span, scope, ..
        } => {
            if matches!(scope, ReferenceScope::Module(_)) || !bound.contains(name) {
                out.push(Reference::Value(name.clone(), scope.clone(), *span));
            }
        }
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => {
            for (name, value) in bindings {
                free_names(value, bound, out);
                bound.push(name.clone());
            }
            free_names(body, bound, out);
        }
        Expr::Lambda { params, body, .. } => {
            bound.extend(params.iter().map(|(name, _)| name.clone()));
            free_names(body, bound, out);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            free_names(scrutinee, bound, out);
            for arm in arms {
                let arm_mark = bound.len();
                match &arm.pattern {
                    Pattern::Constructor {
                        name,
                        bindings,
                        span,
                    } => {
                        let written = name.to_string();
                        let start = if bindings.is_empty() {
                            span.start
                        } else {
                            span.start + 1
                        };
                        out.push(Reference::Constructor(
                            Symbol::from(written.as_str()),
                            name.scope.clone(),
                            Span::new(start, start + written.len() as u32),
                        ));
                        bound.extend(bindings.iter().cloned())
                    }
                    Pattern::Var { name, .. } => bound.push(name.clone()),
                    Pattern::Wildcard { .. } => {}
                }
                free_names(&arm.body, bound, out);
                bound.truncate(arm_mark);
            }
        }
        _ => for_each_child_expr(expr, |child| free_names(child, bound, out)),
    }
    bound.truncate(mark);
}

/// The nodes of `successors` ordered callees first, the order
/// [`body_check_groups`] gives a cluster: a cycle's members, and nodes no
/// edge orders, keep their own order.
pub(crate) fn callees_first(successors: &[Vec<usize>]) -> Vec<usize> {
    strongly_connected_components(successors)
        .into_iter()
        .flat_map(|mut component| {
            component.sort_unstable();
            component
        })
        .collect()
}

/// Tarjan's algorithm, iterative. Components are emitted callees first
/// (reverse topological order); roots and successors are visited in node
/// order, so independent definitions keep their form order.
fn strongly_connected_components(successors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNVISITED: usize = usize::MAX;
    let count = successors.len();
    let mut index_of = vec![UNVISITED; count];
    let mut low = vec![0; count];
    let mut on_stack = vec![false; count];
    let mut stack = Vec::new();
    let mut components = Vec::new();
    let mut next_index = 0;
    for root in 0..count {
        if index_of[root] != UNVISITED {
            continue;
        }
        // (node, next successor position)
        let mut frames = vec![(root, 0usize)];
        index_of[root] = next_index;
        low[root] = next_index;
        next_index += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (node, ref mut position)) = frames.last_mut() {
            if let Some(&next) = successors[node].get(*position) {
                *position += 1;
                if index_of[next] == UNVISITED {
                    index_of[next] = next_index;
                    low[next] = next_index;
                    next_index += 1;
                    stack.push(next);
                    on_stack[next] = true;
                    frames.push((next, 0));
                } else if on_stack[next] {
                    low[node] = low[node].min(index_of[next]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
                low[parent] = low[parent].min(low[node]);
            }
            if low[node] == index_of[node] {
                let mut component = Vec::new();
                while let Some(member) = stack.pop() {
                    on_stack[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                components.push(component);
            }
        }
    }
    components
}

#[cfg(test)]
mod tests;
