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

use std::collections::HashMap;

use cranelisp_types::{Expr, FQSymbol, ModuleFullPath, Pattern, Span, Symbol, TopLevel};

use super::for_each_child_expr;

/// What the order needs of one staged `impl` form beyond its syntax
/// (`design/typecheck/typecheck.md` §5.4, "Implementations are nodes of the
/// order"). `ordinal` is its position among the cluster's `impl` forms in
/// form order, the occurrence's identity. `trait_methods` are its trait's
/// methods by canonical identity; a body whose spelling resolves to one has
/// an edge to it. `inherited` are the default bodies it inherits, with their
/// parameter names, spelled in the trait's `home`.
#[derive(Clone, Debug)]
pub(crate) struct ImplOrderNode {
    pub(crate) ordinal: usize,
    pub(crate) trait_methods: Vec<FQSymbol>,
    pub(crate) inherited: Vec<(Vec<Symbol>, Expr)>,
    pub(crate) home: ModuleFullPath,
}

/// The trait methods a free spelling names in a module's scope, by canonical
/// identity: the checker's own resolution, so a renamed import or
/// re-export reaches the method it names (Principle 24).
pub(crate) type MethodsNamed<'r> = dyn Fn(&Symbol, &ModuleFullPath) -> Vec<FQSymbol> + 'r;

/// The binding groups of `forms` in body-check order, each a list of form
/// indices. Forms that are neither definitions nor implementations come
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
/// Inside a group, implementations come first in form order, then
/// definitions in form order. A group of more than one definition is one
/// recursive binding group (spec §3.5.2): its members' schemes are written
/// back only after every member has been checked.
pub(crate) fn body_check_groups(
    forms: &[TopLevel],
    module: &ModuleFullPath,
    impls: &[ImplOrderNode],
    methods_named: &MethodsNamed<'_>,
) -> Vec<Vec<usize>> {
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
    for (node, &index) in nodes.iter().enumerate() {
        match &forms[index] {
            TopLevel::Defn(defn) => {
                definition_of.insert(defn.name.as_ref(), node);
            }
            TopLevel::TraitImpl(_) => {
                for method in impl_node_of
                    .get(&index)
                    .iter()
                    .flat_map(|n| &n.trait_methods)
                {
                    implementations_of.entry(method).or_default().push(node);
                }
            }
            _ => {}
        }
    }
    let qualifier = format!("{module}/");
    let successors: Vec<Vec<usize>> = nodes
        .iter()
        .map(|&index| {
            // (free names, the module they are spelled in)
            let mut scopes: Vec<(Vec<Symbol>, &ModuleFullPath)> = Vec::new();
            let free_in = |params: &[Symbol], body: &Expr| -> Vec<Symbol> {
                free_references(params, body)
                    .into_iter()
                    .filter_map(|reference| match reference {
                        Reference::Value(name, _) => Some(name),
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
                    }
                }
                _ => unreachable!("nodes hold definitions and implementations only"),
            }
            let mut out: Vec<usize> = Vec::new();
            for (names, scope) in &scopes {
                for name in names {
                    // A cluster definition is spelled in the cluster's module.
                    if *scope == module {
                        let bare = name
                            .as_ref()
                            .strip_prefix(&qualifier)
                            .unwrap_or(name.as_ref());
                        out.extend(definition_of.get(bare).copied());
                    }
                    for method in methods_named(name, scope) {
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
            out
        })
        .collect();

    let mut groups: Vec<Vec<usize>> = (0..forms.len())
        .filter(|&index| !matches!(forms[index], TopLevel::Defn(_) | TopLevel::TraitImpl(_)))
        .map(|index| vec![index])
        .collect();
    for component in strongly_connected_components(&successors) {
        let mut group: Vec<usize> = component.into_iter().map(|node| nodes[node]).collect();
        group.sort_by_key(|&index| (matches!(forms[index], TopLevel::Defn(_)), index));
        groups.push(group);
    }
    groups
}

/// A module-scope reference a body spells, with the span of its spelling.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Reference {
    /// A free variable reference.
    Value(Symbol, Span),
    /// The constructor a pattern names: a reference, never a binder (spec
    /// §6.2.1). Its span is the name's own: a bare nullary pattern is the
    /// name; a parenthesised one, which the parser builds only with at least
    /// one binder, starts with it after the `(`.
    Constructor(Symbol, Span),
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
        Expr::Var { name, span, .. } => {
            if !bound.contains(name) {
                out.push(Reference::Value(name.clone(), *span));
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
