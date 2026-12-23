//! Row MH-1's binary half after stamping
//! (`design/int/expansion-qualification-scope.md` §5.2, §5.4): each macro
//! invocation's expansion id, and the fixed-point pass that returns to
//! `Enclosing` the template symbols a binding or declaration of the expanded
//! code itself binds. The pass resolves nothing; it shares the expander's
//! binder model (`is_binding_form`'s forms, `param_binders`,
//! `pattern_binder_symbols`, the quote shield). The ids also make the string
//! each invocation's generated names end in (§6.1).

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};

use cranelisp_types::{FQSymbol, ModuleFullPath, QuoteHead, ReferenceScope, Sexp, Span};

use crate::marshal;

/// One invocation of a macro (§5.2).
pub(crate) type ExpansionId = u64;

/// Ids are unique in the process, so ids taken by different walks never meet.
static NEXT_EXPANSION: AtomicU64 = AtomicU64::new(1);

/// The ids of one written form's walk: the expansion of each template symbol,
/// by its span, and what the identity of its next invocation is made from
/// (§6.1). Synthetic spans are fresh per read-back, so a span names one
/// symbol. Never persisted: the pass consumes the spans before a form is kept.
#[derive(Debug, Clone)]
pub(crate) struct ExpansionIds {
    spans: HashMap<Span, ExpansionId>,
    /// The module the written form is in.
    module: ModuleFullPath,
    /// The written form the ids belong to.
    form: Sexp,
    /// The first 12 hex digits of the form's hash, made at its first
    /// invocation.
    digits: Option<String>,
    /// The number of invocations made so far, of any macro.
    invocations: usize,
}

impl ExpansionIds {
    /// The ids of `form`, written in `module`.
    pub(crate) fn new(module: &ModuleFullPath, form: &Sexp) -> Self {
        ExpansionIds {
            spans: HashMap::new(),
            module: module.clone(),
            form: form.clone(),
            digits: None,
            invocations: 0,
        }
    }

    /// The identity of the form's next invocation, of `fq` at `call_span`:
    /// `<digits>_<k>`, `k` counting the form's invocations. It meets the
    /// contract of [`cranelisp_frontend::synthesize_macro_clause_defn`].
    ///
    /// The digits are of the module's path and the form's text. A form that is
    /// itself the call, as its first invocation tells by its span, has the
    /// call's text: the canonical macro and its arguments (spec §9.6.1).
    pub(crate) fn next_identity(&mut self, fq: &FQSymbol, call_span: Span) -> String {
        let digits = self.digits.get_or_insert_with(|| {
            let text = if call_span == self.form.span() {
                crate::session_v4::MacroCall::of(fq.clone(), &self.form).text()
            } else {
                self.form.format_flat()
            };
            let source = format!("{}\0{text}", self.module);
            cranelisp_backend::cache::manifest::hash_source(&source)[..12].to_string()
        });
        let identity = format!("{digits}_{}", self.invocations);
        self.invocations += 1;
        identity
    }

    /// Number one invocation's output: an argument's own symbol keeps its
    /// argument's expansion, if it has one, and every other `Module` symbol
    /// takes this invocation's new id.
    pub(crate) fn record(&mut self, expansion: &marshal::Expansion) {
        let id = NEXT_EXPANSION.fetch_add(1, Ordering::Relaxed);
        visit_symbols(&expansion.sexp, &mut |span, scope| {
            if matches!(scope, ReferenceScope::Enclosing) {
                return;
            }
            let inherited = match expansion.caller_text.get(&span) {
                Some(argument) => self.spans.get(argument).copied(),
                None => Some(id),
            };
            if let Some(inherited) = inherited {
                self.spans.insert(span, inherited);
            }
        });
    }

    /// The invocations made so far, kept before a step that may yield.
    pub(crate) fn invocations(&self) -> usize {
        self.invocations
    }

    /// Put back the count of a step that yielded, so its walk again gives
    /// the same identities.
    pub(crate) fn restore_invocations(&mut self, invocations: usize) {
        self.invocations = invocations;
    }

    fn of(&self, span: Span) -> Option<ExpansionId> {
        self.spans.get(&span).copied()
    }
}

/// Ids for a test's walk: an empty written form in `user`.
#[cfg(test)]
impl Default for ExpansionIds {
    fn default() -> Self {
        ExpansionIds::new(
            &ModuleFullPath::from("user"),
            &Sexp::List(Vec::new(), Span::SYNTHETIC),
        )
    }
}

fn visit_symbols(sexp: &Sexp, visit: &mut dyn FnMut(Span, &ReferenceScope)) {
    match sexp {
        Sexp::Symbol(_, span, scope) => visit(*span, scope),
        Sexp::List(children, _) | Sexp::Bracket(children, _) => {
            for child in children {
                visit_symbols(child, visit);
            }
        }
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => {
            visit_symbols(annotation, visit);
            visit_symbols(subject, visit);
        }
        _ => {}
    }
}

/// The names a group of forms declares at their top level, each with the
/// first form that declares it (§5.4 rule 2): a `defn`, `defn-`, `defmacro`
/// or `defmacro-` name, a `deftype` with its constructors and fields, a
/// `deftrait` with its methods. Whichever of the group's macros, or its
/// caller, spelled the name.
pub(crate) fn declarations(forms: &[Sexp]) -> HashMap<String, usize> {
    let mut declared = HashMap::new();
    for (index, form) in forms.iter().enumerate() {
        let Sexp::List(children, _) = form else {
            continue;
        };
        for path in declaration_slots(children) {
            if let Some(Sexp::Symbol(name, _, _)) = super::node_at(children, &path) {
                declared.entry(name.clone()).or_insert(index);
            }
        }
    }
    declared
}

/// The declaration slots of a top-level form's children, by path: the
/// symbols a declaration introduces, which the frontend reads as no
/// reference (§5.11, *Binders and declaration slots*).
fn declaration_slots(children: &[Sexp]) -> Vec<super::Path> {
    let mut slots = Vec::new();
    let Some(Sexp::Symbol(head, _, _)) = children.first() else {
        return slots;
    };
    match head.as_str() {
        "defn" | "defn-" | "defmacro" | "defmacro-" => slots.push(vec![1]),
        "deftype" | "deftype-" => {
            for (at, child) in children.iter().enumerate().skip(1) {
                match child {
                    // The type's head, or a constructor with its fields.
                    Sexp::List(items, _) => {
                        slots.push(vec![at, 0]);
                        for (item_at, item) in items.iter().enumerate().skip(1) {
                            field_slots(item, vec![at, item_at], &mut slots);
                        }
                    }
                    // A record's fields.
                    Sexp::Bracket(..) => field_slots(child, vec![at], &mut slots),
                    _ => slots.push(vec![at]),
                }
            }
        }
        "deftrait" | "deftrait-" => {
            for (at, child) in children.iter().enumerate().skip(1) {
                match child {
                    Sexp::List(..) => slots.push(vec![at, 0]),
                    _ => slots.push(vec![at]),
                }
            }
        }
        _ => {}
    }
    slots
}

fn field_slots(sexp: &Sexp, at: super::Path, slots: &mut Vec<super::Path>) {
    if let Sexp::Bracket(items, _) = sexp {
        for (item_at, item) in items.iter().enumerate() {
            let mut path = at.clone();
            path.push(item_at);
            let mut node = item;
            while let Sexp::Annotated { subject, .. } = node {
                path.push(1);
                node = subject;
            }
            if !super::is_annotation_symbol(node) {
                slots.push(path);
            }
        }
    }
}

/// The subject under every annotation layer.
pub(crate) fn innermost(sexp: &Sexp) -> &Sexp {
    match sexp {
        Sexp::Annotated { subject, .. } => innermost(subject),
        other => other,
    }
}

/// §5.4 over one group's fully expanded forms: the names any of them
/// declares, and `checkpointed`, the macros the group published as it went,
/// return to `Enclosing` in every one.
pub(crate) fn pass_group(forms: &mut [Sexp], ids: &ExpansionIds, checkpointed: &HashSet<String>) {
    let mut declared: HashSet<String> = declarations(forms).into_keys().collect();
    declared.extend(checkpointed.iter().cloned());
    for form in forms {
        pass_form(form, ids, &declared);
    }
}

/// §5.4 over one expansion walked whole, as `/expand` and a type query
/// walk it: the form, or each member of a `begin` it is, is one group.
pub(crate) fn pass_expansion(form: &mut Sexp, ids: &ExpansionIds) {
    let members: Vec<Sexp> = match &*form {
        Sexp::List(items, _) if cranelisp_frontend::is_begin(form) => items[1..].to_vec(),
        other => vec![other.clone()],
    };
    let declared: HashSet<String> = declarations(&members).into_keys().collect();
    pass_form(form, ids, &declared);
}

/// §5.4 over one form, with `declared` the names its group declares (empty
/// for a written form, which has no group).
pub(crate) fn pass_form(form: &mut Sexp, ids: &ExpansionIds, declared: &HashSet<String>) {
    Pass { ids, declared }.node(form, &Scope::new());
}

/// The names bound at a position, each with the expansion of its binder
/// (`None` for a binder no template wrote): the one lexical scope the
/// expander's walk and this pass keep.
pub(crate) type Scope = HashMap<String, Option<ExpansionId>>;

/// Bind `binder`'s name in `scope` with the expansion the id map records for
/// it, whatever its current scope (§5.4: a binder's identity survives until
/// the fixed point).
pub(crate) fn bind(scope: &mut Scope, binder: &Sexp, ids: &ExpansionIds) {
    if let Sexp::Symbol(name, span, _) = binder {
        scope.insert(super::bound_name(name).to_string(), ids.of(*span));
    }
}

/// Whether a binder in `scope` shields a head from recognition (§5.3): a
/// template's head only by a binder of its own expansion, a caller's head by
/// any binder of its spelling.
pub(crate) fn shields(
    scope: &Scope,
    (name, symbol_scope, span): (&str, &ReferenceScope, Span),
    ids: &ExpansionIds,
) -> bool {
    match symbol_scope {
        ReferenceScope::Enclosing => scope.contains_key(name),
        ReferenceScope::Module(_) => {
            let own = ids.of(span);
            own.is_some() && scope.get(name) == Some(&own)
        }
    }
}

/// Return to `Enclosing` each `Module` symbol of `form`, outside quoted data,
/// whose name is one of `checkpointed`: a head naming a macro the group has
/// published reads where the group declared it (§5.4 rule 2, §5.10). The one
/// fact the walk needs before an emitted form expands; the rest of the pass
/// waits for the fixed point.
pub(crate) fn return_checkpointed(form: &mut Sexp, checkpointed: &HashSet<String>) {
    if checkpointed.is_empty() {
        return;
    }
    let declared = |sexp: &mut Sexp| {
        if let Sexp::Symbol(name, _, scope @ ReferenceScope::Module(_)) = sexp
            && checkpointed.contains(name.as_str())
        {
            *scope = ReferenceScope::Enclosing;
        }
    };
    visit_references_mut(form, 0, &mut { declared });
}

/// Visit each symbol outside quoted data: under `quote`, and under
/// `quasiquote` except a live unquote's body, no symbol is a reference (§2.4).
fn visit_references_mut(sexp: &mut Sexp, quasi: usize, visit: &mut dyn FnMut(&mut Sexp)) {
    match sexp {
        Sexp::Symbol(..) if quasi == 0 => visit(sexp),
        Sexp::List(children, _) => match cranelisp_types::quote_head(children) {
            Some(QuoteHead::Quote) => {}
            Some(QuoteHead::Quasiquote) => visit_references_mut(&mut children[1], quasi + 1, visit),
            Some(QuoteHead::Unquote | QuoteHead::UnquoteSplicing) => {
                visit_references_mut(&mut children[1], quasi.saturating_sub(1), visit)
            }
            None => children
                .iter_mut()
                .for_each(|child| visit_references_mut(child, quasi, visit)),
        },
        Sexp::Bracket(children, _) => children
            .iter_mut()
            .for_each(|child| visit_references_mut(child, quasi, visit)),
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => {
            visit_references_mut(annotation, quasi, visit);
            visit_references_mut(subject, quasi, visit);
        }
        _ => {}
    }
}

/// The walk of §5.4 with the shared binder enumeration
/// ([`super::binding_steps`]) and the quote shield. A binder slot itself is
/// returned to `Enclosing` too: the frontend reads no scope there, and a
/// display then shows it as written.
struct Pass<'a> {
    ids: &'a ExpansionIds,
    declared: &'a HashSet<String>,
}

impl Pass<'_> {
    fn node(&self, sexp: &mut Sexp, scope: &Scope) {
        match sexp {
            Sexp::Symbol(..) => self.symbol(sexp, scope),
            Sexp::List(children, _) if !children.is_empty() => self.list(children, scope),
            Sexp::Bracket(children, _) => self.children(children, scope),
            Sexp::Annotated {
                annotation,
                subject,
                ..
            } => {
                self.node(annotation, scope);
                self.node(subject, scope);
            }
            _ => {}
        }
    }

    fn symbol(&self, sexp: &mut Sexp, scope: &Scope) {
        let Sexp::Symbol(name, span, symbol_scope) = sexp else {
            return;
        };
        if matches!(symbol_scope, ReferenceScope::Enclosing) {
            return;
        }
        // Rule 1: bound by a binder of its own expansion.
        let own = self.ids.of(*span);
        let bound_here = own.is_some() && scope.get(name.as_str()) == Some(&own);
        // Rule 2: declared by its group.
        if bound_here || self.declared.contains(name.as_str()) {
            *symbol_scope = ReferenceScope::Enclosing;
        }
    }

    fn list(&self, children: &mut [Sexp], scope: &Scope) {
        match cranelisp_types::quote_head(children) {
            Some(QuoteHead::Quote) => return,
            Some(QuoteHead::Quasiquote) => return self.quasiquoted(&mut children[1], scope, 0),
            Some(QuoteHead::Unquote | QuoteHead::UnquoteSplicing) | None => {}
        }
        match super::binding_steps(children) {
            Some(steps) => self.steps(children, &steps, &mut scope.clone()),
            None => self.children(children, scope),
        }
        for path in declaration_slots(children) {
            if let Some(Sexp::Symbol(_, _, slot_scope)) = super::node_at_mut(children, &path) {
                *slot_scope = ReferenceScope::Enclosing;
            }
        }
    }

    fn steps(&self, children: &mut [Sexp], steps: &[super::ScopeStep], scope: &mut Scope) {
        for step in steps {
            match step {
                super::ScopeStep::Read(path) => {
                    if let Some(node) = super::node_at_mut(children, path) {
                        self.node(node, scope);
                    }
                }
                super::ScopeStep::Bind(path) => {
                    if let Some(binder) = super::node_at_mut(children, path) {
                        bind(scope, binder, self.ids);
                        if let Sexp::Symbol(_, _, binder_scope) = binder {
                            *binder_scope = ReferenceScope::Enclosing;
                        }
                    }
                }
                super::ScopeStep::Within(inner) => self.steps(children, inner, &mut scope.clone()),
            }
        }
    }

    /// Only the body of a live unquote is an expression (§2.4).
    fn quasiquoted(&self, sexp: &mut Sexp, scope: &Scope, depth: usize) {
        if let Sexp::Annotated {
            annotation,
            subject,
            ..
        } = sexp
        {
            self.quasiquoted(annotation, scope, depth);
            return self.quasiquoted(subject, scope, depth);
        }
        let is_list = matches!(sexp, Sexp::List(..));
        let children = match sexp {
            Sexp::List(children, _) | Sexp::Bracket(children, _) => children,
            _ => return,
        };
        if is_list {
            match cranelisp_types::quote_head(children) {
                Some(QuoteHead::Unquote | QuoteHead::UnquoteSplicing) => {
                    return if depth == 0 {
                        self.node(&mut children[1], scope)
                    } else {
                        self.quasiquoted(&mut children[1], scope, depth - 1)
                    };
                }
                Some(QuoteHead::Quasiquote) => {
                    return self.quasiquoted(&mut children[1], scope, depth + 1);
                }
                Some(QuoteHead::Quote) | None => {}
            }
        }
        for child in children {
            self.quasiquoted(child, scope, depth);
        }
    }

    fn children(&self, children: &mut [Sexp], scope: &Scope) {
        for child in children {
            self.node(child, scope);
        }
    }
}

#[cfg(test)]
mod tests;
