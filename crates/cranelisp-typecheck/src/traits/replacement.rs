//! An implementation entered again keeps every method's type (REPL §18.7;
//! `design/typecheck/traits.md` §3.5). A caller compiled against the live
//! method reads its result by that type, so no caller is consulted.

use cranelisp_types::{
    CranelispError, ErrorLocation, Life, Scheme, Symbol, TraitDeclInfo, Type, TypeId,
    collect_var_ids_ordered,
};

use super::impl_check::{ReplacedMethod, SettledImpl, impl_conformance_error};
use super::registry::Renaming;
use crate::checker::{CheckState, TypeCheckEnv};

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// The settled methods the writer's table holds under `keys`, the keys of
    /// `decl`'s methods in declaration order: those of the implementation of
    /// the same pair that the one being checked replaces.
    pub(super) fn settled_methods(
        &self,
        state: &CheckState,
        decl: &TraitDeclInfo,
        keys: &[Symbol],
    ) -> Vec<ReplacedMethod> {
        let table = self.current_symbol_table(state);
        let table = table.view();
        decl.methods
            .iter()
            .zip(keys)
            .filter_map(|(sig, key)| {
                let arm = &table.lookup(key)?.callable()?.arm;
                (!matches!(arm.life, Life::Declared { .. })).then(|| ReplacedMethod {
                    method: sig.name.clone(),
                    key: key.clone(),
                    scheme: arm.scheme.clone(),
                })
            })
            .collect()
    }

    /// Refuse the cluster when a method it implements again has another type:
    /// its whole scheme, bounds included, must equal the replaced one's up to
    /// one renaming of variables. The first that differs, in the trait's
    /// order, is reported.
    /// [`Self::settled_methods`], read from `module`'s live table.
    pub(super) fn written_methods_in(
        &self,
        module: &cranelisp_types::ModuleFullPath,
        decl: &TraitDeclInfo,
        keys: &[Symbol],
    ) -> Vec<ReplacedMethod> {
        let Some(table) = self.modules.get(module) else {
            return Vec::new();
        };
        decl.methods
            .iter()
            .zip(keys)
            .filter_map(|(sig, key)| {
                let arm = &table.get(key.as_ref())?.callable()?.arm;
                (!matches!(arm.life, Life::Declared { .. })).then(|| ReplacedMethod {
                    method: sig.name.clone(),
                    key: key.clone(),
                    scheme: arm.scheme.clone(),
                })
            })
            .collect()
    }

    pub(crate) fn check_replaced_method_types(
        &self,
        state: &CheckState,
        settled: &[SettledImpl],
    ) -> Result<(), CranelispError> {
        for impl_ in settled {
            for replaced in &impl_.replaced {
                let scheme = {
                    let table = self.current_symbol_table(state);
                    let table = table.view();
                    table
                        .lookup(&replaced.key)
                        .and_then(|binding| binding.callable())
                        .map(|callable| callable.arm.scheme.clone())
                };
                let Some(scheme) = scheme else { continue };
                if Renaming::default().schemes(&replaced.scheme, &scheme) {
                    continue;
                }
                let method = &replaced.method;
                let written = impl_.written.iter().find(|(name, _)| name == method);
                let bounded =
                    !scheme.constraints.is_empty() || !replaced.scheme.constraints.is_empty();
                // A trial's copy: the reason its implementation could not
                // inherit it (traits §3.10).
                if state.inheritance_trial.is_some() {
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "its type would be {}, and it has {}",
                            shown(&scheme, bounded),
                            shown(&replaced.scheme, bounded),
                        ),
                        location: ErrorLocation::from_span(impl_.span),
                    });
                }
                let remedy = match written {
                    Some(_) => "Keep that type".to_string(),
                    None => format!("Write `{method}` in this `impl` with that type"),
                };
                return Err(impl_conformance_error(
                    CranelispError::TypeError {
                        message: format!(
                            "its type is {}, but the implementation this one replaces has {}. \
                             {remedy}, use a new trait and method name, or edit the \
                             implementation and its callers in the source file",
                            shown(&scheme, bounded),
                            shown(&replaced.scheme, bounded),
                        ),
                        location: ErrorLocation::from_span(
                            written.map_or(impl_.span, |(_, span)| *span),
                        ),
                    },
                    &impl_.trait_name.name,
                    method,
                    &impl_.impl_type,
                ));
            }
        }
        Ok(())
    }
}

/// A scheme as a message shows it: its type and, when `bounded`, its bounds,
/// with one letter for each variable throughout.
fn shown(scheme: &Scheme, bounded: bool) -> String {
    let mut order: Vec<TypeId> = Vec::new();
    collect_var_ids_ordered(&scheme.ty, &mut order);
    let mut subjects: Vec<&TypeId> = scheme.constraints.keys().collect();
    subjects.sort_by_key(|var| (order.iter().position(|seen| seen == *var), **var));
    let bounds: Vec<(TypeId, &cranelisp_types::TraitBound)> = subjects
        .into_iter()
        .flat_map(|var| scheme.constraints[var].iter().map(|bound| (*var, bound)))
        .collect();

    let mut types = vec![scheme.ty.clone()];
    for (var, bound) in &bounds {
        types.push(Type::Var(*var));
        types.extend(bound.binding.clone());
    }
    let mut texts = crate::message_types::message_type_list(&types).into_iter();
    let ty = format!("`{}`", texts.next().unwrap_or_default());
    if !bounded {
        return ty;
    }
    if bounds.is_empty() {
        return format!("{ty} with no bounds");
    }
    let bounds: Vec<String> = bounds
        .into_iter()
        .map(|(_, bound)| {
            let subject = texts.next().unwrap_or_default();
            let name = &bound.trait_name;
            match &bound.binding {
                Some(_) => format!(
                    "`{subject}` bounded by `({name} {})`",
                    texts.next().unwrap_or_default()
                ),
                None => format!("`{subject}` bounded by `{name}`"),
            }
        })
        .collect();
    format!("{ty} with {}", bounds.join(" and "))
}

#[cfg(test)]
mod tests;
