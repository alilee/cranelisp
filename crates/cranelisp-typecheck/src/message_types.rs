//! Types as a typecheck message prints them (`design/typecheck/traits.md`
//! §3.3.10): primitives qualified, and each variable a letter. A message shows
//! no internal variable, so it renders all its types through one call here.

use std::collections::HashMap;

use cranelisp_types::{
    PrimitiveNaming, Type, TypeId, VarNaming, collect_var_ids_ordered, free_vars,
};

use crate::unify::RigidVars;

/// The text of each of one message's types. One letter map covers them all, in
/// order of first occurrence, so a variable they share has one letter. The
/// letters are the message's own, not those the source wrote. The caller
/// passes substituted types, and only those it prints.
pub(crate) fn message_types<const N: usize>(types: [&Type; N]) -> [String; N] {
    let letters = letters(types);
    types.map(|ty| render(ty, &letters))
}

/// [`message_types`] for a message that lists any number of types.
pub(crate) fn message_type_list(types: &[Type]) -> Vec<String> {
    let letters = letters(types);
    types.iter().map(|ty| render(ty, &letters)).collect()
}

/// The text of a message that sets two types against each other: `shown`, then
/// the two `sides`. A side that is one variable nothing here may fix, held by no
/// other type of the message, is described: its letter is one the reader did not
/// write and nothing else shows.
pub(crate) fn opposed_types<const N: usize>(
    rigid: &dyn RigidVars,
    shown: [&Type; N],
    sides: [&Type; 2],
) -> ([String; N], [String; 2]) {
    let described = [(0, 1), (1, 0)].map(|(side, other)| {
        let Type::Var(var) = sides[side] else {
            return None;
        };
        let lettered = shown
            .iter()
            .chain([&sides[other]])
            .any(|ty| free_vars(ty).contains(var));
        match rigid.held(*var) {
            _ if lettered || !rigid.is_rigid(*var) => None,
            Some(name) => Some(format!("the impl's target variable `{name}`")),
            None => Some("a type chosen only by the caller".to_string()),
        }
    });
    let letters = letters(
        shown.into_iter().chain(
            sides
                .into_iter()
                .zip(&described)
                .filter_map(|(ty, text)| text.is_none().then_some(ty)),
        ),
    );
    let [first, second] = described;
    (
        shown.map(|ty| render(ty, &letters)),
        [
            first.unwrap_or_else(|| render(sides[0], &letters)),
            second.unwrap_or_else(|| render(sides[1], &letters)),
        ],
    )
}

fn render(ty: &Type, letters: &HashMap<TypeId, String>) -> String {
    cranelisp_types::render_type(ty, PrimitiveNaming::Qualified, VarNaming::Lettered(letters))
}

fn letters<'t>(types: impl IntoIterator<Item = &'t Type>) -> HashMap<TypeId, String> {
    let mut vars = Vec::new();
    for ty in types {
        collect_var_ids_ordered(ty, &mut vars);
    }
    (0..)
        .map(letter)
        .zip(vars)
        .map(|(name, var)| (var, name))
        .collect()
}

/// `a` to `z`, then `a1` to `z1`, and so on.
fn letter(index: usize) -> String {
    let letter = char::from(b'a' + (index % 26) as u8);
    match index / 26 {
        0 => letter.to_string(),
        round => format!("{letter}{round}"),
    }
}

#[cfg(test)]
pub(crate) mod tests;
