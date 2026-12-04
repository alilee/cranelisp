//! Calls to intrinsics catalog entries through their one declaration
//! (`design/backend/compile-to-module.md` §18.1–§18.2, §18.5).
//!
//! `jit::declare_intrinsics_generic` declares every catalog entry, with the
//! signature its row's register classes state, before any body is compiled.
//! An emitting site reads that declaration back by the entry's name and never
//! declares a catalog name itself: a missing declaration is a located codegen
//! error, not a fallback. Where a row's classes are not all `Word`, a second
//! declaration with another signature would be refused by Cranelift; for an
//! all-word row only this rule keeps it out.
//!
//! The poll leaf is declared by the same loop but is not a call target here:
//! its one operation is taking its address ([`PollLeaf`]).

use cranelift::prelude::*;
use cranelift_module::{FuncId, FuncOrDataId, Linkage, Module};

use cranelisp_types::{CranelispError, ErrorLocation, Span};

/// The catalog's address-only row: `sleep`'s timer poll function.
const POLL_LEAF_SYMBOL: &str = "runtime/sleep_pollfn";

/// The declared poll leaf. Its id is private to this module, and its one
/// operation is taking the leaf's address for a poll node.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PollLeaf(FuncId);

impl PollLeaf {
    /// Wrap the declaration loop's entry when it is the poll leaf.
    pub(crate) fn claim(name: &str, id: FuncId) -> Option<PollLeaf> {
        (name == POLL_LEAF_SYMBOL).then_some(PollLeaf(id))
    }

    /// The declared poll leaf, or the located codegen error for a module that
    /// lacks it.
    pub(crate) fn declared(leaf: Option<PollLeaf>, span: Span) -> Result<PollLeaf, CranelispError> {
        leaf.ok_or_else(|| codegen_error(span, format!("{POLL_LEAF_SYMBOL} not declared")))
    }

    /// The leaf's code address, as a word.
    pub(crate) fn address<M: Module + ?Sized>(
        self,
        builder: &mut FunctionBuilder,
        module: &mut M,
    ) -> Value {
        let leaf = module.declare_func_in_func(self.0, builder.func);
        builder.ins().func_addr(types::I64, leaf)
    }
}

/// The declaration of the callable intrinsic `name`.
pub(crate) fn declared<M: Module + ?Sized>(
    module: &M,
    name: &str,
    span: Span,
) -> Result<FuncId, CranelispError> {
    let Some(FuncOrDataId::Func(id)) = module.get_name(name) else {
        return Err(codegen_error(
            span,
            format!(
                "intrinsic '{name}' is not declared; the catalog declaration must precede codegen"
            ),
        ));
    };
    if module.declarations().get_function_decl(id).linkage != Linkage::Import {
        return Err(codegen_error(
            span,
            format!("'{name}' is defined in this module, not an intrinsic"),
        ));
    }
    if PollLeaf::claim(name, id).is_some() {
        return Err(codegen_error(
            span,
            format!("intrinsic '{name}' is not a call target"),
        ));
    }
    Ok(id)
}

/// Call the intrinsic `name` with language `words`, each converted to its
/// parameter's declared class: a `Float` parameter takes the word's bits as
/// an `f64`, and a `Bool` parameter takes the word compared against zero, so
/// the entry never receives a truth value other than 0 or 1. Returns the
/// result as declared, if any: a `Bool` result is an `I8`.
pub(crate) fn emit_intrinsic_call<M: Module + ?Sized>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    name: &str,
    words: &[Value],
    span: Span,
) -> Result<Option<Value>, CranelispError> {
    let id = declared(module, name, span)?;
    let params: Vec<Type> = module
        .declarations()
        .get_function_decl(id)
        .signature
        .params
        .iter()
        .map(|param| param.value_type)
        .collect();
    if params.len() != words.len() {
        return Err(codegen_error(
            span,
            format!(
                "intrinsic '{name}' takes {} arguments, given {}",
                params.len(),
                words.len()
            ),
        ));
    }
    let args: Vec<Value> = words
        .iter()
        .zip(params)
        .map(|(&word, param)| match param {
            types::F64 => builder.ins().bitcast(types::F64, MemFlags::new(), word),
            types::I8 => builder.ins().icmp_imm(IntCC::NotEqual, word, 0),
            _ => word,
        })
        .collect();
    let callee = module.declare_func_in_func(id, builder.func);
    let call = builder.ins().call(callee, &args);
    Ok(builder.inst_results(call).first().copied())
}

/// As [`emit_intrinsic_call`], for an entry that returns a result.
pub(crate) fn emit_intrinsic_value<M: Module + ?Sized>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    name: &str,
    words: &[Value],
    span: Span,
) -> Result<Value, CranelispError> {
    emit_intrinsic_call(builder, module, name, words, span)?
        .ok_or_else(|| codegen_error(span, format!("intrinsic '{name}' returns no result")))
}

fn codegen_error(span: Span, message: String) -> CranelispError {
    CranelispError::CodegenError {
        message,
        location: ErrorLocation::from_span(span),
    }
}

#[cfg(test)]
mod tests;
