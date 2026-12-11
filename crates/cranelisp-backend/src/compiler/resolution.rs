//! The backend's fixed symbol-naming schemes. None of them resolves a name:
//! each composes a module-level name from its inputs.
//!
//! - `got_data_symbol_name`: a module's GOT data symbol, forwarded to its
//!   types-owned home.
//! - `inner_fn_discriminator_for`: the per-instance prefix that keeps bodies
//!   synthesised at one span distinct across instances.
//! - `local_function_name` and `declare_import`: every function the backend
//!   defines is named by the first, every by-name function import goes
//!   through the second, and the two namespaces are disjoint
//!   (`design/backend/compile-to-module.md` §19.4).

use cranelift::codegen::ir::Signature;
use cranelift_module::{FuncId, Linkage, Module};
use cranelisp_types::{CranelispError, ErrorLocation, ModuleFullPath, Span, Symbol};

/// GOT data symbol name for a module. Single source of truth.
/// Used as the Cranelift data symbol name for the module's GOT table in both
/// JIT and object codegen. See session-restructure.md.
///
/// Convention: `__cranelisp_got_<escaped path>`. Each `.o` file defines all GOT data symbols it needs
/// (own module + imported modules) as `Export` with a placeholder value;
/// the linker/loader patches them at load time.
///
/// # Principle 7 — this is a DELEGATION, not a second scheme (S115 W3)
///
/// The canonical home is [`cranelisp_types::got_data_symbol_name`], relocated
/// DOWN from this module at S76 precisely so the scheme is not duplicated: the
/// backend REFERENCES the symbol (`Linkage::Import` at every cross-module
/// GOT-indirect call site) while **int DEFINES it** (`jit.rs::symbol_lookup_fn`,
/// `src/worker.rs`, `src/exe.rs` — all on the types-owned fn). A backend-local
/// copy of the scheme is therefore a definer/consumer divergence channel: change
/// one side and every cross-module call fails to link with
/// `can't resolve symbol __cranelisp_got_…`.
///
/// It is a one-line forward; the agreement is unit-fenced
/// (`resolution::tests::got_data_symbol_name_agrees_with_the_types_owned_home`).
/// The escape and its injectivity are documented at the types home.
pub(crate) fn got_data_symbol_name(module_path: &ModuleFullPath) -> String {
    cranelisp_types::got_data_symbol_name(module_path)
}

/// Pure core of `FnCompiler::inner_fn_discriminator` (FIXME 0347 defect 1).
///
/// Returns the mono-instance discriminator prefix for a span-derived inner-fn
/// name: the escaped enclosing-fn name + `"__"` when an enclosing name is
/// present, else the empty string (`reduce$Int+Vec` → `reduce_24Int_2bVec__`).
///
/// Injective and prefix-free: ASCII alphanumerics are kept and every other
/// UTF-8 byte, `_` included, becomes `_` plus two lowercase hex digits. `__`
/// therefore never occurs inside the escaped name and terminates it. Symbol
/// constituents such as `-`, `_` and `?` must not collapse together, since
/// instances of one template share every span-derived inner-fn name except
/// this prefix.
pub(crate) fn inner_fn_discriminator_for(current_fn_name: Option<&Symbol>) -> String {
    use std::fmt::Write as _;
    let Some(name) = current_fn_name else {
        return String::new();
    };
    let mut disc = String::new();
    for byte in name.as_ref().bytes() {
        if byte.is_ascii_alphanumeric() {
            disc.push(char::from(byte));
        } else {
            write!(disc, "_{byte:02x}").expect("String write");
        }
    }
    disc.push_str("__");
    disc
}

// =========================================================================
// Local function names and by-name imports (compile-to-module §19.4)
// =========================================================================

/// The prefix of every function name the backend defines in a Cranelift
/// module. No import may begin with it ([`declare_import`]), so a local name
/// and an import name are never equal.
pub(crate) const LOCAL_FUNCTION_MARKER: &str = "__cranelisp_local$";

/// A function body the backend defines in a module, by what it is. Each kind
/// carries the components that make its body unique in one module: the
/// enclosing instance's discriminator (`inner_fn_discriminator_for`) and the
/// source span for bodies synthesised at a site, the target for wrappers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LocalFunction<'a> {
    /// A target of the unit, by its executable label (§7).
    Target(&'a str),
    /// A named function used as a value (`fn_as_value.rs`).
    ValueWrapper {
        target: &'a str,
        disc: &'a str,
        span: Span,
    },
    /// A trait method used as a value.
    TraitMethodValueWrapper {
        target: &'a str,
        disc: &'a str,
        span: Span,
    },
    /// A partial application.
    CurryWrapper {
        target: &'a str,
        disc: &'a str,
        span: Span,
    },
    /// A lambda body.
    Lambda { disc: &'a str, span: Span },
    /// A dependent spark's thunk.
    DependentThunk { disc: &'a str, span: Span },
    /// A `launch` continuation.
    LaunchContinuation { disc: &'a str, span: Span },
    /// A `par-bind` continuation.
    ParContinuation { disc: &'a str, span: Span },
    /// A lambda closure's capture release.
    ClosureCaptureGlue { disc: &'a str, span: Span },
    /// A partial application's capture release.
    CurryCaptureGlue { disc: &'a str, span: Span },
    /// A dependent thunk's capture release.
    DependentThunkGlue { disc: &'a str, span: Span },
    /// A poll effect's state-closure release.
    PollStateGlue { disc: &'a str, span: Span },
    /// The Vec element increment, guarded against bare nullary tags or not.
    VecElemInc { guarded: bool },
    /// The Vec callback adapter over the exported drop glue `glue`.
    VecElemAdapter { glue: &'a str },
}

/// The one spelling of a local function's module-level name.
///
/// The name is [`LOCAL_FUNCTION_MARKER`], a tag of letters naming the kind,
/// then each of the kind's components as its byte length, `_`, and its bytes.
/// The tag ends at the first digit and each kind has a fixed number of
/// components, so the name decodes to exactly one input whatever a label
/// contains: distinct inputs never share a name.
pub(crate) fn local_function_name(function: LocalFunction<'_>) -> String {
    use LocalFunction::*;
    let span_parts = |span: Span| [span.start.to_string(), span.end.to_string()];
    let (tag, parts): (&str, Vec<String>) = match function {
        Target(label) => ("fn", vec![label.to_string()]),
        ValueWrapper { target, disc, span } => ("wrap", site(target, disc, span_parts(span))),
        TraitMethodValueWrapper { target, disc, span } => {
            ("wraptm", site(target, disc, span_parts(span)))
        }
        CurryWrapper { target, disc, span } => ("curry", site(target, disc, span_parts(span))),
        Lambda { disc, span } => ("lambda", inner(disc, span_parts(span))),
        DependentThunk { disc, span } => ("depthunk", inner(disc, span_parts(span))),
        LaunchContinuation { disc, span } => ("launchcont", inner(disc, span_parts(span))),
        ParContinuation { disc, span } => ("parcont", inner(disc, span_parts(span))),
        ClosureCaptureGlue { disc, span } => ("closureglue", inner(disc, span_parts(span))),
        CurryCaptureGlue { disc, span } => ("curryglue", inner(disc, span_parts(span))),
        DependentThunkGlue { disc, span } => ("depthunkglue", inner(disc, span_parts(span))),
        PollStateGlue { disc, span } => ("pollglue", inner(disc, span_parts(span))),
        VecElemInc { guarded } => (
            "vecinc",
            vec![if guarded { "mixed" } else { "heap" }.into()],
        ),
        VecElemAdapter { glue } => ("vecadapter", vec![glue.to_string()]),
    };
    let mut name = String::from(LOCAL_FUNCTION_MARKER);
    name.push_str(tag);
    for part in parts {
        name.push_str(&part.len().to_string());
        name.push('_');
        name.push_str(&part);
    }
    name
}

fn site(target: &str, disc: &str, [start, end]: [String; 2]) -> Vec<String> {
    vec![target.to_string(), disc.to_string(), start, end]
}

fn inner(disc: &str, [start, end]: [String; 2]) -> Vec<String> {
    vec![disc.to_string(), start, end]
}

/// Declare the host symbol `name` as an imported function: the only by-name
/// function import the backend makes (compile-to-module §19.4).
///
/// Refuses, with a codegen error located at `span` that names the import, a
/// name that begins with [`LOCAL_FUNCTION_MARKER`], and a declaration that
/// resolves to a function this module defines rather than an import. Neither
/// fires on a correct build: the first keeps a platform-chosen name off the
/// local namespace, the second catches a local declared without
/// [`local_function_name`].
pub(crate) fn declare_import<M: Module + ?Sized>(
    module: &mut M,
    name: &str,
    signature: &Signature,
    span: Span,
) -> Result<FuncId, CranelispError> {
    let refuse = |message: String| CranelispError::CodegenError {
        message,
        location: ErrorLocation::from_span(span),
    };
    if name.starts_with(LOCAL_FUNCTION_MARKER) {
        return Err(refuse(format!(
            "import '{name}' begins with the prefix reserved for functions this module \
             defines ('{LOCAL_FUNCTION_MARKER}')"
        )));
    }
    let id = module
        .declare_function(name, Linkage::Import, signature)
        .map_err(|e| refuse(format!("failed to declare import '{name}': {e}")))?;
    let linkage = module.declarations().get_function_decl(id).linkage;
    if linkage != Linkage::Import {
        return Err(refuse(format!(
            "import '{name}' resolves to a function this module defines \
             ({linkage:?}), not an import"
        )));
    }
    Ok(id)
}

#[cfg(test)]
mod tests;
