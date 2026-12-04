//! The single ISA construction point, [`build_isa`] (re-exported at the crate
//! root as `cranelisp_backend::build_isa`), and the object-path tests.
//!
//! The object compilation path is `compile_to_module::<ObjectModule>` followed
//! by the caller's `obj_module.finish().emit()`; there is no separate
//! object-compile entry. See `design/backend/module-caching.md` §5 and §7.

use std::sync::Arc;

use cranelift_codegen::settings::{self, Configurable};

use cranelisp_types::{CranelispError, ErrorLocation, Span};

/// Build the ISA for the host architecture.
///
/// This is the single ISA construction point: the JIT (`is_pic: false`,
/// absolute addresses) and every object (`is_pic: true`, relocatable code)
/// take their ISA from here, so every mode emits the same frame shape.
///
/// Every ISA it returns emits Cranelift's inline stack probes: a frame of
/// 4 KiB or more touches each 4 KiB of its extent, from the top down, before
/// using it, so stack growth faults on a thread's guard region rather than
/// writing past it. Frames under 4 KiB carry no probe. The promise holds
/// while every thread that runs emitted code has a guard of at least 4 KiB
/// (`design/backend/backend.md` §7.9).
pub fn build_isa(
    is_pic: bool,
) -> Result<Arc<dyn cranelift_codegen::isa::TargetIsa>, CranelispError> {
    finish_isa(isa_flags(is_pic)?)
}

/// The shared flags [`build_isa`] finishes. Every value is set explicitly, so
/// a change of Cranelift default cannot move it.
fn isa_flags(is_pic: bool) -> Result<settings::Builder, CranelispError> {
    let mut flag_builder = settings::builder();
    for (name, value) in [
        ("use_colocated_libcalls", "false"),
        ("is_pic", if is_pic { "true" } else { "false" }),
        ("enable_probestack", "true"),
        // `outline` is unimplemented on aarch64 and needs a libcall neither
        // the JIT nor the linked executable provides.
        ("probestack_strategy", "inline"),
        // 4 KiB: no larger than the smallest guard region of any thread
        // that runs emitted code.
        ("probestack_size_log2", "12"),
    ] {
        flag_builder
            .set(name, value)
            .map_err(|e| codegen_error(format!("failed to set ISA flag {name}: {e}")))?;
    }
    Ok(flag_builder)
}

/// [`build_isa`]'s flags for a named target rather than the host, so module
/// evidence can write an object of either format on any host.
#[cfg(test)]
pub(crate) fn build_isa_for(
    triple: &str,
) -> Result<Arc<dyn cranelift_codegen::isa::TargetIsa>, CranelispError> {
    cranelift_codegen::isa::lookup_by_name(triple)
        .map_err(|e| codegen_error(format!("target {triple} not supported: {e}")))?
        .finish(settings::Flags::new(isa_flags(true)?))
        .map_err(|e| codegen_error(format!("failed to build ISA for {triple}: {e}")))
}

fn finish_isa(
    flag_builder: settings::Builder,
) -> Result<Arc<dyn cranelift_codegen::isa::TargetIsa>, CranelispError> {
    let isa_builder = cranelift_native::builder()
        .map_err(|msg| codegen_error(format!("host architecture not supported: {msg}")))?;
    isa_builder
        .finish(settings::Flags::new(flag_builder))
        .map_err(|e| codegen_error(format!("failed to build ISA: {e}")))
}

fn codegen_error(message: String) -> CranelispError {
    CranelispError::CodegenError {
        message,
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

#[cfg(test)]
mod stack_probe_tests;
#[cfg(test)]
mod tests;
