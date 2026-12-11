//! The release unit for a platform's schema
//! (`design/backend/platform-releases.md` §3).
//!
//! The host frees a block a platform hands back by calling the canonical drop
//! glue of the block's concrete type, found by the schema key the platform
//! names it with. This module compiles that glue for every owning entry of a
//! schema, keyed by the text [`crate::schema::generate_schema`] writes.

use std::collections::BTreeMap;

use cranelift_module::Module;
use dashmap::DashMap;

use cranelisp_types::{
    CodeStore, CranelispError, ErrorLocation, LinkerStore, ModuleFullPath, Span, SymbolTable, Type,
};

use crate::drop_glue::DropGlueRegistry;
use crate::jit::declare_intrinsics_generic;
use crate::schema::{KeyedType, keyed_entry_types};
use crate::{CodeFinalizer, DropGlueArtifact, finish_glue_and_finalize};

/// Compile the release of each owning entry of the schema closed over
/// `roots`, under `unit`, into `module`. Beneath
/// [`crate::compile_platform_releases`], which takes its roots from a
/// platform's table; module tests reach arbitrary roots here.
pub(crate) fn compile_releases<M, C, L>(
    unit: &ModuleFullPath,
    roots: &[Type],
    tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    module: &mut M,
) -> Result<BTreeMap<String, DropGlueArtifact>, CranelispError>
where
    M: Module + CodeFinalizer,
    C: CodeStore,
    L: LinkerStore,
{
    // Refuse before emitting anything: a key that can stand for two types
    // could release the wrong one.
    let mut owned = Vec::new();
    for (key, named) in keyed_entry_types(tables, roots) {
        match named {
            KeyedType::Concrete(ty) => owned.push((key, ty)),
            KeyedType::Ambiguous => {
                return Err(refusal(format!(
                    "schema key '{key}' renders the placeholder `_` and names no single \
                     concrete type, so it can have no release"
                )));
            }
        }
    }

    let intrinsic_ids = declare_intrinsics_generic(module)?;
    let dealloc = intrinsic_ids
        .dealloc
        .ok_or_else(|| refusal("runtime/dealloc is required for drop-glue emission".into()))?;
    let mut registry = DropGlueRegistry::new(unit.clone(), dealloc);
    let mut releasing = Vec::new();
    for (key, ty) in owned {
        if registry
            .request_if_owning(module, tables, ty.clone(), Span::SYNTHETIC)?
            .is_some()
        {
            releasing.push((key, ty));
        }
    }

    let mut glues = finish_glue_and_finalize(module, registry)?;
    Ok(releasing
        .into_iter()
        .map(|(key, ty)| {
            let artifact = glues
                .remove(&ty)
                .unwrap_or_else(|| unreachable!("the fence defined every requested glue"));
            (key, artifact)
        })
        .collect())
}

/// A schema entry carries no source span, so a refusal is unlocated; the caller
/// attributes it to the platform.
fn refusal(message: String) -> CranelispError {
    CranelispError::CodegenError {
        message,
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

#[cfg(test)]
mod tests;
