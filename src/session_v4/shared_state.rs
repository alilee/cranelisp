// session_v4::shared_state — `SharedState`-adjacent behavior (S87 §2.1).
//
// `ReadOnlyMacroResolver` (the `/expand` read-only recognizer) is the one piece
// of `SharedState`-adjacent behavior that is NOT a `CompilerSession` method and
// NOT a DTO — it borrows the shared maps directly. The `SharedState` struct
// definition itself stays in the parent (§2.0 — single definition site for the
// sibling `impl CompilerSession` blocks). Moved verbatim from `session_v4.rs`
// (S87 §2.1).

use cranelisp_types::{CranelispError, FQSymbol, ModuleFullPath, ReferenceScope, Span};

use crate::code::SessionSymbolTable;

// ---------------------------------------------------------------------------
// ReadOnlyMacroResolver — for /expand slash command
// ---------------------------------------------------------------------------

/// Read-only macro resolver for the /expand slash command.
///
/// Recognizes through the same `recognize_macro_head` query as
/// `SymbolTableMacroResolver`, with no side effect: it loads no cached object.
/// A recognized macro whose clause is not in memory fails execution with
/// `MacroInvokeError::Aborted` (`design/int/int.md` §6.8).
pub(crate) struct ReadOnlyMacroResolver<'a> {
    pub(crate) symbol_tables: &'a dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
    pub(crate) module_aliases: &'a cranelisp_types::ModuleAliases,
    /// Per-module prelude-fallback bits — so `/expand` recognizes a
    /// prelude-provided macro from a user module via the implicit outer scope
    /// (S78 §2; public-only per I-1), matching the live compile-time path.
    pub(crate) prelude_fallback: &'a cranelisp_typecheck::PreludeFallback,
    pub(crate) current_module: ModuleFullPath,
    /// The expansion ids the walk records, which the §5.4 pass reads
    /// (`design/int/expansion-qualification-scope.md` §5.2).
    pub(crate) expansion_ids: crate::expander::template_scope::ExpansionIds,
}

impl crate::expander::MacroResolver for ReadOnlyMacroResolver<'_> {
    fn symbol_tables(&self) -> &dashmap::DashMap<ModuleFullPath, SessionSymbolTable> {
        self.symbol_tables
    }

    fn recognize(
        &mut self,
        name: &str,
        scope: &ReferenceScope,
        span: Span,
    ) -> Result<Option<FQSymbol>, CranelispError> {
        // The same scoped recognition as the live compile-time path; no
        // second chain-walk copy.
        crate::expander::recognize_scoped_macro_head(
            self.symbol_tables,
            self.module_aliases,
            self.prelude_fallback,
            &self.current_module,
            (name, scope),
            span,
        )
    }

    fn expansion_ids(&mut self) -> &mut crate::expander::template_scope::ExpansionIds {
        &mut self.expansion_ids
    }
}

// ---------------------------------------------------------------------------
// Recorded source states (design/int/repl-lifecycle.md §1.3.1, Unseen save)
// ---------------------------------------------------------------------------

/// A source read from its file, with no inline `mod` left in it.
pub(crate) struct SettledSource {
    /// The text to compile.
    pub(crate) text: String,
    /// The state of its file.
    pub(crate) state: crate::watch::FileState,
    /// Each loaded child whose file was changed, and that file.
    pub(crate) loaded: Vec<(ModuleFullPath, std::path::PathBuf)>,
}

impl super::SharedState {
    /// Record `state` as the state the session last loaded, reloaded or wrote
    /// for the source file at `path`.
    pub(crate) fn record_source(&self, path: &std::path::Path, state: crate::watch::FileState) {
        self.recorded_sources
            .insert(crate::watch::source_key(path), state);
    }

    /// Record that `module` is compiled from `text`, as read with every inline
    /// body cut from it: the key its stored entry takes. Every compile of a
    /// module from a text calls this (`design/int/int.md` §7.6.5).
    pub(crate) fn record_read_source(&self, module: &ModuleFullPath, text: &str) {
        let hash = cranelisp_backend::cache::manifest::hash_source(text);
        // Opened before the hash changes (`design/int/int.md` §7.7).
        let open = self.scheduler.open_object_generation(module);
        debug_assert!(
            self.scheduler.holds(&open),
            "a hash recorded under a closed generation"
        );
        self.cache.record_source_hash(&open, hash);
    }

    /// Move each inline `mod` in `text`, just read from `file` as the source of
    /// `module`, to its child's own file (`design/int/s130-src-defects.md`
    /// §35). The states of the files written are recorded as the session's own,
    /// so no poll takes them for a save. A loaded child's is not: its change is
    /// the caller's to load, or the next poll's.
    pub(crate) fn settle_inline_mods(
        &self,
        module: &ModuleFullPath,
        file: &std::path::Path,
        text: String,
    ) -> Result<SettledSource, CranelispError> {
        let lib_dirs: Vec<std::path::PathBuf> = self
            .lib_dirs
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        let settled = crate::inline_mod::settle(&self.project_root, &lib_dirs, module, file, text)?;
        self.record_source(file, settled.state.clone());
        Ok(self.record_children(settled))
    }

    /// [`Self::settle_inline_mods`] for `text` typed at the prompt in `module`:
    /// its children's files are written, and the module's own `file` takes
    /// `parent` alone (`design/int/s130-src-defects.md` §35, *A typed form*).
    pub(crate) fn settle_typed_inline_mods(
        &self,
        module: &ModuleFullPath,
        file: &std::path::Path,
        text: String,
        parent: Option<&crate::inline_mod::ParentText>,
    ) -> Result<SettledSource, CranelispError> {
        let lib_dirs = self
            .lib_dirs
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        let root = &self.project_root;
        let settled = crate::inline_mod::settle_typed(root, &lib_dirs, module, file, text, parent)?;
        Ok(self.record_children(settled))
    }

    /// Record the files `settled` wrote for children not loaded as the
    /// session's own, and answer the loaded children whose files it changed.
    fn record_children(&self, settled: crate::inline_mod::Settled) -> SettledSource {
        use crate::watch::FileState;
        let mut loaded = Vec::new();
        for (child, (path, text)) in settled.written {
            let key = crate::watch::source_key(&path);
            let watched = self
                .file_to_module
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .contains_key(&key);
            if watched {
                loaded.push((child, key));
            } else {
                self.record_source(&path, FileState::of_source(&text));
            }
        }
        SettledSource {
            text: settled.text,
            state: settled.state,
            loaded,
        }
    }

    /// The state recorded for the source file at `path`, if any.
    pub(crate) fn recorded_source(
        &self,
        path: &std::path::Path,
    ) -> Option<crate::watch::FileState> {
        self.recorded_sources
            .get(&crate::watch::source_key(path))
            .map(|state| state.clone())
    }
}
