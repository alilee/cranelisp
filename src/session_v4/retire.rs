//! Retirement: a save that no longer declares a loaded child retires its
//! subtree, and the prompt leaves a retired module
//! (`design/int/s127-module-load-drive.md` §2.5).

use std::path::PathBuf;

use cranelisp_types::{ModDecl, ModuleFullPath};

use super::CompilerSession;

/// The modules a save of `root` retires: each loaded proper descendant of
/// `root` whose child segment `saved` no longer declares, or every proper
/// descendant when the saved file established no list (it could not be read
/// or parsed), since the children's standing is then unknown.
pub(crate) fn retired_by_save(
    loaded: &[ModuleFullPath],
    root: &ModuleFullPath,
    saved: Option<&[ModDecl]>,
) -> Vec<ModuleFullPath> {
    let prefix = format!("{root}.");
    loaded
        .iter()
        .filter(|module| {
            let Some(rest) = module.as_ref().strip_prefix(&prefix) else {
                return false;
            };
            let child = rest.split('.').next().unwrap_or(rest);
            saved.is_none_or(|declared| !declared.iter().any(|decl| decl.name.as_ref() == child))
        })
        .cloned()
        .collect()
}

/// Where the prompt goes when the current module is retired: the entry
/// module while it stands, else `user`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Destination {
    Entry(ModuleFullPath),
    User(UserSource),
}

/// How `user` is reached when it is the destination.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum UserSource {
    /// The session holds a table for `user`.
    Loaded,
    /// Module-file resolution finds this file for `user`.
    FileBacked(PathBuf),
    /// Neither: `user` is created empty, backed by this path.
    Absent(PathBuf),
}

/// The destination choice, a pure step over what the session holds.
pub(crate) fn destination(
    entry: &ModuleFullPath,
    entry_stands: bool,
    user_loaded: bool,
    user_file: Option<PathBuf>,
    user_backing: PathBuf,
) -> Destination {
    if entry_stands {
        return Destination::Entry(entry.clone());
    }
    Destination::User(match (user_loaded, user_file) {
        (true, _) => UserSource::Loaded,
        (false, Some(file)) => UserSource::FileBacked(file),
        (false, None) => UserSource::Absent(user_backing),
    })
}

impl CompilerSession {
    /// The plan's declaration phase (§2.5): read each root's saved file once,
    /// write its saved `mod`/`mod-` list onto the root's live table, and
    /// retire every loaded module that list no longer declares. Returns the
    /// retired modules.
    ///
    /// An inline `mod` in a root's file is moved to its child's own file here
    /// (`design/int/s130-src-defects.md` §35), and each loaded child this
    /// changes joins `roots`. A parent is read before its descendants, so a
    /// child saved at the same moment is read with the body in it.
    pub(crate) fn retire_undeclared_children(
        &mut self,
        roots: &mut Vec<(ModuleFullPath, PathBuf)>,
    ) -> Vec<ModuleFullPath> {
        let mut retired = Vec::new();
        roots.sort_by_key(|(root, _)| root.as_ref().split('.').count());
        let mut next = 0;
        while let Some((root, file)) = roots.get(next).cloned() {
            next += 1;
            let root = &root;
            let (text, changed) = super::SavedText::read(&file).settled(&self.shared, root, &file);
            for (child, file) in changed {
                if !roots.iter().any(|(held, _)| *held == child) {
                    roots.push((child, file));
                }
            }
            let saved: Option<Vec<ModDecl>> = text
                .parsed()
                .map(|sexps| crate::process_form::mod_declarations(sexps, root));
            // The root's rebuild consumes this text and reads no file
            // (`design/int/s130-src-defects.md` §2).
            self.saved_texts.insert(root.clone(), text);
            if let (Some(declared), Some(mut table)) =
                (&saved, self.shared.symbol_tables.get_mut(root))
            {
                table.submodules = declared.clone();
            }
            let loaded: Vec<ModuleFullPath> = self.loaded_modules().into_iter().collect();
            retired.extend(retired_by_save(&loaded, root, saved.as_deref()));
        }
        if let Err(error) = self.unload_modules(retired.clone()) {
            crate::observability::record_module_event(
                crate::observability::SchedulerTraceTag::ClearModuleState,
                &format!("retirement failed: {error}"),
            );
        }
        retired
    }

    /// After a plan that retired `retired`: when the current module is among
    /// them, move the prompt to the entry module, or to `user` when the entry
    /// is retired too, and return the warning that names both (§2.5, *The
    /// active module*).
    pub(crate) fn leave_retired_module(&mut self, retired: &[ModuleFullPath]) -> Option<String> {
        let current = self.current_module_path();
        if !retired.contains(&current) {
            return None;
        }
        let entry = self.shared.entry_module.clone();
        let user = ModuleFullPath::from("user");
        let lib_dirs = self.lib_dirs();
        let user_file =
            crate::pipeline::resolve_module_file(&user, &self.shared.project_root, &lib_dirs);
        let backing = crate::pipeline::project_root_candidate(&user, &self.shared.project_root);
        let choice = destination(
            &entry,
            !retired.contains(&entry) && self.shared.symbol_tables.contains_key(&entry),
            self.shared.symbol_tables.contains_key(&user),
            user_file,
            backing,
        );
        let (to, failure) = match choice {
            Destination::Entry(entry) => (entry, None),
            Destination::User(source) => (user.clone(), self.reach_user(&user, source)),
        };
        self.set_current_module(to.clone());
        let mut warning = format!(
            "warning: module '{current}' was retired: no module declares it any longer; \
             the prompt moves to '{to}'"
        );
        if let Some(failure) = failure {
            warning.push('\n');
            warning.push_str(&failure);
        }
        Some(warning)
    }

    /// Reach `user` as the retired entry's destination: load a file-backed
    /// `user` as `/mod` does, or create an empty one through the entry's
    /// registration. A `user` that fails to load is recorded as failed and
    /// rebuilt empty, as startup recovery does with the entry. Returns a
    /// failure to report.
    fn reach_user(&mut self, user: &ModuleFullPath, source: UserSource) -> Option<String> {
        match source {
            UserSource::Loaded => None,
            UserSource::FileBacked(_) => match self.load_module_by_reference(user) {
                Ok(()) => None,
                Err(mut failure) => {
                    self.record_failed_load(&mut failure.reset);
                    let mut report = failure.error.to_string();
                    if let Err(error) = self.rebuild_empty(user) {
                        report.push('\n');
                        report.push_str(&error.to_string());
                    }
                    Some(report)
                }
            },
            UserSource::Absent(backing) => {
                match self.register_module_with_source(user.as_ref(), "", &backing) {
                    Ok(_) => None,
                    Err(error) => Some(error.to_string()),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
