use super::*;

fn paths(names: &[&str]) -> Vec<ModuleFullPath> {
    names
        .iter()
        .map(|name| ModuleFullPath::from(*name))
        .collect()
}

fn decl(name: &str) -> ModDecl {
    ModDecl {
        name: cranelisp_types::ModuleName::from(name),
        visibility: cranelisp_types::Visibility::Public,
        inline_body: None,
        span: cranelisp_types::Span::SYNTHETIC,
    }
}

// design/int/s127-module-load-drive.md §2.5 — a save retires the loaded
// subtree of each child its saved list no longer declares; a declared child,
// the root, a sibling spelled with the root's prefix and other modules stay.
#[test]
fn retirement_selects_the_subtrees_of_undeclared_children() {
    let loaded = paths(&["p", "p.c", "p.c.d", "p.e", "pq", "q.c"]);
    let root = ModuleFullPath::from("p");
    assert_eq!(
        retired_by_save(&loaded, &root, Some(&[decl("e")])),
        paths(&["p.c", "p.c.d"])
    );
    assert!(retired_by_save(&loaded, &root, Some(&[decl("c"), decl("e")])).is_empty());
}

// §2.5 — a root whose file establishes no list retires its whole proper subtree.
#[test]
fn an_unreadable_save_retires_the_whole_subtree() {
    let loaded = paths(&["p", "p.c", "p.e", "q"]);
    assert_eq!(
        retired_by_save(&loaded, &ModuleFullPath::from("p"), None),
        paths(&["p.c", "p.e"])
    );
}

// §2.5 — the destination: the entry while it stands, else `user`, loaded,
// file-backed or created empty, in that order.
#[test]
fn destination_prefers_the_entry_then_user_loaded_file_backed_absent() {
    let entry = ModuleFullPath::from("a.b");
    let file = PathBuf::from("/r/user.cl");
    let backing = PathBuf::from("/r/user.cl");
    assert_eq!(
        destination(&entry, true, true, Some(file.clone()), backing.clone()),
        Destination::Entry(entry.clone())
    );
    assert_eq!(
        destination(&entry, false, true, Some(file.clone()), backing.clone()),
        Destination::User(UserSource::Loaded)
    );
    assert_eq!(
        destination(&entry, false, false, Some(file.clone()), backing.clone()),
        Destination::User(UserSource::FileBacked(file))
    );
    assert_eq!(
        destination(&entry, false, false, None, backing.clone()),
        Destination::User(UserSource::Absent(backing))
    );
}
