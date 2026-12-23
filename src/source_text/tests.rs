//! The reader door and its census (`design/int/s130-src-defects.md` §17.7,
//! rows 4 and 8).

use std::path::Path;

use super::*;
use cranelisp_types::{ErrorLocation, GotExhausted, LineCol, LineColRange, Span};

// spec: repl/spec/05-error-presentation.md §5.1 item 2 — row 4: a broken text
// with a file answers an error with that file, line, column and scalar span;
// the ASCII twin has the same position.
#[test]
fn the_reader_door_locates_a_readers_error_in_its_text() {
    for character in ["é", "e"] {
        let text = format!(";{character}\n(defn main [] (pure 0)");
        let error = SourceText::of_file(Path::new("/p/m.cl"), text)
            .read()
            .expect_err("the list is not closed");
        assert_eq!(error.location().file(), Some(Path::new("/p/m.cl")));
        assert_eq!(
            error.location().line_col(),
            Some(&LineColRange::new(LineCol::new(2, 1), LineCol::new(2, 23)))
        );
        assert!(error.to_string().contains("at 3..25:"), "{error}");
    }
}

// spec: repl/spec/05-error-presentation.md §5.1 item 2 — row 4: a prompt
// input has no file.
#[test]
fn the_reader_door_names_no_file_for_an_input() {
    let error = SourceText::of_input("\"é\" (").read().unwrap_err();
    assert_eq!(error.location().file(), None);
    assert!(error.to_string().contains("at 4..5:"), "{error}");
}

// design/int/s130-src-defects.md §5.4 — a capacity refusal about a whole
// module takes the module's file; one already fixed in another text keeps
// that text's, and an input names none.
#[test]
fn a_capacity_refusal_takes_the_file_of_its_module() {
    let refusal = |exhausted: &GotExhausted, span| CranelispError::ModuleCapacity {
        exhausted: exhausted.clone(),
        location: ErrorLocation::from_span(span),
    };
    let exhausted = crate::worker::exhaustion_for_test("dep", "overflow");
    let dep = SourceText::of_file(Path::new("/p/dep.cl"), "é (defn overflow [] 1)".into());
    let other = SourceText::of_file(Path::new("/p/other.cl"), "(other)".into());
    for (label, span) in [("located", Span::new(3, 9)), ("unlocated", Span::SYNTHETIC)] {
        let located = other.located(dep.located(refusal(&exhausted, span)));
        assert_eq!(
            located.location().file(),
            Some(Path::new("/p/dep.cl")),
            "{label}: the first text wins"
        );
        assert_eq!(located.span(), span, "{label}: the byte span is kept");
    }
    let at_prompt = SourceText::of_input("(x)").located(refusal(&exhausted, Span::SYNTHETIC));
    assert_eq!(at_prompt.location().file(), None);
}

/// Each line of production code in `source`, with the function it is in.
/// Comments are skipped, and so are items under `#[cfg(test)]`, by rustfmt's
/// layout: an item with a brace ends at the closing bracket indented as its
/// attribute is, and any other at the line that ends it outside every
/// parenthesis.
fn production_lines(source: &str) -> Vec<(String, &str)> {
    let mut found = Vec::new();
    let mut function = String::new();
    let mut lines = source.lines();
    while let Some(line) = lines.next() {
        let code = line.trim_start();
        let indent = &line[..line.len() - code.len()];
        if code.starts_with("#[cfg(test)]") {
            let mut braced = false;
            let mut open = 0;
            for item in lines.by_ref() {
                open += item.matches('(').count() as isize;
                open -= item.matches(')').count() as isize;
                if !braced && open == 0 && item.ends_with([';', '}', ',']) {
                    break;
                }
                braced |= item.ends_with('{');
                let closing = item.strip_prefix(indent);
                if braced
                    && !item.ends_with('{')
                    && closing.is_some_and(|rest| rest.starts_with(['}', ')']))
                {
                    break;
                }
            }
            continue;
        }
        if code.starts_with("//") {
            continue;
        }
        if let Some((before, rest)) = code.split_once("fn ")
            && (before.is_empty() || before.ends_with(' '))
        {
            function = rest
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
        }
        found.push((function.clone(), code));
    }
    found
}

/// Each production call of a frontend text parse in `source`, as the function
/// that makes it.
fn bare_parses(source: &str) -> Vec<String> {
    const CALLS: [&str; 3] = [
        "frontend::parse(",
        "frontend::parse_preserving_comments(",
        "frontend::parse_type_expr(",
    ];
    production_lines(source)
        .into_iter()
        .filter(|(_, code)| CALLS.iter().any(|call| code.contains(call)))
        .map(|(function, _)| function)
        .collect()
}

/// Each production call in `source` that can put a module's table in a map of
/// tables, as the function that makes it: `ensure_module_exists`,
/// `install_module`, or `insert` or `entry` on a receiver whose name ends in
/// `tables`. A chain broken over lines is joined first.
fn table_makers(source: &str) -> Vec<String> {
    let mut functions: Vec<(String, String)> = Vec::new();
    for (function, code) in production_lines(source) {
        let code = code.split_whitespace().collect::<String>();
        match functions.last_mut() {
            Some((last, joined)) if *last == function => joined.push_str(&code),
            _ => functions.push((function, code)),
        }
    }
    let mut makers = Vec::new();
    for (function, code) in functions {
        let named = ["ensure_module_exists(", "install_module("]
            .iter()
            .map(|call| code.matches(call).count())
            .sum::<usize>();
        let on_tables = [".insert(", ".entry("]
            .iter()
            .flat_map(|call| code.match_indices(call))
            .filter(|(at, _)| code[..*at].ends_with("tables"))
            .count();
        makers.extend(std::iter::repeat_n(function, named + on_tables));
    }
    makers
}

/// Every call `calls` finds in the crate's production sources, as
/// `file::function`, sorted.
fn census(calls: impl Fn(&str) -> Vec<String>) -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut sources = Vec::new();
    production_sources(&root, &mut sources);
    let mut found: Vec<String> = sources
        .iter()
        .flat_map(|path| {
            let file = path.strip_prefix(&root).unwrap().display().to_string();
            calls(&std::fs::read_to_string(path).unwrap())
                .into_iter()
                .map(move |function| format!("{file}::{function}"))
        })
        .collect();
    found.sort();
    found
}

fn production_sources(directory: &Path, sources: &mut Vec<std::path::PathBuf>) {
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
        if name == "tests" || name.ends_with("_tests") {
            continue;
        }
        if path.is_dir() {
            production_sources(&path, sources);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            sources.push(path);
        }
    }
}

// design/int/s130-src-defects.md §17.3 item 1, §17.5 — row 8: a production
// parse outside the reader door is one whose error is discarded, or a platform
// signature's, which is fixed against the signature.
#[test]
fn every_parse_whose_error_is_used_goes_through_the_reader_door() {
    let expected = [
        "agent/mod.rs::classify_for_agent",
        "inline_mod.rs::extract_inline",
        "inline_mod.rs::form_names",
        "inline_mod.rs::split_at_save",
        "platform.rs::parse_and_check_platform_type_sig",
        "platform.rs::referenced_sig_modules",
        "pretty.rs::style_source_verbatim",
        "pretty.rs::try_parse_and_format_doc",
        "process_form/dependency.rs::parse_module_file",
        "repl/commands.rs::parse_body_arg",
        "repl/commands.rs::refuse_measured_definition",
        "repl/mod.rs::is_saved_mods_alone",
        "repl/mod.rs::written_type",
        "save.rs::authored_form",
        "save.rs::emit_decl_or_source",
        "save.rs::emit_decl_text",
        "save.rs::patch_entries",
        "save.rs::rehydrate_introspection_from_source",
        "save.rs::sexp_matches_source",
        "save.rs::visibility_into",
        "save/document_edit.rs::parse",
        "save/patch.rs::forms",
        "session_v4/index_worker.rs::private_submodule_paths",
        "session_v4/lifecycle.rs::changed_visibility",
        "session_v4/lifecycle.rs::child_fault",
        "session_v4/lifecycle.rs::declare_typed_children",
        "session_v4/lifecycle.rs::restored_definition_count",
        "session_v4/lifecycle.rs::undeclaring_parents",
        "session_v4/lifecycle.rs::visibility_changed_by",
        "session_v4/lifecycle.rs::with_declarations",
        "session_v4/lifecycle.rs::write_backing_file",
        "source_text.rs::read",
    ];
    assert_eq!(census(bare_parses), expected);
}

// Row 8's detection: a planted bare parse is found, after an inline test
// module as before one, and a test's own parse is not.
#[test]
fn the_parse_census_finds_a_planted_parse_and_skips_tests() {
    let source = "\
pub(crate) fn planted() {
    let sexps = cranelisp_frontend::parse(text)?;
}

#[cfg(test)]
mod tests {
    fn helper() {
        cranelisp_frontend::parse(text).unwrap();
    }
}

impl A {
    #[cfg(test)]
    fn probe() {
        cranelisp_frontend::parse(text).unwrap();
    }

    fn late(&self) {
        // cranelisp_frontend::parse(text)
        cranelisp_frontend::parse(text)
    }
}
";
    assert_eq!(bare_parses(source), ["planted", "late"]);
}

// spec: design/int/s130-src-defects.md §20.7 row 14 — no module's table stands
// without a registration or a record. Every production call that can make one
// is listed here with what tracks the module. A call this test reports as new
// belongs in the list only with that answer; make the table under a load's
// claim, a rebuild's hold or a platform's install instead.
#[test]
fn every_maker_of_a_table_is_listed_with_what_tracks_its_module() {
    let expected = [
        // Construction, before any worker runs; each module but the entry is
        // recorded as loaded when construction ends.
        "bootstrap.rs::ensure_module",
        // The caller's own map, with no session and no scheduler; then the
        // session's, under the install's claim.
        "platform.rs::retain",
        "platform.rs::retain",
        // The restore's claim.
        "process_form/cache_restore.rs::install_cached_table",
        // Its `Registration` argument: a load's claim or a rebuild's hold.
        "process_form/dependency.rs::publish_module_head",
        // Private copies no load reads.
        "session_v4/index_worker.rs::index_from_source",
        "session_v4/index_worker.rs::new",
        // The open generation of a rebuild's hold.
        "session_v4/lifecycle.rs::displace_table",
        // Construction, as `ensure_module`: the entry and `primitives`.
        "session_v4/lifecycle.rs::seed_session_symbol_tables",
        "session_v4/lifecycle.rs::seed_session_symbol_tables",
        // Private copies no load reads.
        "worker.rs::instantiate_captured_demands",
        "worker.rs::instantiate_captured_demands",
        "worker.rs::plan_staging_commit_inner",
    ];
    assert_eq!(census(table_makers), expected);
}

// Row 14's detection: each kind of maker is found in production code, a broken
// chain's included, and none in a test. An insert on another map is not one.
#[test]
fn the_table_census_finds_planted_makers_and_skips_tests() {
    let makers = "\
    fn insert() {
        shared.symbol_tables.insert(module, table);
    }

    fn chain() {
        let displaced = self
            .shared
            .symbol_tables
            .entry(module.clone())
            .or_insert_with(fresh);
    }

    fn ensure() {
        cranelisp_types::ensure_module_exists(tables, module);
    }
";
    let others = "\
fn another_map() {
    // symbol_tables.insert(module, table);
    self.reload_references.insert(module, table);
    symbol_tables.get_mut(module).insert(name, binding);
}
";
    let production = format!("impl A {{\n{makers}}}\n{others}");
    assert_eq!(table_makers(&production), ["insert", "chain", "ensure"]);
    let tested = format!("{others}#[cfg(test)]\nmod tests {{\n{makers}}}\n");
    assert_eq!(table_makers(&tested), [String::new(); 0]);
}

// A test-only item of any layout ends where it ends, so the production code
// after it is read.
#[test]
fn the_census_reads_the_code_after_each_test_only_item() {
    for item in [
        "#[cfg(test)]\nuse a::b;",
        "#[cfg(test)]\nfn probe() {}",
        "struct S {\n    #[cfg(test)]\n    field: u8,\n}",
        "#[cfg(test)]\nreach(\n    hook,\n    |m| {\n        m\n    },\n);",
        "#[cfg(test)]\nfn wide(\n    tables: u8,\n) {\n    tables.insert(m, t);\n}",
    ] {
        let source = format!("{item}\nfn after() {{\n    tables.insert(m, t);\n}}\n");
        assert_eq!(table_makers(&source), ["after"], "{item}");
    }
}

/// Each production access in `source` that makes, empties, renames or removes a
/// file, as the function that makes it.
fn file_writes(source: &str) -> Vec<String> {
    const CALLS: [&str; 9] = [
        "fs::write(",
        "File::create",
        "OpenOptions::new(",
        "fs::remove_file(",
        "fs::rename(",
        "fs::copy(",
        "fs::hard_link(",
        "fs::remove_dir",
        ".set_len(",
    ];
    production_lines(source)
        .into_iter()
        .filter(|(_, code)| CALLS.iter().any(|call| code.contains(call)))
        .map(|(function, _)| function)
        .collect()
}

// design/int/s130-src-defects.md §42 — WS9: every write of a source file goes
// through `source_file`. Each other writer is here with what it writes.
#[test]
fn every_source_file_is_written_by_the_one_writer() {
    let expected = [
        // The agent's activity log.
        "agent/sink.rs::append_to_env_path",
        // The module cache.
        "cache.rs::commit_meta",
        "cache.rs::drop",
        "cache.rs::publish_object_with",
        "cache.rs::publish_object_with",
        "cache.rs::publish_object_with",
        "cache.rs::record_divergence",
        "cache.rs::take_owner_lock",
        // A linked program's object.
        "exe.rs::write_release_object",
        // Objects taken from an archive, for the linker.
        "link/gnu.rs::extract_rlib_objects",
        // The dump `/context` is asked for.
        "repl/commands.rs::handle_context",
        // A linked program's startup objects.
        "session_v4/lifecycle.rs::link_accepted_entry",
        "session_v4/lifecycle.rs::link_accepted_entry",
        // The test runner's result file and folder.
        "session_v4/test_runner/child.rs::create",
        "session_v4/test_runner/child.rs::drop",
        // The template census's log.
        "template_census.rs::from_environment",
    ];
    let mut found = census(file_writes);
    let writer = found.extract_if(.., |call| call.starts_with("source_file.rs::"));
    assert!(writer.count() > 0, "the census sees the one writer");
    assert_eq!(found, expected);
}

// WS9's detection: a planted write is found, and a test's own is not.
#[test]
fn the_write_census_finds_a_planted_write_and_skips_tests() {
    let source = "\
fn planted() {
    let _ = std::fs::write(&parent_file, rewritten);
}

#[cfg(test)]
mod tests {
    fn helper() {
        std::fs::write(path, text).unwrap();
    }
}
";
    assert_eq!(file_writes(source), ["planted"]);
}
