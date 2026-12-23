mod helpers;
use helpers::e2e::{Cranelisp, PreludeVariant};

// spec: spec/02-grammar.md §2.9 — reserved words cannot be defined or bound.
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/ast_builder.rs::reject_reserved_binder_name found=S130 owner=/dev
#[test]
fn reserved_words_neg_definition_and_binding_names() {
    let mut failures = Vec::new();
    for mode in ["run", "repl"] {
        for name in ["ordinary-name", "trace", "import", "match", "export"] {
            for position in ["definition", "binding"] {
                let (definition, expression) = if position == "definition" {
                    (
                        format!("(defn {name} [x] x)"),
                        if name == "ordinary-name" {
                            format!("({name} 37)")
                        } else {
                            "37".to_owned()
                        },
                    )
                } else {
                    (String::new(), format!("(let [{name} 37] {name})"))
                };
                let compiler = Cranelisp::new().with_prelude(PreludeVariant::None);
                let out = if mode == "run" {
                    compiler
                        .file(
                            "probe.cl",
                            &format!(
                                "{definition}\n(defn main [] (primitives/pure {expression}))\n"
                            ),
                        )
                        .run("probe.cl")
                        .output()
                } else {
                    compiler
                        .repl()
                        .stdin(&format!("{definition}\n{expression}\n/quit\n"))
                        .output()
                };
                let text = format!("{}{}", out.stdout, out.stderr);
                let diagnostics = text
                    .lines()
                    .filter(|line| line.to_lowercase().contains("error"))
                    .collect::<Vec<_>>()
                    .join("\n");
                let conforms = if name == "ordinary-name" {
                    diagnostics.is_empty()
                        && if mode == "run" {
                            out.status.code() == Some(37)
                        } else {
                            out.status.success() && out.stdout.contains(":primitives/Int 37\n")
                        }
                } else {
                    diagnostics.contains(name)
                        && diagnostics.to_lowercase().contains("reserved")
                        && if mode == "run" {
                            out.status.code().is_some()
                                && !out.status.success()
                                && out.status.code() != Some(37)
                        } else {
                            out.status.success()
                                && (position == "definition"
                                    || !out.stdout.contains(":primitives/Int 37\n"))
                                && !out.stdout.contains(&format!("user/{name}"))
                        }
                };
                eprintln!("{mode} {position} {name}: conforms={conforms}");
                if !conforms {
                    failures.push(format!(
                        "{mode} {position} {name}: status={:?}\n{text}",
                        out.status
                    ));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

// spec: spec/01-lexical.md §1.4.9 — an invalid definition name is shown in its refusal, including macro-produced declarations (DN8).
// defect: class=wrong-diagnostic locus=crates/cranelisp-frontend/src/ast_builder.rs found=S130 owner=/dev
#[test]
fn s130_dn8_type_constructor_and_trait_refusals_show_the_name() {
    let mut failures = Vec::new();
    for form in [
        "(deftype $q A)",
        "(deftype Q $q)",
        "(deftrait $q (method [self] primitives/Int))",
        "(defn $q [] 1)",
    ] {
        for generated in [false, true] {
            for mode in ["run", "link", "repl"] {
                let forms = if generated {
                    format!("(defmacro make [] '{form})\n(make)\n")
                } else {
                    format!("{form}\n")
                };
                let source = format!("{forms}(defn main [] (primitives/pure 7))\n");
                let cr = Cranelisp::new()
                    .with_prelude(PreludeVariant::None)
                    .expects_exit_without_reading_stdin();
                let out = match mode {
                    "run" => cr.user(&source).run("user.cl").output(),
                    "link" => cr.user(&source).link("user.cl").output(),
                    _ => cr
                        .stdin(&format!("{forms}818181\n/list\n919191\n/quit\n"))
                        .output(),
                };
                let text = format!("{}{}", out.stdout, out.stderr);
                let refusal = text
                    .lines()
                    .any(|l| l.to_lowercase().contains("error") && l.contains("$q"));
                let absent = if mode == "repl" {
                    let list = helpers::e2e::marked_repl_turn(&out);
                    !list
                        .split_whitespace()
                        .any(|w| matches!(w, "$q" | "Q" | "A" | "method"))
                        && (!out.tmp_exists("user.cl")
                            || !out
                                .read_tmp("user.cl")
                                .lines()
                                .any(|line| line.trim() == if generated { "(make)" } else { form }))
                } else {
                    out.read_tmp("user.cl") == source && !out.tmp_exists("user")
                };
                eprintln!(
                    "DN8 {mode} generated={generated} {form}: refusal={refusal} absent={absent}"
                );
                if out.status.code() != Some(if mode == "repl" { 0 } else { 1 })
                    || !refusal
                    || !absent
                {
                    failures.push(format!("DN8 {mode} generated={generated} {form}: refusal={refusal} absent={absent}\n{text}"));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

// spec: spec/05-definitions.md §5.2.1 — a readable lowercase type name keeps the ordinary case-rule diagnostic (DN8 control).
#[test]
fn s130_dn8_readable_lowercase_type_keeps_case_diagnostic() {
    for mode in ["run", "link", "repl"] {
        let cr = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .expects_exit_without_reading_stdin();
        let source = "(deftype q A)\n(defn main [] (primitives/pure 7))\n";
        let out = match mode {
            "run" => cr.user(source).run("user.cl").output(),
            "link" => cr.user(source).link("user.cl").output(),
            _ => cr.stdin("(deftype q A)\n/quit\n").output(),
        };
        let text = format!("{}{}", out.stdout, out.stderr);
        assert!(
            out.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                && text.contains("expected type name or (Name params...)")
                && !text.contains("not a valid name"),
            "{mode}: {text}"
        );
    }
}
