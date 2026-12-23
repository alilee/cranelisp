// REPL experience — slash-command dispatch, prompt/banner/line-editor, and the
// shared resolution/referer toolbox (the bottom layer all siblings depend on).
// The introspection-display formatter (`format.rs`), the `/search` UI
// (`search.rs`), and the `handle_*` command battery (`commands.rs`) are sibling
// submodules. Cut per `design/int/int.md` §3.3 (S110, FIXME 0606);
// pure relocation, behaviour-invariant.

pub(crate) mod commands;
pub(crate) mod format;
pub(crate) mod format_type;
pub(crate) mod search;

pub(crate) use std::io::Write;

pub(crate) use cranelisp_types::{
    Binding, CallableOrigin, CranelispError, Decl, ErrorLocation, FQSymbol, FQTraitName,
    FQTypeName, MacroClause, MacroParam, ModuleFullPath, OverloadArm, Scheme, Sexp, Span, Symbol,
    TraitName, Type, TypeName, TypeRecord, View,
};

pub(crate) use crate::code::Code;
#[cfg(test)]
pub(crate) use crate::code::SessionSymbolTable;
pub(crate) use crate::display::format_type_qualified;
use crate::session_v4::{Asked, FailureCause};
pub(crate) use crate::session_v4::{
    CommandResult, CompilerSession, EvalResult, Introspection, ReadOnlyMacroResolver,
    SymbolCategory, intrinsic_type_from_name, is_comment_only, parens_balanced,
};
pub(crate) use crate::styled::{Role, StyledDoc, render};
use format_type::*;

/// Resolve one terminal candidate while retaining its canonical storage key —
/// the single-answer walk behind `lookup_with_prelude_fallback`. A local
/// spelling such as `+` may resolve to `Num.+`, so reducing the result back to
/// `(binding, module)` would lose the key a keyed reader needs.
fn resolve_unique_terminal_with_key(
    tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    name: &str,
    public_only: bool,
) -> Option<(Binding<crate::code::Code>, FQSymbol)> {
    let source = {
        let table = tables.get(module)?;
        let mut candidates = table
            .name_candidates(&Symbol::from(name))
            .into_iter()
            .filter(|candidate| {
                !public_only || candidate.visibility == cranelisp_types::Visibility::Public
            });
        let candidate = candidates.next()?;
        if candidates.next().is_some() {
            return None;
        }
        candidate.source
    };
    let binding = tables
        .get(&source.module)?
        .get(source.symbol.as_ref())?
        .clone();
    Some((binding, source))
}

/// Whether a candidate query consults the root `""` table when module scope
/// yields nothing.
///
/// Special-form metadata lives at root (Principle 17 amendment, FIXME 0193) and
/// a special form is not a module-scope candidate, so the tier is a miss-only
/// tail: the introspection commands need it to describe `if`/`match`
/// (FIXME 0338), while the value display must not resolve there — a bare
/// special-form name is not a value and falls through to its caller's miss arm.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpecialFormTail {
    Consulted,
    Skipped,
}

// ---------------------------------------------------------------------------
// Slash command types + top-level display free functions (relocated)
// ---------------------------------------------------------------------------

/// Parsed REPL slash command.
#[allow(dead_code)] // Not all variants dispatched yet — ported incrementally.
pub(crate) enum ReplCommand<'a> {
    Help,
    Quit,
    Sig(&'a str),
    Doc(&'a str),
    Type(&'a str),
    Info(&'a str),
    List(&'a str),
    Mem(&'a str),
    Time(&'a str),
    Expand(&'a str),
    Imports(&'a str),
    Exports(&'a str),
    Source(&'a str),
    SexpCmd(&'a str),
    Ast(&'a str),
    Clif(&'a str),
    Disasm(&'a str),
    Mod(&'a str),
    RunTests(&'a str),
    RunAllTests,
    /// `/platform-schema <name>` — print the compiler-generated schema artifact
    /// for a loaded platform (platform-interface.md §5.5.1 / §6.0). A thin
    /// caller of the backend schema generator over the loaded platform's tables.
    PlatformSchema(&'a str),
    Reset,
    Sh(&'a str),
    /// `/ask <text>` — the embedded-agent escape hatch (repl/spec.md §17.1,
    /// design/int/agent.md §2.3). Registered in BOTH builds so the parser table
    /// is identical (so `/ask` is always recognised-not-unknown); the *dispatch
    /// body* is feature-split — agent-ON routes to `agent_turn`, agent-OFF prints
    /// "agent not built in".
    Ask(&'a str),
    /// `/refs <sym>` — reverse-query: definitions whose body references `<sym>`
    /// (repl/spec.md §17.6.1, agent.md §9). LLM-free, default build, unconditional.
    Refs(&'a str),
    /// `/tests-for <sym>` — reverse-query restricted to test functions
    /// (repl/spec.md §17.6.2, agent.md §9). LLM-free, default build, unconditional.
    TestsFor(&'a str),
    /// `/syntax [<topic>]` — the topic-indexed core-language cheat-sheet
    /// (repl/spec.md §17.17, agent.md §22). Bare → the topic-name index;
    /// `<topic>` → that topic's content; unknown → re-list the index (never a
    /// dead end). UNCONDITIONAL (default build) — not feature-gated; the static
    /// cheat-sheet asset is LLM-free. The agent *pull* of it rides the `agent`
    /// feature (the allowlist row), but the command is always present.
    Syntax(&'a str),
    /// `/context <path>` — debug: dump the assembled agent request (exactly what
    /// `agent_turn` would send to the model) to `<path>` as readable text
    /// (repl/spec.md §17). Registered in BOTH builds so the parser table is
    /// identical; the dispatch body is feature-split — agent-ON serializes the
    /// live `assemble_request` (no API call, works dormant), agent-OFF prints
    /// "agent not built in". Human-invoked debug only — NOT in the pull allowlist
    /// (it writes a file; the agent can never issue it).
    Context(&'a str),
    /// `/search <query>` — Pillar-3 importable-symbol search (repl/spec.md
    /// §17.19, agent.md §25). A NORMAL default-build session facility (NOT
    /// agent-gated): searches symbols reachable-but-unimported (lib-path ∪
    /// project-root) by name OR scheme, exact OR partial. Also reached by the
    /// agent via the ordinary read-only pull (`src/agent/pull.rs` ALLOWLIST).
    Search(&'a str),
    Unknown(&'a str),
}

/// Sentinel string returned by /quit to signal the REPL loop to exit.
pub const QUIT_SENTINEL: &str = "\x00QUIT";

/// Parse a slash command from trimmed input.
pub(crate) fn parse_slash_command(input: &str) -> Option<ReplCommand<'_>> {
    if !input.starts_with('/') {
        return None;
    }

    let (cmd, arg) = match input.split_once(char::is_whitespace) {
        Some((c, a)) => (c, a.trim()),
        None => (input, ""),
    };

    Some(match cmd {
        "/help" | "/h" => ReplCommand::Help,
        "/quit" | "/q" => ReplCommand::Quit,
        "/sig" | "/s" => ReplCommand::Sig(arg),
        "/doc" | "/d" => ReplCommand::Doc(arg),
        "/type" | "/t" => ReplCommand::Type(arg),
        "/info" | "/i" => ReplCommand::Info(arg),
        "/list" | "/l" => ReplCommand::List(arg),
        "/mem" | "/m" => ReplCommand::Mem(arg),
        "/time" => ReplCommand::Time(arg),
        "/expand" | "/e" => ReplCommand::Expand(arg),
        "/imports" => ReplCommand::Imports(arg),
        "/exports" => ReplCommand::Exports(arg),
        "/source" => ReplCommand::Source(arg),
        "/sexp" => ReplCommand::SexpCmd(arg),
        "/ast" => ReplCommand::Ast(arg),
        "/clif" => ReplCommand::Clif(arg),
        "/disasm" => ReplCommand::Disasm(arg),
        "/mod" => ReplCommand::Mod(arg),
        "/run-tests" | "/rt" => ReplCommand::RunTests(arg),
        "/run-all-tests" => ReplCommand::RunAllTests,
        "/platform-schema" => ReplCommand::PlatformSchema(arg),
        "/reset" => ReplCommand::Reset,
        "/sh" => ReplCommand::Sh(arg),
        "/ask" => ReplCommand::Ask(arg),
        "/refs" => ReplCommand::Refs(arg),
        "/tests-for" => ReplCommand::TestsFor(arg),
        "/syntax" => ReplCommand::Syntax(arg),
        "/context" => ReplCommand::Context(arg),
        "/search" => ReplCommand::Search(arg),
        _ => ReplCommand::Unknown(cmd),
    })
}

/// Print the /help command output to a writer.
pub(crate) fn print_help(stdout: &mut impl Write) {
    let _ = writeln!(stdout, "Available commands:");
    let _ = writeln!(stdout, "  /help (/h)          Show this help");
    let _ = writeln!(stdout, "  /quit (/q)          Exit REPL");
    let _ = writeln!(stdout, "  /sig (/s) NAME      Show type signature");
    let _ = writeln!(stdout, "  /doc (/d) NAME      Show docstring");
    let _ = writeln!(stdout, "  /type (/t) EXPR     Show type without evaluating");
    let _ = writeln!(stdout, "  /info (/i) NAME     Show full details");
    let _ = writeln!(stdout, "  /source NAME        Show original source text");
    let _ = writeln!(stdout, "  /sexp NAME          Show parsed S-expression");
    let _ = writeln!(stdout, "  /ast NAME           Show AST");
    let _ = writeln!(stdout, "  /clif NAME          Show Cranelift IR");
    let _ = writeln!(
        stdout,
        "  /disasm NAME        Show disassembled native code"
    );
    let _ = writeln!(
        stdout,
        "  /list (/l) [FILTER] List symbols in current module"
    );
    let _ = writeln!(
        stdout,
        "  /mem (/m) [EXPR]    Show allocation statistics (with delta if EXPR given)"
    );
    let _ = writeln!(
        stdout,
        "  /time EXPR          Evaluate with timing breakdown"
    );
    let _ = writeln!(stdout, "  /expand (/e) FORM   Macro-expand a form");
    let _ = writeln!(
        stdout,
        "  /imports [MODULE]   Show imports and special forms"
    );
    let _ = writeln!(stdout, "  /exports MODULE     Show module's public symbols");
    let _ = writeln!(
        stdout,
        "  /mod [NAME]         Switch module namespace (default: user)"
    );
    let _ = writeln!(
        stdout,
        "  /run-tests (/rt) [MOD]  Run test-* functions (current module or named)"
    );
    let _ = writeln!(
        stdout,
        "  /run-all-tests      Run all tests in project modules"
    );
    let _ = writeln!(
        stdout,
        "  /platform-schema NAME  Print the generated layout schema for a loaded platform"
    );
    let _ = writeln!(
        stdout,
        "  /refs NAME          List definitions whose body references NAME"
    );
    let _ = writeln!(
        stdout,
        "  /tests-for NAME     List test functions that reference NAME"
    );
    let _ = writeln!(
        stdout,
        "  /syntax [TOPIC]     Core-language syntax cheat-sheet (bare lists topics)"
    );
    let _ = writeln!(
        stdout,
        "  /search QUERY       Find an importable symbol by name or type signature"
    );
    let _ = writeln!(
        stdout,
        "  /ask <text>         Ask the embedded agent (if built in)"
    );
    let _ = writeln!(
        stdout,
        "  /context <path>     Dump the assembled agent request to a file (debug; if built in)"
    );
    let _ = writeln!(stdout, "  /reset              (not yet available)");
    let _ = writeln!(stdout, "  /sh <cmd>       Run a shell command");
}

/// Run a shell command with stdout/stderr passed through directly.
///
/// Uses `.status()` instead of `.output()` so the child process inherits
/// stdout/stderr from the REPL process. This ensures E2E test harnesses
/// (which capture subprocess stdout) see the shell command output.
pub(crate) fn run_shell_command(cmd: &str, stdout: &mut impl Write) {
    if cmd.is_empty() {
        let _ = writeln!(stdout, "Usage: /sh <command>");
        return;
    }
    match std::process::Command::new("sh").arg("-c").arg(cmd).status() {
        Ok(status) => {
            if !status.success() {
                #[cfg(unix)]
                {
                    use std::os::unix::process::ExitStatusExt;
                    if let Some(sig) = status.signal() {
                        let _ = writeln!(stdout, "killed by signal: {sig}");
                        return;
                    }
                }
                if let Some(code) = status.code() {
                    let _ = writeln!(stdout, "exit status: {code}");
                }
            }
        }
        Err(e) => {
            let _ = writeln!(stdout, "error: {e}");
        }
    }
}

/// Whether a definition's stored body references `target` as a whole symbol
/// token (repl/spec.md §17.6, design/int/agent.md §9.2). Prefers a walk over
/// the stored `sexp` (precise — matches a `Symbol` node, not a substring);
/// falls back to a token-scan of the source text when no sexp is stored.
///
/// A qualified reference (`mod/target`) matches an unqualified `target` query
/// (the `/`-tail is compared), so `/refs grid-get` finds `solver/grid-get` uses.
fn body_references(record: &Introspection, target: &str) -> bool {
    if let Some(ref sexp) = record.sexp {
        return sexp_references(sexp, target);
    }
    if let Some(ref src) = record.source {
        return source_tokens_reference(src, target);
    }
    false
}

/// Walk a `Sexp` tree, returning true if any `Symbol` node names `target`
/// (bare or as the `/`-qualified tail).
fn sexp_references(sexp: &Sexp, target: &str) -> bool {
    match sexp {
        Sexp::Symbol(name, _, _) => symbol_token_matches(name, target),
        Sexp::List(items, _) | Sexp::Bracket(items, _) => {
            items.iter().any(|s| sexp_references(s, target))
        }
        _ => false,
    }
}

/// Token-scan a source string for `target` as a whole symbol token. A token is
/// a maximal run of non-delimiter chars (delimiters: whitespace, parens,
/// brackets, quotes). Comments (`;` to end of line) and string literals are
/// skipped so a mention inside a comment or string is not a reference.
fn source_tokens_reference(src: &str, target: &str) -> bool {
    let mut token = String::new();
    let mut in_string = false;
    let mut in_comment = false;
    let mut prev = '\0';
    let flush = |token: &mut String, target: &str| -> bool {
        let hit = !token.is_empty() && symbol_token_matches(token, target);
        token.clear();
        hit
    };
    for ch in src.chars() {
        if in_comment {
            if ch == '\n' {
                in_comment = false;
            }
            prev = ch;
            continue;
        }
        if in_string {
            if ch == '"' && prev != '\\' {
                in_string = false;
            }
            prev = ch;
            continue;
        }
        match ch {
            ';' => {
                if flush(&mut token, target) {
                    return true;
                }
                in_comment = true;
            }
            '"' => {
                if flush(&mut token, target) {
                    return true;
                }
                in_string = true;
            }
            c if c.is_whitespace() || c == '(' || c == ')' || c == '[' || c == ']' => {
                if flush(&mut token, target) {
                    return true;
                }
            }
            c => token.push(c),
        }
        prev = ch;
    }
    flush(&mut token, target)
}

/// Whether a symbol token names `target` — exact match, or the `/`-qualified
/// tail of a module-qualified reference (`mod/target`).
fn symbol_token_matches(token: &str, target: &str) -> bool {
    token == target || token.rsplit_once('/').map(|(_, tail)| tail) == Some(target)
}

/// Whether a symbol name reads as an operator (non-alphabetic leading char).
/// Operators (`+`, `-`, `<=`, `!=`, …) sort before, and never share a row with,
/// alphabetic names (repl/spec.md §3.3 L2).
fn is_operator_name(name: &str) -> bool {
    name.chars()
        .next()
        .map(|c| !c.is_alphabetic())
        .unwrap_or(true)
}

/// Where a slash command runs the program's code, which a locked session and
/// a held module refuse (`design/int/repl-lifecycle.md` §1.3.1, Turn
/// admission).
enum CodeRun {
    /// Compiling and expanding are not running: `/type` and `/expand` stay
    /// available.
    NoCode,
    /// The current module and what it reaches, as a code turn's code.
    CurrentModule,
    /// Every loaded module.
    EveryLoadedModule,
}

/// Classify `command` by the code it runs. The match has no wildcard arm, so a
/// new command cannot compile unclassified.
fn code_run(command: &ReplCommand<'_>) -> CodeRun {
    match command {
        ReplCommand::Time(expr) | ReplCommand::Mem(expr) if expr.trim().is_empty() => {
            CodeRun::NoCode
        }
        ReplCommand::Time(_) | ReplCommand::Mem(_) | ReplCommand::RunTests(_) => {
            CodeRun::CurrentModule
        }
        ReplCommand::RunAllTests => CodeRun::EveryLoadedModule,
        ReplCommand::Help
        | ReplCommand::Quit
        | ReplCommand::Sig(_)
        | ReplCommand::Doc(_)
        | ReplCommand::Type(_)
        | ReplCommand::Info(_)
        | ReplCommand::List(_)
        | ReplCommand::Expand(_)
        | ReplCommand::Imports(_)
        | ReplCommand::Exports(_)
        | ReplCommand::Source(_)
        | ReplCommand::SexpCmd(_)
        | ReplCommand::Ast(_)
        | ReplCommand::Clif(_)
        | ReplCommand::Disasm(_)
        | ReplCommand::Mod(_)
        | ReplCommand::PlatformSchema(_)
        | ReplCommand::Reset
        | ReplCommand::Sh(_)
        | ReplCommand::Ask(_)
        | ReplCommand::Refs(_)
        | ReplCommand::TestsFor(_)
        | ReplCommand::Syntax(_)
        | ReplCommand::Context(_)
        | ReplCommand::Search(_)
        | ReplCommand::Unknown(_) => CodeRun::NoCode,
    }
}

/// Whether `text` is one or more `mod` forms that are saves and nothing else:
/// each has a body, or `changes` a child's visibility.
pub(crate) fn is_saved_mods_alone(text: &str, changes: &dyn Fn(&Sexp) -> bool) -> bool {
    let Ok(forms) = cranelisp_frontend::parse(text) else {
        return false;
    };
    !forms.is_empty()
        && forms.iter().all(|form| {
            matches!(form, Sexp::List(items, _) if items.len() > 2
                && matches!(&items[0], Sexp::Symbol(head, _, _) if head == "mod" || head == "mod-")
                && matches!(&items[1], Sexp::Symbol(..)))
                || changes(form)
        })
}

impl CompilerSession {
    // -- REPL eval and command dispatch (pipeline-v4.md §6) --

    /// Process REPL slash commands and blank/comment detection.
    ///
    /// Returns `Nothing` for blank/comment lines and side-effect commands,
    /// `Final` for commands that produce display output, `Compile` for
    /// source text that should be compiled via `eval()`.
    pub fn process_commands(&mut self, src: &str, stdout: &mut impl Write) -> CommandResult {
        let trimmed = src.trim();

        // Blank or comment-only.
        if trimmed.is_empty() || is_comment_only(trimmed) {
            return CommandResult::Nothing;
        }

        // Slash commands. Those that run the program's code are refused like
        // any code turn, while the session is locked or beside a held module.
        if let Some(cmd) = parse_slash_command(trimmed) {
            let refusal = match code_run(&cmd) {
                CodeRun::NoCode => None,
                CodeRun::CurrentModule => self
                    .session_lock_refusal()
                    .or_else(|| self.ancestor_held_refusal()),
                CodeRun::EveryLoadedModule => self
                    .session_lock_refusal()
                    .or_else(|| self.ancestor_held_refusal_of_every_module()),
            };
            return match refusal {
                Some(refusal) => CommandResult::Final(refusal),
                None => self.dispatch_command(cmd, stdout),
            };
        }

        // Special form feedback (bare special form names).
        if let Some(display) = self.special_form_feedback(trimmed) {
            return CommandResult::Final(display);
        }

        // The session lock (§14.5): every code turn is refused, whatever the
        // current module, leaving the session and every file unchanged. A turn
        // of `mod` forms that are saves alone is admitted, and saves are still
        // recompiled (`design/int/s130-src-defects.md` §35, *A typed form*).
        let changes = |form: &Sexp| self.visibility_changed_by(form).is_some();
        if let Some(refusal) = self.session_lock_refusal()
            && !is_saved_mods_alone(trimmed, &changes)
        {
            return CommandResult::Final(refusal);
        }
        if let Some(refusal) = self.ancestor_held_refusal() {
            return CommandResult::Final(refusal);
        }

        // Source text to compile.
        CommandResult::Compile(trimmed.to_string())
    }

    /// The refusal of a code turn while the session is locked
    /// (`design/int/repl-lifecycle.md` §1.3.1, Refusal): the file of each
    /// module standing failed, in the failed set's order, with its cause's
    /// remedy. `None` when the session is not locked.
    pub(crate) fn session_lock_refusal(&self) -> Option<String> {
        if !self.is_locked() {
            return None;
        }
        let mut refusal =
            String::from("Cannot evaluate: the session is locked while these files have errors:");
        for (module, failed) in &self.failed_modules {
            let in_file = || crate::session_v4::file_display_name(&failed.file, module).to_string();
            let unsaved = || crate::session_v4::unsaved_display_name(module);
            let (name, remedy) = match &failed.cause {
                FailureCause::FailedSource => (
                    in_file(),
                    "does not compile; fix it and save a version that compiles".to_string(),
                ),
                FailureCause::Missing {
                    module: missing,
                    file,
                    asked,
                } => {
                    use crate::scheduler::RequestKind;
                    let name = |file: &std::path::Path| {
                        file.file_name()
                            .map_or_else(String::new, |n| n.to_string_lossy().into_owned())
                    };
                    let (asks, form) = match asked {
                        Asked::StillImportedBy(asker) => {
                            let asks = format!("is missing and still imported by {}", name(asker));
                            (asks, "import")
                        }
                        Asked::By(kind) => {
                            let (asks, form) = match kind {
                                RequestKind::Import => (format!("imports {missing}"), "import"),
                                RequestKind::Export => (format!("exports {missing}"), "export"),
                                RequestKind::Mount(alias) => {
                                    (format!("mounts {missing} as {alias}"), "mount")
                                }
                                RequestKind::Child(child) => {
                                    (format!("declares `(mod {child})`"), "declaration")
                                }
                                RequestKind::Reference => {
                                    (format!("refers to {missing}"), "reference")
                                }
                            };
                            (
                                format!("{asks}, whose file {} is missing", name(file)),
                                form,
                            )
                        }
                    };
                    (in_file(), format!("{asks}; make it, or remove the {form}"))
                }
                FailureCause::Cycle(cycle) => {
                    let mut files: Vec<String> = Vec::new();
                    for member in cycle {
                        let file = self.source_file_of(member);
                        let name = crate::session_v4::file_display_name(&file, member).to_string();
                        if !files.contains(&name) {
                            files.push(name);
                        }
                    }
                    let path = crate::scheduler::CycleError {
                        cycle: cycle.clone(),
                    }
                    .render();
                    (
                        in_file(),
                        format!(
                            "is on the cycle {path}, which cannot compile; save {} so that the \
                             cycle is gone",
                            files.join(" or ")
                        ),
                    )
                }
                FailureCause::RestartRequired(type_name) => (
                    in_file(),
                    format!(
                        "changes the structure of type {type_name}, which takes effect only \
                         after a restart; restart the REPL, or save the live structure"
                    ),
                ),
                FailureCause::Undeclared(undeclared) => (in_file(), undeclared.remedy()),
                FailureCause::Unsaved(saves) => {
                    let saves = saves.join(" and ");
                    (
                        unsaved(),
                        format!(
                            "does not compile against the saved {saves}; save {saves} so that it \
                             does, or restart, which discards what was not saved"
                        ),
                    )
                }
                FailureCause::SourceUnavailable(reason) => (
                    unsaved(),
                    format!(
                        "its source is not available ({reason}), so no save can bring it back; \
                         restart, which discards what was not saved"
                    ),
                ),
            };
            refusal.push_str(&format!("\n  {name} — {remedy}"));
        }
        Some(refusal)
    }

    /// Dispatch a parsed slash command, returning a `CommandResult`.
    pub(crate) fn dispatch_command(
        &mut self,
        cmd: ReplCommand<'_>,
        stdout: &mut impl Write,
    ) -> CommandResult {
        match cmd {
            ReplCommand::Help => {
                print_help(stdout);
                CommandResult::Nothing
            }
            ReplCommand::Quit => CommandResult::Quit,
            ReplCommand::Sig(name) => {
                let output = self.handle_sig(name);
                CommandResult::Final(output)
            }
            ReplCommand::Doc(name) => {
                let output = self.handle_doc(name);
                CommandResult::Final(output)
            }
            ReplCommand::List(filter) => {
                let output = self.handle_list(filter);
                CommandResult::Final(output)
            }
            ReplCommand::Mod(name) => match self.handle_mod(name) {
                Some(commands::ModReport::Refused(refusal)) => {
                    CommandResult::Final(crate::style::error_line(&refusal))
                }
                Some(commands::ModReport::RecompileFailed(failure)) => {
                    CommandResult::Final(crate::style::repl_metadata_line(&failure))
                }
                None => CommandResult::Nothing,
            },
            ReplCommand::Source(name) => CommandResult::Final(self.handle_source(name)),
            ReplCommand::SexpCmd(name) => CommandResult::Final(self.handle_sexp_cmd(name)),
            ReplCommand::Ast(name) => CommandResult::Final(self.handle_ast(name)),
            ReplCommand::Clif(name) => CommandResult::Final(self.handle_clif(name)),
            ReplCommand::Disasm(name) => CommandResult::Final(self.handle_disasm(name)),
            ReplCommand::Info(name) => CommandResult::Final(self.handle_info(name)),
            ReplCommand::Type(expr) => CommandResult::Final(self.handle_type(expr)),
            ReplCommand::Imports(filter) => CommandResult::Final(self.handle_imports(filter)),
            ReplCommand::Exports(arg) => CommandResult::Final(self.handle_exports(arg)),
            ReplCommand::Expand(form) => CommandResult::Final(self.handle_expand(form)),
            ReplCommand::Time(expr) => CommandResult::Final(self.handle_time(expr)),
            ReplCommand::Mem(expr) => CommandResult::Final(self.handle_mem(expr)),
            ReplCommand::Sh(cmd) => {
                run_shell_command(cmd, stdout);
                self.compare_recorded_sources_at_next_poll();
                CommandResult::Nothing
            }
            ReplCommand::Ask(text) => {
                // The variant + parse arm are unconditional (the parser table is
                // identical in both builds); the dispatch BODY is feature-split.
                // repl/spec.md §17.1, design/int/agent.md §2.3.
                #[cfg(feature = "agent")]
                {
                    // The REPL loop (`main.rs`) intercepts `/ask` BEFORE
                    // `process_commands` (feature-on) so the Build confirm-gate
                    // gets the stdin consent line-reader (§15.2). This arm is the
                    // fallback for any other caller reaching `/ask` through
                    // dispatch directly — it has no stdin source, so the gate
                    // declines by default (`NoConsent`).
                    let mut consent = crate::agent::types::NoConsent;
                    self.agent_turn(text, stdout, &mut consent);
                    CommandResult::Nothing
                }
                #[cfg(not(feature = "agent"))]
                {
                    let _ = text;
                    CommandResult::Final(
                        "agent not built in (rebuild with --features agent)".to_string(),
                    )
                }
            }
            ReplCommand::Refs(sym) => CommandResult::Final(self.handle_refs(sym)),
            ReplCommand::TestsFor(sym) => CommandResult::Final(self.handle_tests_for(sym)),
            ReplCommand::Syntax(topic) => {
                // Deterministic curated output (repl/spec.md §17.17.2) — a free
                // fn over the static cheat-sheet, NOT agent prose (no `▌` frame)
                // and NOT styled (the plain-text asset carries no ANSI, so it
                // degrades cleanly under --no-color with no new style role).
                CommandResult::Final(crate::syntax::handle_syntax(topic))
            }
            ReplCommand::Context(path) => {
                // The variant + parse arm are unconditional (identical parser
                // table); the dispatch BODY is feature-split. Agent-ON dumps the
                // assembled request (no API call — works dormant). Agent-OFF
                // mirrors `/ask`. repl/spec.md §17.
                #[cfg(feature = "agent")]
                {
                    CommandResult::Final(self.handle_context(path))
                }
                #[cfg(not(feature = "agent"))]
                {
                    let _ = path;
                    CommandResult::Final(
                        "agent not built in (rebuild with --features agent)".to_string(),
                    )
                }
            }
            ReplCommand::Search(query) => CommandResult::Final(self.handle_search(query)),
            ReplCommand::Unknown(cmd) => CommandResult::Final(format!(
                "error: unknown command '{cmd}'. Type /help for available commands."
            )),
            ReplCommand::RunTests(arg) => CommandResult::Final(self.handle_run_tests(arg)),
            ReplCommand::RunAllTests => CommandResult::Final(self.handle_run_all_tests()),
            ReplCommand::PlatformSchema(name) => {
                CommandResult::Final(self.handle_platform_schema(name))
            }
            ReplCommand::Reset => {
                // Clear file watcher state so stale watches don't persist. The
                // failed set is untouched: only a reload releases a module.
                if let Some(ref mut w) = self.watcher {
                    w.clear_all();
                }
                CommandResult::Final("command not yet available in v4 REPL".to_string())
            }
        }
    }

    // -- Slash command handlers (subset for initial implementation) --

    /// Every in-scope canonical candidate for `name`, ordered by canonical
    /// `FQSymbol` — THE lookup behind bare-symbol display, `/sig`, `/info` and
    /// `/doc` (`repl/spec/04-self-documentation.md` §4.1.11,
    /// `repl/spec/03-slash-commands.md` §3.8; `design/int/int.md` §3.3).
    ///
    /// Bare and module-qualified spellings alike go to
    /// `ResolutionScope::resolve_candidates` over the committed first hop,
    /// built by the same `expander::committed_scope` macro recognition uses.
    /// Asking for the whole SET is what makes silence at introspection
    /// structural rather than a rule to obey: only `resolve`/`resolve_macro_head`
    /// mint `ResolveError::Ambiguous`, and terminal deduplication — one
    /// declaration reached two ways is one candidate — is the primitive's.
    ///
    /// A resolution refusal is the empty set: not found, `PrivateInaccessible`
    /// and `QualifiedModuleUnknown` all leave each surface falling through
    /// exactly where the single-answer walk returned `None`, so the mode-uniform
    /// §8.7.3 error and the FQ-autoload load-and-retry keep today's behaviour.
    ///
    /// The order is a function of the set, not of arrival: §3.8 binds `/sig` to
    /// bare lookup byte-for-byte, and the resolver returns current-module
    /// candidates before prelude ones.
    pub(crate) fn resolve_candidates(&self, name: &str, tail: SpecialFormTail) -> Vec<FQSymbol> {
        let module = self.current_module_path();
        let mut canonical =
            match crate::expander::committed_view(&self.shared.symbol_tables, &module) {
                Some(table) => {
                    let view: View<'_, Code, ()> = View::single(&table);
                    let prelude = ModuleFullPath::from(crate::expander::PRELUDE_MODULE);
                    crate::expander::committed_scope(
                        &self.shared.symbol_tables,
                        &self.shared.module_aliases,
                        &self.shared.prelude_fallback,
                        &module,
                        &view,
                        &prelude,
                    )
                    .resolve_candidates(name, Span::SYNTHETIC)
                    .map(|candidates| {
                        candidates
                            .into_iter()
                            .map(|resolved| resolved.canonical)
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_default()
                }
                None => Vec::new(),
            };
        if canonical.is_empty()
            && tail == SpecialFormTail::Consulted
            && self.lookup_special_form(name).is_some()
        {
            canonical.push(FQSymbol {
                module: ModuleFullPath::from(""),
                symbol: Symbol::from(name),
            });
        }
        canonical.sort();
        canonical
    }

    /// The terminal declaration stored at a canonical identity.
    ///
    /// Display reads a candidate THROUGH this direct probe instead of
    /// re-resolving the written spelling; a second resolver at a display seam
    /// answers with a tier winner (Principles 7, 24;
    /// `crates/cranelisp-types/AGENTS.md` §"Resolution primitive traps").
    pub(crate) fn entry_at(&self, symbol: &FQSymbol) -> Option<Binding<Code>> {
        self.shared
            .symbol_tables
            .get(&symbol.module)?
            .get(symbol.symbol.as_ref())
            .cloned()
    }

    /// S78 §2.7.6 — the single-answer tier-first lookup: current module →
    /// prelude (bit-gated) → root `""`, returning the terminal entry and the
    /// home its unique candidate names.
    ///
    /// It returns the current module's unique candidate BEFORE the prelude hop
    /// and refuses only on a collision within one table, so for a spelling whose
    /// candidates span tiers it answers the tier winner. That makes it unfit for
    /// the §4.1.11 display rule — `resolve_candidates` is the display path.
    /// Three remaining callers ask MEMBERSHIP (is this spelling in scope?):
    /// `/search`'s `is_already_in_scope`, `symbol_is_bound` behind `/refs` and
    /// `/tests-for`, and the agent's harvest. Two render from its answer:
    /// `/search`'s `exact_in_scope_hit` and the §1.5.1 nullary-constructor value
    /// display. `design/int/int.md` §3.3 records that as the accepted residual.
    pub(crate) fn lookup_with_prelude_fallback(
        &self,
        name: &str,
    ) -> Option<(Binding<Code>, ModuleFullPath)> {
        self.lookup_with_prelude_fallback_opt(name, true)
    }

    /// Core of the prelude-fallback lookup (S87 §4 dedup, Principle 7).
    ///
    /// Walks current module → prelude (bit-gated, `current != prelude`) → root
    /// `""` and returns the first hit + the module it resolved in. The `root`
    /// flag controls the final tier:
    ///
    /// - `root: true` — also consult the root `""` table (special-form metadata
    ///   lives there), so the membership predicates see special forms too
    ///   (current → prelude → root).
    /// - `root: false` — stop after the prelude hop (current → prelude only, NO
    ///   root tier), the two-tier reach the §1.5.1 value display needs: a bare
    ///   special-form name (`if`/`match`) must NOT resolve there — it falls
    ///   through to the caller's `None` arm. `SpecialFormTail` is the same
    ///   choice on the candidate query.
    pub(crate) fn lookup_with_prelude_fallback_opt(
        &self,
        name: &str,
        root: bool,
    ) -> Option<(Binding<Code>, ModuleFullPath)> {
        self.lookup_with_prelude_fallback_resolved_opt(name, root)
            .map(|(binding, canonical)| (binding, canonical.module))
    }

    /// Candidate lookup retaining the terminal storage identity. The binding
    /// and canonical key travel together so a caller never has to re-resolve a
    /// potentially ambiguous local spelling later.
    pub(crate) fn lookup_with_prelude_fallback_resolved_opt(
        &self,
        name: &str,
        root: bool,
    ) -> Option<(Binding<Code>, FQSymbol)> {
        let module = self.current_module_path();
        if let Some(resolved) =
            resolve_unique_terminal_with_key(&self.shared.symbol_tables, &module, name, false)
        {
            return Some(resolved);
        }
        let prelude_path = ModuleFullPath::from("prelude");
        // Prelude outer-scope hop (S78 §2.7) — a bare prelude-provided name not
        // in the current inner table resolves through prelude's own table when
        // the per-module fallback bit is ON.
        if module != prelude_path {
            let on = self
                .shared
                .prelude_fallback
                .get(&module)
                .map(|b| *b)
                .unwrap_or(false);
            // The prelude provides only its PUBLIC names (spec §8.8.1: the
            // implicit prelude is `(import [prelude [*]])`, and `*` brings only
            // public names). A PRIVATE prelude head is not in scope through the
            // fallback — resolution never resolves it, so the display /
            // enumeration classifiers that inherit this seam must not classify
            // it "in scope" either (worst at `/search`'s "already in scope — no
            // import needed"). A private head falls through: to the root `""`
            // tier when `root`, else `None`.
            if on
                && let Some(resolved) = resolve_unique_terminal_with_key(
                    &self.shared.symbol_tables,
                    &prelude_path,
                    name,
                    true,
                )
            {
                return Some(resolved);
            }
        }
        if !root {
            return None;
        }
        // Root `""` tier — special-form metadata lives here (Principle 17
        // amendment, FIXME 0193). Falling back to root lets `/info`/`/sig`
        // resolve special forms (`if`/`match`/`trace`/…) instead of returning
        // `unknown symbol` (FIXME 0338). Always consulted — special forms are
        // global, independent of the prelude bit.
        let root_path = ModuleFullPath::from("");
        if module != root_path
            && let Some((entry, home)) = cranelisp_types::resolve_terminal_entry_and_home(
                &self.shared.symbol_tables,
                &root_path,
                name,
            )
        {
            return Some((
                entry,
                FQSymbol {
                    module: home,
                    symbol: Symbol::from(name),
                },
            ));
        }
        None
    }

    /// Resolve an introspection-command argument that may be a bare name or a
    /// module-qualified `module/name` (§3.8/§3.6/§17.6.1; FIXME 0487) to its
    /// home module + bare symbol. A `/`-qualified qualifier is alias-substituted
    /// (§8.6.6 longest-prefix, the same substitution the FQ-autoload boundary
    /// uses); a bare argument keeps the current REPL module as its home.
    ///
    /// This is the single argument-shape authority shared across `/sig`,
    /// `/info`, `/source`, `/sexp`, `/clif`, and `/refs` — an FQ name the REPL
    /// prints MUST be pasteable into every introspection command (0487).
    ///
    /// `None` when the qualifier is `super` in a top-level module: the
    /// argument names no module (spec §8.3.8), so no table is consulted.
    pub(crate) fn resolve_symbol_arg(&self, name: &str) -> Option<(ModuleFullPath, String)> {
        match name.rsplit_once('/') {
            Some((module_part, bare)) => {
                let resolved = cranelisp_types::substitute_module_alias(
                    &self.shared.module_aliases,
                    &self.current_module_path(),
                    &ModuleFullPath::from(module_part),
                )?;
                Some((resolved, bare.to_string()))
            }
            None => Some((self.current_module_path(), name.to_string())),
        }
    }

    /// Look up introspection data for a symbol name — bare (current module) or
    /// module-qualified (§17.6.1 / FIXME 0487: `/source`, `/sexp`, `/clif`
    /// accept the FQ names the reports print). A bare name keeps the
    /// current-module home, so bare-name behaviour is unchanged.
    pub(crate) fn get_introspection(
        &self,
        name: &str,
    ) -> Option<dashmap::mapref::one::Ref<'_, FQSymbol, Introspection>> {
        self.introspection_at(&self.introspection_key(name)?)
    }

    /// The identity a written introspection argument names: its alias-resolved
    /// home and bare name. A reader that needs both the record and other state
    /// at that identity (`/disasm`'s live code) resolves it once here.
    /// `None` when the argument names no module (`resolve_symbol_arg`).
    pub(crate) fn introspection_key(&self, name: &str) -> Option<FQSymbol> {
        let (module, bare) = self.resolve_symbol_arg(name)?;
        Some(FQSymbol {
            module,
            symbol: Symbol::from(bare),
        })
    }

    /// The type a written type expression denotes in the current module,
    /// resolved as a `:Type` annotation is; `None` when it does not parse or
    /// resolve.
    pub(crate) fn written_type(&self, source: &str) -> Option<Type> {
        let expr = cranelisp_frontend::parse_type_expr(source).ok()?;
        let module = self.current_module_path();
        let mut ctx = cranelisp_typecheck::SymbolTableAccess::live(
            &self.shared.symbol_tables,
            module.clone(),
        );
        cranelisp_typecheck::check_type_expr(
            &expr,
            &mut ctx,
            &self.shared.symbol_tables,
            &self.shared.module_aliases,
            &self.shared.prelude_fallback,
            &module,
            Span::SYNTHETIC,
        )
        .ok()
    }

    /// The introspection record at a canonical identity — the keyed read
    /// `/info` uses per candidate, and the one `get_introspection` resolves a
    /// written spelling into.
    pub(crate) fn introspection_at(
        &self,
        symbol: &FQSymbol,
    ) -> Option<dashmap::mapref::one::Ref<'_, FQSymbol, Introspection>> {
        self.shared
            .introspection
            .as_ref()
            .and_then(|records| records.get(symbol))
    }

    /// Check if input is a bare special form name (for feedback display).
    ///
    /// Sprint 67 hack-back (FIXME 0192 Residual Task 3 — REPL regression):
    /// special-form metadata lives in the root `""` module per Principle 17
    /// amendment (FIXME 0193). The earlier `current_symbol_table()` probe
    /// stopped seeing these entries when special forms moved out of `user`;
    /// route lookups via `lookup_special_form` which probes root.
    pub(crate) fn special_form_feedback(&self, input: &str) -> Option<String> {
        let trimmed = input.trim();
        // Must be a single bare word (no parens, no spaces).
        if trimmed.contains('(') || trimmed.contains(' ') || trimmed.starts_with('/') {
            return None;
        }
        let (scheme, desc) = self.lookup_special_form(trimmed)?;
        Some(format_special_form_display(trimmed, &scheme, &desc))
    }

    /// Look up a special form by name, probing the root `""` module where
    /// special-form metadata is registered (Principle 17 amendment per FIXME
    /// 0193). Returns the form's `(scheme, description)` — the scheme is the
    /// single source for the `:Type` prefix (FIXME 0338). `None` if `name` is
    /// not a known special form.
    pub fn lookup_special_form(&self, name: &str) -> Option<(Scheme, String)> {
        let root = ModuleFullPath::from("");
        let table = self.shared.symbol_tables.get(&root)?;
        match &table.get(name)?.declaration {
            Decl::SpecialForm(record) => Some((record.scheme.clone(), record.description.clone())),
            _ => None,
        }
    }

    // -- REPL display utilities (pipeline-v4.md §6) --

    /// Print the session banner and, after it, the agent state line
    /// (`repl/spec/00-cli-invocation.md` §0.6.1).
    pub fn print_banner(&self, stdout: &mut impl Write) {
        // §10.3 R13 (Prompt / Banner) — dim. Colour-off the bytes are unchanged.
        for line in [
            "cranelisp REPL — type /help for help".to_string(),
            self.agent_activation().banner_line(),
        ] {
            let _ = writeln!(stdout, "{}", render(&StyledDoc::span(Role::Prompt, line)));
        }
    }

    /// The agent's activation answer, recorded when the REPL enabled it.
    #[cfg(feature = "agent")]
    fn agent_activation(&self) -> crate::agent_activation::AgentActivation {
        match &self.agent {
            Some(state) => state.activation(),
            None => unreachable!("invariant: the REPL enables the agent before its banner"),
        }
    }

    /// The agent's activation answer in an agent-free build.
    #[cfg(not(feature = "agent"))]
    fn agent_activation(&self) -> crate::agent_activation::AgentActivation {
        crate::agent_activation::AgentActivation::NotBuiltIn
    }

    /// Current module name for prompt display.
    pub fn current_module_name(&self) -> String {
        self.current_module_path().to_string()
    }

    /// The REPL prompt string with timing info.
    /// Format: `{compile_ms}+{eval_ms}ms; {module}> `
    ///
    /// Used both by the non-TTY read loop (written to stdout) and by the TTY
    /// line editor (§10.8: passed to `readline`).
    ///
    /// R13 (§10.3) styling — DOCUMENTED DEFERRAL (Wave-D2, /dev): the prompt is
    /// left PLAIN (not routed through the R13 dim seam) because of rustyline
    /// prompt handling. This string is (a) passed verbatim to `rustyline::readline`
    /// on the TTY branch and (b) its byte length is the alignment width for
    /// `continuation_prompt_string`. Wrapping it in R13-dim SGR under colour-ON
    /// would inflate that `.len()` and mis-align the continuation `...`, and the
    /// interactive line-editor surface has NO e2e guard (§10.8 — arrow keys /
    /// cursor positioning are manually verified only), so a width regression here
    /// would ship unguarded. Styling the prompt cleanly requires also making the
    /// continuation width measure the ANSI-stripped length — a coupled change on an
    /// untestable surface, deferred rather than risked. Colour-OFF (the non-TTY
    /// harness) is unaffected: the prompt is already plain there.
    pub fn prompt_string(&self, compile_ms: u64, eval_ms: u64) -> String {
        let module = self.current_module_name();
        format!("{compile_ms}+{eval_ms}ms; {module}> ")
    }

    /// The continuation-prompt string (for multi-line input) — right-aligned
    /// `...` to the width of the normal prompt.
    pub fn continuation_prompt_string(&self, compile_ms: u64, eval_ms: u64) -> String {
        let prompt_len = self.prompt_string(compile_ms, eval_ms).len();
        format!("{:>width$}", "...", width = prompt_len)
    }

    /// Check if input has balanced parentheses.
    pub fn parens_balanced(&self, input: &str) -> bool {
        parens_balanced(input)
    }

    /// Pretty-print a form (eval result string) to stdout.
    pub fn pretty_print(&self, form: &str, stdout: &mut impl Write) {
        let _ = writeln!(stdout, "{form}");
    }
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::*;
    use crate::session_v4::{RunMode, SessionSettings};
    use cranelisp_types::{
        Binding, CallableArmDraft, CallableOrigin, CodegenBehaviour, Decl, DefnVariant, Expr,
        MacroClauseDraft, MacroParam, Realization, Sexp, TraitRecord, Visibility, WrittenTraitImpl,
    };
    use std::collections::HashMap as StdHashMap;
    pub(crate) fn session() -> CompilerSession {
        let tmp = tempfile::tempdir().unwrap();
        let settings = SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 1,
            run_mode: RunMode::Repl,
        };
        CompilerSession::new(settings, tmp.keep(), "user").expect("test session bootstrap")
    }
    pub(crate) fn int_fn_scheme() -> Scheme {
        Scheme {
            type_vars: vec![],
            constraints: StdHashMap::new(),
            ty: Type::Fn(vec![Type::Int], Box::new(Type::Int)),
        }
    }
    pub(crate) fn install_userfn(
        table: &mut SessionSymbolTable,
        name: &str,
        doc: Option<&str>,
        visibility: Visibility,
    ) -> Binding<Code> {
        install_userfn_with_callees(table, name, doc, visibility, Vec::new())
    }

    pub(crate) fn install_userfn_with_callees(
        table: &mut SessionSymbolTable,
        name: &str,
        doc: Option<&str>,
        visibility: Visibility,
        callees: Vec<cranelisp_types::FQSymbol>,
    ) -> Binding<Code> {
        let name = Symbol::from(name);
        let variant = DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
            span: Span::SYNTHETIC,
        };
        let view = cranelisp_types::MonoDefnVariant {
            name: name.clone(),
            params: vec![Symbol::from("x")],
            body: cranelisp_types::test_support::lenient_from_expr(
                &variant.body,
                &Default::default(),
                &Default::default(),
                &Default::default(),
            ),
            span: Span::SYNTHETIC,
            mode_summary: None,
        };
        table
            .install_concrete(
                name.clone(),
                int_fn_scheme(),
                vec![Symbol::from("x")],
                doc.map(str::to_owned),
                0,
                CallableOrigin::Plain,
                Realization::Body { view, code: None },
                Some(variant),
                callees,
                visibility,
            )
            .expect("user-function fixture installs");
        table
            .get(name.as_ref())
            .cloned()
            .expect("installed user-function fixture is readable")
    }

    pub(crate) fn install_macro_fixture(
        table: &mut SessionSymbolTable,
        name: &str,
        macro_sexp: Sexp,
        clauses: Vec<Vec<MacroParam>>,
        visibility: Visibility,
    ) -> Binding<Code> {
        let drafts = clauses
            .into_iter()
            .enumerate()
            .map(|(ordinal, params)| {
                let private_name = Symbol::from(format!("{name}__macro_clause{ordinal}"));
                let variant = DefnVariant {
                    params: Vec::new(),
                    body: Expr::IntLit {
                        value: 0,
                        span: Span::SYNTHETIC,
                        inferred_type: Some(Box::new(Type::Int)),
                    },
                    span: Span::SYNTHETIC,
                };
                let view = cranelisp_types::MonoDefnVariant {
                    name: private_name,
                    params: Vec::new(),
                    body: cranelisp_types::test_support::lenient_from_expr(
                        &variant.body,
                        &Default::default(),
                        &Default::default(),
                        &Default::default(),
                    ),
                    span: Span::SYNTHETIC,
                    mode_summary: None,
                };
                MacroClauseDraft::new(
                    params,
                    None,
                    CallableArmDraft::concrete_body(
                        Scheme {
                            type_vars: Vec::new(),
                            constraints: StdHashMap::new(),
                            ty: Type::Int,
                        },
                        Vec::new(),
                        variant,
                        view,
                        Vec::new(),
                    ),
                )
            })
            .collect();
        table
            .install_macro(Symbol::from(name), None, 0, macro_sexp, drafts, visibility)
            .expect("macro fixture installs through the family funnel");
        table
            .get(name)
            .cloned()
            .expect("installed macro fixture is readable")
    }
    /// Record `name` in the current module as an import of `module/symbol` —
    /// the §8.6.4 candidate exposure an `(import …)` turn installs.
    pub(crate) fn expose_import(s: &CompilerSession, name: &str, module: &str, symbol: &str) {
        let mut table = s
            .shared
            .symbol_tables
            .get_mut(&s.current_module_path())
            .expect("current module table exists");
        table
            .expose_candidate(
                Symbol::from(name),
                FQSymbol {
                    module: ModuleFullPath::from(module),
                    symbol: Symbol::from(symbol),
                },
                Visibility::Private,
            )
            .expect("import candidate fixture installs");
    }

    /// Install module `m` with a single Def `mf`.
    pub(crate) fn install_m(s: &CompilerSession, doc: Option<&str>) {
        let m = ModuleFullPath::from("m");
        let mut table = SessionSymbolTable::new_with_params(m.clone());
        let _ = install_userfn(&mut table, "mf", doc, Visibility::Public);
        s.shared.symbol_tables.insert(m, table);
    }
    /// Install a nullary constructor `Red` of the multi-ctor sum type
    /// `(deftype Color Red Green Blue)` into `user`, under BOTH the S109
    /// canonical dotted key `Color.Red` (the terminal ctor `Def`) and the bare
    /// alias `Red` (an `Import` edge), mirroring how the typechecker registers a
    /// sum ctor. Returns the terminal ctor `Def` entry.
    pub(crate) fn install_color_red(s: &CompilerSession) -> Binding<Code> {
        use cranelisp_types::{FQTypeName, TypeDefInfo, TypeName};
        let user = s.current_module_path();
        let fqtn = FQTypeName::new(user.clone(), TypeName::from("Color"));
        let info = TypeDefInfo {
            name: fqtn.clone(),
            type_params: vec![],
            // Multi-ctor sum ⇒ `format_ctor_display` KEEPS the `Color.` prefix
            // (the doubling-prone case, unlike a single-ctor product).
            constructors: vec![
                Symbol::from("Red"),
                Symbol::from("Green"),
                Symbol::from("Blue"),
            ],
        };
        let scheme = Scheme {
            type_vars: Vec::new(),
            constraints: StdHashMap::new(),
            ty: Type::ADT(fqtn.clone(), Vec::new()),
        };
        let variant = DefnVariant {
            params: Vec::new(),
            body: Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
            span: Span::SYNTHETIC,
        };
        let view = cranelisp_types::MonoDefnVariant {
            name: Symbol::from("Color.Red"),
            params: Vec::new(),
            body: cranelisp_types::test_support::lenient_from_expr(
                &variant.body,
                &Default::default(),
                &Default::default(),
                &Default::default(),
            ),
            span: Span::SYNTHETIC,
            mode_summary: None,
        };
        if let Some(mut table) = s.shared.symbol_tables.get_mut(&user) {
            table
                .install_concrete(
                    Symbol::from("Color.Red"),
                    scheme.clone(),
                    Vec::new(),
                    None,
                    0,
                    CallableOrigin::Ctor {
                        type_name: fqtn.clone(),
                        tag: 0,
                        field_count: 0,
                        type_def: Some(Box::new(info.clone())),
                    },
                    Realization::Body {
                        view: view.clone(),
                        code: None,
                    },
                    Some(variant.clone()),
                    Vec::new(),
                    Visibility::Public,
                )
                .expect("constructor fixture installs");
            table
                .expose_candidate(
                    Symbol::from("Red"),
                    cranelisp_types::FQSymbol {
                        module: user.clone(),
                        symbol: Symbol::from("Color.Red"),
                    },
                    Visibility::Public,
                )
                .expect("constructor alias fixture installs");
        } else {
            let mut table = SessionSymbolTable::new_with_params(user.clone());
            table
                .install_concrete(
                    Symbol::from("Color.Red"),
                    scheme,
                    Vec::new(),
                    None,
                    0,
                    CallableOrigin::Ctor {
                        type_name: fqtn,
                        tag: 0,
                        field_count: 0,
                        type_def: Some(Box::new(info)),
                    },
                    Realization::Body { view, code: None },
                    Some(variant),
                    Vec::new(),
                    Visibility::Public,
                )
                .expect("constructor fixture installs");
            table
                .expose_candidate(
                    Symbol::from("Red"),
                    cranelisp_types::FQSymbol {
                        module: user.clone(),
                        symbol: Symbol::from("Color.Red"),
                    },
                    Visibility::Public,
                )
                .expect("constructor alias fixture installs");
            s.shared.symbol_tables.insert(user.clone(), table);
        }
        s.shared
            .symbol_tables
            .get(&user)
            .and_then(|table| table.get("Color.Red").cloned())
            .expect("installed constructor fixture is readable")
    }
    // -----------------------------------------------------------------------
    // S108 Increment 3 — resolve-home-enumeration.md §5 (0558) + §5a (E8).
    // -----------------------------------------------------------------------

    /// A `TraitDecl` entry with `name`/`visibility`, no methods.
    pub(crate) fn trait_decl_entry(name: &str, vis: Visibility) -> Binding<Code> {
        Binding::new(
            Decl::Trait(TraitRecord::new(
                cranelisp_types::TraitDeclInfo {
                    name: cranelisp_types::TraitName::from(name),
                    head: cranelisp_types::TraitHead::Plain,
                    methods: vec![],
                },
                None,
            )),
            vis,
        )
    }
    /// A `TraitImpl` entry `impl <trait> <type>` written to `home` (Decision 0045).
    pub(crate) fn install_impl(
        table: &mut SessionSymbolTable,
        home: &ModuleFullPath,
        trait_name: &str,
        type_name: &str,
    ) {
        let record = WrittenTraitImpl::new(
            cranelisp_types::FQTraitName::new(
                home.clone(),
                cranelisp_types::TraitName::from(trait_name),
            ),
            cranelisp_types::FQTypeName::new(
                home.clone(),
                cranelisp_types::TypeName::from(type_name),
            ),
            // S110 W0.1b: this fixture models a same-module impl (shell + method
            // bodies co-located at `home`), so `impl_module == home`.
            home.clone(),
            vec![cranelisp_types::ImplMethod {
                name: Symbol::from("__fixture"),
                source: cranelisp_types::ImplMethodSource::Written,
            }],
            Visibility::Public,
            Symbol::from(format!("{trait_name}.{type_name}")),
        );
        table
            .stage_trait_impl_shell(&record)
            .expect("trait-implementation fixture stages")
            .commit();
    }

    /// A session in `root` with no prelude, standing beside a save-route hold
    /// (`design/int/s127-module-load-drive.md` §2.3): `x` was saved to refer to
    /// `q.c`, whose ancestor `q` does not compile, so the rebuild of `x` is
    /// refused, `q` is held and the session stays unlocked. `user`, the current
    /// module, imports `x`; `z` is loaded and reaches neither.
    pub(crate) fn ancestor_held_session(root: &std::path::Path) -> CompilerSession {
        for (name, text) in [
            ("q.cl", "(mod c)\n(defn bad [] (no-such-q))\n"),
            ("q/c.cl", "(defn f [] 1)\n"),
            ("x.cl", "(defn xf [] 1)\n"),
            ("z.cl", "(defn zf [] 5)\n"),
        ] {
            let path = root.join(name);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let settings = SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 0,
            run_mode: RunMode::Repl,
        };
        let mut s = CompilerSession::new(settings, root.to_path_buf(), "user")
            .expect("test session bootstrap");
        s.set_lib_dirs(Vec::new());
        s.eval("(import [x [xf]])").expect("user imports x");
        s.eval("(z/zf)").expect("z loads");
        let x_file = root.join("x.cl");
        std::fs::write(&x_file, "(defn xf [] (q.c/f))\n").unwrap();
        let _ = s.run_reload_plan(vec![(ModuleFullPath::from("x"), x_file)]);
        assert!(!s.is_locked(), "precondition: the hold does not lock");
        assert!(
            s.ancestor_held.refused.contains(&ModuleFullPath::from("x")),
            "precondition: x is refused, {:?}",
            s.ancestor_held
        );
        s
    }
}

#[cfg(test)]
mod prelude_fallback_tests {
    use super::*;

    use crate::repl::test_support::*;

    use cranelisp_types::{ModuleFullPath, Visibility};

    // §8.8.1 gate: the prelude provides only its PUBLIC names, so the
    // prelude-fallback seam MUST NOT return a PRIVATE prelude head — it falls
    // through (to the root tier, else `None`). Fail-on-revert: drop the
    // `is_public()` gate and the private head leaks as `Some`, failing this.
    // spec: spec/08-modules.md §8.8.1
    #[test]
    fn lookup_prelude_fallback_drops_private_head() {
        let s = session();
        let prelude = ModuleFullPath::from("prelude");
        let scope = s.current_module_path();
        let mut ptbl = SessionSymbolTable::new_with_params(prelude.clone());
        let _ = install_userfn(&mut ptbl, "secret", None, Visibility::Private);
        s.shared.symbol_tables.insert(prelude.clone(), ptbl);
        s.shared.prelude_fallback.insert(scope, true);

        // Two-tier (the display hop) — a private prelude head is NOT in scope.
        assert!(
            s.lookup_with_prelude_fallback_opt("secret", false)
                .is_none(),
            "a PRIVATE prelude head MUST NOT resolve through the fallback (§8.8.1)"
        );
        // Three-tier (describe/`/sig`/`/search`) — the private head still does
        // not resolve; it falls through the root tier (which lacks `secret`).
        assert!(
            s.lookup_with_prelude_fallback_opt("secret", true).is_none(),
            "a PRIVATE prelude head MUST NOT resolve even with the root tier"
        );
    }
    // §8.8.1 positive: a PUBLIC prelude head still resolves through the
    // fallback, in the prelude module (unchanged behaviour — the gate only
    // drops private heads). spec: spec/08-modules.md §8.8.1
    #[test]
    fn lookup_prelude_fallback_resolves_public_head() {
        let s = session();
        let prelude = ModuleFullPath::from("prelude");
        let scope = s.current_module_path();
        let mut ptbl = SessionSymbolTable::new_with_params(prelude.clone());
        let _ = install_userfn(&mut ptbl, "shown", None, Visibility::Public);
        s.shared.symbol_tables.insert(prelude.clone(), ptbl);
        s.shared.prelude_fallback.insert(scope, true);

        let hit = s.lookup_with_prelude_fallback_opt("shown", false);
        assert!(
            hit.is_some(),
            "a PUBLIC prelude head MUST resolve through the fallback"
        );
        assert_eq!(
            hit.unwrap().1,
            prelude,
            "the public prelude head resolves IN the prelude module"
        );
    }

    // Visibility is filtered before uniqueness: a private exposure does not
    // make the sole public candidate ambiguous to an outside prelude consumer.
    #[test]
    fn lookup_prelude_fallback_selects_public_from_private_public_pair() {
        let s = session();
        let prelude = ModuleFullPath::from("prelude");
        let scope = s.current_module_path();
        for module in ["hidden", "shown"] {
            let path = ModuleFullPath::from(module);
            let mut table = SessionSymbolTable::new_with_params(path.clone());
            let _ = install_userfn(&mut table, "choice", None, Visibility::Public);
            s.shared.symbol_tables.insert(path, table);
        }
        let mut ptbl = SessionSymbolTable::new_with_params(prelude.clone());
        ptbl.expose_candidate(
            Symbol::from("choice"),
            FQSymbol {
                module: ModuleFullPath::from("hidden"),
                symbol: Symbol::from("choice"),
            },
            Visibility::Private,
        )
        .expect("private candidate fixture installs");
        ptbl.expose_candidate(
            Symbol::from("choice"),
            FQSymbol {
                module: ModuleFullPath::from("shown"),
                symbol: Symbol::from("choice"),
            },
            Visibility::Public,
        )
        .expect("public candidate fixture installs");
        s.shared.symbol_tables.insert(prelude, ptbl);
        s.shared.prelude_fallback.insert(scope, true);

        let (_, home) = s
            .lookup_with_prelude_fallback_opt("choice", false)
            .expect("the sole public candidate resolves");
        assert_eq!(home, ModuleFullPath::from("shown"));
    }

    // Display has no expected type with which to choose between two public
    // candidates; their shared spelling therefore remains unresolved.
    #[test]
    fn lookup_prelude_fallback_leaves_two_public_candidates_unresolved() {
        let s = session();
        let prelude = ModuleFullPath::from("prelude");
        let scope = s.current_module_path();
        let mut ptbl = SessionSymbolTable::new_with_params(prelude.clone());
        for module in ["left", "right"] {
            let path = ModuleFullPath::from(module);
            let mut table = SessionSymbolTable::new_with_params(path.clone());
            let _ = install_userfn(&mut table, "choice", None, Visibility::Public);
            s.shared.symbol_tables.insert(path.clone(), table);
            ptbl.expose_candidate(
                Symbol::from("choice"),
                FQSymbol {
                    module: path,
                    symbol: Symbol::from("choice"),
                },
                Visibility::Public,
            )
            .expect("public candidate fixture installs");
        }
        s.shared.symbol_tables.insert(prelude, ptbl);
        s.shared.prelude_fallback.insert(scope, true);

        assert!(
            s.lookup_with_prelude_fallback_opt("choice", false)
                .is_none(),
            "two public candidates remain unresolved without type context"
        );
    }
}

#[cfg(test)]
mod session_lock_admission_tests {
    use super::*;
    use crate::repl::test_support::session;
    use crate::session_v4::FailedModule;
    use std::path::Path;

    /// Make `module` stand failed with `cause`, its file `file`.
    fn plant(s: &mut CompilerSession, module: &str, file: &Path, cause: FailureCause) {
        s.failed_modules.insert(
            ModuleFullPath::from(module),
            FailedModule {
                file: file.to_path_buf(),
                cause,
            },
        );
    }

    fn failed_source() -> FailureCause {
        FailureCause::FailedSource
    }

    fn restart_required(module: &str, name: &str) -> FailureCause {
        FailureCause::RestartRequired(cranelisp_types::FQTypeName::new(
            ModuleFullPath::from(module),
            cranelisp_types::TypeName::from(name),
        ))
    }

    fn final_text(result: CommandResult) -> Option<String> {
        match result {
            CommandResult::Final(text) => Some(text),
            _ => None,
        }
    }

    // spec: repl/spec/14-file-watching.md §14.5 (session lock);
    // design/int/repl-lifecycle.md §1.3.1 (Turn admission), §1.3.2 (Admission)
    // — while a module stands failed, every code turn is refused in a module
    // that does not stand failed: a definition, an expression, a structural
    // turn and a `begin` cluster, each refusal naming the failed file and the
    // save remedy. With nothing failed, the same turns are admitted.
    #[test]
    fn locked_session_refuses_every_code_turn_in_any_module() {
        const TURNS: [&str; 7] = [
            "(defn h [] 2)",
            "(primitives/add-i64 1 2)",
            "(deftype U [:primitives/Int n])",
            "(defmacro m [] 1)",
            "(import [primitives [*]])",
            "(begin (defn a [] 1) (a))",
            "h",
        ];
        let mut s = session();
        for turn in TURNS {
            assert!(
                matches!(
                    s.process_commands(turn, &mut Vec::new()),
                    CommandResult::Compile(_)
                ),
                "control: `{turn}` is admitted while unlocked"
            );
        }
        let root = tempfile::tempdir().unwrap();
        plant(&mut s, "lib", &root.path().join("lib.cl"), failed_source());
        for turn in TURNS {
            let refusal = final_text(s.process_commands(turn, &mut Vec::new()));
            assert!(
                refusal
                    .as_deref()
                    .is_some_and(|text| text.contains("lib.cl") && text.contains("save")),
                "`{turn}` is refused naming lib.cl and the remedy: {refusal:?}"
            );
        }
        s.shutdown();
    }

    // spec: repl/spec/14-file-watching.md §14.5 (session lock) — with the
    // user's 2026-10-01 ruling ("Session-lock boundary questions");
    // design/int/repl-lifecycle.md §1.3.1 (Turn admission), §1.3.2 (Admission)
    // — each command is classified by whether it runs the program's code:
    // `/time` and `/mem` with an expression, `/run-tests` and
    // `/run-all-tests` are refused; every other command, `/time` and `/mem`
    // without an expression included, is admitted.
    #[test]
    fn locked_session_refuses_exactly_the_commands_that_run_program_code() {
        const COMMANDS: &[(&str, bool)] = &[
            ("/time (primitives/add-i64 1 2)", true),
            ("/mem (primitives/add-i64 1 2)", true),
            ("/run-tests", true),
            ("/run-tests user", true),
            ("/run-all-tests", true),
            ("/time", false),
            ("/mem", false),
            ("/help", false),
            ("/sig g", false),
            ("/doc g", false),
            ("/type 1", false),
            ("/info g", false),
            ("/list", false),
            ("/expand (g)", false),
            ("/imports", false),
            ("/exports", false),
            ("/source g", false),
            ("/sexp g", false),
            ("/ast g", false),
            ("/clif g", false),
            ("/disasm g", false),
            ("/mod", false),
            ("/reset", false),
            ("/sh true", false),
            ("/ask hello", false),
            ("/refs g", false),
            ("/tests-for g", false),
            ("/syntax", false),
            ("/search g", false),
            ("/platform-schema none", false),
            ("/no-such-command", false),
        ];
        let mut s = session();
        let root = tempfile::tempdir().unwrap();
        plant(&mut s, "lib", &root.path().join("lib.cl"), failed_source());
        let refusal = final_text(s.process_commands("(g)", &mut Vec::new()))
            .expect("precondition: an expression is refused");
        let context = format!("/context {}", root.path().join("ctx.txt").display());
        let commands = COMMANDS
            .iter()
            .map(|(command, refused)| (*command, *refused))
            .chain([(context.as_str(), false)]);
        for (command, refused) in commands {
            let result = s.process_commands(command, &mut Vec::new());
            let was_refused = matches!(&result, CommandResult::Final(text) if *text == refusal);
            assert_eq!(was_refused, refused, "`{command}`");
        }
        #[cfg(feature = "agent")]
        assert!(
            root.path().join("ctx.txt").exists(),
            "the admitted `/context` writes inside the test's directory"
        );
        assert!(matches!(
            s.process_commands("/quit", &mut Vec::new()),
            CommandResult::Quit
        ));
        s.shutdown();
    }

    /// Every command the held legs classify, beside whether it runs code.
    /// `/reset` is last: it clears what the session holds.
    const HELD_COMMANDS: &[(&str, bool)] = &[
        ("/time (primitives/add-i64 1 2)", true),
        ("/mem (primitives/add-i64 1 2)", true),
        ("/time (defn sneaky [] 7)", true),
        ("/run-tests", true),
        ("/run-tests z", true),
        ("/run-all-tests", true),
        ("/time", false),
        ("/mem", false),
        ("/help", false),
        ("/sig xf", false),
        ("/doc xf", false),
        ("/type 1", false),
        ("/info xf", false),
        ("/list", false),
        ("/expand (xf)", false),
        ("/imports", false),
        ("/exports", false),
        ("/source xf", false),
        ("/sexp xf", false),
        ("/ast xf", false),
        ("/clif xf", false),
        ("/disasm xf", false),
        ("/mod", false),
        ("/sh true", false),
        ("/ask hello", false),
        ("/refs xf", false),
        ("/tests-for xf", false),
        ("/syntax", false),
        ("/search xf", false),
        ("/platform-schema none", false),
        ("/no-such-command", false),
        ("/reset", false),
    ];

    // spec: repl/spec/14-file-watching.md §14.5 (save-route exception);
    // design/int/repl-lifecycle.md §1.3.1 (Turn admission) — condition 68
    // (M-68): unlocked beside a held module, a command that runs code is
    // refused with the code turn's text when the current module is held or
    // reaches it; every other command is admitted. In an unrelated module the
    // measuring commands run, and `/run-all-tests`, which reaches every loaded
    // module, is refused.
    #[test]
    fn held_module_refuses_exactly_the_commands_that_run_program_code() {
        for current in ["x", "user"] {
            let root = tempfile::tempdir().unwrap();
            let mut s = crate::repl::test_support::ancestor_held_session(root.path());
            s.set_current_repl_module(ModuleFullPath::from(current));
            let refusal =
                final_text(s.process_commands("(primitives/add-i64 1 1)", &mut Vec::new()))
                    .expect("precondition: a code turn is refused");
            assert!(refusal.contains("x.cl"), "{current}: {refusal}");
            let every = s
                .ancestor_held_refusal_of_every_module()
                .expect("precondition: x is held");
            for (command, refused) in HELD_COMMANDS {
                let result = s.process_commands(command, &mut Vec::new());
                let was_refused = matches!(
                    &result,
                    CommandResult::Final(text) if *text == refusal || *text == every
                );
                assert_eq!(was_refused, *refused, "{current}: `{command}`");
            }
            s.shutdown();
        }

        let root = tempfile::tempdir().unwrap();
        let mut s = crate::repl::test_support::ancestor_held_session(root.path());
        s.set_current_repl_module(ModuleFullPath::from("z"));
        assert!(
            matches!(
                s.process_commands("(primitives/add-i64 1 1)", &mut Vec::new()),
                CommandResult::Compile(_)
            ),
            "control: a code turn in z is admitted"
        );
        for command in [
            "/time (primitives/add-i64 1 2)",
            "/mem (primitives/add-i64 1 2)",
        ] {
            let answer =
                final_text(s.process_commands(command, &mut Vec::new())).unwrap_or_default();
            assert!(
                answer.contains(":primitives/Int 3") && !answer.contains("x.cl"),
                "z: `{command}` runs: {answer}"
            );
        }
        let all =
            final_text(s.process_commands("/run-all-tests", &mut Vec::new())).unwrap_or_default();
        assert!(all.contains("x.cl") && all.contains("q.cl"), "z: {all}");
        assert_eq!(
            Some(all),
            s.ancestor_held_refusal_of_every_module(),
            "z: `/run-all-tests` is refused"
        );
        s.shutdown();
    }

    // spec: repl/spec/14-file-watching.md §14.5 (session lock), §14.8;
    // design/int/repl-lifecycle.md §1.3.1 (Refusal), §1.3.2 (Admission) — the
    // refusal names every failed file, in the failed set's order, each with its
    // cause's remedy: a save for failed source, a restart or a save of the live
    // structure for a refused type.
    #[test]
    fn refusal_names_every_failed_file_in_order_with_its_remedy() {
        let mut s = session();
        let root = tempfile::tempdir().unwrap();
        plant(
            &mut s,
            "zeta",
            &root.path().join("zeta.cl"),
            failed_source(),
        );
        plant(
            &mut s,
            "alpha",
            &root.path().join("alpha.cl"),
            restart_required("alpha", "T"),
        );

        let refusal = final_text(s.process_commands("(g)", &mut Vec::new()))
            .expect("the expression is refused");

        let (alpha, zeta) = (
            refusal.find("alpha.cl").expect("names alpha.cl"),
            refusal.find("zeta.cl").expect("names zeta.cl"),
        );
        assert!(alpha < zeta, "{refusal}");
        let line_of = |file: &str| {
            refusal
                .lines()
                .find(|line| line.contains(file))
                .unwrap_or_default()
                .to_lowercase()
        };
        assert!(
            line_of("alpha.cl").contains("alpha/t") && line_of("alpha.cl").contains("restart"),
            "{refusal}"
        );
        assert!(
            line_of("zeta.cl").contains("save") && !line_of("zeta.cl").contains("restart"),
            "{refusal}"
        );
        s.shutdown();
    }
}
