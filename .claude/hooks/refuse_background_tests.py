#!/usr/bin/env python3
"""Refuse a Cargo test run started in the background.

A Claude ``PreToolUse`` hook with the ``Bash`` matcher. It makes the root
AGENTS.md testing rule "never run tests in background mode" structural: in S127
`dev` ran the full suite in the background three times, and background runs
pile up and contend on the build lock.

A command is refused when it runs tests (``cargo nextest run``, ``cargo nt``,
``cargo test``, ``just test``) and either sets the Bash tool's
``run_in_background`` or backgrounds itself in the shell (``&``, ``nohup``,
``setsid``, ``disown``). Building without running (``--no-run``) and
``nextest list`` are allowed.

Failure posture is open: unreadable input or text the lexer cannot split emits
nothing, so a broken hook never blocks every Bash call. Commands assembled at
run time (variables, aliases, scripts) are beyond command-text inspection.

``python3 refuse_background_tests.py --self-test`` proves that it refuses each
planted background run and stays silent on foreground and non-test commands.
"""

from __future__ import annotations

import json
import shlex
import sys

TEST_SUBCOMMANDS = frozenset(("nextest", "nt", "test"))
SHELL_BACKGROUND = frozenset(("&", "nohup", "setsid", "disown"))

REASON = (
    "Refused: tests must run in the foreground (AGENTS.md §Testing, "
    "'Never run tests in background mode'). Rerun this command without "
    "run_in_background and without shell backgrounding, and wait for it."
)


def tokens(command: str) -> list[str]:
    lexer = shlex.shlex(command, posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    lexer.commenters = ""
    return list(lexer)


def runs_tests(toks: list[str]) -> bool:
    if "--no-run" in toks:
        return False
    for i, tok in enumerate(toks):
        if tok == "cargo":
            rest = [t for t in toks[i + 1 :] if not t.startswith(("+", "-"))]
            if rest and rest[0] in TEST_SUBCOMMANDS:
                if rest[0] == "nextest" and rest[1:2] == ["list"]:
                    continue
                return True
        if tok == "just" and toks[i + 1 : i + 2] == ["test"]:
            return True
    return False


def refused(command: str, in_background: bool) -> bool:
    try:
        toks = tokens(command)
    except ValueError:
        return False
    if not runs_tests(toks):
        return False
    return in_background or any(t in SHELL_BACKGROUND for t in toks)


def self_test() -> int:
    cases = [
        ("cargo nextest run --no-fail-fast", True, True),
        ("cargo nt", True, True),
        ("cd /x && cargo test -p foo", True, True),
        ("cargo nextest run --no-fail-fast > log 2>&1 &", False, True),
        ("nohup cargo nt > log", False, True),
        ("just test", True, True),
        ("cargo nextest run --no-fail-fast", False, False),
        ("cargo nextest run --no-fail-fast 2>&1 | tail -50", False, False),
        ("cargo build && cargo nt", False, False),
        ("cargo nextest run --no-run", True, False),
        ("cargo nextest list", True, False),
        ("cargo build", True, False),
        ("echo 'cargo nt &'", True, False),
        ("sleep 5 &", False, False),
    ]
    bad = [c for c in cases if refused(c[0], c[1]) != c[2]]
    for command, bg, want in bad:
        print(f"FAIL: {command!r} background={bg}: expected refused={want}")
    print(f"{len(cases) - len(bad)}/{len(cases)} cases pass")
    return 1 if bad else 0


def main() -> int:
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    try:
        event = json.load(sys.stdin)
        tool_input = event.get("tool_input") or {}
        command = tool_input.get("command") or ""
        in_background = bool(tool_input.get("run_in_background"))
    except Exception:
        return 0
    if refused(command, in_background):
        json.dump(
            {
                "hookSpecificOutput": {
                    "hookEventName": "PreToolUse",
                    "permissionDecision": "deny",
                    "permissionDecisionReason": REASON,
                }
            },
            sys.stdout,
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
