---
id: ACT-1147
title: Bring the embedded agent to the rule that it uses only what the user can
status: deferred
priority: recommended
from: sprint
to: design
sprint: 130
filed_at: 2026-12-17
refers_to:
  - repl/spec/17-embedded-agent.md §17
  - src/agent/pull.rs
---

## Request

The user ruled on 2026-12-17 (Q-0066), verbatim: "we need a principle that the
agent only uses tools available to the user - agent is a teaching tool and
works by driving the repl for the user." REPL §17 states the principle. The
agent does not meet it: `set-preamble` and `set-doc` have no user command, and
the agent cannot use `/mod`. `sprint` planned the work for S131.

1. User commands that set the current module's opening comment and a
   function's docstring, used by the agent too. `spec` puts their names and
   behaviour to the user first.
2. `/mod` for the agent, seen by the user as any command is. The agent
   returns to another module the same way; nothing returns by itself.
3. The reach of the principle, put to the user when S131 is framed:
   - whether the agent's private look-ups and its private check of a draft
     (REPL §17.2.1, §17.14.3) are shown to the user, for example an agent
     `/syntax match` that today hides the command and its result;
   - whether the agent asks before `/mod`;
   - what `--yes` may do without asking.

`spec` (session 6f384b7b) also listed grounding text, the automatic context,
tool metadata and the agent's log. `sprint` reads these as giving the agent no
power over the session that the user lacks, to be confirmed with item 3.

## Completion evidence

- Every tool the agent is offered has a user command with the same effect,
  checked by a test over the tool list.
- A session in which the agent documents another module by `/mod` and the
  shared command, replayed by hand with the same file as the result.
- The status note in REPL §17 is removed.
