---
id: ACT-1125
title: Study of ambiguous definitions and imports
status: open
priority: advisory
from: sprint
to: spec
sprint: 127
filed_at: 2026-12-05
refers_to:
  - spec/08-modules.md
  - spec/03-types.md
  - spec/appendix-d-open-questions.md
  - sprints/archive/sprint-121.md
  - sprints/archive/sprint-126.md
  - design/typecheck/use-site-candidate-selection.md
---

## Request

The user asked on 2026-12-05: "Let's have an action for spec to produce a
study of ambiguous definitions/imports." The user had observed, "I feel like
we've been through a cycle of rejecting ambiguous at import", and has stated
a preference that "ideally ambiguity is weeded out as early as possible"
(2026-12-04).

Produce one study that lets the user rule on the whole question at once
instead of case by case. The study informs a ruling; it changes no normative
text. It covers:

- **The current rules and how they arose.**
  - Before S121, the spec rejected at registration: importing the same bare
    name from two source modules was an error.
  - S121 (direction of 2026-09-02) adopted candidate sets with use-site
    selection: §8.6.2, §8.6.4, §8.6.5 and the §3.10 boundary. The user kept
    this on 2026-12-04 with the operator-overloading motivation now in
    §8.6.4.
  - Registration-time rejection has since returned for:
    - module routing names (2026-11-27, "(mod q) after (import [q]) should be
      an error ambiguous import");
    - a definition beside an export of a different `f` (2026-12-04, §8.6.4
      definition/export restriction).
- **The space of cases.** Include at least:
  - two glob imports, two named imports, and a local definition beside an
    import;
  - an export beside a definition;
  - the prelude;
  - derived members (accessor against trait method);
  - candidates with identical types, with types that unify, and with types
    that are always distinguishable;
  - macros and other names resolved before type inference;
  - module-qualified and dotted forms;
  - private names and re-export (the user's rulings of 2026-12-05 in
    `sprints/ROADMAP.md` §"Next sprint — S127", item 3, including whether a
    `[*]` glob export carries visible private names).
- **For each case:** when the ambiguity can first be detected
  (registration, use site, or never), what an early refusal would cost (for
  example a clash the program never uses), and what comparable languages do.
- **A small set of coherent rule options,** each with its tradeoffs, plus
  the affected spec sections, existing tests and the stdlib, examples and
  exemplar code each option would refuse. Measure that count; do not
  estimate it.

`spec` frames and does not decide. `qa` and `test` may be asked to run the
measurement; `arch` advises where an option would change resolution
structure. That includes the duplicated import and qualified-reference paths
the user asked to investigate in S127.

## Completion evidence

- The study, in a location under `spec/` that `spec` chooses and establishes
  through `standing-documents.toml`, with the case table, the options and the
  measured refusal counts.
- One appendix D question that states the options for the user's ruling.
