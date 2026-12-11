---
id: ACT-1141
title: The static type decides whether a word is a tag or a block
status: open
priority: recommended
from: sprint
to: arch
sprint: 128
filed_at: 2026-12-12
refers_to:
  - design/arch/safety-invariants.md R25
  - tests/generic_ctor_tag_threshold.rs
  - tests/plan/s128-evidence-delta.md §18
---

## Request

Every reader decides whether a sum-type word is a bare tag or a block by
comparing it with one program-wide constant, `NULLARY_TAG_THRESHOLD`. Nothing
ties a type's own tags to that constant. A generic type's field-less
constructor at position 1,024 or later is misread, which is R25. The failing
cells in `tests/generic_ctor_tag_threshold.rs` record the defect.

`arch`'s S128 census, recorded in R25, found two things. The emitted readers
that fail hold the static type. Most of the runtime's word tests discard a
type, descriptor or schema key they already hold. The one erasure by design
is the retain of a `Pure` IO payload.

The user's rulings, 2026-12-12:

- The type decides. The user chose this over a constructor limit and over a
  low-bit tag encoding. In the user's words: "we don't want to lose type
  information because it's going to be important when we put values on stack
  and for other optimisations in --release mode."
- "fix later, and leave the failing tests - interim fix is not required". No
  constructor limit is added as a stopgap.

## Resolution

`arch` designs the work and gates each public-API batch it needs. `design`
and `dev` deliver it on types, backend, intrinsics, the binary and platform.

- **Tranche A.** One representation class for each type, derived in
  `cranelisp-types`. `HeapCategory::classify`, `is_mixed_adt` and
  `GlueShape::guard_nullary` read the class. Display (`src/display.rs`,
  `trace_format.rs`) and `CLAdt::view` decide from the type. The design must
  settle a mixed type whose field-less tags do not fit: either blocks, which
  rewords spec appendix C §C.6.2, or a refusal. It may also number the
  field-less constructors among themselves, which narrows that case. That
  question goes to the user when the work is designed.
- **Tranche B.** Split the untyped `rc` helpers by what the caller knows.
  Remove the redundant guards, after measuring that no zero word reaches them.
  Give the `Pure` payload a typed retain. Make the fallback where the type is
  lost a refusal.
- **Leads from the census.** `HeapCategory::classify` and `is_mixed_adt` derive
  "mixed" with opposite fallbacks. `emit_io_drop` guards unconditionally for a
  reason not yet determined.

This action closes when three conditions hold:

- R25 is graded structural.
- Every cell in `tests/generic_ctor_tag_threshold.rs` passes. That includes
  the display, trace and platform-view cells: cells 6, 8 and 10,
  `fieldless_generic_constructor_at_1024_displays_repl`, `…_trace_result` and
  `…_platform_tag_read`. A program reaches each of them.
- No reader outside a mixed type's own discriminant compares a word with the
  threshold.
