> [REPL specification index](index.md)

<a id="18-redefinition-semantics--dependent-recompilation-broken-symbols-and-the-frozen-world"></a>

## 18. Redefinition Semantics — Guarded Publication and Stable Identities
<!-- coverage: [S121] [S125 — the language §9.6.1 restriction and the shrinking re-entry refusal: see language §9.6.1's band] [S126 — the refusal of a later `(mod q)` after an import of `q`: see language §8.11.2.1's band] -->

Redefinition is a later compilation cluster proposing a new definition for a
canonical name that is already committed in the live session. A second form for
the same canonical name inside one cluster remains an illegal redefinition
attempt under [`spec/05-definitions.md` §5.13](../../spec/05-definitions.md#513-definition-ordering).

The compiler MUST fully check a proposed replacement before changing live
state. It then applies the rule for that declaration class below. An ordinary
callable redefinition never causes dependent recompilation, creates a broken
symbol, installs a trap in a dependent, or retains an alternative callable
world. A rejected redefinition leaves the complete prior definition live and
leaves its backing source unchanged.

**User ruling, 2026-11-15.** If a symbol has nevertheless been left broken by
a redefinition, a call to it is refused at compile time under language
[§12.7.1](../../spec/12-runtime.md#1271-compile-time-errors).

For a callable unit or whole-pair impl, **turn/publication atomicity** means that
the complete candidate MUST be validated and compiled before any part is
published. Failure leaves the complete prior unit live. Resolution and
introspection MUST NOT expose a partial candidate. Calls begun after
successful replacement confirmation MUST see the complete new unit, and after
publication completes no partial overload family or impl candidate remains.
This guarantee does not promise an all-old or all-new generation snapshot for
a computation already running or for calls occurring concurrently during
publication.

[Language §9.6.1](../../spec/09-macros.md#961-redefinition-of-macro-generated-definitions)
governs redefinition of macro-generated definitions: it refuses replacement
of a live generated definition by a later form, governs identical-call
re-entry (including refusal when a redefined macro would drop a previously
generated name), and accepts reload that drops the call and defines the name
by hand. For a refused shrinking re-entry, §9.6.1 also governs macros already
committed through successful [§9.12.1 checkpoints](../../spec/09-macros.md#9121-defmacro-compilation-checkpoints).
The declaration-class permissions below are subject to that rule.
Persistence
replaces the owning authored entry under §15.4 and §15.6: a written form owns
itself, and a macro call owns all its generated definitions as one unit. A
hand-written top-level `begin` entered at the REPL dissolves into member
entries for persistence only; a macro-produced `begin` belongs to its macro
call's entry (§15.4). This does not change the checking and publication
atomicity specified here.

Live redefinition of one canonical name MUST preserve its declaration class.
Single-signature and multi-signature `defn` declarations are one callable class
governed by §§18.1–18.3; macros, nominal types, and traits are separate declaration
classes. A cross-class proposal is rejected atomically with the prior
declaration and backing source retained. Changing declaration class requires a
persisted-source reload/restart or a new canonical name. This restriction does
not change the distinct-canonical, same-spelling candidate rule in
[`spec/08-modules.md` §8.6.4](../../spec/08-modules.md#864-module-scope-candidate-registration).

A child declaration installs no implicit short alias. A later `(mod q)`
after an import of top-level `q` or `q.r` does not retarget that import and
MUST NOT be refused on that account. The child is addressed by its full path
or an explicitly declared alias, in both the session and its saved source.
Language [§8.11.2.1](../../spec/08-modules.md#81121-module-path-ambiguity)
governs module paths. [Tested+Neg tests/repl_persist::s130_child_declared_at_the_prompt_changes_no_path]

The future-only macro and trait-default template rules (§18.4, §18.6)
deliberately leave already-generated definitions at their materialized bodies
until an explicit recompilation boundary; those definitions are neither stale
nor broken.

### 18.1 Callable Redefinition
<!-- coverage: [Uncovered S121] -->

Declaration visibility is immutable during live redefinition of an existing
canonical callable. Changing `defn` to `defn-`, or `defn-` to `defn`, MUST be
rejected atomically with the prior definition and backing source retained. A
visibility change requires a persisted-source reload/restart or a new canonical
name.

With visibility unchanged, legality is determined by the callable's
**language type**: its fully resolved type scheme, compared modulo
alpha-renaming of bound type variables. Documentation and compiler-internal
realization details are not part of that language type.

- A replacement with the same language type is legal with or without callers,
  regardless of inferred ownership modes. It replaces the body and
  documentation and patches the callable's existing slot. Calls and callable
  values that already refer through that slot reach the replacement body on
  their next invocation. No dependent is re-typechecked and no redefinition
  report is printed beyond the ordinary definition confirmation. [Tested+Neg
  `tests/repl_redefinition.rs::redefine_body_only_stale_closure_late_binds_new_body`,
  `tests/repl_redefinition.rs::redefine_body_only_neg_no_cascade_report_no_dependent_recompiles`,
  `tests/repl_redefinition.rs::s124_d7_single_moves_on`,
  `tests/repl_redefinition.rs::s124_d7_single_moves_off`,
  `tests/repl_redefinition.rs::s124_d7_generic_moves_on`,
  `tests/repl_redefinition.rs::s124_d7_generic_moves_off`,
  `tests/repl_redefinition.rs::s124_1088_loaded_value_redefinition_subject`,
  `tests/repl_redefinition.rs::s124_1088_prompt_value_redefinition_control`
  — a replacement whose inferred ownership modes differ publishes, a direct
  caller and a function value taken before it reach the new body, whether
  the value was taken in the unit that defines the function, such as a
  loaded file, or in a later turn, the session balances against a twin that
  keeps its modes, and a restart agrees]
- A replacement with a different language type is legal only when the existing
  definition has no blocking dependent under §18.2. If any blocking dependent
  exists, the compiler MUST reject the replacement before publication, retain
  the prior definition and body, and emit a diagnostic containing these items
  in this order:

  1. the canonical target name;
  2. the old language type;
  3. the proposed language type;
  4. every direct blocking dependent after §18.2 normalization and
     deduplication, sorted by canonical name; and
  5. the remedy: retain the old type or introduce a new name.

  Transitive callers MUST NOT be included. The information and its order are
  normative; punctuation and layout are implementation-defined. No dependent
  is re-typechecked or marked broken.
- If the language type changes and there is no blocking dependent, the new
  definition replaces the old one atomically. Later resolution sees only the
  new language type and body.

Documentation is not part of a callable's language type. A documentation-only
edit therefore follows the same-type rule.

For a generic callable, including a member of an overload family, a
same-language-type body edit eagerly rematerializes every existing concrete
realization of that callable. The callable base, or its complete owning family
under §18.3, and all of those realizations form one publication candidate. The
complete candidate MUST validate and compile before publication. On success,
every existing realization slot is patched and future concrete demands use the
new generic template. No dependent caller is re-typechecked or recompiled. If
any part of the candidate fails, the complete prior base or family and all its
prior realizations remain live.

### 18.2 Blocking Dependents and Caller Discovery
<!-- coverage: [Uncovered S121] -->

A **blocking dependent** is a committed, settled definition whose stored
`callees` contains the canonical target, whether the target occurs in direct
call position or as a first-class value. A definition becomes blocking as soon
as it has typechecked and settled; whether code generation has run is
irrelevant. Consequently, a checked definition such as
`(defn apply-f [x] (f x))` and one such as `(defn choose [] f)` both block a
language-type change to `f`.

Blocking dependents are derived on demand by reverse-scanning the committed
live symbol tables. They MUST NOT be maintained as a second persisted callers
index. Before comparison, a concrete specialization or realization is
normalized to the callable definition that owns it, so specialization does not
hide a dependency or count the same authored definition more than once.

For the §18.1 diagnostic only, a compiler-private macro-clause callable is
normalized to the canonical macro parent that owns the clause. The stored
`callees` edge remains on the internal clause callable and continues to prove a
direct blocking dependency. Multiple blocking clauses owned by the same macro
parent are reported once; clauses owned by different macro parents remain
distinct. The §18.1 normalization, deduplication, and canonical-name sort are
then applied to those macro-parent names. A compiler-generated clause name MUST
NOT appear in the diagnostic.

The target's own self-edge is excluded. Direct recursion therefore does not
make an otherwise unused callable its own blocker. No other edge is excluded:
mutual recursion, an ordinary sibling definition, a checked-but-not-codegened
definition, and a definition that stores the callable as a value are all
blocking dependents. The test is direct: because a type-changing replacement
is refused at the first blocking edge, there is no transitive recompilation or
cascade to calculate.

Transient top-level expression results are not definitions and do not create a
stored caller edge. This rule does not introduce runtime reference counting,
live-value inspection, or another dynamic admission check.

### 18.3 Multi-Signature Callable Redefinition
<!-- coverage: [Uncovered S121] -->

One multi-signature `defn` is one **overload family**. Its language type is the
complete set of clause signatures:

- Editing clause bodies, editing documentation, or reordering clauses while
  preserving that signature set is a same-type redefinition.
- Adding or removing a signature, or changing any signature, is a
  language-type-changing redefinition of the whole family.

A family type change is legal only when no member has a blocking dependent
outside the family. The reverse scan normalizes a dependent on a concrete
member realization to that member and then to its owning family. Self-edges and
sibling calls whose caller and callee belong to the same family do not block
the family replacement; every external call or value use of any member does.
For a rejected family type change, the §18.1 diagnostic's blocker list is the
union of direct external blockers across every member, normalized, deduplicated
and sorted by canonical name. It excludes transitive callers.

The complete family candidate is validated and compiled before it is published
as one unit under the turn/publication atomicity defined above. A rejection
retains the complete prior family; it MUST NOT publish a subset of new clauses,
remove an old clause, or mix generations.

### 18.4 Macro Redefinition
<!-- coverage: [Uncovered S121] -->

Declaration visibility is likewise immutable during live macro redefinition.
Changing `defmacro` to `defmacro-`, or `defmacro-` to `defmacro`, MUST be
rejected atomically with the prior macro unit and backing source retained. A
visibility change requires a persisted-source reload/restart or a new canonical
name.

Macro invocations are expanded before HM typechecking and do not become stable
runtime caller edges. With visibility unchanged, a successful atomic
`defmacro` redefinition therefore affects **future expansions only**:

- definitions that were already expanded and compiled keep their existing
  expanded bodies until those authored forms are typechecked again;
- subsequent macro invocations use the new macro definition; and
- reload and restart re-expand persisted authored macro calls using the macro
  definition current at that compilation.

The macro parent, active clauses, and defining-module generated realizations
still publish atomically at the checkpoint defined by
[`spec/09-macros.md` §9.12.1](../../spec/09-macros.md#9121-defmacro-compilation-checkpoints).
A failed redefinition leaves the prior macro unit available. Changing macro
arity or clause shape changes which future invocations are accepted but does
not invalidate already-expanded definitions.

Calls and first-class value uses **inside a macro clause body** are ordinary
stored `callees`. They participate in §18.2 when an ordinary callable they use
is proposed with a new language type. Only the source-level invocation of the
macro disappears at expansion and creates no durable macro-use edge.

### 18.5 Type Declaration Re-establishment
<!-- coverage: [Uncovered S122 — partial: a live field-count change (tests/repl_persist::persist_live_deftype_adding_product_field_rejected_and_not_written_neg) and a live field-type change with a prior value (tests/repl_persist::persist_live_deftype_changing_field_type_rejected_and_not_written_neg) are rejected, keep the prior type and prior values live and are not written; field order is refused on reload (tests/repl_persist::watch_imported_type_field_reorder_fails_requiring_restart); a docstring update is live (tests/repl_persist::persist_reloaded_docstring_edit_of_repl_entered_type_survives_regeneration); the other facets are unit-evidenced only] -->

A committed nominal `deftype` may be re-established under the same canonical
name only when its runtime and naming structure is identical. Structural
identity requires all of the following:

- the same visibility and product-versus-sum shape;
- alpha-equivalent declared type parameters;
- for a sum, the same constructors in the same order, hence the same tags, with
  the same payload arities and alpha-equivalent payload types; and
- for a product, the same fields in the same order, with the same field and
  generated-accessor names and alpha-equivalent field types.

Type and constructor docstrings are non-structural and update live
documentation. A sum constructor's positional payload labels are also
non-structural: payload extraction is positional, pattern variables are bound
by `match`, and no callable accessor is created. Renaming declaration labels
while preserving payload order and types is legal.

Every other same-name `deftype` change is rejected atomically regardless of
callers. The prior type, constructors, accessors, values and documentation
remain live after rejection. A structurally different nominal type requires a
new name, or a restart that compiles the changed persisted declaration; a
watcher reload does not establish it (§14.8). The implementation MUST NOT
reinterpret existing values under an unversioned changed layout.

### 18.6 Trait Declaration Re-establishment
<!-- coverage: [Tested+Neg tests/repl_redefinition::retrait_renamed_binder_is_accepted, tests/repl_redefinition::retrait_moved_binder_neg, tests/repl_redefinition::retrait_changed_parameter_or_result_type_neg, tests/repl_redefinition::retrait_docstring_updates_live_documentation, tests/repl_redefinition::retrait_default_body_is_the_template_for_later_impls] -->

A committed trait's **interface is immutable**. Re-establishment under the same
canonical name requires equivalent visibility, declaration-head role
(bare conventional, conventional with an impl-fixed binder, or higher-kinded),
method set, required-versus-default classification, method arities, parameter
and result types, and constraints. The impl-fixed binder and its relationships
to all method types are part of the interface. [S127] Renaming bound type
variables is permitted when the complete interface remains alpha-equivalent.

Trait and method docstrings are not part of the interface and update live
documentation. A default method's body is a per-impl template, not part of the
interface. A same-interface replacement of that body affects future
realizations only: existing impl methods keep their materialized bodies until
an explicit conforming re-`impl`, reload, or restart materializes the latest
template. Existing impls that explicitly override the method remain governed
by their own bodies.

A same-interface default-body edit MUST be refused if any loaded impl that
inherits the changed default could not inherit the replacement. This check
includes loaded impls in every module, whether the default requires a concrete
target type or another trait. An impl that explicitly overrides the method
does not block the edit. A successful edit leaves existing materialized bodies
unchanged, as above; checking admission does not replace them. Impls in files
not loaded into the session are checked when those files are loaded. Refusal
leaves the prior declaration, live impl bodies and backing source unchanged.

An interface-changing re-`deftrait` is rejected atomically regardless of
callers or existing impls. The prior trait declaration, method declarations,
impls and dispatch remain live. A different interface requires a new trait
name; the implementation MUST NOT reinterpret existing impls or checked trait
constraints under an unversioned changed interface.

### 18.7 Impl Redefinition — Re-entering an `impl`
<!-- coverage: [S131 — partial: annotated per paragraph below; before S127 the heading read S115. The impl-fixed binding: Tested tests/s127_impl_fixed::impl_fixed_reimpl_preserves_binding] -->

A trait implementation is replaced at whole `(trait, target-type)` pair grain,
subject to the declaring-module and coherence rule in
[language §7.3](../../spec/07-traits.md#73-trait-implementation).
A re-`impl` MUST conform completely to the committed trait interface. Once the
whole candidate succeeds, subsequent dispatch for that pair uses its new
method bodies. An omitted default method is materialized from the trait's
current default template. [Tested+Neg
`tests/impl_redefinition_dispatch.rs::reimpl_same_type_hot_reloads_dispatch`,
`tests/impl_redefinition_dispatch.rs::reimpl_omitting_a_method_reverts_it_to_the_trait_default`,
`tests/impl_redefinition_dispatch.rs::reimpl_default_then_override_then_default_cycles`]

Default overrides conform under
[language §7.1.5](../../spec/07-traits.md#715-default-method-implementations):
they owe none of the default body's argument requirements but preserve its
independently fixed result type even when that body cannot accept the target.

A conforming re-`impl` MUST preserve every materialized method's language
type and the impl-fixed binding for the pair, so already checked callers retain
their contract. A candidate changing either is rejected as non-conforming; it
does not enter the ordinary-callable no-dependent path. A changed binding
requires a new interface/re-establishment under §18.6, not ordinary method-body
replacement; this does not widen dependent recompilation or watcher reload.
[Tested+Neg
`tests/repl_redefinition.rs::s124_d7_impl_moves_on`,
`tests/repl_redefinition.rs::s124_d7_impl_moves_off`
— a same-type re-`impl` whose inferred ownership modes change publishes and
balances; the rejection of a candidate that changes a method's type is cited on
the next paragraph. A re-`impl` with another impl-fixed binding is rejected:
`tests/s127_impl_fixed::impl_fixed_reimpl_preserves_binding`]

Replacement uses the turn/publication atomicity defined above. The complete
impl candidate is validated and compiled before publication. If any method
fails conformance or a required method is missing, the complete candidate is
rejected and every method of the prior impl continues dispatching. No method
from the failed candidate becomes visible.
[Tested+Neg
`tests/impl_redefinition_dispatch.rs::reimpl_neg_type_changing_body_rejected_and_prior_impl_keeps_dispatching`]

The ordinary impl confirmation line is unchanged and carries no `redefined`
marker. `/info`, `/list`, and every other impl enumeration MUST show exactly one
current impl for the pair, not its replacement history.

### 18.8 Persistence and Reload
<!-- coverage: [Uncovered S121] -->

Redefinitions persist as §15.1 and §15.6 specify [Tested tests/repl_persist::persist_function_replacement_persists_through_restart, tests/repl_persist::persist_macro_replacement_persists_through_restart],
including the rule that a rejected redefinition is never written. [Tested tests/repl_persist::persist_typecheck_rejected_redefinition_not_written_by_later_regeneration, tests/repl_persist::persist_commit_gate_rejected_redefinition_not_written_by_later_regeneration] Reload and restart compile the current authored source; they do not
replay the interactive edit history and do not restore obsolete callable
generations, broken-symbol state, cascade reports, or trap stubs.

Persisted macro invocations and impls that omit a default method are
reconstructed under §15.4's template qualification. Impl coherence on reload
and restart is governed by
[language §7.3](../../spec/07-traits.md#73-trait-implementation).
The template qualification does not waive §18.6's admission check on a default
edit against loaded inheriting impls; files outside the session are checked
when loaded.
