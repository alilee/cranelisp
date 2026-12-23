# Questions for the user

Each file here asks the user to make one decision. Usually that means
accepting a proposed solution, choosing another, or sending it back. `sprint`
owns the directory. The role named in a file's `owner` frames that file and
records the ruling once it is made.

The reader is the user. Write every file so the user can rule from that file
alone, without opening another document or remembering earlier discussion.

## What belongs here

The collection `user-questions`: Open decisions for the user, one per file, each written so the user can accept a solution or choose another.


- Any decision `sprint` puts to the user, for example a language or REPL
  requirement, a solution to a defect, a defect's grade, a residual to accept,
  a scope choice or a closure.
- A question a role can settle inside its own remit does not belong here.
  Neither does one that an earlier ruling or a settled mechanism already
  decides. Check both before filing.

## Where a question is filed

**At most five questions are open in `first/`.** When five are there, `sprint`
stops writing questions until the user has answered some. A question is written
so that the user can decide it now. It is not a place to keep work: what needs
no decision of the user is decided by its role, becomes a failing test or an
action, or is dropped.

**An issue that resists repair is discussed as a requirement.** When a repair
fails its review at the root, or the second attempt does, `sprint` asks what the
requirement is worth before more is built: whether it was understood, whether it
can be relaxed, and what users write today. That question takes the place of a
fix-or-carry one.

The directory says how soon the user's answer is needed. The user reads `first/`
and may leave the others.

| Directory | What is in it |
|---|---|
| `first/` | The answer changes what is built, or whether the sprint can close, in the active sprint |
| `next/` | Part of the active sprint's work waits for it, but the sprint can close without it |
| `last/` | Nothing in the active sprint waits for it |
| `ruled/` | Answered or withdrawn, kept until its ruling is transcribed and every link to it is moved |

`sprint` files each question, moves it when its urgency changes, and reviews
all of them at every phase checkpoint. Move the links with the file.

## Explore before framing

Do this before writing alternatives. Most poor questions skip a step here.

1. **Look for the answer.** Read the governing specification text and earlier
   rulings, and quote them. If they decide it, there is no question: a compiler
   that differs has a defect, which goes to `qa`.
2. **Find what the feature is for,** and whether it does that job. Ask whether
   the case at hand should be possible at all: restricting or removing something
   may be the simplest answer.
3. **Run the neighbours, not only the failing program.** Try it with and without
   an annotation, in the ordinary use an author would write, and with the similar
   features beside it, on the oldest and newest builds.
4. **Look for a shared root.** If several open questions follow from one model,
   ask about the model.
5. **Do not recommend changing the language to match how the compiler happens to
   work.**
6. **Argue against the recommendation** and answer the argument in the file.

## Write for the decision

- **The title is the question the user answers**, and it names the solution
  in plain words. For example: "Accept recording, on each trait method, which
  argument picks the impl?" Not "Approve the exact lines".
- **The user decides on a solution, not on text.** Describe what the compiler
  or language will do. Do not ask the user to approve a document.
- **Use plain words.** At first use, replace an internal term with plain words.
  If the term is needed later, give it a one-line meaning and an example. For
  example: a function's *type scheme* is its general type, such as
  `(Fn [a s] Bool)` for `contains?`, together with what it requires, such as
  "`s` implements `Lookup`".
- **Keep bare identifiers out of the body.** This covers action and FIXME
  numbers, review rows, decision labels, section numbers and Rust type names.
  Put any that help tracing under *Further detail*, each with a few words
  saying what it is.
- **Build a language question on the specification.** Say what the feature is
  for, quote what the specification says, show what the compiler does, and name
  the gap between them. Then give the alternatives.
- **Show each alternative.** Give a Cranelisp example of what the user would
  write and see under it. "See §x" or "needs investigation" is not an
  alternative. If an alternative is not yet understood well enough to show,
  the question is not ready.
- **Quote earlier rulings that bear on the decision**, in the user's words and
  with the date.
- **Mark placeholders.** Label any spelling or name the user has not chosen
  as a placeholder.

## Structure

Every question uses these sections in this order, as in
[TEMPLATE.md](TEMPLATE.md):

1. **Situation**: what exists today and the context the decision needs.
2. **Complication**: what goes wrong or what is now forced, shown with an
   example.
3. **Alternatives**: labelled A, B and so on. Each gives one sentence saying
   what it is, an example, and what it means for someone writing Cranelisp.
   Leaving things as they are is an alternative when it is possible.
4. **Recommendation**: the alternative, which role recommends it, and why, in
   one or two sentences.
5. **Trade-offs**: what the recommendation gains and gives up against the
   others. Cover the effect on users, compiler work, risk, and whether it fits
   the current sprint. A table may be used.
6. **Further detail**: identifiers, records, measurements and the checkpoint,
   for checking the claims. Nothing here is needed to rule.
7. **Verdict**: `Open.` until the user rules. Then the user's words, verbatim,
   with the date.

Two rules keep the decision count clear:

- **One decision per file.** If a solution contains a choice that can be made
  separately, file that choice as its own question. A choice that matters only
  once another question is accepted is not filed yet. List it in that
  question's *Further detail* under "Decisions that follow if accepted",
  one line each, and file it after the ruling. If several choices only
  make sense together, offer them as combined alternatives (A, B, C), not as
  numbered items.
- **Batches of confirmations.** A batch of grades or closures may share a
  file only when each entry is short and independent. Open the file by
  saying "N independent confirmations". Head each entry with what it is, for
  example "Defect: …" or "Closure: …". Give each entry its proposed
  disposition, its example and its own verdict line.

## Accuracy

- Check every claim about source, tests or behaviour at the checkpoint named
  in the frontmatter. Point to the record that holds the evidence rather than
  restating it.
- State the cost of each alternative: the parts of the compiler touched, any
  change to the interfaces between them, cache or binary-format effects, and
  whether it fits the current sprint.

## Lifecycle

1. The owner writes the file from the template. `sprint` checks it against
   this guide before presenting it.
2. The user reads the file. `sprint` points to it and does not repeat its
   content in the conversation.
3. The user rules. `sprint` records the ruling verbatim under **Verdict** and
   in the active sprint plan, sets `status: ruled` and moves the file to `ruled/`.
4. The owner transcribes the ruling into its home, such as the specification,
   a design, the evidence plan or an action. It then deletes the file. Git
   keeps the history.

Name files `Q-NNNN-short-name.md`. Allocate numbers above the highest already
used in any of the directories, and never reuse one.
