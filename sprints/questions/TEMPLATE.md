---
id: Q-NNNN
title: <the question the user answers, naming the solution in plain words>
status: open          # open | ruled
owner: spec           # the role that frames it and transcribes the ruling
sprint: 130
raised: YYYY-MM-DD
checkpoint: <commit the claims were checked at, plus "working tree" if uncommitted>
record: <link to the owner's record that holds the evidence>
blocks: <the work waiting on this, in plain words, or "nothing">
---

# <title>

## Situation

<What exists today, and any earlier ruling that bears on this, quoted with
its date. Introduce each term the reader needs with an example.>

```clojure
<the smallest program that shows the situation>
```

## Complication

<What goes wrong or what is now forced.>

```clojure
<the program, and what happens>
```

## Alternatives

### A — <short name>

<One sentence saying what it is.>

```clojure
<the same program under A, and what the user sees>
```

<What it means for someone writing Cranelisp.>

### B — <short name>

<as A>

## Recommendation

<The alternative, the role recommending it, and why, in one or two sentences.>

## Trade-offs

| | A | B |
|---|---|---|
| For users | | |
| Compiler work | | |
| Risk | | |
| Fits this sprint | | |

## Further detail

- <Identifiers with a few words each, records, measurements, the checkpoint.>

## Verdict

Open.
