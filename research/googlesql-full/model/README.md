# A candidate base model for a wider range of GoogleSQL

Research prototype. It is neither product code nor part of the formal specification; nothing in
`formal/` or the product depends on it. Written by the implementing AI, not approved. An independent review (R76)
found four major points; this is the state after the answers, before the second review.
Findings and recommendation (Japanese): `docs/googlesql-model-study.md`.

## Contents

| Path | What it is |
|---|---|
| `GModel/` | values, functions, expressions, relational operators, general laws, static check, nodes; `Early` proves that the permitted errors cover every early evaluation of a stated reference |
| `Cases/` | nine business cases (P1 to P9), the shop sample redone, boundary cases |
| `Bridge/` | `Present`: the present model of `formal/` inside this one, established verifications agree. `Nary`: a rule for AND and OR with many operands in the present model. `Leaf`: what the present meaning of a query loses as a leaf under new operators |
| `Candidates/` | alternatives that were compared: typed rows, relation and list for nondeterminism, strings in the kernel |
| `trees/` | statements and the resolved trees the pinned analyzer gives for them |
| `bq/` | queries, permitted outcomes and observed BigQuery answers |
| `measure/` | kernel evaluation times (script and one result), record of the replay, `string-value.patch` |

## Reproduce

Run from this directory, with the Lean toolchain of `lean-toolchain`.

    lake build GModel Bridge Cases Candidates
    lake env lean Tools/Axioms.lean                      # fails on any axiom beyond the three permitted ones
    bash measure/kernel.sh <work dir>
    bash trees/run.sh <analyzer bundle dir> <work dir>   # needs Node and the built analyzer module
    lake build expected && .lake/build/bin/expected bq
    python bq/compare.py

Nothing here connects to BigQuery. The answers were obtained separately, once per statement, in one
development environment, and hold no project, job or location.

## The comparison with BigQuery

`bq/expected.json` holds the outcomes the present definitions permit; `bq/answers.json` one observed
answer per statement. 71 statements, 68 modelled, all agree.

* 64 modelled statements: the expectation was written before the answer and has not changed since.
  `bq/expected-before-answers.json` is the file of the first 58 statements as it was before any answer.
* 14 (`ANY_VALUE`): the expectation was narrowed after the answer, from the documentation.
* 49, 58, 70: modelled after the answer.
* 17, 38, 71: not modelled, the answer is only recorded.

The change of the model after the review (rows that a condition drops) changed none of the 69 earlier
expectations: the comparison had not shown the defect.

Agreement of finitely many runs is not a proof. It does not show a permitted set that is too wide:
the first `ANY_VALUE` permitted NULL, and the comparison still agreed.

## `measure/string-value.patch`

The change that adds a STRING value to a copy of `formal/` (10 files, 38 lines added, 10 removed): the
type, the value and every place that lists all types. No function, no order, no literal of the
analyzer. With it `lake build Flowtract Reader Translator Verifier Generator` ends with one failure, an
example that expects a STRING column to be left out (the patch puts `sorry` there). It was
reconstructed after the review; the first record named 9 files and had missed `Verifier/Instructions.lean`.

## What failed or is missing

* The first version lost the possible error of a dropped row at an aggregation, a window, UNNEST and a
  join without a partner. `GModel.Early` was missing; it is the theorem that finds this.

* `omega` alone did not prove the calendar facts; a finite check over 400 years and monotonicity did.
* The kernel does not evaluate `String.toUpper`; `UPPER` is defined on lists of characters, ASCII only.
* Not modelled: a NULL element in an array of the result (17), RANGE frames (38), OFFSET, collation,
  comparison of arrays and structs, GROUPING SETS, FLOAT64, NUMERIC, TIMESTAMP.
* The type of a literal is not carried (`Expr.lit`), so the static check refuses a NULL literal.
* No conversion from the resolved tree exists; the correspondence of node kinds was read by hand.
  That the SQL text of a comparison query and its `Rel` say the same is written by hand as well.
