# A candidate base model for a wider range of GoogleSQL

Research prototype. It is neither product code nor part of the formal specification; nothing in
`formal/` or the product depends on it. Written by the implementing AI, not reviewed, not approved.
Findings and recommendation (Japanese): `docs/googlesql-model-study.md`.

## Contents

| Path | What it is |
|---|---|
| `GModel/` | values, functions, expressions, relational operators, general laws, static check, nodes |
| `Cases/` | nine business cases (P1 to P9), the shop sample redone, boundary cases |
| `Bridge/` | the present model of `formal/` inside this one: established verifications agree |
| `Candidates/` | alternatives that were compared: typed rows, relation and list for nondeterminism, strings in the kernel |
| `trees/` | statements and the resolved trees the pinned analyzer gives for them |
| `bq/run1`, `bq/run2` | queries, permitted outcomes and observed BigQuery answers |
| `measure/` | kernel evaluation times: script and one result |

## Reproduce

Run from this directory, with the Lean toolchain of `lean-toolchain`.

    lake build GModel Bridge Cases Candidates
    lake env lean Tools/Axioms.lean                      # fails on any axiom beyond the three permitted ones
    bash measure/kernel.sh <work dir>
    bash trees/run.sh <analyzer bundle dir> <work dir>   # needs Node and the built analyzer module
    lake build expected && .lake/build/bin/expected bq/run2
    python bq/compare.py bq/run2

Nothing here connects to BigQuery. The answers were obtained separately, once per statement, in one
development environment, and hold no project, job or location.

## The two runs

* `run1`: 58 statements. `expected.json` is the file as it was before any answer: 54 modelled, all agree.
* `run2`: the same 58 and 11 more, with the expectations of the present definitions. 67 modelled, all agree.
  After the first answers the model was changed in two places: subqueries in unchosen branches (49) and
  `ANY_VALUE` (14, from the documentation). 58 was modelled then too. The expectations of 59 to 69 were
  written before their answers.

Agreement of finitely many runs is not a proof. It does not show a permitted set that is too wide:
the first `ANY_VALUE` permitted NULL, and the comparison still agreed.

## What failed or is missing

* `omega` alone did not prove the calendar facts; a finite check over 400 years and monotonicity did.
* The kernel does not evaluate `String.toUpper`; `UPPER` is defined on lists of characters, ASCII only.
* Not modelled: a NULL element in an array of the result (17), RANGE frames (38), OFFSET, collation,
  comparison of arrays and structs, GROUPING SETS, FLOAT64, NUMERIC, TIMESTAMP.
* The type of a literal is not carried (`Expr.lit`), so the static check refuses a NULL literal.
* No conversion from the resolved tree exists; the correspondence of node kinds was read by hand.
  That the SQL text of a comparison query and its `Rel` say the same is written by hand as well.
