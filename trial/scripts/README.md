# Trials: scripts with branches and loops

Four scripts as people write them, each with one requirement and its proofs, and two of them altered so that
the requirement is violated, each with a counterexample. All names and data are fictional. This is a record of
trials, not a part of the product and not a permanent test; the branch is not joined.

`altered.json` is a compiled artifact **altered by hand**, not output of the Dataform CLI. `script.sql` is the SQL in it, for reading.

| folder | script | what is proved or refuted | `verify` ends with |
|---|---|---|---|
| `merge-or-insert` | `IF EXISTS` … `MERGE` `ELSE INSERT` | no missing order number, one row per order | 0 |
| `days-loop` | `FOR` over three dates, `DELETE` and `INSERT` per day | the rows of each day are the orders of that day, with multiplicity | 0 |
| `two-loops` | two `FOR r` of different types | every row has an order number of the source and a mark that order may have | 0 |
| `declared-key` | a declared key, DML under `IF`, `NOT IN` in the `ELSE` side | no missing order number, one row per order | 0 |
| `days-loop-counterexample` | `<` instead of `=` in the `DELETE` | the requirement is refuted | 1 |
| `declared-key-counterexample` | the `INSERT` of the `ELSE` side without `NOT IN` | normal execution is refuted: the declared key is broken | 1 |

With the executables built (`lake build` in `formal/`, `cargo build --release` with the analyzer bundle):

    bash trial/scripts/run.sh days-loop instruct
    bash trial/scripts/run.sh days-loop verify

`Goals.lean` is written by `instruct`. The instructions and the work package that `instruct` writes beside it are not kept here.
A committed proof is no verification result: only the report of a run of `verify` is one.

Last run of `instruct` and `verify` on all six: 2026-12-27, Linux x86_64, with the sources of commit 6298bf0a. The goals written were the same bytes as before, and no proof was changed.
