# Hand-over of the part "nodes" (operations, tables made by programs): what is open

Point 1 is solved and committed on `d19-nodes` (6120fbb7, then 979b3bb2); point 2 is solved (out/nodes-cloud/CHANGES.md); point 3 is solved (the same file). Work on a branch made from `d19-nodes`. That state contains `d19-incr` at 575281fe and with it `d19` at b069d2b0. All paths below are
relative to the root of the repository. The analyzer module is not needed for any point here: everything is Lean. What only a machine
with the module can do is named at the end.

## 1. The composed theorem for operations: SOLVED, nothing open

`Flowtract.Translate.step_statements` (formal/Flowtract/Translate/Sends.lean) says for a delivered translation: in every case the
delivered trees permit exactly the rows of the target, and an error exactly where, the statements of all nodes permit them when run
one after the other. On `d19-incr` it covered queries, scripts with one table and updates. Here it also covers operations, that is,
the hypotheses of `Tree.script_tables` are discharged for what `step` delivers. How:

* `Tree.Work.script` carries a list `outs` of (table, name under which later nodes read it) instead of one table; `Tree.Left` says what
  a script leaves; `Tree.Works.Ev.script` hands exactly these tables on (formal/Flowtract/GoogleSql/Tree/Script/Runs.lean).
* `Tree.Turned` has the constructor `tables` (from `Script.tables`) beside `script` (from `Script.nodes`); `Turned.same` is the one
  place where `script_nodes` and `script_tables` are used. A piece no longer needs a table of its own: an operation may leave none.
* `Tree.Stage.left` lists what a stage leaves; `Stages.hides` counts a name as inside only if it is not in that list. Before, the
  second table of an operation would have counted as inside, and `Checked.apart` would have refused its readers.
* Considered and not done: keeping one `target` per script and treating the other tables as nodes of their own (the statements of one job
  cannot be split); and `step_made` for every node (false for an operation without output, so it asks `own? ≠ none`).
* `Translate.Sends.operation` states what an operation sends; `step_left`, `step_owner`, `node_piece` give the facts from the checks.

What the theorem does not say, and what no theorem says: which error occurs; that replacing variables and temporary functions when the
statements are read keeps their meaning; that BigQuery cuts the text at the same places.

## 2. A declared table that an operation creates itself: SOLVED (what follows is the plan as it was; result: CHANGES.md)

Today a table that a declaration of the project names and that an operation of the closure writes stays in `Delivered.inputs`. So the
goals assume, for the state before the run, that it has the declared columns (`Verify.InputRow`), and the report asks to confirm that.
The node after the operation reads the name `after w`, never `w`, so nothing in the model needs the assumption.

Plan:
* Definition: a declared table `t` is *made in the run* if an operation of the closure leaves it (`Stage.others`, or its `outs`) and no
  tree of any case scans the name `t` itself (`Scan.only` over `Stage.every`). `operated` already refuses an operation that reads such a
  table before it writes it, and `writeFault?` one whose readers do not wait, so the second half should always hold: keep it as a check.
* Leave these tables out in one place, `Translate.finalDecls` and `assembled.inputs` (formal/Flowtract/Translate/Step.lean), from one
  filtered list of sources that both use. `Assess.finished` (formal/Flowtract/Assess/Once.lean) mirrors `finished`, and `finished_eq`
  must hold again.
* The analysis of a later statement still gets the declared schema of `t`: the analyzer needs columns. `nodesConv` compares nothing with
  it. To be proved or refused: the columns the operation gives (`Stage.columnsOf`) are those the later statement was analysed with, by
  name, type and order. If this is not checked today, add the check first; without it the removed assumption hides a mismatch.
* Theorems that name `f.static.sources` or `d.inputs` and need the filter: `Fixed` facts (`sources`, `apart`), `run_facts`,
  `step_inputs`, `step_tables`, `step_operations` (last conjunct), `node_facts` (`isPlaced`: such a table is placed by the operation),
  all in formal/Flowtract/Translate/StepSound.lean; `Delivered.steady`; the premise that the inputs stay unchanged.
* When the assumption must stay: the operation uses `CREATE TABLE IF NOT EXISTS` or reads the table first. Both are refused for foreign
  tables now, so state that instead of adding a case.
* A plain `CREATE TABLE` fails when the table is there. The semantics has this case through `Names.has`; where the name is unknown, the
  statement asks for its absence. Look at what the goal says about it before the declaration is dropped.
* New condition or a sentence in the existing one on operations in formal/Flowtract/Traceability.lean, with the theorem
  "no input of a delivered translation is left by an operation of the closure".

## 3. Operations that keep their own table (`CREATE TABLE IF NOT EXISTS`, then DML): SOLVED (what follows is the plan as it was; result: CHANGES.md)

`Core.Stage.update` can carry them; no new kind of node is needed.
* Which: `kind = operation`, own output declared, the first statement about the own table is a `CREATE` with `CreateMode.keep`, and
  `Script.outside` gives no table but the own one. Everything else stays with `operationStep`. DML on the own table without a creation
  in the script stays refused: its columns are unknown.
* Creation: the script read from `.start n.name none`, start names with `has := (n.name, false)`, last content `after n.name`
  (`createScript`). Update: the same texts read from `.start n.name (some own)`, where `own` is the table the creation leaves
  (`updateScript`). No full refresh. The stage is `.update c u none`.
* Reuse from `updateStep`: `madeAs`, `Script.keepsColumns`, `Script.keepsLimits`, `checkScopes`.
* `Origin` (StepSound.lean) and `Chosen` (Sends.lean) get a constructor each; `node_piece` then follows the case `update` already there.
* `movedAfter` uses `source.isUpdate` and needs nothing. `Assess/Diagnosis.lean` decides "moved" from `n.incremental` and must also see
  these operations; its request lists must ask for the second reading (path "incremental").
* The state before the run becomes an input of every goal, as for incremental tables: wording of `Verify.statePremise`, the report by
  statement (`Report.statementCoverage`) and the guide speak of "incremental update" and must also fit an operation.

## Rules that are easy to miss

* Lean 4.36; an unused simp argument or variable is a build error here. No `sorry`, no axiom, no `native_decide`.
* A definition that a condition mentions needs a reading phrase (formal/Flowtract/Words/Parts/Incr.lean, Words/Conversion.lean).
* Never weaken a theorem or refusal silently; write name, old, new and reason into the state file.
* Do not edit CLAUDE.md, docs/completion-plan.md, docs/approvals.md. Do not regenerate fixtures, help tables, saved results or the
  viewer module; list what needs it.

## What only a machine with the analyzer module can do

Done on Linux (CHANGES.md, "Runs of the product"). Runs of `translate`, `instruct`, `verify` and `assess`. After points 2 and 3: the operation cases again, a new case with
`CREATE TABLE IF NOT EXISTS` for `verify` and `assess`, and the incremental tables of the fixtures.
