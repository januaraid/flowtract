# Operations: what was changed for points 2 and 3 of HANDOVER.md

Every changed statement with its name, what it said before, what it says now, and why. Written by the implementing AI; nothing here is approved.

## Point 2: a declared table that an operation of the closure makes

Was the comparison there? No. Later statements were analysed with the declared columns of such a table, and nothing compared them with the
columns the operation makes. The comparison was added first: `Translate.declaredAs` (names without letter case, types, order; REQUIRED and
lengths are not compared), `declaredFault?`. A difference is refused with exit code 3 (`stopInput`) and both lists of columns.

New theorems: `Translate.step_made_declared` (for a delivered translation, a declared table that an operation leaves has the columns the
operation makes), `Translate.declaredFault_none`, `Translate.waits_before`, `Translate.mapM_ok_of_mem`.

| Name | Before | Now | Reason |
|---|---|---|---|
| `Delivered.inputs` as `run_facts` describes it | all declared tables the closure reads | those that no operation of the closure leaves | the premise about the state before the run is not needed: every reader reads the version after the operation |
| `Delivered.Ordered`, `step_operations` | an operation's table is covered by no wildcard input | also: the operation does not read the table before it writes it, and no input has its name | stronger; it is the ground for leaving the premise out |
| `run_assembled` | the assembled translation | also: `declaredFault?` found nothing | carries the new check |
| `isPlaced`, `node_facts` | a name read is a node before, or an input | or a table an operation before leaves | such a table is no input any more |
| `step_reads_declared` | what a node reads or depends on is a node before, or an input | or a table that an operation leaves (reads: an earlier operation; dependencies: an earlier one or the node itself) | the same. The conclusion is a weaker disjunction, but says who makes the table |
| `Delivered.steady` | the inputs without those an operation writes | removed; `inputs` is this list now | `inputsUnchanged_listed` and the premise speak of `inputs` |
| `operationPremise` (text, also in Japanese) | the declared table has its declared columns before the run | nothing is assumed of it for the time before the run; its columns were compared | follows the model |
| `Verify.graphOf` | a declared table is a node of its own | a table that an operation leaves is represented by the operation (`Delivered.maker`) | the dependencies stay complete |
| `dependencyName` -> `dependencyNames`, `readsDeclared` | what a node may read of a dependency: one name; a declared source an operation writes counted as "after the run" | the names it may read: of an operation also the version after the run of those of its tables that the reading node declares itself | with the table replaced by the operation in the graph, the check of `verify` refused what `translate` had delivered; found by a run of `verify` |
| `verify_reads_declared` | `t = dependencyName gr d` | `t ∈ dependencyNames gr node d` | follows it; not weaker, see "The check of the closure in `verify`" |

## Point 3: an operation that keeps its own table (CREATE TABLE IF NOT EXISTS, then DML)

Such an operation is now an updating node (`Tree.Stage.update`, without a full refresh): the same statements are read twice, once as if its
table were not there and once with the table that the creation leaves (`Translate.keptStep`, chosen by `Translate.keepsOwn`). The table as it
is before the run is an input of the goals; that it has the columns of the creation, if it is there, is an outside premise that is listed.
Before, every such operation was refused with 4.

New theorems: `keptStep_done`, `operationStep_done` (restated for both kinds of operation), `Origin.isView` and `NodeFacts.atReading` (restated),
`refuses_keptStep`.

| Name | Before | Now | Reason |
|---|---|---|---|
| `Translate.Origin` | no constructor for these operations | constructor `keeps`: creation and update both come from the one SQL of the operation, no full refresh | says where the trees come from; the other constructors are unchanged |
| `Translate.Chosen` | the same | constructors `first` (no table) and `again` (table there) | the statements such an operation sends in a run; both are the same texts |
| `step_update_shape` | the texts of the update are `jobsOf … .incremental` | these, or the node is an operation and the texts are those of its creation | the theorem is about every node with an update stage, and now covers these operations too. The disjunction names the kind of the node, so for incremental tables nothing is lost (an incremental table is no operation) |
| `step_view_statements` | cases of `Origin` | also the new one (impossible for a view) | follows `Origin` |
| `graphOf` / `graphKind` | incremental if the artifact declares it | incremental if the stage is an update | the version later nodes read is the one after the run |
| report (`PartReport.keeps`), `assess` | "keeps its content" from the declaration of the artifact | from the stage, so also for these operations | the reader must see both cases |

Refused with 4 and a reason, on purpose: such an operation that writes or drops another table that is no temporary one; one that has only CREATE TABLE IF NOT EXISTS and no
later statement that writes the table (an existing table would stay as it is, whatever is in it); CREATE TABLE IF NOT EXISTS on a table that is
not the operation's own; DML on the own table without a creation in the script (its columns are unknown); an operation that does not declare
its table (`hasOutput: true`).

## The check of the closure in `verify`

`verify` builds the dependency graph of the translation it holds and checks the closure on it again (`identityOk`). One right project was refused that
way (repaired in 3eac991). Now it is proved in general that this does not happen.

**One definition.** What a node may read is `stageDeclared` (formal/Flowtract/Verification.lean). `Translate.step` checks it of its own result on the
graph `Delivered.graph` (the field `reads` of `Delivered.Checked`, `Delivered.readsAgree`); `verify` checks it again of the definitions it resolved
(`readsDeclared`). The graph is built by one definition too, which stood in Verify/Run.lean and now stands in Translate/Delivered.lean.

**Theorems.** `Verify.delivered_accepted`: if `step` delivered the translation and its identities resolve to the nodes of the model (`premisesOk`), then
`identityOk` holds. Its parts: `Translate.step_graph` (`checkClosure` accepts the graph of a delivered translation), `Translate.step_apart` (names of nodes and
inputs are all different), `Translate.step_needed` (every node is the target or a declared dependency; a dependency stands before),
`Delivered.graph_find`, `graph_resolve`, `maker_left`, `maker_same`, `maker_input`, `maker_node`.

**What `verify` still checks, and why.** Everything it checked before: `Delivered.Checked` (failure: 5), `premisesOk` and `identityOk` (failure: 3).
One exit code moved: a held translation in which a node reads an undeclared table now fails `Checked` first and ends with 5, before with 3 through `identityOk`; it
is no translation `translate` delivers, so the fault is not in the user's input. The theorem speaks of
what `step` delivered; whether the value `verify` holds is that one is what these checks are for (an altered or mixed-up intermediate result).
`Checked.reads` is computed, not proved of every input: a stage that reads an undeclared table can only come from an analyzer that answers with a
table it was not given, and then `translate` itself ends with 5.

**The strength of `verify_reads_declared`.** From 3eac991 to 8d2f5ae it did not notice this wrong input: an operation `op` leaves a second table `w`; a later
node declares `op` only, and its processing reads `w` after the run. The graph had replaced `w` by `op` and did not say whether the node declares `w`. The mirror image went unnoticed too: the node declares `w` only and reads the own table of `op`. (`step`
refused both for a node that is one query; for scripts and updates they rested on the analyzer, which is given the declared tables only.) Now each node
of the graph carries the tables of operations that it declares itself (`Dependency.Node.leftDeps`) and the operations that stand there only for such a table
(`standIns`); the first may be read, the own table of the second may not. No right project is refused by it: that is
`delivered_accepted`.

| Name | Before (8d2f5ae) | Now | Reason |
|---|---|---|---|
| `Dependency.Graph.written` | the tables operations leave, for the whole graph | removed; `Dependency.Node.leftDeps`, per node, only those the node declares, and `standIns` | the strength above |
| `dependencyNames g d` | every table the operation `d` leaves | `dependencyNames g nd d`: those of them that `nd` declares, and `d` itself only if `nd` declares it by its name | the same |
| `readsDeclared` | the comparison written out | the same comparison through `stageDeclared` | one definition for both sides |
| `Verify.graphOf`, `graphKind`, `kindOf` | in Verify/Run.lean | `Delivered.graph` (with `graphNode`), `CoreNode.graphKind`, `kindOfName` | `step` uses them too |
| `Delivered.Checked` | seven parts | also `reads` | stronger |
| `Merge.Rules.upsert_rows`, `updateOnly_rows` | the clause writes the source's row for every pair of rows | only for the pairs that ON matches | weaker hypothesis, so stronger |
| `Merge.upsert` | the lemma for MERGE on a key | the same statement, now from the new `Merge.upsert_key`, whose hypothesis is asked only for rows with the same key | found by the trial with MERGE: an UPDATE that leaves the key column out, as people write it, could not use the lemma |

## Runs of the product on altered artifacts

A finite number of runs, on Linux only, with the analyzer module of the branch `wip/d19-analyzer`; no proof. The compile results were ALTERED from
testdata/shop/artifacts/real/dataform/compile.json (one operation replaced or added); they are no output of a CLI and are not committed.

| Case | `translate` | `verify` |
|---|---|---|
| a declared table an operation makes, read by the target | 0; the table is not among the inputs | 0, established |
| the same, the declaration has another order or another type | 3, both lists of columns | |
| the same, DML on the table, CREATE TABLE IF NOT EXISTS, or a plain CREATE TABLE | 4 | |
| CREATE TABLE IF NOT EXISTS on the own table, then INSERT | 0; both cases, the expected columns listed | 0, established, under an assumption about the rows before the run |
| the same, no assumption stated, with a row of a negative amount before the run | 0 | 1, the counterexample confirmed, the case and the row before the run shown |
| the same with MERGE | 0 | 0, established, under the assumptions that the keys of the source and of the table before the run are unique and not NULL |
| the same with a temporary table and DELETE | 0 | 0, established |
| the same, read by a later node | 0 | 0, established |
| the same, dropped and made again with IF NOT EXISTS; with CREATE OR REPLACE afterwards | 0 | |
| a table an operation leaves, read by a node that declares the operation only: a query; a script | 3; 4 (the analyzer does not find the table) | |
| CREATE TABLE IF NOT EXISTS alone, also with AS SELECT | 4 | |
| DML without a creation; another table written too; DROP at the end; no `hasOutput` | 4 | |

Not altered: the committed examples `IncrementalTest` (`mart.orders_current`) and `AppendTest` (`staging.order_events_log`) with the committed compile result: `verify` ends
with 0, established. The proofs and the counterexample of these runs were written by the implementing AI and are not committed.

`assess` was run on four of them and gives the same judgement.

## Review

One review by another AI session, which did not write the change (read-only): no critical or major finding, eight minor ones. Answered: the premise about
operations and the text of the expected columns no longer say something false of a kept table; the conditions and the trust statement name these operations;
the loss in `verify_reads_declared` was recorded and is repaired now; a script that drops its table and makes it again is no longer refused with a false reason; the runs are
recorded. The answers were not reviewed again. It is no proof and no approval.

A second review by another AI session, of the check of the closure in `verify` (read-only): no critical finding, one major, six minor. Major: a node that declares only the
second table of an operation could still read the operation's own table; repaired with `standIns`. Minor: a wrong and a moved exit code in this file, a premise left out in two
texts, a list of checks, open places in this file, the guide without `Merge.upsert_key`; all corrected.
