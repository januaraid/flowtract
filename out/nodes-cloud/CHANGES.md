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
| `Dependency.Graph.written` | the tables operations leave beside their own (names) | each with the operation that leaves it | a table alone does not say on which node a reader has to depend |
| `dependencyName` -> `dependencyNames`, `readsDeclared` | what a node may read of a dependency: one name; a declared source an operation writes counted as "after the run" | the names it may read: of an operation also the last version of every table it leaves | with the table replaced by the operation in the graph, the check of `verify` refused what `translate` had delivered; found by a run of `verify` |
| `verify_reads_declared` | `t = dependencyName gr d` | `t ∈ dependencyNames gr d` | follows it. Not weaker for tables, views and updates (one name, as before); of an operation it says that the reader depends on the very node that leaves the table, and no longer that the name of the table itself is among its declared dependencies (before, the declared source had to be). `step` refuses an undeclared read of a node that is one query; for scripts and updates the analyzer is given the declared tables only |

Open: no theorem says that `verify` accepts the closure of every delivered translation (`identityOk` of the request). The part about the
order of the closure (`checkClosure`) looks provable from `step_reads_declared`, `step_operations` and `step_closure_exact`; the part about
the names the stages read (`readsDeclared`) has no theorem to start from yet. Until then a run of `verify` is the only evidence.

Effect on users: an assumption about a table that an operation of the closure makes is no longer about a legitimate input and ends with 3; a
declaration whose columns differ from what the operation makes ends with 3 (before: translated).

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

## Runs of the product on altered artifacts

A finite number of runs, on Linux only, with the analyzer module of the branch `wip/d19-analyzer`; no proof. The compile results were ALTERED from
testdata/shop/artifacts/real/dataform/compile.json (one operation replaced or added); they are no output of a CLI and are not committed.

| Case | `translate` | `verify` |
|---|---|---|
| a declared table an operation makes, read by the target | 0; the table is not among the inputs | 0, established |
| the same, the declaration has another order or another type | 3, both lists of columns | |
| the same, DML on the table, CREATE TABLE IF NOT EXISTS, or a plain CREATE TABLE | 4 | |
| CREATE TABLE IF NOT EXISTS on the own table, then INSERT | 0; both cases, the expected columns listed | 0, established, under an assumption about the rows before the run |
| the same with MERGE; with a temporary table; dropped and made again with IF NOT EXISTS; read by a later node; with CREATE OR REPLACE afterwards | 0 | |
| CREATE TABLE IF NOT EXISTS alone, also with AS SELECT | 4 | |
| DML without a creation; another table written too; DROP at the end; no `hasOutput` | 4 | |

`assess` was run on four of them and gives the same judgement.

## Review

One review by another AI session, which did not write the change (read-only): no critical or major finding, eight minor ones. Answered: the premise about
operations and the text of the expected columns no longer say something false of a kept table; the conditions and the trust statement name these operations;
the loss in `verify_reads_declared` is recorded above; a script that drops its table and makes it again is no longer refused with a false reason; the runs are
recorded. The answers were not reviewed again. It is no proof and no approval.
