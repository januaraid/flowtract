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
| `verify_reads_declared` | `t = dependencyName gr d` | `t ∈ dependencyNames gr d` | follows it. Not weaker for tables, views and updates (one name, as before); of an operation it says that the reader depends on the very node that leaves the table |

Open: no theorem says that `verify` accepts the closure of every delivered translation (`identityOk` of the request). The part about the
order of the closure (`checkClosure`) looks provable from `step_reads_declared`, `step_operations` and `step_closure_exact`; the part about
the names the stages read (`readsDeclared`) has no theorem to start from yet. Until then a run of `verify` is the only evidence.

Effect on users: an assumption about a table that an operation of the closure makes is no longer about a legitimate input and ends with 3; a
declaration whose columns differ from what the operation makes ends with 3 (before: translated).
