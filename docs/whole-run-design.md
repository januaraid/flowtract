# The theorem about the whole path: design

Written on 2026-12-29 by the implementer (P1-8 of phase 20), not reviewed and not approved. Chapter 1 says what is built; chapters 2 to 5 are the survey made before, of b9646535, and are not kept up to date. It goes on from docs/written-run-plan.md. Sizes are estimates.

**Decisions of the implementer on the open points.**

1. The premises of the theorem are exactly the sentences the report prints; each gets a typed kind, and its text is a function of the kind (W2).
2. The sentence "every node ... succeeds" is split: the order and the completeness of the run, and the absence of failures that come from outside the model (rights, quota, infrastructure), stay premises. The absence of errors of the SQL is a conclusion and is no premise in any form.
3. The sentences on the default collation, on rows that are left out and on the number of evaluations stay printed premises and do not become trust. The reference meaning permits the behaviour (through its `World`), and the premise excludes it. So nothing is added to the trust boundary.
4. The hypothesis on sizes has to say what the printed sentence says: numbers of the written run, not of every plan. If the theorem cannot be proved from that, the construct is changed or refused; the sentence is not widened quietly.
5. Constructs without a theorem at the end of the phase are refused (P1-10), those that today are accepted with a warning beside exit code 0 included.

Builds on docs/written-run-plan.md (target sketch, table of assumptions). What this adds or corrects: the reference side starts at the artifacts' JSON and not at Flowtract's
texts; every permitted order and parallel running; no `Case`, `RunWorld`, `Setting` on the reference side; every premise is the meaning of a printed sentence.
Nothing here is proved except what is marked. "Tool" = Dataform or dbt.

## 1. The statement

State of 2026-12-29, branch d20-sound. The definitions and the theorem are in `formal/Flowtract/Whole/`; no `sorry`. The first draft of the statement (Git history of this file) was changed after an independent look: one visible structure for the trust, a record of the run
instead of an end state, names and premises defined for a stopped run too, no outcome that disappears.

**Proved to the end: one Dataform table that one query makes anew from external inputs** (`one_table_verified`, Whole/Slice.lean; axioms `propext`, `Classical.choice`, `Quot.sound`). In words: if `verify` ends with 0, then in every run that satisfies the printed premises, the node
ends (no error, no place without a meaning, no endless run), whoever reads the target afterwards finds something, and whatever is found is a table that satisfies every formalized postcondition and has the columns of the specification. The columns are those of what is found under the name, not of the statement that made it. (For a table there is one content only, `one_verified`; for a view whose
functions have no fixed value two readers can differ, and the claim is written so that it can be extended to it.) Not covered: more than one node, incremental tables, statements around the query, dbt, views as the target.

**`verify` ends with 0 for pipelines outside this range as well, and this theorem says nothing about them.** There the guarantee rests, as before, on the theorems of chapter 2 and on the stated trust between them.

Hypotheses and their classes:

| class | hypotheses |
|---|---|
| translation, read from the output | `hstep` the translation, `hcs` the contracts, `h0` exit code 0; restriction to the smallest pipeline: `hone` one node, `hv` no earlier state read, `hx` no expiration declared, `hq` the node sends only its query |
| facts of the Lean kernel | `hshape`, `hf` |
| trust in outside products | `hsent` (`Sent`: what Dataform sends for the entry of the artifact), `hspoken` (`Spoken`: what the analyzer's answers say is what BigQuery does), `hl` (`Lawful`: the surroundings) |
| open | `hsays`: our reading finds in an answer only what the answer says (`Says`, a parameter). Until `Says` is a relation of its own, with a proof that two queries said of one answer are `Same`, our reading is trusted |
| premises the report prints | `hm` (every printed premise holds in the sense of `Setup.Means`), `hh` (`Happens`) |
| the author's names and stated assumptions | `hn` (`Setup.Names`), `hu` (`Setup.Timed`: whose moment a name of the model has), `ha` |
| what the letters stand for | `htarget`: the target of `S` is the table that the verification is about |
| the reader afterwards | `hbehind` (`Setup.Behind`: when it reads, and what stands then) |

Definitions, each with a sentence for a person in the file:

- `Site`, `Store`, `Act`, `Line`, `Sending`, `Node`, `Job`, `Jobs`, `Course`, `Record`, `IsRun` (Run.lean): the record of a run, a stopped run included. A table stands there with its columns (name and type) and its rows. A job begins with an empty memory; what has a dataset stays. A node begins after its dependencies ended. What a reader meets of a node that is not
  before it is the content before, after, or either while that node is under way (`Record.Shown`).
- What a node sends is a `Sending`: jobs one after the other, and between them looks at the warehouse (`Sight`), on which the rest may depend. A look fits what stands at that moment, not before the run; a tool that gives up ends in `Sending.stop`. A job is a list of `Line`s: a text, the acts
  BigQuery takes it for, and what the analyzer may truly say of it. So the acts and the premises that concern a statement come from the same list, and a text without a known answer concerns every premise.
- `Code.columns` (Columns.lean): the columns a piece of a script leaves. A straight piece decides them; a piece with branches, loops, handlers or calls may leave whatever some of its statements, in any order, leave. For such an update more is permitted than can happen, so a claim about the columns of
  its target may not be provable. Nothing that can happen is meant to be missing; this rests on the definitions being read, not on a theorem that compares them with BigQuery.
- `Nature`, `Lawful` (Lawful.lean): everything trusted about the surroundings, table below.
- `Departure`, `Happens`: what an ordinary run does not do. If one happened, the record may be anything. Only a printed premise excludes it.
- `Setup.Means` (Means.lean): what a printed premise says of a run, by the kind of the premise, without a default case. None says that a statement succeeds.
- `Course.stood` records which statement (job, act, place in the script with the round of a loop) stood at which number. `Code.Walk` (GoogleSql/Tree/Script/ReferenceStood.lean) is the script semantics with this record; `walk_run` proves that it permits the same ends. Premises, names and the
  clock are said of these moments only (`Setup.Stands`), and of the reader's moment where the target is a view.
- `Setup.Names`: which content the author's table names mean: a plain name, a reading with a name of its own, a table before its update. The same name with two contents during a run: every choice is meant. A reading that did not happen says nothing.
- `Setup.world`, `Setup.moment`: per name of the model the clock and answers of its own statement (`Setup.speak`). `Setup.Timed` takes a table from the names of the model to a node and the places in it (`Setup.wholly` for nodes of one statement). For a node with several statements `Setup.within` lets a name mean any statement of its node, and
  `timed_of` (Occurs.lean) turns the moments that a theorem on scripts finds into such a choice. Where the statement at a place stood once, the name has that moment (`Setup.Timed.only`). What is open: "Moments of a node with several statements" below.
- `Sent`, `Spoken` (Sent.lean): from the JSON of the artifact to texts, from texts to acts. What `Spoken` believes an answer to say is a parameter (`Saying`); as long as it is `readAs`, Flowtract's own `Tree.read` stands in the trust. That the reading loses nothing is `Tree.read_determines`; that it gives each part the right meaning is not proved, and a relation that can be read without the function is still to be
  written. `Speech` reads a text behind the texts before it in the same job. `Heard` is what this run holds of the analyzer about such a text, one case per way of asking, with an answer per statement in it; there is at most one (`Heard.unique`). `Tells` says which acts such answers state, one case per form of statement.
  A `BEGIN ... END` without a handler is the sequence of the acts in it, so a view that a block makes needs no form of its own.
  Both have a case for a query and one for a script. `step_scripts_heard` (HeardOf.lean) ties the answers about a script to what the step of this run asked. What the answers say of a script is a second parameter of `Tells` (`Writes`). Open: no such relation is given yet; what it has to state: "What an instance of `Writes` has to state" below.

Other results:

- `run_of_order` (RunExists.lean): every order that respects the dependencies has a run, without premises. `jobs_some`: jobs always end or stop.
- `concerned_printed` (Said.lean): where a departure has a say in a run of the one node, a printed premise excludes it. Which statements it has a say in (`Departure.Concerns`) is read from the analyzer's answer (time zone, DATETIME as text, keys: Depends.lean) or from the way the statement is written (errors of dropped
  rows, rows computed several times: GoogleSql/Tree/WrittenForm.lean, printed by `step_written_forms`), not from Flowtract's plan. So a premise that is no longer printed breaks the proof.
- `run_occurs`, `premises_met` (Occurs.lean): all hypotheses of `one_table_verified` about the artifact's node, the analyzer, the run, the premises, the names and the author's assumptions hold together, for every plain table of an artifact, every content of the inputs, clock, undetermined value and external answer that suits
  the premises in the sense of the goals, and for a target that is absent, a table with rows, or a view.
- `jobs_chain` (Chain.lean): the jobs of a node whose acts are all statements are, in the record of a run, its written jobs one after the other. If the node did not end normally, some job fails, breaks off with BREAK or CONTINUE, never ends (`Code.Breaks`: `Reference.jobs_permit` answers each with a failure of what was read, if that has a form of `Told` or `Matched` and the jobs are joined by `Between`, which is not proved of what is delivered), or
  is `ChainAstray`. The two cases of that, and what is shown of them (Astray.lean):
  - a statement writes a name that a view or another kind of object has. It was found there, not made by the job (`clash_found`); it stood there before the run or another node left it (`found_stood`); so it does not happen where neither is so (`clash_none`). `Adapter.plainObjectsPremise` says it for the names of Dataform nodes and kinds other than a view, the lines on the expected columns
    for a table found before an update. Open: a table that only the author's text names. `Adapter.completeRunPremise` covers it in words (no failure by something in the warehouse that a statement cannot replace); what is missing is that a clash with what stood there before the run is `Departure.failure`. That connection closes it.
  - a place permits no outcome. An accepted query or expression has one where its tables can be read, if it calls none of the functions the job sees (`query_speaks`, `eval_speaks`; `uncalled_follows`), and so has a CREATE OR REPLACE TABLE of it (`create_speaks`). Open, in this order: that the tables can be read at every moment at which a statement of a delivered node can stand (`TablesRun`, `world` of `create_speaks`), places that read a variable or call a function of the job, computed texts without a reading, a CALL of a procedure of which nothing is
    known, and the whole script at once.
- `established_occurs` (NotEmpty.lean): the same from what an established verification delivers. For such a table, with a proof of satisfiability of the assumptions, there is a run and a content for which every hypothesis of `one_table_verified` holds, so its conclusion is not about nothing. Asked besides: that the report has no premise about sizes
  (`hsizes`), that the assumptions do not tell moments apart (`hmoment`), and facts read off the translation (the node, its text, its kind). That the table `mart.valid_orders` of the shop sample meets the facts was looked at by running `translate`: a finite check, no theorem.
- `Dml.outcome` (GoogleSql/Tree/Script/ReferenceChanges.lean): INSERT, UPDATE, DELETE, TRUNCATE and MERGE have an outcome if every part fits (`Dml.Fits`), as `Stmt.outcome` says for a query.

### Trust: the fields of `Lawful`

| field | says | ground |
|---|---|---|
| `means` | functions in a statement mean what the reference semantics says | official documents; existing trust statement |
| `reads` | the same for the reader afterwards | the same |
| `content` | a statement sees exactly the rows of a table whose content is settled at that moment, in no order | documents on reading tables |
| `work` | no table is called `$recursive` | names of tables contain the dataset |
| `placed` | `start` speaks of the names of the nodes only | a convention, no trust |
| `fades` | rows go by their age only in tables of nodes that declare an expiration | the departure `aged` covers every other loss |
| `kinded` | under the name of a table or a view stands no function and no procedure | a convention, no trust |
| `looked` | what the tool saw before the run was there: the kind, and for a table its columns | behaviour of the tool |

### What an ordinary run leaves out, and the sentence that says so

`Excludes` (Means.lean) is the table; in short: others write (no interference), another artifact (unmodified output), other statements (standard statements), a job sent again (retry), the scratch table for comparing columns, part of the closure only or another order (completeness and
order of the run), a failure from outside the model (rights, quota, infrastructure), SQL refused as invalid (SQL validity), expiration, hidden rows, another default time zone, DATETIME written as text under such a zone, keys of Cloud KMS, a default collation, errors of rows that reach no function, a row that several rows
read computed more than once, an input or an existing table that differs from its declaration in something else than its rows, and any other printed sentence (`told`). The old sentence "every node succeeds" is split accordingly; the absence of errors of the SQL is a conclusion. `Lawful` describes ordinary surroundings; a run in
another environment is a run in which the departure happened.

### Columns of a table: what is supposed and what may stay without a proof

- The premise on the table before an update (`existingSchema`) covers its columns, too: names, types and order as the printed sentence lists them, not only the types of the values in its rows. That is more than before for an update and changes nothing for a table made anew.
- A claim on the columns of a target may have no proof where the script that makes it has branches, loops, handlers, RETURN or calls: `Code.columns` then permits what any sequence of its statements leaves. A proof exists where every statement that writes the table leaves the same columns. Way out for the author: make the table with its columns before the branch and only
  change rows inside it, or finish with one statement that makes it anew. Way out for us: follow the columns along the statements that stood (`Code.Walk` records them), when a case in practice needs it.

### Open in the statement

1. **`Fits` of what is delivered.** `Stmt.outcome` and `Dml.outcome` need every part of a statement to have a meaning (`Stmt.Fits`, `Dml.Fits`) and every function an outcome for all arguments (`Asks.answered`). No theorem says that what the translation accepts meets this. So inside one
   statement of `one_table_verified`, too, an outcome could be missing beside others. What this can and cannot do: "Where an outcome can be missing" below.
2. `told`: a sentence that has no departure of its own is counted only when it is printed. That it is printed when it is needed is not shown (operations, statements passed over, versions, materialized views, staleness: none of them occurs for the smallest pipeline). `concerned_printed` is about one node; for a view as the target the
   reader's own statement has to be added to what a departure concerns.
3. An input whose content changes while one statement reads it (an external table over files) is excluded by the premise on the input schema (`Setup.Kept`).
4. The premise on sizes is the one place where a premise names the model of Flowtract. The work on sizes is on a branch of its own.
5. For nodes that do not rebuild their table, that the sentences on retry, the scratch table and hidden rows are printed when needed is not connected (`ordinary` covers rebuilding nodes only).
6. Several statements in one node: see `Setup.speak`. No act for materialized views; no FOR SYSTEM_TIME AS OF; state read by a transaction.
7. `Sent` covers plain Dataform tables that read declared inputs. The block for a missing dataset: item 9; texts agree up to white space.
8. Sharpness (a violating pipeline has a run in which the conclusion fails) was not tried.
9. **A run into a dataset that does not exist** does not satisfy `hsent`. The tool then sends `create schema if not exists ...; begin ... end;` as the same job. No printed sentence excludes such a run. Way out: the proof that the wrapped job does the same to the tables (branch wip/d20-evid).
10. **When a premise is printed.** Proved: the sentence stands wherever a departure concerns the statement in the sense of `Departure.Concerns`. That this sense is wide enough is settled for some and open for others:
    - Dropped rows: settled by two theorems. Every aggregate or window function that can fail counts, and every external table function; that the others never fail is proved from the meaning of the tree (`agg_never`, `place_never`, Tree/NeverFails.lean). That the traversal overlooks no place is proved with the meaning of the
      statement (`Stmt.Ev.unfolded`, Tree/FormsAll.lean): where it finds nothing, the results of the functions that can fail may be anything, and the statement permits the same.
    - Default time zone: calls by the table made from the documentation (`zoneTable`; trust, with its source in `TrustBoundary.lean`). Every cast with a TIMESTAMP, every read of `@@time_zone`, and every constant and every word TIMESTAMP count, except a constant that is one text with its offset or zone; such a text is the same moment in every zone (`zoneNamed_same`). Open: a theorem from the reference meaning that a statement without any of these gives the same in every zone.
    - DATETIME: every statement with the type or the word. Keys: every call of a function that can use one, by the list of the model (`BuiltinFn.restsOn`).
    - **Computed again (`WrittenForm.again`): open.** Which functions give another value when computed again, and which rows are read by several, is decided by a definition that nothing compares with the meaning. Way out: a theorem that a statement with `again = false` has the same outcomes when its rows are drawn anew for each reader.
    - **Behind `SET @@time_zone`: open.** Whether a constant or a cast names its zone still decides there whether a script is refused (`Scope.leftOpen?`, `Translate.zoneFault?`), by tests that are not proved (`literalDepends`, `castDepends`, `structDepends`). `one_table_verified` speaks of no script.
11. **What stands under the name of a node.** The report says for Dataform tables and logical views that nothing, a table or a logical view stands there (`Adapter.plainObjectsPremise`; not for nodes that are materialized views themselves), and for dbt views that a view stands there or the run is a full refresh (`Adapter.viewOverViewPremise`). `Setup.States` turns both into what stood
    at the start. No sentence covers dbt tables over a materialized view, an external table or a snapshot, nor dbt views over such an object in a full refresh. A materialized view as a node has no form in the claim (`Thing.other` has no content and no act makes it), so nothing is said of a pipeline that contains one. Way out: a `Thing` and an `Act` of its own.
12. A ROLLBACK anywhere in a text makes the columns of every table of that text open. Way out: keep the columns with the saved state, as the rows are kept.
### Moments of a node with several statements

The theorems on scripts (`step_told_run`, `step_shown_run`) end with "there are moments for the names, which do not go back in the order of the statements (`Rising`), such that the run is one of the model". They do not say that the moment of a name is that of the statement which the name was made from. With
`Setup.within` and `timed_of` the claim for such a node therefore reads: there is a choice of moments, each one of a statement of the node that stood, for which the stated assumptions give the postconditions.

Nothing is lost by this where no postcondition and no assumption names a moment or a reading: neither changes with the choice. The report computes which ones name a moment (`namesMoment`, `momentsNamed`, and `momentsOpen` where it could not be read); names of readings are among the tables a statement names.
Normal execution is asked for every choice, so it loses nothing either, except through an assumption that names one.

Lost is, for a node with several statements only:

1. A postcondition with the moment of the run (`now`). The report says that it is the start of the statement that makes the table. The claim gives it for the start of some statement of the node.
2. A postcondition or an assumption with the moment of a named statement: the same.
3. An assumption about a named reading (`raw.orders@ops.load/tmp(1/2)`). Its author confirms it for the content that statement found; the proof may have used it for the content another statement of the node found.

So the general form is enough for the verifications of the first kind, and the exact place is needed for the other three. What it takes: the relation of the simulation (`Matched`) has to carry, beside the moment of a statement that was read, its place in the trail of `Code.Walk`, through every constructor and the lemmas for
rounds, calls, texts and transactions. Until then a claim for a node with several statements has to say "names no moment and no reading" as a hypothesis, computed from the report, and must not pass over it in words.

## What an instance of `Writes` has to state

`Writes blind text m as w` (`Scripting`, Sent.lean): the syntax tree `m` of the job text and the answers `as` to its statements, in the order of the text (`ScriptHeard`), say that `w` stands at the places of the tree. `w.parts` gives the code at a place that is no block, handler, IF, CASE, RAISE or RETURN, `w.acts` the acts of
an outermost statement that has no form in the memory of a script (views). It comes from what `Said/Told` and `Translate/Said` read; it is written there, against this list.

1. **In words of the answers.** It names the tree, the answers and the reference syntax (`Reference.Code`, `Dml`, `Stmt`), and no definition that plans, rewrites, prints or decides (`Script.steps`, `Script.items`, `Command` made for the plan, `Told`, `Matched`). Where one statement is read with Flowtract's reader, that is said beside it, as for `readAs`.
2. **A case per form of statement**, and for each: which answer belongs to it (the order of `as`, with the places that have none), and the code. The code is what is written: a DECLARE with its type, limit and default, `SET (a, b) = e` as one `fields`, one MERGE as one command, ALTER with the columns before it, WHILE, REPEAT, LOOP and FOR with their body and not with
   the rounds that were read, EXECUTE IMMEDIATE with the expression and not with the text that was computed, CALL with the name and not with the body.
3. **Every answer is demanded, and what has none is named.** For each statement that names a table, a function or a value the case asks for its answer. The statements without one are listed in a comment (at least BREAK, CONTINUE, RETURN, BEGIN TRANSACTION, COMMIT, ROLLBACK). Else `Node.Written` does not see all of the text and a premise can go unprinted.
4. **The limits of the tree.** What lies deeper than 64 levels, and a clause `codeOf` cannot take apart, is one statement of `parts.single`; the instance has no case for it, so nothing is claimed.
5. **Views.** `acts` is given for CREATE VIEW, DROP VIEW and a block without a handler that has one of them inside, and for nothing else.
6. **Settled** (`Scripting.Settled`): two `w` for one text give the same acts up to `Same`. Whatever is not determined by `m` and `as` (names made for `CASE x`, choices of the reader) may not show in the acts.
7. **It holds of what is delivered.** The counterpart of `hsays`: for every job of every script a delivered node was read from (`step_scripts_heard` gives the answers) there is a `w` with `Writes blind text m as w`. Without this the instance `fun _ _ _ _ _ => False` would do, and the trust would be empty.
8. **What was read stands for it.** For the `w` of 7: what was read for the job is in the relation of `Told` with `joined` of its acts, for the scene the job begins with (`Scene.first`). This is what `jobs_permit` takes; with 7 it replaces the premise "has a form of `Told`".
9. **As written.** `Code.Written` holds of the acts. It is the hypothesis of the theorems on runs and has to come from the instance, not from the caller.
10. **The place of a statement can be found.** From the place of a statement in the tree (`marks j a l`: job, outermost statement, place in its code) one can say which of the statements that were read stand for it, and the other way round. `Setup.Timed` needs this for the names of moments and readings.

### Where an outcome can be missing

The rules of the reference meaning are relations. A part without a rule has no outcome, and a claim about every outcome is silent about it.

**The goals cannot lose one.** A goal speaks about the plans (`Verify.postGoal`, `Verify.runGoal`), and there a run is a function (`Closure.run`): for every world, input and choice of the engine there is a result or an error. A goal is
empty only if nothing meets the premises, and every verification has to show one run that does (`Verify.satGoal`), all contracts included; a contract that permits nothing for some argument has no world and is caught there. So a missing outcome changes no verdict (for the cases of an incremental table the run is not asked for in each: see the end of this section). What it
can do is make the claim about the statements *as resolved or as written* say less than it seems to.

What has no outcome in the reference meaning, and whether an accepted statement can contain it:

| what | where | in what the conversion accepts |
|---|---|---|
| a column that is not there; a name without a table or an entry of WITH | `Scan.Fits`, `InSight` | no: the conversion looks each up (`Tree.Expr.run`, `Tree.Scan.run`) |
| a LIMIT, OFFSET or number of an aggregate that is no constant; an unknown kind of join or set operation; the wrong number of arguments of IF or CASE; a frame, NULLS or HAVING without a meaning | `Agg.Shaped`, `Win.Shaped`, `lazyShape`, `Scan.Fits` | no: refused (same theorems) |
| a function, cast, aggregate or window function without a meaning | `Asks.answered` | no. With a meaning, a function has an outcome for every list of values of the length of its arguments (`Tree.meaning`: the value or the error of an operation, the answer of the world) |
| a table function whose computed argument has the value that stands for an argument left out | `Asks.answered`, field `tvf` | no: the conversion takes constants only (`Tree.constsOf`). The condition, asked for all values, is still false there: it asks too much |
| INSERT, UPDATE, DELETE, MERGE: a condition or a value on a row on which only an engine that computes early needs it | `Dml.Fits` | no: every condition and value that is no column and no constant is also in a query of its own (`Target.beside`), and that query is converted |
| the body of a function of the script | `WholeDefs` | no: it stands in the statement when that is converted |

The column on the right is proved for a query as a whole and for each expression in it, on every row with the columns in question (`Tree.Progress`; for what is delivered `step_run`, `verified_run_exists`). **Not proved, only read in the code:** the rows for DML and for
bodies, and that the premises `Fits` and `answered` follow. No statement was found that `verify` could establish because an outcome is missing. This is a reading of the definitions, not a proof.

To be proved, in this order:

1. What `Scan.conv` accepts fits, and asks for what is answered: `Scan.Fits`, `Scan.Meets (.answered ..)`. The question about table functions has to be narrowed to the constants that are written. Then `Stmt.outcome` holds of every delivered query without a hypothesis of its own.
2. The same for the parts of a DML statement, from the conversion of the statements that `Command.nodes` makes of it.
3. The bodies (`WholeDefs`).

**Found: the premises can exclude each other in one case only, and nothing notices.** The goals are about every case of the tables that keep their content (absent, there, full refresh), but a run that meets the premises is asked for only in a case in which all of them are there
(`Program.satGoal`). In another case the premises can contradict each other. The goals are then empty for that case, and a requirement that every creation breaks counts as proved.

Example, with the program of `Verify.SameRefresh` (`Verify/CaseParts.lean`): the creation of `log` reads `t` once (`t@log/log`), the update twice (`t@log/log(1/2)`, `(2/2)`). The assumption declares `t` and all three readings, so `declaredFault?` accepts its names, and says: `t@log/log` has no rows, and `t` has rows.
In an update `t` stands for a reading of the update, and there is such a run: `satGoal` holds. In a creation `t` stands for `t@log/log`, and no run meets the premises. Checked in Lean, with the three permitted axioms: `satGoal`, `runGoal`, and `postGoal` for the requirement "`log` was there before the run".
The example stands at the level of the goals; it was not sent through `verify`.

Two premises can do this, because only they depend on the case: which reading a plain name stands for (`NamedBy (P.amongAt p)`), and the sizes the statements of the case measure (`Model.Fits`; read in the definitions, no example made). An assumption on a table says nothing where the table is absent, and the declarations, the contracts and the clock are the same in every
case.

Way out, proposed: ask for a run in every case (`∀ p, satGoal (P.at p)`), and derive it from the run in the full case by a theorem wherever a computation shows that neither of the two premises differs between the cases, so that an author writes more only where it matters.

## 2. The chain that exists

"Delivered" = its hypothesis is `step .. = .done ..` (or the outcome), so it is about the real path.

| # | from -> to | theorem (file) | hypotheses, who discharges them | about what is delivered |
|---|---|---|---|---|
| 1 | JSON -> recognised, unmistakable reading | `Dataform.read_usable`, `Dbt.read_usable`, `recognise_usable`, `delivered_usable` (Adapter/Usable) | none | yes |
| 2 | JSON entry -> texts of a RawNode | `EntryOf`, `settled_entries`, `settled_texts`, `settled_names`, `entry_texts` (Adapter/Settled) | none | yes; about the project's own texts, not the tool's statements around them |
| 3 | RawNode -> the jobs | `RawNode.jobs` (Adapter/Sent) | is a definition of Flowtract | NO theorem; stated as trust in Adapter/Script |
| 4 | order of nodes, declared reads | `step_needed`, `step_graph`, `step_reads_declared`, `step_target_own`, `step_names_apart`, `step_apart` | step | yes |
| 5 | bytes of an answer -> tree | `Proto.decode_faithful`, `Tree.read_determines` | answer belongs to the request (trust) | yes |
| 6 | job text -> read script | `step_forms`, `step_statements`, `step_pieces`, `OfJobs`, `OriginWith` (step_origin) | step | yes, existential `t before texts cmds start outs all names` |
| 7 | written `Code` -> branches of the read script | `Code.run_said`, `straight_sim` (Reference*), `step_said_run`, `step_live_run` (Translate/ReferenceLive) | `Says` (straight forms only), one job, `normal`, `Moments`, no copies, no split, `W.Views`, `W.there`, meanings of one product world | yes for the straight forms; the other forms are only `Matched` under assumed conditions |
| 8 | branches -> lines of statements | `step_branches_run`, `step_lines_run`; `verified_branches` (Verify) discharges `normal` from exit 0 | `Setting`, `History` parts, `LossPlaces`/`Lapsing` for expiry | yes, one node at a time |
| 9 | lines, others writing, expiry -> planned trees of the closure | `step_meanwhile` (Translate/Meanwhile) | `History`, `AsRead` | yes, whole closure; silent about getting stuck |
| 10 | trees of the script -> nodes | `Tree.script_nodes`, `step_sound`, `step_run`, `step_realized`, `step_failed` | contracts, `Conforms`, `Fits` | yes |
| 11 | changing inputs -> one database | `step_separate`, `Separate.ev`, `history_database` | `History`, `schemaHolds` | yes |
| 12 | model -> goals -> outcome | `goals_run`, `verified_run` (EndToEnd), `verified_history` (Lifted), `verified_run_exists`, `verified_output_columns` | `hstep hshape hf h`; `Conforms`, `Fits`, `ClockFits` of the planned model; assumptions | yes |
| 13 | premises listed | `step_premises_kept`, `*_listed` (Verify/InputPremises) | step | texts only; no meaning |

Joined end to end today: 8 -> 12 (one node), 9 -> 12 (closure, after the branches are chosen). Not joined: 3 with anything; 7 with 9; nodes with each other on the written side.

## 3. Gaps

A. Hypotheses nobody discharges
1. Links 7: `Says` for the forms "条件を仮定して済" of docs/script-forms.md (loops, FOR, block end, handler that fails, SET (x,y), CASE x, EXECUTE IMMEDIATE, CALL, procedures, functions, transactions, SET @@time_zone, last RETURN, ALTER of columns, passed-over statements, statements in parts).
2. `normal` in 7 is discharged only in 8 (`verified_branches`); the same argument (a failing run contradicts `verified_run`) does it in 7. It needs `Setting` for every world `E'` the lemma quantifies over: sizes and conformity must hold for all of them, not for `E` only.
3. One product world: the reference has one `World` per node with free answers; 12 needs one `RunWorld`. For the script of one node it is proved: `Core.conforms_voiced` builds the world from the answers per statement, and `Translate.step_answered_run` says the delivered theorem for them. For the run of a whole pipeline three things are missing in `Whole`:
   - **names of places.** `Lawful.means` takes the answers of a node at places that bear the name of the node. `Setup.world` looks for them under the name of the model. For a node of one statement the two names are the same; for a node of several (`T@1`, `T@2`) they are not, so the world of the run would hold answers that nobody gave. Needed: that a name of the model has the answers of its node (`World.voiced`), said for the places of a node, so that nothing changes for a node of one statement.
   - **promises over the whole run.** `Setup.States` says of a contract that every statement by itself conforms. "Same result in the whole run" is a promise about two statements, and the printed sentence says it; the premise has to say it too (`Contract.Kept.same`, `.beside`).
   - **the reader.** For `Scope.apart` only the target may be answered by the reader; `Setup.Timed` lets a name whose statement did not stand take the moment of the reader.
4. `Setting.sizes`, `.clock`, `.named`, `Program.moment` speak about the PLANNED model (`forall E' st`). A user can only confirm sizes of the real run. Missing: "sizes along every written run => `Fits` of the model for the plans that matter". As it stands (`forall st`) this is false in general: a planned intermediate count need not be one of the written run. Either `verified_history` is restated for the one `st` that realises the run (possible: `step_sound` picks it), or the sentence says what it means. This is the hardest open point outside the scripts.
5. `Regular`, `Fits (H k)`: from `schemaHolds` (done in `verified_history`), not carried to 7/8.
6. `W.isZone`, `World.refuses`, `World.Confirmed`, `Alterable`, answers with the declared number of columns: printed as sentences, assumed as hypotheses, no tie between the two.
7. "No table has the name given to a variable": true by `step_checked.named`, not joined.

B. Outcomes and rules missing on the reference side
1. `unknown` and `Forever`: 7 says nothing about them (9 neither about getting stuck). The theorem excludes them.
2. `Code.Run` has no loss of rows between statements (stage 4 of written-run-plan 6).
3. Several jobs; copies (`works_on_copy`); others writing a table during the script (`written_alone`). These three are WARNINGS: `verify` ends with 0 beside them although no theorem covers them.
4. Query-only nodes and views (`OneQuery` branch): no `Code`. The tool sends CREATE TABLE AS / CREATE VIEW for them, so this is link 3 again plus one step rule each.
5. Views read later in the run: `Origin.view_permitted` uses the delivered tree; materialized views only per statement.

C. Objects that are not tied, or tied only existentially
1. The jobs (link 3). Flowtract writes them and proves about its own text. `Sent` is new. For the project's own texts `settled_texts` helps; the statements around them (staging table, MERGE, OPTIONS, drops, EXECUTE IMMEDIATE wrapper of an incremental Dataform table, INFORMATION_SCHEMA comparison) are left out of `RawNode.jobs` on purpose and need lemmas "leaves the same tables".
   What `Sent` says is itself trust in the tool, but it is then a readable definition apart from the planner, and an error in the planner is found by the proof.
2. `sql snap tables moved fades t before texts names is` in 6 to 8: existential. They have to be functions of `(si, node)`, or the composition over nodes gets a different witness each time.
3. `F` and the author's names: `verified_history` gives SOME `F`; `Names` has to define it for the reader of the report.
4. `SqlColumns` speaks about the planned statement, `Columns` about the written one.
5. Operations, procedures and library functions put before the closure, dbt hooks: `Sent` has to list operations as nodes; hooks stay a premise.

D. Premises against hypotheses (today all premises are strings; `PrintedPremise.reading`/`.statementSuccess` carry only text)
| printed | hypothesis today | state |
|---|---|---|
| unmodified output, tool version, own macros, compile state, no dependence on full refresh | `hsent` | no hypothesis can say it before `Sent` exists |
| standard statements | none (link 3) | same |
| no interference | `History`, `Moments.alone` | meaning exists, not tied |
| all nodes succeed, in the order of the dependencies | none | order: `Runs`. THE SENTENCE TAKES THE CONCLUSION AS A PREMISE: "Every node of the dependency closure that a run executes succeeds" (`completeRunAsks`). In `hp` it would make the first half of the theorem empty. To split: order and completeness of the run (premise); no failure from outside the model, such as rights, quota, infrastructure (premise); no error of the SQL (conclusion) |
| no job sent again (retry) | none | becomes "each job once" in `Runs` |
| expiration, partitions as declared | `LossPlaces`, `Lapsing`, `Conveys` | not tied; reference has no rule (B2) |
| Dataform empty table allowed | none | only of use inside `Sent` |
| input / existing schema | `schemaHolds`, `Fits` | tied in `verified_history` |
| input holds still inside a statement | `History.one` | not tied; also holds by construction (one moment per statement) |
| rows visible to the account | none | `Means` = the content read is the content stored |
| contracts | `Conforms` | tied for the model, not for `World.outside` |
| sizes ("every number .. in this run") , clock | `Setting.sizes` (every plan), `.clock` | A4: the hypothesis asks more than the sentence says |
| SQL valid | none | "the engine accepts": `refuses` never true |
| no default collation; "dropped" (no error from left-out rows); "evaluations" (a row computed once) | none | each says that the engine does nothing beyond the meaning `Stmt.Ev`. No hypothesis can say it while `Stmt.Ev` lacks the behaviour. Either the reference meaning permits it and the premise excludes it, or it is declared a trust statement of the meaning (my recommendation; then `Means q = True` with that ground) |
| operation (five sentences) | none | "sent as one job": `Sent`; partitions, no view under the name: "the engine accepts"; inputs do not show written rows: `outer`; expiration of a table: `Runs` |
| target (view, materialized, stale), versions, zone of the reading | `isZone`; rest none | about the moment and content the reader finds: `Site.finds`, `outer` |
| statement passed over succeeds | `World.Confirmed` | not tied |
Hypotheses with no printed sentence: `Rises` between nodes, the analyzer answers for the text (trust text only), copies/several jobs/split (warnings, B3), sizes for ALL plans (A4: more than the sentence says), `World.read m t` = the parse of the computed text.

E. Trust, already stated, that stays: analyzer's answers mean the text; meaning of the resolved tree; kernel facts; answer belongs to request; transport; compiled Lean; one moment per statement.

## 4. Order of the work

Sizes: S up to one session-day, M two or three, L more. (Estimates from the sizes of earlier parts; not measured.)

Can start now, independent of the running sessions:
| | work | size | new files |
|---|---|---|---|
| W1 | reference of the whole run (`Node`, `Site`, `Jobs`, `Runs`), totality, monotone in `Blurred` | S | GoogleSql/Tree/Script/ReferenceWhole |
| W2 | typed premises: `PrintedPremise.reading` gets a closed kind instead of a text, text = function of the kind; `Means` total | M | Verify/Meaning; touches Render, Step (readingPremises) |
| W3 | `Sent` for Dataform and dbt from the JSON, then `sent_jobs`: every `Sent` text leaves the same tables as the text of `RawNode.jobs` | L (Dataform M, dbt M) | Adapter/SentDataform, SentDbt |
| W4 | sizes, clock, moment on the written run (A4); restate `verified_history` for the realising choice | M, risk high: do first | Verify/Lifted |
| W5 | several jobs in a row (`Jobs` -> the read script; removes `several_jobs`) | M | Translate/ReferenceJobs |
| W6 | query-only nodes and views as `Code` | S | with W1 |
| W7 | composition over nodes and orders, from an abstract per-node statement `NodeKept` (= what 7 will give); uses step_needed, step_graph, step_apart | M | Verify/Whole |
| W8 | witnesses of 6 as functions (C2) | M | touches Origin, OfJobs users |
| W9 | one `RunWorld` from the worlds of the nodes (A3), then `normal` in 7 from exit 0 (A2) | M | Verify/WholeWorld |

Has to wait:
| | work | for whom | size |
|---|---|---|---|
| X1 | remaining constructors of `Says` for delivered scripts, and "no `unknown`, no `Forever`" per form | script, lossy, main-check | L |
| X2 | loss of rows in `Code.Run` (stage 4, 5) | script | M |
| X3 | copies and statements in parts | lossy, script | M |
| X4 | the three cases of `Blurred`: content of an earlier run | order | S after it |
| X5 | keys written by operations, ALTER, settings | key, ops, partition | S each |
| X6 | full refresh with the table there, own table made by an earlier statement (P2-24) | syntax | S |
| X7 | `Spoken`: from the answers to `Code` | syntax (fields of the parse tree kept apart) | M |
| X8 | `verified_written` itself | all W, X1 to X3, X7 | M |

Recommended: W4 and W2 first (they can change the statement), W1+W6+W7 beside them, W3 as two workers. X8 can be proved early with one named hypothesis `NodeKept` for the forms not finished; it is NOT the theorem of the directive until that hypothesis is gone or the forms are refused.

## 5. Accepted today, and no theorem in sight

Checked by one small invented sample each with `translate` (Dataform, preOps of the target; state b9646535). Exit 0 = accepted.

Candidates for refusal under P1-10 unless a session takes them (requirement kept, reason and way out written down):
| | construct | observed | missing | way out |
|---|---|---|---|---|
| 1 | CALL of an outside procedure and EXECUTE IMMEDIATE, both by contract | without a contract 4; with one not tried here (accepted by `Shape.outside`, `effectPieces`) | `Matched.outside` asks for the simulation itself | "the contract is met" gives the effect the pieces permit |
| 2 | contract that changes only the rows of a table (`ItemKind.refill`) | not tried | same | same, `item_refilled` |
| 3 | a function of the script whose body calls another function | 0 | `VarTypes.Sees` for nested calls | induction over the order of definition |
| 4 | a function with a result that is not fixed, or by contract, in SET/DECLARE or in a body | 0 (GENERATE_UUID in a body; contract function in SET) | `World.Agrees` cannot be used | `timely_all`; belongs to W9 |
| 5 | JavaScript function of the script, by contract | without a contract 4; with one not tried | meaning as a function of the contract | as 4 |
| 6 | a value of another type put into a variable (NUMERIC from INT64) | 0 | condition "constants of another type"; pairs outside `Takes` | table of the pairs the documents define, refuse the others |
| 7 | DECLARE inside a loop | 0 | the table of a left variable stays (`Scope.holdsAll`) | sim for the second round |

Accepted with a warning beside exit 0 and outside every theorem; refuse if the work is not done in this phase: several jobs (W5), copies, statements in parts (X3), `written_alone`.

Already refused, no candidate (sample ended with 4): function that reads a table, length limit inside ARRAY or STRUCT variables, FLOAT64 variables, text that cannot be determined. docs/script-forms.md and `formsTable` still list the first two as "条件を仮定して済" or as conditions of accepted forms: the document is behind the reader there (`formsTable`: row DECLARE; general conditions 2).

Not candidates (theorem exists under conditions that can be shown): loops, FOR, block end, handler that must fail (accepted, 0), SET (x,y), CASE x, computed EXECUTE IMMEDIATE, own procedures, transactions, constant time zone, last RETURN, statements in parts by key checks, ALTER of columns.

Limits: samples show acceptance of one spelling only. That the list is complete is not shown; `formsTable` is complete over the constructors of `Shape` and `Prog`, but its states other than "済 for delivered" are written by hand. A mechanical list comes with X1: refuse every constructor `partRole` does not have.
