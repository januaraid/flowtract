# Changelog

What changes for the users of Flowtract, per build. The builds are **development builds**
(pre-releases): not stable versions, not a formal release. A later one may change commands,
output formats and the way specifications are written without keeping the earlier form; what
to do about it is then stated here. That something is listed here says nothing about its
correctness or about an approval.

## Next development build (not published)

Compared with `v0.1.0-dev.6`.

**Goals have to be made again** (`flowtract instruct --task prove`): in pipelines with a table that loses rows by an expiration, or with a table that SQL around a
query writes, the names of statements and the plans of the goals change. A proof that names a statement or writes a plan out has to be adapted; `flowtract check --artifact proof` reports it.

**A result of an earlier build about an array variable may have been wrong.** Where a script puts a NULL array into a variable or a parameter
(`SET ids = (SELECT ARRAY_AGG(id) FROM t)` with no row in `t`), the documentation of BigQuery does not say whether the variable then holds NULL or the empty array.
`v0.1.0-dev.6` knew the NULL only, and established requirements that do not hold with the empty array (`ARRAY_LENGTH(ids)` is 0 then, not NULL). Now a proof has to hold for both.
Verify the targets concerned again, and write the proofs over such variables again; a value that is never NULL, `IFNULL((SELECT ARRAY_AGG(id) FROM t), [])` or
`ARRAY(SELECT id FROM t)`, leaves nothing open. This also concerns the variable with the list of partitions of `insert_overwrite`, whose proofs change (`Rel.setTo_rows`, `Rel.setToField_rows`).

### Added

- **`flowtract assess` uses the result types that the project writes.** Where a function without an external contract is made by a `CREATE FUNCTION`, `CREATE AGGREGATE FUNCTION` or
  `CREATE TABLE FUNCTION` statement of the project (an operation, a dbt function, a hook) that writes its result type, the query is examined with that type instead of a guessed one, and its
  output columns are passed on, so that the tables behind it are examined too. The missing contract stays an obstacle, and nothing becomes in range by it. In the JSON form: a new
  basis `statedType`, a new value `sqlAndStatedTypes` of `columnsFrom`, and the feature `examined with columns that rest on a function without an external contract` on every node that reads such a table.
- **UPDATE, DELETE, MERGE and TRUNCATE beside a query, on a declared table with an expiration** (`expires`). Until now only INSERT was accepted
  there. The statements after it find what the node wrote, less the rows that the expiration can have removed: before the first statement, in every reading and after every
  statement. Where a statement of the node reads what it wrote, that nobody else writes the table meanwhile is listed for confirmation outside, as for a table without an expiration;
  a table that is only appended to needs no such premise. If another entry of the project writes it too, a proof has to hold for any rows, as before. Replacing or dropping such a table stays refused (4).
- The release carries the compiled modules of the Flowtract Lean package that a verification reads. `flowtract init` and
  `flowtract upgrade --apply yes` place them in the project, so that the first verification need not compile the package
  (some minutes). What was compiled there before is moved to `build-before-<new version>` beside it, never
  deleted. Every check of a verification stays as it was. To compile the package from its source instead, delete
  `.lake/packages/flowtract-formal/.lake/build` in the project and run `lake build`.

### Fixed

- **A wrong verification was possible with a contract for `EXECUTE IMMEDIATE` that has `same`, also in `v0.1.0-dev.6`.** The text that is run was no input of the contract, so two executions of different texts counted as the same call
  and their results as equal. The text is the first argument now, a `STRING`, and the values of `USING` follow. **Every contract for `EXECUTE IMMEDIATE` has to be written anew** with an input for the text; one without it is refused (4).
  The same was possible for a `CALL` whose contract has `same`, reads one table and takes the arguments as columns behind those of the table (form `table`): when the table had no row, calls with different arguments counted as one.
  A contract that reads a table and gets arguments has to have the form `tables` now, with the arguments in a table of their own, with or without `same`; the earlier form is refused (4) (`docs/external-contracts.md` 2.1).
- **Two calls also counted as equal when the tables that the processing reads differed only in columns that `inputs` leaves out, and nothing said so**, also in `v0.1.0-dev.6`. With `same`, every column of a table in `reads` has to stand in `inputs` or, if it has no influence on the result, in the new
  field `ignores` of the effect; otherwise the contract is refused (4) with the names of the columns. The report names the columns in `ignores` among what to confirm outside.
  With `v0.1.0-dev.6`, leave `same` out of every contract with an `effect` that is about an `EXECUTE IMMEDIATE`, or that has the form `table` and arguments, or that reads a column `inputs` does not name, and verify again.

### Changed

- The premises about contracts say more: variables handed to processing that no contract gives a value, transactions, and, with `same`, who runs the processing, system variables, temporary tables,
  the arguments of an aggregate function for a group without rows, and the order a window function sees.
- New warning `table_written_by_contract`: an entry outside the closure calls processing whose contract says that it writes a table which a node of the closure uses or writes. Refused (4) where the node reads the table after writing it.
- **A dbt snapshot with a hook that has `transaction: false` is refused (4), also when the text of the hook is empty.** dbt sends `commit;` before the first such hook, and
  BigQuery fails with it, because no transaction is open. Until now an empty hook was passed over, and the snapshot was accepted. Remove the hook, or let it run inside the transaction.
- **A `FOR` over an array with two or more rounds needs an ORDER BY** (`FROM UNNEST([…]) AS x WITH OFFSET AS i ORDER BY i`); without it, it is refused (4), also for
  `GENERATE_ARRAY`. `v0.1.0-dev.6` accepted it and took the elements in their order. The documentation of BigQuery does not say that `UNNEST` keeps this order, so a
  verification of a script whose result depends on the order of the rounds rested on something that is not guaranteed. Results of such scripts have to be verified again.
- `flowtract docs --results` reads a saved result of the present format (`flowtract-saved-result/6`) also when its trust statements or its notice are those of another
  version of Flowtract. Until now it was refused as contradicting itself, and no catalog was written. It is shown as a record with its own statements, always as one that needs a
  new verification; the comparison has a new row, `statements`. A result that does contradict itself stays refused (3), and the reason now names each place.
- A write inside an `EXECUTE IMMEDIATE` whose text is made of constants counts where Flowtract looks for other entries of the project that write a table.
- The premise about expirations says that no row leaves the target of a statement while the statement runs, and what follows if that is not so.
- The premise that sizes fit into INT64 says where: wherever the engine may evaluate them in the run, in whatever permitted order, also on rows that a condition or a join
  drops, whichever permitted result it chooses (`RAND`, `ANY_VALUE`, `LIMIT` without a total order), and whichever permitted answer an external call gives. Until now it spoke of the numbers that a COUNT "gives in this run". The hypothesis of the goals is the
  same as before; the sentence said less than it. The sentence also names every function it is about.
- A generated premise that comes from a materialized view names the view, not `<name>@kept`.
- The premise about the rows of an input says, too, that no array has more elements than INT64 can count. It was a premise before, and not said.
- No such premise is added any more for `ARRAY_LENGTH`, `ARRAY_AGG` with a `LIMIT`, `NTILE`, and the grand total of `GROUPING SETS`, `ROLLUP` and `CUBE`, where it was not needed.
- The texts of the refusals about tables that lose rows by age name the cause and what to write instead.
- **Contracts for temporary JavaScript functions have to be written anew.** The code reads its parameters by their names, but the contract did not say them: after
  `f(a STRING, b STRING)` was changed to `f(b STRING, a STRING)` with the same code, the contract of the earlier function went on being used. The `variant`
  has a line `parameter <name>` for every parameter now (`docs/translate-guide.md` chapter 5). A contract in the earlier form is not used; the refusal (4) prints the
  form to write.
- **Contracts for functions that the project itself makes have to be written anew.** Where a statement of the closure makes a function of a dataset whose body Flowtract does
  not read (JavaScript, Python, remote, a parameter of ANY TYPE, a query in the body, a table function), the `variant` of its contract states that statement
  (`docs/translate-guide.md` chapter 5). Without it, or with another statement, the refusal (4) prints the form to write.
- **A contract about a function or a procedure of the project is no longer used by its name alone.** All entries of the compiled artifacts are looked through: nodes, dbt functions in
  every language, hooks of the whole project, constant texts of `EXECUTE IMMEDIATE`. Refused (4), with what to write instead: a function whose maker the calling node does not wait for (declare the
  dependency); a dbt function whose contract does not state the statement dbt sends for it; a dbt function with `overloads`; a procedure that another node or a hook makes (make it in the script that calls it).
  A function that a dbt hook `on-run-start` makes stays usable: the contract states the CREATE statement of the hook, and that the hook runs is listed for confirmation outside.
  The hook has to make it by the same text in every compile result that was given.
  Entries whose texts do not show all they do (texts built at run time, calls of procedures, hooks that are not rendered) are named by the warning `object_perhaps_made_elsewhere`.
- A contract that states the statement of a function is refused (4) if its form does not fit that statement (an aggregate function with the form `scalar`, for example).
- **The types of such a contract are compared with the statement.** Refused (4): another number of parameters, another type of a parameter or of the result than the statement writes, other columns (names,
  types, order) than `TABLE<...>` and `RETURNS TABLE<...>`, `same` for a function that is `NOT DETERMINISTIC`, and a statement with a type that Flowtract cannot read (among them one with a length or a number of digits, such as `STRING(5)`: BigQuery documents these for columns and for variables of a script only). What the
  statement leaves open (`ANY TYPE`, no `RETURNS`) is named among what to confirm outside; the general premise about the types is gone where the statement writes them.
- **What makes a function, a procedure or a model has to be there before it is used**, in every kind of run, with or without a contract. If an entry of the project can make, change or drop one that a node of
  the closure uses, the node has to wait for that entry, and a script has to make its own before the first statement that uses it. Otherwise refused (4); for functions it was the warning
  `function_made_elsewhere`, which is gone. An object made by an earlier entry that is not among the dependencies is named by the warning `object_made_elsewhere` (`docs/translate-guide.md` chapter 5).
- A contract is also refused (4) where an entry of the project that is not among the nodes verified together can change or drop the function or the procedure, and where that entry ends before the caller (a hook, an operation
  behind an assertion): what it leaves cannot be compared with the contract. The one exception is the hook `on-run-start` above.
- A contract for a temporary JavaScript function that is `NOT DETERMINISTIC` may not have `same` (4).
- `flowtract assess` recommends no contract for a function that the calling node has to wait for first, none for one that is not surely made before the call in every kind of run, and none for a procedure that the project makes.
- The premise of any other contract for a function, table function or procedure of a dataset says that the contract is tied to the name only: when the definition changes, confirm the contract again.
- `CREATE OR REPLACE TABLE FUNCTION` is read as the definition of a table function; a call of it needs an external contract.

What to change in a project that comes from `v0.1.0-dev.5` or an earlier build, in this order (`flowtract upgrade --project <dir>`
prints it too; the section of `v0.1.0-dev.6` below has the steps as that build stated them):

<!-- steps: written from formal/Flowtract/Setup.lean by formal/scripts/WriteTables.lean; do not edit -->
1. The formal package and the executable belong to one release: a project built against another version of the package is never established by `flowtract verify`. Let `flowtract upgrade --project <dir> --apply yes` write the changes of `lakefile.toml` and `lean-toolchain`. If the packages directory of the project (.lake/packages) has a link in it, is one, or has a package you do not know to be a sound repository of its own, remove it first (of a link only the link, not what it leads to), but leave a directory flowtract-formal with nothing in it but .lake: it has the compiled modules flowtract init or upgrade placed. Then run `lake update flowtract-formal` in the project: it moves the Flowtract Lean package only. The project need not compile before the steps below are done; do not build it yet.
2. Contracts. The callee of a contract has a third field, so `⟨"ML.PREDICT", some "p.d.m"⟩` does not compile. If a contract of the form `rowwise` promises equal results (`same`) and the SQL hands over columns that `inputs` does not name, `translate` and `verify` list them: the promise says that the result does not depend on them. Write `callee := { fn := "ML.PREDICT", model := some "p.d.m" }`. If the result depends on a listed column, add it to `inputs`. A contract without `placement` can be used now, as long as the SQL reads the new columns by name.
3. The `variant` of a contract for a temporary JavaScript function (`temp:<node>:<name>`) has a line `parameter <name>` for every parameter now, because the code reads its parameters by their names. A contract in the earlier form is not used any more, and the statement that makes the function is refused (4). Write each of these contracts anew: put one line `parameter <name>` for every parameter, in the order of the statement, directly before the code (after the lines `library …`, if there are any), and check that the contract holds for exactly this function. The refusal prints the `variant` to write. A function without parameters keeps its contract.
4. Such a contract states the statement that makes the function in its `variant`, behind the line `definition`. A contract without it, or with another statement, is refused (4), so that a changed function is noticed. The types of the contract are compared with those the statement writes: the number and the types of the parameters, the type of the result, the names, types and order of the columns of a table function; a contract with other types, one with `same` for a function that is NOT DETERMINISTIC, and one for a statement with a type that Flowtract cannot read are refused (4). Confirm that the function as the statement makes it does what the contract says, and write the `variant` that the refusal prints. Where the types differ, correct the contract, and prove again what rested on it. A contract for a function that no operation of the project makes stays as it is.
5. Every entry of the compiled artifacts is looked through for the statements that make functions and procedures. A contract is refused (4) if such an entry can make, change or drop the function or the procedure and is not in the dependency closure, or if the contract does not state the statement that makes it. A dbt function with `overloads` is refused as well. So is a contract for a procedure that another node or a hook makes. Also without a contract, a node that uses a function, a procedure or a model which an entry of the project can make, change or drop is refused (4) now unless it waits for that entry; the one exception is a dbt hook on-run-start, for which no node can wait: it counts as run before every model if it makes the object, by CREATE OR REPLACE as a statement of its own, in every compile result that was given. Before, it was a warning at most. A script that makes such an object itself has to make it before the first statement that uses it, outside IF, CASE and loops. For a function: declare the entry that makes it as a dependency (`ref`, `dependencies`, in dbt `function()`), and write the `variant` that the refusal prints. A function made in on-run-start needs no dependency: make it with CREATE OR REPLACE FUNCTION in a hook that is a plain list of statements, with the same text in every compile result, nowhere else, and state this statement. Write overloads as functions with names of their own. For a procedure: write CREATE OR REPLACE PROCEDURE into the script that calls it, before the call.
6. The tables that the body of such a function reads are looked for, also through the functions it calls. Where a node of the project writes one of them, or where the names do not say what is read, the contract is refused (4): no premise may be stated about data that the pipeline makes itself. For a body that reads other tables only, the report names them among what to confirm outside. Write the query of the function into the statements that call it, or make it a table or a view of the project that they read. Where a name is the reason, write every table of the body as `project.dataset.table`.
7. The text that `EXECUTE IMMEDIATE` runs is the first argument of the function of the contract, a STRING, and the values of `USING` follow. A contract that reads a table and gets arguments has the form `.tables`, with the arguments in a table of their own behind the tables that are read; arguments as further columns of the one table are refused (4). With `same`, every column of a table in `reads` stands in `inputs`, or in the new field `ignores` of the effect if it has no influence on the result; the report names those in `ignores`. In earlier builds two calls with different texts, with different arguments beside an empty table, or with a difference in a column that was not named counted as equal, so a verification that rests on `same` in such a contract may have been wrong. An effect written by position has a fourth part. Write these contracts anew after `docs/external-contracts.md` 2.1, for example `form := .tables [[.int64], [.string]] …`, `inputs := ["id", "txt"]`, `ignores := [("project.dataset.table", "column")]`, and confirm that each still says what the processing does. Prove again what rested on them, and do not rely on earlier results of these targets.
8. Variables and parameters of an array type, also the list of partitions that dbt and Dataform send for `insert_overwrite`. Where the value put into one is a NULL array (`SET ids = (SELECT ARRAY_AGG(id) FROM t)` with no row in `t`), it holds NULL or the empty array now, because the documentation does not say which. Earlier builds knew the NULL only, so a verification they established for SQL that reads such a variable may have been wrong. Verify these targets again; do not rely on their earlier results. Proofs over such a variable have to be written again: they have to hold for either value. If the requirement holds for one of them only, change the SQL so that the value is never NULL: `IFNULL((SELECT ARRAY_AGG(id) FROM t), [])` or `ARRAY(SELECT id FROM t)`. For the list of partitions of `insert_overwrite`, `Rel.setTo` and `Rel.setToField` have lost their first argument, the name of the field; `Rel.setTo_risks`, `Rel.setTo_rows`, `Rel.setToField_risks` and `Rel.setToField_rows` go through the statement (`docs/verify-guide.md`).
9. Assumptions. The field `absent` of `AssumptionDef` is gone: an assumption about a table says nothing in a run in which the table is not there, and every such run is a case of the goals. Delete `absent`. An assumption that only said that a table is not there has nothing left to say: delete it. A proposition stated under it, for the first run only, speaks of every run without it and usually does not hold. A proposition whose assumption is about the rows before the run covers the first run too, because the assumption asks for nothing there; whether it takes the place of the other is for the owner of the requirement to say.
10. Declared tables and columns. `Flowtract.Schema.Table` has a third field, `expires`, and a column a sixth, `pseudo`; a declaration written by position, `⟨"p.raw.orders", […]⟩`, does not compile. A declared column whose name BigQuery reserves (`_PARTITIONTIME`, `_TABLE_SUFFIX`, …) is refused (3) unless it is marked, and so are two columns of a table whose names differ only in the case of a letter such as É and é. Write `{ table := "p.raw.orders", columns := […] }`; what `import-bq-schema` wrote stays as it is. Mark a reserved column with `pseudo := true`. If an input table has a partition expiration, add it: `expires := .partitions "day" .day 2592000000` (the partitioning column, its unit, the expiration in milliseconds), or `expires := .anyRow` if you do not know them; `import-bq-schema` writes it from the metadata (docs/translate-guide.md chapter 3).
11. Targets that were refused before. A target that reads a dbt seed, a disabled Dataform table, a materialized view or a table an operation makes can be verified, and so can an incremental table whose statements are in the supported range: its goals are about every case, the table there or not before the run, and a full refresh or not. Declare the columns of a seed or a disabled table like those of a source. Do not state an assumption about a table that an operation of the pipeline makes: it is no input, and its rows follow from the statements of the operation. What has to hold of the rows of an incremental table before the run is an assumption you state (`stateSatisfies`); the proof starts from the frame in the instruction text (`Program.goals_by_branch`).
12. An input table that several statements of a run read may have another content for each of them, because somebody may write it during the run. Each reading has a name, `<table>@<reader>` (`raw.orders@mart.sales`). An assumption with the plain name alone is refused (3) there, and a requirement with the plain name is proved only if it holds whichever reading is meant. A target view counts the query that reads it as one more reader, and a materialized view its refresh (`raw.orders@mart.view/refresh`). `flowtract translate` lists the names (`readings`). Name the reading a requirement or an assumption is about, or state how the readings are related (`everyRead`, `fixedRows`, `rowsOnlyAdded`, `unchanged`; docs/verify-guide.md 3.5). Which reading is meant, and whether such a relation holds, is for the owner of the requirement to say.
13. A requirement that looks up a table under a name that is neither an input, nor declared, nor there before the run ends the verification with 3: under such a name it said nothing about the pipeline. A declared table that no statement of the SQL reads is an input of the goals now, and the requirement is judged. Correct the name, or declare the table if it is an input. The report lists these names (`tableNames`, `unreadTables`).
14. Some SQL that an earlier release accepted is refused (4) now, because BigQuery itself refuses it or because what it does was not certain: output column names that BigQuery cannot store, texts of settings that can end the place they are written in, `CREATE OR REPLACE TABLE` that gives a table another partitioning or clustering, among others. What was refused before may be accepted. Run `flowtract assess` again, with the options you used before. Every refusal names the place, the reason and what can be written instead.
15. A `FOR` over `UNNEST([…])` or `UNNEST(GENERATE_ARRAY(…))` with two or more rounds is refused (4) without an ORDER BY: the documentation of BigQuery does not say in which order `UNNEST` gives the elements. Write `FROM UNNEST([…]) AS x WITH OFFSET AS i ORDER BY i` and name the columns you select (`SELECT x`, not `SELECT *`). Then compile again.
16. The goals of an earlier release are not the ones of this release; the generated goals module may not compile. Run `flowtract instruct --task prove` for every target, with the options and the `--out` you used before. It writes three files; if somebody edited one of them, it writes none and ends with 3: delete the edited file if the edits are not needed, and run it again.
17. Proofs: the input tables and the assumptions. The premises about them lie one level deeper, and a stated assumption is a function from "its tables are there". Write `inputsConform_iff.1 ha.1.1` where it was `inputsConform_iff.1 ha.1`, and `ha.1.2 a mem there` for an assumption `a` where it was `(ha.2 a mem).2`; `there` is `by simp [a, …]` with the tables found before. Where the SQL reads an input several times, the plan of a proof names the reading: `.scan "raw.orders@mart.sales"`; a proof that used the same rows for two statements does not hold any more. The list of the inputs then has the plain name and every reading, so positions in it (`n := 0`) and the cases of a satisfiability theorem move, and that theorem gives rows for each of them: take its beginning from the frame in the new instruction text.
18. Proofs: the place of a call or a scan (`Site`) has a third part, and the queries below a filter and a join stand at places of their own. This changes `Rel.filter_rows`, `Rel.filter_adds`, `Rel.join_rows`, `Rel.join_adds`, `Rel.first_rows`, `Closure.Steps.table`, `Closure.StoredSteps.table`, `Closure.Goal.single`, `Closure.Goal.single_write` and `Rel.run_errs`. Write `.top "p.mart.scores"` where it was `⟨"p.mart.scores", []⟩`. The query below a filter `p` stands at `s.under p.drops` (before: `s`), the sides of a join of the kind `k` at `s.left k` and `s.right k` (before: `s.at 0` and `s.at 1`), the rows of `Rel.first_rows` at `(s.under true).at 0` (before: `s.at 0`). `Rel.first_rows` has at the end an argument `h1` more, that the number of the comparison is 1; it proves itself where the plan is written out. In `Rel.join_adds` the hypothesis `one` is about every row the left side can give early too, with the partners counted among the early rows of the right side (`Den.partners`). `Tree.where_errs`, `Rel.push_placed` and `Placed.where` take a proof that every condition can drop a row (`∀ c ∈ cs, c.drops = true`; `by decide` for conditions written out). `Placed` names two places, first the one of `q`, then the one of `p`; the hypothesis of `Placed.filter` is about `q` at `s'.under e.drops`.
19. Proofs: the moment of the run. `post` and `pred` can read it. A lemma with `s.post db t` or `a.holds db` for a requirement `s` or an assumption `a` it does not name ends with "failed to synthesize RunMoment". `goals_iff` speaks of `postOf rd m.target` (before: `postOf rd`), and `postRefutes_of` and `runRefutes_of` take requirement and assumptions at the moment `m.moment (cx.world base)`. Take the moment as an implicit argument: `(h : ∀ {_ : RunMoment} db t, … → s.post db t)`, `theorem … {_ : RunMoment} …`. With `[RunMoment]` instead, the use of the lemma fails with the same message.
20. Proofs: lemmas with another list of arguments. `Closure.run_single` speaks of a node whose columns are a `Delivery`: `{ts : List SqlType} {b : Bool}` where it was `{cols : List SqlType}`. `satGoal_nil`, `satShown_nil`, `satGoal_of_input` and `satShown_of_input` have two arguments more, about the readings of the inputs, and the last two take the assumptions at the moment `.sample`. Normally nothing: `Closure.run_single` finds the columns from the goal, and the new arguments prove themselves. Where columns were given by name, write `(ts := …)` for `(cols := …)`. If a new argument is not proved, the input table has several readings: give every reading rows, and the plain name the rows of one of them. `Rel.first_rows` has a new last argument too (the step about the place of a call or a scan).
21. Proofs: that an assumption holds (`a.holds db`, in a witness or a counterexample, or as a premise) was a pair whose first half was about `absent`. It is a function now, from "the declared tables are there". `⟨by simp [a], proof⟩` becomes `fun _ => proof`, and `h.2` becomes `h there`.
22. Proofs: a target with a FLOAT64 or ARRAY column. Such a value can change or fail when it is stored, so a proof speaks of the written rows. Use `Closure.Goal.storedTables` and `Closure.StoredSteps.table` for `Closure.Goal.tables` and `Closure.Steps.table`. Show that every row can be written (`Row.write_cons_float`, `Row.write_cons_asIs`) and speak of the written rows (`Row.written_map`). For an array of FLOAT64, `Datum.write_floats` takes the place of `Datum.write_array`: it says that the array can be written, not that its elements stay the same (`obtain ⟨ys, h⟩ := …`). Finished examples in the repository: `ChurnScores/Proofs.lean` and `ReviewEmbeddings/Proofs.lean` in `testdata/shop/contracts/flowtract/Contracts`.
23. Proofs: views and operations. The last node of a target that is a view of tables is a `.reading`, the query that reads the view. A materialized view inside the pipeline is two nodes of the model, and a column of it that is a FLOAT64 value or an array is `IF(RAND() < 0.5, <stored>, <computed>)` there, because stored rows and rows computed again differ (a NULL array is stored as an empty one, -0.0 as 0.0). A table that an operation makes under another name than its own is `<table>@after`. `Closure.holds_view` speaks of `nodes.deliveryOf target` (before: `nodes.colsOf target`). Use `Closure.StoredSteps.reading` for the `.reading` and `Closure.Steps.kept` for the two nodes; a proof about such a column has to hold for either value.
24. A run written out (`RunWorld`) has two more parts, the values of the built-in functions that the documentation leaves open: those that are the same in the whole run, and those that may differ from node to node. The callee of an assumed answer has the form it has in the contract. A run whose SQL uses the current date begins from 2000 to 2099. Every reading of an input has rows of its own. Write `⟨fun _ => .ofDay 0 (by decide), .plain, answers, fun _ => .plain⟩` where it was `⟨fun _ => ⟨0, by decide⟩, answers⟩`, `callee := { fn := …, model := … }` in `answers`, and in `days` a day from 2000 on if the SQL reads the date. Give rows for every reading and for the plain name; those of the plain name equal the rows of one reading that happens in the case. Give none for `<table>@after`.
25. Proofs are checked against the goals of this release. The plan of a query can have another form although its SQL is unchanged; a proof that writes a plan out does not fit then, and is refused. Run `flowtract check --artifact proof` and correct the proofs it reports; then `flowtract verify` for every target. Take a plan that a proof writes out from the new goals module, or use the name the library has for it, such as `Batch.sourcePlan` for the rows of a dbt microbatch: the library moves such a name together with the conversion.
26. A saved verification result belongs to the release that wrote it; one of another format is listed as unusable, one made under another semantics asks for a new verification. If you keep saved results, write them again with `flowtract verify … --save-result <dir>`.
27. The formats of the JSON output can have another version (the member `schema`). Adapt the programs that read it; CHANGELOG.md lists the versions and what changed.
<!-- steps end -->

## v0.1.0-dev.6

Compared with `v0.1.0-dev.5`. Flowtract now verifies incremental tables and the scripts
around a query, knows every type of BigQuery and most of its functions, and takes a contract for the rest. **Goals and
proofs have to be made again; most statements stay as they are.**

To move a project from `v0.1.0-dev.5`, install this version, run `flowtract setup` (the Lean toolchain is the same), and do the steps below in
this order; `flowtract upgrade --project <dir>` prints them too. Where `lakefile.toml` names the package by a local path, `upgrade` changes
nothing and prints no steps; the ones here hold all the same.

1. The formal package and the executable belong to one release: a project built against another version of the package is never established by `flowtract verify`. Let `flowtract upgrade --project <dir> --apply yes` write the changes of `lakefile.toml` and `lean-toolchain`. If the packages directory of the project (.lake/packages) has a link in it, is one, or has a package you do not know to be a sound repository of its own, remove it first (of a link only the link, not what it leads to); otherwise remove the directory .lake/packages/flowtract-formal. Then run `lake update flowtract-formal` in the project: it moves the Flowtract Lean package only. The project need not compile before the steps below are done; do not build it yet.
2. Contracts. The callee of a contract has a third field, so `⟨"ML.PREDICT", some "p.d.m"⟩` does not compile. If a contract of the form `rowwise` promises equal results (`same`) and the SQL hands over columns that `inputs` does not name, `translate` and `verify` list them: the promise says that the result does not depend on them. Write `callee := { fn := "ML.PREDICT", model := some "p.d.m" }`. If the result depends on a listed column, add it to `inputs`. A contract without `placement` can be used now, as long as the SQL reads the new columns by name.
3. Assumptions. The field `absent` of `AssumptionDef` is gone: an assumption about a table says nothing in a run in which the table is not there, and every such run is a case of the goals. Delete `absent`. An assumption that only said that a table is not there has nothing left to say: delete it. A proposition stated under it, for the first run only, speaks of every run without it and usually does not hold. A proposition whose assumption is about the rows before the run covers the first run too, because the assumption asks for nothing there; whether it takes the place of the other is for the owner of the requirement to say.
4. Declared tables and columns. `Flowtract.Schema.Table` has a third field, `expires`, and a column a sixth, `pseudo`; a declaration written by position, `⟨"p.raw.orders", […]⟩`, does not compile. A declared column whose name BigQuery reserves (`_PARTITIONTIME`, `_TABLE_SUFFIX`, …) is refused (3) unless it is marked, and so are two columns of a table whose names differ only in the case of a letter such as É and é. Write `{ table := "p.raw.orders", columns := […] }`; what `import-bq-schema` wrote stays as it is. Mark a reserved column with `pseudo := true`. If an input table has a partition expiration, add it: `expires := .partitions "day" .day 2592000000` (the partitioning column, its unit, the expiration in milliseconds), or `expires := .anyRow` if you do not know them; `import-bq-schema` writes it from the metadata (docs/translate-guide.md chapter 3).
5. Targets that were refused before. A target that reads a dbt seed, a disabled Dataform table, a materialized view or a table an operation makes can be verified, and so can an incremental table whose statements are in the supported range: its goals are about every case, the table there or not before the run, and a full refresh or not. Declare the columns of a seed or a disabled table like those of a source. Do not state an assumption about a table that an operation of the pipeline makes: it is no input, and its rows follow from the statements of the operation. What has to hold of the rows of an incremental table before the run is an assumption you state (`stateSatisfies`); the proof starts from the frame in the instruction text (`Program.goals_by_branch`).
6. An input table that several statements of a run read may have another content for each of them, because somebody may write it during the run. Each reading has a name, `<table>@<reader>` (`raw.orders@mart.sales`). An assumption with the plain name alone is refused (3) there, and a requirement with the plain name is proved only if it holds whichever reading is meant. A target view counts the query that reads it as one more reader, and a materialized view its refresh (`raw.orders@mart.view/refresh`). `flowtract translate` lists the names (`readings`). Name the reading a requirement or an assumption is about, or state how the readings are related (`everyRead`, `fixedRows`, `rowsOnlyAdded`, `unchanged`; docs/verify-guide.md 3.5). Which reading is meant, and whether such a relation holds, is for the owner of the requirement to say.
7. A requirement that looks up a table under a name that is neither an input, nor declared, nor there before the run ends the verification with 3: under such a name it said nothing about the pipeline. A declared table that no statement of the SQL reads is an input of the goals now, and the requirement is judged. Correct the name, or declare the table if it is an input. The report lists these names (`tableNames`, `unreadTables`).
8. Some SQL that an earlier release accepted is refused (4) now, because BigQuery itself refuses it or because what it does was not certain: output column names that BigQuery cannot store, texts of settings that can end the place they are written in, `CREATE OR REPLACE TABLE` that gives a table another partitioning or clustering, among others. What was refused before may be accepted. Run `flowtract assess` again, with the options you used before. Every refusal names the place, the reason and what can be written instead.
9. The goals of an earlier release are not the ones of this release; the generated goals module may not compile. Run `flowtract instruct --task prove` for every target, with the options and the `--out` you used before. It writes three files; if somebody edited one of them, it writes none and ends with 3: delete the edited file if the edits are not needed, and run it again.
10. Proofs: the input tables and the assumptions. The premises about them lie one level deeper, and a stated assumption is a function from "its tables are there". Write `inputsConform_iff.1 ha.1.1` where it was `inputsConform_iff.1 ha.1`, and `ha.1.2 a mem there` for an assumption `a` where it was `(ha.2 a mem).2`; `there` is `by simp [a, …]` with the tables found before. Where the SQL reads an input several times, the plan of a proof names the reading: `.scan "raw.orders@mart.sales"`; a proof that used the same rows for two statements does not hold any more. The list of the inputs then has the plain name and every reading, so positions in it (`n := 0`) and the cases of a satisfiability theorem move, and that theorem gives rows for each of them: take its beginning from the frame in the new instruction text.
11. Proofs: the place of a call or a scan (`Site`) has a third part, and the queries below a filter and a join stand at places of their own. This changes `Rel.filter_rows`, `Rel.filter_adds`, `Rel.join_rows`, `Rel.join_adds`, `Rel.first_rows`, `Closure.Steps.table`, `Closure.StoredSteps.table`, `Closure.Goal.single`, `Closure.Goal.single_write` and `Rel.run_errs`. Write `.top "p.mart.scores"` where it was `⟨"p.mart.scores", []⟩`. The query below a filter `p` stands at `s.under p.drops` (before: `s`), the sides of a join of the kind `k` at `s.left k` and `s.right k` (before: `s.at 0` and `s.at 1`), the rows of `Rel.first_rows` at `(s.under true).at 0` (before: `s.at 0`). `Rel.first_rows` has at the end an argument `h1` more, that the number of the comparison is 1; it proves itself where the plan is written out. In `Rel.join_adds` the hypothesis `one` is about every row the left side can give early too, with the partners counted among the early rows of the right side (`Den.partners`). `Tree.where_errs`, `Rel.push_placed` and `Placed.where` take a proof that every condition can drop a row (`∀ c ∈ cs, c.drops = true`; `by decide` for conditions written out). `Placed` names two places, first the one of `q`, then the one of `p`; the hypothesis of `Placed.filter` is about `q` at `s'.under e.drops`.
12. Proofs: the moment of the run. `post` and `pred` can read it. A lemma with `s.post db t` or `a.holds db` for a requirement `s` or an assumption `a` it does not name ends with "failed to synthesize RunMoment". `goals_iff` speaks of `postOf rd m.target` (before: `postOf rd`), and `postRefutes_of` and `runRefutes_of` take requirement and assumptions at the moment `m.moment (cx.world base)`. Take the moment as an implicit argument: `(h : ∀ {_ : RunMoment} db t, … → s.post db t)`, `theorem … {_ : RunMoment} …`. With `[RunMoment]` instead, the use of the lemma fails with the same message.
13. Proofs: lemmas with another list of arguments. `Closure.run_single` speaks of a node whose columns are a `Delivery`: `{ts : List SqlType} {b : Bool}` where it was `{cols : List SqlType}`. `satGoal_nil`, `satShown_nil`, `satGoal_of_input` and `satShown_of_input` have two arguments more, about the readings of the inputs, and the last two take the assumptions at the moment `.sample`. Normally nothing: `Closure.run_single` finds the columns from the goal, and the new arguments prove themselves. Where columns were given by name, write `(ts := …)` for `(cols := …)`. If a new argument is not proved, the input table has several readings: give every reading rows, and the plain name the rows of one of them. `Rel.first_rows` has a new last argument too (item 11).
14. Proofs: that an assumption holds (`a.holds db`, in a witness or a counterexample, or as a premise) was a pair whose first half was about `absent`. It is a function now, from "the declared tables are there". `⟨by simp [a], proof⟩` becomes `fun _ => proof`, and `h.2` becomes `h there`.
15. Proofs: a target with a FLOAT64 or ARRAY column. Such a value can change or fail when it is stored, so a proof speaks of the written rows. Use `Closure.Goal.storedTables` and `Closure.StoredSteps.table` for `Closure.Goal.tables` and `Closure.Steps.table`. Show that every row can be written (`Row.write_cons_float`, `Row.write_cons_asIs`) and speak of the written rows (`Row.written_map`). For an array of FLOAT64, `Datum.write_floats` takes the place of `Datum.write_array`: it says that the array can be written, not that its elements stay the same (`obtain ⟨ys, h⟩ := …`). Finished examples in the repository: `ChurnScores/Proofs.lean` and `ReviewEmbeddings/Proofs.lean` in `testdata/shop/contracts/flowtract/Contracts`.
16. Proofs: views and operations. The last node of a target that is a view of tables is a `.reading`, the query that reads the view. A materialized view inside the pipeline is two nodes of the model, and a column of it that is a FLOAT64 value or an array is `IF(RAND() < 0.5, <stored>, <computed>)` there, because stored rows and rows computed again differ (a NULL array is stored as an empty one, -0.0 as 0.0). A table that an operation makes under another name than its own is `<table>@after`. `Closure.holds_view` speaks of `nodes.deliveryOf target` (before: `nodes.colsOf target`). Use `Closure.StoredSteps.reading` for the `.reading` and `Closure.Steps.kept` for the two nodes; a proof about such a column has to hold for either value.
17. A run written out (`RunWorld`) has two more parts, the values of the built-in functions that the documentation leaves open: those that are the same in the whole run, and those that may differ from node to node. The callee of an assumed answer has the form it has in the contract. A run whose SQL uses the current date begins from 2000 to 2099. Every reading of an input has rows of its own. Write `⟨fun _ => .ofDay 0 (by decide), .plain, answers, fun _ => .plain⟩` where it was `⟨fun _ => ⟨0, by decide⟩, answers⟩`, `callee := { fn := …, model := … }` in `answers`, and in `days` a day from 2000 on if the SQL reads the date. Give rows for every reading and for the plain name; those of the plain name equal the rows of one reading that happens in the case. Give none for `<table>@after`.
18. Proofs are checked against the goals of this release. The plan of a query can have another form although its SQL is unchanged; a proof that writes a plan out does not fit then, and is refused. Run `flowtract check --artifact proof` and correct the proofs it reports; then `flowtract verify` for every target. Take a plan that a proof writes out from the new goals module, or use the name the library has for it, such as `Batch.sourcePlan` for the rows of a dbt microbatch: the library moves such a name together with the conversion.
19. A saved verification result belongs to the release that wrote it; one of another format is listed as unusable, one made under another semantics asks for a new verification. If you keep saved results, write them again with `flowtract verify … --save-result <dir>`.
20. The formats of the JSON output can have another version (the member `schema`). Adapt the programs that read it; CHANGELOG.md lists the versions and what changed.

### Added

- **Incremental tables**, as the target and upstream: append, MERGE by key and replaced partitions in Dataform; `merge`,
  `insert_overwrite`, `microbatch` and snapshots in dbt, which needs up to three compile results
  (`docs/translate-guide.md`). A goal speaks about every run the project permits: the first
  creation, an update and, where it is allowed, a full refresh. The report says per requirement which of them are proved.
- **SQL before and after the query of a table**, as a script: INSERT, UPDATE, DELETE, MERGE, variables, `IF` (with INSERT,
  UPDATE, MERGE, TRUNCATE, DELETE, SET and `EXECUTE IMMEDIATE` of such a statement in its branches), loops whose rounds can be counted, temporary functions,
  `EXECUTE IMMEDIATE` of a text that can be computed (from constants and variables whose value the script alone determines, also through whole-number `+` and `-`, `REPLACE`,
  `FORMAT`, `INTO`, `OUT` and an IF whose condition the script itself decides; also as a parameter behind LIMIT and OFFSET; a refusal names the variables whose value it does not; one whose `DEFAULT` is computed, as in `DECLARE x DEFAULT CONCAT(…)`, needs its type for that: `DECLARE x STRING DEFAULT …`), procedures the script makes itself, transactions, `ALTER TABLE` on columns, `CREATE TABLE … LIKE`, `COPY` and `CLONE`,
  `DEFAULT` values, columns with a precision and a scale (`NUMERIC(10, 2)`: values are rounded, and too large ones are an error).
  A statement in a branch that is not taken is not run: nothing of it is computed, and it cannot fail. The report of a counterexample says which
  branches its run took, by the number of the condition in the script.
- **INTERVAL values** with up to nine digits after the point of a second, as BigQuery keeps them. Adding one that is finer than a microsecond to a DATE, DATETIME or
  TIMESTAMP is an error a proof has to exclude; where the result of `/` or AVG is not a whole number of microseconds, both the cut value and the one with
  nanoseconds are possible, and a proof has to hold for both. The documentation of BigQuery does not say these things; every report names what rests on observation
  (`docs/implementation-notes.md`, "INTERVAL").
- **Tables that SQL around a query writes beside the table of the node**, such as a log. Declare their columns. Several nodes may write the same log with INSERT,
  UPDATE, DELETE and MERGE; a proof then has to hold for any rows somebody else may have written there. Refused (4) where another node reads such a table, or where one
  of several writers makes it anew.
- **Temporary JavaScript functions** under a contract for the function and its code (`temp:<node>:<name>`, `docs/translate-guide.md` chapter 5). Without one they are refused (4).
- **SQL functions the project defines** need no contract: a Dataform operation with `CREATE OR REPLACE FUNCTION`, or an entry under `functions` of
  dbt. A call is replaced by the body. For a function with an argument of `ANY TYPE` or with a subquery over arrays in its body, temporary ones
  included, the official analyzer puts in the body; that this means what BigQuery computes is a premise. Not for a body that reads a table, nor for another language than
  SQL (`docs/translate-guide.md` chapter 5).
- **`copy_partitions` of dbt**, with `insert_overwrite` and `microbatch`: the partitions are replaced as one step. A run in which a copy job fails in
  between is not covered, and the report says so.
- **Operations of Dataform**, upstream and, if they declare their output, as the target: their statements are translated, and the tables they make are looked at.
- **A view that reads tables of the project** can be the target. The rows of a target that is a logical view are the values another SQL reads
  from it: a NULL array is NULL there, not `[]`.
- **Materialized views**, upstream and as the target. A view that dbt keeps while a run replaces a table below it is refused: BigQuery cannot read it then.
  So is one with a FLOAT64 value or an array inside a STRUCT or an array.
- **dbt seeds and disabled Dataform tables** as input tables whose columns you declare; their rows are to be confirmed outside.
- **Tables that a program makes** (a dbt model in Python or with a materialization of the project, a Dataform table compiled at run time) under a contract
  for the table.
- **All value types of BigQuery**, constants of them, and most functions. What is listed by `flowtract describe`
  is computed from the conversion.
- **More of the query language:** window functions with frames, `INTERSECT` and `EXCEPT`, `OFFSET`, `WITH RECURSIVE`, `PIVOT`, `UNPIVOT`,
  `GROUPING SETS`, `TABLESAMPLE`, wildcard tables and the pseudo columns `_PARTITIONTIME`, `_PARTITIONDATE` and `_TABLE_SUFFIX`.
- **Time zones.** 548 names besides `Asia/Tokyo` have exact values from 1970 on, changes of the clock included, up to a year stated per name
  (at most 2026); other years and names stay open. `SET @@time_zone` in a script holds for the statements after it; in the script of a view
  it is refused where the query of the view depends on the zone, because a view is computed by the statement that reads it. After a `SET`, refused too are a statement that uses a `DEFAULT` that may depend on the zone, and one that writes a `DEFAULT` with a constant converted by way of a TIMESTAMP, such as `CAST(TIMESTAMP '…' AS STRING)`; `DEFAULT CURRENT_DATETIME()` may be written. That the default is UTC is
  an outside premise only where neither the SQL nor the script says a time zone (`PARTITION BY` of a new table always goes by UTC and needs none), and for a view that is the target a second premise says
  the same of those who read it (`docs/translate-guide.md`, 「時間帯について」).
- **`ERROR('…')` where a value of another type than INT64 is asked for**, as in `IFNULL(name, ERROR('no name'))` or a branch of `IF` and `CASE`. It has the
  type of its place and is a run-time error, so a proof has to show that it is not reached.
- **The moment of the run in requirements and assumptions:** `RunMoment.now` and `RunMoment.today` (the statement that makes the
  final table), `RunMoment.nowOf "<statement>"` and `RunMoment.todayOf "<statement>"` (another statement of the run, by its name in `clocks` of the generated model;
  an unknown name ends the verification with 3). The report lists the statements that are named (`momentsOfStatements`).
  For a dbt snapshot with the strategy `check` and no `updated_at` the premise is ready-made: `recordsBefore` (`docs/verify-guide.md` 3.3).
- **Views of BigQuery about tables and jobs** (`p.d.INFORMATION_SCHEMA.TABLES`, `p.d.__TABLES__`, …) as declared input tables. Every statement that
  reads one may find other rows (`docs/translate-guide.md` chapter 3).
- **`FOR SYSTEM_TIME AS OF`**: a table at an earlier time is an input table of its own, declared as `p.raw.orders@past`, or
  `p.raw.orders@past:<microseconds>` for a constant time, with the columns of the table. A constant without a time zone is a time of
  America/Los_Angeles there, or of the zone the script set. All that a proof knows of its rows is what you state.
  A statement that reaches one table at two points in time through a view is refused (4).
- **Partitions that expire** (`partitionExpirationDays`, `partition_expiration_days`, `expires` of a declared table): the rows that can be old enough
  may be missing wherever the table is read, also in incremental tables and scripts, and the requirement is proved for all these runs. What is
  not old enough is there; the age is counted from the start of the partition in UTC (30 days: the day of the run and the 28 days before it stay). An expiration that you declare for
  a table stays with it where an operation makes the table anew. Where the statements of an operation set the expiration, any row of the table may be missing. Expirations of dbt snapshots
  and of tables that a program makes count as well; a disabled Dataform table with an expiration, in its settings or in the SQL around its query, is refused (4). A counterexample names the tables that
  lose rows. `docs/settings.md`; lemmas for proofs: `docs/verify-guide.md` 3.4.
- Examples of the last three, with proofs: `testdata/shop/storage/`.
- **Contracts for every function Flowtract gives no meaning**, not only for `ML.` and `AI.`: BigQuery functions such as `SEARCH`, your own
  functions, table functions of several tables or of none (`tables`), named arguments (`inputs`, `options`), several
  contracts for one function (`variant`), and the effect of a procedure (`effect`), which says whether
  the procedure changes only the rows of a table (`.table`) or makes the table (`.newTable`). `docs/external-contracts.md`.
  The premise of a contract for a function called in an expression names the parameter types the function has to declare: a function with `ANY TYPE` gets the value
  unconverted. List every column a table function returns, also those you do not use: the premise says that there is no other. Where two contracts of such a function differ in the type of one parameter, a call whose argument may have been converted is refused (4).
- **Several targets in one project:** `target` in `Spec.Evidence` (optional, the last field) says which target a proof is for.
- **`flowtract assess`** says for every call that needs a contract what is known of it and what you have to look up (`forms` in the JSON).
  `--summary counts` has the counts at the top of the diagnosis too (`overview`: every table in exactly one of them).
  When you compare a summary with one of `v0.1.0-dev.5`, read `docs/assess-guide.md` chapter 5 first: some counts mean something else.
  The next steps and the summary name only the obstacles in the way of a final table; those of other nodes, an operation nothing depends on for example,
  stand in the list of the nodes under `DETAILS`. Final tables whose SQL could not be analysed have a next step of their own (`readObstacles`).
  A function the statements make themselves (`CREATE TEMP FUNCTION`) no longer counts as one that is not known.
- **Tables with a STRING inside a STRUCT:** get their metadata with `bq show --format=json`. The rows of `INFORMATION_SCHEMA.COLUMNS` do for a
  diagnosis, but `flowtract import-bq-schema` refuses them, because they do not say the collation of such a STRING.
- `docs/settings.md`: what Flowtract does with each setting of Dataform and dbt.
- **More lemmas for proofs** in `Flowtract.Verify.Toolbox`: the MERGE of Dataform and of dbt on a key of one or several columns without a premise about the rows before the run
  (`Merge.unique_key`, with `0 0` for one column and `[0, 1] [0, 1]` for two; for a table with a FLOAT64 column `Merge.unique_key_stored` and `Closure.StoredSteps.floats`, with an ARRAY column `Merge.unique_key_arrays`; where the UPDATE sets only some of the columns `Merge.unique_key_columns`, `Merge.unique_key_columns_stored`, `Merge.unique_key_columns_arrays`; where the ON has a condition such as a date beside the key `Merge.unique_key_fixed`), the values of a typed row, what a condition that is TRUE says about the values, `UPPER` and `LOWER`, `MAX` and `MIN` of a group. If `by same_run` fails in a
  counterexample, the message says why.

### Changed

- **Counterexamples: `by decide +kernel`** instead of `by decide` for the well-formedness of the data (`postRefutes_of`, `runRefutes_of`), in the guide, the frames
  of the work package and the examples. The old form still compiles, but for a script with several IFs it can take all the memory, and the verification ends with 5. The
  message at the memory limit names the other form; `same_run` says when a text is too long for the limit of recursion (`docs/verify-guide.md` 5.1).
- `flowtract docs` no longer lists `--project` in its help. It never took it; giving it is wrong use (exit code 2) now, where it was unusable input (3).
- **Premises to confirm outside** are listed by `translate` and `verify` only where the closure is concerned (the full-refresh request of dbt,
  declared partition expirations), and the report has each of them once. `read` can list more, and says so. In the JSON of `read`, `translate` and `verify` a warning about
  the full-refresh request has a new member `inClosure` (`true` or `false`): whether the model lies in the closure of the target.
- **The text report of `verify` is shorter.** Of the premises to confirm outside it has only what somebody has to confirm, once, first what
  concerns this pipeline; the reasons stand in the JSON report, and how to confirm each is a table in `docs/verify-guide.md` 6.2. What a result rests
  on is listed by title, first what people of the project can look at or decide.
- **Names of columns.** An output column is refused (4) if BigQuery cannot store it under its name: more than 300 characters, a character the
  documentation does not allow, a reserved beginning (`_PARTITION`, `_TABLE_`, …), or two names that differ only in the case of a letter such
  as É and é. Give the column an alias.
- **Input tables that are views:** where a declared input has an array or a `FLOAT64` column, you are now asked to confirm that, if it is a view, it shows no
  NULL array, no array with a NULL element and no -0.0. This was said before only among what a result rests on.
- **The current date and time:** a goal now has the premise that the statements of a run that use them begin from 2000 to
  2099 (UTC), and in the order of the run. A counterexample with a day before 2000 is refused if the SQL uses the date. It can name
  a time (`times`) and a run that is a full refresh (`refresh`), and it states the value it assumes for a function whose
  value the documentation leaves open (`builtins`; with the `node`, if the value can differ from node to node: `docs/verify-guide.md` 5.1).
- **Texts of your project that a tool writes into its statements as they stand** (conditions, keys, options, types and constraints of a contract, those who
  get a grant) are refused (4) if they could end the place they stand in: an open bracket, quotation or comment, a bracket too many, or a `;`. Where the text is not part of the
  model, only the forms listed in `docs/settings.md` are accepted. The same holds for the texts of dbt functions, types of seeds and names. Also refused: a `sql_header` or
  a query that dbt sends once more and that could change a table or fail then (a model with an enforced contract, the view for the latest version of a model), and
  descriptions, labels, tags and expiration hours that do not give a valid `OPTIONS` (a label that is no text, or one that BigQuery does not allow).
- **Rounding, partitioning, clustering:** a rounding mode written for a column or its table is followed, and you are asked about the
  dataset only where none is written. A table whose output has no column for its `PARTITION BY` or `CLUSTER BY`, or one of a type these
  do not take, is refused (4), also for dbt. New to confirm: a dataset in which the pipeline creates a table with STRING columns has no
  default collation.
- **Branches in scripts:** every run compares the statements Flowtract writes for IF, CASE, loops and RAISE with the script. A script for which this fails is refused (4).
  Refused now is also `SET @@time_zone` under a condition; write one SET outside the branches, with the choice in its value.
  A name may be declared in several branches with different types, such as two `FOR r`; the variable of the second type is shown as `r~1`.
- **`CREATE OR REPLACE TABLE`** over a table the script made with other partitioning or clustering is refused (4). For a table that can be there before the run, with
  `CREATE TABLE IF NOT EXISTS` too, you are asked to confirm that both are the same.
- **`requirePartitionFilter`:** a node whose SQL compares the partitioning column with a constant is no longer listed among what you
  have to confirm. Of an input table you are asked to confirm that it does not demand such a filter, unless every statement that reads or changes it has one that
  is known to count (`docs/translate-guide.md` chapter 5; also which sources of a `MERGE` do).
- **A `MERGE` without the demanded partition filter** is refused (4): where the table demands one and the conditions that BigQuery looks at have nothing to do with the partitioning column (`docs/settings.md` says which), for example
  `updatePartitionFilter: "k > 1"`. So far this was a premise.
- **Constants made from a text or a number** are refused (4) where the value the analyzer computed is not the one Flowtract computes, or cannot be compared: a time with seven or more
  digits after the point of the second, `NUMERIC '5e-10'`, a number with blanks around it. Write the value in another way, `NUMERIC '0.000000001'` for example.
- **Primary and foreign keys** a statement or an enforced dbt contract declares are accepted, and conclude nothing by themselves. BigQuery does not check them but may rely on them,
  so the proof of normal execution **has to show that the rows the pipeline writes satisfy them**; an input that breaks one is a counterexample, although no statement fails (JSON code
  `declaredKeyBroken`). Where the key follows from the input only, state the assumption on the input; of rows from before the run, on the table before the run. A key you do not need is
  best not declared. `flowtract assess` marks such targets (`the rows have to satisfy the declared keys`). How: `docs/translate-guide.md` and chapter 5 of `docs/verify-guide.md`; an example is
  `testdata/shop/keys`. A key on a column that is not there or has a type no key can have is refused (4).
- **Rows an access policy hides:** of a table that keeps its rows between runs you are asked to confirm that neither a row access policy nor
  data masking hides rows or values from the account that runs the pipeline.
- **A very large statement ends with 4** (outside the supported range). Counted are the operations and columns after every `WITH`
  query has been put in each place that reads it; the limit is 5,000,000.
- **An input table that several statements of a run read** may have another content for each of them. A goal speaks about every such run, so a proof that used the
  same rows for two statements does not hold any more. The report, the work package and `check` list the names of the readings with the statements they stand for
  (`readings`), and four premises state a relation between readings where a requirement needs one: `everyRead`, `fixedRows`, `rowsOnlyAdded`, `unchanged`
  (`docs/verify-guide.md` 3.5, example `testdata/shop/readings/`).
  A counterexample in which the plain name stands for a reading in a branch the run does not take is not confirmed.
  One SQL statement counts as one reading, however often it names the input (`MERGE` with subqueries), and a fixed past version is no reading of the
  present content. An assumption about a table the pipeline is not given ends `instruct`, `check` and `verify` alike with 3.
- **Counterexamples** can state a value of every type, `FLOAT64` (`some (.float (.ofBits 0))`) and `BYTES` (`some (.bytes [1, 2])`) among them. The work
  package has a sample for every column.
- **The catalog** shows with its content whatever a requirement, a premise or a target leads to, made by Lean or not. Of the other declarations it shows name and place,
  and explanation and source of those a person wrote.
- **Places in the messages of the analyzer** (`[at 5:7]`) are lines and columns of the text you wrote: of the compiled query, or of a statement
  before or after it, which is then named (`[at 2:8 of SQL text 1 the artifact gives to run before the query]`). Where the place lies in text that Flowtract writes, such as the
  settings in the statement that creates the table, the message says so. Under an enforced dbt contract the lines are those of the compiled query, without the `select … from (` that dbt
  writes before it.
- **`assess` takes less time** for a node that sends many statements, and for a dbt project with many ephemeral models.

### Formats

| Format | `v0.1.0-dev.5` | `v0.1.0-dev.6` |
|---|---|---|
| answer of `read` | `flowtract-read-output/2` | `flowtract-read-output/3` |
| saved result | `flowtract-saved-result/5` | `flowtract-saved-result/6` (`/5` is not read) |

`flowtract-read-output/3`: a node has the new members `relation`, `runs` (what is sent, per kind of run), `notNull`, `settings` and
`externalSha256`, its `incremental` the new member `statement`, and a warning `node` and `inClosure`. The `kind` of a node can be
`materialized view`, and that of an update `method` `byStatement`. No member was removed. A program that reads `/2` has to accept the new version and
the new values.

`flowtract-saved-result/6` is not read by an earlier release. A result saved by `v0.1.0-dev.5` is listed in the catalog as unusable, with the reason, and
the others are shown.

All others keep their version: `flowtract-translate-output/3`, `flowtract-verify-output/5`, `flowtract-check-output/3`, `flowtract-work-package/4`,
`flowtract-assess-output/1`, `flowtract-assess-summary/1`, and the answers of `describe`, `instruct`, `init` and `upgrade` (`/1`). Their answers have members they did not have before.


## v0.1.0-dev.5

Compared with `v0.1.0-dev.4`. Installation needs two commands and nothing prepared beforehand, and
`flowtract assess` says how far an existing project can be verified. **Proofs of an earlier build do not fit
any more.**

To move a project from `v0.1.0-dev.4`: install this version and run `flowtract setup`; then `flowtract upgrade --project <dir>
--apply yes`, `lake update flowtract-formal` and `lake build` in the project. Specifications need `open
Flowtract.GoogleSql.Core`; goals and proofs are written again (below).

### Added

- **`flowtract setup`**: run once after the installation. It has the Lean toolchain of the release fetched
  if it is not there (by elan if you have it, otherwise by curl with a SHA-256 built into the release), and
  changes no default toolchain, no start-up file and no project. `--plan yes` only shows what it would
  do; `--archive <file>` works without a connection. elan is no longer required. It removes only what it made
  itself; a damaged toolchain of its own is made again, one of elan is named.
- **Install scripts `install.sh` and `install.ps1`** on the release page: fetch the archive, compare its
  SHA-256, unpack below `~/.local/share/flowtract`, change the version, uninstall (only what they or `setup`
  made). No administrator rights.
- `flowtract --help` works before the Lean toolchain is there.
- **`flowtract assess`**: diagnoses how far a compiled Dataform or dbt project lies within the
  supported range, without requirements, proofs or a Lean project. It lists every obstacle it finds,
  not the first one, and says what is missing. `--summary` prints a summary that can hold no name and
  no SQL. With `--project` it uses the schemas and the external contracts declared there. It
  verifies nothing (`docs/assess-guide.md`, in Japanese). The output begins with the counts of the
  final tables and with what to do next; external input tables whose columns are missing are listed by
  name, with a query for their metadata that you can run yourself.
- **`flowtract --help` and `flowtract <operation> --help`.** The help of `assess` has every step from an
  existing project to the diagnosis, for Dataform and dbt, and what an AI must not do without asking
  the user; `flowtract describe` prints the same (`applicability` in the JSON form).
- The README is a short entry for people and external AI. The full account of the commands is
  `docs/reference.md`, building from source is `docs/build-from-source.md`. The Agent Skill covers
  installation and the diagnosis.
- **SQL that calls processing Flowtract cannot look into** (models of BigQuery ML such as
  `ML.PREDICT`, `ML.GENERATE_TEXT`, `ML.GENERATE_EMBEDDING`) can be verified under a **contract** the
  project declares in Lean (`contracts` under `[catalog]` in `flowtract.toml`). A proof covers every
  behaviour the contract permits; that the real processing keeps to it is reported as a premise to
  confirm outside. `docs/verify-guide.md` 3.1, examples in `testdata/shop/contracts/`.
- A counterexample says which evaluation it rests on (`reference`): the SQL evaluated as written, or
  an evaluation the documentation leaves to the engine. The report tells the two apart.
- A rule for external AI about contracts: `contractSaysWhatIsKnown`.
- **Less memory for `satShown_computed` and for counterexamples.** That no count, row number or length exceeds INT64 is decided on the rows that are measured, no longer
  by computing every error of the run. Nothing has to be written differently.

### Changed: the Lean toolchain is no longer fetched on the way

- **`verify`, `check`, `instruct` and `translate` no longer have elan fetch the toolchain of Flowtract.** If it is not
  there they end with exit code 5 and name `flowtract setup`. In CI, run `flowtract setup` as a step
  before them.

### Changed: proofs and counterexamples have to be written again

- **The formal semantics of SQL is a new one**, with more types and operators. Statements write
  `open Flowtract.GoogleSql.Core`; the generated goals differ, so **proofs of an earlier build no longer
  fit**. Run `flowtract instruct --task prove` again; its text shows the new lemmas. The data of a
  counterexample have new fields (`shown` instead of `outcome`, `answers`, `days`, `reference`).
- **A counterexample that rests on a check of Flowtract's own** says so. Flowtract computes from a script the text of an `EXECUTE IMMEDIATE`, a number behind
  `LIMIT` and the number of turns of a loop, and checks each of them in a node whose name ends with `#guess`. Where such a check fails, the script itself need not
  fail: the counterexample is never confirmed as `.written`, and the report says that the reading of the script does not hold for its input
  (first line, `counterexamples[].reason`, `ownCheck`).
- **A failing MERGE is shown as one.** Where several rows of the source of a MERGE match one row of the table, the report names the MERGE and its
  table, the values matched, that row and the rows of the source, instead of a subquery inside an expression (`outcome.cause.merge`; the code of
  the error is `mergeSourceRows` there, not `scalarSubqueryRows`). The data still say `.early`. The kernel confirms that the MERGE can fail; the
  rows are computed by Flowtract.
- **A failing run "has no successful result"**, where the report said that it writes no result: what earlier statements of the run wrote may stay.
- **A counterexample with the reference `.written`** is confirmed only if the error it shows, and the
  cause it states, are among the reasons why the SQL evaluated as written has no result. Evidence written
  with a source build between `v0.1.0-dev.4` and this one may have to be written again; the reasons are
  listed by `Closure.failures`. A run that fails in a subquery or an external call inside an expression is
  written with `.early` (`docs/verify-guide.md` 5.1).
- **A declared dependency that the SQL does not read is accepted** (it was refused with exit code 3). It stays in the
  closure: an upstream table or view is translated, and one outside the supported range still makes the target
  unsupported (4); an external input table still needs its schema. The report lists such dependencies
  (`ordering.unread`), `translate` states them per node (`dependencies`, `unread`), `assess` as `unreadDependencies`. A
  table that is read and not declared is refused as before.
- Premises that come from the capacity of the execution environment are added by Flowtract where an
  operation needs one, and are always shown.
- Output formats: `flowtract-verify-output/5` (was `/4`), `flowtract-saved-result/5` (was `/4`),
  `flowtract-work-package/4` (was `/3`), `flowtract-translate-output/3` (was `/2`). **The semantics digest differs too: a result saved by
  an earlier build is shown as one that needs re-verification**, so run `verify --save-result` again.

### Changed: the page of the catalog

- **The page needs a browser with WebAssembly.** What it shows and offers are Lean definitions compiled to
  a module inside the same single HTML file; it still opens offline as a local file. A hosting that sets a
  content security policy of its own has to allow `wasm-unsafe-eval`; `unsafe-eval` is not needed.
- A change of a declared contract is shown in the difference as a change of the premises, and the overview
  lists the declared contracts also before there is a verification result.

### Fixed

- **`verify` has the Lean kernel confirm the declared schemas of the input tables** against the constant
  your project names, instead of relying on the program that reads it. A mismatch ends the run with 5.
  The constant now has to be in a module that is read as the specification (a package that
  several projects share may hold it); otherwise the run ends with 3.
- **The width of the side list of the catalog can be changed again**, by dragging its edge or with
  the arrow keys on it. The function was lost when the screens were rewritten for `v0.1.0-dev.3`.
  The width stays from screen to screen and, where the browser keeps it, for the next visit.
- **Going back in the catalog returns to what was open.** Formulas, sources and tables opened inside
  a condition, folded lines of a reading and the opened lists of definitions were closed again, so
  that the page came back at another place.

### Changed

- **`instruct --task formalize` and `--task amend` with options that name a pipeline or compiled
  artifacts end with 2** (wrong use) and no longer with 4: these tasks do not take them, and no
  later build is meant to. To learn what an existing pipeline does, the external AI reads its source
  and its compiled artifacts itself. Without these options nothing changes.
  The same holds for `--task repair --artifact requirement`, which ignored these options without a word.
- The rule for external AI about a premise it adds (`justifyAddedPremise`) says what has to be
  reported and tells five kinds of premise apart.
- **`verify` and `check --artifact proof` say once, and first, when the project's goals module is
  not the one of the run** (`STALE GOALS`, with the first line that differs and what to run), also
  when the proofs do not compile or no evidence is given. For a theorem that does not prove its goal they say what it states:
  the same goal for another model, or the goal of another proposition. Where only the names of the
  output columns differ, they say that the proofs were accepted. The JSON documents have the new
  members `goalsModule` and, for `check`, `notes`. Verdicts and exit codes are as before.
- Refusals say what to do: `a AND b AND c` (two operands are read: use parentheses), dbt results
  compiled with `--no-introspect`, a table that depends on an assertion (and what is lost
  without that dependency).
- The rules for external AI say more: contradicting documents, witnesses of satisfiability with rows,
  several proposals for the SQL, usage scenes when nobody can be asked, identifiers of retired
  requirements, the built copy to keep before a change.
- `quality.json` lists words that contain a negation or a quantity (`ない`, `すべて`) as
  `notable-word` in the class `confirm` and no longer in `metadata`: they stay when the definition says so.
- The archive has the two user guides (`docs/`, in Japanese).
- **SQL that is nested deeper than Flowtract reads ends with 4** (outside the supported range), with the
  reason `statement nested deeper than the reader follows`. A long sum without parentheses can be such a
  statement; `docs/translate-guide.md` says how to write it.

## v0.1.0-dev.4

Compared with `v0.1.0-dev.3`. The supported SQL is the same. No format that users read or save got
a new version and no exit code changed. The semantics digest differs (the texts of refusals belong
to it), so a result saved by an earlier build is shown as made with another one: verify again.

To move a project from `v0.1.0-dev.3`: `flowtract upgrade --project <dir> --apply yes`, then
`lake update flowtract-formal` and `lake build` in the project. Specifications and proofs need no
change of names. From an earlier build, follow the steps of `v0.1.0-dev.3` below with the tag
`lean-v0.1.0-dev.4`.

### Fixed

- **`flowtract docs --results` could show a saved result as corresponding over an older
  catalog.** `docs` reads the compiled modules in the project's `.lake/build`. When they were not the
  compilation of the present sources (not built after a change, or the build failed), the catalog
  showed the older requirements beside a saved result of the present ones. `docs` now asks `lake`
  (it builds and fetches nothing) whether its modules are up to date and where they are, compares
  that with the directories it reads (`lib` and `src` in `flowtract.toml`, the packages,
  `LEAN_PATH`), looks whether a module lies compiled in two of them (left over after it was moved to
  a package), and whether the files changed while it read them. If one of these does not
  hold or is not known, it warns with the reason, writes `"compiledUpToDate": false` in its answer
  (`"baselineUpToDate"` for a baseline), says it in one sentence on the overview of the catalog,
  and shows a saved result as one whose correspondence cannot be confirmed. What to do, as a rule:
  `lake build`, then `flowtract docs` again.
- **The work package said "NOT COMPLETE" without a reason** when a statement used an instance
  that Lean had proved with auxiliary theorems (an own `Decidable` instance, for example).

### Changed

- **`FLOWTRACT-INSTRUCTIONS.md` begins with what the task needs**, with a table of contents and line
  numbers; definitions and lemmas follow as reference. For a pipeline of several tables it writes
  out the queries and a skeleton for this shape. The formal package has lemmas for it
  (`postGoal_tables`, `runGoal_tables`, `srcSem_mem`), for sums (`Expr.safe_add`,
  `Expr.safe_add_cols`, `Expr.safe_abs`), and a worked example, `Flowtract/Examples/TwoTables.lean`.
- **The report** says in its first line how many conditions are not formalized when a verification
  is established, and gives the author's reason for each. When only the satisfiability theorem is
  missing it says so, and what to do in each case. When a theorem does not fit its goal it names
  a difference between `used` and the type of the theorem as a possible cause.
- In the text report control characters and controls of the text direction in texts of an author are
  written as visible numbers (`\u001b`), as line breaks were before.
- **`flowtract describe` lists the supported SQL.** A refusal (exit code 4) names the construct in the
  words of SQL (JOIN, GROUP BY) beside the name of the analyzer, and says what to do next.
- **`flowtract import-bq-schema`** says what it expects when it is given the column list of
  `bq show --schema`.
- The instructions and the files of `flowtract init` show how to write an assumption, the words
  for the readings, and which values have to be written out as literals. The rules for an external AI name the
  treatment of NULL as a question for the people who own the requirement.

## v0.1.0-dev.3

Compared with `v0.1.0-dev.2` (the two earlier development builds, `v0.1.0-dev.1` and
`v0.1.0-dev.2`, were withdrawn: notices of third-party components were missing from their
archives). The supported SQL is the same, very small fragment: per table or logical view one
`SELECT` over one table with an optional `WHERE`, values of type BOOL and INT64, a few
functions. Incremental tables, joins and aggregation are still refused.

### New

- **Output columns are part of the specification.** Every statement names the columns of the
  final table with type and order; a difference from the SQL (also an exchange of two columns
  of the same type) prevents an established verification.
- **REQUIRED columns are premises.** That a column of a declared input table with the mode
  REQUIRED holds no NULL is a premise of every goal, added by Flowtract and reported as a
  premise to confirm outside.
- **Commands for starting and for external AI.** `flowtract init` writes a new Lean project,
  `flowtract upgrade` reports (and with `--apply yes` makes) the change of an existing one to
  the installed release, `flowtract describe` describes the command line and the work, and
  `flowtract instruct` gives work packages for writing (`formalize`), changing (`amend`) and
  correcting (`repair --artifact requirement`) a requirement system besides `prove`. The
  archive has an Agent Skill in `skills/flowtract/`.
- **Saved verification results.** `flowtract verify --save-result <dir>` writes a deterministic
  document for review in Git; `flowtract docs --results <dir>` shows it in the catalog and says
  whether it agrees with the present object. A saved result may contain confidential SQL,
  schemas and data, and it is never evidence for a later verification.
- **The catalog** has a project overview with the purpose tree, a requirement list, requirement
  pages with a reading of every proposition in words (Japanese only), results, premises and
  counterexamples in place, a difference and a reference. `flowtract docs` also writes a quality
  check of titles and words (`quality.json`, `quality.txt`); it never affects `verify`.
- **Normal execution** is shown as a requirement that Flowtract adds to every requirement system.
  Its identifier `flowtract:normal-execution`, reserved for propositions before, is reserved for
  requirements too: a requirement of your own must not use it.

### Changed

- **The archives are smaller, and every command that runs a Lean program needs the Lean
  toolchain** (also `read`): the Lean programs use the shared libraries of the installed
  toolchain, which Flowtract finds by itself. Without the toolchain `read` ends with exit code 5
  and prints the command that installs it; it downloads nothing.
- The Lean package is a tag of its own, `lean-v<version>`, that holds the package only.
- Namespaces of the formal package: `Flowtract.Sql`, `Flowtract.Resolved` and
  `Flowtract.Analyzer` are `Flowtract.GoogleSql`, `Flowtract.GoogleSql.Resolved` and
  `Flowtract.GoogleSql.Analyzer`. The meaning is the same, the semantics digest is another one.
- Output formats: `flowtract-verify-output/4` (was `/2`), `flowtract-work-package/3` (was `/2`),
  `flowtract-check-output/3` (was `/2`). New: `flowtract-saved-result/4`,
  `flowtract-describe-output/1`, `flowtract-init-output/1`, `flowtract-upgrade-output/1`.
  Unchanged: `flowtract-read-output/2`, `flowtract-translate-output/2`,
  `flowtract-instruct-output/1`. The list of unused evidence (`unusedEvidence`) is gone from the
  report; it was always empty.
- A resource limit that is identified as the cause of an end is exit code 5 on every system; a
  build that fails for a cause that cannot be identified is 3.
- Packages the Lean project requires are looked at before `lake` is started; a missing or damaged
  one ends the run with the steps that repair it, and Flowtract does not fetch it.

### Migrating a project from v0.1.0-dev.1 or v0.1.0-dev.2

In this order (tried on the sample of `v0.1.0-dev.2`, on one Windows machine). `flowtract upgrade`
makes the change of step 1 and prints the other steps in the same order.

1. **The Lean package and the toolchain.** `flowtract upgrade --project <dir>` reports the change,
   `flowtract upgrade --project <dir> --apply yes` makes it: in `lakefile.toml` the line `rev`
   becomes `rev = "lean-v0.1.0-dev.3"` and the line `subDir = "formal"` goes; `lean-toolchain`
   names the toolchain of the release. Nothing else is changed. It changes nothing when the package
   is required by a local path (`path = …`), and leaves the entry alone when it has no `rev`. By hand,
   the entry is:

   ```toml
   [[require]]
   name = "flowtract-formal"
   git = "https://github.com/januaraid/flowtract"
   rev = "lean-v0.1.0-dev.3"
   ```

   Then remove `.lake/packages/flowtract-formal` of the project (the clone of the earlier form) and
   run `lake update flowtract-formal`, which leaves every other package at its revision. Do not run
   `lake build` yet: the project does not compile before the next steps.
2. **Names.** In the files you wrote, replace `Flowtract.Sql` by `Flowtract.GoogleSql`,
   `Flowtract.Resolved` by `Flowtract.GoogleSql.Resolved` and `Flowtract.Analyzer` by
   `Flowtract.GoogleSql.Analyzer`, in `import`, `open` and qualified names — also in names that
   `open Flowtract` shortened: `Sql.Row` is `GoogleSql.Row` now. `Flowtract.Schema` stays.
3. **Output columns.** For every final table write its columns once and use the list in every
   statement about the table — from what the readers of the table rely on, not copied from the SQL:

   ```lean
   def validOrdersColumns : List OutputColumn :=
     [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]
   -- in every ReqDef of the table:
   --   before: columns := [.int64, .int64, .int64]
   --   now:    columns := validOrdersColumns
   ```

   `flowtract check --artifact requirement --project <dir>` checks the structure of the result.
4. **The goals module.** Run `flowtract instruct --task prove …` with the options and the `--out`
   you used before. It writes three files again: `Goals.lean`, `flowtract-work-package.json` and
   `FLOWTRACT-INSTRUCTIONS.md`. If one of them was edited, it writes none of them and ends with exit
   code 3; delete the edited file if the edits are not needed, and run it again.
5. **Proofs.** The premise about a row of an input table now also says that REQUIRED columns are
   not NULL. Where a proof took the types of the row from it (`h r hr`), take its field:
   `(h r hr).typed`. Then `flowtract check --artifact proof …` lists what is left.
6. **Verify** with `flowtract verify …`; results of an earlier build are no evidence for this one.
7. **Saved results.** Development builds before this one saved none. If you saved results with a
   build from source, save them again with `flowtract verify … --save-result <dir>`: files of the
   formats `/1` to `/3` are listed as unusable, and any result made before the names changed asks
   for a new verification.
8. **Readers of the JSON output** of `verify`, `check` and `instruct`: accept the new format
   versions above and drop `unusedEvidence`.
