import Flowtract.Verification

/-!
# Flowtract.TrustBoundary — external obligations and the conditional end-to-end chain

Nothing here is assumed as an axiom. External obligations are explicit *hypotheses*;
the end-to-end theorems state exactly which of them a real-world guarantee depends on.

## What Flowtract is responsible for (owner decision 2026-12-13, seventh directive)

Flowtract's responsibility is one statement: **the given compiled artifacts satisfy the
formalized requirements under the stated premises**, established by proof. Not
guaranteed, and reported where needed as an outside confirmation or a trust boundary:

* that the compile conditions were exhaustive (every variable, target, state and flag
  with which the project is ever compiled);
* that the settings of the development and the production environment are appropriate;
* that compile variables were applied exhaustively;
* that the verified artifacts correspond to what production runs;
* the correctness of Dataform and dbt themselves;
* the correctness of BigQuery itself;
* interference by processing outside the verified closure;
* operational procedures and approvals.

Flowtract connects to no real data and no production environment.

**The compiled artifact is the authoritative object of verification** (same directive).
The statements a framework sends for a node are written from the artifact as the tool writes them
(`Adapter.RawNode.jobs`, `Adapter.UpdateStatement.jobs`): the statements around the query, the statement that creates
the table, and the one that updates it. They are analysed and converted like the query. What each statement does to
the tables has a meaning of its own (`GoogleSql.Tree.Script.Ev`, `GoogleSql.Tree.Command.Ev`). A script is rewritten into nodes
of resolved queries that permit exactly the same rows of the table of the node and can fail exactly when the script can
(`GoogleSql.Tree.script_nodes`, and `script_tables` for the tables of a Dataform operation; for all nodes of a delivered translation together
`Translate.step_statements`; none states which error occurs or what a stopped script leaves), and the conversion of these into the formal
model keeps what is established (`Translate.step_preserved`); the model may permit more. The SQL a framework
actually sent is used only during the development of Flowtract, for comparison; obtaining or submitting it is never a
condition of using the product, and there is no verification mode that takes it as an input. **None of this shows that
the framework in fact sends these statements**: that it does stays a trust boundary, supported only by finite
comparisons with real runs.

**User-defined functions of BigQuery** (same directive) are a different thing from the
macros that generate SQL. A temporary function written in SQL inside a script of the closure is replaced by its body
(`GoogleSql.Tree.Script.Inline`), and so is a function that stays, if an operation of the project that the caller waits for defines it with
`CREATE OR REPLACE FUNCTION` (`Adapter.linkFunctions`). That no processing outside the closure defines the same function anew belongs to the
outside premise that nothing outside interferes. The definition of any other function is not read: a call of one, like a call of a machine
learning, AI or remote function, is an **external call** (`GoogleSql.Core.Contract`): it is accepted
only if the project declares an external contract for it, and nothing is known about it but what that
contract says. Its meaning is never guessed; without a contract no verification is established.

**SQL parser** (same directive, and the owner's additional directive of the same day).
For GoogleSQL the official analyzer is adopted conditionally (owner decision 2026-12-13,
eighth directive): Flowtract's own WebAssembly build of the official source, pinned in
`GoogleSql.Analyzer.pinned` and run by the shell since E2. The analyzer itself is not part of this
specification; the reading of its answers and the conversion are (`Translate.step`).
Pipeline framework, SQL
dialect, execution engine and SQL parser are independent axes; the first three are named
by the caller (`Cli.Combination`), the parser is not an option today and gets no
plug-in mechanism before one is needed. Per dialect the order of preference is: the
official parser, a mature open-source parser, an implementation of our own — among the
candidates that satisfy the product requirements (REQ-48: the three operating systems
natively, no build environment, no outside service); a different parser per operating
system is in principle not adopted. The correctness of a parser may be a trust boundary;
the conversion of its result into the formal model is Flowtract's responsibility, and
SQL a parser accepts but the formal semantics does not cover is detected and refused —
acceptance by a parser is never verifiability.

External obligations (not established by Lean):
* `EngineConformance`   : every outcome the execution engine can produce for the compiled
                           SQL is permitted by the source semantics (engine ⊆ model).
* `EngineLiveness`      : the real engine yields some outcome (availability, quotas,
                           permissions — residual operational checks).
* Stated assumptions    : whether an assumption the specification states holds on the
                           real data. Flowtract has no access to real data; a proved
                           proposition holds *under* its stated assumptions, and these are
                           reported as assumptions to be confirmed outside (for example by
                           dbt / Dataform tests and assertions). Stating an assumption never makes
                           an SQL construct without formal semantics verifiable.
* External contracts    : whether an external function behaves as the contract the project
                           declares for it says (`GoogleSql.Core.Contract`). A goal is proved for every
                           behaviour the contract permits, and a result that rests on a contract is
                           reported with it. The contract itself is confirmed outside. A contract covers
                           the calls of the declared function and no other construct.
* Capacity of the engine: that the counts, row numbers and lengths fit INT64 wherever the engine may evaluate them in the run: in every
                           permitted order, also on rows that a condition or a join drops, whichever permitted result the engine
                           chooses (RAND, ANY_VALUE, LIMIT without a total order), and for every permitted answer of an
                           external call (`Verify.PrintedPremise.environment`, the hypothesis `GoogleSql.Core.Closure.SizeFits` of a
                           goal; that the two are about the same sizes is `Verify.fits_iff_listed`, and that the sentence has a phrase
                           for every way in which two permitted runs differ is `GoogleSql.Core.Freedom.complete` with `Verify.size_everywhere`).
                           Flowtract adds these premises itself, only for operations the closure uses, and
                           lists them. It adds none about the values of the data.
* Moment of the run      : that every statement that uses the current date or time, and the one that makes the target, begins from
                           2000-01-01 on and before 2100-01-01 UTC, and that these statements begin in the order of the run: the
                           order of the nodes is kept, and the clock does not go back (`Verify.PrintedPremise.clock`, the hypothesis `Verify.Model.ClockFits` of a goal). Added by
                           Flowtract, one rule for the whole product, only where the closure has such a statement, and listed. It says
                           nothing about dates and times in the input.
* `CheckersSound` (Verification): soundness of every trusted checker the verification
                           re-run.
* Reader faithfulness: `Checkers.graph`, `catalog` and `config` read the official CLI
  compiled artifact, catalog and execution configuration (with the SQL dialect and the
  execution engine) named by a `VersionIdentity`. `Checkers.resolve` and `Checkers.lib`
  must *equal* the trusted elaboration (`CheckersSound.resolve/lib`).
* Semantics digest (`Flowtract.SemanticsDigest`): the formal semantics is identified by a
  digest computed from the content of the declarations that give a proof goal its meaning
  and of everything they refer to; there is no hand-maintained version name. Lean
  establishes what the digest covers and how it reacts to a change, for a *given*
  extraction and a *given* hash (`closure_covers`, `digest_stable`, `digest_sensitive`).
  Not established by Lean: that the extraction says what the Lean environment of the
  running tool contains (reading the environment); that a content identity stands for one
  content and that the hash of a closure does not collide (stated as an explicit
  hypothesis in `digest_sensitive` and `digest_eq_same_semantics`, never postulated);
  that the identity of an external declaration — name, type, and the Lean
  distribution it comes from — stands for one content of the Lean core and Std library
  (they are not followed); that the list of roots (`SemanticsDigest.roots`) names every
  declaration a goal's meaning starts from (a human judgement); and that
  `Checkers.semantics` is the value this definition gives for the tool's own environment.
  `digest_sensitive` says no more than: different closures give different values provided
  the hash does not collide on them. Deliberately outside the roots: the generation of
  proof goals and the decisions of acceptance (goals are generated anew and compared at
  every run; for a saved result, which was made by the rules of the version that wrote it, these rules have
  an identification of their own, `Verify.Saved.Kind.acceptance`: that it covers what decides — the roots
  `Verifier.Acceptance.roots`, not the reports, the command line, the shell or the tables of the compiled files of Lean and of the formal package — and that it was computed from the
  environment the verifier was built from is trusted); the concrete goals a run of `verify` checks proofs against
  (`Verify.postGoal`, `Verify.successGoal`, `Verify.runGoal`, `Verify.satGoal`), their
  certified forms (`Verify.certPost`, `certSuccess`, `certRun`, `certSat`) and the trees
  of the reading (`Spec.systemsTree`, `Spec.evidenceTree`) are roots. The conversion from SQL to the formal model is among the roots as
  far as it is a Lean definition (`Translate.step`, `Translate.Delivered.render`). **Not
  reachable from the roots:** the analyzer module itself (identified only by the digest
  pinned in `GoogleSql.Analyzer.pinned`). `Checkers.resolve` / `Elab.resolve` is still an argument
  of `Goal.denote`; in a run of `verify` it is built from the translation
  `Translate.step` delivered in that run (`Verify.modelOf`, `Verify.checkers`).
  The computation over a real environment is program code of the verifier since E3
  (formal/Verifier/Digest.lean; the implementer's work, not approved): the value of the
  tool is computed when the verifier is compiled, the value of the project at every run,
  and `verify` compares the two. Trusted and not proved: that code, the hash function,
  and that the value built into the tool is the digest of the definitions compiled into
  it. While the verifier is compiled, SHA-256 runs as a native library made from the same source,
  trusted like the code of the executables. The examples of this specification use an obviously fictional value.
* Reading the Lean specification faithfully: `Checkers.spec` reads, from the
  specification text given as input and identified by its digest, what that text states
  for the target: the propositions to verify, the stated assumptions, the conditions
  without a formal proposition. The verification compares the request with what this
  reader returns
  (`VerifyValid.specification`, `spec_difference_rejected`, `verify_covers_read_spec`);
  that the reader returns what the text says, and that the text is the one its digest
  names, is not established by Lean. The reader reads the input of the run; it is not a
  store of specifications.
* Composition: the real pipeline run is the run of the statements of the nodes, one after the other in the order of
  the dependencies, and each statement writes its table as a whole or not at all (`GoogleSql.Core.Closure`,
  `GoogleSql.Core.Stages.closure`). A script is no transaction: a statement that fails ends it, and what earlier statements wrote
  stays (`GoogleSql.Tree.Script.Ev`). That `INSERT`, `MERGE`, `UPDATE`, `DELETE` and `CREATE OR REPLACE TABLE … AS` behave in BigQuery as
  their meaning says — NULL keys matching nothing, the failure when several
  source rows match one row, no partial write, the table's state read before the write —
  is not established by Lean. For the examined tool versions the statements and the
  resulting tables were compared with real runs on a BigQuery development project (NULL
  keys, duplicate source rows, a failing single statement leaving the table unchanged);
  that is a finite comparison, not a proof, and it did not cover failures inside multi-statement scripts
  or the atomicity of `CREATE OR REPLACE TABLE … AS`. An update for which the tool's statements cannot be written from the
  artifact is UNSUPPORTED (`Adapter.UpdateStatement.unknown`).
* **Nodes that run at the same time.** The tools start a node when its dependencies have ended, and nodes without an order between them may overlap. That evaluating them one after another
  loses nothing is proved (`Translate.step_parallel`), of statements that read what the tables hold when the statement begins and whose writes appear together when it ends, whose result
  depends only on the tables it reads, and of a tool that keeps the declared order. All of this is trusted; the first is what BigQuery documents of a query and of a DML statement, the last what
  Dataform and dbt document of dependencies. The theorem is about any statements with these properties; that the converted statements of a closure are such ones and compute what the model says of
  their nodes, so that `Verify.verified_run` speaks about every parallel run, is not proved. Every closure with nodes without an order between them rests on this. That an intermediate table of one node is touched by no other node is a hypothesis of the theorem.
* **What earlier runs left** (`Adapter.pastName`). A node that reads a table which is written only after it, by the declared order, finds what the table held when the run began: proved of the
  elements of the project (`Adapter.past_sound`, `Translate.past_untouched`). Where the table is missing, it finds one without rows only if a `CREATE TABLE IF NOT EXISTS` surely ran before
  (`Translate.step_begun`, `GoogleSql.Tree.begun_script`); otherwise the reader fails. Which elements write the table is read from their SQL (`Adapter.Writer`). An element whose statements cannot all be seen (a procedure
  call, dynamic SQL) and which may run before the read is named in the report (`Adapter.past_unclear`). That none of these and nothing outside the project writes it in
  between, that it has the declared columns, and every assumption about its rows are confirmed outside; so is that nobody has left there, outside the project, a view or an external table over what this run writes (an element of the project that can do so is refused: `Adapter.Writer.shows`); nothing about them is derived from the SQL of this run, since earlier SQL may have written them.
* **Which errors are possible.** BigQuery is trusted to return the result the SQL means; which errors a run
  may meet on the way is documented in part only. The model (`GoogleSql.Core.EDen`, `GoogleSql.Core.Den`)
  counts as possible: an error of any argument of an ordinary call; an error of an operand of AND and OR, although
  the run may also succeed when another operand decides the result or is NULL; an error of an expression on a row
  that a condition (WHERE, ON, HAVING, QUALIFY) or LIMIT drops, on any combination of rows of the inputs of a join, on one side of a join
  alone, and on a row of a side an outer join keeps, filled with NULL, if it has no partner or a condition or an inner join above the outer join or inside
  its other side can drop the partner first (alike for LEFT JOIN UNNEST, and for a subquery once the columns it reads of its outer row are there, `GoogleSql.Core.Rel.finds`); an error of an aggregation or
  window computed before rows are dropped, over rows of one side of a join, each once, or over the rows two tables give
  together, by a condition written between them, before a further join drops some of them; and an error of an aggregate with HAVING MAX or HAVING
  MIN over the rows of a value that is not the greatest or least. Not counted: an aggregation over the pairs of rows
  of a join that its own condition drops, over rows that are kept mixed with rows that are dropped, or over a row of an outer join filled with
  NULL although it has a partner, or over rows that a DISTINCT, a HAVING MAX or MIN inside the call or the frame of a window function leaves out. No document and no source that was read names a plan that
  computes so, and a plan without a ground is not modelled; that none was seen in the statements `GoogleSql.Core.uncountedErrors` lists is an aid only. No page excludes it either, and so
  every translation in which one is conceivable says so as an outside premise, with the nodes (`Translate.droppedPremise`). What is conceivable is `GoogleSql.Core.Rel.Uncounted`: a function that fails on some rows, over
  an operator that may drop rows or adds the value of a subquery or of a call that leaves out rows of its group or partition, or itself called so that rows of its group are left out. Of the nodes that run such a query none is missing (`Translate.step_dropped`), and wherever an
  operator below such a function does not hand on all rows, pairs of rows and values its inputs give, the query is such a one (`GoogleSql.Core.Rel.uncounted_of`, `Rel.Keeps`). A function computed over the rows of several
  groups, partitions or outer rows together is not in `Uncounted`; so the premise is printed for every node whose statement calls an aggregate or window function that can fail, or an external table function, whatever rows it is given (`GoogleSql.Tree.WrittenForm.folds`, `Translate.step_written_forms`); that the others never fail is proved (`GoogleSql.Tree.agg_never`, `place_never`), and that they are all that the printing of the premise passes over (`GoogleSql.Tree.Stmt.Ev.unfolded`). Not counted, and assumed not to happen: an expression the engine derives from an equality between columns, the value of a subquery computed early with the other column of such an
  equality, and a join or a subquery it moves by a derived equality (so with `a.k = d.k`, a LEFT JOIN by `b.k = a.k` counts more errors than the same one by
  `b.k = d.k`: head of `GoogleSql.Core.Early`); EXISTS computed before a column is there that only its select list reads; a provisional TRUE of EXISTS
  or IN, before the condition or the comparison that decides it is applied; an expression over an input without rows;
  more than one row of a scalar subquery in the two cases the head of `GoogleSql.Core.Early` names; NULL in the place of the value of a variable of a script, which
  the model reads from a table with one row, while the SQL has no subquery there (`GoogleSql.Core.Rel.ofVariable`). Not counted either: an error of the branch a conditional expression does
  not choose, as documented — unless it comes from a subquery or an external call inside that branch, which is counted. This reading rests on the documentation and on a finite number of observations; it is
  not proved. **An error BigQuery can raise outside it would not be covered by a proof of normal execution.**
  In the other direction the model permits errors that need not occur on a real system.
* **Tables that keep their content between runs.** Such a node has a case for each state a run can start from: its table is
  not there, it is there, and it is there and a full refresh is asked for, where the project permits one (`Verify.Case`,
  `GoogleSql.Core.Update`). Every goal speaks about every case (`Verify.Program.postGoal`, `successGoal`, `runGoal`). The columns of the
  query are matched to those of the table by the names in the statements, which the analyzer resolves.
  That the cases are all the runs the project makes is trusted: a run that overrides the declaration of a node is outside the model.
* State before the run: that the table the real run starts from is the state the proof
  goal quantifies over is not established by Lean. A proof under an
  assumption about that state says nothing about whether the state in fact satisfies it. What the creation establishes and
  every run preserves holds after every sequence of runs (`Verify.Program.after_every_run`), provided that every one of
  these runs satisfies the assumptions and that nothing else writes the table; both are confirmed outside. Where one statement
  writes the target, runs that stop partway are covered too (`Verify.Program.after_every_stop_once`), provided that a statement writes
  all it writes or nothing, which is trusted, and that no statement of a stopped run ends after the next run began, which is
  confirmed outside.
* **Schema of the existing table of an incremental node**, and of an operation that keeps its own table (owner decision 2026-12-13,
  seventh directive). Which table must have which schema is derived from what the node makes: the types and the
  names of its output columns (`Pipeline.expectedTables`, `Pipeline.expectedTables_complete`). It is a premise of
  every proof goal (`Verify.statePremise`) and is printed with every column (`OutsidePremise.existingSchema`). **That the real table
  has that schema is an outside confirmation**: Flowtract reads no warehouse, compares no
  actual schema and never says it did. A table changed outside the model (a column added
  by hand, by `on_schema_change`, by another tool) is not the state the proofs speak
  about. The premise is about shape only (`Verify.statePremise_shape_only`): it says nothing about which rows are there.
  NOT NULL, lengths and default values are read from the statements that create the table; that the real table has these, and no others, is
  confirmed outside, and is reported where a limit is written or a default value is used (`GoogleSql.Tree.Scope.notes`).
  **A column's limits are checked on the rows that are written, and on no others.** NOT NULL, a length and a precision speak about the rows a statement writes; a row its query
  does not yield (a WHERE, a join, HAVING, QUALIFY, LIMIT drops it) is never compared with them. The model has this as a table between the query and the check
  (`GoogleSql.Core.Rel.settled`, `GoogleSql.Tree.insert_settled`, `update_settled`, `acts_settled`). Its ground is what a constraint of a table says, and finite observations: with INSERT, MERGE and CREATE TABLE AS, on
  tables of 3 and of 300,000 rows, no dropped row made a statement fail, and a written row that breaks a limit did. No proof, and the documents do not say it in these words. It covers the check alone: an expression of the query, a CAST the author writes included, can still be
  computed on a dropped row. Where the columns of the rows of the query are not known to the conversion, the check keeps the wider freedom of an expression.
  A default value is computed where it is declared, and the statement fails if it does not fit its column (the page on default values, and a few observations): this is
  part of the run (`GoogleSql.Tree.checks_held`); what is not computed cannot fail (`GoogleSql.Tree.settled_fine`). Definitions, and no theorems, are: that the limits a table carries through a script are those
  written for its columns, that a value is rounded by the mode that is written, which forms a default value can have (`Expr.declarable`, from the same page), and that the outermost cast to the length or
  precision of the column around a default value of CREATE TABLE is the one the analyzer adds (`Expr.asWritten`, seen for every form that was tried). The rows that ALTER TABLE, COPY and CLONE take over are not checked again.
* ALTER TABLE on columns, and CREATE TABLE LIKE, COPY and CLONE (`GoogleSql.Tree.Scope.alterOf`, `Scope.inherited`). Assumed from the
  documents: a new column is NULL in the rows that are there, a kept or renamed column keeps its values, SET DATA TYPE converts as CAST does (`GoogleSql.Tree.Reference.Altered` states the statement, and `altered_read` proves that what is read does it, failures over its columns included),
  the new table of LIKE, COPY and CLONE takes over columns, the demand of a partition filter, the expiry
  and the expiration of partitions, and the partitioning and the clustering that the statement does not write. A column of the new table keeps the rounding mode of the source, whatever `default_rounding_mode` the statement writes
  (a few observations for LIKE, COPY and CLONE, fields and elements included; the documents say it of LIKE and COPY only). A source that is declared with an expiration of partitions is refused, and so is a source that a node of the
  pipeline makes with one of the others (the demand of a partition filter is a premise about the new table instead: `Translate.taken_filter`), or whose partitioning or clustering, followed over any number of copies, does not fit the statements (`Translate.takenFault?`).
  **Assumed, observed and not documented:** that the new table takes over default values, NOT NULL, lengths and precisions (default value, length and NOT NULL observed once for each of LIKE, COPY and CLONE, 2026-12-28; no official page says it).
  If a default value were not taken over, NULL would be written where the model has the value: so every statement that uses one lists the table and the columns as a premise (`GoogleSql.Tree.lentNote`, `Translate.step_lent`). A precision or a scale rounds what is written, so
  it is a premise where the table is made (`digitsNotes`, `inherited_digits`). A length and NOT NULL change no value (`Limit.rounded_same`): where the model has one and BigQuery has not, the model fails for a row that BigQuery writes, and an established verification has excluded every failure;
  no handler can turn that failure into a success (one that can end successfully is refused), and no premise and no reader of the table concludes from such a limit that a value cannot occur (only the declared schema of an input table does, `Verify.InputRow`). These uses were looked through, which is no theorem.
  That a statement succeeds (an ALTER too: `altered_read` is not joined to a delivered translation yet; the columns it starts from are those of the expected tables, `Verify.known_schema_of_run`, and where the lengths or NOT NULL of a table from before the run decide whether BigQuery accepts it, also through copies made with LIKE, COPY or CLONE, or in a copy job of `copy_partitions`, that they are the written ones is asked for, `GoogleSql.Tree.alter_exact`, `GoogleSql.Tree.inherited_drawn`, `Translate.step_columns_before`), and that a source outside the pipeline has none of them, is confirmed outside.
  Proved for a whole closure: a successful run leaves every such table with the column types it is expected to have, whichever
  case it is (`GoogleSql.Core.Stages.keeps_schema`), so the premise about the types holds again before the next run if nothing else changes the
  table. The names are not part of that theorem. If the closure is not well typed the expected tables are "not available", never a partial
  list (`closureExpectedTables_complete`).
* Catalog conformance: that the real input tables have the schemas of the catalog the
  type check of the closure uses (`Checkers.catalog`) is not established by Lean.
* Reading of compiled artifacts (`Flowtract.Adapter`, phase E1). The reading rules
  (`Adapter.Dataform.read`, `Adapter.Dbt.read`) and the whole judgement of the operation
  `read` (`Adapter.readAnswer`) are definitions of this specification over a JSON value
  and are run as they are. Lean establishes that every entry of the sections the rules
  read is read, a table / node with its queries, its declared dependencies and its
  declaration of the update as written (`Dataform.table_read`, `Dataform.actions_read`,
  `Dbt.node_read`, `Dbt.snapshot_read`, `Dbt.entries_read`; a disabled Dataform operation that sends nothing is no
  node, and its dependencies are handed on: `Dataform.step_disabled`,
  `Dataform.steps_handed_over`), that an unknown key and a used feature without
  formal meaning — also inside the objects of a node — are reported and make the node
  unsupported (`classify_unknown`, `classify_feature`, `classifyAt_unknown`,
  `unsupported_node_rejected`), that a missing incremental query is never filled in
  (`incomplete_incremental_rejected`, `Dbt.incremental_without_result_missing`), that
  a plain table compiled at run time and a dbt table in Python are carried without SQL, with their program, and with every declaration
  the rules do not accept (`Dataform.jit_table_read`, `Dbt.program_table_read`), that every other table compiled at run time stays an
  unsupported node and a model whose
  full-refresh query was not given is not read as an incremental node, all without
  invented SQL (`Dataform.jit_unsupported`, `Dbt.incremental_without_refresh_missing`),
  that a target whose closure contains a node lacking a required compile result ends with
  exit code 3 (`missing_result_unusable`), that
  an unusable reading ends with exit code 3 (`malformed_unusable`), and that an accepted
  extraction has no cycle among its declared dependencies (`normalize_acyclic`). **Not
  established by Lean:**
  - that the artifact says what the framework runs, and that it is the unmodified output
    of the official CLI for the project that is run. This includes that the run uses the
    compilation that was read: `dataform run` compiles again, and a run with `--vars`,
    `--schema-suffix` or the like executes another compile result than the one given
    (`projectConfig.vars` is classified as without effect for the compile result that is
    read, not for such a run); a dbt run with other variables, target or flags likewise;
  - the transport of the files into the JSON value: reading the files, strict JSON
    parsing and the rejection of repeated object keys (Rust shell — the reading rules of
    the specification do not detect a repeated key; they would read the first value), the
    SHA-256 of the files, the conversion of the parsed document into `Adapter.Json` and
    the rendering of the answer (the executable `flowtract-read`). **The order of the
    members of an object is carried as the file wrote it**: the shell hands every JSON
    value over in an order-keeping form (hand-over format `flowtract-read-input/2`: an
    object as the list of its members), because the JSON parser of the reader does not
    keep that order; that the shell writes this form faithfully and the reader turns it
    back faithfully is part of this boundary (checked for the declared columns of the
    fixtures by `scripts/check_read.py`, which is not a proof). The reading rules read
    lists that an artifact writes as objects in that order — the nodes, and the declared
    columns of a dbt model, which are the documentation the project wrote in its YAML, in
    the order of the YAML: they are **not compared with the warehouse** and not with the
    output of the SQL, a column the YAML does not describe does not appear, and the order
    is not the order of the columns of the real table. The comparison of two values
    (`Json.same`) does not depend on the order of the members of an object, but it does
    depend on the spelling of a number (a number is the text the conversion prints) and
    on objects having no repeated key. A repeated key is rejected at two places, both
    outside the specification: by the parser of the shell (unusable input, exit code 3)
    and again by the conversion of the reader, which also refuses any member beside the
    one the order-keeping form has (a failure of the hand-over, i.e. of the tool: exit
    code 5), so that the reading rules do not depend on the shell alone. A number whose
    exponent has more than four digits is refused by the parser of the shell as unusable
    input: the reader cannot represent it, and a file with such a number is a problem of
    the input, not of the tool. Because the comparison of values ignores the order of
    members, the order is compared separately where the reading takes an order from an
    object: two dbt compile results must list the declared columns of every node in the
    same order (`Dbt.orderProblems`; otherwise unusable input); the order of the entries of
    a section is taken from the creation result alone. The answer is the format `flowtract-read-output/3`. A value that
    differs from a default is reported as a feature that is used (the rejecting side);
  - **what else writes a table** (owner decision 2026-12-13, seventh directive). The
    closure of a target follows the declared dependencies of the tables' own definitions.
    An operation of Dataform that belongs to the closure is part of the model: its statements are translated, every table
    it creates is looked at (`Translate.operationStep`, `Translate.step_operations`), its own table is one that keeps its content if it
    makes it with CREATE TABLE IF NOT EXISTS (`Translate.keptStep`), and a target is refused when one of the
    statements cannot be read or the order of its readers is not declared. What is not checked of it is a stated
    premise (`Translate.operationPremise`; `Translate.keptNote`).
    Statements of actions that are not dependencies of a table — another Dataform operation, a
    dbt hook or operation, statements another node runs before or after its query —
    another project, or a manual change can write that table. **That nothing outside the
    closure interferes with the tables of the closure is a stated outside premise**
    (`Adapter.outsidePremises`, `OutsidePremise.noInterference` in the verification
    report); a target is never refused for the mere presence of such actions. What can be
    detected stays listed as information: for a named target every node outside the
    closure that is not a supported node, the SQL the supported ones run beside their
    query, and the SQL of the operations (`Adapter.outsideUnanalysed`, `outsideUnanalysed_complete`; `Report.outsideWriters`). That list says what was not
    analysed, not what writes, and it is not complete as a list of writers: statements
    executed by `run_query` / `statement` calls of a macro while a model is rendered or
    run, and `dbt run-operation`, are in **no** list of nodes of the artifact. The statements around a view that write a table are a node of their own, which the model runs before the
    view (`Adapter.RawNode.apart`): that a statement which does not name the view has the same effect before and after the view is made is trusted. For a table that a node writes beside its own, the SQL of every
    other entry, the constant texts of its EXECUTE IMMEDIATE included, is searched for its name (`Writer.writes`). An entry that can run what its SQL does not show is named instead (`Writer.unclear`): one compiled at run
    time, one with an unknown key, a model whose own code says `run_query`, `statement` or `adapter.`; the macros themselves are not read. Trusted there: that the words
    listed in `readingWords`, a sign that ends no hint, and another name before it show that a table is only read (or its rows left as they are, for GRANT and for CREATE TABLE IF NOT EXISTS without a query), that a statement is split into words as
    BigQuery does, and what `mayChangeAll` says of statements about a whole dataset. An entry whose SQL can make, change or drop a function, a procedure or a model that a node of the closure uses, itself or through a view it reads or the body of a function it calls, is
    refused, unless the declared dependencies put it before the node or, where it is the node itself, a statement of the same run without a condition makes the object before every statement whose answer uses it (`Translate.step_made_first`; nothing that the answer of the analyzer names is left out, `GoogleSql.Tree.needed_all`; trusted: what the answer does not name, BigQuery does not resolve either, such as a function in a named window that nothing uses, observed on 2026-12-28, research/googlesql-full/bigquery-d20); an entry before the node, a hook before all models included, has to make the object in every kind of its run, a dbt hook by the text in the compile result of each kind (`Translate.step_hooks`; one warning names the hooks when a compile result was not given, `Translate.step_hooks_named`) (`Translate.step_makers`, `Adapter.Provides`, `Adapter.Settled`: the statements in the order of `RawNode.runs`, split at `;`; trusted there: the words that open and close a block, `Adapter.opens`; the entries and nodes searched: `Adapter.makers_cover`); a table of the closure or an input that such an entry writes is listed
    as a warning. An entry that can do what its SQL does not show (`Writer.unclear`: a statement built at run time, the call of a procedure, a program) is not refused: a warning names it for every node that does not depend on it, with the
    objects and tables of the node, and that it touches none of them is confirmed outside. An entry that runs before the node and is not verified with it (a hook before all models, an entry reached through an assertion only) and can make such an object is named in the same way (`Translate.step_told`). Trusted there: the word before the name of a new object (`Adapter.Made.word`: MODEL, FUNCTION, PROCEDURE), and that
    `ALTER … RENAME TO` is seen as unclear only; how a name is read (`pathAt`) and when two names can be one (`Made.named`); that the words in `Adapter.onlyUsed` before MODEL, FUNCTION or PROCEDURE show that the object is only used; the names of
    `Adapter.builtInRoutines`, which BigQuery resolves to its own functions; and that a dependency through an action that is itself disabled still puts the two ends in order. A table or view made by the project under the name of a model that a node of the closure uses, and a model made by the project under the name of a table or view
    of the closure, are refused (`Translate.step_kinds_apart`): BigQuery kept no table beside a model of one name in one dataset (observed on 2026-12-28 with CREATE TABLE, CREATE OR REPLACE TABLE, CREATE MODEL and CREATE OR REPLACE MODEL, each run once; a view was not
    tried, so for views the refusal is a precaution). Seen are the nodes and what CREATE statements name, not LOAD DATA, a change of a name or a program. The SQL that is
    part of the processing of a node **of the closure itself** (statements before or after
    its query, its hooks, its header) is delivered with the node, word for word and in its
    order (`Dataform.sends_written`, `Dbt.sends_written`); in a dbt hook `this`, `ref` and `source` are replaced by
    names of tables (`hookText_rendered`, `Dbt.hook_names_dependency`), `target` and `model` by what the entries of the artifact show, and `invocation_id` by a variable with
    any value of the form of a UUID; the values read for `target` are a stated premise (`Dbt.hookWarnings`). That dbt renders these forms so — the name in
    `relation_name`, a comment to nothing, every other character as written, apart from white space at both ends —, that it
    takes only a macro or package of the project before its own words, and that a disabled Dataform operation sends
    nothing while its dependents wait for what it depends on, was read in the sources of the examined versions and
    is trusted. The SQL is translated with the query as one
    script. Around a logical view only statements that change neither rows nor columns (rights, descriptions) are passed over,
    and that they succeed is a stated premise (`Translate.step_view_statements`). Every other statement around a view, and every
    statement the conversion does not support, makes the target unsupported; none is set aside silently. The
    `on-run-start` / `on-run-end` hooks of dbt are processing outside the closure, and
    that they do not interfere is an outside confirmation (owner decision 2026-12-13,
    eighth directive). A real
    dbt artifact with `on-run-start` / `on-run-end` hooks was examined (the version of
    `Flowtract.Studied`, on Windows): the hooks are nodes of resource type `operation`, and their `compiled_path`
    is written with a `.` segment, which the comparison with the compiled files
    normalises (`Dbt.normalPath`: separators and `.` segments only; `..` is never
    resolved). The form of that path on Linux or macOS was not examined;
  - **dbt snapshots** (implementer's work, not approved): the statements of the creation and of the update
    (`SnapshotUpdate.creation`, `SnapshotUpdate.jobs`) were written from the macros of dbt-core and dbt-bigquery
    (`Flowtract.Studied`). Those of the strategy `check` with all columns, one key, `dbt_valid_to_current` and `hard_deletes: invalidate`
    were also compared with the statements of one run; those of the strategy `timestamp`, of a list of keys and of
    `hard_deletes: new_record` were read in the macros only. That the existing table has the columns of the creation, the place of the
    snapshot in the order of a run, and that no macro replaces the standard ones are listed as warnings (`Dbt.snapshotFacts`). Whether
    two NULLs are equal in the comparisons is a project flag that is not recorded: both are permitted runs. The identifier
    of a record is the MD5 as RFC 1321 defines it. That no two texts collide is false and never assumed: an author who needs that the
    identifiers of the records of a table differ states it as an assumption about that table (`Hash.NoCollision`);
  - **dbt macros that replace the built-in ones** (owner decision 2026-12-13, seventh
    directive). The compiled code is the SELECT only; the statements that create and
    update a table come from the materialization and strategy macros, and the mapping of
    the update assumes those of the packages `dbt` and `dbt_bigquery`. **That the update
    processing is the standard one is an outside confirmation** (`Adapter.outsidePremises`,
    `OutsidePremise.standardUpdate`). The reading does not refuse a manifest for a macro:
    a macro of another package whose name without a leading `default__` / `bigquery__` is
    the name (without such a prefix) of a built-in macro, or whose name starts with
    `materialization_` (except `generate_schema_name`, `generate_alias_name`,
    `generate_database_name`), is reported as a warning with its identifier
    (`Dbt.macroWarnings`, `Dbt.macro_replacement_warned`). Refused are only an update
    method, strategy or materialization that is declared and not supported
    (`mapped_other_rejected`, `unsupported_node_rejected`) and what the reading can
    determine to disagree with the standard update model. Macro bodies are not read: a
    warning does not say that the statements are changed, and the absence of a warning
    does not say that they are not (a macro reached through `dispatch`, a macro called
    from a model body, a changed built-in package). The project's `dispatch`
    configuration is not recorded in the manifest; the built-in macros of the manifest
    are not compared with the released packages (checked is only that every macro entry
    is keyed `macro.<package_name>.<name>` and that the built-in macros the mapping rests
    on are present, `Dbt.macroProblems`; otherwise the input is unusable); differences
    between versions of dbt-bigquery are not visible;
  - **arguments of the dbt invocation.** Of `args` in `run_results.json` the reading
    examines `which`, `empty`, `full_refresh`, `defer`, `favor_state`, `introspect`,
    `sample`, `select`, `exclude`, `selector` (`Dbt.runProblems`, `Dbt.argTable`) and
    compares `vars`, `target` and `profile` between the compile results (`target` and
    `profile` are recorded only when given on the command line; absent keys are accepted,
    which is a judgement for versions other than the examined one); from
    `latest_version_pointer_enabled_by_default` of the creation result it only makes a warning
    (`Dbt.pointerWarnings`). Every other argument is not examined; the table is the implementer's judgement from the documented meaning of the
    flags, not tried against a real dbt;
  - **full refresh in dbt** (owner decision 2026-12-13, seventh directive). dbt renders a
    model again under the full-refresh flag, so there are three renderings: first creation
    (no flag, table absent), incremental run (no flag, table present), explicit full
    refresh (flag). The query of the explicit full refresh is read from a third compile
    result (`--compiled-full-refresh`), which is required for every incremental model
    whose full refresh is allowed (`Dbt.nodeKind`,
    `Dbt.incremental_without_refresh_missing`) and is a component of its own of the
    node (`Adapter.RawIncremental.refresh`, `GoogleSql.Core.Update.refresh`). **Checked:** that the third
    result records the flag and the other two do not (`args.full_refresh`,
    `Dbt.wrong_role_unusable`), that the results are different invocations and agree in
    everything but times and what a rendering determines, and — when the third result is
    given — that no table or view changes its code under the flag and that a model
    declared never to be rebuilt has, under the flag, its creation or its incremental
    code (`Dbt.flagDependence`). **Exactly what the comparison of two results leaves
    out** (`Dbt.withoutRendering`, `Dbt.comparable`): `created_at` of every entry; for the
    entries of `nodes` and `functions` what a rendering determines — `compiled_code`,
    `extra_ctes`, `config.sql_header` and `depends_on.macros` (the list of the
    macros a rendering actually called; no reading rule uses it) — and the paths that name the
    place of the compile, `compiled_path` and `root_path`; for models of a supported kind also
    `config` with its copies `unrendered_config`, `tags` and `meta`; the content of the sections
    `disabled`, `parent_map`, `child_map` and `group_map` (`Dbt.derivedSections`); the order
    of the entries; and the order of the dependencies, the `source` calls and the `ref` calls listed for a node (`Dbt.withoutListOrder`). The compiled code and the header are compared for each model instead:
    a table or view that has another one in any given result is outside the supported range
    (`Dbt.flagDependence`), and so is a model of a supported kind with another value of a setting
    that is not classified as without effect (`Dbt.changedSettings`). A difference between the results in the code of any other entry (a
    test, a hook) is not reported; such entries are never supported nodes. A seed has no code.
    **The flag reaches every model.** dbt passes `flags.FULL_REFRESH` to the body of
    every model, not only of incremental ones, and the formal model has one query for a
    table or view and no full-refresh run for a model declared never to be rebuilt. So
    "the SQL does not depend on the full-refresh request of a run" is an outside premise
    (`Adapter.outsidePremises`), with per-node warnings (`Dbt.flagWarnings`): **without a
    third result nothing is compared**, and every table (also one that a
    program makes), every view, every snapshot, every function and every model
    declared never to be rebuilt gets the warning `flag_dependence_not_checked`; **with a
    third result** tables and views are compared (a difference makes the node
    unsupported), and a model declared never to be rebuilt keeps a warning
    (`flag_dependence_one_rendering`): the third result is one rendering under the flag,
    the state of the warehouse in which it was compiled is not recorded, and for such a
    model the rendering under the flag depends on that state, so agreement with one of
    the two codes does not show that the other state agrees. That a third result is not
    required for a target whose closure has only tables and views is the implementer's
    judgement, not approved (the alternative: require it for every dbt target). **Not
    detectable, not checked:** the state of the warehouse
    in which a result was compiled; that `dbt compile --full-refresh` renders what
    `dbt run --full-refresh` sends (observed in a finite number of real runs of the
    examined versions, not proved); a full-refresh request read through a project macro,
    `invocation_args_dict` or a setting of `dbt_project.yml` (not examined). **Three compile results never cover
    arbitrary Jinja branches**: a branch on a variable, the target, the time or the
    result of a query during rendering is read only as it was compiled. A run that
    overrides the declaration of a model is outside the model. A model with `full_refresh: true`
    (always rebuilt; the incremental query never runs) is read as a table if its strategy is
    none, `merge` or `insert_overwrite` (`Dbt.alwaysRebuilt`), and is outside the supported
    range with another strategy — the implementer's judgement, not approved. For Dataform the compile result does not
    depend on the run flag, and a full refresh runs the creation query;
  - what the tools send: that they send the texts of `RawNode.runs` and
    `UpdateStatement.jobs`, in this order and in these jobs, and that the statements by which they compare the
    columns (a schema change policy, a contract) contain nothing of the author but the query and the `sql_header`. A header that
    dbt sends once more, with these statements or with the view for the latest version of a model, and a query that cannot be sent
    without its script are refused where they could change a table or fail (`Dbt.repeatProblems`). That the query of the creation and the query of an update have the same columns,
    as the tool compares them, is checked (`Translate.Script.keepsColumns`); that the table that is really
    there has them is confirmed outside. dbt writes the update with the columns it reads after the pre-hooks, and that these are the columns
    used here is checked (`Translate.Script.readsSame`); that it reads them at this point, and Dataform before it sends anything, is taken
    from the source code of the examined versions. That a copy job of `copy_partitions` takes the columns of its source is taken from the
    documents, and so is that it replaces the partition it names; that it leaves the other partitions unchanged is written nowhere and is trusted (`Adapter.copyJob`). That each job
    replaces its partition as a whole, in one atomic update when it ends, is documented for copy jobs. That dbt starts
    a node only after all jobs of the nodes it reads have ended is trusted, and so no node meets a table that `copy_partitions` updates while only some of its partitions are replaced. That no copy job of a run that
    stopped is still running when the next run starts is confirmed outside. That the source has the columns of the target is checked (`Translate.Script.copiesAlike`). With such a policy Dataform sends the update through `EXECUTE IMMEDIATE`, which
    sees no variable of the script but the one it is given; an update that reads another one is refused
    (`Translate.Script.leaks`), and that nothing else differs there is taken from the documents. The texts were compared with a finite number of runs of the examined
    versions (`Flowtract.Adapter.Script`);
  - tables that lose rows by age: that a partition expiration removes rows of the table and changes
    nothing else, that a statement that changes rows still finds in its target every row that a query
    inside it reads from the same table, and
    that every other scan of such a table delivers the rows of the state the last run left, but for rows whose partition can have reached
    the declared age 24 hours after the statement began (`Tree.Aging.stays`; any rows where partition or age are not known). That these scans cover every run of a
    statement is proved (`Tree.Stmt.losses_ev`, `Tree.Dml.losses_ev`), and of the whole list of statements that a node with a script or an operation sends, as they were read, that every run
    in which such rows go, wherever Flowtract writes a loss, is among what the delivered trees permit (`Translate.step_meanwhile`): in every scan by itself, before the first statement and after every
    statement, from every such table that is there. Which rows can go is stated by the declarations and settings alone (`Translate.Goes`), and proved is that every such row is one these runs let go (`Translate.Given.goes`, `Translate.goes_target`,
    `Translate.Script.age_found`, `Translate.operationAge_found`); shared by both sides, and so trusted, are the calendar, the 24 hours and where one written statement ends (`Tree.Command.isBeside`). The same is proved of a node of one query and of a logical view (`Translate.Origin.view_permitted`); of a materialized view, and of a view sent with other statements, only for the statement by itself. That the target of a statement that
    changes rows loses none while the statement runs is an inference, no page says it, and it is listed for confirmation (`Adapter.expirationAsks`): if it is not so, a MERGE could insert where a match would have updated, and no proof covers that run; that the partition column holds a date or a time is asked of the run, except of an input whose content is as declared; that no row goes before the declared time has
    passed since the start of its partition in UTC is taken from the documents. They do not agree on more: the page on managing partitioned tables counts "from the partition
    boundary in UTC", and its example is a day whose rows go after the day is over, while the flags of the command line tool add the time to "the partition's date". The model
    takes the earlier moment, and never says that a row is gone. An expiration that is declared for a table stays with it where an operation makes the table anew
    (`Translate.step_ages`), because the documents do not say whether the new table takes the default of its dataset. That an input table without the member `expires` has no such
    setting is an outside confirmation;
  - the tables of keys: that every setting is in the right class with a true reason
    (`Field.setting`, `Field.why`), that a key classified as "no effect" does not change what a
    node does, that the fact named for a setting is all that has to be confirmed, and that the
    listed default values mean "not used". A key a project invented in the `config` or in a column entry
    of a dbt model is accepted for the versions 1 of dbt with a warning that names it
    (`Dbt.custom_key_warned`): the examined versions (`Flowtract.Studied`) do not read it there (other versions 1 were not examined), and the warning
    says so where dbt 2 defines the name (`Dbt.laterKeys`). That the installed dbt, its adapter and the macros that run do not
    read it, and that it does not decide whether, when, from what or as what the table is built, is an outside confirmation. For another
    line of versions an unknown key is refused, because the artifacts do not tell a key of the project from a setting nobody examined; a name that dbt 2 defines says nothing there without a value. An ephemeral model is the exception: it sends no statement of its own,
    and a key nobody knows is accepted for it with every version and a warning (`Dbt.ephemeralTable`); that it sends none was examined for dbt 1; for dbt 2 it is an argument, also for its hooks,
    its header and the known settings. The tables are the implementer's
    judgement from the artifacts of the versions of Dataform core, dbt-core and dbt-bigquery
    that `Flowtract.Studied` names; some keys that were not in those artifacts are classified from their
    documented meaning (Dataform `tags`, `projectConfig.vars`; dbt top-level `disabled`),
    with the reason in the table. The value of a key classified as "no effect" is not
    looked into. **Versions** (owner decision 2026-12-13, seventh directive): no artifact
    is refused for a version number alone. An artifact whose structure the rules can
    interpret — every key classified; for dbt also manifest schema v12 and run-results
    v6 — is read, and a tool version other than the examined one is reported as
    "compatibility assumed, not confirmed" (`versionConfirmed`, the warning
    `version_not_confirmed`, a note); the version is kept as provenance. That an
    unexamined version writes the same keys with the same meaning and runs the same
    statements is not established: it is an outside confirmation. An artifact that names no
    tool version at all — the key missing, or a text without any ASCII digit, which
    includes the empty text and texts of white space of any kind (`Adapter.namesVersion`)
    — is unusable input: the version is the provenance of the artifact. The form of a
    version number is not checked beyond that. That a Dataform
    document of a core version outside 3.2.x is treated the same way is the implementer's
    judgement, not approved;
  - a disabled Dataform table (or incremental table) is an external input, not a node: a run sends nothing for it, and its
    readers read the rows that are there. That the object is a table with the declared schema, and that its rows satisfy what is assumed of them
    whenever a statement reads them, are outside confirmations, listed for each one (`Dataform.resting_read`, `Translate.step_input_warned`); its query is not used. Where an
    operation of the closure makes the table, it is no input and is what the operation leaves. That the tool
    sends nothing for a disabled action was read in the source of the Dataform command line (`Flowtract.Studied`); the managed service was not examined;
  - a dbt seed is an external input, not a node: dbt loads its rows from a CSV file, and Flowtract reads neither the
    file nor the table. That the table holds the rows of the file, when it was loaded, and the types dbt inferred are
    outside confirmations, listed for every seed (`Dbt.seedPremise`, `Dbt.seed_read`, `Translate.step_input_warned`).
    A seed that is read only through a wildcard table its name matches is listed as well (`Translate.step_covered_input_warned`).
    Checked is only that the declared schema does not contradict the artifact (`Translate.step_seed_declared`). That dbt
    loads every column as NULLABLE (a file without rows is not loaded: the table is created empty) and what each setting of a seed does (`Dbt.seedConfigFields`) were read in the
    source of dbt-core and dbt-bigquery (`Flowtract.Studied`);
  - for dbt: which compile result was compiled in the creation state and which in the
    incremental state is the caller's statement; the artifacts do not record the state of
    the warehouse. Two results given the wrong way round, or a second one that was
    compiled separately but not in the incremental state, cannot be told apart from the
    right ones. Checked is only that the results are different invocations, that the
    recorded full-refresh flag fits the role (`Dbt.wrong_role_unusable`) and that they
    agree in everything but the times, the invocation and what a rendering determines
    (`Dbt.pairProblems`). For a named target the report lists the incremental models of
    the closure whose creation and incremental code are the same
    (`TargetReport.sameBranches`) and the message says so; the exit code stays 0: the
    same code in both is allowed (owner decision 2026-12-13, seventh directive), it is
    legitimate for a model without an `is_incremental()` branch. Environment variables,
    the profile, results of macros that query the warehouse while compiling, and the
    version and behaviour flags of dbt-bigquery are not in the artifacts;
  - the mapping from the declared update to the statement the tool sends
    (`Adapter.dataformStatement`, `Adapter.dbtStatement`): it was written from the source of the
    Dataform CLI and the macros of dbt-bigquery. For the examined versions
    (`Flowtract.Studied`) the generated statements and the
    resulting tables were compared with real runs on a BigQuery development project and
    agreed with the rule; that is a finite comparison of the cases that were run, not a
    proof, and other versions were not compared. Not observed: failures inside
    multi-statement scripts, managed services. The statement names the columns as the tool writes them, and the
    analyzer resolves these names against the table; a name that denotes no column of it is refused. A run that overrides the declaration (Dataform `--override-protected`;
    `--full-refresh` on a `protected` table still runs the incremental statement) is
    outside the model;
  - what the Dataform CLI 3.2.1 sends (`Whole.Cli`, docs/sent-dataform.md) is a reading of its source. Where the dataset of
    the target was missing when the run began, the tool sends the first job that writes there as `create schema if not exists ...; begin ... end;`, and, where that job fails,
    the next one that waited for it in the same way; Flowtract writes no such block. Trusted is that BigQuery takes this text to mean the statement that makes the dataset and then the script in a block, and
    that making a dataset changes no table; what such a job does is `Whole.wrapped_ends` and `Whole.wrapped_can`;
  - the words of the Dataform CLI and those that Flowtract writes in their place (`Whole.Cli.spellings`; the theorems `creation_agrees` and `update_agrees` say that nothing else differs).
    Trusted is that BigQuery reads both alike, where the texts of the author beside them are closed. The 15 pairs, the tool first, a line break written as \n and a tab as \t:
    "OPTIONS(" and "options ("; ")as " and ") as "; "=" and " = " between an option and its value; "," and ", " between options; ", " and "," between columns, where the tool compares them first; "\t\ninsert into " and "insert into ";
    "\nmerge " and "merge "; blanks and line breaks between two words of a statement: "\n\n" and "\n", " \n\n" and "\n", " \n " and "\n ", "\n   " and "\n ", "\n  \n" and "\n",
    " \n   " and "\n ", " \n  \n" and "\n"; the comment "-- Cleanup staging table\n" before the last "DROP TABLE IF EXISTS " and nothing in its place;
  - the update of the Dataform CLI with `onSchemaChange` other than IGNORE (`Whole.Cli.comparing`, `compared_agrees`). Trusted is that `INFORMATION_SCHEMA.COLUMNS` lists the columns of a table; that `EXECUTE IMMEDIATE` runs the text it computes,
    with a parameter as good as the variable whose value it carries; and that a carriage return in a condition of the author, which becomes a line feed in such a text, changes nothing;
  - the batches of a dbt `microbatch` model (`Adapter.batchCode`, `Adapter.windowDeclarations`): the filter that dbt puts around
    a table with `event_time`, and which batches run, are in no artifact. The filter was written from the source of dbt-core. Verified is
    one batch, for every time span between two neighbouring boundaries of the declared size in UTC (`Translate.step_spans`); that dbt computes the spans in this way was read
    in the source of dbt-core and dbt-bigquery and is trusted; that dbt adds this filter and nothing else, that every batch succeeds, and
    that parallel batches act as if one after another is confirmed outside (`Dbt.batchPremise`);
  - declared dependencies: they are what the artifact lists. dbt computes them with the
    creation branch (they can miss a `source()` used only in the incremental branch and
    never contain the model's own table). The declared sources that the code of an incremental model names are added
    (`Dbt.namedSources`), which is a search in the text; the
    references of the SQL are checked against them when the SQL is analysed;
  - the digest of a node: SHA-256 of `RawNode.identityText`, which has the name of the node and
    `Definition.canonical`. That the text determines the name and the definition, and the hash, are not
    established by Lean.
* Enforcement of effects (`Flowtract.Effects`): that a path is inside a directory, that
  two directory names denote different places, that a file is created rather than
  replaced — operating system. The permission is about what Flowtract itself does.
* Enforcement of resource limits (`Flowtract.Cli.Limits`): that a run is in fact stopped
  when its time or memory limit is exceeded, that the stop is safe, and that no file is
  left half-written — operating system and process control. The specification fixes only
  that the limits are finite and positive, that every operation running a program accepts
  them, and that an interrupted run ends without a report and never as a success.
* Classification of an outcome by the shell: that a failure of Flowtract's own processing
  (a checker that crashes, an I/O error) or an interruption is reported as such
  (`Cli.Outcome.failed`, `interrupted`) and never as the result of a proposition or as
  evidence, and that the report handed over is the one the Lean definitions computed.
  The formal model cannot express a failing checker (`Checkers.kernel` answers `Bool`);
  what a piece of evidence declares about its author's own search (`Artifact.toolFailure`
  and the like) is a different thing and only leaves the proposition not proved.
* Lean code supplied by the user (specification, proofs): Lean elaborates and runs it,
  and Flowtract does not claim to restrict its side effects. No isolation mechanism of the
  operating system is a condition for running Flowtract; preparing an isolated environment
  for code that is not trusted is the responsibility of the user or of their organization.
  Isolation of the environment and logical soundness of proofs are different matters:
  validity is decided by kernel check and audit, in every environment, and those checks
  are not weakened.
* The audit of axioms (`Checkers.audit`): a proof may depend on Lean's three standard
  axioms `propext`, `Classical.choice` and `Quot.sound` and on nothing else (no axiom
  that stands for an omitted proof, no axiom of the project or of the user, no axiom that
  trusts the result of compiled code). The list is not part of the formal model, where the audit is a
  checker whose answer is received; for Flowtract's own specification it is the list of
  `formal/scripts/Audit.lean`. How a proof is found is not restricted: only the final
  proof is checked.
* The catalog page (HTML). Its state, what every event does, and every element, text, attribute
  and link of its pages are definitions of this specification (`Flowtract.Viewer`), compiled to
  WebAssembly and run as they are; the statements of REQ-51 are about these definitions. Untrusted
  data can only become the text of an element or the value of an attribute: the elements and the
  names of attributes are closed types, and a link always leads into the page
  (`Viewer.no_active_element`, `Viewer.links_inside`). Trusted, not proved:
  - the Lean compiler, the C compiler and libraries that make the module, and the engine of the
    browser that runs it; that the module in the repository is the one built from these sources
    is a comparison of SHA-256 values (`scripts/check_viewer_module.py`), and the build is reproducible
    only as far as it was repeated;
  - the short program of the page (`crates/flowtract-core/assets/shell.js`): it sends events with the
    way to their element, applies the changes the module answers with (element by name, text as text
    node, attribute by name), and carries out what the module asks of the browser (position, focus,
    history, storage, expanding a part). It makes no decision about what is shown;
  - the browser: events, layout and styles, Base64, decompression, the enforcement of the
    content-security policy;
  - the Rust code that assembles the file (`crates/flowtract-core/src/site.rs`): the catalog data —
    untrusted — is embedded as gzip-compressed, Base64 encoded text in script elements of a type the
    browser does not execute; the policy allows the one script and the one style the page carries, by
    their hashes, the compilation of WebAssembly (the source expression made for it, which allows no evaluation of
    text as script), and no other source.
  The checks of `scripts/check_catalog.py` and `scripts/check_viewer.py` are finite: the first reads
  the file (policy, hashes, elements, embedded data, words such as `innerHTML`, `eval`, network
  functions and absolute addresses in the program, the name of the MathML namespace excepted), the
  second operates the page in a browser.
* External AI (`Flowtract.Assist`): that an AI follows the rules of a work package is
  not established; its products are checked like any other input.
* Catalog (`Flowtract.Catalog`, `Flowtract.Extract`). The display model is computed by
  the Lean definitions of this specification, run as they are; there is no second
  implementation. Not established by proof:
  - the extractor: that a `Decl` is what the Lean environment contains. Checked at every
    run, per declaration, by rebuilding the Lean expression from the `Tm` and comparing
    it with the original; documentation comment, source position and module are read
    from the environment as Lean recorded them;
  - that a declaration shown by its name says only what its form (`Catalog.Form`) says of the definition it is
    read off from, and that the source text of that definition says the rest: the extractor recognises the form by the kind
    or the body of the declaration or by the name Lean gives to what it makes. A declaration with a place or a comment of its
    own is never one, but a macro that makes several definitions at one place could give one of them such a name;
  - that what Lean set apart without a place in the source (`Decl.compiled`) belongs to the definitions whose bodies refer
    to it;
  - that the pages link to a declaration by name only where it is a starting point (`Catalog.Extraction.starts`) or is
    referred to by what they show;
  - that the compiled environment (`.olean`) belongs to the source text shown, in the project and in the packages it
    requires: the build tool's record of the source it compiled is compared with the file; if that
    cannot be confirmed the source is reported as unconfirmed;
  - the body of a declaration without a source text, written by Lean's pretty printer (proofs as `⋯`): an aid beside the
    complete form;
  - the Lean compiler and runtime that execute the definitions;
  - the serialization of the display model and its reading by the page (`Viewer.Bytes`: a Lean
    definition, not proved against the grammar of JSON; what the page's program writes as an answer
    is proved to be JSON that reads back, `Viewer.EncodeSound`);
  - that the page shows every part of the model. Proved is only what the statements listed under the
    conditions of REQ-51, REQ-03, REQ-11 and REQ-53 about the screen say, which is less than the text of
    these conditions (the limits of each say what is left); the rest is compared with the data by
    `scripts/check_viewer.py`, as finite runs. In sight means there: not inside a closed block and not marked hidden;
    what style sheets do is not part of it;
  - what the browser and the short program beside the module do: applying a change to the page, moving
    to a place and giving it the focus, the window's title, keeping and returning what was open, and the
    message that replaces the whole page when a computation or the application of a change fails (that
    condition of REQ-51 has no proposition). `scripts/check_viewer.py` looks at them in one browser;
  - the concise notation of a statement: written by Lean's own pretty printer with the
    notation of the Lean distribution (no code of the project is run for it, so a
    notation the project defines is shown as a plain application). It is an aid to
    reading and is not checked by reading it back; the complete form
    (`DeclView.typeForm`, `DeclView.valueForm`) and the source text are shown with it and are what is
    authoritative;
  - the text difference of two source texts (which lines and which characters differ):
    computed by the Rust code that assembles the page, as an aid; both texts are shown in full;
  - a path of references shown for an indirect effect: found by a search outside the
    specification and shown only if it passes `Catalog.isChain`;
  - the outline of purposes and the filing under verification targets
    (`Catalog.Purpose`, `Catalog.TargetInfo`): what the author wrote, checked for
    structural problems only (`Catalog.outline_wellformed`). That a purpose is achieved
    or that its requirements are complete is not established by anything here;
  - the views of a declaration (condition structure, table, data structure): derived by
    the generator from the checked declaration, never from names or comments. The
    condition structure follows `Catalog.ofTm`, from which the term is recovered
    (`toTm_ofTm`); the outline of the tree that is shown is compared with the outline
    of that structure at every run, and the texts of its leaves are Lean's notation.
    For a table, the completeness of the enumerated inputs and every row are checked by
    the Lean kernel at the run (a proof term for `∀ x, List.Mem x inputs`; definitional
    equality of the function applied to the input and the value shown); the folded
    table is shown only if it passes `Table.agrees` (`Table.agrees_iff`). Not
    established by proof: the generator's construction of these checks, that the cells
    printed for an input and a value read as that input and value, and the drawing;
  - the mathematical notation of a proposition (generator, `Generator/Math.lean`): a
    fixed list of rules turns the term into a display model; a rule is chosen by head
    constant, types and instances, and what no rule covers stays in Lean's notation. At
    every run the model is read back into a term by the meaning of its rules and
    compared with the original term; a formula is shown only if they are equal. Not
    established: the arguments a rule does not show are carried, not reconstructed; the
    wording of the symbol reference (written by people, one fixed entry per rule) and
    whether it explains the rule well; the text of leaves (Lean's pretty printer); the
    drawing in the browser (MathML, parentheses, line breaks);
  - the comparison of conclusions under different variables (`Catalog.conclusionChange`):
    variables are matched by name; where that cannot be done, "not compared" is shown.
    A structural difference is never a statement about meaning;
  - content identities: that a digest names one content (collision resistance of the
    hash), and that a toolchain version names one library content;
  that a specification
  digest and an implementation identity name one content each (a report is related to
  an artifact by these identities).
* Work packages (`Flowtract.Assist`): that the Lean text, the lowered SQL and the goal
  text rendered for a digest or a goal are the content it stands for.
* Outside Flowtract altogether: whether a requirement is the right one, whether its
  formalization is faithful, who reviewed or approved it, who may change it, and what an
  organization accepts. Flowtract has no approval, authentication or authorization
  function; these belong to the systems and the practice of the organization.
* Compiler artifact faithfulness, GoogleSQL resolver faithfulness, digest collision
  resistance, Lean kernel and toolchain correctness, Rust→Lean
  (Aeneas) translation fidelity: recorded in docs/formal-review.md §信頼境界.
  The Lean programs of Flowtract, the verifier with its kernel among them, contain no Lean
  runtime: they run with the shared libraries of the installed Lean toolchain of the version
  they were built with, which the shell finds and whose content is not compared with
  anything (the verifier compares the source revision the library states).
## Translation of compiled SQL (`Flowtract.Translate`, phase E2)

`flowtract translate` converts the compiled SQL of a target and of its closure into the
formal model. What it rests on and does not establish:

* **The analyzer.** SQL is resolved by a WebAssembly module that the Flowtract project
  builds itself from the published GoogleSQL source, with patches of its own and a bridge
  of its own. It is not a product of the authors of GoogleSQL, and nobody but this
  project stands behind the build: never say that Google provides or guarantees it. That
  the module resolves a statement as BigQuery does — names, types, implicit coercions,
  signatures, the folding of literals — is assumed; a finite number of comparisons was
  made, which is not a proof. The module is identified by the SHA-256 of its bytes
  (`GoogleSql.Analyzer.pinned`); a different module ends every run with a failure (5).
  Four functions of BigQuery it does not know, MAX_BY, MIN_BY, CONTAINS_SUBSTR and ML.DISTANCE, are declared to it with the
  types of their pages (`Translate.ownFunctions`). The other names of types in the documentation (INTEGER and the like) are declared to it as
  names of their types (`Translate.namedTypes`); that it reads a name so wherever a type is written, and nowhere else, is assumed.
  The statement a tool writes around a query is given to it as Flowtract writes it from the settings (`RawNode.wholeText`), and the query is read out of
  the answer unchanged (`Tree.createdQuery_keeps`). For an enforced contract of dbt two options are added to that statement for the comparison of the columns
  (`Adapter.contractOptions`); that dbt compares the columns as `Tree.dbtDifferences` says was read in the source of dbt-bigquery. That BigQuery refuses no other setting than the module and the rules for new tables do was compared
  with some statements and is assumed.
* **The runtime.** The module is run by the shell in a WebAssembly runtime (name,
  version and limits pinned in `GoogleSql.Analyzer.pinnedRuntime`; the shell reports what it
  applied, `Translate.step` compares the report). That the runtime executes the module
  correctly and deterministically, that it applies the limits it reports, that every
  call starts from a fresh instance, and that the shell hands over exactly the bytes of
  each request and of each answer, is not checked from inside the specification. The
  digests of the requests and answers `step` built and received are in the answer.
* **The machine code of the analyzer (compiled when the executable is built).** The
  program does not compile the module when it starts. The build of the executable
  compiles the module to machine code with the compiler of the pinned runtime, for the
  architecture and operating system of the executable, and embeds the result; at run
  time only that embedded code is loaded (`GoogleSql.Analyzer.precompiledEmbedded`). The same
  WebAssembly module is compiled on every operating system. There is no cache of
  compiled code in the environment of the user, and the product has no function that
  takes compiled code from a file, an option, an environment variable or the network.
  - *Trusted, not proved, and not checked at run time*: that the embedded machine code
    is the correct compilation of the module — the compiler ran at build time, and its
    output is native code that the executable trusts exactly as it trusts its own code;
    that the SHA-256 reported for the module (`Translate.Bundle.moduleSha256`) is the
    one of the bytes that were compiled — the build computes it from the very bytes it
    compiles and carries it as a constant, the module itself is not in the executable,
    so the value is not recomputed at run time and the runtime has no means to check
    that compiled code belongs to a module; and the build process as a whole (the
    machine, the toolchain and the build script that ran). Before this scheme the
    compiler ran at every start, on the machine of the user: the compiler was trusted
    then too; what is new is that it runs once, in the build, and that the
    correspondence of code and module rests on the build and not on the run.
  - *Checked when the code is loaded, by the runtime*: that the code records the same
    **major** version of the runtime (the pinned runtime writes `51` for 51.0.1 into
    the code and compares that text only), the architecture and the operating system of
    the program, the fuel accounting, the WebAssembly features and the memory layout of
    the engine that runs it, and no optional CPU feature that the runtime asks the
    processor about (the loading engine is told that the processor has none). Code that
    fails one of these is not loaded, and the run ends as a failure of the tool (5).
    That the compiler and the runtime that loads the code are the same *exact* release
    is not checked at run time: it rests on the build (the two exact version
    requirements of the crate, the lock file, and the build script, which refuses
    requirements that differ).
  - *Left open by the runtime, and checked by the shell and by the build from the record
    of the compiler*: the compiler writes its settings into the code it makes. The
    runtime does not compare the setting of NaN canonicalization, and it accepts the
    AArch64 settings `sign_return_address`, `sign_return_address_all`,
    `sign_return_address_with_bkey` and `use_bti` without asking the processor. The
    build script reads the record of the code it has just compiled and fails the build
    unless NaN canonicalization is recorded as on and every setting of the architecture,
    those four included, as off; the shell reads the record of the embedded code again
    before it hands the code to the runtime and refuses it otherwise (5), and what it
    reports as `nanCanonicalization` and as CPU features is what it read there, not a
    constant of its source. The record is what the compiler says about the code; that
    it is true of the instructions is part of the trust in the compiler.
  - *Not checked at run time*: the bytes of the machine code themselves (the runtime
    does not verify compiled code when it loads it: it trusts what it is given, which
    is why only the constant of the executable is ever given to it). Their SHA-256 is
    in no answer of a translation and in no report of a verification, because it
    differs by target and those are compared between systems; the operation
    `build-record` of the executable prints it, computed from the bytes in the
    executable, with the target. No expected value per target is pinned in the
    repository: whether the compilation gives the same bytes on every build machine of
    a target is not established.
  - *No compiler in the product*: the product is built without the WebAssembly
    compiler, so an executable cannot compile a module at run time. This is a property
    of the build (no package of the workspace switches the compiler on; the tests that
    need one are a package outside the workspace), looked at on the executables that
    are checked by a search for the names of the compiler in the file — a search for
    text, not a proof — and not checked at run time.
  - *Judged by the specification*: the report of the shell that the machine code is
    made in this way, and for which architecture with which CPU features
    (`GoogleSql.Analyzer.pinnedRuntime`, `GoogleSql.Analyzer.pinnedMachines`: the base instruction set of
    x86-64 or of AArch64, no optional feature, so that the code does not depend on the
    processor of the build machine). These are statements of the shell — how it was
    built, and what it read in the record of the compiler —; `Translate.step` refuses a
    report that differs (5) and cannot see the code.
  - *Not proved*: that the answers of the analyzer do not depend on the architecture,
    on the operating system or on the settings of the compiler. Fuel and the limits are
    counted on the WebAssembly code and do not depend on the machine code; what depends
    on the architecture is the depth of nesting a stack limit allows.
* **The descriptor set.** The answers are decoded with the descriptor set produced by the
  same build (identified by its pinned SHA-256). That it describes the messages the
  module writes is a property of the build.
* **The decoder and the reader.** Proved about the definitions the product runs: `Proto.decode_faithful` (the bytes
  `Proto.decode` accepts are an encoding of the decoded message); `GoogleSql.Tree.read_written` and
  `GoogleSql.Tree.read_determines` (an accepted answer is what the rules write back from the tree they read, up to fields
  that hold their default, places in the text and the two marks of `GoogleSql.Tree.notationFields`: two answers read as the same tree
  differ in these only); `GoogleSql.Tree.read_constants` (every constant with a place is written there in one of the accepted forms; one
  without a place is a NULL without the mark of a written type, or has a type without dates and times and either no such mark or only conversions of written values in the statement whose texts have an accepted form;
  trusted: that a NULL without that mark is no result of a cast); `GoogleSql.Tree.read_names` (a call of a declared function
  names exactly the declared one); `GoogleSql.Tree.read_tables` and `GoogleSql.Tree.item_tables` (a table is written with the name the answer gives it,
  letter case included: the catalog of the analyzer ignores the case, BigQuery does not). The names and the conversions are taken from the syntax tree the same analyzer gives for the same text
  (`GoogleSql.Tree.marksOf`), of which no node is left out (`GoogleSql.Tree.nodes_all`): a field that by the descriptors can hold a name, a type or a text either has its content stated, or its node is not known, and such a node is never taken for none (`GoogleSql.Tree.content_settled`, `GoogleSql.Tree.unknown_all`). **Trusted**: that `Proto.Encodes` is the protocol-buffer encoding (examples only); that the
  descriptor set describes the messages the module writes and declares every field that can change the meaning of a
  statement; that the defaults of the reader are those of the descriptors; that the two marks do not change the meaning of a statement; that the place the analyzer states for a constant,
  a call or a table is its place in the text, in the answer and in the syntax tree alike; that `GoogleSql.Tree.settledFields` says rightly what a field holds, and that among the kinds without such a field those of `GoogleSql.Tree.literalKinds`, `conversionKinds` and `typedOnly` are all that are a value or a conversion; that a constant without
  a place was computed from a conversion the syntax tree shows (`GoogleSql.Tree.conversions`); and that a function name and signature the analyzer states denote the function of the
  core the table of the conversion gives them.
* **The order of the output columns of a call.** A contract may leave it open. The analyzer is then told one order, and a statement
  is accepted only if it reads the result of the call by the names of its columns (`GoogleSql.Tree.order_ok`). Proved, for every resolved tree and every
  permutation: if the function returns its columns in another order and every call in the tree picks the same columns by their new positions, the
  statement has the same outcomes and the same output columns (`GoogleSql.Tree.Stmt.placed_ev`). **Trusted**: that the answer of the analyzer for the other
  order is this tree, up to the order in which scans list the columns they pass on, for a statement that passes the check: no star that shows
  the columns of the call (`GoogleSql.Tree.byName`, on the words) and no struct with two of these columns (`GoogleSql.Tree.wholeRow`, on the answer; the columns of a WITH query do not count, whose order its
  SELECT list writes down). `Stmt.placed_ev` speaks of trees only: that a function returns the same rows whatever the order of its columns (`Meaning.Moved`) is its hypothesis, and no step of the product uses it.
* **The meaning of the resolved statement.** `GoogleSql.Tree.Pipeline.preserved` relates the meaning of the trees
  (`GoogleSql.Tree.Pipeline.Ev`) with the delivered model. That this meaning is the one GoogleSQL and BigQuery give to a
  resolved tree is the judgement of the people who write and review the specification, aided by finite comparisons with the
  real warehouse; it is not proved. The page each operator rests on is written at `GoogleSql.Core.Rel.grounds`, also for the reading that the array of an UNNEST and the
  arguments of a table function called for each row are read once for the row. Its errors are those of the documented evaluation and those of a subquery or an external call
  inside a conditional expression that does not need it (`GoogleSql.Tree.Expr.Ev.early`); the other errors of an early evaluation are
  in the model only.
  The expression `WITH(a AS …, …, result)` has the meaning of the expression written for it: the result with the variables put in their places, or a
  subquery that computes them in order (`GoogleSql.Tree.withBody`). Proved: the first form permits every result of computing the variables in order
  (`GoogleSql.Tree.withExpr_direct`), and so does the second wherever the conversion accepts it (`GoogleSql.Tree.withExpr_read`). How the analyzer numbers the
  columns is not trusted here: the conversion refuses a `WITH`, written as a subquery, in which a variable has no number of its own or its expression or a later one reads another column with
  that number (`GoogleSql.Tree.withCheck`). A variable that fails is a permitted failure of the whole, also where the result does not read it or reads it only in a
  branch that is not taken, and every variable has one value for all its uses (`GoogleSql.Tree.withExpr_arguments`).
* **Functions with a parameter of ANY TYPE, or with a query in the body.** The body of the first has no types before a call; for the second the replacement of a call is not proved. Flowtract gives the text of the body to the analyzer with every statement that can call it, and
  asks for the analyzer's own rewriter (`REWRITE_INLINE_SQL_FUNCTIONS`; `Translate.asked`). In the answer a call is the expression `WITH(parameter AS argument, …, body)`, with the types of that
  call. **Trusted, and not proved: that this expression means what BigQuery computes for the call**, that the rewriter changes nothing else (compared for a finite number of statements,
  with and without it), that it puts in the body it was given, that the numbers of its columns are new and used once, and that the types it takes for NULL, `[]`, literals and
  `RETURNS` are those of BigQuery. The body is resolved again at every call, with the time zone, the functions and the names that hold at that place; BigQuery was observed to do the same
  (a finite number of cases). An argument that fails is a permitted failure also where the body does not read it; BigQuery was not observed to fail there, so a counterexample that
  rests on it need not be reproducible. Checked in every answer (`Translate.expansionReasons`): no call of such a function is left, no body of a function that
  was not handed over is there, and no body reads a table (`Translate.readItem_tables`). No body reads a variable of the
  script, by the places the analyzer states. Checked before the request, on the written text: a function that stays calls no temporary one that the script made before it (BigQuery
  refuses that order; a temporary function made after it can be called, by BigQuery as well). That the text of a body is the one of a CREATE FUNCTION of the same script is proved
  (`Translate.step_called`). Where such a function has an external contract, the contract is used and the body is not read (`GoogleSql.Tree.contractedNote`); it has to state the statement that makes the function, where a statement of the closure does (`Translate.contract_defined`), and the types of the contract are the ones the statement writes (`Translate.TypesStated`). **Trusted, and not proved, is that these types, read from the words of the text (`Translate.signature?`), are the ones BigQuery reads there**; a form that is not in its list is refused. The body of a function that is known by its contract is
  not given a meaning; only the names in it are read, to refuse a function that reads a table a node of the project writes (`Translate.step_unwritten`). That no name is missed
  rests on what is said of the parser and of its descriptors under "Names of tables" and on nothing more: a node of a kind that is not known makes the body one that cannot be decided, which is refused (`GoogleSql.Tree.names_shown`). A table name of one word is no table there: BigQuery refused each of the
  four functions tried that would read one (a finite observation; research/googlesql-full/bigquery-d20). A contract about a function or a procedure that a node outside the closure makes is refused (`Translate.step_waits`); seen are the statements that stand in the artifact as text. Except: a function that a dbt hook on-run-start makes is accepted with a contract that states its statement (`Translate.step_hooked`). The analyzer is not asked about this hook: **trusted, and not proved, is that the words of its text (`Translate.startFunctions`) give the statement and miss no table or function that the body names**, and that dbt runs the hook before every model. The body in another language, a
  remote function and a function made outside the project are not looked into: that they read nothing the pipeline writes is confirmed outside (`GoogleSql.Tree.closedBodyNote`, `Translate.namedAsk`). For a function whose parameters all have types and whose body has no query none of this is used: its call is replaced by rules of this specification, and compared (`GoogleSql.Tree.item_rewritten`).
  A node whose statements name such a function says so among its premises (`GoogleSql.Tree.templateNote`).
* **Scripts.** Where a node sends more than one statement, the analyzer parses the text (`GoogleSql.Analyzer.scriptRequest`) and
  `GoogleSql.Tree.Script.items` cuts it at the places the analyzer states. Proved: the statements stand in the text in their order, and nothing but
  white space, comments, `;` and the words of IF, CASE, loops and blocks stands around them and the conditions (`GoogleSql.Tree.items_cover`; the rounds of a loop
  behind the first one have no text of their own); a script with IF, CASE, RAISE or
  a handler that ends with RAISE is written as a list of statements that can end in every state the script can end in, and can fail where the script can
  (`GoogleSql.Tree.Control.flat_permits`, for any statements and conditions; the list does nothing else where every statement and condition has a result in every state, `GoogleSql.Tree.Control.flat_ok`);
  a loop is written out for a number of rounds computed from the script, and if what is written cannot fail and comes to no statement without any result, no loop goes on for longer, the script
  cannot fail, and the list can end in every state the script can end in (`GoogleSql.Tree.Control.loops_ok`). No established verification rests on the number, because it needs the
  proof that nothing fails; a counterexample, and a postcondition proved while normal execution is not, rest on it (`GoogleSql.Tree.withRounds`), and that it is right is trusted. No page says in which order `UNNEST` gives the elements
  of an array (the page on FOR excepts it from the queries whose order is not defined and names no order; the pages on UNNEST say that it destroys the order), so a FOR of two or more rounds needs `WITH OFFSET o ORDER BY o`, and trusted is only that FOR takes the rows in the order its query gives them. Trusted: that these places are the ends of
  the statements, that the kind of a node and the structure of the syntax tree are right, and that BigQuery divides the text in the same way.
  The query of a FOR is given to the analyzer too, before every round: there are as many rounds as it has rows, and a round gives the variable the row at its place, or the script is
  refused (`GoogleSql.Tree.for_round`; where it has no row, the statements inside are not read, and the query is read to give none, `GoogleSql.Tree.for_unturned`; for GENERATE_ARRAY and an array that lists its elements with `Translate.case_generates`; the query of every FOR that is accepted gives its rows in one order, that of the array: `GoogleSql.Tree.rounds_order`; that the rounds stand in their order is not stated by a theorem). Of the statements written for a condition and for RAISE,
  the tree that was read is compared with what the statement is for (`GoogleSql.Tree.item_aimed`), and such a statement permits what the condition decides (`GoogleSql.Tree.Aim.permits`).
  A statement in a branch is read as it is written and gets its condition afterwards: where the condition is met it permits what it permits without it (`GoogleSql.Tree.when_open`), where it is
  not met no part of it is computed and nothing is changed (`GoogleSql.Tree.set_shut`, `GoogleSql.Tree.gated_shut`), and the list of such statements permits what the script with its branches permits, as they were read (`GoogleSql.Tree.written_permits`).
  No statement and no condition has to have a result in every state, so this speaks of scripts with variables too; that its premise can be met for every script is `GoogleSql.Tree.Parts.exactly_does`.
  For scripts of DECLARE and SET, statements on tables, IF, CASE, RAISE, blocks, handlers that never end normally, loops, FOR over rows that are the same at every time, a RETURN with nothing behind it or in the THEN part of an IF (what follows is read in the ELSE part, `GoogleSql.Tree.Reference.run_trail`), a default time zone
  that is a constant, EXECUTE IMMEDIATE of a text that can be computed (with INTO only where every column has the type of its variable), and CALL of a procedure of the script (none of them with a FLOAT64 variable), and for read statements that meet `GoogleSql.Tree.Reference.Matched`, everything the script can do as it is written the list permits, or it permits a failure (`GoogleSql.Tree.Reference.straight_sim`,
  `GoogleSql.Tree.Reference.sim_permits`), with one time for every statement and no statement before the one ahead of it; for the nodes of a delivered
  translation whose script is one job, which the answer does not name as one that can work on a copy of a table (the warning `works_on_copy`), this holds, with what Flowtract adds for rows that can expire, also where somebody writes an input table that the script only reads between two of its statements, of the nodes a goal is made of, in one world for the whole run (`Translate.step_written_run`; premises: nobody else changes the other tables that statements around a query write while they run, `Translate.Delivered.Moments`, where the answer names each of these tables, in a premise or in the warning `written_alone` (`Translate.step_alone_named`); an UPDATE or a MERGE that was read as several queries finds one content of every input, at the time of the statement, `Translate.names_apart`; that the
  nodes of the script have other names than those of the nodes before is checked: `GoogleSql.Tree.Stages.signed`); that a delivered translation meets `Matched` is proved only for scripts of statements on
  tables that were read as one statement each, DECLARE and SET of one variable (arrays included: for a NULL array the variable holds NULL or the empty array, both permitted; the value read as the written expression, its CAST, or that CAST with the length or precision of the type: `GoogleSql.Tree.Reference.Assigns`), IF, CASE WHEN and RAISE (`Translate.step_said_run`; with every view of an earlier node evaluated when it is read, a node whose script writes a table such a view shows is refused, `Translate.viewsFault?`: `Translate.step_live_run`), on the premises that the times and the answers of the outside of the written script are those of one world of the product, and that rows go from it by expiration only as `Translate.Overdue` says; for
  the other forms it is not proved (docs/script-forms.md). For blocks, handlers that always fail, CASE x WHEN, SET of several variables, statements with checks, functions, loops and transactions the same is proved on the premise that what was read has the shape of
  `GoogleSql.Tree.Reference.Told` (`Translate.step_told_run`, `Translate.step_shown_run`); that a delivered translation has this shape is not proved, nor is anything where a later job makes a table with the name of a temporary table of an earlier job. Both speak of several jobs too, one after the other (`GoogleSql.Tree.Reference.Chained`). Both suppose that no table there before has a name that the reading gives to the copies for a ROLLBACK (`flowtract_saved_…`, `Translate.heldName`); the conversion does not check it. For a computed text, `Matched` takes as a premise that the statement read for it is the parse of that text. That a later statement never
  starts at an earlier time is a premise about the clock of BigQuery: its pages do not say it, and here it is assumed (`GoogleSql.Tree.Reference.Rises`). Open, too: `Matched` asks that a read statement sees the variables and
  functions of the script as they are (`GoogleSql.Tree.Reference.VarTypes.Sees`), and that is shown only where the body of no function calls another function of the script and no default time zone is set (`GoogleSql.Tree.Reference.VarTypes.Sees.flat`, for every delivered translation `Translate.step_functions_said`; a function in JavaScript and a built-in function known by its properties only are among them). For a CALL of processing
  outside the script, or a computed text, that rests on contracts, the statements read for it permit what the processing can do if that keeps its contracts (`GoogleSql.Tree.Reference.outside_matched`); that it keeps them is confirmed outside. **That the statements of a delivered translation have the form the lemma asks for is not proved, and every verification with such a CALL or text relies on it today; it is open work and no settled trust boundary.**
  The check of that form (`GoogleSql.Tree.Reference.servesB`, `GoogleSql.Tree.Reference.servesB_ok`) is applied to no translation: nothing in the product calls it, and the first statement written for an EXECUTE IMMEDIATE, `ASSERT (e) IS NOT NULL`, is in none of the lists it takes. What a script means as it is written is `GoogleSql.Tree.Reference.Code.Run`; that the whole reading of a script agrees with it is not proved.
  Trusted of `Code.Run`: that its rules say what the pages of BigQuery say, and that where these are silent it permits everything BigQuery does (the head of `Tree.Script.Reference` lists both). It gives a choice without
  any outcome the outcome `unknown`, but only between statements: inside one expression or query such a choice is dropped beside one that has an outcome, as everywhere in `Tree.Sem`. `GoogleSql.Tree.Stmt.outcome` names what a
  query has to meet so that it has an outcome, whatever the values are; that the statements of a script meet it is no part of a verification, and for a statement that changes rows no such theorem exists.
  Shared: `Code.Run` uses definitions that the reading of a script uses too, so an error in one of them is in both, and no theorem about the two can show it. The list was computed: what `Code.Run` uses, directly or not, and `Translate.step` or `GoogleSql.Tree.Original.Ev` uses too.
  (1) The resolved tree and what a query, an expression and one statement that writes a table mean (`GoogleSql.Tree.Expr.Ev`, `Scan.Ev`, `Stmt.Ev`, `GoogleSql.Tree.Command`, `Command.Ev` and `Step.Ev`, with the matching of rows, the
  values given to columns, `GoogleSql.Tree.fitsAll` and `GoogleSql.Tree.stored`), so `Code.Run` is a meaning of its own of the script around the statements, not of the statements.
  (2) Values, their comparison and order (`GoogleSql.Core.cmp`, `Core.Value.le`), the calendar, and the conversion of a value to the limits
  of a column or variable (`GoogleSql.Core.Conv.run`: length, digits, rounding). (3) The tables of the functions by name (`GoogleSql.Tree.ops`, `GoogleSql.Tree.typedNames`, `GoogleSql.Tree.aggNames`,
  `GoogleSql.Tree.posNames`), the functions that do not compute all their arguments (`GoogleSql.Tree.lazyNames`), and whether a name has a meaning (`GoogleSql.Tree.hasMeaning`). (4) The meaning of reading a
  variable and of calling a function of the script (`GoogleSql.Tree.Meaning.reading`, `GoogleSql.Tree.FunDef.Ev`, and
  `GoogleSql.Tree.definition`, which decides by the name whether a function is one of the script), and the tables a body names (`GoogleSql.Tree.Expr.mentions`, `GoogleSql.Tree.Expr.reads`). (5) Which functions ask for the time and whether they take
  the time of the statement or of the transaction (`GoogleSql.Tree.nowKind?`, `GoogleSql.Tree.Op.asksNow`). Of the last it is proved that no function the model gives a value takes the time without being listed
  (`GoogleSql.Tree.nowKind_complete`, `GoogleSql.Tree.meaning_agrees`). Which of the two times BigQuery uses for a listed function is trusted, and nothing is proved for a function behind an external contract or one whose value may differ by node.
  (6) When two names of columns are the same whatever the case of their letters (`LetterCase.letterKey`, with its table): the reference meaning of ALTER TABLE compares names with it, and so does the reading.
  Trusted: that the tree of the condition in it is the one BigQuery gives the condition, and that BigQuery means by the script what it means with its loops written out and its calls and computed texts
  replaced by what they run: this is the script that is compared, and it contains the checks Flowtract adds for declared keys. Every run computes whether the list `GoogleSql.Tree.Script.items` makes is one of
  which `written_permits` speaks, and refuses the script otherwise (`Translate.followed`). So the list permits what the script permits along its branches, each statement and
  condition of the script being what was read for it (`Translate.step_branches`, `GoogleSql.Tree.jobsRead_unique`), and the nodes made of the script permit every table that such a run leaves,
  provided that the pipeline cannot fail (where the verification is established this follows: `Verify.verified_branches`), that nobody else changes the other tables that statements around a query write while they run (an input that is only read may change between two statements), that the rows of the inputs, of the tables that are there before the run and of those that statements around a query write fit
  their declared columns, and that no table has the name of a variable that Flowtract adds (`Translate.step_branches_run`). About a run along the branches that comes to a statement without any result nothing is said. The statements in the goals are, for every node, those that were read, each once and in their order, and beside them only statements of three kinds that Flowtract adds
  (`GoogleSql.Tree.Extended`, `GoogleSql.Tree.Adds`; `Translate.step_branches_run`), each for a reason that the declarations and the settings of the node give (`GoogleSql.Tree.Due`, `Translate.dueOf`).
  Two kinds of statements that nobody wrote count among those that were read, because the reading makes them: the checks of a key that the script itself declares or writes under, and the tables that keep what a ROLLBACK restores. Where something is added,
  every run of the list of the statements as they were read, with rows that expire wherever they can and with others that write its tables, is covered (`Translate.step_meanwhile`), and no theorem follows the script along its
  branches where the script can work on a copy of a table that others write too, or depends on a table with an expiration of whose content the form is not known; the answer names every such node (the warning `works_on_copy`; `Translate.wearsKnown`). For every other node the theorem follows the script along its branches (`Translate.step_branches_run`), also where rows of a table that it reads or makes can expire (`GoogleSql.Tree.WearPlan.conveys`). That run takes the inputs at the moment of each statement; between two statements, rows that are old enough may go from the tables the script wrote (`Translate.Lapsing`; the tables of which this is known are `Translate.Lapses`: the table of the node, and for an operation that does not keep its table every table it writes that has an expiration). Rows may go between a condition and the first statement of the branch behind it, too. In `Code.Run` the same rows may go at any time (`GoogleSql.Tree.Reference.World.gone`; that they belong to one of these tables, and are past their age at the moment they go, is the premise `Translate.Overdue`, and nothing may go where the node can work on a copy) but between the statements of an open transaction: that nothing goes there is taken from the snapshot isolation the pages state for transactions, no page names a partition that expires meanwhile, and the answer has it among the things to confirm (`GoogleSql.Tree.transactionNote`). Rows of the table of the node from before the script go in the same way (`Translate.Opened`), and of a table that the script only reads, an input or one an earlier node made, every row past its age at the moment of a statement or condition can be missing there (`Translate.Elapsed`; for the written script `Translate.Aged`; a view shows this through its own query, which is evaluated when it is read: `GoogleSql.Tree.Reference.World.ViewsBut`); two statements with the same meaning share one set of rows that may go. The answer names every node to which more than checks of keys can be added (the warning `statements_added`). The warning can name a node to which nothing is added: an operation is named once any table is declared with an expiration.
  The statements written for `INTO` are compared with their form in the same way (`GoogleSql.Tree.item_into`, `GoogleSql.Tree.held_permits`), and `SET (a, b) = …` gives every variable its field
  (`GoogleSql.Tree.fields_permits`, `GoogleSql.Tree.layered_permits`). Not proved yet of Flowtract's own statements: that the table kept for `INTO` with several variables holds the rows of the query when the variables are
  read (no theorem joins the statements). Trusted of these two: that `INTO` gives NULL without a row and fails with more than one, that a value is converted to the type of its variable as CAST does where its type is coerced to that type or it is a constant that takes that type (any other value is refused, `GoogleSql.Tree.Stmt.measured`; for `INTO` every value of another type is refused, `GoogleSql.Tree.item_fits`), and that the tree of the
  query or the expression in the text Flowtract wrote is the one BigQuery gives it.
  Every statement is given to the analyzer by itself, with the tables, variables and functions made before it. `DECLARE` and `SET` are
  given to it as a query with a CAST to the type of the variable: that this means the same is trusted. A variable is read from a table of one row, and a call of a function
  that the script, or an operation before it, defines in SQL is replaced by its body. Proved: what a script permits whose variables are values and whose calls compute the arguments first
  and then the body on their values (`GoogleSql.Tree.Original.Ev`), the rewritten statements permit, or they permit an error (`Translate.Jobs.reads`), or come to an added query without any result; a statement of a
  branch that changes rows stands under its flag (`GoogleSql.Tree.Command.gated`), and nothing of it is computed where that is not TRUE, which these theorems contain; every statement is
  checked for this when it is read (`GoogleSql.Tree.item_rewritten`), and refused if the check fails. The other direction is trusted. That the body stated for a call (`GoogleSql.Tree.CallSite`), with its
  new column numbers and the default time zone of the script written in, has exactly the outcomes of the function on the values of the arguments is proved for every call that the rules of this
  specification replace (`Translate.step_calls_mean`; not for the functions the analyzer expands itself, those with an argument of ANY TYPE or a query in the body). The zone is read by
  `GoogleSql.Tree.Meaning.under`, which writes down what the documentation says of `@@time_zone` (page "System variables"); a body for which this cannot be confirmed is refused. The body meant is the one whose TIMESTAMP
  constants were turned back into calls (`GoogleSql.Tree.Scope.placed`), a step outside this theorem. That the body has no outcome beside those of the function is said, where `TIMESTAMP_BUCKET` stands in it without an
  origin, for a zone in which that origin can be computed; every name of a zone that is accepted in `SET @@time_zone` is one (`Translate.named_origin_holds`). Proved is also that replacing the calls inside the body loses nothing it permits, checked when the function is made (`GoogleSql.Tree.item_inner`, for the same body: `GoogleSql.Tree.item_written`). The two replacements are joined in one theorem
  only where the script sets no time zone (`GoogleSql.Tree.item_inner_called`); under a zone that is not proved yet.
  Trusted is, that BigQuery means this by a call, that a function uses the default time zone in force at its call (observed in a few calls; not documented), that a `CALL` of a procedure the script itself makes means the declarations, statements and assignments
  that `GoogleSql.Tree.callPieces` and `GoogleSql.Tree.backPieces` write (a variable of the caller whose name the procedure uses too is kept and declared anew behind the call,
  `GoogleSql.Tree.call_restores`; that nothing between them changes the kept value rests on its name), that a text of `EXECUTE IMMEDIATE` sees no variable but its parameters, and that
  `BEGIN` and `COMMIT TRANSACTION` change nothing in a run that succeeds, and that `ROLLBACK TRANSACTION` puts back what the tables held at `BEGIN` and does nothing else (proved: the
  statements written for it do this in every run that succeeds, `Translate.WrittenItems.rollback`). No established verification rests on how the text of an `EXECUTE IMMEDIATE` was computed: an `ASSERT` states it
  (`GoogleSql.Tree.textPieces`), and normal execution is always a goal. A counterexample in which such an `ASSERT` fails says so and is
  never one of the evaluation as written (`GoogleSql.Core.isGuess`, `Verify.Counterexample.ownCheck`). A counterexample in which it holds, and a postcondition proved while normal execution is not, rest on the text computed, and there it is trusted.
  An `ASSERT`, a `RAISE` under a condition and a loop decide on the settled value of the condition, the one that is left when its query has been computed: what the query meets on rows it drops is no
  value of the condition (`GoogleSql.Tree.checkStmt`). That BigQuery does so is trusted (one statement observed: an `ASSERT` on a `COUNT(*)` over no row passes on a table that has another row). Where a parameter stands in that text is (`GoogleSql.Lex.lex`), and that a column or a field of a STRUCT which is
  a parameter by itself has no name in BigQuery (`GoogleSql.Tree.Dynamic.unnamed`; observed in finitely many statements). A parameter behind LIMIT or OFFSET is written as the number that was computed for it
  (`GoogleSql.Tree.Dynamic.counted`) and checked by an `ASSERT` in the same way, so the same three rest on it. Processing that is known only by contracts
  (`GoogleSql.Core.Contract.effect`) has the effects these declare; that there are no others, and that only the rows of a table change where the contract says so (`GoogleSql.Core.Gives.table`), is an outside premise (`GoogleSql.Tree.effectNote`), which also says that the promise holds although a table the processing reads changes while it runs (the model gives all of them the contents of one moment), and processing without such a
  contract is refused (`GoogleSql.Tree.undeclared_refused`). A `DECLARE` or `SET` in which only CAST
  would convert is refused (`GoogleSql.Tree.Stmt.measured`, `GoogleSql.Tree.measured_assignable`); which constants, and which fields of a STRUCT that lists them, take the type of their variable (`GoogleSql.Tree.Lit.adapts`, `GoogleSql.Tree.Expr.assignable`), and that a computed STRUCT goes by the places of its fields and not by their names (`GoogleSql.Tree.alike`), was observed in finitely many statements, and that no statement BigQuery refuses is accepted is not claimed for other forms. That a variable ends with its block or its procedure is taken from the documentation; that every statement behind it is analysed without it is proved (`GoogleSql.Tree.ended_hidden`, `GoogleSql.Tree.call_hidden`, `GoogleSql.Tree.hidden_unseen`). The body of a procedure that the script makes and no call runs is not read: that BigQuery accepts it is part of the outside premise that the SQL is valid, and the answer says so (`GoogleSql.Tree.procedureNote`). Statements that no later statement depends on
  (`GRANT` of a role in `GoogleSql.Tree.plainRoles`, or of one that the organisation or the project defines, whose permissions are an outside premise, `GoogleSql.Tree.rolesNotes`; `ALTER … SET OPTIONS` of descriptions, labels and the change history) are passed over; which kinds these are is taken from the documentation (`GoogleSql.Tree.settings`,
  `GoogleSql.Tree.grantRefusal`) and trusted. The section for each kind, and whether its text or only its existence was confirmed, is recorded in `GoogleSql.Tree.RawAction.grounds`, `GoogleSql.Tree.Script.settingGround` and
  `GoogleSql.Tree.Script.grantGround`. Their success is no part of normal execution and a stated premise (`Translate.Delivered.statementPremises`).
* **Built-in functions.** Two kinds. Of some the specification gives the value for every argument (`GoogleSql.Core.Lib`): that BigQuery gives
  the same value is trusted, from the documentation and a finite number of comparisons. Of the others it gives only **facts**
  (`GoogleSql.Core.Entry`, `GoogleSql.Core.BuiltinFn`; aggregates: `GoogleSql.Core.Agg.Open`): the types; for some arguments the value or the error; whether NULL gives NULL
  (`strict`); that it never fails (`total`), or for which arguments it can (`fails`); whether the result can be NULL (`nonNull`); a property of the
  result (`fact`). Of a function that is no aggregate also: the same argument values give the same value within one node, and in every node of a run and
  at the later reading of a view target if the result rests on the arguments alone. What else a result rests on is written down per function and
  arguments, from the closed list `GoogleSql.Core.Rest`: the moment of the run, the default time zone, the rules of a named time zone, the user, a key in Cloud KMS, the version of the
  engine, or unknown, which stands where nothing was written (`GoogleSql.Core.BuiltinFn.restsOn`). **That these lists are complete is trusted.** Only the default time zone is the same in every
  node and, for a view target, at the later reading, each by an outside premise (`GoogleSql.Tree.zonePremise`, `Translate.zoneReadingPremise`); a result that rests on anything else may differ from node to node (`GoogleSql.Core.BuiltinFn.lasting_iff`, `GoogleSql.Core.RunWorld.own`). It is taken
  that the versions of Unicode and of RE2 (regular expressions) do not change between the nodes, nor before the later reading of a view target. An aggregate of this kind may give another value at every evaluation (`GoogleSql.Core.OpenAgg`).
  A goal speaks about every function with these facts (`GoogleSql.Core.Fns`), and there is one (`GoogleSql.Core.Fns.plain`), so no goal is
  true for want of one. **Trusted, and never proved: that the function of BigQuery has each of these facts.** They were read in the
  official documentation. **That a function does not fail beyond the cases the model names is trusted on reasonable grounds**, for the functions with a
  complete meaning, the aggregates and the window functions as well. The grounds are recorded per function (`GoogleSql.Core.Fn.grounds`,
  `GoogleSql.Core.AggFn.grounds`, `GoogleSql.Core.PosFn.grounds`): a page that names cases of failure or says there is none, the published source of GoogleSQL at the commit the analyzer
  is built from, a result seen from BigQuery. None is a proof: a page need not name every case, BigQuery need not agree with the published source, and observations are finite.
  Where grounds disagree, the model permits the failure; a function without a ground may fail for all arguments (`GoogleSql.Core.BuiltinFn.grounded`).
  How deep a JSON in a text is nested is found by a reading of the text taken from that source (`GoogleSql.Core.jsonDepth`); that BigQuery reads it in the same way is trusted.
  A proof can rest on any of these facts, also the proof of normal execution (`total`, `fails`). Every translation and every report says so
  (`Translate.trustStatements`); neither says which of these functions a closure uses.
* **Pieces of a text.** Where a check looks at the SQL as it is written (the spelling of constants, names and zones, a call the analyzer cannot take, what stands between
  the statements of a script), the text is cut into comments, quoted texts, names, words and signs in one place, `GoogleSql.Lex.lex`. Proved: the pieces, joined, are the
  text (`GoogleSql.Lex.lex_text`), every comment and every quoted text ends at the first place the stated rules allow (`GoogleSql.Lex.lex_cut`), and every piece that is neither white
  space nor a comment is among those the check of constants sees (`GoogleSql.Tree.tokens_all`). Trusted: that the rules are those of the analyzer; they were written from its pinned
  source and compared with its answers on a finite number of texts.
* **Where the documentation is silent and the model is not open.** AVG of NUMERIC and BIGNUMERIC rounds half away from zero (`GoogleSql.Core.avgValue`; source and
  observation); a range variable of the optional side of an outer join is a STRUCT of NULLs in a row without a partner (`GoogleSql.Tree.Expr.Ev.makeStruct`; one
  observation); the value shown for a group is one of its values (`GoogleSql.Tree.keyedAggregate`; observations); a SQL function computes an argument once for
  a call (`GoogleSql.Tree.inlined`; a finite number of observations, of temporary functions and of functions that stay, those an operation or dbt makes; where an argument can differ at every evaluation it is
  stated as a premise: `GoogleSql.Tree.onceNote`); a SQL function, temporary or one that stays, that names no time zone uses the default time zone at its call
  (`Scope.zoned`; a few observations); the default rounding mode of a table is also that of the numbers with a precision inside an array
  (`GoogleSql.Tree.insideLimit`; a few observations, the documentation names columns and fields). Every translation and every report says so.
  One more is said only where a statement calls RAND, GENERATE_UUID or one of `GoogleSql.Tree.drawnNames` (`GoogleSql.Tree.onceNote`), or a function whose contract states neither
  equal results nor an effect (`Translate.onceAsk`): a value once computed for a row, in an item of FROM, in the source of a MERGE or under an alias of the SELECT list, is the same wherever the
  statement reads it. That is how the page on the query syntax describes the clauses (FROM gives the rows, WHERE keeps some of them, SELECT computes from them), but no page says it in these
  words. Observed with RAND and GENERATE_UUID, on finite numbers of rows: a filter outside the subquery that computes the value holds for every row put out, also behind a WITH name
  that is referenced once and behind a join; a column written twice shows one value, also from the source of a MERGE, whose conditions (ON, WHEN) hold for the values written; an alias read in
  QUALIFY and ORDER BY, and a group key beside MAX of itself, agree; so does the operand of NULLIF, CASE x WHEN, IN and BETWEEN. KEYS.NEW_KEYSET was observed once (a key read twice from FROM); the other functions of `drawnNames` and functions with a contract were not.
  A call of such a function that the SELECT list repeats from GROUP BY is the key of the group or a call of its own, as the analyzer resolves it (a call of its own where the arguments
  are keys, too); BigQuery did the same in the three forms observed, once each (the call written again, the alias, the position). References are evaluations of their own: the same page
  says that a WITH query that is not recursive is executed once for each reference (two references of a WITH name gave different values in every row observed), and the page on subqueries
  that a volatile subquery may be evaluated again for every row; the model gives each of them its own choices (`GoogleSql.Tree.Scan.Ev`, `GoogleSql.Core.Rel.den`).
  The model computes each side of a join once, except a side that calls a function with a new value at every call or one whose contract states no equal results: that side is computed again for
  every row of the other one (`GoogleSql.Tree.againJoin_all`), where the join can be written so (`GoogleSql.Tree.againFits`), no row of that side stays without a partner, and it is not the left one of two such sides of which the right one can be written so. Where the plan does not show that another
  evaluation gives the same values in the columns that are read there (in all columns, for the rows around a subquery that reads them) (ANY_VALUE, ROW_NUMBER, LIMIT, a sum of FLOAT64 and the like, `GoogleSql.Core.Rel.loose`), that one evaluation is made is a stated
  premise of the node, which names the place: a side of a join, what stands beside an UNNEST, the rows around a subquery that reads them, the rows a table function is called for
  (`GoogleSql.Core.Rel.placesIn`). For every place where several rows read one row, either another evaluation gives the same values there or such a premise names it (`Translate.step_read_again`, said of every operator).
  Where no premise is stated for a join, an UNNEST or a table function, evaluations made again for each row that reads add nothing that can happen above it (`GoogleSql.Core.Rel.read_joined_again`, `GoogleSql.Core.Rel.read_unnested_again`, `GoogleSql.Core.Rel.read_rowwise_again`); for rows computed early, which a condition above drops, no theorem says this. That "volatile" on the page on subqueries includes these cases is a reading of the page.
* **Constants computed from a text.** The analyzer computes casts of constants, and its module does not always compute what BigQuery does (observed: a second with more than six digits
  after its point, and, by a defect of the build for 32 bits, every text to NUMERIC with an exponent below -9, which it reads as 0). A constant that is one text or one number under any casts is accepted only with the value the model's
  casts give; where the model gives none, and in an array or a STRUCT, the value is not compared, and only forms are accepted that both are taken to read alike
  (`GoogleSql.Tree.read_folded`, `GoogleSql.Tree.readAlike`). Trusted: that list of forms, by which a text that does not begin like a date (`dddd-d`) or a time (`d:d`) is none for
  either, `20240105` and `2024/01/05` among them; that a constant for which the analyzer gives neither a place nor a written type was made from no text; that the casts of the model are
  those of BigQuery; and what the analyzer computes where the model settles nothing, a FLOAT64 written as a STRING among them.
* **Time zones.** The module carries its own time-zone data (version and digests in the identity text), which differ from
  those of BigQuery for some names. No function of the core reads them. A constant the analyzer computed through a named time
  zone could depend on them; the reader therefore writes a constant of type TIMESTAMP with such a name back as the conversion of its text, and accepts a constant only by how it is written (`GoogleSql.Tree.constants_ok`; for a constant whose
  STRUCT may have been cast, by how the conversions around it are written that name a STRUCT type, `GoogleSql.Tree.struct_constants_ok`; that no other cast is missing in the text of a constant is trusted), and no
  accepted form names a zone other than UTC (also as `Etc/UTC`), an offset, or a zone of which the core states the rule at that time. The core states by itself, and it is trusted that BigQuery
  agrees: the documented form of an offset; that Asia/Tokyo is 9 hours ahead of UTC from 1888 to 1947 and since 1952
  (`GoogleSql.Core.tokyoSure`); the clocks of the names of `GoogleSql.Core.zoneRows` from 1970 on, for each up to a stated year, at most 2026 (copied by
  scripts/make_time_zones.py from the tz database, where four of its editions agree: which edition BigQuery uses is not documented); that the names of
  `GoogleSql.Core.zoneNames` are time zones, of which no rule is stated; that a conversion
  with a valid zone fails only for a result outside the years 1 to 9999. Where neither the SQL names a time zone nor the script sets one, UTC is used. That it is the
  default is no trust but an outside premise, listed when a statement may depend on it (`GoogleSql.Tree.zonePremise`); which functions do
  not depend on it, and why, is a written list (`GoogleSql.Tree.zoneGrounds`), and it is proved to agree, for every call of a built-in function with a meaning in the model, with a table made from the pages of the documentation alone (`GoogleSql.Tree.zoneTable`,
  `GoogleSql.Tree.callDepends_documented`), which is the one that the meaning of bodies of functions uses. Trusted is that the table says what the pages say, and where they say nothing, what it notes as its ground. After `SET @@time_zone` the zone is written into the analyzer's answer
  (`GoogleSql.Tree.inZone`; for `TIMESTAMP_BUCKET` without an origin, the start of 1950-01-01 in that zone); trusted is that a call with the zone as its argument means what the call without it means under that default (for the body of a function of the script this reading is written down, `GoogleSql.Tree.Meaning.under`, with its ground: the page on `@@time_zone`, because the entries of FORMAT_TIMESTAMP,
  STRING, EXTRACT, CURRENT_DATETIME and CURRENT_TIME say nothing of a call without a zone), that the origin `TIMESTAMP_BUCKET` takes if none is given, documented as 1950-01-01 00:00:00 without a zone, is that time in the default zone (observed, finitely often: Asia/Tokyo in a call, Asia/Tokyo and America/New_York inside a temporary function), and that the
  setting lasts from the statement to the end of the script, that the expression of PARTITION BY in CREATE TABLE goes by UTC in spite of it (documented is that partition boundaries are based on UTC; that the setting
  changes nothing there was observed in two forms: `GoogleSql.Tree.partitionZone`), and that the body of a SQL function, temporary or one that stays, uses the setting at its call
  (observed in a few calls; not documented).
* **Declared schemas of the input tables.** The schemas of the external input tables are
  declarations in Lean (`Schema.Table`), read as literals from the user's project by the
  model generator. That the real tables have these columns, in this order, with these
  types and modes is an outside premise (`OutsidePremise.inputSchema`; listed with the
  concrete schema in every answer of a translation), and so is that a column declared
  without a collation has none and that no field inside a STRUCT has one: a declaration has
  no place to state a collation there (`Schema.Field`). No real table is read. A
  declaration converted from table metadata (`Schema.ofBigQueryTableJson`) is as good as
  the metadata it was given. Of an external table (`Schema.Table.external`) BigQuery stores no row: that its files, or the system behind it, can be read whenever a
  statement reads them, that every row fits the declared columns, and that nothing changes there while the statement reads, are outside premises
  (`Translate.externalAsk`); the model has no failure of the reading. Which formats have the pseudo column `_FILE_NAME` is a list taken from the documentation (`Schema.namingFormats`). The mode `REQUIRED` of a column the value model keeps is a
  premise of every proof goal (`Verify.InputRow`, `Verify.inputsConform`) and
  of the theorems about the run (`Verify.Setting`): if a real table holds NULL in
  such a column, a verification says nothing about it. BigQuery enforces that mode when a
  row is written; constraints it does not enforce (PRIMARY KEY, FOREIGN KEY) have no place
  in a declaration and are premises only as stated assumptions. That a stored array is not NULL and has no NULL element is
  a premise too (`GoogleSql.Core.Row.Stored`): by the documentation of BigQuery a NULL array is stored as an
  empty one and an array with a NULL element is not stored. So is that no array has more elements than INT64 can count (the limit on the size of a row). A table never holds a FLOAT64 -0.0 (documentation; that
  0.0 is stored and the statement succeeds was observed for CREATE TABLE AS SELECT, INSERT, UPDATE and MERGE). The model does the same
  with the rows of a table node (`GoogleSql.Core.Row.write`), and takes no row of an external input or of an existing table to hold -0.0
  (`GoogleSql.Core.Row.Stored`). A target that is a logical view stores nothing: its rows stay as another statement reads them, a NULL array and a -0.0
  included, and only the failure for an array with a NULL element, which a query that returns the rows directly has, is taken for possible at every reading
  (`GoogleSql.Core.Row.give`, `Translate.step_view_rows`). Trusted, therefore: that an external input that is a view holds no -0.0; and that no requirement,
  assumption or contract tells 0.0 and -0.0 apart. A computed zero keeps its sign within a statement, and no value that depends on it is settled (`Core/Stored.lean`).
  `TO_JSON_STRING` may write it as `-0` or as `0`, another way in every call (`GoogleSql.Tree.jsonArgument_ev`). That no call of a delivered translation is left out, in a plain query or in a script, is proved
  (`Translate.step_signs`; which arguments hold a FLOAT64 is read from the types the analyzer states, and a pipeline that does not pass the check is refused). On finite observation only rests: that all zeros in the argument of one
  such call are written in one way; and that CAST to STRING, `FORMAT`, CAST with a format, `TO_JSON`, `JSON_ARRAY` and `JSON_OBJECT` have one result for one argument that holds
  -0.0, and `TO_JSON_STRING` one for a JSON value that holds it. That `x + 0.0`, `0.0 + x` and `ABS(x)` have no sign in BigQuery either was observed too. One result is trusted of `JSON_SET`, `JSON_ARRAY_APPEND` and `JSON_ARRAY_INSERT`, which were not observed. A script variable of BigQuery keeps the sign too (observed),
  so a variable that holds a FLOAT64 is refused (`GoogleSql.Tree.arrayInside`). The premise on arrays is one about the external input tables and about the
  rows that a table which keeps its content has before the run (`Verify.statePremise`), never
  about the result of an upstream node, a logical view or an intermediate value; that an external input with an
  array column is a stored table, or a view whose arrays are so, is an outside confirmation. By the documentation of
  BigQuery a query over data that violate such a declared constraint may return incorrect
  results; that the real tables do not violate theirs is stated as an outside premise with
  the schema of every input table. The reason, and a trust boundary: BigQuery's query
  optimizer may rely on such declared constraints (for example to leave out a join it
  judges redundant because of a declared key); the formal model has no such optimisation
  and takes no declared constraint as a fact, so on data that violate a declared constraint
  the real result may lie outside what the model permits. For a key that a statement of the
  verified nodes declares itself (ALTER TABLE ... ADD PRIMARY KEY or FOREIGN KEY, an enforced dbt contract), that the rows the run writes satisfy it is
  asked in normal execution: the conversion puts a check after the statements that add or change rows, or change the table a foreign key refers to, and before the first statement of every run for each foreign key of a table that is there and for a primary key where another entry of the project writes the table too, and after the last one where another entry declares the key; the tables that one contract writes are checked after the last of them (`Tree.Scope.keyChecks`, `Tree.Scope.firstChecks`, `Tree.Scope.lastChecks`). That
  the known keys hold between any two of the statements that were read is proved (`Translate.step_keys`), also where rows expire at any moment (`Translate.step_keys_meanwhile`: the key holds with regard to the rows of its parent before any went; not where the script itself writes that parent). No circle: a run is one of the model
  up to the first write that breaks a key, because until then every declared key was checked, or its rows are listed for confirmation, and an optimizer that relies on them changes nothing; that write itself is computed
  from tables whose keys hold, so what the check says of its rows is so. Rows that an expiration takes away between a check and a later statement of the run break a foreign key without a write. Then every reading of the table
  may still find the row (`Tree.Stmt.losses_ev`: what is gone is chosen for each reading by itself), and so may find all rows the check found; **open, and not trusted**: that an optimizer
  that relies on the key gives a result over these rows (REQ-08, docs/completion-plan.md 5.17). Proved is that a key that is counted (`Translate.KeyStanding`) holds with regard to them at every reading of a table that the pipeline writes: the reader checked it before its first statement, or the last node that writes the table did at its end and the parent was not written since, or in that run the key had ended because its parent was made anew, which is listed (`Translate.KeyEnded`), or the key cannot be there (`Translate.step_keys_read`); a node that writes the table itself checks it after each statement that can break it; everything else is refused (`Translate.looseKey?`), never listed. Open too: that no run is permitted to fail and that every row a check reads has its column values are hypotheses there; the first is to follow from `Verify.verified_run`, the second from `Verify.statePremise`, `Verify.InputRow` and the types of the statements (docs/completion-plan.md 5.17). That the optimizer relies on nothing but the declared keys is trusted.
  A key that some entry of the project declares on a table is taken as possibly there when a script begins (`Adapter.RawNode.known`, found in the texts of the statements and in the contracts; a statement that
  leaves a key that was not found there on a table that stays from run to run is refused). A key on a table that the SQL of the pipeline writes is checked or refused, never listed (`Translate.step_keys_told`). Listed for confirmation (`Translate.keyPremises`): that the rows a table has before the run were left by runs of these statements; that there is no key but those found; that a table from which LIKE, COPY or CLONE
  takes over keys has no other key than those found; the keys that an entry outside the closure declares on a table that no SQL of the closure writes, and the entries there whose statement may declare one in a form that is not read, brings a table back, or sets when the rows of such a table expire, with the statement (`Translate.strayKeys`, `Translate.unreadKeys`). Between tables that no SQL of the pipeline writes, a foreign key whose parent expires is listed too (`Translate.agedPremises`). No foreign key of a table that the pipeline writes is
  left to such a premise: its parent can change in any way between two runs (`Translate.step_keys_first`). The entries whose statements the artifacts
  do not show are named in the same place. A foreign key is taken to end when the table it refers to is replaced or dropped, or loses its primary key: BigQuery was seen to
  do so (a finite observation), its documentation does not say it, and it is listed where it matters (`GoogleSql.endedText`). Which types and how many columns a key
  may have (`Tree.keyTypes`) is taken from the documentation of BigQuery. Nothing is concluded from a declared
  constraint: a uniqueness a proof needs is stated as an assumption in Lean, which is then reported
  as needing outside confirmation (owner decision of the thirteenth directive). For data the pipeline makes itself, satisfying the key is a proof
  obligation, told apart from what comes from external inputs (owner decision of 2026-12-26), because a broken key can change the results. That such data change the results was
  observed on a BigQuery development project (a finite comparison, research/googlesql-full/bigquery-d18): over tables whose
  data violate a declared primary or foreign key, BigQuery left out joins of whose key table no column is used
  outside the join condition, and the rows, counts and sums it returned differed from those over the same data without the
  declarations. By its definition the model has no such results; it was not run on these cases. Such data are outside the guarantee.
* **Names of tables.** The analyzer resolves names without regard to letter case;
  BigQuery distinguishes the case of table names. `Translate.step` compares the names as
  written with the names of the nodes and declared sources exactly, so a name that
  differs only in case is unusable input; the comparison relies on the table-name
  extraction of the same module. Two declared tables whose names differ only in the case
  of ASCII letters are refused (`Schema.wellFormed`): the catalog of the analyzer could
  not hold both. **Two nodes of a project, or a node and a declared table, whose names
  differ only in case are accepted** (BigQuery table names are case-sensitive, so they
  are different tables there; the analyzer's catalog is not). The names
  an answer gives are compared with the declared ones exactly; what the analyzer does with a statement that reads
  both of two such tables has not been examined.
* **Output schema of a translated node.** The table of a translated node is given to the
  analysis of later nodes with the derived column names and types, an array as `REPEATED` and every other column
  as `NULLABLE` (`Translate.modeOf`). That a table BigQuery creates from the query has these columns (names as
  written, in this order, nullable) is assumed and was not measured.
* **What is translated.** Of a node that sends only its query, the SELECT statement; that the framework makes the table or the view from it is
  the premise of the standard update statements. Of a node that sends other statements beside it or updates its table, and of an operation, the statements of
  its jobs for every case (`Adapter.RawNode.jobs`); that the framework sends these texts is the same premise.
* **The whole closure.** Proved: every tree of a delivered translation is the reading of the decoded answer the call was
  handed for the node (`Translate.step_origin`); what holds of every run of the delivered model, in every world that conforms to
  the declared contracts and on every input that fits the declared schemas, holds of every run the trees permit
  (`Translate.step_preserved`); and the trees permit a run (`Translate.step_run`). These are statements about **one call** of
  `step`. Trusted: that the shell hands the same answers to every call of one run and that an answer is the analyzer's answer to
  its request (matched by identifier only). That the frameworks and BigQuery run the statements of a closure in this way is assumed.
* **Checks of the conversion, and what of them no theorem describes.** The conversion refuses what it cannot interpret. For some of its checks it is no theorem that they refuse every
  case they are meant for; a gap in one of them would let a wrong meaning be verified. Known are, first, the checks no theorem describes at all; that there is no other has not been shown. That the statements cut out of a script mean what the script means (`GoogleSql.Tree.cutItems`; proved is that
  its text is covered); that the statements of a transaction do not use the clock in different ways
  (`GoogleSql.Tree.Scope.momentsAfter`, `Translate.clockFault?`); that every name in the texts of the nodes outside the closure is compared (proved is that a script of the closure holds no name with an escape,
  `Translate.step_plain_names`, and that the comparison takes a name with an escape for every name it can denote, if an escape changes nothing before it: `GoogleSql.mayName_met`, `Schema.mayStandFor_denotes`);
  that BigQuery allows in a transaction the kinds of statements that are accepted there (`GoogleSql.Tree.allowedInside`; proved is that only these stand there, by the answer of the analyzer: `Translate.step_only_allowed`,
  as it is proved that a computed text of `EXECUTE IMMEDIATE` that is read makes no function and no procedure: `Translate.step_foreseen`); that every key that a statement outside the closure or a setting of the project declares is found in the texts (`Adapter.declaredKeys`; of the statements of the closure `Translate.step_keys_found` says it, against the answers of the analyzer, and `Translate.step_kept_keys_found` of the primary key in a CREATE TABLE IF NOT EXISTS; neither speaks of a foreign key whose referenced columns the statement cannot see, which `Translate.referenceFault?` refuses).
  Second, checks of which a theorem says without the check what no delivered translation has, with what each leaves open: a view whose value depends on the default time zone, read under `SET @@time_zone`
  (`Translate.step_zone_views`; open: that the functions, casts and constants whose value depends on the zone are recognised, and that an answer names every table its statement reads); compile results of another project, command or flag, as far as they record it (`Translate.step_compile_results`; two results without a flag, given in each other's
  place, look the same); a statement of an update that is read over columns of other types than the creation leaves (`Translate.step_update_start`; open: their names); a source of LIKE, COPY or CLONE with an expiration or a limit that its declaration
  states (`Translate.step_copied`; of a source without a declaration `Translate.step_taken` says that an outside premise names it unless a node of the pipeline makes it; open: that what a node leaves is what BigQuery leaves); a statement around a query that sets an expiration of partitions (`Translate.step_no_expiry`; open: a CREATE TABLE IF NOT EXISTS that does nothing because its table is there or the script has made it already; an expiration that comes with the source of a copy belongs to the entry before); a written call that names a function of the project in other letters or without
  its project (`Translate.step_called_exactly`; the search in the text misses no call that the syntax tree has and that can name such a function or one of a contract: `Translate.step_calls_found`).
  That the query written for a table that a program makes hands over every row of the dependencies, unchanged,
  is not trusted: its tree is checked, and `Translate.step_hands` says it.
* **Tables and logical views.** A table stores the result of its query when it is run; a view stores its query, and a
  query that reads it is run as one statement with the query of the view in its place (`GoogleSql.Core.Closure`). So an
  expression of the reader may be evaluated on a row the view drops, and two references to a view are two evaluations. That
  BigQuery evaluates a reader so is assumed; a finite number of cases was observed. A view target over
  tables of the closure is evaluated once, after the run built them (`Translate.settled`); that it is read so is an outside premise (`Translate.viewReadingPremise`). An external input may have another content for every
  statement and for the reader of a view (`Translate.Delivered.Separate.covers`). Inside one statement it has one: this is an outside premise (`Translate.inputsUnchangedText`) of every input except one that is read by a single line of operations of a SELECT which names no other table (`Translate.CoreNode.readsOnce`). That a statement finds one content
  of a table BigQuery stores is taken from its documentation (read 2026-12-26): the guide for migrating from Teradata, section on consistency guarantees and transaction isolation, says that a query
  reads the data committed before it starts, and extends the same consistency to each mutation and to the rows of one DML statement; the blog post "DML without limits, now in BigQuery" that one snapshot time is determined for the tables of a query when its job starts.
  The reference pages on queries and on DML do not say it. The guide on data manipulation language says (section on limitations) that every DML statement starts an implicit transaction, and
  the page on transactions names snapshot isolation in its introduction; that a DML statement therefore reads one snapshot is an inference from the two. No page found speaks of a MERGE with
  subqueries. So that all parts of one DML statement read one content is trusted, not established. A statement that changes rows can be several queries of the model (the values computed for rows it drops, the rows a MERGE leaves alone);
  all of them find one content (`Translate.Delivered.History`, field `one`), because they are parts of one statement: the names of the queries say so (`GoogleSql.Tree.nodes_together`,
  `GoogleSql.Tree.item_closed`). None of the pages found speaks of external tables, of the tables behind a
  wildcard, of a logical view outside the pipeline, or of whether two references of one statement find the same rows of a table into which rows are being streamed. Metadata of BigQuery
  (`Schema.metadataName`) changes with the run: every statement that reads it may find other rows, as with any input (`Translate.step_separate`), and its rows are free. Processing known by a contract
  only may read it too, under the outside premise that the contract holds for contents that all it reads had together at one moment while the processing ran (`Translate.externalTexts`, `GoogleSql.Tree.effectNote`). What is assumed for that is `Translate.metadataStatement`. The moment of the reading, its user and whatever else a result does not take from its
  arguments alone are its own and not those of the run (`GoogleSql.Core.RunWorld.own_free`); the promise of a contract about a whole run (`Scope.run`) does not reach this reading (`GoogleSql.Core.RunWorld.reading_free`). Also assumed: that the framework creates the view with exactly the compiled query, and that nothing
  else writes a table between the nodes.
* **INTERVAL values finer than a microsecond.** The reference of BigQuery names six digits after the point of a second, of the written form and of SECOND in the construction only. It says
  nothing about more digits, a stored value, a division or a mean. The model holds nanoseconds (`GoogleSql.Core.Datum.interval`). Known from finite observation, and the published source of
  GoogleSQL agrees: a constant and a text have up to nine digits, ten are refused; such a value is stored, compared, grouped, negated, added, summed and multiplied exactly; CAST to STRING writes 0, 3, 6 or
  9 digits (the reference shows 3 only); `/` and AVG pass the rest of the months to the days (30) and the rest of the days to the hours (24); EXTRACT cuts toward zero; a finer width of a bucket or step of
  GENERATE_RANGE_ARRAY fails. Where the source has two modes (`GetTimestampScale`, `reference_impl/function.cc`: microseconds, or with FEATURE_TIMESTAMP_NANOS nanoseconds), nothing says which one BigQuery has:
  * `/` and AVG cut the result to whole microseconds toward zero in the one, as BigQuery was seen to do, and keep the nanoseconds in the other. The model permits both
    (`GoogleSql.Core.TwofoldFact.over_two`, `GoogleSql.Core.avgInterval_two`), at every evaluation of AVG anew.
  * DATE, DATETIME or TIMESTAMP plus or minus a finer INTERVAL cuts the INTERVAL in the one and is exact in the other; BigQuery was seen to fail. The model has the failure alone
    (`GoogleSql.Core.IntervalFn.addInterval`). An established verification shows that no such value reaches the operation, so it holds under either mode; a counterexample that rests on the failure is one of the model.
  Together the two allow a failure that neither mode has and BigQuery did not show: `start_ts + (end_ts - start_ts) / 2` where the difference is an odd number of microseconds. Such a counterexample is
  one of the model; computed in whole microseconds (TIMESTAMP_DIFF, DIV, TIMESTAMP_ADD) the middle has one value.
  Every translation and every report says this.
* **Tables at an earlier point in time.** `FOR SYSTEM_TIME AS OF` reads an input table of its own, which the project declares (`GoogleSql.Tree.Past`).
  Proved: such a table has the declared columns of the table it is a version of, stands for one moment of a run,
  and is no version of a logical or materialized view of the pipeline (`Translate.step_versions`).
  A statement that names one table at two points in time, the present included, is none that BigQuery runs: "a single query statement cannot refer to a single table at more than one point
  in time" (the section FOR SYSTEM_TIME AS OF of the query syntax). The documents do not say this of a table that is reached through a view, so such a statement is refused
  (`Translate.step_moments`). Where an operation of the closure writes the table,
  nothing relates the rows of the version to those the operation finds or leaves.
  An outside premise: the moment can be computed and lies inside the time travel window, and what is read was a table then, no view, with these columns
  (`Translate.versionPremise`). Trusted, from the documentation: that one statement reads a table at one point in time only (BigQuery refuses others), that a text without a time zone is a time of America/Los_Angeles
  in this clause unless the script set another zone (this zone is written into the time before it is read: `GoogleSql.Tree.pastExpr`; what stays a constant is written with its zone: `GoogleSql.Tree.read_times`), and that what a table
  held at a fixed moment that has passed does not change.
* **Materialized views.** One inside the closure stands in it twice (`GoogleSql.Core.Stage.cached`): as a table nobody reads, whose errors are
  those of creating and refreshing it, and as a view, which gives a reader the rows of the query on the present tables. Proved: nothing is lost of the
  first (`GoogleSql.Core.Stages.kept_never_fails`), and no materialized view is taken for a table or a logical view (`Translate.step_materialized`). Assumed,
  not proved: that BigQuery answers a query on a materialized view with the rows of its query on the present base tables, wherever they come from (stored,
  computed again, or merged), and that it rewrites a query over the base tables to use the view only where this changes nothing, whatever `max_staleness` says: that
  option concerns only a query that names the view, so a reader that does not name it never gets older rows. This rests on the pages of the BigQuery
  documentation on materialized views (introduction, create, use, manage; read 2026-12-25). Refused inside a closure is a view that may answer with
  older rows, and, because stored and computed rows can differ in ways the model has no place for: the clock, a function of which only facts are
  known, an external call (`Translate.cachedFault?`). This is judged on the query as the SQL has it: where rows of a base table expire with their partitions, every
  reading of the view, and its refresh, may lack the rows that can be gone or have them, each by itself (`Translate.Done.asWritten`). Storing turns a NULL array into an
  empty one and -0.0 into 0.0, and one answer can mix stored and computed rows: in a column that is a FLOAT64 value or an array, each value of each reading may be either
  (`GoogleSql.Tree.Stmt.answered_ev`); such values inside a STRUCT or an array are refused, in a target too (`Translate.cachedFault?_reading`). A target is read once after the run; what that takes for granted is an outside premise
  (`Translate.targetPremise`), and where its declaration permits older rows the premise covers what the same pages permit: stored rows, or stored rows combined with later
  changes, from contents that differ in age between base tables and between partitions, possibly without streamed rows. Such a target is accepted only
  where every such answer is the result on some admissible input (`Translate.cachedFault?_stale`). That dbt's existing object was created from the
  SQL of this artifact is an outside premise too (`Adapter.Dbt.keptPremise`): dbt does not notice an edited text. After a base table is replaced a
  view over it cannot be read. The same pages say so for a table that is deleted and created again (the view must then be created again too); that
  CREATE OR REPLACE TABLE counts as this, also for a base behind a logical view, and that neither a refresh, ALTER nor CREATE IF NOT EXISTS repairs the
  view, was observed (finite, no proof), as was that TRUNCATE, INSERT and ADD COLUMN leave it readable. A view that dbt keeps
  over a table a run replaces is therefore refused (`Adapter.Dbt.kept_over_replaced_unsupported`); Dataform sent CREATE OR REPLACE MATERIALIZED VIEW in every run observed, so a table that
  an operation replaces has its views created again after it: an operation that writes a table a view of the closure reads is accepted only where the view waits for it (`Translate.writeFault?`). That dbt's
  full refresh creates it again was read from its macros; that nothing else replaced a base table is an outside premise.
* **Recursive queries** (WITH RECURSIVE with UNION ALL; `GoogleSql.Tree.Rounds.Ev`, `GoogleSql.Core.Rel.recur`). UNION DISTINCT, WITH
  DEPTH and a recursion inside a recursion are refused, and so is an aggregate, a window function or a table function over the reference of the
  recursion to itself, which the documentation forbids (`GoogleSql.Tree.recursive_plain`). The meaning rests on the documentation: an iteration reads the new rows of the one before it
  only, the recursion ends when an iteration gives no new row, and it fails after reaching 500 iterations. Whether the limit counts
  the base is not documented exactly; the failure is permitted from the first count that can be meant, and certain at the last.
  Assumed, because results of recursive queries are documented to be materialized: a row an iteration computes early
  and drops later is neither read by the next iteration nor seen by the reader of the recursion. A failure on such a row inside the
  iteration that computes it stays possible.
* **External calls.** The answers of external functions are part of the run (`GoogleSql.Core.RunWorld`). Trusted: that the real
  function gives only answers its contract permits, including where the contract says that equal arguments give equal results;
  that a call has no effect on the tables of the closure; and that a failure the contract excludes does not happen.
  The analyzer knows a function called in an expression by the types of its contract and converts the arguments to them, the names of the fields of a STRUCT included. BigQuery does the same for the
  types a function declares, and passes the value unchanged to a parameter of ANY TYPE (observed, one run each: a function that writes its argument as text gives `1` for the INT64 1 and
  `1.0` for the FLOAT64 1, and names the fields as the call does; declared with FLOAT64 it gives `1.0` for both). So the premise of each such contract names the declared types (`Translate.typesAsk`). Trusted: that GoogleSQL converts no typed value between a STRUCT and a type that is none (`GoogleSql.Tree.mayConvert`); a NULL without a type becomes any type.
  The analyzer and the model give the result of a table function the columns of its contract, and nothing else, so that a column the function returns and the contract leaves out is seen by nobody;
  the premise asks for it (`Translate.rowwiseAsk`, `Translate.resultColumnsAsk`), and for the values of the constant arguments, of which a contract states the types (`Translate.constantsAsk`). Where
  contracts of one function differ in the type of an argument, an argument that may have been converted is refused (`GoogleSql.Tree.convertedReasons`); trusted there: that the analyzer converts
  an argument only by a cast around it, in a constant, or inside `STRUCT(…)`, and never makes a constant of type INT64, STRING or BOOL from another one.
  Where the project states no contract for `VECTOR_SEARCH`, two properties are taken from its reference page (`GoogleSql.Core.searchedRule`, `Translate.withSearches`) and trusted like those of a contract: each row pairs a row of either table, and a row of the query table is in at most `top_k`
  rows. Not assumed: that the rows are the nearest ones (a search with a vector index is approximate), a lower number of rows, the distance, equal rows for equal calls, success. The shapes of the calls are read off the answers of the analyzer before the conversion starts, outside `Translate.step`: a shape read wrongly fits no
  call, so that the statement is refused (`GoogleSql.Tree.shapeFits`), and the contract that was used is among the premises and in what identifies the goals.
  `GoogleSql.Core.World.exists_conforming` shows that realizable contracts have a conforming world; whether a contract is weaker or
  stronger than the function, or a requirement in disguise, is judged by people.
* **Validity of the compiled SQL in the real environment.** The analyzer module accepts
  statements BigQuery rejects and the reverse (its feature settings are broader, and a
  real environment has tables, permissions and options the declarations do not show).
  That the compiled SQL of the closure is valid where the pipeline runs is an outside
  premise, stated in every answer of a translation and in every verification report
  (`Translate.sqlValidityStatement`). Errors that depend on the data are not part of it:
  they are in the model.
* **The verification run (E3).** `Verify.verified_run` connects exit code 0 with a
  statement about the SQL of the run, under these premises: the translation handed to the verification is the one
  `Translate.step` delivered; the kernel's answers are right (`Verify.FactsHold`); and the run is one the premises speak about
  (`Verify.Setting`: the input fits the declared schemas, the external calls conform to the contracts, the measured sizes fit), on
  whose input every stated assumption holds. Then every run the resolved trees permit succeeds and satisfies every postcondition
  proposition, and the output columns are the stated ones in number, order, name and type.
  `Verify.verified_core` says that exit code 0 gives all the core demands of an established verification
  (`GoogleSql.Core.Closure.Established`), for every postcondition proposition. Not covered: the columns of the real table, what
  reads them, and a renaming after the SQL. **The fact table is trusted**: it is produced by the verifier
  program through Lean's programming interface — loading the compiled modules of the
  project, asking the kernel, replaying the theorem and what it depends on. Of the axioms only this is trusted: that the program says of each constant of the
  re-checked environment whether it is an axiom and which constants it refers to (`Generator.constantOf`), and writes the list that is made of it into the fact. The list
  is made by `Verify.axiomsFrom`, run as it is: it has every axiom the theorem reaches (`Verify.axiomsFrom_exact`, `Verify.established_reaches`), and there is none if a
  constant is not in the environment; the report then says "not listed", in JSON with `axiomsListed` false. The catalog shows the lists of `Verify.axiomTable`, for which the same is proved (`Verify.axiomTable_exact`). Since E3.5 the large model term the verifier builds (`toExpr`) is **not**
  trusted: the kernel must accept `Program.toTree P = T` for it (`P` is the model with all its cases), and a theorem counts
  only if the kernel type-checks it, through `Verify.certPost_intro` and its siblings,
  as a proof of the certified goal over `T`. Likewise the reading of the requirement
  systems and of the evidence as literals is checked by the kernel against the constants
  (`Spec.systemsTree`, `Spec.evidenceTree`, with `systemsTree_injective` and
  `evidenceTree_injective`; the descriptions for people of a requirement system are not
  read and not in the tree, and the outcome does not depend on them:
  `Verify.outcome_of_systemTree`), the reading of the declared schemas of the external input tables likewise
  (`Verify.schemasTree`, `Verify.schemasTree_injective`), and the data of the contracts the closure
  uses are compared with the constant itself (`Verify.certDeclared`); a certificate the kernel does not accept ends the run as a
  failure (`Verify.certificateFailure`, `Verify.established_certified`). What stays
  trusted of the quoting, exactly: (a) `Verifier.quoteTree`, which writes a tree of
  numbers, texts and lists as a term; (b) that the compiled code computes
  `Program.toTree`, `Spec.systemsTree`, `Spec.evidenceTree` and `Verify.schemasTree` of the values of the run as
  the definitions say; (c) that the constants of statements, assumptions, contracts and schemas are named by
  `Expr.const n []`, and the few fixed applications that put the questions together
  (`Verifier.Kernel.certGoalExpr`, `bridgeExpr`, `certificate`, `sameValue`); (d) that
  the answers of the kernel are carried into the fact table and the certificates
  unchanged. None of this is proved. Also trusted: that the shapes the verifier
  reads from the named statements and assumptions (`Verify.libOf`: target, columns,
  declared tables) are those of the constants; the hash function of the semantics
  digest and that the value built into the tool is the digest of the definitions
  compiled into it; that a file whose first line is the marker line for all the rest of
  it (`Effects.unchanged`, with SHA-256 computed by program code) was not changed by a
  person since Flowtract wrote it (it is replaced without `--overwrite`; a person who
  writes the hash of a changed text into the first line is not told apart); and the premise of the
  standard update statements behind the model of a node. The meaning of a goal is
  stated by `Verify.postGoal`, `Verify.runGoal` and `Verify.satGoal` directly; `Verify.goal_post_iff` and its siblings
  connect it with `Goal.denote`.
* **Counterexamples (E4).** A counterexample is reported when the kernel accepted a
  theorem of the project, through `Verify.certPostRefutes_intro` or
  `Verify.certRunRefutes_intro`, as a proof of the certified refutation over the tree of
  the model of this run and the tree of the data the verifier read from the project's
  constant (`Verify.Entry.refutes`); by `Verify.certPostRefutes_iff` that is the
  refutation for exactly that model and exactly the data the report prints
  (`Verify.confirmed_counterexample`). Trusted, as for proofs: the kernel, the verifier
  code that reads the data constant as a literal and writes its tree as a term
  (`Verifier.Project.counterexample`, `Verifier.quoteTree`), the fixed applications that
  put the question together, and that the answer is carried into the fact table
  unchanged. A wrong reading of the data cannot make the kernel accept the bridge: its
  premise `CX.toTree = C` is checked by the kernel against the constant itself. **Not
  established by any counterexample:** that BigQuery produces the presented run. The
  formal model permits every outcome the documented semantics does not exclude (no
  evaluation order is assumed), and a contract every answer it does not exclude, so a
  run the model permits need not occur on a real system; the reports say so
  (`Verify.counterexampleScope`). Every report lists the answers of external calls the run assumes and says that the
  real function need not give them. Proved (`Verify.confirmed_counterexample_realizable`): for the input of a confirmed
  counterexample there are complete input tables — every declared column — that conform to the declared schemas and whose view through
  the value model is that input; the listed assumptions hold on it, and the **formal model** permits the presented run. Where the data show a result of the
  evaluation as written, the resolved trees permit it as well (`Verify.counterexample_run`). Where the evaluation as written fails, the trees
  permit an error on the same input (`Translate.step_failed`), so normal execution is refuted for the SQL as its trees say it; that this
  error is of the kind and at the place the data show is not proved, because the errors the model notes for a run also contain those
  of an early evaluation. Not proved for a run of the kind `early`: the model may permit more than the trees do.
  This is a statement about the formal model and not about a real environment: the cells
  of the columns outside the value model are values of an abstract type (no value of a
  NUMERIC or GEOGRAPHY is constructed; for a REQUIRED column outside the value model nothing
  more is said than that its cells hold such an abstract content, for which the model has
  no notion of NULL), and no constraint of a real table other than the declared columns,
  their types and the mode REQUIRED of the columns of the value model is a premise unless
  it is a stated assumption. **Proofs and counterexamples speak about the same contents of
  the declared input tables:** what a row of such a table is has one definition
  (`Verify.InputRow`: exactly the columns of the value model, values of their types, no
  NULL in a column declared REQUIRED, no NULL array and no array with a NULL element), which is the schema premise of the goals
  (`Verify.inputsConform`) and, through `Admissible`, what a candidate has to satisfy (the
  report names the columns with a value they cannot hold);
  and the declared input tables of every database a goal speaks about can be written as
  data (`Verify.admissible_data`), and so can the state before the run of every table that keeps its content, its absence and
  a permitted full refresh (`Verify.Program.case_data`). Which rows of the final table stayed, appeared or are gone is computed
  from the data (`Verify.Program.postRefutes_change`); which rows violate the statement is not determined. The assumptions a candidate must satisfy are
  exactly those its goal is stated under: the common assumptions and the individual
  assumptions of the proposition, for normal execution all stated assumptions. Where the
  data of a failing run state a cause (`Verify.NodeCause`), the cause is part of the
  proposition the kernel confirmed (`Verify.Counterexample.CauseHolds`, `Verify.runRefutes_cause`; for data that claim the evaluation as written,
  `Verify.Counterexample.WrittenShows`, `Verify.runRefutes_written`): one place at which
  that run meets the error, never shown to be the only one. **A counterexample to normal execution may not reproduce on
  BigQuery**: the model permits an error of an expression also on a row a condition drops, so a WHERE guard does not discharge
  normal execution; IF, CASE, the `SAFE.` form or a stated assumption on the input do. IF, CASE, COALESCE, AND and OR do not protect a
  subquery or an external call inside them, nor the operand of `IN (SELECT …)`: the model computes these beside the row and permits
  their failure. The documentation does not exclude it; on BigQuery, IN, EXISTS and ARRAY subqueries failed so in a finite number of
  trials, while others (scalar subqueries) did not, which narrows nothing. A run in which such a subquery, call or operand fails
  is therefore never reported as one of the evaluation as written (`Verify.Counterexample.WrittenShows`). Neither is a run in which a check of
  Flowtract's own fails (`GoogleSql.Core.isGuess`: of the computed text of an EXECUTE IMMEDIATE, a number behind LIMIT, the number of turns of a loop):
  there the script itself need not fail. The report says both in place
  (`Verify.droppedRowLimit`). The plain name of an input that several statements read has, in a counterexample, the rows of a reading whose statement
  that run carries out, never of one in a branch that is not taken (`Verify.refutes_names`).
* **The build of the user's Lean project (E3).** The requirement system, the statements,
  the assumptions, the evidence and the proofs are read from compiled modules, and
  nothing of what follows is a definition or a theorem of this specification: it is
  program code of the shell and of the verifier, described in the reports by
  `Verify.trustStatements`. In every run the shell copies the sources — the project
  directory and the directory of every package the manifest of the project names by a
  local path, directly or through another package, without their directories `.lake`,
  `.flowtract` and `.git` — into the build area of Flowtract inside the project
  (`.flowtract/build`), under the lock of that area (a run waits while another run of
  the project is going on, and reads nothing it judges before it has the lock), reads
  them a second time and compares the bytes and what the
  file system says about every file and directory at both readings — which file it is,
  its size, the times of its last change. No link is followed: a link inside these
  directories that leads to a file or a directory ends the run as unusable input (what a
  link leads to can be exchanged without a trace in the copied directory; the
  confirmation review obtained a mixed copy through a junction that a program kept
  pointing at two unchanged directories). What the comparison shows: every file had the
  same bytes, identity, size and times at two readings, and all first readings came
  before all second readings. What it does not show: that no program wrote in between —
  a write through a memory mapping changes neither time of a file on Windows while the
  mapping is open, and on Linux only when the pages are written back, so that a program
  that changes a file through a mapping and changes it back between the readings is not
  seen (the confirmation review obtained a mixed copy in 6 of 30 runs against such a
  program; a stated limit: by the owner's decision inconsistency from ordinary editing is
  prevented, and a complete defence against an outside program that deliberately swaps
  and restores files during a verification is out of scope); a program that sets
  the times of a file back; a file system that does not keep these facts or has another clock
  than the machine. Links at or above the paths the caller names (the project directory,
  the paths of the compiled artifacts) and above the directory of a package named by a
  local path are followed, and the way through them is part of what must be the same:
  under the lock all these paths are resolved in one step before anything is read, the
  entries on the way to each are taken (of a link: which entry it is, its times, its
  target; of any other entry: which entry it is) and taken again after the second
  readings, and a project path that leads elsewhere than when the run began ends the run
  (the second confirmation review: the project directory was resolved before the lock
  was waited for and the artifact path after it, and the artifact options one by one;
  with a link pointed elsewhere in between, runs were established on the proofs of one
  directory and the artifact of another). A way through a link that the shell cannot
  take itself ends the run (until the third confirmation review such a way compared
  equal to itself and nothing was watched). Not seen: a link on the way that is pointed
  elsewhere and pointed back in quick succession between the two looks (measured on
  NTFS by that review: the change time of a junction pointed elsewhere in place follows
  with a lag of up to some hundred milliseconds); a directory on the way that is no
  link and is exchanged by renames for another one and back in step with the readings
  (only which entry it is is compared: the times of the directories above a project
  change all the time). What is looked at before the lock is held only ends a run early.
  Sources that keep changing end the run as unusable input. Then the
  shell has `lake` build the copy (with the
  `lakefile.toml` of the project and of each copied package without the keys of the
  output directories, and a manifest that names the copies; the build directory
  `.lake/build` of the user is neither read nor changed), in two phases — the
  modules of the specification first, the modules of the proofs second —, with a new and
  empty directory as the artifact cache of every `lake` process of the run. So an edit of
  a source during a run changes nothing of that run, and what the run verifies is
  identified in its report by the identification the verifier computes from the compiled
  copy. The compiled Dataform or dbt artifacts are read in the same two passes as the
  sources, with the same stamps, after the lock was taken, so that sources and artifacts
  are those of one moment (until the confirmation review the artifacts were read before
  the lock was waited for, and a run that had waited was established with new proofs
  against an old artifact); `read`, which builds nothing, reads them twice with the same
  stamps. `translate` builds the modules that declare the schemas in the same way,
  so that it never reads a build the user made. Nothing an
  earlier run compiled of the project's own modules or of the modules of a package named
  by a local path is used again (until the eleventh directive a package named by a local
  path was used as found, and one that reads a file while it is elaborated was judged by
  its stale compilation — review R9, N-1): at the start of every
  run, under an exclusive lock held for the whole run, the build directory of the area is
  removed, and these modules are compiled from the copy of their sources in a directory
  of the run that is new, empty and named as no directory of an earlier run was. Used as
  `lake` finds them, and not copied: the packages the manifest names at a fixed revision
  of a repository, and the formal package of Flowtract (a part of the tool; its cold build was measured at 35 s and 158 MB on one
  machine against about 11 s for a whole run, which is why it is not copied; that
  exemption is the implementer's judgement). The name of a package identifies nothing:
  however the project obtains it, every compiled module it loads that has the name of a
  module of the formal package has to have the size and the 64-bit
  hash of the compiled module the loading program was built with, and a package named by a local
  path under the name of the formal package may hold no other module
  (`Generator.Formal.check`, in the verifier and in the model generator; otherwise
  unusable input, `formalPackageNotOfThisTool`). The verifier refuses a loaded module that
  was read neither from the directory of the run nor from one of these places. (From
  E3.5 until the review R8 an area that was, byte for byte, what a run had left was used
  again, by a record of hashes; a specification that reads a file while it is elaborated
  was then judged by its stale compilation, since `lake` does not see such a file, and
  the reuse was given up.) No proof result is taken over either: the kernel is asked
  about every theorem in every run, for the goals of that run. After the first
  phase, before any module of the proofs is compiled, the verifier loads the compiled
  specification and computes an identification (SHA-256) of the declarations it has
  loaded: the roots of the semantics digest, the constant of the requirement systems,
  every statement and assumption the systems name, and every declaration of the project,
  of the formal package and of any other package the project requires that these refer to
  (name, kind, type, body of a definition, constructors — so a change of a definition the
  specification depends on, in whatever package, changes the identification; a
  declaration of the Lean distribution with its name, kind and type;
  proofs of theorems and opaque values are not covered). After the proofs are built, the
  verifier that judges loads the modules a second time, into memory of its own process,
  computes the identification from that loading and ends the run unless it is the one of
  the first phase; it also ends the run if a constant of the goal terms lies outside the
  identification. The verifier refuses a requirement system, a statement or an
  assumption that is not defined in a module of the first phase read from the build area
  (the mere presence of a package the project requires refuses nothing). In addition the shell
  records the SHA-256 of every compiled file read as the specification after the first
  phase and compares the bytes after the proofs are built and after the verifier has
  answered; this is an early look at a file left changed, and the binding does not rest
  on it. The identification binds the judgement to what the first phase gave; it does
  not show that the first phase gave the compilation of the sources. Trusted, and not
  established:
  - **Building runs code of the project with the rights of the caller** — its lakefile,
    and macros, elaborators and commands such as `#eval` in its source files, also in a
    proof file. There is no sandbox, and by the owner's decision of the tenth directive
    Flowtract presupposes a normal development environment: deliberate tampering by an
    outside process, a compromised environment, a tampered tool, formal package or
    toolchain, and malicious code of the project or of a package it requires are a trust
    boundary. Not excluded, and each able to make a run report a
    verification that the sources do not support: a program that is already running when
    the run begins (left by an earlier run, a proof file of an earlier run included, by
    an earlier build or by anything else) and changes compiled files while the first
    phase is built or identified; code of the lakefile or of the specification modules,
    which runs in the first phase; code that replaces the verifier executable (it is
    started again after the second phase), `lake`, the Lean toolchain with its compiled
    modules, or writes the memory of a running program of the run.
  - The identification, the second loading and the comparison are program code of the
    verifier and are proved nowhere: `Verifier.Kernel.loadOwn` relies on the Lean
    runtime reading the second loading of a module into memory of the process and not
    mapping it from the file (it asks the runtime whether a part is memory-mapped and
    goes no further if one is); `Verifier.Facts.identity` computes the identification
    and `Verifier.Facts.uncovered` looks for a constant of the goal terms outside it;
    `Verifier.identityRoots` says where the identification starts. They run in every
    verification; the check scripts ran them on Windows, on Linux and on macOS arm64, a finite
    number of times. On Linux and macOS there is no job object: the shell starts every
    program in a process group of its own and kills the group at a resource limit, at the
    end of the program and at a signal of the terminal or of the session (SIGINT,
    SIGQUIT, SIGTERM, SIGHUP), which a program that left the group survives, and nothing
    is killed when the shell itself is killed outright. A compiler that outlives its run
    writes into the directory of that run, which no later run reads. The code for these
    two systems was written on Windows and afterwards compiled and run, with what the
    review R9 added to it (the group is killed before the ended program is waited for,
    SIGQUIT, a signal that arrives while a program is being started), under Linux (WSL2)
    and on macOS arm64 by the check scripts: a finite number of runs. The section
    `signals` of scripts/check_verify.py sends SIGINT, SIGTERM, SIGQUIT and SIGHUP to a
    run that is building, lets another run reach its time limit, and finds none of the
    programs the run started afterwards; the fallback order and a signal that arrives
    exactly while a program is being started are exercised by no case.
  - The comparison of bytes is made by the shell; it is a check of the implementation
    and is proved nowhere. That the artifact cache takes no part rests on how the pinned
    version of `lake` reads its settings.
  - `lake` and the Lean compiler: that the compiled files of the first phase are the
    compilation of source files, and of the files a reader takes for the sources of the
    project (the lakefile decides which files are compiled; of it only the keys of the
    output directories are taken out and, for the project, the directory of the fetched
    packages is set), and — for the packages that are used as found, whose
    compiled modules are used again — that `lake` builds a module again whenever its
    source or what it imports changed (its trace files; `lake` does not see a file that a
    source reads while it is elaborated). The copying of the sources and its comparison,
    the manifest of the copy, the clearing of the area, the naming of the
    directory of a run and the lock are program code of the shell, proved nowhere. The
    lock holds between runs of Flowtract only. Not covered by the copy: a file outside
    the project directory and outside the copied packages that a lakefile names as a
    source or that a source reads by a path that leaves its package; the file
    `.lake/package-overrides.json` of the project, in whose place the copy has one that Flowtract
    writes from the manifest, so that the packages are those of the manifest.
  - **The compiled modules of the packages at a fixed revision and of the formal
    package are taken as found** — the packages the manifest names with a revision of a
    repository (Mathlib among them; before `lake` is started the shell reads from the files of
    its repository that it is one of its own at the revision of the manifest, and asks `git`,
    where it can be started, whether that is the repository it works on there; `lake` is told
    where they are and fetches none, and it is given no program to download with, so that the
    compiled release a package asks for in its own lakefile is not downloaded either; local changes of the checkout are not looked for) and the formal package of Flowtract: they are
    the files `lake` resolves for the project, are built by `lake` in their own
    directories when it finds them out of date and otherwise not at all. The bytes of the
    modules of a package at a fixed revision are compared with nothing. The modules of the
    formal package, when the project names it by a local path, are compared with the ones
    the tool was built with, by the size and a 64-bit hash of each compiled file the
    project loads (the hash of the Lean runtime, not a cryptographic one; program code,
    proved nowhere; the file is read again after it was loaded; a file constructed to
    have the same size and hash is not found; not made for a formal package obtained at
    a fixed revision). How a package was fetched and built is outside Flowtract. Checked of
    them: the declarations the semantics digest covers, against the tool; every
    declaration a theorem or a goal refers to, again by the kernel, with the audit of the
    axioms over everything the theorem reaches (an axiom a package declares is not among
    the permitted three and makes the proof not accepted); those of their declarations
    that the specification and the proof goals refer to, by the identification, from the
    first phase on. **Not detected: a compiled module of a package at a fixed revision that was
    altered before the run, unless a declaration covered by the digest or by the
    identification of the requirement system differs. Such a module can change what the
    source files of the project mean when they are compiled** (an added macro, notation,
    elaborator, instance or coercion), with every covered declaration unchanged. The same
    holds for what a package does by design: the notations, instances and tactics of a
    package the specification imports take part in what the source text of a requirement
    means; what is identified and judged is the compiled declaration.
  - The Lean distribution: the version and the source revision written in its compiled
    files are compared with those of the Lean the tool was built with; its content is
    not hashed.
* **The hand-over.** The text of the input document of `flowtract-translate` is scanned
  for objects with a repeated key before it is parsed, and its objects are checked for
  members the protocol does not name; this is transport code of the executable, not a
  definition of the specification, and not proved. The part that carries the artifacts
  is checked as `flowtract-read` checks it. An answer of the analyzer is matched with its
  request by the identifier the shell returns with it: the content of an answer names
  neither the SQL text nor the catalog of its request, so that the shell pairs requests
  and answers correctly is assumed (`Flowtract.Translate`, "What is checked about the
  exchange").
* **Identity of the declared schemas.** `Translate.step` computes the digest of the
  declared schemas from the declarations it read (the bytes of the document
  `Schema.toJson` writes) and refuses a hand-over that claims another. The step does not see
  the project. The verifier reads the constant again, requires the same digest, and the kernel
  confirms that what was read is what the constant says; every input table of the translation has
  to be the one declaration of that table in it, with the expiration that other declarations of the same rows state
  (`Verify.declaredInputs`, `Verify.verified_schemas`); what the step delivers always is (`Verify.deliverable_of_step`).
  A mismatch ends the run as a failure (5). `check --artifact proof` and `instruct --task prove` go
  through the same certificate. Still trusted there: `quoteTree` and the compiled code that computes
  the tree, and that the constant is named by its name. `translate`, `assess` and `docs --results`
  (which compares the schemas with those of a saved result) ask no kernel: that what they deliver rests on
  the schemas (and the data of the contracts) the project declares is trusted to the reading
  (`Generator.Schemas`, `Generator.Contracts`); none of them establishes a verification.
* **Resource limits of `translate`.** `Translate.proceed?` states the limits of the run
  and the end of a run a limit stops; stopping the started programs and the analyzer at
  the limit is done by the shell and is not proved. The memory of the analyzer module is
  the fixed limit of the pinned runtime, not the requested one; the memory of the shell
  itself is not bounded by the option.
* **Rounds of the translation.** Every `need` of `Translate.step` states an upper bound of the further rounds, which falls
  with every answer (`Translate.rounds_fall`). Trusted: that the shell hands every answer to the next step; it treats a bound
  that did not fall as a failure of the tool.
* **The diagnosis (`flowtract assess`).** What it says of a target rests on the boundaries of
  the conversion above: "within the range" is the conversion itself (`Assess.attempt_eq`).
  Trusted besides: that the shell carries the requests, the answers and the output of
  `flowtract-translate --assess` unchanged. Not proved: that the walk over a refused statement
  finds every further obstacle (it lists all that the conversion states,
  `Assess.analysed_reasons`), and what the words of a statement the analyzer rejects mean (the
  basis `syntaxOnly`), and that the obstacles seen after a provisional declaration of an unknown
  function (basis `provisional`) are those of the statement with the real function; for a function whose result type a statement
  of the project writes (basis `statedType`), that this type was read rightly (`Provisional.madeIn`). None of
  these can put a target within the range.
* **The compiled modules a release carries (`flowtract init`, `flowtract upgrade --apply yes`).** A release holds the
  compiled modules of the formal package a verification reads, and both operations place them where `lake` keeps what
  it compiled for the package (`Setup.placement`). `lake` uses such a module when its record names the hash of the
  source, options, toolchain and imports it finds, and unpacks it without compiling; it does not compile it to compare.
  So **that these modules are what the published source compiles to is no longer re-derived on the user's computer** at
  the first run, as it was while every project compiled them; it rests on the build of the release, like the programs of
  the release itself, which were compiled from the same modules. Unchanged, in every run: every loaded module of the
  package has the size and the 64-bit hash of the one the verifier was built with (`Generator.Formal.check`; not a
  cryptographic hash), the semantics digest is computed from what was loaded and compared with the tool's, the kernel
  checks again every declaration a theorem or a goal refers to, and the axioms are collected. A file damaged on the way is found
  when it is placed, by the digest the file VERSION of the release states (computed by the shell); one damaged later, by the build or, for what the
  verification loads (the `.olean` files), by that comparison; a changed file no verification reads is not found. Anyone can derive the
  modules again: remove `.lake/packages/flowtract-formal/.lake/build` of a project and run `lake build` there — `lake`
  then compiles the package from the source at its tag —, and the next `flowtract verify` accepts them only if they are,
  by size and hash, the modules the tool was built with. The shell copies them under another name and renames that when
  all are there; that it looks at the paths and moves the directories as `Setup` says is trusted.
* **The toolchain (`flowtract setup`).** `Provision` proves what follows from the facts and from the steps as
  modelled. Trusted: that the shell finds the facts as they are (a toolchain is ready if the `lean` and the
  `lake` in its directory start and answer with its version; another damaged file is not seen), that a directory
  with the mark of `setup`, or an empty one, was made by `setup`, that elan, curl, the unpacking and the file
  operations do what `Provision.Step.run` says, that nothing else changes the two directories between the
  look under the lock and the removal, and that the SHA-256 written in `Provision.archive` are those of the
  archives the publisher of Lean made. Where elan fetches, Flowtract compares no SHA-256.
* **The Lean rendering.** That the Lean source of `Delivered.render` elaborates to the
  model it was rendered from is checked by building the rendering of the fixture, not
  proved.

## The run of a pipeline, from the artifact to the tables (`Flowtract.Whole`)

`Whole.one_table_verified` connects an established verification with what is in the warehouse after a run, for a Dataform table that one query makes anew from external inputs. For every other pipeline no such theorem exists yet, and what stands above is trusted without a connection.
What it supposes of the outside is written as definitions, so that it can be read and judged:

* `Whole.Sent`: which texts the tool sends for an entry of the artifact. Not covered: the first job that writes to a dataset that does not exist, which the tool wraps in a block that creates the dataset.
* `Whole.Spoken`: that the official analyzer reads a text as BigQuery does. What its answer says is a parameter of the theorem (`Says`). `Whole.one_table_established` takes for it `Whole.saidBy`, which is written in the official names of the resolved AST: proved is that one answer says one query of this kind and that it is the one Flowtract reads. The relation is not free of the reader. What an answer does not say (the body beside a grouping, the key arguments of an aggregate, the
  inner type of a cast) has to be what the definitions of the reader make of the rest (`GoogleSql.Tree.Stmt.Written`), and some definitions about the text of the statement are shared (head of `GoogleSql/Tree/Say/Anew.lean`).
  For a script the answers of the analyzer to its statements are known (`Whole.Heard`, `Whole.step_scripts_heard`), and what they say of it is a second parameter (`Writes`). **Open:** nothing is given for it yet, and a relation that never holds would make the trust empty for scripts, so no theorem about a script with branches or variables goes back to the text the tool sends.
* `Whole.jobs_chain`: the jobs of a node, in the record of a run, are its written jobs one after the other, where every act of them is a statement. A job that fails, breaks off or never ends is met by a failure of what was read (`GoogleSql.Tree.Reference.jobs_permit`), if what was read has a form of `Told` or `Matched` and the jobs are joined by `Between`; that what is delivered has them is not proved. **Open** is what is left, `Whole.ChainAstray`:
  a statement that writes a name under which a view or another kind of object stands (excluded where the name is free of them at the start and no other node writes it: `Whole.clash_none`), and a place without a meaning (excluded for accepted queries and expressions that call no function the job sees, where their tables can be read: `Whole.query_speaks`, `Whole.eval_speaks`, `Whole.create_speaks`; that they can be read at every moment of a delivered node is not proved).
* **The scans the reader writes, in a whole query.** `Translate.read_means`: a query that was read permits every result of its meaning without the bodies the reader wrote (`GoogleSql.Tree.Meant.Scan.Ev`), wherever they stand and however they are nested: GROUP BY,
  DISTINCT, the set operations, PIVOT, PARTITION BY, GROUPING SETS, a condition on UNNEST, WITH expressions. It rests on the theorems of one scan (`keyedAggregate_all`, `keyedSet_all`, `keyedPivot_all`, `keyedWindows_all`, `grouping_all`, `arrayOn_all`, `withExpr_read`).
  **Open**, relied on today: a statement in which a join with an item that may be computed again was rewritten (of one such join: `againJoin_all`); the meaning of a past version of a table, for which the body is taken; that a subquery inside a WITH expression in an argument
  of IF and the like may fail for a row that does not need it. The meaning without the bodies speaks only where the columns that are read have a value (`ReadsValued`, `PartsValued`, `Params`; over a converted input whose plan meets no error every row has one: `Exact.converted`).
* **Open: from the copy of a statement of a script to what it does.** A statement that is read is the only copy its answer says, the meanings of default values aside (`GoogleSql.Tree.raw_says`, `raw_only`). For INSERT, UPDATE, DELETE, MERGE and TRUNCATE what the reader makes of the copy is the one change the
  copy describes, stated without the reader's definitions (`GoogleSql.Tree.Change.Does`, `item_change`), given the default values that are known of the table; so it is for CREATE TABLE, DROP TABLE and ASSERT (`Change.Makes`, `item_makes`), relative to one meaning for each copy of a default value; the later statements see the new table with the columns and the limits (NOT NULL, length, precision) that were declared. What else they know of it
  (default values, partitions, clustering, a demanded partition filter, expiry) is what the copy and the source of LIKE, COPY or CLONE say (`Change.Behind`, `item_leaves`; for declared keys `commands_added` and `item_keysLeft`), the limits of a column are those its marks say (`Change.LimitSaid`, `columnLimit_said`),
  and a default value means the written expression with any moment for the current time (`Change.DefaultSaid`, `default_said`). An ALTER TABLE that changes columns does what is written, of a table seen before (`Change.Alter`, `item_alters`), and DECLARE and SET give the variables the values of the query of the answer (`item_sets`, `item_declares`, `item_declares_null`).
  These statements share definitions with the reader, and an error there is not noticed by them: `Limit.rounded` and `sourceWith` (`Does`), `Limit.rounded`, `pathName`, `likeWritten`, `Schema.reservedName` and `Scan.only` (`Makes`), `roundingOf`, `nowKinds`, `Core.isZone`, the reading of the constant of an option and `RawTable.steady` (`LimitSaid`, `DefaultSaid`, `Behind`), `sameName` (`Alter`), `Stmt.nullAt` (`Fills`).
  Relied on today without a theorem: that the query of a DECLARE or a SET has columns with different numbers and types with a meaning (`Change.Laid`); the text `SELECT CAST(e AS T), (e)` that asks for the value of a written `SET x = e`; that the cast to the length or the precision of the column, which the analyzer adds to a default value, may be taken off (`Expr.asWritten`; observed a finite number of times);
  ALTER TABLE of a table that was not seen before; options that a statement gives to a table or a column, where they are passed over.
  The same holds of the statements Flowtract writes itself for a contract that fills a table.
* `Whole.Lawful`: the surroundings of a run — what functions mean, that a statement sees the rows of a table whose content is settled, that rows go by age only where a node declares it, that the tool found what was there.
* `Whole.Departure`: what an ordinary run does not do. None of it is trusted not to happen; a printed premise has to exclude it (`Whole.concerned_printed`). For whom a premise is printed rests in one place on trust: that a call of a function does not use the default time zone is taken from the table made from the pages of the GoogleSQL reference (`GoogleSql.Tree.zoneTable`),
  as said above under the default time zone.
* **Open work, no settled boundary: what the statement of the whole run leaves out.** That every part of what is accepted has at least one outcome, whatever the inputs hold, is proved for the queries (`Whole.step_whole`) and for the statements of a script before they are turned
  into queries (`Whole.step_statement_whole`), with variables read from tables, calls of the script's functions replaced by the bodies and branches written as conditions. No theorem says it of the bodies themselves, for all values of the arguments (`GoogleSql.Tree.FunDef.Whole`). And a sentence could be missing from a report: that a premise without a departure of its own (operations, statements passed over, versions, materialized views, staleness) is printed when it is needed; that the premises on a retry, on the scratch table and on hidden rows are printed for nodes
  that do not rebuild their table; that something is said of what stands under the name of a dbt table at the start (a materialized view, an external table, a snapshot), and of a dbt view over such an object in a full refresh. The items 1, 2, 5 and 11 of `docs/whole-run-design.md`, "Open in the statement", have the way out of each.
* **Open work, no settled boundary: tests.** An established verification relies today on these tests of Flowtract itself, for which no theorem exists yet: which rows can differ when they are computed again, and which are read several times (`GoogleSql.Tree.WrittenForm.again`); that `GoogleSql.Core.BuiltinFn.restsOn` names every function that
  uses a key; that a statement in which none of the places looked at depends on the default time zone (`Whole.ZoneFree`) gives the same in every zone; behind `SET @@time_zone`, whether a constant or a cast names its zone (`GoogleSql.Tree.literalDepends`, `castDepends`, `structDepends`). A mistake there would mean a premise missing from a
  report. The way out of each is in `docs/whole-run-design.md`, "Open in the statement".
* `Whole.Setup.Behind`: whoever reads the table afterwards reads it when every node has ended, and finds there what the record of the run says stands at that moment.
-/

namespace Flowtract

variable {I S : Type}

def EngineConformance (real model : Semantics I S) : Prop := ∀ i o, real i o → model i o

def EngineLiveness (real : Semantics I S) (adm : I → Prop) : Prop :=
  ∀ i, adm i → ∃ o, real i o

/-- 題名: 形式モデルが元の SQL の意味で許される結果をすべて含み、実エンジンがその意味に従うなら、形式モデルについて証明した事後条件は実エンジンの成功した結果にも成り立つ

Partial correctness transfers from the model to the real engine through the proved
preservation (`model` permits all that `src` permits) and the external conformance obligation. -/
theorem endToEnd_partial {src model real : Semantics I S} (hl : EngineConformance src model)
    (hconf : EngineConformance real src) (c : Contract I S)
    (hproof : PartialCorrect model c) : PartialCorrect real c := by
  intro i s ha hr
  exact hproof i s ha (hl i _ (hconf i _ hr))

/-- 題名: 形式モデルが元の SQL の意味で許される結果をすべて含み、実エンジンがその意味に従い前提を満たす入力で必ず結果を返すなら、形式モデルについて証明した成功の保証は実エンジンにも成り立つ -/
theorem endToEnd_total {src model real : Semantics I S} (hl : EngineConformance src model)
    (hconf : EngineConformance real src) (c : Contract I S)
    (hlive : EngineLiveness real c.admissible)
    (hproof : TotalSuccess model c) : TotalSuccess real c := by
  intro i ha
  have toModel : ∀ o, real i o → model i o := fun o ho => hl i o (hconf i o ho)
  obtain ⟨o, ho⟩ := hlive i ha
  obtain ⟨s, rfl⟩ := (hproof i ha).2 o (toModel o ho)
  exact ⟨⟨s, ho⟩, fun o' ho' => (hproof i ha).2 o' (toModel o' ho')⟩

end Flowtract
