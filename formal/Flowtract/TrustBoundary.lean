import Flowtract.GoogleSql.Lowering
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
The update method declared in the artifact is extracted and mapped to the update of the
common formal model. The SQL a framework actually sends (the `INSERT`, `MERGE`,
`CREATE OR REPLACE` it generates) is used only during the development of Flowtract, for
comparison; obtaining or submitting it is never a condition of using the product, and
there is no verification mode that takes it as an input. `CREATE OR REPLACE TABLE … AS`,
`INSERT … SELECT` and `MERGE` by key have a formal semantics of their own since E2
(`GoogleSql.Dml`), with theorems of equivalence with the corresponding update of the model
under stated hypotheses (`GoogleSql.DmlEquiv`); no product path uses them, because the product
refuses every closure with an incremental node. **Such an equivalence proof does not
show that the framework in fact generates that DML**: that it does
stays a trust boundary, supported only by finite comparisons with real runs.

**User-defined functions of BigQuery** (same directive) are a different thing from the
macros that generate SQL. Nothing is implemented for them: a call of a function without
an entry in the registry of functions (`GoogleSql.Registry`) has no meaning and is
unsupported, and its meaning is never guessed. The design that is allowed, not built: a
function whose definition can be obtained and formalized is verified with that
definition; otherwise what is required of it is an assumption stated in Lean — the place
where it would attach is the meaning of a registry entry, which is already a relation on
argument values (`GoogleSql.FnSem`), with the property stated like any other outside
assumption and reported as needing outside confirmation. Without the needed meaning no
verification is established.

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
                           dbt / Dataform tests and assertions). What is required of an
                           external table, an external function or an external process is
                           written in exactly this way, as an assumption stated in Lean;
                           there is no separate mechanism per kind of external thing.
                           Stating an assumption never makes an SQL construct without
                           formal semantics verifiable: the supported range is decided by
                           the formal semantics alone (`unsupported_closure_rejected`,
                           `unsupported_kind_rejected`).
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
  every run); the concrete goals a run of `verify` checks proofs against
  (`Verify.postGoal`, `Verify.successGoal`, `Verify.runGoal`, `Verify.satGoal`), their
  certified forms (`Verify.certPost`, `certSuccess`, `certRun`, `certSat`) and the trees
  of the reading (`Spec.systemsTree`, `Spec.evidenceTree`) are roots. The conversion from SQL to the formal model is among the roots as
  far as it is a Lean definition (`Translate.step`, `Translate.Translation.render`). **Not
  reachable from the roots:** the analyzer module itself (identified only by the digest
  pinned in `GoogleSql.Analyzer.pinned`). `Checkers.resolve` / `Elab.resolve` is still an argument
  of `Goal.denote`; in a run of `verify` it is built from the translation
  `Translate.step` delivered in that run (`Verify.modelOf`, `Verify.checkers`).
  The computation over a real environment is program code of the verifier since E3
  (formal/Verifier/Digest.lean; the implementer's work, not approved): the value of the
  tool is computed when the verifier is compiled, the value of the project at every run,
  and `verify` compares the two. Trusted and not proved: that code, the hash function,
  and that the value built into the tool is the digest of the definitions compiled into
  it. The examples of this specification use an obviously fictional value.
* Reading the Lean specification faithfully: `Checkers.spec` reads, from the
  specification text given as input and identified by its digest, what that text states
  for the target: the propositions to verify, the stated assumptions, the conditions
  without a formal proposition. The verification compares the request with what this
  reader returns
  (`VerifyValid.specification`, `spec_difference_rejected`, `verify_covers_read_spec`);
  that the reader returns what the text says, and that the text is the one its digest
  names, is not established by Lean. The reader reads the input of the run; it is not a
  store of specifications.
* Composition: the real pipeline run is the sequential composition of real node runs
  with atomic writes (`Pipeline.RunDag`); per-node conformance then lifts
  (`Pipeline.dagSem_mono`). Of the incremental updates, append and merge by key have
  a formal meaning (`Pipeline.nodeSem`, `Pipeline.Updated`); that the statements Dataform /
  dbt generate for them (`INSERT`, `MERGE`, `CREATE OR REPLACE TABLE … AS`) behave in
  BigQuery as that meaning says — NULL keys matching nothing, the failure when several
  source rows match one row, no partial write, the table's state read before the write —
  is not established by Lean. For the examined tool versions the statements and the
  resulting tables were compared with real runs on a BigQuery development project (NULL
  keys, duplicate source rows, a failing single statement leaving the table unchanged);
  that is a finite comparison, not a proof, and it did not cover multi-statement scripts
  or the atomicity of `CREATE OR REPLACE TABLE … AS`. Every other update method is UNSUPPORTED
  (`Pipeline.UpdateMethod.other`), and so are partial writes.
* Evaluation order of AND / OR: no evaluation order is assumed (owner decision of the
  ninth directive). The documentation of BigQuery guarantees the three-valued truth
  table and says only that the order of the operands may change and that an evaluation
  may be skipped when it is unnecessary; it does not bound what "unnecessary" means. The
  rule of the model (`GoogleSql.Conn.Out`; its policy and the observations are in the module
  text of `Flowtract.GoogleSql.CoreFns`) permits the error of an operand, the deciding value
  alone, and NULL when one operand is NULL and the other fails. The last was observed on
  real BigQuery for AND (`WHERE keep AND ABS(x) = 1` with `keep` NULL on the failing
  rows succeeded) and, under a negation, for OR (`WHERE NOT (p OR ABS(x) = 1)` with `p`
  NULL succeeded): without it the model would exclude runs that happen. These are a
  finite number of observations of one development environment, not a proof. That
  BigQuery never yields a result outside this rule is not established and cannot be read
  from the documentation: an engine that skips an evaluation by reasoning about a whole
  expression (a row dropped for `e AND NOT e` without the error of `e`), a non-deciding
  value next to an error, or a rewriting that no evaluation of the expression explains
  would be outside it. A statement about successful runs is only as strong as this rule
  is wide.
* Column order of an incremental query: the formal model matches the columns of the result
  of the incremental query to the columns of the table **by position** (`Pipeline.Updated`
  appends the rows as they are; the merge keys are positions), while the `INSERT` and
  `MERGE` statements Dataform / dbt generate match **by column name**. The type check
  (`Pipeline.incrementalTyped`, and `Pipeline.refreshTyped` for a full-refresh query of
  its own) sees only the sequence of column types, so two columns of the same type in a
  different order pass it. The conservative rule (implementer's judgement, not approved;
  open for E2): the output columns of the incremental query and of a full-refresh query
  must equal the expected columns of the table (`Pipeline.ExpectedTable`) in names, order
  and types, and anything else is unsupported. The comparison of names is **not built**:
  the names of the output columns of a query are known only after the SQL is parsed
  (phase E2), the reading of the artifacts (E1) does not look at columns, and the
  extraction carries no field for it. E2 and E3 did not build it: the product refuses
  every closure with an incremental node. It has to be built with the translation of
  incremental nodes, before they are accepted by the product.
* State before the run: that the table the real run starts from is the state the proof
  goal quantifies over (present or absent) is not established by Lean. A proof under an
  assumption about that state says nothing about whether the state in fact satisfies it
  (`Pipeline.invariant_after_runs`).
* **Schema of the existing table of an incremental node** (owner decision 2026-12-13,
  seventh directive). The model types the state before the run with the output schema of
  the node's creation query. Which table must have which schema is derived
  (`Pipeline.expectedTables`, `expectedTables_derived`) and carried by the verification
  report (`Report.expectedTables`, `OutsidePremise.existingSchema`). **That the real table
  has that schema is an outside confirmation**: Flowtract reads no warehouse, compares no
  actual schema and never says it did. A table changed outside the model (a column added
  by hand, by `on_schema_change`, by another tool) is not the state the proofs speak
  about. **Today this premise is report content only**: it is not a hypothesis of any
  generated proof goal (`Verification.genGoal` does not mention `Pipeline.PreConforms`),
  so no proof uses it; it is a premise about the fidelity of the model — the model gives
  the existing table the columns of the creation query — that the report names. Whether
  the generated goal is to get the shape hypothesis is an open item for the owner. The
  premise is about shape only (`Pipeline.PreConforms`): it gives no property of the rows.
  For one well-typed node whose queries are in the exact fragment and for one run whose
  input has the schemas of the catalogue (a hypothesis of the theorem, not a result), the
  table after the run has the expected schema again (`Pipeline.exactNode_keeps_schema`,
  which derives the schema of the query results from the soundness of the typing). **Not
  proved:** that this holds along repeated runs or for the whole closure (that the
  outputs of upstream nodes conform to the catalogue of the next node) — the theorem has
  to be used run by run, with the conformance of each input shown separately —, the
  connection between the list of expected tables (`expectedTables_derived`) and this
  theorem, and anything outside the exact fragment. If the
  closure is not well typed the expected tables are "not available", never a partial
  list (`Pipeline.expectedTables_available_iff`). Column names are part of the expected
  table but are "not provided" until the SQL analysis delivers them. There is no product
  output of the list: `verify` (E3) refuses every closure with an incremental node, and
  the column names E2 derives for a translated node (`GoogleSql.Resolved.derivedColumns`) are not
  connected to the expected tables.
* Catalog conformance: that the real input tables have the schemas of the catalog the
  type check of the closure uses (`Checkers.catalog`) is not established by Lean.
* Reading of compiled artifacts (`Flowtract.Adapter`, phase E1). The reading rules
  (`Adapter.Dataform.read`, `Adapter.Dbt.read`) and the whole judgement of the operation
  `read` (`Adapter.readAnswer`) are definitions of this specification over a JSON value
  and are run as they are. Lean establishes that every entry of the sections the rules
  read is read, a table / node with its queries, its declared dependencies and its
  declaration of the update as written (`Dataform.table_read`, `Dataform.actions_read`,
  `Dbt.node_read`, `Dbt.entries_read`), that an unknown key and a used feature without
  formal meaning — also inside the objects of a node — are reported and make the node
  unsupported (`classify_unknown`, `classify_feature`, `classifyAt_unknown`,
  `unsupported_node_rejected`), that a missing incremental query is never filled in
  (`incomplete_incremental_rejected`, `Dbt.incremental_without_result_missing`), that
  a table compiled at run time is carried as an unsupported node and a model whose
  full-refresh query was not given is not read as an incremental node, both without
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
    object: two dbt compile results must list the entries of every section and the
    declared columns of every node in the same order (`Dbt.orderProblems`; otherwise
    unusable input). The answer is the format `flowtract-read-output/2`. A value that
    differs from a default is reported as a feature that is used (the rejecting side);
  - **what else writes a table** (owner decision 2026-12-13, seventh directive). The
    closure of a target follows the declared dependencies of the tables' own definitions.
    Statements of actions that are not dependencies of a table — a Dataform operation, a
    dbt hook or operation, statements another node runs before or after its query —
    another project, or a manual change can write that table. **That nothing outside the
    closure interferes with the tables of the closure is a stated outside premise**
    (`Adapter.outsidePremises`, `OutsidePremise.noInterference` in the verification
    report); a target is never refused for the mere presence of such actions. What can be
    detected stays listed as information: for a named target every node outside the
    closure that is not a supported node (`Adapter.outsideUnanalysed`,
    `outsideUnanalysed_complete`; `Report.outsideWriters`). That list says what was not
    analysed, not what writes, and it is not complete as a list of writers: statements
    executed by `run_query` / `statement` calls of a macro while a model is rendered or
    run, and `dbt run-operation`, are in **no** list of nodes of the artifact. An
    unsupported write that is part of the processing of a node **of the closure itself**
    (statements before or after its query, its hooks) is a declared feature without
    formal meaning of that node and makes the target unsupported
    (`Dataform.table_unknown_or_feature_unsupported`,
    `Dbt.model_unknown_or_feature_unsupported`, `declared_unsupported_rejected`). The
    `on-run-start` / `on-run-end` hooks of dbt are processing outside the closure, and
    that they do not interfere is an outside confirmation (owner decision 2026-12-13,
    eighth directive). A real
    dbt artifact with `on-run-start` / `on-run-end` hooks was examined (dbt-core 1.12.8 on
    Windows): the hooks are nodes of resource type `operation`, and their `compiled_path`
    is written with a `.` segment, which the comparison with the compiled files
    normalises (`Dbt.normalPath`: separators and `.` segments only; `..` is never
    resolved). The form of that path on Linux or macOS was not examined;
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
    which is a judgement for versions other than the examined one). Every other argument is not
    examined; the table is the implementer's judgement from the documented meaning of the
    flags, not tried against a real dbt;
  - **full refresh in dbt** (owner decision 2026-12-13, seventh directive). dbt renders a
    model again under the full-refresh flag, so there are three renderings: first creation
    (no flag, table absent), incremental run (no flag, table present), explicit full
    refresh (flag). The query of the explicit full refresh is read from a third compile
    result (`--compiled-full-refresh`), which is required for every incremental model
    whose full refresh is allowed (`Dbt.nodeKind`,
    `Dbt.incremental_without_refresh_missing`) and is a component of its own of the
    node (`Pipeline.Incremental.refresh`, `Pipeline.nodeSem`). **Checked:** that the third
    result records the flag and the other two do not (`args.full_refresh`,
    `Dbt.wrong_role_unusable`), that the results are different invocations and agree in
    everything but times and what a rendering determines, and — when the third result is
    given — that no table or view changes its code under the flag and that a model
    declared never to be rebuilt has, under the flag, its creation or its incremental
    code (`Dbt.flagDependence`). **Exactly what the comparison of two results leaves
    out** (`Dbt.withoutRendering`, `Dbt.comparable`): `created_at` of every entry; and,
    for the nodes whose compiled code is not compared — incremental models in every
    comparison, every node in the comparison with the third result — `compiled_code` and
    `depends_on.macros` (the list of the macros a rendering actually called, which
    differs between renderings; no reading rule uses it). `depends_on.macros` is left out
    only where the compiled code is left out too; for every other node both are compared.
    **The flag reaches every model.** dbt passes `flags.FULL_REFRESH` to the body of
    every model, not only of incremental ones, and the formal model has one query for a
    table or view and no full-refresh run for a model declared never to be rebuilt. So
    "the SQL does not depend on the full-refresh request of a run" is an outside premise
    (`Adapter.outsidePremises`), with per-node warnings (`Dbt.flagWarnings`): **without a
    third result nothing is compared**, and every table, every view and every model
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
    overrides the declaration of a model is outside the model. `full_refresh: true`
    (always rebuilt; the incremental query never runs) is outside the supported range —
    the implementer's judgement, not approved. For Dataform the compile result does not
    depend on the run flag, and a full refresh runs the creation query;
  - the tables of keys: that a key classified as "no effect" does not change what a node
    does, and that the listed default values mean "not used". They are the implementer's
    judgement from the artifacts of Dataform core 3.2.1, dbt-core 1.12.8 and dbt-bigquery
    1.12.5; some keys that were not in those artifacts are classified from their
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
  - for dbt: which compile result was compiled in the creation state and which in the
    incremental state is the caller's statement; the artifacts do not record the state of
    the warehouse. Two results given the wrong way round, or a second one that was
    compiled separately but not in the incremental state, cannot be told apart from the
    right ones. Checked is only that the results are different invocations, that the
    recorded full-refresh flag fits the role (`Dbt.wrong_role_unusable`) and that they
    agree in everything but the times, the invocation and the compiled code
    (`Dbt.pairProblems`). For a named target the report lists the incremental models of
    the closure whose creation and incremental code are the same
    (`TargetReport.sameBranches`) and the message says so; the exit code stays 0: the
    same code in both is allowed (owner decision 2026-12-13, seventh directive), it is
    legitimate for a model without an `is_incremental()` branch. Environment variables,
    the profile, results of macros that query the warehouse while compiling, and the
    version and behaviour flags of dbt-bigquery are not in the artifacts;
  - the mapping from the declared update to an update of the model
    (`Adapter.dataformUpdate`, `Adapter.dbtUpdate`): it was written from the source of the
    Dataform CLI and the macros of dbt-bigquery. For the examined versions (Dataform core
    3.2.1, dbt-core 1.12.8 with dbt-bigquery 1.12.5) the generated statements and the
    resulting tables were compared with real runs on a BigQuery development project and
    agreed with the rule; that is a finite comparison of the cases that were run, not a
    proof, and other versions were not compared. Not observed: failures inside
    multi-statement scripts, managed services. The tools match the columns of the
    incremental query to the existing table **by name**, the model by position: that the
    two agree, that the key columns the rule names (kept as written, case included) are
    the key positions of the resolved definition (`DeclaredUpdate.Agrees`), and the
    resolution of a written name to a column are checked when the SQL is analysed (E2),
    not in E1. A run that overrides the declaration (Dataform `--override-protected`;
    `--full-refresh` on a `protected` table still runs the incremental statement) is
    outside the model;
  - declared dependencies: they are what the artifact lists. dbt computes them with the
    creation branch (they can miss a `source()` used only in the incremental branch and
    never contain the model's own table). E1 neither repairs nor checks this; the
    references of the SQL are checked against them when the SQL is analysed;
  - the digest of a node's definition: SHA-256 of `Definition.canonical`. That the
    canonical text determines the definition, and the hash, are not established by Lean.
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
* The catalog page (HTML). No definition of this specification describes how the page is
  assembled or drawn, and nothing about it is proved. What the product does: the catalog
  data — untrusted — is embedded as gzip-compressed, Base64 encoded text in script
  elements of a type the browser does not execute (Base64 has no character that could end
  the element); the viewer application expands a part and puts every text into the page
  as a text node or as the value of an attribute set through the DOM interface (encoded
  for a URL where it becomes the fragment of a link inside the page), never by assigning
  markup; the content-security policy of the page allows only the one script and the one
  style the page carries, by their hashes, and no other source. The only string of the
  application that has the form of an external address is the name of the MathML
  namespace, an identifier for creating elements that is never fetched. Trusted for this: the Rust code that assembles the page
  (`crates/flowtract-core/src/site.rs`), the viewer application
  (`crates/flowtract-core/assets/app.js`) and the browser (Base64 decoding,
  decompression, the enforcement of the policy, text nodes). `scripts/check_catalog.py`
  checks a generated page mechanically as far as it goes: the policy is the expected one
  with the hashes of the application, besides the data parts the page has exactly one
  script element, the expected one, and it has the expected style element (that there is
  no further style element is not counted; the policy lets no other style apply), no
  element has an attribute that names something to load, the embedded parts are Base64
  and expand to exactly the catalog data, and the source text of the application contains
  none of a fixed list of words (markup assignment such as `innerHTML`, `document.write`,
  `eval`, network functions, absolute addresses — the one occurrence of the MathML
  namespace name excepted). That is a search of the text, not a
  proof about the behaviour of the application in a browser.
* External AI (`Flowtract.Assist`): that an AI follows the rules of a work package is
  not established; its products are checked like any other input.
* Catalog (`Flowtract.Catalog`, `Flowtract.Extract`). The display model is computed by
  the Lean definitions of this specification, run as they are; there is no second
  implementation. Not established by proof:
  - the extractor: that a `Decl` is what the Lean environment contains. Checked at every
    run, per declaration, by rebuilding the Lean expression from the `Tm` and comparing
    it with the original; documentation comment, source position and module are read
    from the environment as Lean recorded them;
  - that the compiled environment (`.olean`) belongs to the source text shown: the
    build tool's record of the source it compiled is compared with the file; if that
    cannot be confirmed the source is reported as unconfirmed;
  - the Lean compiler and runtime that execute the definitions;
  - the serialization of the display model and its reading by the renderer;
  - the renderer: that it shows every part of the model (it decides nothing);
  - the concise notation of a statement: written by Lean's own pretty printer with the
    notation of the Lean distribution (no code of the project is run for it, so a
    notation the project defines is shown as a plain application). It is an aid to
    reading and is not checked by reading it back; the complete form
    (`DeclView.typeForm`, `DeclView.valueForm`) and the source text are shown with it and are what is
    authoritative;
  - the text difference of two source texts (which lines and which characters differ):
    computed by the renderer as an aid; both texts are shown in full;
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
* **The decoder and the reader.** Proved about the definitions the product runs:
  `Proto.decode_faithful` (the bytes `Proto.decode` accepts are an encoding of the
  decoded message, and two inputs decoded to the same message carry the same content up
  to the order of fields); `GoogleSql.Resolved.read_written`, `GoogleSql.Resolved.read_refuses_unwritten`
  and `GoogleSql.Resolved.read_determines` (an accepted answer is exactly what the rules write
  back from what they read; a message no content writes is refused; two answers read as
  the same statement differ only in the ignorable information of `GoogleSql.Resolved.Ignorable`).
  **Trusted**: that the specification of the encoding (`Proto.Encodes`) is the
  protocol-buffer encoding (examples only; there is no round-trip theorem
  decode ∘ encode); that the descriptor set describes the messages the module writes;
  that the table of defaults of the reader equals the defaults of the descriptors
  (compared by hand); and the reason given for each of the eight kinds of ignorable
  information (table in the module text of `Flowtract.GoogleSql.Resolved.Read`) — that such
  information does not change the meaning of a statement is part of the judgement that
  `GoogleSql.Resolved.sem` is the meaning of GoogleSQL. **The signature numbers of the built-in
  functions are trusted.** The table `GoogleSql.Resolved.builtin?` maps the pair of a function
  name and the signature number of the analyzer (`context_id`) to a function of the
  registry; proved is that the table names only functions of the registry, each pair
  once and each function once (`GoogleSql.Resolved.builtins_registered`,
  `GoogleSql.Resolved.Examples.builtins_injective`, `GoogleSql.Resolved.builtinName_of_builtin`). That a
  number means that function with those argument types in the pinned analyzer build is
  taken from the source of that build and is checked only through the argument and
  result types the same answer states (which the reader compares with the registry
  entry) and through the finite comparisons with real runs; with another build the
  numbers are reviewed again. That every field which can change the meaning of a
  statement is among the fields the descriptor set declares is a property of GoogleSQL.
* **The meaning of the resolved statement.** `GoogleSql.Resolved.convert_preserves` relates
  `GoogleSql.Resolved.QueryStmt.sem` with the meaning of the converted query. That
  `GoogleSql.Resolved.QueryStmt.sem` is the meaning GoogleSQL and BigQuery give to the resolved
  tree (bags, NULL, three-valued logic, errors of the functions of the registry) is the
  judgement of the people who wrote and review the specification, aided by comparisons
  with the real warehouse made by the developers; it is not proved.
* **Time zones.** The module carries its own time-zone data (version and digests in the
  identity text). No function of the registry depends on a time zone today; the default
  time zone of a request is fixed (`GoogleSql.Analyzer.settings`). Whether the embedded data is
  what BigQuery uses is not examined. **Trusted property of the analyzer**: every literal
  produced by folding an explicit cast carries `has_explicit_type = true`, and no implicit
  coercion produces a BOOL or INT64 literal from a time-dependent literal; the reader
  refuses `has_explicit_type = true` (`GoogleSql.Resolved.literalRule`), which is what keeps folded
  casts (including the known wrong NULL of SAFE_CAST for host-style time zone names) out
  of the supported range. Observed for a finite list of statements (163, through the
  product command, on one machine), not proved.
* **Declared schemas of the input tables.** The schemas of the external input tables are
  declarations in Lean (`Schema.Table`), read as literals from the user's project by the
  model generator. That the real tables have these columns, in this order, with these
  types and modes is an outside premise (`OutsidePremise.inputSchema`; listed with the
  concrete schema in every answer of a translation). No real table is read. A
  declaration converted from table metadata (`Schema.ofBigQueryTableJson`) is as good as
  the metadata it was given. The mode `REQUIRED` of a column the value model keeps is a
  premise of every proof goal (`Verify.InputRow.required`, `Verify.inputsConform`) and
  of the theorems about the run (`Verify.FullRequired`): if a real table holds NULL in
  such a column, a verification says nothing about it. BigQuery enforces that mode when a
  row is written; constraints it does not enforce (PRIMARY KEY, FOREIGN KEY) have no place
  in a declaration and are premises only as stated assumptions. By the documentation of
  BigQuery a query over data that violate such a declared constraint may return incorrect
  results; that the real tables do not violate theirs is stated as an outside premise with
  the schema of every input table. The reason, and a trust boundary: BigQuery's query
  optimizer may rely on such declared constraints (for example to leave out a join it
  judges redundant because of a declared key); the formal model has no such optimisation
  and does not read declared constraints, so on data that violate a declared constraint
  the real result may lie outside what the model permits. A declared constraint is never
  taken as a premise automatically, its mere existence adds no item to confirm outside,
  and a uniqueness a proof needs is stated as an assumption in Lean, which is then reported
  as needing outside confirmation (owner decision of the thirteenth directive). Today no
  statement with a join or a key is supported, so no optimisation of this kind applies to a
  supported statement; the correspondence of the model and of real BigQuery on data that
  violate declared constraints is to be examined again when JOIN is supported (plan). The translation itself
  does not use the mode (`Translate.step_sound` holds with NULL there too).
* **Names of tables.** The analyzer resolves names without regard to letter case;
  BigQuery distinguishes the case of table names. `Translate.step` compares the names as
  written with the names of the nodes and declared sources exactly, so a name that
  differs only in case is unusable input; the comparison relies on the table-name
  extraction of the same module. Two declared tables whose names differ only in the case
  of ASCII letters are refused (`Schema.wellFormed`): the catalog of the analyzer could
  not hold both. **Two nodes of a project, or a node and a declared table, whose names
  differ only in case are accepted** (BigQuery table names are case-sensitive, so they
  are different tables there; the analyzer's catalog is not). This is safe only while
  the catalog of a statement cannot hold both — today every accepted statement reads
  exactly one table — and it has to be settled before a statement that reads two tables
  is accepted.
* **Output schema of a translated node.** The table of a translated node is given to the
  analysis of later nodes with the derived column names and types, every column
  `NULLABLE`. That a table BigQuery creates from the query has these columns (names as
  written, in this order, nullable) is assumed and was not measured.
* **Only the query.** A translation covers the SELECT statement of each node. The
  statements that create and update the table are the premise of the standard update
  statements; the semantics of DML statements and their equivalence with the update of
  the model (`GoogleSql.Dml`, `GoogleSql.DmlEquiv`) say nothing about which statements a framework
  sends, and no incremental node is translated in this version.
* **The whole closure.** Proved: a translation that `Translate.step` delivers satisfies
  the premises of the closure theorem, and each of its statements is the reading of the
  decoded answer the call was handed for the node (`Translate.step_translated`); on
  every database that conforms to the declared schemas, running the resolved statements
  in dependency order permits exactly the outcomes of the delivered model
  (`Translate.step_sound`). Both are statements about **one call** of `step`. Trusted:
  that the shell hands the same answers to every call of one run and that an answer is
  the analyzer's answer to its request (matched by identifier only); that the requests
  of the second round are the same from call to call is described, not proved
  (`Translate.static_responses` proves it for the first round). That the frameworks and
  BigQuery run the statements of a closure in this way is assumed. Incremental nodes are
  not covered.
* **Tables and logical views.** The model keeps them apart (`Pipeline.closureSem`): the
  node of a table stores the result of its query when it is run; the node of a logical
  view stores its query, evaluates nothing when it is run, and a reader evaluates the
  query of the view at the moment it reads. Translated are only views whose query cannot
  fail (`Pipeline.exactOut`); a view whose query may fail is refused, because real
  BigQuery was observed to let a reader succeed although the query of the view fails on
  a row the reader does not need (research/googlesql-analyzer/bigquery-e3), and the
  model has no semantics for that yet. A view target is translated only when its closure
  holds no table. **What is assumed about how BigQuery evaluates a reader of a view**
  (`Pipeline.withViews`), exactly: (1) the reader is run as one statement in which the
  query of the view (and of the views below it) stands in the place of the view, on the
  state of the inputs at that moment; (2) a **successful** run of that statement returns
  the rows of "the query of the view first, then the reader on its result" — for a view
  whose query cannot fail; (3) the statement may **fail** when the view's query, read
  this way, fails, and also when an expression of the reader (select list or filter)
  fails on a row the view has when **no filter of a view is applied** — the engine may
  evaluate the expressions of the one statement in any order, so also on rows a view's
  filter drops; and (4) it fails in **no other** case. (3) is deliberately wide: it is
  what the model of one statement already says of one statement (`GoogleSql.Query.RowErr`,
  `GoogleSql.Conn.Out`), and for one reader over one non-failing view every outcome the model
  permits for the inlined statement is permitted (`Pipeline.inlined_permitted`, proved;
  the form of the inlined statement, `Pipeline.inlineQuery`, is itself part of the
  assumption). Not proved and not observed: (4), and (3) for a chain of several views
  beyond what the definition says (the reader on the rows of the chain with every
  filter removed). Earlier the model took "the view first, then the reader" for the
  failures too; that forbade a failure the engine may produce (a success proposition
  could be proved although the run may fail) and was corrected after the independent
  review of E3. The comparison with real BigQuery (research/googlesql-analyzer/
  bigquery-e3) has no case of a reader's expression failing on a row a view's filter
  drops; (1)–(2) were observed in a finite number of cases. The statement side of the
  closure theorem (`Translate.stmtWithViews`, `RunClosureStmts`, `closureStmtsSem`) is
  the same definition written on resolved statements, by construction:
  `Translate.step_sound` does not check this treatment of views independently. Also
  assumed: that the framework creates the view with exactly the compiled query; that
  nothing reads a view between the nodes in a way that changes a table. **Materialized views** are a third way of execution
  and are refused by the reading (kind `materialized view`); their support is planned
  after phase E7 (owner decision).
* **Validity of the compiled SQL in the real environment.** The analyzer module accepts
  statements BigQuery rejects and the reverse (its feature settings are broader, and a
  real environment has tables, permissions and options the declarations do not show).
  That the compiled SQL of the closure is valid where the pipeline runs is an outside
  premise, stated in every answer of a translation and in every verification report
  (`Translate.sqlValidityStatement`). Errors that depend on the data are not part of it:
  they are in the model.
* **The verification run (E3).** `Verify.verified_run` connects exit code 0 with a
  statement about the resolved statements of the run, under two premises: the
  translation handed to the verification is the one `Translate.step` delivered, and the
  fact table is true (`Verify.Entry.ProofHolds`: for every proof recorded as accepted
  and clean, the certified goal holds — the goal of every model whose tree
  `Verify.Model.toTree` is the tree of the model of this run, which by
  `Verify.Model.toTree_injective` is the goal of that model, `Verify.certPost_iff` and
  its siblings). `Verify.verified_normal_run` adds, under the same premises, that every
  run of the resolved statements succeeds (the generated proposition of normal
  execution). Both say, too, that the columns derived from the resolved statement of the
  target are the stated ones, in number, order, name (letter case included) and type; this
  part rests on no answer of the kernel, and on the analyzer for the names. Not covered:
  the columns of the real table, what reads them, and a renaming after the SQL. **The fact table is trusted**: it is produced by the verifier
  program through Lean's programming interface — loading the compiled modules of the
  project, asking the kernel, replaying the theorem and what it depends on, collecting
  axioms. Since E3.5 the large model term the verifier builds (`toExpr`) is **not**
  trusted: the kernel must accept `Model.toTree M = T` for it, and a theorem counts
  only if the kernel type-checks it, through `Verify.certPost_intro` and its siblings,
  as a proof of the certified goal over `T`. Likewise the reading of the requirement
  systems and of the evidence as literals is checked by the kernel against the constants
  (`Spec.systemsTree`, `Spec.evidenceTree`, with `systemsTree_injective` and
  `evidenceTree_injective`; the descriptions for people of a requirement system are not
  read and not in the tree, and the outcome does not depend on them:
  `Verify.outcome_of_systemTree`); a certificate the kernel does not accept ends the run as a
  failure (`Verify.certificateFailure`, `Verify.established_certified`). What stays
  trusted of the quoting, exactly: (a) `Verifier.quoteTree`, which writes a tree of
  numbers, texts and lists as a term (numerals, string literals, the list constructors,
  the three constructors of `Verify.Tree`); (b) that the compiled code computes
  `Model.toTree`, `Spec.systemsTree` and `Spec.evidenceTree` of the values of the run as
  the definitions say; (c) that the constants of statements and assumptions are named by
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
  standard update statements behind the model of a node. For a closure with a view
  there is no theorem that connects the goal with the abstract `Goal.denote` (which
  reads every node as a table): the meaning of the goal is stated by `Verify.postGoal`
  and `Verify.successGoal` directly, and `Verify.goal_post_iff` /
  `Verify.goal_success_iff` hold for closures without views.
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
  evaluation order is assumed; `Conn.Out`, the widened meaning of a reader of views), so a
  run the model permits need not occur on a real system; the reports say so
  (`Verify.counterexampleScope`). Proved (`Verify.counterexample_realizable`): for the
  input of a confirmed counterexample a complete input database of the formal model
  exists — every declared table with every declared column — that conforms to the
  declared schemas, holds no NULL in a column declared REQUIRED that the value model keeps
  (`Verify.FullRequired`), whose view through the value model is that input, that satisfies
  the listed assumptions, and on which the resolved statements permit the presented outcome
  (as one statement about the run: `Verify.confirmed_counterexample_realizable`).
  This is a statement about the formal model and not about a real environment: the cells
  of the columns outside the value model are values of an abstract type (no value of a
  TIMESTAMP or STRING is constructed; for a REQUIRED column outside the value model nothing
  more is said than that its cells hold such an abstract content, for which the model has
  no notion of NULL), and no constraint of a real table other than the declared columns,
  their types and the mode REQUIRED of the columns of the value model is a premise unless
  it is a stated assumption. **Proofs and counterexamples speak about the same contents of
  the declared input tables:** what a row of such a table is has one definition
  (`Verify.InputRow`: exactly the columns of the value model, values of their types, no
  NULL in a column declared REQUIRED), which is the schema premise of the goals
  (`Verify.inputsConform`) and, through `Admissible`, what a candidate has to satisfy (the
  report names the columns in which a refused candidate has NULL, `Verify.requiredNulls`);
  and the declared input tables of every database a goal speaks about can be written as
  data (`Verify.admissible_data`). What data cannot say: the content of a table that is not a
  declared input (the state of a node's own table before the run, for instance), about
  which the goals speak as well. The assumptions a candidate must satisfy are
  exactly those its goal is stated under: the common assumptions and the individual
  assumptions of the proposition, for normal execution all stated assumptions. Where the
  data of a failing run state a cause (`Verify.Cause`), the cause is part of the
  proposition the kernel confirmed (`Verify.Counterexample.Caused`,
  `Verify.runRefutes_cause`): one cause that exists in the model, never shown to be the
  only one. Where the cause states a function call, confirmed is that a call of that
  function inside the expression of the stated part gives the stated error on the stated
  argument values, and that this error is a permitted result of the whole expression
  (`Verify.Counterexample.caused_call`). The latter rests on a stated property of the
  function registry, proved for the core registry (`GoogleSql.Registry.Propagates`,
  `GoogleSql.Registry.core_propagates`: every call hands an error of an argument on as one of
  its permitted results); a registry with a form that may skip an argument without
  permitting its error does not have it, and the proof fails for it. Not confirmed: that
  the error is the only permitted result, and which of several equal calls is meant. What a report prints beyond that about "where the failure arises"
  (`Verify.failureDetail`, `Verify.computedNote`) is computed by the evaluator of
  `GoogleSql.Run` for information, is marked as auxiliary and is not part of what the kernel
  confirmed. **A limit of
  the model that a counterexample to normal execution may show** (independent review R7,
  M-1; the semantics was not changed, the question is the owner's): `GoogleSql.Query.RowErr`
  permits the failure of an expression of the select list also on a row the WHERE filter
  drops — no order of evaluation between the filter and the select list is assumed. So
  for `SELECT x + 1 FROM t WHERE x < 100` and a row with the largest INT64 the refutation
  of normal execution is provable by hand (`Verify.Example.guarded_refutes`), although
  the evaluator computes a success with no row (`Verify.Example.guarded_run`); a WHERE
  guard does not discharge normal execution for a select-list `+` or `ABS`, and the ways
  out are a stated assumption on the input or the `SAFE.` form. Such a counterexample
  most likely does not reproduce on BigQuery; the report of one says that the evaluator
  computed no failure (`Verify.computedNote`, `Verify.droppedRowLimit`).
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
  of a repository, and the formal package of Flowtract (a part of the tool, which a
  project names by a local path; its cold build was measured at 35 s and 158 MB on one
  machine against about 11 s for a whole run, which is why it is not copied; that
  exemption is the implementer's judgement). The name of a package identifies nothing:
  a package named by a local path under the name of the formal package is used as found
  only when every compiled module the project loads from it has the size and the 64-bit
  hash of the compiled module the loading program was built with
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
    `Verifier.Main.identityRoots` says where the identification starts. They were run on
    Windows only. On Linux and macOS there is no job object: the shell starts every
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
  `Schema.toJson` writes) and refuses a hand-over that claims another. That the document
  handed over is what the model generator read from the project is not checked.
* **Resource limits of `translate`.** `Translate.proceed?` states the limits of the run
  and the end of a run a limit stops; stopping the started programs and the analyzer at
  the limit is done by the shell and is not proved. The memory of the analyzer module is
  the fixed limit of the pinned runtime, not the requested one; the memory of the shell
  itself is not bounded by the option.
* **Rounds of the translation.** Every `need` of `Translate.step` states an upper bound
  of the further rounds (`roundsLeft`); that the bound falls from one `need` to the next
  is described, not proved, and the shell treats a violation as a failure of the tool.
* **The diagnosis (`flowtract assess`).** What it says of a target rests on the boundaries of
  the conversion above: "within the range" is the conversion itself (`Assess.attempt_eq`).
  Trusted besides: that the shell carries the requests, the answers and the output of
  `flowtract-translate --assess` unchanged. Not proved: that the walk over a refused statement
  finds every further obstacle (it finds the one the conversion states,
  `Assess.Walk.refusals_first`), and what the words of a statement the analyzer rejects mean (the
  basis `syntaxOnly`), and that the obstacles seen after a provisional declaration of an unknown
  function (basis `provisional`) are those of the statement with the real function. None of
  these can put a target within the range.
* **The Lean rendering.** That the Lean source of `Translation.render` elaborates to the
  model it was rendered from is checked by building the rendering of the fixture, not
  proved.
-/

namespace Flowtract

variable {I S : Type}

def EngineConformance (real model : Semantics I S) : Prop := ∀ i o, real i o → model i o

def EngineLiveness (real : Semantics I S) (adm : I → Prop) : Prop :=
  ∀ i, adm i → ∃ o, real i o

/-- 題名: 変換の意味保存が証明され、実エンジンが元の意味論に従うなら、中間表現について証明した事後条件は実エンジンの成功した結果にも成り立つ

Partial correctness transfers from the IR to the real engine through the proved
lowering theorem and the external conformance obligation. -/
theorem endToEnd_partial {A B : Type} (lower : A → Option B)
    (src : A → Semantics I S) (ir : B → Semantics I S) (hl : LoweringSound lower src ir)
    (a : A) (b : B) (hab : lower a = some b) (real : Semantics I S)
    (hconf : EngineConformance real (src a)) (c : Contract I S)
    (hproof : PartialCorrect (ir b) c) : PartialCorrect real c := by
  intro i s ha hr
  exact hproof i s ha ((hl a b hab i _).1 (hconf i _ hr))

/-- 題名: 変換の意味保存が証明され、実エンジンが元の意味論に従い前提を満たす入力で必ず結果を返すなら、中間表現について証明した成功の保証は実エンジンにも成り立つ -/
theorem endToEnd_total {A B : Type} (lower : A → Option B)
    (src : A → Semantics I S) (ir : B → Semantics I S) (hl : LoweringSound lower src ir)
    (a : A) (b : B) (hab : lower a = some b) (real : Semantics I S)
    (hconf : EngineConformance real (src a)) (c : Contract I S)
    (hlive : EngineLiveness real c.admissible)
    (hproof : TotalSuccess (ir b) c) : TotalSuccess real c := by
  intro i ha
  have toIr : ∀ o, real i o → ir b i o := fun o ho => (hl a b hab i o).1 (hconf i o ho)
  obtain ⟨o, ho⟩ := hlive i ha
  obtain ⟨s, rfl⟩ := (hproof i ha).2 o (toIr o ho)
  exact ⟨⟨s, ho⟩, fun o' ho' => (hproof i ha).2 o' (toIr o' ho')⟩

end Flowtract
