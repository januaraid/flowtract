import Flowtract.Sql.Lowering
import Flowtract.Verification

/-!
# Flowtract.TrustBoundary — external obligations and the conditional end-to-end chain

Nothing here is assumed as an axiom. External obligations are explicit *hypotheses*;
the end-to-end theorems state exactly which of them a real-world guarantee depends on.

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
  every run). **Not reachable from today's roots: the conversion from SQL to the formal
  model** (`Checkers.resolve` / `Elab.resolve`, a trusted refinement, not a Lean
  definition): a change of the conversion would change the meaning of the goal for the
  same SQL and would not change the digest. When the conversion becomes a Lean definition
  (phase E2), the list of roots must be extended by it — a prerequisite of E2.
  The computation over a real environment is not implemented: it belongs to the
  verification engine (phase E3). No digest value of the real semantics exists today;
  the examples use an obviously fictional value.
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
* Column order of an incremental query: the formal model matches the columns of the result
  of the incremental query to the columns of the table **by position** (`Pipeline.Updated`
  appends the rows as they are; the merge keys are positions), while the `INSERT` and
  `MERGE` statements Dataform / dbt generate match **by column name**. The type check
  (`Pipeline.incrementalTyped`) sees only the sequence of column types, so two columns of
  the same type in a different order pass it. The incremental query must be
  taken with its output in the column order of the target table; that it is is not
  established by Lean, and the reading of the artifacts (E1) does not look at columns. The extraction carries no field for it: the names of the output
  columns of a query are known only after the SQL is parsed (phase E2), so a comparison
  of the two queries' column names cannot be stated over the artifact fields alone. It
  has to be settled when the translation of SQL is built, before incremental nodes are
  accepted by the product.
* State before the run: that the table the real run starts from is the state the proof
  goal quantifies over (present or absent, with the columns of the creation query) is not
  established by Lean. A proof under an assumption about that state says nothing about
  whether the state in fact satisfies it (`Pipeline.invariant_after_runs`).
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
  (`incomplete_incremental_rejected`, `Dbt.incremental_without_result_unsupported`), that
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
    the rendering of the answer (the executable `flowtract-read`). The comparison of a
    value with a default depends on the order of the keys of an object and on the spelling
    of a number: the tables of default values write objects with their keys sorted, which
    is the order the conversion delivers, and a number is the text the conversion prints.
    A value that arrives otherwise is reported as a feature that is used (the rejecting
    side);
  - **what else writes a table.** The closure of a target follows the declared
    dependencies of the tables' own definitions. Statements of actions that are not
    dependencies of a table — a Dataform operation, a dbt hook or operation, statements
    another node runs before or after its query — can write that table. E1 does not
    analyse their SQL: they are **not detected**. For a named target the report lists
    every node outside the closure that is not a supported node
    (`Adapter.outsideUnanalysed`, `outsideUnanalysed_complete`); that list says what was
    not analysed, not what writes. The closure is never claimed to be everything that
    determines the table. Whether such statements are analysed, or such a project is
    rejected, is an open item for the owner (E2). Two limits of the list itself: no real
    dbt artifact with `on-run-start` / `on-run-end` hooks was examined — that they appear
    in the manifest as nodes of resource type `operation` is taken from the manifest
    schema, not confirmed; and statements executed by `run_query` / `statement` calls of a
    macro while a model is rendered or run, and `dbt run-operation`, are in **no** list of
    nodes of the artifact, so they are in no list of the report either;
  - **dbt macros that replace the built-in ones.** The compiled code is the SELECT only;
    the statements that create and update a table come from the materialization and
    strategy macros, and the mapping of the update assumes those of the packages `dbt` and
    `dbt_bigquery`. The reading refuses (unsupported) a manifest with a macro of another
    package whose name without a leading `default__` / `bigquery__` is the name (without
    such a prefix) of a built-in macro, or whose name starts with `materialization_`,
    except `generate_schema_name`, `generate_alias_name`, `generate_database_name`
    (`Dbt.macroOverrides`, `Dbt.macro_override_unsupported`). A package macro reached only
    through a `dispatch` search order for a base name that no built-in macro has is not
    refused: it does not touch the built-in update statements. That rule is the implementer's judgement from the
    rules by which dbt resolves macros and was **not** tried against a real dbt with an
    overriding macro; that it catches every way of changing the statements is not
    established. The project's `dispatch` configuration is not recorded in the manifest
    and cannot be read; the built-in macros of the manifest are not compared with the
    released packages (checked is only that every macro entry is keyed
    `macro.<package_name>.<name>` and that the built-in macros the mapping rests on are
    present, `Dbt.macroProblems`; otherwise the input is unusable). The rule also refuses
    more than is needed: a package that defines a macro with the base name of a built-in
    one (the review named `dbt_utils` macros such as `date_spine`, `generate_series`; not
    checked against the package) makes the whole artifact unsupported, although without a
    `dispatch` configuration such a macro does not replace the built-in one — `dispatch`
    is not in the manifest, so refusal is the safe side; restricting the rule to the root
    project's macros or to the macros the update uses is the owner's decision; differences between versions of dbt-bigquery are not visible. A
    consequence: a project copy that overrides `is_incremental` to obtain the incremental
    branch is refused — the compile results are to be made from the unmodified project;
  - **arguments of the dbt invocation.** Of `args` in `run_results.json` the reading
    examines `which`, `empty`, `full_refresh`, `defer`, `favor_state`, `introspect`,
    `sample`, `select`, `exclude`, `selector` (`Dbt.runProblems`, `Dbt.argTable`) and
    compares `vars`, `target` and `profile` between the two compile results (`target` and
    `profile` are recorded only when given on the command line; absent keys are accepted,
    which is a judgement for versions other than the examined one). Every other argument is not
    examined; the table is the implementer's judgement from the documented meaning of the
    flags, not tried against a real dbt;
  - **full refresh in dbt.** The model takes the full refresh of an incremental model to
    be its creation query, compiled without the full-refresh flag. SQL that a project
    renders only under that flag (`flags.FULL_REFRESH`, `should_full_refresh()` in Jinja)
    is in none of the artifacts read and is not detected: for such a project the real
    full refresh runs SQL that was never read. (A compile result made with the flag is
    rejected.) Open item for the owner: a third compile result, or rejection where
    detectable. For Dataform the compile result does not depend on the run flag, and a
    full refresh runs the creation query;
  - the tables of keys: that a key classified as "no effect" does not change what a node
    does, and that the listed default values mean "not used". They are the implementer's
    judgement from the artifacts of Dataform core 3.2.1, dbt-core 1.12.8 and dbt-bigquery
    1.12.5; some keys that were not in those artifacts are classified from their
    documented meaning (Dataform `tags`, `projectConfig.vars`; dbt top-level `disabled`),
    with the reason in the table. The value of a key classified as "no effect" is not
    looked into. Another tool version of the same format is accepted and reported as not
    confirmed (`versionConfirmed`, a note); whether that is acceptable is the owner's
    question;
  - for dbt: which of the two compile results was compiled in the creation state and which
    in the incremental state is the caller's statement; the artifacts do not record the
    state of the warehouse. Two results given the wrong way round, or a second one that
    was compiled separately but not in the incremental state, cannot be told apart from
    the right ones. Checked is only that the two are different invocations
    (`Dbt.same_invocation_unusable`: the same compile result given twice is rejected) and
    that they agree in everything but the times, the invocation and the compiled code of
    incremental models (`Dbt.pairProblems`). For a named target the report lists the
    incremental models of the closure whose two compiled codes are the same
    (`TargetReport.sameBranches`) and the message says so; the exit code stays 0, because
    this is legitimate for a model without an `is_incremental()` branch — whether it
    should be refused is an open item for the owner. Environment variables,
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
    (`StatementView.complete`) and the source text are shown with it and are what is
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
-/

namespace Flowtract

variable {I S : Type}

def EngineConformance (real model : Semantics I S) : Prop := ∀ i o, real i o → model i o

def EngineLiveness (real : Semantics I S) (adm : I → Prop) : Prop :=
  ∀ i, adm i → ∃ o, real i o

/-- Partial correctness transfers from the IR to the real engine through the proved
lowering theorem and the external conformance obligation. -/
theorem endToEnd_partial {A B : Type} (lower : A → Option B)
    (src : A → Semantics I S) (ir : B → Semantics I S) (hl : LoweringSound lower src ir)
    (a : A) (b : B) (hab : lower a = some b) (real : Semantics I S)
    (hconf : EngineConformance real (src a)) (c : Contract I S)
    (hproof : PartialCorrect (ir b) c) : PartialCorrect real c := by
  intro i s ha hr
  exact hproof i s ha ((hl a b hab i _).1 (hconf i _ hr))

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
