import Flowtract.Sql.Lowering
import Flowtract.Verification
import Flowtract.Preservation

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
                           dbt / Dataform tests and assertions).
* `EngineExact` (Preservation) : engine outcomes coincide with the model; required only
                           to transfer *equivalence / preservation*. Requirement proofs
                           need conformance only.
* `CheckersSound` (Verification): soundness of every trusted checker the verifications
                           re-run.
* Reader faithfulness: `Checkers.graph`, `catalog` and `config` read the official CLI
  compiled artifact, catalog and execution configuration (with the SQL dialect and the
  execution engine) named by a `VersionIdentity`. `Checkers.resolve` and `Checkers.lib`
  must *equal* the trusted elaboration (`CheckersSound.resolve/lib`).
* Reading the Lean specification faithfully: `Checkers.spec` (and `Checkers.equivSpec`
  for an equivalence verification) reads, from the specification text given as input and
  identified by its digest, what that text states for the target: the propositions to
  verify, the stated assumptions, the conditions without a formal proposition (and for an
  equivalence the assumptions, the observation scope and the preservation statement). The
  verifications compare the request with what this reader returns
  (`VerifyValid.specification`, `spec_difference_rejected`, `verify_covers_read_spec`);
  that the reader returns what the text says, and that the text is the one its digest
  names, is not established by Lean. The reader reads the input of the run; it is not a
  store of specifications.
* Composition: the real pipeline run is the sequential composition of real node runs
  with atomic writes (`Pipeline.RunDag`); per-node conformance then lifts
  (`Pipeline.dagSem_mono`). Incremental / MERGE / partial writes are UNSUPPORTED.
* Catalog conformance: admissible inputs conform to the catalog arities used by the
  exactness check; in an equivalence verification this follows from stated assumptions
  certified to imply it (`equiv_real_preservation`), which are themselves to be confirmed
  outside.
* Adapter fidelity (`Flowtract.Adapter`): the extraction says what the official compiled
  artifact of Dataform / dbt says. Checked after extraction: consistency only.
* Enforcement of effects (`Flowtract.Effects`): that a path is inside a directory, that
  two directory names denote different places, that a file is created rather than
  replaced, that the sandbox denies network and file access — operating system and
  sandbox mechanism.
* Enforcement of resource limits (`Flowtract.Cli.Limits`): that a run is in fact stopped
  when its time or memory limit is exceeded, that the stop is safe, and that no file is
  left half-written — operating system and process control. The specification fixes only
  that the limits are finite and positive, that every operation running a program accepts
  them, and that an interrupted run ends without a report and never as a success.
* Classification of an outcome by the shell: that a tool failure or an interruption is
  reported as such (`Cli.Outcome.failed`, `interrupted`) and that the report handed over
  is the one the Lean definitions computed.
* Processing of untrusted Lean source and proof objects: validity is decided by kernel
  check and audit; what processing them may do to the machine is confined by the sandbox,
  not by the audit.
* HTML: decoding of character references by the browser, and that the generator of the
  catalog writes untrusted text only through `Html.place`, into the position it names
  (`Flowtract.Html`).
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
