import Flowtract.Cli
import Flowtract.Assist

/-!
# Flowtract.Verify.LibShape — the verification does not read the content of a statement

The checkers of a verification contain the requirement library (`Checkers.lib`): the
definitions of the statements (`ReqDef`) and of the assumptions (`AssumptionDef`). Each
has data — the target and the column types of a statement, the declared tables of an
assumption — and a propositional content (`ReqDef.post`, `AssumptionDef.pred`). A program
can read the data from a compiled project; the propositional content is not data.

This file proves that **nothing the verification computes reads the propositional
content**: replacing every content by `True` (`ReqLib.shape`) changes neither the
decision (`verify_libShape`), nor the report (`mkReport_libShape`), nor the outcome
(`Cli.verifyOutcome_libShape`), nor the checks and work packages of `Flowtract.Assist`.
So the product may compute with a library that holds the shapes only, and what it
computes is what the definitions give for the library of the real definitions.

The statement about each definition that takes the checkers is one equation,
`f (c.withLib c.lib.shape) = f c`, proved by unfolding `f` and using the equations of the
definitions it calls. They are stated for every such definition of `Flowtract.Verification`,
`Flowtract.Report`, `Flowtract.Cli` and `Flowtract.Assist`, in the order of those files;
the three named above are the ones to read. No existing definition or theorem was changed.
-/

namespace Flowtract

/-- The data of a statement, with the propositional content replaced by `True`.

意味: 要件の文の定義から、データ（対象と列の型）だけを残し、命題としての中身を `True` に置き換えた
もの。

例: 「金額はすべて正」（対象 `mart.valid_orders`、列 3 つ）は、対象と列が同じで、条件が常に真の定義に
なる。 -/
def ReqDef.shape (rd : ReqDef) : ReqDef := { rd with post := fun _ _ => True }

/-- 意味: 前提の定義から、データ（宣言したテーブル）だけを残し、命題としての中身を `True` に置き換えた
もの。 -/
def AssumptionDef.shape (d : AssumptionDef) : AssumptionDef := { d with pred := fun _ => True }

/-- 意味: 前提の、命題としての中身を `True` に置き換えたもの。由来とテーブルは変わらない。 -/
def Premise.shape (d : Premise) : Premise := { d with pred := fun _ _ => True }

/-- 意味: 要件ライブラリの、どの定義も「形」に置き換えたもの。どの識別子に定義があるかは変わらない。 -/
def ReqLib.shape (L : ReqLib) : ReqLib :=
  { req := fun d => (L.req d).map ReqDef.shape
    assume := fun a => (L.assume a).map Premise.shape }

/-- 意味: 検査器の一式の、要件ライブラリだけを `L` に取り替えたもの。 -/
def Checkers.withLib (c : Checkers) (L : ReqLib) : Checkers := { c with lib := L }

/-! ## The equations, definition by definition -/

@[simp] theorem Checkers.withLib_kernel (c : Checkers) (L : ReqLib) : (c.withLib L).kernel = c.kernel := rfl
@[simp] theorem Checkers.withLib_audit (c : Checkers) (L : ReqLib) : (c.withLib L).audit = c.audit := rfl
@[simp] theorem Checkers.withLib_counterexample (c : Checkers) (L : ReqLib) : (c.withLib L).counterexample = c.counterexample := rfl
@[simp] theorem Checkers.withLib_satWitness (c : Checkers) (L : ReqLib) : (c.withLib L).satWitness = c.satWitness := rfl
@[simp] theorem Checkers.withLib_satRefutation (c : Checkers) (L : ReqLib) : (c.withLib L).satRefutation = c.satRefutation := rfl
@[simp] theorem Checkers.withLib_resolve (c : Checkers) (L : ReqLib) : (c.withLib L).resolve = c.resolve := rfl
@[simp] theorem Checkers.withLib_contracts (c : Checkers) (L : ReqLib) : (c.withLib L).contracts = c.contracts := rfl
@[simp] theorem Checkers.withLib_decls (c : Checkers) (L : ReqLib) : (c.withLib L).decls = c.decls := rfl
@[simp] theorem Checkers.withLib_catalog (c : Checkers) (L : ReqLib) : (c.withLib L).catalog = c.catalog := rfl
@[simp] theorem Checkers.withLib_graph (c : Checkers) (L : ReqLib) : (c.withLib L).graph = c.graph := rfl
@[simp] theorem Checkers.withLib_inputOf (c : Checkers) (L : ReqLib) : (c.withLib L).inputOf = c.inputOf := rfl
@[simp] theorem Checkers.withLib_unread (c : Checkers) (L : ReqLib) : (c.withLib L).unread = c.unread := rfl
@[simp] theorem Checkers.withLib_outputColumns (c : Checkers) (L : ReqLib) : (c.withLib L).outputColumns = c.outputColumns := rfl
@[simp] theorem Checkers.withLib_config (c : Checkers) (L : ReqLib) : (c.withLib L).config = c.config := rfl
@[simp] theorem Checkers.withLib_semantics (c : Checkers) (L : ReqLib) : (c.withLib L).semantics = c.semantics := rfl
@[simp] theorem Checkers.withLib_spec (c : Checkers) (L : ReqLib) : (c.withLib L).spec = c.spec := rfl
@[simp] theorem Checkers.withLib_lib (c : Checkers) (L : ReqLib) : (c.withLib L).lib = L := rfl
@[simp] theorem ReqLib.shape_req (L : ReqLib) (d : Digest) : L.shape.req d = (L.req d).map ReqDef.shape := rfl
@[simp] theorem ReqLib.shape_assume (L : ReqLib) (a : String × Digest) :
    L.shape.assume a = (L.assume a).map Premise.shape := rfl
@[simp] theorem ReqDef.shape_target (rd : ReqDef) : rd.shape.target = rd.target := rfl
@[simp] theorem ReqDef.shape_columns (rd : ReqDef) : rd.shape.columns = rd.columns := rfl
@[simp] theorem ReqDef.shape_schema (rd : ReqDef) : rd.shape.schema = rd.schema := rfl
@[simp] theorem Premise.shape_tables (d : Premise) : d.shape.tables = d.tables := rfl
@[simp] theorem Premise.shape_presence (d : Premise) : d.shape.presence = d.presence := rfl
@[simp] theorem Premise.shape_origin (d : Premise) : d.shape.origin = d.origin := rfl
@[simp] theorem Premise.shape_about (d : Premise) (t : String) : d.shape.about t = d.about t := rfl

@[simp] theorem satResult_libShape (c : Checkers) :
    satResult (c.withLib c.lib.shape) = satResult c := by
  funext x1 x2; cases x2 <;> rfl

@[simp] theorem observeWith_libShape (c : Checkers) :
    observeWith (c.withLib c.lib.shape) = observeWith c := by
  funext x1 x2 x3 x4 x5 x6; unfold observeWith; simp

@[simp] theorem evidenceVerdict_libShape (c : Checkers) :
    evidenceVerdict (c.withLib c.lib.shape) = evidenceVerdict c := by
  funext x1 x2 x3 x4; unfold evidenceVerdict; simp

@[simp] theorem versionOk_libShape (c : Checkers) :
    versionOk (c.withLib c.lib.shape) = versionOk c := by
  funext x1 x2 x3; unfold versionOk; simp

@[simp] theorem identityOk_libShape (c : Checkers) :
    identityOk (c.withLib c.lib.shape) = identityOk c := by
  funext x1 x2 x3; unfold identityOk; simp

@[simp] theorem environmentOk_libShape (c : Checkers) :
    environmentOk (c.withLib c.lib.shape) = environmentOk c := by
  funext x1 x2; unfold environmentOk; simp

@[simp] theorem targetSchema_libShape (c : Checkers) :
    targetSchema (c.withLib c.lib.shape) = targetSchema c := by
  rfl

@[simp] theorem reqTypeOk_libShape (c : Checkers) :
    reqTypeOk (c.withLib c.lib.shape) = reqTypeOk c := by
  funext x1 x2; unfold reqTypeOk; simp
  cases c.lib.req x2.statement <;> simp

@[simp] theorem outputColumnsOk_libShape (c : Checkers) :
    outputColumnsOk (c.withLib c.lib.shape) = outputColumnsOk c := by
  funext x1 x2; unfold outputColumnsOk; simp
  cases c.lib.req x2.statement <;> simp

@[simp] theorem statementColumnDifferences_libShape (c : Checkers) :
    statementColumnDifferences (c.withLib c.lib.shape) = statementColumnDifferences c := by
  funext x1 x2; unfold statementColumnDifferences; simp
  cases c.lib.req x2.statement <;>
    cases c.outputColumns x1.impl.version.compiledArtifact x1.spec.target <;> simp

@[simp] theorem columnsOk_libShape (c : Checkers) :
    columnsOk (c.withLib c.lib.shape) = columnsOk c := by
  funext x1; unfold columnsOk; simp

@[simp] theorem assumptionsScopedOk_libShape (c : Checkers) :
    assumptionsScopedOk (c.withLib c.lib.shape) = assumptionsScopedOk c := by
  funext x1; unfold assumptionsScopedOk; simp
  cases c.graph x1.impl.version.compiledArtifact with
  | none => rfl
  | some g =>
    simp only []
    congr 1
    funext a
    cases c.lib.assume a <;> simp

@[simp] theorem assumptionScopeViolations_libShape (c : Checkers) :
    assumptionScopeViolations (c.withLib c.lib.shape) = assumptionScopeViolations c := by
  funext x1; unfold assumptionScopeViolations; simp
  cases c.graph x1.impl.version.compiledArtifact with
  | none => rfl
  | some g =>
    simp only []
    congr 1
    funext a
    cases c.lib.assume a <;> simp

@[simp] theorem typesOk_libShape (c : Checkers) :
    typesOk (c.withLib c.lib.shape) = typesOk c := by
  funext x1; unfold typesOk; simp

@[simp] theorem closureStatus_libShape (c : Checkers) :
    closureStatus (c.withLib c.lib.shape) = closureStatus c := by
  rfl

@[simp] theorem propositionPrecheck_libShape (c : Checkers) :
    propositionPrecheck (c.withLib c.lib.shape) = propositionPrecheck c := by
  funext x1 x2; unfold propositionPrecheck; simp

@[simp] theorem requirementVerdict_libShape (c : Checkers) :
    requirementVerdict (c.withLib c.lib.shape) = requirementVerdict c := by
  funext x1 x2 x3; unfold requirementVerdict; simp

@[simp] theorem HasVerdict_libShape (c : Checkers) :
    HasVerdict (c.withLib c.lib.shape) = HasVerdict c := by
  funext x1 x2 x3; unfold HasVerdict; simp

@[simp] theorem checkedProof_libShape (c : Checkers) :
    checkedProof (c.withLib c.lib.shape) = checkedProof c := by
  funext x1 x2 x3 x4; unfold checkedProof; simp

@[simp] theorem HasCheckedProof_libShape (c : Checkers) :
    HasCheckedProof (c.withLib c.lib.shape) = HasCheckedProof c := by
  funext x1 x2; unfold HasCheckedProof; simp

@[simp] theorem HasConflict_libShape (c : Checkers) :
    HasConflict (c.withLib c.lib.shape) = HasConflict c := by
  funext x1 x2; unfold HasConflict; simp

@[simp] theorem statedSatOf_libShape (c : Checkers) :
    statedSatOf (c.withLib c.lib.shape) = statedSatOf c := by
  funext x1 x2 x3 x4; unfold statedSatOf; simp

@[simp] theorem usedSatOf_libShape (c : Checkers) :
    usedSatOf (c.withLib c.lib.shape) = usedSatOf c := by
  funext x1 x2 x3 x4; unfold usedSatOf; simp

@[simp] theorem CarriesSat_libShape (c : Checkers) :
    CarriesSat (c.withLib c.lib.shape) = CarriesSat c := by
  funext x1 x2 x3 x4 x5; unfold CarriesSat; simp

@[simp] theorem HasSatClaim_libShape (c : Checkers) :
    HasSatClaim (c.withLib c.lib.shape) = HasSatClaim c := by
  funext x1 x2 x3; unfold HasSatClaim; simp

@[simp] theorem HasSubContradiction_libShape (c : Checkers) :
    HasSubContradiction (c.withLib c.lib.shape) = HasSubContradiction c := by
  funext x1 x2; unfold HasSubContradiction; simp

@[simp] theorem HasSuperWitness_libShape (c : Checkers) :
    HasSuperWitness (c.withLib c.lib.shape) = HasSuperWitness c := by
  funext x1 x2; unfold HasSuperWitness; simp

@[simp] theorem SatConflict_libShape (c : Checkers) :
    SatConflict (c.withLib c.lib.shape) = SatConflict c := by
  funext x1; unfold SatConflict; simp

@[simp] theorem HasSatConflict_libShape (c : Checkers) :
    HasSatConflict (c.withLib c.lib.shape) = HasSatConflict c := by
  funext x1 x2; unfold HasSatConflict; simp

@[simp] theorem HasAnomaly_libShape (c : Checkers) :
    HasAnomaly (c.withLib c.lib.shape) = HasAnomaly c := by
  funext x1 x2; unfold HasAnomaly; simp

@[simp] theorem obligationsOk_libShape (c : Checkers) :
    obligationsOk (c.withLib c.lib.shape) = obligationsOk c := by
  funext x1; unfold obligationsOk; simp

/-- **The decision of a verification does not read the propositional content of the
library.**

**検証の判定は、ライブラリの命題としての中身を読まない。** どの定義も「形」に置き換えた
ライブラリでの判定は、元のライブラリでの判定と同じである。

変数:
* `c` — 検査器の一式。例: `mart.valid_orders` の実行の検査器の一式 -/
@[simp] theorem verify_libShape (c : Checkers) :
    verify (c.withLib c.lib.shape) = verify c := by
  funext x1; unfold verify; simp

@[simp] theorem Review.refutationOf_libShape (c : Checkers) :
    Review.refutationOf (c.withLib c.lib.shape) = Review.refutationOf c := by
  funext x1 x2 x3; unfold Review.refutationOf; simp

@[simp] theorem Review.refutations_libShape (c : Checkers) :
    Review.refutations (c.withLib c.lib.shape) = Review.refutations c := by
  funext x1; unfold Review.refutations; simp

@[simp] theorem evidenceConsistentOk_libShape (c : Checkers) :
    evidenceConsistentOk (c.withLib c.lib.shape) = evidenceConsistentOk c := by
  funext x1; unfold evidenceConsistentOk; simp

@[simp] theorem verifyConditions_libShape (c : Checkers) :
    verifyConditions (c.withLib c.lib.shape) = verifyConditions c := by
  funext x1; unfold verifyConditions; simp

@[simp] theorem attemptRow_libShape (c : Checkers) :
    attemptRow (c.withLib c.lib.shape) = attemptRow c := by
  funext x1 x2 x3; unfold attemptRow; simp

@[simp] theorem rowOutcome_libShape (c : Checkers) :
    rowOutcome (c.withLib c.lib.shape) = rowOutcome c := by
  funext x1 x2; unfold rowOutcome; simp

@[simp] theorem rowResult_libShape (c : Checkers) :
    rowResult (c.withLib c.lib.shape) = rowResult c := by
  funext x1 x2; unfold rowResult; simp

@[simp] theorem rowReasons_libShape (c : Checkers) :
    rowReasons (c.withLib c.lib.shape) = rowReasons c := by
  funext x1 x2; unfold rowReasons; simp

@[simp] theorem rowUsed_libShape (c : Checkers) :
    rowUsed (c.withLib c.lib.shape) = rowUsed c := by
  funext x1 x2; unfold rowUsed; simp

@[simp] theorem assumptionUse_libShape (c : Checkers) :
    assumptionUse (c.withLib c.lib.shape) = assumptionUse c := by
  funext x1 x2; unfold assumptionUse; simp

@[simp] theorem aboutOf_libShape (c : Checkers) :
    aboutOf (c.withLib c.lib.shape) = aboutOf c := by
  funext x1 x2; unfold aboutOf; simp
  cases c.lib.assume x2 <;> simp

@[simp] theorem originOf_libShape (c : Checkers) :
    originOf (c.withLib c.lib.shape) = originOf c := by
  funext x1; unfold originOf; simp
  cases c.lib.assume x1 <;> simp

@[simp] theorem targetIncremental_libShape (c : Checkers) :
    targetIncremental (c.withLib c.lib.shape) = targetIncremental c := by
  funext x1; unfold targetIncremental; simp

@[simp] theorem rowCoverage_libShape (c : Checkers) :
    rowCoverage (c.withLib c.lib.shape) = rowCoverage c := by
  funext x1 x2; unfold rowCoverage; simp

@[simp] theorem obligationRow_libShape (c : Checkers) :
    obligationRow (c.withLib c.lib.shape) = obligationRow c := by
  funext x1 x2; unfold obligationRow; simp

@[simp] theorem nodeSupport_libShape (c : Checkers) :
    nodeSupport (c.withLib c.lib.shape) = nodeSupport c := by
  rfl

@[simp] theorem closureTypeCulprit_libShape (c : Checkers) :
    closureTypeCulprit (c.withLib c.lib.shape) = closureTypeCulprit c := by
  funext x1; unfold closureTypeCulprit; simp

@[simp] theorem nodeRow_libShape (c : Checkers) :
    nodeRow (c.withLib c.lib.shape) = nodeRow c := by
  funext x1 x2; unfold nodeRow; simp

@[simp] theorem nodeRows_libShape (c : Checkers) :
    nodeRows (c.withLib c.lib.shape) = nodeRows c := by
  funext x1; unfold nodeRows; simp

@[simp] theorem assumptionRow_libShape (c : Checkers) :
    assumptionRow (c.withLib c.lib.shape) = assumptionRow c := by
  funext x1 x2; unfold assumptionRow; simp
  cases c.lib.assume x2 <;> simp

@[simp] theorem assumptionRowsOf_libShape (c : Checkers) :
    assumptionRowsOf (c.withLib c.lib.shape) = assumptionRowsOf c := by
  funext x1; simp only [assumptionRowsOf_eq, assumptionRow_libShape]

@[simp] theorem closureExpectedTables_libShape (c : Checkers) :
    closureExpectedTables (c.withLib c.lib.shape) = closureExpectedTables c := by
  rfl

@[simp] theorem outsideWriters_libShape (c : Checkers) :
    outsideWriters (c.withLib c.lib.shape) = outsideWriters c := by
  funext x1; unfold outsideWriters; simp

@[simp] theorem statedColumnsOf_libShape (c : Checkers) :
    statedColumnsOf (c.withLib c.lib.shape) = statedColumnsOf c := by
  funext x1; unfold statedColumnsOf; simp [Option.map_map, Function.comp_def]

/-- **The report does not read the propositional content of the library.**

**報告は、ライブラリの命題としての中身を読まない。** どの定義も「形」に置き換えたライブラリで作った
報告は、元のライブラリで作った報告と同じである。

変数:
* `c` — 検査器の一式。例: `mart.valid_orders` の実行の検査器の一式 -/
@[simp] theorem mkReport_libShape (c : Checkers) :
    mkReport (c.withLib c.lib.shape) = mkReport c := by
  funext x1; unfold mkReport; simp

/-- **The outcome of a verification, and with it the exit code, does not read the
propositional content of the library.**

**検証の結果（したがって終了コード）は、ライブラリの命題としての中身を読まない。**

変数:
* `c` — 検査器の一式。例: `mart.valid_orders` の実行の検査器の一式 -/
@[simp] theorem Cli.verifyOutcome_libShape (c : Checkers) :
    Cli.verifyOutcome (c.withLib c.lib.shape) = Cli.verifyOutcome c := by
  funext x1; unfold Cli.verifyOutcome; simp

@[simp] theorem Assist.statementDefined_libShape (c : Checkers) :
    Assist.statementDefined (c.withLib c.lib.shape) = Assist.statementDefined c := by
  funext x1 x2; unfold Assist.statementDefined; simp
  cases c.lib.req x2.statement <;> simp

@[simp] theorem Assist.draftProblems_libShape (c : Checkers) :
    Assist.draftProblems (c.withLib c.lib.shape) = Assist.draftProblems c := by
  funext x1 x2; unfold Assist.draftProblems; simp

@[simp] theorem Assist.proofProblems_libShape (c : Checkers) :
    Assist.proofProblems (c.withLib c.lib.shape) = Assist.proofProblems c := by
  funext x1 x2; unfold Assist.proofProblems; simp

@[simp] theorem Assist.diagnose_libShape (c : Checkers) :
    Assist.diagnose (c.withLib c.lib.shape) = Assist.diagnose c := by
  funext x1 x2; unfold Assist.diagnose; simp

@[simp] theorem Assist.check_libShape (c : Checkers) :
    Assist.check (c.withLib c.lib.shape) = Assist.check c := by
  funext x1 x2 x3; unfold Assist.check; simp

@[simp] theorem Assist.checkOutcome_libShape (c : Checkers) :
    Assist.checkOutcome (c.withLib c.lib.shape) = Assist.checkOutcome c := by
  funext x1 x2 x3; unfold Assist.checkOutcome; simp

@[simp] theorem Assist.package_libShape (c : Checkers) :
    Assist.package (c.withLib c.lib.shape) = Assist.package c := by
  funext x1 x2; unfold Assist.package; simp

end Flowtract
