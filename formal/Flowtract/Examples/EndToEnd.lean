import Flowtract.GoogleSql.CoreFns
import Flowtract.GoogleSql.CoreSem
import Flowtract.Rejections
import Flowtract.TrustBoundary

/-!
# Flowtract.Examples.EndToEnd — a non-trivial requirement from SQL to the real run

One complete, machine-checked path through the specification, with a requirement whose
postcondition is **not** trivial and whose stated assumption is **necessary**:

* **Pipeline** (two nodes, compiled SQL resolved to the formalized fragment):
  `stg.orders  := SELECT amount FROM raw.orders WHERE NOT (amount IS NULL)`,
  `mart.sales  := SELECT amount FROM stg.orders`.
* **Requirement** `ORDERS-PRESERVED` (postcondition): `mart.sales` is, as a bag, the
  `amount` column of `raw.orders` — no order is lost, duplicated or altered.
* **Stated assumption**: `raw.orders.amount` is never NULL (`nn`).
  Without it the requirement is false (`assumption_needed`): the filter drops NULL rows.

The chain, every link a theorem of this file or of the specification:

1. `pipeline_correct` — the requirement is proved for the pipeline semantics (all
   permitted outcomes, strict and lenient evaluation, every row order).
2. `goal` — the proof obligation is *generated* from the stated specification and the
   implementation identity; the kernel checker of the example world accepts the proof
   artifact for exactly this goal, and that checker is proved sound (`c_sound`), using (1).
3. `verify_passes` — the requirement verification is established (evidence bound to the
   tool versions and to the digest of the specification).
4. `real_run_correct` — hence every successful output of a real engine that conforms to
   the pipeline semantics, on every input for which the stated assumption holds,
   satisfies the requirement. Whether the assumption holds on the real data is not
   established here: it is the assumption to be confirmed outside.

Rejections (stale evidence, unsupported constructs, ...) are general theorems of
`Flowtract.Verification` and `Flowtract.Rejections`, not examples here.

All fixtures (digests, identities, the checker world) are example data, not product
behaviour.
-/

namespace Flowtract.Examples.EndToEnd

open Flowtract Flowtract.GoogleSql Flowtract.Pipeline

/-! ## Pipeline and requirement -/

/-- `SELECT amount FROM raw.orders WHERE NOT (amount IS NULL)`. -/
def qStg : Query :=
  { source := "raw.orders", select := [.col 0], filter := Expr.not (Expr.isNull .int64 (.col 0)) }

/-- `SELECT amount FROM stg.orders`. -/
def qMart : Query := keepAll "stg.orders"

def nodes : List (String × Query) := [("stg.orders", qStg), ("mart.sales", qMart)]

def cat : Catalog := fun x => if x = "raw.orders" then some [.int64] else none

/-- The `amount` column of a row, as a one-column row. -/
def firstCol (r : Row) : Row := [r[0]?.getD none]

/-- `ORDERS-PRESERVED`: the target is, as a bag, the first column of `raw.orders`. -/
def post (db : Database) (t : Table) : Prop :=
  ∃ rows, db "raw.orders" = some rows ∧ List.Perm (rows.map firstCol) t

/-- The stated assumption: `raw.orders` exists and its `amount` is never NULL.

意味: 明示された前提「`raw.orders` があり、どの行でも `amount` 列に NULL でない値が入っている」。

例: 金額 120、80、120 の 3 行からなる `raw.orders` を持つデータベースは、この前提を満たす。 -/
def nn (db : Database) : Prop :=
  ∃ rows, db "raw.orders" = some rows ∧ ∀ r ∈ rows, ∃ x, r[0]? = some (some x)

/-- A row with an amount passes the filter of `stg.orders` and keeps the amount. -/
theorem stg_row {env : Env} (hreg : env.reg.IncludesCore) (r : Row) (d : Datum)
    (hd : r[0]? = some (some d)) (x : Option Row) (h : qStg.RowSem env r x) :
    x = some (firstCol r) := by
  obtain ⟨v, hv, hcase⟩ := h
  have hnull : ∀ x, (Expr.isNull .int64 (.col 0)).Sem env r x ↔ x = .ok (Value.bool false) := by
    intro x
    rw [isNull_col_sem hreg .int64 0 r x, hd]
    rfl
  have hv' : v = Value.bool true :=
    Except.ok.inj ((not_sem hreg _ r _ hnull _).1 hv)
  subst hv'
  rcases hcase with ⟨_, out, hout, rfl⟩ | ⟨b, hb, hne, _⟩
  · simp only [qStg, Expr.SemAll, Expr.Sem, hd] at hout
    obtain ⟨w, rest, rfl, rfl, hout⟩ := hout
    cases okAll_inj (ws := [some d]) hout
    simp [firstCol, hd]
  · cases hb
    exact absurd rfl hne

/-- `mart.sales` copies the first column. -/
theorem mart_row {env : Env} (r : Row) (v : Value) (hv : r[0]? = some v) (x : Option Row)
    (h : qMart.RowSem env r x) : x = some (firstCol r) := by
  obtain ⟨w, hw, hcase⟩ := h
  simp only [qMart, keepAll, Expr.Sem] at hw
  cases hw
  rcases hcase with ⟨_, out, hout, rfl⟩ | ⟨b, hb, hne, _⟩
  · simp only [qMart, keepAll, Expr.SemAll, Expr.Sem, hv] at hout
    obtain ⟨w, rest, rfl, rfl, hout⟩ := hout
    cases okAll_inj (ws := [v]) hout
    simp [firstCol, hv]
  · cases hb
    exact absurd rfl hne

/-- 題名: 例: 中核の関数を含む登録簿で、NULL を除いて写す 2 段のパイプラインは、金額が NULL でないという前提のもとで、成功した実行の出力が入力の金額の列と多重集合として一致する

(1) The requirement holds for every successful outcome the pipeline semantics permits,
for every input satisfying the stated assumption, in every registry that includes the
core entries and in every execution context. -/
theorem pipeline_correct (env : Env) (hreg : env.reg.IncludesCore) :
    PartialCorrect (dagSem (nodeSem (srcSem env)) (tables nodes) "mart.sales") ⟨nn, post, false⟩ := by
  intro db t hadm hrun
  obtain ⟨rows, hrows, hnn⟩ := hadm
  refine ⟨rows, hrows, ?_⟩
  obtain ⟨o', hr, ho⟩ := hrun
  cases hr with
  | fail _ => simp [output] at ho
  | diverge _ => simp [output] at ho
  | step h1 hr2 =>
    rename_i t1
    cases hr2 with
    | fail _ => simp [output] at ho
    | diverge _ => simp [output] at ho
    | step h2 hr3 =>
      rename_i t2
      cases hr3
      have ht : t2 = t := by simpa [output, setTable] using ho
      subst ht
      have p1 := success_of_rowFun env qStg ⟨rfl, rfl⟩ db rows hrows (fun r => some (firstCol r))
        (fun r hr x hx => by
          obtain ⟨d, hd⟩ := hnn r hr
          exact stg_row hreg r d hd x hx) t1 h1
      have p1' : List.Perm (rows.map firstCol) t1 := by simpa using p1
      have p2 := success_of_rowFun env qMart ⟨rfl, rfl⟩ (setTable db "stg.orders" t1) t1
        (by simp [setTable, qMart, keepAll]) (fun r => some (firstCol r))
        (fun r hr x hx => by
          obtain ⟨r₀, _, rfl⟩ := List.mem_map.1 (p1'.mem_iff.2 hr)
          exact mart_row _ _ rfl x hx) t2 h2
      have p2' : List.Perm (t1.map firstCol) t2 := by simpa using p2
      have hid : (rows.map firstCol).map firstCol = rows.map firstCol := by
        simp [firstCol]
      exact (hid ▸ p1'.map firstCol).trans p2'

/-! ## The example world -/

/-- The core registry and the execution context of the example. -/
def env₁ : Env := ⟨Registry.core, ⟨0, "UTC", "", fun _ => none⟩⟩

def stmt : Digest := "req:mart.sales:orders-preserved"

def aNN : String × Digest := ("raw.orders.amount-not-null", "assume:amount-not-null")

def pE : PropSpec :=
  { id := "ORDERS-PRESERVED", kind := .post, statement := stmt, localAssumptions := [] }

/-- Example data: three orders, one amount twice. -/
def dbE : Database := fun t =>
  if t = "raw.orders" then some [[Value.int 120], [Value.int 80], [Value.int 120]] else none

/-- Data violating the assumption: one order without amount. -/
def dbNull : Database := fun t => if t = "raw.orders" then some [[none]] else none

/-- The definition of the stated assumption: it declares `raw.orders`, the only table it
is about, and is evaluated on the input restricted to that table. -/
def nnDef : AssumptionDef := { tables := ["raw.orders"], pred := nn }

/-- The assumption depends on `raw.orders` only: on any database it holds exactly if `nn`
holds. -/
theorem nnDef_holds (db : Database) : nnDef.holds db ↔ nn db := by
  simp [AssumptionDef.holds, nnDef, nn, restrictTo]

def lib : ReqLib where
  req st := if st = stmt then some ⟨"mart.sales", [⟨"amount", .int64⟩], post⟩ else none
  assume a := if a = aNN then some nnDef else none

def resolveE : Digest → Option (NodeProgram Query) := fun d =>
  if d = "sql:stg" then some (.table qStg) else if d = "sql:mart" then some (.table qMart) else none

def E : Elab := ⟨env₁, core_consistent, resolveE, lib⟩

def closureE : List (String × Digest) := [("stg.orders", "sql:stg"), ("mart.sales", "sql:mart")]

open Dependency in
def graphE : Graph :=
  { nodes := [{ name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"],
                sqlRefs := ["stg.orders"], sqlDigest := "sql:mart" },
              { name := "stg.orders", kind := .view, aliases := [], declaredDeps := ["raw.orders"],
                sqlRefs := ["raw.orders"], sqlDigest := "sql:stg" }],
    sources := ["raw.orders"] }

def impl : ImplIdentity :=
  { implRevision := "impl:1", compiledArtifact := "artifact:1",
    closure := closureE, configuration := "config:1", semanticsDigest := "semantics:example",
    toolVersions := [("lean", "4.36.0"), ("flowtract", "0.7")] }

def spec : SpecIdentity :=
  { target := "mart.sales", specDigest := "spec:1", propositions := [pE],
    commonAssumptions := [aNN],
    unformalized := ["売上金額の通貨は円である"] }

/-- (2) The generated proof obligation. -/
def goal : Goal := genGoal spec impl.version pE [aNN]

theorem nn_dbE : nn dbE := by
  unfold nn
  refine ⟨[[Value.int 120], [Value.int 80], [Value.int 120]], by simp [dbE], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

def c : Checkers where
  kernel g prf := prf == "proof:orders-preserved" && g == goal
  audit _ := true
  counterexample _ _ := false
  satWitness as d := d == "witness:three-orders" && as.all (· == aNN)
  satRefutation _ _ := false
  resolve := resolveE
  lib := lib
  registry := Registry.core
  semantics := "semantics:example"
  catalog _ := cat
  graph d := if d == "artifact:1" then some graphE else none
  outputColumns d t := if d == "artifact:1" && t == "mart.sales" then some [⟨"amount", .int64⟩] else none
  config d := if d == "config:1" then
    some ⟨true, supportedDialect, supportedEngine⟩ else none
  spec d t := if d == "spec:1" && t == "mart.sales" then some spec else none

theorem pipelineNodes_E : pipelineNodes resolveE closureE = some (tables nodes) := by decide

/-- 題名: 例: この例の検査器の一式は健全であり、カーネル検査と監査が受け入れる証明の目標は成り立つ

(2) The checkers of the example world are sound: in particular a proof that the kernel
checker accepts and the audit passes is one for the generated goal, whose meaning is established by
`pipeline_correct`. -/
theorem c_sound : CheckersSound E c where
  kernel := by
    intro g prf hk _
    simp only [c, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨_, rfl⟩ := hk
    show Goal.denote E goal
    simp only [Goal.denote, goal, genGoal, pE]
    refine ⟨⟨"mart.sales", [⟨"amount", .int64⟩], post⟩, dagSem (nodeSem (srcSem env₁)) (tables nodes) "mart.sales", by simp [E, lib, stmt],
      rfl, by simp [versionSem, E, impl, ImplIdentity.version, spec, pipelineNodes_E], ?_⟩
    intro db t hadm hrun
    refine pipeline_correct env₁ core_includesCore db t ?_ hrun
    obtain ⟨d, hd, hp⟩ := hadm aNN (by simp)
    have hd' : d = nnDef := by simpa [E, lib] using hd.symm
    subst hd'
    exact (nnDef_holds db).1 hp
  counterexample := by intro _ _ h; simp [c] at h
  satWitness := by
    intro as d h
    simp only [c, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨dbE, fun a ha => ?_⟩
    have := h.2 a ha
    subst this
    exact ⟨nnDef, by simp [E, lib], (nnDef_holds dbE).2 nn_dbE⟩
  satRefutation := by intro _ _ h; simp [c] at h
  resolve := rfl
  lib := rfl
  registry := rfl

/-! ## Request -/

-- The decision below unfolds the whole request; the default limit of the elaborator is
-- too low for it.
set_option maxRecDepth 100000

def ev : ProofEvidence :=
  { key := pE.key, binding := genBinding spec impl, goal := goal,
    artifact := .proof "proof:orders-preserved" [aNN],
    statedSat := .witness "witness:three-orders", usedSat := .witness "witness:three-orders" }

def req : Request :=
  { target := "mart.sales", spec := spec, impl := impl,
    closureOrder := ["stg.orders", "mart.sales"], evidence := [ev] }

/-- 題名: 例: 一連の流れの例の要件検証は成立する

(3) The requirement verification is established. -/
theorem verify_passes : verify c req = true := by decide

/-- The evidence declares exactly the generated goal and carries the provenance of this
run (tool versions, digest of the specification). -/
theorem evidence_is_generated :
    ev.goal = genGoal spec impl.version pE [aNN] ∧ ev.binding = genBinding spec impl :=
  ⟨rfl, rfl⟩

/-- 題名: 例: パイプラインの意味論に従う実エンジンの成功した出力は、金額が NULL でない入力について、入力の金額の列と多重集合として一致する

(4) Every successful output of a real engine that conforms to the pipeline semantics,
on an input for which the stated assumption holds, is the bag of order amounts of
`raw.orders`. The external obligations used are engine conformance (`hconf`) and that the
stated assumption holds on the data (`hnn`), which Flowtract does not confirm; the
soundness of the example checkers is proved (`c_sound`). -/
theorem real_run_correct (real : Semantics Database Table)
    (hconf : EngineConformance real (dagSem (nodeSem (srcSem env₁)) (tables nodes) "mart.sales"))
    (db : Database) (hnn : nn db) (t : Table) (hrun : real db (.success t)) : post db t := by
  obtain ⟨hden, _⟩ := verify_semantic_sound E c c_sound (verify c) (verify_isSound c) req
    verify_passes pE (by simp [req, spec])
  simp only [Goal.denote, genGoal, pE] at hden
  obtain ⟨rd, sem, hrd, _, hsem, hpc⟩ := hden
  have hrd' : rd = ⟨"mart.sales", [⟨"amount", .int64⟩], post⟩ := by simpa [E, lib, stmt] using hrd.symm
  have hsem' : sem = dagSem (nodeSem (srcSem env₁)) (tables nodes) "mart.sales" := by
    have : versionSem E req.impl.version req.spec.target =
        some (dagSem (nodeSem (srcSem env₁)) (tables nodes) "mart.sales") := by
      simp [versionSem, E, req, impl, ImplIdentity.version, spec, pipelineNodes_E]
    exact Option.some.inj (hsem.symm.trans this)
  subst hrd'
  subst hsem'
  refine hpc db t ?_ (hconf _ _ hrun)
  intro a ha
  have ha' : a = aNN := by simpa [SpecIdentity.statedFor, req, spec, pE] using ha
  subst ha'
  exact ⟨nnDef, by simp [E, lib], (nnDef_holds db).2 hnn⟩

/-- On the example data the output is `120, 80, 120` in some order. -/
theorem real_run_three_orders (real : Semantics Database Table)
    (hconf : EngineConformance real (dagSem (nodeSem (srcSem env₁)) (tables nodes) "mart.sales"))
    (t : Table) (hrun : real dbE (.success t)) :
    List.Perm [[Value.int 120], [Value.int 80], [Value.int 120]] t := by
  obtain ⟨rows, hrows, hp⟩ := real_run_correct real hconf dbE nn_dbE t hrun
  have hrows' : rows = [[Value.int 120], [Value.int 80], [Value.int 120]] := by
    simpa [dbE] using hrows.symm
  subst hrows'
  simpa [firstCol] using hp

/-! ## The assumption is necessary -/

/-- 題名: 例: 金額が NULL でないという前提を外すと、「注文の金額が欠けずに出力される」という要件は成り立たない

The stated assumption is necessary: without it the requirement is false (the NULL
row is dropped by the filter, so an order is lost). -/
theorem assumption_needed :
    ¬ PartialCorrect (dagSem (nodeSem (srcSem env₁)) (tables nodes) "mart.sales") ⟨fun _ => True, post, false⟩ := by
  intro h
  have hc : Conforms cat dbNull := by
    intro tb k hk
    simp only [cat] at hk
    split at hk
    · rename_i htb
      subst htb
      cases hk
      refine ⟨[[none]], by simp [dbNull], fun r hr => ?_⟩
      simp only [List.mem_singleton] at hr
      subst hr
      exact argsTyped_hasSchema (vs := [none]) (ts := [.int64]) ⟨Value.null_hasType _, trivial⟩
    · cases hk
  have hrun := exactDag_run env₁ core_consistent nodes cat (by decide) dbNull hc
  have hout : runExact env₁.reg nodes dbNull "mart.sales" = some [] := by decide
  have hsem : dagSem (nodeSem (srcSem env₁)) (tables nodes) "mart.sales" dbNull (.success []) :=
    ⟨_, hrun, by simp [output, hout]⟩
  obtain ⟨rows, hrows, hp⟩ := h dbNull [] trivial hsem
  have hrows' : rows = [[none]] := by simpa [dbNull] using hrows.symm
  subst hrows'
  simp at hp

end Flowtract.Examples.EndToEnd
