import Flowtract.GoogleSql.Core.Several
import Flowtract.Rejections
import Flowtract.TrustBoundary

/-!
# Flowtract.Examples.EndToEnd — a non-trivial requirement from SQL to the real run

One complete, machine-checked path through the specification, with a requirement whose
postcondition is **not** trivial and whose stated assumption is **necessary**:

* **Pipeline** (two nodes, in the core of the GoogleSQL semantics):
  `stg.orders  := SELECT amount FROM raw.orders WHERE NOT (amount IS NULL)`,
  `mart.sales  := SELECT amount FROM stg.orders`.
* **Requirement** `ORDERS-PRESERVED` (postcondition): `mart.sales` has, as a bag, the
  rows of `raw.orders` — no order is lost, duplicated or altered.
* **Stated assumption**: `raw.orders.amount` is never NULL (`nn`).
  Without it the requirement is false (`assumption_needed`): the filter drops NULL rows.

The chain, every link a theorem of this file or of the specification:

1. `pipeline_correct` — the requirement is proved for the pipeline semantics (every
   choice of the engine, every row order), together with normal execution.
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

open Flowtract Flowtract.Pipeline Flowtract.GoogleSql.Core

/-! ## Pipeline and requirement -/

/-- `SELECT amount FROM raw.orders WHERE NOT (amount IS NULL)`. -/
def qStg : Rel := .project [.col 0] (.filter (.call .not [.call .isNull [.col 0]]) (.scan "raw.orders"))

/-- `SELECT amount FROM stg.orders`. -/
def qMart : Rel := .project [.col 0] (.scan "stg.orders")

def nodes : Stages := [("stg.orders", .table qStg [.int64]), ("mart.sales", .table qMart [.int64])]

def cat : Catalog := fun x => if x = "raw.orders" then some [.int64] else none

/-- The nodes as the core runs them. -/
def closure : Closure := [("stg.orders", .table qStg [.int64]), ("mart.sales", .table qMart [.int64])]

/-- The outcomes the core permits for the target, in the world `w`.

意味: 世界 `w` で、ノードを順に実行したときの、対象のテーブルについての許される結果（中核の `Closure.Sem`）。 -/
def semOf (w : RunWorld) (target : String) : Semantics Database Table
  | db, .success t => Closure.Sem w closure target db (.success t)
  | db, .failure => Closure.Sem w closure target db .failure
  | _, .divergence => False

/-- `ORDERS-PRESERVED`: the target has, as a bag, the rows of `raw.orders`. -/
def post (db : Database) (t : Table) : Prop :=
  ∃ rows, db "raw.orders" = some rows ∧ List.Perm rows t

/-- The stated assumption: `raw.orders` exists, has its declared column, and its `amount` is never NULL.

意味: 明示された前提「`raw.orders` があり、どの行も INT64 の列 `amount` だけから成り、その値は NULL でない」。

例: 金額 120、80、120 の 3 行からなる `raw.orders` を持つデータベースは、この前提を満たす。 -/
def nn (db : Database) : Prop :=
  ∃ rows, db "raw.orders" = some rows ∧ ∀ r ∈ rows, r.Typed [.int64] ∧ r ≠ [none]

/-- The declarations the example is proved with. -/
def decls : Decls := { tables := cat }

abbrev stgPlan : Rel := .project [.col 0] (.filter (.conn false [.call .not [.call .isNull [.col 0]]]) (.scan "raw.orders"))
abbrev martPlan : Rel := .project [.col 0] (.scan "stg.orders")

/-- A row with an amount passes the filter of `stg.orders`. -/
theorem stg_row {env : Env} {r : Row} (ht : r.Typed [.int64]) (hn : r ≠ [none]) :
    ((Expr.conn false [.call .not [.call .isNull [.col 0]]]).eval env (Row.full []) r.full).val.isTrue = true := by
  match r, ht with
  | [some d], _ => rfl
  | [none], _ => exact absurd rfl hn

/-- Copying the only column of a row gives the row. -/
theorem copy_row {env : Env} {r : Row} (ht : r.Typed [.int64]) : rowOf (exprsOf env (Row.full []) [.col 0]) r = r := by
  match r, ht with
  | [_], _ => rfl

/-- 題名: 例: NULL を除いて写す 2 段のパイプラインは、金額が NULL でないという前提のもとで、必ず正常に終わり、出力は入力と多重集合として一致する

The requirement and normal execution, for every choice of the engine. -/
theorem pipeline_goal : Closure.Goal decls (fun _ => []) closure "mart.sales" (fun _ => nn) (fun _ => post) := by
  refine Closure.Goal.tables fun E db _ _ _ ⟨rows, hrows, hnn⟩ => ?_
  refine Closure.Steps.table stgPlan fun ch => ?_
  refine ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, fun he s hs => ?_⟩
  obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
  have hscan := Rel.scan_rows (w := E.at "stg.orders") (ch := (ch.kid 0).kid 0)
    (s := (Site.at (.top "stg.orders") 0).under (Expr.conn false [.call .not [.call .isNull [.col 0]]]).drops) (out := Row.full []) hrows
  have p1 : rows.Perm s := by
    rw [h1, (Rel.filter_rows (o := []) he).2, List.filter_eq_self.2 fun r hr =>
      let h := hnn r (hscan.mem_iff.1 hr); stg_row h.1 h.2] at hs
    refine hscan.symm.trans (.trans (.of_eq ?_) hs)
    exact (List.map_id _).symm.trans (List.map_congr_left fun r hr => (copy_row (hnn r (hscan.mem_iff.1 hr)).1).symm)
  refine Closure.Steps.table martPlan fun ch => ?_
  refine ⟨⟨trivial, exprsSafe_static (by decide)⟩, fun he t ht => ⟨t, by simp [Database.set], rows, hrows, ?_⟩⟩
  have hscan := Rel.scan_rows (n := "stg.orders") (w := E.at "mart.sales") (db := db.set "stg.orders" s) (t := s) (ch := ch.kid 0)
    (s := ((Site.at (.top "mart.sales") 0))) (out := Row.full []) (by simp [Database.set])
  rw [(Rel.project_rows (o := []) he).2] at ht
  refine p1.trans (hscan.symm.trans (.trans (.of_eq ?_) ht))
  exact (List.map_id _).symm.trans (List.map_congr_left fun r hr =>
    (copy_row (hnn r (p1.mem_iff.2 (hscan.mem_iff.1 hr))).1).symm)

/-- What the declarations ask of the inputs follows from the assumption. -/
theorem nn_fits {db : Database} (h : nn db) : decls.Fits db := by
  obtain ⟨rows, h1, h2⟩ := h
  intro n ts hn
  simp only [decls, cat] at hn
  split at hn
  · rename_i e; cases hn
    exact ⟨rows, e ▸ h1, fun r hr => ((Row.stored_asIs (by decide)).2 (h2 r hr).1).held⟩
  · cases hn

/-- The pipeline runs, no run fails, and every permitted content of the target satisfies the requirement. -/
theorem pipeline_holds (w : RunWorld) {db : Database} (h : nn db) :
    Closure.Holds w closure "mart.sales" db (post db) :=
  pipeline_goal.holds (fun _ _ hc => nomatch hc) (nn_fits h) (fun _ _ _ _ hi => nomatch hi) h
    fun st k hk => absurd hk (by simp [show Closure.sizes closure "mart.sales" = [] from by decide])

/-- 題名: 例: NULL を除いて写す 2 段のパイプラインは、金額が NULL でないという前提のもとで、成功した実行の出力が入力の行と多重集合として一致する

(1) The requirement holds for every successful outcome the pipeline semantics permits,
for every input satisfying the stated assumption, in every world. -/
theorem pipeline_correct (w : RunWorld) : PartialCorrect (semOf w "mart.sales") ⟨nn, post, false⟩ :=
  fun _ t h hrun => (pipeline_holds w h).post t hrun

/-! ## The example world -/

/-- A world in which no external call answers. -/
def world : RunWorld := ⟨fun _ => .ofDay 0 (by decide), .plain, fun _ _ _ => .error .external, fun _ => .plain⟩

def stmt : Digest := "req:mart.sales:orders-preserved"

def aNN : String × Digest := ("raw.orders.amount-not-null", "assume:amount-not-null")

def pE : PropSpec :=
  { id := "ORDERS-PRESERVED", kind := .post, statement := stmt, localAssumptions := [] }

/-- Example data: three orders, one amount twice. -/
def dbE : Database := fun t =>
  if t = "raw.orders" then some [[some (.int 120)], [some (.int 80)], [some (.int 120)]] else none

/-- Data violating the assumption: one order without amount. -/
def dbNull : Database := fun t => if t = "raw.orders" then some [[none]] else none

/-- The definition of the stated assumption: it declares `raw.orders`, the only table it
is about, says that the table is there, and is evaluated on the input restricted to that table. -/
def nnDef : Premise := ⟨.author, ["raw.orders"], .there, fun _ => nn⟩

/-- The assumption depends on `raw.orders` only: on any database it holds exactly if `nn`
holds. -/
theorem nnDef_holds [RunMoment] (w : RunWorld) (db : Database) : nnDef.holds w db ↔ nn db := by
  simp only [Premise.holds, nnDef, nn, restrictTo, List.mem_singleton, forall_eq, ↓reduceIte, and_iff_right_iff_imp]
  exact fun ⟨rows, h, _⟩ => by simp [h]

def lib : ReqLib where
  req st := if st = stmt then some ⟨"mart.sales", [⟨"amount", .int64⟩], post⟩ else none
  assume a := if a = aNN then some nnDef else none

def resolveE : Digest → Option Stage := fun d =>
  if d = "sql:stg" then some (.table qStg [.int64]) else if d = "sql:mart" then some (.table qMart [.int64]) else none

def E : Elab where
  sem w v target := (pipelineNodes resolveE v.closure).map fun _ => semOf w target
  resolve := resolveE
  lib := lib
  moment w := ⟨w.day "mart.sales", w.day⟩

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
  exact ⟨[[some (.int 120)], [some (.int 80)], [some (.int 120)]], by simp [dbE], by decide⟩

def c : Checkers where
  kernel g prf := prf == "proof:orders-preserved" && g == goal
  audit _ := true
  counterexample _ _ := false
  satWitness as d := d == "witness:three-orders" && as.all (· == aNN)
  satRefutation _ _ := false
  resolve := resolveE
  lib := lib
  contracts := []
  semantics := "semantics:example"
  catalog _ := cat
  graph d := if d == "artifact:1" then some graphE else none
  outputColumns d t := if d == "artifact:1" && t == "mart.sales" then some [⟨"amount", .int64⟩] else none
  config d := if d == "config:1" then
    some ⟨true, supportedDialect, supportedEngine⟩ else none
  spec d t := if d == "spec:1" && t == "mart.sales" then some spec else none

theorem pipelineNodes_E : pipelineNodes resolveE closureE = some nodes := by rfl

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
    refine ⟨⟨"mart.sales", [⟨"amount", .int64⟩], post⟩, by simp [E, lib, stmt], rfl, fun w =>
      ⟨semOf w "mart.sales", by simp [versionSem, E, impl, ImplIdentity.version, spec, pipelineNodes_E], ?_⟩⟩
    intro db t hadm hrun
    refine pipeline_correct w db t ?_ hrun
    obtain ⟨d, hd, hp⟩ := hadm aNN (by simp)
    have hd' : d = nnDef := by simpa [E, lib] using hd.symm
    subst hd'
    exact (@nnDef_holds (E.moment w) w db).1 hp
  counterexample := by intro _ _ h; simp [c] at h
  satWitness := by
    intro as d h
    simp only [c, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨world, dbE, trivial, fun a ha => ?_⟩
    have := h.2 a ha
    subst this
    exact ⟨nnDef, by simp [E, lib], (@nnDef_holds (E.moment world) world dbE).2 nn_dbE⟩
  satRefutation := by intro _ _ h; simp [c] at h
  resolve := rfl
  lib := rfl
  meaning := by
    intro w v target ns h
    have h' : pipelineNodes resolveE v.closure = some ns := h
    exact ⟨_, by simp [E, h']; rfl⟩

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

/-- 題名: 例: パイプラインの意味論に従う実エンジンの成功した出力は、金額が NULL でない入力について、入力の行と多重集合として一致する

(4) Every successful output of a real engine that conforms to the pipeline semantics in some world,
on an input for which the stated assumption holds, is the bag of the rows of
`raw.orders`. The external obligations used are engine conformance (`hconf`) and that the
stated assumption holds on the data (`hnn`), which Flowtract does not confirm; the
soundness of the example checkers is proved (`c_sound`). -/
theorem real_run_correct (w : RunWorld) (real : Semantics Database Table)
    (hconf : EngineConformance real (semOf w "mart.sales"))
    (db : Database) (hnn : nn db) (t : Table) (hrun : real db (.success t)) : post db t := by
  obtain ⟨hden, _⟩ := verify_semantic_sound E c c_sound (verify c) (verify_isSound c) req
    verify_passes pE (by simp [req, spec])
  simp only [Goal.denote, genGoal, pE] at hden
  obtain ⟨rd, hrd, _, hw⟩ := hden
  obtain ⟨sem, hsem, hpc⟩ := hw w
  have hrd' : rd = ⟨"mart.sales", [⟨"amount", .int64⟩], post⟩ := by simpa [E, lib, stmt] using hrd.symm
  have hsem' : sem = semOf w "mart.sales" := by
    have : versionSem E w req.impl.version req.spec.target = some (semOf w "mart.sales") := by
      simp [versionSem, E, req, impl, ImplIdentity.version, spec, pipelineNodes_E]
    exact Option.some.inj (hsem.symm.trans this)
  subst hrd'
  subst hsem'
  refine hpc db t ?_ (hconf _ _ hrun)
  intro a ha
  have ha' : a = aNN := by simpa [SpecIdentity.statedFor, req, spec, pE] using ha
  subst ha'
  exact ⟨nnDef, by simp [E, lib], (@nnDef_holds (E.moment w) w db).2 hnn⟩

/-- On the example data the output is `120, 80, 120` in some order. -/
theorem real_run_three_orders (w : RunWorld) (real : Semantics Database Table)
    (hconf : EngineConformance real (semOf w "mart.sales"))
    (t : Table) (hrun : real dbE (.success t)) :
    List.Perm [[some (.int 120)], [some (.int 80)], [some (.int 120)]] t := by
  obtain ⟨rows, hrows, hp⟩ := real_run_correct w real hconf dbE nn_dbE t hrun
  obtain rfl : _ = rows := Option.some.inj hrows
  exact hp

/-! ## The assumption is necessary -/

/-- 題名: 例: 金額が NULL でないという前提を外すと、「注文の金額が欠けずに出力される」という要件は成り立たない

The stated assumption is necessary: without it the requirement is false (the NULL
row is dropped by the filter, so an order is lost). -/
theorem assumption_needed :
    ¬ PartialCorrect (semOf world "mart.sales") ⟨fun _ => True, post, false⟩ := by
  intro h
  obtain ⟨rows, hrows, hp⟩ := h dbNull [] trivial ⟨fun _ => {}, by decide, by decide⟩
  obtain rfl : _ = rows := Option.some.inj hrows
  simp at hp

end Flowtract.Examples.EndToEnd
