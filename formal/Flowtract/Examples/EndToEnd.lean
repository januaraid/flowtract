import Flowtract.Bound
import Flowtract.CheckSql
import Flowtract.TrustBoundary

/-!
# Flowtract.Examples.EndToEnd — a non-trivial requirement from SQL to release (F1 / N-25)

One complete, machine-checked path through the specification, with a requirement whose
postcondition is **not** trivial and whose approved assumption is **necessary**:

* **Pipeline** (two nodes, compiled SQL resolved to the formalized fragment):
  `stg.orders  := SELECT amount FROM raw.orders WHERE NOT (amount IS NULL)`,
  `mart.sales  := SELECT amount FROM stg.orders`.
* **Requirement** `ORDERS-PRESERVED` (postcondition): `mart.sales` is, as a bag, the
  `amount` column of `raw.orders` — no order is lost, duplicated or altered.
* **Approved assumption**: `raw.orders.amount` is never NULL (`Assumption.notNull`).
  Without it the requirement is false (`assumption_needed`): the filter drops NULL rows.

The chain, every link a theorem of this file or of the specification:

1. `pipeline_correct` — the requirement is proved for the pipeline semantics (all
   permitted outcomes, strict and lenient evaluation, every row order).
2. `goal` — the proof obligation is *generated* from the approved specification and the
   implementation identity; the kernel checker of the example world accepts the proof
   artifact for exactly this goal, and that checker is proved sound (`c_sound`), using (1).
3. The data check of the assumption is the *generated check query*; its soundness is
   derived (`CheckSql`, G-4), not assumed.
4. `gate_passes` / `release_passes` — the bound proof gate and the bound release gate
   accept the request (evidence bound to tool versions and requirement commit, natural-
   language source, human approval in the lifecycle, check on the release snapshot,
   organizational approval).
5. `real_run_correct` — hence every successful output of a real engine that conforms to
   the pipeline semantics, on the data of the release snapshot, satisfies the requirement.
6. `test_replaceable` / `test_holds` — the existing row-count test may be omitted, and
   its property holds for the real run.

The assumption is necessary (`assumption_needed`). Rejections (missing data check, stale
evidence, approval by an AI, edit after approval, ...) are general theorems of
`Flowtract.Gate`, `Flowtract.GateRejections` and `Flowtract.Bound`, not examples here.

All fixtures (digests, identities, the checker world) are example data, not product
behaviour.
-/

namespace Flowtract.Examples.EndToEnd

open Flowtract Flowtract.Sql Flowtract.Pipeline

/-! ## Pipeline and requirement -/

def qStg : Query :=
  { source := "raw.orders", select := [.col 0], filter := .not (.isNull (.col 0)) }

def qMart : Query := { source := "stg.orders", select := [.col 0], filter := .const .T }

def nodes : List (String × Query) := [("stg.orders", qStg), ("mart.sales", qMart)]

def cat : Arity := fun x => if x = "raw.orders" then some 1 else none

theorem nodes_exact : exactDag cat nodes = true := by decide

/-- The `amount` column of a row, as a one-column row. -/
def firstCol (r : Row) : Row := [r[0]?.getD none]

/-- `ORDERS-PRESERVED`: the target is, as a bag, the first column of `raw.orders`. -/
def post (db : Database) (t : Table) : Prop :=
  ∃ rows, db "raw.orders" = some rows ∧ List.Perm (rows.map firstCol) t

/-- The approved assumption: `raw.orders.amount` is never NULL. -/
def nn : Assumption.Assumption := .notNull "raw.orders" 0

theorem filterMap_eq_map_of {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | x :: xs, h => by
    simp [h x List.mem_cons_self,
      filterMap_eq_map_of xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Every successful output of an exact DAG is, up to row order, the canonical result. -/
theorem exactDag_success (fnSem : FnSem) (ns : List (String × Query)) (env : Arity)
    (h : exactDag env ns = true) (target : String) (db : Database) (hc : Conforms env db)
    (t : Table) (hs : dagSem (srcSem fnSem) ns target db (.success t)) :
    ∃ t₀, runExact fnSem ns db target = some t₀ ∧ List.Perm t₀ t := by
  obtain ⟨o', hr, ho⟩ := hs
  obtain ⟨d, d', hd, rfl, he⟩ := exactDag_det fnSem ns env h db db hc (DbEq.refl db) _ _
    (exactDag_run fnSem ns env h db hc) hr
  cases hd
  rcases he target with ⟨_, h2⟩ | ⟨a, b, ha, hb, hp⟩
  · simp [output, h2] at ho
  · simp only [output, hb, Outcome.success.injEq] at ho
    subst ho
    exact ⟨a, ha, hp⟩

theorem conforms_of_nn {db : Database} (h : nn.Holds db) : Conforms cat db := by
  obtain ⟨rows, hrows, hall⟩ := h
  intro tb k hk
  simp only [cat] at hk
  split at hk
  · rename_i htb
    subst htb
    cases hk
    refine ⟨rows, hrows, fun r hr => ?_⟩
    obtain ⟨x, hx⟩ := hall r hr
    cases r with
    | nil => simp at hx
    | cons a as => simp
  · cases hk

/-- (1) The requirement holds for every successful outcome the pipeline semantics permits,
for every input satisfying the approved assumption, whatever the opaque functions mean. -/
theorem pipeline_correct (fnSem : FnSem) :
    PartialCorrect (dagSem (srcSem fnSem) nodes "mart.sales") ⟨nn.Holds, post, false⟩ := by
  intro db t hadm hrun
  have hc := conforms_of_nn hadm
  obtain ⟨rows, hrows, hnn⟩ := hadm
  obtain ⟨t₀, ht₀, hp⟩ := exactDag_success fnSem nodes cat nodes_exact "mart.sales" db hc t hrun
  have h1 : stepExact fnSem qStg db = rows.map firstCol := by
    have hsrc : db qStg.source = some rows := hrows
    simp only [stepExact, hsrc]
    apply filterMap_eq_map_of
    intro r hr
    obtain ⟨x, hx⟩ := hnn r hr
    simp [rowResult, qStg, Cond.evalStrict, Expr.eval, evalSelect, hx, firstCol, Truth.not,
      bind, Except.bind, pure, Except.pure]
  have h2 : stepExact fnSem qMart (setTable db "stg.orders" (rows.map firstCol)) =
      rows.map firstCol := by
    have hsrc : setTable db "stg.orders" (rows.map firstCol) qMart.source =
        some (rows.map firstCol) := by simp [setTable, qMart]
    simp only [stepExact, hsrc]
    rw [filterMap_eq_map_of (g := id)]
    · simp
    · intro y hy
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hy
      simp [rowResult, qMart, Cond.evalStrict, Expr.eval, evalSelect, firstCol, bind,
        Except.bind, pure, Except.pure]
  have hout : runExact fnSem nodes db "mart.sales" = some (rows.map firstCol) := by
    show setTable (setTable db "stg.orders" (stepExact fnSem qStg db)) "mart.sales"
      (stepExact fnSem qMart (setTable db "stg.orders" (stepExact fnSem qStg db))) "mart.sales" = _
    rw [h1, h2]
    simp [setTable]
  rw [hout] at ht₀
  cases ht₀
  exact ⟨rows, hrows, hp⟩

/-! ## The example world -/

def fn₀ : FnSem := fun _ _ => .error .unformalized

def stmt : Digest := "req:mart.sales:orders-preserved"

def aNN : String × Digest := ("raw.orders.amount-not-null", "assume:amount-not-null")

def pE : PropSpec :=
  { id := "ORDERS-PRESERVED", kind := .post, statement := stmt, localAssumptions := [] }

def lib : ReqLib where
  req st := if st = stmt then some ⟨"mart.sales", 1, post⟩ else none
  pres _ := none
  assume a := if a = aNN then some ⟨nn.Holds, false⟩ else none

def resolveE : Digest → Option Query := fun d =>
  if d = "sql:stg" then some qStg else if d = "sql:mart" then some qMart else none

def E : Elab := ⟨fn₀, resolveE, lib⟩

def closureE : List (String × Digest) := [("stg.orders", "sql:stg"), ("mart.sales", "sql:mart")]

open Dependency in
def graphE : Graph :=
  { nodes := [{ name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"],
                sqlRefs := ["stg.orders"], sqlDigest := "sql:mart" },
              { name := "stg.orders", kind := .view, aliases := [], declaredDeps := ["raw.orders"],
                sqlRefs := ["raw.orders"], sqlDigest := "sql:stg" }],
    sources := ["raw.orders"] }

def impl : ImplIdentity :=
  { implCommit := "impl:1", compiledArtifact := "artifact:1", baseline := none,
    closure := closureE, configuration := "config:1", semanticsVersion := supportedSemantics,
    toolVersions := [("lean", "4.36.0"), ("flowtract", "0.7")] }

def spec : SpecIdentity :=
  { target := "mart.sales", reqCommit := "req:1", baseReqCommit := none, mode := .full,
    propositions := [pE], commonAssumptions := [aNN], observationScope := none,
    preservationStatement := none, preservationAssumptions := [] }

/-- (2) The generated proof obligation. -/
def goal : Goal := genGoal spec impl.version pE [aNN]

/-- Data of the release snapshot: three orders, one amount twice. -/
def dbE : Database := fun t =>
  if t = "raw.orders" then some [[some 120], [some 80], [some 120]] else none

def snapE : Snapshot := [("raw.orders", "snapshot:7")]

theorem nn_dbE : nn.Holds dbE := by
  refine ⟨[[some 120], [some 80], [some 120]], by simp [dbE], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- (3) Real-world side of the data check: the generated check query, run by an engine
that conforms to the source semantics, on the data the snapshot denotes. -/
def m : CheckSql.Model where
  fnSem := fn₀
  dbOf s := if s = snapE then dbE else fun _ => none
  decode a := if a = aNN then some nn else none
  engine s q o := srcSem fn₀ q (if s = snapE then dbE else fun _ => none) o

def σ : Interp where
  E := E
  holdsOn := m.holdsOn
  attested a := a.record = "signature:ok"

def c : Checkers where
  kernel g prf := prf == "proof:orders-preserved" && g == goal
  audit _ := true
  counterexample _ _ := false
  satWitness as d := d == "witness:three-orders" && as.all (· == aNN)
  satRefutation _ _ := false
  resolve := resolveE
  lib := lib
  catalog _ := cat
  graph d := if d == "artifact:1" then some graphE else none
  config d := if d == "config:1" then some ⟨supportedSemantics, true⟩ else none
  reqStore cm t := if cm == "req:1" && t == "mart.sales" then some ⟨[pE], [aNN]⟩ else none
  reqLog _ _ _ := none
  baselineOf _ _ := none
  factors _ _ := false
  dataCheck s a _ d :=
    if s == snapE && a == aNN && d == "check:0-violations" then some true else none
  policy t := if t == "mart.sales" then some ⟨[], ["release-manager"]⟩ else none
  attestation a := if a.record == "signature:ok" then some true else none

theorem m_conformant : m.Conformant := fun _ _ _ h => h

theorem c_faithful : CheckSql.Faithful m c.dataCheck where
  pass := by
    intro s a ctx d h
    simp only [c] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hs, ha⟩, _⟩ := hcond
      subst hs
      subst ha
      refine ⟨nn, by simp [m], ?_⟩
      have := Assumption.check_complete fn₀ nn dbE nn_dbE
      simpa [m, Assumption.CheckPasses] using this
    · cases h
  fail := by
    intro s a ctx d h
    simp only [c] at h
    split at h <;> cases h

theorem pipelineNodes_E : pipelineNodes resolveE closureE = some nodes := by decide

/-- (2) The checkers of the example world are sound: in particular the kernel checker
accepts a proof only for the generated goal, whose meaning is established by
`pipeline_correct`. -/
theorem c_sound : CheckersSound σ c where
  kernel := by
    intro g prf hk _
    simp only [c, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨_, rfl⟩ := hk
    show Goal.denote E goal
    simp only [Goal.denote, goal, genGoal, pE, ObligationKind.goalKind]
    refine ⟨⟨"mart.sales", 1, post⟩, dagSem (srcSem fn₀) nodes "mart.sales", by simp [E, lib, stmt],
      rfl, by simp [versionSem, E, impl, ImplIdentity.version, spec, pipelineNodes_E], ?_⟩
    intro db t hadm hrun
    refine pipeline_correct fn₀ db t ?_ hrun
    obtain ⟨d, hd, hp⟩ := hadm aNN (by simp)
    have hd' : d = ⟨nn.Holds, false⟩ := by simpa [E, lib] using hd.symm
    subst hd'
    exact hp
  counterexample := by intro _ _ h; simp [c] at h
  satWitness := by
    intro as d h
    simp only [c, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨dbE, fun a ha => ?_⟩
    have := h.2 a ha
    subst this
    exact ⟨⟨nn.Holds, false⟩, by simp [σ, E, lib], nn_dbE⟩
  satRefutation := by intro _ _ h; simp [c] at h
  resolve := rfl
  lib := rfl
  factors := by intro _ _ h; simp [c] at h
  dataPass := CheckSql.dataPass m m_conformant c.dataCheck c_faithful
  dataFail := CheckSql.dataFail m m_conformant c.dataCheck c_faithful
  attPass := by
    intro a h
    show a.record = "signature:ok"
    by_cases hr : a.record = "signature:ok"
    · exact hr
    · simp [c, hr] at h
  attFail := by
    intro a h hh
    have hh' : a.record = "signature:ok" := hh
    simp [c, hh'] at h

theorem lib_agrees : CheckSql.LibAgrees σ.E m := by
  intro a A hA
  simp only [m] at hA
  split at hA
  · rename_i ha
    subst ha
    cases hA
    exact ⟨⟨nn.Holds, false⟩, by simp [σ, E, lib], fun _ h => h⟩
  · cases hA

/-! ## Bound request: binding, natural-language source, lifecycle -/

def nlE : NlSources := [(pE.key, "nl:orders-preserved")]

def subjectE : Digest := "subject:orders-preserved@req:1"

/-- Property of the existing test proposed for omission: the row count of `mart.sales`
equals the row count of `raw.orders`. -/
def testRowCount : Database → Table → Prop :=
  fun db t => ∃ rows, db "raw.orders" = some rows ∧ t.length = rows.length

def bc : BoundCheckers where
  base := c
  subject s n := if s == spec && n == nlE then subjectE else "subject:other"
  nlStore cm t := if cm == "req:1" && t == "mart.sales" then some nlE else none
  conformance _ _ := false
  impliesTest _ st td := st == stmt && td == "test:row-count"

def bσ : BoundInterp where
  base := σ
  test td := if td = "test:row-count" then some testRowCount else none

theorem bc_sound : BoundCheckersSound bσ bc where
  base := c_sound
  conformance := by intro _ _ h; simp [bc] at h
  impliesTest := by
    intro as st td h rd T hrd hT db t _ hpost
    simp only [bc, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hrd' : rd = ⟨"mart.sales", 1, post⟩ := by simpa [bσ, σ, E, lib] using hrd.symm
    have hT' : T = testRowCount := by simpa [bσ] using hT.symm
    subst hrd'
    subst hT'
    obtain ⟨rows, hrows, hp⟩ := hpost
    exact ⟨rows, hrows, by rw [← hp.length_eq, List.length_map]⟩

def binding : EvidenceBinding := genBinding spec impl

def ev : BoundEvidence :=
  { binding := binding,
    evidence := { key := pE.key, goal := goal, artifact := .proof "proof:orders-preserved" [aNN],
                  approvedSat := .witness "witness:three-orders",
                  usedSat := .witness "witness:three-orders" } }

/-- The requirement text was drafted by an AI assistant and approved by the human owner. -/
def history : List Lifecycle.Event :=
  [.edit (.ai "assistant") subjectE, .approve (.human "owner")]

def req : BoundRequest :=
  { target := "mart.sales", spec := spec, approval := some ⟨"owner", spec⟩, impl := impl,
    closureOrder := ["stg.orders", "mart.sales"], baselineClosureOrder := [], evidence := [ev],
    preservation := [], baselineEvidence := [], nl := nlE, initialContent := "draft",
    history := history }

def rel : BoundReleaseRequest :=
  { proof := req, snapshot := snapE, context := "context:prod",
    checks := [⟨aNN, snapE, "context:prod", "check:0-violations"⟩],
    attestations := [{ kind := .orgApproval, issuer := "release-manager", subject := impl,
                       snapshot := snapE, context := "context:prod", record := "signature:ok" }] }

/-- (4) The bound proof gate accepts. -/
theorem gate_passes : boundGate bc req = true := by decide

/-- (4) The bound release gate accepts. -/
theorem release_passes : boundReleaseGate bc rel = true := by decide

/-- The evidence declares exactly the generated bound goal (tool versions, requirement
commit, version identity, statement, assumptions). -/
theorem evidence_is_generated : ev.declared = genBoundGoal spec impl pE [aNN] := rfl

/-- G-3: recording the gate run makes the requirement artifact `Accepted`. -/
theorem accepted : Lifecycle.Accepted (Lifecycle.step (lifecycleState req) (gateRecord bc req)) :=
  (accepted_iff_boundGate bc req ((boundGate_iff bc req).1 gate_passes).lifecycle).2 gate_passes

/-- (5) Every successful output of a real engine that conforms to the pipeline semantics,
on the data of the release snapshot, is the bag of order amounts of `raw.orders`: here
`120, 80, 120` in some order. The only external obligations used are engine conformance
(`hconf`) and the soundness of the example checkers, which is proved (`c_sound`). -/
theorem real_run_correct (real : Semantics Database Table)
    (hconf : EngineConformance real (dagSem (srcSem fn₀) nodes "mart.sales"))
    (t : Table) (hrun : real dbE (.success t)) :
    List.Perm [[some 120], [some 80], [some 120]] t := by
  have hrel : releaseGate c rel.core = true :=
    boundRelease_core bc (boundReleaseGate bc) (boundReleaseGate_isSound bc) rel release_passes
  obtain ⟨rd, sem, hrd, hsem, hpost⟩ := CheckSql.release_post_on_snapshot σ c c_sound
    (releaseGate c) (fun x hx => (releaseGate_iff c x).1 hx) rel.core hrel m rfl lib_agrees pE
    (by simp [BoundReleaseRequest.core, BoundRequest.core, rel, req, spec]) rfl
  have hrd' : rd = ⟨"mart.sales", 1, post⟩ := by simpa [σ, E, lib, pE, stmt] using hrd.symm
  have hsem' : sem = dagSem (srcSem fn₀) nodes "mart.sales" := by
    have : versionSem σ.E rel.core.proof.impl.version rel.core.proof.spec.target =
        some (dagSem (srcSem fn₀) nodes "mart.sales") := by
      simp [versionSem, σ, E, BoundReleaseRequest.core, BoundRequest.core, rel, req, impl,
        ImplIdentity.version, spec, pipelineNodes_E]
    exact Option.some.inj (hsem.symm.trans this)
  subst hrd'
  subst hsem'
  have hdb : m.dbOf rel.core.snapshot = dbE := by
    simp [m, BoundReleaseRequest.core, rel]
  rw [hdb] at hpost
  obtain ⟨rows, hrows, hp⟩ := hpost t (hconf _ _ hrun)
  have hrows' : rows = [[some 120], [some 80], [some 120]] := by
    simpa [dbE] using hrows.symm
  subst hrows'
  simpa [firstCol] using hp

def rowCountTest : TestSpec :=
  { name := "mart.sales row count equals raw.orders", requirement := "ORDERS-PRESERVED",
    property := "test:row-count", failsOnError := false }

/-- (6) The row-count test may be omitted. -/
theorem test_replaceable : testReplaceable bc rel rowCountTest = true := by decide

/-- (6) … and its property holds for every successful output on every admissible input. -/
theorem test_holds : ∀ db tb, nn.Holds db →
    dagSem (srcSem fn₀) nodes "mart.sales" db (.success tb) → testRowCount db tb := by
  obtain ⟨p, hp, _, sem, hsem, hT, _⟩ := testReplaceable_sound bσ bc bc_sound rel rowCountTest
    testRowCount (by simp [bσ, rowCountTest]) test_replaceable
  have hp' : p = pE := by simpa [rel, req, spec] using hp
  subst hp'
  have hsem' : sem = dagSem (srcSem fn₀) nodes "mart.sales" := by
    have : versionSem bσ.base.E rel.proof.impl.version rel.proof.spec.target =
        some (dagSem (srcSem fn₀) nodes "mart.sales") := by
      simp [versionSem, bσ, σ, E, rel, req, impl, ImplIdentity.version, spec, pipelineNodes_E]
    exact Option.some.inj (hsem.symm.trans this)
  subst hsem'
  intro db tb hnn hrun
  refine hT db tb ?_ hrun
  intro a ha
  have ha' : a = aNN := by simpa [SpecIdentity.approvedFor, rel, req, spec, pE] using ha
  subst ha'
  exact ⟨⟨nn.Holds, false⟩, by simp [bσ, σ, E, lib], hnn⟩

/-! ## The assumption is necessary -/

/-- Data violating the assumption: one order without amount. -/
def dbNull : Database := fun t => if t = "raw.orders" then some [[none]] else none

/-- The approved assumption is necessary: without it the requirement is false (the NULL
row is dropped by the filter, so an order is lost). -/
theorem assumption_needed :
    ¬ PartialCorrect (dagSem (srcSem fn₀) nodes "mart.sales") ⟨fun _ => True, post, false⟩ := by
  intro h
  have hc : Conforms cat dbNull := by
    intro tb k hk
    simp only [cat] at hk
    split at hk
    · rename_i htb
      subst htb
      cases hk
      exact ⟨[[none]], by simp [dbNull], fun r hr => by simp at hr; subst hr; simp⟩
    · cases hk
  have hrun := exactDag_run fn₀ nodes cat nodes_exact dbNull hc
  have hout : runExact fn₀ nodes dbNull "mart.sales" = some [] := by decide
  have hsem : dagSem (srcSem fn₀) nodes "mart.sales" dbNull (.success []) :=
    ⟨_, hrun, by simp [output, hout]⟩
  obtain ⟨rows, hrows, hp⟩ := h dbNull [] trivial hsem
  have hrows' : rows = [[none]] := by simpa [dbNull] using hrows.symm
  subst hrows'
  simp at hp

end Flowtract.Examples.EndToEnd
