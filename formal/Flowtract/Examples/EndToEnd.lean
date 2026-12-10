import Flowtract.Sql.CoreFns
import Flowtract.GateRejections
import Flowtract.Inheritance
import Flowtract.TestOmission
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
4. `gate_passes` / `release_passes` — the proof gate and the release gate
   accept the request (evidence bound to tool versions and requirement revision, accepted
   formalization record of the requirement text, human approval in the lifecycle, check on
   the release snapshot, organizational approval).
5. `real_run_correct` — hence every successful output of a real engine that conforms to
   the pipeline semantics, on the data of the release snapshot, satisfies the requirement.
6. `test_omittable` / `test_holds` — the existing row-count test may be omitted, and
   its property holds for the real run.

The assumption is necessary (`assumption_needed`). Rejections (missing data check, stale
evidence, approval by an AI, edit after approval, ...) are general theorems of
`Flowtract.Gate` and `Flowtract.GateRejections`, not examples here.

All fixtures (digests, identities, the checker world) are example data, not product
behaviour.
-/

namespace Flowtract.Examples.EndToEnd

open Flowtract Flowtract.Sql Flowtract.Pipeline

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

/-- The approved assumption: `raw.orders.amount` is never NULL. -/
def nn : Assumption.Assumption := .notNull "raw.orders" 0 .int64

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

/-- (1) The requirement holds for every successful outcome the pipeline semantics permits,
for every input satisfying the approved assumption, in every registry that includes the
core entries and in every execution context. -/
theorem pipeline_correct (env : Env) (hreg : env.reg.IncludesCore) :
    PartialCorrect (dagSem (srcSem env) nodes "mart.sales") ⟨nn.Holds, post, false⟩ := by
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

/-- Data of the release snapshot: three orders, one amount twice. -/
def dbE : Database := fun t =>
  if t = "raw.orders" then some [[Value.int 120], [Value.int 80], [Value.int 120]] else none

/-- Data violating the assumption: one order without amount. -/
def dbNull : Database := fun t => if t = "raw.orders" then some [[none]] else none

/-- Stored example data of the requirement: an input database and an output table. -/
def samples (d : Digest) : Option (Database × Table) :=
  if d = "sample:three-orders-kept" then
    some (dbE, [[Value.int 120], [Value.int 80], [Value.int 120]])
  else if d = "sample:duplicate-lost" then some (dbE, [[Value.int 120], [Value.int 80]])
  else if d = "sample:order-without-amount" then some (dbNull, [])
  else none

def lib : ReqLib where
  req st := if st = stmt then some ⟨"mart.sales", [.int64], post⟩ else none
  pres _ := none
  assume a := if a = aNN then some ⟨nn.Holds, false⟩ else none
  sample := samples

def resolveE : Digest → Option Query := fun d =>
  if d = "sql:stg" then some qStg else if d = "sql:mart" then some qMart else none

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
  { implRevision := "impl:1", compiledArtifact := "artifact:1", baseline := none,
    closure := closureE, configuration := "config:1", semanticsVersion := supportedSemantics,
    toolVersions := [("lean", "4.36.0"), ("flowtract", "0.7")] }

def spec : SpecIdentity :=
  { target := "mart.sales", reqRevision := "req:1", baseReqRevision := none, mode := .full,
    propositions := [pE], commonAssumptions := [aNN], observationScope := none,
    preservationStatement := none, preservationAssumptions := [] }

/-- (2) The generated proof obligation. -/
def goal : Goal := genGoal spec impl.version pE [aNN]

def snapE : Snapshot := [("raw.orders", "snapshot:7")]

theorem nn_dbE : nn.Holds dbE := by
  refine ⟨[[Value.int 120], [Value.int 80], [Value.int 120]], by simp [dbE], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- (3) Real-world side of the data check: the generated check query, run by an engine
that conforms to the source semantics, on the data the snapshot denotes. -/
def m : CheckSql.Model where
  env := env₁
  dbOf s := if s = snapE then dbE else fun _ => none
  decode a := if a = aNN then some nn else none
  engine s q o := srcSem env₁ q (if s = snapE then dbE else fun _ => none) o

/-! ## The requirement text and its formalization record (F2)

The record holds the whole source text of the requirement (`sourceE`) and its division
into four clauses, whose wording joined in order is the source text.

* **C1** "`mart.sales` holds the amount of every order of `raw.orders`: no order is lost,
  duplicated or altered." — formalized by the proposition `ORDERS-PRESERVED`.
* **C2** "Every order in `raw.orders` has an amount." — formalized by the approved
  assumption `raw.orders.amount-not-null`.
* **C3** "Amounts are in Japanese yen, tax included." — **excluded**: the currency is not
  in the data, so nothing about it is guaranteed.
* **C4** "The daily load must not fail." — ambiguous: is it a requirement on this table?
  The AI assistant raised question **Q1** and proposed to add a success obligation. The
  human owner decided otherwise: it is an operational target, not a requirement of this
  table. The clause is therefore **excluded**, and the view lists that a failing run is
  not covered.

Examples: three orders kept (satisfies), the duplicate amount lost (violates — the
requirement is about bags, not sets), an order without amount (outside the assumption). -/

def qSuccess : Authoring.Question :=
  { id := "Q1", raisedBy := .ai "assistant", text := "question:is-success-a-requirement",
    clauses := ["C4"],
    log := [.propose (.ai "assistant") "answer:add-success-obligation",
            .resolve (.human "owner") "decision:operational-target-not-a-requirement"] }

/-- The whole source text, as written. -/
def sourceE : String :=
  "mart.sales holds the amount of every order of raw.orders: no order is lost, duplicated or altered. Every order in raw.orders has an amount. Amounts are in Japanese yen, tax included. The daily load must not fail."

def c1 : Authoring.Clause :=
  ⟨"C1", "mart.sales holds the amount of every order of raw.orders: no order is lost, duplicated or altered. "⟩
def c2 : Authoring.Clause := ⟨"C2", "Every order in raw.orders has an amount. "⟩
def c3 : Authoring.Clause := ⟨"C3", "Amounts are in Japanese yen, tax included. "⟩
def c4 : Authoring.Clause := ⟨"C4", "The daily load must not fail."⟩

def recordE : Authoring.Formalization :=
  { source := sourceE,
    clauses := [c1, c2, c3, c4],
    links := [⟨"C1", .proposition pE.key⟩, ⟨"C1", .definition "def:first-column"⟩,
              ⟨"C2", .assumption aNN⟩],
    exclusions := [⟨"C3", "reason:currency-not-in-data"⟩, ⟨"C4", "reason:decided-in-Q1"⟩],
    definitions := ["def:first-column"],
    examples := [⟨"EX-KEPT", pE.key, .satisfies, "sample:three-orders-kept", "proof:sample-kept"⟩,
                 ⟨"EX-DUPLICATE-LOST", pE.key, .violates, "sample:duplicate-lost",
                   "proof:sample-duplicate-lost"⟩,
                 ⟨"EX-NO-AMOUNT", pE.key, .outOfScope, "sample:order-without-amount",
                   "proof:sample-no-amount"⟩],
    questions := [qSuccess] }

def subjectE : Digest := "subject:orders-preserved@req:1"

/-- Property of the existing test proposed for omission: the row count of `mart.sales`
equals the row count of `raw.orders`. -/
def testRowCount : Database → Table → Prop :=
  fun db t => ∃ rows, db "raw.orders" = some rows ∧ t.length = rows.length

def σ : Interp where
  E := E
  holdsOn := m.holdsOn
  attested a := a.record = "signature:ok"
  test td := if td = "test:row-count" then some testRowCount else none

def c : Checkers where
  kernel g prf := prf == "proof:orders-preserved" && g == goal
  audit _ := true
  counterexample _ _ := false
  satWitness as d := d == "witness:three-orders" && as.all (· == aNN)
  satRefutation _ _ := false
  resolve := resolveE
  lib := lib
  registry := Registry.core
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
  subject s f := if s == spec && f == recordE then subjectE else "subject:other"
  recordStore cm t := if cm == "req:1" && t == "mart.sales" then some recordE else none
  dependencies st := if st == stmt then some ["def:first-column"]
    else if st == aNN.2 then some [] else none
  exampleCheck as st k d prf := as == [aNN] && st == stmt &&
    ((k == .satisfies && d == "sample:three-orders-kept" && prf == "proof:sample-kept") ||
     (k == .violates && d == "sample:duplicate-lost" && prf == "proof:sample-duplicate-lost") ||
     (k == .outOfScope && d == "sample:order-without-amount" && prf == "proof:sample-no-amount"))
  conformance _ _ := false
  testDef td := if td == "test:row-count" then some ("mart.sales", false) else none
  impliesTest _ st td := st == stmt && td == "test:row-count"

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
      have := Assumption.check_complete (env := env₁) core_includesCore nn dbE nn_dbE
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
    refine ⟨⟨"mart.sales", [.int64], post⟩, dagSem (srcSem env₁) nodes "mart.sales", by simp [E, lib, stmt],
      rfl, by simp [versionSem, E, impl, ImplIdentity.version, spec, pipelineNodes_E], ?_⟩
    intro db t hadm hrun
    refine pipeline_correct env₁ core_includesCore db t ?_ hrun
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
  registry := rfl
  factors := by intro _ _ h; simp [c] at h
  dataPass := CheckSql.dataPass m core_includesCore m_conformant c.dataCheck c_faithful
  dataFail := CheckSql.dataFail m core_includesCore m_conformant c.dataCheck c_faithful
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
  conformance := by intro _ _ h; simp [c] at h
  testDef := by
    intro td _ h
    by_cases htd : td = "test:row-count"
    · exact ⟨testRowCount, by simp [σ, htd]⟩
    · simp [c, htd] at h
  impliesTest := by
    intro as st td h rd T hrd hT db t _ hpost
    simp only [c, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hrd' : rd = ⟨"mart.sales", [.int64], post⟩ := by simpa [σ, E, lib] using hrd.symm
    have hT' : T = testRowCount := by simpa [σ] using hT.symm
    subst hrd'
    subst hT'
    obtain ⟨rows, hrows, hp⟩ := hpost
    exact ⟨rows, hrows, by rw [← hp.length_eq, List.length_map]⟩
  exampleCheck := by
    intro as st k d prf h _
    simp only [c, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hcase⟩ := h
    have hreq : σ.E.lib.req stmt = some ⟨"mart.sales", [.int64], post⟩ := by simp [σ, E, lib]
    have hadm : asDenote σ.E [aNN] dbE := by
      intro a ha
      have ha' : a = aNN := by simpa using ha
      subst ha'
      exact ⟨⟨nn.Holds, false⟩, by simp [σ, E, lib], nn_dbE⟩
    rcases hcase with (⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩) | ⟨⟨rfl, rfl⟩, _⟩
    · exact ⟨_, dbE, [[Value.int 120], [Value.int 80], [Value.int 120]], hreq,
        by simp [σ, E, lib, samples], hadm,
        ⟨[[Value.int 120], [Value.int 80], [Value.int 120]], by simp [dbE], by simp [firstCol]⟩⟩
    · refine ⟨_, dbE, [[Value.int 120], [Value.int 80]], hreq, by simp [σ, E, lib, samples],
        hadm, ?_⟩
      rintro ⟨rows, hrows, hp⟩
      have hrows' : rows = [[Value.int 120], [Value.int 80], [Value.int 120]] := by
        simpa [dbE] using hrows.symm
      subst hrows'
      simpa using hp.length_eq
    · refine ⟨_, dbNull, [], hreq, by simp [σ, E, lib, samples], ?_⟩
      intro hall
      obtain ⟨d, hd, hp⟩ := hall aNN (by simp)
      have hd' : d = ⟨nn.Holds, false⟩ := by simpa [σ, E, lib] using hd.symm
      subst hd'
      obtain ⟨rows, hrows, hnn⟩ := hp
      have hrows' : rows = [[none]] := by simpa [dbNull] using hrows.symm
      subst hrows'
      obtain ⟨x, hx⟩ := hnn [none] (by simp)
      simp at hx

theorem lib_agrees : CheckSql.LibAgrees σ.E m := by
  intro a A hA
  simp only [m] at hA
  split at hA
  · rename_i ha
    subst ha
    cases hA
    exact ⟨⟨nn.Holds, false⟩, by simp [σ, E, lib], fun _ h => h⟩
  · cases hA

/-! ## Request: provenance, formalization record, approval history -/

-- The decisions below compare the wording of the source text; the default limit of the
-- elaborator is too low for strings of this length.
set_option maxRecDepth 100000

def ev : ProofEvidence :=
  { key := pE.key, binding := genBinding spec impl, goal := goal,
    artifact := .proof "proof:orders-preserved" [aNN],
    approvedSat := .witness "witness:three-orders", usedSat := .witness "witness:three-orders" }

/-- The requirement text was drafted by an AI assistant and approved by the human owner. -/
def history : List Lifecycle.Event :=
  [.edit (.ai "assistant") subjectE, .approve (.human "owner")]

def req : Request :=
  { target := "mart.sales", spec := spec, record := recordE, initialContent := "draft",
    history := history, impl := impl, closureOrder := ["stg.orders", "mart.sales"],
    baselineClosureOrder := [], evidence := [ev], preservation := [], baselineEvidence := [] }

def rel : ReleaseRequest :=
  { proof := req, snapshot := snapE, context := "context:prod",
    checks := [⟨aNN, snapE, "context:prod", "check:0-violations"⟩],
    attestations := [{ kind := .orgApproval, issuer := "release-manager", subject := impl,
                       snapshot := snapE, context := "context:prod", record := "signature:ok" }] }

/-- (4) The proof gate accepts. -/
theorem gate_passes : gate c req = true := by decide

/-- (4) The release gate accepts. -/
theorem release_passes : releaseGate c rel = true := by decide

/-- The evidence declares exactly the generated goal and carries the provenance of this
run (tool versions, requirement revision). -/
theorem evidence_is_generated :
    ev.goal = genGoal spec impl.version pE [aNN] ∧ ev.binding = genBinding spec impl :=
  ⟨rfl, rfl⟩

/-- Recording the gate run makes the requirement artifact `Accepted`. -/
theorem accepted : Lifecycle.Accepted (Lifecycle.step (lifecycleState req) (gateRecord c req)) :=
  gate_accepted c req gate_passes

/-- (5) Every successful output of a real engine that conforms to the pipeline semantics,
on the data of the release snapshot, is the bag of order amounts of `raw.orders`: here
`120, 80, 120` in some order. The only external obligations used are engine conformance
(`hconf`) and the soundness of the example checkers, which is proved (`c_sound`). -/
theorem real_run_correct (real : Semantics Database Table)
    (hconf : EngineConformance real (dagSem (srcSem env₁) nodes "mart.sales"))
    (t : Table) (hrun : real dbE (.success t)) :
    List.Perm [[Value.int 120], [Value.int 80], [Value.int 120]] t := by
  obtain ⟨rd, sem, hrd, hsem, hpost⟩ := CheckSql.release_post_on_snapshot σ c c_sound
    (releaseGate c) (fun x hx => (releaseGate_iff c x).1 hx) rel release_passes m rfl lib_agrees pE
    (by simp [rel, req, spec]) rfl
  have hrd' : rd = ⟨"mart.sales", [.int64], post⟩ := by simpa [σ, E, lib, pE, stmt] using hrd.symm
  have hsem' : sem = dagSem (srcSem env₁) nodes "mart.sales" := by
    have : versionSem σ.E rel.proof.impl.version rel.proof.spec.target =
        some (dagSem (srcSem env₁) nodes "mart.sales") := by
      simp [versionSem, σ, E, rel, req, impl, ImplIdentity.version, spec, pipelineNodes_E]
    exact Option.some.inj (hsem.symm.trans this)
  subst hrd'
  subst hsem'
  have hdb : m.dbOf rel.snapshot = dbE := by simp [m, rel]
  rw [hdb] at hpost
  obtain ⟨rows, hrows, hp⟩ := hpost t (hconf _ _ hrun)
  have hrows' : rows = [[Value.int 120], [Value.int 80], [Value.int 120]] := by
    simpa [dbE] using hrows.symm
  subst hrows'
  simpa [firstCol] using hp

def rowCountTest : TestSpec :=
  { name := "mart.sales row count equals raw.orders", requirement := "ORDERS-PRESERVED",
    property := "test:row-count" }

/-- (6) The row-count test may be omitted. -/
theorem test_omittable : testOmittable c rel rowCountTest = true := by decide

/-- (6) … and its property holds for every successful output on every admissible input.
The meaning of the test is the registered one; it is not supplied by the caller. -/
theorem test_holds : ∀ db tb, nn.Holds db →
    dagSem (srcSem env₁) nodes "mart.sales" db (.success tb) → testRowCount db tb := by
  obtain ⟨T, _, hT, _, p, hp, _, sem, hsem, hTp, _⟩ :=
    testOmittable_sound σ c c_sound rel rowCountTest test_omittable
  have hT' : T = testRowCount := by simpa [σ, rowCountTest] using hT.symm
  subst hT'
  have hp' : p = pE := by simpa [rel, req, spec] using hp
  subst hp'
  have hsem' : sem = dagSem (srcSem env₁) nodes "mart.sales" := by
    have : versionSem σ.E rel.proof.impl.version rel.proof.spec.target =
        some (dagSem (srcSem env₁) nodes "mart.sales") := by
      simp [versionSem, σ, E, rel, req, impl, ImplIdentity.version, spec, pipelineNodes_E]
    exact Option.some.inj (hsem.symm.trans this)
  subst hsem'
  intro db tb hnn hrun
  refine hTp db tb ?_ hrun
  intro a ha
  have ha' : a = aNN := by simpa [SpecIdentity.approvedFor, rel, req, spec, pE] using ha
  subst ha'
  exact ⟨⟨nn.Holds, false⟩, by simp [σ, E, lib], hnn⟩

/-! ## The assumption is necessary -/

/-- The approved assumption is necessary: without it the requirement is false (the NULL
row is dropped by the filter, so an order is lost). -/
theorem assumption_needed :
    ¬ PartialCorrect (dagSem (srcSem env₁) nodes "mart.sales") ⟨fun _ => True, post, false⟩ := by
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
  have hsem : dagSem (srcSem env₁) nodes "mart.sales" dbNull (.success []) :=
    ⟨_, hrun, by simp [output, hout]⟩
  obtain ⟨rows, hrows, hp⟩ := h dbNull [] trivial hsem
  have hrows' : rows = [[none]] := by simpa [dbNull] using hrows.symm
  subst hrows'
  simp at hp

end Flowtract.Examples.EndToEnd
