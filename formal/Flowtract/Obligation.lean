import Flowtract.Pipeline

/-!
# Flowtract.Obligation — shared data model and generated obligations (RV-12, RV-16, N-16)

## Shared data model and interface (RV-12)
Approved requirement Lean and the Lean obtained from SQL speak about the **same**
mathematical objects:
* input: `Sql.Database` — named bags of rows of nullable INT64 values (`Sql.Value`);
* output: `Sql.Table` — the bag of rows of the target table;
* requirement library `ReqLib` (the elaborated, approved Lean files; external obligation:
  digest ↔ elaborated definition):
  - `req st`: target table, its columns with their types, postcondition `Database → Table → Prop`;
  - `assume a`: assumption predicate `Database → Prop` and whether its truth depends on
    the execution context (N-16);
  - `pres st`: target table, approved observation scope digest and observed columns.
  - `sample d`: a stored example — an input database and an output table of the target.
* pipeline side: `versionSem` = composed semantics (`Pipeline.dagSem`) of the closure of
  a `VersionIdentity`, resolved by the trusted resolver.

## Denotation of a generated goal (RV-12)
`Goal.denote` is a **fixed template** indexed only by the goal's fields:
* `post`        → `PartialCorrect (versionSem impl target) ⟨⋀ assumptions, req.post⟩`;
* `success`     → `TotalSuccess (versionSem impl target) ⟨⋀ assumptions, _⟩` (Q-07, D04);
* `preservation`→ `Preserves (⋀ assumptions) (versionSem baseline) obs (versionSem impl) obs`
  where `obs` is fixed by the approved preservation statement (`pres st`), whose scope
  must equal the goal's scope. The statement digest is therefore used (RV-12).
There are no free `post` / `requireSuccess` parameters: both come from the approved
statement and the obligation kind.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline

structure ReqDef where
  target : String
  /-- The columns of the target table the statement is about, with their types, in order
  (type check: compared with the schema the compiled pipeline gives the target). -/
  columns : Schema
  post : Database → Table → Prop

structure AssumptionDef where
  pred : Database → Prop
  /-- N-16: truth depends on the execution context, not only on the data snapshot. -/
  contextDependent : Bool

structure PresDef where
  target : String
  scope : Digest
  /-- Observed columns of the target (the approved observation projection). -/
  columns : List Nat

structure ReqLib where
  req : Digest → Option ReqDef
  pres : Digest → Option PresDef
  assume : (String × Digest) → Option AssumptionDef
  /-- Stored example data of a requirement: an input database and an output table of the
  target (REQ-01, REQ-03). -/
  sample : Digest → Option (Database × Table)

/-- Trusted elaboration: SQL resolution, the function registry with the execution context
(the meaning of every function call), and the approved library. The registry comes with a
proof of its consistency: an elaboration cannot be built on an inconsistent registry. -/
structure Elab where
  env : Env
  consistent : env.reg.Consistent
  resolve : Digest → Option Query
  lib : ReqLib

def asDenote (E : Elab) (as : AssumptionSet) (db : Database) : Prop :=
  ∀ a ∈ as, ∃ d, E.lib.assume a = some d ∧ d.pred db

def satDenote (E : Elab) (as : AssumptionSet) : Prop := ∃ db, asDenote E as db

def versionSem (E : Elab) (v : VersionIdentity) (target : String) :
    Option (Semantics Database Table) :=
  (pipelineNodes E.resolve v.closure).map fun ns => dagSem (srcSem E.env) ns target

def project (cols : List Nat) (r : Row) : Row := cols.map fun i => r[i]?.getD none

/-- Observation fixed by an approved preservation statement. -/
def presObs (pd : PresDef) (t : Table) : Row → Nat := bagObs (t.map (project pd.columns))

theorem presObs_permInv (pd : PresDef) : PermInv (presObs pd) := by
  intro t t' hp
  exact bagObs_permInv _ _ (hp.map _)

def Goal.denote (E : Elab) (g : Goal) : Prop :=
  match g.kind with
  | .post => ∃ rd sem, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧
      versionSem E g.impl g.target = some sem ∧
      PartialCorrect sem ⟨asDenote E g.assumptions, rd.post, false⟩
  | .success => ∃ rd sem, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧
      versionSem E g.impl g.target = some sem ∧
      TotalSuccess sem ⟨asDenote E g.assumptions, rd.post, true⟩
  | .preservation => ∃ pd b sc sem old, g.baseline = some b ∧ g.scope = some sc ∧
      E.lib.pres g.statement = some pd ∧ pd.target = g.target ∧ pd.scope = sc ∧
      versionSem E g.impl g.target = some sem ∧ versionSem E b g.target = some old ∧
      Preserves (asDenote E g.assumptions) old (presObs pd) sem (presObs pd)

theorem asDenote_mono {E : Elab} {a b : AssumptionSet} (h : ∀ x ∈ a, x ∈ b) {db : Database}
    (hb : asDenote E b db) : asDenote E a db := fun x hx => hb x (h x hx)

/-- More assumptions keep a goal true (the template is antitone in admissibility). -/
theorem denote_weaken (E : Elab) (g : Goal) (b : AssumptionSet) (h : ∀ x ∈ g.assumptions, x ∈ b)
    (hg : g.denote E) : ({ g with assumptions := b } : Goal).denote E := by
  unfold Goal.denote at hg ⊢
  cases hk : g.kind with
  | post =>
    rw [hk] at hg
    obtain ⟨rd, sem, h1, h2, h3, hpc⟩ := hg
    exact ⟨rd, sem, h1, h2, h3, fun i s ha hr => hpc i s (asDenote_mono h ha) hr⟩
  | success =>
    rw [hk] at hg
    obtain ⟨rd, sem, h1, h2, h3, hts⟩ := hg
    exact ⟨rd, sem, h1, h2, h3, fun i ha => hts i (asDenote_mono h ha)⟩
  | preservation =>
    rw [hk] at hg
    obtain ⟨pd, bb, sc, sem, old, h1, h2, h3, h4, h5, h6, h7, hp⟩ := hg
    exact ⟨pd, bb, sc, sem, old, h1, h2, h3, h4, h5, h6, h7,
      fun i ha => hp i (asDenote_mono h ha)⟩

/-- RV-16: the requirement's postcondition depends only on the approved observation. -/
def Factors (rd : ReqDef) (pd : PresDef) : Prop :=
  ∀ db t t', presObs pd t = presObs pd t' → rd.post db t → rd.post db t'

end Flowtract
