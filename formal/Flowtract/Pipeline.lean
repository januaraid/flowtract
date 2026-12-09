import Flowtract.Sql.Lowering
import Flowtract.Sql.Exact
import Flowtract.Identity
import Flowtract.Delta

/-!
# Flowtract.Pipeline — pipeline semantics of a dependency closure (N-02, RV-09, RV-14, RV-15)

* `RunDag`: composed semantics of a checked closure in topological order. Each node
  reads the current database and replaces the table under its own name (full refresh,
  RV-15). A failing or diverging node aborts the run; no partial write is observable
  (atomic writes are required by the execution configuration, RV-15).
* `pipelineNodes`: closure (node name, compiled-SQL digest) mapped to resolved queries by
  a trusted resolver (GoogleSQL resolution of compiled SQL; external obligation).
* `runDag_lower` / `dagLowering_sound`: per-node lowering preserves the composed semantics.
* `runDag_mono` / `dagSem_mono`: node-level conformance lifts to the pipeline.

## DAG exactness (RV-14, N-13, N-14)
`exactDag env nodes` checks that every node is in the minimal exact fragment with respect
to the arities available at that point (`env`: arities of input tables from the catalog,
extended by each node's output width). For databases conforming to `env`:
* the run is total and its result is unique **up to row order of every table**
  (`exactDag_det`, using permutation invariance `stepExact_perm`);
* hence the target observation `bagObs` is deterministic (`exactDag_obs_det`), and model
  preservation transfers to conforming, live engines (`dag_preservation_transfer`).
`twoStage_equiv` is a machine-checked equivalence of a two-stage pipeline and its
inlined one-stage refactoring for **all** conforming inputs.
-/

namespace Flowtract.Pipeline

open Flowtract Flowtract.Sql

def setTable (db : Database) (n : String) (t : Table) : Database :=
  fun x => if x = n then some t else db x

inductive RunDag {α : Type} (sem : α → Semantics Database Table) :
    List (String × α) → Database → Outcome Database → Prop
  | nil (db : Database) : RunDag sem [] db (.success db)
  | step {n : String} {a : α} {rest : List (String × α)} {db : Database} {t : Table}
      {o : Outcome Database} :
      sem a db (.success t) → RunDag sem rest (setTable db n t) o → RunDag sem ((n, a) :: rest) db o
  | fail {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem a db .failure → RunDag sem ((n, a) :: rest) db .failure
  | diverge {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem a db .divergence → RunDag sem ((n, a) :: rest) db .divergence

def output (target : String) : Outcome Database → Outcome Table
  | .success db =>
    match db target with
    | some t => .success t
    | none => .failure
  | .failure => .failure
  | .divergence => .divergence

def dagSem {α : Type} (sem : α → Semantics Database Table) (nodes : List (String × α))
    (target : String) : Semantics Database Table :=
  fun db o => ∃ o', RunDag sem nodes db o' ∧ output target o' = o

def lowerDag : List (String × Query) → Option (List (String × IR.Plan))
  | [] => some []
  | (n, q) :: rest =>
    match lowerQ q, lowerDag rest with
    | some p, some ps => some ((n, p) :: ps)
    | _, _ => none

theorem runDag_lower (fnSem : FnSem) :
    ∀ (nodes : List (String × Query)) (plans : List (String × IR.Plan)),
      lowerDag nodes = some plans →
      ∀ db o, RunDag (srcSem fnSem) nodes db o ↔ RunDag IR.irSem plans db o
  | [], plans, h, db, o => by
    simp only [lowerDag, Option.some.injEq] at h
    subst h
    constructor <;> intro hr <;> cases hr <;> exact .nil _
  | (n, q) :: rest, plans, h, db, o => by
    cases hq : lowerQ q with
    | none => simp [lowerDag, hq] at h
    | some p =>
      cases hr : lowerDag rest with
      | none => simp [lowerDag, hq, hr] at h
      | some ps =>
        simp only [lowerDag, hq, hr, Option.some.injEq] at h
        subst h
        have hs := lowerQ_sound fnSem q p hq
        have ih := runDag_lower fnSem rest ps hr
        constructor
        · intro hrun
          cases hrun with
          | step hsem hrest => exact .step ((hs _ _).1 hsem) ((ih _ _).1 hrest)
          | fail hsem => exact .fail ((hs _ _).1 hsem)
          | diverge hsem => exact .diverge ((hs _ _).1 hsem)
        · intro hrun
          cases hrun with
          | step hsem hrest => exact .step ((hs _ _).2 hsem) ((ih _ _).2 hrest)
          | fail hsem => exact .fail ((hs _ _).2 hsem)
          | diverge hsem => exact .diverge ((hs _ _).2 hsem)

theorem dagLowering_sound (fnSem : FnSem) (nodes : List (String × Query))
    (plans : List (String × IR.Plan)) (h : lowerDag nodes = some plans) (target : String) :
    ∀ db o, dagSem (srcSem fnSem) nodes target db o ↔ dagSem IR.irSem plans target db o := by
  intro db o
  constructor
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower fnSem nodes plans h db o').1 hr, ho⟩
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower fnSem nodes plans h db o').2 hr, ho⟩

theorem runDag_mono {α : Type} {s₁ s₂ : α → Semantics Database Table}
    (h : ∀ a db o, s₁ a db o → s₂ a db o) :
    ∀ {nodes : List (String × α)} {db : Database} {o : Outcome Database},
      RunDag s₁ nodes db o → RunDag s₂ nodes db o := by
  intro nodes db o hr
  induction hr with
  | nil db => exact .nil db
  | step hsem _ ih => exact .step (h _ _ _ hsem) ih
  | fail hsem => exact .fail (h _ _ _ hsem)
  | diverge hsem => exact .diverge (h _ _ _ hsem)

theorem dagSem_mono {α : Type} {s₁ s₂ : α → Semantics Database Table}
    (h : ∀ a db o, s₁ a db o → s₂ a db o) (nodes : List (String × α)) (target : String) :
    ∀ db o, dagSem s₁ nodes target db o → dagSem s₂ nodes target db o := by
  rintro db o ⟨o', hr, ho⟩
  exact ⟨o', runDag_mono h hr, ho⟩

/-! ## From a closure to nodes -/

/-- Closure entries resolved to queries by a trusted resolver. -/
def pipelineNodes (resolve : Digest → Option Query) (closure : List (String × Digest)) :
    Option (List (String × Query)) :=
  closure.mapM fun nd => (resolve nd.2).map fun q => (nd.1, q)

/-! ## DAG exactness (RV-14) -/

/-- Arity of each available table. -/
abbrev Arity := String → Option Nat

def Arity.set (env : Arity) (n : String) (k : Nat) : Arity :=
  fun x => if x = n then some k else env x

/-- The database has every table of `env` with at least the declared arity. -/
def Conforms (env : Arity) (db : Database) : Prop :=
  ∀ t k, env t = some k → ∃ rows, db t = some rows ∧ ∀ r ∈ rows, k ≤ r.length

/-- Equality of databases up to row order of every table. -/
def DbEq (db db' : Database) : Prop :=
  ∀ x, (db x = none ∧ db' x = none) ∨ ∃ a b, db x = some a ∧ db' x = some b ∧ List.Perm a b

theorem DbEq.refl (db : Database) : DbEq db db := by
  intro x
  cases h : db x with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some a => exact Or.inr ⟨a, a, rfl, rfl, List.Perm.refl _⟩

theorem conforms_of_dbEq {env : Arity} {db db' : Database} (hc : Conforms env db)
    (he : DbEq db db') : Conforms env db' := by
  intro t k hk
  obtain ⟨rows, hr, hl⟩ := hc t k hk
  rcases he t with ⟨h1, _⟩ | ⟨a, b, ha, hb, hp⟩
  · rw [hr] at h1
    cases h1
  · rw [hr] at ha
    cases ha
    exact ⟨b, hb, fun r hr' => hl r (hp.mem_iff.2 hr')⟩

theorem dbEq_set {db db' : Database} {t t' : Table} (n : String) (he : DbEq db db')
    (hp : List.Perm t t') : DbEq (setTable db n t) (setTable db' n t') := by
  intro x
  by_cases hx : x = n
  · exact Or.inr ⟨t, t', by simp [setTable, hx], by simp [setTable, hx], hp⟩
  · simpa [setTable, hx] using he x

theorem conforms_set {env : Arity} {db : Database} {t : Table} {k : Nat} (n : String)
    (hc : Conforms env db) (hl : ∀ r ∈ t, k ≤ r.length) :
    Conforms (env.set n k) (setTable db n t) := by
  intro x k' hk
  by_cases hx : x = n
  · simp only [Arity.set, hx, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    exact ⟨t, by simp [setTable, hx], hl⟩
  · simp only [Arity.set, hx, ↓reduceIte] at hk
    simpa [setTable, hx] using hc x k' hk

def exactDag (env : Arity) : List (String × Query) → Bool
  | [] => true
  | (n, q) :: rest =>
    match env q.source with
    | some k => q.exactB k && exactDag (env.set n q.select.length) rest
    | none => false

/-- Canonical result of one exact node. -/
def stepExact (fnSem : FnSem) (q : Query) (db : Database) : Table :=
  match db q.source with
  | some rows => rows.filterMap (rowResult fnSem q)
  | none => []

def runExact (fnSem : FnSem) : List (String × Query) → Database → Database
  | [], db => db
  | (n, q) :: rest, db => runExact fnSem rest (setTable db n (stepExact fnSem q db))

section
variable (fnSem : FnSem)

theorem node_char (q : Query) (k : Nat) (hq : q.ExactIn k) (env : Arity)
    (hk : env q.source = some k) (db : Database) (hc : Conforms env db) :
    ∀ o, srcSem fnSem q db o ↔ ∃ t, o = .success t ∧ List.Perm (stepExact fnSem q db) t := by
  obtain ⟨rows, hr, hl⟩ := hc _ _ hk
  have := exact_sem fnSem q k hq db rows hr hl
  simpa [stepExact, hr] using this

theorem stepExact_perm (q : Query) (k : Nat) (env : Arity) (hk : env q.source = some k)
    (db db' : Database) (hc : Conforms env db) (he : DbEq db db') :
    List.Perm (stepExact fnSem q db) (stepExact fnSem q db') := by
  obtain ⟨rows, hr, _⟩ := hc _ _ hk
  rcases he q.source with ⟨h1, _⟩ | ⟨a, b, ha, hb, hp⟩
  · rw [hr] at h1
    cases h1
  · simp only [stepExact, ha, hb]
    exact hp.filterMap _

theorem stepExact_len (q : Query) (db : Database) :
    ∀ r ∈ stepExact fnSem q db, q.select.length ≤ r.length := by
  intro r hr
  unfold stepExact at hr
  split at hr
  · obtain ⟨a, _, ha⟩ := List.mem_filterMap.1 hr
    rw [rowResult_length fnSem q a r ha]
    exact Nat.le_refl _
  · cases hr

theorem exactDag_cons {env : Arity} {n : String} {q : Query} {rest : List (String × Query)}
    (h : exactDag env ((n, q) :: rest) = true) :
    ∃ k, env q.source = some k ∧ q.ExactIn k ∧ exactDag (env.set n q.select.length) rest = true := by
  simp only [exactDag] at h
  cases hk : env q.source with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨k, rfl, (Query.exactB_iff q k).1 h.1, h.2⟩

/-- RV-14: exact DAGs always succeed (liveness of the model). -/
theorem exactDag_run :
    ∀ (nodes : List (String × Query)) (env : Arity), exactDag env nodes = true →
      ∀ db, Conforms env db → RunDag (srcSem fnSem) nodes db (.success (runExact fnSem nodes db))
  | [], _, _, db, _ => .nil db
  | (n, q) :: rest, env, h, db, hc => by
    obtain ⟨k, hk, hq, hrest⟩ := exactDag_cons h
    exact .step ((node_char fnSem q k hq env hk db hc _).2 ⟨_, rfl, List.Perm.refl _⟩)
      (exactDag_run rest _ hrest _ (conforms_set n hc (stepExact_len fnSem q db)))

/-- RV-14: every run of an exact DAG from row-order-equal inputs succeeds with
row-order-equal results. -/
theorem exactDag_det :
    ∀ (nodes : List (String × Query)) (env : Arity), exactDag env nodes = true →
      ∀ db db', Conforms env db → DbEq db db' → ∀ o o',
        RunDag (srcSem fnSem) nodes db o → RunDag (srcSem fnSem) nodes db' o' →
        ∃ d d', o = .success d ∧ o' = .success d' ∧ DbEq d d'
  | [], _, _, db, db', _, he, o, o', h1, h2 => by
    cases h1
    cases h2
    exact ⟨_, _, rfl, rfl, he⟩
  | (n, q) :: rest, env, h, db, db', hc, he, o, o', h1, h2 => by
    obtain ⟨k, hk, hq, hrest⟩ := exactDag_cons h
    have hc' := conforms_of_dbEq hc he
    have ch := node_char fnSem q k hq env hk db hc
    have ch' := node_char fnSem q k hq env hk db' hc'
    have hp := stepExact_perm fnSem q k env hk db db' hc he
    cases h1 with
    | step hs1 hr1 =>
      cases h2 with
      | step hs2 hr2 =>
        obtain ⟨t, ht, hpt⟩ := (ch _).1 hs1
        cases ht
        obtain ⟨t', ht', hpt'⟩ := (ch' _).1 hs2
        cases ht'
        exact exactDag_det rest _ hrest _ _
          (conforms_set n hc fun r hr => stepExact_len fnSem q db r (hpt.mem_iff.2 hr))
          (dbEq_set n he (hpt.symm.trans (hp.trans hpt'))) _ _ hr1 hr2
      | fail hf =>
        obtain ⟨_, hfe, _⟩ := (ch' _).1 hf
        cases hfe
      | diverge hf =>
        obtain ⟨_, hfe, _⟩ := (ch' _).1 hf
        cases hfe
    | fail hf =>
      obtain ⟨_, hfe, _⟩ := (ch _).1 hf
      cases hfe
    | diverge hf =>
      obtain ⟨_, hfe, _⟩ := (ch _).1 hf
      cases hfe

/-- Observations that do not depend on row order. -/
def PermInv {O : Type} (obs : Table → O) : Prop := ∀ t t', List.Perm t t' → obs t = obs t'

theorem bagObs_permInv : PermInv bagObs := by
  intro t t' hp
  funext r
  simp [bagObs, hp.count_eq]

theorem output_obs_eq {O : Type} {obs : Table → O} (hobs : PermInv obs) {d d' : Database}
    (target : String) (he : DbEq d d') :
    (output target (.success d)).map obs = (output target (.success d')).map obs := by
  rcases he target with ⟨h1, h2⟩ | ⟨a, b, ha, hb, hp⟩
  · simp [output, h1, h2, Outcome.map]
  · simp only [output, ha, hb, Outcome.map, Outcome.success.injEq]
    exact hobs a b hp

/-- RV-14: every row-order-invariant observation of the target of an exact DAG is
deterministic. -/
theorem exactDag_obs_det {O : Type} {obs : Table → O} (hobs : PermInv obs)
    (nodes : List (String × Query)) (env : Arity)
    (h : exactDag env nodes = true) (target : String) (db : Database) (hc : Conforms env db)
    (o o' : Outcome Table) (h1 : dagSem (srcSem fnSem) nodes target db o)
    (h2 : dagSem (srcSem fnSem) nodes target db o') : o.map obs = o'.map obs := by
  obtain ⟨d1, hr1, rfl⟩ := h1
  obtain ⟨d2, hr2, rfl⟩ := h2
  obtain ⟨d, d', rfl, rfl, he⟩ := exactDag_det fnSem nodes env h db db hc (DbEq.refl db) _ _ hr1 hr2
  exact output_obs_eq hobs target he

theorem exactDag_observed {O : Type} {obs : Table → O} (hobs : PermInv obs)
    (nodes : List (String × Query)) (env : Arity)
    (h : exactDag env nodes = true) (target : String) (db : Database) (hc : Conforms env db)
    (o : Outcome O) :
    Observed (dagSem (srcSem fnSem) nodes target) obs db o ↔
      o = (output target (.success (runExact fnSem nodes db))).map obs := by
  have hrun := exactDag_run fnSem nodes env h db hc
  constructor
  · rintro ⟨o', ho', rfl⟩
    exact exactDag_obs_det fnSem hobs nodes env h target db hc _ _ ho' ⟨_, hrun, rfl⟩
  · rintro rfl
    exact ⟨_, ⟨_, hrun, rfl⟩, rfl⟩

/-- RV-14: preservation between two exact DAGs transfers to the real engines, given
conformance and liveness only (no extra exactness assumption). -/
theorem dag_preservation_transfer {O : Type} {obs : Table → O} (hobs : PermInv obs)
    (oldN newN : List (String × Query)) (envO envN : Arity)
    (hO : exactDag envO oldN = true) (hN : exactDag envN newN = true) (target : String)
    (adm : Database → Prop) (hconf : ∀ db, adm db → Conforms envO db ∧ Conforms envN db)
    (rOld rNew : Semantics Database Table)
    (cOld : ∀ i o, rOld i o → dagSem (srcSem fnSem) oldN target i o)
    (cNew : ∀ i o, rNew i o → dagSem (srcSem fnSem) newN target i o)
    (lOld : ∀ i, adm i → ∃ o, rOld i o) (lNew : ∀ i, adm i → ∃ o, rNew i o)
    (hpres : Preserves adm (dagSem (srcSem fnSem) oldN target) obs
      (dagSem (srcSem fnSem) newN target) obs) :
    Preserves adm rOld obs rNew obs :=
  preserves_real_of_obsExact hpres
    (obsExact_of_conformance cOld lOld fun db ha o o' h h' =>
      exactDag_obs_det fnSem hobs oldN envO hO target db (hconf db ha).1 o o' h h')
    (obsExact_of_conformance cNew lNew fun db ha o o' h h' =>
      exactDag_obs_det fnSem hobs newN envN hN target db (hconf db ha).2 o o' h h')

end

/-! ## A two-stage pipeline and its inlined refactoring (RV-14 positive example) -/

def qStg : Query := { source := "raw", select := [.col 0], filter := .const .T }
def qMartOld : Query := { source := "stg", select := [.col 0], filter := .const .T }
def qMartNew : Query := { source := "raw", select := [.col 0], filter := .const .T }

def oldDag : List (String × Query) := [("stg", qStg), ("mart", qMartOld)]
def newDag : List (String × Query) := [("mart", qMartNew)]

def env₀ : Arity := fun x => if x = "raw" then some 1 else none

theorem oldDag_exact : exactDag env₀ oldDag = true := by decide
theorem newDag_exact : exactDag env₀ newDag = true := by decide

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr_mem xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem rowResult_col0 (fnSem : FnSem) (src : String) (r : Row) (hr : 1 ≤ r.length) :
    rowResult fnSem { source := src, select := [.col 0], filter := .const .T } r =
      some [r[0]'hr] := by
  simp [rowResult, Cond.evalStrict, evalSelect, Expr.eval, List.getElem?_eq_getElem hr,
    bind, Except.bind, pure, Except.pure]

/-- Machine-checked equivalence of a multi-stage pipeline and its refactoring, for every
input conforming to the catalog. -/
theorem twoStage_equiv (fnSem : FnSem) :
    Preserves (Conforms env₀) (dagSem (srcSem fnSem) oldDag "mart") bagObs
      (dagSem (srcSem fnSem) newDag "mart") bagObs := by
  intro db hc o
  rw [exactDag_observed fnSem bagObs_permInv oldDag env₀ oldDag_exact "mart" db hc,
    exactDag_observed fnSem bagObs_permInv newDag env₀ newDag_exact "mart" db hc]
  obtain ⟨rows, hrows, hlen⟩ := hc "raw" 1 (by simp [env₀])
  have hstg : stepExact fnSem qStg db = rows.filterMap (rowResult fnSem qStg) := by
    simp [stepExact, qStg, hrows]
  have hnew : stepExact fnSem qMartNew db = rows.filterMap (rowResult fnSem qMartNew) := by
    simp [stepExact, qMartNew, hrows]
  have hmart : stepExact fnSem qMartOld (setTable db "stg" (stepExact fnSem qStg db)) =
      (rows.filterMap (rowResult fnSem qStg)).filterMap (rowResult fnSem qMartOld) := by
    rw [hstg]
    simp [stepExact, qMartOld, setTable]
  have heq : (rows.filterMap (rowResult fnSem qStg)).filterMap (rowResult fnSem qMartOld) =
      rows.filterMap (rowResult fnSem qMartNew) := by
    rw [List.filterMap_filterMap]
    apply filterMap_congr_mem
    intro r hr
    have h1 := hlen r hr
    rw [show rowResult fnSem qStg r = some [r[0]'h1] from rowResult_col0 fnSem "raw" r h1,
      show rowResult fnSem qMartNew r = some [r[0]'h1] from rowResult_col0 fnSem "raw" r h1]
    simp only [Option.bind_some]
    exact rowResult_col0 fnSem "stg" [r[0]'h1] (by simp)
  simp [runExact, oldDag, newDag, setTable, output, hmart, hnew, heq]

end Flowtract.Pipeline
