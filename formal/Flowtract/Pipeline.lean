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
`exactDag g cat nodes` checks that every node is in the exact fragment with respect to
the schemas available at that point (`cat`: schemas of the input tables from the catalog,
extended by each node's output schema). For databases conforming to `cat`:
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

/-- 意味: パイプライン全体の意味。ノードを並び順に一つずつ実行し（各ノードはその時点の
データベースを読み、自分の名前のテーブルを置き換える）、最後に対象のテーブルを取り出した
ときに、入力のデータベースに対して許される結果（成功した出力テーブル、失敗、終わらない）を
表す。途中のノードが失敗すれば全体も失敗し、成功しても対象のテーブルがなければ失敗になる。

例: `stg.orders`、`mart.sales` の順のパイプラインで、対象 `mart.sales` について、入力
`raw.orders` から得られる `mart.sales` の内容。 -/
def dagSem {α : Type} (sem : α → Semantics Database Table) (nodes : List (String × α))
    (target : String) : Semantics Database Table :=
  fun db o => ∃ o', RunDag sem nodes db o' ∧ output target o' = o

/-- 意味: パイプラインの全ノードを、SQL のクエリから検証用の中間表現（実行計画）へ変換する。
一つでも変換できないノードがあれば、全体として「なし」になる。

例: `stg.orders` と `mart.sales` のクエリがどちらも変換できれば、同じ名前と順序の実行計画の
並びが得られる。 -/
def lowerDag (g : Registry) : List (String × Query) → Option (List (String × IR.Plan))
  | [] => some []
  | (n, q) :: rest =>
    match lowerQ g q, lowerDag g rest with
    | some p, some ps => some ((n, p) :: ps)
    | _, _ => none

theorem runDag_lower (env : Env) (g : Registry) :
    ∀ (nodes : List (String × Query)) (plans : List (String × IR.Plan)),
      lowerDag g nodes = some plans →
      ∀ db o, RunDag (srcSem env) nodes db o ↔ RunDag (IR.irSem env) plans db o
  | [], plans, h, db, o => by
    simp only [lowerDag, Option.some.injEq] at h
    subst h
    constructor <;> intro hr <;> cases hr <;> exact .nil _
  | (n, q) :: rest, plans, h, db, o => by
    cases hq : lowerQ g q with
    | none => simp [lowerDag, hq] at h
    | some p =>
      cases hr : lowerDag g rest with
      | none => simp [lowerDag, hq, hr] at h
      | some ps =>
        simp only [lowerDag, hq, hr, Option.some.injEq] at h
        subst h
        have hs := lowerQ_sound env g q p hq
        have ih := runDag_lower env g rest ps hr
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

/-- **パイプライン全体（DAG）の変換も、意味を保存する。** すべてのノードの変換に成功
したとき、対象のテーブルについて、変換前の DAG と変換後の DAG は、どの入力に対しても
許される結果が同じである。

変数:
* `env` — SQL の意味を定める環境（関数や演算子の登録簿を含む）。例: BigQuery の標準の関数と演算子を登録した環境
* `g` — 変換に使う、関数や演算子の登録簿。例: BigQuery の標準の関数と演算子の登録簿
* `nodes` — 変換前のパイプライン（ノード名とクエリの組を実行順に並べたもの）。例: `stg.orders`、`mart.sales` とそれぞれのクエリ
* `plans` — 変換後のパイプライン（ノード名と実行計画の組の並び）。例: `stg.orders`、`mart.sales` とそれぞれの実行計画
* `target` — 結果を見る対象のテーブルの名前。例: `mart.sales`
* `db` — 任意の入力のデータベース。例: `raw.orders` に注文 3 行が入ったデータベース
* `o` — 対象のテーブルについての任意の結果（成功した出力テーブル、失敗、終わらない）。例: 日別の売上合計 2 行のテーブルでの成功 -/
theorem dagLowering_sound (env : Env) (g : Registry) (nodes : List (String × Query))
    (plans : List (String × IR.Plan)) (h : lowerDag g nodes = some plans) (target : String) :
    ∀ db o, dagSem (srcSem env) nodes target db o ↔ dagSem (IR.irSem env) plans target db o := by
  intro db o
  constructor
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower env g nodes plans h db o').1 hr, ho⟩
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower env g nodes plans h db o').2 hr, ho⟩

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

/-- A closure that lowers has no node that does not lower. -/
theorem lowerDag_mem {g : Registry} : ∀ {nodes : List (String × Query)}
    {plans : List (String × IR.Plan)}, lowerDag g nodes = some plans →
    ∀ nq ∈ nodes, ∃ p, lowerQ g nq.2 = some p
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (n, q) :: rest, plans, h, nq, hm => by
    cases hq : lowerQ g q with
    | none => simp [lowerDag, hq] at h
    | some p =>
      cases hr : lowerDag g rest with
      | none => simp [lowerDag, hq, hr] at h
      | some ps =>
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨p, hq⟩
        · exact lowerDag_mem hr nq hm

/-- Closure entries resolved to queries by a trusted resolver.

意味: 依存先の一覧（ノード名とコンパイル済み SQL の識別値の組）の各ノードを、識別値から
クエリを引く関数 `resolve` でクエリに置き換えたもの。一つでもクエリを引けないノードがあれば
「なし」になる。

例: （`stg.orders`, `h0`）、（`mart.sales`, `h1`）から、`stg.orders` と `mart.sales` それぞれの
クエリの並びを得る。 -/
def pipelineNodes (resolve : Digest → Option Query) (closure : List (String × Digest)) :
    Option (List (String × Query)) :=
  closure.mapM fun nd => (resolve nd.2).map fun q => (nd.1, q)

/-! ## DAG exactness (RV-14) -/

/-- Schema of each available table. -/
abbrev Catalog := String → Option Schema

def Catalog.set (cat : Catalog) (n : String) (s : Schema) : Catalog :=
  fun x => if x = n then some s else cat x

/-- The database has every table of the catalog, and every row has the declared schema. -/
def Conforms (cat : Catalog) (db : Database) : Prop :=
  ∀ t s, cat t = some s → ∃ rows, db t = some rows ∧ ∀ r ∈ rows, Row.HasSchema r s

/-- Equality of databases up to row order of every table. -/
def DbEq (db db' : Database) : Prop :=
  ∀ x, (db x = none ∧ db' x = none) ∨ ∃ a b, db x = some a ∧ db' x = some b ∧ List.Perm a b

theorem DbEq.refl (db : Database) : DbEq db db := by
  intro x
  cases h : db x with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some a => exact Or.inr ⟨a, a, rfl, rfl, List.Perm.refl _⟩

theorem conforms_of_dbEq {cat : Catalog} {db db' : Database} (hc : Conforms cat db)
    (he : DbEq db db') : Conforms cat db' := by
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

theorem conforms_set {cat : Catalog} {db : Database} {t : Table} {k : Schema} (n : String)
    (hc : Conforms cat db) (hl : ∀ r ∈ t, Row.HasSchema r k) :
    Conforms (cat.set n k) (setTable db n t) := by
  intro x k' hk
  by_cases hx : x = n
  · simp only [Catalog.set, hx, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    exact ⟨t, by simp [setTable, hx], hl⟩
  · simp only [Catalog.set, hx, ↓reduceIte] at hk
    simpa [setTable, hx] using hc x k' hk

/-- Every node is in the exact fragment with respect to the schemas available at that
point: the catalog, extended by the output schema of each node. -/
def exactDag (g : Registry) (cat : Catalog) : List (String × Query) → Bool
  | [] => true
  | (n, q) :: rest =>
    match cat q.source with
    | some s =>
      match q.outSchema g s with
      | some os => q.exactB g s && exactDag g (cat.set n os) rest
      | none => false
    | none => false

/-- Canonical result of one exact node. -/
def stepExact (g : Registry) (q : Query) (db : Database) : Table :=
  match db q.source with
  | some rows => rows.filterMap (rowResult g q)
  | none => []

def runExact (g : Registry) : List (String × Query) → Database → Database
  | [], db => db
  | (n, q) :: rest, db => runExact g rest (setTable db n (stepExact g q db))

section
variable (env : Env) (hg : env.reg.Consistent)
include hg

theorem node_char (q : Query) (k : Schema) (hq : q.ExactIn env.reg k) (cat : Catalog)
    (hk : cat q.source = some k) (db : Database) (hc : Conforms cat db) :
    ∀ o, srcSem env q db o ↔ ∃ t, o = .success t ∧ List.Perm (stepExact env.reg q db) t := by
  obtain ⟨rows, hr, hl⟩ := hc _ _ hk
  have := exact_sem env hg q k hq db rows hr hl
  simpa [stepExact, hr] using this

omit hg in
theorem stepExact_perm (q : Query) (k : Schema) (cat : Catalog) (hk : cat q.source = some k)
    (db db' : Database) (hc : Conforms cat db) (he : DbEq db db') :
    List.Perm (stepExact env.reg q db) (stepExact env.reg q db') := by
  obtain ⟨rows, hr, _⟩ := hc _ _ hk
  rcases he q.source with ⟨h1, _⟩ | ⟨a, b, ha, hb, hp⟩
  · rw [hr] at h1
    cases h1
  · simp only [stepExact, ha, hb]
    exact hp.filterMap _

/-- The result of an exact node has the node's output schema. -/
theorem stepExact_schema (q : Query) (k os : Schema) (hq : q.ExactIn env.reg k) (cat : Catalog)
    (hk : cat q.source = some k) (hos : q.outSchema env.reg k = some os) (db : Database)
    (hc : Conforms cat db) : ∀ r ∈ stepExact env.reg q db, Row.HasSchema r os := by
  intro r hr
  obtain ⟨rows, hrows, hl⟩ := hc _ _ hk
  simp only [stepExact, hrows] at hr
  obtain ⟨a, ha, har⟩ := List.mem_filterMap.1 hr
  exact (exact_row hg hq (hl a ha)).2.2 r os har hos

omit hg in
theorem exactDag_cons {cat : Catalog} {n : String} {q : Query} {rest : List (String × Query)}
    (h : exactDag env.reg cat ((n, q) :: rest) = true) :
    ∃ k os, cat q.source = some k ∧ q.ExactIn env.reg k ∧ q.outSchema env.reg k = some os ∧
      exactDag env.reg (cat.set n os) rest = true := by
  simp only [exactDag] at h
  cases hk : cat q.source with
  | none => rw [hk] at h; cases h
  | some k =>
    cases hos : q.outSchema env.reg k with
    | none => simp [hk, hos] at h
    | some os =>
      simp only [hk, hos, Bool.and_eq_true] at h
      exact ⟨k, os, rfl, (Query.exactB_iff env.reg q k).1 h.1, hos, h.2⟩

/-- RV-14: exact DAGs always succeed (liveness of the model). -/
theorem exactDag_run :
    ∀ (nodes : List (String × Query)) (cat : Catalog), exactDag env.reg cat nodes = true →
      ∀ db, Conforms cat db →
        RunDag (srcSem env) nodes db (.success (runExact env.reg nodes db))
  | [], _, _, db, _ => .nil db
  | (n, q) :: rest, cat, h, db, hc => by
    obtain ⟨k, os, hk, hq, hos, hrest⟩ := exactDag_cons env h
    exact .step ((node_char env hg q k hq cat hk db hc _).2 ⟨_, rfl, List.Perm.refl _⟩)
      (exactDag_run rest _ hrest _
        (conforms_set n hc (stepExact_schema env hg q k os hq cat hk hos db hc)))

/-- RV-14: every run of an exact DAG from row-order-equal inputs succeeds with
row-order-equal results. -/
theorem exactDag_det :
    ∀ (nodes : List (String × Query)) (cat : Catalog), exactDag env.reg cat nodes = true →
      ∀ db db', Conforms cat db → DbEq db db' → ∀ o o',
        RunDag (srcSem env) nodes db o → RunDag (srcSem env) nodes db' o' →
        ∃ d d', o = .success d ∧ o' = .success d' ∧ DbEq d d'
  | [], _, _, db, db', _, he, o, o', h1, h2 => by
    cases h1
    cases h2
    exact ⟨_, _, rfl, rfl, he⟩
  | (n, q) :: rest, cat, h, db, db', hc, he, o, o', h1, h2 => by
    obtain ⟨k, os, hk, hq, hos, hrest⟩ := exactDag_cons env h
    have hc' := conforms_of_dbEq hc he
    have ch := node_char env hg q k hq cat hk db hc
    have ch' := node_char env hg q k hq cat hk db' hc'
    have hp := stepExact_perm env q k cat hk db db' hc he
    cases h1 with
    | step hs1 hr1 =>
      cases h2 with
      | step hs2 hr2 =>
        obtain ⟨t, ht, hpt⟩ := (ch _).1 hs1
        cases ht
        obtain ⟨t', ht', hpt'⟩ := (ch' _).1 hs2
        cases ht'
        exact exactDag_det rest _ hrest _ _
          (conforms_set n hc fun r hr =>
            stepExact_schema env hg q k os hq cat hk hos db hc r (hpt.mem_iff.2 hr))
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

omit hg in
theorem bagObs_permInv : PermInv bagObs := by
  intro t t' hp
  funext r
  simp [bagObs, hp.count_eq]

omit hg in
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
    (nodes : List (String × Query)) (cat : Catalog)
    (h : exactDag env.reg cat nodes = true) (target : String) (db : Database) (hc : Conforms cat db)
    (o o' : Outcome Table) (h1 : dagSem (srcSem env) nodes target db o)
    (h2 : dagSem (srcSem env) nodes target db o') : o.map obs = o'.map obs := by
  obtain ⟨d1, hr1, rfl⟩ := h1
  obtain ⟨d2, hr2, rfl⟩ := h2
  obtain ⟨d, d', rfl, rfl, he⟩ := exactDag_det env hg nodes cat h db db hc (DbEq.refl db) _ _ hr1 hr2
  exact output_obs_eq hobs target he

theorem exactDag_observed {O : Type} {obs : Table → O} (hobs : PermInv obs)
    (nodes : List (String × Query)) (cat : Catalog)
    (h : exactDag env.reg cat nodes = true) (target : String) (db : Database) (hc : Conforms cat db)
    (o : Outcome O) :
    Observed (dagSem (srcSem env) nodes target) obs db o ↔
      o = (output target (.success (runExact env.reg nodes db))).map obs := by
  have hrun := exactDag_run env hg nodes cat h db hc
  constructor
  · rintro ⟨o', ho', rfl⟩
    exact exactDag_obs_det env hg hobs nodes cat h target db hc _ _ ho' ⟨_, hrun, rfl⟩
  · rintro rfl
    exact ⟨_, ⟨_, hrun, rfl⟩, rfl⟩

/-- RV-14: preservation between two exact DAGs transfers to the real engines, given
conformance and liveness only (no extra exactness assumption). -/
theorem dag_preservation_transfer {O : Type} {obs : Table → O} (hobs : PermInv obs)
    (oldN newN : List (String × Query)) (envO envN : Catalog)
    (hO : exactDag env.reg envO oldN = true) (hN : exactDag env.reg envN newN = true) (target : String)
    (adm : Database → Prop) (hconf : ∀ db, adm db → Conforms envO db ∧ Conforms envN db)
    (rOld rNew : Semantics Database Table)
    (cOld : ∀ i o, rOld i o → dagSem (srcSem env) oldN target i o)
    (cNew : ∀ i o, rNew i o → dagSem (srcSem env) newN target i o)
    (lOld : ∀ i, adm i → ∃ o, rOld i o) (lNew : ∀ i, adm i → ∃ o, rNew i o)
    (hpres : Preserves adm (dagSem (srcSem env) oldN target) obs
      (dagSem (srcSem env) newN target) obs) :
    Preserves adm rOld obs rNew obs :=
  preserves_real_of_obsExact hpres
    (obsExact_of_conformance cOld lOld fun db ha o o' h h' =>
      exactDag_obs_det env hg hobs oldN envO hO target db (hconf db ha).1 o o' h h')
    (obsExact_of_conformance cNew lNew fun db ha o o' h h' =>
      exactDag_obs_det env hg hobs newN envN hN target db (hconf db ha).2 o o' h h')

end

/-! ## Typing of a whole closure -/

/-- Every node is well typed with respect to the schemas available at that point (the
catalog, extended by the output schema of each node): the filter has type BOOL and the
SELECT list is well typed. The result is the catalog after the run. -/
def typeDag (g : Registry) (cat : Catalog) : List (String × Query) → Option Catalog
  | [] => some cat
  | (n, q) :: rest =>
    match cat q.source with
    | some s =>
      if q.filter.typeOf g s = some .bool then
        match q.outSchema g s with
        | some os => typeDag g (cat.set n os) rest
        | none => none
      else none
    | none => none

/-! ## A two-stage pipeline and its inlined refactoring (RV-14 positive example) -/

def keepAll (src : String) : Query :=
  { source := src, select := [.col 0], filter := .lit .bool (Value.bool true) }

def qStg : Query := keepAll "raw"
def qMartOld : Query := keepAll "stg"
def qMartNew : Query := keepAll "raw"

def oldDag : List (String × Query) := [("stg", qStg), ("mart", qMartOld)]
def newDag : List (String × Query) := [("mart", qMartNew)]

def cat₀ : Catalog := fun x => if x = "raw" then some [.int64] else none

theorem oldDag_exact (g : Registry) : exactDag g cat₀ oldDag = true := by
  simp [exactDag, oldDag, qStg, qMartOld, keepAll, cat₀, Catalog.set, Query.outSchema,
    Query.exactB, Query.OrderFree, Expr.typesOf, Expr.typeOf, Expr.exact, Expr.exactList,
    Value.HasType, Value.bool, Datum.HasType]

theorem newDag_exact (g : Registry) : exactDag g cat₀ newDag = true := by
  simp [exactDag, newDag, qMartNew, keepAll, cat₀, Query.outSchema,
    Query.exactB, Query.OrderFree, Expr.typesOf, Expr.typeOf, Expr.exact, Expr.exactList,
    Value.HasType, Value.bool, Datum.HasType]

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr_mem xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem rowResult_keepAll (g : Registry) (src : String) (r : Row) (v : Value)
    (hv : r[0]? = some v) : rowResult g (keepAll src) r = some [v] := by
  simp [rowResult, keepAll, Expr.evalX, Expr.evalXs, hv, Value.bool]

/-- Machine-checked equivalence of a multi-stage pipeline and its refactoring, for every
input conforming to the catalog, every consistent registry and every context. -/
theorem twoStage_equiv (env : Env) (hg : env.reg.Consistent) :
    Preserves (Conforms cat₀) (dagSem (srcSem env) oldDag "mart") bagObs
      (dagSem (srcSem env) newDag "mart") bagObs := by
  intro db hc o
  rw [exactDag_observed env hg bagObs_permInv oldDag cat₀ (oldDag_exact _) "mart" db hc,
    exactDag_observed env hg bagObs_permInv newDag cat₀ (newDag_exact _) "mart" db hc]
  obtain ⟨rows, hrows, hsch⟩ := hc "raw" [.int64] (by simp [cat₀])
  have hstg : stepExact env.reg qStg db = rows.filterMap (rowResult env.reg qStg) := by
    simp [stepExact, qStg, keepAll, hrows]
  have hnew : stepExact env.reg qMartNew db = rows.filterMap (rowResult env.reg qMartNew) := by
    simp [stepExact, qMartNew, keepAll, hrows]
  have hmart : stepExact env.reg qMartOld (setTable db "stg" (stepExact env.reg qStg db)) =
      (rows.filterMap (rowResult env.reg qStg)).filterMap (rowResult env.reg qMartOld) := by
    rw [hstg]
    simp [stepExact, qMartOld, keepAll, setTable]
  have heq : (rows.filterMap (rowResult env.reg qStg)).filterMap (rowResult env.reg qMartOld) =
      rows.filterMap (rowResult env.reg qMartNew) := by
    rw [List.filterMap_filterMap]
    apply filterMap_congr_mem
    intro r hr
    obtain ⟨v, hv, -⟩ := hsch r hr 0 .int64 rfl
    rw [show rowResult env.reg qStg r = some [v] from rowResult_keepAll _ "raw" r v hv,
      show rowResult env.reg qMartNew r = some [v] from rowResult_keepAll _ "raw" r v hv]
    simp only [Option.bind_some]
    exact rowResult_keepAll _ "stg" [v] v rfl
  simp [runExact, oldDag, newDag, setTable, output, hmart, hnew, heq]

end Flowtract.Pipeline
