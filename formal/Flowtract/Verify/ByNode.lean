import Flowtract.Verify.Bridge
import Flowtract.Verify.TypedNode

/-!
# Flowtract.Verify.ByNode — the meaning of a run is the meaning of its nodes, one after the other

The verification model leaves the meaning of an implementation version open (`Elab.sem`). A run fills it with
`Model.outcomes`, which is computed by `Closure.run`. The pipeline semantics that also covers incremental nodes is
`Pipeline.dagSem` of `Pipeline.nodeSem`. This file proves that the two agree for every closure whose target is a table:
every table node is replaced in full by its query, in dependency order, and a logical view is evaluated where it is
read. Nothing is assumed about the elaboration.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core Flowtract.Pipeline

/-- 意味: 閉包のテーブルのノードを、全件置換のノードの並びとして書いたもの。論理ビューの問い合わせは、それを読む文の中に入れる。

例: ビュー `stg.orders` を読むテーブル `mart.valid_orders` だけの閉包なら、`stg.orders` の問い合わせを中に入れた 1 つのノード。 -/
def tableNodes : Views → Closure → List (String × NodeProgram Statement)
  | _, [] => []
  | vs, (n, .view q _) :: rest => tableNodes ((n, vs.plan q) :: vs) rest
  | vs, (n, .table q cols) :: rest => (n, .table ⟨vs.plan q, cols⟩) :: tableNodes vs rest

variable {E : RunWorld} {target : String}

/-- The choices of a run of which the first node and the rest are given. -/
def firstThen (x : Step) (st : Nat → Step) : Nat → Step
  | 0 => x
  | i + 1 => st i

theorem runNodes_success : ∀ (nodes : Closure) (vs : Views) (db db' : Database),
    (∃ st, (Closure.runNodes E vs nodes st db).ok = true ∧ (Closure.runNodes E vs nodes st db).db = db') ↔
      RunDag (fun n => nodeSem (statementSem (E.at n) n) n) (tableNodes vs nodes) db (.success db')
  | [], vs, db, db' => by
    constructor
    · rintro ⟨-, -, rfl⟩; exact .nil _
    · intro h; cases h; exact ⟨fun _ => {}, rfl, rfl⟩
  | (n, .view q _) :: rest, vs, db, db' => by
    rw [tableNodes, ← runNodes_success rest]
    exact ⟨fun ⟨st, h⟩ => ⟨fun i => st (i + 1), h⟩, fun ⟨st, h⟩ => ⟨fun i => st (i - 1), h⟩⟩
  | (n, .table q cols) :: rest, vs, db, db' => by
    rw [tableNodes]
    constructor
    · rintro ⟨st, h1, h2⟩
      unfold Closure.runNodes at h1 h2
      simp only at h1 h2
      split at h1
      · rename_i hok
        rw [ite_eq_left hok] at h2
        exact .step (t := (st 0).stored.run ((vs.plan q).answer cols (E.at n) db (st 0).choice n).rows)
          ⟨(st 0).choice, hok, ((st 0).stored.perm _).symm⟩ ((runNodes_success rest vs _ _).1 ⟨_, h1, h2⟩)
      · cases h1
    · intro h
      cases h with
      | step hs hr =>
        obtain ⟨ch, hok, hp⟩ := hs
        obtain ⟨sh, rfl⟩ := Closure.exists_shuffle hp
        obtain ⟨st, h1, h2⟩ := (runNodes_success rest vs _ _).2 hr
        refine ⟨firstThen ⟨ch, sh⟩ st, ?_⟩
        unfold Closure.runNodes
        have hok' : ((vs.plan q).answer cols (E.at n) db ((firstThen ⟨ch, sh⟩ st) 0).choice n).ok = true := hok
        simp only [hok', ↓reduceIte]
        exact ⟨h1, h2⟩

theorem runNodes_failure : ∀ (nodes : Closure) (vs : Views) (db : Database),
    (∃ st, (Closure.runNodes E vs nodes st db).errs ≠ []) ↔
      RunDag (fun n => nodeSem (statementSem (E.at n) n) n) (tableNodes vs nodes) db .failure
  | [], vs, db => ⟨fun ⟨_, h⟩ => absurd rfl h, nofun⟩
  | (n, .view q _) :: rest, vs, db => by
    rw [tableNodes, ← runNodes_failure rest]
    exact ⟨fun ⟨st, h⟩ => ⟨fun i => st (i + 1), h⟩, fun ⟨st, h⟩ => ⟨fun i => st (i - 1), h⟩⟩
  | (n, .table q cols) :: rest, vs, db => by
    rw [tableNodes]
    constructor
    · rintro ⟨st, h⟩
      by_cases he : ((vs.plan q).answer cols (E.at n) db (st 0).choice n).errs = []
      · have hok := Rel.answer_good he
        unfold Closure.runNodes at h
        simp only [hok, he, ↓reduceIte, List.nil_append] at h
        exact .step (t := (st 0).stored.run ((vs.plan q).answer cols (E.at n) db (st 0).choice n).rows)
          ⟨(st 0).choice, hok, ((st 0).stored.perm _).symm⟩ ((runNodes_failure rest vs _).1 ⟨_, h⟩)
      · exact .fail ⟨(st 0).choice, he⟩
    · intro h
      cases h with
      | step hs hr =>
        obtain ⟨ch, hok, hp⟩ := hs
        obtain ⟨sh, rfl⟩ := Closure.exists_shuffle hp
        obtain ⟨st, h1⟩ := (runNodes_failure rest vs _).2 hr
        refine ⟨firstThen ⟨ch, sh⟩ st, ?_⟩
        unfold Closure.runNodes
        have hok' : ((vs.plan q).answer cols (E.at n) db ((firstThen ⟨ch, sh⟩ st) 0).choice n).ok = true := hok
        simp only [hok', ↓reduceIte]
        exact fun h => h1 (List.append_eq_nil_iff.1 h).2
      | fail hs =>
        obtain ⟨ch, he⟩ := hs
        refine ⟨fun _ => ⟨ch, default⟩, ?_⟩
        unfold Closure.runNodes
        simp only
        split
        · exact fun h => he (List.append_eq_nil_iff.1 h).1
        · exact he

theorem hasTable_not_views {nodes : Closure} (h : Closure.hasTable nodes target = true) : nodes.all (·.2.isView) = false := by
  obtain ⟨x, hx, hb⟩ := List.any_eq_true.1 h
  exact List.all_eq_false.2 ⟨x, hx, by simpa using (Bool.and_eq_true_iff.1 hb).2⟩

/-- 題名: 対象がテーブルのモデルの意味は、テーブルのノードを、依存の順に 1 つずつ全件置換で実行したものである

**The meaning a run gives to its implementation is the pipeline semantics of its nodes**: `Pipeline.dagSem` of `Pipeline.nodeSem`, the
same functions by which the theorems on existing tables and on repeated runs are stated. No hypothesis is made about the
elaboration.

左辺は、大きさが INT64 に収まるかどうかを問わない実行である。証明目標が述べるのは、そのうち収まる実行である（`outcomes_byNode`）。

変数:
* `m` — 形式モデル。例: `mart.valid_orders` のモデル
* `E` — 日付と、外部の処理の答え
* `db` — 入力のデータベース
* `t` — 対象のテーブルの内容 -/
theorem run_byNode {m : Model} (h : Closure.hasTable m.nodes m.target = true) (db : Database) :
    (∀ t, (∃ st, (m.run E db st).ok = true ∧ (m.run E db st).rows = t) ↔
      dagSem (fun n => nodeSem (statementSem (E.at n) n) n) (tableNodes [] m.nodes) m.target db (.success t)) ∧
    ((∃ st, (m.run E db st).errs ≠ []) ↔
      dagSem (fun n => nodeSem (statementSem (E.at n) n) n) (tableNodes [] m.nodes) m.target db .failure) := by
  have hv := hasTable_not_views h
  have found : ∀ st, (Closure.runNodes E [] m.nodes st db).ok = true → (Closure.runNodes E [] m.nodes st db).db m.target ≠ none :=
    fun st hk => Closure.runNodes_target m.nodes [] st db hk (.inl h)
  unfold Model.run Closure.run dagSem
  simp only [hv, Bool.false_eq_true, ↓reduceIte, h]
  refine ⟨fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨st, h1, h2⟩
    cases e : (Closure.runNodes E [] m.nodes st db).db m.target with
    | none => simp only [e] at h1; cases h1
    | some u =>
      simp only [e] at h1 h2
      exact ⟨_, (runNodes_success _ _ _ _).1 ⟨st, h1, rfl⟩, by simp only [output, e, h2]⟩
  · rintro ⟨o, hr, ho⟩
    cases o with
    | success db' =>
      obtain ⟨st, h1, rfl⟩ := (runNodes_success _ _ _ _).2 hr
      simp only [output] at ho
      split at ho
      · rename_i u e; cases ho; exact ⟨st, by simp only [e, h1], by simp only [e]⟩
      · cases ho
    | failure => cases ho
    | divergence => cases ho
  · rintro ⟨st, hne⟩
    cases e : (Closure.runNodes E [] m.nodes st db).db m.target with
    | some u => simp only [e] at hne; exact ⟨_, (runNodes_failure _ _ _).1 ⟨st, hne⟩, rfl⟩
    | none =>
      refine ⟨_, (runNodes_failure _ _ _).1 ⟨st, fun he => found st (Closure.runNodes_good _ _ _ _ he) e⟩, rfl⟩
  · rintro ⟨o, hr, ho⟩
    cases o with
    | success db' =>
      obtain ⟨st, h1, rfl⟩ := (runNodes_success _ _ _ _).2 hr
      simp only [output] at ho
      split at ho
      · cases ho
      · rename_i e; exact absurd e (found st h1)
    | failure =>
      obtain ⟨st, hne⟩ := (runNodes_failure _ _ _).2 hr
      refine ⟨st, ?_⟩
      split
      · exact hne
      · exact Closure.noTable_ne _
    | divergence => cases ho

/-- 題名: 検証の実装の版の意味は、対象がテーブルなら、ノードを依存の順に 1 つずつ全件置換で実行したものに含まれ、大きさを測らないなら、それと同じである

**What the goals of a run speak about, node by node.** The left side is the meaning `versionSem` that the goals of the verification model
use, in the elaboration of a run.

述べていないこと: 増分更新のノードを含む閉包。製品は、それを含む閉包を断る。

変数:
* `m` — 形式モデル。例: `mart.valid_orders` のモデル
* `v` — 実装の版の識別
* `db` — 入力のデータベース
* `o` — 実行の結果。例: 3 行の対象テーブルでの成功 -/
theorem outcomes_byNode {m : Model} {closure : List (String × Digest)} {ref : Schema.Table → String × Digest} {L : Project}
    (h : Closure.hasTable m.nodes m.target = true) (v : VersionIdentity) :
    ∃ sem, versionSem (m.elab closure ref L) E v m.target = some sem ∧
      (∀ db o, sem db o → dagSem (fun n => nodeSem (statementSem (E.at n) n) n) (tableNodes [] m.nodes) m.target db o) ∧
      (Closure.sizes m.nodes m.target = [] → ∀ db o, sem db o ↔
        dagSem (fun n => nodeSem (statementSem (E.at n) n) n) (tableNodes [] m.nodes) m.target db o) := by
  have noDiverge : ∀ db, ¬ dagSem (fun n => nodeSem (statementSem (E.at n) n) n) (tableNodes [] m.nodes) m.target db .divergence := by
    rintro db ⟨o, hr, ho⟩
    cases o with
    | success d => simp only [output] at ho; split at ho <;> cases ho
    | failure => cases ho
    | divergence => exact never _ _ _ hr
  have to : ∀ db o, m.outcomes E db o → dagSem (fun n => nodeSem (statementSem (E.at n) n) n) (tableNodes [] m.nodes) m.target db o := by
    rintro db o ⟨st, -, ho⟩
    cases o with
    | success t => exact ((run_byNode h db).1 t).1 ⟨st, ho⟩
    | failure => exact (run_byNode h db).2.1 ⟨st, ho⟩
    | divergence => exact ho.elim
  refine ⟨m.outcomes E, rfl, to, fun hs db o => ⟨to db o, fun hd => ?_⟩⟩
  cases o with
  | success t => obtain ⟨st, h1⟩ := ((run_byNode h db).1 t).2 hd; exact ⟨st, by simp [hs], h1⟩
  | failure => obtain ⟨st, h1⟩ := (run_byNode h db).2.2 hd; exact ⟨st, by simp [hs], h1⟩
  | divergence => exact (noDiverge db hd).elim
where
  never : ∀ (nodes : Closure) (vs : Views) (db : Database),
      ¬ RunDag (fun n => nodeSem (statementSem (E.at n) n) n) (tableNodes vs nodes) db .divergence
    | [], _, _, h => nomatch h
    | (_, .view ..) :: rest, _, _, h => never rest _ _ h
    | (_, .table ..) :: rest, _, _, h => by
      rw [tableNodes] at h
      cases h with
      | step _ hr => exact never rest _ _ hr
      | diverge hs => exact hs

end Flowtract.Verify
