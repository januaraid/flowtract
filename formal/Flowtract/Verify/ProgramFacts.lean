import Flowtract.Verify.ProductRun
import Flowtract.Verify.PrintedReport
import Flowtract.Reading.Parts

/-!
# Flowtract.Verify.ProgramFacts — general statements, said of the goals and of the checkers of a product run

`partialCorrect_only_success`, `goal_without_identification` and `unstated_evidence_no_effect` speak about a general relation, about one case,
and under a hypothesis about the checkers. Here they are said of the goals the kernel is asked, and of the checkers of a run.
-/

namespace Flowtract.Verify

open GoogleSql.Core (RunWorld Database Step Table)

/-- 意味: 1 回の実行の結果。場合と、入力のデータベースと、エンジンの選択とから決まる。成功なら、できあがった対象の行。成功でなければ、失敗。 -/
def Program.attempt (P : Program) (E : RunWorld) : Semantics (Case × Database × (Nat → Step)) Table := fun i o =>
  o = if ((P.at i.1).run E i.2.1 i.2.2).ok then .success ((P.at i.1).run E i.2.1 i.2.2).rows else .failure

/-- 題名: 検証がカーネルに問う事後条件の証明目標は、部分正当性である。成功しない実行については何も述べない

したがって、前提を満たすどの実行も成功しないなら、どの事後条件の証明目標も成り立つ。正常に終わることは、正常実行の証明目標が別に述べる。

変数:
* `P` — パイプラインの形式モデル。例: `mart.valid_orders` のもの
* `all` — プロジェクトの契約
* `rd` — 要件の文の定義。例: 「金額はすべて正」
* `as` — 前提の定義 -/
theorem postGoal_partial (P : Program) (all : List GoogleSql.Core.Contract) (rd : ReqDef) (as : List AssumptionDef) :
    (P.postGoal all rd as ↔ ∀ E, PartialCorrect (P.attempt E)
      ⟨fun i => Runs (P.at i.1) all as E i.2.1 i.2.2, fun i t => @rd.post (P.moment E) i.2.1 t, false⟩) ∧
    ((∀ p E db st, Runs (P.at p) all as E db st → ((P.at p).run E db st).ok = false) → P.postGoal all rd as) := by
  refine ⟨⟨fun h E i s hi hs => ?_, fun h p E db st hr hok => ?_⟩, fun h p E db st hr hok => ?_⟩
  · unfold Program.attempt at hs
    split at hs
    · rename_i hok
      cases hs
      exact h i.1 E i.2.1 i.2.2 hi hok
    · cases hs
  · exact h E (p, db, st) _ hr (by unfold Program.attempt; rw [hok]; rfl)
  · rw [h p E db st hr] at hok; cases hok

/-- 題名: 対象テーブル名と出力の列を変えても、検証がカーネルに問う証明目標は、どの場合についても変わらない

変数:
* `P` — パイプラインの形式モデル
* `all` — プロジェクトの契約
* `rd` — 要件の文。例: 「金額は正」
* `as` — 前提の一覧
* `t` — 別の対象テーブル名
* `cs` — 別の列の一覧 -/
theorem program_goal_without_identification (P : Program) (all : List GoogleSql.Core.Contract) (rd : ReqDef) (as : List AssumptionDef)
    (t : String) (cs : List OutputColumn) :
    P.postGoal all { rd with target := t, columns := cs } as = P.postGoal all rd as ∧
      P.successGoal all { rd with target := t, columns := cs } as = P.successGoal all rd as := ⟨rfl, rfl⟩

/-- 題名: 製品の実行では、仕様に明示されていない前提を使う証明を足しても、終了の大分類、検証の成否、どの命題の異常の有無と結果も変わらない

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `e` — 足す証拠。例: 仕様に無い前提を使う証明
* `p` — 仕様の命題 -/
theorem run_unstated_no_effect (i : Input) (L : Project) (e : ProofEvidence)
    (hb : e.binding = genBinding (request i).spec (request i).impl)
    (hm : ∃ p ∈ (request i).spec.propositions, e.key = p.key)
    (hu : ∀ p ∈ (request i).spec.propositions, e.key = p.key →
      withinStated ((request i).spec.statedFor p) e.artifact.used = false) :
    (mkReport (checkers i L) { request i with evidence := e :: (request i).evidence }).exitClass = (mkReport (checkers i L) (request i)).exitClass ∧
    verify (checkers i L) { request i with evidence := e :: (request i).evidence } = verify (checkers i L) (request i) ∧
    ∀ p ∈ (request i).spec.propositions,
      (HasAnomaly (checkers i L) { request i with evidence := e :: (request i).evidence } p ↔ HasAnomaly (checkers i L) (request i) p) ∧
      rowResult (checkers i L) { request i with evidence := e :: (request i).evidence } p = rowResult (checkers i L) (request i) p := by
  refine unstated_evidence_no_effect _ _ e hb hm hu fun p _ _ h => ?_
  have h1 := satResult_run i L ((request i).spec.statedFor p) e.statedSat
  have h2 := satResult_run i L e.artifact.used e.usedSat
  unfold evidenceVerdict at h
  cases ha : e.artifact <;> simp only [ha, observeWith, Artifact.used] at h h2 <;>
    simp only [classify] at h <;> (repeat' split at h) <;> simp_all

end Flowtract.Verify
