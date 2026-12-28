import Flowtract.Verify.ProductRun
import Flowtract.Verify.PrintedReport
import Flowtract.Reading.Parts

/-!
# Flowtract.Verify.ProgramFacts — general statements, said of the goals of a product run

`partialCorrect_only_success` and `goal_without_identification` speak about a general relation and about one case. Here they are said of the
goals the kernel is asked.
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

end Flowtract.Verify
