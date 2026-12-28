import Flowtract.GoogleSql.Tree.Script.Said.Serves
import Flowtract.Translate.Said.Texts

/-!
# Flowtract.Translate.Said.Outside — the meanings of a delivered translation, for processing outside the script

`GoogleSql.Tree.Reference.outside_matched` asks of the meanings that can be chosen the limits of a type (`case_limiting`), and that `IS NULL`, `NOT` and `=` have their meaning. No contract of a project can have these names.
-/

namespace Flowtract.Translate

/-- 題名: 渡された変換のどの場合でも、`IS NULL`、`NOT` と `=` は、その意味を持つ。プロジェクトの契約は、どの名前も持てない

変数:
* `d` — 渡された変換
* `cs` — プロジェクトの契約
* `p` — 前からあるテーブルごとの、実行の道
* `w` — 世界
* `m` — ノード -/
theorem case_judging (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (w : GoogleSql.Core.World) (m : String) : (GoogleSql.Tree.meaning (d.caseDecls cs p) w m).Judging := by
  refine GoogleSql.Tree.Reference.judging_meaning fun e he => ?_
  have he : e ∈ externs cs := he
  have key : ∀ s, GoogleSql.Tree.hasMeaning ("GoogleSQL:" ++ s) ≠ false → e.name ≠ "GoogleSQL:" ++ s := fun s hu hs => absurd (hs ▸ (externs_not_builtin cs e he s hs).2) hu
  exact ⟨key "$is_null" (by decide +kernel), key "$not" (by decide +kernel), key "$equal" (by decide +kernel)⟩

end Flowtract.Translate
