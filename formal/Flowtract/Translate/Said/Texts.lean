import Flowtract.GoogleSql.Tree.Script.Said.Meanings
import Flowtract.Translate.ReferenceSaid

/-!
# Flowtract.Translate.Said.Texts — the meanings of a delivered translation, for CALL and EXECUTE IMMEDIATE

The lemmas `GoogleSql.Tree.Reference.call_matched` and `text_matched` ask three things of the meanings that can be chosen: the limits of a type (`case_limiting`), that `=` compares, and that the functions the
expressions call have a value or an error. All three hold for the declarations of every delivered translation, in every world and for every case of the tables.
-/

namespace Flowtract.Translate

/-- 題名: 渡された変換のどの場合でも、`=` は、2 つの値を比べた結果を値に持つ。プロジェクトの契約は、`=` の名前を持てない

変数:
* `d` — 渡された変換
* `cs` — プロジェクトの契約
* `p` — 前からあるテーブルごとの、実行の道
* `w` — 世界
* `m` — ノード -/
theorem case_comparing (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (w : GoogleSql.Core.World) (m : String) : (GoogleSql.Tree.meaning (d.caseDecls cs p) w m).Comparing := by
  refine GoogleSql.Tree.Reference.comparing_meaning fun e he hs => ?_
  have he : e ∈ externs cs := he
  have h := (externs_not_builtin cs e he "$equal" hs).2
  rw [hs] at h
  exact absurd h (by decide +kernel)

/-- 題名: 渡された変換のどの場合でも、モデルに意味のある、契約のものでない関数と CAST には、どの引数でも、値かエラーがある

変数:
* `d` — 渡された変換
* `cs` — プロジェクトの契約
* `p` — 前からあるテーブルごとの、実行の道
* `w` — 世界
* `m` — ノード -/
theorem case_settles (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (w : GoogleSql.Core.World) (m : String) :
    (GoogleSql.Tree.meaning (d.caseDecls cs p) w m).Settles (GoogleSql.Tree.Reference.settlesCall (d.caseDecls cs p)) GoogleSql.Tree.Reference.settlesCast :=
  GoogleSql.Tree.Reference.settles_meaning

end Flowtract.Translate
