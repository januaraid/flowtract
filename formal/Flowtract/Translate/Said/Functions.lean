import Flowtract.GoogleSql.Tree.Script.Said.Functions
import Flowtract.Translate.Called

/-!
# Flowtract.Translate.Said.Functions — the functions of the script, in what is delivered

`GoogleSql.Tree.Reference.functions_matched` for every statement of a delivered translation. The condition is computed from the functions that are visible at the statement (`functionsB`); it holds for functions,
in SQL or in JavaScript, whose bodies call no other function of the script. A script that sets the default time zone is outside.
-/

namespace Flowtract.Translate

/-- 題名: 渡された変換のどのスクリプトのどの文も、見える関数が呼び合わず、既定のタイムゾーンを決めていなければ、書かれた関数に許される結果を、どれも許す

関数が呼び合わないことは、計算できる検査（`functionsB`）で確かめる。文の中で関数を作っている文では、その文の前に見える関数について述べる。

変数:
* `sha` — ハッシュの計算
* `i` — 変換に渡された入力
* `format` — 出力の形式
* `toFile` — ファイルへ書くかどうか
* `d` — 渡された変換 -/
theorem step_functions_said {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun t z => ∃ os ds,
      z.item.original t.env z.before z.answer = .ok (os, ds) ∧
        (GoogleSql.Tree.Reference.functionsB t.env z.before.funs = true → z.before.zone = none → ∀ (τ : GoogleSql.Tree.VarTypes) (Γ : GoogleSql.Tree.Reference.Scene), τ.defs = ds →
          Γ.funs = GoogleSql.Tree.ownedDefs t.env z.before.funs → (∀ x ∈ Γ.vars, τ x.1 = some x.2.1) → GoogleSql.Tree.Reference.VarTypes.Sees τ Γ))) :=
  step_every_statement (fun _ _ hr _ => let ⟨os, ds, _, _, h1, _, _, _, h2⟩ := GoogleSql.Tree.item_called hr
    ⟨os, ds, h1, fun hf hz _ _ hd hF hV => GoogleSql.Tree.Reference.functions_matched (GoogleSql.Tree.Reference.functionsB_ok hf) (by rw [hz, ite_self] at h2; exact hd ▸ h2) hF hV⟩) h

end Flowtract.Translate
