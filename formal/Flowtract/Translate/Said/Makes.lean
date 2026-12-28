import Flowtract.GoogleSql.Tree.Script.Said.Makes
import Flowtract.Translate.Called

/-!
# Flowtract.Translate.Said.Makes — the statements that make a function, in what is delivered

`GoogleSql.Tree.Reference.makes_matched` for every statement of a delivered translation: the translation has checked that the name is new, whatever the case of its letters, and that OR REPLACE stands where the
pages ask for it. What stays a premise is that the body can be read as it is written (`written`), and for a function that stays that BigQuery accepts it (`World.refuses`: the SQL is valid).
-/

namespace Flowtract.Translate

/-- 題名: 渡された変換のどのスクリプトでも、関数を作る文は、スクリプト自身のために失敗することがなく、後の文から見える関数は、その関数と、前に見えた関数である

関数の本体が、書かれたとおりに読めることを前提とする。

変数:
* `sha` — ハッシュの計算
* `i` — 変換に渡された入力
* `format` — 出力の形式
* `toFile` — ファイルへ書くかどうか
* `d` — 渡された変換 -/
theorem step_makes_said {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun t z => ∀ g ∈ z.does.2.funs, g ∉ z.before.funs → ∀ e, g.written t.env = .ok e → z.does.2.funs = g :: z.before.funs ∧
      ∃ st f joined, z.item.raw t.env z.before z.answer = .ok (st, joined) ∧ st.coded t.env z.before.target = .function f ∧
        GoogleSql.Tree.Reference.Makes t.env z.before.funs g (if f.1.2.2.1 = "CREATE_TEMP" then .new else .replace) (decide (f.1.2.2.1 = "CREATE_TEMP")) e)) :=
  step_every_statement (fun _ _ hr _ g hg hn e he => by
    obtain ⟨st, f, joined, y, h1, h2, h3, h4⟩ := GoogleSql.Tree.item_makes hr hg hn
    obtain ⟨h5, h6⟩ := GoogleSql.Tree.Reference.functionOf_makes h3 (h4 ▸ hg) hn he
    exact ⟨h4 ▸ h5, st, f, joined, h1, h2, h6⟩) h

end Flowtract.Translate
