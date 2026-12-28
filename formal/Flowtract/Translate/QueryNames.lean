import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.QueryNames — how the calls of a declared function are written in the query of a delivered node

`step_names_clear` says this of the statements of scripts. Here it is said of the nodes for which the tool sends one query.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Named callsOf unplacedCalls byName wholeRow)

/-- **A call of a declared function is written with its declared name, and a result whose columns have no stated order is read by name.**

題名: 渡された変換で、問い合わせ 1 つで作るどのノードでも、宣言した外部の関数の呼び出しは宣言したとおりの名前で書かれ、列の順序の決まっていない呼び出しの結果は、文が列の名前だけで読み、1 行の全体を値にすることも無い

解析器の答えのうち、値の意味を持たない列の型を書き直し、文字列に書かれた値を戻した後のもの（`Tree.stated`）について述べる。その書き直しは、呼び出しを加えも除きもしないとは、ここでは述べない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `cs` — 渡された契約の全体
* `n` — ノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `sql` — 解析した文
* `stmt` — 読んだ木
* `m` — 解析器の答えを、読む前に書き直したもの
* `c` — 関数の呼び出し -/
theorem step_query_names {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep cs, i.reading.report = some rep ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (queryOnly raw = true → raw.incremental = none →
        ∃ sql m stmt, queryOf cs raw = .ok sql ∧ GoogleSql.Tree.read (d.treeDecls cs).env (raw.wholeText sql) m = .ok stmt ∧
          (∀ c ∈ callsOf m, Named (d.treeDecls cs).env.spelling (raw.wholeText sql) c) ∧
          ∀ c ∈ unplacedCalls (d.treeDecls cs).env.spelling m,
            byName ((unplacedCalls (d.treeDecls cs).env.spelling m).map (·.1)) (unplacedCalls (d.treeDecls cs).env.spelling m).length (raw.wholeText sql) = true ∧ wholeRow m c.2 = false) := by
  obtain ⟨rep, ds, cs, h1, -, h3, hn⟩ := step_origin h
  refine ⟨rep, cs, h1, h3, fun n hm => ?_⟩
  obtain ⟨raw, hr, e, snap, -, -, sql, tables, moved, hs, -, ho⟩ := hn n hm
  refine ⟨raw, hr, e, fun hq hi => ?_⟩
  generalize n.source = src at ho
  cases ho with
  | query _ ha =>
    obtain ⟨_, _, _, m, blind, -, -, -, -, h5, -⟩ := ha
    have h6 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (GoogleSql.Tree.withReasons_ok.1 h5).1).2).1
    exact ⟨sql, _, _, hs, h5, GoogleSql.Tree.names_ok h6, GoogleSql.Tree.order_ok h6⟩
  | view hc | script hc | only hc | operation hc | keeps hc => rw [hq] at hc; cases hc
  | update hc => rw [hi] at hc; cases hc

end Flowtract.Translate
