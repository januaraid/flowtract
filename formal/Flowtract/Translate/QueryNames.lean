import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.QueryNames — how the calls of a declared function are written in the query of a delivered node

`step_names_clear` says this of the statements of scripts. Here it is said of the nodes for which the tool sends one query.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Named callsOf unplacedCalls byName wholeRow)

/-- 意味: 答え `m` の中の、宣言した外部の関数のどの呼び出しも、解析した文 `text` に、宣言したとおりの名前で書かれていて、列の順序の決まっていない呼び出しの結果は、文が列の名前だけで
読み、1 行の全体を値にすることも無いこと。`names` は、宣言したとおりの名前を答えるもの。 -/
def WellNamed (names : GoogleSql.Tree.Spellings) (text : String) (m : Proto.Msg) : Prop :=
  (∀ c ∈ callsOf m, Named names text m c) ∧
    ∀ c ∈ unplacedCalls names m, byName ((unplacedCalls names m).map (·.1)) (unplacedCalls names m).length text = true ∧ wholeRow m c.2 = false

/-- **A call of a declared function is written with its declared name, and a result whose columns have no stated order is read by name.**

題名: 渡された変換で、問い合わせ 1 つで作るどのノードでも、宣言した外部の関数の呼び出しは宣言したとおりの名前で書かれ、列の順序の決まっていない呼び出しの結果は、文が列の名前だけで読み、1 行の全体を値にすることも無い

渡されたノードの木は、そのノードの SQL から作った要求への解析器の答えを、値の意味を持たない列の型を書き直し、文字列に書かれた値を戻してから（`Tree.stated`）、読んだものである。
ここで述べるのは、書き直した後の答えの中の、呼び出しのすべてについてである。その書き直しが、呼び出しを加えも除きもしないとは、ここでは述べない。期限で行が消えるテーブルを読むノードでは、
読んだ木に、行が欠けていてもよいことを書き加えてある（`losing`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds`、`cs` — 記述子と、渡された契約の全体
* `n` — ノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `sql` — 解析した文
* `tables` — 解析のときに宣言した表
* `r`、`m` — 解析器への要求と、その答え
* `blind` — 値の意味を持たない列として、読む前に型を書き直した列の一覧。どの列を書き直したかは述べない（`Answers`）
* `q` — 更新した後の内容を読む印を決めるための計画
* `snap` — ノードが、読んだ時点の結果を写し取ったテーブルとしてモデルに載るかどうか
* `stmt` — 答えを読んだ木
* `c` — 関数の呼び出し -/
theorem step_query_names {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (queryOnly raw = true → raw.incremental = none →
        ∃ sql tables r m blind q snap stmt, queryOf cs raw = .ok sql ∧ (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before n.name) tables ∧
          request ds tables cs raw.name (raw.wholeText sql) = .ok r ∧ Answered ds i.responses r m ∧
          GoogleSql.Tree.read (d.treeDecls cs).env (raw.wholeText sql) (GoogleSql.Tree.stated blind (raw.wholeText sql) false (GoogleSql.Tree.createdQuery m)) = .ok stmt ∧
          n.source = stageOf snap raw.kind (reading (movedBefore (d.trees.before n.name)) q (losing raw tables stmt)) ∧
          WellNamed (d.treeDecls cs).env.spelling (raw.wholeText sql) (GoogleSql.Tree.stated blind (raw.wholeText sql) false (GoogleSql.Tree.createdQuery m))) := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_origin h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hm => ?_⟩
  obtain ⟨raw, hr, e, snap, -, -, sql, tables, hs, hd, hw, ho⟩ := hn n hm
  refine ⟨raw, hr, e, fun hq hi => ?_⟩
  generalize n.source = src at ho ⊢
  obtain ⟨_, ho⟩ := ho
  cases ho with
  | query _ ha =>
    obtain ⟨r, resp, payload, m, blind, a1, a2, a3, a4, h5, -⟩ := ha
    have h6 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (GoogleSql.Tree.withReasons_ok.1 h5).1).2).1
    exact ⟨sql, tables, r, m, blind, _, _, _, hs, hd, hw, a1, ⟨resp, payload, a2, a3, by rw [(request_entry a1).2]; exact a4⟩, h5, rfl, GoogleSql.Tree.names_ok h6, GoogleSql.Tree.order_ok h6⟩
  | view hc | script hc | only hc | operation hc | keeps hc | outer hc | shown hc => rw [hq] at hc; cases hc
  | update hc => rw [hi] at hc; cases hc

end Flowtract.Translate
