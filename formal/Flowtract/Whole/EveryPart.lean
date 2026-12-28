import Flowtract.GoogleSql.Tree.Script.PipelineWhole
import Flowtract.Translate.Faithful
import Flowtract.Whole.Bare

/-!
# Flowtract.Whole.EveryPart — of what a delivered translation runs, no outcome of a part is missing

The meaning of a statement is made of the outcomes of its parts. Were there a part without an outcome, a run that gets there would have none, and a verification would say nothing of it. That there is always **an** outcome (`Translate.step_run`) does not exclude this. Here it is excluded for every statement of every delivered translation.
-/

namespace Flowtract.Whole

open Translate (StepInput Delivered ContractDecl FullTables contractsOf treeDecls)
open GoogleSql.Tree

theorem FullTables.full {U : Type} {F : FullTables U} {ts : List Schema.Table} (h : F.Fits ts) (cs : List ContractDecl) : TablesFull (treeDecls ts cs) F.stored := by
  intro n l hl
  obtain ⟨res, h1, h2⟩ := Translate.FullTables.run h cs n l hl
  refine ⟨⟨res, h1⟩, fun t ht => h2 t ?_⟩
  obtain ⟨a, h3, h4⟩ := h1
  obtain ⟨b, h5, h6⟩ := ht
  rw [h3] at h5; cases h5
  rw [h4, h6]

/-- **What the translation accepts has a meaning in every part, for all rows the inputs can have.**

題名: 渡された変換の実行がどのノードに達しても、そのノードの文のどの部分にも、使うどの関数にも、どの引数の値でも意味があり、結果の抜けた部分が無い

意味: 変換が受け付けたどのノードの文も、書き直した形で、部分ごとに結果かエラーを必ず持つ。書き直した形は、読んだ文とちょうど同じ結果を許す。ノードに条件があるときに代わりに読む文も同じである。

外部の表関数の答えの行が、どの引数でも、契約の列の数を持つ世界について述べる。契約に従う世界は、契約の述べない引数への答えだけを替えて、必ずそのような世界にできる（`step_run`）。

述べていないこと: SQL を読んだ木が、書かれた SQL の意味を述べていること。スクリプトの文を問い合わせに直す前の形（INSERT や MERGE など）の部分のこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `i` — シェルが渡したもの全体
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — ノードごとの、実行の場合（テーブルが在るか、全件更新か）
* `E` — 環境と、外部の処理の答え
* `H` — それぞれの文が見つける、外部の入力テーブルの内容
* `before`、`x`、`after` — その場合に動くノードのうち、あるノード `x` と、その前のものと後のもの
* `its` — `x` の前のノードが残したもの
* `n` — `x` を計算するノード -/
theorem step_whole {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : Translate.step sha i = .done format toFile d) {cs : List ContractDecl}
    (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {E : GoogleSql.Core.RunWorld} (hE : ∀ n, Regular (d.caseDecls cs p) (E.at n)) {U : Type} {H : String → FullTables U}
    (hH : ∀ n, (H n).Fits (d.inputs ++ d.present p)) {before after : List GoogleSql.Tree.Node} {x : GoogleSql.Tree.Node} (hx : d.trees.nodes p = before ++ x :: after) {its : List (String × Item)}
    (hr : Nodes.EvAt (fun n => (H n).stored) (fun n => meaning (d.caseDecls cs p) (E.at n) n) [] before (.ok its)) (n : String) :
    x.Whole (Translate.externs cs) (meaning (d.caseDecls cs p) (E.at n) n) (GoogleSql.Tree.seen (H n).stored (meaning (d.caseDecls cs p) (E.at n) n) its) :=
  Pipeline.whole (hx ▸ (Translate.step_sound h hc).converts p) hE (fun _ => (meaning_noReads (cs := cs) rfl _ _).scalar) (fun n => FullTables.full (hH n) cs) hr n

end Flowtract.Whole
