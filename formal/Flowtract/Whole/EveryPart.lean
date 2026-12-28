import Flowtract.GoogleSql.Tree.Script.CommandWhole
import Flowtract.GoogleSql.Tree.Script.LivesAt
import Flowtract.Translate.Faithful
import Flowtract.Translate.Sends
import Flowtract.Whole.Bare

/-!
# Flowtract.Whole.EveryPart — of what a delivered translation runs, no part is without an outcome

The meaning of a statement is made of the outcomes of its parts. Were there a part without an outcome, a run that gets there would have none, and a verification would say nothing of it. That there is always **an** outcome (`Translate.step_run`) does not exclude this. Here it is excluded for the query of every node of every delivered translation (`step_whole`), and for the statements of a script as they stood before they were turned into queries (`step_statement_whole`).
A function of the script has been replaced by its body there; that every body has an outcome for all values of the arguments (`Tree.FunDef.Whole`) is shown by neither.

What it does not say: that every outcome BigQuery has is among those of a part. One outcome is enough for this theorem; a set of outcomes that is too small would satisfy it. That is the trusted correspondence of the rules with BigQuery (`Tree.Script.ReferenceWhole`).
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

題名: 渡された変換の実行がどのノードに達しても、そのノードの文のどの部分にも、使うどの関数にも、どの引数の値でも、結果かエラーが少なくとも 1 つある

意味: 変換が受け付けたどのノードの文も、書き直した形で、部分ごとに、結果かエラーを少なくとも 1 つ持つ。書き直した形は、読んだ文とちょうど同じ結果を許す。ノードに条件があるときに代わりに読む文も同じである。

外部の表関数の答えの行が、どの引数でも、契約の列の数を持つ世界について述べる。契約に従う世界は、契約の述べない引数への答えだけを替えて、必ずそのような世界にできる（`Translate.Delivered.Sound.regular`）。

述べていないこと: 部分に許される結果が、BigQuery の返しうるものを漏れなく含むこと（規則と BigQuery の対応は、信頼している）。SQL を読んだ木が、書かれた SQL の意味を述べていること。スクリプトの文を問い合わせに直す前の形（INSERT や MERGE など）の部分のこと（`step_statement_whole` が述べる）。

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

/-- **The same for the statements of a script, before they are turned into queries.** `step_whole` speaks of the queries that stand for INSERT, UPDATE, DELETE, MERGE and the rest; here the statements themselves are the subject.

題名: 渡された変換のスクリプトのどの文に実行が達しても、その文に結果かエラーが少なくとも 1 つあり、文のどの部分にも、使うどの関数にも、どの引数の値でも、結果かエラーが少なくとも 1 つある

意味: 渡された変換のノードごとの処理 `ws` のどれかがスクリプトで、その前のノードが `its` を残し、スクリプトの文が `c` の前まで成功し、`c` を行うとき、`c` は `Command.Whole` を満たす。行を変える文では、行を作る問い合わせ、条件、列に書く式、対象のテーブルについて述べる。
条件の付いた文では、条件のテーブルと、行わないときに残すテーブルについても述べる。部分は、行わない分岐の中のものも含む。

外部の表関数の答えの行についての前提は、`step_whole` と同じである。

述べていないこと: 部分に許される結果が、BigQuery の返しうるものを漏れなく含むこと。スクリプトの文の並びが、作者の書いた SQL の意味を述べていること（文の並びは、変数の読み取りをテーブルの読み取りに、SQL で定義した関数の呼び出しを本体に置き換え、分岐と繰り返しを文ごとの条件に直した後のものである）。テーブルがあるために行わない CREATE TABLE と、DROP。

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `i` — シェルが渡したもの全体
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — ノードごとの、実行の場合（テーブルが在るか、全件更新か）
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `ws` — ノードごとに実行するもの
* `xs` — その処理と、それを直した問い合わせのノードの組
* `all` — プロジェクトの契約の定数
* `E` — 環境と、外部の処理の答え
* `U` — 値の意味を持たない列の値
* `F` — すべての列を持つ、実行の前のテーブル
* `xb`、`x`、`xa` — ノードの処理のうち、あるスクリプト `x` と、その前のものと後のもの
* `start` — スクリプトの前に分かっていること
* `outs` — スクリプトの後に残るテーブル
* `cb`、`c`、`ca` — そのスクリプトの文のうち、ある文 `c` と、その前のものと後のもの
* `ms` — 文ごとの、式を計算するノードの名前
* `its` — 前のノードが残したもの
* `st` — `c` の前までに、スクリプトが書いたもの -/
theorem step_statement_whole {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : Translate.step sha i = .done format toFile d) {cs : List ContractDecl}
    (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) :
    ∃ rep ds ws, ∃ xs : List NodeWork, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
      GoogleSql.Core.Each (fun n w => Translate.FromArtifact i d rep ds cs n (p n.name) w) d.nodes ws ∧ xs.map (·.work) = ws ∧ xs.flatMap (·.nodes) = d.trees.nodes p ∧
      ∀ (all : List GoogleSql.Core.Contract) {E : GoogleSql.Core.RunWorld} (_ : ∀ n, Regular (d.caseDecls cs p) (E.at n)) {U : Type} {F : FullTables U}, F.Fits (d.inputs ++ d.present p) → (d.declsAt all p).Fits F.kept →
        ∀ {xb xa : List NodeWork} {x : NodeWork}, xs = xb ++ x :: xa → ∀ {start : Names} {outs : List (String × String)} {cb ca : List Command} {c : Command} {ms : List String}, x.work = .script start outs (cb ++ c :: ca) ms →
          ∀ {its : List (String × Item)}, Nodes.Ev F.stored (fun n => meaning (d.caseDecls cs p) (E.at n) n) [] (xb.flatMap (·.nodes)) (.ok its) →
            ∀ {st : State}, Script.Ev (start.has.lookup ·) (GoogleSql.Tree.before F.stored its start) [] (withMeaning (fun n => meaning (d.caseDecls cs p) (E.at n) n) ms cb) (st, none) → c.runs (start.has.lookup ·) st →
              ∃ m, ms[cb.length]? = some m ∧ c.Whole (Translate.externs cs) (meaning (d.caseDecls cs p) (E.at m) m) (st.tables (GoogleSql.Tree.before F.stored its start (meaning (d.caseDecls cs p) (E.at m) m))) := by
  obtain ⟨rep, ds, ws, xs, h1, h2, h3, h4, h5, h6, h7, -, h8⟩ := Translate.step_pieces h hc p
  refine ⟨rep, ds, ws, xs, h1, h2, h3, h4, h5, fun all E hE U F hF hf xb xa x hx start outs cb ca c ms hw its hr st hs hrun => ?_⟩
  subst hx
  have hN : ∀ n, Silent (meaning (d.caseDecls cs p) (E.at n) n) := fun _ => (meaning_noReads (cs := cs) rfl _ _).scalar
  have apart := h8 all U F hF hf
  obtain ⟨names, beside, nodes, work⟩ := x
  cases hw
  have hconv := (Translate.step_sound h hc).converts p
  rw [← h5] at hconv
  unfold Pipeline.conv at hconv
  split at hconv
  · rw [bind_ok] at hconv; obtain ⟨_, hconv, -⟩ := hconv; simp at hconv
  simp only [refuse_else] at hconv
  have hconv := hconv.2
  simp only [List.flatMap_append, List.flatMap_cons] at hconv
  obtain ⟨D', C', vs', cl', h9, hD, hT⟩ := Nodes.full (H := fun _ => F.stored) hE hN _ hconv ⟨rfl, rfl, rfl⟩
    (fun n => show TablesFull _ (GoogleSql.Tree.seen F.stored (meaning (d.caseDecls cs p) (E.at n) n) []) by
      rw [show GoogleSql.Tree.seen F.stored (meaning (d.caseDecls cs p) (E.at n) n) [] = F.stored from funext fun _ => funext fun _ => by unfold GoogleSql.Tree.seen; rfl]
      exact FullTables.full hF cs) (Nodes.evAt_const.2 hr)
  have own := Translate.step_owns h
  rw [← h6] at own
  simp only [List.flatMap_append, List.flatMap_cons] at own
  have there : ∀ n ∈ its.map (·.1), n ∈ xb.flatMap (·.names) := fun n hn => by
    rcases nodesAt_names (Nodes.evAt_const.2 hr) rfl n hn with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
      exact List.mem_flatMap.2 ⟨z, hz, (apart z (List.mem_append_left _ hz)).made y hy⟩
    · cases h
  refine Turned.whole hE hN (fun n => Translate.case_helpers d cs p E n) (apart _ (List.mem_append_right _ (.head _))).turned (fun n hn => ?_) h9 hD hT hs hrun
  refine List.lookup_eq_none_iff.2 fun q hq => ?_
  have h10 := there q.1 (List.mem_map_of_mem hq)
  refine bne_iff_ne.2 fun e => ?_
  subst e
  rcases List.mem_append.1 hn with hn | hn
  · exact (List.nodup_append.1 own).2.2 _ h10 _ (List.mem_append_left _ hn) rfl
  · exact h7 _ (List.mem_append_right _ (.head _)) _ hn (h6 ▸ by rw [List.flatMap_append]; exact List.mem_append_left _ h10)

end Flowtract.Whole
