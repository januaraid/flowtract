import Flowtract.GoogleSql.Tree.Script.Columns
import Flowtract.Translate.Copied

/-!
# Flowtract.Translate.ColumnsRead — the columns that are known of a table are those that the statements of the script make

`Tree.item_columns` says it of one statement. Here it is carried through the jobs of a script, and `step_scope_columns` says it of every script of a delivered translation. With it, the names by which the
update statements of the tools address the columns of the table of the node are not a second record beside the statements: they are what the statements do.
-/

namespace Flowtract.Translate

open GoogleSql.Tree (Scope Command NoSaved columnsAfter)

theorem Items.columns {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') {n : String} (hk : NoSaved n) :
    n ∉ s.ended → s'.columnNames n = columnsAfter n (s.columnNames n) cs ∧ n ∉ s'.ended := by
  induction h with
  | nil => exact fun hn => ⟨rfl, hn⟩
  | cons _ _ h3 _ ih =>
    intro hn
    have h3 := Desk.reads_ok h3
    obtain ⟨h5, h6⟩ := ih (GoogleSql.Tree.item_ended h3 hn)
    exact ⟨by rw [h5, GoogleSql.Tree.item_columns h3 hn hk, GoogleSql.Tree.columnsAfter_append], h6⟩

theorem Jobs.columns {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') {n : String} (hk : NoSaved n) (hp : (GoogleSql.Analyzer.nameParts? n).isSome = true) :
    n ∉ s.ended → s'.columnNames n = columnsAfter n (s.columnNames n) cs := by
  induction h with
  | nil => exact fun _ => rfl
  | cons _ _ _ h4 _ ih =>
    intro hn
    obtain ⟨h5, h6⟩ := h4.columns hk hn
    obtain ⟨h7, h8⟩ := GoogleSql.Tree.nextJob_kept hp h6
    rw [ih h8, h7, h5, GoogleSql.Tree.columnsAfter_append]

/-- **What Flowtract knows of the columns of a table is what the statements make.**

題名: 渡された変換のどのスクリプトでも、最後の文の後に見えるテーブルの列の名前は、読んだ文がそのテーブルに作る列の名前であり、順序も同じである

ツールの更新の文は、列を名前で指す。その名前は、読み取りが文と並べて覚えておくもの（`Scope.columnNames`）から来る。文がすること（`Command.columns`）と食い違えば、別の列を指しうる。CREATE TABLE、
LIKE、COPY、CLONE、ALTER TABLE、DROP、行を変える文、ROLLBACK、条件の付いた文、ジョブの終わりの、どれを通っても、食い違わない。最初の文の前からあるテーブルの列は、`before` のものである。

述べていないこと: 期限で消える行、写し、キーの確認の文が加わった後の並びと、そこから作るノードの列の名前。変換は、それを渡すたびに確かめる（`Script.namesColumns`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `before` — スクリプトの最初の文の前に見えるもの
* `texts` — ジョブの文字列の並び
* `cs` — 読んだ文の並び
* `s` — 最後の文の後に見えるもの
* `n` — プロジェクトのテーブルの名前。例: `p.mart.daily` -/
theorem step_scope_columns {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d fun t before texts => ∀ cs s, Jobs t 0 before texts cs s → ∀ n, (GoogleSql.Analyzer.nameParts? n).isSome = true → NoSaved n →
      s.columnNames n = columnsAfter n (before.columnNames n) cs) := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq => ?_⟩
  obtain ⟨tables, hs, -⟩ := hp hq
  refine ⟨tables, hs, fun path before texts ht commands s hj m hm hk => hj.columns hk hm ?_⟩
  have : before.ended = [] := by cases ht <;> rfl
  rw [this]; exact List.not_mem_nil

end Flowtract.Translate
