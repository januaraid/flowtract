import Flowtract.GoogleSql.Tree.Script.EndedTables
import Flowtract.Translate.Copied

/-!
# Flowtract.Translate.ColumnsRead — what the statements of a script do to the tables, along its jobs

`Tree.item_columns` says it of one statement. Here it is carried through the jobs of a script, and `step_scope_columns` says it of every script of a delivered translation. With it, the names by which the
update statements of the tools address the columns of the table of the node are not a second record beside the statements: they are what the statements do. `step_ended` says that no statement of a later job
touches a temporary table of an earlier one.
-/

namespace Flowtract.Translate

open GoogleSql.Tree (Scope Command NoSaved columnsAfter)

theorem Items.columns {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') {n : String} (hk : NoSaved n) :
    s'.columnNames n = columnsAfter n (s.columnNames n) cs := by
  induction h with
  | nil => rfl
  | cons _ _ h3 _ ih => rw [ih, GoogleSql.Tree.item_columns (Desk.reads_ok h3) hk, GoogleSql.Tree.columnsAfter_append]

theorem Jobs.columns {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') {n : String} (hk : NoSaved n) (hp : (GoogleSql.Analyzer.nameParts? n).isSome = true) :
    s'.columnNames n = columnsAfter n (s.columnNames n) cs := by
  induction h with
  | nil => rfl
  | cons _ _ _ h4 _ ih => rw [ih, GoogleSql.Tree.nextJob_kept hp, h4.columns hk, GoogleSql.Tree.columnsAfter_append]

/-! ## Temporary tables that ended with an earlier job -/

theorem Items.avoids {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') {n : String} (hk : NoSaved n) :
    s.Gone n → s'.Gone n ∧ ∀ c ∈ cs, n ∈ c.touched → c.assigns n = true := by
  induction h with
  | nil => exact fun hg => ⟨hg, nofun⟩
  | cons _ _ h3 _ ih =>
    intro hg
    obtain ⟨h1, h2⟩ := GoogleSql.Tree.item_avoids (Desk.reads_ok h3) hg hk
    obtain ⟨h4, h5⟩ := ih h1
    exact ⟨h4, fun c hc => (List.mem_append.1 hc).elim (h2 c) (h5 c)⟩

theorem Jobs.avoids {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') {n : String} (hk : NoSaved n) :
    s.Gone n → ∀ c ∈ cs, n ∈ c.touched → c.assigns n = true := by
  induction h with
  | nil => exact fun _ => nofun
  | cons _ _ _ h4 _ ih =>
    intro hg
    obtain ⟨h1, h2⟩ := h4.avoids hk hg
    exact fun c hc => (List.mem_append.1 hc).elim (h2 c) (ih (GoogleSql.Tree.nextJob_gone (.inl h1)) c)

theorem Items.ended {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : s'.ended = s.ended := by
  induction h with
  | nil => rfl
  | cons _ _ h3 _ ih => exact ih.trans (GoogleSql.Tree.item_ended (Desk.reads_ok h3))

/-- Every name that ended is a table that is gone, if it was so before. -/
theorem Jobs.gone {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') {n : String} (hk : NoSaved n) :
    (n ∈ s.ended → s.Gone n) → n ∈ s'.ended → s'.Gone n := by
  induction h with
  | nil => exact id
  | @cons _ s _ _ _ _ _ _ s1 _ _ _ _ _ h4 _ ih =>
    intro hs
    refine ih fun hn => GoogleSql.Tree.nextJob_gone ?_
    refine ((GoogleSql.Tree.nextJob_lasts s1 n).2.1 hn).imp_left fun h => ?_
    exact (h4.avoids hk (hs (h4.ended ▸ h))).1

theorem Jobs.parted {t : Desk} {rest : List String} {s' : Scope} : ∀ {first : List String} {j : Nat} {s : Scope} {cs : List GoogleSql.Tree.Command}, Jobs t j s (first ++ rest) cs s' →
    ∃ a b s1, cs = a ++ b ∧ Jobs t j s first a s1 ∧ Jobs t (j + first.length) s1 rest b s'
  | [], _, s, cs, h => ⟨[], cs, s, rfl, .nil, h⟩
  | _ :: first, j, _, _, .cons h1 h2 h3 h4 h5 => by
    obtain ⟨a, b, s1, e, h6, h7⟩ := Jobs.parted h5
    exact ⟨_ ++ a, b, s1, by rw [e, List.append_assoc], .cons h1 h2 h3 h4 h6, by rw [List.length_cons, show j + (first.length + 1) = j + 1 + first.length by omega]; exact h7⟩

/-- **No statement of a later job touches a temporary table of an earlier one.** BigQuery drops the temporary tables of a job when it ends, and in the model they stay in the state; the two agree because the later statements keep away
from their names (`Scope.unended` refuses the others). Two things are left out: the names under which the rows for a ROLLBACK are kept (`NoSaved`), and a statement that puts a value into a variable whose table has the name (`Command.assigns`). It would be false if `CREATE TEMP TABLE picked` were read in two jobs of one node.

題名: 渡された変換のどのスクリプトでも、後のジョブの文は、前のジョブとともに終わった一時的なテーブルを、作らず、変えず、消さない。ただし、`flowtract_saved_` と番号の名前と、同じ名前の変数に値を入れる文については述べない

終わったテーブルの名前は、`GoogleSql.Tree.nextJob_lasts` のとおり、前のジョブの終わりに見えて、パイプラインのテーブルの名前でも、`project.dataset.table` の形でもないものである。

述べていないこと: 後の文が読むテーブルのこと。終わったテーブルは、後の要求の一覧に載らない（`GoogleSql.Tree.nextJob_lasts`）ので、解析器がその名前を見つけない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `before` — スクリプトの最初の文の前に見えるもの
* `first`、`rest` — 前のジョブの文字列と、後のジョブの文字列
* `cs` — 読んだ文の並び。`a` は前のジョブの文、`b` は後のジョブの文
* `s`、`s1` — 最後のジョブの後に見えるものと、前のジョブがすべて終わった後に見えるもの
* `n` — 終わったテーブルの名前。例: `picked` -/
theorem step_ended {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d fun t before texts => ∀ first rest cs s, texts = first ++ rest → Jobs t 0 before texts cs s →
      ∃ a b s1, cs = a ++ b ∧ Jobs t 0 before first a s1 ∧ Jobs t first.length s1 rest b s ∧ ∀ n ∈ s1.ended, NoSaved n → s1.table? n = none ∧ ∀ c ∈ b, n ∈ c.touched → c.assigns n = true) := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq => ?_⟩
  obtain ⟨tables, hs, -⟩ := hp hq
  refine ⟨tables, hs, fun path before texts ht first rest commands s e hj => ?_⟩
  subst e
  have none : before.ended = [] := by cases ht <;> rfl
  obtain ⟨a, b, s1, e, h4, h5⟩ := hj.parted
  refine ⟨a, b, s1, e, h4, by simpa using h5, fun m hm hk => ?_⟩
  have hg := h4.gone hk (fun h => absurd (none ▸ h) List.not_mem_nil) hm
  exact ⟨hg.2, h5.avoids hk hg⟩

/-- **What Flowtract knows of the columns of a table is what the statements make.**

題名: 渡された変換のどのスクリプトでも、最後の文の後に見えるテーブルの列の名前は、読んだ文がそのテーブルに作る列の名前であり、順序も同じである

ツールの更新の文は、列を名前で指す。その名前は、読み取りが文と並べて覚えておくもの（`Scope.columnNames`）から来る。文がすること（`Command.columns`）と食い違えば、別の列を指しうる。CREATE TABLE、
LIKE、COPY、CLONE、ALTER TABLE、DROP、行を変える文、ROLLBACK、条件の付いた文、ジョブの終わりの、どれを通っても、食い違わない。最初の文の前からあるテーブルの列は、`before` のものである。

述べていないこと: 期限で消える行、写し、キーの確認の文が加わった後の並びと、そこから作るノードの列の名前（`script_names_columns` が述べる）。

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
  exact ⟨tables, hs, fun path before texts _ commands s hj m hm hk => hj.columns hk hm⟩

end Flowtract.Translate
