import Flowtract.GoogleSql.Tree.Script.Columns
import Flowtract.Translate.Copied

/-!
# Flowtract.Translate.ColumnsRead — the columns that are known of a table are those that the statements of the script make

`Tree.item_columns` says it of one statement. Here it is carried through the jobs of a script, and `step_scope_columns` says it of every script of a delivered translation. With it, the names by which the
update statements of the tools address the columns of the table of the node are not a second record beside the statements: they are what the statements do.
-/

namespace Flowtract.Translate

open GoogleSql.Tree (Scope Command NoSaved columnsAfter columnsAfter_append named_alike)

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

/-! ## Before a statement in the middle of a script -/

theorem ItemIn.columns {t : Desk} {j k : Nat} {s : Scope} {its z} (hz : ItemIn t j k s its z) {n : String} (hk : NoSaved n) : ∀ {cs s'}, Items t j k s its cs s' → n ∉ s.ended →
    ∃ a b, cs = a ++ (z.does.1 ++ b) ∧ z.before.columnNames n = columnsAfter n (s.columnNames n) a := by
  induction hz with
  | here h1 h2 h3 =>
    intro _ _ h _
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact ⟨[], _, rfl, rfl⟩
  | later h1 h2 h3 _ ih =>
    intro _ _ h hn
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      have h5 := Desk.reads_ok h3
      obtain ⟨a, b, rfl, e⟩ := ih a4 (GoogleSql.Tree.item_ended h5 hn)
      exact ⟨_ ++ a, b, (List.append_assoc ..).symm, by rw [e, GoogleSql.Tree.item_columns h5 hn hk, columnsAfter_append]⟩

theorem JobIn.columns {t : Desk} {j : Nat} {s : Scope} {texts z} (hz : JobIn t j s texts z) {n : String} (hk : NoSaved n) (hp : (GoogleSql.Analyzer.nameParts? n).isSome = true) :
    ∀ {cs s'}, Jobs t j s texts cs s' → n ∉ s.ended → ∃ a b, cs = a ++ (z.does.1 ++ b) ∧ z.before.columnNames n = columnsAfter n (s.columnNames n) a := by
  induction hz with
  | here h1 h2 h3 hz =>
    intro _ _ h hn
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      obtain ⟨a, b, rfl, e⟩ := hz.columns hk a4 hn
      exact ⟨a, b ++ _, by simp only [List.append_assoc]; rfl, e⟩
  | later h1 h2 h3 h4 _ ih =>
    intro _ _ h hn
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      cases h4.unique a4
      obtain ⟨h5, h6⟩ := a4.columns hk hn
      obtain ⟨h7, h8⟩ := GoogleSql.Tree.nextJob_kept hp h6
      obtain ⟨a, b, rfl, e⟩ := ih a5 h8
      exact ⟨_ ++ a, b, (List.append_assoc ..).symm, by rw [e, h7, h5, columnsAfter_append]⟩

/-- 意味: `namedAt` が、文の並び `a ++ c :: b` の、`t` を作る文 `c` について言うこと。 -/
theorem namedAt_here {n t : String} {names : List String} {c : Command} {b : List Command} (hc : c.makes?.any (·.1 == t) = true) : ∀ {a : List Command} {now : Option (List String)}, namedAt n t names now (a ++ c :: b) = true →
    ∃ l, columnsAfter n now a = some l ∧ ∀ x, x ∈ l ↔ x ∈ names
  | [], now, h => by
    simp only [List.nil_append, namedAt, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    cases now with
    | none => simp at h
    | some l =>
      have h2 := h.1.2
      simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h2
      exact ⟨l, rfl, fun x => ⟨h2.1 x, h2.2 x⟩⟩
  | d :: a, now, h => by
    simp only [List.cons_append, namedAt, Bool.and_eq_true] at h
    exact namedAt_here (a := a) hc h.2

/-- 題名: ツールが列を比べる更新のスクリプトでは、途中のテーブルを作る文の前で、対象のテーブルが在り、その列の名前は、途中のテーブルの列の名前と、大文字と小文字も含めて同じである。順序は比べない

作者の前の文が、対象に列を足すか、消すか、名前を変えるか、対象を消して作り直しても、この文の前で名前が戻っていなければ、変換は渡されない。条件によって列が変わるときも、渡されない。

変数:
* `w` — 更新のスクリプト
* `desk` — 読み取りの材料
* `ns`、`s` — 直した文の並びと、最後の文の後に見えるもの
* `own` — 作成の後の対象のテーブル
* `t`、`types` — 途中のテーブルの名前と、型も比べるかどうか
* `z` — スクリプトの中の文。`pre` は、その文のすることのうち、途中のテーブルを作るより前のもので、対象の列に触れない
* `cols` — 途中のテーブルの列 -/
theorem Script.Ends.compared {w : Script} {desk : String → Desk} {ns s own t types} (h : w.Ends desk ns s) (ho : w.own = some own) (hs : w.staged = some (t, types))
    (hk : NoSaved w.before.target) (hp : (GoogleSql.Analyzer.nameParts? w.before.target).isSome = true) (hn : w.before.target ∉ w.before.ended)
    {z} (hz : JobIn (desk w.path) 0 w.before w.texts z) {pre post : List Command} {c : Command} (hd : z.does.1 = pre ++ c :: post) (hi : ∀ now, columnsAfter w.before.target now pre = now)
    {cols} (hc : c.makes? = some (t, cols)) : ∃ l, z.before.columnNames w.before.target = some l ∧ ∀ x, x ∈ l ↔ x ∈ cols.map (·.1) := by
  obtain ⟨cs, ms, hj, -, -, hkc, -⟩ := h
  simp only [Script.keepsColumns, ho, hs, Bool.and_eq_true, List.all_eq_true] at hkc
  obtain ⟨⟨-, h2⟩, h3⟩ := hkc
  obtain ⟨a, b, rfl, e⟩ := hz.columns hk hp hj hn
  rw [hd] at h2 h3
  have hsame : GoogleSql.Tree.sameColumns types own.cols cols = true := by
    have := h2 c (by simp)
    rw [hc] at this
    simpa using this
  have h4 : namedAt w.before.target t (own.cols.map (·.1)) (w.before.columnNames w.before.target) ((a ++ pre) ++ c :: (post ++ b)) = true := by
    simpa [List.append_assoc] using h3
  obtain ⟨l, h5, h6⟩ := namedAt_here (by rw [hc]; simp) h4
  rw [columnsAfter_append, hi] at h5
  exact ⟨l, e.trans h5, fun x => (h6 x).trans (named_alike hsame x)⟩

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
  refine ⟨tables, hs, fun path before texts ht commands s hj m hm hk => hj.columns hk hm ?_⟩
  have : before.ended = [] := by cases ht <;> rfl
  rw [this]; exact List.not_mem_nil

end Flowtract.Translate
