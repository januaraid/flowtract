import Flowtract.Whole.SentJobs
import Flowtract.Whole.Reordered

/-!
# Flowtract.Whole.SentCompared — an update that compares the columns first

With `onSchemaChange` other than IGNORE Dataform compares the columns of the table with those of the new rows at every run (`Cli.comparing`). Flowtract writes the update without the comparison and without the empty table made for it.

**What is proved.** If the table and the new rows have columns of the same names, no setting stops the script and none changes the columns (`decided_quiet`); the script then makes and drops the empty table and runs exactly the statements Flowtract writes, but for the listed
spellings, the name of the staging table and the order of the columns (`compared_agrees`, `compared_jobs`).

**Where the rest stands.** That the names are the same is what the product checks, at the place where the tool looks: before the staging table is made, behind the statements of the author that stand before the update (`Script.keepsColumns`, `Translate.namedAt`). `Translate.Script.Ends.compared` proves it of
a script for which `Script.Ends` holds, as it does for the update script of every node of a delivered translation (`Translate.step_update_start`). It is used by no other theorem. Its hypotheses: the target is a table with a name of several parts and no saved copy (`nameParts?`, `NoSaved`), and what the job does before it makes
the staging table leaves the columns of the target as they are (`hi`). A script in which a condition decides about the columns, or in which the table is not there at this place, is refused. The premise on the existing table carries it to the warehouse. The lists of the columns come in no stated order: `compared_sets`. The extra table changes nothing for
later statements that do not name it: `beside_name`. Another name for the staging table: `staging_name`. Another order of the columns: `insert_order`, `merge_order`.

**Outside**: that `INFORMATION_SCHEMA.COLUMNS` lists the columns of a table, and that `EXECUTE IMMEDIATE` runs the text it computes. The names and conditions stand in that text in quotation marks: without a carriage return they come out as they were
(`dynamicText_value`); with one, the line end becomes a line feed, which is a trusted difference.
-/

namespace Flowtract.Whole.Cli

open Adapter (Json RawNode DataformUpdate Destination scriptText blankText)
open Adapter.Dataform (tableNode kindOf sent)
open GoogleSql.Tree (sameColumns columnsWithin_iff)

/-! ## Texts inside a computed text -/

/-- 意味: 引用符の中に書くために、`\` と `"` の前に `\` を置いたもの（`escapeSqlString`、ES 616-622）。 -/
def dynamicText (cs : List Char) : List Char := cs.flatMap fun c => if c = '\\' ∨ c = '"' then ['\\', c] else [c]

theorem dynamicText_read : ∀ cs : List Char, GoogleSql.Lex.unescaped false (dynamicText cs) = some cs
  | [] => rfl
  | c :: cs => by
    have ih := dynamicText_read cs
    have e : dynamicText (c :: cs) = (if c = '\\' ∨ c = '"' then ['\\', c] else [c]) ++ dynamicText cs := rfl
    rw [e]
    by_cases h1 : c = '\\'
    · subst h1
      show GoogleSql.Lex.unescaped false ('\\' :: '\\' :: dynamicText cs) = _
      simp [GoogleSql.Lex.unescaped, GoogleSql.Lex.plainEscape?, List.lookup, ih]
    · by_cases h2 : c = '"'
      · subst h2
        show GoogleSql.Lex.unescaped false ('\\' :: '"' :: dynamicText cs) = _
        simp [GoogleSql.Lex.unescaped, GoogleSql.Lex.plainEscape?, List.lookup, ih]
      · rw [ite_eq_right (by simp [h1, h2])]
        show GoogleSql.Lex.unescaped false (c :: dynamicText cs) = _
        rw [GoogleSql.Lex.unescaped]
        · rw [ih]; rfl
        all_goals simp [h1]

theorem dynamicText_newlines : ∀ {cs : List Char}, '\r' ∉ cs → GoogleSql.Lex.newlines (dynamicText cs) = dynamicText cs
  | [], _ => rfl
  | c :: cs, h => by
    have ih := dynamicText_newlines (List.not_mem_of_not_mem_cons h)
    have hc : c ≠ '\r' := fun e => h (e ▸ .head _)
    have e : dynamicText (c :: cs) = (if c = '\\' ∨ c = '"' then ['\\', c] else [c]) ++ dynamicText cs := rfl
    rw [e]
    by_cases h1 : c = '\\' ∨ c = '"'
    · rw [ite_eq_left h1]
      show GoogleSql.Lex.newlines ('\\' :: c :: dynamicText cs) = '\\' :: c :: dynamicText cs
      rw [GoogleSql.Lex.newlines, ih]
    · rw [ite_eq_right h1]
      show GoogleSql.Lex.newlines (c :: dynamicText cs) = c :: dynamicText cs
      rw [GoogleSql.Lex.newlines]
      · rw [ih]
      all_goals simp_all

/-- 題名: ツールが引用符の中に入れた、対象の名前と作者の条件は、復帰文字が無ければ、計算した文の中に、1 文字も違わずに現れる

変数:
* `cs` — 対象の名前か、作者の条件 -/
theorem dynamicText_value {cs : List Char} (h : '\r' ∉ cs) : GoogleSql.Lex.unescaped false (GoogleSql.Lex.newlines (dynamicText cs)) = some cs := by
  rw [dynamicText_newlines h, dynamicText_read]

/-! ## The columns -/

/-- 題名: 対象のテーブルと新しい行の列の名前が同じなら、どの設定でも、更新は止まらず、列も変えない

変数:
* `policy` — `onSchemaChange` の値
* `name` — テーブルの、引用符で囲んだ名前
* `k` — スクリプトが見つけるもの -/
theorem decided_quiet {policy : String} (hp : policy ∈ ["FAIL", "EXTEND", "SYNCHRONIZE"]) (name : String) {k : Look} (h : ∀ c, c ∈ k.there ↔ c ∈ k.new.map (·.1)) : decided policy name k = [some []] := by
  have h1 : k.added = [] := List.filter_eq_nil_iff.2 fun c hc => by simpa using (h c.1).2 (List.mem_map.2 ⟨c, hc, rfl⟩)
  have h2 : k.removed = [] := List.filter_eq_nil_iff.2 fun c hc => by
    have := (h c).1 hc
    simpa using this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> simp [decided, h1, h2, adding, removing]

/-- 題名: 列の名前が同じなら、列を先に比べる更新は、空のテーブルを作って消した後に、Flowtract の書く更新の文を、作者の書いたものを 1 文字も違わずに行う

変数:
* `version` — 文書の版
* `t` — `tables` の、増分テーブルの要素
* `v` — 版の 3 つの数
* `name` — 対象の、文の中での名前
* `probe`、`staging` — 空のテーブルと、途中のテーブルの、引用符で囲んだ名前
* `k` — スクリプトが見つけるもの。代入の列は、挙げる列と同じ順
* `d` — 読み取った更新の宣言
* `q` — 更新のクエリ -/
theorem compared_agrees {version : String} {t : Json} {v} {name : String} (h : Taken version t v name) (hs : text t "onSchemaChange" ∈ ["FAIL", "EXTEND", "SYNCHRONIZE"]) {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d)
    {q : String} (hq : t.getStr? "incrementalQuery" = some q) (h0 : q ≠ "") (probe staging : String) {k : Look} (hk : ∀ c, c ∈ k.there ↔ c ∈ k.new.map (·.1)) (ho : k.sets = k.listed) :
    ∃ main, comparing t name probe staging k = some [(probing t probe ++ main, false)] ∧ RespeltAll (updateAuthors t name staging k.listed true) main (d.statements ⟨name, staging, k.listed, none⟩ q) := by
  obtain ⟨e1, e2, e3⟩ := reads_declared h hd hq h0
  have hc : d.compared = true := by
    rw [e2]
    unfold text at hs
    cases e : t.getStr? "onSchemaChange" with
    | none => rw [e] at hs; exact absurd hs (by decide)
    | some x => rw [e] at hs; simp only [Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> decide
  have hsep : Separates ", " := .inr (by decide +kernel)
  unfold comparing fromStaging DataformUpdate.statements updateAuthors
  rw [ite_eq_left hs, decided_quiet hs name hk, ho]
  rcases e3 with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, ⟨g3, g4, g5⟩ | ⟨g3, g4⟩⟩
  · refine ⟨_, by rw [ite_eq_left g1, ite_eq_right g2]; rfl, ?_⟩
    rw [g3, e1, g4]
    simp only [g1, or_true, ite_true]
    exact staged_respelt _ _ (.cons (replacing_respelt hsep t name _ k.listed) .nil)
  · refine ⟨_, by rw [ite_eq_right g1, ite_eq_left g2, ite_eq_right g3]; rfl, ?_⟩
    rw [g4, hc, e1, g5]
    simp only [g1, g3, or_false, ite_true, ite_false]
    exact staged_respelt _ _ (.cons (merging_respelt hsep t name k.listed (.given staging)) .nil)
  · refine ⟨_, by rw [ite_eq_right g1, ite_eq_left g2, ite_eq_left g3]; rfl, ?_⟩
    rw [g4, hc, e1]
    simp only [g1, g3, or_false, ite_true, ite_false]
    exact staged_respelt _ _ (.cons (inserting_respelt hsep name k.listed (.given staging)) .nil)

/-- 題名: 代入の列が、挙げる列と違う順に並んでも、列を先に比べる更新が行う文は、同じ順のときのものと、MERGE の代入の並びのほかは、1 文字も違わない

MERGE の代入の並びの違いは、読み取る文を変えない（`GoogleSql.Tree.merge_order`）。

変数:
* `t` — `tables` の、増分テーブルの要素
* `name` — テーブルの、引用符で囲んだ名前
* `probe`、`staging` — 空のテーブルと、途中のテーブルの、引用符で囲んだ名前
* `k` — スクリプトが見つけるもの
* `main` — 同じ順のときに、空のテーブルを消した後に行う文 -/
theorem compared_sets {t : Json} {name probe staging : String} {k : Look} (hk : ∀ c, c ∈ k.there ↔ c ∈ k.new.map (·.1)) (hl : k.Listed) {main : List String} (h : comparing t name probe staging { k with sets := k.listed } = some [(probing t probe ++ main, false)]) :
    k.sets.Perm k.listed ∧ ∃ main', comparing t name probe staging k = some [(probing t probe ++ main', false)] ∧
      (main' = main ∨ ∃ a b, main = a ++ merging t name k.listed staging ", " :: b ∧ main' = a ++ merging t name k.listed staging ", " k.sets :: b) := by
  refine ⟨hl.2.trans hl.1.symm, ?_⟩
  unfold comparing at h ⊢
  split at h
  · rename_i hs
    rw [ite_eq_left hs]
    rw [decided_quiet hs name (k := { k with sets := k.listed }) hk] at h
    rw [decided_quiet hs name hk]
    unfold fromStaging at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i g1
      rw [ite_eq_left g1]
      split at h
      · cases h
      · rename_i g2
        rw [ite_eq_right g2]
        exact ⟨main, h, .inl rfl⟩
    · rename_i g1
      rw [ite_eq_right g1]
      split at h
      · rename_i g2
        rw [ite_eq_left g2]
        by_cases g3 : texts t "uniqueKey" = []
        · simp only [ite_eq_left g3] at h ⊢
          exact ⟨main, h, .inl rfl⟩
        · simp only [ite_eq_right g3, Option.map_some, List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true, List.append_cancel_left_eq, List.nil_append] at h ⊢
          subst h
          exact ⟨_, rfl, .inr ⟨[_], [_], rfl, rfl⟩⟩
      · cases h
  · cases h

/-- 題名: 列を先に比べる更新のジョブは、作者の前の文、空のテーブルを作って消す文、Flowtract の書く更新の文、作者の後の文の順である。Flowtract のジョブは、空のテーブルの 2 つの文のほかは、同じ順に同じものを置く

変数:
* `version`、`v` — 文書の版と、その 3 つの数
* `t` — `tables` の、増分テーブルの要素
* `name` — テーブルの、引用符で囲んだ名前
* `probe`、`staging` — 空のテーブルと、途中のテーブルの、引用符で囲んだ名前
* `k` — スクリプトが見つけるもの。代入の列は、挙げる列と同じ順（違う順は `compared_sets`）
* `d` — 読み取った更新の宣言
* `q` — 更新のクエリ -/
theorem compared_jobs {version : String} {t : Json} {v} {name : String} (h : Taken version t v name) (hk : kindOf t = .incremental) (hs : text t "onSchemaChange" ∈ ["FAIL", "EXTEND", "SYNCHRONIZE"]) {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d)
    {q : String} (hq : t.getStr? "incrementalQuery" = some q) (h0 : q ≠ "") (probe staging : String) {k : Look} (hn : ∀ c, c ∈ k.there ↔ c ∈ k.new.map (·.1)) (ho : k.sets = k.listed) :
    (tableNode t).jobs ((tableNode t).destination k.listed) .incremental =
        some [scriptText (sent (texts t "incrementalPreOps") ++ d.statements ((tableNode t).destination k.listed) q ++ sent (texts t "incrementalPostOps"))] ∧
      ∃ main, (comparing t name probe staging k).map (·.map (aroundCompared (texts t "incrementalPreOps") (texts t "incrementalPostOps"))) =
          some [sent (texts t "incrementalPreOps") ++ (probing t probe ++ main) ++ sent (texts t "incrementalPostOps")] ∧
        RespeltAll (updateAuthors t name staging k.listed true) main (d.statements ⟨name, staging, k.listed, none⟩ q) := by
  refine ⟨update_written hk k.listed hd hq, ?_⟩
  obtain ⟨main, h1, h2⟩ := compared_agrees h hs hd hq h0 probe staging hn ho
  refine ⟨main, ?_, h2⟩
  have e1 := (blank_alike h.values).2 "incrementalPreOps" (by decide)
  have e2 := (blank_alike h.values).2 "incrementalPostOps" (by decide)
  have key : ∀ {l : List String}, (∀ s ∈ l, empty s = blankText s) → l.filter (!empty ·) = sent l := fun h => List.filter_congr fun s hs => by rw [h s hs]
  rw [h1]
  simp only [Option.map_some, List.map_cons, List.map_nil, aroundCompared, Bool.false_eq_true, ite_false, key e1, key e2]

end Flowtract.Whole.Cli
