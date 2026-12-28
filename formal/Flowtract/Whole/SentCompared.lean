import Flowtract.Whole.SentJobs
import Flowtract.Whole.Reordered

/-!
# Flowtract.Whole.SentCompared — an update that compares the columns first

With `onSchemaChange` other than IGNORE Dataform compares the columns of the table with those of the new rows at every run (`Cli.comparing`). Flowtract writes the update without the comparison and without the empty table made for it.

**What is proved.** If the table and the new rows have columns of the same names, no setting stops the script and none changes the columns (`decided_quiet`); the script then makes and drops the empty table and runs exactly the statements Flowtract writes, but for the listed
spellings, the name of the staging table and the order of the columns (`compared_agrees`, `compared_jobs`).

**Where the rest stands.** That the names are the same is what the product checks (`Script.keepsColumns`, by `sameColumns`; `named_alike`) for the table the creation makes, and the stated premise on the existing table carries it to the warehouse. The extra table changes nothing for
later statements that do not name it: `beside_name`. Another name for the staging table: `staging_name`. Another order of the columns: `insert_order`, `merge_order`.

**Outside**: that `INFORMATION_SCHEMA.COLUMNS` lists the columns of a table, and that `EXECUTE IMMEDIATE` runs the text it computes. The names and conditions stand in that text in quotation marks: without a carriage return they come out as they were
(`dynamicText_value`); with one, the line end becomes a line feed, which is a trusted difference.
-/

namespace Flowtract.Whole.Cli

open Adapter (Json RawNode DataformUpdate Destination scriptText)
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

/-- 意味: 列の比べ方 `sameColumns` を通った 2 つの並びは、同じ名前の列を持つ。 -/
theorem named_alike {types : Bool} {a b : List (String × GoogleSql.Tree.Ty)} (h : sameColumns types a b = true) (c : String) : c ∈ a.map (·.1) ↔ c ∈ b.map (·.1) := by
  unfold sameColumns at h
  rw [Bool.and_eq_true] at h
  have one : ∀ {a b : List (String × GoogleSql.Tree.Ty)}, GoogleSql.Tree.columnsWithin types a b = true → c ∈ a.map (·.1) → c ∈ b.map (·.1) := by
    intro a b h hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨d, hd, e, -⟩ := columnsWithin_iff.1 h x hx
    exact List.mem_map.2 ⟨d, hd, e.symm⟩
  exact ⟨one h.1, one h.2⟩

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

/-- 題名: 列を先に比べる更新でも、変換の元になるジョブは、作者の前後の文の間に、比べた後に行う文（`compared_agrees`）を置いたものである

変数:
* `t` — `tables` の、増分テーブルの要素
* `columns` — 文の挙げる列
* `d` — 読み取った更新の宣言
* `q` — 更新のクエリ -/
theorem compared_jobs {t : Json} (hk : kindOf t = .incremental) (columns : List String) {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d) {q : String} (hq : t.getStr? "incrementalQuery" = some q) :
    (tableNode t).jobs ((tableNode t).destination columns) .incremental =
      some [scriptText (sent (texts t "incrementalPreOps") ++ d.statements ((tableNode t).destination columns) q ++ sent (texts t "incrementalPostOps"))] :=
  update_written hk columns hd hq

end Flowtract.Whole.Cli
