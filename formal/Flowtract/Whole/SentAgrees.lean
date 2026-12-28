import Flowtract.Whole.SentDataform
import Flowtract.Adapter.Settled
import Flowtract.Adapter.Sent

/-!
# Flowtract.Whole.SentAgrees — what Flowtract writes for a Dataform table is what the tool sends

`Whole.SentDataform` says what the tool sends, without a function by which Flowtract writes. Here the statements Flowtract writes are compared with it. Both texts are cut into the same parts (`Respelt`): **every text of the author stands in both, character by
character**, and only words of the tool's own differ, each pair of them listed in `spellings`. Letter case, a sign with or without a blank, or a blank inside a quotation of the author are therefore never passed over.

**Not claimed**: that BigQuery takes the two spellings of a pair to mean the same (`TrustBoundary.lean` lists the pairs). It is a fact about the pairs of `spellings` alone, where every text of the author beside them is closed, that is, ends outside a quotation, a
comment and a bracket: Flowtract refuses the written values that are open (`placedProblems`); an open query is left to the analyzer, which does not read it. The pairs: letter case of a keyword, blanks beside a bracket, a comma or an equals sign, a line break in place of two, and one comment.

The results are `creation_agrees` and `update_agrees`, for one entry of `tables`. What stays different is named there or in `docs/sent-dataform.md`: the drop of an object of another kind, the block around a missing dataset, the name of the staging table, and, for
a view, the kind word and the options. The joining of the statements into one script, and updates that compare the columns, are not compared.
-/

namespace Flowtract.Whole.Cli

open Adapter (Json DataformUpdate backquoted blankText)
open GoogleSql.Lex (blanks isBlank isNameChar)

/-! ## Texts that differ in the tool's own words only -/

/-- 意味: 2 つの文字列を同じように分けた部分の 1 つ。`own` はツール自身の言葉で、ツールの書き方と Flowtract の書き方。`given` は、作者の書いたものなど、両方に同じ文字列で入るもの。 -/
inductive Part where
  | own (tool here : String)
  | given (s : String)

def Part.sent : Part → String
  | .own a _ | .given a => a
def Part.here : Part → String
  | .own _ b | .given b => b
def Part.author : Part → List String
  | .own .. => []
  | .given s => [s]

/-- 意味: ツール自身の言葉のうち、書き方の違うものの一覧。1 つ目はツール、2 つ目は Flowtract。 -/
def spellings : List (String × String) :=
  [("OPTIONS(", "options ("), (")as ", ") as "), ("=", " = "), (",", ", "),
    ("\t\ninsert into ", "insert into "), ("\nmerge ", "merge "),
    ("\n\n", "\n"), (" \n\n", "\n"), (" \n ", "\n "),
    ("\n   ", "\n "), ("\n  \n", "\n"), (" \n   ", "\n "), (" \n  \n", "\n"),
    (", ", ","), ("-- Cleanup staging table\nDROP TABLE IF EXISTS ", "DROP TABLE IF EXISTS ")]

/-- 意味: ツール自身の言葉が、同じ文字列か、`spellings` の組であること。 -/
def Part.Fits : Part → Prop
  | .own a b => a = b ∨ (a, b) ∈ spellings
  | .given _ => True

def said (f : Part → String) : List Part → String
  | [] => ""
  | p :: ps => f p ++ said f ps

theorem said_append (f : Part → String) (ps qs : List Part) : said f (ps ++ qs) = said f ps ++ said f qs := by
  induction ps with
  | nil => simp [said]
  | cons p ps ih => simp [said, ih, String.append_assoc]

/-- **The same text but for the tool's own words.**

意味: ツールの送る文字列 `a` と、Flowtract の書く文字列 `b` が、同じ部分に分けられ、`authors` の文字列が、この順に、1 文字も違わずに両方に入り、ほかの部分は、同じか、`spellings` の組であること。 -/
def Respelt (authors : List String) (a b : String) : Prop :=
  ∃ ps : List Part, (∀ p ∈ ps, p.Fits) ∧ ps.flatMap Part.author = authors ∧ said Part.sent ps = a ∧ said Part.here ps = b

/-- 意味: 文の並びが、1 つずつ `Respelt` であること。 -/
inductive RespeltAll : List (List String) → List String → List String → Prop
  | nil : RespeltAll [] [] []
  | cons {l ls a as b bs} : Respelt l a b → RespeltAll ls as bs → RespeltAll (l :: ls) (a :: as) (b :: bs)

theorem Respelt.same (s : String) : Respelt [] s s := ⟨[.own s s], by simp [Part.Fits], rfl, by simp [said, Part.sent], by simp [said, Part.here]⟩
theorem Respelt.given (s : String) : Respelt [s] s s := ⟨[.given s], by simp [Part.Fits], rfl, by simp [said, Part.sent], by simp [said, Part.here]⟩
theorem Respelt.own {a b : String} (h : (a, b) ∈ spellings) : Respelt [] a b := ⟨[.own a b], by simpa [Part.Fits] using .inr h, rfl, by simp [said, Part.sent], by simp [said, Part.here]⟩

theorem Respelt.append {l l' : List String} {a a' b b' : String} : Respelt l a b → Respelt l' a' b' → Respelt (l ++ l') (a ++ a') (b ++ b') := by
  rintro ⟨ps, h1, h2, h3, h4⟩ ⟨qs, g1, g2, g3, g4⟩
  refine ⟨ps ++ qs, fun p hp => (List.mem_append.1 hp).elim (h1 p) (g1 p), by rw [List.flatMap_append, h2, g2], ?_, ?_⟩
  · rw [said_append, h3, g3]
  · rw [said_append, h4, g4]

theorem Respelt.of {l l' : List String} {a a' b b' : String} (h : Respelt l a b) (hl : l = l') (ha : a = a') (hb : b = b') : Respelt l' a' b' := hl ▸ ha ▸ hb ▸ h

/-- 意味: 列を隔てる文字列が、Flowtract の書く `,` か、列を先に比べる更新の `, ` であること。 -/
def Separates (sep : String) : Prop := sep = "," ∨ (sep, ",") ∈ spellings

theorem Respelt.between {sep : String} (hs : Separates sep) : Respelt [] sep "," := hs.elim (fun h => h ▸ .same _) .own

/-- 意味: 列ごとに同じ形で書いたものを、`sep` で続けたものと、`,` で続けたもの。 -/
theorem Respelt.each {sep : String} (hs : Separates sep) {g : String → List String} {f f' : String → String} (h : ∀ c, Respelt (g c) (f c) (f' c)) : ∀ cs : List String, Respelt (cs.flatMap g) (sep.intercalate (cs.map f)) (",".intercalate (cs.map f'))
  | [] => .same ""
  | [c] => (h c).of (by simp) (by simp) (by simp)
  | c :: d :: cs => ((h c).append ((Respelt.between hs).append (Respelt.each hs h (d :: cs)))).of (by simp) (by simp [String.append_assoc]) (by simp [String.append_assoc])

theorem listed_respelt {sep : String} (hs : Separates sep) (cs : List String) : Respelt cs (listed cs sep) (",".intercalate (cs.map backquoted)) :=
  (Respelt.each hs (g := fun c => [c]) (fun c => ((Respelt.same "`").append ((Respelt.given c).append (.same "`"))).of rfl rfl rfl) cs).of (List.flatMap_singleton' cs) (by simp only [listed, String.append_assoc]) (by rw [show backquoted = fun c => "`" ++ (c ++ "`") from funext fun c => String.append_assoc ..])

/-- 意味: 列ごとの代入に入る列の名前。列ごとに 2 度。 -/
def twice (cs : List String) : List String := cs.flatMap fun c => [c, c]

theorem assigned_respelt {sep : String} (hs : Separates sep) (cs : List String) : Respelt (twice cs) (assigned cs sep) (",".intercalate (cs.map fun c => backquoted c ++ " = DATAFORM_SOURCE." ++ backquoted c)) := by
  have e : ("` = DATAFORM_SOURCE.`" : String) = "`" ++ " = DATAFORM_SOURCE." ++ "`" := rfl
  exact (Respelt.each hs (g := fun c => [c, c]) (fun c => ((Respelt.same "`").append ((Respelt.given c).append ((Respelt.same "` = DATAFORM_SOURCE.`").append ((Respelt.given c).append (.same "`"))))).of rfl rfl rfl) cs).of rfl
    (by simp only [assigned, String.append_assoc]) (by simp only [backquoted, e, String.append_assoc])

/-! ## The update -/

/-- 意味: 更新先を絞るために作者の書いたもの。`updatePartitionFilter` と、`incrementalPredicates` を続けたもの。 -/
def conditions (t : Json) : List String :=
  (if text (bigquery t) "updatePartitionFilter" = "" then [] else [text (bigquery t) "updatePartitionFilter"]) ++ (if predicates t = "" then [] else [predicates t])

/-- 意味: キーを照らし合わせる条件。 -/
def keyed (t : Json) : String := " and ".intercalate ((texts t "uniqueKey").map fun k => "DATAFORM_DEST." ++ k ++ " = DATAFORM_SOURCE." ++ k)

theorem backquoted_eq : backquoted = fun c => "`" ++ c ++ "`" := rfl

theorem restriction_same {t : Json} {d : DataformUpdate} (hf : d.partitionFilter = Adapter.Dataform.nonempty (bigquery t) "updatePartitionFilter") (hp : d.predicates = texts (bigquery t) "incrementalPredicates")
    (hb : ∀ p ∈ texts (bigquery t) "incrementalPredicates", empty p = blankText p) :
    d.restriction = (if text (bigquery t) "updatePartitionFilter" = "" then "" else " and DATAFORM_DEST." ++ text (bigquery t) "updatePartitionFilter") ++ (if predicates t = "" then "" else "\n " ++ predicates t) := by
  have hk : d.predicates.filter (!blankText ·) = (texts (bigquery t) "incrementalPredicates").filter (!empty ·) := by
    rw [hp]; exact List.filter_congr fun p h => by rw [hb p h]
  unfold DataformUpdate.restriction
  simp only [hk]
  congr 1
  · rw [hf]
    unfold Adapter.Dataform.nonempty text
    cases (bigquery t).getStr? "updatePartitionFilter" with
    | none => simp
    | some s => by_cases h : s = "" <;> simp [h, Option.filter]
  · unfold predicates
    cases (texts (bigquery t) "incrementalPredicates").filter (!empty ·) with
    | nil => simp
    | cons x xs =>
      have h : "and " ++ " and ".intercalate ((x :: xs).map fun p => "(" ++ p ++ ")") ≠ "" := fun e => by have := congrArg String.toList e; simp at this
      dsimp only
      rw [ite_eq_right (by simp), ite_eq_right h, ← String.append_assoc]
      rfl

/-- 意味: Flowtract が、更新先を絞る条件を書いたもの（`DataformUpdate.restriction`）。 -/
def narrowed (t : Json) : String := (if text (bigquery t) "updatePartitionFilter" = "" then "" else " and DATAFORM_DEST." ++ text (bigquery t) "updatePartitionFilter") ++ (if predicates t = "" then "" else "\n " ++ predicates t)

/-- 意味: 更新先を絞る条件を、前後の改行と一緒に書いたもの。`gap` は、2 つの条件の間の改行。 -/
theorem narrowed_respelt (t : Json) {gap : String} (hg : gap = "\n" ∨ gap = "\n  ") : Respelt (conditions t) (" " ++ narrowing t ++ gap ++ spaced (predicates t) ++ "\n") (narrowed t ++ "\n") := by
  have w {x y z : String} (e : z = x ++ y) : x ++ y = z := e.symm
  unfold conditions narrowing spaced narrowed
  by_cases hf : text (bigquery t) "updatePartitionFilter" = "" <;> by_cases hc : predicates t = "" <;> simp only [hf, hc, ite_true, ite_false, String.append_empty, String.empty_append, List.nil_append, List.append_nil]
  · rcases hg with rfl | rfl <;> exact .own (by decide +kernel)
  · have h : Respelt [] (" " ++ gap ++ " ") "\n " := by rcases hg with rfl | rfl <;> exact .own (by decide +kernel)
    exact (h.append ((Respelt.given (predicates t)).append (.same "\n"))).of rfl (by simp only [String.append_assoc]) (by simp only [String.append_assoc])
  · have h : Respelt [] (gap ++ "\n") "\n" := by rcases hg with rfl | rfl <;> exact .own (by decide +kernel)
    have e : (" and DATAFORM_DEST." : String) = " " ++ "and DATAFORM_DEST." := rfl
    exact ((Respelt.same " and DATAFORM_DEST.").append ((Respelt.given _).append h)).of rfl (by simp only [e, String.append_assoc]) (by simp only [String.append_assoc])
  · have h : Respelt [] (gap ++ " ") "\n " := by rcases hg with rfl | rfl <;> first | exact .same _ | exact .own (by decide +kernel)
    have e : (" and DATAFORM_DEST." : String) = " " ++ "and DATAFORM_DEST." := rfl
    exact ((Respelt.same " and DATAFORM_DEST.").append ((Respelt.given _).append (h.append ((Respelt.given (predicates t)).append (.same "\n"))))).of rfl (by simp only [e, String.append_assoc]) (by simp only [String.append_assoc])

/-- 題名: キーで照らし合わせる更新の文は、作者の書いたものと列の名前を、ツールの送るものと 1 文字も違わずに持ち、ほかはツール自身の言葉の書き方だけが違う

変数:
* `sep` — ツールが列を隔てる文字列
* `t` — `tables` の要素
* `name` — テーブルの、引用符で囲んだ名前
* `columns` — 文の挙げる列
* `l`、`a`、`b` — 新しい行の書き方。中の作者の書いたものと、ツールの書き方と、Flowtract の書き方 -/
theorem merging_respelt {sep : String} (hs : Separates sep) (t : Json) (name : String) (columns : List String) {l : List String} {a b : String} (hq : Respelt l a b) :
    Respelt (name :: l ++ [keyed t] ++ conditions t ++ (twice columns ++ (columns ++ columns))) (merging t name columns a sep)
      ("merge " ++ name ++ " DATAFORM_DEST\nusing " ++ b ++ " DATAFORM_SOURCE\non " ++ keyed t ++ narrowed t ++ "\nwhen matched then\n  update set " ++
        ",".intercalate (columns.map fun c => backquoted c ++ " = DATAFORM_SOURCE." ++ backquoted c) ++
        "\nwhen not matched then\n  insert (" ++ ",".intercalate (columns.map backquoted) ++ ") values (" ++ ",".intercalate (columns.map backquoted) ++ ")") := by
  have e1 : ("\nwhen matched then\n  update set " : String) = "\n" ++ "when matched then\n  update set " := rfl
  refine ((Respelt.own (a := "\nmerge ") (b := "merge ") (by decide +kernel)).append ((Respelt.given name).append ((Respelt.same " DATAFORM_DEST\nusing ").append (hq.append ((Respelt.same " DATAFORM_SOURCE\non ").append ((Respelt.given (keyed t)).append
    ((narrowed_respelt t (.inl rfl)).append ((Respelt.same "when matched then\n  update set ").append ((assigned_respelt hs columns).append ((Respelt.same "\nwhen not matched then\n  insert (").append ((listed_respelt hs columns).append
      ((Respelt.same ") values (").append ((listed_respelt hs columns).append (.same ")")))))))))))))).of ?_ ?_ ?_
  · simp
  · have e2 : ("\nmerge " : String) = "\n" ++ "merge " := rfl
    simp only [merging, keyed, e2, String.append_assoc]
  · rw [e1]; simp only [String.append_assoc]

/-- 題名: 行を追加する更新の文は、ツールの送るものと、始まりの空白と、列の間の空白のほかは、同じ文字列である

変数:
* `sep` — ツールが列を隔てる文字列
* `name` — テーブルの、引用符で囲んだ名前
* `columns` — 文の挙げる列
* `l`、`a`、`b` — 新しい行の書き方。中の作者の書いたものと、ツールの書き方と、Flowtract の書き方 -/
theorem inserting_respelt {sep : String} (hs : Separates sep) (name : String) (columns : List String) {l : List String} {a b : String} (hq : Respelt l a b) :
    Respelt (name :: (columns ++ columns) ++ l) (inserting name columns a sep)
      ("insert into " ++ name ++ "\n(" ++ ",".intercalate (columns.map backquoted) ++ ")\nselect " ++ ",".intercalate (columns.map backquoted) ++ "\nfrom " ++ b) := by
  refine ((Respelt.own (a := "\t\ninsert into ") (b := "insert into ") (by decide +kernel)).append ((Respelt.given name).append ((Respelt.same "\n(").append ((listed_respelt hs columns).append ((Respelt.same ")\nselect ").append
    ((listed_respelt hs columns).append ((Respelt.same "\nfrom ").append hq))))))).of ?_ ?_ ?_
  · simp
  · simp only [inserting, String.append_assoc]
  · simp only [String.append_assoc]

/-- 意味: 途中の一時テーブルを作って消す文は、消す文の前の注釈のほか、同じ文字列であること。 -/
theorem staged_respelt (staging q : String) {ls : List (List String)} {body body' : List String} (h : RespeltAll ls body body') :
    RespeltAll ([staging, q] :: ls ++ [[staging]]) (staged staging q body) (["CREATE OR REPLACE TEMP TABLE " ++ staging ++ " AS (\n  " ++ q ++ "\n)"] ++ body' ++ ["DROP TABLE IF EXISTS " ++ staging]) := by
  refine .cons (((Respelt.same "CREATE OR REPLACE TEMP TABLE ").append ((Respelt.given staging).append ((Respelt.same " AS (\n  ").append ((Respelt.given q).append (.same "\n)"))))).of rfl (by simp only [String.append_assoc]) (by simp only [String.append_assoc])) ?_
  induction h with
  | nil => exact .cons (((Respelt.own (a := "-- Cleanup staging table\nDROP TABLE IF EXISTS ") (b := "DROP TABLE IF EXISTS ") (by decide +kernel)).append (.given staging)).of rfl rfl rfl) .nil
  | cons h _ ih => exact .cons h ih

/-- 意味: 分割を置き換えるブロックの形。`k1` から `k8` は、ツール自身の言葉。 -/
theorem replacing_shape {sep : String} (hs : Separates sep) (t : Json) (p name staging : String) (columns : List String) (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : String) :
    Respelt ([p, staging, p, name, staging, p] ++ conditions t ++ (columns ++ columns))
      (k1 ++ p ++ k2 ++ staging ++ k3 ++ p ++ k4 ++ name ++ k5 ++ staging ++ k6 ++ p ++ k7 ++ " " ++ narrowing t ++ "\n  " ++ spaced (predicates t) ++ "\n" ++ k8 ++ listed columns sep ++ k9 ++ listed columns sep ++ k10)
      (k1 ++ p ++ k2 ++ staging ++ k3 ++ p ++ k4 ++ name ++ k5 ++ staging ++ k6 ++ p ++ k7 ++ narrowed t ++ ("\n" ++ k8) ++ ",".intercalate (columns.map backquoted) ++ k9 ++ ",".intercalate (columns.map backquoted) ++ k10) := by
  refine ((Respelt.same k1).append ((Respelt.given p).append ((Respelt.same k2).append ((Respelt.given staging).append ((Respelt.same k3).append ((Respelt.given p).append ((Respelt.same k4).append ((Respelt.given name).append ((Respelt.same k5).append
    ((Respelt.given staging).append ((Respelt.same k6).append ((Respelt.given p).append ((Respelt.same k7).append ((narrowed_respelt t (.inr rfl)).append ((Respelt.same k8).append ((listed_respelt hs columns).append ((Respelt.same k9).append
      ((listed_respelt hs columns).append (.same k10))))))))))))))))))).of ?_ ?_ ?_
  · simp only [List.nil_append, List.cons_append, List.append_nil]
  · simp only [String.append_assoc]
  · simp only [String.append_assoc]

/-- 題名: 分割を置き換えるブロックは、作者の書いたものと列の名前を、ツールの送るものと 1 文字も違わずに持ち、ほかはツール自身の言葉の書き方だけが違う

変数:
* `sep` — ツールが列を隔てる文字列
* `t` — `tables` の要素
* `name` — テーブルの、引用符で囲んだ名前
* `staging` — 途中のテーブルの、引用符で囲んだ名前。ツールは、実行ごとに決める
* `columns` — 文の挙げる列 -/
theorem replacing_respelt {sep : String} (hs : Separates sep) (t : Json) (name staging : String) (columns : List String) :
    Respelt ([text (bigquery t) "partitionBy", staging, text (bigquery t) "partitionBy", name, staging, text (bigquery t) "partitionBy"] ++ conditions t ++ (columns ++ columns)) (replacing t name staging columns sep)
      ("BEGIN\n  DECLARE dataform_partitions_for_replacement DEFAULT (\n    ARRAY(\n      SELECT DISTINCT " ++ text (bigquery t) "partitionBy" ++ "\n      FROM " ++ staging ++ "\n      WHERE " ++ text (bigquery t) "partitionBy" ++
        " IS NOT NULL\n    )\n  );\n\n  MERGE " ++ name ++ " DATAFORM_DEST\n  USING " ++ staging ++ " DATAFORM_SOURCE\n  ON FALSE\n  WHEN NOT MATCHED BY SOURCE AND " ++ text (bigquery t) "partitionBy" ++
        " IN UNNEST(dataform_partitions_for_replacement)" ++ narrowed t ++ "\n  THEN\n    DELETE\n  WHEN NOT MATCHED BY TARGET THEN\n    INSERT (" ++ ",".intercalate (columns.map backquoted) ++ ") VALUES (" ++
        ",".intercalate (columns.map backquoted) ++ ");\nEND") :=
  replacing_shape hs t (text (bigquery t) "partitionBy") name staging columns "BEGIN\n  DECLARE dataform_partitions_for_replacement DEFAULT (\n    ARRAY(\n      SELECT DISTINCT " "\n      FROM " "\n      WHERE " " IS NOT NULL\n    )\n  );\n\n  MERGE "
    " DATAFORM_DEST\n  USING " " DATAFORM_SOURCE\n  ON FALSE\n  WHEN NOT MATCHED BY SOURCE AND " " IN UNNEST(dataform_partitions_for_replacement)" "  THEN\n    DELETE\n  WHEN NOT MATCHED BY TARGET THEN\n    INSERT (" ") VALUES (" ");\nEND"

/-! ## The statement that makes a table -/

theorem clauses_same {t : Json} (hk : Adapter.Dataform.kindOf t ≠ .view) (h : Adapter.Dataform.clauseProblems t = []) :
    Adapter.Dataform.clausesOf t ++ " " = " " ++ (if text (bigquery t) "partitionBy" = "" then "" else "partition by " ++ text (bigquery t) "partitionBy" ++ " ") ++
      (if texts (bigquery t) "clusterBy" = [] then "" else "cluster by " ++ ", ".intercalate (texts (bigquery t) "clusterBy") ++ " ") := by
  have eb : Adapter.Dataform.bigqueryOf t = bigquery t := rfl
  have et : Adapter.Dataform.textsOf (bigquery t) "clusterBy" = texts (bigquery t) "clusterBy" := rfl
  simp only [Adapter.Dataform.clauseProblems, Adapter.clusterProblems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, eb, et] at h
  obtain ⟨h1, ⟨h2, -⟩, -⟩ := h
  have hc : (texts (bigquery t) "clusterBy").filter (fun s => (Adapter.clauseColumns s).isSome) = texts (bigquery t) "clusterBy" := List.filter_eq_self.2 fun s hs => by
    have := h2 s hs
    cases e : Adapter.clauseColumns s <;> simp_all
  have h0 : Adapter.Dataform.partitionColumn "" = none := by decide +kernel
  unfold Adapter.Dataform.clausesOf Adapter.storedAs
  rw [ite_eq_right hk, eb, et, hc]
  apply String.toList_inj.1
  unfold text
  cases e : (bigquery t).getStr? "partitionBy" with
  | none => by_cases h3 : texts (bigquery t) "clusterBy" = [] <;> simp [h3]
  | some s =>
    by_cases h4 : s = ""
    · subst h4; by_cases h3 : texts (bigquery t) "clusterBy" = [] <;> simp [h3, h0, Option.filter]
    · have h5 := h1 s (by simp [e])
      have h6 : (Adapter.Dataform.partitionColumn s).isSome = true := by
        cases e6 : Adapter.Dataform.partitionColumn s <;> simp_all
      by_cases h3 : texts (bigquery t) "clusterBy" = [] <;> simp [h3, h4, h6, Option.filter]

/-- 意味: 0 でない整数を、数字だけで書いたもの。コンパイラは、分割の期限の日数を、こう書く。 -/
def daysText (d : String) : Bool := d.toList.all Char.isDigit && d.toList.any (· != '0')

/-- 題名: `OPTIONS` に書く設定は、ツールの書くものと、名前も値も順も同じである

変数:
* `t` — 断る理由の無い、`tables` の要素
* `hd` — 分割の期限の日数は、0 か、数字だけの整数であること。コンパイラは、この項目を整数で書く -/
theorem options_same {t : Json} (hn : Adapter.Dataform.nestedUnsupported t = []) (hd : ∀ d, (bigquery t).get? "partitionExpirationDays" = some (.num d) → d ≠ "0" → daysText d = true) :
    options t = (Adapter.Dataform.writtenOptions t).map (fun o => o.1 ++ "=" ++ o.2) := by
  have eb : Adapter.Dataform.bigqueryOf t = bigquery t := rfl
  have hp : Adapter.Dataform.partitioned t = !decide (text (bigquery t) "partitionBy" = "") := by
    unfold Adapter.Dataform.partitioned text
    rw [eb]
    cases (bigquery t).getStr? "partitionBy" with
    | none => rfl
    | some s => by_cases h : s = "" <;> simp [h]
  have hq : ∀ kv ∈ (((bigquery t).get? "additionalOptions").getD (.obj [])).fields, ∃ v, kv.2.str? = some v ∧ (Adapter.optionKinds.lookup kv.1).isSome = true ∧ Adapter.optionFits kv.1 v = true := by
    intro kv hkv
    simp only [Adapter.Dataform.nestedUnsupported, List.append_eq_nil_iff, eb] at hn
    obtain ⟨⟨-, h1⟩, h2⟩ := hn
    have h3 := List.filterMap_eq_nil_iff.1 h2 kv hkv
    have h4 : (Adapter.optionKinds.lookup kv.1).isSome = true := by
      cases e : (bigquery t).get? "additionalOptions" with
      | none => rw [e] at hkv; cases hkv
      | some o =>
        rw [e] at hkv
        have h5 : Adapter.classify (Adapter.Dataform.optionsOf t) ("bigquery." ++ "additionalOptions" ++ ".") o = [] := by
          unfold Adapter.classifyAt at h1
          rw [e] at h1
          cases o with
          | obj fs => exact (List.append_eq_nil_iff.1 h1).1
          | _ => cases hkv
        obtain ⟨f, hf, -⟩ := Adapter.classify_nil _ _ _ h5 kv.1 kv.2 hkv
        have hm := List.mem_of_find?_eq_some hf
        have hkey : f.key = kv.1 := by simpa using List.find?_some hf
        rw [← hkey]
        have key : ∀ f ∈ Adapter.Dataform.materializedOptionFields ++ Adapter.Dataform.viewOptionFields ++ Adapter.Dataform.optionFields true ++ Adapter.Dataform.optionFields false, (Adapter.optionKinds.lookup f.key).isSome = true := by decide +kernel
        refine key f ?_
        unfold Adapter.Dataform.optionsOf at hm
        simp only [List.mem_append]
        rcases Bool.eq_false_or_eq_true (Adapter.Dataform.isMaterializedView t) with e1 | e1
        · rw [ite_eq_left e1] at hm; exact .inl (.inl (.inl hm))
        · rw [ite_eq_right (by simp [e1])] at hm
          split at hm
          · exact .inl (.inl (.inr hm))
          · rw [ite_eq_right (by decide)] at hm
            split at hm
            · exact .inl (.inr hm)
            · exact .inr hm
    cases e : kv.2.str? with
    | none => rw [e] at h3; cases h3
    | some v =>
      refine ⟨v, rfl, h4, ?_⟩
      cases e2 : Adapter.optionFits kv.1 v with
      | true => rfl
      | false => rw [e] at h3; simp only [e2, Bool.false_eq_true, ite_false] at h3; split at h3 <;> cases h3
  have hw : (((bigquery t).get? "additionalOptions").getD (.obj [])).fields.filterMap (fun kv => match kv.2.str? with
      | some v => if (Adapter.optionKinds.lookup kv.1).isSome && Adapter.optionFits kv.1 v then some (kv.1, v) else none
      | none => none) = (((bigquery t).get? "additionalOptions").getD (.obj [])).fields.map fun kv => (kv.1, (kv.2.str?).getD "") := by
    have gen : ∀ l : List (String × Json), (∀ kv ∈ l, ∃ v, kv.2.str? = some v ∧ (Adapter.optionKinds.lookup kv.1).isSome = true ∧ Adapter.optionFits kv.1 v = true) →
        l.filterMap (fun kv => match kv.2.str? with
          | some v => if (Adapter.optionKinds.lookup kv.1).isSome && Adapter.optionFits kv.1 v then some (kv.1, v) else none
          | none => none) = l.map fun kv => (kv.1, (kv.2.str?).getD "") := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons kv l ih =>
        intro h
        obtain ⟨v, e, h1, h2⟩ := h kv (by simp)
        rw [List.filterMap_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
        simp [e, h1, h2]
    exact gen _ hq
  have hpos : ∀ {d : String}, daysText d = true → Adapter.positiveText d = true := by
    intro d h
    simp only [daysText, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨h1, x, hx, h2⟩ := h
    have hname : ∀ c ∈ d.toList, isNameChar c = true := fun c hc => by simp [isNameChar, Char.isAlphanum, h1 c hc]
    have hb : ∀ c ∈ d.toList, isBlank c = false := fun c hc => by
      have key : ∀ e ∈ blanks, isNameChar e = false := by decide +kernel
      cases e : isBlank c with
      | false => rfl
      | true => exact absurd (hname c hc) (by rw [key c (by simpa [isBlank] using e)]; decide)
    have hd1 : ∀ l : List Char, (∀ c ∈ l, isBlank c = false) → l.dropWhile isBlank = l := by
      intro l hl
      cases l with
      | nil => rfl
      | cons c r => rw [List.dropWhile_cons, hl c (by simp)]; rfl
    unfold Adapter.positiveText
    rw [hd1 _ hb, hd1 _ (fun c hc => hb c (List.mem_reverse.1 hc)), List.reverse_reverse]
    have h3 : d.toList.filter (· == '.') = [] := List.filter_eq_nil_iff.2 fun c hc e => by
      have := h1 c hc
      rw [beq_iff_eq.1 e] at this
      exact absurd this (by decide)
    simp only [h3, List.length_nil, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨⟨fun c hc => by simp [h1 c hc], by omega⟩, x, hx, h1 x hx, h2⟩
  · unfold options Adapter.Dataform.writtenOptions
    rw [eb]
    erw [hw]
    rw [hp]
    simp only [List.map_append, List.map_map]
    congr 1
    by_cases h0 : text (bigquery t) "partitionBy" = ""
    · simp [h0]
    · simp only [h0, decide_false, Bool.not_false, ite_true, ite_false, List.map_append]
      congr 1
      · cases e : (bigquery t).get? "partitionExpirationDays" with
        | none => rfl
        | some x => cases x with
          | num d =>
            by_cases h1 : d = "0"
            · subst h1; simp [show Adapter.positiveText "0" = false by decide +kernel]
            · simp [h1, hpos (hd d e h1)]
          | _ => rfl
      · unfold flag
        cases ((bigquery t).get? "requirePartitionFilter").bind Json.bool? with
        | none => rfl
        | some b => cases b <;> rfl

/-- 意味: ツールが、クエリの前に書く句（`OPTIONS` を除く）。 -/
def clauses (t : Json) : String :=
  (if text (bigquery t) "partitionBy" = "" then "" else "partition by " ++ text (bigquery t) "partitionBy" ++ " ") ++
    (if texts (bigquery t) "clusterBy" = [] then "" else "cluster by " ++ ", ".intercalate (texts (bigquery t) "clusterBy") ++ " ")

/-- 題名: 分割とクラスタ化の句は、ツールの書くものと、空白の位置のほかは同じ文字列である

変数:
* `t` — 書かれた値に断る理由の無い、`tables` の要素 -/
theorem clauses_written {t : Json} (h : Adapter.Dataform.valueProblems t = []) : Adapter.Dataform.clausesOf t ++ " " = " " ++ clauses t := by
  by_cases hk : Adapter.Dataform.kindOf t = .view
  · obtain ⟨h1, h2⟩ := (Adapter.Dataform.layout_fits h).1 hk
    have h3 : text (bigquery t) "partitionBy" = "" := by
      unfold text
      cases e : (bigquery t).getStr? "partitionBy" with
      | none => rfl
      | some s => exact h1 s e
    have h4 : texts (bigquery t) "clusterBy" = [] := h2
    unfold Adapter.Dataform.clausesOf clauses
    rw [ite_eq_left hk, ite_eq_left h3, ite_eq_left h4]; rfl
  · have h1 : Adapter.Dataform.clauseProblems t = [] := by
      simp only [Adapter.Dataform.valueProblems, List.append_eq_nil_iff] at h
      exact h.1.1.1.1.1
    rw [clauses_same hk h1, String.append_assoc]; rfl

def kindWords (t : Json) (kind : String) : String := (if flag t "materialized" then "materialized " else "") ++ kind

/-- 意味: `OPTIONS` の設定の部分。 -/
def optionParts : List (String × String) → List Part
  | [] => []
  | [o] => [.given o.1, .own "=" " = ", .given o.2]
  | o :: o' :: os => [.given o.1, .own "=" " = ", .given o.2, .own "," ", "] ++ optionParts (o' :: os)

theorem option_parts : ∀ os : List (String × String), (∀ p ∈ optionParts os, p.Fits) ∧ (optionParts os).flatMap Part.author = os.flatMap (fun o => [o.1, o.2]) ∧
    said Part.sent (optionParts os) = ",".intercalate (os.map fun o => o.1 ++ "=" ++ o.2) ∧ said Part.here (optionParts os) = ", ".intercalate (os.map fun o => o.1 ++ " = " ++ o.2)
  | [] => ⟨by simp [optionParts], rfl, rfl, rfl⟩
  | [o] => by
    refine ⟨?_, rfl, ?_, ?_⟩
    · intro p hp
      simp only [optionParts, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> first | exact trivial | exact .inr (by decide +kernel)
    · simp [optionParts, said, Part.sent, String.append_assoc]
    · simp [optionParts, said, Part.here, String.append_assoc]
  | o :: o' :: os => by
    obtain ⟨h1, h2, h3, h4⟩ := option_parts (o' :: os)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> first | exact trivial | exact .inr (by decide +kernel)
      · exact h1 p hp
    · simp only [optionParts, List.flatMap_append, h2]; rfl
    · simp only [optionParts, said_append, h3]; simp [said, Part.sent, String.append_assoc]
    · simp only [optionParts, said_append, h4]; simp [said, Part.here, String.append_assoc]

/-- 題名: 作り直す文は、作るものの種類の語も含めて、作者の書いたものを、ツールの送るものと 1 文字も違わずに持ち、ほかは `OPTIONS` の書き方だけが違う

変数:
* `t` — 断る理由の無い、`tables` の要素
* `kind` — 作るものの種類。`table` か `view`
* `name` — 引用符で囲んだ名前 -/
theorem creating_respelt {t : Json} {kind name : String} (hv : Adapter.Dataform.valueProblems t = [])
    (hn : Adapter.Dataform.nestedUnsupported t = []) (hd : ∀ d, (bigquery t).get? "partitionExpirationDays" = some (.num d) → d ≠ "0" → daysText d = true) :
    Respelt ([name, clauses t] ++ (Adapter.Dataform.writtenOptions t).flatMap (fun o => [o.1, o.2]) ++ [text t "query"]) (creating t kind name)
      ("create or replace " ++ kindWords t kind ++ " " ++ name ++ Adapter.Dataform.clausesOf t ++ Adapter.optionsText (Adapter.Dataform.writtenOptions t) ++ " as " ++ text t "query") := by
  have hc := clauses_written hv
  have ho := options_same hn hd
  obtain ⟨p1, p2, p3, p4⟩ := option_parts (Adapter.Dataform.writtenOptions t)
  let k := "create or replace " ++ (kindWords t kind ++ " ")
  let l : List Part := if Adapter.Dataform.writtenOptions t = [] then [.own "as " "as "] else .own "OPTIONS(" "options (" :: optionParts (Adapter.Dataform.writtenOptions t) ++ [.own (")" ++ "as ") ") as "]
  have hw : ∀ x : String, Adapter.Dataform.clausesOf t ++ (" " ++ x) = " " ++ (clauses t ++ x) := by
    intro x
    rw [← String.append_assoc, hc, String.append_assoc]
  refine ⟨[.own k k, .given name, .own " " " ", .given (clauses t)] ++ l ++ [.given (text t "query")], ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((rfl | rfl | rfl | rfl) | hp) | rfl
    all_goals first
      | exact .inl rfl
      | exact trivial
      | skip
    split at hp
    · cases List.mem_singleton.1 hp; exact .inl rfl
    · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | hp | rfl
      · exact .inr (by decide +kernel)
      · exact p1 p hp
      · exact .inr (by decide +kernel)
  · simp only [l, List.flatMap_append]
    split
    · rename_i e; rw [e]; rfl
    · simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, p2]; simp [Part.author]
  · unfold creating head
    rw [ho]
    simp only [l]
    split
    · rename_i e
      rw [e]
      simp only [said, said_append, Part.sent, k, kindWords, clauses, List.map_nil, ite_true, String.append_assoc, String.append_empty]
    · rename_i e
      have en : ¬ (List.map (fun o : String × String => o.1 ++ "=" ++ o.2) (Adapter.Dataform.writtenOptions t) = []) := by simpa using e
      rw [ite_eq_right en]
      simp only [said, said_append, Part.sent, k, kindWords, clauses, List.cons_append, p3, String.append_assoc, String.append_empty, String.empty_append]
  · unfold Adapter.optionsText
    simp only [l]
    split
    · rename_i e
      rw [e, show (" as " : String) = " " ++ "as " from rfl]
      simp only [said, said_append, Part.here, k, List.isEmpty_nil, ite_true, String.append_assoc, String.append_empty, hw]
    · rename_i e
      rw [ite_eq_right (by simpa using e), show (" options (" : String) = " " ++ "options (" from rfl, show (") as " : String) = ")" ++ " as " from rfl]
      simp only [said, said_append, Part.here, k, List.cons_append, p4, String.append_assoc, String.append_empty, String.empty_append, hw]

/-! ## Texts that are left out -/

/-- What the tool leaves out as empty and what Flowtract leaves out as blank are the same, for a text that is not refused. -/
theorem blank_same {s : String} (h : Adapter.Dataform.oddBlank s = false) : empty s = blankText s := by
  have h1 : ∀ c : Char, c.isWhitespace = true → trims c = true := by
    intro c hc
    simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with ((rfl | rfl) | rfl) | rfl <;> decide
  have h2 : ∀ c : Char, trims c = true → (decide (c.toNat ≤ 0x20) || decide (0x7f ≤ c.toNat)) = true := by
    intro c hc
    simp only [trims, List.contains_cons, List.contains_nil, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true, or_false] at hc ⊢
    omega
  cases e : blankText s with
  | true => exact List.all_eq_true.2 fun c hc => h1 c (List.all_eq_true.1 e c hc)
  | false =>
    cases e2 : empty s with
    | false => rfl
    | true =>
      have : Adapter.Dataform.oddBlank s = true := by
        unfold Adapter.Dataform.oddBlank
        rw [e]
        exact List.all_eq_true.2 fun c hc => h2 c (List.all_eq_true.1 e2 c hc)
      rw [h] at this; cases this

/-- 題名: 断る理由の無い要素では、更新の条件と前後の SQL について、ツールが空として除くものと、Flowtract が空白だけとして除くものは、同じである

変数:
* `t` — `tables` の要素 -/
theorem blank_alike {t : Json} (h : Adapter.Dataform.valueProblems t = []) :
    (∀ p ∈ texts (bigquery t) "incrementalPredicates", empty p = blankText p) ∧ ∀ k ∈ Adapter.Dataform.aroundKeys, ∀ s ∈ texts t k, empty s = blankText s := by
  simp only [Adapter.Dataform.valueProblems, List.append_eq_nil_iff] at h
  exact ⟨fun p hp => blank_same (Adapter.Dataform.odd_free h.2.1.2.2.2 (List.mem_singleton.2 rfl) hp), fun k hk s hs => blank_same (Adapter.Dataform.odd_free h.2.1.2.2.1 hk hs)⟩

/-! ## An entry of `tables` -/

theorem kind_typed {t : Json} {k : Dependency.NodeKind} {en : String} (h : Adapter.Dataform.kindOf t = k) (hk : (k, en) ∈ [(Dependency.NodeKind.table, "TABLE"), (.view, "VIEW"), (.materializedView, "VIEW"), (.incremental, "INCREMENTAL")]) :
    text t "enumType" = en ∧ Adapter.Dataform.isJit t = false := by
  have hs : ∀ x, k ≠ .other x := by rintro x rfl; simp at hk
  unfold Adapter.Dataform.kindOf at h
  split at h
  · exact absurd h.symm (hs _)
  · rename_i hj
    refine ⟨?_, by simpa using hj⟩
    split at h
    · rename_i ty e1 e2
      split at h
      · rename_i p hp
        have h1 := List.mem_of_find?_eq_some hp
        have h2 := List.find?_some hp
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        unfold text
        rw [e2, Option.getD_some, ← h2.2]
        simp only [Adapter.Dataform.typePairs, List.mem_cons, List.not_mem_nil, or_false] at h1
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases h1 with rfl | rfl | rfl <;> dsimp only at h ⊢ <;> (try split at h) <;> subst h <;> simp at hk <;>
          first | exact hk.symm | (rename_i hx; exact absurd hx.1 (by decide))
      · exact absurd h.symm (hs _)
    all_goals exact absurd h.symm (hs _)

/-- 題名: 名前に断る理由の無いアクションでは、ツールの書く名前は、Flowtract が書く名前と同じ文字列 -/
theorem name_same {t : Json} {name : String} (h : Adapter.Dataform.namePartProblems t = []) (hc : target? t = some name) (hn : (t.get? "target").any fun o => (o.getStr? "name").isSome) :
    name = backquoted (Adapter.Dataform.nameOf t) := by
  obtain ⟨o, ho, h1⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨d, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
  rw [ho] at hn
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (by simpa using hn)
  unfold dataset? at h2
  split at h2
  · cases h2
  · rename_i h3
    cases h2
    have some_of : ∀ k, text o k ≠ "" → o.getStr? k = some (text o k) := by
      intro k hk; unfold text at hk ⊢
      cases e : o.getStr? k with
      | none => rw [e] at hk; exact absurd rfl hk
      | some x => rfl
    have h4 := some_of "database" fun e => h3 (.inl e)
    have h5 := some_of "schema" fun e => h3 (.inr e)
    obtain ⟨⟨p1, p2, p3⟩, e, -⟩ := Adapter.Dataform.target_denotes h ho h4 h5 hn
    have hq := Adapter.qualified_chars p1 p2 (by simp [Adapter.readPartOk, p3] : Adapter.readPartOk n = true)
    have he : quoted (text o "database" ++ "." ++ text o "schema" ++ "." ++ text o "name") = backquoted (Adapter.Dataform.nameOf t) := by
      rw [e]
      have hn' : text o "name" = n := by unfold text; rw [hn]; rfl
      rw [hn']
      have keep : ∀ l : List Char, (∀ c ∈ l, Schema.quotedChar c = true) → l.flatMap escaped = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons c l ih =>
          rw [List.flatMap_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
          have h6 := hl c (by simp)
          have : escaped c = [c] := by
            unfold escaped
            split <;> first | rfl | (exfalso; revert h6; decide)
          rw [this]; rfl
      unfold quoted backquoted
      rw [show text o "database" ++ "." ++ text o "schema" ++ "." ++ n = Adapter.qualified (text o "database") (text o "schema") n from rfl, keep _ hq, String.ofList_toList]
    exact he

/-- 意味: 要素 `t` が、Flowtract の読み取りで断られず、ツールの述べ方にも、述べない場合の理由が無いこと。`version` は、文書の版。 -/
structure Taken (version : String) (t : Json) (v : Nat × Nat × Nat) (name : String) : Prop where
  running : flag t "disabled" = false
  target : target? t = some name
  named : (t.get? "target").any fun o => (o.getStr? "name").isSome
  version : numbers? version = some v
  values : Adapter.Dataform.valueProblems t = []
  nested : Adapter.Dataform.nestedUnsupported t = []
  names : Adapter.Dataform.namePartProblems t = []
  /-- 意味: 期限の日数は、0 か、数字だけの整数。コンパイラは、この項目を整数で書く。 -/
  days : ∀ d, (bigquery t).get? "partitionExpirationDays" = some (.num d) → d ≠ "0" → daysText d = true

theorem compiled_mode {t : Json} (h : Adapter.Dataform.isJit t = false) : ¬ ((t.get? "jitCode").isSome ∨ ((t.get? "actionDescriptor").bind (·.getStr? "compilationMode")) = some "ACTION_COMPILATION_MODE_JIT") := by
  unfold Adapter.Dataform.isJit at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  rintro (e | e)
  · rw [h.1] at e; cases e
  · exact h.2 e

/-- 意味: 作るものの種類。ビューとマテリアライズドビューでは `view`、ほかでは `table`。 -/
def madeAs (t : Json) : String := if text t "enumType" = "VIEW" then "view" else "table"

/-- 題名: 対象を作り直す実行では、ツールの送る文は、`preOps`、別の種類のものを消す文、作り直す文、`postOps` の順に並び、通常のテーブルと増分テーブルの作り直す文は、Flowtract の書くものと、`OPTIONS` の書き方のほかは同じである

「同じ」は `Respelt` の意味で、作者の書いたものは、クエリも含めて、1 文字も違わない。ビューとマテリアライズドビューでは、作るものの種類の語が違い、論理ビューでは、Flowtract の書く文に設定が無い。
その 2 つのほかに違いが無いことが、`creating_respelt` である。

変数:
* `version` — 文書の版
* `t` — `tables` の要素
* `name` — 引用符で囲んだ名前
* `found` — 名前の下に、実行の前にあるもの
* `asked` — 実行の頼み方
* `missing` — データセットがまだ無いこと
* `suffix` — 実行ごとに決まる、途中のテーブルの名前の終わり -/
theorem creation_agrees {version : String} {t : Json} {v} {name : String} (h : Taken version t v name) (found : Found) (asked : Asked) (missing : Bool) (suffix : String)
    (hk : Adapter.Dataform.kindOf t = .table ∨ Adapter.Dataform.kindOf t = .view ∨ Adapter.Dataform.kindOf t = .materializedView ∨ Adapter.Dataform.kindOf t = .incremental)
    (hu : Adapter.Dataform.kindOf t = .incremental → updated? t asked found = none) :
    ofTable version t found asked missing suffix =
        .jobs (job (if missing then home? t else none) (texts t "preOps") (dropping (madeAs t) name found ++ [creating t (madeAs t) name]) (texts t "postOps")) ∧
      Respelt ([name, clauses t] ++ (Adapter.Dataform.writtenOptions t).flatMap (fun o => [o.1, o.2]) ++ [text t "query"]) (creating t (madeAs t) name)
        ("create or replace " ++ kindWords t (madeAs t) ++ " " ++ name ++ Adapter.Dataform.clausesOf t ++ Adapter.optionsText (Adapter.Dataform.writtenOptions t) ++ " as " ++ text t "query") ∧
      (madeAs t = "table" → flag t "materialized" = false → 
        Respelt ([name, clauses t] ++ (Adapter.Dataform.writtenOptions t).flatMap (fun o => [o.1, o.2]) ++ [text t "query"]) (creating t (madeAs t) name) ((Adapter.Dataform.tableNode t).wholeText (text t "query"))) := by
  have hn1 := name_same h.names h.target h.named
  have ha := creating_respelt (kind := madeAs t) (name := name) h.values h.nested h.days
  have hj : Adapter.Dataform.isJit t = false := by
    rcases hk with e | e | e | e
    · exact (kind_typed e (en := "TABLE") (by simp)).2
    · exact (kind_typed e (en := "VIEW") (by simp)).2
    · exact (kind_typed e (en := "VIEW") (by simp)).2
    · exact (kind_typed e (en := "INCREMENTAL") (by simp)).2
  refine ⟨?_, ha, fun e hm => ?_⟩
  · unfold ofTable
    rw [ite_eq_right (by simp [h.running]), ite_eq_right (compiled_mode hj), h.target, h.version]
    dsimp only
    rcases hk with e | e | e | e
    · have e1 := (kind_typed e (en := "TABLE") (by simp)).1
      simp [madeAs, e1]
    · have e1 := (kind_typed e (en := "VIEW") (by simp)).1
      simp [madeAs, e1]
    · have e1 := (kind_typed e (en := "VIEW") (by simp)).1
      simp [madeAs, e1]
    · have e1 := (kind_typed e (en := "INCREMENTAL") (by simp)).1
      simp [madeAs, e1, hu e]
  · have hv : Adapter.Dataform.kindOf t ≠ .view := by
      intro e1
      have := (kind_typed e1 (en := "VIEW") (by simp)).1
      simp [madeAs, this] at e
    have hne : ((Adapter.Dataform.tableNode t).relation == "") = false := by
      rw [beq_eq_false_iff_ne]
      intro e1
      have := congrArg String.toList e1
      simp [Adapter.Dataform.tableNode, backquoted] at this
    have hr : (Adapter.Dataform.tableNode t).relation = name := hn1.symm
    have ho : (Adapter.Dataform.tableNode t).options = Adapter.Dataform.writtenOptions t := ite_eq_right hv
    have hcl : (Adapter.Dataform.tableNode t).clauses = Adapter.Dataform.clausesOf t := rfl
    have hct : (Adapter.Dataform.tableNode t).contract = [] := rfl
    have hcp : (Adapter.Dataform.tableNode t).compared = [] := rfl
    have hwr : (Adapter.Dataform.tableNode t).wrapped = false := rfl
    unfold Adapter.RawNode.wholeText Adapter.RawNode.textWith Adapter.RawNode.comparison Adapter.contractOptions Adapter.contractColumns
    rw [hne]
    simp only [hct, hcp, hcl, ho, hwr, hr, List.isEmpty_nil, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    unfold kindWords at ha
    rw [e, hm] at ha
    rw [e]
    simp only [Bool.false_eq_true, ite_false, String.append_assoc, String.empty_append] at ha ⊢
    exact ha

/-- 意味: 更新の文のそれぞれに入る、作者の書いたものと、文の挙げる列 `columns`。`staging` は、途中のテーブルの名前。`compared` は、列を先に比べて、どの更新でも、行を途中のテーブルに置いてから使うこと。 -/
def updateAuthors (t : Json) (name staging : String) (columns : List String) (compared : Bool := false) : List (List String) :=
  let source := if compared then staging else updating t
  let body : List String :=
    if text t "incrementalStrategy" = "INSERT_OVERWRITE" then [text (bigquery t) "partitionBy", staging, text (bigquery t) "partitionBy", name, staging, text (bigquery t) "partitionBy"] ++ conditions t ++ (columns ++ columns)
    else if texts t "uniqueKey" = [] then name :: (columns ++ columns) ++ [source] else [name, source, keyed t] ++ conditions t ++ (twice columns ++ (columns ++ columns))
  if compared ∨ text t "incrementalStrategy" = "INSERT_OVERWRITE" then [[staging, updating t], body, [staging]] else [body]

/-- 意味: 読み取った更新の宣言 `d` が、要素 `t` の書いているとおりであること。方法ごとに、問い合わせと、更新先を絞る条件。 -/
structure Reads (t : Json) (q : String) (d : DataformUpdate) : Prop where
  source : d.source q = updating t
  compared : d.compared = (t.getStr? "onSchemaChange").any (· ≠ "IGNORE")
  method : (text t "incrementalStrategy" = "INSERT_OVERWRITE" ∧ text (bigquery t) "partitionBy" ≠ "" ∧ d.method = .overwrite (text (bigquery t) "partitionBy") ∧ d.restriction = narrowed t) ∨
    (text t "incrementalStrategy" ≠ "INSERT_OVERWRITE" ∧ text t "incrementalStrategy" ∈ ["", "INCREMENTAL_STRATEGY_UNSPECIFIED", "MERGE"] ∧
      ((texts t "uniqueKey" ≠ [] ∧ d.method = .merge (texts t "uniqueKey") ∧ d.restriction = narrowed t) ∨ (texts t "uniqueKey" = [] ∧ d.method = .insert)))

theorem reads_declared {version : String} {t : Json} {v} {name : String} (h : Taken version t v name) {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d) {q : String} (hq : t.getStr? "incrementalQuery" = some q) (h0 : q ≠ "") : Reads t q d := by
  have hbl := (blank_alike h.values).1
  have ek : ∀ k, Adapter.Dataform.nonempty (bigquery t) k = if text (bigquery t) k = "" then none else some (text (bigquery t) k) := by
    intro k
    unfold Adapter.Dataform.nonempty text
    cases (bigquery t).getStr? k with
    | none => rfl
    | some x => by_cases hx : x = "" <;> simp [hx, Option.filter]
  have hsrc : ∀ {d' : DataformUpdate}, d'.condition = Adapter.Dataform.nonempty t "where" → d'.source q = updating t := by
    intro d' h1
    have hq2 : text t "incrementalQuery" = q := by unfold text; rw [hq]; rfl
    unfold DataformUpdate.source updating
    rw [h1, hq2, ite_eq_right h0]
    unfold Adapter.Dataform.nonempty text
    cases t.getStr? "where" with
    | none => rfl
    | some w => by_cases hw : w = "" <;> simp [hw, Option.filter]
  have eb : Adapter.Dataform.bigqueryOf t = bigquery t := rfl
  have et : Adapter.Dataform.textsOf (bigquery t) "incrementalPredicates" = texts (bigquery t) "incrementalPredicates" := rfl
  unfold Adapter.Dataform.statementOf Adapter.dataformStatement at hd
  dsimp only at hd
  rw [eb, et] at hd
  split at hd
  · cases hd
  rename_i hupd
  by_cases hov : t.getStr? "incrementalStrategy" = some "INSERT_OVERWRITE"
  · rw [ite_eq_left hov, ek "partitionBy"] at hd
    have hst : text t "incrementalStrategy" = "INSERT_OVERWRITE" := by unfold text; rw [hov]; rfl
    by_cases hp : text (bigquery t) "partitionBy" = ""
    · rw [ite_eq_left hp] at hd; cases hd
    · rw [ite_eq_right hp] at hd
      cases hd
      exact ⟨hsrc rfl, rfl, .inl ⟨hst, hp, rfl, restriction_same (by simp [hov]) (by simp [hov]) hbl⟩⟩
  · rw [ite_eq_right hov] at hd
    have hst : text t "incrementalStrategy" ≠ "INSERT_OVERWRITE" ∧ text t "incrementalStrategy" ∈ ["", "INCREMENTAL_STRATEGY_UNSPECIFIED", "MERGE"] := by
      unfold text
      cases e : t.getStr? "incrementalStrategy" with
      | none => exact ⟨by decide, by decide⟩
      | some x =>
        rw [e] at hupd hov
        have hx : Adapter.dataformKeyed.contains x = true := by
          cases e2 : Adapter.dataformKeyed.contains x with
          | true => rfl
          | false =>
            refine absurd ?_ (hupd x)
            unfold Adapter.dataformUpdate
            simp only [e2, Bool.false_eq_true, ite_false]
            exact ite_eq_right fun e3 => hov (by rw [e3])
        simp only [Adapter.dataformKeyed, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | rfl <;> exact ⟨by decide, by decide⟩
    have hkeys : ∀ ks, texts t "uniqueKey" = ks → (∃ k r, ks = k :: r ∧ Adapter.DeclaredKey.ofJson (t.get? "uniqueKey") = .columns (k :: r)) ∨
        (ks = [] ∧ ∀ k r, Adapter.DeclaredKey.ofJson (t.get? "uniqueKey") ≠ .columns (k :: r)) := by
      rintro ks rfl
      unfold texts
      cases e : t.get? "uniqueKey" with
      | none => exact .inr ⟨rfl, by intro k r e; cases e⟩
      | some j =>
        cases j with
        | arr xs =>
          cases e2 : (Json.arr xs).strs? with
          | none => exact .inr ⟨by simp [e2], by intro k r e; simp [Adapter.DeclaredKey.ofJson, e2] at e⟩
          | some ns =>
            cases ns with
            | nil => exact .inr ⟨by simp [e2], by intro k r e; simp [Adapter.DeclaredKey.ofJson, e2] at e⟩
            | cons k r => exact .inl ⟨k, r, by simp [e2], by simp [Adapter.DeclaredKey.ofJson, e2]⟩
        | _ => exact .inr ⟨rfl, by intro k r e; cases e⟩
    rcases hkeys _ rfl with ⟨k, r, e1, e2⟩ | ⟨e1, e2⟩
    · rw [e2] at hd
      cases hd
      have hf : (decide (t.getStr? "incrementalStrategy" = some "INSERT_OVERWRITE") || !(Adapter.DeclaredKey.columns (k :: r) == .absent || Adapter.DeclaredKey.columns (k :: r) == .columns [])) = true := by simp
      exact ⟨hsrc rfl, rfl, .inr ⟨hst.1, hst.2, .inl ⟨by rw [e1]; exact List.cons_ne_nil _ _, by rw [e1], restriction_same (by simp) (by simp) hbl⟩⟩⟩
    · split at hd
      · rename_i k r e3; exact absurd e3 (e2 k r)
      · cases hd
        exact ⟨hsrc rfl, rfl, .inr ⟨hst.1, hst.2, .inr ⟨e1, rfl⟩⟩⟩

/-- 題名: 既存の増分テーブルを更新する実行では、ツールの送る文は、更新の前の文、更新の文、更新の後の文の順に並び（1.4.8 までの版の文書では、前後の文は `preOps` と `postOps`）、更新の文は、途中のテーブルの名前をツールの決めるものとすれば、作者の書いたものは Flowtract の書くものと 1 文字も違わず、ほかはツール自身の言葉の書き方だけが違う

列を比べる更新（`onSchemaChange` が `IGNORE` でないもの）については、何も述べない。ツールの述べ方が、その場合を述べないとしているからである。

変数:
* `t` — `tables` の、増分テーブルの要素
* `columns` — 既存のテーブルの列
* `d` — 読み取った更新の宣言
* `q` — 更新のクエリ -/
theorem update_agrees {version : String} {t : Json} {v} {name : String} (h : Taken version t v name) {found : Found} {asked : Asked} (missing : Bool) (suffix : String)
    (hk : Adapter.Dataform.kindOf t = .incremental) {columns : List String} (hu : updated? t asked found = some columns) (hs : text t "onSchemaChange" ∈ ["", "IGNORE"])
    {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d) {q : String} (hq : t.getStr? "incrementalQuery" = some q) (h0 : q ≠ "") :
    ∃ main, ofTable version t found asked missing suffix = .jobs (if modern v then job (if missing then home? t else none) (texts t "incrementalPreOps") main (texts t "incrementalPostOps") else job (if missing then home? t else none) (texts t "preOps") main (texts t "postOps")) ∧
      RespeltAll (updateAuthors t name ("`staging_table_temp_" ++ suffix ++ "`") columns) main (d.statements ⟨(Adapter.Dataform.tableNode t).relation, "`staging_table_temp_" ++ suffix ++ "`", columns, none⟩ q) := by
  have hn1 := name_same h.names h.target h.named
  obtain ⟨hen, hj⟩ := kind_typed hk (en := "INCREMENTAL") (by simp)
  have hr : (Adapter.Dataform.tableNode t).relation = name := hn1.symm
  have hcmp : (t.getStr? "onSchemaChange").any (· ≠ "IGNORE") = false := by
    have h1 : Adapter.Dataform.policyProblems t = [] := by
      have := h.values
      simp only [Adapter.Dataform.valueProblems, List.append_eq_nil_iff] at this
      exact this.1.2
    unfold Adapter.Dataform.policyProblems at h1
    unfold text at hs
    cases e : t.getStr? "onSchemaChange" with
    | none => rfl
    | some x =>
      rw [e] at h1 hs
      simp only [Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact absurd h1 (by simp [Adapter.Dataform.schemaPolicies])
      · rfl
  suffices hmain : ∃ main, changing t name suffix columns = some main ∧ RespeltAll (updateAuthors t name ("`staging_table_temp_" ++ suffix ++ "`") columns) main (d.statements ⟨name, "`staging_table_temp_" ++ suffix ++ "`", columns, none⟩ q) by
    obtain ⟨main, h1, h2⟩ := hmain
    refine ⟨main, ?_, by rw [hr]; exact h2⟩
    unfold ofTable
    rw [ite_eq_right (by simp [h.running]), ite_eq_right (compiled_mode hj), h.target, h.version]
    dsimp only
    rw [ite_eq_right (by rw [hen]; decide), ite_eq_right (by rw [hen]; decide), ite_eq_left hen, hu]
    dsimp only
    rw [ite_eq_left hs, h1]
  obtain ⟨e1, e2, e3⟩ := reads_declared h hd hq h0
  rw [hcmp] at e2
  have hsep : Separates "," := .inl rfl
  unfold changing DataformUpdate.statements updateAuthors
  rcases e3 with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, ⟨g3, g4, g5⟩ | ⟨g3, g4⟩⟩
  · refine ⟨_, by rw [ite_eq_left g1, ite_eq_right g2], ?_⟩
    rw [g3, e1, g4]
    simp only [g1, or_true, ite_true]
    exact staged_respelt _ _ (.cons (replacing_respelt hsep t name _ columns) .nil)
  · refine ⟨_, by rw [ite_eq_right g1, ite_eq_left g2, ite_eq_right g3], ?_⟩
    rw [g4, e2, e1, g5]
    simp only [g1, g3, or_false, Bool.false_eq_true, ite_false]
    exact .cons (merging_respelt hsep t name columns (((Respelt.same "(").append ((Respelt.given (updating t)).append (.same "\n)"))).of rfl (String.append_assoc ..).symm (String.append_assoc ..).symm)) .nil
  · refine ⟨_, by rw [ite_eq_right g1, ite_eq_left g2, ite_eq_left g3], ?_⟩
    rw [g4, e2, e1]
    simp only [g1, g3, or_false, Bool.false_eq_true, ite_false, ite_true]
    have e : ("\n) as insertions" : String) = "\n)" ++ " as insertions" := rfl
    exact .cons (inserting_respelt hsep name columns (((Respelt.same "(").append ((Respelt.given (updating t)).append (.same "\n) as insertions"))).of rfl (by simp only [e, String.append_assoc]) (String.append_assoc ..).symm)) .nil

end Flowtract.Whole.Cli
