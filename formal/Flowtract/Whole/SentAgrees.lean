import Flowtract.Whole.SentDataform
import Flowtract.Adapter.Settled
import Flowtract.Adapter.Sent

/-!
# Flowtract.Whole.SentAgrees — what Flowtract writes for a Dataform table is what the tool sends

`Whole.SentDataform` says what the tool sends, without a function by which Flowtract writes. Here the statements Flowtract writes are compared with it: piece by piece of the text, without white space and comments (`code`).

The results are `creation_agrees` and `update_agrees`, for one entry of `tables`. What stays different is named there or in `docs/sent-dataform.md`: the drop of an object of another kind, the block around a missing dataset, the name of the staging table, and, for
a view, the kind word and the options. The joining of the statements into one script, and updates that compare the columns, are not compared.
-/

namespace Flowtract.Whole.Cli

open Adapter (Json DataformUpdate backquoted blankText)
open GoogleSql.Lex

/-! ## Texts that differ in white space only -/

/-- 意味: 文字列の、空白と注釈のほかの部分の並び。 -/
def code (s : String) : List Piece := solid (lex s.toList)

/-- 意味: 文字の並びの後に続くものが、注釈や引用符の中に入らないこと。 -/
def Shut (a : List Char) : Prop := isSealed (lex a) = true

/-- 意味: 前の並び `a` の最後の部分が、後の並び `b` の始まりで終わること。 -/
def Meets (a b : List Char) : Prop := ∀ p d, (lex a).getLast? = some p → b.head? = some d → p.endsBefore d = true

theorem solid_append (a b : List Piece) : solid (a ++ b) = solid a ++ solid b := List.filter_append ..

theorem shut_lex {a b : List Char} (ha : Shut a) (h : Meets a b) : lex (a ++ b) = lex a ++ lex b := lex_append _ (Nat.le_refl _) ha h

theorem Shut.append {a b : List Char} (ha : Shut a) (hb : Shut b) (h : Meets a b) : Shut (a ++ b) := by
  unfold Shut at *
  rw [shut_lex ha h]
  simp only [isSealed, isOpen, Bool.and_eq_true, Bool.not_eq_true', List.any_append, Bool.or_eq_false_iff] at *
  refine ⟨⟨ha.1, hb.1⟩, ?_⟩
  rw [List.getLast?_append]
  cases e : (lex b).getLast? with
  | none => simpa using ha.2
  | some p => rw [e] at hb; simpa using hb.2

/-- 意味: どの部分も、その前で終わる文字。 -/
def stops (d : Char) : Bool := !isNameChar d && !['\'', '"', '-', '*'].contains d

theorem ends_stop {p : Piece} {d : Char} (h : stops d = true) : p.endsBefore d = true := by
  simp only [stops, Bool.and_eq_true, Bool.not_eq_true', List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Piece.endsBefore
  split <;> simp [h1, h2, h3, h4, h5]

theorem meets_stop {a b : List Char} (h : ∀ d, b.head? = some d → stops d = true) : Meets a b := fun _ d _ hd => ends_stop (h d hd)

theorem blank_stops {c : Char} (h : isBlank c = true) : stops c = true := by
  have : ∀ c ∈ blanks, stops c = true := by decide +kernel
  exact this c (by simpa [isBlank] using h)

/-- 意味: 後に何が続いても、そこで部分が終わる文字。 -/
def closes (c : Char) : Bool := [' ', '\n', '(', ')', ',', '.', '='].contains c

theorem piece_filled : ∀ (k : Nat) {cs : List Char}, cs.length ≤ k → ∀ p ∈ lex cs, p.chars ≠ []
  | _, [], _, p, hp => by simp [lex, lexed] at hp
  | 0, _ :: _, h, _, _ => by simp at h
  | k + 1, c :: r, h, p, hp => by
    have h0 := (first_reads c r).2
    rw [lex_cons] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · intro e
      rcases List.take_eq_nil_iff.1 e with e | e
      · omega
      · cases e
    · exact piece_filled k (by simp only [List.length_drop, List.length_cons] at h ⊢; omega) p hp

theorem last_char {a : List Char} {c : Char} (h : a.getLast? = some c) {p : Piece} (hp : (lex a).getLast? = some p) : p.chars.getLast? = some c := by
  obtain ⟨ps, e⟩ := List.getLast?_eq_some_iff.1 hp
  have hne := piece_filled _ (Nat.le_refl _) p (by rw [e]; simp : p ∈ lex a)
  have e1 := lex_text a
  rw [e, List.flatMap_append, List.flatMap_singleton] at e1
  rw [← e1, List.getLast?_append] at h
  cases e2 : p.chars.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 e2) hne
  | some d => rw [e2] at h; simpa using h

/-- A text that ends with such a character can be followed by anything. -/
theorem meets_closed {a b : List Char} {c : Char} (h : a.getLast? = some c) (hc : closes c = true) : Meets a b := by
  intro p d hp _
  have hl := last_char h hp
  obtain ⟨rest, hr⟩ := (lex_cut a).reads p (List.mem_of_getLast? hp)
  have h1 : isNameChar c = false ∧ c ∉ ['\'', '"', '-', '/'] := by
    have : ∀ c ∈ [' ', '\n', '(', ')', ',', '.', '='], isNameChar c = false ∧ c ∉ ['\'', '"', '-', '/'] := by decide +kernel
    exact this c (by simpa [closes] using hc)
  unfold Piece.endsBefore
  cases hk : p.kind <;> rw [hk] at hr <;> simp only [Reads] at hr <;> dsimp only
  · rw [hr.2.1 c (List.mem_of_getLast? hl)] at h1; cases h1.1
  · obtain ⟨before, mark, body, e, -, hm⟩ := hr
    refine absurd ?_ h1.2
    rw [e, List.getLast?_append] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp at hl <;> simp [← hl]
  · obtain ⟨x, e, -⟩ := hr
    rw [e] at hl ⊢
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    simp [h1.2.2.2.1, h1.2.2.2.2]

/-! ## White space between two parts -/

theorem code_blanks : ∀ {w : List Char}, (∀ c ∈ w, isBlank c = true) → ∀ b, solid (lex (w ++ b)) = solid (lex b)
  | [], _, _ => rfl
  | c :: w, h, b => by
    have hc : isBlank c = true := h c (by simp)
    have h1 : ∀ x, first (c :: x) = (.blank, 1) := fun x => by simp [first, hc]
    rw [List.cons_append, lex_cons, h1]
    simp only [List.drop_succ_cons, List.drop_zero, solid, List.filter_cons, Piece.isGap]
    exact code_blanks (fun d hd => h d (List.mem_cons_of_mem _ hd)) b

/-- **White space between two closed parts of a text does not matter.** -/
theorem code_gap {a w b : List Char} (ha : Shut a) (hw : ∀ c ∈ w, isBlank c = true) (hm : Meets a (w ++ b)) : solid (lex (a ++ (w ++ b))) = solid (lex a) ++ solid (lex b) := by
  rw [shut_lex ha hm, solid_append, code_blanks hw]

theorem meets_blank {a b : List Char} {c : Char} (hc : isBlank c = true) : Meets a (c :: b) := meets_stop fun d hd => by cases hd; exact blank_stops hc

theorem alone_shut {s : String} (h : standsAlone s = true) : Shut s.toList := by
  simp only [standsAlone, Bool.and_eq_true] at h
  exact h.1.1.2

/-! ## The statements of an update -/

/-- 意味: 更新先を絞る条件の、2 つの書き方の後の部分。`j` は、ツールが条件の間に置く空白。 -/
theorem conditions_alike {a f p j z : List Char} (ha : Shut a) (hf : f ≠ [] → Shut (" and DATAFORM_DEST.".toList ++ f ++ ['\n'])) (hj : ∀ c ∈ j, isBlank c = true) :
    solid (lex (a ++ ([' '] ++ (if f = [] then [] else "and DATAFORM_DEST.".toList ++ f) ++ ['\n'] ++ j ++ (if p = [] then [] else ' ' :: p) ++ '\n' :: z))) =
      solid (lex (a ++ ((if f = [] then [] else " and DATAFORM_DEST.".toList ++ f) ++ (if p = [] then [] else '\n' :: ' ' :: p) ++ '\n' :: z))) := by
  have hn : isBlank '\n' = true := by decide +kernel
  have hs : isBlank ' ' = true := by decide +kernel
  by_cases h0 : f = []
  · subst h0
    by_cases h1 : p = []
    · subst h1
      have e1 := code_gap (w := [' '] ++ ['\n'] ++ j ++ ['\n']) (b := z) ha (by simpa [hn, hs, or_imp, forall_and] using hj) (meets_blank hs)
      have e2 := code_gap (w := ['\n']) (b := z) ha (by simp [hn]) (meets_blank hn)
      simpa using e1.trans e2.symm
    · have e1 := code_gap (w := [' '] ++ ['\n'] ++ j ++ [' ']) (b := p ++ '\n' :: z) ha (by simpa [hn, hs, or_imp, forall_and] using hj) (meets_blank hs)
      have e2 := code_gap (w := ['\n', ' ']) (b := p ++ '\n' :: z) ha (by simp [hn, hs]) (meets_blank hn)
      simpa [h1] using e1.trans e2.symm
  · have hb : Shut (a ++ (" and DATAFORM_DEST.".toList ++ f ++ ['\n'])) := ha.append (hf h0) (meets_blank hs)
    have hm : ∀ b, Meets (a ++ (" and DATAFORM_DEST.".toList ++ f ++ ['\n'])) b := fun b => meets_closed (c := '\n') (by rw [← List.append_assoc, List.getLast?_append]; rfl) (by decide)
    by_cases h1 : p = []
    · subst h1
      have e1 := code_gap (w := j ++ ['\n']) (b := z) hb (by simpa [hn, or_imp, forall_and] using hj) (hm _)
      have e2 := code_gap (w := []) (b := z) hb (by simp) (hm _)
      simpa [h0] using e1.trans e2.symm
    · have e1 := code_gap (w := j ++ [' ']) (b := p ++ '\n' :: z) hb (by simpa [hs, or_imp, forall_and] using hj) (hm _)
      have e2 := code_gap (w := [' ']) (b := p ++ '\n' :: z) hb (by simp [hs]) (hm _)
      simpa [h0, h1] using e1.trans e2.symm

/-- 意味: 要素 `t` の、分割の式とクラスタ化の列が、続く文字列を注釈や引用符の中に入れないこと。 -/
structure Laid (t : Json) : Prop where
  part : Shut (text (bigquery t) "partitionBy").toList
  cluster : ∀ c ∈ texts (bigquery t) "clusterBy", Shut c.toList

/-- 意味: 要素 `t` に書かれ、ツールが文に書き入れる文字列が、どれも、続く文字列を注釈や引用符の中に入れず、ツールと Flowtract で「空白だけ」の意味が分かれないこと。 -/
structure Settled (t : Json) : Prop extends Laid t where
  keys : ∀ k ∈ texts t "uniqueKey", Shut k.toList
  narrow : text (bigquery t) "updatePartitionFilter" ≠ "" → Shut (text (bigquery t) "updatePartitionFilter" ++ "\n").toList
  blank : ∀ p ∈ texts (bigquery t) "incrementalPredicates", empty p = blankText p

/-- 意味: 更新のクエリの後に改行を置けば、続くものが、その中に入らないこと。 -/
def Closed (q : String) : Prop := Shut (q ++ "\n").toList

theorem restriction_same {t : Json} {d : DataformUpdate} (hf : d.partitionFilter = Adapter.Dataform.nonempty (bigquery t) "updatePartitionFilter") (hp : d.predicates = texts (bigquery t) "incrementalPredicates")
    (hb : ∀ p ∈ texts (bigquery t) "incrementalPredicates", empty p = blankText p) :
    (narrowing t).toList = (if (text (bigquery t) "updatePartitionFilter").toList = [] then [] else "and DATAFORM_DEST.".toList ++ (text (bigquery t) "updatePartitionFilter").toList) ∧
    (spaced (predicates t)).toList = (if (predicates t).toList = [] then [] else ' ' :: (predicates t).toList) ∧
    d.restriction.toList = (if (text (bigquery t) "updatePartitionFilter").toList = [] then [] else " and DATAFORM_DEST.".toList ++ (text (bigquery t) "updatePartitionFilter").toList) ++
      (if (predicates t).toList = [] then [] else '\n' :: ' ' :: (predicates t).toList) := by
  have hz : ∀ s : String, s.toList = [] ↔ s = "" := fun s => ⟨fun h => String.toList_inj.1 (by simpa using h), fun h => by simp [h]⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold narrowing; simp only [hz]; split <;> simp
  · unfold spaced; simp only [hz]; split <;> simp
  · have hk : d.predicates.filter (!blankText ·) = (texts (bigquery t) "incrementalPredicates").filter (!empty ·) := by
      rw [hp]; exact List.filter_congr fun p h => by rw [hb p h]
    unfold DataformUpdate.restriction
    simp only [hk, String.toList_append]
    congr 1
    · rw [hf]
      unfold Adapter.Dataform.nonempty text
      cases (bigquery t).getStr? "updatePartitionFilter" with
      | none => simp
      | some s => by_cases h : s = "" <;> simp [h, Option.filter]
    · unfold predicates
      cases (texts (bigquery t) "incrementalPredicates").filter (!empty ·) with
      | nil => simp
      | cons x xs => simp

theorem shut_const {a : String} (h : isSealed (lex a.toList) = true) : Shut a.toList := h

/-- 意味: 文字列の終わりの文字。 -/
theorem last_append {a b : List Char} {c : Char} (h : b.getLast? = some c) : (a ++ b).getLast? = some c := by rw [List.getLast?_append, h]; rfl

/-- Texts written one after another into a list, with a closed end after each. -/
theorem shut_join {sep : List Char} (hn : sep ≠ []) (hs : Shut sep) (h1 : ∀ b, Meets sep b) (h2 : ∀ a b, Meets a (sep ++ b)) : ∀ {xs : List (List Char)}, (∀ x ∈ xs, Shut x) → Shut (sep.intercalate xs)
  | [], _ => by simp [List.intercalate, Shut, lex, lexed, isSealed, isOpen]
  | [x], h => by simpa [List.intercalate] using h x (by simp)
  | x :: y :: r, h => by
    have e : sep.intercalate (x :: y :: r) = x ++ (sep ++ sep.intercalate (y :: r)) := by simp [List.intercalate]
    rw [e]
    exact (h x (by simp)).append (hs.append (shut_join hn hs h1 h2 fun z hz => h z (List.mem_cons_of_mem _ hz)) (h1 _)) (h2 _ _)

theorem Shut.after {a b : List Char} (ha : Shut a) (hb : Shut b) (h : a.getLast?.any closes = true) : Shut (a ++ b) := by
  cases e : a.getLast? with
  | none => rw [List.getLast?_eq_none_iff.1 e]; exact hb
  | some c => rw [e] at h; exact ha.append hb (meets_closed e h)

theorem Shut.before {a b : List Char} (ha : Shut a) (hb : Shut b) (h : b.head?.all stops = true) : Shut (a ++ b) :=
  ha.append hb (meets_stop fun d hd => by rw [hd] at h; exact h)

/-- 意味: ツールの文字列 `u` と `v` の間に、閉じた文字列 `x` を書いたもの。 -/
theorem shut_between {u v : String} {x : List Char} (hx : Shut x) (hu : isSealed (lex u.toList) = true ∧ u.toList.getLast?.any closes = true) (hv : isSealed (lex v.toList) = true ∧ v.toList.head?.all stops = true) :
    Shut (u.toList ++ (x ++ v.toList)) :=
  Shut.after hu.1 (hx.before hv.1 hv.2) hu.2

/-- 意味: クエリを括弧の中に書いたもの。 -/
theorem shut_source {q : String} (h : Closed q) : Shut ("(" ++ q ++ "\n)").toList := by
  have h1 : Shut ((q ++ "\n").toList ++ [')']) := Shut.before h (by unfold Shut; decide +kernel) (by decide +kernel)
  have h2 : Shut (['('] ++ ((q ++ "\n").toList ++ [')'])) := Shut.after (a := ['(']) (by unfold Shut; decide +kernel) h1 (by decide +kernel)
  simpa using h2

theorem shut_keys {ks : List String} (h : ∀ k ∈ ks, Shut k.toList) : Shut (" and ".intercalate (ks.map fun k => "DATAFORM_DEST." ++ k ++ " = DATAFORM_SOURCE." ++ k)).toList := by
  rw [String.toList_intercalate]
  refine shut_join (by decide) (by unfold Shut; decide +kernel) (fun b => meets_closed (c := ' ') (by decide) (by decide)) (fun a b => meets_blank (by decide +kernel)) fun x hx => ?_
  simp only [List.map_map, List.mem_map, Function.comp] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have h1 := shut_between (u := "DATAFORM_DEST.") (v := " = DATAFORM_SOURCE.") (h k hk) (by decide +kernel) (by decide +kernel)
  have h2 := Shut.after h1 (h k hk) (by rw [← List.append_assoc, last_append (c := '.') (by decide)]; decide)
  simpa using h2

/-- The conditions of an update, as texts. `a` is what stands before them, `z` what stands after the line break behind them. -/
theorem conditions_text {t : Json} {d : DataformUpdate} {a j z : String} (hs : Settled t) (ha : Shut a.toList) (hj : ∀ c ∈ j.toList, isBlank c = true)
    (hf : d.partitionFilter = Adapter.Dataform.nonempty (bigquery t) "updatePartitionFilter") (hp : d.predicates = texts (bigquery t) "incrementalPredicates") :
    code (a ++ " " ++ narrowing t ++ "\n" ++ j ++ spaced (predicates t) ++ "\n" ++ z) = code (a ++ d.restriction ++ "\n" ++ z) := by
  obtain ⟨e1, e2, e3⟩ := restriction_same hf hp hs.blank
  have key := conditions_alike (f := (text (bigquery t) "updatePartitionFilter").toList) (p := (predicates t).toList) (j := j.toList) (z := z.toList) ha
    (fun h => by
      have := Shut.after (a := " and DATAFORM_DEST.".toList) (by unfold Shut; decide +kernel) (hs.narrow fun e => h (by rw [e]; rfl)) (by decide +kernel)
      rw [String.toList_append, ← List.append_assoc] at this
      exact this) hj
  have h1 : " ".toList = [' '] := rfl
  have h2 : "\n".toList = ['\n'] := rfl
  unfold code
  simp only [String.toList_append, e1, e2, e3, h1, h2, List.append_assoc, List.cons_append, List.nil_append] at key ⊢
  exact key

theorem code_line (s : String) : code ("\n" ++ s) = code s := by
  unfold code
  rw [String.toList_append]
  exact code_blanks (by decide +kernel) _

/-- 題名: キーで照らし合わせる更新の文は、ツールの送るものと、空白のほかは同じである

変数:
* `t` — `tables` の要素
* `name` — テーブルの、引用符で囲んだ名前
* `columns` — 既存のテーブルの列
* `d` — 読み取った更新の宣言
* `q` — 更新のクエリ -/
theorem merging_alike {t : Json} {name : String} {columns : List String} {d : DataformUpdate} {q : String} (hs : Settled t) (hname : Shut name.toList) (hq : Closed q)
    (hf : d.partitionFilter = Adapter.Dataform.nonempty (bigquery t) "updatePartitionFilter") (hp : d.predicates = texts (bigquery t) "incrementalPredicates") :
    code (merging t name columns ("(" ++ q ++ "\n)")) =
      code ("merge " ++ name ++ " DATAFORM_DEST\nusing " ++ ("(" ++ q ++ "\n)") ++ " DATAFORM_SOURCE\non " ++ " and ".intercalate ((texts t "uniqueKey").map fun k => "DATAFORM_DEST." ++ k ++ " = DATAFORM_SOURCE." ++ k) ++
        d.restriction ++ "\nwhen matched then\n  update set " ++ ",".intercalate (columns.map fun c => backquoted c ++ " = DATAFORM_SOURCE." ++ backquoted c) ++
        "\nwhen not matched then\n  insert (" ++ ",".intercalate (columns.map backquoted) ++ ") values (" ++ ",".intercalate (columns.map backquoted) ++ ")") := by
  have ha : Shut ("merge " ++ name ++ " DATAFORM_DEST\nusing " ++ ("(" ++ q ++ "\n)") ++ " DATAFORM_SOURCE\non " ++ " and ".intercalate ((texts t "uniqueKey").map fun k => "DATAFORM_DEST." ++ k ++ " = DATAFORM_SOURCE." ++ k)).toList := by
    rw [String.toList_append, String.toList_append, String.toList_append, String.toList_append, String.toList_append]
    refine Shut.after (Shut.before (Shut.after (Shut.before (Shut.after ?_ hname ?_) ?_ ?_) (shut_source hq) ?_) ?_ ?_) (shut_keys hs.keys) ?_
    · unfold Shut; decide +kernel
    · decide +kernel
    · unfold Shut; decide +kernel
    · decide +kernel
    · rw [last_append (c := ' ') (by decide +kernel)]; decide
    · unfold Shut; decide +kernel
    · decide +kernel
    · rw [last_append (c := ' ') (by decide +kernel)]; decide
  have key := conditions_text (j := "") (z := "when matched then\n  update set " ++ ",".intercalate (columns.map fun c => backquoted c ++ " = DATAFORM_SOURCE." ++ backquoted c) ++
        "\nwhen not matched then\n  insert (" ++ ",".intercalate (columns.map backquoted) ++ ") values (" ++ ",".intercalate (columns.map backquoted) ++ ")") hs ha (by simp) hf hp
  have e : ("\nwhen matched then\n  update set " : String) = "\n" ++ "when matched then\n  update set " := rfl
  rw [e]
  refine Eq.trans ?_ (key.trans ?_)
  · have e2 : ("` = DATAFORM_SOURCE.`" : String) = "`" ++ " = DATAFORM_SOURCE." ++ "`" := rfl
    unfold merging listed backquoted
    rw [e2]
    simp only [String.append_assoc, String.empty_append, code_line]
  · simp only [String.append_assoc]

/-- 題名: 行を追加する更新の文は、ツールの送るものと、始まりの空白のほかは同じである

変数:
* `name` — テーブルの、引用符で囲んだ名前
* `columns` — 既存のテーブルの列
* `source` — 追加する行を選ぶ文字列 -/
theorem inserting_alike (name : String) (columns : List String) (source : String) :
    code (inserting name columns source) = code ("insert into " ++ name ++ "\n(" ++ ",".intercalate (columns.map backquoted) ++ ")\nselect " ++ ",".intercalate (columns.map backquoted) ++ "\nfrom " ++ source) := by
  have e : ("\t\ninsert into " : String) = "\t\n" ++ "insert into " := rfl
  unfold inserting listed code backquoted
  rw [e]
  simp only [String.append_assoc]
  rw [String.toList_append]
  exact code_blanks (by decide +kernel) _

/-- 題名: 分割を置き換える 3 つの文は、途中のテーブルの名前が同じなら、ツールの送るものと、空白と注釈のほかは同じである

変数:
* `t` — `tables` の要素
* `name` — テーブルの、引用符で囲んだ名前
* `staging` — 途中のテーブルの、引用符で囲んだ名前。ツールは、実行ごとに決める
* `columns` — 既存のテーブルの列
* `d` — 読み取った更新の宣言
* `q` — 更新のクエリ -/
theorem overwriting_alike {t : Json} {name staging : String} {columns : List String} {d : DataformUpdate} {q : String} (hs : Settled t) (hname : Shut name.toList) (htemp : Shut staging.toList)
    (hf : d.partitionFilter = Adapter.Dataform.nonempty (bigquery t) "updatePartitionFilter") (hp : d.predicates = texts (bigquery t) "incrementalPredicates")
    (hm : d.method = .overwrite (text (bigquery t) "partitionBy")) (query : String) (hq : d.source query = q) :
    (overwriting t name staging columns q).map code = (d.statements ⟨name, staging, columns, none⟩ query).map code := by
  let b := text (bigquery t) "partitionBy"
  have ha : Shut ("BEGIN\n  DECLARE dataform_partitions_for_replacement DEFAULT (\n    ARRAY(\n      SELECT DISTINCT " ++ b ++ "\n      FROM " ++ staging ++ "\n      WHERE " ++ b ++
      " IS NOT NULL\n    )\n  );\n\n  MERGE " ++ name ++ " DATAFORM_DEST\n  USING " ++ staging ++ " DATAFORM_SOURCE\n  ON FALSE\n  WHEN NOT MATCHED BY SOURCE AND " ++ b ++
      " IN UNNEST(dataform_partitions_for_replacement)").toList := by
    have step : ∀ {a x v : String}, Shut a.toList → a.toList.getLast?.any closes = true → Shut x.toList → Shut v.toList → v.toList.head?.all stops = true → Shut (a ++ x ++ v).toList := by
      intro a x v h1 h2 h3 h4 h5
      rw [String.toList_append, String.toList_append]
      exact Shut.before (Shut.after h1 h3 h2) h4 h5
    have last : ∀ {a v : String}, v.toList.getLast? = some ' ' → (a ++ v).toList.getLast?.any closes = true := by
      intro a v h
      rw [String.toList_append, last_append h]; rfl
    refine step (step (step (step (step (step ?_ ?_ hs.part ?_ ?_) ?_ htemp ?_ ?_) ?_ hs.part ?_ ?_) ?_ hname ?_ ?_) ?_ htemp ?_ ?_) ?_ hs.part ?_ ?_
    all_goals first
      | exact last (by decide +kernel)
      | (unfold Shut; decide +kernel)
      | decide +kernel
  have key := conditions_text (j := "  ") (z := "  THEN\n    DELETE\n  WHEN NOT MATCHED BY TARGET THEN\n    INSERT (" ++ ",".intercalate (columns.map backquoted) ++ ") VALUES (" ++ ",".intercalate (columns.map backquoted) ++ ");\nEND")
    hs ha (by decide +kernel) hf hp
  have e1 : ("\n  THEN\n    DELETE\n  WHEN NOT MATCHED BY TARGET THEN\n    INSERT (" : String) = "\n" ++ "  THEN\n    DELETE\n  WHEN NOT MATCHED BY TARGET THEN\n    INSERT (" := rfl
  have e2 : (" IN UNNEST(dataform_partitions_for_replacement) " : String) = " IN UNNEST(dataform_partitions_for_replacement)" ++ " " := rfl
  have e3 : ("\n  " : String) = "\n" ++ "  " := rfl
  have e4 : code ("-- Cleanup staging table\nDROP TABLE IF EXISTS " ++ staging) = code ("DROP TABLE IF EXISTS " ++ staging) := by
    have h : ("-- Cleanup staging table\nDROP TABLE IF EXISTS " : String) = "-- Cleanup staging table\n" ++ "DROP TABLE IF EXISTS " := rfl
    unfold code
    rw [h, String.append_assoc, String.toList_append, shut_lex (by unfold Shut; decide +kernel) (meets_closed (c := '\n') (by decide +kernel) (by decide)), solid_append,
      show solid (lex "-- Cleanup staging table\n".toList) = [] by decide +kernel]
    rfl
  unfold overwriting DataformUpdate.statements
  rw [hm]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, hq, e4, List.cons.injEq, and_true, true_and]
  rw [e1, e2, e3]
  simp only [String.append_assoc] at key ⊢
  exact key

/-! ## The statement that makes a table -/

theorem empty_iff (s : String) : s.toList = [] ↔ s = "" := ⟨fun h => String.toList_inj.1 (by simpa using h), fun h => by simp [h]⟩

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

theorem word_shut {cs : List Char} (h : ∀ c ∈ cs, isNameChar c = true) : Shut cs := by
  cases cs with
  | nil => unfold Shut; decide +kernel
  | cons c r =>
    have hb : isBlank c = false := by
      have key : ∀ d ∈ blanks, isNameChar d = false := by decide +kernel
      cases e : isBlank c with
      | false => rfl
      | true => exact absurd (h c (by simp)) (by rw [key c (by simpa [isBlank] using e)]; decide)
    have ht : (c :: r).takeWhile isNameChar = c :: r := by
      have gen : ∀ l : List Char, (∀ c ∈ l, isNameChar c = true) → l.takeWhile isNameChar = l := by
        intro l
        induction l with
        | nil => exact fun _ => rfl
        | cons c l ih => intro h; rw [List.takeWhile_cons, h c (by simp), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl
      exact gen _ h
    have hf : first (c :: r) = (.word, (c :: r).length) := by
      rw [first_word hb (h c (by simp)), ht]; simp
    unfold Shut
    rw [lex_cons, hf]
    simp [lex, lexed, isSealed, isOpen]

/-- 題名: `OPTIONS` に書く設定は、ツールの書くものと、名前も値も順も同じである

変数:
* `t` — 断る理由の無い、`tables` の要素
* `hd` — 分割の期限の日数は、0 か、数字だけの整数であること。コンパイラは、この項目を整数で書く -/
theorem options_same {t : Json} (hn : Adapter.Dataform.nestedUnsupported t = []) (hd : ∀ d, (bigquery t).get? "partitionExpirationDays" = some (.num d) → d ≠ "0" → daysText d = true) :
    options t = (Adapter.Dataform.writtenOptions t).map (fun o => o.1 ++ "=" ++ o.2) ∧ ∀ o ∈ Adapter.Dataform.writtenOptions t, Shut o.1.toList ∧ o.1 ≠ "" ∧ Shut o.2.toList := by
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
        have h5 : Adapter.classify (Adapter.Dataform.optionsOf t) "bigquery.additionalOptions." o = [] := by
          unfold Adapter.classifyAt at h1
          rw [e] at h1
          cases o with
          | obj fs => exact h1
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
  have hpos : ∀ {d : String}, daysText d = true → Adapter.positiveText d = true ∧ Shut d.toList := by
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
    refine ⟨?_, word_shut hname⟩
    unfold Adapter.positiveText
    rw [hd1 _ hb, hd1 _ (fun c hc => hb c (List.mem_reverse.1 hc)), List.reverse_reverse]
    have h3 : d.toList.filter (· == '.') = [] := List.filter_eq_nil_iff.2 fun c hc e => by
      have := h1 c hc
      rw [beq_iff_eq.1 e] at this
      exact absurd this (by decide)
    simp only [h3, List.length_nil, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨⟨fun c hc => by simp [h1 c hc], by omega⟩, x, hx, h1 x hx, h2⟩
  constructor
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
            · simp [h1, (hpos (hd d e h1)).1]
          | _ => rfl
      · unfold flag
        cases ((bigquery t).get? "requirePartitionFilter").bind Json.bool? with
        | none => rfl
        | some b => cases b <;> rfl
  · intro o ho
    unfold Adapter.Dataform.writtenOptions at ho
    rw [eb] at ho
    erw [hw] at ho
    rcases List.mem_append.1 ho with ho | ho
    · split at ho
      · rcases List.mem_append.1 ho with ho | ho
        · split at ho
          · split at ho
            · cases List.mem_singleton.1 ho
              have hget := ‹(bigquery t).get? "partitionExpirationDays" = some (Json.num _)›
              have hp1 := ‹Adapter.positiveText _ = true›
              refine ⟨shut_const (a := "partition_expiration_days") (by decide +kernel), by simp, (hpos (hd _ hget fun e => ?_)).2⟩
              rw [e] at hp1
              exact absurd hp1 (by decide +kernel)
            · cases ho
          · cases ho
        · split at ho
          · cases List.mem_singleton.1 ho
            exact ⟨by unfold Shut; decide +kernel, by decide, by unfold Shut; decide +kernel⟩
          · cases ho
      · cases ho
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 ho
      obtain ⟨v, e, h1, h2⟩ := hq kv hkv
      have key : ∀ x ∈ Adapter.optionKinds, isSealed (lex x.1.toList) = true ∧ x.1 ≠ "" := by decide +kernel
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h1
      obtain ⟨a, b, e3, -⟩ := List.lookup_eq_some_iff.1 hk
      have := key (kv.1, k) (by rw [e3]; simp)
      exact ⟨this.1, this.2, by rw [e]; exact alone_shut (Adapter.option_fits_alone h2)⟩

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

theorem shut_clauses {t : Json} (hs : Laid t) : Shut (clauses t).toList ∧ ((clauses t).toList = [] ∨ (clauses t).toList.getLast? = some ' ') := by
  have h1 : ∀ {a x : String}, isSealed (lex a.toList) = true ∧ a.toList.getLast?.any closes = true → Shut x.toList → Shut (a ++ x ++ " ").toList ∧ (a ++ x ++ " ").toList.getLast? = some ' ' := by
    intro a x ha hx
    rw [String.toList_append, String.toList_append]
    exact ⟨Shut.before (Shut.after ha.1 hx ha.2) (by unfold Shut; decide +kernel) (by decide +kernel), last_append rfl⟩
  have h0 : Shut "".toList := by unfold Shut; decide +kernel
  have hp : Shut (if text (bigquery t) "partitionBy" = "" then "" else "partition by " ++ text (bigquery t) "partitionBy" ++ " ").toList ∧
      ((if text (bigquery t) "partitionBy" = "" then "" else "partition by " ++ text (bigquery t) "partitionBy" ++ " ").toList = [] ∨
        (if text (bigquery t) "partitionBy" = "" then "" else "partition by " ++ text (bigquery t) "partitionBy" ++ " ").toList.getLast? = some ' ') := by
    split
    · exact ⟨h0, .inl rfl⟩
    · exact ⟨(h1 (by decide +kernel) hs.part).1, .inr (h1 (by decide +kernel) hs.part).2⟩
  have hc : Shut (if texts (bigquery t) "clusterBy" = [] then "" else "cluster by " ++ ", ".intercalate (texts (bigquery t) "clusterBy") ++ " ").toList ∧
      ((if texts (bigquery t) "clusterBy" = [] then "" else "cluster by " ++ ", ".intercalate (texts (bigquery t) "clusterBy") ++ " ").toList = [] ∨
        (if texts (bigquery t) "clusterBy" = [] then "" else "cluster by " ++ ", ".intercalate (texts (bigquery t) "clusterBy") ++ " ").toList.getLast? = some ' ') := by
    split
    · exact ⟨h0, .inl rfl⟩
    · have hj : Shut (", ".intercalate (texts (bigquery t) "clusterBy")).toList := by
        rw [String.toList_intercalate]
        refine shut_join (by decide) (by unfold Shut; decide +kernel) (fun b => meets_closed (c := ' ') (by decide) (by decide)) (fun a b => meets_stop fun d hd => by cases hd; decide +kernel) fun x hx => ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact hs.cluster c hc
      exact ⟨(h1 (by decide +kernel) hj).1, .inr (h1 (by decide +kernel) hj).2⟩
  unfold clauses
  rw [String.toList_append]
  refine ⟨?_, ?_⟩
  · rcases hp.2 with e | e
    · rw [e]; exact hc.1
    · exact Shut.after hp.1 hc.1 (by rw [e]; rfl)
  · rcases hc.2 with e | e
    · rw [e, List.append_nil]; exact hp.2
    · exact .inr (last_append e)

/-- 意味: 語を大文字にした部分の並び。SQL の語は、大文字と小文字を区別しない。引用符や逆引用符の中は、そのまま。 -/
def upper (ps : List Piece) : List Piece := ps.map fun p => if p.kind == .word then ⟨p.kind, p.chars.map Char.toUpper⟩ else p

/-- 意味: 文字列の、空白と注釈のほかの部分の並び。語は大文字にする。 -/
def folded (s : String) : List Piece := upper (code s)

theorem code_append {a b : String} (ha : Shut a.toList) (h : Meets a.toList b.toList) : code (a ++ b) = code a ++ code b := by
  unfold code
  rw [String.toList_append, shut_lex ha h, solid_append]

theorem folded_append {a b : String} (ha : Shut a.toList) (h : Meets a.toList b.toList) : folded (a ++ b) = folded a ++ folded b := by
  unfold folded upper
  rw [code_append ha h, List.map_append]

/-- The settings between the parentheses, written with and without white space. -/
theorem listed_options : ∀ {os : List (String × String)}, (∀ o ∈ os, Shut o.1.toList ∧ o.1 ≠ "" ∧ Shut o.2.toList) →
    Shut (",".intercalate (os.map fun o => o.1 ++ "=" ++ o.2)).toList ∧ Shut (", ".intercalate (os.map fun o => o.1 ++ " = " ++ o.2)).toList ∧
      code (",".intercalate (os.map fun o => o.1 ++ "=" ++ o.2)) = code (", ".intercalate (os.map fun o => o.1 ++ " = " ++ o.2)) := by
  have one : ∀ {o : String × String}, Shut o.1.toList → Shut o.2.toList → Shut (o.1 ++ "=" ++ o.2).toList ∧ Shut (o.1 ++ " = " ++ o.2).toList ∧ code (o.1 ++ "=" ++ o.2) = code (o.1 ++ " = " ++ o.2) := by
    intro o h1 h2
    have a1 : Shut (o.1 ++ "=").toList := by rw [String.toList_append]; exact Shut.before h1 (by unfold Shut; decide +kernel) (by decide +kernel)
    have a2 : Shut (o.1 ++ " = ").toList := by rw [String.toList_append]; exact Shut.before h1 (by unfold Shut; decide +kernel) (by decide +kernel)
    have l1 : (o.1 ++ "=").toList.getLast? = some '=' := by rw [String.toList_append]; exact last_append rfl
    have l2 : (o.1 ++ " = ").toList.getLast? = some ' ' := by rw [String.toList_append]; exact last_append rfl
    refine ⟨by rw [String.toList_append]; exact Shut.after a1 h2 (by rw [l1]; rfl), by rw [String.toList_append]; exact Shut.after a2 h2 (by rw [l2]; rfl), ?_⟩
    rw [code_append a1 (meets_closed l1 (by decide)), code_append a2 (meets_closed l2 (by decide)), code_append h1 (meets_stop fun d hd => by cases hd; decide +kernel),
      code_append h1 (meets_stop fun d hd => by cases hd; decide +kernel), show code "=" = code " = " by decide +kernel]
  intro os
  induction os with
  | nil => exact fun _ => ⟨by unfold Shut; decide +kernel, by unfold Shut; decide +kernel, rfl⟩
  | cons o os ih =>
    intro h
    obtain ⟨h1, -, h2⟩ := h o (by simp)
    obtain ⟨b1, b2, b3⟩ := one h1 h2
    cases os with
    | nil =>
      have e : ∀ sep x : String, sep.intercalate [x] = x := fun sep x => by apply String.toList_inj.1; simp
      simp only [List.map_cons, List.map_nil, e]
      exact ⟨b1, b2, b3⟩
    | cons o' os =>
      obtain ⟨c1, c2, c3⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have e : ∀ (sep : String) (f : String × String → String), sep.intercalate ((o :: o' :: os).map f) = f o ++ sep ++ sep.intercalate ((o' :: os).map f) := by
        intro sep f
        apply String.toList_inj.1
        simp [List.intercalate]
      rw [e, e]
      have a1 : Shut (o.1 ++ "=" ++ o.2 ++ ",").toList := by rw [String.toList_append]; exact Shut.before b1 (by unfold Shut; decide +kernel) (by decide +kernel)
      have a2 : Shut (o.1 ++ " = " ++ o.2 ++ ", ").toList := by rw [String.toList_append]; exact Shut.before b2 (by unfold Shut; decide +kernel) (by decide +kernel)
      have l1 : (o.1 ++ "=" ++ o.2 ++ ",").toList.getLast? = some ',' := by rw [String.toList_append]; exact last_append rfl
      have l2 : (o.1 ++ " = " ++ o.2 ++ ", ").toList.getLast? = some ' ' := by rw [String.toList_append]; exact last_append rfl
      refine ⟨by rw [String.toList_append]; exact Shut.after a1 c1 (by rw [l1]; rfl), by rw [String.toList_append]; exact Shut.after a2 c2 (by rw [l2]; rfl), ?_⟩
      rw [code_append a1 (meets_closed l1 (by decide)), code_append a2 (meets_closed l2 (by decide)), code_append b1 (meets_stop fun d hd => by cases hd; decide +kernel),
        code_append b2 (meets_stop fun d hd => by cases hd; decide +kernel), b3, c3, show code "," = code ", " by decide +kernel]

theorem assoc (a b c : String) : a ++ b ++ c = a ++ (b ++ c) := String.append_assoc

/-- 意味: ツールが作る文の、作るものの種類の語。 -/
def kindWords (t : Json) (kind : String) : String := (if flag t "materialized" then "materialized " else "") ++ kind

/-- 題名: 作り直す文は、ツールの送るものと、作るものの種類の語も含めて、空白と、語の大文字と小文字のほかは同じである

ツールの送る文と、ここに書いた文は、クエリを、どちらも、書かれたままの文字列で含む。

変数:
* `t` — 断る理由の無い、`tables` の要素
* `kind` — 作るものの種類。`table` か `view`
* `name` — 引用符で囲んだ名前 -/
theorem creating_alike {t : Json} {kind name : String} (hs : Laid t) (hname : Shut name.toList) (hkind : kind = "table" ∨ kind = "view") (hv : Adapter.Dataform.valueProblems t = [])
    (hn : Adapter.Dataform.nestedUnsupported t = []) (hd : ∀ d, (bigquery t).get? "partitionExpirationDays" = some (.num d) → d ≠ "0" → daysText d = true) :
    folded (creating t kind name) =
      folded ("create or replace " ++ kindWords t kind ++ " " ++ name ++ Adapter.Dataform.clausesOf t ++ Adapter.optionsText (Adapter.Dataform.writtenOptions t) ++ " as " ++ text t "query") := by
  obtain ⟨ho, hshut⟩ := options_same hn hd
  have hc := clauses_written hv
  obtain ⟨k1, k2⟩ := shut_clauses hs
  let a := "create or replace " ++ kindWords t kind ++ " " ++ name ++ " " ++ clauses t
  have hk : Shut ("create or replace " ++ kindWords t kind ++ " ").toList ∧ ("create or replace " ++ kindWords t kind ++ " ").toList.getLast? = some ' ' := by
    unfold kindWords Shut
    rcases hkind with rfl | rfl <;> cases flag t "materialized" <;> decide +kernel
  have hb : Shut ("create or replace " ++ kindWords t kind ++ " " ++ name ++ " ").toList := by
    rw [String.toList_append, String.toList_append]
    exact Shut.before (Shut.after hk.1 hname (by rw [hk.2]; rfl)) (by unfold Shut; decide +kernel) (by decide +kernel)
  have hbl : ("create or replace " ++ kindWords t kind ++ " " ++ name ++ " ").toList.getLast? = some ' ' := by rw [String.toList_append]; exact last_append rfl
  have ha : Shut a.toList := by
    show Shut ("create or replace " ++ kindWords t kind ++ " " ++ name ++ " " ++ clauses t).toList
    rw [String.toList_append]; exact Shut.after hb k1 (by rw [hbl]; rfl)
  have hal : a.toList.getLast? = some ' ' := by
    show ("create or replace " ++ kindWords t kind ++ " " ++ name ++ " " ++ clauses t).toList.getLast? = _
    rw [String.toList_append]
    rcases k2 with e | e
    · rw [e, List.append_nil]; exact hbl
    · exact last_append e
  have hw : ∀ x : String, "create or replace " ++ kindWords t kind ++ " " ++ name ++ Adapter.Dataform.clausesOf t ++ " " ++ x = a ++ x := by
    intro x
    show _ = "create or replace " ++ kindWords t kind ++ " " ++ name ++ " " ++ clauses t ++ x
    simp only [String.append_assoc] at hc ⊢
    rw [← assoc (Adapter.Dataform.clausesOf t), hc, assoc]
  have hsent : creating t kind name = a ++ (if options t = [] then "" else "OPTIONS(" ++ ",".intercalate (options t) ++ ")") ++ "as " ++ text t "query" := by
    show _ = "create or replace " ++ kindWords t kind ++ " " ++ name ++ " " ++ clauses t ++ _ ++ _ ++ _
    unfold creating head kindWords clauses
    simp only [String.append_assoc]
  rw [hsent, ho]
  unfold Adapter.optionsText
  cases e : Adapter.Dataform.writtenOptions t with
  | nil =>
    simp only [List.map_nil, ite_true, List.isEmpty_nil, String.append_empty]
    rw [show (" as " : String) = " " ++ "as " from rfl, ← assoc _ " ", hw]
  | cons o os =>
    rw [← e]
    have hne : Adapter.Dataform.writtenOptions t ≠ [] := by rw [e]; simp
    rw [ite_eq_right (by simpa using hne), ite_eq_right (by simpa using hne)]
    obtain ⟨c1, c2, c3⟩ := listed_options hshut
    have hw2 : ∀ x y : String, "create or replace " ++ kindWords t kind ++ " " ++ name ++ Adapter.Dataform.clausesOf t ++ (" options (" ++ x ++ ")") ++ " as " ++ y =
        a ++ ("options (" ++ (x ++ (") as " ++ y))) := by
      intro x y
      rw [← hw]
      have e1 : (" options (" : String) = " " ++ "options (" := rfl
      have e2 : (") as " : String) = ")" ++ " as " := rfl
      rw [e1, e2]
      simp only [String.append_assoc]
    rw [hw2]
    have hs2 : ∀ x y : String, a ++ ("OPTIONS(" ++ x ++ ")") ++ "as " ++ y = a ++ ("OPTIONS(" ++ (x ++ (")as " ++ y))) := by
      intro x y
      have e2 : (")as " : String) = ")" ++ "as " := rfl
      rw [e2]
      simp only [String.append_assoc]
    rw [hs2]
    have m1 : ∀ {x : String} (y : String), Shut x.toList → folded (x ++ (")as " ++ y)) = folded x ++ (folded ")as " ++ folded y) := by
      intro x y hx
      rw [folded_append hx (meets_stop fun d hd => by rw [String.toList_append] at hd; cases hd; decide +kernel), folded_append (by unfold Shut; decide +kernel) (meets_closed (c := ' ') (by decide +kernel) (by decide))]
    have m2 : ∀ {x : String} (y : String), Shut x.toList → folded (x ++ (") as " ++ y)) = folded x ++ (folded ") as " ++ folded y) := by
      intro x y hx
      rw [folded_append hx (meets_stop fun d hd => by rw [String.toList_append] at hd; cases hd; decide +kernel), folded_append (by unfold Shut; decide +kernel) (meets_closed (c := ' ') (by decide +kernel) (by decide))]
    rw [folded_append ha (meets_closed hal (by decide)), folded_append ha (meets_closed hal (by decide)),
      folded_append (a := "OPTIONS(") (by unfold Shut; decide +kernel) (meets_closed (c := '(') (by decide +kernel) (by decide)),
      folded_append (a := "options (") (by unfold Shut; decide +kernel) (meets_closed (c := '(') (by decide +kernel) (by decide)), m1 _ c1, m2 _ c2,
      show folded "OPTIONS(" = folded "options (" by decide +kernel, show folded ")as " = folded ") as " by decide +kernel]
    unfold folded at *
    rw [c3]

/-! ## The texts of an accepted entry are closed

The clauses of a table are accepted only in fixed forms (`clauseWords`), none of which opens a quotation or a comment. -/

/-- 意味: 語の並びに、`-` が 2 つ続かないこと。 -/
def noDash : List String → Bool
  | a :: b :: r => !(a == "-" && b == "-") && noDash (b :: r)
  | _ => true

theorem noDash_tail {x : String} {ws : List String} (h : noDash (x :: ws) = true) : noDash ws = true := by
  cases ws with
  | nil => rfl
  | cons y r => simp only [noDash, Bool.and_eq_true] at h; exact h.2

theorem noDash_with {w : List Char} {ws : List String} (h : noDash (Adapter.withWord w ws) = true) : noDash ws = true := by
  unfold Adapter.withWord at h
  split at h
  · exact h
  · exact noDash_tail h

theorem shut_first {c : Char} {r : List Char} {k : Kind} {n : Nat} (h : first (c :: r) = (k, n)) (hk : k ≠ .broken ∧ k ≠ .comment) (hr : Shut ((c :: r).drop n)) : Shut (c :: r) := by
  unfold Shut at *
  rw [lex_cons, h]
  simp only [isSealed, isOpen, Bool.and_eq_true, Bool.not_eq_true', List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.getLast?_cons] at hr ⊢
  refine ⟨⟨hk.1, hr.1⟩, ?_⟩
  cases e : (lex ((c :: r).drop n)).getLast? with
  | none => simp [hk.2]
  | some p => rw [e] at hr; simpa using hr.2

theorem first_sign {c : Char} {r : List Char} (h1 : isBlank c = false) (h2 : isNameChar c = false) (h3 : (c == '#' || ['-', '-'].isPrefixOf (c :: r)) = false) (h4 : c ≠ '/') (h5 : (c == '\'' || c == '"') = false) :
    first (c :: r) = if c == '`' then (match closeAt '`' false 1 r with | some n => (.name, n) | none => (.broken, (c :: r).length)) else (.sign, 1) := by
  have h6 : ['/', '*'].isPrefixOf (c :: r) = false := by
    show ('/' == c && _) = false
    rw [beq_eq_false_iff_ne.2 (Ne.symm h4)]; rfl
  simp only [first, h1, h2, h3, h5, h6, Bool.false_eq_true, ite_false]
  rfl

theorem words_run : ∀ {cs w : List Char} {ws : List String}, Adapter.clauseWords false w cs = some ws → ∃ w', Adapter.clauseWords false w' (cs.dropWhile isNameChar) = some ws
  | [], w, _, h => ⟨w, h⟩
  | c :: r, w, ws, h => by
    by_cases hc : isNameChar c = true
    · rw [List.dropWhile_cons, ite_eq_left hc]
      refine words_run (w := c :: w) ?_
      rw [Adapter.clauseWords, ite_eq_right (by decide), ite_eq_left (show (c.isAlphanum || c == '_') = true from hc)] at h
      exact h
    · rw [List.dropWhile_cons, ite_eq_right hc]; exact ⟨w, h⟩

theorem words_quoted : ∀ {r w : List Char} {ws : List String} (m : Nat), Adapter.clauseWords true w r = some ws →
    ∃ n, closeAt '`' false m r = some (m + n) ∧ ∃ ws' x, Adapter.clauseWords false [] (r.drop n) = some ws' ∧ ws = x :: ws'
  | [], _, _, _, h => by simp [Adapter.clauseWords] at h
  | c :: r, w, ws, m, h => by
    rw [Adapter.clauseWords, ite_eq_left rfl] at h
    split at h
    · rename_i hc
      split at h
      · cases h
      · obtain ⟨ws', h1, h2⟩ := Option.map_eq_some_iff.1 h
        have hc : c = '`' := by simpa using hc
        subst hc
        exact ⟨1, by rw [closeAt_plain (by decide)]; rfl, ws', _, h1, h2.symm⟩
    · rename_i hc
      split at h
      · cases h
      · rename_i hq
        obtain ⟨n, h1, h2⟩ := words_quoted (m + 1) h
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hq
        have hs : c ≠ '\\' := by rintro rfl; revert hq; decide
        have hb : isBreak c = false := by
          cases e : isBreak c with
          | false => rfl
          | true =>
            simp only [isBreak, Bool.or_eq_true, beq_iff_eq] at e
            rcases e with rfl | rfl <;> revert hq <;> decide
        refine ⟨n + 1, ?_, by simpa using h2⟩
        rw [closeAt_plain hs, ite_eq_right (by decide), ite_eq_right hc, ite_eq_right (by simp [hb]), h1]
        congr 1; omega

theorem words_shut : ∀ (k : Nat) {cs w : List Char} {ws : List String}, cs.length ≤ k → Adapter.clauseWords false w cs = some ws → noDash ws = true → Shut cs
  | _, [], _, _, _, _, _ => by unfold Shut; decide +kernel
  | 0, _ :: _, _, _, h, _, _ => by simp at h
  | k + 1, c :: r, w, ws, hk, h, hd => by
    have hl : ∀ n, 0 < n → ((c :: r).drop n).length ≤ k := fun n hn => by simp only [List.length_drop, List.length_cons] at hk ⊢; omega
    by_cases hn : isNameChar c = true
    · have hb : isBlank c = false := by
        have key : ∀ d ∈ blanks, isNameChar d = false := by decide +kernel
        cases e : isBlank c with
        | false => rfl
        | true => exact absurd hn (by rw [key c (by simpa [isBlank] using e)]; decide)
      obtain ⟨w', h'⟩ := words_run h
      have hdrop : (c :: r).drop ((c :: r).takeWhile isNameChar).length = (c :: r).dropWhile isNameChar := by
        have gen : ∀ l : List Char, l.drop (l.takeWhile isNameChar).length = l.dropWhile isNameChar := by
          intro l
          induction l with
          | nil => rfl
          | cons d l ih => by_cases hd : isNameChar d = true <;> simp [hd, ih]
        exact gen _
      have hf : first (c :: r) = (.word, ((c :: r).takeWhile isNameChar).length) := by
        rw [first_word hb hn, hdrop]
        refine ite_eq_right ?_
        cases e : (c :: r).dropWhile isNameChar with
        | nil => simp
        | cons d r' =>
          rw [e] at h'
          have : d ≠ '\'' ∧ d ≠ '"' := by
            constructor <;> rintro rfl <;> revert h' <;> rw [Adapter.clauseWords] <;> simp <;> decide
          simp [this.1, this.2]
      refine shut_first hf ⟨by decide, by decide⟩ ?_
      rw [hdrop]
      refine words_shut k ?_ h' hd
      rw [← hdrop]; exact hl _ (by rw [List.takeWhile_cons, ite_eq_left hn]; simp)
    · have hn' : (c.isAlphanum || c == '_') = false := by simpa [isNameChar] using hn
      rw [Adapter.clauseWords, ite_eq_right (by decide), ite_eq_right (by simp [hn'])] at h
      split at h
      · rename_i hw
        obtain ⟨ws', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have hb : isBlank c = true := by
          simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at hw
          rcases hw with ((rfl | rfl) | rfl) | rfl <;> decide +kernel
        exact shut_first (k := .blank) (n := 1) (by simp [first, hb]) ⟨by decide, by decide⟩ (words_shut k (hl 1 (by omega)) h1 (noDash_with hd))
      · split at h
        · rename_i hc
          have hc : c = '`' := by simpa using hc
          subst hc
          split at h
          · obtain ⟨n, h1, ws', x, h2, rfl⟩ := words_quoted 1 h
            have hf : first ('`' :: r) = (.name, 1 + n) := by
              rw [first_sign (by decide +kernel) (by decide) rfl (by decide) (by decide), ite_eq_left (by decide), h1]
            refine shut_first hf ⟨by decide, by decide⟩ ?_
            refine words_shut k (hl _ (by omega)) (w := []) (ws := ws') ?_ (noDash_tail hd)
            rw [Nat.add_comm, List.drop_succ_cons]; exact h2
          · cases h
        · split at h
          · rename_i hc
            obtain ⟨ws', h1, rfl⟩ := Option.map_eq_some_iff.1 h
            have hd1 := noDash_with hd
            have hf : first (c :: r) = (.sign, 1) := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hc
              rcases hc with ((rfl | rfl) | rfl) | rfl
              iterate 3
                exact (first_sign (by decide +kernel) (by decide) rfl (by decide) (by decide)).trans (ite_eq_right (by decide))
              · have hne : r.head? ≠ some '-' := by
                  intro e
                  cases r with
                  | nil => cases e
                  | cons d r' =>
                    simp only [List.head?_cons, Option.some.injEq] at e
                    subst e
                    rw [Adapter.clauseWords, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h1
                    obtain ⟨ws2, -, rfl⟩ := Option.map_eq_some_iff.1 h1
                    simp [Adapter.withWord, noDash] at hd1
                have h2 : ['-', '-'].isPrefixOf ('-' :: r) = false := by
                  cases r with
                  | nil => rfl
                  | cons d r' => 
                    simp only [List.head?_cons, ne_eq, Option.some.injEq] at hne
                    show ('-' == '-' && ('-' == d && _)) = false
                    rw [beq_eq_false_iff_ne.2 (Ne.symm hne)]; rfl
                exact (first_sign (by decide +kernel) (by decide) (by rw [h2]; rfl) (by decide) (by decide)).trans (ite_eq_right (by decide))
            exact shut_first hf ⟨by decide, by decide⟩ (words_shut k (hl 1 (by omega)) h1 (noDash_tail hd1))
          · cases h

theorem range_dash : ∀ {ws : List String}, (∀ y ∈ Adapter.Dataform.signedWords ws, Adapter.Dataform.isInteger y = true ∨ y = "," ∨ y = ")") → noDash ws = true
  | [], _ => rfl
  | [_], _ => rfl
  | w :: n :: r, h => by
    have hm : Adapter.Dataform.isInteger "--" = false := by decide +kernel
    by_cases hw : w = "-"
    · subst hw
      rw [Adapter.Dataform.signedWords] at h
      have hn : n ≠ "-" := by
        rintro rfl
        rcases h _ (List.mem_cons_self ..) with e | e | e
        · rw [show ("-" ++ "-" : String) = "--" from rfl, hm] at e; cases e
        · exact absurd e (by decide)
        · exact absurd e (by decide)
      have ih := range_dash (ws := r) fun y hy => h y (List.mem_cons_of_mem _ hy)
      cases r with
      | nil => simp [noDash, hn]
      | cons x r => simp only [noDash, Bool.and_eq_true] at ih ⊢; simp [hn, ih]
    · rw [Adapter.Dataform.signedWords.eq_2 _ _ (fun _ _ e => absurd e hw)] at h
      have ih := range_dash (ws := n :: r) fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp [noDash, hw, ih]

theorem column_dash {c : String} (h : (Adapter.clauseColumn c).isSome = true) : c ≠ "-" := by
  rintro rfl; revert h; decide +kernel

theorem names_dash : ∀ {ws ns : List String}, Adapter.namesInWords ws = some ns → noDash ws = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | c :: x :: r, ns, h => by
    unfold Adapter.namesInWords at h
    split at h
    · cases ‹c :: x :: r = [_]›
    · rename_i e
      cases e
      obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ms, h3, -⟩ := Option.map_eq_some_iff.1 h2
      have ih := names_dash h3
      have : noDash ("," :: r) = true := by cases r <;> simp [noDash] at ih ⊢; exact ih
      simp only [noDash, this, Bool.and_true, Bool.not_eq_true', Bool.and_eq_false_iff]
      exact .inr (by decide)
    · cases h

theorem partition_dash {s : String} (h : (Adapter.Dataform.partitionColumn s).isSome = true) : ∃ ws, Adapter.clauseWords false [] s.toList = some ws ∧ noDash ws = true := by
  unfold Adapter.Dataform.partitionColumn Adapter.Dataform.partitionBy? at h
  dsimp only at h
  split at h
  · rename_i c e; exact ⟨_, e, rfl⟩
  · rename_i f c e; exact ⟨_, e, by simp [noDash]⟩
  · rename_i f c u e; exact ⟨_, e, by simp [noDash]⟩
  · rename_i f c g rest e
    refine ⟨_, e, ?_⟩
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hr : noDash rest = true := by
        refine range_dash fun y hy => ?_
        have h1 := hc.2
        unfold Adapter.Dataform.isRange at h1
        split at h1
        · rename_i e1
          rw [e1] at hy
          simp only [Bool.and_eq_true] at h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [h1]
        · rename_i e1
          rw [e1] at hy
          simp only [Bool.and_eq_true] at h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h1]
        · cases h1
      have h2 : noDash ("(" :: rest) = true := by cases rest <;> simp [noDash] at hr ⊢; exact hr
      simp [noDash, h2]
    · cases h
  · cases h

/-- 題名: 断る理由の無い要素では、分割の式とクラスタ化の列は、続く文字列を注釈や引用符の中に入れない -/
theorem laid_accepted {t : Json} (h : Adapter.Dataform.TextsAlone t) : Laid t := by
  obtain ⟨-, h1, h2, -⟩ := h
  refine ⟨?_, fun c hc => ?_⟩
  · unfold text
    cases e : (bigquery t).getStr? "partitionBy" with
    | none => unfold Shut; decide +kernel
    | some s =>
      by_cases h0 : s = ""
      · subst h0; unfold Shut; decide +kernel
      · obtain ⟨ws, h3, h4⟩ := partition_dash (h1 s e h0)
        exact words_shut _ (Nat.le_refl _) h3 h4
  · obtain ⟨ns, h3⟩ := Option.isSome_iff_exists.1 (h2 c hc)
    obtain ⟨ws, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    exact words_shut _ (Nat.le_refl _) h4 (names_dash h5)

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

/-- 題名: 断る理由の無い増分テーブルの要素では、更新の宣言の文字列は、続く文字列を注釈や引用符の中に入れない -/
theorem settled_accepted {t : Json} (h : Adapter.Dataform.TextsAlone t) (hk : Adapter.Dataform.kindOf t = .incremental) (hv : Adapter.Dataform.valueProblems t = []) : Settled t := by
  refine { laid_accepted h with keys := fun k hk1 => ?_, narrow := fun h0 => ?_, blank := (blank_alike hv).1 }
  · refine alone_shut (h.1 ("uniqueKey", k) ?_)
    unfold Adapter.Dataform.writtenTexts
    rw [ite_eq_left hk]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    unfold texts at hk1
    cases e : t.get? "uniqueKey" with
    | none => rw [e] at hk1; cases hk1
    | some j =>
      rw [e] at hk1
      cases j with
      | arr xs =>
        cases e2 : (Json.arr xs).strs? with
        | none => simp [e2] at hk1
        | some ns =>
          simp only [Option.bind_some, e2, Option.getD_some] at hk1
          simp only [Adapter.DeclaredKey.ofJson, e2]
          exact List.mem_map_of_mem hk1
      | _ => cases hk1
  · unfold text at h0 ⊢
    cases e : (bigquery t).getStr? "updatePartitionFilter" with
    | none => rw [e] at h0; exact absurd rfl h0
    | some s =>
      rw [e] at h0
      refine alone_shut (h.1 ("bigquery.updatePartitionFilter", s ++ "\n") ?_)
      unfold Adapter.Dataform.writtenTexts
      rw [ite_eq_left hk]
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨s, ?_, rfl⟩))
      have eb : Adapter.Dataform.bigqueryOf t = bigquery t := rfl
      unfold Adapter.Dataform.nonempty
      rw [eb, e]
      simp only [Option.getD_some] at h0
      simp [Option.filter, h0]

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

/-- 題名: 名前に断る理由の無いアクションでは、ツールの書く名前は、Flowtract が書く名前と同じ文字列で、続く文字列を引用符の中に入れない -/
theorem name_same {t : Json} {name : String} (h : Adapter.Dataform.namePartProblems t = []) (hc : target? t = some name) (hn : (t.get? "target").any fun o => (o.getStr? "name").isSome) :
    name = backquoted (Adapter.Dataform.nameOf t) ∧ Shut name.toList := by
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
    refine ⟨he, ?_⟩
    rw [he, e]
    have e2 : (backquoted (Adapter.qualified (text o "database") (text o "schema") n)).toList = '`' :: ((Adapter.qualified (text o "database") (text o "schema") n).toList ++ ['`']) := by simp [backquoted]
    unfold Shut
    rw [e2, Adapter.lex_name hq []]
    simp [isSealed, isOpen, lex, lexed]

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

theorem Taken.alone {version : String} {t : Json} {v} {name} (h : Taken version t v name) : Adapter.Dataform.TextsAlone t :=
  Adapter.Dataform.texts_alone h.values fun o ho => by
    have h1 := h.nested
    unfold Adapter.Dataform.nestedUnsupported at h1
    have h2 := (List.append_eq_nil_iff.1 h1).2
    rwa [ho] at h2

theorem compiled_mode {t : Json} (h : Adapter.Dataform.isJit t = false) : ¬ ((t.get? "jitCode").isSome ∨ ((t.get? "actionDescriptor").bind (·.getStr? "compilationMode")) = some "ACTION_COMPILATION_MODE_JIT") := by
  unfold Adapter.Dataform.isJit at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  rintro (e | e)
  · rw [h.1] at e; cases e
  · exact h.2 e

/-- 意味: 作るものの種類。ビューとマテリアライズドビューでは `view`、ほかでは `table`。 -/
def madeAs (t : Json) : String := if text t "enumType" = "VIEW" then "view" else "table"

/-- 題名: 対象を作り直す実行では、ツールの送る文は、`preOps`、別の種類のものを消す文、作り直す文、`postOps` の順に並び、通常のテーブルと増分テーブルの作り直す文は、Flowtract の書くものと同じである

「同じ」は、空白と、語の大文字と小文字のほかに違いが無いこと。クエリは、書かれたままの文字列で入る。ビューとマテリアライズドビューでは、作るものの種類の語が違い、論理ビューでは、Flowtract の書く文に設定が無い。
その 2 つのほかに違いが無いことが、`creating_alike` である。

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
      folded (creating t (madeAs t) name) =
        folded ("create or replace " ++ kindWords t (madeAs t) ++ " " ++ name ++ Adapter.Dataform.clausesOf t ++ Adapter.optionsText (Adapter.Dataform.writtenOptions t) ++ " as " ++ text t "query") ∧
      (madeAs t = "table" → flag t "materialized" = false → folded (creating t (madeAs t) name) = folded ((Adapter.Dataform.tableNode t).wholeText (text t "query"))) := by
  obtain ⟨hn1, hn2⟩ := name_same h.names h.target h.named
  have hkind : madeAs t = "table" ∨ madeAs t = "view" := by unfold madeAs; split <;> simp
  have ha := creating_alike (laid_accepted h.alone) hn2 hkind h.values h.nested h.days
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
  · rw [ha]
    have hv : Adapter.Dataform.kindOf t ≠ .view := by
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
    unfold kindWords
    rw [e, hm]
    simp only [Bool.false_eq_true, ite_false, String.append_assoc, String.empty_append]
    rfl

/-- 題名: 既存の増分テーブルを更新する実行では、ツールの送る文は、更新の前の文、更新の文、更新の後の文の順に並び、更新の文は、途中のテーブルの名前をツールの決めるものとすれば、Flowtract の書くものと、空白と注釈のほかは同じである

列を比べる更新（`onSchemaChange` が `IGNORE` でないもの）については、何も述べない。ツールの述べ方が、その場合を述べないとしているからである。

変数:
* `t` — `tables` の、増分テーブルの要素
* `columns` — 既存のテーブルの列
* `d` — 読み取った更新の宣言
* `q` — 更新のクエリ -/
theorem update_agrees {version : String} {t : Json} {v} {name : String} (h : Taken version t v name) (hv : modern v = true) {found : Found} {asked : Asked} (missing : Bool) (suffix : String)
    (hk : Adapter.Dataform.kindOf t = .incremental) {columns : List String} (hu : updated? t asked found = some columns) (hs : text t "onSchemaChange" ∈ ["", "IGNORE"])
    {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d) {q : String} (hq : t.getStr? "incrementalQuery" = some q) (h0 : q ≠ "") (hc : Closed (updating t))
    (hsuffix : Shut ("`staging_table_temp_" ++ suffix ++ "`").toList) :
    ∃ main, ofTable version t found asked missing suffix = .jobs (job (if missing then home? t else none) (texts t "incrementalPreOps") main (texts t "incrementalPostOps")) ∧
      main.map code = (d.statements ⟨(Adapter.Dataform.tableNode t).relation, "`staging_table_temp_" ++ suffix ++ "`", columns, none⟩ q).map code := by
  obtain ⟨hn1, hn2⟩ := name_same h.names h.target h.named
  have hset := settled_accepted h.alone hk h.values
  obtain ⟨hen, hj⟩ := kind_typed hk (en := "INCREMENTAL") (by simp)
  have hr : (Adapter.Dataform.tableNode t).relation = name := hn1.symm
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
  suffices hmain : ∃ main, changing t name suffix columns = some main ∧ main.map code = (d.statements ⟨name, "`staging_table_temp_" ++ suffix ++ "`", columns, none⟩ q).map code by
    obtain ⟨main, h1, h2⟩ := hmain
    refine ⟨main, ?_, by rw [hr]; exact h2⟩
    unfold ofTable
    rw [ite_eq_right (by simp [h.running]), ite_eq_right (compiled_mode hj), h.target, h.version]
    dsimp only
    rw [ite_eq_right (by rw [hen]; decide), ite_eq_right (by rw [hen]; decide), ite_eq_left hen, hu]
    dsimp only
    rw [ite_eq_left hs, h1]
    dsimp only
    rw [ite_eq_left hv]
  have eb : Adapter.Dataform.bigqueryOf t = bigquery t := rfl
  have et : Adapter.Dataform.textsOf (bigquery t) "incrementalPredicates" = texts (bigquery t) "incrementalPredicates" := rfl
  unfold Adapter.Dataform.statementOf Adapter.dataformStatement at hd
  dsimp only at hd
  rw [eb, et, hcmp] at hd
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
      refine ⟨_, by unfold changing; rw [ite_eq_left hst, ite_eq_right hp], ?_⟩
      refine overwriting_alike hset hn2 hsuffix ?_ ?_ rfl q (hsrc rfl)
      · simp [hov]
      · simp [hov]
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
    have hch : changing t name suffix columns = some [if texts t "uniqueKey" = [] then inserting name columns ("(" ++ updating t ++ "\n)" ++ " as insertions") else merging t name columns ("(" ++ updating t ++ "\n)")] := by
      unfold changing
      rw [ite_eq_right hst.1, ite_eq_left hst.2]
    refine ⟨_, hch, ?_⟩
    rcases hkeys _ rfl with ⟨k, r, e1, e2⟩ | ⟨e1, e2⟩
    · rw [e2] at hd
      cases hd
      rw [e1, ite_eq_right (List.cons_ne_nil _ _)]
      let d0 : DataformUpdate :=
        { method := .merge (k :: r)
          condition := Adapter.Dataform.nonempty t "where"
          partitionFilter := Adapter.Dataform.nonempty (bigquery t) "updatePartitionFilter"
          predicates := texts (bigquery t) "incrementalPredicates"
          compared := false }
      have hm := merging_alike (columns := columns) (q := updating t) (d := d0) hset hn2 hc rfl rfl
      rw [e1] at hm
      have hf : (decide (t.getStr? "incrementalStrategy" = some "INSERT_OVERWRITE") || !(Adapter.DeclaredKey.columns (k :: r) == .absent || Adapter.DeclaredKey.columns (k :: r) == .columns [])) = true := by simp
      unfold DataformUpdate.statements
      simp only [hf, ite_true, List.map_cons, List.map_nil]
      rw [hsrc rfl, hm]
      rfl
    · rw [e1, ite_eq_left rfl]
      split at hd
      · rename_i k r e3; exact absurd e3 (e2 k r)
      · cases hd
        unfold DataformUpdate.statements
        simp only [List.map_cons, List.map_nil]
        rw [hsrc rfl, inserting_alike]
        simp only [String.append_assoc]
        rfl

end Flowtract.Whole.Cli
