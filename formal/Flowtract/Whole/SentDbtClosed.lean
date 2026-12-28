import Flowtract.Whole.SentDbtJobs
import Flowtract.Whole.Joined

/-!
# Flowtract.Whole.SentDbtClosed — the texts joined into the statement that makes a table are closed

What Flowtract writes and what dbt sends are the same up to white space only if no part leaves a comment or a quotation mark open. That is no assumption about a model: it follows from the refusals. The parts that come from the settings are
asked as they stand joined (`Adapter.Dbt.joinedProblems`), and the query by `Adapter.Dbt.openQuery`.
-/

namespace Flowtract.Whole.Dbt

open Flowtract.Whole
open Adapter (Json RawNode)
open GoogleSql.Lex (lex isSealed)

/-! ## Joining closed texts -/

/-- 意味: 前の文字列の最後の部分に続けて書いても、別の部分になる文字。 -/
def apartChar (d : Char) : Bool := !GoogleSql.Lex.isNameChar d && d != '\'' && d != '"' && d != '-' && d != '*'

theorem sealed_append {ps qs : List GoogleSql.Lex.Piece} (hp : isSealed ps = true) (hq : isSealed qs = true) : isSealed (ps ++ qs) = true := by
  unfold isSealed GoogleSql.Lex.isOpen at *
  simp only [List.any_append, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at *
  refine ⟨⟨hp.1, hq.1⟩, ?_⟩
  rw [List.getLast?_append]
  cases h : qs.getLast? with
  | none => simpa using hp.2
  | some p => rw [h] at hq; simpa using hq.2

/-- 題名: 閉じた文字列に、名前の一部でも引用符でもない文字で始まる、閉じた文字列を続けたものは、閉じている -/
theorem _root_.Flowtract.Whole.Whole.onto {a b : String} (ha : Whole a) (hb : Whole b) (hd : ∀ d, b.toList.head? = some d → apartChar d = true) : Whole (a ++ b) := by
  unfold Whole at *
  rw [String.toList_append, GoogleSql.Lex.lex_append _ (Nat.le_refl _) ha]
  · exact sealed_append ha hb
  · intro p d _ h
    have := hd d h
    unfold apartChar at this
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at this
    unfold GoogleSql.Lex.Piece.endsBefore
    split <;> simp [this]

/-- 題名: 開く括弧で終わる、閉じた文字列に、閉じた文字列を続けたものは、閉じている -/
theorem Opened.onto {a b : String} (ha : Opened a) (hb : Whole b) : Whole (a ++ b) := by
  unfold Whole at *
  rw [String.toList_append, GoogleSql.Lex.lex_append _ (Nat.le_refl _) ha.1]
  · exact sealed_append ha.1 hb
  · intro p d h _; rw [ha.2] at h; cases h; rfl

theorem Opened.of {a : String} (ha : Whole a) : Opened (a ++ (" " ++ "(")) := by
  refine ⟨Whole.next ha blank_space (by unfold Whole; decide), ?_⟩
  simp only [String.toList_append]
  rw [lex_apart ha blank_space, List.getLast?_append, List.getLast?_append]
  have : (lex "(".toList).getLast? = some ⟨.sign, ['(']⟩ := by decide
  rw [this]; rfl

theorem intercalate_last (a b : String) : ∀ l : List String, ", ".intercalate (l ++ [a ++ b]) = ", ".intercalate (l ++ [a]) ++ b := by
  intro l
  apply String.ext
  simp only [String.toList_append, String.toList_intercalate, List.map_append, List.map_cons, List.map_nil]
  generalize l.map String.toList = m
  induction m with
  | nil => simp [List.intercalate]
  | cons x m ih =>
    cases m with
    | nil => simp [List.intercalate]
    | cons y m => simp only [List.cons_append, List.intercalate, List.intersperse, List.flatten_cons] at ih ⊢; rw [ih]; simp

theorem same_open {a b : String} (h : SameText a b) (hb : Whole b) : Unopened a := by
  have key : ∀ ps : List GoogleSql.Lex.Piece, GoogleSql.Lex.isOpen ps = GoogleSql.Lex.isOpen (ps.filter (!·.isGap)) := by
    intro ps
    unfold GoogleSql.Lex.isOpen
    rw [List.any_filter]
    congr 1; funext p
    cases hk : p.kind <;> simp [GoogleSql.Lex.Piece.isGap, hk]
  have := hb.unopened
  unfold Unopened at *
  rw [key] at this ⊢
  rw [same_parts h]; exact this

/-! ## What the refusals give -/

/-- 題名: 断る理由の無いコンパイル結果のクエリは、`/*` と引用符が閉じている -/
theorem query_closed {what : String} {e : Json} {q : String} (h : Adapter.Dbt.headerProblems what e = []) (hq : e.getStr? "compiled_code" = some q) : Unopened q := by
  unfold Adapter.Dbt.headerProblems at h
  have h := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).2
  unfold Adapter.Dbt.openQuery at h
  rw [hq] at h
  exact unopened_whole (by simpa using h)

/-- 題名: 断る理由の無いモデルでは、設定から組み立てる部分は、どれも引用符と注釈が閉じている -/
theorem joined_closed {ctx : Adapter.Dbt.Context} {e : Json} (hk : Stores e) (h : Adapter.Dbt.settingProblems ctx e = []) : ∀ t ∈ Adapter.Dbt.joinedTexts e, Whole t := by
  unfold Adapter.Dbt.settingProblems at h
  simp only [List.append_eq_nil_iff] at h
  have h : Adapter.Dbt.joinedProblems e = [] := by simp_all
  unfold Adapter.Dbt.joinedProblems at h
  rw [ite_eq_right (by rcases hk with hk | hk <;> rw [hk] <;> decide)] at h
  intro t ht
  have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h) t ht
  simpa [Whole] using this

/-- 題名: クエリを包んだものは、クエリが閉じていれば、閉じている -/
theorem wrapped_closed {c : Option Contract} {q : String} (hc : ∀ x, c = some x → Whole ("select " ++ ", ".intercalate x.selected)) (hq : Unopened q) : Unopened (wrapped c q) := by
  cases c with
  | none => exact hq
  | some x =>
    have h1 : Whole ((q ++ "\n") ++ ") as model_subq") := (core_line hq).1.onto (by unfold Whole; decide) (by intro d h; cases h; decide)
    have h2 := (Whole.next (hc x rfl) blank_line (Whole.next (a := "from (") (by unfold Whole; decide) blank_line h1)).unopened
    have e : wrapped (some x) q = "select " ++ ", ".intercalate x.selected ++ ("\n" ++ ("from (" ++ ("\n" ++ (q ++ "\n" ++ ") as model_subq")))) := by
      apply String.ext; simp [wrapped]
    rw [e]; exact h2

/-- 題名: 閉じた部分から作る、テーブルを作る文は、閉じている -/
theorem creation_closed {s : Settings} {o : List (String × String)} {q : String} (h1 : Whole ("create or replace table " ++ s.this ++ ((s.contract.map fun c => " (" ++ ", ".intercalate c.declared ++ ")").getD "")))
    (h2 : ∀ p ∈ s.partition, Whole p.clause) (h3 : Whole ("cluster by " ++ ", ".intercalate s.cluster)) (h4 : Whole (optionsBody o))
    (hc : ∀ x, s.contract = some x → Whole ("select " ++ ", ".intercalate x.selected)) (hq : Unopened q) : Whole (creation s (Adapter.optionsText o) s.this q) := by
  have hQ := (core_line (wrapped_closed hc hq)).1
  unfold creation
  generalize "create or replace table " ++ s.this ++ ((s.contract.map fun c => " (" ++ ", ".intercalate c.declared ++ ")").getD "") = A at h1
  have hB : Whole (A ++ ((s.partition.map fun p => "\n" ++ p.clause).getD "")) := by
    cases hp : s.partition with
    | none => simpa using h1
    | some p => exact h1.next blank_line (h2 p hp)
  generalize A ++ ((s.partition.map fun p => "\n" ++ p.clause).getD "") = B at hB
  have hC : Whole (B ++ (if s.cluster.isEmpty then "" else "\ncluster by " ++ ", ".intercalate s.cluster)) := by
    split
    · simpa using hB
    · have e : "\ncluster by " ++ ", ".intercalate s.cluster = "\n" ++ ("cluster by " ++ ", ".intercalate s.cluster) := by apply String.ext; simp
      rw [e]; exact hB.next blank_line h3
  generalize B ++ (if s.cluster.isEmpty then "" else "\ncluster by " ++ ", ".intercalate s.cluster) = C at hC
  have hD : Whole (C ++ Adapter.optionsText o) := by
    rw [optionsText_body]
    split
    · simpa using hC
    · exact hC.next blank_space h4
  generalize C ++ Adapter.optionsText o = D at hD
  have h5 : Whole ((wrapped s.contract q ++ "\n") ++ ")") := hQ.onto (by unfold Whole; decide) (by intro d h; cases h; decide)
  have h6 := hD.next blank_line (Whole.next (a := "as (") (by unfold Whole; decide) blank_line h5)
  have e : D ++ "\nas (\n" ++ wrapped s.contract q ++ "\n)" = D ++ ("\n" ++ ("as (" ++ ("\n" ++ (wrapped s.contract q ++ "\n" ++ ")")))) := by apply String.ext; simp
  rw [e]; exact h6

/-- 題名: 契約の列を比べるための組を加えても、`OPTIONS` の句は閉じている

変数:
* `o` — 設定の、名前と値の組
* `cs` — 比べる契約の列
* `q` — クエリ -/
theorem options_closed {o : List (String × String)} {cs : List Adapter.ContractColumn} {q : String}
    (h : Whole ("options (" ++ ", ".intercalate ((o ++ if cs.isEmpty then [] else [("dbt_contract", Adapter.contractTypes cs), ("dbt_query", "(select as struct * from")]).map fun o => o.1 ++ " = " ++ o.2)))
    (hq : Unopened q) : Whole (optionsBody (o ++ Adapter.contractOptions cs q)) := by
  unfold Adapter.contractOptions optionsBody
  cases hc : cs.isEmpty with
  | true =>
    rw [hc] at h
    simp only [ite_true] at h ⊢
    rw [← String.append_assoc]
    exact h.onto (by unfold Whole; decide) (by intro d h; cases h; decide)
  | false =>
    rw [hc] at h
    simp only [Bool.false_eq_true, ite_false, List.map_append, List.map_cons, List.map_nil] at h ⊢
    have h1 : Whole ((q ++ "\n") ++ ")))") := (core_line hq).1.onto (by unfold Whole; decide) (by intro d h; cases h; decide)
    have h2 := (Opened.of h).onto h1
    generalize o.map (fun o => o.1 ++ " = " ++ o.2) = l at h2 ⊢
    have e : ∀ x : String, l ++ [x, "dbt_query" ++ " = " ++ ("(select as struct * from (" ++ q ++ "\n))")] = (l ++ [x]) ++ [("dbt_query" ++ " = " ++ "(select as struct * from") ++ (" (" ++ q ++ "\n))")] := by
      intro x; rw [List.append_assoc]; refine congrArg (l ++ x :: ·) ?_
      refine congrArg (· :: []) ?_
      apply String.ext; simp
    have e' : ∀ x y : String, l ++ [x, y] = (l ++ [x]) ++ [y] := by simp
    rw [e, intercalate_last]
    rw [e'] at h2
    refine (congrArg Whole ?_).mp h2
    apply String.ext; simp

theorem maxPartition_mem {p : Option Adapter.PartitionSpec} {t q x : String} (h : x ∈ (Adapter.maxPartition p t q).toList) : ∃ y ∈ p.toList, x = y.maxDeclaration t := by
  unfold Adapter.maxPartition at h
  split at h
  · cases h
  · cases p with
    | none => cases h
    | some y => exact ⟨y, by simp, by simpa using h⟩

end Flowtract.Whole.Dbt
