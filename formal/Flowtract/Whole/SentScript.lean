import Flowtract.Whole.SentCompared
import Flowtract.Whole.SentJoined
import Flowtract.Whole.SentJobs

/-!
# Flowtract.Whole.SentScript — the whole script of a job, for what the reader accepts

`joined_same` compares the script of the tool with that of Flowtract for texts that are `Closed`. Here that follows from the refusals of the reader, for the texts of the author around a statement (`around_closed`) and for the texts of an operation; and `script_of` puts it beside `creation_jobs`, `update_jobs`
and `compared_jobs`: the job that they say is sent is, as one script, the texts they list as Flowtract joins them.

**A hypothesis, and not derived**: that the statement of the tool in the middle is closed, too (`wholeText`, `oddEnds`, `oddBlank`). It holds the query, names, clauses and conditions of the author; `closed_behind` reduces it to the query and to the words before it.
-/

namespace Flowtract.Whole.Cli

open Adapter (Json scriptText blankText wholeText)
open Adapter.Dataform (kindOf sent oddEnds oddEdge oddBlank openTexts runsOf aroundKeys)
open GoogleSql.Lex (lex isOpen isBlank isSealed)

theorem trims_edge {c : Char} (h : trims c = true) : isBlank c = true ∨ oddEdge c = true := by
  have key : ∀ n ∈ [0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x20, 0xa0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200a, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff],
      isBlank (Char.ofNat n) = true ∨ oddEdge (Char.ofNat n) = true := by decide
  have hn : c.toNat ∈ [0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x20, 0xa0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200a, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff] := by
    simp only [trims, List.contains_cons, List.contains_nil, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true, or_false] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  simpa using key _ hn

/-- What `trim` takes off the front of a text without odd ends is white space of GoogleSQL. -/
theorem front_blank : ∀ {cs : List Char}, (cs.takeWhile fun c => isBlank c || oddEdge c).any oddEdge = false → ∀ c ∈ cs.takeWhile trims, isBlank c = true
  | [], _, c, hc => by simp at hc
  | x :: cs, h, c, hc => by
    by_cases hx : trims x = true
    · have he := trims_edge hx
      have hb : (isBlank x || oddEdge x) = true := by simpa using he
      rw [List.takeWhile_cons, ite_eq_left hb, List.any_cons, Bool.or_eq_false_iff] at h
      rw [List.takeWhile_cons, ite_eq_left hx] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · rcases he with he | he
        · exact he
        · rw [he] at h; exact absurd h.1 (by decide)
      · exact front_blank h.2 c hc
    · rw [List.takeWhile_cons, ite_eq_right hx] at hc; cases hc

theorem takeWhile_part {α : Type} (p : α → Bool) : ∀ {a b : List α}, ∃ t, (a ++ b).takeWhile p = a.takeWhile p ++ t
  | [], _ => ⟨_, rfl⟩
  | x :: a, b => by
    by_cases hx : p x = true
    · obtain ⟨t, ht⟩ := takeWhile_part p (a := a) (b := b)
      exact ⟨t, by simp [hx, ht]⟩
    · exact ⟨[], by simp [hx]⟩

/-- 題名: 引用符と注釈が閉じていて、両端に、ツールだけが空白と数える文字の無い文字列は、ツールがつないでも、Flowtract がつないでも、同じスクリプトになるものである（`Closed`）

変数:
* `s` — ジョブの文字列。例: `insert into t values (1) -- 追加` -/
theorem closed_text {s : String} (hw : wholeText s = true) (hb : oddBlank s = false) (he : oddEnds s = false) : Closed s := by
  simp only [oddEnds, Bool.or_eq_false_iff] at he
  obtain ⟨h1, h2⟩ := he
  have e1 := List.takeWhile_append_dropWhile (p := trims) (l := s.toList)
  have e2 := List.takeWhile_append_dropWhile (p := trims) (l := (s.toList.dropWhile trims).reverse)
  have hu := front_blank h1
  have hv : ∀ c ∈ ((s.toList.dropWhile trims).reverse.takeWhile trims).reverse, isBlank c = true := fun c hc => by
    refine front_blank h2 c ?_
    obtain ⟨t, ht⟩ := takeWhile_part trims (a := (s.toList.dropWhile trims).reverse) (b := (s.toList.takeWhile trims).reverse)
    rw [← List.reverse_append, e1] at ht
    rw [ht]
    exact List.mem_append_left _ (List.mem_reverse.1 hc)
  have e3 : s.toList = s.toList.takeWhile trims ++ ((trimmed s).toList ++ ((s.toList.dropWhile trims).reverse.takeWhile trims).reverse) := by
    have : (trimmed s).toList = ((s.toList.dropWhile trims).reverse.dropWhile trims).reverse := by simp [trimmed]
    rw [this, ← List.reverse_append, e2, List.reverse_reverse, e1]
  have ho : isOpen (lex s.toList) = false := by
    unfold Adapter.wholeText Adapter.lastCode at hw
    cases h : isOpen (lex s.toList) with
    | false => rfl
    | true => simp [h] at hw
  refine ⟨?_, ⟨_, _, e3, hu, hv⟩, ?_⟩
  · refine shut_open (w₀ := ((s.toList.dropWhile trims).reverse.takeWhile trims).reverse) hv (by decide) ?_
    rw [e3, lex_blank hu] at ho
    unfold isOpen at ho ⊢
    rw [List.any_append, Bool.or_eq_false_iff] at ho
    exact ho.2
  · rw [← blank_same hb]
    unfold empty
    constructor
    · intro h
      have h3 : (trimmed s).toList = [] := by rw [h]; rfl
      rw [e3, h3, List.nil_append, List.all_append, Bool.and_eq_true]
      exact ⟨List.all_takeWhile, by rw [List.all_reverse]; exact List.all_takeWhile⟩
    · intro h
      have h4 : s.toList.dropWhile trims = [] := by
        have := List.dropWhile_append_of_pos (p := trims) (l₁ := s.toList) (l₂ := []) (fun c hc => List.all_eq_true.1 h c hc)
        simpa using this
      simp [trimmed, h4]

/-- The texts of the author before and after the statement of the tool. -/
theorem around_closed {t : Json} (hv : Adapter.Dataform.valueProblems t = []) (ho : openTexts (runsOf t) = []) {k : String} (hk : k ∈ ["preOps", "postOps"] ∨ kindOf t = .incremental ∧ k ∈ aroundKeys) :
    ∀ s ∈ sent (texts t k), Closed s := by
  intro s hs
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
  simp only [Adapter.Dataform.valueProblems, List.append_eq_nil_iff] at hv
  have hk' : k ∈ aroundKeys := hk.elim (fun h => by simp only [aroundKeys, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp) (·.2)
  obtain ⟨h3, h4⟩ := Adapter.Dataform.odd_free hv.2.1.2.2.1 hk' h1
  refine closed_text ?_ h3 h4
  have h5 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 ho)
  have key : ∃ role, (role, s) ∈ (runsOf t).sqls := by
    unfold Adapter.Dataform.runsOf Adapter.Runs.sqls
    have hs' : s ∈ sent (Adapter.Dataform.textsOf t k) := hs
    by_cases hi : kindOf t = .incremental
    · rw [ite_eq_left hi]
      simp only [aroundKeys, List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl | rfl
      · exact ⟨.before, List.mem_filterMap.2 ⟨.sql .before s, by simp [Adapter.Dataform.scriptJob, hs'], rfl⟩⟩
      · exact ⟨.after, List.mem_filterMap.2 ⟨.sql .after s, by simp [Adapter.Dataform.scriptJob, hs'], rfl⟩⟩
      · exact ⟨.before, List.mem_filterMap.2 ⟨.sql .before s, by simp [Adapter.Dataform.scriptJob, hs'], rfl⟩⟩
      · exact ⟨.after, List.mem_filterMap.2 ⟨.sql .after s, by simp [Adapter.Dataform.scriptJob, hs'], rfl⟩⟩
    · rw [ite_eq_right hi]
      have hk := hk.resolve_right fun h => hi h.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ⟨.before, List.mem_filterMap.2 ⟨.sql .before s, by simp [Adapter.Dataform.scriptJob, Adapter.Runs.always, hs'], rfl⟩⟩
      · exact ⟨.after, List.mem_filterMap.2 ⟨.sql .after s, by simp [Adapter.Dataform.scriptJob, Adapter.Runs.always, hs'], rfl⟩⟩
  obtain ⟨role, key⟩ := key
  simpa using h5 _ key

/-- 題名: 引用符と注釈の閉じた書き出しの後に、空白を 1 つ置いて続けた文字列は、続けたものが閉じていれば、閉じている

変数:
* `a` — 書き出し。例: ``create or replace table `p.d.t` as``
* `q` — 続けるもの。例: クエリ -/
theorem closed_behind {a q : String} (ha : Whole a) (hq : wholeText q = true) : wholeText (a ++ " " ++ q) = true := by
  have hl : lex (a ++ " " ++ q).toList = lex a.toList ++ (⟨.blank, [' ']⟩ :: lex q.toList) := by
    have h1 : lex (' ' :: q.toList) = ⟨.blank, [' ']⟩ :: lex q.toList := lex_blank (g := [' ']) (b := q.toList) (by decide)
    have h2 : ∀ p d, (lex a.toList).getLast? = some p → (' ' :: q.toList).head? = some d → p.endsBefore d = true := fun p d _ hd => by
      obtain rfl : ' ' = d := by simpa using hd
      exact endsBefore_blank p (by decide)
    rw [← h1, ← GoogleSql.Lex.lex_append (b := ' ' :: q.toList) _ (Nat.le_refl _) ha h2]
    simp [String.toList_append]
  have open_of : ∀ {x : String}, wholeText x = true ↔ isOpen (lex x.toList) = false := fun {x} => by
    unfold Adapter.wholeText Adapter.lastCode
    cases h : isOpen (lex x.toList) <;> simp [h]
  rw [open_of] at hq ⊢
  simp only [Whole, isSealed, Bool.and_eq_true, Bool.not_eq_true'] at ha
  have h1 := ha.1
  rw [hl]
  unfold isOpen at h1 hq ⊢
  rw [List.any_append, List.any_cons, h1, hq]; rfl

/-- 題名: 断る理由の無いテーブルのジョブでは、ツールのつないだスクリプトは、同じ文字列を Flowtract がつないだものと、空白、注釈、空の文のほかは同じである。間の文が閉じていることは、仮定である

`creation_jobs`、`update_jobs`、`compared_jobs` が述べるジョブに使う。`before` と `after` は、その実行で前後に送る文の鍵、`main` は、間の、ツールの文である。

変数:
* `t` — `tables` の要素
* `before`、`after` — 前後の文の書かれる鍵。例: `incrementalPreOps` と `incrementalPostOps`
* `main` — ツールの文。例: ビューを消す文と、テーブルを作り直す文 -/
theorem script_of {t : Json} (hv : Adapter.Dataform.valueProblems t = []) (ho : openTexts (runsOf t) = []) {before after : String}
    (hk : before = "preOps" ∧ after = "postOps" ∨ kindOf t = .incremental ∧ before = "incrementalPreOps" ∧ after = "incrementalPostOps") {main : List String}
    (hm : ∀ s ∈ main, wholeText s = true ∧ oddBlank s = false ∧ oddEnds s = false) :
    SameScript (scriptText (sent (texts t before) ++ main ++ sent (texts t after))) (joined (sent (texts t before) ++ main ++ sent (texts t after))) := by
  have hb : (before ∈ ["preOps", "postOps"] ∨ kindOf t = .incremental ∧ before ∈ aroundKeys) ∧ (after ∈ ["preOps", "postOps"] ∨ kindOf t = .incremental ∧ after ∈ aroundKeys) := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨hi, rfl, rfl⟩
    · exact ⟨.inl (by simp), .inl (by simp)⟩
    · exact ⟨.inr ⟨hi, by simp [aroundKeys]⟩, .inr ⟨hi, by simp [aroundKeys]⟩⟩
  refine joined_same fun s hs => ?_
  rcases List.mem_append.1 hs with hs | hs
  · rcases List.mem_append.1 hs with hs | hs
    · exact around_closed hv ho hb.1 s hs
    · obtain ⟨h1, h2, h3⟩ := hm s hs; exact closed_text h1 h2 h3
  · exact around_closed hv ho hb.2 s hs

/-- 題名: 断る理由の無い操作では、Flowtract の書くジョブは、ツールのつないだスクリプトと、空白、注釈、空の文のほかは同じである

変数:
* `a` — `operations` の要素 -/
theorem operation_script {a : Json} (h : (Adapter.Dataform.operationNode a).declaredUnsupported = []) : SameScript (scriptText (sent (texts a "queries"))) (joined (sent (texts a "queries"))) := by
  have h' : (_ ++ _ ++ openTexts (Adapter.Runs.always (if ((sent (Adapter.Dataform.textsOf a "queries")).map (Adapter.Piece.sql .operation)).isEmpty then [] else [(sent (Adapter.Dataform.textsOf a "queries")).map (Adapter.Piece.sql .operation)])) ++
    _ ++ _ ++ Adapter.Dataform.oddTexts a ["queries"]) = [] := h
  simp only [List.append_eq_nil_iff] at h'
  refine joined_same fun s hs => ?_
  obtain ⟨h1, -⟩ := List.mem_filter.1 hs
  obtain ⟨h3, h4⟩ := Adapter.Dataform.odd_free h'.2 (List.mem_singleton.2 rfl) h1
  refine closed_text ?_ h3 h4
  have h5 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h'.1.1.1.2) (.operation, s) (by
    have hs' : s ∈ sent (Adapter.Dataform.textsOf a "queries") := hs
    have hne : ((sent (Adapter.Dataform.textsOf a "queries")).map (Adapter.Piece.sql .operation)).isEmpty = false := by
      cases hq : sent (Adapter.Dataform.textsOf a "queries") with
      | nil => rw [hq] at hs'; cases hs'
      | cons => rfl
    rw [hne]
    exact List.mem_filterMap.2 ⟨.sql .operation s, by simp [Adapter.Runs.always, hs'], rfl⟩)
  simpa using h5

end Flowtract.Whole.Cli
