import Flowtract.Whole.Joined
import Flowtract.Whole.SentDataform
import Flowtract.Whole.Shut

/-!
# Flowtract.Whole.SentJoined — how the command line tool of Dataform 3.2.1 puts the texts of a job together

`Cli.Job.statements` gives the texts one by one. `Cli.joined` is what the tool makes of them (`cli/api/utils/query_transforms.ts`, QT): it takes white space off both ends, leaves out what is empty, writes a `;` directly behind the last word of a text that has none, before
the comments that follow, and joins with line breaks. The last text with words gets no `;`. Flowtract writes the `;` on a line of its own, behind the comments (`Adapter.scriptText`). `joined_same`: both are the same script.

**Trusted, and not said here**: where the tool sees the end of the last word (`stripCommentsAndQuotedContent`, QT 13-59) is where `Lex.lex` sees it, for texts whose quotations and comments are closed.
-/

namespace Flowtract.Whole.Cli

open GoogleSql.Lex (Piece lex isOpen isSealed isBlank)
open Adapter (sentText scriptText blankText endsStatement)

/-- 意味: 両端の空白を除いた文字列（JavaScript の `trim`）。 -/
def trimmed (s : String) : String := String.ofList ((s.toList.dropWhile trims).reverse.dropWhile trims).reverse

/-- 意味: 文字列を、最後の語までと、その後の空白と注釈に分けたもの（QT 61-69）。例: `select 1 -- x` は、`select 1` と ` -- x`。 -/
def parts (s : String) : String × String :=
  (String.ofList ((behind (lex s.toList)).1.flatMap (·.chars)), String.ofList ((behind (lex s.toList)).2.flatMap (·.chars)))

/-- 意味: 最後の語の直後に `;` を置いた文字列（QT 71-91）。語が無いか、もう `;` で終わるなら、そのまま。 -/
def terminated (s : String) : String := if (parts s).1 = "" ∨ (parts s).1.toList.getLast? = some ';' then s else (parts s).1 ++ ";" ++ (parts s).2

/-- 意味: 並びのうち、後に語のある文字列が続くものに、`;` を置いたもの（QT 103-113）。 -/
def placed : List String → List String
  | [] => []
  | s :: ss => (if ss.all fun x => (parts x).1 == "" then s else terminated s) :: placed ss

/-- 意味: ジョブの文字列を、1 つのスクリプトにつないだもの（QT 93-114）。 -/
def joined (ss : List String) : String := "\n".intercalate (placed ((ss.map trimmed).filter (· ≠ "")))

/-- 意味: ジョブとして送る文字列の全体。データセットが無ければ、それを作る文の後の、ブロックの中に置く（QT 144-152）。 -/
def Job.script (j : Job) : String := match j.dataset with
  | none => joined j.statements
  | some d => "create schema if not exists " ++ d ++ ";\nbegin\n" ++ terminated (trimmed (joined j.statements)) ++ "\nend;"

#guard joined ["select 1 -- a", " ", "select 2;", "select 3 -- b\n", "-- c"] == "select 1; -- a\nselect 2;\nselect 3 -- b\n-- c"
#guard (⟨some "`p.d`", ["select 1 -- a"]⟩ : Job).script == "create schema if not exists `p.d`;\nbegin\nselect 1; -- a\nend;"

/-- 意味: 文字列 `s` の引用符と注釈が閉じていて（行末までの注釈で終わってもよい）、両端で除かれるのが GoogleSQL の空白だけで、空と数えるかどうかが、ツールと Flowtract で同じこと。

JavaScript の `trim` は、GoogleSQL が空白と数えない文字（U+2028 など）も除く。そういう文字が引用符と注釈の外にあれば、BigQuery は文を受け取らない。 -/
structure Closed (s : String) : Prop where
  shut : isOpen (lex ((trimmed s).toList ++ ['\n'])) = false
  ends : ∃ u v : List Char, s.toList = u ++ ((trimmed s).toList ++ v) ∧ (∀ c ∈ u, isBlank c = true) ∧ ∀ c ∈ v, isBlank c = true
  blank : trimmed s = "" ↔ blankText s = true

theorem apart_gaps : ∀ {ps : List Piece} (last : Option Piece) (gap : Bool), Gaps ps → apart last gap ps = []
  | [], _, _, _ => rfl
  | p :: ps, last, gap, h => by
    rw [apart, ite_eq_left (h p (by simp))]
    exact apart_gaps last true fun q hq => h q (by simp [hq])

theorem gaps_open {ps : List Piece} (h : Gaps ps) : isOpen ps = false := by
  rw [isOpen, List.any_eq_false]
  intro p hp hk
  have := h p hp
  simp only [beq_iff_eq] at hk
  simp [Piece.isGap, hk] at this

/-- 意味: 文字列 `t` の、最後の語までが `c`、その後が `g` であること。 -/
structure Cut (t c g : String) : Prop where
  eq : t.toList = c.toList ++ g.toList
  whole : Whole c
  last : ∀ p, (lex c.toList).getLast? = some p → p.isGap = false
  behind : ∀ w, (∀ x ∈ w, isBlank x = true) → lex (t.toList ++ w) = lex c.toList ++ lex (g.toList ++ w) ∧ Gaps (lex (g.toList ++ w))

theorem cut_some {t : String} (h : isOpen (lex (t.toList ++ ['\n'])) = false) : ∃ c g, Cut t c g := by
  obtain ⟨c, g, h1, h2, h3, h4⟩ := Whole.shut h
  exact ⟨String.ofList c, String.ofList g, by simpa using h1, by simpa [Whole] using h2, by simpa using h3, by simpa using h4⟩

variable {t c g : String}

theorem Cut.parts (h : Cut t c g) : parts t = (c, g) := by
  obtain ⟨h1, h2⟩ := h.behind [] (by simp)
  rw [List.append_nil] at h1
  rw [List.append_nil] at h1 h2
  unfold Cli.parts
  rw [h1, behind_unique h.last h2]
  simp [GoogleSql.Lex.lex_text]

/-- White space at the ends of a text adds nothing. -/
theorem Cut.core (h : Cut t c g) {u w : List Char} (hu : ∀ x ∈ u, isBlank x = true) (hw : ∀ x ∈ w, isBlank x = true) {s : String} (hs : s.toList = u ++ (t.toList ++ w)) :
    core s = core c ∧ isOpen (lex s.toList) = false := by
  obtain ⟨h1, h2⟩ := h.behind w hw
  have hl : lex s.toList = u.map (fun c => ⟨.blank, [c]⟩) ++ (lex c.toList ++ lex (g.toList ++ w)) := by rw [hs, lex_blank hu, h1]
  have hg : Gaps (u.map (fun c => (⟨.blank, [c]⟩ : Piece))) := fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl
  have hc := h.whole
  simp only [Whole, isSealed, Bool.and_eq_true, Bool.not_eq_true'] at hc
  constructor
  · unfold Whole.core
    rw [hl, apart_append, apart_gaps _ _ hg, List.nil_append, apart_append, apart_gaps _ _ h2, List.append_nil]
    have : (after none false (u.map (fun c => (⟨.blank, [c]⟩ : Piece)))).1 = none := by rw [after_kept, apart_gaps _ _ hg]; rfl
    rw [this]; exact apart_start _ _ _
  · rw [hl]
    have e1 := gaps_open hg; have e2 := gaps_open h2; have e3 := hc.1
    unfold isOpen at e1 e2 e3 ⊢
    rw [List.any_append, List.any_append, e1, e2, e3]; rfl

theorem ends_core {a b : String} (h : Whole.core a = Whole.core b) (ha : isOpen (lex a.toList) = false) (hb : isOpen (lex b.toList) = false) : endsStatement a = endsStatement b := by
  have := SameText.solid (a := a) (b := b) h
  unfold endsStatement Adapter.lastCode
  simp only [ha, hb, this]

theorem Cut.closed (h : Cut t c g) : isOpen (lex c.toList) = false := by
  have hc := h.whole
  simp only [Whole, isSealed, Bool.and_eq_true, Bool.not_eq_true'] at hc
  exact hc.1

/-- A text whose last word is a `;`, or which has none, is finished by a line break. -/
theorem Cut.finished (h : Cut t c g) (he : endsStatement c = true) {u v : List Char} (hu : ∀ x ∈ u, isBlank x = true) (hv : ∀ x ∈ v, isBlank x = true) {s : String} (hs : s.toList = u ++ (t.toList ++ v)) :
    Finished (s ++ "\n") := by
  have hs' : (s ++ "\n").toList = u ++ (t.toList ++ (v ++ ['\n'])) := by rw [String.toList_append, hs]; simp
  obtain ⟨h1, h2⟩ := h.core hu (w := v ++ ['\n']) (by intro x hx; rcases List.mem_append.1 hx with hx | hx; exact hv x hx; cases List.mem_singleton.1 hx; decide) hs'
  rw [String.toList_append] at h2
  obtain ⟨h3, h4⟩ := sealed_line h2
  refine ⟨by unfold Whole; rw [String.toList_append]; exact h3, fun p hp => h4 p (by rw [String.toList_append] at hp; exact hp), ?_⟩
  rw [h1, ← (core_line h.whole.unopened).2.1]
  exact (finished_line h.whole.unopened he).ends

/-- What Flowtract puts behind a text. -/
theorem Cut.sent (h : Cut t c g) {u v : List Char} (hu : ∀ x ∈ u, isBlank x = true) (hv : ∀ x ∈ v, isBlank x = true) {s : String} (hs : s.toList = u ++ (t.toList ++ v)) :
    Finished (sentText s) ∧ SameScript (sentText s) c := by
  obtain ⟨h0, h0'⟩ := h.core hu hv hs
  have hv' : ∀ x ∈ v ++ ['\n'], isBlank x = true := by intro x hx; rcases List.mem_append.1 hx with hx | hx; exact hv x hx; cases List.mem_singleton.1 hx; decide
  obtain ⟨h1, h2⟩ := h.core hu hv' (s := s ++ "\n") (by rw [String.toList_append, hs]; simp)
  have he := ends_core h0 h0' h.closed
  unfold sentText
  cases hc : endsStatement c with
  | true =>
    rw [he, hc, ite_eq_left rfl]
    exact ⟨h.finished hc hu hv hs, congrArg (statements true) h1⟩
  | false =>
    rw [he, hc, ite_eq_right (by decide)]
    have hw : Whole (s ++ "\n") := by unfold Whole; rw [String.toList_append] at h2 ⊢; exact (sealed_line h2).1
    have e : s ++ "\n;\n" = (s ++ "\n") ++ ("" ++ ";\n") := by simp [String.append_assoc]
    rw [e]
    obtain ⟨h3, h4⟩ := ended (g := "") hw (by simp)
    exact ⟨h3, h4.trans (congrArg (statements true) h1)⟩

theorem lex_semicolon (h : Whole c) (z : List Char) : lex (c.toList ++ ';' :: z) = lex c.toList ++ ⟨.sign, [';']⟩ :: lex z := by
  have h1 : GoogleSql.Lex.first (';' :: z) = (.sign, 1) := by
    simp [GoogleSql.Lex.first, show isBlank ';' = false by decide, show GoogleSql.Lex.isNameChar ';' = false by decide]
  rw [GoogleSql.Lex.lex_append _ (Nat.le_refl _) h, GoogleSql.Lex.lex_cons, h1]
  · rfl
  · intro p d _ hd
    obtain rfl : d = ';' := by simpa using hd.symm
    unfold GoogleSql.Lex.Piece.endsBefore
    split <;> simp <;> decide

/-- What the tool puts behind the last word, and the line break that follows. -/
theorem Cut.terminated (h : Cut t c g) : Finished (terminated t ++ "\n") ∧ SameScript (terminated t ++ "\n") c := by
  have hline : ∀ x ∈ ['\n'], isBlank x = true := by decide
  have ht : (t ++ "\n").toList = [] ++ (t.toList ++ ['\n']) := by rw [String.toList_append]; rfl
  unfold Cli.terminated
  rw [h.parts]
  split
  · rename_i hc
    refine ⟨h.finished (u := []) (v := []) ?_ (by simp) (by simp) (by simp), congrArg (statements true) (h.core (u := []) (by simp) hline ht).1⟩
    unfold endsStatement Adapter.lastCode
    simp only [h.closed, Bool.false_eq_true, ite_false]
    rcases hc with hc | hc
    · dsimp only at hc; subst hc; rfl
    · cases hl : (lex c.toList).getLast? with
      | none =>
        have : c.toList = [] := GoogleSql.Lex.lex_eq_nil (by simpa using hl)
        dsimp only at hc; rw [this] at hc; cases hc
      | some p =>
        have hg := h.last p hl
        have hk : p.kind ≠ .broken := fun hk => by
          have := h.closed
          rw [isOpen, List.any_eq_false] at this
          exact this p (List.mem_of_getLast? hl) (by simp [hk])
        have hs : (GoogleSql.Lex.solid (lex c.toList)).getLast? = some p := by
          rcases List.eq_nil_or_concat (lex c.toList) with e | ⟨a, q, e⟩
          · rw [e] at hl; cases hl
          · rw [List.concat_eq_append] at e
            rw [e, List.getLast?_concat] at hl
            cases hl
            rw [e]; simp [GoogleSql.Lex.solid, List.filter_append, hg]
        simp only [hs, Option.bind_some, last_char hl hk]
        rw [hc]; rfl
  · dsimp only
    obtain ⟨-, h2⟩ := h.behind ['\n'] hline
    have hl : lex (c ++ ";" ++ g ++ "\n").toList = lex c.toList ++ ⟨.sign, [';']⟩ :: lex (g.toList ++ ['\n']) := by
      rw [← lex_semicolon h.whole]; simp [String.toList_append]
    have hc : Whole.core (c ++ ";" ++ g ++ "\n") = Whole.core c ++ [separator] := by
      unfold Whole.core
      rw [hl, apart_append]
      have : ∀ last gap, apart last gap (⟨.sign, [';']⟩ :: lex (g.toList ++ ['\n'])) = [separator] := by
        intro last gap
        have h3 : last.any (tight · ⟨.sign, [';']⟩) = false := by cases last <;> simp [tight, show Whole.closed ⟨.sign, [';']⟩ = true from by decide]
        simp [apart, apart_gaps _ _ h2, Piece.isGap, separator, h3]
      rw [this]
    have ho : isOpen (lex (c ++ ";" ++ g ++ "\n").toList) = false := by
      rw [hl]
      have e2 := gaps_open h2; have e3 := h.closed
      unfold isOpen at e2 e3 ⊢
      rw [List.any_append, List.any_cons, e2, e3]; rfl
    rw [String.toList_append] at ho
    obtain ⟨h3, h4⟩ := sealed_line ho
    refine ⟨⟨by unfold Whole; rw [String.toList_append]; exact h3, fun p hp => h4 p (by rw [String.toList_append] at hp; exact hp), .inr ⟨_, hc⟩⟩, ?_⟩
    unfold SameScript
    rw [hc, statements_append [] (Whole.core c) true fun z hz hi => apart_semicolon (lex c.toList) none false z hz hi]
    simp [statements, glued]

/-- Texts without a word stay so when they are joined. -/
theorem gaps_join : ∀ {ts : List String}, (∀ t ∈ ts, ∃ g, Cut t "" g) → Gaps (lex ("\n".intercalate (placed ts)).toList) ∧ Gaps (lex (String.join (ts.map (Cli.terminated · ++ "\n"))).toList)
  | [], _ => ⟨by simp [placed, Gaps, GoogleSql.Lex.lex, GoogleSql.Lex.lexed], by simp [Gaps, GoogleSql.Lex.lex, GoogleSql.Lex.lexed]⟩
  | t :: ts, h => by
    obtain ⟨g, hg⟩ := h t (by simp)
    have ih := gaps_join fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e : Cli.terminated t = t := by unfold Cli.terminated; rw [hg.parts]; exact ite_eq_left (.inl rfl)
    have one : ∀ w, (∀ x ∈ w, isBlank x = true) → Gaps (lex (t.toList ++ w)) := fun w hw => by
      obtain ⟨h1, h2⟩ := hg.behind w hw; rw [h1]; exact h2
    have line : ∀ z, Gaps (lex z) → Gaps (lex (t.toList ++ ['\n'] ++ z)) := fun z hz => by
      have h1 := one ['\n'] (by decide)
      obtain ⟨h2, h3⟩ := sealed_line (gaps_open h1)
      rw [GoogleSql.Lex.lex_append _ (Nat.le_refl _) h2]
      · intro p hp; rcases List.mem_append.1 hp with hp | hp; exact h1 p hp; exact hz p hp
      · intro p d hp _
        have := h3 p hp
        unfold GoogleSql.Lex.Piece.endsBefore
        simp only [Piece.isGap, Bool.or_eq_true, beq_iff_eq] at this
        rcases this with e | e <;> rw [e]
    constructor
    · have e1 : (placed (t :: ts)) = t :: placed ts := by rw [placed, e, ite_self]
      rw [e1]
      cases ts with
      | nil => simpa [placed] using one [] (by simp)
      | cons x xs =>
        rw [show placed (x :: xs) = (placed (x :: xs)).head (by simp [placed]) :: (placed (x :: xs)).tail by simp] at ih ⊢
        rw [String.intercalate_cons_cons]
        have := line _ ih.1
        simpa [String.toList_append] using this
    · rw [List.map_cons, String.join_cons, e]
      have := line _ ih.2
      simpa [String.toList_append] using this

/-- The `;` that the tool leaves out behind the last word changes nothing. -/
theorem placed_same : ∀ {ts : List String}, (∀ t ∈ ts, ∃ c g, Cut t c g) → SameScript ("\n".intercalate (placed ts)) (String.join (ts.map (Cli.terminated · ++ "\n")))
  | [], _ => SameScript.refl _
  | t :: ts, h => by
    obtain ⟨c, g, hg⟩ := h t (by simp)
    have ht : ∀ x ∈ ts, ∃ c g, Cut x c g := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ih := placed_same ht
    obtain ⟨f1, f2⟩ := hg.terminated
    rw [List.map_cons, String.join_cons]
    unfold SameScript
    rw [script_append f1]
    by_cases hall : (ts.all fun x => (Cli.parts x).1 == "") = true
    · have hw : ∀ x ∈ ts, ∃ g, Cut x "" g := fun x hx => by
        obtain ⟨c', g', h'⟩ := ht x hx
        have := List.all_eq_true.1 hall x hx
        rw [h'.parts] at this
        obtain rfl : c' = "" := by simpa using this
        exact ⟨g', h'⟩
      obtain ⟨g1, g2⟩ := gaps_join hw
      have e2 : Whole.core (String.join (ts.map (Cli.terminated · ++ "\n"))) = [] := apart_gaps _ _ g2
      rw [e2, show statements true [] = [] from rfl, show ∀ a, glued true a [] = a from fun a => by simp [glued], f2]
      rw [placed, ite_eq_left hall]
      cases ts with
      | nil => simpa [placed] using congrArg (statements true) (hg.core (u := []) (w := []) (by simp) (by simp) (s := t) (by simp)).1
      | cons x xs =>
        rw [show placed (x :: xs) = (placed (x :: xs)).head (by simp [placed]) :: (placed (x :: xs)).tail by simp] at g1 ⊢
        rw [String.intercalate_cons_cons]
        obtain ⟨h1, h2⟩ := hg.core (u := []) (w := ['\n']) (by simp) (by decide) (s := t ++ "\n") (by rw [String.toList_append]; rfl)
        rw [String.toList_append] at h2
        obtain ⟨h3, h4⟩ := sealed_line h2
        rw [← h1]
        unfold Whole.core
        have hl : ∀ z : String, Gaps (lex z.toList) → lex (t ++ "\n" ++ z).toList = lex (t ++ "\n").toList ++ lex z.toList := fun z _ => by
          rw [String.toList_append, String.toList_append]
          refine GoogleSql.Lex.lex_append _ (Nat.le_refl _) h3 fun p d hp _ => ?_
          have := h4 p hp
          unfold GoogleSql.Lex.Piece.endsBefore
          simp only [Piece.isGap, Bool.or_eq_true, beq_iff_eq] at this
          rcases this with e | e <;> rw [e]
        rw [hl _ g1, apart_append, apart_gaps _ _ g1, List.append_nil]
    · cases ts with
      | nil => exact absurd rfl hall
      | cons x xs =>
        rw [placed, ite_eq_right hall]
        rw [show placed (x :: xs) = (placed (x :: xs)).head (by simp [placed]) :: (placed (x :: xs)).tail by simp] at ih ⊢
        rw [String.intercalate_cons_cons, script_append f1]
        exact congrArg _ ih

/-- 題名: ツールがつないだジョブのスクリプトは、同じ文字列を Flowtract がつないだものと、空白、注釈、空の文のほかは同じである

ツールは、最後の語の直後に `;` を置き、注釈をその後に残す。Flowtract は、注釈の後の行に `;` を置く。どちらでも、`;` が注釈の中に入ることも、文が 1 つにつながることも無い。

変数:
* `ss` — ジョブの文字列。例: `preOps`、作る文、`postOps` -/
theorem joined_same {ss : List String} (h : ∀ s ∈ ss, Closed s) : SameScript (scriptText ss) (joined ss) := by
  have hcut : ∀ t ∈ (ss.map trimmed).filter (· ≠ ""), ∃ c g, Cut t c g := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_filter.1 ht).1
    exact cut_some (h s hs).shut
  have hf : (ss.map trimmed).filter (· ≠ "") = (ss.filter (!blankText ·)).map trimmed := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun s hs => ?_
    have := (h s hs).blank
    cases hb : blankText s with
    | true => simp [this.2 hb]
    | false => simpa using fun e => by rw [this.1 e] at hb; cases hb
  have hm : ∀ s ∈ ss.filter (!blankText ·), Closed s ∧ blankText s = false := fun s hs => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
    exact ⟨h s h1, by simpa using h2⟩
  refine SameScript.trans ?_ (placed_same hcut).symm
  have e : scriptText ss = scriptText (ss.filter (!blankText ·)) := by unfold scriptText; rw [List.filter_filter]; simp
  rw [e, hf]
  refine script_finished (fun s hs => ?_) (fun b hb => ?_) ?_
  · obtain ⟨h1, h2⟩ := hm s hs
    obtain ⟨c, g, hc⟩ := cut_some h1.shut
    obtain ⟨u, v, e, hu, hv⟩ := h1.ends
    exact ⟨(hc.sent hu hv e).1, h2⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
    rw [← hf] at ht
    obtain ⟨c, g, hc⟩ := hcut t ht
    exact hc.terminated.1
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    obtain ⟨h1, -⟩ := hm s hs
    obtain ⟨c, g, hc⟩ := cut_some h1.shut
    obtain ⟨u, v, e, hu, hv⟩ := h1.ends
    have h2 : statements true (Whole.core (sentText s)) = statements true (Whole.core (Cli.terminated (trimmed s) ++ "\n")) := Eq.trans (hc.sent hu hv e).2 (Eq.symm hc.terminated.2)
    simpa only [Function.comp_apply] using h2

/-- 題名: データセットを作る文の後のブロックの中の文字列は、同じジョブを、データセットを作らずに送るときのスクリプトと、空白、注釈、空の文のほかは同じである

変数:
* `s` — ブロックに入れる前のスクリプト（`joined`） -/
theorem inside_same {s : String} (h : Closed s) : SameScript (terminated (trimmed s) ++ "\n") s := by
  obtain ⟨c, g, hc⟩ := cut_some h.shut
  obtain ⟨u, v, e, hu, hv⟩ := h.ends
  exact SameScript.trans (b := c) hc.terminated.2 (SameText.script (hc.core hu hv e).1).symm

end Flowtract.Whole.Cli
