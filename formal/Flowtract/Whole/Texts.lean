import Flowtract.GoogleSql.Lex

/-!
# Flowtract.Whole.Texts — when two texts sent to BigQuery count as the same

What a tool sends and what Flowtract writes for it are compared as texts. They differ in line breaks, indentation and the comments a template leaves behind, and in nothing else that may count. This module
says exactly what is ignored. It is used by the relations about what dbt and Dataform send (`Whole.Sent`) and by no command of the product.

* `SameText` — the same pieces in the same order (`GoogleSql.Lex`). Ignored are white space and comments **between** pieces. White space inside a string or a quoted name, letter case, and everything else count
* `SameScript` — besides, empty statements are ignored: a `;` at the beginning, at the end, or behind another `;`

**A gap that can change the meaning counts.** `Lex` makes every sign a piece of its own, so `< =` and `<=` have the same pieces, and so have `1 .5` and `1.5`. Whether there is a gap is therefore part of what is compared
between two signs, and on both sides of `.`, `@` and `-` (`tight`). It is not compared beside brackets, `,` and `;`, nor between a word and another sign (`a=b` and `a = b`). This is stricter than BigQuery: `a . b` and `a.b` count as different.

**What is not claimed.** That BigQuery takes two such texts to mean the same is no theorem here. It rests on the rules of the lexer that `Lex` cites: white space and comments separate pieces and mean nothing themselves. A hint is a sign and a word, `@{…}`, and no comment, so it counts.
-/

namespace Flowtract.Whole

open GoogleSql.Lex (Piece lex)

/-- 意味: 括弧、`,`、`;` のどれかであること。この文字の隣では、空白の有無は何も変えない。 -/
def closed (p : Piece) : Bool := ['(', ')', '[', ']', '{', '}', ',', ';'].any p.is

/-- 意味: 隣との間に空白があるかどうかで、意味が変わりうる文字（`.`、`@`、`-`）であること。 -/
def binding (p : Piece) : Bool := ['.', '@', '-'].any p.is

/-- 意味: 続く 2 つの部分 `p` と `q` の間に空白か注釈があるかどうかも、比べること。どちらかが `.`、`@`、`-` であるか、どちらも括弧や区切りでない記号であるとき。どちらかが括弧か区切りなら、比べない。

例: `<` と `=` の間は比べる。`a` と `=` の間は比べない。 -/
def tight (p q : Piece) : Bool :=
  !closed p && !closed q && (binding p || binding q || (p.kind == .sign && q.kind == .sign))

/-- 意味: 部分の並びから、空白と注釈を除いたもの。残した部分には、その前に、比べる必要のある空白か注釈があったかどうかを付ける。`last` は直前に残した部分、`gap` は、その後に空白か注釈があったこと。 -/
def apart (last : Option Piece) (gap : Bool) : List Piece → List (Bool × Piece)
  | [] => []
  | p :: ps =>
    if p.isGap then apart last true ps
    else (gap && last.any (tight · p), p) :: apart (some p) false ps

/-- 意味: SQL の文字列のうち、比べるもの。 -/
def core (s : String) : List (Bool × Piece) := apart none false (lex s.toList)

/-- **Equal up to white space.**

意味: SQL の文字列 `a` と `b` が、部分の間の空白と注釈のほかは同じであること。文字列や引用符で囲んだ名前の中の空白、大文字と小文字の違いは、違いに数える。

例: `select 1 -- x` と、`select` と `1` の間で改行したもの。 -/
def SameText (a b : String) : Prop := core a = core b

instance (a b : String) : Decidable (SameText a b) := inferInstanceAs (Decidable (core a = core b))

theorem apart_kept : ∀ (ps : List Piece) (last : Option Piece) (gap : Bool), (apart last gap ps).map (·.2) = ps.filter (!·.isGap)
  | [], _, _ => rfl
  | p :: ps, last, gap => by
    simp only [apart, List.filter_cons]
    cases p.isGap <;> simp [apart_kept ps]

/-- **Nothing but white space and comments is passed over.** Names are not folded.

題名: 空白を除いて同じ 2 つの文字列では、空白と注釈のほかの部分が、大文字と小文字も含めて、1 文字も違わずに、同じ順に並ぶ

変数:
* `a`、`b` — SQL の文字列 -/
theorem same_parts {a b : String} (h : SameText a b) : (lex a.toList).filter (!·.isGap) = (lex b.toList).filter (!·.isGap) := by
  rw [← apart_kept (lex a.toList) none false, ← apart_kept (lex b.toList) none false]
  exact congrArg (List.map (·.2)) h

/-- 意味: 部分の並びから、空の文の `;` を除いたもの。`fresh` は、まだ文が始まっていないこと。文の後の `;` は、次の文があるときだけ残す。 -/
def statements (fresh : Bool) : List (Bool × Piece) → List (Bool × Piece)
  | [] => []
  | x :: xs =>
    if x.2.is ';' then
      if fresh then statements true xs
      else match statements true xs with
        | [] => []
        | y :: ys => x :: y :: ys
    else x :: statements false xs

/-- **Equal up to white space and empty statements.**

意味: スクリプト `a` と `b` が、部分の間の空白と注釈、空の文の `;`、最後の文の後の `;` のほかは同じであること。

例: `select 1;` と `select 1`。 -/
def SameScript (a b : String) : Prop := statements true (core a) = statements true (core b)

instance (a b : String) : Decidable (SameScript a b) :=
  inferInstanceAs (Decidable (statements true (core a) = statements true (core b)))

/-- 意味: 送るジョブの並び `a` と `b` が、ジョブの数と順が同じで、同じ場所のジョブのスクリプトが、どれも `SameScript` の意味で同じであること。 -/
def SameJobs (a b : List String) : Prop := a.map (statements true <| core ·) = b.map (statements true <| core ·)

instance (a b : List String) : Decidable (SameJobs a b) :=
  inferInstanceAs (Decidable (a.map (statements true <| core ·) = b.map (statements true <| core ·)))

#guard decide (SameText "select a,b from t where a=1" "select a, b -- the columns\nfrom t\nwhere a = 1 /* one */")
#guard decide (SameText "f( x )" "f(x)")
#guard !decide (SameText "select 'a b'" "select 'a  b'")
#guard !decide (SameText "select `a b`" "select `a  b`")
#guard !decide (SameText "select A" "select a")
#guard !decide (SameText "selecta" "select a")
#guard !decide (SameText "a <= b" "a < = b")
#guard !decide (SameText "select 1 .5" "select 1.5")
#guard !decide (SameText "a - -b" "a --b")
#guard !decide (SameText "select r'x'" "select r 'x'")
#guard !decide (SameText "select 1;" "select 1")
#guard decide (SameScript "select 1;" "\nselect 1\n")
#guard decide (SameScript "; select 1;; select 2 ;" "select 1; select 2")
#guard !decide (SameScript "select 1; select 2" "select 1 select 2")
#guard decide (SameJobs ["select 1;", "select 2"] ["select 1", "select 2;"])
#guard !decide (SameJobs ["select 1; select 2"] ["select 1", "select 2"])

theorem SameText.refl (a : String) : SameText a a := rfl
theorem SameText.symm {a b : String} (h : SameText a b) : SameText b a := Eq.symm h
theorem SameText.trans {a b c : String} (h : SameText a b) (h' : SameText b c) : SameText a c := Eq.trans h h'
theorem SameScript.refl (a : String) : SameScript a a := rfl
theorem SameScript.symm {a b : String} (h : SameScript a b) : SameScript b a := Eq.symm h
theorem SameScript.trans {a b c : String} (h : SameScript a b) (h' : SameScript b c) : SameScript a c := Eq.trans h h'
theorem SameJobs.refl (a : List String) : SameJobs a a := rfl
theorem SameJobs.symm {a b : List String} (h : SameJobs a b) : SameJobs b a := Eq.symm h
theorem SameJobs.trans {a b c : List String} (h : SameJobs a b) (h' : SameJobs b c) : SameJobs a c := Eq.trans h h'

theorem SameText.script {a b : String} (h : SameText a b) : SameScript a b := congrArg (statements true) h

/-- 題名: ジョブを 1 つずつ比べて同じなら、並びとしても同じである

変数:
* `a`、`b` — 1 つのジョブのスクリプト
* `as`、`bs` — 残りのジョブ -/
theorem SameJobs.cons {a b : String} {as bs : List String} (h : SameScript a b) (hs : SameJobs as bs) : SameJobs (a :: as) (b :: bs) := by
  have e : statements true (core a) = statements true (core b) := h
  simp only [SameJobs, List.map_cons, e]
  exact congrArg _ hs

/-- The tokens that are compared: the pieces without white space, comments and semicolons that end nothing.

意味: スクリプトの、空白、注釈、空の文の `;`、最後の `;` を除いた部分の並び。 -/
def tokens (s : String) : List Piece := (statements true (core s)).map (·.2)

/-- 題名: 同じと数える 2 つのスクリプトは、同じ字句が同じ順に並ぶ

逆は成り立たない。`a <= b` と `a < = b` の字句は同じで、同じとは数えない。

変数:
* `a`、`b` — スクリプト。例: ツールの送るものと、Flowtract の書いたもの -/
theorem SameScript.tokens {a b : String} (h : SameScript a b) : tokens a = tokens b :=
  congrArg (List.map (Prod.snd : Bool × Piece → Piece)) h

theorem SameJobs.length {a b : List String} (h : SameJobs a b) : a.length = b.length := by
  simpa using congrArg List.length h

theorem apart_pieces : ∀ (ps : List Piece) (last : Option Piece) (gap : Bool), (apart last gap ps).map (·.2) = GoogleSql.Lex.solid ps
  | [], _, _ => rfl
  | p :: ps, last, gap => by
    unfold apart GoogleSql.Lex.solid
    cases h : p.isGap with
    | true => simpa [h, GoogleSql.Lex.solid] using apart_pieces ps last true
    | false => simpa [h, GoogleSql.Lex.solid] using apart_pieces ps (some p) false

/-- 題名: 同じと数える 2 つの文字列は、空白と注釈のほかの部分が、同じ順に、1 文字も違わずに並ぶ

変数:
* `a`、`b` — SQL の文字列。例: ツールの送る文と、Flowtract の書いた文 -/
theorem SameText.solid {a b : String} (h : SameText a b) : GoogleSql.Lex.solid (lex a.toList) = GoogleSql.Lex.solid (lex b.toList) := by
  rw [← apart_pieces _ none false, ← apart_pieces _ none false]
  exact congrArg (List.map (·.2)) h

/-! ## Texts one behind the other

A tool joins texts into one script. What follows says when the script counts as the same whatever stands between the texts: every text has to be finished, closed and with its `;`. It is used for dbt and for Dataform alike. -/

open GoogleSql.Lex (isSealed isBlank)

/-- 意味: 空白だけからなる、空でない文字の並び。 -/
def Blank (g : List Char) : Prop := g ≠ [] ∧ ∀ c ∈ g, isBlank c = true

theorem lex_blank {b : List Char} : ∀ {g : List Char}, (∀ c ∈ g, isBlank c = true) → lex (g ++ b) = g.map (fun c => ⟨.blank, [c]⟩) ++ lex b
  | [], _ => rfl
  | c :: g, h => by
    have hf : GoogleSql.Lex.first (c :: (g ++ b)) = (.blank, 1) := by simp [GoogleSql.Lex.first, h c (by simp)]
    rw [List.cons_append, GoogleSql.Lex.lex_cons, hf, List.map_cons, List.cons_append]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [lex_blank fun x hx => h x (by simp [hx])]

theorem endsBefore_blank (p : Piece) {c : Char} (h : isBlank c = true) : p.endsBefore c = true := by
  have hc : c ∈ GoogleSql.Lex.blanks := by simpa [isBlank] using h
  have h1 : (!GoogleSql.Lex.isNameChar c && c != '\'' && c != '"') = true ∧ c ≠ '-' ∧ c ≠ '*' := by
    have hall : ∀ c ∈ GoogleSql.Lex.blanks, (!GoogleSql.Lex.isNameChar c && c != '\'' && c != '"') = true ∧ c ≠ '-' ∧ c ≠ '*' := by decide
    exact hall c hc
  unfold Piece.endsBefore
  split
  · exact h1.1
  · exact h1.1
  · simp [h1.2.1, h1.2.2]
  · rfl

theorem lex_apart {a g b : List Char} (ha : isSealed (lex a) = true) (hg : Blank g) : lex (a ++ (g ++ b)) = lex a ++ (g.map (fun c => ⟨.blank, [c]⟩) ++ lex b) := by
  rw [GoogleSql.Lex.lex_append a.length (Nat.le_refl _) ha, lex_blank hg.2]
  intro p d _ hd
  obtain ⟨hne, hall⟩ := hg
  cases g with
  | nil => exact absurd rfl hne
  | cons c g => simp at hd; subst hd; exact endsBefore_blank p (hall _ (by simp))

theorem sealed_apart {a g b : List Char} (ha : isSealed (lex a) = true) (hg : Blank g) (hb : isSealed (lex b) = true) : isSealed (lex (a ++ (g ++ b))) = true := by
  rw [lex_apart ha hg]
  unfold isSealed at *
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at *
  constructor
  · unfold GoogleSql.Lex.isOpen at *
    simp [List.any_append, ha.1, hb.1]
  · cases hl : (lex b).getLast? with
    | some p => rw [hl] at hb; simp [List.getLast?_append, hl, hb.2]
    | none =>
      obtain ⟨hne, _⟩ := hg
      have : lex b = [] := by simpa using hl
      cases hg' : g.getLast? with
      | none => simp at hg'; exact absurd hg' hne
      | some c => simp [this, List.getLast?_append, hg']

theorem apart_closed {p : Piece} (hp : closed p = true) : ∀ (qs : List Piece) (a b : Bool), apart (some p) a qs = apart (some p) b qs
  | [], _, _ => rfl
  | q :: qs, a, b => by
    have ht : tight p q = false := by simp [tight, hp]
    simp only [apart]
    split
    · rfl
    · simp [ht]

/-- 意味: 文字列が、引用符と注釈の閉じたものであること。 -/
def Whole (a : String) : Prop := isSealed (lex a.toList) = true

theorem blank_space : Blank " ".toList := by constructor <;> decide
theorem blank_line : Blank "\n".toList := by constructor <;> decide

theorem Whole.next {a g b : String} (ha : Whole a) (hg : Blank g.toList) (hb : Whole b) : Whole (a ++ (g ++ b)) := by
  unfold Whole; simp only [String.toList_append]; exact sealed_apart ha hg hb

/-- 意味: 文を分ける `;`。前に空白があったことは、数えない。 -/
def separator : Bool × Piece := (false, ⟨.sign, [';']⟩)

theorem is_semicolon {p : Piece} (h : p.is ';' = true) : p = ⟨.sign, [';']⟩ := by
  obtain ⟨k, cs⟩ := p
  simp only [Piece.is, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]

/-- 意味: 部分の並びの後に続くものにとっての、直前に残した部分と、その後に空白か注釈があったこと。 -/
def after (last : Option Piece) (gap : Bool) : List Piece → Option Piece × Bool
  | [] => (last, gap)
  | p :: ps => if p.isGap then after last true ps else after (some p) false ps

theorem apart_append (qs : List Piece) : ∀ (ps : List Piece) (last : Option Piece) (gap : Bool),
    apart last gap (ps ++ qs) = apart last gap ps ++ apart (after last gap ps).1 (after last gap ps).2 qs
  | [], _, _ => rfl
  | p :: ps, last, gap => by
    simp only [List.cons_append, apart, after]
    split
    · exact apart_append qs ps last true
    · rw [apart_append qs ps (some p) false]; rfl

theorem apart_fresh {p : Piece} (hp : closed p = true) : ∀ (qs : List Piece) (a b : Bool), apart (some p) a qs = apart none b qs
  | [], _, _ => rfl
  | q :: qs, a, b => by
    have ht : tight p q = false := by simp [tight, hp]
    simp only [apart]
    split
    · exact apart_fresh hp qs true true
    · simp [ht]

theorem apart_start (qs : List Piece) (a b : Bool) : apart none a qs = apart none b qs :=
  (apart_fresh (p := ⟨.sign, [';']⟩) (by decide) qs false a).symm.trans (apart_fresh (by decide) qs false b)

theorem apart_semicolon : ∀ (ps : List Piece) (last : Option Piece) (gap : Bool), ∀ x ∈ apart last gap ps, x.2.is ';' = true → x = separator
  | [], _, _, x, h, _ => by cases h
  | p :: ps, last, gap, x, h, hx => by
    simp only [apart] at h
    split at h
    · exact apart_semicolon ps _ _ x h hx
    · rcases List.mem_cons.1 h with rfl | h
      · have hp : p = ⟨.sign, [';']⟩ := is_semicolon hx
        subst hp
        have : last.any (tight · ⟨.sign, [';']⟩) = false := by
          cases last with
          | none => rfl
          | some q => simp [tight, show closed ⟨.sign, [';']⟩ = true from by decide]
        simp [separator, this]
      · exact apart_semicolon ps _ _ x h hx

/-- 意味: 2 つのスクリプトの、比べる部分の並びを、間に `;` を置いてつないだもの。どちらかが空なら、`;` は置かない。`fresh` は、まだ文が始まっていないこと。 -/
def glued (fresh : Bool) (a b : List (Bool × Piece)) : List (Bool × Piece) :=
  if b = [] then a else if a = [] ∧ fresh = true then b else a ++ separator :: b

theorem statements_append (y : List (Bool × Piece)) : ∀ (x : List (Bool × Piece)) (fresh : Bool), (∀ z ∈ x, z.2.is ';' = true → z = separator) →
    statements fresh (x ++ separator :: y) = glued fresh (statements fresh x) (statements true y)
  | [], fresh, _ => by
    have : separator.2.is ';' = true := by decide
    cases fresh
    · simp only [List.nil_append, statements, this, ite_true, glued, Bool.false_eq_true, and_false, ite_false]
      cases statements true y <;> rfl
    · simp only [List.nil_append, statements, this, ite_true, glued]
      cases statements true y <;> simp
  | z :: x, fresh, h => by
    have ih := fun f => statements_append y x f fun w hw => h w (by simp [hw])
    simp only [List.cons_append, statements]
    cases hz : z.2.is ';' with
    | false => simp only [Bool.false_eq_true, ite_false, ih]; unfold glued; split <;> simp
    | true =>
      cases h z (by simp) hz
      cases fresh with
      | true => simp only [ite_true, ih]
      | false =>
        simp only [ite_true, Bool.false_eq_true, ite_false, ih]
        unfold glued
        cases hy : statements true y <;> cases hx : statements true x <;> simp

/-- **A text that is finished.**

意味: 文字列 `s` の後に何を続けても、`s` の中の文が変わらないこと。引用符と注釈が閉じ、最後が空白か注釈であり、それらを除いた最後の文字が `;` であるか、ほかに何も無い。

例: `select 1;` と改行。`select 1` と改行は、終わっていない。 -/
structure Finished (s : String) : Prop where
  whole : Whole s
  gap : ∀ p, (lex s.toList).getLast? = some p → p.isGap = true
  ends : core s = [] ∨ ∃ x, core s = x ++ [separator]

theorem after_kept : ∀ (ps : List Piece) (last : Option Piece) (gap : Bool), (after last gap ps).1 = ((apart last gap ps).getLast?.map (·.2)).or last
  | [], _, _ => by simp [after, apart]
  | p :: ps, last, gap => by
    simp only [after, apart]
    split
    · exact after_kept ps last true
    · rw [after_kept ps (some p) false, List.getLast?_cons]
      cases (apart (some p) false ps).getLast? <;> simp

theorem core_finished {a : String} (h : Finished a) (b : String) : core (a ++ b) = core a ++ core b := by
  have hl : lex (a ++ b).toList = lex a.toList ++ lex b.toList := by
    rw [String.toList_append]
    refine GoogleSql.Lex.lex_append _ (Nat.le_refl _) h.whole fun p d hp _ => ?_
    have := h.gap p hp
    unfold GoogleSql.Lex.Piece.isGap at this
    unfold GoogleSql.Lex.Piece.endsBefore
    cases hk : p.kind <;> simp [hk] at this ⊢
  unfold core
  rw [hl, apart_append]
  congr 1
  have hk := after_kept (lex a.toList) none false
  rcases h.ends with e | ⟨x, e⟩
  · unfold core at e; rw [e] at hk; rw [hk]; exact apart_start _ _ _
  · unfold core at e; rw [e] at hk
    simp only [List.getLast?_concat, Option.map_some, Option.some_or] at hk
    rw [hk]; exact apart_fresh (by decide) _ _ _

theorem script_append {a : String} (h : Finished a) (b : String) : statements true (core (a ++ b)) = glued true (statements true (core a)) (statements true (core b)) := by
  rw [core_finished h]
  rcases h.ends with e | ⟨x, e⟩
  · rw [e]; simp only [List.nil_append, statements, glued]; split <;> simp_all
  · have hx : ∀ z ∈ x, z.2.is ';' = true → z = separator := fun z hz hi => by
      refine apart_semicolon (lex a.toList) none false z ?_ hi
      show z ∈ core a
      rw [e]; simp [hz]
    have e1 := statements_append [] x true hx
    rw [e, List.append_assoc, List.singleton_append, statements_append _ x true hx, e1]
    simp [glued, statements]

/-- **Joining finished texts.**

題名: 終わっている文字列を順につないだ 2 つのスクリプトは、つなぐ文字列が 1 つずつ同じなら、同じである

述べていないこと: つなぐ文字列が終わっていること（`Finished`）は、使う側が示す。

変数:
* `as`、`bs` — つなぐ文字列。例: 文と `;` と改行 -/
theorem SameScript.join {as bs : List String} (ha : ∀ a ∈ as, Finished a) (hb : ∀ b ∈ bs, Finished b) (h : as.map (statements true <| core ·) = bs.map (statements true <| core ·)) :
    SameScript (String.join as) (String.join bs) := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => exact SameScript.refl _
    | cons => cases h
  | cons a as ih => cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      have := ih (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) h.2
      unfold SameScript at this ⊢
      rw [String.join_cons, String.join_cons, script_append (ha a (by simp)), script_append (hb b (by simp)), h.1, this]

/-- 題名: 閉じた文字列の後の `;` は、空の文の違いにしかならない

変数:
* `a` — 1 つの文。例: `merge` 文
* `g` — `;` の前の空白。無くてもよい -/
theorem ended {a g : String} (ha : Whole a) (hg : ∀ c ∈ g.toList, isBlank c = true) : Finished (a ++ (g ++ ";\n")) ∧ SameScript (a ++ (g ++ ";\n")) a := by
  have hs : lex ";\n".toList = [⟨.sign, [';']⟩, ⟨.blank, ['\n']⟩] := by decide
  have hl : lex (a ++ (g ++ ";\n")).toList = lex a.toList ++ (g.toList.map (fun c => ⟨.blank, [c]⟩) ++ [⟨.sign, [';']⟩, ⟨.blank, ['\n']⟩]) := by
    simp only [String.toList_append]
    rw [GoogleSql.Lex.lex_append _ (Nat.le_refl _) ha, lex_blank hg, hs]
    · intro p d _ hd
      cases hq : g.toList with
      | nil =>
        rw [hq] at hd
        have : d = ';' := by simpa using hd.symm
        subst this
        unfold GoogleSql.Lex.Piece.endsBefore
        split <;> simp [GoogleSql.Lex.isNameChar] <;> decide
      | cons c g' => rw [hq] at hd; simp at hd; subst hd; exact endsBefore_blank p (hg _ (by simp [hq]))
  have gaps : ∀ (l : List Char) (last : Option Piece) (gap : Bool), apart last gap (l.map (fun c => ⟨.blank, [c]⟩) ++ [⟨.sign, [';']⟩, ⟨.blank, ['\n']⟩]) = [separator] := by
    intro l
    induction l with
    | nil =>
      intro last gap
      have : last.any (tight · ⟨.sign, [';']⟩) = false := by cases last <;> simp [tight, show closed ⟨.sign, [';']⟩ = true from by decide]
      simp [apart, Piece.isGap, separator, this]
    | cons c l ih => intro last gap; simp only [List.map_cons, List.cons_append, apart, Piece.isGap]; exact ih last true
  have hc : core (a ++ (g ++ ";\n")) = core a ++ [separator] := by
    unfold core; rw [hl, apart_append, gaps]
  refine ⟨⟨?_, ?_, .inr ⟨_, hc⟩⟩, ?_⟩
  · unfold Whole isSealed at *
    rw [hl]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha ⊢
    refine ⟨?_, by simp [List.getLast?_append]⟩
    have := ha.1
    unfold GoogleSql.Lex.isOpen at this ⊢
    simp [List.any_append, this]
  · intro p hp; rw [hl] at hp; simp [List.getLast?_append] at hp; subst hp; rfl
  · unfold SameScript
    rw [hc, statements_append [] (core a) true (apart_semicolon (lex a.toList) none false)]
    simp [glued, statements]

end Flowtract.Whole
