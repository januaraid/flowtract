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

end Flowtract.Whole
