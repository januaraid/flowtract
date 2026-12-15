import Lean

/-!
# The fixed phrases

Every phrase of a reading comes from one of the tables of this module. A table entry is
chosen by the rule of the display model (`Generator.Math`), by a head constant and its
number of shown arguments, or by a constructor of the reading model — never by a name a
person chose in a specification and never by printed text. The phrases are written by
people once and are the part of a reading that no check covers: that the Japanese phrase
means what the Lean construct means is a matter of human review of these tables.

There are three tables.

* `logic` — the connectives, the quantifiers and the frame of a block.
* `relations` — the relations of the display model (`=`, `≠`, `<`, `≤`, `∈`, …), each with
  the phrase used when the two sides are shown in the other order.
* `terms` — operations of the Lean distribution and value forms of the formal package of
  Flowtract. A definition of a specification gets **no** entry here: it is shown by its own
  name, with what its author wrote about it, and can be unfolded.

A slot `{0}`, `{1}`, … is filled with the reading of the argument of that number.
-/

open Lean

namespace Readback

/-- The phrases of blocks. -/
def logic : List (String × String) := [
  ("and", "次のすべてが成り立つ。"),
  ("or", "次の少なくとも 1 つが成り立つ（2 つ以上が成り立ってもよい）。"),
  ("not", "次は成り立たない。"),
  ("iff", "次の 2 つは同値である（一方が成り立つのは、他方が成り立つとき、かつそのときに限る）。"),
  ("all", "すべての"),
  ("all-in", " に現れるすべての "),
  ("all-end", "について、"),
  ("all-then", "次が成り立つ。"),
  ("all-then-and", "次のすべてが成り立つ。"),
  ("prem-1", "次の前提が成り立つならば、"),
  ("prem-n", "次の前提がすべて成り立つならば、"),
  ("concl", "次が成り立つ。"),
  ("concl-and", "次のすべてが成り立つ。"),
  ("ex-1", " が少なくとも 1 つ存在する。"),
  ("ex-n", " の組が少なくとも 1 つ存在する。"),
  ("ex-that", "次を満たす "),
  ("ex-that-and", "次のすべてを満たす "),
  ("nested", "次の条件が成り立つ："),
  ("ex-in", "。"),
  ("ex-in-end", " に現れるもの）"),
  ("all-proof", "次の命題の証明 "),
  ("eq-some", "{0} は在り、その値は {1} である"),
  ("let", "〔{0} を {1} と置いて、{2}〕"),
  ("numeral", "{0}（{1} 型の数）"),
  ("holds", " が成り立つ"),
  ("true", "（常に成り立つ命題 True）"),
  ("false", "（決して成り立たない命題 False）"),
  ("unfold", " の定義を展開すると："),
  -- the same connectives inside one line
  ("in-imp", "（{0} ならば {1}）"),
  ("in-and", "（{0} かつ {1}）"),
  ("in-or", "（{0} または {1}）"),
  ("in-not", "（{0} ではない）"),
  ("in-iff", "（{0} と {1} は同値）"),
  ("in-all", "（すべての {0} について {1}）"),
  ("in-ex", "（ある {0} が存在して {1}）"),
  ("lam", "〔{0} を受け取り {1} を返す関数〕"),
  ("ite", "〔もし {0} ならば {1}、そうでなければ {2}〕"),
  ("proj", "{0} の {1}"),
  ("struct", "{0}〔{1}〕")]

def logicPhrase (id : String) : String :=
  ((logic.find? (·.1 == id)).map (·.2)).getD ("?" ++ id)

structure Relation where
  rule : String
  phrase : String
  /-- The phrase when the right side is read first (used when the left side is a written
  number and the right side is not: `0 < x` is read "x は 0 より大きい"). Empty: never. -/
  flipped : String := ""

def orderRel (op plain flipped : String) : List Relation :=
  ["nat", "int"].map (fun t => { rule := op ++ "-" ++ t, phrase := plain, flipped }) ++
  [{ rule := op ++ "-inst", phrase := plain ++ "（その型に定義された順序で）",
     flipped := if flipped == "" then "" else flipped ++ "（その型に定義された順序で）" }]

def relations : List Relation := [
  { rule := "eq", phrase := "{0} は {1} に等しい" },
  { rule := "ne", phrase := "{0} は {1} に等しくない" },
  { rule := "eq-true", phrase := "{0} は true である" },
  { rule := "eq-false", phrase := "{0} は false である" },
  { rule := "ne-true", phrase := "{0} は true でない" },
  { rule := "ne-false", phrase := "{0} は false でない" },
  { rule := "eq-null", phrase := "{0} は NULL である" },
  { rule := "ne-null", phrase := "{0} は NULL でない" },
  { rule := "eq-none", phrase := "{0} は「無し」である" },
  { rule := "ne-none", phrase := "{0} は「無し」でない" },
  { rule := "mem-list", phrase := "{1} は {0} に現れる" },
  { rule := "mem-inst", phrase := "{1} は {0} に属する（その型に定義された意味で）" },
  { rule := "subset-list", phrase := "{0} の要素はすべて {1} に現れる" },
  { rule := "subset-inst", phrase := "{0} は {1} に含まれる（その型に定義された意味で）" }]
  ++ orderRel "lt" "{0} は {1} より小さい" "{1} は {0} より大きい"
  ++ orderRel "le" "{0} は {1} 以下である" "{1} は {0} 以上である"
  ++ orderRel "gt" "{0} は {1} より大きい" "{1} は {0} より小さい"
  ++ orderRel "ge" "{0} は {1} 以上である" "{1} は {0} 以下である"

/-- Operations written with their symbol inside a line. -/
def symbols : List (String × String) := [
  ("add", "+"), ("sub", "−"), ("mul", "×"), ("div", "/"), ("mod", "mod"),
  ("band", "&&"), ("bor", "||"), ("beq", "=="), ("bne", "!="), ("cons", "::"),
  ("append-list", "++"), ("append-inst", "++")]

structure Phrase where
  id : String
  const : Name
  /-- Number of shown arguments. -/
  arity : Nat
  phrase : String
  /-- A condition on all arguments (the ones not shown included). -/
  guard : Array Expr → Bool := fun _ => true

def isDatum (e : Expr) : Bool := e.isConstOf `Flowtract.Sql.Datum

def terms : List Phrase := [
  -- the Lean distribution
  { id := "count", const := ``List.count, arity := 2, phrase := "{1} の中で {0} が現れる回数" },
  { id := "getElem?", const := `GetElem?.getElem?, arity := 2,
    phrase := "{0} の {1} 番目の値（先頭を 0 番目と数える。その位置に値が無ければ「無し」）" },
  { id := "null", const := ``Option.none, arity := 0, phrase := "NULL", guard := fun as => (as[0]?.map isDatum).getD false },
  { id := "none", const := ``Option.none, arity := 0, phrase := "「無し」" },
  { id := "some", const := ``Option.some, arity := 1, phrase := "「有り: {0}」" },
  { id := "filter", const := ``List.filter, arity := 2,
    phrase := "{1} のうち {0} が true になる要素だけを、順序と重複を保って残したリスト" },
  { id := "map", const := ``List.map, arity := 2,
    phrase := "{1} の各要素を {0} で写したリスト（順序と重複を保つ）" },
  { id := "take", const := ``List.take, arity := 2, phrase := "{1} の先頭 {0} 個" },
  { id := "true-b", const := ``Bool.true, arity := 0, phrase := "true" },
  { id := "false-b", const := ``Bool.false, arity := 0, phrase := "false" },
  { id := "decide", const := ``Decidable.decide, arity := 1, phrase := "〔{0} かどうかの判定〕" },
  { id := "perm", const := ``List.Perm, arity := 2,
    phrase := "{0} は {1} の並べ替え（同じ要素が同じ回数ずつ現れる）" },
  { id := "unit", const := ``Unit.unit, arity := 0, phrase := "()" },
  -- value forms of the formal package
  { id := "value-int", const := `Flowtract.Sql.Value.int, arity := 1, phrase := "NULL でない整数値 {0}" },
  { id := "value-bool", const := `Flowtract.Sql.Value.bool, arity := 1, phrase := "NULL でない真偽値 {0}" },
  { id := "value-null", const := `Flowtract.Sql.Value.null, arity := 0, phrase := "NULL" },
  { id := "datum-int", const := `Flowtract.Sql.Datum.int, arity := 1, phrase := "整数値 {0}" },
  { id := "datum-bool", const := `Flowtract.Sql.Datum.bool, arity := 1, phrase := "真偽値 {0}" },
  { id := "success", const := `Flowtract.Outcome.success, arity := 1, phrase := "成功（結果 {0}）" },
  { id := "failure", const := `Flowtract.Outcome.failure, arity := 0, phrase := "失敗" },
  { id := "divergence", const := `Flowtract.Outcome.divergence, arity := 0, phrase := "停止しない実行" }]

def findTerm (c : Name) (shown : Nat) (args : Array Expr) : Option Phrase :=
  terms.find? fun p => p.const == c && p.arity == shown && p.guard args

/-- A constant with a fixed phrase is not unfolded. -/
def hasPhrase (c : Name) : Bool := terms.any (·.const == c)

/-- Every phrase with its id, for the reference and for the check that no two rules share
a phrase. -/
def allPhrases : List (String × String) :=
  logic ++ relations.flatMap (fun r =>
    [(r.rule, r.phrase)] ++ (if r.flipped == "" then [] else [(r.rule ++ "~", r.flipped)]))
  ++ terms.map (fun p => (p.id, p.phrase)) ++ symbols.map (fun (r, s) => ("sym-" ++ r, s))

end Readback
