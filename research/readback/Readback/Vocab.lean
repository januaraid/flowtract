import Lean

/-!
# The fixed phrases

Every phrase of a reading comes from one of the tables of this module. A table entry is
chosen by the rule of the display model (`Generator.Math`), by a head constant and its
number of shown arguments, or by a constructor of the reading model — never by a name a
person chose in a specification and never by printed text.

**Rule for a phrase keyed on a head constant.** A phrase may say only what holds for every
term it is chosen for. Where the head constant is a method of a type class, or its meaning
depends on an instance argument that is not shown (`getElem?`, `List.count` through its
`BEq`), the entry has a `guard` on the instance (and on the types) for which the phrase was
written; a term of that head whose arguments satisfy no guard gets **no** phrase and stays
in Lean's notation with the reason `instance-without-phrase` (`guardedOnly`). The rules of
the display model for `∈`, `⊆`, `++`, the order relations and the arithmetic operations are
chosen by the instance already (`-list`/`-inst`, `-nat`/`-int`/`-inst`); the reading says
which one it is wherever the result can depend on it (`arithNotes`, the phrases of the
`-inst` rules). The phrases are written by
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
  ("not-and", "次の「すべてが成り立つ」は成り立たない（どれも成り立たない、という意味ではない）。"),
  ("iff", "次の 2 つは同値である（一方が成り立つのは、他方が成り立つとき、かつそのときに限る）。"),
  ("all", "すべての"),
  ("all-in", " に現れるすべての "),
  ("all-in-note", "（1 つも現れなければ何も求めない）"),
  ("prem-named", "次の前提（後の式では、この前提の証明を {0} と呼ぶ）："),
  ("in-imp-named", "（{0}（この前提の証明を {1} と呼ぶ）ならば {2}）"),
  ("type-arg", "［型引数 {0} := {1}］"),
  ("hidden-arg", "［書かれていない引数 {0} := {1}］"),
  ("inst-arg", "［既定でないインスタンス {0} := {1}］"),
  ("level-arg", "［宇宙レベル {0} := {1}］"),
  ("num-nat", "{0}（自然数）"),
  ("num-int", "{0}（整数）"),
  ("lean-names", "Lean 記法の部分に出る名前（完全な名前）： "),
  ("names", "この読み下しに出る名前（短い名前 ＝ 完全な名前）： "),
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
  ("eq-some", "{0} は「有り」であり、その中身は {1} である"),
  ("eq-some-datum", "{0} は NULL でなく、その値は {1} である"),
  ("let", "〔{0} を {1} と置いて、{2}〕"),
  ("numeral", "{0}（{1} 型の数）"),
  ("holds", " が成り立つ"),
  ("true", "（常に成り立つ命題 True）"),
  ("false", "（決して成り立たない命題 False）"),
  ("unfold", " の定義を展開すると："),
  -- the same connectives inside one line
  ("in-imp", "（{0} ならば {1}）"),
  ("in-and", "（{0} かつ {1}）"),
  ("in-or", "（{0} または {1}。両方でもよい）"),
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

def isDatum (e : Expr) : Bool := e.isConstOf `Flowtract.GoogleSql.Datum

/-- What the reading says after an arithmetic operation whose result depends on the type:
the wording of the symbol reference of the catalog (`Generator.Math.rules`, field `mean`),
shortened only by leaving out the reference to the page. -/
def arithNotes : List (String × String) := [
  ("sub-nat", "（自然数の減算。引く数の方が大きいときは 0 になる）"),
  ("sub-int", "（整数の減算）"),
  ("div-nat", "（自然数の除算。余りは切り捨てる。0 で割った結果は 0 と定義されている）"),
  ("div-int", "（整数の除算。結果は整数で、丸め方と 0 で割ったときの値は Lean の整数の定義による）"),
  ("mod-nat", "（自然数の割り算の余り。0 で割った余りは、割られる数そのものと定義されている）"),
  ("mod-int", "（整数の割り算の余り。符号の扱いは Lean の整数の定義による）"),
  ("add-inst", "（自然数・整数の標準の加算ではない。意味はその型に与えられた定義で決まる）"),
  ("sub-inst", "（自然数・整数の標準の減算ではない。意味はその型に与えられた定義で決まる）"),
  ("mul-inst", "（自然数・整数の標準の乗算ではない。意味はその型に与えられた定義で決まる）"),
  ("div-inst", "（自然数・整数の標準の除算ではない。意味はその型に与えられた定義で決まる）"),
  ("mod-inst", "（自然数・整数の標準の余りではない。意味はその型に与えられた定義で決まる）"),
  ("append-string", "（文字列の連結）"),
  ("append-inst", "（リスト以外の型の連結。意味はその型の定義で決まる）"),
  ("beq", "（その型に定義された == による判定）"),
  ("bne", "（その型に定義された == による判定の否定）")]

def arithNote (rule : String) : Option String := (arithNotes.find? (·.1 == rule)).map (·.2)

/-- The instance argument is the application of this instance constant. -/
def instIs (e : Option Expr) (inst : Name) : Bool := (e.map (·.getAppFn.isConstOf inst)).getD false

/-- `getElem?` of a list or an array at a position (`Nat`). -/
def indexGuard (as : Array Expr) : Bool :=
  (as[1]?.map (·.isConstOf ``Nat)).getD false &&
  (instIs as[4]? `List.instGetElem?NatLtLength || instIs as[4]? `Array.instGetElem?NatLtSize)

/-- `getElem?` of a hash map at a key. -/
def lookupGuard (as : Array Expr) : Bool := instIs as[4]? `Std.HashMap.instGetElem?Mem

/-- A `BEq` instance whose `==` agrees with `=`, recognised by its form: the instance that
decidable equality gives, and the instances of lists, of `Option` and of pairs built from
such instances. That these library instances compare component by component (and so agree
with `=` when their components do) is a fact about the Lean distribution that the program
does not check. Any other instance — also one that happens to be lawful — is not
recognised, and the reading then says that the type's own `==` decides. -/
partial def eqLike (inst : Expr) : Bool :=
  let args := inst.getAppArgs
  match inst.getAppFn with
  | .const c _ =>
    if c == ``instBEqOfDecidableEq then true
    else if c == `List.instBEq || c == `instBEqOption then (args[1]?.map eqLike).getD false
    else if c == `instBEqProd then (args[2]?.map eqLike).getD false && (args[3]?.map eqLike).getD false
    else false
  | _ => false

/-- `List.count` with an equality test that agrees with `=`. -/
def countEqGuard (as : Array Expr) : Bool := (as[1]?.map eqLike).getD false

def terms : List Phrase := [
  -- the Lean distribution
  { id := "count", const := ``List.count, arity := 2, phrase := "{1} の中で {0} が現れる回数", guard := countEqGuard },
  { id := "count-beq", const := ``List.count, arity := 2,
    phrase := "{1} の中で {0} が現れる回数（等しいかどうかは、その型に定義された == で判定する）" },
  { id := "getElem?", const := `GetElem?.getElem?, arity := 2, guard := indexGuard,
    phrase := "{0} の {1} 番目の値（先頭を 0 番目と数える。その位置に値が無ければ「無し」）" },
  { id := "getElem?-map", const := `GetElem?.getElem?, arity := 2, guard := lookupGuard,
    phrase := "対応表 {0} でキー {1} に対応する値（そのキーが無ければ「無し」）" },
  { id := "null", const := ``Option.none, arity := 0, phrase := "NULL", guard := fun as => (as[0]?.map isDatum).getD false },
  { id := "none", const := ``Option.none, arity := 0, phrase := "「無し」" },
  { id := "some-datum", const := ``Option.some, arity := 1, phrase := "NULL でない値（{0}）",
    guard := fun as => (as[0]?.map isDatum).getD false },
  { id := "some", const := ``Option.some, arity := 1, phrase := "「有り: {0}」" },
  { id := "isSome", const := ``Option.isSome, arity := 1, phrase := "〔{0} が「有り」かどうかの判定〕" },
  { id := "isNone", const := ``Option.isNone, arity := 1, phrase := "〔{0} が「無し」かどうかの判定〕" },
  { id := "nodup", const := ``List.Nodup, arity := 1, phrase := "{0} には同じ値が 2 回以上は現れない" },
  { id := "any", const := ``List.any, arity := 2,
    phrase := "〔{0} の要素の少なくとも 1 つで {1} が true になるかどうかの判定（要素が無ければ false）〕" },
  { id := "all-b", const := ``List.all, arity := 2,
    phrase := "〔{0} のすべての要素で {1} が true になるかどうかの判定（要素が無ければ true）〕" },
  { id := "filter", const := ``List.filter, arity := 2,
    phrase := "{1} のうち {0} が true になる要素だけを、順序と重複を保って残したリスト" },
  { id := "map", const := ``List.map, arity := 2,
    phrase := "{1} の各要素を {0} で写したリスト（順序と重複を保つ）" },
  { id := "take", const := ``List.take, arity := 2, phrase := "{1} の先頭から最大 {0} 個の要素を、順序を保って取り出したリスト" },
  { id := "true-b", const := ``Bool.true, arity := 0, phrase := "true" },
  { id := "false-b", const := ``Bool.false, arity := 0, phrase := "false" },
  { id := "decide", const := ``Decidable.decide, arity := 1, phrase := "〔{0} かどうかの判定〕" },
  { id := "perm", const := ``List.Perm, arity := 2,
    phrase := "{0} は {1} の並べ替え（同じ要素が同じ回数ずつ現れる）" },
  { id := "nat-cast-int", const := ``Nat.cast, arity := 1, phrase := "自然数 {0} を整数として見た値",
    guard := fun as => (as[1]?.map (·.isConstOf `instNatCastInt)).getD false },
  { id := "neg-int", const := ``Neg.neg, arity := 1, phrase := "−{0}",
    guard := fun as => (as[1]?.map (·.isConstOf `Int.instNegInt)).getD false },
  { id := "unit", const := ``Unit.unit, arity := 0, phrase := "()" },
  -- value forms of the formal package
  { id := "value-int", const := `Flowtract.GoogleSql.Value.int, arity := 1, phrase := "NULL でない整数値 {0}" },
  { id := "value-bool", const := `Flowtract.GoogleSql.Value.bool, arity := 1, phrase := "NULL でない真偽値 {0}" },
  { id := "value-null", const := `Flowtract.GoogleSql.Value.null, arity := 0, phrase := "NULL" },
  { id := "datum-int", const := `Flowtract.GoogleSql.Datum.int, arity := 1, phrase := "整数値 {0}" },
  { id := "datum-bool", const := `Flowtract.GoogleSql.Datum.bool, arity := 1, phrase := "真偽値 {0}" },
  { id := "success", const := `Flowtract.Outcome.success, arity := 1, phrase := "成功（結果 {0}）" },
  { id := "failure", const := `Flowtract.Outcome.failure, arity := 0, phrase := "失敗" },
  { id := "divergence", const := `Flowtract.Outcome.divergence, arity := 0, phrase := "停止しない実行" }]

def findTerm (c : Name) (shown : Nat) (args : Array Expr) : Option Phrase :=
  terms.find? fun p => p.const == c && p.arity == shown && p.guard args

/-- A head constant all of whose phrases have a guard for this number of shown arguments:
when no guard holds, the term gets no phrase (it is not shown as a named call either). -/
def guardedOnly (c : Name) (shown : Nat) (args : Array Expr) : Bool :=
  let ps := terms.filter fun p => p.const == c && p.arity == shown
  !ps.isEmpty && !ps.any (·.guard args)

/-- The phrase of a field of the Lean distribution. -/
def projPhrases : List (String × String × String) := [
  ("fst", "Prod.fst", "{0} の第 1 成分"), ("snd", "Prod.snd", "{0} の第 2 成分")]

/-- A constant with a fixed phrase is not unfolded. -/
def hasPhrase (c : Name) : Bool := terms.any (·.const == c)

/-- Every phrase with its id, for the reference and for the check that no two rules share
a phrase. -/
def allPhrases : List (String × String) :=
  logic ++ relations.flatMap (fun r =>
    [(r.rule, r.phrase)] ++ (if r.flipped == "" then [] else [(r.rule ++ "~", r.flipped)]))
  ++ terms.map (fun p => (p.id, p.phrase)) ++ symbols.map (fun (r, s) => ("sym-" ++ r, s))
  ++ arithNotes.map (fun (r, s) => ("note-" ++ r, s))
  ++ projPhrases.map (fun (id, _, s) => ("proj-" ++ id, s))

end Readback
