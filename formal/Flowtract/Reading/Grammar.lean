/-!
# Flowtract.Reading.Grammar — the words of a reading, as a grammar with templates

A *reading* shows a formal proposition as text a person can read without knowing Lean. This
module fixes what such a text is, without saying anything about a natural language and
without mentioning Lean terms: a text is written from a **tree** whose nodes are *rules* of a
grammar, and a rule is a template — fixed words with places for smaller trees.

* The logical structure of a proposition is the tree (which rule stands where, and what
  stands in its places). The identifiers of the rules (`all`, `given`, `every`, …) are the
  structure; their words are a table of one language (`Flowtract.Reading.Ja`).
* The words of a project (its *vocabulary*) are further rules of the same kind.

`Tree.text` is the only function that writes words. The way back — from the characters to
the tree — is `Flowtract.Reading.Parse`.
-/

namespace Flowtract.Reading

/-- 意味: 読み下しの文字の列。 -/
abbrev Txt := List Char

/-- 意味: 文の部品の種類。どの種類の部品を置ける場所かを、型板の穴ごとに決める。 -/
inductive Cat where
  /-- 1 行の文。 -/
  | line
  /-- 命題を述べる節（文の終わりの形。「…に等しい」）。 -/
  | clause
  /-- 値や物を指す語句。 -/
  | phrase
  /-- 読点で区切った語句の並び。 -/
  | phrases
  /-- 新しく名前を付ける対象の並び。 -/
  | binders
  /-- 新しく名前を付ける対象 1 つ。 -/
  | binder
  /-- 項目と値の組の並び（構造体を書くとき、更新するとき）。 -/
  | changes
  /-- 項目と値の組 1 つ。 -/
  | change
  /-- 構造体の項目。 -/
  | field
  /-- 1 行の中の場合分けの枝の並び。 -/
  | branches
  /-- 1 行の中の場合分けの枝 1 つ。 -/
  | branch
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- 意味: それ以上分けない部品の種類。 -/
inductive Tok where
  /-- 前に名前を付けた対象を指す名前。 -/
  | var
  /-- 新しく付ける名前。 -/
  | name
  /-- 定義の名前（型板の無いもの）。 -/
  | const
  /-- 構造体の項目の名前。 -/
  | field
  /-- 自然数の数字。 -/
  | num
  /-- 文字列（引用符つき）。 -/
  | str
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- Where an unsplit part of each kind may stand. -/
def Cat.tokens : Cat → List Tok
  | .phrase => [.var, .const, .num, .str]
  | .binder => [.name]
  | .field => [.field]
  | _ => []

/-- 意味: 文法の規則。決まった語（`head`）と、部品を置く場所とその後に続く決まった語の並び
（`holes`）。`{db} が {schema} に適合する` という型板は、`head` が空、`holes` が 2 つの規則である。 -/
structure Rule where
  id : String
  cat : Cat
  head : Txt
  holes : List (Cat × Txt)
  deriving DecidableEq, Repr, Inhabited

/-- The last fixed character of a rule, if it ends in a fixed word. -/
def lastFixed : Txt → List (Cat × Txt) → Option Char
  | a, [] => a.getLast?
  | _, (_, a) :: hs => lastFixed a hs

def Rule.last (r : Rule) : Option Char := lastFixed r.head r.holes

mutual
/-- 意味: 読み下しの 1 行の構造。どの規則を使い、その穴に何を置いたか。 -/
inductive Tree where
  | tok (kind : Tok) (text : Txt)
  | node (rule : Rule) (kids : Kids)
/-- The trees in the places of a rule, in order. -/
inductive Kids where
  | nil
  | cons (t : Tree) (rest : Kids)
end

instance : Inhabited Tree := ⟨.tok .num []⟩
instance : Inhabited Kids := ⟨.nil⟩

mutual
/-- **The words of a tree.** Nothing else writes a character of a reading. -/
def Tree.text : Tree → Txt
  | .tok _ cs => cs
  | .node r ks => r.head ++ ks.fill r.holes
/-- The words of the trees in the places of a rule, each followed by the fixed words. -/
def Kids.fill : Kids → List (Cat × Txt) → Txt
  | .nil, _ => []
  | .cons _ _, [] => []
  | .cons t ks, (_, after) :: hs => t.text ++ (after ++ ks.fill hs)
end

mutual
/-- The names a tree introduces, the last one first. -/
def Tree.names : Tree → List Txt
  | .tok k cs => if k = .name then [cs] else []
  | .node _ ks => ks.names
def Kids.names : Kids → List Txt
  | .nil => []
  | .cons t ks => ks.names ++ t.names
end

/-- Signs that separate the parts of a line; a name contains none of them, no space and no
control character. -/
def isSeparator (c : Char) : Bool :=
  c.val ≤ 0x20 || "、。「」［］（）：　・".toList.contains c

/-- A name that can be given to a variable. -/
def nameOk (cs : Txt) : Bool := !cs.isEmpty && cs.all (!isSeparator ·)

/-- Digits of a natural number. -/
def numOk (cs : Txt) : Bool := !cs.isEmpty && cs.all Char.isDigit

/-- The rest of a quoted text after the opening quotation mark: it ends at the first
quotation mark that is not behind a backslash, and contains no line break. -/
def strRest : Txt → Bool
  | [] => false
  | ['"'] => true
  | '\\' :: c :: cs => c != '\n' && strRest cs
  | c :: cs => c != '"' && c != '\n' && strRest cs

def strOk : Txt → Bool
  | '"' :: cs => strRest cs
  | _ => false

/-- The fixed words of a rule contain no line break: a tree is one line. -/
def Rule.oneLine (r : Rule) : Bool :=
  !r.head.contains '\n' && r.holes.all (fun h => !h.2.contains '\n')

/-- 意味: 読み下しの語彙。規則（言語の決まった言い方と、作者の型板）と、名前のまま出す定義・項目の
名前の集まり。カタログ全体で 1 つだけ使う。 -/
structure Grammar where
  rules : List Rule
  isConst : Txt → Bool
  isField : Txt → Bool
  oneLine : rules.all Rule.oneLine = true

/-- Whether a text is an unsplit part of the given kind, where the names `scope` have been
introduced. -/
def Grammar.tokOk (G : Grammar) (scope : List Txt) : Tok → Txt → Bool
  | .var, cs => scope.contains cs && !cs.contains '\n'
  | .name, cs => nameOk cs
  | .const, cs => G.isConst cs && !cs.contains '\n'
  | .field, cs => G.isField cs && !cs.contains '\n'
  | .num, cs => numOk cs
  | .str, cs => strOk cs

mutual
/-- **The structures of a grammar**: every node is one of its rules, has a part of the right
kind in every place, and a variable is named only after its name was introduced (further left
on the line, or on a line before: `scope`). -/
def Tree.Ok (G : Grammar) : Tree → List Txt → Cat → Prop
  | .tok k cs, scope, c => k ∈ c.tokens ∧ G.tokOk scope k cs = true
  | .node r ks, scope, c => r ∈ G.rules ∧ r.cat = c ∧ ks.Ok G scope r.holes
def Kids.Ok (G : Grammar) : Kids → List Txt → List (Cat × Txt) → Prop
  | .nil, _, hs => hs = []
  | .cons _ _, _, [] => False
  | .cons t ks, scope, (c, _) :: hs => t.Ok G scope c ∧ ks.Ok G (t.names ++ scope) hs
end

end Flowtract.Reading
