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
  /-- 読み下していない部分。Lean の原文を ‹ › で囲んで、そのまま示す。 -/
  | lean
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- Where an unsplit part of each kind may stand. -/
def Cat.tokens : Cat → List Tok
  | .phrase => [.var, .const, .num, .str, .lean]
  | .clause => [.lean]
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

/-! ## Which characters may stand where

The theorems compare characters; a person compares what is drawn. Names, the words of a
template and the contents of a literal may therefore hold only characters that are drawn,
that are one character wide or more, and that are not easily taken for another. Everything
else is refused here; a name of Lean that has such a character is shown with an escape
(`\u{…}`). -/

/-- Japanese letters: hiragana, katakana (with the long sign), the ideographs. -/
def isJapanese (c : Char) : Bool :=
  let v := c.val
  (0x3041 ≤ v && v ≤ 0x3096) || (0x30a1 ≤ v && v ≤ 0x30fa) || v == 0x30fc || v == 0x3005 ||
  (0x4e00 ≤ v && v ≤ 0x9fff)

/-- Greek letters that do not look like a Latin letter. -/
def isGreek (c : Char) : Bool := "αβγδεζηθκλμξπρστφχψωΓΔΘΛΞΠΣΦΨΩ".toList.contains c

/-- A character of a name: ASCII letters and digits, some signs Lean's names have, Greek and
Japanese letters. -/
def nameChar (c : Char) : Bool :=
  c.isAlphanum || isJapanese c || isGreek c || "_-'′.!?₀₁₂₃₄₅₆₇₈₉ₐₑₓᵢⱼ\\{}".toList.contains c

/-- A character of a template or of a text in quotation marks. -/
def visible (c : Char) : Bool :=
  (0x20 ≤ c.val && c.val ≤ 0x7e) || isJapanese c || isGreek c || nameChar c ||
  "、。・：／（）「」『』〔〕［］《》＞＜≧≦＝≠−×÷→…％".toList.contains c

/-- Whether the words `w` stand somewhere in `cs`. -/
def occurs (w : Txt) : Txt → Bool
  | [] => w.isEmpty
  | c :: cs => w.isPrefixOf (c :: cs) || occurs w cs

/-- Words the logic is written with: a name that contains one could be read as more than a
name (`aとb`, `0でないa`). The particles are among them. -/
def reservedInNames : List String :=
  ["は", "が", "を", "に", "と", "で", "ない", "ならば", "または", "かつ", "すべて", "存在", "次の", "以下"]

/-- A name that can be given to a variable or shown for a definition. -/
def nameOk (cs : Txt) : Bool :=
  !cs.isEmpty && cs.all nameChar && !(cs.head?.any fun c => c.isDigit || c == '-') &&
  !(reservedInNames.any fun w => occurs w.toList cs)

/-- What is wrong with a text that is no name (`nameOk`), naming the sign or the word, and what to do.
For the messages only; `nameOk` decides. -/
def nameProblem (cs : Txt) : String :=
  let example_ := " Reword it, for example `番号つき金額` or `金額_税抜` instead of `番号と金額` or `番号・金額`."
  if cs.isEmpty then "the name is empty."
  else match cs.find? (!nameChar ·) with
  | some c => "the name `" ++ String.ofList cs ++ "` has the sign `" ++ c.toString ++
      "`, which a name cannot have (letters, digits, `_`)." ++ example_
  | none =>
    if cs.head?.any fun c => c.isDigit || c == '-' then
      "the name `" ++ String.ofList cs ++ "` begins with a digit or `-`."
    else match reservedInNames.find? fun w => occurs w.toList cs with
      | some w => "the name `" ++ String.ofList cs ++ "` holds `" ++ w ++
          "`, a word the sentences of a reading are built with (all of them: " ++ "、".intercalate reservedInNames ++ ")." ++ example_
      | none => ""

/-- Digits of a natural number, without a zero before them. -/
def numOk (cs : Txt) : Bool :=
  !cs.isEmpty && cs.all Char.isDigit && (cs.length == 1 || cs.head? != some '0')

/-- The rest of a quoted text after the opening quotation mark: it ends at the first
quotation mark that is not behind a backslash. -/
def strRest : Txt → Bool
  | [] => false
  | ['"'] => true
  | '\\' :: c :: cs => visible c && strRest cs
  | c :: cs => c != '"' && visible c && strRest cs

def strOk : Txt → Bool
  | '"' :: cs => strRest cs
  | _ => false

/-- The rest of a part that is not read: it ends at the first `›`, and holds no other sign
of this pair. No template has these signs (`visible`). -/
def leanRest : Txt → Bool
  | [] => false
  | ['›'] => true
  | c :: cs => c != '›' && c != '‹' && c != '\n' && leanRest cs

def leanOk : Txt → Bool
  | '‹' :: cs => leanRest cs
  | _ => false

/-! ### Brackets

Every unsplit part and the fixed words of every rule have their Japanese brackets in pairs.
So a part of a text that has an opening bracket without its closing one is no part of any
structure, which the search uses (`Flowtract.Reading.parse`). -/

def opensPair (c : Char) : Bool := ['「', '『', '〔', '［', '（', '《'].contains c
def closesPair (c : Char) : Bool := ['」', '』', '〕', '］', '）', '》'].contains c

/-- How many brackets are open after a text that begins with `d` open ones; nothing if one
is closed that was not opened. -/
def depth : Nat → Txt → Option Nat
  | d, [] => some d
  | d, c :: cs =>
    if opensPair c then depth (d + 1) cs
    else if closesPair c then (match d with | 0 => none | d + 1 => depth d cs)
    else depth d cs

def paired (cs : Txt) : Bool := depth 0 cs == some 0

def Rule.paired (r : Rule) : Bool := Flowtract.Reading.paired (r.head ++ r.holes.flatMap (·.2))

/-! ### The sign between the branches

`／` stands between two branches of a case distinction and nowhere else, except inside a quoted text, a
part in Lean's notation or a pair of brackets, if the words of the rules keep to that (`Rule.apart`). Then
a branch ends at the first `／` outside of these, and the search need not try the later ones
(`Flowtract.Reading.splits`). -/

/-- Where a character stands: outside of quotation marks, inside, behind a backslash inside, or in a part
in Lean's notation. -/
inductive Place where
  | out | str | esc | lean
  deriving DecidableEq, Repr

/-- One character further. The number: how many brackets are open. Nothing if a bracket is closed that was
not opened, or at a `／` outside of everything. -/
def step : Nat × Place → Char → Option (Nat × Place)
  | (d, .out), c =>
    if c = '"' then some (d, .str) else if c = '‹' then some (d, .lean)
    else if opensPair c then some (d + 1, .out)
    else if closesPair c then (match d with | 0 => none | d + 1 => some (d, .out))
    else if c = '／' ∧ d = 0 then none else some (d, .out)
  | (d, .str), c => if c = '"' then some (d, .out) else if c = '\\' then some (d, .esc) else some (d, .str)
  | (d, .esc), _ => some (d, .str)
  | (d, .lean), c => if c = '›' then some (d, .out) else some (d, .lean)

def walk : Nat × Place → Txt → Option (Nat × Place)
  | s, [] => some s
  | s, c :: cs => (step s c).bind (walk · cs)

/-- `walk` over the fixed words of the places. Every place stands outside of quotation marks, and several
branches stand in brackets. -/
def walkHoles : Nat × Place → List (Cat × Txt) → Option (Nat × Place)
  | s, [] => some s
  | s, (c, a) :: hs => if s.2 = .out ∧ (c = .branches → 0 < s.1) then (walk s a).bind (walkHoles · hs) else none

/-- Whether the fixed words of a rule have `／` between branches only. -/
def Rule.apart (r : Rule) : Bool :=
  let d := if r.cat = .branches then 1 else 0
  (walk (d, .out) r.head).bind (walkHoles · r.holes) == some (d, .out)

/-- The fixed words of a rule hold only visible characters, so no line break: a tree is one
line. -/
def Rule.drawn (r : Rule) : Bool :=
  r.head.all visible && r.holes.all (fun h => h.2.all visible)

/-- The identifier of every rule that comes from the vocabulary of a project. -/
def phraseId : String := "phrase"

/-- 意味: 読み下しの語彙。言語の決まった言い方（`language`）、定義ごとの型板（`phrases`）、名前の
まま出す定義・項目の名前の集まり。**カタログ全体で 1 つだけ使い、読む命題によって変えない。** -/
structure Grammar where
  language : List Rule
  phrases : List Rule
  isConst : Txt → Bool
  isField : Txt → Bool
  /-- 言語の規則の識別子は、どれも違い、型板の識別子とも違う。 -/
  ids : (phraseId :: language.map (·.id)).Nodup
  /-- 型板は、節か語句で、識別子で論理の言い方を名乗れない。 -/
  own : phrases.all (fun r => r.id == phraseId && (r.cat == .clause || r.cat == .phrase)) = true
  drawn : (language ++ phrases).all Rule.drawn = true
  paired : (language ++ phrases).all Rule.paired = true
  /-- 枝を区切る `／` を、どの規則も枝の間にだけ使うかどうか。1 つでも
  ほかに使う規則があれば、文法にはなるが、長い場合分けを読み戻す探索が遅くなり、仕事の量の上限（`workLimit`）に達して
  読み下しを示せなくなることがある。読み下しが間違うことはない。 -/
  apart : { b : Bool // b = true → (language ++ phrases).all Rule.apart = true }

/-- The grammar of a catalog, if the rules are as a grammar requires. -/
def Grammar.make (language phrases : List Rule) (isConst isField : Txt → Bool) : Option Grammar :=
  if ids : (phraseId :: language.map (·.id)).Nodup then
    if own : phrases.all (fun r => r.id == phraseId && (r.cat == .clause || r.cat == .phrase)) = true then
      if drawn : (language ++ phrases).all Rule.drawn = true then
        if paired : (language ++ phrases).all Rule.paired = true then
          some { language, phrases, isConst, isField, ids, own, drawn, paired, apart := ⟨_, id⟩ }
        else none
      else none
    else none
  else none

def Grammar.rules (G : Grammar) : List Rule := G.language ++ G.phrases

/-- Whether a text is an unsplit part of the given kind, where the names `scope` have been
introduced. -/
def Grammar.tokOk (G : Grammar) (scope : List Txt) (k : Tok) (cs : Txt) : Bool :=
  Flowtract.Reading.paired cs && kindOk k cs
where
  kindOk : Tok → Txt → Bool
    | .var, cs => scope.contains cs && nameOk cs
    | .name, cs => nameOk cs
    -- a name that was introduced hides a definition of the same name, as in Lean
    | .const, cs => G.isConst cs && nameOk cs && !scope.contains cs
    | .field, cs => G.isField cs && nameOk cs
    | .num, cs => numOk cs
    | .str, cs => strOk cs
    | .lean, cs => leanOk cs

/-- A name that was introduced also hides words without places that are the same (`作業パッケージ`
as the name of a variable, and as the words for its type). -/
def Rule.hidden (scope : List Txt) (r : Rule) : Bool := r.holes.isEmpty && scope.contains r.head

mutual
/-- **The structures of a grammar**: every node is one of its rules, has a part of the right
kind in every place, and a variable is named only after its name was introduced (further left
on the line, or on a line before: `scope`). -/
def Tree.Ok (G : Grammar) : Tree → List Txt → Cat → Prop
  | .tok k cs, scope, c => k ∈ c.tokens ∧ G.tokOk scope k cs = true
  | .node r ks, scope, c => (r ∈ G.rules ∧ r.hidden scope = false) ∧ r.cat = c ∧ ks.Ok G scope r.holes
def Kids.Ok (G : Grammar) : Kids → List Txt → List (Cat × Txt) → Prop
  | .nil, _, hs => hs = []
  | .cons _ _, _, [] => False
  | .cons t ks, scope, (c, _) :: hs => t.Ok G scope c ∧ ks.Ok G (t.names ++ scope) hs
end

end Flowtract.Reading
