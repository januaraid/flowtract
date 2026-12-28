import Flowtract.Reading.Grammar

/-!
# Flowtract.Reading.Template — templates with named places

A template is written as a text with names in braces, `{db} が {schema} に適合する`. The
names are the parameters of the Lean term the template stands for. `Template.check` accepts
a template only if it names **every** parameter that has to be shown, names each **once**,
names nothing else, and has at least one fixed character; `check_places` proves that this is
what acceptance means. That a name stands for a parameter of the right type needs no check
of its own: the term is a Lean function of the parameters, checked by Lean.

Not checked, and not checkable here: that the words say what the term means.
-/

namespace Flowtract.Reading

/-- 意味: 型板。決まった語と、名前の付いた穴の並び。 -/
structure Template where
  head : Txt
  /-- The places in the order they are written, each with the fixed words after it. -/
  places : List (String × Txt)
  deriving DecidableEq, Repr, Inhabited

def Template.names (t : Template) : List String := t.places.map (·.1)

/-- 意味: 型板が断られる理由。 -/
inductive TemplateProblem where
  /-- `{` と `}` が組になっていないか、入れ子になっている。 -/
  | braces
  /-- Lean の項に無い引数の名前。 -/
  | unknown (name : String)
  /-- 同じ引数が 2 回以上ある。 -/
  | repeated (name : String)
  /-- 示すべき引数のうち 2 つが同じ名前なので、どちらを指すか決まらない。 -/
  | sameName (name : String)
  /-- 示すべき引数が無い。 -/
  | missing (name : String)
  /-- 決まった語が 1 文字も無い。 -/
  | noWords
  /-- 画面で見えないか、別の文字に見える文字がある。 -/
  | character (c : Char)
  /-- 空白が 2 つ続くか、端にある。 -/
  | spaces
  /-- 括弧が組になっていない。 -/
  | brackets
  /-- 論理の言い方に使う語がある。 -/
  | logicWord (w : String)
  deriving DecidableEq, Repr

def TemplateProblem.message : TemplateProblem → String
  | .braces => "the braces of the template do not pair up"
  | .unknown n => s!"the template names {n}, which is not a parameter that is shown"
  | .repeated n => s!"the template names the parameter {n} more than once"
  | .sameName n => s!"two parameters that are shown have the name {n}: rename one of them"
  | .missing n => s!"the template does not name the parameter {n}"
  | .noWords => "the template has no fixed word"
  | .character c => s!"the template has a character that is not allowed: U+{String.ofList (Nat.toDigits 16 c.toNat)}"
  | .spaces => "the template has two spaces in a row or one at an end"
  | .brackets => "the brackets of the template do not pair up"
  | .logicWord w => s!"the template has words that are kept for the logic of a reading: {w}"

/-- The fixed words of a template, with a space for every place. -/
def Template.words (t : Template) : Txt := t.head ++ t.places.flatMap fun p => '□' :: p.2

def closes : Char → Option Char
  | '）' => some '（' | '」' => some '「' | '』' => some '『' | '〕' => some '〔' | '］' => some '［'
  | '》' => some '《' | ')' => some '(' | ']' => some '[' | _ => none

/-- Whether every bracket is closed by its counterpart, in order. -/
def balanced : Txt → List Char → Bool
  | [], st => st.isEmpty
  | c :: cs, st =>
    if "（「『〔［《([".toList.contains c then balanced cs (c :: st)
    else match closes c with
      | none => balanced cs st
      | some o => match st with
        | x :: st => x == o && balanced cs st
        | [] => false

def spacesOk : Txt → Bool
  | ' ' :: ' ' :: _ => false
  | [' '] => false
  | _ :: cs => spacesOk cs
  | [] => true

/-- Words of the logic, and the brackets that show what belongs together: no template of a
project may have them, so that nothing a project writes looks like a part of the logic. -/
def reservedInTemplates : List String :=
  ["または", "かつ", "ならば", "。", "「", "」", "《", "》", "〔", "〕", "［", "］"]

/-- A notable word: its written form, the words it does not count after (`notAfter`: the `ず`
of `必ず`, the `ない` of `少ない`) and the words it does not count before (`notBefore`: the `ず`
of `ずつ`, the `未` of `未満`). An occurrence counts when neither is next to it. -/
structure Notable where
  word : String
  notAfter : List String := []
  notBefore : List String := []

/-- Words that can make a definition sound like a statement of the logic. They are allowed
(a definition may be about "all rows"), and the catalog lists the phrases that have them, so
that a reader is told that a negation or a quantifier stands in the words of a definition.
The list, exactly (a text is matched against the written forms, not against their meaning):

* quantifiers: `すべて`, `存在`, `いずれ`, `どれも`;
* the negation of a verb or an adjective, in each written form: `ない` (not in `少ない`),
  `無い`, `ません`, the literary `ぬ`, the forms that go on: `なく` (`でなく`, `ではなく`, `なくても`;
  not in `少なく`), `なけれ` (`なければ`), `無く`, `無け` (`無ければ`), and the literary `ず` (`含まず`,
  `回避せず`, `問わず`; not in `必ず`, `はず`, `ずつ`, `ずれ` — `いずれ` is listed above —, `ずっと`,
  and not before `か` — `わずか`; the adverb `まず` is matched, since `含まず` cannot be told apart
  from it by the letters);
* a negation as a noun: `なし` and `無し` (not `値なし`, the fixed word of a value that is absent,
  which says that there is no value and is no negation of a statement);
* `以外` (`値{d}以外`: the negation of an equality);
* the prefixes of negation `未` (`未定義`, `未確認`; not `未満`, a comparison), `不` (`不明`,
  `不足`), `非` (`非負`; not `非常`);
* the verbs of difference `違う`, `違わ`, `違っ` (not in `食い違`, a conflict of two things) and
  `異な` (`異なる`) — a difference is the negation of an equality. The noun `違い` is not listed.

A form not in this list is not matched (another spelling of a negation, a negation written
with katakana, a negation by a noun such as `欠如`). -/
def notable : List Notable :=
  [{ word := "すべて" }, { word := "存在" }, { word := "いずれ" }, { word := "どれも" },
   { word := "ない", notAfter := ["少"] }, { word := "無い" }, { word := "ません" }, { word := "ぬ" },
   { word := "なく", notAfter := ["少"] }, { word := "なけれ" }, { word := "無く" }, { word := "無け" },
   { word := "ず", notAfter := ["必", "は"], notBefore := ["つ", "れ", "っ", "か"] },
   { word := "なし", notAfter := ["値"] }, { word := "無し" },
   { word := "以外" },
   { word := "未", notBefore := ["満"] }, { word := "不" }, { word := "非", notBefore := ["常"] },
   { word := "違う" }, { word := "違わ" }, { word := "違っ", notAfter := ["食い"] }, { word := "異な" }]

/-- Whether the word stands in the text `t` where it counts; `pre` is the text before `t`,
reversed. -/
def Notable.occursIn (n : Notable) (pre : Txt) : Txt → Bool
  | [] => false
  | c :: cs =>
    (n.word.toList.isPrefixOf (c :: cs) &&
      !n.notAfter.any (fun x => x.toList.reverse.isPrefixOf pre) &&
      !n.notBefore.any (fun y => y.toList.isPrefixOf ((c :: cs).drop n.word.length))) ||
    n.occursIn (c :: pre) cs

/-- The notable words a text has, in the order of `notable`. -/
def notableIn (t : Txt) : List String :=
  (notable.filter (fun n => n.occursIn [] t)).map (·.word)

#guard notableIn "含まず、".toList == ["ず"] && notableIn "必ず行う".toList == [] &&
  notableIn "1 つずつ".toList == [] && notableIn "読めぬ理由".toList == ["ぬ"] &&
  notableIn "値が無いこと".toList == ["無い"]
#guard notableIn "回避せず対応外と報告する".toList == ["ず"] && notableIn "あるはずの値".toList == [] &&
  notableIn "わずかな差".toList == [] && notableIn "問わず".toList == ["ず"]
#guard notableIn "{v}は NULL でなく".toList == ["なく"] && notableIn "少なくとも1つ".toList == [] &&
  notableIn "少ない".toList == [] && notableIn "決まらなければ値なし".toList == ["なけれ"] &&
  notableIn "無ければ値なし".toList == ["無け"] && notableIn "根拠なしと".toList == ["なし"]
#guard notableIn "値{d}以外である".toList == ["以外"] && notableIn "未定義".toList == ["未"] &&
  notableIn "3 未満".toList == [] && notableIn "不明".toList == ["不"] && notableIn "非負".toList == ["非"] &&
  notableIn "非常に".toList == []
#guard notableIn "型が違う".toList == ["違う"] && notableIn "食い違っている".toList == [] &&
  notableIn "証明と反例の食い違い".toList == [] && notableIn "異なる値".toList == ["異な"] &&
  notableIn "いずれか".toList == ["いずれ"]

/-- What is wrong with the words of a template: for every template, and for one of a project. -/
def Template.wordProblem (own : Bool) (t : Template) : Option TemplateProblem :=
  let w := t.head ++ t.places.flatMap (·.2)
  match w.find? (!visible ·) with
  | some c => some (.character c)
  | none =>
  if t.head.head? == some ' ' || !spacesOk t.words then some .spaces
  else if !balanced t.words [] then some .brackets
  else if own then (reservedInTemplates.find? fun x => occurs x.toList t.words).map .logicWord
  else none

/-- Fixed words up to the next `{` or the end: the words and what follows the brace. -/
def scanWords : Txt → Option (Txt × Option Txt)
  | [] => some ([], none)
  | '{' :: cs => some ([], some cs)
  | '}' :: _ => none
  | c :: cs => (scanWords cs).map fun (a, r) => (c :: a, r)

/-- A name up to `}`. -/
def scanName : Txt → Option (Txt × Txt)
  | [] => none
  | '}' :: cs => some ([], cs)
  | '{' :: _ => none
  | c :: cs => (scanName cs).map fun (a, r) => (c :: a, r)

def scanPlaces : Nat → Txt → Option (List (String × Txt))
  | 0, _ => none
  | fuel + 1, cs => do
    let (name, rest) ← scanName cs
    let (words, more) ← scanWords rest
    match more with
    | none => some [(String.ofList name, words)]
    | some cs' => do
      let ps ← scanPlaces fuel cs'
      some ((String.ofList name, words) :: ps)

def Template.ofText (s : String) : Option Template := do
  let cs := s.toList
  let (head, more) ← scanWords cs
  match more with
  | none => some ⟨head, []⟩
  | some rest => do
    let ps ← scanPlaces (cs.length + 1) rest
    some ⟨head, ps⟩

/-- 意味: 型板の検査。`shown` は、示さなければならない引数の名前。 -/
def Template.check (shown : List String) (t : Template) (own : Bool := true) : Except TemplateProblem Unit :=
  match t.names.find? (fun n => !shown.contains n) with
  | some n => .error (.unknown n)
  | none =>
  match t.names.find? (fun n => t.names.count n ≠ 1) with
  | some n => .error (.repeated n)
  | none =>
  match shown.find? (fun n => shown.count n ≠ 1) with
  | some n => .error (.sameName n)
  | none =>
  match shown.find? (fun n => !t.names.contains n) with
  | some n => .error (.missing n)
  | none =>
  if t.head.isEmpty && t.places.all (fun p => p.2.isEmpty) then .error .noWords
  else match t.wordProblem own with
  | some p => .error p
  | none => .ok ()

/-- 題名: 検査を通った型板は、示すべき引数をちょうど 1 回ずつ使い、ほかの名前を使わない

**An accepted template names exactly the parameters to be shown, each once.** Parameters of the same name are refused. -/
theorem check_places {shown : List String} {t : Template} {own : Bool}
    (h : t.check shown own = .ok ()) : t.names.Perm shown := by
  simp only [Template.check] at h
  split at h
  · cases h
  next h1 =>
  split at h
  · cases h
  next h2 =>
  split at h
  · cases h
  next h4 =>
  split at h
  · cases h
  next h3 =>
  have h1 : ∀ a ∈ t.names, a ∈ shown := fun a ha => by
    simpa using List.find?_eq_none.1 h1 a ha
  have h2 : ∀ a ∈ t.names, t.names.count a = 1 := fun a ha => by
    simpa using List.find?_eq_none.1 h2 a ha
  have h3 : ∀ a ∈ shown, a ∈ t.names := fun a ha => by
    simpa using List.find?_eq_none.1 h3 a ha
  have hs : shown.Nodup := List.nodup_iff_count.2 fun a => by
    by_cases ha : a ∈ shown
    · exact Nat.le_of_eq (by simpa using List.find?_eq_none.1 h4 a ha)
    · simp [List.count_eq_zero.2 ha]
  have nd : t.names.Nodup := List.nodup_iff_count.2 fun a => by
    by_cases ha : a ∈ t.names
    · exact Nat.le_of_eq (h2 a ha)
    · simp [List.count_eq_zero.2 ha]
  exact (List.perm_ext_iff_of_nodup nd hs).2 fun a => ⟨h1 a, h3 a⟩

/-- The rule of a template, the kind of each place given by its name. -/
def Template.rule (t : Template) (id : String) (cat : Cat) (kind : String → Cat) : Rule :=
  { id, cat, head := t.head, holes := t.places.map fun (n, a) => (kind n, a) }

end Flowtract.Reading
