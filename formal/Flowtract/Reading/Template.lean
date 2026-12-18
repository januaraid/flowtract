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

/-- Words that can make a definition sound like a statement of the logic. They are allowed
(a definition may be about "all rows"), and the catalog lists the phrases that have them.
A negation is listed in each of its written forms (`ない`, `無い`, `ません`, the literary `ぬ`),
so that another form of the same word does not keep a phrase out of the list. -/
def notable : List String := ["すべて", "存在", "ない", "無い", "ません", "ぬ", "いずれ", "どれも"]

/-- The literary negation `ず` (`含まず、`, `問わずに`): a `ず` before a pause or a particle
(`、`, `。`, `に`, `と`, `も`, a closing bracket or the end), and not the `ず` of `必ず`. Other
words with `ず` (`ずつ`, `はず`, `わずか`) do not count. -/
def zuNegation : Txt → Bool
  | p :: 'ず' :: rest =>
    (p != '必' && match rest with
      | [] => true
      | c :: _ => "、。にとも）」』〕］ ".toList.contains c) || zuNegation ('ず' :: rest)
  | _ :: rest => zuNegation rest
  | [] => false

/-- The notable words a text has (`notable`, and `ず` by `zuNegation`), in the order of
`notable`. -/
def notableIn (t : Txt) : List String :=
  notable.filter (fun w => occurs w.toList t) ++ (if zuNegation t then ["ず"] else [])

#guard notableIn "含まず、".toList == ["ず"] && notableIn "必ず行う".toList == [] &&
  notableIn "1 つずつ".toList == [] && notableIn "読めぬ理由".toList == ["ぬ"] &&
  notableIn "値が無いこと".toList == ["無い"]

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
  match shown.find? (fun n => !t.names.contains n) with
  | some n => .error (.missing n)
  | none =>
  if t.head.isEmpty && t.places.all (fun p => p.2.isEmpty) then .error .noWords
  else match t.wordProblem own with
  | some p => .error p
  | none => .ok ()

/-- 題名: 示すべき引数の名前が重複しなければ、検査を通った型板は、示すべき引数をちょうど 1 回ずつ使い、ほかの名前を使わない

**When the names of the parameters to be shown are distinct, an accepted template names
exactly those parameters, each once.** -/
theorem check_places {shown : List String} {t : Template} {own : Bool} (hs : shown.Nodup)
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
  next h3 =>
  have h1 : ∀ a ∈ t.names, a ∈ shown := fun a ha => by
    simpa using List.find?_eq_none.1 h1 a ha
  have h2 : ∀ a ∈ t.names, t.names.count a = 1 := fun a ha => by
    simpa using List.find?_eq_none.1 h2 a ha
  have h3 : ∀ a ∈ shown, a ∈ t.names := fun a ha => by
    simpa using List.find?_eq_none.1 h3 a ha
  have nd : t.names.Nodup := List.nodup_iff_count.2 fun a => by
    by_cases ha : a ∈ t.names
    · exact Nat.le_of_eq (h2 a ha)
    · simp [List.count_eq_zero.2 ha]
  exact (List.perm_ext_iff_of_nodup nd hs).2 fun a => ⟨h1 a, h3 a⟩

/-- The rule of a template, the kind of each place given by its name. -/
def Template.rule (t : Template) (id : String) (cat : Cat) (kind : String → Cat) : Rule :=
  { id, cat, head := t.head, holes := t.places.map fun (n, a) => (kind n, a) }

end Flowtract.Reading
