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
  /-- 改行がある。 -/
  | lineBreak
  deriving DecidableEq, Repr

def TemplateProblem.message : TemplateProblem → String
  | .braces => "the braces of the template do not pair up"
  | .unknown n => s!"the template names {n}, which is not a parameter that is shown"
  | .repeated n => s!"the template names the parameter {n} more than once"
  | .missing n => s!"the template does not name the parameter {n}"
  | .noWords => "the template has no fixed word"
  | .lineBreak => "the template contains a line break"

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
def Template.check (shown : List String) (t : Template) : Except TemplateProblem Unit :=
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
  else if t.head.contains '\n' || t.places.any (fun p => p.2.contains '\n') then .error .lineBreak
  else .ok ()

/-- **An accepted template names exactly the parameters that have to be shown, each once.** -/
theorem check_places {shown : List String} {t : Template} (hs : shown.Nodup)
    (h : t.check shown = .ok ()) : t.names.Perm shown := by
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
