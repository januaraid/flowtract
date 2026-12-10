/-!
# Flowtract.Html — escaping of text placed into HTML
(REQ-30; viewer)

Requirement text, SQL, Lean source, identifiers, AI explanations and error messages are
untrusted input. When any of it is shown in the HTML review view it is placed there as
**text**, through `escape`. Two properties are needed, and both are proved:

* **No markup**: the escaped text contains none of `<`, `>`, `"`, `'`
  (`escape_no_markup`), so it can neither open a tag nor leave a quoted attribute value.
* **Fidelity**: decoding the five character references gives back exactly the original
  text (`unescape_escape`); what the reader sees is what was stored, character for
  character.

`escape` is valid for element content and for quoted attribute values only. It does not
make text safe inside a script, a style sheet, an unquoted attribute, a URL or an event
handler; the view must never place untrusted text in such a position. That, and the
decoding done by the browser, are obligations of the viewer and an external trust
boundary.
-/

namespace Flowtract.Html

def escapeChar (c : Char) : List Char :=
  if c = '&' then ['&', 'a', 'm', 'p', ';']
  else if c = '<' then ['&', 'l', 't', ';']
  else if c = '>' then ['&', 'g', 't', ';']
  else if c = '"' then ['&', 'q', 'u', 'o', 't', ';']
  else if c = '\'' then ['&', '#', '3', '9', ';']
  else [c]

def escapeChars : List Char → List Char
  | [] => []
  | c :: cs => escapeChar c ++ escapeChars cs

/-- Text as it is written into HTML. -/
def escape (s : String) : String := String.ofList (escapeChars s.toList)

/-- Decoding of the five character references `escape` writes. -/
def unescapeChars : List Char → List Char
  | '&' :: 'a' :: 'm' :: 'p' :: ';' :: r => '&' :: unescapeChars r
  | '&' :: 'l' :: 't' :: ';' :: r => '<' :: unescapeChars r
  | '&' :: 'g' :: 't' :: ';' :: r => '>' :: unescapeChars r
  | '&' :: 'q' :: 'u' :: 'o' :: 't' :: ';' :: r => '"' :: unescapeChars r
  | '&' :: '#' :: '3' :: '9' :: ';' :: r => '\'' :: unescapeChars r
  | c :: r => c :: unescapeChars r
  | [] => []

def unescape (s : String) : String := String.ofList (unescapeChars s.toList)

theorem unescapeChars_escapeChars : ∀ cs : List Char, unescapeChars (escapeChars cs) = cs
  | [] => rfl
  | c :: cs => by
    have ih := unescapeChars_escapeChars cs
    unfold escapeChars escapeChar
    by_cases h1 : c = '&'
    · subst h1; simp [unescapeChars, ih]
    · by_cases h2 : c = '<'
      · subst h2; simp [unescapeChars, ih]
      · by_cases h3 : c = '>'
        · subst h3; simp [unescapeChars, ih]
        · by_cases h4 : c = '"'
          · subst h4; simp [unescapeChars, ih]
          · by_cases h5 : c = '\''
            · subst h5; simp [unescapeChars, ih]
            · simp only [h1, h2, h3, h4, h5, ite_false, List.singleton_append]
              rw [unescapeChars.eq_def]
              split <;> first | exact absurd rfl h1 | simp_all

/-- **Fidelity**: decoding the escaped text gives the original text. -/
theorem unescape_escape (s : String) : unescape (escape s) = s := by
  simp [unescape, escape, unescapeChars_escapeChars]

/-- Different texts are written differently. -/
theorem escape_injective (s t : String) (h : escape s = escape t) : s = t := by
  rw [← unescape_escape s, ← unescape_escape t, h]

theorem escapeChar_no_markup (c d : Char) (hd : d ∈ escapeChar c) :
    d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by
  unfold escapeChar at hd
  split at hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  · split at hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> decide
    · split at hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> decide
      · split at hd
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · split at hd
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd
            exact ⟨by assumption, by assumption, by assumption, by assumption⟩

/-- **No markup**: escaped text contains no `<`, `>`, `"` or `'`. -/
theorem escape_no_markup (s : String) (d : Char) (hd : d ∈ (escape s).toList) :
    d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by
  simp only [escape, String.toList_ofList] at hd
  generalize s.toList = cs at hd
  induction cs with
  | nil => cases hd
  | cons c cs ih =>
    simp only [escapeChars, List.mem_append] at hd
    rcases hd with hd | hd
    · exact escapeChar_no_markup c d hd
    · exact ih hd

end Flowtract.Html
