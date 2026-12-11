/-!
# Flowtract.Html — escaping of text placed into HTML
(REQ-30; viewer)

Requirement text, SQL, Lean source, identifiers and error messages are
untrusted input. When any of it is shown in the HTML of the catalog it is placed there as
**text**, through `escape`. Two properties are needed, and both are proved:

* **No markup**: the escaped text contains none of `<`, `>`, `"`, `'`
  (`escape_no_markup`), so it can neither open a tag nor leave a quoted attribute value.
* **Fidelity**: decoding the five character references gives back exactly the original
  text (`unescape_escape`); what the reader sees is what was stored, character for
  character.

**The guarantee covers two positions only** (`Position.textSafe`): element content and
quoted attribute values. `escape` does not make text safe inside a script, a style sheet,
an unquoted attribute, a URL or an event handler. `place` is the only way untrusted text
enters the page: it gives escaped text for the two covered positions and **nothing** for
every other one (`place_some_iff`), so the catalog cannot be written with untrusted text
in a position the guarantee does not cover. The decoding done by the browser is an
external trust boundary.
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

/-- Text as it is written into HTML.

意味: 信頼できない文字列を、HTML に文字として書き込む形に変える。`&`、`<`、`>`、二重引用符、一重引用符の 5 文字を文字参照に置き換え、ほかの文字はそのままにする。

例: `a<b` は `a&lt;b` になる。 -/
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

/-- 意味: `escape` が書く 5 種類の文字参照を元の文字に戻す。ブラウザが表示するときに行う復号を表す。

例: `a&lt;b` は `a<b` に戻る。 -/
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

/-- **Fidelity**: decoding the escaped text gives the original text.

変数:
* `s` — カタログに表示する元の文字列（信頼できない入力）。例: SQL の断片 `amount < 0 AND name = 'x'` -/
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

/-- **No markup**: escaped text contains no `<`, `>`, `"` or `'`.

変数:
* `s` — カタログに表示する元の文字列（信頼できない入力）。例: `<script>` を含む要件の説明文
* `d` — 書き込まれる文字列に含まれる任意の 1 文字。例: `&`、`l`、`t`、`;` など -/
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

/-! ## Where untrusted text may be placed -/

/-- The positions of an HTML document a text could be put in. -/
inductive Position where
  /-- Between tags, outside `script` and `style`. -/
  | elementContent
  /-- Inside a quoted attribute value that is not a URL, a style or an event handler. -/
  | quotedAttribute
  | unquotedAttribute
  /-- An attribute the browser follows or loads (`href`, `src`, ...). -/
  | url
  | script
  | style
  /-- An attribute the browser runs (`onclick`, ...). -/
  | eventHandler
  | comment
  deriving DecidableEq, Repr

/-- The positions in which escaped text is text and nothing else. -/
def Position.textSafe : Position → Bool
  | .elementContent | .quotedAttribute => true
  | _ => false

/-- **Placing untrusted text**: escaped in a covered position, refused in any other. -/
def place (p : Position) (s : String) : Option String :=
  if p.textSafe then some (escape s) else none

/-- Untrusted text is placed exactly in the two covered positions, and always escaped. -/
theorem place_some_iff (p : Position) (s out : String) :
    place p s = some out ↔
      (p = .elementContent ∨ p = .quotedAttribute) ∧ out = escape s := by
  cases p <;> simp [place, Position.textSafe, eq_comm]

/-- What is placed carries no markup and is shown as the original text. -/
theorem place_safe (p : Position) (s out : String) (h : place p s = some out) :
    unescape out = s ∧ ∀ d ∈ out.toList, d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by
  obtain ⟨_, rfl⟩ := (place_some_iff p s out).1 h
  exact ⟨unescape_escape s, escape_no_markup s⟩

end Flowtract.Html
