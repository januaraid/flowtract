import Flowtract.GoogleSql.Core.Builtin

/-!
# Flowtract.GoogleSql.Core.Builtin.JsonDepth — how deep the arrays and objects of a JSON are nested

BigQuery limits the depth, and a function that meets more fails:

* a JSON value has at most `valueDepth` levels: "Up to 500 levels can be nested", page "Data types", section "JSON type". BigQuery was seen to
  refuse a deeper one in PARSE_JSON, TO_JSON, JSON_ARRAY, JSON_OBJECT, JSON_SET, JSON_ARRAY_APPEND and JSON_ARRAY_INSERT;
* the functions that read a JSON held as a STRING follow at most `textDepth` levels: `kMaxParsingDepth` in `json_internal.h` of the published
  source. No page says it, and BigQuery was seen to fail beyond it. They can also come to an end before they reach the depth, so a failure is
  permitted for such a text, not certain.

The depth is found by going through the characters, as the parser of the published source does: a bracket inside a text does not count, and
that parser takes a text in single quotes as well. That BigQuery reads a text in the same way is trusted, not proved.
`jsonDepth` is the larger number of the two readings, with and without single quotes.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: JSON の値の、配列とオブジェクトの入れ子の深さの上限。 -/
def valueDepth : Nat := 500
/-- 意味: STRING に書いた JSON を読む関数が、失敗せずに読める、入れ子の深さの上限。 -/
def textDepth : Nat := 1000

/-- 意味: JSON の配列かオブジェクトの始まりの文字。 -/
def opensJson (c : Char) : Bool := c = '[' || c = '{'

/-- The largest depth met. `within` is the quote of the text the characters are in, `depth` the depth there, `most` the largest so far.

意味: 文字を先頭から順に見たときの、かっこの入れ子の深さの最大。`quotes` は、文字列を囲む文字とみなすもの。文字列の中のかっこは数えず、`\` の次の
文字は読み飛ばす。`within` は、いま中にいる文字列を囲む文字（外なら「なし」）、`depth` は、いまの深さ、`most` は、それまでの最大。 -/
def depthFrom (quotes : List Char) (within : Option Char) (depth most : Nat) : List Char → Nat
  | [] => most
  | c :: cs => match within with
    | some q =>
      if c = '\\' then match cs with
        | [] => most
        | _ :: cs => depthFrom quotes within depth most cs
      else depthFrom quotes (if c = q then none else within) depth most cs
    | none =>
      if opensJson c then depthFrom quotes none (depth + 1) (max most (depth + 1)) cs
      else if c = ']' ∨ c = '}' then depthFrom quotes none (depth - 1) most cs
      else depthFrom quotes (if c ∈ quotes then some c else none) depth most cs

/-- 意味: JSON の文字列の、配列とオブジェクトの入れ子の深さ。文字列の外のかっこを数える。単引用符で囲んだものも文字列とみなす読み方と、みなさない読み方の、大きい方。 -/
def jsonDepth (s : String) : Nat :=
  max (depthFrom ['"'] none 0 0 s.toList) (depthFrom ['"', '\''] none 0 0 s.toList)

theorem depthFrom_le (quotes : List Char) : ∀ (cs : List Char) (w : Option Char) (d m : Nat),
    depthFrom quotes w d m cs ≤ max m (d + cs.countP opensJson)
  | [], w, d, m => by unfold depthFrom; omega
  | c :: cs, some q, d, m => by
    unfold depthFrom
    have h1 : cs.countP opensJson ≤ (c :: cs).countP opensJson := by rw [List.countP_cons]; omega
    dsimp only
    split
    · match cs with
      | [] => simp only; omega
      | e :: es =>
        have h2 : es.countP opensJson ≤ (e :: es).countP opensJson := by rw [List.countP_cons]; omega
        have := depthFrom_le quotes es (some q) d m
        simp only; omega
    · have := depthFrom_le quotes cs (if c = q then none else some q) d m
      omega
  | c :: cs, none, d, m => by
    unfold depthFrom
    dsimp only
    rw [List.countP_cons]
    by_cases ho : opensJson c = true
    · have := depthFrom_le quotes cs none (d + 1) (max m (d + 1))
      simp only [ho, ↓reduceIte]; omega
    · have h1 := depthFrom_le quotes cs none (d - 1) m
      have h2 := depthFrom_le quotes cs (if c ∈ quotes then some c else none) d m
      simp only [ho, Bool.false_eq_true, ↓reduceIte]
      split <;> omega

/-- 題名: JSON の文字列の入れ子の深さは、始まりのかっこの数を超えない -/
theorem jsonDepth_le_brackets (s : String) : jsonDepth s ≤ s.toList.countP opensJson := by
  have h1 := depthFrom_le ['"'] s.toList none 0 0
  have h2 := depthFrom_le ['"', '\''] s.toList none 0 0
  unfold jsonDepth; omega

/-- 題名: JSON の文字列の入れ子の深さは、文字の数を超えない -/
theorem jsonDepth_le_length (s : String) : jsonDepth s ≤ s.toList.length :=
  Nat.le_trans (jsonDepth_le_brackets s) List.countP_le_length

/-- 意味: STRING の値が、読む関数の失敗しうるほど深い JSON を書いたものであること。STRING でない値は当たらない。 -/
def deepText : Value → Bool
  | some (.str s) => decide (textDepth < jsonDepth s)
  | _ => false

/-- **A text that is not long is not deep.**

題名: 1,000 文字以下の STRING は、JSON を読む関数の失敗しうるほど深くない -/
theorem deepText_short {s : String} (h : s.toList.length ≤ textDepth) : deepText (some (.str s)) = false := by
  have := jsonDepth_le_length s
  simp only [deepText, decide_eq_false_iff_not]; omega

/-- 題名: 始まりのかっこが 1,000 個以下の STRING は、JSON を読む関数の失敗しうるほど深くない -/
theorem deepText_brackets {s : String} (h : s.toList.countP opensJson ≤ textDepth) : deepText (some (.str s)) = false := by
  have := jsonDepth_le_brackets s
  simp only [deepText, decide_eq_false_iff_not]; omega

mutual
/-- 意味: 値を JSON にしたときの、配列とオブジェクトの入れ子の深さ。配列、STRUCT、RANGE が、それぞれ 1 段になる。GEOGRAPHY は、JSON での書き方が文書に無いので、上限とする。 -/
def nesting : Datum → Nat
  | .json s => jsonDepth s
  | .arr xs | .struct xs => nestings xs + 1
  | .range _ _ => 1
  | .geography _ => valueDepth
  | _ => 0
/-- 意味: 値の並びのうち、最も深いものの深さ（`nesting`）。NULL は 0 とする。 -/
def nestings : List (Option Datum) → Nat
  | [] => 0
  | none :: xs => nestings xs
  | some x :: xs => max (nesting x) (nestings xs)
end

mutual
/-- 意味: 型の値を JSON にしたときの、入れ子の深さの上限。JSON の値はいくらでも深くなりうるので、上限を超える数とする。 -/
def SqlType.levels : SqlType → Nat
  | .json => valueDepth + 1
  | .geography => valueDepth
  | .range _ => 1
  | .array t => t.levels + 1
  | .struct fs => SqlType.fieldLevels fs + 1
  | _ => 0
def SqlType.fieldLevels : List (String × SqlType) → Nat
  | [] => 0
  | (_, t) :: fs => max t.levels (SqlType.fieldLevels fs)
end

/-- 意味: 型の並びのうち、最も深くなりうるものの深さ（`SqlType.levels`）。 -/
def typeLevels (ts : List SqlType) : Nat := ts.foldr (fun t n => max t.levels n) 0

mutual
/-- 題名: 型の値の深さは、JSON を含まない型なら、型から決まる段の数を超えない -/
theorem nesting_le_levels : ∀ {d : Datum} {t : SqlType}, d.HasType t → t.levels ≤ valueDepth → nesting d ≤ t.levels
  | .json _, .json, _, h => absurd h (by simp [SqlType.levels])
  | .geography _, .geography, _, _ => Nat.le_refl _
  | .range _ _, .range _, _, _ => Nat.le_refl _
  | .arr xs, .array t, h, hl => by
    simp only [SqlType.levels] at hl
    have := nestings_le_elem h.2 (by omega)
    simp only [nesting, SqlType.levels]; omega
  | .struct xs, .struct fs, h, hl => by
    simp only [SqlType.levels] at hl
    have := nestings_le_fields h (by omega)
    simp only [nesting, SqlType.levels]; omega
  | .bool _, _, _, _ | .int _, _, _, _ | .float _, _, _, _ | .str _, _, _, _ | .date _, _, _, _ | .timestamp _, _, _, _ | .numeric _, _, _, _
  | .bignumeric _, _, _, _ | .bytes _, _, _, _ | .time _, _, _, _ | .datetime _, _, _, _ | .interval .., _, _, _ => Nat.zero_le _
theorem nestings_le_elem : ∀ {xs : List (Option Datum)} {t : SqlType}, Datum.AllHaveType xs t → t.levels ≤ valueDepth → nestings xs ≤ t.levels
  | [], _, _, _ => Nat.zero_le _
  | none :: xs, _, h, hl => nestings_le_elem (xs := xs) h.2 hl
  | some _ :: xs, _, h, hl => Nat.max_le.2 ⟨nesting_le_levels h.1 hl, nestings_le_elem (xs := xs) h.2 hl⟩
theorem nestings_le_fields : ∀ {xs : List (Option Datum)} {fs : List (String × SqlType)}, Datum.FieldsHaveType xs (fs.map (·.2)) →
    SqlType.fieldLevels fs ≤ valueDepth → nestings xs ≤ SqlType.fieldLevels fs
  | [], _, _, _ => Nat.zero_le _
  | none :: xs, (_, _) :: _, h, hl => by
    simp only [SqlType.fieldLevels] at hl ⊢
    have := nestings_le_fields (xs := xs) h.2 (by omega)
    simp only [nestings]; omega
  | some _ :: xs, (_, t) :: _, h, hl => by
    simp only [SqlType.fieldLevels] at hl ⊢
    have h1 := nesting_le_levels (t := t) h.1 (by omega)
    have h2 := nestings_le_fields (xs := xs) h.2 (by omega)
    simp only [nestings]; omega
end

theorem nestings_le_types : ∀ {vs : List Value} {ts : List SqlType}, Row.Typed vs ts → typeLevels ts ≤ valueDepth → nestings vs ≤ typeLevels ts
  | [], _, _, _ => Nat.zero_le _
  | none :: vs, _ :: _, h, hl => by
    simp only [typeLevels, List.foldr_cons] at hl ⊢
    have := nestings_le_types (vs := vs) h.2 (by unfold typeLevels; omega)
    simp only [typeLevels] at this
    simp only [nestings]; omega
  | some _ :: vs, _ :: _, h, hl => by
    simp only [typeLevels, List.foldr_cons] at hl ⊢
    have h1 := nesting_le_levels h.1 (by omega)
    have h2 := nestings_le_types (vs := vs) h.2 (by unfold typeLevels; omega)
    simp only [typeLevels] at h2
    simp only [nestings]; omega

/-- 意味: 値の並びを、JSON の `extra` 段の内側に置くと、深さの上限を超えること。 -/
def tooDeep (extra : Nat) (vs : List Value) : Bool := decide (valueDepth < extra + nestings vs)

/-- **Values of types without JSON never go beyond the depth.** The premise is computed from the types alone.

題名: JSON を含まない型の値を JSON にしても、深さの上限を超えない -/
theorem tooDeep_typed {extra : Nat} {vs : List Value} {ts : List SqlType} (h : Row.Typed vs ts) (hl : extra + typeLevels ts ≤ valueDepth) :
    tooDeep extra vs = false := by
  have := nestings_le_types h (by omega)
  simp only [tooDeep, decide_eq_false_iff_not]; omega

/-- 題名: 値の深さが分かっていれば、JSON の内側に置いても上限を超えないことが分かる -/
theorem tooDeep_of_le {extra n : Nat} {vs : List Value} (h : nestings vs ≤ n) (hl : extra + n ≤ valueDepth) : tooDeep extra vs = false := by
  simp only [tooDeep, decide_eq_false_iff_not]; omega

example : jsonDepth "{\"a\": [1, {\"b\": \"[[[\"}], \"c\": {}}" = 3 ∧ jsonDepth "[\"\\\"]\", [\"it's [\"]]" = 2 ∧ jsonDepth "[']',[']',[']'" = 3 ∧
    jsonDepth "]][[" = 2 ∧ jsonDepth "12" = 0 := by decide +kernel

end Flowtract.GoogleSql.Core
