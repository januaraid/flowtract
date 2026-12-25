import Flowtract.LetterCase.Table

/-!
# Flowtract.LetterCase — names that differ only in the case of letters

A query of BigQuery finds a column without regard to the case of ASCII letters only: `É` does not find a column `é`. The schema of a table is stricter:
a table with the columns `É` and `é` is refused, because the field is already there. Both were observed in a few statements; the documentation says that
"duplicate column names are not allowed even if the case differs" and does not speak of letters outside ASCII. So names are found as before
(`Schema.nameKey`), and a table with two columns that are the same by `letterKey` is refused.

Which letters belong together is the table of `Flowtract.LetterCase.Table`. It joins more letters than BigQuery may join; a refusal is the only
use of it. Letters that look alike but are written with other characters, as `é` and `e` with a combining accent, are different names here.
-/

namespace Flowtract.LetterCase

/-- 意味: 文字を、大文字と小文字の区別をなくした形にしたもの。どの言語の文字も扱う。

例: `É` と `é` は `é`、`Ａ` と `ａ` は `ａ`、`ß` は `ss` になる。 -/
def folded (c : Char) : List Char :=
  if c.toNat < 128 then [c.toLower]
  else match ranges.find? fun (lo, hi, step, _) => lo ≤ c.toNat && c.toNat ≤ hi && (c.toNat - lo) % step == 0 with
    | some (_, _, _, d) => [Char.ofNat (c.toNat + d).toNat]
    | none => ((several.lookup c.toNat).map (·.map Char.ofNat)).getD [c]

/-- 意味: ASCII の外の文字に、大文字と小文字の別の形があること（表のどちらかの側にあること）。例: `É`、`é`、`ß`。`注` には無い。 -/
def cased (c : Char) : Bool :=
  128 ≤ c.toNat && (folded c != [c] || several.any (fun x => x.2.contains c.toNat) ||
    ranges.any fun (lo, hi, step, d) => (lo : Int) + d ≤ c.toNat && (c.toNat : Int) ≤ hi + d && ((c.toNat : Int) - d - lo) % step == 0)

example : cased 'É' = true ∧ cased 'é' = true ∧ cased 'ß' = true ∧ cased 'ς' = true ∧ cased '注' = false ∧ cased 'A' = false := by decide +kernel

/-- 意味: 名前を、どの言語の文字の大文字と小文字の区別もなくした形にしたもの。 -/
def letterKey (s : String) : List Char := s.toList.flatMap folded

example : letterKey "É" = letterKey "é" ∧ letterKey "Ａ" = letterKey "ａ" ∧ letterKey "ẞ" = letterKey "ß" ∧ letterKey "Order_ID" = letterKey "order_id" ∧
    letterKey "注文" = "注文".toList ∧ letterKey "é" ≠ letterKey "e" := by decide +kernel

/-- 意味: 名前の並びの中の、大文字と小文字の区別をなくすと同じになる最初の 2 つ。無ければ「なし」。 -/
def sameLetters? : List String → Option (String × String)
  | [] => none
  | a :: l => match l.find? fun b => letterKey b = letterKey a with
    | some b => some (a, b)
    | none => sameLetters? l

/-- 題名: 大文字と小文字の区別をなくすと同じになる 2 つの名前が見つからない並びでは、そろえた形がどれも違う

変数:
* `l` — 名前の並び。例: `注文`、`É` -/
theorem sameLetters_none : ∀ {l : List String}, sameLetters? l = none → (l.map letterKey).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    unfold sameLetters? at h
    split at h
    · cases h
    · rename_i hn
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, sameLetters_none h⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
      exact absurd (decide_eq_true e) (List.find?_eq_none.1 hn b hb)

end Flowtract.LetterCase
