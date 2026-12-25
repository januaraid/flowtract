import Flowtract.Verify.Reads
import Flowtract.Translate.ReadNames

/-!
# Flowtract.Verify.ReadNames — the names of the readings, where an author writes them

`Translate.ReadNames` gives the names. Here: what an assumption may declare, the hint for a statement that writes the plain name, and what a
counterexample leaves out.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core
open Flowtract.Translate (InputNames)

/-! ## What an assumption declares -/

/-- 意味: 前提の宣言するテーブルの名前の、誤り。

* `plain` — 複数の文が読む入力 `t` を、テーブル名だけで挙げ、読み取り `names` のすべてを挙げてはいない
* `gone` — 入力 `t` の読み取りを指す形の名前 `name` が、読み取りの名前 `names` のどれでもない -/
inductive NameFault where
  | plain (t : String) (names : List String)
  | gone (name t : String) (names : List String)
  deriving DecidableEq, Repr

/-- 意味: 宣言された名前 `n` が、入力 `x` について誤っていれば、その誤り。`declared` は、同じ前提の宣言する名前のすべて。 -/
def nameFault? (declared : List String) (n : String) (x : InputNames) : Option NameFault :=
  if n = x.table then
    if x.several && !x.names.all declared.contains then some (.plain x.table x.names) else none
  else if (x.table ++ "@").toList.isPrefixOf n.toList && !x.names.contains n then some (.gone n x.table x.names)
  else none

/-- 意味: 前提の宣言する名前 `declared` の、最初の誤り。 -/
def declaredFault? (inputs : List InputNames) (declared : List String) : Option NameFault :=
  declared.findSome? fun n => inputs.findSome? (nameFault? declared n)

/-- 題名: 前提の宣言する名前に誤りが無いなら、複数の文が読む入力をテーブル名だけで挙げる前提は、その読み取りのすべてを挙げており、読み取りを指す形の名前は、どれも読み取りの名前である

変数:
* `inputs` — 入力と、その読み取りの名前
* `declared` — 前提の宣言するテーブルの名前 -/
theorem declaredFault_none {inputs : List InputNames} {declared : List String} (h : declaredFault? inputs declared = none) {x : InputNames} (hx : x ∈ inputs) :
    (x.table ∈ declared → x.table ∉ x.names → ∀ r ∈ x.names, r ∈ declared) ∧
      ∀ n ∈ declared, n ≠ x.table → (x.table ++ "@").toList <+: n.toList → n ∈ x.names := by
  have key : ∀ n ∈ declared, nameFault? declared n x = none := fun n hn => List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h n hn) x hx
  refine ⟨fun ht hs r hr => ?_, fun n hn hne hp => ?_⟩
  · have := key _ ht
    by_cases hd : r ∈ declared
    · exact hd
    · have hc : (!x.names.contains x.table && !x.names.all declared.contains) = true := by
        rw [Bool.and_eq_true]
        exact ⟨by simpa using hs, by simpa using ⟨r, hr, hd⟩⟩
      simp only [nameFault?, ↓reduceIte, InputNames.several, hc] at this
      cases this
  · have := key _ hn
    simp only [nameFault?, hne, ↓reduceIte] at this
    split at this
    · cases this
    · rename_i hc
      by_cases hd : n ∈ x.names
      · exact hd
      · exact absurd (show ((x.table ++ "@").toList.isPrefixOf n.toList && !x.names.contains n) = true by
          rw [Bool.and_eq_true]
          exact ⟨List.isPrefixOf_iff_prefix.2 hp, by simpa using hd⟩) hc

/-! ## The plain name in a statement: a hint, no refusal -/

/-- **A hint only.** `literals` are the texts written in a statement and in the definitions it uses. A name that is put together at another place is not
found, and a text that only looks like the name of a table is.

意味: 複数の文が読む入力のうち、文の中にテーブル名だけの名前が書かれ、前提の宣言する名前 `declared` には無いもの。 -/
def unnamed (inputs : List InputNames) (literals declared : List String) : List InputNames :=
  inputs.filter fun x => x.several && literals.contains x.table && !declared.contains x.table

/-! ## A counterexample may leave the plain name out -/

/-- 意味: 反例が内容を挙げていない、複数の文が読む入力の、テーブル名だけの名前と、それが指すとする読み取り。内容の挙げられた読み取りのうち、最初のもの。 -/
def takenAs (inputs : List InputNames) (data : List (String × Table)) : List (String × String) :=
  inputs.filterMap fun x =>
    if x.several && !data.any (·.1 == x.table) then (x.names.find? fun r => data.any (·.1 == r)).map (x.table, ·) else none

/-- 意味: 反例のデータに、テーブル名だけの名前の内容を補ったもの。 -/
def completed (inputs : List InputNames) (data : List (String × Table)) : List (String × Table) :=
  data ++ (takenAs inputs data).filterMap fun x => (data.lookup x.2).map (x.1, ·)

/-- 題名: 補った反例のデータは、挙げられた内容を変えない

変数:
* `inputs` — 入力と、その読み取りの名前
* `data` — 反例の挙げた、名前と行
* `n` — 名前
* `rows` — 反例の挙げた、その内容 -/
theorem completed_keeps {inputs : List InputNames} {data : List (String × Table)} {n : String} {rows : Table} (h : data.lookup n = some rows) :
    (completed inputs data).lookup n = some rows := by
  simp [completed, List.lookup_append, h]

/-! ## What people read -/

/-- The names in a message. -/
def listed (ns : List String) : String := ", ".intercalate ns

def NameFault.text : NameFault → String
  | .plain t ns => "the assumption is about " ++ t ++ ", which several statements read, each perhaps with another content. Name the readings it is about: " ++ listed ns ++
      ". If the table does not change while the pipeline runs, state Flowtract.Verify.unchanged with all of them"
  | .gone n t ns =>
    if ns = [t] then n ++ " is no reading: only one statement reads " ++ t ++ " now, and its reading has the plain name " ++ t
    else if ns.isEmpty then n ++ " is no reading: no statement reads " ++ t
    else n ++ " is no reading of " ++ t ++ "; its readings are " ++ listed ns

/-- The hint for a statement that writes the plain name. -/
def _root_.Flowtract.Translate.InputNames.hint (x : InputNames) : String :=
  "the statement seems to write " ++ x.table ++ ", which several statements read (" ++ listed x.names ++ "). The plain name means none of them: such a proposition can be " ++
    "proved only if it holds whichever reading is meant. If it is about one of them, write its name; if the business text does not say which, ask"

/-- What a counterexample without the plain name was taken to mean. -/
def takenText (x : String × String) : String := "the counterexample gives no rows for " ++ x.1 ++ "; the plain name was taken as the reading " ++ x.2

/-! ## Examples -/

example : declaredFault? [⟨"a", ["a@x", "a@y"], []⟩] ["a"] = some (.plain "a" ["a@x", "a@y"]) ∧
    declaredFault? [⟨"a", ["a@x", "a@y"], []⟩] ["a", "a@x", "a@y"] = none ∧ declaredFault? [⟨"a", ["a"], []⟩] ["a@x"] = some (.gone "a@x" "a" ["a"]) := by decide +kernel

end Flowtract.Verify
