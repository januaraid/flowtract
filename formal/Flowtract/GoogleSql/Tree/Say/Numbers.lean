import Flowtract.GoogleSql.Tree.Names.Number
import Flowtract.GoogleSql.Tree.Names.Text
import Flowtract.GoogleSql.Tree.Names.Time
import Flowtract.GoogleSql.Tree.Say.Words
import Flowtract.Proto.OwnTable

/-!
# Flowtract.GoogleSql.Tree.Say.Numbers — the enum values the analyzer writes as bare numbers

A literal of an enum type arrives as a number (`ValueProto.enum_value`), so its name has to be known here: the parts of a date, the rounding mode of ROUND, the form of NORMALIZE, the mode
of BIT_AND. `officialNumbers` lists each number this reader uses with the official name of the enum and of the value. `numberFault?` compares them with the descriptor set of the
analyzer, provided it holds the four files that declare these enums.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Descriptors EnumDesc)
open Core

/-- 意味: 日付や時刻の単位の、`googlesql.functions.DateTimestampPart` での名前。 -/
def partName : TimePart → String
  | .microsecond => "MICROSECOND" | .millisecond => "MILLISECOND" | .second => "SECOND" | .minute => "MINUTE" | .hour => "HOUR"
  | .day => "DAY" | .week .sunday => "WEEK" | .week .monday => "WEEK_MONDAY" | .week .tuesday => "WEEK_TUESDAY"
  | .week .wednesday => "WEEK_WEDNESDAY" | .week .thursday => "WEEK_THURSDAY" | .week .friday => "WEEK_FRIDAY"
  | .week .saturday => "WEEK_SATURDAY" | .isoweek => "ISOWEEK" | .month => "MONTH" | .quarter => "QUARTER" | .year => "YEAR"
  | .isoyear => "ISOYEAR" | .dayofweek => "DAYOFWEEK" | .dayofyear => "DAYOFYEAR"

/-- 意味: NORMALIZE の正規化の形の、`googlesql.functions.NormalizeMode` での名前と番号。 -/
def formNumber : NormalForm → String × Int
  | .nfc => ("NFC", 0) | .nfkc => ("NFKC", 1) | .nfd => ("NFD", 2) | .nfkd => ("NFKD", 3)

/-- 意味: 解析器が番号だけで書く列挙値のうち、読み取りが意味を与えるもののすべて。列挙の公式の名前、値の公式の名前、読み取りの使う番号の組。 -/
def officialNumbers : List (String × String × Int) :=
  (TimePart.all.map fun p => ("googlesql.functions.DateTimestampPart", partName p, (p.num : Int))) ++
    [("googlesql.functions.RoundingMode", "ROUND_HALF_AWAY_FROM_ZERO", roundHalfAway), ("googlesql.functions.RoundingMode", "ROUND_HALF_EVEN", roundHalfEven)] ++
    ([NormalForm.nfc, .nfkc, .nfd, .nfkd].map fun f => ("googlesql.functions.NormalizeMode", formNumber f)) ++ [(bitModeName, "STRICT", 1)]

/-- 意味: `ds` の述べる公式の番号が、読み取りの使う番号と違う列挙値。その列挙が `ds` に無いときも答える。 -/
def numberFault? (ds : Descriptors) : Option (String × String × Int) := officialNumbers.find? fun x => (ds.enum? x.1).bind (·.number? x.2.1) != some x.2.2

/-- 題名: 比べて違いの無かった番号は、どれも公式の名前のとおりである

変数:
* `ds` — 解析器のビルドが述べる型の表
* `e` — 列挙の公式の名前
* `v` — 値の公式の名前
* `n` — 読み取りの使う番号 -/
theorem numbers_named {ds : Descriptors} (h : numberFault? ds = none) {e v : String} {n : Int} (hx : (e, v, n) ∈ officialNumbers) :
    ∃ d, ds.enum? e = some d ∧ d.number? v = some n := by
  have := List.find?_eq_none.1 h _ hx
  exact Option.bind_eq_some_iff.1 (by simpa using this)

/-- Every part of a date the reader knows is in the list. -/
theorem parts_listed (p : TimePart) : ("googlesql.functions.DateTimestampPart", partName p, (p.num : Int)) ∈ officialNumbers := by
  unfold officialNumbers
  simp only [List.append_assoc]
  exact List.mem_append_left _ (List.mem_map.2 ⟨p, TimePart.mem_all p, rfl⟩)

/-- NORMALIZE and NORMALIZE_AND_CASEFOLD have the form of the number in the list, and ROUND the mode. -/
theorem forms_listed (f : NormalForm) : ("googlesql.functions.NormalizeMode", formNumber f) ∈ officialNumbers ∧
    textOps.lookup ("GoogleSQL:normalize", [(formNumber f).2]) = some (.fn (.builtin (.text (.normalize f)))) ∧
    textOps.lookup ("GoogleSQL:normalize_and_casefold", [(formNumber f).2]) = some (.fn (.builtin (.text (.normalizeAndCasefold f)))) := by
  cases f <;> exact ⟨by decide +kernel, rfl, rfl⟩

/-- The mode the reader takes out of BIT_AND, BIT_OR and BIT_XOR is STRICT in the list. -/
theorem strict_listed : (bitModeName, "STRICT", 1) ∈ officialNumbers ∧
    Say.strict = Say.any "AnyResolvedExprProto" "resolved_literal_node" (Say.literal (.enum bitModeName bitModeFile) (.enum 1) false 0) :=
  ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩

theorem rounds_listed : numberOps.lookup ("GoogleSQL:round", [roundHalfAway]) = some (.fn (.builtin (.number (.roundMode false)))) ∧
    numberOps.lookup ("GoogleSQL:round", [roundHalfEven]) = some (.fn (.builtin (.number (.roundMode true)))) := ⟨rfl, rfl⟩

end Flowtract.GoogleSql.Tree
