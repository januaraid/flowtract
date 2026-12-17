import Flowtract.Reading.Ja

/-!
# Flowtract.Reading.Examples — what the way back accepts and refuses

Evaluated when the module is compiled (`#guard` runs the definitions; it is no proof). They
show that the condition of `read_unique` is met by ordinary readings, and that a text with
two structures is refused instead of being given one of them.
-/

namespace Flowtract.Reading.Examples

private def phrase (id text : String) (cat : Cat := .clause) : Rule :=
  ((Template.ofText text).getD default).rule id cat fun _ => .phrase

private def own : List Rule := [
  phrase "eq" "{a}は{b}に等しい", phrase "lt" "{a}は{b}より小さい",
  phrase "sum" "{a}と{b}の和" .phrase]

private def G : Grammar :=
  { rules := (Ja.rules ++ own).filter Rule.oneLine, isConst := fun c => c == "f".toList,
    isField := fun _ => false, oneLine := by simp }

private def ix : Index G := Index.build G

/-- Whether the text has exactly one structure, whose words are the text again. -/
private def unique (s : String) : Bool :=
  match read ix s.toList with
  | some bs => bs.text == s.toList
  | none => false

-- Every entry of the table of the language is a rule: no template was dropped.
#guard Ja.rules.length == Ja.words.length
#guard Ja.rules.all Rule.oneLine

#guard unique "すべてのa、bについて、
次の前提がすべて成り立つならば、
・aは0より小さい。
・bは0より小さい。
次が成り立つ。
・aとbの和は0より小さい。"

-- The same words on another level of nesting are another text.
#guard unique "すべてのaについて、
次のすべてが成り立つ。
・次の少なくとも 1 つが成り立つ。
　・aは0より小さい。
　・aは1に等しい。
・aは2より小さい。"

-- Two ways to nest "and" and "or": refused without the brackets, read with them.
#guard !unique "すべてのaについて、
aは1に等しい、かつaは0より小さい、またはaは2に等しい。"
#guard unique "すべてのaについて、
「aは1に等しい、かつaは0より小さい」、またはaは2に等しい。"

-- A name that nothing introduced, and a name used before it is introduced.
#guard !unique "aは0より小さい。"
#guard !unique "aは0より小さい。
すべてのaについて、
aは0より小さい。"

end Flowtract.Reading.Examples
