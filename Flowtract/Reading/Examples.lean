import Flowtract.Reading.Ja

/-!
# Flowtract.Reading.Examples — what the way back accepts and refuses

Evaluated when the module is compiled (`#guard` runs the definitions; it is no proof). They
show that the condition of `understand_unique` is met by ordinary readings, and that a text
with two structures, or whose lines do not fit together, is refused instead of being given
one meaning.
-/

namespace Flowtract.Reading.Examples

private def phrase (text : String) (cat : Cat := .clause) : Rule :=
  ((Template.ofText text).getD default).rule phraseId cat fun _ => .phrase

private def own : List Rule := [
  phrase "{a}は{b}に等しい", phrase "{a}は{b}より小さい", phrase "{a}は有効である",
  phrase "{a}と{b}の和" .phrase, phrase "整数" .phrase, phrase "自然数" .phrase,
  phrase "空のリスト" .phrase, phrase "先頭{a}、残り{b}のリスト" .phrase]

private def G : Option Grammar :=
  Grammar.make Ja.rules own (fun c => c == "f".toList || c == "T.l".toList) fun _ => false

private def accepted (s : String) : Bool :=
  match G with
  | none => false
  | some g =>
    match understand (Index.build g) s.toList with
    | some l => l.blocks.text == s.toList && joined l.blocks.segments == s.toList
    | none => false

#guard accepted "すべてのa（整数）、b（整数）について、
次の前提がすべて成り立つならば、
・aは0より小さい。
・bは0より小さい。
次が成り立つ。
・aとbの和は0より小さい。"

-- The same words on another level of nesting are another text.
#guard accepted "すべてのa（整数）について、
次のすべてが成り立つ。
・次の少なくとも 1 つが成り立つ（2 つ以上が成り立ってもよい）。
　・aは0より小さい。
　・aは1に等しい。
・aは2より小さい。"

-- A premise that is a statement of its own, an existence, a name for a term.
#guard accepted "すべてのa（整数）について、
以下、「aとaの和」を「二倍」と呼ぶ。
次の前提が成り立つならば、
・すべてのb（整数）について、
　次の前提が成り立つならば、
　・aはbより小さい。
　次が成り立つ。
　・bは有効である。
次のすべてを満たすc（整数）が少なくとも 1 つ存在する。
・cは二倍に等しい。
・cは有効である。"

-- Branches with variables of the same name; each is the variable of its own branch.
#guard accepted "すべてのl（T.l）について、
lが次のどれであるかに応じて、その場合の内容が成り立つ。
・空のリストの場合：
　・0は0に等しい。
・あるx、sについて、先頭x、残りsのリストと表せる場合：
　・xは有効である。"
#guard !accepted "すべてのl（T.l）について、
lが次のどれであるかに応じて、その場合の内容が成り立つ。
・あるx、sについて、先頭x、残りsのリストと表せる場合：
　・xは有効である。
・空のリストの場合：
　・xは有効である。"

-- Two ways to nest "and" and "or": refused without the brackets, read with them.
#guard !accepted "すべてのa（整数）について、
aは1に等しい、かつaは0より小さい、またはaは2に等しい。"
#guard accepted "すべてのa（整数）について、
「aは1に等しい、かつaは0より小さい」、またはaは2に等しい。"

-- A name that nothing introduced, used before it is introduced, introduced again while in
-- use, or a name that looks like one in use; a short name that is never used.
#guard !accepted "aは0より小さい。"
#guard !accepted "すべてのa（整数）、a（整数）について、
aは0より小さい。"
#guard !accepted "すべてのa（整数）について、
次を満たすa（整数）が少なくとも 1 つ存在する。
・aは0より小さい。"
#guard !accepted "すべてのロ（整数）、口（整数）について、
ロは口に等しい。"
#guard !accepted "すべてのa（整数）について、
以下、「aとaの和」を「二倍」と呼ぶ。
aは0より小さい。"
#guard !accepted "すべてのa（整数）について、
次のすべてが成り立つ。
・次を満たすb（整数）が少なくとも 1 つ存在する。
　・aはbに等しい。
・bは0より小さい。"

-- Lines that do not fit: a conclusion without an entry, a negation over two entries, an
-- unmarked conclusion after a premise, a premise without a conclusion, an entry below a claim.
#guard !accepted "次が成り立つ。"
#guard !accepted "次は成り立たない。
・0は1に等しい。
・0は2に等しい。"
#guard !accepted "次の前提が成り立つならば、
・0は1に等しい。
0は2に等しい。"
#guard !accepted "次の前提が成り立つならば、
・0は1に等しい。"
#guard !accepted "0は1に等しい。
・0は2に等しい。"
#guard !accepted "0は1に等しい。
0は2に等しい。"

-- Names that could be read as more than a name, and characters that are not drawn.
#guard ["aとb", "0でないa", "x、かつy", "a，b", "a​", "а", "a b", "a b", "すべて"].all
  fun s => !nameOk s.toList
#guard ["対象テーブル名", "実行環境", "db", "x₁", "h'"].all fun s => nameOk s.toList

private def own? (s : String) (ps : List String) : Bool :=
  match Template.ofText s with
  | some t => match t.check ps with
    | .ok () => true
    | .error _ => false
  | none => false

#guard own? "{a}の対象テーブル名" ["a"]
#guard !own? "{a}は有効である、またはすべての{b}" ["a", "b"]
#guard !own? "{a}は「有効" ["a"]
#guard !own? "{a}は（有効" ["a"]
#guard !own? "{a}は  有効" ["a"]
#guard !own? "{a}は​有効" ["a"]

-- A part that is not read stands between ‹ and ›, and nothing in it is taken for words.
#guard accepted "すべてのa（整数）について、
次のすべてが成り立つ。
・‹fun x => x、かつa›。
・aは‹T.q a›に等しい。"
#guard !accepted "‹a › b›。"

end Flowtract.Reading.Examples
