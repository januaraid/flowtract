import Flowtract.Reading.Template
import Flowtract.Reading.Document

/-!
# Flowtract.Reading.Ja — the Japanese words of the logic

The only place where the fixed Japanese words of a reading are written. The **identifier**
of an entry is the logical construct; which construct stands where is decided by the front
end from the Lean term and never from these words. Another language is another table with
the same identifiers.

In a template, the name of a place is the kind of part that goes there (`phrase`, `clause`,
`binders`, …). Words for library operations (`some`, `++`, subtraction, …) and for the
definitions of a project are not here: they are vocabulary (`Flowtract.Reading.Vocabulary`).

What a block of a reading is made of, line by line:

* `all`, `allIn` — the variables; `given` / `givenAll` — the premises, listed below the line;
  `alias` — a name for an expression used in what follows (it is not part of the
  proposition); then the conclusion: one `claim`, or `thus` / `every` with the conclusions
  listed below, or another construct.
* `some`, `not`, `iff`, `exists`…, `cases` — the parts are listed below the line.
-/

namespace Flowtract.Reading.Ja

def kindOf : String → Cat
  | "clause" => .clause
  | "phrases" => .phrases
  | "binders" => .binders
  | "binder" => .binder
  | "changes" => .changes
  | "change" => .change
  | "field" => .field
  | "branches" => .branches
  | "branch" => .branch
  | _ => .phrase

/-- 意味: 論理の構造ごとの、日本語の決まった言い方。左から、構造の識別子、部品の種類、型板。 -/
def words : List (String × Cat × String) := [
  -- lines: variables, premises, names
  ("all", .line, "すべての{binders}について、"),
  ("allIn", .line, "{phrase}に含まれるすべての{binder}について、"),
  ("given", .line, "次の前提が成り立つならば、"),
  ("givenAll", .line, "次の前提がすべて成り立つならば、"),
  ("givenNamed", .line, "次の前提が成り立つならば（この前提の証明を{binder}と呼ぶ）、"),
  ("alias", .line, "以下、{phrase}を「{binder}」と呼ぶ。"),
  ("let", .line, "{binder}を{phrase}と置くと、"),
  -- lines: what holds
  ("claim", .line, "{clause}。"),
  ("thus", .line, "次が成り立つ。"),
  ("every", .line, "次のすべてが成り立つ。"),
  ("some", .line, "次の少なくとも 1 つが成り立つ。"),
  ("not", .line, "次は成り立たない。"),
  ("iff", .line, "次の 2 つは同値である（一方が成り立つとき、そのときに限り、他方も成り立つ）。"),
  ("exists", .line, "次を満たす{binders}が存在する。"),
  ("existsAll", .line, "次のすべてを満たす{binders}が存在する。"),
  ("existsNone", .line, "次を満たす{binders}は存在しない。"),
  ("existsNoneAll", .line, "次のすべてを満たす{binders}は存在しない。"),
  ("cases", .line, "{phrases}が何であるかに応じて、次が成り立つ。"),
  ("case", .line, "{phrases}の場合："),
  ("define", .line, "{phrase}とは、次をいう。"),
  ("defineValue", .line, "{phrase}とは、{phrase}をいう。"),
  -- propositions inside a line
  ("holds", .clause, "{phrase}が成り立つ"),
  ("both", .clause, "{clause}、かつ{clause}"),
  ("either", .clause, "{clause}、または{clause}"),
  ("fails", .clause, "「{clause}」は成り立たない"),
  ("implies", .clause, "「{clause}」ならば「{clause}」"),
  ("same", .clause, "「{clause}」と「{clause}」は同値である"),
  ("forEach", .clause, "すべての{binders}について「{clause}」"),
  ("thereIs", .clause, "ある{binders}が存在して「{clause}」"),
  ("byCase", .clause, "{phrases}に応じて《{branches}》"),
  ("group", .clause, "「{clause}」"),
  -- phrases
  ("paren", .phrase, "「{phrase}」"),
  ("statement", .phrase, "「{clause}」という命題"),
  ("apply", .phrase, "{phrase}（{phrases}）"),
  ("inFull", .phrase, "{phrase}［省略しない引数：{phrases}］"),
  ("typed", .phrase, "{phrase}［型：{phrase}］"),
  ("list", .phrase, "［{phrases}］"),
  ("tuple", .phrase, "（{phrases}）"),
  ("function", .phrase, "{binders}に「{phrase}」を対応させる関数"),
  ("condition", .phrase, "{binders}についての条件「{clause}」"),
  ("choose", .phrase, "「{clause}」ならば「{phrase}」、そうでなければ「{phrase}」"),
  ("valueByCase", .phrase, "{phrases}に応じて決まる値《{branches}》"),
  ("updated", .phrase, "{phrase}の{changes}変え、ほかの項目をそのままにしたもの"),
  ("record", .phrase, "{phrase}〔{changes}〕"),
  ("arrow", .phrase, "{phrase}から{phrase}への関数"),
  ("sortType", .phrase, "型"),
  ("sortProp", .phrase, "命題"),
  -- parts of these
  ("one", .phrases, "{phrase}"),
  ("more", .phrases, "{phrase}、{phrases}"),
  ("oneBinder", .binders, "{binder}"),
  ("moreBinders", .binders, "{binder}、{binders}"),
  ("binderTyped", .binder, "{binder}（{phrase}）"),
  ("oneChange", .changes, "{change}"),
  ("moreChanges", .changes, "{change}、{changes}"),
  ("to", .change, "{field}を{phrase}に"),
  ("is", .change, "{field}：{phrase}"),
  ("oneBranch", .branches, "{branch}"),
  ("moreBranches", .branches, "{branch}／{branches}"),
  ("when", .branch, "{phrases}のとき{phrase}"),
  ("whenHolds", .branch, "{phrases}のとき「{clause}」")]

def rules : List Rule := words.filterMap fun (id, cat, s) =>
  (Template.ofText s).map fun t => t.rule id cat kindOf

end Flowtract.Reading.Ja
