import Std.Data.HashMap
import Flowtract.Reading.Vocabulary
import Flowtract.Reading.Logic

/-!
# Flowtract.Reading.Ja — the Japanese words of the logic and of Lean's basic library

The only place where the fixed Japanese words of a reading are written: the constructs of
the logic (`words`), the operations of Lean's library (`reading_phrase`, below) and the
explanations a reader can look up (`explanations`, also used by the notation of formulas). The **identifier**
of an entry is the logical construct; which construct stands where is decided by the front
end from the Lean term and never from these words. Another language is another table with
the same identifiers.

In a template of `words`, the name of a place is the kind of part that goes there (`phrase`, `clause`,
`binders`, …). What a block of a reading is made of, line by line:

* `all`, `allIn` — the variables; `given` / `givenAll` — the premises, listed below the line;
  `alias` — a name for an expression used in what follows (it is not part of the
  proposition); then the conclusion: one `claim`, or `thus` / `every` with the conclusions
  listed below, or another construct.
* `introValue`, `introContent` — there is a value (a content), and it gets a name: `∃ x, t = some x ∧ …`
  written as a statement about `t`. What follows holds too, for this value.
* `columnNames` — the columns of the rows of a variable are called by the names of a table. It
  says how positions are written, and is not part of the proposition.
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

def kinds : List String :=
  ["clause", "phrase", "phrases", "binders", "binder", "changes", "change", "field", "branches", "branch"]

/-- 意味: 論理の構造ごとの、日本語の決まった言い方。左から、構造の識別子、部品の種類、型板。 -/
def words : List (String × Cat × String) := [
  -- lines: variables, premises, names
  ("all", .line, "すべての{binders}について、"),
  ("allIn", .line, "{phrase}に含まれるすべての{binder}について、"),
  ("given", .line, "次の前提が成り立つならば、"),
  ("givenAll", .line, "次の前提がすべて成り立つならば、"),
  ("givenNamed", .line, "次の前提（以下、前提{binder}）が成り立つならば、"),
  ("alias", .line, "以下、{phrase}を「{binder}」と呼ぶ。"),
  ("let", .line, "以下、{phrase}を{binder}と置く。"),
  ("columnNames", .line, "以下、{phrase}の列を、テーブル{phrase}の列名で示す。"),
  -- lines: there is a value, which is named here (`reading_intro` gives the words before 。)
  ("introValue", .line, "{clause}。この値を「{binder}」とする。"),
  ("introContent", .line, "{clause}。その内容を「{binder}」とする。"),
  -- lines: what holds
  ("claim", .line, "{clause}。"),
  ("thus", .line, "次が成り立つ。"),
  ("every", .line, "次のすべてが成り立つ。"),
  ("some", .line, "次の少なくとも 1 つが成り立つ（2 つ以上が成り立ってもよい）。"),
  ("not", .line, "次は成り立たない。"),
  ("notAll", .line, "次が、すべての場合に成り立つわけではない（1 つも成り立たない、という意味ではない）。"),
  ("notEvery", .line, "次のすべてがそろって成り立つわけではない（どれも成り立たない、という意味ではない）。"),
  ("notGiven", .line, "次の「前提が成り立つならば、結論が成り立つ」という関係は、成り立たない。"),
  ("iff", .line, "次の 2 つは、成り立つときも成り立たないときも一致する（同値）。"),
  ("exists", .line, "次を満たす{binder}が少なくとも 1 つ存在する。"),
  ("existsAll", .line, "次のすべてを満たす{binder}が少なくとも 1 つ存在する。"),
  ("existsMany", .line, "次を満たす{binders}の組が少なくとも 1 つ存在する。"),
  ("existsManyAll", .line, "次のすべてを満たす{binders}の組が少なくとも 1 つ存在する。"),
  ("existsNone", .line, "次を満たす{binders}は存在しない。"),
  ("existsNoneAll", .line, "次のすべてを満たす{binders}は存在しない。"),
  ("cases", .line, "{phrases}が次のどれであるかに応じて、その場合の内容が成り立つ。"),
  ("casesFirst", .line, "{phrases}が次のどれであるかに応じて、上から順に見て最初に当てはまる場合の内容が成り立つ。"),
  ("case", .line, "{phrases}の場合："),
  ("caseWith", .line, "ある{binders}について、{phrases}と表せる場合："),
  ("caseOther", .line, "上のどれにも当てはまらない場合："),
  ("define", .line, "「{clause}」とは、次をいう。"),
  ("defineAll", .line, "「{clause}」とは、次のすべてが成り立つことをいう。"),
  ("defineValue", .line, "{phrase}とは、{phrase}をいう。"),
  -- propositions inside a line
  ("holds", .clause, "{phrase}が成り立つ"),
  ("both", .clause, "{clause}、かつ{clause}"),
  ("either", .clause, "{clause}、または{clause}"),
  ("fails", .clause, "「{clause}」は成り立たない"),
  ("implies", .clause, "「{clause}」ならば「{clause}」"),
  ("same", .clause, "「{clause}」と「{clause}」は同値である"),
  ("forEach", .clause, "すべての{binders}について「{clause}」"),
  ("thereIs", .clause, "ある{binders}が存在して「{clause}」を満たす"),
  ("byCase", .clause, "{phrases}に応じて《{branches}》"),
  ("byCaseFirst", .clause, "{phrases}に応じて、左から順に見て最初に当てはまるもの《{branches}》"),
  ("group", .clause, "「{clause}」"),
  -- phrases
  ("paren", .phrase, "「{phrase}」"),
  ("statement", .phrase, "「{clause}」という命題"),
  ("apply", .phrase, "{phrase}（{phrases}）"),
  ("inFull", .phrase, "{phrase}［補足：書かれていない引数は、順に{phrases}］"),
  ("typed", .phrase, "{phrase}型の値として書いた「{phrase}」"),
  ("char", .phrase, "文字{phrase}"),
  ("list", .phrase, "［{phrases}］"),
  ("function", .phrase, "〔{binders}を受け取り、{phrase}を返す関数〕"),
  ("condition", .phrase, "〔{binders}についての条件「{clause}」〕"),
  ("valueByCase", .phrase, "{phrases}に応じて決まる値《{branches}》"),
  ("valueByCaseFirst", .phrase, "{phrases}に応じて、左から順に見て最初に当てはまるもので決まる値《{branches}》"),
  ("letIn", .phrase, "〔{phrase}を{binder}と置いたときの、{phrase}〕"),
  ("updated", .phrase, "{phrase}の{changes}変え、ほかの項目をそのままにしたもの"),
  ("record", .phrase, "{phrase}〔{changes}〕"),
  ("fieldOf", .phrase, "{phrase}の{field}"),
  ("arrow", .phrase, "{phrase}から{phrase}への関数"),
  ("sortType", .phrase, "型"),
  ("sortProp", .phrase, "命題"),
  ("proof", .phrase, "（成り立つことの証明）"),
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
  ("whenWith", .branch, "ある{binders}について、{phrases}と表せるとき{phrase}"),
  ("whenOther", .branch, "どれにも当てはまらないとき{phrase}"),
  ("whenHoldsOther", .branch, "どれにも当てはまらないとき「{clause}」"),
  ("whenHolds", .branch, "{phrases}のとき「{clause}」"),
  ("whenHoldsWith", .branch, "ある{binders}について、{phrases}と表せるとき「{clause}」")]

def rules : List Rule := words.filterMap fun (id, cat, s) =>
  (Template.ofText s).map fun t => t.rule id cat kindOf

-- Every entry became a rule, names only kinds of parts, and has drawn, paired words; the
-- identifiers are distinct, and every line has a role in the logic.
#guard rules.length == words.length
#guard words.all fun (_, _, s) => match Template.ofText s with
  | some t => (t.wordProblem false).isNone && t.names.all kinds.contains
  | none => false
#guard decide (phraseId :: rules.map (·.id)).Nodup
-- `／` between branches only: what keeps the search over a long case distinction short (`Reading.splits`)
#guard rules.all Rule.apart
#guard (rules.filter (·.cat == .line)).map (·.id) |>.all fun i => lineRoles.any (·.1 == i)
#guard lineRoles.all fun l => rules.any fun r => r.id == l.1 && r.cat == .line

/-- 意味: 参照先に出す説明。演算の意味が型によって変わるものは、ここだけに書く。読み下しの型板（下の
`reading_phrase`）と、数式の記号の一覧（`Generator.Math.rules`）の両方が使う。 -/
def explanations : List (String × String) := [
  ("all", "∀ x : T, P は、型 T のどの x についても P が成り立つことを表す。x が使えるのは、その後ろ（式の終わり、または閉じ括弧まで）である。当てはまる x が 1 つも無いときは、成り立つものとして扱う。"),
  ("add-nat", "自然数の加算。"),
  ("add-int", "整数の加算。"),
  ("sub-nat", "自然数の減算。引く数の方が大きいときは 0 になる（負の数にはならない）。例: 5 − 8 は 0。"),
  ("sub-int", "整数の減算。負の数になりうる。例: 5 − 8 は −3。"),
  ("mul-nat", "自然数の乗算。"),
  ("mul-int", "整数の乗算。"),
  ("div-nat", "自然数の除算の商。小数点以下は切り捨てる。0 で割った結果は 0 と定義されている。例: 7 ÷ 2 は 3。"),
  ("div-int", "整数の除算の商。余りが 0 以上になるように商を決める（0 の方向への切り捨てではない）。0 で割った結果は 0 と定義されている。例: −7 ÷ 2 は −4、7 ÷ (−2) は −3。"),
  ("mod-nat", "自然数の割り算の余り。0 で割った余りは、割られる数そのものと定義されている。例: 7 を 2 で割った余りは 1。"),
  ("mod-int", "整数の割り算の余り。割る数が 0 でなければ、結果は 0 以上で、割る数の絶対値より小さい。0 で割った余りは、割られる数そのものと定義されている。例: −7 を 2 で割った余りは 1。"),
  ("toNat-int", "整数を自然数にする。負の数は 0 になる。例: −3 は 0。"),
  ("append-list", "2 つのリストをつなげたリスト。並び順と重複はそのまま保たれる。"),
  ("append-inst", "この型に与えられた定義による連結。意味は、使われているインスタンスの定義で決まる。"),
  ("mem-list", "x ∈ l は、リスト l に x が要素として現れることを表す。l は集合ではなくリストで、同じ値が何回現れていてもよく、並び順は問わない。"),
  ("subset-list", "l₁ ⊆ l₂ は、リスト l₁ のどの要素も l₂ に現れることを表す。現れる回数と並び順は問わない（集合の包含ではなく、リストについての関係）。")]

/-- 意味: 読み下しの表と、読めない部分の見出し。画面はここから取り、文を作らない。 -/
def labels : List (String × String) := [
  ("subjects", "対象"), ("names", "呼び名"), ("premises", "前提"), ("conclusion", "結論"),
  ("item", "項目"), ("content", "内容"),
  ("unread", "この部分は日本語にできないので、Lean の原文で示す。"),
  ("none", "この命題の読み下しは、命題に戻ることを確かめられなかったので、示さない。Lean の原文を見る。")]

def explain (id : String) : String := (explanations.find? (·.1 == id)).elim "" (·.2)

/-! ## The values the explanations state

Evaluated by Lean, so that no explanation says another value than the definition has. -/

example : (5 : Nat) - 8 = 0 ∧ (5 : Int) - 8 = -3 := by decide
example : (7 : Nat) / 2 = 3 ∧ (7 : Nat) / 0 = 0 ∧ (7 : Nat) % 2 = 1 ∧ (7 : Nat) % 0 = 7 := by decide
example : (-7 : Int) / 2 = -4 ∧ (7 : Int) / (-2) = -3 ∧ (-7 : Int) / 0 = 0 := by decide
example : (-7 : Int) % 2 = 1 ∧ (7 : Int) % (-2) = 1 ∧ (-7 : Int) % 0 = -7 := by decide
example : (-3 : Int).toNat = 0 := by decide

/-! ## Lean's basic library

The name of an entry with `-` for `_` is the identifier of its explanation, if it has one.
Entries with the same words on different types are one entry of the grammar; which of them
is meant is decided by the types when the reading is turned back into a term. -/

universe u v

reading_word nat : "自然数" := Nat
reading_word int : "整数" := Int
reading_word bool : "真偽値" := Bool
reading_word string : "文字列" := String
reading_word char : "文字" := Char
reading_word unitType : "情報を持たない型" := Unit
reading_word listOf (α : Type u) : "{α}のリスト" := List α
reading_word optionOf (α : Type u) : "{α}（値が無い場合もある）" := Option α
reading_word prodOf (α : Type u) (β : Type v) : "{α}と{β}の組" := α × β

reading_word true_ : "真" := true
reading_word false_ : "偽" := false
reading_word trueProp : "常に成り立つ" := True
reading_word falseProp : "決して成り立たない" := False
reading_word unit_ : "情報を持たない値" := ()

reading_word eq {α : Sort u} (a b : α) : "{a}は{b}に等しい" := a = b
reading_word ne {α : Sort u} (a b : α) : "{a}は{b}に等しくない" := a ≠ b
reading_word eqTrue (b : Bool) : "{b}は真である" := b = true
reading_word eqFalse (b : Bool) : "{b}は偽である" := b = false
reading_word neTrue (b : Bool) : "{b}は真でない" := b ≠ true
reading_word neFalse (b : Bool) : "{b}は偽でない" := b ≠ false
reading_word eqNone {α : Type u} (x : Option α) : "{x}には値が無い" := x = none
reading_word neNone {α : Type u} (x : Option α) : "{x}には値がある" := x ≠ none
reading_word eqSome {α : Type u} (x : Option α) (a : α) : "{x}には値があり、その値は{a}である" := x = some a
reading_word eqNil {α : Type u} (l : List α) : "{l}は空である" := l = []
reading_word neNil {α : Type u} (l : List α) : "{l}は空でない" := l ≠ []

reading_word lt_nat (a b : Nat) : "{a}は{b}より小さい" := a < b
reading_word lt_int (a b : Int) : "{a}は{b}より小さい" := a < b
reading_word lt_inst {α : Type u} [LT α] (a b : α) : "{a}は{b}より小さい（この型に定義された順序で）" := a < b
-- a number on the left: what it is compared with is the subject (`100 ≤ x`: 「xは100以上である」). The
-- words of `x ≥ 100` and `x > 100`, which are other terms, have the sign beside them
reading_word_number lt_number_nat (a b : Nat) : "{b}は{a}より大きい" number a := a < b
reading_word_number lt_number_int (a b : Int) : "{b}は{a}より大きい" number a := a < b
reading_word le_nat (a b : Nat) : "{a}は{b}以下である" := a ≤ b
reading_word le_int (a b : Int) : "{a}は{b}以下である" := a ≤ b
reading_word le_inst {α : Type u} [LE α] (a b : α) : "{a}は{b}以下である（この型に定義された順序で）" := a ≤ b
reading_word_number le_number_nat (a b : Nat) : "{b}は{a}以上である" number a := a ≤ b
reading_word_number le_number_int (a b : Int) : "{b}は{a}以上である" number a := a ≤ b
reading_word gt_nat (a b : Nat) : "{a}は{b}より大きい（＞）" := a > b
reading_word gt_int (a b : Int) : "{a}は{b}より大きい（＞）" := a > b
reading_word gt_inst {α : Type u} [LT α] (a b : α) : "{a}は{b}より大きい（＞、この型に定義された順序で）" := a > b
reading_word ge_nat (a b : Nat) : "{a}は{b}以上である（≧）" := a ≥ b
reading_word ge_int (a b : Int) : "{a}は{b}以上である（≧）" := a ≥ b
reading_word ge_inst {α : Type u} [LE α] (a b : α) : "{a}は{b}以上である（≧、この型に定義された順序で）" := a ≥ b

reading_word add_nat (a b : Nat) : "{a}と{b}の和" := a + b
reading_word add_int (a b : Int) : "{a}と{b}の和" := a + b
reading_word add_inst {α : Type u} [Add α] (a b : α) : "{a}と{b}の和（この型に定義された加算）" := a + b
reading_word sub_nat (a b : Nat) : "{a}から{b}を引いた数（0未満なら0）" := a - b
reading_word sub_int (a b : Int) : "{a}から{b}を引いた数" := a - b
reading_word sub_inst {α : Type u} [Sub α] (a b : α) : "{a}から{b}を引いた数（この型に定義された減算）" := a - b
reading_word mul_nat (a b : Nat) : "{a}と{b}の積" := a * b
reading_word mul_int (a b : Int) : "{a}と{b}の積" := a * b
reading_word mul_inst {α : Type u} [Mul α] (a b : α) : "{a}と{b}の積（この型に定義された乗算）" := a * b
reading_word div_nat (a b : Nat) : "{a}を{b}で割った商（切り捨て。割る数が0なら0）" := a / b
reading_word div_int (a b : Int) : "{a}を{b}で割った商（割る数が0でなければ、余りが0以上で割る数の絶対値より小さくなる整数。割る数が0なら0）" := a / b
reading_word div_inst {α : Type u} [Div α] (a b : α) : "{a}を{b}で割った商（この型に定義された除算）" := a / b
reading_word mod_nat (a b : Nat) : "{a}を{b}で割った余り（割る数が0なら、割られる数そのもの）" := a % b
reading_word mod_int (a b : Int) : "{a}を{b}で割った余り（割る数が0でなければ0以上。割る数が0なら、割られる数そのもの）" := a % b
reading_word mod_inst {α : Type u} [Mod α] (a b : α) : "{a}を{b}で割った余り（この型に定義された余り）" := a % b
reading_word neg_int (a : Int) : "−{a}" := -a
reading_word succ_nat (n : Nat) : "{n}の次の自然数" := Nat.succ n
reading_word cast_int (n : Nat) : "自然数{n}を整数として見た値" := (n : Int)
reading_word toNat_int (a : Int) : "{a}を自然数にした値（負なら0）" := a.toNat

reading_word someOf {α : Type u} (a : α) : "値あり（{a}）" := some a
reading_word none_ {α : Type u} : "値なし" := @none α
reading_word isSome {α : Type u} (x : Option α) : "〔{x}に値があるかどうか〕" := x.isSome
reading_word isNone {α : Type u} (x : Option α) : "〔{x}に値が無いかどうか〕" := x.isNone
reading_word isSomeTrue {α : Type u} (x : Option α) : "{x}に値がある" := x.isSome = true
reading_word isNoneTrue {α : Type u} (x : Option α) : "{x}に値が無い" := x.isNone = true

reading_word not_ (b : Bool) : "〔{b}の否定〕" := !b
reading_word and_ (a b : Bool) : "〔{a}かつ{b}（真偽値の計算）〕" := a && b
reading_word or_ (a b : Bool) : "〔{a}または{b}（真偽値の計算）〕" := a || b
reading_word beq {α : Type u} [BEq α] [LawfulBEq α] (a b : α) : "〔{a}と{b}が等しいかどうか〕" := a == b
reading_word bne_ {α : Type u} [BEq α] [LawfulBEq α] (a b : α) : "〔{a}と{b}が異なるかどうか〕" := a != b
reading_word beq_inst {α : Type u} [BEq α] (a b : α) : "〔{a}と{b}が等しいと判定されるかどうか（この型に定義された比較で）〕" := a == b
reading_word bne_inst {α : Type u} [BEq α] (a b : α) : "〔{a}と{b}が異なると判定されるかどうか（この型に定義された比較で）〕" := a != b
reading_word beqTrue {α : Type u} [BEq α] [LawfulBEq α] (a b : α) : "{a}と{b}は等しいと判定される" := (a == b) = true
reading_word beqTrue_inst {α : Type u} [BEq α] (a b : α) : "{a}と{b}は等しいと判定される（この型に定義された比較で）" := (a == b) = true
reading_word decide_ (p : Prop) [Decidable p] : "〔「{p}」かどうか〕" := decide p
reading_word ite_ {α : Sort u} (c : Prop) [Decidable c] (a b : α) : "〔「{c}」なら{a}、そうでなければ{b}〕" := if c then a else b

reading_word nil {α : Type u} : "空のリスト" := @List.nil α
reading_word cons {α : Type u} (a : α) (l : List α) : "先頭に{a}、その後ろに{l}を並べたリスト" := a :: l
reading_word append_list {α : Type u} (a b : List α) : "{a}の後ろに{b}をつなげたリスト" := a ++ b
reading_word append_string (a b : String) : "{a}の後ろに{b}をつなげた文字列" := a ++ b
reading_word append_inst {α : Type u} [Append α] (a b : α) : "{a}の後ろに{b}をつなげたもの（この型に定義された連結）" := a ++ b
reading_word mem_list {α : Type u} (a : α) (l : List α) : "{a}は{l}に含まれる" := a ∈ l
reading_word notMem_list {α : Type u} (a : α) (l : List α) : "{a}は{l}に含まれない" := a ∉ l
reading_word subset_list {α : Type u} (a b : List α) : "{a}の要素はすべて{b}にも含まれる" := a ⊆ b
reading_word length {α : Type u} (l : List α) : "{l}の要素数" := l.length
reading_word sum_nat (l : List Nat) : "{l}の要素の合計（空なら0）" := l.sum
reading_word sum_int (l : List Int) : "{l}の要素の合計（空なら0）" := l.sum
reading_word map {α : Type u} {β : Type v} (f : α → β) (l : List α) : "{l}の各要素に{f}を適用した結果のリスト" := l.map f
reading_word filter {α : Type u} (p : α → Bool) (l : List α) : "{l}のうち{p}の結果が真になる要素だけを、順序と重複を保って残したリスト" := l.filter p
reading_word any {α : Type u} (l : List α) (p : α → Bool) : "〔{l}の少なくとも1つの要素で{p}の結果が真になるかどうか〕" := l.any p
reading_word all {α : Type u} (l : List α) (p : α → Bool) : "〔{l}のすべての要素で{p}の結果が真になるかどうか〕" := l.all p
reading_word anyTrue {α : Type u} (l : List α) (p : α → Bool) : "{l}の少なくとも1つの要素で、{p}の結果が真になる" := l.any p = true
reading_word allTrue {α : Type u} (l : List α) (p : α → Bool) : "{l}のすべての要素で、{p}の結果が真になる" := l.all p = true
reading_word contains {α : Type u} [BEq α] [LawfulBEq α] (l : List α) (a : α) : "〔{l}に{a}が含まれるかどうか〕" := l.contains a
reading_word contains_inst {α : Type u} [BEq α] (l : List α) (a : α) : "〔{l}に、{a}と等しいと判定される要素があるかどうか（この型に定義された比較で）〕" := l.contains a
reading_word containsTrue {α : Type u} [BEq α] [LawfulBEq α] (l : List α) (a : α) : "{l}に{a}が含まれると判定される" := l.contains a = true
reading_word containsTrue_inst {α : Type u} [BEq α] (l : List α) (a : α) : "{l}に、{a}と等しいと判定される要素がある（この型に定義された比較で）" := l.contains a = true
reading_word nodup {α : Type u} (l : List α) : "{l}には同じ要素が2回以上は現れない" := l.Nodup
reading_word perm {α : Type u} (a b : List α) : "{a}は{b}の並べ替えである（同じ要素が同じ回数ずつ現れる）" := a.Perm b
reading_word count {α : Type u} [BEq α] [LawfulBEq α] (a : α) (l : List α) : "{l}の中で{a}が現れる回数" := l.count a
reading_word count_inst {α : Type u} [BEq α] (a : α) (l : List α) : "{l}の中で、{a}と等しいと判定される要素の個数（この型に定義された比較で）" := l.count a
reading_word at_ {α : Type u} (l : List α) (i : Nat) : "{l}の位置{i}にある要素（先頭が位置0。その位置が無ければ値なし）" := l[i]?
reading_word atSome {α : Type u} (l : List α) (i : Nat) (a : α) : "{l}の位置{i}（先頭が位置0）にある要素は{a}である" := l[i]? = some a
reading_word atNone {α : Type u} (l : List α) (i : Nat) : "{l}には位置{i}（先頭が位置0）が無い" := l[i]? = none
reading_word atNeNone {α : Type u} (l : List α) (i : Nat) : "{l}には位置{i}（先頭が位置0）がある" := l[i]? ≠ none
reading_word take {α : Type u} (n : Nat) (l : List α) : "{l}の先頭から最大{n}個の要素のリスト" := l.take n
reading_word drop {α : Type u} (n : Nat) (l : List α) : "{l}の先頭から{n}個を除いた残りのリスト" := l.drop n
reading_word reverse {α : Type u} (l : List α) : "{l}を逆順にしたリスト" := l.reverse
reading_word flatten {α : Type u} (l : List (List α)) : "{l}の要素のリストを順につなげたリスト" := l.flatten
reading_word flatMap {α : Type u} {β : Type v} (f : α → List β) (l : List α) : "{l}の各要素に{f}を適用した結果のリストを順につなげたリスト" := l.flatMap f
reading_word find_ {α : Type u} (p : α → Bool) (l : List α) : "{l}の要素のうち、{p}の結果が真になる最初の要素（無ければ値なし）" := l.find? p
reading_word eraseDups_ {α : Type u} [BEq α] [LawfulBEq α] (l : List α) : "{l}から、それより前に同じ要素がある要素を除いたリスト" := l.eraseDups
reading_word eraseDups_inst {α : Type u} [BEq α] (l : List α) : "{l}から、それより前に等しいと判定される要素がある要素を除いたリスト（この型に定義された比較で）" := l.eraseDups
reading_word foldl_ {α : Type u} {β : Type v} (f : α → β → α) (init : α) (l : List β) : "{init}から始めて、{l}の要素を先頭から順に{f}で畳み込んだ値" := l.foldl f init
reading_word exceptOf (ε : Type u) (α : Type v) : "{α}（失敗のときは{ε}）" := Except ε α
reading_word exceptOk {ε : Type u} {α : Type v} (a : α) : "成功（{a}）" := (Except.ok a : Except ε α)
reading_word exceptError {ε : Type u} {α : Type v} (e : ε) : "失敗（{e}）" := (Except.error e : Except ε α)
reading_word byteArray : "バイト列" := ByteArray
reading_word pair {α : Type u} {β : Type v} (a : α) (b : β) : "（{a}、{b}）" := (a, b)
reading_word fst {α : Type u} {β : Type v} (p : α × β) : "{p}の1つ目の成分" := p.1
reading_word snd {α : Type u} {β : Type v} (p : α × β) : "{p}の2つ目の成分" := p.2

-- E5-C2, round 2 (not yet reviewed independently)
reading_word someFn {α : Type u} : "〔値を受け取り、値ありにする関数〕" := @Option.some α
reading_word optionMap {α : Type u} {β : Type v} (f : α → β) (x : Option α) : "{x}の値に{f}を適用した値（値が無ければ値なし）" := x.map f
reading_word optionBind {α : Type u} {β : Type v} (x : Option α) (f : α → Option β) : "{x}の値に{f}を適用して得る値（値が無いときと、適用して得るものが値なしのときは値なし）" := x.bind f
reading_word optionGetD {α : Type u} (x : Option α) (d : α) : "{x}の値（値が無ければ{d}）" := x.getD d
reading_word exceptToOption {ε : Type u} {α : Type v} (e : Except ε α) : "{e}が成功なら値あり（その値）、失敗なら値なし" := e.toOption
reading_word filterMap_ {α : Type u} {β : Type v} (f : α → Option β) (l : List α) : "{l}の各要素に{f}を適用し、値のある結果だけをその値にして順に並べたリスト" := l.filterMap f
reading_word mapM_option {α : Type u} {β : Type u} (f : α → Option β) (l : List α) : "{l}の各要素に{f}を適用し、1つでも値なしなら値なし、そうでなければ値あり（得た値を順に並べたリスト）" := l.mapM f
reading_word isEmpty_ {α : Type u} (l : List α) : "〔{l}が空かどうか〕" := l.isEmpty
reading_word idxOf_ {α : Type u} [BEq α] [LawfulBEq α] (a : α) (l : List α) : "{l}で最初に{a}が現れる位置（先頭が位置0。無ければ要素数）" := l.idxOf a
reading_word idxOf_inst {α : Type u} [BEq α] (a : α) (l : List α) : "{l}で最初に{a}と等しいと判定される要素の位置（先頭が位置0。無ければ要素数。この型に定義された比較で）" := l.idxOf a
reading_word stringToList (s : String) : "{s}の文字のリスト" := s.toList
reading_word byteArraySize (b : ByteArray) : "{b}のバイト数" := b.size
reading_word leanName : "Lean の名前" := Lean.Name
reading_word containsFn {α : Type u} [BEq α] [LawfulBEq α] (l : List α) : "〔要素を受け取り、{l}に含まれるかどうかを返す関数〕" := l.contains
reading_word containsFn_inst {α : Type u} [BEq α] (l : List α) : "〔要素を受け取り、{l}に等しいと判定される要素があるかどうかを返す関数（この型に定義された比較で）〕" := l.contains
reading_word hashMapGet {α : Type u} {β : Type v} [BEq α] [Hashable α] (m : Std.HashMap α β) (k : α) : "{m}で{k}に対応する値があれば値あり（その値）、無ければ値なし" := m[k]?
reading_word hashMapGetD {α : Type u} {β : Type v} [BEq α] [Hashable α] (m : Std.HashMap α β) (k : α) (d : β) : "{m}で{k}に対応する値（無ければ{d}）" := m.getD k d
reading_word at_array {α : Type u} (l : Array α) (i : Nat) : "{l}の位置{i}にある要素（先頭が位置0。その位置が無ければ値なし）" := l[i]?
reading_intro introSome {α : Type u} (x : Option α) : "{x}には値がある" value := fun a : α => x = some a
reading_word decidableEqOf (α : Type u) : "{α}の等しさの判定手続き" := DecidableEq α

end Flowtract.Reading.Ja
