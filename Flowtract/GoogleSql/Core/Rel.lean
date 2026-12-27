import Flowtract.GoogleSql.Core.Expr
import Flowtract.GoogleSql.Core.Sort
import Flowtract.GoogleSql.Core.Contract
import Flowtract.GoogleSql.Core.Agg.Lib
import Flowtract.GoogleSql.Core.Agg.Mods
import Flowtract.GoogleSql.Core.Agg.Pos

/-!
# Flowtract.GoogleSql.Core.Rel — relational operators: rows, possible errors, early rows

A query is a tree of operators (`Rel`). Its meaning for one world, one content of the tables
and one series of choices of the engine is computed (`Rel.den`) and has these parts (`Den`):

* `rows` — the rows of the result, computed as the query is documented to compute them; the
  order is not observable (`Rel.Sem`);
* `ok` — this evaluation succeeds;
* `errs` — the errors that evaluation may give, and those of everything the engine may
  compute early;
* `late` — a table the engine may have computed early here, **apart from the result**: rows a
  condition drops (WHERE, ON, HAVING, QUALIFY, LIMIT), while they are not dropped yet. An
  aggregation or a window may be computed on it. Of a join these are rows of one side; those of a side the join keeps are filled with NULL if
  they have no partner. Which part of the dropped rows it is, is a
  choice of the engine;
* `lone` — rows on which only expressions may be evaluated early: a pair a join does not
  match, a row before its join, aggregation, window or subquery, a row of a side an outer join keeps, filled with NULL.

**What is trusted of the engine** (the reading of the documentation chosen for errors): the
result is the one the query means, and a value in it is computed from its documented input.
What an engine computes early never mixes with the rows it keeps. An early aggregation below a
join sees rows of one side, each once: a join never multiplies rows for it. "More than one
row" of a scalar subquery depends on the rows the subquery keeps; a subquery that does not
use its outer row is evaluated once also if there is no outer row at all, and fails then too. A recursive
query is materialized, iteration by iteration: a row computed early inside an iteration may fail there, but is never a row of the
next iteration, nor of the operators above the recursion (`Den.recur`). `Core.Early` states this
without `late` and `lone` and proves that `errs` contains every error of it.

**A condition is applied where its columns first exist.** `FROM a, b WHERE c` and
`a JOIN b ON c` mean the same. So before a plan is given a meaning, `Rel.push` takes the
conditions of a WHERE over an inner join and those of the join together, splits them at AND
and puts each at the lowest place that has its columns. With that both spellings are the same
plan (`Rel.push_on_where`), also for the errors.

**A subquery and its outer row.** A subquery is evaluated for every row it is joined to, and
once without one: an engine may turn it into a join and start with its tables. There the
columns of the outer row do not exist. Rows that cannot be computed yet are early rows
(`Den.settle`).

**Choices of the engine** (`Choice`) are a tree that follows the plan: at every operator the
order in which it sees its rows and the part of the dropped rows that is still there. Rows are
a bag, so whatever depends on their order gets them in an order of its own choice: a scan,
MIN and MAX (`0` and `-0`), ANY_VALUE, ARRAY_AGG, an external aggregate, window or table
function, ROW_NUMBER with ties, LIMIT (`Core.Order`). Everything is computed by the kernel for given choices; the
permitted outcomes are those of all choices.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Choices -/

/-- Some order of any list, and some value for it: the value an aggregate function gives of which only facts are known
(`OpenAgg`). `each` has further ones of both, for what is computed once for every row of a list. -/
structure Shuffle (α : Type) where
  run : List α → List α
  perm : ∀ l, (run l).Perm l
  free : List α → Value := fun _ => none
  each : Nat → { g : List α → List α // ∀ l, (g l).Perm l } × (List α → Value) := fun _ => (⟨id, fun _ => .refl _⟩, fun _ => none)

/-- Some part of any list. -/
structure Part where
  run : List Cells → List Cells
  sub : ∀ l, (run l).Sublist l

@[simp] theorem Part.nil (p : Part) : p.run [] = [] := List.sublist_nil.1 (p.sub [])

instance {α : Type} : Inhabited (Shuffle α) := ⟨{ run := id, perm := fun _ => .refl _ }⟩

/-- The order the list has, with the same choice of values. -/
def Shuffle.still {α : Type} (o : Shuffle α) : Shuffle α := { run := id, perm := fun _ => .refl _, free := o.free }

@[simp] theorem Shuffle.still_run {α : Type} (o : Shuffle α) (l : List α) : o.still.run l = l := rfl
@[simp] theorem Shuffle.still_free {α : Type} (o : Shuffle α) : o.still.free = o.free := rfl
/-- The choice for row number `i`. -/
def Shuffle.tag {α : Type} (o : Shuffle α) (i : Nat) : Shuffle α := { run := (o.each i).1.1, perm := (o.each i).1.2, free := (o.each i).2 }

/-- One choice for every row. -/
def Shuffle.tagged {α : Type} (o : Nat → Shuffle α) : Shuffle α :=
  { run := id, perm := fun _ => .refl _, each := fun i => (⟨(o i).run, (o i).perm⟩, (o i).free) }

theorem Shuffle.tagged_run {α : Type} (o : Nat → Shuffle α) (i : Nat) : ((tagged o).tag i).run = (o i).run := rfl
theorem Shuffle.tagged_free {α : Type} (o : Nat → Shuffle α) (i : Nat) : ((tagged o).tag i).free = (o i).free := rfl

instance : Inhabited Part := ⟨⟨id, fun _ => .refl _⟩⟩

/-- The choices at one operator: orders of kept and of early rows, parts of the rows that are
not dropped yet, and the numbers of what is computed early. A number says at which place a
subquery or an external call is evaluated; early evaluations have numbers after those of the
kept rows, and nothing else is known about them. `joined`: a join is made with rows another join of the plan drops, because it is made first. -/
structure Local where
  order : Nat → Shuffle Row := fun _ => default
  early : Nat → Shuffle Cells := fun _ => default
  part : Nat → Part := fun _ => default
  place : Nat → Nat := id
  joined : Bool := false

/-- 意味: エンジンの選択。実行計画の形に沿った木で、演算ごとに、行を見る順序と、あとで落とす行のうち
まだ残っている部分を決める。`plain` は、何も並べ替えず、落とす行をすべて残す選択。 -/
inductive Choice where
  | plain
  | node (here : Local) (kids : Nat → Choice)

def Choice.here : Choice → Local
  | .plain => {}
  | .node h _ => h
def Choice.kid : Choice → Nat → Choice
  | .plain, _ => .plain
  | .node _ k, i => k i

/-! ## The operators -/

/-- 意味: 結合の種類。`cross` は、条件がいつも TRUE の `inner`。右外部結合は、左右を入れ替えた `left`。 -/
inductive JoinKind where
  | inner | left | full
  deriving DecidableEq, Repr

def JoinKind.outerLeft : JoinKind → Bool
  | .inner => false
  | _ => true
def JoinKind.outerRight : JoinKind → Bool
  | .full => true
  | _ => false

/-- Aggregate functions; the argument is the first column of the argument rows. NULL is
ignored, except by `countStar`, `arrayAgg` and `arrayAggBy`.

An ORDER BY inside the call is part of the function: the argument columns after the first are
its keys. Rows with equal keys come in any order.

意味: 集計関数。`anyValue` は、グループのどれかの行の、NULL でない値。`arrayAggBy` と `stringAgg` は、2 列目以降の
引数を並べ替えのキーとして読む。`ext` は、契約を宣言した外部の集計関数。

例: `ARRAY_AGG(status ORDER BY updated_on DESC LIMIT 1)` は、引数が `status` と `updated_on` の
`arrayAggBy (some 1) [降順]`。`of m f` は、指定 `m` の付いた `f` の呼び出し。`lib` は、公式文書の、そのほかの集約関数。 -/
inductive AggFn where
  | countStar
  | count
  | countDistinct
  /-- SUM of INT64. -/
  | sum
  | min
  | max
  | anyValue
  | arrayAgg
  /-- ARRAY_AGG(x ORDER BY k… LIMIT n). -/
  | arrayAggBy (limit : Option Nat) (dirs : List Dir)
  /-- STRING_AGG(x, sep ORDER BY k… LIMIT n) of STRING. -/
  | stringAgg (sep : String) (limit : Option Nat) (dirs : List Dir)
  | ext (f : Callee) (consts : Row)
  /-- A call with modifiers: the argument rows are what `AggMods.apply` leaves. Not for external functions. -/
  | of (m : AggMods) (a : AggFn)
  | lib (f : AggLib)
  deriving DecidableEq

/-- 意味: 契約を宣言した外部の集約関数であること。 -/
def AggFn.external : AggFn → Bool
  | .ext .. => true
  | .of _ a => a.external
  | _ => false

/-- Window functions over the ordered partition.

意味: ウィンドウ関数。`sumRows` は先頭の行から現在の行までの合計、`whole` は、行ごとの、区画の全体に対する集計（外部の集約関数は、区画に対して 1 度だけ呼ぶ）。`frame a n fr dirs` は、行ごとに、範囲 `fr` の行に
対する集計 `a`、`pos f n fr dirs` は、番号付けや前後の行の関数 `f`。この 2 つの引数の列は、関数に渡す `n` 個の値と、`ORDER BY` のキー（向きは `dirs`）である。
どちらも、結果が 1 つに決まらない関数では、行ごとに別の値になりうる。 -/
inductive WinFn where
  | rowNumber
  | lag
  | lead
  /-- SUM over ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW. -/
  | sumRows
  /-- An aggregate over the whole partition. -/
  | whole (a : AggFn)
  | ext (f : Callee) (consts : Row)
  /-- An aggregate over a frame; not for external functions. -/
  | frame (a : AggFn) (args : Nat) (fr : Frame) (dirs : List Dir)
  | pos (f : PosFn) (args : Nat) (fr : Option Frame) (dirs : List Dir)
  deriving DecidableEq

structure AggCall where
  fn : AggFn
  args : List Expr

/-- **Which rows of a sequence are taken**: `skip` rows are left out, then at most `count` are taken. A number alone stands for that
many rows from the first on.

意味: 並んだ行のうち取り出す範囲。先頭の `skip` 行を飛ばし、続く行を多くても `count` 行取る（`LIMIT count OFFSET skip`）。 -/
structure Span where
  skip : Nat := 0
  count : Nat
  deriving DecidableEq, Repr

instance (n : Nat) : OfNat Span n := ⟨{ count := n }⟩
instance : Coe Nat Span := ⟨fun n => { count := n }⟩

/-- 意味: 並びのうち、範囲 `n` の行。 -/
def Span.cut {α : Type} (n : Span) (l : List α) : List α := (l.drop n.skip).take n.count

/-- 意味: 並びのうち、範囲 `n` に入らない行。 -/
def Span.rest {α : Type} (n : Span) (l : List α) : List α := l.take n.skip ++ (l.drop n.skip).drop n.count

@[simp] theorem Span.cut_count {α : Type} (n : Nat) (l : List α) : Span.cut { count := n } l = l.take n := rfl
@[simp] theorem Span.cut_ofNat {α : Type} (n : Nat) (l : List α) : Span.cut (OfNat.ofNat n) l = l.take n := rfl
@[simp] theorem Span.cut_nil {α : Type} (n : Span) : n.cut ([] : List α) = [] := by simp [Span.cut]
@[simp] theorem Span.rest_nil {α : Type} (n : Span) : n.rest ([] : List α) = [] := by simp [Span.rest]

theorem Span.mem_cut {α : Type} {n : Span} {l : List α} {a : α} (h : a ∈ n.cut l) : a ∈ l := List.mem_of_mem_drop (List.mem_of_mem_take h)
theorem Span.mem_rest {α : Type} {n : Span} {l : List α} {a : α} (h : a ∈ n.rest l) : a ∈ l :=
  (List.mem_append.1 h).elim List.mem_of_mem_take fun h => List.mem_of_mem_drop (List.mem_of_mem_drop h)

/-- Every row is taken or left out. -/
theorem Span.mem_or {α : Type} (n : Span) {l : List α} {a : α} (h : a ∈ l) : a ∈ n.cut l ∨ a ∈ n.rest l := by
  rw [← List.take_append_drop n.skip l, ← List.take_append_drop n.count (l.drop n.skip)] at h
  simp only [List.mem_append] at h
  simp only [Span.cut, Span.rest, List.mem_append]
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

theorem Span.length_cut {α : Type} (n : Span) (l : List α) : (n.cut l).length = min n.count (l.length - n.skip) := by simp [Span.cut]

theorem Span.map_cut {α β : Type} (n : Span) (f : α → β) (l : List α) : (n.cut l).map f = n.cut (l.map f) := by
  simp [Span.cut, List.map_take, List.map_drop]

inductive SubKind where
  | exists
  | scalar
  deriving DecidableEq, Repr

/-- **A query as a tree of operators.** Columns are positions. An operator that computes
something per row appends it to the columns of its input.

意味: 問い合わせ。演算の木で、列は位置で指す。行ごとに何かを計算する演算は、入力の列の後ろに列を足す。

* `join k wl wr on l r` — 列は `l` の列、`r` の列の順。`wl`、`wr` はそれぞれの列の数。
* `agg keys aggs q` — 列は、キー、集計の値の順。キーが無ければグループは必ず 1 つ。
* `window part order f q` — ウィンドウ関数の値の列を足す。QUALIFY は、この上の `filter`。
* `unnest e outer q` — 配列 `e` の要素ごとに 1 行。要素と、0 から始まる位置の 2 列を足す。
* `apply k n sub q` — サブクエリの値の列を足す。サブクエリの中では、`q` の行を `Expr.outer` で読む。`n` は `q` の
  列の数。
* `call f consts args q` — 契約を宣言した外部のスカラー関数の値の列を足す。
* `rowwise f consts is n q` — 行ごとの外部の表関数。関数は、入力の行のうち位置 `is` の列だけを受け取る。結果は、入力の行の全体に、`n` 個の
  新しい列を足した行である。
* `table f consts q` — 入力全体に対する外部の表関数。 -/
inductive Rel where
  | scan (name : String)
  | values (types : List SqlType) (rows : List Row)
  | filter (p : Expr) (q : Rel)
  | project (es : List Expr) (q : Rel)
  | join (k : JoinKind) (wl wr : Nat) (on : Expr) (l r : Rel)
  | agg (keys : List Expr) (aggs : List AggCall) (q : Rel)
  | window (part : List Expr) (order : List (Expr × Dir)) (f : WinFn) (args : List Expr) (q : Rel)
  | unnest (e : Expr) (outer : Bool) (q : Rel)
  | union (l r : Rel)
  | distinct (q : Rel)
  | limit (order : List (Expr × Dir)) (n : Span) (q : Rel)
  | apply (k : SubKind) (n : Nat) (sub : Rel) (q : Rel)
  | call (f : Callee) (consts : Row) (args : List Expr) (q : Rel)
  | rowwise (f : Callee) (consts : Row) (is : List Nat) (n : Nat) (q : Rel)
  | table (f : Callee) (consts : Row) (q : Rel)
  /-- `WITH RECURSIVE`: the rows of `base`, and those `step` computes, again and again, from the new rows of the iteration before,
  which it reads under the name `workName`. `distinct`: UNION DISTINCT, otherwise UNION ALL. -/
  | recur (distinct : Bool) (base step : Rel)

/-- 意味: 再帰する問い合わせの中で、直前の繰り返しの新しい行だけを持つ作業テーブルを読む名前。BigQuery のテーブルの名前には無い字を
含むので、宣言されたテーブルの名前とは重ならない。 -/
def workName : String := "$recursive"

/-- 意味: BigQuery の文書が述べる、再帰の繰り返しの上限。500 回。 -/
def iterationLimit : Nat := 500

/-! ## Conditions -/

mutual
/-- The conditions an AND takes together; TRUE is none.

意味: 条件を AND のところで分けた並び。 -/
def Expr.conjs : Expr → List Expr
  | .conn false es => Expr.conjsAll es
  | .lit .bool (some (.bool true)) => []
  | e => [e]
def Expr.conjsAll : List Expr → List Expr
  | [] => []
  | e :: es => e.conjs ++ Expr.conjsAll es
end

mutual
/-- Every column of the row the expression reads satisfies `p`. -/
def Expr.colsAll (p : Nat → Bool) : Expr → Bool
  | .col i => p i
  | .outer _ | .lit _ _ => true
  | .call _ as | .safe _ as | .conn _ as => Expr.colsAllList p as
  | .ite c a b => c.colsAll p && a.colsAll p && b.colsAll p
  | .ifNull a b => a.colsAll p && b.colsAll p
def Expr.colsAllList (p : Nat → Bool) : List Expr → Bool
  | [] => true
  | e :: es => e.colsAll p && Expr.colsAllList p es
end

mutual
/-- The expression over the columns after the first `n`. -/
def Expr.drop (n : Nat) : Expr → Expr
  | .col i => .col (i - n)
  | .outer i => .outer i
  | .lit t v => .lit t v
  | .call f as => .call f (Expr.dropList n as)
  | .safe f as => .safe f (Expr.dropList n as)
  | .conn b as => .conn b (Expr.dropList n as)
  | .ite c a b => .ite (c.drop n) (a.drop n) (b.drop n)
  | .ifNull a b => .ifNull (a.drop n) (b.drop n)
def Expr.dropList (n : Nat) : List Expr → List Expr
  | [] => []
  | e :: es => e.drop n :: Expr.dropList n es
end

/-- The conditions that read columns of the left side only. -/
def onLeft (wl : Nat) (cs : List Expr) : List Expr := cs.filter fun c => c.colsAll (· < wl)
/-- Of the others, those that read columns of the right side only, over its columns. -/
def onRight (wl : Nat) (cs : List Expr) : List Expr :=
  (cs.filter fun c => !c.colsAll (· < wl) && c.colsAll (wl ≤ ·)).map (·.drop wl)
/-- The conditions that need both sides. -/
def onBoth (wl : Nat) (cs : List Expr) : List Expr :=
  cs.filter fun c => !c.colsAll (· < wl) && !c.colsAll (wl ≤ ·)

/-- A condition that drops something: every one but TRUE.

意味: 行を落としうる条件であること。いつも TRUE の条件は、何も落とさない。 -/
def Expr.drops (p : Expr) : Bool := !p.conjs.isEmpty

/-- 意味: 結合の左側の場所。内部結合は、左の行を落としうる。左の行を残す結合の条件は、左の行も、その中の結合の相手も落とさない。 -/
def Site.left (s : Site) (k : JoinKind) : Site := (s.at 0).under (!k.outerLeft)
/-- 意味: 結合の右側の場所。右の行を残さない結合は、右の行を落としうる。 -/
def Site.right (s : Site) (k : JoinKind) : Site := (s.at 1).under (!k.outerRight)

@[simp] theorem Site.left_node (s : Site) (k : JoinKind) : (s.left k).node = s.node := rfl
@[simp] theorem Site.right_node (s : Site) (k : JoinKind) : (s.right k).node = s.node := rfl

/-- 意味: FROM の無い 1 行であること。`FROM UNNEST(配列)` は、この行に配列の要素を並べる。相手の行が無いので、結合ではない。 -/
def Rel.oneRow : Rel → Bool
  | .values _ [_] => true
  | _ => false

/-- **Something inside `q` can drop rows**: a condition or an inner join. A comma or CROSS JOIN with UNNEST is one: it drops a row whose array is empty.
A subquery that adds a column drops none.

意味: `q` の中に、行を落としうる条件か内部結合があること。UNNEST とのコンマの結合と CROSS JOIN も、配列が空の行を落とすので、これに当たる。
列を足すだけのサブクエリは、行を落とさない。 -/
def Rel.drops : Rel → Bool
  | .scan _ | .values .. => false
  | .filter p q => p.drops || q.drops
  | .join k _ _ _ l r => k == .inner || l.drops || r.drops
  | .union l r | .recur _ l r => l.drops || r.drops
  | .unnest _ outer q => !outer && !q.oneRow || q.drops
  | .project _ q | .agg _ _ q | .window _ _ _ _ q | .distinct q | .limit _ _ q | .apply _ _ _ q
  | .call _ _ _ q | .rowwise _ _ _ _ q | .table _ _ q => q.drops

/-- 意味: サブクエリの中に、外側の行と結び付ける条件のほかに、行を落としうるものがあること。サブクエリを外部結合に直すとき、いちばん上の条件は、その結合の条件になる。 -/
def Rel.dropsIn : Rel → Bool
  | .filter _ q => q.drops
  | .project _ q | .agg _ _ q | .window _ _ _ _ q | .distinct q | .limit _ _ q => q.dropsIn
  | q => q.drops

mutual
/-- 意味: 式が読む、外側の行の列の番号が、すべて `p` を満たすこと。 -/
def Expr.outersAll (p : Nat → Bool) : Expr → Bool
  | .outer i => p i
  | .col _ | .lit .. => true
  | .call _ as | .safe _ as | .conn _ as => Expr.outersAllList p as
  | .ite c a b => c.outersAll p && a.outersAll p && b.outersAll p
  | .ifNull a b => a.outersAll p && b.outersAll p
def Expr.outersAllList (p : Nat → Bool) : List Expr → Bool
  | [] => true
  | e :: es => e.outersAll p && Expr.outersAllList p es
end

/-- The subqueries inside `q` read a row of `q` and not the one outside; what they need of that one, `q` puts into its own row first.

意味: サブクエリ `q` の演算の式が読む、外側の行の列の番号が、すべて `p` を満たすこと。`q` の中のサブクエリの外側の行は、`q` の中の行なので、数えない。 -/
def Rel.outersAll (p : Nat → Bool) : Rel → Bool
  | .scan _ | .values .. => true
  | .filter e q => e.outersAll p && q.outersAll p
  | .project es q => Expr.outersAllList p es && q.outersAll p
  | .join _ _ _ on l r => on.outersAll p && l.outersAll p && r.outersAll p
  | .union l r | .recur _ l r => l.outersAll p && r.outersAll p
  | .unnest e _ q => e.outersAll p && q.outersAll p
  | .agg keys aggs q => Expr.outersAllList p keys && aggs.all (Expr.outersAllList p ·.args) && q.outersAll p
  | .window part order _ args q =>
    Expr.outersAllList p part && Expr.outersAllList p (order.map (·.1)) && Expr.outersAllList p args && q.outersAll p
  | .limit order _ q => Expr.outersAllList p (order.map (·.1)) && q.outersAll p
  | .call _ _ args q => Expr.outersAllList p args && q.outersAll p
  | .distinct q | .apply _ _ _ q | .rowwise _ _ _ _ q | .table _ _ q => q.outersAll p

/-- **A subquery needs its row**: the columns it reads of the row `c` outside are there. One that reads none needs no row.

意味: サブクエリ `q` が読む外側の行の列が、行 `c` に、すべてあること。外側の行を読まないサブクエリでは、いつも成り立つ。 -/
def Rel.finds (q : Rel) (c : Cells) : Bool := q.outersAll fun i => (c.getD i none).isSome

/-- 意味: 条件をまとめて `q` に適用する。 -/
def Rel.where (cs : List Expr) (q : Rel) : Rel :=
  match cs with
  | [] => q
  | cs => .filter (.conn false cs) q

/-- **The plan with every condition at its place**: `cs` are the conditions of the WHERE above
that have no place yet.

意味: 条件を、列がそろう最も下の場所に置いた実行計画。内部結合では、ON の条件と、上の WHERE の条件を合わせて
分ける。ほかの演算の上の条件は、動かさない。 -/
def Rel.push : List Expr → Rel → Rel
  | cs, .filter p q => q.push (p.conjs ++ cs)
  | cs, .join .inner wl wr on l r =>
    .join .inner wl wr (.conn false (onBoth wl (on.conjs ++ cs))) (l.push (onLeft wl (on.conjs ++ cs)))
      (r.push (onRight wl (on.conjs ++ cs)))
  | cs, .join k wl wr on l r => .where cs (.join k wl wr on (l.push []) (r.push []))
  | cs, .scan n => .where cs (.scan n)
  | cs, .values ts rows => .where cs (.values ts rows)
  | cs, .project es q => .where cs (.project es (q.push []))
  | cs, .agg keys aggs q => .where cs (.agg keys aggs (q.push []))
  | cs, .window part order f args q => .where cs (.window part order f args (q.push []))
  | cs, .unnest e o q => .where cs (.unnest e o (q.push []))
  | cs, .union l r => .where cs (.union (l.push []) (r.push []))
  | cs, .distinct q => .where cs (.distinct (q.push []))
  | cs, .limit order n q => .where cs (.limit order n (q.push []))
  | cs, .apply k n sub q => .where cs (.apply k n (sub.push []) (q.push []))
  | cs, .call f consts args q => .where cs (.call f consts args (q.push []))
  | cs, .rowwise f consts is n q => .where cs (.rowwise f consts is n (q.push []))
  | cs, .table f consts q => .where cs (.table f consts (q.push []))
  | cs, .recur d b st => .where cs (.recur d (b.push []) (st.push []))

/-- **ON and WHERE mean the same** for an inner join: both spellings are the same plan, so
their rows and their possible errors are the same.

**内部結合の条件は、ON に書いても、直積の上の WHERE に書いても、同じ実行計画になる。結果の行も、起こりうる
エラーも同じである。** -/
theorem Rel.push_on_where (cs : List Expr) (p : Expr) (wl wr : Nat) (l r : Rel) :
    (Rel.filter p (.join .inner wl wr (.lit .bool (Value.bool true)) l r)).push cs =
      (Rel.join .inner wl wr p l r).push cs := by
  simp only [Rel.push, Expr.conjs, Value.bool, List.nil_append]

/-! ## What an operator computes -/

/-- 意味: 演算の結果。結果の行、評価が成功するか、起こりうるエラー、早く計算されたかもしれないテーブル、
式だけが早く評価されうる行。 -/
structure Den where
  rows : List Row
  ok : Bool
  errs : List Err
  late : List Cells
  lone : List Cells

/-- 意味: 上の演算の式が評価されうるすべての行。 -/
def Den.reach (d : Den) : List Cells := d.rows.map Row.full ++ d.late ++ d.lone

/-- An expression in its context: what remains is the row. -/
abbrev CellFn := Cells → EDen

def rowOf (fs : List CellFn) (r : Row) : Row := fs.map fun f => (f r.full).val
def rowOk (fs : List CellFn) (r : Row) : Bool := fs.all fun f => (f r.full).ok
def cellsOf (fs : List CellFn) (c : Cells) : Cells := fs.map fun f => (f c).cell
def errsOn (fs : List CellFn) (cs : List Cells) : List Err := cs.flatMap fun c => fs.flatMap fun f => (f c).errs

/-- The row, if every column exists. -/
def fullRow? : Cells → Option Row
  | [] => some []
  | some v :: c => (fullRow? c).map (v :: ·)
  | none :: _ => none

def fullRows? : List Cells → Option (List Row)
  | [] => some []
  | c :: cs => match fullRow? c, fullRows? cs with
    | some r, some rs => some (r :: rs)
    | _, _ => none

def exprsOf (env : Env) (out : Cells) (es : List Expr) : List CellFn := es.map fun e c => e.eval env out c

def absent (n : Nat) : Cells := List.replicate n none

namespace Den

/-- The input of an operator: if the operator cannot be computed on all rows yet (`ready` is
false), they are early rows, and no row is kept.

意味: 演算の入力。まだ計算できない行があるうちは、入力の行はすべて「早い」行として扱う。 -/
def settle (ready : Bool) (part : Part) (d : Den) : Den :=
  if ready then d else
    let early := d.rows.map Row.full ++ d.late
    ⟨[], false, d.errs, part.run early, early ++ d.lone⟩

/-- Every expression has a value on every row. -/
def ready (fs : List CellFn) (d : Den) : Bool := d.ok && d.rows.all (rowOk fs)

/-- The rows on which the condition is TRUE. -/
def filter (p : CellFn) (part : Nat → Part) (d₀ : Den) : Den :=
  let d := d₀.settle (d₀.ready [p]) (part 1)
  let early := (d.rows.filter fun r => !(p r.full).val.isTrue).map Row.full ++ d.late
  { rows := d.rows.filter fun r => (p r.full).val.isTrue
    ok := d.ok
    errs := d.errs ++ errsOn [p] d₀.reach
    late := (part 0).run early
    lone := early ++ d.lone }

def project (fs : List CellFn) (part : Nat → Part) (d₀ : Den) : Den :=
  let d := d₀.settle (d₀.ready fs) (part 1)
  { rows := d.rows.map (rowOf fs)
    ok := d.ok
    errs := d.errs ++ errsOn fs d₀.reach
    late := d.late.map (cellsOf fs)
    lone := d.lone.map (cellsOf fs) }

def pairs {α : Type} (xs ys : List (List α)) : List (List α) := xs.flatMap fun a => ys.map (a ++ ·)

/-- The right rows that match a left row. -/
def matched (on : CellFn) (a : Row) (ys : List Row) : List Row :=
  ys.filter fun b => (on (Row.full (a ++ b))).val.isTrue

/-- The rows one left row gives; without a match, in an outer join, itself filled with NULL. -/
def leftRows (outer : Bool) (wr : Nat) (a : Row) (bs : List Row) : List Row :=
  if bs.isEmpty && outer then [a ++ nulls wr] else bs.map (a ++ ·)

/-- Rows of one side before the join: the columns of the other side do not exist yet. -/
def besideL (wr : Nat) (cs : List Cells) : List Cells := cs.map (· ++ absent wr)
def besideR (wl : Nat) (cs : List Cells) : List Cells := cs.map (absent wl ++ ·)

/-- Where the condition of a join may be evaluated: on every pair, and on every row of one
side alone. -/
def onCells (wl wr : Nat) (xs ys : List Cells) : List Cells := pairs xs ys ++ besideL wr xs ++ besideR wl ys

/-- **None of the pairs `cs` is one the join makes**, and that is known: the condition has a value on each of them. While a column it needs is
not there yet, no plan can say that a row has no partner. `c` is the row itself filled with NULL: that the condition has a value or an error on it
says that the columns it reads of the row are there, also where there is no pair at all.

意味: 行の組 `cs` のどれでも、結合の条件に値があり、TRUE でないこと。`c` はその行に NULL を補ったもので、条件が読むこの行の列がそろっていることを、
組が 1 つも無いときにも求める。条件の列がまだ無いうちは、相手が無いとは言えない。 -/
def unmatched (on : CellFn) (c : Cells) (cs : List Cells) : Bool :=
  ((on c).ok || !(on c).errs.isEmpty) && cs.all fun c => (on c).ok && !(on c).val.isTrue

/-- An early row of the left side of a join, whose right side delivers `ys`. If the join keeps the rows of the left side and none of `ys` is a
partner, it is filled with NULL, as the join does it; otherwise the columns of the other side do not exist yet.

意味: 結合の左側の、早い行。結合が左の行を残し、右側の行 `ys` に相手が無ければ、右の列を NULL で埋めた行。そうでなければ、右の列は
まだ無い。 -/
def fillL (keep : Bool) (wr : Nat) (on : CellFn) (ys : List Row) (c : Cells) : Cells :=
  c ++ if keep && unmatched on (c ++ (nulls wr).full) (ys.map (c ++ ·.full)) then (nulls wr).full else absent wr

/-- 意味: 結合の右側の、早い行。結合が右の行を残し、左側の行 `xs` に相手が無ければ、左の列を NULL で埋めた行。そうでなければ、左の列は
まだ無い。 -/
def fillR (keep : Bool) (wl : Nat) (on : CellFn) (xs : List Row) (c : Cells) : Cells :=
  (if keep && unmatched on ((nulls wl).full ++ c) (xs.map (·.full ++ c)) then (nulls wl).full else absent wl) ++ c

/-- The rows of the sides an outer join keeps, filled with NULL, where an expression above may meet them so: those without a partner, and **every**
row if something can drop the partner first (`goneL`: rows of the left side, `goneR`: of the right side).

意味: 外部結合が残す側の行を、もう一方の側の列を NULL で埋めて並べたもの。相手の無い行と、相手が先に落ちうるときは（`goneL` は左の行、`goneR` は右の行について）、
すべての行。`l` と `r` は、結合の両側の結果の行。 -/
def padded (k : JoinKind) (wl wr : Nat) (on : CellFn) (goneL goneR : Bool) (l r : List Row) (xs ys : List Cells) : List Cells :=
  (if k.outerLeft then (xs.filter fun c => goneR || unmatched on (c ++ (nulls wr).full) (r.map (c ++ ·.full))).map (· ++ (nulls wr).full) else []) ++
    if k.outerRight then (ys.filter fun c => goneL || unmatched on ((nulls wl).full ++ c) (l.map (·.full ++ c))).map ((nulls wl).full ++ ·) else []

@[simp] theorem padded_nil (k : JoinKind) (wl wr : Nat) (on : CellFn) (a b : Bool) (l r : List Row) : padded k wl wr on a b l r [] [] = [] := by
  simp [padded]

/-- An inner join fills nothing with NULL. -/
@[simp] theorem padded_inner (wl wr : Nat) (on : CellFn) (a b : Bool) (l r : List Row) (xs ys : List Cells) :
    padded .inner wl wr on a b l r xs ys = [] := rfl

/-- The pairs that start with the row `a`, among `a` beside each of `bs`: those on which the condition is TRUE. -/
def partners (on : CellFn) (a : Cells) (bs : List Cells) : List Cells := (bs.map (a ++ ·)).filter fun c => (on c).val.isTrue

/-- **The join made before another join of the plan**: `a JOIN b JOIN c` may be computed as `a JOIN (b JOIN c)`. Then rows of `b` that find nothing
in `a` meet rows of `c` first. These are the pairs the condition of this join accepts, with at least one row that something below drops (`late`). A
LEFT JOIN may change places with a join on its left side only, and fills such a row with NULL where it has no partner; a FULL JOIN with none.

意味: 計画の中のほかの結合より先に、この結合をしたときの行。結合の条件が成り立つ行の組のうち、どちらかの行を、下の演算が落とすもの。左外部結合が順序を入れ替えられるのは、
左側の中の結合とだけで、相手の無い行は NULL で埋める。完全外部結合は、入れ替えられない。 -/
def reordered (k : JoinKind) (wr : Nat) (on : CellFn) (l r : Den) : List Cells :=
  match k with
  | .inner => (l.rows.map Row.full).flatMap (fun a => partners on a r.late) ++ l.late.flatMap fun a => partners on a (r.rows.map Row.full ++ r.late)
  | .left => l.late.flatMap fun a => partners on a (r.rows.map Row.full) ++
      if unmatched on (a ++ (nulls wr).full) (r.rows.map (a ++ ·.full)) then [a ++ (nulls wr).full] else []
  | .full => []

/-- Where nothing below drops a row, the order of the joins gives no other rows. -/
@[simp] theorem reordered_void (k : JoinKind) (wr : Nat) (on : CellFn) (a b : Bool) (e e' : List Err) (rs rs' : List Row) (x y : List Cells) :
    reordered k wr on ⟨rs, a, e, [], x⟩ ⟨rs', b, e', [], y⟩ = [] := by cases k <;> simp [reordered, partners]

/-- A join. `late`: rows of one side, each once — those without a partner, unless the join keeps them, and those an input has early; of a side
the join keeps, filled with NULL where there is no partner, because the join may be computed before a condition or a join below it; or, if `joined`, the rows this join makes when it is made before
another one (`reordered`). `lone`: every
pair, every row of one side alone, and rows of a side the join keeps filled with NULL (`padded`); `goneL`, `goneR`: something can drop rows of the
left or right side before the join is made. -/
def join (k : JoinKind) (wl wr : Nat) (on : CellFn) (goneL goneR : Bool) (part : Nat → Part) (joined : Bool) (l₀ r₀ : Den) : Den :=
  let ready := l₀.ok && r₀.ok && (pairs l₀.rows r₀.rows).all fun x => (on (Row.full x)).ok
  let l := l₀.settle ready (part 1)
  let r := r₀.settle ready (part 2)
  let freeL := l.rows.filter fun a => (matched on a r.rows).isEmpty
  let freeR := r.rows.filter fun b => l.rows.all fun a => !(on (Row.full (a ++ b))).val.isTrue
  { rows := (l.rows.flatMap fun a => leftRows k.outerLeft wr a (matched on a r.rows)) ++
      (if k.outerRight then freeR.map (nulls wl ++ ·) else [])
    ok := ready
    errs := l₀.errs ++ r₀.errs ++ errsOn [on] (onCells wl wr l₀.reach r₀.reach)
    late := (part 0).run (if joined then reordered k wr on l₀ r₀ else
      ((if k.outerLeft then [] else freeL.map Row.full) ++ l.late).map (fillL k.outerLeft wr on r₀.rows) ++
        ((if k.outerRight then [] else freeR.map Row.full) ++ r.late).map (fillR k.outerRight wl on l₀.rows))
    lone := onCells wl wr l.reach r.reach ++ padded k wl wr on goneL goneR l₀.rows r₀.rows l.reach r.reach }

/-- The distinct keys, each once. NULL is a key like any other. -/
def keysOf {α β : Type} [DecidableEq β] (key : α → β) (rows : List α) : List β := (rows.map key).eraseDups

def groupOf {α β : Type} [DecidableEq β] (key : α → β) (rows : List α) (k : β) : List α :=
  rows.filter fun r => decide (key r = k)

def groups {α β : Type} [DecidableEq β] (key : α → β) (rows : List α) : List (β × List α) :=
  (keysOf key rows).map fun k => (k, groupOf key rows k)

end Den

/-! ## Aggregates and window functions on argument rows -/

/-- The outcome of an external call that gives one value. Every failure of an external call is
the error `external`, whatever the world calls it. -/
def oneValue : Except Err Table → EDen
  | .ok [[v]] => .pure v
  | .ok _ => ⟨none, false, [.typeMismatch]⟩
  | .error _ => ⟨none, false, [.external]⟩

/-- MAX_BY(x, y), MIN_BY(x, y) and ANY_VALUE(x HAVING MAX y) where x is NULL in every row with the greatest y. The modifier alone gives NULL, and so did
BigQuery. The page of ANY_VALUE says that rows for which the expression is NULL "aren't considered", by which these rows are left out first and the greatest y of
the others counts. Both are permitted; the engine chooses by `v`.

意味: 指定 `m` の付いた集計関数が、指定を適用する前の行。`HAVING` の付いた `ANY_VALUE`（`MAX_BY` と `MIN_BY` を含む）では、`v` が NULL でなければ、値が NULL の行を先に除く。
ほかの関数では、すべての行。 -/
def AggFn.given (m : AggMods) (v : Value) (rows : List Row) : AggFn → List Row
  | .anyValue => if m.having.isSome && v.isSome then m.present rows else rows
  | _ => rows

theorem AggFn.given_mem {m : AggMods} {v : Value} {rows : List Row} {a : AggFn} {r : Row} (h : r ∈ a.given m v rows) : r ∈ rows := by
  unfold given at h
  split at h
  · split at h
    · exact (List.mem_filter.1 h).1
    · exact h
  · exact h

theorem AggFn.given_free {m : AggMods} {v : Value} {rows : List Row} {a : AggFn} (h : m.having = none) : a.given m v rows = rows := by
  unfold given; split <;> simp [h]

@[simp] theorem AggFn.given_nil {m : AggMods} {v : Value} {a : AggFn} : a.given m v [] = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ h => nomatch given_mem h

/-- 意味: 集計関数の値。引数の行の集まりに対して 1 つの値を返す。行の順序で値が変わりうる関数は、エンジンの選ぶ
順序 `ord` で行を見る。`HAVING MAX`、`HAVING MIN` の付いた呼び出しでは、最後に選ばれる値だけでなく、行を読む途中で最大（最小）だった値の行に
対するエラーも起こりうる。 -/
def AggFn.run (w : World) (s : Site) (ord : Shuffle Row) (rows : List Row) : AggFn → EDen
  | .of m a => if a.external then ⟨none, false, [.typeMismatch]⟩ else
      let given := a.given m (ord.free []) (ord.run rows)
      let r := a.run w s ord.still (m.apply given)
      { r with errs := r.errs ++ (m.tried given).flatMap fun g => (a.run w s ord.still g).errs }
  | .lib f => f.entry.run (ord.free (ord.run rows)) (ord.run rows)
  | .countStar => sizeDen .count rows.length
  | .count => sizeDen .count (nonNull (firstCol rows)).length
  | .countDistinct => sizeDen .count ((nonNull (firstCol rows)).map Value.standard).eraseDups.length
  | .sum => sumDen (firstCol rows)
  | .min => .pure (extreme (fun a b => a.le b) (firstCol (ord.run rows)))
  | .max => .pure (extreme (fun a b => b.le a) (firstCol (ord.run rows)))
  | .anyValue => .pure ((nonNull (firstCol (ord.run rows))).headD none)
  | .arrayAgg => if rows.isEmpty then .pure none
      else if InInt64 (firstCol (ord.run rows)).length then .pure (some (.arr (firstCol (ord.run rows))))
      else ⟨none, false, [.size .length]⟩
  | .arrayAggBy limit dirs => if rows.isEmpty then .pure none
      else if InInt64 (orderedCol dirs limit (ord.run rows)).length then
        .pure (some (.arr (orderedCol dirs limit (ord.run rows))))
      else ⟨none, false, [.size .length]⟩
  | .stringAgg sep limit dirs => .pure (joinText sep (orderedCol dirs limit
      ((ord.run rows).filter fun r => (r.headD none).isSome)))
  | .ext f consts => oneValue (w.ext s f ⟨consts, ord.run rows⟩)

/-- Only an external aggregate reads the world. -/
theorem AggFn.run_world {w w' : World} {s s' : Site} : ∀ {a : AggFn} {ord : Shuffle Row} {rows : List Row}, a.external = false →
    a.run w s ord rows = a.run w' s' ord rows
  | .of m a, ord, rows, h => by
    simp only [AggFn.external] at h
    simp only [AggFn.run, h, Bool.false_eq_true, ↓reduceIte]
    have e : ∀ rows, a.run w s ord.still rows = a.run w' s' ord.still rows := fun _ => AggFn.run_world h
    simp only [e]
  | .ext .., _, _, h => nomatch h
  | .countStar, _, _, _ | .count, _, _, _ | .countDistinct, _, _, _ | .sum, _, _, _ | .min, _, _, _ | .max, _, _, _ | .anyValue, _, _, _
  | .arrayAgg, _, _, _ | .arrayAggBy .., _, _, _ | .stringAgg .., _, _, _ | .lib _, _, _, _ => rfl

/-- Without `HAVING MAX` or `HAVING MIN`, a function with modifiers does what the function does on the rows they leave. -/
theorem AggFn.run_free {w : World} {s : Site} {ord : Shuffle Row} {rows : List Row} {m : AggMods} {a : AggFn} (h : m.having = none)
    (he : a.external = false) : (AggFn.of m a).run w s ord rows = a.run w s ord.still (m.apply (ord.run rows)) := by
  simp only [AggFn.run, AggFn.given_free h, he, Bool.false_eq_true, ↓reduceIte, AggMods.tried_none h, List.flatMap_nil, List.append_nil]

/-- The value depends on the world only through the answers at the site. -/
theorem AggFn.run_same {w w' : World} {s : Site} (h : w'.ext s = w.ext s) {a : AggFn} {ord : Shuffle Row} {rows : List Row} :
    a.run w' s ord rows = a.run w s ord rows := by
  cases ha : a.external
  · exact AggFn.run_world ha
  · cases a <;> first | (cases ha; done) | simp only [AggFn.run, h]
    simp only [AggFn.external] at ha; simp only [ha, ↓reduceIte]

/-- The arguments in front of the order keys, and the keys of row `j`. -/
def winArgs (args : Nat) (rows : List Row) : List Row := rows.map (·.take args)
def winKey (args : Nat) (rows : List Row) (j : Nat) : List Value := ((rows[j]?).getD []).drop args

/-- 意味: 行 `i` の範囲に入る行の、関数に渡す引数。 -/
def frameOf (args : Nat) (fr : Frame) (dirs : List Dir) (rows : List Row) (i : Nat) : List Row :=
  (fr.rows dirs (winKey args rows) rows.length i).filterMap ((winArgs args rows)[·]?)

/-- 意味: ウィンドウ関数の値。順に並べた区画の引数の行と、その中の位置に対して 1 つの値を返す。 -/
def WinFn.run (w : World) (s : Site) (ord : Shuffle Row) (rows : List Row) (i : Nat) : WinFn → EDen
  | .rowNumber => sizeDen .rowNumber (i + 1)
  | .lag => .pure (if i = 0 then none else ((rows[i - 1]?).map (·.headD none)).getD none)
  | .lead => .pure (((rows[i + 1]?).map (·.headD none)).getD none)
  | .sumRows => sumDen (firstCol (rows.take (i + 1)))
  | .whole a => a.run w s (if a.external then ord else ord.tag i) rows
  | .ext f consts => match w.ext s f ⟨consts, rows⟩ with
    | .ok t => match t[i]? with
      | some [v] => .pure v
      | _ => ⟨none, false, [.typeMismatch]⟩
    | .error _ => ⟨none, false, [.external]⟩
  | .frame a args fr dirs => a.run w s (ord.tag i) (frameOf args fr dirs rows i)
  | .pos f args fr dirs => f.run ((ord.tag i).free (winArgs args rows)) (spotOf (winArgs args rows) dirs (winKey args rows) fr i)

namespace Den

/-- A function of argument rows on early rows: it cannot be computed yet if an argument is
missing on some row. -/
def onCellRows (args : List CellFn) (run : List Row → EDen) (g : List Cells) : EDen :=
  match fullRows? (g.map (cellsOf args)) with
  | some rows => run rows
  | none => .absent

/-- The aggregates of a query: arguments, and the function given the number of the group. -/
abbrev AggSpec := List (List CellFn × (Nat → List Row → EDen))

def AggSpec.kept (aggs : AggSpec) (i : Nat) (g : List Row) : List EDen := aggs.map fun a => a.2 i (g.map (rowOf a.1))
def AggSpec.early (aggs : AggSpec) (i : Nat) (g : List Cells) : List EDen := aggs.map fun a => onCellRows a.1 (a.2 i) g
def AggSpec.args (aggs : AggSpec) : List CellFn := aggs.flatMap (·.1)

/-- The groups of the kept rows. Without keys there is exactly one. -/
def keptGroups (keys : List CellFn) (rows : List Row) : List (Row × List Row) :=
  if keys.isEmpty then [([], rows)] else groups (rowOf keys) rows

/-- GROUP BY. `late`: the groups of the early rows, apart from the others. -/
def agg (keys : List CellFn) (aggs : AggSpec) (part : Nat → Part) (place : Nat → Nat) (d₀ : Den) : Den :=
  let d := d₀.settle (d₀.ready (keys ++ aggs.args)) (part 1)
  let kept := (if d.ok then keptGroups keys d.rows else []).zipIdx.map fun x => (x.1.1, aggs.kept x.2 x.1.2)
  let early := (groups (cellsOf keys) d.late).zipIdx.map fun x => (x.1.1, aggs.early (kept.length + place x.2) x.1.2)
  { rows := kept.map fun x => x.1 ++ x.2.map (·.val)
    ok := d.ok && kept.all fun x => x.2.all (·.ok)
    errs := d.errs ++ errsOn (keys ++ aggs.args) d₀.reach ++
      kept.flatMap (fun x => x.2.flatMap (·.errs)) ++ early.flatMap fun x => x.2.flatMap (·.errs)
    late := early.map fun x => x.1 ++ x.2.map (·.cell)
    lone := (early.map fun x => x.1 ++ x.2.map (·.cell)) ++ d.reach.map fun c => cellsOf keys c ++ absent aggs.length }

/-- A partition in the order of its keys. -/
def sorted {α : Type} (order : α → Row) (dirs : List Dir) (sh : Shuffle α) (g : List α) : List α :=
  sortBy (fun a b => keysLe dirs (order a) (order b)) (sh.run g)

/-- Every row with the value of the function `f` (number of the partition, ordered partition,
position); `n` numbers the partitions. -/
def windowOf {α β : Type} [DecidableEq β] (part : α → β) (order : α → Row) (dirs : List Dir) (sh : Nat → Shuffle α)
    (f : Nat → List α → Nat → EDen) (n : Nat → Nat) (rows : List α) : List (α × EDen) :=
  (groups part rows).zipIdx.flatMap fun x =>
    (sorted order dirs (sh x.2) x.1.2).zipIdx.map fun y => (y.1, f (n x.2) (sorted order dirs (sh x.2) x.1.2) y.2)

/-- The order keys of an early row; one that does not exist yet is taken as NULL. -/
def orderCells (order : List CellFn) (c : Cells) : Row := (cellsOf order c).map (·.getD none)

def window (keys order : List CellFn) (dirs : List Dir) (args : List CellFn) (run : Nat → List Row → Nat → EDen)
    (sh : Nat → Shuffle Row) (sh' : Nat → Shuffle Cells) (part : Nat → Part) (place : Nat → Nat)
    (d₀ : Den) : Den :=
  let d := d₀.settle (d₀.ready (keys ++ order ++ args)) (part 1)
  let kept := windowOf (rowOf keys) (rowOf order) dirs sh (fun j g i => run j (g.map (rowOf args)) i) id d.rows
  let early := windowOf (cellsOf keys) (orderCells order) dirs sh' (fun j g i => onCellRows args (run j · i) g)
    (fun j => (keysOf (rowOf keys) d.rows).length + place j) d.late
  { rows := kept.map fun x => x.1 ++ [x.2.val]
    ok := d.ok && kept.all (·.2.ok)
    errs := d.errs ++ errsOn (keys ++ order ++ args) d₀.reach ++ kept.flatMap (·.2.errs) ++ early.flatMap (·.2.errs)
    late := early.map fun x => x.1 ++ [x.2.cell]
    lone := (early.map fun x => x.1 ++ [x.2.cell]) ++ d.reach.map (· ++ absent 1) }

/-- The elements of an array with their positions; NULL has none. -/
def elems : Value → List Row
  | some (.arr xs) => xs.zipIdx.map fun x => [x.1, some (.int x.2)]
  | _ => []

def unnestRow (e : CellFn) (outer : Bool) (r : Row) : List Row := leftRows outer 2 r (elems (e r.full).val)

def unnestCells (e : CellFn) (outer : Bool) (c : Cells) : List Cells :=
  if (e c).ok then (leftRows outer 2 [] (elems (e c).val)).map fun x => c ++ x.full else []

/-- The elements of an array beside their rows. With LEFT JOIN, a row is also met filled with NULL if something above can drop its elements first
(`gone`). -/
def unnest (e : CellFn) (outer gone : Bool) (part : Nat → Part) (d₀ : Den) : Den :=
  let d := d₀.settle (d₀.ready [e]) (part 1)
  { rows := d.rows.flatMap (unnestRow e outer)
    ok := d.ok
    errs := d.errs ++ errsOn [e] d₀.reach
    late := d.late.flatMap (unnestCells e outer)
    lone := (d.late ++ d.lone).flatMap (unnestCells e outer) ++ d.reach.map (· ++ absent 2) ++
      if outer && gone then d.reach.map (· ++ (nulls 2).full) else [] }

def union (l r : Den) : Den :=
  { rows := l.rows ++ r.rows, ok := l.ok && r.ok, errs := l.errs ++ r.errs,
    late := l.late ++ r.late, lone := l.lone ++ r.lone }

def distinct (part : Part) (d : Den) : Den :=
  { d with rows := d.rows.eraseDups, late := part.run d.late.eraseDups, lone := d.late ++ d.lone }

def limit (order : List CellFn) (dirs : List Dir) (n : Span) (sh : Shuffle Row) (part : Nat → Part) (d₀ : Den) : Den :=
  let d := d₀.settle (d₀.ready order) (part 1)
  let s := sorted (rowOf order) dirs sh d.rows
  let early := (n.rest s).map Row.full ++ d.late
  { rows := n.cut s
    ok := d.ok
    errs := d.errs ++ errsOn order d₀.reach
    late := (part 0).run early
    lone := early ++ d.lone }

/-- The value of a subquery. It depends on the rows the subquery keeps, and so does "more than
one row". -/
def subVal (k : SubKind) (s : Den) : EDen :=
  if !s.ok then ⟨none, false, s.errs⟩ else
    match k with
    | .exists => ⟨some (.bool !s.rows.isEmpty), true, s.errs⟩
    | .scalar =>
      match s.rows with
      | [] => ⟨none, true, s.errs⟩
      | [r] => ⟨r.headD none, true, s.errs⟩
      | _ => ⟨none, false, s.errs ++ [.manyRows]⟩

/-- Appends one column that is computed per row, given the number of the row: for the kept
rows, and early for any row there is. `more`: the cells an expression above may meet instead
of the value. -/
def append (one : Nat → Cells → EDen) (more : Nat → Cells → List Cell) (part : Nat → Part) (place : Nat → Nat)
    (d₀ : Den) : Den :=
  let d := d₀.settle (d₀.ok && d₀.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) (part 1)
  let n := d₀.rows.length
  { rows := d.rows.zipIdx.map fun x => x.1 ++ [(one x.2 x.1.full).val]
    ok := d.ok
    errs := d.errs ++ (d₀.rows.zipIdx.flatMap fun x => (one x.2 x.1.full).errs) ++
      d.reach.zipIdx.flatMap fun x => (one (n + place x.2) x.1).errs
    late := (d.late.zipIdx d.rows.length).map fun x => x.1 ++ [(one (n + place x.2) x.1).cell]
    lone := (d.reach.zipIdx.flatMap fun x =>
        ((one (n + place x.2) x.1).cell :: more (n + place x.2) x.1).map fun v => x.1 ++ [v]) ++
      (d₀.rows.zipIdx.flatMap fun x => (more x.2 x.1.full).map fun v => x.1.full ++ [v]) ++ d.reach.map (· ++ absent 1) }

/-- An expression outside may meet a row the subquery drops: its first column, as the value. -/
def subMore : SubKind → Den → List Cell
  | .exists, _ => []
  | .scalar, s => s.reach.map fun c => c.headD none

/-- **What stands for a subquery all of whose rows are dropped**, where `cs` are the rows it gives over nothing: no row for EXISTS is FALSE, for a
value NULL. An aggregation without keys has a row over nothing (COUNT is 0).

意味: 行がすべて落ちたサブクエリの値。`cs` は、何も読まないときにサブクエリが返す行。EXISTS は、行が無ければ FALSE。値を返すサブクエリは、行が無ければ NULL で、
キーの無い集約なら、何も読まない集約の値（COUNT なら 0）。 -/
def goneCell (k : SubKind) (cs : List Cells) : Cell :=
  match k, cs with
  | .exists, cs => some (some (.bool !cs.isEmpty))
  | .scalar, [] => some none
  | .scalar, c :: _ => c.headD none

/-- A subquery per row. It may also be started without a row outside (`n` columns that do not
exist yet), and then everything in it counts, "more than one row" included. A condition that
uses the outer row cannot be computed there and keeps no row, so this is an error of
subqueries that need no outer row for their rows. `gone`: what an expression above may meet instead if the rows of
the subquery are dropped first (`goneCell`), or nothing. -/
def apply (k : SubKind) (n : Nat) (sub : Nat → Cells → Den) (gone : Nat → Cells → List Cell) (part : Nat → Part) (place : Nat → Nat)
    (d : Den) : Den :=
  let a := append (fun i c => subVal k (sub (i + 1) c)) (fun i c => subMore k (sub (i + 1) c) ++ gone (i + 1) c) part place d
  let s := sub 0 (absent n)
  { a with errs := a.errs ++ (subVal k s).errs, lone := a.lone ++ (subMore k s).map fun v => absent n ++ [v] }

/-- An external scalar function. It is called where its arguments exist. -/
def call (args : List CellFn) (ext : Nat → Row → EDen) (part : Nat → Part) (place : Nat → Nat) (d : Den) : Den :=
  let a := append (fun i c => match fullRow? (cellsOf args c) with
      | some r => ext i r
      | none => .absent) (fun _ _ => []) part place d
  { a with errs := a.errs ++ errsOn args d.reach }

/-- The new columns of the output rows of one input row. -/
def outRows : Except Err Table → List Row
  | .ok t => t
  | .error _ => []

def extErrs : Except Err Table → List Err
  | .ok _ => []
  | .error _ => [.external]

/-- 意味: 行ごとの関数が受け取る行。行 `r` の、位置 `is` の列。 -/
def argRow (is : List Nat) (r : Row) : Row := is.map (r.getD · none)

/-- The same for a row of which some columns are not there yet: none where one of the columns the function reads is missing. A
column it does not read may be missing.

意味: まだ無い列のある行から、行ごとの関数が受け取る行。受け取る列のどれかがまだ無ければ、値なし。ほかの列は、まだ無くてもよい。 -/
def argRow? (is : List Nat) (c : Cells) : Option Row := fullRow? (is.map (c.getD · (some none)))

/-- One early row through a table function that is computed row by row: it reads the columns `is` only. -/
def rowwiseCells (is : List Nat) (ext : Nat → Row → Except Err Table) (i : Nat) (c : Cells) : List Cells :=
  match argRow? is c with
  | some r => (outRows (ext i r)).map fun o => c ++ o.full
  | none => []

def rowwiseErrs (is : List Nat) (ext : Nat → Row → Except Err Table) (i : Nat) (c : Cells) : List Err :=
  match argRow? is c with
  | some r => extErrs (ext i r)
  | none => []

/-- An external table function computed row by row, on the columns `is`. -/
def rowwise (is : List Nat) (n : Nat) (ext : Nat → Row → Except Err Table) (place : Nat → Nat) (d : Den) : Den :=
  let m := d.rows.length
  { rows := d.rows.zipIdx.flatMap fun x => (outRows (ext x.2 (argRow is x.1))).map (x.1 ++ ·)
    ok := d.ok && d.rows.zipIdx.all fun x => (extErrs (ext x.2 (argRow is x.1))).isEmpty
    errs := d.errs ++ (d.rows.zipIdx.flatMap fun x => extErrs (ext x.2 (argRow is x.1))) ++
      d.reach.zipIdx.flatMap fun x => rowwiseErrs is ext (m + place x.2) x.1
    late := (d.late.zipIdx m).flatMap fun x => rowwiseCells is ext (m + place x.2) x.1
    lone := (d.reach.zipIdx.flatMap fun x => rowwiseCells is ext (m + place x.2) x.1) ++ d.reach.map (· ++ absent n) }

/-- An external table function of the whole input. `late`: called for the early rows alone. -/
def table (ext : Nat → List Row → Except Err Table) (place : Nat → Nat) (d : Den) : Den :=
  let kept : Except Err Table := if d.ok then ext 0 d.rows else .ok []
  let early : Except Err Table := match fullRows? d.late with
    | some (r :: rs) => ext (1 + place 0) (r :: rs)
    | _ => .ok []
  { rows := outRows kept
    ok := d.ok && (extErrs kept).isEmpty
    errs := d.errs ++ extErrs kept ++ extErrs early
    late := (outRows early).map Row.full
    lone := (outRows early).map Row.full }

/-! ### Recursion -/

/-- 意味: 1 回の繰り返しが計算した行 `new` のうちの、新しい行。UNION ALL ではそのすべて。UNION DISTINCT では、重複を除き、それまでに
得た行 `seen` にある行も除いたもの。 -/
def fresh (distinct : Bool) (seen new : List Row) : List Row :=
  if distinct then new.eraseDups.filter fun r => decide (r ∉ seen) else new

/-- `R` after something with the possible errors `e`. No row of a recursion is early for the operator above it. -/
def after (e : List Err) (R : Den) : Den := ⟨R.rows, R.ok, e ++ R.errs, [], []⟩

/-- One iteration `x`, and `k` with its new rows if it succeeds. `e`: what may fail besides. -/
def turn (distinct : Bool) (seen : List Row) (e : List Err) (x : Den) (k : List Row → Den) : Den :=
  if x.ok then after (x.errs ++ e) (k (fresh distinct seen x.rows)) else ⟨[], false, x.errs ++ e, [], []⟩

/-- **The limit may already be met.** The documentation says that a query fails "after reaching 500 iterations", and not whether the
base or the last iteration, which gives no row, is counted. So the error is possible as soon as one of the readings has it. -/
def limitErrs (left : Nat) : List Err := if left ≤ 1 then [.iterations] else []

/-- **The iterations of a recursion.** The number of iterations that are left, that of this one, the rows found so far, the new rows.

意味: 再帰の繰り返し。新しい行が無ければ、それまでに得た行を返して終わる。あれば、新しい行だけを作業テーブルに置いて `step` を計算し、
そこで得た新しい行で次の回に進む。残りの回数が無くなれば、結果を返さずに失敗する。 -/
def rounds (distinct : Bool) (step : Nat → List Row → Den) : Nat → Nat → List Row → List Row → Den
  | 0, _, seen, new => if new.isEmpty then ⟨seen, true, [], [], []⟩ else ⟨[], false, [.iterations], [], []⟩
  | left + 1, i, seen, new => if new.isEmpty then ⟨seen, true, [], [], []⟩ else
      turn distinct seen (limitErrs left) (step i new) fun n => rounds distinct step left (i + 1) (seen ++ n) n

/-- 意味: 再帰する問い合わせ。基底の行から始めて、繰り返す。 -/
def recur (distinct : Bool) (base : Den) (step : Nat → List Row → Den) : Den :=
  turn distinct [] [] base fun n => rounds distinct step iterationLimit 0 n n

end Den

/-! ## The meaning of a query -/

/-- The aggregates of an operator: arguments, and the function given the number of the group. -/
def aggSpec (w : World) (aggs : List AggCall) (ch : Choice) (s : Site) (out : Cells) : Den.AggSpec :=
  aggs.zipIdx.map fun a => (exprsOf w.env out a.1.args, fun i rows =>
    a.1.fn.run w ((s.at (1 + a.2)).at i) (ch.here.order (i * aggs.length + a.2)) rows)

/-- The window function, given the number of the partition, its argument rows and the position. -/
def winRun (w : World) (f : WinFn) (ch : Choice) (s : Site) (j : Nat) (rows : List Row) (i : Nat) : EDen :=
  f.run w ((s.at 1).at j) (ch.here.order (2 * j + 1)) rows i

/-- The outcome of an external call, given its number and its arguments. -/
def extRun (w : World) (f : Callee) (consts : Row) (s : Site) (i : Nat) (rows : List Row) : Except Err Table :=
  w.ext ((s.at 1).at i) f ⟨consts, rows⟩

/-- The outcome of a table function of a whole input: it sees the rows in some order. -/
def tableRun (w : World) (f : Callee) (consts : Row) (ch : Choice) (s : Site) (i : Nat) (rows : List Row) : Except Err Table :=
  extRun w f consts s i ((ch.here.order i).run rows)

/-- **What a subquery gives over no row at all**: nothing, except where an aggregation without keys stands above. The value of such an aggregate
has a number of its own, like everything computed early. What an external function makes of it is not followed.

意味: 読む行が 1 行も無いときに、サブクエリが返す行。キーの無い集約だけが 1 行を返す。その行から外部の処理が作るものは、ここでは追わない。 -/
def Rel.hollow (w : World) : Rel → Choice → Site → Cells → List Cells
  | .agg [] aggs q, ch, s, out => [((aggSpec w aggs ch s out).early 1 (q.hollow w (ch.kid 0) (s.at 0) out)).map (·.cell)]
  | .union l r, ch, s, out => l.hollow w (ch.kid 0) (s.at 0) out ++ r.hollow w (ch.kid 1) (s.at 1) out
  | .project es q, ch, s, out => (q.hollow w (ch.kid 0) (s.at 0) out).map (cellsOf (exprsOf w.env out es))
  | .filter p q, ch, s, out => (q.hollow w (ch.kid 0) (s.under p.drops) out).filter fun c => (p.eval w.env out c).val.isTrue
  | .distinct q, ch, s, out => q.hollow w (ch.kid 0) (s.at 0) out
  | .limit _ m q, ch, s, out => m.cut (q.hollow w (ch.kid 0) (s.at 0) out)
  | _, _, _, _ => []

/-- **The table of a variable of a script** is named `@<job>:<variable>` behind the node it belongs to (`Tree.Scope.varTable`). Every other name is refused here, also
one that begins with `@`: an input that `SET @@time_zone` reads has a reading `raw.cfg@<node>/@@time_zone`, and a copy of a view can be named after the variable whose
statement reads it, `v@<node>@1/@0:k#0`. That no input, no reading and no view of a translation has such a name is checked (`Translate.readers?`).

意味: 名前 `n` が、スクリプトの変数の値を持つテーブルのものであること。最後の `/` の後ろが、`@`、数字の並び、`:` で始まり、その後に `#` が無い。

例: `mart.sales@1/@0:k`。`raw.cfg@mart.sales/@@time_zone` は、入力の読み取りの名前で、変数のものではない。 -/
def isVariable (n : String) : Bool :=
  match (n.toList.reverse.takeWhile (· != '/')).reverse with
  | '@' :: cs => !(cs.takeWhile Char.isDigit).isEmpty && match cs.dropWhile Char.isDigit with
    | ':' :: r => !r.contains '#'
    | _ => false
  | _ => false

/-- 意味: 問い合わせが、スクリプトの変数のテーブルを読むだけのものであること。 -/
def Rel.ofVariable : Rel → Bool
  | .scan n => isVariable n
  | _ => false

/-- **The value of a variable is never lost.** The SQL has no subquery where a variable is read: the table is Flowtract's way of writing the value, and an engine has the value itself.
A subquery that the SQL has keeps the NULL, also over a table that happens to have one row.

**A subquery that reads its row has no value without it** (`Rel.finds`). An engine that makes a join of it needs the columns it reads to make that join, so it fills nothing with
NULL before they are there. Without this, a subquery in the body of a function would have a value where there is no row at all: the body reads the arguments from a row of its own.

意味: サブクエリの行が先に落ちうるときに、その値の代わりに上の式が出会いうる値。落ちうるのは、上に条件や結合があるときと、サブクエリの中に行を落とす
ものがあるときである。サブクエリを外部結合に直したときの、NULL で埋めた行に当たる。スクリプトの変数を読む所は、元の SQL ではサブクエリでないので、落ちない。
サブクエリが読む外側の行の列が、まだ無いあいだも、代わりの値は無い。 -/
def subGone (w : World) (k : SubKind) (sub : Rel) (ch : Choice) (s : Site) (out : Cells) : List Cell :=
  if (s.above || sub.dropsIn) && !sub.ofVariable && sub.finds out then [Den.goneCell k (sub.hollow w ch s out)] else []

/-- **The meaning of a plan**: tables from `db`, choices from `ch`, `s` its place, `out` the
row of the query outside.

意味: 実行計画の意味。`db` のテーブル、エンジンの選択 `ch`、外側の問い合わせの行 `out` に対する計算の結果。 -/
def Rel.den (w : World) (db : Database) : Rel → Choice → Site → Cells → Den
  | .scan n, ch, _, _ => match db n with
    | some t => ⟨(ch.here.order 0).run t, true, [], [], []⟩
    | none => ⟨[], false, [.unknownTable], [], []⟩
  | .values _ rows, _, _, _ => ⟨rows, true, [], [], []⟩
  | .filter p q, ch, s, out => .filter (p.eval w.env out) ch.here.part (q.den w db (ch.kid 0) (s.under p.drops) out)
  | .project es q, ch, s, out => .project (exprsOf w.env out es) ch.here.part (q.den w db (ch.kid 0) (s.at 0) out)
  | .join k wl wr on l r, ch, s, out =>
    .join k wl wr (on.eval w.env out) (s.above || l.drops) (s.above || r.drops) ch.here.part ch.here.joined
      (l.den w db (ch.kid 0) (s.left k) out) (r.den w db (ch.kid 1) (s.right k) out)
  | .agg keys aggs q, ch, s, out => .agg (exprsOf w.env out keys) (aggSpec w aggs ch s out)
      ch.here.part ch.here.place (q.den w db (ch.kid 0) (s.at 0) out)
  | .window part order f args q, ch, s, out =>
    .window (exprsOf w.env out part) (exprsOf w.env out (order.map (·.1))) (order.map (·.2))
      (exprsOf w.env out args) (winRun w f ch s)
      (fun j => ch.here.order (2 * j)) ch.here.early ch.here.part ch.here.place (q.den w db (ch.kid 0) (s.at 0) out)
  | .unnest e outer q, ch, s, out =>
    .unnest (e.eval w.env out) outer s.above ch.here.part (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) out)
  | .union l r, ch, s, out => .union (l.den w db (ch.kid 0) (s.at 0) out) (r.den w db (ch.kid 1) (s.at 1) out)
  | .distinct q, ch, s, out => .distinct (ch.here.part 0) (q.den w db (ch.kid 0) (s.at 0) out)
  | .limit order n q, ch, s, out =>
    .limit (exprsOf w.env out (order.map (·.1))) (order.map (·.2)) n (ch.here.order 0) ch.here.part
      (q.den w db (ch.kid 0) (s.at 0) out)
  | .apply k n sub q, ch, s, out =>
    .apply k n (fun i c => sub.den w db (ch.kid (i + 1)) ((s.at 1).at i) c)
      (fun i c => subGone w k sub (ch.kid (i + 1)) ((s.at 1).at i) c) ch.here.part ch.here.place
      (q.den w db (ch.kid 0) (s.at 0) out)
  | .call f consts args q, ch, s, out =>
    .call (exprsOf w.env out args) (fun i r => oneValue (extRun w f consts s i [r])) ch.here.part ch.here.place
      (q.den w db (ch.kid 0) (s.at 0) out)
  | .rowwise f consts is n q, ch, s, out =>
    .rowwise is n (fun i r => extRun w f consts s i [r]) ch.here.place (q.den w db (ch.kid 0) (s.at 0) out)
  | .table f consts q, ch, s, out =>
    .table (tableRun w f consts ch s) ch.here.place (q.den w db (ch.kid 0) (s.at 0) out)
  | .recur d b st, ch, s, out =>
    .recur d (b.den w db (ch.kid 0) (s.at 0) out) fun i t => st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out

/-- **The meaning of a query** at the top of the node `node`: of its plan with every condition
at its place. -/
abbrev Rel.run (w : World) (db : Database) (q : Rel) (ch : Choice) (node : String := "") : Den :=
  (q.push []).den w db ch (.top node) []

/-- 意味: 1 回の実行の結果。成功してテーブルができるか、失敗するか。 -/
inductive Outcome where
  | success (t : Table)
  | failure

/-- **The permitted outcomes of a query in a world**: for some choices of the engine the rows
in any order, or a failure if some error is possible.

意味: 1 つの世界の中で、問い合わせに許される結果。エンジンのある選択に対する行を任意の順序に並べたもの、または、
エラーが起こりうるなら失敗。 -/
def Rel.Sem (w : World) (q : Rel) (db : Database) (node : String := "") : Outcome → Prop
  | .success t => ∃ ch, (q.run w db ch node).ok = true ∧ (q.run w db ch node).rows.Perm t
  | .failure => ∃ ch, (q.run w db ch node).errs ≠ []

end Flowtract.GoogleSql.Core
