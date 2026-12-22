import Flowtract.GoogleSql.Core.Expr
import Flowtract.GoogleSql.Core.Sort
import Flowtract.GoogleSql.Core.Contract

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
  aggregation or a window may be computed on it. Which part of the dropped rows it is, is a
  choice of the engine;
* `lone` — rows on which only expressions may be evaluated early: a pair a join does not
  match, a row before its join, aggregation, window or subquery.

**What is trusted of the engine** (the reading of the documentation chosen for errors): the
result is the one the query means, and a value in it is computed from its documented input.
What an engine computes early never mixes with the rows it keeps. An early aggregation below a
join sees rows of one side, each once: a join never multiplies rows for it. "More than one
row" of a scalar subquery depends on the rows the subquery keeps. `Core.Early` states this
without `late` and `lone` and proves that `errs` contains every error of it.

**A condition is applied where its columns first exist.** `FROM a, b WHERE c` and
`a JOIN b ON c` mean the same. So the conditions of a WHERE over an inner join, and those of
the join, are taken together, split at AND, and each is applied at the lowest join that has its
columns (`Rel.den` carries them down). With that both spellings have the same meaning by
construction, also for the errors (`Rel.den_on_where`).

**Choices of the engine** (`Choice`) are a tree that follows the plan: at every operator the
order in which it sees some rows (ROW_NUMBER with ties, ANY_VALUE, LIMIT) and the part of the
dropped rows that is still there. Everything is computed by the kernel for given choices; the
permitted outcomes are those of all choices.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Choices -/

/-- Some order of any list. -/
structure Shuffle (α : Type) where
  run : List α → List α
  perm : ∀ l, (run l).Perm l

/-- Some part of any list. -/
structure Part where
  run : List Cells → List Cells
  sub : ∀ l, (run l).Sublist l

@[simp] theorem Part.nil (p : Part) : p.run [] = [] := List.sublist_nil.1 (p.sub [])

instance {α : Type} : Inhabited (Shuffle α) := ⟨⟨id, fun _ => .refl _⟩⟩
instance : Inhabited Part := ⟨⟨id, fun _ => .refl _⟩⟩

/-- The choices at one operator. -/
structure Local where
  order : Nat → Shuffle Row := fun _ => default
  early : Nat → Shuffle Cells := fun _ => default
  part : Nat → Part := fun _ => default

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
ignored, except by `countStar` and `arrayAgg`.

意味: 集計関数。`anyValue` は、グループのどれかの行の、NULL でない値。`ext` は、契約を宣言した外部の集計関数。 -/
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
  | ext (f : Callee) (consts : Row)
  deriving DecidableEq

/-- Window functions over the ordered partition.

意味: ウィンドウ関数。`sumRows` は先頭の行から現在の行までの合計、`whole` は区画の全体に対する集計。 -/
inductive WinFn where
  | rowNumber
  | lag
  | lead
  /-- SUM over ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW. -/
  | sumRows
  /-- An aggregate over the whole partition. -/
  | whole (a : AggFn)
  | ext (f : Callee) (consts : Row)
  deriving DecidableEq

structure AggCall where
  fn : AggFn
  args : List Expr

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
* `apply k sub q` — サブクエリの値の列を足す。サブクエリの中では、`q` の行を `Expr.outer` で読む。
* `call f consts args q` — 契約を宣言した外部のスカラー関数の値の列を足す。
* `rowwise f consts n q` — 行ごとの外部の表関数。入力の行に、`n` 個の新しい列を足した行を返す。
* `table f consts q` — 入力全体に対する外部の表関数。 -/
inductive Rel where
  | scan (name : String)
  | values (rows : List Row)
  | filter (p : Expr) (q : Rel)
  | project (es : List Expr) (q : Rel)
  | join (k : JoinKind) (wl wr : Nat) (on : Expr) (l r : Rel)
  | agg (keys : List Expr) (aggs : List AggCall) (q : Rel)
  | window (part : List Expr) (order : List (Expr × Dir)) (f : WinFn) (args : List Expr) (q : Rel)
  | unnest (e : Expr) (outer : Bool) (q : Rel)
  | union (l r : Rel)
  | distinct (q : Rel)
  | limit (order : List (Expr × Dir)) (n : Nat) (q : Rel)
  | apply (k : SubKind) (sub : Rel) (q : Rel)
  | call (f : Callee) (consts : Row) (args : List Expr) (q : Rel)
  | rowwise (f : Callee) (consts : Row) (n : Nat) (q : Rel)
  | table (f : Callee) (consts : Row) (q : Rel)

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

/-- Conditions taken together, as AND does. -/
def condOf (env : Env) (out : Cells) (cs : List Expr) : CellFn := fun c => EDen.conn false (Expr.evalList env out c cs)

def exprsOf (env : Env) (out : Cells) (es : List Expr) : List CellFn := es.map fun e c => e.eval env out c

def absent (n : Nat) : Cells := List.replicate n none

namespace Den

/-- The rows on which the condition is TRUE. -/
def filter (p : CellFn) (part : Part) (d : Den) : Den :=
  let drop := (d.rows.filter fun r => !(p r.full).val.isTrue).map Row.full
  { rows := d.rows.filter fun r => (p r.full).val.isTrue
    ok := d.ok && d.rows.all fun r => (p r.full).ok
    errs := d.errs ++ errsOn [p] d.reach
    late := part.run (drop ++ d.late)
    lone := drop ++ d.late ++ d.lone }

def project (fs : List CellFn) (d : Den) : Den :=
  { rows := d.rows.map (rowOf fs)
    ok := d.ok && d.rows.all (rowOk fs)
    errs := d.errs ++ errsOn fs d.reach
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

/-- A join. `late`: rows of one side, each once — those without a partner, unless the join
keeps them, and those an input has early. -/
def join (k : JoinKind) (wl wr : Nat) (on : CellFn) (part : Part) (l r : Den) : Den :=
  let freeL := l.rows.filter fun a => (matched on a r.rows).isEmpty
  let freeR := r.rows.filter fun b => l.rows.all fun a => !(on (Row.full (a ++ b))).val.isTrue
  { rows := (l.rows.flatMap fun a => leftRows k.outerLeft wr a (matched on a r.rows)) ++
      (if k.outerRight then freeR.map (nulls wl ++ ·) else [])
    ok := l.ok && r.ok && (pairs l.rows r.rows).all fun x => (on (Row.full x)).ok
    errs := l.errs ++ r.errs ++ errsOn [on] (onCells wl wr l.reach r.reach)
    late := part.run (besideL wr ((if k.outerLeft then [] else freeL.map Row.full) ++ l.late) ++
      besideR wl ((if k.outerRight then [] else freeR.map Row.full) ++ r.late))
    lone := onCells wl wr l.reach r.reach }

/-- The distinct keys, each once. NULL is a key like any other. -/
def keysOf {α β : Type} [DecidableEq β] (key : α → β) (rows : List α) : List β := (rows.map key).eraseDups

def groupOf {α β : Type} [DecidableEq β] (key : α → β) (rows : List α) (k : β) : List α :=
  rows.filter fun r => decide (key r = k)

def groups {α β : Type} [DecidableEq β] (key : α → β) (rows : List α) : List (β × List α) :=
  (keysOf key rows).map fun k => (k, groupOf key rows k)

end Den

/-! ## Aggregates and window functions on argument rows -/

/-- The first column. -/
def firstCol (rows : List Row) : List Value := rows.map (·.headD none)

def nonNull (vs : List Value) : List Value := vs.filter (·.isSome)

def intOf : Value → Int
  | some (.int i) => i
  | _ => 0

def Value.isInt : Value → Bool
  | some (.int _) => true
  | _ => false

def sumInt (vs : List Value) : Int := (vs.map intOf).sum

/-- The sums of the positive and of the negative values: every sum the engine may form on the
way, in whatever order and grouping, lies between them. -/
def posSum (vs : List Value) : Int := (vs.map fun v => max (intOf v) 0).sum
def negSum (vs : List Value) : Int := (vs.map fun v => min (intOf v) 0).sum

/-- SUM of INT64: NULL without a non-NULL value. The documentation says that SUM fails on
overflow; it does not say whether an intermediate sum may overflow where the result does not.
So the error is permitted whenever some order of adding could overflow.

意味: INT64 の合計。NULL でない値が無ければ NULL。足す順序によって途中で桁あふれしうるなら、エラーが起こりうる。 -/
def sumDen (vs : List Value) : EDen :=
  let xs := nonNull vs
  if xs.any (!·.isInt) then ⟨none, false, [.typeMismatch]⟩
  else if xs.isEmpty then .pure none
  else
    ⟨some (.int (sumInt xs)), decide (InInt64 (sumInt xs)),
      if InInt64 (posSum xs) ∧ InInt64 (negSum xs) then [] else [.overflow]⟩

/-- A number of rows as an INT64. -/
def sizeDen (k : SizeKind) (n : Nat) : EDen :=
  ⟨some (.int n), decide (InInt64 n), if InInt64 n then [] else [.size k]⟩

def extreme (le : Value → Value → Bool) (vs : List Value) : Value := (sortBy le (nonNull vs)).headD none

/-- The outcome of an external call that gives one value. -/
def oneValue : Except Err Table → EDen
  | .ok [[v]] => .pure v
  | .ok _ => ⟨none, false, [.typeMismatch]⟩
  | .error e => ⟨none, false, [e]⟩

/-- 意味: 集計関数の値。引数の行の並びに対して 1 つの値を返す。 -/
def AggFn.run (w : World) (s : Site) (ord : Shuffle Row) (rows : List Row) : AggFn → EDen
  | .countStar => sizeDen .count rows.length
  | .count => sizeDen .count (nonNull (firstCol rows)).length
  | .countDistinct => sizeDen .count (nonNull (firstCol rows)).eraseDups.length
  | .sum => sumDen (firstCol rows)
  | .min => .pure (extreme (fun a b => a.le b) (firstCol rows))
  | .max => .pure (extreme (fun a b => b.le a) (firstCol rows))
  | .anyValue => .pure ((nonNull (firstCol (ord.run rows))).headD none)
  | .arrayAgg => .pure (if rows.isEmpty then none else some (.arr (firstCol (ord.run rows))))
  | .ext f consts => oneValue (w.ext s f ⟨consts, rows⟩)

/-- 意味: ウィンドウ関数の値。順に並べた区画の引数の行と、その中の位置に対して 1 つの値を返す。 -/
def WinFn.run (w : World) (s : Site) (ord : Shuffle Row) (rows : List Row) (i : Nat) : WinFn → EDen
  | .rowNumber => sizeDen .rowNumber (i + 1)
  | .lag => .pure (if i = 0 then none else ((rows[i - 1]?).map (·.headD none)).getD none)
  | .lead => .pure (((rows[i + 1]?).map (·.headD none)).getD none)
  | .sumRows => sumDen (firstCol (rows.take (i + 1)))
  | .whole a => a.run w s ord rows
  | .ext f consts => match w.ext s f ⟨consts, rows⟩ with
    | .ok t => match t[i]? with
      | some [v] => .pure v
      | _ => ⟨none, false, [.typeMismatch]⟩
    | .error e => ⟨none, false, [e]⟩

namespace Den

/-- `run`: a function of argument rows. On kept rows. -/
def onRows (args : List CellFn) (run : List Row → EDen) (g : List Row) : EDen :=
  let e := run (g.map (rowOf args))
  { e with ok := e.ok && g.all (rowOk args) }

/-- On early rows: it cannot be computed yet if an argument is missing on some row. -/
def onCellRows (args : List CellFn) (run : List Row → EDen) (g : List Cells) : EDen :=
  match fullRows? (g.map (cellsOf args)) with
  | some rows => run rows
  | none => .absent

/-- The aggregates of a query: arguments, and the function given the number of the group. -/
abbrev AggSpec := List (List CellFn × (Nat → List Row → EDen))

def AggSpec.kept (aggs : AggSpec) (i : Nat) (g : List Row) : List EDen := aggs.map fun a => onRows a.1 (a.2 i) g
def AggSpec.early (aggs : AggSpec) (i : Nat) (g : List Cells) : List EDen := aggs.map fun a => onCellRows a.1 (a.2 i) g

/-- The groups of the kept rows. Without keys there is exactly one. -/
def keptGroups (keys : List CellFn) (rows : List Row) : List (Row × List Row) :=
  if keys.isEmpty then [([], rows)] else groups (rowOf keys) rows

/-- GROUP BY. `late`: the groups of the early rows, apart from the others. -/
def agg (keys : List CellFn) (aggs : AggSpec) (d : Den) : Den :=
  let kept := (keptGroups keys d.rows).zipIdx.map fun (g, i) => (g.1, aggs.kept i g.2)
  let early := ((groups (cellsOf keys) d.late).zipIdx kept.length).map fun (g, i) => (g.1, aggs.early i g.2)
  { rows := kept.map fun x => x.1 ++ x.2.map (·.val)
    ok := d.ok && d.rows.all (rowOk keys) && kept.all fun x => x.2.all (·.ok)
    errs := d.errs ++ errsOn (keys ++ aggs.flatMap (·.1)) d.reach ++
      kept.flatMap (fun x => x.2.flatMap (·.errs)) ++ early.flatMap fun x => x.2.flatMap (·.errs)
    late := early.map fun x => x.1 ++ x.2.map (·.cell)
    lone := d.reach.map fun c => cellsOf keys c ++ absent aggs.length }

/-- A partition in the order of its keys. -/
def sorted {α : Type} (order : α → Row) (dirs : List Dir) (sh : Shuffle α) (g : List α) : List α :=
  sortBy (fun a b => keysLe dirs (order a) (order b)) (sh.run g)

/-- Every row with the value of the function `f` (number of the partition, ordered partition,
position). -/
def windowOf {α β : Type} [DecidableEq β] (part : α → β) (order : α → Row) (dirs : List Dir) (sh : Nat → Shuffle α)
    (f : Nat → List α → Nat → EDen) (n : Nat) (rows : List α) : List (α × EDen) :=
  ((groups part rows).zipIdx n).flatMap fun (g, j) =>
    let s := sorted order dirs (sh j) g.2
    s.zipIdx.map fun (r, i) => (r, f j s i)

/-- The order keys of an early row; one that does not exist yet is taken as NULL. -/
def orderCells (order : List CellFn) (c : Cells) : Row := (cellsOf order c).map (·.getD none)

def window (part order : List CellFn) (dirs : List Dir) (args : List CellFn) (run : Nat → List Row → Nat → EDen)
    (sh : Nat → Shuffle Row) (sh' : Nat → Shuffle Cells) (d : Den) : Den :=
  let kept := windowOf (rowOf part) (rowOf order) dirs sh (fun j g i => onRows args (run j · i) g) 0 d.rows
  let early := windowOf (cellsOf part) (orderCells order) dirs sh' (fun j g i => onCellRows args (run j · i) g)
    (keysOf (rowOf part) d.rows).length d.late
  { rows := kept.map fun x => x.1 ++ [x.2.val]
    ok := d.ok && d.rows.all (rowOk (part ++ order)) && kept.all (·.2.ok)
    errs := d.errs ++ errsOn (part ++ order ++ args) d.reach ++ kept.flatMap (·.2.errs) ++ early.flatMap (·.2.errs)
    late := early.map fun x => x.1 ++ [x.2.cell]
    lone := d.reach.map (· ++ absent 1) }

/-- The elements of an array with their positions; NULL has none. -/
def elems : Value → List Row
  | some (.arr xs) => xs.zipIdx.map fun (x, i) => [x, some (.int i)]
  | _ => []

def unnestRow (e : CellFn) (outer : Bool) (r : Row) : List Row :=
  leftRows outer 2 r (elems (e r.full).val)

def unnestCells (e : CellFn) (c : Cells) : List Cells := (elems (e c).val).map fun x => c ++ x.full

def unnest (e : CellFn) (outer : Bool) (d : Den) : Den :=
  { rows := d.rows.flatMap (unnestRow e outer)
    ok := d.ok && d.rows.all fun r => (e r.full).ok
    errs := d.errs ++ errsOn [e] d.reach
    late := d.late.flatMap (unnestCells e)
    lone := d.lone.flatMap (unnestCells e) ++ d.reach.map (· ++ absent 2) }

def union (l r : Den) : Den :=
  { rows := l.rows ++ r.rows, ok := l.ok && r.ok, errs := l.errs ++ r.errs,
    late := l.late ++ r.late, lone := l.lone ++ r.lone }

def distinct (d : Den) : Den := { d with rows := d.rows.eraseDups }

def limit (order : List CellFn) (dirs : List Dir) (n : Nat) (sh : Shuffle Row) (part : Part) (d : Den) : Den :=
  let s := sorted (rowOf order) dirs sh d.rows
  let drop := (s.drop n).map Row.full
  { rows := s.take n
    ok := d.ok && d.rows.all (rowOk order)
    errs := d.errs ++ errsOn order d.reach
    late := part.run (drop ++ d.late)
    lone := drop ++ d.late ++ d.lone }

/-- The value of a subquery. It depends on the rows the subquery keeps, and so does "more than
one row". -/
def subVal : SubKind → Den → EDen
  | .exists, s => ⟨some (.bool !s.rows.isEmpty), s.ok, s.errs⟩
  | .scalar, s =>
    match s.rows with
    | [] => ⟨none, s.ok, s.errs⟩
    | [r] => ⟨r.headD none, s.ok, s.errs⟩
    | _ => ⟨none, false, s.errs ++ [.manyRows]⟩

/-- Appends columns that are computed per row, given the number of the row: the value and the
cells an expression above may meet instead. -/
def append (one : Nat → Cells → EDen) (more : Nat → Cells → List Cells) (d : Den) : Den :=
  let n := d.rows.length
  { rows := d.rows.zipIdx.map fun (r, i) => r ++ [(one i r.full).val]
    ok := d.ok && d.rows.zipIdx.all fun (r, i) => (one i r.full).ok
    errs := d.errs ++ d.reach.zipIdx.flatMap fun (c, i) => (one i c).errs
    late := (d.late.zipIdx n).map fun (c, i) => c ++ [(one i c).cell]
    lone := (d.lone.zipIdx (n + d.late.length)).map (fun (c, i) => c ++ [(one i c).cell]) ++
      d.reach.map (· ++ absent 1) ++ d.reach.zipIdx.flatMap fun (c, i) => (more i c).map (c ++ ·) }

/-- An expression outside may meet a row the subquery drops: its first column, as the value. -/
def subMore : SubKind → Den → List Cells
  | .exists, _ => []
  | .scalar, s => s.reach.map fun c => [c.headD none]

def apply (k : SubKind) (sub : Nat → Cells → Den) (d : Den) : Den :=
  append (fun i c => subVal k (sub i c)) (fun i c => subMore k (sub i c)) d

/-- An external scalar function. It is called where its arguments exist. -/
def call (args : List CellFn) (ext : Nat → Row → EDen) (d : Den) : Den :=
  { append (fun i c => match fullRow? (cellsOf args c) with
      | some r => ext i r
      | none => .absent) (fun _ _ => []) d with
    errs := d.errs ++ errsOn args d.reach ++ d.reach.zipIdx.flatMap fun (c, i) =>
      match fullRow? (cellsOf args c) with
      | some r => (ext i r).errs
      | none => [] }

/-- The new columns of the output rows of one input row. -/
def outRows : Except Err Table → List Row
  | .ok t => t
  | .error _ => []

def extErrs : Except Err Table → List Err
  | .ok _ => []
  | .error e => [e]

/-- An external table function computed row by row. It reads the whole row. -/
def rowwise (n : Nat) (ext : Nat → Row → Except Err Table) (d : Den) : Den :=
  let onCells := fun (x : Cells × Nat) => match fullRow? x.1 with
    | some r => (outRows (ext x.2 r)).map fun o => x.1 ++ o.full
    | none => []
  { rows := d.rows.zipIdx.flatMap fun (r, i) => (outRows (ext i r)).map (r ++ ·)
    ok := d.ok && d.rows.zipIdx.all fun (r, i) => (extErrs (ext i r)).isEmpty
    errs := d.errs ++ d.reach.zipIdx.flatMap fun (c, i) => match fullRow? c with
      | some r => extErrs (ext i r)
      | none => []
    late := (d.late.zipIdx d.rows.length).flatMap onCells
    lone := (d.lone.zipIdx (d.rows.length + d.late.length)).flatMap onCells ++ d.reach.map (· ++ absent n) }

/-- An external table function of the whole input. `late`: called for the early rows alone. -/
def table (ext : Nat → List Row → Except Err Table) (d : Den) : Den :=
  let early : Except Err Table := match fullRows? d.late with
    | some (r :: rs) => ext 1 (r :: rs)
    | _ => .ok []
  { rows := outRows (ext 0 d.rows)
    ok := d.ok && (extErrs (ext 0 d.rows)).isEmpty
    errs := d.errs ++ extErrs (ext 0 d.rows) ++ extErrs early
    late := (outRows early).map Row.full
    lone := [] }

/-- The pending conditions of a WHERE above an operator that is no inner join. -/
def pending (env : Env) (out : Cells) (cs : List Expr) (part : Part) (d : Den) : Den :=
  match cs with
  | [] => d
  | cs => d.filter (condOf env out cs) part

end Den

/-! ## The meaning of a query -/

/-- **The meaning of a query**, given the conditions `cs` of the WHERE above it that are not
applied yet: tables from `db`, choices from `ch`, `out` the row of the query outside.

意味: 問い合わせの意味。`cs` は、上の WHERE から運ばれてきた、まだ適用していない条件。内部結合では、それと結合の
条件を合わせて、列がそろう最も下の結合で適用する。 -/
def Rel.den (w : World) (db : Database) : Rel → List Expr → Choice → Site → Cells → Den
  | .scan n, cs, ch, _, out => .pending w.env out cs (ch.here.part 1)
    (match db n with
      | some t => ⟨t, true, [], [], []⟩
      | none => ⟨[], false, [.unknownTable], [], []⟩)
  | .values rows, cs, ch, _, out => .pending w.env out cs (ch.here.part 1) ⟨rows, true, [], [], []⟩
  | .filter p q, cs, ch, s, out => q.den w db (p.conjs ++ cs) (ch.kid 0) (s.at 0) out
  | .join .inner wl wr on l r, cs, ch, s, out =>
    let all := on.conjs ++ cs
    .join .inner wl wr (condOf w.env out (onBoth wl all)) (ch.here.part 0)
      (l.den w db (onLeft wl all) (ch.kid 0) (s.at 0) out) (r.den w db (onRight wl all) (ch.kid 1) (s.at 1) out)
  | .join k wl wr on l r, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.join k wl wr (condOf w.env out on.conjs) (ch.here.part 0)
      (l.den w db [] (ch.kid 0) (s.at 0) out) (r.den w db [] (ch.kid 1) (s.at 1) out))
  | .project es q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.project (exprsOf w.env out es) (q.den w db [] (ch.kid 0) (s.at 0) out))
  | .agg keys aggs q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.agg (exprsOf w.env out keys)
      (aggs.zipIdx.map fun (a, j) => (exprsOf w.env out a.args, fun i rows =>
        a.fn.run w ((s.at (1 + j)).at i) (ch.here.order (i * aggs.length + j)) rows))
      (q.den w db [] (ch.kid 0) (s.at 0) out))
  | .window part order f args q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.window (exprsOf w.env out part) (exprsOf w.env out (order.map (·.1))) (order.map (·.2))
      (exprsOf w.env out args) (fun j rows i => f.run w ((s.at 1).at j) (ch.here.order (2 * j + 1)) rows i)
      (fun j => ch.here.order (2 * j)) ch.here.early (q.den w db [] (ch.kid 0) (s.at 0) out))
  | .unnest e outer q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.unnest (e.eval w.env out) outer (q.den w db [] (ch.kid 0) (s.at 0) out))
  | .union l r, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.union (l.den w db [] (ch.kid 0) (s.at 0) out) (r.den w db [] (ch.kid 1) (s.at 1) out))
  | .distinct q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.distinct (q.den w db [] (ch.kid 0) (s.at 0) out))
  | .limit order n q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.limit (exprsOf w.env out (order.map (·.1))) (order.map (·.2)) n (ch.here.order 0) (ch.here.part 0)
      (q.den w db [] (ch.kid 0) (s.at 0) out))
  | .apply k sub q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.apply k (fun i c => sub.den w db [] (ch.kid (i + 1)) ((s.at 1).at i) c) (q.den w db [] (ch.kid 0) (s.at 0) out))
  | .call f consts args q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.call (exprsOf w.env out args) (fun i r => oneValue (w.ext ((s.at 1).at i) f ⟨consts, [r]⟩))
      (q.den w db [] (ch.kid 0) (s.at 0) out))
  | .rowwise f consts n q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.rowwise n (fun i r => w.ext ((s.at 1).at i) f ⟨consts, [r]⟩) (q.den w db [] (ch.kid 0) (s.at 0) out))
  | .table f consts q, cs, ch, s, out => .pending w.env out cs (ch.here.part 1)
    (.table (fun i rows => w.ext ((s.at 1).at i) f ⟨consts, rows⟩) (q.den w db [] (ch.kid 0) (s.at 0) out))

/-- The meaning of a query at the top of the node `node`. -/
abbrev Rel.run (w : World) (db : Database) (q : Rel) (ch : Choice) (node : String := "") : Den :=
  q.den w db [] ch ⟨node, []⟩ []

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

/-- **ON and WHERE mean the same** for an inner join, and so do their errors: a condition under
AND may stand in either place.

**内部結合の条件は、ON に書いても、直積の上の WHERE に書いても、結果の行も、起こりうるエラーも同じである。** -/
theorem Rel.den_on_where (w : World) (db : Database) (p : Expr) (wl wr : Nat) (l r : Rel) (cs : List Expr)
    (here : Local) (kids : Nat → Choice) (node : String) (s : List Nat) (out : Cells) :
    (Rel.filter p (.join .inner wl wr (.lit .bool (Value.bool true)) l r)).den w db cs
        (.node {} fun _ => .node here kids) ⟨node, s⟩ out =
      (Rel.join .inner wl wr p l r).den w db cs (.node here kids) ⟨node, 0 :: s⟩ out := by
  simp only [Rel.den, Choice.kid, Site.at, Expr.conjs, Value.bool, List.nil_append]

end Flowtract.GoogleSql.Core
