import Flowtract.GoogleSql.Core.Laws

/-!
# Flowtract.GoogleSql.Core.Early — a reference for errors, and that the core permits all of it

`Core.Laws` says that success is possible where no error is permitted. It does not say that
enough errors are permitted: a meaning without any error would satisfy it. This file states
the other half against a reference that does not mention `Den.errs`, `Den.late` or `Den.lone`.

**The reference** says what an engine may compute besides the documented result, for a plan
with its conditions in place (`Rel.push`):

* `Rel.Early` — a table that exists apart from the result: rows a condition has not dropped
  yet (WHERE, ON, HAVING, QUALIFY, LIMIT), any part of them, and what further operators compute
  from it. Of a join: rows of **one** side, each once, and if the join keeps that side, a row without a
  partner is filled with NULL; or, because joins may be made in another order, the rows this join gives when it is made before one
  below it (`Early.reordered`, `Early.reorderedLeft`);
* `Rel.Meets` — a row on which an expression above may be evaluated. It is stated **for every operator alike** (`Rel.combine`,
  `Rel.passes`): any row or combination of rows the inputs can deliver, whether or not a condition of the operator holds of
  it, because an engine may join in another order and apply a condition later. Besides these: a row of the result, a row of an early table, the
  elements of an array beside any such row, and a row of a scalar subquery beside its outer row. A column that is not there yet is `none`;
* **a row filled with NULL although it has a partner** (`filledLeft`, `filledRight`, `emptied`, `gone`): only where something can drop the partner
  before the join is made. That is a condition or an inner join anywhere above in the statement, views included (`Site.above`, `Rel.Within.above`),
  or one inside the other side (`Rel.drops`). An engine that applies such a condition early has the row without its partner; with nothing of that kind
  no plan has a reason to. The rule is one for everything an engine may turn into an outer join: LEFT, RIGHT and FULL JOIN, LEFT JOIN UNNEST, and a
  subquery for a value or EXISTS, whose value is then the one over no row (`Rel.hollow`), once the columns it reads of its outer row are there (`Rel.finds`). The read of a variable of a script is a value and no subquery of the SQL;
* `Rel.Fault` — **something the engine computes meets an error**: any expression of an operator on any combination of rows its inputs can
  deliver, an aggregate, window function or external call on kept rows or on an early table, more
  than one row of a scalar subquery, or anything of this inside a subquery; the subquery is
  evaluated for any row it meets, and once without an outer row (`manyRowsAlone`, `subAlone`).

**The theorems.** `Rel.passes_reach` and `Rel.combine_errs` say it of the model alone and of every operator: the rows it counts as possible
contain all such combinations, and an error of an expression on one of them is an error of the operator. `Rel.fault_permitted`: for every fault
of the reference, the core permits a failure.
`Holds.no_fault`: so where a statement is proved of a query there is none; `Closure.Holds.no_fault`:
nor at any node of a pipeline.

**What remains a trust statement**: that BigQuery computes nothing beyond the reference that
can fail. Known to lie outside it, on purpose:

* **an aggregation over pairs that the join's own condition drops** (its ON, and a WHERE over columns of both sides, which `Rel.push` puts there). An
  engine that aggregates pairs before a part of the condition is applied has to group them by every column that part reads and to drop groups
  afterwards. Neither the page on query plans nor the source of GoogleSQL names such a plan. What they name is
  the order of joins ("optimize the order in which to perform joins", page on primary and foreign keys), and that is counted
  (`Early.reordered`): rows of two tables that a third one drops;
* an aggregate or window function over rows of its group or partition that the call itself leaves out: rows outside the frame of the window, and the rows that a DISTINCT or a HAVING MAX or MIN inside the call drops, taken together with others. No page and
  no source names a plan that computes the function over them. An external table function over rows that something below it drops is of the same kind;
* an aggregation of early rows together with kept rows. An engine that aggregates before a join or a condition groups by every column these still read,
  so each of its groups is kept or dropped as a whole. A group of early rows is counted alone. An aggregation of a part of the rows of a group (a partial
  sum, joined to the rest later) needs nothing more for SUM and AVG: their error is permitted wherever some order of adding can overflow
  (`posSum`, `negSum`), which holds of the whole group if a part of it overflows. For the other aggregates nothing is claimed about it;
* a join on the **right** side of a LEFT JOIN, or on either side of a FULL JOIN, made after the outer join: that gives another result (the
  outer join is not associative there), so no engine may do it;
* an aggregation, window or call over a table in which a row of a kept side of an outer join is filled with NULL although the join delivers a
  partner for it: a total formed after the partner was dropped on the other side and before the row itself was. The same ground as for the mixture of
  kept and early rows. Expressions alone are counted on such a row;
* an expression the engine derives itself from an equality: with `a.k = b.k` it might compute
  `DIV(1, b.k)` for `DIV(1, a.k)`, in a condition or in the SELECT list, on rows of `b` without
  a partner. No page and nothing in the source says that it derives more than the equality of the columns. In nine shapes of query, with small and larger
  tables on either side, no such failure was seen (a finite observation; that it cannot happen is not shown), while the
  condition as written is evaluated before the join;
* **the value of a subquery that is computed with the other column of such an equality**: above `a JOIN b ON a.k = b.k`, where `b` has no row, an engine that takes `a.k`
  for `b.k` in `DIV(1, (SELECT COUNT(*) FROM s WHERE s.k = b.k))` could compute the subquery before it joins `b`, and divide by 0. The model waits until the columns the subquery
  reads are there as they are written (`Rel.finds`). BigQuery did not fail, in one run each with `a` of 2 and of 200,000 rows, `b` empty and with one other row (a finite observation);
* a subquery for EXISTS whose select list reads a column of the outer row that nothing else in it reads: `Rel.finds` waits for this column too, although EXISTS does not depend
  on its select list and an engine could leave it out. BigQuery did not fail there (a finite observation);
* a join or a subquery the engine moves below an inner join by such an equality. In `a JOIN d ON a.k = d.k LEFT JOIN b ON b.k = d.k` it might join `b` to
  `a` by `b.k = a.k` first, and meet a row of `a` that `d` drops, filled with NULL. **So two queries with the same result are treated differently**: written with
  `b.k = a.k`, that row is counted (`Early.reorderedLeft`), and `DIV(1, IFNULL(b.v, 0))` can fail; written with `b.k = d.k`, it is not. The same holds of a subquery
  with `b.k = a.k` or `b.k = d.k` (`Rel.finds`), and with USING the column the analyzer takes for the shared one decides. The ground is that of the
  derived expression. To count it would ask of a LEFT JOIN over an inner join that its expressions are safe on rows without a partner, also where every row
  of the result has one. No failure was seen in either form, with constants and with tables of 3 and 200,000 rows, once each (finite as well);
* an early aggregation over a join by an equality that is derived, not written: from `a.k = b.k AND a.k = c.k` an engine might join `b` and `c` by
  `b.k = c.k` first. As for the expression, no page and nothing in the source says so;
* an expression over no row at all, such as `DIV(1, 0)` in a query over an empty table. The documents say of an expression that it is evaluated for
  a row; none says that one is evaluated without. No failure was seen in three shapes (finite as well);
* more than one row of a scalar subquery over an outer table without any row, if the subquery
  uses the outer row only in its SELECT list (`(SELECT a.x + b.y FROM b) FROM a`). The error belongs to the evaluation of the subquery for an outer
  row. A subquery with a condition on the outer row was seen not to fail there;
* two rows of a scalar subquery with an equal key that no outer row asks for, while the outer
  table has rows: the same ground. No failure was seen, on small tables and with 200,000 rows (finite as well);
* a provisional value of EXISTS or IN. Counted are the value the subquery gives for the outer row (`value`), the one over no row (`gone`) and, of IN, which is an
  aggregation of comparisons, the one over early rows of its subquery. Not counted is a TRUE of EXISTS because of a row that a condition of
  the subquery drops, as in `EXISTS(SELECT 1 FROM b WHERE b.k = a.k)` over a row of `b` with another key, nor a TRUE of IN without an equal value. An engine that has not applied the
  whole condition does not know the value yet, and no page says that it computes with a provisional one. So a goal does not ask that `DIV(1, IF(EXISTS(…), 0, 1))` is
  safe for a TRUE that no outer row gets. No failure was seen in such queries, on the same tables (finite as well);
* a condition inside a recursion on the rows a query above it reads: "GoogleSQL only materializes the results of recursive CTEs", so the
  recursion is computed as it stands (`Rel.passes`).

**Counted although no ground for it is known**: a LEFT JOIN evaluates the expressions above it on the pairs its ON drops. An inner join may, because a part of the
condition can be applied after the SELECT list; a LEFT JOIN decides by the condition whether the row is filled with NULL, and would need the pair afterwards.
No document says that it does not, so it stays (the safe side): a goal over a LEFT JOIN asks for expressions that are safe on every pair.
-/

namespace Flowtract.GoogleSql.Core

/-! ## The reference -/

section Reference
variable (w : World) (db : Database)

/-- The rows of the documented result. -/
abbrev Rel.kept (q : Rel) (ch : Choice) (s : Site) (out : Cells) : List Row := (q.den w db ch s out).rows

/-- The value of the subquery `sub` for the outer row `c`, the `i`-th evaluation. -/
abbrev subAt (k : SubKind) (sub : Rel) (ch : Choice) (s : Site) (i : Nat) (c : Cells) : EDen :=
  Den.subVal k (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c)

/-- The value of an external scalar function on a row, if its arguments exist. -/
abbrev callAt (f : Callee) (consts : Row) (args : List CellFn) (s : Site) (i : Nat) (c : Cells) : EDen :=
  match fullRow? (cellsOf args c) with
  | some r => oneValue (extRun w f consts s i [r])
  | none => .absent

/-- The expressions an operator evaluates on the rows of its one input. (The condition of a join
is stated apart.)

意味: 入力が 1 つの演算が、入力の行の上で評価する式。 -/
def Rel.reads : Rel → List Expr
  | .filter p _ => [p]
  | .project es _ => es
  | .agg keys aggs _ => keys ++ aggs.flatMap (·.args)
  | .window part order _ args _ => part ++ order.map (·.1) ++ args
  | .unnest e _ _ => [e]
  | .limit order _ _ => order.map (·.1)
  | .call _ _ args _ => args
  | _ => []

/-- The inputs of an operator with their places.

意味: 演算の入力と、実行計画の中の場所。 -/
def Rel.inputs (s : Site) : Rel → List (Rel × Nat × Site)
  | .scan _ | .values .. => []
  | .filter p q => [(q, 0, s.under p.drops)]
  | .unnest _ outer q => [(q, 0, (s.at 0).under (!outer))]
  | .project _ q | .agg _ _ q | .window _ _ _ _ q | .distinct q | .limit _ _ q | .apply _ _ _ q
  | .call _ _ _ q | .rowwise _ _ _ _ q | .table _ _ q => [(q, 0, s.at 0)]
  | .join k _ _ _ l r => [(l, 0, s.left k), (r, 1, s.right k)]
  | .union l r => [(l, 0, s.at 0), (r, 1, s.at 1)]
  -- the iterations are no inputs: which there are depends on the rows found
  | .recur _ b _ => [(b, 0, s.at 0)]

/-- **The operator can drop rows of its input `i`** before anything above reads them: a condition other than TRUE, an inner join, an outer join of the side
it does not keep, a join with the elements of an array (UNNEST) that is no LEFT JOIN: it drops the rows whose array is empty. The condition of an outer join drops no row of the side it keeps. LIMIT and DISTINCT are no conditions: no engine can apply them to a
part of the row.

意味: 演算が、入力 `i` の行を落としうること。TRUE でない条件、内部結合、外部結合の残さない側、LEFT JOIN でない UNNEST（配列が空の行を落とす）が、これに当たる。 -/
def Rel.restricts : Rel → Nat → Bool
  | .filter p _, _ => p.drops
  | .join k _ _ _ _ _, i => if i = 0 then !k.outerLeft else !k.outerRight
  | .unnest _ outer _, _ => !outer
  | _, _ => false

/-- **`q'` at `s'` stands in `q` at `s`**, as an input of an input, or inside a subquery; `b`: some operator on the way can drop its rows.

意味: 実行計画 `q` の場所 `s'` に `q'` があること。`b` は、`q` からそこまでの途中に、その行を落としうる演算があること。 -/
inductive Rel.Within : Rel → Site → Rel → Site → Bool → Prop
  | here {q s} : Within q s q s false
  | input {q s x q' s' b} : x ∈ q.inputs s → Within x.1 x.2.2 q' s' b → Within q s q' s' (q.restricts x.2.1 || b)
  | sub {k m sub q s q' s' b} (i : Nat) : Within sub ((s.at 1).at i) q' s' b → Within (.apply k m sub q) s q' s' b
  | step {d b st s q' s' c} (i : Nat) : Within st ((s.at 1).at i) q' s' c → Within (.recur d b st) s q' s' c

/-- **A place knows whether something above it can drop rows**: exactly where a condition, an inner join or the side an outer join does not keep stands
anywhere on the way to it. The views of a statement are part of its plan, so a condition in a statement that reads the view counts too.

**実行計画のどの場所でも、「上で行が落ちうる」とされるのは、そこまでの途中のどこかに、行を落としうる条件か結合があるとき、そのときに限る。** -/
theorem Rel.Within.above {q q' : Rel} {s s' : Site} {b : Bool} (h : Rel.Within q s q' s' b) : s'.above = (b || s.above) := by
  induction h with
  | here => rfl
  | @input q s x q' s' b hx _ ih =>
    rw [ih]
    cases q <;> simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false] at hx
    case join => rcases hx with rfl | rfl <;> simp [Rel.restricts, Site.left, Site.right, Site.under, Site.at, Bool.or_assoc, Bool.or_left_comm]
    case union => rcases hx with rfl | rfl <;> simp [Rel.restricts, Site.at]
    case filter => subst hx; simp [Rel.restricts, Site.under, Bool.or_left_comm, Bool.or_assoc]
    case unnest => subst hx; simp [Rel.restricts, Site.under, Site.at, Bool.or_left_comm, Bool.or_assoc]
    all_goals subst hx; simp [Rel.restricts, Site.at]
  | sub i _ ih => rw [ih]; rfl
  | step i _ ih => rw [ih]; rfl

/-- The expressions of an operator, in the order `Cause.expr` counts them. The arguments of all
aggregates follow the keys.

意味: 演算の式。結合では、その条件。 -/
def Rel.exprs : Rel → List Expr
  | .filter p _ => [p]
  | .project es _ => es
  | .join _ _ _ on _ _ => [on]
  | .agg keys aggs _ => keys ++ aggs.flatMap (·.args)
  | .window part order _ args _ => part ++ order.map (·.1) ++ args
  | .unnest e _ _ => [e]
  | .limit order _ _ => order.map (·.1)
  | .call _ _ args _ => args
  | .scan _ | .values .. | .union .. | .distinct _ | .apply .. | .rowwise .. | .table .. | .recur .. => []

/-- **The rows the expressions of an operator may be evaluated on**, made of at most one row of each input; `xs i` is the row of input `i`, `none`
while there is none. It says how the columns lie, and asks for no condition. An operator without a clause here does not compile.

意味: 演算の式が評価されうる行。入力 `i` の行 `xs i` を並べたもので、行がまだ無い入力の列は、まだ無い。条件が成り立つかどうかは問わない。 -/
def Rel.combine (xs : Nat → Option Cells) : Rel → List Cells
  | .scan _ | .values .. => []
  | .join _ wl wr _ _ _ => match xs 0, xs 1 with
    | some a, some b => [a ++ b]
    | some a, none => [a ++ absent wr]
    | none, some b => [absent wl ++ b]
    | none, none => []
  | .union _ _ => (xs 0).toList ++ (xs 1).toList
  | .filter _ _ | .project _ _ | .agg _ _ _ | .window _ _ _ _ _ | .unnest _ _ _ | .distinct _ | .limit _ _ _ | .apply _ _ _ _
  | .call _ _ _ _ | .rowwise _ _ _ _ _ | .table _ _ _ | .recur _ _ _ => (xs 0).toList

/-- **The rows an operator hands to the expressions above it** for such a combination, before its own results are there. The rows an outer join
fills with NULL, and the elements of an array, are stated apart (`Rel.Meets`). A table function of a whole input and a recursion have columns of
their own only: the results of a recursion are materialized before they are read (query syntax, "WITH clause": "GoogleSQL only materializes the results
of recursive CTEs, but doesn't materialize the results of non-recursive CTEs").

意味: 演算が、その入力の行の組に対して、上の式に渡しうる行。演算自身の計算の結果の列は、まだ無い。外部結合が NULL で埋めた行と、配列の要素の行は、
ここには含まれず、別に述べる。 -/
def Rel.passes (env : Env) (out : Cells) (xs : Nat → Option Cells) (q : Rel) : List Cells := match q with
  | .project es _ => (q.combine xs).map (cellsOf (exprsOf env out es))
  | .agg keys aggs _ => (q.combine xs).map (cellsOf (exprsOf env out keys) · ++ absent aggs.length)
  | .window _ _ _ _ _ | .apply _ _ _ _ | .call _ _ _ _ => (q.combine xs).map (· ++ absent 1)
  | .unnest _ _ _ => (q.combine xs).map (· ++ absent 2)
  | .rowwise _ _ _ n _ => (q.combine xs).map (· ++ absent n)
  | .table _ _ _ | .recur _ _ _ => []
  | .scan _ | .values .. | .filter _ _ | .join .. | .union _ _ | .distinct _ | .limit _ _ _ => q.combine xs

/-- Every one of the rows `cs` is known not to satisfy the condition: it has a value there, and that is not TRUE. `c` is a row of one side of a join
filled with NULL, `cs` its pairs with the other side: the condition has a value or an error on `c`, so the columns it reads of that row are there.
Before they are there an engine cannot make the join, so it cannot fill the row with NULL either; that is asked also where there is no pair.

意味: 行の並び `cs` のどれについても、条件に値があり、それが TRUE でないこと。`c` は、結合の片側の行に NULL を補ったもので、条件はその上で値かエラーを
持つ。つまり、条件が読むその行の列は、そろっている。 -/
def NonePasses (on : CellFn) (c : Cells) (cs : List Cells) : Prop :=
  ((on c).ok = true ∨ (on c).errs ≠ []) ∧ ∀ c ∈ cs, (on c).ok = true ∧ (on c).val ≠ some (.bool true)

open Classical in
/-- The `n` columns of the other side beside an early row of one side of a join; `c` is that row filled with NULL, `cs` are its pairs with the rows of the other side. They are NULL if
the join keeps the row and no pair is one the join makes, and are not there yet otherwise.

意味: 結合の片側の早い行に並べる、もう一方の側の `n` 列。`c` は、その行に NULL を補ったもの。結合がその行を残し、行の組 `cs` のどれも条件を満たさないなら NULL、そうでなければ、
まだ無い。 -/
noncomputable def beside (keeps : Bool) (n : Nat) (on : CellFn) (c : Cells) (cs : List Cells) : Cells :=
  if keeps = true ∧ NonePasses on c cs then List.replicate n (some none) else List.replicate n none

/-- The row `a` beside those of the rows `bs` with which the condition is TRUE.

意味: 行 `a` に、行の並び `bs` のうち条件が TRUE になる相手を並べた行。 -/
def besideEach (on : CellFn) (a : Cells) (bs : List Cells) : List Cells := (bs.filter fun b => (on (a ++ b)).val.isTrue).map (a ++ ·)

open Classical in
/-- The row `a` filled with NULL, if none of its pairs `cs` satisfies the condition; otherwise nothing.

意味: 行の組 `cs` のどれも条件を満たさないとき、行 `a` に NULL を `n` 個補った行。そうでなければ、何も無い。 -/
noncomputable def alone (n : Nat) (on : CellFn) (a : Cells) (cs : List Cells) : List Cells :=
  if NonePasses on (a ++ List.replicate n (some none)) cs then [a ++ List.replicate n (some none)] else []

/-- The rows UNNEST makes of a row `c`: each element with its number; without one, the row filled with NULL if the row is kept (LEFT JOIN UNNEST).
There are none while the array has no value.

意味: 行 `c` に、配列の要素とその番号を並べた行。要素が無ければ、行を残す結合なら、NULL で埋めた 1 行。配列の値がまだ無ければ、行は無い。 -/
def elements (e : CellFn) (keeps : Bool) (c : Cells) : List Cells :=
  if (e c).ok then
    match (e c).val with
    | some (.arr (x :: xs)) => (x :: xs).zipIdx.map fun y => c ++ [some y.1, some (some (.int y.2))]
    | _ => if keeps then [c ++ [some none, some none]] else []
  else []

/-- **Tables computed apart from the result.** An evaluation that is not part of the documented
result has a number of its own, after those of the kept rows or groups.

意味: 問い合わせの結果とは別に、エンジンが途中で計算しているかもしれないテーブル。あとで条件が落とす行の一部と、
それをもとに上の演算が計算したもの。 -/
inductive Rel.Early : Rel → Choice → Site → Cells → List Cells → Prop
  | none {q ch s out} : Early q ch s out []
  /-- Rows a condition has not dropped yet. -/
  | filter {p q ch s out t t'} : Early q (ch.kid 0) (s.under p.drops) out t →
      t'.Sublist (((q.kept w db (ch.kid 0) (s.under p.drops) out).filter fun r => !(p.eval w.env out r.full).val.isTrue).map Row.full ++ t) →
      Early (.filter p q) ch s out t'
  | project {es q ch s out t} : Early q (ch.kid 0) (s.at 0) out t →
      Early (.project es q) ch s out (t.map (cellsOf (exprsOf w.env out es)))
  /-- Rows of the left side that a condition or a join below drops, or this one does. If the join keeps the rows of that side, one without a
  partner has NULL in the columns of the other side; otherwise they are not there yet. -/
  | left {k wl wr on l r ch s out t} {t' : List Cells} : Early l (ch.kid 0) (s.left k) out t →
      t'.Sublist ((if k.outerLeft then [] else ((l.kept w db (ch.kid 0) (s.left k) out).filter fun a =>
        (Den.matched (on.eval w.env out) a (r.kept w db (ch.kid 1) (s.right k) out)).isEmpty).map Row.full) ++ t) →
      Early (.join k wl wr on l r) ch s out
        (t'.map fun c => c ++ beside k.outerLeft wr (on.eval w.env out) (c ++ List.replicate wr (some none)) ((r.kept w db (ch.kid 1) (s.right k) out).map (c ++ ·.full)))
  | right {k wl wr on l r ch s out t} {t' : List Cells} : Early r (ch.kid 1) (s.right k) out t →
      t'.Sublist ((if k.outerRight then [] else ((r.kept w db (ch.kid 1) (s.right k) out).filter fun b =>
        (l.kept w db (ch.kid 0) (s.left k) out).all fun a => !(on.eval w.env out (Row.full (a ++ b))).val.isTrue).map
          Row.full) ++ t) →
      Early (.join k wl wr on l r) ch s out
        (t'.map fun c => beside k.outerRight wl (on.eval w.env out) (List.replicate wl (some none) ++ c) ((l.kept w db (ch.kid 0) (s.left k) out).map (·.full ++ c)) ++ c)
  /-- An inner join made before another inner or cross join of the plan (`a JOIN b JOIN c` as `a JOIN (b JOIN c)`): any of the pairs its condition accepts
  of which at least one row is early, because the other join drops it. -/
  | reordered {wl wr on l r ch s out tl tr} {t' : List Cells} : Early l (ch.kid 0) (s.left .inner) out tl → Early r (ch.kid 1) (s.right .inner) out tr →
      t'.Sublist (((l.kept w db (ch.kid 0) (s.left .inner) out).map Row.full).flatMap (fun a => besideEach (on.eval w.env out) a tr) ++
        tl.flatMap fun a => besideEach (on.eval w.env out) a ((r.kept w db (ch.kid 1) (s.right .inner) out).map Row.full ++ tr)) →
      Early (.join .inner wl wr on l r) ch s out t'
  /-- A LEFT JOIN made before a join on its left side (`(a JOIN b) LEFT JOIN c` as `a JOIN (b LEFT JOIN c)`): the early rows of the left side with the rows of
  the right side the condition accepts, and those without a partner filled with NULL. -/
  | reorderedLeft {wl wr on l r ch s out t} {t' : List Cells} : Early l (ch.kid 0) (s.left .left) out t →
      t'.Sublist (t.flatMap fun a => besideEach (on.eval w.env out) a ((r.kept w db (ch.kid 1) (s.right .left) out).map Row.full) ++
        alone wr (on.eval w.env out) a ((r.kept w db (ch.kid 1) (s.right .left) out).map (a ++ ·.full))) →
      Early (.join .left wl wr on l r) ch s out t'
  /-- An aggregation of an early table. -/
  | agg {keys aggs q ch s out t} (n : Nat → Nat) : Early q (ch.kid 0) (s.at 0) out t →
      (∀ j, (Den.keptGroups (exprsOf w.env out keys) (q.kept w db (ch.kid 0) (s.at 0) out)).length ≤ n j) →
      Early (.agg keys aggs q) ch s out ((Den.groups (cellsOf (exprsOf w.env out keys)) t).zipIdx.map fun x =>
        x.1.1 ++ ((aggSpec w aggs ch s out).early (n x.2) x.1.2).map (·.cell))
  | window {part order f args q ch s out t} (n : Nat → Nat) (sh : Nat → Shuffle Cells) :
      Early q (ch.kid 0) (s.at 0) out t →
      (∀ j, (Den.keysOf (rowOf (exprsOf w.env out part)) (q.kept w db (ch.kid 0) (s.at 0) out)).length ≤ n j) →
      Early (.window part order f args q) ch s out ((Den.windowOf (cellsOf (exprsOf w.env out part))
        (Den.orderCells (exprsOf w.env out (order.map (·.1)))) (order.map (·.2)) sh
        (fun j g i => Den.onCellRows (exprsOf w.env out args) (winRun w f ch s j · i) g) n t).map fun x => x.1 ++ [x.2.cell])
  | unnest {e o q ch s out t} : Early q (ch.kid 0) ((s.at 0).under (!o)) out t →
      Early (.unnest e o q) ch s out (t.flatMap (elements (e.eval w.env out) o))
  | union {l r ch s out t t'} : Early l (ch.kid 0) (s.at 0) out t → Early r (ch.kid 1) (s.at 1) out t' →
      Early (.union l r) ch s out (t ++ t')
  | distinct {q ch s out t} : Early q (ch.kid 0) (s.at 0) out t → Early (.distinct q) ch s out t.eraseDups
  /-- Rows outside the range `m`, once the order keys exist. -/
  | limit {order m q ch s out t t'} : Early q (ch.kid 0) (s.at 0) out t →
      t'.Sublist ((if (q.den w db (ch.kid 0) (s.at 0) out).ready (exprsOf w.env out (order.map (·.1))) then
        (m.rest (Den.sorted (rowOf (exprsOf w.env out (order.map (·.1)))) (order.map (·.2)) (ch.here.order 0)
          (q.kept w db (ch.kid 0) (s.at 0) out))).map Row.full else []) ++ t) →
      Early (.limit order m q) ch s out t'
  | apply {k m sub q ch s out t} (n : Nat → Nat) : Early q (ch.kid 0) (s.at 0) out t →
      (∀ j, (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ n j) →
      Early (.apply k m sub q) ch s out (t.zipIdx.map fun x => x.1 ++ [(subAt w db k sub ch s (n x.2) x.1).cell])
  | call {f consts args q ch s out t} (n : Nat → Nat) : Early q (ch.kid 0) (s.at 0) out t →
      (∀ j, (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ n j) →
      Early (.call f consts args q) ch s out
        (t.zipIdx.map fun x => x.1 ++ [(callAt w f consts (exprsOf w.env out args) s (n x.2) x.1).cell])
  | rowwise {f consts is m q ch s out t} (n : Nat → Nat) : Early q (ch.kid 0) (s.at 0) out t →
      (∀ j, (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ n j) →
      Early (.rowwise f consts is m q) ch s out
        (t.zipIdx.flatMap fun x => Den.rowwiseCells is (fun i r => extRun w f consts s i [r]) (n x.2) x.1)
  | table {f consts q ch s out t rows} (n : Nat) : Early q (ch.kid 0) (s.at 0) out t → fullRows? t = some rows →
      rows ≠ [] → 1 ≤ n → Early (.table f consts q) ch s out ((Den.outRows (tableRun w f consts ch s n rows)).map Row.full)

/-- **Rows an expression above the query may be evaluated on.**

意味: 問い合わせ `q` の上にある式が、評価されうる行。まだ無い列は `none` である。 -/
inductive Rel.Meets : Rel → Choice → Site → Cells → Cells → Prop
  | kept {q ch s out r} : r ∈ q.kept w db ch s out → Meets q ch s out r.full
  | early {q ch s out t c} : q.Early w db ch s out t → c ∈ t → Meets q ch s out c
  /-- **Any combination of rows the inputs can deliver**, for every operator alike: whether a condition of the operator holds of it is not
  asked. -/
  | any {q ch s out xs c} : (∀ x ∈ q.inputs s, ∀ a, xs x.2.1 = some a → Meets x.1 (ch.kid x.2.1) x.2.2 out a) →
      c ∈ q.passes w.env out xs → Meets q ch s out c
  /-- **A row of the left side, which the join keeps, filled with NULL.** Without a partner it is a row of the join. With one, an engine has it only
  if something drops the partner first: a condition or an inner join above (`s.above`), or one inside the other side. -/
  | filledLeft {k wl wr on l r ch s out a} : k.outerLeft = true → Meets l (ch.kid 0) (s.left k) out a →
      (s.above = true ∨ r.drops = true ∨
        NonePasses (on.eval w.env out) (a ++ List.replicate wr (some none)) ((r.kept w db (ch.kid 1) (s.right k) out).map (a ++ ·.full))) →
      Meets (.join k wl wr on l r) ch s out (a ++ List.replicate wr (some none))
  /-- The same for the right side of a full join. -/
  | filledRight {k wl wr on l r ch s out b} : k.outerRight = true → Meets r (ch.kid 1) (s.right k) out b →
      (s.above = true ∨ l.drops = true ∨
        NonePasses (on.eval w.env out) (List.replicate wl (some none) ++ b) ((l.kept w db (ch.kid 0) (s.left k) out).map (·.full ++ b))) →
      Meets (.join k wl wr on l r) ch s out (List.replicate wl (some none) ++ b)
  /-- The elements of the array of any such row beside it. -/
  | elements {e o q ch s out c x} : Meets q (ch.kid 0) ((s.at 0).under (!o)) out c → x ∈ elements (e.eval w.env out) o c →
      Meets (.unnest e o q) ch s out x
  /-- LEFT JOIN UNNEST is an outer join too: with a condition above, a row may be met filled with NULL although its array has elements. -/
  | emptied {e q ch s out c} : s.above = true → Meets q (ch.kid 0) (s.at 0) out c → Meets (.unnest e true q) ch s out (c ++ [some none, some none])
  /-- So is a subquery, once an engine makes it a join: where something above or inside can drop its rows, a row is met with what the subquery gives
  over no row (`Rel.hollow`), which is NULL, FALSE for EXISTS, 0 for COUNT. The columns it reads of the outer row have to be there (`Rel.finds`). A variable of a
  script is no subquery of the SQL (`Rel.ofVariable`). -/
  | gone {k m sub q ch s out c i} : Meets q (ch.kid 0) (s.at 0) out c → (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ i →
      (s.above = true ∨ sub.dropsIn = true) → sub.ofVariable = false → sub.finds c = true →
      Meets (.apply k m sub q) ch s out (c ++ [match k, sub.hollow w (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c with
        | .exists, rows => some (some (.bool !rows.isEmpty))
        | .scalar, [] => some none
        | .scalar, x :: _ => x.headD none])
  /-- With the value computed early, for a row that need not be kept. -/
  | value {k m sub q ch s out c i} : Meets q (ch.kid 0) (s.at 0) out c →
      (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ i →
      Meets (.apply k m sub q) ch s out (c ++ [(subAt w db k sub ch s i c).cell])
  | called {f consts args q ch s out c i} : Meets q (ch.kid 0) (s.at 0) out c →
      (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ i →
      Meets (.call f consts args q) ch s out (c ++ [(callAt w f consts (exprsOf w.env out args) s i c).cell])
  | rowwise {f consts is m q ch s out c i x} : Meets q (ch.kid 0) (s.at 0) out c →
      (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ i →
      x ∈ Den.rowwiseCells is (fun i r => extRun w f consts s i [r]) i c → Meets (.rowwise f consts is m q) ch s out x
  /-- A row the scalar subquery has not dropped yet, beside its outer row, or beside none. -/
  | element {m sub q ch s out c i x} : Meets q (ch.kid 0) (s.at 0) out c →
      (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ i →
      Meets sub (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c x →
      Meets (.apply .scalar m sub q) ch s out (c ++ [x.headD .none])
  | alone {m sub q ch s out x} : Meets sub (ch.kid (0 + 1)) ((s.at 1).at 0) (absent m) x →
      Meets (.apply .scalar m sub q) ch s out (absent m ++ [x.headD .none])

/-- **Something the engine computes, for the result or early, meets an error.**

意味: エンジンが計算するもの（結果のための計算と、早く行う計算）のどれかが、エラーになること。 -/
inductive Rel.Fault : Database → Rel → Choice → Site → Cells → Prop
  | noTable {db : Database} {n ch s out} : db n = none → Fault db (.scan n) ch s out
  /-- **Any expression of an operator, on any combination of rows its inputs can deliver.** -/
  | expr {db : Database} {q xs e c ch s out} : (∀ x ∈ q.inputs s, ∀ a, xs x.2.1 = some a → x.1.Meets w db (ch.kid x.2.1) x.2.2 out a) →
      c ∈ q.combine xs → e ∈ q.exprs → (e.eval w.env out c).errs ≠ [] → Fault db q ch s out
  /-- An aggregate of a group of the result. -/
  | agg {db : Database} {keys aggs q ch s out x d} : (q.den w db (ch.kid 0) (s.at 0) out).ready
        (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args) = true →
      x ∈ (Den.keptGroups (exprsOf w.env out keys) (q.kept w db (ch.kid 0) (s.at 0) out)).zipIdx →
      d ∈ (aggSpec w aggs ch s out).kept x.2 x.1.2 → d.errs ≠ [] → Fault db (.agg keys aggs q) ch s out
  /-- An aggregate of a group of an early table. -/
  | aggEarly {db : Database} {keys aggs q ch s out t g d} (n : Nat) : q.Early w db (ch.kid 0) (s.at 0) out t →
      (Den.keptGroups (exprsOf w.env out keys) (q.kept w db (ch.kid 0) (s.at 0) out)).length ≤ n →
      g ∈ Den.groups (cellsOf (exprsOf w.env out keys)) t → d ∈ (aggSpec w aggs ch s out).early n g.2 → d.errs ≠ [] →
      Fault db (.agg keys aggs q) ch s out
  | window {db : Database} {part order f args q ch s out x} : (q.den w db (ch.kid 0) (s.at 0) out).ready
        (exprsOf w.env out part ++ exprsOf w.env out (order.map (·.1)) ++ exprsOf w.env out args) = true →
      x ∈ Den.windowOf (rowOf (exprsOf w.env out part)) (rowOf (exprsOf w.env out (order.map (·.1)))) (order.map (·.2))
        (fun j => ch.here.order (2 * j)) (fun j g i => winRun w f ch s j (g.map (rowOf (exprsOf w.env out args))) i) id
        (q.kept w db (ch.kid 0) (s.at 0) out) → x.2.errs ≠ [] → Fault db (.window part order f args q) ch s out
  | windowEarly {db : Database} {part order f args q ch s out t x} (n : Nat → Nat) (sh : Nat → Shuffle Cells) :
      q.Early w db (ch.kid 0) (s.at 0) out t →
      (∀ j, (Den.keysOf (rowOf (exprsOf w.env out part)) (q.kept w db (ch.kid 0) (s.at 0) out)).length ≤ n j) →
      x ∈ Den.windowOf (cellsOf (exprsOf w.env out part)) (Den.orderCells (exprsOf w.env out (order.map (·.1))))
        (order.map (·.2)) sh (fun j g i => Den.onCellRows (exprsOf w.env out args) (winRun w f ch s j · i) g) n t →
      x.2.errs ≠ [] → Fault db (.window part order f args q) ch s out
  /-- A scalar subquery with more than one row. -/
  | manyRows {db : Database} {m sub q ch s out x} : x ∈ (q.kept w db (ch.kid 0) (s.at 0) out).zipIdx →
      (sub.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full).ok = true →
      2 ≤ (sub.kept w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full).length →
      Fault db (.apply .scalar m sub q) ch s out
  | manyRowsEarly {db : Database} {m sub q ch s out c i} : q.Meets w db (ch.kid 0) (s.at 0) out c →
      (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ i →
      (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c).ok = true →
      2 ≤ (sub.kept w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c).length → Fault db (.apply .scalar m sub q) ch s out
  /-- A subquery whose rows can be computed without an outer row, evaluated once by itself: also
  if no outer row exists, or nothing reads the value. -/
  | manyRowsAlone {db : Database} {m sub q ch s out} : (sub.den w db (ch.kid (0 + 1)) ((s.at 1).at 0) (absent m)).ok = true →
      2 ≤ (sub.kept w db (ch.kid (0 + 1)) ((s.at 1).at 0) (absent m)).length → Fault db (.apply .scalar m sub q) ch s out
  /-- Anything inside a subquery, evaluated for a row of the result … -/
  | sub {db : Database} {k m sub q ch s out x} : x ∈ (q.kept w db (ch.kid 0) (s.at 0) out).zipIdx →
      Fault db sub (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full → Fault db (.apply k m sub q) ch s out
  /-- … for any row it may be evaluated for … -/
  | subEarly {db : Database} {k m sub q ch s out c i} : q.Meets w db (ch.kid 0) (s.at 0) out c →
      (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ i →
      Fault db sub (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c → Fault db (.apply k m sub q) ch s out
  /-- … and without an outer row. -/
  | subAlone {db : Database} {k m sub q ch s out} : Fault db sub (ch.kid (0 + 1)) ((s.at 1).at 0) (absent m) → Fault db (.apply k m sub q) ch s out
  /-- An external call. -/
  | call {db : Database} {f consts args q ch s out x} : x ∈ (q.kept w db (ch.kid 0) (s.at 0) out).zipIdx →
      (callAt w f consts (exprsOf w.env out args) s x.2 x.1.full).errs ≠ [] → Fault db (.call f consts args q) ch s out
  | callEarly {db : Database} {f consts args q ch s out c i} : q.Meets w db (ch.kid 0) (s.at 0) out c →
      (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ i →
      (callAt w f consts (exprsOf w.env out args) s i c).errs ≠ [] → Fault db (.call f consts args q) ch s out
  | rowwise {db : Database} {f consts is m q ch s out x} : x ∈ (q.kept w db (ch.kid 0) (s.at 0) out).zipIdx →
      Den.extErrs (extRun w f consts s x.2 [Den.argRow is x.1]) ≠ [] → Fault db (.rowwise f consts is m q) ch s out
  | rowwiseEarly {db : Database} {f consts is m q ch s out c r i} : q.Meets w db (ch.kid 0) (s.at 0) out c → Den.argRow? is c = some r →
      (q.kept w db (ch.kid 0) (s.at 0) out).length ≤ i →
      Den.extErrs (extRun w f consts s i [r]) ≠ [] → Fault db (.rowwise f consts is m q) ch s out
  | table {db : Database} {f consts q ch s out} : (q.den w db (ch.kid 0) (s.at 0) out).ok = true →
      Den.extErrs (tableRun w f consts ch s 0 (q.kept w db (ch.kid 0) (s.at 0) out)) ≠ [] → Fault db (.table f consts q) ch s out
  | tableEarly {db : Database} {f consts q ch s out t rows n} : q.Early w db (ch.kid 0) (s.at 0) out t → fullRows? t = some rows →
      rows ≠ [] → 1 ≤ n → Den.extErrs (tableRun w f consts ch s n rows) ≠ [] → Fault db (.table f consts q) ch s out
  /-- Something below. -/
  | input {db : Database} {q q' i s' ch s out} : (q', i, s') ∈ q.inputs s → Fault db q' (ch.kid i) s' out → Fault db q ch s out
  /-- Anything inside an iteration the recursion starts with a new row. -/
  | round {db : Database} {d b st ch s out i seen new} : Rel.Turns w db d b st ch s out i seen new → new ≠ [] → i < iterationLimit →
      Fault (db.set workName new) st (ch.kid (i + 1)) ((s.at 1).at i) out → Fault db (.recur d b st) ch s out
  /-- The limit of the iterations, or up to two before it (`Den.limitErrs`). -/
  | iterations {db : Database} {d b st ch s out i seen new} : Rel.Turns w db d b st ch s out i seen new → new ≠ [] → i ≤ iterationLimit →
      iterationLimit ≤ i + 2 → Fault db (.recur d b st) ch s out
end Reference

/-! ## The core permits every fault of the reference -/

/-- Two series of choices that give the same result: they differ in what is computed early only. -/
def Choice.at : List Nat → Choice → Local
  | [], c => c.here
  | i :: p, c => (c.kid i).at p

def Choice.Same (a b : Choice) : Prop := ∀ p, (a.at p).order = (b.at p).order

theorem Choice.Same.kid {a b : Choice} (h : a.Same b) (i : Nat) : (a.kid i).Same (b.kid i) := fun p => h (i :: p)
theorem Choice.Same.here {a b : Choice} (h : a.Same b) : a.here.order = b.here.order := h []
theorem Choice.Same.refl (a : Choice) : a.Same a := fun _ => rfl
theorem Choice.Same.symm {a b : Choice} (h : a.Same b) : b.Same a := fun p => (h p).symm

/-- The same choices for the result, with others for what is computed early. -/
def Choice.early (ch : Choice) (part : Nat → Part) (place : Nat → Nat) (sh : Nat → Shuffle Cells)
    (kids : Nat → Choice) (joined : Bool := false) : Choice := .node ⟨ch.here.order, sh, part, place, joined⟩ kids

theorem Choice.early_same {ch : Choice} {part : Nat → Part} {place : Nat → Nat} {sh : Nat → Shuffle Cells}
    {kids : Nat → Choice} {joined : Bool} (h : ∀ i, (ch.kid i).Same (kids i)) : ch.Same (ch.early part place sh kids joined)
  | [] => rfl
  | i :: p => h i p

/-- Other choices for some inputs. -/
def Choice.setKid (ch : Choice) (i : Nat) (c : Choice) : Nat → Choice := fun j => if j = i then c else ch.kid j

theorem Choice.setKid_same {ch c : Choice} {i : Nat} (h : (ch.kid i).Same c) : ∀ j, (ch.kid j).Same (ch.setKid i c j) := by
  intro j; unfold setKid; split
  · rename_i e; subst e; exact h
  · exact .refl _

@[simp] theorem Choice.setKid_self (ch c : Choice) (i : Nat) : ch.setKid i c i = c := ite_eq_left rfl

/-- Other choices for one input, and all others as they were. -/
theorem Choice.with_kid {ch c : Choice} {i : Nat} (h : (ch.kid i).Same c) :
    ∃ ch', ch.Same ch' ∧ ch'.kid i = c ∧ ∀ k, k ≠ i → ch'.kid k = ch.kid k :=
  ⟨ch.early ch.here.part ch.here.place ch.here.early (ch.setKid i c), Choice.early_same (Choice.setKid_same h),
    Choice.setKid_self ch c i, fun _ hk => ite_eq_right hk⟩

open Classical in
/-- Exactly the table `t`, where it is a part. -/
noncomputable def Part.pick (t : List Cells) : Part :=
  ⟨fun l => if t.Sublist l then t else [], fun l => by split <;> simp_all⟩

theorem Part.pick_run {t l : List Cells} (h : t.Sublist l) : (Part.pick t).run l = t := ite_eq_left h

section
variable {w : World} {db : Database}

namespace Den

theorem settle_rows (b : Bool) (p : Part) (d : Den) : (d.settle b p).rows = if b then d.rows else [] := by
  cases b <;> rfl

/-- The result of an operator depends on the result of its input. -/
abbrev core (d : Den) : List Row × Bool := (d.rows, d.ok)

theorem ready_core {fs : List CellFn} {d d' : Den} (h : d.core = d'.core) : d.ready fs = d'.ready fs := by
  simp only [core, Prod.mk.injEq] at h; simp only [ready, h.1, h.2]

theorem settle_core {b : Bool} {p p' : Part} {d d' : Den} (h : d.core = d'.core) :
    (d.settle b p).core = (d'.settle b p').core := by
  simp only [core, Prod.mk.injEq] at h
  simp only [core, settle_rows, settle_ok, h.1, h.2]

theorem turn_core {d : Bool} {seen : List Row} {e e' : List Err} {x x' : Den} {k k' : List Row → Den} (hx : x.core = x'.core)
    (hk : (k (fresh d seen x'.rows)).core = (k' (fresh d seen x'.rows)).core) : (turn d seen e x k).core = (turn d seen e' x' k').core := by
  simp only [core, Prod.mk.injEq] at hx hk ⊢
  simp only [turn_rows, turn_ok, hx.1, hx.2, hk.1, hk.2, and_self]

theorem rounds_core {d : Bool} {step step' : Nat → List Row → Den} (h : ∀ i t, (step i t).core = (step' i t).core) :
    ∀ {f i : Nat} {seen new : List Row}, (rounds d step f i seen new).core = (rounds d step' f i seen new).core := by
  intro f
  induction f with
  | zero => intro i seen new; rfl
  | succ f ih =>
    intro i seen new
    by_cases hn : new = []
    · subst hn; rw [rounds_empty, rounds_empty]
    · rw [rounds_some hn, rounds_some hn]; exact turn_core (h _ _) ih

theorem recur_core {d : Bool} {b b' : Den} {step step' : Nat → List Row → Den} (hb : b.core = b'.core)
    (h : ∀ i t, (step i t).core = (step' i t).core) : (recur d b step).core = (recur d b' step').core := turn_core hb (rounds_core h)

end Den

theorem aggSpec_same {aggs : List AggCall} {ch ch' : Choice} (h : ch.Same ch') (s : Site) (out : Cells) :
    aggSpec w aggs ch s out = aggSpec w aggs ch' s out := by unfold aggSpec; rw [h.here]

theorem winRun_same {f : WinFn} {ch ch' : Choice} (h : ch.Same ch') (s : Site) :
    winRun w f ch s = winRun w f ch' s := by unfold winRun; rw [h.here]

theorem tableRun_same {f : Callee} {consts : Row} {ch ch' : Choice} (h : ch.Same ch') (s : Site) :
    tableRun w f consts ch s = tableRun w f consts ch' s := by unfold tableRun; rw [h.here]

theorem subVal_core {k : SubKind} {d d' : Den} (h : d.core = d'.core) :
    (Den.subVal k d).val = (Den.subVal k d').val ∧ (Den.subVal k d).ok = (Den.subVal k d').ok := by
  simp only [Den.core, Prod.mk.injEq] at h
  unfold Den.subVal
  rw [h.1, h.2]
  cases d'.ok
  · exact ⟨rfl, rfl⟩
  · cases k
    · exact ⟨rfl, rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> exact ⟨rfl, rfl⟩

theorem append_core {one one' : Nat → Cells → EDen} {more more' : Nat → Cells → List Cell} {part part' : Nat → Part}
    {place place' : Nat → Nat} {d d' : Den} (h : d.core = d'.core)
    (ho : ∀ i c, (one i c).val = (one' i c).val ∧ (one i c).ok = (one' i c).ok) :
    (Den.append one more part place d).core = (Den.append one' more' part' place' d').core := by
  have h1 := h
  simp only [Den.core, Prod.mk.injEq] at h1
  have hs := Den.settle_core (b := d'.ok && d'.rows.zipIdx.all fun x => (one' x.2 x.1.full).ok) (p := part 1) (p' := part' 1) h
  simp only [Den.core, Prod.mk.injEq] at hs
  simp only [Den.core, Den.append, (ho _ _).1, (ho _ _).2, h1.1, h1.2, hs.1, hs.2]

/-- **What is computed early has no influence on the result.**

**早く行う計算は、結果の行にも、成功するかどうかにも影響しない。** -/
theorem Rel.den_core {db : Database} : ∀ (q : Rel) {ch ch' : Choice}, ch.Same ch' → ∀ (s : Site) (out : Cells),
    (q.den w db ch s out).core = (q.den w db ch' s out).core
  | .scan _, _, _, h, _, _ => by unfold Rel.den; rw [h.here]
  | .values _ _, _, _, _, _, _ => rfl
  | .filter p q, ch, ch', h, s, out => by
    have ih := q.den_core (db := db) (h.kid 0) (s.under p.drops) out
    have hs := fun b => Den.settle_core (b := b) (p := ch.here.part 1) (p' := ch'.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    simp only [Den.core, Rel.den, Den.filter, Den.ready_core ih, (hs _).1, (hs _).2]
  | .project es q, ch, ch', h, s, out => by
    have ih := q.den_core (db := db) (h.kid 0) (s.at 0) out
    have hs := fun b => Den.settle_core (b := b) (p := ch.here.part 1) (p' := ch'.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    simp only [Den.core, Rel.den, Den.project, Den.ready_core ih, (hs _).1, (hs _).2]
  | .join k wl wr on l r, ch, ch', h, s, out => by
    have il := l.den_core (db := db) (h.kid 0) (s.left k) out
    have ir := r.den_core (db := db) (h.kid 1) (s.right k) out
    simp only [Den.core, Prod.mk.injEq] at il ir
    simp only [Den.core, Rel.den, Den.join, Den.settle_rows, il.1, il.2, ir.1, ir.2]
  | .agg keys aggs q, ch, ch', h, s, out => by
    have ih := q.den_core (db := db) (h.kid 0) (s.at 0) out
    have hs := fun b => Den.settle_core (b := b) (p := ch.here.part 1) (p' := ch'.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    simp only [Den.core, Rel.den, Den.agg, aggSpec_same h, Den.ready_core ih, (hs _).1, (hs _).2]
  | .window part order f args q, ch, ch', h, s, out => by
    have ih := q.den_core (db := db) (h.kid 0) (s.at 0) out
    have hs := fun b => Den.settle_core (b := b) (p := ch.here.part 1) (p' := ch'.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    simp only [Den.core, Rel.den, Den.window, winRun_same h, h.here, Den.ready_core ih, (hs _).1, (hs _).2]
  | .unnest e o q, ch, ch', h, s, out => by
    have ih := q.den_core (db := db) (h.kid 0) ((s.at 0).under (!o)) out
    have hs := fun b => Den.settle_core (b := b) (p := ch.here.part 1) (p' := ch'.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    simp only [Den.core, Rel.den, Den.unnest, Den.ready_core ih, (hs _).1, (hs _).2]
  | .union l r, ch, ch', h, s, out => by
    have il := l.den_core (db := db) (h.kid 0) (s.at 0) out
    have ir := r.den_core (db := db) (h.kid 1) (s.at 1) out
    simp only [Den.core, Prod.mk.injEq] at il ir
    simp only [Den.core, Rel.den, Den.union, il.1, il.2, ir.1, ir.2]
  | .distinct q, ch, ch', h, s, out => by
    have ih := q.den_core (db := db) (h.kid 0) (s.at 0) out
    simp only [Den.core, Prod.mk.injEq] at ih
    simp only [Den.core, Rel.den, Den.distinct, ih.1, ih.2]
  | .limit order n q, ch, ch', h, s, out => by
    have ih := q.den_core (db := db) (h.kid 0) (s.at 0) out
    have hs := fun b => Den.settle_core (b := b) (p := ch.here.part 1) (p' := ch'.here.part 1) ih
    simp only [Den.core, Prod.mk.injEq] at hs
    simp only [Den.core, Rel.den, Den.limit, h.here, Den.ready_core ih, (hs _).1, (hs _).2]
  | .apply k n sub q, ch, ch', h, s, out => by
    unfold Rel.den
    have e := append_core (one := fun i c => Den.subVal k (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
      (one' := fun i c => Den.subVal k (sub.den w db (ch'.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
      (more := fun _ _ => []) (more' := fun _ _ => []) (part := ch.here.part) (part' := ch'.here.part) (place := id)
      (place' := id) (q.den_core (db := db) (h.kid 0) (s.at 0) out) fun i c => subVal_core (sub.den_core (db := db) (h.kid _) _ c)
    exact e
  | .call f consts args q, ch, ch', h, s, out => by
    unfold Rel.den
    have e := append_core (one := callAt w f consts (exprsOf w.env out args) s)
      (one' := callAt w f consts (exprsOf w.env out args) s) (more := fun _ _ => []) (more' := fun _ _ => [])
      (part := ch.here.part) (part' := ch'.here.part) (place := id) (place' := id)
      (q.den_core (db := db) (h.kid 0) (s.at 0) out) fun _ _ => ⟨rfl, rfl⟩
    exact e
  | .rowwise f consts is n q, ch, ch', h, s, out => by
    have ih := q.den_core (db := db) (h.kid 0) (s.at 0) out
    simp only [Den.core, Prod.mk.injEq] at ih
    simp only [Den.core, Rel.den, Den.rowwise, ih.1, ih.2]
  | .table f consts q, ch, ch', h, s, out => by
    have ih := q.den_core (db := db) (h.kid 0) (s.at 0) out
    simp only [Den.core, Prod.mk.injEq] at ih
    simp only [Den.core, Rel.den, Den.table, tableRun_same h, ih.1, ih.2]
  | .recur d b st, ch, ch', h, s, out => by
    simp only [Rel.den]
    exact Den.recur_core (b.den_core (h.kid 0) (s.at 0) out) fun i t => st.den_core (db := db.set workName t) (h.kid (i + 1)) _ out

theorem Rel.kept_same (q : Rel) {ch ch' : Choice} (h : ch.Same ch') (s : Site) (out : Cells) :
    q.kept w db ch' s out = q.kept w db ch s out := (Prod.mk.inj (q.den_core h s out)).1.symm

theorem Rel.ok_same (q : Rel) {ch ch' : Choice} (h : ch.Same ch') (s : Site) (out : Cells) :
    (q.den w db ch' s out).ok = (q.den w db ch s out).ok := (Prod.mk.inj (q.den_core h s out)).2.symm

/-! ### Tables computed early -/

theorem Den.settle_late {b : Bool} {d : Den} {t : List Cells} (h : d.late = t) :
    (d.settle b (Part.pick t)).late = t := by
  cases b
  · exact Part.pick_run (h ▸ List.sublist_append_right _ _)
  · exact h

/-- Dropped rows together with what the input has early. -/
theorem Den.settle_drop {b : Bool} {d : Den} {f : List Row → List Row} (hf : ∀ l, (f l).Sublist l) :
    (f (d.settle b (Part.pick ((f d.rows).map Row.full ++ d.late))).rows).map Row.full ++
      (d.settle b (Part.pick ((f d.rows).map Row.full ++ d.late))).late = (f d.rows).map Row.full ++ d.late := by
  cases b
  · have : f [] = [] := List.sublist_nil.1 (hf [])
    simp only [settle, Bool.false_eq_true, ↓reduceIte, this, List.map_nil, List.nil_append]
    exact Part.pick_run (((hf _).map _).append_right _)
  · rfl

theorem Rel.late_none : ∀ (q : Rel) (ch : Choice) (s : Site) (out : Cells),
    ∃ ch', ch.Same ch' ∧ (q.den w db ch' s out).late = [] := by
  have pick1 : ∀ (ch c : Choice), (ch.kid 0).Same c →
      ch.Same (ch.early (fun _ => .pick []) id default (ch.setKid 0 c)) := fun ch c h =>
    Choice.early_same (Choice.setKid_same h)
  have run0 : ∀ l, (Part.pick []).run l = [] := fun l => Part.pick_run (List.nil_sublist l)
  have settled : ∀ {d : Den} (b : Bool), d.late = [] → (d.settle b (.pick [])).late = [] := fun b h => Den.settle_late h
  intro q
  induction q with
  | scan n => exact fun ch s out => ⟨ch, .refl _, by unfold Rel.den; split <;> rfl⟩
  | values ts rows => exact fun ch s out => ⟨ch, .refl _, rfl⟩
  | recur d b st => exact fun ch s out => ⟨ch, .refl _, by simp only [Rel.den, Den.recur_late]⟩
  | filter p q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.under p.drops) out
    exact ⟨_, pick1 ch c h, run0 _⟩
  | limit order m q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.at 0) out
    exact ⟨_, pick1 ch c h, run0 _⟩
  | distinct q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.at 0) out
    exact ⟨_, pick1 ch c h, run0 _⟩
  | join k wl wr on l r ihl ihr => exact fun ch s out => ⟨_, Choice.early_same (kids := ch.kid) (part := fun _ => .pick [])
      (place := id) (sh := default) (joined := false) fun _ => .refl _, run0 _⟩
  | union l r ihl ihr =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ihl (ch.kid 0) (s.at 0) out
    obtain ⟨c', h', hl'⟩ := ihr (ch.kid 1) (s.at 1) out
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early fun i => if i = 0 then c else if i = 1 then c' else ch.kid i,
      Choice.early_same fun i => ?_, ?_⟩
    · split
      · rename_i e; subst e; exact h
      · split
        · rename_i e; subst e; exact h'
        · exact .refl _
    · show (l.den w db c _ out).late ++ (r.den w db c' _ out).late = []
      rw [hl, hl']; rfl
  | project es q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.at 0) out
    exact ⟨_, pick1 ch c h, by
      simp only [Rel.den, Den.project, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, settled _ hl, List.map_nil]⟩
  | agg keys aggs q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.at 0) out
    exact ⟨_, pick1 ch c h, by
      simp only [Rel.den, Den.agg, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, settled _ hl]; rfl⟩
  | window part order f args q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.at 0) out
    exact ⟨_, pick1 ch c h, by
      simp only [Rel.den, Den.window, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, settled _ hl]; rfl⟩
  | unnest e o q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) ((s.at 0).under (!o)) out
    exact ⟨_, pick1 ch c h, by
      simp only [Rel.den, Den.unnest, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, settled _ hl]; rfl⟩
  | apply k n sub q ihs ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.at 0) out
    exact ⟨_, pick1 ch c h, by
      simp only [Rel.den, Den.apply, Den.append, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, settled _ hl]; rfl⟩
  | call f consts args q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.at 0) out
    exact ⟨_, pick1 ch c h, by
      simp only [Rel.den, Den.call, Den.append, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, settled _ hl]; rfl⟩
  | rowwise f consts is n q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.at 0) out
    exact ⟨_, pick1 ch c h, by
      simp only [Rel.den, Den.rowwise, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, hl]; rfl⟩
  | table f consts q ih =>
    intro ch s out
    obtain ⟨c, h, hl⟩ := ih (ch.kid 0) (s.at 0) out
    exact ⟨_, pick1 ch c h, by
      simp only [Rel.den, Den.table, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, hl]; rfl⟩

/-- Numbers after `m` are places. -/
theorem place_of {m : Nat} {n : Nat → Nat} (h : ∀ j, m ≤ n j) (j : Nat) : m + (n j - m) = n j :=
  Nat.add_sub_cancel' (h j)

theorem Den.append_late {d : Den} {t : List Cells} (hl : d.late = t) {n : Nat → Nat} (hn : ∀ j, d.rows.length ≤ n j)
    (one : Nat → Cells → EDen) (more : Nat → Cells → List Cell) : ∃ place,
    (append one more (fun _ => .pick t) place d).late = t.zipIdx.map fun x => x.1 ++ [(one (n x.2) x.1).cell] := by
  let m := (d.settle (d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) (.pick t)).rows.length
  refine ⟨fun j => n (j - m) - d.rows.length, ?_⟩
  simp only [append, settle_late hl]
  rw [List.zipIdx_eq_map_add
    (i := (d.settle (d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) (.pick t)).rows.length), List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_def, m, Nat.add_sub_cancel_left, place_of hn]

/-! What the operators of the model do with a row without a partner and with an array is what the reference says of them. -/

theorem nulls_full (n : Nat) : (nulls n).full = List.replicate n (some none) := by simp [nulls, Row.full]

theorem Den.unmatched_iff {on : CellFn} {c : Cells} {cs : List Cells} : Den.unmatched on c cs = true ↔ NonePasses on c cs := by
  simp only [Den.unmatched, NonePasses, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun c => imp_congr_right fun _ => and_congr_right fun _ => ?_
  cases h : (on c).val with
  | none => simp [Value.isTrue]
  | some d =>
    cases d with
    | bool b => cases b <;> simp [Value.isTrue]
    | _ => simp [Value.isTrue]

open Classical in
theorem Den.fillL_beside {keep : Bool} {wr : Nat} {on : CellFn} {ys : List Row} {c : Cells} :
    Den.fillL keep wr on ys c = c ++ beside keep wr on (c ++ List.replicate wr (some none)) (ys.map (c ++ ·.full)) := by
  simp only [Den.fillL, beside, nulls_full, absent]
  congr 1
  exact ite_congr (by simp only [Bool.and_eq_true, Den.unmatched_iff]) (fun _ => rfl) fun _ => rfl

open Classical in
theorem Den.fillR_beside {keep : Bool} {wl : Nat} {on : CellFn} {xs : List Row} {c : Cells} :
    Den.fillR keep wl on xs c = beside keep wl on (List.replicate wl (some none) ++ c) (xs.map (·.full ++ c)) ++ c := by
  simp only [Den.fillR, beside, nulls_full, absent]
  congr 1
  exact ite_congr (by simp only [Bool.and_eq_true, Den.unmatched_iff]) (fun _ => rfl) fun _ => rfl

theorem Den.unnestCells_elements {e : CellFn} {o : Bool} : Den.unnestCells e o = elements e o := by
  funext c
  unfold Den.unnestCells elements
  split
  · split
    · rename_i x xs hv
      simp [Den.leftRows, hv, Den.elems, List.zipIdx_cons, Row.full]
    · rename_i hv
      have : Den.elems (e c).val = [] := by
        unfold Den.elems
        split
        · rename_i xs hx; cases xs with | nil => rfl | cons x xs => exact absurd hx (hv x xs)
        · rfl
      cases o <;> simp [Den.leftRows, this, nulls, Row.full]
  · rfl

theorem Den.partners_joined {on : CellFn} {a : Cells} {bs : List Cells} : Den.partners on a bs = besideEach on a bs := by
  simp only [Den.partners, besideEach, List.filter_map, Function.comp_def]

open Classical in
theorem Den.alone_eq {n : Nat} {on : CellFn} {a : Cells} {cs : List Cells} :
    (if Den.unmatched on (a ++ (nulls n).full) cs then [a ++ (nulls n).full] else []) = alone n on a cs := by
  simp only [alone, nulls_full]
  exact ite_congr (by rw [Den.unmatched_iff]) (fun _ => rfl) fun _ => rfl

/-- **Every early table of the reference is one of the core**, for some choices that give the same result. -/
theorem Rel.early_late {q : Rel} {ch : Choice} {s : Site} {out : Cells} {t : List Cells} (h : q.Early w db ch s out t) :
    ∃ ch', ch.Same ch' ∧ (q.den w db ch' s out).late = t := by
  induction h with
  | none => exact Rel.late_none _ _ _ _
  | @filter p q ch s out t t' _ hs ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← q.kept_same h] at hs
    let X := ((q.den w db c (s.under p.drops) out).rows.filter fun r => !(p.eval w.env out r.full).val.isTrue).map Row.full ++ t
    refine ⟨ch.early (fun i => if i = 0 then .pick t' else .pick X) id default (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), ?_⟩
    have := Den.settle_drop (b := (q.den w db c (s.under p.drops) out).ready [p.eval w.env out]) (d := q.den w db c (s.under p.drops) out)
      (f := fun l => l.filter fun r => !(p.eval w.env out r.full).val.isTrue) fun l => List.filter_sublist
    rw [hl] at this
    simp only [Rel.den, Den.filter, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, ↓reduceIte, Nat.one_ne_zero, X]
    rw [this]; exact Part.pick_run hs
  | @project es q ch s out t _ ih =>
    obtain ⟨c, h, hl⟩ := ih
    refine ⟨ch.early (fun _ => .pick t) id default (ch.setKid 0 c), Choice.early_same (Choice.setKid_same h), ?_⟩
    simp only [Rel.den, Den.project, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, Den.settle_late hl]
  | @left k wl wr on l r ch s out t t' _ hs ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← l.kept_same h] at hs
    generalize hX : (if k.outerLeft then [] else _) ++ t = X at hs
    simp only [← Den.fillL_beside]
    refine ⟨ch.early (fun i => if i = 0 then .pick (t'.map (Den.fillL k.outerLeft wr (on.eval w.env out) (r.kept w db (ch.kid 1) (s.right k) out))) else .pick X) id default (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), ?_⟩
    simp only [Rel.den, Den.join, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, ↓reduceIte, Nat.one_ne_zero,
      show ch.setKid 0 c 1 = ch.kid 1 from rfl, Bool.false_eq_true]
    refine Part.pick_run (List.Sublist.trans (hs.map _) (List.Sublist.trans ?_ (List.sublist_append_left _ _)))
    refine List.Sublist.map _ ?_
    generalize (_ && _ && _ : Bool) = b
    cases b
    · refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      show X.Sublist ((Part.pick X).run _)
      rw [Part.pick_run]
      · exact List.Sublist.refl _
      · rw [← hX, hl]
        refine List.Sublist.append_right ?_ _
        split
        · exact List.nil_sublist _
        · exact List.filter_sublist.map _
    · rw [← hX, ← hl]; exact List.Sublist.refl _
  | @right k wl wr on l r ch s out t t' _ hs ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← r.kept_same h] at hs
    generalize hX : (if k.outerRight then [] else _) ++ t = X at hs
    simp only [← Den.fillR_beside]
    refine ⟨ch.early (fun i => if i = 0 then .pick (t'.map (Den.fillR k.outerRight wl (on.eval w.env out) (l.kept w db (ch.kid 0) (s.left k) out))) else .pick X) id default (ch.setKid 1 c),
      Choice.early_same (Choice.setKid_same h), ?_⟩
    simp only [Rel.den, Den.join, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, ↓reduceIte,
      show ch.setKid 1 c 0 = ch.kid 0 from rfl, Bool.false_eq_true]
    refine Part.pick_run (List.Sublist.trans (hs.map _) (List.Sublist.trans ?_ (List.sublist_append_right _ _)))
    refine List.Sublist.map _ ?_
    generalize (_ && _ && _ : Bool) = b
    cases b
    · refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      show X.Sublist ((Part.pick X).run _)
      rw [Part.pick_run]
      · exact List.Sublist.refl _
      · rw [← hX, hl]
        refine List.Sublist.append_right ?_ _
        split
        · exact List.nil_sublist _
        · exact List.filter_sublist.map _
    · rw [← hX, ← hl]; exact List.Sublist.refl _
  | @reordered wl wr on l r ch s out tl tr t' _ _ hs ihl ihr =>
    obtain ⟨c, h, hl⟩ := ihl
    obtain ⟨c', h', hl'⟩ := ihr
    refine ⟨ch.early (fun _ => .pick t') id default (fun i => if i = 0 then c else if i = 1 then c' else ch.kid i) true, Choice.early_same fun i => ?_, ?_⟩
    · split
      · rename_i e; subst e; exact h
      · split
        · rename_i e; subst e; exact h'
        · exact .refl _
    · show (Part.pick t').run (Den.reordered .inner wr (on.eval w.env out) (l.den w db c _ out) (r.den w db c' _ out)) = _
      simp only [Den.reordered, hl, hl', Den.partners_joined]
      rw [← l.kept_same h, ← r.kept_same h'] at hs
      exact Part.pick_run hs
  | @reorderedLeft wl wr on l r ch s out t t' _ hs ih =>
    obtain ⟨c, h, hl⟩ := ih
    refine ⟨ch.early (fun _ => .pick t') id default (ch.setKid 0 c) true, Choice.early_same (Choice.setKid_same h), ?_⟩
    show (Part.pick t').run (Den.reordered .left wr (on.eval w.env out) (l.den w db (ch.setKid 0 c 0) _ out) (r.den w db (ch.kid 1) _ out)) = _
    simp only [Den.reordered, Choice.setKid_self, hl, Den.partners_joined, Den.alone_eq]
    exact Part.pick_run hs
  | @agg keys aggs q ch s out t n _ hn ih =>
    obtain ⟨c, h, hl⟩ := ih
    let d := q.den w db c (s.at 0) out
    let K := if (d.settle (d.ready (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args)) (.pick t)).ok
      then (Den.keptGroups (exprsOf w.env out keys)
        (d.settle (d.ready (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args)) (.pick t)).rows).length else 0
    have hK : ∀ j, K ≤ n j := by
      intro j
      refine Nat.le_trans ?_ (hn j)
      rw [← q.kept_same h]
      simp only [K, Den.settle_ok, Den.settle_rows]
      cases d.ready (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args)
      · simp
      · cases d.ok <;> simp [d]
    refine ⟨ch.early (fun _ => .pick t) (fun j => n j - K) default (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), ?_⟩
    have ha : aggSpec w aggs (ch.early (fun _ => .pick t) (fun j => n j - K) default (ch.setKid 0 c)) s out =
      aggSpec w aggs ch s out := rfl
    simp only [Rel.den, Den.agg, ha]
    simp only [Choice.early, Choice.kid, Choice.here, Choice.setKid_self, Den.settle_late hl, List.map_map,
      List.length_map, List.length_zipIdx]
    refine List.map_congr_left fun x _ => ?_
    have : (if (d.settle (d.ready (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args)) (.pick t)).ok = true then
        Den.keptGroups (exprsOf w.env out keys)
          (d.settle (d.ready (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args)) (.pick t)).rows
        else []).length = K := by
      simp only [K]; split <;> rfl
    simp only [Function.comp_def, d] at this ⊢
    rw [this, place_of hK]
  | @window part order f args q ch s out t n sh _ hn ih =>
    obtain ⟨c, h, hl⟩ := ih
    let d := q.den w db c (s.at 0) out
    let fs := exprsOf w.env out part ++ exprsOf w.env out (order.map (·.1)) ++ exprsOf w.env out args
    let K := (Den.keysOf (rowOf (exprsOf w.env out part)) (d.settle (d.ready fs) (.pick t)).rows).length
    have hK : ∀ j, K ≤ n j := by
      intro j
      refine Nat.le_trans ?_ (hn j)
      rw [← q.kept_same h]
      simp only [K, Den.settle_rows]
      cases d.ready fs
      · simp [Den.keysOf]
      · simp [d]
    refine ⟨ch.early (fun _ => .pick t) (fun j => n j - K) sh (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), ?_⟩
    have ha : winRun w f (ch.early (fun _ => .pick t) (fun j => n j - K) sh (ch.setKid 0 c)) s = winRun w f ch s := rfl
    simp only [Rel.den, Den.window, ha]
    simp only [Choice.early, Choice.kid, Choice.here, Choice.setKid_self, Den.settle_late hl]
    have : (fun j => (Den.keysOf (rowOf (exprsOf w.env out part)) (d.settle (d.ready fs) (.pick t)).rows).length +
      (n j - K)) = n := funext fun j => place_of hK j
    simp only [d, fs] at this
    rw [this]
  | @unnest e o q ch s out t _ ih =>
    obtain ⟨c, h, hl⟩ := ih
    refine ⟨ch.early (fun _ => .pick t) id default (ch.setKid 0 c), Choice.early_same (Choice.setKid_same h), ?_⟩
    simp only [Rel.den, Den.unnest, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, Den.settle_late hl, Den.unnestCells_elements]
  | @union l r ch s out t t' _ _ ihl ihr =>
    obtain ⟨c, h, hl⟩ := ihl
    obtain ⟨c', h', hl'⟩ := ihr
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early fun i => if i = 0 then c else if i = 1 then c' else ch.kid i,
      Choice.early_same fun i => ?_, ?_⟩
    · split
      · rename_i e; subst e; exact h
      · split
        · rename_i e; subst e; exact h'
        · exact .refl _
    · show (l.den w db c _ out).late ++ (r.den w db c' _ out).late = _
      rw [hl, hl']
  | @distinct q ch s out t _ ih =>
    obtain ⟨c, h, hl⟩ := ih
    refine ⟨ch.early (fun _ => .pick t.eraseDups) id default (ch.setKid 0 c), Choice.early_same (Choice.setKid_same h), ?_⟩
    simp only [Rel.den, Den.distinct, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, hl]
    exact Part.pick_run (List.Sublist.refl _)
  | @limit order m q ch s out t t' _ hs ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← q.kept_same h, ← Den.ready_core (q.den_core h.symm (s.at 0) out)] at hs
    refine ⟨ch.early (fun i => if i = 0 then .pick t' else .pick t) id
      default (ch.setKid 0 c), Choice.early_same (Choice.setKid_same h), ?_⟩
    simp only [Rel.den, Den.limit, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, ↓reduceIte, Nat.one_ne_zero]
    generalize Den.ready _ _ = b at hs ⊢
    refine Part.pick_run ?_
    rw [Den.settle_late hl]
    cases b
    · exact hs.trans (List.sublist_append_right _ _)
    · exact hs
  | @apply k m sub q ch s out t n _ hn ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← q.kept_same h] at hn
    obtain ⟨place, hp⟩ := Den.append_late hl hn (fun i c => Den.subVal k (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
      (fun i c => Den.subMore k (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
    exact ⟨ch.early (fun _ => .pick t) place default (ch.setKid 0 c), Choice.early_same (Choice.setKid_same h), hp⟩
  | @call f consts args q ch s out t n _ hn ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← q.kept_same h] at hn
    obtain ⟨place, hp⟩ := Den.append_late hl hn (callAt w f consts (exprsOf w.env out args) s) (fun _ _ => [])
    exact ⟨ch.early (fun _ => .pick t) place default (ch.setKid 0 c), Choice.early_same (Choice.setKid_same h), hp⟩
  | @rowwise f consts is m q ch s out t n _ hn ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← q.kept_same h] at hn
    let m := (q.kept w db c (s.at 0) out).length
    refine ⟨ch.early ch.here.part (fun j => n (j - m) - m) default (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), ?_⟩
    simp only [Rel.den, Den.rowwise, Choice.early, Choice.kid, Choice.here, Choice.setKid_self, hl]
    rw [List.zipIdx_eq_map_add (i := (q.kept w db c (s.at 0) out).length), List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun x _ => ?_)
    simp only [m, Nat.add_sub_cancel_left, place_of hn]
  | @table f consts q ch s out t rows n _ hr hne hn ih =>
    obtain ⟨c, h, hl⟩ := ih
    refine ⟨ch.early (fun _ => .pick t) (fun _ => n - 1) default (ch.setKid 0 c), Choice.early_same (Choice.setKid_same h), ?_⟩
    have ha : tableRun w f consts (ch.early (fun _ => .pick t) (fun _ => n - 1) default (ch.setKid 0 c)) s =
      tableRun w f consts ch s := rfl
    simp only [Rel.den, Den.table, ha]
    simp only [Choice.early, Choice.kid, Choice.here, Choice.setKid_self, hl, hr]
    cases rows with
    | nil => exact absurd rfl hne
    | cons r rs => simp only [Nat.add_sub_cancel' hn]

/-! ### Rows expressions meet -/

namespace Den

theorem mem_reach {d : Den} {c : Cells} : c ∈ d.reach ↔ (∃ r ∈ d.rows, r.full = c) ∨ c ∈ d.late ∨ c ∈ d.lone := by
  simp only [reach, List.mem_append, List.mem_map, or_assoc]

theorem settle_reach {b : Bool} {p : Part} {d : Den} {c : Cells} (h : c ∈ d.reach) : c ∈ (d.settle b p).reach := by
  cases b
  · refine mem_reach.2 (.inr (.inr ?_))
    simp only [settle, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
    simpa only [reach, List.mem_append, List.mem_map] using h
  · exact h

theorem filter_reach {p : CellFn} {part : Nat → Part} {d : Den} {c : Cells} (h : c ∈ d.reach) :
    c ∈ (d.filter p part).reach := by
  rcases mem_reach.1 (settle_reach (b := d.ready [p]) (p := part 1) h) with ⟨r, hr, rfl⟩ | h | h
  · cases ht : (p r.full).val.isTrue
    · refine mem_reach.2 (.inr (.inr ?_))
      simp only [filter, List.mem_append]
      exact .inl (.inl (List.mem_map_of_mem (List.mem_filter.2 ⟨hr, by simp [ht]⟩)))
    · exact mem_reach.2 (.inl ⟨r, List.mem_filter.2 ⟨hr, ht⟩, rfl⟩)
  · refine mem_reach.2 (.inr (.inr ?_)); simp only [filter, List.mem_append]; exact .inl (.inr h)
  · refine mem_reach.2 (.inr (.inr ?_)); simp only [filter, List.mem_append]; exact .inr h

theorem limit_reach {order : List CellFn} {dirs : List Dir} {n : Span} {sh : Shuffle Row} {part : Nat → Part} {d : Den}
    {c : Cells} (h : c ∈ d.reach) : c ∈ (limit order dirs n sh part d).reach := by
  rcases mem_reach.1 (settle_reach (b := d.ready order) (p := part 1) h) with ⟨r, hr, rfl⟩ | h | h
  · have hr : r ∈ sorted (rowOf order) dirs sh (d.settle (d.ready order) (part 1)).rows :=
      ((sortBy_perm _ _).trans (sh.perm _)).mem_iff.2 hr
    rcases n.mem_or hr with hr | hr
    · exact mem_reach.2 (.inl ⟨r, hr, rfl⟩)
    · refine mem_reach.2 (.inr (.inr ?_))
      simp only [limit, List.mem_append]
      exact .inl (.inl (List.mem_map_of_mem hr))
  · refine mem_reach.2 (.inr (.inr ?_)); simp only [limit, List.mem_append]; exact .inl (.inr h)
  · refine mem_reach.2 (.inr (.inr ?_)); simp only [limit, List.mem_append]; exact .inr h

theorem distinct_reach {part : Part} {d : Den} {c : Cells} (h : c ∈ d.reach) : c ∈ (distinct part d).reach := by
  rcases mem_reach.1 h with ⟨r, hr, rfl⟩ | h | h
  · exact mem_reach.2 (.inl ⟨r, List.mem_eraseDups.2 hr, rfl⟩)
  · exact mem_reach.2 (.inr (.inr (List.mem_append_left _ h)))
  · exact mem_reach.2 (.inr (.inr (List.mem_append_right _ h)))

theorem cellsOf_full {fs : List CellFn} {r : Row} (h : rowOk fs r = true) : cellsOf fs r.full = (rowOf fs r).full := by
  simp only [cellsOf, rowOf, Row.full, List.map_map]
  refine List.map_congr_left fun f hf => ?_
  simp [EDen.cell, show (f (List.map some r)).ok = true from List.all_eq_true.1 h f hf]

theorem project_reach {fs : List CellFn} {part : Nat → Part} {d : Den} {c : Cells} (h : c ∈ d.reach) :
    cellsOf fs c ∈ (d.project fs part).reach := by
  rcases mem_reach.1 (settle_reach (b := d.ready fs) (p := part 1) h) with ⟨r, hr, rfl⟩ | h | h
  · refine mem_reach.2 (.inl ⟨rowOf fs r, List.mem_map_of_mem hr, ?_⟩)
    rw [settle_rows] at hr
    cases hb : d.ready fs
    · simp [hb] at hr
    · simp only [hb, ↓reduceIte] at hr
      simp only [ready, Bool.and_eq_true, List.all_eq_true] at hb
      exact (cellsOf_full (hb.2 r hr)).symm
  · exact mem_reach.2 (.inr (.inl (List.mem_map_of_mem h)))
  · exact mem_reach.2 (.inr (.inr (List.mem_map_of_mem h)))

theorem lone_reach {d : Den} {c : Cells} (h : c ∈ d.lone) : c ∈ d.reach := mem_reach.2 (.inr (.inr h))

/-- A row computed early with a chosen number `i`. -/
theorem append_lone {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part} {d : Den} {c : Cells}
    {i : Nat} (h : c ∈ d.reach) (hi : d.rows.length ≤ i) {v : Cell} (hv : v ∈ (one i c).cell :: more i c) :
    c ++ [v] ∈ (append one more part (fun _ => i - d.rows.length) d).reach := by
  refine lone_reach ?_
  simp only [append, List.mem_append]
  refine .inl (.inl ?_)
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1
    (settle_reach (b := d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) (p := part 1) h)
  refine List.mem_flatMap.2 ⟨(c, j), List.mk_mem_zipIdx_iff_getElem?.2 (by simp [hj, he]), ?_⟩
  simp only [Nat.add_sub_cancel' hi]
  exact List.mem_map_of_mem hv

theorem apply_reach {k : SubKind} {n : Nat} {sub : Nat → Cells → Den} {gone : Nat → Cells → List Cell} {part : Nat → Part} {place : Nat → Nat}
    {d : Den} {c : Cells}
    (h : c ∈ (append (fun i c => subVal k (sub (i + 1) c)) (fun i c => subMore k (sub (i + 1) c) ++ gone (i + 1) c) part place d).reach) :
    c ∈ (apply k n sub gone part place d).reach := by
  rcases mem_reach.1 h with h | h | h
  · exact mem_reach.2 (.inl h)
  · exact mem_reach.2 (.inr (.inl h))
  · exact lone_reach (List.mem_append_left _ h)

theorem unnest_reach {e : CellFn} {o gone : Bool} {part : Nat → Part} {d : Den} {c x : Cells} (h : c ∈ d.reach) (hx : x ∈ unnestCells e o c) :
    x ∈ (unnest e o gone part d).reach := by
  have h := settle_reach (b := d.ready [e]) (p := part 1) h
  rcases mem_reach.1 h with ⟨r, hr, rfl⟩ | h | h
  · refine mem_reach.2 (.inl ?_)
    unfold unnestCells at hx
    split at hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      refine ⟨r ++ y, List.mem_flatMap.2 ⟨r, hr, ?_⟩, by simp [Row.full]⟩
      unfold unnestRow
      unfold leftRows at hy ⊢
      split at hy
      · rename_i he; simp only [he, ↓reduceIte]; simpa using hy
      · rename_i he; simp only [he]; simpa using hy
    · cases hx
  · refine lone_reach ?_
    simp only [unnest, List.mem_append]
    exact .inl (.inl (List.mem_flatMap.2 ⟨c, List.mem_append_left _ h, hx⟩))
  · refine lone_reach ?_
    simp only [unnest, List.mem_append]
    exact .inl (.inl (List.mem_flatMap.2 ⟨c, List.mem_append_right _ h, hx⟩))

theorem append_before {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part} {place : Nat → Nat}
    {d : Den} {c : Cells} (h : c ∈ d.reach) : c ++ absent 1 ∈ (append one more part place d).reach := by
  refine lone_reach ?_
  simp only [append, List.mem_append]
  exact .inr (List.mem_map_of_mem (settle_reach h))

end Den

/-- Choices for two inputs. -/
theorem Choice.two_same {ch c c' : Choice} {i j : Nat} (h : (ch.kid i).Same c) (h' : (ch.kid j).Same c') :
    ∀ l, (ch.kid l).Same (if l = i then c else if l = j then c' else ch.kid l) := by
  intro l
  split
  · rename_i e; subst e; exact h
  · split
    · rename_i e; subst e; exact h'
    · exact .refl _

/-- The rows of the inputs, for choices of their own, are there together for one series of choices. -/
theorem Rel.gather {q : Rel} {ch : Choice} {s : Site} {xs : Nat → Option Cells} {P : Rel × Nat × Site → Cells → Choice → Prop}
    (h : ∀ x ∈ q.inputs s, ∀ a, xs x.2.1 = some a → ∃ c, (ch.kid x.2.1).Same c ∧ P x a c) :
    ∃ ch', ch.Same ch' ∧ ∀ x ∈ q.inputs s, ∀ a, xs x.2.1 = some a → P x a (ch'.kid x.2.1) := by
  have pick : ∀ x ∈ q.inputs s, ∃ c, (ch.kid x.2.1).Same c ∧ ∀ a, xs x.2.1 = some a → P x a c := fun x hx => by
    cases hc : xs x.2.1 with
    | none => exact ⟨_, .refl _, nofun⟩
    | some a => obtain ⟨c, h1, h2⟩ := h x hx a hc; exact ⟨c, h1, fun b hb => by cases hb; exact h2⟩
  have none : q.inputs s = [] → ∃ ch', ch.Same ch' ∧ ∀ x ∈ q.inputs s, ∀ a, xs x.2.1 = some a → P x a (ch'.kid x.2.1) := fun e =>
    ⟨ch, .refl _, by rw [e]; exact nofun⟩
  have one : ∀ q' s', q.inputs s = [(q', 0, s')] →
      ∃ ch', ch.Same ch' ∧ ∀ x ∈ q.inputs s, ∀ a, xs x.2.1 = some a → P x a (ch'.kid x.2.1) := fun q' s' e => by
    obtain ⟨c, h1, h2⟩ := pick (q', 0, s') (by rw [e]; exact List.mem_cons_self)
    obtain ⟨ch', h3, h4, -⟩ := Choice.with_kid h1
    refine ⟨ch', h3, fun x hx => ?_⟩
    rw [e] at hx; cases List.mem_singleton.1 hx; rw [h4]; exact h2
  have two : ∀ l r s₀ s₁, q.inputs s = [(l, 0, s₀), (r, 1, s₁)] →
      ∃ ch', ch.Same ch' ∧ ∀ x ∈ q.inputs s, ∀ a, xs x.2.1 = some a → P x a (ch'.kid x.2.1) := fun l r s₀ s₁ e => by
    obtain ⟨c, h1, h2⟩ := pick (l, 0, s₀) (by rw [e]; simp)
    obtain ⟨c', h1', h2'⟩ := pick (r, 1, s₁) (by rw [e]; simp)
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early fun i => if i = 0 then c else if i = 1 then c' else ch.kid i,
      Choice.early_same (Choice.two_same h1 h1'), fun x hx => ?_⟩
    rw [e] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h2
    · cases List.mem_singleton.1 hx; exact h2'
  cases q
  case scan | values => exact none rfl
  case join | union => exact two _ _ _ _ rfl
  all_goals exact one _ _ rfl

/-- **Every row an operator hands on is one the model knows**, for every operator: from any rows the inputs can deliver, no condition asked.

**入力が渡しうるどの行の組に対しても、演算が上の式に渡しうる行は、形式モデルが「式が評価されうる行」に数える。どの演算でも同じである。** -/
theorem Rel.passes_reach {q : Rel} {ch : Choice} {s : Site} {out c : Cells} {xs : Nat → Option Cells}
    (h : ∀ x ∈ q.inputs s, ∀ a, xs x.2.1 = some a → a ∈ (x.1.den w db (ch.kid x.2.1) x.2.2 out).reach) (hc : c ∈ q.passes w.env out xs) :
    c ∈ (q.den w db ch s out).reach := by
  cases q
  case scan | values | table | recur => cases hc
  case join k wl wr on l r =>
    have hl := h (l, 0, s.left k) (by simp [Rel.inputs])
    have hr := h (r, 1, s.right k) (by simp [Rel.inputs])
    refine Den.lone_reach ?_
    simp only [Rel.den, Den.join]
    refine List.mem_append_left _ ?_
    simp only [Den.onCells, List.mem_append]
    simp only [Rel.passes, Rel.combine] at hc
    split at hc
    · cases List.mem_singleton.1 hc; rename_i a b ha hb
      exact .inl (.inl (List.mem_flatMap.2 ⟨a, Den.settle_reach (hl a ha), List.mem_map_of_mem (Den.settle_reach (hr b hb))⟩))
    · cases List.mem_singleton.1 hc; rename_i a ha _
      exact .inl (.inr (List.mem_map_of_mem (f := (· ++ absent wr)) (Den.settle_reach (hl a ha))))
    · cases List.mem_singleton.1 hc; rename_i b _ hb
      exact .inr (List.mem_map_of_mem (f := (absent wl ++ ·)) (Den.settle_reach (hr b hb)))
    · cases hc
  case union l r =>
    rcases List.mem_append.1 hc with hc | hc
    · have := Den.mem_reach.1 (h (l, 0, s.at 0) (by simp [Rel.inputs]) c (Option.mem_toList.1 hc))
      simp only [Rel.den, Den.mem_reach, Den.union, List.mem_append]
      rcases this with ⟨r, hr, e⟩ | h | h
      · exact .inl ⟨r, .inl hr, e⟩
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr (.inl h))
    · have := Den.mem_reach.1 (h (r, 1, s.at 1) (by simp [Rel.inputs]) c (Option.mem_toList.1 hc))
      simp only [Rel.den, Den.mem_reach, Den.union, List.mem_append]
      rcases this with ⟨r, hr, e⟩ | h | h
      · exact .inl ⟨r, .inr hr, e⟩
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inr h))
  case filter p q => exact Den.filter_reach (h (q, 0, s.under p.drops) (by simp [Rel.inputs]) c (Option.mem_toList.1 hc))
  case distinct q => exact Den.distinct_reach (h (q, 0, s.at 0) (by simp [Rel.inputs]) c (Option.mem_toList.1 hc))
  case limit order n q => exact Den.limit_reach (h (q, 0, s.at 0) (by simp [Rel.inputs]) c (Option.mem_toList.1 hc))
  case unnest e o q =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    have ha := h (q, 0, (s.at 0).under (!o)) (by simp [Rel.inputs]) a (Option.mem_toList.1 ha)
    refine Den.lone_reach ?_
    simp only [Rel.den, Den.unnest, List.mem_append]
    exact .inl (.inr (List.mem_map_of_mem (f := (· ++ absent 2)) (Den.settle_reach ha)))
  all_goals
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    have ha := h (_, 0, s.at 0) (by simp only [Rel.inputs, List.mem_singleton]; rfl) a (Option.mem_toList.1 ha)
  case project es q => exact Den.project_reach ha
  case agg keys aggs q =>
    refine Den.lone_reach ?_
    simp only [Rel.den, Den.agg, List.mem_append]
    refine .inr (List.mem_map.2 ⟨_, Den.settle_reach ha, ?_⟩)
    simp [aggSpec]
  case window part order f args q =>
    refine Den.lone_reach ?_
    simp only [Rel.den, Den.window, List.mem_append]
    exact .inr (List.mem_map_of_mem (f := (· ++ absent 1)) (Den.settle_reach ha))
  case apply k n sub q => exact Den.apply_reach (Den.append_before ha)
  case call f consts args q _ =>
    exact Den.append_before (one := callAt w f consts (exprsOf w.env out args) s) (more := fun _ _ => []) ha
  case rowwise f consts is n q _ =>
    refine Den.lone_reach ?_
    simp only [Rel.den, Den.rowwise, List.mem_append]
    exact .inr (List.mem_map_of_mem (f := (· ++ absent n)) ha)

/-- **Every row of the reference is one of the core**, for some choices that give the same result. -/
theorem Rel.meets_reach {q : Rel} {ch : Choice} {s : Site} {out c : Cells} (h : q.Meets w db ch s out c) :
    ∃ ch', ch.Same ch' ∧ c ∈ (q.den w db ch' s out).reach := by
  induction h with
  | kept hr => exact ⟨_, .refl _, Den.rows_reach hr⟩
  | early he hc =>
    obtain ⟨c, h, hl⟩ := Rel.early_late he
    exact ⟨c, h, Den.mem_reach.2 (.inr (.inl (hl ▸ hc)))⟩
  | any _ hc ih =>
    obtain ⟨ch', h, ha⟩ := Rel.gather (P := fun x a c => a ∈ (x.1.den w db c x.2.2 _).reach) ih
    exact ⟨ch', h, Rel.passes_reach ha hc⟩
  | @filledLeft k wl wr on l r ch s out a hk _ hp ih =>
    obtain ⟨c, h, hl⟩ := ih
    obtain ⟨ch', hs, hc, ho⟩ := Choice.with_kid h
    refine ⟨ch', hs, Den.lone_reach ?_⟩
    simp only [Rel.den, Den.join, Den.padded, List.mem_append, hk, ↓reduceIte]
    refine .inr (.inl ?_)
    rw [← nulls_full] at hp ⊢
    refine List.mem_map_of_mem (f := (· ++ (nulls wr).full)) (List.mem_filter.2 ⟨Den.settle_reach (hc ▸ hl), ?_⟩)
    simp only [Bool.or_eq_true, Den.unmatched_iff, ho 1 (by decide), or_assoc]
    exact hp
  | @filledRight k wl wr on l r ch s out a hk _ hp ih =>
    obtain ⟨c, h, hl⟩ := ih
    obtain ⟨ch', hs, hc, ho⟩ := Choice.with_kid h
    refine ⟨ch', hs, Den.lone_reach ?_⟩
    simp only [Rel.den, Den.join, Den.padded, List.mem_append, hk, ↓reduceIte]
    refine .inr (.inr ?_)
    rw [← nulls_full] at hp ⊢
    refine List.mem_map_of_mem (f := ((nulls wl).full ++ ·)) (List.mem_filter.2 ⟨Den.settle_reach (hc ▸ hl), ?_⟩)
    simp only [Bool.or_eq_true, Den.unmatched_iff, ho 0 (by decide), or_assoc]
    exact hp
  | @elements e o q ch s out y x _ hx ih =>
    obtain ⟨c, h, hl⟩ := ih
    obtain ⟨ch', hs, hc, -⟩ := Choice.with_kid h
    refine ⟨ch', hs, ?_⟩
    rw [← Den.unnestCells_elements] at hx
    simp only [Rel.den]
    exact Den.unnest_reach (hc ▸ hl) hx
  | @emptied e q ch s out y ha _ ih =>
    obtain ⟨c, h, hl⟩ := ih
    obtain ⟨ch', hs, hc, -⟩ := Choice.with_kid h
    refine ⟨ch', hs, Den.lone_reach ?_⟩
    simp only [Rel.den, Den.unnest, ha, Bool.and_self, ↓reduceIte, List.mem_append]
    exact .inr (List.mem_map_of_mem (f := (· ++ (nulls 2).full)) (Den.settle_reach (hc ▸ hl)))
  | @gone k m sub q ch s out x i _ hi hg hv hf ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← q.kept_same h] at hi
    refine ⟨ch.early ch.here.part (fun _ => i - (q.kept w db c (s.at 0) out).length) ch.here.early (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), Den.apply_reach (Den.append_lone hl hi (List.mem_cons_of_mem _ (List.mem_append_right _ ?_)))⟩
    have hg : ((((s.at 1).at (i + 1)).above || sub.dropsIn) && !sub.ofVariable && sub.finds x) = true := by simpa [hv, hf] using hg
    simp only [subGone, hg, ↓reduceIte, List.mem_singleton]
    simp only [Choice.early, Choice.kid, Choice.setKid, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    generalize sub.hollow w _ _ _ = rows
    cases k <;> cases rows <;> rfl
  | @value k m sub q ch s out x i _ hi ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← q.kept_same h] at hi
    exact ⟨ch.early ch.here.part (fun _ => i - (q.kept w db c (s.at 0) out).length) ch.here.early (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), Den.apply_reach (Den.append_lone hl hi List.mem_cons_self)⟩
  | @called f consts args q ch s out x i _ hi ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← q.kept_same h] at hi
    exact ⟨ch.early ch.here.part (fun _ => i - (q.kept w db c (s.at 0) out).length) ch.here.early (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), Den.append_lone (one := callAt w f consts (exprsOf w.env out args) s)
        (more := fun _ _ => []) hl hi List.mem_cons_self⟩
  | @rowwise f consts is m q ch s out y i x _ hi hx ih =>
    obtain ⟨c, h, hl⟩ := ih
    rw [← q.kept_same h] at hi
    refine ⟨ch.early ch.here.part (fun _ => i - (q.kept w db c (s.at 0) out).length) ch.here.early (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), Den.lone_reach ?_⟩
    simp only [Rel.den, Den.rowwise, List.mem_append]
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hl
    refine .inl (List.mem_flatMap.2 ⟨(y, j), List.mk_mem_zipIdx_iff_getElem?.2 (by
      simp only [Choice.early, Choice.kid, Choice.setKid_self]; simp [hj, he]), ?_⟩)
    simp only [Choice.early, Choice.kid, Choice.here, Choice.setKid_self]
    rw [Nat.add_sub_cancel' hi]
    exact hx
  | @element m sub q ch s out y i x _ hi _ ih ih' =>
    obtain ⟨c, h, hl⟩ := ih
    obtain ⟨c', h', hl'⟩ := ih'
    rw [← q.kept_same h] at hi
    refine ⟨ch.early ch.here.part (fun _ => i - (q.kept w db c (s.at 0) out).length) ch.here.early
      fun j => if j = 0 then c else if j = i + 1 + 1 then c' else ch.kid j, Choice.early_same fun j => ?_,
      Den.apply_reach (Den.append_lone hl hi (List.mem_cons_of_mem _ (List.mem_append_left _ ?_)))⟩
    · split
      · rename_i e; subst e; exact h
      · split
        · rename_i e; subst e; exact h'
        · exact .refl _
    · simp only [Den.subMore, List.mem_map]
      refine ⟨x, ?_, rfl⟩
      simp only [Choice.early, Choice.kid, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      exact hl'
  | @alone m sub q ch s out x _ ih =>
    obtain ⟨c, h, hl⟩ := ih
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early (ch.setKid 1 c), Choice.early_same (Choice.setKid_same h),
      Den.lone_reach ?_⟩
    simp only [Rel.den, Den.apply, List.mem_append]
    refine .inr (List.mem_map_of_mem (f := fun v => absent m ++ [v]) ?_)
    exact List.mem_map_of_mem (f := fun c : Cells => c.headD none) hl

/-! ### Errors -/

namespace Den

/-- An operator with one input has its errors, and those of its expressions on every row they
may be evaluated on. -/
theorem reads_errs {fs : List CellFn} {d : Den} {f : CellFn} {c : Cells} (hf : f ∈ fs) (hc : c ∈ d.reach)
    (he : (f c).errs ≠ []) : errsOn fs d.reach ≠ [] := fun h => he (errsOn_nil.1 h c hc f hf)

theorem append_errs {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part} {d : Den} {c : Cells}
    {i : Nat} (h : c ∈ d.reach) (hi : d.rows.length ≤ i) (he : (one i c).errs ≠ []) :
    (append one more part (fun _ => i - d.rows.length) d).errs ≠ [] := by
  intro hn
  simp only [append, List.append_eq_nil_iff] at hn
  obtain ⟨j, hj, hc⟩ := List.mem_iff_getElem.1
    (settle_reach (b := d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) (p := part 1) h)
  have := List.flatMap_eq_nil_iff.1 hn.2 (c, j) (List.mk_mem_zipIdx_iff_getElem?.2 (by simp [hj, hc]))
  simp only [Nat.add_sub_cancel' hi] at this
  exact he this

theorem append_kept_errs {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part}
    {place : Nat → Nat} {d : Den} {x : Row × Nat} (h : x ∈ d.rows.zipIdx) (he : (one x.2 x.1.full).errs ≠ []) :
    (append one more part place d).errs ≠ [] := by
  intro hn
  simp only [append, List.append_eq_nil_iff] at hn
  exact he (List.flatMap_eq_nil_iff.1 hn.1.2 x h)

end Den

theorem exprsOf_mem {e : Expr} {es : List Expr} {env : Env} {out : Cells} (h : e ∈ es) :
    (fun c => e.eval env out c) ∈ exprsOf env out es := List.mem_map_of_mem (f := fun (e : Expr) c => e.eval env out c) h

theorem aggSpec_args {aggs : List AggCall} {ch : Choice} {s : Site} {out : Cells} :
    (aggSpec w aggs ch s out).args = exprsOf w.env out (aggs.flatMap (·.args)) := by
  unfold aggSpec Den.AggSpec.args exprsOf
  rw [List.flatMap_map, List.map_flatMap]
  conv => rhs; rw [← List.zipIdx_map_fst 0 aggs, List.flatMap_map]

theorem Rel.errs_input {q q' : Rel} {i : Nat} {s s' : Site} {ch : Choice} {out : Cells} (h : (q', i, s') ∈ q.inputs s)
    (he : (q'.den w db (ch.kid i) s' out).errs ≠ []) : (q.den w db ch s out).errs ≠ [] := by
  intro hn
  cases q <;> simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  all_goals first
    | (obtain ⟨rfl, rfl, rfl⟩ := h
       refine he ?_
       simp only [Rel.den, Den.filter, Den.project, Den.agg, Den.window, Den.unnest, Den.distinct, Den.limit, Den.apply,
         Den.append, Den.call, Den.rowwise, Den.table, Den.recur, Den.turn_errs, Den.settle_errs, List.append_eq_nil_iff] at hn
       simp only [hn])
    | (rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
       (refine he ?_
        simp only [Rel.den, Den.join, Den.union, List.append_eq_nil_iff] at hn
        simp only [hn]))

theorem Rel.errs_reads {q q' : Rel} {i : Nat} {s s' : Site} {ch : Choice} {out c : Cells} {e : Expr}
    (h : (q', i, s') ∈ q.inputs s) (hr : e ∈ q.reads) (hc : c ∈ (q'.den w db (ch.kid i) s' out).reach)
    (he : (e.eval w.env out c).errs ≠ []) : (q.den w db ch s out).errs ≠ [] := by
  intro hn
  cases q <;> simp only [Rel.reads, List.not_mem_nil] at hr <;>
    simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;>
    simp only [Rel.den, Den.filter, Den.project, Den.agg, Den.window, Den.unnest, Den.limit, Den.call,
      aggSpec_args, List.append_eq_nil_iff] at hn
  · exact Den.reads_errs (List.mem_singleton.2 rfl) hc (by simpa [List.mem_singleton.1 hr] using he) hn.2
  · exact Den.reads_errs (exprsOf_mem hr) hc he hn.2
  · refine Den.reads_errs (f := fun c => e.eval w.env out c) ?_ hc he hn.1.1.2
    simp only [exprsOf, ← List.map_append]; exact exprsOf_mem hr
  · refine Den.reads_errs (f := fun c => e.eval w.env out c) ?_ hc he hn.1.1.2
    simp only [exprsOf, ← List.map_append]; exact exprsOf_mem hr
  · exact Den.reads_errs (List.mem_singleton.2 rfl) hc (by simpa [List.mem_singleton.1 hr] using he) hn.2
  · exact Den.reads_errs (exprsOf_mem hr) hc he hn.2
  · exact Den.reads_errs (exprsOf_mem hr) hc he hn.2

theorem Den.join_errs {k : JoinKind} {wl wr : Nat} {on : CellFn} {gl gr : Bool} {part : Nat → Part} {j : Bool} {l r : Den} {c : Cells}
    (hc : c ∈ onCells wl wr l.reach r.reach) (he : (on c).errs ≠ []) : (join k wl wr on gl gr part j l r).errs ≠ [] := by
  intro hn
  simp only [join, List.append_eq_nil_iff] at hn
  exact he (errsOn_nil.1 hn.2 c hc on (List.mem_singleton.2 rfl))

theorem Den.apply_errs {k : SubKind} {n : Nat} {sub : Nat → Cells → Den} {gone : Nat → Cells → List Cell} {part : Nat → Part}
    {place : Nat → Nat} {d : Den}
    (h : (append (fun i c => subVal k (sub (i + 1) c)) (fun i c => subMore k (sub (i + 1) c) ++ gone (i + 1) c) part place d).errs ≠ []) :
    (apply k n sub gone part place d).errs ≠ [] := fun hn => h (List.append_eq_nil_iff.1 hn).1

theorem Den.subVal_errs {k : SubKind} {s : Den} (h : s.errs ≠ []) : (subVal k s).errs ≠ [] := by
  unfold subVal
  cases s.ok
  · exact h
  · cases k
    · exact h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [h]

theorem Den.manyRows_errs {s : Den} (ho : s.ok = true) (h : 2 ≤ s.rows.length) : (subVal .scalar s).errs ≠ [] := by
  unfold subVal
  simp only [ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i e; simp [e] at h
  · rename_i e; simp [e] at h
  · simp

/-- 題名: 演算の入力で式が評価されうると形式モデルが数える行の、どの組の上で式がエラーになっても、形式モデルはその演算の失敗を許す

**Any expression of an operator on any combination of the rows the model counts as possible in its inputs**: if it can fail there, the operator can.
This is a statement about the model alone; a condition of the operator, of a join or of anything below protects nothing. It says nothing of operators
without expressions of their own (`Rel.exprs`).

**どの演算のどの式についても、入力の「式が評価されうる行」の組のどれかの上でエラーになるなら、形式モデルは、その演算の失敗を許す。結合の順序や、条件が落とす行か
どうかは、問わない。**

述べていないこと: 形式モデルが数える行のほかに、エンジンが式を評価する行が無いこと。

変数:
* `w` — 外部の関数の答え
* `db` — 入力データ
* `q` — 演算
* `ch` — エンジンの選択
* `s` — 実行計画の中の場所
* `out` — 外側の行
* `c` — 式が評価される行
* `xs` — 入力ごとの行
* `e` — 演算の式 -/
theorem Rel.combine_errs {q : Rel} {ch : Choice} {s : Site} {out c : Cells} {xs : Nat → Option Cells} {e : Expr}
    (h : ∀ x ∈ q.inputs s, ∀ a, xs x.2.1 = some a → a ∈ (x.1.den w db (ch.kid x.2.1) x.2.2 out).reach) (hc : c ∈ q.combine xs)
    (hr : e ∈ q.exprs) (he : (e.eval w.env out c).errs ≠ []) : (q.den w db ch s out).errs ≠ [] := by
  cases q
  case join k wl wr on l r =>
    cases List.mem_singleton.1 hr
    have hl := h (l, 0, s.left k) (by simp [Rel.inputs])
    have hr := h (r, 1, s.right k) (by simp [Rel.inputs])
    refine Den.join_errs (c := c) ?_ he
    simp only [Den.onCells, List.mem_append]
    simp only [Rel.combine] at hc
    split at hc
    · cases List.mem_singleton.1 hc; rename_i a b ha hb
      exact .inl (.inl (List.mem_flatMap.2 ⟨a, hl a ha, List.mem_map_of_mem (hr b hb)⟩))
    · cases List.mem_singleton.1 hc; rename_i a ha _
      exact .inl (.inr (List.mem_map_of_mem (f := (· ++ absent wr)) (hl a ha)))
    · cases List.mem_singleton.1 hc; rename_i b _ hb
      exact .inr (List.mem_map_of_mem (f := (absent wl ++ ·)) (hr b hb))
    · cases hc
  case scan | values | union | distinct | apply | rowwise | table | recur => cases hr
  all_goals
    exact Rel.errs_reads (i := 0) (by simp only [Rel.inputs, List.mem_singleton]; rfl) (by exact hr)
      (h (_, 0, _) (by simp only [Rel.inputs, List.mem_singleton]) c (Option.mem_toList.1 hc)) he

/-- 題名: 基準となる記述（`Rel.Fault`）が挙げるどのエラーに対しても、形式モデルは実行の失敗を許す

**The core permits every fault of the reference**: if anything the reference lists meets an error, then a failure is permitted — for some choices of the engine
that give the same result.

**エンジンが結果のほかに計算しうるものを書き下した記述（`Rel.Fault`）のどのエラーに対しても、中核の意味論は実行の失敗を許す。**

述べていないこと: エンジンが、この記述の範囲を超えた計算をしないこと。わざと含めていないものは、このファイルの先頭に挙げる。 -/
theorem Rel.fault_permitted {q : Rel} {ch : Choice} {s : Site} {out : Cells} (h : q.Fault w db ch s out) :
    ∃ ch', ch.Same ch' ∧ (q.den w db ch' s out).errs ≠ [] := by
  induction h with
  | noTable hn => exact ⟨_, .refl _, by simp [Rel.den, hn]⟩
  | @input db q q' i s' ch s out hq _ ih =>
    obtain ⟨c, h, he⟩ := ih
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early (ch.setKid i c), Choice.early_same (Choice.setKid_same h),
      Rel.errs_input hq ?_⟩
    simpa only [Choice.early, Choice.kid, Choice.setKid_self] using he
  | expr hm hc hr he =>
    obtain ⟨ch', h, ha⟩ := Rel.gather (P := fun x a c => a ∈ (x.1.den w _ c x.2.2 _).reach) fun x hx a ha => Rel.meets_reach (hm x hx a ha)
    exact ⟨ch', h, Rel.combine_errs ha hc hr he⟩
  | @agg db keys aggs q ch s out x d hr hx hd he =>
    refine ⟨ch, .refl _, fun hn => he ?_⟩
    simp only [Rel.den, Den.agg, hr, Den.settle_true, Den.ready_ok hr, ↓reduceIte, List.append_eq_nil_iff] at hn
    exact List.flatMap_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 hn.1.2 _ (List.mem_map_of_mem hx)) d hd
  | @aggEarly db keys aggs q ch s out t g d n ht hn hg hd he =>
    obtain ⟨c, h, hl⟩ := Rel.early_late ht
    rw [← q.kept_same h] at hn
    let b := (q.den w db c (s.at 0) out).ready (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args)
    let K := (if ((q.den w db c (s.at 0) out).settle b (.pick t)).ok then (Den.keptGroups (exprsOf w.env out keys)
        ((q.den w db c (s.at 0) out).settle b (.pick t)).rows) else []).length
    have hK : K ≤ n := by
      refine Nat.le_trans ?_ hn
      simp only [K, Den.settle_ok, Den.settle_rows]
      cases b
      · simp
      · cases (q.den w db c (s.at 0) out).ok <;> simp
    refine ⟨ch.early (fun _ => .pick t) (fun _ => n - K) default (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), fun hn => he ?_⟩
    have ha : aggSpec w aggs (ch.early (fun _ => .pick t) (fun _ => n - K) default (ch.setKid 0 c)) s out =
      aggSpec w aggs ch s out := rfl
    simp only [Rel.den, Den.agg, ha, List.append_eq_nil_iff] at hn
    have hn := hn.2
    simp only [Choice.early, Choice.kid, Choice.here, Choice.setKid_self, Den.settle_late hl, List.length_map,
      List.length_zipIdx] at hn
    obtain ⟨j, hj, hc⟩ := List.mem_iff_getElem.1 hg
    have := List.flatMap_eq_nil_iff.1 hn _ (List.mem_map_of_mem
      (List.mk_mem_zipIdx_iff_getElem?.2 ((List.getElem?_eq_getElem hj).trans (congrArg some hc))))
    refine List.flatMap_eq_nil_iff.1 this d ?_
    show d ∈ (aggSpec w aggs ch s out).early (K + (n - K)) g.2
    rw [Nat.add_sub_cancel' hK]
    exact hd
  | @window db part order f args q ch s out x hr hx he =>
    refine ⟨ch, .refl _, fun hn => he ?_⟩
    simp only [Rel.den, Den.window, hr, Den.settle_true, List.append_eq_nil_iff] at hn
    exact List.flatMap_eq_nil_iff.1 hn.1.2 x hx
  | @windowEarly db part order f args q ch s out t x n sh ht hn hx he =>
    obtain ⟨c, h, hl⟩ := Rel.early_late ht
    rw [← q.kept_same h] at hn
    let b := (q.den w db c (s.at 0) out).ready
      (exprsOf w.env out part ++ exprsOf w.env out (order.map (·.1)) ++ exprsOf w.env out args)
    let K := (Den.keysOf (rowOf (exprsOf w.env out part)) ((q.den w db c (s.at 0) out).settle b (.pick t)).rows).length
    have hK : ∀ j, K ≤ n j := by
      intro j
      refine Nat.le_trans ?_ (hn j)
      simp only [K, Den.settle_rows]
      cases b <;> simp [Den.keysOf]
    refine ⟨ch.early (fun _ => .pick t) (fun j => n j - K) sh (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), fun hn => he ?_⟩
    have ha : winRun w f (ch.early (fun _ => .pick t) (fun j => n j - K) sh (ch.setKid 0 c)) s = winRun w f ch s := rfl
    simp only [Rel.den, Den.window, ha, List.append_eq_nil_iff] at hn
    have hn := hn.2
    simp only [Choice.early, Choice.kid, Choice.here, Choice.setKid_self, Den.settle_late hl] at hn
    have e : (fun j => K + (n j - K)) = n := funext fun j => place_of hK j
    rw [show (fun j => (Den.keysOf (rowOf (exprsOf w.env out part)) ((q.den w db c (s.at 0) out).settle
      ((q.den w db c (s.at 0) out).ready (exprsOf w.env out part ++ exprsOf w.env out (order.map (·.1)) ++
        exprsOf w.env out args)) (.pick t)).rows).length + (n j - K)) = n from e] at hn
    exact List.flatMap_eq_nil_iff.1 hn x hx
  | manyRows hx ho h2 =>
    exact ⟨_, .refl _, Den.apply_errs (Den.append_kept_errs hx (Den.manyRows_errs ho h2))⟩
  | @manyRowsEarly db m sub q ch s out x i hm hi ho h2 =>
    obtain ⟨c, h, hl⟩ := Rel.meets_reach hm
    rw [← q.kept_same h] at hi
    exact ⟨ch.early ch.here.part (fun _ => i - (q.kept w db c (s.at 0) out).length) ch.here.early (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), Den.apply_errs (Den.append_errs hl hi (Den.manyRows_errs ho h2))⟩
  | manyRowsAlone ho h2 =>
    refine ⟨_, .refl _, fun hn => Den.manyRows_errs ho h2 ?_⟩
    simp only [Rel.den, Den.apply, List.append_eq_nil_iff] at hn
    exact hn.2
  | @sub db k m sub q ch s out x hx _ ih =>
    obtain ⟨c, h, he⟩ := ih
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early (ch.setKid (x.2 + 1 + 1) c),
      Choice.early_same (Choice.setKid_same h), Den.apply_errs (Den.append_kept_errs (x := x) hx (Den.subVal_errs ?_))⟩
    simpa only [Choice.early, Choice.kid, Choice.setKid_self] using he
  | @subEarly db k m sub q ch s out x i hm hi _ ih =>
    obtain ⟨c, h, hl⟩ := Rel.meets_reach hm
    obtain ⟨c', h', he⟩ := ih
    rw [← q.kept_same h] at hi
    refine ⟨ch.early ch.here.part (fun _ => i - (q.kept w db c (s.at 0) out).length) ch.here.early
      fun l => if l = 0 then c else if l = i + 1 + 1 then c' else ch.kid l,
      Choice.early_same (Choice.two_same h h'), Den.apply_errs (Den.append_errs hl hi (Den.subVal_errs ?_))⟩
    simp only [Choice.early, Choice.kid, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    exact he
  | @subAlone db k m sub q ch s out _ ih =>
    obtain ⟨c, h, he⟩ := ih
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early (ch.setKid 1 c),
      Choice.early_same (Choice.setKid_same h), fun hn => he ?_⟩
    simp only [Rel.den, Den.apply, List.append_eq_nil_iff] at hn
    exact Classical.byContradiction fun h => Den.subVal_errs h hn.2
  | @call db f consts args q ch s out x hx he =>
    refine ⟨ch, .refl _, fun hn => ?_⟩
    simp only [Rel.den, Den.call, List.append_eq_nil_iff] at hn
    exact Den.append_kept_errs (one := callAt w f consts (exprsOf w.env out args) s) (more := fun _ _ => []) hx he hn.1
  | @callEarly db f consts args q ch s out x i hm hi he =>
    obtain ⟨c, h, hl⟩ := Rel.meets_reach hm
    rw [← q.kept_same h] at hi
    refine ⟨ch.early ch.here.part (fun _ => i - (q.kept w db c (s.at 0) out).length) ch.here.early (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), fun hn => ?_⟩
    simp only [Rel.den, Den.call, List.append_eq_nil_iff] at hn
    exact Den.append_errs (one := callAt w f consts (exprsOf w.env out args) s) (more := fun _ _ => []) hl hi he hn.1
  | rowwise hx he =>
    refine ⟨_, .refl _, fun hn => he ?_⟩
    simp only [Rel.den, Den.rowwise, List.append_eq_nil_iff] at hn
    exact List.flatMap_eq_nil_iff.1 hn.1.2 _ hx
  | @rowwiseEarly db f consts is m q ch s out x r i hm hr hi he =>
    obtain ⟨c, h, hl⟩ := Rel.meets_reach hm
    rw [← q.kept_same h] at hi
    refine ⟨ch.early ch.here.part (fun _ => i - (q.kept w db c (s.at 0) out).length) ch.here.early (ch.setKid 0 c),
      Choice.early_same (Choice.setKid_same h), fun hn => he ?_⟩
    simp only [Rel.den, Den.rowwise, List.append_eq_nil_iff] at hn
    have hn := hn.2
    simp only [Choice.early, Choice.kid, Choice.here, Choice.setKid_self] at hn
    obtain ⟨j, hj, hc⟩ := List.mem_iff_getElem.1 hl
    have := List.flatMap_eq_nil_iff.1 hn _ (List.mk_mem_zipIdx_iff_getElem?.2 ((List.getElem?_eq_getElem hj).trans (congrArg some hc)))
    simpa only [Den.rowwiseErrs, hr, Nat.add_sub_cancel' hi] using this
  | table ho he =>
    refine ⟨_, .refl _, fun hn => he ?_⟩
    simp only [Rel.den, Den.table, ho, ↓reduceIte, List.append_eq_nil_iff] at hn
    exact hn.1.2
  | @tableEarly db f consts q ch s out t rows n ht hr hne hn he =>
    obtain ⟨c, h, hl⟩ := Rel.early_late ht
    refine ⟨ch.early (fun _ => .pick t) (fun _ => n - 1) default (ch.setKid 0 c), Choice.early_same (Choice.setKid_same h),
      fun h0 => he ?_⟩
    have ha : tableRun w f consts (ch.early (fun _ => .pick t) (fun _ => n - 1) default (ch.setKid 0 c)) s =
      tableRun w f consts ch s := rfl
    simp only [Rel.den, Den.table, ha, List.append_eq_nil_iff] at h0
    have h0 := h0.2
    simp only [Choice.early, Choice.kid, Choice.here, Choice.setKid_self, hl, hr] at h0
    cases rows with
    | nil => exact absurd rfl hne
    | cons r rs => simpa only [Nat.add_sub_cancel' hn] using h0
  | @round db d b st ch s out i seen new ht hne hi _ ih =>
    obtain ⟨c, h, he⟩ := ih
    obtain ⟨ch', hs, hc, ho⟩ := Choice.with_kid h
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ he
    have ht' : Rel.Turns w db d b st ch' s out i seen new := ht.agree (by rw [ho 0 (Nat.succ_ne_zero i).symm]) fun k hk t => by
      rw [ho (k + 1) (by omega)]
    refine ⟨ch', hs, fun hn => ?_⟩
    have hm : e ∈ ((Rel.recur d b st).den w db ch' s out).errs := by
      rw [Rel.den]; rw [← hc] at he; exact Den.recur_errs_turn ht' hne hi he
    rw [hn] at hm; cases hm
  | @iterations db d b st ch s out i seen new ht hne hi hl =>
    refine ⟨ch, .refl _, fun hn => ?_⟩
    have hm : Err.iterations ∈ ((Rel.recur d b st).den w db ch s out).errs := by
      rw [Rel.den]; exact Den.recur_iterations ht hne hi hl
    rw [hn] at hm; cases hm

/-- **An established verification excludes every fault of the reference.**

**検証が成立したなら、結果のための計算でも、早く行う計算でも、基準となる記述のエラーは 1 つも起こらない。** -/
theorem Holds.no_fault {q : Rel} {post : Table → Prop} {node : String} (h : Holds w q db post node) (ch : Choice) :
    ¬ (q.push []).Fault w db ch (.top node) [] := fun hf =>
  let ⟨ch', _, he⟩ := Rel.fault_permitted hf
  h.noFailure ⟨ch', he⟩

end

end Flowtract.GoogleSql.Core
