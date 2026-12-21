import GModel.Expr
import GModel.Sort

/-!
# Relations: rows, success, possible errors, and the rows that may be evaluated

The meaning of a relational operator is `Den`:

* `rows` — the rows of the result when the evaluation succeeds (in some order; the order is
  never observable, see `Rel.Sem`);
* `ok` — there is a successful evaluation;
* `errs` — the errors the evaluation may give;
* `reach` — **the rows on which an expression above may be evaluated**. The product's rule
  (`Query.RowErr`, `Resolved.Scan.Spec`) says that an engine may evaluate a SELECT
  expression also on a row that a WHERE drops. With several operators on top of each other
  this freedom has to travel upwards; `reach` is what travels. A filter does not shrink it,
  a join gives all pairs, an aggregation gives its groups.

**Nondeterminism** is an oracle: `Choice` is an unknown permutation per place in the plan.
Every order-dependent operator (ROW_NUMBER with ties, LIMIT, ARRAY_AGG, ANY_VALUE) first
puts its input into the order the oracle names. For a fixed oracle everything here is a
function, which the kernel computes; the permitted outcomes are those of all oracles. A
proof therefore speaks about functions with an unknown `ch`, not about a relation.

Each operator is a function on `Den` (`Den.filter`, `Den.join`, …); the syntax `Rel` only
names them. An operator is added by one such function and one line in `Rel.den`.
-/

namespace GModel

/-- What the engine may choose: per place in the plan, in which order it sees some rows, and
the values of volatile functions (GENERATE_UUID, RAND): place, number of the row. -/
structure Choice where
  order : List Nat → List Row → List Row
  perm : ∀ p l, (order p l).Perm l
  fresh : List Nat → Nat → Val

/-- The oracle that changes nothing. -/
def Choice.id : Choice := ⟨fun _ l => l, fun _ _ => .refl _, fun _ n => .int n⟩

/-- The oracle that turns every order around. -/
def Choice.rev : Choice :=
  ⟨fun _ l => l.reverse, fun _ l => List.reverse_perm l, fun _ n => .int (-(n : Int))⟩

abbrev Database := String → Option Table

inductive JoinKind where
  | inner | left | full
  deriving DecidableEq, Repr

inductive Agg where
  | countStar
  | count (e : Expr)
  | sum (e : Expr)
  | min (e : Expr)
  | max (e : Expr)
  /-- A non-NULL value of some row of the group; NULL only if there is none (documented:
  behaves as with IGNORE NULLS). -/
  | anyValue (e : Expr)
  /-- The values in an unspecified order; NULL elements stay. -/
  | arrayAgg (e : Expr)

/-- Window functions over the ordered partition. -/
inductive WinFn where
  | rowNumber
  | lag (e : Expr)
  /-- SUM over ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW. -/
  | sumRows (e : Expr)

inductive SubKind where
  | exists
  | scalar

inductive Rel where
  | table (name : String)
  | values (rows : List Row)
  | filter (p : Expr) (q : Rel)
  | project (es : List Expr) (q : Rel)
  /-- The columns of `l` followed by those of `r`; `wl`, `wr` are the numbers of columns. -/
  | join (k : JoinKind) (wl wr : Nat) (on : Expr) (l r : Rel)
  /-- Output: the keys, then the aggregates. Without keys there is exactly one group. -/
  | agg (keys : List Expr) (aggs : List Agg) (q : Rel)
  /-- Appends the column of the window function. -/
  | window (part : List Expr) (order : List (Expr × Dir)) (f : WinFn) (q : Rel)
  /-- One row per element, the element appended; `outer` keeps rows without elements. -/
  | unnest (e : Expr) (outer : Bool) (q : Rel)
  | union (l r : Rel)
  | distinct (q : Rel)
  | limit (order : List (Expr × Dir)) (n : Nat) (q : Rel)
  /-- Appends the value of a subquery that may refer to the row (its columns come first).
  `need` says whether a conditional expression above chooses the branch with the subquery
  (TRUE where there is none). Where it does not, the value is not used, a failure of the
  subquery does not make success impossible (documented: errors of unchosen expressions are
  ignored), and it stays permitted (observed: `bq/`, query 49 fails). -/
  | apply (k : SubKind) (need : Expr) (sub : Rel) (q : Rel)
  /-- Appends a column with a value of a volatile function per row. -/
  | volatile (q : Rel)

structure Den where
  rows : List Row
  ok : Bool
  errs : List Err
  reach : List Row

abbrev RowFn := Row → EDen

/-- Errors of an expression on every row it may be evaluated on. -/
def errsOn (f : RowFn) (rows : List Row) : List Err := rows.flatMap fun r => (f r).errs

def errsOnAll (fs : List RowFn) (rows : List Row) : List Err := fs.flatMap fun f => errsOn f rows

/-- A condition: a value that is neither BOOL nor NULL is a type error. -/
def condErrs (f : RowFn) (rows : List Row) : List Err :=
  rows.flatMap fun r => (f r).errs ++
    if (f r).ok && !(f r).val.isBoolish then [Err.typeMismatch] else []

def condOk (f : RowFn) (r : Row) : Bool := (f r).ok && (f r).val.isBoolish

def valsOf (fs : List RowFn) (r : Row) : Row := fs.map fun f => (f r).val

def allOk (fs : List RowFn) (r : Row) : Bool := fs.all fun f => (f r).ok

namespace Den

def filter (p : RowFn) (d : Den) : Den :=
  { rows := d.rows.filter fun r => (p r).val.isTrue
    ok := d.ok && d.rows.all (condOk p)
    errs := d.errs ++ condErrs p d.reach
    reach := d.reach }

def project (fs : List RowFn) (d : Den) : Den :=
  { rows := d.rows.map (valsOf fs)
    ok := d.ok && d.rows.all (allOk fs)
    errs := d.errs ++ errsOnAll fs d.reach
    -- a row on which an expression has no value gives its error above and goes no further
    reach := (d.reach.filter (allOk fs)).map (valsOf fs) }

def nulls (n : Nat) : Row := List.replicate n .null

def pairs (xs ys : List Row) : List Row := xs.flatMap fun a => ys.map (a ++ ·)

def matched (on : RowFn) (a : Row) (ys : List Row) : List Row :=
  ys.filter fun b => (on (a ++ b)).val.isTrue

/-- The rows one left row gives: its matches; without a match, for an outer join, the row
filled up with NULL. -/
def leftRows (outer : Bool) (wr : Nat) (a : Row) (bs : List Row) : List Row :=
  if bs.isEmpty && outer then [a ++ nulls wr] else bs.map (a ++ ·)

def _root_.GModel.JoinKind.outerLeft : JoinKind → Bool
  | .inner => false
  | _ => true

def _root_.GModel.JoinKind.outerRight : JoinKind → Bool
  | .full => true
  | _ => false

def join (k : JoinKind) (wl wr : Nat) (on : RowFn) (l r : Den) : Den :=
  { rows :=
      (l.rows.flatMap fun a => leftRows k.outerLeft wr a (matched on a r.rows)) ++
      (if k.outerRight then
        (r.rows.filter fun b => l.rows.all fun a => !(on (a ++ b)).val.isTrue).map (nulls wl ++ ·)
       else [])
    ok := l.ok && r.ok && (pairs l.rows r.rows).all (condOk on)
    errs := l.errs ++ r.errs ++ condErrs on (pairs l.reach r.reach)
    reach := pairs l.reach r.reach ++
      ((if k.outerLeft then l.reach.map (· ++ nulls wr) else []) ++
       (if k.outerRight then r.reach.map (nulls wl ++ ·) else [])) }

/-- The distinct keys, each once (NULL is one key like any other). -/
def keysOf (key : Row → Row) (rows : List Row) : List Row := (rows.map key).eraseDups

def groupOf (key : Row → Row) (rows : List Row) (k : Row) : List Row :=
  rows.filter fun r => decide (key r = k)

end Den

/-! ## Aggregates -/

def nonNull (vs : List Val) : List Val := vs.filter fun v => decide (v ≠ .null)

def intOf : Val → Int
  | .int i => i
  | _ => 0

def Val.isInt : Val → Bool
  | .int _ => true
  | _ => false

def sumInt (vs : List Val) : Int := (vs.map intOf).sum

/-- The sum of the positive and of the negative values: every sum the engine may form on the
way, in whatever order and grouping, lies between them. -/
def posSum (vs : List Val) : Int := (vs.map fun v => max (intOf v) 0).sum
def negSum (vs : List Val) : Int := (vs.map fun v => min (intOf v) 0).sum

/-- SUM of INT64: NULL without a non-NULL value. The documentation says that SUM returns an
error on overflow; whether an intermediate sum may overflow where the result does not is not
said, so the error is permitted whenever some order of adding could overflow. -/
def sumDen (vs : List Val) : EDen :=
  let xs := nonNull vs
  if xs.any (!·.isInt) then ⟨.null, false, [.typeMismatch]⟩
  else if xs = [] then .pure .null
  else
    let e := if InInt64 (posSum xs) ∧ InInt64 (negSum xs) then [] else [Err.overflow]
    if InInt64 (sumInt xs) then ⟨.int (sumInt xs), true, e⟩ else ⟨.null, false, e ++ [.overflow]⟩

def extreme (le : Val → Val → Bool) (vs : List Val) : Val := (sortBy le (nonNull vs)).headD .null

/-- An aggregate on the rows of a group. The errors of its argument are not here: they are
collected on every row that may be evaluated (`Agg.args`). -/
def Agg.den (w : World) (ch : Choice) (p : List Nat) (out : Row) (g : List Row) : Agg → EDen
  | .countStar => .pure (.int g.length)
  | .count e => .pure (.int (nonNull (g.map fun r => (e.den w (out ++ r)).val)).length)
  | .sum e => sumDen (g.map fun r => (e.den w (out ++ r)).val)
  | .min e => .pure (extreme (fun a b => a.le b) (g.map fun r => (e.den w (out ++ r)).val))
  | .max e => .pure (extreme (fun a b => b.le a) (g.map fun r => (e.den w (out ++ r)).val))
  | .anyValue e => .pure ((nonNull ((ch.order p g).map fun r => (e.den w (out ++ r)).val)).headD .null)
  | .arrayAgg e => .pure (if g = [] then .null else .arr ((ch.order p g).map fun r => (e.den w (out ++ r)).val))

def Agg.args : Agg → List Expr
  | .countStar => []
  | .count e | .sum e | .min e | .max e | .anyValue e | .arrayAgg e => [e]

namespace Den

/-- `fs`: keys; `args`: every argument of an aggregate; `aggs`: the aggregates of a group,
given its number and its rows. -/
def agg (keys args : List RowFn) (aggs : List (Nat → List Row → EDen)) (d : Den) : Den :=
  let groups : List (Row × List Row) :=
    if keys.isEmpty then [([], d.rows)]
    else (keysOf (valsOf keys) d.rows).map fun k => (k, groupOf (valsOf keys) d.rows k)
  let res : List (Row × List EDen) := groups.zipIdx.map fun (g, i) => (g.1, aggs.map fun a => a i g.2)
  { rows := res.map fun x => x.1 ++ x.2.map (·.val)
    ok := d.ok && d.rows.all (allOk (keys ++ args)) && res.all fun x => x.2.all (·.ok)
    errs := d.errs ++ errsOnAll (keys ++ args) d.reach ++ res.flatMap fun x => x.2.flatMap (·.errs)
    reach := res.map fun x => x.1 ++ x.2.map (·.val) }

/-- `part`, `order`: the partition and order keys; `f`: the function on the ordered partition
and the position of a row in it. -/
def window (part order : List RowFn) (dirs : List Dir) (args : List RowFn)
    (shuffle : List Row → List Row) (f : List Row → Nat → EDen) (d : Den) : Den :=
  let parts := (keysOf (valsOf part) d.rows).map fun k =>
    sortBy (fun a b => keysLe dirs (valsOf order a) (valsOf order b))
      (shuffle (groupOf (valsOf part) d.rows k))
  let res : List (Row × EDen) := parts.flatMap fun s => s.zipIdx.map fun (r, i) => (r, f s i)
  { rows := res.map fun x => x.1 ++ [x.2.val]
    ok := d.ok && d.rows.all (allOk (part ++ order ++ args)) && res.all (·.2.ok)
    errs := d.errs ++ errsOnAll (part ++ order ++ args) d.reach ++ res.flatMap (·.2.errs)
    reach := res.map fun x => x.1 ++ [x.2.val] }

/-- The elements of an array; NULL has none. -/
def elems : Val → List Val
  | .arr xs => xs
  | _ => []

def unnestRow (e : RowFn) (outer : Bool) (r : Row) : List Row :=
  match elems (e r).val with
  | [] => if outer then [r ++ [.null]] else []
  | xs => xs.map fun x => r ++ [x]

def unnest (e : RowFn) (outer : Bool) (d : Den) : Den :=
  { rows := d.rows.flatMap (unnestRow e outer)
    ok := d.ok && d.rows.all fun r => (e r).ok
    errs := d.errs ++ errsOn e d.reach
    reach := d.reach.flatMap (unnestRow e outer) }

def union (l r : Den) : Den :=
  { rows := l.rows ++ r.rows, ok := l.ok && r.ok, errs := l.errs ++ r.errs, reach := l.reach ++ r.reach }

def distinct (d : Den) : Den := { d with rows := d.rows.eraseDups }

def limit (order : List RowFn) (dirs : List Dir) (n : Nat) (shuffle : List Row → List Row) (d : Den) : Den :=
  { d with
    rows := (sortBy (fun a b => keysLe dirs (valsOf order a) (valsOf order b)) (shuffle d.rows)).take n
    ok := d.ok && d.rows.all (allOk order)
    errs := d.errs ++ errsOnAll order d.reach }

/-- The value of a subquery on the denotation it has for one row. -/
def subVal : SubKind → Den → EDen
  | .exists, s => ⟨.bool !s.rows.isEmpty, s.ok, s.errs⟩
  | .scalar, s =>
    match s.rows with
    | [] => ⟨.null, s.ok, s.errs⟩
    | [r] => ⟨r.headD .null, s.ok, s.errs⟩
    | _ => ⟨.null, false, s.errs ++ [.manyRows]⟩

/-- `one i r`: the result of the subquery for row `r` at position `i` (two equal rows may meet
different choices). -/
def applyWith (one : Nat → Row → EDen) (d : Den) : Den :=
  let all := d.rows.zipIdx ++ d.reach.zipIdx
  { rows := d.rows.zipIdx.map fun x => x.1 ++ [(one x.2 x.1).val]
    ok := d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1).ok
    errs := d.errs ++ all.flatMap fun x => (one x.2 x.1).errs
    reach := (all.filter fun x => (one x.2 x.1).ok).map fun x => x.1 ++ [(one x.2 x.1).val] }

def ifNeeded (need e : EDen) : EDen := if need.ok && need.val.isTrue then e else ⟨.null, true, e.errs⟩

def apply (k : SubKind) (need : RowFn) (sub : Nat → Row → Den) (d : Den) : Den :=
  applyWith (fun i r => ifNeeded (need r) (subVal k (sub i r))) d

def volatile (v : Nat → Val) (d : Den) : Den := applyWith (fun i _ => .pure (v i)) d

end Den

def WinFn.args : WinFn → List Expr
  | .rowNumber => []
  | .lag e | .sumRows e => [e]

def WinFn.den (f : WinFn) (ev : Expr → RowFn) (s : List Row) (i : Nat) : EDen :=
  match f with
  | .rowNumber => .pure (.int (i + 1))
  | .lag e => .pure (if i = 0 then .null else ((s[i - 1]?).map fun r => (ev e r).val).getD .null)
  | .sumRows e => sumDen ((s.take (i + 1)).map fun r => (ev e r).val)

/-- The meaning of a relation: tables from `db`, choices from `ch` at the place `p` of the
plan, `out` the row of the enclosing query (empty at the top). -/
def Rel.den (w : World) (ch : Choice) (db : Database) : Rel → List Nat → Row → Den
  | .table n, _, _ =>
    match db n with
    | some t => ⟨t, true, [], t⟩
    | none => ⟨[], false, [.unknownTable], []⟩
  | .values rows, _, _ => ⟨rows, true, [], rows⟩
  | .filter e q, p, out => .filter (fun r => e.den w (out ++ r)) (q.den w ch db (0 :: p) out)
  | .project es q, p, out =>
    .project (es.map fun e r => e.den w (out ++ r)) (q.den w ch db (0 :: p) out)
  | .join k wl wr on l r, p, out =>
    .join k wl wr (fun r => on.den w (out ++ r)) (l.den w ch db (0 :: p) out) (r.den w ch db (1 :: p) out)
  | .agg keys aggs q, p, out =>
    .agg (keys.map fun e r => e.den w (out ++ r)) ((aggs.flatMap Agg.args).map fun e r => e.den w (out ++ r))
      (aggs.zipIdx.map fun (a, j) i g => a.den w ch (i :: j :: 1 :: p) out g) (q.den w ch db (0 :: p) out)
  | .window part order f q, p, out =>
    .window (part.map fun e r => e.den w (out ++ r)) (order.map fun e r => e.1.den w (out ++ r)) (order.map (·.2))
      (f.args.map fun e r => e.den w (out ++ r)) (ch.order (1 :: p)) (f.den fun e r => e.den w (out ++ r))
      (q.den w ch db (0 :: p) out)
  | .unnest e outer q, p, out => .unnest (fun r => e.den w (out ++ r)) outer (q.den w ch db (0 :: p) out)
  | .union l r, p, out => .union (l.den w ch db (0 :: p) out) (r.den w ch db (1 :: p) out)
  | .distinct q, p, out => .distinct (q.den w ch db (0 :: p) out)
  | .limit order n q, p, out =>
    .limit (order.map fun e r => e.1.den w (out ++ r)) (order.map (·.2)) n (ch.order (1 :: p))
      (q.den w ch db (0 :: p) out)
  | .apply k need sub q, p, out =>
    .apply k (fun r => need.den w (out ++ r)) (fun i r => sub.den w ch db (i :: 1 :: p) (out ++ r)) (q.den w ch db (0 :: p) out)
  | .volatile q, p, out => .volatile (ch.fresh (1 :: p)) (q.den w ch db (0 :: p) out)

/-- The meaning of a query at the top. -/
abbrev Rel.run (w : World) (ch : Choice) (db : Database) (q : Rel) : Den := q.den w ch db [] []

inductive Outcome where
  | success (t : Table)
  | failure

/-- **The permitted outcomes of a query**: for some choices of the engine, the rows in any
order, or a failure if some error is possible. -/
def Rel.Sem (w : World) (q : Rel) (db : Database) : Outcome → Prop
  | .success t => ∃ ch, (q.run w ch db).ok = true ∧ (q.run w ch db).rows.Perm t
  | .failure => ∃ ch, (q.run w ch db).errs ≠ []

end GModel
