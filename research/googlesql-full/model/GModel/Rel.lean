import GModel.Expr
import GModel.Sort

/-!
# Relations: rows, success, possible errors, and the rows that may be evaluated

The meaning of a relational operator is `Den`:

* `rows` — the rows of the result when the evaluation succeeds (in some order; the order is
  never observable, see `Rel.Sem`);
* `ok` — there is a successful evaluation;
* `errs` — the errors the evaluation may give;
* `drop`, `lone` — rows that are not in the result, and on which an expression above may
  nevertheless be evaluated. The product's rule (`Query.RowErr`, `Resolved.Scan.Spec`) says
  that an engine may evaluate a SELECT expression also on a row that a WHERE drops. With
  several operators on top of each other this freedom has to travel upwards, through every
  operator; `Den.reach` is all rows an expression above may meet.
  `drop`: rows a condition below has dropped. The condition may be applied later, so an
  aggregation or a window may also be computed for them, apart from the kept rows; which of
  them the engine has at that moment is its choice (`Choice.late`).
  `lone`: rows that only expressions meet: pairs a join does not match, a row whose partner
  or array element does not exist, the keys of a group before its aggregates. What does not
  exist yet is NULL there; an expression that reads it may get an error it cannot have (too
  wide, never too narrow).

`GModel.Early` states without `drop` and `lone` which evaluations an engine may do early, and
proves that every operator permits their errors.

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
  /-- Of the rows a condition below has dropped: those it had not dropped yet when an
  aggregation or a window was computed. -/
  late : List Nat → List Row → List Row
  late_sub : ∀ p l, (late p l).Sublist l

@[simp] theorem Choice.late_nil (ch : Choice) (p : List Nat) : ch.late p [] = [] :=
  List.sublist_nil.1 (ch.late_sub p [])

/-- The oracle that changes nothing. -/
def Choice.id : Choice := ⟨fun _ l => l, fun _ _ => .refl _, fun _ n => .int n, fun _ l => l, fun _ _ => .refl _⟩

/-- The oracle that turns every order around. -/
def Choice.rev : Choice :=
  ⟨fun _ l => l.reverse, fun _ l => List.reverse_perm l, fun _ n => .int (-(n : Int)),
    fun _ l => l, fun _ _ => .refl _⟩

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
  /-- The aggregate stands in a branch of a conditional expression above, chosen where `need`
  (over the output row: keys, then aggregates) is TRUE. The aggregate is computed below the
  condition: elsewhere its failure does not make success impossible (documented: errors of
  unchosen expressions are ignored) and stays permitted (observed: `bq/`, query 70 fails). -/
  | onlyIf (need : Expr) (a : Agg)

/-- Window functions over the ordered partition. -/
inductive WinFn where
  | rowNumber
  | lag (e : Expr)
  /-- SUM over ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW. -/
  | sumRows (e : Expr)
  /-- As `Agg.onlyIf`; `need` reads the row before the column of the function. -/
  | onlyIf (need : Expr) (f : WinFn)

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
  drop : List Row
  lone : List Row

/-- The rows on which an expression above may be evaluated. -/
def Den.reach (d : Den) : List Row := d.rows ++ d.drop ++ d.lone

@[simp] theorem Den.reach_leaf (rows : List Row) (ok : Bool) (errs : List Err) :
    Den.reach ⟨rows, ok, errs, [], []⟩ = rows := by simp [Den.reach]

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
    drop := (d.rows.filter fun r => !(p r).val.isTrue) ++ d.drop
    lone := d.lone }

/-- A row on which an expression has no value gives its error and goes no further. -/
def mapOk (fs : List RowFn) (rows : List Row) : List Row := (rows.filter (allOk fs)).map (valsOf fs)

def project (fs : List RowFn) (d : Den) : Den :=
  { rows := d.rows.map (valsOf fs)
    ok := d.ok && d.rows.all (allOk fs)
    errs := d.errs ++ errsOnAll fs d.reach
    drop := mapOk fs d.drop
    lone := mapOk fs d.lone }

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

/-- The rows on which the condition of a join may be evaluated: all pairs; without any row on
the other side, the row alone (what reads only its columns can be evaluated early). -/
def onRows (wl wr : Nat) (xs ys : List Row) : List Row :=
  pairs xs ys ++ ((if ys.isEmpty then xs.map (· ++ nulls wr) else []) ++
    (if xs.isEmpty then ys.map (nulls wl ++ ·) else []))

def join (k : JoinKind) (wl wr : Nat) (on : RowFn) (l r : Den) : Den :=
  { rows :=
      (l.rows.flatMap fun a => leftRows k.outerLeft wr a (matched on a r.rows)) ++
      (if k.outerRight then
        (r.rows.filter fun b => l.rows.all fun a => !(on (a ++ b)).val.isTrue).map (nulls wl ++ ·)
       else [])
    ok := l.ok && r.ok && (pairs l.rows r.rows).all (condOk on)
    errs := l.errs ++ r.errs ++ condErrs on (onRows wl wr l.reach r.reach)
    drop := ((pairs l.rows r.drop ++ pairs l.drop (r.rows ++ r.drop)).filter fun x => (on x).val.isTrue) ++
      ((if k.outerLeft then l.drop.map (· ++ nulls wr) else []) ++
       (if k.outerRight then r.drop.map (nulls wl ++ ·) else []))
    lone := onRows wl wr l.reach r.reach }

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
  | .onlyIf _ a => a.den w ch p out g
  | .arrayAgg e => .pure (if g = [] then .null else .arr ((ch.order p g).map fun r => (e.den w (out ++ r)).val))

def Agg.args : Agg → List Expr
  | .countStar => []
  | .count e | .sum e | .min e | .max e | .anyValue e | .arrayAgg e => [e]
  | .onlyIf _ a => a.args

def always : Expr := .lit (.bool true)

def Agg.need : Agg → Expr
  | .onlyIf e _ => e
  | _ => always

namespace Den

/-- A function of several rows also needs its arguments on each of them. -/
def _root_.GModel.EDen.over (args : List RowFn) (g : List Row) (e : EDen) : EDen :=
  ⟨e.val, e.ok && g.all (allOk args), errsOnAll args g ++ e.errs⟩

/-- Is the branch with the value chosen? -/
def chosen (need : EDen) : Bool := need.ok && need.val.isTrue

/-- The groups of some rows: number, key, rows. Without keys there is one group. -/
def groups (keys : List RowFn) (rows : List Row) : List (Row × List Row) :=
  if keys.isEmpty then [([], rows)] else (keysOf (valsOf keys) rows).map fun k => (k, groupOf (valsOf keys) rows k)

/-- The aggregates of every group; the groups are numbered from `n`. -/
def aggOf (aggs : List (Nat → List Row → EDen)) (n : Nat) (gs : List (Row × List Row)) : List (Row × List EDen) :=
  (gs.zipIdx n).map fun (g, i) => (g.1, aggs.map fun a => a i g.2)

def aggRow (x : Row × List EDen) : Row := x.1 ++ x.2.map (·.val)

/-- `needs`: per aggregate whether it is needed, over the output row; `args`: every argument
of an aggregate; `aggs`: the aggregates of a group, given its number and its rows; `late`: the
dropped rows that are aggregated too, in groups of their own. -/
def agg (keys args needs : List RowFn) (aggs : List (Nat → List Row → EDen)) (late : List Row → List Row)
    (d : Den) : Den :=
  let gs := groups keys d.rows
  let res := aggOf aggs 0 gs
  let lres := if (late d.drop).isEmpty then [] else aggOf aggs gs.length (groups keys (late d.drop))
  { rows := res.map aggRow
    ok := d.ok && d.rows.all (allOk keys) &&
      res.all fun x => (needs.zip x.2).all fun y => y.2.ok || !chosen (y.1 (aggRow x))
    errs := d.errs ++ errsOnAll (keys ++ args) d.reach ++ (res ++ lres).flatMap fun x => x.2.flatMap (·.errs)
    drop := lres.map aggRow
    -- the key of a group that no kept row has, before its aggregates
    lone := if keys.isEmpty then [] else
      ((mapOk keys (d.drop ++ d.lone)).filter fun k => !(keysOf (valsOf keys) d.rows).contains k).map
        (· ++ nulls aggs.length) }

/-- The rows with the result of the window function `f`, given the ordered partition and the
position of a row in it. `part`, `order`: the partition and order keys. -/
def windowOf (part order : List RowFn) (dirs : List Dir) (shuffle : List Row → List Row)
    (f : List Row → Nat → EDen) (rows : List Row) : List (Row × EDen) :=
  ((keysOf (valsOf part) rows).map fun k =>
    sortBy (fun a b => keysLe dirs (valsOf order a) (valsOf order b))
      (shuffle (groupOf (valsOf part) rows k))).flatMap fun s => s.zipIdx.map fun (r, i) => (r, f s i)

def window (part order : List RowFn) (dirs : List Dir) (args : List RowFn) (need : RowFn)
    (shuffle : List Row → List Row) (f : List Row → Nat → EDen) (late : List Row → List Row) (d : Den) : Den :=
  let res := windowOf part order dirs shuffle f d.rows
  let lres := windowOf part order dirs shuffle f (late d.drop)
  { rows := res.map fun x => x.1 ++ [x.2.val]
    ok := d.ok && d.rows.all (allOk (part ++ order)) && res.all fun x => x.2.ok || !chosen (need x.1)
    errs := d.errs ++ errsOnAll (part ++ order ++ args) d.reach ++ (res ++ lres).flatMap (·.2.errs)
    drop := lres.map fun x => x.1 ++ [x.2.val]
    lone := (d.drop ++ d.lone).map (· ++ [.null]) }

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
    drop := d.drop.flatMap (unnestRow e outer)
    -- a row without elements can still be met by what reads only its columns
    lone := d.lone.flatMap (unnestRow e outer) ++
      (d.reach.filter fun r => (elems (e r).val).isEmpty).map (· ++ [.null]) }

def union (l r : Den) : Den :=
  { rows := l.rows ++ r.rows, ok := l.ok && r.ok, errs := l.errs ++ r.errs,
    drop := l.drop ++ r.drop, lone := l.lone ++ r.lone }

def distinct (d : Den) : Den := { d with rows := d.rows.eraseDups }

def limit (order : List RowFn) (dirs : List Dir) (n : Nat) (shuffle : List Row → List Row) (d : Den) : Den :=
  { d with
    rows := (sortBy (fun a b => keysLe dirs (valsOf order a) (valsOf order b)) (shuffle d.rows)).take n
    ok := d.ok && d.rows.all (allOk order)
    errs := d.errs ++ errsOnAll order d.reach
    lone := d.lone ++ d.rows }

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
  let add := fun x : Row × Nat => x.1 ++ [(one x.2 x.1).val]
  let good := fun x : Row × Nat => (one x.2 x.1).ok
  { rows := d.rows.zipIdx.map add
    ok := d.ok && d.rows.zipIdx.all good
    errs := d.errs ++ d.reach.zipIdx.flatMap fun x => (one x.2 x.1).errs
    drop := ((d.drop.zipIdx d.rows.length).filter good).map add
    lone := ((d.lone.zipIdx (d.rows ++ d.drop).length).filter good).map add }

def ifNeeded (need e : EDen) : EDen := if chosen need then e else ⟨.null, true, e.errs⟩

def apply (k : SubKind) (need : RowFn) (sub : Nat → Row → Den) (d : Den) : Den :=
  applyWith (fun i r => ifNeeded (need r) (subVal k (sub i r))) d

def volatile (v : Nat → Val) (d : Den) : Den := applyWith (fun i _ => .pure (v i)) d

end Den

def WinFn.args : WinFn → List Expr
  | .rowNumber => []
  | .lag e | .sumRows e => [e]
  | .onlyIf _ f => f.args

def WinFn.need : WinFn → Expr
  | .onlyIf e _ => e
  | _ => always

def WinFn.den (ev : Expr → RowFn) (s : List Row) (i : Nat) : WinFn → EDen
  | .rowNumber => .pure (.int (i + 1))
  | .lag e => .pure (if i = 0 then .null else ((s[i - 1]?).map fun r => (ev e r).val).getD .null)
  | .sumRows e => sumDen ((s.take (i + 1)).map fun r => (ev e r).val)
  | .onlyIf _ f => f.den ev s i

/-- The meaning of a relation: tables from `db`, choices from `ch` at the place `p` of the
plan, `out` the row of the enclosing query (empty at the top). -/
def Rel.den (w : World) (ch : Choice) (db : Database) : Rel → List Nat → Row → Den
  | .table n, _, _ =>
    match db n with
    | some t => ⟨t, true, [], [], []⟩
    | none => ⟨[], false, [.unknownTable], [], []⟩
  | .values rows, _, _ => ⟨rows, true, [], [], []⟩
  | .filter e q, p, out => .filter (fun r => e.den w (out ++ r)) (q.den w ch db (0 :: p) out)
  | .project es q, p, out =>
    .project (es.map fun e r => e.den w (out ++ r)) (q.den w ch db (0 :: p) out)
  | .join k wl wr on l r, p, out =>
    .join k wl wr (fun r => on.den w (out ++ r)) (l.den w ch db (0 :: p) out) (r.den w ch db (1 :: p) out)
  | .agg keys aggs q, p, out =>
    .agg (keys.map fun e r => e.den w (out ++ r)) ((aggs.flatMap Agg.args).map fun e r => e.den w (out ++ r))
      (aggs.map fun a r => a.need.den w (out ++ r))
      (aggs.zipIdx.map fun (a, j) i g =>
        (a.den w ch (i :: j :: 1 :: p) out g).over (a.args.map fun e r => e.den w (out ++ r)) g)
      (ch.late (2 :: p)) (q.den w ch db (0 :: p) out)
  | .window part order f q, p, out =>
    .window (part.map fun e r => e.den w (out ++ r)) (order.map fun e r => e.1.den w (out ++ r)) (order.map (·.2))
      (f.args.map fun e r => e.den w (out ++ r)) (fun r => f.need.den w (out ++ r)) (ch.order (1 :: p))
      (fun s i => (f.den (fun e r => e.den w (out ++ r)) s i).over (f.args.map fun e r => e.den w (out ++ r)) s)
      (ch.late (2 :: p)) (q.den w ch db (0 :: p) out)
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
