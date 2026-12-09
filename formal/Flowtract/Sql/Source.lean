import Flowtract.Core.Outcome
import Flowtract.Sql.Value

/-!
# Flowtract.Sql.Source — source-side (resolved AST) semantics

Independent denotational semantics of a tiny resolved-AST fragment:

    SELECT e₁, …, eₙ FROM t WHERE c

with column references, nullable INT64 literals, checked addition, comparisons
(`=`, `<`), `IS NULL`, `AND`, `OR`, `NOT`, and *opaque functions* (`fn`) whose meaning is
an uninterpreted parameter `fnSem` (not formalized).

## Error / evaluation-order model (explicit modelling decision, see formal-review Q-04)

GoogleSQL does not promise an evaluation order, so whether a run-time error raised in
one sub-expression surfaces is treated as nondeterministic. The source semantics is the
following over-approximation:

* success with result `t` if `t` is a permutation (bag semantics, no ORDER BY) of the
  result of the *strict* evaluation (every condition operand evaluated) or of the
  *lenient* evaluation (Kleene short-circuit: `FALSE AND err = FALSE`,
  `TRUE OR err = TRUE`);
* `failure` if some row of the input has *some* sub-expression of the WHERE clause or
  of the SELECT list (also for rows that the filter removes) that raises an error.

Divergence is not a permitted outcome of this fragment (finite input, no recursion);
resource exhaustion / quotas are outside the formal model (trust boundary).
Whether BigQuery's behaviour is contained in these outcomes is an external
conformance obligation (`TrustBoundary.EngineConformance`).
-/

namespace Flowtract.Sql

/-- Resolved scalar expression. -/
inductive Expr where
  | col (i : Nat)
  | lit (v : Value)
  | add (a b : Expr)
  /-- A function the formal semantics does not cover. Lowering rejects it. -/
  | fn (name : String) (a : Expr)
  deriving DecidableEq, Repr

/-- Resolved boolean condition (three-valued). -/
inductive Cond where
  | const (t : Truth)
  | eq (a b : Expr)
  | lt (a b : Expr)
  | isNull (a : Expr)
  | and (p q : Cond)
  | or (p q : Cond)
  | not (p : Cond)
  deriving DecidableEq, Repr

structure Query where
  source : String
  select : List Expr
  filter : Cond
  /-- ORDER BY keys. Order-dependent processing has no formal semantics yet (I-04). -/
  orderBy : List Expr := []
  /-- LIMIT. Order-dependent without ORDER BY; no formal semantics yet (I-04). -/
  limit : Option Nat := none
  deriving DecidableEq, Repr

/-- Queries whose semantics is formalized: no order-dependent clause (I-04). -/
def Query.OrderFree (q : Query) : Prop := q.orderBy = [] ∧ q.limit = none

instance (q : Query) : Decidable q.OrderFree := by unfold Query.OrderFree; infer_instance

/-- Input database: named tables (bags). `none` = table absent. -/
abbrev Database := String → Option Table

/-- Meaning of opaque functions: a parameter, never assumed. -/
abbrev FnSem := String → Value → Except SqlError Value

section
variable (fnSem : FnSem)

def Expr.eval (r : Row) : Expr → Except SqlError Value
  | .col i => match r[i]? with
    | some v => .ok v
    | none => .error .unknownColumn
  | .lit v => .ok v
  | .add a b => do
    let x ← a.eval r
    let y ← b.eval r
    addValue x y
  | .fn name a => do
    let x ← a.eval r
    fnSem name x

def Expr.fails (r : Row) (e : Expr) : Bool :=
  match e.eval fnSem r with
  | .ok _ => false
  | .error _ => true

def evalSelect (r : Row) : List Expr → Except SqlError Row
  | [] => .ok []
  | e :: es => do
    let v ← e.eval fnSem r
    let vs ← evalSelect r es
    pure (v :: vs)

/-- Strict evaluation: both operands of every connective are evaluated. -/
def Cond.evalStrict (r : Row) : Cond → Except SqlError Truth
  | .const t => .ok t
  | .eq a b => do
    let x ← a.eval fnSem r
    let y ← b.eval fnSem r
    pure (cmpValue (fun u v => decide (u = v)) x y)
  | .lt a b => do
    let x ← a.eval fnSem r
    let y ← b.eval fnSem r
    pure (cmpValue (fun u v => decide (u < v)) x y)
  | .isNull a => do
    let x ← a.eval fnSem r
    pure (if x.isNone then .T else .F)
  | .and p q => do
    let x ← p.evalStrict r
    let y ← q.evalStrict r
    pure (Truth.and x y)
  | .or p q => do
    let x ← p.evalStrict r
    let y ← q.evalStrict r
    pure (Truth.or x y)
  | .not p => do
    let x ← p.evalStrict r
    pure (Truth.not x)

/-- Lenient evaluation: Kleene short-circuit may hide an error in the other operand. -/
def Cond.evalLenient (r : Row) : Cond → Except SqlError Truth
  | .const t => .ok t
  | .eq a b => Cond.evalStrict fnSem r (.eq a b)
  | .lt a b => Cond.evalStrict fnSem r (.lt a b)
  | .isNull a => Cond.evalStrict fnSem r (.isNull a)
  | .and p q =>
    match p.evalLenient r, q.evalLenient r with
    | .ok .F, _ => .ok .F
    | _, .ok .F => .ok .F
    | .ok x, .ok y => .ok (Truth.and x y)
    | .error e, _ => .error e
    | _, .error e => .error e
  | .or p q =>
    match p.evalLenient r, q.evalLenient r with
    | .ok .T, _ => .ok .T
    | _, .ok .T => .ok .T
    | .ok x, .ok y => .ok (Truth.or x y)
    | .error e, _ => .error e
    | _, .error e => .error e
  | .not p => do
    let x ← p.evalLenient r
    pure (Truth.not x)

/-- Does some leaf expression of the condition raise an error on this row? -/
def Cond.anyErr (r : Row) : Cond → Bool
  | .const _ => false
  | .eq a b => a.fails fnSem r || b.fails fnSem r
  | .lt a b => a.fails fnSem r || b.fails fnSem r
  | .isNull a => a.fails fnSem r
  | .and p q => p.anyErr r || q.anyErr r
  | .or p q => p.anyErr r || q.anyErr r
  | .not p => p.anyErr r

end

/-- Row loop shared by strict and lenient evaluation: keep a row iff its condition is
TRUE (UNKNOWN and FALSE drop it), then project it. -/
def runRows (ce : Row → Except SqlError Truth) (se : Row → Except SqlError Row) :
    List Row → Except SqlError Table
  | [] => .ok []
  | r :: rs => do
    let t ← ce r
    let rest ← runRows ce se rs
    if t = .T then do
      let out ← se r
      pure (out :: rest)
    else pure rest

section
variable (fnSem : FnSem)

def Query.runStrict (db : Database) (q : Query) : Except SqlError Table :=
  match db q.source with
  | none => .error .unknownTable
  | some rows => runRows (q.filter.evalStrict fnSem) (fun r => evalSelect fnSem r q.select) rows

def Query.runLenient (db : Database) (q : Query) : Except SqlError Table :=
  match db q.source with
  | none => .error .unknownTable
  | some rows => runRows (q.filter.evalLenient fnSem) (fun r => evalSelect fnSem r q.select) rows

def Query.mayError (db : Database) (q : Query) : Prop :=
  match db q.source with
  | none => True
  | some rows => ∃ r ∈ rows,
      q.filter.anyErr fnSem r = true ∨ ∃ e ∈ q.select, e.fails fnSem r = true

/-- Source semantics of a query as a relation of permitted outcomes. -/
def srcCore (q : Query) : Semantics Database Table := fun db o =>
  (∃ t₀ t, o = .success t ∧
      (q.runStrict fnSem db = .ok t₀ ∨ q.runLenient fnSem db = .ok t₀) ∧ List.Perm t₀ t) ∨
  (o = .failure ∧ q.mayError fnSem db)

/-- Source semantics. For order-dependent queries (I-04) no meaning is formalized: every
outcome is permitted (trivial over-approximation), and lowering rejects them, so the
verdict is UNSUPPORTED. -/
def srcSem (q : Query) : Semantics Database Table := fun db o =>
  if q.OrderFree then srcCore fnSem q db o else True

end

end Flowtract.Sql
