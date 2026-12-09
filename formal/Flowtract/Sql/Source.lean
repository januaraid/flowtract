import Flowtract.Core.Outcome
import Flowtract.Sql.Registry

/-!
# Flowtract.Sql.Source — source-side (resolved AST) semantics (layer L1 and the first block of L2)

Denotational semantics of the resolved AST

    SELECT e₁, …, eₙ FROM t WHERE c

over **one expression language**. A condition is an expression of type BOOL.

* `col i` — column reference by position; `lit t v` — literal of type `t`.
* `call f args` — call of a registry function (`Flowtract.Sql.Registry`), also `SAFE.f`.
  Operators (`+`, `=`, `<`, `NOT`, `IS NULL`, ...) are registry functions. The meaning of
  a call is `Registry.Apply` only; a call without a usable entry has no formal meaning
  (every result is permitted) and lowering rejects it.
* `conn .and a b`, `conn .or a b` — the two connectives whose evaluation order GoogleSQL
  does not promise. They are not registry functions because their operands need not be
  evaluated.

`Expr.Sem env r e res` — `res` is a **permitted** result of `e` on row `r`. It is a
relation: registry functions may be nondeterministic, and errors may or may not surface.

## Error / evaluation-order model (explicit modelling decision, formal-review Q-04)

* The arguments of a call are evaluated: an error of any argument may surface, and the
  call has a value only if every argument has one.
* `a AND b` / `a OR b` (`Conn.Out`): an error of either operand may surface; if either
  operand is the absorbing value (FALSE for AND, TRUE for OR) that value may be returned
  whatever the other operand does; if both have values, the Kleene result (a type error
  for a non-BOOL operand).
* A query **succeeds** with any permutation (bag semantics, no ORDER BY) of the rows kept
  by the filter (TRUE keeps; FALSE and NULL drop) and projected.
* A query **may fail** if the table is missing, or some row — also a row the filter drops —
  has an error in the filter or in the SELECT list.

Divergence is not a permitted outcome of this fragment (finite input, no recursion);
resource exhaustion / quotas are outside the formal model (trust boundary). Whether
BigQuery's behaviour is contained in these outcomes is an external conformance obligation
(`TrustBoundary.EngineConformance`).
-/

namespace Flowtract.Sql

inductive Conn where
  | and
  | or
  deriving DecidableEq, Repr

def Conn.op : Conn → Option Bool → Option Bool → Option Bool
  | .and => and3
  | .or => or3

/-- The value that decides the connective on its own: FALSE for AND, TRUE for OR. -/
def Conn.absorbing : Conn → Bool
  | .and => false
  | .or => true

/-- Resolved scalar expression. -/
inductive Expr where
  | col (i : Nat)
  | lit (t : SqlType) (v : Value)
  | call (f : FnRef) (args : List Expr)
  | conn (c : Conn) (a b : Expr)

/-- Call of a registry function (not `SAFE.`). -/
abbrev Expr.fn (id : FnId) (args : List Expr) : Expr := .call ⟨id, false⟩ args

/-! ### Decidable equality (the derive handler does not cover the nested list) -/

mutual
def Expr.beq : Expr → Expr → Bool
  | .col i, .col j => i == j
  | .lit t v, .lit t' v' => t == t' && v == v'
  | .call f as, .call g bs => f == g && Expr.beqList as bs
  | .conn c a b, .conn c' a' b' => c == c' && a.beq a' && b.beq b'
  | _, _ => false
def Expr.beqList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Expr.beqList as bs
  | _, _ => false
end

mutual
theorem Expr.beq_iff : ∀ a b : Expr, a.beq b = true ↔ a = b
  | .col i, b => by cases b <;> simp [Expr.beq]
  | .lit t v, b => by cases b <;> simp [Expr.beq]
  | .call f as, b => by
    cases b with
    | call g bs => simp [Expr.beq, Expr.beqList_iff as bs]
    | _ => simp [Expr.beq]
  | .conn c x y, b => by
    cases b with
    | conn c' x' y' => simp [Expr.beq, Expr.beq_iff x x', Expr.beq_iff y y', and_assoc]
    | _ => simp [Expr.beq]
theorem Expr.beqList_iff : ∀ as bs : List Expr, Expr.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Expr.beqList]
  | a :: as, bs => by
    cases bs with
    | nil => simp [Expr.beqList]
    | cons b bs => simp [Expr.beqList, Expr.beq_iff a b, Expr.beqList_iff as bs]
end

instance : DecidableEq Expr := fun a b => decidable_of_iff _ (Expr.beq_iff a b)

structure Query where
  source : String
  select : List Expr
  filter : Expr
  /-- ORDER BY keys. Order-dependent processing has no formal semantics yet (I-04). -/
  orderBy : List Expr := []
  /-- LIMIT. Order-dependent without ORDER BY; no formal semantics yet (I-04). -/
  limit : Option Nat := none
  deriving DecidableEq

/-- Queries whose semantics is formalized: no order-dependent clause (I-04). -/
def Query.OrderFree (q : Query) : Prop := q.orderBy = [] ∧ q.limit = none

instance (q : Query) : Decidable q.OrderFree := by unfold Query.OrderFree; infer_instance

/-- Input database: named tables (bags). `none` = table absent. -/
abbrev Database := String → Option Table

/-! ## Expressions -/

/-- Kleene result of a connective on two values (a type error for a non-BOOL value). -/
def Conn.strict (c : Conn) (x y : Value) : Res := do
  let p ← x.asBool
  let q ← y.asBool
  pure (Value.ofBool (c.op p q))

/-- Permitted results of `a AND b` / `a OR b`, given a result of each operand. -/
def Conn.Out (c : Conn) (ra rb res : Res) : Prop :=
  (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e) ∨
  ((ra = .ok (Value.bool c.absorbing) ∨ rb = .ok (Value.bool c.absorbing)) ∧
    res = .ok (Value.bool c.absorbing)) ∨
  (∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = c.strict x y)

mutual
/-- `res` is a permitted result of the expression on row `r`. -/
def Expr.Sem (env : Env) (r : Row) : Expr → Res → Prop
  | .col i, res =>
    res = (match r[i]? with
      | some v => .ok v
      | none => .error .unknownColumn)
  | .lit _ v, res => res = .ok v
  | .call f args, res =>
    (∃ vs, Expr.SemList env r args vs ∧ env.reg.Apply env.ctx f vs res) ∨
    (∃ e, res = .error e ∧ Expr.ErrList env r args e)
  | .conn c a b, res => ∃ ra rb, a.Sem env r ra ∧ b.Sem env r rb ∧ c.Out ra rb res
/-- The expressions have the values `vs`, position by position. -/
def Expr.SemList (env : Env) (r : Row) : List Expr → List Value → Prop
  | [], vs => vs = []
  | a :: as, vs => ∃ v rest, a.Sem env r (.ok v) ∧ Expr.SemList env r as rest ∧ vs = v :: rest
/-- Some expression of the list may fail with error `e`. -/
def Expr.ErrList (env : Env) (r : Row) : List Expr → SqlError → Prop
  | [], _ => False
  | a :: as, e => a.Sem env r (.error e) ∨ Expr.ErrList env r as e
end

mutual
/-- Every call in the expression has a usable registry entry, i.e. a formal meaning. -/
def Expr.callsUsable (g : Registry) : Expr → Bool
  | .col _ => true
  | .lit _ _ => true
  | .call f args =>
    (match g.find f.id with
      | some sp => sp.usable f
      | none => false) && Expr.callsUsableList g args
  | .conn _ a b => a.callsUsable g && b.callsUsable g
def Expr.callsUsableList (g : Registry) : List Expr → Bool
  | [] => true
  | a :: as => a.callsUsable g && Expr.callsUsableList g as
end

/-! ## Queries -/

/-- What the query makes of one input row: `some out` — the row is kept and projected to
`out`; `none` — the filter drops it. -/
def Query.RowSem (env : Env) (q : Query) (r : Row) (x : Option Row) : Prop :=
  ∃ v, q.filter.Sem env r (.ok v) ∧
    ((v.asBool = .ok (some true) ∧ ∃ out, Expr.SemList env r q.select out ∧ x = some out) ∨
     (∃ b, v.asBool = .ok b ∧ b ≠ some true ∧ x = none))

/-- The row may make the query fail: an error in the filter, a filter value that is not
BOOL, or an error in the SELECT list. -/
def Query.RowErr (env : Env) (q : Query) (r : Row) : Prop :=
  (∃ e, q.filter.Sem env r (.error e)) ∨
  (∃ v e, q.filter.Sem env r (.ok v) ∧ v.asBool = .error e) ∨
  (∃ e, Expr.ErrList env r q.select e)

/-- Source semantics of an order-free query as a relation of permitted outcomes. -/
def srcCore (env : Env) (q : Query) : Semantics Database Table := fun db o =>
  (∃ rows xs t, db q.source = some rows ∧ Pointwise (q.RowSem env) rows xs ∧
      o = .success t ∧ List.Perm (xs.filterMap id) t) ∨
  (o = .failure ∧ (db q.source = none ∨
      ∃ rows, db q.source = some rows ∧ ∃ r ∈ rows, q.RowErr env r))

/-- Source semantics. For order-dependent queries (I-04) no meaning is formalized: every
outcome is permitted (trivial over-approximation), and lowering rejects them, so the
verdict is UNSUPPORTED. -/
def srcSem (env : Env) (q : Query) : Semantics Database Table := fun db o =>
  if q.OrderFree then srcCore env q db o else True

end Flowtract.Sql
