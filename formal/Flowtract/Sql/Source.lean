import Flowtract.Core.Outcome
import Flowtract.Sql.Registry

/-!
# Flowtract.Sql.Source — source-side (resolved AST) semantics (layer L1 and the first block of L2)

Denotational semantics of the resolved AST

    SELECT e₁, …, eₙ FROM t WHERE c

over **one expression language** with three constructors. A condition is an expression of
type BOOL.

* `col i` — column reference by position; `lit t v` — literal of type `t`.
* `call f sig args` — call of a registry entry (`Flowtract.Sql.Registry`), also `SAFE.f`,
  with its **resolved signature** `sig`. Operators (`+`, `=`, `<`, `NOT`, `IS NULL`),
  connectives and conditional forms (`AND`, `OR`, later `IF`, `CASE`, `COALESCE`) and
  functions are all calls. The meaning of a call is `Registry.Apply` only: the entry
  decides, from a result (value or error) of every argument, which results are permitted.
  A call without a usable entry has no formal meaning (every result is permitted);
  lowering rejects it and the verification gate rejects the pipeline.

`Expr.Sem env r e res` — `res` is a **permitted** result of `e` on row `r`. It is a
relation: entries may be nondeterministic, and errors may or may not surface.

## Error / evaluation-order model (explicit modelling decision, formal-review Q-04)

* Every argument of a call has a result in the model; whether an error of an argument
  becomes an error of the call is decided by the entry: always for eager entries
  (ordinary functions and operators), not necessarily for forms (`FALSE AND <error>` may
  be FALSE or the error).
* A query **succeeds** with any permutation (bag semantics, no ORDER BY) of the rows kept
  by the filter (TRUE keeps; FALSE and NULL drop) and projected.
* A query **may fail** with error kind `e` (`Query.Fails`) if the table is missing, or some
  row — also a row the filter drops — has that error in the filter or in the SELECT list.
  The pipeline outcome records the failure only (`Outcome.failure`); the kind stays
  available in `Query.Fails` for semantics that need it (exception handling).

Divergence is not a permitted outcome of this fragment (finite input, no recursion);
resource exhaustion / quotas are outside the formal model (trust boundary). Whether
BigQuery's behaviour is contained in these outcomes is an external conformance obligation
(`TrustBoundary.EngineConformance`).
-/

namespace Flowtract.Sql

/-- Resolved scalar expression. -/
inductive Expr where
  | col (i : Nat)
  | lit (t : SqlType) (v : Value)
  | call (f : FnRef) (sig : Signature) (args : List Expr)

/-- Call of a registry function (not `SAFE.`). -/
abbrev Expr.fn (id : FnId) (sig : Signature) (args : List Expr) : Expr := .call ⟨id, false⟩ sig args

/-! ### Decidable equality (the derive handler does not cover the nested list) -/

mutual
def Expr.beq : Expr → Expr → Bool
  | .col i, .col j => i == j
  | .lit t v, .lit t' v' => t == t' && v == v'
  | .call f o as, .call g o' bs => f == g && o == o' && Expr.beqList as bs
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
  | .call f o as, b => by
    cases b with
    | call g o' bs => simp [Expr.beq, Expr.beqList_iff as bs, and_assoc]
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

mutual
/-- `res` is a permitted result of the expression on row `r`. -/
def Expr.Sem (env : Env) (r : Row) : Expr → Res → Prop
  | .col i, res =>
    res = (match r[i]? with
      | some v => .ok v
      | none => .error .unknownColumn)
  | .lit _ v, res => res = .ok v
  | .call f sig args, res =>
    ∃ rs, Expr.SemAll env r args rs ∧ env.reg.Apply env.ctx f sig rs res
/-- The expressions have the results `rs`, position by position. -/
def Expr.SemAll (env : Env) (r : Row) : List Expr → List Res → Prop
  | [], rs => rs = []
  | a :: as, rs => ∃ x rest, a.Sem env r x ∧ Expr.SemAll env r as rest ∧ rs = x :: rest
end

mutual
/-- Every call in the expression has a usable registry entry, i.e. a formal meaning. -/
def Expr.supported (g : Registry) : Expr → Bool
  | .col _ => true
  | .lit _ _ => true
  | .call f sig args => (g.entry f sig).isSome && Expr.supportedList g args
def Expr.supportedList (g : Registry) : List Expr → Bool
  | [] => true
  | a :: as => a.supported g && Expr.supportedList g as
end

mutual
/-- Every function call in the expression, with its resolved signature. -/
def Expr.calls : Expr → List (FnRef × Signature)
  | .col _ => []
  | .lit _ _ => []
  | .call f sig args => (f, sig) :: Expr.callsList args
def Expr.callsList : List Expr → List (FnRef × Signature)
  | [] => []
  | a :: as => a.calls ++ Expr.callsList as
end

mutual
/-- An expression is supported exactly when every call in it has a usable registry entry. -/
theorem Expr.supported_iff (g : Registry) : ∀ e : Expr,
    e.supported g = true ↔ ∀ x ∈ e.calls, (g.entry x.1 x.2).isSome = true
  | .col _ => by simp [Expr.supported, Expr.calls]
  | .lit _ _ => by simp [Expr.supported, Expr.calls]
  | .call f sig args => by
    simp [Expr.supported, Expr.calls, Expr.supportedList_iff g args]
theorem Expr.supportedList_iff (g : Registry) : ∀ es : List Expr,
    Expr.supportedList g es = true ↔ ∀ x ∈ Expr.callsList es, (g.entry x.1 x.2).isSome = true
  | [] => by simp [Expr.supportedList, Expr.callsList]
  | a :: as => by
    simp only [Expr.supportedList, Expr.callsList, Bool.and_eq_true, List.mem_append,
      Expr.supported_iff g a, Expr.supportedList_iff g as]
    exact ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (Or.inl hx),
      fun x hx => h x (Or.inr hx)⟩⟩
end

/-- The calls of a query: filter and SELECT list. -/
def Query.calls (q : Query) : List (FnRef × Signature) :=
  q.filter.calls ++ Expr.callsList q.select

/-! ## Queries -/

/-- What the query makes of one input row: `some out` — the row is kept and projected to
`out`; `none` — the filter drops it. -/
def Query.RowSem (env : Env) (q : Query) (r : Row) (x : Option Row) : Prop :=
  ∃ v, q.filter.Sem env r (.ok v) ∧
    ((v.asBool = .ok (some true) ∧ ∃ out, Expr.SemAll env r q.select (okAll out) ∧ x = some out) ∨
     (∃ b, v.asBool = .ok b ∧ b ≠ some true ∧ x = none))

/-- The row may make the query fail with error `e`: an error in the filter, a filter value
that is not BOOL, or an error in the SELECT list. -/
def Query.RowErr (env : Env) (q : Query) (r : Row) (e : SqlError) : Prop :=
  q.filter.Sem env r (.error e) ∨
  (∃ v, q.filter.Sem env r (.ok v) ∧ v.asBool = .error e) ∨
  (∃ rs, Expr.SemAll env r q.select rs ∧ .error e ∈ rs)

/-- The query may fail with error kind `e`. -/
def Query.Fails (env : Env) (q : Query) (db : Database) (e : SqlError) : Prop :=
  (db q.source = none ∧ e = .unknownTable) ∨
  ∃ rows, db q.source = some rows ∧ ∃ r ∈ rows, q.RowErr env r e

/-- Source semantics of an order-free query as a relation of permitted outcomes. -/
def srcCore (env : Env) (q : Query) : Semantics Database Table := fun db o =>
  (∃ rows xs t, db q.source = some rows ∧ Pointwise (q.RowSem env) rows xs ∧
      o = .success t ∧ List.Perm (xs.filterMap id) t) ∨
  (o = .failure ∧ ∃ e, q.Fails env db e)

/-- Source semantics. For order-dependent queries (I-04) no meaning is formalized: every
outcome is permitted (trivial over-approximation). Lowering rejects them, and the
verification gate rejects every pipeline that does not lower. -/
def srcSem (env : Env) (q : Query) : Semantics Database Table := fun db o =>
  if q.OrderFree then srcCore env q db o else True

end Flowtract.Sql
