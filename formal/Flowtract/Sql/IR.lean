import Flowtract.Core.Outcome
import Flowtract.Sql.Registry

/-!
# Flowtract.Sql.IR — IR and its own semantics

The IR is defined *independently* of the source AST: its own data types and its own
semantics, given as **inference rules** (the source semantics is a recursive denotation).
Nothing in this file refers to the source semantics; the connection is the lowering
theorem in `Flowtract.Sql.Lowering`.

Shared with the source side, by design, is only the registry: the meaning of a function
is one entry, used by both. What is defined twice and proved to agree is the treatment of
expressions around the calls: column access, argument evaluation and errors, the
connectives with their evaluation-order freedom, filtering, projection and failure of
rows.

The IR cannot represent a call without a usable registry entry: lowering rejects it
(fail closed, REQ-07 / REQ-31).
-/

namespace Flowtract.Sql.IR

open Flowtract Flowtract.Sql

inductive LogicOp where
  | conj
  | disj
  deriving DecidableEq, Repr

/-- Truth tables of the three-valued connectives (`none` = NULL). -/
def LogicOp.table : LogicOp → Option Bool → Option Bool → Option Bool
  | .conj, some false, _ => some false
  | .conj, _, some false => some false
  | .conj, some true, some true => some true
  | .conj, _, _ => none
  | .disj, some true, _ => some true
  | .disj, _, some true => some true
  | .disj, some false, some false => some false
  | .disj, _, _ => none

/-- The operand value that decides the result alone. -/
def LogicOp.decisive : LogicOp → Value
  | .conj => some (.bool false)
  | .disj => some (.bool true)

inductive IExpr where
  | ref (i : Nat)
  | const (v : Value)
  | app (f : FnId) (safe : Bool) (args : List IExpr)
  | logic (op : LogicOp) (a b : IExpr)

/-- Normalized single-block plan: scan, filter, project. -/
structure Plan where
  table : String
  pred : IExpr
  proj : List IExpr

abbrev Database := String → Option Table

mutual
/-- `IEval env r e res`: evaluating `e` on row `r` may give `res`. -/
inductive IEval (env : Env) (r : Row) : IExpr → Res → Prop where
  | ref {i : Nat} {v : Value} : r[i]? = some v → IEval env r (.ref i) (.ok v)
  | refMissing {i : Nat} : r[i]? = none → IEval env r (.ref i) (.error .unknownColumn)
  | const {v : Value} : IEval env r (.const v) (.ok v)
  /-- All arguments have values; the result is one the registry permits. -/
  | app {f : FnId} {safe : Bool} {args : List IExpr} {vs : List Value} {res : Res} :
      IArgs env r args vs → env.reg.Apply env.ctx ⟨f, safe⟩ vs res →
      IEval env r (.app f safe args) res
  /-- An argument fails. -/
  | appArgError {f : FnId} {safe : Bool} {args : List IExpr} {e : SqlError} :
      IArgError env r args e → IEval env r (.app f safe args) (.error e)
  /-- Both operands evaluated to BOOL values. -/
  | logic {op : LogicOp} {a b : IExpr} {x y : Value} {p q : Option Bool} :
      IEval env r a (.ok x) → IEval env r b (.ok y) → x.asBool = .ok p → y.asBool = .ok q →
      IEval env r (.logic op a b) (.ok (Value.ofBool (op.table p q)))
  | logicTypeLeft {op : LogicOp} {a b : IExpr} {x y : Value} {e : SqlError} :
      IEval env r a (.ok x) → IEval env r b (.ok y) → x.asBool = .error e →
      IEval env r (.logic op a b) (.error e)
  | logicTypeRight {op : LogicOp} {a b : IExpr} {x y : Value} {p : Option Bool} {e : SqlError} :
      IEval env r a (.ok x) → IEval env r b (.ok y) → x.asBool = .ok p → y.asBool = .error e →
      IEval env r (.logic op a b) (.error e)
  /-- The left operand decides; whatever the right operand does is not observed. -/
  | logicShortLeft {op : LogicOp} {a b : IExpr} {rb : Res} :
      IEval env r a (.ok op.decisive) → IEval env r b rb →
      IEval env r (.logic op a b) (.ok op.decisive)
  | logicShortRight {op : LogicOp} {a b : IExpr} {ra : Res} :
      IEval env r a ra → IEval env r b (.ok op.decisive) →
      IEval env r (.logic op a b) (.ok op.decisive)
  /-- An error of an operand surfaces. -/
  | logicErrorLeft {op : LogicOp} {a b : IExpr} {e : SqlError} {rb : Res} :
      IEval env r a (.error e) → IEval env r b rb → IEval env r (.logic op a b) (.error e)
  | logicErrorRight {op : LogicOp} {a b : IExpr} {e : SqlError} {ra : Res} :
      IEval env r a ra → IEval env r b (.error e) → IEval env r (.logic op a b) (.error e)
/-- The expressions evaluate to the values, position by position. -/
inductive IArgs (env : Env) (r : Row) : List IExpr → List Value → Prop where
  | nil : IArgs env r [] []
  | cons {a : IExpr} {as : List IExpr} {v : Value} {vs : List Value} :
      IEval env r a (.ok v) → IArgs env r as vs → IArgs env r (a :: as) (v :: vs)
/-- Some expression of the list fails. -/
inductive IArgError (env : Env) (r : Row) : List IExpr → SqlError → Prop where
  | here {a : IExpr} {as : List IExpr} {e : SqlError} :
      IEval env r a (.error e) → IArgError env r (a :: as) e
  | there {a : IExpr} {as : List IExpr} {e : SqlError} :
      IArgError env r as e → IArgError env r (a :: as) e
end

/-- Result of one row: kept and projected, or dropped (predicate FALSE or NULL). -/
inductive RowOut (env : Env) (p : Plan) (r : Row) : Option Row → Prop where
  | keep {out : Row} : IEval env r p.pred (.ok (some (.bool true))) → IArgs env r p.proj out →
      RowOut env p r (some out)
  | dropFalse : IEval env r p.pred (.ok (some (.bool false))) → RowOut env p r none
  | dropNull : IEval env r p.pred (.ok none) → RowOut env p r none

/-- The row may make the plan fail. -/
inductive RowFail (env : Env) (p : Plan) (r : Row) : Prop where
  | pred {e : SqlError} : IEval env r p.pred (.error e) → RowFail env p r
  | predNotBool {i : Int} : IEval env r p.pred (.ok (some (.int i))) → RowFail env p r
  | proj {e : SqlError} : IArgError env r p.proj e → RowFail env p r

/-- IR semantics as a relation of permitted outcomes. -/
def irSem (env : Env) (p : Plan) : Semantics Database Table := fun db o =>
  match db p.table with
  | none => o = .failure
  | some rows =>
    (∃ xs t, Pointwise (RowOut env p) rows xs ∧ o = .success t ∧ List.Perm (xs.filterMap id) t) ∨
    (o = .failure ∧ ∃ r ∈ rows, RowFail env p r)

end Flowtract.Sql.IR
