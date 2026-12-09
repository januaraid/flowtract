import Flowtract.Core.Outcome
import Flowtract.Sql.Value

/-!
# Flowtract.Sql.IR — typed IR and its own semantics

The IR is defined *independently* of the source AST: different data types
(`Option Bool` for three-valued truth, `Option` for errors), a normalized
filter/project plan, and its own evaluator. Nothing in this file refers to the source
semantics; the connection is the lowering theorem in `Flowtract.Sql.Lowering`.

The IR contains no opaque functions: anything without formal semantics cannot be
represented and must be rejected by lowering (fail closed, REQ-07 / REQ-31).
-/

namespace Flowtract.Sql.IR

open Flowtract Flowtract.Sql

inductive IExpr where
  | ref (i : Nat)
  | const (v : Value)
  | plus (a b : IExpr)
  deriving DecidableEq, Repr

inductive CmpOp where
  | eq
  | lt
  deriving DecidableEq, Repr

def CmpOp.test : CmpOp → Int → Int → Bool
  | .eq, x, y => decide (x = y)
  | .lt, x, y => decide (x < y)

/-- Predicates evaluate to `Option Bool`: `none` = UNKNOWN. -/
inductive IPred where
  | const (b : Option Bool)
  | cmp (op : CmpOp) (a b : IExpr)
  | nullTest (a : IExpr)
  | conj (p q : IPred)
  | disj (p q : IPred)
  | neg (p : IPred)
  deriving DecidableEq, Repr

/-- Normalized single-block plan: scan, filter, project. -/
structure Plan where
  table : String
  pred : IPred
  proj : List IExpr
  deriving DecidableEq, Repr

abbrev Database := String → Option Table

/-- Outer `none` = runtime error. -/
def IExpr.eval (r : Row) : IExpr → Option Value
  | .ref i => r[i]?
  | .const v => some v
  | .plus a b =>
    match a.eval r, b.eval r with
    | some (some x), some (some y) => if InInt64 (x + y) then some (some (x + y)) else none
    | some _, some _ => some none
    | _, _ => none

def obAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def obOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def IPred.evalStrict (r : Row) : IPred → Option (Option Bool)
  | .const b => some b
  | .cmp op a b =>
    match a.eval r, b.eval r with
    | some (some x), some (some y) => some (some (op.test x y))
    | some _, some _ => some none
    | _, _ => none
  | .nullTest a => (a.eval r).map fun v => some v.isNone
  | .conj p q =>
    match p.evalStrict r, q.evalStrict r with
    | some x, some y => some (obAnd x y)
    | _, _ => none
  | .disj p q =>
    match p.evalStrict r, q.evalStrict r with
    | some x, some y => some (obOr x y)
    | _, _ => none
  | .neg p => (p.evalStrict r).map fun x => x.map (!·)

def IPred.evalLenient (r : Row) : IPred → Option (Option Bool)
  | .const b => some b
  | .cmp op a b => IPred.evalStrict r (.cmp op a b)
  | .nullTest a => IPred.evalStrict r (.nullTest a)
  | .conj p q =>
    match p.evalLenient r, q.evalLenient r with
    | some (some false), _ => some (some false)
    | _, some (some false) => some (some false)
    | some x, some y => some (obAnd x y)
    | _, _ => none
  | .disj p q =>
    match p.evalLenient r, q.evalLenient r with
    | some (some true), _ => some (some true)
    | _, some (some true) => some (some true)
    | some x, some y => some (obOr x y)
    | _, _ => none
  | .neg p => (p.evalLenient r).map fun x => x.map (!·)

def IExpr.errs (r : Row) (e : IExpr) : Bool := (e.eval r).isNone

def IPred.anyErr (r : Row) : IPred → Bool
  | .const _ => false
  | .cmp _ a b => a.errs r || b.errs r
  | .nullTest a => a.errs r
  | .conj p q => p.anyErr r || q.anyErr r
  | .disj p q => p.anyErr r || q.anyErr r
  | .neg p => p.anyErr r

def project (r : Row) : List IExpr → Option Row
  | [] => some []
  | e :: es =>
    match e.eval r, project r es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def rows (pe : Row → Option (Option Bool)) (proj : Row → Option Row) :
    List Row → Option Table
  | [] => some []
  | r :: rs =>
    match pe r, rows pe proj rs with
    | some (some true), some rest => (proj r).map (· :: rest)
    | some _, some rest => some rest
    | _, _ => none

def Plan.runStrict (db : Database) (p : Plan) : Option Table :=
  (db p.table).bind fun rs => rows p.pred.evalStrict (fun r => project r p.proj) rs

def Plan.runLenient (db : Database) (p : Plan) : Option Table :=
  (db p.table).bind fun rs => rows p.pred.evalLenient (fun r => project r p.proj) rs

def Plan.mayError (db : Database) (p : Plan) : Prop :=
  match db p.table with
  | none => True
  | some rs => ∃ r ∈ rs, p.pred.anyErr r = true ∨ ∃ e ∈ p.proj, e.errs r = true

/-- IR semantics as a relation of permitted outcomes. -/
def irSem (p : Plan) : Semantics Database Table := fun db o =>
  (∃ t₀ t, o = .success t ∧
      (p.runStrict db = some t₀ ∨ p.runLenient db = some t₀) ∧ List.Perm t₀ t) ∨
  (o = .failure ∧ p.mayError db)

end Flowtract.Sql.IR
