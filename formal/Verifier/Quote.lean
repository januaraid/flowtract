import Lean
import Flowtract.Verify
import Flowtract.Verify.Certificate

/-!
# Verifier.Quote — the data of a run as Lean terms

A theorem is checked against the goal of the run, and the goal contains the model
(`Flowtract.Verify.Program`). Two terms are built here from the value
`Flowtract.Verify.modelOf` gives for the translation of the run.

**`quoteTree` — the only quoting of run data that is trusted.** It writes a value of
`Flowtract.Verify.Tree` (numbers, texts, lists) as a term: a numeral, a string literal, the
two list constructors and the three constructors of `Tree`; nothing else. The verifier
applies it to `Program.toTree m` (computed by the compiled code of the specification's
definition) and to the trees of the requirement systems and of the evidence it read.
Trusted and not proved: that `quoteTree t` is a closed term whose value is `t`, and that
the compiled code computes `Program.toTree m` as the definition says. The functions are
short enough to be read.

**`toExpr m` — the model term, which is not trusted.** The instances below (those Lean
derives, and one written by hand for a double, which is written by its bits) build the model as a term
`M` of constructor applications and literals. Nothing is believed about `M`: the kernel must accept a
theorem `Program.toTree M = T` for the tree literal `T` (`Verifier.Facts.certify`), and every
theorem of the evidence is checked as a proof of the goal stated over `T`
(`Flowtract.Verify.certPost` …), which by `Program.toTree_injective` is the goal of the one
model whose tree is `T`. A defect of these instances makes the kernel reject the
certificate (the run ends as a failure of the tool) or changes nothing.
-/

open Lean

namespace Verifier

open Flowtract GoogleSql.Core Translate

/-- A double by its bits. -/
instance : ToExpr Float.Model where
  toExpr x := .app (.const ``Float.Model.ofBits []) (toExpr x.toBits)
  toTypeExpr := .const ``Float.Model []

deriving instance ToExpr for Schema.Mode
deriving instance ToExpr for Schema.ColType, Schema.Field
deriving instance ToExpr for Schema.Column
deriving instance ToExpr for Schema.PartitionUnit
deriving instance ToExpr for Schema.Expiry
deriving instance ToExpr for Schema.Table
deriving instance ToExpr for RangeOf
deriving instance ToExpr for SqlType
deriving instance ToExpr for Datum
deriving instance ToExpr for DatePart
deriving instance ToExpr for NormalForm
deriving instance ToExpr for TextFn
deriving instance ToExpr for Weekday
deriving instance ToExpr for TimePart
deriving instance ToExpr for TimeFn
deriving instance ToExpr for IntervalFn
deriving instance ToExpr for RangeFn
deriving instance ToExpr for NumberFn
deriving instance ToExpr for ArrFn
deriving instance ToExpr for CastFn
deriving instance ToExpr for OtherFn
deriving instance ToExpr for TypeLimit
deriving instance ToExpr for Conv
deriving instance ToExpr for NestedFn
deriving instance ToExpr for HashFn
deriving instance ToExpr for LibFn
deriving instance ToExpr for TextFact
deriving instance ToExpr for NumberFact
deriving instance ToExpr for ArrFact
deriving instance ToExpr for CastFact
deriving instance ToExpr for JsonFact
deriving instance ToExpr for TimeFact
deriving instance ToExpr for OtherFact
deriving instance ToExpr for GeoFact
deriving instance ToExpr for CryptFact
deriving instance ToExpr for SketchFact
deriving instance ToExpr for TwofoldFact
deriving instance ToExpr for TypedKind
deriving instance ToExpr for TypedFact
deriving instance ToExpr for BuiltinFn
deriving instance ToExpr for Fn
deriving instance ToExpr for Dir
deriving instance ToExpr for JoinKind
deriving instance ToExpr for SubKind
deriving instance ToExpr for Callee
deriving instance ToExpr for GoogleSql.Core.Expr
deriving instance ToExpr for BitOp
deriving instance ToExpr for Stat
deriving instance ToExpr for PairStat
deriving instance ToExpr for Sketch
deriving instance ToExpr for AggLib
deriving instance ToExpr for AggMods
deriving instance ToExpr for AggFn
deriving instance ToExpr for Bnd
deriving instance ToExpr for Frame
deriving instance ToExpr for FreshFn
deriving instance ToExpr for PosFn
deriving instance ToExpr for WinFn
deriving instance ToExpr for AggCall
deriving instance ToExpr for Span
deriving instance ToExpr for Rel
deriving instance ToExpr for Gate
deriving instance ToExpr for Delivery
deriving instance ToExpr for Node
deriving instance ToExpr for Form
deriving instance ToExpr for Scope
deriving instance ToExpr for Same
deriving instance ToExpr for RowCount
deriving instance ToExpr for FixedValue
deriving instance ToExpr for Fixed
deriving instance ToExpr for Placement
deriving instance ToExpr for GoogleSql.Core.Gives
deriving instance ToExpr for GoogleSql.Core.OutsideEffect
deriving instance ToExpr for ContractDecl
deriving instance ToExpr for GoogleSql.Core.Made
deriving instance ToExpr for GoogleSql.Core.Output
deriving instance ToExpr for GoogleSql.Core.Update
deriving instance ToExpr for Stage
deriving instance ToExpr for Verify.Program
deriving instance ToExpr for Verify.Model
deriving instance ToExpr for Verify.WitnessRows

mutual
/-- **A tree as a term**: `Tree.nat` of a numeral, `Tree.str` of a string literal,
`Tree.node` of a list of trees. This and `quoteTrees` are the whole trusted quoting. -/
def quoteTree : Verify.Tree → Lean.Expr
  | .nat n => .app (.const ``Verify.Tree.nat []) (.lit (.natVal n))
  | .str s => .app (.const ``Verify.Tree.str []) (.lit (.strVal s))
  | .node children => .app (.const ``Verify.Tree.node []) (quoteTrees children)
/-- A list of trees as a term: `List.nil` and `List.cons` at the type `Tree`. -/
def quoteTrees : List Verify.Tree → Lean.Expr
  | [] => .app (.const ``List.nil [.zero]) (.const ``Verify.Tree [])
  | t :: rest =>
    mkApp3 (.const ``List.cons [.zero]) (.const ``Verify.Tree []) (quoteTree t) (quoteTrees rest)
end

/-- A list literal of the element type `ty`. -/
def listExpr (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons [.zero]) ty x acc)
    (.app (.const ``List.nil [.zero]) ty)

end Verifier
