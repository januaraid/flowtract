import Lean
import Flowtract.Verify

/-!
# Verifier.Quote — the model of a run as a Lean term

The verifier compares the type of a theorem with the goal of the run. The goal contains the
model (`Flowtract.Verify.Model`) as a term; this file builds that term from the value
`Flowtract.Verify.modelOf` gives for the translation of the run.

**This is program code and a trust boundary**: that `toExpr m` is a closed term whose value
is `m` is not proved. The term is a tree of constructor applications and literals, built by
the instances below — the instances Lean derives for the plain types, and three written by
hand for the nested types (`ColType` with `Field`, `Sql.Expr`), which follow the same
pattern. The verifier also has the kernel check that the goal built with it is a
well-typed proposition before anything is compared with it.
-/

open Lean

namespace Verifier

open Flowtract Flowtract.Pipeline

deriving instance ToExpr for Schema.Mode
deriving instance ToExpr for Sql.SqlType
deriving instance ToExpr for Sql.Datum
deriving instance ToExpr for Sql.Signature
deriving instance ToExpr for Sql.FnRef
deriving instance ToExpr for UpdateMethod
deriving instance ToExpr for FullRefresh
deriving instance ToExpr for Incremental
deriving instance ToExpr for NodeProgram
deriving instance ToExpr for ClosureNode

/-- A list literal of the element type `ty`. -/
def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons [.zero]) ty x acc)
    (.app (.const ``List.nil [.zero]) ty)

mutual
partial def colTypeExpr : Schema.ColType → Expr
  | .bool => .const ``Schema.ColType.bool []
  | .int64 => .const ``Schema.ColType.int64 []
  | .float64 => .const ``Schema.ColType.float64 []
  | .numeric => .const ``Schema.ColType.numeric []
  | .bignumeric => .const ``Schema.ColType.bignumeric []
  | .string => .const ``Schema.ColType.string []
  | .bytes => .const ``Schema.ColType.bytes []
  | .date => .const ``Schema.ColType.date []
  | .time => .const ``Schema.ColType.time []
  | .datetime => .const ``Schema.ColType.datetime []
  | .timestamp => .const ``Schema.ColType.timestamp []
  | .interval => .const ``Schema.ColType.interval []
  | .json => .const ``Schema.ColType.json []
  | .geography => .const ``Schema.ColType.geography []
  | .range e => .app (.const ``Schema.ColType.range []) (colTypeExpr e)
  | .struct fs =>
    .app (.const ``Schema.ColType.struct [])
      (listExpr (.const ``Schema.Field []) (fs.map fieldExpr))
  | .other n => .app (.const ``Schema.ColType.other []) (toExpr n)
partial def fieldExpr : Schema.Field → Expr
  | .mk n t m => mkApp3 (.const ``Schema.Field.mk []) (toExpr n) (colTypeExpr t) (toExpr m)
end

instance : ToExpr Schema.ColType where
  toExpr := colTypeExpr
  toTypeExpr := .const ``Schema.ColType []

deriving instance ToExpr for Schema.Column
deriving instance ToExpr for Schema.Table

partial def sqlExpr : Sql.Expr → Expr
  | .col i => .app (.const ``Sql.Expr.col []) (toExpr i)
  | .lit t v => mkApp2 (.const ``Sql.Expr.lit []) (toExpr t) (toExpr (α := Option Sql.Datum) v)
  | .call f sig args =>
    mkApp3 (.const ``Sql.Expr.call []) (toExpr f) (toExpr sig)
      (listExpr (.const ``Sql.Expr []) (args.map sqlExpr))

instance : ToExpr Sql.Expr where
  toExpr := sqlExpr
  toTypeExpr := .const ``Sql.Expr []

deriving instance ToExpr for Sql.Query
deriving instance ToExpr for Verify.Model

end Verifier
