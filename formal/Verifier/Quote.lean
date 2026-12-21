import Lean
import Flowtract.Verify
import Flowtract.Verify.Certificate

/-!
# Verifier.Quote — the data of a run as Lean terms

A theorem is checked against the goal of the run, and the goal contains the model
(`Flowtract.Verify.Model`). Two terms are built here from the value
`Flowtract.Verify.modelOf` gives for the translation of the run.

**`quoteTree` — the only quoting of run data that is trusted.** It writes a value of
`Flowtract.Verify.Tree` (numbers, texts, lists) as a term: a numeral, a string literal, the
two list constructors and the three constructors of `Tree`; nothing else. The verifier
applies it to `Model.toTree m` (computed by the compiled code of the specification's
definition) and to the trees of the requirement systems and of the evidence it read.
Trusted and not proved: that `quoteTree t` is a closed term whose value is `t`, and that
the compiled code computes `Model.toTree m` as the definition says. The functions are
short enough to be read.

**`toExpr m` — the model term, which is not trusted.** The instances below (those Lean
derives for the plain types, and three written by hand for the nested types `ColType` with
`Field` and `GoogleSql.Expr`) build the model as a term `M` of constructor applications and
literals. Nothing is believed about `M`: the kernel must accept a theorem
`Model.toTree M = T` for the tree literal `T` (`Verifier.Facts.certify`), and every
theorem of the evidence is checked as a proof of the goal stated over `T`
(`Flowtract.Verify.certPost` …), which by `Model.toTree_injective` is the goal of the one
model whose tree is `T`. A defect of these instances makes the kernel reject the
certificate (the run ends as a failure of the tool) or changes nothing.
-/

open Lean

namespace Verifier

open Flowtract Flowtract.Pipeline

deriving instance ToExpr for Schema.Mode
deriving instance ToExpr for GoogleSql.SqlType
deriving instance ToExpr for GoogleSql.Datum
deriving instance ToExpr for GoogleSql.Signature
deriving instance ToExpr for GoogleSql.FnRef
deriving instance ToExpr for UpdateMethod
deriving instance ToExpr for FullRefresh
deriving instance ToExpr for Incremental
deriving instance ToExpr for NodeProgram
deriving instance ToExpr for ClosureNode

mutual
/-- **A tree as a term**: `Tree.nat` of a numeral, `Tree.str` of a string literal,
`Tree.node` of a list of trees. This and `quoteTrees` are the whole trusted quoting. -/
def quoteTree : Verify.Tree → Expr
  | .nat n => .app (.const ``Verify.Tree.nat []) (.lit (.natVal n))
  | .str s => .app (.const ``Verify.Tree.str []) (.lit (.strVal s))
  | .node children => .app (.const ``Verify.Tree.node []) (quoteTrees children)
/-- A list of trees as a term: `List.nil` and `List.cons` at the type `Tree`. -/
def quoteTrees : List Verify.Tree → Expr
  | [] => .app (.const ``List.nil [.zero]) (.const ``Verify.Tree [])
  | t :: rest =>
    mkApp3 (.const ``List.cons [.zero]) (.const ``Verify.Tree []) (quoteTree t) (quoteTrees rest)
end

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

partial def sqlExpr : GoogleSql.Expr → Expr
  | .col i => .app (.const ``GoogleSql.Expr.col []) (toExpr i)
  | .lit t v => mkApp2 (.const ``GoogleSql.Expr.lit []) (toExpr t) (toExpr (α := Option GoogleSql.Datum) v)
  | .call f sig args =>
    mkApp3 (.const ``GoogleSql.Expr.call []) (toExpr f) (toExpr sig)
      (listExpr (.const ``GoogleSql.Expr []) (args.map sqlExpr))

instance : ToExpr GoogleSql.Expr where
  toExpr := sqlExpr
  toTypeExpr := .const ``GoogleSql.Expr []

deriving instance ToExpr for GoogleSql.Query
deriving instance ToExpr for Verify.Model

end Verifier
