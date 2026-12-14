import Lean
import Flowtract.Verify
import Verifier.Digest

/-!
# Verifier.Library — the declarations of the formal package a work package names

A work package gives the author of a proof the Lean text of the definitions the goals are
stated with and of lemmas that are usually needed. The list (`names`) is fixed and written
by hand; it is a selection for the reader, not a definition of what a proof may use (a
proof may use every declaration of the formal package and of Lean). The texts are read
from the source files of the formal package when this file is compiled and are part of the
executable: a definition with its documentation comment as written, a theorem with its
statement and without its proof. A name of the list that does not exist, or whose text
cannot be read, is an error of the compilation of this file, so the list cannot fall
behind the package.

This is program code: the texts are shown to the reader and take no part in any judgement.
-/

open Lean

namespace Verifier.Library

/-- One declaration of the formal package as a work package shows it. -/
structure Item where
  name : String
  /-- `definition` or `theorem`. -/
  kind : String
  /-- The content identity of the declaration (`Flowtract.Catalog.Decl.digest`). -/
  digest : String
  /-- The Lean text as written; of a theorem, without the proof. -/
  text : String
  deriving Repr

instance : ToExpr Item where
  toTypeExpr := .const ``Item []
  toExpr x := mkApp4 (.const ``Item.mk []) (toExpr x.name) (toExpr x.kind) (toExpr x.digest)
    (toExpr x.text)

open Flowtract Flowtract.Sql Flowtract.Verify in
/-- The selection, in the order it is shown. -/
def names : List Name :=
  [ -- values, rows, tables
    ``SqlType, ``Datum, ``Value, ``Value.null, ``Value.int, ``Value.bool, ``Row, ``Table,
    ``Flowtract.Sql.Schema, ``Database, ``SqlError, ``Res, ``Value.asBool, ``Value.ofBool,
    ``and3, ``or3, ``not3, ``Pointwise, ``Pointwise.left, ``Pointwise.right,
    -- outcomes
    ``Flowtract.Outcome, ``Semantics,
    -- expressions and queries
    ``FnRef, ``Signature, ``Flowtract.Sql.Expr, ``Query, ``Query.OrderFree, ``Ctx, ``Env,
    ``okAll, ``Expr.Sem, ``Expr.SemAll, ``Query.RowSem, ``Query.RowErr, ``Query.Fails,
    ``srcCore, ``srcSem,
    -- the functions of the registry
    ``Registry.Apply, ``Registry.entry, ``SigSpec.RuleFor, ``FnBody.Rule, ``FnSem.Rel,
    ``eagerLift, ``Registry.core, ``andSpec, ``orSpec, ``notSpec, ``lessSpec, ``equalSpec,
    ``addSpec, ``absSpec, ``isNullSpec, ``connSig', ``connRule, ``connValues, ``Conn,
    ``Conn.op, ``Conn.absorbing, ``Conn.strict, ``Conn.Out, ``cmpInt, ``cmpBool, ``notBool,
    ``addInt, ``absInt, ``isNullAny, ``SigSpec.ofStrict1, ``SigSpec.ofStrict2, ``strict1,
    ``strict2, ``lessD, ``equalD, ``notD, ``addD, ``absD, ``isNullFn,
    ``Registry.apply_fn, ``Registry.apply_eager, ``Registry.apply_form, ``eagerLift_okAll,
    ``core_consistent,
    -- requirements and assumptions
    ``ReqDef, ``AssumptionDef, ``AssumptionDef.holds, ``restrictTo,
    -- the model of a run and the goals
    ``Flowtract.Schema.Table, ``Flowtract.Schema.Column, ``Flowtract.Schema.Table.modelSchema,
    ``Flowtract.Pipeline.NodeProgram, ``Flowtract.Pipeline.ClosureNode, ``Model,
    ``Model.programs, ``coreEnv, ``modelSem, ``schemaAssumption, ``inputsConform, ``Admissible,
    ``postGoal, ``successGoal, ``satGoal,
    -- lemmas about the goals
    ``inputsConform_iff, ``Admissible.mono, ``postGoal_mono, ``successGoal_mono, ``satGoal_nil,
    ``modelSem_single, ``postGoal_single ]

/-- The text of a theorem up to its proof: cut before the first `:=` after the keyword. -/
def statementOnly (text : String) : String :=
  match text.splitOn "theorem " with
  | before :: rest@(_ :: _) =>
    let after := "theorem ".intercalate rest
    match after.splitOn ":=" with
    | statement :: _ :: _ => before ++ "theorem " ++ statement.trimAsciiEnd.copy
    | _ => text
  | _ => text

open Lean Elab Term Meta in
/-- The items of `names`, read from the environment and the source files this file is
compiled with. -/
elab "library_items%" : term => do
  let env ← getEnv
  let mut files : Std.HashMap Name (Array String) := {}
  let mut items : Array Item := #[]
  let x ← Verifier.Digest.extraction env (fun n => (`Flowtract).isPrefixOf n) {} names
  for n in names do
    let some ci := env.find? n | throwError "library: no declaration {n}"
    let some m := Verifier.Kernel.moduleOf env n | throwError "library: {n} has no module"
    let lines ← match files[m]? with
      | some ls => pure ls
      | none =>
        let file := modToFilePath "." m "lean"
        let text ← IO.FS.readFile file
        let ls := ((text.replace "\r\n" "\n").splitOn "\n").toArray
        files := files.insert m ls
        pure ls
    let some r ← findDeclarationRanges? n | throwError "library: no position of {n}"
    let (a, b) := (r.range.pos.line, r.range.endPos.line)
    if a = 0 || b < a || b > lines.size then throwError "library: position of {n} is outside its file"
    let text := "\n".intercalate (lines.extract (a - 1) b).toList
    let isThm := ci matches .thmInfo _
    let some d := x.decls.find? (·.entry.name == n.toString)
      | throwError "library: {n} could not be read"
    items := items.push
      { name := n.toString, kind := if isThm then "theorem" else "definition", digest := d.digest
        text := if isThm then statementOnly text else text }
  return toExpr items.toList

/-- **The declarations of the formal package a work package shows.** -/
def items : List Item := library_items%

end Verifier.Library
