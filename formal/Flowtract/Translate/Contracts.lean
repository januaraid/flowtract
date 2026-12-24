import Flowtract.Schema.Json
import Flowtract.Translate.Delivered

/-!
# Flowtract.Translate.Contracts — the hand-over form of the contracts (`flowtract-contracts/1`)

The contracts of a project are a constant of type `List Core.Contract` in its Lean project. A
contract contains propositions, so only the part that is data travels between the program that reads
the constant (`flowtract-model`) and the one that converts:

    {"schema":"flowtract-contracts/1",
     "contracts":[{"fn":"ML.PREDICT","model":"p.d.m","form":"rowwise",
                   "input":[<type>],"inputNames":["id"],"placement":"after","output":[{"name":"y","type":<type>}],
                   "consts":[<type>],"rows":{"min":1,"max":null},
                   "same":{"scope":"statement","columns":null},"digest":"<sha-256>"}]}

    <type> = {"kind":"INT64"} | {"kind":"ARRAY","element":<type>}
           | {"kind":"STRUCT","fields":[{"name":"f","type":<type>}]}

The position in the array is the position in the constant. `digest` identifies the whole contract,
its propositions and what they refer to included. `inputNames` is empty where the contract
names no input column, `placement` is null where the contract does not state it, and the name of the output of a form that is no table function is the empty text.
The members of an object are found by name; their order says nothing.

**The document is checked against the constant.** That the data are those of the constant is a
statement the kernel checks with the goals (`Delivered.ContractsOk`): a mistake of the reading or
of the transport can make a verification fail, and cannot make one be established about another
contract.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Json)
open Flowtract.Schema (membersOf strOf arrOf natOfText?)
open Flowtract.GoogleSql.Core (SqlType Form Callee RowCount Same Scope)

/-- 意味: 契約の受け渡しの形式の名前。 -/
def contractsFormat : String := "flowtract-contracts/1"

/-! ## Writing -/

mutual
/-- 意味: 値の型を、受け渡しの形式の JSON の値として書いたもの。 -/
def typeJson : SqlType → Json
  | .array t => .obj [("kind", .str "ARRAY"), ("element", typeJson t)]
  | .struct fs => .obj [("kind", .str "STRUCT"), ("fields", .arr (fieldsJson fs))]
  | t => .obj [("kind", .str t.text)]
def fieldsJson : List (String × SqlType) → List Json
  | [] => []
  | (n, t) :: fs => .obj [("name", .str n), ("type", typeJson t)] :: fieldsJson fs
end

def namedJson (l : List (String × SqlType)) : Json := .arr (fieldsJson l)

def formName : Form → String
  | .scalar .. => "scalar" | .aggregate .. => "aggregate" | .window .. => "window" | .rowwise .. => "rowwise" | .table .. => "table"

def optNat : Option Nat → Json
  | some n => .num (toString n)
  | none => .null

/-- 意味: 契約のデータの部分を、受け渡しの形式の JSON の値として書いたもの。 -/
def ContractDecl.toJson (c : ContractDecl) : Json :=
  .obj [("fn", .str c.callee.fn), ("model", (c.callee.model.map .str).getD .null), ("form", .str (formName c.form)),
    ("input", .arr (c.form.input.map typeJson)), ("inputNames", .arr (c.inputs.map .str)),
    ("placement", match c.placement with | none => .null | some .before => .str "before" | some .after => .str "after"),
    ("output", namedJson (match c.form with | .rowwise _ o | .table _ o => o | f => f.output.map ("", ·))),
    ("consts", .arr (c.consts.map typeJson)),
    ("rows", .obj [("min", .num (toString c.rows.min)), ("max", optNat c.rows.max)]),
    ("same", match c.same with
      | none => .null
      | some s => .obj [("scope", .str (match s.scope with | .statement => "statement" | .run => "run")),
          ("columns", (s.columns.map fun l => .arr (l.map fun n => .num (toString n))).getD .null)]),
    ("digest", .str c.digest)]

/-- 意味: 契約の並びを、受け渡しの文書として書いたもの。 -/
def contractsJson (cs : List ContractDecl) : Json :=
  .obj [("schema", .str contractsFormat), ("contracts", .arr (cs.map (·.toJson)))]

/-! ## Reading -/

def simpleTypes : List SqlType :=
  [.bool, .int64, .numeric, .bignumeric, .float64, .string, .bytes, .date, .time, .datetime, .timestamp, .interval, .json, .geography,
    .range .date, .range .datetime, .range .timestamp]

/-- 意味: 受け渡しの形式の JSON の値から、値の型を読む。`fuel` は入れ子の深さの残り。 -/
def typeOfJson : (fuel : Nat) → Json → Except String SqlType
  | 0, _ => .error Schema.nestedTooDeeply
  | fuel + 1, j => match (match j with | .obj fs => fs.lookup "kind" | _ => none) with
    | some (.str "ARRAY") => do
      match (← membersOf "type" ["kind", "element"] j).lookup "element" with
      | some e => (typeOfJson fuel e).map .array
      | none => .error "type: another shape"
    | some (.str "STRUCT") => do
      let fs ← (← arrOf "type" "fields" (← membersOf "type" ["kind", "fields"] j)).mapM fun f => do
        let g ← membersOf "a field of a STRUCT" ["name", "type"] f
        match g.lookup "type" with
        | some t => .ok (← strOf "a field of a STRUCT" "name" g, ← typeOfJson fuel t)
        | none => .error "a field of a STRUCT has another shape"
      .ok (.struct fs)
    | some (.str k) => do
      let _ ← membersOf "type" ["kind"] j
      match simpleTypes.find? (·.text = k) with
      | some t => .ok t
      | none => .error ("type: unknown kind " ++ k)
    | _ => .error "type: another shape"

def natOf : Json → Except String Nat
  | .num t => match natOfText? t with
    | some n => .ok n
    | none => .error "not a decimal natural number"
  | _ => .error "not a number"

def optNatOf : Json → Except String (Option Nat)
  | .null => .ok none
  | j => (natOf j).map some

/-- The member `k`. -/
def memberOf (what k : String) (fs : List (String × Json)) : Except String Json :=
  match fs.lookup k with
  | some j => .ok j
  | none => .error (what ++ ": member " ++ k ++ " is missing")

def formOf (kind : String) (input : List SqlType) (output : List (String × SqlType)) : Except String Form :=
  match kind, output with
  | "scalar", [("", t)] => .ok (.scalar input t)
  | "aggregate", [("", t)] => .ok (.aggregate input t)
  | "window", [("", t)] => .ok (.window input t)
  | "rowwise", o => .ok (.rowwise input o)
  | "table", o => .ok (.table input o)
  | k, _ => .error ("form: " ++ k ++ " with this output is unknown")

/-- 意味: 受け渡しの形式の JSON の値から、`i` 番目の契約のデータの部分を読む。 -/
def ContractDecl.ofJson (i : Nat) (j : Json) : Except String ContractDecl := do
  let what := "contract " ++ toString i
  let fs ← membersOf what ["fn", "model", "form", "input", "inputNames", "placement", "output", "consts", "rows", "same", "digest"] j
  let types (k : String) : Except String (List SqlType) := do (← arrOf what k fs).mapM (typeOfJson Schema.maxDepth)
  let model ← match fs.lookup "model" with
    | some .null => pure none
    | some (.str m) => pure (some m)
    | _ => .error (what ++ ": member model is neither null nor a text")
  let output ← match ← typeOfJson (Schema.maxDepth + 1) (.obj [("kind", .str "STRUCT"), ("fields", .arr (← arrOf what "output" fs))]) with
    | .struct o => pure o
    | _ => .error (what ++ ": output")
  let form ← formOf (← strOf what "form" fs) (← types "input") output
  let inputs ← (← arrOf what "inputNames" fs).mapM fun
    | .str s => pure s
    | _ => .error (what ++ ": an input name is not a text")
  let placement ← match fs.lookup "placement" with
    | some .null => pure none
    | some (.str "before") => pure (some GoogleSql.Core.Placement.before)
    | some (.str "after") => pure (some GoogleSql.Core.Placement.after)
    | _ => .error (what ++ ": member placement is neither null nor before nor after")
  let r ← membersOf (what ++ ".rows") ["min", "max"] (← memberOf what "rows" fs)
  let rows : RowCount := ⟨← natOf (← memberOf what "min" r), ← optNatOf (← memberOf what "max" r)⟩
  let same ← match ← memberOf what "same" fs with
    | .null => pure none
    | j => do
      let g ← membersOf (what ++ ".same") ["scope", "columns"] j
      let s ← strOf what "scope" g
      let scope ← if s = "statement" then pure Scope.statement else if s = "run" then pure Scope.run else .error (what ++ ": unknown scope " ++ s)
      let columns ← match ← memberOf what "columns" g with
        | .null => pure none
        | .arr l => some <$> l.mapM natOf
        | _ => .error (what ++ ": columns")
      pure (some (⟨scope, columns⟩ : Same))
  pure { index := i, callee := ⟨← strOf what "fn" fs, model⟩, form, inputs, placement, consts := ← types "consts", rows, same, digest := ← strOf what "digest" fs }

/-- 意味: 受け渡しの文書から、契約の並びを読む。形の違う文書は断る。 -/
def contractsOfJson (j : Json) : Except String (List ContractDecl) := do
  let fs ← membersOf "contracts" ["schema", "contracts"] j
  if (← strOf "contracts" "schema" fs) ≠ contractsFormat then .error "contracts: unknown format"
  (← arrOf "contracts" "contracts" fs).zipIdx.mapM fun x => ContractDecl.ofJson x.2 x.1

/-! ## An example -/

/-- 例に使う契約。 -/
def exampleContracts : List ContractDecl :=
  [{ index := 0, callee := ⟨"ML.PREDICT", some "p.d.m"⟩, form := .rowwise [.int64, .struct [("a", .array .string)]] [("y", .float64)],
     inputs := ["id", "s"], placement := some .before, consts := [.struct [("threshold", .float64)]], rows := ⟨1, some 1⟩, same := some ⟨.statement, some [0]⟩, digest := "d" },
   { index := 1, callee := ⟨"AI.GENERATE", none⟩, form := .scalar [.string] (.struct [("result", .string)]), consts := [], rows := {},
     same := some ⟨.run, none⟩, digest := "e" }]

/-- 題名: 例: 契約のデータの部分は、JSON に書いて読み戻すと元のとおりになる -/
theorem example_contracts_roundtrip : (match contractsOfJson (contractsJson exampleContracts) with
    | .ok l => decide (l = exampleContracts)
    | .error _ => false) = true := by decide +kernel

end Flowtract.Translate
