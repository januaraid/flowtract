import Flowtract.Schema.Json
import Flowtract.Translate.Delivered

/-!
# Flowtract.Translate.Contracts — the hand-over form of the contracts (`flowtract-contracts/3`)

The contracts of a project are a constant of type `List Core.Contract` in its Lean project. A
contract contains propositions, so only the part that is data travels between the program that reads
the constant (`flowtract-model`) and the one that converts:

    {"schema":"flowtract-contracts/3",
     "contracts":[{"fn":"ML.PREDICT","model":"p.d.m","variant":"","form":"rowwise",
                   "input":[<type>],"tables":null,"inputNames":["id"],"placement":"after","output":[{"name":"y","type":<type>}],
                   "consts":[<type>],"options":[""],
                   "fixed":[{"argument":0,"field":"top_k","value":{"int":5,"negative":false}}],"rows":{"min":1,"max":null},
                   "same":{"scope":"statement","columns":null},"digest":"<sha-256>",
                   "effect":{"statement":"p.d.load","reads":["p.d.t"],"table":"p.d.u","made":false,"result":null}}]}

    <type> = {"kind":"INT64"} | {"kind":"ARRAY","element":<type>}
           | {"kind":"STRUCT","fields":[{"name":"f","type":<type>}]}

The position in the array is the position in the constant. `digest` identifies the whole contract,
its propositions and what they refer to included. `tables` is given for the form `tables` only: the number of
columns of each table, whose types `input` lists one table after the other. `options` holds the names of the constant arguments as the contract
writes them, `fixed` the values of constant arguments it states (`field` is empty for the argument itself; a value is true, false, a text or a whole number with its sign apart). `inputNames` is empty where the contract
names no input column, `placement` is null where the contract does not state it, and the name of the output of a form that is no table function is the empty text.
`effect` is left out where the contract states none; of its members `table` and `result` at least one is null; both are where it gives nothing. `made` is true where the processing makes or replaces the table, and false where it changes only its rows.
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
def contractsFormat : String := "flowtract-contracts/3"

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
  | .tables .. => "tables"

def optNat : Option Nat → Json
  | some n => .num (toString n)
  | none => .null

/-- 意味: 契約が前提とする、定数の引数の値 1 つを、JSON の値として書いたもの。 -/
def fixedJson (x : GoogleSql.Core.Fixed) : Json :=
  .obj [("argument", .num (toString x.arg)), ("field", .str x.field),
    ("value", match x.value with | .bool b => .bool b | .int i => .obj [("int", .num (toString i.natAbs)), ("negative", .bool (decide (i < 0)))] | .text s => .str s)]

/-- 意味: 契約の述べる効果の項目。無ければ、項目を書かない。 -/
def effectJson : Option GoogleSql.Core.OutsideEffect → List (String × Json)
  | none => []
  | some e => [("effect", .obj [("statement", .str e.statement), ("reads", .arr (e.reads.map .str)),
      ("table", (e.gives.table?.map .str).getD .null), ("made", .bool e.gives.makes),
      ("result", match e.gives with | .result i => .num (toString i) | _ => .null)])]

/-- 意味: 契約のデータの部分を、受け渡しの形式の JSON の値として書いたもの。 -/
def ContractDecl.toJson (c : ContractDecl) : Json :=
  .obj ([("fn", .str c.callee.fn), ("model", (c.callee.model.map .str).getD .null), ("variant", .str c.callee.variant), ("form", .str (formName c.form)),
    ("input", .arr ((match c.form with | .tables is _ => is.flatten | f => f.input).map typeJson)),
    ("tables", match c.form with | .tables is _ => .arr (is.map fun t => .num (toString t.length)) | _ => .null), ("inputNames", .arr (c.inputs.map .str)),
    ("placement", match c.placement with | none => .null | some .before => .str "before" | some .after => .str "after"),
    ("output", namedJson (match c.form with | .rowwise _ o | .table _ o | .tables _ o => o | f => f.output.map ("", ·))),
    ("consts", .arr (c.consts.map typeJson)), ("options", .arr (c.options.map .str)), ("fixed", .arr (c.fixed.map fixedJson)),
    ("rows", .obj [("min", .num (toString c.rows.min)), ("max", optNat c.rows.max)]),
    ("same", match c.same with
      | none => .null
      | some s => .obj [("scope", .str (match s.scope with | .statement => "statement" | .run => "run" | .apart n => "run, apart from the later reading of " ++ n)),
          ("columns", (s.columns.map fun l => .arr (l.map fun n => .num (toString n))).getD .null)]),
    ("digest", .str c.digest)] ++ effectJson c.effect ++ if c.made then [("made", .bool true)] else [])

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

/-- `l` cut into tables of the given widths; nothing may be left over. -/
def tablesOfWidths : List SqlType → List Nat → Except String (List (List SqlType))
  | [], [] => .ok []
  | _ :: _, [] => .error "form: columns that belong to no table"
  | l, n :: ns => if l.length < n then .error "form: a table with fewer columns than stated" else (tablesOfWidths (l.drop n) ns).map (l.take n :: ·)

def formOf (kind : String) (input : List SqlType) (tables : Option (List Nat)) (output : List (String × SqlType)) : Except String Form :=
  match kind, tables, output with
  | "scalar", none, [("", t)] => .ok (.scalar input t)
  | "aggregate", none, [("", t)] => .ok (.aggregate input t)
  | "window", none, [("", t)] => .ok (.window input t)
  | "rowwise", none, o => .ok (.rowwise input o)
  | "table", none, o => .ok (.table input o)
  | "tables", some ns, o => do .ok (.tables (← tablesOfWidths input ns) o)
  | k, _, _ => .error ("form: " ++ k ++ " with this output is unknown")

/-- 意味: 受け渡しの形式の JSON の値から、契約が前提とする、定数の引数の値 1 つを読む。 -/
def fixedOf (what : String) (j : Json) : Except String GoogleSql.Core.Fixed := do
  let g ← membersOf what ["argument", "field", "value"] j
  let value ← match ← memberOf what "value" g with
    | .bool b => pure (GoogleSql.Core.FixedValue.bool b)
    | .str s => pure (.text s)
    | j => do
      let i ← membersOf what ["int", "negative"] j
      let n ← natOf (← memberOf what "int" i)
      match ← memberOf what "negative" i with
        | .bool b => pure (.int (if b then -(n : Int) else n))
        | _ => .error (what ++ ": negative")
  pure ⟨← natOf (← memberOf what "argument" g), ← strOf what "field" g, value⟩

/-- 意味: 受け渡しの形式の JSON の値から、`i` 番目の契約のデータの部分を読む。 -/
def ContractDecl.ofJson (i : Nat) (j : Json) : Except String ContractDecl := do
  let what := "contract " ++ toString i
  -- the member `effect` is there only if the contract states one
  let more := match j with
    | .obj fs => if (fs.lookup "effect").isSome then ["effect"] else []
    | _ => []
  let fs ← membersOf what (["fn", "model", "variant", "form", "input", "tables", "inputNames", "placement", "output", "consts", "options", "fixed", "rows", "same", "digest"] ++ more) j
  let types (k : String) : Except String (List SqlType) := do (← arrOf what k fs).mapM (typeOfJson Schema.maxDepth)
  let model ← match fs.lookup "model" with
    | some .null => pure none
    | some (.str m) => pure (some m)
    | _ => .error (what ++ ": member model is neither null nor a text")
  let output ← match ← typeOfJson (Schema.maxDepth + 1) (.obj [("kind", .str "STRUCT"), ("fields", .arr (← arrOf what "output" fs))]) with
    | .struct o => pure o
    | _ => .error (what ++ ": output")
  let tables ← match fs.lookup "tables" with
    | some .null => pure none
    | some (.arr l) => some <$> l.mapM natOf
    | _ => .error (what ++ ": member tables is neither null nor a list")
  let form ← formOf (← strOf what "form" fs) (← types "input") tables output
  let inputs ← (← arrOf what "inputNames" fs).mapM fun
    | .str s => pure s
    | _ => .error (what ++ ": an input name is not a text")
  let options ← (← arrOf what "options" fs).mapM fun
    | .str s => pure s
    | _ => .error (what ++ ": an option name is not a text")
  let fixed ← (← arrOf what "fixed" fs).mapM (fixedOf (what ++ ".fixed"))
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
  let effect ← match fs.lookup "effect" with
    | none => pure none
    | some j => do
      let g ← membersOf (what ++ ".effect") ["statement", "reads", "table", "made", "result"] j
      let reads ← (← arrOf what "reads" g).mapM fun
        | .str t => pure t
        | _ => .error (what ++ ": a table that is read is not a text")
      let gives ← match ← memberOf what "table" g, ← memberOf what "made" g, ← memberOf what "result" g with
        | .str t, .bool made, .null => pure (if made then GoogleSql.Core.Gives.newTable t else .table t)
        | .null, .bool false, .null => pure .nothing
        | .null, .bool false, j => (natOf j).map GoogleSql.Core.Gives.result
        | _, _, _ => .error (what ++ ": two places for the result")
      pure (some (⟨← strOf what "statement" g, reads, gives⟩ : GoogleSql.Core.OutsideEffect))
  pure { index := i, callee := ⟨← strOf what "fn" fs, model, ← strOf what "variant" fs⟩, form, inputs, placement, consts := ← types "consts", options, rows, same, digest := ← strOf what "digest" fs, effect, fixed }

/-- 意味: 受け渡しの文書から、契約の並びを読む。形の違う文書は断る。読んだ契約は、どれもプロジェクトのものであり、Flowtract が作ったものではない（`contractsOfJson_declared`）。 -/
def contractsOfJson (j : Json) : Except String (List ContractDecl) := do
  let fs ← membersOf "contracts" ["schema", "contracts"] j
  if (← strOf "contracts" "schema" fs) ≠ contractsFormat then .error "contracts: unknown format"
  (← arrOf "contracts" "contracts" fs).zipIdx.mapM fun x => do pure { ← ContractDecl.ofJson x.2 x.1 with made := false }

theorem mapM_all {α β : Type} {P : β → Prop} {f : α → Except String β} (h : ∀ a b, f a = .ok b → P b) : ∀ {l : List α} {r : List β}, l.mapM f = .ok r → ∀ b ∈ r, P b
  | [], r, e => by rw [List.mapM_nil] at e; cases e; simp
  | a :: l, r, e => by
    rw [List.mapM_cons] at e
    cases ha : f a with
    | error => rw [ha] at e; cases e
    | ok b =>
      cases hl : l.mapM f with
      | error => rw [ha, hl] at e; cases e
      | ok r' =>
        rw [ha, hl] at e
        cases e
        exact List.forall_mem_cons.2 ⟨h a b ha, mapM_all h hl⟩

/-- 意味: 受け渡しの文書から読んだ契約に、Flowtract が作った印は無い。 -/
theorem contractsOfJson_declared {j : Json} {cs : List ContractDecl} (h : contractsOfJson j = .ok cs) : ∀ c ∈ cs, c.made = false := by
  have one : ∀ (x : Json × Nat) (c : ContractDecl), (do pure { ← ContractDecl.ofJson x.2 x.1 with made := false } : Except String ContractDecl) = .ok c → c.made = false := by
    intro x c e
    cases hx : ContractDecl.ofJson x.2 x.1 with
    | error => rw [hx] at e; cases e
    | ok d => rw [hx] at e; cases e; rfl
  unfold contractsOfJson at h
  cases h1 : membersOf "contracts" ["schema", "contracts"] j with
  | error => rw [h1] at h; cases h
  | ok fs =>
    cases h2 : strOf "contracts" "schema" fs with
    | error => simp only [h1, h2, bind, Except.bind] at h; cases h
    | ok s =>
      cases h3 : arrOf "contracts" "contracts" fs with
      | error => simp only [h1, h2, h3, bind, Except.bind] at h; split at h <;> cases h
      | ok l =>
        simp only [h1, h2, h3, bind, Except.bind] at h
        split at h
        · cases h
        · exact mapM_all one h

/-! ## An example -/

/-- 例に使う契約。 -/
def exampleContracts : List ContractDecl :=
  [{ index := 0, callee := ⟨"ML.PREDICT", some "p.d.m", ""⟩, form := .rowwise [.int64, .struct [("a", .array .string)]] [("y", .float64)],
     inputs := ["id", "s"], placement := some .before, consts := [.struct [("threshold", .float64)]], rows := ⟨1, some 1⟩, same := some ⟨.statement, some [0]⟩, digest := "d" },
   { index := 1, callee := ⟨"AI.GENERATE", none, "text only"⟩, form := .scalar [.string] (.struct [("result", .string)]), consts := [], rows := {},
     same := some ⟨.run, none⟩, digest := "e" },
   { index := 2, callee := ⟨"VECTOR_SEARCH", none, ""⟩, form := .tables [[.int64], [], [.string, .bool]] [("distance", .float64)],
     inputs := ["a", "b", "c"], consts := [.string, .int64], options := ["column_to_search", "top_k"], rows := {}, same := none, digest := "f",
     fixed := [⟨0, "", .text "v"⟩, ⟨1, "", .int (-1)⟩, ⟨0, "flat", .bool true⟩] },
   { index := 3, callee := ⟨"p.d.after_load", none, ""⟩, form := .table [.int64, .date] [("id", .int64)], inputs := ["id", "day"], consts := [], rows := {},
     same := none, digest := "g", effect := some ⟨"p.d.load", ["p.d.orders"], .table "p.d.loaded"⟩ },
   { index := 4, callee := ⟨"p.d.load_count", none, ""⟩, form := .tables [[.date]] [("n", .int64)], inputs := ["day"], consts := [], rows := ⟨1, some 1⟩,
     same := none, digest := "h", effect := some ⟨"p.d.load", [], .result 1⟩ },
   { index := 5, callee := ⟨"p.d.logged", none, ""⟩, form := .tables [] [("n", .int64)], consts := [], rows := {},
     same := none, digest := "i", effect := some ⟨"p.d.log", [], .nothing⟩ }]

/-- 題名: 例: 契約のデータの部分は、JSON に書いて読み戻すと元のとおりになる -/
theorem example_contracts_roundtrip : (match contractsOfJson (contractsJson exampleContracts) with
    | .ok l => decide (l = exampleContracts)
    | .error _ => false) = true := by decide +kernel

end Flowtract.Translate
