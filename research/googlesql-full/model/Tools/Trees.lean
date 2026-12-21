import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.Proto.Decode

/-!
Asks the pinned analyzer module (outside Lean, under Node) for resolved trees and prints them.

    trees requests <descriptor set> <dir with *.sql> <out dir>     one *.request.pb per statement
    trees show <descriptor set> <dir with *.response.pb> <out dir> one compact text tree per answer

The settings are the pinned ones of the product, with more statement kinds allowed.
-/

open Flowtract Flowtract.Proto Flowtract.GoogleSql.Analyzer Flowtract.Schema

def fictional : List Table :=
  [ { table := "p.raw.orders", columns :=
        [ { name := "order_id", type := .int64 }, { name := "customer_id", type := .int64 },
          { name := "amount", type := .int64 }, { name := "status", type := .string },
          { name := "ordered_on", type := .date }, { name := "updated_at", type := .timestamp } ] },
    { table := "p.raw.customers", columns :=
        [ { name := "customer_id", type := .int64 }, { name := "country", type := .string } ] },
    { table := "p.raw.baskets", columns :=
        [ { name := "basket_id", type := .int64 },
          { name := "items", type := .struct [.mk "sku" .string .nullable, .mk "qty" .int64 .nullable],
            mode := .repeated },
          { name := "tags", type := .string, mode := .repeated } ] } ]

def scalarText : Val → Option String
  | .bool b => some (toString b)
  | .int i => some (toString i)
  | .nat n => some (toString n)
  | .str s => some (reprStr s)
  | .enum s => some s
  | .bytes b => some s!"<{b.size} bytes>"
  | .double b => some s!"double:{b}"
  | .float b => some s!"float:{b}"
  | .msg _ => none

/-- Fields left out of the printed tree: positions, hints and fields that only repeat what the tree says.
A field left out here is not "without meaning"; the raw answer has all of them. -/
def noise : List String :=
  ["parse_location_range", "hint_list", "node_source", "type_annotation_map", "function_call_info",
   "name_string", "read_as_row_type", "serialization_id", "float_literal_id",
   "preserve_in_literal_remover", "is_value_table"]

/-- Scalar fields that are left out when they have this value. -/
def usual : List (String × String) :=
  [("is_ordered", "false"), ("error_mode", "DEFAULT_ERROR_MODE"), ("is_correlated", "false"),
   ("has_explicit_type", "false"), ("is_lateral", "false"), ("has_using", "false")]

def strOf (m : Msg) (f : String) : String :=
  match m.get? f with
  | some [v] => ((scalarText v).getD "?").replace "\"" ""
  | _ => ""

partial def typeText (m : Msg) : String :=
  let kind := (strOf m "type_kind").replace "TYPE_" ""
  match m.get? "array_type", m.get? "struct_type" with
  | some [.msg a], _ =>
    match a.get? "element_type" with
    | some [.msg e] => s!"ARRAY<{typeText e}>"
    | _ => kind
  | _, some [.msg s] =>
    let fs := ((s.get? "field").getD []).map fun f =>
      match f with
      | .msg f =>
        match f.get? "field_type" with
        | some [.msg t] => s!"{strOf f "field_name"} {typeText t}"
        | _ => "?"
      | _ => "?"
    s!"STRUCT<{", ".intercalate fs}>"
  | _, _ => kind

partial def showMsg (indent : String) (m : Msg) : List String :=
  m.fields.flatMap fun (name, vals) =>
    if noise.contains name then [] else
      vals.flatMap fun v =>
        match v with
        | .msg k =>
          if (k.get? "column_id").isSome then
            let t := match k.get? "type" with
              | some [.msg t] => typeText t
              | _ => ""
            [s!"{indent}{name}: #{strOf k "column_id"} {strOf k "name"} {t}"]
          else if k.type == "googlesql.TypeProto" then [s!"{indent}{name}: {typeText k}"]
          else if name == "signature" then [s!"{indent}signature_id: {strOf k "context_id"}"]
          else if name == "parent" then showMsg indent k
          else
            let one := " ".intercalate ((showMsg "" k).map fun l => (l.trimAscii).toString)
            if one.length ≤ 100 then [s!"{indent}{name} \{ {one} }"]
            else
              let head := s!"{indent}{name}"
              head :: showMsg (indent ++ "  ") k
        | v =>
          let t := (scalarText v).getD "?"
          if usual.contains (name, t) then [] else [s!"{indent}{name}: {t}"]

def load (p : String) : IO Descriptors := do
  match Descriptors.ofFileDescriptorSet (← IO.FS.readBinFile p) with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"descriptor set: {e}")

def main (args : List String) : IO UInt32 := do
  match args with
  | [cmd, desc, src, out] =>
    let ds ← load desc
    IO.FS.createDirAll out
    for f in (← System.FilePath.readDir src) do
      let stem := (f.fileName.splitOn ".").headD ""
      if cmd == "requests" && f.fileName.endsWith ".sql" then
        let s := { settings with statementKinds :=
          ["RESOLVED_QUERY_STMT", "RESOLVED_MERGE_STMT", "RESOLVED_CREATE_TABLE_AS_SELECT_STMT"] }
        match analyzeRequest s fictional (← IO.FS.readFile f.path) with
        | .error e => throw (IO.userError e.describe)
        | .ok m =>
          match encode ds m with
          | .error e => throw (IO.userError e)
          | .ok b => IO.FS.writeBinFile (System.FilePath.mk out / s!"{stem}.request.pb") b
      if cmd == "show" && f.fileName.endsWith ".response.pb" then
        match decode ds Entry.analyze.responseType (← IO.FS.readBinFile f.path) with
        | .error _ => throw (IO.userError s!"{stem}: not decoded")
        | .ok m =>
          IO.FS.writeFile (System.FilePath.mk out / s!"{stem}.txt") ("\n".intercalate (showMsg "" m) ++ "\n")
    pure 0
  | _ => IO.eprintln "usage: trees requests|show <descriptor set> <in dir> <out dir>"; pure 2
