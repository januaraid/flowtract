import Principles.Checks.Table
import Lean.Data.Json

/-!
# checks — the selection and the stages, run as they are

`checks table` prints the table. `checks judge` reads what `scripts/checks.py` observed (paths,
files of the modules, changes, identities, records) and prints, by the definitions of
`Principles.Checks.Model`, the paths each check depends on, the checks a stage asks for and what is
still open. Exit 0 answered, 3 the document cannot be read.
-/

open Lean Principles.Checks

private def stageName : Stage → String
  | .work => "work" | .push => "push" | .pushed => "pushed" | .phase => "phase" | .release => "release"

private def stage (s : String) : Except String Stage :=
  match [Stage.work, .push, .pushed, .phase, .release].find? (stageName · == s) with
  | some x => .ok x
  | none => .error s!"unknown stage {s}"

private def strs (j : Json) (k : String) : Except String (List String) := do
  return (← fromJson? (← j.getObjVal? k) : Array String).toList

private def record (j : Json) : Except String Record := do
  return { check := ← j.getObjValAs? String "check", system := ← j.getObjValAs? String "system"
           subject := ← j.getObjValAs? String "subject", exit := ← j.getObjValAs? Nat "exit"
           items := ← j.getObjValAs? Nat "items", complete := ← j.getObjValAs? Bool "complete" }

private def tableJson : Json := Json.mkObj [
  ("supported", toJson supported),
  ("outside", toJson (outside.map fun (w, x) => s!"{w}: {x}")),
  ("parts", toJson (parts.map fun p => Json.mkObj [("id", p.id), ("roots", toJson p.roots),
    ("paths", toJson p.paths), ("uses", toJson p.uses), ("unread", p.unread)])),
  ("checks", toJson (checks.map fun c => Json.mkObj [("id", c.id), ("confirms", c.confirms),
    ("parts", toJson (table.subject c)), ("stages", toJson (c.stages.map stageName)), ("least", c.least),
    ("command", c.command), ("runBy", c.runBy), ("within", c.within), ("counted", c.counted), ("ended", c.ended)]))]

private def judge (j : Json) : Except String Json := do
  let found ← (← (← j.getObjVal? "found").getObj?).toList.mapM fun (k, v) => do
    return (k, (← fromJson? v : Array String).toList)
  let t := table.extend found
  let changed ← strs j "changed"
  let s ← stage (← j.getObjValAs? String "stage")
  let subjects ← (← (← j.getObjVal? "subjects").getObj?).toList.mapM fun (k, v) => do return (k, ← v.getStr?)
  let records ← (← (← j.getObjVal? "records").getArr?).toList.mapM record
  -- an identity that was not given is empty, and an empty one is never accepted (`Record.passes`)
  let subject (c : Check) := (subjects.lookup c.id).getD ""
  let placed := (← strs j "paths").map fun p => (p, t.partsOf p)
  let files (c : Check) := let ps := t.subject c; (placed.filter fun (_, qs) => qs.any ps.contains).map (·.1)
  return Json.mkObj [
    ("unplaced", toJson ((placed.filter (·.2.isEmpty)).map (·.1))),
    ("files", Json.mkObj (t.checks.map fun c => (c.id, toJson (files c)))),
    ("required", toJson ((t.required s changed).map (·.id))),
    ("outstanding", toJson ((t.outstanding s changed subject records).map fun n =>
      Json.mkObj [("check", n.check.id), ("systems", toJson n.systems)])),
    ("over", t.over s changed subject records)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["table"] => IO.println tableJson.compress; return 0
  | ["judge"] =>
    match Json.parse (← (← IO.getStdin).readToEnd) >>= judge with
    | .ok j => IO.println j.compress; return 0
    | .error e => IO.eprintln s!"checks: {e}"; return 3
  | _ => IO.eprintln "usage: checks table | checks judge < document"; return 2
