import Principles.Decision.Report
import Lean.Data.Json

/-!
# decide — reads matters, prints the lists

Reads one JSON document from standard input (made by `scripts/decide.py`, which adds what it saw in
the change and which cited records exist) and prints the report, or with `--json` the verdicts. The
judgement is `Principles.Decision.Matter.verdict` with the registered rules. An unknown key, area or question is
an error: nothing that was written is dropped silently.
Exit: 0 judged; 1 with `--strict` when something is left open; 3 the document cannot be read.
-/

open Lean Principles.Decision

private def areas : List (String × Area) :=
  [("guarantee", .guarantee), ("premise", .premise), ("trust", .trust), ("requirement", .requirement),
   ("users", .users), ("policy", .policy), ("operation", .operation), ("checks", .checks),
   ("mechanism", .mechanism), ("progress", .progress), ("choice", .choice)]

private def questionName (q : Question) : String := ((reprStr q).splitOn ".").getLast!

private def area (s : String) : Except String Area :=
  match areas.lookup s with
  | some a => .ok a
  | none => .error s!"unknown area {s}"

private def question (s : String) : Except String Question :=
  match Question.all.find? (questionName · == s) with
  | some q => .ok q
  | none => .error s!"unknown question {s}"

private def onlyKeys (what : String) (j : Json) (ks : List String) : Except String Unit := do
  for (k, _) in (← j.getObj?).toList do
    unless ks.contains k do throw s!"{what}: unknown member {k}"

private def strs (j : Json) (k : String) : Except String (List String) := do
  match j.getObjVal? k with
  | .error _ => return []
  | .ok v => (← v.getArr?).toList.mapM (·.getStr?)

private def text (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with | .error _ => .ok "" | .ok v => v.getStr?

private def matter (j : Json) : Except String Matter := do
  let id ← j.getObjValAs? String "id"
  onlyKeys id j ["id", "title", "choice", "untouched", "answers", "records", "observed", "urgent", "notes"]
  let answers ← match j.getObjVal? "answers" with
    | .error _ => pure []
    | .ok a => (← a.getObj?).toList.mapM fun (k, v) => do
        onlyKeys s!"{id}.{k}" v ["is", "why"]
        return { question := ← question k, value := ← v.getObjValAs? Bool "is", why := ← text v "why" }
  let records ← match j.getObjVal? "records" with
    | .error _ => pure []
    | .ok a => (← a.getArr?).toList.mapM fun r => do
        onlyKeys s!"{id}.records" r ["for", "file", "quote", "found"]
        return { question := ← question (← r.getObjValAs? String "for"), file := ← text r "file"
                 quote := ← text r "quote", found := ← r.getObjValAs? Bool "found" }
  let urgent ← match j.getObjVal? "urgent" with | .error _ => pure false | .ok v => v.getBool?
  return { id, title := ← j.getObjValAs? String "title", choice := ← text j "choice", answers, urgent, notes := ← strs j "notes"
           untouched := ← (← strs j "untouched").mapM area
           records
           observed := ← (← strs j "observed").mapM area }

private def document (s : String) : Except String (String × List Matter × List String) := do
  let j ← Json.parse s
  onlyKeys "document" j ["format", "title", "matters", "unclaimed"]
  unless (← j.getObjValAs? String "format") == "flowtract-decisions-input/2" do throw "unknown format"
  let ms ← (← (← j.getObjVal? "matters").getArr?).toList.mapM matter
  if ms.isEmpty then throw "no matter is given"
  unless (ms.map (·.id)).eraseDups.length == ms.length do throw "two matters have the same id"
  return (← j.getObjValAs? String "title", ms, ← strs j "unclaimed")

private def name : Verdict → String
  | .implementer => "implementer" | .owner => "owner" | .needsFacts => "needsFacts" | .forbidden => "forbidden"

def main (args : List String) : IO UInt32 := do
  if args == ["--questions"] then
    for q in Question.all do IO.println s!"{questionName q}\t{(areas.find? (·.2 == q.area)).elim "" (·.1)}\t{q.text}"
    return 0
  let input ← (← IO.getStdin).readToEnd
  match document input with
  | .error e => IO.eprintln s!"decide: {e}"; return 3
  | .ok (title, ms, unclaimed) =>
    if args.contains "--json" then
      let row (m : Matter) : Json := Json.mkObj [("id", m.id), ("verdict", name (m.verdict rules)),
        ("rules", toJson (((m.findings rules).filter (·.state == some true)).map (·.rule.key))),
        ("open", toJson ((m.missing rules).map questionName)), ("contradiction", m.contradicts),
        ("urgent", (urgent [m]).length == 1)]
      IO.println (Json.mkObj [("format", "flowtract-decisions-output/1"), ("title", title),
        ("matters", toJson (ms.map row)), ("unclaimed", toJson unclaimed)]).pretty
    else IO.print (render title rules ms unclaimed (args.contains "--details"))
    let isOpen := !unclaimed.isEmpty || ms.any fun m =>
      m.verdict rules == .needsFacts || m.verdict rules == .forbidden
    return if args.contains "--strict" && isOpen then 1 else 0
