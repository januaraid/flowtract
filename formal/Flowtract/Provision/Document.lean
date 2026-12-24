import Flowtract.Provision
import Lean.Data.Json

/-!
# Flowtract.Provision.Document — the table of `flowtract setup` as a file

`flowtract setup` runs before any Lean program can: the shell reads the table `document`, which is the
file `Table.json` beside this module, built into the executable. `Flowtract.Provision.Table` compares the
file with this definition at every build of it; after a change of `Flowtract.Provision` write the file
again:

    cd formal && lake build Flowtract.Provision.Document &&
      echo 'import Flowtract.Provision.Document
      #eval IO.FS.writeFile "Flowtract/Provision/Table.json" Flowtract.Provision.document' | lake env lean --stdin
-/

namespace Flowtract.Provision
open Lean (Json)

private def strs (l : List String) : Json := .arr (l.map Json.str).toArray
private def obj (l : List (String × Json)) : Json := Json.mkObj l

def Step.name (s : Step) : String := ((reprStr s).splitOn ".").getLast!

/-- The routes, each once, in the order the rows number them. -/
def routes : List Route := rows.eraseDups

/-- An option of `setup`: its name and the values it accepts (none: any that is not empty). The names and
values are compared with `Flowtract.Cli` in `Flowtract.Provision.Table`. -/
def options : List (String × Option (List String)) :=
  [("plan", some ["yes"]), ("archive", none), ("time-limit", none), ("format", some ["human", "json"])]

/-- **The table the shell carries**: the rows, the steps and the texts. -/
def document : String :=
  (obj [
    ("schema", "flowtract-setup-table/1"),
    ("generated", "from formal/Flowtract/Provision.lean; do not edit (Provision/Document.lean says how it is written)"),
    ("toolchain", toolchain),
    ("options", .arr (options.map fun (n, v) => obj [("name", n), ("values", (v.map strs).getD .null)]).toArray),
    ("platforms", .arr (platforms.map fun p => match archive p with
      | some a => obj [("file", a.file), ("url", a.url), ("sha256", a.sha256), ("bytes", a.bytes)]
      | none => .null).toArray),
    ("rows", .arr (rows.map fun r => Json.num (routes.idxOf r)).toArray),
    ("routes", .arr (routes.map fun r => obj [
      ("steps", strs (r.steps.map Step.name)),
      ("failure", (r.failure.map fun x => Json.str x.name).getD .null)]).toArray),
    ("steps", obj ([Step.elanInstall, .makeStaging, .download, .checkArchive, .unpack, .removeDamaged, .place, .cleanStaging].map
      fun s => (s.name, Json.str s.text))),
    ("failures", obj (Failure.all.map fun x => (x.name, obj [("exit", x.exit), ("cause", x.cause), ("remedy", x.remedy)]))),
    ("texts", obj [("ready", readyText), ("done", doneText), ("plan", planText), ("nextOwn", nextOwn), ("noGit", noGit)])
  ]).pretty (lineWidth := 200) ++ "\n"

end Flowtract.Provision
