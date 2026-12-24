import Flowtract.Help.Document
import Flowtract.Provision.Document

/-! Writes the two tables built into `flowtract`, which it needs before a Lean program can run. After a
change of `Flowtract.Help` (and of what it prints) or of `Flowtract.Provision`, in formal/:

    lake build Flowtract.Help.Document Flowtract.Provision.Document && lake env lean --run scripts/WriteTables.lean

(An argument is put before the names of the files.) -/

def main (args : List String) : IO Unit := do
  let into := args.headD ""
  IO.FS.writeFile (into ++ "Flowtract/Provision/Table.json") Flowtract.Provision.document
  IO.FS.writeFile (into ++ "Flowtract/Help/Table.json") Flowtract.Help.document
