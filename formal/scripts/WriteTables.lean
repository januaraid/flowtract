import Flowtract.Help.Document
import Flowtract.Provision.Document
import Flowtract.Setup

/-! Writes the two tables built into `flowtract`, which it needs before a Lean program can run, and the steps of
moving a project in `CHANGELOG.md` (`Flowtract.Setup.changelogSteps`, between the lines `<!-- steps: … -->` and `<!-- steps end -->`;
these two lines stand in the section of the newest release only). After a
change of `Flowtract.Help` (and of what it prints), of `Flowtract.Provision` or of `Flowtract.Setup.migrations`, in formal/:

    lake build Flowtract.Help.Document Flowtract.Provision.Document Flowtract.Setup && lake env lean --run scripts/WriteTables.lean

(An argument is put before the names of the files.) -/

def main (args : List String) : IO Unit := do
  let into := args.headD ""
  match ((← IO.FS.readFile "../CHANGELOG.md").replace "\r\n" "\n").splitOn "<!-- steps" with
  | [before, mark, after] =>
    let line := (mark.splitOn "\n").headD ""
    IO.FS.writeFile (if into == "" then "../CHANGELOG.md" else into ++ "CHANGELOG.md")
      (before ++ "<!-- steps" ++ line ++ "\n" ++ Flowtract.Setup.changelogSteps ++ "<!-- steps" ++ after)
  | _ => throw (.userError "CHANGELOG.md: the two lines around the steps are not there once each")
  IO.FS.writeFile (into ++ "Flowtract/Provision/Table.json") Flowtract.Provision.document
  IO.FS.writeFile (into ++ "Flowtract/Help/Table.json") Flowtract.Help.document
