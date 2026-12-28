import Flowtract.Help.Document
import Flowtract.Help.Guides
import Flowtract.Provision.Document
import Flowtract.Setup
import Flowtract.Translate.ScriptForms

/-! Writes what is made from the definitions: the two tables built into `flowtract`, which it needs before a Lean program can run,
and the lists and values in the documents (`blocks`), each between the lines `<!-- <mark> … -->` and `<!-- <mark> end -->`. In
`CHANGELOG.md` these two lines stand in the section of the newest release only. The rest of a document is written by hand; it ends with an
error while two of these texts leave out a setting or name a function that is not accepted (`Help.Guides.unsaid`). After a change of one of
the definitions, in formal/:

    lake build && lake env lean --run scripts/WriteTables.lean

(An argument is put before the names of the files, instead of the root of the repository.) -/

/-- Document, mark, text. -/
def blocks : List (String × List (String × String)) :=
  [("CHANGELOG.md", [("steps", Flowtract.Setup.changelogSteps)]),
    ("docs/settings.md", [("records", Flowtract.Help.Guides.records), ("later", Flowtract.Help.Guides.later)]),
    ("docs/script-forms.md", [("forms", Flowtract.Translate.formsTable)]),
    ("docs/requirements.md", [("purposes", Flowtract.Help.Guides.purposes)]),
    ("docs/reference.md", [("commands", Flowtract.Help.Guides.commands), ("exits", Flowtract.Help.Guides.exits),
      ("values", Flowtract.Help.Guides.values), ("trust", Flowtract.Help.Guides.trust)])]

def main (args : List String) : IO Unit := do
  let into := args.head?
  for (file, marks) in blocks do
    let mut text := (← IO.FS.readFile ("../" ++ file)).replace "\r\n" "\n"
    for (mark, made) in marks do
      match text.splitOn ("<!-- " ++ mark) with
      | [before, old, after] =>
        text := before ++ "<!-- " ++ mark ++ (old.splitOn "\n").headD "" ++ "\n" ++ made ++ "<!-- " ++ mark ++ after
      | _ => throw (.userError s!"{file}: the two lines around \"{mark}\" are not there once each")
    IO.FS.writeFile (into.getD "../" ++ file) text
  IO.FS.writeFile (into.getD "" ++ "Flowtract/Provision/Table.json") Flowtract.Provision.document
  IO.FS.writeFile (into.getD "" ++ "Flowtract/Help/Table.json") Flowtract.Help.document
  let read (file : String) := do return (← IO.FS.readFile ("../docs/" ++ file)).replace "\r\n" "\n"
  let left := Flowtract.Help.Guides.unsaid (← read "settings.md") (← read "translate-guide.md")
  unless left.isEmpty do throw (.userError ("\n".intercalate left))
