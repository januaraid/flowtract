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

/-- The definition `name` of the source `lines`, from its explanation to the next empty line. -/
def definition (lines : List String) (name : String) : Option (List String) :=
  let l := (lines.splitBy fun a b => a != "" && b != "").find? fun l => l.any (·.startsWith ("def " ++ name ++ " "))
  l.map (·.filter (· != ""))

/-- The guide with each marked example written anew, indented like its mark. -/
partial def withContracts (source : List String) : List String → IO (List String)
  | [] => pure []
  | line :: rest => do
    match line.splitOn "<!-- contract: " with
    | [indent, mark] =>
      let some code := definition source ((mark.splitOn " ").headD "") | throw (.userError ("docs/external-contracts.md: no definition for " ++ line))
      let after := rest.dropWhile fun l => l != indent ++ "<!-- contract end -->"
      if after.isEmpty then throw (.userError ("docs/external-contracts.md: no end for " ++ line))
      let block := ("```lean" :: code ++ ["```"]).map (indent ++ ·)
      return line :: block ++ (indent ++ "<!-- contract end -->") :: (← withContracts source (after.drop 1))
    | _ => return line :: (← withContracts source rest)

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
  let lines (file : String) : IO (List String) := do return ((← IO.FS.readFile file).replace "\r\n" "\n").splitOn "\n"
  let guide ← withContracts (← lines "Flowtract/Examples/EffectContracts.lean") (← lines "../docs/external-contracts.md")
  IO.FS.writeFile (into.getD "../" ++ "docs/external-contracts.md") ("\n".intercalate guide)
