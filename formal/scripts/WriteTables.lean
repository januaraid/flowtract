import Flowtract.Help.Document
import Flowtract.Provision.Document
import Flowtract.Setup
import Flowtract.Translate.ScriptForms

/-! Writes the two tables built into `flowtract`, which it needs before a Lean program can run, and the steps of
moving a project in `CHANGELOG.md` (`Flowtract.Setup.changelogSteps`, between the lines `<!-- steps: … -->` and `<!-- steps end -->`;
these two lines stand in the section of the newest release only), and the table of the forms of a script in docs/script-forms.md
(`Flowtract.Translate.formsTable`, between `<!-- forms -->` and `<!-- forms end -->`), and the contracts shown in docs/external-contracts.md
(the definitions of `Flowtract/Examples/EffectContracts.lean`, which the build checks, between `<!-- contract: name -->` and `<!-- contract end -->`). After a
change of `Flowtract.Help` (and of what it prints), of `Flowtract.Provision`, of `Flowtract.Setup.migrations` of `Flowtract.Translate.ScriptForms` or of `Flowtract/Examples/EffectContracts.lean`, in formal/:

    lake build Flowtract.Help.Document Flowtract.Provision.Document Flowtract.Setup Flowtract.Translate.ScriptForms && lake env lean --run scripts/WriteTables.lean

(An argument is put before the names of the files.) -/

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
  let into := args.headD ""
  match ((← IO.FS.readFile "../CHANGELOG.md").replace "\r\n" "\n").splitOn "<!-- steps" with
  | [before, mark, after] =>
    let line := (mark.splitOn "\n").headD ""
    IO.FS.writeFile (if into == "" then "../CHANGELOG.md" else into ++ "CHANGELOG.md")
      (before ++ "<!-- steps" ++ line ++ "\n" ++ Flowtract.Setup.changelogSteps ++ "<!-- steps" ++ after)
  | _ => throw (.userError "CHANGELOG.md: the two lines around the steps are not there once each")
  match ((← IO.FS.readFile "../docs/script-forms.md").replace "\r\n" "\n").splitOn "<!-- forms" with
  | [before, _, after] =>
    IO.FS.writeFile (if into == "" then "../docs/script-forms.md" else into ++ "script-forms.md")
      (before ++ "<!-- forms -->\n" ++ Flowtract.Translate.formsTable ++ "<!-- forms" ++ after)
  | _ => throw (.userError "docs/script-forms.md: the two lines around the table are not there once each")
  let lines (file : String) : IO (List String) := do return ((← IO.FS.readFile file).replace "\r\n" "\n").splitOn "\n"
  let guide ← withContracts (← lines "Flowtract/Examples/EffectContracts.lean") (← lines "../docs/external-contracts.md")
  IO.FS.writeFile (if into == "" then "../docs/external-contracts.md" else into ++ "external-contracts.md") ("\n".intercalate guide)
  IO.FS.writeFile (into ++ "Flowtract/Provision/Table.json") Flowtract.Provision.document
  IO.FS.writeFile (into ++ "Flowtract/Help/Table.json") Flowtract.Help.document
