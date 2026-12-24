import Flowtract.Help
import Lean.Data.Json

/-!
# Flowtract.Help.Document — the table of the help as a file

`flowtract` has `Table.json`, beside this module, built in. `Flowtract.Help.Table` compares it with
`document`; `formal/scripts/WriteTables.lean` writes it again after a change. -/

namespace Flowtract.Help
open Lean (Json)

/-- The table as the file has it: the help about everything, and the texts of the words. -/
def document : String :=
  (Json.mkObj [
    ("schema", .str "flowtract-help-table/1"),
    ("generated", .str "from formal/Flowtract/Help.lean by formal/scripts/WriteTables.lean; do not edit"),
    ("overview", .str ((text none).getD "")),
    ("words", .arr (table.map fun (w, t) => Json.mkObj [("word", .str w), ("text", .str t)]).toArray)]).pretty (lineWidth := 200) ++ "\n"

end Flowtract.Help
