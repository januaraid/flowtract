import Flowtract.Provision.Document
import Flowtract.Cli

/-!
# Flowtract.Provision.Table — the file the shell carries is the table of the specification

The checks below are evaluated when this module is built; they fail the build when the file is not the one
`Flowtract.Provision.document` gives, or when the options in it are not those of the command line
(`Flowtract.Cli`). Lake does not know that this module reads the file: after an edit of the file alone the
check runs at the next build from nothing (the build of a release is one). -/

namespace Flowtract.Provision

#guard (include_str "Table.json" : String) == document
#guard options.map (·.1) == (Cli.Operation.setup.required ++ Cli.Operation.setup.optional).map (·.name)
-- the values an option of the table accepts are accepted by the command line, and no other word for the plan
#guard options.all fun (n, v) => match Cli.findOpt n, v with
  | some o, some l => l.all (Cli.valueOk o) && !Cli.valueOk o "no"
  | some _, none => true
  | none, _ => false

end Flowtract.Provision
