import Flowtract.Help.Document

/-!
# Flowtract.Help.Table — the help built into `flowtract` is the one of the definitions

Evaluated when this module is built; as for `Flowtract.Provision.Table`, an edit of the file alone is
seen at the next build from nothing. -/

namespace Flowtract.Help

#guard (include_str "Table.json" : String) == document

end Flowtract.Help
