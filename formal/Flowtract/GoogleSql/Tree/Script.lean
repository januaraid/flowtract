import Flowtract.GoogleSql.Tree.Script.Equiv
import Flowtract.GoogleSql.Tree.Script.Read
import Flowtract.GoogleSql.Tree.Script.Fit

/-!
# Flowtract.GoogleSql.Tree.Script — statements that change tables, and scripts

* `Script.Syntax`, `Script.Sem` — the commands of a script and their meaning, statement by statement
* `Script.Nodes`, `Script.Translate` — the nodes of the pipeline model that a script becomes (`Script.nodes`)
* `Script.Equiv` — the script and its nodes have the same outcomes (`script_nodes`)
* `Script.Items` — the statements of a script text, one by one (`Script.items`)
* `Script.Read` — what the analyzer's answer for one of them says (`Script.Item.read`)
-/
