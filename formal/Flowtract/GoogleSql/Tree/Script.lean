import Flowtract.GoogleSql.Tree.Script.Equiv
import Flowtract.GoogleSql.Tree.Script.Read
import Flowtract.GoogleSql.Tree.Script.Ended
import Flowtract.GoogleSql.Tree.Script.EndedTables
import Flowtract.GoogleSql.Tree.Script.Notes
import Flowtract.GoogleSql.Tree.Script.Alter
import Flowtract.GoogleSql.Tree.Script.Rounding
import Flowtract.GoogleSql.Tree.Script.Inside
import Flowtract.GoogleSql.Tree.Script.Replace
import Flowtract.GoogleSql.Tree.Script.Fit
import Flowtract.GoogleSql.Tree.Script.Updates
import Flowtract.GoogleSql.Tree.Script.Keyed
import Flowtract.GoogleSql.Tree.Script.Lossy
import Flowtract.GoogleSql.Tree.Script.Fading
import Flowtract.GoogleSql.Tree.Script.Runs
import Flowtract.GoogleSql.Tree.Script.Apart

/-!
# Flowtract.GoogleSql.Tree.Script — statements that change tables, and scripts

* `Script.Syntax`, `Script.Sem` — the commands of a script and their meaning, statement by statement
* `Script.Nodes`, `Script.Translate` — the nodes of the pipeline model that a script becomes (`Script.nodes`)
* `Script.Equiv` — the script and its nodes have the same outcomes (`script_nodes`)
* `Script.Control` — a script with IF and handlers as a list of statements that permits every outcome of the script (`Control.flat_permits`)
* `Script.Lossy` — what a query and a script allow when a table loses rows by age (`Stmt.lossy`; the list of a script: `Script.Plan`)
* `Script.Loops` — loops whose rounds are counted before the script runs, written out round by round (`Control.loops_ok`)
* `Script.Grounds` — which section of the documentation is the ground for passing a statement over (imported by the traceability, not here)
* `Script.Dynamic` — the pieces of a text of SQL, for EXECUTE IMMEDIATE
* `Script.Items` — the statements of a script text, one by one (`Script.items`); CALL, EXECUTE IMMEDIATE and transactions
* `Command.gated`, `Node.under` — a statement that is run on some paths only: where its flag is not TRUE nothing of it is computed, and the table keeps its
  rows (`Command.Ev`, `command_carries`)
* `Script.Ended` — a variable that ended with its block or procedure is not seen until its name is declared again (`ended_hidden`)
* `Script.EndedTables` — a temporary table that ended with an earlier job is not made, changed or dropped by a later one (`item_avoids`)
* `Script.Inline` — a call of a temporary function is replaced by the function's body
* `Script.Variables`, `Script.VariablesDml`, `Script.VariablesScript` — a script whose variables are values, and the same over the tables of
  the variables: the second permits what the first permits (`Original.Ev.reads`)
* `Script.VariablesCheck`, `Script.VariablesCommand` — the check that a statement was rewritten in this way (`Originals.readsB_sound`)
* `Script.Zoned` — the time zone that `SET @@time_zone` chose is written into the statements after it
* `Script.Read` — what the analyzer's answer for one of them says (`Script.Item.read`)
* `Script.Alter` — default values that a row gets, and what ALTER TABLE does to rows and columns
* `Script.Inside` — the values that INSERT, UPDATE, MERGE and a declared default give to a column have the lengths, precisions and NOT NULL written inside it (`commands_applied`, `applied_held`, `checks_held`)
* `Script.Fit` — when a script may start as the pipeline starts it
* `Script.Runs` — a whole pipeline of queries and scripts, and its nodes (`works_nodes`)
* `Script.Apart` — no statement reads what belongs to the inside of another node (`Stages.apart`)
* `Script.Updates` — what INSERT, MERGE and CREATE OR REPLACE do to a table, and that their nodes do the same (`one_statement`)
* `Script.Keyed` — a MERGE by key keeps the key unique (`merge_keeps_key`), and a MERGE that only inserts appends (`merge_appends`)
-/
