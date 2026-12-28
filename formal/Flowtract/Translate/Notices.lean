/-!
# Flowtract.Translate.Notices — the texts of the warnings that a translation adds of its own

Apart from the conversion, because their translation (`Verify/ReadingJa.lean`) is read before it. When each is given: `Translate.Delivered.notices`.
-/

namespace Flowtract.Translate

/-- 意味: スクリプトを送るノードに、Flowtract が、行を変える文を書き加えうるときに、変換に載せる文。 -/
def addedNotice : String :=
  "this node sends a script to which Flowtract can add statements that change rows: deletions of rows that an expiration can take away, copies of a table that others write too. For this node it is not proved that an update by partitions replaces exactly the partitions of the new rows. That the list with the added statements permits every result of the script along its branches is proved, unless the answer also names the node with works_on_copy. That includes results in which rows expire between two statements, or between a condition and the statements behind it: rows that the script itself wrote (for a node that keeps its table between runs: rows of that table only), rows of its table from before the script, and rows of an earlier node or an input with a declared expiration; for these results the proof takes it, without proving it, that at one moment the current time is the same for every statement of the goals. Confirm this node by a review of the goals"

/-- 意味: ノードのスクリプトが、テーブルの写しで働きうるときに、変換に載せる文。 -/
def copyNotice : String :=
  "the statements of this node can write a table that other parts of the project write too, or one that is declared with an expiration, and Flowtract then lets them work on a copy; or the node depends on a table with an expiration of whose content before the script Flowtract does not know the form. For this node it is not proved that the list of statements in the goals permits every result of the script along its branches, whether rows expire between two statements or not. Confirm this node by a review of the goals"

/-- 意味: ノードの処理が、自分の前後の文の書くほかのテーブルを、書く文のほかで読むときに、変換に載せる文。 -/
def heldNotice : String :=
  "a statement of this node reads this table, which its own statements write and no node makes, outside the statements that write it. What the table holds before the run is therefore an input: the rows of the target can depend on it. Confirm outside what the table holds before a run"

/-- 意味: ノードが 2 つ以上のジョブを送りうるときに、変換に載せる文。 -/
def jobsNotice : String :=
  "this node can send its statements as several jobs. That the goals permit every result of the statements as they are written one job after the other, is proved where the script of every job has one of the forms that the guide names. Flowtract does not compute yet whether they have. For a node with a script of another form it is proved of the statements as Flowtract read them; confirm such a node by a review of the goals"

/-- 意味: 書かれた 1 つの文を、読んだものでは 2 つ以上に分けてあるノードについて、変換に載せる文。 -/
def splitNotice : String :=
  "Flowtract reads one written statement of this node (an UPDATE or a MERGE) as several queries: the calculations on the rows that the statement drops, and then the statement. For this node it is not proved that the goals permit every result of the script as it is written; it is proved of the queries as Flowtract read them, where somebody else changing a table that the script reads while the node runs is not considered. Confirm outside that nobody writes these tables meanwhile, or let the script first copy them into temporary tables, and confirm this node by a review of the goals"

/-- 意味: ノードの文が書くほかのテーブルを、ほかの誰も同時に書かないことを、定理が仮定するときに、変換に載せる文。 -/
def aloneNotice : String :=
  "the statements of this node write this table, which no node makes, and do not read back what they wrote. That the goals permit every result of the script as it is written is proved only for runs in which nobody else writes the table while the node runs. Confirm outside that this is so; where it is not, the result about this node rests on the review of the goals"

end Flowtract.Translate
