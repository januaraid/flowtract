/-!
# Flowtract.Translate.Notices — the texts of the warnings that a translation adds of its own

Apart from the conversion, because their translation (`Verify/ReadingJa.lean`) is read before it. When each is given: `Translate.Delivered.notices`.
-/

namespace Flowtract.Translate

/-- 意味: スクリプトを送るノードに、Flowtract が、行を変える文を書き加えうるときに、変換に載せる文。 -/
def addedNotice : String :=
  "this node sends a script to which Flowtract can add statements that change rows: deletions of rows that an expiration can take away, copies of a table that others write too. For this node it is not proved that the list with the added statements permits every result of the script along its branches, nor that an update by partitions replaces exactly the partitions of the new rows; both are proved only where nothing is added but checks of keys before the first and after the last statement; the first of them only for runs in which nobody writes the input tables between two statements of the script. Confirm this node by a review of the goals"

/-- 意味: ノードの処理が、自分の前後の文の書くほかのテーブルを、書く文のほかで読むときに、変換に載せる文。 -/
def heldNotice : String :=
  "a statement of this node reads this table, which its own statements write and no node makes, outside the statements that write it. What the table holds before the run is therefore an input: the rows of the target can depend on it. Confirm outside what the table holds before a run"

/-- 意味: ノードが 2 つ以上のジョブを送りうるときに、変換に載せる文。 -/
def jobsNotice : String :=
  "this node can send its statements as several jobs. That the goals permit every result of the statements as they are written is proved, for the forms of scripts that the guide names, only where all of them are sent as one job. For this node it is proved of the statements as Flowtract read them, one job after the other. Confirm this node by a review of the goals"

/-- 意味: 前のノードのビューが、ノードのスクリプトの書くテーブルを指すときに、変換に載せる文。 -/
def viewsNotice : String :=
  "a view of an earlier node of the pipeline reads a table that the statements of this node write. BigQuery evaluates a view when it is read, so that a later statement which reads the view finds what this node wrote. The proof that the goals permit every result of the statements as they are written does not cover this node. Confirm outside that no statement of the node reads such a view after it wrote the table, or read the table itself instead of the view"

end Flowtract.Translate
