/-!
# Flowtract.Translate.Notices — the texts of the warnings that a translation adds of its own

Apart from the conversion, because their translation (`Verify/ReadingJa.lean`) is read before it. When each is given: `Translate.Delivered.notices`.
-/

namespace Flowtract.Translate

/-- 意味: スクリプトを送るノードに、Flowtract が、行を変える文を書き加えうるときに、変換に載せる文。 -/
def addedNotice : String :=
  "this node sends a script to which Flowtract can add statements that change rows: deletions of rows that an expiration can take away, copies of a table that others write too. For this node it is not proved that the list with the added statements permits every result of the script along its branches, nor that an update by partitions replaces exactly the partitions of the new rows; both are proved only where nothing is added but checks of keys before the first and after the last statement. Confirm this node by a review of the goals"

/-- 意味: ノードの処理が、自分の前後の文の書くほかのテーブルを、書く文のほかで読むときに、変換に載せる文。 -/
def heldNotice : String :=
  "a statement of this node reads this table, which its own statements write and no node makes, outside the statements that write it. What the table holds before the run is therefore an input: the rows of the target can depend on it. Confirm outside what the table holds before a run"

end Flowtract.Translate
