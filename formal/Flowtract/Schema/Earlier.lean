/-!
# The name of what earlier runs left in a table

`<table> (before)` stands for the rows a table of the project had when the run began, for a node that reads them before this run writes the table
(`Flowtract.Adapter.Past`). No table of BigQuery can have this name, so it is never the name of anything a statement writes. The definitions stand here, below the
reading of the artifacts and below the dialect, because both need them.
-/

namespace Flowtract.Adapter

/-- 意味: 前までの実行が残した内容を表す名前の、終わりの印。BigQuery のテーブルの名前に括弧は使えない。 -/
def pastSuffix : String := " (before)"

/-- 意味: テーブル `t` に前までの実行が残した内容の名前。例: `p.d.t (before)`。 -/
def pastName (t : String) : String := t ++ pastSuffix

/-- 意味: 名前が、前までの実行が残した内容の名前（`pastName`）の形であること。 -/
def isPastName (n : String) : Bool := pastSuffix.toList.isSuffixOf n.toList

/-- 意味: `pastName` から、もとのテーブルの名前。その形でない名前は、そのまま。 -/
def pastTable (n : String) : String := if isPastName n then String.ofList (n.toList.take (n.length - pastSuffix.length)) else n

#guard pastTable (pastName "p.d.t") == "p.d.t" && isPastName (pastName "p.d.t") && !isPastName "p.d.t"

end Flowtract.Adapter
