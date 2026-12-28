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

/-- 意味: 選んだ内容の名前の、もとのテーブルの名前と読むノードの名前の間に入る印。 -/
def seenMark : String := " (seen by "

/-- What a node finds in a table when no declared order says whether the table is written before or after it (`Flowtract.Adapter.Drawn`): one name for a table and a reader.

意味: ノード `r` が、順序の決まっていないテーブル `t` に見る内容の名前。例: `p.d.t (seen by p.d.r)`。 -/
def seenName (t r : String) : String := t ++ seenMark ++ r ++ ")"

/-- 意味: 文字の並びの、`seenMark` より前の部分。印が無ければ「なし」。 -/
def beforeSeen : List Char → Option (List Char)
  | [] => none
  | c :: cs => if seenMark.toList.isPrefixOf (c :: cs) then some [] else (beforeSeen cs).map (c :: ·)

/-- 意味: 名前が、順序の決まっていないテーブルに見る内容の名前（`seenName`）の形であること。 -/
def isSeenName (n : String) : Bool := (beforeSeen n.toList).isSome

/-- 意味: `pastName` か `seenName` から、もとのテーブルの名前。その形でない名前は、そのまま。 -/
def pastTable (n : String) : String :=
  if isPastName n then String.ofList (n.toList.take (n.length - pastSuffix.length)) else ((beforeSeen n.toList).map String.ofList).getD n

/-- **The edge of a stand-in that no tool keeps.** In the list of the model the table stands before the contents a node may find in it; in a run nobody waits for it.

意味: ノード `n` の依存先 `deps` のうち、`n` が始まる前に終わることを、宣言された順序が決めるもの。`n` が `seenName` か `pastName` の名前なら、もとのテーブルを除く。 -/
def awaited (n : String) (deps : List String) : List String := if isSeenName n || isPastName n then deps.filter (· != pastTable n) else deps

theorem awaited_sub {n : String} {deps : List String} {x : String} (h : x ∈ awaited n deps) : x ∈ deps := by
  unfold awaited at h
  split at h
  · exact (List.mem_filter.1 h).1
  · exact h

#guard pastTable (pastName "p.d.t") == "p.d.t" && isPastName (pastName "p.d.t") && !isPastName "p.d.t"
#guard pastTable (seenName "p.d.t" "p.d.r") == "p.d.t" && isSeenName (seenName "p.d.t" "p.d.r") && !isSeenName (pastName "p.d.t") && !isPastName (seenName "p.d.t" "p.d.r")

end Flowtract.Adapter
