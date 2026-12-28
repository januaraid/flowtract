import Flowtract.GoogleSql.Tree.Script.CopyForm
import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.CopyLaid — the partitions that are replaced are those of the table

The statements in place of copy jobs replace the rows of the partitions a `CopyKey` describes. The table is partitioned by the clause of the statement that created it.
Here the two are compared, column and function, so that "partition" means the same in both.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 式が列の名前一つなら、その名前。 -/
def namedColumn? (m : Msg) : Option String := do
  match (← oneMsg (← oneMsg m "resolved_column_ref_node") "column").get? "name" with
  | some [.str n] => some n
  | _ => none

/-- 意味: 分割の句の式 `m` が、列の値を日付や時刻の単位に切り捨てるもの（DATE の列をそのまま書いた、日ごとの分割も）なら、その列の名前と、切り捨てる関数。
時刻を切り捨てるタイムゾーンは、分割では UTC で、読むときに `partitionZone` が式に書き加える。ほかのタイムゾーンが書かれていれば「なし」。 -/
def partitionCut? (m : Msg) : Option (String × Core.TimeFn) :=
  match namedType? m with
  | some t => if t = .simple "DATE" then (namedColumn? m).map (·, .trunc .day) else none
  | none => match hoursFromNow.call? m with
    | some (g, c :: p :: zone) =>
      if zone.all (fun z => match hoursFromNow.literal? z >>= (·.get? "string_value") with | some [.str u] => u == partitionZone | _ => false) &&
          ["GoogleSQL:date_trunc", "GoogleSQL:datetime_trunc", "GoogleSQL:timestamp_trunc"].contains g then
        match hoursFromNow.literal? p >>= (·.get? "enum_value") with
        | some [.int i] => (Core.TimePart.all.find? fun q => i == q.num).bind fun q => (namedColumn? c).map (·, .trunc q)
        | _ => none
      else none
    | _ => none

/-- 意味: 置き換え方 `k` の分割が、テーブル `x` の分割と同じであること。テーブルを作った文の分割の句が 1 つだけで、どの実行でも同じで、同じ列を、同じ単位に切り捨てる。
DATE の列の日ごとの分割では、`DATE(列)` も同じものである（`date_same`）。 -/
def CopyKey.divides (k : CopyKey) (x : ScopeTable) : Bool :=
  match x.split, x.cols[k.place]? with
  | some ([p], _), some (n, t) => match partitionCut? p.msg with
    | some (n', cut) => sameName n n' && (decide (k.cut = cut) || (decide (k.cut = .dateOf) && decide (cut = .trunc .day) && decide (t = .simple "DATE")))
    | none => false
  | _, _ => false

/-- For a DATE the two ways to write its day are one function. -/
theorem date_same (d : Int) : Core.Family.app Core.TimeFn.dateOf [some (.date d)] = Core.Family.app (Core.TimeFn.trunc .day) [some (.date d)] := by
  first | rfl | simp [Core.Family.app]

end Flowtract.GoogleSql.Tree
