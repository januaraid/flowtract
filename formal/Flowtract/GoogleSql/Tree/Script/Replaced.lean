import Flowtract.GoogleSql.Tree.Script.Read
import Flowtract.GoogleSql.Tree.Forms
import Flowtract.GoogleSql.Core.Merge.Partitions

/-!
# Flowtract.GoogleSql.Tree.Script.Replaced — the statement that collects partitions, and the lemma about it

`Core.Partitions.replace_steps` is a lemma for authors of proofs. It speaks about the query `partsPlan`, and the statement of dbt it is
meant for is turned into a query by the reader of scripts and the conversion. Nothing else in the specification would notice when these
two part. Here the reader and the conversion run on the statement, and the result is `partsPlan`: after a change of one side alone this
file does not compile.

It starts from the tree the analyzer gives for the statement; that the analyzer gives this tree for the text dbt sends is trusted. It is
shown for one form of the partition, a TIMESTAMP column cut to the day. The other four queries of `replace_steps` are not covered.
-/

namespace Flowtract.GoogleSql.Tree.Replaced

open Core (SqlType)
open Forms (hd fn typedFn)

def stamp : Ty := .simple "TIMESTAMP"
def datePart : Ty := .enum "googlesql.functions.DateTimestampPart" "googlesql/public/functions/datetime.proto"
/-- 意味: 新しい行のテーブルの、日時の列。 -/
def moment : Col := ⟨1, "t", "moment", stamp⟩
def days : Col := ⟨2, "$aggregate", "$agg1", .array stamp⟩
def one : Ty := .struct [("", .array stamp)]
def made : Col := ⟨3, "$make_struct", "$struct", one⟩
def out : Col := ⟨4, "$query", "$col1", one⟩

/-- 意味: `(SELECT AS STRUCT ARRAY_AGG(DISTINCT TIMESTAMP_TRUNC(moment, DAY) IGNORE NULLS) FROM T)` を値とする問い合わせの、解析器の答えの形。 -/
def collected (T : String) : Stmt :=
  ⟨[("$col1", out)], .project (hd [out]) [(out, .subquery one "SCALAR" [] none
    (.project (hd [made]) [(made, .makeStruct one [.col days false])]
      (.aggregate (hd [days]) (.table (hd [moment]) T "" [0]) [] [(days, .mk (fn "array_agg") (.array stamp)
        [.call (typedFn "timestamp_trunc" [stamp, datePart] stamp) stamp [.col moment false, .lit datePart (.enum 3) false 0]]
        true "IGNORE_NULLS" none [] none)])))] (.singleRow (hd [])), false⟩

/-- 意味: 日時の配列の変数 `parts` が 1 つある、スクリプトの途中。 -/
def scope : Scope := { target := "L", vars := [⟨"parts", .array stamp, "P"⟩] }

/-- 意味: `SET (parts) = (SELECT AS STRUCT …)` を、製品の読み方と変換でパイプラインのノードの問い合わせにしたもの。 -/
def converted (T : String) : V Core.Rel := do
  match (← scope.setOf false ["parts"] (← scope.fieldsQuery (collected T))).1 with
  | [.set a] => do .ok (← a.held.conv ⟨fun _ => some ⟨["moment"], [.timestamp], [some 0]⟩, [], [], [], false⟩).2
  | _ => bad "SET" "not one assignment"

/-- 題名: dbt が、置き換える分割を集める文は、`replace_steps` の前提が述べる問い合わせになる -/
theorem parts_converted (T : String) :
    converted T = .ok (Core.Partitions.partsPlan .timestamp (.call (.lib (.time (.trunc .day))) [.col 0]) T) := by
  with_unfolding_all rfl

end Flowtract.GoogleSql.Tree.Replaced
