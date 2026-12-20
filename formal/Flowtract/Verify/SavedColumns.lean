import Flowtract.Verify.Saved
import Flowtract.Reading.Columns

/-!
# Flowtract.Verify.SavedColumns — where the names of the columns of a final table come from

A proposition about a final table speaks of "the value at position 2"; the statement binds an
output column by its position and its type, never by its name. The name a person reads in the
catalog has therefore to be the name **the present SQL** gives to this position: a name left over
from another SQL would show a proved requirement about the wrong column.

The only source of these names is a saved verification result. It records the output columns the
run derived from its SQL (`Verify.outputColumnsJson`), and they are a fact about the present
object only while the result corresponds to it (`targetNames`). Otherwise they belong to the
record, and the catalog shows positions and says why (`whyPositions`).
-/

namespace Flowtract.Verify.Saved

open Flowtract.Adapter (Json)

/-- **Names or positions.** The output columns a saved result recorded, only if the result
corresponds to the present object.

意味: 最終テーブルの列の名前として示すもの。保存した検証結果が現在の対象と一致するときだけ、記録した列を使う。
「なし」なら、位置で示す。

例: 保存したあとに SQL の 2 つの別名を入れ替えると、再検証が必要になるので「なし」になる。 -/
def targetNames (recorded : Schema.Table) (saved current : Identities) : Option Schema.Table :=
  if correspondence saved current = .corresponds then some recorded else none

/-- 意味: 列を名前でなく位置で示す理由の文。`none` は、その最終テーブルの保存した検証結果が無いとき。 -/
def whyPositions (compared : Option (Identities × Identities)) : String :=
  (match compared with
    | none => "現在の対象の検証結果が無いため"
    | some (saved, current) => match correspondence saved current with
      | .needsReverification => "保存した検証結果が現在の対象と一致しないため"
      | _ => "保存した検証結果の有効性を確認できないため") ++
  "、最終テーブルの列を、名前でなく位置で示しています。"

/-- The output columns a document records, as a table; none where they cannot be read. -/
def recordedColumns (d : Document) : Option Schema.Table := do
  let cs ← (← (← d.content.get? "outputColumns").items?).mapM fun c => do
    if !hasExactly c ["name", "type"] then none
    let type ← match ← c.getStr? "type" with
      | "BOOL" => some Schema.ColType.bool
      | "INT64" => some Schema.ColType.int64
      | _ => none
    pure ({ name := ← c.getStr? "name", type } : Schema.Column)
  pure { table := d.target, columns := cs }

/-- 題名: 最終テーブルの列の名前を示すのは、保存した検証結果が現在の対象と一致するときで、そのときに限る。示すのは記録した列そのものである

変数:
* `recorded` — 保存した検証結果が記録した出力の列。例: `order_id`、`customer_id`、`amount_cents`
* `saved` — 保存した検証結果の識別
* `current` — 現在の対象の識別
* `shown` — 名前として示す列 -/
theorem targetNames_iff (recorded shown : Schema.Table) (saved current : Identities) :
    targetNames recorded saved current = some shown ↔
      correspondence saved current = .corresponds ∧ shown = recorded := by
  unfold targetNames
  split <;> simp_all [eq_comm]

/-- 題名: 列の名前を示すなら、要約関数が衝突しない限り、現在の実装（すべてのノードの SQL を含む）は、その名前を導いた実装と同じである

**A name is never shown from another SQL.** Let the saved identifications be those of the object
`a` of the run and the present ones those of `b`. If names are shown, the two implementations are
the same — every node with its SQL —, unless the hash collides on them. So after two output aliases
were swapped, no name is shown.

変数:
* `sha` — バイト列を要約値にする関数。例: SHA-256
* `a` — 結果を保存した検証の対象
* `b` — 現在の対象
* `recorded` — 保存した検証結果が記録した出力の列
* `shown` — 名前として示す列 -/
theorem targetNames_same_sql (sha : ByteArray → String) (a b : Object) (recorded shown : Schema.Table)
    (hcoll : ∀ x ∈ a.hashed, ∀ y ∈ b.hashed, sha x = sha y → x = y)
    (h : targetNames recorded (a.current sha).identities (b.current sha).identities = some shown) :
    ∃ x, a.implementation = .ok x ∧ b.implementation = .ok x :=
  (corresponds_same_object sha a b hcoll ((targetNames_iff _ _ _ _).1 h).1).2.1

/-- What the generator of the catalog is given: per saved result the table with its columns, or
why positions are shown. -/
def columnsShownJson (d : Document) (current : Identities) : Json :=
  match (recordedColumns d).bind fun t => targetNames t d.identities current with
  | some t => .obj [("table", .str d.target), ("columns", .arr (t.columns.map fun c =>
      .obj [("name", .str c.name), ("type", .str c.type.name)])), ("why", .null)]
  | none => .obj [("table", .str d.target), ("columns", .null),
      ("why", .str (whyPositions (some (d.identities, current))))]

end Flowtract.Verify.Saved
