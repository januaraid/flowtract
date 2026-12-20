import Flowtract.Verify.Saved
import Flowtract.Reading.Columns

/-!
# Flowtract.Verify.SavedColumns — where the names of the columns of a final table come from

A proposition about a final table speaks of "the value at position 2"; the statement binds an
output column by its position and its type, never by its name. The name a person reads in the
catalog has therefore to be the name **the present SQL** gives to this position: a name left over
from another SQL would show a proved requirement about the wrong column.

The only source of these names is a saved verification result. It records the output columns the
run derived from its SQL (`Verify.outputColumnsJson`), and they are used only if everything they
are derived from is the same now (`nameKinds`, `targetNames`). Otherwise the catalog shows
positions and says why (`whyPositions`). The specification, the proofs and the other files do not
matter here: they do not enter the derivation, so the names stay while a requirement is edited.
-/

namespace Flowtract.Verify.Saved

open Flowtract.Adapter (Json)

/-- **What the names and types of the output columns are derived from.**

意味: 出力の列の名前と型を決めるもの。フレームワークと方言と実行エンジン、宣言されたスキーマ、実装（SQL）、
変換の規則（ツールの形式意味論）、解析器。 -/
def nameKinds : List Kind := [.configuration, .schemas, .implementation, .toolSemantics, .analyzer]

/-- 意味: 出力の列の名前と型を決めるもののすべてが、保存したときと現在とで、両方にあって等しいか。 -/
def namesArePresent (saved current : Identities) : Bool :=
  nameKinds.all fun k => compare (saved k) (current k) == .equal

/-- **Names or positions.** The output columns a saved result recorded, only if they are those of
the present SQL.

意味: 最終テーブルの列の名前として示すもの。保存した検証結果が記録した列を、それが現在の SQL の列だと
確かめられるときだけ使う。「なし」なら、位置で示す。

例: 保存したあとに SQL の 2 つの別名を入れ替えると、実装の識別が変わるので「なし」になる。 -/
def targetNames (recorded : Schema.Table) (saved current : Identities) : Option Schema.Table :=
  if namesArePresent saved current then some recorded else none

/-- 意味: 列を名前でなく位置で示す理由の文。`none` は、その最終テーブルの保存した検証結果が無いとき。 -/
def whyPositions (compared : Option (Identities × Identities)) : String :=
  (match compared with
    | none => "現在の SQL の検証結果が無いため"
    | some (saved, current) =>
      if nameKinds.any fun k => compare (saved k) (current k) == .different then
        "保存した検証結果のあとで SQL かスキーマなどが変わったため"
      else "保存した検証結果が現在の SQL のものか確認できないため") ++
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

/-- 題名: 列の名前を示すのは、その名前を決めるものがすべて、保存したときと現在とで等しいときだけで、示すのは記録した列そのものである

変数:
* `recorded` — 保存した検証結果が記録した出力の列。例: `order_id`、`customer_id`、`amount_cents`
* `saved` — 保存した検証結果の識別
* `current` — 現在の対象の識別
* `shown` — 名前として示す列
* `k` — 名前を決めるものの種類。例: 実装 -/
theorem targetNames_present (recorded shown : Schema.Table) (saved current : Identities)
    (h : targetNames recorded saved current = some shown) :
    shown = recorded ∧ ∀ k ∈ nameKinds, ∃ v, v ≠ "" ∧ saved k = some v ∧ current k = some v := by
  unfold targetNames at h
  split at h
  next hk =>
    cases h
    refine ⟨rfl, fun k hm => ?_⟩
    have := List.all_eq_true.1 hk k hm
    exact (compare_equal_iff _ _).1 (by simpa using this)
  next => cases h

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
    ∃ x, a.implementation = .ok x ∧ b.implementation = .ok x := by
  obtain ⟨v, -, h1, h2⟩ := (targetNames_present _ _ _ _ h).2 .implementation (by decide)
  simp only [Current.identities, Object.current] at h1 h2
  cases ha : a.implementation with
  | error _ => rw [ha] at h1; cases h1
  | ok x =>
    cases hb : b.implementation with
    | error _ => rw [hb] at h2; cases h2
    | ok y =>
      rw [ha] at h1; rw [hb] at h2
      simp only [Except.map, Except.toOption, Option.some.injEq] at h1 h2
      have : x = y := Implementation.tree_inj (Tree.identity_inj
        (hcoll _ (by simp [Object.hashed, ha, Except.toOption]) _
          (by simp [Object.hashed, hb, Except.toOption])) (h1.trans h2.symm))
      exact ⟨x, rfl, by rw [this]⟩

/-- 題名: 一致すると判定された検証結果からは、記録した列の名前がいつも示される

変数:
* `recorded` — 保存した検証結果が記録した出力の列
* `saved` — 保存した検証結果の識別
* `current` — 現在の対象の識別 -/
theorem targetNames_of_corresponds (recorded : Schema.Table) (saved current : Identities)
    (h : correspondence saved current = .corresponds) :
    targetNames recorded saved current = some recorded := by
  have hk := (corresponds_iff saved current).1 h
  have : namesArePresent saved current = true :=
    List.all_eq_true.2 fun k _ => by simpa using (compare_equal_iff _ _).2 (hk k)
  simp [targetNames, this]

/-- What the generator of the catalog is given: per saved result the table with its columns, or
why positions are shown. -/
def columnsShownJson (d : Document) (current : Identities) : Json :=
  match (recordedColumns d).bind fun t => targetNames t d.identities current with
  | some t => .obj [("table", .str d.target), ("columns", .arr (t.columns.map fun c =>
      .obj [("name", .str c.name), ("type", .str c.type.name)])), ("why", .null)]
  | none => .obj [("table", .str d.target), ("columns", .null),
      ("why", .str (whyPositions (some (d.identities, current))))]

end Flowtract.Verify.Saved
