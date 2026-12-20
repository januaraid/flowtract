import Flowtract.Verify.Render

/-!
# Flowtract.Verify.InputPremises — the schemas of the input tables among the outside premises

The report of a verification names, for every declared external input table, the schema to
confirm in the real environment; the columns whose mode REQUIRED the proof goals rely on are
`Schema.Table.requiredNames` (`Translate.requiredStatement` is written from that list).
-/

namespace Flowtract.Verify

/-- 題名: 検証の報告は、モデルのどの入力テーブルについても、期待するスキーマを外部で確認する前提として挙げる

変数:
* `i` — 検証の実行への入力。例: `mart.valid_orders` の検証
* `r` — 検証の報告の内容。例: その検証の報告
* `t` — 外部入力テーブルの宣言。例: `raw.orders` の宣言
* `l` — 報告の、外部で確認する前提の一覧。例: `raw.orders` のスキーマと、決まった前提の文 -/
theorem inputSchema_listed (i : Input) (r : Report) (t : Schema.Table)
    (h : t ∈ i.model.inputs) :
    ∃ l, itemsJson i r .outsidePremises = .arr l ∧ premiseJson (.inputSchema t) ∈ l := by
  refine ⟨_, rfl, List.mem_map.2 ⟨.premise (.premise (.inputSchema t)), ?_, rfl⟩⟩
  simp [reportItems, printedPremises, h]

end Flowtract.Verify
