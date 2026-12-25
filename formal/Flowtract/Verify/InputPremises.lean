import Flowtract.Verify.Render

/-!
# Flowtract.Verify.InputPremises — the schemas of the input tables among the outside premises

The report of a verification names, for every declared external input table, the schema to
confirm in the real environment; the columns, and the fields inside their STRUCTs, whose mode
REQUIRED the proof goals rely on are `Translate.requiredNames`.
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

/-- 題名: テーブルを作り、外部の入力テーブルを持つ閉包の報告は、入力テーブルの行が 1 回の実行の間に変わらないことを、テーブルの名前とともに、外部で確認する前提として挙げる

閉包の操作が残すテーブルは、外部の入力ではないので、ここには現れない（`Translate.step_operations`）。

変数:
* `i` — 検証の実行への入力。例: `raw.orders` から `mart.valid_orders` を作るパイプラインの検証
* `r` — 検証の報告の内容。例: その検証の報告 -/
theorem inputsUnchanged_listed (i : Input) (r : Report) (hb : buildsTables i.translation = true) (h : i.translation.inputs.isEmpty = false) :
    ∃ l, itemsJson i r .outsidePremises = .arr l ∧ (PrintedPremise.inputsUnchanged (i.translation.inputs.map (·.table))).toJson ∈ l := by
  have hm : PrintedPremise.inputsUnchanged (i.translation.inputs.map (·.table)) ∈ inputsUnchangedOf i := by
    unfold inputsUnchangedOf
    simp [hb, h]
  refine ⟨_, rfl, List.mem_map.2 ⟨.premise (.inputsUnchanged (i.translation.inputs.map (·.table))), ?_, rfl⟩⟩
  simp only [reportItems, printedPremises, List.mem_map, List.mem_append]
  exact ⟨_, .inl (.inl (.inl (.inl (.inl (.inr (.inl hm)))))), rfl⟩

/-- 題名: 行を次の実行に持ち越すテーブルがある閉包の報告は、実行するアカウントにその行と値が隠されていないことを、テーブルの名前とともに、外部で確認する前提として挙げる

変数:
* `i` — 検証の実行への入力。例: 日々の行を `mart.sales` に加えるパイプラインの検証
* `r` — 検証の報告の内容。例: その検証の報告 -/
theorem rowsVisible_listed (i : Input) (r : Report) (h : i.translation.states.isEmpty = false) :
    ∃ l, itemsJson i r .outsidePremises = .arr l ∧ (PrintedPremise.rowsVisible (i.translation.states.map (·.table))).toJson ∈ l := by
  have hm : PrintedPremise.rowsVisible (i.translation.states.map (·.table)) ∈ rowsVisibleOf i.translation := by simp [rowsVisibleOf, h]
  refine ⟨_, rfl, List.mem_map.2 ⟨.premise (.rowsVisible (i.translation.states.map (·.table))), ?_, rfl⟩⟩
  simp only [reportItems, printedPremises, List.mem_map, List.mem_append]
  exact ⟨_, .inl (.inl (.inl (.inl (.inl (.inr (.inr hm)))))), rfl⟩

/-- 題名: 検証の報告は、宣言されたどの契約も、Flowtract が加えたどの容量の前提も、実行の時点の前提も、読み飛ばした文が成功するという前提も、外部で確認する前提として、出どころとともに挙げる

**No contract and no generated premise is left out of the report.** Its JSON form carries the origin (`PrintedPremise.toJson`).

変数:
* `i` — 検証の実行への入力。例: `ML.PREDICT` を呼ぶパイプラインの検証
* `r` — 検証の報告の内容。例: その検証の報告 -/
theorem declared_listed (i : Input) (r : Report) : ∃ l, itemsJson i r .outsidePremises = .arr l ∧
    (∀ c ∈ i.translation.contracts, (PrintedPremise.contract i.contractsTerm i.translation.reader c).toJson ∈ l) ∧
    (∀ p ∈ i.translation.premises, (PrintedPremise.environment p.1 p.2).toJson ∈ l) ∧
    (i.translation.clockNodes ≠ [] → (PrintedPremise.clock i.translation.clockNodes).toJson ∈ l) ∧
    ∀ p ∈ i.translation.statementPremises, (PrintedPremise.statementSuccess p.1 p.2).toJson ∈ l := by
  refine ⟨_, rfl, fun c hc => List.mem_map.2 ⟨.premise (.contract i.contractsTerm i.translation.reader c), ?_, rfl⟩,
    fun p hp => List.mem_map.2 ⟨.premise (.environment p.1 p.2), ?_, rfl⟩,
    fun hc => List.mem_map.2 ⟨.premise (.clock i.translation.clockNodes), ?_, rfl⟩,
    fun p hp => List.mem_map.2 ⟨.premise (.statementSuccess p.1 p.2), ?_, rfl⟩⟩
  · simp [reportItems, printedPremises, hc]
  · simp only [reportItems, printedPremises, List.mem_map, List.mem_append]
    exact ⟨_, .inl (.inl (.inr (List.mem_append_left _ (List.mem_map_of_mem hp)))), rfl⟩
  · simp only [reportItems, printedPremises, List.mem_map, List.mem_append]
    exact ⟨_, .inl (.inl (.inr (List.mem_append_right _ (by simp [hc])))), rfl⟩
  · simp only [reportItems, printedPremises, List.mem_map, List.mem_append]
    exact ⟨_, .inr ⟨p, hp, rfl⟩, rfl⟩

/-- 題名: 検証の報告は、正常実行の結果のところに、読み飛ばした文を、ノードとともにすべて挙げる

**The result of normal execution names every statement whose success it does not cover.**

変数:
* `i` — 検証の実行への入力。例: テーブルの作成の後に `GRANT` を送るパイプラインの検証
* `row` — 正常実行の結果 -/
theorem passed_beside_run (i : Input) (row : ObligationRow) : ∃ l, (normalExecutionJson i row).get? "passedOver" = some (.arr l) ∧
    ∀ p ∈ i.translation.statementPremises, GoogleSql.Tree.isPassed p.2 = true → passedJson p ∈ l :=
  ⟨(passedStatements i).map passedJson, rfl, fun _ hp h => List.mem_map_of_mem (List.mem_filter.2 ⟨hp, h⟩)⟩

end Flowtract.Verify
