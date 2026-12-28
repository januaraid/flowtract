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
    (h : t ∈ i.translation.inputs ++ i.unread) :
    ∃ l, itemsJson i r .outsidePremises = .arr l ∧ premiseJson (.inputSchema t) ∈ l := by
  refine ⟨_, rfl, List.mem_map.2 ⟨.premise (.premise (.inputSchema t)), ?_, rfl⟩⟩
  simp only [reportItems, printedPremises, List.map_append, List.mem_append, List.mem_map] at h ⊢
  simp [h]

/-- 題名: 1 つの文が 2 度以上参照する外部の入力があれば、検証の報告は、その行が文の中で変わらないことを、入力の名前とともに、外部で確認する前提として挙げる

文と文の間に入力の行が変わることは、モデルに含まれるので、前提ではない（`Translate.Delivered.Separate.covers`）。

変数:
* `i` — 検証の実行への入力。例: `raw.orders` を自分自身と結合する文を持つパイプラインの検証
* `r` — 検証の報告の内容。例: その検証の報告 -/
theorem inputsUnchanged_listed (i : Input) (r : Report) (h : i.translation.repeated ≠ []) :
    ∃ l, itemsJson i r .outsidePremises = .arr l ∧ (PrintedPremise.inputsUnchanged i.translation.repeated).toJson ∈ l := by
  have hm : PrintedPremise.inputsUnchanged i.translation.repeated ∈ inputsUnchangedOf i := by
    unfold inputsUnchangedOf
    simp [h]
  refine ⟨_, rfl, List.mem_map.2 ⟨.premise (.inputsUnchanged i.translation.repeated), ?_, rfl⟩⟩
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

/-- 題名: 検証の報告は、読み取りの前提の文をどれも挙げ（既定のタイムゾーンについての弱い方の文は、強い方があれば挙げない）、閉包の外からの干渉と標準の文についての前提は、種類の付いた 1 件だけにする

**Every premise of the reading is printed, and none of the two that have a kind of their own a second time.** Both output forms print this list.

変数:
* `i` — 検証の実行への入力
* `r` — 検証の報告の内容
* `t` — 読み取りの前提の文
* `ns` — その前提が当たるノード
* `x` — 報告に書く前提 1 件 -/
theorem reading_listed (i : Input) (r : Report) :
    (∀ t ∈ i.translation.toldPremises, ∃ x ∈ printedPremises i r, x.toJson.getStr? "text" = some t) ∧
      (∀ t ∈ i.translation.readingPremises, t ∈ i.translation.toldPremises ∨ t = GoogleSql.Tree.stampPremise ∧ GoogleSql.Tree.zonePremise ∈ i.translation.toldPremises) ∧
      ∀ t ∈ saidByKind r, ∀ ns, PrintedPremise.reading t ns ∉ printedPremises i r := by
  refine ⟨?_, fun _ => i.translation.toldPremises_all, ?_⟩
  · intro t ht
    by_cases hk : t ∈ saidByKind r
    · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hk
      refine ⟨.premise p, ?_, ?_⟩
      · simp only [printedPremises, List.mem_append]
        exact .inl (.inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem (List.mem_append_left _ hp)))))))
      · cases p <;> first | (rw [← Option.some.inj e]; rfl) | cases e
    · refine ⟨.reading t (i.translation.concerning t), ?_, rfl⟩
      simp only [printedPremises, List.mem_append]
      exact .inl (.inr (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simpa using hk⟩, rfl⟩))
  · intro t hk ns ht
    simp only [printedPremises, generatedPremises, inputsUnchangedOf, rowsVisibleOf, List.mem_append, List.mem_map, List.mem_cons, List.mem_filter] at ht
    rcases ht with (((((⟨_, -, e⟩ | h) | e) | ⟨_, -, e⟩) | h) | ⟨_, ⟨-, h⟩, e⟩) | ⟨_, -, e⟩
    · cases e
    · rcases h with h | h <;> split at h <;> simp at h
    · simp at e
    · cases e
    · rcases h with ⟨_, -, e⟩ | h
      · cases e
      · split at h <;> simp at h
    · cases e; simp [hk] at h
    · cases e

/-- 題名: 検証の報告は、正常実行の結果のところに、読み飛ばした文を、ノードとともにすべて挙げる

**The result of normal execution names every statement whose success it does not cover.**

変数:
* `i` — 検証の実行への入力。例: テーブルの作成の後に `GRANT` を送るパイプラインの検証
* `row` — 正常実行の結果 -/
theorem passed_beside_run (i : Input) (row : ObligationRow) : ∃ l, (normalExecutionJson i row).get? "passedOver" = some (.arr l) ∧
    ∀ p ∈ i.translation.statementPremises, GoogleSql.Tree.isPassed p.2 = true → passedJson p ∈ l :=
  ⟨(passedStatements i).map passedJson, rfl, fun _ hp h => List.mem_map_of_mem (List.mem_filter.2 ⟨hp, h⟩)⟩

end Flowtract.Verify
