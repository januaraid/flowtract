import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.Warned — no warning of the reading about the closure is lost on the way to the translation

`step_input_warned` and `step_flag_warned` speak about the input tables and about the full-refresh flag. The
theorem here is about every warning of the reading that concerns the artifact as a whole or a node of the closure.
-/

namespace Flowtract.Translate

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

theorem filterSettled_other {ds : List Done} {w : Adapter.Warning} (h : w.code ≠ "setting_premise") : filterSettled ds w = some w := by
  unfold filterSettled
  split
  · rfl
  · rename_i y hy
    have hp := List.find?_some hy
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    exact absurd (hp.2.elim (fun e => by rw [e]; rfl) (·.1.2)) h

theorem filterSettled_some {ds : List Done} {w v : Adapter.Warning} (h : filterSettled ds w = some v) :
    v.code = w.code ∧ (∃ s, v.subject = w.subject ++ s) ∧ (v.confirm = w.confirm ∨ w.confirm = Adapter.filterPremise) := by
  unfold filterSettled at h
  split at h
  · cases h; exact ⟨rfl, ⟨"", by simp⟩, .inl rfl⟩
  · dsimp only at h
    split at h
    · rename_i hc
      cases h
      split <;> exact ⟨rfl, ⟨_, String.append_assoc ..⟩, .inr hc⟩
    · split at h
      · cases h
      · cases h; exact ⟨rfl, ⟨_, String.append_assoc ..⟩, .inl rfl⟩

/-- 題名: 成果物の全体についての警告と、渡された変換のノードについての警告は、読み取りから変換へ、すべて引き継がれる。例外は、文を読めば足りると分かった絞り込みの要求、無効にしたテーブルの警告、閉包の外についての全件更新の指定の警告である

絞り込みの要求についての警告が無くなるのは、そのノードの文が、要求するテーブルを読むところが、どれも分割の列で絞っているか、どれも COPY か CLONE の元の読み取りであるときだけである。
絞り込みの要求について載るときには、対象に、列の名前と、絞っていると分からない文を名指す句が付き、確認する事実が、検証しない問い合わせについてだけのものになることがある。

この命題が述べない警告は 2 つある。無効にしたテーブルを入力とみなすという警告（`disabled_table_is_input`）は、閉包の操作がそのテーブルを書くとき、入力ではないので載らない。成果物の全体についての、全件更新の指定に依るかもしれないという警告（`Adapter.flagCodes`）は、
述べているモデルが閉包に無いとき、載らない。ノードが自分のテーブルを読むことについての絞り込みの警告が無くなるときに、絞っていることは、述べない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `w` — 読み取りの警告。例: `mart.daily` の `expirationDays` についてのもの
* `x` — 渡された変換の警告
* `s` — 対象に付く列の名前
* `r` — 成果物から読み取った、絞り込みを要求するテーブルのノード
* `n` — そのテーブルを読むノード
* `c` — 成果物が宣言する、そのテーブルの分割の列 -/
theorem step_warned (h : step sha i = .done format toFile d) : ∃ rep, i.reading.report = some rep ∧
    ∀ w ∈ rep.reading.warnings, w.node = "" ∧ w.code ∉ Adapter.flagCodes ∨ w.node ∈ d.nodes.map (·.name) → w.code ≠ "disabled_table_is_input" →
      (∃ x ∈ d.warnings, x.code = w.code ∧ (∃ s, x.subject = w.subject ++ s) ∧ (x.confirm = w.confirm ∨ w.confirm = Adapter.filterPremise)) ∨
        ∃ r ∈ rep.reading.extraction.content.nodes, w = Adapter.filterReader w.node r.name ∧ ∃ c, r.filterOn = some c ∧
          (w.node ≠ r.name → ∃ n ∈ d.nodes, n.name = w.node ∧ (n.source.pruned r.name (some c) = true ∨ n.source.onlyCopies r.name = true)) := by
  obtain ⟨f', -, -, hf', -, -, -, -, -, hcl, -⟩ := run_facts (step_done h)
  obtain ⟨f, p, cl, hok, ⟨_, _, _, rfl⟩, hlen, -, -, -, -, hraw, -⟩ := run_assembled (step_done h)
  have hf := fixed_facts hok
  have er := Option.some.inj (hf'.report.symm.trans hf.report)
  have et := Option.some.inj (hf'.target.symm.trans (er ▸ hf.target))
  refine ⟨_, hf.report, fun w hw hn hd => ?_⟩
  have hd' : (w.code == "disabled_table_is_input") = false := by simpa using hd
  have mem : ∀ {x}, (if (usedInputs f p.done).any (·.table == w.node) then some w else (filterSettled p.done w).map (·.placed f.static.tr.closure)) = some x →
      x ∈ (assembled sha i f p cl).warnings := fun hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨w, List.mem_filter.2 ⟨hw, by
        rw [hd']
        rcases hn with ⟨h1, h2⟩ | h1
        · simp [h1, h2]
        · have : f.static.tr.closure.contains w.node = true := by rw [List.contains_eq_mem, decide_eq_true_eq, ← et, ← hcl]; exact h1
          simp only [this, Bool.or_true, Bool.true_or, Bool.false_and, Bool.not_false, Bool.and_true]⟩, hx⟩))
  by_cases hin : (usedInputs f p.done).any (·.table == w.node) = true
  · exact .inl ⟨w, List.mem_append_left _ (mem (by rw [hin]; rfl)), rfl, ⟨"", by simp⟩, .inl rfl⟩
  · cases hv : filterSettled p.done w with
    | none =>
      obtain ⟨y, hym, hy, ew, x, hx, hxa, hxn⟩ := filterSettled_none hv
      obtain ⟨c, hcol⟩ := Option.isSome_iff_exists.1 hy
      refine .inr ⟨y.raw, hraw y hym, ew, c, hcol, fun hne => ?_⟩
      have hg := pruned_of_filtered (d := y) hx (by rw [hxa]; exact hne) (hxa ▸ hxn)
      rw [hcol] at hg
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
      have hl : k < cl.length := by omega
      exact ⟨coreNode sha p.done[k] cl[k], List.mem_iff_getElem.2 ⟨k, by simp only [assembled, List.length_zipWith]; omega, by simp only [assembled, List.getElem_zipWith]⟩, hxa, hg⟩
    | some v =>
      have e := filterSettled_some hv
      have placed : (v.placed f.static.tr.closure).code = v.code ∧ (v.placed f.static.tr.closure).subject = v.subject ∧
          (v.placed f.static.tr.closure).confirm = v.confirm := by unfold Adapter.Warning.placed; split <;> exact ⟨rfl, rfl, rfl⟩
      obtain ⟨p1, p2, p3⟩ := placed
      exact .inl ⟨_, List.mem_append_left _ (mem (by rw [ite_eq_right hin, hv]; rfl)), p1.trans e.1, by rw [p2]; exact e.2.1, by rw [p3]; exact e.2.2⟩

/-- 題名: 成果物の読み取りが、ツールの版を確かめていないと警告したなら、渡された変換も、同じ警告を持つ

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `w` — 読み取りの警告。例: 対象が `dbt 1.13.0` のもの
* `x` — 渡された変換の警告 -/
theorem step_version_told (h : step sha i = .done format toFile d) : ∃ rep, i.reading.report = some rep ∧
    ∀ w ∈ rep.reading.warnings, w.code = "version_not_confirmed" → w.node = "" →
      ∃ x ∈ d.warnings, x.code = "version_not_confirmed" ∧ (∃ s, x.subject = w.subject ++ s) := by
  obtain ⟨rep, hr, hw⟩ := step_warned h
  refine ⟨rep, hr, fun w hm hc hn => ?_⟩
  rcases hw w hm (.inl ⟨hn, by rw [hc]; decide⟩) (by rw [hc]; decide) with ⟨x, hx, h1, h2, -⟩ | ⟨t, -, ht, -⟩
  · exact ⟨x, hx, h1.trans hc, h2⟩
  · rw [ht] at hc
    have e : ∀ n t, (Adapter.filterReader n t).code ≠ "version_not_confirmed" := fun _ _ => by simp [Adapter.filterReader]
    exact absurd hc (e _ _)

end Flowtract.Translate
