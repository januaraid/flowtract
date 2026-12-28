import Flowtract.Translate.Refusal

/-!
# Flowtract.Translate.OutsideRange — what the reading finds outside the supported range

`step_outside` is about the refusals of the conversion. A part of what is outside the range is found before, when the artifacts are read. `reading_outside` says of this end what `step_outside`
says of the other; `done_in_range` that a translation is never handed out when the reading found such a thing in the closure.
-/

namespace Flowtract.Adapter

theorem closureUnsupported_name {e : Content} {C : List String} {d : String × String × String} (h : d ∈ closureUnsupported e C) : d.1 ∈ C := by
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 h
  split at h
  · obtain ⟨f, -, rfl⟩ := List.mem_map.1 h; exact hn
  · cases h

theorem recognise_unsupported {i : ReadInput} {a b : Bool} {r : Reading} (h : recognise i a b = .ok r) : ∀ d ∈ r.unsupported, d.1 = "" := by
  have df : ∀ j, ∀ d ∈ Dataform.unsupported j, d.1 = "" := by
    intro j d hd
    unfold Dataform.unsupported at hd
    rcases List.mem_append.1 hd with hd | hd <;> (obtain ⟨f, -, rfl⟩ := List.mem_map.1 hd; rfl)
  have db : ∀ j, ∀ d ∈ Dbt.unsupported j, d.1 = "" := by
    intro j d hd
    unfold Dbt.unsupported at hd
    rcases List.mem_append.1 hd with hd | hd <;> (obtain ⟨f, -, rfl⟩ := List.mem_map.1 hd; rfl)
  unfold recognise at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h; exact df _
          · cases h
      · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
          · cases h; exact db _
      · cases h

/-- What a reading that ends outside the range names. -/
theorem readAnswer_unsupported (i : ReadInput) (w : Cli.UnsupportedError) (h : (readAnswer i).outcome = .unsupported w) :
    (∃ k, w = .combination k) ∨ ∃ ds, w = .artifact ds ∧ ds ≠ [] ∧
      ∀ d ∈ ds, ∃ rep, (readAnswer i).report = some rep ∧ ((d.1 = "" ∧ d ∈ rep.reading.unsupported) ∨
        ∃ tr, rep.target = some tr ∧ d.1 ∈ tr.closure ∧ d ∈ closureUnsupported rep.reading.extraction.content tr.closure) := by
  unfold readAnswer at h ⊢
  split at h
  · cases h
  · rename_i inv hp
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        split at h
        · cases h
        · rename_i k hk
          split at h
          · cases h; exact .inl ⟨k, rfl⟩
          · rename_i h3
            split at h
            · cases h
            · rename_i r hr
              have hu := recognise_unsupported hr
              dsimp only at h ⊢
              rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
              unfold judge at h
              split at h
              · cases h
              · rename_i hm
                split at h
                · rename_i o ho
                  dsimp only at h
                  subst h
                  unfold Cli.combinationOutcome at ho
                  split at ho
                  · cases ho
                  · split at ho
                    · split at ho
                      · split at ho <;> cases ho
                      · cases ho
                    · cases ho; exact .inl ⟨_, rfl⟩
                · rename_i ho
                  split at h
                  · cases h
                  · rename_i hq
                    split at h
                    · rename_i u us hus
                      cases h
                      exact .inr ⟨_, rfl, List.cons_ne_nil _ _, fun d hd => ⟨_, rfl, .inl ⟨hu d (hus ▸ hd), hus ▸ hd⟩⟩⟩
                    · rename_i hus
                      split at h
                      · cases h
                      · rename_i t ht
                        split at h
                        · cases h
                        · rename_i hs
                          have hj : (judge inv r).2 = (judgeTarget r.extraction.content r.sameBranches t).2 := by
                            unfold judge; simp only [hm, ho, hq, hus, ht, hs, Bool.false_eq_true, ↓reduceIte]
                          unfold judgeTarget at h hj
                          split at h
                          · cases h
                          · split at h
                            · cases h
                            · rename_i hx _ C hC
                              split at h
                              · cases h
                              · rename_i hmiss
                                split at h
                                · cases h
                                · rename_i u us hc
                                  cases h
                                  simp only [hx, hC, hmiss, hc] at hj
                                  exact .inr ⟨_, rfl, List.cons_ne_nil _ _, fun d hd => by have hd := hc ▸ hd; exact ⟨⟨r, _, _, _, (judge inv r).2⟩, rfl, .inr ⟨_, hj, closureUnsupported_name hd, hd⟩⟩⟩

end Flowtract.Adapter

namespace Flowtract.Translate

open Adapter

/-- 題名: 読み取りの段で対応範囲の外と分かったときも、変換は終了コード 4 で終わり、理由は、未対応の組合せか、成果物の全体についてのものか、対象の依存閉包のノードについてのものである

**What the reading finds outside the range ends the conversion with 4, and says where.** `step_outside` says the same of what the conversion itself refuses.

成果物の全体についての理由は、どのノードのものでもないので、ノードの名前が空である。その見出しは、成果物の、対応範囲の外のキーである（例: `projectConfig.x`）。理由は、読み取りがそこに
見つけたもの（`Reading.unsupported`、`closureUnsupported`）の 1 つで、作られたものではない。

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `w` — 断った理由
* `k` — 処理しない組合せ。例: dbt、GoogleSQL、別のエンジン
* `ds` — 理由の一覧（ノード、見出し、書かれた内容）
* `d` — その 1 つ。例: `p.mart.orders`、`config.partition_by.time_ingestion_partitioning`、`true`
* `rep` — 読み取りの報告
* `tr` — 対象についての報告 -/
theorem reading_outside (sha : ByteArray → String) (i : StepInput) (hc : CommandAccepted i) (w : Cli.UnsupportedError) (h : i.reading.outcome = .unsupported w) :
    step sha i = .refused i.reading ∧ Cli.exitCode i.reading.outcome = 4 ∧
      ((∃ k, w = .combination k) ∨ ∃ ds, w = .artifact ds ∧ ds ≠ [] ∧
        ∀ d ∈ ds, ∃ rep, i.reading.report = some rep ∧ ((d.1 = "" ∧ d ∈ rep.reading.unsupported) ∨
          ∃ tr, rep.target = some tr ∧ d.1 ∈ tr.closure ∧ d ∈ closureUnsupported rep.reading.extraction.content tr.closure)) :=
  ⟨step_reading_refused sha i hc (by rw [h]; exact nofun), by rw [h]; rfl, readAnswer_unsupported _ w h⟩

/-- 題名: 変換が渡されたなら、成果物の全体にも、対象の依存閉包のどのノードにも、読み取りの段で分かる対応範囲の外の理由は無い

**Nothing the reading finds outside the range gets into a translation.**

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 読み取りの報告
* `tr` — 対象についての報告
* `n` — 依存閉包のノード。例: `stg.orders` -/
theorem done_in_range {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep tr, i.reading.report = some rep ∧ rep.target = some tr ∧ rep.reading.unsupported = [] ∧
      ∀ n ∈ rep.reading.extraction.content.nodes, n.name ∈ tr.closure → n.unsupported = [] := by
  obtain ⟨f, hf, -⟩ := run_separate (step_done h)
  have F := fixed_facts hf
  obtain ⟨-, -, -, -, -, -, -, hu, hcons, -, -, -, hc, -⟩ := delivered_target _ _ _ F.delivered F.report F.target
  refine ⟨_, _, F.report, F.target, hu, fun n hn hm => List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_⟩
  have := closureUnsupported_complete _ hcons.unique _ n hn hm x hx
  rw [hc] at this; cases this

end Flowtract.Translate
