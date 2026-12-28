import Flowtract.Translate.Faithful
import Flowtract.Translate.BatchReached

/-!
# Flowtract.Translate.Spans — the time span of a batch, in what a step delivers

`step_spans`: in every case of the goals of a delivered translation, the variables of the time span of a dbt `microbatch` model hold the
beginning of an hour, a day, a month or a year in UTC and the end that belongs to it, and every such span is drawn by some run.
-/

namespace Flowtract.Translate

open GoogleSql.Core (RunWorld Database Closure Step TimePart)
open GoogleSql.Core.Batch (IsStart next holds)

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

theorem step_spansIn (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ d.nodes.map (·.name) → raw.spansIn d.goal.stages = true := by
  obtain ⟨f, ds, me, hf, -, hm, -, -, -, -, -, -, hn⟩ := run_facts (step_done h)
  refine ⟨_, hf.report, fun raw hr hd => ?_⟩
  obtain ⟨n, hn', he⟩ := List.mem_map.1 hd
  obtain ⟨x, hx, e, _, -, ⟨_, -, -, hN⟩, e1, -, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := hn n hn'
  obtain ⟨m1, -, -⟩ := hf.nodes (x.node, x.sql) (hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  have a := Adapter.find_by_name _ hcons.unique x.node m1
  have b := Adapter.find_by_name _ hcons.unique raw hr
  rw [show raw.name = x.node.name by rw [← he, e1, hN.raw], a] at b
  cases b
  rw [hN.raw] at hs
  exact hs

/-- 意味: 文が作るテーブルの名前 `s` のうち、バッチの始まりの変数を持つものは `B` だけ、終わりの変数を持つものは `N` だけであること。文がこの 2 つの変数を読むとき、読むのは、この 2 つのテーブルの行である。 -/
structure Spanned (s : List String) (B N : String) : Prop where
  first : B ∈ s ∧ holds Adapter.batchStart B = true
  last : N ∈ s ∧ holds Adapter.batchEnd N = true
  only : ∀ x ∈ s, (holds Adapter.batchStart x = true → x = B) ∧ (holds Adapter.batchEnd x = true → x = N)

/-- 意味: 大きさ `p` のバッチの、任意の時間 `H`、始まり `B`、終わり `N` を作る 3 つの文。 -/
def spanNodes (p : TimePart) (H B N : String) : Closure :=
  [(H, .table GoogleSql.Core.Batch.hourPlan [.int64]), (B, .table (GoogleSql.Core.Batch.startPlan p H) [.timestamp]), (N, .table (GoogleSql.Core.Batch.endPlan p B) [.timestamp])]

/-- No name holds both variables. -/
theorem holds_apart {x : String} (h1 : holds Adapter.batchStart x = true) (h2 : holds Adapter.batchEnd x = true) : False := by
  simp only [holds, List.isSuffixOf_iff_suffix] at h1 h2
  rcases List.suffix_or_suffix_of_suffix h1 h2 with h | h <;> revert h <;> decide

theorem spansOf_closure {p : TimePart} {x : GoogleSql.Core.Stage} (h : spansOf p x = true) (n : String) (c : GoogleSql.Core.Branch) (hn : ((x.closure n c).map (·.1)).Nodup) :
    ∃ a H B N post, x.closure n c = a ++ spanNodes p H B N ++ post ∧ Spanned ((x.closure n c).map (·.1)) B N := by
  cases x with
  | kept u =>
    simp only [spansOf, List.all_cons, Bool.and_eq_true, List.all_eq_true, List.mem_append, Option.mem_toList] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hs : GoogleSql.Core.Batch.draws Adapter.batchStart Adapter.batchEnd p (u.segment c) = true := by
      have usual : GoogleSql.Core.Batch.draws Adapter.batchStart Adapter.batchEnd p (if c.present then u.update else u.create) = true := by split <;> assumption
      unfold GoogleSql.Core.Update.segment
      dsimp only
      split
      · cases hr : u.refresh with
        | none => exact usual
        | some r =>
          show GoogleSql.Core.Batch.draws Adapter.batchStart Adapter.batchEnd p (if c.present then u.rebuild.getD r else r) = true
          split
          · cases hw : u.rebuild with
            | none => exact h3 r (.inl hr)
            | some w => exact h3 w (.inr hw)
          · exact h3 r (.inl hr)
      · exact usual
    obtain ⟨a, H, B, N, post, e, hH, hB, hN, ho⟩ := GoogleSql.Core.Batch.draws_split hs
    have e' : (GoogleSql.Core.Stage.kept u).closure n c = GoogleSql.Core.Segment.closure a ++ spanNodes p H B N ++ GoogleSql.Core.Segment.closure post := by
      show GoogleSql.Core.Segment.closure (u.segment c) = _
      rw [e]
      simp only [GoogleSql.Core.Segment.closure, List.map_append, List.map_cons, List.append_assoc, spanNodes, List.cons_append, List.nil_append]
      rfl
    refine ⟨_, H, B, N, _, e', ?_⟩
    have names : ∀ s : GoogleSql.Core.Segment, (GoogleSql.Core.Segment.closure s).map (·.1) = s.map (·.1) := fun s => by simp [GoogleSql.Core.Segment.closure]
    have own : ((GoogleSql.Core.Stage.kept u).closure n c).map (·.1) = a.map (·.1) ++ [H, B, N] ++ post.map (·.1) := by
      rw [e', List.map_append, List.map_append, names, names]; rfl
    rw [own]
    have far : ∀ x ∈ a.map (·.1) ++ post.map (·.1), holds Adapter.batchStart x = false ∧ holds Adapter.batchEnd x = false := fun x hx => by
      rw [← List.map_append] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ho y hy
    refine ⟨⟨by simp, hB⟩, ⟨by simp, hN⟩, fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | rfl | rfl | rfl) | hx
    · obtain ⟨e1, e2⟩ := far x (by simp only [List.mem_append]; exact .inl hx)
      rw [e1, e2]; exact ⟨nofun, nofun⟩
    · exact ⟨fun k => absurd k (by rw [hH.1]; decide), fun k => absurd k (by rw [hH.2]; decide)⟩
    · exact ⟨fun _ => rfl, fun k => ((holds_apart hB k)).elim⟩
    · exact ⟨fun k => ((holds_apart k hN)).elim, fun _ => rfl⟩
    · obtain ⟨e1, e2⟩ := far x (by simp only [List.mem_append]; exact .inr hx)
      rw [e1, e2]; exact ⟨nofun, nofun⟩
  | _ => cases h

/-- **The time span of a batch in the goals.**

題名: `microbatch` のモデルでは、どの場合の証明目標でも、バッチの始まりは、宣言した大きさの、UTC の区切りで、終わりは、次の区切りか、始まりと同じ時刻である。そのような期間は、どれも起こりうる

dbt がこのように期間を計算することは述べない。

変数:
* `h` — 変換が成功したこと
* `c` — 場合。どのテーブルが実行の前にあり、どれを全件更新するか -/
theorem step_spans (h : step sha i = .done format toFile d) (c : String → GoogleSql.Core.Branch) :
    ∃ rep, i.reading.report = some rep ∧ ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ d.nodes.map (·.name) → raw.batched = true →
      ∃ p, raw.batch = some p ∧ p ∈ GoogleSql.Core.Batch.sizes ∧ (∃ n ∈ d.goal.nodes, n.name = raw.name) ∧ ∀ n ∈ d.goal.nodes, n.name = raw.name →
        ∃ a H B N post, d.goal.stages.closure c = a ++ spanNodes p H B N ++ post ∧ Spanned ((n.stage.closure n.name (c n.name)).map (·.1)) B N ∧
          (∀ (E : RunWorld) st db, (Closure.runNodes E [] (d.goal.stages.closure c) st db).errs = [] → ∃ b e, IsStart p b ∧ (e = b ∨ e = next p b) ∧
            (Closure.runNodes E [] (d.goal.stages.closure c) st db).db B = some [[some (.timestamp b)]] ∧
            (Closure.runNodes E [] (d.goal.stages.closure c) st db).db N = some [[some (.timestamp e)]]) ∧
          (∀ (E : RunWorld) db b e, IsStart p b → (e = b ∨ e = next p b) → ∃ st, (Closure.runNodes E (Closure.views [] a) (spanNodes p H B N) st db).errs = [] ∧
            (Closure.runNodes E (Closure.views [] a) (spanNodes p H B N) st db).db B = some [[some (.timestamp b)]] ∧
            (Closure.runNodes E (Closure.views [] a) (spanNodes p H B N) st db).db N = some [[some (.timestamp e)]]) := by
  obtain ⟨rep, hrep, hs⟩ := step_spansIn h
  refine ⟨rep, hrep, fun raw hr hd hb => ?_⟩
  have hs := hs raw hr hd
  simp only [Adapter.RawNode.spansIn, hb, Bool.not_true, Bool.false_or] at hs
  split at hs
  case h_2 => cases hs
  rename_i p hp
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hs
  obtain ⟨⟨y, hy, e⟩, hs⟩ := hs
  obtain ⟨n0, hn0, rfl⟩ := List.mem_map.1 hy
  refine ⟨p, hp, batch_sizes hp, ⟨n0, hn0, e⟩, fun n hn hname => ?_⟩
  have hsp := (hs _ (List.mem_map_of_mem hn)).resolve_left (absurd hname)
  have fit : d.goal.Fit := by
    obtain ⟨cs, hc, -⟩ := run_contracts (step_done h)
    exact (step_separate h hc).fit (step_checked h)
  have wt := fit.typed.closure c
  obtain ⟨u, v, huv⟩ := List.append_of_mem (List.mem_map_of_mem (f := fun n : CoreNode => (n.name, n.stage)) hn)
  have ec : d.goal.stages.closure c = GoogleSql.Core.Stages.closure u c ++ n.stage.closure n.name (c n.name) ++ GoogleSql.Core.Stages.closure v c := by
    show GoogleSql.Core.Stages.closure (d.goal.nodes.map _) c = _
    rw [huv]; simp [GoogleSql.Core.Stages.closure]
  have nd := wt.names
  rw [ec] at nd
  have nd' := nd
  simp only [List.map_append] at nd
  obtain ⟨a, H, B, N, post, ex, hsd⟩ := spansOf_closure hsp n.name (c n.name) (List.nodup_append.1 (List.nodup_append.1 nd).1).2.1
  rw [ex] at nd'
  have ec' : d.goal.stages.closure c = (GoogleSql.Core.Stages.closure u c ++ a) ++ spanNodes p H B N ++ (post ++ GoogleSql.Core.Stages.closure v c) := by
    rw [ec, ex]; simp only [List.append_assoc]
  refine ⟨_, H, B, N, _, ec', hsd, fun E st db he => ?_, fun E db b e hb he => ?_⟩
  · have wt := wt.names
    rw [ec'] at he wt ⊢
    rw [List.append_assoc] at he wt ⊢
    exact GoogleSql.Core.Batch.runNodes_window (batch_sizes hp) wt he
  · have wt := wt.names
    rw [ec', List.append_assoc, List.map_append] at wt
    have free : ∀ m ∈ [H, B, N], m ∉ (GoogleSql.Core.Stages.closure u c ++ a).map (·.1) := fun m hm ha =>
      (List.nodup_append.1 wt).2.2 m ha m (by
        simp only [spanNodes, List.map_append, List.map_cons, List.map_nil, List.mem_append]; exact .inl hm) rfl
    have hBN : B ≠ N := fun e => by
      have := (List.nodup_append.1 wt).2.1
      subst e
      simp [spanNodes] at this
    obtain ⟨st, h1, k, h2⟩ := GoogleSql.Core.Batch.window_reached (E := E) (N := N) (batch_sizes hp) hb he
      (GoogleSql.Core.Batch.views_none (vs := []) (free H (by simp)) rfl) (GoogleSql.Core.Batch.views_none (vs := []) (free B (by simp)) rfl) db
    refine ⟨st, h1, (congrFun h2 B).trans ?_, (congrFun h2 N).trans ?_⟩
    · simp [GoogleSql.Core.Database.set, hBN]
    · simp [GoogleSql.Core.Database.set]

end Flowtract.Translate
