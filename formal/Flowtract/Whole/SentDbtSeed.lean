import Flowtract.Whole.SentDbtSnapshot

/-!
# Flowtract.Whole.SentDbtSeed — what dbt does for a seed stays on its own table

Flowtract writes no statement for a seed: its table is an external input, and what the file holds is confirmed outside. So there is no text to compare. What the runs of the pipeline need of a seed is that dbt, while it loads it, touches nothing else. This module proves it of the definition, for every seed the reader accepts.
-/

namespace Flowtract.Whole.Dbt

open Adapter (Json)

/-- 意味: dbt のすることの 1 つ `step` が、`this` という名前のテーブルだけに向けたものであること。尋ねるだけの問い合わせは、何も変えない。ジョブは、`this` を変える 3 つの形の文のどれかである。 -/
inductive OnlyOn (s : Settings) : Step → Prop where
  | ask (q : String) : OnlyOn s (.ask q)
  | drop : OnlyOn s (.drop s.this)
  | load : OnlyOn s (.load s.this)
  | describe : OnlyOn s (.describe s.this)
  | options : OnlyOn s (.job [.statement ("alter table " ++ s.this ++ " set" ++ optionsClause s.options)])
  | empty (h : s.seedRows = false) : OnlyOn s (.job [.statement s.seedCreation])
  | rights (ps : List Part) (h : ∀ p ∈ ps, ∃ verb preposition x, p = dcl verb preposition "table" s.this x) : OnlyOn s (.job ps)

theorem grants_only (s : Settings) (w : World) (b : Bool) : ∀ x ∈ (grants s w "table" b).steps, OnlyOn s x := by
  intro x hx
  unfold grants at hx
  split at hx
  · cases hx
  · simp only [only, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · rw [List.mem_singleton.1 hx]; exact .ask _
      · cases hx
    · have one : ∀ (ps : List Part), x ∈ (if ps.isEmpty then [] else [Step.job ps]) → x = .job ps := by
        intro ps h
        split at h
        · cases h
        · exact List.mem_singleton.1 h
      · rw [one _ hx]
        refine .rights _ fun p hp => ?_
        rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp <;> exact ⟨_, _, _, rfl⟩

/-- **A seed touches its own table only.**

題名: フックの無いシードについて dbt のすることは、どれも、そのシードのテーブルだけに向けたものである

変数:
* `s` — 種のファイルの設定
* `w` — 倉庫 -/
theorem seed_only (s : Settings) (w : World) (h1 : s.pre = []) (h2 : s.post = []) : ∀ x ∈ (seed s w).steps, OnlyOn s x := by
  have key : ∀ (a b : Plan), (∀ x ∈ a.steps, OnlyOn s x) → (∀ x ∈ b.steps, OnlyOn s x) → ∀ x ∈ (a ++ b).steps, OnlyOn s x := by
    intro a b ha hb x hx
    rw [Plan.steps_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ha x hx
    · split at hx
      · cases hx
      · exact hb x hx
  have none_ : ∀ x ∈ (only []).steps, OnlyOn s x := fun x hx => by cases hx
  unfold seed
  rw [h1, h2]
  refine key _ _ (key _ _ (key _ _ (key _ _ (key _ _ (key _ _ (key _ _ none_ none_) ?_) ?_) (grants_only s w _)) ?_) none_) none_
  · intro x hx
    split at hx
    · cases hx
    · unfold when_ only at hx
      split at hx
      · rw [List.mem_singleton.1 hx]; exact .drop
      · cases hx
  · intro x hx
    simp only [only, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · split
      · exact .load
      · rename_i hr; exact .empty (by simpa using hr)
    · exact .options
  · intro x hx
    unfold docs when_ only at hx
    split at hx
    · rw [List.mem_singleton.1 hx]; exact .describe
    · cases hx

theorem hooks_feature : ∀ k ∈ ["pre-hook", "post-hook"], ∃ f, Adapter.findField Adapter.Dbt.seedConfigFields k = some f ∧ f.cls = .feature [.arr []] := by
  intro k hk
  have h : (["pre-hook", "post-hook"].all fun k => (Adapter.findField Adapter.Dbt.seedConfigFields k).any fun f => match f.cls with | .feature [.arr []] => true | _ => false) = true := by decide +kernel
  have h := List.all_eq_true.1 h k hk
  cases h1 : Adapter.findField Adapter.Dbt.seedConfigFields k with
  | none => rw [h1] at h; cases h
  | some f =>
    rw [h1] at h
    refine ⟨f, rfl, ?_⟩
    simp only [Option.any_some] at h
    split at h
    · assumption
    · cases h

theorem seed_unhooked {e : Json} (h : Adapter.Dbt.problemsOfSeed e = []) (k : String) (hk : k ∈ ["pre-hook", "post-hook"]) (render : String → String) : hooksOf e k render = [] := by
  unfold Adapter.Dbt.problemsOfSeed at h
  have h := List.map_eq_nil_iff.1 h
  simp only [List.append_eq_nil_iff] at h
  have hc : Adapter.classifyAt Adapter.Dbt.seedConfigFields "" e "config" = [] := by simp only [h]
  unfold hooksOf
  rw [hooks_listed, List.map_eq_nil_iff]
  unfold Adapter.Dbt.hooksOf Adapter.Dbt.configOf
  unfold Adapter.classifyAt at hc
  cases hcfg : e.get? "config" with
  | none => rfl
  | some c =>
    rw [hcfg] at hc
    simp only [Option.getD_some] at hc ⊢
    cases hv : c.get? k with
    | none => rfl
    | some v =>
      have hm := get_mem hv
      unfold Adapter.classifyObject at hc
      split at hc
      · have := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 hc).1 _ hm
        obtain ⟨f, h1, h2⟩ := hooks_feature k hk
        unfold Adapter.classifyKey at this
        rw [h1] at this
        simp only [h2] at this
        split at this
        · rename_i hs
          cases v with
          | arr l =>
            cases l with
            | nil => rfl
            | cons x l => simp [Json.same, Json.sameItems] at hs
          | _ => rfl
        · cases this
      · cases hc

/-- **An accepted seed touches its own table only.** Its load is no statement of the pipeline: what the table holds when the pipeline runs is an external input, with the premises the report shows.

題名: 受け付けたシードについて dbt のすることは、どれも、そのシードのテーブルだけに向けたものである

述べていないこと: 読み込んだ行が、ファイルの行であること。シードは外部の入力で、その内容は外で確認する。

変数:
* `e` — シードの記録
* `s` — dbt の規則で読んだ設定
* `w` — 倉庫 -/
theorem accepted_seed_only {e : Json} {render : String → String} {s : Settings} (h : Settings.ofEntry e render = .ok s) (ha : Adapter.Dbt.problemsOfSeed e = []) (w : World) :
    ∀ x ∈ (seed s w).steps, OnlyOn s x :=
  seed_only s w ((Settings.parts h).pre.trans (seed_unhooked ha _ (by simp) _)) ((Settings.parts h).post.trans (seed_unhooked ha _ (by simp) _))

end Flowtract.Whole.Dbt
