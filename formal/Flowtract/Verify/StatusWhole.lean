import Flowtract.Verify.Status
import Flowtract.GoogleSql.Core.Groups
import Std.Data.String.ToNat

/-!
# Flowtract.Verify.StatusWhole — nothing of the requirement system and of the record is missing in the states

`statesOf_recorded`, `recordedRequirement_records` and `changeOf_moved` say that nothing is added. The theorems here say the other
direction: nothing is missing, and which change is shown in which case.
-/

namespace Flowtract.Verify.Status

private theorem mapM_map {α β γ : Type} (f : α → Option β) (g : β → γ) (k : α → γ) (hk : ∀ a b, f a = some b → g b = k a) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ys.map g = l.map k
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hs : xs.mapM f with
      | none => simp [hx, hs] at h
      | some zs =>
        simp only [hx, hs, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        rw [List.map_cons, List.map_cons, hk x y hx, mapM_map f g k hk xs zs hs]

/-- 題名: 要件体系に証明状況を与えるなら、正常実行の要件を含むどの要件も、書かれた順にあり、そのどの命題にも結果がある

変数:
* `kind` — 保存した実行の終わり方
* `rec` — 保存した結果の記録
* `ref` — 名前から識別を求める対応
* `s` — 現在の要件体系
* `rs` — 求めた要件の状況
* `n` — 正常実行の結果 -/
theorem statesOf_whole (kind : RunKind) (rec : RecordedSystem) (ref : Lean.Name → String × String)
    (s : Spec.System) (rs : List RequirementState) (n : Option Verdict) (h : statesOf kind rec ref s = .states rs n) :
    rs.map (fun x => (x.id, x.conditions.map fun c => c.propositions.map (·.1))) =
      s.verifiedRequirements.map fun r => (r.id, r.conditions.map (·.propositions)) := by
  unfold statesOf at h
  split at h
  · cases h
  · split at h
    · rename_i rs' hm
      cases h
      refine mapM_map _ _ _ (fun r x hx => ?_) _ _ hm
      rw [requirementState_conditions rec ref s r x hx]
      congr 1
      unfold requirementState at hx
      split at hx
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl
      · cases hx
    · cases h

private theorem subset_back {α : Type} [DecidableEq α] : ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → ys.length ≤ xs.length → ∀ y ∈ ys, y ∈ xs
  | [], ys, _, _, hl, y, hy => by
    have : ys = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    rw [this] at hy; cases hy
  | x :: xs, ys, hn, hs, hl, y, hy => by
    have hx : x ∈ ys := hs x (List.mem_cons_self ..)
    have hn' := List.nodup_cons.1 hn
    by_cases e : y = x
    · exact e ▸ List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (subset_back xs (ys.erase x) hn'.2 (fun z hz => ?_) ?_ y ((List.mem_erase_of_ne e).2 hy))
      · exact (List.mem_erase_of_ne fun h : z = x => hn'.1 (by rw [← h]; exact hz)).2 (hs z (List.mem_cons_of_mem _ hz))
      · rw [List.length_erase_of_mem hx]; simp only [List.length_cons] at hl; omega

private theorem label_injective (id : String) {a b : Nat} (h : Spec.conditionLabel id a = Spec.conditionLabel id b) : a = b := by
  unfold Spec.conditionLabel at h
  have h1 : toString (a + 1) = toString (b + 1) := by
    have := congrArg String.toList h
    simp only [String.toList_append, List.append_cancel_left_eq] at this
    exact String.toList_inj.1 this
  have := Nat.repr_injective (m := a + 1) (n := b + 1) h1
  omega

/-- 題名: 要件の過去の記録には、保存した結果がその要件について記録した命題が、どれも、記録された条件のもとにある

変数:
* `rec` — 保存した結果の記録
* `id` — 要件の識別子
* `x` — その要件の過去の記録
* `p` — その要件の命題について記録された結果
* `c` — 記録の条件 -/
theorem recordedRequirement_whole (rec : RecordedSystem) (id : String) (x : RecordedRequirement)
    (h : recordedRequirement rec id = some x) (p : Recorded) (hp : p ∈ rec.propositions) (hi : p.requirement = id) :
    ∃ c ∈ x.conditions, c.label = p.condition ∧ p ∈ c.propositions := by
  have hps : p ∈ (recordsOf rec id).1 := List.mem_filter.2 ⟨hp, by simp [hi]⟩
  simp only [recordedRequirement] at h
  split at h
  · cases h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.not_eq_false, List.contains_iff_mem] at hc
    have hlab : p.condition ∈ (((recordsOf rec id).1.map (·.condition) ++ (recordsOf rec id).2.map (·.2.1)).eraseDups) :=
      List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_map_of_mem hps))
    have hmem := subset_back _ _ (by
      refine List.nodup_iff_pairwise_ne.2 (List.pairwise_map.2 (List.Pairwise.imp (fun hne e => hne (label_injective id e)) (List.nodup_iff_pairwise_ne.1 List.nodup_range)))) hc.2 (by simp) _ hlab
    refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hmem), rfl, List.mem_filter.2 ⟨hps, by simp⟩⟩

/-- 題名: 保存した記録と現在の条件の違いは、場合ごとに、決まった種類で示す。要件が違えば移った、位置だけが違えば位置が変わった、文だけが違えば文が変わった、今の文が別の条件の文として記録されていれば移った、と示す

変数:
* `others` — 保存したときの、同じ要件の別の条件の文
* `x` — 保存した結果の記録
* `t` — 現在の命題と、それが属する条件 -/
theorem changeOf_cases (others : List String) (x : Recorded) (t : Verify.PropositionText) :
    (x.requirement ≠ t.requirement → changeOf others x t = some .moved) ∧
    (x.requirement = t.requirement → t.condition ≠ Spec.notReadText → x.words ≠ some Spec.notReadText →
      (x.condition = t.label → x.words = some t.condition → changeOf others x t = none) ∧
      (x.condition ≠ t.label → x.words = some t.condition → changeOf others x t = some .position) ∧
      (x.condition ≠ t.label → x.words ≠ some t.condition → changeOf others x t = some .moved) ∧
      (x.condition = t.label → x.words ≠ some t.condition → t.condition ∈ others → changeOf others x t = some .moved) ∧
      (x.condition = t.label → x.words ≠ some t.condition → t.condition ∉ others → changeOf others x t = some .words)) := by
  unfold changeOf
  refine ⟨fun h => by simp [h], fun h1 h2 h3 => ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> intros <;> simp_all

end Flowtract.Verify.Status

namespace Flowtract.Verify.ModelConditions

/-- 題名: 実行環境について確認することの一覧には、同じ事実についての項目が 2 つは無い

変数:
* `es` — 報告が挙げる前提の一覧 -/
theorem itemsOf_once (es : List Entry) : ((itemsOf es).map (·.topic)).Nodup := by
  have e : (itemsOf es).map (·.topic) = (es.map topicOf).eraseDups := by
    simp only [itemsOf, grouped, List.map_map, Function.comp_def, List.map_id']
  rw [e]
  exact GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _)

end Flowtract.Verify.ModelConditions

namespace Flowtract.Verify.Status

/-- 題名: 検証の状況の記録に書く、実行環境について確認することは、その保存した結果から作ったものである

`Viewer.environment_there` が仮定に置くことである。

変数は `targetJson` と同じ。 -/
theorem targetJson_conditions (file : String) (t : TargetStates) (saved current : Saved.Identities)
    (uses : Spec.Proposition → Adapter.Json) (changes : List Change) (content : Adapter.Json) :
    (targetJson file t saved current uses changes content).get? "modelConditions" = some (ModelConditions.json content) := rfl

end Flowtract.Verify.Status
