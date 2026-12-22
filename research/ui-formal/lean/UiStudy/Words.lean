import UiStudy.Props
import UiStudy.Wire

/-!
# The words of a state

From a state of the data to the word on the page. The words stand in the statements as they are read, not by the name of
the definition that gives them, so that a definition that says "proved" for another state does not pass. The statements
end at the tokens the shell receives (`readOne_toks`); that the browser draws them is checked, not proved.
-/

namespace UiStudy.Wire

open Flowtract Flowtract.Verify
open Flowtract.Verify.Status
open Html

mutual
/-- **The words that reach the shell are those of the facts of the view**, in order, none lost and none added. -/
theorem groups_shown : ∀ v : V, (shown v).groups = v.facts.map words
  | .text s => by simp [shown, Shown.groups]
  | .fact f => by simp [shown, Shown.groups]
  | .box b w ks => by simp [shown, Shown.groups, groups_shownL ks]
  | .control c l on ks => by simp [shown, Shown.groups, groups_shownL ks]
theorem groups_shownL : ∀ ks : List V, Shown.groupsL (shownL ks) = (factsL ks).map words
  | [] => by simp [shownL, Shown.groupsL]
  | k :: ks => by simp [shownL, Shown.groupsL, groups_shown k, groups_shownL ks]
end

/-- The word and the tone of every mark. -/
theorem mark_said (m : Mark) : markWord m = match m with
    | .proved => ("good", "✓ 証明済み") | .notProved => ("bad", "？ 未証明") | .counterexample => ("bad", "✗ 反例あり")
    | .unformalized => ("un", "− 未形式化") | .formalized => ("un", "● 形式化済み") := by
  cases m <;> rfl

/-- **The result of every proposition of an open condition is said by its own word**: for a saved result about the present
object, "proved", "not proved" and "counterexample" as they were recorded. -/
theorem result_said (a : App) (r : Nat) (q : ReqData) (hp : a.page = .req r) (hq : a.data.reqs[r]? = some q)
    (hcorr : q.corr = some .corresponds) (i : Nat) (c : CondData) (hc : q.conds[i]? = some c)
    (ho : NodeKey.cond r i ∈ a.opened) (j : Nat) (p : PropData) (hj : c.props[j]? = some p) :
    [("kind", s!"命題 {j + 1}"), ("", p.title)] ++ (match p.verdict with
      | some .proved => [("good", "✓ 証明済み")] | some .notProved => [("bad", "？ 未証明")]
      | some .counterexample => [("bad", "✗ 反例あり")] | none => []) ∈ (shown (view a)).groups := by
  rw [groups_shown]
  refine List.mem_map.2 ⟨_, (every_proposition_shown a r q hp hq i c hc ho j p hj).1, ?_⟩
  cases h : p.verdict with
  | none => simp [words, propVerdict, hcorr, h]
  | some v => cases v <;> simp [words, propVerdict, hcorr, h, verdictMark, markWord]

/-- **Beside a condition stands the word of its mark**, and the record of an old result only with the words that say so. -/
theorem cond_said (r i : Nat) (t : String) (m : Mark) (rec : Option Mark) :
    words (.cond r i t m rec) = [("kind", s!"条件 {i + 1}"), ("", t), markWord m] ++
      (rec.map fun x => ("old", "保存時の記録: " ++ (markWord x).2)).toList := by
  cases rec <;> simp [words]

/-- How many conditions have a mark. -/
def countOf (b : GoalBreakdown) : Mark → Nat
  | .proved => b.proved | .notProved => b.notProved | .counterexample => b.counterexample
  | .unformalized => b.unformalized | .formalized => b.formalized

/-- **A count stands with the word of what it counts**: for every mark that occurs, its word and its number, and nothing
else. -/
theorem counts_said (b : GoalBreakdown) (x : String × String) :
    x ∈ countWords b ↔ ∃ m, countOf b m ≠ 0 ∧ x = ((markWord m).1, (markWord m).2 ++ " " ++ toString (countOf b m)) := by
  simp only [countWords, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · rintro ⟨y, ⟨h | h | h | h | h, h0⟩, rfl⟩ <;> subst h
    · exact ⟨.proved, h0, rfl⟩
    · exact ⟨.notProved, h0, rfl⟩
    · exact ⟨.counterexample, h0, rfl⟩
    · exact ⟨.unformalized, h0, rfl⟩
    · exact ⟨.formalized, h0, rfl⟩
  · rintro ⟨m, h0, rfl⟩
    refine ⟨(m, countOf b m), ⟨?_, h0⟩, rfl⟩
    cases m <;> simp [countOf]

/-- The counts stand beside a goal and a requirement. -/
theorem counts_shown (id k t : String) (r : Nat) (b : GoalBreakdown) :
    words (.goal id k t b) = [("kind", kindWord k), ("", t)] ++ countWords b ∧
    words (.req r id t b) = [("kind", id), ("", t)] ++ countWords b := ⟨rfl, rfl⟩

/-- **A result that is not about the present object is said to be so on the page**, and a missing confirmation is told
apart from a disagreement. -/
theorem old_result_said (a : App) (r : Nat) (q : ReqData) (hp : a.page = .req r) (hq : a.data.reqs[r]? = some q) :
    (q.corr = some .needsReverification →
      [("warn", "再検証が必要です。保存した検証結果は、現在の検証対象と一致しません。")] ∈ (shown (view a)).groups) ∧
    (q.corr = some .cannotBeConfirmed →
      [("warn", "検証結果の有効性を確認できません。比較に必要な情報が足りません。")] ∈ (shown (view a)).groups) := by
  rw [groups_shown]
  exact ⟨fun h => List.mem_map.2 ⟨_, stale_said a r q _ hp hq h (by decide), rfl⟩,
    fun h => List.mem_map.2 ⟨_, stale_said a r q _ hp hq h (by decide), rfl⟩⟩

end UiStudy.Wire
