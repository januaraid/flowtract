import Flowtract.SelfDescription

/-!
# Flowtract.SelfDescription.Notes — the notes about the use reach the answer of `describe`

`Cli.usageNotes` says, among other things, that Lean code of the user runs with the rights of the caller,
that Flowtract does not restrict it, and that an isolated environment is the user's matter. These theorems
say that both forms of the answer of `describe` carry every note as it is written there.
-/

namespace Flowtract.SelfDescription

open Flowtract.Translate

/-- A line of a text joined from lines stands in it. -/
theorem line_in_join (s : String) (ls : List String) (h : s ∈ ls) :
    ∃ before after, String.join (ls.map (· ++ "\n")) = before ++ (s ++ "\n") ++ after := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  exact ⟨String.join (a.map (· ++ "\n")), String.join (b.map (· ++ "\n")), by
    simp [String.join_append, String.join_cons, String.append_assoc]⟩

/-- 題名: 操作 describe の JSON の答えは、使うときの注記を、決めてある文のとおりに、すべて持つ

変数:
* `w` — 作業の説明。例: Flowtract の作業の説明 -/
theorem notes_told (w : Assist.WorkDescription) :
    (json Cli.describe w).get? "notes" = some (strs Cli.usageNotes) := rfl

/-- 題名: 操作 describe の文の答えには、使うときの注記のどれもが、決めてある文のとおりに 1 行として書かれている

変数:
* `w` — 作業の説明。例: Flowtract の作業の説明
* `n` — 注記の文。例: 利用者の Lean コードが呼び出し元の権限で動くこと
* `before`、`after` — 答えの、その行の前と後 -/
theorem notes_printed (w : Assist.WorkDescription) (n : String) (h : n ∈ Cli.usageNotes) :
    ∃ before after, text Cli.describe w = before ++ ("  * " ++ n ++ "\n") ++ after := by
  refine line_in_join _ _ ?_
  have hn : "  * " ++ n ∈ Cli.describe.notes.map ("  * " ++ ·) := List.mem_map_of_mem h
  simp only [List.mem_append]
  repeat first | exact .inr hn | apply Or.inl

end Flowtract.SelfDescription
