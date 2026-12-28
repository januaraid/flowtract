import Flowtract.Provision

/-!
# Flowtract.Provision.Checked — a run of `setup` whose archive is the wrong one

`Provision.run` says what steps that succeed leave behind. The one step that can end a run because of what was
fetched or handed over is `checkArchive`; `runChecked` ends there when the SHA-256 is another one.
-/

namespace Flowtract.Provision

/-- The steps one after the other; `fits`: the SHA-256 of the archive is the expected one. Where it is not, the
run ends at the step that compares it.

意味: 手順の並びを順に行ったあとの、計算機の状態。書庫の SHA-256 が決められた値でなければ（`fits` が偽）、それを
確かめる手順で止まり、後の手順は行わない。 -/
def runChecked (handed fits : Bool) (m : Machine) : List Step → Machine
  | [] => m
  | s :: rest => if s = .checkArchive ∧ fits = false then m else runChecked handed fits (Step.run handed m s) rest

/-- With the expected archive this is the run in which every step succeeds. -/
theorem runChecked_fits (handed : Bool) (steps : List Step) (m : Machine) :
    runChecked handed true m steps = run handed m steps := by
  induction steps generalizing m with
  | nil => rfl
  | cons s t ih => simpa [runChecked, run] using ih _

/-- 題名: 書庫の SHA-256 が決められた値と違えば、setup はどこで止まっても、書庫を展開せず、Flowtract 自身の置き場所も変えない

**A wrong archive is never unpacked**, for every beginning of the steps: an unpacked working directory
afterwards was there before `setup` began, and Flowtract's own place is as it was.

変数:
* `m` — setup を始める前の計算機
* `handed` — 書庫を渡されたか
* `n` — 行った手順の数 -/
theorem wrong_archive_not_unpacked (m : Machine) (handed : Bool) (n : Nat) :
    let after := runChecked handed false m ((plan (m.facts handed)).take n)
    (after.staging = .unpacked → m.staging = .unpacked) ∧ after.ownTool = m.ownTool ∧ after.ownMade = m.ownMade := by
  rcases steps_cases (m.facts handed) with h | ⟨h, _⟩ | ⟨_, _, _, _, h⟩
  · rw [h, List.take_nil]; exact ⟨id, rfl, rfl⟩
  · rw [h]
    rcases n with _ | n
    · exact ⟨id, rfl, rfl⟩
    · simp [runChecked, Step.run]
  · rw [h]
    generalize (m.facts handed).ownHolds = own
    have hh : (m.facts handed).handed = handed := rfl
    rw [hh]
    rcases n with _ | _ | _ | n <;> cases handed <;> cases own <;>
      simp [Route.steps, runChecked, Step.run]

end Flowtract.Provision
