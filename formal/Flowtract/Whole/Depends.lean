import Flowtract.GoogleSql.Tree.ZoneUse

/-!
# Flowtract.Whole.Depends — which statements the settings of the environment have a say in

Three printed premises are about the environment and concern only some statements: the default time zone, the default rounding of a DATETIME that is written as text, and the keys of Cloud KMS under `SAFE.`. Here it is said of the analyzer's answer for a statement when they do **not** concern
it. `Whole/Said.lean` proves that the premise is printed for every other statement.

For the calls of functions the ground is the table made from the pages of the documentation (`GoogleSql.Tree.zoneTable`), not the lists by which Flowtract writes a zone into a call. For casts, the system variable, DATETIME and the keys nothing is asked about how a zone or a prefix is written: a TIMESTAMP, a DATETIME or a function of a key that stands there at all counts. Of the constants only those do not count that are one text with its offset or zone, for which it is proved that the default has no say (`GoogleSql.Tree.zoneNamed_same`). The finer tests of the
reading only choose between two sentences that exclude the same (`GoogleSql.Tree.zonePremise`, `stampPremise`).
-/

namespace Flowtract.Whole

open Proto (Msg)
open GoogleSql.Tree

/-- 意味: 答えの中の呼び出し `c` の結果が、公式文書から作った表（`GoogleSql.Tree.zoneTable`）によれば、既定のタイムゾーンによりうること。表に無い関数は、TIMESTAMP を取るか返すなら、よりうるものとする。 -/
def callZoned (c : Msg) : Bool := (((calledName c).bind fun n => zoneUse? n.1).getD .plain).depends (callShape c)

/-- 意味: 文 `sql` の答え `m` のどこも、既定のタイムゾーンによらないこと。 -/
structure ZoneFree (sql : String) (m : Msg) : Prop where
  calls : ∀ c ∈ callsOf m, callZoned c = false
  written : writesStamp sql m = false
  system : readsZone m = false

/-- Every function for which the rewriting has a rule stands in the table. -/
theorem listed_tabled : listedNames.all (fun n => (zoneUse? n).isSome) = true := by decide +kernel

/-- A call that the rewriting takes for free of the zone is free of it by the documentation. -/
theorem callZoned_of {c : Msg} (h : callDepends c = false) : callZoned c = false := by
  unfold callZoned
  cases hc : calledName c with
  | none => simpa [callDepends, hc, ZoneUse.depends, callShape] using h
  | some x =>
    obtain ⟨n, k⟩ := x
    simp only [Option.bind_some]
    cases hu : zoneUse? n with
    | some u => exact (callDepends_documented hc hu).symm.trans h
    | none =>
      have h1 : n ∉ listedNames := fun h1 => by have := List.all_eq_true.1 listed_tabled n h1; rw [hu] at this; cases this
      simp only [listedNames, List.mem_append, not_or] at h1
      obtain ⟨h1, h2, h3⟩ := h1
      have h4 : zoneForms.lookup n = none := by
        cases hl : zoneForms.lookup n with
        | none => rfl
        | some k => exact absurd (lookup_named (by rw [hl]; rfl)) h2
      have h5 : n ≠ "GoogleSQL:timestamp" := by rintro rfl; exact h2 (by simp [zoneForms])
      simpa [callDepends, hc, h1, zoneFree_unlisted h3, namesZone, h4, keepsStamp, h5, ZoneUse.depends, callShape] using h

/-- 題名: 既定のタイムゾーンの前提が挙がらない文は、公式文書から作った表によっても、既定のタイムゾーンによらない

変数:
* `sql` — 解析した文
* `m` — 解析器の答え -/
theorem zoneFree_of {sql : String} {m : Msg} (h : zonePremise ∉ environmentNotes sql m) (hs : stampPremise ∉ environmentNotes sql m) : ZoneFree sql m :=
  let ⟨a, _, c, _, _⟩ := unnoted h
  ⟨fun x hx => callZoned_of (a x hx), unstamped h hs, c⟩

theorem datetime_of {sql : String} {m : Msg} (h : datetimePremise ∉ environmentNotes sql m) : writesDatetime sql m = false := by
  cases e : writesDatetime sql m with
  | false => rfl
  | true => exact absurd (List.mem_append_left _ (List.mem_append_right _ (by unfold datetimeNotes; rw [ite_eq_left e]; exact List.mem_singleton.2 rfl))) h

theorem keys_of {sql : String} {m : Msg} (h : keyPremise ∉ environmentNotes sql m) : ∀ c ∈ callsOf m, usesKey c = false := by
  intro c hc
  cases e : usesKey c with
  | false => rfl
  | true => exact absurd (List.mem_append_right _ (by unfold keyNotes; rw [ite_eq_left (List.any_eq_true.2 ⟨c, hc, e⟩)]; exact List.mem_singleton.2 rfl)) h

end Flowtract.Whole
