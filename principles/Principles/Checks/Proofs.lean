import Principles.Checks.Model

/-! # Principles.Checks.Proofs — what the selection and the acceptance of checks guarantee

For every table, change and set of records. The words "affected" and "subject" mean what the table
says about dependencies; that the table is right is not shown by these theorems. -/

namespace Principles.Checks

theorem uses_mem {t : Table} {p : Part} (h : p ∈ t.parts) {u : String} (hu : u ∈ p.uses) :
    u ∈ t.uses p.id := by
  simp only [Table.uses, List.mem_flatMap, List.mem_filter, beq_iff_eq]
  exact ⟨p, ⟨h, rfl⟩, hu⟩

/-- 題名: 変わったパスが、検査の結果に影響する部分に属するなら、その検査が選ばれる -/
theorem affected_is_selected (t : Table) (s : Stage) (changed : List String) (c : Check)
    (hc : c ∈ t.checks) (hs : s ∈ c.stages) (path p : String) (h : path ∈ changed)
    (hp : p ∈ t.partsOf path) (hr : p ∈ t.subject c) : c ∈ t.required s changed := by
  have ha : t.affected changed c = true := by
    simp only [Table.affected, List.any_eq_true, Bool.or_eq_true]
    exact ⟨path, h, .inr ⟨p, hp, by simpa using hr⟩⟩
  simp [Table.required, hc, hs, ha]

/-- 題名: どの部分に属するか分からないパスが変わったときは、その段階のすべての検査が選ばれる -/
theorem unknown_selects_all (t : Table) (s : Stage) (changed : List String) (c : Check)
    (hc : c ∈ t.checks) (hs : s ∈ c.stages) (path : String) (h : path ∈ changed)
    (hp : t.partsOf path = []) : c ∈ t.required s changed := by
  have ha : t.affected changed c = true := by
    simp only [Table.affected, List.any_eq_true, Bool.or_eq_true]
    exact ⟨path, h, .inl (by simp [hp])⟩
  simp [Table.required, hc, hs, ha]

/-- 題名: 公開の前のほかに求める検査は、変わったもののために契約が破れうるものだけである -/
theorem asked_only_when_affected (t : Table) (s : Stage) (hs : s ≠ .release) (changed : List String)
    (c : Check) (h : c ∈ t.required s changed) : t.affected changed c = true := by
  simp only [Table.required, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.2.2.resolve_left hs

/-- 題名: 何も変わらなければ、公開の前のほかには、どの検査も求めない -/
theorem no_change_asks_nothing (t : Table) (s : Stage) (hs : s ≠ .release) : t.required s [] = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro c h
  simpa [Table.affected] using asked_only_when_affected t s hs [] c h

/-- 題名: 公開の前では、変更の範囲によらず、その段階のすべての検査が求められる -/
theorem release_needs_all (t : Table) (changed : List String) (c : Check) (hc : c ∈ t.checks)
    (hs : .release ∈ c.stages) : c ∈ t.required .release changed := by
  simp [Table.required, hc, hs]

/-- 題名: 変更が増えても、選ばれた検査は外れない -/
theorem more_changes_keep_checks (t : Table) (s : Stage) (a b : List String) (h : a ⊆ b) :
    t.required s a ⊆ t.required s b := by
  intro c hc
  simp only [Table.required, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
  refine ⟨hc.1, hc.2.1, hc.2.2.imp id ?_⟩
  simp only [Table.affected, List.any_eq_true]
  rintro ⟨p, hp, hx⟩
  exact ⟨p, h hp, hx⟩

/-- 題名: 合格と数える記録は、その検査の、その対象についての、最後まで終わった、空でない実行である -/
theorem accepted_record (r : Record) (c : Check) (system subject : String)
    (h : r.passes c system subject = true) :
    r.check = c.id ∧ r.system = system ∧ r.subject = subject ∧ r.exit = 0 ∧ r.complete = true
      ∧ 0 < r.items := by
  simp only [Record.passes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- 題名: 別の対象についての記録は、合格と数えない -/
theorem other_subject_is_refused (r : Record) (c : Check) (system subject : String)
    (h : r.subject ≠ subject) : r.passes c system subject = false := by
  cases hp : r.passes c system subject with
  | false => rfl
  | true => exact absurd (accepted_record r c system subject hp).2.2.1 h

/-- 題名: 段階が終わったと判定されるなら、求めた検査のどれにも、いまの対象についての合格の記録がある -/
theorem over_means_passed (t : Table) (s : Stage) (changed : List String)
    (subject : Check → String) (records : List Record)
    (h : t.over s changed subject records = true) (c : Check) (hc : c ∈ t.required s changed)
    (n : Need) (hn : n ∈ c.needs s) :
    ∃ sys ∈ n.systems, ∃ r ∈ records, r.passes n.check sys (subject n.check) = true := by
  have hmem : n ∈ (t.required s changed).flatMap (Check.needs s) := List.mem_flatMap.2 ⟨c, hc, hn⟩
  have hmet : n.met subject records = true := by
    cases hm : n.met subject records with
    | true => rfl
    | false =>
      have : n ∈ t.outstanding s changed subject records := by
        simp [Table.outstanding, List.mem_filter, hm]
        exact ⟨c, hc, hn⟩
      simp only [Table.over, List.isEmpty_iff] at h
      rw [h] at this
      exact absurd this List.not_mem_nil
  simp only [Need.met, Bool.and_eq_true, List.any_eq_true, Option.any_eq_true] at hmet
  obtain ⟨⟨sys, hsys, r, hr, hx⟩, _⟩ := hmet
  exact ⟨sys, hsys, r, (List.mem_filter.1 (List.mem_of_getLast? hr)).1, hx⟩

/-- 題名: OS に依存する契約は、工程の完了と公開の前では、対応する OS のすべてに合格の記録がなければ、段階を終えられない -/
theorem every_system_is_needed (t : Table) (s : Stage) (changed : List String)
    (subject : Check → String) (records : List Record)
    (h : t.over s changed subject records = true) (c : Check) (hc : c ∈ t.required s changed)
    (he : c.systems = .each) (hs' : s ≠ .work) (sys : String) (hs : sys ∈ supported) :
    ∃ r ∈ records, r.passes c sys (subject c) = true := by
  obtain ⟨x, hx, r, hr, hp⟩ := over_means_passed t s changed subject records h c hc ⟨c, [sys]⟩
    (by cases s <;> simp_all [Check.needs])
  simp only [List.mem_singleton] at hx
  exact ⟨r, hr, hx ▸ hp⟩

/-- 題名: 同じ対象で後から失敗した検査は、前の合格や、ほかの OS での合格があっても、終わったことにならない -/
theorem later_failure_counts (n : Need) (sys : String) (subject : Check → String)
    (records : List Record) (r : Record) (hs : sys ∈ n.systems) (hf : r.exit ≠ 0)
    (h1 : r.check = n.check.id) (h2 : r.system = sys) (h3 : r.subject = subject n.check) :
    n.met subject (records ++ [r]) = false := by
  have : r.passes n.check sys (subject n.check) = false := by
    cases hp : r.passes n.check sys (subject n.check) with
    | false => rfl
    | true => exact absurd (accepted_record _ _ _ _ hp).2.2.2.1 hf
  have hl : n.last subject (records ++ [r]) sys = some r := by
    simp [Need.last, List.filter_append, h1, h2, h3]
  simp only [Need.met, Bool.and_eq_false_iff, List.all_eq_false]
  exact .inr ⟨sys, hs, by simp [hl, this]⟩

end Principles.Checks
