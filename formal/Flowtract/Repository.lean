import Flowtract.Identity

/-!
# Flowtract.Repository — requirement sets and their comparison (REQ-43, REQ-44; RV-10)

The requirement repository holds, per final table, the **current** requirement set: the
active obligations (`PropSpec`: key, statement, proposition-specific assumptions) and the
table-wide assumptions (`ReqVersion`). Entries are identified by their obligation key
`(id, kind)`.

Flowtract keeps no history. It has no ledger of changes, stores no earlier version and
accumulates no snapshots: earlier requirement sets are kept and retrieved by whatever
system the people use for their files (Git or anything else). What Flowtract does is
**compare two requirement sets it is given** — the one under a baseline revision
identifier and the current one:

* `added`, `changed`, `removed` — the entries whose key is new, whose key exists with a
  different content, and whose key is gone. Together with the unchanged entries they
  account for every entry of both sets (`new_classified`, `old_classified`).
* `deltaEntries` — the entries of the new set that are not, unchanged, in the old one.
  The gate uses it in delta mode (RV-10): these are the obligations that need a proof
  for the new version (`changed_in_delta`, `delta_in_new`).

A removed requirement is **shown**, not forbidden: whether a requirement may be dropped
is decided by the people who review the change.
-/

namespace Flowtract.Repository

open Flowtract

/-- A requirement set of one table. -/
structure ReqVersion where
  entries : List PropSpec
  commonAssumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- Entries of `new` whose key does not occur in `old`. -/
def added (old new : List PropSpec) : List PropSpec :=
  new.filter fun e => old.all (·.key != e.key)

/-- Entries of `new` whose key occurs in `old` with a different content. -/
def changed (old new : List PropSpec) : List PropSpec :=
  new.filter fun e => !old.contains e && old.any (·.key == e.key)

/-- Entries of `old` whose key does not occur in `new`. -/
def removed (old new : List PropSpec) : List PropSpec :=
  old.filter fun e => new.all (·.key != e.key)

/-- Added and changed obligations: the entries of `new` that are not in `old` as they
are. -/
def deltaEntries (old new : List PropSpec) : List PropSpec :=
  new.filter fun e => !old.contains e

/-- RV-10: every obligation that is new or changed in `new` is in the delta set. -/
theorem changed_in_delta (old new : List PropSpec) (e : PropSpec) (he : e ∈ new)
    (hnot : e ∉ old) : e ∈ deltaEntries old new := by
  simp [deltaEntries, he, hnot]

/-- Delta entries are active in the new version (no phantom obligations), and none of
them is an unchanged entry of the old one. -/
theorem delta_in_new (old new : List PropSpec) (e : PropSpec)
    (he : e ∈ deltaEntries old new) : e ∈ new ∧ e ∉ old := by
  simpa [deltaEntries] using he

/-- The delta set is exactly the added and the changed entries. -/
theorem mem_delta_iff (old new : List PropSpec) (e : PropSpec) :
    e ∈ deltaEntries old new ↔ e ∈ added old new ∨ e ∈ changed old new := by
  have hc : ∀ x : PropSpec, (!old.contains x) = true ↔ x ∉ old := by
    intro x
    simp
  simp only [deltaEntries, added, changed, List.mem_filter, hc, List.all_eq_true, bne_iff_ne,
    ne_eq, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨he, hn⟩
    by_cases hk : ∃ o ∈ old, o.key = e.key
    · exact Or.inr ⟨he, hn, hk⟩
    · exact Or.inl ⟨he, fun o ho hke => hk ⟨o, ho, hke⟩⟩
  · rintro (⟨he, hall⟩ | ⟨he, hn, _⟩)
    · exact ⟨he, fun hm => hall e hm rfl⟩
    · exact ⟨he, hn⟩

/-- **Every entry of the new set is accounted for**: unchanged, added or changed. -/
theorem new_classified (old new : List PropSpec) (e : PropSpec) (he : e ∈ new) :
    e ∈ old ∨ e ∈ added old new ∨ e ∈ changed old new := by
  by_cases h : e ∈ old
  · exact Or.inl h
  · exact Or.inr ((mem_delta_iff old new e).1 (changed_in_delta old new e he h))

/-- **Every entry of the old set is accounted for**: its key is still present, or it is
listed as removed. No requirement disappears from the comparison. -/
theorem old_classified (old new : List PropSpec) (e : PropSpec) (he : e ∈ old) :
    (∃ n ∈ new, n.key = e.key) ∨ e ∈ removed old new := by
  by_cases h : ∃ n ∈ new, n.key = e.key
  · exact Or.inl h
  · refine Or.inr ?_
    simp only [removed, List.mem_filter, List.all_eq_true, bne_iff_ne, ne_eq]
    exact ⟨he, fun n hn hk => h ⟨n, hn, hk⟩⟩

/-- An entry is listed as removed exactly if it was in the old set and its key is gone. -/
theorem mem_removed_iff (old new : List PropSpec) (e : PropSpec) :
    e ∈ removed old new ↔ e ∈ old ∧ ∀ n ∈ new, n.key ≠ e.key := by
  simp [removed]

end Flowtract.Repository
