import Flowtract.Identity

/-!
# Flowtract.RequirementDiff — comparison of two sets of propositions

Flowtract keeps no history and no requirement repository: it has no ledger of changes,
stores no earlier version and accumulates no snapshots. Earlier specifications are kept
and retrieved by whatever system the people use for their files (Git or anything else).
What Flowtract does is **compare two sets of propositions it is given** — the ones of a
specification the user names as the basis of the comparison and the current ones.
Entries are identified by their obligation key `(id, kind)`.

* `added`, `changed`, `removed` — the entries whose key is new, whose key exists with a
  different content, and whose key is gone. Together with the unchanged entries they
  account for every entry of both sets (`new_classified`, `old_classified`).

The comparison is used by the requirement catalog only. It selects nothing for
verification: a requirement verification always verifies every proposition of the
current specification.

A removed requirement is **shown**, not forbidden: whether a requirement may be dropped
is decided by the people who review the change.
-/

namespace Flowtract.RequirementDiff

open Flowtract

/-- Entries of `new` whose key does not occur in `old`.

意味: 二つの命題の集合を比べたときの「追加」。新しい集合の命題のうち、同じキー（要件 ID と
種別）の命題が古い集合にないもの。

例: 古い集合に REQ-1、REQ-2 があり、新しい集合に REQ-1、REQ-2、REQ-3 があるとき、REQ-3 の命題。 -/
def added (old new : List PropSpec) : List PropSpec :=
  new.filter fun e => old.all (·.key != e.key)

/-- Entries of `new` whose key occurs in `old` with a different content.

意味: 二つの命題の集合を比べたときの「変更」。新しい集合の命題のうち、同じキーの命題が古い
集合にあるが、内容が同じものは古い集合にないもの。

例: REQ-2 の命題の内容が、古い集合と新しい集合とで異なるとき、新しい集合の REQ-2 の命題。 -/
def changed (old new : List PropSpec) : List PropSpec :=
  new.filter fun e => !old.contains e && old.any (·.key == e.key)

/-- Entries of `old` whose key does not occur in `new`.

意味: 二つの命題の集合を比べたときの「削除」。古い集合の命題のうち、同じキーの命題が新しい
集合にないもの。

例: 古い集合にあった REQ-4 が新しい集合にないとき、古い集合の REQ-4 の命題。 -/
def removed (old new : List PropSpec) : List PropSpec :=
  old.filter fun e => new.all (·.key != e.key)

/-- 題名: 新しい集合の命題は、どれも、変更なし・追加・変更のいずれかに分類される

**新しい集合の命題は、すべて分類される**: 変更なし、追加、変更のいずれかである。

変数:
* `old` — 比較の基準となる古い要件の集合の命題一覧。例: 基準の版にある REQ-1、REQ-2 の命題
* `new` — 現在の（新しい）要件の集合の命題一覧。例: 現在の版にある REQ-1、REQ-2、REQ-3 の命題
* `e` — 新しい集合に含まれる任意の命題。例: 現在の版の REQ-1 の命題 -/
theorem new_classified (old new : List PropSpec) (e : PropSpec) (he : e ∈ new) :
    e ∈ old ∨ e ∈ added old new ∨ e ∈ changed old new := by
  by_cases h : e ∈ old
  · exact Or.inl h
  · refine Or.inr ?_
    simp only [added, changed, List.mem_filter, List.all_eq_true, bne_iff_ne, ne_eq,
      Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.any_eq_true, beq_iff_eq]
    by_cases hk : ∃ o ∈ old, o.key = e.key
    · exact Or.inr ⟨he, h, hk⟩
    · exact Or.inl ⟨he, fun o ho hke => hk ⟨o, ho, hke⟩⟩

/-- 題名: 古い集合の命題は、同じキーの命題が新しい集合に残っているか、削除として挙がる

**古い集合の命題は、比較から消えない**: 同じキーの命題が新しい集合に残っているか、
削除として挙がる。

変数:
* `old` — 比較の基準となる古い要件の集合の命題一覧。例: 基準の版にある REQ-1、REQ-2、REQ-4 の命題
* `new` — 現在の（新しい）要件の集合の命題一覧。例: 現在の版にある REQ-1、REQ-2 の命題
* `e` — 古い集合に含まれる任意の命題。例: 基準の版の REQ-4 の命題
* `n` — 新しい集合に残っている、`e` と同じキーの命題。例: 現在の版の REQ-2 の命題（`e` が基準の版の REQ-2 のとき） -/
theorem old_classified (old new : List PropSpec) (e : PropSpec) (he : e ∈ old) :
    (∃ n ∈ new, n.key = e.key) ∨ e ∈ removed old new := by
  by_cases h : ∃ n ∈ new, n.key = e.key
  · exact Or.inl h
  · refine Or.inr ?_
    simp only [removed, List.mem_filter, List.all_eq_true, bne_iff_ne, ne_eq]
    exact ⟨he, fun n hn hk => h ⟨n, hn, hk⟩⟩

/-- 題名: 命題が削除として挙がるのは、古い集合にあり、新しい集合に同じキーの命題が無いとき、かつそのときに限る

An entry is listed as removed exactly if it was in the old set and its key is gone. -/
theorem mem_removed_iff (old new : List PropSpec) (e : PropSpec) :
    e ∈ removed old new ↔ e ∈ old ∧ ∀ n ∈ new, n.key ≠ e.key := by
  simp [removed]

end Flowtract.RequirementDiff
