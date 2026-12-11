import Flowtract.Identity

/-!
# Flowtract.Repository — requirement sets and their comparison (REQ-43; RV-10)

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

/-- A requirement set of one table.

意味: 一つのテーブルについての要件の集合。そのテーブルに課される命題の一覧と、テーブル
全体に共通する前提からなる。

例: テーブル `sales_daily` の現在の要件の集合（命題 3 件と、共通の前提「`orders` の
`customer_id` 列は NULL でない」）。 -/
structure ReqVersion where
  /-- 意味: この要件の集合に含まれる命題（要件ごとの検証すべき項目）の一覧。 -/
  entries : List PropSpec
  commonAssumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- Entries of `new` whose key does not occur in `old`.

意味: 二つの要件の集合を比べたときの「追加」。新しい集合の命題のうち、同じキー（要件 ID と
種別）の命題が古い集合にないもの。

例: 古い集合に REQ-1、REQ-2 があり、新しい集合に REQ-1、REQ-2、REQ-3 があるとき、REQ-3 の命題。 -/
def added (old new : List PropSpec) : List PropSpec :=
  new.filter fun e => old.all (·.key != e.key)

/-- Entries of `new` whose key occurs in `old` with a different content.

意味: 二つの要件の集合を比べたときの「変更」。新しい集合の命題のうち、同じキーの命題が古い
集合にあるが、内容が同じものは古い集合にないもの。

例: REQ-2 の命題の内容が、古い集合と新しい集合とで異なるとき、新しい集合の REQ-2 の命題。 -/
def changed (old new : List PropSpec) : List PropSpec :=
  new.filter fun e => !old.contains e && old.any (·.key == e.key)

/-- Entries of `old` whose key does not occur in `new`.

意味: 二つの要件の集合を比べたときの「削除」。古い集合の命題のうち、同じキーの命題が新しい
集合にないもの。

例: 古い集合にあった REQ-4 が新しい集合にないとき、古い集合の REQ-4 の命題。 -/
def removed (old new : List PropSpec) : List PropSpec :=
  old.filter fun e => new.all (·.key != e.key)

/-- Added and changed obligations: the entries of `new` that are not in `old` as they
are.

意味: 差分検証で証明が必要になる命題の一覧。新しい集合の命題のうち、そのままの内容では
古い集合に含まれていないもの（追加されたものと変更されたもの）。

例: REQ-3 が追加され REQ-2 が変更されたとき、新しい集合の REQ-2 と REQ-3 の命題。 -/
def deltaEntries (old new : List PropSpec) : List PropSpec :=
  new.filter fun e => !old.contains e

/-- RV-10: every obligation that is new or changed in `new` is in the delta set.

変数:
* `old` — 比較の基準となる古い要件の集合の命題一覧。例: 基準の版にある REQ-1、REQ-2 の命題
* `new` — 現在の（新しい）要件の集合の命題一覧。例: 現在の版にある REQ-1、REQ-2、REQ-3 の命題
* `e` — 新しい集合にあり、古い集合にはそのままの内容では含まれない命題。例: 追加された REQ-3 の命題 -/
theorem changed_in_delta (old new : List PropSpec) (e : PropSpec) (he : e ∈ new)
    (hnot : e ∉ old) : e ∈ deltaEntries old new := by
  simp [deltaEntries, he, hnot]

/-- Delta entries are active in the new version (no phantom obligations), and none of
them is an unchanged entry of the old one.

変数:
* `old` — 比較の基準となる古い要件の集合の命題一覧。例: 基準の版にある REQ-1、REQ-2 の命題
* `new` — 現在の（新しい）要件の集合の命題一覧。例: 現在の版にある REQ-1、REQ-2、REQ-3 の命題
* `e` — 差分検証の対象に挙がった命題。例: 変更された REQ-2 の命題 -/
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

/-- **新しい集合の命題は、すべて分類される**: 変更なし、追加、変更のいずれかである。

変数:
* `old` — 比較の基準となる古い要件の集合の命題一覧。例: 基準の版にある REQ-1、REQ-2 の命題
* `new` — 現在の（新しい）要件の集合の命題一覧。例: 現在の版にある REQ-1、REQ-2、REQ-3 の命題
* `e` — 新しい集合に含まれる任意の命題。例: 現在の版の REQ-1 の命題 -/
theorem new_classified (old new : List PropSpec) (e : PropSpec) (he : e ∈ new) :
    e ∈ old ∨ e ∈ added old new ∨ e ∈ changed old new := by
  by_cases h : e ∈ old
  · exact Or.inl h
  · exact Or.inr ((mem_delta_iff old new e).1 (changed_in_delta old new e he h))

/-- **古い集合の命題は、比較から消えない**: 同じキーの命題が新しい集合に残っているか、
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

/-- An entry is listed as removed exactly if it was in the old set and its key is gone. -/
theorem mem_removed_iff (old new : List PropSpec) (e : PropSpec) :
    e ∈ removed old new ↔ e ∈ old ∧ ∀ n ∈ new, n.key ≠ e.key := by
  simp [removed]

end Flowtract.Repository
