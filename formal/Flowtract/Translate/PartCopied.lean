import Flowtract.Adapter.PartCopies
import Flowtract.GoogleSql.Tree.Script.SwapParts

/-!
# Flowtract.Translate.PartCopied — the MERGE written for copy jobs, and the jobs

For `copy_partitions` the model has one MERGE where dbt sends a copy job per partition (`Adapter.DbtUpdate.jobs`). `merge_copies` joins the two for a MERGE of
that form: all jobs leave the rows the MERGE leaves, and some of them leave a table in which every partition is wholly old or wholly new.
-/

namespace Flowtract.GoogleSql.Tree

open Core Build
open Flowtract.Adapter (Partly copyAll copyAll_partly copyAll_replaces)

/-- 題名: 分割を置き換える MERGE が残す行は、分割を 1 つずつ複製で置き換え終えた行と同じで、複製の途中では、どの分割も、丸ごと MERGE の前のものか、丸ごと後のものである

述べていないこと: dbt の `copy_partitions` について書いた文が、この形に読めることと、仮定 `hc`・`hn` を満たすこと。製品の経路でそれらが成り立つことは、`copies_run` と `step_copies_read` が述べる。

変数:
* `t` — 書くテーブル
* `s` — 中間テーブルの走査
* `on` — 行を対応させる条件。どの行でも FALSE
* `c` — 削除の条件。例: 行の日が、置き換える日の一覧にあること
* `i` — 加える行の値の式
* `part` — 行のパーティション。例: 日付の列の日
* `ps` — 置き換えるパーティションの一覧
* `hc` — 削除の条件が TRUE になるのが、置き換えるパーティションの行に限ること
* `rows` — MERGE の後の行
* `ts` — テーブルの前の行
* `new` — 加える行
* `qs` — 終えた複製のジョブのパーティション -/
theorem merge_copies {M : Meaning} {x : Ctx} {t : Target} {s : Scan} {on c : Expr} {i : List Expr} {β : Type} [DecidableEq β] {part : List Value → β} {ps : List β}
    (ht : t.Sound) (hf : ∀ r, Is M x .empty r on (some (.bool false)))
    (hc : ∀ l, Scan.Ev M x .empty t.scan (.ok l) → ∀ r ∈ l, ∀ v, Expr.Ev M x .empty (r.with (nullRow s.head)) c (.ok v) → (v = some (.bool true) ↔ part (t.val r) ∈ ps)) {rows : List (List Value)}
    (h : Dml.Ev M x t (.merge s on [⟨.target, c, none⟩, ⟨.source, yes, some i⟩]) (.ok rows)) : ∃ ts ss new,
      Scan.Ev M x .empty t.scan (.ok ts) ∧ Source M x s ss ∧ Each (fun b v => Exprs.Ev M x .empty ((nullRow t.scan.head).with b) i (.ok v)) ss new ∧
      (ps.Nodup → (∀ r ∈ new, part r ∈ ps) → (copyAll part new (ts.map t.val) ps).Perm rows) ∧
      ∀ qs : List β, (∀ q ∈ qs, q ∈ ps) → Partly part (ts.map t.val) rows (copyAll part new (ts.map t.val) qs) := by
  obtain ⟨ts, vs, ss, new, h1, h2, h3, h4, h5⟩ := merge_replaces ht hf h
  have hc := hc ts h1
  have key : ∀ {ts : List Asn} {vs : List Value}, (∀ r ∈ ts, ∀ v, Expr.Ev M x .empty (r.with (nullRow s.head)) c (.ok v) → (v = some (.bool true) ↔ part (t.val r) ∈ ps)) → Each (fun r v => Expr.Ev M x .empty (r.with (nullRow s.head)) c (.ok v)) ts vs →
      (((ts.zip vs).filter (·.2 ≠ some (.bool true))).map fun q => t.val q.1) = (ts.map t.val).filter fun r => part r ∉ ps := by
    intro ts
    induction ts with
    | nil => intro vs _ _; rfl
    | cons r ts ih =>
      intro vs hc h
      cases vs with
      | nil => cases h
      | cons v vs =>
        have h6 := hc r (.head _) v h.1
        have h7 := ih (fun r hr => hc r (.tail _ hr)) h.2
        by_cases hv : v = some (.bool true)
        · have h8 := h6.1 hv
          simpa [List.filter_cons, hv, h8] using h7
        · have h8 : part (t.val r) ∉ ps := fun h => hv (h6.2 h)
          simpa [List.filter_cons, hv, h8] using h7
  rw [key hc h2] at h5
  exact ⟨ts, ss, new, h1, h3, h4, fun hd hn => (copyAll_replaces part new ps hd hn _).trans h5.symm, fun qs hq => copyAll_partly hq h5⟩

end Flowtract.GoogleSql.Tree
