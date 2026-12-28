import Flowtract.GoogleSql.Ground
import Flowtract.Studied

/-!
# Flowtract.Adapter.Copies — replacing partitions one after the other

With `copy_partitions` dbt replaces every partition of the temporary table by a copy job of its own. The statements the formal model
uses for it replace them all at once (`DbtUpdate.jobs`). Here it is shown that both leave the same rows, as a statement about lists of rows and
the partition of a row. That a copy job replaces the partition it names, in one atomic update when it ends, is documented; that it leaves the others unchanged is not, and is trusted.
-/

namespace Flowtract.Adapter

section
variable {α β : Type} [DecidableEq β]

/-- 意味: 複製のジョブ 1 つがすることと、その根拠。テーブル `old` のパーティション `p` を、中間テーブル `new` の同じパーティションで置き換える。ほかのパーティションが変わらないことは、公式の文書に書かれておらず、信頼する。 -/
def copyJob (part : α → β) (new : List α) : Grounded (List α → β → List α) where
  rule old p := old.filter (fun r => part r ≠ p) ++ new.filter (fun r => part r = p)
  grounds := [.states "managing-partitioned-tables#copying_partitions (a copy with a partition decorator overwrites a partition; of the other partitions the page says nothing)",
    .states "reference/rest/v2/Job#JobConfigurationTableCopy (writeDisposition: WRITE_TRUNCATE overwrites the table data; creation, truncation and append actions occur as one atomic update upon job completion)",
    .source "adapters/bigquery/connections.py (copy_bq_table)" Studied.Product.dbtBigquery.text,
    .source "macros/materializations/incremental_strategy/insert_overwrite.sql (bq_copy_partitions)" Studied.Product.dbtBigquery.text]

/-- 意味: テーブル `old` のパーティション `p` を、中間テーブル `new` の同じパーティションで置き換えたもの。`part` は、行のパーティション。 -/
def copyOne (part : α → β) (new : List α) (old : List α) (p : β) : List α := (copyJob part new).rule old p

/-- 意味: パーティション `ps` を、順に 1 つずつ置き換えたもの。 -/
def copyAll (part : α → β) (new : List α) (old : List α) (ps : List β) : List α := ps.foldl (copyOne part new) old

private theorem split_perm (l : List α) (part : α → β) (p : β) (ps : List β) (h : p ∉ ps) :
    (l.filter (fun r => part r = p) ++ l.filter (fun r => part r ∈ ps)).Perm (l.filter fun r => part r ∈ p :: ps) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    by_cases ha : part a = p
    · have : part a ∉ ps := ha ▸ h
      simpa [List.filter_cons, ha, h] using ih
    · by_cases hb : part a ∈ ps
      · simpa [List.filter_cons, ha, hb] using List.perm_middle.trans (ih.cons a)
      · simpa [List.filter_cons, ha, hb] using ih

/-- 題名: パーティションを 1 つずつ複製で置き換えても、まとめて置き換えても、残る行は同じである

変数:
* `part` — 行のパーティション。例: 日付の列の日
* `new` — 中間テーブルの行
* `ps` — 置き換えるパーティションの、重複の無い一覧
* `hn` — 中間テーブルのどの行のパーティションも、一覧にあること
* `old` — 既存のテーブルの行 -/
theorem copyAll_replaces (part : α → β) (new : List α) (ps : List β) (nodup : ps.Nodup) (hn : ∀ r ∈ new, part r ∈ ps) (old : List α) :
    (copyAll part new old ps).Perm (old.filter (fun r => part r ∉ ps) ++ new) := by
  have key : ∀ (ps : List β), ps.Nodup → ∀ old : List α,
      (copyAll part new old ps).Perm (old.filter (fun r => part r ∉ ps) ++ new.filter fun r => part r ∈ ps) := by
    intro ps
    induction ps with
    | nil =>
      intro _ old
      have e : new.filter (fun r => part r ∈ ([] : List β)) = [] := List.filter_eq_nil_iff.2 fun r _ => by simp
      rw [e, List.append_nil, List.filter_eq_self.2 fun r _ => by simp]
      exact .refl _
    | cons p ps ih =>
      intro hp old
      obtain ⟨h1, h2⟩ := List.nodup_cons.1 hp
      have e1 : (old.filter fun r => part r ≠ p).filter (fun r => part r ∉ ps) = old.filter fun r => part r ∉ p :: ps := by
        rw [List.filter_filter]
        exact List.filter_congr fun r _ => by simp [Bool.and_comm]
      have e2 : (new.filter fun r => part r = p).filter (fun r => part r ∉ ps) = new.filter fun r => part r = p := by
        rw [List.filter_filter]
        refine List.filter_congr fun r _ => ?_
        by_cases hr : part r = p
        · simp [hr, h1]
        · simp [hr]
      refine (ih h2 (copyOne part new old p)).trans ?_
      rw [copyOne, copyJob, List.filter_append, e1, e2, List.append_assoc]
      exact (split_perm new part p ps h1).append_left _
  have full : new.filter (fun r => part r ∈ ps) = new := List.filter_eq_self.2 fun r hr => by simpa using hn r hr
  simpa [full] using key ps nodup old

end

end Flowtract.Adapter
