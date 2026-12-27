import Flowtract.Verify.Reads
import Flowtract.GoogleSql.Core.Merge.Snapshot

/-!
# Flowtract.Verify.Records — the records of a dbt snapshot are older than the run

Where a dbt snapshot takes the moment of its staging statement as the time of a change (the strategy `check` without `updated_at`), the identifier of a new
record differs from that of the record it replaces only if the old one is older than that moment. An author states this in one line:

`def plansAreOlder := recordsBefore "p.mart.plans" (time := 3)`

Where the time of a change comes from a column of the data, the condition of the snapshot itself says that it differs, and nothing about the moment is stated.
-/

namespace Flowtract.Verify

open GoogleSql.Core

/-- 意味: dbt の snapshot `snapshot` が、差分を求めて一時テーブルに書く文の名前。

例: `p.mart.plans` なら `p.mart.plans@after@0/p.mart.plans__dbt_tmp`。`unique_key` が一覧で書かれているか `dbt_valid_to_current` がある snapshot では、
Flowtract がその前に変数の文を加えることがあり、番号は 1 になる（`Adapter.nullsFlag` の宣言）。 -/
def stagingOf (snapshot : String) : String := snapshot ++ "@after@0/" ++ snapshot ++ "__dbt_tmp"

/-- 意味: 実行の前からある dbt の snapshot の記録は、どれも、この実行が差分を求め始める時点より前のものである、という前提。`time` は、記録の時刻の列の番号（先頭が 0）。
`staging` は、差分を求める文の名前で、書かなければ `stagingOf` の名前になる。

例: 列が `order_id`、`amount_cents`、`dbt_scd_id`、`dbt_updated_at`、`dbt_valid_from`、`dbt_valid_to` なら、`time` は 3。 -/
def recordsBefore (snapshot : String) (time : Nat) (staging : String := stagingOf snapshot) : AssumptionDef where
  tables := [snapshot]
  pred db := ∀ rows, db snapshot = some rows → ∀ r ∈ rows, ∀ u, r[time]? = some (some (.timestamp u)) → u < RunMoment.nowOf staging

variable {m : RunMoment} {snapshot staging : String} {time : Nat} {db : Database} {rows : Table}

theorem recordsBefore_holds (there : db snapshot = some rows) : (recordsBefore snapshot time staging).holds db ↔
    ∀ r ∈ rows, ∀ u, r[time]? = some (some (.timestamp u)) → u < RunMoment.nowOf staging := by
  have e : restrictTo db [snapshot] snapshot = some rows := by simp [restrictTo, there]
  constructor
  · intro h
    exact h (fun t ht => by rw [List.mem_singleton.1 ht, there]; rfl) rows e
  · intro h _ rows' h'
    cases e.symm.trans h'
    exact h

/-- 題名: 実行の前の記録が差分を求め始める時点より古ければ、この実行が作る記録の識別子は、前からの記録のどれとも違う

変数:
* `E` — 実行の世界
* `texts` — 識別子のもとになる文字列で、実際に現れるもの
* `r` — 前からの記録。鍵が `k`、時刻が `u`
* `l` — 新しい記録の鍵 -/
theorem recordsBefore_apart {E : RunWorld} {target : String} {texts : List (List UInt8)} (ha : Hash.NoCollision Hash.md5 texts)
    (h : @AssumptionDef.holds ⟨E.day target, E.day⟩ (recordsBefore snapshot time staging) db) (there : db snapshot = some rows) {r : Row} (hr : r ∈ rows) {k l : String} {u : Int} (hu : timestampMin ≤ u)
    (ht : r[time]? = some (some (.timestamp u))) (h1 : Snapshot.idText k u ∈ texts) (h2 : Snapshot.idText l (E.day staging).now ∈ texts) :
    Snapshot.recordId k u ≠ Snapshot.recordId l (E.day staging).now :=
  Snapshot.new_apart ha ⟨hu, (recordsBefore_holds there).1 h r hr u ht⟩ h1 h2

end Flowtract.Verify
