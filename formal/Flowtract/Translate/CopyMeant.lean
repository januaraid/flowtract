import Flowtract.Translate.CopyRows
import Flowtract.GoogleSql.Tree.Script.CopyLaid

/-!
# Flowtract.Translate.CopyMeant — the partitions that are replaced are the partitions of the table

`CopyKey.divides` compares the partitions of a `CopyKey` with the clause of the statement that made the table. Here is what a comparison that succeeds means for the rows: the clause cuts the same
column, and every row of the table lies in the same partition by both (`CopyKey.divides_part`). The clause is never read as an expression, only `partitionCut?` looks at it;
`partitionCut_meant` says that what it finds is what the reader makes of a call of that name with that unit.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value)

/-- The names a partition can be cut with, and what the reader makes of them. -/
theorem cut_names : ∀ g ∈ ["GoogleSQL:date_trunc", "GoogleSQL:datetime_trunc", "GoogleSQL:timestamp_trunc"], ∀ q ∈ Core.TimePart.all, ∀ t ∈ [Core.SqlType.date, .datetime, .timestamp],
    calledOp g [(q.num : Int)] false (some t) 1 = some (.fn (.lib (.time (.trunc q)))) ∨ opOf g [(q.num : Int)] = none := by
  decide +kernel

/-- 題名: 分割の句を、列をある単位に切り捨てるものとみなすとき、その切り捨ては、文を読むときに同じ名前と同じ単位の呼び出しが表すものと同じである

列だけを書いた句は、型が DATE のときだけ、日への切り捨てとみなす。

変数:
* `m` — 分割の句の式についての、解析器の答え。例: `TIMESTAMP_TRUNC(at, DAY)` のもの
* `n` — 列の名前
* `cut` — 切り捨てる関数
* `g` — 呼び出す関数の名前
* `c`、`p`、`zone` — 引数。切り捨てる値、単位、あればタイムゾーン
* `u` — 単位の定数の値
* `q` — 単位
* `t` — 切り捨てる値の型 -/
theorem partitionCut_meant {m : Flowtract.Proto.Msg} {n : String} {cut : Core.TimeFn} (h : partitionCut? m = some (n, cut)) :
    (namedType? m = some (.simple "DATE") ∧ namedColumn? m = some n ∧ cut = .trunc .day) ∨
    ∃ g c p zone u q, hoursFromNow.call? m = some (g, c :: p :: zone) ∧ namedColumn? c = some n ∧
      hoursFromNow.literal? p = some u ∧ u.get? "enum_value" = some [.int (q.num : Int)] ∧ cut = .trunc q ∧
      ∀ t ∈ [Core.SqlType.date, .datetime, .timestamp], calledOp g [(q.num : Int)] false (some t) 1 = some (.fn (.lib (.time (.trunc q)))) ∨ opOf g [(q.num : Int)] = none := by
  unfold partitionCut? at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hd
      obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2
      exact .inl ⟨hd ▸ ht, h1, rfl⟩
    · cases h
  · split at h
    · rename_i g c p zone hc
      split at h
      · rename_i hz
        split at h
        · rename_i i hi
          obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨a, h3, h4⟩ := Option.map_eq_some_iff.1 h2
          cases h4
          have hq : i = (q.num : Int) := by simpa using List.find?_some h1
          obtain ⟨u, h5, h6⟩ := Option.bind_eq_some_iff.1 hi
          exact .inr ⟨g, c, p, zone, u, q, hc, h3, h5, hq ▸ h6, rfl, cut_names g (by simpa using (Bool.and_eq_true_iff.1 hz).2) q (List.mem_of_find?_eq_some h1)⟩
        · cases h
      · cases h
    · cases h

/-- 題名: 複製の代わりの文が置き換える分割は、テーブルを作った文の分割の句のものである。同じ列についてのもので、テーブルのどの行も、どちらの決め方でも同じ分割に属する

変数:
* `k` — 置き換え方
* `x` — 対象のテーブル
* `p`、`rest` — 分割の句の式と、クラスタ化の式
* `n`、`t` — 分割の列の、テーブルでの名前と型
* `n'`、`cut` — 句の書く列の名前と、切り捨てる関数
* `r` — テーブルの行
* `v` — その行の、分割の列の値 -/
theorem CopyKey.divides_part {k : CopyKey} {x : ScopeTable} (h : k.divides x = true) :
    ∃ p rest n t n' cut, x.split = some ([p], rest) ∧ x.cols[k.place]? = some (n, t) ∧ partitionCut? p.msg = some (n', cut) ∧ sameName n n' = true ∧
      ∀ (r : List Value) (v : Value), r[k.place]? = some v → (∀ s, t.sql? = some s → v.HasType s) → k.part r = { k with cut := cut }.of v := by
  unfold CopyKey.divides at h
  split at h
  · rename_i p rest n t h1 h2
    split at h
    · rename_i n' cut h3
      obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h
      refine ⟨p, rest, n, t, n', cut, h1, h2, h3, h4, fun r v hr hv => ?_⟩
      have e : k.part r = k.of v := by simp [CopyKey.part, hr]
      rw [e]
      rcases Bool.or_eq_true_iff.1 h5 with h5 | h5
      · rw [← of_decide_eq_true h5]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
        obtain ⟨⟨h6, rfl⟩, rfl⟩ := h5
        have hd := hv .date (by rfl)
        unfold CopyKey.of
        rw [h6]
        cases v with
        | none => rfl
        | some d =>
          have hd : Core.Datum.HasType d .date := hd d rfl
          cases d with
          | date d => simp only [date_same]
          | _ => simp [Core.Datum.HasType] at hd
    · cases h
  · cases h

end Flowtract.GoogleSql.Tree
