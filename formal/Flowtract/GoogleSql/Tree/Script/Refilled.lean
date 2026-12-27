import Flowtract.GoogleSql.Tree.Script.Asked

/-!
# Flowtract.GoogleSql.Tree.Script.Refilled — what stays of a table of which outside processing changes only the rows

A contract that says `gives := .table t` puts other rows into `t` and leaves everything else that the script knows of `t` (`refilled_keeps`, `item_refilled`): what a later statement of the script is read
with is what was known before the call. That the processing really does nothing else to the table is an outside premise (`effectNote`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

theorem relies_tables (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).tables = s.tables ∧ (s.relies x cols).zone = s.zone ∧ (s.relies x cols).keys = s.keys := by
  unfold Scope.relies; split <;> exact ⟨rfl, rfl, rfl⟩

/-- The rows go, the new ones come under the limits of the table, and nothing that is known of any table changes. -/
theorem refilled_keeps {s : Scope} {columns : List String} {r : RawStmt} {place : Option String} {joined : List (Col × String)} {x : List Command × Scope}
    (h : s.refilled columns r (r.commands s place joined) = .ok x) :
    x.2.tables = s.tables ∧ x.2.zone = s.zone ∧ x.2.keys = s.keys ∧
      ∃ t ss y, x.1 = [.dml t .truncate, .dml t (.insert ss)] ∧ s.table? t.name = some y ∧ t.limits = y.limits ∧ ∀ c ∈ t.cols, ∃ n ∈ columns, sameColumn c.name n = true := by
  obtain ⟨y, h1, h2, ⟨t0, mode, cols, src, out, rows, acc, rfl⟩⟩ := refilled_from h
  unfold Scope.refilled at h
  dsimp only at h
  split at h
  · cases h
  rw [h1] at h
  dsimp only [Except.bind] at h
  unfold RawStmt.commands at h1
  dsimp only at h1
  obtain ⟨⟨t, w⟩, h3, h1⟩ := bind_ok.1 h1
  have ht : s.table? t.name = some w ∧ t.limits = w.limits := by
    unfold Scope.targetOf at h3
    split at h3
    · cases h3
    · rename_i hz
      split at h3
      · cases h3
        have hn := List.find?_some hz
        exact ⟨by dsimp only; rw [beq_iff_eq.1 hn]; exact hz, rfl⟩
      · cases h3
  have hy : ∃ ss, y.1 = [.dml t (.insert ss)] ∧ y.2.tables = s.tables ∧ y.2.zone = s.zone ∧ y.2.keys = s.keys := by
    obtain ⟨-, h1⟩ := refuse_passed h1
    dsimp only at h1
    split at h1
    · obtain ⟨_, -, h1⟩ := bind_ok.1 h1
      cases h1; exact ⟨_, rfl, relies_tables ..⟩
    · obtain ⟨_, -, h1⟩ := bind_ok.1 h1
      cases h1; exact ⟨_, rfl, relies_tables ..⟩
    · cases h1
  obtain ⟨ss, e, ha, hb, hc⟩ := hy
  rw [h2]
  refine ⟨ha, hb, hc, t, ss, w, ?_, ht.1, ht.2, ?_⟩
  all_goals
    simp only [e] at h
    split at h
    · rename_i hf
      split at h
      · cases h
        first
          | rfl
          | (intro c hc
             have := List.filter_eq_nil_iff.1 hf c.name (List.mem_map_of_mem hc)
             simpa using this)
      · cases h
    · cases h

/-- 題名: 処理が行だけを変えると契約が述べるテーブルでは、列、NOT NULL、長さ、桁数、既定の値、丸め方、分割、クラスタ化、期限について文の前に分かっていたことが、そのまま後の文に渡る

変わるのは行だけで、いまの行をすべて除いてから、契約の関数の結果の行を、テーブルの制限（NOT NULL、長さ、桁数）を当てはめて入れる。結果の列の名前には、テーブルのすべての列がある。
`Scope.unzoned` は、`SET @@time_zone` の後でだけ、既定の値の記録から、前のタイムゾーンで計算した値を除く。どの文の後も同じである。

述べていないこと: 処理が本当に行だけを変えること。それは、外部で確認する前提（`effectNote`）である。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 契約の結果をテーブルに入れる文
* `m` — 解析器の答え
* `r` — 読んだ結果
* `columns` — 契約の関数の結果の列。例: `id` と `s` -/
theorem item_refilled {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) {columns : List String}
    (hk : it.kind = .refill columns) :
    r.2.tables = s.unzoned.tables ∧
      ∃ x t ss late y, it.steps env s m (it.raw env s) = .ok x ∧ x.1 = ((.dml t .truncate :: .dml t (.insert ss) :: late).map .other) ∧
        s.table? t.name = some y ∧ t.limits = y.limits ∧ ∀ c ∈ t.cols, ∃ n ∈ columns, sameColumn c.name n = true := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨⟨st, joined⟩, -, h1⟩ := bind_ok.1 h1
  obtain ⟨x, h2, h1⟩ := bind_ok.1 h1
  obtain ⟨ha, hb, -, t, ss, y, e, h3, h4, h5⟩ := refilled_keeps h2
  have hz : z.2 = x.2 := (congrArg Prod.snd (Except.ok.inj h1)).symm
  have hr : raw = (x.1 ++ s.keyChecks x.2 x.1).map .other := (congrArg Prod.fst (Except.ok.inj h1)).symm
  refine ⟨?_, (raw, z.2), t, ss, s.keyChecks x.2 x.1, y, p.steps, ?_, h3, h4, h5⟩
  · show z.2.unzoned.tables = _
    rw [hz]
    unfold Scope.unzoned
    rw [hb]
    split <;> simp only [ha]
  · dsimp only
    rw [hr, e]; rfl

end Flowtract.GoogleSql.Tree
