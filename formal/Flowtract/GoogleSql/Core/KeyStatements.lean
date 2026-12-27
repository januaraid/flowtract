import Flowtract.GoogleSql.Core.Merge.Keys
import Flowtract.GoogleSql.Core.OneRow

/-!
# Flowtract.GoogleSql.Core.KeyStatements — from what an author says of a key to what the lemmas ask

* `KeyHolds.of_key` — a statement of the author's own, such as "no two rows have the same customer and day", gives `KeyHolds`; `KeyHolds.key` goes back;
* `Rel.coin_row` — the statement dbt's `unique_key` begins with (`flowtract_nulls_match`) has one row.
-/

namespace Flowtract.GoogleSql.Core

/-- 題名: 作成者の言葉で述べたキーが重複しなければ、その列は主キーになる

変数:
* `ks` — キーの列の番号（0 から）
* `f` — 作成者のキー。例: `fun r => (r[0]?, r[1]?)`
* `here` — キーの列には、どの行でも NULL でない、比べられる値がある
* `inj` — 列の値が同じなら、作成者のキーも同じである。例の `f` なら `by simp` -/
theorem KeyHolds.of_key {β : Type} {ks : List Nat} {t : Table} {f : Row → β} (here : ∀ r ∈ t, ∀ k ∈ ks, ∃ v, r[k]? = some v ∧ v.plain = true) (nd : (t.map f).Nodup)
    (inj : ∀ a b : Row, ks.map (a[·]?) = ks.map (b[·]?) → f a = f b) : KeyHolds ks t :=
  ⟨here, List.pairwise_map.2 ((List.pairwise_map.1 nd).imp fun h e => h (inj _ _ e))⟩

/-- 題名: 列が主キーなら、作成者の言葉で述べたキーも重複しない -/
theorem KeyHolds.key {β : Type} {ks : List Nat} {t : Table} {f : Row → β} (h : KeyHolds ks t) (inj : ∀ a b : Row, f a = f b → ks.map (a[·]?) = ks.map (b[·]?)) :
    (t.map f).Nodup := List.pairwise_map.2 ((List.pairwise_map.1 h.2).imp fun h e => h (inj _ _ e))

theorem KeyHolds.perm {ks : List Nat} {t u : Table} (h : KeyHolds ks t) (p : t.Perm u) : KeyHolds ks u :=
  ⟨fun r hr => h.1 r (p.mem_iff.2 hr), (p.map _).nodup_iff.1 h.2⟩

variable {w : World} {db : Database} {ch : Choice} {s : Site}

/-- 意味: dbt の `unique_key` の更新が、最初に作る文 `flowtract_nulls_match` の計画。NULL のキーどうしが同じとみなされるかどうかを、どちらもありうるものとして
1 つの値で表す。 -/
abbrev Rel.coin : Rel := .project [.col 0] (.project [.call .lt [.col 0, .lit .float64 (some (.float (.ofBits 4602678819172646912)))]]
  (.window [] [] (.pos (.fresh .rand) 0 none []) [] (.values [] [[]])))

/-- 題名: `flowtract_nulls_match` のテーブルは、1 行 1 列である -/
theorem Rel.coin_row (he : (Rel.coin.den w db ch s (Row.full [])).errs = []) : ∃ v, (Rel.coin.den w db ch s (Row.full [])).rows = [[v]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  have l : (Rel.coin.den w db ch s (Row.full [])).rows.length = 1 := by
    rw [r1, r2, List.length_map, List.length_map, (Rel.window_rows (o := []) h2).2.2, List.length_map]
    exact (List.length_map _).symm.trans (Den.windowOf_perm).length_eq
  rw [r1] at l ⊢
  obtain ⟨x, e⟩ := List.length_eq_one_iff.1 ((List.length_map _).symm.trans l)
  exact ⟨_, by rw [e]; rfl⟩

/-- 題名: `flowtract_nulls_match` の文は、1 行 1 列のテーブルを作って次へ進む

変数:
* `next` — 残りの文について示すこと。`v` は、NULL のキーどうしが同じとみなされるかどうか -/
theorem Closure.Steps.coin {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {rest : Closure} {q : Rel} {c : List SqlType} {N : String}
    (next : ∀ v : Value, Closure.Steps E inv (D.set N c) views rest (db.set N [[v]])) (h : (views.plan q).push [] = Rel.coin := by rfl) :
    Closure.Steps E inv D views ((N, .table q c) :: rest) db := by
  refine Closure.Steps.table Rel.coin (hp := h) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
  obtain ⟨v, hv⟩ := Rel.coin_row he
  obtain rfl : t = [[v]] := List.perm_singleton.1 (hv ▸ ht).symm
  exact next v

end Flowtract.GoogleSql.Core
