import Flowtract.GoogleSql.Core.Keeps
import Flowtract.GoogleSql.Core.Merge.Batch
import Flowtract.GoogleSql.Core.Stored

/-!
# Flowtract.GoogleSql.Core.Merge.Variable — the list of partitions in a variable

`insert_overwrite` puts the days it replaces into a variable. BigQuery refuses an array with a NULL element there, so a proof has to say that
the list has none. It has none where the query leaves the NULLs out (`IGNORE NULLS`), or reads rows without them.
-/

namespace Flowtract.GoogleSql.Core

variable {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row}

/-- 意味: 値が配列なら、その要素に NULL は無いこと。NULL や、配列でない値は、いつもこれを満たす。 -/
def Value.Solid (v : Value) : Prop := ∀ xs, v = some (.arr xs) → none ∉ xs

/-- The query that puts the value of a query into a variable. The variable is a table with one column, a STRUCT with one field. -/
def Rel.setTo (name : String) (t : SqlType) (sub : Rel) : Rel :=
  .project [.ite (.call .isNull [.col 0]) (.lit (.struct [⟨name, .array t⟩]) none) (.call (.struct [name]) [.col 0])]
    (.project [.col 0] (.apply .scalar 0 sub (.values [] [[]])))

private theorem firstCol_solid {rows : List Row} (h : ∀ r ∈ rows, r.headD none ≠ none) : none ∉ firstCol rows := fun hn => by
  obtain ⟨r, hr, e⟩ := List.mem_map.1 hn
  exact h r hr e

/-- ARRAY_AGG of rows without a NULL. -/
theorem AggFn.arrayAgg_solid {ord : Shuffle Row} {rows : List Row} (h : ∀ r ∈ rows, r.headD none ≠ none) :
    (AggFn.arrayAgg.run w s ord rows).val.Solid := by
  intro xs e
  simp only [AggFn.run] at e
  split at e
  · cases e
  · split at e
    · cases e
      exact firstCol_solid fun r hr => h r ((ord.perm rows).mem_iff.1 hr)
    · cases e

/-- What `IGNORE NULLS` leaves has a value. -/
theorem AggMods.apply_ignoreNulls {m : AggMods} (hm : m.ignoreNulls = true) {rows : List Row} {r : Row} (h : r ∈ m.apply rows) :
    r.headD none ≠ none := by
  unfold AggMods.apply AggMods.cut at h
  simp only [hm, ↓reduceIte] at h
  generalize (m.kept (m.arranged rows)).map (·.take m.args) = l at h
  have h : r ∈ if m.distinct = true then distinctRows (l.filter fun r => (r.headD none).isSome) else l.filter fun r => (r.headD none).isSome := by
    split at h
    · exact List.mem_of_mem_take h
    · exact h
  have h : (r.headD none).isSome = true := by
    split at h
    · exact (List.mem_filter.1 (distinctRows_mem _ _ (Nat.le_refl _) _ h)).2
    · exact (List.mem_filter.1 h).2
  intro e; rw [e] at h; cases h

/-- 題名: `ARRAY_AGG(x IGNORE NULLS)` の結果の配列に、NULL は無い -/
theorem Rel.arrayAgg_ignoreNulls {m : AggMods} {e : Expr} {q : Rel} (hm : m.ignoreNulls = true)
    (he : ((Rel.agg [] [⟨.of m .arrayAgg, [e]⟩] q).den w db ch s o.full).errs = []) :
    ∀ r ∈ ((Rel.agg [] [⟨.of m .arrayAgg, [e]⟩] q).den w db ch s o.full).rows, (r.headD none).Solid := by
  obtain ⟨-, -, r1⟩ := Rel.agg_rows he
  intro r hr
  rw [r1] at hr
  obtain rfl := List.mem_singleton.1 (hr : r ∈ [_])
  exact AggFn.arrayAgg_solid (w := w) (s := s) fun r hr => AggMods.apply_ignoreNulls hm hr

/-- 題名: NULL の無い行を集めた `ARRAY_AGG(x)` の結果の配列に、NULL は無い -/
theorem Rel.arrayAgg_rows {k : Nat} {q : Rel} (he : ((Rel.agg [] [⟨.arrayAgg, [.col k]⟩] q).den w db ch s o.full).errs = [])
    (h : ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∃ d, r[k]? = some (some d)) :
    ∀ r ∈ ((Rel.agg [] [⟨.arrayAgg, [.col k]⟩] q).den w db ch s o.full).rows, (r.headD none).Solid := by
  obtain ⟨-, -, r1⟩ := Rel.agg_rows he
  intro r hr
  rw [r1] at hr
  obtain rfl := List.mem_singleton.1 (hr : r ∈ [_])
  refine AggFn.arrayAgg_solid (w := w) (s := s) fun r hr => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  obtain ⟨d, hd⟩ := h a ha
  simp [rowOf, exprsOf, Expr.eval, cellAt_full hd, EDen.pure]

theorem Row.write_struct {name : String} {t : SqlType} (ht : t.storedAsIs = true) {d : Datum} (h : Value.Solid (some d)) :
    Row.write [some (.struct [some d])] [.struct [(name, .array t)]] = some [some (.struct [some d])] := by
  have hd : d.write (.array t) = some d := by
    cases d with
    | arr xs => exact Datum.write_array ht (h xs rfl)
    | _ => unfold Datum.write; rfl
  simp [Row.write, Datum.writeFields, Datum.write, hd]

/-- 題名: 変数に入れる値は 1 つで、書き込みで変わらず、失敗もしない

変数:
* `sub` — 変数の値を求める副問い合わせ。その値の配列に NULL が無いことは、`Rel.arrayAgg_ignoreNulls` か `Rel.arrayAgg_rows` から分かる -/
theorem Rel.setTo_rows {name : String} {t : SqlType} {sub : Rel} (he : ((Rel.setTo name t sub).den w db ch s o.full).errs = [])
    (h : ∀ ch s, (sub.den w db ch s (Row.full [])).errs = [] → ∀ r ∈ (sub.den w db ch s (Row.full [])).rows, (r.headD none).Solid)
    (ht : t.storedAsIs = true := by decide) :
    ∃ v : Value, ((Rel.setTo name t sub).den w db ch s o.full).rows = [[v]] ∧ Row.write [v] [.struct [(name, .array t)]] = some [v] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows he
  obtain ⟨h2, r2⟩ := Rel.project_rows h1
  obtain ⟨-, h3, r3⟩ := Rel.apply_rows h2
  have h3 := h3 ([], 0) (List.mem_singleton.2 rfl)
  have hs := h _ _ (subVal_errs h3)
  have r3 := r3.trans (show _ = [[(Den.subVal .scalar
    (sub.den w db (((ch.kid 0).kid 0).kid 2) ((((s.at 0).at 0).at 1).at 1) (Row.full []))).val]] from rfl)
  have hv : (Den.subVal .scalar (sub.den w db (((ch.kid 0).kid 0).kid 2) ((((s.at 0).at 0).at 1).at 1) (Row.full []))).val.Solid := by
    simp only [Den.subVal]
    split
    · exact nofun
    · split
      · exact nofun
      · next r e => exact hs r (by simp only [Nat.zero_add]; rw [e]; exact .head _)
      · exact nofun
  generalize (Den.subVal .scalar _).val = v at r3 hv
  unfold Rel.setTo
  rw [r1, r2, r3]
  rcases v with _ | v
  · exact ⟨none, rfl, by simp [Row.write, Datum.writeFields, SqlType.writtenNull]⟩
  · exact ⟨some (.struct [some v]), rfl, Row.write_struct ht hv⟩

/-- The same with the value taken out of a STRUCT, as dbt writes it: `SET (x) = (SELECT AS STRUCT …)`.

意味: STRUCT の項目 1 つの値を、変数に入れる問い合わせ。 -/
def Rel.setToField (name : String) (t : SqlType) (sub : Rel) : Rel :=
  .project [.ite (.call .isNull [.col 0]) (.lit (.struct [⟨name, .array t⟩]) none) (.call (.struct [name]) [.col 0])] (.fieldOf sub)

/-- 題名: STRUCT の項目から変数に入れる値は 1 つで、書き込みで変わらず、失敗もしない

変数:
* `sub` — STRUCT に入れる値を求める問い合わせ。条件は `Rel.setTo_rows` と同じ -/
theorem Rel.setToField_rows {name : String} {t : SqlType} {sub : Rel} (he : ((Rel.setToField name t sub).den w db ch s o.full).errs = [])
    (h : ∀ ch s, (sub.den w db ch s (Row.full [])).errs = [] → ∀ r ∈ (sub.den w db ch s (Row.full [])).rows, (r.headD none).Solid)
    (ht : t.storedAsIs = true := by decide) :
    ∃ v : Value, ((Rel.setToField name t sub).den w db ch s o.full).rows = [[v]] ∧ Row.write [v] [.struct [(name, .array t)]] = some [v] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows he
  obtain ⟨ch', s', h2, -, r2⟩ := Rel.fieldOf_rows h1
  have hs := h ch' s' h2
  have hv : (((sub.den w db ch' s' []).rows.headD []).headD none).Solid := by
    rw [show (Row.full [] : Cells) = [] from rfl] at hs
    cases hr : (sub.den w db ch' s' []).rows with
    | nil => exact nofun
    | cons r _ => exact hs r (by rw [hr]; exact .head _)
  generalize ((sub.den w db ch' s' []).rows.headD []).headD none = v at r2 hv
  unfold Rel.setToField
  rw [r1, r2]
  rcases v with _ | v
  · exact ⟨none, rfl, by simp [Row.write, Datum.writeFields, SqlType.writtenNull]⟩
  · exact ⟨some (.struct [some v]), rfl, Row.write_struct ht hv⟩

/-- 題名: 変数の値を読む問い合わせは、変数の行が 1 つなら失敗しない

変数:
* `V` — 変数のテーブル
* `es₁`、`es₂` — 失敗しない式だけの SELECT -/
theorem Rel.reads_variable {D : Decls} {V : String} {v : Value} {n : Nat} {es₁ es₂ : List Expr} {q : Rel} (hV : db V = some [[v]])
    (h : (es₁.all (·.static) && es₂.all (·.static) && q.quiet) = true := by decide) {c : Cells} :
    (Rel.project es₁ (.project es₂ (.apply .scalar n (.scan V) q))).Risks D w db ch s c := by
  simp only [Bool.and_eq_true] at h
  have one : ∀ {ch : Choice} {s : Site} {c : Cells}, ((Rel.scan V).den w db ch s c).rows.length ≤ 1 := by
    intro ch s c; rw [(Rel.scan_rows hV).length_eq]; exact Nat.le_refl 1
  exact ⟨⟨⟨q.quiet_risks h.2 _ _ _, trivial, fun _ _ _ _ => one, fun _ _ _ => ⟨trivial, fun _ _ _ => one⟩⟩, exprsSafe_static h.1.2⟩,
    exprsSafe_static h.1.1⟩

end Flowtract.GoogleSql.Core
