import Flowtract.GoogleSql.Core.Keeps
import Flowtract.GoogleSql.Core.Merge.Partitions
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

/-- **The query that puts the value of a query into a variable of an array type.** A variable is a table with one column, a STRUCT with the one field `value`. For a value that is NULL, the variable holds NULL or the
empty array (`Partitions.structOf`).

意味: 問い合わせ `sub` の値を、要素の型が `t` の配列の変数に入れる問い合わせ。 -/
def Rel.setTo (t : SqlType) (sub : Rel) : Rel :=
  Partitions.structOf t (.alone sub)

/-- The same with the value taken out of a STRUCT, as dbt writes it: `SET (x) = (SELECT AS STRUCT …)`.

意味: STRUCT の項目 1 つの値を、要素の型が `t` の配列の変数に入れる問い合わせ。 -/
def Rel.setToField (t : SqlType) (sub : Rel) : Rel := Partitions.structOf t (.fieldOf sub)

/-- 意味: 変数の行 `v` が、配列の値 `x` を入れたものであること。NULL の配列では、NULL か、空の配列を持つ。 -/
def Value.HeldAs (x v : Value) : Prop := (x ≠ none ∧ v = some (.struct [x])) ∨ (x = none ∧ (v = none ∨ v = some (.struct [some (.arr [])])))

/-- 題名: 失敗しない問い合わせの値を変数に入れる文は、失敗しない

変数:
* `sub` — 変数の値を求める副問い合わせ -/
theorem Rel.setTo_risks {D : Decls} {t : SqlType} {sub : Rel} {c : Cells} (h : (Rel.alone sub).quiet = true := by decide) : (Rel.setTo t sub).Risks D w db ch s c :=
  Partitions.structOf_risks (Rel.quiet_risks _ h _ _ _) fun c hc => by
    obtain ⟨_, -, rfl⟩ := Rel.project_reach hc; exact ⟨_, rfl⟩

/-- 題名: 失敗しない問い合わせの STRUCT の項目を変数に入れる文は、失敗しない

変数:
* `sub` — STRUCT に入れる値を求める問い合わせ -/
theorem Rel.setToField_risks {D : Decls} {t : SqlType} {sub : Rel} {c : Cells} (h : (Rel.fieldOf sub).quiet = true := by decide) : (Rel.setToField t sub).Risks D w db ch s c :=
  Partitions.structOf_risks (Rel.quiet_risks _ h _ _ _) fun c hc => by
    obtain ⟨_, -, rfl⟩ := Rel.project_reach hc; exact ⟨_, rfl⟩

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

/-- What a variable holds is written as it is. -/
theorem Value.HeldAs.write {t : SqlType} (ht : t.storedAsIs = true) {x v : Value} (hs : x.Solid) (h : x.HeldAs v) : Row.write [v] [.struct [("value", .array t)]] = some [v] := by
  rcases h with ⟨hx, rfl⟩ | ⟨-, rfl | rfl⟩
  · cases x with
    | none => exact absurd rfl hx
    | some d => exact Row.write_struct ht hs
  · simp [Row.write, Datum.writeFields, SqlType.writtenNull]
  · exact Row.write_struct ht (by rintro xs ⟨⟩; exact nofun)

/-- 題名: 変数に入れる値は 1 つで、書き込みで変わらず、失敗もしない

`x` is the value of the query. Where it is NULL (`ARRAY_AGG` over no row), the variable holds NULL or the empty array.

変数:
* `sub` — 変数の値を求める副問い合わせ。その値の配列に NULL が無いことは、`Rel.arrayAgg_ignoreNulls` か `Rel.arrayAgg_rows` から分かる -/
theorem Rel.setTo_rows {t : SqlType} {sub : Rel} (he : ((Rel.setTo t sub).den w db ch s o.full).errs = [])
    (h : ∀ ch s, (sub.den w db ch s (Row.full [])).errs = [] → ∀ r ∈ (sub.den w db ch s (Row.full [])).rows, (r.headD none).Solid)
    (ht : t.storedAsIs = true := by decide) :
    ∃ x v : Value, x.HeldAs v ∧ (∃ ch s, (sub.den w db ch s (Row.full [])).errs = [] ∧ x = ((sub.den w db ch s (Row.full [])).rows.headD []).headD none) ∧
      ((Rel.setTo t sub).den w db ch s o.full).rows = [[v]] ∧ Row.write [v] [.struct [("value", .array t)]] = some [v] := by
  obtain ⟨h1, h6⟩ := Partitions.structOf_rows he
  obtain ⟨ch', s', h2, -, r2⟩ := Rel.alone_rows h1
  have hv : (((sub.den w db ch' s' []).rows.headD []).headD none).Solid := by
    have hs := h ch' s' h2
    rw [show (Row.full [] : Cells) = [] from rfl] at hs
    cases hr : (sub.den w db ch' s' []).rows with
    | nil => exact nofun
    | cons r _ => exact hs r (by rw [hr]; exact .head _)
  obtain ⟨v, r3, h7⟩ := h6 _ r2
  exact ⟨_, v, h7, ⟨ch', s', h2, rfl⟩, r3, Value.HeldAs.write ht hv h7⟩

/-- 題名: STRUCT の項目から変数に入れる値は 1 つで、書き込みで変わらず、失敗もしない

変数:
* `sub` — STRUCT に入れる値を求める問い合わせ。条件は `Rel.setTo_rows` と同じ -/
theorem Rel.setToField_rows {t : SqlType} {sub : Rel} (he : ((Rel.setToField t sub).den w db ch s o.full).errs = [])
    (h : ∀ ch s, (sub.den w db ch s (Row.full [])).errs = [] → ∀ r ∈ (sub.den w db ch s (Row.full [])).rows, (r.headD none).Solid)
    (ht : t.storedAsIs = true := by decide) :
    ∃ x v : Value, x.HeldAs v ∧ (∃ ch s, (sub.den w db ch s (Row.full [])).errs = [] ∧ x = ((sub.den w db ch s (Row.full [])).rows.headD []).headD none) ∧
      ((Rel.setToField t sub).den w db ch s o.full).rows = [[v]] ∧ Row.write [v] [.struct [("value", .array t)]] = some [v] := by
  obtain ⟨h1, h6⟩ := Partitions.structOf_rows he
  obtain ⟨ch', s', h2, -, r2⟩ := Rel.fieldOf_rows h1
  have hv : (((sub.den w db ch' s' []).rows.headD []).headD none).Solid := by
    have hs := h ch' s' h2
    rw [show (Row.full [] : Cells) = [] from rfl] at hs
    cases hr : (sub.den w db ch' s' []).rows with
    | nil => exact nofun
    | cons r _ => exact hs r (by rw [hr]; exact .head _)
  obtain ⟨v, r3, h7⟩ := h6 _ r2
  exact ⟨_, v, h7, ⟨ch', s', h2, rfl⟩, r3, Value.HeldAs.write ht hv h7⟩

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

/-- 題名: 計算した列を足した行の上で計算する式が出会うのは、元の行に、その列の値か、まだ無い値を付けたものだけである -/
theorem Den.append_reach {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part} {place : Nat → Nat} {d : Den} {c : Cells} {P : Cell → Prop}
    (h1 : ∀ i x, P (one i x).cell) (h2 : ∀ i x, ∀ v ∈ more i x, P v) (h0 : P none)
    (hc : c ∈ (Den.append one more part place d).reach) : ∃ x ∈ d.reach, ∃ v, P v ∧ c = x ++ [v] := by
  rcases Den.mem_reach.1 hc with ⟨r, hr, rfl⟩ | h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show r ∈ List.map _ _ from hr)
    cases hk : d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok
    · simp [Den.settle, hk] at hx
    · simp only [Den.settle, hk, ↓reduceIte] at hx
      have ok := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).2 x hx
      refine ⟨x.1.full, Den.mem_reach.2 (.inl ⟨_, List.fst_mem_of_mem_zipIdx hx, rfl⟩), some (one x.2 x.1.full).val, ?_, by simp [Row.full]⟩
      have := h1 x.2 x.1.full
      simpa only [EDen.cell, ok, ↓reduceIte] using this
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show c ∈ List.map _ _ from h)
    exact ⟨x.1, Den.settle_reach_mem (Den.mem_reach.2 (.inr (.inl (List.fst_mem_of_mem_zipIdx hx)))), _, h1 _ _, rfl⟩
  · simp only [Den.append, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with (⟨x, hx, a, ha, rfl⟩ | ⟨x, hx, a, ha, rfl⟩) | ⟨x, hx, rfl⟩
    · refine ⟨x.1, Den.settle_reach_mem (List.fst_mem_of_mem_zipIdx hx), a, ?_, rfl⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h1 _ _
      · exact h2 _ _ _ ha
    · exact ⟨x.1.full, Den.mem_reach.2 (.inl ⟨_, List.fst_mem_of_mem_zipIdx hx, rfl⟩), a, h2 _ _ _ ha, rfl⟩
    · exact ⟨x, Den.settle_reach_mem hx, none, h0, rfl⟩

/-- 題名: 計算した列を足した行は、値があれば、元の行の末尾にその値を付けたものである -/
theorem Den.append_ok {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part} {place : Nat → Nat} {d : Den}
    (h : (Den.append one more part place d).ok = true) : d.ok = true ∧ (∀ x ∈ d.rows.zipIdx, (one x.2 x.1.full).ok = true) ∧
      (Den.append one more part place d).rows = d.rows.zipIdx.map fun x => x.1 ++ [(one x.2 x.1.full).val] := by
  cases hk : d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok
  · simp [Den.append, Den.settle, hk] at h
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hk
    exact ⟨h1, List.all_eq_true.1 h2, by simp only [Den.append, Den.settle, hk, ↓reduceIte]⟩

/-- 題名: 射影の行は、結果があれば、元の行ごとに式を計算したものである -/
theorem Den.project_ok {fs : List CellFn} {part : Nat → Part} {d : Den} (h : (Den.project fs part d).ok = true) :
    d.ok = true ∧ (Den.project fs part d).rows = d.rows.map (rowOf fs) := by
  cases hk : d.ready fs
  · simp [Den.project, Den.settle, hk] at h
  · exact ⟨(Bool.and_eq_true_iff.1 hk).1, by simp only [Den.project, Den.settle, hk, ↓reduceIte]⟩

/-- 意味: 変数の値を足した行の上で計算する式が、元の行 `y` に付いた値として出会うもの。`P` は、その値についての条件。 -/
private theorem variable_reach_of {V : String} {v : Value} {n : Nat} {q : Rel} {out c : Cells} {P : Cell → Prop} (hV : db V = some [[v]])
    (h1 : P (some v)) (h0 : P none) (hg : ∀ ch : Choice, ∀ s' : Site, s'.above = s.above → ∀ c x, x ∈ subGone w .scalar (.scan V) ch s' c → P x)
    (hc : c ∈ ((Rel.apply .scalar n (.scan V) q).den w db ch s out).reach) :
    ∃ (y : Cells) (x : Cell), (y ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach ∨ y = absent n) ∧ P x ∧ c = y ++ [x] := by
  have more : ∀ {ch : Choice} {s : Site} {c : Cells} {x : Cell}, x ∈ Den.subMore .scalar ((Rel.scan V).den w db ch s c) → x = some v := by
    intro ch s c x hx
    simpa only [Rel.scan_one hV, Den.subMore, Den.reach, Row.full, List.map_cons, List.map_nil, List.append_nil, List.mem_singleton, List.headD_cons] using hx
  simp only [Rel.den, Den.apply] at hc
  have core := fun c => Den.append_reach (one := fun i c => Den.subVal .scalar ((Rel.scan V).den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
    (more := fun i c => Den.subMore .scalar ((Rel.scan V).den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c) ++
      subGone w .scalar (.scan V) (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c)
    (part := ch.here.part) (place := ch.here.place) (d := q.den w db (ch.kid 0) (s.at 0) out) (P := P) (c := c)
    (fun i x => by simp only [Rel.scan_one hV]; exact h1)
    (fun i x a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact more ha ▸ h1
      · exact hg (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) rfl x a ha) h0
  have core : ∀ c ∈ _, ∃ (y : Cells) (x : Cell), (y ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach ∨ y = absent n) ∧ P x ∧ c = y ++ [x] :=
    fun c h => let ⟨x, hx, v, hv, e⟩ := core c h; ⟨x, v, .inl hx, hv, e⟩
  rcases Den.mem_reach.1 hc with h | h | h
  · exact core _ (Den.mem_reach.2 (.inl h))
  · exact core _ (Den.mem_reach.2 (.inr (.inl h)))
  · rcases List.mem_append.1 h with h | h
    · exact core _ (Den.mem_reach.2 (.inr (.inr h)))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ⟨_, _, .inr rfl, more (ch := ch.kid 1) (s := (s.at 1).at 0) (c := absent n) hx ▸ h1, rfl⟩

/-- 題名: 変数の値を足した行の上で計算する式が出会うのは、元の行か、まだ何も無い行に、変数の値か、まだ無い値を付けたものだけである

上に条件や結合があっても、変数の値の代わりに NULL に出会うことはない。元の SQL では、変数を読む所はサブクエリでない。

変数:
* `V` — 変数のテーブル
* `v` — 変数の値
* `q` — 行を持つ問い合わせ
* `n` — その列の数
* `hN` — `V` が変数のテーブルの名前であること。名前が決まっていれば `rfl`
* `c` — 式が出会う行 -/
theorem Rel.variable_reach {V : String} {v : Value} {n : Nat} {q : Rel} {out c : Cells} (hV : db V = some [[v]]) (hN : isVariable V = true)
    (hc : c ∈ ((Rel.apply .scalar n (.scan V) q).den w db ch s out).reach) :
    ∃ (y : Cells) (x : Cell), (y ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach ∨ y = absent n) ∧ (x = none ∨ x = some v) ∧ c = y ++ [x] :=
  variable_reach_of (P := fun x => x = none ∨ x = some v) hV (.inr rfl) (.inl rfl) (fun ch s' _ c x hx => by
    simp [subGone, Rel.ofVariable, hN] at hx) hc

/-- 題名: テーブルの名前によらず、上に行を落とす条件や結合が無ければ、変数の値を足した行の上で計算する式が、変数の値の代わりに NULL に出会うことはない

`V` の名前によらず成り立つ。変数のテーブルの名前なら、`hs` も要らない（`Rel.variable_reach`）。

変数:
* `V` — 値 1 つのテーブル
* `v` — その値
* `q` — 行を持つ問い合わせ
* `n` — その列の数
* `hs` — 上に、行を落としうる条件や結合が無いこと。計画のいちばん上から射影だけを通って着く所では `rfl`
* `c` — 式が出会う行 -/
theorem Rel.variable_quiet_reach {V : String} {v : Value} {n : Nat} {q : Rel} {out c : Cells} (hV : db V = some [[v]]) (hs : s.above = false)
    (hc : c ∈ ((Rel.apply .scalar n (.scan V) q).den w db ch s out).reach) :
    ∃ (y : Cells) (x : Cell), (y ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach ∨ y = absent n) ∧ (x = none ∨ x = some v) ∧ c = y ++ [x] :=
  variable_reach_of (P := fun x => x = none ∨ x = some v) hV (.inr rfl) (.inl rfl) (fun ch s' e c x hx => by
    simp [subGone, e, hs, Rel.drops, Rel.dropsIn] at hx) hc

/-- 題名: 変数の値だけから計算する式の問い合わせは、その式の値の 1 行を返す

**A SELECT without FROM over a variable**, such as a condition of the script. That it cannot fail is `Rel.reads_variable`, where the expression cannot.

変数:
* `V` — 変数のテーブル
* `v` — 変数の値
* `e` — 変数を列 0 として読む式 -/
theorem Rel.variable_select {V : String} {v : Value} {e : Expr} (hV : db V = some [[v]])
    (h : ((Rel.project [.col 0] (.project [e] (.apply .scalar 0 (.scan V) (.values [] [[]])))).den w db ch s o.full).errs = []) :
    ((Rel.project [.col 0] (.project [e] (.apply .scalar 0 (.scan V) (.values [] [[]])))).den w db ch s o.full).rows =
      [[(e.eval w.env o.full (Row.full [v])).val]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows h
  obtain ⟨h2, r2⟩ := Rel.project_rows h1
  rw [r1, r2, (Rel.variable_rows hV h2).2]
  rfl

/-- 題名: `COUNT(*)` だけの問い合わせは 1 行を返し、その値は行の数である

変数:
* `q` — 数える行を持つ問い合わせ -/
theorem Rel.count_rows {q : Rel} (h : ((Rel.agg [] [⟨.countStar, []⟩] q).den w db ch s o.full).errs = []) :
    ((Rel.agg [] [⟨.countStar, []⟩] q).den w db ch s o.full).rows = [[some (.int (q.den w db (ch.kid 0) (s.at 0) o.full).rows.length)]] := by
  obtain ⟨-, h2, e⟩ := Rel.agg_rows h
  have h3 : (sizeDen .count ((q.den w db (ch.kid 0) (s.at 0) o.full).rows.map fun _ => ([] : Row)).length).errs = [] := h2 _ (List.mem_cons_self) _ (List.mem_cons_self)
  have h4 : (sizeDen .count ((q.den w db (ch.kid 0) (s.at 0) o.full).rows.map fun _ => ([] : Row)).length).val =
      some (.int (q.den w db (ch.kid 0) (s.at 0) o.full).rows.length) := by
    unfold sizeDen at h3 ⊢
    split at h3
    · rename_i h5; rw [ite_eq_left h5]; simp [EDen.pure]
    · cases h3
  exact e.trans (congrArg (fun v => [[v]]) h4)

/-- 題名: 正の数で割る `DIV` は、失敗しない

変数:
* `a`、`b` — 割られる数と、割る数の式。行 `r` の上で失敗せず、`b` の値は、有るなら正の数か NULL -/
theorem Expr.div_errs {env : Env} {out r : Cells} {a b : Expr} (ha : (a.eval env out r).errs = []) (hb : (b.eval env out r).errs = [])
    (ta : (a.eval env out r).ok = true → (a.eval env out r).val.HasType .int64)
    (tb : (b.eval env out r).ok = true → (b.eval env out r).val = none ∨ ∃ c, (b.eval env out r).val = some (.int c) ∧ 0 < c) :
    ((Expr.call (.lib (.number .div)) [a, b]).eval env out r).errs = [] := by
  simp only [Expr.eval, Expr.evalList, EDen.call, List.flatMap_cons, List.flatMap_nil, ha, hb, List.append_nil, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, Bool.and_true]
  generalize a.eval env out r = x at ta ⊢
  generalize b.eval env out r = y at tb ⊢
  obtain ⟨x, ox, ex⟩ := x
  obtain ⟨y, oy, ey⟩ := y
  cases ox <;> cases oy <;> try rfl
  have ok : ∃ z, Fn.app env (.lib (.number .div)) [x, y] = .ok z := by
    rcases tb rfl with rfl | ⟨c, rfl, hc⟩
    · rcases Value.int_cases (ta rfl) with rfl | ⟨m, rfl, -⟩ <;> exact ⟨none, rfl⟩
    · rcases Value.int_cases (ta rfl) with rfl | ⟨m, rfl, hm⟩
      · exact ⟨none, rfl⟩
      · have hq : InInt64 (m.tdiv c) := by
          unfold InInt64 int64Min int64Max at hm ⊢
          have h1 : (m.tdiv c).natAbs ≤ m.natAbs := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self ..
          rcases Int.le_total 0 m with h | h
          · have := Int.tdiv_nonneg h (Int.le_of_lt hc)
            omega
          · have := Int.tdiv_nonneg (a := -m) (by omega) (Int.le_of_lt hc)
            rw [Int.neg_tdiv] at this
            omega
        refine ⟨some (.int (m.tdiv c)), ?_⟩
        rw [show Fn.app env (.lib (.number .div)) [some (.int m), some (.int c)] = if c = 0 then .error .divByZero else int64? (m.tdiv c) from rfl,
          ite_eq_right (by omega)]
        simp [int64?, hq]
  obtain ⟨z, hz⟩ := ok
  simp [EDen.ofRes, hz]

end Flowtract.GoogleSql.Core
