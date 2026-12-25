import Flowtract.GoogleSql.Core.Merge.Forms

/-!
# Flowtract.GoogleSql.Core.Merge.Newest — reading only what is newer than the table

`WHERE t > (SELECT MAX(t) FROM the table)` is the usual condition of an incremental query. `Rel.newer_rows` says what it gives: a row that passes
has a time, and no row of the table has the same one. If the table is empty, or none of its rows has a time, MAX is NULL and **no row passes**.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: `<` が MAX の選び方と同じ順序で比べる型の、NULL でない値。整数、日付と時刻、NUMERIC、BIGNUMERIC、文字列。 -/
def Value.ordered : Value → Bool
  | some (.int _) | some (.date _) | some (.timestamp _) | some (.numeric _) | some (.bignumeric _) | some (.time _) | some (.datetime _)
  | some (.str _) => true
  | _ => false

theorem not_le_of_lt {m v : Value} (hv : v.ordered = true) (h : (cmp ltD [m, v]).toOption = some (some (.bool true))) : v.le m = false := by
  rcases v with _ | v
  · simp [Value.ordered] at hv
  rcases m with _ | m
  · simp [cmp, strict2, Except.toOption] at h
  cases v <;> simp only [Value.ordered, Bool.false_eq_true] at hv <;> cases m <;> simp [cmp, strict2, ltD, Except.toOption] at h <;>
    first
      | (simp only [Value.le, Value.key]; simp; exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩)
      | (simp only [Value.le, Value.key]; simp; exact decide_eq_false (Std.not_le.2 h))

/-- The value of MAX is as great as every value there is. -/
theorem le_extreme {vs : List Value} {v : Value} (hv : v ∈ vs) (hn : v.isSome = true) : v.le (extreme (fun a b => b.le a) vs) = true := by
  have hm : v ∈ sortBy (fun a b : Value => b.le a) (nonNull vs) := (sortBy_perm _ _).mem_iff.2 (List.mem_filter.2 ⟨hv, hn⟩)
  have hs := sortBy_sorted (le := fun a b : Value => b.le a) (fun _ => True) (fun a b => Value.le_total b a)
    (fun a b c _ _ _ h h' => Value.le_trans h' h) (l := nonNull vs) fun _ _ => trivial
  unfold extreme
  generalize sortBy (fun a b : Value => b.le a) (nonNull vs) = l at hm hs
  cases l with
  | nil => cases hm
  | cons x l =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact (Value.le_total v v).elim id id
    · exact (List.pairwise_cons.1 hs).1 v hm

/-- The subquery `SELECT MAX(column k) FROM T` has one row, whose value is as great as every value of the column. -/
theorem Rel.newest_val {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {T : String} {old : Table} {k : Nat} (hT : db T = some old)
    (h : (Den.subVal .scalar ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db ch s o.full)).errs = []) {v : Value}
    (hv : ∃ a ∈ old, a[k]? = some v) (hn : v.isSome = true) :
    v.le (Den.subVal .scalar ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db ch s o.full)).val = true := by
  have he := subVal_errs h
  have hok := Rel.den_good w db (.agg [] [⟨.max, [.col k]⟩] (.scan T)) ch s o he
  obtain ⟨-, -, r⟩ := Rel.agg_rows he
  have hr := Rel.scan_rows (w := w) (ch := ch.kid 0) (s := s.at 0) (out := o.full) hT
  obtain ⟨a, ha, hk⟩ := hv
  have hv : ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db ch s o.full).rows = [[extreme (fun a b => b.le a) (firstCol ((ch.here.order 0).run
      (((Rel.scan T).den w db (ch.kid 0) (s.at 0) o.full).rows.map (rowOf (exprsOf w.env o.full [.col k])))))]] := by
    rw [r]; rfl
  rw [Den.subVal, hok, hv]
  refine le_extreme ?_ hn
  refine List.mem_map.2 ⟨[v], ((ch.here.order 0).perm _).mem_iff.2 (List.mem_map.2 ⟨a, hr.mem_iff.2 ha, ?_⟩), rfl⟩
  simp [rowOf, exprsOf, Expr.eval, cellAt_full hk, EDen.pure]

/-- 題名: 「テーブルの最大値より新しい」行だけを読む問い合わせの行には値があり、その値はテーブルのどの行にも無い

変数:
* `T`、`old` — 更新するテーブルと、その前の行
* `q`、`n` — 読む元の問い合わせと、その列の数
* `c`、`k` — 比べる列の位置。`c` は読む元、`k` はテーブル -/
theorem Rel.newer_rows {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {T : String} {old : Table} {q : Rel} {n c k : Nat}
    (hT : db T = some old)
    (h : ((Rel.filter (.conn false [.call .lt [.col n, .col c]]) (.apply .scalar n (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q)).den w db ch s o.full).errs = [])
    (wid : ∀ r ∈ (q.den w db ((ch.kid 0).kid 0) ((s.under (Expr.conn false [.call .lt [.col n, .col c]]).drops).at 0) o.full).rows, r.length = n ∧ ∀ v, r[c]? = some v → v.isSome = true → v.ordered = true)
    (hc : c < n) : ∀ r ∈ ((Rel.filter (.conn false [.call .lt [.col n, .col c]])
        (.apply .scalar n (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q)).den w db ch s o.full).rows,
      ∃ r' ∈ (q.den w db ((ch.kid 0).kid 0) ((s.under (Expr.conn false [.call .lt [.col n, .col c]]).drops).at 0) o.full).rows, (∃ m, r = r' ++ [m]) ∧ r'[c]? ≠ some none ∧ ∀ a ∈ old, a[k]? ≠ r'[c]? := by
  intro r hr
  obtain ⟨h1, r1⟩ := Rel.filter_rows h
  obtain ⟨-, h2, r2⟩ := Rel.apply_rows h1
  rw [r1, r2] at hr
  obtain ⟨hr, ht⟩ := List.mem_filter.1 hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  have hm := List.fst_mem_of_mem_zipIdx hx
  obtain ⟨hw, ho⟩ := wid x.1 hm
  have he := h2 x hx
  have hv := fun v => Rel.newest_val (v := v) hT he
  revert ht hv
  generalize (Den.subVal .scalar _).val = m
  intro ht hv
  obtain ⟨v, hc'⟩ : ∃ v, x.1[c]? = some v := ⟨_, List.getElem?_eq_getElem (hw ▸ hc)⟩
  have e1 : (x.1 ++ [m])[n]? = some m := by simp [← hw]
  have e2 : (x.1 ++ [m])[c]? = some v := by rw [List.getElem?_append_left (hw ▸ hc), hc']
  have lt : (cmp ltD [m, v]).toOption = some (some (.bool true)) := by
    revert ht
    simp only [Expr.eval, Expr.evalList, cellAt_full e1, cellAt_full e2, EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil,
      Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, show Fn.app w.env .lt [m, v] = cmp ltD [m, v] from rfl]
    cases cmp ltD [m, v] with
    | error e => simp [EDen.conn, EDen.is, Value.isTrue]
    | ok y => rcases y with _ | ⟨_ | _⟩ | _ <;> simp [EDen.conn, EDen.is, Value.isTrue, Except.toOption]
  have some' : v.isSome = true := by
    rcases v with _ | v
    · rcases m with _ | m <;> simp [cmp, strict2, Except.toOption] at lt
    · rfl
  refine ⟨x.1, hm, ⟨m, rfl⟩, fun e => (by rw [hc'] at e; cases e; cases some'), fun a ha e => ?_⟩
  have := hv v ⟨a, ha, e.trans hc'⟩ some'
  rw [not_le_of_lt (ho v hc' some') lt] at this
  cases this

end Flowtract.GoogleSql.Core
