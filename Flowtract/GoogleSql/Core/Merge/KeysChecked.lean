import Flowtract.GoogleSql.Core.Merge.Keys
/-!
# Flowtract.GoogleSql.Core.Merge.KeysChecked — what a passed check of a declared key says

`Merge.Keys` shows that rows that satisfy a declared key pass its check. Here is the other direction, on which the guarantee rests: where the check answers TRUE, the rows satisfy the key.

意味: 宣言されたキーの確認が通るなら、行がキーを守ること。
-/

namespace Flowtract.GoogleSql.Core

theorem nodup_of_few {β : Type} {f : Row → β} {t : Table} (h : ∀ r ∈ t, ∀ p : Row → Bool, (∀ r' ∈ t, p r' = true ↔ f r' = f r) → (t.filter p).length ≤ 1) :
    (t.map f).Nodup := by
  classical
  refine List.pairwise_map.2 (List.pairwise_iff_forall_sublist.2 fun {a b} hs e => ?_)
  have := h a (hs.subset List.mem_cons_self) (fun r => decide (f r = f a)) (fun _ _ => by simp)
  have l := (hs.filter fun r => decide (f r = f a)).length_le
  simp [e] at l this
  omega

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

/-- What NOT EXISTS answered TRUE says of the query below. -/
theorem Rel.askedNone_none {q : Rel} (he : ((Rel.askedNone q).den w db ch s (Row.full [])).errs = [])
    (h : ((Rel.askedNone q).den w db ch s (Row.full [])).rows = [[some (.bool true)]]) :
    ∃ ch s, (q.den w db ch s (Row.full [])).errs = [] ∧ (q.den w db ch s (Row.full [])).rows = [] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨-, h2, r2⟩ := Rel.apply_rows (o := []) h1
  have h3 := h2 ([], 0) List.mem_cons_self
  rw [r1, r2] at h
  let d := q.den w db ((ch.kid 0).kid (0 + 1 + 1)) (((s.at 0).at 1).at (0 + 1)) (Row.full [])
  have h3 : (Den.subVal .exists d).errs = [] := h3
  have h : [rowOf (exprsOf w.env (Row.full []) [.call .not [.col 0]]) [(Den.subVal .exists d).val]] = [[some (.bool true)]] := h
  refine ⟨_, _, show d.errs = [] by unfold Den.subVal at h3; split at h3 <;> exact h3, show d.rows = [] from ?_⟩
  unfold Den.subVal at h
  split at h
  · cases h
  · by_cases e : d.rows = []
    · exact e
    · rw [show d.rows.isEmpty = false by simpa using e] at h; cases h

theorem Rel.none_left {T : String} {t : Table} (hT : db T = some t) {n : Nat} {p : Expr} {sub : Rel}
    (he : ((Rel.filter p (.apply .exists n sub (.scan T))).den w db ch s (Row.full [])).errs = [])
    (h0 : ((Rel.filter p (.apply .exists n sub (.scan T))).den w db ch s (Row.full [])).rows = []) {r : Row} (hr : r ∈ t) :
    ∃ ch s, (sub.den w db ch s r.full).errs = [] ∧
      (p.eval w.env (Row.full []) (Row.full (r ++ [some (.bool !(sub.den w db ch s r.full).rows.isEmpty)]))).val.isTrue = false := by
  obtain ⟨h1, r1⟩ := Rel.filter_rows (o := []) he
  obtain ⟨-, h2, r2⟩ := Rel.apply_rows (o := []) h1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((Rel.scan_rows (w := w) (ch := (ch.kid 0).kid 0) (s := ((s.under p.drops).at 0)) hT (out := Row.full [])).mem_iff.2 hr)
  have hz := List.mem_zipIdx_iff_getElem?.2 (show _[(r, i).2]? = some (r, i).1 from hi)
  have e := h2 _ hz
  rw [r1, r2, List.filter_eq_nil_iff] at h0
  have z := h0 _ (List.mem_map_of_mem hz)
  have ee : _ = [] := (by unfold Den.subVal at e; split at e <;> exact e)
  refine ⟨_, _, ee, ?_⟩
  have g := Rel.den_good w db sub _ _ r ee
  rw [Bool.not_eq_true] at z
  simpa [Den.subVal, g] using z

theorem or_of {env : Env} {o c : Cells} {ps : List Expr} {p : Expr} (hp : p ∈ ps) (h : (p.eval env o c).is (some (.bool true)) = true) :
    ((Expr.conn true ps).eval env o c).is (some (.bool true)) = true := by
  rw [Expr.eval, Expr.evalList_eq]
  unfold EDen.conn
  rw [ite_eq_left (List.any_eq_true.2 ⟨_, List.mem_map_of_mem hp, h⟩)]
  rfl

theorem Rel.keyBroken_none {T : String} {t : Table} (hT : db T = some t) {n : Nat} {ks : List Nat} (hn : ∀ r ∈ t, r.length = n)
    (ht : ∀ r ∈ t, ∀ k ∈ ks, ∃ v, r[k]? = some v ∧ (v = none ∨ v.plain = true)) (he : ((Rel.keyBroken n ks T).den w db ch s (Row.full [])).errs = [])
    (h0 : ((Rel.keyBroken n ks T).den w db ch s (Row.full [])).rows = []) : KeyHolds ks t := by
  have not {r : Row} {v : Value} (h : ((Expr.conn false [.conn true (ks.map (fun k => .call .isNull [.col k]) ++ [.col n])]).eval w.env (Row.full []) (Row.full (r ++ [v]))).val.isTrue = false)
      {p : Expr} (hp : p ∈ ks.map (fun k => Expr.call .isNull [.col k]) ++ [.col n]) (hh : (p.eval w.env (Row.full []) (Row.full (r ++ [v]))).is (some (.bool true)) = true) : False := by
    rw [and_true.2 fun q hq => List.mem_singleton.1 hq ▸ or_of hp hh] at h; cases h
  have pl : ∀ r ∈ t, ∀ k ∈ ks, ∃ v, r[k]? = some v ∧ v.plain = true := fun r hr k hk => by
    obtain ⟨v, e, hv⟩ := ht r hr k hk
    refine ⟨v, e, hv.resolve_left ?_⟩
    rintro rfl
    obtain ⟨ch, s, -, z⟩ := Rel.none_left hT he h0 hr
    refine not z (List.mem_append_left _ (List.mem_map_of_mem hk)) ?_
    rw [Expr.eval, Expr.evalList, Expr.evalList, Expr.eval, cellAt_full ((List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e)]
    simp [EDen.pure, EDen.call, EDen.ofRes, Fn.app, EDen.is]
  refine ⟨pl, nodup_of_few fun r hr p hp => ?_⟩
  obtain ⟨ch, s, hs, z⟩ := Rel.none_left hT he h0 hr
  obtain ⟨hf, l, lp, rows⟩ := Rel.limit_rows hs
  obtain ⟨-, fr⟩ := Rel.filter_rows hf
  have empty : ((Rel.limit [] ⟨1, 1⟩ (.filter (.conn false (sameKeys ks ks)) (.scan T))).den w db ch s r.full).rows = [] := by
    refine Classical.byContradiction fun e => not z (List.mem_append_right _ (List.mem_singleton.2 rfl)) ?_
    rw [Expr.eval, cellAt_full (List.getElem?_append_right (hn r hr ▸ Nat.le_refl _) |>.trans (by rw [hn r hr, Nat.sub_self]; rfl))]
    simp [EDen.pure, EDen.is, e]
  have perm := (Rel.scan_rows (w := w) (ch := (ch.kid 0).kid 0) (s := (s.at 0).under (Expr.conn false (sameKeys ks ks)).drops) hT (out := r.full))
  rw [rows, Span.cut, List.take_eq_nil_iff, List.drop_eq_nil_iff, lp.length_eq, fr, (perm.filter _).length_eq] at empty
  refine Nat.le_trans (Nat.le_of_eq (congrArg _ (List.filter_congr fun r' hr' => ?_))) (empty.resolve_left (by simp))
  rw [Bool.eq_iff_iff, hp r' hr']
  exact ((same_keys rfl (pl r hr) fun k hk => let ⟨v, a, b⟩ := pl r' hr' k hk; ⟨v, a, .inr b⟩).symm.trans and_true.symm)

theorem Rel.refBroken_none {T P : String} {t p : Table} (hT : db T = some t) (hP : db P = some p) {n : Nat} {ks ps : List Nat} (hn : ∀ r ∈ t, r.length = n)
    (hl : ps.length = ks.length) (ht : ∀ r ∈ t, ∀ k ∈ ks, ∃ v, r[k]? = some v ∧ (v = none ∨ v.plain = true))
    (hp : ∀ r ∈ p, ∀ k ∈ ps, ∃ v, r[k]? = some v ∧ (v = none ∨ v.plain = true)) (he : ((Rel.refBroken n ks ps T P).den w db ch s (Row.full [])).errs = [])
    (h0 : ((Rel.refBroken n ks ps T P).den w db ch s (Row.full [])).rows = []) : RefHolds ks ps t p := by
  refine ⟨ht, fun r hr nn => ?_⟩
  have pl : ∀ k ∈ ks, ∃ v, r[k]? = some v ∧ v.plain = true := fun k hk => by
    obtain ⟨v, e, h⟩ := ht r hr k hk
    exact ⟨v, e, h.resolve_left fun h => nn k hk (h ▸ e)⟩
  obtain ⟨ch, s, hs, z⟩ := Rel.none_left hT he h0 hr
  obtain ⟨-, rows⟩ := Rel.filter_rows hs
  by_cases e : ((Rel.filter (.conn false (sameKeys ps ks)) (.scan P)).den w db ch s r.full).rows = []
  · refine absurd (and_true.2 fun q hq => ?_) (by rw [z]; exact Bool.false_ne_true)
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
      obtain ⟨v, a, b⟩ := pl k hk
      rw [Expr.eval, Expr.evalList, Expr.evalList, is_null ((List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a) b]
      simp [EDen.pure, EDen.call, EDen.ofRes, Fn.app, strict1, EDen.is]
    · obtain rfl := List.mem_singleton.1 hq
      rw [Expr.eval, Expr.evalList, Expr.evalList, Expr.eval, cellAt_full (List.getElem?_append_right (hn r hr ▸ Nat.le_refl _) |>.trans (by rw [hn r hr, Nat.sub_self]; rfl))]
      simp [e, EDen.pure, EDen.call, EDen.ofRes, Fn.app, strict1, EDen.is]
  · rw [rows] at e
    obtain ⟨r', hr'⟩ := List.exists_mem_of_ne_nil _ e
    obtain ⟨a, b⟩ := List.mem_filter.1 hr'
    have a := (Rel.scan_rows hP).mem_iff.1 a
    exact ⟨r', a, (same_keys hl pl (hp r' a)).1 (and_true.1 b)⟩
/-- 意味: 列が `n` 個のテーブル `T` に、列 `ks` を主キーとして破る行が無いかを尋ねる問い合わせ。 -/
def Rel.keyAsked (n : Nat) (ks : List Nat) (T : String) : Rel := .askedNone (.project ((List.range n).map .col) (.keyBroken n ks T))

/-- 意味: 列が `n` 個のテーブル `T` に、列 `ks` の値を持つ行が、テーブル `P` の列 `ps` に同じ値の行を持たないことが無いかを尋ねる問い合わせ。 -/
def Rel.refAsked (n : Nat) (ks ps : List Nat) (T P : String) : Rel := .askedNone (.project ((List.range n).map .col) (.refBroken n ks ps T P))

/-- 意味: テーブル `t` のどの行にも、列 `ks` があり、その値が NULL か、等しさが値の同一を表す型（`Value.plain`）の値であること。 -/
def KeyCells (ks : List Nat) (t : Table) : Prop := ∀ r ∈ t, ∀ k ∈ ks, ∃ v, r[k]? = some v ∧ (v = none ∨ v.plain = true)

/-- 題名: 主キーの確認が TRUE を返すなら、テーブルの行は主キーを守る

意味: 確認の問い合わせがエラー無く TRUE を返したら、どの行もキーの列に NULL を持たず、同じキーの行は 2 つ無い。

変数:
* `w` — 評価の状況
* `db` — テーブルの内容
* `ch` — エンジンの選択
* `s` — 問い合わせの中の位置
* `T` — 確かめるテーブルの名前
* `t` — その行
* `n` — 列の数
* `ks` — キーの列の位置 -/
theorem key_checked {T : String} {t : Table} (hT : db T = some t) {n : Nat} {ks : List Nat} (hn : ∀ r ∈ t, r.length = n) (ht : KeyCells ks t)
    (he : ((Rel.keyAsked n ks T).den w db ch s (Row.full [])).errs = []) (h : ((Rel.keyAsked n ks T).den w db ch s (Row.full [])).rows = [[some (.bool true)]]) :
    KeyHolds ks t := by
  obtain ⟨ch, s, e, r⟩ := Rel.askedNone_none he h
  obtain ⟨e', r'⟩ := Rel.project_rows (o := []) e
  exact Rel.keyBroken_none hT hn ht e' (List.map_eq_nil_iff.1 (r' ▸ r))

/-- 題名: 外部キーの確認が TRUE を返すなら、値のある行には、指すテーブルに同じ値の行がある

意味: 確認の問い合わせがエラー無く TRUE を返したら、キーの列のどれも NULL でないどの行にも、指すテーブルに、組になる列が同じ値の行がある。

変数:
* `w` — 評価の状況
* `db` — テーブルの内容
* `ch` — エンジンの選択
* `s` — 問い合わせの中の位置
* `T` — 確かめるテーブルの名前
* `P` — 指すテーブルの名前
* `t` — 確かめるテーブルの行
* `p` — 指すテーブルの行
* `n` — 確かめるテーブルの列の数
* `ks` — キーの列の位置
* `ps` — 指すテーブルの、組になる列の位置 -/
theorem reference_checked {T P : String} {t p : Table} (hT : db T = some t) (hP : db P = some p) {n : Nat} {ks ps : List Nat} (hn : ∀ r ∈ t, r.length = n)
    (hl : ps.length = ks.length) (ht : KeyCells ks t) (hp : KeyCells ps p) (he : ((Rel.refAsked n ks ps T P).den w db ch s (Row.full [])).errs = [])
    (h : ((Rel.refAsked n ks ps T P).den w db ch s (Row.full [])).rows = [[some (.bool true)]]) : RefHolds ks ps t p := by
  obtain ⟨ch, s, e, r⟩ := Rel.askedNone_none he h
  obtain ⟨e', r'⟩ := Rel.project_rows (o := []) e
  exact Rel.refBroken_none hT hP hn hl ht hp e' (List.map_eq_nil_iff.1 (r' ▸ r))
end
end Flowtract.GoogleSql.Core
