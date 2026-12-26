import Flowtract.GoogleSql.Core.Groups
import Flowtract.GoogleSql.Core.Lemmas
import Flowtract.GoogleSql.Core.Merge.Asserts
import Flowtract.GoogleSql.Core.Merge.Forms
import Flowtract.GoogleSql.Core.Paths
/-!
# Flowtract.GoogleSql.Core.Merge.Keys — a declared primary key as a check

BigQuery does not check a primary key and may rely on it, so that Flowtract asks it of the rows after every statement that can break it (`Tree.Scope.keyChecks`). The check is a query
for the rows that break the key, asked with NOT EXISTS. Here is what an author shows to pass it (`KeyHolds`, `Closure.Steps.primaryKey`), and that GROUP BY makes its keys unique
(`Rel.agg_nodup`).

意味: 宣言された主キーの確認を通ることの証明に使う補題。
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: テーブル `t` の列 `ks` が、主キーになること。どの行でも値があって NULL でなく、並びとして重ならない。 -/
def KeyHolds (ks : List Nat) (t : Table) : Prop :=
  (∀ r ∈ t, ∀ k ∈ ks, ∃ v, r[k]? = some v ∧ v.plain = true) ∧ (t.map fun r => ks.map (r[·]?)).Nodup

theorem KeyedAt.holds {i : Nat} {t : Table} (h : KeyedAt i t) : KeyHolds [i] t := by
  refine ⟨fun r hr j hj => List.mem_singleton.1 hj ▸ h.1 r hr, ?_⟩
  have : (t.map fun r => [i].map (r[·]?)) = (t.map (·[i]?)).map fun x => [x] := by simp
  rw [this]; exact List.pairwise_map.2 (h.2.imp fun h e => h (List.cons.inj e).1)

/-- `ps = ks` between a row and the row outside. -/
abbrev sameKeys (ps ks : List Nat) : List Expr := (ps.zip ks).map fun x => .call .eq [.col x.1, .outer x.2]

abbrev Rel.keyBroken (n : Nat) (ks : List Nat) (T : String) : Rel :=
  .filter (.conn false [.conn true (ks.map (fun k => .call .isNull [.col k]) ++ [.col n])])
    (.apply .exists n (.limit [] ⟨1, 1⟩ (.filter (.conn false (sameKeys ks ks)) (.scan T))) (.scan T))

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

theorem Rel.none_kept {T : String} {t : Table} (hT : db T = some t) {n : Nat} {p : Expr} {sub : Rel}
    (h : ∀ r ∈ t, ∀ ch s, (sub.den w db ch s r.full).errs = [] →
      (p.eval w.env (Row.full []) (Row.full (r ++ [(Den.subVal .exists (sub.den w db ch s r.full)).val]))).val.isTrue = false)
    (he : ((Rel.filter p (.apply .exists n sub (.scan T))).den w db ch s (Row.full [])).errs = []) :
    ((Rel.filter p (.apply .exists n sub (.scan T))).den w db ch s (Row.full [])).rows = [] := by
  obtain ⟨h1, r1⟩ := Rel.filter_rows (o := []) he
  obtain ⟨-, h2, r2⟩ := Rel.apply_rows (o := []) h1
  rw [r1, r2, List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have e := h2 y hy
  rw [Bool.not_eq_true]
  refine h _ ((Rel.scan_rows hT).mem_iff.1 (List.fst_mem_of_mem_zipIdx hy)) _ _ ?_
  unfold Den.subVal at e
  split at e <;> exact e

theorem eq_outer {env : Env} {r r' : Row} {i j : Nat} {u v : Value} (hi : r'[i]? = some u) (hj : r[j]? = some v) (hu : u = none ∨ u.plain = true)
    (hv : v.plain = true) : ((Expr.call .eq [.col i, .outer j]).eval env r.full r'.full).is (some (.bool true)) = true ↔ u = v := by
  have o : cellAt r.full j = .pure v := cellAt_full hj
  rcases hu with rfl | hu
  · have : (none : Value) ≠ v := by rintro rfl; simp [Value.plain] at hv
    rcases v with _ | d
    · exact absurd rfl this
    · simp [Expr.eval, Expr.evalList, cellAt_full hi, o, EDen.pure, EDen.call, EDen.ofRes, Fn.app, cmp, strict2, EDen.is]
  · rw [← equal?_plain hu hv]
    simp only [Expr.eval, Expr.evalList, cellAt_full hi, o, EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil,
      Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, show Fn.app env .eq [u, v] = equal [u, v] from rfl, equal?]
    cases equal [u, v] with
    | error e => simp [EDen.is]
    | ok x => rcases x with _ | ⟨b⟩ | _ <;> simp [EDen.is]

theorem same_keys {env : Env} {r r' : Row} : ∀ {ps ks : List Nat}, ps.length = ks.length →
    (∀ k ∈ ks, ∃ v, r[k]? = some v ∧ v.plain = true) → (∀ k ∈ ps, ∃ v, r'[k]? = some v ∧ (v = none ∨ v.plain = true)) →
    ((∀ p ∈ sameKeys ps ks, (p.eval env r.full r'.full).is (some (.bool true)) = true) ↔ ps.map (r'[·]?) = ks.map (r[·]?))
  | [], [], _, _, _ => by simp
  | p :: ps, k :: ks, hl, hr, hr' => by
    obtain ⟨v, hv, pv⟩ := hr k List.mem_cons_self
    obtain ⟨u, hu, pu⟩ := hr' p List.mem_cons_self
    simp only [sameKeys, List.zip_cons_cons, List.map_cons, List.forall_mem_cons, eq_outer hu hv pu pv, List.cons.injEq, hu, hv, Option.some.injEq]
    exact and_congr_right fun _ => same_keys (Nat.succ.inj hl) (fun x hx => hr x (List.mem_cons_of_mem _ hx)) fun x hx => hr' x (List.mem_cons_of_mem _ hx)

/-- AND and OR of conditions, TRUE. -/
theorem and_true {env : Env} {o c : Cells} {ps : List Expr} : ((Expr.conn false ps).eval env o c).val.isTrue = true ↔
    ∀ p ∈ ps, (p.eval env o c).is (some (.bool true)) = true := by
  rw [Expr.eval, Expr.evalList_eq]
  unfold EDen.conn
  constructor
  · intro h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h
    · rename_i ha; exact fun p hp => List.all_eq_true.1 ha _ (List.mem_map_of_mem hp)
    · cases h
  · intro h
    have all : ∀ d ∈ ps.map (·.eval env o c), d.is (some (.bool true)) = true := fun d hd => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd; exact h p hp
    rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_left]
    · rfl
    · exact List.all_eq_true.2 all
    all_goals
      rw [Bool.not_eq_true, List.any_eq_false]
      intro d hd
      have := all d hd
      simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at this
      simp [EDen.is, this.1, this.2]

theorem or_true {env : Env} {o c : Cells} {ps : List Expr} (h : ((Expr.conn true ps).eval env o c).val.isTrue = true) :
    ∃ p ∈ ps, (p.eval env o c).is (some (.bool true)) = true := by
  rw [Expr.eval, Expr.evalList_eq] at h
  unfold EDen.conn at h
  split at h
  · rename_i ha; obtain ⟨d, hd, e⟩ := List.any_eq_true.1 ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd; exact ⟨p, hp, e⟩
  split at h; · cases h
  split at h; · cases h
  split at h <;> cases h

theorem is_null {env : Env} {o : Cells} {r : Row} {k : Nat} {v : Value} (h : r[k]? = some v) (hv : v.plain = true) :
    (Expr.call .isNull [.col k]).eval env o r.full = .pure (some (.bool false)) := by
  rcases v with _ | d
  · simp [Value.plain] at hv
  · simp [Expr.eval, Expr.evalList, cellAt_full h, EDen.pure, EDen.call, EDen.ofRes, Fn.app]

/-- The rows of a LIMIT without an order. -/
theorem Rel.limit_rows {n : Span} {q : Rel} {o : Row} (h : ((Rel.limit [] n q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ ∃ l : Table, l.Perm (q.den w db (ch.kid 0) (s.at 0) o.full).rows ∧
      ((Rel.limit [] n q).den w db ch s o.full).rows = n.cut l := by
  simp only [Rel.den, Den.limit, Den.settle_errs, List.append_eq_nil_iff] at h ⊢
  have hr := Den.ready_of (q.den_good w db (ch.kid 0) (s.at 0) o) (fs := exprsOf w.env o.full []) (exprsOf_good w.env o []) h.1 h.2
  exact ⟨h.1, _, .trans (Den.sorted_perm _ _ _ _) (by simp only [Den.settle_rows, List.map_nil, exprsOf] at hr ⊢; rw [hr]; exact .refl _), rfl⟩

theorem at_most_one {β : Type} {f : Row → β} {p : Row → Bool} {b : β} {t : Table} (h : (t.map f).Nodup) (hp : ∀ r ∈ t, p r = true → f r = b) :
    (t.filter p).length ≤ 1 := by
  induction t with
  | nil => simp
  | cons r t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    have ih := ih h.2 fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons]
    split
    · rename_i hr
      have : t.filter p = [] := List.filter_eq_nil_iff.2 fun x hx e => h.1 (List.mem_map.2 ⟨x, hx,
        (hp x (List.mem_cons_of_mem _ hx) e).trans (hp r List.mem_cons_self hr).symm⟩)
      simp [this]
    · exact ih

theorem Rel.keyBroken_rows {T : String} {t : Table} (hT : db T = some t) {n : Nat} {ks : List Nat} (hn : ∀ r ∈ t, r.length = n) (h : KeyHolds ks t)
    (he : ((Rel.keyBroken n ks T).den w db ch s (Row.full [])).errs = []) : ((Rel.keyBroken n ks T).den w db ch s (Row.full [])).rows = [] := by
  refine Rel.none_kept hT (fun r hr ch s hs => ?_) he
  rw [Bool.eq_false_iff]
  intro hc
  have e₀ := and_true.1 hc _ (List.mem_singleton.2 rfl)
  simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at e₀
  obtain ⟨p, hp, e⟩ := or_true (by rw [e₀.2]; rfl)
  simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at e
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
    obtain ⟨v, hv, pv⟩ := h.1 r hr k hk
    generalize Den.subVal .exists _ = x at e
    have := is_null (env := w.env) (o := Row.full []) (List.getElem?_append_left (l₂ := [x.val]) (List.getElem?_eq_some_iff.1 hv).1 |>.trans hv) pv
    rw [this] at e; cases e.2
  · obtain rfl := List.mem_singleton.1 hp
    rw [Expr.eval, cellAt_full (List.getElem?_append_right (hn r hr ▸ Nat.le_refl _) |>.trans (by rw [hn r hr, Nat.sub_self]; rfl))] at e
    have e := e.2
    simp only [EDen.pure, Den.subVal] at e
    split at e
    · cases e
    simp only [Option.some.injEq, Datum.bool.injEq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at e
    refine e ?_
    obtain ⟨hf, l, lp, rows⟩ := Rel.limit_rows hs
    rw [rows, Span.cut, List.take_eq_nil_iff, List.drop_eq_nil_iff]
    obtain ⟨-, fr⟩ := Rel.filter_rows hf
    refine .inr ?_
    have perm := (Rel.scan_rows (w := w) (ch := (ch.kid 0).kid 0) (s := (s.at 0).under (Expr.conn false (sameKeys ks ks)).drops) hT (out := r.full))
    rw [lp.length_eq, fr, ((perm.filter _).length_eq)]
    refine at_most_one h.2 (b := ks.map (r[·]?)) fun r' hr' e => ?_
    exact (same_keys rfl (h.1 r hr) fun k hk => let ⟨v, a, b⟩ := h.1 r' hr' k hk; ⟨v, a, .inr b⟩).1 (and_true.1 e)

theorem Rel.keyBroken_risks {D : Decls} {T : String} {n : Nat} {ks : List Nat} {c : Cells}
    (quiet : (Rel.apply .exists n (.filter (.conn false (sameKeys ks ks)) (.scan T)) (.scan T)).quiet = true)
    (still : (Expr.conn false [.conn true (ks.map (fun k => .call .isNull [.col k]) ++ [.col n])]).static = true) :
    (Rel.keyBroken n ks T).Risks D w db ch s c := by
  simp only [Rel.quiet, Bool.true_and, Bool.and_true, decide_true, Bool.true_or] at quiet
  have sub : ∀ ch s c, (Rel.limit [] ⟨1, 1⟩ (.filter (.conn false (sameKeys ks ks)) (.scan T))).Risks D w db ch s c :=
    fun ch s c => ⟨Rel.quiet_risks _ (by simpa [Rel.quiet] using quiet) _ _ _, nofun⟩
  exact ⟨⟨trivial, sub _ _ _, nofun, fun _ _ _ => ⟨sub _ _ _, nofun⟩⟩, exprsSafe_static (by simpa using still)⟩

/-- NOT EXISTS over a query whose rows, if it has no error, are none. -/
theorem Rel.askedNone_true {q : Rel} (h : ∀ ch s, (q.den w db ch s (Row.full [])).errs = [] → (q.den w db ch s (Row.full [])).rows = [])
    (hn : ((Rel.askedNone q).den w db ch s (Row.full [])).errs = []) :
    ((Rel.askedNone q).den w db ch s (Row.full [])).rows = [[some (.bool true)]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) hn
  obtain ⟨-, h2, r2⟩ := Rel.apply_rows (o := []) h1
  rw [r1, r2]
  have h3 := h2 ([], 0) List.mem_cons_self
  have : (Den.subVal .exists (q.den w db ((ch.kid 0).kid (0 + 1 + 1)) (((s.at 0).at 1).at (0 + 1)) (Row.full []))).val = some (.bool false) := by
    unfold Den.subVal at h3 ⊢
    split
    · rename_i hk
      simp only [hk, ↓reduceIte] at h3
      have := q.den_good w db ((ch.kid 0).kid (0 + 1 + 1)) (((s.at 0).at 1).at (0 + 1)) [] h3
      exact absurd this (by simpa using hk)
    · rename_i hk
      simpa [hk] using h _ _ (by split at h3 <;> exact h3)
  exact congrArg (fun v => [rowOf (exprsOf w.env (Row.full []) [.call .not [.col 0]]) [v]]) this
end

theorem cols_still (n : Nat) : ∀ e ∈ (List.range n).map Expr.col, e.static = true := by simp [Expr.static]

theorem Rel.kept_none {w : World} {db : Database} {ch : Choice} {s : Site} {es : List Expr} {q : Rel} {o : Row}
    (h : ∀ ch s, (q.den w db ch s o.full).errs = [] → (q.den w db ch s o.full).rows = [])
    (he : ((Rel.project es q).den w db ch s o.full).errs = []) : ((Rel.project es q).den w db ch s o.full).rows = [] := by
  obtain ⟨h1, e⟩ := Rel.project_rows he
  rw [e, h _ _ h1]; rfl

/-- **A check of a declared key**: the two nodes of it, passed where the rows satisfy the key. -/
theorem Closure.Steps.checked {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {H N : String} {q₁ q₂ q : Rel} {c₁ c₂ : List SqlType}
    {rest : Closure} {db : Database} (risks : ∀ ch s c, q.Risks D (E.at H) db ch s c)
    (none : ∀ ch s, (q.den (E.at H) db ch s (Row.full [])).errs = [] → (q.den (E.at H) db ch s (Row.full [])).rows = [])
    (next : ∀ t, Closure.Steps E inv ((D.set H c₁).set N c₂) vs rest ((db.set H [[some (.bool true)]]).set N t))
    (h₁ : (vs.plan q₁).push [] = .askedNone q := by rfl) (h₂ : (vs.plan q₂).push [] = .holds H := by rfl) :
    Closure.Steps E inv D vs ((H, .table q₁ c₁) :: (N, .table q₂ c₂) :: rest) db := by
  refine Closure.Steps.table (.askedNone q) (fun ch => ⟨Rel.askedNone_risks risks, fun he t ht => ?_⟩) h₁
  obtain rfl : t = [[some (.bool true)]] := List.perm_singleton.1 ((Rel.askedNone_true none he) ▸ ht).symm
  exact Closure.Steps.table (.holds H) (fun ch => ⟨Rel.holds_risks (by simp [Database.set]), fun _ t _ => next t⟩) h₂

/-- **The check of a declared primary key is passed** where the columns `ks` of the table `T` are a key. `n`: the number of columns of the table. -/
theorem Closure.Steps.primaryKey {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {H N : String} {q₁ q₂ : Rel} {c₁ c₂ : List SqlType}
    {rest : Closure} {db : Database} (T : String) (n : Nat) (ks : List Nat) {t : Table} (hT : db T = some t) (hn : ∀ r ∈ t, r.length = n) (h : KeyHolds ks t)
    (next : ∀ t, Closure.Steps E inv ((D.set H c₁).set N c₂) vs rest ((db.set H [[some (.bool true)]]).set N t))
    (quiet : (Rel.apply .exists n (.filter (.conn false (sameKeys ks ks)) (.scan T)) (.scan T)).quiet = true := by decide)
    (still : (Expr.conn false [.conn true (ks.map (fun k => .call .isNull [.col k]) ++ [.col n])]).static = true := by decide)
    (h₁ : (vs.plan q₁).push [] = .askedNone (.project ((List.range n).map .col) (.keyBroken n ks T)) := by rfl) (h₂ : (vs.plan q₂).push [] = .holds H := by rfl) :
    Closure.Steps E inv D vs ((H, .table q₁ c₁) :: (N, .table q₂ c₂) :: rest) db :=
  .checked (q := .project ((List.range n).map .col) (.keyBroken n ks T)) (fun _ _ _ => ⟨Rel.keyBroken_risks quiet still, exprsSafe_static (List.all_eq_true.2 (cols_still n))⟩) (fun _ _ => Rel.kept_none (o := []) fun _ _ => Rel.keyBroken_rows hT hn h) next h₁ h₂


variable {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row}

/-- **GROUP BY makes its keys unique.** -/
theorem Rel.agg_nodup {keys : List Expr} {aggs : List AggCall} {q : Rel} (hne : keys ≠ [])
    (h : ((Rel.agg keys aggs q).den w db ch s o.full).errs = []) :
    (((Rel.agg keys aggs q).den w db ch s o.full).rows.map (·.take keys.length)).Nodup ∧
    (∀ r ∈ ((Rel.agg keys aggs q).den w db ch s o.full).rows, ∃ r' ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows,
      r.take keys.length = rowOf (exprsOf w.env o.full keys) r') ∧
    (∀ r' ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∃ r ∈ ((Rel.agg keys aggs q).den w db ch s o.full).rows,
      r.take keys.length = rowOf (exprsOf w.env o.full keys) r') ∧
    ∀ r ∈ ((Rel.agg keys aggs q).den w db ch s o.full).rows, r.length = keys.length + aggs.length := by
  obtain ⟨-, -, e⟩ := Rel.agg_rows h
  have hk : Den.keptGroups (exprsOf w.env o.full keys) (q.den w db (ch.kid 0) (s.at 0) o.full).rows =
      Den.groups (rowOf (exprsOf w.env o.full keys)) (q.den w db (ch.kid 0) (s.at 0) o.full).rows := by
    cases keys with
    | nil => exact absurd rfl hne
    | cons k ks => simp [Den.keptGroups, exprsOf]
  rw [hk] at e
  have len : ∀ x ∈ Den.groups (rowOf (exprsOf w.env o.full keys)) (q.den w db (ch.kid 0) (s.at 0) o.full).rows, x.1.length = keys.length := by
    intro x hx
    obtain ⟨⟨r, -, h⟩, -⟩ := Den.mem_groups hx
    rw [← h]; simp [rowOf, exprsOf]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_map, List.map_congr_left (g := fun x => x.1.1) fun x hx => by
      have := len x.1 (List.fst_mem_of_mem_zipIdx hx)
      simp [← this], show (fun x : (Row × List Row) × Nat => x.1.1) = Prod.fst ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]
    simpa [Den.groups, List.map_map, Function.comp_def] using Den.keysOf_nodup
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    have hx := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨⟨r', h1, h2⟩, -⟩ := Den.mem_groups hx
    exact ⟨r', h1, by rw [h2, ← len _ hx]; simp⟩
  · intro r' hr'
    have hx : (rowOf (exprsOf w.env o.full keys) r', Den.groupOf (rowOf (exprsOf w.env o.full keys)) (q.den w db (ch.kid 0) (s.at 0) o.full).rows (rowOf (exprsOf w.env o.full keys) r')) ∈
        Den.groups (rowOf (exprsOf w.env o.full keys)) (q.den w db (ch.kid 0) (s.at 0) o.full).rows := List.mem_map.2 ⟨_, Den.mem_keysOf.2 ⟨r', hr', rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    have hz := List.mem_zipIdx_iff_getElem?.2 (show _[(_, i).2]? = some (_, i).1 from hi)
    exact ⟨_, List.mem_map_of_mem hz, by simp [rowOf, exprsOf]⟩
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    simp [len _ (List.fst_mem_of_mem_zipIdx hx), Den.AggSpec.kept, aggSpec]

theorem range_cells : ∀ (n : Nat) (r : Row), n ≤ r.length → (List.range n).map (r[·]?) = (r.take n).map some := by
  intro n r h
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < n
  · simp [hi, Nat.lt_of_lt_of_le hi h]
  · simp [hi]; omega

/-- The distinctness of the first `n` cells, as the check of a key asks it. -/
theorem nodup_range {n : Nat} {t : Table} (hl : ∀ r ∈ t, n ≤ r.length) (h : (t.map (·.take n)).Nodup) :
    (t.map fun r => (List.range n).map (r[·]?)).Nodup := by
  rw [List.map_congr_left fun r hr => range_cells n r (hl r hr), show (fun r : Row => (r.take n).map some) = (List.map some) ∘ (·.take n) from rfl, ← List.map_map]
  exact h.map _ fun a b ne e => ne (List.map_inj_right (fun _ _ e => Option.some.inj e) |>.1 e)
end Flowtract.GoogleSql.Core
