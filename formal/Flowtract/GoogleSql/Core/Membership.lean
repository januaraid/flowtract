import Flowtract.GoogleSql.Core.Compare
import Flowtract.GoogleSql.Core.Merge.Forms
/-!
# Flowtract.GoogleSql.Core.Membership — the rows that `NOT IN` and `NOT EXISTS` keep

* `Rel.apply_exists` — the value of `EXISTS (…)` beside each row, as in `WHERE NOT EXISTS (SELECT 1 FROM t WHERE t.id = s.id)`;
* `Rel.apply_in` — the value of `x IN (SELECT …)` beside each row, as in `WHERE id NOT IN (SELECT id FROM t)`.

Both are what an INSERT needs that adds only the rows whose key the table does not have yet (`keyed_append`). Neither form excludes a NULL key by itself, and neither makes the
added keys differ among themselves.

意味: `NOT IN` と `NOT EXISTS` の条件が残す行について述べる補題。
-/

namespace Flowtract.GoogleSql.Core

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row}

/-- 題名: `EXISTS (…)` の列は、行ごとに計算したサブクエリに、行があるかどうかである

`WHERE NOT EXISTS (…)` が残す行では、サブクエリに行が無い。条件が `t.id = s.id` なら、`s.id` が NULL の行もいつも残る。

変数:
* `q` — 行を持つ問い合わせ
* `sub` — 行ごとに計算するサブクエリ。外側の行を読める
* `h` — 計算が失敗しないこと
* `x` — 結果の行。`q` の行 `r` の末尾に、EXISTS の値を足したもの -/
theorem Rel.apply_exists {n : Nat} {sub q : Rel} (h : ((Rel.apply .exists n sub q).den w db ch s o.full).errs = []) {x : Row}
    (hx : x ∈ ((Rel.apply .exists n sub q).den w db ch s o.full).rows) :
    ∃ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∃ ch' s', (sub.den w db ch' s' r.full).errs = [] ∧
      x = r ++ [some (.bool !(sub.den w db ch' s' r.full).rows.isEmpty)] := by
  obtain ⟨-, h2, r2⟩ := Rel.apply_rows h
  rw [r2] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have h3 := h2 y hy
  have he : (sub.den w db (ch.kid (y.2 + 1 + 1)) ((s.at 1).at (y.2 + 1)) y.1.full).errs = [] := by
    unfold Den.subVal at h3; split at h3 <;> exact h3
  refine ⟨_, List.fst_mem_of_mem_zipIdx hy, _, _, he, ?_⟩
  have hg := sub.den_good w db (ch.kid (y.2 + 1 + 1)) ((s.at 1).at (y.2 + 1)) y.1 he
  unfold Den.subVal; rw [hg]; rfl

/-- The value of a comparison with a cell outside that can be compared. -/
private theorem Expr.eq_bool {env : Env} {r : Row} {c : Cells} {m i : Nat} {u : Value} (hu : r[m]? = some u) (pu : u.plain = true) :
    ((Expr.call .eq [.outer m, .col i]).eval env r.full c).val = none ∨ ∃ b, ((Expr.call .eq [.outer m, .col i]).eval env r.full c).val = some (.bool b) := by
  have hc : cellAt r.full m = .pure u := cellAt_full hu
  simp only [Expr.eval, Expr.evalList, hc]
  generalize cellAt c i = d
  unfold EDen.call EDen.ofRes
  split
  · split
    · rename_i v e
      rcases u with _ | u
      · cases pu
      · simp only [EDen.pure, List.map_cons, List.map_nil] at e
        generalize d.val = x at e
        cases u <;> first | cases pu | skip
        all_goals
          rcases x with _ | x
          · cases e; exact .inl rfl
          · revert e
            simp only [Fn.app, cmp, strict2]
            intro e
            split at e <;> cases e
            exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- 意味: `x IN (SELECT …)` の値を求める計画。`x` は、外側の行の `m` 番目の値で、`q` は、SELECT の問い合わせ。 -/
abbrev Rel.asksIn (m : Nat) (q : Rel) : Rel :=
  .project [.ite (.col 0) (.lit .bool (some (.bool true))) (.ite (.col 1) (.lit .bool none) (.lit .bool (some (.bool false))))]
    (.agg [] [⟨.max, [.call .eq [.outer m, .col 0]]⟩, ⟨.max, [.call .isNull [.call .eq [.outer m, .col 0]]]⟩] q)

/-- 題名: `x IN (SELECT …)` の列が TRUE でない行の `x` は、サブクエリのどの行の値とも違う

`WHERE x NOT IN (SELECT …)` が残す行について使う。`x` が NULL の行については何も言わない。

変数:
* `q` — 行を持つ問い合わせ
* `sub` — `IN` の中の問い合わせ
* `m` — `r` の中の `x` の位置。変換は、`x` の写しを元の行の末尾に足してから `IN` を計算するので、ソースの列 `id` の位置ではなく、足した写しの位置である
* `h` — 計算が失敗しないこと
* `z` — 結果の行。`q` の行 `r` の末尾に、`IN` の値 `v` を足したもの
* `u` — `x` の値。`=` が値の一致と同じ意味になるもの（`Value.plain`）に限る -/
theorem Rel.apply_in {n m : Nat} {sub q : Rel} (h : ((Rel.apply .scalar n (Rel.asksIn m sub) q).den w db ch s o.full).errs = []) {z : Row}
    (hz : z ∈ ((Rel.apply .scalar n (Rel.asksIn m sub) q).den w db ch s o.full).rows) :
    ∃ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∃ ch' s' v, (sub.den w db ch' s' r.full).errs = [] ∧ z = r ++ [v] ∧
      (v ≠ some (.bool true) → ∀ u, r[m]? = some u → u.plain = true → ∀ y ∈ (sub.den w db ch' s' r.full).rows, y[0]? ≠ some u) := by
  obtain ⟨-, h2, r2⟩ := Rel.apply_rows h
  rw [r2] at hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  have h3 := h2 x hx
  refine ⟨_, List.fst_mem_of_mem_zipIdx hx, ?_⟩
  dsimp only at h3 ⊢
  generalize ch.kid (x.2 + 1 + 1) = ch at h3 ⊢
  generalize (s.at 1).at (x.2 + 1) = s at h3 ⊢
  generalize x.1 = r at h3 ⊢
  have he : ((Rel.asksIn m sub).den w db ch s r.full).errs = [] := by
    unfold Den.subVal at h3
    split at h3
    · exact h3
    · dsimp only at h3; split at h3
      · exact h3
      · exact h3
      · simp at h3
  obtain ⟨h4, r4⟩ := Rel.project_rows he
  obtain ⟨h5, -, r5⟩ := Rel.agg_rows h4
  refine ⟨_, _, _, h5, rfl, fun hv u hu pu y hy e => hv ?_⟩
  obtain ⟨x, hx, one⟩ : ∃ x, x ∈ ((Rel.agg [] [⟨.max, [.call .eq [.outer m, .col 0]]⟩, ⟨.max, [.call .isNull [.call .eq [.outer m, .col 0]]]⟩] sub).den w db (ch.kid 0) (s.at 0) r.full).rows ∧
      ((Rel.agg [] [⟨.max, [.call .eq [.outer m, .col 0]]⟩, ⟨.max, [.call .isNull [.call .eq [.outer m, .col 0]]]⟩] sub).den w db (ch.kid 0) (s.at 0) r.full).rows = [x] := by
    rw [r5]; exact ⟨_, List.mem_cons_self, rfl⟩
  obtain ⟨v, hv, from_, top⟩ := Rel.agg_max (m := 0) h4 rfl hx
  have yes : ((Expr.call .eq [.outer m, .col 0]).eval w.env r.full y.full).val = some (.bool true) := by
    have hc : cellAt r.full m = .pure u := cellAt_full hu
    have := (equal?_plain pu pu).2 rfl
    unfold equal? at this
    split at this
    · rename_i b hb
      cases this
      simp [Expr.eval, Expr.evalList, hc, cellAt_full e, EDen.pure, EDen.call, EDen.ofRes, show Fn.app w.env .eq [u, u] = equal [u, u] from rfl, hb]
    · cases this
  have le := top y hy rfl (by rw [yes]; nofun)
  rw [yes] at le
  obtain rfl : v = some (.bool true) := by
    rcases from_ with rfl | ⟨z, -, -, rfl⟩
    · revert le; decide
    · revert le
      rcases Expr.eq_bool hu pu (c := z.full) (env := w.env) with e | ⟨_ | _, e⟩ <;> rw [e]
      · decide
      · decide
      · exact fun _ => rfl
  match x, hv with
  | some (.bool true) :: t, _ =>
    have rows := r4.trans (congrArg (List.map _) one)
    unfold Den.subVal
    rw [Rel.den_good w db (.asksIn m sub) ch s r he, rows]
    rfl
end

end Flowtract.GoogleSql.Core
