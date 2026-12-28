import Flowtract.GoogleSql.Core.Early
import Flowtract.GoogleSql.Core.Established
import Flowtract.GoogleSql.Core.Evaluations

/-!
# Flowtract.GoogleSql.Core.ReadSeveral — which rows several rows read, and what they read there

Said of every constructor of a plan, without a default case: a constructor added later does not compile here before somebody has said who reads its rows.

* `Rel.Once` — no row of an input is read by several rows, each together with something else.
* `Rel.shared_of` — an operator for which this fails has every input among `Rel.shared`.
* `Rel.Made` — a row of an input is a row of `Rel.base`, and values that were computed for this one row.
* `Rel.read_again` — the values several rows read: those of `Rel.base` are the same in every evaluation, the others were computed for the row that is read.

An expression needs no such statement: it is computed on one row, and no constructor of `Expr` holds a query (a subquery is the operator `Rel.apply`).
-/

namespace Flowtract.GoogleSql.Core

/-! ## A subquery that reads no row outside -/

mutual
theorem Expr.eval_alone {env : Env} {o o' c : Cells} : ∀ {e : Expr}, (e.outersAll fun _ => false) = true → e.eval env o c = e.eval env o' c
  | .col _, _ => by simp only [Expr.eval]
  | .outer _, h => by simp [Expr.outersAll] at h
  | .lit _ _, _ => by simp only [Expr.eval]
  | .call _ as, h | .safe _ as, h | .conn _ as, h => by
    simp only [Expr.outersAll] at h; simp only [Expr.eval]; rw [Expr.evalList_alone (es := as) (o' := o') h]
  | .ite q a b, h => by
    simp only [Expr.outersAll, Bool.and_eq_true] at h
    simp only [Expr.eval]; rw [Expr.eval_alone (e := q) (o' := o') h.1.1, Expr.eval_alone (e := a) (o' := o') h.1.2, Expr.eval_alone (e := b) (o' := o') h.2]
  | .ifNull a b, h => by
    simp only [Expr.outersAll, Bool.and_eq_true] at h
    simp only [Expr.eval]; rw [Expr.eval_alone (e := a) (o' := o') h.1, Expr.eval_alone (e := b) (o' := o') h.2]
theorem Expr.evalList_alone {env : Env} {o o' c : Cells} : ∀ {es : List Expr}, Expr.outersAllList (fun _ => false) es = true →
    Expr.evalList env o c es = Expr.evalList env o' c es
  | [], _ => by simp only [Expr.evalList]
  | e :: es, h => by
    simp only [Expr.outersAllList, Bool.and_eq_true] at h
    simp only [Expr.evalList]; rw [Expr.eval_alone (e := e) (o' := o') h.1, Expr.evalList_alone (es := es) (o' := o') h.2]
end

theorem exprsOf_alone {env : Env} {o o' : Cells} {es : List Expr} (h : Expr.outersAllList (fun _ => false) es = true) : exprsOf env o es = exprsOf env o' es :=
  List.map_congr_left fun e he => funext fun _ => Expr.eval_alone (Expr.outersList_iff.1 h e he)

/-- 題名: 外側の行を読まない問い合わせの結果は、外側の行によらない

変数:
* `q` — 問い合わせ。例: `SELECT ANY_VALUE(x) FROM t`
* `o`、`o'` — 外側の行 -/
theorem Rel.den_alone {w : World} {o o' : Cells} : ∀ {q : Rel} {db : Database} {ch : Choice} {s : Site}, q.closed = true →
    q.den w db ch s o = q.den w db ch s o'
  | .scan _, _, _, _, _ | .values .., _, _, _, _ => by simp only [Rel.den]
  | .filter p q, _, _, _, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true] at h
    simp only [Rel.den]; rw [show p.eval w.env o = p.eval w.env o' from funext fun _ => Expr.eval_alone h.1, Rel.den_alone (q := q) (o' := o') h.2]
  | .join _ _ _ on l r, _, _, _, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true] at h
    simp only [Rel.den]
    rw [show on.eval w.env o = on.eval w.env o' from funext fun _ => Expr.eval_alone h.1.1, Rel.den_alone (q := l) (o' := o') h.1.2, Rel.den_alone (q := r) (o' := o') h.2]
  | .project es q, _, _, _, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true] at h
    simp only [Rel.den]; rw [exprsOf_alone (o' := o') h.1, Rel.den_alone (q := q) (o' := o') h.2]
  | .call _ _ es q, _, _, _, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true] at h
    simp only [Rel.den]; rw [exprsOf_alone (o' := o') h.1, Rel.den_alone (q := q) (o' := o') h.2]
  | .limit _ _ q, _, _, _, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true] at h
    simp only [Rel.den]; rw [exprsOf_alone (o' := o') h.1, Rel.den_alone (q := q) (o' := o') h.2]
  | .unnest e _ q, _, _, _, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true] at h
    simp only [Rel.den]; rw [show e.eval w.env o = e.eval w.env o' from funext fun _ => Expr.eval_alone h.1, Rel.den_alone (q := q) (o' := o') h.2]
  | .window _ _ _ _ q, _, _, _, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true] at h
    simp only [Rel.den]
    rw [exprsOf_alone (o' := o') h.1.1.1, exprsOf_alone (o' := o') h.1.1.2, exprsOf_alone (o' := o') h.1.2, Rel.den_alone (q := q) (o' := o') h.2]
  | .agg _ aggs q, _, ch, s, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true, List.all_eq_true] at h
    have ha : aggSpec w aggs ch s o = aggSpec w aggs ch s o' :=
      List.map_congr_left fun a ha => by rw [exprsOf_alone (o' := o') (h.1.2 a.1 (List.fst_mem_of_mem_zipIdx ha))]
    simp only [Rel.den]; rw [exprsOf_alone (o' := o') h.1.1, ha, Rel.den_alone (q := q) (o' := o') h.2]
  | .union l r, _, _, _, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true] at h
    simp only [Rel.den]; rw [Rel.den_alone (q := l) (o' := o') h.1, Rel.den_alone (q := r) (o' := o') h.2]
  | .recur _ b st, _, _, _, h => by
    simp only [Rel.closed, Rel.outersAll, Bool.and_eq_true] at h
    simp only [Rel.den]; rw [Rel.den_alone (q := b) (o' := o') h.1]
    exact congrArg _ (funext fun _ => funext fun _ => Rel.den_alone (q := st) h.2)
  | .distinct q, _, _, _, h | .apply _ _ _ q, _, _, _, h | .rowwise _ _ _ _ q, _, _, _, h | .table _ _ q, _, _, _, h => by
    simp only [Rel.den]; rw [Rel.den_alone (q := q) (o' := o') h]

/-! ## Who reads a row -/

/-- **No row of an input is read by several rows, each together with something else.** Stated on the rows of the model, for each operator.

* `scan`, `values` — no input. `filter`, `distinct`, `limit` — rows of the input. `project` — one row for each. `union` — the rows of both sides.
* `agg` — the groups together hold every row once. `window`, `call` — one row for each, with a value. A function over a group or a partition reads rows of one evaluation and nothing beside them.
* `apply` — one row for each, and the subquery does not depend on the row. A subquery that does is a query of whose rows several can read it.
* `table` — the function is given all rows, once. `recur` — an iteration reads the rows found before as a table.
* `join`, `unnest`, `rowwise` — a row can have several partners, elements or answers: never said to be read once.

意味: 演算の入力の行を、いくつもの行が、それぞれ別のものと並べて読むことがないこと。 -/
def Rel.Once (w : World) (db : Database) (ch : Choice) (s : Site) (out : Cells) : Rel → Prop
  | .scan n => ∀ t, db n = some t → ((Rel.scan n).kept w db ch s out).Perm t
  | .values ts rows => (Rel.values ts rows).kept w db ch s out = rows
  | .filter p q => ((Rel.filter p q).kept w db ch s out).Sublist (q.kept w db (ch.kid 0) (s.under p.drops) out)
  | .project es q => (Rel.project es q).kept w db ch s out = (q.kept w db (ch.kid 0) (s.at 0) out).map (rowOf (exprsOf w.env out es))
  | .join _ _ _ _ _ _ => False
  | .agg keys _ q => ((Den.keptGroups (exprsOf w.env out keys) (q.kept w db (ch.kid 0) (s.at 0) out)).flatMap (·.2)).Perm (q.kept w db (ch.kid 0) (s.at 0) out)
  | .window part order f args q => (((Rel.window part order f args q).kept w db ch s out).map (·.dropLast)).Perm (q.kept w db (ch.kid 0) (s.at 0) out)
  | .unnest _ _ _ => False
  | .union l r => (Rel.union l r).kept w db ch s out = l.kept w db (ch.kid 0) (s.at 0) out ++ r.kept w db (ch.kid 1) (s.at 1) out
  | .distinct q => ((Rel.distinct q).kept w db ch s out).Sublist (q.kept w db (ch.kid 0) (s.at 0) out)
  | .limit order n q => ∃ l, l.Perm (q.kept w db (ch.kid 0) (s.at 0) out) ∧ ((Rel.limit order n q).kept w db ch s out).Sublist l
  | .apply k n sub q => ((Rel.apply k n sub q).kept w db ch s out).map (·.dropLast) = q.kept w db (ch.kid 0) (s.at 0) out ∧
      ∀ ch s c c', sub.den w db ch s c = sub.den w db ch s c'
  | .call f consts args q => ((Rel.call f consts args q).kept w db ch s out).map (·.dropLast) = q.kept w db (ch.kid 0) (s.at 0) out
  | .rowwise _ _ _ _ _ => False
  | .table f consts q => (Rel.table f consts q).kept w db ch s out = Den.outRows (tableRun w f consts ch s 0 (q.kept w db (ch.kid 0) (s.at 0) out))
  | .recur d b st => (Rel.recur d b st).den w db ch s out =
      .recur d (b.den w db (ch.kid 0) (s.at 0) out) fun i t => st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out

private theorem append_front {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part} {place : Nat → Nat} {d : Den}
    (h : (Den.append one more part place d).ok = true) : (Den.append one more part place d).rows.map (·.dropLast) = d.rows := by
  have h : (d.settle _ (part 1)).ok = true := h
  rw [Den.settle_ok, Bool.and_eq_true] at h
  show ((d.settle _ (part 1)).rows.zipIdx.map _).map _ = _
  rw [h.1, Den.settle_true, List.map_map]
  exact (List.map_congr_left fun x _ => by simp).trans (List.zipIdx_map_fst 0 d.rows)

private theorem dedup_sublist : ∀ l : List Row, l.eraseDups.Sublist l
  | [] => by simp
  | a :: l => by
    rw [List.eraseDups_cons]
    exact ((dedup_sublist _).trans List.filter_sublist).cons_cons a
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- 題名: 入力の行をいくつもの行が読みうる演算では、どの入力も、そう数えてある

変数:
* `p` — 演算。例: 結合、`UNNEST`
* `w`、`db`、`ch`、`s`、`out` — 外部の答え、テーブルの内容、エンジンの選択、計画の中の場所、外側の行 -/
theorem Rel.shared_of {p : Rel} {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} (ok : (p.den w db ch s out).ok = true)
    (h : ¬ p.Once w db ch s out) : ∀ y ∈ p.inputs s, ∃ x ∈ p.shared, x.2 = y.1 ∨ x.2 = y.1.base := by
  cases p with
  | join k wl wr on l r =>
    intro y hy
    simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨(.join, l), by simp [Rel.shared], .inl rfl⟩
    · exact ⟨(.join, r), by simp [Rel.shared], .inl rfl⟩
  | unnest e o q => intro y hy; rw [List.mem_singleton.1 hy]; exact ⟨_, List.mem_singleton.2 rfl, .inr rfl⟩
  | rowwise f cs is n q => intro y hy; rw [List.mem_singleton.1 hy]; exact ⟨_, List.mem_singleton.2 rfl, .inr rfl⟩
  | apply k n sub q =>
    intro y hy
    rw [List.mem_singleton.1 hy]
    by_cases ha : sub.closed = true
    · refine (h ⟨?_, fun _ _ _ _ => Rel.den_alone ha⟩).elim
      simp only [Rel.kept, Rel.den, Den.apply] at ok ⊢
      exact append_front ok
    · exact ⟨(.subquery, q.base), by simp [Rel.shared, ha], .inr rfl⟩
  | scan n =>
    refine (h fun t ht => ?_).elim
    simp only [Rel.kept, Rel.den, ht]
    exact Shuffle.perm _ _
  | values => exact (h rfl).elim
  | filter p q =>
    refine (h ?_).elim
    have ok : ((q.den w db (ch.kid 0) (s.under p.drops) out).settle _ _).ok = true := ok
    rw [Den.settle_ok, Bool.and_eq_true] at ok
    show (((q.den w db (ch.kid 0) (s.under p.drops) out).settle _ _).rows.filter _).Sublist _
    rw [ok.1, Den.settle_true]
    exact List.filter_sublist
  | project es q =>
    refine (h ?_).elim
    have ok : ((q.den w db (ch.kid 0) (s.at 0) out).settle _ _).ok = true := ok
    rw [Den.settle_ok, Bool.and_eq_true] at ok
    show ((q.den w db (ch.kid 0) (s.at 0) out).settle _ _).rows.map _ = _
    rw [ok.1, Den.settle_true]
  | agg keys aggs q =>
    refine (h ?_).elim
    simp only [Rel.Once, Den.keptGroups]
    split
    · simp
    · exact Den.groups_perm
  | window part order f args q =>
    refine (h ?_).elim
    have ok := (Bool.and_eq_true_iff.1 (show (((q.den w db (ch.kid 0) (s.at 0) out).settle _ _).ok && _) = true from ok)).1
    rw [Den.settle_ok, Bool.and_eq_true] at ok
    show ((List.map _ (Den.windowOf _ _ _ _ _ _ ((q.den w db (ch.kid 0) (s.at 0) out).settle _ _).rows)).map _).Perm _
    rw [ok.1, Den.settle_true, List.map_map]
    refine .trans (.of_eq (List.map_congr_left fun x _ => ?_)) Den.windowOf_perm
    simp
  | union => exact (h rfl).elim
  | distinct q => exact (h (dedup_sublist _)).elim
  | limit order n q =>
    refine (h ?_).elim
    have ok : ((q.den w db (ch.kid 0) (s.at 0) out).settle _ _).ok = true := ok
    rw [Den.settle_ok, Bool.and_eq_true] at ok
    refine ⟨_, Den.sorted_perm (rowOf (exprsOf w.env out (order.map (·.1)))) (order.map (·.2)) (ch.here.order 0) _, ?_⟩
    show (n.cut (Den.sorted _ _ _ ((q.den w db (ch.kid 0) (s.at 0) out).settle _ _).rows)).Sublist _
    rw [ok.1, Den.settle_true]
    exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  | call f consts args q =>
    refine (h ?_).elim
    simp only [Rel.Once, Rel.kept, Rel.den, Den.call] at ok ⊢
    exact append_front ok
  | table f consts q =>
    refine (h ?_).elim
    have ok := (Bool.and_eq_true_iff.1 (show ((q.den w db (ch.kid 0) (s.at 0) out).ok && _) = true from ok)).1
    show Den.outRows (if (q.den w db (ch.kid 0) (s.at 0) out).ok = true then _ else _) = _
    rw [ite_eq_left ok]
  | recur d b st => exact (h rfl).elim

/-! ## What is read there -/

/-- **How a row of a query came to be**: `b` is a row of `Rel.base`, and `r` is `b` with the values of the subqueries behind it. The value for the row number `i` is that of an
evaluation of its own: the choices `ch.kid (i + 1)` of the engine belong to this row only.

意味: `q` の行 `r` が、もとの問い合わせの行 `b` の後ろに、その行だけのために計算したサブクエリの値を足したものであること。 -/
inductive Rel.Made (w : World) (db : Database) (o : Row) : Rel → Choice → Site → Row → Row → Prop
  | base {q ch s b} : q.base = q → b ∈ (q.den w db ch s o.full).rows → Made w db o q ch s b b
  | filter {p q ch s b r} : Made w db o q (ch.kid 0) (s.under p.drops) b r → Made w db o (.filter p q) ch s b r
  | value {k n sub q ch s b r} (i : Nat) : (q.den w db (ch.kid 0) (s.at 0) o.full).rows[i]? = some r → Made w db o q (ch.kid 0) (s.at 0) b r →
      Made w db o (.apply k n sub q) ch s b (r ++ [(Den.subVal k (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) r.full)).val])

theorem Rel.made {w : World} {db : Database} {o : Row} : ∀ {q : Rel} {ch : Choice} {s : Site}, (q.den w db ch s o.full).errs = [] →
    (∃ c t, (q.base.den w db c t o.full).errs = [] ∧ ∀ r ∈ (q.den w db ch s o.full).rows, ∃ b ∈ (q.base.den w db c t o.full).rows, q.Made w db o ch s b r)
  | .filter p q, ch, s, h => by
    obtain ⟨h1, h2⟩ := Rel.filter_rows h
    obtain ⟨c, t, h3, h4⟩ := Rel.made (q := q) h1
    refine ⟨c, t, h3, fun r hr => ?_⟩
    rw [h2] at hr
    obtain ⟨b, hb, hm⟩ := h4 r (List.mem_filter.1 hr).1
    exact ⟨b, hb, .filter hm⟩
  | .apply k n sub q, ch, s, h => by
    obtain ⟨h1, -, h2⟩ := Rel.apply_rows h
    obtain ⟨c, t, h3, h4⟩ := Rel.made (q := q) h1
    refine ⟨c, t, h3, fun r hr => ?_⟩
    rw [h2] at hr
    obtain ⟨⟨r', i⟩, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨b, hb, hm⟩ := h4 r' (List.fst_mem_of_mem_zipIdx hx)
    exact ⟨b, hb, .value i (List.mem_zipIdx_iff_getElem?.1 hx) hm⟩
  | .scan _, ch, s, h | .values .., ch, s, h | .project .., ch, s, h | .join .., ch, s, h | .agg .., ch, s, h | .window .., ch, s, h | .unnest .., ch, s, h
  | .union .., ch, s, h | .distinct _, ch, s, h | .limit .., ch, s, h | .call .., ch, s, h | .rowwise .., ch, s, h | .table .., ch, s, h | .recur .., ch, s, h =>
    ⟨ch, s, h, fun r hr => ⟨r, hr, .base rfl hr⟩⟩

theorem Rel.base_type {D : Decls} {os : List SqlType} : ∀ {q : Rel} {ts : List SqlType}, q.type? D os = some ts → ∃ us, q.base.type? D os = some us
  | .filter _ q, _, h => by
    simp only [Rel.type?] at h
    split at h
    · exact Rel.base_type (q := q) ‹_›
    · cases h
  | .apply _ _ _ q, _, h => by
    simp only [Rel.type?] at h
    split at h
    · exact Rel.base_type (q := q) ‹_›
    · cases h
  | .scan _, _, h | .values .., _, h | .project .., _, h | .join .., _, h | .agg .., _, h | .window .., _, h | .unnest .., _, h
  | .union .., _, h | .distinct _, _, h | .limit .., _, h | .call .., _, h | .rowwise .., _, h | .table .., _, h | .recur .., _, h => ⟨_, h⟩

/-- 題名: 数えた所の無い計画では、いくつもの行が読む値は、何度計算しても同じ値か、読まれるその行のために計算し直した値である

演算が、入力の 1 つの行を、いくつもの行に、それぞれ別のもの（結合の相手、配列の要素、サブクエリの行、関数の答え）と並べて読ませるなら（`Rel.Once` でないなら）、読まれるどの行も、
もとの問い合わせの行 `b` と、その行だけのために計算したサブクエリの値からなる（`Rel.Made`）。`b` は、もとの問い合わせを、エンジンのほかの選択でもう 1 度計算しても、その結果の中にある。

変数:
* `q` — 計画。例: ビューを開き、条件を下の場所に置いた、文の計画
* `p` — その中の演算
* `y` — `p` の入力と、その場所
* `r` — 入力の行 -/
theorem Rel.read_again {q p : Rel} (hq : (q.crossed fun _ => false) = false) (hp : p ∈ q.parts) {D : Decls} {w : World} {db : Database} (hw : w.Conforms D.contracts)
    (hdb : D.Given db) {ch : Choice} {s : Site} {o : Row} {os ts : List SqlType} (ho : CellsTyped o.full os) (ok : (p.den w db ch s o.full).ok = true)
    (hn : ¬ p.Once w db ch s o.full) {y : Rel × Nat × Site} (hy : y ∈ p.inputs s) (ht : y.1.type? D os = some ts)
    (he : (y.1.den w db (ch.kid y.2.1) y.2.2 o.full).errs = []) :
    ∀ r ∈ (y.1.den w db (ch.kid y.2.1) y.2.2 o.full).rows, ∃ b, y.1.Made w db o (ch.kid y.2.1) y.2.2 b r ∧
      ∀ ch' s', (y.1.base.den w db ch' s' o.full).errs = [] → b ∈ (y.1.base.den w db ch' s' o.full).rows := by
  obtain ⟨x, hx, e⟩ := Rel.shared_of ok hn y hy
  have hl : (y.1.base.loose fun _ => false) = false := by
    have := Rel.crossed_parts hq p hp x hx
    rcases e with e | e
    · exact Rel.base_loose (e ▸ this)
    · exact e ▸ this
  obtain ⟨us, hu⟩ := Rel.base_type ht
  obtain ⟨c, t, h1, h2⟩ := Rel.made he
  intro r hr
  obtain ⟨b, hb, hm⟩ := h2 r hr
  exact ⟨b, hm, fun ch' s' h' => (Rel.steady_rows hw hdb _ hl hu c ch' t s' o ho h1 h').mem_iff.1 hb⟩

/-! ## What has a type reads no row that is not there -/

mutual
theorem Expr.type_outers {os ts : List SqlType} : ∀ {e : Expr} {t : SqlType}, e.type? os ts = some t → (e.outersAll fun i => decide (i < os.length)) = true
  | .col _, _, _ | .lit _ _, _, _ => rfl
  | .outer i, _, h => by
    simp only [Expr.type?] at h
    exact decide_eq_true (List.getElem?_eq_some_iff.1 h).1
  | .call _ as, _, h | .safe _ as, _, h => by
    simp only [Expr.type?] at h
    obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h
    exact Expr.types_outers (es := as) h
  | .conn _ as, _, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i h1; exact Expr.types_outers (es := as) h1
    · cases h
  | .ite c a b, _, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i h1 h2 h3
      simp only [Expr.outersAll, Expr.type_outers h1, Expr.type_outers h2, Expr.type_outers h3, Bool.and_self]
    · cases h
  | .ifNull a b, _, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i h1 h2
      simp only [Expr.outersAll, Expr.type_outers h1, Expr.type_outers h2, Bool.and_self]
    · cases h
theorem Expr.types_outers {os ts : List SqlType} : ∀ {es : List Expr} {us : List SqlType}, Expr.types? os ts es = some us →
    Expr.outersAllList (fun i => decide (i < os.length)) es = true
  | [], _, _ => rfl
  | e :: es, _, h => by
    simp only [Expr.types?] at h
    split at h
    · rename_i h1 h2
      simp only [Expr.outersAllList, Expr.type_outers h1, Expr.types_outers h2, Bool.and_self]
    · cases h
end

theorem aggTypes_outers {D : Decls} {os ts : List SqlType} : ∀ {as : List AggCall} {us : List SqlType}, aggTypes? D os ts as = some us →
    (as.all fun a => Expr.outersAllList (fun i => decide (i < os.length)) a.args) = true
  | [], _, _ => rfl
  | a :: as, _, h => by
    simp only [aggTypes?] at h
    split at h
    · rename_i h1 h2
      obtain ⟨_, h1, -⟩ := Option.bind_eq_some_iff.1 h1
      simp only [List.all_cons, Expr.types_outers h1, aggTypes_outers h2, Bool.and_self]
    · cases h

/-- 題名: 型の付く計画が読む外側の列は、外側の行に在る

変数:
* `q` — 計画
* `D`、`os`、`ts` — 宣言と、外側の行の型と、計画の行の型 -/
theorem Rel.type_outers : ∀ {q : Rel} {D : Decls} {os ts : List SqlType}, q.type? D os = some ts → (q.outersAll fun i => decide (i < os.length)) = true
  | .scan _, _, _, _, _ | .values .., _, _, _, _ => rfl
  | .filter _ q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i hp; simp only [Rel.outersAll, Expr.type_outers hp, Rel.type_outers hq, Bool.and_self]
      · cases h
    · cases h
  | .project _ q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq; simp only [Rel.outersAll, Expr.types_outers h, Rel.type_outers hq, Bool.and_self]
    · cases h
  | .join _ _ _ _ l r, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i h1 h2
      split at h
      · rename_i h3; simp only [Rel.outersAll, Expr.type_outers h3.2.2, Rel.type_outers h1, Rel.type_outers h2, Bool.and_self]
      · cases h
    · cases h
  | .agg _ _ q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i h1 h2; simp only [Rel.outersAll, Expr.types_outers h1, aggTypes_outers h2, Rel.type_outers hq, Bool.and_self]
      · cases h
    · cases h
  | .window _ _ _ _ q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i h1 h2 h3
        obtain ⟨_, h3, -⟩ := Option.bind_eq_some_iff.1 h3
        simp only [Rel.outersAll, Expr.types_outers h1, Expr.types_outers h2, Expr.types_outers h3, Rel.type_outers hq, Bool.and_self]
      · cases h
    · cases h
  | .unnest _ _ q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i he; simp only [Rel.outersAll, Expr.type_outers he, Rel.type_outers hq, Bool.and_self]
      · cases h
    · cases h
  | .union l r, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i h1 h2; simp only [Rel.outersAll, Rel.type_outers h1, Rel.type_outers h2, Bool.and_self]
    · cases h
  | .distinct q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq; exact Rel.type_outers (q := q) hq
    · cases h
  | .apply _ _ _ q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq; exact Rel.type_outers (q := q) hq
    · cases h
  | .rowwise _ _ _ _ q, _, _, _, h | .table _ _ q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq _; exact Rel.type_outers (q := q) hq
    · cases h
  | .limit _ _ q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i h1; simp only [Rel.outersAll, Expr.types_outers h1, Rel.type_outers hq, Bool.and_self]
      · cases h
    · cases h
  | .call _ _ _ q, _, _, _, h => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq _
      split at h
      · split at h
        · split at h
          · rename_i h1; simp only [Rel.outersAll, Expr.types_outers h1, Rel.type_outers hq, Bool.and_self]
          · cases h
        · cases h
      · cases h
    · cases h
  | .recur _ b st, _, _, _, h => by
    obtain ⟨h1, h2, -⟩ := Rel.type?_recur h
    simp only [Rel.outersAll, Rel.type_outers h1, Rel.type_outers h2, Bool.and_self]

/-- Putting views in their places takes no column of an outer row away. -/
theorem Rel.inline_alone {p : Nat → Bool} : ∀ (q : Rel) (m : String → Option Rel), (q.inline m).outersAll p = true → q.outersAll p = true
  | .scan _, _, _ | .values .., _, _ => rfl
  | .filter _ q, m, h | .project _ q, m, h | .unnest _ _ q, m, h | .agg _ _ q, m, h | .window _ _ _ _ q, m, h | .limit _ _ q, m, h | .call _ _ _ q, m, h => by
    simp only [Rel.outersAll, Bool.and_eq_true, Rel.inline] at h ⊢
    exact ⟨h.1, Rel.inline_alone q m h.2⟩
  | .distinct q, m, h | .apply _ _ _ q, m, h | .rowwise _ _ _ _ q, m, h | .table _ _ q, m, h => Rel.inline_alone q m h
  | .join _ _ _ _ l r, m, h => by
    simp only [Rel.outersAll, Bool.and_eq_true, Rel.inline] at h ⊢
    exact ⟨⟨h.1.1, Rel.inline_alone l m h.1.2⟩, Rel.inline_alone r m h.2⟩
  | .union l r, m, h | .recur _ l r, m, h => by
    simp only [Rel.outersAll, Bool.and_eq_true, Rel.inline] at h ⊢
    exact ⟨Rel.inline_alone l m h.1, Rel.inline_alone r _ h.2⟩

private theorem plan_closed {D : Decls} {vs : Views} {q : Rel} {ts : List SqlType} (h : (vs.plan q).type? D [] = some ts) : q.closed = true := by
  have := Rel.type_outers h
  simp only [List.length_nil, Nat.not_lt_zero, decide_false] at this
  exact Rel.inline_alone q _ this

/-- 題名: 型の付く閉包のどのノードの問い合わせも、外側の行を読まない

変数:
* `D` — 宣言
* `vs` — 前のビュー
* `nodes` — 閉包
* `q` — ノードの問い合わせ -/
theorem Closure.typed_alone : ∀ {nodes : Closure} {D : Decls} {vs : Views}, Closure.typed D vs nodes = true →
    ∀ x ∈ nodes, ∀ q, (∃ cols, x.2 = .view q cols) ∨ (∃ cols, x.2 = .result q cols) → q.closed = true
  | (n, .view r cols) :: rest, D, vs, h, x, hx, q, hq => by
    simp only [Closure.typed, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases hq with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      exact plan_closed h.1
    · exact Closure.typed_alone h.2 x hx q hq
  | (n, .result r cols) :: rest, D, vs, h, x, hx, q, hq => by
    simp only [Closure.typed, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases hq with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      exact plan_closed h.1.1
    · exact Closure.typed_alone h.2 x hx q hq

end Flowtract.GoogleSql.Core
