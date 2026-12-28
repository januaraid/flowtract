import Flowtract.GoogleSql.Core.Early
import Flowtract.GoogleSql.Core.Established
import Flowtract.GoogleSql.Core.Places

/-!
# Flowtract.GoogleSql.Core.ReadSeveral — which rows several rows read, and what they read there

Said of every constructor of a plan, without a default case: a constructor added later does not compile here before somebody has said who reads its rows.

* `Rel.Once` — no row of one input is read by several rows, each together with something else.
* `Rel.shared_of` — an input for which this fails is among `Rel.sharedIn`.
* `Rel.read_again` — what several rows read at such a place: where the query is not `Rel.loose`, every other evaluation gives the same values.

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

/-- **No row of the input `i` is read by several rows, each together with something else.** Stated on the rows of the model, for each operator.

* `scan`, `values` — no input. `filter`, `distinct`, `limit` — rows of the input. `project` — one row for each. `union` — the rows of both sides.
* `join` — a row is read once for each partner: the other side has at most one row.
* `agg` — the groups together hold every row once. `window`, `call` — one row for each, with a value. A function over a group or a partition reads rows of one evaluation and nothing beside them.
* `apply` — one row for each, and the subquery does not depend on the row. A subquery that does is a query of whose rows several can read it.
* `table` — the function is given all rows, once. `recur` — an iteration reads the rows found before as a table.
* `unnest`, `rowwise` — a row can have several elements or answers: never said to be read once.

意味: 演算の入力 `i` の行を、いくつもの行が、それぞれ別のものと並べて読むことがないこと。 -/
def Rel.Once (w : World) (db : Database) (ch : Choice) (s : Site) (out : Cells) (i : Nat) : Rel → Prop
  | .scan n => ∀ t, db n = some t → ((Rel.scan n).kept w db ch s out).Perm t
  | .values ts rows => (Rel.values ts rows).kept w db ch s out = rows
  | .filter p q => ((Rel.filter p q).kept w db ch s out).Sublist (q.kept w db (ch.kid 0) (s.under p.drops) out)
  | .project es q => (Rel.project es q).kept w db ch s out = (q.kept w db (ch.kid 0) (s.at 0) out).map (rowOf (exprsOf w.env out es))
  | .join k _ _ _ l r => if i = 0 then (r.kept w db (ch.kid 1) (s.right k) out).length ≤ 1 else (l.kept w db (ch.kid 0) (s.left k) out).length ≤ 1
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

/-- 題名: 入力の行をいくつもの行が読みうる所は、どれも数えてある

その所は、その入力そのものを読む所である（`Rel.placeAt`）。同じ問い合わせを読む別の所ではない。

変数:
* `p` — 演算。例: 結合、`UNNEST`
* `R` — 演算の結果のうち、読まれる列
* `w`、`db`、`ch`、`s`、`out` — 外部の答え、テーブルの内容、エンジンの選択、計画の中の場所、外側の行
* `y` — 入力と、その番号と場所 -/
theorem Rel.shared_of {p : Rel} (R : Columns) {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} (ok : (p.den w db ch s out).ok = true) :
    ∀ y ∈ p.inputs s, ¬ p.Once w db ch s out y.2.1 → ∃ x ∈ p.sharedIn R, p.placeAt R y.2.1 = some x ∧ x.query = y.1 := by
  intro y hy h
  cases p with
  | join k wl wr on l r =>
    simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · refine ⟨⟨.join, l, fun i => R i || on.sees i, some r⟩, List.mem_append_left _ ?_, rfl, rfl⟩
      rw [ite_eq_right fun x => h ?_]
      · exact List.mem_singleton.2 rfl
      · simp only [Rel.Once, ↓reduceIte]; exact Rel.single_rows x
    · refine ⟨⟨.join, r, fun i => R (wl + i) || on.sees (wl + i), some l⟩, List.mem_append_right _ ?_, rfl, rfl⟩
      rw [ite_eq_right fun x => h ?_]
      · exact List.mem_singleton.2 rfl
      · simp only [Rel.Once, Nat.one_ne_zero, ↓reduceIte]; exact Rel.single_rows x
  | unnest e o q => rw [List.mem_singleton.1 hy]; exact ⟨_, List.mem_singleton.2 rfl, rfl, rfl⟩
  | rowwise f cs is n q => rw [List.mem_singleton.1 hy]; exact ⟨_, List.mem_singleton.2 rfl, rfl, rfl⟩
  | apply k n sub q =>
    rw [List.mem_singleton.1 hy]
    by_cases ha : sub.closed = true
    · refine (h ⟨?_, fun _ _ _ _ => Rel.den_alone ha⟩).elim
      simp only [Rel.kept, Rel.den, Den.apply] at ok ⊢
      exact append_front ok
    · exact ⟨⟨.subquery, q, sub.looks, some sub⟩, by simp [Rel.sharedIn, ha], rfl, rfl⟩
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

theorem Rel.inputs_node {p : Rel} {s : Site} : ∀ y ∈ p.inputs s, y.2.2.node = s.node := by
  intro y hy
  cases p <;> simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false] at hy
  case join | union => rcases hy with rfl | rfl <;> simp
  all_goals (subst hy; simp)

/-- 題名: いくつもの行が読む所の問い合わせは、計算し直すと別の行になりうるものでなければ、何度計算しても、読まれる列に同じ値を持つ行を返す

演算が、入力の 1 つの行を、いくつもの行に、それぞれ別のもの（結合の相手、配列の要素、サブクエリの行、関数の答え）と並べて読ませるなら（`Rel.Once` でないなら）、その入力を読む所 `x`（`Rel.placeAt`）は、`Rel.sharedIn` に、したがって `Rel.placesIn` に、数えてある。
その問い合わせが `Rel.loose` でなければ、入力のどの行 `r` についても、その問い合わせを、エンジンのほかの選択で、同じ実行の同じノードの中でもう 1 度計算した結果の中に、読まれる列の値が `r` と同じ行がある。

変数:
* `q` — 計画。例: ビューを開き、条件を下の場所に置いた、文の計画
* `R` — その結果のうち、読まれる列
* `p` — その中の演算と、その結果のうち読まれる列
* `y` — `p` の入力と、その番号と場所
* `same` — 契約が、同じ引数に同じ結果を約束する外部の相手
* `x` — `p` の、その入力を読む所
* `r` — 入力の行 -/
theorem Rel.read_again {q : Rel} {R : Columns} {p : Rel × Columns} (hp : p ∈ q.partsIn R) {D : Decls} {w : World} {db : Database} {same : Callee → Bool} (hw : w.Conforms D.contracts)
    (hs : D.SameFor same) (hdb : D.Given db) {ch : Choice} {s : Site} {o : Row} {os ts : List SqlType} (ho : CellsTyped o.full os) (ok : (p.1.den w db ch s o.full).ok = true)
    {y : Rel × Nat × Site} (hy : y ∈ p.1.inputs s) (hn : ¬ p.1.Once w db ch s o.full y.2.1) (ht : y.1.type? D os = some ts) :
    ∃ x ∈ p.1.sharedIn p.2, x ∈ q.placesIn R ∧ p.1.placeAt p.2 y.2.1 = some x ∧ x.query = y.1 ∧ (x.query.loose ⟨fun _ => false, same⟩ x.reads = false →
      (y.1.den w db (ch.kid y.2.1) y.2.2 o.full).errs = [] → ∀ r ∈ (y.1.den w db (ch.kid y.2.1) y.2.2 o.full).rows,
        ∀ ch' s', s'.node = s.node → (y.1.den w db ch' s' o.full).errs = [] →
          ∃ r' ∈ (y.1.den w db ch' s' o.full).rows, r.length = r'.length ∧ ∀ i, x.reads i = true → r[i]? = r'[i]?) := by
  obtain ⟨x, hx, ha, e⟩ := Rel.shared_of p.2 ok y hy hn
  refine ⟨x, hx, List.mem_flatMap.2 ⟨p, hp, hx⟩, ha, e, fun hl he r hr ch' s' hn' h' => ?_⟩
  exact Rel.steady_row hw hs hdb (e ▸ hl) ht ((Rel.inputs_node y hy).trans hn'.symm) ho he h' r hr

/-- 題名: 式の中のサブクエリの値は、外側の行ごとに、別々に計算し直した結果のどんな組み合わせも、許される結果に入る

外側の行 `x` ごとに選択 `c x.2` を好きに決めても、サブクエリを、どの行でもその行の選択で計算した結果を、エンジンの 1 つの選択 `ch` が、エラー無しで与える。外側の行を読まないサブクエリも同じである。
ただし、外側の行を作る問い合わせが失敗せず、選んだどの選択のサブクエリも、作られるどの行（あとで落とす行も）についても、行が無いときにも、計画のどの場所でも、失敗しないとする。

変数:
* `k`、`n`、`sub`、`q` — サブクエリの種類、外側の行の列の数、サブクエリ、外側の行を作る問い合わせ
* `w`、`db`、`s`、`o` — 外部の答え、テーブルの内容、計画の中の場所、外側の行
* `c0` — 外側の行を作るときの選択
* `c` — 外側の行の番号ごとの、サブクエリの選択
* `x`、`i`、`j` — サブクエリを計算する行と、選択の番号と、場所の番号 -/
theorem Rel.apply_again {k : SubKind} {n : Nat} {sub q : Rel} {w : World} {db : Database} {s : Site} {o : Row} (c0 : Choice) (c : Nat → Choice)
    (hq : (q.den w db c0 (s.at 0) o.full).errs = [])
    (hs : ∀ x, x ∈ (q.den w db c0 (s.at 0) o.full).reach ∨ x = absent n → ∀ i j, (Den.subVal k (sub.den w db (c i) ((s.at 1).at j) x)).errs = []) :
    ∃ ch : Choice, ((Rel.apply k n sub q).den w db ch s o.full).errs = [] ∧ ((Rel.apply k n sub q).den w db ch s o.full).rows =
      (q.den w db c0 (s.at 0) o.full).rows.zipIdx.map fun x => x.1 ++ [(Den.subVal k (sub.den w db (c x.2) ((s.at 1).at (x.2 + 1)) x.1.full)).val] :=
  let ch : Choice := .node {} fun i => match i with | 0 => c0 | i + 1 => c (i - 1)
  have h : ((Rel.apply k n sub q).den w db ch s o.full).errs = [] := by
    simp only [Rel.den, Den.apply, Den.append, Den.settle_errs, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
    refine ⟨⟨⟨hq, fun x hx => ?_⟩, fun x hx => ?_⟩, hs _ (.inr rfl) 0 0⟩
    · exact hs _ (.inl (Den.rows_reach (List.fst_mem_of_mem_zipIdx hx))) x.2 (x.2 + 1)
    · exact hs _ (.inl (Den.settle_reach_mem (List.fst_mem_of_mem_zipIdx hx))) _ _
  ⟨ch, h, (Rel.apply_rows h).2.2⟩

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
