import Flowtract.GoogleSql.Core.Check
import Flowtract.GoogleSql.Core.Push

/-!
# Flowtract.GoogleSql.Core.Handed — which rows an aggregate and an operator hand on

Said of every constructor, without a default case: a constructor added later does not compile here before somebody has said which rows it hands on.

* `AggFn.handed`, `WinFn.handed` — the argument rows on which the function of a call is computed: all rows of the group, or those `DISTINCT`, `HAVING MAX`, `HAVING MIN`, `IGNORE NULLS` and `LIMIT` leave, or those of the frame.
  `AggFn.run_handed`: the value in the model is that of the function on these rows.
* `Rel.Keeps` — the operator hands on everything its inputs give: every row, every pair of rows, every value.

An expression needs no such statement: it is computed on one row and no constructor of `Expr` reads another one (a subquery is the operator `Rel.apply`). So the argument rows of a call are the rows of the input, one for one.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Calls -/

/-- 意味: 指定（DISTINCT、HAVING MAX など）を外した集約関数。 -/
def AggFn.plain : AggFn → AggFn
  | .of _ a => a.plain
  | .countStar => .countStar
  | .count => .count
  | .countDistinct => .countDistinct
  | .sum => .sum
  | .min => .min
  | .max => .max
  | .anyValue => .anyValue
  | .arrayAgg => .arrayAgg
  | .arrayAggBy l ds => .arrayAggBy l ds
  | .stringAgg s l ds => .stringAgg s l ds
  | .ext f cs => .ext f cs
  | .lib f => .lib f

/-- 意味: 集約関数の呼び出しで、グループの引数の行 `rows` のうち、指定を適用した後に、関数そのものが計算に使う行。`v` は、`ANY_VALUE` の `HAVING` の 2 つの読み方のどちらか（`AggFn.given`）。 -/
def AggFn.handed (v : Value) : AggFn → List Row → List Row
  | .of m a, rows => a.handed v (m.apply (a.given m v rows))
  | .countStar, rows | .count, rows | .countDistinct, rows | .sum, rows | .min, rows | .max, rows | .anyValue, rows | .arrayAgg, rows
  | .arrayAggBy _ _, rows | .stringAgg _ _ _, rows | .ext _ _, rows | .lib _, rows => rows

theorem AggFn.run_handed_still {w : World} {s : Site} {o : Shuffle Row} : ∀ {a : AggFn} {rows : List Row}, a.external = false →
    (a.run w s o.still rows).val = (a.plain.run w s o.still (a.handed (o.free []) rows)).val ∧
      (a.run w s o.still rows).ok = (a.plain.run w s o.still (a.handed (o.free []) rows)).ok
  | .of m a, rows, h => by
    simp only [AggFn.external] at h
    simp only [AggFn.run, h, Bool.false_eq_true, ↓reduceIte, AggFn.plain, AggFn.handed, Shuffle.still_run, Shuffle.still_free]
    exact AggFn.run_handed_still (a := a) h
  | .countStar, _, _ | .count, _, _ | .countDistinct, _, _ | .sum, _, _ | .min, _, _ | .max, _, _ | .anyValue, _, _ | .arrayAgg, _, _
  | .arrayAggBy _ _, _, _ | .stringAgg _ _ _, _, _ | .lib _, _, _ => ⟨rfl, rfl⟩

/-- 題名: 集約の呼び出しの値は、指定を適用した後の行の上での、指定の無い関数の値である

変数:
* `a` — 契約による外部の関数でない集約関数。例: `SUM(DISTINCT v)`
* `rows` — グループの引数の行
* `ord` — エンジンの選ぶ、行の順序 -/
theorem AggFn.run_handed {w : World} {s : Site} {ord : Shuffle Row} {a : AggFn} {rows : List Row} (h : a.external = false) :
    ∃ rows' ord', rows'.Perm rows ∧ (a.run w s ord rows).val = (a.plain.run w s ord' (a.handed (ord.free []) rows')).val := by
  cases a with
  | of m a =>
    simp only [AggFn.external] at h
    refine ⟨ord.run rows, ord.still, ord.perm rows, ?_⟩
    simp only [AggFn.run, h, Bool.false_eq_true, ↓reduceIte, AggFn.plain, AggFn.handed]
    exact (AggFn.run_handed_still (a := a) h).1
  | _ => exact ⟨rows, ord, .refl _, rfl⟩

/-- **The call leaves out rows of its group**: for some rows, what the function is computed on is not every row, each once (cut to the columns the function reads).

意味: 集約関数の呼び出しが、グループの行の一部だけを、関数の計算に使いうること。 -/
def AggFn.Narrows (a : AggFn) : Prop := ∃ v rows, ∀ k, ¬ (a.handed v rows).Perm (rows.map (·.take k))

/-- 意味: 集約関数の呼び出しに、行を除く指定（`DISTINCT`、`IGNORE NULLS`、`HAVING MAX`、`HAVING MIN`、`LIMIT`）が付いていること。 -/
def AggFn.narrows : AggFn → Bool
  | .of m a => m.distinct || m.ignoreNulls || m.having.isSome || m.limit.isSome || a.narrows
  | .countStar | .count | .countDistinct | .sum | .min | .max | .anyValue | .arrayAgg | .arrayAggBy _ _ | .stringAgg _ _ _ | .ext _ _ | .lib _ => false

theorem whole_rows (rows : List Row) : ∃ k, rows.map (·.take k) = rows := by
  suffices ∃ k, ∀ r ∈ rows, r.length ≤ k by
    obtain ⟨k, h⟩ := this
    exact ⟨k, (List.map_congr_left fun r hr => List.take_of_length_le (h r hr)).trans (List.map_id' rows)⟩
  induction rows with
  | nil => exact ⟨0, nofun⟩
  | cons r rows ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨max r.length k, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ Nat.le_max_left _ _) fun hx => Nat.le_trans (h x hx) (Nat.le_max_right _ _)⟩

theorem AggFn.handed_all {v : Value} : ∀ {a : AggFn}, a.narrows = false → ∀ rows, ∃ k, (a.handed v rows).Perm (rows.map (·.take k))
  | .of m a, h, rows => by
    simp only [AggFn.narrows, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨k, hk⟩ := AggFn.handed_all (v := v) h5 (m.apply rows)
    refine ⟨Min.min k m.args, ?_⟩
    simp only [AggFn.handed, AggFn.given_free h3]
    refine hk.trans ?_
    simp only [AggMods.apply, AggMods.cut, AggMods.kept, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, List.map_map]
    refine ((sortBy_perm _ _).map _).trans (.of_eq (List.map_congr_left fun r _ => ?_))
    simp [List.take_take]
  | .countStar, _, rows | .count, _, rows | .countDistinct, _, rows | .sum, _, rows | .min, _, rows | .max, _, rows | .anyValue, _, rows | .arrayAgg, _, rows
  | .arrayAggBy _ _, _, rows | .stringAgg _ _ _, _, rows | .ext _ _, _, rows | .lib _, _, rows => (whole_rows rows).imp fun _ h => .of_eq h.symm

/-- 題名: 行を除く指定の無い集約の呼び出しは、グループの行のすべてを使う（対偶）

変数:
* `a` — 集約関数の呼び出し。例: `SUM(DISTINCT v)` -/
theorem AggFn.Narrows.test {a : AggFn} (h : a.Narrows) : a.narrows = true := by
  obtain ⟨v, rows, h⟩ := h
  refine Bool.not_eq_false _ ▸ fun e => ?_
  obtain ⟨k, hk⟩ := AggFn.handed_all (v := v) e rows
  exact h k hk

/-- 意味: 窓関数から、範囲と指定を外したもの。 -/
def WinFn.plain : WinFn → WinFn
  | .whole a | .frame a _ _ _ => .whole a.plain
  | .rowNumber => .rowNumber
  | .lag => .lag
  | .lead => .lead
  | .sumRows => .sumRows
  | .ext f cs => .ext f cs
  | .pos f n fr ds => .pos f n fr ds

/-- The rows a window function is computed on at the position `i` of the ordered partition `rows`. The functions of a position (`pos`, `lag`, `lead`) add nothing up: what can fail of them is an argument of one row, and
every row of the partition is looked at (`WinFn.Safe`).

意味: 並べた区画 `rows` の位置 `i` の行について、窓関数が計算に使う行。 -/
def WinFn.handed (v : Value) (rows : List Row) (i : Nat) : WinFn → List Row
  | .sumRows => rows.take (i + 1)
  | .whole a => a.handed v rows
  | .frame a args fr dirs => a.handed v (frameOf args fr dirs rows i)
  | .rowNumber | .lag | .lead | .ext _ _ | .pos _ _ _ _ => rows

/-- 意味: 窓関数の計算が、区画のどの行についても、区画の行の一部だけを使いうること。 -/
def WinFn.Narrows (f : WinFn) : Prop := ∃ v rows, rows ≠ [] ∧ ∀ i < rows.length, ∀ k, ¬ (f.handed v rows i).Perm (rows.map (·.take k))

/-- 意味: 窓関数が、範囲の上のものか、行を除く指定の付いたものであること。 -/
def WinFn.narrows : WinFn → Bool
  | .frame _ _ _ _ => true
  | .whole a => a.narrows
  | .rowNumber | .lag | .lead | .sumRows | .ext _ _ | .pos _ _ _ _ => false

/-- 題名: 範囲も、行を除く指定も無い窓関数は、区画のある行で、区画の行のすべてを使う（対偶）

変数:
* `f` — 窓関数。例: 先頭から現在の行までの SUM -/
theorem WinFn.Narrows.test {f : WinFn} (h : f.Narrows) : f.narrows = true := by
  obtain ⟨v, rows, hr, h⟩ := h
  have hl : rows.length - 1 < rows.length := Nat.sub_lt (List.length_pos_iff.2 hr) Nat.one_pos
  obtain ⟨k, hk⟩ := whole_rows rows
  cases f with
  | frame => rfl
  | whole a => exact AggFn.Narrows.test ⟨v, rows, fun k => h _ hl k⟩
  | sumRows => exact (h _ hl k (.of_eq (by rw [hk]; exact List.take_of_length_le (by omega)))).elim
  | rowNumber | lag | lead | ext | pos => exact (h _ hl k (.of_eq hk.symm)).elim

/-! ## Operators -/

/-- **The operator hands on everything its inputs give**: every row, of a join every pair of rows, of a set operation the rows of both sides. Stated on the rows of the model, for each operator.

* `filter`, `distinct`, `limit` — the rows of the input. `project`, `window`, `call` — one row for each of them.
* `join` — every row of one side beside every row of the other.
* `agg` — the groups together hold every row, once.
* `unnest` — no row is filled with NULL, and every row has an element; `FROM UNNEST(array)` alone (`Rel.oneRow`) has no row to lose.
* `apply` — the read of a variable of a script. Any other subquery adds a value, and an expression above could meet the value over other rows of it, or NULL, if an engine makes a join of it.
* `rowwise` — every row has a row of the answer. `table` — the function is given every row; what it answers is its contract.
* `recur` — no iteration leaves out a row it found.

意味: 演算が、入力の与える行、行の組、値のすべてを、上の演算に渡すこと。 -/
def Rel.Keeps (w : World) (db : Database) (ch : Choice) (s : Site) (out : Cells) : Rel → Prop
  | .scan n => ∀ t, db n = some t → ((Rel.scan n).kept w db ch s out).Perm t
  | .values ts rows => (Rel.values ts rows).kept w db ch s out = rows
  | .filter p q => ((Rel.filter p q).kept w db ch s out).Perm (q.kept w db (ch.kid 0) (s.under p.drops) out)
  | .project es q => (Rel.project es q).kept w db ch s out = (q.kept w db (ch.kid 0) (s.at 0) out).map (rowOf (exprsOf w.env out es))
  | .join k wl wr on l r => ((Rel.join k wl wr on l r).kept w db ch s out).Perm (Den.pairs (l.kept w db (ch.kid 0) (s.left k) out) (r.kept w db (ch.kid 1) (s.right k) out))
  | .agg keys _ q => ((Den.keptGroups (exprsOf w.env out keys) (q.kept w db (ch.kid 0) (s.at 0) out)).flatMap (·.2)).Perm (q.kept w db (ch.kid 0) (s.at 0) out)
  | .window part order f args q => (((Rel.window part order f args q).kept w db ch s out).map (·.dropLast)).Perm (q.kept w db (ch.kid 0) (s.at 0) out)
  | .unnest e outer q => (Rel.unnest e outer q).kept w db ch s out =
        (q.kept w db (ch.kid 0) ((s.at 0).under (!outer)) out).flatMap (fun r => (Den.elems (e.eval w.env out r.full).val).map (r ++ ·)) ∧
      (q.oneRow = true ∨ ∀ r ∈ q.kept w db (ch.kid 0) ((s.at 0).under (!outer)) out, Den.elems (e.eval w.env out r.full).val ≠ [])
  | .union l r => (Rel.union l r).kept w db ch s out = l.kept w db (ch.kid 0) (s.at 0) out ++ r.kept w db (ch.kid 1) (s.at 1) out
  | .distinct q => ((Rel.distinct q).kept w db ch s out).Perm (q.kept w db (ch.kid 0) (s.at 0) out)
  | .limit order n q => ((Rel.limit order n q).kept w db ch s out).Perm (q.kept w db (ch.kid 0) (s.at 0) out)
  | .apply k n sub q => ((Rel.apply k n sub q).kept w db ch s out).map (·.dropLast) = q.kept w db (ch.kid 0) (s.at 0) out ∧ sub.ofVariable = true
  | .call f consts args q => ((Rel.call f consts args q).kept w db ch s out).map (·.dropLast) = q.kept w db (ch.kid 0) (s.at 0) out
  | .rowwise f consts is n q => ∀ r ∈ q.kept w db (ch.kid 0) (s.at 0) out, ∃ o, r ++ o ∈ (Rel.rowwise f consts is n q).kept w db ch s out
  | .table f consts q => (Rel.table f consts q).kept w db ch s out = Den.outRows (tableRun w f consts ch s 0 (q.kept w db (ch.kid 0) (s.at 0) out))
  | .recur d _ _ => ∀ seen new, Den.fresh d seen new = new

/-- **The operator may drop rows, or pairs of rows, or fill in NULL, or give a value that rests on rows**: it restricts an input (`Rel.restricts`: a condition other than TRUE, an inner join, the side an outer join does not keep, a join with the elements of an array), it is a join
(a pair of rows that does not meet the condition, or a row filled with NULL), a LEFT JOIN with the elements of an array, a DISTINCT, a LIMIT, a subquery for a value or EXISTS, a table function computed row by row (it may answer no row),
or a recursion by UNION DISTINCT. `FROM UNNEST(array)` alone joins nothing (`Rel.oneRow`), and the read of a variable of a script is no subquery of the SQL (`Rel.ofVariable`). That nothing is missing: `Rel.loses_of`.

意味: 演算が、入力の行か行の組を落としうるか、相手の無い側を NULL で埋めうるか、サブクエリの値を足すこと。条件、結合、UNNEST との結合、DISTINCT、LIMIT、サブクエリ、行ごとの表関数、UNION DISTINCT の再帰が、これに当たる。 -/
inductive Rel.Loses : Rel → Prop
  | restricts {q : Rel} (i : Nat) : q.restricts i = true → (∀ e outer p, q = .unnest e outer p → p.oneRow = false) → Loses q
  | pairs {k wl wr on l r} : Loses (.join k wl wr on l r)
  | fills {e q} : Loses (.unnest e true q)
  | same {q} : Loses (.distinct q)
  | rest {order m q} : Loses (.limit order m q)
  | value {k n sub q} : sub.ofVariable = false → Loses (.apply k n sub q)
  | answers {f consts is n q} : Loses (.rowwise f consts is n q)
  | again {b st} : Loses (.recur true b st)

theorem Den.append_rows {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part} {place : Nat → Nat} {d : Den} (h : (Den.append one more part place d).ok = true) :
    (Den.append one more part place d).rows.map (·.dropLast) = d.rows := by
  have h : (d.settle _ (part 1)).ok = true := h
  rw [Den.settle_ok, Bool.and_eq_true] at h
  show ((d.settle _ (part 1)).rows.zipIdx.map _).map _ = _
  rw [h.1, Den.settle_true, List.map_map]
  exact (List.map_congr_left fun x _ => by simp).trans (List.zipIdx_map_fst 0 d.rows)

/-- 題名: 入力の行、行の組、値のどれかを上に渡さない演算は、どれも、落としうる演算に数えてある

変数:
* `q` — 演算。例: `DISTINCT`、LEFT JOIN
* `w`、`db`、`ch`、`s`、`out` — 外部の答え、テーブルの内容、エンジンの選択、計画の中の場所、外側の行 -/
theorem Rel.loses_of {q : Rel} {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} (ok : (q.den w db ch s out).ok = true)
    (h : ¬ q.Keeps w db ch s out) : q.Loses := by
  cases q with
  | scan n =>
    refine (h fun t ht => ?_).elim
    simp only [Rel.kept, Rel.den, ht]
    exact Shuffle.perm _ _
  | values => exact (h rfl).elim
  | filter p q =>
    refine .restricts 0 (Bool.not_eq_false _ ▸ fun hp => h ?_) nofun
    have ok : ((q.den w db (ch.kid 0) (s.under p.drops) out).settle _ _).ok = true := ok
    rw [Den.settle_ok, Bool.and_eq_true] at ok
    have hc : p.conjs = [] := by simpa [Rel.restricts, Expr.drops] using hp
    refine .of_eq ?_
    show ((q.den w db (ch.kid 0) (s.under p.drops) out).settle _ _).rows.filter _ = _
    rw [ok.1, Den.settle_true]
    refine List.filter_eq_self.2 fun r _ => ?_
    have := (Expr.conjs_spec w.env out r.full p (by rw [hc]; exact nofun)).2
    rw [hc] at this
    exact this
  | project es q =>
    refine (h ?_).elim
    have ok : ((q.den w db (ch.kid 0) (s.at 0) out).settle _ _).ok = true := ok
    rw [Den.settle_ok, Bool.and_eq_true] at ok
    show ((q.den w db (ch.kid 0) (s.at 0) out).settle _ _).rows.map _ = _
    rw [ok.1, Den.settle_true]
  | join => exact .pairs
  | agg keys aggs q =>
    refine (h ?_).elim
    simp only [Rel.Keeps, Den.keptGroups]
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
  | unnest e outer q =>
    cases outer with
    | true => exact .fills
    | false =>
      by_cases hq : q.oneRow = true
      · refine (h ⟨?_, .inl hq⟩).elim
        have ok : ((q.den w db (ch.kid 0) ((s.at 0).under true) out).settle _ _).ok = true := ok
        rw [Den.settle_ok, Bool.and_eq_true] at ok
        show ((q.den w db (ch.kid 0) ((s.at 0).under true) out).settle _ _).rows.flatMap _ = _
        rw [ok.1, Den.settle_true]
        refine congrArg (List.flatMap · _) (funext fun r => ?_)
        simp only [Den.unnestRow, Den.leftRows, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · exact .restricts 0 rfl fun _ _ _ e => by cases e; simpa using hq
  | union => exact (h rfl).elim
  | distinct => exact .same
  | limit => exact .rest
  | apply k n sub q =>
    refine .value (Bool.not_eq_true _ ▸ fun hs => h ⟨?_, hs⟩)
    simp only [Rel.kept, Rel.den, Den.apply] at ok ⊢
    exact Den.append_rows ok
  | call f consts args q =>
    refine (h ?_).elim
    simp only [Rel.Keeps, Rel.kept, Rel.den, Den.call] at ok ⊢
    exact Den.append_rows ok
  | rowwise => exact .answers
  | table f consts q =>
    refine (h ?_).elim
    have ok := (Bool.and_eq_true_iff.1 (show ((q.den w db (ch.kid 0) (s.at 0) out).ok && _) = true from ok)).1
    show Den.outRows (if (q.den w db (ch.kid 0) (s.at 0) out).ok = true then _ else _) = _
    rw [ite_eq_left ok]
  | recur d b st =>
    cases d with
    | true => exact .again
    | false => exact (h fun _ _ => rfl).elim

end Flowtract.GoogleSql.Core
