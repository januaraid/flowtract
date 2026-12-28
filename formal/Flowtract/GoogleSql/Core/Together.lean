import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Together — the generated premises can hold together

A goal is stated under premises Flowtract writes by itself: the worlds conform to the declared
contracts, the input tables have the declared schemas and no NULL in a REQUIRED column, and no
size exceeds INT64. If these could not hold together, the goal would be true for want of a case.

* `Closure.premises_together` — **they can**, for every model that passes the computation
  `Closure.calm`: with empty input tables, in every run, no size is exceeded.
* `Closure.Goal.bites` — so a proved goal does say something: some world and some content of the
  tables, on which a run succeeds and satisfies the statement.

`calm` fails for a plan that measures the size of something that is there without any input: of
rows written in the query, of the rows of an external table function, of a text in a row of an
aggregation without keys. A COUNT over no row is 0 whatever is computed beside it (`Rel.still`), so a filter
by a variable of a script or by a subquery below a COUNT passes. `calm = false` says only that this computation does not show it: the premises may still hold together (they need
not: 64 joined tables of two written rows have 2 ^ 64 rows), and one run has to be computed (`Closure.SizeFits` is decidable).

The premises **the author** states are not covered: that they can hold together is shown by the
witness every accepted proof carries. Empty tables are the least of all witnesses; examples with
rows are in `Core.Cases.Together`.
-/

namespace Flowtract.GoogleSql.Core

/-- **Nothing comes out where nothing goes in**, and nothing is evaluated. `E`: the tables known
to be empty.

意味: 入力のテーブルのうち `E` のものが空なら、問い合わせの結果も空で、途中でも何も評価されないこと。 -/
def Rel.dry (E : String → Bool) : Rel → Bool
  | .scan n => E n
  | .values _ rows => rows.isEmpty
  | .filter _ q | .project _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q | .call _ _ _ q
  | .rowwise _ _ _ _ q => q.dry E
  | .join _ _ _ _ l r | .union l r => l.dry E && r.dry E
  | .agg keys _ q => !keys.isEmpty && q.dry E
  | .apply _ _ sub q => sub.dry E && q.dry E
  | .recur _ b _ => b.dry E
  | .table .. => false

/-- **No row comes out, and none is met early**: `dry` for the rows alone. An expression may still be evaluated on a row that is never
counted, because a subquery in it reads something: the value of a variable, a table a script has written.

意味: 入力のテーブルのうち `E` のものが空なら、行が無く、早く評価される行も無いこと。副問い合わせは、空でないものを読んでもよい。

例: `WHERE x = 変数` で絞った空のテーブル。 -/
def Rel.still (E : String → Bool) : Rel → Bool
  | .scan n => E n
  | .values _ rows => rows.isEmpty
  | .filter _ q | .project _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q | .call _ _ _ q
  | .rowwise _ _ _ _ q | .apply _ _ _ q => q.still E
  | .join _ _ _ _ l r => l.dry E && r.dry E
  | .union l r => l.still E && r.still E
  | .agg keys _ q => !keys.isEmpty && q.still E
  | .recur .. | .table .. => false

/-- **No size is measured where there may be something**: every operator that measures a size
stands on an input that is empty.

意味: 大きさを測る演算の入力がどれも空であること。グループが 1 つだけの集計は、空の入力に対して 0 を返すので、
測っても上限を超えない。 -/
def Rel.calm (E : String → Bool) : Rel → Bool
  | .scan _ | .values _ _ => true
  | .filter p q => q.calm E && (q.dry E || p.sizes.isEmpty)
  | .project es q => q.calm E && (q.dry E || (Expr.sizesAll es).isEmpty)
  | .join _ _ _ on l r => l.calm E && r.calm E && (l.dry E && r.dry E || on.sizes.isEmpty)
  | .agg keys aggs q => q.calm E && (q.dry E || (Rel.agg keys aggs q).ownSizes.isEmpty ||
      q.still E && (Expr.sizesAll (keys ++ aggs.flatMap (·.args))).isEmpty)
  | .window part order f args q => q.calm E && (q.dry E || (Rel.window part order f args q).ownSizes.isEmpty ||
      q.still E && (Expr.sizesAll (part ++ order.map (·.1) ++ args)).isEmpty)
  | .unnest e _ q => q.calm E && (q.dry E || e.sizes.isEmpty)
  | .union l r => l.calm E && r.calm E
  | .distinct q => q.calm E
  | .limit order _ q => q.calm E && (q.dry E || (Expr.sizesAll (order.map (·.1))).isEmpty)
  | .apply _ _ sub q => sub.calm E && q.calm E
  | .call _ _ args q => q.calm E && (q.dry E || (Expr.sizesAll args).isEmpty)
  | .rowwise _ _ _ _ q | .table _ _ q => q.calm E
  -- the sizes measured in an iteration depend on the rows found, so there are none
  | .recur _ b st => b.dry E || (b.calm E && st.sizes.isEmpty)

/-- **No row is kept, although something may be evaluated.** `dry` asks that no operator meets a row; here it is enough that one side of an
inner join is empty, or the input of a subquery. A table filled from such a query is empty, and the next statement reads nothing.

意味: 入力のテーブルのうち `E` のものが空なら、問い合わせの結果の行が無いこと。途中の式は評価されうる。

例: 変数の値の 1 行と、空のテーブルとの内部結合。 -/
def Rel.bare (E : String → Bool) : Rel → Bool
  | .scan n => E n
  | .values _ rows => rows.isEmpty
  | .filter _ q | .project _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q | .call _ _ _ q
  | .rowwise _ _ _ _ q | .apply _ _ _ q => q.bare E
  | .join .inner _ _ _ l r => l.bare E || r.bare E
  | .join .left _ _ _ l _ => l.bare E
  | .join _ _ _ _ l r | .union l r => l.bare E && r.bare E
  | .agg keys _ q => !keys.isEmpty && q.bare E
  | .recur _ b _ => b.bare E
  | .table .. => false

/-- What nothing goes into keeps no row. -/
theorem Rel.bare_of_dry {E : String → Bool} : ∀ {q : Rel}, q.dry E = true → q.bare E = true
  | .scan _, h | .values .., h => h
  | .filter _ q, h | .project _ q, h | .window _ _ _ _ q, h | .unnest _ _ q, h | .distinct q, h | .limit _ _ q, h | .call _ _ _ q, h
  | .rowwise _ _ _ _ q, h => Rel.bare_of_dry (q := q) h
  | .apply _ _ _ q, h => by
    simp only [Rel.dry, Bool.and_eq_true] at h
    exact Rel.bare_of_dry (q := q) h.2
  | .join k _ _ _ l r, h => by
    simp only [Rel.dry, Bool.and_eq_true] at h
    cases k <;> simp [Rel.bare, Rel.bare_of_dry h.1, Rel.bare_of_dry h.2]
  | .union l r, h => by
    simp only [Rel.dry, Bool.and_eq_true] at h
    simp [Rel.bare, Rel.bare_of_dry h.1, Rel.bare_of_dry h.2]
  | .agg _ _ q, h => by
    simp only [Rel.dry, Bool.and_eq_true] at h
    simpa [Rel.bare, Rel.bare_of_dry h.2] using h.1
  | .recur _ b _, h => Rel.bare_of_dry (q := b) h
  | .table .., h => nomatch h

/-- The tables named by `E` are there and empty. -/
def Database.EmptyAt (E : String → Bool) (db : Database) : Prop := ∀ n, E n = true → db n = some []

/-- An operator without any row. -/
def Den.void : Den := ⟨[], true, [], [], []⟩

@[simp] theorem Shuffle.run_nil {α : Type} (s : Shuffle α) : s.run [] = [] := List.perm_nil.1 (s.perm [])

section
variable {w : World} {db : Database} {E : String → Bool}

theorem Rel.den_dry (hdb : db.EmptyAt E) : ∀ (q : Rel), q.dry E = true → ∀ (ch : Choice) (s : Site) (out : Cells),
    q.den w db ch s out = .void
  | .scan n, h, ch, s, out => by unfold Rel.den; rw [hdb n h]; simp [Den.void]
  | .values _ rows, h, ch, s, out => by
    simp only [Rel.dry, List.isEmpty_iff] at h; subst h; rfl
  | .filter p q, h, ch, s, out => by
    simp [Rel.den, q.den_dry hdb h, Den.filter, Den.void, Den.settle, Den.ready, Den.reach, errsOn]
  | .project es q, h, ch, s, out => by
    simp [Rel.den, q.den_dry hdb h, Den.project, Den.void, Den.settle, Den.ready, Den.reach, errsOn]
  | .window part order f args q, h, ch, s, out => by
    simp [Rel.den, q.den_dry hdb h, Den.window, Den.windowOf, Den.groups, Den.keysOf, Den.void, Den.settle, Den.ready,
      Den.reach, errsOn]
  | .unnest e o q, h, ch, s, out => by
    simp [Rel.den, q.den_dry hdb h, Den.unnest, Den.void, Den.settle, Den.ready, Den.reach, errsOn]
  | .distinct q, h, ch, s, out => by simp [Rel.den, q.den_dry hdb h, Den.distinct, Den.void]
  | .limit order m q, h, ch, s, out => by
    simp [Rel.den, q.den_dry hdb h, Den.limit, Den.sorted, sortBy, Den.void, Den.settle, Den.ready, Den.reach, errsOn]
  | .call f consts args q, h, ch, s, out => by
    simp [Rel.den, q.den_dry hdb h, Den.call, Den.append, Den.void, Den.settle, Den.reach, errsOn]
  | .rowwise f consts is m q, h, ch, s, out => by
    simp [Rel.den, q.den_dry hdb h, Den.rowwise, Den.void, Den.reach]
  | .join k wl wr on l r, h, ch, s, out => by
    simp only [Rel.dry, Bool.and_eq_true] at h
    simp [Rel.den, l.den_dry hdb h.1, r.den_dry hdb h.2, Den.join, Den.onCells, Den.pairs, Den.besideL, Den.besideR,
      Den.void, Den.settle, Den.reach, errsOn]
  | .union l r, h, ch, s, out => by
    simp only [Rel.dry, Bool.and_eq_true] at h
    simp [Rel.den, l.den_dry hdb h.1, r.den_dry hdb h.2, Den.union, Den.void]
  | .agg keys aggs q, h, ch, s, out => by
    simp only [Rel.dry, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hk : (exprsOf w.env out keys).isEmpty = false := by simpa [exprsOf] using h.1
    simp [Rel.den, q.den_dry hdb h.2, Den.agg, Den.keptGroups, hk, Den.groups, Den.keysOf, Den.void, Den.settle, Den.ready,
      Den.reach, errsOn]
  | .apply k m sub q, h, ch, s, out => by
    simp only [Rel.dry, Bool.and_eq_true] at h
    simp only [Rel.den, q.den_dry hdb h.2, sub.den_dry hdb h.1]
    cases k <;> simp [Den.apply, Den.append, Den.subMore, Den.subVal, Den.void, Den.settle, Den.reach]
  | .table .., h, _, _, _ => nomatch h
  | .recur d b st, h, ch, s, out => by
    simp [Rel.den, b.den_dry hdb h, Den.recur, Den.turn, Den.after, Den.void, Den.fresh_nil, Den.rounds_empty]

theorem Den.settle_nil {d : Den} (h : d.rows = []) (b : Bool) (p : Part) : (d.settle b p).rows = [] := by
  unfold Den.settle; split <;> first | exact h | rfl

theorem Den.settle_none {d : Den} (h : d.rows = [] ∧ d.late = []) (b : Bool) (p : Part) : (d.settle b p).rows = [] ∧ (d.settle b p).late = [] := by
  unfold Den.settle; split <;> simp [h]

/-- **On empty tables such a query has no row**, whatever is evaluated on the way.

意味: `E` のテーブルが空なら、`bare` の成り立つ問い合わせの結果に行は無い。途中の評価が失敗しても成り立つ。 -/
theorem Rel.den_bare (hdb : db.EmptyAt E) : ∀ (q : Rel), q.bare E = true → ∀ (ch : Choice) (s : Site) (out : Cells),
    (q.den w db ch s out).rows = []
  | .scan n, h, ch, s, out => by unfold Rel.den; rw [hdb n h]; simp
  | .values _ rows, h, ch, s, out => by simpa [Rel.bare, Rel.den] using h
  | .filter p q, h, ch, s, out => by simp [Rel.den, Den.filter, Den.settle_nil (q.den_bare hdb h _ _ _)]
  | .project es q, h, ch, s, out => by simp [Rel.den, Den.project, Den.settle_nil (q.den_bare hdb h _ _ _)]
  | .window part order f args q, h, ch, s, out => by
    simp [Rel.den, Den.window, Den.windowOf, Den.groups, Den.keysOf, Den.settle_nil (q.den_bare hdb h _ _ _)]
  | .unnest e o q, h, ch, s, out => by simp [Rel.den, Den.unnest, Den.settle_nil (q.den_bare hdb h _ _ _)]
  | .distinct q, h, ch, s, out => by simp [Rel.den, Den.distinct, q.den_bare hdb h]
  | .limit order m q, h, ch, s, out => by
    simp [Rel.den, Den.limit, Den.sorted, sortBy, Den.settle_nil (q.den_bare hdb h _ _ _)]
  | .call f consts args q, h, ch, s, out => by simp [Rel.den, Den.call, Den.append, Den.settle_nil (q.den_bare hdb h _ _ _)]
  | .rowwise f consts is m q, h, ch, s, out => by simp [Rel.den, Den.rowwise, q.den_bare hdb h]
  | .apply k m sub q, h, ch, s, out => by simp [Rel.den, Den.apply, Den.append, Den.settle_nil (q.den_bare hdb h _ _ _)]
  | .union l r, h, ch, s, out => by
    simp only [Rel.bare, Bool.and_eq_true] at h
    simp [Rel.den, Den.union, l.den_bare hdb h.1, r.den_bare hdb h.2]
  | .join .inner wl wr on l r, h, ch, s, out => by
    simp only [Rel.bare, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Rel.den, Den.join, Den.settle_nil (l.den_bare hdb h _ _ _), JoinKind.outerRight]
    · simp [Rel.den, Den.join, Den.settle_nil (r.den_bare hdb h _ _ _), Den.matched, Den.leftRows, JoinKind.outerRight, JoinKind.outerLeft]
  | .join .left wl wr on l r, h, ch, s, out => by
    simp [Rel.den, Den.join, Den.settle_nil (l.den_bare hdb h _ _ _), JoinKind.outerRight]
  | .join .full wl wr on l r, h, ch, s, out => by
    simp only [Rel.bare, Bool.and_eq_true] at h
    simp [Rel.den, Den.join, Den.settle_nil (l.den_bare hdb h.1 _ _ _), Den.settle_nil (r.den_bare hdb h.2 _ _ _)]
  | .agg keys aggs q, h, ch, s, out => by
    simp only [Rel.bare, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hk : (exprsOf w.env out keys).isEmpty = false := by simpa [exprsOf] using h.1
    simp [Rel.den, Den.agg, Den.keptGroups, hk, Den.groups, Den.keysOf, Den.settle_nil (q.den_bare hdb h.2 _ _ _)]
  | .recur d b st, h, ch, s, out => by
    simp [Rel.den, b.den_bare hdb h, Den.recur, Den.turn, Den.after, Den.fresh_nil, Den.rounds_empty]
    split <;> rfl
  | .table .., h, _, _, _ => nomatch h

/-- **On empty tables such a query has no row, and meets none early.** -/
theorem Rel.den_still (hdb : db.EmptyAt E) : ∀ (q : Rel), q.still E = true → ∀ (ch : Choice) (s : Site) (out : Cells),
    (q.den w db ch s out).rows = [] ∧ (q.den w db ch s out).late = []
  | .scan n, h, ch, s, out => by unfold Rel.den; rw [hdb n h]; simp
  | .values _ rows, h, ch, s, out => by simpa [Rel.still, Rel.den] using h
  | .filter p q, h, ch, s, out => by
    have i := Den.settle_none (q.den_still hdb h (ch.kid 0) (s.under p.drops) out)
    simp [Rel.den, Den.filter, i]
  | .project es q, h, ch, s, out => by
    have i := Den.settle_none (q.den_still hdb h (ch.kid 0) (s.at 0) out)
    simp [Rel.den, Den.project, i]
  | .window part order f args q, h, ch, s, out => by
    have i := Den.settle_none (q.den_still hdb h (ch.kid 0) (s.at 0) out)
    simp [Rel.den, Den.window, Den.windowOf, Den.groups, Den.keysOf, i]
  | .unnest e o q, h, ch, s, out => by
    have i := Den.settle_none (q.den_still hdb h (ch.kid 0) ((s.at 0).under (!o)) out)
    simp [Rel.den, Den.unnest, i]
  | .distinct q, h, ch, s, out => by
    have i := q.den_still hdb h (ch.kid 0) (s.at 0) out
    simp [Rel.den, Den.distinct, i]
  | .limit order m q, h, ch, s, out => by
    have i := Den.settle_none (q.den_still hdb h (ch.kid 0) (s.at 0) out)
    simp [Rel.den, Den.limit, Den.sorted, sortBy, i]
  | .call f consts args q, h, ch, s, out => by
    have i := Den.settle_none (q.den_still hdb h (ch.kid 0) (s.at 0) out)
    simp [Rel.den, Den.call, Den.append, i]
  | .rowwise f consts is m q, h, ch, s, out => by
    have i := q.den_still hdb h (ch.kid 0) (s.at 0) out
    simp [Rel.den, Den.rowwise, i]
  | .apply k m sub q, h, ch, s, out => by
    have i := Den.settle_none (q.den_still hdb h (ch.kid 0) (s.at 0) out)
    simp [Rel.den, Den.apply, Den.append, i]
  | .union l r, h, ch, s, out => by
    simp only [Rel.still, Bool.and_eq_true] at h
    simp [Rel.den, Den.union, l.den_still hdb h.1, r.den_still hdb h.2]
  | .join k wl wr on l r, h, ch, s, out => by
    rw [Rel.den_dry hdb (.join k wl wr on l r) h]; exact ⟨rfl, rfl⟩
  | .agg keys aggs q, h, ch, s, out => by
    simp only [Rel.still, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hk : (exprsOf w.env out keys).isEmpty = false := by simpa [exprsOf] using h.1
    have i := Den.settle_none (q.den_still hdb h.2 (ch.kid 0) (s.at 0) out)
    simp [Rel.den, Den.agg, Den.keptGroups, hk, Den.groups, Den.keysOf, i]
  | .recur .., h, _, _, _ | .table .., h, _, _, _ => nomatch h

theorem AggFn.size_none (w : World) (s : Site) (ord : Shuffle Row) (a : AggFn) : Sized [] (a.run w s ord []).errs := by
  induction a generalizing ord <;> simp only [AggFn.run, Shuffle.run_nil, AggFn.given_nil, AggMods.apply_nil, AggMods.tried_nil, List.flatMap_nil, List.append_nil]
  case of m a ih =>
    split
    · exact .single nofun
    · exact ih _
  case lib f => exact fun k hk => absurd hk (f.ok.empty _ k)
  case countStar | count | countDistinct => exact .nil
  case sum => exact sumDen_sized _
  case min | max | anyValue | stringAgg => exact .nil
  case arrayAgg | arrayAggBy => exact .nil
  case ext => exact oneValue_sized _

/-- **On empty tables no size is exceeded**, whatever the engine chooses and external calls answer. -/
theorem Rel.calm_errs (hdb : db.EmptyAt E) : ∀ (q : Rel), q.calm E = true → ∀ (ch : Choice) (s : Site) (out : Cells),
    Sized [] (q.den w db ch s out).errs := by
  have void : ∀ {q : Rel} {ch s out}, q.den w db ch s out = .void → Sized [] (q.den w db ch s out).errs := fun h => by
    rw [h]; exact .nil
  have one : ∀ (q : Rel) {q' : Rel}, (∀ s, ∃ s', q.inputs s = [(q', 0, s')]) →
      (∀ sub db', ¬ Rel.Inner db q sub db') → (∀ ch s out, Sized [] (q'.den w db ch s out).errs) →
      q.ownSizes.isEmpty = true → ∀ ch s out, Sized [] (q.den w db ch s out).errs := by
    intro q q' hi hn hq hS ch s out
    refine Rel.size_step q (fun x hx => ?_) (fun sub db' e => absurd e (hn sub db')) (by simp [List.isEmpty_iff.1 hS])
    obtain ⟨s', h⟩ := hi s
    rw [h] at hx; cases List.mem_singleton.1 hx; exact hq _ _ _
  intro q
  induction q with
  | scan n => intro _ ch s out; exact Rel.size_step _ nofun nofun nofun
  | values => intro _ ch s out; exact .nil
  | filter p q ih | project es q ih | unnest e o q ih | limit order m q ih
  | call f consts args q ih =>
    intro h ch s out
    simp only [Rel.calm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with hd | hS
    · refine void (Rel.den_dry hdb _ ?_ _ _ _); exact hd
    · refine one _ (fun s => ⟨_, rfl⟩) (fun _ _ e => by cases e) (ih h.1) ?_ ch s out; exact hS
  | distinct q ih | rowwise f consts is m q ih | table f consts q ih =>
    intro h ch s out
    exact one _ (fun s => ⟨_, rfl⟩) (fun _ _ e => by cases e) (ih h) rfl ch s out
  | join k wl wr on l r hl hr =>
    intro h ch s out
    simp only [Rel.calm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with hd | hS
    · exact void (Rel.den_dry hdb (.join k wl wr on l r) (by simp [Rel.dry, hd]) _ _ _)
    · refine Rel.size_step _ (fun x hx => ?_) nofun (by simp [Rel.ownSizes, List.isEmpty_iff.1 hS])
      simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hl h.1.1 _ _ _
      · exact hr h.1.2 _ _ _
  | union l r hl hr =>
    intro h ch s out
    simp only [Rel.calm, Bool.and_eq_true] at h
    refine Rel.size_step _ (fun x hx => ?_) nofun nofun
    simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hl h.1 _ _ _
    · exact hr h.2 _ _ _
  | apply k m sub q hs hq =>
    intro h ch s out
    simp only [Rel.calm, Bool.and_eq_true] at h
    refine Rel.size_step _ (fun x hx => ?_) (fun _ _ e _ _ _ => ?_) nofun
    · cases List.mem_singleton.1 hx; exact hq h.2 _ _ _
    · cases e; exact hs h.1 _ _ _
  | recur d b st hb _ =>
    intro h ch s out
    simp only [Rel.calm, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hd | ⟨hc, hS⟩
    · exact void (Rel.den_dry hdb (.recur d b st) hd _ _ _)
    · refine Rel.size_step _ (fun x hx => ?_) (fun _ _ e _ _ _ => ?_) nofun
      · cases List.mem_singleton.1 hx; exact hb hc _ _ _
      · cases e
        exact (Rel.size_errs _ _ _ _ _ _).mono fun k hk => by rw [List.isEmpty_iff.1 hS] at hk; exact hk
  | window part order f args q ih =>
    intro h ch s out
    simp only [Rel.calm, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with (hd | hS) | ⟨hd, hS⟩
    · refine void (Rel.den_dry hdb _ ?_ _ _ _); exact hd
    · refine one _ (fun s => ⟨_, rfl⟩) (fun _ _ e => by cases e) (ih h.1) ?_ ch s out; exact hS
    · have i := Den.settle_none (q.den_still (w := w) hdb hd (ch.kid 0) (s.at 0) out)
      simp only [Rel.den, Den.window, Den.windowOf, Den.groups, Den.keysOf, Den.settle_errs, i, List.map_nil, List.eraseDups_nil, List.zipIdx_nil,
        List.flatMap_nil, List.append_nil, exprsOf, ← List.map_append]
      exact (ih h.1 _ _ _).append (errsOn_sized.mono fun k hk => by rw [List.isEmpty_iff.1 hS] at hk; exact hk)
  | agg keys aggs q ih =>
    intro h ch s out
    simp only [Rel.calm, Bool.and_eq_true, Bool.or_eq_true] at h
    have hr : ∀ a ∈ aggSpec w aggs ch s out, ∀ i, Sized [] (a.2 i []).errs := by
      intro a ha i
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact AggFn.size_none _ _ _ _
    rcases h.2 with (hd | hS) | ⟨hd, hS⟩
    · -- without keys there is one group, without rows
      simp only [Rel.den, q.den_dry hdb hd]
      cases hk : (exprsOf w.env out keys).isEmpty
      · simp [Den.agg, Den.keptGroups, hk, Den.groups, Den.keysOf, Den.void, Den.settle, Den.ready, Den.reach, errsOn, Sized]
      · simp only [Den.agg, Den.keptGroups, hk, Den.groups, Den.keysOf, Den.void, Den.settle, Den.ready, Den.reach, errsOn,
          Bool.true_and, List.all_nil, ↓reduceIte, List.map_nil, List.append_nil, List.flatMap_nil, List.nil_append,
          List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.flatMap_cons, List.eraseDups_nil]
        exact .flatMap fun d hd => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd; exact hr a ha _
    · exact one _ (fun s => ⟨_, rfl⟩) (fun _ _ e => by cases e) (ih h.1) hS ch s out
    · -- nothing to aggregate; the keys and the arguments may be evaluated, and measure no size
      have i := Den.settle_none (q.den_still (w := w) hdb hd (ch.kid 0) (s.at 0) out)
      have ha : exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args = exprsOf w.env out (keys ++ aggs.flatMap (·.args)) := by
        simp only [exprsOf, List.map_append, List.map_flatMap, Den.AggSpec.args, aggSpec, List.flatMap_map]
        congr 1
        rw [← List.zipIdx_map_fst 0 aggs, List.flatMap_map]
        simp
      have hq := (ih h.1 (ch.kid 0) (s.at 0) out).append
        (errsOn_sized (w := w) (out := out) (es := keys ++ aggs.flatMap (·.args)) (cs := (q.den w db (ch.kid 0) (s.at 0) out).reach)
          |>.mono fun k hk => by rw [List.isEmpty_iff.1 hS] at hk; exact hk)
      simp only [Rel.den, Den.agg, Den.settle_errs, ha, i, Den.groups, Den.keysOf, List.map_nil, List.eraseDups_nil, List.zipIdx_nil,
        List.flatMap_nil, List.append_nil]
      refine hq.append (.flatMap fun x hx => .flatMap fun d hd => ?_)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
      have : y.1.2 = [] := by
        have hy := List.fst_mem_of_mem_zipIdx hy
        split at hy
        · unfold Den.keptGroups at hy
          split at hy
          · rw [List.mem_singleton.1 hy]
          · simp [Den.groups, Den.keysOf] at hy
        · cases hy
      rw [this]; exact hr a ha _

end

/-! ## Pipelines -/

namespace Closure

/-- 意味: 文を実行しないときに残る行が無いこと。条件の無いノードでは、いつも成り立つ。 -/
def _root_.Flowtract.GoogleSql.Core.Delivery.bare (d : Delivery) (E : String → Bool) : Bool := d.gate.all fun g => g.before.all E

/-- **The computation that decides it for a pipeline.** A table is empty after its node if its
query keeps no row on what is empty (`Rel.bare`).

意味: 入力のテーブルがすべて空のとき、パイプラインのどの問い合わせも、上限を超える大きさを測らないこと。条件の付いたノードのテーブルが空であるとは、
条件が成り立っても、成り立たなくても、空であることである。 -/
def calm (E : String → Bool) (nodes : Closure) (target : String) : Bool :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q => (q.push []).calm E
    | none => true
  else go E [] nodes
where go : (String → Bool) → Views → Closure → Bool
  | _, _, [] => true
  | E, vs, (n, .view q _) :: rest => go E ((n, vs.plan q) :: vs) rest
  | E, vs, (n, .result q d) :: rest => ((vs.plan q).push []).calm E &&
      go (fun m => if m = n then ((vs.plan q).push []).bare E && d.bare E else E m) vs rest

theorem runNodes_calm {W : RunWorld} : ∀ (nodes : Closure) (E : String → Bool) (vs : Views) (st : Nat → Step) (db : Database),
    db.EmptyAt E → calm.go E vs nodes = true → Sized [] (runNodes W vs nodes st db).errs
  | [], _, _, _, _, _, _ => .nil
  | (_, .view ..) :: rest, _, _, _, _, hdb, h => runNodes_calm rest _ _ _ _ hdb h
  | (n, .result q cols) :: rest, E, vs, st, db, hdb, h => by
    simp only [calm.go, Bool.and_eq_true] at h
    have h1 : Sized [] ((cols.pick db (vs.plan q)).answer cols (W.at n) db (st 0).choice n).errs :=
      Delivery.picked (P := fun p => Sized [] (p.answer cols (W.at n) db (st 0).choice n).errs)
        (Rel.answer_sized (Rel.calm_errs (w := W.at n) hdb _ h.1 _ (.top n) []))
        fun g _ => Rel.answer_sized (Rel.calm_errs (w := W.at n) hdb _ (by obtain ⟨f, _ | b⟩ := g <;> rfl) _ (.top n) [])
    unfold runNodes
    simp only
    split
    · refine h1.append (runNodes_calm rest _ _ _ _ (fun m hm => ?_) h.2)
      by_cases he : m = n
      · simp only [he, ↓reduceIte, Bool.and_eq_true] at hm
        have : ((cols.pick db (vs.plan q)).run (W.at n) db (st 0).choice n).rows = [] :=
          Delivery.picked (P := fun p => (p.run (W.at n) db (st 0).choice n).rows = []) (Rel.den_bare hdb _ hm.1 _ _ _) fun g hg => by
            have h3 := hm.2
            simp only [Delivery.bare, hg, Option.all_some] at h3
            exact Rel.den_bare hdb _ (by obtain ⟨f, _ | b⟩ := g <;> first | rfl | exact h3) _ _ _
        simp [Database.set, he, Rel.answer, this]
      · simp only [he, ↓reduceIte] at hm
        simpa [Database.set, he] using hdb m hm
    · exact h1

theorem run_calm {W : RunWorld} {E : String → Bool} {nodes : Closure} {target : String} {db : Database} (hdb : db.EmptyAt E)
    (h : nodes.calm E target = true) (st : Nat → Step) : NoSize (run W nodes target st db).errs := by
  suffices Sized [] (run W nodes target st db).errs from fun k hk => nomatch this k hk
  unfold calm at h
  unfold run
  split
  · rename_i hv
    simp only [hv, ↓reduceIte] at h
    split
    · rename_i q hq
      simp only [hq] at h
      exact Rel.answer_sized (Rel.calm_errs hdb _ h _ _ _)
    · exact .single nofun
  · rename_i hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
    split
    · simp only
      split
      · exact runNodes_calm nodes E [] st db hdb h
      · exact Sized.noTable (runNodes_calm nodes E [] st db hdb h)
    · exact .single nofun

/-- The input tables of a declaration, all empty. -/
def emptyInputs (D : Decls) : Database := fun n => if (D.tables n).isSome then some [] else none

theorem emptyInputs_fits (D : Decls) : D.Fits (emptyInputs D) := fun n ts h => ⟨[], by simp [emptyInputs, h], nofun⟩

theorem emptyInputs_required (D : Decls) (required : String → List Nat) : Required required (emptyInputs D) := by
  intro n t h i _ r hr
  unfold emptyInputs at h
  split at h <;> cases h
  cases hr

/-- 題名: Flowtract が生成する前提は、同時に成り立ちうる

**The generated premises can hold together.** In every environment there is a world that conforms
to all contracts, and with the empty input tables every generated premise holds, in every run.

**満たせる契約を、呼び出しの相手ごとに 1 つ宣言し、計算 `calm` が成り立つなら、契約、スキーマ、REQUIRED、大きさの
前提をすべて満たす世界と入力がある。** 作成者が書いた前提 `assume` については、何も言わない。

変数:
* `env` — どのノードにも使う実行の環境。例: 2026-12-22 に始まる実行
* `E` — すべての前提を満たす世界。例: 契約が許す答えを 1 つずつ選んだ世界 -/
theorem premises_together {D : Decls} {nodes : Closure} {target : String} (env : Env) (hn : (D.contracts.map (·.callee)).Nodup)
    (hr : ∀ c ∈ D.contracts, c.Realizable) (hk : (D.contracts.filterMap (·.knows)).Nodup) (hc : nodes.calm (fun n => (D.tables n).isSome) target = true) :
    ∃ E : RunWorld, (∃ F, ∀ n, E.env n = ⟨env.toClock, F⟩) ∧ E.Conforms D.contracts ∧ D.Fits (emptyInputs D) ∧
      (∀ required, Required required (emptyInputs D)) ∧
      ∀ st, ∀ k ∈ sizes nodes target, SizeFits E nodes target (emptyInputs D) st k := by
  obtain ⟨w, he, -, hw⟩ := World.exists_conforming env hn hr hk
  refine ⟨⟨fun _ => env.toClock, w.env.fns, w.ext, fun _ => w.env.fns⟩, ⟨w.env.fns, fun _ => by simp only [RunWorld.env, Fns.mix_self]⟩, fun n => ?_, emptyInputs_fits D, emptyInputs_required D, fun st => ?_⟩
  · rw [← he, show RunWorld.at ⟨fun _ => w.env.toClock, w.env.fns, w.ext, fun _ => w.env.fns⟩ n = w by simp only [RunWorld.at, RunWorld.env, Fns.mix_self]]
    exact hw
  · exact sizes_enough.2 (run_calm (fun n h => by simp [emptyInputs, h]) hc st)

/-- 題名: 証明された要求は、少なくとも空の入力に対して、実際の実行について述べている

**A proved goal is not true for want of a case**: if the premises of the author allow the empty
tables, there is a world in which a run on them succeeds and satisfies the statement. -/
theorem Goal.bites {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (h : Goal D required nodes target assume post) (env : Env) (hn : (D.contracts.map (·.callee)).Nodup)
    (hr : ∀ c ∈ D.contracts, c.Realizable) (hk : (D.contracts.filterMap (·.knows)).Nodup) (hc : nodes.calm (fun n => (D.tables n).isSome) target = true)
    (ha : ∀ E, assume E (emptyInputs D)) :
    ∃ E : RunWorld, E.Conforms D.contracts ∧ Holds E nodes target (emptyInputs D) (post E (emptyInputs D)) :=
  let ⟨E, _, hE, hf, hq, hs⟩ := premises_together env hn hr hk hc
  ⟨E, hE, h.holds hE hf (hq required) (ha E) hs⟩

end Closure

end Flowtract.GoogleSql.Core
