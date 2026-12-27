import Flowtract.GoogleSql.Core.Compare
import Flowtract.GoogleSql.Core.ClockUse
import Flowtract.GoogleSql.Core.Fixed
import Flowtract.GoogleSql.Core.Merge.Variable

/-!
# Flowtract.GoogleSql.Core.DateFilter — a filter from the newest date of a table on

`WHERE d >= (SELECT DATE_SUB(MAX(d), INTERVAL 3 DAY) FROM t)` and `WHERE d >= DATE_SUB((SELECT MAX(d) FROM t), INTERVAL 3 DAY)` are how an incremental model limits what
it reads. `DATE_SUB` fails for a date in the first days of the year 1, so that normal execution needs to know something of the dates in `t`, and `MAX` is computed on the
way also from a part of the rows. In the first form `DATE_SUB` stands in the subquery, in the second in the filter, where the conversion makes a column of the subquery.

* `dateSub_days`, `dateAdd_days` — `DATE_SUB`, `DATE_ADD` with days, of any date in a range;
* `dateOf_timestamp` — the value of `DATE(ts)`;
* `Rel.agg_max_reach` — every value of `SELECT MAX(c) FROM t` that may be computed; `Rel.above_max_reach` — the same above the subquery;
* `Rel.daysBack_safe` — `DATE_SUB` in the subquery does not fail; `Rel.daysBack_above_safe` — nor does a filter with `DATE_SUB` of the subquery; `Rel.daysBack_mem` —
  which rows it keeps.

`Core/Cases/DateWindow.lean` has both on converted plans.
-/

namespace Flowtract.GoogleSql.Core

/-- 題名: `DATE_SUB(d, INTERVAL n DAY)` は、結果が日付の範囲に収まれば失敗せず、`n` 日前の日付になる

変数:
* `h` — `d` が日付の範囲にあること。型の付いた行から出る
* `r` — 結果が日付の範囲にあること。例: `n = 3` なら、0001-01-04 以後の日付 -/
theorem dateSub_days {env : Env} {d n : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) (hn : InInt64 n) (r : dateMin ≤ d - n ∧ d - n ≤ dateMax) :
    Fn.app env (.lib (.time (.unshift .day))) [some (.date d), some (.int n)] = .ok (some (.date (d - n))) :=
  (Checked.on_eq (f := TimeFn.unshift .day) (ts := [.date, .int64]) (u := .date) (ds := [.date d, .int n]) (by decide) ⟨h, hn, trivial⟩).trans
    (ite_eq_left (show dateMin ≤ d + -n ∧ d + -n ≤ dateMax from r))

/-- 題名: `DATE_ADD(d, INTERVAL n DAY)` は、結果が日付の範囲に収まれば失敗せず、`n` 日後の日付になる -/
theorem dateAdd_days {env : Env} {d n : Int} (h : dateMin ≤ d ∧ d ≤ dateMax) (hn : InInt64 n) (r : dateMin ≤ d + n ∧ d + n ≤ dateMax) :
    Fn.app env (.lib (.time (.shift .day))) [some (.date d), some (.int n)] = .ok (some (.date (d + n))) :=
  (Checked.on_eq (f := TimeFn.shift .day) (ts := [.date, .int64]) (u := .date) (ds := [.date d, .int n]) (by decide) ⟨h, hn, trivial⟩).trans (ite_eq_left r)

/-- 題名: `DATE(ts)` は失敗せず、UTC での日付になる

日付は 1970-01-01 からの日数、時刻は同じ日の 0 時からのマイクロ秒なので、割り算（切り捨て）で決まる。

変数:
* `h` — `t` が TIMESTAMP の範囲にあること。型の付いた行から出る -/
theorem dateOf_timestamp {env : Env} {t : Int} (h : timestampMin ≤ t ∧ t ≤ timestampMax) :
    Fn.app env (.lib (.time .dateOf)) [some (.timestamp t)] = .ok (some (.date (t / dayMicros))) :=
  (Checked.on_eq (f := TimeFn.dateOf) (ts := [.timestamp]) (u := .date) (ds := [.timestamp t]) (by decide) ⟨h, trivial⟩).trans (ite_eq_left (TimeFn.day_range h))

/-! ### MAX of a whole table -/

private theorem fullRows_mem : ∀ {cs : List Cells} {rs : List Row}, fullRows? cs = some rs → ∀ r ∈ rs, ∃ c ∈ cs, fullRow? c = some r
  | [], rs, h, r, hr => by simp [fullRows?] at h; subst h; cases hr
  | c :: cs, rs, h, r, hr => by
    unfold fullRows? at h
    split at h
    · rename_i r' rs' h1 h2
      cases h
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨c, List.mem_cons_self, h1⟩
      · obtain ⟨c', hc, e⟩ := fullRows_mem h2 r hr; exact ⟨c', List.mem_cons_of_mem _ hc, e⟩
    · cases h

variable {w : World} {db : Database} {ch : Choice} {s : Site} {old : Table}

/-- 意味: `SELECT MAX(列 k) FROM t` の、計算されうる行 `c`。まだ値が無いか、NULL か、`t` のどれかの行の値である。 -/
def OneOf (t : Table) (k : Nat) (c : Cells) : Prop := c = [none] ∨ c = [some none] ∨ ∃ r ∈ t, ∃ v, r[k]? = some v ∧ c = [some v]

private theorem extreme_of {le : Value → Value → Bool} {k : Nat} {l : List Value} (h : ∀ v ∈ l, ∃ r ∈ old, r[k]? = some v) : OneOf old k [some (extreme le l)] := by
  by_cases e : extreme le l = none
  · exact .inr (.inl (by rw [e]))
  · obtain ⟨r, hr, h⟩ := h _ (extreme_mem e); exact .inr (.inr ⟨r, hr, _, h, rfl⟩)

/-- 題名: `SELECT MAX(列) FROM t` を計算する途中の値も、まだ無いか、NULL か、`t` のどれかの行の値である

**The values an expression above MAX may meet**, also with an error elsewhere and before all rows are read. `Rel.agg_max` says more of the value in the end.

変数:
* `hd` — 集計が読む行は、どれも `old` の行である。テーブルを読むだけなら `Rel.scan_reach`
* `hk` — どの行にも列 `k` がある -/
theorem Rel.agg_max_reach {k : Nat} {q : Rel} {out c : Cells} (hd : ∀ c ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach, ∃ r ∈ old, c = r.full)
    (hk : ∀ r ∈ old, k < r.length) (hc : c ∈ ((Rel.agg [] [⟨.max, [.col k]⟩] q).den w db ch s out).reach) : OneOf old k c := by
  simp only [Rel.den] at hc
  generalize q.den w db (ch.kid 0) (s.at 0) out = d at hc hd
  have cell : ∀ r ∈ old, ((Expr.col k).eval w.env out r.full).cell = r[k]? := fun r hr => by
    have e : r[k]? = some (r[k]'(hk r hr)) := List.getElem?_eq_getElem (hk r hr)
    rw [e, Expr.eval, cellAt_full e]; rfl
  have run : ∀ (i : Nat) (rs : List Row), (∀ r ∈ rs, ∃ r' ∈ old, r'[k]? = some (r.headD none)) →
      OneOf old k [some (AggFn.max.run w ((s.at (1 + 0)).at i) (ch.here.order (i * 1 + 0)) rs).val] := fun i rs h => by
    refine extreme_of (le := fun a b => b.le a) fun v hv => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    exact h r (((ch.here.order _).perm _).mem_iff.1 hr)
  have early : ∀ (i : Nat) (g : List Cells), (∀ c ∈ g, ∃ r ∈ old, c = r.full) →
      OneOf old k [(Den.onCellRows (exprsOf w.env out [.col k]) (fun rs => AggFn.max.run w ((s.at (1 + 0)).at i) (ch.here.order (i * 1 + 0)) rs) g).cell] := fun i g hg => by
    unfold Den.onCellRows
    split
    · rename_i rs hrs
      refine run i rs fun r hr => ?_
      obtain ⟨c, hc, h⟩ := fullRows_mem hrs r hr
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      obtain ⟨r', hr', rfl⟩ := hg c' hc'
      rw [cellsOf, exprsOf, List.map_map, List.map_singleton, Function.comp_apply, cell r' hr', List.getElem?_eq_getElem (hk r' hr')] at h
      cases h
      exact ⟨r', hr', List.getElem?_eq_getElem (hk r' hr')⟩
    · exact .inl rfl
  have sub : ∀ {b : Bool} {p : Part}, ∀ c ∈ (d.settle b p).reach, ∃ r ∈ old, c = r.full := fun c h => hd c (Den.settle_reach_mem h)
  have lates : ∀ {b : Bool} {p : Part} {i : Nat} {x : (Cells × List Cells) × Nat}, x ∈ (Den.groups (cellsOf (exprsOf w.env out [])) (d.settle b p).late).zipIdx →
      OneOf old k (x.1.1 ++ ((aggSpec w [⟨.max, [.col k]⟩] ch s out).early i x.1.2).map (·.cell)) := fun {b p i x} hx => by
    have hg := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨⟨r, -, h1⟩, h2⟩ := Den.mem_groups hg
    rw [← h1]
    exact early i x.1.2 fun c hc => sub c (Den.mem_reach.2 (.inr (.inl (by rw [h2] at hc; exact (Den.mem_groupOf.1 hc).1))))
  rcases Den.mem_reach.1 hc with ⟨r, hr, rfl⟩ | hc | hc
  · simp only [Den.agg, List.mem_map] at hr
    obtain ⟨-, ⟨x, hx, rfl⟩, rfl⟩ := hr
    have hg := List.fst_mem_of_mem_zipIdx hx
    split at hg
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (List.mem_singleton.1 hg)
      rw [e1, e2]
      refine run x.2 _ fun r hr => ?_
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      obtain ⟨r'', h1, h2⟩ := sub _ (Den.mem_reach.2 (.inl ⟨r', hr', rfl⟩))
      obtain rfl : r' = r'' := (List.map_inj_right fun _ _ e => Option.some.inj e).1 h2
      refine ⟨r', h1, ?_⟩
      have e : r'[k]? = some (r'[k]'(hk r' h1)) := List.getElem?_eq_getElem (hk r' h1)
      show _ = some ((Expr.col k).eval w.env out r'.full).val
      rw [e, Expr.eval, cellAt_full e]; rfl
    · cases hg
  · simp only [Den.agg, List.mem_map] at hc
    obtain ⟨-, ⟨x, hx, rfl⟩, rfl⟩ := hc
    exact lates hx
  · simp only [Den.agg, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨-, ⟨x, hx, rfl⟩, rfl⟩ | ⟨c, -, rfl⟩
    · exact lates hx
    · exact .inl rfl

/-- 題名: `(SELECT MAX(列) FROM t)` の値を足した行の上で計算する式が出会うのは、元の行か、まだ何も無い行に、その値を付けたものだけである

**The rows a filter above the subquery may meet.** The value added is again not there yet, NULL, or that of a row of `t`: also where the rows of the subquery are
dropped first.

変数:
* `q` — 外側の行を持つ問い合わせ
* `n` — その列の数 -/
theorem Rel.above_max_reach {T : String} {k n : Nat} {q : Rel} {out c : Cells} (hT : db T = some old) (hk : ∀ r ∈ old, k < r.length)
    (hc : c ∈ ((Rel.apply .scalar n (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).den w db ch s out).reach) :
    ∃ (y : Cells) (x : Cell), (y ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach ∨ y = absent n) ∧ OneOf old k [x] ∧ c = y ++ [x] := by
  have head : ∀ {ch : Choice} {s : Site} {out c : Cells}, c ∈ ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db ch s out).reach → OneOf old k [c.headD none] := by
    intro ch s out c h
    have h := Rel.agg_max_reach (old := old) (fun c h => Rel.scan_reach hT h) hk h
    rcases h with rfl | rfl | ⟨r, hr, v, e, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨r, hr, v, e, rfl⟩)
  have more : ∀ {ch : Choice} {s : Site} {out : Cells} {x : Cell}, x ∈ Den.subMore .scalar ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db ch s out) → OneOf old k [x] := by
    intro ch s out x h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact head hc
  have value : ∀ (ch : Choice) (s : Site) (out : Cells), OneOf old k [(Den.subVal .scalar ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db ch s out)).cell] := by
    intro ch s out
    have h : ∀ r ∈ ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db ch s out).rows, _ := fun r hr => head (Den.rows_reach hr)
    generalize (Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db ch s out = d at h
    simp only [Den.subVal]
    split
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · rename_i r e
        have h := h r (by rw [e]; exact List.mem_singleton.2 rfl)
        cases r with
        | nil => exact .inr (.inl rfl)
        | cons v r => exact h
      · exact .inl rfl
  have gone : ∀ (ch : Choice) (s : Site) (out : Cells), ∀ x ∈ subGone w .scalar (Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)) ch s out, OneOf old k [x] := by
    intro ch s out x h
    unfold subGone at h
    split at h
    · obtain rfl := List.mem_singleton.1 h
      have e : (ch.here.order (1 * 1 + 0)).run ([] : List Row) = [] := ((ch.here.order _).perm []).eq_nil
      refine .inr (.inl ?_)
      show [some (extreme (fun a b => b.le a) (((ch.here.order (1 * 1 + 0)).run ([] : List Row)).map (·.headD none)))] = _
      rw [e]; rfl
    · cases h
  simp only [Rel.den, Den.apply] at hc
  have core := fun c => Den.append_reach
    (one := fun i c => Den.subVal .scalar ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
    (more := fun i c => Den.subMore .scalar ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c) ++
      subGone w .scalar (Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)) (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c)
    (part := ch.here.part) (place := ch.here.place) (d := q.den w db (ch.kid 0) (s.at 0) out) (P := fun x => OneOf old k [x]) (c := c)
    (fun i x => value _ _ _) (fun i x a ha => (List.mem_append.1 ha).elim more (gone _ _ _ a)) (.inl rfl)
  have core : ∀ c ∈ _, ∃ (y : Cells) (x : Cell), (y ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach ∨ y = absent n) ∧ OneOf old k [x] ∧ c = y ++ [x] :=
    fun c h => let ⟨x, hx, v, hv, e⟩ := core c h; ⟨x, v, .inl hx, hv, e⟩
  rcases Den.mem_reach.1 hc with h | h | h
  · exact core _ (Den.mem_reach.2 (.inl h))
  · exact core _ (Den.mem_reach.2 (.inr (.inl h)))
  · rcases List.mem_append.1 h with h | h
    · exact core _ (Den.mem_reach.2 (.inr (.inr h)))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ⟨_, _, .inr rfl, more (ch := ch.kid 1) (s := (s.at 1).at 0) (out := absent n) hx, rfl⟩

/-! ### Some days before it -/

/-- 意味: `DATE_SUB(列 i, INTERVAL n DAY)`。 -/
abbrev daysBack (i : Nat) (n : Int) : Expr := .call (.lib (.time (.unshift .day))) [.col i, .lit .int64 (some (.int n))]

private theorem daysBack_errs {k i : Nat} {n : Int} {out c : Cells} {x : Cell} (hc : c[i]? = some x) (hx : OneOf old k [x])
    (h : ∀ r ∈ old, r[k]? = some none ∨ ∃ d, r[k]? = some (some (.date d)) ∧ dateMin + n ≤ d ∧ d ≤ dateMax) (h0 : 0 ≤ n) (hn : InInt64 n) :
    ((daysBack i n).eval w.env out c).errs = [] := by
  simp only [Expr.eval, Expr.evalList, cellAt, hc]
  rcases hx with e | e | ⟨r, hr, v, hv, e⟩ <;> cases e
  · rfl
  · rfl
  · rcases h r hr with e | ⟨d, e, h1, h2⟩ <;> rw [hv] at e <;> cases e
    · rfl
    · simp only [EDen.call, EDen.pure, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte,
        dateSub_days (env := w.env) (d := d) (n := n) ⟨by omega, h2⟩ hn ⟨by omega, by omega⟩, EDen.ofRes]
      rfl

/-- 題名: `(SELECT DATE_SUB(MAX(d), INTERVAL n DAY) FROM t)` は、`t` の日付がどれも `n` 日戻せるなら、失敗しない

**The date filter of an incremental model, with `DATE_SUB` in the subquery.** With `DATE_SUB` around the subquery take `Rel.daysBack_above_safe`. That the dates of the
table before the run are not from the first days of the year 1 is a premise the author states (`Flowtract.Verify.stateSatisfies`): no type and no statement says it.

変数:
* `T`、`k` — 読むテーブルと、日付の列の番号
* `n` — 日数。例: 3
* `h` — どの行の日付も、NULL か、`n` 日前が日付の範囲にあるもの -/
theorem Rel.daysBack_safe {T : String} {k : Nat} {n : Int} {out : Cells} (hT : db T = some old)
    (h : ∀ r ∈ old, r[k]? = some none ∨ ∃ d, r[k]? = some (some (.date d)) ∧ dateMin + n ≤ d ∧ d ≤ dateMax) (h0 : 0 ≤ n := by decide) (hn : InInt64 n := by decide) :
    ExprsSafe w.env out [.call (.lib (.time (.unshift .day))) [.col 0, .lit .int64 (some (.int n))]]
      ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db ch s out).reach := by
  intro e he _ c hc
  obtain rfl := List.mem_singleton.1 he
  have hk : ∀ r ∈ old, k < r.length := fun r hr => by
    rcases h r hr with h | ⟨_, h, -⟩ <;> exact (List.getElem?_eq_some_iff.1 h).1
  have hx := Rel.agg_max_reach (old := old) (fun c h => Rel.scan_reach hT h) hk hc
  have hc : ∃ x, c = [x] := by rcases hx with rfl | rfl | ⟨_, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
  obtain ⟨x, rfl⟩ := hc
  rw [daysBack_errs rfl hx h h0 hn]; exact .nil

/-- 題名: `DATE_SUB((SELECT MAX(d) FROM t), INTERVAL n DAY)` を含む条件は、`t` の日付がどれも `n` 日戻せるなら、失敗しない

**The date filter of an incremental model, with `DATE_SUB` around the subquery.** The conversion makes the subquery a column behind those of the rows `q`, and the condition `p`
reads this column. That nothing else in `p` can fail, `ok` and `parts` see from its form (if something else can, `exprsSafe_inner` and `Rel.above_max_reach` do the same); that rests on the types of the rows (`hw`, `hg`, which the goal gives, and `ht`).

変数:
* `T`、`k` — 副問い合わせが読むテーブルと、日付の列の番号
* `n` — 日数。例: 3
* `q`、`m` — 外側の行を持つ問い合わせと、その列の数。副問い合わせの値は、列 `m` になる
* `p` — WHERE の条件
* `h` — どの行の日付も、NULL か、`n` 日前が日付の範囲にあるもの
* `parts` — `p` の中で失敗しうる呼び出しが `DATE_SUB(列 m, INTERVAL n DAY)` だけであること。計算（`rfl`）で示せる -/
theorem Rel.daysBack_above_safe {D : Decls} {T : String} {k m : Nat} {n : Int} {q : Rel} {p : Expr} {ts us : List SqlType} (hw : w.Conforms D.contracts) (hg : D.Given db)
    (hT : db T = some old) (h : ∀ r ∈ old, r[k]? = some none ∨ ∃ d, r[k]? = some (some (.date d)) ∧ dateMin + n ≤ d ∧ d ≤ dateMax)
    (ht : (Rel.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).type? D [] = some ts := by rfl) (hm : ts.length = m + 1 := by rfl)
    (hp : Expr.types? [] ts [p] = some us := by rfl) (ok : Expr.mildInAll Expr.inner [p] = true := by rfl) (parts : Expr.partsInAll Expr.inner [p] = [daysBack m n] := by rfl)
    (h0 : 0 ≤ n := by decide) (hn : InInt64 n := by decide) :
    ExprsSafe w.env (Row.full []) [p] ((Rel.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).den w db ch s (Row.full [])).reach := by
  have none' : CellsTyped (Row.full []) [] := trivial
  have ty : ∀ c ∈ ((Rel.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).den w db ch s (Row.full [])).reach, CellsTyped c ts :=
    Rel.den_given hw hg _ ht ch s none'
  refine exprsSafe_inner none' ty hp ok fun e he c hc => ?_
  rw [parts] at he
  obtain rfl := List.mem_singleton.1 he
  have hk : ∀ r ∈ old, k < r.length := fun r hr => by
    rcases h r hr with h | ⟨_, h, -⟩ <;> exact (List.getElem?_eq_some_iff.1 h).1
  have len := (ty c hc).length
  obtain ⟨y, x, -, hx, rfl⟩ := Rel.above_max_reach hT hk hc
  have : y.length = m := by simpa [hm] using len
  exact daysBack_errs (by rw [← this]; simp) hx h h0 hn

/-! ### The rows from there on -/

private theorem date_reads {us : List SqlType} {k : Nat} (hk : us[k]? = some .date) {r : Row} (h : r.Typed us) :
    r[k]? = some none ∨ ∃ d, r[k]? = some (some (.date d)) ∧ dateMin ≤ d ∧ d ≤ dateMax := by
  obtain ⟨u, hu, tu⟩ := h.get hk
  rcases Value.date_cases tu with rfl | ⟨d, rfl⟩
  · exact .inl hu
  · exact .inr ⟨d, hu, by simpa [Value.HasType, Datum.HasType] using tu⟩

/-- The value beside a row, where nothing fails: NULL if the table has no date, otherwise the newest date. -/
private theorem newest_beside {T : String} {us : List SqlType} {k m : Nat} {q : Rel} (hT : db T = some old) (typed : ∀ r ∈ old, r.Typed us)
    (hk : us[k]? = some .date) (h : ((Rel.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).den w db ch s (Row.full [])).errs = []) :
    let one := fun x : Row × Nat => (Den.subVal .scalar ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full)).val
    ((Rel.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).den w db ch s (Row.full [])).rows =
        (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).rows.zipIdx.map (fun x => x.1 ++ [one x]) ∧
      ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).rows.zipIdx,
        (one x = none ∧ ∀ r ∈ old, ∀ d, r[k]? ≠ some (some (.date d))) ∨
        ∃ d, one x = some (.date d) ∧ (∃ r ∈ old, r[k]? = some (some (.date d))) ∧ ∀ r ∈ old, ∀ d', r[k]? = some (some (.date d')) → d' ≤ d := by
  intro one
  obtain ⟨-, sub, rows⟩ := Rel.apply_rows (o := []) h
  refine ⟨rows, fun x hx => ?_⟩
  have wide : ∀ r ∈ old, k < r.length := fun r hr => by
    obtain ⟨u, hu, -⟩ := (typed r hr).get hk; exact (List.getElem?_eq_some_iff.1 hu).1
  have big := fun v => Rel.newest_val (v := v) hT (sub x hx)
  have here : x.1 ++ [one x] ∈ _ := rows ▸ List.mem_map_of_mem (f := fun x : Row × Nat => x.1 ++ [one x]) hx
  obtain ⟨y, c, -, new, e⟩ := Rel.above_max_reach hT wide (Den.rows_reach here)
  have e : some (one x) = c := by simpa [Row.full] using congrArg List.getLast? e
  subst e
  change ∀ v : Value, _ → _ → Value.le v (one x) = true at big
  generalize one x = v at big new
  have none_of : v = none → ∀ r ∈ old, ∀ d, r[k]? ≠ some (some (.date d)) := fun e r hr d hd => by
    have := big _ ⟨r, hr, hd⟩ rfl
    rw [e] at this
    simp [Value.le, Value.key] at this
  rcases new with h | h | ⟨r, hr, u, hu, h⟩
  · cases h
  · cases h; exact .inl ⟨rfl, none_of rfl⟩
  · cases h
    rcases date_reads hk (typed r hr) with e | ⟨d, e, -, -⟩ <;> cases hu.symm.trans e
    · exact .inl ⟨rfl, none_of rfl⟩
    · refine .inr ⟨d, rfl, ⟨r, hr, e⟩, fun r' hr' d' h' => ?_⟩
      have := big _ ⟨r', hr', h'⟩ rfl
      simp only [Value.le, Value.key, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      have h : ("" : String) ≤ "" := Std.le_refl _
      grind

/-- 題名: `WHERE d >= DATE_SUB((SELECT MAX(d) FROM t), INTERVAL n DAY)` に残るのは、`t` に日付があり、そのどれからも `n` 日より前でない日付の行である

**Which rows an incremental model reads**: without a date in `t`, none, so that a table that is there and empty stays empty. The rows below the filter have the newest
date beside them; `Rel.project_rows` takes it away again where the plan has the select list above.

**Not stated**: a row whose date is NULL (`hd` asks for a date; the comparison is NULL and the filter drops the row), and a filter with further conditions, joined by AND or by OR
(`hp` asks for this one alone).

変数:
* `T`、`old`、`us`、`k` — 最も新しい日付を読むテーブルと、その行、列の型、日付の列の番号
* `q`、`m`、`c` — 絞る前の行を持つ問い合わせと、その列の数、比べる日付の列の番号
* `low` — 前からの日付が、どれも `n` 日戻せること。型からは出ない。作成者が前提として書く
* `hp` — 条件の形。AND の中に 1 つだけ在る形で書かれることもある
* `h` — フィルタが失敗しないこと
* `r`、`d` — 絞る前の行と、その日付 -/
theorem Rel.daysBack_mem {T : String} {us : List SqlType} {k c m : Nat} {n : Int} {q : Rel} {p : Expr} (hT : db T = some old)
    (typed : ∀ r ∈ old, r.Typed us) (hk : us[k]? = some .date) (low : ∀ r ∈ old, ∀ d, r[k]? = some (some (.date d)) → dateMin + n ≤ d)
    (h : ((Rel.filter p (.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q)).den w db ch s (Row.full [])).errs = [])
    {r : Row} (hr : r ∈ (q.den w db ((ch.kid 0).kid 0) ((s.under p.drops).at 0) (Row.full [])).rows)
    (hm : r.length = m) {d : Int} (hd : r[c]? = some (some (.date d))) (hp : p = .call .le [daysBack m n, .col c] ∨ p = .conn false [.call .le [daysBack m n, .col c]] := by first | exact .inl rfl | exact .inr rfl)
    (h0 : 0 ≤ n := by decide) (hn : InInt64 n := by decide) :
    (∃ v, r ++ [v] ∈ ((Rel.filter p (.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q)).den w db ch s (Row.full [])).rows) ↔
      (∃ a ∈ old, ∃ e, a[k]? = some (some (.date e))) ∧ ∀ a ∈ old, ∀ e, a[k]? = some (some (.date e)) → e - n ≤ d := by
  obtain ⟨h1, r1⟩ := Rel.filter_rows (o := []) h
  obtain ⟨r2, val⟩ := newest_beside hT typed hk h1
  let e : Value → EDen := fun v => EDen.call (cmp leD) [EDen.call (Fn.app w.env (.lib (.time (.unshift .day)))) [.pure v, .pure (some (.int n))], .pure (some (.date d))]
  have test : ∀ v : Value, p.eval w.env (Row.full []) (r ++ [v]).full = e v ∨ p.eval w.env (Row.full []) (r ++ [v]).full = EDen.conn false [e v] := by
    intro v
    have e1 : (r ++ [v])[m]? = some v := by simp [← hm]
    have e2 : (r ++ [v])[c]? = some (some (.date d)) := by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1, hd]
    rcases hp with rfl | rfl
    · exact .inl (by simp only [Expr.eval, Expr.evalList, cellAt_full e1, cellAt_full e2]; rfl)
    · exact .inr (by simp only [Expr.eval, Expr.evalList, cellAt_full e1, cellAt_full e2]; rfl)
  have date : ∀ e' : Int, (∃ a ∈ old, a[k]? = some (some (.date e'))) →
      (p.eval w.env (Row.full []) (r ++ [some (Datum.date e')]).full).val.isTrue = decide (e' - n ≤ d) := by
    rintro e' ⟨a, ha, he⟩
    have up : e' ≤ dateMax := by
      rcases date_reads hk (typed a ha) with x | ⟨d', x, -, h2⟩ <;> cases he.symm.trans x
      exact h2
    have lo := low a ha e' he
    rcases test (some (.date e')) with t | t <;> rw [t] <;> by_cases x : e' - n ≤ d <;>
      simp [e, EDen.call, EDen.pure, EDen.ofRes, dateSub_days (env := w.env) (d := e') (n := n) ⟨by omega, up⟩ hn ⟨by omega, by omega⟩, cmp, strict2, leD, EDen.conn, EDen.is,
        Value.isTrue, x]
  rw [r1, r2]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hv, ht⟩ := List.mem_filter.1 hv
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hv
    obtain ⟨-, e⟩ := List.append_inj' e rfl
    obtain rfl := List.singleton_inj.1 e
    rcases val x hx with ⟨e, -⟩ | ⟨e, e', hin, all⟩
    · rw [e] at ht; rcases test none with t | t <;> rw [t] at ht <;> cases ht
    · rw [e', date e hin] at ht
      have ht := of_decide_eq_true ht
      exact ⟨hin.imp fun a h => ⟨h.1, e, h.2⟩, fun a ha e2 h2 => by have := all a ha e2 h2; omega⟩
  · rintro ⟨⟨a, ha, e, he⟩, all⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    have hx := List.mk_mem_zipIdx_iff_getElem?.2 hi
    refine ⟨_, List.mem_filter.2 ⟨List.mem_map_of_mem hx, ?_⟩⟩
    rcases val _ hx with ⟨-, no⟩ | ⟨e, e', hin, -⟩
    · exact absurd he (no a ha e)
    · obtain ⟨a, ha, he⟩ := hin
      show Value.isTrue (EDen.val (Expr.eval _ _ (r ++ [_]).full _)) = true
      rw [e', date e ⟨a, ha, he⟩]
      exact decide_eq_true (all a ha e he)

end Flowtract.GoogleSql.Core
