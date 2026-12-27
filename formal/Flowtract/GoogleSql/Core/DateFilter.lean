import Flowtract.GoogleSql.Core.Compare
import Flowtract.GoogleSql.Core.ClockUse

/-!
# Flowtract.GoogleSql.Core.DateFilter — a filter from the newest date of a table on

`WHERE d >= DATE_SUB((SELECT MAX(d) FROM t), INTERVAL 3 DAY)` is how an incremental model limits what it reads. `DATE_SUB` fails for a date in the first days of the
year 1, so that normal execution needs to know something of the dates in `t`, and `MAX` is computed on the way also from a part of the rows.

* `dateSub_days`, `dateAdd_days` — `DATE_SUB`, `DATE_ADD` with days, of any date in a range;
* `dateOf_timestamp`, `day_mono` — the value of `DATE(ts)`, and that a later time has no earlier date;
* `Rel.agg_max_reach` — every value of `SELECT MAX(c) FROM t` that may be computed;
* `Rel.daysBack_safe` — both together: the filter above does not fail.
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

/-- 題名: 後の時刻の日付は、前の時刻の日付より前にならない -/
theorem day_mono {t u : Int} (h : t ≤ u) : t / dayMicros ≤ u / dayMicros := Int.ediv_le_ediv (by decide) h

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

private theorem agg_extreme_reach {f : AggFn} {le : Value → Value → Bool} (hf : ∀ s ord rows, (f.run w s ord rows).val = extreme le ((ord.run rows).map (·.headD none)))
    (hl : ∀ s ord rows, (f.run w s ord rows).cell = some (f.run w s ord rows).val) {k : Nat} {q : Rel} {out c : Cells} (hd : ∀ c ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach, ∃ r ∈ old, c = r.full) (hk : ∀ r ∈ old, k < r.length)
    (hc : c ∈ ((Rel.agg [] [⟨f, [.col k]⟩] q).den w db ch s out).reach) : OneOf old k c := by
  simp only [Rel.den] at hc
  generalize q.den w db (ch.kid 0) (s.at 0) out = d at hc hd
  have cell : ∀ r ∈ old, ((Expr.col k).eval w.env out r.full).cell = r[k]? := fun r hr => by
    have e : r[k]? = some (r[k]'(hk r hr)) := List.getElem?_eq_getElem (hk r hr)
    rw [e, Expr.eval, cellAt_full e]; rfl
  have run : ∀ (i : Nat) (rs : List Row), (∀ r ∈ rs, ∃ r' ∈ old, r'[k]? = some (r.headD none)) →
      OneOf old k [some (f.run w ((s.at (1 + 0)).at i) (ch.here.order (i * 1 + 0)) rs).val] := fun i rs h => by
    rw [hf]
    refine extreme_of fun v hv => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    exact h r (((ch.here.order _).perm _).mem_iff.1 hr)
  have early : ∀ (i : Nat) (g : List Cells), (∀ c ∈ g, ∃ r ∈ old, c = r.full) →
      OneOf old k [(Den.onCellRows (exprsOf w.env out [.col k]) (fun rs => f.run w ((s.at (1 + 0)).at i) (ch.here.order (i * 1 + 0)) rs) g).cell] := fun i g hg => by
    unfold Den.onCellRows
    split
    · rename_i rs hrs
      rw [hl]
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
      OneOf old k (x.1.1 ++ ((aggSpec w [⟨f, [.col k]⟩] ch s out).early i x.1.2).map (·.cell)) := fun {b p i x} hx => by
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

/-- 題名: `SELECT MAX(列) FROM t` を計算する途中の値も、まだ無いか、NULL か、`t` のどれかの行の値である

**The values an expression above MAX may meet**, also with an error elsewhere and before all rows are read. `Rel.agg_max` says more of the value in the end.

変数:
* `hd` — 集計が読む行は、どれも `old` の行である。テーブルを読むだけなら `Rel.scan_reach`
* `hk` — どの行にも列 `k` がある -/
theorem Rel.agg_max_reach {k : Nat} {q : Rel} {out c : Cells} (hd : ∀ c ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach, ∃ r ∈ old, c = r.full)
    (hk : ∀ r ∈ old, k < r.length) (hc : c ∈ ((Rel.agg [] [⟨.max, [.col k]⟩] q).den w db ch s out).reach) : OneOf old k c :=
  agg_extreme_reach (le := fun a b => b.le a) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd hk hc

/-- 題名: `SELECT MIN(列) FROM t` を計算する途中の値も、まだ無いか、NULL か、`t` のどれかの行の値である -/
theorem Rel.agg_min_reach {k : Nat} {q : Rel} {out c : Cells} (hd : ∀ c ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach, ∃ r ∈ old, c = r.full)
    (hk : ∀ r ∈ old, k < r.length) (hc : c ∈ ((Rel.agg [] [⟨.min, [.col k]⟩] q).den w db ch s out).reach) : OneOf old k c :=
  agg_extreme_reach (le := fun a b => a.le b) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd hk hc

/-- 題名: `DATE_SUB((SELECT MAX(d) FROM t), INTERVAL n DAY)` は、`t` の日付がどれも `n` 日戻せるなら、失敗しない

**The date filter of an incremental model.** That the dates of the table before the run are not from the first days of the year 1 is a premise the author states
(`Flowtract.Verify.stateSatisfies`): no type and no statement says it.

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
  rcases Rel.agg_max_reach (old := old) (fun c h => Rel.scan_reach hT h) hk hc with rfl | rfl | ⟨r, hr, v, hv, rfl⟩
  · exact fun e he => absurd (show e ∈ ([] : List Err) from he) nofun
  · exact fun e he => absurd (show e ∈ ([] : List Err) from he) nofun
  · rcases h r hr with e | ⟨d, e, h1, h2⟩ <;> rw [hv] at e <;> cases e
    · exact fun e he => absurd (show e ∈ ([] : List Err) from he) nofun
    · intro e he
      simp only [Expr.eval, Expr.evalList, cellAt, EDen.call, EDen.pure, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.getElem?_cons_zero, Bool.and_self,
        ↓reduceIte, dateSub_days (env := w.env) (d := d) (n := n) ⟨by omega, h2⟩ hn ⟨by omega, by omega⟩, EDen.ofRes] at he
      cases he

end Flowtract.GoogleSql.Core
