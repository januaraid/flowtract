import Flowtract.GoogleSql.Tree.Aging
import Flowtract.GoogleSql.Core.Lemmas
import Flowtract.GoogleSql.Core.ClockUse

/-!
# Flowtract.GoogleSql.Tree.Kept — the rows that have not expired are still there: what an author uses

Where a statement reads a table whose old partitions expire, the formal model has a filter over the table: its condition is TRUE for a row whose partition
cannot have expired, and TRUE or FALSE, undetermined, for any other (`Aging.cond`; what may be TRUE or FALSE is a comparison with a random number, which stands
in a column of its own). `Aging.survivors` is this part of a plan as the goals have it (`Rel.push`: the condition is an AND of one operand); an author names it
in a proof instead of the long expression, since both are the same by definition.

* `Aging.survivors_mem`: a row whose partition stays (`Aging.stays`) is among the rows of the filter;
* `Aging.survivors_from`: every row of the filter is a row of the table, with the three undetermined values behind it;
* `Aging.survivors_risks`: the filter adds nothing that can fail;
* `Aging.stays_day`: for a table partitioned by day, which days stay;
* `Aging.stays_before`: what stays for a later statement of the run stayed for the earlier ones.
-/

namespace Flowtract.GoogleSql.Tree.Aging

open Core (Value Err World Datum TimePart SqlType Rel Row Cells Choice Site Database EDen Clock)

/-- 意味: 消えうる行で、TRUE か FALSE のどちらにもなりうる条件。列 `k` の乱数が 0.5 より小さいこと。 -/
def loose (k : Nat) : Core.Expr := .call .lt [.col k, .lit .float64 (some (.float (.ofBits 4602678819172646912)))]

/-- 意味: 期限のあるテーブルを読む走査の条件。分割の列は列 `i`、乱数の列は `k` から 3 つ。期限に達していない分割の行では TRUE、そのほかの行では、TRUE と FALSE の
どちらにもなりうる。

例: 日ごとの分割で期限が 30 日なら、文を始めた日の 28 日前の行では TRUE。 -/
def asked (a : Aging) (i k : Nat) : Core.Expr :=
  .ite (.call .le [.lit .date (some (.date firstDay)), .call (.lib (.time .dateOf)) [.col i]])
    (.ite (.call .le [.call (.lib (.time .dateOf)) [.col i], .lit .date (some (.date lastDay))])
      (.ite (.call .le [.call (.lib (.time .datetimeOf)) [.call (.lib (.time (.trunc a.unit)))
          [.safe (.lib (.time (.shift .microsecond))) [.call .now [], .lit .int64 (some (.int (slack - a.kept)))]]],
          .call (.lib (.time .datetimeOf)) [.col i]])
        (.lit .bool (some (.bool true))) (loose k)) (loose (k + 1))) (loose (k + 2))

/-- 意味: 行のそれぞれの後ろに、0 以上 1 未満の、決まっていない数を 1 つ加えたもの。 -/
def drawn (q : Rel) : Rel := .window [] [] (.pos (.fresh .rand) 0 none []) [] q

/-- 意味: 期限のあるテーブルの行 `q`（分割の列は列 `i`、列の数は `k`）のうち、消えずに読まれる行。期限に達していない分割の行は、すべて残る。 -/
def survivors (a : Aging) (i k : Nat) (q : Rel) : Rel := .filter (.conn false [a.asked i k]) (drawn (drawn (drawn q)))

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row}

private theorem call_pure {f : List Value → Except Err Value} {vs : List Value} {v : Value} (h : f vs = .ok v) : EDen.call f (vs.map .pure) = .pure v := by
  have h1 : (vs.map EDen.pure).flatMap (·.errs) = [] := by simp [EDen.pure]
  have h2 : (vs.map EDen.pure).all (·.ok) = true := by simp [EDen.pure]
  have h3 : (vs.map EDen.pure).map (·.val) = vs := by simp [EDen.pure, Function.comp_def]
  unfold EDen.call
  rw [h1, h2, h3, h]; rfl

private theorem safe_pure {f : List Value → Except Err Value} {vs : List Value} {v : Value} (h : f vs = .ok v) : EDen.safeCall f (vs.map .pure) = .pure v :=
  call_pure (by rw [h]; rfl)

/-- 題名: 期限に達していない分割の行では、走査の条件は TRUE である

変数:
* `a` — 分割の期限
* `i` — 分割の列の位置
* `k` — 乱数の列の、最初の位置
* `r` — 行
* `v` — その分割の列の値 -/
theorem asked_true {a : Aging} (hu : [TimePart.hour, .day, .month, .year].contains a.unit = true) {i k : Nat} {r : Row} {v : Value}
    (hk : a.kept ≤ 400000000000000000) (hi : r[i]? = some v) (hv : Timed v) (hs : a.stays w.env.now v = true) :
    (a.asked i k).eval w.env o.full r.full = .pure (some (.bool true)) := by
  obtain ⟨t, ht⟩ : ∃ t, moment v = some t := by
    unfold stays at hs; split at hs
    · cases hs
    · exact ⟨_, ‹_›⟩
  unfold stays at hs
  simp only [ht, decide_eq_true_eq] at hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  let m := w.env.now + (slack - a.kept)
  have hu : a.unit = .hour ∨ a.unit = .day ∨ a.unit = .month ∨ a.unit = .year := by simpa using hu
  have hc : (Core.Expr.col i).eval w.env o.full r.full = .pure v := Core.cellAt_full hi
  have hday : (Core.Expr.call (.lib (.time .dateOf)) [.col i]).eval w.env o.full r.full = .pure (some (.date (t / Core.dayMicros))) := by
    simp only [Core.Expr.eval, Core.Expr.evalList] at hc ⊢
    rw [hc]
    refine call_pure (vs := [v]) ?_
    rcases hv with hv | hv | hv
    all_goals
      refine one_value (w := w) rfl rfl ?_ hv
      cases v with
      | none => cases ht
      | some d =>
        cases d <;> first
          | exact (Core.hasType_some.1 hv).elim
          | (cases ht; rintro _ ⟨⟩; first | rfl | rw [Int.mul_ediv_cancel _ (by decide)])
  have hmom : (Core.Expr.call (.lib (.time .datetimeOf)) [.col i]).eval w.env o.full r.full = .pure (some (.datetime t)) := by
    simp only [Core.Expr.eval, Core.Expr.evalList] at hc ⊢
    rw [hc]
    refine call_pure (vs := [v]) ?_
    rcases hv with hv | hv | hv
    all_goals
      refine one_value (w := w) rfl rfl ?_ hv
      cases v with
      | none => cases ht
      | some d => cases d <;> first | exact (Core.hasType_some.1 hv).elim | (cases ht; rintro _ ⟨⟩; rfl)
  have hk' : Core.InInt64 (slack - a.kept) := by simp only [Core.InInt64, Core.int64Min, Core.int64Max, slack, Core.dayMicros]; omega
  have hsh : (Core.Expr.safe (.lib (.time (.shift .microsecond))) [.call .now [], .lit .int64 (some (.int (slack - a.kept)))]).eval w.env o.full r.full =
      .pure (some (.timestamp m)) := by
    refine safe_pure (vs := [some (.timestamp w.env.now), some (.int (slack - a.kept))]) ?_
    show Core.Checked.on (Core.TimeFn.shift .microsecond) [.timestamp w.env.now, .int (slack - a.kept)] = _
    rw [Core.Checked.on_eq (f := Core.TimeFn.shift .microsecond) (ds := [.timestamp w.env.now, .int (slack - a.kept)]) (u := .timestamp)
      (ts := [.timestamp, .int64]) rfl ⟨w.env.now_ok, hk', trivial⟩]
    show (if Core.Datum.HasType (.timestamp (w.env.now + (slack - a.kept) * 1)) .timestamp then _ else _) = _
    rw [Int.mul_one]
    show (if Core.timestampMin ≤ m ∧ m ≤ Core.timestampMax then Except.ok (some (Datum.timestamp (w.env.now + (slack - a.kept) * 1))) else _) = _
    rw [ite_eq_left h3, Int.mul_one]
  have htr : (Core.Expr.call (.lib (.time (.trunc a.unit))) [.safe (.lib (.time (.shift .microsecond))) [.call .now [], .lit .int64 (some (.int (slack - a.kept)))]]).eval
      w.env o.full r.full = .pure (some (.timestamp (Core.truncMicros a.unit m))) := by
    rw [Core.Expr.eval, Core.Expr.evalList, Core.Expr.evalList, hsh]
    refine call_pure (vs := [some (.timestamp m)]) (one_value (w := w) (t := .timestamp) (u := .timestamp) (by rcases hu with e | e | e | e <;> rw [e] <;> rfl)
      (by rcases hu with e | e | e | e <;> rw [e] <;> rfl) ?_ (Core.hasType_some.2 h3))
    rintro _ ⟨⟩; rfl
  have hst : (Core.Expr.call (.lib (.time .datetimeOf)) [.call (.lib (.time (.trunc a.unit)))
      [.safe (.lib (.time (.shift .microsecond))) [.call .now [], .lit .int64 (some (.int (slack - a.kept)))]]]).eval w.env o.full r.full =
      .pure (some (.datetime (Core.truncMicros a.unit m))) := by
    rw [Core.Expr.eval, Core.Expr.evalList, Core.Expr.evalList, htr]
    refine call_pure (vs := [some (.timestamp (Core.truncMicros a.unit m))]) (one_value (w := w) (t := .timestamp) (u := .datetime) rfl rfl ?_
      (Core.hasType_some.2 (Core.TimeFn.trunc_range (by rcases hu with e | e | e | e <;> rw [e] <;> rfl) h3)))
    rintro _ ⟨⟩; rfl
  have c1 : (Core.Expr.call .le [.lit .date (some (.date firstDay)), .call (.lib (.time .dateOf)) [.col i]]).eval w.env o.full r.full = .pure (some (.bool true)) := by
    rw [Core.Expr.eval, Core.Expr.evalList, Core.Expr.evalList, Core.Expr.evalList, hday]
    refine call_pure (vs := [some (.date firstDay), some (.date (t / Core.dayMicros))]) ?_
    show Except.ok (some (Datum.bool (decide (firstDay ≤ t / Core.dayMicros)))) = _
    rw [decide_eq_true (by simp only [Core.dayMicros] at *; omega)]
  have c2 : (Core.Expr.call .le [.call (.lib (.time .dateOf)) [.col i], .lit .date (some (.date lastDay))]).eval w.env o.full r.full = .pure (some (.bool true)) := by
    rw [Core.Expr.eval, Core.Expr.evalList, Core.Expr.evalList, Core.Expr.evalList, hday]
    refine call_pure (vs := [some (.date (t / Core.dayMicros)), some (.date lastDay)]) ?_
    show Except.ok (some (Datum.bool (decide (t / Core.dayMicros ≤ lastDay)))) = _
    rw [decide_eq_true (by simp only [Core.dayMicros] at *; omega)]
  have c3 := call_pure (f := Core.Fn.le.app w.env) (vs := [some (.datetime (Core.truncMicros a.unit m)), some (.datetime t)]) (v := some (.bool true)) (by
    show Except.ok (some (Datum.bool (decide (Core.truncMicros a.unit m ≤ t)))) = _
    rw [decide_eq_true h4])
  have c3 : (Core.Expr.call .le [.call (.lib (.time .datetimeOf)) [.call (.lib (.time (.trunc a.unit)))
      [.safe (.lib (.time (.shift .microsecond))) [.call .now [], .lit .int64 (some (.int (slack - a.kept)))]]],
      .call (.lib (.time .datetimeOf)) [.col i]]).eval w.env o.full r.full = .pure (some (.bool true)) := by
    rw [Core.Expr.eval, Core.Expr.evalList, Core.Expr.evalList, Core.Expr.evalList, hst, hmom]
    exact c3
  rw [asked, Core.Expr.eval, c1, Core.Expr.eval, c2, Core.Expr.eval, c3]
  rfl

/-- 意味: 乱数の列を加えても、行は増えも減りもせず、元の行のそれぞれが、後ろに 1 つの値を付けて残る。 -/
theorem drawn_rows {q : Rel} (h : ((drawn q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧
      (∀ r, r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows → ∃ x, r ++ [x] ∈ ((drawn q).den w db ch s o.full).rows) ∧
      ∀ r, r ∈ ((drawn q).den w db ch s o.full).rows → ∃ r' x, r = r' ++ [x] ∧ r' ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows := by
  obtain ⟨kept, hp, h1, h2⟩ : ∃ kept : List (Row × EDen), (kept.map (·.1)).Perm (q.den w db (ch.kid 0) (s.at 0) o.full).rows ∧
      (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ ((drawn q).den w db ch s o.full).rows = kept.map fun x => x.1 ++ [x.2.val] := by
    have h1 := Rel.window_rows h
    refine ⟨_, ?_, h1.1, h1.2.2⟩
    exact Core.Den.windowOf_perm
  refine ⟨h1, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hp.mem_iff.2 hr)
    exact ⟨x.2.val, by rw [h2]; exact List.mem_map.2 ⟨x, hx, rfl⟩⟩
  · rw [h2] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact ⟨x.1, x.2.val, rfl, hp.mem_iff.1 (List.mem_map_of_mem hx)⟩

/-- 意味: 期限のあるテーブルを読む部分の計画の中で、テーブルを読むところの、エンジンの選択。 -/
def inner (ch : Choice) : Choice := (((ch.kid 0).kid 0).kid 0).kid 0

/-- 意味: 期限のあるテーブルを読む部分の計画の中で、テーブルを読むところの場所。上の条件が、期限に達した行を落とす。 -/
def place (s : Site) : Site := (((s.under true).at 0).at 0).at 0

/-- 題名: 期限に達していない分割の行は、消えずに、どの実行でも読まれる

変数:
* `a` — 分割の期限。例: 日ごとの分割で 30 日
* `i` — 分割の列の位置
* `k` — テーブルの列の数
* `q` — テーブルを読む計画
* `r` — テーブルの行
* `v` — その分割の列の値 -/
theorem survivors_mem {a : Aging} (hu : [TimePart.hour, .day, .month, .year].contains a.unit = true) {i k : Nat} {q : Rel} {r : Row} {v : Value}
    (hk : a.kept ≤ 400000000000000000) (h : ((a.survivors i k q).den w db ch s o.full).errs = [])
    (hr : r ∈ (q.den w db (inner ch) (place s) o.full).rows) (hi : r[i]? = some v) (hv : Timed v) (hs : a.stays w.env.now v = true) :
    ∃ x y z, r ++ [x, y, z] ∈ ((a.survivors i k q).den w db ch s o.full).rows := by
  obtain ⟨h1, h2⟩ := Rel.filter_rows h
  obtain ⟨h3, h4, -⟩ := drawn_rows h1
  obtain ⟨h5, h6, -⟩ := drawn_rows h3
  obtain ⟨-, h7, -⟩ := drawn_rows h5
  obtain ⟨x, hx⟩ := h7 r hr
  obtain ⟨y, hy⟩ := h6 _ hx
  obtain ⟨z, hz⟩ := h4 _ hy
  refine ⟨x, y, z, ?_⟩
  rw [survivors, h2, List.mem_filter]
  refine ⟨by simpa using hz, ?_⟩
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  rw [Core.Expr.eval, Core.Expr.evalList, Core.Expr.evalList, asked_true hu hk (by rw [List.getElem?_append_left hl]; exact hi) hv hs]; rfl

/-- 意味: 期限のあるテーブルを読む部分にエラーが無ければ、テーブルを読むことにもエラーは無い。 -/
theorem survivors_errs {a : Aging} {i k : Nat} {q : Rel} (h : ((a.survivors i k q).den w db ch s o.full).errs = []) :
    (q.den w db (inner ch) (place s) o.full).errs = [] :=
  (drawn_rows (drawn_rows (drawn_rows (Rel.filter_rows h).1).1).1).1

/-- 題名: 期限のあるテーブルから読まれる行は、どれも、そのテーブルの行である

変数:
* `a` — 分割の期限
* `i` — 分割の列の位置
* `k` — テーブルの列の数
* `q` — テーブルを読む計画
* `r` — 読まれた行。後ろの 3 つの値は、乱数である -/
theorem survivors_from {a : Aging} {i k : Nat} {q : Rel} {r : Row} (h : ((a.survivors i k q).den w db ch s o.full).errs = [])
    (hr : r ∈ ((a.survivors i k q).den w db ch s o.full).rows) :
    (q.den w db (inner ch) (place s) o.full).errs = [] ∧ ∃ r' x y z, r = r' ++ [x, y, z] ∧ r' ∈ (q.den w db (inner ch) (place s) o.full).rows := by
  obtain ⟨h1, h2⟩ := Rel.filter_rows h
  rw [survivors, h2] at hr
  obtain ⟨h3, -, h4⟩ := drawn_rows h1
  obtain ⟨h5, -, h6⟩ := drawn_rows h3
  obtain ⟨h7, -, h8⟩ := drawn_rows h5
  obtain ⟨r1, z, rfl, hr1⟩ := h4 r (List.mem_filter.1 hr).1
  obtain ⟨r2, y, rfl, hr2⟩ := h6 r1 hr1
  obtain ⟨r3, x, rfl, hr3⟩ := h8 r2 hr2
  exact ⟨h7, r3, x, y, z, by simp, hr3⟩

/-- 題名: 期限のあるテーブルを読む部分は、テーブルを読むことのほかに、エラーになりうる計算を加えない

変数:
* `D` — 宣言されたテーブルと契約
* `a` — 分割の期限
* `i` — 分割の列の位置
* `k` — テーブルの列の数
* `q` — テーブルを読む計画 -/
theorem survivors_risks {D : Core.Decls} {a : Aging} (hu : [TimePart.hour, .day, .month, .year].contains a.unit = true) {i k : Nat} {q : Rel} {out : Cells}
    (h : q.Risks D w db (inner ch) (place s) out) : (a.survivors i k q).Risks D w db ch s out := by
  have go : ∀ {q : Rel} {ch : Choice} {s : Site}, q.Risks D w db (ch.kid 0) (s.at 0) out → (drawn q).Risks D w db ch s out := by
    intro q ch s h
    refine ⟨h, Core.exprsSafe_static rfl, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ => ?_⟩
    all_goals exact fun _ _ => rfl
  have hu : a.unit = .hour ∨ a.unit = .day ∨ a.unit = .month ∨ a.unit = .year := by simpa using hu
  refine ⟨go (go (go h)), Core.exprsSafe_static ?_⟩
  rcases hu with e | e | e | e <;> (simp only [asked, e]; rfl)

end

/-! ## Which rows stay -/

/-- 題名: 日ごとの分割で期限が `n` 日なら、文を始めた日の `n - 1` 日前からの日の行は、消えていない

変数:
* `a` — 分割の期限。例: 日ごとの分割で 30 日
* `n` — 期限の日数。例: 30
* `c` — 文を始める時点
* `d` — 分割の日。例: 文を始めた日の 29 日前 -/
theorem stays_day {a : Aging} {n : Nat} (hu : a.unit = .day) (hn : a.kept = n * 86400000000) (hn' : n ≤ 10000) {c : Clock} (hc : c.InService) {d : Int}
    (h : c.today - n < d) (hd : d ≤ lastDay) : a.stays c.now (some (.date d)) = true := by
  simp only [Clock.InService, Core.serviceStart, Core.serviceEnd, Clock.today, Core.dayMicros] at hc h
  simp only [stays, moment, hu, hn, decide_eq_true_eq, Core.truncMicros, TimePart.isTime, Core.truncDate, slack, firstDay, lastDay, Core.dayMicros,
    Core.timestampMin, Core.timestampMax, Core.dateMin, Core.dateMax, Bool.false_eq_true, ↓reduceIte] at hd ⊢
  omega

/-- 題名: 後の文を始める時点で期限に達していない分割の行は、同じ実行の中の、それより前の文を始める時点でも、期限に達していない

変数:
* `a` — 分割の期限
* `early` — 前の文を始める時点
* `late` — 後の文を始める時点
* `v` — 分割の列の値 -/
theorem stays_before {a : Aging} (hu : [TimePart.hour, .day, .month, .year].contains a.unit = true) {early late : Clock} (hc : early.InService)
    (hk : a.kept ≤ 60000000000000000) (h : early.now ≤ late.now) {v : Value} (hs : a.stays late.now v = true) : a.stays early.now v = true :=
  a.stays_mono hu h (by simp only [Clock.InService, Core.serviceStart, slack, Core.dayMicros, Core.timestampMin, Core.dateMin] at *; omega) hs
end Flowtract.GoogleSql.Tree.Aging
