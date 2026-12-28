import Flowtract.GoogleSql.Tree.PlainSample
import Flowtract.GoogleSql.Core.Lib.Time.Order

/-!
# Flowtract.GoogleSql.Tree.Aging — which rows of a table can have expired

The rows of an expired partition are deleted at some moment nobody knows ("it can take a few days"); until then queries can read them. So nothing
here says that a row **is** gone. The question is from when on it **can** be gone, and BigQuery's pages do not agree about it:

* "calculated from the partition boundary in UTC", with the example that a daily partition with an expiration of 6 hours expires at 06:00 of the
  following day (Managing partitioned tables), counts from the **end** of the partition;
* "the partition's date plus the integer value" and "after the partition's UTC date" (texts of the flags of the bq tool: Managing partitioned tables, Updating
  dataset properties) can be read as counting from its **start**. For partitions by hour, month or year no page says which.

The model takes the earlier of the two: at a moment `m` a row can be gone if the **start** of its partition plus the expiration is not after `m`, and it is
there otherwise. What is proved then holds under both readings. The price is one partition: with daily partitions and 30 days a statement is certain of the
rows of its own day and of the 28 days before, where the other reading would give 29.

A statement reads its tables at some moment after it began. That moment is taken to be at most `Aging.slack` after the beginning
(an outside premise, stated in the report); `Aging.stays` is therefore judged at the beginning plus this time.

What the documents leave open counts as a possible loss: the partition of the rows without a value (`__NULL__`), and the partition of the values before
1960-01-01 and after 2159-12-31 (`__UNPARTITIONED__`).

`Aging.cond` says the same as an expression of the query, so that the conversion needs nothing new: TRUE for a row that stays, TRUE or FALSE,
undetermined, for any other (`Aging.cond_ev`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World Datum TimePart SqlType)

/-- 意味: 分割の期限のうち、消えうる行を決めるもの。

* `name` — 分割の列の名前
* `at` — 分割の列の、テーブルでの位置
* `type` — 分割の列の型
* `unit` — 分割の単位（時、日、月、年）
* `kept` — 分割の始まりから期限までの長さ（マイクロ秒）

例: 日ごとの分割で、期限が 30 日なら、`unit` は日、`kept` は 30 日。 -/
structure Aging where
  name : String
  «at» : Nat
  type : Ty
  unit : TimePart
  kept : Nat
  deriving DecidableEq

namespace Aging

/-- 意味: 文が始まってから、テーブルの行を読み終えるまでの時間の上限（24 時間、マイクロ秒）。 -/
def slack : Int := Core.dayMicros

/-- 意味: 値の表す時点（1970-01-01 00:00:00 UTC からのマイクロ秒）。日付なら、その日の始まり。日付でも時刻でもなければ「なし」。 -/
def moment : Value → Option Int
  | some (.date d) => some (d * Core.dayMicros)
  | some (.datetime t) | some (.timestamp t) => some t
  | _ => none

/-- 1960-01-01 and 2159-12-31, the first and the last day with a partition of their own. -/
def firstDay : Int := -3653
def lastDay : Int := 69395

/-- 意味: 時点 `now` に始まった文が読み終えるまで、分割の列の値が `v` である行の分割が、期限に達しないこと。分割の始まりに期限の長さを足した時点が、
`now` の 24 時間後より後のとき。NULL の行と、1960-01-01 から 2159-12-31 までの外の行では、いつも偽。

例: 日ごとの分割で期限が 30 日なら、文が始まった日の 28 日前の行は、消えていない。29 日前の行は、消えうる。 -/
def stays (a : Aging) (now : Int) (v : Value) : Bool :=
  match moment v with
  | none => false
  | some t =>
    let m := now + (slack - a.kept)
    decide (firstDay * Core.dayMicros ≤ t ∧ t < (lastDay + 1) * Core.dayMicros ∧ (Core.timestampMin ≤ m ∧ m ≤ Core.timestampMax) ∧
      m < Core.truncMicros a.unit t)

/-- 意味: 分割の単位が、時、日、月、年のどれかで、列の型が、DATE、DATETIME、TIMESTAMP のどれかであり、期限の長さが、時刻の計算の範囲に収まること。 -/
def fits (a : Aging) : Bool :=
  [.hour, .day, .month, .year].contains a.unit && [Ty.simple "DATE", .simple "DATETIME", .simple "TIMESTAMP"].contains a.type &&
    decide (a.kept ≤ 400000000000000000)

/-- An earlier moment loses no more: as long as the moments are ones a TIMESTAMP can name, what stays at a later moment stays at an earlier one.

題名: 後の時点でも期限に達していない行は、それより前の時点でも期限に達していない

変数:
* `a` — 分割の期限。例: 日ごとの分割で 30 日
* `now` — 後の時点
* `early` — 前の時点
* `v` — 分割の列の値 -/
theorem stays_mono (a : Aging) {early now : Int} {v : Value} (h : early ≤ now)
    (hr : Core.timestampMin ≤ early + (slack - a.kept)) (hs : a.stays now v = true) : a.stays early v = true := by
  unfold stays at hs ⊢
  split at hs
  · cases hs
  · rename_i t _
    simp only [decide_eq_true_eq] at hs ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hs
    exact ⟨h1, h2, ⟨hr, by omega⟩, by omega⟩

/-! ## The expression -/

private def tsTy : Ty := .simple "TIMESTAMP"
private def dtTy : Ty := .simple "DATETIME"
private def intT : Ty := .simple "INT64"
private def dTy : Ty := .simple "DATE"
private def part (p : TimePart) : Expr := .lit intT (.enum p.num) false 0
private def le (a b : Expr) : Expr := .call (builtin "$less_or_equal") boolTy [a, b]
private def lt (a b : Expr) : Expr := .call (builtin "$less") boolTy [a, b]
private def when (c a b : Expr) : Expr := .call (builtin "if") boolTy [c, a, b]

/-- `DATETIME(SAFE.TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL k MICROSECOND))`: a partition that starts later stays. -/
def reached (a : Aging) : Expr :=
  .call (builtin "datetime") dtTy [.call { builtin "timestamp_add" with safe := true } tsTy
    [.call (builtin "current_timestamp") tsTy [], .lit intT (.int (slack - a.kept)) false 0, part .microsecond]]

/-- `DATETIME_TRUNC(DATETIME(c), unit)`: the start of the partition of the row. -/
def start (a : Aging) (c : Col) : Expr :=
  .call (builtin "datetime_trunc") dtTy [.call (builtin "datetime") dtTy [.col c false], part a.unit]

/-- The day of a value is `SAFE.DATE(c)`: so the condition has a value for every row, and what Flowtract adds for an expiration can never fail (`cond_ev`).

意味: 列 `c` の値が `Aging.stays` を満たす行では `b` だけ、そのほかの行では、TRUE か FALSE のどちらにもなりうる条件。 -/
def cond (a : Aging) (c : Col) (b : Bool) : Expr :=
  let day := .call { builtin "date" with safe := true } dTy [.col c false]
  when (le (.lit dTy (.date firstDay) false 0) day)
    (when (le day (.lit dTy (.date lastDay) false 0))
      (when (lt a.reached (a.start c)) (boolLit b) coin) coin) coin

end Aging

/-! ## Calls with exactly one value -/

variable {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn}

theorem call_settled {f : Fn} {t : Ty} {as : List Expr} {vs : List Value} {op : Op} {v : Value} (hn : f.name ∉ lazyNames)
    (h1 : scalarCallee D f = none) (h2 : freshOf f.name = none) (h3 : typedOf f = none)
    (h4 : calledOp f.name (as.filterMap partOf) f.safe t.sql? vs.length = some op) (h5 : ∀ rs res, ¬ op.Early w.env rs res)
    (ha : Each (Settled (meaning D w node) x o r) (valueArgs as) vs) (hv : op.value w.env vs = .ok v) :
    Settled (meaning D w node) x o r (.call f t as) v := by
  intro res
  constructor
  · intro h
    cases h with
    | call _ a b =>
      cases (exprs_settled ha _).1 a
      simp only [meaning, h1, h2] at b
      obtain ⟨op', c, d⟩ := b
      simp only [calledFor, h3] at c
      rw [h4] at c; cases c; rw [d, hv]
    | callErr _ a => exact nomatch (exprs_settled ha _).1 a
    | callForm _ _ a =>
      obtain ⟨-, -, -, op', b, c⟩ := a
      cases called_early h4 b c
      exact (h5 _ _ c).elim
    | conn h _ _ => exact absurd (by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> (first | unfold isAnd at h | unfold isOr at h) <;> rw [h] <;> decide) hn
    | connBad h _ _ _ => exact absurd (by rcases h with h | h <;> (first | unfold isAnd at h | unfold isOr at h) <;> rw [h] <;> decide) hn
    | ifTrue h _ _ | ifElse h _ _ _ | ifErr h _ | ifBad h _ _ | caseNo h _ | caseWith h _ _ | caseErr h _ => exact absurd (by rw [h]; decide) hn
    | first h _ => exact absurd (by rcases h with h | h <;> rw [h] <;> decide) hn
    | early h _ _ _ => exact absurd h hn
  · rintro rfl
    refine .call hn ((exprs_settled ha _).2 rfl) ?_
    simp only [meaning, h1, h2]
    exact ⟨op, by simp only [calledFor, h3]; exact h4, hv.symm⟩

/-! ## What the expression says -/

section
variable {M : Meaning}

private theorem still_call {f : Fn} {t : Ty} {as : List Expr} (hf : M.Plain f) (h : ∀ a ∈ as, ∀ p, ¬ Apart M a p) : ∀ p, ¬ Apart M (.call f t as) p := by
  intro p hp
  cases hp with
  | extern h1 => exact hf.1 h1
  | inside h1 => exact hf.2 _ h1
  | call h1 h2 => exact h _ (List.mem_filter.1 h1).1 _ h2

private theorem still_one {a : Expr} (h : ∀ p, ¬ Apart M a p) : ∀ x ∈ [a], ∀ p, ¬ Apart M x p := by
  intro x hx; cases List.mem_singleton.1 hx; exact h

private theorem still_two {a b : Expr} (h : ∀ p, ¬ Apart M a p) (h' : ∀ p, ¬ Apart M b p) : ∀ x ∈ [a, b], ∀ p, ¬ Apart M x p := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact still_one h' x hx
end

namespace Aging

/-- The functions of the condition. -/
def names : List String := ["$less_or_equal", "datetime", "datetime_trunc", "timestamp_add", "current_timestamp", "date", "$less", "rand"]

/-- 意味: プロジェクトが、`Aging.cond` の使う関数の名前で、外部の処理を宣言していないこと。 -/
def Free (D : Decls) : Prop := ∀ n ∈ names, Extern.leaves D.externs (builtin n) = true

theorem Free.of {D : Decls} (h : Free D) (n : String) (hn : n ∈ names) (safe : Bool := false) : scalarCallee D { builtin n with safe := safe } = none :=
  leaf_of (f := { builtin n with safe := safe }) (h n hn)

theorem now_settled (h : Free D) : Settled (meaning D w node) x o r (.call (builtin "current_timestamp") tsTy []) (some (.timestamp w.env.now)) :=
  call_settled (op := .fn .now) (vs := []) (by decide) (h.of _ (by decide)) (by decide +kernel) (by rfl) (by decide +kernel) (fun _ _ => id) trivial rfl

theorem le_settled (h : Free D) {a b : Expr} {u v : Value} {p : Option Bool} (ha : partOf a = none) (hb : partOf b = none)
    (h1 : Settled (meaning D w node) x o r a u) (h2 : Settled (meaning D w node) x o r b v) (hv : Core.cmp Core.leD [u, v] = .ok (p.map .bool)) :
    Settled (meaning D w node) x o r (le a b) (p.map .bool) :=
  call_settled (op := .fn .le) (vs := [u, v]) (by decide) (h.of _ (by decide)) (by decide +kernel) (by rfl)
    (by simp only [List.filterMap_cons, ha, hb]; show calledOp "GoogleSQL:$less_or_equal" [] false (some .bool) 2 = _; decide +kernel) (fun _ _ => id)
    (by simp only [valueArgs, List.filter_cons, ha, hb]; exact ⟨h1, h2, trivial⟩) hv

theorem lt_settled (h : Free D) {a b : Expr} {u v : Value} {p : Option Bool} (ha : partOf a = none) (hb : partOf b = none)
    (h1 : Settled (meaning D w node) x o r a u) (h2 : Settled (meaning D w node) x o r b v) (hv : Core.cmp Core.ltD [u, v] = .ok (p.map .bool)) :
    Settled (meaning D w node) x o r (lt a b) (p.map .bool) :=
  call_settled (op := .fn .lt) (vs := [u, v]) (by decide) (h.of _ (by decide)) (by decide +kernel) (by rfl)
    (by simp only [List.filterMap_cons, ha, hb]; show calledOp "GoogleSQL:$less" [] false (some .bool) 2 = _; decide +kernel) (fun _ _ => id)
    (by simp only [valueArgs, List.filter_cons, ha, hb]; exact ⟨h1, h2, trivial⟩) hv

/-- 意味: 時刻の計算の関数 `f` を、型の合う 1 つの引数に使った値。 -/
theorem one_value {f : Core.TimeFn} {t u : SqlType} (hs : Core.Checked.sig f [t] = some u) (hf : f.total = true) {v g : Value}
    (hg : match v with | none => g = none | some d => ∀ e, f.raw [d] = .ok e → g = some e) (hv : v.HasType t) : Core.Fn.app w.env (.lib (.time f)) [v] = .ok g := by
  cases v with
  | none => subst hg; rfl
  | some d =>
    obtain ⟨e, h1, h2⟩ := Core.Checked.app_total (f := f) (ds := [d]) hs ⟨Core.Datum.optHasType_iff.2 hv, trivial⟩ hf
    rw [hg e h1]; exact h2

/-- 意味: 式 `Aging.reached` の値。計算の途中で TIMESTAMP の範囲を出れば NULL。 -/
def reachedValue (a : Aging) (now : Int) : Value :=
  let m := now + (slack - a.kept)
  if Core.timestampMin ≤ m ∧ m ≤ Core.timestampMax then some (.datetime m) else none

theorem reached_settled (h : Free D) {a : Aging} (ha : a.fits = true) : Settled (meaning D w node) x o r a.reached (a.reachedValue w.env.now) := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ha
  have hk : Core.InInt64 (slack - a.kept) := by have := ha.2; simp only [Core.InInt64, Core.int64Min, Core.int64Max, slack, Core.dayMicros]; omega
  let m := w.env.now + (slack - a.kept)
  let u1 : Value := if Core.timestampMin ≤ m ∧ m ≤ Core.timestampMax then some (.timestamp m) else none
  have h1 : Settled (meaning D w node) x o r (.call { builtin "timestamp_add" with safe := true } tsTy
      [.call (builtin "current_timestamp") tsTy [], .lit intT (.int (slack - a.kept)) false 0, part .microsecond]) u1 := by
    refine call_settled (op := .safe (.lib (.time (.shift .microsecond)))) (vs := [some (.timestamp w.env.now), some (.int (slack - a.kept))]) (by decide)
      (h.of "timestamp_add" (by decide) true) (by decide +kernel) (by rfl)
      (by show calledOp "GoogleSQL:timestamp_add" [11] true (some .timestamp) 2 = _; decide +kernel) (fun _ _ => id) ⟨now_settled h, lit_settled rfl, trivial⟩ ?_
    have e : Core.Fn.app w.env (.lib (.time (.shift .microsecond))) [some (.timestamp w.env.now), some (.int (slack - a.kept))] =
        Core.Checked.on (Core.TimeFn.shift .microsecond) [.timestamp w.env.now, .int (slack - a.kept)] := rfl
    show made (Core.Fn.app w.env (.lib (.time (.shift .microsecond))) _) = _
    rw [e, Core.Checked.on_eq (f := Core.TimeFn.shift .microsecond) (ds := [.timestamp w.env.now, .int (slack - a.kept)]) (u := .timestamp)
      (ts := [.timestamp, .int64]) rfl ⟨w.env.now_ok, hk, trivial⟩]
    show made (if Core.Datum.HasType (.timestamp (w.env.now + (slack - a.kept) * 1)) .timestamp then _ else _) = _
    rw [Int.mul_one]
    show made (if Core.timestampMin ≤ m ∧ m ≤ Core.timestampMax then _ else _) = .ok (if _ then _ else _)
    split
    · show Except.ok (some (Core.Datum.timestamp (w.env.now + (slack - a.kept) * 1))) = _; rw [Int.mul_one]
    · rfl
  refine call_settled (op := .fn (.lib (.time .datetimeOf))) (vs := [u1]) (by decide) (h.of "datetime" (by decide)) (by decide +kernel) (by rfl)
    (by show calledOp "GoogleSQL:datetime" [] false (some .datetime) 1 = _; decide +kernel) (fun _ _ => id) ⟨h1, trivial⟩ (one_value (w := w) (t := .timestamp) (u := .datetime) rfl rfl ?_ ?_)
  · by_cases hm : Core.timestampMin ≤ m ∧ m ≤ Core.timestampMax
    · simp only [reachedValue, u1, m, ite_eq_left hm]; rintro _ ⟨⟩; rfl
    · simp only [reachedValue, u1, m, ite_eq_right hm]
  · show Core.Value.HasType (if _ then _ else _) _
    split
    · rename_i hm; exact Core.hasType_some.2 hm
    · exact Core.Value.null_hasType _

/-- 意味: 日付か時刻の値の属する日。DATE の範囲の外の日と、日付でも時刻でもない値では NULL。 -/
def dayOf (v : Value) : Option Int := (moment v).bind fun t => if Core.dateMin ≤ t / Core.dayMicros ∧ t / Core.dayMicros ≤ Core.dateMax then some (t / Core.dayMicros) else none

/-- 意味: 列の値 `v` が、NULL か、DATE、DATETIME、TIMESTAMP の、範囲の中の値であること。 -/
def Timed (v : Value) : Prop := v.HasType .date ∨ v.HasType .datetime ∨ v.HasType .timestamp

theorem date_made (v : Value) : made (Core.Fn.app w.env (.lib (.time .dateOf)) [v]) = .ok ((dayOf v).map .date) := by
  cases v with
  | none => rfl
  | some d =>
    cases d <;> first
      | rfl
      | (rename_i t
         show made (if Core.dateMin ≤ _ ∧ _ ≤ Core.dateMax then _ else _) = _
         simp only [dayOf, moment, Option.bind_some, Int.mul_ediv_cancel _ (show Core.dayMicros ≠ 0 by decide)]
         split <;> rfl)

theorem day_settled (h : Free D) {c : Col} {v : Value} (hc : r c.id = some v) :
    Settled (meaning D w node) x o r (.call { builtin "date" with safe := true } dTy [.col c false]) ((dayOf v).map .date) :=
  call_settled (op := .safe (.lib (.time .dateOf))) (vs := [v]) (by decide) (h.of "date" (by decide) true) (by decide +kernel) (by rfl)
    (by show calledOp "GoogleSQL:date" [] true (some .date) 1 = _; decide +kernel) (fun _ _ => id) ⟨col_settled hc, trivial⟩ (date_made v)

/-- 題名: 日が 1960-01-01 から 2159-12-31 までにある値は、日付か時刻である -/
theorem timed_of {v : Value} {t : Int} (hm : moment v = some t) (h1 : firstDay ≤ t / Core.dayMicros) (h2 : t / Core.dayMicros ≤ lastDay) : Timed v := by
  cases v with
  | none => cases hm
  | some d =>
    cases d <;> first
      | (cases hm; done)
      | (cases hm
         first
          | (refine .inl (Core.hasType_some.2 ?_)
             rw [Int.mul_ediv_cancel _ (by decide)] at h1 h2
             simp only [Core.Datum.HasType, firstDay, lastDay, Core.dateMin, Core.dateMax] at *; omega)
          | (refine .inr (.inl (Core.hasType_some.2 ?_))
             simp only [Core.Datum.HasType, firstDay, lastDay, Core.dateMin, Core.dateMax, Core.timestampMin, Core.timestampMax, Core.dayMicros] at *; omega)
          | (refine .inr (.inr (Core.hasType_some.2 ?_))
             simp only [Core.Datum.HasType, firstDay, lastDay, Core.dateMin, Core.dateMax, Core.timestampMin, Core.timestampMax, Core.dayMicros] at *; omega))

theorem moment_settled (h : Free D) {c : Col} {v : Value} (hc : r c.id = some v) (hv : Timed v) :
    Settled (meaning D w node) x o r (.call (builtin "datetime") dtTy [.col c false]) ((moment v).map .datetime) := by
  refine call_settled (op := .fn (.lib (.time .datetimeOf))) (vs := [v]) (by decide) (h.of "datetime" (by decide)) (by decide +kernel) (by rfl)
    (by show calledOp "GoogleSQL:datetime" [] false (some .datetime) 1 = _; decide +kernel) (fun _ _ => id) ⟨col_settled hc, trivial⟩ ?_
  rcases hv with hv | hv | hv
  all_goals
    refine one_value (w := w) rfl rfl ?_ hv
    cases v with
    | none => rfl
    | some d => cases d <;> first | exact (Core.hasType_some.1 hv).elim | (rintro _ ⟨⟩; rfl)

theorem start_settled (h : Free D) {a : Aging} (ha : a.fits = true) {c : Col} {v : Value} (hc : r c.id = some v) (hv : Timed v) :
    Settled (meaning D w node) x o r (a.start c) ((moment v).map fun t => .datetime (Core.truncMicros a.unit t)) := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ha
  have hu : a.unit = .hour ∨ a.unit = .day ∨ a.unit = .month ∨ a.unit = .year := by simpa using ha.1.1
  have ht : Core.Value.HasType ((moment v).map .datetime) .datetime := by
    cases v with
    | none => exact Core.Value.null_hasType _
    | some d =>
      cases d <;> first
        | exact Core.Value.null_hasType _
        | (refine Core.hasType_some.2 ?_
           rcases hv with hv | hv | hv <;> have hv := Core.hasType_some.1 hv <;>
             first
              | exact hv.elim
              | exact hv
              | (simp only [Core.Datum.HasType, Core.dateMin, Core.dateMax, Core.timestampMin, Core.timestampMax, Core.dayMicros] at *; omega))
  refine call_settled (op := .fn (.lib (.time (.trunc a.unit)))) (vs := [(moment v).map .datetime]) (by decide)
    (h.of "datetime_trunc" (by decide)) (by decide +kernel) (by rfl) ?_ (fun _ _ => id) ⟨moment_settled h hc hv, trivial⟩ ?_
  · show calledOp "GoogleSQL:datetime_trunc" [(a.unit.num : Int)] false (some .datetime) 1 = _
    rcases hu with e | e | e | e <;> rw [e] <;> decide +kernel
  · refine one_value (w := w) (t := .datetime) (u := .datetime) (by rcases hu with e | e | e | e <;> rw [e] <;> rfl)
      (by rcases hu with e | e | e | e <;> rw [e] <;> rfl) ?_ ht
    cases moment v with
    | none => rfl
    | some t => rintro _ ⟨⟩; rfl

section
variable (h : Free D)

include h in
private theorem still_of (n : String) (hn : n ∈ names) (safe : Bool := false) : (meaning D w node).Plain { builtin n with safe := safe } :=
  ⟨fun h1 => (nomatch (congrArg Option.isSome (h.of n hn safe)).symm.trans h1.2), fun _ h1 => h1⟩

include h in
private theorem still_le {a b : Expr} (ha : ∀ p, ¬ Apart (meaning D w node) a p) (hb : ∀ p, ¬ Apart (meaning D w node) b p) :
    ∀ p, ¬ Apart (meaning D w node) (le a b) p := still_call (still_of h "$less_or_equal" (by decide)) (still_two ha hb)

include h in
private theorem still_lt {a b : Expr} (ha : ∀ p, ¬ Apart (meaning D w node) a p) (hb : ∀ p, ¬ Apart (meaning D w node) b p) :
    ∀ p, ¬ Apart (meaning D w node) (lt a b) p := still_call (still_of h "$less" (by decide)) (still_two ha hb)

include h in
private theorem still_day {c : Col} : ∀ p, ¬ Apart (meaning D w node) (.call { builtin "date" with safe := true } dTy [.col c false]) p :=
  still_call (still_of h "date" (by decide) true) (still_one nofun)

include h in
private theorem still_moment {c : Col} : ∀ p, ¬ Apart (meaning D w node) (.call (builtin "datetime") dtTy [.col c false]) p :=
  still_call (still_of h "datetime" (by decide)) (still_one nofun)

include h in
private theorem still_start {a : Aging} {c : Col} : ∀ p, ¬ Apart (meaning D w node) (a.start c) p :=
  still_call (still_of h "datetime_trunc" (by decide)) (still_two (still_moment h) nofun)

include h in
private theorem still_reached {a : Aging} : ∀ p, ¬ Apart (meaning D w node) a.reached p := by
  refine still_call (still_of h "datetime" (by decide)) (still_one (still_call (still_of h "timestamp_add" (by decide) true) ?_))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact still_call (still_of h "current_timestamp" (by decide)) (by intro x hx; cases hx)
  · nofun
  · nofun

include h in
private theorem still_coin : ∀ p, ¬ Apart (meaning D w node) coin p :=
  still_call (still_of h "$less" (by decide)) (still_two (still_call (still_of h "rand" (by decide)) (by intro x hx; cases hx)) nofun)

private theorem still_when {c a b : Expr} (hc : ∀ p, ¬ Apart (meaning D w node) c p) (ha : ∀ p, ¬ Apart (meaning D w node) a p)
    (hb : ∀ p, ¬ Apart (meaning D w node) b p) : ∀ p, ¬ Apart (meaning D w node) (when c a b) p :=
  still_call ⟨fun h1 => h1.1 (by decide), fun _ h1 => h1⟩ fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hc
    · exact still_two ha hb x hx
end

private theorem boolish (p : Option Bool) : Value.isBoolish (p.map .bool) = true := by cases p <;> rfl

private theorem cmp_dates (p q : Option Int) :
    Core.cmp Core.leD [p.map .date, q.map .date] = .ok ((p.bind fun a => q.map fun b => decide (a ≤ b)).map .bool) := by
  cases p <;> cases q <;> rfl

private theorem cmp_moments (p q : Option Int) :
    Core.cmp Core.ltD [p.map .datetime, q.map .datetime] = .ok ((p.bind fun a => q.map fun b => decide (a < b)).map .bool) := by
  cases p <;> cases q <;> rfl

/-- 題名: 条件 `Aging.cond` は、期限に達していない分割の行では決めた真偽だけ、そのほかの行では TRUE と FALSE のどちらにもなりうる

列の値については何も仮定しない。日付でも時刻でもない値でも、条件は失敗しない。

変数:
* `a` — 分割の期限。例: 日ごとの分割で 30 日
* `c` — 分割の列
* `b` — 期限に達していない行での真偽
* `v` — その列の値 -/
theorem cond_ev (h : Free D) {a : Aging} (ha : a.fits = true) {c : Col} {b : Bool} {v : Value} (hc : r c.id = some v) {res : Except Err Value} :
    Expr.Ev (meaning D w node) x o r (a.cond c b) res ↔ ∃ d, res = .ok (some (.bool d)) ∧ (a.stays w.env.now v = true → d = b) := by
  have hcoin : ∀ {res}, Expr.Ev (meaning D w node) x o r coin res ↔ res = .ok (some (.bool true)) ∨ res = .ok (some (.bool false)) :=
    coin_ev (h "$less" (by decide)) (h "rand" (by decide))
  have hcoin : ∀ {res}, Expr.Ev (meaning D w node) x o r coin res ↔ ∃ d, res = .ok (some (.bool d)) := fun {res} =>
    hcoin.trans ⟨fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩), fun ⟨d, h⟩ => by cases d; exact .inr h; exact .inl h⟩
  have hlit : ∀ d, Settled (meaning D w node) x o r (.lit dTy (.date d) false 0) ((some d : Option Int).map .date) := fun d => lit_settled rfl
  have hday := day_settled (w := w) (node := node) (x := x) (o := o) h hc
  have hst : a.reachedValue w.env.now = (if Core.timestampMin ≤ w.env.now + (slack - a.kept) ∧ w.env.now + (slack - a.kept) ≤ Core.timestampMax
      then some (w.env.now + (slack - a.kept)) else none).map .datetime := by
    simp only [reachedValue]; split <;> rfl
  have hreach := reached_settled (w := w) (node := node) (x := x) (o := o) (r := r) h ha
  rw [hst] at hreach
  have c1 := le_settled h rfl rfl (hlit firstDay) hday (cmp_dates _ _)
  have c2 := le_settled h rfl rfl hday (hlit lastDay) (cmp_dates _ _)
  have s1 := still_day (w := w) (node := node) h (c := c)
  have sc := still_coin (w := w) (node := node) h
  have st : ∀ p, ¬ Apart (meaning D w node) (boolLit b) p := nofun
  have i3 := still_when (still_lt h (still_reached h (a := a)) (still_start h (a := a) (c := c))) st sc
  have i2 := still_when (still_le h s1 (b := .lit dTy (.date lastDay) false 0) nofun) i3 sc
  have htrue : ∀ {res}, Expr.Ev (meaning D w node) x o r (boolLit b) res ↔ res = .ok (some (.bool b)) := (lit_settled rfl _)
  rw [cond, when, if_ev_settled rfl (still_le h (a := .lit dTy (.date firstDay) false 0) nofun s1 _) (i2 _) (sc _) c1 (boolish _)]
  unfold stays
  cases hm : moment v with
  | none => simp [dayOf, hm, hcoin]
  | some t =>
    by_cases h0 : Core.dateMin ≤ t / Core.dayMicros ∧ t / Core.dayMicros ≤ Core.dateMax
    case neg =>
      have : ¬ (firstDay * Core.dayMicros ≤ t ∧ t < (lastDay + 1) * Core.dayMicros) := by
        simp only [firstDay, lastDay, Core.dateMin, Core.dateMax, Core.dayMicros] at *; omega
      simp only [dayOf, hm, Option.bind_some, ite_eq_right h0, Option.map_none]
      rw [ite_eq_right (by simp), hcoin]
      refine exists_congr fun d => ⟨fun h8 => ⟨h8, fun h9 => absurd ?_ this⟩, (·.1)⟩
      have := of_decide_eq_true h9
      exact ⟨this.1, this.2.1⟩
    have hd : dayOf v = some (t / Core.dayMicros) := by simp only [dayOf, hm, Option.bind_some, ite_eq_left h0]
    rw [hd] at c2 ⊢
    simp only [Option.map_some, Option.bind_some]
    by_cases h1 : firstDay ≤ t / Core.dayMicros
    · rw [ite_eq_left (by simp [h1]), when, if_ev_settled rfl (still_le h s1 (b := .lit dTy (.date lastDay) false 0) nofun _) (i3 _) (sc _) c2 (boolish _)]
      by_cases h2 : t / Core.dayMicros ≤ lastDay
      · have hstart := start_settled (w := w) (node := node) (x := x) (o := o) h ha hc (timed_of hm h1 h2)
        rw [show (fun t => Core.Datum.datetime (Core.truncMicros a.unit t)) = Core.Datum.datetime ∘ Core.truncMicros a.unit from rfl, ← Option.map_map] at hstart
        have c3 := lt_settled h rfl rfl hreach hstart (cmp_moments _ _)
        simp only [Option.map_some, Option.bind_some]
        rw [ite_eq_left (by simp [h2]), when, if_ev_settled rfl (still_lt h (still_reached h) (still_start h) _) (st _) (sc _) c3 (boolish _)]
        have h1' : firstDay * Core.dayMicros ≤ t := by simp only [Core.dayMicros] at *; omega
        have h2' : t < (lastDay + 1) * Core.dayMicros := by simp only [Core.dayMicros] at *; omega
        by_cases h3 : Core.timestampMin ≤ w.env.now + (slack - a.kept) ∧ w.env.now + (slack - a.kept) ≤ Core.timestampMax
        · by_cases h4 : w.env.now + (slack - a.kept) < Core.truncMicros a.unit t
          · simp [hm, h1', h2', h3, h4, htrue]
          · simp [hm, h3, h4, hcoin]
        · simp [h3, hcoin]
      · have h2' : ¬ t < (lastDay + 1) * Core.dayMicros := by simp only [Core.dayMicros] at *; omega
        simp [h2, h2', hcoin]
    · have h1' : ¬ firstDay * Core.dayMicros ≤ t := by simp only [Core.dayMicros] at *; omega
      simp [h1, h1', hcoin]

end Aging

end Flowtract.GoogleSql.Tree
