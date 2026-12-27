import Flowtract.GoogleSql.Core.Agg.Exact

/-!
# Flowtract.GoogleSql.Core.Agg.Open — aggregate functions of which only facts are known

Sources: aggregate_functions, statistical_aggregate_functions, approximate_aggregate_functions, hll_functions and
kll_functions of the GoogleSQL reference of BigQuery. The result of a FLOAT64 function depends on the order and the
grouping of the additions; an approximate function promises no value at all. So the engine gives any value with the facts
below, and each evaluation may give another one.

A fact stands here only if the reference says it, or if it holds for every order and grouping of the additions of IEEE 754
(the signs of sums). What the reference leaves open is left open. An overflow is an error in general ("Floating point semantics", data-types: a finite
input whose output would not be finite). BigQuery was seen to return infinity for STDDEV_POP, VAR_POP and COVAR_POP instead; both are permitted here.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Numbers -/

/-- 意味: 有限の FLOAT64 であること。FLOAT64 でない値は、いつも有限。 -/
def Datum.finite : Datum → Bool
  | .float x => !x.isNaN && !x.isInf
  | _ => true

/-- The values of the exact types are bounded by their types: even their squares stay below 2^256, so no number of rows that can exist makes a sum of
them leave FLOAT64.

意味: `n` 個の値を足すとき、桁あふれを起こしえない値であること。FLOAT64 では、有限でないか、絶対値が 2 の 400 乗より小さく、`n` が 2 の 53 乗より小さいこと
（2 乗したものを足しても、FLOAT64 の範囲を出ない）。ほかの型の値は、型の範囲が狭いので、いつも当てはまる。 -/
def Datum.small (n : Nat) : Datum → Bool
  | .float x => x.isNaN || x.isInf ||
      decide (-6408622269748215808 < floatKey x ∧ floatKey x < 6408622269748215808 ∧ n < 9007199254740992)
  | _ => true

/-- CORR multiplies two sums of squares; BigQuery was seen to give 0 for points on a line with values of 1e80.

意味: `Datum.small` より狭い範囲。FLOAT64 では、絶対値が 2 の 200 乗より小さい（2 乗の合計どうしを掛けても、FLOAT64 の範囲を出ない）。 -/
def Datum.tiny (n : Nat) : Datum → Bool
  | .float x => x.isNaN || x.isInf ||
      decide (-5507902344274116608 < floatKey x ∧ floatKey x < 5507902344274116608 ∧ n < 9007199254740992)
  | _ => true

def floatZero : Datum := .float (.ofInt 0)

/-- 意味: 0 以上の数であること。NaN は当たらない。 -/
def Datum.nonNeg : Datum → Bool
  | .float x => (Float.Model.ofInt 0).le x
  | .int i | .numeric i | .bignumeric i => decide (0 ≤ i)
  | .interval m d u => decide (0 ≤ m ∧ 0 ≤ d ∧ 0 ≤ u)
  | _ => false
def Datum.nonPos : Datum → Bool
  | .float x => x.le (.ofInt 0)
  | .int i | .numeric i | .bignumeric i => decide (i ≤ 0)
  | .interval m d u => decide (m ≤ 0 ∧ d ≤ 0 ∧ u ≤ 0)
  | _ => false

example : (Datum.small 1 (.float (.ofBits 6408622269748215807))) = true ∧ (Datum.small 1 (.float (.ofBits 6408622269748215808))) = false ∧
    Datum.small 9007199254740992 floatZero = false ∧ Datum.small 9007199254740992 (.int 1) = true ∧
    Datum.nonNeg floatZero = true ∧ Datum.nonPos floatZero = true := by decide

/-- What holds of a sum of numbers in FLOAT64, in whatever order and grouping they are added, and of their mean.

意味: FLOAT64 の合計と平均について、足す順序によらず成り立つこと。NaN があれば NaN。無限大があれば、有限でない。どれも有限なら有限。どれも 0 以上なら
0 以上、どれも 0 以下なら 0 以下（したがって、どれも 0 なら 0）。 -/
def sumFact (ds : List Datum) (d : Datum) : Bool :=
  if ds.any Datum.isNaN then d.isNaN
  else if ds.any (!·.finite) then !d.finite
  else d.finite && (!ds.all Datum.nonNeg || d.nonNeg) && (!ds.all Datum.nonPos || d.nonPos)

def floatNaN : Datum := .float .nan
def floatInf : Datum := .float .inf

def sumSample (ds : List Datum) : Datum :=
  if ds.any Datum.isNaN then floatNaN else if ds.any (!·.finite) then floatInf else floatZero

theorem sumSample_fits (ds : List Datum) : (sumSample ds).HasType .float64 ∧ sumFact ds (sumSample ds) = true := by
  unfold sumFact sumSample
  split
  · exact ⟨trivial, by decide⟩
  · split
    · exact ⟨trivial, by decide⟩
    · refine ⟨trivial, ?_⟩
      have h1 : Datum.finite floatZero = true := by decide
      have h2 : Datum.nonNeg floatZero = true := by decide
      have h3 : Datum.nonPos floatZero = true := by decide
      simp [h1, h2, h3]

/-- 意味: 足す途中で桁あふれしえないこと。どの値も、この行数では桁あふれを起こしえない（`Datum.small`）。FLOAT64 でない値なら、いつも成り立つ。 -/
def allSmall (rows : List Row) : Bool := (datums rows).all (Datum.small rows.length)

theorem allSmall_perm {rows rows' : List Row} (hp : rows'.Perm rows) (h : allSmall rows = true) : allSmall rows' = true := by
  simp only [allSmall, (datums_perm hp).all_eq, hp.length_eq] at h ⊢; exact h

/-- 題名: INT64、NUMERIC、BIGNUMERIC の統計は、何行あっても桁あふれしない

What a proof needs for `AggFn.Safe` of STDDEV and VAR over a column of an exact type; AVG over INT64 also needs `intsFit`. -/
theorem allSmall_exact {t : SqlType} {rows : List Row} (ht : t = .int64 ∨ t = .numeric ∨ t = .bignumeric) (h : ∀ r ∈ rows, r.Typed [t]) :
    allSmall rows = true := by
  refine List.all_eq_true.2 fun d hd => ?_
  have hd := datums_typed h d hd
  cases d with
  | float x => rcases ht with rfl | rfl | rfl <;> exact hd.elim
  | _ => rfl

/-- 意味: INT64 の値を、どの順に足しても、途中で INT64 の範囲を出ないこと。INT64 でない値は 0 と数える。 -/
def intsFit (rows : List Row) : Bool := decide (InInt64 (posSum (firstCol rows)) ∧ InInt64 (negSum (firstCol rows)))

theorem intsFit_perm {rows rows' : List Row} (hp : rows'.Perm rows) (h : intsFit rows = true) : intsFit rows' = true := by
  have h1 : posSum (firstCol rows') = posSum (firstCol rows) := sum_perm' ((hp.map _).map _)
  have h2 : negSum (firstCol rows') = negSum (firstCol rows) := sum_perm' ((hp.map _).map _)
  simp only [intsFit, h1, h2] at h ⊢; exact h

/-- 題名: FLOAT64 の列の平均には、INT64 の合計についての条件が要らない -/
theorem intsFit_float {rows : List Row} (h : ∀ r ∈ rows, r.Typed [.float64]) : intsFit rows = true := by
  have h0 : ∀ v ∈ firstCol rows, intOf v = 0 := fun v hv => by
    have ht := firstCol_of_typed h v hv
    cases v with
    | none => rfl
    | some d => cases d <;> first | rfl | exact (hasType_some.1 ht).elim
  have : ∀ vs : List Value, (∀ v ∈ vs, intOf v = 0) → posSum vs = 0 ∧ negSum vs = 0 := by
    intro vs hv
    induction vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs ih =>
      have h1 := hv v (.head _)
      have h2 := ih fun x hx => hv x (.tail _ hx)
      simp only [posSum, negSum, List.map_cons, List.sum_cons, h1] at h2 ⊢; omega
  simp only [intsFit, this _ h0]; decide

def errUnless (b : Bool) (e : Err) : List Err := if b then [] else [e]

theorem errUnless_nil {b : Bool} {e : Err} : errUnless b e = [] ↔ b = true := by unfold errUnless; split <;> simp_all

theorem errUnless_kind {b : Bool} {e x : Err} (he : e = .overflow ∨ e = .argument) (hx : x ∈ errUnless b e) : x.ofPlan = false ∧ ∀ k, x ≠ .size k := by
  unfold errUnless at hx; split at hx
  · cases hx
  · cases List.mem_singleton.1 hx; rcases he with rfl | rfl <;> exact ⟨rfl, nofun⟩

def noValue (rows : List Row) : Bool := (datums rows).isEmpty

theorem sig_ret {p : Prop} [Decidable p] {a t : SqlType} (h : (if p then some a else none) = some t) : t = a :=
  (Option.some.inj (Option.ite_none_right_eq_some.1 h).2).symm

/-! ## SUM and AVG in FLOAT64 -/

/-- 意味: FLOAT64 の SUM。値は、足す順序によって変わりうる。 -/
def sumFloat : OpenAgg where
  text := "SUM"
  sig ts := if ts = [.float64] then some .float64 else none
  ret := .float64
  null := noValue
  fails rows := errUnless (allSmall rows) .overflow
  fact rows := sumFact (datums rows)
  sample rows := sumSample (datums rows)

theorem sumFloat_ok : sumFloat.Ok where
  ret h := sig_ret h
  fails _ _ hx := errUnless_kind (.inl rfl) hx
  perm hp h := errUnless_nil.2 (allSmall_perm hp (errUnless_nil.1 h))
  sample _ _ _ _ := sumSample_fits _

/-- For INT64 see `avgEntry`: the page lists overflow as an error of AVG and does not say in which type the total is formed.

意味: INT64 と FLOAT64 の AVG。結果は FLOAT64 で、足す順序によって変わりうる。INT64 では、合計が途中で INT64 の範囲を出うるなら、失敗しうる。 -/
def avgFloat : OpenAgg where
  text := "AVG"
  sig ts := if ts = [.int64] ∨ ts = [.float64] then some .float64 else none
  ret := .float64
  null := noValue
  fails rows := errUnless (allSmall rows && intsFit rows) .overflow
  fact rows := sumFact (datums rows)
  sample rows := sumSample (datums rows)

theorem avgFloat_ok : avgFloat.Ok where
  ret h := sig_ret h
  fails _ _ hx := errUnless_kind (.inl rfl) hx
  perm hp h := by
    have h := errUnless_nil.1 h
    rw [Bool.and_eq_true] at h
    exact errUnless_nil.2 (Bool.and_eq_true_iff.2 ⟨allSmall_perm hp h.1, intsFit_perm hp h.2⟩)
  sample _ _ _ _ := sumSample_fits _

/-- What becomes of the rest finer than a microsecond is not documented, as for `/` (`dividedInterval`). Each evaluation may cut or keep it.

意味: 引数の行の、INTERVAL の平均としてありうる 2 つの値。月、日、ナノ秒のそれぞれの合計を、NULL でない値の数で、`/` と同じに割ったもの。1 つ目は、
マイクロ秒の整数倍に切り捨てた値、2 つ目は、ナノ秒までの値。商がマイクロ秒の整数倍なら、2 つは同じ。 -/
def intervalMeans (rows : List Row) : Datum × Datum :=
  let x := sumParts id (datums rows)
  let n := (datums rows).length
  (SqlType.interval.build (dividedInterval x.1 x.2.1 x.2.2 n), SqlType.interval.build (intervalQuotient x.1 x.2.1 x.2.2 n))

/-- 意味: INTERVAL の AVG。結果は、`intervalMeans` の 2 つの値のどちらか。NULL でない値が無ければ NULL。合計が途中で型の範囲を出うるなら、失敗しうる。 -/
def avgInterval : OpenAgg where
  text := "AVG"
  sig ts := if ts = [.interval] then some .interval else none
  ret := .interval
  null := noValue
  fails rows := errUnless (decide (TotalFits .interval rows)) .overflow
  fact rows d := d == (intervalMeans rows).1 || d == (intervalMeans rows).2
  sample rows := (intervalMeans rows).1

theorem intervalMeans_typed {rows : List Row} (hn : noValue rows = false) (h : TotalFits .interval rows) :
    (intervalMeans rows).1.HasType .interval ∧ (intervalMeans rows).2.HasType .interval := by
  have h0 : ((datums rows).length : Int) ≠ 0 := by
    intro e
    rw [noValue, List.length_eq_zero_iff.1 (Int.ofNat_eq_zero.1 e)] at hn
    cases hn
  exact ⟨dividedInterval_typed h0 (h.sum rfl), intervalQuotient_typed h0 (h.sum rfl)⟩

theorem avgInterval_ok : avgInterval.Ok where
  ret h := sig_ret h
  fails _ _ hx := errUnless_kind (.inl rfl) hx
  perm hp h := errUnless_nil.2 (decide_eq_true ((of_decide_eq_true (errUnless_nil.1 h)).perm hp))
  sample _ _ hn h := ⟨(intervalMeans_typed hn (of_decide_eq_true (errUnless_nil.1 h))).1, by simp [avgInterval]⟩

/-- 題名: INTERVAL の AVG の結果としてありうるのは、マイクロ秒に切り捨てた平均と、ナノ秒までの平均の 2 つであり、ほかには無い

NULL でない値があり、合計が INTERVAL の範囲を出ないときのこと。

変数:
* `rows` — 引数の行
* `d` — 結果の値 -/
theorem avgInterval_two {rows : List Row} (hn : noValue rows = false) (h : TotalFits .interval rows) (d : Datum) :
    (∃ v, avgInterval.value v rows = .ok (some d)) ↔ d = (intervalMeans rows).1 ∨ d = (intervalMeans rows).2 := by
  have ht := intervalMeans_typed hn h
  have hnull : avgInterval.null rows = false := hn
  constructor
  · rintro ⟨v, hv⟩
    unfold OpenAgg.value at hv
    split at hv
    · cases hv
    · split at hv <;> cases hv
      have := (OpenAgg.pick_fits ‹_›).2
      simpa [avgInterval] using this
  · intro hd
    have fit : avgInterval.Fits rows d :=
      ⟨by rcases hd with rfl | rfl <;> first | exact ht.1 | exact ht.2, by simpa [avgInterval] using hd⟩
    refine ⟨some d, ?_⟩
    simp [OpenAgg.value, hnull, OpenAgg.pick_any fit]

-- what BigQuery gave: 1 month and 2 months 1 day; 1.9 µs below 0 (the second value is the one of the other mode of the source); three values and a NULL
example : intervalMeans [[some (.interval 1 0 0)], [some (.interval 2 1 0)]] = (.interval 1 15 43200000000000, .interval 1 15 43200000000000) := by decide
example : intervalMeans [[some (.interval 0 0 (-1900))]] = (.interval 0 0 (-1000), .interval 0 0 (-1900)) := by decide
example : (intervalMeans [[some (.interval 1 0 0)], [some (.interval (-2) 1 18000000000000)], [some (.interval 3 (-2) 500000000)], [none]]).1 =
    .interval 0 19 63600166666000 := by decide

/-! ## Statistical functions -/

/-- 意味: 統計の集約関数。`pop` は母集団についての値、`samp` は標本からの推定値。 -/
inductive Stat where
  | varPop | varSamp | stddevPop | stddevSamp
  deriving DecidableEq, Repr

def Stat.text : Stat → String
  | .varPop => "VAR_POP"
  | .varSamp => "VAR_SAMP"
  | .stddevPop => "STDDEV_POP"
  | .stddevSamp => "STDDEV_SAMP"
/-- 意味: 値を出すのに要る、NULL でない値の数。 -/
def Stat.least : Stat → Nat
  | .varPop | .stddevPop => 1
  | .varSamp | .stddevSamp => 2

/-- An overflow is taken as possible where the squares of the values may be too large; BigQuery was seen to return infinity there, which `fact` permits too.
For a single value that is NaN or infinite two rules of the page meet: 0 ("a single non-NULL input"), or NULL for the sample ("fewer than two non-NULL
inputs"), and NaN ("any input value is NaN"). Both are permitted. The source and BigQuery give NULL for the sample and NaN for the population.

意味: 分散と標準偏差。NULL でない値が足りなければ NULL。有限でない値があれば NaN。母集団についての値は、値が 1 つなら 0。ほかでは、0 以上。有限でない値が 1 つだけのときは、
どちらの規則による結果もありうる。 -/
def statAgg (s : Stat) : OpenAgg where
  text := s.text
  sig ts := if ts = [.int64] ∨ ts = [.numeric] ∨ ts = [.bignumeric] ∨ ts = [.float64] then some .float64 else none
  ret := .float64
  null rows := decide ((datums rows).length < s.least) && (datums rows).all (·.finite)
  mayNull rows := decide ((datums rows).length < s.least)
  fails rows := errUnless (allSmall rows) .overflow
  fact rows d :=
    if (datums rows).any (!·.finite) then d.isNaN || (decide (s.least = 1 ∧ (datums rows).length = 1) && d.nonNeg && d.nonPos)
    else !allSmall rows || (d.nonNeg && (decide ((datums rows).length ≠ 1) || d.nonPos))
  sample rows := if (datums rows).any (!·.finite) then floatNaN else floatZero

theorem statAgg_ok (s : Stat) : (statAgg s).Ok where
  ret h := sig_ret h
  fails _ _ hx := errUnless_kind (.inl rfl) hx
  perm hp h := errUnless_nil.2 (allSmall_perm hp (errUnless_nil.1 h))
  sample {ts t rows} _ _ _ _ := by
    simp only [OpenAgg.Fits, statAgg]
    split
    · exact ⟨trivial, by simp [show Datum.isNaN floatNaN = true by decide]⟩
    · refine ⟨trivial, ?_⟩
      have h2 : Datum.nonNeg floatZero = true := by decide
      have h3 : Datum.nonPos floatZero = true := by decide
      simp [h2, h3]

inductive PairStat where
  | corr | covarPop | covarSamp
  deriving DecidableEq, Repr

def PairStat.text : PairStat → String
  | .corr => "CORR"
  | .covarPop => "COVAR_POP"
  | .covarSamp => "COVAR_SAMP"
def PairStat.least : PairStat → Nat
  | .covarPop => 1
  | _ => 2

/-- 意味: `n` 個の組で、桁あふれを起こしえない値であること。相関係数では、共分散より狭い範囲（`Datum.tiny`）。 -/
def PairStat.fits (s : PairStat) (n : Nat) (d : Datum) : Bool := if s = .corr then d.tiny n else d.small n

/-- 意味: どちらの値も NULL でない組。 -/
def pairsOf (rows : List Row) : List (Datum × Datum) :=
  rows.filterMap fun | [some a, some b] => some (a, b) | _ => none

/-- 意味: 相関係数と共分散。NULL を含む組は数えない。組が足りなければ NULL。有限でない値があれば NaN。両方に当たるとき
（組が 1 つで、有限でない値がある）は、どちらの結果もありうる（`statAgg` と同じ）。相関係数は、NaN か、−1 以上 1 以下（丸めの誤差は、
文書に書かれていないので、範囲については何も述べない）。母集団の共分散は、組が 1 つなら 0。 -/
def pairAgg (s : PairStat) : OpenAgg where
  text := s.text
  sig
    | [a, b] => if a = b ∧ (a = .int64 ∨ a = .numeric ∨ a = .bignumeric ∨ a = .float64) then some .float64 else none
    | _ => none
  ret := .float64
  null rows := decide ((pairsOf rows).length < s.least) && (pairsOf rows).all fun p => p.1.finite && p.2.finite
  mayNull rows := decide ((pairsOf rows).length < s.least)
  fails rows := errUnless ((pairsOf rows).all fun p => s.fits rows.length p.1 && s.fits rows.length p.2) .overflow
  fact rows d :=
    if (pairsOf rows).any (fun p => !p.1.finite || !p.2.finite) then
      d.isNaN || (decide (s = .covarPop ∧ (pairsOf rows).length = 1) && d.nonNeg && d.nonPos)
    else !decide (s = .covarPop ∧ (pairsOf rows).length = 1) || (d.nonNeg && d.nonPos)
  sample rows := if (pairsOf rows).any (fun p => !p.1.finite || !p.2.finite) then floatNaN else floatZero

theorem pairAgg_ok (s : PairStat) : (pairAgg s).Ok where
  ret {ts t} h := by
    simp only [pairAgg] at h ⊢
    split at h
    · exact sig_ret h
    · cases h
  fails _ _ hx := errUnless_kind (.inl rfl) hx
  perm {rows rows'} hp h := by
    refine errUnless_nil.2 ?_
    have h := errUnless_nil.1 h
    have hq : (pairsOf rows').Perm (pairsOf rows) := hp.filterMap _
    rwa [hq.all_eq, hp.length_eq]
  sample {ts t rows} _ _ _ _ := by
    simp only [OpenAgg.Fits, pairAgg]
    split
    · exact ⟨trivial, by simp [show Datum.isNaN floatNaN = true by decide]⟩
    · refine ⟨trivial, ?_⟩
      have h2 : Datum.nonNeg floatZero = true := by decide
      have h3 : Datum.nonPos floatZero = true := by decide
      simp [h2, h3]

/-! ## Approximate functions -/

/-- 意味: APPROX_COUNT_DISTINCT。近似の値で、0 以上であることだけが分かっている。NULL でない値が無いときの値は、文書に書かれていない。 -/
def approxCount : OpenAgg where
  text := "APPROX_COUNT_DISTINCT"
  sig
    | [_] => some .int64
    | _ => none
  ret := .int64
  null _ := false
  fact _ d := d.nonNeg
  sample _ := .int 0

theorem approxCount_ok : approxCount.Ok where
  ret {ts t} h := by simp only [approxCount] at h ⊢; split at h <;> cases h; rfl
  fails _ _ := nofun
  perm _ _ := rfl
  sample _ _ _ _ := ⟨show InInt64 0 by decide, by simp [approxCount, Datum.nonNeg]⟩

/-- 意味: 個数の引数。どの行でも同じ値で、位置 `i` の列にある。1 以上、INT64 の最大より小さい数でなければ、使えない。 -/
def numberAt (i : Nat) (rows : List Row) : Option Nat :=
  match rows with
  | [] => none
  | r :: _ => match r[i]? with
    | some (some (.int n)) => if 1 ≤ n ∧ n < int64Max then some n.toNat else none
    | _ => none

/-- The largest number is not in the reference. BigQuery refuses more than 100,000 in APPROX_QUANTILES and more than 10,000 in APPROX_TOP_COUNT and
APPROX_TOP_SUM.

意味: どの行も、位置 `i` の列に、使える個数を持ち、それが `most` 以下であること。 -/
def numbersAt (i most : Nat) (rows : List Row) : Bool :=
  rows.all fun r => (numberAt i [r]).isSome && decide ((numberAt i [r]).getD 0 ≤ most)

theorem numbersAt_perm {i most : Nat} {rows rows' : List Row} (hp : rows'.Perm rows) (h : numbersAt i most rows = true) : numbersAt i most rows' = true := by
  rwa [numbersAt, hp.all_eq]

theorem numberAt_cons {i : Nat} {r : Row} {rs : List Row} : numberAt i (r :: rs) = numberAt i [r] := rfl

theorem numberAt_range {i n : Nat} {rows : List Row} (h : numberAt i rows = some n) : 1 ≤ n ∧ (n : Int) < int64Max := by
  unfold numberAt at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h; omega
    · cases h

/-- 意味: 昇順に並んでいること。隣どうしだけでなく、どの 2 つも。 -/
def inOrder : List Value → Bool
  | [] => true
  | v :: vs => vs.all (fun w => v.le w) && inOrder vs

theorem ascending_replicate (n : Nat) (v : Value) : inOrder (List.replicate n v) = true := by
  have self : v.le v = true := (Value.le_total v v).elim id id
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, inOrder, ih, Bool.and_true, List.all_eq_true]
                 intro w hw; rw [(List.mem_replicate.1 hw).2]; exact self

/-- Over rows whose values are all NULL the page says NULL; under RESPECT NULLS BigQuery was seen to return an array of NULLs. Both are permitted.

意味: APPROX_QUANTILES。個数に 1 を足した数の要素を持つ配列で、NULL でない要素は昇順に並ぶ。NULL の値を渡していなければ、NULL の要素は無い。
どの値になるかは分からない。行が無ければ NULL。どの値も NULL なら、NULL か、NULL の要素を持ちうる配列。 -/
def approxQuantiles (t : SqlType) : OpenAgg where
  text := "APPROX_QUANTILES"
  sig ts := if ts = [t, .int64] ∧ t.isArray = false then some (.array t) else none
  ret := .array t
  null := List.isEmpty
  mayNull := noValue
  fails rows := errUnless (numbersAt 1 100000 rows) .argument
  fact rows
    | .arr xs => decide (some xs.length = (numberAt 1 rows).map (· + 1)) && inOrder (nonNull xs) &&
        (rows.any (fun r => (r.headD none).isNone) || xs.all (·.isSome))
    | _ => false
  sample rows := .arr (List.replicate ((numberAt 1 rows).getD 0 + 1) (some t.someValue))

theorem approxQuantiles_ok (t : SqlType) : (approxQuantiles t).Ok where
  ret h := sig_ret h
  fails _ _ hx := errUnless_kind (.inr rfl) hx
  perm hp h := errUnless_nil.2 (numbersAt_perm hp (errUnless_nil.1 h))
  sample {ts u rows} _ _ hn hf := by
    have hf := errUnless_nil.1 hf
    cases rows with
    | nil => cases hn
    | cons r rs =>
      simp only [numbersAt, List.all_cons, Bool.and_eq_true] at hf
      obtain ⟨n, h⟩ := Option.isSome_iff_exists.1 hf.1.1
      have hr := numberAt_range h
      rw [← numberAt_cons (rs := rs)] at h
      simp only [OpenAgg.Fits, approxQuantiles, h, Option.getD_some, List.length_replicate, Option.map_some, decide_true, Bool.true_and]
      refine ⟨⟨?_, allHaveType_iff.2 fun v hv => ?_⟩, ?_⟩
      · simp only [List.length_replicate, InInt64, int64Min, int64Max] at hr ⊢; omega
      · rw [(List.mem_replicate.1 hv).2]; exact hasType_some.2 (SqlType.someValue_hasType _)
      · have : nonNull (List.replicate (n + 1) (some t.someValue)) = List.replicate (n + 1) (some t.someValue) := by
          simp [nonNull]
        simp only [this, ascending_replicate, Bool.true_and, Bool.or_eq_true, List.all_eq_true]
        exact .inr fun v hv => by rw [(List.mem_replicate.1 hv).2]; rfl

/-- 意味: 要素がどれも、値と数の組で、数が 0 以上であること。 -/
def counted (xs : List Value) : Bool := xs.all fun | some (.struct [_, some n]) => n.nonNeg | _ => false

/-- The page states no order of the elements: they are descending in its examples and were so in BigQuery.

意味: APPROX_TOP_COUNT。値と回数の組の配列。要素の数は、指定した個数以下。どの値が入り、回数がいくつかは、近似である。並ぶ順序は、文書に書かれていないので、
何も述べない。 -/
def approxTopCount (t : SqlType) : OpenAgg where
  text := "APPROX_TOP_COUNT"
  sig ts := if ts = [t, .int64] ∧ t.isArray = false then some (.array (.struct [("value", t), ("count", .int64)])) else none
  ret := .array (.struct [("value", t), ("count", .int64)])
  null := List.isEmpty
  fails rows := errUnless (numbersAt 1 10000 rows) .argument
  fact rows
    | .arr xs => decide (xs.length ≤ (numberAt 1 rows).getD 0) && counted xs
    | _ => false
  sample _ := .arr []

theorem approxTopCount_ok (t : SqlType) : (approxTopCount t).Ok where
  ret h := sig_ret h
  fails _ _ hx := errUnless_kind (.inr rfl) hx
  perm hp h := errUnless_nil.2 (numbersAt_perm hp (errUnless_nil.1 h))
  sample _ _ _ _ := ⟨⟨by decide, trivial⟩, by simp [approxTopCount, counted]⟩

def weightsOf (rows : List Row) : List Datum := rows.filterMap fun r => (r[1]?).getD none

/-- 意味: 合計が、重みの型の範囲にあること。FLOAT64 では、値が大きすぎないことで足りる。 -/
def totalFits (w : SqlType) (int : Int) (parts : Int × Int × Int) : Bool :=
  match w with
  | .int64 => decide (InInt64 int)
  | .float64 => true
  | w => decide ((w.build parts).HasType w)

/-- 意味: APPROX_TOP_SUM の重みが使えること。負でも NaN でもない。合計は、`SUM` と同じ条件で桁あふれしない。 -/
def weightsFit (w : SqlType) (rows : List Row) : Bool :=
  (weightsOf rows).all Datum.nonNeg && (weightsOf rows).all (Datum.small rows.length) &&
    totalFits w ((weightsOf rows).map fun | .int i => i | _ => 0).sum (sumParts id (weightsOf rows))

private theorem sum_perm_int {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ ih ih' => rw [ih, ih']

theorem weightsFit_perm {w : SqlType} {rows rows' : List Row} (hp : rows'.Perm rows) (h : weightsFit w rows = true) : weightsFit w rows' = true := by
  have hw : (weightsOf rows').Perm (weightsOf rows) := hp.filterMap _
  rw [← h]
  simp only [weightsFit, sumParts, hw.all_eq, hp.length_eq, sum_perm_int (hw.map _)]

/-- 意味: APPROX_TOP_SUM。値と、重みの合計の組の配列。要素の数は、指定した個数以下。大きい順に並ぶと文書にあるが、合計は近似なので、ここでは述べない。 -/
def approxTopSum (t w : SqlType) : OpenAgg where
  text := "APPROX_TOP_SUM"
  sig ts := if ts = [t, w, .int64] ∧ t.isArray = false ∧ (w = .int64 ∨ w = .numeric ∨ w = .bignumeric ∨ w = .float64) then
    some (.array (.struct [("value", t), ("sum", w)])) else none
  ret := .array (.struct [("value", t), ("sum", w)])
  null := List.isEmpty
  fails rows := errUnless (numbersAt 2 10000 rows && weightsFit w rows) .argument
  fact rows
    | .arr xs => decide (xs.length ≤ (numberAt 2 rows).getD 0)
    | _ => false
  sample _ := .arr []

theorem approxTopSum_ok (t w : SqlType) : (approxTopSum t w).Ok where
  ret h := sig_ret h
  fails _ _ hx := errUnless_kind (.inr rfl) hx
  perm hp h := errUnless_nil.2 (by
    have h := errUnless_nil.1 h
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨numbersAt_perm hp h.1, weightsFit_perm hp h.2⟩)
  sample _ _ _ _ := ⟨⟨by decide, trivial⟩, by simp [approxTopSum]⟩

/-! ## Sketches

The bytes of a sketch are not documented, and whether bytes are a sketch, and of the right kind, cannot be seen. So every
function that reads sketches may fail as soon as there is one. -/

/-- 意味: スケッチを作る関数、合わせる関数、読む関数。 -/
inductive Sketch where
  | hllInit | hllMerge | hllMergePartial
  | kllInitInt | kllInitFloat | kllMergePartial
  | kllMergeInt | kllMergeFloat | kllPointInt | kllPointFloat
  deriving DecidableEq, Repr

namespace Sketch

def text : Sketch → String
  | hllInit => "HLL_COUNT.INIT"
  | hllMerge => "HLL_COUNT.MERGE"
  | hllMergePartial => "HLL_COUNT.MERGE_PARTIAL"
  | kllInitInt => "KLL_QUANTILES.INIT_INT64"
  | kllInitFloat => "KLL_QUANTILES.INIT_FLOAT64"
  | kllMergePartial => "KLL_QUANTILES.MERGE_PARTIAL"
  | kllMergeInt => "KLL_QUANTILES.MERGE_INT64"
  | kllMergeFloat => "KLL_QUANTILES.MERGE_FLOAT64"
  | kllPointInt => "KLL_QUANTILES.MERGE_POINT_INT64"
  | kllPointFloat => "KLL_QUANTILES.MERGE_POINT_FLOAT64"

def ret : Sketch → SqlType
  | hllInit | hllMergePartial | kllInitInt | kllInitFloat | kllMergePartial => .bytes
  | hllMerge | kllPointInt => .int64
  | kllPointFloat => .float64
  | kllMergeInt => .array .int64
  | kllMergeFloat => .array .float64

def takes : Sketch → List SqlType → Bool
  | hllInit, ts => decide (ts = [.int64] ∨ ts = [.numeric] ∨ ts = [.bignumeric] ∨ ts = [.string] ∨ ts = [.bytes] ∨
      ts = [.int64, .int64] ∨ ts = [.numeric, .int64] ∨ ts = [.bignumeric, .int64] ∨ ts = [.string, .int64] ∨ ts = [.bytes, .int64])
  | hllMerge, ts | hllMergePartial, ts | kllMergePartial, ts => decide (ts = [.bytes])
  | kllInitInt, ts => decide (ts = [.int64] ∨ ts = [.int64, .int64] ∨ ts = [.int64, .int64, .int64])
  | kllInitFloat, ts => decide (ts = [.float64] ∨ ts = [.float64, .int64] ∨ ts = [.float64, .int64, .int64])
  | kllMergeInt, ts | kllMergeFloat, ts => decide (ts = [.bytes, .int64])
  | kllPointInt, ts | kllPointFloat, ts => decide (ts = [.bytes, .float64])

/-- 意味: 値からスケッチを作る関数であること。ほかは、スケッチを読む。 -/
def makes : Sketch → Bool
  | hllInit | kllInitInt | kllInitFloat => true
  | _ => false

/-- 意味: スケッチから分位の値を読む関数であること。 -/
def quantiles : Sketch → Bool
  | kllMergeInt | kllMergeFloat | kllPointInt | kllPointFloat => true
  | _ => false

/-- 意味: スケッチのほかの引数（精度、重み、分位の個数、分位の位置）が、文書にある範囲にあること。書かれていなければ、既定の値である。 -/
def paramsFit : Sketch → Row → Bool
  | hllInit, r => within r[1]? 10 24
  | kllPointInt, r | kllPointFloat, r => match (r[1]? : Option Value) with
    | some (some (.float x)) => (Float.Model.ofInt 0).le x && x.le (.ofInt 1)
    | _ => false
  | _, r => within r[1]? 1 100000 && within r[2]? 1 2147483647
where within : Option Value → Int → Int → Bool
  | none, _, _ => true
  | some (some (.int n)), lo, hi => decide (lo ≤ n ∧ n ≤ hi)
  | _, _, _ => false

/-- The pages do not say that an argument outside its range is accepted where there is no sketch.

意味: 失敗しえないこと。ほかの引数がどの行でも範囲にあり、スケッチを読む関数では、さらに、NULL でないスケッチが無い。 -/
def safe (s : Sketch) (rows : List Row) : Bool := (s.makes || noValue rows) && rows.all s.paramsFit

/-- HLL_COUNT.INIT: "If the input is NULL, this function returns NULL"; nothing is said about no rows at all.

意味: NULL でない値が 1 つも無い並びについて、結果が NULL になると文書が述べていること。`HLL_COUNT.INIT` では、行が 1 つはあるとき。 -/
def nullTold : Sketch → List Row → Bool
  | hllInit, rows => !rows.isEmpty
  | hllMergePartial, _ | kllMergePartial, _ => true
  | _, _ => false

/-- 意味: スケッチの集約関数。NULL でない値が 1 つも無いとき、`HLL_COUNT.MERGE` は 0。文書が NULL になると述べている関数は NULL。ほかの関数については、文書に
書かれていないので、NULL も、NULL でない値もありうる。分位の値を読む関数は、NULL でないスケッチがあっても NULL になりうる。値を 1 つも
含まないスケッチがありうるかも、その分位も、文書に書かれていない。 -/
def agg (s : Sketch) : OpenAgg where
  text := s.text
  sig ts := if s.takes ts = true then some s.ret else none
  ret := s.ret
  null rows := s.nullTold rows && noValue rows
  mayNull rows := decide (s ≠ hllMerge) && (s.quantiles || noValue rows)
  fails rows := errUnless (s.safe rows) .argument
  fact rows d := !decide (s = hllMerge) || (d.nonNeg && (!noValue rows || d.nonPos))
  sample _ := s.ret.someValue

theorem agg_ok (s : Sketch) : s.agg.Ok where
  ret h := sig_ret h
  fails _ _ hx := errUnless_kind (.inr rfl) hx
  perm {rows rows'} hp h := errUnless_nil.2 (by
    have h := errUnless_nil.1 h
    simp only [safe, Bool.and_eq_true, Bool.or_eq_true, noValue] at h ⊢
    exact ⟨h.1.imp_right fun e => by rwa [(datums_perm hp).isEmpty_eq], by rw [hp.all_eq]; exact h.2⟩)
  sample _ _ _ _ := ⟨SqlType.someValue_hasType _, by
    cases s <;> simp [agg, ret, SqlType.someValue, Datum.nonNeg, Datum.nonPos]⟩

end Sketch

end Flowtract.GoogleSql.Core
