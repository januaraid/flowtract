import Flowtract.GoogleSql.Core.Agg.Entry

/-!
# Flowtract.GoogleSql.Core.Agg.Exact — aggregate functions with a value for every list

Source: aggregate_functions of the GoogleSQL reference of BigQuery. All of them ignore NULL and give NULL if no value is
left; `STRING_AGG` and `ARRAY_CONCAT_AGG` depend on the order, the others do not.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 1 つ目の引数の、NULL でない値の並び。 -/
def datums (rows : List Row) : List Datum := (firstCol rows).filterMap id

theorem mem_datums {rows : List Row} {d : Datum} : d ∈ datums rows ↔ some d ∈ firstCol rows := by
  simp [datums, List.mem_filterMap]

theorem firstCol_of_typed {rows : List Row} {t : SqlType} {ts : List SqlType} (h : ∀ r ∈ rows, r.Typed (t :: ts)) :
    ∀ v ∈ firstCol rows, v.HasType t := by
  intro v hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  match r, h r hr with
  | _ :: _, h => exact Datum.optHasType_iff.1 h.1

theorem datums_typed {rows : List Row} {t : SqlType} {ts : List SqlType} (h : ∀ r ∈ rows, r.Typed (t :: ts)) :
    ∀ d ∈ datums rows, d.HasType t := fun _ hd => hasType_some.1 (firstCol_of_typed h _ (mem_datums.1 hd))

theorem datums_perm {rows rows' : List Row} (h : rows'.Perm rows) : (datums rows').Perm (datums rows) := (h.map _).filterMap _

/-! ## SUM and AVG of the exact types -/

/-- 意味: 値を作る数。NUMERIC と BIGNUMERIC では 1 つ（単位の数）、INTERVAL では、月、日、マイクロ秒の 3 つ。 -/
def Datum.parts : Datum → Int × Int × Int
  | .numeric n | .bignumeric n => (n, 0, 0)
  | .interval m d u => (m, d, u)
  | _ => (0, 0, 0)

/-- `Datum.parts` the other way round. -/
def SqlType.build : SqlType → Int × Int × Int → Datum
  | .bignumeric, x => .bignumeric x.1
  | .interval, x => .interval x.1 x.2.1 x.2.2
  | _, x => .numeric x.1

/-- 意味: 値を作る数ごとの合計。`f` を、足す前にそれぞれの数に適用する。 -/
def sumParts (f : Int → Int) (ds : List Datum) : Int × Int × Int :=
  ((ds.map fun d => f d.parts.1).sum, (ds.map fun d => f d.parts.2.1).sum, (ds.map fun d => f d.parts.2.2).sum)

def SqlType.summed : SqlType → Bool
  | .numeric | .bignumeric | .interval => true
  | _ => false

/-- As for INT64 (`sumDen`): the documentation says that SUM fails on overflow and does not say whether an intermediate sum
may overflow where the result does not. So the error is permitted whenever some order of adding could overflow: the sum of
the positive or that of the negative numbers is outside the type.

意味: どの順に足しても、途中で型の範囲を出ないこと。正の数だけの合計と、負の数だけの合計が、どちらも型の範囲にある。 -/
def TotalFits (t : SqlType) (rows : List Row) : Prop :=
  (t.build (sumParts (max · 0) (datums rows))).HasType t ∧ (t.build (sumParts (min · 0) (datums rows))).HasType t

instance {t : SqlType} {rows : List Row} : Decidable (TotalFits t rows) := by unfold TotalFits; infer_instance

/-- 意味: 型の範囲にある値か、桁あふれのエラー。 -/
def inType (t : SqlType) (d : Datum) : Except Err Value := if d.HasType t then .ok (some d) else .error .overflow

theorem inType_judged {t : SqlType} {d : Datum} : Judged (inType t d) t := by
  unfold inType; split
  · exact hasType_some.2 ‹_›
  · rfl

/-- 意味: NUMERIC、BIGNUMERIC、INTERVAL の合計。正確な合計で、INTERVAL では、月、日、マイクロ秒をそれぞれ足す。 -/
def sumValue (t : SqlType) (rows : List Row) : Except Err Value :=
  if (datums rows).isEmpty then .ok none else inType t (t.build (sumParts id (datums rows)))

/-- `n / d` rounded to an integer, halves away from zero.

意味: 整数の商を、最も近い整数に丸めた値。ちょうど中間なら 0 から遠いほう。 -/
def roundDiv (n : Int) (d : Nat) : Int := n.sign * ((2 * n.natAbs + d) / (2 * d) : Nat)

example : roundDiv 7 2 = 4 ∧ roundDiv (-7) 2 = -4 ∧ roundDiv 10 3 = 3 ∧ roundDiv 0 5 = 0 := by decide

/-- 意味: NUMERIC と BIGNUMERIC の平均。正確な合計を行数で割り、型の最後の桁に丸める。 -/
def avgValue (t : SqlType) (rows : List Row) : Except Err Value :=
  if (datums rows).isEmpty then .ok none else
    inType t (t.build (roundDiv (sumParts id (datums rows)).1 (datums rows).length, 0, 0))

theorem roundDiv_le (n : Int) {d : Nat} (hd : 0 < d) : (0 ≤ n → 0 ≤ roundDiv n d ∧ roundDiv n d ≤ n) ∧ (n ≤ 0 → n ≤ roundDiv n d ∧ roundDiv n d ≤ 0) := by
  have key : (2 * n.natAbs + d) / (2 * d) ≤ n.natAbs := by
    rcases Nat.eq_zero_or_pos n.natAbs with h | h
    · rw [h, Nat.mul_zero, Nat.zero_add]; exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
    · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
      have h1 : n.natAbs * 1 ≤ n.natAbs * d := Nat.mul_le_mul_left _ hd
      rw [Nat.succ_mul n.natAbs, Nat.mul_left_comm n.natAbs]; omega
  generalize hq : (2 * n.natAbs + d) / (2 * d) = q at key
  unfold roundDiv
  rw [hq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Int.lt_or_eq_of_le h with h' | h'
    · rw [Int.sign_eq_one_of_pos h']; omega
    · subst h'; simp
  · rcases Int.lt_or_eq_of_le h with h' | h'
    · rw [Int.sign_eq_neg_one_of_neg h']; omega
    · subst h'; simp

theorem sum_between (ds : List Int) : (ds.map (min · 0)).sum ≤ ds.sum ∧ ds.sum ≤ (ds.map (max · 0)).sum ∧
    (ds.map (min · 0)).sum ≤ 0 ∧ 0 ≤ (ds.map (max · 0)).sum := by
  induction ds with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem sum_map_between (ds : List Datum) (g : Datum → Int) :
    (ds.map fun d => min (g d) 0).sum ≤ (ds.map fun d => id (g d)).sum ∧ (ds.map fun d => id (g d)).sum ≤ (ds.map fun d => max (g d) 0).sum ∧
      (ds.map fun d => min (g d) 0).sum ≤ 0 ∧ 0 ≤ (ds.map fun d => max (g d) 0).sum := by
  simpa [List.map_map, Function.comp_def] using sum_between (ds.map g)

theorem TotalFits.sum {t : SqlType} {rows : List Row} (h : TotalFits t rows) (ht : t.summed = true) :
    (t.build (sumParts id (datums rows))).HasType t := by
  have h1 := sum_map_between (datums rows) (·.parts.1)
  have h2 := sum_map_between (datums rows) (·.parts.2.1)
  have h3 := sum_map_between (datums rows) (·.parts.2.2)
  cases t <;> simp only [SqlType.summed, Bool.false_eq_true] at ht <;>
    simp only [TotalFits, SqlType.build, sumParts, Datum.HasType] at h ⊢ <;> omega

theorem TotalFits.avg {t : SqlType} {rows : List Row} (h : TotalFits t rows) (ht : t = .numeric ∨ t = .bignumeric) (hn : (datums rows).isEmpty = false) :
    (t.build (roundDiv (sumParts id (datums rows)).1 (datums rows).length, 0, 0)).HasType t := by
  have h1 := h.sum (by rcases ht with rfl | rfl <;> rfl)
  have hl : 0 < (datums rows).length := List.length_pos_iff.2 (by intro e; simp [e] at hn)
  have h2 := roundDiv_le (sumParts id (datums rows)).1 hl
  rcases ht with rfl | rfl <;> simp only [SqlType.build, Datum.HasType, numericMax, bignumericMin, bignumericMax] at h1 ⊢ <;>
    rcases Int.le_total 0 (sumParts id (datums rows)).1 with h0 | h0 <;> first
      | (have := h2.1 h0; omega)
      | (have := h2.2 h0; omega)

private theorem sum_perm' {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ ih ih' => rw [ih, ih']

theorem TotalFits.perm {t : SqlType} {rows rows' : List Row} (hp : rows'.Perm rows) (h : TotalFits t rows) : TotalFits t rows' := by
  have hd := datums_perm hp
  have : ∀ f, sumParts f (datums rows') = sumParts f (datums rows) := fun f => by
    simp only [sumParts, sum_perm' (hd.map _)]
  simpa only [TotalFits, this] using h

def sumMore (t : SqlType) (rows : List Row) : List Err := if TotalFits t rows then [] else [.overflow]

theorem sumMore_kind {t : SqlType} : ∀ rows, ∀ x ∈ sumMore t rows, x.ofPlan = false ∧ ∀ k, x ≠ .size k := by
  intro rows x hx
  unfold sumMore at hx; split at hx
  · cases hx
  · cases List.mem_singleton.1 hx; exact ⟨rfl, nofun⟩

/-- 意味: SUM。NUMERIC、BIGNUMERIC、INTERVAL の値を足す。

例: `1.5` と `2.25` の合計は `3.75`。 -/
def sumEntry (t : SqlType) : AggEntry where
  text := "SUM"
  sig ts := if ts = [t] ∧ t.summed = true then some t else none
  run _ rows := settled (sumValue t rows) (sumMore t rows)
  safe := TotalFits t

theorem sumEntry_ok (t : SqlType) : (sumEntry t).Ok := by
  refine AggEntry.Ok.settled (fun {ts u v rows} hs _ => ?_) sumMore_kind (fun v rows k h => ?_) (fun v k h => ?_)
    (fun {ts u v rows rows'} hs _ hsafe hp => ⟨ite_eq_left (hsafe.perm hp), fun e he => ?_⟩)
  · split at hs <;> cases hs
    unfold sumValue; split
    · exact Value.null_hasType _
    · exact inType_judged
  · unfold sumValue inType at h; (repeat' split at h) <;> cases h
  · cases h
  · have hq := (Option.ite_none_right_eq_some.1 hs).1.2
    unfold sumValue inType at he
    split at he
    · cases he
    · rw [ite_eq_left ((hsafe.perm hp).sum hq)] at he; cases he

/-- 意味: AVG。NUMERIC と BIGNUMERIC の平均。 -/
def avgEntry (t : SqlType) : AggEntry where
  text := "AVG"
  sig ts := if ts = [t] ∧ (t = .numeric ∨ t = .bignumeric) then some t else none
  run _ rows := settled (avgValue t rows) (sumMore t rows)
  safe := TotalFits t

theorem avgEntry_ok (t : SqlType) : (avgEntry t).Ok := by
  refine AggEntry.Ok.settled (fun {ts u v rows} hs _ => ?_) sumMore_kind (fun v rows k h => ?_) (fun v k h => ?_)
    (fun {ts u v rows rows'} hs _ hsafe hp => ⟨ite_eq_left (hsafe.perm hp), fun e he => ?_⟩)
  · split at hs <;> cases hs
    unfold avgValue; split
    · exact Value.null_hasType _
    · exact inType_judged
  · unfold avgValue inType at h; (repeat' split at h) <;> cases h
  · cases h
  · have hq := (Option.ite_none_right_eq_some.1 hs).1.2
    unfold avgValue inType at he
    split at he
    · cases he
    · rename_i hn
      rw [ite_eq_left ((hsafe.perm hp).avg hq (by simpa using hn))] at he; cases he

example : (sumEntry .numeric).run none [[some (.numeric 1500000000)], [none], [some (.numeric 2250000000)]] = .pure (some (.numeric 3750000000)) := by
  decide
example : (avgEntry .numeric).run none [[some (.numeric 1000000000)], [some (.numeric 1000000000)], [some (.numeric 0)]] =
    .pure (some (.numeric 666666667)) := by decide
example : (sumEntry .interval).run none [[some (.interval 1 2 3)], [some (.interval 1 0 (-5))]] = .pure (some (.interval 2 2 (-2))) := by decide

/-! ## BIT_AND, BIT_OR, BIT_XOR -/

inductive BitOp where
  | and | or | xor
  deriving DecidableEq, Repr

def BitOp.app : BitOp → BitVec 64 → BitVec 64 → BitVec 64
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .xor => (· ^^^ ·)

/-- 意味: 整数の、2 の補数で表した 64 ビット。 -/
def Datum.bits : Datum → BitVec 64
  | .int i => .ofInt 64 i
  | _ => 0

/-- 意味: BIT_AND、BIT_OR、BIT_XOR。INT64 の値を、ビットごとに合わせる。 -/
def bitValue (o : BitOp) (rows : List Row) : Value :=
  match datums rows with
  | [] => none
  | d :: ds => some (.int (ds.foldl (fun a b => o.app a b.bits) d.bits).toInt)

def bitEntry (o : BitOp) : AggEntry where
  text := match o with | .and => "BIT_AND" | .or => "BIT_OR" | .xor => "BIT_XOR"
  sig ts := if ts = [.int64] then some .int64 else none
  run _ rows := settled (.ok (bitValue o rows)) []

/-- A function that never fails is `Ok` if its value has the type. -/
theorem AggEntry.Ok.total {text : String} {sig : List SqlType → Option SqlType} {f : Value → List Row → Value}
    (value : ∀ {ts t v rows}, sig ts = some t → (∀ r ∈ rows, Row.Typed r ts) → (f v rows).HasType t) :
    (⟨text, sig, fun v rows => Core.settled (.ok (f v rows)) [], [], fun _ => True⟩ : AggEntry).Ok :=
  .settled value (fun _ _ => nofun) nofun nofun fun _ _ _ _ => ⟨rfl, nofun⟩

theorem bitEntry_ok (o : BitOp) : (bitEntry o).Ok := by
  refine .total (fun {ts t v rows} hs _ => ?_)
  split at hs <;> cases hs
  unfold bitValue; split
  · exact Value.null_hasType _
  · refine hasType_some.2 ?_
    generalize List.foldl _ _ _ = b
    have h1 := BitVec.toInt_lt (x := b)
    have h2 := BitVec.le_toInt (x := b)
    simp only [Datum.HasType, InInt64, int64Min, int64Max]
    omega

example : bitValue .and [[some (.int 61441)], [none], [some (.int 161)]] = some (.int 1) ∧ bitValue .or [[some (.int 61441)], [some (.int 161)]] = some (.int 61601) ∧
    bitValue .xor [[some (.int 5678)], [some (.int 1234)]] = some (.int 4860) ∧ bitValue .and [[none]] = none ∧
    bitValue .and [[some (.int (-1))], [some (.int (-8))]] = some (.int (-8)) := by decide

/-! ## COUNTIF -/

/-- COUNTIF: the number of rows whose value is TRUE (aggregate_functions, "COUNTIF"). -/
def countIfEntry : AggEntry where
  text := "COUNTIF"
  sig ts := if ts = [.bool] then some .int64 else none
  run _ rows := sizeDen .count (rows.filter fun r => r.headD none = some (.bool true)).length
  sizes := [.count]

theorem countIfEntry_ok : countIfEntry.Ok where
  typed {ts t v rows} hs _ := by
    simp only [countIfEntry] at hs ⊢
    split at hs <;> cases hs
    unfold sizeDen; split
    · exact ⟨hasType_some.2 ‹InInt64 _›, nofun⟩
    · exact ⟨Value.null_hasType _, fun _ => rfl⟩
  good v rows := by
    simp only [countIfEntry, sizeDen]; split
    · exact fun _ => rfl
    · exact nofun
  proper {ts t v rows} _ _ x hx := by
    simp only [countIfEntry, sizeDen] at hx; split at hx
    · cases hx
    · rw [List.mem_singleton.1 hx]; rfl
  sized v rows k hx := by
    simp only [countIfEntry, sizeDen] at hx; split at hx
    · cases hx
    · cases List.mem_singleton.1 hx; exact .head _
  empty v k hx := by
    exact absurd hx (by simp [countIfEntry, sizeDen, EDen.pure, InInt64, int64Min, int64Max])
  safe {ts t v rows rows'} _ _ _ _ x hx := by
    simp only [countIfEntry, sizeDen] at hx; split at hx
    · cases hx
    · exact ⟨_, List.mem_singleton.1 hx⟩

/-! ## MIN and MAX of the types in which different values are equal -/

def Datum.isNaN : Datum → Bool
  | .float x => x.isNaN
  | _ => false

/-- MIN and MAX of FLOAT64 (NaN if a value is NaN; `0` and `-0` are equal and either may be given) and of INTERVAL (1 month equals
30 days, and either may be given): the first extreme value in the order of the rows.

意味: 最小の値、最大の値。NaN があれば NaN。等しいが同じでない値があるときは、そのうち、行の並びで先に来るもの。 -/
def extremeValue (max : Bool) (rows : List Row) : Value :=
  match (datums rows).find? Datum.isNaN with
  | some d => some d
  | none => extreme (fun a b => if max then b.le a else a.le b) (firstCol rows)

def extremeEntry (max : Bool) (t : SqlType) : AggEntry where
  text := if max then "MAX" else "MIN"
  sig ts := if ts = [t] ∧ (t = .float64 ∨ t = .interval) then some t else none
  run _ rows := settled (.ok (extremeValue max rows)) []

theorem extremeEntry_ok (max : Bool) (t : SqlType) : (extremeEntry max t).Ok := by
  refine .total (fun {ts u v rows} hs ht => ?_)
  split at hs <;> cases hs
  rename_i h
  obtain ⟨rfl, h⟩ := h
  unfold extremeValue; split
  · rename_i d hd; exact hasType_some.2 (datums_typed ht _ (List.mem_of_find?_eq_some hd))
  · unfold extreme
    have : ∀ v ∈ sortBy (fun a b : Value => if max then b.le a else a.le b) (nonNull (firstCol rows)), v.HasType t := fun v hv =>
      firstCol_of_typed ht v (List.mem_filter.1 ((sortBy_perm _ _).mem_iff.1 hv)).1
    generalize sortBy _ _ = l at this
    cases l with
    | nil => exact Value.null_hasType _
    | cons x _ => exact this x List.mem_cons_self

/-! ## ARRAY_CONCAT_AGG and STRING_AGG -/

def Datum.elems : Datum → List Value
  | .arr xs => xs
  | _ => []

/-- 意味: ARRAY_CONCAT_AGG。NULL でない配列を、行の順につなぐ。配列が無ければ NULL。 -/
def concatValue (rows : List Row) : Except Err Value :=
  if (datums rows).isEmpty then .ok none
  else if InInt64 ((datums rows).flatMap Datum.elems).length then .ok (some (.arr ((datums rows).flatMap Datum.elems)))
  else .error (.size .length)

def concatEntry : AggEntry where
  text := "ARRAY_CONCAT_AGG"
  sig
    | [.array t] => some (.array t)
    | _ => none
  run _ rows := settled (concatValue rows) []
  sizes := [.length]

theorem concatEntry_ok : concatEntry.Ok := by
  refine AggEntry.Ok.settled (fun {ts u v rows} hs ht => ?_) (fun _ _ => nofun) (fun v rows k h => ?_) (fun v k h => ?_)
    (fun {ts u v rows rows'} _ _ _ _ => ⟨rfl, fun e he => ?_⟩)
  · split at hs <;> cases hs
    unfold concatValue; split
    · exact Value.null_hasType _
    · split
      · refine hasType_some.2 ⟨‹_›, allHaveType_iff.2 fun v hv => ?_⟩
        obtain ⟨d, hd, hv⟩ := List.mem_flatMap.1 hv
        have := datums_typed ht d hd
        cases d <;> simp only [Datum.HasType] at this
        exact allHaveType_iff.1 this.2 v hv
      · rfl
  · unfold concatValue at h; (repeat' split at h) <;> cases h; exact List.mem_singleton.2 rfl
  · cases h
  · unfold concatValue at he; (repeat' split at he) <;> cases he; exact ⟨_, rfl⟩

example : concatValue [[some (.arr [some (.int 1), none])], [none], [some (.arr [])], [some (.arr [some (.int 2)])]] =
    .ok (some (.arr [some (.int 1), none, some (.int 2)])) := by decide

/-- The rows of STRING_AGG are `[x]`, or `[x, separator]`: the separator is constant, and a comma if it is not written.

意味: STRING_AGG の区切り。書かれていなければ、コンマ。 -/
def sepOf : List Row → Value
  | [_, v] :: _ => v
  | _ => some (.str ",")

def strs (rows : List Row) : List String := (datums rows).filterMap fun | .str s => some s | _ => none
def byteLists (rows : List Row) : List (List UInt8) := (datums rows).filterMap fun | .bytes s => some s | _ => none

/-- Appends the items with `sep` between them. -/
def joined {α : Type} (app : α → α → α) (sep : α) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun a b => app (app a sep) b) x)

/-- 意味: STRING の STRING_AGG。NULL でない文字列を、行の順に、区切りを挟んでつなぐ。文字列が無ければ NULL。区切りが NULL ならエラー。 -/
def joinStr (rows : List Row) : Except Err Value :=
  match sepOf rows with
  | some (.str sep) => .ok ((joined (· ++ ·) sep (strs rows)).map .str)
  | _ => .error .argument

/-- 意味: BYTES の STRING_AGG。区切りが書かれていなければ、コンマの 1 バイト。 -/
def joinBytes (rows : List Row) : Except Err Value :=
  match sepOf rows with
  | some (.bytes sep) => .ok ((joined (· ++ ·) sep (byteLists rows)).map .bytes)
  | some (.str _) => .ok ((joined (· ++ ·) [44] (byteLists rows)).map .bytes)
  | _ => .error .argument

def joinEntry (bytes : Bool) : AggEntry where
  text := "STRING_AGG"
  sig ts := let t : SqlType := if bytes then .bytes else .string
    if ts = [t] ∨ ts = [t, t] then some t else none
  run _ rows := settled (if bytes then joinBytes rows else joinStr rows) []
  safe rows := ∀ r ∈ rows, r[1]? ≠ some none

private theorem joinStr_judged {rows : List Row} : Judged (joinStr rows) .string := by
  unfold joinStr; split
  · cases h : joined _ _ (strs rows) with
    | none => exact Value.null_hasType _
    | some s => exact hasType_some.2 trivial
  · rfl

private theorem joinBytes_judged {rows : List Row} : Judged (joinBytes rows) .bytes := by
  unfold joinBytes; split
  · cases h : joined _ _ (byteLists rows) with
    | none => exact Value.null_hasType _
    | some s => exact hasType_some.2 trivial
  · cases h : joined _ _ (byteLists rows) with
    | none => exact Value.null_hasType _
    | some s => exact hasType_some.2 trivial
  · rfl

private theorem sepOf_typed {rows : List Row} {t : SqlType} {ts : List SqlType} (hts : ts = [t] ∨ ts = [t, t]) (ht : ∀ r ∈ rows, r.Typed ts)
    (hs : ∀ r ∈ rows, r[1]? ≠ some none) : sepOf rows = some (.str ",") ∨ ∃ d, sepOf rows = some d ∧ d.HasType t := by
  unfold sepOf; split
  · rename_i a v rest
    have h1 := ht _ List.mem_cons_self
    rcases hts with rfl | rfl
    · exact absurd h1.2 id
    · obtain ⟨_, _, e, _, h3⟩ := typed_two h1
      cases e
      rcases h3.cases with rfl | ⟨d, rfl, hd⟩
      · exact absurd rfl (hs _ List.mem_cons_self)
      · exact .inr ⟨d, rfl, hd⟩
  · exact .inl rfl

theorem joinEntry_ok (bytes : Bool) : (joinEntry bytes).Ok := by
  refine AggEntry.Ok.settled (fun {ts u v rows} hs ht => ?_) (fun _ _ => nofun) (fun v rows k h => ?_) (fun v k h => ?_)
    (fun {ts u v rows rows'} hs ht hsafe hp => ⟨rfl, fun e he => ?_⟩)
  · cases bytes <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;> split at hs <;> cases hs
    · exact joinStr_judged
    · exact joinBytes_judged
  · cases bytes <;> simp only [Bool.false_eq_true, ↓reduceIte, joinStr, joinBytes] at h <;> split at h <;> cases h
  · cases bytes <;> cases h
  · have ht' : ∀ r ∈ rows', r.Typed ts := fun r hr => ht r (hp.mem_iff.1 hr)
    have hs' : ∀ r ∈ rows', r[1]? ≠ some none := fun r hr => hsafe r (hp.mem_iff.1 hr)
    cases bytes <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs he <;> split at hs <;> cases hs <;> rename_i hts <;>
      rcases sepOf_typed hts ht' hs' with h | ⟨d, h, hd⟩ <;> simp only [joinStr, joinBytes, h] at he <;> try cases he
    all_goals cases d <;> simp only [Datum.HasType] at hd <;> cases he

example : joinStr [[some (.str "apple")], [none], [some (.str "pear")]] = .ok (some (.str "apple,pear")) ∧
    joinStr [[some (.str "a"), some (.str " & ")], [some (.str "b"), some (.str " & ")]] = .ok (some (.str "a & b")) ∧
    joinStr [[none]] = .ok none := by decide

end Flowtract.GoogleSql.Core
