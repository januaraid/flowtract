import Flowtract.GoogleSql.Core.Builtin.Spec

/-!
# Flowtract.GoogleSql.Core.Builtin.Arr — GENERATE_ARRAY and the distances of vectors

Sources: the pages "Array functions" (`GENERATE_ARRAY`) and "Mathematical functions" (`COSINE_DISTANCE`, `EUCLIDEAN_DISTANCE`) of the
documentation. `GENERATE_ARRAY` is known for INT64, NUMERIC and BIGNUMERIC; of FLOAT64 the elements are open, because the
documentation does not say how the sums are rounded. Of a distance only the errors and the sign are known.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 分かっている値がいくつかの引数に限られる、配列の関数。 -/
inductive ArrFact where
  | generateArray | cosineDistance | euclideanDistance
  deriving DecidableEq, Repr

namespace ArrFact

/-- 意味: `GENERATE_ARRAY` が作る配列の、要素の数の上限（BigQuery の制限）。 -/
def maxGenerated : Nat := 1048576

/-- The numbers from `s` to `e` by `d`; an error if `d` is 0 or there are too many.

意味: `s` から `d` ずつ進み、`e` を越えない数の並び。`d` が 0 か、並びが長すぎればエラー（「なし」）。 -/
def steps (s e d : Int) : Option (List Int) :=
  if d = 0 then none
  else if s ≠ e ∧ (decide (s < e) != decide (0 < d)) then some []
  else if maxGenerated ≤ (e - s).natAbs / d.natAbs then none
  else some ((List.range ((e - s).natAbs / d.natAbs + 1)).map fun (i : Nat) => s + (i : Int) * d)

def generated (mk : Int → Datum) (s e d : Int) : Option (Option Datum) :=
  some ((steps s e d).map fun l => .arr (l.map fun x => some (mk x)))

/-- FLOAT64: only what does not depend on rounding. -/
def generatedFloat (s e d : Float.Model) : Option (Option Datum) :=
  let zero := Float.Model.ofInt 0
  if s.isNaN || e.isNaN || d.isNaN || d.beq zero then some none
  else if !(s.isFinite && e.isFinite && d.isFinite) then none
  else if s.beq e then some (some (.arr [some (.float s)]))
  else if s.lt e != zero.lt d then some (some (.arr []))
  else none

/-- The magnitudes of a vector: the numbers of an array, or the second parts of the pairs of a sparse one. NULL stays NULL. -/
def magnitude : Value → Value
  | some (.struct [_, m]) => m
  | v => v

/-- 意味: ベクトルの大きさに NULL があること。 -/
def hasNull (xs : List Value) : Bool := xs.any fun v => (magnitude v).isNone

/-- 意味: どの次元の大きさも 0 であること。次元が無い場合を含む。 -/
def isZeroVector (xs : List Value) : Bool := xs.all fun v => match magnitude v with
  | some (.float x) => x.beq (.ofInt 0)
  | _ => false

def isPair : Value → Bool
  | some (.struct _) => true
  | _ => false

/-- The documented errors that both distances have: a NULL magnitude, and different lengths of two vectors that are not sparse. -/
def badVectors (xs ys : List Value) : Bool :=
  hasNull xs || hasNull ys || (!(xs ++ ys).any isPair && xs.length != ys.length && !(xs.isEmpty || ys.isEmpty))

def val : ArrFact → List Datum → Option (Option Datum)
  | .generateArray, [.int s, .int e] => generated .int s e 1
  | .generateArray, [.int s, .int e, .int d] => generated .int s e d
  | .generateArray, [.numeric s, .numeric e] => generated .numeric s e numericOne
  | .generateArray, [.numeric s, .numeric e, .numeric d] => generated .numeric s e d
  | .generateArray, [.bignumeric s, .bignumeric e] => generated .bignumeric s e bignumericOne
  | .generateArray, [.bignumeric s, .bignumeric e, .bignumeric d] => generated .bignumeric s e d
  | .generateArray, [.float s, .float e] => generatedFloat s e (.ofInt 1)
  | .generateArray, [.float s, .float e, .float d] => generatedFloat s e d
  | .cosineDistance, [.arr xs, .arr ys] => if badVectors xs ys || isZeroVector xs || isZeroVector ys then some none else none
  | .euclideanDistance, [.arr xs, .arr ys] => if badVectors xs ys then some none else none
  | _, _ => none

/-- 意味: 結果が分かっていない引数で、値について言えること。`GENERATE_ARRAY` の配列は NULL の要素を持たず、長すぎない。ユークリッド距離は負にならない（NaN はありうる）。 -/
def holds : ArrFact → List Datum → Datum → Bool
  | .generateArray, _, .arr xs => xs.all (·.isSome) && decide (xs.length ≤ maxGenerated)
  | .euclideanDistance, _, .float x => x.isNaN || (Float.Model.ofInt 0).le x
  | _, _, _ => true

def generatedTypes : List SqlType := [.int64, .numeric, .bignumeric, .float64]

/-- 意味: ベクトルの型。FLOAT64 の配列か、次元（INT64 か STRING）と大きさ（FLOAT64）の組の配列。 -/
def isVector : SqlType → Bool
  | .array .float64 => true
  | .array (.struct [(_, .int64), (_, .float64)]) | .array (.struct [(_, .string), (_, .float64)]) => true
  | _ => false

def sig : ArrFact → List SqlType → Option SqlType
  | .generateArray, t :: ts => if t ∈ generatedTypes ∧ (ts = [t] ∨ ts = [t, t]) then some (.array t) else none
  | .cosineDistance, [a, b] | .euclideanDistance, [a, b] => if a = b ∧ isVector a = true then some .float64 else none
  | _, _ => none

def forms : ArrFact → List (List SqlType)
  | .generateArray => generatedTypes.map (fun t => [t, t]) ++ generatedTypes.map (fun t => [t, t, t])
  | _ => [[.array .float64, .array .float64]]

def ret : ArrFact → List Datum → SqlType
  | .generateArray, d :: _ => .array d.scalarType
  | _, _ => .float64

def spec (f : ArrFact) : Spec where
  text := match f with
    | .generateArray => "GENERATE_ARRAY" | .cosineDistance => "COSINE_DISTANCE" | .euclideanDistance => "EUCLIDEAN_DISTANCE"
  sig := f.sig
  forms := f.forms
  ret := f.ret
  val := f.val
  holds := f.holds

/-! ## Proofs -/

/-- 題名: `GENERATE_ARRAY` の要素は、どれも始まりと終わりの間にあり、その数は上限を超えない -/
theorem steps_between {s e d : Int} {l : List Int} (h : steps s e d = some l) :
    l.length ≤ maxGenerated ∧ ∀ x ∈ l, min s e ≤ x ∧ x ≤ max s e := by
  unfold steps at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨Nat.zero_le _, nofun⟩
    · split at h <;> cases h
      rename_i hd hw hm
      refine ⟨by simp only [List.length_map, List.length_range]; omega, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi := List.mem_range.1 hi
      have h1 : i * d.natAbs ≤ (e - s).natAbs :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hi)) (Nat.div_mul_le_self ..)
      have h2 : ((i : Int) * d).natAbs = i * d.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      rcases Int.lt_or_lt_of_ne hd with hd' | hd'
      · have h3 := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ i by omega) (Int.le_of_lt hd')
        have : ¬ s < e := fun h => hw ⟨by omega, by simp [h, show ¬ 0 < d by omega]⟩
        omega
      · have h3 := Int.mul_nonneg (show (0 : Int) ≤ i by omega) (Int.le_of_lt hd')
        have : ¬ e < s := fun h => hw ⟨by omega, by simp [hd', show ¬ s < e by omega]⟩
        omega

theorem generated_typed {mk : Int → Datum} {s e d : Int} {t : SqlType} {x : Datum} (h : generated mk s e d = some (some x))
    (ht : ∀ y, min s e ≤ y → y ≤ max s e → (mk y).HasType t) : x.HasType (.array t) := by
  unfold generated at h
  cases hs : steps s e d with
  | none => rw [hs] at h; cases h
  | some l =>
    rw [hs] at h; cases h
    have := steps_between hs
    refine ⟨?_, allHaveType_iff.2 fun v hv => ?_⟩
    · have := this.1
      simp only [List.length_map, InInt64, int64Min, int64Max, maxGenerated] at *; omega
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      exact hasType_some.2 (ht y (this.2 y hy).1 (this.2 y hy).2)

theorem generatedFloat_typed {s e d : Float.Model} {x : Datum} (h : generatedFloat s e d = some (some x)) : x.HasType (.array .float64) := by
  unfold generatedFloat at h
  simp only at h
  (repeat' split at h) <;> cases h
  · exact ⟨(by decide : InInt64 1), trivial, trivial⟩
  · exact ⟨by decide, trivial⟩

theorem generated_shape {ts : List SqlType} {u : SqlType} {ds : List Datum} (hs : sig .generateArray ts = some u) (ht : Row.Typed (ds.map some) ts) :
    ∃ t, t ∈ generatedTypes ∧ u = .array t ∧ ((∃ a b, ds = [a, b] ∧ a.HasType t ∧ b.HasType t) ∨
      ∃ a b c, ds = [a, b, c] ∧ a.HasType t ∧ b.HasType t ∧ c.HasType t) := by
  unfold sig at hs
  split at hs <;> first | contradiction | skip
  split at hs <;> cases hs
  rename_i h
  obtain ⟨h, rfl | rfl⟩ := h
  · obtain ⟨a, b, rfl, ha, hb⟩ := typed_some_two ht
    exact ⟨_, h, rfl, .inl ⟨a, b, rfl, ha, hb⟩⟩
  · obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := typed_some_three ht
    exact ⟨_, h, rfl, .inr ⟨a, b, c, rfl, ha, hb, hc⟩⟩

theorem distance_sig {f : ArrFact} (hf : f ≠ .generateArray) {ts : List SqlType} {u : SqlType} (h : f.sig ts = some u) :
    u = .float64 ∧ ∃ a, ts = [a, a] ∧ isVector a = true := by
  unfold sig at h
  split at h <;> first | contradiction | (cases h; done) | skip
  all_goals
    split at h <;> cases h
    rename_i h; obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, _, rfl, h⟩

theorem spec_ok (f : ArrFact) : f.spec.Ok where
  forms {ts u short} hs hl := by
    by_cases hf : f = .generateArray
    · subst hf
      simp only [spec, sig] at hs
      split at hs <;> first | contradiction | skip
      split at hs <;> cases hs
      rename_i h
      obtain ⟨h, rfl | rfl⟩ := h
      · exact List.mem_append.2 (.inl (List.mem_map.2 ⟨_, h, rfl⟩))
      · exact List.mem_append.2 (.inr (List.mem_map.2 ⟨_, h, rfl⟩))
    · obtain ⟨-, a, rfl, h⟩ := distance_sig hf hs
      have hm := hl a (.head _)
      unfold isVector at h
      split at h
      · cases f <;> first | contradiction | simp [spec, forms]
      · simp [listedTypes, plainTypes] at hm
      · simp [listedTypes, plainTypes] at hm
      · cases h
  ret {ts u ds} hs ht := by
    by_cases hf : f = .generateArray
    · subst hf
      obtain ⟨t, hm, rfl, h⟩ := generated_shape hs ht
      have key : ∀ a : Datum, a.HasType t → a.scalarType = t := fun a ha => by
        simp only [generatedTypes, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> exact ha.scalarType rfl nofun
      rcases h with ⟨a, b, rfl, ha, -⟩ | ⟨a, b, c, rfl, ha, -⟩ <;> simp only [spec, ret, key a ha]
    · obtain ⟨rfl, -⟩ := distance_sig hf hs
      cases f <;> first | contradiction | rfl
  typed {ts u ds d} hs ht h := by
    by_cases hf : f = .generateArray
    · subst hf
      obtain ⟨t, hm, rfl, h'⟩ := generated_shape hs ht
      simp only [generatedTypes, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases h' with ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, c, rfl, ha, hb, hc⟩ <;> rcases hm with rfl | rfl | rfl | rfl <;>
        cases a <;> simp only [Datum.HasType] at ha <;> cases b <;> simp only [Datum.HasType] at hb <;>
        (try (cases c <;> simp only [Datum.HasType] at hc)) <;> simp only [spec, val] at h <;>
        first
          | exact generatedFloat_typed h
          | (refine generated_typed h fun y h1 h2 => ?_
             simp only [Datum.HasType, InInt64] at *; omega)
    · exfalso
      obtain ⟨-, a, rfl, -⟩ := distance_sig hf hs
      cases f <;> first | contradiction | skip
      all_goals
        simp only [spec, val] at h
        split at h <;> first | contradiction | skip
        all_goals first | (cases h; done) | (split at h <;> cases h)
  totals _ _ h := by cases h
  sample {ts u ds} hs ht := by
    by_cases hf : f = .generateArray
    · subst hf
      obtain ⟨t, hm, rfl, h⟩ := generated_shape hs ht
      rcases h with ⟨a, b, rfl, ha, -⟩ | ⟨a, b, c, rfl, ha, -⟩ <;> exact ⟨⟨by decide, trivial⟩, rfl⟩
    · obtain ⟨rfl, -⟩ := distance_sig hf hs
      cases f <;> first | contradiction | exact ⟨trivial, by simp only [spec, ret, SqlType.someValue, holds]; try decide⟩

end ArrFact

instance : Partly ArrFact where
  entry f := f.spec.entry
  -- an array of FLOAT64 is made by additions that round; the distances are sums and a root
  rests
    | .generateArray => .when (Datum.anyHolds (·.isFloat)) [.engine]
    | .cosineDistance | .euclideanDistance => .always [.engine]
  code f := [f.ctorIdx]
  ctor
    | .generateArray => .mk "generateArray" []
    | .cosineDistance => .mk "cosineDistance" []
    | .euclideanDistance => .mk "euclideanDistance" []
  all := [.generateArray, .cosineDistance, .euclideanDistance]
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  ok f := f.spec_ok.entry

/-! ## Values the documentation gives -/

section Examples
open ArrFact

private def ints (l : List Int) : Option (Option Datum) := some (some (.arr (l.map fun i => some (.int i))))

example : val .generateArray [.int 1, .int 5] = ints [1, 2, 3, 4, 5] ∧ val .generateArray [.int 0, .int 10, .int 3] = ints [0, 3, 6, 9] ∧
    val .generateArray [.int 10, .int 0, .int (-3)] = ints [10, 7, 4, 1] ∧ val .generateArray [.int 4, .int 4, .int 10] = ints [4] ∧
    val .generateArray [.int 10, .int 0, .int 3] = ints [] ∧ val .generateArray [.int 1, .int 5, .int 0] = some none ∧
    val .generateArray [.int 1, .int 1048577] = some none := by decide
example : val .cosineDistance [.arr [], .arr []] = some none ∧
    val .euclideanDistance [.arr [some (.float (.ofInt 1))], .arr [some (.float (.ofInt 1)), some (.float (.ofInt 2))]] = some none ∧
    val .euclideanDistance [.arr [none], .arr [some (.float (.ofInt 1))]] = some none ∧
    val .euclideanDistance [.arr [some (.float (.ofInt 1))], .arr [some (.float (.ofInt 2))]] = none := by decide

end Examples

end Flowtract.GoogleSql.Core
