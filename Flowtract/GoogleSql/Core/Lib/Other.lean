import Flowtract.GoogleSql.Core.GroupKey
import Flowtract.GoogleSql.Core.Signed
import Flowtract.GoogleSql.Core.Lib.Number

/-!
# Flowtract.GoogleSql.Core.Lib.Other — comparison without NULL, addresses, the type of ERROR, and keys of groups

* `IS [NOT] DISTINCT FROM` (Operators, "IS DISTINCT FROM operator"): `=`, but a NULL equals a NULL and a NaN equals a NaN.
* The functions on IP addresses that need no text (Net functions).
* `raised`: the analyzer types a call of `ERROR` as INT64 and casts it to the type of its place, also to a type no INT64 can
  be cast to. Such a cast never has a value to work on.
* `PI` and `ARRAY_IS_DISTINCT` are in the documentation of GoogleSQL (Mathematical functions, Array functions), not in that of BigQuery.
* `groupKey`: no function of GoogleSQL. The reader writes it around the columns that GROUP BY, DISTINCT and PARTITION BY compare otherwise than
  value by value (`Core.GroupKey`).
* `signed`: no function of GoogleSQL either. The reader writes it around an argument of TO_JSON_STRING (`Tree.Signed`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: ほかの仲間に入らない関数。 -/
inductive OtherFn where
  /-- `a IS DISTINCT FROM b`, or with `same` `a IS NOT DISTINCT FROM b`. -/
  | distinct (same : Bool)
  | ipNetMask
  | ipTrunc
  | ipv4FromInt
  | ipv4ToInt
  /-- The cast of a call of ERROR to the type at a position of `listedTypes`. -/
  | raised (type : Nat)
  /-- `PI()`: the FLOAT64 nearest to the number π. -/
  | pi
  /-- `ARRAY_IS_DISTINCT`: no two elements are the same for `SELECT DISTINCT`. -/
  | allDistinct
  /-- The text that the values of one group share. -/
  | groupKey
  /-- The first argument; without the signs of its zeros if the second is `0`. -/
  | signed
  deriving DecidableEq, Repr

/-- 意味: 2 つの値が、`GROUP BY` で同じ組に入ること。`=` と違い、NULL と NULL、NaN と NaN も同じとみなす。 -/
def alike : Value → Value → Option Bool
  | none, none => some true
  | some (.float a), some (.float b) => some ((a.isNaN && b.isNaN) || a.beq b)
  | some a, some b => eqD a b
  | _, _ => some false

/-- 意味: 並びのどの 2 つの値も、`GROUP BY` で同じ組に入らないこと。 -/
def noneAlike : List Value → Bool
  | [] => true
  | v :: vs => !(vs.any fun w => alike v w == some true) && noneAlike vs

/-- The first `bits` bits of a byte are kept, the others are 0. -/
def maskByte (bits : Nat) (b : UInt8) : UInt8 := UInt8.ofNat (b.toNat / 2 ^ (8 - bits) * 2 ^ (8 - bits))

/-- 意味: バイト列の、先頭から `bits` ビットを残し、ほかを 0 にしたもの。 -/
def keepBits : Nat → List UInt8 → List UInt8
  | _, [] => []
  | bits, b :: bs => maskByte bits b :: keepBits (bits - 8) bs

theorem keepBits_length : ∀ {bits : Nat} {bs : List UInt8}, (keepBits bits bs).length = bs.length
  | _, [] => rfl
  | bits, _ :: bs => congrArg (· + 1) (keepBits_length (bits := bits - 8) (bs := bs))

/-- The four bytes of a number below 2³², the highest first. -/
def fourBytes (n : Nat) : List UInt8 := [UInt8.ofNat (n / 2 ^ 24), UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 8), UInt8.ofNat n]

namespace OtherFn

def raisedType (i : Nat) : SqlType := listedTypes[i]?.getD .int64

def sig : OtherFn → List SqlType → Option SqlType
  | .distinct _, [a, b] => if a = b ∧ a.comparable = true then some .bool else none
  | .ipNetMask, [.int64, .int64] => some .bytes
  | .ipTrunc, [.bytes, .int64] => some .bytes
  | .ipv4FromInt, [.int64] => some .bytes
  | .ipv4ToInt, [.bytes] => some .int64
  | .raised i, [.int64] => some (raisedType i)
  | .pi, [] => some .float64
  | .allDistinct, [.array t] => if t.comparable = true then some .bool else none
  | .groupKey, [t] => if t.canGroup = true then some .string else none
  | .signed, [t, .float64] => if t.holdsFloat = true then some t else none
  | _, _ => none

/-- 意味: 関数の値。住所の長さが 4 バイトでも 16 バイトでもないとき、残すビットの数が 0 から全体の長さまでに無いときは、エラー。 -/
def app : OtherFn → List Value → Except Err Value
  | .distinct same, [a, b] => match alike a b with
    | some r => .ok (some (.bool (r == same)))
    | none => .error .typeMismatch
  | .ipNetMask, vs => strict2 (fun
    | .int n, .int p => if (n = 4 ∨ n = 16) ∧ 0 ≤ p ∧ p ≤ 8 * n then .ok (some (.bytes (keepBits p.toNat (List.replicate n.toNat 255))))
      else .error .argument
    | _, _ => .error .typeMismatch) vs
  | .ipTrunc, vs => strict2 (fun
    | .bytes bs, .int p => if (bs.length = 4 ∨ bs.length = 16) ∧ 0 ≤ p ∧ p ≤ 8 * bs.length then .ok (some (.bytes (keepBits p.toNat bs)))
      else .error .argument
    | _, _ => .error .typeMismatch) vs
  | .ipv4FromInt, vs => strict1 (fun
    | .int n => if -0x80000000 ≤ n ∧ n ≤ 0xFFFFFFFF then .ok (some (.bytes (fourBytes (n % 0x100000000).toNat))) else .error .argument
    | _ => .error .typeMismatch) vs
  | .ipv4ToInt, vs => strict1 (fun
    | .bytes [a, b, c, d] => .ok (some (.int (bytesNat [a, b, c, d])))
    | .bytes _ => .error .argument
    | _ => .error .typeMismatch) vs
  | .raised _, vs => strict1 (fun _ => .error .argument) vs
  | .pi, _ => .ok (some (.float (.ofBits 0x400921FB54442D18)))
  | .allDistinct, vs => strict1 (fun
    | .arr xs => .ok (some (.bool (noneAlike xs)))
    | _ => .error .typeMismatch) vs
  | .groupKey, [v] => .ok v.groupText
  | .signed, [v, z] => .ok (if z = some (.float (.ofInt 0)) then v.unsigned else v)
  | .distinct _, _ | .groupKey, _ | .signed, _ => .error .typeMismatch

def text : OtherFn → String
  | .distinct same => if same then "IS NOT DISTINCT FROM" else "IS DISTINCT FROM"
  | .ipNetMask => "NET.IP_NET_MASK"
  | .ipTrunc => "NET.IP_TRUNC"
  | .ipv4FromInt => "NET.IPV4_FROM_INT64"
  | .ipv4ToInt => "NET.IPV4_TO_INT64"
  | .raised i => "a cast of ERROR to " ++ (raisedType i).text
  | .pi => "PI"
  | .allDistinct => "ARRAY_IS_DISTINCT"
  | .groupKey => "the key of the group of a value"
  | .signed => "a value with or without the signs of its zeros"

def total : OtherFn → Bool
  | .distinct _ | .pi | .allDistinct | .groupKey | .signed => true
  | _ => false

def forms : OtherFn → List (List SqlType)
  | .distinct _ => (listedTypes.filter (·.comparable)).map fun t => [t, t]
  | .ipNetMask => [[.int64, .int64]]
  | .ipTrunc => [[.bytes, .int64]]
  | .ipv4FromInt | .raised _ => [[.int64]]
  | .ipv4ToInt => [[.bytes]]
  | .pi => [[]]
  | .allDistinct => (listedTypes.filter fun | .array t => t.comparable | _ => false).map ([·])
  | .groupKey => (listedTypes.filter (·.canGroup)).map fun t => [t]
  | .signed => (listedTypes.filter (·.holdsFloat)).map fun t => [t, .float64]

theorem alike_some {t : SqlType} {a b : Value} (ht : t.comparable = true) (ha : a.HasType t) (hb : b.HasType t) : ∃ r, alike a b = some r := by
  rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · cases x <;> exact ⟨_, rfl⟩
  · cases t <;> cases ht <;> cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;> exact ⟨_, rfl⟩

theorem bytesNat_four (a b c d : UInt8) : bytesNat [a, b, c, d] < 2 ^ 32 := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  simp only [bytesNat, List.foldl]; omega

theorem judged {f : OtherFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Judged (f.app vs) u := by
  unfold sig at hs
  split at hs
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨⟨rfl, hc⟩, rfl⟩ := hs
    obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
    obtain ⟨r, h⟩ := alike_some hc ha hb
    simp only [app, h]; exact hasType_some.2 trivial
  · cases hs
    obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩ <;> try exact Value.null_hasType _
    cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy
    simp only [app, strict2]; split
    · exact hasType_some.2 trivial
    · rfl
  · cases hs
    obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩ <;> try exact Value.null_hasType _
    cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy
    simp only [app, strict2]; split
    · exact hasType_some.2 trivial
    · rfl
  · cases hs
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact Value.null_hasType _
    cases x <;> simp only [Datum.HasType] at hx
    simp only [app, strict1]; split
    · exact hasType_some.2 trivial
    · rfl
  · cases hs
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact Value.null_hasType _
    cases x <;> simp only [Datum.HasType] at hx
    simp only [app, strict1]; split
    · cases ‹Datum.bytes _ = _›
      rename_i a b c d
      have := bytesNat_four a b c d
      refine hasType_some.2 ?_
      simp only [Datum.HasType, InInt64, int64Min, int64Max]; omega
    · rfl
    · rename_i h; exact absurd rfl (h _)
  · cases hs
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact Value.null_hasType _
    · rfl
  · cases hs
    exact hasType_some.2 trivial
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact Value.null_hasType _
    cases x <;> simp only [Datum.HasType] at hx
    exact hasType_some.2 trivial
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨_, rfl⟩ := hs
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    exact groupText_typed a
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    obtain ⟨a, b, rfl, ha, -⟩ := typed_two ht
    simp only [app]
    split
    · rcases ha.cases with rfl | ⟨x, rfl, hx⟩
      · exact Value.null_hasType _
      · exact hasType_some.2 (Datum.unsigned_typed x _ hx)
    · exact ha
  · cases hs

theorem size {f : OtherFn} {vs : List Value} {k : SizeKind} : f.app vs ≠ .error (.size k) := by
  intro h
  unfold app at h
  split at h <;> (try simp only [strict1, strict2] at h) <;> (repeat' split at h) <;> cases h

theorem sig_distinct {same : Bool} {ts : List SqlType} {u : SqlType} (h : sig (.distinct same) ts = some u) :
    ∃ a, ts = [a, a] ∧ a.comparable = true ∧ u = .bool := by
  match ts, h with
  | [a, b], h =>
    simp only [sig, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, hc⟩, rfl⟩ := h; exact ⟨a, rfl, hc, rfl⟩
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp [sig] at h

theorem value {f : OtherFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts)
    (hf : f.total = true) : ∃ v, f.app vs = .ok v := by
  cases f <;> cases hf
  · obtain ⟨t, rfl, hc, rfl⟩ := sig_distinct hs
    obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
    obtain ⟨r, h⟩ := alike_some hc ha hb
    exact ⟨some (.bool (r == _)), by simp only [app, h]; rfl⟩
  · exact ⟨_, rfl⟩
  · match ts, hs with
    | [.array t], _ =>
      obtain ⟨a, rfl, ha⟩ := typed_one ht
      rcases ha.cases with rfl | ⟨x, rfl, hx⟩
      · exact ⟨_, rfl⟩
      · cases x <;> simp only [Datum.HasType] at hx
        exact ⟨_, rfl⟩
  · match ts, hs with
    | [_], _ => obtain ⟨a, rfl, _⟩ := typed_one ht; exact ⟨_, rfl⟩
    | [], hs | _ :: _ :: _, hs => simp [sig] at hs
  · match ts, hs with
    | [_, .float64], _ => obtain ⟨a, b, rfl, _, _⟩ := typed_two ht; exact ⟨_, rfl⟩

def code : OtherFn → List Nat
  | .distinct same => [0, if same then 1 else 0]
  | .ipNetMask => [1]
  | .ipTrunc => [2]
  | .ipv4FromInt => [3]
  | .ipv4ToInt => [4]
  | .raised i => [5, i]
  | .pi => [6]
  | .allDistinct => [7]
  | .groupKey => [8]
  | .signed => [9]

end OtherFn

instance : Family OtherFn where
  sig := OtherFn.sig
  forms := OtherFn.forms
  app := OtherFn.app
  total := OtherFn.total
  text := OtherFn.text
  code := OtherFn.code
  ctor
    | .distinct same => .mk "distinct" [.mk (if same then "true" else "false") []]
    | .ipNetMask => .mk "ipNetMask" []
    | .ipTrunc => .mk "ipTrunc" []
    | .ipv4FromInt => .mk "ipv4FromInt" []
    | .ipv4ToInt => .mk "ipv4ToInt" []
    | .raised i => .mk "raised" [.nat i]
    | .pi => .mk "pi" []
    | .allDistinct => .mk "allDistinct" []
    | .groupKey => .mk "groupKey" []
    | .signed => .mk "signed" []
  forms_all hs h := by
    unfold OtherFn.sig at hs
    split at hs <;> try cases hs
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs
      obtain ⟨⟨rfl, hc⟩, _⟩ := hs
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h _ (.head _), hc⟩, rfl⟩
    all_goals first
      | (simp [OtherFn.forms]; done)
      | exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h _ (.head _), (Option.ite_none_right_eq_some.1 hs).1⟩, rfl⟩
  code_inj {f g} h := by
    cases f <;> cases g <;> first
      | rfl
      | (rename_i a b; cases a <;> cases b <;> first | rfl | (revert h; decide))
      | (simp only [OtherFn.code, List.cons.injEq, and_true, true_and] at h; rw [h])
      | (revert h; simp [OtherFn.code])
  typed hs ht h := by have := OtherFn.judged hs ht; rw [h] at this; exact this
  totals := OtherFn.value
  proper hs ht h := by have := OtherFn.judged hs ht; rw [h] at this; exact this
  size h := absurd h OtherFn.size
  statics hs ht hf h := by obtain ⟨v, h1⟩ := OtherFn.value hs ht hf; rw [h1] at h; cases h

/-- 題名: IS DISTINCT FROM は、NULL にならない -/
theorem distinct_not_null {same : Bool} {vs : List Value} : OtherFn.app (.distinct same) vs ≠ .ok none := by
  intro h
  unfold OtherFn.app at h
  split at h <;> try cases h
  · split at h <;> cases h
  all_goals rename_i e; cases e

section
private def isB (r : Except Err Value) (bs : List UInt8) : Bool := match r with
  | .ok (some (.bytes b)) => decide (b = bs)
  | _ => false
private def isT (r : Except Err Value) : Bool := match r with
  | .ok (some (.bool b)) => b
  | _ => false
open OtherFn

example : isT (app (.distinct false) [some (.int 1), some (.int 2)]) ∧ isT (app (.distinct false) [some (.int 1), none]) ∧
    isT (app (.distinct true) [none, none]) ∧ isT (app (.distinct true) [some (.float .nan), some (.float .nan)]) ∧
    !isT (app (.distinct true) [some (.int 1), none]) := by decide +kernel
example : isT (app .allDistinct [some (.arr [some (.int 1), some (.int 2), some (.int 3)])]) ∧
    !isT (app .allDistinct [some (.arr [some (.int 1), some (.int 1), some (.int 1)])]) ∧
    isT (app .allDistinct [some (.arr [some (.int 1), some (.int 2), none])]) ∧
    !isT (app .allDistinct [some (.arr [some (.int 1), none, none])]) ∧ isT (app .allDistinct [some (.arr [])]) := by decide +kernel
example : isB (app ipNetMask [some (.int 4), some (.int 20)]) [255, 255, 240, 0] ∧ isB (app ipNetMask [some (.int 4), some (.int 0)]) [0, 0, 0, 0] ∧
    isB (app ipTrunc [some (.bytes [0xAA, 0xBB, 0xCC, 0xDD]), some (.int 11)]) [0xAA, 0xA0, 0, 0] ∧
    isB (app ipv4FromInt [some (.int (-1))]) [255, 255, 255, 255] ∧ isB (app ipv4FromInt [some (.int 0xFFFFF)]) [0, 0x0F, 0xFF, 0xFF] := by
  decide +kernel
end

end Flowtract.GoogleSql.Core
