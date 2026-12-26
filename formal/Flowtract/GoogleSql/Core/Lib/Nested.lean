import Flowtract.GoogleSql.Core.Lib.Cast

/-!
# Flowtract.GoogleSql.Core.Lib.Nested — casts inside STRUCT and ARRAY, and the limits of a type with parameters

* A STRUCT is cast field by field, in the order of the fields; the names are those of the target (page "Conversion functions",
  CAST AS STRUCT). A NULL stays NULL, in a field as well.
* An ARRAY is cast element by element. The documentation allows a cast between equal types only; the analyzer writes one also where the
  names of the fields of the elements differ.
* `STRING(L)`, `BYTES(L)`, `NUMERIC(P, S)`, `BIGNUMERIC(P, S)` (page "Data types"): a longer text is an error, a number is rounded to `S`
  digits after the point, halves away from zero, and is an error if it then has more than `P` digits.
* The limits written inside a column of type ARRAY or STRUCT (page "Data definition language", CREATE TABLE: a length or a precision of an
  element or a field, NOT NULL, `rounding_mode` of a field) are applied to the value that is written, element by element and field by field.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 型の引数による制限。`chars` は `STRING(L)`、`octets` は `BYTES(L)`、`digits` は `NUMERIC(P, S)`（`big` なら `BIGNUMERIC(P, S)`）。
制限の数は、関数の 2 番目からの引数に置く。 -/
inductive TypeLimit where
  | chars
  | octets
  | digits (big : Bool)
  deriving DecidableEq, Repr

namespace TypeLimit

def type : TypeLimit → SqlType
  | .chars => .string
  | .octets => .bytes
  | .digits big => if big then .bignumeric else .numeric

def forms : TypeLimit → List (List SqlType)
  | .digits big => [[(digits big).type, .int64], [(digits big).type, .int64, .int64]]
  | l => [[l.type, .int64]]

/-- 意味: 小数点以下 `units` 桁まで持つ数 `x` を、小数点以下 `scale` 桁に丸めたもの（ちょうど中間なら、0 から遠いほう）。丸めた後の桁が、全体で
`precision` 桁を超えれば「なし」。 -/
def fit (units precision scale : Nat) (x : Int) : Option Int :=
  let y := roundHalfAway x (10 ^ (units - scale)) * (10 ^ (units - scale) : Nat)
  if y.natAbs < 10 ^ (precision - scale + units) then some y else none

/-- 意味: NULL でない値に、制限を当てはめた結果。収まらなければエラー。`n` は長さか桁数、`scale` は小数点以下の桁数。 -/
def run : TypeLimit → Nat → Nat → Datum → Except Err Value
  | .chars, n, _, .str s => if s.toList.length ≤ n then .ok (some (.str s)) else .error .overflow
  | .octets, n, _, .bytes bs => if bs.length ≤ n then .ok (some (.bytes bs)) else .error .overflow
  | .digits false, n, scale, .numeric x => CastFn.orErr .overflow ((fit 9 n scale x).bind numericDatum?)
  | .digits true, n, scale, .bignumeric x => CastFn.orErr .overflow ((fit 38 n scale x).bind bignumericDatum?)
  | _, _, _, _ => .error .typeMismatch

/-- 意味: 値と、制限の数からの結果。どれかが NULL なら NULL。小数点以下の桁数が無ければ 0。 -/
def app (l : TypeLimit) : List Value → Except Err Value
  | [some d, some (.int n)] => l.run n.toNat 0 d
  | [some d, some (.int n), some (.int k)] => l.run n.toNat k.toNat d
  | _ => .ok none

/-- 意味: `fit` と同じで、ちょうど中間の値を、偶数の側へ丸めたもの。 -/
def fitEven (units precision scale : Nat) (x : Int) : Option Int :=
  let y := NumberFact.halfEven x ((10 ^ (units - scale) : Nat) : Int)
  if y.natAbs < 10 ^ (precision - scale + units) then some y else none

/-- 意味: `run` と同じ。`even` なら、桁数の制限で、ちょうど中間の値を偶数の側へ丸める（ROUND_HALF_EVEN）。 -/
def store (l : TypeLimit) (even : Bool) (n scale : Nat) (d : Datum) : Except Err Value :=
  match even, l, d with
  | true, .digits false, .numeric x => CastFn.orErr .overflow ((fitEven 9 n scale x).bind numericDatum?)
  | true, .digits true, .bignumeric x => CastFn.orErr .overflow ((fitEven 38 n scale x).bind bignumericDatum?)
  | _, l, d => l.run n scale d

end TypeLimit

/-- 意味: 型の変換を、配列の要素と STRUCT の欄ごとの変換から組み立てたもの。`keep` は値を変えない。`empty` と `field` は、STRUCT の欄の変換を、
先頭から順に並べたもので、`name` は変換後の欄の名前。

テーブルの列の、配列や STRUCT の中に書かれた制限も、同じ形で表す。`limited` は長さか桁数の制限で、`n` は長さか全体の桁数、`scale` は小数点以下の桁数、
`even` は、ちょうど中間の値を偶数の側へ丸めること。`needed` は `field` と同じで、NULL の欄をエラーにする（NOT NULL）。`full` は `elems` と同じで、NULL の要素をエラーにする。 -/
inductive Conv where
  | keep
  | toFloat
  | by (f : CastFn)
  | elems (c : Conv)
  | struct (fields : Conv)
  | empty
  | field (name : String) (c rest : Conv)
  | limited (l : TypeLimit) (even : Bool) (n scale : Nat)
  | needed (name : String) (c rest : Conv)
  | full (c : Conv)
  deriving DecidableEq, Repr

namespace Conv

mutual
/-- 意味: 型 `t` の値を変換した結果の型。受け付けない型では「なし」。 -/
def to : Conv → SqlType → Option SqlType
  | .keep, t => some t
  | .toFloat, .int64 => some .float64
  | .by f, t => if t = f.source then some f.target else none
  | .elems c, .array t => (c.to t).map .array
  | .struct c, .struct fs => (c.fieldsTo fs).map .struct
  | .limited l _ _ _, t => if t = l.type then some t else none
  | .full c, .array t => (c.to t).map .array
  | _, _ => none
def fieldsTo : Conv → List (String × SqlType) → Option (List (String × SqlType))
  | .empty, [] => some []
  | .field n c rest, (_, t) :: fs | .needed n c rest, (_, t) :: fs => (c.to t).bind fun u => (rest.fieldsTo fs).map ((n, u) :: ·)
  | _, _ => none
end

/-- 意味: 配列の要素を、それぞれ `f` で変換したもの。NULL の要素は NULL のまま。 -/
def cells (f : Datum → Except Err Value) : List Value → Except Err (List Value)
  | [] => .ok []
  | none :: xs => (cells f xs).map (none :: ·)
  | some d :: xs => (f d).bind fun v => (cells f xs).map (v :: ·)

mutual
/-- 意味: NULL でない値の変換。 -/
def run : Conv → Datum → Except Err Value
  | .keep, d => .ok (some d)
  | .toFloat, .int i => .ok (some (.float (.ofInt i)))
  | .by f, d => f.conv d
  | .elems c, .arr xs => (cells c.run xs).map fun ys => some (.arr ys)
  | .struct c, .struct xs => (c.runFields xs).map fun ys => some (.struct ys)
  | .limited l even n scale, d => l.store even n scale d
  | .full c, .arr xs => if xs.any (·.isNone) then .error .nullElement else (cells c.run xs).map fun ys => some (.arr ys)
  | _, _ => .error .typeMismatch
def runFields : Conv → List Value → Except Err (List Value)
  | .empty, [] => .ok []
  | .field _ _ rest, none :: xs => (rest.runFields xs).map (none :: ·)
  | .needed _ _ _, none :: _ => .error .argument
  | .field _ c rest, some d :: xs | .needed _ c rest, some d :: xs => (c.run d).bind fun v => (rest.runFields xs).map (v :: ·)
  | _, _ => .error .typeMismatch
end

/-- 意味: 変換が、その型のどの値でも失敗しないこと。 -/
def always : Conv → Bool
  | .keep | .toFloat | .empty => true
  | .by f => f.always
  | .elems c | .struct c => c.always
  | .field _ c rest => c.always && rest.always
  | .limited .. | .needed .. | .full _ => false

end Conv

mutual
/-- 意味: 型 `a` から型 `t` への変換。同じ型なら、値を変えない。定めていないものは「なし」。 -/
def convOf : SqlType → SqlType → Option Conv
  | .array a, .array t => (convOf a t).map .elems
  | .struct fs, .struct gs => (convFields fs gs).map .struct
  | a, t => if a = t then some .keep else if a = .int64 ∧ t = .float64 then some .toFloat else
      (CastFn.all.find? fun f => decide (f.source = a ∧ f.target = t)).map .by
def convFields : List (String × SqlType) → List (String × SqlType) → Option Conv
  | [], [] => some .empty
  | (_, a) :: fs, (n, t) :: gs => (convOf a t).bind fun c => (convFields fs gs).map (.field n c)
  | _, _ => none
end

namespace Conv

/-- What holds of all results: either one of the type, or an error of SQL that is no matter of a size; and with `sure` never an error. -/
def Good {α : Type} (sure : Bool) (P : α → Prop) : Except Err α → Prop
  | .ok v => P v
  | .error e => sure = false ∧ e.ofPlan = false ∧ ∀ k, e ≠ .size k

theorem Good.map {α β : Type} {s : Bool} {P : α → Prop} {Q : β → Prop} {f : α → β} (hf : ∀ v, P v → Q (f v)) :
    ∀ {r : Except Err α}, Good s P r → Good s Q (r.map f)
  | .ok v, h => hf v h
  | .error _, h => h

theorem Good.bind {α β : Type} {s s' u : Bool} {P : α → Prop} {Q : β → Prop} {f : α → Except Err β} (h1 : u = true → s = true)
    (h2 : u = true → s' = true) (hf : ∀ v, P v → Good s' Q (f v)) : ∀ {r : Except Err α}, Good s P r → Good u Q (r.bind f)
  | .ok v, h => by
    have := hf v h
    show Good u Q (f v)
    match f v, this with
    | .ok _, h => exact h
    | .error _, h => exact ⟨by cases u with | false => rfl | true => exact (h2 rfl).symm.trans h.1, h.2⟩
  | .error _, h => ⟨by cases u with | false => rfl | true => exact (h1 rfl).symm.trans h.1, h.2⟩

theorem Good.weak {α : Type} {s : Bool} {P : α → Prop} : ∀ {r : Except Err α}, Good s P r → Good false P r
  | .ok _, h => h
  | .error _, h => ⟨rfl, h.2⟩

theorem cells_good {f : Datum → Except Err Value} {s : Bool} {t u : SqlType} (hf : ∀ d, d.HasType t → Good s (·.HasType u) (f d)) :
    ∀ {xs : List Value}, Datum.AllHaveType xs t → Good s (fun ys => ys.length = xs.length ∧ Datum.AllHaveType ys u) (cells f xs)
  | [], _ => ⟨rfl, trivial⟩
  | none :: _, h => (cells_good hf h.2).map fun _ hy => ⟨congrArg (· + 1) hy.1, trivial, hy.2⟩
  | some d :: _, h => (hf d h.1).bind id id fun _ hv => (cells_good hf h.2).map fun _ hy =>
      ⟨congrArg (· + 1) hy.1, Datum.optHasType_iff.2 hv, hy.2⟩

theorem by_good {f : CastFn} {d : Datum} (hd : d.HasType f.source) : Good f.always (·.HasType f.target) (f.conv d) := by
  have h1 := CastFn.conv_judged hd
  cases h : f.conv d with
  | ok v => rw [h] at h1; exact h1
  | error e =>
    rw [h] at h1
    refine ⟨?_, h1, fun k hk => ?_⟩
    · cases ha : f.always with
      | false => rfl
      | true => obtain ⟨v, h2, _⟩ := CastFn.conv_fine ha hd; rw [h] at h2; cases h2
    · exact CastFn.size (f := f) (vs := [some d]) (k := k) (by subst hk; exact h)


end Conv

namespace TypeLimit

theorem orErr_good {o : Option Datum} {u : SqlType} (h : ∀ d, o = some d → d.HasType u) :
    Conv.Good false (·.HasType u) (CastFn.orErr .overflow o) := by
  cases o with
  | none => exact ⟨rfl, rfl, nofun⟩
  | some d => exact hasType_some.2 (h d rfl)

theorem bound_good {o : Option Int} {g : Int → Option Datum} {u : SqlType} (h : ∀ x d, g x = some d → d.HasType u) :
    Conv.Good false (·.HasType u) (CastFn.orErr .overflow (o.bind g)) := by
  cases o with
  | none => exact ⟨rfl, rfl, nofun⟩
  | some x => exact orErr_good (h x)

theorem run_good {l : TypeLimit} {n k : Nat} {d : Datum} (hd : d.HasType l.type) : Conv.Good false (·.HasType l.type) (l.run n k d) := by
  cases l with
  | chars =>
    cases d <;> simp only [type, Datum.HasType] at hd
    simp only [run]; split
    · exact hasType_some.2 trivial
    · exact ⟨rfl, rfl, nofun⟩
  | octets =>
    cases d <;> simp only [type, Datum.HasType] at hd
    simp only [run]; split
    · exact hasType_some.2 trivial
    · exact ⟨rfl, rfl, nofun⟩
  | digits big =>
    cases big <;> cases d <;> simp only [type, Bool.false_eq_true, ↓reduceIte, Datum.HasType] at hd
    · exact bound_good fun _ => CastFn.numericDatum?_typed
    · have e : (digits true).type = .bignumeric := rfl
      rw [e]; simp only [run]
      generalize fit 38 n k _ = o
      exact bound_good fun _ => CastFn.bignumericDatum?_typed

theorem store_good {l : TypeLimit} {even : Bool} {n k : Nat} {d : Datum} (hd : d.HasType l.type) : Conv.Good false (·.HasType l.type) (l.store even n k d) := by
  unfold store
  split
  · have e : (digits false).type = .numeric := rfl
    rw [e]
    generalize fitEven 9 n k _ = o
    exact bound_good fun _ => CastFn.numericDatum?_typed
  · have e : (digits true).type = .bignumeric := rfl
    rw [e]
    generalize fitEven 38 n k _ = o
    exact bound_good fun _ => CastFn.bignumericDatum?_typed
  · exact run_good hd

end TypeLimit

namespace Conv

mutual
theorem run_good : ∀ {c : Conv} {t u : SqlType} {d : Datum}, c.to t = some u → d.HasType t → Good c.always (·.HasType u) (c.run d)
  | .keep, t, u, d, h, hd => by
    simp only [to, Option.some.injEq] at h; subst h; exact hasType_some.2 hd
  | .toFloat, t, u, d, h, hd => by
    cases t <;> simp only [to, reduceCtorEq, Option.some.injEq] at h
    subst h
    cases d <;> simp only [Datum.HasType] at hd
    exact hasType_some.2 trivial
  | .by f, t, u, d, h, hd => by
    simp only [to, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact by_good hd
  | .elems c, t, u, d, h, hd => by
    cases t <;> simp only [to, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨v, h, rfl⟩ := h
    cases d <;> simp only [Datum.HasType] at hd
    exact (cells_good (fun d hd => run_good h hd) hd.2).map (f := fun ys => some (Datum.arr ys)) fun ys hy => hasType_some.2 (by
      simp only [Datum.HasType, hy.1]; exact ⟨hd.1, hy.2⟩)
  | .struct c, t, u, d, h, hd => by
    cases t <;> simp only [to, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨v, h, rfl⟩ := h
    cases d <;> simp only [Datum.HasType] at hd
    exact (runFields_good h hd).map (f := fun ys => some (Datum.struct ys)) fun ys hy => hasType_some.2 (by simpa only [Datum.HasType] using hy)
  | .limited l _ _ _, t, u, d, h, hd => by
    simp only [to, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact TypeLimit.store_good hd
  | .full c, t, u, d, h, hd => by
    cases t <;> simp only [to, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨v, h, rfl⟩ := h
    cases d <;> simp only [Datum.HasType] at hd
    simp only [run]
    split
    · exact ⟨rfl, rfl, nofun⟩
    · have h1 : Good c.always (fun w : Value => Value.HasType w (.array v)) ((cells c.run _).map fun ys => some (Datum.arr ys)) :=
        (cells_good (fun d hd => run_good h hd) hd.2).map (f := fun ys => some (Datum.arr ys)) fun ys hy => hasType_some.2 (by
          simp only [Datum.HasType, hy.1]; exact ⟨hd.1, hy.2⟩)
      exact h1.weak
  | .empty, _, _, _, h, _ | .field _ _ _, _, _, _, h, _ | .needed _ _ _, _, _, _, h, _ => by simp [to] at h
theorem runFields_good : ∀ {c : Conv} {fs gs : List (String × SqlType)} {xs : List Value}, c.fieldsTo fs = some gs →
    Datum.FieldsHaveType xs (fs.map (·.2)) → Good c.always (fun ys => Datum.FieldsHaveType ys (gs.map (·.2))) (c.runFields xs)
  | .empty, [], gs, xs, h, hx => by
    simp only [fieldsTo, Option.some.injEq] at h; subst h
    cases xs with
    | nil => exact trivial
    | cons => exact hx.elim
  | .field n c rest, (m, t) :: fs, gs, xs, h, hx => by
    simp only [fieldsTo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, h1, us, h2, rfl⟩ := h
    match xs, hx with
    | none :: xs, hx =>
      have := (runFields_good h2 hx.2).map (Q := fun ys => Datum.FieldsHaveType ys (u :: us.map (·.2))) (f := (none :: ·)) fun ys hy => ⟨trivial, hy⟩
      simp only [runFields, always]
      exact (Good.bind (s := true) (P := fun _ => True) (f := fun _ => _) (fun _ => rfl) (fun h => (Bool.and_eq_true .. ▸ h).2) (fun _ _ => this)
        (r := .ok ()) trivial)
    | some d :: xs, hx =>
      simp only [runFields, always]
      exact (run_good h1 hx.1).bind (fun h => (Bool.and_eq_true .. ▸ h).1) (fun h => (Bool.and_eq_true .. ▸ h).2) fun v hv =>
        (runFields_good h2 hx.2).map fun ys hy => ⟨Datum.optHasType_iff.2 hv, hy⟩
  | .needed n c rest, (m, t) :: fs, gs, xs, h, hx => by
    simp only [fieldsTo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, h1, us, h2, rfl⟩ := h
    match xs, hx with
    | none :: _, _ => exact ⟨rfl, rfl, nofun⟩
    | some d :: xs, hx =>
      simp only [runFields, always]
      exact (run_good h1 hx.1).bind (by simp) (by simp) fun v hv =>
        (runFields_good h2 hx.2).map fun ys hy => ⟨Datum.optHasType_iff.2 hv, hy⟩
  | .empty, _ :: _, _, _, h, _ | .field _ _ _, [], _, _, h, _ | .needed _ _ _, [], _, _, h, _ => by simp [fieldsTo] at h
  | .keep, fs, _, _, h, _ | .toFloat, fs, _, _, h, _ | .by _, fs, _, _, h, _ | .elems _, fs, _, _, h, _ | .struct _, fs, _, _, h, _ | .limited .., fs, _, _, h, _ | .full _, fs, _, _, h, _ => by
    cases fs <;> simp [fieldsTo] at h
end

def nameCode (s : String) : List Nat := s.toList.length :: s.toList.map Char.toNat

theorem chars_inj : ∀ {a b : List Char} {r s : List Nat}, a.length = b.length → a.map Char.toNat ++ r = b.map Char.toNat ++ s → a = b ∧ r = s
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h
  | x :: a, y :: b, r, s, hl, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := chars_inj (by simpa using hl) h.2
    exact ⟨by rw [Char.toNat_inj.1 h.1], rfl⟩

theorem nameCode_inj {a b : String} {r s : List Nat} (h : nameCode a ++ r = nameCode b ++ s) : a = b ∧ r = s := by
  simp only [nameCode, List.cons_append, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := chars_inj h.1 h.2
  exact ⟨String.toList_inj.1 h1, h2⟩

end Conv

/-- 意味: 制限の種類の番号。 -/
def TypeLimit.num : TypeLimit → Nat
  | .chars => 1 | .octets => 2 | .digits false => 3 | .digits true => 4

theorem TypeLimit.num_inj {a b : TypeLimit} (h : a.num = b.num) : a = b := by
  rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> first | rfl | (simp [TypeLimit.num] at h)

namespace Conv

/-- 意味: 変換を見分ける数の並び。 -/
def code : Conv → List Nat
  | .keep => [0]
  | .toFloat => [1]
  | .by f => [2, f.ctorIdx]
  | .elems c => 3 :: c.code
  | .struct c => 4 :: c.code
  | .empty => [5]
  | .field n c rest => 6 :: nameCode n ++ (c.code ++ rest.code)
  | .limited l even n scale => [7, l.num, even.toNat, n, scale]
  | .needed n c rest => 8 :: nameCode n ++ (c.code ++ rest.code)
  | .full c => 9 :: c.code

theorem code_inj : ∀ {a b : Conv} {r s : List Nat}, a.code ++ r = b.code ++ s → a = b ∧ r = s
  | .keep, b, r, s, h => by cases b <;> simp [code] at h; exact ⟨rfl, h⟩
  | .toFloat, b, r, s, h => by cases b <;> simp [code] at h; exact ⟨rfl, h⟩
  | .empty, b, r, s, h => by cases b <;> simp [code] at h; exact ⟨rfl, h⟩
  | .by f, b, r, s, h => by
    cases b <;> simp [code] at h
    rename_i g
    have := CastFn.all_get f
    rw [h.1, CastFn.all_get g] at this
    exact ⟨by rw [Option.some.inj this], h.2⟩
  | .elems c, b, r, s, h => by
    cases b <;> simp [code] at h
    obtain ⟨rfl, h'⟩ := code_inj h; exact ⟨rfl, h'⟩
  | .struct c, b, r, s, h => by
    cases b <;> simp [code] at h
    obtain ⟨rfl, h'⟩ := code_inj h; exact ⟨rfl, h'⟩
  | .field n c rest, b, r, s, h => by
    cases b <;> simp only [code, List.cons_append, List.cons.injEq, List.nil_append, List.append_assoc, reduceCtorEq, false_and, Nat.reduceEqDiff,
      true_and] at h
    obtain ⟨rfl, h1⟩ := nameCode_inj h
    obtain ⟨rfl, h2⟩ := code_inj h1
    obtain ⟨rfl, h3⟩ := code_inj h2
    exact ⟨rfl, h3⟩
  | .needed n c rest, b, r, s, h => by
    cases b <;> simp only [code, List.cons_append, List.cons.injEq, List.nil_append, List.append_assoc, reduceCtorEq, false_and, Nat.reduceEqDiff,
      true_and] at h
    obtain ⟨rfl, h1⟩ := nameCode_inj h
    obtain ⟨rfl, h2⟩ := code_inj h1
    obtain ⟨rfl, h3⟩ := code_inj h2
    exact ⟨rfl, h3⟩
  | .limited l e n k, b, r, s, h => by
    cases b <;> simp only [code, List.cons_append, List.cons.injEq, List.nil_append, reduceCtorEq, false_and, Nat.reduceEqDiff, true_and] at h
    obtain ⟨h1, h2, rfl, rfl, h3⟩ := h
    obtain rfl := TypeLimit.num_inj h1
    have h4 : ∀ {x y : Bool}, x.toNat = y.toNat → x = y := by decide
    obtain rfl := h4 h2
    exact ⟨rfl, h3⟩
  | .full c, b, r, s, h => by
    cases b <;> simp [code] at h
    obtain ⟨rfl, h'⟩ := code_inj h; exact ⟨rfl, h'⟩

end Conv

def TypeLimit.ctor : TypeLimit → Ctor
  | .chars => .mk "chars" []
  | .octets => .mk "octets" []
  | .digits big => .mk "digits" [.mk (if big then "true" else "false") []]

namespace Conv

def ctor : Conv → Ctor
  | .keep => .mk "keep" []
  | .toFloat => .mk "toFloat" []
  | .by f => .mk "by" [.mk f.name []]
  | .elems c => .mk "elems" [c.ctor]
  | .struct c => .mk "struct" [c.ctor]
  | .empty => .mk "empty" []
  | .field n c rest => .mk "field" [.str n, c.ctor, rest.ctor]
  | .limited l e n k => .mk "limited" [l.ctor, .mk (if e then "true" else "false") [], .nat n, .nat k]
  | .needed n c rest => .mk "needed" [.str n, c.ctor, rest.ctor]
  | .full c => .mk "full" [c.ctor]

/-- 意味: 列の中に書かれた制限があること。 -/
def limits : Conv → Bool
  | .limited .. | .needed .. | .full _ => true
  | .elems c | .struct c => c.limits
  | .field _ c rest => c.limits || rest.limits
  | _ => false

end Conv

namespace TypeLimit

theorem app_good {l : TypeLimit} {ts : List SqlType} {vs : List Value} (hs : ts ∈ l.forms) (ht : Row.Typed vs ts) :
    Conv.Good false (·.HasType l.type) (l.app vs) := by
  have first : ts.head? = some l.type := by
    cases l <;> simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at hs
    · rw [hs]; rfl
    · rw [hs]; rfl
    · rcases hs with hs | hs <;> rw [hs] <;> rfl
  unfold app
  split
  all_goals first
    | exact Value.null_hasType _
    | (match ts, first, ht with
       | _ :: _, h, ht => cases h; exact run_good ht.1)

theorem run_size (l : TypeLimit) (n k : Nat) (d : Datum) (z : SizeKind) : l.run n k d ≠ .error (.size z) := by
  intro h
  cases l with
  | digits big =>
    cases big <;> cases d <;> simp only [run] at h <;> first
      | exact CastFn.orErr_size (e := .overflow) nofun h
      | cases h
  | _ => cases d <;> simp only [run] at h <;> (try split at h) <;> cases h

theorem store_size (l : TypeLimit) (even : Bool) (n k : Nat) (d : Datum) (z : SizeKind) : l.store even n k d ≠ .error (.size z) := by
  unfold store
  split
  · exact CastFn.orErr_size (e := .overflow) nofun
  · exact CastFn.orErr_size (e := .overflow) nofun
  · exact run_size _ _ _ _ _

def text : TypeLimit → String
  | .chars => "the length of a STRING(L)"
  | .octets => "the length of a BYTES(L)"
  | .digits big => (if big then "BIGNUMERIC" else "NUMERIC") ++ "(P, S)"

end TypeLimit

/-- 意味: STRUCT と配列の中の型変換と、引数の付いた型の制限。 -/
inductive NestedFn where
  | convert (c : Conv)
  | limit (l : TypeLimit)
  deriving DecidableEq, Repr

namespace Conv

theorem conv_size {f : CastFn} {d : Datum} {k : SizeKind} : f.conv d ≠ .error (.size k) := by
  intro h
  have : f.app [some d] = f.conv d := rfl
  exact CastFn.size (this.trans h)

theorem map_size {α β : Type} {f : α → β} {r : Except Err α} (h : ∀ k, r ≠ .error (.size k)) : ∀ k, r.map f ≠ .error (.size k) := by
  cases r with
  | ok => exact fun _ => nofun
  | error e => exact fun k hk => h k (by cases hk; rfl)

theorem bind_size {α β : Type} {f : α → Except Err β} {r : Except Err α} (h : ∀ k, r ≠ .error (.size k)) (hf : ∀ v k, f v ≠ .error (.size k)) :
    ∀ k, r.bind f ≠ .error (.size k) := by
  cases r with
  | ok v => exact hf v
  | error e => exact fun k hk => h k (by cases hk; rfl)

theorem cells_size {f : Datum → Except Err Value} (hf : ∀ d k, f d ≠ .error (.size k)) : ∀ (xs : List Value) (k : SizeKind), cells f xs ≠ .error (.size k)
  | [] => fun _ => nofun
  | none :: xs => map_size (cells_size hf xs)
  | some d :: xs => bind_size (hf d) fun _ => map_size (cells_size hf xs)

mutual
theorem run_size : ∀ (c : Conv) (d : Datum) (k : SizeKind), c.run d ≠ .error (.size k)
  | .keep, _ => fun _ h => by cases h
  | .toFloat, d => fun k h => by cases d <;> cases h
  | .by _, _ => fun _ h => absurd h conv_size
  | .elems c, d => by
    cases d <;> first | (intro k h; cases h; done) | exact map_size (cells_size (run_size c) _)
  | .struct c, d => by
    cases d <;> first | (intro k h; cases h; done) | exact map_size (runFields_size c _)
  | .limited l e n s, d => l.store_size e n s d
  | .full c, d => by
    cases d <;> first
      | (intro k h; cases h; done)
      | (simp only [run]; split
         · intro k h; cases h
         · exact map_size (cells_size (run_size c) _))
  | .empty, _ | .field _ _ _, _ | .needed _ _ _, _ => fun _ h => by cases h
theorem runFields_size : ∀ (c : Conv) (xs : List Value) (k : SizeKind), c.runFields xs ≠ .error (.size k)
  | .empty, xs => fun k h => by cases xs <;> cases h
  | .field _ _ _, [] | .needed _ _ _, [] | .needed _ _ _, none :: _ => fun _ h => by cases h
  | .field _ _ rest, none :: xs => map_size (runFields_size rest xs)
  | .field _ c rest, some d :: xs | .needed _ c rest, some d :: xs => bind_size (run_size c d) fun _ => map_size (runFields_size rest xs)
  | .keep, xs | .toFloat, xs | .by _, xs | .elems _, xs | .struct _, xs | .limited .., xs | .full _, xs => fun k h => by cases xs <;> cases h
end

end Conv

namespace NestedFn

def sig : NestedFn → List SqlType → Option SqlType
  | .convert c, [t] => c.to t
  | .limit l, ts => if ts ∈ l.forms then some l.type else none
  | _, _ => none

/-- 意味: 関数の値。引数が NULL なら NULL。 -/
def app : NestedFn → List Value → Except Err Value
  | .convert c => strict1 c.run
  | .limit l => l.app

def total : NestedFn → Bool
  | .convert c => c.always
  | .limit _ => false

theorem good {f : NestedFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Conv.Good f.total (·.HasType u) (f.app vs) := by
  cases f with
  | convert c =>
    match ts, hs with
    | [t], hs =>
      obtain ⟨a, rfl, ha⟩ := typed_one ht
      rcases ha.cases with rfl | ⟨x, rfl, hx⟩
      · exact Value.null_hasType _
      · exact Conv.run_good hs hx
  | limit l =>
    unfold sig at hs
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨hs, rfl⟩ := hs
    exact TypeLimit.app_good hs ht

theorem size (f : NestedFn) (vs : List Value) (k : SizeKind) : f.app vs ≠ .error (.size k) := by
  intro h
  cases f with
  | convert c =>
    simp only [app, strict1] at h
    split at h
    · cases h
    · exact Conv.run_size _ _ _ h
    · cases h
  | limit l =>
    simp only [app, TypeLimit.app] at h
    split at h
    · exact TypeLimit.run_size _ _ _ _ _ h
    · exact TypeLimit.run_size _ _ _ _ _ h
    · cases h

def code : NestedFn → List Nat
  | .convert c => 0 :: c.code
  | .limit .chars => [1]
  | .limit .octets => [2]
  | .limit (.digits false) => [3]
  | .limit (.digits true) => [4]

theorem code_inj {f g : NestedFn} (h : code f = code g) : f = g := by
  cases f with
  | convert c =>
    cases g with
    | convert d =>
      simp only [code, List.cons.injEq, true_and] at h
      exact congrArg _ (Conv.code_inj (r := []) (s := []) (by simpa using h)).1
    | limit l => rcases l with _ | _ | _ | _ <;> simp [code] at h
  | limit l =>
    cases g with
    | convert d => rcases l with _ | _ | _ | _ <;> simp [code] at h
    | limit m => rcases l with _ | _ | _ | _ <;> rcases m with _ | _ | _ | _ <;> simp [code] at h <;> rfl

end NestedFn

instance : Family NestedFn where
  sig := NestedFn.sig
  forms
    | .convert c => (listedTypes.filter fun t => (c.to t).isSome).map fun t => [t]
    | .limit l => l.forms
  app := NestedFn.app
  total := NestedFn.total
  text
    | .convert c => if c.limits then "the lengths, precisions and NOT NULL written inside a column of type ARRAY or STRUCT" else "a cast of the elements of an ARRAY or the fields of a STRUCT"
    | .limit l => l.text
  code := NestedFn.code
  ctor
    | .convert c => .mk "convert" [c.ctor]
    | .limit l => .mk "limit" [l.ctor]
  forms_all {f ts u _} hs h := by
    cases f with
    | limit l => simp only [NestedFn.sig, Option.ite_none_right_eq_some] at hs; exact hs.1
    | convert c =>
      match ts, h, hs with
      | [t], h, hs => exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨h t (.head _), by rw [show c.to t = _ from hs]; rfl⟩, rfl⟩
      | [], _, hs => cases hs
      | _ :: _ :: _, _, hs => cases hs
  code_inj := NestedFn.code_inj
  typed {f _ _ vs v} hs ht h := by
    have := NestedFn.good hs ht
    have h' : f.app vs = .ok v := h
    rw [h'] at this; exact this
  totals {f _ _ vs} hs ht hf := by
    have := NestedFn.good hs ht
    cases h : f.app vs with
    | ok v => exact ⟨v, rfl⟩
    | error e => rw [h] at this; exact absurd (hf.symm.trans this.1) (by decide)
  proper {f _ _ vs e} hs ht h := by
    have := NestedFn.good hs ht
    have h' : f.app vs = .error e := h
    rw [h'] at this; exact this.2.1
  size {f vs k} h := by
    exact absurd h (NestedFn.size f vs k)
  statics {f _ _ vs e} hs ht hf h := by
    have := NestedFn.good hs ht
    have h' : f.app vs = .error e := h
    rw [h'] at this; exact absurd (hf.symm.trans this.1) (by decide)

/-- The documentation: 1.125 as NUMERIC(5, 2) is 1.13, and 1111 is out of range; and a cast of a STRUCT goes field by field. -/
example : TypeLimit.fit 9 5 2 1125000000 = some 1130000000 ∧ TypeLimit.fit 9 5 2 1111000000000 = none ∧
    TypeLimit.fit 9 5 2 999990000000 = some 999990000000 ∧ TypeLimit.fit 9 5 2 (-1125000000) = some (-1130000000) := by decide +kernel
example : convOf (.struct [("a", .int64), ("b", .string)]) (.struct [("c", .float64), ("d", .string)]) = some (.struct (.field "c" .toFloat (.field "d" .keep .empty))) ∧
    (convOf (.struct [("a", .int64)]) (.struct [("a", .int64), ("b", .int64)])).isNone ∧
    convOf (.array (.struct [("a", .int64)])) (.array (.struct [("b", .int64)])) = some (.elems (.struct (.field "b" .keep .empty))) := by decide +kernel

/-- A column `ARRAY<STRUCT<x STRING(2), y NUMERIC(5, 2) NOT NULL>>`: 1.125 becomes 1.13, or 1.12 with ROUND_HALF_EVEN; `abc` and a NULL `y` fail. -/
example :
    let column (even : Bool) : Conv := .elems (.struct (.field "x" (.limited .chars false 2 0) (.needed "y" (.limited (.digits false) even 5 2) .empty)))
    let row (x : String) (y : Value) : Datum := .arr [some (.struct [some (.str x), y]), none]
    let gives (r : Except Err Value) (v : Value) : Bool := match r with | .ok u => u == v | .error _ => false
    let fails (r : Except Err Value) (e : Err) : Bool := match r with | .ok _ => false | .error f => f == e
    gives ((column false).run (row "ab" (some (.numeric 1125000000)))) (some (row "ab" (some (.numeric 1130000000)))) &&
      gives ((column true).run (row "ab" (some (.numeric 1125000000)))) (some (row "ab" (some (.numeric 1120000000)))) &&
      fails ((column true).run (row "abc" (some (.numeric 0)))) .overflow && fails ((column true).run (row "ab" none)) .argument := by decide +kernel

end Flowtract.GoogleSql.Core
