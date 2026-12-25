import Flowtract.GoogleSql.Core.Lib.Family

/-!
# Flowtract.GoogleSql.Core.Lib.Arr — functions on ARRAY

The array constructor `[a, b]`, `ARRAY_CONCAT`, `ARRAY_TO_STRING`, `ARRAY_REVERSE`, `ARRAY_SLICE`, `ARRAY_FIRST`, `ARRAY_LAST`,
`a[ORDINAL(i)]` and `x IN UNNEST(a)`. Sources: the pages "Array functions" and "Operators" of the documentation.
`ARRAY_LENGTH` and `a[OFFSET(i)]` are in `Core.Fn`; `GENERATE_ARRAY` and the distances of vectors in `Core.Builtin.Arr`.

An array in a query may hold NULL elements; that a table cannot store them is a matter of writing the table.
-/

namespace Flowtract.GoogleSql.Core

/-- The elements of an array; of no other value. -/
def Datum.elements : Datum → List Value
  | .arr xs => xs
  | _ => []

/-- The offsets of `ARRAY_SLICE` as the SQL that defines it in the source of GoogleSQL has them
(`common/builtin_function_array.cc`). Where both offsets lie before the beginning, as in `ARRAY_SLICE(['a', 'b'], -9, -8)`,
that SQL gives an empty array, while the table of the documentation moves both to the first element. BigQuery answered as
the source has it (a few calls, December 2026). The conversion permits both answers (`TwofoldFact.slice`).

意味: 配列の一部。位置は 0 から数え、負の位置は末尾から数える（-1 が最後の要素）。`s` から `e` までを、両端を含めて取る。配列の外に出た部分は取らない。 -/
def sliceOf (xs : List Value) (s e : Int) : List Value :=
  let s := if s < 0 then s + xs.length else s
  let e := if e < 0 then e + xs.length else e
  if e < 0 ∨ e < s then [] else (xs.drop s.toNat).take (e + 1 - max s 0).toNat

/-- 意味: 配列の要素のうち、NULL を `r` で置き換えたもの。`r` が無ければ、NULL の要素は除く。 -/
def pieces (r : Option Datum) (xs : List Value) : List Datum := xs.filterMap (·.or r)

/-- 意味: 要素を、間に区切りをはさんでつないだもの。STRING と BYTES について定める。 -/
def joined (d : Datum) (ds : List Datum) : Except Err Value :=
  match d with
  | .str s => .ok (some (.str (s.intercalate (ds.map fun | .str x => x | _ => ""))))
  | .bytes b => .ok (some (.bytes (List.intercalate b (ds.map fun | .bytes x => x | _ => []))))
  | _ => .error .typeMismatch

/-- The comparison is that of `=`, so a STRUCT is compared field by field.

意味: `x` と等しい（`=` が TRUE になる）要素があれば TRUE、無くて、`=` の結果が NULL になる要素があれば NULL、どちらでもなければ FALSE。空の配列では、
`x` が NULL でも FALSE。 -/
def inArray (x : Value) (xs : List Value) : Value :=
  if xs.any (fun v => equal? x v == some true) then some (.bool true)
  else if xs.any (fun v => (equal? x v).isNone) then none else some (.bool false)

/-- 意味: 配列の関数。 -/
inductive ArrFn where
  | reverse
  /-- `[a, b, …]` -/
  | make
  | concat | toString | slice | first | last
  /-- `a[ORDINAL(i)]`: the first element is number 1. -/
  | ordinal
  /-- `x IN UNNEST(a)` -/
  | inArray
  deriving DecidableEq, Repr

namespace ArrFn

def sig : ArrFn → List SqlType → Option SqlType
  | .reverse, [.array t] => some (.array t)
  -- an array of arrays does not exist
  | .make, .array _ :: _ => none
  | .make, t :: ts => if (∀ x ∈ ts, x = t) ∧ InInt64 (ts.length + 1) then some (.array t) else none
  | .concat, .array t :: ts => if ∀ x ∈ ts, x = .array t then some (.array t) else none
  | .toString, [.array t, a] => if a = t ∧ (t = .string ∨ t = .bytes) then some t else none
  | .toString, [.array t, a, b] => if a = t ∧ b = t ∧ (t = .string ∨ t = .bytes) then some t else none
  | .slice, [.array t, .int64, .int64] => some (.array t)
  | .first, [.array t] | .last, [.array t] => some t
  | .ordinal, [.array t, .int64] => some t
  | .inArray, [t, .array a] => if t = a ∧ t.equatable = true then some .bool else none
  | _, _ => none

/-- 意味: 引数がどれも NULL でないときの値かエラー。NULL の引数を特別に扱う `make` と `inArray` は、ここには無い。 -/
def on : ArrFn → List Datum → Except Err Value
  | .reverse => fun
    | [.arr xs] => .ok (some (.arr xs.reverse))
    | _ => .error .typeMismatch
  | .concat => fun ds =>
    if InInt64 (ds.flatMap Datum.elements).length then .ok (some (.arr (ds.flatMap Datum.elements))) else .error (.size .length)
  | .toString => fun
    | [.arr xs, d] => joined d (pieces none xs)
    | [.arr xs, d, r] => joined d (pieces (some r) xs)
    | _ => .error .typeMismatch
  | .slice => fun
    | [.arr xs, .int s, .int e] => .ok (some (.arr (sliceOf xs s e)))
    | _ => .error .typeMismatch
  | .first => fun
    | [.arr xs] => match xs.head? with | some v => .ok v | none => .error .argument
    | _ => .error .typeMismatch
  | .last => fun
    | [.arr xs] => match xs.getLast? with | some v => .ok v | none => .error .argument
    | _ => .error .typeMismatch
  | .ordinal => fun
    | [.arr xs, .int i] => if 1 ≤ i then match xs[(i - 1).toNat]? with
        | some v => .ok v
        | none => .error .outOfRange
      else .error .outOfRange
    | _ => .error .typeMismatch
  | .make | .inArray => fun _ => .error .typeMismatch

def app : ArrFn → List Value → Except Err Value
  | .make, vs => .ok (some (.arr vs))
  | .inArray, [_, none] => .ok (some (.bool false))
  | .inArray, [x, some (.arr xs)] => .ok (Core.inArray x xs)
  | f, vs => strictN f.on vs

def total : ArrFn → Bool
  | .reverse | .make | .toString | .slice | .inArray => true
  | _ => false

def measures : ArrFn → Option SizeKind
  | .concat => some .length
  | _ => none

def text : ArrFn → String
  | .reverse => "ARRAY_REVERSE" | .make => "[…]" | .concat => "ARRAY_CONCAT" | .toString => "ARRAY_TO_STRING"
  | .slice => "ARRAY_SLICE" | .first => "ARRAY_FIRST" | .last => "ARRAY_LAST" | .ordinal => "ORDINAL" | .inArray => "IN UNNEST"

/-- What Lean calls the function. -/
def name : ArrFn → String
  | .reverse => "reverse" | .make => "make" | .concat => "concat" | .toString => "toString" | .slice => "slice" | .first => "first"
  | .last => "last" | .ordinal => "ordinal" | .inArray => "inArray"

/-! ## Types -/

theorem typed_same : ∀ {vs : List Value} {ts : List SqlType} {t : SqlType}, Row.Typed vs ts → (∀ x ∈ ts, x = t) →
    Datum.AllHaveType vs t
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => h.elim
  | v :: vs, a :: ts, t, h, e => by
    have := e a (.head _); subst this
    exact ⟨h.1, typed_same h.2 fun x hx => e x (.tail _ hx)⟩

theorem slice_sub {xs : List Value} {s e : Int} : (sliceOf xs s e).length ≤ xs.length ∧ ∀ v ∈ sliceOf xs s e, v ∈ xs := by
  have key : ∀ a b : Nat, ((xs.drop a).take b).Sublist xs := fun a b => (List.take_sublist ..).trans (List.drop_sublist ..)
  unfold sliceOf
  simp only
  generalize (if s < 0 then s + (xs.length : Int) else s) = a
  generalize (if e < 0 then e + (xs.length : Int) else e) = b
  split
  · exact ⟨Nat.zero_le _, nofun⟩
  · exact ⟨(key _ _).length_le, fun v hv => (key _ _).subset hv⟩

theorem judge_joined {d : Datum} {ds : List Datum} {t : SqlType} (h : d.HasType t) (ht : t = .string ∨ t = .bytes) :
    Fine (joined d ds) t := by
  rcases ht with rfl | rfl <;> cases d <;> simp only [Datum.HasType] at h <;> exact ⟨_, rfl, hasType_some.2 trivial⟩

theorem inArray_bool {x : Value} {xs : List Value} : (Core.inArray x xs).HasType .bool := by
  unfold Core.inArray
  (repeat' split) <;> first | exact Value.null_hasType _ | exact hasType_some.2 trivial

theorem judged {f : ArrFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Judged (f.app vs) u ∧ (f.total = true → ∃ v, f.app vs = .ok v) := by
  have fine : ∀ {r : Except Err Value}, Fine r u → Judged r u ∧ (f.total = true → ∃ v, r = .ok v) :=
    fun h => ⟨h.sound, fun _ => h.imp fun _ h => h.1⟩
  unfold sig at hs
  split at hs
  case h_1 =>
    cases hs
    rcases strictN_cases (f := on .reverse) ht with h | ⟨ds, rfl, h⟩ <;> simp only [app, h]
    · exact fine ⟨_, rfl, Value.null_hasType _⟩
    · obtain ⟨a, rfl, ha⟩ := typed_some_one ht
      cases a <;> simp only [Datum.HasType] at ha
      exact fine ⟨_, rfl, hasType_some.2 ⟨by simpa using ha.1, allHaveType_iff.2 fun v hv => allHaveType_iff.1 ha.2 v (List.mem_reverse.1 hv)⟩⟩
  case h_2 => cases hs
  case h_3 =>
    split at hs <;> cases hs
    rename_i h
    refine fine ⟨_, rfl, hasType_some.2 ⟨?_, typed_same ht ?_⟩⟩
    · rw [ht.length]; simpa using h.2
    · simpa using h.1
  case h_4 =>
    split at hs <;> cases hs
    rename_i t ts' h
    refine ⟨?_, nofun⟩
    rcases strictN_cases (f := on .concat) ht with h' | ⟨ds, rfl, h'⟩ <;> simp only [app, h']
    · exact Value.null_hasType _
    · simp only [on]
      split
      · refine hasType_some.2 ⟨‹_›, allHaveType_iff.2 fun v hv => ?_⟩
        obtain ⟨d, hd, hv⟩ := List.mem_flatMap.1 hv
        have := allHaveType_iff.1 (typed_same (t := .array t) ht (by simpa using h)) (some d) (List.mem_map.2 ⟨d, hd, rfl⟩)
        have := hasType_some.1 this
        cases d <;> simp only [Datum.HasType] at this
        exact allHaveType_iff.1 this.2 v hv
      · rfl
  case h_5 =>
    split at hs <;> cases hs
    rename_i h; obtain ⟨rfl, h⟩ := h
    rcases strictN_cases (f := on .toString) ht with h' | ⟨ds, rfl, h'⟩ <;> simp only [app, h']
    · exact fine ⟨_, rfl, Value.null_hasType _⟩
    · obtain ⟨a, b, rfl, ha, hb⟩ := typed_some_two ht
      cases a <;> simp only [Datum.HasType] at ha
      exact fine (judge_joined hb h)
  case h_6 =>
    split at hs <;> cases hs
    rename_i h; obtain ⟨rfl, rfl, h⟩ := h
    rcases strictN_cases (f := on .toString) ht with h' | ⟨ds, rfl, h'⟩ <;> simp only [app, h']
    · exact fine ⟨_, rfl, Value.null_hasType _⟩
    · obtain ⟨a, b, c, rfl, ha, hb, -⟩ := typed_some_three ht
      cases a <;> simp only [Datum.HasType] at ha
      exact fine (judge_joined hb h)
  case h_7 =>
    cases hs
    rcases strictN_cases (f := on .slice) ht with h' | ⟨ds, rfl, h'⟩ <;> simp only [app, h']
    · exact fine ⟨_, rfl, Value.null_hasType _⟩
    · obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := typed_some_three ht
      cases a <;> simp only [Datum.HasType] at ha
      cases b <;> simp only [Datum.HasType] at hb
      cases c <;> simp only [Datum.HasType] at hc
      rename_i xs s e
      have := slice_sub (xs := xs) (s := s) (e := e)
      refine fine ⟨_, rfl, hasType_some.2 ⟨?_, allHaveType_iff.2 fun v hv => allHaveType_iff.1 ha.2 v (this.2 v hv)⟩⟩
      have h1 := this.1; have h2 := ha.1
      simp only [InInt64, int64Min, int64Max] at *; omega
  case h_8 =>
    cases hs
    refine ⟨?_, nofun⟩
    rcases strictN_cases (f := on .first) ht with h' | ⟨ds, rfl, h'⟩ <;> simp only [app, h']
    · exact Value.null_hasType _
    · obtain ⟨a, rfl, ha⟩ := typed_some_one ht
      cases a <;> simp only [Datum.HasType] at ha
      simp only [on]
      split
      · exact allHaveType_iff.1 ha.2 _ (List.mem_of_mem_head? (by simpa using ‹_›))
      · rfl
  case h_9 =>
    cases hs
    refine ⟨?_, nofun⟩
    rcases strictN_cases (f := on .last) ht with h' | ⟨ds, rfl, h'⟩ <;> simp only [app, h']
    · exact Value.null_hasType _
    · obtain ⟨a, rfl, ha⟩ := typed_some_one ht
      cases a <;> simp only [Datum.HasType] at ha
      simp only [on]
      split
      · exact allHaveType_iff.1 ha.2 _ (List.mem_of_getLast? ‹_›)
      · rfl
  case h_10 =>
    cases hs
    refine ⟨?_, nofun⟩
    rcases strictN_cases (f := on .ordinal) ht with h' | ⟨ds, rfl, h'⟩ <;> simp only [app, h']
    · exact Value.null_hasType _
    · obtain ⟨a, b, rfl, ha, hb⟩ := typed_some_two ht
      cases a <;> simp only [Datum.HasType] at ha
      cases b <;> simp only [Datum.HasType] at hb
      simp only [on]
      split
      · split
        · exact allHaveType_get ha.2 ‹_›
        · rfl
      · rfl
  case h_11 =>
    split at hs <;> cases hs
    obtain ⟨x, v, rfl, -, hv⟩ := typed_two ht
    rcases hv.cases with rfl | ⟨d, rfl, hd⟩
    · exact fine ⟨_, rfl, hasType_some.2 trivial⟩
    · cases d <;> (try cases hd)
      exact fine ⟨_, rfl, inArray_bool⟩
  case h_12 => cases hs

theorem size {f : ArrFn} {vs : List Value} {k : SizeKind} (h : f.app vs = .error (.size k)) : f.measures = some k := by
  unfold app at h
  split at h
  · cases h
  · cases h
  · cases h
  · obtain ⟨ds, h⟩ := strictN_size h
    cases f <;> (try simp only [on, joined] at h) <;> (repeat' split at h) <;> cases h
    rfl

/-- One to four arguments of one type. -/
def upTo4 (t : SqlType) : List (List SqlType) := [[t], [t, t], [t, t, t], [t, t, t, t]]

theorem mem_upTo4 {t : SqlType} {ts : List SqlType} (h : ∀ x ∈ ts, x = t) (hl : (t :: ts).length ≤ 4) : t :: ts ∈ upTo4 t := by
  match ts, h, hl with
  | [], _, _ => simp [upTo4]
  | [a], h, _ => simp_all [upTo4]
  | [a, b], h, _ => simp_all [upTo4]
  | [a, b, c], h, _ => simp_all [upTo4]
  | _ :: _ :: _ :: _ :: _, _, hl => simp only [List.length_cons] at hl; omega

def forms : ArrFn → List (List SqlType)
  | .reverse | .first | .last => plainTypes.map fun t => [.array t]
  | .make => plainTypes.flatMap upTo4
  | .concat => plainTypes.flatMap fun t => upTo4 (.array t)
  | .toString => [[.array .string, .string], [.array .bytes, .bytes], [.array .string, .string, .string], [.array .bytes, .bytes, .bytes]]
  | .slice => plainTypes.map fun t => [.array t, .int64, .int64]
  | .ordinal => plainTypes.map fun t => [.array t, .int64]
  | .inArray => plainTypes.map fun t => [t, .array t]

theorem plain_of_array {t : SqlType} (h : SqlType.array t ∈ listedTypes) : t ∈ plainTypes := by
  simp only [listedTypes, List.mem_append, List.mem_map] at h
  rcases h with h | ⟨t', ht, e⟩
  · simp [plainTypes] at h
  · cases e; exact ht

theorem forms_all {f : ArrFn} {ts : List SqlType} {u : SqlType} (hl : ts.length ≤ 4) (hs : f.sig ts = some u)
    (h : ∀ t ∈ ts, t ∈ listedTypes) : ts ∈ f.forms := by
  unfold sig at hs
  split at hs
  case h_1 | h_7 | h_8 | h_9 | h_10 => exact List.mem_map.2 ⟨_, plain_of_array (h _ (.head _)), rfl⟩
  case h_2 | h_12 => cases hs
  case h_3 =>
    split at hs <;> cases hs
    rename_i t ts' hn hc
    refine List.mem_flatMap.2 ⟨t, ?_, mem_upTo4 hc.1 hl⟩
    have := h _ (.head _)
    simp only [listedTypes, List.mem_append, List.mem_map] at this
    rcases this with h' | ⟨a, -, rfl⟩
    · exact h'
    · exact absurd rfl (hn a)
  case h_4 =>
    split at hs <;> cases hs
    exact List.mem_flatMap.2 ⟨_, plain_of_array (h _ (.head _)), mem_upTo4 ‹_› hl⟩
  case h_5 | h_6 =>
    split at hs <;> cases hs
    rename_i h; obtain ⟨rfl, h⟩ := h
    first
      | (rcases h with rfl | rfl <;> simp [forms]; done)
      | (obtain ⟨rfl, h⟩ := h; rcases h with rfl | rfl <;> simp [forms])
  case h_11 =>
    split at hs <;> cases hs
    rename_i hc; obtain ⟨rfl, -⟩ := hc
    exact List.mem_map.2 ⟨_, plain_of_array (h _ (.tail _ (.head _))), rfl⟩

end ArrFn

instance : Family ArrFn where
  sig := ArrFn.sig
  forms := ArrFn.forms
  app := ArrFn.app
  total := ArrFn.total
  measures := ArrFn.measures
  static f := f.total || f.measures.isSome
  text := ArrFn.text
  code f := [f.ctorIdx]
  ctor f := .mk f.name []
  forms_all {_ _ _ short} hs h := ArrFn.forms_all short hs h
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  typed hs ht h := by have := (ArrFn.judged hs ht).1; rwa [h] at this
  totals hs ht hf := (ArrFn.judged hs ht).2 hf
  proper hs ht h := by have := (ArrFn.judged hs ht).1; rwa [h] at this
  size h := ArrFn.size h
  statics {f ts u vs e} hs ht hf h := by
    by_cases ht' : f.total = true
    · obtain ⟨v, hv⟩ := (ArrFn.judged hs ht).2 ht'; rw [hv] at h; cases h
    · cases f <;> first | (exact absurd hf (by decide)) | (exact absurd rfl ht') | skip
      obtain ⟨ds, h⟩ := strictN_size h
      simp only [ArrFn.on] at h
      split at h <;> cases h
      exact ⟨_, rfl⟩

/-! ## For proofs, and values the documentation gives -/

/-- 題名: `x IN UNNEST(a)` が TRUE になるのは、`x` と等しい要素が配列にあるとき、かつそのときに限る -/
theorem inArray_true {x : Value} {xs : List Value} : inArray x xs = some (.bool true) ↔ ∃ v ∈ xs, equal? x v = some true := by
  unfold inArray
  split
  · rename_i h
    obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
    exact ⟨fun _ => ⟨v, hv, by simpa using h⟩, fun _ => rfl⟩
  · rename_i h
    refine ⟨fun h' => ?_, fun ⟨v, hv, e⟩ => absurd (List.any_eq_true.2 ⟨v, hv, by simpa using e⟩) h⟩
    split at h' <;> cases h'

section Examples
open ArrFn

private def ints (l : List Int) : Value := some (.arr (l.map fun i => some (.int i)))
private def strs (l : List String) : Value := some (.arr (l.map fun s => some (.str s)))

-- the examples of the pages "Array functions" and "Operators"
example : app .concat [ints [1, 2], ints [3, 4], ints [5, 6]] = .ok (ints [1, 2, 3, 4, 5, 6]) ∧ app .concat [ints [1], none] = .ok none ∧
    app .reverse [ints [1, 2, 3]] = .ok (ints [3, 2, 1]) := ⟨rfl, rfl, rfl⟩
example : app .toString [strs ["coffee", "tea", "milk"], some (.str "--")] = .ok (some (.str "coffee--tea--milk")) ∧
    app .toString [some (.arr [some (.str "cake"), some (.str "pie"), none]), some (.str "--"), some (.str "MISSING")] = .ok (some (.str "cake--pie--MISSING")) ∧
    app .toString [some (.arr [some (.str "a"), none, some (.str "b")]), some (.str ",")] = .ok (some (.str "a,b")) := ⟨rfl, rfl, rfl⟩
example : app .slice [strs ["a", "b", "c", "d", "e"], some (.int 1), some (.int 3)] = .ok (strs ["b", "c", "d"]) ∧
    app .slice [strs ["a", "b", "c", "d", "e"], some (.int (-3)), some (.int (-1))] = .ok (strs ["c", "d", "e"]) ∧
    app .slice [strs ["a", "b", "c", "d", "e"], some (.int (-10)), some (.int 1)] = .ok (strs ["a", "b"]) ∧
    app .slice [strs ["a", "b", "c", "d", "e"], some (.int 3), some (.int 1)] = .ok (strs []) ∧
    app .slice [strs ["a", "b", "c", "d", "e"], some (.int 5), some (.int 10)] = .ok (strs []) := ⟨rfl, rfl, rfl, rfl, rfl⟩
example : app .first [strs ["a", "b"]] = .ok (some (.str "a")) ∧ app .last [strs ["a", "b"]] = .ok (some (.str "b")) ∧
    app .first [strs []] = .error .argument ∧ app .ordinal [ints [7, 8], some (.int 1)] = .ok (some (.int 7)) ∧
    app .ordinal [ints [7, 8], some (.int 0)] = .error .outOfRange := ⟨rfl, rfl, rfl, rfl, rfl⟩
example : app .inArray [some (.int 1), some (.arr [none, some (.int 1)])] = .ok (some (.bool true)) ∧ app .inArray [some (.int 1), ints [2, 3]] = .ok (some (.bool false)) ∧
    app .inArray [some (.int 1), some (.arr [none])] = .ok none ∧ app .inArray [none, ints []] = .ok (some (.bool false)) := ⟨rfl, rfl, rfl, rfl⟩
-- A STRUCT is compared as `=` does it: `(NULL, 1) IN UNNEST([(NULL, 1)])` is NULL, `(NULL, 2) IN UNNEST([(NULL, 1)])` FALSE.
example : app .inArray [some (.struct [some (.int 2), some (.int 1)]), some (.arr [some (.struct [some (.int 2), some (.int 1)])])] = .ok (some (.bool true)) ∧
    app .inArray [some (.struct [none, some (.int 1)]), some (.arr [some (.struct [none, some (.int 1)])])] = .ok none ∧
    app .inArray [some (.struct [none, some (.int 2)]), some (.arr [some (.struct [none, some (.int 1)])])] = .ok (some (.bool false)) := ⟨rfl, rfl, rfl⟩

end Examples

end Flowtract.GoogleSql.Core
