import Flowtract.GoogleSql.Core.Builtin.Time
import Flowtract.GoogleSql.Core.Builtin.Typed

/-!
# Flowtract.GoogleSql.Core.Builtin.Twofold — functions of which the documentation leaves a corner open

These functions have a complete meaning in `Core.Lib`. For a few arguments the official documentation is silent or says two things, and what
decides there is the source of GoogleSQL and a finite number of answers of BigQuery. A goal must not rest on that, so **for these arguments
both outcomes are permitted** (`other` names the second one); everywhere else the result is the one of `Core.Lib`.

* `ARRAY_SLICE` with an end before the beginning of the array and a start at or before it: `ARRAY_SLICE(['a', 'b'], -9, -8)`. The table of the
  page "Array functions" moves an offset before the beginning to the first element, which gives `['a']`; the SQL that defines the function in the
  source (`common/builtin_function_array.cc`) gives `[]`, and so did BigQuery.
* `GENERATE_DATE_ARRAY` by months, quarters or years from a day that not every month has: the page does not say whether a date is counted from
  the one before it (31 January, 29 February, 29 March; the source, `public/functions/generate_array.h`, and BigQuery) or from the first one
  (31 January, 29 February, 31 March).
* `DATE`, `DATETIME` and `TIME` from numbers, where a number does not fit into 32 bits or the second is 60: the pages do not mention these.
  The source takes the lower 32 bits and carries the second over, and so did BigQuery for the year, the month and the hour; an error is as possible.
* `RANGE_BUCKET` for a point that is NULL or NaN and an array that is not sorted or holds NULL or NaN: the page "Mathematical functions" promises
  NULL for the one and an error for the other. The source and BigQuery give NULL. Here nothing is said about the result.
* INTERVAL `/` INT64, where the quotient is no whole number of microseconds: the page "Operators" does not say what becomes of the rest. The source cuts it in
  one of its modes (`GetTimestampScale`, `reference_impl/function.cc`) and keeps it in the other; BigQuery cut it (December 2026). Both are permitted.
-/

namespace Flowtract.GoogleSql.Core

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ | .error _, .ok _ => .isFalse nofun

/-- 意味: 文書だけでは結果が決まらない引数が一部にある関数。`slice` と `rangeBucket` は、配列の要素の型ごとに 1 つ。 -/
inductive TwofoldFact where
  | slice (t : SqlType)
  | dates (p : TimePart)
  | dateOfParts | datetimeOfParts | timeOfParts
  | rangeBucket (t : SqlType)
  | intervalOver
  deriving DecidableEq, Repr

/-- 意味: `a` から、`n` か月の 0 倍、1 倍、2 倍、…（`i` 倍から `k` 個まで）を足した日のうち、`b` を越える前までの並び。どの日も、始まりの日から数える。

例: 2024-01-31 から 1 か月おきなら、2024-01-31、2024-02-29、2024-03-31 と続く。 -/
def monthsFrom (a b n : Int) : Nat → Nat → List Int
  | 0, _ => []
  | k + 1, i =>
    let d := addMonths a (n * i)
    if 0 < n ∧ d ≤ b ∨ n < 0 ∧ b ≤ d then d :: monthsFrom a b n k (i + 1) else []

namespace TwofoldFact

/-- 意味: `Core.Lib` で意味を定めている、もとの関数。 -/
def fn : TwofoldFact → LibFn
  | .slice _ => .arr .slice
  | .dates p => .time (.dates p)
  | .dateOfParts => .time .dateOfParts
  | .datetimeOfParts => .time .datetimeOfParts
  | .timeOfParts => .time .timeOfParts
  | .rangeBucket _ => .number .rangeBucket
  | .intervalOver => .interval .over

/-- 意味: 引数の型の並び。 -/
def types : TwofoldFact → List SqlType
  | .slice t => [.array t, .int64, .int64]
  | .dates _ => [.date, .date, .int64]
  | .dateOfParts | .timeOfParts => [.int64, .int64, .int64]
  | .datetimeOfParts => [.int64, .int64, .int64, .int64, .int64, .int64]
  | .rangeBucket t => [t, .array t]
  | .intervalOver => [.interval, .int64]

/-- 意味: 32 ビットに収まらない数があること。 -/
def beyond32 (vs : List Value) : Bool := vs.any fun
  | some (.int n) => int32 n != n
  | _ => false

/-- 意味: 最後の数（秒）が 60 であること。 -/
def leapSecond (vs : List Value) : Bool := vs.getLast? == some (some (.int 60))

/-- 意味: 文書だけでは結果が決まらない引数での、もとの関数の結果のほかにありうる結果。ほかの引数では「なし」。 -/
def second : TwofoldFact → List Value → Option (Except Err Value)
  | .slice _, [some (.arr (x :: xs)), some (.int s), some (.int e)] =>
    if e + (x :: xs).length < 0 ∧ (s = 0 ∨ s + (x :: xs).length ≤ 0) then some (.ok (some (.arr [x]))) else none
  | .dates p, [some (.date a), some (.date b), some (.int n)] => match p.months? with
    | some m => if n = 0 then none else some (.ok (some (.arr ((monthsFrom a b (m * n) ((b - a).natAbs + 1) 0).map fun d => some (.date d)))))
    | none => none
  | .dateOfParts, vs => if beyond32 vs then some (.error .argument) else none
  | .datetimeOfParts, vs | .timeOfParts, vs => if beyond32 vs || leapSecond vs then some (.error .argument) else none
  | .rangeBucket _, [p, some (.arr xs)] =>
    if (match p with | none => true | some d => d.isNaN) && !ascending xs then some (.error .argument) else none
  | .intervalOver, [some (.interval m d ns), some (.int n)] =>
    if n = 0 then none else some (.ok (some (.interval (intervalQuotient m d ns n).1 (intervalQuotient m d ns n).2.1 (intervalQuotient m d ns n).2.2)))
  | _, _ => none

/-- 意味: 結果の型。 -/
def result (f : TwofoldFact) : SqlType := ((Family.sig f.fn f.types).getD .bool)

/-- 意味: もとの関数の結果。どのエラーも、引数の誤りとする。 -/
def first (f : TwofoldFact) (vs : List Value) : Except Err Value :=
  match Family.app f.fn vs with
  | .ok v => .ok v
  | .error _ => .error .argument

/-- 意味: エラーか、NULL でなく結果の型に合う値であること。 -/
def fits (f : TwofoldFact) : Except Err Value → Bool
  | .ok (some d) => decide (d.HasType f.result)
  | .ok none => false
  | .error _ => true

/-- 意味: 引数 `vs` で、もとの関数の結果と違う結果もありうるなら、その結果。型の合わない値は、結果とみなさない。 -/
def other (f : TwofoldFact) (vs : List Value) : Option (Except Err Value) :=
  (f.second vs).filter fun r => r ≠ f.first vs && f.fits r

/-- 意味: 引数が NULL なら結果も NULL で、ほかでは NULL にならないこと。`RANGE_BUCKET` は、そうでない。 -/
def strict : TwofoldFact → Bool
  | .rangeBucket _ => false
  | _ => true

/-- 意味: 結果になりうる、NULL でない値。 -/
def values (f : TwofoldFact) (vs : List Value) : List Datum :=
  [some (f.first vs), f.other vs].filterMap fun
    | some (.ok v) => v
    | _ => none

def isError : Except Err Value → Bool
  | .error _ => true
  | .ok _ => false

def known (f : TwofoldFact) (vs : List Value) : Option (Except Err Value) :=
  if f.strict = true ∧ none ∈ vs then some (.ok none) else if (f.other vs).isSome then none else some (f.first vs)

def entry (f : TwofoldFact) : Entry where
  text := Family.text f.fn
  sig ts := if ts = f.types then Family.sig f.fn ts else none
  forms := [f.types]
  ret _ := f.result
  known := f.known
  strict := f.strict
  fails vs := isError (f.first vs) || (f.other vs).any isError
  nonNull := f.strict
  fact vs d := (f.values vs).isEmpty || (f.values vs).contains d
  sample vs := (f.values vs).headD f.result.someValue

/-! ## Proofs -/

theorem sig_iff {f : TwofoldFact} {ts : List SqlType} {u : SqlType} (h : f.entry.sig ts = some u) :
    ts = f.types ∧ Family.sig f.fn f.types = some u ∧ f.result = u := by
  simp only [entry] at h
  split at h
  · subst_vars; exact ⟨rfl, h, by simp only [result, h, Option.getD_some]⟩
  · cases h

theorem first_typed {f : TwofoldFact} {u : SqlType} {vs : List Value} {d : Datum} (hs : Family.sig f.fn f.types = some u)
    (ht : Row.Typed vs f.types) (h : f.first vs = .ok (some d)) : d.HasType f.result := by
  unfold first at h
  split at h <;> cases h
  have := Family.typed hs ht ‹_›
  simp only [result, hs, Option.getD_some]
  exact hasType_some.1 this

/-- The functions but `RANGE_BUCKET` give NULL only for NULL. -/
theorem first_value {f : TwofoldFact} (hf : f.strict = true) {vs : List Value} (ht : Row.Typed vs f.types) (hn : none ∉ vs) :
    f.first vs ≠ .ok none := by
  have key : ∀ {F : Type} [Checked F] (g : F) (ds : List Datum), Checked.on g ds ≠ .ok none := by
    intro F _ g ds h
    unfold Checked.on at h
    (repeat' split at h) <;> cases h
  have go : ∀ g : List Datum → Except Err Value, (∀ ds : List Datum, vs = ds.map some → g ds ≠ .ok none) → strictN g vs ≠ .ok none := by
    intro g hg h
    unfold strictN at h
    split at h
    · exact hg _ (mapM_id_typed ht ‹_›) h
    · rename_i hm; exact hn (TimeFact.mapM_none hm)
  intro h
  unfold first at h
  split at h <;> cases h
  rename_i h
  cases f with
  | rangeBucket => cases hf
  | slice t =>
    refine go (ArrFn.on .slice) (fun ds hd => ?_) h
    subst hd
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := typed_some_three ht
    cases a <;> simp only [Datum.HasType] at ha
    cases b <;> simp only [Datum.HasType] at hb
    cases c <;> simp only [Datum.HasType] at hc
    exact nofun
  | _ => exact go _ (fun ds _ => key _ ds) h

theorem values_typed {f : TwofoldFact} {u : SqlType} {vs : List Value} (hs : Family.sig f.fn f.types = some u) (ht : Row.Typed vs f.types) :
    ∀ d ∈ f.values vs, d.HasType f.result := by
  intro d hd
  simp only [values, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hd
  obtain ⟨r, hr | hr, h⟩ := hd
  · subst hr
    cases h1 : f.first vs with
    | error => rw [h1] at h; cases h
    | ok v => rw [h1] at h; simp only at h; subst h; exact first_typed hs ht h1
  · subst hr
    cases h1 : f.other vs with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      have := (Option.filter_eq_some_iff.1 h1).2
      cases r with
      | error => cases h
      | ok v =>
        simp only at h; subst h
        simp only [Bool.and_eq_true] at this
        exact of_decide_eq_true this.2

theorem known_ok {f : TwofoldFact} {ts : List SqlType} {u : SqlType} {vs : List Value} {r : Except Err Value} (hs : f.entry.sig ts = some u)
    (ht : Row.Typed vs ts) (h : f.known vs = some r) : f.entry.Allows vs r := by
  obtain ⟨rfl, hs, hu⟩ := sig_iff hs
  unfold known at h
  split at h
  · cases h; rename_i h; exact .inr h.2
  · rename_i hn
    split at h <;> cases h
    have hstrict : f.entry.strict = true → none ∉ vs := fun h1 h2 => hn ⟨h1, h2⟩
    cases hr : f.first vs with
    | error x =>
      have : x = .argument := by unfold first at hr; split at hr <;> cases hr; rfl
      exact ⟨hstrict, rfl, by simp [entry, hr, isError], this⟩
    | ok v =>
      cases v with
      | none =>
        cases hf : f.strict with
        | false => exact .inl hf
        | true => exact absurd hr (first_value hf ht (hstrict hf))
      | some d => exact ⟨hstrict, first_typed hs ht hr, by simp [entry, values, hr]⟩

theorem entry_ok (f : TwofoldFact) : f.entry.Ok where
  forms h _ := by rw [(sig_iff h).1]; exact .head _
  ret h _ _ := (sig_iff h).2.2
  known hs ht h := known_ok hs ht h
  knownError {vs x} h := by
    simp only [entry, known, first] at h
    (repeat' split at h) <;> cases h
    rfl
  settled {vs v} h := by
    simp only [entry, known] at h
    split at h
    · rename_i hn; exact fun ha => ha.1 hn.1 hn.2
    · split at h
      · cases h
      · rename_i ho
        have hr : f.first vs = .ok v := Option.some.inj h
        simp only [Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at ho
        simp [Entry.Allows, entry, ho, hr, isError]
  sample {ts u vs} hs ht _ _ := by
    obtain ⟨rfl, hs, hu⟩ := sig_iff hs
    simp only [entry]
    cases hv : f.values vs with
    | nil => exact ⟨SqlType.someValue_hasType _, rfl⟩
    | cons d l => exact ⟨values_typed hs ht d (by rw [hv]; exact .head _), by simp⟩

def code : TwofoldFact → List Nat
  | .slice t => 0 :: t.code
  | .dates p => [1, p.num]
  | .dateOfParts => [2]
  | .datetimeOfParts => [3]
  | .timeOfParts => [4]
  | .rangeBucket t => 5 :: t.code
  | .intervalOver => [6]

theorem code_inj {f g : TwofoldFact} (h : code f = code g) : f = g := by
  have key : ∀ {a b : SqlType}, a.code = b.code → a = b := fun h => (SqlType.code_inj (r := []) (s := []) (by rw [h])).1
  cases f <;> cases g <;> simp only [code, List.cons.injEq, reduceCtorEq, false_and, true_and, and_true, Nat.reduceEqDiff] at h <;> first
    | rfl
    | rw [key h]
    | rw [TimePart.num_inj h]

def ctor : TwofoldFact → Ctor
  | .slice t => .mk "slice" [.type t]
  | .dates p => .mk "dates" [TimeFn.partCtor p]
  | .dateOfParts => .mk "dateOfParts" []
  | .datetimeOfParts => .mk "datetimeOfParts" []
  | .timeOfParts => .mk "timeOfParts" []
  | .rangeBucket t => .mk "rangeBucket" [.type t]
  | .intervalOver => .mk "intervalOver" []

end TwofoldFact

instance : Partly TwofoldFact where
  entry := TwofoldFact.entry
  -- where the documents leave the result open, nothing says that one version of BigQuery gives the result of another
  rests f := .when (fun vs => (f.known vs).isNone) [.engine]
  code := TwofoldFact.code
  ctor := TwofoldFact.ctor
  -- those that exist once per type are not in the list
  all := [.dateOfParts, .datetimeOfParts, .timeOfParts, .intervalOver] ++ TimePart.all.map .dates
  code_inj := TwofoldFact.code_inj
  ok := TwofoldFact.entry_ok

namespace TwofoldFact

/-- 題名: 引数に、文書だけでは結果が決まらないところが無ければ、結果は、もとの関数の結果である -/
theorem known_first {f : TwofoldFact} {vs : List Value} (hn : none ∉ vs) (h : f.second vs = none) : f.entry.known vs = some (f.first vs) := by
  simp only [entry, known, hn, and_false, ↓reduceIte, other, h, Option.filter_none, Option.isSome_none, Bool.false_eq_true]

theorem second_error {f : TwofoldFact} {vs : List Value} {x : Err} (h : f.second vs = some (.error x)) : x = .argument := by
  cases f <;> simp only [second] at h <;> (repeat' split at h) <;> cases h <;> rfl

/-- 題名: 文書だけでは結果が決まらない引数での結果は、もとの関数の結果か、もう 1 つのありうる結果である

`RANGE_BUCKET` is left out: where the two rules of its page meet, nothing is said about the result. -/
theorem two {f : TwofoldFact} (hf : f.strict = true) {vs : List Value} {r : Except Err Value} (ht : Row.Typed vs f.types)
    (hn : none ∉ vs) (hk : f.entry.known vs = none) (h : f.entry.Allows vs r) : r = f.first vs ∨ some r = f.other vs := by
  obtain ⟨y, hy⟩ : ∃ y, f.other vs = some y := by
    simp only [entry, known] at hk
    split at hk
    · cases hk
    · split at hk
      · exact Option.isSome_iff_exists.1 ‹_›
      · cases hk
  have hs := Option.filter_eq_some_iff.1 hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  have hfirst : ∀ x, f.first vs = .error x → x = .argument := fun x hx => by
    unfold first at hx; split at hx <;> cases hx; rfl
  match r, h with
  | .ok none, h => exact absurd (h.resolve_left (by simp [entry, hf])) hn
  | .ok (some d), h =>
    have h := h.2.2
    simp only [entry, Bool.or_eq_true, List.isEmpty_iff, List.contains_iff_mem] at h
    have h : d ∈ f.values vs := by
      refine h.resolve_left fun he => ?_
      cases h1 : f.first vs with
      | ok v =>
        cases v with
        | some => simp [values, h1] at he
        | none => exact first_value hf ht hn h1
      | error z =>
        cases y with
        | error w => exact hs.2.1 (by rw [h1, hfirst z h1, second_error hs.1])
        | ok w =>
          cases w with
          | some => simp [values, h1, hy] at he
          | none => exact absurd hs.2.2 (by simp [fits])
    simp only [values, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨x, hx | hx, h⟩ := h
    · subst hx
      cases h1 : f.first vs with
      | error => rw [h1] at h; cases h
      | ok v => rw [h1] at h; simp only at h; subst h; exact .inl rfl
    · subst hx
      cases h1 : f.other vs with
      | none => rw [h1] at h; cases h
      | some y =>
        rw [h1] at h
        cases y with
        | error => cases h
        | ok v => simp only at h; subst h; exact .inr rfl
  | .error x, h =>
    obtain ⟨-, -, h, rfl⟩ := h
    simp only [entry, Bool.or_eq_true, hy, Option.any_some] at h
    rcases h with h | h
    · cases h1 : f.first vs with
      | ok => rw [h1] at h; cases h
      | error z => rw [hfirst z h1]; exact .inl rfl
    · cases y with
      | ok => cases h
      | error z => rw [hy, second_error hs.1]; exact .inr rfl

/-- 題名: INTERVAL を整数で割った結果としてありうるのは、マイクロ秒に切り捨てた商と、ナノ秒までの商の 2 つであり、ほかには無い

失敗することも、NULL になることも無い。商がマイクロ秒の整数倍なら、2 つは同じなので、結果は 1 つに決まる（`dividedInterval_whole`）。

変数:
* `m`、`d`、`ns` — 割られる INTERVAL の月、日、ナノ秒
* `n` — 割る数
* `r` — 割り算の結果 -/
theorem over_two {m d ns n : Int} (h : (Datum.interval m d ns).HasType .interval) (hi : InInt64 n) (hn : n ≠ 0) (r : Except Err Value) :
    intervalOver.entry.Allows [some (.interval m d ns), some (.int n)] r ↔
      r = .ok (some (.interval (dividedInterval m d ns n).1 (dividedInterval m d ns n).2.1 (dividedInterval m d ns n).2.2)) ∨
      r = .ok (some (.interval (intervalQuotient m d ns n).1 (intervalQuotient m d ns n).2.1 (intervalQuotient m d ns n).2.2)) := by
  have tc := dividedInterval_typed hn h
  have tq := intervalQuotient_typed hn h
  have ht : Row.Typed ([Datum.interval m d ns, .int n].map some) [.interval, .int64] := ⟨h, hi, trivial⟩
  have a : intervalOver.first [some (.interval m d ns), some (.int n)] =
      .ok (some (.interval (dividedInterval m d ns n).1 (dividedInterval m d ns n).2.1 (dividedInterval m d ns n).2.2)) := by
    have : Family.app (LibFn.interval .over) [some (.interval m d ns), some (.int n)] =
        .ok (some (.interval (dividedInterval m d ns n).1 (dividedInterval m d ns n).2.1 (dividedInterval m d ns n).2.2)) := by
      show Checked.on IntervalFn.over [.interval m d ns, .int n] = _
      rw [Checked.on_eq (u := .interval) rfl ht]
      simp only [Checked.raw, IntervalFn.raw, IntervalFn.calculation, hn, ite_false]
      exact ite_eq_left tc
    unfold first
    rw [show intervalOver.fn = LibFn.interval .over from rfl, this]
  have b : intervalOver.second [some (.interval m d ns), some (.int n)] =
      some (.ok (some (.interval (intervalQuotient m d ns n).1 (intervalQuotient m d ns n).2.1 (intervalQuotient m d ns n).2.2))) := by
    simp only [second, hn, ite_false]
  generalize Datum.interval (dividedInterval m d ns n).1 (dividedInterval m d ns n).2.1 (dividedInterval m d ns n).2.2 = c at a tc ⊢
  generalize Datum.interval (intervalQuotient m d ns n).1 (intervalQuotient m d ns n).2.1 (intervalQuotient m d ns n).2.2 = q at b tq ⊢
  have o : intervalOver.other [some (.interval m d ns), some (.int n)] = if q = c then none else some (.ok (some q)) := by
    have : intervalOver.fits (.ok (some q)) = true := decide_eq_true tq
    unfold other
    rw [a, b]
    by_cases e : q = c <;> simp [Option.filter, e, this]
  have v : ∀ x, x ∈ intervalOver.values [some (.interval m d ns), some (.int n)] ↔ x = c ∨ x = q := by
    intro x
    unfold values
    rw [a, o]
    by_cases e : q = c <;> simp [e]
  have e0 : intervalOver.values [some (.interval m d ns), some (.int n)] ≠ [] := fun e => by
    have := (v c).2 (.inl rfl)
    rw [e] at this; cases this
  have f0 : intervalOver.entry.fails [some (.interval m d ns), some (.int n)] = false := by
    simp only [entry, a, o]
    split <;> rfl
  match r with
  | .error x => simp [Entry.Allows, f0]
  | .ok none => simp [Entry.Allows, entry, strict]
  | .ok (some x) =>
    simp only [Except.ok.injEq, Option.some.injEq, ← v x]
    refine ⟨fun h => ?_, fun hx => ⟨fun _ => by simp, ?_, by simp [entry, hx]⟩⟩
    · simpa [entry, e0] using h.2.2
    · rcases (v x).1 hx with rfl | rfl
      · exact tc
      · exact tq

-- from the first of a month both ways of counting agree
example : monthsFrom 19723 19900 1 178 0 = monthSteps 19723 19900 1 178 := by decide +kernel

private def strs (l : List String) : Value := some (.arr (l.map fun s => some (.str s)))

example : (slice .string).other [strs ["a", "b"], some (.int (-9)), some (.int (-8))] = some (.ok (strs ["a"])) ∧
    (slice .string).other [strs ["a", "b", "c"], some (.int (-9)), some (.int (-2))] = none ∧
    (slice .string).other [strs ["a", "b", "c"], some (.int 1), some (.int (-30))] = none := ⟨rfl, rfl, rfl⟩
-- from 31 January 2020 by months to 31 March: 29 March or 31 March
example : (dates .month).first [some (.date 18292), some (.date 18352), some (.int 1)] =
      .ok (some (.arr [some (.date 18292), some (.date 18321), some (.date 18350)])) ∧
    (dates .month).other [some (.date 18292), some (.date 18352), some (.int 1)] =
      some (.ok (some (.arr [some (.date 18292), some (.date 18321), some (.date 18352)]))) := ⟨rfl, rfl⟩
example : dateOfParts.other [some (.int 2024), some (.int 1), some (.int 1)] = none ∧
    dateOfParts.other [some (.int 4294969320), some (.int 1), some (.int 1)] = some (.error .argument) ∧
    timeOfParts.other [some (.int 23), some (.int 59), some (.int 60)] = some (.error .argument) := ⟨rfl, rfl, rfl⟩
-- 1900 ns by 1: 1000 ns, as BigQuery gave, or 1900 ns; one day by 2 has one result
example : intervalOver.first [some (.interval 0 0 1900), some (.int 1)] = .ok (some (.interval 0 0 1000)) ∧
    intervalOver.other [some (.interval 0 0 1900), some (.int 1)] = some (.ok (some (.interval 0 0 1900))) ∧
    intervalOver.other [some (.interval 0 1 0), some (.int 2)] = none := ⟨rfl, rfl, rfl⟩

end TwofoldFact

end Flowtract.GoogleSql.Core
