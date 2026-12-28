import Flowtract.GoogleSql.Core.Builtins

/-!
# Flowtract.GoogleSql.Core.Fn — scalar functions with a rigorous meaning

`Fn.app` gives a function on argument values: a value or an error. NULL handling is part of
each function. How errors of arguments, conditional forms and `SAFE.` behave is decided once,
in `Core.Expr`. `Fn.sig` gives the type of the result for the types of the arguments;
`Fn.app_typed` proves that the value has it. `Fn.total` names the functions that cannot fail
on arguments of a signature; `Fn.app_total` proves it.

The functions of the constructors below are those the rest of the model speaks about. All others are written in families:
`lib` those with a meaning for all arguments (`Core.Lib`), `builtin` those of which only some facts are known
(`Core.Builtins`). A function in none of them has no meaning in Flowtract. It is used only through a contract the project
declares (`Core.Contract`) or is refused.
-/

namespace Flowtract.GoogleSql.Core

inductive DatePart where
  | year | month | day
  deriving DecidableEq, Repr

/-- 意味: 厳密な意味を定めた関数。四則演算と比較は引数の型（INT64 か FLOAT64 か）で決まる。

例: `add` は `+`、`div` は `DIV`（整数の商）、`fdiv` は `/`（FLOAT64 の商）、`dateTruncMonth` は
`DATE_TRUNC(d, MONTH)`、`offset` は `a[OFFSET(i)]`。 -/
inductive Fn where
  | add | sub | mul | div | mod | fdiv | neg | abs
  | eq | lt | le
  | not | isNull
  /-- `x IS TRUE`, `x IS FALSE`: never NULL. -/
  | is (b : Bool)
  | concat | length
  /-- DATE_ADD(d, INTERVAL n DAY). -/
  | dateAdd
  /-- DATE_DIFF(a, b, DAY). -/
  | dateDiff
  | dateTruncMonth
  | extract (p : DatePart)
  /-- CURRENT_DATE: one value for the whole run. -/
  | currentDate
  /-- CAST of INT64 to FLOAT64: the nearest FLOAT64, of two equally near ones the one with an even last digit. Ground beyond 2^53, where a value
  need not have a FLOAT64 of its own: the page says only that the result is close; the published source (public/cast.cc) converts as C++ does. -/
  | toFloat
  /-- Access of the field at a position of a struct. -/
  | field (i : Nat)
  /-- `STRUCT(a, b)`: the value of a struct with fields of these names. -/
  | struct (names : List String)
  | arrayLength
  | offset
  /-- CURRENT_TIMESTAMP: one value for the whole statement. -/
  | now
  | lib (f : LibFn)
  | builtin (f : BuiltinFn)
  deriving DecidableEq, Repr

/-- The moment at which a statement begins: microseconds since 1970-01-01 00:00:00 UTC.

意味: 文の実行が始まる時刻。CURRENT_TIMESTAMP の値。 -/
structure Clock where
  now : Int
  now_ok : timestampMin ≤ now ∧ now ≤ timestampMax

/-- 意味: 時刻の属する日（UTC）。CURRENT_DATE の値。 -/
def Clock.today (c : Clock) : Int := c.now / dayMicros

theorem Clock.today_ok (c : Clock) : dateMin ≤ c.today ∧ c.today ≤ dateMax := by
  have := c.now_ok
  simp only [Clock.today, dayMicros, timestampMin, timestampMax, dateMin, dateMax] at *
  omega

/-- The beginning of a day. -/
def Clock.ofDay (d : Int) (h : dateMin ≤ d ∧ d ≤ dateMax) : Clock where
  now := d * dayMicros
  now_ok := by simp only [dayMicros, timestampMin, timestampMax, dateMin, dateMax] at *; omega

/-- 2000-01-01 00:00:00 UTC, the first moment of `Clock.InService`. -/
def serviceStart : Int := 10957 * dayMicros

/-- 2100-01-01 00:00:00 UTC, the first moment after those of `Clock.InService`. -/
def serviceEnd : Int := 47482 * dayMicros

/-- **The premise about the current time**: the one definition every goal, the report and the counterexamples use. It is about the clock of a
run alone, and says nothing about a date or a time in the data.

意味: 実行が現在の日付や時刻を求める時点が、UTC で 2000-01-01 以後、2100-01-01 より前であること。入力データの中の日付や時刻については、
何も述べない。例: 2026-12-25 の実行は満たす。1970-01-01 の実行と、ちょうど 2100-01-01 00:00:00 の実行は満たさない。 -/
def Clock.InService (c : Clock) : Prop := serviceStart ≤ c.now ∧ c.now < serviceEnd

instance (c : Clock) : Decidable c.InService := inferInstanceAs (Decidable (_ ∧ _))

/-- A clock that satisfies the premise, 2000-01-01 00:00:00 UTC: what worlds that show that premises can hold together use. -/
def Clock.sample : Clock := .ofDay 10957 (by decide)

theorem Clock.sample_inService : Clock.sample.InService := by decide

/-- What a run fixes for the functions above: the moment the statement begins, and the values of the functions of which
only some facts are known.

意味: 関数の値を決める環境。文の実行が始まる時刻と、値を定めきっていない組み込み関数の値。 -/
structure Env extends Clock where
  fns : Fns

/-- 意味: 関数を引数の値に適用した結果（値かエラー）。 -/
def Fn.app (env : Env) : Fn → List Value → Except Err Value
  | .add => arith (· + ·) (· + ·)
  | .sub => arith (· - ·) (· - ·)
  | .mul => arith (· * ·) (· * ·)
  | .div => intOp Int.tdiv
  | .mod => intOp Int.tmod
  | .fdiv => strict2 fun
    | .float a, .float b => if b.beq (.ofInt 0) then .error .divByZero else float? a b (a / b)
    | _, _ => .error .typeMismatch
  | .neg => strict1 fun
    | .int a => int64? (-a)
    | .float a => .ok (some (.float (-a)))
    | _ => .error .typeMismatch
  | .abs => strict1 fun
    | .int a => int64? a.natAbs
    | .float a => .ok (some (.float a.abs))
    | _ => .error .typeMismatch
  | .eq => fun
    | [some (.struct xs), some (.struct ys)] => eqFields xs ys
    | vs => cmp eqD vs
  | .lt => cmp ltD
  | .le => cmp leD
  | .not => strict1 fun
    | .bool b => .ok (some (.bool !b))
    | _ => .error .typeMismatch
  | .isNull => fun
    | [v] => .ok (some (.bool v.isNone))
    | _ => .error .typeMismatch
  | .is b => fun
    | [v] => if v.isBoolish then .ok (some (.bool (decide (v = some (.bool b))))) else .error .typeMismatch
    | _ => .error .typeMismatch
  | .concat => strict2 fun
    | .str a, .str b => .ok (some (.str (a ++ b)))
    | .bytes a, .bytes b => .ok (some (.bytes (a ++ b)))
    | _, _ => .error .typeMismatch
  | .length => strict1 fun
    | .str a => size? .length a.length
    | .bytes a => size? .length a.length
    | _ => .error .typeMismatch
  | .dateAdd => strict2 fun
    | .date d, .int n => date? (d + n)
    | _, _ => .error .typeMismatch
  | .dateDiff => strict2 fun
    | .date a, .date b => int64? (a - b)
    | _, _ => .error .typeMismatch
  | .dateTruncMonth => strict1 fun
    | .date d => date? (truncMonth d)
    | _ => .error .typeMismatch
  | .extract p => strict1 fun
    | .date d =>
      let c := civil d
      int64? (match p with | .year => c.1 | .month => c.2.1 | .day => c.2.2)
    | _ => .error .typeMismatch
  | .currentDate => fun
    | [] => .ok (some (.date env.today))
    | _ => .error .typeMismatch
  | .now => fun
    | [] => .ok (some (.timestamp env.now))
    | _ => .error .typeMismatch
  | .lib f => Family.app f
  | .builtin f => env.fns.value f
  | .toFloat => strict1 fun
    | .int a => .ok (some (.float (.ofInt a)))
    | _ => .error .typeMismatch
  | .field i => strict1 fun
    | .struct xs => match xs[i]? with
      | some v => .ok v
      | none => .error .typeMismatch
    | _ => .error .typeMismatch
  | .struct names => fun vs => if vs.length = names.length then .ok (some (.struct vs)) else .error .typeMismatch
  | .arrayLength => strict1 fun
    -- the length of an array is part of its type (`Datum.HasType`), so what builds an array measures it and nothing is left to suppose here
    | .arr xs => if InInt64 xs.length then .ok (some (.int xs.length)) else .error .typeMismatch
    | _ => .error .typeMismatch
  | .offset => strict2 fun
    | .arr xs, .int i => if 0 ≤ i then match xs[i.toNat]? with
        | some v => .ok v
        | none => .error .outOfRange
      else .error .outOfRange
    | _, _ => .error .typeMismatch

theorem Fn.eq_app (env : Env) : Fn.eq.app env = equal := by
  funext vs
  unfold Fn.app equal
  rfl

/-! ## Types -/

/-- 意味: 引数の型の並びに対する、関数の結果の型。定めていない組には無い。 -/
def Fn.sig : Fn → List SqlType → Option SqlType
  | .add, [.int64, .int64] | .sub, [.int64, .int64] | .mul, [.int64, .int64] => some .int64
  | .add, [.float64, .float64] | .sub, [.float64, .float64] | .mul, [.float64, .float64] => some .float64
  | .div, [.int64, .int64] | .mod, [.int64, .int64] => some .int64
  | .fdiv, [.float64, .float64] => some .float64
  | .neg, [.int64] | .abs, [.int64] => some .int64
  | .neg, [.float64] | .abs, [.float64] => some .float64
  | .eq, [a, b] => if a = b ∧ a.equatable = true then some .bool else none
  | .lt, [a, b] | .le, [a, b] => if a = b ∧ a.comparable = true then some .bool else none
  | .not, [.bool] => some .bool
  | .isNull, [_] => some .bool
  | .is _, [.bool] => some .bool
  | .concat, [.string, .string] => some .string
  | .length, [.string] => some .int64
  | .dateAdd, [.date, .int64] => some .date
  | .dateDiff, [.date, .date] => some .int64
  | .dateTruncMonth, [.date] => some .date
  | .extract _, [.date] => some .int64
  | .currentDate, [] => some .date
  | .toFloat, [.int64] => some .float64
  | .field i, [.struct fs] => (fs.map (·.2))[i]?
  | .arrayLength, [.array _] => some .int64
  | .offset, [.array t, .int64] => some t
  | .now, [] => some .timestamp
  | .concat, [.bytes, .bytes] => some .bytes
  | .length, [.bytes] => some .int64
  | .struct names, ts => if names.length = ts.length then some (.struct (names.zip ts)) else none
  | .lib f, ts => Family.sig f ts
  | .builtin f, ts => f.sig ts
  | _, _ => none

/-- Functions that cannot fail on arguments of a signature. The others fail for some values:
overflow, division by zero, an index outside the array, a length beyond INT64. -/
def Fn.total : Fn → Bool
  | .lib f => Family.total f
  | .builtin f => f.entry.total
  | .now
  | .eq | .lt | .le | .not | .isNull | .is _ | .concat | .dateDiff | .dateTruncMonth | .extract _
  | .currentDate | .toFloat | .field _ | .struct _ | .arrayLength => true
  | _ => false

theorem builtin_sound {env : Env} {f : BuiltinFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u)
    (ht : Row.Typed vs ts) : f.entry.Allows vs (env.fns.value f vs) ∧ Judged (env.fns.value f vs) u := by
  have := env.fns.value_allowed hs ht
  exact ⟨this, f.ok.sound this hs ht⟩

/-- 題名: どの関数も、引数の型から決まる型の値を返す

**Types are preserved by every function.**

**どの関数も、引数の型の並びに対して定めた型の値を返す。** -/
theorem Fn.app_typed (env : Env) (f : Fn) {vs : List Value} {ts : List SqlType} {u : SqlType} {v : Value}
    (hs : f.sig ts = some u) (ht : Row.Typed vs ts) (h : f.app env vs = .ok v) : v.HasType u := by
  unfold Fn.sig at hs
  split at hs
  -- comparisons
  case h_14 =>
    split at hs <;> cases hs
    obtain ⟨a, b, rfl, -, -⟩ := typed_two ht
    exact equal_typed (Fn.eq_app env ▸ h)
  case h_15 | h_16 =>
    split at hs <;> cases hs
    obtain ⟨a, b, rfl, -, -⟩ := typed_two ht
    exact cmp_typed h
  case h_28 =>
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    refine strict1_typed ha h fun x w hx hw => ?_
    cases x <;> simp only [Datum.HasType] at hx
    simp only at hw
    split at hw <;> cases hw
    exact fieldsHaveType_get hx hs ‹_›
  case h_34 names ts =>
    split at hs <;> cases hs
    rename_i hn
    have hl := ht.length
    simp only [Fn.app, hl, hn, ↓reduceIte] at h
    cases h
    refine hasType_some.2 ?_
    unfold Datum.HasType
    rwa [List.map_snd_zip (Nat.le_of_eq hn.symm)]
  all_goals first
    | exact Family.typed hs ht h
    | (have := (builtin_sound (env := env) hs ht).2
       simp only [Fn.app] at h
       rwa [h] at this)
    | cases hs
  all_goals first
    | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
       refine strict2_typed ha hb h fun x y w hx hy hw => ?_
       cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;>
         simp only at hw <;> (try split at hw) <;> (try split at hw) <;>
         first
           | exact int64?_ok hw
           | exact float?_ok hw
           | exact date?_ok hw
           | (cases hw; first | exact hasType_some.2 trivial | exact allHaveType_get hx.2 ‹_›)
           | cases hw)
    | (obtain ⟨a, rfl, ha⟩ := typed_one ht
       refine strict1_typed ha h fun x w hx hw => ?_
       cases x <;> simp only [Datum.HasType] at hx <;> simp only at hw <;>
         first
           | exact int64?_ok hw
           | exact size?_ok hw
           | exact date?_ok hw
           | (cases hw; exact hasType_some.2 trivial)
           | (split at hw <;> cases hw; exact hasType_some.2 ‹_›))
    | (obtain ⟨a, rfl, ha⟩ := typed_one ht
       simp only [Fn.app] at h
       (try split at h) <;> cases h
       exact hasType_some.2 trivial)
    | (cases vs with
       | nil => cases h; first | exact hasType_some.2 env.today_ok | exact hasType_some.2 env.now_ok
       | cons _ _ => exact ht.elim)

/-- 題名: 失敗しないと印を付けた関数は、型の合う引数で必ず値を返す

**A function marked as total does not fail** on arguments of a signature. -/
theorem Fn.app_total (env : Env) (f : Fn) {vs : List Value} {ts : List SqlType} {u : SqlType}
    (hs : f.sig ts = some u) (ht : Row.Typed vs ts) (hf : f.total = true) : ∃ v, f.app env vs = .ok v := by
  unfold Fn.sig at hs
  split at hs
  case h_14 =>
    split at hs <;> cases hs
    rename_i hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
    rw [Fn.eq_app]
    exact equal_total hc ha hb
  case h_15 | h_16 =>
    split at hs <;> cases hs
    rename_i hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
    refine cmp_total ha hb fun x y hx hy => ?_
    rename_i t
    cases t <;> simp only [SqlType.comparable, Bool.false_eq_true] at hc <;> cases x <;>
      simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;> rfl
  case h_28 =>
    obtain ⟨a, rfl, ha⟩ := typed_one ht
    rcases ha.cases with rfl | ⟨x, rfl, hx⟩
    · exact ⟨_, rfl⟩
    · cases x <;> simp only [Datum.HasType] at hx
      obtain ⟨w, hw, -⟩ := Row.Typed.get hx hs
      exact ⟨w, by simp [Fn.app, strict1, hw]⟩
  case h_34 names ts =>
    split at hs <;> cases hs
    rename_i hn
    exact ⟨some (.struct vs), by simp only [Fn.app, ht.length, hn, ↓reduceIte]⟩
  all_goals first
    | exact Family.totals hs ht hf
    | exact (builtin_sound (env := env) hs ht).1.value hf
    | (cases hf; done)
    | cases hs
  all_goals first
    | (cases vs with
       | nil => exact ⟨_, rfl⟩
       | cons _ _ => exact ht.elim)
    | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
       rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩
       · exact ⟨_, rfl⟩
       · exact ⟨_, rfl⟩
       · exact ⟨_, rfl⟩
       · cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy
         first
           | exact ⟨_, rfl⟩
           | exact int64?_total (by simp only [InInt64, int64Min, int64Max, dateMin, dateMax] at *; omega))
    | (obtain ⟨a, rfl, ha⟩ := typed_one ht
       rcases a with _ | a <;> exact ⟨_, rfl⟩)
    | (obtain ⟨a, rfl, ha⟩ := typed_one ht
       first
         | exact ⟨_, rfl⟩
         | (rcases ha.cases with rfl | ⟨x, rfl, hx⟩
            · exact ⟨_, rfl⟩
            · cases x <;> simp only [Datum.HasType] at hx
              first
                | exact ⟨_, rfl⟩
                | exact ⟨_, ite_eq_left hx.1⟩
                | exact date?_total ⟨dateMin_le_truncMonth hx.1, Int.le_trans (truncMonth_le _) hx.2⟩
                | (have := civil_range hx
                   exact int64?_total (by simp only [InInt64, int64Min, int64Max]; split <;> omega))))

/-- The size a function measures.

意味: 関数の結果が表す「大きさ」の種類。結果が INT64 に収まることを、環境の前提とする。 -/
def Fn.measures : Fn → Option SizeKind
  | .lib f => Family.measures f
  | .length => some .length
  | _ => none

/-- Functions whose only possible error, on arguments of a signature, is a size beyond INT64. -/
def Fn.static : Fn → Bool
  | .lib f => Family.static f
  | f => f.total || f.measures.isSome

/-- Only a function that measures a size gives the error of a size. -/
theorem Fn.app_size {env : Env} {f : Fn} {vs : List Value} {k : SizeKind} (h : f.app env vs = .error (.size k)) :
    f.measures = some k := by
  cases f with
  | lib f => exact Family.size h
  | builtin f => cases env.fns.value_error h
  | eq =>
    simp only [Fn.app] at h
    split at h
    · exact absurd h (eqFields_size _ _ _)
    · exact absurd h (cmp_size _)
  | _ =>
    simp only [Fn.app, arith, cmp, intOp, strict1, strict2, int64?, date?, float?, size?] at h
    (repeat' split at h) <;> simp_all [Fn.measures]

/-- A static function fails on arguments of a signature with the error of a size only. -/
theorem Fn.app_static (env : Env) (f : Fn) {vs : List Value} {ts : List SqlType} {u : SqlType} {e : Err}
    (hs : f.sig ts = some u) (ht : Row.Typed vs ts) (hf : f.static = true) (h : f.app env vs = .error e) :
    ∃ k, e = .size k := by
  by_cases hl : ∃ g, f = .lib g
  · obtain ⟨g, rfl⟩ := hl; exact Family.statics hs ht hf h
  replace hf : f.total = true ∨ f.measures.isSome = true := by
    cases f <;> first | exact absurd ⟨_, rfl⟩ hl | simpa only [Fn.static, Bool.or_eq_true] using hf
  rcases hf with hf | hf
  · obtain ⟨v, hv⟩ := f.app_total env hs ht hf
    rw [hv] at h; cases h
  · cases f <;> (try exact absurd ⟨_, rfl⟩ hl) <;> simp only [Fn.measures, Option.isSome_none, Bool.false_eq_true] at hf <;>
      unfold Fn.sig at hs <;> split at hs <;> simp_all <;> obtain ⟨a, rfl, ha⟩ := typed_one ht <;>
      rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> simp only [Fn.app, strict1] at h <;> try cases h
    all_goals
      cases x <;> simp only [Datum.HasType] at hx
      simp only [size?] at h
      split at h <;> cases h
      exact ⟨_, rfl⟩

/-- What `+`, `-`, `*`, `/`, `DIV`, `MOD`, the sign and `ABS` were before NUMERIC and BIGNUMERIC: the functions of `Core.Fn` for INT64 and
FLOAT64. What is proved about these holds for the functions of `NumberFn`. -/
def NumberFn.plain? : NumberFn → Option Fn
  | .add => some .add | .sub => some .sub | .mul => some .mul | .divide => some .fdiv | .div => some .div | .mod => some .mod
  | .neg => some .neg | .abs => some .abs | _ => none

/-- 題名: INT64 と FLOAT64 の四則演算は、NUMERIC も扱う関数と、扱わない関数とで、値もエラーも同じである

変数:
* `env`、`f`、`g` — 実行の環境、演算、同じ演算の INT64 と FLOAT64 だけを扱う関数。例: `+` と `+`
* `ts`、`u`、`vs` — 引数の型、結果の型、引数の値 -/
theorem NumberFn.app_plain (env : Env) {f : NumberFn} {g : Fn} (hg : f.plain? = some g) {ts : List SqlType} {u : SqlType} {vs : List Value}
    (hs : g.sig ts = some u) (ht : Row.Typed vs ts) : f.app vs = g.app env vs ∧ f.sig ts = some u := by
  cases f <;> cases hg <;> unfold Fn.sig at hs <;> split at hs <;> first | contradiction | skip
  all_goals
    cases hs
    first
      | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
         rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩ <;> first
           | exact ⟨rfl, rfl⟩
           | (cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;> exact ⟨rfl, rfl⟩))
      | (obtain ⟨a, rfl, ha⟩ := typed_one ht
         rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> first
           | exact ⟨rfl, rfl⟩
           | (cases x <;> simp only [Datum.HasType] at hx <;> exact ⟨rfl, rfl⟩))

end Flowtract.GoogleSql.Core
