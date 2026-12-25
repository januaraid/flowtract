import Flowtract.GoogleSql.Core.Builtin.Spec

/-!
# Flowtract.GoogleSql.Core.Builtin.Number — functions of numbers whose value is known for some arguments only

`GREATEST` and `LEAST`; `ROUND` and `TRUNC`; roots, powers, logarithms, trigonometric and hyperbolic functions. Source: the page
"Mathematical functions" of the documentation, whose tables give the values for infinities, NaN and zero and say when a
function fails. A fact taken from the source of GoogleSQL (`public/functions/math.h`, `public/numeric_value.cc`) is marked.

Left open on purpose, so nothing can be proved about it:

* the last digits of a logarithm, a power, a sine, …, and of `ROUND(x, n)` and `TRUNC(x, n)` of a FLOAT64;
* where the documentation and the source differ (`LN(-inf)`), where two rows of a table contradict each other
  (`LOG(+inf, +inf)`), and the sign of a zero the table does not settle (`CSCH(-inf)`);
* a result that differs, by more than the sign of a zero, for the arguments 0.0 and -0.0: `IEEE_DIVIDE` by a zero, `ATAN2` of two zeros. A
  table never holds -0.0, and the rows of a table in the model can (`Core.Stored`), so a zero of the model may have the other sign in BigQuery.

An error is always `.argument`, also where the documentation speaks of an overflow.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 分かっている値がいくつかの引数に限られる、数の関数。 -/
inductive NumberFact where
  | greatest | least
  /-- `ROUND(x)` and `ROUND(x, n)`; the constructor after it has the rounding mode `ROUND_HALF_EVEN`, or the other one written out. -/
  | round
  | roundMode (even : Bool)
  | trunc
  | sqrt | cbrt | pow | exp | ln | log | log10
  | cos | cosh | acos | acosh | sin | sinh | asin | asinh | tan | tanh | atan | atanh | atan2
  | sec | sech | csc | csch | cot | coth
  /-- `IEEE_DIVIDE(x, y)`; last, so that the numbers of the others stay (`Partly.code`). -/
  | ieeeDivide
  deriving DecidableEq, Repr

namespace NumberFact

/-! ## GREATEST and LEAST -/

/-- 意味: `better` で比べて最もよい値。同じなら先のもの。 -/
def best (better : Datum → Datum → Bool) : Datum → List Datum → Datum
  | d, [] => d
  | d, e :: ds => best better (if better e d then e else d) ds

theorem best_mem {better : Datum → Datum → Bool} : ∀ {ds : List Datum} {d : Datum}, best better d ds ∈ d :: ds
  | [], _ => .head _
  | e :: ds, d => by
    unfold best
    have := best_mem (better := better) (ds := ds) (d := if better e d then e else d)
    split at this <;> rename_i h <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;>
      simp only [List.mem_cons] at this ⊢ <;> rcases this with h | h <;> simp [h]

/-- The best value of a list that is not empty. -/
def bestOf (better : Datum → Datum → Bool) : List Datum → Datum
  | [] => .json "null"
  | d :: ds => best better d ds

/-- NaN if there is one. Else the best value, if every value equal to it is the same value; two that `=` calls equal can differ
(0.0 and -0.0, one month and 30 days), and which of them the function gives is not documented.

意味: NaN があれば NaN。そうでなければ、最もよい値。ただし、それと等しくて同じではない値があれば、分からない。 -/
def extreme (better : Datum → Datum → Bool) (ds : List Datum) : Option (Option Datum) :=
  if ds.any (·.isNaN) then some (some (.float .nan))
  else if ds.all fun d => d == bestOf better ds || eqD d (bestOf better ds) != some true then some (some (bestOf better ds)) else none

/-- What is known when the value is open: it is one of the arguments, and as great as the best. -/
def extremeFact (better : Datum → Datum → Bool) (ds : List Datum) (d : Datum) : Bool :=
  ds.contains d && (d == bestOf better ds || eqD d (bestOf better ds) == some true)

def isGreater (a b : Datum) : Bool := ltD b a == some true
def isLess (a b : Datum) : Bool := ltD a b == some true

/-! ## ROUND and TRUNC -/

/-- 意味: `x / u` に最も近い整数の `u` 倍。ちょうど中間なら、偶数のほう。 -/
def halfEven (x u : Int) : Int :=
  if 2 * (x % u) < u ∨ (2 * (x % u) = u ∧ x / u % 2 = 0) then x / u * u else (x / u + 1) * u
def halfAway (x u : Int) : Int := roundDiv x u * u
def towardZero (x u : Int) : Int := x.tdiv u * u

/-- `x`, an integer in units of `10⁻ˢ`, brought to `n` digits after the point by `r`. A number has at most `whole` digits before the
point, so one more place gives 0 whatever `r` is.

意味: `10ˢ` 倍した整数で書いた数 `x` を、小数点以下 `n` 桁に丸めたもの。`whole` は、整数部の最大の桁数。 -/
def toPlaces (r : Int → Int → Int) (s whole : Nat) (x n : Int) : Int :=
  if s ≤ n then x else if n < -whole then 0 else r x (10 ^ (s - n).toNat)

def numericIn (x : Int) : Option Datum := if -numericMax ≤ x ∧ x ≤ numericMax then some (.numeric x) else none
def bignumericIn (x : Int) : Option Datum := if bignumericMin ≤ x ∧ x ≤ bignumericMax then some (.bignumeric x) else none

/-- NUMERIC and BIGNUMERIC to `n` places. -/
def places (r : Int → Int → Int) (n : Int) : Datum → Option (Option Datum)
  | .numeric x => some (numericIn (toPlaces r 9 29 x n))
  | .bignumeric x => some (bignumericIn (toPlaces r 38 39 x n))
  | _ => none

/-- FLOAT64: known for infinities, NaN and zero, and for whole numbers of places. -/
def floatPlaces (whole : Float.Model → Float.Model) (x : Float.Model) (n : Int) : Option (Option Datum) :=
  if n = 0 then some (some (.float (whole x))) else if !x.isFinite || x.beq (.ofInt 0) then some (some (.float x)) else none

/-! ## Functions of one FLOAT64 -/

private abbrev F := Float.Model
def zero : F := .ofInt 0
def one : F := .ofInt 1
def negInf : F := -.inf
/-- `a < b`, `a ≤ b` and `a = b` of FLOAT64; false for NaN. -/
def isNeg (x : F) : Bool := x.lt zero
def isZero (x : F) : Bool := x.beq zero

/-- 意味: FLOAT64 の引数 1 つに対して分かっている結果。エラーは「なし」。分かっていなければ、全体が「なし」。 -/
def atFloat : NumberFact → F → Option (Option F)
  -- the square root is rounded correctly (IEEE 754), also in `std::sqrt`; NaN: source
  | .sqrt, x => some (if x.isNaN then some .nan else if isNeg x then none else some x.sqrt)
  | .cbrt, x => if x.isNaN then some (some .nan) else if x.isInf || x == zero then some (some x) else none
  -- NaN: source
  | .exp, x => if x.isNaN then some (some .nan) else if isZero x then some (some one) else if x.isInf then some (some (if isNeg x then zero else x)) else none
  -- NaN: source. The logarithm of -inf is left open for LN and LOG
  | .ln, x | .log, x =>
    if x.isNaN then some (some .nan) else if x.isInf then (if isNeg x then none else some (some x))
    else if x.le zero then some none else if x.beq one then some (some zero) else none
  | .log10, x =>
    if x.isNaN then some (some .nan) else if x.isInf then some (some (if isNeg x then .nan else x))
    else if x.le zero then some none else none
  | .cos, x | .sin, x | .tan, x | .sec, x => if x.isFinite then none else some (some .nan)
  | .cot, x | .csc, x => if !x.isFinite then some (some .nan) else if isZero x then some none else none
  | .acos, x | .asin, x => if !x.isFinite then some (some .nan) else if one.lt x.abs then some none else none
  -- "outside of the range (-1, 1)" includes 1 and -1
  | .atanh, x => if !x.isFinite then some (some .nan) else if one.le x.abs then some none else none
  | .atan, x => if x.isNaN then some (some .nan) else none
  | .acosh, x => if x.isNaN then some (some .nan) else if x.isInf then some (some (if isNeg x then .nan else x)) else if x.lt one then some none else none
  | .sinh, x | .asinh, x => if x.isNaN then some (some .nan) else if x.isInf then some (some x) else none
  | .cosh, x => if x.isNaN then some (some .nan) else if x.isInf then some (some .inf) else none
  | .tanh, x => if x.isNaN then some (some .nan) else if x.isInf then some (some (if isNeg x then .ofInt (-1) else one)) else none
  | .coth, x => if x.isNaN then some (some .nan) else if x.isInf then some (some (if isNeg x then .ofInt (-1) else one)) else if isZero x then some none else none
  | .sech, x => if x.isNaN then some (some .nan) else if x.isInf then some (some zero) else none
  | .csch, x => if x.isNaN then some (some .nan) else if x.isInf then (if isNeg x then none else some (some zero)) else if isZero x then some none else none
  | _, _ => none

/-- 意味: `POW(x, y)` の、分かっている結果。 -/
def powAt (x y : F) : Option (Option F) :=
  if x.beq one || isZero y then some (some one)
  else if x.isNaN || y.isNaN then none
  else if y.isInf then some (some (if x.abs.beq one then one else if x.abs.lt one == isNeg y then .inf else zero))
  -- for -inf the sign of the result is not settled by the table
  else if x.isInf then (if isNeg x then none else some (some (if isNeg y then zero else .inf)))
  else if isZero x && isNeg y then some none
  else if isNeg x && !(truncFloat y).beq y then some none
  else none

/-- 意味: `LOG(x, y)` の、分かっている結果。 -/
def logAt (x y : F) : Option (Option F) :=
  if x.isNaN || y.isNaN then none
  else if x.isFinite && y.isFinite then (if x.le zero || y.le zero || y.beq one then some none else none)
  else if y.isFinite then
    (if y.le zero || y.beq one then none else some (some (if isNeg x then .nan else if y.lt one then negInf else .inf)))
  else if isNeg y || !zero.lt x || x.isInf then none
  else some (some .nan)

/-- For two zeros the signs matter: `atan2` of C gives π for (0.0, -0.0). The documentation has a row for 0.0 and 0.0, with the
result 0.0. It is not used: a 0.0 of the model may be a -0.0 in BigQuery (see the head of this file).

意味: `ATAN2(x, y)` の、分かっている結果。2 つの 0 については、決まっていないものとする。 -/
def atan2At (x y : F) : Option (Option F) :=
  if x.isNaN || y.isNaN then some (some .nan)
  else if x.isFinite && zero.lt x && y == .inf then some (some zero)
  else none

/-- By a zero, a number that is neither a zero nor NaN gives +inf or -inf by the sign of the zero. The sign is not used: a 0.0 of the model may
be a -0.0 in BigQuery (see the head of this file). What is known is that the result is infinite (`holds`). Elsewhere the quotient is
that of IEEE 754.

意味: `IEEE_DIVIDE(x, y)` の、分かっている結果。0 でも NaN でもない数を 0 で割った結果は、決まっていないものとする。 -/
def ieeeAt (x y : F) : Option (Option F) :=
  if isZero y && !(x.isNaN || isZero x) then none else some (some (x / y))

/-! ## What is known -/

def isLeZero : Datum → Bool
  | .numeric x | .bignumeric x => decide (x ≤ 0)
  | .float x => !zero.lt x
  | _ => false

def notNegative : Datum → Bool
  | .numeric x | .bignumeric x => decide (0 ≤ x)
  | .float x => x.isNaN || zero.le x
  | _ => true

/-- 意味: 分かっている結果。 -/
def val : NumberFact → List Datum → Option (Option Datum)
  | .greatest, ds => extreme isGreater ds
  | .least, ds => extreme isLess ds
  | .round, [.float x] => floatPlaces roundFloat x 0
  | .round, [.float x, .int n] => floatPlaces roundFloat x n
  | .round, [x] => places halfAway 0 x
  | .round, [x, .int n] => places halfAway n x
  | .roundMode false, [x, .int n] => places halfAway n x
  -- with digits before the point the source looks at a BIGNUMERIC without its fraction: open unless there is none
  | .roundMode true, [.bignumeric x, .int n] => if n < 0 ∧ x % bignumericOne ≠ 0 then none else places halfEven n (.bignumeric x)
  | .roundMode true, [x, .int n] => places halfEven n x
  | .trunc, [.float x] => floatPlaces truncFloat x 0
  | .trunc, [.float x, .int n] => floatPlaces truncFloat x n
  | .trunc, [.numeric x] => some (some (.numeric (toPlaces towardZero 9 29 x 0)))
  | .trunc, [.numeric x, .int n] => some (some (.numeric (toPlaces towardZero 9 29 x n)))
  | .trunc, [.bignumeric x] => some (some (.bignumeric (toPlaces towardZero 38 39 x 0)))
  | .trunc, [.bignumeric x, .int n] => some (some (.bignumeric (toPlaces towardZero 38 39 x n)))
  | .sqrt, [.numeric x] | .sqrt, [.bignumeric x] => if x < 0 then some none else none
  | .ln, [.numeric x] | .ln, [.bignumeric x] | .log, [.numeric x] | .log, [.bignumeric x] | .log10, [.numeric x] | .log10, [.bignumeric x] =>
    if x ≤ 0 then some none else none
  | .log, [.numeric x, .numeric y] => if x ≤ 0 ∨ y ≤ 0 ∨ y = numericOne then some none else none
  | .log, [.bignumeric x, .bignumeric y] => if x ≤ 0 ∨ y ≤ 0 ∨ y = bignumericOne then some none else none
  | .log, [.float x, .float y] => (logAt x y).map (·.map .float)
  | .pow, [.float x, .float y] => (powAt x y).map (·.map .float)
  | .atan2, [.float x, .float y] => (atan2At x y).map (·.map .float)
  | .ieeeDivide, [.float x, .float y] => (ieeeAt x y).map (·.map .float)
  | f, [.float x] => (atFloat f x).map (·.map .float)
  | _, _ => none

/-- `ATAN2` and `CBRT`: source; the others: "never fails", "doesn't fail", "never produces an error", "never overflows". -/
def total : NumberFact → Bool
  | .greatest | .least | .trunc | .cbrt | .cos | .sin | .tanh | .asinh | .atan | .atan2 | .sech | .ieeeDivide => true
  | _ => false

/-- `POW` of NUMERIC and BIGNUMERIC, `o` being one: the power exists and is at most 1, or at most (10⁹)³.

意味: `x` の `y` 乗があり、桁あふれしないことが、大きさだけから分かること。`o` は、その型での 1。 -/
def powFits (o x y : Int) : Bool :=
  decide ((0 ≤ x ∨ y % o = 0) ∧ ((o ≤ (x.natAbs : Int) ∧ y ≤ 0) ∨ ((x.natAbs : Int) ≤ o ∧ 0 ≤ y) ∨
    ((x.natAbs : Int) ≤ 10 ^ 9 * o ∧ 0 ≤ y ∧ y ≤ 3 * o)))

/-- 意味: 結果が分かっていない引数のうち、失敗しうるもの。対数と平方根と逆関数は、文書が挙げる引数のほかでは失敗しない。`ROUND`、`EXP`、`SINH`、`COSH`、`POW` は、
桁あふれしうる大きな引数でだけ失敗しうる（`POW` は、文書が挙げる引数でも）。`CSCH` と `COTH` は、0 に近い引数でだけ失敗しうる。`ROUND` は、小数点以下の桁数が 0 以上なら失敗しない。 -/
def fails : NumberFact → List Datum → Bool
  -- the result is at most |x| + 1/2 for 0 ≤ n, and 0 or at most 2 |x| for n < 0
  | .round, [.float x, .int n] => decide (n < 0) && !x.abs.le (.ofInt (10 ^ 100))
  | .sqrt, [x] => !notNegative x
  | .ln, [x] | .log, [x] | .log10, [x] => isLeZero x
  | .log, [.float x, .float y] => !(x.isFinite && y.isFinite && zero.lt x && zero.lt y && !y.beq one)
  -- the errors of the documentation are known (`val`); a base near 1 can make a BIGNUMERIC too large
  | .log, [.numeric _, .numeric _] => false
  | .log, [.bignumeric _, .bignumeric y] => decide (bignumericOne < 2 * y ∧ y < 2 * bignumericOne)
  | .pow, [.numeric x, .numeric y] => !powFits numericOne x y
  | .pow, [.bignumeric x, .bignumeric y] => !powFits bignumericOne x y
  | .pow, [.float x, .float y] => x.isFinite && y.isFinite &&
      !(one.le x.abs && y.le zero || x.abs.le one && zero.le y || x.abs.le (.ofInt (10 ^ 15)) && zero.le y && y.le (.ofInt 20))
  -- e^66 < 10^29, e^88 < 2^255 / 10^38, e^700 < 2^1023
  | .exp, [.numeric x] => decide (66 * numericOne < x)
  | .exp, [.bignumeric x] => decide (88 * bignumericOne < x)
  | .exp, [.float x] => !x.le (.ofInt 700)
  | .sinh, [.float x] => !x.abs.le (.ofInt 700)
  | .cosh, [.float x] => !x.abs.le (.ofInt 700)
  -- at most 1 / |x| and 1 + 1 / |x|
  | .csch, [.float x] | .coth, [.float x] => x.isFinite && !(Float.Model.ofScientific 1 (-100)).le x.abs
  | .acos, [.float x] | .asin, [.float x] => !x.abs.le one
  | .atanh, [.float x] => !x.abs.lt one
  | .acosh, [.float x] => !one.le x
  | _, _ => true

/-- 意味: 結果が分かっていない引数で、値について言えること。`GREATEST` は引数の 1 つ。平方根、指数関数、`ACOS`、`COSH`、`ACOSH`、`SECH` は負にならない（NaN はありうる）。負でない数の累乗も同じ。`IEEE_DIVIDE` は無限大（符号は決まっていない）。 -/
def holds : NumberFact → List Datum → Datum → Bool
  | .greatest, ds, d => extremeFact isGreater ds d
  | .least, ds, d => extremeFact isLess ds d
  | .sqrt, _, d | .exp, _, d | .acos, _, d | .cosh, _, d | .acosh, _, d | .sech, _, d => notNegative d
  | .pow, x :: _, d => !notNegative x || notNegative d
  | .ieeeDivide, _, .float z => z.isInf
  | _, _, _ => true

/-! ## Types -/

def rounded : List SqlType := [.numeric, .bignumeric, .float64]

/-- Types `GREATEST` takes here: those compared by `<`, without RANGE. -/
def ordered : List SqlType :=
  [.bool, .int64, .numeric, .bignumeric, .float64, .string, .bytes, .date, .time, .datetime, .timestamp, .interval]

def sig : NumberFact → List SqlType → Option SqlType
  | .greatest, t :: ts | .least, t :: ts => if t ∈ ordered ∧ ∀ x ∈ ts, x = t then some t else none
  | .round, [t] | .trunc, [t] | .sqrt, [t] | .exp, [t] | .ln, [t] | .log, [t] | .log10, [t] => if t ∈ rounded then some t else none
  | .round, [t, n] | .trunc, [t, n] => if n = .int64 ∧ t ∈ rounded then some t else none
  | .roundMode _, [t, n] => if n = .int64 ∧ (t = .numeric ∨ t = .bignumeric) then some t else none
  | .log, [t, n] | .pow, [t, n] => if n = t ∧ t ∈ rounded then some t else none
  | .atan2, [t, n] | .ieeeDivide, [t, n] => if n = t ∧ t = .float64 then some t else none
  | .atan2, _ | .ieeeDivide, _ | .pow, _ | .greatest, _ | .least, _ | .round, _ | .roundMode _, _ | .trunc, _ | .sqrt, _ | .exp, _ | .ln, _ | .log, _ | .log10, _ => none
  | _, [t] => if t = .float64 then some t else none
  | _, _ => none

def upTo4 (t : SqlType) : List (List SqlType) := [[t], [t, t], [t, t, t], [t, t, t, t]]

def forms : NumberFact → List (List SqlType)
  | .greatest | .least => ordered.flatMap upTo4
  | .round | .trunc => rounded.map (fun t => [t]) ++ rounded.map (fun t => [t, .int64])
  | .roundMode _ => [[.numeric, .int64], [.bignumeric, .int64]]
  | .sqrt | .exp | .ln | .log10 => rounded.map (fun t => [t])
  | .log => rounded.map (fun t => [t]) ++ rounded.map (fun t => [t, t])
  | .pow => rounded.map (fun t => [t, t])
  | .atan2 | .ieeeDivide => [[.float64, .float64]]
  | _ => [[.float64]]

def text : NumberFact → String
  | .greatest => "GREATEST" | .least => "LEAST" | .round => "ROUND" | .roundMode true => "ROUND (half to even)"
  | .roundMode false => "ROUND (half away from zero)" | .trunc => "TRUNC" | .sqrt => "SQRT" | .cbrt => "CBRT" | .pow => "POW"
  | .exp => "EXP" | .ln => "LN" | .log => "LOG" | .log10 => "LOG10" | .cos => "COS" | .cosh => "COSH" | .acos => "ACOS"
  | .acosh => "ACOSH" | .sin => "SIN" | .sinh => "SINH" | .asin => "ASIN" | .asinh => "ASINH" | .tan => "TAN" | .tanh => "TANH"
  | .atan => "ATAN" | .atanh => "ATANH" | .atan2 => "ATAN2" | .sec => "SEC" | .sech => "SECH" | .csc => "CSC" | .csch => "CSCH"
  | .cot => "COT" | .coth => "COTH" | .ieeeDivide => "IEEE_DIVIDE"

def headType : List Datum → SqlType
  | d :: _ => d.scalarType
  | [] => .bool

def spec (f : NumberFact) : Spec where
  text := f.text
  sig := f.sig
  forms := f.forms
  ret := headType
  val := f.val
  total := f.total
  fails := f.fails
  holds := f.holds
  sample ds := match f with
    | .greatest => bestOf isGreater ds
    | .least => bestOf isLess ds
    | .ieeeDivide => .float .inf
    | _ => (headType ds).someValue

/-! ## Proofs -/

theorem ordered_scalar {t : SqlType} {d : Datum} (h : d.HasType t) (ht : t ∈ ordered) : d.scalarType = t := by
  simp only [ordered, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.scalarType rfl nofun

theorem rounded_ordered {t : SqlType} (h : t ∈ rounded) : t ∈ ordered := by
  simp only [rounded, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem sig_all {f : NumberFact} (hf : f = .greatest ∨ f = .least) {ts : List SqlType} {u : SqlType} (h : f.sig ts = some u) :
    u ∈ ordered ∧ ∃ us, ts = u :: us ∧ ∀ x ∈ us, x = u := by
  match ts, h with
  | [], h => rcases hf with rfl | rfl <;> cases h
  | t :: ts, h =>
    have : f.sig (t :: ts) = if t ∈ ordered ∧ ∀ x ∈ ts, x = t then some t else none := by
      rcases hf with rfl | rfl <;> rcases ts with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
    rw [this] at h
    split at h <;> cases h
    rename_i h
    exact ⟨h.1, ts, rfl, h.2⟩

/-- The first type is that of the result, and it is an ordered one. -/
theorem sig_head {f : NumberFact} {ts : List SqlType} {u : SqlType} (h : f.sig ts = some u) : u ∈ ordered ∧ ∃ us, ts = u :: us := by
  unfold sig at h
  split at h <;> first | (cases h; done) | skip
  all_goals
    split at h <;> cases h
    rename_i h
    first
      | exact ⟨h.1, _, rfl⟩
      | exact ⟨rounded_ordered h, _, rfl⟩
      | exact ⟨rounded_ordered h.2, _, rfl⟩
      | (rcases h.2 with rfl | rfl <;> exact ⟨by decide, _, rfl⟩)
      | (obtain ⟨-, rfl⟩ := h; exact ⟨by decide, _, rfl⟩)
      | (subst h; exact ⟨by decide, _, rfl⟩)

theorem head_of {f : NumberFact} {ts : List SqlType} {u : SqlType} {ds : List Datum} (h : f.sig ts = some u) (ht : Row.Typed (ds.map some) ts) :
    ∃ d es, ds = d :: es ∧ d.HasType u ∧ headType ds = u := by
  obtain ⟨ho, us, rfl⟩ := sig_head h
  match ds, ht with
  | d :: es, ht => exact ⟨d, es, rfl, ht.1, ordered_scalar ht.1 ho⟩

theorem all_same : ∀ {ds : List Datum} {ts : List SqlType} {t : SqlType}, Row.Typed (ds.map some) ts → (∀ x ∈ ts, x = t) → ∀ d ∈ ds, d.HasType t
  | d :: ds, a :: ts, t, h, e, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [← e a (.head _)]; exact h.1
    · exact all_same h.2 (fun y hy => e y (.tail _ hy)) x hx

theorem bestOf_mem {b : Datum → Datum → Bool} {ds : List Datum} (h : ds ≠ []) : bestOf b ds ∈ ds := by
  cases ds with
  | nil => exact absurd rfl h
  | cons d ds => exact best_mem

theorem extreme_typed {b : Datum → Datum → Bool} {ds : List Datum} {t : SqlType} (hd : ∀ d ∈ ds, d.HasType t) (hn : ds ≠ []) :
    (∀ d, extreme b ds = some (some d) → d.HasType t) ∧ extreme b ds ≠ some none := by
  unfold extreme
  split
  · rename_i h
    refine ⟨fun d e => ?_, nofun⟩
    cases e
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    have := hd x hx
    cases x <;> simp only [Datum.isNaN, Bool.false_eq_true] at h
    cases t <;> simp only [Datum.HasType] at this
    trivial
  · split
    · exact ⟨fun d e => by cases e; exact hd _ (bestOf_mem hn), nofun⟩
    · exact ⟨nofun, nofun⟩

theorem towardZero_in (x u : Int) : min x 0 ≤ towardZero x u ∧ towardZero x u ≤ max x 0 := by
  have h : x.tdiv u * u + x.tmod u = x := Int.tdiv_mul_add_tmod x u
  unfold towardZero
  rcases Int.le_total 0 x with hx | hx
  · have h1 := Int.tmod_nonneg u hx
    have h2 : (x.tdiv u * u).natAbs ≤ x.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_tdiv]; exact Nat.div_mul_le_self ..
    have h3 : 0 ≤ x.tdiv u * u := by
      have := Int.tmod_def x u
      have h5 : (x.tmod u).natAbs ≤ x.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le ..
      omega
    omega
  · have h5 : (x.tmod u).natAbs ≤ x.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le ..
    have h1 : (-x).tmod u = -(x.tmod u) := Int.neg_tmod ..
    have h6 := Int.tmod_nonneg u (show 0 ≤ -x by omega)
    omega

theorem toPlaces_trunc {s w : Nat} {x n lo hi : Int} (h : lo ≤ x ∧ x ≤ hi) (h0 : lo ≤ 0 ∧ 0 ≤ hi) :
    lo ≤ toPlaces towardZero s w x n ∧ toPlaces towardZero s w x n ≤ hi := by
  unfold toPlaces
  split
  · exact h
  · split
    · exact h0
    · have := towardZero_in x (10 ^ ((s : Int) - n).toNat); omega

theorem places_typed {r : Int → Int → Int} {n : Int} {x d : Datum} {t : SqlType} (hx : x.HasType t) (h : places r n x = some (some d)) : d.HasType t := by
  cases x <;> simp only [places, reduceCtorEq, Option.some.injEq, numericIn, bignumericIn] at h <;> split at h <;> cases h <;>
    cases t <;> simp only [Datum.HasType] at hx ⊢ <;> assumption

theorem floatPlaces_typed {w : Float.Model → Float.Model} {x : Float.Model} {n : Int} {d : Datum} {t : SqlType} (hx : (Datum.float x).HasType t)
    (h : floatPlaces w x n = some (some d)) : d.HasType t := by
  cases t <;> simp only [Datum.HasType] at hx
  unfold floatPlaces at h
  (repeat' split at h) <;> cases h <;> trivial

theorem floatPlaces_total {w : Float.Model → Float.Model} {x : Float.Model} {n : Int} : floatPlaces w x n ≠ some none := by
  unfold floatPlaces; (repeat' split) <;> nofun

theorem map_float {o : Option (Option Float.Model)} {d : Datum} {x : Float.Model} {t : SqlType} (hx : (Datum.float x).HasType t)
    (h : o.map (·.map .float) = some (some d)) : d.HasType t := by
  cases t <;> simp only [Datum.HasType] at hx
  rcases o with _ | _ | y <;> cases h
  trivial

theorem map_float_none {o : Option (Option Float.Model)} (h : o.map (·.map Datum.float) = some none) : o = some none := by
  rcases o with _ | _ | y <;> cases h; rfl

theorem val_typed {f : NumberFact} {ts : List SqlType} {u : SqlType} {ds : List Datum} {d : Datum} (hs : f.sig ts = some u)
    (ht : Row.Typed (ds.map some) ts) (h : f.val ds = some (some d)) : d.HasType u := by
  obtain ⟨x, es, rfl, hx, -⟩ := head_of hs ht
  unfold val at h
  split at h
  case h_1 | h_2 =>
    unfold sig at hs
    split at hs <;> first | contradiction | skip
    all_goals
      split at hs <;> cases hs
      rename_i h'
      exact (extreme_typed (all_same ht (by simpa using h'.2)) nofun).1 _ h
  all_goals
    rename_i e
    first
      | (cases e; exact floatPlaces_typed hx h)
      | (cases e; exact places_typed hx h)
      | (cases e; exact map_float hx h)
      | (cases e; split at h <;> first | (cases h; done) | exact places_typed hx h)
      | (cases e; cases h; cases u <;> simp only [Datum.HasType] at hx ⊢; exact toPlaces_trunc hx (by decide))
      | (cases h; done)

theorem val_total {f : NumberFact} {ts : List SqlType} {u : SqlType} {ds : List Datum} (hs : f.sig ts = some u)
    (ht : Row.Typed (ds.map some) ts) (hf : f.total = true) : f.val ds ≠ some none := by
  obtain ⟨x, es, rfl, hx, -⟩ := head_of hs ht
  intro h
  cases f <;> cases hf
  case greatest | least =>
    obtain ⟨-, us, rfl, h'⟩ := sig_all (by simp) hs
    exact (extreme_typed (all_same ht (fun x hx => (List.mem_cons.1 hx).elim id (h' x))) nofun).2 h
  case trunc =>
    unfold val at h
    split at h <;> first | contradiction | exact floatPlaces_total h | (cases h; done) | skip
    all_goals (have := map_float_none h; cases this)
  all_goals
    unfold val at h
    split at h <;> first | contradiction | (cases h; done) | skip
    all_goals
      have := map_float_none h
      simp only [atFloat, atan2At, ieeeAt] at this
      (repeat' split at this) <;> cases this

theorem someValue_notNegative (t : SqlType) : notNegative t.someValue = true := by cases t <;> first | rfl | decide

theorem spec_ok (f : NumberFact) : f.spec.Ok where
  forms {ts u short} hs _ := by
    simp only [spec] at hs ⊢
    by_cases hf : f = .greatest ∨ f = .least
    · obtain ⟨ho, us, rfl, h⟩ := sig_all hf hs
      have : f.forms = ordered.flatMap upTo4 := by rcases hf with rfl | rfl <;> rfl
      rw [this]
      refine List.mem_flatMap.2 ⟨_, ho, ?_⟩
      match us, h, short with
      | [], _, _ => simp [upTo4]
      | [a], h, _ => simp_all [upTo4]
      | [a, b], h, _ => simp_all [upTo4]
      | [a, b, c], h, _ => simp_all [upTo4]
      | _ :: _ :: _ :: _ :: _, _, hl => simp only [List.length_cons] at hl; omega
    · unfold sig at hs
      split at hs <;> first | (exact absurd (.inl rfl) hf) | (exact absurd (.inr rfl) hf) | (cases hs; done) | skip
      all_goals
        split at hs <;> cases hs
        rename_i h
        first
          | (subst h; cases f <;> first | contradiction | simp [forms]; done)
          | (obtain ⟨rfl, rfl⟩ := h; simp [forms]; done)
          | (obtain ⟨rfl, rfl | rfl⟩ := h <;> simp [forms]; done)
          | (simp only [rounded, List.mem_cons, List.not_mem_nil, or_false] at h
             rcases h with rfl | rfl | rfl <;> simp [forms, rounded]; done)
          | (simp only [rounded, List.mem_cons, List.not_mem_nil, or_false] at h
             obtain ⟨rfl, h⟩ := h; rcases h with rfl | rfl | rfl <;> simp [forms, rounded]; done)
  ret hs ht := by obtain ⟨_, _, _, _, h⟩ := head_of hs ht; exact h
  typed hs ht h := val_typed hs ht h
  totals hs ht hf := val_total hs ht hf
  sample {ts u ds} hs ht := by
    obtain ⟨x, es, rfl, hx, hu⟩ := head_of hs ht
    cases f
    case greatest | least =>
      obtain ⟨-, us, rfl, h'⟩ := sig_all (by simp) hs
      refine ⟨all_same ht (fun x hx => (List.mem_cons.1 hx).elim id (h' x)) _ (bestOf_mem nofun), ?_⟩
      simp only [spec]
      simp only [holds, extremeFact, beq_self_eq_true, Bool.true_or, Bool.and_true, List.contains_eq_mem, decide_eq_true_eq]
      exact bestOf_mem nofun
    case ieeeDivide =>
      have hu' : u = .float64 := by
        have hs' : NumberFact.sig .ieeeDivide ts = some u := hs
        match ts, hs' with
        | [t, n], hs' =>
          simp only [sig, Option.ite_none_right_eq_some, Option.some.injEq] at hs'
          obtain ⟨⟨-, h1⟩, h2⟩ := hs'
          exact h2.symm.trans h1
        | [], hs' | [_], hs' | _ :: _ :: _ :: _, hs' => cases hs'
      subst hu'
      refine ⟨by simp only [spec, Datum.HasType], ?_⟩
      show Float.Model.isInf .inf = true
      decide +kernel
    all_goals
      simp only [spec]
      rw [hu]
      refine ⟨SqlType.someValue_hasType u, ?_⟩
      simp only [holds, someValue_notNegative, Bool.or_true]

end NumberFact

instance : Partly NumberFact where
  entry f := f.spec.entry
  -- "Floating point values are approximations" (page "Data types"); for CBRT(27) it shows 3.0000000000000004 where BigQuery was seen to give 3.0
  rests
    | .greatest | .least | .ieeeDivide => []
    | .round | .roundMode _ | .trunc => .when (Datum.anyHolds (·.isFloat)) [.engine]
    | _ => .always [.engine]
  code
    | .roundMode e => [3, e.toNat]
    | f => [f.ctorIdx]
  ctor
    | .roundMode e => .mk "roundMode" [.mk (if e then "true" else "false") []]
    | f => .mk (match f with
      | .greatest => "greatest" | .least => "least" | .round => "round" | .roundMode _ => "roundMode" | .trunc => "trunc" | .sqrt => "sqrt" | .cbrt => "cbrt"
      | .pow => "pow" | .exp => "exp" | .ln => "ln" | .log => "log" | .log10 => "log10" | .cos => "cos" | .cosh => "cosh" | .acos => "acos"
      | .acosh => "acosh" | .sin => "sin" | .sinh => "sinh" | .asin => "asin" | .asinh => "asinh" | .tan => "tan" | .tanh => "tanh" | .atan => "atan"
      | .atanh => "atanh" | .atan2 => "atan2" | .sec => "sec" | .sech => "sech" | .csc => "csc" | .csch => "csch" | .cot => "cot" | .coth => "coth"
      | .ieeeDivide => "ieeeDivide") []
  all := [.greatest, .least, .round, .roundMode true, .roundMode false, .trunc, .sqrt, .cbrt, .pow, .exp, .ln, .log, .log10, .cos, .cosh, .acos, .acosh,
    .sin, .sinh, .asin, .asinh, .tan, .tanh, .atan, .atanh, .atan2, .sec, .sech, .csc, .csch, .cot, .coth, .ieeeDivide]
  code_inj {f g} h := by
    cases f <;> cases g <;> first | rfl | (revert h; decide) | (rename_i a b; cases a <;> cases b <;> first | rfl | (revert h; decide)) |
      (rename_i a; cases a <;> (revert h; decide))
  ok f := f.spec_ok.entry

/-! ## Values the documentation gives -/

section Examples
open NumberFact

private def fl (m : Int) (tenths : Nat := 0) : Datum :=
  .float (if m < 0 then -(Float.Model.ofScientific m.natAbs (-tenths)) else Float.Model.ofScientific m.natAbs (-tenths))
private def num (m : Int) (places : Nat := 0) : Datum := .numeric (m * 10 ^ (9 - places))

example : val .greatest [.int 3, .int 5, .int 1] = some (some (.int 5)) ∧ val .least [.int 3, .int 5, .int 1] = some (some (.int 1)) := ⟨rfl, rfl⟩
-- 0.0 and -0.0 are equal and not the same: which one GREATEST gives is left open; NaN beside any number gives NaN
example : val .greatest [fl 0, .float (-Float.Model.ofInt 0)] = none ∧ val .greatest [fl 1, .float .nan] = some (some (.float .nan)) := by decide
example : val .round [fl 23 1] = some (some (fl 2)) ∧ val .round [fl 25 1] = some (some (fl 3)) ∧ val .round [fl (-25) 1] = some (some (fl (-3))) ∧
    val .round [.float .inf] = some (some (.float .inf)) ∧ val .trunc [fl (-28) 1] = some (some (fl (-2))) := by decide
example : val .round [num 1235 3, .int 2] = some (some (num 124 2)) ∧ val .round [num 1237 1, .int (-1)] = some (some (num 120)) ∧
    val .round [.numeric numericMax, .int 0] = some none ∧ val .trunc [.numeric numericMax, .int 0] = some (some (.numeric (numericMax - 999999999))) := by decide
example : val (.roundMode true) [num 225 2, .int 1] = some (some (num 22 1)) ∧ val (.roundMode true) [num 235 2, .int 1] = some (some (num 24 1)) ∧
    val (.roundMode true) [num 2251 3, .int 1] = some (some (num 23 1)) ∧ val (.roundMode true) [num (-25) 1, .int 0] = some (some (num (-2))) ∧
    val (.roundMode false) [num 25 1, .int 0] = some (some (num 3)) ∧ val (.roundMode false) [num (-25) 1, .int 0] = some (some (num (-3))) := by decide
example : val .sqrt [fl 25] = some (some (fl 5)) ∧ val .sqrt [fl (-1)] = some none := by decide +kernel
example : val .exp [fl 0] = some (some (fl 1)) ∧
    val .ln [fl 1] = some (some (fl 0)) ∧ val .ln [fl 0] = some none ∧ val .ln [fl 2] = none := by decide
example : val .pow [fl 1, .float .nan] = some (some (fl 1)) ∧ val .pow [.float .nan, fl 0] = some (some (fl 1)) ∧
    val .pow [fl (-1), .float .inf] = some (some (fl 1)) ∧ val .pow [fl 5 1, .float (-.inf)] = some (some (.float .inf)) ∧
    val .pow [fl 2, .float (-.inf)] = some (some (fl 0)) ∧ val .pow [fl 5 1, .float .inf] = some (some (fl 0)) ∧
    val .pow [.float .inf, fl (-2)] = some (some (fl 0)) ∧ val .pow [fl (-2), fl 5 1] = some none ∧ val .pow [fl 0, fl (-1)] = some none ∧
    val .pow [fl (-2), fl 2] = none := by decide
example : val .log [.float .inf, fl 5 1] = some (some (.float (-.inf))) ∧ val .log [.float .inf, fl 2] = some (some (.float .inf)) ∧
    val .log [.float (-.inf), fl 2] = some (some (.float .nan)) ∧ val .log [fl 2, .float .inf] = some (some (.float .nan)) ∧
    val .log [fl 2, fl 1] = some none ∧ val .log [fl 100, fl 10] = none := by decide
-- arguments whose value is open, and whether the function may fail there
example : fails .round [fl 2675 3, .int 2] = false ∧ fails .round [fl 1237 1, .int (-1)] = false ∧ fails .pow [fl 10, fl 2] = false ∧
    fails .pow [fl 10, fl 400] = true ∧ fails .pow [num 2, num (-1)] = false ∧ fails .pow [num 10, num 29] = true ∧
    fails .pow [num (-2), num 5 1] = true ∧ fails .pow [num 0, num (-1)] = true ∧ fails .log [num 100, num 10] = false ∧
    fails .csch [.float (-.inf)] = false ∧ fails .csch [fl (-1)] = false ∧ fails .coth [fl 5 1] = false ∧ fails .csch [fl 0] = true := by decide +kernel
example : val .tanh [.float (-.inf)] = some (some (fl (-1))) ∧ val .acos [fl 2] = some none ∧ val .acos [.float .inf] = some (some (.float .nan)) ∧
    val .acosh [fl 5 1] = some none ∧ val .cot [fl 0] = some none ∧ val .sin [.float .inf] = some (some (.float .nan)) := by decide
example : val .atan2 [fl 0, fl 0] = none ∧ val .atan2 [fl 0, .float (-Float.Model.ofInt 0)] = none ∧
    val .atan2 [fl 1, .float .inf] = some (some (fl 0)) := by decide +kernel
-- by a zero of either sign: open, but infinite; every other quotient is known
example : val .ieeeDivide [fl 1, fl 0] = none ∧ val .ieeeDivide [fl 1, .float (-Float.Model.ofInt 0)] = none ∧
    val .ieeeDivide [.float .inf, fl 0] = none ∧ val .ieeeDivide [fl 0, fl 0] = some (some (.float .nan)) ∧
    val .ieeeDivide [.float .nan, fl 0] = some (some (.float .nan)) ∧ val .ieeeDivide [fl 6, fl 2] = some (some (fl 3)) ∧
    holds .ieeeDivide [fl 1, fl 0] (.float (-.inf)) = true ∧ holds .ieeeDivide [fl 1, fl 0] (fl 1) = false := by decide +kernel

end Examples

end Flowtract.GoogleSql.Core
