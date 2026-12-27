/-!
# Flowtract.GoogleSql.Core.Value — types, values, rows, tables and errors of the core

The core (`Flowtract.GoogleSql.Core`) is the relational model of GoogleSQL.

* `SqlType` — every data type of BigQuery: BOOL, INT64, NUMERIC, BIGNUMERIC, FLOAT64, STRING, BYTES,
  DATE, TIME, DATETIME, TIMESTAMP, INTERVAL, JSON, GEOGRAPHY, RANGE, ARRAY, STRUCT. Three things are
  different: that a value can be written down (all of these), that a function takes or gives it
  (`Core.Fn`), and that something is known about that function.
* `Value := Option Datum`; `none` is NULL and belongs to every type.
* `Row`, `Table` — positional; a table is a bag, its order is never observable.
* `Err` — the kinds of error. `Err.size` is told apart: a number of rows or characters that
  does not fit INT64. It is what the environment premises exclude (`Core.Premise`), and
  nothing else is.

Type parameters (`STRING(10)`, `NUMERIC(10, 2)`) are no part of a type: they matter where a value is
converted or written. Not covered: collation; the types the analyzer knows and BigQuery does not offer.
-/

namespace Flowtract.GoogleSql.Core

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def InInt64 (x : Int) : Prop := int64Min ≤ x ∧ x ≤ int64Max

instance (x : Int) : Decidable (InInt64 x) := by unfold InInt64; infer_instance

/-- The range of DATE, in days since 1970-01-01: 0001-01-01 to 9999-12-31. -/
def dateMin : Int := -719162
def dateMax : Int := 2932896

/-- The range of TIMESTAMP, in microseconds since 1970-01-01 00:00:00 UTC:
0001-01-01 00:00:00 to 9999-12-31 23:59:59.999999. -/
def timestampMin : Int := dateMin * 86400000000
def timestampMax : Int := (dateMax + 1) * 86400000000 - 1

/-- One day in microseconds. -/
def dayMicros : Int := 86400000000
/-- 意味: 1 日のナノ秒の数。INTERVAL の時刻の部分は、ナノ秒で数える。 -/
def dayNanos : Int := 86400000000000

/-- The largest NUMERIC, in units of 10⁻⁹: 38 digits, 9 of them after the point. The smallest is its negative. -/
def numericMax : Int := 99999999999999999999999999999999999999

/-- The range of BIGNUMERIC, in units of 10⁻³⁸: a number of 256 bits. -/
def bignumericMin : Int := -57896044618658097711785492504343953926634992332820282019728792003956564819968
def bignumericMax : Int := 57896044618658097711785492504343953926634992332820282019728792003956564819967

/-- What a RANGE is a range of.

意味: RANGE の両端の型。DATE、DATETIME、TIMESTAMP のどれか。 -/
inductive RangeOf where
  | date
  | datetime
  | timestamp
  deriving DecidableEq, Repr

def RangeOf.text : RangeOf → String
  | .date => "DATE"
  | .datetime => "DATETIME"
  | .timestamp => "TIMESTAMP"

/-- 意味: 両端の型の、表せる最小の値と最大の値。 -/
def RangeOf.min : RangeOf → Int
  | .date => dateMin
  | _ => timestampMin
def RangeOf.max : RangeOf → Int
  | .date => dateMax
  | _ => timestampMax

/-- 意味: SQL の値の型。BigQuery のデータ型のすべて。STRUCT は、欄の名前と型を順に並べたもの。

例: 列 `amount` の型 INT64、`ARRAY<STRUCT<label STRING, prob FLOAT64>>`。 -/
inductive SqlType where
  | bool
  | int64
  | float64
  | string
  | date
  | timestamp
  | json
  | numeric
  | bignumeric
  | bytes
  | time
  | datetime
  | interval
  | geography
  | range (of : RangeOf)
  | array (elem : SqlType)
  | struct (fields : List (String × SqlType))

/- Written out: the derived `Repr` of a nested inductive is an opaque constant. -/
mutual
def SqlType.text : SqlType → String
  | .bool => "BOOL"
  | .int64 => "INT64"
  | .float64 => "FLOAT64"
  | .string => "STRING"
  | .date => "DATE"
  | .timestamp => "TIMESTAMP"
  | .json => "JSON"
  | .numeric => "NUMERIC"
  | .bignumeric => "BIGNUMERIC"
  | .bytes => "BYTES"
  | .time => "TIME"
  | .datetime => "DATETIME"
  | .interval => "INTERVAL"
  | .geography => "GEOGRAPHY"
  | .range r => "RANGE<" ++ r.text ++ ">"
  | .array a => "ARRAY<" ++ a.text ++ ">"
  | .struct fs => "STRUCT<" ++ SqlType.textFields fs ++ ">"
def SqlType.textField : String × SqlType → String
  | (n, t) => n ++ " " ++ t.text
def SqlType.textFields : List (String × SqlType) → String
  | [] => ""
  | [f] => SqlType.textField f
  | f :: g :: fs => SqlType.textField f ++ ", " ++ SqlType.textFields (g :: fs)
end

instance : Repr SqlType := ⟨fun t _ => t.text⟩

mutual
def SqlType.beq : SqlType → SqlType → Bool
  | .bool, .bool | .int64, .int64 | .float64, .float64 | .string, .string | .date, .date
  | .timestamp, .timestamp | .json, .json | .numeric, .numeric | .bignumeric, .bignumeric | .bytes, .bytes | .time, .time
  | .datetime, .datetime | .interval, .interval | .geography, .geography => true
  | .range a, .range b => decide (a = b)
  | .array a, .array b => a.beq b
  | .struct as, .struct bs => SqlType.beqFields as bs
  | _, _ => false
def SqlType.beqField : String × SqlType → String × SqlType → Bool
  | (n, a), (m, b) => n == m && a.beq b
def SqlType.beqFields : List (String × SqlType) → List (String × SqlType) → Bool
  | [], [] => true
  | a :: as, b :: bs => SqlType.beqField a b && SqlType.beqFields as bs
  | _, _ => false
end

mutual
theorem SqlType.beq_iff : ∀ a b : SqlType, a.beq b = true ↔ a = b
  | .array a, b => by cases b <;> simp [SqlType.beq, SqlType.beq_iff a]
  | .struct as, b => by cases b <;> simp [SqlType.beq, SqlType.beqFields_iff as]
  | .bool, b | .int64, b | .float64, b | .string, b | .date, b | .timestamp, b | .json, b | .numeric, b | .bignumeric, b
  | .bytes, b | .time, b | .datetime, b | .interval, b | .geography, b | .range _, b => by
    cases b <;> simp [SqlType.beq]
theorem SqlType.beqField_iff : ∀ a b : String × SqlType, SqlType.beqField a b = true ↔ a = b
  | (n, a), (m, b) => by simp [SqlType.beqField, SqlType.beq_iff a]
theorem SqlType.beqFields_iff : ∀ as bs : List (String × SqlType), SqlType.beqFields as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [SqlType.beqFields]
  | a :: as, bs => by cases bs <;> simp [SqlType.beqFields, SqlType.beqField_iff a, SqlType.beqFields_iff as]
end

instance : DecidableEq SqlType := fun a b => decidable_of_iff _ (SqlType.beq_iff a b)

/-- A non-NULL value. NULL belongs to every type, so the elements of an array and the fields
of a struct are optional.

* `float`: a double of IEEE 754 (`Float.Model` of Lean, which the kernel computes); every NaN
  is one value, and `0` and `-0` are two values that compare as equal;
* `date`: days since 1970-01-01; `timestamp`: microseconds since 1970-01-01 00:00:00 UTC;
* `json`: the text of the value;
* `numeric`, `bignumeric`: the number times 10⁹, and times 10³⁸: both types are exact;
* `bytes`: the bytes; `time`: microseconds since midnight; `datetime`: microseconds from 1970-01-01 00:00:00 to the
  date and time, on the calendar and in no time zone;
* `interval`: months, days and nanoseconds, which are three numbers of their own (a month has no fixed number of days). BigQuery keeps nine digits after the point of a
  second (observed; its reference names six and says nothing of a stored value; the GoogleSQL reference says nanoseconds);
* `geography`: a text that stands for the value. Nothing is known about it: two texts may stand for the same points;
* `range`: the first point in it and the first point after it; none where it has no bound.

意味: NULL でない SQL の値1つ。配列の要素と STRUCT の欄は NULL でありうる。JSON と GEOGRAPHY は、値を表す文字の並びとして
持つだけである。NUMERIC と BIGNUMERIC は、10⁹ 倍、10³⁸ 倍した整数で正確に持つ。INTERVAL は、月、日、ナノ秒の 3 つの数。
RANGE は、始まり（含む）と終わり（含まない）で、端が無ければ「なし」。

例: 整数 `120`、`["a", NULL]` という配列、1970-01-02 を表す日付（1 日目）。 -/
inductive Datum where
  | bool (b : Bool)
  | int (i : Int)
  | float (x : Float.Model)
  | str (s : String)
  | date (day : Int)
  | timestamp (us : Int)
  | json (text : String)
  | numeric (units : Int)
  | bignumeric (units : Int)
  | bytes (bs : List UInt8)
  | time (us : Int)
  | datetime (us : Int)
  | interval (months days ns : Int)
  | geography (text : String)
  | range (start stop : Option Int)
  | arr (xs : List (Option Datum))
  | struct (xs : List (Option Datum))

mutual
def Datum.beq : Datum → Datum → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => decide (a = b)
  | .float a, .float b => decide (a = b)
  | .str a, .str b => decide (a = b)
  | .date a, .date b => decide (a = b)
  | .timestamp a, .timestamp b => decide (a = b)
  | .json a, .json b => decide (a = b)
  | .numeric a, .numeric b => decide (a = b)
  | .bignumeric a, .bignumeric b => decide (a = b)
  | .bytes a, .bytes b => decide (a = b)
  | .time a, .time b => decide (a = b)
  | .datetime a, .datetime b => decide (a = b)
  | .interval m d u, .interval m' d' u' => decide (m = m') && decide (d = d') && decide (u = u')
  | .geography a, .geography b => decide (a = b)
  | .range a b, .range a' b' => decide (a = a') && decide (b = b')
  | .arr as, .arr bs => Datum.beqAll as bs
  | .struct as, .struct bs => Datum.beqAll as bs
  | _, _ => false
def Datum.beqOpt : Option Datum → Option Datum → Bool
  | none, none => true
  | some a, some b => a.beq b
  | _, _ => false
def Datum.beqAll : List (Option Datum) → List (Option Datum) → Bool
  | [], [] => true
  | a :: as, b :: bs => Datum.beqOpt a b && Datum.beqAll as bs
  | _, _ => false
end

mutual
theorem Datum.beq_iff : ∀ a b : Datum, a.beq b = true ↔ a = b
  | .arr as, b => by cases b <;> simp [Datum.beq, Datum.beqAll_iff as]
  | .struct as, b => by cases b <;> simp [Datum.beq, Datum.beqAll_iff as]
  | .bool _, b | .int _, b | .float _, b | .str _, b | .date _, b | .timestamp _, b | .json _, b | .numeric _, b | .bignumeric _, b
  | .bytes _, b | .time _, b | .datetime _, b | .interval .., b | .geography _, b | .range .., b => by
    cases b <;> simp [Datum.beq, and_assoc]
theorem Datum.beqOpt_iff : ∀ a b : Option Datum, Datum.beqOpt a b = true ↔ a = b
  | none, b => by cases b <;> simp [Datum.beqOpt]
  | some a, b => by cases b <;> simp [Datum.beqOpt, Datum.beq_iff a]
theorem Datum.beqAll_iff : ∀ as bs : List (Option Datum), Datum.beqAll as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Datum.beqAll]
  | a :: as, bs => by cases bs <;> simp [Datum.beqAll, Datum.beqOpt_iff a, Datum.beqAll_iff as]
end

instance : DecidableEq Datum := fun a b => decidable_of_iff _ (Datum.beq_iff a b)

mutual
def Datum.repr : Datum → Std.Format
  | .bool b => f!"Datum.bool {b}"
  | .int i => f!"Datum.int ({i})"
  | .float x => f!"Datum.float (.ofBits {x.toBits})"
  | .str s => f!"Datum.str {s.quote}"
  | .date d => f!"Datum.date ({d})"
  | .timestamp t => f!"Datum.timestamp ({t})"
  | .json s => f!"Datum.json {s.quote}"
  | .numeric n => f!"Datum.numeric ({n})"
  | .bignumeric n => f!"Datum.bignumeric ({n})"
  | .bytes bs => f!"Datum.bytes {bs.map (·.toNat)}"
  | .time t => f!"Datum.time ({t})"
  | .datetime t => f!"Datum.datetime ({t})"
  | .interval m d u => f!"Datum.interval ({m}) ({d}) ({u})"
  | .geography s => f!"Datum.geography {s.quote}"
  | .range a b => f!"Datum.range ({reprPrec a 0}) ({reprPrec b 0})"
  | .arr xs => f!"Datum.arr [{Std.Format.joinSep (Datum.reprAll xs) ", "}]"
  | .struct xs => f!"Datum.struct [{Std.Format.joinSep (Datum.reprAll xs) ", "}]"
def Datum.reprOpt : Option Datum → Std.Format
  | none => "none"
  | some d => f!"some ({d.repr})"
def Datum.reprAll : List (Option Datum) → List Std.Format
  | [] => []
  | x :: xs => Datum.reprOpt x :: Datum.reprAll xs
end

instance : Repr Datum := ⟨fun d _ => d.repr⟩

/-- `none` = NULL.

意味: SQL の値1つ。NULL か、NULL でない値。

例: 整数 `120`、真偽値 TRUE、文字列 `"a"`、NULL。 -/
abbrev Value := Option Datum

def Value.null : Value := none
def Value.int (i : Int) : Value := some (.int i)
def Value.bool (b : Bool) : Value := some (.bool b)
def Value.str (s : String) : Value := some (.str s)

/-- 意味: RANGE の端の値が、その型の表せる範囲にあり、始まりが終わりより前であること。端が無ければ、その向きに限りが無い。 -/
def RangeOf.Holds (r : RangeOf) (start stop : Option Int) : Prop :=
  (∀ a, start = some a → r.min ≤ a ∧ a ≤ r.max) ∧ (∀ b, stop = some b → r.min ≤ b ∧ b ≤ r.max) ∧
    ∀ a, start = some a → ∀ b, stop = some b → a < b

/-- Written case by case, so that the kernel computes it. -/
instance (r : RangeOf) : ∀ a b : Option Int, Decidable (r.Holds a b)
  | none, none => .isTrue (by simp [RangeOf.Holds])
  | some a, none => decidable_of_iff (r.min ≤ a ∧ a ≤ r.max) (by simp [RangeOf.Holds])
  | none, some b => decidable_of_iff (r.min ≤ b ∧ b ≤ r.max) (by simp [RangeOf.Holds])
  | some a, some b => decidable_of_iff ((r.min ≤ a ∧ a ≤ r.max) ∧ (r.min ≤ b ∧ b ≤ r.max) ∧ a < b) (by simp [RangeOf.Holds])

mutual
/-- 意味: NULL でない値が型を持つこと。数、日付、時刻は、型の表せる範囲にあることも含む。配列はどの要素も、
STRUCT はどの欄も（個数も合わせて）、NULL か、その型の値である。配列の長さは INT64 に収まる。 -/
def Datum.HasType : Datum → SqlType → Prop
  | .bool _, .bool => True
  | .int i, .int64 => InInt64 i
  | .float _, .float64 => True
  | .str _, .string => True
  | .date d, .date => dateMin ≤ d ∧ d ≤ dateMax
  | .timestamp t, .timestamp => timestampMin ≤ t ∧ t ≤ timestampMax
  | .json _, .json => True
  | .numeric n, .numeric => -numericMax ≤ n ∧ n ≤ numericMax
  | .bignumeric n, .bignumeric => bignumericMin ≤ n ∧ n ≤ bignumericMax
  | .bytes _, .bytes => True
  | .time t, .time => 0 ≤ t ∧ t < dayMicros
  | .datetime t, .datetime => timestampMin ≤ t ∧ t ≤ timestampMax
  | .interval m d u, .interval => (-120000 ≤ m ∧ m ≤ 120000) ∧ (-3660000 ≤ d ∧ d ≤ 3660000) ∧
      -316224000000000000000 ≤ u ∧ u ≤ 316224000000000000000
  | .geography _, .geography => True
  | .range a b, .range r => r.Holds a b
  | .arr xs, .array t => InInt64 xs.length ∧ Datum.AllHaveType xs t
  | .struct xs, .struct fs => Datum.FieldsHaveType xs (fs.map (·.2))
  | _, _ => False
def Datum.OptHasType : Option Datum → SqlType → Prop
  | none, _ => True
  | some d, t => d.HasType t
def Datum.AllHaveType : List (Option Datum) → SqlType → Prop
  | [], _ => True
  | x :: xs, t => Datum.OptHasType x t ∧ Datum.AllHaveType xs t
def Datum.FieldsHaveType : List (Option Datum) → List SqlType → Prop
  | [], [] => True
  | x :: xs, t :: ts => Datum.OptHasType x t ∧ Datum.FieldsHaveType xs ts
  | _, _ => False
end

mutual
def Datum.decHasType : ∀ (d : Datum) (t : SqlType), Decidable (d.HasType t)
  | .arr xs, .array t => by unfold Datum.HasType; exact @instDecidableAnd _ _ _ (Datum.decAllHaveType xs t)
  | .struct xs, .struct fs => by unfold Datum.HasType; exact Datum.decFieldsHaveType xs _
  | .bool _, t | .int _, t | .float _, t | .str _, t | .date _, t | .timestamp _, t | .json _, t | .numeric _, t | .bignumeric _, t
  | .bytes _, t | .time _, t | .datetime _, t | .interval .., t | .geography _, t | .range .., t => by
    cases t <;> unfold Datum.HasType <;> infer_instance
  | .arr _, .bool | .arr _, .int64 | .arr _, .float64 | .arr _, .string | .arr _, .date | .arr _, .timestamp
  | .arr _, .json | .arr _, .struct _ | .struct _, .bool | .struct _, .int64 | .struct _, .float64
  | .struct _, .string | .struct _, .date | .struct _, .timestamp | .struct _, .json | .struct _, .array _
  | .arr _, .numeric | .arr _, .bignumeric | .arr _, .bytes | .arr _, .time | .arr _, .datetime | .arr _, .interval
  | .arr _, .geography | .arr _, .range _ | .struct _, .numeric | .struct _, .bignumeric | .struct _, .bytes | .struct _, .time
  | .struct _, .datetime | .struct _, .interval | .struct _, .geography | .struct _, .range _ =>
    .isFalse (by unfold Datum.HasType; exact id)
def Datum.decOptHasType : ∀ (d : Option Datum) (t : SqlType), Decidable (Datum.OptHasType d t)
  | none, _ => .isTrue trivial
  | some d, t => Datum.decHasType d t
def Datum.decAllHaveType : ∀ (xs : List (Option Datum)) (t : SqlType), Decidable (Datum.AllHaveType xs t)
  | [], _ => .isTrue trivial
  | x :: xs, t => @instDecidableAnd _ _ (Datum.decOptHasType x t) (Datum.decAllHaveType xs t)
def Datum.decFieldsHaveType : ∀ (xs : List (Option Datum)) (ts : List SqlType),
    Decidable (Datum.FieldsHaveType xs ts)
  | [], [] => .isTrue trivial
  | x :: xs, t :: ts => @instDecidableAnd _ _ (Datum.decOptHasType x t) (Datum.decFieldsHaveType xs ts)
  | [], _ :: _ | _ :: _, [] => .isFalse id
end

instance (d : Datum) (t : SqlType) : Decidable (d.HasType t) := d.decHasType t

/-- NULL has every type; a non-NULL value has the type of its datum.

意味: 値が指定した型を持つこと。NULL はどの型にも属し、NULL でない値はその中身の型に属する（INT64 なら範囲内の整数）。

例: 整数 `120` は INT64 型を持つ。NULL は BOOL 型も INT64 型も持つ。 -/
def Value.HasType (v : Value) (t : SqlType) : Prop := ∀ d, v = some d → d.HasType t

instance (v : Value) (t : SqlType) : Decidable (v.HasType t) := by
  cases v with
  | none => exact isTrue (fun _ h => nomatch h)
  | some d =>
    exact decidable_of_iff (d.HasType t)
      ⟨fun h _ hd => Option.some.inj hd ▸ h, fun h => h d rfl⟩

theorem Value.null_hasType (t : SqlType) : Value.HasType none t := fun _ h => nomatch h

/-- 意味: テーブルの1行。列の値を位置の順に並べたもの。

例: （`120`、TRUE、NULL）という3列の行。 -/
abbrev Row := List Value

/-- A bag of rows.

意味: テーブルの内容。行の集まりで、同じ行が何度現れるかは区別するが、行の並び順は観測しない。

例: `orders` の内容として、行（`1`、`120`）が2つと行（`2`、`80`）が1つ。 -/
abbrev Table := List Row

/-- Bag equality: same rows with the same multiplicities. -/
def BagEq (a b : Table) : Prop := List.Perm a b

/-- What a number of the run counts that has to fit INT64.

意味: INT64 に収まることを環境の前提とする数の種類。COUNT の結果、ROW_NUMBER の結果、文字列や配列の長さ。 -/
inductive SizeKind where
  | count
  | rowNumber
  | length
  deriving DecidableEq, Repr

/-- Kinds of error.

意味: 式やクエリの評価で起こるエラーの種類。

例: INT64 の最大値に 1 を足したときの桁あふれ（`overflow`）、0 による除算（`divByZero`）、日付でない文字列の DATE への変換（`argument`）。 -/
inductive Err where
  | overflow
  | divByZero
  /-- OFFSET outside an array. -/
  | outOfRange
  /-- A value a function has no result for: a text that is no date, a negative length, a part of a date that does not exist. -/
  | argument
  /-- A scalar subquery with more than one row. -/
  | manyRows
  /-- The result of a statement has an array with a NULL element (`Row.write`). -/
  | nullElement
  /-- An external call has failed. -/
  | external
  /-- A recursive query has not ended within the number of iterations the documentation states (`iterationLimit`). -/
  | iterations
  /-- A size that does not fit INT64. -/
  | size (k : SizeKind)
  /-- The plan is not well formed (never in a run of a converted plan: `Closure.run_proper`). -/
  | unknownColumn
  | unknownTable
  | typeMismatch
  deriving DecidableEq, Repr

/-- **Is this no error of the SQL, but a fault of the plan?** A run of a typed plan has none (`Closure.run_proper`), and
every delivered plan is typed (`Verify.run_errors_of_sql`). An error of such a kind is never confirmed by a
counterexample (`Verify.Counterexample.WellFormed`).

意味: 実行計画の不備を表す種類（知らない列、知らないテーブル、型の不一致）であること。SQL の処理が起こすエラーではない。 -/
def Err.ofPlan : Err → Bool
  | .unknownColumn | .unknownTable | .typeMismatch => true
  | _ => false

def Value.isTrue : Value → Bool
  | some (.bool true) => true
  | _ => false

/-- BOOL or NULL. -/
def Value.isBoolish : Value → Bool
  | none | some (.bool _) => true
  | _ => false

theorem Value.isTrue_iff {v : Value} : v.isTrue = true ↔ v = some (.bool true) := by
  unfold Value.isTrue; split <;> simp_all

theorem Datum.optHasType_iff {v : Value} {t : SqlType} : Datum.OptHasType v t ↔ v.HasType t := by
  cases v with
  | none => simp [Datum.OptHasType, Value.HasType]
  | some d => simp [Datum.OptHasType, Value.HasType]

theorem Value.bool_cases {v : Value} (h : v.HasType .bool) : v = none ∨ ∃ b, v = some (.bool b) := by
  rcases v with _ | d
  · exact .inl rfl
  · have := h d rfl
    cases d <;> simp_all [Datum.HasType]

theorem Value.int_cases {v : Value} (h : v.HasType .int64) : v = none ∨ ∃ i, v = some (.int i) ∧ InInt64 i := by
  rcases v with _ | d
  · exact .inl rfl
  · have := h d rfl
    cases d <;> simp_all [Datum.HasType]

/-- A row with exactly the columns of the types.

意味: 行の列の数が型の並びと同じで、どの値も対応する型を持つ。 -/
abbrev Row.Typed (r : Row) (ts : List SqlType) : Prop := Datum.FieldsHaveType r ts

instance (r : Row) (ts : List SqlType) : Decidable (r.Typed ts) := Datum.decFieldsHaveType r ts

theorem Row.Typed.length : ∀ {r : Row} {ts : List SqlType}, r.Typed ts → r.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Row.Typed, Datum.FieldsHaveType] at h
  | _ :: r, _ :: ts, h => by
    simp only [Row.Typed, Datum.FieldsHaveType] at h
    simp [Row.Typed.length (r := r) (ts := ts) h.2]

theorem Row.Typed.get : ∀ {r : Row} {ts : List SqlType} {i : Nat} {t : SqlType}, r.Typed ts → ts[i]? = some t →
    ∃ v, r[i]? = some v ∧ v.HasType t
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [Row.Typed, Datum.FieldsHaveType] at h
  | v :: r, t' :: ts, i, t, h, hi => by
    simp only [Row.Typed, Datum.FieldsHaveType] at h
    cases i with
    | zero => simp at hi; subst hi; exact ⟨v, by simp, Datum.optHasType_iff.1 h.1⟩
    | succ i => simp at hi ⊢; exact Row.Typed.get (r := r) (ts := ts) h.2 hi

theorem Row.Typed.append : ∀ {a b : Row} {ts us : List SqlType}, a.Typed ts → b.Typed us → (a ++ b).Typed (ts ++ us)
  | [], _, [], _, _, h => h
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => by simp [Row.Typed, Datum.FieldsHaveType] at h
  | _ :: _, _, _ :: _, _, h, h' => by
    simp only [Row.Typed, Datum.FieldsHaveType, List.cons_append] at h ⊢
    exact ⟨h.1, Row.Typed.append h.2 h'⟩

def nulls (n : Nat) : Row := List.replicate n none

theorem nulls_typed : ∀ ts : List SqlType, (nulls ts.length).Typed ts
  | [] => trivial
  | _ :: ts => ⟨trivial, nulls_typed ts⟩

abbrev Database := String → Option Table

def Database.set (db : Database) (name : String) (t : Table) : Database :=
  fun n => if n = name then some t else db n

end Flowtract.GoogleSql.Core
