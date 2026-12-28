import Flowtract.GoogleSql.Core.Agg.Entry
import Flowtract.GoogleSql.Ground

/-!
# Flowtract.GoogleSql.Core.Agg.Pos — window frames and the functions of a place in a partition

A window function is computed for every row of an ordered partition. What it may see is a `Spot`: the argument rows, the
number of the row, how many rows and groups of peers come before it, and the rows of its frame. `Frame.rows` and
`Frame.spot` compute these from the values of the `ORDER BY`. `PosFn` are the numbering and navigation functions; an
aggregate function reads the rows of the frame as a group (`Core.WinFn.frame`).

Sources: `numbering_functions.md`, `navigation_functions.md` and `window-function-calls.md` of the GoogleSQL reference.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Frames -/

/-- 意味: 窓の範囲の端。`free` は端が無い（`UNBOUNDED`）、`cur` は現在の行、`back k` は `k PRECEDING`、`ahead k` は `k FOLLOWING`。 -/
inductive Bnd where
  | free
  | back (k : Nat)
  | cur
  | ahead (k : Nat)
  deriving DecidableEq, Repr

/-- 意味: 窓の範囲。`range` が真なら `RANGE`（`ORDER BY` の値で数える）、偽なら `ROWS`（行の位置で数える）。`RANGE` での `k` は、キーと同じ型の値を、
内部の整数で書いたもの（NUMERIC なら 10⁹ 倍、FLOAT64 なら 64 ビットの表現を整数として読んだもの）。

例: `ROWS BETWEEN 2 PRECEDING AND CURRENT ROW` は、2 行前から現在の行まで。 -/
structure Frame where
  range : Bool
  lo : Bnd
  hi : Bnd
  deriving DecidableEq, Repr

/-- What a frame of `RANGE` with a number compares the keys with. For FLOAT64, `k` is the 64 bits of the distance, and the sum is the one of
IEEE 754: "The provided range value is added or subtracted to the current row's key value" (window-function-calls). A NaN or an infinite key
stays what it is, so that the frame ends with its peers.

意味: 数に `k` を足した値。NULL は NULL のまま。桁あふれは起こらない（端の位置を決めるだけで、値として使わない）。FLOAT64 では、`k` は足す（負なら引く）数の
64 ビットの表現で、和は IEEE 754 の丸めた和である。 -/
def Value.plus (k : Int) : Value → Value
  | some (.int a) => some (.int (a + k))
  | some (.numeric a) => some (.numeric (a + k))
  | some (.bignumeric a) => some (.bignumeric (a + k))
  | some (.float a) => some (.float (if 0 ≤ k then a + .ofBits (.ofNat k.toNat) else a - .ofBits (.ofNat (-k).toNat)))
  | v => v

/-- Types a frame can count in with `RANGE` and a number. -/
def SqlType.counted : SqlType → Bool
  | .int64 | .numeric | .bignumeric | .float64 => true
  | _ => false

/-- The key where a frame of `RANGE` ends: before in the order is less for ascending keys and more for descending ones. -/
def Bnd.key (b : Bnd) (dirs : List Dir) (key : List Value) : List Value :=
  match b, dirs, key with
  | .back k, [d], [v] => [v.plus (if d.desc then k else -k)]
  | .ahead k, [d], [v] => [v.plus (if d.desc then -k else k)]
  | _, _, _ => key

/-- 意味: 行 `j` が、行 `i` の範囲の始まりより前でないこと。 -/
def Frame.from (f : Frame) (dirs : List Dir) (key : Nat → List Value) (i j : Nat) : Bool :=
  match f.lo, f.range with
  | .free, _ => true
  | b, true => keysLe dirs (b.key dirs (key i)) (key j)
  | .cur, false => decide (i ≤ j)
  | .back k, false => decide (i ≤ j + k)
  | .ahead k, false => decide (i + k ≤ j)

/-- 意味: 行 `j` が、行 `i` の範囲の終わりより後でないこと。 -/
def Frame.upto (f : Frame) (dirs : List Dir) (key : Nat → List Value) (i j : Nat) : Bool :=
  match f.hi, f.range with
  | .free, _ => true
  | b, true => keysLe dirs (key j) (b.key dirs (key i))
  | .cur, false => decide (j ≤ i)
  | .back k, false => decide (j + k ≤ i)
  | .ahead k, false => decide (j ≤ i + k)

/-- 意味: 並んだ `n` 行の区画で、行 `i` の範囲に入る行の番号。小さい順。 -/
def Frame.rows (f : Frame) (dirs : List Dir) (key : Nat → List Value) (n i : Nat) : List Nat :=
  (List.range n).filter fun j => f.from dirs key i j && f.upto dirs key i j

/-- 意味: 端に数を書いた `RANGE` は、数のキー 1 つのときだけ意味を持つ。 -/
def Frame.fits (f : Frame) (keys : List SqlType) : Bool :=
  !f.range || (match f.lo, f.hi with
    | .back _, _ | .ahead _, _ | _, .back _ | _, .ahead _ => match keys with | [t] => t.counted | _ => false
    | _, _ => true)

/-! ## The place of a row -/

/-- 意味: 窓関数が 1 つの行について見るもの。
* `rows` — 区画の行の引数の値。`ORDER BY` の順。`row` — 現在の行の番号（0 から）。
* `before` — `ORDER BY` の順で、現在の行より必ず前に来る行の数。`upto` — 現在の行と、その同順位の行までの行の数。
* `group` — 同順位の行をひとまとまりと数えたとき、現在の行のまとまりが何番目か（1 から）。
* `frame` — 範囲に入る行の番号。小さい順。 -/
structure Spot where
  rows : List Row
  row : Nat
  before : Nat := 0
  upto : Nat := 0
  group : Nat := 0
  frame : List Nat := []

def spotOf (rows : List Row) (dirs : List Dir) (key : Nat → List Value) (fr : Option Frame) (i : Nat) : Spot where
  rows := rows
  row := i
  before := ((List.range rows.length).filter fun j => !keysLe dirs (key i) (key j)).length
  upto := ((List.range rows.length).filter fun j => keysLe dirs (key j) (key i)).length
  group := ((List.range rows.length).filter fun j => decide (j ≤ i) && (j == 0 || !keysLe dirs (key j) (key (j - 1)))).length
  frame := match fr with
    | some f => f.rows dirs key rows.length i
    | none => []

/-- The value of an argument of a row; NULL if there is no such row or argument. -/
def Spot.cell (s : Spot) (j c : Nat) : Value := (((s.rows[j]?).getD [])[c]?).getD none

/-! ## Percentiles -/

/-- 意味: 0 から 1 までの数を、分子と分母で表したもの。範囲の外の数と NaN には無い。FLOAT64 の数は、2 進の小数としてのちょうどの値。 -/
def unitFraction : Value → Option (Nat × Nat)
  | some (.numeric n) => if 0 ≤ n ∧ n ≤ 10 ^ 9 then some (n.toNat, 10 ^ 9) else none
  | some (.bignumeric n) => if 0 ≤ n ∧ n ≤ 10 ^ 38 then some (n.toNat, 10 ^ 38) else none
  | some (.float x) =>
    if x.isNaN then none
    else if x.beq (.ofInt 0) then some (0, 1)
    else
      let b := x.toBits.toNat
      let e := b / 2 ^ 52
      let m := if e = 0 then b % 2 ^ 52 else (2 ^ 52 + b % 2 ^ 52) * 2 ^ (e - 1)
      if e < 1024 ∧ m ≤ 2 ^ 1074 then some (m, 2 ^ 1074) else none
  | _ => none

/-- Ground: the page of PERCENTILE_DISC; the comparison is exact, as in the source (`percentile.h`), also for a FLOAT64 fraction such as 0.1, which is a little more than
one tenth. BigQuery was seen to do so.

意味: 並べた `n` 個の値のうち、累積分布が割合 `p` 以上になる最初のものの番号（0 から）。`k` 番目（1 から）の累積分布は `k / n`。 -/
def percentileIndex (p : Nat × Nat) (n : Nat) : Nat := (p.1 * n + p.2 - 1) / p.2 - 1

/-! ## Functions with a new value at every call -/

/-- **`written…` is the current time in the default value of a column.** BigQuery computes a default value when the row is written
(https://docs.cloud.google.com/bigquery/docs/default-values), and nothing is said of how this moment lies to the other moments of the run. So the
model says of the value only that it is there and has its type: every fact that is proved holds for the real moment too.

意味: 呼び出すたびに、行ごとに新しい値を返す関数。

* `rand` — RAND
* `uuid` — GENERATE_UUID
* `writtenTimestamp`、`writtenDate`、`writtenDatetime`、`writtenTime` — 列の既定の値に書かれた CURRENT_TIMESTAMP、CURRENT_DATE、CURRENT_DATETIME、
  CURRENT_TIME。行が書かれる時点の値で、その時点は分からない
* `zero` — FLOAT64 の `0` か `-0`。SQL の関数ではない。TO_JSON_STRING の引数に、読み取りが付け加える（`Tree.Signed`） -/
inductive FreshFn where
  | rand | uuid
  | writtenTimestamp | writtenDate | writtenDatetime | writtenTime
  | zero
  deriving DecidableEq

/-- A lower-case hexadecimal digit. -/
def isHexLower (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- 意味: 小文字で書いた、乱数による UUID の形。16 進の数字 32 個を、8、4、4、4、12 個に区切ってハイフンでつなぐ。3 つめの組は 4 で、4 つめの組は 8、9、a、b の
どれかで始まる（RFC 4122 の 4.4 節が決める 6 ビット）。

例: `"4192bff0-e1e0-43ce-a4db-912808c32493"`。 -/
def isUuid (s : String) : Bool :=
  s.toList.length == 36 && s.toList.zipIdx.all fun (c, i) =>
    if i == 8 || i == 13 || i == 18 || i == 23 then c == '-'
    else if i == 14 then c == '4'
    else if i == 19 then c == '8' || c == '9' || c == 'a' || c == 'b'
    else isHexLower c

namespace FreshFn

def type : FreshFn → SqlType
  | .rand => .float64
  | .uuid => .string
  | .writtenTimestamp => .timestamp
  | .writtenDate => .date
  | .writtenDatetime => .datetime
  | .writtenTime => .time
  | .zero => .float64

/-- 意味: 関数の返しうる値と、その根拠。RAND は 0 以上 1 未満の FLOAT64（`mathematical_functions.md`）。GENERATE_UUID は、小文字で書いた UUID の文字列
（`utility-functions.md`、RFC 4122 の 4.4 節に従う）。行が書かれる時点の値は、その型のどの値でもありうる。どれも NULL ではない。ほかの呼び出しの値と
違うことは、分からない。 -/
def allowed : FreshFn → Grounded (Value → Bool)
  | .rand => {
      rule := fun | some (.float x) => (Float.Model.ofInt 0).le x && x.lt (.ofInt 1) | _ => false
      grounds := [.states "mathematical_functions#rand", .source "reference_impl/function.cc"] }
  | .uuid => {
      rule := fun | some (.str s) => isUuid s | _ => false
      grounds := [.states "utility-functions#generate_uuid", .source "public/functions/uuid.cc"] }
  | .writtenTimestamp => written .timestamp
  | .writtenDate => written .date
  | .writtenDatetime => written .datetime
  | .writtenTime => written .time
  | .zero => {
      rule := fun | some (.float x) => x.beq (.ofInt 0) | _ => false
      grounds := [.seen "TO_JSON_STRING writes -0.0 as -0 or as 0, depending on how the call is evaluated",
        .conservative "no page says when it writes which, so that both are permitted at every evaluation"] }
where
  written (t : SqlType) : Grounded (Value → Bool) := {
    rule := fun | some d => decide (d.HasType t) | _ => false
    grounds := [.states "default-values",
      .conservative "the page says that the value is computed right before the row is written, not how this moment lies to the others of the run, so that every value of the type is permitted"] }

/-- 意味: 関数の返しうる値であること（`allowed` の規則）。 -/
def Allows (f : FreshFn) : Value → Bool := f.allowed.rule

/-- A value the function may return. -/
def sample : FreshFn → Value
  | .rand => some (.float (.ofInt 0))
  | .uuid => some (.str "00000000-0000-4000-8000-000000000000")
  | .writtenTimestamp => some (.timestamp 0)
  | .writtenDate => some (.date 0)
  | .writtenDatetime => some (.datetime 0)
  | .writtenTime => some (.time 0)
  | .zero => some (.float (.ofInt 0))

/-- 意味: エンジンの選んだ値 `v` が、関数の返しうる値ならそれを、そうでなければ決まった 1 つの値を返す。 -/
def value (f : FreshFn) (v : Value) : Value := if f.Allows v then v else f.sample

theorem value_allowed : ∀ (f : FreshFn) (v : Value), f.Allows (f.value v) = true := by
  have h : ∀ f : FreshFn, f.Allows f.sample = true := by intro f; cases f <;> decide
  intro f v; unfold value; split
  · assumption
  · exact h f

theorem value_self {f : FreshFn} {v : Value} (h : f.Allows v = true) : f.value v = v := by simp [value, h]

theorem allowed_typed {f : FreshFn} {v : Value} (h : f.Allows v = true) : v.HasType f.type := by
  cases f <;> simp only [Allows, allowed, allowed.written] at h <;> split at h
  all_goals first | exact hasType_some.2 trivial | exact hasType_some.2 (of_decide_eq_true h) | cases h

/-- 題名: 列の既定の値に書かれた CURRENT_TIMESTAMP の値は、NULL ではない、TIMESTAMP の値である。どの時点かは分からない

変数:
* `v` — 値。例: 2026-12-25 09:00:00 UTC -/
theorem written_timestamp {v : Value} : FreshFn.writtenTimestamp.Allows v = true ↔ ∃ d : Datum, v = some d ∧ d.HasType .timestamp := by
  cases v <;> simp [Allows, allowed, allowed.written]

/-- 題名: 列の既定の値に書かれた CURRENT_TIMESTAMP の値は、どの値 `v` とも違うものでありうる

変数:
* `v` — 比べる値。例: 同じ文の CURRENT_TIMESTAMP の値 -/
theorem written_differs (v : Value) : ∃ w, FreshFn.writtenTimestamp.Allows w = true ∧ w ≠ v := by
  by_cases h : v = some (.timestamp 0)
  · exact ⟨some (.timestamp 1), by decide, by rw [h]; decide⟩
  · exact ⟨some (.timestamp 0), by decide, fun e => h e.symm⟩

/-- 題名: RAND の値は、NULL ではない、0 以上 1 未満の数である -/
theorem rand_range {v : Value} (h : FreshFn.rand.Allows v = true) :
    ∃ x : Float.Model, v = some (.float x) ∧ (Float.Model.ofInt 0).le x = true ∧ x.lt (.ofInt 1) = true := by
  simp only [Allows, allowed] at h; split at h
  · rw [Bool.and_eq_true] at h; exact ⟨_, rfl, h⟩
  all_goals first | (rename_i e; cases e; done) | cases h

example : isUuid "4192bff0-e1e0-43ce-a4db-912808c32493" = true := by decide
example : isUuid "4192BFF0-e1e0-43ce-a4db-912808c32493" = false ∧ isUuid "4192bff0e1e043cea4db912808c32493" = false := by decide

end FreshFn

/-! ## The functions -/

/-- 意味: 区画の中の位置で決まる窓関数。`shift` は LAG（`back` が真）と LEAD、`first`、`last`、`nth` は、範囲の行の最初、最後、`n` 番目の値（`ignore` が真なら
NULL を飛ばす）。`respect` が真なら、NULL も数える。`fresh` は、位置にも引数にもよらず、行ごとに新しい値を返す。 -/
inductive PosFn where
  | rowNumber | rank | denseRank | percentRank | cumeDist | ntile
  | shift (back : Bool)
  | first (ignore : Bool) | last (ignore : Bool) | nth (ignore : Bool)
  | percentileCont (t : SqlType) (respect : Bool)
  | percentileDisc (respect : Bool)
  | fresh (f : FreshFn)
  deriving DecidableEq

namespace PosFn

/-- Whether the function reads a frame. -/
def framed : PosFn → Bool
  | .first _ | .last _ | .nth _ => true
  | _ => false

def type? : PosFn → List SqlType → Option SqlType
  | .rowNumber, ts | .rank, ts | .denseRank, ts => if ts = [] then some .int64 else none
  | .percentRank, ts | .cumeDist, ts => if ts = [] then some .float64 else none
  | .ntile, ts => if ts = [.int64] then some .int64 else none
  | .shift _, ts => match ts with
    | t :: us => if us = [] ∨ us = [.int64] ∨ us = [.int64, t] then some t else none
    | _ => none
  | .first _, ts | .last _, ts => match ts with
    | t :: us => if us = [] then some t else none
    | _ => none
  | .nth _, ts => match ts with
    | t :: us => if us = [.int64] then some t else none
    | _ => none
  | .percentileCont t _, ts => if ts = [t, t] ∧ (t = .float64 ∨ t = .numeric ∨ t = .bignumeric) then some t else none
  | .percentileDisc _, ts => match ts with
    | t :: us => if (us = [.float64] ∨ us = [.numeric] ∨ us = [.bignumeric]) ∧ t.comparable = true then some t else none
    | _ => none
  | .fresh f, ts => if ts = [] then some f.type else none

/-- 意味: 現在の行の引数が、関数の受け付ける値であること。NTILE の数と NTH_VALUE の番号は 1 以上、LAG と LEAD の行数は 0 以上、割合は 0 から 1 まで。
どれも NULL ではない。受け付けない値ではエラーになる。 -/
def fits (f : PosFn) (r : Row) : Bool :=
  match f with
  | .ntile => match (r[0]? : Option Value) with | some (some (.int k)) => decide (0 < k) | _ => false
  | .shift _ => match (r[1]? : Option Value) with | none => true | some (some (.int k)) => decide (0 ≤ k) | _ => false
  | .nth _ => match (r[1]? : Option Value) with | some (some (.int k)) => decide (0 < k) | _ => false
  | .percentileCont _ _ | .percentileDisc _ => (unitFraction ((r[1]?).getD none)).isSome
  | _ => true

/-- The row LAG or LEAD reads, if there is one. -/
def target (back : Bool) (s : Spot) : Option Nat :=
  let k := if (s.rows[s.row]?.getD []).length ≤ 1 then 1 else (intOf (s.cell s.row 1)).toNat
  if back then if k ≤ s.row then some (s.row - k) else none
  else if s.row + k < s.rows.length then some (s.row + k) else none

/-- The bucket (from 1) of row `i` of `n` rows in `b` buckets: the sizes differ by at most one, the greater come first. -/
def bucket (n b i : Nat) : Nat :=
  let q := n / b
  let r := n % b
  if i < r * (q + 1) then i / (q + 1) + 1 else r + (i - r * (q + 1)) / q + 1

/-- 題名: NTILE の番号は、組の数を超えない

So it needs no premise: the number of buckets is an INT64.

変数:
* `n`、`b`、`i` — 行の数、組の数、行の位置（先頭が 0） -/
theorem bucket_le {n b i : Nat} (hb : 0 < b) (hi : i < n) : bucket n b i ≤ b := by
  have hr : n % b < b := Nat.mod_lt _ hb
  have hn : b * (n / b) + n % b = n := Nat.div_add_mod n b
  unfold bucket
  simp only
  generalize n / b = q at *
  generalize n % b = r at *
  split
  · rename_i h
    have : i / (q + 1) < r := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
    omega
  · rename_i h
    obtain ⟨d, rfl⟩ : ∃ d, b = r + d := ⟨b - r, by omega⟩
    have e : (r + d) * q + r = r * (q + 1) + d * q := by rw [Nat.add_mul, Nat.mul_add]; omega
    have : (i - r * (q + 1)) / q < d := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q d]; omega)
    omega

def inFrame (ignore : Bool) (s : Spot) : List Value :=
  let vs := s.frame.map (s.cell · 0)
  if ignore then nonNull vs else vs

def column (respect : Bool) (s : Spot) : List Value :=
  let vs := (List.range s.rows.length).map (s.cell · 0)
  if respect then vs else nonNull vs

/-- 意味: PERCENTILE_CONT の結果は、文書に書かれた補間の丸め方が決まらないので、値を定めない。分かっているのは、型と、NULL でない値が無ければ NULL、NULL を
数えないならほかは NULL でないこと。`v` はエンジンの選ぶ値。 -/
def interpolated (t : SqlType) (respect : Bool) (v : Value) (vs : List Value) : Value :=
  match nonNull vs with
  | [] => none
  | x :: _ => match v with
    | some d => if d.HasType t then some d else x
    | none => if respect then none else x

/-- 意味: PERCENTILE_DISC の結果。並べた値のうち、累積分布が割合以上になる最初の値。大小の順で同じ値（0 と -0）のどれになるかは、エンジンが選ぶ。 -/
def discrete (v : Value) (p : Nat × Nat) (vs : List Value) : Value :=
  let x := ((sortBy Value.le vs)[percentileIndex p vs.length]?).getD none
  if v ∈ vs ∧ v.key = x.key then v else x

/-- 意味: 関数の値。`v` は、結果が 1 つに決まらない関数のために、エンジンが選ぶ値。 -/
def value (v : Value) (s : Spot) : PosFn → Value
  | .percentRank => some (.float (if s.rows.length ≤ 1 then .ofInt 0 else .ofInt s.before / .ofInt ((s.rows.length : Int) - 1)))
  | .cumeDist => some (.float (.ofInt s.upto / .ofInt s.rows.length))
  | .shift back => match target back s with
    | some j => s.cell j 0
    | none => s.cell s.row 2
  | .first i => (inFrame i s).headD none
  | .last i => (inFrame i s).getLastD none
  | .nth i => ((inFrame i s)[(intOf (s.cell s.row 1)).toNat - 1]?).getD none
  | .percentileCont t r => interpolated t r v (column r s)
  | .percentileDisc r => discrete v ((unitFraction (s.cell s.row 1)).getD (0, 1)) (column r s)
  | .fresh f => f.value v
  -- the number of buckets is the greater one on every row there is (`bucket_le`)
  | .ntile => some (.int (min (bucket s.rows.length (intOf (s.cell s.row 0)).toNat s.row) (intOf (s.cell s.row 0)).toNat))
  | _ => none

/-- The numbers a function counts, as INT64. -/
def number (s : Spot) : PosFn → Option Nat
  | .rowNumber => some (s.row + 1)
  | .rank => some (s.before + 1)
  | .denseRank => some s.group
  | _ => none

/-- 意味: 窓関数の、1 つの行についての結果。引数を受け付けなければエラー。数える関数では、数が INT64 に収まらなければ、大きさのエラー。 -/
def run (f : PosFn) (v : Value) (s : Spot) : EDen :=
  if f.fits ((s.rows[s.row]?).getD []) then
    match f.number s with
    | some n => sizeDen .rowNumber n
    | none => .pure (f.value v s)
  else ⟨none, false, [.argument]⟩

def sizes (f : PosFn) : List SizeKind :=
  match f with
  | .rowNumber | .rank | .denseRank => [.rowNumber]
  | _ => []

theorem run_errs {f : PosFn} {v : Value} {s : Spot} {x : Err} (h : x ∈ (f.run v s).errs) :
    (x = .argument ∧ f.fits ((s.rows[s.row]?).getD []) = false) ∨ (x = .size .rowNumber ∧ .rowNumber ∈ f.sizes) := by
  unfold run at h
  split at h
  · split at h
    · rename_i n hn
      have h1 : SizeKind.rowNumber ∈ f.sizes := by cases f <;> first | (cases hn; done) | exact List.mem_singleton.2 rfl
      unfold sizeDen at h
      split at h
      · cases h
      · exact .inr ⟨List.mem_singleton.1 h, h1⟩
    · cases h
  · rename_i h1; exact .inl ⟨List.mem_singleton.1 h, by simpa using h1⟩

theorem run_good (f : PosFn) (v : Value) (s : Spot) : (f.run v s).errs = [] → (f.run v s).ok = true := by
  unfold run sizeDen
  split
  · split
    · split
      · exact fun _ => rfl
      · exact nofun
    · exact fun _ => rfl
  · exact nofun

theorem cell_typed {s : Spot} {ts : List SqlType} {t : SqlType} {c : Nat} (h : ∀ r ∈ s.rows, r.Typed ts) (hc : ts[c]? = some t) (j : Nat) :
    (s.cell j c).HasType t := by
  unfold Spot.cell
  cases hj : s.rows[j]? with
  | none => exact Value.null_hasType _
  | some r =>
    obtain ⟨v, h1, h2⟩ := (h r (List.mem_of_getElem? hj)).get hc
    simp only [Option.getD_some, h1]; exact h2

theorem getD_typed {vs : List Value} {t : SqlType} (h : ∀ v ∈ vs, v.HasType t) (i : Nat) : ((vs[i]?).getD none).HasType t := by
  cases hi : vs[i]? with
  | none => exact Value.null_hasType _
  | some v => exact h v (List.mem_of_getElem? hi)

theorem nonNull_typed {vs : List Value} {t : SqlType} (h : ∀ v ∈ vs, v.HasType t) : ∀ v ∈ nonNull vs, v.HasType t :=
  fun v hv => h v (List.mem_filter.1 hv).1

theorem value_typed {f : PosFn} {ts : List SqlType} {t : SqlType} (hf : f.type? ts = some t) {s : Spot} (h : ∀ r ∈ s.rows, r.Typed ts) (v : Value)
    (hn : f.number s = none) : (f.value v s).HasType t := by
  have hfr : ∀ i, ts[0]? = some t → ∀ v ∈ inFrame i s, v.HasType t := fun i h0 v hv => by
    have : ∀ v ∈ s.frame.map (s.cell · 0), v.HasType t := fun v hv => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv; exact cell_typed h h0 j
    unfold inFrame at hv; simp only at hv
    split at hv
    · exact nonNull_typed this v hv
    · exact this v hv
  have hcol : ∀ r, ts[0]? = some t → ∀ v ∈ column r s, v.HasType t := fun r h0 v hv => by
    have : ∀ v ∈ (List.range s.rows.length).map (s.cell · 0), v.HasType t := fun v hv => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv; exact cell_typed h h0 j
    unfold column at hv; simp only at hv
    split at hv
    · exact this v hv
    · exact nonNull_typed this v hv
  cases f <;> simp only [number, reduceCtorEq] at hn <;> simp only [type?] at hf
  case percentRank | cumeDist => split at hf <;> cases hf; exact hasType_some.2 trivial
  case ntile =>
    split at hf <;> cases hf
    rename_i hts; subst hts
    refine hasType_some.2 (show InInt64 _ from ?_)
    have h1 : ((s.cell s.row 0).HasType .int64) := cell_typed h rfl _
    have h2 : 0 ≤ intOf (s.cell s.row 0) → InInt64 (intOf (s.cell s.row 0)) := fun _ => by
      rcases Value.int_cases h1 with e | ⟨i, e, h⟩ <;> rw [e]
      · decide
      · exact h
    simp only [InInt64, int64Min, int64Max] at h2 ⊢
    omega
  case shift back =>
    split at hf
    · split at hf <;> cases hf
      rename_i us hus
      simp only [value]
      split
      · exact cell_typed h rfl _
      · rcases hus with rfl | rfl | rfl
        · unfold Spot.cell
          cases hj : s.rows[s.row]? with
          | none => exact Value.null_hasType _
          | some r =>
            have := (h r (List.mem_of_getElem? hj)).length
            simp only [Option.getD_some, List.getElem?_eq_none (show r.length ≤ 2 by simp [this])]; exact Value.null_hasType _
        · unfold Spot.cell
          cases hj : s.rows[s.row]? with
          | none => exact Value.null_hasType _
          | some r =>
            have := (h r (List.mem_of_getElem? hj)).length
            simp only [Option.getD_some, List.getElem?_eq_none (show r.length ≤ 2 by simp [this])]; exact Value.null_hasType _
        · exact cell_typed h rfl _
    · cases hf
  case first i =>
    split at hf
    case h_2 => cases hf
    split at hf <;> cases hf
    have := hfr i rfl
    simp only [value]
    cases hv : inFrame i s with
    | nil => exact Value.null_hasType _
    | cons x xs => exact this x (by rw [hv]; exact .head _)
  case last i =>
    split at hf
    case h_2 => cases hf
    split at hf <;> cases hf
    have := hfr i rfl
    simp only [value, List.getLastD_eq_getLast?]
    cases hv : (inFrame i s).getLast? with
    | none => exact Value.null_hasType _
    | some x => exact this x (List.mem_of_getLast? hv)
  case nth i =>
    split at hf
    case h_2 => cases hf
    split at hf <;> cases hf
    exact getD_typed (hfr i rfl) _
  case percentileCont u r =>
    split at hf <;> cases hf
    rename_i hts; obtain ⟨rfl, _⟩ := hts
    have := nonNull_typed (hcol r rfl)
    simp only [value, interpolated]
    split
    · exact Value.null_hasType _
    · rename_i x xs hx
      have hx : x.HasType t := this x (by rw [hx]; exact .head _)
      split
      · split
        · exact hasType_some.2 ‹_›
        · exact hx
      · split
        · exact Value.null_hasType _
        · exact hx
  case percentileDisc r =>
    split at hf
    case h_2 => cases hf
    split at hf <;> cases hf
    have := hcol r rfl
    simp only [value, discrete]
    split
    · rename_i hv; exact this _ hv.1
    · exact getD_typed (fun v hv => this v ((sortBy_perm _ _).mem_iff.1 hv)) _
  case fresh f => split at hf <;> cases hf; exact FreshFn.allowed_typed (f.value_allowed v)

theorem number_int {f : PosFn} {ts : List SqlType} {t : SqlType} (hf : f.type? ts = some t) {s : Spot} {n : Nat} (hn : f.number s = some n) : t = .int64 := by
  cases f <;> simp only [number, reduceCtorEq] at hn <;> simp only [type?] at hf <;> split at hf <;> cases hf <;> rfl

theorem run_ran {f : PosFn} {v : Value} {s : Spot} (h : (f.run v s).ok = false) : (f.run v s).val = none := by
  unfold run sizeDen at *
  split at h
  · split at h
    · split at h
      · cases h
      · simp_all
    · cases h
  · simp_all

/-- What tells a function from the others: numbers and types. -/
def code : PosFn → List Nat × List SqlType
  | .rowNumber => ([0], []) | .rank => ([1], []) | .denseRank => ([2], []) | .percentRank => ([3], []) | .cumeDist => ([4], []) | .ntile => ([5], [])
  | .shift b => ([6, b.toNat], []) | .first b => ([7, b.toNat], []) | .last b => ([8, b.toNat], []) | .nth b => ([9, b.toNat], [])
  | .percentileCont t b => ([10, b.toNat], [t]) | .percentileDisc b => ([11, b.toNat], [])
  | .fresh .rand => ([12], []) | .fresh .uuid => ([13], []) | .fresh .writtenTimestamp => ([14], []) | .fresh .writtenDate => ([15], [])
  | .fresh .writtenDatetime => ([16], []) | .fresh .writtenTime => ([17], []) | .fresh .zero => ([18], [])

theorem code_inj {f g : PosFn} (h : f.code = g.code) : f = g := by
  have bool : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
  rcases f with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> rcases g with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;>
    simp [code] at h
  all_goals first
    | rfl
    | (rw [bool _ _ h])
    | (rw [bool _ _ h.1, h.2])

end PosFn

/-! ## Examples of the reference -/

section
private def ex (xs : List Int) (f : PosFn) (args : List Value := []) (fr : Option Frame := none) : List Value :=
  let rows := xs.map fun x => if f.framed then Value.int x :: args else args
  let key := fun i => [Value.int (xs[i]?.getD 0)]
  (List.range xs.length).map fun i => (f.run none (spotOf rows [⟨false, false⟩] key fr i)).val

/-- `RANK`, `DENSE_RANK` and `ROW_NUMBER` of 1, 2, 2, 5, 8, 10, 10. -/
example : ex [1, 2, 2, 5, 8, 10, 10] .rank = [1, 2, 2, 4, 5, 6, 6].map Value.int := by decide
example : ex [1, 2, 2, 5, 8, 10, 10] .denseRank = [1, 2, 2, 3, 4, 5, 5].map Value.int := by decide
example : ex [1, 2, 2] .rowNumber = [1, 2, 3].map Value.int := by decide
/-- `NTILE(3)` of seven rows. -/
example : ex [1, 2, 2, 5, 8, 10, 10] .ntile [Value.int 3] = [1, 1, 1, 2, 2, 3, 3].map Value.int := by decide
/-- `LAST_VALUE` over the default frame ends with the last peer, over `ROWS 1 PRECEDING .. 1 FOLLOWING` with the next row. -/
example : ex [1, 2, 2, 5] (.last false) [] (some ⟨true, .free, .cur⟩) = [1, 2, 2, 5].map Value.int := by decide
example : ex [1, 2, 3, 5] (.last false) [] (some ⟨false, .back 1, .ahead 1⟩) = [2, 3, 5, 5].map Value.int := by decide
example : ex [1, 2, 3, 5] (.first false) [] (some ⟨true, .back 2, .cur⟩) = [1, 1, 1, 3].map Value.int := by decide
/-- `RANGE BETWEEN 0.5 PRECEDING AND 0.5 FOLLOWING` over the keys NaN, 0.0, 0.5, 2.0, +inf. -/
example : (List.range 5).map (Frame.rows ⟨true, .back 0x3FE0000000000000, .ahead 0x3FE0000000000000⟩ [⟨false, false⟩]
      (fun i => [([.nan, .ofInt 0, .ofBits 0x3FE0000000000000, .ofInt 2, .inf][i]?).map .float]) 5) =
    [[0], [1, 2], [1, 2], [3], [4]] := by decide
example : ex [1, 2, 3, 5] (.nth false) [Value.int 2] (some ⟨false, .free, .cur⟩) = [none, Value.int 2, Value.int 2, Value.int 2] := by decide
example : (PosFn.percentileDisc false).run none { rows := [[Value.int 3, some (.numeric 500000000)], [none, some (.numeric 500000000)],
    [Value.int 1, some (.numeric 500000000)], [Value.int 2, some (.numeric 500000000)]], row := 0 } = .pure (Value.int 2) := by decide
end

end Flowtract.GoogleSql.Core
