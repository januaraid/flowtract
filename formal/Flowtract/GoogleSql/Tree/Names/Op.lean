import Flowtract.GoogleSql.Core.Expr

/-! # Flowtract.GoogleSql.Tree.Names.Op — what a name of the analyzer stands for -/

namespace Flowtract.GoogleSql.Tree

open Core (Value Datum Err SqlType)

/-- One of the functions a name stands for: chosen by the type of the result and the number of arguments.

意味: 1 つの名前が表す関数のうちの 1 つ。結果の型が `type`（「なし」なら、どの型でもよい）で、引数が `count` 個のときに選ばれる。`now` が真なら、
関数は、書かれた引数の前に、文の実行が始まる時刻（CURRENT_TIMESTAMP の値）を受け取る。

例: `CURRENT_DATE('UTC')` は、時刻とタイムゾーンから日付を求める関数に、今の時刻を渡したもの。 -/
structure CallForm where
  type : Option SqlType := none
  count : Nat
  now : Bool := false
  fn : Core.Fn
  deriving DecidableEq, Repr

/-- 意味: 行ごとの関数。`fn f` は、中核の関数表の関数そのもの。`safe f` は、その関数のエラーを NULL にする形
（`SAFE.` の付いた呼び出しと、SAFE_DIVIDE など）。ほかは、それらを組み合わせた意味を持つ関数。
`byForm` は、結果の型と引数の数で関数が決まる名前（`+` は、数の和、日付と日数の和、時刻と INTERVAL の和など）。`atNow` は、文の実行が始まる時刻を最初の引数として
受け取る関数。どちらも `safe` は `SAFE.` の有無。 -/
inductive Op where
  | fn (f : Core.Fn)
  | safe (f : Core.Fn)
  /-- `a > b` (`strict`), `a >= b`. -/
  | greater (strict : Bool)
  | notEqual
  | between
  | inList
  | nullIf
  | concat
  | dateSub
  | byForm (safe : Bool) (l : List CallForm)
  | atNow (safe : Bool) (f : Core.Fn)
  deriving DecidableEq, Repr

/-- 意味: 名前が表す関数の 1 つを、呼び出しの意味にしたもの。 -/
def CallForm.op (safe : Bool) (x : CallForm) : Op :=
  if x.now then .atNow safe x.fn else if safe then .safe x.fn else .fn x.fn

/-- 意味: 結果の型 `t` と引数の数 `n` での、関数の意味。`byForm` でなければ、元のまま。合う形が無ければ「なし」。 -/
def Op.at (t : Option SqlType) (n : Nat) : Op → Option Op
  | .byForm s l => (l.find? fun x => (x.type.isNone || x.type == t) && x.count == n).map (CallForm.op s)
  | o => some o

/-- `+`, `-`, `*`, `/` and the minus sign: on dates, times and INTERVAL what `f` does, on numbers what `g` does.

意味: 結果の型が日付、時刻、INTERVAL なら `f`、数なら `g` である、`n` 個の引数を取る演算子。 -/
def timeOr (n : Nat) (f : Core.IntervalFn) (g : Core.NumberFn) : Op :=
  .byForm false (([.date, .datetime, .timestamp, .interval].map fun t => ⟨some t, n, false, .lib (.interval f)⟩) ++ [⟨none, n, false, .lib (.number g)⟩])

end Flowtract.GoogleSql.Tree
