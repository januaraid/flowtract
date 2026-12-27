import Flowtract.GoogleSql.Core.Lib.Text
import Flowtract.GoogleSql.Core.Lib.Time
import Flowtract.GoogleSql.Core.Lib.Time.Interval
import Flowtract.GoogleSql.Core.Lib.Time.Range
import Flowtract.GoogleSql.Core.Lib.Number
import Flowtract.GoogleSql.Core.Lib.Arr
import Flowtract.GoogleSql.Core.Lib.Cast
import Flowtract.GoogleSql.Core.Lib.Other
import Flowtract.GoogleSql.Core.Lib.Nested
import Flowtract.GoogleSql.Core.Lib.Hash

/-!
# Flowtract.GoogleSql.Core.Lib — all families of functions with a rigorous meaning
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 厳密な意味を定めた関数のうち、仲間ごとのファイルに書いたもの。 -/
inductive LibFn where
  | text (f : TextFn)
  | time (f : TimeFn)
  | number (f : NumberFn)
  | arr (f : ArrFn)
  | cast (f : CastFn)
  | other (f : OtherFn)
  | interval (f : IntervalFn)
  | range (f : RangeFn)
  | nested (f : NestedFn)
  | hash (f : HashFn)
  deriving DecidableEq, Repr

instance : Family LibFn where
  sig
    | .text f => Family.sig f
    | .time f => Family.sig f
    | .number f => Family.sig f
    | .arr f => Family.sig f
    | .cast f => Family.sig f
    | .other f => Family.sig f
    | .interval f => Family.sig f
    | .range f => Family.sig f
    | .nested f => Family.sig f
    | .hash f => Family.sig f
  forms
    | .text f => Family.forms f
    | .time f => Family.forms f
    | .number f => Family.forms f
    | .arr f => Family.forms f
    | .cast f => Family.forms f
    | .other f => Family.forms f
    | .interval f => Family.forms f
    | .range f => Family.forms f
    | .nested f => Family.forms f
    | .hash f => Family.forms f
  app
    | .text f => Family.app f
    | .time f => Family.app f
    | .number f => Family.app f
    | .arr f => Family.app f
    | .cast f => Family.app f
    | .other f => Family.app f
    | .interval f => Family.app f
    | .range f => Family.app f
    | .nested f => Family.app f
    | .hash f => Family.app f
  total
    | .text f => Family.total f
    | .time f => Family.total f
    | .number f => Family.total f
    | .arr f => Family.total f
    | .cast f => Family.total f
    | .other f => Family.total f
    | .interval f => Family.total f
    | .range f => Family.total f
    | .nested f => Family.total f
    | .hash f => Family.total f
  measures
    | .text f => Family.measures f
    | .time f => Family.measures f
    | .number f => Family.measures f
    | .arr f => Family.measures f
    | .cast f => Family.measures f
    | .other f => Family.measures f
    | .interval f => Family.measures f
    | .range f => Family.measures f
    | .nested f => Family.measures f
    | .hash f => Family.measures f
  static
    | .text f => Family.static f
    | .time f => Family.static f
    | .number f => Family.static f
    | .arr f => Family.static f
    | .cast f => Family.static f
    | .other f => Family.static f
    | .interval f => Family.static f
    | .range f => Family.static f
    | .nested f => Family.static f
    | .hash f => Family.static f
  text
    | .text f => Family.text f
    | .time f => Family.text f
    | .number f => Family.text f
    | .arr f => Family.text f
    | .cast f => Family.text f
    | .other f => Family.text f
    | .interval f => Family.text f
    | .range f => Family.text f
    | .nested f => Family.text f
    | .hash f => Family.text f
  code
    | .text f => 0 :: Family.code f
    | .time f => 1 :: Family.code f
    | .number f => 2 :: Family.code f
    | .arr f => 3 :: Family.code f
    | .cast f => 4 :: Family.code f
    | .other f => 5 :: Family.code f
    | .interval f => 6 :: Family.code f
    | .range f => 7 :: Family.code f
    | .nested f => 8 :: Family.code f
    | .hash f => 9 :: Family.code f
  ctor
    | .text f => .mk "text" [Family.ctor f]
    | .time f => .mk "time" [Family.ctor f]
    | .number f => .mk "number" [Family.ctor f]
    | .arr f => .mk "arr" [Family.ctor f]
    | .cast f => .mk "cast" [Family.ctor f]
    | .other f => .mk "other" [Family.ctor f]
    | .interval f => .mk "interval" [Family.ctor f]
    | .range f => .mk "range" [Family.ctor f]
    | .nested f => .mk "nested" [Family.ctor f]
    | .hash f => .mk "hash" [Family.ctor f]
  forms_all {f _ _ hn} := by cases f <;> exact Family.forms_all (_few := hn)
  code_inj {f g} h := by
    cases f <;> cases g <;> simp only [List.cons.injEq, true_and, reduceCtorEq, false_and, Nat.reduceEqDiff] at h
    all_goals first | rw [Family.code_inj h] | (revert h; simp)
  typed {f} := by cases f <;> exact Family.typed
  totals {f} := by cases f <;> exact Family.totals
  proper {f} := by cases f <;> exact Family.proper
  size {f} := by cases f <;> exact Family.size
  statics {f} := by cases f <;> exact Family.statics

end Flowtract.GoogleSql.Core
