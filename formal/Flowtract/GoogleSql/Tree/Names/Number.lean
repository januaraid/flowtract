import Flowtract.GoogleSql.Tree.Names.Op

/-! # Flowtract.GoogleSql.Tree.Names.Number — the names of the functions of `Core.Lib.Number` and `Core.Builtin.Number` -/

namespace Flowtract.GoogleSql.Tree

/-- Numbers of `googlesql.RoundingMode`, the third argument of `ROUND`. -/
def roundHalfAway : Int := 1
def roundHalfEven : Int := 2

/-- The arithmetic operators also work on dates, times and INTERVAL (`timeOr`). `CEILING` and `POWER` arrive as `ceil` and `pow`. `RAND` is not here: it gives another value at every call (`Tree.freshNames`).

意味: 数の関数の表。解析器での関数名と、引数のうち日付や時刻の部分か丸め方の番号の組から、関数を決める。 -/
def numberOps : List ((String × List Int) × Op) :=
  [(("GoogleSQL:$add", []), timeOr 2 .plus .add),
   (("GoogleSQL:$subtract", []), timeOr 2 .minus .sub),
   (("GoogleSQL:$multiply", []), timeOr 2 .times .mul),
   (("GoogleSQL:$divide", []), .byForm false [⟨some .interval, 2, false, .builtin (.twofold .intervalOver)⟩, ⟨none, 2, false, .lib (.number .divide)⟩]),
   (("GoogleSQL:div", []), .fn (.lib (.number .div))),
   (("GoogleSQL:mod", []), .fn (.lib (.number .mod))),
   (("GoogleSQL:$unary_minus", []), timeOr 1 .negate .neg),
   (("GoogleSQL:abs", []), .fn (.lib (.number .abs))),
   (("GoogleSQL:safe_add", []), .safe (.lib (.number .add))),
   (("GoogleSQL:safe_subtract", []), .safe (.lib (.number .sub))),
   (("GoogleSQL:safe_multiply", []), .safe (.lib (.number .mul))),
   (("GoogleSQL:safe_divide", []), .safe (.lib (.number .divide))),
   (("GoogleSQL:safe_negate", []), .safe (.lib (.number .neg))),
   (("GoogleSQL:sign", []), .fn (.lib (.number .sign))),
   (("GoogleSQL:ceil", []), .fn (.lib (.number .ceil))),
   (("GoogleSQL:floor", []), .fn (.lib (.number .floor))),
   (("GoogleSQL:is_nan", []), .fn (.lib (.number .isNan))),
   (("GoogleSQL:is_inf", []), .fn (.lib (.number .isInf))),
   (("GoogleSQL:ieee_divide", []), .fn (.builtin (.number .ieeeDivide))),
   (("GoogleSQL:$bitwise_not", []), .fn (.lib (.number .bitNot))),
   (("GoogleSQL:$bitwise_and", []), .fn (.lib (.number .bitAnd))),
   (("GoogleSQL:$bitwise_or", []), .fn (.lib (.number .bitOr))),
   (("GoogleSQL:$bitwise_xor", []), .fn (.lib (.number .bitXor))),
   (("GoogleSQL:$bitwise_left_shift", []), .fn (.lib (.number .shiftLeft))),
   (("GoogleSQL:$bitwise_right_shift", []), .fn (.lib (.number .shiftRight))),
   (("GoogleSQL:bit_count", []), .fn (.lib (.number .bitCount))),
   (("GoogleSQL:range_bucket", []), .fn (.lib (.number .rangeBucket))),
   (("GoogleSQL:round", []), .fn (.builtin (.number .round))),
   (("GoogleSQL:round", [roundHalfAway]), .fn (.builtin (.number (.roundMode false)))),
   (("GoogleSQL:round", [roundHalfEven]), .fn (.builtin (.number (.roundMode true)))),
   (("GoogleSQL:greatest", []), .fn (.builtin (.number .greatest))),
   (("GoogleSQL:least", []), .fn (.builtin (.number .least))),
   (("GoogleSQL:trunc", []), .fn (.builtin (.number .trunc))),
   (("GoogleSQL:sqrt", []), .fn (.builtin (.number .sqrt))),
   (("GoogleSQL:cbrt", []), .fn (.builtin (.number .cbrt))),
   (("GoogleSQL:pow", []), .fn (.builtin (.number .pow))),
   (("GoogleSQL:exp", []), .fn (.builtin (.number .exp))),
   (("GoogleSQL:ln", []), .fn (.builtin (.number .ln))),
   (("GoogleSQL:log", []), .fn (.builtin (.number .log))),
   (("GoogleSQL:log10", []), .fn (.builtin (.number .log10))),
   (("GoogleSQL:cos", []), .fn (.builtin (.number .cos))),
   (("GoogleSQL:cosh", []), .fn (.builtin (.number .cosh))),
   (("GoogleSQL:acos", []), .fn (.builtin (.number .acos))),
   (("GoogleSQL:acosh", []), .fn (.builtin (.number .acosh))),
   (("GoogleSQL:sin", []), .fn (.builtin (.number .sin))),
   (("GoogleSQL:sinh", []), .fn (.builtin (.number .sinh))),
   (("GoogleSQL:asin", []), .fn (.builtin (.number .asin))),
   (("GoogleSQL:asinh", []), .fn (.builtin (.number .asinh))),
   (("GoogleSQL:tan", []), .fn (.builtin (.number .tan))),
   (("GoogleSQL:tanh", []), .fn (.builtin (.number .tanh))),
   (("GoogleSQL:atan", []), .fn (.builtin (.number .atan))),
   (("GoogleSQL:atanh", []), .fn (.builtin (.number .atanh))),
   (("GoogleSQL:atan2", []), .fn (.builtin (.number .atan2))),
   (("GoogleSQL:sec", []), .fn (.builtin (.number .sec))),
   (("GoogleSQL:sech", []), .fn (.builtin (.number .sech))),
   (("GoogleSQL:csc", []), .fn (.builtin (.number .csc))),
   (("GoogleSQL:csch", []), .fn (.builtin (.number .csch))),
   (("GoogleSQL:cot", []), .fn (.builtin (.number .cot))),
   (("GoogleSQL:coth", []), .fn (.builtin (.number .coth)))]

end Flowtract.GoogleSql.Tree
