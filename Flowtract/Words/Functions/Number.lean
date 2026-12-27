import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Number — words for the functions of `Core.Lib.Number` and `Core.Builtin.Number` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnNumberAdd : "足し算（+）" := NumberFn.add
reading_noun fnNumberSub : "引き算（-）" := NumberFn.sub
reading_noun fnNumberMul : "掛け算（*）" := NumberFn.mul
reading_noun fnNumberDivide : "割り算（/）" := NumberFn.divide
reading_noun fnNumberDiv : "整数の商（DIV）" := NumberFn.div
reading_noun fnNumberMod : "剰余（MOD）" := NumberFn.mod
reading_noun fnNumberNeg : "符号の反転（-）" := NumberFn.neg
reading_noun fnNumberAbs : "絶対値（ABS）" := NumberFn.abs
reading_noun fnNumberSign : "符号（SIGN）" := NumberFn.sign
reading_noun fnNumberCeil : "切り上げ（CEIL）" := NumberFn.ceil
reading_noun fnNumberFloor : "切り下げ（FLOOR）" := NumberFn.floor
reading_noun fnNumberIsNan : "非数の判定（IS_NAN）" := NumberFn.isNan
reading_noun fnNumberIsInf : "無限大の判定（IS_INF）" := NumberFn.isInf
reading_noun fnNumberIeeeDivide : "失敗しない割り算（IEEE_DIVIDE）" := NumberFact.ieeeDivide
reading_noun fnNumberBitNot : "ビットの反転（~）" := NumberFn.bitNot
reading_noun fnNumberBitAnd : "ビットごとの論理積（&）" := NumberFn.bitAnd
reading_noun fnNumberBitOr : "ビットごとの論理和（|）" := NumberFn.bitOr
reading_noun fnNumberBitXor : "ビットごとの排他的論理和（^）" := NumberFn.bitXor
reading_noun fnNumberShiftLeft : "左へのビットシフト（<<）" := NumberFn.shiftLeft
reading_noun fnNumberShiftRight : "右へのビットシフト（>>）" := NumberFn.shiftRight
reading_noun fnNumberBitCount : "1 のビットの数（BIT_COUNT）" := NumberFn.bitCount
reading_noun fnNumberRangeBucket : "区間の番号（RANGE_BUCKET）" := NumberFn.rangeBucket
reading_noun fnNumberGreatest : "最大の引数（GREATEST）" := NumberFact.greatest
reading_noun fnNumberLeast : "最小の引数（LEAST）" := NumberFact.least
reading_noun fnNumberRound : "四捨五入（ROUND）" := NumberFact.round
reading_noun fnNumberTrunc : "0 の方向への切り捨て（TRUNC）" := NumberFact.trunc
reading_noun fnNumberSqrt : "平方根（SQRT）" := NumberFact.sqrt
reading_noun fnNumberCbrt : "立方根（CBRT）" := NumberFact.cbrt
reading_noun fnNumberPow : "累乗（POW）" := NumberFact.pow
reading_noun fnNumberExp : "指数関数（EXP）" := NumberFact.exp
reading_noun fnNumberLn : "自然対数（LN）" := NumberFact.ln
reading_noun fnNumberLog : "対数（LOG）" := NumberFact.log
reading_noun fnNumberLog10 : "常用対数（LOG10）" := NumberFact.log10
reading_noun fnNumberCos : "余弦（COS）" := NumberFact.cos
reading_noun fnNumberCosh : "双曲線余弦（COSH）" := NumberFact.cosh
reading_noun fnNumberAcos : "逆余弦（ACOS）" := NumberFact.acos
reading_noun fnNumberAcosh : "逆双曲線余弦（ACOSH）" := NumberFact.acosh
reading_noun fnNumberSin : "正弦（SIN）" := NumberFact.sin
reading_noun fnNumberSinh : "双曲線正弦（SINH）" := NumberFact.sinh
reading_noun fnNumberAsin : "逆正弦（ASIN）" := NumberFact.asin
reading_noun fnNumberAsinh : "逆双曲線正弦（ASINH）" := NumberFact.asinh
reading_noun fnNumberTan : "正接（TAN）" := NumberFact.tan
reading_noun fnNumberTanh : "双曲線正接（TANH）" := NumberFact.tanh
reading_noun fnNumberAtan : "逆正接（ATAN）" := NumberFact.atan
reading_noun fnNumberAtanh : "逆双曲線正接（ATANH）" := NumberFact.atanh
reading_noun fnNumberAtan2 : "2 引数の逆正接（ATAN2）" := NumberFact.atan2
reading_noun fnNumberSec : "正割（SEC）" := NumberFact.sec
reading_noun fnNumberSech : "双曲線正割（SECH）" := NumberFact.sech
reading_noun fnNumberCsc : "余割（CSC）" := NumberFact.csc
reading_noun fnNumberCsch : "双曲線余割（CSCH）" := NumberFact.csch
reading_noun fnNumberCot : "余接（COT）" := NumberFact.cot
reading_noun fnNumberCoth : "双曲線余接（COTH）" := NumberFact.coth
reading_noun fnNumberRoundEven : "偶数への丸め（ROUND の ROUND_HALF_EVEN）" := NumberFact.roundMode true
reading_noun fnNumberRoundAway : "四捨五入（ROUND の ROUND_HALF_AWAY_FROM_ZERO）" := NumberFact.roundMode false

end Flowtract.Words
