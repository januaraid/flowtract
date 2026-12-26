import Flowtract.Words.Functions.Base
import Flowtract.GoogleSql.Core.Rel

/-! # Flowtract.Words.Functions.Agg — words for the aggregate functions of `Core.Agg`, their modifiers, window frames and window functions -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

/-! ## Aggregate functions -/

reading_noun aggLibWord : "一覧の集計関数" := AggLib
reading_phrase aggLib (f : AggLib) : "集計関数：{f}" := AggFn.lib f
reading_phrase aggOfMods (m : AggMods) (a : AggFn) : "指定{m}で選んだ行に対する{a}" := AggFn.of m a
reading_noun fnAggCountIf : "条件に合う件数（COUNTIF）" := AggLib.countIf
reading_phrase fnAggExactSum (t : SqlType) : "型{t}の、丸めの無い合計（SUM）" := AggLib.exactSum t
reading_phrase fnAggExactAvg (t : SqlType) : "型{t}の平均（AVG）" := AggLib.exactAvg t
reading_phrase fnAggBits (o : BitOp) : "ビットごとの集計：{o}" := AggLib.bits o
reading_noun fnAggBitAnd : "論理積（BIT_AND）" := BitOp.and
reading_noun fnAggBitOr : "論理和（BIT_OR）" := BitOp.or
reading_noun fnAggBitXor : "排他的論理和（BIT_XOR）" := BitOp.xor
reading_phrase fnAggExtreme (m : Bool) (t : SqlType) : "型{t}の端の値（MAX か：{m}、偽なら MIN）" := AggLib.extreme m t
reading_noun fnAggConcat : "配列の連結（ARRAY_CONCAT_AGG）" := AggLib.concat
reading_phrase fnAggJoin (b : Bool) : "区切りを挟んだ連結（STRING_AGG、BYTES か：{b}）" := AggLib.join b
reading_noun fnAggOpenSum : "浮動小数点数の合計（SUM）" := AggLib.openSum
reading_noun fnAggOpenAvg : "浮動小数点数の平均（AVG）" := AggLib.openAvg
reading_noun fnAggOpenAvgInterval : "期間の平均（AVG）" := AggLib.openAvgInterval
reading_phrase fnAggStat (s : Stat) : "統計の集計：{s}" := AggLib.stat s
reading_noun fnAggVarPop : "母分散（VAR_POP）" := Stat.varPop
reading_noun fnAggVarSamp : "標本分散（VAR_SAMP）" := Stat.varSamp
reading_noun fnAggStddevPop : "母標準偏差（STDDEV_POP）" := Stat.stddevPop
reading_noun fnAggStddevSamp : "標本標準偏差（STDDEV_SAMP）" := Stat.stddevSamp
reading_phrase fnAggPairStat (s : PairStat) : "2 つの値の統計の集計：{s}" := AggLib.pairStat s
reading_noun fnAggCorr : "相関係数（CORR）" := PairStat.corr
reading_noun fnAggCovarPop : "母共分散（COVAR_POP）" := PairStat.covarPop
reading_noun fnAggCovarSamp : "標本共分散（COVAR_SAMP）" := PairStat.covarSamp
reading_noun fnAggApproxCount : "異なる値のおおよその数（APPROX_COUNT_DISTINCT）" := AggLib.approxCount
reading_phrase fnAggApproxQuantiles (t : SqlType) : "型{t}のおおよその分位の境目（APPROX_QUANTILES）" := AggLib.approxQuantiles t
reading_phrase fnAggApproxTopCount (t : SqlType) : "型{t}の、おおよそ件数の多い値（APPROX_TOP_COUNT）" := AggLib.approxTopCount t
reading_phrase fnAggApproxTopSum (t w : SqlType) : "型{t}の、重み（型{w}）の合計がおおよそ大きい値（APPROX_TOP_SUM）" := AggLib.approxTopSum t w
reading_phrase fnAggSketch (s : Sketch) : "スケッチの集計：{s}" note "スケッチは、多くの値を小さくまとめた BYTES の値。" := AggLib.sketch s
reading_noun fnAggHllInit : "異なる値を数えるスケッチの作成（HLL_COUNT.INIT）" := Sketch.hllInit
reading_noun fnAggHllMerge : "スケッチを合わせた異なる値の数（HLL_COUNT.MERGE）" := Sketch.hllMerge
reading_noun fnAggHllMergePartial : "異なる値を数えるスケッチの統合（HLL_COUNT.MERGE_PARTIAL）" := Sketch.hllMergePartial
reading_noun fnAggKllInitInt : "整数の分位のスケッチの作成（KLL_QUANTILES.INIT_INT64）" := Sketch.kllInitInt
reading_noun fnAggKllInitFloat : "浮動小数点数の分位のスケッチの作成（KLL_QUANTILES.INIT_FLOAT64）" := Sketch.kllInitFloat
reading_noun fnAggKllMergePartial : "分位のスケッチの統合（KLL_QUANTILES.MERGE_PARTIAL）" := Sketch.kllMergePartial
reading_noun fnAggKllMergeInt : "スケッチを合わせた整数の分位の境目（KLL_QUANTILES.MERGE_INT64）" := Sketch.kllMergeInt
reading_noun fnAggKllMergeFloat : "スケッチを合わせた浮動小数点数の分位の境目（KLL_QUANTILES.MERGE_FLOAT64）" := Sketch.kllMergeFloat
reading_noun fnAggKllPointInt : "スケッチを合わせた整数の 1 つの分位（KLL_QUANTILES.MERGE_POINT_INT64）" := Sketch.kllPointInt
reading_noun fnAggKllPointFloat : "スケッチを合わせた浮動小数点数の 1 つの分位（KLL_QUANTILES.MERGE_POINT_FLOAT64）" := Sketch.kllPointFloat

/-! ## Modifiers of an aggregate call -/

reading_noun aggModsWord : "集計の指定" note "DISTINCT、IGNORE NULLS、HAVING MAX と HAVING MIN、ORDER BY、LIMIT。" := AggMods
reading_phrase aggModsMk (n : Nat) (d i : Bool) (h : Option Bool) (o : List Dir) (l : Option Nat) :
    "引数の数：{n}、DISTINCT：{d}、IGNORE NULLS：{i}、HAVING（真なら MAX）：{h}、順序：{o}、上限：{l}からなる集計の指定" := AggMods.mk n d i h o l
reading_phrase aggModsApply (m : AggMods) (rows : List Row) : "行{rows}から指定{m}で選んだ引数の行" := m.apply rows
reading_phrase aggFnExternal (a : AggFn) : "{a}が、契約を宣言した外部の集計関数かどうか" := a.external

/-! ## Window frames and window functions -/

reading_noun bndWord : "窓の範囲の端" := Bnd
reading_noun bndFree : "端なし（UNBOUNDED）" := Bnd.free
reading_noun bndCur : "現在の行（CURRENT ROW）" := Bnd.cur
reading_phrase bndBack (k : Nat) : "{k}だけ前（PRECEDING）" := Bnd.back k
reading_phrase bndAhead (k : Nat) : "{k}だけ後（FOLLOWING）" := Bnd.ahead k
reading_noun frameWord : "窓の範囲" note "行の位置で数えるもの（ROWS）と、順序のキーの値で数えるもの（RANGE）。" := Core.Frame
reading_phrase frameMk (r : Bool) (a b : Bnd) : "{a}から{b}までの窓の範囲（RANGE か：{r}、偽なら ROWS）" := Core.Frame.mk r a b
reading_phrase frameRange (f : Core.Frame) : "{f}が RANGE かどうか" := f.range
reading_phrase frameLo (f : Core.Frame) : "{f}の始まりの端" := f.lo
reading_phrase frameHi (f : Core.Frame) : "{f}の終わりの端" := f.hi
reading_phrase frameFits (f : Core.Frame) (ks : List SqlType) : "順序のキーの型が{ks}のとき、{f}が意味を持つかどうか" := f.fits ks
reading_phrase winFrame (a : AggFn) (n : Nat) (f : Core.Frame) (ds : List Dir) : "範囲{f}に対する{a}（引数{n}個、キーの向き{ds}）" := WinFn.frame a n f ds
reading_phrase winPos (p : PosFn) (n : Nat) (f : Option Core.Frame) (ds : List Dir) : "区画の中の位置で決まる{p}（引数{n}個、範囲{f}、キーの向き{ds}）" := WinFn.pos p n f ds
reading_noun freshFnWord : "行ごとに新しい値を返す関数" := FreshFn
reading_noun freshRand : "乱数（RAND）" := FreshFn.rand
reading_noun freshUuid : "新しい UUID（GENERATE_UUID）" := FreshFn.uuid
reading_noun freshWrittenTimestamp : "行が書かれる時点（列の既定の値の CURRENT_TIMESTAMP）" := FreshFn.writtenTimestamp
reading_noun freshWrittenDate : "行が書かれる時点の日付（列の既定の値の CURRENT_DATE）" := FreshFn.writtenDate
reading_noun freshWrittenDatetime : "行が書かれる時点の日時（列の既定の値の CURRENT_DATETIME）" := FreshFn.writtenDatetime
reading_noun freshWrittenTime : "行が書かれる時点の時刻（列の既定の値の CURRENT_TIME）" := FreshFn.writtenTime
reading_noun freshZero : "FLOAT64 の 0 か -0 のどちらか" note "TO_JSON_STRING の引数のために、読み取りが付け加える。SQL には書けない。" := FreshFn.zero
reading_phrase freshAllows (f : FreshFn) (v : Value) : "{v}が{f}の返しうる値であるかどうか" := f.Allows v
reading_phrase freshValue (f : FreshFn) (v : Value) : "{f}の値（返しうるなら{v}、そうでなければ決まった値）" := f.value v
reading_phrase freshSample (f : FreshFn) : "{f}の返しうる値の 1 つ" := f.sample
reading_phrase freshType (f : FreshFn) : "{f}の結果の型" := f.type
reading_phrase freshIsUuid (s : String) : "{s}が、小文字で書いた乱数による UUID であるかどうか" := isUuid s
reading_phrase posFresh (f : FreshFn) : "位置によらず行ごとに新しい値を返す{f}" := PosFn.fresh f
reading_noun posFnWord : "位置で決まるウィンドウ関数" := PosFn
reading_noun posRowNumber : "行番号（ROW_NUMBER）" := PosFn.rowNumber
reading_noun posRank : "順位（RANK）" := PosFn.rank
reading_noun posDenseRank : "飛ばしの無い順位（DENSE_RANK）" := PosFn.denseRank
reading_noun posPercentRank : "順位の割合（PERCENT_RANK）" := PosFn.percentRank
reading_noun posCumeDist : "累積分布（CUME_DIST）" := PosFn.cumeDist
reading_noun posNtile : "等分した組の番号（NTILE）" := PosFn.ntile
reading_phrase posShift (b : Bool) : "離れた行の値（LAG か：{b}、偽なら LEAD）" := PosFn.shift b
reading_phrase posFirst (b : Bool) : "範囲の最初の値（FIRST_VALUE、NULL を飛ばすか：{b}）" := PosFn.first b
reading_phrase posLast (b : Bool) : "範囲の最後の値（LAST_VALUE、NULL を飛ばすか：{b}）" := PosFn.last b
reading_phrase posNth (b : Bool) : "範囲の何番目かの値（NTH_VALUE、NULL を飛ばすか：{b}）" := PosFn.nth b
reading_phrase posPercentileCont (t : SqlType) (b : Bool) : "型{t}の補間した分位の値（PERCENTILE_CONT、NULL も数えるか：{b}）" := PosFn.percentileCont t b
reading_phrase posPercentileDisc (b : Bool) : "分位にある値（PERCENTILE_DISC、NULL も数えるか：{b}）" := PosFn.percentileDisc b
reading_phrase posFramed (p : PosFn) : "{p}が窓の範囲を読むかどうか" := p.framed
reading_phrase posType (p : PosFn) (ts : List SqlType) : "引数の型が{ts}であるときの{p}の結果の型（受け付けない組なら値なし）" := p.type? ts
reading_noun spotWord : "窓の中の場所" note "区画の行の引数の値、現在の行の番号、前に来る行の数、同順位までの行の数、範囲の行の番号。" := Spot

end Flowtract.Words
