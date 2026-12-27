import Flowtract.Words.Functions.Base
import Flowtract.GoogleSql.Core.Rel
import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.Examples.Fixtures
import Flowtract.Assess.Once

/-! # Flowtract.Words — words for the definitions of the aggregate functions (`Core.Agg`), the request for the syntax tree of a script, the model of the example pipeline, and the statements `flowtract assess` converts once per run

The names of the functions themselves (`AggLib` and its cases) and the modifiers `AggMods` have their words in
`Flowtract.Words.Functions.Agg`; here are the definitions a reader meets when one of them is unfolded. -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## `Flowtract.Assess.Once` -/

reading_noun oncSeen (ds : Proto.Descriptors) (cs : List Translate.ContractDecl) : "ノード 1 つを見た結果と、そこで使った変換（メッセージ型の表は{ds}、契約は{cs}）"
  note "解析器への要求がまだ残っているか、ノードを読み終えたかのどちらか。" := Assess.Seen ds cs
reading_phrase oncSeenWait {ds : Proto.Descriptors} {cs : List Translate.ContractDecl} (rs : List Translate.Request) :
    "ノードを見た結果、解析器への要求{rs}がまだ残っていること" := (Assess.Seen.wait rs : Assess.Seen ds cs)
reading_phrase oncSeenDone {ds : Proto.Descriptors} {cs : List Translate.ContractDecl} (y : Assess.Ready ds cs) (cols : List (String × SqlType)) (ex : List Translate.Exchange) :
    "ノードを見た結果、{y}を読み終えたこと（出力の列は{cols}、解析器とのやりとりの記録は{ex}）" := Assess.Seen.done y cols ex
reading_phrase oncAtReading {ds : Proto.Descriptors} {cs : List Translate.ContractDecl} (y : Assess.Ready ds cs) :
    "{y}を、読んだ時点の結果をテーブルに写し取る形にしたもの"
  note "論理ビューだけが変わる。ほかのノードは、そのままである。" := y.atReading
reading_phrase oncQueryStep {sha : ByteArray → String} {ds : Proto.Descriptors} {cs : List Translate.ContractDecl} (once : String → Option (Assess.Once ds cs))
    (keep : String → Option (Assess.Kept sha ds cs)) (look : String → Option Translate.Response) (responses : List Translate.Response)
    (p : Assess.Partial ds cs) (tables : List Schema.Table) (x : Translate.Mentioned) :
    "1 つの問い合わせからなるノード{x}を見た結果（途中の状態は{p}、読めるテーブルは{tables}、1 回だけ行った変換は{once}、計算済みの要求と識別値は{keep}、答えは{responses}、答えを引く関数は{look}、進めなければ理由）"
  note "1 回だけ行った変換が、同じ SQL と同じ答えについてのもので、いま見えるテーブルにも合えば、それを使う。そうでなければ、読んで変換する。" := Assess.queryStep once keep look responses p tables x
reading_phrase oncSingleConv (C : Core.Decls) (vs : Core.Views) (taken : Bool) (n : String) (v k : Bool) (names : List String) (found : List (String × SqlType)) (r : Core.Rel) :
    "変換済みの計画{r}と列{found}から作る、ノード{n}の変換結果（論理ビューか：{v}、行を値を変えずに渡すか：{k}、出力の列名：{names}、保存されたテーブルの宣言：{C}、それまでのビュー：{vs}、同じ名前のテーブルが既にあるか：{taken}）"
  note "同じ名前のテーブルが既にある、読むテーブルが無い、ビューを組み込むと列の型が変わる、列の名前と型の数が合わない、のどれかなら、断る理由になる。" := Assess.singleConv C vs taken n v k names found r
reading_phrase oncStageConv (D : GoogleSql.Tree.Decls) (C : Core.Decls) (vs : Core.Views) (x : String × GoogleSql.Tree.Stage) :
    "名前と処理の組{x}で表したノード 1 つの変換結果（文から見える宣言：{D}、保存されたテーブルの宣言：{C}、それまでのビュー：{vs}）"
  note "変換できなければ、断る理由になる。" := Assess.stageConv D C vs x
reading_phrase oncReadyConv {ds : Proto.Descriptors} {cs : List Translate.ContractDecl} (uses : Core.Callee → Bool) (visible : String → Option GoogleSql.Tree.Layout)
    (C : Core.Decls) (vs : Core.Views) (y : Assess.Ready ds cs) :
    "読み終えたノード{y}の変換結果（文から見えるテーブル：{visible}、使う契約の相手：{uses}、保存されたテーブルの宣言：{C}、それまでのビュー：{vs}）"
  note "1 回だけ行った変換が、見えるテーブルと契約に合えば、その結果を使う。変換できなければ、断る理由になる。" := Assess.readyConv uses visible C vs y
reading_phrase oncStagesConv {ds : Proto.Descriptors} {cs : List Translate.ContractDecl} (uses : Core.Callee → Bool) (visible : String → Option GoogleSql.Tree.Layout)
    (C : Core.Decls) (vs : Core.Views) (ys : List (Assess.Ready ds cs)) :
    "読み終えたノードの並び{ys}を順に変換した結果の一覧（文から見えるテーブル：{visible}、使う契約の相手：{uses}、保存されたテーブルの宣言：{C}、それまでのビュー：{vs}）"
  note "後のノードは、前のノードの結果を読める。1 つでも変換できなければ、断る理由になる。" := Assess.stagesConv uses visible C vs ys

/-! ## `Flowtract.Examples.Fixtures` -/

reading_noun agfExampleProgram : "例のパイプラインの形式モデル（共通の例）"
  note "対象は mart.sales。raw.orders の全行を stg.orders に、stg.orders の全行を mart.sales に書く、2 つのテーブルからなる。" := Examples.P₀

/-! ## `Flowtract.GoogleSql.Analyzer.Request` -/

reading_phrase agfScriptRequest (s : Analyzer.Settings) (sql : String) : "設定{s}で、スクリプト{sql}の構文木を解析器に求める要求"
  note "スクリプトは、いくつかの文の並び。テーブルの宣言は渡さず、名前と型は解決されない。" := Analyzer.scriptRequest s sql

/-! ## `Flowtract.GoogleSql.Core.Agg.Basic` -/

reading_phrase agfKeyedField (f : String × SqlType) : "欄{f}の型の値を、値そのもので組に分けられるかどうか" := SqlType.keyedField f
reading_phrase agfKeyedAll (fs : List (String × SqlType)) : "欄{fs}のどの型の値も、値そのもので組に分けられるかどうか"
  note "STRUCT の欄について調べる。欄が無ければ真。" := SqlType.keyedAll fs

/-! ## `Flowtract.GoogleSql.Core.Agg.Entry` -/

reading_noun agfEntryWord : "集計関数の定義" note "結果の型の決め方、計算の仕方、測る大きさの種類、失敗しないために満たすべき条件からなる。" := AggEntry
reading_phrase agfEntryMk (n : String) (s : List SqlType → Option SqlType) (r : Value → List Row → EDen) (z : List SizeKind) (c : List Row → Prop) :
    "関数名：{n}、結果の型の決め方：{s}、計算の仕方：{r}、測る大きさ：{z}、安全条件：{c}からなる集計関数の定義" := AggEntry.mk n s r z c
reading_phrase agfEntryText (e : AggEntry) : "{e}の関数名" := e.text
reading_phrase agfEntrySig (e : AggEntry) : "{e}の結果の型の決め方" := e.sig
reading_phrase agfEntrySigAt (e : AggEntry) (ts : List SqlType) : "{e}が型{ts}の引数から返す値の型（受け付けない組なら値なし）" := e.sig ts
reading_phrase agfEntryRun (e : AggEntry) : "{e}の計算の仕方" := e.run
reading_phrase agfEntryRunAt (e : AggEntry) (v : Value) (rows : List Row) : "引数の行{rows}に対する{e}の評価結果（エンジンの選ぶ値は{v}）"
  note "エンジンの選ぶ値を使うのは、値を定めきっていない関数だけ。" := e.run v rows
reading_phrase agfEntrySizes (e : AggEntry) : "{e}の測る大きさの種類の一覧" := e.sizes
reading_phrase agfEntrySafe (e : AggEntry) : "{e}の安全条件" := e.safe
reading_phrase agfEntrySafeAt (e : AggEntry) (rows : List Row) : "引数の行{rows}は、{e}の安全条件を満たす"
  note "安全条件を満たす行なら、どの順に読んでも、件数や長さが INT64 に収まらないエラーのほかには失敗しない。" := e.safe rows

reading_noun agfOpenWord : "値を定めきっていない集計関数"
  note "文書から分かることだけを定めた集計関数。浮動小数点数の合計のように足す順序で値が変わりうる関数や、近似の値を返す関数に使う。エンジンは、分かっていることに合うどの値を返してもよく、評価のたびに違う値でもよい。" := OpenAgg
reading_phrase agfOpenMk (n : String) (s : List SqlType → Option SqlType) (t : SqlType) (u m : List Row → Bool) (e : List Row → List Err)
    (c : List Row → Datum → Bool) (x : List Row → Datum) :
    "SQL の名前：{n}、引数の型から値の型への対応：{s}、値の型：{t}、NULL になる条件：{u}、NULL でもありうる条件：{m}、起こりうるエラー：{e}、値の条件：{c}、値の例：{x}からなる、値を定めきっていない集計関数" :=
  OpenAgg.mk n s t u m e c x
reading_phrase agfOpenText (o : OpenAgg) : "{o}の SQL の名前" := o.text
reading_phrase agfOpenSig (o : OpenAgg) : "{o}の引数の型から値の型への対応" := o.sig
reading_phrase agfOpenSigAt (o : OpenAgg) (ts : List SqlType) : "{o}の、引数の型{ts}に対する値の型（受け付けない組なら値なし）" := o.sig ts
reading_phrase agfOpenRet (o : OpenAgg) : "{o}の値の型" := o.ret
reading_phrase agfOpenNull (o : OpenAgg) : "{o}の NULL 条件" := o.null
reading_phrase agfOpenNullAt (o : OpenAgg) (rows : List Row) : "引数の行{rows}で、{o}の結果が NULL になるかどうか" := o.null rows
reading_phrase agfOpenFails (o : OpenAgg) : "{o}の起こりうるエラーの決め方" := o.fails
reading_phrase agfOpenFailsAt (o : OpenAgg) (rows : List Row) : "引数の行{rows}で{o}に起こりうるエラーの一覧" note "空なら失敗しない。" := o.fails rows
reading_phrase agfOpenFact (o : OpenAgg) : "{o}の値の条件" := o.fact
reading_phrase agfOpenFactAt (o : OpenAgg) (rows : List Row) (d : Datum) : "引数の行{rows}に対する{o}の結果について分かっていることに、値{d}が合うかどうか"
  note "結果が NULL でない場合に、いつも成り立つこと。何も分かっていない関数では、どの値も合う。" := o.fact rows d
reading_phrase agfOpenSample (o : OpenAgg) : "{o}の値の例の決め方" := o.sample
reading_phrase agfOpenSampleAt (o : OpenAgg) (rows : List Row) : "引数の行{rows}に対する{o}の値の例"
  note "失敗しえない行について、分かっていることに合う値があることを示すための値。実際の結果とは限らない。" := o.sample rows

/-! ## `Flowtract.GoogleSql.Core.Agg.Exact` -/

reading_phrase agfDatums (rows : List Row) : "引数の行{rows}の先頭の列にある、NULL でない値の一覧" := datums rows
reading_phrase agfSumParts (f : Int → Int) (ds : List Datum) : "値{ds}の成分にそれぞれ{f}を適用し、成分ごとに足した合計"
  note "成分は、値を作る数。NUMERIC と BIGNUMERIC では、最小の桁を単位とする数 1 つ、INTERVAL では、月、日、ナノ秒の 3 つ。いつも 3 つの数の組で表し、使わない成分は 0。" := sumParts f ds
reading_phrase agfSummed (t : SqlType) : "{t}が NUMERIC、BIGNUMERIC、INTERVAL のどれかであるかどうか" := t.summed
reading_phrase agfTotalFits (t : SqlType) (rows : List Row) : "引数の行{rows}の値は、どの順に足しても、途中で型{t}の範囲を出ない"
  note "正の数だけの合計と、負の数だけの合計が、どちらも型の範囲にあること。" := TotalFits t rows
reading_phrase agfInType (t : SqlType) (d : Datum) : "値{d}（型{t}の範囲を出ていれば桁あふれのエラー）" := inType t d
reading_phrase agfSumValue (t : SqlType) (rows : List Row) : "引数の行{rows}の値を型{t}で正確に足した合計"
  note "NULL でない値が無ければ NULL。合計が型の範囲を出ていれば桁あふれのエラー。INTERVAL では、月、日、ナノ秒をそれぞれ足す。" := sumValue t rows
reading_phrase agfAvgValue (t : SqlType) (rows : List Row) : "引数の行{rows}の値の平均（型{t}の最後の桁に四捨五入する）"
  note "正確な合計を、NULL でない値の数で割る。NULL でない値が無ければ NULL。" := avgValue t rows
reading_phrase agfSumMore (t : SqlType) (rows : List Row) : "引数の行{rows}の値を型{t}で足す途中に起こりうるエラーの一覧"
  note "足す順序によっては途中で型の範囲を出うるなら、桁あふれのエラー 1 つ。そうでなければ空。" := sumMore t rows
reading_phrase agfSumEntry (t : SqlType) : "型{t}の合計（SUM）の定義" note "NUMERIC、BIGNUMERIC、INTERVAL の引数だけを受け付ける。" := sumEntry t
reading_phrase agfAvgEntry (t : SqlType) : "型{t}の平均（AVG）の定義" note "NUMERIC と BIGNUMERIC の引数だけを受け付ける。平均は型の範囲を出ないが、足す途中で型の範囲を出うるなら、失敗しうる。" := avgEntry t
reading_noun agfBitOpWord : "ビット演算の種類" note "論理積、論理和、排他的論理和のどれか。" := BitOp
reading_phrase agfDatumBits (d : Datum) : "整数{d}を 2 の補数で表した 64 ビット" note "整数でない値では、すべて 0 のビット。" := d.bits
reading_phrase agfBitValue (o : BitOp) (rows : List Row) : "引数の行{rows}の INT64 か BYTES の値をビットごとに合わせた結果（演算は{o}、値かエラー）"
  note "NULL は除く。NULL でない値が無ければ NULL。長さの違う BYTES があれば、エラー。" := bitValue o rows
reading_phrase agfBitEntry (o : BitOp) : "ビットごとの集計の定義：{o}" := bitEntry o
reading_noun agfCountIfEntry : "条件に合う件数（COUNTIF）の定義" note "値が TRUE の行を数える。FALSE と NULL の行は数えない。" := countIfEntry
reading_phrase agfExtremeValue (m : Bool) (rows : List Row) : "引数の行{rows}の値のうち端のもの（最大か：{m}、偽なら最小）"
  note "NULL は除く。NaN があれば NaN。NULL でない値が無ければ NULL。等しいが同じでない値（FLOAT64 の 0 と -0、INTERVAL の 1 か月と 30 日など）があるときは、行の並びで先に来るもの。" := extremeValue m rows
reading_phrase agfExtremeEntry (m : Bool) (t : SqlType) : "型{t}の端の値の定義（MAX か：{m}、偽なら MIN）" note "FLOAT64 と INTERVAL の引数だけを受け付ける。" := extremeEntry m t
reading_phrase agfDatumElems (d : Datum) : "配列{d}の要素の一覧" note "配列でない値では空。" := d.elems
reading_phrase agfConcatValue (rows : List Row) : "引数の行{rows}の配列を、行の順につないだ配列"
  note "NULL の配列は除く。NULL でない配列が無ければ NULL。要素の数が INT64 に収まらなければエラー。" := concatValue rows
reading_noun agfConcatEntry : "配列の連結（ARRAY_CONCAT_AGG）の定義" := concatEntry
reading_phrase agfSepOf (rows : List Row) : "引数の行{rows}が指定する、連結の区切り" note "先頭の行の 2 つ目の引数の値。区切りの引数が無ければコンマ。" := sepOf rows
reading_phrase agfByteLists (rows : List Row) : "引数の行{rows}の先頭の列にある、NULL でない BYTES の値の一覧" := byteLists rows
reading_phrase agfAppended {α : Type} (app : α → α → α) (sep : α) (xs : List α) : "{xs}を、区切り{sep}を挟み、{app}で順につないだもの（空なら値なし）" := appended app sep xs
reading_phrase agfJoinStr (rows : List Row) : "引数の行{rows}の文字列を、区切りを挟んで行の順につないだ値"
  note "NULL の文字列は除く。NULL でない文字列が無ければ NULL。区切りが NULL ならエラー。" := joinStr rows
reading_phrase agfJoinBytes (rows : List Row) : "引数の行{rows}の BYTES の値を、区切りを挟んで行の順につないだ値"
  note "NULL の値は除く。NULL でない値が無ければ NULL。区切りの引数が無ければ、コンマの 1 バイトを挟む。区切りが NULL ならエラー。" := joinBytes rows
reading_phrase agfJoinEntry (b : Bool) : "区切りを挟んだ連結（STRING_AGG）の定義（BYTES か：{b}、偽なら STRING）"
  note "区切りが NULL の行が無ければ失敗しない。" := joinEntry b

/-! ## `Flowtract.GoogleSql.Core.Agg.Mods` -/

reading_phrase agfExtremal (m : Bool) (i : Nat) (rows : List Row) : "行{rows}のうち、位置{i}の列の値が端の値である行（最大か：{m}、偽なら最小）"
  note "HAVING MAX と HAVING MIN で残す行。位置は 0 から数える。その列が NULL の行は残らない。その列に NaN があれば、残る行は無い。" := extremal m i rows
reading_phrase agfModsKeysAt (m : AggMods) : "指定{m}の付いた引数の行で、ORDER BY のキーの列が始まる位置"
  note "位置は 0 から数える。引数の行の列は、関数に渡す引数、HAVING の値、ORDER BY のキーの順に並ぶ。" := m.keysAt
reading_phrase agfModsArranged (m : AggMods) (rows : List Row) : "行{rows}を、指定{m}の ORDER BY の順に並べたもの" := m.arranged rows
reading_phrase agfModsCut (d i : Bool) (l : Option Nat) (rows : List Row) : "行{rows}から選んだ行（IGNORE NULLS：{i}、DISTINCT：{d}、LIMIT：{l}）"
  note "先頭の値が NULL の行を除き、重複を除き、先頭から上限の数だけ取ることを、この順に行う。指定の無いものは行わない。" := AggMods.cut d i l rows
reading_phrase agfModsAccepts (m : AggMods) (ts : List SqlType) : "引数の行の列の型{ts}は、指定{m}に合う"
  note "列の数が指定に合い、DISTINCT の引数、HAVING の値、ORDER BY のキーの型が、どれも比較できる型であること。" := m.Accepts ts

/-! ## `Flowtract.GoogleSql.Core.Agg.Open` -/

reading_phrase agfDatumFinite (d : Datum) : "{d}が有限の値かどうか" note "FLOAT64 の NaN と無限大だけが有限でない。" := d.finite
reading_noun agfFloatZero : "FLOAT64 の値 0" := floatZero
reading_phrase agfDatumNonNeg (d : Datum) : "{d}が 0 以上の数かどうか" note "NaN と、数でない値は偽。INTERVAL では、月、日、ナノ秒がどれも 0 以上であること。" := d.nonNeg
reading_phrase agfDatumNonPos (d : Datum) : "{d}が 0 以下の数かどうか" note "NaN と、数でない値は偽。INTERVAL では、月、日、ナノ秒がどれも 0 以下であること。" := d.nonPos
reading_phrase agfSumFact (ds : List Datum) (d : Datum) : "浮動小数点数の値{ds}の合計や平均について分かっていることに、値{d}が合うかどうか"
  note "足す順序によらず成り立つことだけを調べる。値に NaN があれば NaN であること。NaN が無く無限大があれば、有限でないこと。どれも有限なら、有限で、値がどれも 0 以上なら 0 以上、どれも 0 以下なら 0 以下であること。" := sumFact ds d
reading_noun agfFloatNaN : "FLOAT64 の NaN" := floatNaN
reading_noun agfFloatInf : "FLOAT64 の正の無限大" := floatInf
reading_phrase agfSumSample (ds : List Datum) : "浮動小数点数の値{ds}の合計や平均について分かっていることに合う値の例"
  note "NaN、正の無限大、0 のどれか。実際の合計や平均とは限らない。" := sumSample ds
reading_phrase agfAllSmall (rows : List Row) : "引数の行{rows}が、FLOAT64 で足しても桁あふれしないと言える範囲にあるかどうか"
  note "どの値も、この行の数では、足す途中で桁あふれを起こしえない大きさであること。FLOAT64 でない値なら、いつも真。偽でも、桁あふれするとは限らない。" := allSmall rows
reading_phrase agfIntsFit (rows : List Row) : "引数の行{rows}の先頭の列の INT64 の値を、どの順に足しても、途中で INT64 の範囲を出ないかどうか"
  note "正の数だけの合計と、負の数だけの合計が、どちらも INT64 の範囲にあること。INT64 でない値は 0 と数える。" := intsFit rows
reading_phrase agfDatumTiny (n : Nat) (d : Datum) : "値{d}が、{n}個の組の相関係数の計算で桁あふれを起こしえない大きさかどうか"
  note "FLOAT64 では、有限でないか、絶対値が 2 の 200 乗より小さいこと。ほかの型の値では、いつも真。" := d.tiny n
reading_phrase agfPairFits (s : PairStat) (n : Nat) (d : Datum) : "値{d}が、{n}個の組の{s}の計算で桁あふれを起こしえない大きさかどうか" := s.fits n d
reading_phrase agfErrUnless (b : Bool) (e : Err) : "条件{b}が偽なら{e}だけ、真なら空になるエラーの一覧" := errUnless b e
reading_phrase agfNoValue (rows : List Row) : "引数の行{rows}の先頭の列が、NULL だけかどうか" note "行が無いときも真。" := noValue rows
reading_noun agfSumFloat : "浮動小数点数の合計（SUM）の定義" note "FLOAT64 の合計。値は、足す順序によって変わりうる。" := sumFloat
reading_noun agfAvgFloat : "浮動小数点数の平均（AVG）の定義" note "引数は INT64 か FLOAT64、結果は FLOAT64。値は、足す順序によって変わりうる。INT64 では、合計が途中で INT64 の範囲を出うるなら、失敗しうる。" := avgFloat
reading_noun agfAvgInterval : "期間の平均（AVG）の定義" note "値は、マイクロ秒に切り捨てた平均か、ナノ秒までの平均。NULL でない値が無ければ NULL。合計が途中で INTERVAL の範囲を出うるなら、失敗しうる。" := avgInterval
reading_phrase agfIntervalMeans (rows : List Row) : "引数の行{rows}の INTERVAL の平均としてありうる 2 つの値の組"
  note "1 つ目は、マイクロ秒に切り捨てた値、2 つ目は、ナノ秒までの値。" := intervalMeans rows
reading_noun agfStatWord : "一変数の統計の種類" note "母分散、標本分散、母標準偏差、標本標準偏差のどれか。" := Stat
reading_phrase agfStatAgg (s : Stat) : "統計の集計の定義：{s}"
  note "NULL でない値の数が足りなければ NULL（母集団についての値では 1 つ、標本からの推定値では 2 つ要る）。NaN か無限大があれば NaN（値が 1 つだけなら、母集団についての値は 0 でもよく、標本からの推定値は NULL でもよい）。ほかでは、桁あふれしないと言える範囲なら 0 以上であること、値が 1 つなら 0 であることだけが分かっている。" := statAgg s
reading_noun agfPairStatWord : "二変数の統計の種類" note "相関係数、母共分散、標本共分散のどれか。" := PairStat
reading_phrase agfPairsOf (rows : List Row) : "引数の行{rows}のうち、2 つの値がどちらも NULL でない組の一覧" := pairsOf rows
reading_phrase agfPairAgg (s : PairStat) : "2 つの値の統計の集計の定義：{s}"
  note "NULL を含む組は数えない。組の数が足りなければ NULL（母共分散では 1 つ、ほかでは 2 つ要る）。NaN か無限大があれば NaN（組が 1 つだけなら、母共分散は 0 でもよく、ほかは NULL でもよい）。ほかでは、組が 1 つの母共分散が 0 であることだけが分かっている。" := pairAgg s
reading_noun agfApproxCount : "異なる値のおおよその数（APPROX_COUNT_DISTINCT）の定義" note "0 以上であることだけが分かっている。NULL でない値が無いときの値は、文書に書かれていない。" := approxCount
reading_phrase agfNumberAt (i : Nat) (rows : List Row) : "引数の行{rows}の位置{i}の列に書かれた個数（使えなければ値なし）"
  note "先頭の行の値を読む。位置は 0 から数える。1 以上で、INT64 の最大より小さい整数だけが使える。" := numberAt i rows
reading_phrase agfNumbersAt (i most : Nat) (rows : List Row) : "引数の行{rows}のどれもが、位置{i}の列に、{most}以下の使える個数を持つかどうか"
  note "使える個数は、1 以上で、INT64 の最大より小さい整数。位置は 0 から数える。" := numbersAt i most rows
reading_phrase agfInOrder (vs : List Value) : "値{vs}が昇順に並んでいるかどうか" note "等しい値が続いてもよい。NULL は、どの値よりも前に来るものとする。" := inOrder vs
reading_phrase agfApproxQuantiles (t : SqlType) : "型{t}のおおよその分位の境目（APPROX_QUANTILES）の定義"
  note "指定した個数に 1 を足した数の要素を持つ配列で、NULL でない要素は昇順に並ぶ。引数の値に NULL が無ければ、NULL の要素は無い。どの値になるかは定めていない。行が無ければ NULL。どの値も NULL なら、NULL のことも、NULL の要素を持つ配列のこともある。" := approxQuantiles t
reading_phrase agfCounted (xs : List Value) : "{xs}の要素がどれも、値と 0 以上の数の組かどうか" := counted xs
reading_phrase agfApproxTopCount (t : SqlType) : "型{t}の、おおよそ件数の多い値（APPROX_TOP_COUNT）の定義"
  note "値と件数の組の配列。要素の数は、指定した個数以下。どの値が入り、件数がいくつかは定めていない。並ぶ順序は文書に書かれていないので、何も述べない。" := approxTopCount t
reading_phrase agfWeightsOf (rows : List Row) : "引数の行{rows}の 2 つ目の列にある、NULL でない重みの一覧" := weightsOf rows
reading_phrase agfTotalFitsBool (w : SqlType) (n : Int) (p : Int × Int × Int) : "重みの合計が型{w}の範囲にあるかどうか（整数の合計：{n}、成分ごとの合計：{p}）"
  note "INT64 では整数の合計を、ほかの型では成分ごとの合計を調べる。FLOAT64 では、いつも真。" := totalFits w n p
reading_phrase agfWeightsFit (w : SqlType) (rows : List Row) : "引数の行{rows}の重みが、型{w}の重みとして使えるかどうか"
  note "重みに負の数と NaN が無く、足しても桁あふれしないと言えること。" := weightsFit w rows
reading_phrase agfApproxTopSum (t w : SqlType) : "型{t}の、重み（型{w}）の合計がおおよそ大きい値（APPROX_TOP_SUM）の定義"
  note "値と重みの合計の組の配列。要素の数が、指定した個数以下であることだけが分かっている。" := approxTopSum t w
reading_noun agfSketchWord : "スケッチの関数の種類" note "スケッチは、多くの値を小さくまとめた BYTES の値。それを作る関数、合わせる関数、読む関数がある。" := Sketch
reading_phrase agfSketchMakes (s : Sketch) : "{s}が、値からスケッチを作る関数かどうか" note "偽なら、スケッチを読む関数。" := s.makes
reading_phrase agfSketchParamsFit (s : Sketch) (r : Row) : "引数の行{r}の、値のほかの引数が、{s}で使える範囲にあるかどうか"
  note "精度、重み、分位の個数、分位の位置についての、文書にある範囲。書かれていない引数は、範囲にあるものとする。" := s.paramsFit r

end Flowtract.Words
