import Flowtract.Reading.Ja
import Flowtract.GoogleSql.Core.Lib.Time.Range
import Flowtract.GoogleSql.Core.Rel
import Flowtract.GoogleSql.Core.Sort
import Flowtract.GoogleSql.Core.Paths

/-!
# Words for the calendar, INTERVAL and RANGE, the comparison of values, and pipelines whose tables have a state

A day is a number, 0 for 1970-01-01 (日番号); a date and time is the number of microseconds from 1970-01-01 00:00:00.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## The calendar (`Core.Lib.Time.Calendar`) -/

reading_phrase calPartIsTime (p : TimePart) : "{p}が 1 日より短い単位かどうか" := p.isTime
reading_phrase calPartMicros (p : TimePart) : "{p}の長さ（マイクロ秒）"
  note "長さの決まっている、1 日以下の単位についてのもの。日より長い単位にも 1 日の長さを返すが、その値は使わない。" := p.micros
reading_phrase calMonthNo (d : Int) : "日番号{d}の日が属する月の通し番号"
  note "日番号は、1970-01-01 を 0 として数えた日数。月の通し番号は、年×12＋月−1。" := monthNo d
reading_phrase calMonthStart (n : Int) : "通し番号{n}の月の 1 日の日番号"
  note "月の通し番号は、年×12＋月−1。日番号は、1970-01-01 を 0 として数えた日数。" := monthStart n
reading_phrase calWeekdayNo (d : Int) : "日番号{d}の日の曜日の番号（日曜日が 0、土曜日が 6）" := weekdayNo d
reading_phrase calWeekStart (w : Weekday) (d : Int) : "{w}に始まる週のうち、日番号{d}の日を含む週の、最初の日の日番号" := weekStart w d
reading_phrase calYearStart (d : Int) : "日番号{d}の日が属する年の、1 月 1 日の日番号" := yearStart d
reading_phrase calDayOfYear (d : Int) : "日番号{d}の日が、その年の何日目か（1 月 1 日が 1）" := dayOfYear d
reading_phrase calIsoThursday (d : Int) : "日番号{d}の日を含む、月曜日に始まる週の木曜日の日番号"
  note "ISO 8601 では、週は、その木曜日の属する年のものとして数える。" := isoThursday d
reading_phrase calIsoYear (d : Int) : "日番号{d}の日の、ISO 8601 の週で数えた年"
  note "その日を含む、月曜日に始まる週の木曜日の年。暦の年と 1 つずれることがある。" := isoYear d
reading_phrase calIsoWeek (d : Int) : "日番号{d}の日の、ISO 8601 の週番号（1 から 53）" := isoWeek d
reading_phrase calIsoYearStart (d : Int) : "日番号{d}の日が属する ISO 8601 の年の、最初の日（月曜日）の日番号" := isoYearStart d
reading_phrase calWeekOfYear (w : Weekday) (d : Int) : "{w}に始まる週で数えた、日番号{d}の日の、年の中での週番号"
  note "その年で最初にその曜日になる日より前の日は 0。" := weekOfYear w d
reading_phrase calAddMonths (d n : Int) : "日番号{d}の日に{n}か月を足した日の日番号"
  note "行き先の月に同じ日が無ければ、その月の末日。" := addMonths d n
reading_phrase calShiftDate (p : TimePart) (d n : Int) : "日番号{d}の日に、{p}を単位として{n}を足した日の日番号"
  note "月、四半期、年では、行き先の月に同じ日が無ければ、その月の末日。" := shiftDate p d n
reading_phrase calTruncDate (p : TimePart) (d : Int) : "{p}の単位で切り捨てた、日番号{d}の日の日番号"
  note "その日を含む週、月、四半期、年などの、最初の日。" := truncDate p d
reading_phrase calLastDate (p : TimePart) (d : Int) : "{p}の単位で見て、日番号{d}の日を含む期間の最後の日の日番号" := lastDate p d
reading_phrase calDiffDate (p : TimePart) (a b : Int) : "{p}の境のうち、日番号{a}の日と、起点の日番号{b}の日との間にあるものの数"
  note "起点の方が後なら負。満了した年数や月数ではなく、越えた境の数。12 月 31 日から翌日の 1 月 1 日までは、年を単位として 1。" := diffDate p a b
reading_phrase calDateField (p : TimePart) (d : Int) : "日番号{d}の日から取り出した、{p}の値"
  note "曜日の番号は、日曜日が 1、土曜日が 7。" := dateField p d
reading_phrase calShiftMicros (p : TimePart) (t n : Int) : "マイクロ秒の値{t}に、{p}を単位として{n}を足した値"
  note "マイクロ秒の値は、1970-01-01 00:00:00 から数えたもの。日以上の単位では、日付だけを動かし、一日の中の時刻は変えない。" := shiftMicros p t n
reading_phrase calTruncMicros (p : TimePart) (t : Int) : "{p}の単位で切り捨てた、マイクロ秒の値{t}" := truncMicros p t
reading_phrase calDiffMicros (p : TimePart) (a b : Int) : "{p}の境のうち、マイクロ秒の値{a}と、起点の値{b}との間にあるものの数"
  note "起点の方が後なら負。経過した時間ではなく、越えた境の数。" := diffMicros p a b
reading_phrase calMicrosField (p : TimePart) (t : Int) : "マイクロ秒の値{t}から取り出した、{p}の値"
  note "ミリ秒とマイクロ秒は、1 秒に満たない部分だけの値。" := microsField p t
reading_phrase calTruncTotal (p : TimePart) : "{p}の単位での日付の切り捨てが、日付の範囲を決して出ないかどうか"
  note "月曜日のほかの曜日に始まる週だけは、最初の日が 0001-01-01 より前になることがある。" := p.truncTotal
reading_phrase calLastTotal (p : TimePart) : "{p}の単位での最後の日が、日付の範囲を決して出ないかどうか"
  note "週と ISO 8601 の年では、最後の日が 9999-12-31 より後になることがある。" := p.lastTotal

/-! ## Functions given by a table and a calculation (`Core.Lib.Time.Checked`) -/

reading_phrase ckCalculated (total : Bool) (u : SqlType) (r : Except Core.Fault Datum) :
    "計算の結果{r}は、結果の型{u}と、失敗しない関数かどうかの別{total}に合っている"
  note "値が得られたとき、失敗しない関数なら、その値は結果の型を持つ。値が得られないのは、失敗しうる関数だけで、その理由は引数の型の間違いではない。失敗しうる関数の値は、型の範囲を出ていてもよく、範囲は後で確かめる。" := Calculated total u r
reading_phrase ckFamily {F : Type} [Checked F] : "引数の型の表と計算から組み立てた、関数の厳密な意味"
  note "引数に NULL が 1 つでもあれば NULL。計算した値が結果の型の範囲に無ければ、桁あふれのエラー。" := (Checked.family : Family F)

/-! ## INTERVAL (`Core.Lib.Time.Interval`) -/

reading_phrase ivMakesInterval (p : TimePart) : "{p}が、INTERVAL を作れる単位かどうか"
  note "年、四半期、月、週（WEEK）、日と、1 日より短い単位。曜日を指定した週と ISO 8601 の週は含まない。" := p.makesInterval
reading_phrase ivSameSign (k a b after : Int) : "大きい単位 1 つを小さい単位{k}個として、大きい単位の数{a}と小さい単位の数{b}の符号をそろえた組（さらに下の端数は{after}）"
  note "表す長さは変わらない。小さい単位の数が 0 のときは、さらに下の端数の符号と比べる。" := sameSign k a b after
reading_phrase ivAddInterval (t m d u : Int) : "マイクロ秒の値{t}に、{m}か月、{d}日、{u}ナノ秒の順に足した値"
  note "マイクロ秒より細かい部分があれば、失敗。この失敗は、BigQuery での観察だけによる。月を足した値か日を足した値が日付と時刻の範囲を出れば、失敗。最後の部分まで足した値が範囲にあるかどうかは、ここでは見ない。" := addInterval t m d u
reading_phrase ivAddDuration (t m d u : Int) : "TIMESTAMP のマイクロ秒の値{t}に、{m}か月、{d}日、{u}ナノ秒の INTERVAL を足した値"
  note "TIMESTAMP には、月を含む INTERVAL も、マイクロ秒より細かい INTERVAL も足せず、失敗になる。日を足した値が日付と時刻の範囲を出たときも、失敗。1 日は 24 時間とする。" := addDuration t m d u
reading_phrase ivBucketStart (x o w : Int) : "{x}を含む区間の始まり（{o}を起点に、幅{w}ごとに区切る）" := bucketStart x o w
reading_phrase ivIsLastDay (d : Int) : "日番号{d}の日が、月の末日かどうか" := isLastDay d
reading_phrase ivMonthBucket (x o w : Int) : "マイクロ秒の値{x}を含む区間の始まり（{o}を起点に、{w}か月ごとに区切る）"
  note "区間は、起点と同じ日と時刻に始まる。その日の無い月では、末日に始まる。" := monthBucket x o w
reading_phrase ivCivilBucket (x o m d u : Int) : "マイクロ秒の値{x}を含む区間の始まり（{o}を起点に、{m}か月、{d}日、{u}ナノ秒の幅で区切る）"
  note "幅は、月、日、ナノ秒のうち 1 つだけが正で、ほかの 2 つは 0 で、マイクロ秒より細かくないもの。そうでなければ失敗。" := civilBucket x o m d u
reading_phrase ivBucketOrigin : "起点を指定しないときの、区切りの起点の日番号（1950-01-01）" := bucketOrigin
reading_phrase ivPartOf (f : IntervalFn) : "INTERVAL の{f}が、1 つの数から INTERVAL を作るときの単位（そのような作成でなければ値なし）" := f.part?
reading_phrase ivCtorOf (f : IntervalFn) : "INTERVAL の{f}の、Lean での表記" := f.ctor

/-! ## RANGE (`Core.Lib.Time.Range`) -/

reading_phrase rgOfType (t : SqlType) : "両端の型が{t}である RANGE の、端の型の別（RANGE の端になれない型なら値なし）" := RangeOf.of? t
reading_phrase rgPoint (d : Datum) : "{d}の日番号かマイクロ秒の値（DATE、DATETIME、TIMESTAMP の値でなければ値なし）" := d.point
reading_phrase rgLaterStart (a b : Option Int) : "始まり{a}と始まり{b}のうち、遅い方"
  note "始まりの「値なし」は、限りが無いことを表す。片方だけが値なしなら、もう片方。" := laterStart a b
reading_phrase rgEarlierStop (a b : Option Int) : "終わり{a}と終わり{b}のうち、早い方"
  note "終わりの「値なし」は、限りが無いことを表す。片方だけが値なしなら、もう片方。" := earlierStop a b
reading_phrase rgStartWithin (a c : Option Int) : "外側の始まり{a}より、内側の始まり{c}が前にならないかどうか"
  note "始まりの「値なし」は、限りが無いことを表す。" := startWithin a c
reading_phrase rgStopWithin (b d : Option Int) : "外側の終わり{b}より、内側の終わり{d}が後にならないかどうか"
  note "終わりの「値なし」は、限りが無いことを表す。" := stopWithin b d
reading_phrase rgStepped (r : RangeOf) (a m d u : Int) (k : Nat) : "{r}の始まりの値{a}から、{m}か月、{d}日、{u}ナノ秒の幅を{k}回進めた値"
  note "いつも始まりから数えるので、短い月で末日に寄せたずれは、次の月に残らない。DATE では、日より細かい幅は使わない。" := stepped r a m d u k
reading_phrase rgStepOk (r : RangeOf) (m d u : Int) : "{r}の範囲を区切る幅として、{m}か月、{d}日、{u}ナノ秒を受け付けるかどうか"
  note "負の部分が無く、全体が 0 でなく、月とほかの部分を混ぜず、マイクロ秒より細かくないもの。DATE では日より細かい部分を、TIMESTAMP では月を、含まないもの。" := stepOk r m d u
reading_phrase rgOfs : "RANGE の端になれる型の一覧（DATE、DATETIME、TIMESTAMP）" := RangeFn.ofs
reading_phrase rgForms (f : RangeFn) : "RANGE の{f}が取る、引数の型の並びの一覧" := f.forms
reading_phrase rgSplitOf (r : RangeOf) (a b m d u : Int) (last : Bool) :
    "{r}の{a}から{b}の前までの範囲を、{m}か月、{d}日、{u}ナノ秒の幅で区切った RANGE の配列（最後の半端な部分を含めるか：{last}）"
  note "幅が受け付けられないものか、配列が長すぎれば、エラー。" := RangeFn.splitOf r a b m d u last
reading_phrase rgFnOf (f : RangeFn) : "RANGE の{f}に指定された、端の型の別（指定の無い関数なら値なし）"
  note "始まりの取り出し、終わりの取り出し、幅ごとの分割だけが、端の型の指定を持つ。" := f.of?
reading_phrase rgOfCtor (r : RangeOf) : "RANGE の端の型{r}の、Lean での表記" := RangeFn.ofCtor r
reading_phrase rgCtorOf (f : RangeFn) : "RANGE の{f}の、Lean での表記" := f.ctor

/-! ## Pipelines whose tables have a state (`Core.Paths`) -/

reading_noun stBranch : "ノードの実行の場合" note "1 回の実行で、実行の前にそのノードのテーブルがあるかどうかと、全件更新が求められているかどうかの組。" := Core.Branch
reading_phrase stBranchPresent (b : Core.Branch) : "{b}で、実行の前にテーブルがあるかどうか" := b.present
reading_phrase stBranchRefresh (b : Core.Branch) : "{b}で、全件更新が求められているかどうか" := b.refresh
reading_phrase stBranchMk (p r : Bool) : "実行の前のテーブルの有無が{p}、全件更新の求めの有無が{r}である場合" := Core.Branch.mk p r
reading_noun stUpdate : "状態依存のノードの定義"
  note "実行の前に自分のテーブルがあるかどうかで処理の変わるノード（増分更新のテーブルなど）の定義。列の型と、テーブルがまだ無いとき、あるとき、全件更新のときのそれぞれに実行する文の並び。" := Core.Update
reading_phrase stUpdateCols (u : Core.Update) : "{u}のテーブルの列の型" note "実行の前の状態も、実行の後の内容も、この型の列を持つ。" := u.cols
reading_phrase stUpdateCreate (u : Core.Update) : "{u}の、テーブルがまだ無いときに実行する文の並び" := u.create
reading_phrase stUpdateUpdate (u : Core.Update) : "{u}の、テーブルがあるときに実行する文の並び" note "実行の前のテーブルの内容を読んでよい。" := u.update
reading_phrase stUpdateRefresh (u : Core.Update) : "{u}の、全件更新のときに実行する文の並び（全件更新が許されていなければ値なし）" := u.refresh
reading_phrase stUpdateRebuild (u : Core.Update) : "{u}の、テーブルがあるときの全件更新だけに実行する、別の文の並び（無ければ値なし）"
  note "実行の前のテーブルの内容を読んでよい。値なしなら、テーブルの有無によらず、同じ全件更新の文を実行する。" := u.rebuild
reading_phrase stUpdateMk (ts : List SqlType) (c u : Core.Segment) (r w : Option Core.Segment) :
    "列の型：{ts}、作成の文：{c}、更新の文：{u}、全件更新の文：{r}、テーブルがあるときの別の全件更新の文：{w}からなる、状態で処理の変わるノードの定義" := Core.Update.mk ts c u r w
reading_noun stStage : "パイプラインのノードの処理" note "作り直すテーブル、論理ビュー、マテリアライズドビュー、複数の文を順に実行する処理、実行の前の状態で処理が変わるテーブルのどれか。" := Core.Stage
reading_phrase stStageTable (q : Rel) (ts : List SqlType) : "{q}の結果（列の型は{ts}）で毎回作り直すテーブル" := Core.Stage.table q ts
reading_phrase stStageView (q : Rel) (ts : List SqlType) : "{q}を定義とする、パイプラインの論理ビュー（列の型は{ts}）" := Core.Stage.view q ts
reading_phrase stStageScript (s : Core.Segment) (outs : List Core.Output) : "文の並び{s}を順に実行する処理（後のノードが読めるテーブル：{outs}）"
  note "自分のテーブルの、実行の前の内容は読まない。後のノードが読めるテーブルが無ければ、文が成功することだけに意味がある。" := Core.Stage.script s outs
reading_noun stMade : "スクリプトの文が作るテーブル" note "問い合わせ、結果の列の型の並びと、あれば、文を実行する条件。" := Core.Made
reading_phrase stMadeRel (m : Core.Made) : "{m}の問い合わせ" := m.rel
reading_phrase stMadeCols (m : Core.Made) : "{m}の列の型" := m.cols
reading_phrase stMadeMk (q : Rel) (ts : List SqlType) (g : Option Core.Gate) :
    "{q}の結果を行とする、スクリプトの文が作るテーブル（列の型は{ts}、文を実行する条件は{g}）" := Core.Made.mk q ts g
reading_phrase stMadeNode (m : Core.Made) : "{m}を、閉包のノードとして書いたもの" := m.node
reading_noun stOutput : "スクリプトの後に読めるテーブル" note "プロジェクトの中での名前、最後の内容が閉包の中で持つ名前、列の型の組。" := Core.Output
reading_phrase stOutputTable (o : Core.Output) : "{o}の、プロジェクトの中での名前" := o.table
reading_phrase stOutputVersion (o : Core.Output) : "{o}の最後の内容が、閉包の中で持つ名前" := o.version
reading_phrase stOutputCols (o : Core.Output) : "{o}の列の型" := o.cols
reading_phrase stOutputMk (t v : String) (ts : List SqlType) : "スクリプトの後に読めるテーブル（名前：{t}、最後の内容の名前：{v}、列の型：{ts}）" := Core.Output.mk t v ts
reading_phrase stOutputTold (o : Core.Output) : "{o}の、最後の内容の名前と列の型の組" := o.told
reading_phrase stDeclsSets (D : Core.Decls) (outs : List (String × List SqlType)) : "宣言{D}に、名前と列の型の組{outs}のテーブルを順に加えた宣言" := D.sets outs
reading_phrase stStageUpdate (u : Core.Update) : "{u}のとおりに、実行の前の状態で処理が変わるテーブル" := Core.Stage.kept u
reading_noun stStages : "パイプラインのノードの並び" note "ノードの名前と処理の組を、依存の順に並べたもの。" := Core.Stages
reading_phrase stSegmentOf (u : Core.Update) (b : Core.Branch) : "{u}が、{b}に実行する文の並び"
  note "全件更新が求められても、許されていなければ、ふつうの実行をする。ふつうの実行では、テーブルがあれば更新の文、無ければ作成の文。全件更新では、テーブルがあって、そのための別の文があれば、それ。" := u.segment b
reading_phrase stStateOf (x : Core.Stage) : "{x}の、状態で処理の変わるノードとしての定義（そのようなノードでなければ値なし）" := x.state?
reading_phrase stStateDecls (es : Core.Stages) (p : String → Core.Branch) (D : Core.Decls) :
    "{es}のうち状態で処理の変わるノードについて、場合が{p}のとおりのときに実行の前にあるテーブルを、{D}に加えた宣言" := Core.Stages.stateDecls es p D
reading_phrase stReadsOnUpdate (x : Core.Stage) : "{x}が、テーブルがあるときの更新の文と、そのための別の全件更新の文で読むテーブルの名前の一覧"
  note "同じ並びの前の文が作ったテーブルと、作成の文や全件更新の文だけが読むテーブルは含まない。状態で処理が変わるノードでなければ空。" := Core.Stages.readsOnUpdate x
reading_phrase stSchemaOf (es : Core.Stages) (n : String) : "{es}のノード{n}が作るテーブルかビューの列の型（そのノードが無いか、自分の名前のテーブルを作らなければ値なし）" := Core.Stages.schemaOf es n
reading_phrase stSegmentSizes (vs : Core.Views) (s : Core.Segment) : "ビュー{vs}を読む文の並び{s}で測りうる大きさの種類の一覧"
  note "件数など、INT64 に収まることが前提になる大きさの種類。" := Core.Stages.segmentSizes vs s
reading_phrase stGrow (D : Core.Decls) (vs : Core.Views) (n : String) (x : Core.Stage) :
    "宣言{D}とビュー{vs}に、ノード{n}（{x}）が作るものを加えた、後のノードから読める宣言とビューの組" := Core.Stages.grow D vs n x
reading_phrase stCulprit (D : Core.Decls) (vs : Core.Views) (es : Core.Stages) :
    "宣言{D}とビュー{vs}のもとで、{es}のうち最初に型の付かないノードの名前と理由（どのノードにも型が付けば値なし）" := Core.Stages.culprit D vs es

/-! ## Window functions (`Core.Rel`) -/

reading_phrase winArgsWords (n : Nat) (rows : List Row) : "初めの{n}列だけにした{rows}の各行（ウィンドウ関数の引数）" := winArgs n rows
reading_phrase winKeyWords (n : Nat) (rows : List Row) (j : Nat) : "初めの{n}列を除いた、{rows}の位置{j}の行の値（ウィンドウ関数の順序のキー）" := winKey n rows j
reading_phrase frameOfWords (n : Nat) (fr : Core.Frame) (ds : List Dir) (rows : List Row) (i : Nat) :
    "引数{n}列、範囲{fr}、並べる向き{ds}で、区画の行{rows}の位置{i}の行に対してウィンドウ関数が見る、引数の行の一覧"
  note "区画の行は、引数の列の後に順序のキーの列を持ち、順序のとおりに並んでいるもの。" := frameOf n fr ds rows i

/-! ## Choices of an order (`Core.Rel`) -/

reading_phrase shTagged {α : Type} (o : Nat → Shuffle α) : "行の番号ごとの並べ方{o}を 1 つにまとめた並べ方"
  note "並べ方は、一覧の並べ替え方と、値の定まらない集計関数が返す値を選んだもの。まとめたものは、それ自体では並べ替えず、番号を指定すると、その番号の並べ方になる。" := Shuffle.tagged o

/-! ## Order and equality of values (`Core.Scalar`, `Core.Sort`) -/

reading_phrase scDaysFromCivil (y m d : Int) : "西暦{y}年{m}月{d}日の日番号"
  note "日番号は、1970-01-01 を 0 として数えた日数。実際には無い月や日を渡すと、別の日の番号になる。" := daysFromCivil y m d
reading_phrase scIntervalNanos (m d u : Int) : "比べるために 1 つの数にした、{m}か月、{d}日、{u}ナノ秒の長さ（ナノ秒）"
  note "1 か月を 30 日、1 日を 24 時間とする。したがって、1 か月と 30 日は等しい。" := intervalNanos m d u
reading_phrase scIntervalQuotient (m d u n : Int) : "{m}か月、{d}日、{u}ナノ秒の INTERVAL を{n}で割った、ナノ秒までの商"
  note "割り切れない月は 30 日、割り切れない日は 24 時間として、小さい部分に送る。どの割り算も 0 に近い方へ切り捨てる。" := intervalQuotient m d u n
reading_phrase scDividedInterval (m d u n : Int) : "{m}か月、{d}日、{u}ナノ秒の INTERVAL を{n}で割り、マイクロ秒に切り捨てた商"
  note "割り切れない月は 30 日、割り切れない日は 24 時間として、小さい部分に送る。どの割り算も 0 に近い方へ切り捨て、最後の部分はマイクロ秒の整数倍にする。" := dividedInterval m d u n
reading_phrase scStartLt (a b : Option Int) : "RANGE の始まり{a}が、始まり{b}より前かどうか" note "始まりの「値なし」は限りが無いことを表し、どの始まりよりも前。" := startLt a b
reading_phrase scStopLt (a b : Option Int) : "RANGE の終わり{a}が、終わり{b}より前かどうか" note "終わりの「値なし」は限りが無いことを表し、どの終わりよりも後。" := stopLt a b
reading_phrase scRangeLt (a b c d : Option Int) : "{a}から{b}までの RANGE が、{c}から{d}までの RANGE より、順序で前かどうか"
  note "始まりで比べ、同じなら終わりで比べる。" := rangeLt a b c d
reading_phrase scBytesLt (a b : List UInt8) : "バイト列{a}が、バイト列{b}より順序で前かどうか" note "先頭から 1 バイトずつ、数として比べる。" := bytesLt a b
reading_phrase scBothTrue (a b : Except Core.Err Value) : "比較の結果{a}と{b}の、エラーも含めた AND"
  note "どちらかがエラーならエラー。片方が FALSE でも、エラーは消えない。" := bothTrue a b
reading_phrase scEqFields (xs ys : List Value) : "STRUCT の欄の値{xs}と{ys}を、並びの順に比べた結果"
  note "等しくない値の組があれば FALSE、無くて NULL を含む組があれば NULL、どれも等しければ TRUE。欄の数が違うか、= で比べられない型の値の組があれば、エラー。欄の名前は見ない。" := eqFields xs ys
reading_phrase scEqCell (x y : Option Datum) : "STRUCT の 1 つの欄の値{x}と{y}を比べた結果（どちらかが NULL なら NULL）" := eqCell x y
reading_phrase scEqDatum (x y : Datum) : "NULL でない値{x}と{y}を = で比べた結果" note "STRUCT なら欄ごとに比べ、中の NULL のために結果が NULL になることがある。" := eqDatum x y
reading_phrase scEqual (vs : List Value) : "2 つの引数{vs}を = で比べた結果"
  note "どちらかが NULL なら NULL。STRUCT は欄ごとに比べる。= で比べられない型の組はエラー。" := Core.equal vs
reading_phrase scEqualAnswer (a b : Value) : "{a}と{b}を = で比べた TRUE か FALSE の答え（NULL かエラーなら値なし）" := equal? a b
reading_phrase scEquatable (t : SqlType) : "{t}が = で比べられる型かどうか" note "大小を比べられる型と、そのような型の欄だけからなる STRUCT。配列、JSON、GEOGRAPHY は含まない。" := t.equatable
reading_phrase scEquatableField (f : String × SqlType) : "STRUCT の欄{f}の型が = で比べられるかどうか" := SqlType.equatableField f
reading_phrase scEquatableAll (fs : List (String × SqlType)) : "STRUCT の欄{fs}の型が、どれも = で比べられるかどうか" := SqlType.equatableAll fs
reading_phrase scPlainTypes : "配列と STRUCT のほかの型の一覧" := plainTypes
reading_phrase scListedTypes : "関数の一覧に引数として挙げる型の一覧" note "配列と STRUCT のほかの型と、それらの配列。" := listedTypes
reading_phrase soBytesKey (bs : List UInt8) : "並べ替えのために、1 バイトを 1 文字にしたバイト列{bs}の文字列" := bytesKey bs
reading_phrase soRangeKey (a b : Option Int) : "並べ替えのために 1 つの数にした、{a}から{b}までの RANGE"
  note "始まりの順、同じなら終わりの順になる数。始まりに限りが無ければ最も前、終わりに限りが無ければ最も後。" := rangeKey a b

/-! ## Constants (`Core.Value`) -/

reading_phrase cnDayMicros : "1 日の長さ（マイクロ秒）" := dayMicros
reading_phrase cnNumericMax : "NUMERIC の最大値（10 の −9 乗を 1 とする整数）" note "NUMERIC の最小値は、この値の符号を反転したもの。" := numericMax
reading_phrase cnBignumericMin : "BIGNUMERIC の最小値（10 の −38 乗を 1 とする整数）" := bignumericMin
reading_phrase cnBignumericMax : "BIGNUMERIC の最大値（10 の −38 乗を 1 とする整数）" := bignumericMax

end Flowtract.Words
