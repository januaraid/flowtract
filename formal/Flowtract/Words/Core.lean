import Flowtract.GoogleSql.Core.Fails
import Flowtract.Words.Goals
import Flowtract.GoogleSql.Core.Cases.ChurnScore
import Flowtract.GoogleSql.Core.Cases.Dedup
import Flowtract.GoogleSql.Core.Cases.EarlyFailures
import Flowtract.GoogleSql.Core.Cases.Premises
import Flowtract.GoogleSql.Core.Cases.Undeclared
import Flowtract.GoogleSql.Core.Established
import Flowtract.GoogleSql.Core.Cause
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Exact
import Flowtract.GoogleSql.Core.WrittenRun
import Flowtract.GoogleSql.Core.Recur
import Flowtract.GoogleSql.Core.Settled
import Flowtract.GoogleSql.Core.Premise

/-!
# Flowtract.Words.Core — words for the SQL model

The plan of a query, its expressions and functions, external calls and their contracts, the runs of a closure, and the
examples of `Flowtract.GoogleSql.Core.Cases`. Each entry was written after reading its definition.
-/

namespace Flowtract.Words

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

/-! ## Values and types -/

reading_noun floatModel : "浮動小数点数" note "64 ビットの IEEE 754 の値。Lean の形式モデルで計算する。" := Float.Model
reading_phrase floatLe (a b : Float.Model) : "{a}が{b}以下かどうか（どちらかが NaN なら偽）" := Float.Model.le a b
reading_phrase datumDate (d : Int) : "1970-01-01 から{d}日目の日付" := Datum.date d
reading_phrase datumFloat (x : Float.Model) : "FLOAT64 の値{x}"
  note "0.0 と -0.0 は、ここでは違う値。SQL では等しく、テーブルには 0.0 しか入らない。" := Datum.float x
reading_phrase datumStr (s : String) : "NULL でない文字列{s}" := Datum.str s
reading_phrase structType (fs : List (String × SqlType)) : "項目：{fs}の STRUCT" := SqlType.struct fs
reading_phrase typeComparable (t : SqlType) : "{t}が比較できる型かどうか" note "= や < で比べられる型。配列、STRUCT、JSON は含まない。" := t.comparable
reading_phrase typeStoredAsIs (t : SqlType) : "{t}が、書き込んでも値の変わらない型かどうか" note "配列も FLOAT64 も含まない型。書き込むと、NULL の配列は空の配列になり、FLOAT64 の -0 は 0 になる。" := t.storedAsIs
reading_phrase typeStoredAsIsFn : "書き込んでも値の変わらない型かどうかの判定" := SqlType.storedAsIs
reading_phrase valueBoolish (v : Value) : "{v}が真偽値か NULL かどうか" := v.isBoolish
reading_phrase valueLe (a b : Value) : "昇順の並びで{a}が{b}より後にならないかどうか" note "NULL は最も小さい。" := Value.le a b
reading_phrase int64MaxWords : "INT64 の最大値" := int64Max
reading_phrase rowStored (r : Row) (ts : List SqlType) : "{r}は、列の型が{ts}のテーブルに入っていることのできる行である"
  note "どの値も列の型を持ち、NULL の配列や、NULL の要素を持つ配列や、FLOAT64 の -0 を、どの深さにも含まない。" := r.Stored ts

/-! ## Errors -/

reading_phrase errExternal : "外部の処理の失敗" := Err.external
reading_phrase errIterations : "再帰が 500 回の繰り返しで終わらないというエラー" := Err.iterations
reading_phrase errSize (k : SizeKind) : "{k}が INT64 に収まらないというエラー" := Err.size k
reading_phrase errTypeMismatch : "値の型の食い違いというエラー" note "変換された実行計画では起こらない。" := Err.typeMismatch
reading_phrase errUnknownTable : "テーブルが無いというエラー" := Err.unknownTable
reading_phrase errOfPlan (e : Err) : "{e}が、実行計画の不備を表す種類かどうか" note "列が無い、テーブルが無い、型の食い違い。変換された実行計画では、SQL の処理の結果としては起こらない。" := e.ofPlan
reading_phrase noSizeWords (es : List Err) : "{es}に、容量を超えるエラーは無い" := NoSize es

/-! ## Expressions -/

reading_phrase envMk (c : Clock) (f : Fns) : "実行が始まる時刻が{c}、組み込み関数の値が{f}の環境" := Core.Env.mk c f
reading_phrase clockMk (t : Int) (h : timestampMin ≤ t ∧ t ≤ timestampMax) : "1970-01-01 00:00:00 UTC から{t}マイクロ秒の時刻（範囲の証拠：{h}）" := Clock.mk t h
reading_phrase clockOfDay (d : Int) (h : dateMin ≤ d ∧ d ≤ dateMax) : "日付{d}の始まりの時刻（範囲の証拠：{h}）" := Clock.ofDay d h
reading_phrase clockNow (c : Clock) : "{c}のマイクロ秒での値" := c.now
reading_phrase clockToday (c : Clock) : "{c}の属する日付（UTC）" := c.today
reading_phrase envClock (e : Core.Env) : "{e}で実行が始まる時刻" := e.toClock
reading_phrase envFns (e : Core.Env) : "{e}での、値を定めきっていない組み込み関数の値" := e.fns
reading_noun clockNoun : "実行が始まる時刻" := Clock
reading_noun fnsNoun : "値を定めきっていない組み込み関数の値" note "関数と引数ごとに 1 つに決まり、分かっていることに合う。ほかのことは何も分からない。" := Fns
reading_noun fnsPlain : "分かっていることに合うように 1 つ選んだ関数の値" := Fns.plain
reading_noun builtinFnNoun : "値を定めきっていない組み込み関数" := BuiltinFn
reading_noun libFnNoun : "厳密な意味を定めた関数（仲間ごとに定義したもの）" := LibFn
reading_noun builtinValueNoun : "仮定した関数の値" := BuiltinValue
reading_noun edenWord : "式の評価の記録" note "成功したときの値、値が得られるかどうか、起こりうるエラーの並び。値が得られても、起こりうるエラーが残ることがある。" := EDen
reading_phrase edenVal (d : EDen) : "{d}が持つ SQL の値" := d.val
reading_phrase edenOk (d : EDen) : "{d}の値の有無" := d.ok
reading_phrase edenErrs (d : EDen) : "{d}の起こりうるエラーの一覧" := d.errs
reading_phrase edenMk (v : Value) (b : Bool) (es : List Err) : "値：{v}、値の有無：{b}、起こりうるエラー：{es}からなる評価結果" := EDen.mk v b es
reading_phrase edenConn (b : Bool) (ds : List EDen) : "1 つで結果を決める値が{b}である論理演算（偽なら AND、真なら OR）を{ds}に行った結果"
  note "オペランドのどのエラーも、結果で起こりうるエラーとして残る。" := EDen.conn b ds
reading_phrase edenSafeCall (f : List Value → Except Err Value) (as : List EDen) : "{f}を SAFE. 付きで、評価結果{as}の引数に適用した結果" := EDen.safeCall f as
reading_phrase edenIs (d : EDen) (v : Value) : "{d}が値{v}を持つかどうか" := d.is v
reading_phrase exprCol (i : Nat) : "位置{i}の列を読む式" := Core.Expr.col i
reading_phrase exprOuter (i : Nat) : "外側の行の、位置{i}の列を読む式" := Core.Expr.outer i
reading_phrase exprLit (t : SqlType) (v : Value) : "型{t}の定数{v}" := Core.Expr.lit t v
reading_phrase exprCall (f : Core.Fn) (es : List Core.Expr) : "{f}を引数{es}に適用する式" := Core.Expr.call f es
reading_phrase exprConn (b : Bool) (es : List Core.Expr) : "1 つで結果を決める値が{b}である論理演算（偽なら AND、真なら OR）を{es}に行う式" := Core.Expr.conn b es
reading_noun fnWord : "SQLの関数" note "厳密な意味を定めた関数。四則演算と比較は、引数の型で整数用か浮動小数点数用かが決まる。" := Core.Fn
reading_phrase fnApp (env : Core.Env) (f : Core.Fn) (vs : List Value) : "{env}で{f}を引数{vs}に適用した結果" := f.app env vs
reading_phrase fnSig (f : Core.Fn) (ts : List SqlType) : "引数の型が{ts}であるときの{f}の結果の型（定めていない組なら値なし）" := f.sig ts
reading_phrase fnTotal (f : Core.Fn) : "{f}が、型の合う引数で決して失敗しないかどうか" := f.total
reading_phrase fnAbs : "絶対値（ABS）" := Core.Fn.abs
reading_phrase fnAdd : "足し算（+）" := Core.Fn.add
reading_phrase fnSub : "引き算（-）" := Core.Fn.sub
reading_phrase fnMul : "掛け算（*）" := Core.Fn.mul
reading_phrase fnNeg : "符号の反転" := Core.Fn.neg
reading_phrase fnDiv : "整数の商（DIV）" := Core.Fn.div
reading_phrase fnMod : "剰余（MOD）" := Core.Fn.mod
reading_phrase fnFdiv : "割り算（/）" := Core.Fn.fdiv
reading_phrase fnToFloat : "INT64 から FLOAT64 への変換" := Core.Fn.toFloat
reading_phrase fnEq : "等しさの比較（=）" := Core.Fn.eq
reading_phrase fnLt : "大小の比較（<）" := Core.Fn.lt
reading_phrase fnLe : "大小の比較（<=）" := Core.Fn.le
reading_phrase fnNot : "否定（NOT）" := Core.Fn.not
reading_phrase fnIsNull : "NULL の判定（IS NULL）" := Core.Fn.isNull
reading_phrase fnIs (b : Bool) : "真偽値{b}であるかの判定（IS TRUE など、NULL にならない判定）" := Core.Fn.is b
reading_phrase fnLength : "文字列かバイト列の長さ（LENGTH）" := Core.Fn.length
reading_phrase fnConcat : "文字列かバイト列の連結（CONCAT）" := Core.Fn.concat
reading_phrase fnArrayLength : "配列の長さ（ARRAY_LENGTH）" := Core.Fn.arrayLength
reading_phrase fnOffset : "配列の要素（OFFSET）" := Core.Fn.offset
reading_phrase fnField (i : Nat) : "STRUCT の位置{i}の項目" := Core.Fn.field i
reading_phrase fnStruct (names : List String) : "欄{names}の値を並べた STRUCT" := Core.Fn.struct names
reading_phrase fnCurrentDate : "実行日（CURRENT_DATE）" := Core.Fn.currentDate
reading_phrase fnNow : "実行が始まる時刻（CURRENT_TIMESTAMP）" := Core.Fn.now
reading_phrase fnLib (f : LibFn) : "関数：{f}" := Core.Fn.lib f
reading_phrase fnBuiltin (f : BuiltinFn) : "値を定めきっていない関数：{f}" := Core.Fn.builtin f
reading_phrase fnDateAdd : "日付への日数の加算（DATE_ADD）" := Core.Fn.dateAdd
reading_phrase fnDateDiff : "日付の差の日数（DATE_DIFF）" := Core.Fn.dateDiff
reading_phrase fnDateTruncMonth : "月の初日（DATE_TRUNC の MONTH）" := Core.Fn.dateTruncMonth
reading_phrase fnExtract (p : DatePart) : "日付からの{p}の取り出し（EXTRACT）" := Core.Fn.extract p

/-! ## Plans -/

reading_phrase relScan (n : String) : "テーブル{n}を読む問い合わせ" := Rel.scan n
reading_phrase relValues (ts : List SqlType) (rs : List Row) : "型：{ts}の決まった行{rs}を返す問い合わせ" := Rel.values ts rs
reading_phrase relFilter (p : Core.Expr) (q : Rel) : "{q}の行のうち{p}が TRUE である行を残す問い合わせ" := Rel.filter p q
reading_phrase relProject (es : List Core.Expr) (q : Rel) : "{q}の行ごとに{es}を計算する問い合わせ" := Rel.project es q
reading_phrase relJoin (k : JoinKind) (a b : Nat) (on : Core.Expr) (l r : Rel) : "{l}（{a}列）と{r}（{b}列）を条件{on}で結合（{k}）する問い合わせ" := Rel.join k a b on l r
reading_phrase relAgg (ks : List Core.Expr) (as : List AggCall) (q : Rel) : "{q}の行をキー{ks}でまとめて集計{as}を求める問い合わせ" := Rel.agg ks as q
reading_phrase relWindow (p : List Core.Expr) (o : List (Core.Expr × Dir)) (f : WinFn) (es : List Core.Expr) (q : Rel) :
    "{q}の行に、区画{p}、順序{o}、引数{es}によるウィンドウ関数{f}の値を足す問い合わせ" := Rel.window p o f es q
reading_phrase relApply (k : SubKind) (n : Nat) (s q : Rel) : "{q}の行（{n}列）ごとに、サブクエリ{s}の値（{k}）を足す問い合わせ" := Rel.apply k n s q
reading_phrase relRowwise (f : Callee) (c : Row) (i : List Nat) (n : Nat) (q : Rel) : "{q}の行ごとに、位置{i}の列を渡して{f}（定数の引数{c}）を呼び、答えの{n}列を足す問い合わせ" := Rel.rowwise f c i n q
reading_phrase relRecur (d : Bool) (b st : Rel) : "{b}の行から始め、新しい行が無くなるまで{st}を繰り返す再帰の問い合わせ（重複を除くかどうか：{d}）"
  note "WITH RECURSIVE。各回の{st}は、直前の回で得た新しい行だけを、作業テーブル（名前 $recursive）から読む。結果は、どの回の行もすべて集めたもの。500 回で終わらなければ失敗する。" := Rel.recur d b st
reading_phrase relSettled (q : Rel) (cs : List Core.Expr) : "{q}の結果の行だけを、上の式に渡す問い合わせ（列ごとの NULL：{cs}）" note "行を足さない再帰で包む。条件が落とす行は、上の式に渡らない。" := q.settled cs
reading_phrase exprAllLit (cs : List Core.Expr) : "式{cs}がどれも定数か" := Core.Expr.allLit cs
reading_phrase relChecked (n : Nat) (b : Core.Expr) (m : String) (os : List Nat) (q : Rel) (cs : List Core.Expr) :
    "{q}（{n}列）の結果の行ごとに、{b}が TRUE なら文{m}のエラーにし、そうでなければ位置{os}の列を渡す問い合わせ（列ごとの NULL：{cs}）" := Rel.checked n b m os q cs
reading_phrase relWorkName : "再帰の作業テーブルの名前" := workName
reading_phrase relIterationLimit : "再帰の繰り返しの上限（500 回）" := iterationLimit
reading_phrase relTurns (w : World) (db : Database) (d : Bool) (b st : Rel) (ch : Choice) (s : Site) (o : Cells) (i : Nat) (seen new : List Row) :
    "{w}、入力{db}、選択{ch}、外側の行{o}で、基底{b}と繰り返す部分{st}からなる再帰を場所{s}で実行するとき、{i}回目（0 から数える）の繰り返しは、それまでに得た行{seen}と新しい行{new}で始まる（重複を除くかどうか：{d}）" := Rel.Turns w db d b st ch s o i seen new
reading_phrase relInner (db db' : Database) (q p : Rel) : "入力{db}で{q}を実行するとき、その直下の部分{p}は、入力{db'}で実行される"
  note "入力が変わるのは、再帰の作業テーブルだけである。" := Rel.Inner db q p db'
reading_phrase declsSet (D : Core.Decls) (n : String) (ts : List SqlType) : "列の型が{ts}のテーブル{n}を加えた{D}" := D.set n ts
reading_phrase relTables (q : Rel) : "実行計画{q}が読むテーブルの名前一覧" := q.tables
reading_phrase relPush (cs : List Core.Expr) (q : Rel) : "条件{cs}を、必要な列がそろう最も下の場所に置いた{q}" note "条件を早く評価する実行計画。結果の行は変わらないが、起こりうるエラーは変わりうる。" := Rel.push cs q
reading_phrase relCalm (e : String → Bool) (q : Rel) : "空のテーブルが{e}のとおりなら、{q}が測る大きさの入力がどれも空かどうか" := Rel.calm e q
reading_phrase relAnswerCauses (ts : Core.Delivery) (w : World) (db : Database) (ch : Choice) (n : String) (q : Rel) :
    "{w}、選択{ch}で、ノード{n}の問い合わせ{q}（行の渡し方：{ts}）を入力{db}に対して実行したときの、エラーが起こりうる場所の一覧" := Rel.answerCauses ts w db ch n q
reading_phrase relCalls (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (o : Cells) (t : Site) (f : Callee) (a : Core.Args) :
    "{w}、入力{db}、選択{ch}、外側の行{o}で{q}を場所{s}で実行するとき、エンジンは場所{t}で{f}を引数{a}で呼ぶかもしれない"
  note "結果に必要な呼び出しのほか、あとで条件が落とす行についての早い呼び出しも含む。" := Rel.Calls w db q ch s o t f a
reading_phrase relNeeds (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (o : Cells) (t : Site) (f : Callee) (a : Core.Args) :
    "{w}、入力{db}、選択{ch}、外側の行{o}で{q}を場所{s}で実行するとき、結果を求めるには、場所{t}で{f}を引数{a}で呼ぶことが必要である" := Rel.Needs w db q ch s o t f a
reading_phrase relRisks (D : Core.Decls) (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (o : Cells) :
    "{D}と{w}、入力{db}、選択{ch}、外側の行{o}で{q}を場所{s}で実行するときに失敗しうる計算は、どれも失敗しない"
  note "型が付くだけでは失敗しないと言えない計算（桁あふれ、ゼロ除算、外部の処理の失敗など）だけを並べた、証明の対象。" := Rel.Risks D w db q ch s o
reading_phrase joinInner : "内部結合" := JoinKind.inner
reading_phrase subScalar : "1 行 1 列の値" := SubKind.scalar
reading_phrase aggSum : "合計（SUM）" := AggFn.sum
reading_phrase winWhole (f : AggFn) : "区画の全体に対する{f}" := WinFn.whole f
reading_noun aggCallWord : "集計の呼び出し" := AggCall
reading_phrase aggCallFn (c : AggCall) : "{c}の集計関数" := c.fn
reading_phrase aggCallArgs (c : AggCall) : "{c}の引数の式" := c.args
reading_phrase aggCallMk (f : AggFn) (es : List Core.Expr) : "引数{es}に対する{f}" := AggCall.mk f es
reading_noun denWord : "問い合わせの評価結果" note "結果の行、成功するかどうか、起こりうるエラー、早く計算されたかもしれない行、式だけが早く評価されうる行。" := Den
reading_phrase denTyped (d : Den) (ts : List SqlType) : "{d}のどの行も、早く計算された行も含めて、型{ts}を持つ" := d.Typed ts
reading_phrase denReach (d : Den) : "{d}の上で、次の演算の式が評価されうる行の一覧" := d.reach
reading_phrase denFresh (d : Bool) (seen new : List Row) : "{new}のうち、新しい行（重複を除くかどうか：{d}、これまでの行：{seen}）"
  note "重複を除く場合は、互いに同じ行を 1 つにし、これまでの行にあるものを除く。除かない場合は、そのままの行。" := Den.fresh d seen new
reading_phrase denRecur (d : Bool) (b : Den) (st : Nat → List Row → Den) : "基底の評価結果{b}から始めて、各回の評価{st}を、新しい行が無くなるまで繰り返した結果（重複を除くかどうか：{d}）" := Den.recur d b st
reading_phrase denLoop (d : Bool) (S : List Row → List Row → Prop) (f : Nat) (seen new t : List Row) :
    "残り{f}回までの繰り返しで、それまでに得た行{seen}と新しい行{new}から始めて、新しい行が無くなったときの全体は{t}でありうる（1 回で新しい行から計算されうる行：{S}、重複を除くかどうか：{d}）" := Den.Loop d S f seen new t
reading_phrase denLoopAt (d : Bool) (S : List Row → List Row → Prop) (j : Nat) (s t : List Row) (i : Nat) (seen new : List Row) :
    "{i}回目を{seen}と新しい行{new}で始めた繰り返しは、{j}回目を{s}と新しい行{t}で始めうる（1 回で新しい行から計算されうる行：{S}、重複を除くかどうか：{d}）" := Den.LoopAt d S j s t i seen new
reading_phrase shuffleRun {α : Type} (s : Shuffle α) (l : List α) : "{s}に従って並べ替えた{l}" := s.run l
reading_phrase coreSuccess (t : Table) : "{t}を残す成功" := Core.Outcome.success t
reading_phrase coreFailure : "実行の失敗" := Core.Outcome.failure

reading_phrase denArgRow (is : List Nat) (r : Row) : "{r}のうち、位置{is}の列からなる行" := Den.argRow is r
reading_phrase denArgRowPartial (is : List Nat) (c : Cells) : "{c}のうち、位置{is}の列からなる行（どれかの列がまだ無ければ値なし）" := Den.argRow? is c
reading_phrase placementBefore : "新しい列が入力の列の前" := Placement.before
reading_phrase placementAfter : "新しい列が入力の列の後" := Placement.after

/-! ## Worlds, places, external calls -/

reading_phrase worldEnv (w : World) : "{w}の実行環境" := w.env
reading_phrase worldExt (w : World) (s : Site) (f : Callee) (a : Core.Args) : "{w}での、場所{s}で{f}を引数{a}で呼んだ答え" := w.ext s f a
reading_phrase worldMk (e : Core.Env) (x : Site → Callee → Core.Args → Except Core.Err Table) : "実行環境：{e}、外部の処理の答え：{x}からなる世界" := World.mk e x
reading_phrase worldAnswer (w : World) (s : Site) (f : Callee) (a : Core.Args) (o : Except Core.Err Table) :
    "場所{s}で{f}を引数{a}で呼んだ答えだけを{o}に替えた{w}" := w.answer s f a o
reading_phrase siteNode (s : Site) : "{s}のノード名" := s.node
reading_phrase sitePlace (s : Site) : "{s}の計画の中の位置" := s.place
reading_phrase siteAbove (s : Site) : "{s}より上に、行を落としうる条件や結合があるかどうか" := s.above
reading_phrase siteUnder (s : Site) (b : Bool) : "{s}（上に、行を落としうるものが加わるかどうか：{b}）" := s.under b
reading_phrase siteMk (n : String) (p : List Nat) (b : Bool) : "ノード{n}の中の位置{p}（上に、行を落としうるものがあるかどうか：{b}）" := Site.mk n p b
reading_phrase siteTop (n : String) : "ノード{n}の計画の根" := Site.top n
reading_phrase argsConsts (a : Core.Args) : "{a}の定数の引数" := a.consts
reading_phrase argsRows (a : Core.Args) : "{a}の引数の行" := a.rows
reading_phrase argsMk (c : Row) (t : Table) : "定数{c}と行{t}からなる引数" := Args.mk c t

/-! ## Runs of a closure -/

reading_noun coreRunWord : "形式モデルの実行の結果" note "対象の行、成功したかどうか、起こりうるエラーの並び。" := Core.Run
reading_phrase coreRunOk (r : Core.Run) : "{r}が成功したかどうか" := r.ok
reading_phrase coreRunErrs (r : Core.Run) : "{r}の起こりうるエラー" := r.errs
reading_phrase coreRunMk (t : Table) (b : Bool) (es : List Core.Err) : "行：{t}、成功したか：{b}、起こりうるエラー：{es}からなる実行の結果" := Run.mk t b es
reading_noun closureNodeWord : "閉包のノード" note "テーブルか論理ビュー。問い合わせと、結果の列の型を持つ。" := Core.Node
reading_phrase coreNodeCols (n : Core.Node) : "{n}の結果の列の型" := n.cols
reading_phrase coreNodeIsView (n : Core.Node) : "{n}の論理ビューの別" := n.isView
reading_phrase coreNodeTable (q : Rel) (ts : List SqlType) : "{q}の結果を列の型{ts}で保存するテーブル" := Core.Node.table q ts
reading_phrase coreNodeAsView (q : Rel) (ts : List SqlType) : "{q}を読むたびに評価する論理ビュー（列の型は{ts}）" := Core.Node.view q ts
reading_noun stepWord : "エンジンの選択" note "1 つのノードの実行でエンジンが選ぶこと。問い合わせの中の行の並びや早い計算と、保存される行の順序。" := Step
reading_phrase stepChoice (s : Step) : "{s}の問い合わせの中の選択" := s.choice
reading_phrase stepStored (s : Step) : "{s}の保存する行の順序" := s.stored
reading_phrase closureRun (E : RunWorld) (c : Closure) (t : String) (st : Nat → Step) (db : Database) :
    "{E}と選択{st}のもとで、入力{db}に対して{c}を実行したときの、対象{t}の結果" := Closure.run E c t st db
reading_phrase closureWritten (E : RunWorld) (c : Closure) (t : String) (st : Nat → Step) (db : Database) :
    "{E}と選択{st}のもとで、入力{db}に対して{c}を、どの条件も書かれた位置で評価して実行したときの、対象{t}の結果" := Closure.written E c t st db
reading_phrase closureApart (c : Closure) : "{c}のどれかの問い合わせの式の中に、式とは別に計算する副問い合わせか外部の処理がある" := Closure.apart c
reading_phrase relApart (q : Rel) : "{q}の式の中に、式とは別に計算する副問い合わせか外部の処理がある" := Rel.apart q
reading_phrase relBeforePart (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (o : Cells) :
    "{w}、入力{db}、選択{ch}、位置{s}、外側の行{o}で{q}を計算するとき、式の外で計算する部分より前の計算が値を持つかどうか" := Rel.beforePart w db q ch s o
reading_phrase relPartsDone (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (o : Cells) :
    "{w}、入力{db}、選択{ch}、位置{s}、外側の行{o}で{q}を計算するとき、式とは別に計算する副問い合わせと外部の処理がどれも値を持つかどうか" := Rel.partsDone w db q ch s o
reading_phrase passesAllWords (i : Nat) (es : List Expr) : "{es}が、{i}番目からの列を順に渡し、最後に式を 1 つ足すかどうか" := passesAll i es
reading_phrase closurePartsDone (E : RunWorld) (c : Closure) (t : String) (st : Nat → Step) (db : Database) :
    "{E}と選択{st}のもとで、入力{db}に対して{c}を対象{t}のために書かれたとおり実行するとき、式とは別に計算する副問い合わせと外部の処理がどれも値を持つかどうか" := Closure.partsDone E c t st db
reading_phrase closurePartsDoneNodes (E : RunWorld) (vs : Views) (c : Closure) (st : Nat → Step) (db : Database) :
    "{E}、ビュー{vs}、選択{st}のもとで、{db}から{c}のノードを書かれたとおり順に実行するとき、式とは別に計算する副問い合わせと外部の処理がどれも値を持つかどうか" := Closure.partsDoneNodes E vs c st db
reading_phrase closureHasTarget (c : Closure) (t : String) : "対象{t}が{c}のノードである" note "閉包がビューだけなら、その名前のビュー、そうでなければ、その名前のテーブルのノードがあること。" := Closure.HasTarget c t
reading_phrase closureNoTable (es : List Err) : "起こりうるエラーが{es}で、対象のテーブルができなかった実行のエラー" note "エラーがあれば、それだけである。1 つも無いときだけ、テーブルが無いというエラーにする。" := Closure.noTable es
reading_phrase closureNoRun : "意味を持たない対象の実行の結果（決して成功しない）" := Closure.noRun
reading_phrase closureRunNodes (E : RunWorld) (vs : Views) (c : Closure) (st : Nat → Step) (db : Database) :
    "{E}、ビュー{vs}、選択{st}のもとで、{db}から始めて{c}のノードを順に実行した後の状態" := Closure.runNodes E vs c st db
reading_phrase closureStateDb (s : Closure.State) : "{s}のテーブルの内容" := s.db
reading_phrase closureStateErrs (s : Closure.State) : "{s}の途中までの起こりうるエラー" := s.errs
reading_phrase closureStateOk (s : Closure.State) : "{s}の途中までの成否" := s.ok
reading_noun closureStateWord : "実行の途中の状態" := Closure.State
reading_phrase closureCauses (E : RunWorld) (c : Closure) (t : String) (st : Nat → Step) (db : Database) :
    "{E}と選択{st}のもとで、入力{db}に対して{c}の対象{t}を計算するときの、エラーが起こりうる場所の一覧" := Closure.causes E c t st db
reading_phrase closureFailures (E : RunWorld) (c : Closure) (t : String) (st : Nat → Step) (db : Database) :
    "{E}と選択{st}のもとで、入力{db}に対して{c}の対象{t}を書かれたとおり計算する実行が、結果を持たない原因の一覧"
  note "結果を持つ実行では空。条件が除く行の上で、早い評価でだけ起こりうるエラーは、入らない。" := Closure.failures E c t st db
reading_phrase closureNodeFailures (E : RunWorld) (vs : Views) (c : Closure) (st : Nat → Step) (db : Database) :
    "{E}、ビュー{vs}、選択{st}のもとで、{db}から{c}のノードを書かれたとおり順に実行するときの、初めて結果を持たないノードでの原因の一覧" := Closure.nodeFailures E vs c st db
reading_phrase closureFaults (E : RunWorld) (c : Closure) (t : String) (st : Nat → Step) (db : Database) :
    "{E}と選択{st}のもとで、入力{db}に対して{c}の対象{t}を計算する実行が失敗するときの、値を持たない式のエラーの一覧" := Closure.faults E c t st db
reading_phrase closureWrittenPlan (c : Closure) (n : String) : "{c}のノード{n}の、読むビューを埋め込み、条件を書かれた位置に置いた実行計画" := Closure.writtenPlan c n
reading_phrase relInputRows (w : World) (db : Database) (ch : Choice) (s : Site) (o : Cells) (q : Rel) :
    "{w}、入力{db}、選択{ch}、位置{s}、外側の行{o}で、書かれたとおりに計算するとき、{q}のいちばん外側の演算が読む行" note "入力が結果を持たなければ、値なし。" := Rel.inputRows w db ch s o q
reading_phrase exprRaised (e : Core.Expr) (v : Core.Env) (o c : Cells) :
    "環境{v}、外側の行{o}、行{c}での{e}の評価で起こりうるエラーと、それを起こす部分式の位置の一覧" := Core.Expr.raised v o c e
reading_phrase exprRaises (e : Core.Expr) (v : Core.Env) (o c : Cells) (p : List Nat) (r : Core.Err) :
    "環境{v}、外側の行{o}、行{c}で{e}を評価すると、位置{p}の部分式がエラー（{r}）を起こしうる" := Core.Expr.Raises v o c e p r
reading_phrase causeExprNo (c : Cause) : "原因{c}の式の番号" note "演算そのもののエラーなら、値なし。" := c.expr
reading_phrase closureNodeCauses (E : RunWorld) (vs : Views) (c : Closure) (st : Nat → Step) (db : Database) :
    "{E}、ビュー{vs}、選択{st}のもとで、{db}から{c}のノードを順に実行するときの、エラーが起こりうる場所の一覧" := Closure.nodeCauses E vs c st db
reading_phrase closureColsOf (c : Closure) (n : String) : "{c}のノード{n}の結果の列の型" := Closure.colsOf c n
reading_phrase closureHasTable (c : Closure) (n : String) : "{c}に、名前が{n}のテーブルのノードがあるかどうか" := Closure.hasTable c n
reading_phrase closureViews (vs : Views) (c : Closure) : "{vs}に、{c}の論理ビューの問い合わせを加えたもの" := Closure.views vs c
reading_phrase closureTyped (D : Core.Decls) (vs : Views) (c : Closure) : "{D}とビュー{vs}のもとで、{c}のどのノードにも、書かれたとおりの型が付くかどうか" := Closure.typed D vs c
reading_phrase closureCalm (e : String → Bool) (c : Closure) (t : String) : "空のテーブルが{e}のとおりなら、{c}の対象{t}の計算で測る大きさがどれも上限を超えないかどうか" := Closure.calm e c t
reading_phrase closureCalmGo (e : String → Bool) (vs : Views) (c : Closure) : "空のテーブルが{e}のとおりなら、ビュー{vs}を読む{c}のテーブルのノードで測る大きさがどれも上限を超えないかどうか" := Closure.calm.go e vs c
reading_phrase closureTotal (c : Closure) (t : String) : "{c}の対象{t}が、どの実行でも失敗しない形かどうか"
  note "失敗しない式と、WHERE、SELECT、結合、UNION ALL、DISTINCT だけからなり、大きさを測らず、配列の列も FLOAT64 の列も書き込まない。" := Closure.total c t
reading_phrase closureFixed (c : Closure) (t : String) : "{c}の対象{t}の計算が、エンジンの選択によって結果の行が変わる処理を含まないかどうか"
  note "LIMIT、ウィンドウ関数、UNNEST、式の中のサブクエリ、外部の処理の呼び出し、行を見る順序で値の変わりうる集計を含まない。" := Closure.fixed c t
reading_phrase closurePlans (p : Rel → Bool) (c : Closure) (t : String) : "{c}の対象{t}を作るために評価するどの計画も{p}を満たすかどうか" := Closure.plans p c t
reading_phrase closureEachPlan (p : Rel → Bool) (vs : Views) (c : Closure) : "ビュー{vs}を読む{c}のテーブルのどのノードの計画も{p}を満たすかどうか" := Closure.eachPlan p vs c
reading_phrase relTotal (q : Rel) : "{q}が、失敗しない処理だけからなるかどうか" := Rel.total q
reading_phrase relFixed (q : Rel) : "{q}が、エンジンの選択によって結果の行が変わる処理を含まないかどうか" := Rel.fixed q
reading_phrase aggFixed (a : AggFn) : "集計関数{a}の値が、行を見る順序によって変わらないかどうか" := AggFn.fixed a
reading_phrase databaseBagEq (a b : Database) : "{a}と{b}には同じテーブルがあり、どのテーブルの行も、順序を除いて同じである" := Database.BagEq a b
reading_phrase closureRequired (r : String → List Nat) (db : Database) : "{db}のどのテーブルのどの行でも、{r}が挙げる位置の列は NULL でない" := Closure.Required r db
reading_phrase closureSem (E : RunWorld) (c : Closure) (t : String) (db : Database) (o : Core.Outcome) :
    "{E}で入力{db}に対して{c}を実行したときの、対象{t}の結果の 1 つは{o}である" := Closure.Sem E c t db o
reading_phrase closureSteps (E : RunWorld) (P : Database → Prop) (D : Core.Decls) (vs : Views) (c : Closure) (db : Database) :
    "{E}、宣言{D}、ビュー{vs}のもとで、{db}から{c}のノードを順に進めると、どのテーブルも失敗せずに作られ、最後の内容は{P}を満たす" := Closure.Steps E P D vs c db
reading_phrase closureGoal (D : Core.Decls) (r : String → List Nat) (c : Closure) (t : String) (a : RunWorld → Database → Prop) (p : RunWorld → Database → Table → Prop) :
    "宣言{D}、NULL でない列{r}、前提{a}のもとで、{c}のどの実行も失敗せず、対象{t}の結果は条件{p}を満たす"
  note "外部の処理は契約に従い、入力は宣言に合い、数えた行数などは INT64 に収まる。そのような、どの世界、どの入力、どのエンジンの選択についても述べる。" := Closure.Goal D r c t a p
reading_phrase closureEstablished (D : Core.Decls) (r : String → List Nat) (c : Closure) (t : String) (a : RunWorld → Database → Prop) (p : RunWorld → Database → Table → Prop) :
    "宣言{D}、NULL でない列{r}、前提{a}のもとで、{c}の対象{t}が条件{p}を満たすことの検証は成立している"
  note "問い合わせに型が付くこと、契約が相手ごとに 1 つであること、前提と契約をすべて満たす実行があること、証明の対象が成り立つことの全部。" := Closure.Established D r c t a p
reading_phrase coreHolds (w : World) (q : Rel) (db : Database) (p : Table → Prop) (n : String) :
    "{w}で入力{db}に対してノード{n}の{q}を実行すると、失敗することは無く、どの結果も条件{p}を満たす" := Core.Holds w q db p n
reading_phrase sizeKindCount : "件数（COUNT）" := SizeKind.count
reading_phrase declsTables (D : Core.Decls) : "{D}のテーブルごとの列の型" := D.tables
reading_phrase declsTablesAt (D : Core.Decls) (n : String) : "{D}にある、テーブル{n}の列の型（無ければ値なし）" := D.tables n
reading_phrase declsMk (t : String → Option (List SqlType)) (cs : List Core.Contract) : "テーブルごとの列の型：{t}、契約：{cs}からなる宣言" := Decls.mk t cs
reading_noun coreCauseWord : "エラーの原因" note "計画の中の演算の位置、式の位置、行、エラーの種類。" := Core.Cause
reading_phrase coreCauseErr (c : Core.Cause) : "{c}のエラーの種類" := c.err

/-! ## The examples -/

namespace CoreCases
open Core.Cases

reading_phrase churnDecls : "解約予測の例の宣言" := ChurnScore.decls
reading_phrase churnNodes : "解約予測の例のパイプライン（NULL の訪問回数を 0 に直してから予測する）" := ChurnScore.nodes
reading_phrase churnRaw : "訪問回数の NULL を直さずに予測するパイプライン" := ChurnScore.raw
reading_phrase churnQuery : "解約予測の例の問い合わせ" := ChurnScore.query
reading_phrase churnPredict : "ML.PREDICT（モデルは ml.churn）" := ChurnScore.predict
reading_phrase churnScoring : "解約予測の例の契約" note "入力の 1 行に出力の 1 行。スコアは NULL でなく 0 以上 1 以下。失敗しうるのは、訪問回数が NULL の行だけ。" := ChurnScore.scoring
reading_phrase churnZero : "FLOAT64 の 0" := ChurnScore.zero
reading_phrase churnOne : "FLOAT64 の 1" := ChurnScore.one
reading_phrase churnEvery (E : RunWorld) (db : Database) (t : Table) : "{E}と入力{db}について、{t}には、どの顧客も入力と同じ回数だけ現れ、どのスコアも 0 以上 1 以下である" := ChurnScore.EveryCustomerScored E db t
reading_phrase churnEveryFn : "どの顧客も入力と同じ回数だけ現れ、どのスコアも 0 以上 1 以下であるという条件" := ChurnScore.EveryCustomerScored
reading_phrase dedupDecls : "重複除去の例の宣言" := Dedup.decls
reading_phrase dedupNodes : "重複除去の例のパイプライン（注文ごとに、更新日の新しい 1 行を残す）" := Dedup.nodes
reading_phrase dedupQuery : "重複除去の例の問い合わせ" := Dedup.query
reading_phrase dedupTied : "更新日の同じ版が 2 つある注文の入力" := Dedup.tied
reading_phrase dedupLatest (E : RunWorld) (db : Database) (t : Table) : "{E}と入力{db}について、{t}では、どの注文も 1 行だけで、その行は最新の版のどれかである" := Dedup.OneLatest E db t
reading_phrase dedupLatestFn : "どの注文も 1 行だけで、その行は最新の版のどれかであるという条件" := Dedup.OneLatest
reading_phrase earlyDiv100 (e : Core.Expr) : "100 を{e}で割った整数の商を求める式" := EarlyFailures.div100 e
reading_phrase earlyEq (a b : Core.Expr) : "{a}と{b}が等しいかを求める式" := EarlyFailures.eq a b
reading_phrase earlyInt (n : Int) : "例の整数値{n}" := EarlyFailures.i n
reading_phrase earlyNoPartner : "合計が 0 になるキー 1 に、結合の相手が無い入力" := EarlyFailures.noPartner
reading_phrase earlyOnKey : "2 つのテーブルをキーで内部結合する問い合わせ" := EarlyFailures.onKey
reading_phrase earlyWhereKey : "2 つのテーブルのキーを WHERE で突き合わせる問い合わせ" := EarlyFailures.whereKey
reading_phrase earlyOutside : "サブクエリの値で 100 を割る問い合わせ" := EarlyFailures.outside
reading_phrase earlyPositive : "正の行だけの合計で 100 を割る問い合わせ" := EarlyFailures.positive
reading_phrase earlyRunning (q : Rel) : "{q}の行に、同じキーの合計を足す問い合わせ" := EarlyFailures.running q
reading_phrase earlyShares (q : Rel) : "{q}の行をキーごとに合計し、その合計で 100 を割る問い合わせ" := EarlyFailures.shares q
reading_phrase earlyTooLarge : "結合の相手が無いキー 1 の合計が INT64 を超える入力" := EarlyFailures.tooLarge
reading_phrase earlyTwo (a b : Table) : "テーブル t が{a}、テーブル u が{b}である入力" := EarlyFailures.two a b
reading_phrase earlyWorld : "外部の処理を呼ばない例の世界" := EarlyFailures.world
reading_phrase earlyZeroDropped : "WHERE で落とす行だけの合計が 0 になる入力" := EarlyFailures.zeroDropped
reading_phrase earlyZeroInside : "サブクエリの条件で落とす行の値が 0 である入力" := EarlyFailures.zeroInside
reading_phrase premInt (n : Int) : "前提の例の整数値{n}" := Premises.i n
reading_phrase premImpossible : "どの結果も失敗も許さない契約" := Premises.impossible
reading_phrase premImpossibleD : "どの結果も失敗も許さない契約を持つ宣言" := Premises.impossibleD
reading_phrase premOne : "その契約の相手を呼ばない、1 行のテーブルを作るパイプライン" := Premises.one
reading_phrase undeclDecls (c : Core.Contract) : "整数の列 1 つのテーブルと{c}からなる宣言" := Undeclared.decls c
reading_phrase undeclF : "例の外部の関数 f" := Undeclared.f
reading_phrase undeclNodes : "同じ引数で f を 2 回呼ぶパイプライン" := Undeclared.nodes
reading_phrase undeclQuery : "同じ引数で f を 2 回呼ぶ問い合わせ" := Undeclared.query
reading_phrase undeclPlain : "同じ引数に同じ結果を返すことを約束しない契約" := Undeclared.plain
reading_phrase undeclStable : "1 つの文の中では、同じ引数に同じ結果を返すと約束する契約" := Undeclared.stable
reading_phrase undeclAgree (E : RunWorld) (db : Database) (t : Table) : "{E}と入力{db}について、{t}のどの行でも、同じ引数で呼んだ 2 つの列は等しい" := Undeclared.Agree E db t
reading_phrase undeclAgreeFn : "同じ引数で呼んだ 2 つの列がどの行でも等しいという条件" := Undeclared.Agree

end CoreCases

end Flowtract.Words
