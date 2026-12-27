import Flowtract.Reading.Ja
import Flowtract.GoogleSql.Core.Fn

/-!
# Words for the functions on numbers, the reading and writing of texts by CAST, and what a family of functions states

`Core.Lib.Cast.Read`, `Core.Lib.Cast.Write`, `Core.Lib.Family`, `Core.Lib.Number`, `Core.Lib.Other`. Each entry was written
after reading its definition. A function that is also handed on without its last argument has a second entry for that form.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## Values read from texts (`Core.Lib.Cast.Read`) -/

reading_noun castReadResult : "文字列の読み取り結果"
  note "読めた値、読めないこと（変換は失敗する）、公式の文書からは決まらないことのどれか。決まらないときは、何も保証しない。" := TextRead
reading_phrase castReadValue (d : Datum) : "値{d}が読めたという結果" := TextRead.value d
reading_phrase castReadFails : "値として読めないという結果" := TextRead.fails
reading_phrase castReadUnsettled : "読み方が公式の文書から決まらないという結果" := TextRead.unsettled
reading_phrase castReadOfOption (o : Option Datum) : "{o}を読み取り結果に直したもの（値なしなら、読めないという結果）" := TextRead.ofOption o

reading_phrase castSplitChars (sep : Char) (cs : List Char) : "{cs}を、文字{sep}のあるところで分けた並び"
  note "区切りの文字は残さない。区切りが無ければ、全体が 1 つの部分になる。" := splitChars sep cs
reading_phrase castCutChars (p : Char → Bool) (cs : List Char) : "{cs}を、条件{p}を満たす最初の文字の前で 2 つに分けた組"
  note "その文字は後ろの部分に残る。満たす文字が無ければ、後ろの部分は空。" := cutChars p cs
reading_phrase castNatOf (cs : List Char) : "十進法の数字の並び{cs}が表す自然数（空か、数字のほかの文字があれば値なし）" := natOf? cs
reading_phrase castNatIn (lo hi : Nat) (cs : List Char) : "{lo}桁から{hi}桁までの数字の並び{cs}が表す自然数（桁数か文字が合わなければ値なし）" := natIn? lo hi cs
reading_phrase castSignOf (cs : List Char) : "{cs}の先頭の符号が負かどうかと、符号を外した残りの組"
  note "符号は + か -。無ければ負でないものとし、残りは元のまま。" := GoogleSql.Core.signOf cs
reading_phrase castApplySign (neg : Bool) (n : Nat) : "{n}に符号を付けた整数（負にするかどうか：{neg}）" := applySign neg n
reading_phrase castHexDigit (c : Char) : "十六進法の 1 桁{c}が表す数（十六進法の数字でなければ値なし）" := hexDigit? c
reading_phrase castHexOf (cs : List Char) : "十六進法の数字の並び{cs}が表す自然数（空か、ほかの文字があれば値なし）" := hexOf? cs
reading_phrase castIsBlank (c : Char) : "文字{c}が空白かどうか"
  note "半角の空白と、タブや改行など文字番号 9 から 13 までの文字。" := isBlank c
reading_phrase castIsBlankFn : "文字が空白かどうかの判定" := isBlank
reading_phrase castTrimBlanks (cs : List Char) : "{cs}の両端の空白を除いた文字の並び" := trimBlanks cs
reading_phrase castReadTrimmed (read : List Char → TextRead) (cs : List Char) : "{cs}を、空白の扱いを加えた{read}で読んだ結果"
  note "空白を含まなければ、そのまま読む。空白を含むときは、両端の空白を除いても読めなければ失敗し、そうでなければ、決まらないものとする。" := readTrimmed read cs
reading_phrase castReadTrimmedFn (read : List Char → TextRead) : "空白の扱いを加えた{read}"
  note "空白を含まない文字列は、そのまま読む。空白を含む文字列は、両端の空白を除いても読めなければ失敗し、そうでなければ、決まらないものとする。" := readTrimmed read

reading_phrase castIntDatum (i : Int) : "INT64 の値{i}（INT64 の範囲になければ値なし）" := intDatum? i
reading_phrase castReadInt (cs : List Char) : "{cs}を INT64 として読んだ結果"
  note "符号（無くてもよい）と十進法の数字か、符号と 0x と十六進法の数字。範囲に収まらない十進法の数は読めない。範囲に収まらない十六進法の数は、決まらないものとする。" := readInt cs
reading_phrase castReadIntFn : "INT64 としての読み方" := readInt
reading_phrase castRoundHalfAway (n : Int) (d : Nat) : "分数{n}/{d}を四捨五入した整数"
  note "最も近い整数。ちょうど中間なら、0 から遠いほう。" := roundHalfAway n d

reading_noun castDecimal : "十進表記の数" note "符号、小数点を除いた数字の並びが表す自然数、10 の何乗を掛けるか、の 3 つで表す。" := Decimal
reading_phrase castDecimalMk (neg : Bool) (n : Nat) (e : Int) : "負の数かどうか：{neg}、数字の並び：{n}、10 の指数：{e}からなる十進表記の数" := Decimal.mk neg n e
reading_phrase castDecimalNeg (d : Decimal) : "{d}の符号が負かどうか" := d.neg
reading_phrase castDecimalDigits (d : Decimal) : "{d}の、小数点を除いた数字の並びが表す自然数" := d.digits
reading_phrase castDecimalExponent (d : Decimal) : "{d}の 10 の指数" := d.exponent
reading_phrase castDecimalScaled (d : Decimal) (k : Nat) : "{d}を 10 の{k}乗倍し、四捨五入した整数" note "ちょうど中間なら、0 から遠いほうに丸める。" := d.scaled k
reading_phrase castExponentOf (cs : List Char) : "指数の部分{cs}を読んだ結果"
  note "指数として読めなければ「値なし」が中に入る。5 桁以上なら、決まらないものとして、全体が値なしになる。" := exponentOf cs
reading_noun castDecimalReading : "十進表記の読み取り結果" note "読めた数、数でないこと、決まらないことのどれか。" := DecimalReading
reading_phrase castDecimalReadingNumber (d : Decimal) : "数{d}が読めたという結果" := DecimalReading.number d
reading_phrase castDecimalReadingFails : "十進法の数として読めないという結果" := DecimalReading.fails
reading_phrase castDecimalReadingUnsettled : "十進法の数としての読み方が決まらないという結果" := DecimalReading.unsettled
reading_phrase castReadDecimal (cs : List Char) : "{cs}を十進法の数として読んだ結果"
  note "符号（無くてもよい）、1 つ以上の数字と多くても 1 つの小数点、e か E と指数（無くてもよい）。指数が 5 桁以上のものは、決まらないものとする。" := readDecimal cs
reading_phrase castReadScaled (k : Nat) (make : Int → Option Datum) (cs : List Char) :
    "{cs}を小数点以下{k}桁の数として読み、{make}で値にした結果"
  note "値にする関数には、桁の数だけ 10 を掛けて四捨五入した整数を渡す。それが値なしを返せば、読めないという結果になる。小数点の前に数字が無く、指数が負のものは、決まらないものとする。" := readScaled k make cs
reading_phrase castReadScaledFn (k : Nat) (make : Int → Option Datum) : "小数点以下{k}桁の数として読み、{make}で値にする読み方" := readScaled k make
reading_phrase castNumericDatum (n : Int) : "10 の 9 乗倍すると{n}になる NUMERIC の値（範囲になければ値なし）" := numericDatum? n
reading_phrase castNumericDatumFn : "10 の 9 乗倍した整数から NUMERIC の値を作る関数（範囲になければ値なし）" := numericDatum?
reading_phrase castBignumericDatum (n : Int) : "10 の 38 乗倍すると{n}になる BIGNUMERIC の値（範囲になければ値なし）" := bignumericDatum? n
reading_phrase castBignumericDatumFn : "10 の 38 乗倍した整数から BIGNUMERIC の値を作る関数（範囲になければ値なし）" := bignumericDatum?
reading_phrase castDecimalFloat (neg : Bool) (n : Nat) (e : Int) : "{n}×10 の{e}乗に最も近い FLOAT64 の値（負にするかどうか：{neg}）"
  note "ちょうど中間なら、仮数が偶数のほう。大きすぎれば無限大になる。" := decimalFloat neg n e
reading_phrase castReadFloat (cs : List Char) : "{cs}を FLOAT64 として読んだ結果"
  note "十進法の数か、inf、infinity、nan（大文字と小文字を区別しない。符号を付けられる）。無限大になるほど大きな数、十六進法の数、nan( で始まるものは、決まらないものとする。" := readFloat cs
reading_phrase castReadFloatFn : "FLOAT64 としての読み方" := readFloat
reading_phrase castReadLoose (read : List Char → TextRead) (cs : List Char) : "{cs}を、PARSE_NUMERIC のように緩めた{read}で読んだ結果"
  note "元の読み方で読めれば、その値。読めなくても、数字、コンマ、小数点、符号、e、空白、ASCII の外の文字だけからなるなら、決まらないものとし、ほかは失敗する。" := readLoose read cs
reading_phrase castReadLooseFn (read : List Char → TextRead) : "PARSE_NUMERIC のように緩めた{read}"
  note "元の読み方で読めれば、その値。読めなくても、数字、コンマ、小数点、符号、e、空白、ASCII の外の文字だけからなるなら、決まらないものとし、ほかは失敗する。" := readLoose read

reading_phrase castDateOf (cs : List Char) : "年-月-日の形の{cs}が表す日付（1970-01-01 からの日数で、形が合わないか、その日付が無ければ値なし）"
  note "年は 4 桁、月と日は 1 桁か 2 桁。" := dateOf? cs
reading_noun castTimeReading : "時刻の読み取り結果" note "真夜中からのマイクロ秒、時刻でないこと、決まらないことのどれか。" := TimeReading
reading_phrase castTimeReadingMicros (us : Nat) : "真夜中から{us}マイクロ秒の時刻が読めたという結果" := TimeReading.micros us
reading_phrase castTimeReadingFails : "時刻として読めないという結果" := TimeReading.fails
reading_phrase castTimeReadingUnsettled : "時刻としての読み方が決まらないという結果" := TimeReading.unsettled
reading_phrase castReadClock (cs : List Char) : "時:分:秒の形の{cs}を、真夜中からのマイクロ秒として読んだ結果"
  note "時、分、秒は 1 桁か 2 桁で、秒には 6 桁までの小数を続けられる。秒が 60 のものは、決まらないものとする。" := readClock cs
reading_phrase castReadTime (cs : List Char) : "{cs}を TIME として読んだ結果" := readTime cs
reading_phrase castReadTimeFn : "TIME としての読み方" := readTime
reading_phrase castCutDate (cs : List Char) : "{cs}を、日付の後の区切り（空白、T、t）の前で 2 つに分けた組" note "区切りの文字は、後ろの部分の先頭に残る。" := cutDate cs
reading_phrase castReadDatetime (cs : List Char) : "{cs}を DATETIME として読んだ結果"
  note "日付だけなら、その日の 0 時。日付の後に空白か T か t を 1 つ置いて、時刻を続けられる。" := readDatetime cs
reading_phrase castReadDatetimeFn : "DATETIME としての読み方" := readDatetime
reading_phrase castOffsetOf (cs : List Char) : "時刻の後の{cs}が表す、UTC との差のマイクロ秒（時間帯の名前など、ほかの書き方なら値なし）"
  note "何も無いもの、Z（小文字でもよい）、空白 1 つと UTC は 0。+09、+0900、-08:00 は書いてあるとおりの差で、14 時間まで。空白 1 つと UTC の後に差を続けてもよい。" := offsetOf? cs
reading_phrase castSignedOffset (cs : List Char) : "符号の付いた{cs}が表す、UTC との差のマイクロ秒（ほかの書き方なら値なし）" note "+9、+09、+0900、-08:00 の形で、14 時間まで。" := signedOffset? cs
reading_phrase castStampRead (t : Int) : "時刻{t}を TIMESTAMP として読んだ結果（範囲の外なら失敗）" := stampRead t
reading_phrase castIsClockChar (c : Char) : "文字{c}が、数字、コロン、小数点のどれかであるかどうか" := isClockChar c
reading_phrase castReadTimestamp (cs : List Char) : "{cs}を TIMESTAMP として読んだ結果"
  note "DATETIME と同じ形に、UTC との差を続けられる。何も続けなければ UTC。時刻の無い日付に時間帯の名前を続けたものは、失敗する。時刻に時間帯の名前を続けたものと、年が 5 桁のものは、決まらないものとする。" := readTimestamp cs
reading_phrase castReadTimestampFn : "TIMESTAMP としての読み方" := readTimestamp

reading_phrase castReadInterval (cs : List Char) : "{cs}を INTERVAL として読んだ結果"
  note "年-月 日 時:分:秒 の形（月は 12 未満、分と秒は 60 未満）だけを定め、省いた形や ISO 8601 の形など、ほかの文字列は決まらないものとする。" := readInterval cs
reading_phrase castReadIntervalFn : "INTERVAL としての読み方" := readInterval
reading_noun castBoundReading : "範囲の端の読み取り結果" note "端の値、端が無いこと、読めないこと、決まらないことのどれか。" := BoundReading
reading_phrase castBoundReadingBound (x : Option Int) : "範囲の端{x}が読めたという結果" note "値なしは、端が無い（UNBOUNDED）こと。値は、日やマイクロ秒の数。" := BoundReading.bound x
reading_phrase castBoundReadingFails : "範囲の端として読めないという結果" := BoundReading.fails
reading_phrase castBoundReadingUnsettled : "範囲の端としての読み方が決まらないという結果" := BoundReading.unsettled
reading_phrase castDatumPoint (d : Datum) : "{d}が DATE、DATETIME、TIMESTAMP の値であるときの、日やマイクロ秒の数（ほかの型なら値なし）" := d.point?
reading_phrase castReadPoint (r : RangeOf) (cs : List Char) : "{cs}を、{r}の範囲の端に置く日時の値として読んだ結果" := readPoint r cs
reading_phrase castReadBound (r : RangeOf) (cs : List Char) : "{cs}を、{r}の範囲の端として読んだ結果"
  note "UNBOUNDED と NULL は、端が無いこと。値として読めないものは、決まらないものとする。" := readBound r cs
reading_phrase castReadRange (r : RangeOf) (cs : List Char) : "{cs}を、{r}の RANGE として読んだ結果"
  note "[始まり, 終わり) の形で、端は値か UNBOUNDED か NULL。始まりが終わりより前でなければ失敗する。端が読めないものなど、ほかの文字列は決まらないものとする。" := readRange r cs
reading_phrase castReadRangeFn (r : RangeOf) : "{r}の RANGE としての読み方" := readRange r

/-! ## Values written as texts (`Core.Lib.Cast.Write`) -/

reading_phrase castNatChars (n : Nat) : "自然数{n}を十進法で書いた文字の並び" := natChars n
reading_phrase castIntChars (i : Int) : "整数{i}を十進法で書いた文字の並び（負なら - で始まる）" := intChars i
reading_phrase castPadChars (w n : Nat) : "{n}を十進法で書き、{w}桁に足りない分を左から 0 で埋めた文字の並び" := padChars w n
reading_phrase castDropZeros (cs : List Char) : "{cs}の末尾に続く 0 を除いた文字の並び" := dropZeros cs
reading_phrase castDecimalChars (k : Nat) (x : Int) : "10 の{k}乗分の{x}という数を、十進法で書いた文字の並び"
  note "小数の末尾の 0 は書かず、小数の部分が無ければ小数点も書かない。" := decimalChars k x
reading_phrase castSubsecondChars (us : Nat) : "1 秒に満たない{us}マイクロ秒を、小数点から書いた文字の並び"
  note "0 なら何も書かない。ミリ秒で割り切れれば 3 桁、そうでなければ 6 桁。" := subsecondChars us
reading_phrase castSubsecondNanoChars (ns : Nat) : "1 秒に満たない{ns}ナノ秒を、小数点から書いた文字の並び"
  note "0 なら何も書かない。割り切れる桁に応じて、3 桁、6 桁、9 桁のどれか。" := subsecondNanoChars ns
reading_phrase castDateChars (d : Int) : "1970-01-01 から{d}日目の日付を、YYYY-MM-DD の形で書いた文字の並び" := dateChars d
reading_phrase castDateCharsFn : "日付を YYYY-MM-DD の形で書く関数" := dateChars
reading_phrase castTimeChars (us : Nat) : "真夜中から{us}マイクロ秒の時刻を、HH:MM:SS の形で書いた文字の並び" note "秒に満たない部分があれば、3 桁か 6 桁の小数を続ける。" := timeChars us
reading_phrase castDatetimeChars (us : Int) : "1970-01-01 00:00:00 から{us}マイクロ秒の日付と時刻を、間に空白を置いて書いた文字の並び" := datetimeChars us
reading_phrase castDatetimeCharsFn : "日付と時刻を、間に空白を置いて書く関数" := datetimeChars
reading_phrase castTimestampChars (us : Int) : "1970-01-01 00:00:00 UTC から{us}マイクロ秒の時点を、UTC の日付と時刻に +00 を付けて書いた文字の並び" := timestampChars us
reading_phrase castTimestampCharsFn : "時点を、UTC の日付と時刻に +00 を付けて書く関数" := timestampChars
reading_phrase castIntervalChars (m d us : Int) : "{m}か月、{d}日、{us}ナノ秒の期間を、年-月 日 時:分:秒の形で書いた文字の並び"
  note "桁は 0 で埋めない。月、日、時刻のうち負のものには、それぞれの前に - を付ける。" := intervalChars m d us
reading_phrase castRangeChars (write : Int → List Char) (a b : Option Int) : "始まり{a}、終わり{b}の範囲を、端の値を{write}で書いて表した文字の並び"
  note "[始まり, 終わり) の形。端が無いところは UNBOUNDED と書く。" := rangeChars write a b
reading_phrase castUtf8Bytes (cs : List Char) : "{cs}を UTF-8 で表したバイト列" := utf8Bytes cs
reading_phrase castUtf8Char (bs : List UInt8) (n code : Nat) : "{bs}の先頭{n}バイトが UTF-8 で表す、番号{code}の文字（その文字の正しい書き方と一致しなければ値なし）" := utf8Char? bs n code
reading_phrase castUtf8Chars (bs : List UInt8) : "{bs}が UTF-8 で表す文字の並び（正しい UTF-8 でなければ値なし）" := utf8Chars? bs

/-! ## What a family of functions states (`Core.Lib.Family`) -/

reading_noun familyCtor : "Lean での関数の表記" note "構成子とその引数、自然数、名前、型、型の並びのどれか。変換結果を Lean の文字にするときに使う。" := Ctor
reading_phrase familyCtorMk (n : String) (as : List Ctor) : "名前{n}に引数{as}を付けた、Lean での関数の表記" := Ctor.mk n as
reading_phrase familyCtorNat (n : Nat) : "自然数{n}だけの、Lean での関数の表記" := Ctor.nat n
reading_phrase familyCtorStr (s : String) : "名前{s}だけの、Lean での関数の表記" := Ctor.str s
reading_phrase familyCtorType (t : SqlType) : "型{t}だけの、Lean での関数の表記" := Ctor.type t
reading_phrase familyCtorTypes (ts : List SqlType) : "型の並び{ts}だけの、Lean での関数の表記" := Ctor.types ts
reading_noun familyOf (F : Type) : "{F}に属する各関数の厳密な意味"
  note "関数ごとに、引数の型から決まる結果の型、引数の値から決まる値かエラー、失敗しないかどうかなどを定め、それらが食い違わないことの証明を添えたもの。" := Family F
reading_phrase familySig {F : Type} [Family F] (f : F) (ts : List SqlType) : "引数の型が{ts}であるときの、関数{f}の結果の型（受け付けない組なら値なし）" := Family.sig f ts
reading_phrase familyForms {F : Type} [Family F] (f : F) : "関数{f}について、対応する関数の一覧に載せる引数の型の組" := Family.forms f
reading_phrase familyApp {F : Type} [Family F] (f : F) (vs : List Value) : "関数{f}の、引数{vs}での値かエラー" := Family.app f vs
reading_phrase familyTotal {F : Type} [Family F] (f : F) : "関数{f}が、型の合う引数で決して失敗しないと定めているかどうか" := Family.total f
reading_phrase familyMeasures {F : Type} [Family F] (f : F) : "関数{f}が求める大きさの種類（件数や長さを求める関数でなければ値なし）"
  note "その大きさが INT64 に収まることは、実行環境の容量についての前提として扱う。" := Family.measures f
reading_phrase familyStatic {F : Type} [Family F] (f : F) : "関数{f}が、型の合う引数で、大きさが INT64 に収まらないときのほかは失敗しないと定めているかどうか" := Family.static f
reading_phrase familyText {F : Type} [Family F] (f : F) : "関数{f}の、SQL での表記" := Family.text f
reading_phrase familyCode {F : Type} [Family F] (f : F) : "関数{f}を同じ仲間のほかの関数と見分ける、自然数の並び" := Family.code f
reading_phrase familyCtorOf {F : Type} [Family F] (f : F) : "関数{f}の、Lean での表記" := Family.ctor f
reading_phrase familyStrict (f : List Datum → Except Err Value) (vs : List Value) : "{vs}に NULL が 1 つでもあれば NULL、なければ、その値の並びに{f}を適用した結果" := strictN f vs
reading_phrase familyFine (r : Except Err Value) (u : SqlType) : "{r}は成功していて、その値は型{u}を持つ" note "NULL は、どの型も持つ。" := Fine r u
reading_phrase familyJudged (r : Except Err Value) (u : SqlType) : "{r}は、型{u}を持つ値であるか、SQL の処理で起こるエラーである"
  note "列が無い、テーブルが無い、型が食い違うという、実行計画の不備を表すエラーにはならないこと。" := Judged r u

/-! ## Functions on numbers (`Core.Lib.Number`) -/

reading_phrase numberNumericOne : "NUMERIC の 1 を表す整数（10 の 9 乗）" note "NUMERIC の値は、10 の 9 乗倍した整数で表す。" := numericOne
reading_phrase numberBignumericOne : "BIGNUMERIC の 1 を表す整数（10 の 38 乗）" note "BIGNUMERIC の値は、10 の 38 乗倍した整数で表す。" := bignumericOne
reading_phrase numberNumeric (x : Int) : "10 の 9 乗倍すると{x}になる NUMERIC の値（範囲になければ桁あふれのエラー）" := numeric? x
reading_phrase numberBignumeric (x : Int) : "10 の 38 乗倍すると{x}になる BIGNUMERIC の値（範囲になければ桁あふれのエラー）" := bignumeric? x
reading_phrase numberRoundDiv (n d : Int) : "{n}を{d}で割った商を四捨五入した整数" note "最も近い整数。ちょうど中間なら、0 から遠いほう。" := roundDiv n d
reading_phrase numberFloorTo (one x : Int) : "{x}を超えない最大の、{one}の倍数" := floorTo one x
reading_phrase numberCeilTo (one x : Int) : "{x}を下回らない最小の、{one}の倍数" := ceilTo one x
reading_phrase numberWholeFloat (s : Float.Model.UnpackedFloat.Sign) (n : Nat) : "符号が{s}で絶対値が{n}の整数を表す FLOAT64 の値"
  note "ちょうど表せない大きな整数は、FLOAT64 の値に丸める。0 にも符号が残る。" := wholeFloat s n
reading_phrase numberToWhole (r : Float.Model.UnpackedFloat.Sign → Nat → Nat → Nat → Nat) (x : Float.Model) :
    "{x}を、丸め方{r}で整数にした FLOAT64 の値"
  note "丸め方は、符号、絶対値の整数の部分、余り、割る数から、結果の絶対値を決める。無限大、NaN、もともと整数の値は変わらない。" := toWhole r x
reading_phrase numberToWholeFn (r : Float.Model.UnpackedFloat.Sign → Nat → Nat → Nat → Nat) : "丸め方{r}で FLOAT64 の値を整数にする関数"
  note "丸め方は、符号、絶対値の整数の部分、余り、割る数から、結果の絶対値を決める。無限大、NaN、もともと整数の値は変わらない。" := toWhole r
reading_phrase numberTruncFloat (x : Float.Model) : "{x}の小数の部分を 0 の方向に切り捨てた FLOAT64 の値" note "無限大と NaN は変わらない。" := truncFloat x
reading_phrase numberFloorFloat (x : Float.Model) : "{x}を超えない最大の整数を表す FLOAT64 の値" note "無限大と NaN は変わらない。" := floorFloat x
reading_phrase numberCeilFloat (x : Float.Model) : "{x}を下回らない最小の整数を表す FLOAT64 の値" note "無限大と NaN は変わらない。" := ceilFloat x
reading_phrase numberRoundFloat (x : Float.Model) : "{x}を四捨五入した整数を表す FLOAT64 の値" note "ちょうど中間なら、0 から遠いほう。無限大と NaN は変わらない。" := roundFloat x
reading_phrase numberSignFloat (x : Float.Model) : "{x}の符号を表す FLOAT64 の値（正なら 1、負なら -1、0 なら 0、NaN なら NaN）" := signFloat x
reading_phrase numberBits (x : Int) : "INT64 の整数{x}を 2 の補数で書いた 64 ビットの並び" := bits64 x
reading_phrase numberBytesNat (bs : List UInt8) : "{bs}を、先頭のバイトを最上位とする 1 つの数とみなした自然数" := bytesNat bs
reading_phrase numberNatBytes (n x : Nat) : "{n}バイトで自然数{x}を表した、最上位のバイトから始まるバイト列" note "収まらない上位の桁は捨てる。" := natBytes n x
reading_phrase numberOnesOf (n x : Nat) : "下位{n}ビットのうち、{x}で 1 であるビットの数" := onesOf n x
reading_phrase numberBytesWith (f : UInt8 → UInt8 → UInt8) (a b : List UInt8) : "{a}と{b}に、同じ位置のバイトごとに{f}を行ったバイト列（長さが違えばエラー）" := bytesWith f a b
reading_phrase numberDatumIsNaN (d : Datum) : "NULL でない値{d}が NaN かどうか" := d.isNaN
reading_phrase numberAscending (xs : List Value) : "{xs}が、NULL も NaN も含まず、小さい順に並んでいるかどうか" note "等しい値が続いてもよい。RANGE_BUCKET の配列に求められる条件。" := ascending xs
reading_phrase numberBucketOf (p : Datum) (xs : List Value) : "{xs}の先頭から続く、{p}より大きくない要素の数" note "NULL の要素があれば、そこで終わる。" := bucketOf p xs

reading_phrase numberSame (types : List SqlType) (n : Nat) (ts : List SqlType) : "引数の型{ts}が、{types}のどれか 1 つの型を{n}個並べたものであるときの、その型（そうでなければ値なし）"
  note "引数が 1 個か 2 個の関数のためのもので、ほかの個数では値なし。" := NumberFn.same types n ts
reading_phrase numberSameFn (types : List SqlType) (n : Nat) : "{types}のどれか 1 つの型の引数を{n}個取り、同じ型の値を返すという型の決まり" := NumberFn.same types n
reading_phrase numberExactTypes : "誤差なく足し算のできる数の型の一覧（INT64、NUMERIC、BIGNUMERIC）" := NumberFn.exactTypes
reading_phrase numberPointTypes : "小数を表せる数の型の一覧（NUMERIC、BIGNUMERIC、FLOAT64）" := NumberFn.pointTypes
reading_phrase numberSig (f : NumberFn) (ts : List SqlType) : "引数の型が{ts}であるときの、数の関数{f}の結果の型（受け付けない組なら値なし）" := f.sig ts
reading_phrase numberOn (f : NumberFn) (ds : List Datum) : "数の関数{f}の、NULL でない引数{ds}での値かエラー" := f.on ds
reading_phrase numberOnFn (f : NumberFn) : "NULL でない引数についての、数の関数{f}の計算" := f.on
reading_phrase numberApp (f : NumberFn) (vs : List Value) : "数の関数{f}の、引数{vs}での値かエラー" note "引数に NULL が 1 つでもあれば NULL。" := f.app vs
reading_phrase numberTotal (f : NumberFn) : "数の関数{f}が、型の合う引数で決して失敗しないと定めているかどうか" := f.total
reading_phrase numberMeasures (f : NumberFn) : "数の関数{f}が求める大きさの種類（BIT_COUNT のほかは値なし）" := f.measures
reading_phrase numberText (f : NumberFn) : "数の関数{f}の、SQL での表記" := f.text
reading_phrase numberName (f : NumberFn) : "数の関数{f}の、Lean での構成子の名前" := f.name
reading_phrase numberForms (f : NumberFn) : "数の関数{f}について、対応する関数の一覧に載せる引数の型の組" := f.forms

/-! ## Functions that belong to no other family (`Core.Lib.Other`) -/

reading_phrase otherAlike (a b : Value) : "{a}と{b}が、NULL どうし、NaN どうしも同じとみなして等しいかどうか（比べられない型なら値なし）"
  note "IS DISTINCT FROM の比較。" := alike a b
reading_phrase otherMaskByte (bits : Nat) (b : UInt8) : "バイト{b}の上位{bits}ビットを残し、ほかを 0 にしたバイト" := maskByte bits b
reading_phrase otherKeepBits (bits : Nat) (bs : List UInt8) : "{bs}の先頭から{bits}ビットを残し、ほかを 0 にしたバイト列" note "長さは変わらない。" := keepBits bits bs
reading_phrase otherFourBytes (n : Nat) : "{n}を、最上位から順に並べた 4 バイトで表したバイト列" note "4 バイトに収まらない上位の桁は捨てる。" := fourBytes n
reading_phrase otherRaisedType (i : Nat) : "型の一覧の位置{i}（先頭が位置 0）にある型（無ければ INT64）" := OtherFn.raisedType i
reading_phrase otherSig (f : OtherFn) (ts : List SqlType) : "引数の型が{ts}であるときの、そのほかの関数{f}の結果の型（受け付けない組なら値なし）" := f.sig ts
reading_phrase otherApp (f : OtherFn) (vs : List Value) : "そのほかの関数{f}の、引数{vs}での値かエラー" := f.app vs
reading_phrase otherText (f : OtherFn) : "そのほかの関数{f}の、SQL での表記" note "SQL に書けないものは、働きを英語で述べる。" := f.text
reading_phrase otherTotal (f : OtherFn) : "そのほかの関数{f}が、型の合う引数で決して失敗しないと定めているかどうか" := f.total
reading_phrase otherForms (f : OtherFn) : "そのほかの関数{f}について、対応する関数の一覧に載せる引数の型の組" := f.forms
reading_phrase otherCode (f : OtherFn) : "そのほかの関数{f}をほかの関数と見分ける、自然数の並び" := f.code

end Flowtract.Words
