import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Parts.Addresses — words for what is known of the functions in `Core.Builtin.Number`, `.Other`, `.Shape` and `.Spec` -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## Functions of numbers (`Flowtract.GoogleSql.Core.Builtin.Number`) -/

reading_phrase nfBest (better : Datum → Datum → Bool) (d : Datum) (ds : List Datum) : "値{d}、一覧{ds}の順に見て、{better}で選んだ最もよい値"
  note "判定が真になるのは、1 つ目の値が 2 つ目の値よりよいとき。優劣の付かない値があれば、先のものを選ぶ。" := NumberFact.best better d ds
reading_phrase nfBestOf (better : Datum → Datum → Bool) (ds : List Datum) : "一覧{ds}から{better}で選んだ最もよい値（空の一覧では JSON の null）"
  note "優劣の付かない値があれば、先のものを選ぶ。" := NumberFact.bestOf better ds
reading_phrase nfExtreme (better : Datum → Datum → Bool) (ds : List Datum) : "一覧{ds}から{better}で最もよい値を選ぶ関数の、分かっている結果（分からなければ値なし）"
  note "NaN があれば NaN。最もよい値と = で等しいが同じ値ではないもの（0.0 に対する -0.0、1 か月に対する 30 日など）が一覧にあれば、どちらを返すかは文書に無いので、分からないとする。" := NumberFact.extreme better ds
reading_phrase nfExtremeFact (better : Datum → Datum → Bool) (ds : List Datum) (d : Datum) : "値{d}が、一覧{ds}にあり、そこから{better}で選んだ最もよい値に等しいかどうか"
  note "等しいとは、同じ値であるか、= で比べて真になること。" := NumberFact.extremeFact better ds d
reading_phrase nfIsGreater (a b : Datum) : "SQL の < で比べて、値{a}が値{b}より大きいかどうか"
  note "NaN との比較と、< で比べられない組では偽。" := NumberFact.isGreater a b
reading_phrase nfIsGreaterFn : "1 つ目の値が 2 つ目の値より大きいかどうかの判定" := NumberFact.isGreater
reading_phrase nfIsLess (a b : Datum) : "SQL の < で比べて、値{a}が値{b}より小さいかどうか"
  note "NaN との比較と、< で比べられない組では偽。" := NumberFact.isLess a b
reading_phrase nfIsLessFn : "1 つ目の値が 2 つ目の値より小さいかどうかの判定" := NumberFact.isLess

reading_phrase nfHalfEven (x u : Int) : "整数{x}に最も近い、{u}の整数倍（ちょうど中間なら偶数倍のほう）"
  note "倍数の単位が正の整数のときの意味。関数の定義では、10 の累乗だけを渡す。" := NumberFact.halfEven x u
reading_phrase nfHalfEvenFn : "最も近い整数倍への丸め（ちょうど中間なら偶数倍のほう）" := NumberFact.halfEven
reading_phrase nfHalfAway (x u : Int) : "整数{x}に最も近い、{u}の整数倍（ちょうど中間なら 0 から遠いほう）"
  note "倍数の単位が正の整数のときの意味。関数の定義では、10 の累乗だけを渡す。" := NumberFact.halfAway x u
reading_phrase nfHalfAwayFn : "最も近い整数倍への丸め（ちょうど中間なら 0 から遠いほう）" := NumberFact.halfAway
reading_phrase nfTowardZero (x u : Int) : "整数{x}を、0 に近づく向きに切り捨てた、{u}の整数倍" := NumberFact.towardZero x u
reading_phrase nfTowardZeroFn : "0 に近づく向きの、整数倍への切り捨て" := NumberFact.towardZero
reading_phrase nfToPlaces (r : Int → Int → Int) (s whole : Nat) (x n : Int) :
    "10 の{s}乗倍した整数{x}で表した数を、{r}によって小数点以下{n}桁にしたもの（整数部は最大{whole}桁）"
  note "結果も、同じ倍率の整数で表す。桁数が倍率の桁以上なら、数は変わらない。整数部の最大の桁数を超えて丸めると 0 になる。桁数が負なら、整数部を丸める。" := NumberFact.toPlaces r s whole x n
reading_phrase nfNumericIn (x : Int) : "10 の 9 乗倍した整数が{x}である NUMERIC の値（NUMERIC の範囲を超えれば値なし）" := NumberFact.numericIn x
reading_phrase nfBignumericIn (x : Int) : "10 の 38 乗倍した整数が{x}である BIGNUMERIC の値（BIGNUMERIC の範囲を超えれば値なし）" := NumberFact.bignumericIn x
reading_phrase nfFloatPlaces (whole : Float.Model → Float.Model) (x : Float.Model) (n : Int) :
    "FLOAT64 の{x}を小数点以下{n}桁にした、分かっている結果（整数にするときは{whole}を使い、分からなければ値なし）"
  note "桁数が 0 なら、整数にした値。ほかの桁数では、無限大、NaN、0 がそのまま返ることだけが分かっていて、ほかの数の最後の桁は定めない。" := NumberFact.floatPlaces whole x n

reading_phrase nfNegInf : "FLOAT64 の負の無限大" := NumberFact.negInf
reading_phrase nfIsNeg (x : Float.Model) : "浮動小数点数{x}が 0 より小さいかどうか（NaN なら偽）" := NumberFact.isNeg x
reading_phrase nfIsZero (x : Float.Model) : "浮動小数点数{x}が 0 に等しいかどうか（-0.0 も真）" := NumberFact.isZero x
reading_phrase nfAtFloat (f : NumberFact) (x : Float.Model) : "FLOAT64 の引数{x}に対する{f}の、分かっている結果（分からなければ値なし）"
  note "分かっている結果は、値かエラー。分かっている結果の中身が「値なし」なら、エラーになることを表す。" := NumberFact.atFloat f x
reading_phrase nfPowAt (x y : Float.Model) : "FLOAT64 の{x}の{y}乗（POW）の、分かっている結果（分からなければ値なし）"
  note "分かっている結果は、値かエラー。分かっている結果の中身が「値なし」なら、エラーになることを表す。分かっているのは、無限大、0、1 などの特別な引数と、エラーになる引数だけ。" := NumberFact.powAt x y
reading_phrase nfLogAt (x y : Float.Model) : "FLOAT64 の{x}の、底を{y}とする対数（LOG）の、分かっている結果（分からなければ値なし）"
  note "分かっている結果は、値かエラー。分かっている結果の中身が「値なし」なら、エラーになることを表す。分かっているのは、無限大を含む一部の引数と、エラーになる引数だけ。" := NumberFact.logAt x y
reading_phrase nfAtan2At (x y : Float.Model) : "FLOAT64 の 1 つ目の引数{x}、2 つ目の引数{y}に対する ATAN2 の、分かっている結果（分からなければ値なし）"
  note "分かっているのは、NaN を含む引数と、2 つ目が正の無限大で結果が 0 になる引数だけ。2 つの 0 の結果は、0 の符号で変わるので、決めていない。" := NumberFact.atan2At x y
reading_phrase nfIeeeAt (x y : Float.Model) : "FLOAT64 の{x}を{y}で割った結果（IEEE_DIVIDE）のうち、分かっているもの（分からなければ値なし）"
  note "0 でも NaN でもない数を 0 で割った結果は、無限大であることだけが分かっていて、その符号は、0 の符号で変わるので、決めていない。ほかの商は IEEE 754 の値。" := NumberFact.ieeeAt x y

reading_phrase nfIsLeZero (d : Datum) : "値{d}が 0 以下の数かどうか（NaN も真）"
  note "NUMERIC、BIGNUMERIC、FLOAT64 の値だけを見る。ほかの型の値では偽。" := NumberFact.isLeZero d
reading_phrase nfNotNegative (d : Datum) : "値{d}を負の数でないとみなすかどうか（NaN も真）"
  note "NUMERIC、BIGNUMERIC、FLOAT64 の値だけを見る。ほかの型の値では、INT64 の負の数でも真。" := NumberFact.notNegative d
reading_phrase nfRounded : "NUMERIC、BIGNUMERIC、FLOAT64 の 3 つの型の一覧" note "ROUND、TRUNC、SQRT、対数などが受け付ける数の型。" := NumberFact.rounded
reading_phrase nfUpTo4 (t : SqlType) : "型{t}だけを 1 個から 4 個まで並べた、引数の型の並びの一覧" := NumberFact.upTo4 t
reading_phrase nfUpTo4Fn : "型から、それだけを 1 個から 4 個まで並べた引数の型の並びの一覧を作る関数" := NumberFact.upTo4
reading_phrase nfForms (f : NumberFact) : "数の{f}について関数の一覧に載せる、引数の型の並びの一覧"
  note "引数が 4 つまでのもの。GREATEST と LEAST は、もっと多くの引数も受け付ける。" := NumberFact.forms f
reading_phrase nfHeadType (ds : List Datum) : "値の一覧{ds}の先頭の値の型（空の一覧では BOOL）"
  note "先頭が ARRAY、STRUCT、RANGE の値なら JSON とする。数の関数はこれらの値を受け付けないので、使われるのはほかの型の値だけ。" := NumberFact.headType ds
reading_phrase nfHeadTypeFn : "値の一覧からその先頭の値の型を求める関数" := NumberFact.headType

/-! ## Addresses (`Flowtract.GoogleSql.Core.Builtin.Other`) -/

reading_phrase ofIpv4Chars (a b c d : UInt8) : "4 つのバイト{a}、{b}、{c}、{d}を十進数で書き、点でつないだ文字の並び" := OtherFact.ipv4Chars a b c d
reading_phrase ofIpv4Of (s : String) : "文字列{s}が表す IPv4 の住所の 4 バイト（その書き方でなければ値なし）"
  note "0 から 255 までの 4 つの数を点でつないだ書き方だけを読む。余分な 0 を付けた数は読まない。" := OtherFact.ipv4Of? s
reading_phrase ofAddressLength (bs : List UInt8) : "バイト列{bs}の長さが IP の住所の長さ（4 バイトか 16 バイト）かどうか" := OtherFact.addressLength bs
reading_phrase ofKnownAddress (vs : List Value) : "引数{vs}の文字列を IP の住所のバイト列にした、分かっている結果（分からなければ値なし）"
  note "分かっているのは、IPv4 の住所を表す文字列だけ。IPv6 の住所や、住所でない文字列については、何も定めない。" := OtherFact.knownAddress vs
reading_phrase ofKnownAddressFn : "文字列の引数から、IP の住所のバイト列として分かっている結果を求める関数" := OtherFact.knownAddress

/-! ## Entries with one type of result (`Flowtract.GoogleSql.Core.Builtin.Shape`) -/

reading_phrase shGiving (text : String) (takes : List SqlType → Bool) (forms : List (List SqlType)) (u : SqlType) :
    "結果の型がいつも{u}である関数について分かっていること（関数の名前：{text}、引数の型の並びを受け付けるかの判定：{takes}、関数の一覧に載せる引数の型の並び：{forms}）"
  note "結果の値は定めない。ほかの項目は初めの値のままで、NULL の引数には NULL を返し、NULL でない引数には NULL を返さず、失敗しうるとする。" := Entry.giving text takes forms u
reading_phrase shByFirst {α : Type} (a b : α) (vs : List Value) : "引数{vs}の先頭が JSON の値なら{a}、それ以外なら{b}となるもの"
  note "先頭の引数が NULL のときと、引数が 1 つも無いときは、後のほうになる。" := byFirst a b vs
reading_phrase shByFirstFn {α : Type} (a b : α) : "先頭の引数が JSON の値なら{a}、それ以外なら{b}を返す関数" := byFirst a b
reading_phrase shSure (e : Entry) (known : List Value → Option (Except Err Value)) : "{e}の、値を定めている引数とその結果を、{known}で定め直したもの"
  note "定める結果のうち、関数についてほかに述べたこと（結果の型、失敗しうるかなど）に合うものだけを使う。合わないものは、定めていないとみなす。" := Entry.sure e known

/-! ## Types of values (`Flowtract.GoogleSql.Core.Builtin.Spec`) -/

reading_phrase spScalarType (d : Datum) : "値{d}から読み取れる型（ARRAY、STRUCT、RANGE の値では JSON とする）"
  note "部分を持たない値では、その値の型になる。部分を持つ値について JSON とするのは仮の答えで、その値の型を述べるものではない。" := Datum.scalarType d

end Flowtract.Words
