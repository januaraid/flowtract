import Flowtract.Words.Functions.Base
import Flowtract.GoogleSql.Core.Rel

/-!
# Words for the places in a window, and for the functions of which only some facts are known

The definitions behind the window functions (`Core.Agg.Pos`), the description of a function that is not settled
(`Core.Builtin`), and its families for arrays, conversions and JSON. Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## Places in a window (`Core.Agg.Pos`) -/

reading_phrase posKeyPlus (k : Int) (v : Value) : "順序のキー{v}から{k}だけ離れた値"
  note "RANGE の範囲の端を求めるための足し算。NULL と、数でない値はそのまま。NUMERIC と BIGNUMERIC では内部の整数に足す。FLOAT64 では、数を 64 ビットの表現とみなした FLOAT64 の値を足す（負なら引く）。桁あふれのエラーは起こらない。" := Value.plus k v
reading_phrase posFrameUpto (f : Core.Frame) (ds : List Dir) (key : Nat → List Value) (i j : Nat) :
    "行{j}が、行{i}から見た{f}の終わりまでに入るかどうか（キーの向き{ds}、行ごとのキー{key}）"
  note "終わりの端だけを調べる。始まりの端は調べない。" := Core.Frame.upto f ds key i j
reading_phrase posSpotOf (rows : List Row) (ds : List Dir) (key : Nat → List Value) (fr : Option Core.Frame) (i : Nat) :
    "引数の行{rows}の区画での、番号{i}（先頭が 0）の行の場所（キーの向き{ds}、行ごとのキー{key}、範囲{fr}）"
  note "ウィンドウ関数がその行について見るもの。前に来る行の数、同順位までの行の数、同順位のまとまりの番号、範囲の行の番号を求めたもの。" := spotOf rows ds key fr i
reading_phrase posUnitFraction (v : Value) : "{v}を 0 以上 1 以下の割合とみなした、分子と分母の組（割合でなければ値なし）"
  note "NUMERIC、BIGNUMERIC、FLOAT64 の値を、丸めずに分数で表す。範囲の外の数、NULL、NaN には値が無い。" := unitFraction v
reading_phrase posPercentileIndex (p : Nat × Nat) (n : Nat) : "並べた{n}個の値のうち、累積分布が割合{p}以上になる最初の値の番号（先頭が 0）"
  note "先頭から k 番目の値の累積分布は、k を個数で割ったもの。割合は分子と分母の組。" := percentileIndex p n
reading_phrase posIsHexLower (c : Char) : "文字{c}が、小文字で書いた 16 進の数字かどうか" := isHexLower c
reading_phrase posBucket (n b i : Nat) : "{n}行を{b}個の組に等分したときの、番号{i}（先頭が 0）の行の組の番号（先頭が 1）"
  note "組の行数の差は 1 以下で、行の多い組が先に来る。" := PosFn.bucket n b i
reading_phrase posInFrame (b : Bool) (s : Spot) : "{s}で範囲に入る行の、最初の引数の値の並び（NULL を飛ばすか：{b}）" := PosFn.inFrame b s
reading_phrase posInterpolated (t : SqlType) (b : Bool) (v : Value) (vs : List Value) :
    "値{vs}に対する PERCENTILE_CONT の結果（型{t}、NULL も数えるか：{b}、エンジンの選ぶ値：{v}）"
  note "補間の丸め方が文書で決まらないので、値は定めない。NULL でない値が 1 つも無ければ NULL。NULL を数えないなら、ほかの場合は NULL にならない。" := PosFn.interpolated t b v vs
reading_phrase posDiscrete (v : Value) (p : Nat × Nat) (vs : List Value) : "値{vs}に対する PERCENTILE_DISC の結果（割合：{p}、エンジンの選ぶ値：{v}）"
  note "昇順に並べて、累積分布が割合以上になる最初の値。大小の順で同じ値（0 と -0）のどれになるかだけを、エンジンが選ぶ。" := PosFn.discrete v p vs

/-! ## Functions of which only some facts are known (`Core.Builtin`) -/

reading_phrase factSomeValue (t : SqlType) : "型{t}の、NULL でない決まった 1 つの値"
  note "その型の値があることを示すための例。0、空の文字列、空の配列など。" := SqlType.someValue t
reading_phrase factAllows (e : Core.Entry) (vs : List Value) (r : Except Err Value) : "引数{vs}に対する結果{r}は、関数について分かっていること{e}に合う"
  note "NULL になってよい場合、結果の型、失敗してよい場合、いつも成り立つと分かっていることのどれにも反しないこと。" := Core.Entry.Allows e vs r
reading_phrase factPartly (F : Type) : "{F}が、値を定めきっていない関数の仲間であること"
  note "関数ごとに、分かっていることと、それに無理が無いことの証明を持つ。" := Partly F

/-! ## Arrays (`Core.Builtin.Arr`) -/

reading_phrase arrFactMaxGenerated : "GENERATE_ARRAY が作る配列の要素の数の上限" note "1,048,576 個。BigQuery の制限。" := ArrFact.maxGenerated
reading_phrase arrFactGenerated (mk : Int → Datum) (s e d : Int) : "{s}から{d}ずつ進んで{e}を越えない数を、{mk}で SQL の値にして並べた配列（作れなければエラー）"
  note "GENERATE_ARRAY の結果。進む幅が 0 か、要素が多すぎればエラー。終わりへ向かわない幅なら空の配列。NUMERIC と BIGNUMERIC では、内部の整数で数える。" := ArrFact.generated mk s e d
reading_phrase arrFactGeneratedFloat (s e d : Float.Model) : "FLOAT64 の{s}から{e}まで{d}ずつ進む GENERATE_ARRAY の、分かっている結果（分からなければ値なし）"
  note "NaN があるか幅が 0 ならエラー。無限大があれば分からない。どちらでもなく、始まりと終わりが等しければ 1 要素の配列、終わりへ向かわない幅なら空の配列。ほかは、和の丸め方が決まらないので分からない。" := ArrFact.generatedFloat s e d
reading_phrase arrFactMagnitude (v : Value) : "ベクトルの要素{v}の大きさ"
  note "要素が次元と大きさの組なら、組の 2 つめの値。ほかでは要素そのもの。NULL は NULL。" := ArrFact.magnitude v
reading_phrase arrFactHasNull (vs : List Value) : "ベクトルの要素{vs}に、大きさが NULL のものがあるかどうか" := ArrFact.hasNull vs
reading_phrase arrFactIsZeroVector (vs : List Value) : "ベクトルの要素{vs}の大きさが、どれも 0 かどうか" note "要素が無いときも真。" := ArrFact.isZeroVector vs
reading_phrase arrFactIsPair (v : Value) : "ベクトルの要素{v}が、次元と大きさの組（NULL でない STRUCT）かどうか" := ArrFact.isPair v
reading_phrase arrFactIsPairFn : "ベクトルの要素が、次元と大きさの組（NULL でない STRUCT）かどうかの判定" := ArrFact.isPair
reading_phrase arrFactBadVectors (xs ys : List Value) : "要素{xs}と要素{ys}の 2 つのベクトルの距離が、大きさの NULL か長さの食い違いのためにエラーになるかどうか"
  note "大きさが NULL の要素があるか、次元を書かない空でない 2 つのベクトルの長さが違うとき。コサイン距離で、大きさがどれも 0 のときのエラーは含まない。" := ArrFact.badVectors xs ys
reading_phrase arrFactGeneratedTypes : "GENERATE_ARRAY が受け付ける数の型の一覧" note "INT64、NUMERIC、BIGNUMERIC、FLOAT64。" := ArrFact.generatedTypes
reading_phrase arrFactIsVector (t : SqlType) : "型{t}が、ベクトルを表す型かどうか"
  note "FLOAT64 の配列か、次元（INT64 か STRING）と大きさ（FLOAT64）の組の配列。" := ArrFact.isVector t
reading_phrase arrFactForms (f : ArrFact) : "配列の{f}について、関数の一覧に載せる引数の型の並び" := ArrFact.forms f

/-! ## Conversions (`Core.Builtin.Cast`) -/

reading_phrase castFactWriteFloat (x : Float.Model) : "FLOAT64 の{x}を文字列に書いた結果（決めていない場合もある）"
  note "0 でなく、絶対値が 10 の 15 乗より小さい整数は、整数として書く。0 とほかの値の書き方は決めていない。" := writeFloat x
reading_phrase castFactFact (f : CastFact) (vs : List Value) (d : Datum) : "引数{vs}に対する{f}の結果を{d}としても、結果について分かっていることに反しないかどうか"
  note "分かっているのは、FLOAT64 の 0 を文字列にした結果が 0 か -0 と書かれることだけ。ほかの引数では、いつも反しない。" := CastFact.fact f vs d
reading_phrase castFactSample (f : CastFact) : "{f}の結果について分かっていることに反しない値の 1 つ" := CastFact.sample f
reading_phrase castFactReadText (f : CastFact) (cs : List Char) : "{f}で文字の並び{cs}を読んだ結果"
  note "値、失敗、決めていないことのどれか。文字列から始まらない変換では、いつも、決めていない。" := CastFact.readText f cs
reading_phrase castFactIsParse (f : CastFact) : "{f}が、CAST ではなく PARSE_NUMERIC か PARSE_BIGNUMERIC かどうか" := CastFact.isParse f

/-! ## Texts of JSON values (`Core.Builtin.Json`) -/

reading_phrase jsonTextPlain (c : Char) : "文字{c}が、JSON の文字列の中にそのまま書ける文字かどうか"
  note "引用符、逆スラッシュ、制御文字、改行とみなされる文字は含まない。" := jsonPlain c
reading_phrase jsonTextPlainFn : "JSON の文字列の中にそのまま書ける文字かどうかの判定" := jsonPlain
reading_phrase jsonTextQuoted (cs : List Char) : "文字の並び{cs}を二重引用符で囲んだもの" := quoted cs
reading_phrase jsonTextPlainJson (v : Value) : "値{v}を、TO_JSON と TO_JSON_STRING に共通の方法で書いたもの（決めていなければ値なし）"
  note "NULL、真偽、日付、時刻と、そのまま書ける文字だけの文字列について決めている。ほかでは値なし。" := plainJson v
reading_phrase jsonTextExact : "2 の 53 乗" note "絶対値がこれ以下の整数は、FLOAT64 で正確に表せる。TO_JSON_STRING は、これを超える整数を引用符で囲んで書く。" := jsonExact
reading_phrase jsonTextScalarString (v : Value) : "配列でない値{v}を TO_JSON_STRING の方法で書いたもの（決めていなければ値なし）"
  note "絶対値が 2 の 53 乗を超える整数と、整数でない NUMERIC と BIGNUMERIC は、引用符で囲んで書く。" := scalarJsonString v
reading_phrase jsonTextScalarStringFn : "配列でない値の、TO_JSON_STRING での書き方" := scalarJsonString
reading_phrase jsonTextScalar (v : Value) : "配列でない値{v}を TO_JSON の方法で書いたもの（決めていなければ値なし）"
  note "INT64 の整数は、大きくても数として書く。ほかの数の型の書き方は決めていない。" := scalarJson v
reading_phrase jsonTextScalarFn : "配列でない値の、TO_JSON での書き方" := scalarJson
reading_phrase jsonTextCommas (cs : List (List Char)) : "{cs}をコンマでつないだ文字の並び" := commas cs
reading_phrase jsonTextOf (one : Value → Option (List Char)) (v : Value) : "値{v}を JSON で書いたもの（配列でない値と、配列の要素の書き方：{one}、決めていなければ値なし）"
  note "配列は、要素をコンマでつないで角括弧で囲む。" := jsonOf one v
reading_phrase jsonTextKind (s : String) : "JSON を書いた文字列{s}が表す値の種類の名前（分からなければ値なし）"
  note "object、array、string、boolean、null、number のどれか。最初の空白でない文字だけで決める。" := jsonKind s
reading_phrase jsonTextRead (s : String) : "JSON を書いた文字列{s}が表す単独の値（そのまま読めなければ値なし）"
  note "読めるのは、null、真偽、小数点も指数も無い INT64 の整数、エスケープの無い文字列。null は SQL の NULL になる。" := jsonScalar s
reading_phrase jsonTextScalarText (v : Value) : "真偽値、整数、文字列の{v}を文字列にしたもの（ほかの値では値なし）" note "NULL は NULL のまま。" := scalarText v

/-! ## Paths of JSON -/

reading_phrase jsonPathAfterKey (q : Char) (cs : List Char) : "{cs}の、引用符{q}で終わる名前より後ろの部分（空の名前か、逆斜線があれば値なし）" := afterKey q cs
reading_phrase jsonPathSteps (old : Bool) (n : Nat) (cs : List Char) : "名前か番号を{n}個まで並べた{cs}の中の、番号の一覧（古い関数の書き方か：{old}、ほかの書き方なら値なし）"
  note "名前は、点に続ける。引用符で囲まない名前に使える文字は、半角の英数字、下線、ハイフン、コロン。番号は、角括弧で囲む 9 桁までの数。引用符で囲んだ名前は、点の後に、古い関数では角括弧の中に書く。" := pathSteps old n cs
reading_phrase jsonPathIndices (old : Bool) (s : String) : "正しい書き方だと分かっている JSONPath{s}の中の、番号の一覧（古い関数の書き方か：{old}、分かっていなければ値なし）" := pathIndices old s
reading_phrase jsonPathPlain (s : String) : "JSONPath の{s}が、正しい書き方だと分かっているかどうか"
  note "ドル記号に続けて、点と名前か、角括弧で囲んだ番号だけを並べたもの。名前は、二重引用符で囲んでもよい。ドル記号だけのものも含む。古い関数だけの書き方は含まない。偽でも、誤った書き方だとは限らない。" := plainPath s

/-! ## Types of the arguments of the functions on JSON -/

reading_phrase jsonFactValueTypes : "JSON の関数に値として渡せる型の一覧"
  note "GEOGRAPHY、RANGE、STRUCT のほかの、配列でない型と、その配列。STRUCT などは、モデルの値から JSON での書き方が決まらないので含まない。" := JsonFact.valueTypes
reading_phrase jsonFactWithPath : "JSON の一部を取り出す関数が受け付ける、引数の型の並びの一覧" note "STRING か JSON の 1 つ。その後に、場所を書いた STRING を付けられる。" := JsonFact.withPath
reading_phrase jsonFactChangeMany (ts : List SqlType) : "引数の型{ts}が、JSON、場所と値の組の並び、BOOL の順かどうか"
  note "JSON_SET などで、2 か所以上を一度に変えるときの引数を調べる。組が 1 つも無くても真。" := JsonFact.changeMany ts
reading_phrase jsonFactChangeManyFn : "引数の型が、JSON、場所と値の組の並び、BOOL の順かどうかの判定" := JsonFact.changeMany
reading_phrase jsonFactTwoTypes : "名前が 2 つの JSON_OBJECT に値として渡せる型の一覧" note "名前が 1 つ、または 3 つ以上のときより狭い。" := JsonFact.twoTypes
reading_phrase jsonFactObjectForms : "JSON_OBJECT について、関数の一覧に載せる引数の型の並び" := JsonFact.objectForms
reading_phrase jsonFactArrayForms : "JSON_ARRAY について、関数の一覧に載せる引数の型の並び"
  note "引数の無いものと、同じ型の値が 4 つまでのもの。ほかの組は、引数が 5 つ以上のときだけ受け付ける。" := JsonFact.arrayForms

/-! ## Arguments for which a function on JSON can fail -/

reading_phrase jsonFactRisky (v : Value) : "{v}の JSON への変換が失敗しうるかどうか" note "NUMERIC と BIGNUMERIC の値と、それを要素に持つ配列。JSON の値は、そのまま写されるので当たらない。" := JsonFact.risky v
reading_phrase jsonFactRiskyFn : "JSON への変換が失敗しうる値かどうかの判定" := JsonFact.risky
reading_phrase jsonFactObjectFails (vs : List Value) : "引数{vs}の JSON_OBJECT が失敗しうるかどうか"
  note "名前が NULL か、JSON への変換が失敗しうる値があるとき。名前を配列で渡せば、いつも真。" := JsonFact.objectFails vs
reading_phrase jsonFactObjectFailsFn : "JSON_OBJECT が失敗しうる引数かどうかの判定" := JsonFact.objectFails
reading_phrase jsonFactBadPath (old : Bool) (vs : List Value) : "引数{vs}の 2 番目に、正しい書き方だと分かっている JSONPath が無いかどうか（古い関数か：{old}）" note "引数が 1 つだけなら、場所は全体とみなすので偽。" := JsonFact.badPath old vs
reading_phrase jsonFactBadPathFn (old : Bool) : "2 番目の引数の JSONPath が正しいと分かっていないかどうかの判定（古い関数か：{old}）" := JsonFact.badPath old
reading_phrase jsonFactKeysMode (s : String) : "文字列{s}が、JSON_KEYS の指定（strict、lax、lax recursive）かどうか" := JsonFact.keysMode s
reading_phrase jsonFactDepthOk (v : Value) : "JSON_KEYS に渡す深さ{v}が、1 以上の整数か NULL かどうか" := JsonFact.depthOk v
reading_phrase jsonFactKeysFail (vs : List Value) : "引数{vs}の JSON_KEYS が失敗しうるかどうか" note "深さが 1 より小さいか、指定の書き方が決められたものでないとき。" := JsonFact.keysFail vs
reading_phrase jsonFactKeysFailFn : "JSON_KEYS が失敗しうる引数かどうかの判定" := JsonFact.keysFail
reading_phrase jsonFactRemovable (v : Value) : "JSON_REMOVE の場所{v}が、NULL か、正しいと分かっている、全体を指さない JSONPath かどうか" := JsonFact.removable v
reading_phrase jsonFactRemovableFn : "JSON_REMOVE で失敗しないと分かっている場所かどうかの判定" := JsonFact.removable
reading_phrase jsonFactParseMode (s : String) : "文字列{s}が、数の丸め方の指定（exact か round）かどうか" := JsonFact.parseMode s

/-! ## How deep a JSON is nested (`Core.Builtin.JsonDepth`) -/

reading_noun jdValueDepth : "JSON の値の、配列とオブジェクトの入れ子の深さの上限（500 段）" := Core.valueDepth
reading_noun jdTextDepth : "STRING に書いた JSON を読む関数が失敗せずに読める、入れ子の深さの上限（1000 段）" := Core.textDepth
reading_phrase jdOpens (c : Char) : "文字{c}が、JSON の配列かオブジェクトの始まりのかっこかどうか" := Core.opensJson c
reading_phrase jdOpensFn : "JSON の配列かオブジェクトの始まりのかっこかどうかの判定" := Core.opensJson
reading_phrase jdFrom (quotes : List Char) (within : Option Char) (depth most : Nat) (cs : List Char) :
    "文字{cs}を順に見たときの、かっこの入れ子の深さの最大（文字列を囲む文字：{quotes}、いま中にいる文字列を囲む文字：{within}、いまの深さ：{depth}、それまでの最大：{most}）"
  note "文字列の中のかっこは数えない。" := Core.depthFrom quotes within depth most cs
reading_phrase jdDepth (s : String) : "JSON の文字列{s}の、配列とオブジェクトの入れ子の深さ"
  note "文字列の外のかっこを数える。単引用符で囲んだものを文字列とみなす読み方と、みなさない読み方の、大きい方。" := Core.jsonDepth s
reading_phrase jdDeepText (v : Value) : "{v}が、JSON を読む関数の失敗しうるほど深い STRING（入れ子が 1000 段より深いもの）かどうか" := Core.deepText v
reading_phrase jdDeepTextFn : "JSON を読む関数の失敗しうるほど深い STRING（入れ子が 1000 段より深いもの）かどうかの判定" := Core.deepText
reading_phrase jdNesting (d : Datum) : "値{d}を JSON にしたときの、配列とオブジェクトの入れ子の深さ"
  note "配列、STRUCT、RANGE は、それぞれ 1 段。GEOGRAPHY は、書き方が文書に無いので、500 段とみなす。" := Core.nesting d
reading_phrase jdNestings (vs : List Value) : "値の並び{vs}を JSON にしたときの、最も深い入れ子の深さ" note "NULL は 0 段。" := Core.nestings vs
reading_phrase jdLevels (t : SqlType) : "型{t}の値を JSON にしたときの、入れ子の深さの上限" note "JSON を含む型では、500 を超える数。" := SqlType.levels t
reading_phrase jdFieldLevels (fs : List (String × SqlType)) : "欄{fs}の値を JSON にしたときの、入れ子の深さの上限" note "JSON を含む型があれば、500 を超える数。" := SqlType.fieldLevels fs
reading_phrase jdTypeLevels (ts : List SqlType) : "型{ts}の値を JSON にしたときの、入れ子の深さの上限" note "JSON を含む型があれば、500 を超える数。" := Core.typeLevels ts
reading_phrase jdTooDeep (extra : Nat) (vs : List Value) : "値{vs}を JSON の{extra}段の内側に置くと、入れ子の深さの上限（500 段）を超えるかどうか" := Core.tooDeep extra vs
reading_phrase jsonFactChangeDepth (grows : Bool) (vs : List Value) : "場所と値の組{vs}を JSON に書き込んで新しくできうる段の深さの上限（要素を加える関数か：{grows}）"
  note "場所の段の数は、その文字の数の半分を超えない。" := JsonFact.changeDepth grows vs
reading_phrase jsonFactChangeDeep (grows : Bool) (vs : List Value) : "引数{vs}で JSON の値を変えると、入れ子の深さの上限（500 段）を超えうるかどうか（要素を加える関数か：{grows}）" := JsonFact.changeDeep grows vs
reading_phrase jsonFactChangedNesting (grows : Bool) (vs : List Value) : "引数{vs}で変えた JSON の値の、入れ子の深さの上限（要素を加える関数か：{grows}）" := JsonFact.changedNesting grows vs
reading_phrase jsonFactChangedNestingFn (grows : Bool) : "変えた JSON の値の入れ子の深さの上限を、引数から求める関数（要素を加える関数か：{grows}）" := JsonFact.changedNesting grows
reading_phrase jsonFactValueDeep (vs : List Value) : "引数{vs}の TO_JSON の結果が、入れ子の深さの上限（500 段）を超えるかどうか" note "JSON の値は、そのまま写されるので当たらない。" := JsonFact.valueDeep vs
reading_phrase jsonFactShallow (known : List Value → Option (Except Err Value)) (n : List Value → Nat) (vs : List Value) (d : Datum) :
    "引数{vs}での結果{d}の入れ子が、{n}の求める深さを超えないかどうか（値を定める関数：{known}）" note "値を定めている引数では、その値も当たる。" := JsonFact.shallow known n vs d
reading_phrase jsonFactShallowFn (known : List Value → Option (Except Err Value)) (n : List Value → Nat) :
    "結果の入れ子が、{n}の求める深さを超えないかどうかの判定（値を定める関数：{known}）" := JsonFact.shallow known n
reading_phrase jsonFactFirstNesting (vs : List Value) : "引数{vs}の最初のものを JSON にしたときの、入れ子の深さ" := JsonFact.firstNesting vs
reading_phrase jsonFactFirstNestingFn : "最初の引数を JSON にしたときの入れ子の深さを求める関数" := JsonFact.firstNesting

/-! ## Known results of the functions on JSON -/

reading_phrase jsonFactKnownToJson (vs : List Value) : "引数{vs}の TO_JSON について分かっている結果（分からなければ値なし）"
  note "2 番目の引数が無いか、偽の場合と、NULL の場合だけ。NULL なら、結果も NULL。" := JsonFact.knownToJson vs
reading_phrase jsonFactKnownToJsonFn : "TO_JSON について分かっている結果を引数から求める関数" := JsonFact.knownToJson
reading_phrase jsonFactKnownToJsonString (vs : List Value) : "引数{vs}の TO_JSON_STRING について分かっている結果（分からなければ値なし）"
  note "引数が 1 つの場合と、2 番目の引数が NULL の場合だけ。2 番目が NULL なら NULL。" := JsonFact.knownToJsonString vs
reading_phrase jsonFactKnownToJsonStringFn : "TO_JSON_STRING について分かっている結果を引数から求める関数" := JsonFact.knownToJsonString
reading_phrase jsonFactKnownParse (vs : List Value) : "引数{vs}の PARSE_JSON について分かっている結果（分からなければ値なし）"
  note "そのまま読める単独の値を書いた文字列だけについて決めている。" := JsonFact.knownParse vs
reading_phrase jsonFactKnownParseFn : "PARSE_JSON について分かっている結果を引数から求める関数" := JsonFact.knownParse
reading_phrase jsonFactKnownValue (vs : List Value) : "引数{vs}の JSON_VALUE について分かっている結果（分からなければ値なし）"
  note "全体を取り出す場合だけ。単独の値は文字列になる。null と、JSON 型のオブジェクトと配列は、NULL になる。JSON_EXTRACT_SCALAR でも同じ。" := JsonFact.knownValue vs
reading_phrase jsonFactKnownValueFn : "JSON_VALUE について分かっている結果を引数から求める関数" := JsonFact.knownValue
reading_phrase jsonFactKnownQuery (vs : List Value) : "引数{vs}の JSON_QUERY について分かっている結果（分からなければ値なし）"
  note "場所に全体を指定した場合だけ。JSON 型の値はそのまま、文字列の null は NULL になる。JSON_EXTRACT でも同じ。" := JsonFact.knownQuery vs
reading_phrase jsonFactKnownQueryFn : "JSON_QUERY について分かっている結果を引数から求める関数" := JsonFact.knownQuery
reading_phrase jsonFactKnownArray (vs : List Value) : "引数{vs}の JSON_VALUE_ARRAY と JSON_QUERY_ARRAY について分かっている結果（分からなければ値なし）"
  note "全体を取り出し、それが配列でない JSON 型の値なら、NULL になる。" := JsonFact.knownArray vs
reading_phrase jsonFactKnownArrayFn : "JSON_VALUE_ARRAY と JSON_QUERY_ARRAY について分かっている結果を引数から求める関数" := JsonFact.knownArray
reading_phrase jsonFactKnownSubscript (vs : List Value) : "引数{vs}の、JSON の部分を名前か番号で指す演算について分かっている結果（分からなければ値なし）"
  note "負の番号、配列でない値への番号、オブジェクトでない値への名前では、NULL になる。" := JsonFact.knownSubscript vs
reading_phrase jsonFactKnownSubscriptFn : "JSON の部分を名前か番号で指す演算について分かっている結果を引数から求める関数" := JsonFact.knownSubscript
reading_phrase jsonFactStrictly (kind : String) (f : Datum → Value) (s : String) :
    "JSON を書いた文字列{s}を、種類{kind}に限って{f}で変換した結果（分からなければ値なし）"
  note "ほかの種類の値ではエラー。種類が合っても、そのまま読めない値では、結果は分からない。" := JsonFact.strictly kind f s
reading_phrase jsonFactKnownText (vs : List Value) : "引数{vs}の STRING 関数について分かっている結果（分からなければ値なし）"
  note "日付と時刻は決まった書き方の文字列になる。JSON では、文字列の値だけを受け付け、ほかの種類ではエラー。" := JsonFact.knownText vs
reading_phrase jsonFactKnownTextFn : "STRING 関数について分かっている結果を引数から求める関数" := JsonFact.knownText
reading_phrase jsonFactExactFloat (i : Int) : "整数{i}を FLOAT64 にした結果（絶対値が 2 の 53 乗を超えれば値なし）" := JsonFact.exactFloat i
reading_phrase jsonFactKnownFloat (vs : List Value) : "引数{vs}の FLOAT64 関数について分かっている結果（分からなければ値なし）"
  note "絶対値が 2 の 53 乗以下の整数について決めている。数でない値ではエラー。" := JsonFact.knownFloat vs
reading_phrase jsonFactKnownFloatFn : "FLOAT64 関数について分かっている結果を引数から求める関数" := JsonFact.knownFloat
reading_phrase jsonFactLoosely (f : Datum → Option (Except Err Value)) (vs : List Value) : "引数{vs}の JSON を{f}で緩く変換した結果（分からなければ値なし）"
  note "オブジェクト、配列、null では、エラーでなく NULL になる。" := JsonFact.loosely f vs
reading_phrase jsonFactLooselyFn (f : Datum → Option (Except Err Value)) : "引数の JSON を{f}で緩く変換した結果を求める関数" := JsonFact.loosely f
reading_phrase jsonFactKnownChange (vs : List Value) : "引数{vs}の JSON_SET、JSON_ARRAY_APPEND、JSON_ARRAY_INSERT について分かっている結果（分からなければ値なし）"
  note "変える場所が 1 つの場合だけ。もとの JSON、場所、最後の指定のどれかが NULL なら、もとの JSON のまま。場所が誤りうるか、値の JSON への変換が失敗しうるなら、分からない。" := JsonFact.knownChange vs
reading_phrase jsonFactKnownChangeFn : "JSON_SET、JSON_ARRAY_APPEND、JSON_ARRAY_INSERT について分かっている結果を引数から求める関数" := JsonFact.knownChange
reading_phrase jsonFactKnownRemove (vs : List Value) : "引数{vs}の JSON_REMOVE について分かっている結果（分からなければ値なし）"
  note "どの場所も誤りでないと分かっていて、もとの JSON が NULL なら NULL、場所がどれも NULL なら、もとの JSON のまま。NULL でない JSON の全体を取り除こうとすればエラー。" := JsonFact.knownRemove vs
reading_phrase jsonFactKnownRemoveFn : "JSON_REMOVE について分かっている結果を引数から求める関数" := JsonFact.knownRemove
reading_phrase jsonFactKnownStrip (vs : List Value) : "引数{vs}の JSON_STRIP_NULLS について分かっている結果（分からなければ値なし）"
  note "もとの JSON が NULL なら NULL、場所か指定のどれかが NULL なら、もとの JSON のまま。場所が誤りうるなら、分からない。" := JsonFact.knownStrip vs
reading_phrase jsonFactKnownStripFn : "JSON_STRIP_NULLS について分かっている結果を引数から求める関数" := JsonFact.knownStrip
reading_phrase jsonFactKnownKeys (vs : List Value) : "引数{vs}の JSON_KEYS について分かっている結果（分からなければ値なし）"
  note "深さと指定が正しく、もとの JSON か指定が NULL なら NULL。NULL の引数が無く、深さが 0 以下ならエラー。名前の一覧そのものは決めていない。" := JsonFact.knownKeys vs
reading_phrase jsonFactKnownKeysFn : "JSON_KEYS について分かっている結果を引数から求める関数" := JsonFact.knownKeys
reading_phrase jsonFactNoNull (d : Datum) : "{d}が、NULL の要素を持たない配列かどうか" := JsonFact.noNull d
reading_phrase jsonFactCtor (f : JsonFact) : "JSON の関数{f}の、Lean での表記" note "構成子の名前と、旧形式の関数かどうかを表す引数。変換結果を Lean の文字にするときに使う。" := JsonFact.ctor f

end Flowtract.Words
