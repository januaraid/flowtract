import Flowtract.Words.Functions.Text

/-!
# Words for the functions on texts whose value is not defined for every argument

The definitions of `Core.Builtin.Text`, `Core.Builtin.Text.Entry` and `Core.Builtin.Text.Format`. An entry whose name ends in `Fn` is for
the same definition where it is handed on without its last argument.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## How an entry for a function on STRING and BYTES is written (`Core.Builtin.Text.Entry`) -/

reading_phrase tfIsBytes (vs : List Value) : "引数{vs}の最初の値は BYTES の値である" note "引数が無いときと、最初の値が NULL のときは成り立たない。" := isBytes vs = true
reading_phrase tfIsBytesValue (vs : List Value) : "引数{vs}の最初の値が BYTES の値かどうか" := isBytes vs
reading_phrase tfOfForms (text : String) (forms : List (List SqlType)) (result : Bool → SqlType) :
    "SQL での名前{text}、受け付ける引数の型の並び{forms}、結果の型の決め方{result}だけを述べた、関数について分かっていること"
  note "結果の型は、最初の引数が BYTES かどうかから決まる。どの引数での値もまだ述べない。NULL を渡せば NULL、NULL でない引数では NULL を返さず、失敗しうるものとしておく。" := Core.Entry.ofForms text forms result
reading_phrase tfValued (e : Core.Entry) (value : List Value → Option (Except Err Value)) : "{e}に、引数ごとの結果の定め方{value}を加えたもの"
  note "型や、失敗しうるかなど、ほかに述べたことに合わない結果は、定めていないものとする。" := e.valued value

/-! ## Values that are defined, in general (`Core.Builtin.Text`) -/

reading_noun tfNormalForm : "正規化の形" note "NORMALIZE と NORMALIZE_AND_CASEFOLD で選ぶ、NFC、NFKC、NFD、NFKD のどれか。" := NormalForm
reading_phrase tfModes : "正規化の形の一覧" note "NFC、NFKC、NFD、NFKD の 4 つ。" := TextFact.modes
reading_phrase tfBase (f : TextFact) : "{f}について、値のほかに分かっていること"
  note "SQL での名前、引数と結果の型、NULL の扱い、失敗しうる引数、結果についていつも成り立つこと。" := TextFact.base f
reading_phrase tfValue (f : TextFact) (vs : List Value) : "{f}について、引数{vs}で定めた結果（定めていなければ値なし）"
  note "結果は値かエラー。値なしは、結果が無いことでも NULL でもなく、何になるかを Flowtract が述べないことを表す。" := TextFact.value f vs
reading_phrase tfValueFn (f : TextFact) : "{f}の、引数ごとの結果の定め方" := TextFact.value f
reading_phrase tfFactEntry (f : TextFact) : "{f}について分かっていることの全体" note "型や失敗しうる引数などに、値を定めている引数での結果を加えたもの。" := TextFact.entry f
reading_phrase tfOk (v : Value) : "失敗せず{v}を返すと定めた結果" := TextFact.ok v
reading_phrase tfRefused : "引数を受け付けないエラーになると定めた結果" := TextFact.refused
reading_phrase tfInt (i : Int) : "整数{i}を返すと定めた結果（INT64 の範囲の外なら値なし）" := TextFact.int? i
reading_phrase tfSame (bytes : Bool) : "STRING か BYTES の型（BYTES かどうか：{bytes}）" note "真なら BYTES、偽なら STRING。" := TextFact.same bytes
reading_phrase tfSameFn : "BYTES かどうかから、BYTES か STRING を選ぶ関数" := TextFact.same
reading_phrase tfIsAscii (s : List Char) : "{s}の文字はどれも ASCII の文字である" := TextFact.isAscii s = true
reading_phrase tfIsAsciiValue (s : List Char) : "{s}の文字がどれも ASCII の文字かどうか" := TextFact.isAscii s

/-! ## Letters -/

reading_phrase tfUpperByte (b : UInt8) : "ASCII の英小文字なら大文字に変えたバイト{b}" := TextFact.upperByte b
reading_phrase tfUpperByteFn : "ASCII の英小文字のバイトを大文字に変える関数" note "ほかのバイトは変えない。" := TextFact.upperByte
reading_phrase tfLowerByte (b : UInt8) : "ASCII の英大文字なら小文字に変えたバイト{b}" := TextFact.lowerByte b
reading_phrase tfLowerByteFn : "ASCII の英大文字のバイトを小文字に変える関数" note "ほかのバイトは変えない。" := TextFact.lowerByte
reading_phrase tfCaseValue (c : Char → Char) (b : UInt8 → UInt8) (vs : List Value) :
    "文字の変え方{c}とバイトの変え方{b}で、引数{vs}の値を 1 つずつ変えた結果（定めていなければ値なし）"
  note "STRING では ASCII の文字だけのものについて、BYTES ではすべてについて定める。UPPER、LOWER、NORMALIZE_AND_CASEFOLD に使う。" := TextFact.caseValue c b vs
reading_phrase tfCaseValueFn (c : Char → Char) (b : UInt8 → UInt8) : "引数の値を、文字の変え方{c}とバイトの変え方{b}で 1 つずつ変える関数"
  note "STRING では ASCII の文字だけのものについて、BYTES ではすべてについて結果を定める。" := TextFact.caseValue c b
reading_phrase tfInitcapDelimiters : "INITCAP が初めから区切りとする記号の一覧" note "空白も区切りになるが、この一覧には入れていない。" := TextFact.initcapDelimiters
reading_phrase tfCapitalize (d : Char → Bool) (first : Bool) (s : List Char) :
    "区切りの判定{d}で語に分け、語の最初の文字を大文字、ほかを小文字にした{s}（先頭を語の最初とみなすか：{first}）" := TextFact.capitalize d first s
reading_phrase tfInitcapValue (vs : List Value) : "引数{vs}について定めた INITCAP の結果（定めていなければ値なし）"
  note "ASCII の文字だけの文字列について定める。区切りを省いたときは、空白かどうかが文書から決まらない制御文字を含むものを除く。区切りを渡したときは、区切りも ASCII の文字だけで英字を含まないものに限る。" := TextFact.initcapValue vs
reading_phrase tfInitcapValueFn : "INITCAP の結果を引数から定める関数" := TextFact.initcapValue
reading_phrase tfNormalizeValue (vs : List Value) : "引数{vs}について定めた NORMALIZE の結果（定めていなければ値なし）"
  note "ASCII の文字だけの文字列について定める。どの正規化の形でも、もとの文字列のまま。" := TextFact.normalizeValue vs
reading_phrase tfNormalizeValueFn : "NORMALIZE の結果を引数から定める関数" := TextFact.normalizeValue
reading_phrase tfSoundexDigit (c : Char) : "文字{c}の SOUNDEX の数字（ASCII の英字でなければ値なし）"
  note "A、E、I、O、U、Y、H、W は 0。大文字と小文字は区別しない。" := TextFact.soundexDigit c
reading_phrase tfSoundexDigitFn : "英字から SOUNDEX の数字を求める関数" := TextFact.soundexDigit
reading_phrase tfSoundexDigits (last : Char) (s : List Char) : "数字の並び{s}から、0 と、直前に残した数字（初めは{last}）に等しい数字を除いた並び" := TextFact.soundexDigits last s
reading_phrase tfSoundexValue (vs : List Value) : "引数{vs}について定めた SOUNDEX の結果（定めていなければ値なし）"
  note "最初の英字を書かれたまま置き、続く英字の数字を 3 つまで並べ、足りなければ 0 で埋めたもの。数字の 0 と、直前の数字と同じものは飛ばす。英字が無ければ空の文字列。" := TextFact.soundexValue vs
reading_phrase tfSoundexValueFn : "SOUNDEX の結果を引数から定める関数" := TextFact.soundexValue

/-! ## Characters and their numbers -/

reading_phrase tfAsciiValue (vs : List Value) : "引数{vs}について定めた ASCII 関数の結果（定めていなければ値なし）"
  note "最初の文字かバイトの番号。空の値では 0。最初の文字が ASCII でない STRING については定めない。" := TextFact.asciiValue vs
reading_phrase tfAsciiValueFn : "ASCII 関数の結果を引数から定める関数" := TextFact.asciiValue
reading_phrase tfChar (i : Int) : "コードポイント{i}の文字（その番号の文字が無ければ値なし）" := TextFact.char? i
reading_phrase tfChrValue (vs : List Value) : "引数{vs}について定めた CHR の結果（定めていなければ値なし）"
  note "その番号の文字。コードポイントでない数ではエラー。0 では、文書と公開されたソースが食い違うので定めない。" := TextFact.chrValue vs
reading_phrase tfChrValueFn : "CHR の結果を引数から定める関数" := TextFact.chrValue
reading_phrase tfChrFails (vs : List Value) : "引数{vs}で CHR が失敗しうるかどうか" note "コードポイントの数なら失敗しない。NULL を渡せば NULL になることは、別に述べる。" := TextFact.chrFails vs
reading_phrase tfChrFailsFn : "CHR が失敗しうる引数かどうかを答える関数" := TextFact.chrFails
reading_phrase tfCodePointsValue (vs : List Value) : "引数{vs}について定めた CODE_POINTS_TO_STRING の結果（定めていなければ値なし）"
  note "番号の表す文字を並べたもの。NULL の要素があれば NULL。無くて、コードポイントでない数があればエラー。どれもコードポイントで 0 を含む配列については定めない。" := TextFact.codePointsToStringValue vs
reading_phrase tfCodePointsValueFn : "CODE_POINTS_TO_STRING の結果を引数から定める関数" := TextFact.codePointsToStringValue

/-! ## Bytes and texts -/

reading_phrase tfUtf8Text (bs : List UInt8) : "バイトの並び{bs}を UTF-8 として読んだ文字列（正しい UTF-8 でなければ値なし）" := TextFact.utf8Text bs
reading_phrase tfSafeConvertValue (vs : List Value) : "引数{vs}について定めた SAFE_CONVERT_BYTES_TO_STRING の結果（定めていなければ値なし）"
  note "UTF-8 として正しいバイト列についてだけ定める。正しくないものは、エラーになるのではなく、ここで値を定めていない。" := TextFact.safeConvertValue vs
reading_phrase tfSafeConvertValueFn : "SAFE_CONVERT_BYTES_TO_STRING の結果を引数から定める関数" := TextFact.safeConvertValue
reading_phrase tfSafeConvertFact (vs : List Value) (d : Datum) : "引数{vs}が UTF-8 として正しくないとき、結果{d}が文字 U+FFFD を含むかどうか"
  note "引数が UTF-8 として正しいときは、いつも真。" := TextFact.safeConvertFact vs d
reading_phrase tfSafeConvertFactFn : "UTF-8 として正しくない引数の結果が文字 U+FFFD を含むかどうかを答える関数" := TextFact.safeConvertFact
reading_phrase tfDecodeValue (decode : List Char → Option (List UInt8)) (vs : List Value) :
    "引数{vs}の文字列を、読み方{decode}でバイト列に戻した結果（読めなければ値なし）"
  note "FROM_BASE64 と FROM_BASE32 に使う。値なしは、結果を定めていないこと。" := TextFact.decodeValue decode vs
reading_phrase tfDecodeValueFn (decode : List Char → Option (List UInt8)) : "引数の文字列を、読み方{decode}でバイト列に戻す関数" := TextFact.decodeValue decode

/-! ## INSTR -/

reading_phrase tfNthPosition {α : Type} [DecidableEq α] (p s : List α) (position occurrence : Int) :
    "{p}が{s}の中に現れる位置のうち、位置{position}から探して{occurrence}番目のもの（無ければ 0）"
  note "探し始める位置が正なら後ろへ、負なら末尾から数えた位置から前へ探す。重なるものも数える。先頭の位置を 1 とする。" := TextFact.nthPosition p s position occurrence
reading_phrase tfInstrOn {α : Type} [DecidableEq α] (s p : List α) (position occurrence : Int) :
    "{s}の中で{p}を位置{position}から探し、{occurrence}番目の位置を返すと定めた結果（定めていなければ値なし）"
  note "位置が 0 か、何番目かが 0 以下ならエラー。空のものを探すときは定めない。" := TextFact.instrOn s p position occurrence
reading_phrase tfPlaces (vs : List Value) : "引数{vs}から読んだ、探し始める位置と何番目かの組（読めなければ値なし）" note "渡すのは、値と探すものの後ろの引数。省いたものは 1。" := TextFact.places vs
reading_phrase tfInstrValue (vs : List Value) : "引数{vs}について定めた INSTR の結果（定めていなければ値なし）"
  note "探し始める位置と何番目かは、省けば 1。見つからなければ 0。位置が 0 か、何番目かが 0 以下ならエラー。空のものを探すときは定めない。" := TextFact.instrValue vs
reading_phrase tfInstrValueFn : "INSTR の結果を引数から定める関数" := TextFact.instrValue
reading_phrase tfFirstLength (vs : List Value) : "引数{vs}の最初の値の長さ" note "STRING では文字数、BYTES ではバイト数。どちらでもなければ 0。" := TextFact.firstLength vs
reading_phrase tfIsPosition (vs : List Value) (d : Datum) : "結果{d}が、0 か、引数{vs}の最初の値の中の位置かどうか"
  note "先頭の位置を 1 とし、末尾のすぐ後ろも位置に含む。" := TextFact.isPosition vs d
reading_phrase tfIsPositionFn : "結果が、0 か、最初の引数の中の位置かどうかを答える関数" := TextFact.isPosition
reading_phrase tfInstrFails (vs : List Value) : "引数{vs}で INSTR が失敗しうるかどうか" note "探し始める位置が 0 でなく、何番目かが正なら失敗しない。" := TextFact.instrFails vs
reading_phrase tfInstrFailsFn : "INSTR が失敗しうる引数かどうかを答える関数" := TextFact.instrFails

/-! ## LIKE -/

reading_noun tfLikeLimit : "LIKE のパターンのうち、大きすぎて失敗することはないとみなす長さの上限（1000）" := TextFact.likeLimit
reading_phrase tfShortPattern (v : Value) : "LIKE のパターン{v}の長さが 1000 以下かどうか" note "STRING では文字の数、BYTES ではバイトの数。NULL も当たる。" := TextFact.shortPattern v
reading_phrase tfShortPatternFn : "LIKE のパターンの長さが 1000 以下かどうかの判定" := TextFact.shortPattern
reading_phrase tfLikeResult (vs : List Value) : "引数{vs}の、値と 1 つのパターンとの LIKE の計算の結果" note "パターンの長さは問わない。" := TextFact.likeResult vs
reading_phrase tfLikeResultFn : "値と 1 つのパターンとの LIKE の計算" := TextFact.likeResult
reading_phrase tfLikeArrayResult (decisive negated : Bool) (vs : List Value) :
    "引数{vs}の値を配列の各パターンと比べてまとめた結果（1 つで全体を決める真偽：{decisive}、否定：{negated}）"
  note "1 つで全体を決めるのは、ANY では TRUE、ALL では FALSE。否定が真なら NOT LIKE で比べる。配列が空か NULL なら、値が NULL でも、ANY では FALSE、ALL では TRUE。パターンの長さは問わない。" := TextFact.likeArrayResult decisive negated vs
reading_phrase tfLikeArrayResultFn (decisive negated : Bool) :
    "値を配列の各パターンと比べてまとめる計算（1 つで全体を決める真偽：{decisive}、否定：{negated}）"
  note "1 つで全体を決めるのは、ANY では TRUE、ALL では FALSE。否定が真なら NOT LIKE で比べる。" := TextFact.likeArrayResult decisive negated
reading_phrase tfLikePatterns (vs : List Value) : "引数{vs}のうちの LIKE のパターンの並び" note "最初の引数が NULL なら、空の並び。" := TextFact.likePatterns vs
reading_phrase tfLikeValue (r : List Value → Except Err Value) (vs : List Value) : "引数{vs}での LIKE の仲間の結果（長さを問わない計算：{r}、定めていなければ値なし）"
  note "正しくないパターンがあればエラー。1000 より長いパターンがあれば定めない。" := TextFact.likeValue r vs
reading_phrase tfLikeValueFn (r : List Value → Except Err Value) : "LIKE の仲間の結果を引数から定める関数（長さを問わない計算：{r}）" := TextFact.likeValue r
reading_phrase tfLikeFails (r : List Value → Except Err Value) (vs : List Value) : "引数{vs}で LIKE の仲間が失敗しうるかどうか（長さを問わない計算：{r}）"
  note "正しくないパターンか、1000 より長いパターンがあるとき。" := TextFact.likeFails r vs
reading_phrase tfLikeFailsFn (r : List Value → Except Err Value) : "LIKE の仲間が失敗しうる引数かどうかの判定（長さを問わない計算：{r}）" := TextFact.likeFails r
reading_phrase tfLikeFact (r : List Value → Except Err Value) (vs : List Value) (d : Datum) : "引数{vs}での LIKE の仲間の結果{d}が、計算{r}の結果と矛盾しないかどうか"
  note "計算の結果が TRUE か FALSE なら、それと同じこと。" := TextFact.likeFact r vs d
reading_phrase tfLikeFactFn (r : List Value → Except Err Value) : "LIKE の仲間の結果が計算{r}の結果と矛盾しないかどうかの判定" := TextFact.likeFact r
reading_phrase tfLikeSample (r : List Value → Except Err Value) (vs : List Value) : "引数{vs}での LIKE の仲間のありうる結果の例（長さを問わない計算：{r}）" := TextFact.likeSample r vs
reading_phrase tfLikeSampleFn (r : List Value → Except Err Value) : "LIKE の仲間のありうる結果の例を引数から求める関数（長さを問わない計算：{r}）" := TextFact.likeSample r
reading_phrase tfLikeEntry (text : String) (forms : List (List SqlType)) (strict : Bool) (r : List Value → Except Err Value) :
    "SQL での名前{text}の、LIKE の仲間の関数について、値のほかに分かっていること（一覧に載せる引数の型：{forms}、NULL があれば結果も NULL：{strict}、長さを問わない計算：{r}）" := TextFact.likeEntry text forms strict r
reading_noun tfLikeOneForms : "パターンが 1 つの LIKE について、一覧に載せる引数の型の並び" := TextFact.likeOneForms
reading_noun tfLikeManyForms : "パターンをいくつか並べる LIKE について、一覧に載せる引数の型の並び（引数が 4 つまで）" := TextFact.likeManyForms
reading_noun tfLikeArrayForms : "パターンを配列で渡す LIKE について、一覧に載せる引数の型の並び" := TextFact.likeArrayForms
reading_phrase tfLikeMany (text : String) (decisive negated : Bool) :
    "SQL での名前{text}の、値をいくつかのパターンと比べる関数について、値のほかに分かっていること（1 つで全体を決める真偽：{decisive}、否定：{negated}）" := TextFact.likeMany text decisive negated

/-! ## FORMAT -/

reading_phrase tfFormatValue (vs : List Value) : "引数{vs}について定めた FORMAT の結果（定めていなければ値なし）"
  note "書式が NULL なら NULL。ほかは、書式が読め、引数が指定子に合い、どの指定子の書く文字列も定めていて、結果が 1048576 バイトを超えないと分かるときだけ定める。" := TextFact.formatValue vs
reading_phrase tfFormatValueFn : "FORMAT の結果を引数から定める関数" := TextFact.formatValue
reading_phrase tfFormatFails (vs : List Value) : "引数{vs}で FORMAT が失敗しうるかどうか"
  note "書式が NULL のときと、書式が読めて引数の数と種類が指定子に合い、結果が 1048576 バイトを超えないと分かるときは失敗しない。" := TextFact.formatFails vs
reading_phrase tfFormatFailsFn : "FORMAT が失敗しうる引数かどうかを答える関数" := TextFact.formatFails
reading_phrase tfFormatTypes : "FORMAT で書式の後ろに渡せる型の一覧" note "Flowtract が受け付けるもの。BigQuery が受け付けるものは、これより多い。" := TextFact.formatTypes
reading_phrase tfFormatForms : "関数の一覧に載せる、FORMAT の引数の型の並びの一覧" note "書式の後ろの引数が 3 つまでのもの。受け付ける引数の数に上限は無い。" := TextFact.formatForms
reading_phrase tfFormatSig (ts : List SqlType) : "引数の型が{ts}のときの FORMAT の結果の型（受け付けなければ値なし）" := TextFact.formatSig ts
reading_phrase tfFormatSigFn : "FORMAT の結果の型を引数の型から決める関数" := TextFact.formatSig

/-! ## Regular expressions -/

reading_phrase tfChars (v : Value) : "正規表現と比べるための{v}の文字の並び（STRING でも BYTES でもなければ値なし）"
  note "BYTES では、各バイトを、その番号の文字とみなす。" := TextFact.chars? v
reading_phrase tfFromChars (bytes : Bool) (s : List Char) : "文字の並び{s}を戻した SQL の値（BYTES かどうか：{bytes}）" note "真なら BYTES の値、偽なら STRING の値。" := TextFact.fromChars bytes s
reading_phrase tfRegexpCall (vs : List Value) : "引数{vs}から読んだ、文字の並びと正規表現と番号の付く括弧の数の組（読めなければ値なし）"
  note "読めないパターンが、BigQuery で正しいかどうかについては何も言わない。" := TextFact.regexpCall vs
reading_phrase tfRegexpContainsValue (vs : List Value) : "引数{vs}について定めた REGEXP_CONTAINS の結果（定めていなければ値なし）"
  note "パターンが読めて、何に合うかを Flowtract が定めている式のときだけ定める。" := TextFact.regexpContainsValue vs
reading_phrase tfRegexpContainsValueFn : "REGEXP_CONTAINS の結果を引数から定める関数" := TextFact.regexpContainsValue
reading_phrase tfRegexpFails (vs : List Value) : "引数{vs}で REGEXP_CONTAINS が失敗しうるかどうか" note "パターンが読めれば失敗しない。NULL を渡せば NULL になることは、別に述べる。" := TextFact.regexpFails vs
reading_phrase tfRegexpFailsFn : "REGEXP_CONTAINS が失敗しうる引数かどうかを答える関数" := TextFact.regexpFails
reading_phrase tfNthMatch (r : Regexp) (s : List Char) (position occurrence : Int) :
    "{r}を{s}の位置{position}から探したときの、{occurrence}番目の一致についての答え（定めていなければ値なし）"
  note "答えそのものが値なしなら、一致が無い。空の一致がある式で 2 番目より後を求めるとき、先頭を指す部分を持つ式を途中から探すときなどは定めない。" := TextFact.nthMatch r s position occurrence
reading_phrase tfSpanOf (groups : Nat) (m : Regexp.Match) : "番号の付く括弧が{groups}個の式の{m}のうち、関数が取り出す範囲（使われなかった括弧なら値なし）"
  note "括弧があれば 1 番目の括弧の合ったところ、無ければ一致の全体。始まりと終わりを、前にある文字の数で表す。" := TextFact.spanOf groups m
reading_phrase tfSpanOfFn (groups : Nat) : "番号の付く括弧が{groups}個の式の一致から、取り出す範囲を求める関数" := TextFact.spanOf groups
reading_phrase tfRegexpExtractValue (vs : List Value) : "引数{vs}について定めた REGEXP_EXTRACT の結果（定めていなければ値なし）"
  note "一致か、番号の付く括弧が 1 つあればその合ったところ。一致が無いときと、括弧が使われなかったときは NULL。探し始める位置か何番目かが 0 以下ならエラー。番号の付く括弧が 2 つ以上のときと、空の文字列に位置 1 を書いて渡したときは定めない。" := TextFact.regexpExtractValue vs
reading_phrase tfRegexpExtractValueFn : "REGEXP_EXTRACT の結果を引数から定める関数" := TextFact.regexpExtractValue
reading_phrase tfRegexpExtractFails (vs : List Value) : "引数{vs}で REGEXP_EXTRACT が失敗しうるかどうか"
  note "パターンが読めて、番号の付く括弧が 1 つまでで、探し始める位置と何番目かが正なら失敗しない。NULL を渡せば NULL になることは、別に述べる。" := TextFact.regexpExtractFails vs
reading_phrase tfRegexpExtractFailsFn : "REGEXP_EXTRACT が失敗しうる引数かどうかを答える関数" := TextFact.regexpExtractFails
reading_phrase tfIsPartOfFirst (vs : List Value) (d : Datum) : "結果{d}が、引数{vs}の最初の値の中に続いたまま現れるかどうか"
  note "結果と最初の値が、どちらも STRING か、どちらも BYTES のときに比べる。ほかでは真。" := TextFact.isPartOfFirst vs d
reading_phrase tfIsPartOfFirstFn : "結果が、最初の引数の中に続いたまま現れるかどうかを答える関数" := TextFact.isPartOfFirst
reading_phrase tfRegexpExtractAllValue (vs : List Value) : "引数{vs}について定めた REGEXP_EXTRACT_ALL の結果（定めていなければ値なし）"
  note "左から重ならないように見つけた一致か、番号の付く括弧が 1 つあればその合ったところを並べた配列。空の一致があるとき、括弧が使われない一致があるとき、番号の付く括弧が 2 つ以上のときは定めない。" := TextFact.regexpExtractAllValue vs
reading_phrase tfRegexpExtractAllValueFn : "REGEXP_EXTRACT_ALL の結果を引数から定める関数" := TextFact.regexpExtractAllValue
reading_phrase tfRegexpExtractAllFails (vs : List Value) : "引数{vs}で REGEXP_EXTRACT_ALL が失敗しうるかどうか"
  note "パターンが読めて、番号の付く括弧が 1 つまでなら失敗しない。NULL を渡せば NULL になることは、別に述べる。" := TextFact.regexpExtractAllFails vs
reading_phrase tfRegexpExtractAllFailsFn : "REGEXP_EXTRACT_ALL が失敗しうる引数かどうかを答える関数" := TextFact.regexpExtractAllFails
reading_phrase tfArePartsOfFirst (vs : List Value) (d : Datum) : "結果の配列{d}のどの要素も、引数{vs}の最初の値の中に続いたまま現れるかどうか"
  note "NULL の要素は問わない。" := TextFact.arePartsOfFirst vs d
reading_phrase tfArePartsOfFirstFn : "結果の配列のどの要素も、最初の引数の中に続いたまま現れるかどうかを答える関数" := TextFact.arePartsOfFirst
reading_phrase tfInstrPlaces (vs : List Value) : "引数{vs}から読んだ、REGEXP_INSTR の探し始める位置と何番目かと終わりを求めるかの組（読めなければ値なし）"
  note "省いたものは、順に 1、1、0。3 つ目が 1 なら、一致の終わりのすぐ後ろの位置を求める。" := TextFact.instrPlaces vs
reading_phrase tfRegexpInstrValue (vs : List Value) : "引数{vs}について定めた REGEXP_INSTR の結果（定めていなければ値なし）"
  note "一致か、番号の付く括弧が 1 つあればその合ったところの、始まりか、終わりのすぐ後ろの位置。一致が無ければ 0。探し始める位置か何番目かが 0 以下のときと、終わりを求めるかが 0 でも 1 でもないときはエラー。空の一致、使われなかった括弧、番号の付く括弧が 2 つ以上のパターンについては定めない。" := TextFact.regexpInstrValue vs
reading_phrase tfRegexpInstrValueFn : "REGEXP_INSTR の結果を引数から定める関数" := TextFact.regexpInstrValue
reading_phrase tfRegexpInstrFails (vs : List Value) : "引数{vs}で REGEXP_INSTR が失敗しうるかどうか"
  note "パターンが読めて、番号の付く括弧が 1 つまでで、探し始める位置と何番目かが正、終わりを求めるかが 0 か 1 なら失敗しない。NULL を渡せば NULL になることは、別に述べる。" := TextFact.regexpInstrFails vs
reading_phrase tfRegexpInstrFailsFn : "REGEXP_INSTR が失敗しうる引数かどうかを答える関数" := TextFact.regexpInstrFails
reading_phrase tfReplacement (escaped : Bool) (s : List Char) :
    "置き換えの文字列{s}を、そのままの文字と括弧の番号に分けた並び（直前がバックスラッシュか：{escaped}、読めなければ値なし）"
  note "バックスラッシュの後の 1 桁の数字が括弧の番号で、0 は一致の全体。バックスラッシュを 2 つ続けると、バックスラッシュそのもの。後にほかの文字が来るか、何も無ければ読めない。" := TextFact.replacement? escaped s
reading_phrase tfReplacementFn (escaped : Bool) : "置き換えの文字列を、そのままの文字と括弧の番号に分ける関数（直前がバックスラッシュか：{escaped}）" := TextFact.replacement? escaped
reading_phrase tfRewrite (s : List Char) (m : Regexp.Match) (ps : List (Char ⊕ Nat)) :
    "{s}の中の{m}の代わりに入れる、部品{ps}から作った文字の並び（使われなかった括弧を指せば値なし）" := TextFact.rewrite s m ps
reading_phrase tfReplaceMatches (s : List Char) (ps : List (Char ⊕ Nat)) (pos : Nat) (ms : List Regexp.Match) :
    "{s}の先頭の{pos}文字を除いた残りで、一致{ms}をどれも部品{ps}で置き換えた文字の並び（置き換えられなければ値なし）" := TextFact.replaceMatches s ps pos ms
reading_phrase tfRegexpReplaceValue (vs : List Value) : "引数{vs}について定めた REGEXP_REPLACE の結果（定めていなければ値なし）"
  note "左から重ならないように見つけた一致を、すべて置き換えたもの。空の一致があるとき、使われなかった括弧を指すとき、失敗しうるとき（パターンに無い括弧を指すときなど）は定めない。" := TextFact.regexpReplaceValue vs
reading_phrase tfRegexpReplaceValueFn : "REGEXP_REPLACE の結果を引数から定める関数" := TextFact.regexpReplaceValue
reading_phrase tfRegexpReplaceFails (vs : List Value) : "引数{vs}で REGEXP_REPLACE が失敗しうるかどうか"
  note "パターンも置き換えの文字列も読めて、指す括弧がパターンにあれば失敗しない。NULL を渡せば NULL になることは、別に述べる。" := TextFact.regexpReplaceFails vs
reading_phrase tfRegexpReplaceFailsFn : "REGEXP_REPLACE が失敗しうる引数かどうかを答える関数" := TextFact.regexpReplaceFails

/-! ## Format strings (`Core.Builtin.Text.Format`) -/

reading_noun tfPiece : "書式の部品" note "そのままの文字か、幅か精度として引数を 1 つ受け取る *、指定子（フラグ、最小の幅、精度、種類）のどれか。* は、それを書いた指定子の前に置く。" := Format.Piece
reading_phrase tfPieceChar (c : Char) : "書式の中の、そのままの文字{c}" := Format.Piece.char c
reading_phrase tfPieceStar : "書式の中の、幅か精度として引数を受け取る *" := Format.Piece.star
reading_phrase tfPieceSpec (flags : List Char) (width precision : Option Nat) (kind : Char) :
    "種類{kind}の指定子（フラグ：{flags}、最小の幅：{width}、精度：{precision}）" := Format.Piece.spec flags width precision kind
reading_phrase tfIsDigit (c : Char) : "文字{c}は 0 から 9 の数字である" := Format.isDigit c = true
reading_phrase tfIsDigitValue (c : Char) : "文字{c}が 0 から 9 の数字かどうか" := Format.isDigit c
reading_phrase tfIsDigitFn : "0 から 9 の数字かどうかを答える関数" := Format.isDigit
reading_phrase tfNumber (s : List Char) : "数字の並び{s}を、指定子の幅か精度として読んだ答え（4 桁以上なら値なし）"
  note "並びが空なら、答えは、数が書かれていないこと。" := Format.number? s
reading_phrase tfSpec (s : List Char) : "書式の % の後ろの{s}から読んだ、指定子の部品の並びと残りの文字の組（読めなければ値なし）" := Format.spec? s
reading_phrase tfPieces (n : Nat) (s : List Char) : "書式の文字列{s}を部品に分けた並び（手順の数の限り：{n}、読めなければ値なし）"
  note "読めない書式が、BigQuery で正しいかどうかについては何も言わない。" := Format.pieces? n s
reading_phrase tfFits (kind : Char) (v : Value) : "{v}が、種類{kind}の指定子に合うかどうか"
  note "t と T にはどの値も、p と P には JSON の値が合う。NULL が合うのは、この 2 つだけとする。ほかの指定子の NULL と、o、x、X の負の整数は、合うものに数えない。" := Format.fits kind v
reading_phrase tfAccepts (ps : List Format.Piece) (vs : List Value) : "引数{vs}は、書式の部品{ps}の指定子に、数も種類も合う" := Format.accepts ps vs = true
reading_phrase tfAcceptsValue (ps : List Format.Piece) (vs : List Value) : "引数{vs}が、書式の部品{ps}の指定子に、数も種類も合うかどうか" := Format.accepts ps vs
reading_phrase tfPadded (flags : List Char) (width : Option Nat) (s : List Char) :
    "{s}を、最小の幅{width}に足りなければ空白で埋めた文字の並び（フラグ：{flags}、定めていなければ値なし）"
  note "空白は左に、フラグに - があれば右に入れる。幅の指定があって、ASCII でない文字を含むときは定めない。" := Format.padded flags width s
reading_phrase tfGrouped (s : List Char) : "一の位から順に並べた数字{s}に、3 桁ごとのコンマを入れた並び" note "結果も、一の位から順に並ぶ。" := Format.grouped s
reading_phrase tfInteger (flags : List Char) (width : Option Nat) (i : Int) :
    "%d が書く整数{i}の文字の並び（フラグ：{flags}、最小の幅：{width}、定めていなければ値なし）"
  note "0 で埋めることと 3 桁ごとのコンマを、両方求めるときは定めない。フラグに - があれば、0 では埋めない。" := Format.integer flags width i
reading_phrase tfAtLeast (k n : Nat) : "{k}桁に足りなければ前を 0 で埋めた、数{n}の数字の並び" := Format.atLeast k n
reading_phrase tfDateText (d : Int) : "1970-01-01 の{d}日後の日付を、年-月-日の形で書いた文字の並び" note "負の数なら、それより前の日付。年は 4 桁、月と日は 2 桁にそろえる。" := Format.dateText d
reading_phrase tfPieceText (p : Format.Piece) (v : Value) : "{p}が、引数{v}について書く文字の並び（定めていなければ値なし）"
  note "定めているのは、精度の無い指定子の、%d と %i の整数、%s の文字列、%t の整数、文字列、日付と、%t と %T の NULL。%d と %i のほかは、フラグが無いか - だけのときに限る。番号 0 の文字を含む文字列については定めない。" := Format.Piece.text? p v
reading_phrase tfText (ps : List Format.Piece) (vs : List Value) : "書式の部品{ps}が、引数{vs}について書く文字の並びの全体（定めていなければ値なし）"
  note "どの部品の書く文字列も定めていて、書式に番号 0 の文字が無いときだけ定める。" := Format.text? ps vs

end Flowtract.Words
