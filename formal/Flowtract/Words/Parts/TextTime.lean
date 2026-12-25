import Flowtract.Words.Functions.Text
import Flowtract.Words.Functions.Time

/-! # Flowtract.Words.Parts.TextTime — words for the calculations of `Core.Lib.Text` and `Core.Lib.Time`

The functions themselves (the constructors of `TextFn` and `TimeFn`) have their words in `Words.Functions.Text` and
`Words.Functions.Time`. Here are the words for what they compute. A calculation has two entries where it is also handed
over as a function: one for its result, one for the function alone.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words


/-! ## How a function on STRING and BYTES is written (`Core.Lib.Text.Rule`) -/

reading_noun txRule : "STRING や BYTES の関数の定め方"
  note "1 つの関数の、SQL での名前、引数と結果の型、引数の値から決まる値かエラー、起こりうるエラーの種類をまとめたもの。" := TextRule
reading_phrase txRuleMk (text : String) (sig : List SqlType → Option SqlType) (forms : List (List SqlType)) (app : List Value → Except Err Value) (refuses measured : Bool) : "SQL での名前：{text}、結果の型の決め方：{sig}、引数の型の一覧：{forms}、値の決め方：{app}、受け付けない値の有無：{refuses}、大きさのエラーの有無：{measured}からなる関数の定め方" := TextRule.mk text sig forms app refuses measured
reading_phrase txRuleText (r : TextRule) : "{r}の SQL での関数名" := r.text
reading_phrase txRuleSig (r : TextRule) (ts : List SqlType) : "{r}での、引数の型が{ts}のときの結果の型（受け付けなければ値なし）" := r.sig ts
reading_phrase txRuleForms (r : TextRule) : "{r}の引数型一覧" := r.forms
reading_phrase txRuleApp (r : TextRule) (vs : List Value) : "{r}に従って引数{vs}から決まる値かエラー" := r.app vs
reading_phrase txRuleRefuses (r : TextRule) : "{r}に、受け付けない値によるエラーがありうるかどうか"
  note "受け付けない値は、負の長さなど。" := r.refuses
reading_phrase txRuleMeasured (r : TextRule) : "{r}に、長さか要素の数が INT64 に収まらないエラーがありうるかどうか" := r.measured
reading_phrase txRuleGives (refuses : Bool) (r : Except Err Value) (u : SqlType) : "{r}は、型{u}の値か、定め方の許すエラーである（受け付けない値の有無：{refuses}）"
  note "許すエラーは、長さか要素の数が INT64 に収まらないことと、受け付けない値のある関数での、その値によるエラー。NULL は、どの型の値でもある。" := TextRule.Gives refuses r u
reading_phrase txRuleOk (r : TextRule) : "{r}の、型とエラーについての記載は、計算と合っている"
  note "4 つまでの引数で受け付ける型が一覧にすべてあり、型の合う引数では結果の型の値か許すエラーになり、大きさのエラーは、起こりうると書いた関数で、長さか要素の数についてだけ起こること。" := r.Ok
reading_phrase txRuleStrict (text : String) (forms : List (List SqlType × SqlType)) (run : List Datum → Except Err Value) (refuses measured : Bool) : "引数に NULL があれば NULL になる関数{text}の定め方（引数と結果の型：{forms}、NULL でない引数での計算：{run}、受け付けない値の有無：{refuses}、大きさのエラーの有無：{measured}）" := TextRule.strict text forms run refuses measured
reading_phrase txStrV (s : List Char) : "文字の並び{s}からなる STRING の値" := strV s
reading_phrase txBytesV (s : List UInt8) : "バイトの並び{s}からなる BYTES の値" := bytesV s
reading_phrase txStrVFn : "文字の並びを STRING の値にする関数" := strV
reading_phrase txBytesVFn : "バイトの並びを BYTES の値にする関数" := bytesV
reading_phrase txArr (xs : List Value) : "{xs}を要素とする配列の値（要素の数が INT64 に収まらなければエラー）" := arr? xs

/-! ## The calculations of the functions on STRING and BYTES (`Core.Lib.Text`) -/

reading_phrase txStartsWithOn (ds : List Datum) : "NULL でない引数{ds}での STARTS_WITH の結果" := TextFn.startsWithOn ds
reading_phrase txStartsWithOnFn : "NULL でない引数での STARTS_WITH の計算" := TextFn.startsWithOn
reading_phrase txEndsWithOn (ds : List Datum) : "NULL でない引数{ds}での ENDS_WITH の結果" := TextFn.endsWithOn ds
reading_phrase txEndsWithOnFn : "NULL でない引数での ENDS_WITH の計算" := TextFn.endsWithOn
reading_phrase txByteLengthOn (ds : List Datum) : "NULL でない引数{ds}での BYTE_LENGTH の結果"
  note "STRING では、UTF-8 で表したときのバイトの数。" := TextFn.byteLengthOn ds
reading_phrase txByteLengthOnFn : "NULL でない引数での BYTE_LENGTH の計算" := TextFn.byteLengthOn
reading_phrase txCharLengthOn (ds : List Datum) : "NULL でない引数{ds}での CHAR_LENGTH の結果" := TextFn.charLengthOn ds
reading_phrase txCharLengthOnFn : "NULL でない引数での CHAR_LENGTH の計算" := TextFn.charLengthOn
reading_phrase txSubstrOn (ds : List Datum) : "NULL でない引数{ds}での SUBSTR の結果"
  note "位置は先頭が 1 で、負なら末尾から数える。0 と、値の長さを超える負の位置は、先頭を指す。長さが負ならエラー。" := TextFn.substrOn ds
reading_phrase txSubstrOnFn : "NULL でない引数での SUBSTR の計算" := TextFn.substrOn
reading_phrase txLeftOn (ds : List Datum) : "NULL でない引数{ds}での LEFT の結果"
  note "長さが負ならエラー。" := TextFn.leftOn ds
reading_phrase txLeftOnFn : "NULL でない引数での LEFT の計算" := TextFn.leftOn
reading_phrase txRightOn (ds : List Datum) : "NULL でない引数{ds}での RIGHT の結果"
  note "長さが負ならエラー。" := TextFn.rightOn ds
reading_phrase txRightOnFn : "NULL でない引数での RIGHT の計算" := TextFn.rightOn
reading_phrase txLpadOn (ds : List Datum) : "NULL でない引数{ds}での LPAD の結果"
  note "値が指定の長さより長ければ、先頭からその長さだけを残す。詰めるものを省くと空白を詰める。長さが負のとき、詰めるものが空のとき、結果が 1048576 バイトを超えるときはエラー。" := TextFn.lpadOn ds
reading_phrase txLpadOnFn : "NULL でない引数での LPAD の計算" := TextFn.lpadOn
reading_phrase txRpadOn (ds : List Datum) : "NULL でない引数{ds}での RPAD の結果"
  note "値が指定の長さより長ければ、先頭からその長さだけを残す。詰めるものを省くと空白を詰める。長さが負のとき、詰めるものが空のとき、結果が 1048576 バイトを超えるときはエラー。" := TextFn.rpadOn ds
reading_phrase txRpadOnFn : "NULL でない引数での RPAD の計算" := TextFn.rpadOn
reading_phrase txTrimOn (ds : List Datum) : "NULL でない引数{ds}での TRIM の結果"
  note "取り除くものを省くと、Unicode の空白の文字を取り除く。取り除くものは、文字の並びとしてではなく、1 文字ずつ見る。" := TextFn.trimOn ds
reading_phrase txTrimOnFn : "NULL でない引数での TRIM の計算" := TextFn.trimOn
reading_phrase txLtrimOn (ds : List Datum) : "NULL でない引数{ds}での LTRIM の結果"
  note "取り除くものの見方は TRIM と同じ。" := TextFn.ltrimOn ds
reading_phrase txLtrimOnFn : "NULL でない引数での LTRIM の計算" := TextFn.ltrimOn
reading_phrase txRtrimOn (ds : List Datum) : "NULL でない引数{ds}での RTRIM の結果"
  note "取り除くものの見方は TRIM と同じ。" := TextFn.rtrimOn ds
reading_phrase txRtrimOnFn : "NULL でない引数での RTRIM の計算" := TextFn.rtrimOn
reading_phrase txReplaceOn (ds : List Datum) : "NULL でない引数{ds}での REPLACE の結果"
  note "置き換える前のものが空なら、値のまま。" := TextFn.replaceOn ds
reading_phrase txReplaceOnFn : "NULL でない引数での REPLACE の計算" := TextFn.replaceOn
reading_phrase txSplitOn (ds : List Datum) : "NULL でない引数{ds}での SPLIT の結果"
  note "区切りを省くとコンマで分ける。区切りが空なら、1 文字（BYTES では 1 バイト）ずつに分ける。空の値は、空の値 1 つの配列になる。" := TextFn.splitOn ds
reading_phrase txSplitOnFn : "NULL でない引数での SPLIT の計算" := TextFn.splitOn
reading_phrase txStrposOn (ds : List Datum) : "NULL でない引数{ds}での STRPOS の結果"
  note "先頭を 1 と数え、無ければ 0。空のものを探すと 1。" := TextFn.strposOn ds
reading_phrase txStrposOnFn : "NULL でない引数での STRPOS の計算" := TextFn.strposOn
reading_phrase txReverseOn (ds : List Datum) : "NULL でない引数{ds}での REVERSE の結果" := TextFn.reverseOn ds
reading_phrase txReverseOnFn : "NULL でない引数での REVERSE の計算" := TextFn.reverseOn
reading_phrase txRepeatOn (ds : List Datum) : "NULL でない引数{ds}での REPEAT の結果"
  note "回数が負のときと、結果が 1048576 バイトを超えるときはエラー。" := TextFn.repeatOn ds
reading_phrase txRepeatOnFn : "NULL でない引数での REPEAT の計算" := TextFn.repeatOn
reading_phrase txTranslateOn (ds : List Datum) : "NULL でない引数{ds}での TRANSLATE の結果"
  note "元の文字に同じ文字が 2 度あるときと、結果が 1048576 バイトを超えるときはエラー。置き換え先に相手の無い文字は消える。" := TextFn.translateOn ds
reading_phrase txTranslateOnFn : "NULL でない引数での TRANSLATE の計算" := TextFn.translateOn
reading_phrase txEditDistanceOn (ds : List Datum) : "NULL でない引数{ds}での EDIT_DISTANCE の結果"
  note "上限を渡したときは、上限を超えない値になる。上限が負ならエラー。" := TextFn.editDistanceOn ds
reading_phrase txEditDistanceOnFn : "NULL でない引数での EDIT_DISTANCE の計算" := TextFn.editDistanceOn
reading_phrase txToHexOn (ds : List Datum) : "NULL でない引数{ds}での TO_HEX の結果"
  note "小文字の 16 進数で、1 バイトにつき 2 桁。" := TextFn.toHexOn ds
reading_phrase txToHexOnFn : "NULL でない引数での TO_HEX の計算" := TextFn.toHexOn
reading_phrase txFromHexOn (ds : List Datum) : "NULL でない引数{ds}での FROM_HEX の結果"
  note "桁の数が奇数なら、先頭に 0 を補う。16 進数の桁でない文字があればエラー。" := TextFn.fromHexOn ds
reading_phrase txFromHexOnFn : "NULL でない引数での FROM_HEX の計算" := TextFn.fromHexOn
reading_phrase txToBase64On (ds : List Datum) : "NULL でない引数{ds}での TO_BASE64 の結果" := TextFn.toBase64On ds
reading_phrase txToBase64OnFn : "NULL でない引数での TO_BASE64 の計算" := TextFn.toBase64On
reading_phrase txToBase32On (ds : List Datum) : "NULL でない引数{ds}での TO_BASE32 の結果" := TextFn.toBase32On ds
reading_phrase txToBase32OnFn : "NULL でない引数での TO_BASE32 の計算" := TextFn.toBase32On
reading_phrase txUnicodeOn (ds : List Datum) : "NULL でない引数{ds}での UNICODE の結果"
  note "空の文字列では 0。" := TextFn.unicodeOn ds
reading_phrase txUnicodeOnFn : "NULL でない引数での UNICODE の計算" := TextFn.unicodeOn
reading_phrase txToCodePointsOn (ds : List Datum) : "NULL でない引数{ds}での TO_CODE_POINTS の結果" := TextFn.toCodePointsOn ds
reading_phrase txToCodePointsOnFn : "NULL でない引数での TO_CODE_POINTS の計算" := TextFn.toCodePointsOn
reading_phrase txCodePointsToBytesOn (ds : List Datum) : "NULL でない引数{ds}での CODE_POINTS_TO_BYTES の結果"
  note "配列に NULL の要素があれば NULL。0 から 255 までに無い数があればエラー。" := TextFn.codePointsToBytesOn ds
reading_phrase txCodePointsToBytesOnFn : "NULL でない引数での CODE_POINTS_TO_BYTES の計算" := TextFn.codePointsToBytesOn
reading_phrase txLikeOn (ds : List Datum) : "NULL でない引数{ds}での LIKE の結果"
  note "`%` は 0 個以上の任意の文字、`_` は任意の 1 文字。逆斜線の次の文字は、その文字そのもの。逆斜線で終わるパターンはエラー。" := TextFn.likeOn ds
reading_phrase txLikeOnFn : "NULL でない引数での LIKE の計算" := TextFn.likeOn
reading_phrase txByte (v : Value) : "{v}の表すバイト（0 から 255 までの整数でなければ値なし）" := TextFn.byte? v
reading_phrase txByteFn : "0 から 255 までの整数の値をバイトにする関数" := TextFn.byte?
reading_phrase txMatchesOne (s p : Datum) : "値{s}の全体を LIKE のパターン{p}と照合した結果"
  note "大文字と小文字は区別する。改行も 1 文字に数える。逆斜線で終わるパターンはエラー。" := TextFn.matchesOne s p
reading_phrase txMatchesAll (negated : Bool) (s : Datum) (ps : List Value) : "値{s}を LIKE のパターン{ps}のそれぞれと照合した結果の並び（NOT の有無：{negated}）"
  note "NULL のパターンでの結果は NULL。結果が 1 つで決まる場合も、すべてのパターンを見るので、正しくないパターンが 1 つでもあればエラー。" := TextFn.matchesAll negated s ps
reading_phrase txQuantified (decisive : Bool) (rs : List (Option Bool)) : "照合の結果の並び{rs}を 1 つにまとめた値（1 つで全体を決める結果：{decisive}）"
  note "全体を決める結果が 1 つでもあればそれ。無ければ、NULL が 1 つでもあれば NULL。どちらも無ければ、全体を決める結果の逆。ANY では真が、ALL では偽が全体を決める。" := TextFn.quantified decisive rs
reading_phrase txLikeManyOn (decisive negated : Bool) (vs : List Value) : "先頭の値と残りのパターンからなる引数{vs}での、LIKE の照合をまとめた結果（1 つで全体を決める結果：{decisive}、NOT の有無：{negated}）"
  note "先頭の値が NULL なら NULL。" := TextFn.likeManyOn decisive negated vs
reading_phrase txLikeManyOnFn (decisive negated : Bool) : "値といくつかのパターンでの LIKE の照合をまとめる計算（1 つで全体を決める結果：{decisive}、NOT の有無：{negated}）" := TextFn.likeManyOn decisive negated
reading_phrase txLikeManySig (ts : List SqlType) : "値とパターンの型が{ts}のときの、LIKE ANY や LIKE ALL の結果の型（受け付けなければ値なし）"
  note "値と 1 つ以上のパターンが、どれも STRING か、どれも BYTES なら、BOOL。" := TextFn.likeManySig ts
reading_phrase txLikeManySigFn : "LIKE ANY や LIKE ALL の、引数の型からの結果の型の決め方" := TextFn.likeManySig
reading_phrase txLikeMany (text : String) (decisive negated : Bool) : "値をいくつかのパターンと照合する関数{text}の定め方（1 つで全体を決める結果：{decisive}、NOT の有無：{negated}）" := TextFn.likeMany text decisive negated
reading_phrase txTextRule (f : TextFn) : "{f}の名前、型、値の定め方" := TextFn.rule f

/-! ## Operations on the characters or bytes of a value (`Core.Lib.Text.Seq`) -/

reading_phrase txStarts {α : Type} [DecidableEq α] (p s : List α) : "並び{s}の中で並び{p}が始まる位置の一覧（先頭の位置は 0）"
  note "重なって現れるものも含み、小さい順に並ぶ。" := Txt.starts p s
reading_phrase txFirstPosition {α : Type} [DecidableEq α] (p s : List α) : "並び{s}の中で並び{p}が最初に始まる位置（先頭の位置は 1、現れなければ 0）" := Txt.firstPosition p s
reading_phrase txIsPart {α : Type} [DecidableEq α] (p s : List α) : "並び{p}が、並び{s}の中に途切れずに現れるかどうか" := Txt.isPart p s
reading_phrase txSkipped (n : Nat) (p : Int) : "長さ{n}の並びを位置{p}から読むために飛ばす要素の数"
  note "位置は先頭が 1 で、負なら末尾から数える。0 と、長さを超える負の位置では、1 つも飛ばさない。" := Txt.skipped n p
reading_phrase txSubstr {α : Type} (s : List α) (p : Int) : "並び{s}の、位置{p}から末尾までの部分"
  note "位置は先頭が 1 で、負なら末尾から数える。0 と、長さを超える負の位置は、先頭を指す。" := Txt.substr s p
reading_phrase txFill {α : Type} (p : List α) (n : Nat) : "並び{p}を繰り返して作る長さ{n}の並び"
  note "最後の繰り返しは途中で切れうる。繰り返す並びが空なら、結果も空。" := Txt.fill p n
reading_phrase txPadLeft {α : Type} (s : List α) (n : Nat) (p : List α) : "並び{s}の左に{p}を繰り返し詰めて長さを{n}にしたもの"
  note "元の並びの方が長ければ、先頭からその長さだけを残す。" := Txt.padLeft s n p
reading_phrase txPadRight {α : Type} (s : List α) (n : Nat) (p : List α) : "並び{s}の右に{p}を繰り返し詰めて長さを{n}にしたもの"
  note "元の並びの方が長ければ、先頭からその長さだけを残す。" := Txt.padRight s n p
reading_phrase txTrimLeft {α : Type} (p : α → Bool) (s : List α) : "並び{s}の先頭から、条件{p}に合う要素が続くあいだ取り除いたもの" := Txt.trimLeft p s
reading_phrase txTrimRight {α : Type} (p : α → Bool) (s : List α) : "並び{s}の末尾から、条件{p}に合う要素が続くあいだ取り除いたもの" := Txt.trimRight p s
reading_phrase txReplace {α : Type} [DecidableEq α] (s old new : List α) : "並び{s}に現れる{old}を、左から重ならないように、残らず{new}に置き換えたもの"
  note "置き換える前の並びが空なら、元のまま。" := Txt.replace s old new
reading_phrase txReplaceIn {α : Type} [DecidableEq α] (old new : List α) (n : Nat) (s : List α) : "{old}から{new}への置き換えを、並び{s}の先頭から多くても{n}歩だけ進めた結果"
  note "1 歩で、置き換えを 1 回するか、要素を 1 つ先へ進む。置き換える前の並びが空でなく、歩数が元の並びの長さ以上なら、最後まで進む。" := Txt.replaceIn old new n s
reading_phrase txSplit {α : Type} [DecidableEq α] (s d : List α) : "並び{s}を区切り{d}で分けた並びの一覧"
  note "区切りは、左から重ならないように探す。区切りが空なら要素 1 つずつに分ける。空の並びを分けると、空の並び 1 つになる。" := Txt.split s d
reading_phrase txSplitIn {α : Type} [DecidableEq α] (d : List α) (n : Nat) (piece s : List α) : "区切り{d}での分割を、並び{s}の先頭から多くても{n}歩だけ進めた結果（直前の区切りから後の要素を逆順に並べたもの：{piece}）"
  note "1 歩で、区切りを 1 つ越えるか、要素を 1 つ先へ進む。" := Txt.splitIn d n piece s
reading_phrase txTranslateOne {α : Type} [DecidableEq α] (source target : List α) (c : α) : "要素{c}を、{source}での位置と同じ位置にある{target}の要素に替えたもの（要素の並びとして）"
  note "元の側に無い要素はそのまま残る。置き換え先に相手が無ければ、空の並びになる。" := Txt.translateOne source target c
reading_phrase txTranslate {α : Type} [DecidableEq α] (s source target : List α) : "並び{s}の各要素を、{source}での位置と同じ位置にある{target}の要素に替えたもの（元の側に重複があれば値なし）"
  note "元の側に無い要素はそのまま残り、置き換え先に相手の無い要素は消える。" := Txt.translate s source target
reading_phrase txDistanceRow {α : Type} [DecidableEq α] (x : α) (left diag : Nat) (ys : List α) (ups : List Nat) : "編集距離の表の、要素{x}の行の続き（左隣の数：{left}、左上の数：{diag}、残りの要素：{ys}、上の行の残りの数：{ups}）" := Txt.distanceRow x left diag ys ups
reading_phrase txDistanceRows {α : Type} [DecidableEq α] (b a : List α) (n : Nat) (row : List Nat) : "並び{b}との編集距離の表を、数{n}と行{row}から{a}の要素の分だけ進めた、要素の数と最後の行"
  note "数は、ここまでに読んだ要素の数。行は、相手の並びの空でない先頭部分のそれぞれとの編集距離。" := Txt.distanceRows b a n row
reading_phrase txDistance {α : Type} [DecidableEq α] (a b : List α) : "並び{a}と並び{b}の編集距離"
  note "要素を 1 つ加える、消す、別のものに替える操作で、一方を他方にするための最小の回数。" := Txt.distance a b
reading_noun txLikePartType (α : Type) : "LIKE のパターンの部品（要素の型：{α}）"
  note "任意の並び（`%`）、任意の 1 つ（`_`）、決まった要素のどれか。" := Txt.LikePart α
reading_phrase txLikePartAny {α : Type} : "0 個以上の任意の要素に合う部品（%）" := @Txt.LikePart.any α
reading_phrase txLikePartOne {α : Type} : "任意の 1 つの要素に合う部品（_）" := @Txt.LikePart.one α
reading_phrase txLikePartIs {α : Type} (c : α) : "{c}そのものに合う部品" := Txt.LikePart.is c
reading_phrase txLikePart {α : Type} [DecidableEq α] (percent underscore c : α) : "逆斜線の後にない要素{c}が表すパターンの部品（任意の並びの記号：{percent}、任意の 1 つの記号：{underscore}）" := Txt.likePart percent underscore c
reading_phrase txLikeParts {α : Type} [DecidableEq α] (percent underscore backslash : α) (escaped : Bool) (s : List α) : "LIKE のパターン{s}を部品に分けたもの（任意の並びの記号：{percent}、任意の 1 つの記号：{underscore}、次の要素をそのまま読む記号：{backslash}、直前がその記号であること：{escaped}）"
  note "次の要素をそのまま読む記号で終わるパターンは正しくなく、値なしになる。" := Txt.likeParts percent underscore backslash escaped s
reading_phrase txLikeMatches {α : Type} [DecidableEq α] (ps : List (Txt.LikePart α)) (s : List α) : "並び{s}の全体が、部品の並び{ps}に合うかどうか" := Txt.likeMatches ps s
reading_phrase txIsWhiteSpace (c : Char) : "{c}が Unicode の空白の文字かどうか"
  note "空白のほか、タブ、改行、全角の空白などを含む。" := Txt.isWhiteSpace c
reading_phrase txIsWhiteSpaceFn : "Unicode の空白の文字かどうかの判定" := Txt.isWhiteSpace
reading_phrase txUtf8 (s : List Char) : "文字の並び{s}を UTF-8 で表したバイトの並び" := Txt.utf8 s
reading_phrase txHexDigits : "16 進数の桁に使う文字の並び（0 から 9、a から f）" := Txt.hexDigits
reading_phrase txToHex (bs : List UInt8) : "バイトの並び{bs}を小文字の 16 進数で書いた文字の並び"
  note "1 バイトにつき 2 桁。" := Txt.toHex bs
reading_phrase txHexValue (c : Char) : "16 進数の桁としての{c}の値（桁に使う文字でなければ値なし）"
  note "大文字と小文字を区別しない。" := Txt.hexValue c
reading_phrase txHexValueFn : "16 進数の桁の文字からその値を求める関数" := Txt.hexValue
reading_phrase txHexPairs (ds : List Nat) : "16 進数の桁の値{ds}を 2 桁ずつ組にしたバイトの並び"
  note "余った 1 桁は捨てる。" := Txt.hexPairs ds
reading_phrase txFromHex (s : List Char) : "16 進数の文字の並び{s}の表すバイトの並び（桁に使えない文字があれば値なし）"
  note "桁の数が奇数なら、先頭に 0 を補う。" := Txt.fromHex s
reading_phrase txBase64Digits : "Base64 に使う 64 個の文字の並び" := Txt.base64Digits
reading_phrase txBase32Digits : "Base32 に使う 32 個の文字の並び" := Txt.base32Digits
reading_phrase txDigitsValue (base : Nat) (ds : List Nat) : "各桁の値が上から{ds}である{base}進数の表す数" := Txt.digitsValue base ds
reading_phrase txDigitsOf (base n x : Nat) : "数{x}を{base}進数で書いたときの、下{n}桁の値の並び（上の桁から）" := Txt.digitsOf base n x
reading_phrase txGroups {β : Type} (n k : Nat) (xs : List β) : "{xs}を先頭から{n}個ずつに分けた組の一覧（多くても{k}組）"
  note "最後の組は短くなりうる。" := Txt.groups n k xs
reading_phrase txEncodeGroups (digits : List Char) (bits inSize outSize : Nat) (bs : List UInt8) : "バイトの並び{bs}を、{inSize}バイトごとに、{bits}ビットを表す文字{outSize}個で書いたもの（使う文字：{digits}）"
  note "最後の組が短いときは、要る個数の文字だけを書き、残りを = で埋める。" := Txt.encodeGroups digits bits inSize outSize bs
reading_phrase txDecodeGroups (digits : List Char) (bits inSize outSize : Nat) (s : List Char) : "文字の並び{s}を、{bits}ビットを表す文字{outSize}個ごとに、{inSize}バイトとして読んだもの（使う文字：{digits}、ほかの文字があれば値なし）"
  note "= は読み飛ばす。バイトに満たない余りのビットは捨てる。" := Txt.decodeGroups digits bits inSize outSize s
reading_phrase txDecodeGroupsFn (digits : List Char) (bits inSize outSize : Nat) : "{bits}ビットを表す文字{outSize}個ごとに{inSize}バイトとして読む関数（使う文字：{digits}）" := Txt.decodeGroups digits bits inSize outSize
reading_phrase txToBase64 (bs : List UInt8) : "バイトの並び{bs}を Base64 で書いた文字の並び"
  note "RFC 4648 の 4 節のもの。足りない分は = で埋める。" := Txt.toBase64 bs
reading_phrase txToBase64Fn : "バイトの並びを Base64 で書く関数" := Txt.toBase64
reading_phrase txToBase32 (bs : List UInt8) : "バイトの並び{bs}を Base32 で書いた文字の並び"
  note "RFC 4648 の 6 節のもの。足りない分は = で埋める。" := Txt.toBase32 bs
reading_phrase txToBase32Fn : "バイトの並びを Base32 で書く関数" := Txt.toBase32
reading_phrase txFromBase (encode : List UInt8 → List Char) (decode : List Char → Option (List UInt8)) (s : List Char) : "文字の並び{s}を{decode}で読んだバイトの並び（{encode}で書いて元の文字の並びに戻らなければ値なし）" := Txt.fromBase encode decode s
reading_phrase txFromBase64 (s : List Char) : "Base64 で書くとちょうど{s}になるバイトの並び（無ければ値なし）"
  note "末尾の = が欠けたものや、空白の入ったものは、値なしになる。" := Txt.fromBase64 s
reading_phrase txFromBase32 (s : List Char) : "Base32 で書くとちょうど{s}になるバイトの並び（無ければ値なし）"
  note "末尾の = が欠けたものや、空白の入ったものは、値なしになる。" := Txt.fromBase32 s

/-! ## The calculations of the functions on dates and times (`Core.Lib.Time`) -/

reading_phrase tmShifts (p : TimePart) : "{p}が、日付や日時の足し引きに使える単位かどうか"
  note "マイクロ秒から時までの単位と、日、週（WEEK、日曜日に始まるもの）、月、四半期、年。どの単位を使えるかは、値の型にもよる。" := p.shifts
reading_phrase tmIsDate (p : TimePart) : "{p}が一日以上の単位かどうか"
  note "DAYOFWEEK と DAYOFYEAR は、単位ではなく取り出す部分なので、含まない。" := p.isDate
reading_phrase tmOfInterval (p : TimePart) : "{p}が INTERVAL から取り出せる部分かどうか"
  note "年、月、日と、時からマイクロ秒までの部分。" := p.ofInterval
reading_phrase tmIntervalField (p : TimePart) (m d u : Int) : "月数{m}、日数{d}、マイクロ秒数{u}からなる INTERVAL の、{p}に当たる部分"
  note "月数は年と月に、マイクロ秒数は時とそれより短い部分に分ける。ミリ秒とマイクロ秒は、1 秒に満たない部分の全体を、それぞれの単位で数えたもの。どの部分も、元の数の符号を持つ。INTERVAL から取り出せない単位では、日数になる。" := intervalField p m d u
reading_phrase tmIsClock (h m s : Int) : "{h}時{m}分{s}秒は、時刻として受け付ける範囲にある"
  note "0 時から 23 時、0 分から 59 分、0 秒から 60 秒（60 はうるう秒）。" := isClock h m s
reading_phrase tmClockMicros (h m s : Int) : "0 時から{h}時{m}分{s}秒までのマイクロ秒数" := clockMicros h m s
reading_phrase tmIsDay (y m d : Int) : "{y}年{m}月{d}日は、1 年から 9999 年までの、暦にある日付である" := isDay y m d
reading_phrase tmArrayMax : "日付や時刻を並べて作る配列の、要素の数の上限（1,048,576）" := arrayMax
reading_phrase tmSteps (a b n : Int) : "{a}から{b}まで{n}おきの数の並び（終わりの数は、ちょうど当たるときだけ含む）"
  note "間隔の向きが合わなければ空。間隔が 0 のときと、1,048,576 個を超えるときはエラー。両端が等しければ、その 1 つだけ。" := steps a b n
reading_phrase tmTable (f : TimeFn) : "{f}が受け取る引数の型と結果の型の一覧" := TimeFn.table f
reading_phrase tmRaw (f : TimeFn) (ds : List Datum) : "NULL でない引数{ds}での{f}の計算（結果が型の範囲に収まるかは見ない）" := TimeFn.raw f ds
reading_phrase tmTotal (f : TimeFn) : "{f}が、引数の型が合えば失敗しない関数かどうか" := TimeFn.total f
reading_phrase tmName (f : TimeFn) : "{f}を、SQL の名前と単位で書いた文字列"
  note "DATE、DATETIME、TIMESTAMP に共通の関数は、DATE の名前で書く。" := TimeFn.name f
reading_phrase tmPart (f : TimeFn) : "{f}の計算に使う単位（単位を取らない関数では値なし）" := TimeFn.part? f
reading_phrase tmPartCtor (p : TimePart) : "単位{p}を Lean で書くときの表記"
  note "構成子の名前と、週では始まりの曜日。" := TimeFn.partCtor p
reading_phrase tmPartCtorFn : "日付と時刻の単位から、Lean で書くときの表記を求める関数" := TimeFn.partCtor
reading_phrase tmCtor (f : TimeFn) : "関数{f}を Lean で書くときの表記"
  note "構成子の名前と、単位を取る関数ではその単位。" := TimeFn.ctor f
reading_phrase tmInMicros (t : Int) : "マイクロ秒数{t}は、TIMESTAMP と DATETIME の表せる範囲にある"
  note "1 年 1 月 1 日の始まりから、9999 年 12 月 31 日の終わりまで。" := TimeFn.InMicros t

end Flowtract.Words
