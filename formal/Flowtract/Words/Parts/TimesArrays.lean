import Flowtract.Words.Functions.Base

/-!
# Words for the regular expressions, the time zones and formats, the groups of values, and the functions on arrays and of conversion

`Core.Builtin.Text.Regexp`, `Core.Builtin.Time`, `Core.Builtins`, `Core.Builtin.Time.Format`, `Core.Builtin.Time.Zone`, `Core.Fn`, `Core.GroupKey`,
`Core.Lib.Arr` and `Core.Lib.Cast`. The functions themselves are named in `Flowtract.Words.Functions`.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## Regular expressions (`Core.Builtin.Text.Regexp`) -/

reading_noun rxCharItem : "文字の集まりの部品" note "文字コードの範囲の並び。否定の指定があれば、そのどれにも入らない文字を表す。" := Core.CharItem
reading_phrase rxCharItemMk (b : Bool) (rs : List (Nat × Nat)) : "否定：{b}、文字コードの範囲：{rs}からなる文字の集まりの部品" note "範囲は両端を含む。" := Core.CharItem.mk b rs
reading_phrase rxCharItemNegated (i : Core.CharItem) : "{i}の否定の指定" := i.negated
reading_phrase rxCharItemRanges (i : Core.CharItem) : "{i}の文字コードの範囲一覧" := i.ranges
reading_phrase rxCharItemHas (i : Core.CharItem) (c : Nat) : "文字コード{c}の文字が{i}に入るかどうか" := Core.Regexp.CharItem.has i c

reading_noun rxRegexp : "正規表現" := Core.Regexp
reading_phrase rxEmpty : "何も読まずに合う正規表現" := Core.Regexp.empty
reading_phrase rxSet (b : Bool) (is : List Core.CharItem) : "1 文字に合う正規表現（文字の集まり：{is}、否定：{b}）" note "否定なら、どの集まりにも入らない 1 文字に合う。" := Core.Regexp.set b is
reading_phrase rxStart : "文字列の先頭に合う正規表現" := Core.Regexp.start
reading_phrase rxStop : "文字列の末尾に合う正規表現" := Core.Regexp.stop
reading_phrase rxOpaque (n : Nat) : "何に合うかを定めていない部分（大きさの見積もり：{n}）" note "BigQuery が使う RE2 は受け付けるが、Flowtract は何に合うかを述べない。" := Core.Regexp.opaque n
reading_phrase rxSeq (a b : Core.Regexp) : "{a}の次に{b}が続く正規表現" := Core.Regexp.seq a b
reading_phrase rxAlt (a b : Core.Regexp) : "{a}を先に試し、次に{b}を試す正規表現" note "どちらかに合えばよい。" := Core.Regexp.alt a b
reading_phrase rxRep (a : Core.Regexp) (n : Nat) (m : Option Nat) (g : Bool) : "{a}の繰り返し（最少の回数：{n}、最多の回数：{m}、多い回数を優先：{g}）" note "最多の回数の値が無ければ、回数に限りが無い。" := Core.Regexp.rep a n m g
reading_phrase rxGroup (k : Nat) (a : Core.Regexp) : "番号{k}の括弧で囲んだ{a}" := Core.Regexp.group k a

reading_phrase rxDigits : "数字の文字コードの範囲" := Core.Regexp.digits
reading_phrase rxSpaces : "空白の文字コードの範囲" note "タブ、改行、改ページ、復帰、空白。垂直タブは含まない。" := Core.Regexp.spaces
reading_phrase rxWordChars : "英数字と下線の文字コードの範囲" := Core.Regexp.wordChars
reading_phrase rxPerlClass (c : Char) : "バックスラッシュの後の文字{c}が表す文字の集まり（決まりが無ければ値なし）" note "d は数字、s は空白、w は英数字と下線。大文字の D、S、W は、それぞれの否定。" := Core.Regexp.perlClass c
reading_phrase rxNamedClass (s : String) : "名前{s}の文字の集まりの、文字コードの範囲（決まりが無ければ値なし）" note "alpha、digit、space など、角括弧とコロンで囲んで書く名前。" := Core.Regexp.namedClass s
reading_phrase rxUnicodeNames : "ここで読む、Unicode の文字の分類と文字体系の名前の一覧" note "正規表現の \\p の後に書く名前。L、Lu、Han、Hiragana など。" := Core.Regexp.unicodeNames
reading_phrase rxIsAlnum (c : Char) : "文字{c}が、ASCII の英字か数字かどうか" := Core.Regexp.isAlnum c
reading_phrase rxHexValue (c : Char) : "正規表現の \\x の後の文字{c}が、16 進数の 1 桁として表す数（桁に使う文字でなければ値なし）" note "大文字と小文字は区別しない。" := Core.Regexp.hexValue c
reading_phrase rxEscaped (s : List Char) : "バックスラッシュの後の{s}の先頭が表す 1 文字の文字コードと、残りの文字（読めなければ値なし）" note "読むのは、n や t などの制御文字、x と 16 進数 2 桁、ASCII の記号。" := Core.Regexp.escaped s
reading_phrase rxAfterUnicodeName (s : List Char) : "\\p の後の{s}から、Unicode の分類の名前を除いた残りの文字（名前を読めなければ値なし）" note "名前は 1 文字か、波括弧で囲んだもの。" := Core.Regexp.afterUnicodeName s
reading_phrase rxClassChar (s : List Char) : "角括弧の中の{s}の先頭にある 1 文字の文字コードと、残りの文字（読めなければ値なし）" note "そのままの文字か、バックスラッシュを付けて書いた文字。" := Core.Regexp.classChar s

reading_noun rxClassPartWord : "角括弧の中身の 1 つ" := Core.Regexp.ClassPart
reading_phrase rxClassPartItem (i : Core.CharItem) : "{i}である、角括弧の中身" := Core.Regexp.ClassPart.item i
reading_phrase rxClassPartUnicode : "Unicode の分類で書いた、角括弧の中身" note "どの分類かは持たない。" := Core.Regexp.ClassPart.unicode
reading_phrase rxClassPartRead (s : List Char) : "角括弧の中の{s}から読んだ先頭の中身 1 つと、残りの文字（読めなければ値なし）" note "名前の付いた集まり、バックスラッシュで書く集まり、1 文字、文字の範囲のどれか。" := Core.Regexp.classPart s
reading_phrase rxClassParts (n : Nat) (s : List Char) : "角括弧の中の{s}を閉じ括弧まで読んだ中身の並びと、残りの文字（手順の上限：{n}、読めなければ値なし）" := Core.Regexp.classParts n s
reading_phrase rxCharClass (s : List Char) : "開いた角括弧の後の{s}を閉じ括弧まで読んだ正規表現と、残りの文字（読めなければ値なし）" note "先頭の ^ は否定。Unicode の分類を含むときは、何に合うかを定めていない部分になる。" := Core.Regexp.charClass s
reading_phrase rxNumber (s : List Char) : "文字の並び{s}を、繰り返しの回数として読んだ数（1 桁から 4 桁の数字だけの並びでなければ値なし）" note "0 で始まる 2 桁以上の並びも、回数とは読まない。" := Core.Regexp.number? s

reading_noun rxTokenWord : "正規表現の字句" note "正規表現の文字列を区切ったもの 1 つ。" := Core.Regexp.Token
reading_phrase rxTokenOne (r : Core.Regexp) (b : Bool) : "{r}を表す字句（後に繰り返しを付けられる：{b}）" := Core.Regexp.Token.one r b
reading_phrase rxTokenRep (n : Nat) (m : Option Nat) (g : Bool) : "繰り返しの字句（最少の回数：{n}、最多の回数：{m}、多い回数を優先：{g}）" note "最多の回数の値が無ければ、回数に限りが無い。" := Core.Regexp.Token.rep n m g
reading_phrase rxTokenBar : "選択を区切る縦棒の字句" := Core.Regexp.Token.bar
reading_phrase rxTokenOpen (b : Bool) : "開き括弧の字句（番号を付ける：{b}）" := Core.Regexp.Token.openGroup b
reading_phrase rxTokenClose : "閉じ括弧の字句" := Core.Regexp.Token.closeGroup
reading_phrase rxRepetition (n : Nat) (m : Option Nat) (s : List Char) : "最少の回数{n}と最多の回数{m}の繰り返しの字句と、その後の{s}の残りの文字" note "すぐ後に ? があれば、それも読み、少ない回数を優先する。無ければ、多い回数を優先する。" := Core.Regexp.repetition n m s
reading_phrase rxTokenRead (s : List Char) : "正規表現の文字の並び{s}から読んだ先頭の字句と、残りの文字（読めなければ値なし）" := Core.Regexp.token s

reading_phrase rxSize (r : Core.Regexp) : "{r}の、繰り返しを書き下したときの大きさ" := r.size
reading_phrase rxSizeLimit : "読み取る正規表現の大きさの上限（1000）" note "これを超えるパターンは読まない。RE2 が受け付けることが確かな範囲に限るため。" := Core.Regexp.sizeLimit
reading_phrase rxParse (s : List Char) : "文字の並び{s}を読んだ正規表現と、番号の付いた括弧の数（読めなければ値なし）" note "読めたパターンは、RE2 が受け付ける。読めないパターンが正しいかどうかについては、何も述べない。" := Core.Regexp.parse? s

reading_noun rxPlace : "読み進めた場所" note "文字列のどこまで読んだか。読んだ文字の数、残りの文字、番号の付いた括弧が最後に合ったところ。" := Core.Regexp.Place
reading_phrase rxPlaceMk (n : Nat) (s : List Char) (gs : List (Nat × Nat × Nat)) : "読んだ文字の数：{n}、残りの文字：{s}、括弧の記録：{gs}からなる場所" := Core.Regexp.Place.mk n s gs
reading_phrase rxPlacePos (p : Core.Regexp.Place) : "{p}までの文字数" := p.pos
reading_phrase rxPlaceRest (p : Core.Regexp.Place) : "{p}の残りの文字" := p.rest
reading_phrase rxPlaceGroups (p : Core.Regexp.Place) : "{p}の括弧の記録" note "括弧の番号、始まり、終わりの組。後に合ったものほど前にある。" := p.groups
reading_phrase rxTimes {α : Type} (f : α → List α) (n : Nat) (p : α) : "{p}から{f}をちょうど{n}回続けて行き着くところの一覧" := Core.Regexp.times f n p
reading_phrase rxUpTo {α : Type} (f : α → List α) (g : Bool) (n : Nat) (p : α) : "{p}から{f}を{n}回まで続けて行き着くところの一覧（多い回数を優先：{g}）" note "優先する回数のものから並べる。" := Core.Regexp.upTo f g n p
reading_phrase rxRun (r : Core.Regexp) (p : Core.Regexp.Place) : "{p}から{r}に合わせて読み進んだときの、行き着く場所の一覧" note "正規表現が優先する順に並ぶ。合い方を定めている式で一覧が空なら、合わないことを表す。" := r.run p
reading_phrase rxCanBeEmpty (r : Core.Regexp) : "{r}が、何も読まずに合うことがありうるかどうか" := r.canBeEmpty
reading_phrase rxSimple (r : Core.Regexp) : "{r}が何に合うかを、Flowtract が定めているかどうか" note "合い方を定めていない部分が無く、何も読まずに合いうるものの繰り返しも無いこと。" := r.simple
reading_phrase rxUsesStart (r : Core.Regexp) : "{r}に、文字列の先頭を指す部分があるかどうか" := r.usesStart

reading_noun rxMatch : "正規表現の一致" note "文字列のうち、正規表現に合った 1 か所。位置は、読んだ文字の数で表す。" := Core.Regexp.Match
reading_phrase rxMatchMk (a b : Nat) (gs : List (Nat × Nat × Nat)) : "始まり：{a}、終わり：{b}、括弧の位置：{gs}からなる一致" := Core.Regexp.Match.mk a b gs
reading_phrase rxMatchStart (m : Core.Regexp.Match) : "{m}の始まりの位置" := m.start
reading_phrase rxMatchStop (m : Core.Regexp.Match) : "{m}の終わりの位置" note "合った部分の最後の文字のすぐ後ろ。" := m.stop
reading_phrase rxMatchGroups (m : Core.Regexp.Match) : "{m}の括弧の位置一覧" := m.groups
reading_phrase rxFirstMatch (r : Core.Regexp) (n : Nat) (s : List Char) : "位置{n}から始まる文字の並び{s}の中で、{r}に合ういちばん左の一致（無ければ値なし）" note "同じ場所から始まるものの中では、正規表現が優先するもの。" := r.firstMatch n s
reading_phrase rxAllMatches (r : Core.Regexp) (k n : Nat) (s : List Char) : "位置{n}から始まる文字の並び{s}の中で、{r}に合う一致のすべて（手順の上限：{k}、定めていなければ値なし）" note "左から、重ならないように取る。何も読まずに合うところがあるときは、値を定めていない。" := r.allMatches k n s
reading_phrase rxBetween (s : List Char) (a b : Nat) : "文字の並び{s}の、位置{a}から位置{b}の手前までの部分" := Core.Regexp.between s a b
reading_phrase rxMatchSpan (m : Core.Regexp.Match) (k : Nat) : "{m}のうち、番号{k}の括弧が合った始まりと終わり（使われなければ値なし）" note "番号 0 は、一致の全体。" := m.span k

/-! ## Time zones (`Core.Builtin.Time.Zone`) -/

reading_noun tzZone : "タイムゾーン" note "UTC との差が分かっているものだけ。UTC、差を書いたもの、Asia/Tokyo と、時計の進み方の表にある名前。" := Core.Zone
reading_phrase tzFixed (m : Int) : "UTC より{m}分進んだタイムゾーン" note "負の数なら、その分だけ遅れている。" := Core.Zone.fixed m
reading_phrase tzTokyo : "東京のタイムゾーン（Asia/Tokyo）" := Core.Zone.tokyo
reading_phrase tzDigit (c : Char) : "文字{c}が数字として表す数（0 から 9 までの数字でなければ値なし）" := Core.digit? c
reading_phrase tzReadDigits (k : Nat) (s : List Char) (a : Nat) : "数{a}の右に、文字の並び{s}の先頭の{k}桁を書き足した数と、残りの文字（数字が足りなければ値なし）" := Core.readDigits k s a
reading_phrase tzOneOrTwo (s : List Char) : "1 桁か 2 桁の数字だけの並び{s}が表す数（ほかの並びなら値なし）" := Core.oneOrTwo s
reading_phrase tzHoursMinutes (s : List Char) : "時と分の書き方{s}が表す分の数（14 時間を超えるものや、読めないものは値なし）" note "時だけ、時と分をコロンで区切ったもの、のどちらか。" := Core.hoursMinutes s
reading_phrase tzOffsetMinutes (s : List Char) : "符号の付いた時と分{s}が表す、分で数えた UTC との差（読めなければ値なし）" note "+9、-08:00 のように書いたもの。" := Core.offsetMinutes s
reading_phrase tzZoneOf (s : String) : "文字列{s}の表すタイムゾーン（UTC との差が分からなければ値なし）" note "分かるのは、UTC、Asia/Tokyo、+9 や -08:00 のように差を書いたものと、時計の進み方の表にある名前（America/New_York など）。" := Core.zoneOf s
reading_phrase tzTokyoSure (t : Int) : "UTC の時刻{t}に、東京が UTC より 9 時間進んでいることが確かかどうか" note "時刻は、1970-01-01 0 時からのマイクロ秒の数。1888 年から 1947 年までと、1952 年以後。夏時間のあった年と、それより前の時代については述べない。" := Core.tokyoSure t
reading_phrase tzMinutes (z : Core.Zone) (t : Int) : "UTC の時刻{t}での、{z}と UTC との、分で数えた差（分からなければ値なし）" note "UTC より進んでいれば正、遅れていれば負の数。" := z.minutes t
reading_phrase tzToLocal (z : Core.Zone) (t : Int) : "UTC の時刻{t}を{z}での日付と時刻にしたもの（分からなければ値なし）" note "日付と時刻は、1970-01-01 0 時からのマイクロ秒の数で表す。" := z.toLocal t
reading_phrase tzToUtc (z : Core.Zone) (l : Int) : "{z}での日付と時刻{l}を UTC の時刻にしたもの（分からなければ値なし）" := z.toUtc l

/-! ## Formats of dates and times (`Core.Builtin.Time.Format`) -/

reading_noun fmMoment : "書式で書く日時" note "日付、0 時からの時刻、UTC との差、時刻そのもののうち、値が持つもの。" := Core.Moment
reading_phrase fmMomentMk (d t z i : Option Int) : "日付：{d}、0 時からのマイクロ秒：{t}、UTC との差の分：{z}、UTC の時刻：{i}からなる、書式で書く日時" := Core.Moment.mk d t z i
reading_phrase fmMomentDay (x : Core.Moment) : "{x}の日付の日数" note "1970-01-01 からの日数。" := x.day
reading_phrase fmMomentTime (x : Core.Moment) : "{x}の 0 時からのマイクロ秒" := x.time
reading_phrase fmMomentZone (x : Core.Moment) : "{x}の UTC との差" note "分で数える。UTC より進んでいれば正の数。" := x.zone
reading_phrase fmMomentInstant (x : Core.Moment) : "{x}の UTC の時刻" note "1970-01-01 0 時（UTC）からのマイクロ秒の数。" := x.instant
reading_phrase fmWeekdayNames : "日曜日から始まる曜日の英語名" := Core.weekdayNames
reading_phrase fmMonthNames : "1 月から始まる月の英語名" := Core.monthNames
reading_phrase fmPlainNo (n : Int) : "数{n}を、先頭を 0 で埋めずに書いた文字" note "負の数は 0 と書く。" := Core.plainNo n
reading_phrase fmSpaced (n : Int) : "数{n}を、1 桁なら前に空白を置いて書いた文字" := Core.spaced n
reading_phrase fmTwo (n : Int) : "数{n}を、2 桁になるまで前を 0 で埋めて書いた文字" := Core.two n
reading_phrase fmDayElement (d : Int) (c : Char) : "書式の要素{c}が、日数{d}の日付について書く文字（日付の要素でなければ値なし）" note "日数は 1970-01-01 から数える。1000 年より前の %C や %G のように、書き方を定めていないものも値なし。" := Core.dayElement d c
reading_phrase fmTimeElement (t : Int) (c : Char) : "書式の要素{c}が、0 時から{t}マイクロ秒の時刻について書く文字（時刻の要素でなければ値なし）" := Core.timeElement t c
reading_phrase fmOffsetChars (s : List Char) (z : Int) : "分で数えた UTC との差{z}を、符号、時、{s}、分の順に書いた文字" note "時と分は 2 桁ずつ。" := Core.offsetChars s z
reading_phrase fmZoneChars (z : Int) : "分で数えた UTC との差{z}について、書式の要素 %Z が書く文字" note "UTC、UTC+9、UTC+0530 のように書く。" := Core.zoneChars z
reading_phrase fmElement (x : Core.Moment) (c : Char) : "{x}を、% に続く要素{c}で書いた文字（定めていなければ値なし）" := x.element c
reading_phrase fmSecondsWith (t : Int) (c : Char) : "0 時から{t}マイクロ秒の時刻の秒を、小数点の下{c}桁まで書いた文字（切り捨てが起こるなら値なし）" note "桁の数は 1 から 6 まで。" := Core.secondsWith t c
reading_phrase fmFormat (x : Core.Moment) (f : List Char) : "{x}を書式{f}で書いた文字の並び（書き方を定めていない要素があれば値なし）" := x.format f

reading_noun fmFields : "読み取った日時の各部" note "文字列から読んだ年、月、日、時、分、秒。書かれていないものは値なし。" := Core.Fields
reading_phrase fmFieldsMk (y m d h n s : Option Nat) : "年：{y}、月：{m}、日：{d}、時：{h}、分：{n}、秒：{s}からなる各部" := Core.Fields.mk y m d h n s
reading_phrase fmFieldsYear (x : Core.Fields) : "{x}の年" := x.year
reading_phrase fmFieldsMonth (x : Core.Fields) : "{x}の月" := x.month
reading_phrase fmFieldsDay (x : Core.Fields) : "{x}の日" := x.day
reading_phrase fmFieldsHour (x : Core.Fields) : "{x}の時" := x.hour
reading_phrase fmFieldsMinute (x : Core.Fields) : "{x}の分" := x.minute
reading_phrase fmFieldsSecond (x : Core.Fields) : "{x}の秒" := x.second
reading_phrase fmFieldsPut (x : Core.Fields) (c : Char) (n : Nat) : "{x}に、書式の要素{c}の値として{n}を書き入れたもの（すでに書かれていれば値なし）" note "読み取りを定めた要素は、年 Y、月 m、日 d、時 H、分 M、秒 S。ほかの要素でも値なし。" := x.put c n
reading_phrase fmSpelledOut (f : List Char) : "書式{f}の、日付 %F と時刻 %T を、年月日と時分秒の要素に開いたもの" := Core.spelledOut f
reading_phrase fmScan (f s : List Char) (x : Core.Fields) : "開いた書式{f}で文字の並び{s}を読み、{x}に書き足したもの（合わなければ値なし）" note "年は 4 桁、ほかは 2 桁ちょうど。数字のほかの文字は、書式と一致しなければならない。" := Core.scan f s x
reading_phrase fmFieldsDate (x : Core.Fields) : "{x}の表す日付の、1970-01-01 からの日数（暦に無い日なら値なし）" note "書かれていない部分は、1970 年、1 月、1 日とみる。" := x.date?
reading_phrase fmFieldsTime (x : Core.Fields) : "{x}の表す時刻の、0 時からのマイクロ秒の数（時刻として正しくなければ値なし）" note "書かれていない部分は 0 とみる。60 秒も値なし。" := x.time?
reading_phrase fmFieldsNoDate (x : Core.Fields) : "{x}に、年と月と日の 1 つも書かれていないかどうか" := x.noDate
reading_phrase fmFieldsNoTime (x : Core.Fields) : "{x}に、時と分と秒の 1 つも書かれていないかどうか" := x.noTime
reading_phrase fmParsed (f s : String) : "書式{f}で文字列{s}を読んだ日時の各部（合わなければ値なし）" := Core.parsed f s
reading_phrase fmInstantOf (s : String) : "文字列{s}に書かれた時点の、UTC の時刻（読み方を定めていなければ値なし）" note "タイムゾーンが書かれていなければ、UTC とみる。時刻は、1970-01-01 0 時からのマイクロ秒の数。" := Core.instantOf s

/-! ## Functions of dates and times of which some facts are known (`Core.Builtin.Time`) -/

reading_phrase tfForms (f : TimeFact) : "日付と時刻の関数{f}が受け付ける、引数の型の並びの一覧" := f.forms
reading_phrase tfResult (f : TimeFact) : "日付と時刻の関数{f}が返す型" := f.result
reading_phrase tfAnswer (f : TimeFact) (ds : List Datum) : "日付と時刻の関数{f}の、NULL でない引数{ds}での定まった結果（定めていなければ値なし）" note "値があって、その中身の値が無いときは、失敗することが分かっている引数である。" := f.answer ds
reading_phrase tfFieldRange (p : TimePart) : "取り出した{p}がとりうる値の範囲（述べていなければ値なし）" note "範囲は両端を含む。" := TimeFact.fieldRange p
reading_phrase tfNear (a b : Int) : "マイクロ秒の時刻{a}と{b}の差が 1 日に満たないかどうか" := TimeFact.near a b
reading_phrase tfFact (f : TimeFact) (vs : List Value) (d : Datum) : "日付と時刻の関数{f}について、引数{vs}と NULL でない結果{d}が、いつも成り立つと分かっている関係を満たすかどうか" note "たとえば、EXTRACT で取り出した時は 0 から 23 まで。" := f.fact vs d
reading_phrase tfSample (f : TimeFact) (vs : List Value) : "日付と時刻の関数{f}の、引数{vs}で分かっていることに合う結果の例" note "分かっていることに無理が無いことを示すためだけに使う。実際の値だとは述べない。" := f.sample vs
reading_phrase tfFails (f : TimeFact) (vs : List Value) : "日付と時刻の関数{f}が、引数{vs}で失敗しうるかどうか" := f.fails vs
reading_phrase tfKnown (f : TimeFact) (vs : List Value) : "日付と時刻の関数{f}の、引数{vs}での定まった値かエラー（定めていなければ値なし）" note "引数の 1 つでも NULL なら、値は NULL。結果が型の範囲を外れるときは、値を定めない。" := f.known vs
reading_phrase tfName (f : TimeFact) : "日付と時刻の関数{f}の、報告に書く名前" := f.name
reading_phrase timeFactEntryWhole (f : TimeFact) : "日付と時刻の関数{f}について分かっていることの全体" := f.entry

reading_phrase tfPart (f : TimeFact) : "日付と時刻の関数{f}が持つ単位（単位を持たない関数では値なし）" := f.part?
reading_phrase tfCtor (f : TimeFact) : "日付と時刻の関数{f}の、Lean での表記" note "構成子の名前と、単位を持つ関数ではその単位。" := f.ctor
reading_phrase tfChristmas : "計算例に使う時点（2008-12-25 15:30:00 UTC）" := TimeFact.christmas

/-! ## All functions of which some facts are known (`Core.Builtins`) -/

reading_phrase bfCtor (f : BuiltinFn) : "値を定めきっていない組み込み関数{f}の、Lean での表記" note "関数の仲間の名前と、その中での関数の表記。" := f.ctor

/-! ## Arithmetic (`Core.Fn`) -/

reading_phrase nfPlain (f : NumberFn) : "{f}と同じ演算を、INT64 と FLOAT64 についてだけ定めた関数（無ければ値なし）" note "加減乗除、DIV、MOD、符号の反転、ABS にある。" := f.plain?

/-! ## Groups of values (`Core.GroupKey`) -/

reading_phrase gkStandard (d : Datum) : "NULL でない値{d}と同じ組に入る値を代表する値" := d.standard
reading_phrase gkStandardOpt (v : Value) : "{v}が NULL でなければ、同じ組に入る値を代表する値に替えたもの" note "NULL は NULL のまま。" := Datum.standardOpt v
reading_phrase gkStandardAll (vs : List Value) : "配列の要素や STRUCT の欄{vs}のそれぞれを、代表する値に替えた並び" := Datum.standardAll vs
reading_phrase gkCanGroupAll (fs : List (String × SqlType)) : "STRUCT の欄{fs}の型がすべて、GROUP BY と SELECT DISTINCT でまとめられるかどうか" := SqlType.canGroupAll fs
reading_phrase gkSameGroup (a b : Datum) : "NULL を除いた値どうしとして、{a}と{b}が GROUP BY で同じ組に入るかどうか" note "NaN どうし、0 と -0、長さの等しい INTERVAL どうしは同じ組。配列は要素ごと、STRUCT は欄ごとに比べる。" := Datum.sameGroup a b
reading_phrase gkSameGroups (as bs : List Value) : "並び{as}と{bs}の長さが等しく、同じ位置の値どうしが GROUP BY で同じ組に入るかどうか" := Datum.sameGroups as bs
reading_phrase gkIntToken (i : Int) : "整数{i}を 0 以上の数で書いたもの" note "違う整数は、違う数になる。" := Core.intToken i
reading_phrase gkOptToken (i : Option Int) : "整数{i}を、値の有無と合わせて 0 以上の数で書いた並び" := Core.optToken i
reading_phrase gkListTokens (l : List Nat) : "並び{l}の前に、その長さを置いた並び" := Core.listTokens l
reading_phrase gkTokens (d : Datum) : "NULL でない値{d}を、0 以上の数の並びで書いたもの" note "違う値は、違う並びになる。" := d.tokens
reading_phrase gkTokensOpt (v : Value) : "{v}を、NULL も含めて 0 以上の数の並びで書いたもの" := Datum.tokensOpt v
reading_phrase gkTokensAll (vs : List Value) : "値の並び{vs}を、順に 0 以上の数の並びで書いたもの" := Datum.tokensAll vs
reading_phrase gkTokenChars (l : List Nat) : "数の並び{l}を、それぞれの後にコンマを付けて十進で書いた文字" := Core.tokenChars l

/-! ## Functions on arrays (`Core.Lib.Arr`) -/

reading_phrase arElements (d : Datum) : "{d}の配列としての要素の並び（配列でなければ空）" := d.elements
reading_phrase arSliceOf (xs : List Value) (s e : Int) : "要素{xs}のうち、位置{s}から位置{e}までの部分" note "位置は 0 から数え、両端を含む。負の位置は末尾から数え、-1 が最後の要素。配列の外に出た部分は取らない。" := Core.sliceOf xs s e
reading_phrase arPieces (r : Option Datum) (xs : List Value) : "要素{xs}の NULL を{r}に替えた並び" note "替える値が無ければ、NULL の要素は除く。" := Core.pieces r xs
reading_phrase arJoined (d : Datum) (ds : List Datum) : "要素{ds}を、間に区切り{d}をはさんでつないだ結果" note "STRING と BYTES について定める。" := Core.joined d ds
reading_phrase arInArray (x : Value) (xs : List Value) : "要素{xs}の中に{x}と等しいものがあるかを表す SQL の値" note "あれば TRUE。見つからず、NULL の要素があるときや、探す値が NULL のときは NULL。ほかは FALSE。空の配列では、いつも FALSE。" := Core.inArray x xs
reading_phrase arSig (f : ArrFn) (ts : List SqlType) : "配列の関数{f}が、引数の型の並び{ts}で返す型（受け付けない並びなら値なし）" := f.sig ts
reading_phrase arOn (f : ArrFn) (ds : List Datum) : "配列の関数{f}の、NULL でない引数{ds}での値かエラー" note "NULL の引数を特別に扱う、配列の作成と IN UNNEST は、ここでは定めていない。" := f.on ds
reading_phrase arApp (f : ArrFn) (vs : List Value) : "配列の関数{f}の、引数{vs}での値かエラー" := f.app vs
reading_phrase arTotal (f : ArrFn) : "配列の関数{f}が、型の合う引数で失敗しないかどうか" := f.total
reading_phrase arMeasures (f : ArrFn) : "配列の関数{f}が、結果について INT64 に収まることを求める大きさの種類（求めなければ値なし）" note "ARRAY_CONCAT だけが、結果の長さについて求める。" := f.measures
reading_phrase arUpTo4 (t : SqlType) : "型{t}の引数を 1 個から 4 個まで並べた、配列の関数の引数の型の並びの一覧" := ArrFn.upTo4 t
reading_phrase arForms (f : ArrFn) : "配列の関数{f}の、関数の一覧に載せる引数の型の並び" note "引数が 4 つまでのもの。" := f.forms
reading_phrase arText (f : ArrFn) : "配列の関数{f}の SQL での書き方" := f.text

/-! ## Conversions of types (`Core.Lib.Cast`) -/

reading_phrase ctFloatScaled (n : Nat) (x : Float.Model) : "FLOAT64 の値{x}の{n}倍に最も近い整数（無限大と NaN では値なし）" note "ちょうど中間なら、0 から遠いほう。" := Core.floatScaled? n x
reading_phrase ctSource (f : CastFn) : "{f}の、元の型" := f.source
reading_phrase ctTarget (f : CastFn) : "{f}の、変換後の型" := f.target
reading_phrase ctAlways (f : CastFn) : "{f}が、元の型のどの値でも失敗しないかどうか" := f.always
reading_phrase ctGive (d : Datum) : "成功して値{d}を返す結果" := CastFn.give d
reading_phrase ctText (s : List Char) : "成功して、文字の並び{s}からなる STRING を返す結果" := CastFn.text s
reading_phrase ctOrErr (e : Core.Err) (d : Option Datum) : "{d}に値があればその値を返し、無ければ{e}になる結果" := CastFn.orErr e d
reading_phrase ctBoolOf (s : String) : "文字列{s}が表す BOOL の値（true と false のほかの文字列なら値なし）" note "大文字と小文字は区別しない。" := CastFn.boolOf? s
reading_phrase ctConv (f : CastFn) (d : Datum) : "NULL でない値{d}に{f}を行った結果"
  note "INT64、NUMERIC、BIGNUMERIC に丸めるときは最も近い値にし、ちょうど中間なら 0 から遠いほうにする。型の範囲を外れれば、桁あふれのエラー。FLOAT64 への変換は、最も近い FLOAT64 の値。日付から日付と時刻への変換は、その日の 0 時。時点は UTC で見る。" := f.conv d
reading_phrase ctSig (f : CastFn) (ts : List SqlType) : "{f}が、引数の型の並び{ts}で返す型（元の型 1 つの並びでなければ値なし）" := f.sig ts
reading_phrase ctApp (f : CastFn) (vs : List Value) : "引数{vs}に{f}を行った結果" note "NULL の変換は NULL。" := f.app vs

end Flowtract.Words
