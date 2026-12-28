import Flowtract.Words.Parts.ScriptItems
import Flowtract.Words.Parts.ScriptNodes
import Flowtract.Words.Parts.ScriptRead
import Flowtract.Words.Parts.Settings
import Flowtract.Words.Parts.Cases
import Flowtract.Words.Parts.WindowsJson
import Flowtract.Words.Parts.Texts
import Flowtract.Words.Parts.Clauses
import Flowtract.Words.Parts.TimesArrays
import Flowtract.Words.Parts.Aggregates
import Flowtract.Words.Parts.Funcs
import Flowtract.Words.Parts.Fix1
import Flowtract.Words.Parts.Answered
import Flowtract.Words.Parts.Reads
import Flowtract.Words.Parts.Moments
import Flowtract.Words.Parts.Meanwhile
import Flowtract.Words.Parts.Grounds
import Flowtract.GoogleSql.Tree.WithColumns
import Flowtract.Words.Parts.Zone
import Flowtract.Words.Parts.Signed
import Flowtract.GoogleSql.Tree.WithDirect
import Flowtract.GoogleSql.Tree.Forms
import Flowtract.GoogleSql.Tree.Zone
import Flowtract.GoogleSql.Tree.Script.Last
import Flowtract.GoogleSql.Tree.Script.Merged
import Flowtract.GoogleSql.Tree.Script.Keyed
import Flowtract.GoogleSql.Core.Exchange
import Flowtract.GoogleSql.Core.Merge.KeysChecked
import Flowtract.Assess.Render
import Flowtract.Verify.CaseParts
import Flowtract.Verify.Render
import Flowtract.Verify.ReportJa
import Flowtract.Verify.ModelConditions

/-!
# Flowtract.Words.Parts.Added — words for definitions that came with the last changes of the conversion

`WITH` expressions, casts of STRUCT and with a format, the default time zone, hooks, what the settings of a table ask for, the state of a
table before the run, and what the report says about them. Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words


/-! ## The conversion -/

reading_phrase nwJoinPlan (D : Tree.Decls) (o : Tree.Outer) (h : Tree.Head) (kind : String) (j : Core.JoinKind × Tree.Plan × Tree.Plan) (c : Core.Expr) (hs : List Tree.Hoist) :
    "結合の種類と 2 つの実行計画{j}を、条件{c}で結合した実行計画（宣言：{D}、外側：{o}、渡す列：{h}、断るときに書く種類の名前：{kind}、条件より先に行う計算：{hs}）"
  note "条件に副問い合わせか外部の呼び出しがあれば、すべての行の組を作ってから絞り込む。そのような条件の外部結合は断る。" := Tree.joinPlan D o h kind j c hs
reading_phrase nwPlainOn (e : Option Tree.Expr) : "UNNEST を結合する条件{e}から、定数の TRUE を除いたもの" note "ON TRUE は、条件が無いのと同じ。" := Tree.plainOn e
reading_phrase nwStmtPlain (E : List Tree.Extern) (s : Tree.Stmt) : "{s}を、変換が持つ走査だけで書き直した文（外部の関数：{E}）" note "出力の列は変わらない。" := Tree.Stmt.plain E s
reading_phrase nwConvPlain (D : Tree.Decls) (s : Tree.Stmt) : "書き直した文{s}の変換の結果（宣言は{D}）" note "出力の列の名前と型、その順に列を並べた問い合わせ。変換できなければ理由。" := Tree.Stmt.convPlain D s
reading_phrase nwCovers (t : Schema.Table) (n : String) : "ワイルドカードテーブルの宣言{t}が、名前{n}のテーブルの行も表すかどうか" note "英字の大文字と小文字は区別しない。" := Schema.Table.covers t n
reading_phrase nwCheckWildcards (ts : List Schema.Table) (ns : List String) :
    "閉包のノード{ns}が書くテーブルが、入力の宣言{ts}のワイルドカードテーブルに含まれないことの確認（含まれれば断る理由）"
  note "含まれるテーブルの行は、実行の途中で変わる。" := Translate.checkWildcards ts ns

/-! ## WITH expressions -/

reading_phrase nwAllValued (cs : List Tree.Col) : "列{cs}の型が、どれも値を扱える型である" := Tree.AllValued cs
reading_phrase nwReadFrom (o r : Tree.Asn) (c : Tree.Col × Bool) : "列{c}の値（印があれば外側の行{o}から、無ければ行{r}から読む）" := Tree.readFrom o r c
reading_phrase nwVariables (done : List Tree.Col) (s : Tree.Scan) (vs : List (Tree.Col × Tree.Expr)) :
    "走査{s}の行に、変数{vs}を順に計算して足す走査と、その列（計算済みの変数の列：{done}）" := Tree.variables done s vs
reading_phrase nwWithQuery (t : Tree.Ty) (vs : List (Tree.Col × Tree.Expr)) (e : Tree.Expr) : "変数{vs}を順に 1 回ずつ計算してから{e}を計算する、1 行だけの副問い合わせの式（型：{t}）" := Tree.withQuery t vs e
reading_phrase nwWithBody (t : Tree.Ty) (vs : List (Tree.Col × Tree.Expr)) (e : Tree.Expr) : "変数が{vs}で、結果が{e}の WITH の式と同じ意味の式（型：{t}）"
  note "変数を式に置き換えても許される結果が変わらないと分かれば、置き換えたもの。そうでなければ、1 行だけの副問い合わせ。" := Tree.withBody t vs e
reading_phrase nwFree (b : List Tree.ColId) (e : Tree.Expr) : "{e}が読む、番号が{b}に無い列の一覧（外側の問い合わせの列かどうかの印つき）" := Tree.Expr.free b e
reading_phrase nwFreeAll (b : List Tree.ColId) (es : List Tree.Expr) : "式の並び{es}が読む、番号が{b}に無い列の一覧（外側の問い合わせの列かどうかの印つき）" := Tree.Expr.freeAll b es
reading_phrase nwInward (b : List Tree.ColId) (e : Tree.Expr) : "{e}を副問い合わせの中に移した式（番号が{b}に無い列は、外側の問い合わせの列になる）" := Tree.Expr.inward b e
reading_phrase nwInwardAll (b : List Tree.ColId) (es : List Tree.Expr) : "式の並び{es}を副問い合わせの中に移したもの（番号が{b}に無い列は、外側の問い合わせの列になる）" := Tree.Expr.inwardAll b es
reading_phrase nwPut (w : Tree.Col × Tree.Expr) (e : Tree.Expr) : "{e}の中の、いまの行の列を読む所に、式を置いたもの（列とその式：{w}）" note "副問い合わせの問い合わせの中には入らない。" := Tree.Expr.put w e
reading_phrase nwPuts (w : Tree.Col × Tree.Expr) (es : List Tree.Expr) : "式の並び{es}の中の、いまの行の列を読む所に、式を置いたもの（列とその式：{w}）" := Tree.Expr.puts w es
reading_phrase nwLoose (c : Tree.Col) (e : Tree.Expr) : "{e}の中の、列{c}と同じ番号の列を読む所が、どれも式に置き換えられる所かどうか" note "副問い合わせに渡る列は、置き換えられない。" := Tree.Expr.loose c e
reading_phrase nwLoosen (c : Tree.Col) (es : List Tree.Expr) : "式の並び{es}の中の、列{c}と同じ番号の列を読む所が、どれも式に置き換えられる所かどうか" := Tree.Expr.loosen c es
reading_phrase nwOrdinary (f : Tree.Fn) (ps : List Int) : "関数{f}が、引数をすべて計算し、どれかが失敗すれば必ず失敗するものかどうか（日付の部分の番号：{ps}）" := Tree.Fn.ordinary f ps
reading_phrase nwNeeds (c : Tree.Col) (e : Tree.Expr) : "{e}が、列{c}を、必ず計算される所でちょうど 1 度だけ読むかどうか" := Tree.Expr.needs c e
reading_phrase nwNeedsOne (c : Tree.Col) (es : List Tree.Expr) : "式の並び{es}のうちちょうど 1 つが列{c}を読み、その式では、必ず計算される所でちょうど 1 度だけ読むかどうか" := Tree.Expr.needsOne c es
reading_phrase nwStill (e : Tree.Expr) : "{e}が、計算しても失敗しない定数か列かどうか" := Tree.Expr.still e
reading_phrase nwFits (w : Tree.Col × Tree.Expr) (e : Tree.Expr) : "{e}の中の変数をその式に置き換えても、許される結果が変わらないと分かるかどうか（変数とその式：{w}）"
  note "偽でも、結果が変わるとは限らない。" := Tree.Expr.fits w e
reading_phrase nwDirect (vs : List (Tree.Col × Tree.Expr)) (e : Tree.Expr) : "{e}の中の変数{vs}を、後のものから順にその式に置き換えた式（置き換えられない変数があれば値なし）" := Tree.Expr.direct vs e
reading_phrase nwAsnSet (r : Tree.Asn) (c : Tree.Col) (v : Value) : "行{r}に、変数{c}の値{v}を足した行" note "同じ番号の列があれば、その値に代わる。" := Tree.Asn.set r c v
reading_phrase nwWithEv (M : Tree.Meaning) (x : Tree.Ctx) (o r : Tree.Asn) (vs : List (Tree.Col × Tree.Expr)) (e : Tree.Expr) (res : Except Err Value) :
    "変数{vs}を順に 1 度ずつ計算してから{e}を計算する WITH の式に、{res}が許される結果である（関数の意味：{M}、文脈：{x}、外側の行：{o}、いまの行：{r}）"
  note "変数の計算が失敗すれば、全体が失敗する。" := Tree.With.Ev M x o r vs e res
reading_phrase nwWithBound (M : Tree.Meaning) (x : Tree.Ctx) (o r : Tree.Asn) (vs : List (Tree.Col × Tree.Expr)) (r' : Tree.Asn) :
    "WITH の変数{vs}を順に 1 度ずつ計算でき、行{r}にそのすべての値を足した行が{r'}である（関数の意味：{M}、文脈：{x}、外側の行：{o}）" := Tree.With.Bound M x o r vs r'
reading_phrase nwWithTotal (M : Tree.Meaning) (x : Tree.Ctx) (o r : Tree.Asn) (vs : List (Tree.Col × Tree.Expr)) :
    "WITH の変数{vs}のどれにも、順に計算していくとき、値かエラーの結果がある（関数の意味：{M}、文脈：{x}、外側の行：{o}、いまの行：{r}）" := Tree.With.Total M x o r vs
reading_phrase nwExprBack (M : Tree.Meaning) (x : Tree.Ctx) (o r : Tree.Asn) (w : Tree.Col × Tree.Expr) (e : Tree.Expr) (res : Except Err Value) :
    "{res}が、変数の式の値を変数に入れて{e}を計算した結果であるか、変数の式が失敗しえて、結果もエラーである（変数とその式：{w}、関数の意味：{M}、文脈：{x}、外側の行：{o}、いまの行：{r}）" := Tree.Expr.Back M x o r w e res

reading_phrase nwStandsAt (O : Tree.Outer) (cur : Tree.Slots) (p : Tree.Col × Bool) : "列（外側の問い合わせの列かどうかの印つき）{p}が、{cur}の行に置いた式から見える（外側から見える列：{O}）"
  note "番号だけでなく、名前と型まで同じ列がある。印が付いていれば外側の問い合わせの列に、付いていなければいまの行に。" := Tree.StandsAt O cur p
reading_names Flowtract.GoogleSql.Tree.withExpr_columns : "D" => "変換用の宣言", "W" => "名前の付いた問い合わせ", "O" => "外側の問い合わせの列", "cur" => "式の置かれた行の列", "E" => "契約のある外部の処理", "y" => "変換した式", "t" => "型", "vs" => "変数の並び", "e" => "本体の式",
  "c" => "行の列", "p" => "本体の読む列"
reading_names Flowtract.GoogleSql.Tree.withExpr_arguments : "D" => "変換用の宣言", "W" => "名前の付いた問い合わせ", "O" => "外側の問い合わせの列", "cur" => "式の置かれた行の列", "E" => "契約のある外部の処理", "y" => "変換した式", "M" => "関数の意味", "x" => "文脈", "o" => "外側の行", "r" => "いまの行", "t" => "型", "vs" => "変数の並び", "e" => "結果の式", "pre" => "前の変数の並び", "a" => "失敗しうる変数", "post" => "後の変数の並び", "r'" => "変数の値つきの行", "er" => "エラー", "res" => "値かエラー"

/-! ## The default time zone -/

reading_phrase nwCastsOfF (fs : List (String × List Proto.Val)) : "メッセージの項目の並び{fs}の中の型の変換の一覧（どの深さにあるものも含む）" := Tree.castsOfF fs
reading_phrase nwCastsOfV (vs : List Proto.Val) : "メッセージの項目の値の並び{vs}の中の型の変換の一覧（どの深さにあるものも含む）" := Tree.castsOfV vs
reading_phrase nwHasTimestamp (m : Proto.Msg) : "解析器の答えの一部{m}のどこかの型に、TIMESTAMP があるかどうか" := Tree.hasTimestamp m
reading_noun nwZoneGrounds : "TIMESTAMP を扱うが既定のタイムゾーンによらない関数と、その理由の一覧" := Tree.zoneGrounds
reading_phrase nwZoneFree (n : String) (k : Nat) : "引数が{k}個の関数{n}の呼び出しに、既定のタイムゾーンによらない理由が述べてあるかどうか" := Tree.zoneFree n k
reading_noun nwZonedNow : "今の日付や時刻をタイムゾーンに従って返す関数の一覧" := Tree.zonedNow
reading_noun nwZoneForms : "タイムゾーンを最後の引数に取れる関数の一覧" note "それぞれに、タイムゾーンがあるときの引数の数を添える。" := Tree.zoneForms
reading_phrase nwIsGiven (a : Proto.Msg) : "シグネチャの引数{a}が、呼び出しに実際に書かれているかどうか" := Tree.isGiven a
reading_phrase nwArgumentTypes (c : Proto.Msg) : "呼び出し{c}に実際に書かれた引数の型の並び" := Tree.argumentTypes c
reading_phrase nwNamesZone (n : String) (ts : List Proto.Msg) : "引数の型が{ts}の、関数{n}の呼び出しが、タイムゾーンを引数に持つかどうか" := Tree.namesZone n ts
reading_phrase nwCallDepends (c : Proto.Msg) : "呼び出し{c}の結果が、既定のタイムゾーンによりうるかどうか" note "名前の読めない呼び出しは、TIMESTAMP があれば、よりうるものとする。" := Tree.callDepends c
reading_phrase nwEndsInZone (cs : List Char) : "日付で始まる文字の並び{cs}が、日付の後ろで UTC との差か、タイムゾーンの名前を書いているかどうか" := Tree.endsInZone cs
reading_phrase nwTextDepends (b : Bool) (t : String) : "{t}と書かれた定数の値が、既定のタイムゾーンによりうるかどうか（TIMESTAMP の定数か：{b}）" := Tree.textDepends b t
reading_phrase nwLiteralDepends (sql : String) (l : Proto.Msg) : "SQL：{sql}についての解析器の答えの中の定数{l}の値が、既定のタイムゾーンによりうるかどうか" := Tree.literalDepends sql l
reading_phrase nwStructDepends (sql : String) (m : Proto.Msg) : "SQL：{sql}についての解析器の答え{m}に、STRUCT(…) の中の、既定のタイムゾーンによりうる定数があるかどうか"
  note "型の書かれた定数が STRUCT(…) の中にあって、SQL に STRUCT の型と TIMESTAMP の語が書かれていれば、よりうるものとする。" := Tree.structDepends sql m
reading_noun nwZoneNames : "UTC との差の規則は述べないが、タイムゾーンの名前であることは確かなものの一覧" := Core.zoneNames
reading_phrase nwJoinedQuotes (ts : List Tree.Token) : "字句の並び{ts}の、続けて書かれた文字列を 1 つにつないだもの" := Tree.joinedQuotes ts
reading_phrase nwTextTokens (s : List Char) : "文字の並び{s}を、続けて書かれた文字列を 1 つとみて、字句に区切ったもの（区切れなければ値なし）" := Tree.textTokens s
reading_phrase nwDateLike (cs : List Char) : "数字で始まる文字の並び{cs}が、日付のように始まるか、エスケープのためにそうでないと言えないかどうか" := Tree.dateLike cs
reading_phrase nwWithoutEtc (cs : List Char) : "文字の並び{cs}から、終わりの Etc/UTC を除いたもの" := Tree.withoutEtc cs
reading_noun nwNotationFields : "解析器の答えの、書き方だけを表す印の項目の一覧" := Tree.notationFields

/-! ## Grouping, aggregates and examples of clauses -/

reading_phrase nwFormsSetOf (k : String) (e : Tree.Expr) : "例：t から{e}を選ぶ 2 つの問い合わせの、種類{k}の集合演算" := Tree.Forms.setOf k e
reading_phrase nwFormsPivotBy (e : Tree.Expr) : "例：{e}ごとにまとめる PIVOT(SUM(x) FOR y IN (1))" := Tree.Forms.pivotBy e
reading_phrase nwSourceCols (h : Tree.Head) (k : String) (is : List (Tree.Scan × List Tree.Col)) : "種類{k}の集合演算の、行がどの入力{is}から来たかを見分ける真偽値の列（渡す列：{h}）" := Tree.sourceCols h k is
reading_phrase nwKeyedSources (h : Tree.Head) (k : String) (is : List (Tree.Scan × List Tree.Col)) :
    "入力{is}の種類{k}の集合演算を、すべての列での GROUP BY として書いた走査（渡す列：{h}）" note "値の等しさで組にできない型の列は、組を表す文字列でまとめる。" := Tree.keyedSources h k is
reading_phrase nwReadPivot (h : Tree.Head) (i : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (calls : List Tree.Agg) (t : Tree.Expr) (vs : List Tree.Expr) (cs : List (Tree.Col × Int × Int)) :
    "解析器の答えの PIVOT を木にした走査（渡す列：{h}、入力：{i}、キー：{ks}、集約：{calls}、値を見分ける式：{t}、その値：{vs}、結果の列：{cs}）"
  note "値の等しさで組にできない型のキーがあれば、組を表す文字列をキーにした走査を添える。" := Tree.readPivot h i ks calls t vs cs
reading_phrase nwTakesMode (f : Tree.Fn) (t : Tree.Ty) : "結果の型が{t}の集約関数{f}が、解析器が引数 mode を付け加えるものかどうか" note "BYTES の BIT_AND、BIT_OR、BIT_XOR。" := Tree.Agg.takesMode f t
reading_noun nwBitModeName : "引数 mode の型の名前" := Tree.bitModeName
reading_noun nwBitModeFile : "引数 mode の型を宣言するファイル" := Tree.bitModeFile
reading_noun nwStrictMode : "解析器が付け加える引数 mode の値 STRICT" note "長さの違う BYTES はエラーになる。" := Tree.strictMode
reading_phrase nwAggValues (f : Tree.Fn) (t : Tree.Ty) (es : List Tree.Expr) : "結果の型が{t}の集約関数{f}の引数{es}から、付け加えられた mode を除いたもの（mode が STRICT でなければ値なし）" := Tree.Agg.values f t es
reading_phrase nwAggWritten (f : Tree.Fn) (t : Tree.Ty) (es : List Tree.Expr) : "結果の型が{t}の集約関数{f}の引数{es}に、要るなら mode を付け加えたもの" := Tree.Agg.written f t es
reading_phrase nwMayNull (a : OpenAgg) (rows : List Row) : "{a}の結果が、引数の行{rows}について NULL でもありうるかどうか" := a.mayNull rows
reading_phrase nwBitByte (o : BitOp) (a b : UInt8) : "2 つのバイト{a}、{b}をビットごとに合わせた値（演算は{o}）" := BitOp.byte o a b
reading_phrase nwByteList (d : Datum) : "BYTES の値{d}のバイトの並び（ほかの型の値では空）" := Datum.byteList d
reading_phrase nwBitBoth (o : BitOp) (a b : Datum) : "2 つの値{a}、{b}をビットごとに合わせた値（演算は{o}）" note "BYTES では、同じ位置のバイトどうしを合わせる。" := BitOp.both o a b
reading_phrase nwOneLength (ds : List Datum) : "値の並び{ds}の BYTES の長さが、どれも同じかどうか" note "INT64 の値だけなら、いつも真。" := oneLength ds
reading_phrase nwNullTold (s : Sketch) (rows : List Row) : "NULL でない値の無い行{rows}について、{s}の結果が NULL になると文書が述べているかどうか" := Sketch.nullTold s rows

/-! ## Casts with a format -/

reading_noun nwCfPiece : "CAST の書式の部分" note "そのまま書く文字か、日付や時刻の要素。" := CastFormat.Piece
reading_phrase nwCfPieceText (cs : List Char) : "CAST の書式の中の、そのまま書く文字{cs}" := CastFormat.Piece.text cs
reading_phrase nwCfPiecePart (n : String) (b : Bool) : "CAST の書式の中の、要素{n}（大文字だけで書かれているか：{b}）" := CastFormat.Piece.part n b
reading_noun nwCfNames : "CAST の書式の要素の名前の一覧" note "値を定めていない要素も含む。長い名前から並ぶ。" := CastFormat.names
reading_phrase nwCfUnquote (seen cs : List Char) : "{cs}の、閉じる二重引用符までの文字と、その後の残り（読んだ文字の逆順：{seen}、閉じなければ値なし）" := CastFormat.unquote seen cs
reading_phrase nwCfFirst (cs : List Char) : "CAST の書式{cs}の最初の部分と、その残り（要素でなければ値なし）" := CastFormat.first cs
reading_phrase nwCfPieces (n : Nat) (cs : List Char) : "CAST の書式{cs}を、{n}個までの部分に分けたもの（分けられなければ値なし）" := CastFormat.pieces n cs
reading_phrase nwCfSplit (f : String) : "CAST の書式{f}を部分に分けたもの（要素でない文字があれば値なし）" := CastFormat.split f
reading_noun nwCfDayParts : "CAST の書式の、日付の要素の名前の一覧" := CastFormat.dayParts
reading_noun nwCfTimeParts : "CAST の書式の、時刻の要素の名前の一覧" := CastFormat.timeParts
reading_phrase nwCfPartsOf (t : SqlType) : "型{t}の値を CAST で文字列にするときに使える要素の名前の一覧" := CastFormat.partsOf t
reading_phrase nwCfWrites (t : SqlType) (f : String) : "型{t}の日付や時刻を、CAST の書式{f}で書けるかどうか" note "1000 文字を超える書式では偽。" := CastFormat.writes t f
reading_phrase nwCfUpper (f : String) : "CAST の書式{f}の英小文字を大文字に変えたもの" := CastFormat.upper f
reading_phrase nwCfSteady (a t : SqlType) (f : String) : "型{a}から型{t}への、書式{f}での変換が、どの値でも失敗しないと分かっているかどうか" := CastFormat.steady a t f
reading_phrase nwCfFails (a t : SqlType) (vs : List Value) : "型{a}から型{t}への、書式つきの変換が、引数{vs}で失敗しうるかどうか" note "引数は、値、書式、あればタイムゾーン。真でも、失敗するとは限らない。" := CastFormat.fails a t vs
reading_phrase nwCfDated (vs : List Value) : "書式つきの変換の引数{vs}から、足りない年や月を補わないと分かるかどうか"
  note "引数は、値、書式、あればタイムゾーン。" := CastFormat.dated vs
reading_phrase nwCfRests (t : SqlType) : "型{t}への、書式つきの変換の結果が、引数のほかに依りうるものと、そうなる引数の一覧" := CastFormat.rests t
reading_noun nwCfDayDigits : "CAST の書式の日付を数字で書く要素と、同じものを書く FORMAT_DATE の要素の対応" := CastFormat.dayDigits
reading_noun nwCfDayNames : "CAST の書式の月と曜日の名前を書く要素と、同じものを書く FORMAT_DATE の要素の対応" := CastFormat.dayNames
reading_noun nwCfTimeDigits : "CAST の書式の時刻を数字で書く要素と、同じものを書く FORMAT_TIME の要素の対応" := CastFormat.timeDigits
reading_noun nwCfHalfDays : "CAST の書式の午前と午後を書く要素と、同じものを書く FORMAT_TIME の要素の対応" := CastFormat.halfDays
reading_noun nwCfYearDigits : "CAST の書式の年の終わりの桁だけを書く要素と、その桁数" := CastFormat.yearDigits
reading_phrase nwCfWrite (x : Core.Moment) (p : CastFormat.Piece) : "{x}について、{p}が書く文字（書き方を定めていなければ値なし）" := CastFormat.Piece.write x p
reading_phrase nwCfMoment (vs : List Value) : "書式つきの変換の引数{vs}が表す日時（日付や時刻でなければ値なし）" note "TIMESTAMP は、タイムゾーンが無ければ UTC でのもの。" := CastFormat.moment vs
reading_phrase nwCfValue (a t : SqlType) (vs : List Value) : "型{a}から型{t}への、書式つきの変換の、NULL でない引数{vs}での値（定めていなければ値なし）" := CastFormat.value a t vs

/-! ## Casts of STRUCT, FORMAT, JSON, numbers, dates -/

reading_noun nwPartCast : "型の変換について分かっていること" note "どの値でも失敗しないと分かっているかと、NULL でない値を変換した値。" := TypedFact.PartCast
reading_phrase nwPartCastSure (c : TypedFact.PartCast) : "{c}では、どの値の変換も失敗しないかどうか" := c.sure
reading_phrase nwPartCastRun (c : TypedFact.PartCast) (d : Datum) : "{c}での、値{d}を変換した値（値を定めていないか、失敗するなら値なし）" := c.run d
reading_phrase nwPartCastMk (b : Bool) (f : Datum → Option Value) : "どの値でも失敗しないか：{b}、変換した値：{f}からなる、型の変換について分かっていること" := TypedFact.PartCast.mk b f
reading_phrase nwGiven (r : Option (Except Err Value)) : "分かっている結果{r}の値（エラーか、分かっていなければ値なし）" := TypedFact.given r
reading_phrase nwLeafCast (a t : SqlType) : "STRUCT でも配列でもない型{a}から型{t}への変換について分かっていること（無ければ値なし）" := TypedFact.leafCast a t
reading_phrase nwPartCastOf (a t : SqlType) : "型{a}から型{t}への変換について分かっていること（無ければ値なし）" note "STRUCT は、欄ごとに変換する。" := TypedFact.partCast a t
reading_phrase nwPartFields (fs gs : List (String × SqlType)) : "欄の並び{fs}から{gs}への、欄ごとの変換について分かっていること（無ければ値なし）"
  note "どの値でも失敗しないと分かっているかと、欄の値の並びの変換。" := TypedFact.partFields fs gs
reading_phrase nwNestedSure (ts : List SqlType) (t : SqlType) : "引数の型が{ts}の、型{t}への変換が、どの値でも失敗しないと分かっているかどうか" := TypedFact.nestedSure ts t
reading_phrase nwKnownNested (ts : List SqlType) (t : SqlType) (vs : List Value) : "引数の型が{ts}の、型{t}への STRUCT の変換の、引数{vs}での分かっている結果（どれかの欄が分からなければ値なし）" := TypedFact.knownNested ts t vs
reading_phrase nwFormatFails (ts : List SqlType) (vs : List Value) : "引数の型が{ts}の FORMAT が、引数{vs}で失敗しうるかどうか" note "型は、書式のものも含む。真でも、失敗するとは限らない。" := TypedFact.formatFails ts vs
reading_phrase nwKnownFormat (ts : List SqlType) (vs : List Value) : "引数の型が{ts}の FORMAT の、引数{vs}での分かっている結果（分からなければ値なし）"
  note "NULL の引数が %t と %T のほかの指定子に当たれば、NULL。" := TypedFact.knownFormat ts vs
reading_phrase nwStarFits (v : Value) : "書式の * に{v}を渡しても失敗しないと言えるかどうか" note "0 から 999 までの整数。" := Format.starFits v
reading_phrase nwTakes (c : Char) (t : SqlType) : "種類{c}の指定子が、型{t}の引数を受け取るかどうか" := Format.takes c t
reading_phrase nwAcceptsTyped (ps : List Format.Piece) (ts : List SqlType) (vs : List Value) : "書式の部分{ps}の指定子に、型が{ts}の引数{vs}が、数も種類も合うかどうか" note "NULL は、その型が指定子に合えばよい。" := Format.acceptsTyped ps ts vs
reading_phrase nwMeetsNull (ps : List Format.Piece) (vs : List Value) : "書式の部分{ps}の、%t と %T のほかの指定子に当たる引数{vs}に、NULL があるかどうか" := Format.meetsNull ps vs
reading_phrase nwRoom (ps : List Format.Piece) (vs : List Value) : "書式の部分{ps}と引数{vs}による FORMAT の結果が超えることのないバイト数" note "大きめの見積もり。書式の文字列も、これを超えない。" := Format.room ps vs
reading_noun nwMaxTextBytes : "文字列を作る関数の結果の大きさの上限（1048576 バイト）" := Core.maxTextBytes
reading_phrase nwShortStr (cs : List Char) : "{cs}を STRING の値にしたもの（1048576 バイトを超えればエラー）" := Core.shortStr? cs
reading_phrase nwCodePointsFails (vs : List Value) : "CODE_POINTS_TO_STRING が、引数{vs}で失敗しうるかどうか" note "NULL の要素が無く、コードポイントでない数があるとき。" := TextFact.codePointsToStringFails vs
reading_phrase nwWideFails (b : Bool) (vs : List Value) : "TO_JSON が、引数{vs}で失敗しうるかどうか（値の中に正確に表せない数がありうるか：{b}）" note "失敗しうるのは、2 番目の引数が無いか、偽のときだけ。" := JsonFact.wideFails b vs
reading_phrase nwBulk (d : Datum) : "値{d}の中のどの配列の長さも超えない数" := JsonFact.bulk d
reading_phrase nwBulkOpt (v : Value) : "{v}（NULL もありうる）の中のどの配列の長さも超えない数" := JsonFact.bulk? v
reading_phrase nwBulks (vs : List Value) : "値の並び{vs}の、それぞれの中のどの配列の長さも超えない数の合計" := JsonFact.bulks vs
reading_phrase nwChangeSize (b : Bool) (vs : List Value) : "変更の並び{vs}が JSON の配列を長くしうる量の上限（要素を加える関数か：{b}、分からなければ値なし）" := JsonFact.changeSize b vs
reading_phrase nwChangeFails (b : Bool) (vs : List Value) : "JSON の値を変える関数が、引数{vs}で失敗しうるかどうか（要素を加える関数か：{b}）" note "JSON_SET は、要素を加える関数に数えない。" := JsonFact.changeFails b vs
reading_phrase nwStripFails (vs : List Value) : "JSON_STRIP_NULLS が、引数{vs}で失敗しうるかどうか" := JsonFact.stripFails vs
reading_phrase nwPowFits (o x y : Int) : "{x}の{y}乗があり、桁あふれしないことが、大きさだけから分かるかどうか（その型での 1 は{o}）" := NumberFact.powFits o x y
reading_phrase nwMonthsOpt (p : TimePart) : "単位{p}に当たる月の数（月で数えない単位では値なし）" := TimePart.months? p
reading_phrase nwInt32 (n : Int) : "数{n}の下位 32 ビットを、符号付きの数とみたもの" := Core.int32 n
reading_phrase nwDateSteps (p : TimePart) (a b n : Int) : "日{a}から日{b}までの、単位{p}の{n}個おきの日の並び（間隔が 0 か、個数が多すぎればエラー）" := Core.dateSteps p a b n
reading_phrase nwMonthSteps (a b n : Int) (k : Nat) : "日{a}から日{b}までの、{n}か月おきの日を、{k}個まで並べたもの" note "次の日は、すぐ前の日に月を足した日。" := Core.monthSteps a b n k

/-! ## Scripts -/

reading_phrase nwBlockEnd (ps : Tree.Control.Prog Tree.Part) : "ブロックの中身{ps}の最後で、ブロックで宣言した変数が終わるようにしたもの" := Tree.blockEnd ps
reading_phrase nwLimitedType (t : String) : "書かれた型{t}に、長さか桁数の制限があるかどうか" := Tree.limitedType t
reading_phrase nwRowsOk {δ : Type} (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (s : Tree.Scan) (ps : List δ) (f : δ → Tree.Asn) :
    "{s}のエラーでない結果が、{ps}のそれぞれから{f}で作った行を、どれかの順に並べたものである（関数の意味：{M}、文脈：{x}、外側の行：{o}）" note "エラーについては何も言わない。" := Tree.RowsOk M x o s ps f
reading_phrase nwLineTwin (ls : List Tree.Line) (a : Tree.Line) : "結合の結果の行{a}のテーブルの行に、句が当てはまる結合の結果の行が、{ls}の中に 2 つ以上ある" := Tree.Line.Twin ls a
reading_phrase nwLineClash (cs : List Tree.Clause) (ls : List Tree.Line) (a : Tree.Line) :
    "句{cs}のうち結合の結果の行{a}に当てはまるものが、テーブルの行に値を書き、そのテーブルの行に、句が当てはまる結合の結果の行が、{ls}の中に 2 つ以上ある" := Tree.Line.Clash cs ls a
reading_phrase nwClashing (cs : List Tree.Clause) (zs : List Tree.Act) : "句{cs}が値を書くテーブルの行に、句が当てはまる行が、結合の結果と行う句の並び{zs}の中に 2 つ以上ある" := Tree.Clashing cs zs
reading_phrase nwClash {ι : Type} [DecidableEq ι] (cs : List Tree.Clause) (js : List (Tree.Joined ι)) (ns : List Nat) :
    "結合の結果{js}と、それぞれに当てはまる句の番号{ns}について、句{cs}が値を書くテーブルの行に、句が当てはまる組が 2 つ以上ある" note "このとき、MERGE は必ずエラーになる。" := Tree.Clash cs js ns
reading_phrase nwLeaks (s own : String) (c : Tree.Command) : "{c}が、テーブル{s}を読む DML で、{own}のほかの変数も読むかどうか" := Tree.Command.leaks s own c
reading_phrase nwLimitNotes (t : Tree.ScopeTable) : "前からあるテーブル{t}の列の制限について、外部で確認する前提の文の一覧" note "文が書いた制限より厳しい制限が無いこと。制限が無ければ空。" := t.limitNotes
reading_phrase nwAsksLimits (a : Tree.RawAction) : "操作{a}を BigQuery が受け付けるかどうかを、列のいまの長さか NOT NULL が決めるかどうか" := a.asksLimits
reading_phrase nwExactNote (n : String) (ls : List String) : "前から在るテーブル{n}の列の制限が、作成の文の残すもの{ls}とちょうど同じであることを、外部で確認する文章" := Tree.exactNote n ls
reading_phrase nwHeldIn (t : Tree.Ty) : "型{t}の変数の値を、変数のテーブルに持つときの型" note "配列は、欄が 1 つの STRUCT に入れる。NULL の配列を、空の配列と区別するため。" := Tree.heldIn t
reading_phrase nwHeldValue (t : Tree.Ty) (e : Tree.Expr) : "型{t}の式{e}の値を、変数のテーブルに持つ形にした式"
  note "値が NULL の配列なら、NULL のままか、空の配列になる。どちらになるかは、値を入れるたびに決まる。" := Tree.heldValue t e
reading_phrase nwToss : "計算するたびに TRUE か FALSE のどちらにもなりうる条件（RAND() < 0.5）" := Tree.toss
reading_phrase nwRests (t : Tree.Ty) (v w : Value) : "型{t}の変数に値{v}を入れたとき、変数が値{w}を持ちうる"
  note "入れた値のままか、入れた値が NULL の配列なら、空の配列でもよい。" := Tree.Rests t v w
reading_phrase nwRestAll (ts : List Tree.Ty) (vs us : List Value) : "型の並び{ts}の変数に、順に値{vs}を入れたとき、変数が、順に値{us}を持ちうる"
  note "どの値も、入れた値のままか、入れた値が NULL の配列なら、空の配列でもよい。" := Tree.RestAll ts vs us
reading_phrase nwVarTaken (v : Tree.ScopeVar) (m : Proto.Msg) : "{v}のテーブルの値{m}から、変数の値を取り出す式" := v.taken m
reading_phrase nwDemandsFilter (os : List Tree.RawOption) : "新しいテーブルのオプション{os}が、パーティションの列で絞らない問い合わせを断るようにするかどうか" := Tree.demandsFilter os
reading_phrase nwWrittenNumber (m : Proto.Msg) : "式{m}が整数の定数なら、その値（ほかは値なし）" := Tree.writtenNumber? m
reading_phrase nwUnseenBounds (m : Proto.Msg) : "GENERATE_ARRAY の式{m}の引数のうち、数で書かれていないものの名前" := Tree.unseenBounds m
reading_phrase nwRangeNotes (c : Tree.RawTable) : "新しいテーブル{c}の分割の境目が数で書かれていないとき、外部で確認する前提の文の一覧（数で書かれていれば空）" := Tree.rangeNotes c
reading_phrase nwExpiryNotes (c : Tree.RawTable) : "期限の付いた新しいテーブル{c}について、外部で確認する前提の文の一覧（期限が無ければ空）" := Tree.expiryNotes c
reading_phrase nwWithEach (i : Tree.Scan) (cs : List (Tree.Col × Tree.Expr)) : "{i}の行に、列と式{cs}を 1 つずつ加える走査" := Tree.Scan.withEach i cs
reading_phrase nwOnDropped (b : Tree.ColId) (i : Tree.Scan) (es : List Tree.Expr) : "{i}の行をすべて落とす条件のもとで、式{es}を計算する問い合わせの並び（使ってよい列の番号：{b}）"
  note "結果は、いつも 0 行。落ちる行の上の式のエラーを、許すためにある。" := Tree.onDropped b i es
reading_phrase nwBeforeLimit (l : Tree.Limit) (e : Tree.Expr) : "列に書く値の式{e}から、列の制限{l}を当てはめる計算を除いた式" := l.before e
reading_phrase nwAuthored (t : Tree.Target) (es : List (Option Tree.Expr)) : "{t}の列ごとの新しい値の式{es}から、列の制限を当てはめる計算を除いた並び" := t.authored es
reading_phrase nwBeside (t : Tree.Target) (d : Tree.Dml) : "{t}の行を変える{d}の、新しい値と句の条件を、それを使わない行の上でも計算する問い合わせの並び" := Tree.Target.beside t d
reading_phrase nwChanged (t : Tree.Target) (d : Tree.Dml) : "{t}の行を変える{d}と、その前に置く、値を使わない行の上の計算" := Tree.Target.changed t d
reading_phrase nwMeasured (n : Nat) (q : Tree.Stmt) : "変換する前の式の列が付いた問い合わせ{q}を、変数{n}個に入れる問い合わせとして受け付けた結果" := q.measured n
reading_phrase nwAssignable (q : Tree.Stmt) (o : Tree.Col) (t : Tree.Ty) : "問い合わせ{q}の列{o}の式を、型{t}の変数の値として書けるかどうか"
  note "値の型が、STRUCT のフィールドの名前のほかは同じか、暗黙に変換されるか、型を書かない定数が合うとき。" := q.assignable o t
reading_names Flowtract.GoogleSql.Tree.measured_assignable : "n" => "変数の数", "q" => "値の問い合わせ", "q'" => "受け付けた問い合わせ", "x" => "式の列", "y" => "入れる値の列"
reading_phrase nwCoerces (a t : Tree.Ty) : "型{a}の値を型{t}の変数に入れるときに、暗黙に行われる変換があるかどうか" := Tree.coerces a t
reading_phrase nwNullAt (q : Tree.Stmt) (o : Tree.Col) : "{q}の列{o}が、型を書かない NULL かどうか" := q.nullAt o
reading_phrase nwStmtTakes (q : Tree.Stmt) (o : Tree.Col) (t : Tree.Ty) : "{q}の列{o}の値を、型{t}の変数に入れられるかどうか" := q.takes o t
reading_phrase nwStmtGiven (q : Tree.Stmt) (o : Tree.Col) (t : Tree.Ty) : "{q}の列{o}の値を、型{t}にした式" := q.given o t
reading_phrase nwArrayInside (t : Tree.Ty) : "型{t}の値が、変数のテーブルに入れると変わりうるかどうか（FLOAT64 を含むか、配列が、STRUCT の欄か配列の要素の中にあるか）" := Tree.arrayInside t
reading_phrase nwItemEffect (env : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) :
    "スクリプトの文{it}がすることと、次の文の前に見えるもの（設定：{env}、文の前に見えるもの：{s}、解析器の答え：{m}、読めなければ断る理由）"
  note "実行環境について確認することは、まだ加えていない。" := Tree.Script.Item.effect env s it m

/-! ## Reading the artifacts -/

reading_phrase nwDependingOn (ds : List String) (n : Adapter.RawNode) : "{n}の、宣言された依存先を{ds}にしたもの" := n.dependingOn ds
reading_phrase nwNoProject (t : Adapter.Json) : "Dataform の対象{t}がプロジェクトだけを欠くときの、残りの名前（ほかは値なし）" := Adapter.Dataform.nameWithoutProject t
reading_noun nwRefusedFilters : "分割の列だけに関わる条件でも、BigQuery が絞り込みと認めなかった形を述べる文" := Adapter.refusedFilters
reading_noun nwFilterPremise : "パーティションの列での絞り込みを必須にする設定が伴う、外部で確認する事実" := Adapter.filterPremise
reading_phrase nwSignedWords (ws : List String) : "語の並び{ws}の、負の数の符号を後の数につないだもの" := Adapter.Dataform.signedWords ws
reading_phrase nwIsInteger (w : String) : "語{w}が整数かどうか" := Adapter.Dataform.isInteger w
reading_phrase nwIsRange (ws : List String) : "GENERATE_ARRAY の開き括弧の後の語{ws}が、2 つか 3 つの整数と閉じ括弧だけかどうか" := Adapter.Dataform.isRange ws
reading_phrase nwDfClause (t : Adapter.Json) : "Dataform のテーブル{t}の、分割と並び替えの指定のうち、決まった形で読めないものの一覧" := Adapter.Dataform.clauseProblems t
reading_phrase nwDfUnpartitioned (t : Adapter.Json) : "Dataform のテーブル{t}が、絞り込みの必須化か分割の期限を、それと合わない分割の設定とともに書いていることの報告（そうでなければ空）" := Adapter.Dataform.unpartitionedOptions t
reading_phrase nwDfFilter (t : Adapter.Json) : "Dataform のテーブル{t}が、絞り込みが必須なのに、条件を書かずに MERGE で更新するか、絞り込みと認められない分割の条件だけで INSERT_OVERWRITE で更新する宣言であることの報告（そうでなければ空）" := Adapter.Dataform.filterProblems t
reading_noun nwJobLabelLimit : "1 つのジョブに付けられるラベルの数の上限" := Adapter.Dataform.jobLabelLimit
reading_phrase nwDfLabels (a : Adapter.Json) : "Dataform のアクション{a}のラベルについての報告" note "ジョブに付く数が上限を超えることと、BigQuery が許さないキーか値。無ければ空。" := Adapter.Dataform.labelProblems a
reading_phrase nwDfValues (t : Adapter.Json) : "Dataform のテーブル{t}に書かれた値から、送られる文かジョブが、宣言と違うことをするか失敗すると分かるものの一覧" := Adapter.Dataform.valueProblems t
reading_phrase nwDisabledStep (a : Adapter.Json) : "Dataform の操作{a}が、無効にされていて、ほかに対応範囲の外にある理由を持たないかどうか" := Adapter.Dataform.disabledStep a
reading_phrase nwAllNames (j : Adapter.Json) : "Dataform のコンパイル結果{j}の、すべてのアクションと宣言の名前の一覧" note "同じ名前が 2 度あれば、2 度現れる。" := Adapter.Dataform.allNames j
reading_phrase nwPassRound (ss : List (String × List String)) (ds : List String) : "名前の一覧{ds}の中の無効な操作を、1 度だけ、その依存先に置き換えたもの（無効な操作と依存先：{ss}）" := Adapter.Dataform.passRound ss ds
reading_phrase nwLeadingNumbers (n : Nat) (cs : List Char) : "{cs}の先頭にある、点で区切られた数の並び（読みかけの数：{n}）" := Adapter.Dataform.leadingNumbers n cs
reading_phrase nwOperationsByVersion (j t : Adapter.Json) :
    "コンパイル結果{j}の Dataform の版では、増分テーブル{t}に書かれた更新の前後の操作と違うものが実行されることの報告（違わなければ空）" := Adapter.Dataform.operationsByVersion j t
reading_phrase nwActionPremises (fs : List Adapter.Field) (t : Adapter.Json) : "Dataform のアクション{t}の設定が伴う、外部で確認する事実の一覧（種類に応じたキーの表：{fs}）" := Adapter.Dataform.actionPremises fs t
reading_phrase nwFilteredTables (j : Adapter.Json) : "Dataform のコンパイル結果{j}の、読むクエリに絞り込みが必須であるテーブルの名前の一覧" := Adapter.Dataform.filteredTables j
reading_phrase nwFilterWarnings (j : Adapter.Json) : "Dataform のコンパイル結果{j}の、絞り込みが必須のテーブルに依存するアクションについての警告の一覧" := Adapter.Dataform.filterWarnings j
reading_phrase nwWithoutProjects (j : Adapter.Json) : "Dataform のコンパイル結果{j}の中の、プロジェクトを欠く名前の一覧" := Adapter.Dataform.withoutProject j
reading_phrase nwProjectProblems (j : Adapter.Json) : "Dataform のコンパイル結果{j}に、プロジェクトを欠く名前があることの報告（無ければ空）" := Adapter.Dataform.projectProblems j
reading_noun nwPointerPremise : "dbt が版の付かない名前のビューも書くときに、外部で確認する事実" := Adapter.Dbt.pointerPremise
reading_phrase nwHookRefs (c : Adapter.Dbt.Context) : "{c}での、フックが ref で指せるテーブルの一覧（識別名つき）" := c.hookRefs
reading_phrase nwHookSources (c : Adapter.Dbt.Context) : "{c}での、フックが source で指せるテーブルの一覧（識別名つき）" := c.hookSources
reading_phrase nwHookShadows (c : Adapter.Dbt.Context) : "{c}での、組み込みでないマクロがフックの中で取って代わる語の一覧" := c.hookShadows
reading_phrase nwCustomField (k : String) : "規則の知らないキー{k}を、外部で確認する事実を付けて受け入れる定義" := Adapter.Dbt.customField k
reading_phrase nwDbtClause (e : Adapter.Json) : "dbt のモデル{e}の、分割と並び替えの指定のうち、列の名前か時間の単位として読めないものの一覧" := Adapter.Dbt.clauseProblems e
reading_phrase nwUncommented (cs : List Char) : "SQL の文字の並び{cs}から、注釈と文字列を除いたもの" note "逆引用符で囲んだ名前は残す。除いた所には空白を置く。" := Adapter.Dbt.uncommented cs
reading_phrase nwHookTableOf (l g : String) (e : Adapter.Json) : "dbt の要素{e}を、フックが指せるテーブルとして見たもの（名前の部分のキー：{l}、グループのキー：{g}、名前が無ければ値なし）" := Adapter.Dbt.hookTable l g e
reading_phrase nwHookShadowsOf (m : Adapter.Json) : "マニフェスト{m}の、組み込みでないマクロがフックの中で取って代わる語の一覧" := Adapter.Dbt.hookShadowsOf m
reading_noun nwDerivedSections : "dbt のコンパイル結果どうしの間で、内容を比べない節の一覧" := Adapter.Dbt.derivedSections
reading_phrase nwLatestByDefault (e : Adapter.Json) : "dbt のモデル{e}が最新の版で、版の付かない名前のビューを書くかどうかの設定が無いかどうか" := Adapter.Dbt.latestByDefault e
reading_phrase nwPointerWarnings (m : Adapter.Json) (rr : Option Adapter.Json) : "版の付かない名前のビューを書く実行の指定があるときの、マニフェスト{m}のモデルについての警告の一覧（実行結果：{rr}）" := Adapter.Dbt.pointerWarnings m rr
reading_phrase nwWithWord (w : List Char) (r : List String) : "語の並び{r}の先頭に、読みかけの語を加えたもの（読みかけの語の逆順：{w}）" := Adapter.withWord w r
reading_phrase nwClauseWords (q : Bool) (w cs : List Char) : "句の文字の並び{cs}を語に分けたもの（逆引用符の中か：{q}、読みかけの語の逆順：{w}、読めない文字があれば値なし）" := Adapter.clauseWords q w cs
reading_phrase nwClauseColumn (w : String) : "句の語{w}が列の名前なら、その名前（ほかは値なし）" note "取り込みの時刻の疑似列は、列の名前とみない。" := Adapter.clauseColumn w
reading_phrase nwNamesInWords (ws : List String) : "句の語{ws}が、列の名前をカンマで区切ったものなら、その名前の一覧（ほかは値なし）" := Adapter.namesInWords ws
reading_phrase nwClusterProblems (l : String) (ts : List String) : "設定{l}に書かれた CLUSTER BY の文字列{ts}の、列の名前として読めないものと、4 つを超える列の報告" := Adapter.clusterProblems l ts
reading_noun nwOwnMacros : "dbt のマクロが、フレームワークの送る文を変えないという前提の文" := Adapter.ownMacrosPremise
reading_noun nwStandardStatements : "フレームワークが、Flowtract の書いた文をそのまま送るという、外部で確認する前提" := Adapter.standardStatementsPremise
reading_noun nwDataformStaging : "Dataform の更新の途中のテーブルに、Flowtract が付ける名前" := Adapter.dataformStaging
reading_noun nwDataformPassed : "Dataform が分割の置き換えの文に渡す変数の名前" := Adapter.dataformPassed
reading_noun nwDataformDeclared : "Dataform がスクリプトの中で宣言する変数の名前か、その初めの部分の一覧" := Adapter.dataformDeclared
reading_phrase nwDynamicSource (n : Adapter.RawNode) : "{n}の更新の文が EXECUTE IMMEDIATE で実行されるときの、その文が読む途中のテーブルの名前（ほかは値なし）" := n.dynamicSource
reading_phrase nwConditions (n : Adapter.RawNode) : "{n}の更新の文に書き込まれる、作者の書いた条件の一覧" := n.conditions

/-! ## Hooks of dbt -/

reading_phrase nwHookPieceText (c : Char) : "フックの SQL の、そのまま送る文字{c}" := Adapter.HookPiece.text c
reading_phrase nwHookPieceValue (cs : List Char) : "フックの SQL の、二重の波括弧で囲んだ{cs}" := Adapter.HookPiece.value cs
reading_phrase nwHookPieceComment (cs : List Char) : "フックの SQL の、Jinja の注釈{cs}" := Adapter.HookPiece.comment cs
reading_phrase nwClosedBy (c : Char) (cs : List Char) : "{cs}を、最初に{c}と閉じ波括弧が続くところの、前と後に分けたもの（無ければ値なし）" := Adapter.closedBy c cs
reading_noun nwHookWord : "二重の波括弧の中の語" note "名前、文字列、記号のどれか。" := Adapter.HookWord
reading_phrase nwHookWordName (s : String) : "二重の波括弧の中の名前{s}" := Adapter.HookWord.name s
reading_phrase nwHookWordText (s : String) : "二重の波括弧の中の文字列{s}" := Adapter.HookWord.text s
reading_phrase nwHookWordMark (c : Char) : "二重の波括弧の中の記号{c}" := Adapter.HookWord.mark c
reading_phrase nwWithHookName (w : List Char) (r : List Adapter.HookWord) : "二重の波括弧の中の語の並び{r}の先頭に、読みかけの名前を加えたもの（読みかけの名前の逆順：{w}）" := Adapter.withHookName w r
reading_phrase nwHookWords (q : Option Char) (w cs : List Char) : "二重の波括弧の中身{cs}を語に分けたもの（文字列を囲む引用符：{q}、読みかけの語の逆順：{w}、読めなければ値なし）" := Adapter.hookWords q w cs
reading_phrase nwHookNameOf (ws : List Adapter.HookWord) : "語の並び{ws}が表す、フックの中の名前（this、ref、source、target、model、invocation_id の形でなければ値なし）" := Adapter.hookName ws
reading_noun nwHookTable : "フックが名前で指せるテーブル" := Adapter.HookTable
reading_phrase nwHookTableGroup (t : Adapter.HookTable) : "{t}のパッケージかソースの名前" := t.group
reading_phrase nwHookTableName (t : Adapter.HookTable) : "{t}を指すときの名前" := t.name
reading_phrase nwHookTableText (t : Adapter.HookTable) : "{t}の SQL での書き方（決まった形でなければ値なし）" := t.text
reading_phrase nwHookTableMk (g : Option String) (n : String) (t : Option String) : "パッケージかソース：{g}、名前：{n}、SQL での書き方：{t}からなる、フックが指せるテーブル" := Adapter.HookTable.mk g n t
reading_phrase nwHookNamesOwn (n : Adapter.HookNames) : "{n}のうち、自分のテーブルの書き方" := n.own
reading_phrase nwHookNamesParts (n : Adapter.HookNames) : "{n}のうち、自分のテーブルの名前の部分ごとの値" := n.parts
reading_phrase nwHookNamesRefs (n : Adapter.HookNames) : "{n}のうち、ref で指せるテーブルの一覧" := n.refs
reading_phrase nwHookNamesSources (n : Adapter.HookNames) : "{n}のうち、source で指せるテーブルの一覧" := n.sources
reading_phrase nwHookNamesShadowed (n : Adapter.HookNames) : "{n}のうち、プロジェクトのマクロが取って代わる語の一覧" := n.shadowed
reading_phrase nwHookNamesMk (o : String) (ps : List (String × String)) (rs ss : List Adapter.HookTable) (tg md : List (String × String)) (sh : List String) :
    "自分のテーブル：{o}、その名前の部分：{ps}、ref のテーブル：{rs}、source のテーブル：{ss}、target の項目の値：{tg}、model の項目の値：{md}、マクロが取って代わる語：{sh}からなる、フックの中で使える名前" := Adapter.HookNames.mk o ps rs ss tg md sh
reading_phrase nwHookTableNamed (g : Option String) (n : String) (t : Adapter.HookTable) : "{t}が、名前{n}と、書かれていればグループの指定{g}に合うかどうか" := Adapter.HookTable.named g n t
reading_phrase nwTheTable (ts : List Adapter.HookTable) (g : Option String) (n : String) : "{ts}のうち、名前{n}とグループの指定{g}に合うテーブルがちょうど 1 つのときの、その書き方（ほかは値なし）" := Adapter.theTable ts g n
reading_phrase nwTrimMark (c : Option Char) : "文字{c}が、Jinja の空白の扱いを変える印かどうか" := Adapter.trimMark c
reading_phrase nwSentPieces (n : Adapter.HookNames) (ps : List Adapter.HookPiece) : "フックの部分{ps}の代わりに送る文字列の並び（名前の値：{n}、どれかが決まらなければ値なし）" := Adapter.sentPieces n ps

/-! ## Schemas -/

reading_phrase nwColTypeText (t : Schema.ColType) : "型{t}を、STRUCT の項目まで書き出した文字列" := t.text
reading_phrase nwFieldListText (fs : List Schema.Field) : "STRUCT の項目の並び{fs}を書き出した文字列" := Schema.Field.listText fs
reading_phrase nwColumnText (c : Schema.Column) : "列の宣言{c}を書き出した文字列" note "名前、型、モード、照合順序。" := c.text
reading_phrase nwTypeRequired (t : Schema.ColType) : "型{t}の中の、REQUIRED と宣言された項目の一覧" note "項目ごとに、外側からの名前の並び。" := t.requiredPaths

/-! ## Diagnosis -/

reading_phrase nwStatementTrees (ds : Proto.Descriptors) (p : Assess.Pool) (n : String) (a : String → Nat → List Nat) : "ノード{n}が送る文についての、解析器の答え{p}の木の一覧（型の表は{ds}、除く文の番号は{a}）" := Assess.statementTrees ds p n a
reading_phrase nwUnreadStatements (n : Adapter.RawNode) (ds : List String) : "{n}のクエリの前後に書かれた SQL を変換できなかったときの報告（宣言された依存先は{ds}、そのような SQL が無ければ空）" := Assess.unreadStatements n ds
reading_phrase nwLeavesCollationOpen (j : Adapter.Json) (t : String) : "型{t}の列のメタデータの行{j}が、文字の照合順序を述べていないかどうか" := Assess.Metadata.leavesCollationOpen j t
reading_phrase nwRowCollation (r : Assess.Metadata.Row) : "{r}から、文字の照合順序が分からないかどうか" := r.collationUnknown
reading_phrase nwRowKind (r : Assess.Metadata.Row) : "{r}が述べるテーブルの種別" := r.kind
reading_phrase nwReadKind (r : Assess.Metadata.Read) : "{r}の、種別の分からないテーブルの一覧" := r.kindUnknown
reading_phrase nwReadSaid (r : Assess.Metadata.Read) : "{r}から宣言に添える注釈" := r.said
reading_phrase nwIsExternal (rs : List Assess.Metadata.Row) : "行{rs}が外部テーブルのものであるか" := Assess.Metadata.isExternal rs
reading_phrase nwOfKind (ks : List String) (rs : List Assess.Metadata.Row) : "行{rs}が述べるテーブルの種別が、{ks}の 1 つであるか" := Assess.Metadata.ofKind ks rs
reading_noun nwStoredKinds : "行を保存するテーブルの種別の一覧" := Assess.Metadata.storedKinds
reading_noun nwViewKinds : "ビューの種別の一覧" := Assess.Metadata.viewKinds
reading_phrase nwReadCollation (r : Assess.Metadata.Read) : "{r}の、文字の照合順序の分からない列があるテーブルの一覧" := r.collationUnknown
reading_phrase nwMetadataDeclare (j : Adapter.Json) : "メタデータ{j}から作る、テーブルの宣言の一覧（断るときは、その理由）" := Assess.Metadata.declare j
reading_phrase nwUseCollation (u : Assess.SchemaUse) : "{u}のうち、文字の照合順序の分からない列があるテーブルの一覧" := u.collationUnknown
reading_phrase nwOnceNotes {ds : Proto.Descriptors} {cs : List Translate.ContractDecl} (o : Assess.Once ds cs) : "{o}に要る、実行環境について確認する前提の文の並び" := o.notes
reading_phrase nwAnsweredNotes {ds : Proto.Descriptors} {cs : List Translate.ContractDecl} (a : Assess.Answered ds cs) : "{a}に付く、実行環境について確認する前提の文の一覧" := a.notes
reading_phrase nwLaterRead (r : Assess.Rests) : "{r}に、テーブルができた後にビューを読むという前提があるかどうか" := r.laterRead
reading_phrase nwContractedInputs {sha : ByteArray → String} (b : Assess.Base sha) (r : Assess.Result) : "{b}と診断の結果{r}で、外部の入力として宣言されたもののうち、契約が名前を挙げるモデルかルーチン" := Assess.contractedInputs b r
reading_phrase nwInputTables {sha : ByteArray → String} (b : Assess.Base sha) (r : Assess.Result) : "{b}と診断の結果{r}での、外部の入力テーブルの一覧（モデルとルーチンは含めない）" := Assess.inputTables b r

/-! ## The delivered translation -/

reading_noun nwAsk : "確認するよう求めること" := Ask
reading_phrase nwAskEn (a : Ask) : "{a}の文（英語）" := a.en
reading_phrase nwAskJa (a : Ask) : "{a}の文（日本語）" := a.ja
reading_phrase nwAskMore (a : Ask) : "{a}に添える説明（英語）" := a.more
reading_phrase nwAskMoreJa (a : Ask) : "{a}に添える説明（日本語）" := a.moreJa
reading_phrase nwAskText (a : Ask) : "{a}の文に、説明を続けたもの" := a.text
reading_phrase nwAskFull (as : List Ask) : "確認するよう求めること{as}を、説明とともに並べた全文" := Ask.full as
reading_noun nwColumnsAsks : "どの入力テーブルについても確認すること（列と照合順序）" := Translate.columnsAsks
reading_phrase nwSchemaAsks (t : Schema.Table) : "{t}について外部で確認すること" := Translate.schemaAsks t
reading_phrase nwSpecialAsks (t : Schema.Table) : "{t}の、外部テーブルであること、疑似列、名前の * 、行の期限について確認すること" := Translate.specialAsks t
reading_noun nwExternalAsk : "外部テーブルについて確認すること" := Translate.externalAsk
reading_phrase nwSchemaLead (s : String) : "表{s}のスキーマの前提の書き出し" := Translate.schemaLead s
reading_phrase nwExistingLead (s c : String) : "前からある表{s}（列は{c}）についての前提の書き出し" := Translate.existingLead s c
reading_noun nwExistingAsks : "前からあるテーブルの列について確認すること" := Translate.existingAsks
reading_phrase nwHasStruct (t : Schema.Table) : "{t}に、STRUCT かその配列の列があるかどうか" := Translate.hasStruct t
reading_phrase nwViewDiffers (t : SqlType) : "{t}が、配列か FLOAT64 を含むかどうか" := t.viewDiffers
reading_noun nwExistingRowsText : "実行の前からある行についてモデルが何を許すかを述べる文" := Translate.existingRowsText
reading_phrase nwContractAsks (h : String) (r : Option String) (c : Translate.ContractDecl) : "{c}について外部で確認すること（一覧の定数は{h}、実行の後に読むビューは{r}）" := Translate.contractAsks h r c
reading_noun nwCollationAsk : "結果の文字列に照合順序が無いこと" := Translate.collationAsk
reading_noun nwResultColumnsAsk : "結果の列の名前と順序が、契約の挙げたとおりであること" := Translate.resultColumnsAsk
reading_phrase nwSameAsk (b : Bool) (ns : Option String) : "同じ結果を返すという約束の求めること（実行の全体についての約束か：{b}、結果を決める列：{ns}）" := Translate.sameAsk b ns
reading_phrase nwUnseenAsk (b : Bool) : "同じ結果を返すという約束について、契約に見えないものの確認（ウィンドウの形か：{b}）" := Translate.unseenAsk b
reading_phrase nwIgnoredAsk (n : Option String) : "同じ結果を返すという約束について、処理が読むテーブルの、渡さない列の確認（影響しないと述べる列：{n}）" := Translate.ignoredAsk n
reading_phrase nwIgnoredNames (e : GoogleSql.Core.OutsideEffect) : "{e}が、結果に影響しないと述べる列の一覧" := Translate.ignoredNames e
reading_phrase nwColumnsSeen (l : List Schema.Table) (s : GoogleSql.Tree.Scope) (n : String) : "依存先{l}と{s}に見えるテーブル{n}の、列の名前（見えなければ値なし）" := Translate.columnsSeen l s n
reading_phrase nwIgnoredOf (e : GoogleSql.Core.OutsideEffect) (t : String) : "{e}が、テーブル{t}について、結果に影響しないと述べる列" := Translate.ignoredOf e t
reading_phrase nwReadParts (c : Translate.ContractDecl) (e : GoogleSql.Core.OutsideEffect) : "{e}の読むテーブルと、{c}がそのテーブルから渡す列の組の並び" := Translate.ContractDecl.readParts c e
reading_phrase nwTakesTyped (c : Translate.ContractDecl) : "{c}の相手が、引数の型を宣言した関数かどうか" := c.takesTyped
reading_phrase nwTypesAsk (ts : String) : "関数の宣言した型か、呼び出しの渡す型が{ts}であることの確認" := Translate.typesAsk ts
reading_phrase nwRowwiseAsk (p : Option GoogleSql.Core.Placement) : "行ごとの表関数の結果の列が、入力の列と契約の新しい列だけであることの確認（置き場所：{p}）" := Translate.rowwiseAsk p
reading_phrase nwConstantsAsk (cs : String) : "定数の引数{cs}について、契約が値を見ないことの確認" := Translate.constantsAsk cs
reading_phrase nwConstantTexts (c : Translate.ContractDecl) : "{c}の定数の引数の名前と型" := c.constantTexts
reading_phrase nwMayConvert (b : Bool) (t u : Option GoogleSql.Core.SqlType) : "型{t}と型{u}が違い、間で変換がありうるかどうか（渡す値が型の書かれていない NULL でありうるか：{b}）" := Tree.mayConvert b t u
reading_phrase nwNamespaceNote : "名前空間と同じ名前のデータセットの書き方の説明" := Translate.namespaceNote
reading_phrase nwGivesNull (v : Proto.Val) : "引数{v}が、定数の NULL か、その型を変えたものかどうか" := Tree.givesNull v
reading_phrase nwPassedAsWritten (a : Proto.Msg) : "引数{a}が、書かれたままの型で渡されると分かるかどうか" := Tree.passedAsWritten a
reading_phrase nwConvertedAt (p : Tree.Spellings) (c : Proto.Msg) : "呼び出し{c}の、{p}で契約によって型の違う位置の引数のうち、変換したかもしれないものの位置" := Tree.convertedAt p c
reading_phrase nwConvertedReasons (p : Tree.Spellings) (m : Proto.Msg) : "{p}のもとで、{m}を、変換したかもしれない引数のために断る理由" := Tree.convertedReasons p m
reading_phrase nwInExpression (f : Form) : "{f}が、式の中で呼ぶ形かどうか" := f.inExpression
reading_phrase nwSameParameter (a b : GoogleSql.Core.Contract) (i j : Nat) : "{a}の位置{i}の引数と{b}の位置{j}の引数が、1 つの引数かどうか" := Tree.sameParameter a b i j
reading_phrase nwSeveralTypes (es : List Tree.Extern) (n : String) (i : Nat) (b : Bool) : "{es}の、関数{n}の契約が、位置{i}の引数に、間で変換がありうる別々の型を書いているかどうか（渡す値が型の書かれていない NULL でありうるか：{b}）" := Tree.severalTypes es n i b
reading_noun nwOnceAsk : "同じ結果を約束しない契約の、1 つの行の値の扱い" := Translate.onceAsk
reading_phrase nwColumnNames (c : Translate.ContractDecl) (is : List Nat) : "{c}の、位置{is}の列の名前" := c.columnNames is
reading_phrase nwDrawsAnew (n : String) : "組み込み関数{n}が、計算のたびに新しい値を作るかどうか" := Tree.drawsAnew n
reading_phrase nwSqlName (n : String) : "解析器での名前{n}の、SQL での名前" := Tree.sqlName n
reading_phrase nwAnewNames (m : Proto.Msg) : "解析器の答え{m}が呼ぶ、計算のたびに新しい値を作る組み込み関数の名前の一覧" := Tree.onceNames m
reading_phrase nwAnewNote (ns : List String) : "関数{ns}の値が、1 つの行の中では 1 つであるという前提の文" := Tree.onceNote ns
reading_phrase nwWithoutAdded (q : String) : "送る SQL {q}から、Flowtract が加えた宣言を除いたもの" := Adapter.withoutAdded q
reading_phrase nwAddedItems (t : Translate.Desk) (j : Nat) (q : String) : "{t}で、番号{j}のジョブ{q}の文のうち、Flowtract が加えた宣言の番号の一覧" := Assess.addedItems t j q
reading_phrase nwItemAdded (it : Tree.Script.Item) : "文{it}が、Flowtract が加えた宣言そのものであるかどうか" note "値の分からないもの（dbt の実行の番号など）を表す変数の宣言で、dbt が送る文には無い。" := it.added
reading_phrase nwAnewNotes (m : Proto.Msg) : "解析器の答え{m}について、計算のたびに新しい値を作る組み込み関数の扱いを述べる前提の文の一覧" := Tree.onceNotes m
reading_phrase nwSizeAsk (k : SizeKind) : "{k}について確認すること" := Translate.sizeAsk k
reading_phrase nwAsksOf (t : String) : "前提の文{t}が確認するよう求めること" := Verify.asksOf t
reading_noun nwKnownAsks : "名前の入らない前提の文のそれぞれについて、確認することの一覧" := Verify.knownAsks
reading_noun nwInputsUnchangedText : "1 つの文が何度も読みうる入力の行が、その文の中で変わらないという、前提の文" := Translate.inputsUnchangedText
reading_noun nwRowsVisibleText : "行を持ち越すテーブルの行と値が、実行するアカウントから隠されていないという、前提の文" := Translate.rowsVisibleText
reading_noun nwStateBeforeRunText : "実行の前からある行についての前提に添える文" := Translate.stateBeforeRunText
reading_noun nwRunsCoveredText : "証明がどの実行に及ぶかのまとめの、読み方の文" := Translate.runsCoveredText
reading_noun nwSettledViewScope : "パイプラインのテーブルを読むビューの検証が、何を述べ、何を述べないかの文" := Translate.settledViewScope
reading_phrase nwMentionedRefs (x : Translate.Mentioned) : "{x}の、宣言された依存と照合する名前の一覧" note "前後に文を実行するノードと更新するノードでは、部分が 1 つだけの名前を除く。" := x.refs
reading_phrase nwColumnsText (w : Translate.Script) (cs : List Tree.Command) : "作成の問い合わせと、更新のコマンド{cs}で、列が違うことを述べる文（スクリプト：{w}）" := w.columnsText cs
reading_phrase nwLimitsText (w : Translate.Script) (s : Tree.Scope) : "作成の後と、更新の後に見えるもの{s}で、列の制限が違うことを述べる文（スクリプト：{w}）" := w.limitsText s
reading_phrase nwViewStep (sha : ByteArray → String) (desk : String → Translate.Desk) (D : Tree.Decls) (moved : List String) (ts : List Schema.Table) (x : Translate.Mentioned) (start : Translate.Start) :
    "クエリの前後に文のある論理ビュー{x}の文を読んだ結果（識別値の計算：{sha}、文ごとの読み取りの材料：{desk}、宣言：{D}、実行の中で作られるテーブル：{moved}、入力テーブルの宣言：{ts}、はじめの名前：{start}）"
  note "クエリのほかに、行か列を変える文や問い合わせがあれば断る。" := Translate.viewStep sha desk D moved ts x start

/-! ## Verification and report -/

reading_noun nwHalvesState : "例：更新前の状態を持つテーブル t のスキーマ" := Verify.Halves.state
reading_noun nwHalvesOnes : "例：結果のどの行の値も 1 であるという要件の文" := Verify.Halves.ones
reading_noun nwHalvesWorld : "例：外部の処理の無い実行環境" := Verify.Halves.world
reading_noun nwTopicTimeZone : "既定のタイムゾーンについての確認事項" := Verify.ModelConditions.Topic.timeZone
reading_noun nwTopicVisible : "行と値を隠す設定についての確認事項" := Verify.ModelConditions.Topic.visible
reading_noun nwTopicInputs : "実行中の入力テーブルについての確認事項" := Verify.ModelConditions.Topic.inputs
reading_noun nwTopicViewReading : "ビューを読む時点についての確認事項" := Verify.ModelConditions.Topic.viewReading
reading_noun nwTopicCollation : "既定の照合順序についての確認事項" := Verify.ModelConditions.Topic.collation
reading_phrase nwViewScopeOf (d : Translate.Delivered) : "対象がビューである変換{d}の報告に添える、いつの行について述べるかの文" := Verify.viewScopeOf d
reading_noun nwChangeText : "反例の実行が加えた行と除いた行の表示に添える文" := Verify.changeText
reading_phrase nwChangeJson (i : Verify.Input) (c : Verify.Counterexample) : "{c}の実行が最終テーブルの行に何をしたかの文書（入力：{i}、テーブルが前に無いか、実行が失敗するなら空）" := Verify.changeJson i c
reading_phrase nwCoverageName (c : RunCoverage) : "範囲{c}の、機械可読の名前" := Verify.coverageName c
reading_phrase nwCoverageText (c : RunCoverage) : "範囲{c}を述べる語句" := Verify.coverageText c
reading_phrase nwCoverageJson (c : Option PreStateCoverage) : "証明がどの実行に及ぶか{c}を、テーブルが無い実行と在る実行に分けて書いた文書" := Verify.coverageJson c
reading_phrase nwCoverageLines (c : Option PreStateCoverage) : "証明がどの実行に及ぶか{c}を述べる、報告の行" := Verify.coverageLines c
reading_noun nwStatePerhaps : "成果物に見えないまま先に書かれたかもしれない読み取りについての前提に添える文" := Translate.statePerhapsWrittenText
reading_noun nwStatePastVersion : "成果物に見えないまま先に書かれたかもしれないテーブルの過去の版の読み取りについての前提に添える文" := Translate.statePastVersionText
reading_phrase nwRowsAt (d : Translate.Delivered) (t : String) : "{d}で、名前{t}の指しうる読み取りの時点（実行の前か、分からないか、過去の版か）の一覧" := Verify.rowsAt d t
reading_phrase nwReadsAt (d : Translate.Delivered) (t : String) : "{d}で、名前{t}の指しうる読み取りの、時点と、文の場所の一覧" := Verify.readsAt d t
reading_phrase nwNameAt (d : Translate.Delivered) (k : Verify.RowsAt) (t : String) : "時点{k}についての文で、{d}のテーブル{t}を呼ぶ名前" := Verify.nameAt d k t
reading_phrase nwStateGroups (i : Verify.Input) (r : AssumptionRow) : "作成者の前提{r}の対象のうち、実行をまたぐか、実行の文が書くものを、いつの行かで分けた一覧（入力：{i}）" := Verify.stateGroups i r
reading_phrase nwStateText (i : Verify.Input) (r : AssumptionRow) : "作成者の前提{r}に添える、いつの行についての前提かを述べる文（入力：{i}）" := Verify.stateText i r
reading_phrase nwStateTables (i : Verify.Input) (r : AssumptionRow) : "作成者の前提{r}が対象とするテーブルのうち、内容を持ち越すものと、パイプラインの文が書く入力の一覧（入力：{i}）" note "上流のテーブルも入る。" := Verify.stateTables i r
reading_phrase nwCoveringJson (a : List (String × Digest)) (x : CoveringRow) : "まとめの行{x}の文書（実行の前の行についての前提：{a}）" := Verify.coveringJson a x
reading_phrase nwRunsCoveredJson (i : Verify.Input) (r : Report) : "文ごとに、テーブルが無い実行と在る実行について確立している命題を並べた文書（入力：{i}、報告：{r}）" := Verify.runsCoveredJson i r
reading_phrase nwInputsUnchangedOf (i : Verify.Input) : "{i}に要る、1 つの文が何度も読みうる入力の行がその文の中で変わらないという前提（要らなければ空）" := Verify.inputsUnchangedOf i
reading_phrase nwWritesInput (d : Translate.Delivered) (t : String) : "{d}のどれかのノードの前後の文が、入力のテーブル{t}を書くかどうか" := Verify.writesInput d t
reading_phrase nwRowsVisibleOf (d : Translate.Delivered) : "{d}に要る、行と値が隠されていないという前提（要らなければ空）" := Verify.rowsVisibleOf d
reading_noun nwJaExistingSchema : "前からあるテーブルの期待する列についての、日英の定型文" := Verify.ReportJa.existingSchemaTemplate
reading_noun nwJaRange : "境目を数で書いていない範囲で分割するテーブルについての、日英の定型文" := Verify.ReportJa.rangeTemplate
reading_noun nwJaExpiry : "期限の付いたテーブルについての、日英の定型文" := Verify.ReportJa.expiryTemplate
reading_noun nwJaExpiredRows : "期限で消える行がある実行の文脈についての、日英の定型文" := Verify.ReportJa.expiredRowsTemplate
reading_noun nwJaExecutionContext : "反例の実行時の文脈の文の日本語" := Verify.ReportJa.executionContextJa
reading_noun nwExpiredRowsText : "期限で消える行について、反例の実行時の文脈に加える文" := Verify.expiredRowsText
reading_phrase nwExpiringTables (i : Verify.Input) : "{i}の閉包が読むか作るテーブルのうち、行が期限で消えうるものの名前" := Verify.expiringTables i
reading_phrase nwContextText (i : Verify.Input) : "{i}の反例に付ける、実行時の文脈の文" := Verify.Input.contextText i
reading_noun nwJaExact : "ALTER TABLE と複製のジョブが当てにする、前からあるテーブルの制限についての、日英の定型文" := Verify.ReportJa.exactTemplate
reading_noun nwJaLimit : "前からあるテーブルの列の制限についての、日英の定型文" := Verify.ReportJa.limitTemplate
reading_noun nwJaPartitionFilter : "パーティションの条件を求めるテーブルについての、日英の定型文" := Verify.ReportJa.partitionFilterTemplate
reading_phrase nwJaPassedOver (en ja : String) : "行も列も変えない文が成功するという前提の、日英の定型文（その文が変えるもの、英語：{en}、日本語：{ja}）" := Verify.ReportJa.passedOverTemplate en ja
reading_noun nwJaOpenInput : "条件なしで読むか変える入力テーブルが、絞り込みを要求しないという前提の、日英の定型文" := Verify.ReportJa.openInputTemplate
reading_noun nwJaColumnInput : "入力テーブルを絞っている列が、分割の列であるという前提の、日英の定型文" := Verify.ReportJa.columnInputTemplate
reading_noun nwJaFilter : "スクリプトの作るテーブルが絞り込みを要求するという前提の、日英の定型文" := Verify.ReportJa.filterTemplate

/-! ## Variables of the theorems on updates by key -/

reading_names Flowtract.Adapter.Dbt.other_strategy_not_table : "e" => "dbtのモデル", "name" => "増分更新の方式"
reading_names Flowtract.GoogleSql.Core.Segment.Refines.of_answer : "vs" => "ビューの定義", "out" => "書くテーブル", "q" => "元の問い合わせ", "q'" => "もう一方の問い合わせ", "cols" => "列の型", "w" => "世界", "db" => "データベース", "ch" => "選択", "ch'" => "もう一方の選択", "node" => "ノード名"
reading_names Flowtract.GoogleSql.Tree.merge_appends : "M" => "関数の意味", "x" => "文脈", "t" => "書き込み先", "s" => "ソース", "on" => "結合の条件", "i" => "加える行の値の式", "rows" => "後の行", "ts" => "前の行", "ss" => "ソースの行", "new" => "加える行", "r" => "行", "b" => "ソースの1行", "v" => "行の値"
reading_names Flowtract.GoogleSql.Tree.merge_by_key : "M" => "関数の意味", "x" => "文脈", "t" => "書き込み先", "s" => "ソース", "on" => "結合の条件", "u" => "更新した行の値の式", "i" => "加える行の値の式", "ks" => "キーの列の組", "rows" => "後の行", "ts" => "前の行", "ss" => "ソースの行", "kept" => "前からある行の後の値", "added" => "加える行", "r" => "前の1行", "b" => "ソースの1行", "v" => "行の値"
reading_names Flowtract.GoogleSql.Tree.merge_keeps_key : "M" => "関数の意味", "x" => "文脈", "t" => "書き込み先", "s" => "ソース", "on" => "結合の条件", "u" => "更新した行の値の式", "i" => "加える行の値の式", "ks" => "キーの列の組", "rows" => "後の行", "ts" => "前の行", "ss" => "ソースの行"
reading_names Flowtract.GoogleSql.Tree.merge_row_count : "M" => "関数の意味", "x" => "文脈", "t" => "書き込み先", "s" => "ソース", "on" => "結合の条件", "u" => "更新した行の値の式", "i" => "加える行の値の式", "ks" => "キーの列の組", "rows" => "後の行", "ts" => "前の行", "ss" => "ソースの行", "r" => "前の1行", "b" => "ソースの1行"
reading_names Flowtract.GoogleSql.Tree.null_key_no_match : "M" => "関数の意味", "x" => "文脈", "on" => "結合の条件", "ks" => "キーの列の組", "k" => "そのうちの1組", "r" => "組み合わせた行", "v" => "条件の値"
reading_names Flowtract.GoogleSql.Tree.null_key_unmatched : "ks" => "キーの列の組", "k" => "そのうちの1組", "ts" => "前の行", "ss" => "ソースの行", "b" => "ソースの1行", "r" => "前の1行"
reading_names Flowtract.GoogleSql.Tree.equal_meant : "D" => "宣言", "w" => "世界", "n" => "ノード名", "e" => "契約の相手"
reading_names Flowtract.GoogleSql.Tree.on_keys : "M" => "関数の意味", "x" => "文脈", "on" => "結合の条件", "ks" => "キーの列の組"

/-! ## Checks of declared keys -/

reading_phrase kcValuePlain (v : Value) : "{v}がNULLでなく、等しさが値の同一を表す型の値であるかどうか" note "FLOAT64、INTERVAL、配列、STRUCT などの値では、そうでない。" := v.plain
reading_phrase kcKeyHolds (ks : List Nat) (t : Table) : "テーブル{t}の列{ks}が主キーになる" note "どの行でもNULLでなく、並びとして重ならないこと。" := KeyHolds ks t
reading_phrase kcRefHolds (ks ps : List Nat) (t p : Table) : "テーブル{t}の列{ks}が、テーブル{p}の列{ps}を指す外部キーになる" note "値のそろったどの行にも、指すテーブルに同じ値の行があること。" := RefHolds ks ps t p
reading_phrase kcKeyCells (ks : List Nat) (t : Table) : "テーブル{t}のどの行にも列{ks}があり、値はNULLか、等しさが値の同一を表す型の値である" := KeyCells ks t
reading_phrase kcKeyAsked (n : Nat) (ks : List Nat) (T : String) : "{n}列のテーブル{T}に、主キー{ks}を破る行が無いかを尋ねる問い合わせ" := Rel.keyAsked n ks T
reading_phrase kcRefAsked (n : Nat) (ks ps : List Nat) (T P : String) : "{n}列のテーブル{T}の列{ks}に、テーブル{P}の列{ps}に無い値が無いかを尋ねる問い合わせ" := Rel.refAsked n ks ps T P
reading_names Flowtract.GoogleSql.Core.key_checked : "w" => "世界", "db" => "データベース", "ch" => "選択", "s" => "場所", "T" => "テーブル名", "t" => "テーブルの行", "n" => "列の数", "ks" => "キーの列"
reading_names Flowtract.GoogleSql.Core.reference_checked : "w" => "世界", "db" => "データベース", "ch" => "選択", "s" => "場所", "T" => "テーブル名", "P" => "参照先の名前", "t" => "テーブルの行", "p" => "参照先の行", "n" => "列の数", "ks" => "キーの列", "ps" => "参照先の列"

end Flowtract.Words
