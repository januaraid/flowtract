import Flowtract.Words.Core
import Flowtract.GoogleSql.Tree.Realized
import Flowtract.GoogleSql.Tree.Constant
import Flowtract.GoogleSql.Tree.Support

/-!
# Flowtract.Words.Trees — words for the resolved trees and their meaning

The trees read from the analyzer's answer (`GoogleSql.Tree.Syntax`), what they mean (`GoogleSql.Tree.Sem`) and their
conversion. Each entry was written after reading its definition.
-/

namespace Flowtract.Words

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_phrase eachWords {α β : Type} (R : α → β → Prop) (a : List α) (b : List β) : "{a}と{b}は同じ長さで、同じ位置の要素の組はどれも、関係{R}を満たす" := Each R a b
reading_phrase sourceOfDatabase (db : Database) : "保存された{db}からの読み方" note "どのテーブルも、内容は 1 つに決まっている。" := (↑db : Source)

/-! ## Columns, types, functions -/

reading_noun treeColId : "解析器の列番号" note "1 つの文の中で、列を名前ではなくこの番号で指す。" := Tree.ColId
reading_phrase treeColIdOf (c : Tree.Col) : "{c}の列番号" := c.id
reading_phrase treeColName (c : Tree.Col) : "{c}に付いた列名" := c.name
reading_phrase treeColTable (c : Tree.Col) : "{c}の属するテーブル名" := c.table
reading_phrase treeColMk (i : Tree.ColId) (t n : String) (ty : Tree.Ty) : "番号{i}、テーブル名{t}、列名{n}、型{ty}の列" := Tree.Col.mk i t n ty
reading_noun treeTy : "解析器の型" note "SQL の型を、解析器の答えのまま持つもの。値の意味を定めていない型も含む。" := Tree.Ty
reading_phrase treeTySimple (n : String) : "解析器が{n}と呼ぶ型" := Tree.Ty.simple n
reading_noun treeFnWord : "解析器の関数" note "解析器での名前、シグネチャの番号、SAFE. が付いているかどうか。" := Tree.Fn
reading_noun treeOpWord : "行ごとの関数の意味" note "中核の関数そのもの、そのエラーを NULL にする形、ほかの関数で定める形のどれか。" := Tree.Op
reading_noun treeAggOpWord : "集約関数の意味" := Tree.AggOp
reading_noun treeWinOpWord : "窓関数の意味" := Tree.WinOp
reading_phrase treeAggMk (f : Tree.Fn) (t : Tree.Ty) (as : List Tree.Expr) (d : Bool) (n : String) (os : List Tree.OrderItem) (l : Option Tree.Expr) :
    "関数：{f}、型：{t}、引数：{as}、DISTINCT：{d}、NULL の扱い：{n}、順序：{os}、上限：{l}からなる集計" := Tree.Agg.mk f t as d n os l
reading_phrase treeExprCol (c : Tree.Col) (b : Bool) : "{c}を読む式（外側の問い合わせの列か：{b}）" := Tree.Expr.col c b
reading_phrase treeAggNames : "意味を定めた集約関数の一覧" := Tree.aggNames
reading_phrase treeAggOf (n : String) : "解析器での名前が{n}の集約関数の意味（定めていなければ値なし）" := Tree.aggOf n
reading_phrase treeWinNames : "意味を定めた窓関数の一覧" := Tree.winNames
reading_phrase treeWinOf (n : String) : "解析器での名前が{n}の窓関数の意味（定めていなければ値なし）" := Tree.winOf n
reading_phrase treeLazyNames : "引数をすべては評価しない関数の名前の一覧" := Tree.lazyNames
reading_phrase treeTableNames : "意味を定めたすべての関数の、解析器での名前の一覧" := Tree.tableNames
reading_phrase treeOpOf (n : String) (ps : List Int) : "解析器での名前が{n}、日付の部分の番号が{ps}である関数の意味（定めていなければ値なし）" := Tree.opOf n ps
reading_phrase treeOpDay : "日付の部分が DAY である関数の一覧" := Tree.opOf.day
reading_phrase treeOpMonth : "日付の部分が MONTH である関数の一覧" := Tree.opOf.month
reading_phrase treeOpYear : "日付の部分が YEAR である関数の一覧" := Tree.opOf.year
reading_phrase treeOpPlain : "日付の部分を取らない行ごとの関数の一覧" := Tree.opOf.plain
reading_phrase treeNameReason (p : Tree.Spellings) (sql : String) (m : Proto.Msg) : "{p}のもとで、{sql}の中の呼び出し{m}を、名前の書き方のために断る理由" := Tree.nameReason p sql m
reading_phrase treeNameReasons (p : Tree.Spellings) (sql : String) (m : Proto.Msg) : "{p}のもとで、{sql}を解析した{m}のどれかの呼び出しを、名前の書き方のために断る理由" := Tree.nameReasons p sql m

/-! ## Constants as they are written -/

reading_phrase constantText (d : Bool) (s : List Char) : "文字の並び{s}は、受け入れる定数の書き方である（日付と時刻の定数を許すか：{d}）" := Tree.ConstantText d s
reading_phrase isWrittenWords (d : Bool) (s : String) : "{s}の全体が、受け入れる定数の書き方かどうか（日付と時刻の定数を許すか：{d}）" := Tree.isWritten d s
reading_phrase frontRun {G : List Char → Prop} (f : Tree.Front G) (s : List Char) : "{f}が{s}の先頭を読み取った残り（読み取れなければ値なし）" := f.run s
reading_phrase frontWritten (d : Bool) (n : Nat) : "定数の書き方の読み取り（深さは{n}まで、日付と時刻の定数を許すか：{d}）" := Tree.Front.written d n

/-! ## Rows of the trees -/

reading_noun treeAsn : "解析木の行" note "列番号に値を割り当てる。割り当ての無い列は、値が NULL の列とは違う。" := Tree.Asn
reading_phrase treeAsnEmpty : "列の無い、解析木の行" := Tree.Asn.empty
reading_phrase treeAsnVals (r : Tree.Asn) (is : List Tree.ColId) : "{r}での列番号{is}の値の並び（どれかの列が無ければ値なし）" := r.vals is
reading_noun treeStored : "保存された行" note "宣言での列の位置から値を得る。値の意味を定めていない型の列には、値が無い。" := Tree.Stored
reading_phrase treeTablesStored (f : String → Option (List Tree.Stored)) : "保存されたテーブル{f}だけを読むときの、解析木が読むテーブルの内容" := Tree.Tables.stored f
reading_phrase treeSlots (cs : List Tree.Col) : "どれも番号のある列{cs}の並び" := Tree.slots cs
reading_phrase treeFilled (cs : Tree.Slots) (r : Tree.Asn) : "{r}には、{cs}のどの列の値もある" := Tree.Filled cs r
reading_phrase treeFilledOuter (o : Tree.Outer) (r : Tree.Asn) : "{r}には、外側から見える{o}のどの列の値もある" := Tree.FilledOuter o r
reading_noun treeOuter : "外側から見える列" note "外側の問い合わせの列と、その行での位置と、外側の行の列の型。" := Tree.Outer
reading_phrase treeSees (o : Tree.Outer) (r : Tree.Asn) (p : Row) : "{o}のどの列も、解析木の側の行{r}と実行計画の側の行{p}で同じ値を持つ" := Tree.Sees o r p

/-! ## Scans -/

reading_noun treeScan : "走査" note "行の集まりを作る処理の木。テーブルの読み取り、絞り込み、結合、集計など。" := Tree.Scan
reading_phrase treeScanHead (s : Tree.Scan) : "{s}が上に渡す列" := s.head
reading_phrase treeScanTable (h : Tree.Head) (n a : String) (is : List Nat) : "{h}を渡す、テーブル{n}（別名{a}）の宣言での位置{is}の列の読み取り" := Tree.Scan.table h n a is
reading_phrase treeScanFilter (h : Tree.Head) (s : Tree.Scan) (p : Tree.Expr) : "{h}を渡す、{s}の行の条件{p}での絞り込み" := Tree.Scan.filter h s p
reading_phrase treeScanJoin (h : Tree.Head) (k : String) (a b : Tree.Scan) (on : Option Tree.Expr) (u : Bool) :
    "{h}を渡す、{a}と{b}の結合（種類{k}、条件{on}、USING か：{u}）" := Tree.Scan.join h k a b on u
reading_phrase treeScanAggregate (h : Tree.Head) (s : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) :
    "{h}を渡す、{s}の行のキー{ks}ごとの集計{as}" := Tree.Scan.aggregate h s ks as
reading_noun treeHeadWord : "走査が渡す列" note "列の一覧と、行の順序に意味があるかどうか、テーブルの書き方に由来するかどうか。" := Tree.Head
reading_phrase treeHeadAll (h : Tree.Head) : "{h}の列の全体" := h.all
reading_phrase treeHeadCols (h : Tree.Head) : "{h}の意味の定まった列" := h.cols
reading_phrase treeHeadOrdered (h : Tree.Head) : "{h}の行の順序の有無" := h.ordered
reading_phrase treeHeadTableClause (h : Tree.Head) : "{h}のテーブルの節への由来の有無" := h.tableClause
reading_phrase treeHeadMk (cs : List Tree.Col) (a b : Bool) : "列：{cs}、順序の有無：{a}、テーブルの節か：{b}からなる、渡す列の宣言" := Tree.Head.mk cs a b
reading_noun treeCtx : "問い合わせの評価の場所" note "読めるテーブルの内容と、WITH で名付けた問い合わせ。" := Tree.Ctx
reading_phrase treeCtxTables (x : Tree.Ctx) : "{x}の読めるテーブルの内容" := x.tables
reading_phrase treeCtxWiths (x : Tree.Ctx) : "{x}の名付けた問い合わせ" := x.withs
reading_phrase treeCtxMk (t : Tree.Tables) (ws : List (String × Tree.Scan × Tree.Asn × Tree.Ctx)) : "テーブル：{t}、WITH：{ws}からなる評価の場所" := Tree.Ctx.mk t ws
reading_phrase treeScanEv (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (s : Tree.Scan) (r : Except Core.Err (List Tree.Asn)) :
    "{M}と{x}のもとで、外側の行が{o}のとき、{s}の結果として{r}が許される" := Tree.Scan.Ev M x o s r
reading_phrase treeSRun (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (s : Tree.Scan) :
    "{M}と{x}のもとで、外側の行が{o}のとき、{s}には許される結果があり、その行は渡す列の値をすべて持つ" := Tree.SRun M x o s
reading_phrase treeMeaningApart (M : Tree.Meaning) (f : Tree.Fn) : "{M}で、{f}が、外部の処理が答える行ごとの関数である" := M.apart f
reading_phrase treeApart (M : Tree.Meaning) (a p : Tree.Expr) : "{M}で、{p}が、式{a}の中の、式とは別に計算される部分である" := Tree.Apart M a p
reading_phrase treeMeaningAgg (M : Tree.Meaning) (f : Tree.Fn) (t : Tree.Ty) (rs : List (List Value)) (r : Except Core.Err Value) :
    "{M}では、型{t}の集約関数{f}を引数の行{rs}に適用した結果として{r}が許される" := M.agg f t rs r

/-! ## The conversion -/

reading_noun treeLayout : "宣言されたテーブルの列の配置" note "宣言での列名、値の意味を持つ列の型、宣言での位置からモデルでの位置への対応。" := Tree.Layout
reading_phrase treeLayoutTypes (l : Tree.Layout) : "{l}の意味の定まった列の型" := l.types
reading_phrase treeLayoutPos (l : Tree.Layout) : "{l}のモデルの位置への対応" := l.pos
reading_phrase treeDeclsTables (d : Tree.Decls) (n : String) : "{d}でのテーブル{n}の列の配置（読めなければ値なし）" := d.tables n
reading_phrase treeDeclsContracts (d : Tree.Decls) : "{d}に登録された契約の一覧" := d.contracts
reading_phrase treeDeclsCore (d : Tree.Decls) : "{d}から決まる、形式モデルの宣言" := d.core
reading_noun treePlan : "変換した実行計画" note "形式モデルの問い合わせと、その列。" := Tree.Plan
reading_phrase treePlanCols (p : Tree.Plan) : "{p}が返す列の並び" := p.cols
reading_noun treeWiths : "WITHの変換結果" note "WITH で名付けた問い合わせの、名前と実行計画の組の一覧。" := Tree.Withs
reading_phrase treeScanConv (d : Tree.Decls) (ws : Tree.Withs) (o : Tree.Outer) (s : Tree.Scan) : "{d}、{ws}、{o}のもとで{s}を変換した結果" := s.conv d ws o
reading_phrase treeRegular (d : Tree.Decls) (w : World) : "{d}の登録と契約は食い違わず、{w}での外部の表関数の答えの行は、どれも契約の列の数を持つ" := Tree.Regular d w
reading_phrase treeTablesRun (d : Tree.Decls) (T : Tree.Tables) : "{d}のどのテーブルも、{T}で読めば結果があり、その行は値の意味を持つ列の値をすべて持つ" := Tree.TablesRun d T
reading_phrase treeCtxRun (d : Tree.Decls) (w : World) (n : String) (ws : Tree.Withs) (x : Tree.Ctx) :
    "{d}、{w}、ノード{n}について、{x}で読めるどのテーブルにも結果があり、WITH の問い合わせは{ws}と順に対応する" := Tree.CtxRun d w n ws x
reading_phrase treeFitted (w : World) (cs : List Core.Contract) : "契約{cs}と列の数の違う答えを、外部の処理の失敗に置き換えた{w}" := Tree.fitted w cs

reading_phrase outputTypes (cs : List (String × Tree.Col)) : "解析器の列{cs}の、値のモデルでの型の並び（どれかの型が値のモデルに無ければ断る理由）" := cs.mapM (fun c => Tree.sqlType c.2.type)

/-! ## Signatures that are converted -/

reading_noun signatureWord : "シグネチャ" note "関数の名前、使い方、引数の型の並び、結果の型。" := Tree.Signature
reading_noun useWord : "関数の使い方" note "行ごと、集約、窓のどれか。" := Tree.Use
reading_phrase signatureMk (n : String) (u : Tree.Use) (ts : List SqlType) (t : SqlType) : "関数{n}の、使い方：{u}、引数の型：{ts}、結果の型：{t}のシグネチャ" := Tree.Signature.mk n u ts t
reading_phrase signatureArgs (s : Tree.Signature) : "{s}の引数の型の並び" := s.args
reading_phrase signatureResult (s : Tree.Signature) : "{s}の結果の型" := s.result
reading_phrase signatureConverted (s : Tree.Signature) : "{s}を、変換が受け付ける"
  note "このシグネチャの呼び出しを、中核の式か、集約・窓の計算に書くことができ、その型が結果の型になること。" := s.Converted
reading_phrase useRow (ps : List Int) (b : Bool) : "行ごと（日付の部分の番号：{ps}、SAFE の指定：{b}）" := Tree.Use.row ps b
reading_phrase useAggregate (d : Bool) : "集約（DISTINCT の指定：{d}）" := Tree.Use.aggregate d
reading_phrase useWindow (f : Tree.Frame) (d : Bool) : "窓（範囲：{f}、DISTINCT の指定：{d}）" := Tree.Use.window f d
reading_noun frameWord : "窓の範囲の書き方" note "変換が受け付ける 3 つ: 範囲なし、区画の全体、先頭の行から現在の行まで。" := Tree.Frame
reading_phrase frameOf (b : Option (String × Tree.Bound × Tree.Bound)) : "解析器の範囲の書き方{b}に当たる、窓の範囲の書き方（受け付けなければ値なし）" := Tree.Frame.of? b
reading_noun boundWord : "解析器での窓の範囲の端" := Tree.Bound
reading_noun supportedFunctionWord : "対応表の行" note "関数 1 つと、変換が受け付けるシグネチャの一覧。" := Tree.SupportedFunction
reading_phrase supportedSignatures (f : Tree.SupportedFunction) : "{f}に載るシグネチャの一覧" := f.signatures
reading_phrase supportTableWord (u : Unit) : "{u}を渡して変換から計算した、関数ごとの対応表" := Tree.supportTable u
reading_phrase shownTypesWord (n : Nat) : "引数が{n}個のシグネチャについて、対応表が調べる型の一覧" := Tree.shownTypes n
reading_phrase exprTypes (os ts : List SqlType) (es : List Core.Expr) : "外側の列の型{os}と行の列の型{ts}のもとでの、式{es}の型の並び（どれかに型が付かなければ値なし）" := Core.Expr.types? os ts es
reading_phrase treePartOf (e : Tree.Expr) : "引数{e}が表す日付の部分の番号（日付の部分でなければ値なし）" := Tree.partOf e
reading_phrase treeScalarCallee (d : Tree.Decls) (f : Tree.Fn) : "{d}のもとで、行ごとの関数{f}を外部の処理として呼ぶときの呼び出し先（当たる契約が無ければ値なし）" := Tree.scalarCallee d f
reading_phrase treeAggCall (d : Tree.Decls) (f : Tree.Fn) (b : Bool) (es : List Core.Expr) : "{d}のもとで、引数{es}に対する集約関数{f}（DISTINCT の指定：{b}）を変換した結果" := Tree.aggCall d f b es
reading_phrase treeWinCall (d : Tree.Decls) (f : Tree.Fn) (b : Bool) (r : Option (String × Tree.Bound × Tree.Bound)) (es : List Core.Expr) :
    "{d}のもとで、引数{es}に対する窓関数{f}（範囲：{r}、DISTINCT の指定：{b}）を変換した結果" := Tree.winCall d f b r es

end Flowtract.Words
