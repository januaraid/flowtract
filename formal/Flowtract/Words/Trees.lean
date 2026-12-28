import Flowtract.Words.Core
import Flowtract.Words.Functions
import Flowtract.GoogleSql.Tree.Realized
import Flowtract.GoogleSql.Tree.Constant
import Flowtract.GoogleSql.Tree.Support
import Flowtract.GoogleSql.Core.Operands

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
reading_noun treeOpWord : "行ごとの関数の意味" note "中核の関数そのもの、そのエラーを NULL にする形、ほかの関数で定める形、結果の型と引数の数で決まる関数の組のどれか。" := Tree.Op
reading_noun treeCallForm : "名前が表す関数の 1 つ" note "結果の型と引数の数が合うときに選ばれる。" := Tree.CallForm
reading_phrase treeOpAt (t : Option SqlType) (n : Nat) (o : Tree.Op) : "{o}の、結果の型が{t}で引数が{n}個の呼び出しでの意味（合う形が無ければ値なし）" := Tree.Op.at t n o
reading_phrase treeCallFormOp (s : Bool) (x : Tree.CallForm) : "{x}を行ごとの関数の意味にしたもの（SAFE. が付いているか：{s}）" := Tree.CallForm.op s x
reading_phrase treeCalledOp (n : String) (ps : List Int) (s : Bool) (t : Option SqlType) (k : Nat) :
    "解析器での名前が{n}、日付の部分の番号が{ps}、結果の型が{t}、引数が{k}個の呼び出しの、関数の意味（SAFE. が付いているか：{s}、定めていなければ値なし）" := Tree.calledOp n ps s t k
reading_phrase treeTypedOf (f : Tree.Fn) : "{f}の、引数の型で決まる意味（型で決まる関数でなければ値なし）" := Tree.typedOf f
reading_phrase treeCalledFor (f : Tree.Fn) (ps : List Int) (t : Option SqlType) (k : Nat) :
    "{f}を、日付の部分の番号{ps}、結果の型{t}、引数{k}個で呼び出すときの意味（定めていなければ値なし）" := Tree.calledFor f ps t k
reading_phrase treeAggMk (f : Tree.Fn) (t : Tree.Ty) (as : List Tree.Expr) (d : Bool) (n : String) (h : Option String) (os : List Tree.OrderItem) (l : Option Tree.Expr) :
    "関数：{f}、型：{t}、引数：{as}、DISTINCT：{d}、NULL の扱い：{n}、HAVING：{h}、順序：{os}、上限：{l}からなる集計" := Tree.Agg.mk f t as d n h os l
reading_phrase treeExprCol (c : Tree.Col) (b : Bool) : "{c}を読む式（外側の問い合わせの列か：{b}）" := Tree.Expr.col c b
reading_phrase treeAggNames : "意味を定めた集約関数の一覧" := Tree.aggNames
reading_phrase treeAggOf (n : String) (t : SqlType) : "解析器での名前が{n}、結果の型が{t}である集約関数の意味（定めていなければ値なし）" := Tree.aggOf n t
reading_phrase treeIsAgg (n : String) : "解析器での名前が{n}の集約関数に意味を定めてあるかどうか" := Tree.isAgg n
reading_phrase treePosNames : "意味を定めた、位置で決まる窓関数の一覧" := Tree.posNames
reading_phrase treeFreshOf (n : String) : "解析器での名前が{n}である、呼び出すたびに新しい値を返す関数（定めていなければ値なし）" := Tree.freshOf n
reading_phrase treePosOf (n : String) (t : SqlType) (u : String) : "解析器での名前が{n}、結果の型が{t}、NULL の扱いが{u}である、位置で決まる窓関数の意味（定めていなければ値なし）" := Tree.posOf n t u
reading_phrase treeIsPos (n : String) : "解析器での名前が{n}の、位置で決まる窓関数に意味を定めてあるかどうか" := Tree.isPos n
reading_phrase treeDefaultNulls (s : String) : "NULL の扱いの指定{s}が、既定のものかどうか" := Tree.defaultNulls s
reading_phrase treeLazyNames : "引数をすべては評価しない関数の名前の一覧" := Tree.lazyNames
reading_phrase treeTableNames : "意味を定めたすべての関数の、解析器での名前の一覧" := Tree.tableNames
reading_phrase treeOpOf (n : String) (ps : List Int) : "解析器での名前が{n}、日付の部分の番号が{ps}である関数の意味（定めていなければ値なし）" := Tree.opOf n ps
reading_phrase treeOps : "解析器での関数名と日付の部分の番号の組から、関数の意味を引く表" := Tree.ops
reading_phrase treeTextOps : "文字列の関数の表" := Tree.textOps
reading_phrase treeTimeOps : "日付と時刻の関数の表" := Tree.timeOps
reading_phrase treeNumberOps : "数の関数の表" := Tree.numberOps
reading_phrase treeArrOps : "配列の関数の表" := Tree.arrOps
reading_phrase treeCastTable : "型変換の表" := Tree.casts
reading_phrase treeCastOf (a t : Tree.Ty) (s : Bool) : "型{a}から型{t}への変換を計算する関数（SAFE_CAST かどうか：{s}）" := Tree.castOf a t s
reading_phrase treeCastOp (s : Bool) (f : Core.Fn) : "関数{f}による変換（SAFE_CAST かどうか：{s}）" := Tree.castOp s f
reading_phrase treePartsOf (n : String) : "名前{n}の関数が取る、日付の部分の番号の並びの一覧" := Tree.partsOf n
reading_phrase treeNameReason (p : Tree.Spellings) (sql : String) (cs : List Tree.WrittenCall) (us : List (String × Option (Nat × Nat))) (c : Proto.Msg) :
    "{p}のもとで、書かれた呼び出しが{cs}、知らない種類の節が{us}である{sql}の、呼び出し{c}を、名前の書き方のために断る理由" := Tree.nameReason p sql cs us c
reading_phrase treeNameReasons (p : Tree.Spellings) (sql : String) (m : Proto.Msg) : "{p}のもとで、{sql}を解析した{m}のどれかの呼び出しを、名前の書き方か、列の順序の読み方か、引数の変換のために断る理由" := Tree.nameReasons p sql m
reading_phrase treeUnplacedCalls (p : Tree.Spellings) (m : Proto.Msg) : "{m}の呼び出しのうち、{p}で結果の列の順序が決まっていないものと、その関数の名前の一覧" := Tree.unplacedCalls p m
reading_phrase treeOrderReasons (p : Tree.Spellings) (sql : String) (m : Proto.Msg) : "{p}のもとで、{sql}を解析した{m}を、結果の列の順序に依りうるために断る理由" := Tree.orderReasons p sql m
reading_phrase treeByName (fs : List String) (n : Nat) (sql : String) : "{sql}が、{fs}の関数の呼び出し{n}個の結果を、列の名前だけで読むかどうかの判定値" := Tree.byName fs n sql
reading_phrase treeWholeRow (m c : Proto.Msg) : "{m}に、呼び出し{c}の結果の 2 つ以上の列の名前を要素に持つ構造体を作る式があるかどうかの判定値" := Tree.wholeRow m c

/-! ## Constants as they are written -/

reading_phrase constantText (d : Bool) (s : List Char) : "文字の並び{s}は、受け入れる定数の書き方である（型に日付か時刻が出てくるか：{d}）" := Tree.ConstantText d s
reading_phrase isWrittenWords (d : Bool) (s : String) : "{s}の全体が、受け入れる定数の書き方かどうか（型に日付か時刻が出てくるか：{d}）" := Tree.isWritten d s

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
reading_phrase treeScanGrouping (h : Tree.Head) (s : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg))
    (gs : List Tree.GroupingSet) (cs : List (Tree.Col × Tree.Col)) (b : Tree.Scan) :
    "{h}を渡す、{s}の行のキー{ks}のグループ化の集合{gs}ごとの集計{as}（GROUPING の列：{cs}、同じ表を集合ごとの集計の和で書いた走査：{b}）" := Tree.Scan.grouping h s ks as gs cs b
reading_phrase treeScanKeyed (h : Tree.Head) (s b : Tree.Scan) :
    "{h}を渡す、{s}（同じ表を、ほかの形で書いた走査：{b}）"
  note "ほかの形は、組を表す文字列をキーにしたものか、過去の時点の内容を、別の名前のテーブルとして読むもの。意味を与えて変換するのは、この形のほうである。" := Tree.Scan.keyed h s b
reading_noun treeGroupingSetWord : "グループ化の集合の指定" note "GROUPING SETS・ROLLUP・CUBE の 1 項目。" := Tree.GroupingSet
reading_noun treeHeadWord : "走査が渡す列" note "列の一覧と、行の順序に意味があるかどうか、SQL での書き方の注記。" := Tree.Head
reading_phrase treeHeadAll (h : Tree.Head) : "{h}の列の全体" := h.all
reading_phrase treeHeadCols (h : Tree.Head) : "{h}の意味の定まった列" := h.cols
reading_phrase treeHeadOrdered (h : Tree.Head) : "{h}の行の順序の有無" := h.ordered
reading_phrase treeHeadNotes (h : Tree.Head) : "{h}の書き方の注記" := h.notes
reading_phrase treeHeadMk (cs : List Tree.Col) (a : Bool) (ns : List String) : "列：{cs}、順序の有無：{a}、書き方の注記：{ns}からなる、渡す列の宣言" := Tree.Head.mk cs a ns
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
reading_phrase signatureInSql (s : Tree.Signature) : "{s}での呼び出しを、GoogleSQL の文に書けるかどうか"
  note "項の無い AND、引数が 3 つの IFNULL のように、変換は意味を与えるが、解析器が答えない呼び方では偽。" := s.inSql
reading_phrase useRow (ps : List Int) (b : Bool) : "行ごと（日付の部分の番号：{ps}、SAFE の指定：{b}）" := Tree.Use.row ps b
reading_noun useFresh : "行ごとに新しい値を返す呼び出し" := Tree.Use.fresh
reading_phrase useAggregate (d : Bool) : "集約（DISTINCT の指定：{d}）" := Tree.Use.aggregate d
reading_phrase useWindow (f d : Bool) : "窓（範囲を取るか：{f}、DISTINCT の指定：{d}）" := Tree.Use.window f d
reading_phrase treeFrameConv (is : List Tree.OrderItem) (b : Option (String × Tree.Bound × Tree.Bound)) : "順序{is}のもとで、解析器の範囲の書き方{b}を窓の範囲に変換した結果" := Tree.frameConv is b
reading_phrase treeWindowFrame (is : List Tree.OrderItem) (b : String × Tree.Bound × Tree.Bound) : "順序{is}のもとで、書き方{b}が表す窓の範囲（意味を持たなければ値なし）" := Tree.windowFrame is b
reading_phrase treeInFrame (o : Tree.Asn) (is : List Tree.OrderItem) (p : List Tree.Asn) (f : Core.Frame) (i j : Nat) :
    "外側の行{o}と順序{is}のもとで、並んだ区画{p}の{i}番目の行の範囲{f}に、{j}番目の行が入る" note "番号は 0 から数える。" := Tree.InFrame o is p f i j
reading_phrase treePrecedes (o : Tree.Asn) (is : List Tree.OrderItem) (p : List Tree.Asn) (i j : Nat) :
    "外側の行{o}と順序{is}のもとで、並んだ区画{p}の{i}番目の行は、{j}番目の行より必ず前に来る" note "番号は 0 から数える。" := Tree.Precedes o is p i j
reading_phrase treeReadRows (f : Tree.Fn) (w : Nat) (d : Bool) (n : String) (h : Option String) (os : List Tree.OrderItem) (l : Option Tree.Expr) (rows used : List (List Value)) :
    "集約関数{f}は、{w}列の行{rows}から{used}を読む（DISTINCT：{d}、NULL の扱い：{n}、HAVING：{h}、順序：{os}、上限：{l}）" := Tree.ReadRows f w d n h os l rows used
reading_phrase treeSpotAt (o : Tree.Asn) (is : List Tree.OrderItem) (p : List Tree.Asn) (vs : List (List Value)) (f : Option Core.Frame) (i : Nat) (s : Core.Spot) :
    "外側の行{o}と順序{is}のもとで、並んだ区画{p}の{i}番目の行の場所は{s}である（引数の値：{vs}、範囲：{f}）" note "番号は 0 から数える。" := Tree.SpotAt o is p vs f i s
reading_noun boundWord : "解析器での窓の範囲の端" := Tree.Bound
reading_noun supportedFunctionWord : "対応表の行" note "関数 1 つと、変換が受け付け、SQL に書けるシグネチャの一覧。" := Tree.SupportedFunction
reading_phrase supportedSignatures (f : Tree.SupportedFunction) : "{f}に載るシグネチャの一覧" := f.signatures
reading_phrase supportTableWord (u : Unit) : "{u}を渡して変換から計算した、関数ごとの対応表" := Tree.supportTable u
reading_phrase shownTypesWord (n : Nat) : "引数が{n}個のシグネチャについて、対応表が調べる型の一覧" := Tree.shownTypes n
reading_phrase exprTypes (os ts : List SqlType) (es : List Core.Expr) : "外側の列の型{os}と行の列の型{ts}のもとでの、式{es}の型の並び（どれかに型が付かなければ値なし）" := Core.Expr.types? os ts es
reading_phrase treePartOfFn : "引数が表す日付の部分の番号（日付の部分でなければ値なし）を求める関数" := Tree.partOf
reading_phrase treePartOf (e : Tree.Expr) : "引数{e}が表す日付の部分の番号（日付の部分でなければ値なし）" := Tree.partOf e
reading_phrase treeScalarCallee (d : Tree.Decls) (f : Tree.Fn) : "{d}のもとで、行ごとの関数{f}を外部の処理として呼ぶときの呼び出し先（当たる契約が無ければ値なし）" := Tree.scalarCallee d f
reading_phrase treeAggCall (d : Tree.Decls) (f : Tree.Fn) (t : Tree.Ty) (b : Bool) (m : Option Core.AggMods) (es : List Core.Expr) :
    "{d}のもとで、引数{es}に対する集約関数{f}（結果の型：{t}、DISTINCT の指定：{b}、ほかの指定：{m}）を変換した結果" := Tree.aggCall d f t b m es
reading_phrase treeWinCall (d : Tree.Decls) (f : Tree.Fn) (t : Tree.Ty) (b : Bool) (n : String) (is : List Tree.OrderItem) (r : Option (String × Tree.Bound × Tree.Bound)) (es : List Core.Expr)
    (os : List (Core.Expr × Dir)) :
    "{d}のもとで、引数{es}に対する窓関数{f}（結果の型：{t}、範囲：{r}、DISTINCT の指定：{b}、NULL の扱い：{n}、元の順序：{is}、変換した順序：{os}）を変換した結果" := Tree.winCall d f t b n is r es os

/-! ## The parts of a call -/

reading_phrase treeFnName (f : Tree.Fn) : "{f}の、解析器での名前" := f.name
reading_phrase treeFnSafe (f : Tree.Fn) : "{f}への SAFE の指定の有無" := f.safe
reading_noun treeSigWord : "解析器のシグネチャ" note "引数と結果の型、関数の登録の中での番号。解析器が選んだもの。" := Tree.Sig
reading_phrase treeFnSig (f : Tree.Fn) : "{f}について解析器が選んだシグネチャ" := f.sig
reading_phrase treeSigContext (s : Tree.Sig) : "{s}の登録番号" := s.context
reading_phrase treeSigArgs (s : Tree.Sig) : "{s}にある引数の記録" := s.args
reading_phrase treeSigRet (s : Tree.Sig) : "{s}にある結果の記録" := s.ret
reading_phrase treeSigOptions (s : Tree.Sig) : "{s}に付いた制約の記録（付いていなければ値なし）" := s.options
reading_noun treeSigArgWord : "シグネチャの引数の記録" := Tree.SigArg
reading_phrase treeSigArgKind (a : Tree.SigArg) : "{a}にある種類" := a.kind
reading_phrase treeSigArgType (a : Tree.SigArg) : "{a}にある型（書かれていなければ値なし）" := a.type
reading_phrase treeSigArgCount (a : Tree.SigArg) : "{a}にある、実際に現れた個数" := a.count
reading_phrase treeSigArgOptions (a : Tree.SigArg) : "{a}に付いた制約（付いていなければ値なし）" := a.options
reading_phrase treeSigArgMk (k : String) (t : Option Tree.Ty) (n : Int) (o : Option Tree.Kept) : "種類：{k}、型：{t}、個数：{n}、制約：{o}からなる引数の記録" := Tree.SigArg.mk k t n o
reading_phrase treeSigMk (as : List Tree.SigArg) (r : Tree.SigArg) (n : Int) (o : Option Tree.Kept) : "引数：{as}、結果：{r}、登録番号：{n}、制約：{o}からなる解析器のシグネチャ" := Tree.Sig.mk as r n o
reading_phrase treeFnMk (n : String) (s : Tree.Sig) (b : Bool) : "名前：{n}、シグネチャ：{s}、SAFE の指定：{b}からなる解析器の関数" := Tree.Fn.mk n s b
reading_noun treeExprWord : "解析木の式" := Tree.Expr
reading_phrase treeExprCall (f : Tree.Fn) (t : Tree.Ty) (as : List Tree.Expr) : "引数{as}についての{f}の呼び出し（解析器の答えた型：{t}）" := Tree.Expr.call f t as
reading_phrase treeExprWith (t : Tree.Ty) (vs : List (Tree.Col × Tree.Expr)) (a b : Tree.Expr) :
    "変数{vs}を順に計算してから{a}を計算する WITH 式（型：{t}、同じ値を変数なしか副問い合わせで書いた式：{b}）" := Tree.Expr.withExpr t vs a b
reading_phrase treeExprLit (t : Tree.Ty) (l : Tree.Lit) (b : Bool) (n : Int) : "型{t}の定数{l}（型の明示：{b}、浮動小数点数の番号：{n}）" := Tree.Expr.lit t l b n
reading_phrase treeExprSubquery (t : Tree.Ty) (k : String) (ps : List (Tree.Col × Bool)) (i : Option Tree.Expr) (q : Tree.Scan) :
    "種別{k}の副問い合わせ{q}（型：{t}、外側から渡す列：{ps}、左辺：{i}）" := Tree.Expr.subquery t k ps i q
reading_phrase treeLitBool (b : Bool) : "BOOL の定数{b}" := Tree.Lit.bool b
reading_phrase treeLitInt (i : Int) : "整数の定数{i}" := Tree.Lit.int i
reading_phrase treeLitEnum (n : Int) : "番号{n}の選択肢の定数" note "日付の部分（DAY、MONTH など）の指定に使われる。" := Tree.Lit.enum n
reading_phrase treeExprEv (M : Tree.Meaning) (x : Tree.Ctx) (o r : Tree.Asn) (e : Tree.Expr) (v : Except Core.Err Value) :
    "{M}と{x}のもとで、外側の行{o}と行{r}の上の解析木の式{e}の評価として、{v}が許される" := Tree.Expr.Ev M x o r e v
reading_noun treeSlotsWord : "行の各位置の列" note "行の位置ごとの、解析器の列。どの列でもない位置は値なしになる。" := Tree.Slots
reading_noun treeHoistWord : "式の外で先に行う計算" note "式の中の副問い合わせか外部の呼び出しを、式より下の演算にしたもの。" := Tree.Hoist
reading_phrase treeExprConv (d : Tree.Decls) (w : Tree.Withs) (o : Tree.Outer) (c : Tree.Slots) (e : Tree.Expr) :
    "{d}、{w}、{o}のもとで、行の位置{c}についての解析木の式{e}を変換した結果" := Tree.Expr.conv d w o c e
reading_phrase treeExprsConv (d : Tree.Decls) (w : Tree.Withs) (o : Tree.Outer) (c : Tree.Slots) (es : List Tree.Expr) :
    "{d}、{w}、{o}のもとで、行の位置{c}についての解析木の式の並び{es}を変換した結果" := Tree.Exprs.conv d w o c es

/-! ## The types of aggregate and window functions -/

reading_noun aggFnWord : "集計関数" := AggFn
reading_noun winFnWord : "ウィンドウ関数" := WinFn
reading_phrase aggFnType (d : Core.Decls) (f : AggFn) (ts : List SqlType) : "{d}のもとで、引数の型が{ts}であるときの集計関数{f}の結果の型（受け付けない組なら値なし）" := f.type? d ts
reading_phrase winFnType (d : Core.Decls) (f : WinFn) (ts : List SqlType) : "{d}のもとで、引数の型が{ts}であるときのウィンドウ関数{f}の結果の型（受け付けない組なら値なし）" := f.type? d ts
reading_phrase aggCountStar : "行数（COUNT(*)）" := AggFn.countStar
reading_phrase aggCount : "NULL を除いた件数（COUNT）" := AggFn.count
reading_phrase aggCountDistinct : "重複を除いた件数（COUNT DISTINCT）" := AggFn.countDistinct
reading_phrase aggMin : "最小値（MIN）" := AggFn.min
reading_phrase aggMax : "最大値（MAX）" := AggFn.max
reading_phrase aggAnyValue : "どれか 1 つの値（ANY_VALUE）" := AggFn.anyValue
reading_phrase aggArrayAgg : "値を集めた配列（ARRAY_AGG）" := AggFn.arrayAgg
reading_phrase aggArrayAggBy (l : Option Nat) (ds : List Dir) : "向き{ds}で並べ、上限{l}まで集めた配列（ARRAY_AGG）" := AggFn.arrayAggBy l ds
reading_phrase aggStringAgg (s : String) (l : Option Nat) (ds : List Dir) : "向き{ds}で並べ、上限{l}まで、区切り{s}でつないだ文字列（STRING_AGG）" := AggFn.stringAgg s l ds
reading_phrase aggExt (f : Callee) (c : Row) : "定数{c}を渡す外部の集計{f}" := AggFn.ext f c
reading_phrase winRowNumber : "行番号（ROW_NUMBER）" := WinFn.rowNumber
reading_phrase winLag : "1 つ前の行の値（LAG）" := WinFn.lag
reading_phrase winLead : "1 つ後の行の値（LEAD）" := WinFn.lead
reading_phrase winSumRows : "先頭の行から現在の行までの合計（SUM）" := WinFn.sumRows
reading_phrase winExt (f : Callee) (c : Row) : "定数{c}を渡す外部のウィンドウ関数{f}" := WinFn.ext f c
reading_phrase typeGroupable (t : SqlType) : "{t}がまとめのキーにできる型かどうか" := t.groupable
reading_phrase valueIsNaN (v : Value) : "{v}が NaN かどうか" := v.isNaN
reading_phrase typeKeyed (t : SqlType) : "{t}の値を、値そのもので組に分けられるかどうか" := t.keyed
reading_phrase typeCanGroup (t : SqlType) : "{t}の値を GROUP BY と SELECT DISTINCT でまとめられるかどうか" note "JSON と GEOGRAPHY、それらを含む配列と STRUCT のほかの、すべての型。" := t.canGroup
reading_phrase valueGroupText (v : Value) : "{v}の入る組を表す文字列" note "GROUP BY で同じ組に入る値どうしだけが、同じ文字列を持つ。" := v.groupText
reading_phrase datumSameGroup (a b : Value) : "{a}と{b}が GROUP BY で同じ組に入るかどうか" := Datum.sameGroupOpt a b
reading_phrase valueStandard (v : Value) : "{v}と等しい値を代表する値" note "NaN どうし、0 と -0、長さの等しい INTERVAL どうしは、同じ代表を持つ。配列は要素ごと、STRUCT は欄ごと。" := v.standard
reading_phrase rowStandard (r : Row) : "行{r}の各列を、等しい値を代表する値にした行" := Row.standard r
reading_phrase rowsDistinct (rs : List Row) : "行{rs}から、等しい行を 1 つずつにした並び" := distinctRows rs
reading_phrase treeRespectsNulls (f : Tree.Fn) : "{f}に RESPECT NULLS と書いてよいかどうか" note "書いてよいのは、NULL を除かずに渡す ARRAY_AGG と APPROX_QUANTILES。" := f.respectsNulls
reading_phrase treeNullsRead (f : Tree.Fn) (n : String) (l : Option Tree.Expr) : "書き方{n}と上限{l}のある{f}の呼び出しでの、NULL の扱い" := Tree.nullsRead f n l
reading_phrase typeIsArray (t : SqlType) : "{t}が配列の型かどうか" := t.isArray
reading_phrase declsContract (d : Core.Decls) (f : Callee) : "{d}での{f}の契約（登録がなければ値なし）" := d.contract? f

/-! ## The failing call of a counterexample -/

reading_phrase errArgument : "関数が結果を持たない引数だというエラー"
  note "日付でない文字列の DATE への変換、負の長さなど。" := Err.argument
reading_phrase errManyRows : "値を 1 つ返す副問い合わせの行が複数あるというエラー" := Err.manyRows
reading_phrase exprAt (e : Core.Expr) (is : List Nat) : "{e}の中の、位置{is}にある式（その位置が存在しなければ値なし）" := e.at is
reading_phrase exprCalled (e : Core.Expr) : "{e}が呼び出す関数とオペランド（関数の呼び出しでなければ値なし）" := Core.Expr.called e
reading_phrase exprUsesAny (p : Core.Fn → Bool) (es : List Core.Expr) : "{es}のどれかが、条件{p}に合う関数を呼び出すかどうか" := Core.Expr.usesAny p es
reading_phrase fnReadsClock (f : Core.Fn) : "{f}の値が、実行が始まる時刻で決まるかどうか" := f.readsClock
reading_phrase fnIsOpen (f : Core.Fn) : "{f}の値を定めきっていないかどうか" := f.isOpen
reading_phrase exprValuesOn (env : Core.Env) (o c : Cells) (es : List Core.Expr) : "{env}のもとで、外側の列：{o}と行の列：{c}の上での、オペランド{es}の値の並び（どれかの値が決まらなければ値なし）" := Core.Expr.valuesOn env o c es
reading_phrase exprEvalList (env : Core.Env) (o c : Cells) (es : List Core.Expr) : "{env}のもとで、外側の列：{o}と行の列：{c}について式の並び{es}を順に評価した結果" := Core.Expr.evalList env o c es
reading_phrase relSource (q : Rel) : "{q}の式を評価する行の元のテーブル（1 つのテーブルの行でなければ値なし）" := Rel.source q
reading_phrase rowFull (r : Row) : "どの列も値が決まった行としての{r}" := Row.full r
reading_phrase causeAtRow (c : Core.Cause) : "{c}を起こす行" := c.row
reading_phrase causeAtSub (c : Core.Cause) : "{c}を起こす式の中の位置" := c.sub
reading_phrase optionFilterWords {α : Type} (p : α → Bool) (o : Option α) : "{o}の値のうち、{p}の結果が真のもの（該当しなければ値なし）" := Option.filter p o

end Flowtract.Words
