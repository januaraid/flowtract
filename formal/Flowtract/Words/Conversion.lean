import Flowtract.Words.EngineArtifact
import Flowtract.Translate.Faithful

/-!
# Flowtract.Words.Conversion — words for the value model and for the way from the SQL to it

What the definitions are called that the requirements of the conversion name: the evaluation of a
plan (`Flowtract.GoogleSql.Core`), the reading and the meaning of the analyzer's tree
(`Flowtract.GoogleSql.Tree`), the contracts, and the result of the translation
(`Flowtract.Translate`). Each entry was written after reading its definition, as in
`Flowtract.Words.Engine`.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

/-! ## The evaluation of a plan -/

reading_noun relWord : "実行計画"
  note "形式モデルでの問い合わせ。テーブルの走査、絞り込み、列の計算、結合、集計、ウィンドウ関数、外部の処理の呼び出しなどを組み合わせた木。" := Rel
reading_noun coreExprWord : "行の上の式"
  note "定数、列の参照、関数の適用、条件式などからなる、1 行について値を求める式。" := Core.Expr
reading_noun worldWord : "ノードの実行の世界"
  note "1 つのノードの実行で、入力テーブル以外に結果を左右するもの。実行日と、外部の処理の答え。" := World
reading_noun coreEnvWord : "実行日の情報"
  note "CURRENT_DATE の値。DATE の範囲に入っている。" := Core.Env
reading_noun choiceWord : "実行の選択"
  note "SQL が決めていないこと（同じ順位の行の並びや、不要になった計算をするかどうか）を、計画の場所ごとに 1 つに決めたもの。" := Choice
reading_noun siteWord : "計画の中の場所"
  note "ノードの名前と、計画の木の根からの道。" := Site
reading_noun cellsWord : "評価済みの列の並び"
  note "行の各列の、評価した結果。値のこともエラーのこともある。" := Cells
reading_noun errWord : "実行時エラーの種類"
  note "桁あふれ、ゼロ除算、範囲外の値、1 行であるべき副問い合わせの 2 行以上、配列の NULL 要素、外部の処理の失敗、実行環境の容量の超過など。" := Core.Err
reading_noun argsWord : "外部の処理への引数" := Core.Args
reading_noun calleeWord : "外部の処理の呼び出し先"
  note "関数の名前と、モデルを受け取る関数ではモデルの名前。" := Callee
reading_phrase calleeFn (c : Callee) : "{c}の関数の名前" := c.fn
reading_phrase calleeModel (c : Callee) : "{c}のモデルの名前（モデルを受け取る関数だけが持つ）" := c.model
reading_phrase calleeMk (f : String) (m : Option String) : "関数：{f}とモデル：{m}からなる呼び出し先" := Callee.mk f m
reading_noun contractWord : "外部の処理の契約"
  note "呼び出し先、引数と結果の型、結果の行数、同じ入力に同じ結果を返すかどうか、結果についての約束からなる。書いていない性質は使えない。" := Core.Contract
reading_phrase contractCallee (c : Core.Contract) : "{c}の相手" := c.callee
reading_phrase contractTypedArgs (c : Core.Contract) (a : Core.Args) : "{a}は、{c}が定める型と行数に合う" := c.TypedArgs a
reading_noun coreDeclsWord : "表と契約の宣言"
  note "入力テーブルごとの列の型と、外部の処理の契約の並び。証明の対象が仮定してよいのは、ここにあるものだけである。" := Core.Decls
reading_phrase declsContracts (d : Core.Decls) : "{d}の契約の並び" := d.contracts
reading_phrase declsFits (d : Core.Decls) (db : Database) : "{db}の各テーブルは、{d}にある列の型に合う" := d.Fits db
reading_phrase exprEval (env : Core.Env) (o c : Cells) (e : Core.Expr) :
    "{env}のもとで、外側の列：{o}と行の列：{c}について{e}を評価した結果" := e.eval env o c
reading_phrase exprType (os ts : List SqlType) (e : Core.Expr) :
    "外側の列の型：{os}と行の列の型：{ts}のもとでの{e}の型（型が付かなければ値なし）" := e.type? os ts
reading_phrase edenTyped (d : EDen) (t : SqlType) : "式の評価の結果{d}の値は、NULL か型{t}の値である" := d.Typed t
reading_phrase cellsTyped (c : Cells) (ts : List SqlType) : "{c}の各列の値は、{ts}の同じ位置の型に合う" := CellsTyped c ts
reading_phrase rowTyped (r : Row) (ts : List SqlType) : "{r}の列の数と型は、{ts}に合う" := r.Typed ts
reading_phrase relType (d : Core.Decls) (os : List SqlType) (q : Rel) :
    "{d}と外側の列の型：{os}のもとでの{q}の出力の列の型（型が付かなければ値なし）" := q.type? d os
reading_phrase relDen (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (out : Cells) :
    "{w}と{db}のもとで、{ch}に従い、{s}にある{q}を外側の列：{out}について評価した結果" := q.den w db ch s out
reading_phrase denErrs (d : Den) : "{d}が許すエラーの一覧" := d.errs
reading_phrase relAnswer (ts : List SqlType) (w : World) (db : Database) (ch : Choice) (node : String) (q : Rel) :
    "{w}と{db}のもとで、{ch}に従い、ノード{node}の{q}を実行して型{ts}の列に書いた結果" := q.answer ts w db ch node
reading_phrase runRows (r : Core.Run) : "{r}の行の一覧" := r.rows
reading_phrase choiceSame (a b : Choice) : "{a}と{b}は、行の並べ方が同じである"
  note "違ってよいのは、最後の結果に要らない計算を、するかどうかだけである。" := a.Same b
reading_phrase relFault (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (out : Cells) :
    "{w}と{db}のもとで、{ch}に従って{s}にある{q}を外側の列：{out}について評価すると、早めの計算も含めて、エラーになる計算がある"
  note "条件で落とす行の上の式や、結合・集計・副問い合わせの中の式を、条件より先に計算したときに起こるエラーを含む。" := q.Fault w db ch s out
reading_phrase worldConforms (w : World) (cs : List Core.Contract) : "{w}での外部の処理の答えは、どれも契約{cs}が許すものである" := w.Conforms cs
reading_phrase runWorldConforms (w : RunWorld) (cs : List Core.Contract) :
    "{w}での外部の処理の答えは、どのノードでも契約{cs}が許すものである" := w.Conforms cs
reading_phrase runWorldAt (w : RunWorld) (n : String) : "{w}のうち、ノード{n}の実行についての部分" := w.at n
reading_phrase runWorldDay (w : RunWorld) : "{w}でのノードごとの実行日" := w.day
reading_phrase runWorldExt (w : RunWorld) (s : Site) (f : Callee) (a : Core.Args) :
    "{w}で、{s}からの{f}の{a}についての呼び出しへの答え" := w.ext s f a
reading_phrase runWorldVaries (w w' : RunWorld) : "{w'}は、{w}の外部の処理の答えを、同じノードの中の呼び出しの間で入れ替えたものである"
  note "実行日は同じである。どの呼び出しにどの答えが返るかは、SQL の実行のしかたで変わりうる。" := w.Varies w'

/-! ## The closure of a pipeline -/

reading_noun coreClosureWord : "形式モデルの閉包"
  note "ノードを依存の順に並べたもの。各ノードは、名前と、テーブルかビューとしての実行計画と、出力の列の型を持つ。" := Core.Closure
reading_noun sizeKindWord : "実行環境の容量の種類"
  note "件数（COUNT）、行番号（ROW_NUMBER など）、長さのどれか。INT64 に収まることが前提になる。" := SizeKind
reading_phrase closureSizes (c : Core.Closure) (t : String) : "{c}の対象{t}の計算に要る、実行環境の容量の種類の一覧" := c.sizes t
reading_phrase closureWellTyped (d : Core.Decls) (c : Core.Closure) : "{c}は、{d}のもとで型が付く"
  note "名前が互いに異なり、読むものが先にあるか宣言されていて、どの計画にも、書かれた列の型が付くこと。" := Core.Closure.WellTyped d c
reading_phrase closureHolds (w : RunWorld) (c : Core.Closure) (t : String) (db : Database) (post : Table → Prop) :
    "{w}と{db}のもとで{c}を実行すると、どの許される実行もエラーを起こさず、対象{t}の内容は条件{post}を満たす"
  := Core.Closure.Holds w c t db post

/-! ## The analyzer's answer -/

reading_noun treeStmtWord : "解析木"
  note "SQL 解析器の答えから読んだ文。走査と式の木と、出力する列（名前と識別番号）の並び。" := Tree.Stmt
reading_noun treeColWord : "解析木の列"
  note "解析器が付けた識別番号と、型。" := Tree.Col
reading_phrase treeColType (c : Tree.Col) : "{c}の、解析器での型" := c.type
reading_phrase treeStmtOutput (s : Tree.Stmt) : "{s}が出力する列の並び" := s.output
reading_noun treeEnvWord : "解析木の読み取りの設定"
  note "受け付ける関数とシグネチャ、受け付ける型、契約の相手の名前の書き方。" := Tree.Env
reading_phrase treeEnvSpelling (e : Tree.Env) : "{e}にある、契約の相手の名前の書き方" := e.spelling
reading_phrase treeRead (e : Tree.Env) (sql : String) (m : Proto.Msg) :
    "{e}のもとで、SQL：{sql}についての解析器の答え{m}を読んだ結果（解析木か、断る理由）" := Tree.read e sql m
reading_phrase treeEraseMsg (m : Proto.Msg) : "{m}から、既定値と同じ値の項目を除いたもの" := Tree.eraseMsg m
reading_phrase treeUnplaced (m : Proto.Msg) : "{m}から、SQL の中での場所の情報を除いたもの" := Tree.unplaced m
reading_phrase treeWrite (e : Tree.Env) (s : Tree.Stmt) : "{e}のもとで、{s}を解析器の答えの形に書き戻したもの" := (Tree.answerRule e).write s
reading_phrase treeLiterals (m : Proto.Msg) : "{m}の中の定数の一覧（どの深さにあるものも含む）" := Tree.literals m
reading_phrase treePermitted (sql : String) (l : Proto.Msg) : "{l}は、SQL：{sql}の中で、受け付ける形に書かれた定数である"
  note "SQL の中のその場所の文字が、受け付ける書き方の一覧にある。場所を持たない定数は、解析器が補ったもので、日付や時刻を含まないものに限る。"
  := Tree.PermittedConstant sql l
reading_phrase treeCalls (m : Proto.Msg) : "{m}の中の関数の呼び出しの一覧（どの深さにあるものも含む）" := Tree.callsOf m
reading_noun treeSpellingsWord : "契約の相手の名前の書き方の一覧" := Tree.Spellings
reading_phrase treeNamed (p : Tree.Spellings) (sql : String) (c : Proto.Msg) :
    "{c}が契約の相手の呼び出しなら、SQL：{sql}の中のその場所には、{p}にある書き方の名前がある" := Tree.Named p sql c
reading_noun treeDeclsWord : "解析木の宣言"
  note "読めるテーブルの列の配置と、契約の相手として登録した関数とモデル。" := Tree.Decls
reading_phrase treeDeclsExterns (d : Tree.Decls) : "{d}に登録された外部の関数の一覧" := d.externs
reading_phrase treeDeclsEnv (d : Tree.Decls) : "{d}から決まる読み取りの設定" := d.env
reading_phrase treeDeclsExtern (d : Tree.Decls) (n : String) (k : Int) (m : Option String) :
    "{d}で、解析器が名前{n}と文脈番号{k}で答え、モデルが{m}である呼び出しの契約（無ければ値なし）" := d.extern? n k m
reading_noun externWord : "登録した外部の関数" := Tree.Extern
reading_phrase externName (e : Tree.Extern) : "{e}の、解析器の答えでの名前" := e.name
reading_noun meaningWord : "解析木の意味"
  note "解析木の文が、読むテーブルの内容ごとに許す結果を定めたもの。" := Tree.Meaning
reading_phrase meaningOf (d : Tree.Decls) (w : World) (n : String) : "{d}と{w}のもとでの、ノード{n}の解析木の意味" := Tree.meaning d w n
reading_noun treeTablesWord : "解析木が読むテーブルの内容" := Tree.Tables
reading_noun treeNodeWord : "解析木のノード"
  note "名前、テーブルかビューかの別、解析木。" := Tree.Node
reading_phrase treeRuns (T : Tree.Tables) (M : String → Tree.Meaning) (ns : List Tree.Node) (t : String) (r : Except Core.Err (List (List Value))) :
    "{T}のもとで{ns}を順に、ノードごとの解析木の意味{M}で実行すると、対象{t}の結果として{r}が許される" := Tree.Pipeline.Ev T M ns t r
reading_phrase treeConv (d : Tree.Decls) (ns : List Tree.Node) (t : String) :
    "{d}のもとで、対象が{t}の{ns}を形式モデルへ変換した結果（閉包か、断る理由）" := Tree.Pipeline.conv d ns t
reading_phrase treeSqlType (t : Tree.Ty) : "解析器の型{t}に当たる、値のモデルの型（無ければ断る理由）" := Tree.sqlType t
reading_phrase treeTablesOk (d : Tree.Decls) (T : Tree.Tables) (s : Core.Source) :
    "{d}にある各テーブルで、{T}の側の行と、形式モデルが読む{s}の側の行は、値を持つ列で一致する" := Tree.TablesOk d T s
reading_noun sourceWord : "テーブルの読み方" := Core.Source

/-! ## Contracts read from the project -/

reading_noun contractDeclWord : "読み取った契約"
  note "プロジェクトの契約の定数から読んだ、契約 1 つのデータの部分。結果についての約束は、定数にある Lean の命題のままで、ここには無い。" := Translate.ContractDecl
reading_phrase contractDeclCallee (c : Translate.ContractDecl) : "{c}の呼び出し先" := c.callee
reading_phrase contractDeclContract (c : Translate.ContractDecl) : "{c}のデータだけを持ち、結果について何も約束しない契約" := c.contract
reading_noun registrationWord : "解析器への登録"
  note "契約の相手の関数 1 つを解析器に登録する内容。関数の名前、登録する場所、文脈番号。" := Translate.Registration
reading_phrase registrationFn (r : Translate.Registration) : "{r}で登録する関数の名前" := r.fn
reading_phrase registrationContext (r : Translate.Registration) : "{r}の文脈番号" := r.context
reading_phrase registrationAnswered (r : Translate.Registration) : "{r}の関数を、解析器が答えの中で呼ぶ名前" := r.answered
reading_phrase registrationsOf (cs : List Translate.ContractDecl) : "契約：{cs}から作る、解析器への登録の一覧" := Translate.registrations cs
reading_phrase externsOf (cs : List Translate.ContractDecl) : "契約：{cs}から作る、外部の関数の一覧" := Translate.externs cs
reading_phrase contractsOfInput (sha : ByteArray → String) (i : Translate.StepInput) :
    "{i}にある契約の定数を読んだ結果（SHA-256 は{sha}で求める）" := Translate.contractsOf sha i
reading_phrase isExternalOf (cs : List Translate.ContractDecl) (n : String) : "{n}が、契約：{cs}のどれかの関数かモデルの名前かどうかの判定値" := Translate.isExternal cs n

/-! ## The result of the translation -/

reading_noun stepInputWord : "変換の入力"
  note "コマンドラインの指定、成果物、宣言されたスキーマと契約、解析器の識別、これまでの解析器の答え。" := Translate.StepInput
reading_noun deliveredWord : "変換の結果"
  note "依存の順に並んだノードの形式モデル、入力テーブルの宣言、使う契約、順序だけの依存、来歴。" := Translate.Delivered
reading_noun coreNodeWord : "変換済みのノード"
  note "名前、テーブルかビューかの別、実行計画、出力の列の名前と型、読むテーブル、呼ぶ外部の処理、もとの解析木。" := Translate.CoreNode
reading_phrase coreNodeName (n : Translate.CoreNode) : "{n}のもとの名前" := n.name
reading_phrase coreNodeView (n : Translate.CoreNode) : "{n}がビューかどうか" := n.view
reading_phrase coreNodeColumns (n : Translate.CoreNode) : "{n}の出力の列（名前と型の組）" := n.columns
reading_phrase coreNodeReads (n : Translate.CoreNode) : "{n}が読むテーブルの名前の一覧" := n.reads
reading_phrase coreNodeCalls (n : Translate.CoreNode) : "{n}が呼ぶ外部の処理の一覧" := n.calls
reading_phrase coreNodeStmt (n : Translate.CoreNode) : "{n}のもとの解析木" := n.stmt
reading_phrase deliveredTarget (d : Translate.Delivered) : "{d}の対象テーブルの名前" := d.target
reading_phrase deliveredNodes (d : Translate.Delivered) : "{d}のノードの並び" := d.nodes
reading_phrase deliveredInputs (d : Translate.Delivered) : "{d}が読む外部の入力テーブルの宣言" := d.inputs
reading_phrase deliveredContracts (d : Translate.Delivered) : "{d}で使う契約の一覧" := d.contracts
reading_phrase deliveredUnused (d : Translate.Delivered) : "{d}で使わない契約の一覧"
  note "プロジェクトにはあるが、閉包のどのノードも相手を呼んでいない契約。" := d.unusedContracts
reading_phrase deliveredClosure (d : Translate.Delivered) : "{d}の形式モデル" := d.closure
reading_phrase deliveredDecls (d : Translate.Delivered) (all : List Core.Contract) :
    "{d}の入力テーブルの列の型と、契約の定数{all}のうち使うものとからなる宣言" := d.decls all
reading_phrase deliveredPremises (d : Translate.Delivered) : "{d}について Flowtract が加える、実行環境の容量の前提の一覧"
  note "容量の種類と、そのもとになったノードの名前の組。" := d.premises
reading_phrase deliveredChecked (d : Translate.Delivered) : "{d}は、変換が自分の結果について行う検査に通る"
  note "形式モデルに型が付き、対象が閉包のノードであり、対象がビューなら閉包にテーブルのノードが無く、契約の相手が互いに異なる。" := d.Checked
reading_phrase deliveredContractsOk (d : Translate.Delivered) (all : List Core.Contract) :
    "{d}で使う契約のデータは、プロジェクトの契約の定数{all}にあるものと同じである" := d.ContractsOk all
reading_phrase deliveredTreeDecls (d : Translate.Delivered) (cs : List Translate.ContractDecl) :
    "{d}のテーブルと契約：{cs}から決まる、解析木の宣言" := d.treeDecls cs
reading_phrase deliveredTrees (d : Translate.Delivered) : "{d}の各ノードの解析木の並び" := d.trees
reading_phrase treeDeclsOf (ts : List Schema.Table) (cs : List Translate.ContractDecl) :
    "入力テーブル：{ts}と契約：{cs}から決まる、解析木の宣言" := Translate.treeDecls ts cs
reading_phrase stepDone (f : Cli.Format) (toFile : Bool) (d : Translate.Delivered) :
    "{d}を渡して終わる答え（出力の形式は{f}、ファイルへ書くかどうかは{toFile}）" := Translate.StepOutput.done f toFile d
reading_phrase stepStopped (c : Cli.Outcome) (t : String) : "結果{c}と説明{t}だけを示して終わる答え" := Translate.StepOutput.stopped c t
reading_phrase stepRefused (a : Adapter.Answer) : "成果物の読み取りの答え{a}を示して終わる答え" := Translate.StepOutput.refused a
reading_phrase stepEndsWith (o : Translate.StepOutput) (n : Nat) : "{o}は、変換を渡さず、理由を示して終了コード{n}で終わる" := o.EndsWith n
reading_phrase stepFixed (sha : ByteArray → String) (i : Translate.StepInput) :
    "{i}のうち、解析器の答えを見る前に決まる部分（SHA-256 は{sha}で求める）" := Translate.fixed sha i
reading_phrase answersOf (ds : Proto.Descriptors) (rs : List Translate.Response) (cs : List Translate.ContractDecl) (env : Tree.Env)
    (tables : List Schema.Table) (node sql : String) (s : Tree.Stmt) :
    "{s}は、ノード{node}の SQL：{sql}をテーブル：{tables}と契約：{cs}のもとで解析する要求への、{rs}にある答えを、{ds}と{env}で読んだものである"
  := Translate.Answers ds rs cs env tables node sql s

/-! ## Input tables with every declared column -/

reading_phrase fullTablesWord (U : Type) : "すべての列を持つ入力テーブル（値の意味を持たない列の中身の型は{U}）" := Translate.FullTables U
reading_phrase fullKept {U : Type} (F : Translate.FullTables U) : "{F}から、値の意味を持つ列だけを残した入力データ" := F.kept
reading_phrase fullStored {U : Type} (F : Translate.FullTables U) : "{F}を、解析木の側から見た内容" := F.stored
reading_phrase fullFits {U : Type} (F : Translate.FullTables U) (ts : List Schema.Table) :
    "{F}の行は、入力テーブル：{ts}に宣言された列のとおりに並んでいる" := F.Fits ts

/-! ## Names of columns, and the points of the judgement -/

reading_phrase isIdentOf (s : String) : "{s}が、英字か _ で始まり英数字と _ だけの名前かどうか" := Translate.isIdent s
reading_phrase foldOf (s : String) : "{s}の大文字を小文字にそろえたもの" := Translate.fold s
reading_phrase invocationFaultOf (o : List (String × String)) : "コマンドラインの指定{o}が誤っているときに終わる答え（誤りが無ければ値なし）" := Translate.invocationFault? o
reading_phrase commandAccepted (i : Translate.StepInput) : "{i}のコマンドラインの指定は正しく、渡された項目と食い違わない" := Translate.CommandAccepted i
reading_phrase targetRead (i : Translate.StepInput) (r : Adapter.ReadReport) (t : Adapter.TargetReport) :
    "{i}の成果物の読み取りは、報告{r}と、その対象の報告{t}を届けている" := Translate.TargetRead i r t
reading_phrase analyzerPinned (sha : ByteArray → String) (i : Translate.StepInput) :
    "{i}の解析器、そのランタイム、型の表の識別は、固定したものと同じである（SHA-256 は{sha}で求める）" := Translate.AnalyzerPinned sha i
reading_phrase schemasRead (sha : ByteArray → String) (i : Translate.StepInput) (r : Adapter.ReadReport) (t : Adapter.TargetReport)
    (declared : List Schema.Table) (cs : List Translate.ContractDecl) :
    "{i}について、報告{r}と対象の報告{t}が届き、解析器の照合を通り、スキーマの宣言が{declared}、契約が{cs}と読めている（SHA-256 は{sha}で求める）"
  := Translate.SchemasRead sha i r t declared cs
reading_phrase dependenciesReached (sha : ByteArray → String) (i : Translate.StepInput) (g : Dependency.Graph) (t : String) (c : List String) :
    "{i}についての判定は、対象{t}の依存閉包{c}と依存グラフ{g}の照合まで進んでいる（SHA-256 は{sha}で求める）"
  := Translate.DependenciesReached sha i g t c
reading_phrase namesReached (sha : ByteArray → String) (i : Translate.StepInput) (n : String) (r : Translate.Request) :
    "{i}についての判定は、ノード{n}が読むテーブルの名前を尋ねた要求{r}への答えを見るところまで進んでいる（SHA-256 は{sha}で求める）"
  := Translate.NamesReached sha i n r
reading_phrase analysisReached (sha : ByteArray → String) (i : Translate.StepInput) (n : String) (r : Translate.Request) :
    "{i}についての判定は、ノード{n}の SQL の解析を求めた要求{r}への答えを見るところまで進んでいる（SHA-256 は{sha}で求める）"
  := Translate.AnalysisReached sha i n r

/-! ## Names of variables -/

reading_names Flowtract.GoogleSql.Core.Rel.fault_permitted : "ch" => "実行の選択", "ch'" => "別の実行の選択"
reading_names Flowtract.GoogleSql.Core.Expr.eval_typed : "os" => "外側の列の型", "ts" => "行の列の型", "o" => "外側の列", "c" => "行の列", "t" => "式の型"
reading_names Flowtract.GoogleSql.Core.Rel.answer_typed : "D" => "型の宣言", "cols" => "出力の列の型", "node" => "ノードの名前"
reading_names Flowtract.Translate.Delivered.Checked.wellTyped : "all" => "契約の定数"
reading_names Flowtract.GoogleSql.Tree.read_constants : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "定数"
reading_names Flowtract.GoogleSql.Tree.read_written : "sql" => "解析したSQL", "m" => "解析器の答え"
reading_names Flowtract.GoogleSql.Tree.read_determines : "sql" => "一方のSQL", "sql'" => "もう一方のSQL", "m" => "一方の答え", "m'" => "もう一方の答え"
reading_names Flowtract.GoogleSql.Tree.read_names : "sql" => "解析したSQL", "m" => "解析器の答え", "c" => "呼び出し"
reading_names Flowtract.Translate.externs_not_builtin : "cs" => "契約の一覧", "s" => "組み込み関数の名前"
reading_names Flowtract.Translate.context_unique : "cs" => "契約の一覧"
reading_names Flowtract.Translate.extern_registered : "cs" => "契約の一覧", "n" => "答えの中の名前", "k" => "文脈番号", "m" => "モデルの名前", "d" => "由来の契約"
reading_names Flowtract.Translate.step_origin : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表", "cs" => "契約の一覧", "raw" => "成果物のノード", "sql" => "ノードのSQL", "tables" => "解析用のテーブル宣言", "t" => "宣言されたテーブル"
reading_names Flowtract.Translate.fixed_responses : "sha" => "SHA-256の計算", "rs" => "差し替えた答えの一覧"
reading_names Flowtract.Translate.refused_reading_never_translated : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_columns : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_contracts : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧"
reading_names Flowtract.Translate.step_checked : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_closure : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_converts : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧"
reading_names Flowtract.Translate.step_names : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_reads_declared : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "cs" => "契約の一覧", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_closure_exact : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告"
reading_names Flowtract.Translate.step_preserved : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧", "all" => "契約の定数", "U" => "対応外の列の中身の型", "F" => "全列の入力テーブル", "post" => "要件の条件", "E'" => "もう一つの実行の世界", "res" => "実行の結果", "t" => "結果のテーブル"
reading_names Flowtract.Translate.step_run : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧", "all" => "契約の定数", "U" => "対応外の列の中身の型", "F" => "全列の入力テーブル", "E'" => "もう一つの実行の世界", "c" => "使う契約", "res" => "実行の結果"
reading_names Flowtract.Translate.FullTables.ok : "U" => "対応外の列の中身の型", "F" => "全列の入力テーブル", "ts" => "入力テーブルの宣言一覧", "cs" => "契約の一覧"
reading_names Flowtract.Translate.step_stopped_exit : "sha" => "SHA-256の計算", "c" => "終わり方", "t" => "説明の文"
reading_names Flowtract.Translate.step_dependencies_refused : "sha" => "SHA-256の計算", "g" => "依存グラフ", "target" => "対象の名前", "closure" => "依存の順"
reading_names Flowtract.Translate.step_schema_missing_refused : "sha" => "SHA-256の計算", "rep" => "読み取りの報告", "tr" => "対象の報告", "declared" => "読めた宣言", "cs" => "契約の一覧", "s" => "外部の入力の名前", "t" => "宣言されたテーブル"
reading_names Flowtract.Translate.step_analyzer_refused : "sha" => "SHA-256の計算", "rep" => "読み取りの報告", "tr" => "対象の報告"
reading_names Flowtract.Translate.step_rejection_refused : "sha" => "SHA-256の計算", "node" => "ノードの名前", "a" => "要求への答え", "payload" => "答えの内容"
reading_names Flowtract.Translate.step_incremental_refused : "sha" => "SHA-256の計算", "rep" => "読み取りの報告", "tr" => "対象の報告", "declared" => "読めた宣言", "cs" => "契約の一覧", "s" => "外部の入力の名前", "t" => "宣言されたテーブル", "m" => "閉包のノードの名前", "raw" => "成果物のノード", "n" => "増分更新のノード"
reading_names Flowtract.Translate.step_command_line_first : "sha" => "SHA-256の計算"
reading_names Flowtract.Translate.step_reading_refused : "sha" => "SHA-256の計算"

end Flowtract.Words
