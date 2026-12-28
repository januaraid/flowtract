import Flowtract.Words.EngineArtifact
import Flowtract.Translate.Faithful
import Flowtract.GoogleSql.Tree.Script.Keyed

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
  note "1 つのノードの実行で、入力テーブル以外に結果を左右するもの。実行が始まる時刻、値を定めきっていない組み込み関数の値、外部の処理の答え。" := World
reading_noun coreEnvWord : "関数の値を決める実行の環境"
  note "文の実行が始まる時刻と、値を定めきっていない組み込み関数の値。" := Core.Env
reading_noun choiceWord : "実行の選択"
  note "SQL が決めていないこと（同じ順位の行の並びや、不要になった計算をするかどうか）を、計画の場所ごとに 1 つに決めたもの。" := Choice
reading_noun siteWord : "計画の中の場所"
  note "ノードの名前、計画の木の根からの道、そこより上に行を落としうる条件や結合があるかどうか。" := Site
reading_noun cellsWord : "評価済みの列の並び"
  note "行の各列の、評価した結果。値のこともエラーのこともある。" := Cells
reading_noun errWord : "実行時エラーの種類"
  note "桁あふれ、ゼロ除算、範囲外の値、1 行であるべき副問い合わせの 2 行以上、配列の NULL 要素、外部の処理の失敗、実行環境の容量の超過など。" := Core.Err
reading_noun argsWord : "外部の処理への引数" := Core.Args
reading_noun calleeWord : "外部の処理の呼び出し先"
  note "関数の名前と、モデルを受け取る関数ではモデルの名前。" := Callee
reading_phrase calleeFn (c : Callee) : "{c}の関数の名前" := c.fn
reading_phrase calleeModel (c : Callee) : "{c}のモデルの名前（モデルを受け取る関数だけが持つ）" := c.model
reading_phrase calleeVariant (c : Callee) : "{c}の契約の目印（契約が 1 つなら空）" := c.variant
reading_phrase calleeMk (f : String) (m : Option String) (v : String) : "関数：{f}、モデル：{m}、契約の目印：{v}からなる呼び出し先" := Callee.mk f m v
reading_phrase contractCallee (c : Core.Contract) : "{c}の相手" := c.callee
reading_phrase contractTypedArgs (c : Core.Contract) (a : Core.Args) : "{a}は、{c}が定める型と行数に合う" := c.TypedArgs a
reading_noun coreDeclsWord : "実行計画の宣言"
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
reading_phrase relAnswer (ts : Core.Delivery) (w : World) (db : Database) (ch : Choice) (node : String) (q : Rel) :
    "{w}と{db}のもとで、{ch}に従い、ノード{node}の{q}を実行して{ts}で渡した結果" := q.answer ts w db ch node
reading_phrase runRows (r : Core.Run) : "{r}の行の一覧" := r.rows
reading_phrase choiceSame (a b : Choice) : "{a}と{b}は、行の並べ方が同じである"
  note "違ってよいのは、最後の結果に要らない計算を、するかどうかだけである。" := a.Same b
reading_phrase relFault (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (out : Cells) :
    "{w}と{db}のもとで、{ch}に従って{s}にある{q}を外側の列：{out}について評価すると、早めの計算も含めて、エラーになる計算がある"
  note "条件で落とす行の上の式や、結合・集計・副問い合わせの中の式を、条件より先に計算したときに起こるエラーを含む。" := q.Fault w db ch s out
reading_phrase worldConforms (w : World) (cs : List Core.Contract) : "{w}での外部の処理の答えは、どれも契約{cs}が許すものである" := w.Conforms cs
reading_phrase runWorldAt (w : RunWorld) (n : String) : "{w}のうち、ノード{n}の実行についての部分" := w.at n
reading_phrase runWorldDay (w : RunWorld) : "{w}での、各ノードの実行が始まる時刻" := w.day
reading_phrase runWorldDayAt (w : RunWorld) (n : String) : "{w}での、ノード{n}の実行が始まる時刻" := w.day n
reading_phrase runWorldEnv (w : RunWorld) : "{w}での、各ノードの実行の環境" := w.env
reading_phrase runWorldFns (w : RunWorld) : "{w}での、値を定めきっていない組み込み関数のうち、結果が引数だけで決まるものの値" := w.fns
reading_phrase runWorldExt (w : RunWorld) (s : Site) (f : Callee) (a : Core.Args) :
    "{w}で、{s}からの{f}の{a}についての呼び出しへの答え" := w.ext s f a
reading_phrase runWorldVaries (w w' : RunWorld) : "{w'}は、{w}の外部の処理の答えを、同じノードの中の呼び出しの間で入れ替えたものである"
  note "実行日は同じである。どの呼び出しにどの答えが返るかは、SQL の実行のしかたで変わりうる。" := w.Varies w'

/-! ## The closure of a pipeline -/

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
reading_phrase treeStmtScan (s : Tree.Stmt) : "{s}の全体を計算する走査" := s.scan
reading_phrase treeStmtOutput (s : Tree.Stmt) : "{s}が出力する列の並び" := s.output
reading_noun treeEnvWord : "解析木の読み取りの設定"
  note "受け付ける関数とシグネチャ、受け付ける型、契約の相手の名前の書き方。" := Tree.Env
reading_phrase treeEnvSpelling (e : Tree.Env) : "{e}にある、契約の相手の名前の書き方" := e.spelling
reading_phrase treeEnvOutside (e : Tree.Env) (n : String) (g : Tree.Sig) : "{e}のもとで、名前{n}、シグネチャ{g}の関数の呼び出しに契約が答えるかどうか" := e.outside n g
reading_phrase treeEnvContracted (e : Tree.Env) (n : String) : "{e}のもとで、名前{n}が指しうる関数に、契約が宣言されているかどうか" := e.contracted n
reading_phrase treeEnvClaims (e : Tree.Env) (m : Proto.Msg) : "{e}のもとで、解析器の答え{m}の中の呼び出しについて、契約に無い列と、計算のたびに変わりうる値のために外部で確認する前提の文" := e.claims m
reading_phrase treeSaysVaries (d : Option String) : "関数を作る文の、決まった結果を返すかどうかの指定{d}が、同じ引数でも結果が変わりうると述べているかどうか" := Tree.saysVaries d
reading_phrase treeEnvCodes (e : Tree.Env) (n f c : String) (ps : List Tree.Ty) (r : Tree.Ty) (v : Bool) :
    "{e}のもとで、ノード{n}が作る、契約の目印が{c}の JavaScript の関数{f}についての契約の、解析器の答えの中での関数の名前と番号（引数の型：{ps}、結果の型：{r}、同じ結果を約束する契約を除くかどうか：{v}、契約が無ければ値なし）" := e.codes n f c ps r v
reading_phrase treeCodeCall (d : Tree.Decls) (n f c : String) (ps : List Tree.Ty) (r : Tree.Ty) (v : Bool) :
    "{d}のうち、ノード{n}が作る、契約の目印が{c}の JavaScript の関数{f}についての契約の、解析器の答えの中での関数の名前と番号（引数の型：{ps}、結果の型：{r}、同じ結果を約束する契約を除くかどうか：{v}、契約が無ければ値なし）" := d.codeCall n f c ps r v
reading_phrase treeTempCallee (n f c : String) : "ノード{n}が作る、契約の目印が{c}の JavaScript の一時的な関数{f}の、契約の相手" := Tree.tempCallee n f c
reading_phrase treeRead (e : Tree.Env) (sql : String) (m : Proto.Msg) :
    "{e}のもとで、SQL：{sql}についての解析器の答え{m}を読んだ結果（解析木か、断る理由）" := Tree.read e sql m
reading_phrase treeEraseMsg (m : Proto.Msg) : "{m}から、既定値と同じ値の項目を除いたもの" := Tree.eraseMsg m
reading_phrase treeUnplaced (m : Proto.Msg) : "{m}から、SQL の中での場所の情報と、書き方だけを表す印を除いたもの" := Tree.unplaced m
reading_phrase treeWrite (e : Tree.Env) (s : Tree.Stmt) : "{e}のもとで、{s}を解析器の答えの形に書き戻したもの" := (Tree.answerRule e).write s
reading_phrase treeLiterals (m : Proto.Msg) : "{m}の中の定数の一覧（どの深さにあるものも含む）" := Tree.literals m
reading_phrase treePermitted (sql : String) (m l : Proto.Msg) : "答え{m}の{l}は、SQL：{sql}の中で、受け付ける形に書かれた定数である"
  note "SQL の中のその場所の文字が、受け付ける書き方の一覧にある。場所を持たない定数は、日付や時刻を含まないものに限る。型が書かれた定数なら、書かれた値を変換しうるどの部分も、受け付ける書き方であることも求める。"
  := Tree.PermittedConstant sql m l
reading_phrase treeValueAgrees (sql : String) (m l : Proto.Msg) : "SQL：{sql}の、答え{m}の中の{l}の値は、モデルが同じ書き方から計算した値と違わないと分かっている"
  note "1 つの文字列か数と、それを包む型の変換だけから成り、モデルの変換で結果が決まる定数では、値は、その結果（失敗する変換では NULL）である。ほかの定数では、中のどの文字列と数も、解析器と BigQuery が同じに読むと分かっている形をしている。場所の無い、型が書かれた定数では、書かれた値を変換しうるどの部分についても、そのことを求める。"
  := Tree.ValueAgrees sql m l
reading_phrase treeStructLiterals (m : Proto.Msg) : "{m}の中の、STRUCT(…) を作る式の中にある定数の一覧（どの深さにあるものも含む）" := Tree.structLiterals m
reading_phrase treeStructConstant (sql : String) (m l : Proto.Msg) :
    "答え{m}の{l}に型が書かれているなら、SQL：{sql}の、それを変換しうる部分のうち STRUCT の型が書かれているどれもが、受け付ける定数の書き方をしている"
  note "STRUCT の型の変換は欄ごとに計算され、途中の型が、定数の型にも、定数の場所の文字にも現れないため。"
  := Tree.StructConstant sql m l
reading_phrase treeCalls (m : Proto.Msg) : "{m}の中の関数の呼び出しの一覧（どの深さにあるものも含む）" := Tree.callsOf m
reading_phrase treeCasts (m : Proto.Msg) : "{m}の中の型の変換の一覧（どの深さにあるものも含む）" := Tree.castsOf m
reading_phrase treeKeyPremise : "Cloud KMS の鍵を使いうる関数の呼び出しのための前提の文" := Tree.keyPremise
reading_phrase treeKeyNotes (m : Proto.Msg) : "解析器の答え{m}のために、Cloud KMS の鍵について確認する前提の文" := Tree.keyNotes m
reading_phrase treeZonePremise : "既定のタイムゾーンが UTC であるという前提の文" := Tree.zonePremise
reading_phrase treeStampPremise : "TIMESTAMP を書くか変換する文についての、既定のタイムゾーンが UTC であるという前提の文" := Tree.stampPremise
reading_phrase treeDatetimePremise : "DATETIME のある文についての前提の文" := Tree.datetimePremise
reading_phrase treeEnvironmentPremises : "実行環境の全体について 1 回だけ述べる前提の文の一覧" := Tree.environmentPremises
reading_phrase treeEnvironmentNotes (sql : String) (m : Proto.Msg) :
    "SQL：{sql}についての解析器の答え{m}のために、実行環境について確認する前提の文" := Tree.environmentNotes sql m
reading_noun treeSpellingsWord : "契約の相手の名前の書き方の一覧" := Tree.Spellings
reading_phrase treeNamed (p : Tree.Spellings) (sql : String) (m c : Proto.Msg) :
    "答え{m}の{c}が契約の相手の呼び出しなら、SQL：{sql}の中のその場所（述べられていなければ文の全体）には、{p}にある書き方の名前の呼び出しが書かれている" := Tree.Named p sql m c
reading_noun treeDeclsWord : "解析木の宣言"
  note "読めるテーブルの列の配置と、契約の相手として登録した関数とモデル。" := Tree.Decls
reading_phrase treeDeclsExterns (d : Tree.Decls) : "{d}に登録された外部の関数の一覧" := d.externs
reading_phrase treeDeclsEnv (d : Tree.Decls) : "{d}から決まる読み取りの設定" := d.env
reading_noun sigWord : "解析器が答えたシグネチャ" note "文脈番号と、引数と結果の型。" := Tree.Sig
reading_phrase treeDeclsExtern (d : Tree.Decls) (n : String) (g : Tree.Sig) :
    "{d}で、解析器が名前{n}とシグネチャ{g}で答えた、表関数でない呼び出しの契約（無ければ値なし）" := d.extern? n g
reading_phrase treeDeclsTvf (d : Tree.Decls) (n : String) (g : Tree.Sig) (m : Option String) (rs : List Tree.Kept) (vs : Row) :
    "{d}で、解析器が名前{n}とシグネチャ{g}で答え、モデルが{m}、渡した引数の形が{rs}、定数が{vs}である表関数の呼び出しの契約（無ければ値なし）" := d.tvf? n g m rs vs
reading_phrase treeNamesFit (c : Core.Contract) (rs : List Tree.Kept) : "渡した引数の形{rs}の表の列の名前が、{c}の述べるとおりかどうかの判定値" := Tree.namesFit c rs
reading_noun externWord : "登録した外部の関数" := Tree.Extern
reading_phrase externName (e : Tree.Extern) : "{e}の、解析器の答えでの名前" := e.name
reading_phrase externContext (e : Tree.Extern) : "{e}の宣言の文脈番号（解析器が初めから持つ関数なら値なし）" := e.context
reading_phrase treeUsesOf (n : String) : "変換を表引きで調べる、答えの名前{n}の関数の使い方の一覧" := Tree.usesOf n
reading_noun meaningWord : "解析木の意味"
  note "解析木の文が、読むテーブルの内容ごとに許す結果を定めたもの。" := Tree.Meaning
reading_phrase meaningOf (d : Tree.Decls) (w : World) (n : String) : "{d}と{w}のもとでの、ノード{n}の解析木の意味" := Tree.meaning d w n
reading_noun treeTablesWord : "解析木の入力テーブル" := Tree.Tables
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
  note "契約の相手の関数を解析器に登録する内容。関数の名前、登録する場所、その契約、文脈番号。" := Translate.Registration
reading_phrase isCallOf (cs : List Translate.ContractDecl) (n : String) (g : Tree.Sig) (d : Translate.ContractDecl) :
    "契約：{cs}のもとで、解析器が名前{n}とシグネチャ{g}で答えた呼び出しは、{d}の関数の呼び出しである" := Translate.IsCallOf cs n g d
reading_phrase registrationFn (r : Translate.Registration) : "{r}で登録する関数の名前" := r.fn
reading_phrase registrationContext (r : Translate.Registration) : "{r}の文脈番号" := r.context
reading_phrase registrationAnswered (r : Translate.Registration) : "{r}の関数を、解析器が答えの中で呼ぶ名前" := r.answered
reading_phrase registrationsOf (cs : List Translate.ContractDecl) : "契約：{cs}から作る、解析器への登録の一覧" := Translate.registrations cs
reading_phrase externsOf (cs : List Translate.ContractDecl) : "契約：{cs}から作る、外部の関数の一覧" := Translate.externs cs
reading_phrase contractsOfInput (sha : ByteArray → String) (i : Translate.StepInput) :
    "{i}にある契約の定数を読んだ結果（SHA-256 は{sha}で求める）" := Translate.contractsOf sha i
reading_phrase isExternalOf (cs : List Translate.ContractDecl) (n : String) : "{n}が、契約：{cs}のどれかの関数かモデルの名前かどうかの判定値" := Translate.isExternal cs n

/-! ## The result of the translation -/

reading_noun coreNodeWord : "変換済みのノード"
  note "名前、テーブルかビューかの別、実行計画、出力の列の名前と型、読むテーブル、呼ぶ外部の処理、もとの解析木。" := Translate.CoreNode
reading_phrase coreNodeName (n : Translate.CoreNode) : "{n}のもとの名前" := n.name
reading_phrase coreNodeView (n : Translate.CoreNode) : "{n}がビューかどうか" := n.view
reading_phrase coreNodeColumns (n : Translate.CoreNode) : "{n}の出力の列（名前と型の組）" := n.columns
reading_phrase coreNodeDependencies (n : Translate.CoreNode) : "{n}の宣言された依存先の一覧（読まないものを含む）" := n.dependencies
reading_phrase coreNodeReads (n : Translate.CoreNode) : "{n}が読むテーブルの名前の一覧" := n.reads
reading_phrase coreNodeVersions (n : Translate.CoreNode) : "{n}の文が名前で挙げる過去の版の一覧" := n.versions
reading_phrase coreNodeCalls (n : Translate.CoreNode) : "{n}が呼ぶ外部の処理の一覧" := n.calls
reading_phrase deliveredNodes (d : Translate.Delivered) : "{d}のノードの並び" := d.nodes
reading_phrase deliveredWarnings (d : Translate.Delivered) : "{d}に載る、読み取りの警告の一覧" := d.warnings
reading_phrase deliveredInputTables (d : Translate.Delivered) : "{d}が使う入力テーブルの宣言の一覧" := d.inputs
reading_phrase tableCovers (t : Schema.Table) (n : String) : "{t}がワイルドカードテーブルで、テーブル{n}の行も表すかどうか" := t.covers n
reading_phrase seedFaultOf (f : Adapter.FileTable) (t : Schema.Table) : "{f}の宣言{t}が成果物に書かれたことと合わないところ（無ければ値なし）" := Translate.seedFault? f t
reading_phrase deliveredContracts (d : Translate.Delivered) : "{d}で使う契約の一覧" := d.contracts
reading_phrase deliveredUnused (d : Translate.Delivered) : "{d}で使わない契約の一覧"
  note "プロジェクトにはあるが、閉包のどのノードも相手を呼んでいない契約。" := d.unusedContracts
reading_phrase deliveredDecls (d : Translate.Delivered) (all : List Core.Contract) :
    "{d}の入力テーブルの列の型と、契約の定数{all}のうち使うものとからなる宣言" := d.decls all
reading_phrase deliveredPremises (d : Translate.Delivered) : "{d}について Flowtract が加える、実行環境の容量の前提の一覧"
  note "容量の種類と、そのもとになったノードの名前の組。" := d.premises
reading_phrase deliveredChecked (d : Translate.Delivered) : "{d}は、変換が自分の結果について行う検査に通る"
  note "形式モデルに型が付き、対象が閉包のノードであり、対象がビューなら閉包にテーブルのノードが無く、契約の相手が互いに異なり、操作が残すテーブルを、それを依存先に宣言するノードが操作の後に読み、どの文もほかのノードの途中の内容を読まず、どのノードも宣言された依存先だけを読み、ほかのノードのスクリプトの文に付ける名前を使わない。" := d.Checked
reading_phrase deliveredContractsOk (d : Translate.Delivered) (all : List Core.Contract) :
    "{d}で使う契約のデータは、プロジェクトの契約の定数{all}にあるものと同じである" := d.ContractsOk all
reading_phrase deliveredTreeDecls (d : Translate.Delivered) (cs : List Translate.ContractDecl) :
    "{d}のテーブルと契約：{cs}から決まる、解析木の宣言" := d.treeDecls cs
reading_phrase deliveredTrees (d : Translate.Delivered) : "{d}の各ノードの解析木の並び" := d.trees
reading_phrase treeDeclsOf (ts : List Schema.Table) (cs : List Translate.ContractDecl) :
    "入力テーブル：{ts}と契約：{cs}から決まる、解析木の宣言" := Translate.treeDecls ts cs
reading_phrase stepDoneAnswer (f : Cli.Format) (toFile : Bool) (d : Translate.Delivered) :
    "{d}を渡して終わる答え（出力の形式は{f}、ファイルへ書くかどうかは{toFile}）" := Translate.StepOutput.done f toFile d
reading_phrase stepFixed (sha : ByteArray → String) (i : Translate.StepInput) :
    "{i}のうち、解析器の答えを見る前に決まる部分（SHA-256 は{sha}で求める）" := Translate.fixed sha i
reading_phrase answersOf (ds : Proto.Descriptors) (rs : List Translate.Response) (cs : List Translate.ContractDecl) (env : Tree.Env)
    (tables : List Schema.Table) (node sql : String) (s : Tree.Stmt) :
    "{s}は、ノード{node}の SQL：{sql}をテーブル：{tables}と契約：{cs}のもとで解析する要求への、{rs}にある答えを、{ds}と{env}で読んだものである"
  note "答えの中のどのテーブルの名前も、その SQL に書かれたとおりである。読む前に、列のいくつかの型を、値の意味を持たない型に書き直していることがある。どの列かは述べない。"
  := Translate.Answers ds rs cs env tables node sql s


reading_phrase nodeCalleeOf (n : String) : "テーブル{n}を作るプログラムの、契約の相手としての名前" := Translate.nodeCallee n
reading_phrase standInOf (c : Translate.ContractDecl) (deps : List String) (n : String) :
    "プログラムが作るテーブル{n}の代わりに解析する、契約{c}の相手を依存先{deps}の行の全体に対して呼ぶ問い合わせ" := Translate.standIn c deps n
reading_phrase queryOfNode (cs : List Translate.ContractDecl) (n : Adapter.RawNode) : "契約：{cs}のもとで、{n}について解析する SQL"
  note "コンパイル済み SQL。プログラムが作るテーブルでは、契約から書いた問い合わせ。どちらも得られなければ、止まる理由。" := Translate.queryOf cs n
reading_phrase nodeQueryOnly (n : Adapter.RawNode) : "{n}が、クエリの結果を書くことのほかに何もしない（更新も、前後の SQL も、強制される列の契約も、ほかの要素が宣言するキーも、最初に確かめるキーも無い）かどうか" := Translate.queryOnly n
reading_phrase nodePlainView (n : Adapter.RawNode) : "{n}に、更新の宣言も、NULL を許さない列の宣言も無いかどうか" := Translate.plainView n
reading_phrase nodeOnlyQuery (desk : String → Translate.Desk) (tables : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (s : Tree.Stmt) :
    "{n}を作るときに送る文の全体を、{desk}で読み（宣言したテーブル：{tables}、更新された依存先：{moved}）、直した並びに残るのが、{s}だけである"
  := Translate.OnlyQuery desk tables moved n s
reading_phrase nodeViewQuery (desk : String → Translate.Desk) (tables : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (sql : String) (s : Tree.Stmt) :
    "{n}の SQL：{sql}を{desk}で読んだ（宣言したテーブル：{tables}、更新された依存先：{moved}）、ただ 1 つの問い合わせの解析木が{s}である"
  note "ほかの文も送るノードでは、送る文の全体を読んで残った問い合わせ。消えうる行が欠けていてもよいことの書き加えと、更新されるテーブルを読む名前の替えは、済んでいる。"
  := Translate.ViewQuery desk tables moved n sql s

/-! ## Operations -/

reading_phrase coreNodeSource (n : Translate.CoreNode) : "{n}のもとになった、解析木の処理" := n.source
reading_phrase treeStageOwn (s : Tree.Stage) (n : String) : "処理{s}が、ノードの名前{n}のテーブルかビューとして残す最後の内容の名前（残さなければ値なし）" := s.own? n
reading_phrase treeStageOthers (s : Tree.Stage) (n : String) :
    "処理{s}が、ノードの名前{n}のほかに後のノードへ残すテーブルと、その最後の内容の名前の組の一覧" := s.others n
reading_phrase treeStageColumns (s : Tree.Stage) (v : String) : "処理{s}が、内容の名前{v}で作るテーブルの列" := s.columnsOf v
reading_phrase declaredAsMade (t : Schema.Table) (cs : List (String × SqlType)) :
    "{t}の宣言した列が、列{cs}に、名前・型・順序まで一致するかどうか"
  note "名前の大文字と小文字は区別しない。REQUIRED と長さは比べない。" := Translate.declaredAs t cs
reading_phrase conversionSchemas (sha : ByteArray → String) (i : Translate.StepInput) (c : Adapter.Content) :
    "{i}が渡す、プロジェクトのテーブルの宣言を、成果物の内容{c}に照らして読んだ結果（SHA-256 の計算：{sha}）"
  note "読めれば宣言の一覧と識別値、読めなければ理由。" := Translate.declaredSchemas sha i c
reading_phrase nodeWaits (l : List (String × List String)) (n m : String) :
    "名前と依存先の組の一覧{l}で依存をたどると、ノード{m}は、ノード{n}が終わるのを待つ" := Translate.Waits l n m
reading_phrase operationsOrdered (d : Translate.Delivered) :
    "{d}で、操作が自分の名前のほかに残すどのテーブルも、閉包のノードのものでも外部の入力でもなく、それを依存先に宣言するノードは操作の後に読み、残す操作は 1 つだけで、操作は前からあった行を読まず、読むワイルドカードテーブルの名前に合わない" := d.Ordered
reading_phrase tableCoversName (t : Schema.Table) (n : String) : "{t}がワイルドカードテーブルで、その名前に{n}が合うかどうか" := t.covers n
reading_phrase scriptTables (os : List (String × String)) (s : Tree.Names) (t : String) (cs : List Tree.Command) :
    "文の並び{cs}を、{s}から始めて、{t}と{os}のテーブルを書いてよいスクリプトとして、ノードの並びに直した結果（直せなければ理由）" := Tree.Script.tables os s t cs
reading_phrase namesKept (s : Tree.Names) (os : List (String × String)) :
    "{os}のうち、{s}のとき、書いた最後の内容が残っているテーブルの一覧" := s.kept os
reading_phrase sameRows (os : List (String × String)) (st : Tree.State) (its : List (String × Tree.Item)) :
    "{os}のどのテーブルについても、スクリプトの後の状態{st}と、直したノードの内容{its}が、同じ行を持つ" := Tree.SameRows os st its

/-! ## Names of columns, and the points of the judgement -/

reading_phrase columnNameOf (s : String) : "{s}が、BigQuery の列の名前に使える文字だけの、300 文字までの名前かどうか"
  note "使えるのは、どの言語の文字と数字、空白、_ - & % = + : ' < > # |。ASCII の外の記号は、よく使うものだけを一覧で断る。" := Schema.columnName s
reading_phrase isIdentOf (s : String) : "{s}が、英字か _ で始まり英数字と _ だけの名前かどうか" := Translate.isIdent s
reading_phrase foldOf (s : String) : "{s}の大文字を小文字にそろえたもの" := Translate.fold s
reading_phrase conversionSchemasRead (sha : ByteArray → String) (i : Translate.StepInput) (r : Adapter.ReadReport) (t : Adapter.TargetReport)
    (declared : List Schema.Table) (cs : List Translate.ContractDecl) :
    "{i}について、報告{r}と対象の報告{t}が届き、解析器の照合を通り、スキーマの宣言が{declared}、契約が{cs}と読めている（SHA-256 は{sha}で求める）"
  := Translate.SchemasRead sha i r t declared cs

/-! ## Names of variables -/

reading_names Flowtract.GoogleSql.Core.Rel.fault_permitted : "db" => "入力データ", "ch" => "エンジンの選択", "out" => "外側の行", "ch'" => "結果の同じ別の選択", "ch" => "実行の選択", "ch'" => "別の実行の選択"
reading_names Flowtract.GoogleSql.Core.Expr.eval_typed : "os" => "外側の行の列の型", "ts" => "列の型の並び", "os" => "外側の列の型", "ts" => "行の列の型", "o" => "外側の列", "c" => "行の列", "t" => "式の型"
reading_names Flowtract.GoogleSql.Core.Rel.answer_typed : "D" => "型の宣言", "cols" => "出力の列の型", "node" => "ノードの名前"
reading_names Flowtract.Translate.Delivered.Fit.wellTyped : "all" => "契約の定数"
reading_names Flowtract.GoogleSql.Tree.read_constants : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "定数"
reading_names Flowtract.GoogleSql.Tree.read_struct_constants : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "定数"
reading_names Flowtract.GoogleSql.Tree.read_folded : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "定数"
reading_names Flowtract.GoogleSql.Tree.read_written : "sql" => "解析したSQL", "m" => "解析器の答え"
reading_names Flowtract.GoogleSql.Tree.read_names : "sql" => "解析したSQL", "m" => "解析器の答え", "c" => "呼び出し"
reading_names Flowtract.Translate.externs_not_builtin : "cs" => "契約の一覧", "e" => "契約の付いた関数", "s" => "組み込み関数の名前"
reading_names Flowtract.Translate.context_unique : "cs" => "契約の一覧"
reading_names Flowtract.Translate.extern_registered : "cs" => "契約の一覧", "n" => "答えの中の名前", "g" => "シグネチャ", "d" => "由来の契約"
reading_names Flowtract.Translate.tvf_registered : "cs" => "契約の一覧", "n" => "答えの中の名前", "g" => "シグネチャ", "m" => "モデルの名前", "rs" => "渡した引数の形", "vs" => "渡した定数", "d" => "由来の契約"
reading_names Flowtract.Translate.queryOf_sql : "cs" => "契約の一覧", "n" => "ノード", "sql" => "解析するSQL"
reading_names Flowtract.Translate.queryOf_contract : "cs" => "契約の一覧", "n" => "ノード", "sql" => "解析するSQL", "c" => "このテーブルの契約", "d" => "依存先"
reading_names Flowtract.Translate.queryOf_missing : "cs" => "契約の一覧", "n" => "ノード", "sql" => "解析するSQL", "c" => "契約"
reading_names Flowtract.Translate.queryOf_code : "cs" => "契約の一覧", "n" => "ノード", "a" => "一方のプログラム", "b" => "もう一方のプログラム"
reading_names Flowtract.Translate.step_origin : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表", "cs" => "契約の一覧", "raw" => "成果物のノード", "sql" => "ノードのSQL", "tables" => "解析用のテーブル宣言", "t" => "宣言されたテーブル"
reading_names Flowtract.Translate.step_meets_old : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表", "cs" => "契約の一覧", "raw" => "成果物のノード", "tables" => "解析用のテーブル宣言", "creation" => "作成のジョブの文字列", "again" => "全件更新のジョブの文字列", "xs" => "作成の文の並び", "s" => "作成の後の状況", "ys" => "全件更新の文の並び", "t" => "全件更新の後の状況", "own" => "作成の後のテーブル", "inc" => "増分更新の宣言", "c" => "作成の処理", "u" => "更新の処理", "refresh" => "全件更新の処理", "rebuild" => "既存テーブルの全件更新の処理"
reading_names Flowtract.Translate.step_view_statements : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表", "cs" => "契約の一覧", "raw" => "成果物のノード", "tables" => "解析用のテーブル宣言", "v" => "論理ビューのまま載るか", "stmt" => "残った問い合わせ"
reading_names Flowtract.Translate.step_materialized : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表", "cs" => "契約の一覧", "raw" => "成果物のノード", "sql" => "解析したSQL", "tables" => "依存先のテーブル", "s" => "ノードの問い合わせ"
reading_names Flowtract.Translate.step_cached : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "q" => "問い合わせの計画", "cols" => "列の型"
reading_names Flowtract.Translate.cachedFault?_sound : "inputs" => "外部の入力テーブルの名前", "done" => "読み終えたノード", "cs" => "変換の結果", "k" => "並びの中の位置", "d" => "その位置のノード", "x" => "その変換", "q" => "問い合わせの計画", "cols" => "列の型"
reading_names Flowtract.Translate.cachedFault?_stale : "inputs" => "外部の入力テーブルの名前", "done" => "読み終えたノード", "cs" => "変換の結果", "d" => "対象のノード", "b" => "土台のテーブルのノード", "t" => "土台のテーブルの名前"
reading_names Flowtract.GoogleSql.Core.Stages.kept_never_fails : "E" => "実行の環境", "vs" => "前のビューの一覧", "n" => "マテリアライズドビュー", "q" => "その問い合わせ", "cols" => "列の型", "rest" => "後のノード", "db" => "入力", "inv" => "実行後の性質", "ch" => "選択"
reading_names Flowtract.Translate.step_update_shape : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表", "cs" => "契約の一覧", "raw" => "成果物のノード", "c" => "作成の文の並び", "u" => "更新の文の並び", "refresh" => "全件更新の文の並び", "rebuild" => "在るテーブルの全件更新の文の並び", "tables" => "解析用のテーブル宣言", "start" => "前もって分かっている名前", "own" => "作成の後のテーブル", "creation" => "作成のジョブ", "fading" => "期限の設定先のテーブル", "texts" => "更新のジョブ", "again" => "全件更新のジョブ", "s1" => "作成後の見える範囲", "s2" => "更新後の見える範囲", "s3" => "全件更新後の見える範囲", "s4" => "在るテーブルの全件更新後の見える範囲", "w" => "在るテーブルの全件更新の並び", "after" => "更新の後のテーブル", "rebuilt" => "全件更新の後のテーブル", "r" => "全件更新の並び", "t" => "途中のテーブルの名前", "types" => "型も比べるか", "commands" => "更新時の送信文", "x" => "送る文", "cols" => "途中のテーブルの列", "m" => "作られるテーブル"
reading_names Flowtract.Translate.step_columns_read : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表", "cs" => "契約の一覧", "raw" => "成果物のノード", "c" => "作成の文の並び", "u" => "更新の文の並び", "refresh" => "全件更新の文の並び", "rebuild" => "在るテーブルの全件更新の文の並び", "k" => "本体より前のジョブの数", "tables" => "解析用のテーブル宣言", "own" => "作成の後のテーブル", "creation" => "作成のジョブ", "texts" => "更新のジョブ", "before" => "列の読み取り前の文", "seen" => "読み取り時の見える範囲", "t" => "読み取り時のテーブル", "source" => "複製の元の名前", "f" => "複製の元のテーブル", "j" => "作成側のジョブの数"
reading_names Flowtract.Translate.fixed_responses : "sha" => "SHA-256の計算", "rs" => "差し替えた答えの一覧"
reading_names Flowtract.Translate.refused_reading_never_translated : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_columns : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_contracts : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧"
reading_names Flowtract.Translate.step_checked : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_closure : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_converts : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧"
reading_names Flowtract.Translate.step_operations : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "w" => "操作の残すテーブル", "t" => "入力テーブル"
reading_names Flowtract.Translate.step_made_declared : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "tr" => "対象の報告", "declared" => "プロジェクトの宣言", "digest" => "宣言の識別値", "o" => "残すテーブルの組", "t" => "そのテーブルの宣言"
reading_names Flowtract.Translate.step_target_own : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.GoogleSql.Tree.script_tables : "M" => "式の意味", "T" => "入力テーブルの内容", "others" => "書いてよいテーブル", "start" => "始まりの状況", "target" => "途中の版の名前", "cs" => "文の並び", "ns" => "直したノード", "ms" => "計算用ノード", "s'" => "終わりの状況", "its" => "前の内容"
reading_names Flowtract.Translate.step_names : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_layout : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_reads_declared : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "cs" => "契約の一覧", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_seed_declared : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "x" => "ファイルから読み込まれるテーブル", "t" => "入力テーブルの宣言"
reading_names Flowtract.Translate.step_input_warned : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "w" => "読み取りの警告"
reading_names Flowtract.Translate.step_covered_input_warned : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "x" => "入力扱いのプロジェクトのテーブル", "t" => "入力テーブルの宣言", "w" => "変換の警告"
reading_names Flowtract.Translate.step_closure_exact : "refs" => "参照の一覧", "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "dg" => "ノードの識別値の計算"
reading_names Flowtract.Translate.step_preserved : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧", "all" => "契約の定数", "U" => "対応外の列の中身の型", "F" => "全列の入力テーブル", "post" => "要件の条件", "E'" => "もう一つの実行の世界", "res" => "実行の結果", "t" => "結果のテーブル"
reading_names Flowtract.Translate.unread_irrelevant : "d" => "渡された変換", "cs" => "契約の一覧", "U" => "対応外の列の中身の型", "F" => "全列の入力テーブル", "F'" => "もう一つの全列の入力テーブル", "res" => "実行の結果"
reading_names Flowtract.Translate.step_realized : "sha" => "ハッシュ関数", "format" => "指定形式", "toFile" => "ファイル出力指定", "cs" => "契約一覧", "all" => "契約定数", "U" => "対象外型", "F" => "全列入力", "st" => "エンジン選択", "db" => "モデル入力"
reading_names Flowtract.Translate.step_failed : "sha" => "ハッシュ関数", "format" => "指定形式", "toFile" => "ファイル出力指定", "cs" => "契約一覧", "all" => "契約定数", "U" => "対象外型", "F" => "全列入力", "st" => "エンジン選択", "db" => "モデル入力", "E'" => "もう一つの実行の世界"
reading_names Flowtract.Translate.step_run : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧", "all" => "契約の定数", "U" => "対応外の列の中身の型", "F" => "全列の入力テーブル", "E'" => "もう一つの実行の世界", "c" => "使う契約", "res" => "実行の結果"
reading_names Flowtract.Translate.FullTables.ok : "U" => "対応外の列の中身の型", "F" => "全列の入力テーブル", "ts" => "入力テーブルの宣言一覧", "cs" => "契約の一覧"

/-! ## A MERGE by key -/

reading_phrase treeKeyEqual (a b : Option Value) : "{a}と{b}が、どちらも NULL でない値で、SQL の = で等しい" := Tree.KeyEqual a b
reading_phrase treeKeysAgree (ks : List (Tree.ColId × Tree.ColId)) (r b : Tree.Asn) : "{r}と{b}のキーが、列の組{ks}で一致するかどうか"
  note "どの組の値も、SQL の = で等しいこと。どれかの値が NULL なら、一致しない。" := Tree.keysAgree ks r b
reading_phrase treeKeyUnique (is : List Tree.ColId) (rows : List Tree.Asn) : "{rows}の中に、列{is}のキーが一致する 2 行が無い"
  note "キーに NULL を含む行は、どの行とも一致しないので、何行あってもよい。" := Tree.KeyUnique is rows
reading_phrase treeMatchesKey (M : Tree.Meaning) (x : Tree.Ctx) (e : Tree.Expr) (ks : List (Tree.ColId × Tree.ColId)) :
    "{M}と{x}のもとで、条件{e}が、キーの列の組{ks}の一致する行に限って TRUE になる" := Tree.MatchesKey M x e ks
reading_phrase treeKeySides (t : Tree.Target) (s : Tree.Scan) (ks : List (Tree.ColId × Tree.ColId)) :
    "キーの列の組{ks}の、1 つ目がソース{s}の列でなく、2 つ目がテーブル{t}の列でない" := Tree.KeySides t s ks
reading_phrase treeKeyClauses (t : Tree.Target) (ks : List (Tree.ColId × Tree.ColId)) (u i : List Tree.Expr) :
    "更新の式{u}と追加の式{i}が、{t}のキーの列{ks}を書き換えない"
  note "更新では、キーの列に、その列の値か、ソースの対応する列の値をそのまま書く。追加では、ソースの対応する列の値をそのまま書く。" := Tree.KeyClauses t ks u i
reading_phrase treeIsKeyEq (k : Tree.ColId × Tree.ColId) (e : Tree.Expr) : "式{e}が、列の組{k}をそのまま = で比べるものである" := Tree.IsKeyEq k e
reading_phrase treeIsKeyOn (ks : List (Tree.ColId × Tree.ColId)) (e : Tree.Expr) :
    "条件{e}が、キーの列の組{ks}を = で比べて AND でつないだだけのものである" := Tree.IsKeyOn ks e
reading_phrase treeEqualMeant (M : Tree.Meaning) : "{M}での = が、GoogleSQL の = である" := Tree.EqualMeant M

/-! ## Materialized views -/

reading_phrase stStageCached (q : Rel) (ts : List SqlType) : "{q}を定義とする、パイプラインのマテリアライズドビュー（列の型は{ts}）"
  note "作成と更新の計算を行う、誰も読まないテーブルと、読む文に見えるビューとの 2 つになる。" := Core.Stage.cached q ts
reading_phrase stKept (n : String) : "マテリアライズドビュー{n}の、作成と更新の計算の結果の名前" note "誰も読まない。失敗だけが実行に関わる。" := Core.refreshOf n
reading_phrase tgStageCached (s : Tree.Stmt) : "1 つの問い合わせ{s}を定義とするマテリアライズドビューの処理" := Tree.Stage.cached s
reading_phrase tgStageIsCached (x : Tree.Stage) : "{x}がマテリアライズドビューのものかどうか" := x.isCached
reading_phrase tgStageIsRead (x : Tree.Stage) : "{x}が、読む文に問い合わせの結果そのものとして見えるもの（論理ビューかマテリアライズドビュー）かどうか" := x.isRead
reading_phrase pcQueryStage (k : Dependency.NodeKind) (s : Tree.Stmt) : "種別が{k}のノードの、1 つの問い合わせ{s}からなる処理" := Translate.queryStage k s
reading_phrase pcStageShape (snap : Bool) (k : Dependency.NodeKind) (s : Tree.Stmt) :
    "種別が{k}のノードの、1 つの問い合わせ{s}からなる処理がモデルに載る形（読んだ時点のテーブルとして扱うか：{snap}）" := Translate.stageOf snap k s
reading_phrase pcTargetPremise (n : Adapter.RawNode) : "対象{n}を読む時点についての、外部で確認する前提の文" := Translate.targetPremise n
reading_phrase pcAsWritten (d : Translate.Done) (q : Rel) : "{d}の問い合わせの計画{q}から、期限で行が消えることを書き加える前のもの" note "書き加えていなければ、同じ計画。" := d.asWritten q
reading_phrase pcShown (vs : Core.Views) (x : Translate.Done × Tree.Converted) : "後のノードが定義に置き換えて読むビューの並び{vs}に、読み終えたノードと変換の結果の組{x}がビューならそれを加えたもの（期限で行が消えることは書き加えない）" := Translate.shown vs x
reading_phrase pcCachedFault (inputs : List String) (done : List Translate.Done) (cs : List Tree.Converted) :
    "ノード{done}（変換の結果は{cs}、外部の入力テーブルは{inputs}）のうち、マテリアライズドビューがあるために変換を断る理由（断らなければ値なし）" := Translate.cachedFault? inputs done cs
reading_phrase viewBases (done : List Translate.Done) : "ノード{done}のビューごとの、もとのテーブルの名前" := Translate.viewBases done
reading_phrase openedNames (m : List (String × List String)) (reads : List String) : "名前{reads}のうちのビューを{m}に従って開いた、もとのテーブルの名前" := Translate.opened m reads
reading_phrase writtenOnce (n : Adapter.RawNode) : "{n}のテーブルを、1 回の実行が 1 つの文で書くかどうか" := Translate.writtenOnce n

end Flowtract.Words
