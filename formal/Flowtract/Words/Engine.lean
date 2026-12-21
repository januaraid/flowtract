import Flowtract.Words.Sql
import Flowtract.Pipeline
import Flowtract.GoogleSql.Run
import Flowtract.GoogleSql.Exact
import Flowtract.Adapter
import Flowtract.Adapter.Dbt
import Flowtract.GoogleSql.Resolved.Convert
import Flowtract.Proto.Decode
import Flowtract.GoogleSql.DmlEquiv
import Flowtract.Translate.Sound
import Flowtract.Translate.Model

/-!
# Flowtract.Words.Engine — words for the definitions of the verification engine

What the definitions of the engine are called in a reading: the SQL model (`Flowtract.GoogleSql`),
the model of a pipeline (`Flowtract.Pipeline`), the reading of compiled artifacts
(`Flowtract.Adapter`), the dependency graph (`Flowtract.Dependency`) and the conversion of the
analyzer's answer (`Flowtract.GoogleSql.Resolved`, `Flowtract.Proto`). Each entry was written after
reading its definition; the words say what the definition means as far as a reader needs it
to follow a sentence, and the definition itself is one step away in the list of terms. The
words for SQL values, rows, tables and the requirement statements are in
`Flowtract.Words.Sql`, those of a verification in `Flowtract.Words`.

Two fields of different structures that mean nearly the same thing get different words
(`RawNode.name` is the name as read from the artifact, `Dependency.Node.name` the name of a
node of the graph), because two templates that read alike are refused by the vocabulary.
-/

namespace Flowtract.Words

open Flowtract Flowtract.GoogleSql Flowtract.Pipeline

/-! ## The SQL model -/

reading_noun evalResult : "式の評価結果"
  note "SQL の値か、エラーの種類のどちらか。" := Res
reading_noun sqlErrorKind : "SQLのエラーの種類"
  note "桁あふれ、存在しない列、存在しないテーブル、型の不一致、形式化されていない処理のどれか。" := SqlError
reading_phrase overflowError : "桁あふれのエラー" := SqlError.overflow
reading_noun fnRef : "関数の参照"
  note "式の中で呼び出す関数の名前と、SAFE. 付きの呼び出しかどうか。" := FnRef
reading_noun fnSpec : "登録された関数の定義"
  note "関数の名前と、その関数について登録されたシグネチャの定義の一覧など。" := FnSpec
reading_phrase fnSpecSigs (f : FnSpec) : "{f}のシグネチャの定義の一覧" := f.sigs
reading_noun sigSpec : "シグネチャの定義"
  note "関数の 1 つのシグネチャ（受け取る型の組み合わせ）について、意味、NULL の扱い、エラーの起こり方、SAFE. 版、対応状況を定めたもの。" := SigSpec
reading_phrase coreRegistry : "中核の関数登録簿"
  note "製品が標準で意味を知っている演算子・関数（+、=、<、NOT、IS NULL、ABS、AND、OR）の定義の一覧。" := Registry.core
reading_phrase registrySpecs (g : Registry) : "{g}に登録された関数の定義の一覧" := g.specs
reading_phrase registryEntry (g : Registry) (f : FnRef) (o : Signature) :
    "{g}の中の、{f}を{o}で呼び出すときに使える定義（無ければ値なし）"
  note "関数の名前がただ 1 つに決まり、そのシグネチャを受け持つ定義がただ 1 つで、それが検証に使えるときだけ値がある。" := g.entry f o
reading_phrase includesCore (g : Registry) : "{g}は、中核の関数の定義をそのまま含む"
  note "中核の関数登録簿のどの関数についても、同じ名前で同じ定義が登録されている。ほかの関数が加わっていてもよい。" := g.IncludesCore
reading_phrase propagates (g : Registry) : "{g}のどの定義も、引数のエラーを呼び出しの結果として許す"
  note "検証に使える定義はどれも、引数の評価がエラーになったとき、そのエラーを呼び出しの結果として許す。引数を評価せずに済ませる関数（IF、CASE など）を加えると成り立たなくなりうる。" := g.Propagates
reading_phrase registryApply (g : Registry) (c : Ctx) (f : FnRef) (o : Signature) (rs : List Res) (res : Res) :
    "{res}は、{g}と{c}のもとで、{f}を{o}で、引数の評価結果{rs}について呼び出したときに許される結果である"
  note "使える定義が無い呼び出しには意味を定めていない（どの結果も許すので、何も証明できない）。" := g.Apply c f o rs res
reading_phrase supportFull : "意味が完全に形式化されている" := SupportLevel.full
reading_phrase envContext (e : Env) : "{e}の実行時の文脈" := e.ctx

reading_phrase querySource (q : Query) : "{q}が読むテーブル名" := q.source
reading_phrase querySelect (q : Query) : "{q}の SELECT の式の並び" := q.select
reading_phrase queryFilter (q : Query) : "{q}の WHERE の条件" := q.filter
reading_phrase orderFree (q : Query) : "{q}には ORDER BY も LIMIT も無い"
  note "形式的な意味が定義されているのは、この形のクエリだけである。" := q.OrderFree
reading_phrase rowFits (r : Row) (s : GoogleSql.Schema) : "{r}は、{s}の各位置にその型の値を持つ"
  note "列の型の並びのどの位置についても、行にその位置の値があり、宣言された型を持つ（NULL も許す）。" := r.HasSchema s
reading_phrase exprSem (env : Env) (r : Row) (e : GoogleSql.Expr) (res : Res) :
    "{res}は、{env}のもとで{e}を{r}の上で評価したときに許される結果である" := e.Sem env r res
reading_phrase exprRun (g : Registry) (c : Ctx) (r : Row) (e : GoogleSql.Expr) :
    "{g}と{c}を使って{e}を{r}の上で計算した結果（計算しなければ値なし）"
  note "評価器による計算。計算した結果は、許される結果の 1 つである。" := e.run g c r
reading_phrase exprArityOk (e : GoogleSql.Expr) : "{e}のどの関数呼び出しも、引数の数がシグネチャに合う" := e.arityOk = true
reading_phrase exprCallErr (env : Env) (r : Row) (x : GoogleSql.Expr) (f : FnRef) (vs : List Value) (e : SqlError) :
    "{x}の中の{f}の呼び出しは、{env}のもとで{r}の上で引数の値{vs}になり、エラー{e}になりうる" := x.CallErr env r f vs e
reading_noun errorPart : "クエリの箇所"
  note "WHERE の条件、WHERE の条件が真偽値にならないこと、SELECT の何番目かの式、のどれか。" := ErrorPart
reading_phrase queryPartErr (env : Env) (q : Query) (r : Row) (p : ErrorPart) (e : SqlError) :
    "{q}の{p}は、{env}のもとで{r}の上でエラー{e}を許す" := q.PartErr env r p e
reading_phrase queryRowErr (env : Env) (q : Query) (r : Row) (e : SqlError) :
    "{q}は、{env}のもとで{r}の上でエラー{e}を許す"
  note "WHERE の条件か、SELECT のどれかの式が、その行でエラーになりうること。WHERE がその行を残すかどうかは問わない。" := q.RowErr env r e
reading_phrase queryPartExpr (q : Query) (p : ErrorPart) : "{q}の{p}の式（無ければ値なし）" := q.partExpr p
reading_phrase queryOutput (g : Registry) (c : Ctx) (q : Query) (rows : GoogleSql.Table) :
    "{g}と{c}を使って{q}を{rows}の上で計算した出力（計算しなければ値なし）" := q.output g c rows
reading_phrase queryFailsOn (g : Registry) (c : Ctx) (q : Query) (rows : GoogleSql.Table) :
    "{g}と{c}を使って計算すると、{q}は{rows}のどれかの行でエラーになる" := q.failsOn g c rows = true

/-! ## The model of a pipeline -/

reading_noun columnCatalog : "テーブルごとの列の型"
  note "テーブル名から、そのテーブルの列の型の並びを引く。無いテーブルは「値なし」。" := Pipeline.Catalog
reading_noun preState : "対象テーブルの状態"
  note "ノードのテーブルの、ある時点での有無と内容。更新前の状態にも、実行を重ねた後の状態にも使う。「値なし」はテーブルがまだ無いこと、「値あり」はあること（0 行でも「値あり」）。" := PreState
reading_noun updateMethod : "更新方式" := UpdateMethod
reading_phrase appendMethod : "追加の更新方式"
  note "増分クエリの結果の行を、既にある行にそのまま足す。重複は調べない。" := UpdateMethod.append
reading_phrase mergeMethod (keys : List Nat) : "{keys}の位置の列をキーとする、キーによる更新と追加の方式"
  note "既にある行のうちキーが一致するものを結果の行で置き換え、一致しない結果の行を足す。既にある 1 行に 2 行以上の結果の行が一致すれば実行時エラー。" := UpdateMethod.mergeByKey keys
reading_noun fullRefreshDecl : "全件更新の宣言" := FullRefresh
reading_phrase refreshAllowed : "全件更新を許す宣言"
  note "テーブルが既にあるときの実行は、全件更新にも増分実行にもなりうるので、両方を検証の対象にする。" := FullRefresh.allowed
reading_phrase refreshNever : "全件更新を禁じる宣言" := FullRefresh.never
reading_phrase programCreate {α : Type} (P : NodeProgram α) : "{P}の作成のクエリ"
  note "table・view ではこれが唯一のクエリ。増分更新のノードでは初回の作成と全件更新に使う。" := P.create
reading_phrase incQuery {α : Type} (inc : Incremental α) : "{inc}の増分クエリ" := inc.query
reading_phrase incMethod {α : Type} (inc : Incremental α) : "{inc}の更新方式" := inc.method
reading_phrase incFullRefresh {α : Type} (inc : Incremental α) : "{inc}の全件更新の宣言" := inc.fullRefresh
reading_phrase incRefresh {α : Type} (inc : Incremental α) : "{inc}の全件更新専用クエリ" := inc.refresh
reading_phrase refreshQuery {α : Type} (P : NodeProgram α) (inc : Incremental α) :
    "{inc}のもとで{P}が全件更新のときに評価するクエリ"
  note "全件更新専用のクエリがあればそれ、無ければ作成のクエリ。" := P.refreshQuery inc
reading_phrase methodSupported {α : Type} (P : NodeProgram α) : "{P}の更新方式には意味が定められている"
  note "増分の宣言が無いノードと、方式が「追加」か「キーによる更新と追加」のノード。" := P.methodSupported = true
reading_phrase nodeMeaningBy {α : Type} (sem : α → Semantics Database Table) :
    "{sem}でクエリを解釈したときの、ノードの実行の意味"
  note "ノードの名前と定義を受け取り、そのノードを実行したときに許される結果を定める。増分更新のノードでは、許されるどの実行（増分実行と、許されるなら全件更新）の結果も許される。" := nodeSem sem
reading_phrase dropTable' (db : Database) (n : String) : "{db}の{n}を、まだ無いテーブルにした入力" := dropTable db n
reading_phrase withPreState (db : Database) (n : String) (pre : PreState) :
    "{db}の{n}の更新前の状態だけを{pre}に差し替えた入力" := withPre db n pre
reading_phrase mergeRows' (keys : List Nat) (pre src : GoogleSql.Table) :
    "{pre}を、{keys}の位置の列をキーとして{src}で更新し、一致しなかった結果の行を足した行" := mergeRows keys pre src
reading_phrase updatedBy (m : UpdateMethod) (pre q : GoogleSql.Table) (o : Outcome GoogleSql.Table) :
    "{o}は、{pre}に{q}を{m}で適用したときに許される結果である" := Updated m pre q o
reading_phrase updateRun (run : Outcome GoogleSql.Table → Prop) (m : UpdateMethod) (pre : GoogleSql.Table) (o : Outcome GoogleSql.Table) :
    "{o}は、{pre}に対する増分実行として許される結果である（増分クエリの結果として{run}が許すもののうち、成功ならそれを{m}で適用した結果、失敗か停止しない実行ならそのまま）"
  note "増分クエリが失敗するか終わらないときは、更新方式を適用せず、その失敗・停止しないことがそのまま実行の結果になる。" := UpdateRun run m pre o
reading_phrase dagMeaning {α : Type} (sem : String → α → Semantics Database Table) (nodes : List (String × α)) (target : String) :
    "{sem}で解釈した{nodes}を順に実行したあとの、{target}の結果の意味" := dagSem sem nodes target
reading_phrase pipelineNodesOf {α : Type} (resolve : Digest → Option α) (closure : List (String × Digest)) :
    "{closure}の各ノードを{resolve}で定義に置き換えた並び（一部の定義を引けなければ値なし）" := pipelineNodes resolve closure
reading_phrase typeDagOf (g : Registry) (cat : Pipeline.Catalog) (nodes : List (String × NodeProgram Query)) :
    "{g}のもとで、{cat}から始めて{nodes}を順に型付けしたあとのテーブルごとの列の型（型が付かなければ値なし）" := typeDag g cat nodes
reading_phrase conformsTo (cat : Pipeline.Catalog) (db : Database) : "{db}は{cat}の各テーブルを持ち、その各行は列の型に合う" := Conforms cat db
reading_phrase queryReadsOf (q : Query) : "{q}が読むテーブル名の一覧" := queryReads q
reading_phrase unfiltered (q : Query) : "{q}から WHERE の条件を外したクエリ" := queryUnfiltered q
reading_phrase asTablesOf {α : Type} (nodes : List (String × NodeProgram α)) : "{nodes}の各ノードを、テーブルのノードとして並べた閉包" := asTables nodes

/-! ## The reading of compiled artifacts -/

reading_phrase extractionContent (e : Adapter.Extraction) : "{e}の検証対象の内容" := e.content
reading_phrase extractionFramework (e : Adapter.Extraction) : "{e}の作成元フレームワーク" := e.framework
reading_phrase contentSources (c : Adapter.Content) : "{c}の宣言されたソース名の一覧" := c.sources
reading_noun rawNode : "読み取ったノード"
  note "コンパイル結果から、ノード 1 つについて読み取った内容。名前、種別、宣言された依存先、コンパイル済み SQL、増分更新の宣言、意味を定めていない宣言された機能。" := Adapter.RawNode
reading_phrase rawName (n : Adapter.RawNode) : "{n}の成果物上の名前" := n.name
reading_phrase rawKind (n : Adapter.RawNode) : "{n}の読み取った種別" := n.kind
reading_phrase rawDeclaredDeps (n : Adapter.RawNode) : "{n}の成果物上の依存先の一覧" := n.declaredDeps
reading_phrase rawCompiledSql (n : Adapter.RawNode) : "{n}の作成のクエリのコンパイル済みSQL" := n.compiledSql
reading_phrase rawIncremental (n : Adapter.RawNode) : "{n}の読み取った増分更新の宣言" := n.incremental
reading_phrase rawDeclaredUnsupported (n : Adapter.RawNode) : "{n}の意味未定義の宣言済み機能の一覧" := n.declaredUnsupported
reading_phrase rawUnsupported (n : Adapter.RawNode) : "{n}が、読み取りの時点で対応範囲の外にある理由の一覧"
  note "種別が対応していないこと、意味を定めていない宣言された機能、意味を定めていない更新。空でも、SQL が対応範囲にあるかどうかは、ここでは分からない。" := n.unsupported
reading_noun rawIncrementalDecl : "成果物記載の増分更新の宣言"
  note "コンパイル済みの増分クエリ、宣言された方式の名前とキー（書かれたまま）、それが表す更新、全件更新を許すかどうかの宣言。" := Adapter.RawIncremental
reading_phrase rawIncrementalQuery (r : Adapter.RawIncremental) : "{r}の増分クエリのコンパイル済みSQL" := r.query
reading_noun declaredKey : "宣言された一意キー"
  note "成果物に書かれたままの一意キー。宣言なし、文字列 1 つ、文字列の一覧、それ以外のどれか。" := Adapter.DeclaredKey
reading_phrase keyColumns (names : List String) : "文字列の一覧{names}として書かれた一意キー" := Adapter.DeclaredKey.columns names
reading_phrase normalizeOf (refs : String → List String) (h : Adapter.Definition → Digest) (e : Adapter.Extraction) :
    "{e}を確かめて作った共通の依存グラフ（SQL の参照は{refs}、定義の識別値は{h}で求め、欠陥があれば最初の欠陥）"
  note "内容に欠陥があれば、直さずに最初の欠陥を返す。フレームワークの種類は見ない。" := Adapter.normalize refs h e
reading_phrase jsonGet (j : Adapter.Json) (k : String) : "{j}のキー{k}の値（無ければ値なし）" := j.get? k
reading_phrase jsonGetStr (j : Adapter.Json) (k : String) : "{j}のキー{k}の文字列の値（無いか文字列でなければ値なし）" := j.getStr? k
reading_phrase jsonFields (j : Adapter.Json) : "{j}のキーと値の組の並び（オブジェクトでなければ空）" := j.fields
reading_phrase jsonBool (b : Bool) : "JSON の真偽値{b}" := Adapter.Json.bool b

/-! ## The dependency graph -/

reading_phrase kindTable : "テーブルの種別" := Dependency.NodeKind.table
reading_phrase kindView : "ビューの種別" := Dependency.NodeKind.view
reading_phrase kindIncremental : "増分更新の種別"
  note "テーブルが既にあるとき、作り直さずに、増分クエリの結果を既にある内容に適用して更新するテーブル。" := Dependency.NodeKind.incremental
reading_phrase kindOperation : "操作の種別" := Dependency.NodeKind.operation
reading_phrase kindOther (name : String) : "成果物での名前が{name}の、その他の種別"
  note "テーブル、ビュー、増分更新、操作のどれでもない種別。対応する種類として扱われることはない。" := Dependency.NodeKind.other name
reading_noun graphNode : "依存グラフのノード" := Dependency.Node
reading_phrase nodeName (n : Dependency.Node) : "{n}のノード名" := n.name
reading_phrase nodeKind (n : Dependency.Node) : "{n}の種別" := n.kind
reading_phrase nodeDeclaredDeps (n : Dependency.Node) : "{n}の宣言された依存先の一覧" := n.declaredDeps
reading_phrase nodeSqlRefs (n : Dependency.Node) : "{n}の作成のクエリ（と、別に持つ全件更新のクエリ）の中の参照の一覧" := n.sqlRefs
reading_phrase nodeIncrementalRefs (n : Dependency.Node) : "{n}の増分クエリ中の参照の一覧" := n.incrementalRefs
reading_phrase graphFind (g : Dependency.Graph) (n : String) : "{g}の中の、名前が{n}のノード（無ければ値なし）" := g.find? n
reading_phrase graphResolve (g : Dependency.Graph) (ref : String) : "{g}で参照{ref}が指す名前（ちょうど 1 つに決まらなければ値なし）" := g.resolve ref
reading_phrase graphNodes (g : Dependency.Graph) : "{g}のノードの一覧" := g.nodes
reading_phrase graphSources (g : Dependency.Graph) : "{g}のソース名の一覧" := g.sources
reading_phrase closureChecked (g : Dependency.Graph) (root : String) (S : List String) :
    "{S}は、{g}の中の{root}の依存閉包として検査に通る"
  note "名前に重複が無く、起点を含み、どのノードの SQL の参照も宣言された依存と過不足なく対応し、依存先がソースか並びの前にあり、起点が依存しないノードを含まないこと。" := Dependency.checkClosure g root S = true

/-! ## The conversion of the analyzer's answer -/

reading_noun queryStmt : "解析済みの問い合わせ文"
  note "SQL 解析器の答えから読んだ文。走査の木と、出力する列（名前と識別番号）の並び。" := GoogleSql.Resolved.QueryStmt
reading_phrase stmtScan (s : GoogleSql.Resolved.QueryStmt) : "{s}の走査の木" := s.scan
reading_phrase stmtOutput (s : GoogleSql.Resolved.QueryStmt) : "{s}の出力の列の並び" := s.output
reading_phrase convertOf (schemas : List Schema.Table) (r : GoogleSql.Resolved.QueryStmt) :
    "{schemas}のもとで{r}から変換したクエリ（断るときは理由）"
  note "「列の選択・計算 ←（絞り込み）← テーブルの走査」の形だけを受け付け、それ以外と、値の意味論が扱わない型の列を読む・出力する文は、理由をつけて断る。" := GoogleSql.Resolved.convert schemas r
reading_phrase layoutOf' (schemas : List Schema.Table) : "{schemas}から決まる、値を扱う列の配置" := GoogleSql.Resolved.layoutOf schemas
reading_phrase eraseBy {U : Type} (L : GoogleSql.Resolved.Layout) (db : GoogleSql.Resolved.FullDb U) : "{db}から、{L}が残す列だけを取り出した入力" := GoogleSql.Resolved.erase L db
reading_noun protoMessage : "メッセージ"
  note "プロトコルバッファのメッセージ 1 つ。型の名前と、ワイヤ上に現れたフィールドの並び。" := Proto.Msg

/-! ## Fully applied meanings: one run with its input and its result -/

reading_phrase nodeRuns {α : Type} (sem : α → Semantics Database Table) (n : String) (P : NodeProgram α) (db : Database) (o : Outcome GoogleSql.Table) :
    "{o}は、{sem}でクエリを解釈したとき、名前{n}のノード{P}を{db}に対して実行した結果として許される"
  note "増分更新のノードでは、許されるどの実行（増分実行と、許されるなら全件更新）の結果も許される。" := nodeSem sem n P db o
reading_phrase queryRuns (env : Env) (q : Query) (db : Database) (o : Outcome GoogleSql.Table) :
    "{o}は、{env}のもとで{q}を{db}に対して実行したときに許される結果である"
  note "ORDER BY や LIMIT のあるクエリには意味を定めておらず、どの結果も許される。" := srcSem env q db o
reading_phrase dagRuns {α : Type} (sem : String → α → Semantics Database Table) (nodes : List (String × α)) (target : String) (db : Database) (o : Outcome GoogleSql.Table) :
    "{o}は、{sem}で解釈した{nodes}を{db}に対して順に実行したときの、{target}について許される結果である" := dagSem sem nodes target db o
reading_phrase stmtRuns {α : Type} (sem : α → Semantics Database Table) (s : Dml.Stmt α) (db : Database) (O : Outcome Database) :
    "{O}は、{sem}でクエリを解釈して、文{s}を{db}に対して実行したときに許される結果である" := Dml.Stmt.Sem sem s db O
reading_phrase writtenTo (db : Database) (n : String) (o : Outcome GoogleSql.Table) :
    "{o}を{db}の{n}に書き込んだ、データベースについての結果" := Dml.written db n o

/-! ## More of the pipeline and of the reading -/

reading_phrase keyMatches (keys : List Nat) (t s : Row) : "{t}と{s}は、{keys}の位置の列のキーで一致する"
  note "キーのどの列でも、両方の値が NULL でなく等しい。NULL は何とも一致しない。" := matchesKey keys t s = true
reading_phrase mergeConflicts (keys : List Nat) (pre src : GoogleSql.Table) : "{pre}の中に、{keys}の位置の列のキーで{src}の 2 行以上と一致する行がある"
  note "キーによる更新と追加が実行時エラーになる場合。" := mergeConflict keys pre src = true
reading_phrase tablesOf {α : Type} (nodes : List (String × α)) : "{nodes}の各クエリを、増分の宣言の無いノードの定義にした並び" := tables nodes
reading_noun declaredUpdate : "宣言が表す更新"
  note "追加、キーによる更新と追加（キーの列名は成果物に書かれたまま）、形式的な意味が未定義の更新（理由つき）のどれか。" := Adapter.DeclaredUpdate
reading_phrase declaredAppend : "宣言が表す追加の更新" := Adapter.DeclaredUpdate.append
reading_phrase declaredMerge (columns : List String) : "列名{columns}をキーとする、宣言が表すキーによる更新と追加" := Adapter.DeclaredUpdate.mergeByKey columns
reading_phrase declaredOther (reason : String) : "理由{reason}により形式的な意味が未定義の更新" := Adapter.DeclaredUpdate.other reason
reading_phrase dbtUpdateOf (strategy : Option String) (key : Adapter.DeclaredKey) :
    "dbt の宣言（方式：{strategy}、キー：{key}）が表す更新" := Adapter.dbtUpdate strategy key
reading_phrase dataformUpdateOf (strategy : Option String) (key : Adapter.DeclaredKey) :
    "Dataform の宣言（方式：{strategy}、キー：{key}）が表す更新" := Adapter.dataformUpdate strategy key
reading_phrase readingExtraction (r : Adapter.Reading) : "{r}の、検証の対象になる読み取り結果" := r.extraction
reading_phrase withArtifactsOf (c : Checkers) (refs : String → List String) (h : Adapter.Definition → Digest) (store : Digest → Option Adapter.Extraction) :
    "{c}の依存グラフの読み取りを、{store}のコンパイル結果から共通の依存グラフを作る方式に差し替えたもの（SQL の参照は{refs}、定義の識別値は{h}で求める）" := Adapter.withArtifacts c refs h store
reading_phrase pathOf (g : Dependency.Graph) (a b : String) : "{g}で、{a}から{b}へ宣言された依存を 1 回以上たどって行ける" := Dependency.Path g a b
reading_noun protoDescriptors : "メッセージ型と列挙型の表"
  note "1 つのビルドの、プロトコルバッファのすべてのメッセージ型と列挙型。" := Proto.Descriptors

/-! ## Closures with views, typing, lowering, translated items -/

reading_phrase closureRuns {α : Type} (sem : α → Semantics Database Table) (reads : α → List String) (unf : α → α)
    (nodes : List (String × ClosureNode α)) (target : String) (db : Database) (o : Outcome GoogleSql.Table) :
    "{o}は、{sem}でクエリを解釈し（読むテーブル名は{reads}、絞り込みを外す変換は{unf}で求める）、{nodes}を{db}に対して順に実行したときの、{target}について許される結果である"
  note "テーブルのノードは実行時に作り直し、論理ビューのノードは何も評価せず、読まれた時点で評価する。" := closureSem sem reads unf nodes target db o
reading_phrase viewsRuns {α : Type} (sem : α → Semantics Database Table) (reads : α → List String) (unf : α → α)
    (views : List (String × α)) (a : α) (db : Database) (o : Outcome GoogleSql.Table) :
    "{o}は、{sem}でクエリを解釈し（読むテーブル名は{reads}、絞り込みを外す変換は{unf}で求める）、ビュー{views}を読む{a}を{db}に対して実行したときに許される結果である"
  note "読む側の式が、ビューの絞り込みで落ちる行の上で評価されて失敗することも許す。成功した結果は、ビューを先に評価してから読んだときのものだけである。" := withViews sem reads unf views a db o
reading_noun queryReadsFn : "クエリが読むテーブル名を求める関数" := queryReads
reading_noun queryUnfilteredFn : "クエリから WHERE の条件を外す関数" := queryUnfiltered
reading_phrase closureFails (g : Dependency.Graph) (root : String) (S : List String) :
    "{S}は、{g}の中の{root}の依存閉包としての検査に落ちる" := Dependency.checkClosure g root S = false
reading_phrase reachOf (g : Dependency.Graph) (root n : String) : "{g}で、{root}から{n}へ宣言された依存を 0 回以上たどって届く" := Dependency.Reach g root n
reading_phrase typeQOf (g : Registry) (cat : Pipeline.Catalog) (q : Query) :
    "{g}のもとで{cat}に照らした{q}の出力の列の型（型が付かなければ値なし）" := typeQ g cat q
reading_noun irPlan : "実行計画"
  note "検証用の中間表現のクエリ。テーブルを読み、条件で絞り込み、式で列を計算する 1 段の形。" := GoogleSql.IR.Plan
reading_phrase lowerQOf (g : Registry) (q : Query) : "{g}で{q}を変換した実行計画（変換できなければ値なし）" := lowerQ g q
reading_phrase lowerEOf (g : Registry) (e : GoogleSql.Expr) : "{g}で{e}を中間表現に変換した式（変換できなければ値なし）" := lowerE g e
reading_phrase irSemOf (env : Env) (p : GoogleSql.IR.Plan) : "{env}のもとでの、実行計画{p}の許される結果" := GoogleSql.IR.irSem env p
reading_phrase lowerDagOf (g : Registry) (nodes : List (String × NodeProgram Query)) :
    "{g}で{nodes}の各クエリを実行計画に変換した並び（一部を変換できなければ値なし）" := lowerDag g nodes
reading_phrase queryOrderBy (q : Query) : "{q}の ORDER BY のキーの並び" := q.orderBy
reading_phrase queryLimit (q : Query) : "{q}の LIMIT（無ければ値なし）" := q.limit
reading_phrase fnRefId (f : FnRef) : "{f}が指す関数の名前" := f.id
reading_phrase programOfQuery {α : Type} (q : α) : "{q}だけを作成のクエリとする、増分の宣言の無いノードの定義" := NodeProgram.table q
reading_phrase programMk {α : Type} (c : α) (inc : Option (Incremental α)) : "作成のクエリ：{c}と増分実行の宣言：{inc}からなるノードの定義" := NodeProgram.mk c inc
reading_phrase tableNode {α : Type} (P : NodeProgram α) : "{P}を定義とするテーブルのノード" := ClosureNode.table P
reading_phrase viewNode {α : Type} (q : α) : "{q}を定義とする論理ビューのノード" := ClosureNode.view q
reading_phrase jsonObj (fs : List (String × Adapter.Json)) : "キーと値の組：{fs}からなる JSON のオブジェクト" := Adapter.Json.obj fs
reading_phrase jsonArr (items : List Adapter.Json) : "要素：{items}からなる JSON の配列" := Adapter.Json.arr items
reading_phrase jsonStr (s : String) : "JSON の文字列{s}" := Adapter.Json.str s
reading_noun adapterReading : "成果物の読み取り結果の全体"
  note "検証の対象になる読み取り結果、実行先、形式の版、ツールの版が確認済みかどうか、成果物の不備、対応範囲外の理由、付帯情報、注記、2 つのコンパイル結果のコードが同じ増分更新のノードの名前、警告（外で確認すべきこと）。" := Adapter.Reading
reading_phrase readingMalformed (r : Adapter.Reading) : "{r}の、成果物の不備の一覧" := r.malformed
reading_noun keyRule : "読み取りの規則のキーの定義" := Adapter.Field
reading_noun dbtCompiled : "dbtのコンパイル結果1つ" := Adapter.Dbt.Compiled
reading_phrase dbtManifest (c : Adapter.Dbt.Compiled) : "{c}の manifest.json の値（無ければ値なし）" := c.manifest
reading_phrase stmtMk (output : List (String × GoogleSql.Resolved.ColId)) (scan : GoogleSql.Resolved.Scan) : "出力の列：{output}と走査の木：{scan}からなる問い合わせ文" := GoogleSql.Resolved.QueryStmt.mk output scan
reading_phrase scanProject (input : GoogleSql.Resolved.Scan) (out : List GoogleSql.Resolved.ColId) (computed : List (GoogleSql.Resolved.ColId × GoogleSql.Resolved.Expr)) :
    "{input}の各行で{computed}を計算し、{out}の列を渡す走査" := GoogleSql.Resolved.Scan.project input out computed
reading_noun translatedItem : "変換したノード"
  note "名前、解決済みの文、変換したときに使ったテーブルの宣言、変換後のクエリ、導出した出力の列。" := Translate.Item
reading_phrase itemName (it : Translate.Item) : "{it}の変換したノード名" := it.name
reading_phrase schemasAfterOf (sources : List Schema.Table) (items : List Translate.Item) :
    "{sources}に{items}のテーブルの宣言を加えた並び" := Translate.schemasAfter sources items
reading_phrase closureModelOf (items : List Translate.Item) : "{items}の、テーブルと論理ビューを区別した形式モデル" := Translate.closureModel items
reading_phrase translationModel (t : Translate.Translation) : "{t}が渡す、閉包のノードの形式モデル" := t.model

end Flowtract.Words
