import Flowtract.Words.Sql
import Flowtract.Pipeline
import Flowtract.Adapter
import Flowtract.Adapter.Dbt
import Flowtract.Proto.Decode
import Flowtract.GoogleSql.DmlEquiv
import Flowtract.Translate.Faithful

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

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Pipeline

/-! ## The SQL model -/

reading_noun evalResult : "式の評価結果"
  note "SQL の値か、エラーの種類のどちらか。" := Res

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
reading_phrase mergeRows' (keys : List Nat) (pre src : Table) :
    "{pre}を、{keys}の位置の列をキーとして{src}で更新し、一致しなかった結果の行を足した行" := mergeRows keys pre src
reading_phrase updatedBy (m : UpdateMethod) (pre q : Table) (o : Outcome Table) :
    "{o}は、{pre}に{q}を{m}で適用したときに許される結果である" := Updated m pre q o
reading_phrase updateRun (run : Outcome Table → Prop) (m : UpdateMethod) (pre : Table) (o : Outcome Table) :
    "{o}は、{pre}に対する増分実行として許される結果である（増分クエリの結果として{run}が許すもののうち、成功ならそれを{m}で適用した結果、失敗か停止しない実行ならそのまま）"
  note "増分クエリが失敗するか終わらないときは、更新方式を適用せず、その失敗・停止しないことがそのまま実行の結果になる。" := UpdateRun run m pre o
reading_phrase dagMeaning {α : Type} (sem : String → α → Semantics Database Table) (nodes : List (String × α)) (target : String) :
    "{sem}で解釈した{nodes}を順に実行したあとの、{target}の結果の意味" := dagSem sem nodes target
reading_phrase pipelineNodesOf {α : Type} (resolve : Digest → Option α) (closure : List (String × Digest)) :
    "{closure}の各ノードを{resolve}で定義に置き換えた並び（一部の定義を引けなければ値なし）" := pipelineNodes resolve closure
reading_phrase conformsTo (cat : Pipeline.Catalog) (db : Database) : "{db}は{cat}の各テーブルを持ち、その各行は列の型に合う" := Conforms cat db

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

reading_noun protoMessage : "メッセージ"
  note "プロトコルバッファのメッセージ 1 つ。型の名前と、ワイヤ上に現れたフィールドの並び。" := Proto.Msg

/-! ## Fully applied meanings: one run with its input and its result -/

reading_phrase nodeRuns {α : Type} (sem : α → Semantics Database Table) (n : String) (P : NodeProgram α) (db : Database) (o : Outcome Table) :
    "{o}は、{sem}でクエリを解釈したとき、名前{n}のノード{P}を{db}に対して実行した結果として許される"
  note "増分更新のノードでは、許されるどの実行（増分実行と、許されるなら全件更新）の結果も許される。" := nodeSem sem n P db o
reading_phrase dagRuns {α : Type} (sem : String → α → Semantics Database Table) (nodes : List (String × α)) (target : String) (db : Database) (o : Outcome Table) :
    "{o}は、{sem}で解釈した{nodes}を{db}に対して順に実行したときの、{target}について許される結果である" := dagSem sem nodes target db o
reading_phrase stmtRuns {α : Type} (sem : α → Semantics Database Table) (s : Dml.Stmt α) (db : Database) (O : Outcome Database) :
    "{O}は、{sem}でクエリを解釈して、文{s}を{db}に対して実行したときに許される結果である" := Dml.Stmt.Sem sem s db O
reading_phrase writtenTo (db : Database) (n : String) (o : Outcome Table) :
    "{o}を{db}の{n}に書き込んだ、データベースについての結果" := Dml.written db n o

/-! ## More of the pipeline and of the reading -/

reading_phrase keyMatches (keys : List Nat) (t s : Row) : "{t}と{s}は、{keys}の位置の列のキーで一致する"
  note "キーのどの列でも、両方の値が NULL でなく等しい。NULL は何とも一致しない。" := matchesKey keys t s = true
reading_phrase mergeConflicts (keys : List Nat) (pre src : Table) : "{pre}の中に、{keys}の位置の列のキーで{src}の 2 行以上と一致する行がある"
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

reading_phrase closureFails (g : Dependency.Graph) (root : String) (S : List String) :
    "{S}は、{g}の中の{root}の依存閉包としての検査に落ちる" := Dependency.checkClosure g root S = false
reading_phrase reachOf (g : Dependency.Graph) (root n : String) : "{g}で、{root}から{n}へ宣言された依存を 0 回以上たどって届く" := Dependency.Reach g root n
reading_phrase programOfQuery {α : Type} (q : α) : "{q}だけを作成のクエリとする、増分の宣言の無いノードの定義" := NodeProgram.table q
reading_phrase programMk {α : Type} (c : α) (inc : Option (Incremental α)) : "作成のクエリ：{c}と増分実行の宣言：{inc}からなるノードの定義" := NodeProgram.mk c inc
reading_phrase jsonObj (fs : List (String × Adapter.Json)) : "キーと値の組：{fs}からなる JSON のオブジェクト" := Adapter.Json.obj fs
reading_phrase jsonArr (items : List Adapter.Json) : "要素：{items}からなる JSON の配列" := Adapter.Json.arr items
reading_phrase jsonStr (s : String) : "JSON の文字列{s}" := Adapter.Json.str s
reading_noun adapterReading : "成果物の読み取り結果の全体"
  note "検証の対象になる読み取り結果、実行先、形式の版、ツールの版が確認済みかどうか、成果物の不備、対応範囲外の理由、付帯情報、注記、2 つのコンパイル結果のコードが同じ増分更新のノードの名前、警告（外で確認すべきこと）。" := Adapter.Reading
reading_phrase readingMalformed (r : Adapter.Reading) : "{r}の、成果物の不備の一覧" := r.malformed
reading_noun keyRule : "読み取りの規則のキーの定義" := Adapter.Field
reading_noun dbtCompiled : "dbtのコンパイル結果1つ" := Adapter.Dbt.Compiled
reading_phrase dbtManifest (c : Adapter.Dbt.Compiled) : "{c}の manifest.json の値（無ければ値なし）" := c.manifest

end Flowtract.Words
