import Flowtract.Words.EngineNames
import Flowtract.Translate.Artifact
import Flowtract.GoogleSql.Resolved.Accepted
import Flowtract.Verify.InputPremises

/-!
# Flowtract.Words.EngineArtifact — words for the propositions that tie a translation to its artifact

The definitions named by the propositions of `Flowtract.Translate.Artifact`,
`Flowtract.GoogleSql.Resolved.Accepted` and of the reading rules added with them, and the names of
their variables. Written after reading each definition, as in `Flowtract.Words.Engine`.
-/

open Flowtract Flowtract.GoogleSql Flowtract.Pipeline

namespace Flowtract.Words

/-! ## A translation and its artifact -/

reading_phrase stepReading (i : Translate.StepInput) : "{i}の成果物についての、操作 read の答え"
  note "translate と verify は、成果物を必ずこの答えを通して読む。" := i.reading
reading_phrase stepReadInput (i : Translate.StepInput) : "{i}の成果物とコマンドライン" := i.read
reading_phrase readOptionsOf (o : List (String × String)) : "{o}のうち、操作 read が使うもの" := Translate.readOptions o
reading_phrase nodeOutReads (n : Translate.NodeOut) : "{n}のクエリが読むテーブルの一覧" := n.reads
reading_phrase nodeOutQuery (n : Translate.NodeOut) : "{n}のクエリ" := n.query
reading_phrase nodeOutTables (n : Translate.NodeOut) : "{n}の解析に渡したテーブルの並び" := n.tables
reading_phrase translationOrder (t : Translate.Translation) : "{t}の依存閉包の並び" := t.order
reading_phrase translationPremises (t : Translate.Translation) : "{t}の、外部で確認する前提の一覧" := t.readingPremises
reading_phrase analyzeRequestWords (ds : Proto.Descriptors) (tables : List Schema.Table) (node sql : String) :
    "ノード{node}の SQL：{sql}を、テーブル：{tables}のもとで解析する要求（型の表は{ds}、作れなければその理由）"
  := Translate.analyzeRequestOf ds tables node sql
reading_phrase requestId (r : Translate.Request) : "{r}の識別名" := r.id
reading_phrase analysedOf (ds : Proto.Descriptors) (rs : List Translate.Response) (n : Translate.NodeOut) :
    "{n}の文は、{rs}にある、そのノードの解析の要求への答えを、{ds}に照らして読んだものである"
  note "答えは要求の識別名で引く。文は、解析に渡したテーブルをどれも走査している。"
  := Translate.Analysed ds rs n
reading_phrase extractionProducer (e : Adapter.Extraction) : "{e}を書いたツールの名前と版" := e.producer

reading_phrase translateStepOf (sha : ByteArray → String) (i : Translate.StepInput) : "{i}についての変換の 1 段の答え（SHA-256 は{sha}で求める）"
  note "解析器への次の要求か、実行の終わりのどちらか。" := Translate.step sha i
reading_phrase translateStepDone (f : Cli.Format) (toFile : Bool) (t : Translate.Translation) :
    "変換{t}を渡して終わる答え（出力の形式は{f}、ファイルへ書くかどうかは{toFile}）" := Translate.StepOutput.done f toFile t
reading_noun analyzerRequestWord : "解析器への要求" := Translate.Request

/-! ## The reading rules -/

reading_noun noInterferenceText : "依存閉包の外からの干渉が無いという前提の文" := Adapter.noInterferencePremise
reading_noun readingOnlyText : "読み取りだけが成功したことを述べる最初の文" := Adapter.readingOnlySentence
reading_phrase deliveredMessageOf (r : Adapter.ReadReport) : "{r}を届けるときの文" := r.deliveredMessage
reading_phrase outsidePremisesOf (r : Adapter.Reading) : "{r}についての、外部で確認する前提の一覧" := Adapter.outsidePremises r
reading_phrase unacceptedOf (table : List Adapter.Field) (v : Adapter.Json) :
    "{v}に、キーの表{table}に照らして受け付けられないものがある"
  note "オブジェクトでないか、表に無いキーを持つか、意味を定めていない機能のキーが既定値以外の値を持つ。"
  := Adapter.Unaccepted table v
reading_phrase dataformNestedObjects (t : Adapter.Json) : "Dataform のテーブル{t}の中の、キーを調べるオブジェクトの一覧（キーの表と値の組）"
  note "target、canonicalTarget、dependencyTargets の要素、actionDescriptor、その columns の要素。"
  := Adapter.Dataform.nestedObjects t
reading_phrase dbtNestedObjects (e : Adapter.Json) : "dbt のモデル{e}の中の、キーを調べるオブジェクトの一覧（キーの表と値の組）"
  note "depends_on と、columns の各列の記述。" := Adapter.Dbt.nestedObjects e
reading_phrase dataformWithVersion (j : Adapter.Json) (v : String) : "{j}のツールの版の値だけを{v}に置き換えた文書"
  := Adapter.Dataform.withVersion j v
reading_phrase namesVersionOf (s : String) : "{s}が版の表記として読めるか（数字を含むか）の判定値" := Adapter.namesVersion s
reading_phrase dbtVersionOf (m : Adapter.Json) : "dbt のマニフェスト{m}に書かれた版" := Adapter.Dbt.version m
reading_noun dbtConfirmedVersions : "調べた dbt の版の一覧" := Adapter.Dbt.confirmedVersions

/-! ## Accepted statements -/

reading_noun scanColWord : "走査の列" := GoogleSql.Resolved.ScanCol
reading_phrase listPrefixOf {α : Type} [BEq α] (a b : List α) : "{b}が{a}で始まるかの判定値" := a.isPrefixOf b
reading_phrase shapeArray (es : List Schema.Shape) : "要素の値の形が{es}の配列の形" := Schema.Shape.array es

reading_phrase scanListed (s : GoogleSql.Resolved.Scan) : "{s}が読むテーブルの列の一覧" := s.listed
reading_phrase scanReads (s : GoogleSql.Resolved.Scan) : "{s}の式（絞り込みの条件と計算する列）が読む列の識別番号の一覧" := s.reads
reading_phrase scanComputedIds (s : GoogleSql.Resolved.Scan) : "{s}が計算する列の識別番号の一覧" := s.computedIds
reading_phrase hasValueOf (t : Schema.Table) (c : GoogleSql.Resolved.ScanCol) : "{c}は、{t}の、値の意味論が扱う型の列である"
  note "いま扱うのは、INT64 と BOOL の列（REPEATED と照合順序つきを除く）である。" := GoogleSql.Resolved.HasValue t c
reading_phrase agreesOf (t : Schema.Table) (c : GoogleSql.Resolved.ScanCol) : "{c}は、{t}の宣言の列と、名前と型で一致する"
  := GoogleSql.Resolved.Agrees t c
reading_phrase internalNameOf (s : String) : "{s}が空か、解析器が内部で付けた名前（$ で始まる）かの判定値" := GoogleSql.Resolved.internalName s
reading_phrase classicNameOf (s : String) : "{s}が、英字か _ で始まり英数字と _ だけの名前かの判定値" := GoogleSql.Resolved.classicName s
reading_phrase nameKeyOf (s : String) : "{s}を、大文字・小文字を区別せずに比べる形にした文字の並び" := Schema.nameKey s
reading_noun reservedPrefixesWord : "BigQuery が予約している列名の始まりの一覧" := GoogleSql.Resolved.reservedPrefixes

/-! ## The closure with views, the report -/

reading_phrase exactClosureOf (g : Registry) (cat : Pipeline.Catalog) (views : List (String × Query)) (nodes : List (String × ClosureNode Query)) :
    "{nodes}の全体が、{g}のもとで失敗しない範囲にあるかの判定値（テーブルの列の型は{cat}、それまでのビューは{views}）"
  note "テーブルは全件置換で、どのクエリも、ビューを通して読んだものが、結果の 1 つに決まる範囲にある。"
  := exactClosure g cat views nodes
reading_phrase runClosureOf (sem : Query → Semantics Database Table) (reads : Query → List String) (unf : Query → Query)
    (views : List (String × Query)) (nodes : List (String × ClosureNode Query)) (db : Database) (o : Outcome Database) :
    "閉包{nodes}を入力{db}で実行した結果として{o}が許される（クエリの解釈は{sem}、読むテーブルは{reads}、絞り込みの除去は{unf}、それまでのビューは{views}）"
  := RunClosure sem reads unf views nodes db o
reading_phrase requiredNamesOf (t : Schema.Table) : "{t}の、値のモデルに残る REQUIRED の列の名前の一覧" := t.requiredNames
reading_phrase itemsJsonOf (i : Verify.Input) (r : Report) (k : Verify.ItemKind) : "{i}の検証の報告{r}に{k}として並ぶ項目（JSON の値）"
  := Verify.itemsJson i r k
reading_phrase inputSchemaPremise (t : Schema.Table) : "実際のテーブルが宣言{t}のとおりであるという前提" := OutsidePremise.inputSchema t
reading_phrase premiseJsonOf (p : OutsidePremise) : "報告に書いた前提{p}" := Verify.premiseJson p

/-! ## Names of variables -/

reading_names Flowtract.Dependency.checkClosure_disjoint : "root" => "起点の名前", "nd" => "依存グラフのノード", "S" => "依存の順", "s" => "ソースの名前"
reading_names Flowtract.Translate.step_reading_delivered : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "tr" => "対象の報告"
reading_names Flowtract.Translate.refused_reading_never_translated : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_closure_exact : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "refs" => "SQL参照の算出関数", "d" => "識別値の計算"
reading_names Flowtract.Translate.step_reads_declared : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_request_of_compiled_sql : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表", "raw" => "成果物のノード", "sql" => "コンパイル済みSQL"
reading_names Flowtract.Translate.step_closure_supported : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_no_incremental : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_combination_checked : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "inv" => "読み取りの呼び出し"
reading_names Flowtract.Translate.step_noInterference_listed : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_calls_defined : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "x" => "関数の呼び出し"
reading_names Flowtract.Adapter.missing_result_judged : "inv" => "コマンドの呼び出し", "t" => "対象の指定", "x" => "ノードの名前", "C" => "依存閉包"
reading_names Flowtract.Adapter.outside_never_rejects : "same" => "増分も作成も同じSQLのノード", "t" => "対象の指定", "x" => "ノードの名前", "C" => "依存閉包"
reading_names Flowtract.Adapter.deliveredMessage_first : "rep" => "読み取りの報告", "rest" => "続きの文"
reading_names Flowtract.Adapter.Dataform.table_nested_key_unsupported : "table" => "キーの表", "t" => "テーブルの要素", "v" => "中のオブジェクト"
reading_names Flowtract.Adapter.Dbt.model_nested_key_unsupported : "map" => "名前の対応表", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "table" => "キーの表", "e" => "モデルの要素", "v" => "中のオブジェクト"
reading_names Flowtract.GoogleSql.Resolved.convert_values : "schemas" => "入力テーブルの宣言一覧", "col" => "走査の列", "id" => "列の識別番号", "t" => "走査するテーブルの宣言", "o" => "出力の列"
reading_names Flowtract.GoogleSql.Resolved.derived_names_ordinary : "cs" => "出力の列", "p" => "予約された始まり"
reading_names Flowtract.Pipeline.exactClosure_run_det : "env" => "評価環境", "nodes" => "閉包のノード", "cat" => "テーブルの列の型", "views" => "先行のビュー", "db" => "元の入力データ", "db'" => "並び順だけ違う入力データ", "o" => "実行の結果", "o'" => "もう一方の結果", "d'" => "もう一方の入力データ"
reading_names Flowtract.Pipeline.expectedTables_complete : "names" => "列名の求め方", "nodes" => "閉包のノード", "cat" => "テーブルの列の型", "es" => "期待するスキーマの一覧"
reading_names Flowtract.Pipeline.typeNode_same_columns : "cat" => "テーブルの列の型", "os" => "作成のクエリの出力の列の型", "inc" => "増分更新の宣言", "n" => "ノードの名前", "P" => "ノードの定義", "r" => "全件更新のクエリ"

end Flowtract.Words
