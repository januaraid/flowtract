import Flowtract.Words.EngineNames

/-!
# Flowtract.Words.EngineArtifact — words for the propositions that tie a translation to its artifact

The definitions named by the propositions of `Flowtract.Translate.Artifact`,
`Flowtract.GoogleSql.Resolved.Accepted` and of the reading rules added with them, and the names of
their variables. Written after reading each definition, as in `Flowtract.Words.Engine`.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Pipeline

namespace Flowtract.Words

/-! ## A translation and its artifact -/

reading_phrase stepReading (i : Translate.StepInput) : "{i}の成果物についての、操作 read の答え"
  note "translate と verify は、成果物を必ずこの答えを通して読む。" := i.reading
reading_phrase stepReadInput (i : Translate.StepInput) : "{i}の成果物とコマンドライン" := i.read
reading_phrase readOptionsOf (o : List (String × String)) : "{o}のうち、操作 read が使うもの" := Translate.readOptions o
reading_phrase requestId (r : Translate.Request) : "{r}の識別名" := r.id
reading_phrase extractionProducer (e : Adapter.Extraction) : "{e}を書いたツールの名前と版" := e.producer

reading_phrase translateStepOf (sha : ByteArray → String) (i : Translate.StepInput) : "{i}についての変換の 1 段の答え（SHA-256 は{sha}で求める）"
  note "解析器への次の要求か、実行の終わりのどちらか。" := Translate.step sha i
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

reading_phrase listPrefixOf {α : Type} [BEq α] (a b : List α) : "{b}が{a}で始まるかの判定値" := a.isPrefixOf b
reading_phrase shapeArray (es : List Schema.Shape) : "要素の値の形が{es}の配列の形" := Schema.Shape.array es

reading_phrase nameKeyOf (s : String) : "{s}を、大文字・小文字を区別せずに比べる形にした文字の並び" := Schema.nameKey s

/-! ## The closure with views, the report -/

reading_phrase itemsJsonOf (i : Verify.Input) (r : Report) (k : Verify.ItemKind) : "{i}の検証の報告{r}に{k}として並ぶ項目（JSON の値）"
  := Verify.itemsJson i r k
reading_phrase inputSchemaPremise (t : Schema.Table) : "実際のテーブルが宣言{t}のとおりであるという前提" := OutsidePremise.inputSchema t
reading_phrase premiseJsonOf (p : OutsidePremise) : "報告に書いた前提{p}" := Verify.premiseJson p

/-! ## Names of variables -/

reading_names Flowtract.Dependency.checkClosure_disjoint : "root" => "起点の名前", "nd" => "依存グラフのノード", "S" => "依存の順", "s" => "ソースの名前"
reading_names Flowtract.Translate.refused_reading_never_translated : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_closure_exact : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "refs" => "SQL参照の算出関数", "d" => "識別値の計算"
reading_names Flowtract.Translate.step_reads_declared : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_combination_checked : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "inv" => "読み取りの呼び出し"
reading_names Flowtract.Translate.step_noInterference_listed : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Adapter.missing_result_judged : "inv" => "コマンドの呼び出し", "t" => "対象の指定", "x" => "ノードの名前", "C" => "依存閉包"
reading_names Flowtract.Adapter.outside_never_rejects : "same" => "増分も作成も同じSQLのノード", "t" => "対象の指定", "x" => "ノードの名前", "C" => "依存閉包"
reading_names Flowtract.Adapter.deliveredMessage_first : "rep" => "読み取りの報告", "rest" => "続きの文"
reading_names Flowtract.Adapter.Dataform.table_nested_key_unsupported : "table" => "キーの表", "t" => "テーブルの要素", "v" => "中のオブジェクト"
reading_names Flowtract.Adapter.Dbt.model_nested_key_unsupported : "map" => "名前の対応表", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "table" => "キーの表", "e" => "モデルの要素", "v" => "中のオブジェクト"
reading_names Flowtract.Pipeline.expectedTables_complete : "names" => "列名の求め方", "nodes" => "閉包のノード", "cat" => "テーブルの列の型", "es" => "期待するスキーマの一覧"
reading_names Flowtract.Pipeline.typeNode_same_columns : "cat" => "テーブルの列の型", "os" => "作成のクエリの出力の列の型", "inc" => "増分更新の宣言", "n" => "ノードの名前", "P" => "ノードの定義", "r" => "全件更新のクエリ"

end Flowtract.Words
