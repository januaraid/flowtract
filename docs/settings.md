# Dataform・dbt の設定の扱い

`flowtract read` が、Dataform と dbt の設定をどう扱うかの一覧である。設定があるというだけでは断らない。

- **正本は形式仕様の表**（`formal/Flowtract/Adapter/Dataform.lean`、`formal/Flowtract/Adapter/Dbt.lean` の `…Fields`）で、この文書はそれを日本語で説明したものである。違いがあれば表が正しい。`read` の答えは、ノードごとに、使っている設定（`settings`）を分類と理由とともに示す。
- 分類と理由は、Dataform、dbt-core、dbt-bigquery の、調べた版（[版の一覧](reference.md#default-limits-and-the-versions-that-were-studied)）のソース、文書、実行時に送られた文の観測から、実装者が判断した。オーナーの承認は受けていない。
- `read` が受け入れることと、検証できることは違う。`translate` と `verify` は、増分更新の文と、クエリの前後に送る SQL（前後の処理、フック、`sql_header`）を 1 文ずつ読み、扱えない文があれば断る（終了コード 4）。論理ビューの前後では、行も列も変えない文（`GRANT`、説明やラベルの `ALTER`）と、監査の記録のような、どのノードも作らないテーブルに書く文だけを扱う（`REVOKE` は断る。条件は `docs/translate-guide.md` の 5 章）。

## 4 つの分類

| 分類 | `read` の答えの語 | 扱い |
| --- | --- | --- |
| 1 影響しない | `no effect` | 受け入れる |
| 2 結果に影響する | `affects the result` | クエリ、まわりの SQL（`runs`）、更新の宣言（`incremental.statement`）のどれかとして読み取り結果に載せる |
| 3 成否・順序・対象に影響する | `affects success, order or target` | 受け入れ、確かめる事実があれば警告 `setting_premise` としてノードの名前とともに挙げる |
| 4 対応しない | `not supported` | 使われていれば、そのノードを対応範囲外とする。それを必要としない対象の検証は妨げない |

表に無いキーは断る。例外は、dbt のモデルの設定と列の記述に、プロジェクトが自分で決めた名前で書いたキーである。dbt 1.x（マニフェストは v12）の成果物では受け入れ、警告 `setting_premise` でモデルとキーの名前を挙げる（分類 3）。利用者が決めたキーと dbt の設定は、成果物の中で同じ形をしていて見分けられず、アダプターの版も成果物に無い。そこで、使っている dbt のどこも（dbt 自身、アダプター、テーブルを書くときに動くマクロ）そのキーを読まず、テーブルを作るかどうか、いつ、何から、何を作るかを、そのキーが決めないことは、外で確認する。調べた版は、dbt-core 1.12.8 と dbt-bigquery 1.12.5 だけである。1.x のほかの版は、調べていない。設定を読む書き方を正規表現で探した範囲（dbt-core 1.0.9、1.3.8、1.5.12〜1.12.8、dbt-bigquery 1.0.0〜1.11）では、モデルについて読まれるのに表に無いキーは見つからなかったが、名前を計算で作る読み方は、この探し方では見つからない。調べた版が、ほかの種類のノード（シード、スナップショット、関数、Python のモデル、テスト）でだけ読むキーなら、警告はそのことを言う。dbt 2 が同じ名前の設定を定めているキー（`category`、`location`、`schedule`、`compute` など。`Dbt.laterKeys`）なら、警告は、dbt 2 に上げるとキーの意味が変わることも言う。ほかの系列（dbt 2 など）では、知らないキーは断る。dbt 2 が定めている名前のキーは、値が空なら断らない。一時的（ephemeral）なモデルだけは、どの系列でも、知らないキーを警告とともに受け入れる（「一時的なモデル」の行）。

値の型が違えば、そのキーが無いものとは読まずに断る。成果物、ノード、その設定のいちばん外側のキーなら「使えない」（3）、その中のオブジェクト（フック、契約、契約の制約、列の記述、`partition_by` など）のキーなら「対応範囲の外」（4）である。外側のキーは成果物を読むのに要る形であり、内側のキーは 1 つのノードの設定だからである。そのため、一覧でない `constraints` は、モデルのものなら 3、列のものなら 4 になる。

## 文にそのまま書き込まれる値

条件、キー、`OPTIONS` の値、契約の型と制約などを、ツールは、書かれた文字列のまま自分の文に入れる。その場所を終わらせうる文字列は断る（4）。空のもの、`;` を含むもの、引用符・括弧・注釈が中で閉じていないもの、開いていない括弧を閉じるものである。Dataform の前後の SQL、操作の SQL、`incrementalPredicates` では、空白だけではないのに目に見える ASCII の文字を含まないもの（U+00A0 だけのものなど）も断る。ツールが送らないことがあるからである。引用符の中に、BigQuery が受け付けない `\` の書き方（`\q`、`\x`、`\ud800` など）があるものも断る。同じ設定が `OPTIONS` に 2 度書かれることになる宣言（`partitionExpirationDays` と `additionalOptions` の `partition_expiration_days` など）と、キーが重なる `labels` も断る。末尾に `--` の注釈を書くなら、改行を付ける。Dataform の `where` と `updatePartitionFilter` では、ツールが改行を書くので、付けなくてよい。

分割、クラスタ化、`OPTIONS`、契約の列と主キーは、テーブルかビューを作る文の形に書いて、クエリと一緒に解析器に渡す（`RawNode.wholeText`）。BigQuery がどの実行でも断る書き方のうち、解析器も断るもの（逆引用符の無い予約語、名前の付いた主キー、2 つの主キー、無い列、
無い型など）は、そこで断る（4）。ビューの契約の列の型も同じである。解析器が断らないもの（配列の `NOT NULL`、5 つ以上のクラスタ化の列、配列か FLOAT64 の主キー、STRING の列による分割など）には、規則がある。クエリは 1 行目から始まるので、解析器の述べる行の番号は、クエリの中の行である。1 行目には、設定から書いた部分もある。
`assess` は、この文だけが断られたとき、クエリをそのまま解析し直し、列と使っているものを答え、設定か出力の列の名前を理由に挙げる。

モデルの文に現れない場所では、形も決まっている。

| 場所 | 受け付ける形 |
| --- | --- |
| Dataform の `additionalOptions`、dbt の `max_staleness`、`expiration_timestamp` | そのオプションが受け付ける種類の、1 つの値（下の表） |
| dbt の `hours_to_expiration` | 1 以上の整数（0 では、作ったテーブルがすぐに消える）。マテリアライズドビューでは、dbt が計算に使うので、引用符の無い 0 より大きい数 |
| dbt の `refresh_interval_minutes`、`partition_expiration_days` | 0 より大きい数 |
| dbt の `require_partition_filter`、`enable_change_history`、`enable_refresh` | 真偽値 |
| dbt の `kms_key_name` | `projects/…/cryptoKeys/…` の形で、引用符も `\` も含まない文字列 |
| 強制される契約の列（ビューも） | 名前 1 つと、型 1 つ |
| 強制される契約の主キーと外部キー | 名前だけ。外部キーの `expression` は `テーブル (列, …)`。データセットの無い参照先と、主キーを宣言しない、同じプロジェクトのモデルへの参照は断る。依存先に挙げずに同じプロジェクトのテーブルを参照するもの（`to: ref('モデル')` と書く）、同じ名前の制約が 2 つあるもの、文が加えるキーの規則（`docs/translate-guide.md`）に合わないもの（同じテーブルやほかのプロジェクトへの参照、2 度書いた列、違う型など）も断る。ほかの参照先に主キーがあることは、外部で確認する前提になる。主キーの `expression` は空。外部キーがあれば、キーか制約についてのフック、列を消すか名前か型を変えるフック、`EXECUTE IMMEDIATE` か `CALL` のあるフックは断る。行がキーを守ることは、正常実行の証明で示す（`docs/translate-guide.md` の、キーの宣言の項） |
| dbt の関数（契約だけで扱う JavaScript・Python・集約関数でも）の引数と結果 | 名前 1 つと、型 1 つ。引数の型は `ANY TYPE` でもよい |
| dbt の関数の本体（JavaScript、Python） | `r'''` と `'''` の間に書いて、1 つの文字列になるもの |
| dbt の Python の関数の `runtime_version`、`entry_point`、`packages` | 引用符も `\` も含まない文字列 |
| dbt のシードの `column_types` | 型 1 つ |
| dbt のデータベース、スキーマ、テーブルの名前（最新の版のためのビューの名前も） | `.`、引用符、`$`、`\`、`*`、制御文字（改行など）を含まない文字列。ソースのテーブルの名前は、最後の 1 文字が `*` でもよい（ワイルドカードテーブル） |

ツールは `OPTIONS` の値も書かれたとおりに文に入れるので、文字列の値には、文字列の中にも引用符が要る（`"description": "'orders of the shop'"`）。引用符が無ければ、テーブルを作る文がどの実行でも失敗する。引用符の無い 1 語（`orders`）だけは、BigQuery が `description` と `friendly_name` で受け付ける。

dbt の設定は、dbt がその種類のモデルについて送るものだけを調べる。たとえば `max_staleness`、`expiration_timestamp`、`refresh_interval_minutes`、`enable_refresh` を送るのは、マテリアライズドビューだけである。

| オプション | 受け付ける値 |
| --- | --- |
| `kms_key_name` | `'projects/…/cryptoKeys/…'` の形の文字列 1 つ |
| `description`、`friendly_name`、`default_rounding_mode` | 引用符で囲んだ文字列 1 つ。テーブルの説明は 16,384 文字まで、列の説明は 1,024 文字まで（ほかの場所に書く説明も）。`OPTIONS` に書いた説明に `\` があれば、長さは数えない |
| `labels` | `[('team', 'sales'), …]`。組は `STRUCT('team' AS key, 'sales' AS value)` とも書ける。計算した文字列は BigQuery が拒むので断る。64 組まで。同じキーは 1 度だけ。キーと値は、BigQuery が許すもの |
| `enable_change_history`、`require_partition_filter`、`enable_refresh`、`allow_non_incremental_definition` | `true` か `false` |
| `partition_expiration_days`、`refresh_interval_minutes` | 0 より大きい数。指数の書き方は読まない |
| `expiration_timestamp` | `TIMESTAMP '…'` か、`TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL 30 DAY)` の形（0 は断る） |
| `max_staleness` | `INTERVAL 4 HOUR` か `INTERVAL '4:0:0' HOUR TO SECOND` の形。文字列は、書いた部分の並びに合うもの。負の長さは断る |

どのオプションにも `NULL` は書ける（BigQuery は、そのオプションを無視する）。関数の呼び出しを含む式（`CONCAT(…)`、`TIMESTAMP('…', 'UTC')` など）と、`\` のある文字列は、Flowtract が計算しないので、値を挙げて、外で確認する前提とする。値がその場で分かるのに種類が違うものは断る。

dbt が 2 度送るもののために、次のものは断る（4）。

- 契約を強制するモデルの、テーブルを変えうる文（一時的なもののほかの `CREATE`、`INSERT`、`DELETE` など）を持つ `sql_header`。dbt は、列を比べる問い合わせの前にも送る。フックに書けば、1 回だけ送られる。
- 契約を強制するモデルの、`_dbt_max_partition` を使うクエリ。列を比べる問い合わせには、この変数の宣言が無いので、実行が失敗する。代わりの書き方: `{{ this }}` から最大値を求めるサブクエリ。
- 最新の版のモデルの、テーブルを読むか変える文か、一時的な関数を持つ `sql_header`（BigQuery は、一時的な関数のあるジョブでビューを作らせない）と、`enable_change_history: true`。dbt は、版の付かない名前のビューにも同じ設定を使う。マテリアライズドビューの `sql_header` は、このビューと一緒にだけ送られるので、何が書かれていても断る。`latest_version_pointer` の `enabled` を `false` にすれば、ビューは書かれない。

マテリアライズドビューでは、dbt は `config` の説明を `OPTIONS` に、モデルの `description` を API で送るので、`relation` が真なら、どちらも 16,384 文字までである。

dbt が `OPTIONS` に正しく書けないものも断る。`persist_docs` の `relation` が真のときの、テーブルの説明の中の U+FFFF より後ろの文字（絵文字、一部の漢字）と、文字列でないラベルとタグの値（`labels`、`resource_tags`。`labels_from_meta` では、`meta` の値も。`priority: 1` は `priority: '1'` と書く）、1 以上の整数でない `hours_to_expiration` である。BigQuery が許さないラベルも断る（Dataform の `bigquery.labels` も）。キーと値は 63 文字まで、ASCII では小文字、数字、`_`、`-` だけ、キーは文字で始まり、1 つのテーブルに 64 個までである。`labels_from_meta` では、`meta` の `Sales Team` のような値がこれに当たる。

## コンパイル結果に反映済みのもの

次のものは、名前か SQL に既に入っているので、実行時の処理は無い（分類 1）。

- Dataform: `defaultDatabase`、`defaultSchema`、`assertionSchema`、`databaseSuffix`、`schemaSuffix`、`tablePrefix`、`builtinAssertionNamePrefix`、`vars`、`defaultLakehouseConfig`、`defaultIcebergConfig`、`includeDependentAssertions`
- dbt: `alias`、`schema`、`database`、変数

dbt の `quoting` を切ったモデルは断る（4）。`relation_name` が、引用符で囲んだ `database`.`schema`.`alias` の形であることを確かめるからである。

実行のときに別の変数や接尾辞を指定すれば、別のコンパイル結果になる。検証の対象は、渡されたコンパイル結果だけである。

## ツールの記録

コンパイル結果には、設定として分類しないキーもある。名前、SQL、ほかの設定の入れ物、ツールの版や時刻など、ツールが書き出す記録である。`settings` の一覧には挙げず、下の章では、扱いに関わるものだけを説明する。

<!-- records: written from the key tables by formal/scripts/WriteTables.lean; do not edit -->
| ツール | `read` が読む記録 | 読まない記録 |
|---|---|---|
| Dataform | `database`、`schema`、`name`、`columns`、`additionalOptions`、`type`、`enumType`、`target`、`query`、`dependencyTargets`、`bigquery`、`actionDescriptor`、`incrementalQuery`、`jitCode`、`queries`、`tables`、`operations`、`assertions`、`declarations`、`tests`、`notebooks`、`dataPreparations`、`propertyGraphs`、`projectConfig`、`graphErrors`、`dataformCoreVersion`、`warehouse` | `path`、`canonicalTarget`、`fileName`、`targets`、`jitData` |
| dbt | `unique_id`、`resource_type`、`relation_name`、`language`、`config`、`depends_on`、`compiled_code`、`compiled_path`、`columns`、`name`、`checksum`、`sources`、`metrics`、`enforced`、`sql`、`transaction`、`field`、`data_type`、`granularity`、`metadata`、`nodes`、`exposures`、`semantic_models`、`saved_queries`、`unit_tests`、`macros`、`dbt_schema_version`、`dbt_version`、`adapter_type`、`invocation_id`、`identifier`、`quote`、`expression`、`to`、`to_columns`、`returns`、`arguments`、`overloads` | `compiled`、`package_name`、`path`、`original_file_path`、`fqn`、`raw_code`、`patch_path`、`build_path`、`unrendered_config`、`created_at`、`doc_blocks`、`refs`、`extra_ctes`、`time_spine`、`version`、`latest_version`、`deprecation_date`、`alias_types`、`index`、`parent_map`、`child_map`、`groups`、`group_map`、`selectors`、`disabled`、`generated_at`、`invocation_started_at`、`run_started_at`、`env`、`project_name`、`project_id`、`user_id`、`send_anonymous_usage_stats`、`source_name`、`source_description`、`loader`、`source_meta`、`unrendered_database`、`unrendered_schema`、`dimension`、`entity`、`warn_unenforced`、`warn_unsupported`、`root_path` |
<!-- records end -->

## Dataform

### テーブル・ビュー・増分テーブル

| 設定 | 分類 | 理由 | 扱い |
| --- | --- | --- | --- |
| `tags`、`hermeticity` | 1 | 実行するアクションを選ぶため、または実行時に使われない | |
| `preOps`、`postOps` | 2 | 作成と全件更新で、テーブルを書く文の前後に、同じスクリプトで送る | `runs.create`、`runs.refresh` に、書かれた順のまま |
| `incrementalPreOps`、`incrementalPostOps` | 2 | 増分更新で、更新の文の前後に、同じスクリプトで送る | `runs.incremental`。版が 1.4.8 以前の文書では、ツールは代わりに `preOps`、`postOps` を送るので、2 組の内容が違えば断る |
| `incrementalStrategy`、`uniqueKey` | 2 | 更新の文の方式とキー | 更新の宣言。知らない方式は断る |
| `where` | 2（増分テーブルでなければ 1） | 増分クエリを包む条件 | 更新の宣言 |
| `protected` | 3 | 全件更新で作り直さない | `fullRefresh: never` |
| `onSchemaChange`（`IGNORE` 以外） | 3 | 列に違いが無ければ `IGNORE` と同じ更新になる。ただし、更新の文は `EXECUTE IMMEDIATE` で実行され、スクリプトの変数が見えないので、更新先を絞る条件が変数を読むものは断る。列に違いがあれば失敗するか、テーブルの列を変える | 作成のクエリと増分クエリの列の名前（大文字と小文字を区別する）を比べ、違えば断る。代わりの書き方: 両方のクエリに同じ列を書くか、`IGNORE` にする。`FAIL`、`EXTEND`、`SYNCHRONIZE` のほかの値は、意味が分からないので断る。前提: 既存のテーブルの列が、クエリの列と同じである（以前の版のコードが作ったテーブルでは、違うことがある。成果物からは分からない）。Dataform は、列を比べるために、空のテーブル `<テーブル>_df_temp_<16 桁の十六進数>_empty` を同じデータセットに一時的に作る。その名前がほかで使われず、作成・読み取り・削除の権限があることも、前提に挙げる |
| `disabled`（テーブルと増分テーブル） | 3 | 実行されないので、テーブルはこのクエリから作られない。スキーマを宣言する入力テーブルとして読む。分割の期限が、設定か、クエリの前後の SQL（`preOps`、`postOps` など。`partition_expiration` という文字の並びで見分ける）に書かれていれば断る（4）。以前の実行が設定した期限で、行が消え続けうるからである。アクションを除いて `declarations` に宣言し、スキーマの宣言に期限（`expires`）を書く | 前提: 在って、ビューでなく、宣言どおりの列を持つ。行は、文と文の間で変わってよく、仕様が仮定することは、どの文が読むときにも成り立つ（警告 `disabled_table_is_input`。必ず挙げる。閉包の操作がこのテーブルを作るなら、入力ではなく、操作の作るテーブルとして読み、この警告は挙げない）。その行を作る処理は、検証の対象に含まれない。成果物のクエリは使わない。ほかに断る設定（パーティションの期限など）があれば 4 |
| `disabled`（ビューと、出力を持つ操作） | 4 | 前からあるものがビューなら、その行は、実行で変わるテーブルから計算されうる | 有効にするか、それを読まない対象を選ぶ。ビューが、実行で変わるテーブルを読まないなら、`declarations` に宣言し、そのアクションをプロジェクトから除く |
| `materialized` | 2 | ビューを、マテリアライズドビューとして読む。ビュー以外に書けば断る | 前提: その名前に別の種類のものが無い。`max_staleness` か `allow_non_incremental_definition` があれば、答えのもとになるテーブルの内容（テーブルごと、パーティションごとに時点が違いうる）。ほかのノードが読むか、対象でも、時点の違う内容が混ざりうるパイプラインのテーブルを読めば、断る（4） |
| 実行時のコンパイル（`jitCode`、`compilationMode`） | 通常のテーブルは外部契約が要る。ほかは 4 | コンパイル結果に SQL が無い | |

### `bigquery`

| 設定 | 分類 | 理由 | 扱い |
| --- | --- | --- | --- |
| `labels` | 1 | テーブルに付く名札 | |
| `preserveGovernanceControls` | 1 | コマンドラインのツールは使わない。マネージドのサービスは、同じクエリで新しいテーブルを作って名前を入れ替える | |
| `partitionBy` | 3 | 行の置き方。`INSERT_OVERWRITE` では、置き換える行も決める | 書かれた文字列は、テーブルを作る文にそのまま入る。列、`DATE(列)`、`DATE_TRUNC(列, 単位)`（単位は `MONTH`・`YEAR`）、`DATETIME_TRUNC`・`TIMESTAMP_TRUNC(列, 単位)`（単位は `HOUR`・`DAY`・`MONTH`・`YEAR`）、`RANGE_BUCKET(列, GENERATE_ARRAY(整数, …))` だけを読み、ほかは断る。公式文書がクエリから作るテーブルについて挙げる形のすべてである。TIMESTAMP の列の `DATE_TRUNC` は、BigQuery が受け付けることがあっても、文書に無いので断る（`TIMESTAMP_TRUNC` と書く）（一覧と根拠は `formal/Flowtract/GoogleSql/PartitionBy.lean`、断る理由にも並ぶ）。取り込みの時刻（`_PARTITIONDATE` など）による分割は、BigQuery がクエリから作るテーブルに許さないので断る。クエリの列で分割する。整数の範囲は、幅が 0 以下のもの、終わりが始まり以下のもの、分割が 10,000 を超えるものも断る（dbt の `partition_by.range` も）。テーブルを作る文のどれかの結果に、その名前の、式が受け付ける型の列が無ければ、`translate` が断る。前提: 既存のテーブルの分割が、宣言と同じである（違えば置き換えに失敗する） |
| `clusterBy` | 3 | 行の置き方 | 列の名前だけを読み、ほかの文字列と、4 つを超える列は断る。テーブルを作る文のどれかの結果に、その名前の、クラスタリングできる型の列が無ければ、`translate` が断る。前提: 既存のテーブルのクラスタリングが、宣言と同じである |
| `partitionBy`、`clusterBy`（論理ビュー） | 4 | `CREATE VIEW` には、分割とクラスタ化の句が無い。ツールは、書かれた値をビューの文にも入れるので、作成は毎回失敗する。設定のブロックに書けばコンパイラが断るが、`publish(…).bigquery({…})` で書けば通る | 除くか、テーブルかマテリアライズドビューにする |
| `partitionExpirationDays`、`requirePartitionFilter`（分割のあるマテリアライズドビュー） | 4 | マテリアライズドビューには無いオプションで、作成の文が失敗する | 除く |
| `requirePartitionFilter` | 3（分割が無ければ 1） | 分割の列で絞らずに読むクエリが失敗する | 前提: このテーブルを読むクエリは、どれも分割の列で絞っている。依存するノードにも、警告を一つずつ付ける。変換（`translate`）は、文が分割の列を定数と比べて絞っていると分かれば（認める形と、その根拠は docs/translate-guide.md）、そのノードの警告を外し、検証しないクエリについての前提だけを残す。認める絞り込みが無いまま読む文（条件が無い、`WHERE TRUE`、`1 = 1`、スクリプトの変数だけの条件、ほかの列だけの条件。自分のテーブルの最大値を求めるサブクエリも、`COUNT(*)` で行を数えるだけのものも）は、断る。`WHERE FALSE` と `LIMIT 0` は、何も読まないので断らない。BigQuery が、これらの形を拒み、`WHERE FALSE` と `LIMIT 0` は受け付けることを、2026-12-26 と 28 日に観察した（有限の確認で、証明ではない）。絞り込みが、`WITH` や `GROUP BY` の外側など、確かめていない所にあるときは、断らずに前提を残し、分割の列の名前と、その文を名指す。`COPY` と `CLONE` は、絞り込みが無くても成功するので、断らない。写すノードの警告が外れるのは、テーブルを読むところが、どれも写す元であるときだけである。`WHEN MATCHED` のある `MERGE` は、`ON` にも、`WHEN MATCHED` のどれかの句の条件にも絞り込みが無ければ断る。`WHEN NOT MATCHED` の `INSERT` があれば、`ON` に絞り込みが要る。定数の行だけをソースにして `INSERT` をする `MERGE` は、絞り込みがあっても断る。`ON FALSE` は例外で、`WHEN MATCHED` の句に絞り込みが無くても断らない。`WHEN MATCHED AND d >= …` の句だけの `MERGE` は、`ON` に絞り込みが無くても BigQuery が受け付け、`INSERT` の句が並ぶと拒むことを、2026-12-27 に観察した（1 回ずつで、証明ではない）。`WHEN MATCHED` の句が 2 つあり、片方だけが分割の列で絞る文も拒んだ（同じ日、順番を替えて 1 回ずつ）。`WHEN MATCHED AND FALSE` と `WHEN NOT MATCHED BY SOURCE AND FALSE` だけの `MERGE` は、`ON` に絞り込みが無くても受け付けた（2026-12-28、1 回ずつ）ので、断らない。`WHEN NOT MATCHED BY SOURCE` の句の条件に絞り込みの無い `MERGE` も断る。手書きのものも、`updatePartitionFilter` に `k > 1` のようなほかの列の条件だけを書いたものも同じである。BigQuery がそのような文を拒むことを、2026-12-27 に観察した（1 つの文で、証明ではない）。`ON FALSE` でなければ、その条件が `IS NULL` か `IS NOT NULL` だけのものも断る。`WHEN NOT MATCHED` の `INSERT` と `WHEN NOT MATCHED BY SOURCE` の両方の句がある `MERGE` は、`ON FALSE` で、後者のどの句の条件も、`FALSE` か分割の列を絞るもののほかは断る。`ON FALSE` でなければ、どこで絞っても BigQuery が拒み、`ON FALSE` なら、`WHEN MATCHED` の句があっても、`WHEN NOT MATCHED BY SOURCE AND FALSE` でも受け付けることを、2026-12-28 に観察した（有限の確認で、証明ではない）。手書きの `UPDATE` と `DELETE` も、条件に絞り込みが無ければ断る。`WHERE FALSE` は断らず、スクリプトの変数だけの条件（`WHERE b`）は断る。値が FALSE なら BigQuery が受け付け、TRUE なら断ることを、2026-12-28 に観察した。`ASSERT`、`IF` の条件、`SET`、`WHERE` など、どの式の中の副問い合わせ（値、`EXISTS`、`IN`、`ARRAY`）が条件なしで読むところも断る。ノードが自分のテーブルを作った後の文（`post_operations`）も、`IF` の中の文も、同じに調べる。`UPDATE … WHERE k = 1` と、`ON s.k = t.k` だけの `MERGE` を、テーブルを作ったのと同じスクリプトの中でも BigQuery が拒むことを、2026-12-28 に観察した（1 回ずつで、証明ではない）。ビューは、条件を読み手に任せられるので、断らずに前提を残す。ビューを読む文は、ビューの問い合わせをそこに書いたのと同じに調べ、ビューの渡す分割の列に絞り込みが無ければ、断る。BigQuery が、ビューを通す読み取りを、条件が無いときと `k = 1` だけのときに拒み、`d` の条件では受け付けることを、2026-12-28 に観察した（1 回ずつで、証明ではない）。分割の列から計算したもの（`ROW_NUMBER` の番号、`COUNT(DISTINCT d)` など）についての条件は、絞り込みに数えない。`uniqueKey` のある増分テーブルで、`updatePartitionFilter` も `incrementalPredicates` も無ければ断る（ツールの `MERGE` に絞り込みが無い）。`INSERT_OVERWRITE` でも、分割が `DATETIME_TRUNC(列, 単位)` か `RANGE_BUCKET(列, …)` で、どちらの設定も無ければ断る。ツールの `MERGE` の条件（`DATETIME_TRUNC(列, 単位) IN UNNEST(…)` など）を、BigQuery が絞り込みと認めずに拒むことを、2026-12-26 と 2026-12-27 に観察した（形ごとに 1 つの文で、証明ではない）。条件は、`updatePartitionFilter` なら列を先頭に書く（ツールがテーブルの名前を直前に付けるため。`d >= DATETIME '2026-01-01'` など）。関数で始めるなら、`incrementalPredicates` に書く（`DATE(d) >= DATE '2026-01-01'` など）。この条件が絞るのは、消す行であって、入れる行ではない。クエリが行を出すパーティションの行のすべてで成り立たなければ、古い行が新しい行と並んで残る |
| `updatePartitionFilter`、`incrementalPredicates` | 2 | 更新の文の条件。更新先の行のうち条件の外にあるものは、ソースのどの行とも一致しない。同じキーのソースの行は、置き換えずに追加され、同じキーの行が 2 つになる | 更新の宣言。副問い合わせを含むものは断る（BigQuery も、MERGE の ON の中の、テーブルを読む副問い合わせを受け付けない） |
| `partitionExpirationDays` | 3（分割が無ければ 1、分割が日付か時刻でなければ断る） | 下の「期限」 | 期限に達しうる分割の行が消えてもよいものとして変換する（分割か日数が分からなければ、どの行も）。前提: BigQuery が、書かれた日数を受け付ける |
| `connection`、`tableFormat`、`fileFormat`、`storageUri` | 4 | Iceberg のテーブル。コマンドラインのツールとマネージドのサービスで、作られるものが違う | |

### `bigquery.additionalOptions`

| 設定 | 分類 | 理由 | 扱い |
| --- | --- | --- | --- |
| `description`、`friendly_name`、`labels` | 1 | テーブルに付く文と名札 | |
| `enable_change_history` | 3（増分更新でなければ 1） | 変更の履歴を別に残す。行は変わらないが、最近ストリーミングで書き込まれた行に対する UPDATE、DELETE、MERGE が失敗する | 前提: 実行がテーブルを変える直前に、ストリーミングで書き込まれた行が無い |
| `kms_key_name` | 3 | 鍵を使えなければジョブが失敗する | 前提: 実行するアカウントが鍵を使える |
| `require_partition_filter` | 3（分割が無いのに真と書けば断る） | `requirePartitionFilter` と同じ | 同じ |
| `expiration_timestamp` | 3 | 下の「期限」 | 前提: テーブルを、その時刻より前に読む |
| `partition_expiration_days` | 3（日付か時刻で分割していなければ断る） | 下の「期限」 | `partitionExpirationDays` と同じ |
| `default_rounding_mode` | 2（文書が挙げる 2 つの丸め方を、引用符で囲んだ定数で書いていなければ断る） | 作成の文に入る。後の文が加える、桁数の指定（`NUMERIC(P, S)`）のある列に書く値の丸め方を決める | 作成の文の設定として、形式モデルに入れる。前提: 増分テーブルが前からあれば、その既定の丸め方が同じである（更新の文は、後から書き加えた設定を付けない） |
| `max_staleness` | 4 | 読む側が、最後の変更より古い行を見ることがある | |
| そのほか | 4 | 表に無い | |

論理ビュー（`type: view`）で使えるのは、`description`、`friendly_name`、`labels`、`expiration_timestamp` だけである。ほかのオプションは、ツールがビューを作る文に書き、BigQuery がその文を拒むので、断る。マテリアライズドビューのオプションの表は、また別にある。

### 列とアクションの記述（`columns`、`actionDescriptor`）

| 設定 | 分類 | 理由 | 扱い |
| --- | --- | --- | --- |
| 列の記述（`columns`。説明、ポリシータグ）（マテリアライズドビュー） | 4 | ツールは、ビューを作った後に、列の説明とポリシータグをスキーマと一緒に送る。BigQuery は、マテリアライズドビューのスキーマの変更を断り、アクションが失敗する（2026-12-29 に 1 回観測） | 除くか、テーブルにする |
| `description`、`bigqueryLabels`（マテリアライズドビュー） | 3 | 同じ呼び出しで、読んだままのスキーマと一緒に送る | 前提: BigQuery がこの呼び出しを受け付ける |
| `description`、`displayName`、列の `tags`、`bigqueryLabels`、`metadata`、`jobLabels` | 1 | 実行の後に付く文と名札 | ジョブに付く名札（`jobLabels`、空なら `bigqueryLabels`）が 64 を超えれば断る（ツールが実行を始めない） |
| `reservation` | 1 | ジョブが使う処理能力。ジョブを始められることは、どの実行でも外部の前提 | |
| `bigqueryPolicyTags` | 3 | 保存される行は変わらない。読む側が断られるか、隠された値を見る | 前提: 実行するアカウントが、列をそのまま読める。操作とソースの宣言に書かれたものも挙げる。論理ビューの列では、BigQuery がビューの列のポリシータグを受け付けることも前提 |
| `target` の `targetType`（レイクハウス） | 4 | 通常のテーブルと同じに振る舞うかが、成果物から決まらない | |

### プロジェクトの設定とほかのアクション

| 設定・アクション | 分類 | 扱い |
| --- | --- | --- |
| `defaultLocation`、`defaultReservation`、`defaultJobLabels` | 1 | ジョブの実行場所と名札 |
| `disableAssertions`、`includeTestsInCompiledGraph` | 1 | アサーションとテストは、前提にも証明の代わりにもしない。失敗するとノードが実行されないものとして挙げるのは、無効にされていないアサーションだけ |
| `lineageEnabled`、`defaultNotebookRuntimeOptions` | 1 | 来歴の送信、ノートブックだけに関わる |
| 操作（`operations`） | 2（無効にされ、`hasOutput` を宣言していなければ 1） | SQL を `runs` に載せた「操作」のノードとして読む。`hasOutput` は、その名前のテーブルを作るという宣言。閉包にある操作は、変換が文を 1 つずつ読み、書くテーブルとともにモデルに入れる。読めない文、ほかのノードのテーブルへの書き込みなどがあれば、対象を断る。無効にされ、`hasOutput` を宣言していない操作は、何も送らないので、ノードにしない。それに依存するアクションは、その依存先を引き継ぐ。読み取りの注記に名前を挙げる。対象に指定すると、その名前のノードが無いので、終了コードは 3 |
| アサーション、テスト、ノートブック、データの準備、プロパティグラフ | 4 | 対応しないノードとして読む。閉包に無ければ、検証を妨げない。アサーションへの依存は、実行の順序だけに使う。アサーションのビューを読むクエリは断る（4） |

## dbt

### モデルの設定

| 設定 | 分類 | 理由 | 扱い |
| --- | --- | --- | --- |
| `tags`、`meta`、`docs`、`group`、`access`、`static_analysis`、`freshness` | 1 | 選択、文書、解析のときの検査だけに使う | |
| `labels`、`labels_from_meta` | 1 | テーブルに付く名札 | |
| `persist_docs`（シードも同じ） | 1 | 説明を書き込む。記述された列には、ポリシータグも書き込む（`policy_tags` に書かれていなければ、無くす）。行は変わらない | `columns` が空でも 0 でもなく（文字列の `"true"` も同じ）、記述された列があれば、前提: BigQuery が受け付け、読む人が列の値を隠されずに読める。マテリアライズドビューでは断る（4。`persist_docs.columns` を外すか、テーブルにする）: dbt は、作ったあとに API でスキーマを変えて説明を付け、BigQuery はマテリアライズドビューのスキーマの変更を拒む。そのモデルの `persist_docs.columns` を切る |
| `resource_tags`（シードも同じ） | 3 | タグが、読み書きの権限や、ワイルドカードテーブルを読めるかどうかを変えうる | 前提: 権限がタグに依るなら、実行するアカウントが、そのテーブルを読み書きできる。ワイルドカードテーブルが読むテーブルのタグは、どれも同じである |
| `reservation` | 1 | ジョブが使う処理能力 | |
| `pre-hook`、`post-hook` | 2 | テーブルを書く文の前後に、フックごとに別のジョブで送る | `runs`。`{{ this }}`、`{{ this.schema }}` など（`database`、`project`、`schema`、`dataset`、`identifier`、`table`、`name`）、`{{ ref('モデル') }}`、`{{ ref('パッケージ', 'モデル') }}`、`{{ source('ソース', 'テーブル') }}` を名前に、`{{ model.name }}` など（`name`、`alias`、`schema`、`database`、`package_name`、`unique_id`、`resource_type`）を値に置き換え、注釈 `{# … #}` を除く。`{{ target.project }}`、`{{ target.schema }}`（`dataset`）、`{{ target.name }}` は、成果物から分かるときだけ読む: 自分のプロジェクトやスキーマを書いていないモデルとシードの作られる場所と、`dbt compile --target` の指定である。読んだ値は、外部で確認する前提として示す（コンパイルと違う実行先で動かせば、値が変わる）。文字列の全体としての `'{{ invocation_id }}'` は、UUID の形のどの値でもありうる変数にする（同じフックの中では同じ値。別のフックや別のモデルの値と同じことは、使わない）。文字列の一部に埋め込めば断る。ほかの Jinja（マクロの呼び出し、`{% if %}` など）を含めば断る。足りないのは、フックの展開後の文である。プロジェクトに `this`、`ref`、`source`、`target`、`model`、`invocation_id` という名前のマクロかパッケージがあれば、その語を使うフックも断る。マクロは、モデルのファイルの `config()` の中で呼べば、展開した文が成果物に書かれる |
| `transaction: false` のフック | – | 表・ビュー・増分更新のモデルでは、dbt が実行しない。マテリアライズドビューでは実行し、最初のものの前に、空のフックでも文 `commit;` を送る。開いているトランザクションが無いので、BigQuery はこの文を断る | `runs` に入れず、警告 `hook_not_run`。マテリアライズドビューでは断る。フックを無くすか、`transaction: false` を書かない。スナップショットも同じ |
| `sql_header` | 2 | テーブルを書く文と同じジョブの先頭に送る | `runs`。`;` で終わっていなければ断る |
| `contract`（強制） | 3 | 列が契約の順に並び、`not_null` の列に NULL があれば失敗する | 契約のあるテーブルは、クエリだけでなく、dbt が送る `CREATE TABLE` の文として読む。列の順序、契約の型への変換、`not_null`、`STRING(L)` と `BYTES(L)` の長さ、`NUMERIC(P, S)` と `BIGNUMERIC(P, S)` の桁数は、その文の意味になる。数は小数点以下 S 桁に丸められ、制限に合わない値があれば実行は失敗する。列の数、名前（大文字と小文字も）、型を、テーブル、ビュー、増分クエリのどれでも、解析器の答えから dbt と同じに比べ、違えば断る（dbt が作る前に止まる）。dbt はクエリを括弧に入れて送るので、ビューでも、終わりに `;` のあるクエリは断る。列の順序は問わない。STRUCT とその配列は、フィールドごとに名前と型を比べる（配列かどうかは比べない）。長さ、桁数、RANGE の要素の型は、dbt が比べないので比べない。前提: dbt が比べるために先に送る問い合わせが、失敗せずに終わる。入れ子の列と、読めない制約は断る |
| `grants`（シードも同じ） | 3 | 読める人が変わる。行は変わらない | 前提: 役割ごとに、役割、相手、対象を挙げて、`GRANT` が成功すること（スクリプトの `GRANT` と同じ文）。dbt は、設定に無い権限を、フックが与えたものも含めて取り消すこともあり、後のフック、後のモデル、読む人は、それを必要としない。スクリプトの `GRANT` が断る役割、役割の名前の形、対象の種類（docs/translate-guide.md）は、ここでも断り、引用符・`\`・制御文字を含む相手も断る。マテリアライズドビューと関数の `grants` は、文書が対象の種類として挙げていないので断る |
| `grant_access_to` | 3 | 読める人が変わる。行は変わらない。dbt はビューとマテリアライズドビューでだけ使う | ビューとマテリアライズドビューの前提: 実行するアカウントが権限を変えられる |
| `kms_key_name` | 3 | 鍵を使えなければ失敗する | 前提: 鍵を使える |
| `job_execution_timeout_seconds` | 3 | 長くかかるジョブが失敗する | 前提: その時間の中に終わる |
| `hours_to_expiration` | 3 | 行は、テーブルごと消えるまで変わらない | 前提: 消える前に読む |
| `expiration_timestamp` | 3（マテリアライズドビューでなければ 1） | マテリアライズドビューだけが使う。`hours_to_expiration` と同じ | 前提: 消える前に読む |
| `on_error` | 3 | 失敗の後に、続くモデルを実行するかを決める | 前提: 依存先のモデルが、同じ実行ですべて成功した |
| `latest_version_pointer` | 3 | 版の付かない名前のビューを、もう一つ書く | 前提: その名前が、閉包のテーブルでない。名前は、設定の `alias` か、モデルの名前から決まる。その名前のテーブルをプロジェクトのノードかシードが作るなら、そのノード（シードでは読む側）を断る。閉包のノードがその名前の入力テーブルを読むか、その名前の関数を呼ぶなら、閉包の外のモデルのものでも、名前を挙げて警告する（`pointer_elsewhere`）。名前を決めるマクロ `generate_latest_version_pointer_alias` をプロジェクトが持てば、名前は分からないので、どの対象にも警告する |
| `enabled: false` | 4 | 実行されない | |
| `catalog`、`catalog_name`、`table_format`、`file_format`、`storage_uri`、`base_location_root`、`base_location_subpath` | 4 | Iceberg・BigLake のテーブル。成果物に無いカタログに依る | |
| `column_types` | 1 | 種（seed）だけが使う | |
| `event_time`、`lookback`、`begin` | 1 | そのテーブルの行は変わらない。`event_time` は、それを読む `microbatch` のモデルの条件になる。`lookback` と `begin` は、実行するバッチを選ぶだけで、検証はどのバッチについても行う | |
| `batch_size`、`concurrent_batches` | 2（増分更新でなければ 1） | `microbatch` のバッチの長さと、同時に動かすか | 下の `microbatch` |
| `on_configuration_change`、`enable_refresh`、`refresh_interval_minutes`、`max_staleness` | 1 | マテリアライズドビューだけが使う。そこでは、`max_staleness` は返る行の時点を決め、`on_configuration_change` は `apply` 以外なら前提になる | 前提: 既にあるビューが、いまの SQL と設定から作られている（`full_refresh: true` なら不要）、実行の始まりにビューを読める。実行のたびに作り直されるテーブルの上のビューは、`full_refresh: true` でなければ断る（4） |
| `packages`、`submission_method`、`enable_list_inference`、`intermediate_format`、`notebook_template_id`、`timeout`、`batch_id`、`dataproc_cluster_name`、`jar_file_uri` | 1 | Python のモデルだけが使う | Python のモデルでは、設定の全体をプログラムの一部として識別し、値の違いは定義の違いになる。最後の 4 つを SQL のモデルに書けば、規則の知らないキーである |
| `copy_materialization` | 1 | 複製（copy）だけが使う | |
| `config_keys_used`、`config_keys_defaults`、`meta_keys_used`、`meta_keys_defaults` | 1 | dbt の解析が書く、コードが尋ねた設定の名前。設定の値は、それぞれのキーにある | |

### 分割と更新

| 設定 | 分類 | 理由 | 扱い |
| --- | --- | --- | --- |
| `partition_by`、`cluster_by` | 3（ビューでは 1） | 行の置き方。`insert_overwrite` では、置き換える行も決める | `field` は列の名前一つ、`granularity` は `hour`・`day`・`month`・`year`、`cluster_by` は 1 つから 4 つの列の名前だけを読み、ほかは断る（テーブルを作る文にそのまま入る）。`date` の列の `hour` も断る。クエリが、その列を、宣言した型（`data_type` が無ければ `date`）で出力しなければ、`translate` が断る。前提: 置き換えの間に読む人がいない（既存のテーブルの分割が違えば、dbt は先に消す） |
| `partition_by` の `time_ingestion_partitioning` | 4 | 列がテーブルから外れ、取り込みの時刻になる | 疑似列への書き込みの規則が無いので断る。外して、列そのもので分割すれば読める |
| `partition_by` の `copy_partitions` | 2 | 分割ごとの複製で、一括では置き換わらない。すべて成功すれば、残る行は、まとめて置き換えたときと同じ | まとめて置き換える文として扱う。`partitions` を書いたもの、`int64` の列、ほかの方式は断る。分割の値が NULL か 1000 年より前の行は、実行時エラーとして扱う。更新のクエリの結果が、対象のテーブルと同じ列を、同じ型と制限で、同じ順に持たなければ、変換が断る（複製のジョブは型を変換しない）。フックがテーブルを作り直して、設定と違う分割を残すときも断る。前提: 既存のテーブルの分割と列の並びが同じで、複製のジョブがすべて成功し、前の実行の複製のジョブが、次の実行の始まる時に残っていない。複製の代わりに書いた文が、決まった形に読めないか、その分割がテーブルの分割と違えば断る。途中で止まった実行の結果と、パイプラインの外で途中に読む人に見えるものは、保証に含まない。その次の実行は含む（実行の前の行についての前提が、一部だけ置き換わった内容でも成り立つとき） |
| `require_partition_filter` | 3（ビューでは 1） | 分割の列で絞らずに読むクエリが失敗する | 前提: 読むクエリは、どれも分割の列で絞っている。`insert_overwrite` と `microbatch` で、`partitions` も `copy_partitions` も書かず、`datetime` の列で分割するか（時、日、月、年のどれでも）、幅が 1 でない整数の範囲で分割するモデルは断る。dbt の送る `MERGE` の条件（`datetime_trunc(列, 単位) in unnest(…)` と `(列 - MOD(列 - 始まり, 幅)) in unnest(…)`）を、BigQuery が絞り込みと認めずに拒むことを、日ごとと整数の範囲は 2026-12-26 に、時ごと、月ごと、年ごとは 2026-12-27 に観察した（形ごとに 1 つの文で、証明ではない）。DATE か TIMESTAMP の列で分割するか、方式を `merge` にするか、この設定を外せば読める。方式が `merge` なら、dbt が分割の列についての条件（`(列 is null or 列 is not null)`）を自分で加えるので、`incremental_predicates` がほかの列だけの条件でも断らず、前提が残る。手書きの文（`pre-hook`、`post-hook`）は、Dataform の `requirePartitionFilter` と同じに調べ、同じ形を断る |
| `partition_expiration_days` | 3（ビューでは 1、日付か時刻で分割していなければ断る） | 下の「期限」 | 期限に達しうる分割の行が消えてもよいものとして変換する（分割か日数が分からなければ、どの行も）。前提: BigQuery が、書かれた日数を受け付ける。数でない値は 4 |
| `enable_change_history` | 3（増分更新と snapshot でなければ 1、ビューでは 4） | 履歴を別に残す。最近ストリーミングで書き込まれた行に対する UPDATE、DELETE、MERGE が失敗する。ビューでは、dbt が文を送る前に止まる。マテリアライズドビューでは送られない | 前提: 実行がテーブルを変える直前に、ストリーミングで書き込まれた行が無い |
| `incremental_strategy`、`unique_key`、`merge_update_columns`、`merge_exclude_columns`、`incremental_predicates`、`predicates`、`partitions` | 2（増分更新でなければ 1） | 更新の文を決める | 更新の宣言。知らない方式は断る。`incremental_strategy` が空の文字列なら、dbt-bigquery と同じく、書かれていないとき（`merge`）と同じに読む。`merge_exclude_columns` に、テーブルに無い列の名前を書いても、dbt は誤りにせず読み飛ばす（ほかの列はすべて更新される）。`incremental_predicates` の副問い合わせは断る（BigQuery も、MERGE の ON の中の、テーブルを読む副問い合わせを受け付けない）。`É` のような、ASCII の外の、大文字と小文字のある文字を含む名前は断る |
| `incremental_strategy: microbatch` | 2 | dbt は、期間ごとのバッチに分け、`event_time` の宣言されたテーブルを `ref` か `source` で読む位置に、期間の条件を加える。条件も、実行するバッチも、成果物に無い | 本文（`raw_code`）から条件を付けたクエリを組み立て、どの期間のバッチについても検証する。条件を除いたものが `compiled_code` と同じでなければ断る。ほかに断るもの: Jinja の文、`config`・`this`・`ref`・`source` のほかの呼び出し、列の名前でないか、引用符で囲むと宣言された（`quote`、`quoting.column`）`event_time`、フック、`sql_header`、`granularity` と違う `batch_size`（`granularity` を書かないものも）、自分のテーブルを読みうるのに `concurrent_batches: false` でないモデル。前提: 警告 `setting_premise` が挙げる 4 つの事実（すべてのバッチの成功など） |
| 文字列の `unique_key` | 2 | NULL のキーどうしを等しいとみなすかが、成果物に無い設定で決まる | 両方の文を候補として持つ |
| `on_schema_change`（`ignore` 以外） | 3 | Dataform の `onSchemaChange` と同じ。dbt は列の型も比べる | 同じ。型の違いと、この 4 つの値（`ignore`、`fail`、`append_new_columns`、`sync_all_columns`）のほかの値も断る（`append_new_columns` で型だけが違うときは、dbt は何も変えないが、これも断る） |
| `full_refresh: false` | 3 | 全件更新で作り直さない | `fullRefresh: never`。`settings` の一覧には現れない |
| `full_refresh: true` | 2（方式が `microbatch` などなら 4） | 毎回作り直し、増分クエリは実行されない。`microbatch` は、この設定があっても期間ごとに実行する | テーブルとして読む（`alwaysRebuilt`） |

### 列、ソース、ほかのノード

| 設定・ノード | 分類 | 扱い |
| --- | --- | --- |
| 列の `constraints` | 3 | 契約を強制したときだけ送る。`not_null` のほかは、BigQuery が強制しないので、前提にしない |
| 列の `policy_tags` | 3 | Dataform の `bigqueryPolicyTags` と同じ。シードとソースの列に書いたものも同じ |
| ソースの `external` | 3 | 前提: 外部のテーブルの行が、1 つの文を実行する間は変わらない |
| 一時的（ephemeral）なモデル | – | SQL は使う側に展開済み（`extra_ctes_injected` が偽なら断る）。依存は、その先のテーブルや関数に置き換える。dbt はコンパイルするだけで実行しないので、テーブルの設定は効かず、フックも実行されず（警告 `hook_not_run`）、`sql_header` も送られない（警告 `header_not_sent`）。規則の知らない最上位のキーがあれば、SQL を埋め込む側を断る。調べた版の知らない設定は、dbt 2 が定めるもの（`state` など）も含めて、どの版でも、確認する事実（警告）を付けて受け入れる。一時的なモデルは自分の文を送らず、検証するのは、その SQL を埋め込んだ、使う側のコンパイル済みのコードなので、キーが影響するのは、そのコードか、成果物のほかの記載を通してだけだからである。自分の文を送らないことを調べたのは dbt 1 についてだけで、dbt 2 については、知らないキーも、フックも、`sql_header` も、表にある設定も、一時的なモデルとは何かからの推論である |
| プロジェクトの関数を使うモデル（`functions`） | 2 | フックも多重定義も無ければ、dbt が送る `CREATE OR REPLACE FUNCTION`（集計なら `AGGREGATE FUNCTION`）の文として読む。スカラーの SQL の関数は、呼び出しを本体で置き換える。JavaScript、Python、集計の関数には、その文を述べる外部契約が要る。多重定義のある関数は 4（dbt は同じ名前の文をいくつも送り、BigQuery では後の文が前の関数を置き換える）。前提: 関数が、モデルより前に、この定義で作られている（`dbt build` は関数を作り、`dbt run` は作らない）。ほかの関数の呼び出しには、外部契約が要る。フックのある関数と、`materialized` が `function` でない関数は 4（契約があっても、それに依存するモデルを断る。dbt がフックの SQL を一緒に送るから）。コンパイル結果の間で定義が違えば 4。規則の知らないキー（最上位、設定）のある関数は、シードと同じく、どの版でも断る。権限と説明の設定は、確認する事実（警告）を付けて受け入れる |
| Python のモデル（`materialized` が `table`）、独自のマテリアライゼーションの SQL のモデル | 外部契約が要る | テーブルの行を、成果物の問い合わせが決めない。フック、`sql_header`、強制される契約、プロジェクトが作った設定があれば 4。全件更新のコンパイル結果が無ければ、警告 `flag_dependence_not_checked` |
| ほかの Python のモデル、複製 | 4 | 種別として断る |
| シード（seed） | 3 | スキーマを宣言する入力テーブルとして読む。前提: 行がファイルから読み込まれたものである（警告 `seed_load`。必ず挙げる）。`column_types` の型が宣言と違えば、入力が使えない（3） |
| シードの `delimiter`、`quote_columns` | 1 | ファイルの列の区切りは、読み込みの一部で、上の `seed_load` の前提に含まれる。`quote_columns` は、BigQuery への読み込みでは使われない |
| 関数の `type`、`volatility`、`snowflake` | `type` は 2、ほかは 1 | 関数を作る文は、`type` が `scalar` のものだけを書く。ほかの種類の関数には、外部契約が要る。`volatility` は、JavaScript の関数を決定的とするかだけを変え、それは契約の側で述べる。`snowflake` は、Snowflake のアダプターだけが読む |
| シードの `seed` でない `materialized`、`pre-hook`、`post-hook`、`partition_expiration_days`、カタログの設定、知らないキー | 4 | そのシードを読むモデルを断る。プロジェクトが決めたキーも断るので、`meta` の下に書く |
| テスト、分析、公開先、実行全体のフック | – | 閉包に無ければ、検証を妨げない |

### dbt 2 が定めている名前

次の名前は、dbt 2 がモデルの設定か列のキーとして定めているが、調べた版の dbt は、BigQuery のモデルについて読まない（同じ名前でも、上の表にある所では、その行のとおりに扱う）。dbt 1.x の成果物では、プロジェクトが決めたキーと同じく、警告 `setting_premise` とともに受け入れる。ほかの系列の成果物では、値が空でなければ断る（4）。dbt 2 でのはたらきを調べていないからである。

<!-- later: written from the key tables by formal/scripts/WriteTables.lean; do not edit -->
`state`、`adapter_properties`、`automatic_clustering`、`auto_refresh`、`auto_liquid_cluster`、`backup`、`iceberg_version`、`change_tracking`、`bind`、`buckets`、`adapter`、`propagate`、`clustered_by`、`compute`、`compression`、`copy_grants`、`copy_tags`、`databricks_compute`、`databricks_tags`、`job_cluster_config`、`python_job_config`、`cluster_id`、`http_path`、`create_notebook`、`index_url`、`additional_libs`、`user_folder_for_python`、`environment_key`、`environment_dependencies`、`instance_type`、`incremental_apply_config_changes`、`persist_constraints`、`use_materialization_v2`、`use_safer_relation_operations`、`view_update_via_alter`、`unique_tmp_table_suffix`、`dist`、`external_volume`、`loaded_at_query`、`loaded_at_field`、`include_full_name_in_path`、`constraints`、`initialize`、`scheduler`、`data_retention_time_in_days`、`liquid_clustered_by`、`zorder`、`location`、`location_root`、`use_uniform`、`matched_condition`、`max_data_extension_time_in_days`、`snowflake`、`merge_with_schema_evolution`、`not_matched_by_source_action`、`not_matched_by_source_condition`、`merge_actions_explicit`、`not_matched_condition`、`source_alias`、`target_alias`、`python_version`、`imports`、`secrets`、`external_access_integrations`、`use_anonymous_sproc`、`metricflow`、`partition_by_config`、`distribute_by_config`、`primary_key_config`、`query_tag`、`query_tags`、`table_tag`、`row_access_policy`、`storage_serialization_policy`、`refresh_mode`、`skip_matched_step`、`skip_not_matched_step`、`skip_optimize`、`secure`、`sort`、`sort_type`、`snowflake_initialization_warehouse`、`snowflake_warehouse`、`refresh_warehouse`、`immutable_where`、`static_analysis_config`、`classifiers`、`target_lag`、`target_file_size`、`tblproperties`、`tmp_relation_type`、`transient`、`as_columnstore`、`table_type`、`indexes`、`unlogged`、`schedule`、`row_filter`、`primary_key`、`category`、`sync`、`engine`、`order_by`、`ttl`、`settings`、`query_settings`、`projections`、`sharding_key`、`disable_on_cluster`、`inserts_only`、`connection_overrides`、`fields`、`source_type`、`url`、`format`、`layout`、`lifetime`、`range`、`table`、`update_field`、`update_lag`、`definer`、`sql_security`、`refreshable`、`catchup`、`mv_on_schema_change`、`repopulate_from_mvs_on_full_refresh`、`column_mask`、`codec`
<!-- later end -->

## 期限

**分割の期限**（`partitionExpirationDays`、`partition_expiration_days`）は、行を消す。いつ消えるかは、設定からは決まらない。そこで、形式モデルでは、**消えうる行**のどれが、いつ消えていてもよいものとする。

消えうるのは、分割の始まり（UTC）からの長さが、文が始まってから 24 時間以内に期限に達しうる行である。残りの行は消えない。分割の列が NULL の行と、1960 年から 2159 年までの外の行は、消えるかどうかが公式の文書に書かれていないので、消えうるとする。
長さを分割の始まりから数えるのは、公式の文書が、始まりから数えるとも、終わりから数えるとも読めるからである（「分割されたテーブルの管理」の例は、日が終わった後から数える。`bq` コマンドのオプションの説明は、分割の日付に期限を足す）。モデルは早いほうを取り、「もう消えている」とは、いつの時点でも言わない。その代わり、残ると証明できる範囲は、1 つの分割の分だけ狭い。日ごとの分割で期限が 30 日なら、文を始めた日と、その前の 28 日である。
分割の列と単位、期限の日数のどれかが分からなければ、どの行も消えうるとする。分かるのは、次の形である。

- Dataform の `partitionBy`: 列、`DATE(列)`、`DATE_TRUNC(列, MONTH か YEAR)`、`DATETIME_TRUNC(列, 単位)`、`TIMESTAMP_TRUNC(列, 単位)`。単位は HOUR、DAY、MONTH、YEAR
- dbt の `partition_by`: `data_type` が date、datetime、timestamp のもの
- 日数: 数字か、小数点を 1 つ持つ数字（端数のミリ秒は切り捨てる）。2 か所に書かれていれば、分からないものとする

- 期限のあるテーブルを読むところでは、読む場所ごとに、消えうる行のどれが欠けていてもよい。1 つの問い合わせが同じテーブルを 2 か所で読めば、欠ける行はそれぞれで違ってよい。ある文で消えていた行が、後の文では在る実行も含む。BigQuery では、行が削除された後、いまのテーブルを読む文は、文がその行を書かない限り、それを見つけない。そのため、実際には起こらない反例と、それだけが理由で証明できない要件がありうる。反例がこれに基づくかは、報告には示さない。Lean の証拠から分かる。
- 期限を設定したノードのテーブルには、実行の後、消えうる行のどれが欠けていてもよい。
- 要件は、消えうる行のどれが欠けていても成り立つことを証明する。「出力のどの行も正しい」という要件は、ふつうそのまま証明できる。「入力の注文がすべて出力にある」という要件は、行が消えるので成り立たず、反例が確かめられる。「期限に達していない日の注文がすべて出力にある」という要件は証明できる（docs/verify-guide.md の「行が期限で消えるテーブル」）。
- ノードの前後の文や増分更新の文が、そのノードのテーブル自身を読むところでも、前後の文が変える、期限つきで宣言されたほかのテーブルを読むところでも、同じである。ノードが書いた行は残り、消えうる行だけが欠けうる。
- 行を変える文（`UPDATE`、`DELETE`、`MERGE`、`INSERT`）の対象からは、その文の実行の間に行が消えることは無いものとする。行は、文と文の間で消える。これを述べる公式の文書は無く、Flowtract の推測である。成り立たなければ、`MERGE` が、消えた行を更新するはずのところで新しい行を挿入しうる。その実行は、どの証明の範囲にも無い。このことも、外部で確認する前提に挙げる。
- 外で確認する前提: テーブルが宣言のとおりに分割されていること。期限が、これまでも今も、宣言より短くないこと。どの文も、始まってから 24 時間以内に行を読み終えること。結果を読む側が、結果を書いた最後の文が始まってから 24 時間以内に読むこと。

**テーブルの期限**（`expiration_timestamp`、`hours_to_expiration`）は、テーブルを一度に消す。それまでの行は変わらないので、その時刻が、テーブルを書く実行の後にあり、どの読み取りもその前に終わることを前提として挙げる。

dbt の `snapshot` と、プログラムが作るテーブル（Python のモデル、プロジェクトが定めた `materialized` のモデル、実行時にコンパイルする Dataform のテーブル）に書いた期限も、同じに扱う。無効にした Dataform のテーブルに期限が書かれていれば、入力テーブルとは読まず、断る（4）。前後に送る SQL では `partition_expiration` という言葉の有無で見分けるので、コメントの中にあるだけでも断る。そのコメントを消せば読む。同じプロジェクトの操作や、ほかのテーブルの `postOps` が設定する期限は調べず、外で確認する事実として警告に挙げる。

**入力テーブルの分割の期限**は、スキーマの宣言に `expires := .partitions "day" .day 2592000000`（分割の列、単位、期限のミリ秒）と書く。分からなければ `expires := .anyRow` と書く。`flowtract import-bq-schema` は、メタデータの `timePartitioning` から書く。読むところでの扱いは、ノードのテーブルと同じである。
宣言した期限は、パイプラインの操作がそのテーブルを作り直しても残るものとする。作った後の同じ操作の文と、後のノードの文のどちらでも、消えうる行が欠けていてもよい。作り直したテーブルに、データセットの既定の期限が付くかどうかが、公式の文書に書かれていないからである。
同じ行を含みうる 2 つの宣言（`log_1` と `log_*`）を、どちらも読み、片方だけに期限があれば、もう片方も、どの行も消えうるとする。期限つきの宣言が、パイプラインのノードのテーブルに、ワイルドカードテーブルの名前で当たるときは、入力が使えない（3）。ノードの期限は、ノードの設定に書く。
ワイルドカードテーブル（`events_*`）では、名前の合うテーブルの期限（`expirationTime`）も、行が消えることになるので、`expires := .anyRow` と書く。

成果物にも宣言にも書かれていない期限（既存のテーブルに手で設定した期限、データセットの既定の期限）が、入力テーブルにも、パイプラインが作るテーブルにも無いことは、どの読み取りでも外部の前提として挙げる。

SQL に自分で書いた `CREATE TEMP TABLE` には、`OPTIONS` を付けられない（BigQuery が拒む）。`CREATE TABLE` の `OPTIONS` では、いまから何時間後という形の `expiration_timestamp` を受け付ける。`partition_expiration_days` は、操作（`type: "operations"`）の文が、自分の作るテーブルに設定するなら受け付ける（`CREATE TABLE` と、その後の `ALTER TABLE … SET OPTIONS`）。分割と日数は文から読み取らないので、そのテーブルでは、どの行も消えうるとする。操作のほかのノードの、前後の文に書いた設定は断る（4）。ノードの設定に書けば受け付ける。

期限のあるテーブルをマテリアライズドビューが読むなら、作成と更新の計算でも、ビューを読む文のそれぞれでも、消えうる行が欠けていてもよい。

## `snapshot` の設定

`snapshot` は、作り直されることの無い増分更新のノードとして読み取る。下に無い設定は、テーブルのモデルと同じ扱いである。ただし、表に無いキーは、どの版の dbt でも受け入れない。

| 設定 | 扱い |
| --- | --- |
| `strategy` | `timestamp` と `check` を読む。ほかの方法は断る |
| `unique_key` | 文字列か、文字列の一覧。無ければ断る |
| `updated_at` | 式として読む。`timestamp` では必須。`check` で書かれていなければ、実行の時刻 |
| `check_cols` | `all` か、列の一覧。一覧の名前は、クエリの列と大文字・小文字まで同じでなければ断る。名前の前後の空白と逆引用符は、列の名前に含めない（BigQuery と同じ）。逆引用符の無い予約語、英字・数字・下線のほかの文字を含む名前、重複のある一覧も断る |
| `hard_deletes`、`invalidate_hard_deletes` | `ignore`、`invalidate`、`new_record` と、古い書き方。両方を書けば断る（dbt も誤りとする） |
| `dbt_valid_to_current`、`snapshot_meta_column_names` | 読み取って、文に反映する |
| `sql_header` | 断る。dbt は、テーブルを書く前に、同じクエリを `sql_header` なしでもう一度実行するので、`sql_header` の要るクエリは必ず失敗する |
| `partition_by`、`cluster_by` | 列と型を確認する事実として挙げる。中間テーブルにも付く |
| `require_partition_filter`、`snapshot_table_column_names`、強制される `contract` | 断る |
| `transaction: false` のフック | 断る。空のフックでも同じである。モデルと違って、dbt が実行し、その前に `commit;` を送る。開いたトランザクションが無いので、BigQuery が拒む（2026-12-28 に観察した） |
| `target_schema`、`target_database`、`full_refresh` | 影響しない |

クエリが、dbt の加える列と同じ名前の列や、`dbt_change_type`、`dbt_unique_key` で始まる名前の列を出力すれば、断る。

`dbt_scd_id` は、公開されている定義どおりの MD5 の値として扱う。違う文字列が同じ値になることはありうるので、`MERGE` が 1 つの行に 2 つの行を当てて失敗する場合が、形式モデルにはある。行が変わりうる `snapshot` の更新が正常に終わることを証明するには、作者が、テーブルに在る値の中では衝突しないことを、前提として書く（`Hash.NoCollision`。`docs/verify-guide.md`）。

`strategy='check'` で `updated_at` を書いた `snapshot` では、もう 1 つ前提が要る。**値が変わるときは、`updated_at` も必ず変わること**である。時刻が同じまま値だけが変わると、終わらせる記録と新しい記録の `dbt_scd_id` が同じになり、`MERGE` のソースの 2 行が 1 つの行に当たる。
形式モデルは、そのとき `MERGE` が失敗することを許す。これは BigQuery より厳しい側である。BigQuery では、WHEN 句の条件に合うのが 1 行だけのとき成功した（1 回の観測で、保証ではない）。

## 分かっている限界

- `on_error` のほか、実行のときの指定（一部だけの実行、失敗の後の続き）は成果物に無い。閉包のノードがすべて依存の順に成功することを、外部の前提とする。
- `latest_version_pointer` を、モデルの設定でなく dbt の実行の指定（`latest_version_pointer_enabled_by_default`）で有効にした場合は、作成の状態の `run_results.json` に記録された指定から、同じ前提を警告する。実際の実行を別の指定で行えば、分からない。
- 契約の列の型に桁数を書いた数（`numeric(10,2)` など）の列では、データセットの既定の丸め方が `ROUND_HALF_EVEN` でないことが、外で確認する前提になる。
- テーブルかビューの本文が、コンパイルのたびに変わる（`{{ invocation_id }}`、`{{ run_started_at }}` など）と、複数のコンパイル結果を渡したとき、そのモデルと、それに依存するモデルだけが対応範囲外になる。効果のある設定の値（フック、`incremental_predicates` など）がコンパイルのたびに変わるモデルも同じである。
- フックの中の `is_incremental()` は、どのコンパイル結果からも、場合ごとの文を読めない。`dbt_project.yml` のフックや、文字列のまま残る `{% if is_incremental() %}` は、3 つのコンパイル結果のどれにも展開前の形で書かれるので、断る。モデルの `config()` の引数の中で呼んだ `is_incremental()` は、dbt が設定を読む時点ではいつも偽なので、成果物には「偽」のときの文だけがあり、実行でもそれが送られる。
- 同じプロジェクトのモデルが作るテーブルを `source()` で読むモデルは、断る。dbt が、先に作るとは限らないからである。`ref()` に直す。
- 契約の検査のために dbt が送る、行を返さない問い合わせと、権限を変える文は、`runs` に載せない。
- 既定のプロジェクトを設定していない Dataform のコンパイル結果は、名前にプロジェクトが無い（実行のときに、認証情報のプロジェクトが使われる）。どのテーブルかが決まらないので、設定してコンパイルし直すよう述べて、使えない入力（3）とする。
- `partitionBy` と `clusterBy`（dbt では `partition_by` と `cluster_by`）の列が、分割やクラスタリングのできる型でテーブルを作る文のどれかの結果に無ければ、`translate` が断る（4）。dbt の snapshot の列と、既存のテーブルの分割は確かめず、外で確認する前提とする。
- マクロの本文は読まない。組み込みのマクロを置き換えうる名前のものは、警告 `macro_may_replace_builtin` で知らせる。独自のマテリアライゼーションを定めるマクロでは、警告は、標準の文ではなく、契約のとおりにテーブルを作ることの確認を求める。
