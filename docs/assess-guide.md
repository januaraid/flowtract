# `flowtract assess` の使い方（適用できるかどうかの診断）

コンパイル済みの Dataform・dbt のプロジェクトを調べ、どのテーブルが Flowtract の対応範囲にあり、何が妨げになっているかを示すコマンドの手引きである。
この文書は、実装者（AI）が書いたもので、オーナーの承認を受けていない。形式仕様（`formal/Flowtract/Assess/`、要件 REQ-52）と食い違う場合は、形式仕様が正しい。

**最初に知っておくこと。**

- **診断は検証ではない。** 「範囲内」は、SQL を形式モデルに変換できることだけを意味する。要件が証明できることも、検証が成立することも意味しない。終了コード 0 は「診断を渡した」ことである。
- 要件、証明、Lean のプロジェクトは要らない。コンパイル成果物だけで始められる。
- BigQuery に接続せず、SQL を実行せず、どこにも送信しない。ファイルも書かない（`--project` を指定したときだけ、そのプロジェクトの `.flowtract` でスキーマの宣言をビルドする）。
- 出力は 2 種類ある。**詳しい診断には、テーブルや列の名前と、SQL についてのメッセージが入る。** `--summary` の集計には、決まった語彙と件数しか入らない（5 章）。
- **終了コードが 0 でないときに標準エラーに出るメッセージには、テーブルやファイルの名前が入りうる。** `--summary` を付けていても同じである。集計のファイルだけを外に出し、メッセージは写さない。

## 1. 用意するもの

1. **`assess` を含む Flowtract**（`v0.1.0-dev.5` 以降）。`README.md` の「Installation and a first run」のとおりにインストールし、`flowtract setup` を 1 回実行する（Lean のツールチェーンが無ければ取得する。`flowtract setup --plan yes` で、行うことだけを先に見られる）。
   ここまでと、次の依存の導入・コンパイルは、ネットワークを使う。診断そのものは使わない。`flowtract assess --help` は、成果物を取ってから結果を報告するまでの手順（もう 1 度診断するときのことも）、オプション、最終テーブルの区分を表示する。結果の細かい読み方（3 章）と、うまくいかないときのことは、この文書だけにある。
2. **コンパイル成果物。** `flowtract read` と同じものである。
   - どちらも、**リポジトリの外に作ったプロジェクトの写しの中でコンパイルする**（`flowtract assess --help` の手順 2 から 6）。導入は、他者のパッケージを取得し、そのコードを動かすことがあるので、AI は先に利用者に尋ねる。依存の導入とコンパイルは、`node_modules`・`dbt_packages`・`target`・`logs` を書くからである。
   - Dataform: `dataform compile --json` の出力をそのまま保存する。`workflow_settings.yaml` に `dataformCoreVersion` があるプロジェクトでは、何も導入しない（`dataform install` は断られ、`package.json`・`package-lock.json`・`node_modules` があるとコンパイルが失敗する）。コンパイルのたびに、その版の `@dataform/core` を npm から取得する。`package.json` のあるプロジェクトでは、先に `npm ci` か `dataform install` を実行する。PowerShell では `cmd /c "dataform compile --json > compiled.json"` とする（PowerShell 5.1 の `>` は UTF-16 で書き、成果物としては断られる）。
   - dbt: `dbt compile` の `target` ディレクトリ。**`dbt compile` は、dbt が BigQuery に接続する。`run_query`、`statement`、`dbt_utils.get_column_values` のようなマクロがあると、コンパイルのあいだに、テーブルの行を読む問い合わせも実行される。** 先にモデル・マクロ・パッケージを検索し、あれば、何を読むかを利用者に示して許しを得る。
     増分更新のモデルがあれば、結果が 3 つ要る。次の「dbt の 3 つの結果」のとおりに作る。
3. **外部入力テーブルのスキーマ（あるほうがよい）。** パイプラインが読むが作らないテーブルの列と型である。無くても動くが、そのテーブルを読む SQL は解析できず、字面から分かることだけになる。下流も「判定できない」になる。

### dbt の 3 つの結果

増分更新（`materialized='incremental'`）のモデルは、テーブルが無いとき（初回作成）、あるとき（増分更新）、`--full-refresh` のときで、別の SQL になりうる。
動いている環境にはテーブルがあるので、初回作成の結果は、ふつうにコンパイルしても取れない。**そのためにテーブルを消したり、パイプラインを動かしたりしてはいけない。**
別のデータセットに向けても、テーブルの名前が変わり、ほかの結果と組にできない。

プロジェクトの**写しの中だけに**、`is_incremental()` の答えを環境変数で決めるマクロを足す。`macro-paths` のディレクトリ（既定は `macros`）に、`ft_state.sql` という名前で、次の 1 行を置く。

```sql
{% macro is_incremental() %}{{ return(execute and model.config.materialized == 'incremental' and not should_full_refresh() and env_var('FT_STATE') == 'exists') }}{% endmacro %}
```

dbt の組み込みのマクロのうち、「テーブルがあるか」を倉庫に尋ねる部分だけを、環境変数に置き換えたものである。同じオプションで 3 回コンパイルし、そのたびに `target` を写す。

```sh
FT_STATE=absent dbt compile                && cp -r target ../out/creation
FT_STATE=exists dbt compile                && cp -r target ../out/incremental
FT_STATE=exists dbt compile --full-refresh && cp -r target ../out/full-refresh
```

（PowerShell では `$env:FT_STATE = "absent"; dbt compile`、続けて `Copy-Item -Recurse target ..\out\creation` のように、1 行ずつ実行する。）

- 3 つとも、マクロを足した同じ写しで作る。マクロの本文が違うプロジェクトの結果は、組にすると断られる（3）。
- 診断は、足したマクロを、警告 `macro_may_replace_builtin` で挙げる。予定どおりの警告である。
- `is_incremental()` を通さずにテーブルの有無を調べるモデル（`dbt.is_incremental()`、`adapter.get_relation`、`load_relation`）には効かず、倉庫の状態に従う。先に検索し、あれば、そのモデルの結果は当てにならないと報告する。
- プロジェクトに `is_incremental` という名前のマクロが既にあれば、dbt がコンパイルを断る。そのときや、利用者が望まないときは、ふつうに 1 回だけコンパイルして `--compiled` に渡す。増分更新のモデルは「判定できない」（コンパイル結果が足りない）になり、ほかは診断できる。
- 同じ対象について、3 つの状態のそれぞれで元のプロジェクトをコンパイルした結果が既にあれば、マクロは要らない。

全件更新の結果を、初回作成の結果の代わりにはできない。どちらでも `is_incremental()` は偽だが、本文は `--full-refresh` の指定そのもの（`flags.FULL_REFRESH`）でも分岐できる。分岐しないことは成果物に記録されず、確かめるには Jinja を解釈する必要がある。Flowtract は Jinja を解釈しない。

### スキーマの渡し方

どちらか、または両方を使える。同じテーブルが両方にあれば、Lean の宣言を使う。

- `--metadata <ファイル>`: テーブルのメタデータの JSON。次のどちらかの形で、利用者が自分の環境で取得する。**Flowtract は取得しない。**
  - `INFORMATION_SCHEMA` への問い合わせの結果。問い合わせは、`--metadata` を付けずに 1 度動かすと、要るテーブルについて `WHAT TO DO NEXT`（JSON では `metadataQuery`）に出る。それを `metadata.sql` に保存し、次のように動かす（利用料の対象になりうる）:

    ```sh
    bq query --use_legacy_sql=false --format=json --max_rows=1000000 < metadata.sql > metadata.json
    ```

    問い合わせが 2 つ以上あるとき（ロケーションの違うデータセットや、プロジェクトのテーブル）は、結果の**行**を 1 つの配列に並べる。配列の配列にはしない（入れ子の中は使われず、`Metadata that was not used` に出る）。1 行に 1 つのオブジェクトを書いた形（JSONL）は、断る（3）。`jq` があれば `jq -s 'flatten' a.json b.json > metadata.json` でよく、`bq show` の出力も一緒に入れられる。
    `--max_rows` を省くと 100 行で切れ、列の足りないスキーマになる。問い合わせは、STRUCT の中の文字の照合順序も `field_collations` として、テーブルの種別も `table_type` として取り出す。外部テーブルの行には、ファイルの形式が書かれていないので、疑似列 `_FILE_NAME` を読むテーブルは、`bq show` の出力で渡す。`collation_name` や `field_collations` の無いファイルも使えるが、照合順序は無いものとして診断し、分からないテーブルの名前を挙げる（JSON では `collationUnknown`）。照合順序のある列を持つテーブルを読む文は、`translate` が断る。
  - テーブル 1 つの `bq show --format=json my-project:raw.orders` の出力、またはその配列。テーブル、スナップショット、ビュー、マテリアライズドビュー、外部テーブルを読む。モデルには列が無いので、渡さなくてよい（要るのは契約である）。
  - メタデータが述べていて、列の宣言には書く所の無いこと（既定値、STRUCT の中の文字の長さ、列へのアクセス制御、ビューであることなど）は、確かめるべきことを添えて挙げる（JSON では `metadataNotes`）。
  - 使わないテーブルが入っていても構わない（使わなかった数が示される）。読めない項目や、列の番号（`ordinal_position`）が重なっているテーブルは、そのテーブルだけを使わず、理由を示して続ける。番号が抜けているのは正常である（列を消しても、BigQuery は残りの番号を詰めない）。番号は、列の順序としてだけ使う。
  - 取り込み時刻で分割したテーブルの一覧には、番号の無い隠れた列 `_PARTITIONTIME` が出る。`SELECT *` に現れない疑似列として、テーブルの宣言に加える（`_PARTITIONDATE` も同じ。`flowtract import-bq-schema` も加える）。ほかの隠れた列は加えない。
  - ワイルドカードテーブル（`events_*`）は、テーブルの名前を `events_*` に書き換えた行か資源を渡すと、読める（`docs/translate-guide.md` 3 章）。
  - PowerShell が書いた UTF-16 のファイルも読む。
- `--project <ディレクトリ>`: スキーマを宣言した Lean のプロジェクト（`docs/translate-guide.md` 2 章）。外部の処理（`ML.PREDICT`、利用者の関数など）の契約を宣言していれば（`flowtract.toml` の `[catalog]` の `contracts`。`docs/external-contracts.md`）、診断はそれも使う。契約が名前を挙げるモデルやルーチンには、スキーマは要らない（JSON の `externalInputs` では `schemaFrom` が `contract` になり、入力テーブルの数には入らない）。契約はメタデータのファイルでは渡せない。契約の無い外部の処理は、「追加の定義が必要」として挙がる。

**プロジェクトが作るテーブルの列も渡せる。** 上流のテーブルの SQL が解析できないと、列が分からず、その先のテーブルは字面だけしか調べられない。診断は、そのようなテーブルの名前と、列を取り出す問い合わせも出す（`WHAT TO DO NEXT`、JSON では `metadataQuery`）。テーブルが在れば、結果を同じファイルに入れて、もう 1 度動かす。

- 列が SQL だけからは分からないノードには、JSON で `columnsFrom` に `metadata` と付く。自分のテーブルを読んで列を決めるノードも、成果物に欠陥のあるノードも、そのようなテーブルを読むノードも、これに入る。
- 仮の列で調べたノード（そのようなテーブルを読むか、依存先に宣言しているもの。自分のテーブルを読むものも含む）には `examined with assumed columns of a table of the project` と付き、そこで見つかった妨げの根拠は `assumedColumns` になる。集計では `nodesBlockedBehindAssumedColumns` に分けて数える。
- これによって「範囲内」になるテーブルは無い。
- 列が SQL から分かるノードでは、SQL の列を使う。渡した列と名前、型、順序が違えば、そのノードに書く（JSON では `metadataDiffers`）。
- プロジェクトが宣言していないテーブルを SQL が読むときも、メタデータがあれば先を調べる。宣言が無いことは、妨げとして残る（JSON では `metadataOfUndeclaredTables`）。

メタデータが実際のテーブルのとおりであることは、確かめない。**`translate` と `verify` は、`--metadata` を受け付けない。** 要件を書く段階では、同じ列を Lean で宣言する（同じファイルを `flowtract import-bq-schema` に渡して作れる。`docs/translate-guide.md` 3 章）。

## 2. 実行する

プロジェクトの全体:

```sh
flowtract assess --framework dataform --dialect googlesql --engine bigquery \
  --compiled compiled.json --metadata metadata.json > diagnosis.txt
```

dbt:

```sh
flowtract assess --framework dbt --dialect googlesql --engine bigquery \
  --compiled out/creation --compiled-incremental out/incremental --compiled-full-refresh out/full-refresh \
  --metadata metadata.json > diagnosis.txt
```

| オプション | 意味 |
|---|---|
| `--target <database.schema.name>` | 1 つの対象と、その依存閉包だけを診断する。省けばプロジェクトの全体 |
| `--format json` | 機械で読む形（`flowtract-assess-output/1`）。ノードごとの列、使っている機能、妨げがすべて入る |
| `--summary counts` | 名前を含まない集計（件数つき） |
| `--summary presence` | 名前も件数も含まない集計（機能の有無だけ） |
| `--time-limit`、`--memory-limit` | 上限。既定は 3600 秒と 8192 MB。大きなプロジェクトで足りなければ増やす |

## 3. 結果を読む

文字の出力は、3 つの部分に分かれる。

1. **`IN SHORT`**: 最終テーブルを、次のどれか 1 つに分けた数。妨げが 2 種類以上ある対象は、範囲外、成果物の欠陥、情報が足りない、判定できない、契約の順で、先に当てはまるものに数える。関数かモデルの契約が無いために解析できなかっただけのものは、「判定できない」ではなく、契約に数える。

   | JSON の `overview` の語 | 意味 | 次にすること |
   |---|---|---|
   | `within` | いまある情報で変換できる。外部契約か、BigQuery の文書から取った性質に頼るものの数を、同じ行に添える（`withinRestingOnContract`） | 要件を書き始める。契約に頼るものは、契約が守られることを外で確かめる |
   | `needsDefinition` | 外部契約を宣言すれば変換できる見込みがある。契約が無いままで調べられた範囲に、ほかの妨げは無い。宣言した後に、別の妨げが見つかることはある | `contractsNeeded` を見て契約の案を作る（下） |
   | `missingInformation` | 外部の入力テーブルのスキーマ、SQL が読むテーブルの宣言、dbt のコンパイル結果のどれかが足りない | 足りないものを渡して、もう一度診断する |
   | `undetermined` | 文を解析できなかったか、全体を調べられなかった。足りない情報は見つかっていない | 解析器のメッセージを読む |
   | `outside` | 対応していない機能がある | どの機能かを見て、知らせる |
   | `defectiveInput` | コンパイル成果物に欠陥があるか、宣言した列が、操作の作るテーブルの列と違う | プロジェクトか、宣言を直す |
2. **`WHAT TO DO NEXT`**: 次にできること。スキーマの分からない外部入力テーブルがあれば、そのすべての名前と、列の情報を取り出す問い合わせの文が出る（英数字と `_` と `-` 以外の文字を含む名前は、問い合わせには入らない）。Flowtract は、その問い合わせを実行しない。プロジェクトの操作が自分で作るテーブルは、まだ存在しないことがあるので、問い合わせには入れず、作る文を見て列を宣言するテーブルとして分けて並べる（JSON の `nextSteps` では `declareMadeTables`）。未対応の機能（`reportUnsupported`）には、最終テーブルか、その依存閉包のノードだけを挙げる。どの最終テーブルも依存しない操作や `on-run-start` などの妨げは、`DETAILS` のノードの一覧にすべて載る。並ぶ順は、大切さの順ではない。
3. **`DETAILS`**: 対象、妨げ、ノードごとの詳しい一覧。

**契約の候補。** `DETAILS` の `Contracts that could be declared` と、JSON の `contractsNeeded` に、見つかった妨げのうち、契約があれば除けるはずのものがすべて並ぶ。1 つにつき、ノード（`node`）、クエリ（`query`）、理由の文（`detail`）、ノードに、契約では除けない妨げもあるか（`nodeHasOtherObstacles`。契約が無いために調べられなかっただけのものは数えない）が付く。呼び出しごとに分かったことは、`calls` か `forms` のどちらかに入る。

`calls`: 解析器が知らず、名前がデータセットから書かれている関数を、診断のために仮に宣言できたとき。

| 項目 | 意味 |
|---|---|
| `function`、`written` | 関数の名前と、SQL に書かれている呼び出し |
| `nameCanBeDeclared` | その名前のまま契約の相手にできるか。`dataset.f` と `project.dataset.f` は、どちらもできる |
| `argumentTypes` | 引数の型 |
| `argumentTypesRestOnAssumption` | 真なら、引数の型が、ほかの知らない関数の仮の型に左右されている可能性がある |
| `resultType` | `calls` では、いつも `null`。結果の型は SQL からは分からない。関数の定義を見るか、管理している人に尋ねる |
| `analysedAsIfResultWere` | 解析が通ったときに仮定していた型。結果の型ではない |

`forms`: それ以外のとき。`ML.PREDICT` のようなテーブル関数、`SEARCH` のように Flowtract が意味を与えていない BigQuery の関数、集約として使った関数などである。

| 項目 | 契約のどこに書くか |
|---|---|
| `function` | 関数の名前。`callee.fn` |
| `form` | 呼び出しの形。`scalar`、`aggregate`、`window` か、字面だけから分かることを述べた英語の文。`form` |
| `arguments` | 引数ごとの、名前（`name`）と型か種類（`type`）。分からなければ `null`。名前は、テーブル関数の定数の引数なら `options`、式の中の関数なら `inputs` に書く |
| `resultType` | 結果の型。解析器が答えたときだけ入り、ほかは `null` |
| `columnsRead` | 引数の中で読む列 |
| `notKnown` | 分かっていないこと。関数の文書か、管理している人に確かめる |

`calls` も `forms` も空のことがある（モデルだけが分からない呼び出しなど）。仮の宣言でも解析できない文では、知らない関数がほかにもあっても、名前が挙がるのは初めの 1 つだけのことがある。そのときと、型が `null` のときは、コンパイル済みの SQL と、上流のノードの `columns` から、渡す列とその型を読む。契約があるのに呼び出しが合わないときは、`detail` が違いを述べる。

`contractTemplates`（文字の出力では `Contracts to begin with`）には、書くことになる契約の書き出しが、呼び方 1 通りにつき 1 つ、Lean の書き方で並ぶ。並んだ数が、書く契約の数である。`nodes` は、それを使うノード。
SQL と公式の参照文書から分かる名前、型、結果の列は埋めてある。`‹…›` は、利用者が埋める所で、埋めるまでコンパイルできない。NULL を返さないこと、失敗しないこと、行の数は、どの書き出しにも書いていない。
表関数の書き出しは SQL の字面から作るので、名前と型が合っているかは、`flowtract translate` で確かめる。証明には、契約が満たせることの証拠も要る。`fails` を書いていない契約は `Contract.realizable_of_fails` で、書いた契約は、許される行を 1 つ示して `Contract.realizable_of_row` で示せる。

ここに出ることは、契約に書いてよいことの根拠ではない。結果の範囲、NULL を返さないこと、失敗しないこと、同じ引数に同じ結果を返すことは、関数を知っている人に確かめてから書く（`docs/external-contracts.md`）。`contractsNeeded` には SQL の一部が入るので、組織の外に出さない。

JSON（`--format json`）では、1 が `overview`、2 が `nextSteps`・`missingSchemas`・`metadataQuery` に当たる。名前の一覧は、文字の出力では長ければ途中で切り、JSON では切らない。`artifacts` は、読んだ成果物のファイルの SHA-256 である。2 つの診断でこれが同じなら、同じ成果物を診断している。

詳しい一覧の区分は 5 つある。「範囲内」のほかは、同時にいくつも当てはまり、どれも示される。

| 出力の語 | 意味 | 次にすること |
|---|---|---|
| `within the range` | 変換が実際に渡された。**無条件に証明できるという意味ではない**（下の「何に頼るか」） | 要件を書き始められる |
| `additional definition needed` | 利用者が定義した関数、Flowtract が意味を与えていない BigQuery の関数（`ML.PREDICT`、`AI.GENERATE`、`SEARCH` など）、契約の無いモデル、契約と合わない呼び出しがある。その意味を外部契約で与える必要がある | 処理に何を期待するかを整理し、契約を書く（`docs/external-contracts.md`） |
| `unsupported feature` | Flowtract がまだ意味を与えていない機能がある | どの機能かを見る。SQL を変えるか、対応を待つ。報告は、公開の [Issue](https://github.com/januaraid/flowtract/issues/new?template=feature_request.yml) に、機能の名前と作り物の例だけで書く。SQL、テーブルやプロジェクトの名前、診断の中身など、機密は書かない（`docs/feedback-guide.md`） |
| `defective input` | コンパイル成果物の、そのノードに欠陥がある（SQL が空、宣言に無い依存先、名前の重複、依存の循環など）か、そのようなノードに依存している。または、宣言された入力テーブルを、プロジェクトの操作が、宣言と違う列で作る | プロジェクトを直し、コンパイルし直す。宣言が違うときは、操作の詳細に並ぶ 2 つの列の一覧を見て、宣言を直す。対応範囲の問題ではない |
| `cannot be determined` | 情報が足りないか、解析できなかった | 足りないもの（スキーマ、コンパイル結果）を補い、もう一度診断する |

**依存先に宣言されていないテーブルを読むとき。** SQL が読むのに、ノードの依存先に無いテーブルは、何であるかを分けて示す。間のノードを通して必ず先に作られるテーブルと、宣言されたソースは、宣言が無くても読めるので、妨げにならない。残らず示すのは、クエリが読むテーブルについてである。クエリの前後の文が読むテーブルは、解析器が見つからないと述べたものだけを、同じように分けて示す。

| 出力の語（`feature`） | 意味 | 次にすること |
|---|---|---|
| `read of a table that the project makes only after the node` | 読むテーブルは、このノードの後に作られる。見えるのは、前回までの実行の行である | 意図したことかを確かめる。まだ対応していない |
| `read of a table of the project without a declared order` | どちらが先に実行されるかが決まっていない。読む行が、実行ごとに違いうる | 同じ実行の行を読むつもりなら、依存を宣言する（`ref`） |
| `creation query that reads its own table after an earlier statement made it` | 同じノードの前の文がテーブルを作ってから、クエリが読む。SQL の誤りではない | 対応を待つか、書き方を変える |
| `read of the node's own table that nothing is seen to make first` | テーブルの無い実行では、必ず失敗する。テーブルが在るかどうかは、成果物からは分からない | 更新のときだけ読むつもりなら、読む部分を `${when(incremental(), …)}` か `is_incremental()` の中に入れる。全件更新でも前の行を残すつもりなら、そうせずに、クエリの前に `CREATE TABLE IF NOT EXISTS` を置く |
| `read of the node's own table that something else may make first` | ほかのノードの文、`CALL`、`IF` などが、先に作るかもしれない。候補を文に挙げる | テーブルの無いどの実行でも、候補のどれかが作るかを確かめる |
| `view in which BigQuery describes tables or jobs (INFORMATION_SCHEMA)` | 行は、BigQuery が何を実行したかで決まる。Flowtract は、その行を導かない | 列を付けてソースとして宣言すれば、外部の入力として扱える |
| `table that is neither a node nor a declared source` | 宣言がどこにも無い。似た名前がプロジェクトに在れば、文に挙げる | 名前の書き違いかを確かめ、違えばソースとして宣言する |

自分自身を依存先に宣言することは、直し方にならない。Dataform も dbt も受け付けない。

**プロジェクトが作る関数やモデルを、作る要素を待たずに使うとき。** 操作などが作るのに、使うノードがそれを依存先に宣言していないものは、ソースとして宣言してあっても、「判定できない」に区分し、作る要素を名指す。契約を書くだけでは変換が断るので、契約で対応できるものには数えない。モデルを作る操作（`CREATE MODEL`）はまだ変換できないため、依存先に宣言しても対象は断られる。その操作を別のプロジェクトに移し、モデルを使う関数の契約を書く。そのときは、次のことを外部で確かめる。モデルが、初回を含むどの実行の前からも在ること。実行の間と、依存閉包のビューを読む間に、モデルも、それが使うほかの関数やモデルも、置き換えたり、変えたり、消したりしないこと。再学習したどの版も、契約（出力の列、型と、契約が約束するほかのすべて）を満たすこと。実行と実行の間の再学習は、かまわない。

**何に頼るか。** 「範囲内」の対象には、証明が何に頼ることになるかが印として付く。文字の出力では、対象の行に `not unconditional: see below` と書かれ、続く行に中身が並ぶ（最終テーブルは初めの一覧、途中のテーブルはノードの一覧 `Nodes`）。JSON では `restsOn` である（変換されなかった対象では `null`）。どれも、その対象についての変換の結果から取り出したものである。どの対象にも当てはまる前提（外部入力テーブルが宣言のとおりであること、SQL が BigQuery で有効であること、読み取りの前提。JSON の `outsidePremises` と `warnings`）には、印が付かない。印の無い前提のうち、一部のテーブルにだけ当たるもの（既定の照合順序が設定されていないことなど）は、文字の出力では終わり近くの `for some of the tables within the range` の見出しの下に、何についてのものか、テーブルの数、文の初めの一文が並ぶ。JSON の `premisesOfTables` には、文の全体とテーブルの名前がある。`translate` が述べる前提は、このどれかに必ず現れる。`verify` だけが求める前提（行と値を隠す設定、実行中の入力の変化）は、診断には出ない。前提の文の全体は、`translate` と `verify` が述べる。

| 印 | 意味 |
|---|---|
| `rests on an external contract` | 対象か、その上流のどこかが、契約のある外部の処理を呼ぶ。証明は、実際の処理が契約のとおりに振る舞う範囲でだけ成り立つ。それは外で確かめる。契約の相手の名前も並ぶ |
| `rests on properties taken from the BigQuery documentation` | 対象か、その上流のどこかが `VECTOR_SEARCH` を呼び、プロジェクトがその契約を述べていない。BigQuery の文書から取った 2 つの性質（`docs/translate-guide.md` 2 章）だけを仮定するので、変換はできる。文書は、呼び出しが成功するとは述べていないので、正常実行は証明できない。**`verify` で検証を成立させるには、`VECTOR_SEARCH` の外部契約をプロジェクトに書く必要がある** |
| `premise added by Flowtract: …` | 件数（`COUNT`）、行番号（`ROW_NUMBER`）、文字列や配列の長さが、許されたどの計算の順でも、許されたどの結果を選んでも INT64 に収まることや、現在の日付・時刻を使う文が 2000 年から 2099 年まで（UTC）に、実行の順に始まることを、Flowtract が前提として加える。もとになったノードも並ぶ |
| `a condition that does not protect a subquery or an external call` | `IF`、`CASE`、`COALESCE`、`IFNULL`、`AND`、`OR` の中に、副問い合わせか外部の呼び出しがある。モデルでは、条件が何であってもそれを計算する。それが失敗しうるなら、条件で避けているように見えても、正常実行の証明でその失敗を除く必要がある。失敗が実際に起きるという意味ではない |
| `fails for some data: …` | データによっては BigQuery の上限を超えて失敗する呼び出しがある。STRING に書いた JSON を読むこと（入れ子が 1,000 段を超える文字列）、JSON を含みうる値から JSON を作ることや定数でない場所を書き換えること（500 段を超える結果）、定数でないパターンの `LIKE`（非常に長いパターン）の 3 種類である。正常実行の証明では、列についての前提などで除く必要がある。ノードの名前も並ぶ。例は `docs/translate-guide.md` の 5 章「深い JSON と長いパターンについて」 |
| `a logical or materialized view that is read after its tables were built` | 対象が、プロジェクトのテーブルを読む論理ビューか、マテリアライズドビューである。証明は、1 回の実行でテーブルができた後、ビューが直接読む外部の入力も変わらないうちに読んだときのことを述べる。それ以外の時点に何が見えるかは、述べない |
| `a table that is there before the run has the columns its SQL makes` | 閉包に、実行の前の内容を持ち越すテーブル（増分更新のテーブルか、自分のテーブルを `CREATE TABLE IF NOT EXISTS` で作ってから書く操作）か、前までの実行が残した内容として宣言した `<テーブル> (before)` がある。在るなら、その SQL が作る列と型をちょうど持つことが、目標の前提になる。実際のテーブルがそうであることは、外で確かめる。テーブルの名前も並ぶ |
| `the rows have to satisfy the declared keys` | 閉包のどこかの文か、強制される dbt の契約が、主キーか外部キーを宣言している。BigQuery はキーを確かめないが、頼って違う行を返すことがあるので、書く行がキーを守ることを、正常実行の証明で示す必要がある。変換の妨げではない。入力の性質だけで決まるなら、入力についての前提を書く。ノードの名前も並ぶ（JSON では `nodesWithDeclaredKeys`） |
| `a cast with FORMAT may take the year or the month from the moment of the run` | 書式を指定した `CAST` に、文字列に無い年（の上の桁）や月を、実行した時点から補うものがある（`CAST('03' AS DATE FORMAT 'DD')` など）。モデルは、ノードごとにも、後の読み取りでも、違う値を許すので、同じ値であることを使う要件は証明できない |
| `a result depends on who runs the statement (SESSION_USER)` | `SESSION_USER` は、文を実行した利用者である。モデルは、ノードごとにも、ビューを後で読むときにも、違う利用者を許す。結果が引数のほかに依るもののうち、印が付くのは、実行の時点、利用者、既定の時間帯だけである。印が無くても、名前で書いた時間帯の規則、鍵、BigQuery の版に依る関数があるかもしれない |
| `the default time zone is UTC` | 時間帯を書かずに TIMESTAMP や現在の日付・時刻を使う（使うかもしれない）文がある。同じスクリプトの前の方に `SET @@time_zone` も無い。モデルは、公式文書の既定である UTC で計算する。プロジェクト、組織、ジョブが別の既定を設定していないことは、外で確かめる。対象がビューなら、ビューを読む側の既定も UTC であること。TIMESTAMP を定数で書くか変換する文では、どこにも時間帯が書いてあるように見えても出る。見落としが無いことは証明していないからである。その場合は、時間帯を書かないところが無ければ、結果に関わらない（`translate` と `verify` の文が、どちらであるかを述べる）。JSON では `defaultTimeZoneUtc` |
| `a DATETIME written as text does not follow the option default_time_zone` | DATETIME のある文がある。結果に関わるのは、DATETIME を文字列で書いた（定数、文字列からの変換、`PARSE_DATETIME`）ときだけである。公式文書は、プロジェクトか組織のオプション `default_time_zone` の影響を受けると述べ、どう受けるかは述べない。`SET @@time_zone` が影響を消すとも述べないので、`SET` の後の文にも出る。このオプションを設定していないか、設定していても値が変わらないことを、外で確かめる。JSON では `writesDatetimeAsText` |
| `no input table demands a partition filter that is not recognised in the SQL` | 対象か、その上流のどこかが、パイプラインの作らないテーブルを、分割の列についての条件があると分からない形で読むか変える。そのテーブルが絞り込みを要求する（`require_partition_filter`）なら、BigQuery は文を断る。スキーマの宣言には、要求するかどうかを書く所が無い。認める条件の形は docs/translate-guide.md にある。要求しないことか、条件があることを、外で確かめる。ノードの名前も並ぶ。テーブルの名前は、`translate` の `outsidePremises` にある。JSON では `inputsReadWithoutPartitionFilter` |
| `something to confirm outside about single statements` | 上のほかに、読み飛ばした `GRANT` が成功すること、入力テーブルを絞っている列が分割の列であることなど、個々の文について外で確かめることがある。ノードの名前も並ぶ。文は、`translate` の `outsidePremises` にある |
| `a table read at an earlier point in time` | 対象か、その上流のどこかが、テーブルを過去の時点の内容で読む（`FOR SYSTEM_TIME AS OF`）。過去の版は、Lean プロジェクトで別の入力テーブルとして宣言する（`docs/translate-guide.md` の 3 章）。時点がタイムトラベルの期間の中にあり、その時点のテーブルが宣言した列を持っていたことは、外で確かめる。宣言が無ければ印ではなく `unsupported feature` になり、足す名前が示される |

**ノードの一覧（`Nodes`）の読み方。** 1 行に 2 つのことを分けて書く。初めは、そのノード自身のこと（`no obstacle of its own` か、自身の妨げの区分）、`with its closure:` のあとは、上流のすべてを含めた、テーブルとしての区分である。検証できるかどうかは、後のほうで決まる。上流に妨げがあれば、そのノードの名前が並ぶ。自身の妨げのほかに述べることが無ければ、後のほうは省く。JSON では、前者が `nodes` の `classes`、後者が `tables` の `classes` である。`nodes` の `queries` には、クエリごとの項目のほかに、更新の文とクエリの前後の文をまとめた `statements` の項目が並ぶことがある。前後の文を変換できなかったときは、その字面だけから使っている機能を挙げ（`syntaxOnly`）、宣言された依存先のすべてを読むとみなす。

**BigQuery か dbt 自身が受け付けないもの。** 妨げのうち、Flowtract の対応を待っても動かないと規則で分かっているものには、文字の出力では `not accepted by BigQuery itself:` か `not accepted by dbt itself:` に続けて根拠が付く。JSON では、`refusedBy`（`BigQuery` か `dbt`）と `ground` である。プロジェクトの側を直す。区分は `unsupported feature` のままである。付くのは次のものだけである。

- 設定: `merge_update_columns` と `merge_exclude_columns` の両方、列の無い `cluster_by`、空の `partition_by`、DATE の列の時間ごとの分割、分割の粒度を書かないか、`batch_size` と違う粒度を書いた microbatch、論理ビューかマテリアライズドビューには無いオプション。
- 作成のクエリの、テーブルの列にできない名前か型（名前の無い列、同じ名前の 2 つの列など）。
- `INTERSECT ALL` と `EXCEPT ALL`。

付いていないことは、BigQuery が受け付けるという意味ではない。解析器が断った文についても、BigQuery が断るかどうかは分からない。

妨げごとに、原因（文の出力では `cause`、`possible causes`、JSON では `cause`）が付く。

- 何の限界か: `project`（プロジェクトの欠陥。プロジェクトを直す）、`missingInformation`（渡されていない情報。利用者が渡す）、`contract`（外部契約を宣言するか、直す）、`flowtract`（Flowtract の限界。書き方を変えるか、開発者に知らせる）。
- どこまで確かか: `confirmed`（成果物の記載か、解析か、変換の結果から分かった）、`candidates`（候補。`tell` に見分け方がある。1 つずつ確かめる）、`unknown`（分からない）。
- 示した原因のほかに原因が無いことも、直せば必ず範囲内になることも、意味しない。

ほかの妨げの結果にすぎないものには、原因の代わりに、もとの妨げのあるノードの名前（`it comes from …`、JSON では `comesFrom`）が付く。**先に、そのノードを直す。** 例: 上流の列が分からないこと、契約の一覧の誤り。契約の一覧に誤りがあると、どのクエリも解析できない。誤りは最初のノードに 1 回だけ数え、契約の名前を挙げる。

妨げごとに、分かった根拠（basis）も付く。

- `analysis`: 解析器が文を解析した結果から分かった。変換が断る理由を、そのままの文で挙げている。一覧が完全だとは言えない（6 章）。
- `artifact`: 成果物の記載から分かった（対応していない更新の方式、足りないコンパイル結果など）。
- `syntaxOnly`: 文を解析できなかったので、**SQL の字面だけから分かった**。関数の呼び出しと主な構文の語を拾い、変換の規則が無いものを妨げに挙げる。型や意味は見ていない。漏れも、利用者の関数との取り違えもありうる。
- `provisional`: 解析器が知らない関数（利用者の関数など）を、この診断のためだけに、仮の型で宣言して解析し直した結果から分かった。結果の型を書いた文がプロジェクトに見つからない関数に使う。表関数と、集約として使われていて作る文の見つからない関数にはできず、その文は `syntaxOnly` になる（契約を宣言すれば、どちらも解析できる）。その関数のまわりにある別の妨げを見つけるためのもので、これによって「範囲内」になることは無い。関数の結果の型に左右されること（出力の列を含む）は分からず、下流にも渡さない。
- `statedType`: 契約の無い関数を、プロジェクトの文（`CREATE FUNCTION … RETURNS …`、`CREATE AGGREGATE FUNCTION`、`CREATE TABLE FUNCTION … RETURNS TABLE<…>`）の書いた結果の型で宣言して解析した結果から分かった。契約は、この文と同じ型を述べなければならないので、型は仮定ではない。契約が無いという妨げは残り、これによって「範囲内」になることは無い。引数の型が文の書いた型に合うかは、調べていない。そのため、この根拠による妨げの原因（`cause`）は `confirmed` にならず、`candidates` とその断りが付く。出力の列は下流に渡す。そのような列のテーブルは、JSON の `columnsFrom` が `sqlAndStatedTypes` になり、読むノードには `examined with columns that rest on a function without an external contract` と付く。集計では、仮の列だけで見つかった妨げ（`nodesBlockedBehindAssumedColumns`）には入れず、ふつうの妨げとして数える。使うのは、契約を宣言すれば受け付けられる関数だけで、`ANY TYPE` の結果、一時的な関数、操作やフックのスクリプトの中の呼び出しには使わない。
- `conversion`: 変換そのものが述べた理由である。
- `assumedColumns`: プロジェクトのテーブルの列を、渡されたメタデータのとおりと仮定した解析か変換から分かった。上流の SQL が解析できるようになると、列が変わり、この妨げも変わりうる。

読むときの注意:

- **欠陥のあるノードがあるとき。** 診断は止まらず、欠陥のあるノードとそれに依存するノードを分けて挙げ、残りのノードを、それらが無いものとして診断する。ただし `read`、`translate`、`verify` は、欠陥が直るまで、**どの対象についても**その成果物を断る（終了コード 3）。出力の初めの `Note:` がそれを述べる。対象を 1 つに絞り、その閉包に欠陥が無いときも同じで、そのことを出力に書く。テストやアサーションの欠陥も、ノードとともに示す。
- **診断も 3 で終わる欠陥。** ノードに分けられないものである。JSON やファイルとして読めない成果物、ツールの版が書かれていない成果物、Dataform のコンパイラ自身が誤りを報告している成果物（`graphErrors` が空でない。`dataform compile` が誤りを報告しなくなるまで直す）、知っている形と違う項目、互いに合わない dbt のコンパイル結果。
- **論理ビュー。** テーブルを読むビューも対象にできる。何を前提とするかは、上の表の `a logical or materialized view that is read after its tables were built` の行にある。クエリが失敗しうることは、妨げではない。
- **SQL が読まない依存先**（文の出力の `declared and not read by the SQL`、JSON の `unreadDependencies`）。宣言したが SQL がテーブルとして読まないもので、それ自体は妨げではない。依存閉包には含まれるので、そのノードの妨げは対象の妨げになる。外部の入力テーブルなら、スキーマが要る。モデルやルーチンなら、それを名指しする外部契約が要る。契約が名前を挙げるものは、SQL が呼ばなくても、この一覧には出ない（`translate` と `verify` は挙げる）。クエリが読むテーブルを決められないノードでは、一覧は空になる。Dataform のアサーションへの依存は、妨げではない。
- 解析器が断った文は、SQL の誤りか、スキーマが実際と違うのか、この解析器が知らない機能なのかを区別できない。メッセージを読んで判断する。`Function not found` は、「解析器が知らない関数」であり、利用者の関数とは限らない。書き間違いのこともある。`function neither the analyzer nor the public names know` は、名前に `.` の無い関数で、利用者が文の中で定義した関数か、一覧より新しい組み込み関数かを区別できない。
- **`SAFE.` を付けた外部の関数**（`SAFE. before a function whose meaning an external contract, or a definition in SQL, gives`）。変換は、契約のある関数を `SAFE.` 付きで呼ぶ文を断る。SQL で書かれた関数（本体を読むもの）の前の `SAFE.` も断る。BigQuery も受け付けない。契約を書いても範囲に入らないので、契約を書く前に、`SAFE.` を外せるかどうかを決める。
- **対応していない種類の文**（`statement CREATE MODEL`、`statement CREATE EXTERNAL TABLE` のような、`statement` で始まる名前）。その種類の文に対応していない。操作では、前の文が断られたときも、依存先の列が分からないときも、送るすべての文の種類を構文から読み、「使っているもの」に挙げる。集計（`--summary counts`）の `nodesUsing` は、その種類の文を送るノードの数である。
- **対応していない書き先**（`statement of a kind, or on a table, that is not followed`）。一覧に名前の無い種類の文か、前後の文が、ほかのノードのテーブルや、名前が `project.dataset.table` の形でないテーブルへ書いている。どのノードも作らないテーブルへ書く文は、そのスキーマの宣言があれば調べる。
- **深すぎる文**（`statement nested deeper than the reader follows`）。`a + b + c + …` のような長い式は、項の数だけ深い木になり、100 項を超えるあたりから読めなくなる。SQL の誤りでも、道具の失敗でもなく、Flowtract が読む深さの限界である。`translate` は終了コード 4 で断る。さらに深く、解析器自身のスタックが尽きた文は、道具の失敗として終了コード 5 で終わる（どこでそうなるかは、文の形による）。括弧で部分ごとにまとめるか、前の問い合わせの列に分ける。
- 解析できなかったノードの下流は、列が分からないので「判定できない」になる。上流の妨げを除くと、下流に別の妨げが見つかることがある。
- 「最終テーブル」は、ほかのテーブルやビューの SQL から読まれないもののことである（SQL が何を読むか分からないノードでは、宣言された依存先のすべてを読むとみなす）。出力を宣言した Dataform の操作（`hasOutput: true`）は、テーブルとして数える。ただし、送る文のすべてが外部テーブル、モデル、索引を作るもの（か、テーブルを残さないと分かる文）なら、テーブルに数えず、別に数える（冒頭の `Not counted as tables`、集計の `operationsWithoutTable`、JSON の `makesInsteadOfATable`）。索引を作るだけの操作は、そのテーブルを読むものとみなさない。モデルの学習に使うテーブルは、読まれるものとみなすので、最終テーブルに入らない。ほかの操作、ノートブック、データ準備が書くテーブルは、成果物からは分からないので、数えない。業務で最も大切なテーブルとは限らない。
- テストとアサーションは、テーブルを作らないので解析しない。Python のモデルのコードは、SQL ではないので見ない。
  Python のモデルのテーブルと、Dataform の実行時にコンパイルされるテーブルは、相手を `node:<テーブル>` とする外部契約が要るものとして挙げる。契約が
  あれば、そこから書いた問い合わせで先を調べる。

終了コード: 0 診断を渡した、2 使い方の誤り、3 成果物・対象の名前・メタデータのファイルが使えない、4 未対応のフレームワーク・方言・エンジンの組み合わせ、5 Flowtract の処理の失敗、または上限。**未対応の機能が見つかっても 0 である。**

## 4. 実務のプロジェクトを調べる手順

実務の環境で、利用者（またはその指示を受けた人）が行う。Flowtract の開発者は、環境にも結果にも触れない。

1. 組織の規則で、開発版のソフトウェアを動かしてよいこと、成果物とメタデータをその端末に置いてよいことを確かめる。
2. Flowtract を用意する（1 章）。`flowtract --version` の出力を控える。
3. 作業用のディレクトリを、**リポジトリの外に**作る。以下のファイルはすべてそこに置く。
4. 1 章のとおり、コンパイル成果物を取る。dbt の増分更新があれば 3 つとも取る。使ったコマンドとオプション（`--vars`、`--default-database`、dbt の `--target` など）を控える。設定ファイルに無く、リリースの設定や CI だけが渡している値があるので、本番と同じかを利用者に確かめる。
5. まずメタデータ無しで動かす。`WHAT TO DO NEXT` に、スキーマの要るテーブルの名前と、列の情報を取り出す問い合わせが並ぶ（JSON では `missingSchemas` と `metadataQuery`）。一覧は 2 つありうる。外部の入力テーブル（要る）と、SQL から列の分からない、プロジェクトのテーブル（在れば、その先まで調べられる）である。
6. それらのテーブルのメタデータを取り、1 つの `metadata.json` にまとめ（1 章「スキーマの渡し方」）、`--metadata` を付けて `diagnosis.txt` と `diagnosis.json`（`--format json`）を作る。**この 2 つは組織の中に留める。**
7. `diagnosis.txt` の `Metadata that was not used` が空に近く、`WHAT TO DO NEXT` にスキーマの足りないテーブルがほとんど残っていないことを確かめる。多く残ると、件数は「判定できない」に偏り、優先順位を決める材料にならない。
8. 同じオプションに `--summary counts --format json` を加えて `summary.json` を作る。件数を出したくなければ、`presence` にする。ファイルに入れるのは標準出力だけにする。失敗したときの標準エラーのメッセージには、テーブルの名前やパスが入りうる。
9. `summary.json` を開いて、全体を読む。5 章の内容しか無いことを、自分の目で確かめる。
10. 組織の規則に従って、`summary.json` を外に出してよいかを決める。

11. もう 1 度診断する見込みがあれば、作業用のディレクトリを組織の中に残す（次の節）。無ければ消す。

外部の AI に任せるときは、次のことを、診断を頼んだだけでは許したことにしない: プロジェクトの変更、他者のパッケージの取得と実行（写しの中でも。`npm ci`、`dataform install`、`dbt deps`、`npx @dataform/cli`、`@dataform/core` を取得する `dataform compile`）、パイプラインの実行、利用者のアカウントでの倉庫への接続（`dbt compile` とメタデータの取得を含む）、テーブルの行の読み取り、認証情報の扱い、外への送信、管理者の権限の使用。AI はその都度、利用者に尋ねる。同じ一覧が `flowtract --help`、`flowtract describe`、Agent Skill にある。

### もう 1 度診断する（再診断）

残しておくもの: コンパイル成果物、`metadata.json`、`diagnosis.txt` と `diagnosis.json`、使ったコマンド、`flowtract --version` の出力（診断の結果には、Flowtract の版は入らない）。残していなければ、初めからやり直す。

| 変わったもの | すること |
|---|---|
| Flowtract の版 | 新しい版をインストールし、`flowtract setup` を動かす。**同じ成果物とメタデータで**、同じコマンドを動かす。コンパイルもメタデータの取得も、やり直さない。`--project` を使っているなら、その Lean のプロジェクトを `flowtract upgrade` で新しい版に合わせる |
| 足りなかった列の情報 | 前の `metadata.json` に行を足し（1 つの平らな配列のまま）、同じ成果物で動かす |
| 足りなかった宣言（`declareSource`） | 診断を先へ進めるだけなら、そのテーブルの `bq show --format=json` の出力を `metadata.json` に足し、同じ成果物で動かす（写しは変えない）。宣言が無いことは、妨げとして残る。除くには、プロジェクトがテーブルを宣言し、読むノードもそれを `ref()`、`source()` か `dependencies` で参照して、コンパイルし直す |
| プロジェクトの SQL や設定 | 写しを作り直し、**前と同じオプションで**コンパイルし直す。列の変わった入力テーブルのメタデータも取り直す |
| 契約 | Lean のプロジェクトに契約を宣言し（下）、同じ成果物とメタデータに `--project` を加えて動かす |

- 新しい結果は、前の結果を上書きせず、別の名前（`diagnosis-2.txt`、`diagnosis-2.json`）で書く。
- **変えるのは 1 度に 1 つにする。** 版とプロジェクトを同時に変えると、どちらで結果が変わったかが分からない。
- テーブルごとに比べる。JSON の `tables` の `name`、`final`、`classes`（区分。`inRange` だけなら範囲内）と `obstacles` を見る。件数（`overview`）だけでは、入れ替わりが見えない。
- 「判定できない」から「範囲外」に変わったのは、悪くなったのではない。前に見えなかった妨げが見えた。1 つの妨げを除くと、その下流や、同じ文の残りに、別の妨げが見つかることがある。
- 前の版と件数を比べるときの注意は、5 章にある。

**契約を加えて診断する。** 診断だけなら、契約は要らない（契約の要るテーブルとして数えて終わる）。その先へ進むと決めたら:

1. `flowtract init --out <dir>/lean --name Shop` で Lean のプロジェクトを作る（リポジトリに置くと決めていれば、その場所に）。その中で `lake update flowtract-formal` を動かす。
2. `DETAILS` の `Contracts to begin with` を `Shop/Contracts.lean` に写し、`‹…›` を埋める。先頭に `import Flowtract.GoogleSql.Core.Contract` と `open Flowtract.GoogleSql.Core`、末尾に `def Shop.contracts : List Contract := [ … ]` を書く。結果の型は、関数の定義を見るか、管理している人に尋ねる。確かでない約束は書かない。
3. `flowtract.toml` の `[catalog]` に `contracts = "Shop.contracts"` を書き、`[verify]` の `specification` に挙がるモジュール（`Shop/Requirements.lean`）で `import Shop.Contracts` とする。
4. `--project <dir>/lean` を加えて、もう 1 度診断する。`--metadata` は、そのまま付けておく。

### 開発者に知らせるとよいこと

外に出してよいと決めたものだけを知らせる。上から順に役に立つ。

1. `summary.json` の全体。とくに `blockingSets`（最終テーブルを妨げている機能の組み合わせと、その組み合わせのテーブルの数）と `finalTables`（区分ごとの数）。対応を進める順序は、ここから決められる。
2. `flowtract --version` の出力、OS、かかった時間。
3. 名前の出ない項目（`function known to the analyzer, without a name in this list`、`another construct`、`function neither the analyzer nor the public names know` など）があれば、その正体（公開されている BigQuery の関数なら名前。社内の関数なら、書かずに「社内の関数」とだけ）。
4. 分かりにくかった文や、結果が誤っていると思ったところ。

SQL、テーブルの名前、`diagnosis.txt` の写し、画面の写真は、送らない。

## 5. 集計に入るもの、入らないもの

`--summary` の出力は、詳しい診断から名前を消して作るのではない。出力の値の型に、文字を入れる場所が無い。現れうる文字は、固定の一覧（`Flowtract.Assess.fixedTexts`）と、件数と、決まった区切りだけであることを、JSON の形（`toJson_fixed`）と文字の形（`lines_fixed`）の両方について証明している。

- 数え方: ノードの種類ごとの数だけは、テストとアサーションを含む。機能ごとのノードの数は、成果物の欠陥についてのほかは含まない。同じ名前のノードが 2 つ以上あるときは、機能ごとの数と欠陥のあるノードの数では 1 つと数える。`withoutSchema` は、クエリが読むか、ノードが依存先として宣言しているのに、スキーマの分からない入力テーブルの数である（変換は、読まれない依存先にもスキーマを求める）。契約が名前を挙げるモデルとルーチンは、入力テーブルに数えない。出力の `counted` に同じことが書いてある。
- 入るもの: フレームワークの種類、どのテーブルも 1 か所だけに数えた件数（`overview`。詳しい診断の `overview` と同じ語と数で、最終テーブルとすべてのテーブルについて。意味は 3 章の表）、ノードの種類ごとの数、欠陥のあるノードの数、外部入力テーブルの数とスキーマの無い数、区分ごとのテーブルの数、妨げがテーブル自身のノードにだけあるもの・上流にだけあるもの・両方にあるもの・妨げの無いものの数（`obstaclesFrom`）、「範囲内」の最終テーブルが何に頼るか（`finalTablesRestOn`。印とテーブルの数）と、プロジェクトの外部契約に頼るものの、契約のある相手の数ごとのテーブルの数（`finalTablesByNumberOfContracts`）、印のほかに外で確かめることのある「範囲内」の最終テーブルの数（`finalTablesWithPremisesAbout`。`default collation` のような決まった呼び名ごとで、文は入らない）、一覧にある機能の名前（公開されている GoogleSQL の関数・構文・型と、妨げの種類）と、使っているノードの数・妨げられているノードと最終テーブルの数。外部契約が意味を与えている機能は、組み込みの意味で使うものと分けて数える（`nodesUsingUnderExternalContract`、`presence` では `underExternalContract`。契約を述べていない `VECTOR_SEARCH` も、BigQuery の文書から取った性質だけによるものとして、ここに入る）。契約の相手の名前とモデルの名前は入らない（公開されている関数の名前は、機能の名前として入る）。
- 入らないもの: SQL、プロジェクト・データセット・テーブル・列・利用者の関数・モデルの名前、リテラル、コメント、ファイルのパス、解析器のメッセージ、ツールの版。解析器が知る関数の名前は、すべて一覧にある。一覧に無い関数は、名前を出さずに、利用者が定義した関数（`function defined by a user`）、解析器も公開の一覧も知らない関数、のどちらかとして数える。
- 区分ごとの数（`tables` と `finalTables`）は、区分の組み合わせごとに数える。1 つのテーブルに区分がいくつも付くことがあるので、「いま使えるもの」「情報が足りないもの」などの割合には `overview` を使う。
- `presence` には、件数も入らない（`overview` も載らない）。

**`v0.1.0-dev.5` の集計と比べるとき。** 形式の名前（`flowtract-assess-summary/1`）、区分の語、`tables` と `finalTables` の形は同じである。同じ成果物とメタデータで両方の版を動かせば、区分ごとの数を並べて比べられる。次の違いは、対応範囲が広がったこととは別の理由で、数を変える。

- `externalInputs` は、契約が名前を挙げるモデルとルーチンを数えない。
- 契約を宣言できる関数が増えた。`SEARCH` のように、Flowtract が意味を与えていない BigQuery の関数は、`unsupported feature` から `additional definition needed` に変わった。
- `function neither the analyzer nor the public names know` の区分は、`additional definition needed` から `unsupported feature` に変わった。
- 出力を宣言した Dataform の操作（`hasOutput: true`）を、テーブルに数える。`tables` の合計が増え、最終テーブルも入れ替わりうる。
- `nodesUsingFromSyntaxOnly` は、同じノードの別のクエリの解析で見つかった機能を数えない。
- 「何に頼るか」の印が増えた。新しい印は、前の版が述べていなかったことを述べる。印が増えただけでは、保証が弱くなったことを意味しない。`finalTablesWithPremisesAbout` は新しい項目で、同じことが言える。
- `nodesBlocked` は、最終テーブルか、その依存閉包のノードだけを数える（成果物の欠陥は、どのノードのものも数える）。どの最終テーブルも依存しないノードの妨げは、詳しい診断だけに載る。ほかの妨げの結果にすぎないものは、`nodesBlocked`、`finalTables`、`blockingSets` に数えない（そのテーブルにほかの妨げが無いときを除く）。
- 機能の一覧から `logical view over a table` が無くなり、前後の文についての項目が加わった。
- `overview` は、`v0.1.0-dev.6` で加わった。前の版の集計には無い。

前の版と比べるときは、情報か契約が足りない最終テーブルの数を、どちらの版の `--summary counts` からも、`blockingSets` で数える。`features` に `schema of an external input table not given`、`table that is neither a node nor a declared source`、`compile result not given` のどれかを含む組の `finalTables` を足すと、情報の足りないものの数になる。`features` に契約の要る機能（`function defined by a user`、`ML.PREDICT` などの関数、`model or program without an external contract`（`v0.1.0-dev.5` では `model without an external contract`）、`call that differs from its external contract` など、`features` の一覧で区分が `additional definition needed` のもの）を含む組についても、同じである。

詳しい診断の `overview` は、数え方そのものが変わったので、前の版の数とは比べない。前の版の `undetermined` は、`missingInformation`、`needsDefinition`（契約が無いために解析できなかっただけのもの）、`undetermined` に分かれ、解析器も公開の一覧も知らない 1 語の名前の関数を使うものは `outside` に移った。

**外に出してよいかどうかを、Flowtract は判断しない。** 使っている機能の種類やテーブルの数が秘密に当たるかどうかは、組織が決める。

診断が 0 以外で終わったときのメッセージ（標準エラー）は、集計ではない。ファイルのパスやテーブルの名前が入りうる。

## 6. 分からないこと、限界

- 要件が証明できるか、証明にどれだけの手間がかかるか。
- 解析できない文の中の、字面から拾えない妨げ（型、暗黙の変換、記号だけの演算子など）。`FROM ML.PREDICT(…)` のようなテーブル関数を解析器が知らないときは、列が分からないので仮の宣言もできず、その文の残りは字面からしか分からない。
- 読めない部分のまわりの、全体を見て初めて分かる妨げ。診断は、読めない部分を仮の部品に置き換えた文と、部分ごとの式や副問い合わせに、変換と同じ規則を当てる。置き換えても読めない部分が残ったときは、`part of a statement that was not examined in full` という妨げを加え、「判定できない」にも区分する。
- 実際のテーブルが、メタデータや宣言のとおりか。成果物が、本番で動くものと同じか。
- 変数や日付によって違う SQL になるとき、渡していない成果物について。
- 「追加の定義が必要」と区分するのは、契約を宣言できる名前だけである（`Feature.additional_declarable`。規則は、契約の宣言を受け付けるものと同じ）。契約の候補の `nameCanBeDeclared` も、同じ規則による。
- 解析できなかった文の字面から妨げを挙げるとき、型の変換（`CAST`）と疑似列の扱いは手で書いている。誤っていれば、字面からの一覧が変わる。「範囲内」の判定には関わらない。
- 契約の候補に示す引数の型と呼び出しの文は、解析器の答えから取り出したもので、正しいことは証明していない。契約を宣言した後の呼び出しとの照合は、変換が行う。
- 妨げを漏れなく挙げることは、証明していない。漏れても、対象が「範囲内」と示されることは無い。変換が述べる理由がすべて挙がること（`analysed_reasons`）と、変換が断る対象が「範囲内」にならないことは、証明している（`result_inRange_translates`。欠陥のあるノードがある成果物では、それらを除いた成果物の変換について）。
