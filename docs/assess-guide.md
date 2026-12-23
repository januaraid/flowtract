# `flowtract assess` の使い方（適用できるかどうかの診断）

コンパイル済みの Dataform・dbt のプロジェクトを調べ、どのテーブルが Flowtract の対応範囲にあり、何が妨げになっているかを示すコマンドの手引きである。
この文書は、実装者（AI）が書いたもので、オーナーの承認を受けていない。形式仕様（`formal/Flowtract/Assess/`、要件 REQ-52）と食い違う場合は、形式仕様が正しい。

**最初に知っておくこと。**

- **診断は検証ではない。** 「範囲内」は、SQL を形式モデルに変換できることだけを意味する。要件が証明できることも、検証が成立することも意味しない。終了コード 0 は「診断を渡した」ことである。
- 要件、証明、Lean のプロジェクトは要らない。コンパイル成果物だけで始められる。
- BigQuery に接続せず、SQL を実行せず、どこにも送信しない。ファイルも書かない（`--project` を指定したときだけ、そのプロジェクトの `.flowtract` でスキーマの宣言をビルドする）。
- 出力は 2 種類ある。**詳しい診断には、テーブルや列の名前と、SQL についてのメッセージが入る。** `--summary` の集計には、決まった語彙と件数しか入らない（5 章）。

## 1. 用意するもの

1. **`assess` を含む Flowtract の実行ファイル。** 公開済みの開発版（`v0.1.0-dev.4` まで）には、`assess` が入っていない。次の公開はまだ決まっていないので、いまは次のどちらかで用意する。
   - **ソースからビルドする。** `README.md` の、ソースからのビルドの節に従う。必要なのは、このリポジトリの `assess` を含むコミット、Rust と Lean のツールチェーン、解析器の束（`FLOWTRACT_ANALYZER_BUNDLE`）である。できた 5 つの実行ファイル（`flowtract` と、`formal/.lake/build/bin` の `flowtract-model`、`flowtract-read`、`flowtract-translate`、`flowtract-verify`）を、1 つのディレクトリに置く。
   - **手元で作った圧縮ファイルを使う。** 上のビルドを済ませた人が `scripts/release_package.py` で配布物と同じ形の圧縮ファイルを作り、`scripts/release_check.py` で中身を確かめて、同じ OS の端末に渡す。受け取った側は、展開して `bin` を PATH に加えるだけでよく、Rust も解析器の束も要らない。手順は 4 章の「圧縮ファイルを手元で作る」にある。これは公開された版ではないので、`.sha256` のファイルも作った人から直接受け取る。

   `flowtract assess` と打つと、`assess` を含む版なら、使い方の誤りとして必要なオプションが示される。どちらの場合も、Lean のツールチェーンが要る（`README.md` の「Installation and a first run」。Lean のプログラムが、その共有ライブラリを使う）。ここまでが環境の準備で、ネットワークを使う。診断そのものは使わない。
2. **コンパイル成果物。** `flowtract read` と同じものである。
   - Dataform: `dataform compile --json` の出力をそのまま保存する。PowerShell では `cmd /c "dataform compile --json > compiled.json"` とする（PowerShell 5.1 の `>` は UTF-16 で書き、成果物としては断られる）。
   - dbt: `dbt compile` の `target` ディレクトリ。増分更新のモデルがあれば、3 つの結果（初回作成、増分更新、`--full-refresh`）を別のディレクトリに取る。1 つだけでも診断は動くが、増分更新のモデルは「判定できない」（コンパイル結果が足りない）になる。`dbt compile` は、dbt が BigQuery に接続することがある。
3. **外部入力テーブルのスキーマ（あるほうがよい）。** パイプラインが読むが作らないテーブルの列と型である。無くても動くが、そのテーブルを読む SQL は解析できず、字面から分かることだけになる。下流も「判定できない」になる。

### スキーマの渡し方

どちらか、または両方を使える。同じテーブルが両方にあれば、Lean の宣言を使う。

- `--metadata <ファイル>`: テーブルのメタデータの JSON。次のどちらかの形で、利用者が自分の環境で取得する。**Flowtract は取得しない。**
  - データセットのすべての列を 1 回で取る（問い合わせなので、利用料の対象になりうる）:

    ```sh
    bq query --use_legacy_sql=false --format=json --max_rows=1000000 \
      'SELECT table_catalog, table_schema, table_name, column_name, ordinal_position, is_nullable, data_type
       FROM `my-project.raw.INFORMATION_SCHEMA.COLUMNS`' > metadata.json
    ```

    `--max_rows` を省くと 100 行で切れ、列の足りないスキーマになる。データセットが複数あるときは、`UNION ALL` でまとめる。
  - テーブル 1 つの `bq show --format=json my-project:raw.orders` の出力、またはその配列。
  - 使わないテーブルが入っていても構わない（使わなかった数が示される）。読めない項目や、列の番号（`ordinal_position`）が重なっているテーブルは、そのテーブルだけを使わず、理由を示して続ける。番号が抜けているのは正常である（列を消しても、BigQuery は残りの番号を詰めない）。番号は、列の順序としてだけ使う。
  - 取り込み時刻で分割したテーブルの一覧には、番号の無い隠れた列 `_PARTITIONTIME` が出る。`SELECT *` に現れない疑似列なので、テーブルの列には加えない（`flowtract-translate --import-bq-schema` も同じく加えない）。その列を名指しで読む SQL は、いまは変換できない。診断は `pseudo_column` として示す。PowerShell が書いた UTF-16 のファイルも読む。
- `--project <ディレクトリ>`: スキーマを宣言した Lean のプロジェクト（`docs/translate-guide.md` 2 章）。外部の処理（`ML.PREDICT`、利用者の関数など）の契約を宣言していれば（`flowtract.toml` の `[catalog]` の `contracts`。`docs/external-contracts.md`）、診断はそれも使う。契約はメタデータのファイルでは渡せない。契約の無い外部の処理は、「追加の定義が必要」として挙がる。

メタデータが実際のテーブルのとおりであることは、確かめない。**`translate` と `verify` は、`--metadata` を受け付けない。** 要件を書く段階では、同じ列を Lean で宣言する（`flowtract import-bq-schema` で作れる）。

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

区分は 5 つある。「範囲内」のほかは、同時にいくつも当てはまり、どれも示される。

| 出力の語 | 意味 | 次にすること |
|---|---|---|
| `within the technical range` | 変換が実際に渡された。**無条件に証明できるという意味ではない**（下の「何に頼るか」） | 要件を書き始められる |
| `additional definition needed` | 利用者が定義した関数、モデルを呼び出す関数（`ML.`、`AI.` など）、契約の無いモデル、契約と合わない呼び出しがある。その意味を外部契約で与える必要がある | 処理に何を期待するかを整理し、契約を書く（`docs/external-contracts.md`） |
| `unsupported feature` | Flowtract がまだ意味を与えていない機能がある | どの機能かを見る。SQL を変えるか、対応を待つ |
| `defective input` | コンパイル成果物の、そのノードに欠陥がある（SQL が空、宣言に無い依存先、名前の重複、依存の循環など）か、そのようなノードに依存している | プロジェクトを直し、コンパイルし直す。対応範囲の問題ではない |
| `cannot be determined` | 情報が足りないか、解析できなかった | 足りないもの（スキーマ、コンパイル結果）を補い、もう一度診断する |

**何に頼るか。** 「範囲内」の対象には、証明が何に頼ることになるかが印として付く。文字の出力では、対象の行に `not unconditional: see below` と書かれ、続く行に中身が並ぶ（最終テーブルは初めの一覧、途中のテーブルはノードの一覧 `Nodes`）。JSON では `restsOn` である（変換されなかった対象では `null`）。どれも、その対象についての変換の結果から取り出したもので、`translate` と `verify` が述べることと同じである。

| 印 | 意味 |
|---|---|
| `rests on an external contract` | 対象か、その上流のどこかが、契約のある外部の処理を呼ぶ。証明は、実際の処理が契約のとおりに振る舞う範囲でだけ成り立つ。それは外で確かめる。契約の相手の名前も並ぶ |
| `premise added by Flowtract: …` | 件数（`COUNT`）、行番号（`ROW_NUMBER`）、文字列や配列の長さが INT64 に収まることを、Flowtract が前提として加える。もとになったノードも並ぶ |
| `a condition that does not protect a subquery or an external call` | `IF`、`CASE`、`COALESCE`、`IFNULL`、`AND`、`OR` の中に、副問い合わせか外部の呼び出しがある。モデルでは、条件が何であってもそれを計算する。それが失敗しうるなら、条件で避けているように見えても、正常実行の証明でその失敗を除く必要がある。失敗が実際に起きるという意味ではない |

**ノードの一覧（`Nodes`）の読み方。** 1 行に 2 つのことを分けて書く。初めは、そのノード自身のこと（`no obstacle of its own` か、自身の妨げの区分）、`with its closure:` のあとは、上流のすべてを含めた、テーブルとしての区分である。検証できるかどうかは、後のほうで決まる。上流に妨げがあれば、そのノードの名前が並ぶ。自身の妨げのほかに述べることが無ければ、後のほうは省く。JSON では、前者が `nodes` の `classes`、後者が `tables` の `classes` である。

妨げごとに、分かった根拠（basis）が付く。

- `analysis`: 解析器が文を解析した結果から分かった。変換が断る理由を、そのままの文で挙げている。一覧が完全だとは言えない（6 章）。
- `artifact`: 成果物の記載から分かった（増分更新、マテリアライズドビューなど）。
- `syntaxOnly`: 文を解析できなかったので、**SQL の字面だけから分かった**。関数の呼び出しと主な構文の語を拾い、変換の規則が無いものを妨げに挙げる。型や意味は見ていない。漏れも、利用者の関数との取り違えもありうる。
- `provisional`: 解析器が知らない関数（利用者の関数など）を、この診断のためだけに、仮の型で宣言して解析し直した結果から分かった。行ごとに値を返す関数だけにできる（テーブル関数と、集約として使われている利用者の関数にはできず、その文は `syntaxOnly` になる）。その関数のまわりにある別の妨げを見つけるためのもので、これによって「範囲内」になることは無い。関数の結果の型に左右されること（出力の列を含む）は分からず、下流にも渡さない。
- `conversion`: 変換そのものが述べた理由である。

読むときの注意:

- **欠陥のあるノードがあるとき。** 診断は止まらず、欠陥のあるノードとそれに依存するノードを分けて挙げ、残りのノードを、それらが無いものとして診断する。ただし `read`、`translate`、`verify` は、欠陥が直るまで、**どの対象についても**その成果物を断る（終了コード 3）。出力の初めの `Note:` がそれを述べる。対象を 1 つに絞り、その閉包に欠陥が無いときも同じで、そのことを出力に書く。テストやアサーションの欠陥も、ノードとともに示す。
- **診断も 3 で終わる欠陥。** ノードに分けられないものである。JSON やファイルとして読めない成果物、ツールの版が書かれていない成果物、Dataform のコンパイラ自身が誤りを報告している成果物（`graphErrors` が空でない。`dataform compile` が誤りを報告しなくなるまで直す）、知っている形と違う項目、互いに合わない dbt のコンパイル結果。
- **論理ビュー。** テーブルを読むビューを対象にすること（`logical view over a table`）には、まだ対応していない。クエリが失敗しうることは、妨げではない。
- **SQL が読まない依存先**（`declared dependency the SQL does not read`）。宣言したが SQL がテーブルとして読まないものである。実行の順だけを決めるものなら、補うべき情報は無い（いまの変換は受け付けない）。モデルやルーチンなら、それを名指しする外部契約が要る。Dataform のアサーションへの依存は、妨げではない。
- 解析器が断った文は、SQL の誤りか、スキーマが実際と違うのか、この解析器が知らない機能なのかを区別できない。メッセージを読んで判断する。`Function not found` は、「解析器が知らない関数」であり、利用者の関数とは限らない。`function neither the analyzer nor the public names know` は、名前に `.` の無い関数で、利用者が文の中で定義した関数か、一覧より新しい組み込み関数かを区別できない。
- `WHERE` も `GROUP BY` も `HAVING` も無い `QUALIFY` を、この解析器は断る。そのような文は「解析器が断った文」として挙がる。BigQuery がどう扱うかについては、何も述べない。
- **深すぎる文**（`statement nested deeper than the reader follows`）。`a + b + c + …` のような長い式は、項の数だけ深い木になり、100 項を超えるあたりから読めなくなる。SQL の誤りでも、道具の失敗でもなく、Flowtract が読む深さの限界である。`translate` は終了コード 4 で断る。さらに深く、解析器自身のスタックが尽きた文は、道具の失敗として終了コード 5 で終わる（どこでそうなるかは、文の形による）。括弧で部分ごとにまとめるか、前の問い合わせの列に分ける。
- 解析できなかったノードの下流は、列が分からないので「判定できない」になる。上流の妨げを除くと、下流に別の妨げが見つかることがある。
- 「最終テーブル」は、ほかのテーブルやビューの SQL から読まれないもののことである（SQL が何を読むか分からないノードでは、宣言された依存先のすべてを読むとみなす）。業務で最も大切なテーブルとは限らない。
- テストとアサーションは、テーブルを作らないので解析しない。Python のモデルのコードは、SQL ではないので見ない。

終了コード: 0 診断を渡した、2 使い方の誤り、3 成果物・対象の名前・メタデータのファイルが使えない、4 未対応のフレームワーク・方言・エンジンの組み合わせ、5 Flowtract の処理の失敗、または上限。**未対応の機能が見つかっても 0 である。**

## 4. 実務のプロジェクトを調べる手順

実務の環境で、利用者（またはその指示を受けた人）が行う。Flowtract の開発者は、環境にも結果にも触れない。

1. 組織の規則で、開発版のソフトウェアを動かしてよいこと、成果物とメタデータをその端末に置いてよいことを確かめる。
2. `assess` を含む Flowtract を用意する（1 章）。圧縮ファイルを受け取ったときは、チェックサムを確かめる。`flowtract --version` の出力を控える。
3. 作業用のディレクトリを、**リポジトリの外に**作る。以下のファイルはすべてそこに置く。
4. 1 章のとおり、コンパイル成果物を取る。dbt の増分更新があれば 3 つとも取る。
5. まずメタデータ無しで動かす。`External input tables without a schema` に、スキーマの要るテーブルが並ぶ。
6. それらのデータセットのメタデータを取り、`--metadata` を付けて `diagnosis.txt` と `diagnosis.json`（`--format json`）を作る。**この 2 つは組織の中に留める。**
7. `diagnosis.txt` の `Metadata that was not used` と `External input tables without a schema` が空に近いことを確かめる。多く残ると、件数は「判定できない」に偏り、優先順位を決める材料にならない。
8. 同じオプションに `--summary counts --format json` を加えて `summary.json` を作る。件数を出したくなければ、`presence` にする。
9. `summary.json` を開いて、全体を読む。5 章の内容しか無いことを、自分の目で確かめる。
10. 組織の規則に従って、`summary.json` を外に出してよいかを決める。

終わったら、作業用のディレクトリを消す。

### 圧縮ファイルを手元で作る

ソースからのビルドができる端末で行う。できる圧縮ファイルは、その端末の OS 用のものである。

```sh
export FLOWTRACT_RELEASE_TAG=<v から始まる、公開していない開発版の名前。例: v0.1.0-dev.5>
export FLOWTRACT_RELEASE_COMMIT=$(git rev-parse HEAD)
export FLOWTRACT_ANALYZER_BUNDLE=<解析器の束のディレクトリ>
(cd formal && lake build && lake build flowtract-model flowtract-read flowtract-translate flowtract-verify)
export CARGO_ENCODED_RUSTFLAGS="$(python scripts/check_no_local_paths.py --flags)"
cargo build --release
python scripts/release_package.py --tag $FLOWTRACT_RELEASE_TAG --commit $FLOWTRACT_RELEASE_COMMIT --out <出力先>
python scripts/release_check.py <出力先>/flowtract-*.zip      # Linux と macOS では .tar.gz
```

Windows では、`<出力先>` を短くする（例: `C:\ft`）。圧縮ファイルの中のファイルのパスが OS の上限（259 文字）を超えると、作れない。

名前を付けても、Git のタグは作られず、何も公開されない。圧縮ファイルの中の見本（`examples/`）は、まだ存在しないタグの Lean パッケージを名指しするので、ビルドできない。`assess` は、`--project` を指定しない限り、Lean パッケージを使わない。

### 開発者に知らせるとよいこと

外に出してよいと決めたものだけを知らせる。上から順に役に立つ。

1. `summary.json` の全体。とくに `blockingSets`（最終テーブルを妨げている機能の組み合わせと、その組み合わせのテーブルの数）と `finalTables`（区分ごとの数）。対応を進める順序は、ここから決められる。
2. `flowtract --version` の出力、OS、かかった時間。
3. 名前の出ない項目（`function known to the analyzer, without a name in this list`、`another construct`、`function neither the analyzer nor the public names know` など）があれば、その正体（公開されている BigQuery の関数なら名前。社内の関数なら、書かずに「社内の関数」とだけ）。
4. 分かりにくかった文や、結果が誤っていると思ったところ。

SQL、テーブルの名前、`diagnosis.txt` の写し、画面の写真は、送らない。

## 5. 集計に入るもの、入らないもの

`--summary` の出力は、詳しい診断から名前を消して作るのではない。出力の値の型に、文字を入れる場所が無い。現れうる文字は、固定の一覧（`Flowtract.Assess.fixedTexts`）と、件数と、決まった区切りだけであることを、JSON の形（`toJson_fixed`）と文字の形（`lines_fixed`）の両方について証明している。

- 数え方: ノードの種類ごとの数だけは、テストとアサーションを含む。機能ごとのノードの数は、成果物の欠陥についてのほかは含まない。同じ名前のノードが 2 つ以上あるときは、機能ごとの数と欠陥のあるノードの数では 1 つと数える。`withoutSchema` は、クエリが読むのにスキーマの分からない入力の数である。出力の `counted` に同じことが書いてある。
- 入るもの: フレームワークの種類、ノードの種類ごとの数、欠陥のあるノードの数、外部入力テーブルの数とスキーマの無い数、区分ごとのテーブルの数、「範囲内」の最終テーブルが何に頼るか（`finalTablesRestOn`。印とテーブルの数）と、外部契約に頼るものの、呼び出す相手の数ごとのテーブルの数（`finalTablesByNumberOfContracts`）、一覧にある機能の名前（公開されている GoogleSQL の関数・構文・型と、妨げの種類）と、使っているノードの数・妨げられているノードと最終テーブルの数。外部契約が意味を与えている機能は、組み込みの意味で使うものと分けて数える（`nodesUsingUnderExternalContract`、`presence` では `underExternalContract`）。契約の相手の名前とモデルの名前は入らない（公開されている関数の名前は、機能の名前として入る）。
- 入らないもの: SQL、プロジェクト・データセット・テーブル・列・利用者の関数・モデルの名前、リテラル、コメント、ファイルのパス、解析器のメッセージ、ツールの版。解析器が知る関数の名前は、すべて一覧にある。一覧に無い関数は、名前を出さずに、利用者が定義した関数（`function defined by a user`）、解析器も公開の一覧も知らない関数、のどちらかとして数える。
- `presence` には、件数も入らない。

**外に出してよいかどうかを、Flowtract は判断しない。** 使っている機能の種類やテーブルの数が秘密に当たるかどうかは、組織が決める。

診断が 0 以外で終わったときのメッセージ（標準エラー）は、集計ではない。ファイルのパスやテーブルの名前が入りうる。

## 6. 分からないこと、限界

- 要件が証明できるか、証明にどれだけの手間がかかるか。
- 解析できない文の中の、字面から拾えない妨げ（型、暗黙の変換、記号だけの演算子など）。`FROM ML.PREDICT(…)` のようなテーブル関数を解析器が知らないときは、列が分からないので仮の宣言もできず、その文の残りは字面からしか分からない。
- 読めない部分のまわりの、全体を見て初めて分かる妨げ。診断は、読めない部分を仮の部品に置き換えた文と、部分ごとの式や副問い合わせに、変換と同じ規則を当てる。置き換えても読めない部分が残ったときは、`part of a statement that was not examined in full` という妨げを加え、「判定できない」にも区分する。
- 実際のテーブルが、メタデータや宣言のとおりか。成果物が、本番で動くものと同じか。
- 変数や日付によって違う SQL になるとき、渡していない成果物について。
- 「追加の定義が必要」と「未対応の機能」の区別のうち、モデルを呼び出す関数の見分け方（名前が `ML.`・`AI.` で始まるか、`EXTERNAL_QUERY` か）は、手で書いた規則である。また、解析できなかった文の字面から妨げを挙げるとき、型の変換（`CAST`）と疑似列の扱いも手で書いている。誤っていれば、妨げの区分や、字面からの一覧が変わる。「範囲内」の判定には関わらない。
- 妨げを漏れなく挙げることは、証明していない。漏れても、対象が「範囲内」と示されることは無い。変換が述べる理由がすべて挙がること（`analysed_reasons`）と、変換が断る対象が「範囲内」にならないことは、証明している（`result_inRange_translates`。欠陥のあるノードがある成果物では、それらを除いた成果物の変換について）。
