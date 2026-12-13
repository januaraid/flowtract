# `flowtract translate` の使い方

コンパイル済みの SQL を、形式検証に使う Lean の形式モデルに変換するコマンドの、実用上の手引きである。
この文書と、ここで説明するコマンドは、実装者（AI）が書いたもので、オーナーの承認を受けていない。形式仕様（`formal/Flowtract/Translate.lean`）と
食い違う場合は、形式仕様が正しい。

**最初に知っておくこと。**

- **変換は検証ではない。** `translate` は、証明目標を作らず、証明を検査せず、何も検証しない。終了コード 0 は「変換の結果を出した」ことだけを表す。
  検証エンジン（証明目標の生成と証明の検査）は、まだ無い。
- 対応している SQL は小さい（5 章）。増分更新のテーブルを含む対象、JOIN、集約は、理由つきで断られる。
- Flowtract は、BigQuery に接続せず、SQL を実行せず、Dataform も dbt も実行しない。コンパイルと、スキーマの情報の取得は、利用者（または外部の AI）が行う。
- 配布物は無い。いまは、このリポジトリをソースからビルドして使う（`README.md` の「Building」）。

## 1. 用意するもの

1. **コンパイル成果物。** `flowtract read` と同じものである。Dataform は `dataform compile --json` の出力そのまま。dbt は `dbt compile` の `target`
   ディレクトリで、増分更新のモデルがあれば 3 つ（初回作成、増分更新、`--full-refresh`）。先に `flowtract read` で読めることを確かめるとよい。
2. **Lean のプロジェクト。** 外部入力テーブルのスキーマを宣言する（2 章）。`lake build` でビルドしておく。
3. **解析器を組み込んだ `flowtract`** と、その隣の `flowtract-translate`・`flowtract-model`。Lean のツールチェーンの共有ライブラリが、
   呼び出し側の環境から見えること（Windows ではツールチェーンの `bin` を `PATH` に、ほかでは `lib/lean` をライブラリのパスに置く）。

## 2. 外部入力テーブルのスキーマを Lean で宣言する

パイプラインが読むが作らないテーブル（Dataform の declaration、dbt の source）のスキーマは、Lean で宣言する。Lean が正本であり、JSON などの別の管理の
仕組みは無い。プロジェクトに、`List Flowtract.Schema.Table` 型の定数を 1 つ書く。`testdata/shop/dataform/flowtract/Shop/Inputs.lean` の例（抜粋）:

```lean
import Flowtract.Schema

namespace Shop

open Flowtract.Schema

def inputs : List Table :=
  [ { table := "flowtract-fixture.raw.orders"
      columns :=
        [ { name := "order_id", type := .int64 },
          { name := "customer_id", type := .int64 },
          { name := "amount_cents", type := .int64 },
          { name := "is_cancelled", type := .bool },
          { name := "ordered_at", type := .timestamp },
          { name := "updated_at", type := .timestamp } ] } ]

end Shop
```

- テーブルの名前は `project.dataset.table` の完全な名前で、**コンパイル済みの SQL に書かれているとおり**に書く（大文字・小文字の違いも、食い違いとして断られる）。
- 列は、実際のテーブルの順に、**すべて**書く。Flowtract が値を扱えない型（TIMESTAMP、STRING など）の列も書く。宣言は実際の形を述べるもので、
  使わない列を省くためのものではない。
- 列ごとに、名前、型、必要ならモード（NULLABLE・REQUIRED・REPEATED。省けば NULLABLE）、型の引数、STRUCT のフィールドなどを書ける
  （`formal/Flowtract/Schema.lean`）。
- 宣言は、列の形だけを述べる。値についての前提（一意である、NULL が無い、など）は、ここには書かない（別の役割で、要件の前提として書く）。
- 定数は**リテラル**として書く。計算で作った値（関数の呼び出しなど）は「リテラルでない」として断られる。Flowtract は、この定数を、ビルド済みの
  プロジェクトから値として読むだけで、プロジェクトのコードを評価しない。
- 1 つの宣言を、複数の要件体系から共有できる。

`flowtract.toml` の `[catalog]` に、定数の名前を書く:

```toml
[catalog]
# ...
schemas = "Shop.inputs"
```

プロジェクトは、Flowtract の形式仕様の Lean パッケージに依存する必要がある（`import Flowtract.Schema` のため）。試験用のプロジェクトは、このリポジトリの
`formal/` へのパスで依存している（`lakefile.toml` の `[[require]]`）。リポジトリの外のプロジェクトからの依存のしかたは、配布の形とともに、まだ決まっていない。

**実環境のテーブルが宣言のとおりであることは、Flowtract は確かめない。** 外部で確認する前提であり、`translate` の答えが、確認すべき具体的なスキーマを挙げる（4 章）。

## 3. BigQuery のメタデータから宣言を作る

手で書き写す代わりに、テーブルのメタデータから、宣言の Lean のソースを決定的に作れる。**Flowtract は接続しない。** `bq` を実行するのは、利用者か外部の AI である。

```sh
# 利用者が、自分の環境で実行する（Flowtract の外）
bq show --format=json my-project:raw.orders > orders.json

# 決定的な変換。標準入力のメタデータを読み、Lean のソースを標準出力に書く。どこにも接続しない
flowtract-translate --import-bq-schema Shop.inputs < orders.json > Shop/Inputs.lean
```

- 入力は、1 つのテーブルの JSON、または、そのようなテーブルの JSON の配列である（複数のテーブルを 1 つの定数にするときは、配列にまとめる）。
- 出力は、`import Flowtract.Schema` で始まり、`def Shop.inputs : List Flowtract.Schema.Table := [...]` を定義するソースである。同じ入力からは、常に同じ文字になる。
  名前空間の中に置くなどの整形は、利用者が行ってよい（値を変えないこと）。
- 受け付けるのは、種別が TABLE のものだけである。ビュー、マテリアライズドビュー、外部テーブル、スナップショット、種別の無いものは断る。
- 規則の無い項目を持つメタデータは断る。知らない型の名前は「知らない型」として宣言に残し、近い型に読み替えない
  （その列を持つテーブルを読む SQL は、いまは断られる。5 章）。
- 終了コード: 0 ソースを書いた、3 メタデータを断った（理由は標準エラー出力）、2 引数の誤り。
- メタデータの JSON は一時的な材料である。Git で管理するのは、Lean の宣言のほうである。メタデータには実環境の名前が入るので、置き場所に注意する。

メタデータそのものが正しいことと、この変換が BigQuery のメタデータを正しく読んでいることは、証明の外にある。

## 4. 実行と、答えの読み方

```sh
flowtract translate --framework dataform --dialect googlesql --engine bigquery \
  --project path/to/flowtract-project \
  --compiled path/to/compile.json \
  --target my-project.mart.valid_orders
```

dbt では、`--framework dbt` とし、`--compiled <初回作成の target>`、`--compiled-incremental <増分更新の target>`、`--compiled-full-refresh <全件更新の target>` を
`read` と同じように渡す。`--target` は必須で、`データベース.スキーマ.テーブル名` の完全な名前である。

そのほかのオプション: `--format json`（既定）または `--format lean`（モデルを Lean のモジュールのソースとして出す。ファイル名は `Translated.lean`）。
`--out <dir>` は、答えを標準出力の代わりに、そのディレクトリの 1 つのファイルに書く（既存のファイルは `--overwrite yes` のときだけ置き換える。
プロジェクトのディレクトリそのものと、実行が読む場所には書けない）。`--time-limit <秒>`（既定 3,600）、`--memory-limit <MB>`（既定 8,192。
メモリの上限が課されるのは Windows と Linux だけで、起動したプログラムのメモリを数ミリ秒ごとに測って上限で止める。それ以外の OS（macOS を含む）では、
メモリの上限は課されない。`flowtract` 自身のプロセスのメモリは抑えられない）。

答え（JSON。形式名 `flowtract-translate-output/1`）の主な項目:

| 項目 | 内容 |
|---|---|
| `message` | 「TRANSLATION SUCCEEDED; NO VERIFICATION WAS PERFORMED OR ESTABLISHED」で始まる文 |
| `verification` | 常に `"none"` |
| `order` | 対象の依存閉包のノードを、依存の順に |
| `nodes` | ノードごとに、形式モデルのクエリ（`query`: 読むテーブル、選択リスト、フィルタ。列は位置で指す）、導出した出力の列（`columns`: 名前と型）、読むテーブル（`reads`） |
| `sources` | 外部入力テーブルごとに、宣言された列（`columns`）、値のモデルに残した列とその位置（`model`）、**値のモデルから落とした列と理由**（`dropped`） |
| `outsidePremises` | 外部で確認する前提。`kind: "statement"` は文（成果物が公式の CLI の出力そのままであること、依存閉包の外からの干渉が無いこと、ほか）。`kind: "inputSchema"` は、**実環境で確認すべき具体的なスキーマ**（どのテーブルのどの列が何であることを期待しているか） |
| `trustBoundary` | この変換が依っていて、確立していないこと（7 つの文） |
| `identity` | 解析器のモジュールと記述子の SHA-256、モジュールの同一性の文、ランタイムと上限、設定、宣言されたスキーマの SHA-256、成果物と解析器とのやり取りの SHA-256 |
| `warnings`、`notAnalysed` | 読み取り（`read`）の警告と、依存閉包の外にあって解析していないノード |

**落とした列（`dropped`）について。** 値を扱えない型の列（TIMESTAMP など）は、SQL が読まず、出力もしなければ、対象を断る理由にならない。
その列は値のモデルから除かれ、ここに理由つきで挙がる。除いた列の中身が結果を変えないことは、形式仕様の一般定理であり、列ごとの前提を書く必要は無い。
`query` の中の列の位置は、値のモデル（`model`）での位置で、宣言での位置（`declaredPosition`）とは違うことがある。

**確認すべきスキーマ（`inputSchema`）について。** 実環境は読んでいない。挙がっているのは、宣言から来た「期待」であり、実際のテーブルと一致していることの
表示ではない。一致の確認は、Flowtract の外で行う。

## 5. 対応している範囲と、断られるもの

対応している（いま）:

- テーブルとビュー（増分更新でないもの）だけからなる依存閉包。
- 1 つのテーブルを読む `SELECT`（列と式の選択リスト、任意の `WHERE`）。
- BOOL と INT64 の値。`+`、`=`、`<`、`IS NULL`、`NOT`、2 項の `AND`・`OR`、`ABS`、`SAFE.` の形（定義のあるもの）。INT64・BOOL のリテラルと `NULL`。

断られるもの（理由が、メッセージと機械可読な項目に出る。近似はしない）:

- 依存閉包に増分更新のテーブルがある対象。
- JOIN、`GROUP BY` と集約、`DISTINCT`、`ORDER BY`、`LIMIT`、サブクエリ、集合演算、ウィンドウ関数。
- BOOL と INT64 以外の型の値を、式が読む文、または出力する文（そのような列を持つテーブルへの `SELECT *` を含む）。
- 3 項以上の `AND`・`OR`（`a AND b AND c`）、`-`、`>`、解析器の答えに残るキャスト、型を明示したリテラル、登録の無い関数（UDF を含む）。判定されるのは解析器が答える木で、SQL の文面の語ではない
  （解析器が取り除く、同じ型へのキャストは断られない。`SELECT * REPLACE` は、展開した形が上の範囲に入れば受け付けられ、値の意味論の無い列が出力に残れば断られる）。
- 名前の無い出力の列、大文字・小文字だけが違う出力の列の名前。
- 解析器が知らない型の列や、照合順序つきの列を持つテーブルを読む文（その列を使わなくても断る）。

**解析器が SQL を受け付けることは、Flowtract が検証できることを意味しない**（上の多くは、解析器は受け付け、変換が断る）。また、BigQuery で有効であることも意味しない。

## 6. 終了コード

| コード | 意味 | 例 |
|---|---|---|
| 0 | 変換の結果を出した。**検証の結果ではない** | |
| 2 | 使い方の誤り | 必須のオプションが無い。Dataform に `--compiled-full-refresh` |
| 3 | 入力が使えない | `read` が 3 とするもの。外部入力テーブルの宣言が無い・形が悪い。`flowtract.toml` に `schemas` が無い。SQL が読むテーブルが、宣言された依存に無い（大文字・小文字の違いを含む）。宣言された依存を SQL が読まない。書けない場所への `--out`。1,024 MB より小さい `--memory-limit` |
| 4 | 対応範囲外 | `read` が 4 とするもの。増分更新のテーブルを含む対象。5 章の断られるもの。**解析器が文を拒否した場合**（不正な SQL と、この解析器のビルドや宣言されたスキーマが受け付けない SQL を、見分けられないため、3 ではなく 4。メッセージに解析器の文が出る） |
| 5 | ツールの失敗 | このビルドに解析器が入っていない。解析器のモジュールが固定したものでない。解析器の答えを読めない。上限（時間、メモリ、解析器の固定の上限）で止まった。**SQL についての判定ではない** |

どの場合をどの区分にするかは、`read` から引き継ぐものを除き、実装者の判断で、オーナーの決定ではない。0 以外で終わった実行は、変換を出力せず、ファイルも書かない。

## 7. この結果が意味しないこと

- 検証が成立したこと、要件が満たされたこと、SQL が正しいこと。
- SQL が BigQuery で有効であること、BigQuery が同じ結果を返すこと。解析器は、GoogleSQL の公式ソースを Flowtract が自前で WebAssembly にビルドしたもので、
  Google が提供するものでも、動作や正しさを保証するものでもない。実際の BigQuery との照合は有限回で、証明ではない。
- 実環境のテーブルが、宣言したスキーマを持つこと。作られるテーブルが、導出した列を持つこと。
- フレームワークが、想定した文でテーブルを作ること（ビューは、ノードを実行したときに置き換えられるテーブルとして扱っている）。
- 与えた成果物のほかの条件（別の日時、環境変数、コンパイル変数）で生成される SQL についての何か。

形式仕様の中で証明してあること（1 つの文の変換が意味を変えないこと、落とした列が結果に影響しないこと、前提のもとでの閉包の全体の健全性）と、
証明の及ばないこと（解析器の答えの読み取り、`translate` の答えが閉包の定理の前提を満たすこと、ほか）は、`docs/completion-plan.md` 3.6 節と
`docs/formal-review.md` 3 章にある。
