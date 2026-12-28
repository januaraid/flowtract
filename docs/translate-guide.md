# `flowtract translate` の使い方

コンパイル済みの SQL を、形式検証に使う Lean の形式モデルに変換するコマンドの、実用上の手引きである。
この文書は、実装者（AI）が書いたもので、オーナーの承認を受けていない。何が承認されているかは `docs/approvals.md` にある。
形式仕様（`formal/Flowtract/Translate.lean`）と食い違う場合は、形式仕様が正しい。

**最初に知っておくこと。**

- **変換は検証ではない。** `translate` は、証明目標を作らず、証明を検査せず、何も検証しない。終了コード 0 は「変換の結果を出した」ことだけを表す。
  検証（証明目標の生成と証明の検査）は、別のコマンド `flowtract instruct`・`check`・`verify` が行う（`docs/verify-guide.md`）。それらは、実行のたびに、同じ変換を自分で行う。`translate` の出力を入力にはしない。
- 対応している SQL の範囲は 5 章。範囲の外のものは、理由つきで断られる。厳密な意味論の無い外部の関数やモデルは、契約を宣言すれば変換できる（2 章）。
- Flowtract は、BigQuery に接続せず、SQL を実行せず、Dataform も dbt も実行しない。コンパイルと、スキーマの情報の取得は、利用者（または外部の AI）が行う。
- 配布物は、開発版（プレリリース）の圧縮ファイルである（GitHub Releases。入手と最初の実行の手順は、`README.md` の「Installation and a first run」。英語）。安定版ではない。配布物では、実行ファイルが、1 章の 3 の「製品の形」に置いてある。ソースからビルドして使うこともできる（`README.md`）。

## 1. 用意するもの

1. **コンパイル成果物。** `flowtract read` と同じものである。Dataform は `dataform compile --json` の出力そのまま。dbt は `dbt compile` の `target`
   ディレクトリで、増分更新のモデルがあれば 3 つ（初回作成、増分更新、`--full-refresh`）。先に `flowtract read` で読めることを確かめるとよい。
   テーブルが既にある環境で 3 つを作る方法は、`docs/assess-guide.md` 1 章の「dbt の 3 つの結果」。写しに足すマクロが dbt の組み込みのものと同じ答えをすることは、利用者が確かめる前提になる
   （警告 `macro_may_replace_builtin`）。検証に使うときは、元のプロジェクトをテーブルのある状態でふつうにコンパイルし、その `target/compiled` が、増分更新の結果の `compiled` と同じことを比べておくとよい。
2. **Lean のプロジェクト。** 外部入力テーブルのスキーマを宣言する（2 章）。**`translate` は、宣言のモジュールを、実行のたびに自分でビルドする**
   （先に `lake build` しておく必要は無い。そのビルドの時間は、実行のたびに掛かる）。ビルドするのは、`flowtract.toml` に `[verify]` の表が在れば `[verify] specification` のモジュール、
   無ければ `[catalog] roots` のモジュールである（`[catalog] lib` は使わない）。
   ビルドのしかたは `verify`・`check`・`instruct` と同じで、`docs/verify-guide.md` 7 章にある。要点は次のとおり。
   - 実行の初めに、ソースの写しを、プロジェクトの中の `.flowtract` に取り、その写しをビルドする。利用者のビルドの出力（`.lake/build`）は、読まず、書かず、消さない。`.flowtract` は、Git の管理から外す。
   - スキーマの宣言とコンパイル済みの成果物は、同じ一時点のものを読む。その間に変わり続けるファイルが在れば、3（`sourcesChanging`）で終わる。
   - 同じプロジェクトへの実行は、`verify`・`check`・`instruct`・`translate` のどれも、1 つずつになる（2 つめは待つ）。
   - 要るもの: `lakefile.toml`（`lakefile.lean` は、ローカルのパスで要求したパッケージのものも 4）、`lake-manifest.json`（無ければ 3。`lake update` を 1 回実行して作る）、
     リビジョンを固定して要求したパッケージ（Mathlib など）が取得済みであること（違えば、取得せずに 3、`packageNotAsPinned`）、Lean のツールチェーン（場所は `flowtract` が見つける。`docs/verify-guide.md` 2 章）。
   - ビルドは、プロジェクトの Lean のコードを、呼び出した人の権限で実行しうる。隔離はしない。
   - 断る理由は、メッセージの先頭に「語: 」の形で書き、どのパスが、なぜ断られ、どうすればよいかを続ける。3 で終わるとき、標準エラーに出る 1 行の JSON は、語を `cause`、パスを `path` に持つ
     （4 と、モデル生成器が断った `formalPackageNotOfThisTool` などは、メッセージの中だけ）。
3. **解析器を組み込んだ `flowtract`** と、その隣の `flowtract-translate`・`flowtract-model`。Lean のツールチェーンの共有ライブラリは、
   `flowtract` が自分で見つける（設定は要らない。`docs/verify-guide.md` 2 章）。
   配布物をインストールしたときは、何もしなくてよい。このリポジトリをビルドして使うときの置き方は、次のどちらかである。
   - 開発用の形。`flowtract-dev` を使い、操作の名前のすぐ後ろに、Lean の実行ファイルと解析器の場所を書く（ほかのオプションは同じ）:

     ```
     flowtract-dev translate \
       --translator <formal/.lake/build/bin/flowtract-translate> --generator <formal/.lake/build/bin/flowtract-model> \
       --analyzer-bundle <analyzer/out のディレクトリ> \
       --framework dataform --dialect googlesql --engine bigquery --project flowtract --compiled compiled.json --target <対象>
     ```

     使われるのは、どちらの場合も、ビルドのときに組み込んだ解析器（環境変数 `FLOWTRACT_ANALYZER_BUNDLE`）である。`--analyzer-bundle` を書くと、そのディレクトリの 2 つのファイルが、
     実行ファイルをビルドしたときのものと同じかを SHA-256 で比べ、違えば終了コード 5 で終わる（そのファイルを実行することは無い）。
   - 製品の形。5 つの実行ファイル（`flowtract`、`flowtract-model`、`flowtract-read`、`flowtract-translate`、`flowtract-verify`）を 1 つのディレクトリに置く（`translate` が起動するのは、`flowtract-translate` と `flowtract-model` である）。
     ほかに置くものは無い。コンパイル済みの Flowtract の形式パッケージは、プロジェクトが要求するもの（`lake` が知っている場所のもの）を読み、このツールがビルドされたときのものと同じかを比べる（`verify-guide.md` の 7 章）。

## 2. 外部入力テーブルのスキーマを Lean で宣言する

パイプラインが読むが作らないテーブル（Dataform の declaration と、`disabled: true` のテーブル、dbt の source と seed）のスキーマは、Lean で宣言する。Lean が正本であり、JSON などの別の管理の
仕組みは無い。プロジェクトに、`List Flowtract.Schema.Table` 型の定数を 1 つ書く。`testdata/shop/dataform/flowtract/Shop/Inputs.lean`（配布物では `examples/shop/dataform/flowtract/Shop/Inputs.lean`）の例（抜粋）:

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
- 列は、実際のテーブルの順に、**すべて**書く。使わない列も、Flowtract が値を扱えない型の列も書く。宣言は実際の形を述べるもので、
  使わない列を省くためのものではない。
- 列ごとに、名前、型、必要ならモード（NULLABLE・REQUIRED・REPEATED。省けば NULLABLE。**REQUIRED と書いた、値を扱える型の列は、検証の証明目標で「NULL でない」という前提になる**ので、
  実際のテーブルのモードのとおりに書く。実際のテーブルがそのとおりであることは、外部で確かめる前提として報告される）、型の引数、STRUCT のフィールドなどを書ける
  （`formal/Flowtract/Schema.lean`）。
- 宣言は、列の形だけを述べる。値についてのほかの前提（一意である、NULLABLE の列に今は NULL が無い、など）は、ここには書かない（別の役割で、要件の前提として書く）。
- 定数は**リテラル**として書く。計算で作った値（関数の呼び出しなど）は「リテラルでない」として断られる。Flowtract は、この定数を、ビルド済みの
  プロジェクトから値として読むだけで、プロジェクトのコードを評価しない。
- 照合順序（collation）は列にだけ書ける。**STRUCT の中の項目には書く場所が無く、どの項目も照合順序を持たないことが、外部で確かめる前提になる。**
  照合順序つきの項目を持つテーブルは、メタデータからの変換が断る。手で書くときに、照合順序を落として STRING とだけ書いてはならない（検証の結果が、そのテーブルに当てはまらない）。
- 1 つの宣言を、複数の要件体系から共有できる。
- **dbt のシード**も、読むなら宣言する。どの列も REQUIRED と書かない（dbt は、どの列も NULL を許すテーブルに読み込む）。`column_types` に書いた型と違う宣言は
  断られる（3）。シードの行を作る処理（ファイルの内容と読み込み）は、検証の対象に含まれない。Flowtract は CSV のファイルを読まないので、キーの一意性や NULL が無いことなど、行について頼ることは、要件の前提として書く。テーブルの行が
  ファイルから読み込まれたものであること、dbt が推測した型などは、警告 `seed_load` が確認を求める。名前がワイルドカードテーブルに合うだけのシードは、警告 `wildcard_covers_input` が挙げる。シードそのものを `--target` に指定することはできない（3）。

`flowtract.toml` の `[catalog]` に、定数の名前を書く:

```toml
[catalog]
# ...
schemas = "Shop.inputs"
```

**外部の関数とモデルの契約。** `ML.PREDICT`、`SEARCH`、リモート関数、ユーザー定義関数など、Flowtract が厳密な意味論を持たない処理を SQL が呼ぶときは、
その処理について分かっていることを `Contract` として宣言し、`List Flowtract.GoogleSql.Core.Contract` 型の定数にまとめて、`[catalog]` に `contracts` として書く。
呼ばないプロジェクトには要らない。関数、モデル、手続きの名前は、`project.dataset.name` と書くのがよい。プロジェクトを省いた名前は、文を実行するプロジェクトのものを指すが、
それは成果物から分からないので、`mart.f` と `my-project.mart.f` は同じものでありうるとして扱う。両方の名前の契約があれば断る（3）。依存閉包の文が定義する、本体を読める関数や
手続きと同じでありうる名前の契約を使う呼び出しも断る（4）。定義のある関数は、定義に書いたとおりの名前で呼ぶ。**書かなかったことは、何も約束しない。** 書き方と、写して使える例は `docs/verify-guide.md` 3.1 節、条項の一覧は `docs/external-contracts.md` 2 章にある。

```lean
import Flowtract.GoogleSql.Core.Contract
open Flowtract.GoogleSql.Core

def churn : Contract :=
  { callee := { fn := "ML.PREDICT", model := some "my-project.ml.churn" }
    form := .rowwise [.int64, .int64] [("predicted_churn", .float64)]
    inputs := ["customer_id", "amount_cents"]     -- モデルが結果を決めるのに使う列を、すべて挙げる
    rows := { min := 1, max := some 1 } }

def score : Contract :=
  { callee := { fn := "my-project.fn.score" }, form := .scalar [.int64] .int64 }

def contracts : List Contract := [churn, score]
```

**SQL の無いテーブル。** dbt の Python のモデル（`materialized` が `table`）、プロジェクトのマクロが定めた `materialized` を持つ dbt のモデル、
Dataform の実行時にコンパイルされる通常のテーブルの行は、成果物の SQL からは決まらない。相手を `node:<テーブル>` とする、形 `table` の契約を書く。入力は、宣言された依存先のすべての行を 1 つに合わせた表である。

- 最初の列は `source`（STRING）。その行がどのテーブルのものかを、完全な名前で示す。
- ほかの列は `<テーブル>__<列>`。同じ名前のテーブルが 2 つあるなら `<データセット>__<テーブル>__<列>`。`INFORMATION_SCHEMA` のビューでは、テーブルの所にビューの名前を書く（`TABLES__table_name`）。同じ名前のテーブルやビューがほかにもあるなら、`<データセット>__INFORMATION_SCHEMA__<ビュー>__<列>`。ほかの依存先の行では NULL になる。
- 出力の列は、プログラムが作るテーブルの列と、名前も順も型も同じにする。

```lean
def pyOrderCounts : Contract :=
  { callee := { fn := "node:my-project.mart.py_order_counts" }
    form := .table [.string, .int64] [("customer_id", .int64), ("order_count", .int64)]
    inputs := ["source", "stg_orders__customer_id"] }
```

契約が無ければ 4、列や形が合わなければ 3。プログラムは読まないので、契約に書いたことがすべてである。`allows` を書かなければ、型の合うどの行も
ありうるとして扱う。`fails` を書かなければ、失敗しうるとして扱うので、正常実行は証明できない。契約に挙げない列や、宣言されていないものを読むプログラムでは、
`same` を書かない。フック、`sql_header`、強制される契約、プロジェクトが作った設定を持つ、そのようなモデルは断る（4）。Python の増分更新のモデル、
JiT のビューと増分テーブル、ノートブック、出力を宣言しない操作も断る（4）。

```toml
[catalog]
schemas = "Shop.inputs"
contracts = "Shop.contracts"
```

- 契約とスキーマのモジュールは、`[verify]` の `specification` に挙げたモジュールから `import` する（`[verify]` が無ければ、`roots` のモジュールから）。`import` していなければ、定数が無いとして断る（3）。
- 契約は 1 つずつ、名前の付いた定数にする。名前、型、行数などの、解析に使う部分は**リテラル**で書く。`allows` と `fails` は Lean の命題で、自由に書ける。
- 相手は、関数の名前（`SEARCH`、`ML.PREDICT`、`dataset.f`、`project.dataset.f`）と、モデルを取る関数ではモデルの名前で決まる。BigQuery の関数の名前は、契約では大文字で書く
  （SQL の側は、小文字でもよい）。それ以外の名前は、SQL の書き方と文字まで同じでなければ、契約があるとはみなさない。Flowtract が意味を与えている関数（`flowtract describe` の `functions`）の契約は、断る。
- 引数の型と名前は、呼び出しと一致しなければならない。名前は、表関数に渡す表の列と、式の中の関数の名前付きの引数なら `inputs` に、表関数の定数の引数なら `options` に書く。
  書いた引数を省いた呼び出しや、書いていない引数を渡す呼び出しには使えない。呼び方ごとに契約を書き、`callee` の `variant` に別々の短い語を付けて見分ける。
  表関数では、渡す列の名前と型、定数の引数の型（`STRUCT` の項目の名前、型、順序を含む）、`fixed` に書いた値が合う契約が、ちょうど 1 つあれば使う。合う契約が無ければ違いを述べて断り、2 つ以上あれば、どれとも決めずに断る（4）。
- 行ごとの関数（`.rowwise`）の `inputs` に無い列も渡してよく、値を変えずに出力される。ただし、関数が足す列と同じ名前（大文字と小文字を区別しない）の列は渡せず、断る（4）。副問い合わせで別の名前を付ける。契約が `same`（同じ引数には同じ結果）も書いていると、結果がその列に依らないことまで約束したことになる。
  Flowtract は、その列の名前を挙げて、外部で確認する前提にする。新しい列が入力の列の前に来るか後に来るかを、`placement`（`.before` か `.after`）で書ける。
  書かなければ、結果の列を名前で読む文だけを変換し、`SELECT *` や集合演算のように順序に左右されうる文と、結果の列を 2 つ以上並べた `STRUCT` を作る文は断る（4）。順序は参照文書に無いので、書かずに、列を名前で読むのがよい。行ごとの表関数でない契約に `placement` を書くと、使えない宣言として断る（3）。1 つの関数の契約どうしで置き場所が違えば、それも断る。書いた順序、入力の列がそのまま写ること、結果に、入力の列と契約の新しい列のほかの列が無いこと、
  入力の 1 行に対する結果の行数は、外部で確認する前提になる。
- 1 つの関数やモデルに、出力の違う契約をいくつ宣言してもよく、1 つの文がそれらを並べて呼んでもよい。契約を加えても、その契約に合わない呼び出しの扱いは変わらない（下の `VECTOR_SEARCH` を除く）。
  列の名前が同じで型だけが違う入力に対する契約は、結果の列も同じなら並べて宣言できる。結果の列が違うと、見分けられない宣言として断る（3）。SQL で、入力の列に違う名前を付ける。
- `VECTOR_SEARCH` は、契約が無くても変換できる。BigQuery の文書（検索関数のページの VECTOR_SEARCH）から取った 2 つの性質だけを仮定し、前提の一覧で、プロジェクトの契約と区別して示す。
  1 つは、結果のどの行も、検索の表の 1 行と探される表の 1 行の組であること、もう 1 つは、検索の 1 行に対する行が、多くても `top_k` 行（書かなければ 10 行。値が 1 以上の定数でなければ、上限なし）であることである。
  使う上限は、変換が呼び出しから読み取った `top_k` の値である。このことを、SQL の文から結果まで通して述べた定理は無い。
  **最も近い行であることは仮定しない**（ベクトル索引を使う検索は近似で、正確なのは総当たりだけである）。**呼び出しが失敗しないことも仮定しないので、正常実行は証明できず、検証を成立させるには契約を書く。**
  契約を 1 つでも書けば、この扱いはプロジェクト全体で止まり、どの形の呼び出しにも契約が要る。検索の行を 1 つの値で渡す書き方（`query_value =>`）は、契約の有無によらず断る（4）。
- 表関数の定数の引数に、変数や計算する式を渡す呼び出しは、契約の有無によらず断る（4）。`VECTOR_SEARCH` の `top_k` については、BigQuery も、リテラルかクエリパラメータのほかは断る。
  `ML.GENERATE_TEXT` や `ML.PREDICT` などの設定（`STRUCT` の項目）に変数を書けるかどうかは、BigQuery の文書に書かれていないので、受け付けない。避けるには、値をそのまま SQL に書くか、コンパイルのときに埋め込む。
- 契約の無いほかの外部の呼び出しは、名前を挙げて断る（4）。使えない宣言（名前と型の数が合わない、相手が重なるなど）は 3 で断る。
- **契約が実際の処理に当てはまることは、Flowtract は確かめない。** 外部で確認する前提として、答えに挙がる。

プロジェクトは、Flowtract の形式仕様の Lean パッケージに依存する必要がある（`import Flowtract.Schema` のため）。試験用のプロジェクトは、このリポジトリの
`formal/` へのパスで依存している（`lakefile.toml` の `[[require]]`）。リポジトリの外のプロジェクトは、Git で依存する: `lakefile.toml` の `[[require]]` に `name = "flowtract-formal"`、`git = "https://github.com/januaraid/flowtract"`、`rev = "lean-v<版>"`（形式パッケージだけを持つタグ）と書く（`flowtract --version` が表示し、`flowtract init` が書き、`flowtract upgrade --apply yes` が書き換える）。

**実環境のテーブルが宣言のとおりであることは、Flowtract は確かめない。** 外部で確認する前提であり、`translate` の答えが、確認すべき具体的なスキーマを挙げる（4 章）。

## 3. BigQuery のメタデータから宣言を作る

手で書き写す代わりに、テーブルのメタデータから、宣言の Lean のソースを決定的に作れる。**Flowtract は接続しない。** `bq` を実行するのは、利用者か外部の AI である。

```sh
# 利用者が、自分の環境で実行する（Flowtract の外）
bq show --format=json my-project:raw.orders > orders.json

# 決定的な変換。標準入力のメタデータを読み、Lean のソースを標準出力に書く。どこにも接続しない
flowtract import-bq-schema Shop.inputs < orders.json > Shop/Inputs.lean
```

- PowerShell では、`cmd` を通す: `cmd /c "bq show --format=json my-project:raw.orders > orders.json"`、`cmd /c "flowtract import-bq-schema Shop.inputs < orders.json > Shop/Inputs.lean"`。
  PowerShell には `<` が無く、Windows PowerShell 5.1 の `>` は UTF-16 で書き、パイプは ASCII の外の文字を別の文字に変える（列名が `????` になっても、エラーにならない）。`dataform compile --json` の出力を保存するときも同じである（UTF-16 の成果物は、理由とともに断る〔3〕）。
- 入力は、1 つのテーブルの JSON（`bq show --format=json` の出力の全体。`tableReference`・`schema`・`type` を持つ）、または、そのようなテーブルの JSON の配列である（複数のテーブルを 1 つの定数にするときは、配列にまとめる）。
- `INFORMATION_SCHEMA.COLUMNS` の行の JSON の配列も受け付ける。**診断（`flowtract assess --metadata`）のために用意したファイルを、そのまま渡せる**（`docs/assess-guide.md`。読み方は同じ定義である）。2 つの形を 1 つの配列に混ぜてもよいが、同じテーブルを 2 度入れると断る。
  診断と違い、読めない項目が 1 つでもあれば全体を断る。STRING の照合順序が分からないテーブル（`collation_name` の項目が無いか、STRUCT の中に STRING がある）も、名前を挙げて断る。そのテーブルだけ、行を除いて、`bq show` の形で渡す。`bq show` の形でも断られるもの（ビュー、STRUCT の中に型の引数がある列）は、照合順序の無いことを確かめたうえで、2 章のとおりに手で宣言を書く。
  行には、テーブルかビューかなどの種別が書かれていない。宣言するのがテーブルであることは、利用者が確かめる。
- 出力は、`import Flowtract.Schema` で始まり、`def Shop.inputs : List Flowtract.Schema.Table := [...]` を定義するソースである。同じ入力からは、常に同じ文字になる。
  名前空間の中に置くなどの整形は、利用者が行ってよい（値を変えないこと）。
- 列の一覧だけ（`bq show --schema` の出力）は断る。どのテーブルか、どの種別かが書かれていないためである。列の `description` は宣言に写さない。
- 定数の名前を `<モジュール>.inputs` にすれば、出力をそのまま、`flowtract init` が書いた `Inputs.lean` と置き換えられる。
- `bq show` の形で受け付けるのは、種別が TABLE のものだけである。ビュー、マテリアライズドビュー、外部テーブル、スナップショット、種別の無いものは断る。
- 取り込み時刻で分割したテーブルには、疑似列 `_PARTITIONTIME`（日ごとの分割なら `_PARTITIONDATE` も）を宣言に加える。疑似列には `pseudo := true` が付き、`SELECT *` には現れない。
  値は NULL もあり得るとする（ストリーミングバッファにある行）。2 つの疑似列の値の関係など、要件の証明に要ることは、前提として書く。
- 古い分割の行が期限で消えるテーブル（メタデータの `timePartitioning.expirationMs`）は、`columns` の後に、分割の列、単位、期限のミリ秒を持つ宣言になる。30 日なら `expires := .partitions "day" .day 2592000000`。
  取り込み時刻で分割されたテーブルの列は、疑似列 `_PARTITIONTIME`。分割か期限が分からないとき、また、ワイルドカードテーブルで `expirationMs` か `expirationTime` があるときは、`expires := .anyRow`（どの行も消えうる）になる。
  消えうる行が欠けていても要件が成り立つことを証明する（docs/settings.md の「期限」）。手で宣言を書くときも、期限があるなら同じように書く。
- 宣言を手で書くときは、テーブルを、項目の名前を付けて `{ table := …, columns := … }` と書く。短い形 `⟨名前, 列⟩` は、`expires` が加わったので、3 つ目が要る。
- **ワイルドカードテーブル**（``FROM `my-project.raw.events_*` ``）は、1 つのテーブルとして宣言する。最も新しいテーブルのメタデータの `tableId` を `events_*` に書き換えて渡すと、
  疑似列 `_TABLE_SUFFIX` を加え、REQUIRED の列を NULLABLE にした宣言になる（古いテーブルに無い列は、その行では NULL になる）。REPEATED の列がどのテーブルにも有ること、同じ名前の列の型がどのテーブルでも同じことなどは、外部で確認する前提になる。依存閉包のノードが書くテーブルの名前がワイルドカードに合うときは、
  実行の途中で行が変わるので断る（4）。
- **テーブルやジョブについての情報**（`my-project.raw.INFORMATION_SCHEMA.TABLES`、`my-project.raw.__TABLES__` など）は、パイプラインがテーブルを書くと行が変わるので、
  読む文ごとに、違う行でありうるものとして扱う。2 つ以上の文が読むと、ほかの入力と同じく、読み取りごとに別の名前になる。前提は、その名前で書く。契約だけで知られる処理（SQL の無いプログラムと、スクリプトから呼ぶ外の処理）も読める。その間のどれか 1 つの時点に、読むものがすべてそろって持っていた内容について契約が成り立つことを、外部で確認する（ふつうのテーブルを読むときも同じ）。
  中身については何も仮定しない。いま作ったテーブルが一覧にあることなども、仮定しない。
  成果物のソースとしても宣言し（dbt では `schema: raw.INFORMATION_SCHEMA`、`identifier: TABLES`。Dataform の宣言も、名前をつないだ形が同じなら読む）、列は、BigQuery の文書を見て Lean に書く（`import-bq-schema` と、`assess` が示す問い合わせは使えない）。
  プロジェクトを省いた `INFORMATION_SCHEMA.TABLES` は断る。
- **過去の時点の内容**（`FROM t FOR SYSTEM_TIME AS OF …`）は、`t` とは別の入力テーブルとして、`t` と同じ列を、同じ順序で宣言する。名前は次のとおり。宣言が無ければ、足す名前を示して断る（4）。
  - 時点が `TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 1 DAY)` のような式のとき: `t@past`。例: `"my-project.raw.orders@past"`
  - 時点が `TIMESTAMP '2024-01-01 00:00:00+00'` か `'2024-01-01 00:00:00+00'` のような定数のとき: `t@past:` の後に、1970-01-01 00:00:00 UTC からのマイクロ秒。例: `"my-project.raw.orders@past:1704067200000000"`。
    時間帯を書いていない定数は、この句では、UTC ではなく America/Los_Angeles の時刻である（公式文書）。スクリプトの前の方に `SET @@time_zone` があれば、その時間帯の時刻である。プロジェクトか組織の既定の設定がこの句にも及ぶかどうかは、公式文書が述べていないので、外部で確認する前提に含める。
    その時刻の規則が決まっていない時間帯（下の「時間帯について」）では、名前は `t@past` になる。

  版の行について、`t` の行との関係は何も仮定しない。ノードや操作が自分で書くテーブルの過去の版を読むときも同じで、書く前や書いた後の行とは関係づけない。証明に要ること（キーが重複しないことなど）は、版の名前についての前提として書く。`t` についての前提は、版には及ばない。列は、その時点に確かに NULL が無かったと
  言えるのでなければ、NULLABLE と宣言する。`t@past` を読む文は、1 回の実行に 1 つだけとする。文ごとに時点が違うからである。2 つ以上の文で要るときは、1 つのテーブルに保存して、それを読む。
  時点の式に、スクリプトの変数は使えない（4）。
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
`--out <dir>` は、答えを標準出力の代わりに、そのディレクトリの 1 つのファイルに書く（1 行目は、Flowtract が生成した印と、残りの内容の SHA-256 である。誰も変更していなければ次の実行が書き直し、変更されていれば `--overwrite yes` のときだけ置き換える。
プロジェクトのソースは、生成したまま変更されていないものを除き、`--overwrite yes` があっても置き換えない。プロジェクトのディレクトリそのものと、実行が読む場所には書けない。プロジェクトの中のほかのディレクトリには書ける。利用者が書いた形式仕様や証明を、意図せず上書きしないための規則である）。

**資源の上限。** `--time-limit <秒>`（既定 3,600。実行の全体の期限）と `--memory-limit <MB>`（既定 8,192。起動したプログラムごと）。`read` と `docs` も、同じオプションを同じ仕組みで受け付ける。

| | Windows | Linux | macOS |
|---|---|---|---|
| 時間の上限 | 課される | 課される | 課される |
| メモリの上限 | 課される（起動したプログラムのメモリを数ミリ秒ごとに測り、上限で止める。加えて、上限に 8 分の 1 を足した量を超える確保を OS が断る） | 課される（同じく測って止める。2 回の測定のあいだに確保されるメモリは防げない。`lake` が起動するコンパイラも 1 つずつ測る） | **課されない** |

- 上限で止まった実行は、終了コード 5 で終わり、答えを出さず、ファイルを書かない（期限のときに書き始めていたファイルは書き終える。ファイルは、全部書かれるか、まったく書かれないかである）。
  上限で止まったことは、SQL についての判定ではない。
- 時間の上限が及ばないもの: 終わりの出力そのものと、最初のコマンド行の判定。
- `flowtract` 自身のプロセスのメモリは抑えられない。解析器のモジュールは固定の上限（メモリ 1 GiB など）で動き、オプションでは変わらない。
  解析器は、機械語にして実行ファイルに埋め込んである。キャッシュは作らない。作り方と確かめ方は `analyzer/README.md`（英語）にある。機械語の SHA-256 は、`flowtract build-record` が出力する。
- `flowtract` 自身が強制終了されたとき、起動したプログラムは、Windows ではともに終わり、Linux と macOS では残ることがある。
- メモリの上限は、macOS では課されない。ほかの OS で実際に止まることは、Rust のコードと OS によるもので、証明していない。
  公式にサポートする OS は、Windows x86_64、Linux x86_64、macOS arm64 の 3 つである。

答え（JSON。形式名 `flowtract-translate-output/3`）の主な項目:

| 項目 | 内容 |
|---|---|
| `message` | 「TRANSLATION SUCCEEDED; NO VERIFICATION WAS PERFORMED OR ESTABLISHED」で始まる文 |
| `verification` | 常に `"none"` |
| `order` | 対象の依存閉包のノードを、依存の順に |
| `nodes` | ノードごとに、`read` が決めた種別（`kind`: `table`・`view`・`materialized view`・`incremental`・`operation`。dbt の `full_refresh: true` の増分更新のモデルは `table`）、形式モデルの処理、出力の列（`columns`: 名前と型）、読むテーブル（`reads`）、契約のある外部の呼び出し（`calls`）。処理は、次のどれか 1 つ。`query`: 1 つの問い合わせ。`statements`: 順に実行する文の並び。`cases`: テーブルが無いとき（`create`）、在るとき（`update`）、全件更新のとき（`refresh`。許されていなければ `null`）の、文の並び。問い合わせは実行計画の木で、節の `kind` が種類を表し、列は 0 から数えた位置で指す。INT64 の定数は、桁を失わないように 10 進の数字の文字列で書く |
| `sources` | 外部入力テーブルごとに、宣言された列（`columns`）、値のモデルに残した列とその位置（`model`）、**値のモデルから落とした列と理由**（`dropped`） |
| `states` | 増分更新のテーブルと、前の内容を持ち越す操作のテーブルごとに、実行の前に在る場合に期待する列。SQL から導いたもので、宣言は要らない |
| `readings` | 複数の文が読む入力テーブルごとに、読み取りの名前（`raw.orders@mart.sales`）と、それが指す文の位置と最初の行。読む文が 1 つなら載らない（docs/verify-guide.md 3.5 節） |
| `contracts`、`unusedContracts` | 呼び出しに使った契約と、使わなかった契約 |
| `generatedPremises` | Flowtract が加えた、実行環境についての前提。大きさについてのもの（行数、行の番号、文字列や配列の長さが INT64 に収まること）と、現在の日付や時刻を使う文があるときの、実行の時点についてのもの（`kind` は `currentTime`） |
| `outsidePremises` | 外部で確認する前提。`kind` の値は次のとおり。`statement`: 文（成果物が公式の CLI の出力そのままであること、依存閉包の外からの干渉が無いこと、ほか。閉包の何にも当たらない前提は挙げない。`read` は、入力テーブルの宣言を読まないので、期限についての前提を、いつも、宣言した分割の期限に頼る事項を含めて挙げ、対象を指定しなければ、どのテーブルにも当たりうる前提をすべて挙げる）。`statementSuccess`: ノードの文について確認すること（前後の文が書くテーブルが、宣言の列で前から在ること、読み飛ばした `GRANT` などが成功すること、期限の付いた途中のテーブルを期限の前に使い終えること、前からあるテーブルに作成の文より厳しい制限が無いことなど）。`sqlValidity`: SQL が BigQuery で有効であること。`inputSchema`: **実環境で確認すべき具体的なスキーマ**（どのテーブルのどの列が何であることを期待しているか）。`stateSchema`: 増分更新のテーブルが、実行の前に在るなら持つはずの列。`contract`: 外部の処理が契約のとおりであること |
| `trustBoundary` | この変換が依っていて、確立していないことと、定理になっていること |
| `identity` | 解析器のモジュールと記述子の SHA-256（モジュールの値は、埋め込んだ機械語のもとになったモジュールのもので、ビルドが記録した値である。モジュールそのものは実行ファイルに入っていない）、モジュールの同一性の文、ランタイムと上限（`machineCode` は、機械語の作り方を表す語 `precompiled-embedded`）、設定、宣言されたスキーマの SHA-256、成果物と解析器とのやり取りの SHA-256 |
| `warnings`、`notAnalysed` | 読み取り（`read`）の警告（依存閉包のノードと、成果物の全体についてのもの。設定ごとに確認することも、ここに出る。全件更新の指定についての警告は、成果物のすべてのモデルについて出し、そのモデルが対象の依存閉包にあるかどうかを `inClosure`（`true` か `false`）に書く。ほかの警告には、この項目は無い）と、依存閉包の外にあって解析していないもの |

**落とした列（`dropped`）について。** 値を扱えない列（宣言が知らない型の列、`TIMESTAMP(12)` のようにマイクロ秒より細かい TIMESTAMP の列、DATE・DATETIME・TIMESTAMP のほかの型の RANGE、照合順序つきの列、それらを含む STRUCT）は、値のモデルから除かれ、ここに理由つきで挙がる。
そのような列を持つテーブルを、どの文も読まなければ、対象は断られない。読む文があれば、その列を使わなくても断る。ただし `TIMESTAMP(12)` の列は、その列を使う文だけを断る（どちらも 5 章）。項目に `TIMESTAMP(12)` を持つ STRUCT の列は、使わなくても断る。除いた列の中身が結果を変えないことは、形式仕様の一般定理（`Translate.unread_irrelevant`）であり、列ごとの前提を書く必要は無い。
`query` の中の列の位置は、値のモデル（`model`）での位置で、宣言での位置とは違うことがある。

**確認すべきスキーマ（`inputSchema`）について。** 実環境は読んでいない。挙がっているのは、宣言から来た「期待」であり、実際のテーブルと一致していることの
表示ではない。一致の確認は、Flowtract の外で行う。

## 5. 対応している範囲と、断られるもの

判定されるのは、解析器が答える木であり、SQL の文面の語ではない。規則の正本は `formal/Flowtract/GoogleSql/Tree/` にあり、下の一覧はその要約である。

対応している（いま）:

- 増分更新のテーブル。初回の作成、既にあるテーブルの更新、許されていれば全件更新の、すべてを変換する。Dataform では、追加、`uniqueKey` による `MERGE`、`INSERT_OVERWRITE`。dbt では、`merge`（キーが無ければ追加）と `insert_overwrite`。
  dbt の `snapshot` も、更新の文（中間テーブルの作成と `MERGE`）から変換する。証明できることの限界は `docs/settings.md` にある。
  dbt の `microbatch` は、バッチ一つの実行を、どの期間についても変換する（期間の条件は成果物に無いので、本文から組み立てる。できなければ断る）。
  `copy_partitions` は、パーティションをまとめて置き換える 1 つの文として扱う。コピーのジョブが途中で失敗した実行と、実行の間に読む人に見えるものは、検証の対象に含まれない（報告の前提に書く）。知らない方式は断る。設定ごとの扱いは `docs/settings.md` にある。
- 自分のテーブルを `CREATE TABLE IF NOT EXISTS` で作り、その後に `INSERT`・`UPDATE`・`DELETE`・`MERGE` などで書く操作（`hasOutput: true`）。前の内容を持ち越すテーブルとして、テーブルが無いときと在るときの両方を変換する（`kind` は `operation`、処理は `cases` で、`refresh` は `null`）。前からあるテーブルの分割とクラスタ化が、その文に書かれたものと同じことが、外部で確認する前提になる。
- 行を持つテーブルを残さない操作。次のものは、後のノードの証明を妨げない。文が成功することは、外部で確認する前提に挙げる。ビューのほかは、検証の対象にはできない。
  - 索引の `CREATE`・`ALTER`・`DROP`（`SEARCH INDEX`、`VECTOR INDEX`、`AI INDEX`）。索引は、テーブルの行も列も変えない。索引を付ける相手は、テーブルでなければならない。
  - `CREATE VIEW`（`OR REPLACE` も）。ビューのノードと同じに読む。操作が `hasOutput: true` で、自分の名前のビューを 1 つだけ作り、テーブルを書くほかの文が無いこと（在れば 4）。検証の対象にもできる。同じスクリプトの変数、一時テーブル、一時的な関数は使えない。`OR REPLACE` の無い `CREATE VIEW` は、先に `DROP VIEW IF EXISTS` を書いたときだけ受け付ける。`IF NOT EXISTS` は、別の定義のビューが残りうるので断る（4）。
  - `CREATE EXTERNAL TABLE`。ファイルの行を、`p.lake.files@@files` のような名前の、独立した入力テーブルとして扱い、外部テーブルを、それを読むビューとして扱う。列は、文に書いたもので、宣言は要らない。文に列の一覧が無ければ（列が自動検出される）、`flowtract.toml` の `schemas` に、`p.lake.files@@files` という名前のテーブルとして列を宣言する。両方が在って食い違えば、入力の誤りとして止まる（3）。`WITH CONNECTION` も読む。`WITH PARTITION COLUMNS` のある文では、列を書いていても、`…@@files` の宣言が要り、宣言した順が列の順になる（分割の列がどこに並ぶかは、公式文書に無い）。`_FILE_NAME` は、文の `format` が、この列の在る形式（AVRO、CSV、GOOGLE_SHEETS、JSON、NEWLINE_DELIMITED_JSON、ORC、PARQUET）だと分かるときに使える。行について仮定するのは、列の型だけである。保存したテーブルの行ではないので、配列が NULL でないこと、配列に NULL の要素が無いこと、`REQUIRED`、FLOAT64 の -0.0 が無いことも仮定しない。読む文が違えば、見つける行も違いうる（文ごとの読み取りに別の名前が付く）。ファイルが、書いた列と型で読めること、1 つの文が読む間に変わらないことは、前提に挙げる。行についての性質（一意であるなど）が要るなら、この入力テーブルについての前提として書く。
    次のものは、まだ断る（4）: 列の一覧も宣言も無い文、ファイルの列と分割の列の片方だけを書いた文、`TEMP`、`LIKE`、今からの時間で書いていない `expiration_timestamp`、値の意味を持たない型の列、同じ操作に、外部テーブルを作るほかの、テーブルを変える文やモデルを作る文があるもの、`hasOutput: true` が無いか、操作と違う名前で作るもの、形式から在ると分からない `_FILE_NAME`。
    設定は、公式文書の一覧にあるものを、1 つずつ決めて扱う。ファイルをどう読むかだけを言うもの（`format`、`uris`、`skip_leading_rows` など）は、読む。`max_bad_records` と `ignore_unknown_values` は、行や値がエラーにならずに落ちうるので、前提の文が名前を挙げる。次のものは断る（4）: `FALSE` でない `require_hive_partition_filter`（分割の列で絞らない問い合わせが失敗する）、`max_staleness` と `metadata_cache_mode`（古いファイルの一覧を読みうる）、`WITH PARTITION COLUMNS` の無い `hive_partition_uri_prefix`、`uris` か `format` の無い文、2 度書いた設定、`tags`、一覧に無い設定。
  - 外部テーブル、ビュー、モデルを作るか消す文の順。前の文が作ったものを `OR REPLACE` も `IF NOT EXISTS` も無しに作る文と、前の文が消したものを `IF EXISTS` 無しに消す文は、いつも失敗するので断る（4）。`IF NOT EXISTS` の文は、前の文が作ったものを、その列のまま残す。同じ名前を、違う種類のものか、違う書き方（`mart` と `p.mart` など）で使う文も断る。操作が消したモデルを、ほかのノードが使うか、`ALTER MODEL`・`EXPORT MODEL` の対象にするものも断る（4）。別のノードが作るモデルを書き出すノードは、作るノードへの依存を宣言する。`ALTER MODEL` は、モデルを作る操作の中に書く（後のノードが変えるものは、まだ断る）。
  - `CREATE MODEL`。モデルは行を持たない。`AS` の問い合わせが失敗しないことは、正常に実行されることの証明の対象になる。学習そのものの成功は、前提に挙げる。モデルを使う関数（`ML.PREDICT` など）の答えは、その関数の契約だけが述べる。モデルを使うノードは、モデルを作る操作を依存先に宣言する。そうでないもの、同じ操作の中で使うもの、2 つの操作が同じモデルを作るものは断る（4）。`IF NOT EXISTS` なら、前からあるモデルが残りうることを、前提の文が述べる。設定は、公式文書が挙げるもので、定数だけを読む。`AS` に名前の付いた問い合わせを並べる形も断る（4）。
  - テーブルの外のことだけをする文。`CREATE SCHEMA`（`IF NOT EXISTS`）、`ALTER SCHEMA`・`ALTER MODEL`・`ALTER MATERIALIZED VIEW` の `SET OPTIONS`、`EXPORT MODEL`、`EXPORT DATA`。設定は、説明と札のように、後の文の結果に関わらないものだけを読む。データセットでは、`location`（作る文だけ）と `storage_billing_model` も読み、ほかの設定（既定の期限、丸め方、鍵、過去を読める時間、大文字と小文字の区別、複製、`tags`）と照合順序は、後の文の結果を変えうるので断る（4）。マテリアライズドビューの更新の設定も断る（4）。`EXPORT DATA` の問い合わせが失敗しないことは、正常に実行されることの証明の対象になる。
  - 断る DDL（4）と、その理由。`CREATE MATERIALIZED VIEW`、`CREATE SNAPSHOT TABLE` は、操作の中ではまだ読まない（マテリアライズドビューは、そのノードにする）。行アクセスポリシーとデータポリシーの文は、後の文が見つける行や値を変える。`CREATE PROCEDURE`、`CREATE TABLE FUNCTION` は、後に残るものの定義を読まない。`DROP SCHEMA`、`UNDROP SCHEMA` は、テーブルをまとめて消すか戻す。`LOAD DATA` は、ファイルの行をテーブルに書く（外部テーブルとして読むか、外で読み込んで宣言する）。`CREATE EXTERNAL SCHEMA`、`CREATE CONNECTION`、予約・容量・割り当ての文も読まない。断る文の種類と理由は、答えに出る。
  - 名前と種類。1 つの名前に、文が 2 つの種類を書くものは断る（4）。例: `DROP VIEW IF EXISTS v` の後に、同じ名前のテーブルを作る操作。テーブルのノードの前に `DROP VIEW IF EXISTS` を送るフック。`DROP TABLE IF EXISTS v` の後の `CREATE VIEW v`。
    `DROP … IF EXISTS` は、別の種類のものが在ると失敗する（テーブルとビューなどの組で 1 回ずつ観測）。だから、初めの実行では成功しても、次の実行からは、前の実行が残したもののために失敗する。種類を変えるときは、前のものを、パイプラインの外で 1 度だけ消す。
- テーブルを作るノードの前後の文（dbt の `pre-hook`・`post-hook`、Dataform の `pre_operations`・`post_operations`）が、監査の記録のような、プロジェクトのどのノードも作らないテーブルに書くもの。その文も、ほかの文と同じに変換する。起こりうるエラー（行を求める式の失敗、NOT NULL や桁の違反）は、正常に実行されることの証明の対象になる。そのテーブルを、プロジェクトのほかの要素（閉包の外のモデル、プロジェクトのフックなども含む）が書かなければ、同じノードの後の文は、書いた後の内容を読む。テーブルが期限つきで宣言されていれば（`expires`）、そこから、期限で消えうる行のどれが欠けていてもよい（docs/settings.md の「期限」）。ほかの要素の SQL にテーブルの名前があれば、`FROM` の後のように読まれるだけだと分かる所と、演算子の後の列、`WITH` の問い合わせの名前、別名だと分かる所のほかは、文の種類によらず、書くものとして数える。行を変えない文でも、`CREATE SEARCH INDEX`、`ALTER TABLE … SET OPTIONS`、行アクセスポリシーの文と、`APPENDS(TABLE …)` は、書くものに数える。`AS` の無い `CREATE TABLE IF NOT EXISTS` と、`GRANT … ON TABLE` は数えない。前者だけを送り、そのテーブルを読まないノードは、書くノードと同じ閉包にあってもよい。宣言したテーブルが実行の前から在り、宣言の列を持つことは、文の種類によらず、列の名前と型とともに前提に挙げる。テーブルがまだ無い初回の実行については、何も保証しない（`INSERT` は失敗するか、先に作られたものに書く）。`CREATE TABLE IF NOT EXISTS` が作るはずの列（`LIKE`・`COPY`・`CLONE` では、元のテーブルの列）が宣言と違えば、両方の列を前提の文に挙げるので、どちらが正しいかを確かめて、違う方を直す。ほかの要素も書くなら（例: どのモデルも `pre-hook` で同じログに行を加え、`post-hook` でその行を更新する）、`INSERT`、`UPDATE`、`DELETE`、`MERGE` のどの文も、宣言した列を持つ任意の行を見つけるとする。どんな行があっても失敗しないことを証明すればよく、ほかに誰も書かないことを確認する必要は無い。文ごとの読み取りには、別の名前が付く（例: `log.runs@mart.run1/log.runs(2/2)`）。同じノード、そのノードが待つほかのノード、`on-run-start` のフックが、同じ実行でそのテーブルに書いた後の読み取りには、そのことを添える。順序の分からないほかの要素（閉包の外のものも）が書くときと、成果物に見えないまま書きうるとき（Python のモデルなど）も、その名前とともに添える。書いたばかりの行が無いとする前提や、ログの行について、このノードが書く行の満たさない性質を述べる前提（例: NULL を書くのに「列は NULL でない」）は、そこに書いてはならない。ほかの者が間に行を消しうるので、Flowtract は、その食い違いを見つけられない。クエリの前の文が `CREATE OR REPLACE TABLE` で作り直すテーブルは、宣言せずにクエリから読める。どの場合も、行を変える文が同時の変更のために失敗しないことも、前提に挙げる。
  `INSERT` が値を書かない列には NULL が入るものとし、その列に既定の値が無いことを、外部で確認する前提に挙げる。`CREATE OR REPLACE TABLE` で作り直すテーブルでは、同じ名前のものが前から在れば、分割とクラスタ化の同じテーブルであることを挙げる。ただし、ノードが依存先に宣言した入力テーブルは、分割が分からないので、先に `DROP TABLE IF EXISTS` を書かなければ断る（4）。行が期限で消えるテーブル（`expires`）は、`DROP` もできないので、`TRUNCATE TABLE` と `INSERT` で書く。
  書いた後の内容を同じノードの文が読むか、`IF NOT EXISTS (SELECT … FROM ログ) THEN INSERT INTO ログ …` のように、読んだ内容によって書くなら、そのノードの実行の間にほかの誰もそのテーブルを書かないことと、書いた行と値がそのアカウントから隠されていない（行アクセスポリシーやデータマスキングが無い）ことも、前提になる。この前提があるときは、書く前に読むどの文も、同じ内容を見つけるものとする。成果物から実行するもののすべては分からない要素（実行時にコンパイルされるもの、`run_query` のあるモデルなど）は、名前を挙げる。書くだけのテーブルでは、これは要らない。期限（`expires`）を宣言したログに、`IF NOT EXISTS … THEN INSERT …` で書くだけで、ほかの文がその内容を読まないときも、要らない。期限を宣言したテーブルを、ノードが最初に書く前に 2 つの文が読むときは、読む間に行が消えうるので、この前提になる。
  書くテーブルの名前は `project.dataset.table` の形で書く。`CREATE OR REPLACE TABLE` で作ってから書くのでなければ、スキーマの宣言が要る（無ければ 3）。そのテーブルを読むほかのノードが、同じ依存閉包にあれば断る。その内容は書いた後のものだからである。読ませたいときは、そのテーブルをプロジェクトのノードにする。
  2 つ以上のノードが、同じテーブルを `INSERT`、`UPDATE`、`DELETE`、`MERGE` で書いてよい。そのうちの 1 つが、`CREATE OR REPLACE TABLE` か、後の文が結果に頼る `TRUNCATE TABLE` で新しい内容を与えるなら断る（4）。テーブルは、これらのノードの外で 1 度だけ作り、宣言する。
  ビューとマテリアライズドビューの前後の文も、同じ規則で読む。テーブルを書く文は、ビューの隣の `project.dataset.view (statements)` という名前のノードになり、答えの `nodes` にはビューと別に並ぶ（モデルの中だけのもので、1 行だけのテーブルとして扱い、BigQuery にはできない）。ビュー自身は、問い合わせのままである。その文が失敗しないことは、ビューを含むどの閉包でも、正常に実行されることの証明の対象になる。モデルでは、この文をビューより先に実行するものとするので、文がビュー自身を名前で挙げる（文字列の中は数えない）か、`FUNCTION`、`PROCEDURE`、`CALL`、`EXECUTE`、トランザクションの語、`RETURN`、`@@` の変数を含むなら断る（4）。ビューの行数を記録したいときは、ビューを読むテーブルのノードのフックに書く。 この名前は対象に指定できず（ビューの名前を書く）、`assess` は、この文の妨げをビューの行に挙げる。ビューを作った後の文が失敗しても、BigQuery には新しいビューが残る（`INSERT` の中の `DIV(1, 0)` の後も、ビューは読めた。有限回の観測である）。同じジョブの `GRANT`、`REVOKE`、`ALTER VIEW` は、ビューとともに読む。テーブルを書く文がビュー自身を読むなら断る。名前の比べ方では、データセットまで書かれていれば、それも比べる。
- テーブル、増分更新のテーブル、操作、論理ビュー、マテリアライズドビューからなる依存閉包。ビューの問い合わせは失敗しうるものでもよい。対象は、テーブルかビューである（テーブルを上流に持つビューについては、下の「ビューについて」）。
- 値の型: BOOL、INT64、NUMERIC、BIGNUMERIC、FLOAT64、STRING、BYTES、DATE、TIME、DATETIME、TIMESTAMP、INTERVAL、JSON、GEOGRAPHY、RANGE（DATE、DATETIME、TIMESTAMP のもの）と、これらの ARRAY と STRUCT。公式文書にある別名（INT64 の `INT`・`SMALLINT`・`INTEGER`・`BIGINT`・`TINYINT`・`BYTEINT`、NUMERIC の `DECIMAL`、BIGNUMERIC の `BIGDECIMAL`、BOOL の `BOOLEAN`）は、その型として読む。スクリプトの `DECLARE` と手続きの引数では、BigQuery が INT64 の別名を受け付けない（観測）ので、`INT64` と書くように求めて断る。
- 問い合わせの構造: `SELECT`（同じ列を複数の名前で出力してよい）、`WHERE`、内部結合・外部結合（`LEFT`・`RIGHT`・`FULL`・`CROSS`、`ON`、`USING`）、`GROUP BY`、`HAVING`、
  `DISTINCT`、`UNION ALL`・`UNION DISTINCT`・`INTERSECT DISTINCT`・`EXCEPT DISTINCT`（`BY NAME`・`CORRESPONDING` も）、`WITH`、`WITH RECURSIVE`（`UNION ALL` のもの。500 回で終わらない再帰は、実行時のエラーになりうるものとして扱う。終わることは証明の対象になる）、`PIVOT`・`UNPIVOT`、`TABLESAMPLE`、`UNNEST`（`WITH OFFSET`、`LEFT JOIN UNNEST(…) ON 条件` も。条件にはサブクエリも書ける）、`ORDER BY`（`NULLS FIRST`・`NULLS LAST` も）、`LIMIT`・`OFFSET`（定数）、`QUALIFY`、値のサブクエリ、`EXISTS`、`IN (SELECT …)`、`= ANY (SELECT …)`、`ARRAY(SELECT …)`（相関のあるもの、`ORDER BY` と `LIMIT` のあるものを含む）、内部結合の `ON` の中のサブクエリ、式の `WITH(a AS …, 式)`、パイプ記法で同じ木になるもの。
- `GROUP BY`・`SELECT DISTINCT`・`UNION DISTINCT`・`INTERSECT DISTINCT`・`EXCEPT DISTINCT` のキーと、`PIVOT` が使わずに残す列: JSON と GEOGRAPHY（それらを含む配列と STRUCT も）のほかの、値を扱えるすべての型。NaN どうし、`0` と `-0`、長さの等しい INTERVAL どうしは同じ組で、
  配列は要素ごと、STRUCT は欄ごとに比べる。組の中に違う値があるとき、どれが表示されるかを公式文書は述べないので、列ごとに、組のどの値も許される結果として扱う。
  `PARTITION BY` には INTERVAL も使える。FLOAT64、配列、STRUCT は、公式文書が `PARTITION BY` に認めていないので断る。
- `PIVOT` の `IN` の値は定数に限り、その集約に `HAVING MAX`／`MIN` は書けない。
- `TABLESAMPLE` は、どの行の集まりも許される結果として扱う。割合に合うことや、どの行も抜けないことは、仮定しない。
- `FOR SYSTEM_TIME AS OF`（タイムトラベル）。外部の入力テーブルにも、パイプラインのテーブルにも使える。過去の版を宣言してあるとき（3 章）。パイプラインの論理ビューとマテリアライズドビューには使えない（4）。操作が書くテーブルの過去の版も使える。版の行は、操作の前の内容とも、書いた内容とも関係づけない。1 つの文が、ビューを通して、同じテーブルを 2 つ以上の時点（今の内容も数える）で読むときは断る（4）。1 つの文に直接書いたものは、BigQuery が受け付けない。
- 疑似列 `_PARTITIONTIME`・`_PARTITIONDATE`・`_TABLE_SUFFIX` と、名前が `*` で終わるワイルドカードテーブル。宣言に書いてあるとき（3 章）。
- 演算と関数: 四則、比較、`BETWEEN`、`IN`、`LIKE`、`IS NULL`・`IS TRUE`・`IS FALSE`・`IS DISTINCT FROM`、`AND`・`OR`・`NOT`、`CASE`、`IF`、`COALESCE`、`IFNULL`、`NULLIF`、`SAFE_ADD` などと `SAFE.` の形（`IF`・`COALESCE`・`NULLIF`・`CONCAT` なども）のほか、
  数、文字列、正規表現、日付と時刻、INTERVAL、RANGE、配列、JSON、ハッシュ、地理、暗号、スケッチの関数の多く。`CONTAINS_SUBSTR`（`json_scope` を書かないもの）、`REGEXP_EXTRACT_GROUPS`。関数と引数の型の一覧は、`flowtract describe --format json` の `functions` にある。
  公式文書だけでは値が決まらない関数は、文書が述べる性質（型、NULL になる場合など）だけを使って扱う。地理と暗号の関数のページは、失敗しない場合をほとんど述べない。そのため `ST_ASTEXT(g)` なども失敗しうるものとして扱い、正常に実行されることは、`SAFE.` を付けたものでだけ証明できる（範囲の中の定数による `ST_GEOGPOINT` は除く）。Cloud KMS の鍵を使う呼び出しに `SAFE.` を付けたときは、その鍵を実行中に使えることを、外部で確認する前提として示す（`SAFE.` が NULL に変えるのは、引数の値によるエラーだけである）。
- STRUCT: `STRUCT(…)`・`(a, b)` で作ること、欄の参照、`=`・`!=`・`IN (…)`（欄が、配列を含まない比べられる型のもの）。
- 型変換と文字列への変換: `CAST`・`SAFE_CAST` の `FORMAT` と `AT TIME ZONE`（日付や時刻を文字列にする定数の書式は、その型に使える要素だけなら失敗しないものとし、`YYYY`・`MM`・`DD`・`HH24`・`MI`・`SS` など、書き方が公式文書から決まる要素だけの書式では値も定める。`DAY`・`D`・`FFn` を含む書式の値は「決まっていない」。文字列から日付、時刻、数への変換と、数の書式は、失敗しうるものとして扱う）、`STRING(L)`・`BYTES(L)`・`NUMERIC(P, S)`・`BIGNUMERIC(P, S)` への変換、
  STRUCT どうし・配列どうしの変換、`TO_JSON`・`TO_JSON_STRING`・`FORMAT`・`TYPEOF` に STRUCT や配列を渡すこと、JSON の欄の参照（`j.a`）。値を公式文書から決められない場合は、「決まっていない」として扱う。`FORMAT` に GEOGRAPHY を含む配列か STRUCT を渡すことと、`%P` は、結果の大きさの上限が分からないので、失敗しうるものとして扱う。`%t` か `%T` に GEOGRAPHY の値そのものを渡す文は断る（4）。`ST_ASTEXT` などで文字列にしてから渡す。
- 集約: `COUNT`・`COUNTIF`・`SUM`・`AVG`・`MIN`・`MAX`、`MAX_BY`・`MIN_BY`（`ANY_VALUE` に `HAVING MAX`／`MIN` を付けたものとして）、論理とビットの集約（ビットの集約は INT64 と BYTES。長さの違う BYTES があるとエラー）、`ANY_VALUE`、`ARRAY_AGG`・`ARRAY_CONCAT_AGG`・`STRING_AGG`、統計の集約（`STDDEV` など）、近似の集約（`APPROX_COUNT_DISTINCT` など）。関数が許す範囲の `DISTINCT`・`IGNORE NULLS`・`HAVING MAX`／`MIN`・`ORDER BY`・`LIMIT`。`STRING_AGG` と `ARRAY_CONCAT_AGG` の `LIMIT` は NULL を数えず、`ARRAY_AGG` の `LIMIT` は数える。`DISTINCT` は FLOAT64 と INTERVAL の値にも使える（NaN どうし、`0` と `-0`、長さの等しい INTERVAL どうしは 1 つの値。どれが残るかは決まらない）。
  `GROUPING SETS`・`ROLLUP`・`CUBE` と `GROUPING`。INT64、NUMERIC、BIGNUMERIC の `AVG` は、公式文書が桁あふれをエラーに挙げているので、`SUM` と同じ条件のもとで、失敗しうるものとして扱う。
- ウィンドウ: 番号付けの関数（`ROW_NUMBER`・`RANK` など）、`LAG`・`LEAD`・`FIRST_VALUE`・`LAST_VALUE`・`NTH_VALUE`、`PERCENTILE_CONT`・`PERCENTILE_DISC`、上の集約。枠は `ROWS` と `RANGE`（行数や値の差で指定するものを含む。値の差のキーは INT64・NUMERIC・BIGNUMERIC・FLOAT64 で、FLOAT64 の差は 2⁹⁷⁰ 未満の定数）。
- 値が行だけでは決まらない関数（FLOAT64 の合計、統計と近似の集約、`RAND`、`GENERATE_UUID`）は、公式文書が述べる性質（型、NULL になる場合、範囲、形）だけを使って扱う。`RAND` と `GENERATE_UUID` の値をどこで 1 つとみなすかは、`docs/external-contracts.md` 2 章の表にある。要件の証明は、その性質を満たすどの値でも成り立つものになる。
- 定数: 上の型のリテラルと、定数の `CAST`・`SAFE_CAST`、定数の配列と STRUCT。断られる書き方は下にある。日付や時刻の定数に書ける時間帯は、UTC（`Z`、`UTC`、終わりの `Etc/UTC`）、`+09:00` のような時差、時計の進み方を製品が述べている名前（`Asia/Tokyo` や `America/New_York` など。「時間帯について」）である。ほかの名前を書いた `TIMESTAMP` は、値を決めずに受け付ける（`Factory` は断る）。時間帯の名前（`UTC` も）の前には、秒までの時刻を書く。`TIMESTAMP '2024-01-05 UTC'` は、BigQuery ではエラーになる（`SAFE_CAST` なら NULL）。書くなら `'2024-01-05 00:00:00 UTC'` か `'2024-01-05 +00'` とする。時差は `+09`、`+0900`、`+09:00` のどれでもよいが、時刻との間に空白を置くとエラーになる。
- 日本語など、ASCII の外の文字の、列の名前。SQL の中では、BigQuery と同じく逆引用符で囲む。キーなどの設定に書いた名前を、Dataform と dbt がそのまま文に書く所（Dataform の `uniqueKey` など）では、設定にも逆引用符をつけて書く。
- 契約を宣言した外部の関数とモデル（2 章）。
- Dataform のアサーションへの依存。**実行の順序の情報としてだけ**扱い、答えに名前を挙げる。アサーションの内容を前提にすることは無い。アサーションのビューを SQL で読むクエリは断る（4）。更新のクエリと前後の文が読むときも同じである。
- SQL が読まない依存先の宣言。テーブルやビューなら依存閉包に含めて変換し、外部の入力テーブルならスキーマの宣言を求めるが、答えの入力テーブル（`sources`）と前提には入れない。答えの `nodes[].dependencies` が宣言された依存先の全部、`nodes[].unread` が読まないものである。

断られるもの（理由が、メッセージと機械可読な項目に出る。近似はしない。理由が複数あれば、見つかったものを挙げる。すべてとは限らない: 断ったノードより後のノードは調べず、解析器が SQL を拒否したときはその 1 つだけになり、部分を組み合わせて初めて分かる理由と、出力の列の名前の 2 つ目からの問題は、出ないことがある）:

- 依存閉包にある操作（operations）のうち、次のもの。
  - 読めない文があるもの、ほかのノードのテーブルやファイルへ書くもの、別のノードも作る名前のテーブルを作るもの（先に消しても同じ）。
  - `CREATE OR REPLACE TABLE` などで自分で作らないテーブルを変えるもの、自分のもの以外の、書くテーブルの前からある内容を読むもの。
  - 自分のテーブルを `CREATE TABLE IF NOT EXISTS` で作る操作のうち、その後に書く文が無いもの（在るテーブルの中身が何であっても、そのまま残るので）と、一時テーブルでないほかのテーブルを書くか消すもの。
  - 自分のテーブルを、作る文を書かずに `DELETE` や `INSERT` だけで書く操作。テーブルの列が分からないからである。`CREATE TABLE IF NOT EXISTS` と列の一覧を、在るテーブルと同じ `PARTITION BY` と `CLUSTER BY` を付けて、最初に書けば変換できる。自分のテーブルを入力や依存先として宣言しても、変換できない。
  - 一時テーブルでないものを作って消す操作で、どちらが先に終わるか決まっていない別の操作が閉包にあるもの。作業用のテーブルは `CREATE TEMP TABLE` で作る。

  操作の書き方: 作るテーブルの名前は `project.dataset.table` の形で書く。自分の名前のテーブルを作る操作は `hasOutput: true` を宣言する（出力を宣言していない操作は、対象にできない）。操作が作るテーブルを読むノードは、そのテーブルと操作の両方を依存先に宣言する。
  そのテーブルをプロジェクトの Lean に宣言しているときは、宣言した列が、操作の作る列と、名前・型・順序まで同じでなければならない（違えば 3。名前の大文字と小文字は区別せず、REQUIRED と長さは比べない）。外部の入力テーブルとして扱わないので、`inputs` にも外部で確認する前提にも並ばず、要件の前提で語ることもできない。
- 前後の文が書く、ノードのものでないテーブルのうち、終わりに宣言したとおりの列で残らないもの（`DROP TABLE`、列に既定の値を付ける `ALTER` など）、宣言に配列を含む列・値の意味を持たない型の列・疑似列・NOT NULL の欄を持つ STRUCT の列があるもの、行が期限で消えるもの（`expires` のある宣言）を作り直すか消すもの（`INSERT`、`UPDATE`、`DELETE`、`MERGE`、`TRUNCATE` で行を変えるだけなら受け付ける。作り直す代わりに `TRUNCATE TABLE` と `INSERT` を使う）、NOT NULL の列に `INSERT` が値を与えないもの（宣言は既定の値を述べないので、その列の値を文に書く）、プロジェクトのどこかで、大文字と小文字だけが違う名前でも書かれているもの。ビューの前後の文が書くものも断る。
- 依存閉包の中のマテリアライズドビューのうち、STRUCT や配列の中に配列か FLOAT64 の値がある列を持つもの、現在の時刻・事実だけが分かっている関数・外部の処理を使うもの、古い行を返してよいと宣言されたもの（`max_staleness`、`allow_non_incremental_definition`）。そのような列は、対象そのものでも断る。保存された行と計算し直した行が、1 つの答えに混ざりうるからである。列そのものが FLOAT64 か配列（FLOAT64 を含まないもの）なら受け付ける。そのとき、NULL の配列は空の配列としても、-0.0 は 0.0 としても読まれうるものとして変換するので、証明はどちらの値でも成り立つ必要がある。変換した問い合わせには、そのための `RAND()` を使う列が加わる。時刻、関数、外部の処理は、対象そのものなら妨げにならない。
- 古い行を返してよいと宣言された、対象のマテリアライズドビューのうち、パイプラインのテーブルを読むもの。答えが、どの 1 回の実行にも無い、時点の違う内容の組み合わせから作られることがあるためである。外部の入力テーブルだけにもとづくものと、ビュー自身が分割されておらず、1 回の実行が 1 つの文で書くただ 1 つのテーブルにもとづくものは、受け付ける。ただし、操作が作るテーブルや、契約で扱うプログラムの作るテーブルにもとづくものは、断る。
- dbt のマテリアライズドビューのうち、実行のたびに作り直されるプロジェクトのテーブル（`table` のモデルなど）を、直接かビューを通して読むもの。もとのテーブルが作り直されると、BigQuery はビューを作り直すまで読ませないが、dbt は既にあるビューを作り直さない。ビューに `full_refresh: true` を設定すれば、実行のたびに作り直されるので、この理由では断られない。増分更新のテーブルの上のビューは、`full_refresh: false` でなければ、この理由では断られない。
- 対応していない更新の方式の増分更新。
- dbt の増分モデルと `snapshot` のうち、`pre-hook` が対象のテーブルの列を加えるか、消すか、名前を変えるもの。dbt は、`pre-hook` の後にテーブルの列を読んで更新の文を書くので、作成の後の列で書いた文と違うものになる。`snapshot` では、テーブルを作った後の `post-hook` が列を変えるものも断る。列は、クエリに書く。`copy_partitions` では、更新のクエリの列が、対象のテーブルの列と、名前、型、制限、順序のどれかで違うものも断る。複製のジョブは値を変換しないからである。すでに在る列への `ADD COLUMN IF NOT EXISTS` や、`pre-hook` の中で元に戻る変更は妨げにならない。
- 値を扱えない型の値を、式が読む文、または出力する文。読まない列は妨げにならないが、`UNION DISTINCT` と表関数の入力では、すべての列を読むものとして扱う。
- 上に無い演算、関数、構文。例: `= ALL (SELECT …)`、テーブルどうしの外部結合の `ON` の中のサブクエリ（変数や引数を、2 度以上、または `IF`・`CASE`・`AND` などの中だけで読む、式の `WITH` と、計算した引数を渡す一時的な関数の呼び出しも、サブクエリとして扱うので同じ）、テーブルどうしの外部結合の `ON` と、`JOIN UNNEST(…)`（`LEFT` の無いもの）の `ON` の中の、FLOAT64 を含む値の `TO_JSON_STRING`（`-0.0` の書き方が決まらないため。FLOAT64 の `x` は `x + 0.0` と書けば受け付ける）、`CAST` で変換する先の型の、ARRAY や STRUCT の中の型の引数（`CAST(x AS ARRAY<STRING(3)>)`。テーブルの列に書いたものは扱う）、`WITH RECURSIVE` の `UNION DISTINCT` と、再帰の中で自分自身を参照する問い合わせの上の集約、窓関数、表関数（どちらも BigQuery も受け付けない）と、`WITH DEPTH`、再帰の中の再帰、版の宣言の無い `FOR SYSTEM_TIME AS OF`、`LATERAL` の結合、`WHERE` を中に書いた集約、契約の無い地理の集約（`ST_UNION_AGG` など）、JSON の値の `GROUP BY` と `SELECT DISTINCT`、配列と STRUCT の `COUNT(DISTINCT …)`、集約関数とウィンドウ関数の `SAFE.`。
- 解析器は受け付けるが、BigQuery が受け付けない書き方。例: `LIMIT 1 + 1`（BigQuery で書けるのは、整数のリテラルとパラメータだけ）、複数の配列の `UNNEST`、`LIKE ANY (SELECT …)`。
- 時計の進み方が確かでない時間帯の名前や、`AT TIME ZONE` を通って計算された、`DATE`・`DATETIME`・`TIME` の定数。解析器の時間帯のデータが、一部の名前と年で BigQuery と違うからである。
- 文字列や数から作った定数のうち、解析器の計算した値が、製品が同じ書き方から計算した値と違うものと、読み方が決まっていないもの。例: 秒の小数点の後が 7 桁以上の日時（`TIMESTAMP '2024-01-05 10:00:00.1234560+00'`。BigQuery も受け付けず、`SAFE_CAST` なら NULL にする）、`NUMERIC '5e-10'`、前後に空白のある数。配列と STRUCT の中では、値を比べずに書き方だけで決める。丸めの要る負の指数の NUMERIC や、STRING にする `-0.0`、秒の小数点の後が 7 桁以上の文字列があれば断る。
- 上の時間帯の名前は、定数の文面で見分ける。そのため、`STRUCT<a DATE, b STRING>('2024-01-31', '2024-01 report')` や `ARRAY<STRUCT<…>>[…]` のように型を先に書いた 1 つの定数に、日付と、日付のように始まって（4 桁か 5 桁の数字と `-`）ほかの語を含む文字列が並ぶものと、そのような定数の中の、逆引用符の名前に `\` があるものも断る。型を先に書かず、`STRUCT(DATE '2024-01-31' AS a, '2024-01 report' AS b)` と書けば扱える。
- STRUCT の型を書いた変換の中の定数と、解析器が場所を述べない定数は、それを囲む変換（`CAST`、型を先に書いた STRUCT と配列、`DATE '…'` など）の文面で見る。変換の外の文字列は妨げにならない。文の中に、製品の知らない種類の構文があれば、その中は変換とみなす。
- SQL に書いたテーブル、契約のある関数、モデルの名前が、宣言した名前と大文字・小文字まで同じでないもの。名前は、BigQuery の公式の構文解析器が作る構文木から取るので、`FROM t` だけの問い合わせ、`|>` の構文、`TABLE t`、`INSERT … FROM t` でも、書き方は妨げにならない。同じ所に製品の知らない種類の構文があれば断る。
- 逆引用符の名前に `\` のエスケープ（`` `my-project.raw.\x74` `` など）があるスクリプト。名前がどこにあっても、使われ方に依らず、スクリプトの全体を断る。Flowtract が作る名前と重ならないことを、エスケープのある名前では確かめないからである。`flowtract_if_`、`flowtract_case_`、`flowtract_using_`、`flowtract_arg_`、`flowtract_into_`、`flowtract_saved_` を含む名前があるスクリプトも同じ。エスケープを使わずに書く。1 つの問い合わせだけのノードでは、エスケープのあるテーブルの名前も受け付ける。
- 契約の無い外部の関数・モデル。プロジェクトが SQL で定義する関数は、下の「残る関数の呼び出し」の形なら契約が要らない。解析器は、書き間違えた名前と宣言の無い関数を見分けないので、メッセージもそう述べる。
- 行も列も変えないが、後の文か後で読む人に影響しうる文と設定。`REVOKE`、下に挙げるもののほかの定義済みの役割 `roles/…` の `GRANT`、`tags`、期限、丸め方、閲覧の制限など。次の `GRANT` も断る。
  - 文書が挙げない種類の対象（`TABLE`・`VIEW`・`EXTERNAL TABLE`・`SCHEMA`・`PROJECT` のほか。マテリアライズドビューや関数）へのものと、文書がその役割を与えるとしていない種類の対象へのもの。
  - 役割の名前が、`roles/…`、`projects/…/roles/…`、`organizations/…/roles/…` の形でないもの。役割には英数字と `_`・`.`、プロジェクトと組織には英数字と `-`・`_`・`.`・`:` だけを使える。
  - dbt の設定 `grants` にも、同じ規則と同じ前提の文を使う。引用符・`\`・制御文字を含む相手も断る（dbt は、役割と相手を、そのまま SQL に書き込む）。

  影響しない文は読み飛ばし、`outsidePremises` に挙げる。
  - `GRANT`: 役割 `roles/bigquery.` の `dataViewer`・`dataEditor`・`dataOwner`・`metadataViewer`。データセットかプロジェクトへの `user`。プロジェクトへの `jobUser`・`readSessionUser`・`connectionUser`・`connectionAdmin`・`resourceViewer`・`resourceEditor`・`resourceAdmin`・`studioUser`。組織かプロジェクトが定義した役割（`projects/…/roles/…`・`organizations/…/roles/…`）。
    定義した役割については、見える行と値を変える権限を持たないことも、外で確認する前提として挙げる。確認する権限の名前は、その前提と、役割を断る理由の中に、すべて書かれている。
  - 設定: `description`・`friendly_name`・`labels`（列では `description` だけ）と、テーブルの `enable_change_history`。`enable_change_history` を TRUE にする文には、最近ストリーミングで書き込まれた行が無いという前提も加わる。 値は、その設定が受け付ける種類の定数でなければ断る（`description=5` など。BigQuery は、どの実行でもその文を拒む）。`description`・`friendly_name` では、文字列の式も受け付け、値を `…` と書いて前提に挙げる。`labels` は、キーと値を文字列で書いた一覧に限る（計算した文字列を含むものは、BigQuery が拒む）。CREATE TABLE の設定と `partition_expiration_days` も同じ。
  - 主キーと外部キーの宣言: `ALTER TABLE … ADD PRIMARY KEY (…) NOT ENFORCED`、`ADD [CONSTRAINT [IF NOT EXISTS] 名前] FOREIGN KEY (…) REFERENCES … NOT ENFORCED`、`DROP PRIMARY KEY`、`DROP CONSTRAINT`。BigQuery はキーを強制しないので、Flowtract は一意性も何も結論しない。反するデータでは、BigQuery が違う結果を返しうる（キーに反する行を入れて試すと、`LEFT JOIN` の行数と、内部結合の合計が、キーの無いときと違った。`CREATE TABLE … AS` の中でも同じ）ので、行がキーを守ることを求める。
    主キーと外部キーは、パイプラインが自分で書く行について、証明で示す。強制される dbt の契約のキーも、`LIKE`・`COPY`・`CLONE` が分かっているキーを引き継ぐ表も同じである。キーが宣言されている間（前の実行や、プロジェクトのほかのノードの文が付けたキーが在りうる間も含む）、行を加えるか変える文のそれぞれの後と、キーを宣言する文の後に（外部キーは、スクリプトの中で参照先を変える文のそれぞれの後と、ほかのノードがこの実行で参照先を変えたときの最初の文の前にも。プロジェクトのほかの要素が宣言するキーは、毎回作り直すテーブルのものも、ノードの最後の文の後にも）、名前が `#keyed` で終わる確認のノードが付き、正常実行の証明がそれを通ることを示す。後の文も、同じときにテーブルを読むほかの人も、キーに頼りうるからである。キーを破る入力は、正常実行への反例になる（文は失敗しない。報告もそう述べる）。`INSERT` の後の `DELETE` で重複を除くなら、`DELETE` の後でキーを宣言するか、書く前に重複を除く。キーが入力の性質に依るなら、それを仕様に前提として書く。契約の述べる処理（手続きの `CALL` など）がテーブルを書いた後は、前からのキーが残りうるものとして確かめる。1 つの処理がいくつかのテーブルを書くなら、すべてを書いた後に確かめる。その後に主キーを加えるなら、`DROP PRIMARY KEY IF EXISTS` を先に書く。
    外部キーの参照先が外部のテーブルなら、値がそこに在ることは SQL からは決まらないので、両方のテーブルについての前提として仕様に書く。その前提は、外で確認するものとして報告に並ぶ。
    **前の実行から残る行**（増分更新など）は、キーを守っているとは仮定しない。確認は、残る行も含むテーブル全体について尋ねるので、証明には、残る行についての前提を作成者が仕様に書く（例: 注文番号に重複と NULL が無い）。「残る行は、これらの文が、このキーを宣言して書いたもので、ほかの何も書いていない」ことは、外で確認する前提として報告に並ぶ。外部キーの参照先がパイプラインの作らないテーブルなら、残る行の参照する値が、実行の始まりにもそこに在ることも、同じ前提に加わる。
    **参照先を作り直すと、外部キーはなくなる**ものとして扱う（作り直す、消す、主キーを消す、のどれでも。BigQuery でそうなることを観測したが、文書には無いので、当てはまるときは外で確認する前提に並ぶ）。もう一度宣言すれば、そこで確認する。参照先が増分更新で、行だけが変わるなら、外部キーは残る。参照先を別のノードが作るか変えるときは、参照元のノードの最初の文の前に確認が付くので、残る行の値が参照先に在ることを証明する（要るなら、参照先から行が消えないことを、参照先の SQL から示す）。参照先が増分更新なら、全件更新で作り直される実行でも、この確認は残る（そのとき BigQuery では外部キーがなくなるので、求めるものが必要より多いことがある）。
    依存先でないテーブルを指す外部キーと、外部のテーブルから `COPY` などで引き継ぐキーについては、守られることを、外で確認する前提として挙げる。
    ほかの要素の文が宣言するキーは、`ALTER TABLE` と `CREATE TABLE` の、一覧の形のものと列の横のもの、文字列の定数だけから（1 つの定数か、`||`・`CONCAT`・`%s` の `FORMAT` のどれか 1 種類で）作る `EXECUTE IMMEDIATE` の中のもの、プロジェクトのテーブルを元にする `LIKE`・`COPY`・`CLONE` が引き継ぐものを読む。データセットの無い名前は、同じ要素が `SET @@dataset_id` に定数を与えていれば読む（ツールは、既定のデータセットを決めない）。一時テーブルとスナップショットのキーも、`LIKE` などで引き継ぐものとして読む。依存閉包の外の要素の文のうち、すること全体が分からないものは、1 つの前提にまとめて挙げる：ほかの形で文字列を作る `EXECUTE IMMEDIATE`、値の分からない Jinja を含む dbt のフック（`GRANT` で始まっていても、式が文を足しうるので挙げる）、プロジェクトの中の SQL の本体を読み切れると分からない手続きの `CALL`（名前にデータセットが無ければ、分からないとする。BigQuery の文書にあるシステムの手続きは除く）、テーブルが分からないキー、閉包のテーブルのあるデータセットに既定の期限を決める `CREATE SCHEMA`・`ALTER SCHEMA` と `UNDROP SCHEMA`、実行するものが成果物に無い要素（プログラム、プロジェクトの実体化の方法、実行時のコンパイル、書き出すときに実行する SQL）。同じ文を持つ要素は、3 つまで名前で、それより多ければ数で示す。`on-run-start` と `on-run-end` は、いつも名前を挙げる。実行するものが成果物に無い要素は、理由ごとに、すべての名前を挙げる。次のものは、文ごとに挙げる：キーの見えないテーブルから作る文、`UNDROP TABLE`、一時テーブルとデータセットのテーブルのどちらのものか分からないキー、テーブルの行の期限を決める `ALTER TABLE … SET OPTIONS`（変換は、この期限を考えに入れない）。毎回作り直すテーブルでも同じ。
    増分更新などのノードが、スクリプトの変数などから作る文字列でキーを宣言するときは、その文の後から確かめる。前の実行のキーが残っていて、その文より前の文がテーブルを読むときは確かめないので、そのことを前提に挙げる。
    プロジェクトの SQL と設定から見えないキー（コードの前の版が残したもの、プロジェクトの外の文が付けたものなど）は、確かめない。実行の前からあるテーブルの行がそのようなキーを守っていることを、外で確認する前提に挙げる。ほかの要素の文がテーブルを `dataset.table` と書いていれば、プロジェクトのテーブルのうち、その名前のもののキーとして読む。
    **依存閉包の外の要素が宣言するキー。** 閉包のテーブルに、外の operation などが `project.dataset.table` の形の名前で付けるキーは、閉包のノードが確かめる。確かめるときも確かめないときも、要素、テーブル、キーを報告に挙げる。確かめないのは、閉包の作らないテーブルのキー、列が新しいテーブルに無いキー、参照先が依存先でない外部キーで、外で確認する前提になる。要素の中で後から消すキーと、手続きの中だけで宣言するキーも、宣言されたものとして扱う。読めない書き方の文と、成果物に文が無い要素も挙げる。プロジェクトの外の道具が付けるキーは、分からないので、挙げない。閉包の外から何も書かれないという前提に含まれる。
    同じキーを 2 度加える文は失敗するので、そのキーがまだ無いと分かるときだけ受け付ける。テーブルを毎回作り直すノードでは、そのまま書ける。前の実行から残るテーブル（増分更新）では、主キーは `DROP PRIMARY KEY IF EXISTS` の後に加え、外部キーは名前を付けて `ADD CONSTRAINT IF NOT EXISTS` と書く。`ADD PRIMARY KEY IF NOT EXISTS` という書き方は無い。
    `DROP` は、`IF EXISTS` を付けるか、キーが在ると分かるときだけ書ける。1 つの文で列の変更と一緒に書くもの、`IF` の中のもの、`NOT ENFORCED` の無いもの、`CREATE TABLE` の中の外部キー、ビューのものは断る。外部キーの参照先は、ノードの依存先でなければならない（dbt では `ref` で書く）。
    キーの列は、テーブルに在る別々の 16 個までの列で、型は BIGNUMERIC、BOOL、BYTES、DATE、DATETIME、INT64、NUMERIC、STRING、TIMESTAMP のどれかでなければ断る。外部キーの列は、参照先の主キーのすべての列を 1 度ずつ指し、組ごとに型が同じでなければならない（並べる順序は自由）。同じテーブルを指すもの、ほかのプロジェクトのテーブルを指すもの、64 個を超えるものも断る。強制される dbt の契約の外部キーも、同じ規則で確かめる。参照先がパイプラインのテーブルで、その主キーが無いと分かるなら断る。在ると分からなければ（外部のテーブルや、前の実行から残るテーブル）、`has the primary key (id)` のように、キーを挙げた前提になる。
    キーの列を消す文、名前か型を変える文は、そのキーが在りうる間は断る。前の実行のキーが残りうるなら、先に `DROP PRIMARY KEY IF EXISTS` か `DROP CONSTRAINT IF EXISTS` を書く。`ADD CONSTRAINT IF NOT EXISTS` は、同じ名前の古いキーを、列が違ってもそのまま残すので、それを確かめることが前提に加わる。
    `LIKE`、`COPY`、`CLONE` で作ったテーブルは、元のテーブルの主キーと外部キーを引き継ぐ。元にどちらも無いと分かるときのほかは、新しいテーブルの行がそのキーに反しないことを、前提に挙げる。引き継いだと分かるキーの列を消す文、名前か型を変える文は断る。外部キーが在ると分かるテーブルから、別のプロジェクトにテーブルを作る文も断る（外部キーは、同じプロジェクトのテーブルしか指せない）。分からなければ、変える列がそのキーの列でないことも、前提に加わる。
  - 整数の範囲による分割: `PARTITION BY RANGE_BUCKET(列, GENERATE_ARRAY(始まり, 終わり, 幅))`。幅が 0 以下のもの、終わりが始まり以下のもの、10,000 を超える範囲になるものは断る。NULL を書いたものも断る。境目を数で書いていなければ（スクリプトの変数など）、それが正しいことを、外で確認する前提として挙げる。
  - 文の成功（対象が在ること、権限、ラベルなどの値を BigQuery が受け付けること）は、検証の正常実行の保証に含まれない。
  - 前提には、文が言うこと（役割と相手、設定の名前と値、列）と対象を添える。長い名前と値は縮め、7 つ目からは数だけを書き、既定の値の式、列の型、定数でない値は `…` と書く。何かを省いたときは、`shortened` と、文の場所を添える。
    場所は、成果物が与える SQL の 1 つ（前処理、後処理、操作の `queries`、dbt の hook など。どれの何番目かを書く。空白だけの SQL は数えない）の中の行と、行の中の文字の位置で、どちらも 1 から数える。dbt の hook では、`{{ this }}` などを名前に置き換えた後の文字列で数える。
    Flowtract が書いた文の中（増分更新での、dbt の `sql_header` を含む）では、何番目のジョブかだけを書く。`EXECUTE IMMEDIATE` が実行する文では、`EXECUTE IMMEDIATE` の場所を書く。
- テーブルの名前を、宣言された依存先や、スクリプトの前の文が作ったテーブルと、大文字・小文字だけが違う形で書いた文。増分更新の問い合わせ、全件更新、前後に実行する文、書く先のテーブルも同じに扱う。スクリプトが作る関数の名前も同じ。BigQuery はこれらの名前の大文字と小文字を既定で区別するので、別のものを指しうる。データセットの `is_case_insensitive` は成果物に現れないので、それを付けたデータセットでも、宣言のとおりに書く。
- 名前の無い出力の列、同じ名前の出力の列（大文字・小文字の違いは区別しない。`É` と `é`、`Ａ` と `ａ` のような ASCII の外の文字も同じ。問い合わせの中では 2 つの列だが、BigQuery は、その両方を持つテーブルを断る。`CREATE TABLE`、`ADD COLUMN`、`RENAME COLUMN` と、スキーマの宣言（終了コード 3）でも断る）、BigQuery が列の名前に使わせない文字を含むか、300 文字を超える名前の出力の列（使えるのは、どの言語の文字と数字、空白、`_ - & % = + : ' < > # |`。`注文番号` は使え、`売上（円）` と `a.b` は使えない）、BigQuery が予約している語（`_PARTITION`、`_TABLE_` など）で始まる名前の出力の列。
- 外部の表関数に渡す表に、名前の無い列、同じ名前の列、関数の新しい列と同じ名前の列があるもの。BigQuery では有効なことがあり、Flowtract の制限である。
- 解析器が知らない型の列、照合順序つきの列、項目に `TIMESTAMP(12)` を持つ STRUCT の列のどれかを持つテーブルを読む文（その列を使わなくても断る）。
- `TIMESTAMP(12)` のようにマイクロ秒より細かい TIMESTAMP の列を読む文。読まなければ、その列のあるテーブルを読んでもよい。`SELECT *` は、列が出力に残れば、読むことに当たる。

**解析器が SQL を受け付けることは、Flowtract が検証できることを意味しない**（上の多くは、解析器は受け付け、変換が断る）。また、BigQuery で有効であることも意味しない。
コンパイル済みの SQL が、対象の BigQuery の環境で有効であることは、外部で確認する前提である。

**よくある書き方のうち、いま断るもの。** 断る理由と、直せる場合の直し方。

| 書き方 | 理由 |
|---|---|
| dbt の `partition_by` の `time_ingestion_partitioning: true` | 分割の列がテーブルから外れ、取り込みの時刻の疑似列になる。その書き込みの規則が無い。`time_ingestion_partitioning` を外し、列そのもので分割すれば読める |
| いちばん外側の `SELECT AS STRUCT`・`SELECT AS VALUE` | 結果が、列の並びでなく 1 つの値の表になる。その出力の規則が無い。副問い合わせの `ARRAY(SELECT AS STRUCT …)` は扱う |
| `CRC32C(…)` | 解析器のカタログにこの名前が無い。相手を `CRC32C` とする外部契約を書けば扱う（2 章） |
| `@@project_id` | 解析器がこのシステム変数を知らず、文を受け付けない |
| 版の宣言の無い `FOR SYSTEM_TIME AS OF` | 過去の内容についての情報が無い。過去の版を宣言すれば扱う（3 章） |
| ビューのフックが、ほかのテーブルに書くもの | 書いた後の内容を持つものとして扱うのは、テーブルを作るノードだけである |
| 前後の文が、ほかのノードのテーブルに書くもの、または、ほかのノードが読むテーブルに書くもの | 読む側が見る内容が、書く順序で変わる。テーブルを、それを書くノード 1 つが作るようにする |
| 前後の文が、ノードのものでないテーブルを `CREATE OR REPLACE TABLE` で作り直して、同じノードの文がその後で読み、プロジェクトのほかの要素もそれに書くもの | ほかの要素が同時に動くと、読む行が、書いた行と違いうる。テーブルを、これらのノードの外で 1 度だけ作り、宣言して、行だけを変える |
| 前後の文が `CREATE OR REPLACE TABLE` で作り直すテーブルを、プロジェクトのほかの要素が、違う `PARTITION BY` か `CLUSTER BY` で作り直すもの | BigQuery は、分割やクラスタ化の違うテーブルへの置き換えを拒むので、どちらかが失敗する。句を同じにする |
| 大文字と小文字だけが違う名前で、同じと思われるテーブルに書くもの | BigQuery は既定で区別するので、同じテーブルかどうかが分からない |

`RATIO_TO_REPORT(…)` は、BigQuery の関数ではない（ほかの方言の関数）。

**dbt のシードの列について。** シードを読むには、いつも、スキーマの宣言が要る（無ければ 3）。dbt のマニフェストには、シードの名前、パス、ファイルの識別値、`column_types`、列の説明は載るが、
CSV の見出しの行も、列の数と順序も載らない（dbt-core 1.12.8 の成果物で確かめた）。`column_types` は一部の列だけを書いてもよく、ファイルに無い名前を書いても dbt は何も言わない。そのため、`column_types` が
すべての列を挙げているかどうかは、成果物からは決められない。宣言した型は `column_types` と照合し、食い違えば断る（3）。NULL が無いことや値についての性質は、宣言からは仮定しない。

**パイプ記法について。** パイプ記法のための規則は無い。標準の記法と同じ木になれば、同じ形式モデルになる。例えば `FROM t |> WHERE c |> SELECT 列` への解析器の答えは、標準の記法への答えとバイト単位で同じだった（有限回の観察）。`ORDER BY` のあとに `SELECT`・`EXTEND`・`SET` などを挟んだ `LIMIT` は、その順の先頭の行を取るものとして扱う（公式文書の Order preservation）。`ASSERT` は対応範囲の外。

**式の `WITH` と `IF`。** `WITH(a AS …, 式)` の変数は、列か定数であるか、必ず計算される所で 1 度だけ読まれるなら、その所に式を直接書いたものとして扱う。`IF` や `CASE` の選ばれない側にあれば、中の失敗は起こらない。変数を 2 度以上読むとき、または `IF`、`CASE`、`AND` などの中だけで読むときは、1 行だけを返すサブクエリとして扱う。サブクエリと同じく、選ばれない側に書いても、中で起こりうる失敗は許される結果に含まれる。

**一時的な関数の呼び出し。** `CREATE TEMP FUNCTION` で作った関数の呼び出しは、引数を変数とする `WITH(引数 AS …, 本体)` と同じに扱う。引数には、計算、サブクエリ、ほかの一時的な関数の呼び出しを書ける。本体の中でも、前に作ったほかの一時的な関数を呼べる。本体にサブクエリのある関数と、引数に `ANY TYPE` のある関数は、下の「解析器が展開する関数」で扱う。`SAFE.` を付けた呼び出しは断る（BigQuery も受け付けない）。次も断る。

- 同じ名前の一時的な関数を 2 度作るスクリプト。BigQuery もエラーにした。`f` と `F` のように大文字と小文字だけが違う名前は、BigQuery では別の関数だが、解析器が両方を同時に持てないので、断る。
- `CREATE OR REPLACE TEMP FUNCTION` と `CREATE TEMP FUNCTION IF NOT EXISTS`。`OR REPLACE` は、公式文書の構文にはあるが、BigQuery はエラーにした。
- `abs` や `next_day` のように、解析器が自分の関数として持つ名前の一時的な関数。BigQuery も、自分の組み込み関数と同じ名前はエラーにする。`next_day` のように、BigQuery の文書には無く、解析器だけが持つ名前もあり、それも断る。

呼び出しは本体を書き写したものになる（残る関数でも同じ）。関数が下の関数を 2 度呼ぶ形を重ねると、変換の結果は段ごとに 2 倍になる。正しく置き換えられたことは、呼び出す文ごとに、本体の中の呼び出しについては関数を作る文を読むときに照合し、確かめられなければ断る（4）。置いた本体が、列の番号と、スクリプトの決めたタイムゾーンのほかは、関数の本体と同じであることも、呼び出しごとに照合する。本体の `TIMESTAMP_BUCKET` に起点が無ければ、`SET @@time_zone` の後の呼び出しでは、その時間帯での起点を書き入れたものと照合する。

**JavaScript の一時的な関数。** `CREATE TEMP FUNCTION … LANGUAGE js` のコードは読まない。関数について頼ることを、外部契約（2 章）に書けば、呼び出しを扱う。契約が無ければ断り（4）、書くべき相手の名前を示す。`assess` は「追加の定義が要る」に区分する。

```lean
def clean : GoogleSql.Core.Contract where
  callee := { fn := "temp:my-project.mart.orders:clean", variant := "parameter x\n return x ? x.trim() : null; " }
  form := .scalar [.string] .string
```

- `fn` は、`temp:`、関数を作るノードの名前、`:`、関数の名前である。`variant` には、引数ごとに 1 行 `parameter 名前` を、書いた順に置き、その後に、`AS` の後の文字列の値であるコードを、空白と改行も含めてそのまま続ける（改行は、ファイルが CR LF でも LF）（`r` の付かない文字列では、`\\n` などを読み替えた後の値）。
- **契約が結び付くもの**：ノード、関数の名前、コード、引数の名前と順序、読み込むファイルの場所、引数と結果の型。どれかが変わると、契約は使われなくなり、書き直すまで断る（断るときに、書くべき `variant` を示す）。契約の識別値も変わる。
  コードは引数を名前で読むので、`f(a STRING, b STRING)` を `f(b STRING, a STRING)` に変えれば、コードが同じでも別の関数である。`DETERMINISTIC` と `description` は、コードのすることを変えないので、結び付けない。
  `v0.1.0-dev.6` までの形（`parameter` の行が無い）で書いた契約は、引数のある関数では使われない。書き直す。
- 作成と増分更新でコードが違うなど、同じ関数に違うコードがあるときは、コードごとに契約を書く。`variant` で見分ける。
- `form` の型は、関数が宣言する引数と結果の型にそろえる。
- 同じ引数に同じ結果を返すこと、NULL にならないこと、失敗しないことは、書かなければ使えない。
- `OPTIONS (library = …)` でファイルを読み込む関数では、`variant` の初めに、ファイルごとに 1 行 `library gs://…` を、書いた順に置き、その後に `parameter` の行とコードを続ける。
  例: `variant := "library gs://my-bucket/a.js\nlibrary gs://my-bucket/b.js\nparameter x\n return f(x); "`。ファイルの内容が変わらないことは、外部で確認する前提になる。
- `DETERMINISTIC` と `NOT DETERMINISTIC` は書いてよい。そこからは何も約束しない。同じ引数に同じ結果を返すことは、契約の `same` に書く。
- `library` と `description` のほかの `OPTIONS` を書いた関数と、JavaScript のほかの言語の一時的な関数は断る。コードが `library ` か `parameter ` で始まる関数も断る。

型を書いた引数に渡す定数のうち、BigQuery が受け付けないのに、解析器が受け付けて、変換が渡るものがある。`ARRAY<DATE>` への `['2020-01-01']`、`ARRAY<FLOAT64>` への `[1, 2]`、`BYTES` への `'ab'` である（BigQuery では `No matching signature` のエラーになった）。BigQuery では動かない SQL なので、コンパイル結果が BigQuery で受け付けられるという前提が、これを引き受ける。

**残る関数の呼び出し。** プロジェクトの中で定義する関数の呼び出しも、同じように本体で置き換える。条件は次のとおり。

- 定義が、Dataform の操作（`type: "operations"`）か、dbt の `functions` にある、SQL で書いた、行ごとの値を返す関数である。
- 操作は、`CREATE OR REPLACE FUNCTION` の文だけを送り、関数の名前を `プロジェクト.データセット.名前` で書く。`OR REPLACE` の無いものと `IF NOT EXISTS` は断る（前からある別の定義が残りうる）。本体で、先に作った一時的な関数を呼ぶものも断る（BigQuery が許さない）。SQL の関数の `OPTIONS` は、`description` だけを受け付ける。
- 呼ぶノードが、その操作に依存すると宣言されている（`ref` や `dependencies`、dbt では `function()`）。間にほかのノードがあってもよい。
- 閉包の中で、同じ関数を定義するノードは 1 つだけである。呼び出しは、定義と同じ大文字・小文字で書く。

**解析器が展開する関数。** 引数の型の 1 つでも `ANY TYPE` と書いた SQL の関数と、本体にサブクエリのある SQL の関数は、一時的な関数でも残る関数でも、呼び出しごとに、その場所で本体を読む。呼び出しの代わりに、公式の SQL 解析器が置く式（`WITH(引数 AS …, 本体)`）を使う。引数は、本体が読まなくても計算されうるものとし、その失敗は許される結果に含まれる。引数の値は、呼び出しごとに 1 つである。本体の中の、タイムゾーンの書かれていない定数や関数は、呼び出しの場所の既定のタイムゾーンで読む。本体のサブクエリが読めるのは、`UNNEST` か、本体の `WITH` の名前だけである。解析器の置いた式が BigQuery の計算と同じであることは、証明しておらず、前提の一覧にそう書く。次は断る。

| 断るもの | 代わりの書き方 |
| --- | --- |
| `SAFE.` を付けた呼び出し（BigQuery も受け付けない） | 本体の中の関数に付ける。例: `SAFE_DIVIDE`、`SAFE.PARSE_DATE` |
| 本体のサブクエリがテーブルを読むもの | そのサブクエリを文の側に書き、結果を引数に渡す。残る関数（`プロジェクト.データセット.名前`）なら、契約を書く方法もある |
| 本体でスクリプトの変数を読むもの（BigQuery も受け付けない） | 値を引数で渡す |
| 本体の `WITH` の問い合わせの中で、引数を読むもの | `WITH` の代わりに、`FROM` の中のサブクエリにする |
| 本体の `LIMIT` か `OFFSET` に引数を書いたものと、ヒント（`@{…}`）を付けた呼び出し | 解析器が展開できない。`LIMIT` の代わりに、行の番号の条件にする。ヒントは外す |
| 本体に `WITH RECURSIVE` を書いたもの（呼び出しがあるとき） | 解析器が展開できない。`WITH RECURSIVE` を文の側に書き、結果を引数に渡す |
| 本体でシステム変数（`@@time_zone` など）を読むもの（どの関数でも断る。BigQuery も受け付けない） | 値を引数で渡す |
| スクリプトで先に作った一時的な関数を、後で作る残る関数の本体で呼ぶもの（BigQuery も受け付けない） | 残る関数を呼ぶ |

解析器が展開する残る関数に契約があれば、本体を読まずに契約を使い、そのことを前提の一覧に書く。本体を読めるかは、呼び出しごとに決まるので、定義の所では分からないためである。契約を消すと、読める限り本体を読む。

本体がテーブルを読む関数、JavaScript などほかの言語の関数は、定義の文を読み飛ばすので、呼び出しには契約が要る。**この契約は、関数の名前だけに結び付く**。本体や引数の名前を変えても、前の契約が使われ続けるので、定義を変えたら、契約が成り立つことを確かめ直す（契約についての前提にも書く）。表関数と手続きの契約も同じである。本体がテーブルを読む関数では、呼ぶノードも、そのテーブルに依存すると宣言する（結果がその内容に依存するため。無ければ、契約があっても断る）。引数の型がすべて書かれていて、本体にサブクエリの無い関数に契約もあれば、契約を消すように求めて断る。
dbt では、関数を作るのは `dbt build` で、`dbt run` は作らない。モデルを動かす前に、いまの定義の関数ができていることは、外部で確認する前提である。Dataform でも、動かすアクションを選んで実行するときは、関数を作る操作が、いまの定義で済んでいることを、外部で確認する。`on-run-start` のフックで作る関数は、閉包の外なので、契約が要る。
フックのある dbt の関数に依存するノードは、契約があっても断る（フックの SQL も同じ実行で送られるから）。

**プロジェクトが作る関数、手続き、モデル。** ノードの使う関数、手続き、モデルを、プロジェクトの別の要素（操作、dbt の `functions`、モデルの前後の文など）が作るか、変えるか、消しうるなら、使うノードは、その要素を依存先に宣言する。呼ぶ関数の本体や、読むビューが使うものも、同じである。宣言が無ければ、契約があっても断る（4）。初回には使うものが無く、次の実行では前の実行のものかもしれないためである。ノードより後に動く要素（ノードを待つものと `on-run-end`）が作るときも、同じ理由で断る。`on-run-start` のフックは先に動くので断らず、警告 `object_made_elsewhere` で、それが残すものの確認を求める。名前は、プロジェクトを省いた形も、大文字と小文字の違いも、同じでありうるとして比べる。モデルを作る操作を依存先に宣言すると、`CREATE MODEL` の文をまだ変換できないので、いまは、その理由で断る（4）。モデルを作る操作を別のプロジェクトに分ければ、契約だけで扱える。

実行時に作る文、手続きの呼び出し、プログラムのように、することが文字列からは分からない要素が、ノードの依存先に無いときは、警告 `object_perhaps_made_elsewhere` で、要素の名前と、ノードの使うものとテーブルを知らせる。それらを変えないことを、外部で確認する。

ノードより先に動くが、依存先に無い要素（`on-run-start` のフックや、アサーションを通してだけ待つ操作）が、使うものを作るか、変えるか、消しうるときは、断らず、警告 `object_made_elsewhere` で、使うものと要素の名前を知らせる。それが残すものが、契約の述べるとおりであることを、外部で確認する。

読むか作るテーブルを、待つと宣言していない要素が書きうるときは、断らず、警告 `table_written_elsewhere` で、テーブルと要素の名前を知らせる。入力テーブルについて仮定するのは、仕様に書いた前提だけなので、どちらが先に動いても、初回も含めて、その前提が成り立つことを確認する。または、依存先に宣言して、合わせて検証する。大文字と小文字だけが違う名前のテーブルを別のノードが作るときは、警告 `table_name_differs_in_case` で、データセットが両者を区別すること（`is_case_insensitive` でないこと）の確認を求める。プロジェクトの文がデータセットを `is_case_insensitive` を付けて作るなら、断る（4）。

**スクリプトの変数。** 変数を読む式は、1 行だけのテーブルを読む式に書き直す。文ごとに、書き直しが正しいことを確かめ、確かめられない文は断る（4）。いま分かっているのは、FLOAT64 か INTERVAL を含む `GROUP BY` のキーがあり、キーか集約の式が変数を 2 つ以上読む文と、式の `WITH` の名前にスクリプトの変数をそのまま付け、それを 2 度以上読む文（`WITH(a AS v, a + a)`）である。前者は、先に別の `SELECT` で計算した列を使えば、扱える。後者は、変数 `v` を直接書けば、扱える。

FLOAT64 の値を持つ変数（STRUCT のフィールドや配列の要素に持つものも）と、STRUCT の中に配列を持つ変数は断る（4）。手続きの引数、`INTO` の変数、`FOR` の行も同じである。モデルでは、0 の符号か、NULL の配列が失われるためである。BigQuery の変数は `-0.0` の符号を残し、`IEEE_DIVIDE(1, x)` や文字列への変換の結果が変わる。NUMERIC の変数か、一時テーブルを使う。

変数や引数に入れる値は、変数の型か、そこへ BigQuery が暗黙に変換する型でなければ断る（INT64 から NUMERIC はよい。`SET a = '5'` や `SET a = 1.6` は、INT64 の変数には BigQuery でもエラーになる）。
型を書かない定数は、変数の型に合わせる。文字列は `DATE`・`DATETIME`・`TIME`・`TIMESTAMP` に、小数は `NUMERIC`・`BIGNUMERIC` に、`[]` はどの配列にも、`STRUCT` はフィールドの順に入れられる。`STRUCT(v, 1)` や `SET (a, b) = (a + 1, '2024-01-01')` のように、フィールドを並べて書いた STRUCT は、名前によらず、フィールドごとに同じ決まりで入れられる。型を書かずに宣言した変数（`DECLARE n DEFAULT 1`）でも同じである。`(SELECT STRUCT(v, 'x') FROM …)` や `(SELECT AS STRUCT …)` のような、計算した STRUCT も、名前によらず、フィールドの順に入れられる。ただし、どのフィールドの型も、変数のフィールドの型と同じでなければ断る（INT64 を NUMERIC のフィールドに入れることもできない。`CAST` を書く）。STRUCT の配列と、`EXECUTE IMMEDIATE … INTO` の値も同じ。式の結果（`1.5 + 1`、`CONCAT(…)`）、空でない配列、文字列の変数には、この変換は無い。`CAST` を書く。
`DECLARE` は、スクリプトの始めか、`BEGIN … END` の始めにだけ書ける。ほかの文の後ろ、分岐や繰り返しの直下にあれば、BigQuery と同じように断る（4）。
手続きの引数に渡す値も同じ。断られた値は、`DATE '2020-01-01'`、`NUMERIC '1.6'`、`ARRAY<STRING>[]`、`STRUCT(1 AS a)` のように、型の分かる形で書けば扱える。
ブロックか手続きが終わると、その中で宣言した変数は見えない。終わった変数を読む文は、条件によって実行されないときも断る。

**文字列の実行、手続き、トランザクション。** スクリプトの文では、次のものも扱う。

- `EXECUTE IMMEDIATE`。文字列が、文字列の定数、値の分かっている変数、`||`、`CONCAT`、整数の `+` と `-`、`CAST(… AS STRING)`、`REPLACE`、`(SELECT …)`（テーブルを読まず、列が 1 つ）、`%s`・`%d`・`%03d` だけの `FORMAT` から作られるとき。`%T` と、`DATE`・`NUMERIC`・`BOOL` の変数は読まない。文字列の値は、`ASSERT` として
  正常実行の証明の対象にもなる。値の分かっている変数とは、`STRING` か `INT64` で、値が、`DECLARE … DEFAULT`、`SET`（`SET (a, b) = (…, …)` も）、テーブルを読まない `EXECUTE IMMEDIATE 'SELECT …' … INTO`、
  手続きの `OUT` か `INOUT` の引数から、スクリプトだけで計算できるもの。繰り返しの中の `SET i = i + 1` も含む。条件をスクリプトだけから計算できる `IF`（整数の比較、文字列の `=` と `<>`、`NOT`、`AND`、`OR`）の中の代入も含む。テーブルの行、データで決まる条件の中の代入、ほかの関数で決まる値と、型を書かずに宣言した変数（`DEFAULT` が文字列か整数の定数のものを除く）の値は、分からない。文字列にそのような変数があれば、その名前を挙げて断る（4）。
  `USING` と `INTO` も扱う。`USING` の値は、すべて `?` で受けるか、すべて `@名前` で受ける（混ぜれば断る）。`SELECT ?` のように、パラメーターだけの列には名前が無い。テーブルを作る文では、`SELECT ? AS n` と書く。
  `LIMIT` と `OFFSET` の後のパラメーターは、値が、同じ仕方で計算できる 0 以上の整数のときに扱う（`USING n, n + 1` もよい）。`LIMIT` か `OFFSET` の後に変数や式を直接書いた文は、BigQuery もエラーにするので、断る。
  条件によって実行されたりされなかったりする所では、文字列が、そこに直接書ける文のときに扱う。2 つ以上の変数への `INTO` は、そこでは断る。1 つずつに分ける。
- 同じスクリプトの前の方で、`CREATE OR REPLACE PROCEDURE` が作った手続きの `CALL`。本体から見えるのは、引数と、本体の中で宣言した変数だけ。本体の `SET` がスクリプトの変数に値を入れていれば断る。引数と本体の変数には、スクリプトの変数と同じ名前を使える。本体では、引数か本体の変数を指し、呼び出しの後、スクリプトの変数は元の値のままである。呼び出されない手続きの本体は読まず、そのことを、外で確かめることとして示す。`mart.p` と `my-project.mart.p` のように、同じ手続きを指しうる別の書き方で作った手続きが前にあれば断る。
  `CREATE OR REPLACE TEMP PROCEDURE p` のように、一時的な手続きの名前にデータセットが無ければ、BigQuery と同じように断る（4）。
  本体が、本体の外で作る一時テーブルか一時関数、または、後で作る手続きを使っていれば断る（4）。BigQuery は、手続きを作るときに本体を確かめ、これをエラーにする。引数の後に `OPTIONS (strict_mode = false)` を書けば、本体は確かめられず、扱える。
  本体の `RETURN` は、その手続きだけを終わらせ、本体で最後に実行される文なら書ける。本体の中で作る一時関数も断る。
- `BEGIN TRANSACTION` と、`COMMIT TRANSACTION` か `ROLLBACK TRANSACTION`。`ROLLBACK` は、`BEGIN` からそこまでの文が書いたテーブルの行を、`BEGIN` の時のものに戻す。その間に、テーブルを作るか消す文か、変数の値を変える文があれば断る。`OUT` か `INOUT` の引数がある手続きの呼び出しも、その間にあれば断る。書いたテーブルに、値を扱えない型の列があるときも断る。間に書けるのは、問い合わせ、行を変える文、変数の文、一時テーブルの作成と削除だけ。
  トランザクションの中では、`CURRENT_TIMESTAMP`・`CURRENT_DATE`・`CURRENT_TIME` は `BEGIN` の時点、`CURRENT_DATETIME` は文の始まりの時点を使う。1 つのトランザクションで両方を使うと断る。
- それ以外の手続きの `CALL` と、計算できない文字列の `EXECUTE IMMEDIATE` は、その**効果のすべて**を契約で宣言したときだけ扱う（`docs/external-contracts.md` 2.1 節）。テーブルの行だけを変えるなら `gives := .table`、テーブルを作るか作り直すなら `gives := .newTable` と書く。前者では、テーブルの列、`NOT NULL`、長さ、既定の値、分割などは、前のまま残る。
  宣言が無ければ、欠けている契約として断る（4）。

**スクリプトの `IF` と `CASE`。** 条件しだいで実行されたりされなかったりする分岐には、`SET`（`SET (a, b) = …` も）、`INSERT`、`UPDATE`、`MERGE`、`DELETE`、`TRUNCATE`、`ASSERT`、`RAISE`、結果を使わない `SELECT`、`GRANT` のように行も列も変えない文、分岐の中の `BEGIN … END` の始めの `DECLARE`、入れ子の `IF` と `CASE` を書ける。
値、条件、`IF EXISTS (…)` の中には、サブクエリも、契約が答える関数の呼び出しも書ける。例: `IF n > 1 THEN SET x = (SELECT MAX(id) FROM t); END IF`。
分岐を通らなければ、中の文はどの部分も計算されない。サブクエリはどの行も読まず、失敗も起こらず、変数の値とテーブルの行は変わらない。条件が NULL のときも、`ELSE` の側だけを通る。条件の計算が失敗すれば、実行が失敗する。
`EXECUTE IMMEDIATE` も、文字列を計算でき、それがこれらの文なら書ける。変数 1 つへの `INTO` もよい。
だから、`IF n > 0 THEN INSERT … SELECT DIV(k, n) …; END IF` のように、`IF` でエラーを防ぐ書き方のままで、正常実行を証明できる。
`ASSERT`、条件の下の `RAISE`、繰り返しの条件は、条件を**計算し終えた値**で決まる。`ASSERT (SELECT COUNT(*) FROM t WHERE x > 100) = 0` は、`WHERE` が落とす行しか無いテーブルでは失敗しない。答えでは、条件の値を持つノードと、それが TRUE でなければ失敗するノード（名前の終わりが `#check`）の 2 つになる。条件の計算そのものの失敗は、前のノードの失敗である。
答えでは、分岐の中の文に `condition` が付く（`runsOnlyIfTrue`: 条件の値を持つテーブル、`otherwiseKeeps`: 実行しないときに残る、文の直前の内容）。どの条件のことかは、ノードの `conditions` が、スクリプトの中の番号で述べる。
`CREATE`、`DROP`、テーブルの列・既定の値・`NOT NULL`・長さを変える `ALTER TABLE`（どれも、`EXECUTE IMMEDIATE` の文字列に書いても同じ。後の文の意味が、通った道で変わるため）、計算できない文字列の `EXECUTE IMMEDIATE`、契約で扱う `CALL`、`SET @@time_zone` などは断る（4）。

Flowtract は、分岐のために自分で書いた文を、読み取りのたびにスクリプトの分岐と比べて確かめる。確かめられないスクリプトは、終了コード 4 で断り、確認が止まった文か条件と、その場所を理由に書く。
避け方は 2 つある。何か所かで宣言している変数なら、別の名前にする。それ以外なら、その文を分岐の外に出し、条件を文の中（`WHERE` か、式の `IF`）に書く。
同じ名前の変数を、分岐ごとに違う型で宣言してもよい（2 つの `FOR r` など）。このとき、答えと反例では、2 つ目の型の変数に `r~1` のような名前が付く。
条件の下の `SET @@time_zone` も断る。`SET @@time_zone = IF(条件, 'Asia/Tokyo', @@time_zone)` のように、分岐の外の 1 つの `SET` にして、選択を値の中に書く。

**一方の分岐が必ず `RAISE` に行き着く** `IF` では、この制限が無い。正常に終わる実行では、もう一方の分岐だけが実行されるので、そちらには、`IF` の外と同じ文を書ける。条件がその分岐を選ぶことは、正常実行の証明の対象になる。

```sql
IF (SELECT COUNT(*) FROM `my-project.raw.orders`) = 0 THEN
  RAISE USING MESSAGE = 'no orders';
ELSE
  INSERT INTO `my-project.mart.orders` SELECT * FROM `my-project.raw.orders`;   -- 書ける
END IF;
```

分岐の中の文を `INSERT … SELECT … WHERE 条件` に書き換えると、同じにはならない。`WHERE` が落とす行の上のエラーは、起こりうるものとして扱う。

**変更した行の数。** `@@row_count` は断る（4）。BigQuery では正しい SQL だが、その意味がまだ無い。数は、行を変える文の前に、同じ条件で数えられる。

```sql
SET n = (SELECT COUNT(*) FROM `my-project.mart.orders` WHERE status = 'void');
DELETE FROM `my-project.mart.orders` WHERE status = 'void';
```

`INSERT` なら `INSERT` の問い合わせの行を、`UPDATE` なら `WHERE` に当てはまる行を数える。`RAND()` のように、計算のたびに値が変わりうるものが条件か問い合わせに在ると、2 つの数が同じとは限らない。

**スクリプトの繰り返し。** 回数がスクリプトに書かれている繰り返しを扱う。1 回ごとに文を並べて書くので、中にはどの文も書ける。

- `FOR x IN (SELECT … FROM UNNEST([…]) AS a) DO`。要素は、同じ種類の定数（文字列、整数、小数、真偽値、日付と時刻）と NULL か、それを項目に持つ、名前の付いた STRUCT（`ARRAY<STRUCT<a INT64, b STRING>>[(1, 'x'), …]` のように、名前を型に書いてもよい）。`[0.5]` の要素は FLOAT64 になり、FLOAT64 の変数は断る（4）。NUMERIC なら、`ARRAY<NUMERIC>[0.5, 1.5]` のように、配列に型を書く。`[NUMERIC '0.5']` とも書ける。要素の全体が NULL の STRUCT は断る（4）。`UNNEST(GENERATE_ARRAY(1, 12)) AS a` も書ける。引数は整数の定数だけで、変数と小数は使えない（小数の刻みは、`ARRAY<NUMERIC>[0, 0.5, 1]` のように並べて書く）。`GENERATE_DATE_ARRAY` は断る（4）。日付は、`[DATE '2026-12-01', DATE '2026-12-02']` のように並べて書く。`SELECT` には `*` か列の名前だけを書く。`WITH OFFSET AS o` は、`ORDER BY o`（昇順）と一緒に書く。このとき `o` そのものは選べず、`SELECT *` も書けない。`WHERE`、ほかの `ORDER BY`、`TABLESAMPLE`、`PIVOT` などは書けない。
  配列に要素が無ければ（`GENERATE_ARRAY(3, 1)`、`ARRAY<INT64>[]`）、1 回も繰り返さない。中の文は実行されないので、読まない（そのことを、答えの前提に挙げる）。`WHILE` と、条件が先に成り立つ `LOOP` が 1 回も実行しない文を持つときは断る（4）。
- `WHILE`、`REPEAT`、それに、直下に `IF 条件 THEN BREAK; END IF;` が 1 つだけある `LOOP`。条件は整数の比較で、回数が、`DECLARE` と `SET` の書く整数から計算できるもの。どの値も、数か変数、その符号を変えたもの、その 2 つの和か差で書く（`k * 2`、`a + b + 1`、括弧、サブクエリ、`LENGTH(x)` などの関数と、日付や小数の比較は断る）。`SET (a, b) = (a + b, b + 1)` のように、いくつかの変数を 1 度に変えてもよい。
  条件は毎回確かめるので、検証の成立は計算した回数に依らない。回数が違えば、正常な実行を証明できない。

並べて書いた文と条件は、合わせて 500 まで。次のものは断る（4）: 回数がデータで決まる繰り返し、表やサブクエリを読む `FOR`、上のほかの `BREAK`、`CONTINUE`、ラベル、繰り返しの中の `RETURN`、
エラーを受けた後に成功して終わりうる `EXCEPTION WHEN ERROR`。`CONTINUE` は、残りの文を `ELSE` に入れれば書かずに済む。

**既定の値、ALTER TABLE、LIKE・COPY・CLONE。** スクリプトの文では、次のものも扱う。

- 列の制限（`NOT NULL`、長さ、桁数。配列の要素と STRUCT の項目の制限も）の検査。文が**書く行**だけについて検査し、`WHERE`、結合、`HAVING`、`QUALIFY`、`LIMIT` が落とす行と、`MERGE` や `UPDATE` の句が当てはまらない行については検査しない。
  `SELECT … WHERE order_id IS NOT NULL` が書く `NOT NULL` の列（dbt の、契約を強制したモデルなど）では、入力についての前提は要らない。問い合わせに書いた `CAST` などの式は別で、条件が落とす行の上でも計算されうる。
  問い合わせの行の列が変換に分からないときは、検査も、落とす行の上で起こりうるものとして扱う。
  桁数と、要素や項目の制限については、`INSERT` や `MERGE` の値を文の中で計算するとき（`VALUES (id, amount * 2)` など。列や定数をそのまま書くときは別）も、値を読む問い合わせが落とす行の上で起こりうるものとして扱う。計算をソースの問い合わせに書けば、そうならない。
- 列の `DEFAULT`。`INSERT` が書かない列と、`DEFAULT` と書いた値には、テーブルを作る文か `ALTER` が決めた既定の値が入る。書けるのは、公式文書が挙げる形だけで、定数、`CURRENT_DATE`、`CURRENT_DATETIME`、`CURRENT_TIME`、`CURRENT_TIMESTAMP`、`GENERATE_UUID`、`RAND`、`SESSION_USER`、`ST_GEOGPOINT` と、それらの STRUCT と配列である。
  ほかの式（`1 + 2`、`CONCAT(…)` など）と、NULL の配列、NULL の要素を持つ配列は、BigQuery が受け付けないので断る（4）。関数の値に書ける `CAST` は、DATE から DATETIME への変換だけである。ユーザー定義関数も書けない。定数のキャストは定数として扱う。
  既定の値が列の長さ、桁数、`NOT NULL`（列の中の欄と要素のものも）に合わなければ、行を書かなくても、それを決める `CREATE TABLE` や `SET DEFAULT` が失敗する。そこで、その値の計算も実行の一部とし、失敗しないことが証明の目標に入る。
  `GENERATE_UUID()` のように値の分からない既定の値では、ありうるどの値も合うことが要る（BigQuery は `STRING(3)` の列の `GENERATE_UUID()` を宣言のときには受け付けたので、これは BigQuery より厳しい）。桁数のある列の既定の値は、書いた値を、列の丸め方で 1 回だけ丸める。
  この計算は、スクリプトの文 1 つとして数える。そこで、後の文が作るテーブルの途中の状態の番号（`x@1` など）が、その分だけ大きくなる。長さも桁数も `NOT NULL` も無い列の、数、文字列、日時などの定数と、引数の無い上の関数（`SESSION_USER` を除く）は、失敗しないと分かるので計算せず、数えない。
  既定の値の `CURRENT_TIMESTAMP()` など、現在の時刻は、行を書く時に計算される。そこで、NULL ではないその型の値とだけ分かるものとし、同じ文の `CURRENT_TIMESTAMP()` と等しいとはしない。
  実行の前からあるテーブルでは、既定の値が作成の文のとおりであることが、外部で確認する前提になる。更新が既定の値を作成と違うものに変えるノードは断る（4）。
- 1 つの `ALTER` に並べてよいのは、`RENAME COLUMN` だけ、`ADD COLUMN` と `DROP COLUMN` と `SET DATA TYPE` だけ、`ALTER COLUMN` の `SET OPTIONS` と `DROP NOT NULL` と `SET DEFAULT` と `DROP DEFAULT` だけ、主キーと外部キーの宣言を加える操作と消す操作だけのどれかである。
  ほかの組み合わせは、BigQuery が受け付けないか、受け付けると分からないので断る（4）。テーブルの `SET OPTIONS` も、1 つだけを、ほかの操作と並べずに書く。同じ列への同じ操作を 2 度書いた文と、同じ列の `SET DEFAULT` と `DROP DEFAULT` を並べた文も断る。操作は書かれた順に見るので、`DROP NOT NULL` の後の `SET DEFAULT NULL` は扱い、逆の順では、既定の値が `NOT NULL` に合わない。
- `CREATE OR REPLACE TABLE` で、スクリプトがそれまでに作ったテーブルを、分割やクラスタ化の違うテーブルに置き換える文は断る（4）。BigQuery は、分割かクラスタ化が違う置き換えを拒む（付ける、外す、クラスタ化の列だけを変える、も同じ）。同じ分割を別の書き方で書いた文と、分割の無いテーブルを分割のあるテーブルの `COPY` で置き換える文は、BigQuery は受け付けるが、断る。テーブルの名前は、大文字と小文字を区別せずに比べる。先に `DROP TABLE` を書く。
  1 回の実行が残すテーブルの分割かクラスタ化が、どれかのノードの、`DROP TABLE` を先に書いていない `CREATE OR REPLACE TABLE` の求めるものと違うときも断る（4）。次の実行の、その文が失敗するからである。例外は、テーブルを作るノードの前後の文が `CREATE TABLE IF NOT EXISTS` を送るだけのテーブルで、そのノードが見つけたテーブルをそのままにするときである。置き換える側のノードの前後の文について、見つかるテーブルの分割とクラスタ化が、置き換える文のとおりであることを、外部で確認する前提に載せる。
  残すノードと置き換えるノードが別でも比べる。dbt は、分割の違う自分のテーブルを作る前に消すが、フックはその前に走る。そこで、テーブルを作る文の前に何も送らないモデルの、その文だけを、比べない。
  ノードの設定が宣言する分割とクラスタ化は、ツールの作成の文に書かれたものとして、同じように比べる。前後の文（フック）がそのノードのテーブルを作り直すなら、設定と同じ `PARTITION BY` と `CLUSTER BY` を書く。
  `PARTITION BY` に変数か現在の時刻を書くと、実行ごとに違う分割になりうるので、同じ文でも同じ分割とはしない。定数を書くか、先に `DROP TABLE IF EXISTS` を書く。
  `CREATE OR REPLACE TABLE … CLONE` は、分割の違うテーブルも置き換えられるので、比べない。`partition_expiration_days` と `require_partition_filter` の違いも断らない。分割の無いテーブルを `require_partition_filter` を付けて作る文と、日付か時刻で分割しないテーブルに `partition_expiration_days` を付ける文は断る（4）。BigQuery がそれを拒む。設定に書いたときも同じである。
  1 つの `OPTIONS` に同じ設定を 2 度書いた文は断る（4）。設定の名前の大文字と小文字は区別しない。
  期限の NULL は、`CREATE TABLE` では分割の無いテーブルにも書けるが、`ALTER TABLE … SET OPTIONS` では、分割の無いテーブルなら断る（4）。BigQuery の振る舞いに合わせている。
  `LIKE` や `COPY` で分割を引き継ぐなら、元のテーブルが分割されていることを変換が調べ、元がパイプラインの外にあるときは、それが外部で確認する前提になる。後の `ALTER TABLE` が分割の期限を設定するときも同じである。dbt の seed は分割されないので、断る。`CREATE TABLE … COPY` と
  `CREATE TABLE … CLONE` に `PARTITION BY` か `CLUSTER BY` を書いた文も断る（4）。新しいテーブルは、元のテーブルのものを引き継ぐ。
  分割かクラスタ化に使われた列を `ALTER TABLE` で消す文と名前を変える文、分割に使われた列を別の型にする文も断る（4）。クラスタ化の列を別の型にする文は受け付ける。`LIKE`、`COPY`、`CLONE` で引き継いだ分割とクラスタ化でも、元のテーブルをパイプラインのノードが作るなら、引き継ぎを何度重ねていても、同じである。片方だけを書いた `LIKE` では、書いた方についても、元のテーブルの列を消せず、名前も変えられない（BigQuery より厳しい）。
  最初の実行の前からあるテーブルについては、分割とクラスタ化が同じであることが、外部で確認する前提になる。
- `LIKE`、`COPY`、`CLONE` の文に書いた `default_rounding_mode` は、後から加える列にだけ効き、そこでは元のテーブルの設定に優先する。引き継いだ列と、その中の項目と要素の丸め方は、元のテーブルのままである。`CLONE` でそうなることは公式の文書に無く、実際の BigQuery での有限回の観測による。
  Dataform のノードの `additionalOptions` に書いた `default_rounding_mode` は、ツールの作成の文に書かれたものとして扱い、後から加える列の丸め方になる。増分テーブルでは、前からあるテーブルの既定の丸め方がそれと同じことが、外部で確認する前提になる。ほかのノードが、そのテーブルを `LIKE`、`COPY`、`CLONE` の元にするときは断る（文が `default_rounding_mode` を自分で書けば受け付ける）。実行の間に、`OPTIONS` に同じ `default_rounding_mode` を書かずにテーブルを作り直す文があれば断る（4）。
- `GRANT` と `ALTER` が、対象を、プロジェクトの作るものと違う種類で呼ぶなら断る（4）。たとえば、テーブルのノードへの `ALTER VIEW` と、ビューのノードへの `ALTER TABLE … ALTER COLUMN … SET DEFAULT`（列とキーを変える文は、テーブルにだけ使え、BigQuery は実行のたびに断る。`IF EXISTS` を書いても同じ）である。種類が分からない対象では、種類が合うことが前提になる。対象の名前は `project.dataset.name` の形で書く。プロジェクトを省いた名前は、プロジェクトの作るものと比べられないので断る（4）。`DROP TABLE` でも同じである。
- `ALTER TABLE IF EXISTS …` に、`ADD COLUMN`、`DROP COLUMN`、`RENAME COLUMN`、`SET DATA TYPE` か、主キー・外部キーを加える操作・消す操作を書いた文は断る（4）。BigQuery が、テーブルが在っても無くても拒む（有限回の観測。外部キーを加える操作とキーを消す操作は試しておらず、主キーを加える操作と同じとみなす）。`DROP NOT NULL`、`SET DEFAULT`、`DROP DEFAULT`、`SET OPTIONS` には書ける。列につける `IF EXISTS`・`IF NOT EXISTS` も書ける
- `ALTER TABLE` の `ADD COLUMN`、`DROP COLUMN`、`RENAME COLUMN`、`ALTER COLUMN` の `DROP NOT NULL`・`SET DEFAULT`・`DROP DEFAULT`・`SET DATA TYPE`
  （INT64 から NUMERIC・BIGNUMERIC・FLOAT64、NUMERIC から BIGNUMERIC・FLOAT64、文字列とバイト列の長さを長くするか外すこと）。文が成功することは、外部で確認する前提になる。
  増分更新が列を変えるときは、同じ変更を作成にも書く。更新の後の列は、作成の後の列と同じでなければならない。
- `NUMERIC(P, S)`・`BIGNUMERIC(P, S)` の列（強制される dbt の契約が書くものを含む）。書く値は小数点以下 S 桁に丸められ、P 桁に収まらなければ文は失敗する。丸め方は、列の `OPTIONS(rounding_mode = …)`、
  テーブルの `OPTIONS(default_rounding_mode = …)` の順に、書かれたものに従う。どちらにも書かれていない列だけ、テーブルとデータセットの既定の丸め方が `ROUND_HALF_EVEN` でないことが、外部で確認する前提になる。桁数のある列に既定の値が入るときも、同じに丸める。桁数を変える `ALTER` は断る（4）。
- 配列の要素と STRUCT の項目に書いた長さ、桁数、`NOT NULL`（`ARRAY<STRUCT<x STRING(2), y NUMERIC(5, 2) NOT NULL>>` など）。列に値を書くときに、要素ごと、項目ごとに当てはめ、合わなければ文は失敗する。STRUCT そのものが NULL なら、その項目の `NOT NULL` には反しない。
  項目の `OPTIONS` に書けるのは、数の `rounding_mode` と `description` である。どちらの丸め方も書かれていない所は、列と同じく、外部で確認する前提になる。テーブルに書いた `default_rounding_mode` は、項目と配列の要素にも効く。要素に効くことは公式の文書に無く、実際の BigQuery での有限回の観測による。`ALTER COLUMN … SET DATA TYPE` では、変更の前か後の型の中に制限があれば断る（4）。
- 入力テーブルの宣言には、パーティションの条件を求める設定（`require_partition_filter`）を書く所が無い。そのため、ノードの文のうち入力テーブルを読むところと、入力テーブルの行を変える UPDATE、DELETE、MERGE のどれもが、この要求を満たすと分かる条件を持つときのほかは、そのテーブルがこの設定を持たないことが、外部で確認する前提になる。前提はノードごとに 1 つで、テーブルを並べる。
  満たすと分かるのは、`WHERE`（`MERGE` では `ON` と、`WHEN NOT MATCHED BY SOURCE` の句の条件。`JOIN` の `ON` は数えない）の `AND` でつないだ条件が、DATE、DATETIME、TIMESTAMP の列を、実行の前に決まっている値と比べるときで、文やその中の読むところが複数あれば、どこでも同じ列を絞っているときである。宣言に分割の期限の列があれば、その列に限り、取り込みの時刻の疑似列（`_PARTITIONTIME`、`_PARTITIONDATE`）があれば、疑似列に限る。2 つの疑似列は同じ分割を表すので、どちらで絞ってもよい（期限の宣言が一方だけを挙げていても）。決まっている値とは、定数、スクリプトの変数、`CURRENT_DATE()` や `CURRENT_TIMESTAMP()` などの現在の時刻と、それらからの日付や時刻、整数、文字列の簡単な計算（`DATE_SUB(CURRENT_DATE(), INTERVAL 3 DAY)`、`CURRENT_TIMESTAMP() - INTERVAL 1 DAY` など）である。使える関数の一覧は、`formal/Flowtract/GoogleSql/Tree/Pruned.lean` の `settledFns` にある。`RAND()` を含む式とサブクエリの値は、BigQuery が拒む。スクリプトが行を変えた後の読み取り、作り直す前の読み取り、`FOR SYSTEM_TIME` の読み取りも数える。
  列は、そのまま比べるか、次の形で比べる。DATE の列の `DATE_TRUNC(列, 単位)`、`DATE_ADD` と `DATE_SUB`（`DAY`・`WEEK`・`MONTH`・`QUARTER`・`YEAR`）、`DATE_DIFF`（列が先頭なら `DAY`・`WEEK`・`WEEK(MONDAY)`・`ISOWEEK`・`MONTH`・`QUARTER`・`YEAR`・`ISOYEAR`、列が 2 番目なら `DAY`・`MONTH`）、`EXTRACT(YEAR FROM 列)`。TIMESTAMP の列の `TIMESTAMP_TRUNC(列, 単位)`（どの単位でも）、`TIMESTAMP_TRUNC(列, 単位, 時間帯)`（`DAY`・`MONTH`・`YEAR`）、`DATE_TRUNC(列, 単位)`（`HOUR`・`DAY`・`MONTH`）、`DATE(列)`、`DATE(列, 時間帯)`、`CAST(列 AS DATE)`、`TIMESTAMP_ADD`（`DAY`・`HOUR`・`MINUTE`・`SECOND`・`MICROSECOND`）、`TIMESTAMP_SUB`（`DAY`・`HOUR`・`MINUTE`・`SECOND`）、`TIMESTAMP_DIFF`（列が先頭なら `DAY` かそれより短い単位、列が 2 番目なら `DAY`・`HOUR`）、`EXTRACT(DATE FROM 列)`（時間帯を付けてもよい）、`EXTRACT(YEAR FROM 列)`、`FORMAT_TIMESTAMP` の書式 `%F`・`%Y-%m-%d`・`%Y%m%d`。DATETIME の列の `DATE(列)`、`EXTRACT(YEAR FROM 列)`、`DATETIME_DIFF`（列が先頭なら `YEAR`・`MONTH`・`WEEK`・`DAY`・`HOUR`・`MINUTE`・`SECOND`、列が 2 番目なら `DAY`）。一覧と根拠は、同じファイルの `columnForms` にある。これらは、`IN UNNEST(配列)` でも比べられる。DATETIME の列の `CAST(列 AS DATE)` と `DATETIME_TRUNC(列, 単位)`、TIMESTAMP の列の `SAFE_CAST(列 AS DATE)` と `SAFE.DATE(列)`、`RANGE_BUCKET(列, …)` は、BigQuery が絞り込みと認めずに拒むことを観察したので、前提が残る。`SAFE.` の付いたほかの関数で列を変えるものも、前提を残す。DATETIME の列は `DATE(列)` で絞る。
  列そのものについての `列 IS NULL`、`列 IS NOT NULL`、`列 != 値`、`列 NOT IN (値, …)` も数える。`OR` でつないだ条件は、どの側も、同じ列だけについての、ここに挙げた条件（`AND` でつないだものでもよい）であるときに限って数える。dbt が `MERGE` に書き加える `(列 is null or 列 is not null)` もこれに当たる。1 つの側でもほかの列の条件を含めば、BigQuery が拒むので、数えない。
  認めるのは、BigQuery が受け付けることを、2026-12-26 から 28 日に 1 度は観察した形だけである（有限の確認で、証明ではない。記録は `research/googlesql-full/bigquery-d20`）。公式文書は、列の関数の多くを、読むパーティションを減らせる形として挙げるが、それが `require_partition_filter` の要求を満たすとは書いていない。実際に、`EXTRACT(YEAR FROM 列 AT TIME ZONE …)` と、時間帯を付けた `FORMAT_TIMESTAMP` と `TIMESTAMP_TRUNC(列, HOUR, 時間帯)` は、BigQuery が拒んだ。`IS NOT DISTINCT FROM`、`FORMAT_DATE`、`FORMAT_DATETIME`、`DATETIME(列, 時間帯)`、列の文字列への型変換も拒んだ。これらでは前提が残るので、列をそのまま、定数か範囲と比べる条件に書き直すとよい。試していない関数、単位、引数の順でも、前提が残る。認めた形どうしの組み合わせ（列の形と比較、比べる値、列の型、`OR` の両側、条件を書く場所）は、組ごとに試していないものも、絞っているとみなす。
  `MERGE` では、`ON` の条件が絞っていて、ソースの行がどれもテーブルから来れば足りる。定数の行をソースにして `INSERT` の句を持つ `MERGE` を、BigQuery が拒むことを観察した。`INSERT` の無いものは試していないので、安全な側に倒し、ほかのソースでは、句と条件がどれでも前提が残る。`WHEN NOT MATCHED BY SOURCE` の句には、その句の条件にも絞り込みが要る。そこでは、`IS NULL`、`IS NOT NULL`、その 2 つの `OR` を BigQuery が拒んだので、`ON FALSE` のときのほかは、これらと、そこでは試していない `NOT IN` を部分に含む条件を数えない。`INSERT` の句と `WHEN NOT MATCHED BY SOURCE` の句の両方がある `MERGE` は、絞り込みをどこに書いても BigQuery が拒んだので、`ON FALSE` のときのほかは、前提が残る。`WHEN NOT MATCHED` の `INSERT` があるときは、`ON` が読むソースの列も、どれもテーブルから来て、`ON` の `AND` でつないだ条件に、変えるテーブルの列とソースの列が等しいというもの（`t.k = s.k`。計算や型の変換を挟まない）があることも要る。`ON` が読むソースの列に数えるのは、テーブルの列をそのまま渡すものと、それを NULL でない定数と `COALESCE`、`+`、`*`、型の変換、`MAX` で合わせたものである。ほかの計算では前提が残る。`IF(FALSE, u.k, 1)` のように定数になる計算を、BigQuery が先に定数に直し、絞り込みが無いとして断ることを観察したからである。認めるソースは、テーブル、テーブルどうしの結合と、それらに `WHERE`、列の計算、`GROUP BY`、`DISTINCT`、窓関数（`ROW_NUMBER` と `QUALIFY` による重複の除去など）、`UNION ALL`、`ORDER BY`、`LIMIT`、`WITH` を使ったものである。ソースがパイプラインのビューを読むなら、そのビューの問い合わせに、同じことを求める。宣言した入力がビューかどうかは、宣言に書く所が無いので分からず、テーブルとして扱う。そのビューが定数の行を返すなら、絞り込みを要求されても、前提は出ない。`INFORMATION_SCHEMA` のビューをソースにすると、前提が残る。定数や `UNNEST` が行を作るソース（テーブルと結合したものも）、`UNION DISTINCT`、`PIVOT` などのソースでは、前提が残る。`ON FALSE` なら、ソースがテーブルを読んでいれば、`INSERT` には条件が要らない。ソースの列との比較（`t.d = s.d`）は、絞り込みに数えない。これらの形を BigQuery が受け付けることと拒むことは、2026-12-26 と 28 日に観察した（有限の確認で、証明ではない）。
  宣言に分割の期限の列も疑似列も無ければ、絞られた列が分割の列かどうかは、宣言から分からない。`cancelled_on IS NULL` のような業務の条件も、絞り込みに見える。そのため、日付か時刻の列で絞っているときは、上の前提の代わりに、その列の名前を挙げた前提が出る。絞り込みを要求するテーブルなら、その列で分割されていることを、外で確かめる。INT64 の列だけの条件では、前提が残る。整数の範囲で分割したテーブルを絞っているなら、その前提は確かめるだけでよい。ほかの形（別の列の条件を含む `OR`、列の計算、上に挙げていない関数の値との比較など）は、BigQuery が受け付けるものでも、前提が残る。
  ビューは要求を読み手に残すので、前提は、ビューを読むノードに付く。読み手がビューに付けた条件は見ない。対象のビューのように、読むノードが無いビューには、それを読むクエリについての前提として付く。
- 文字列の列を持つテーブルをパイプラインが作るときは（後で消すテーブルでも）、そのデータセットに既定の照合順序（default collation）が無いことが、外部で確認する前提になる。
- INTERVAL の値は、秒の小数点の後を 9 桁まで持つ。10 桁からの文字列は変換できない。日付と時刻が持つのは 6 桁までなので、それより細かい INTERVAL を DATE、DATETIME、TIMESTAMP に足すか引くと失敗する。INTERVAL の列や `CAST(s AS INTERVAL)` を日付や時刻に足す SQL では、細かい値が無いことを、要件の前提にするか、上流の SQL から証明する。割り算と `AVG` の結果は、マイクロ秒の整数倍なら 1 つに決まる。そうでなければ、マイクロ秒に切り捨てた値も、ナノ秒までの値もありうるものとして扱い、どちらでも要件が成り立つことを証明する。
  このため、割り算や `AVG` の結果を日付や時刻に足す SQL も、失敗しうるものとして扱う。`start_ts + (end_ts - start_ts) / 2` は、差がマイクロ秒で奇数のとき、モデルでは失敗しうるので、正常実行を証明できない。公開ソースのどちらの動作でも、これは失敗せず、BigQuery での失敗も観察していない。この失敗による反例は、モデルの中での反例である。
  整数のマイクロ秒で計算すれば、結果は 1 つに決まる: `TIMESTAMP_ADD(start_ts, INTERVAL DIV(TIMESTAMP_DIFF(end_ts, start_ts, MICROSECOND), 2) MICROSECOND)`。平均の長さも、`TIMESTAMP_DIFF` の `SUM` を件数で `DIV` すれば、マイクロ秒の整数になる（`SUM` の桁あふれが無いことは、証明が要る）。
  これらの規則は文書が定めておらず、BigQuery での有限回の観察と、公開ソースによる。根拠は docs/implementation-notes.md の "INTERVAL" の表にある。
- `CREATE TABLE … LIKE`、`COPY`、`CLONE`。`CREATE TEMP TABLE … LIKE` は、一時テーブルを元にするときだけ受け付ける。BigQuery は、ほかのテーブルを元にする文を拒む。`CREATE TEMP TABLE` の `COPY` と `CLONE` は、どれも断る。一時テーブルの `COPY` は BigQuery が受け付けるので、`CREATE TEMP TABLE … AS SELECT * FROM …` と書く。元のテーブルを依存閉包の別のノードが作るときは、その NOT NULL、長さ、桁数、既定の値、既定の丸め方を変換が調べ、どれかがあれば断り（4）、無ければ何も求めない。パーティションの条件を求める設定は、新しいテーブルがそれを引き継ぐことを、外部で確認する前提に挙げる（文に `OPTIONS(require_partition_filter = FALSE)` を書けば、引き継がない）。元のテーブルを写すノードの警告は、そのノードがほかの形でも元を読むなら、残る。新しいテーブルがスクリプトの後に残らないときと、分割とクラスタ化を両方とも自分で書く `LIKE` では断る（4）。元を、同じスクリプトが後の文で作るときも断る（引き継ぐのは、実行の前からあるテーブルのもので、モデルが知らない）。
  元のテーブルがパイプラインの外にあるときは、それらが無いことが、外部で確認する前提になる。列の中の項目と要素の NOT NULL、長さ、桁数も同じである。宣言したスキーマに、NOT NULL（項目のものを含む）か、列の長さか桁数があるときは断る（4）。
  元のテーブルが分割の期限を持つとき（宣言の `expires`、ノードの設定）も、新しいテーブルがそれを引き継ぐので断る。期限つきで宣言されたテーブルを、同じ操作の前の文が作ったときも断る。同じ操作の前の文が期限を設定したテーブルなら、新しいテーブルの行も消えうるものとして扱う。
  断られたときは、新しいテーブルの列を書く。元のテーブルを同じスクリプトが作るときは、パーティションの条件を求める設定と、テーブルの期限も引き継ぎ、外部で確認する前提として挙げる。元がパイプラインの外にあり、どの文もその行を読まないときは、宣言した列（名前、型、モード、順序）が実際のテーブルと同じことも、外部で確認する前提に挙がる。行を読むテーブルの列は、入力の一覧（`sources`）に挙がる。

**早い評価と失敗について。** BigQuery は、`WHERE` が落とす行の上で、`SELECT` の式を先に評価することがある。そのとき起こりうる失敗を、形式モデルは許される結果に含めている。ビューを読む問い合わせでも同じである。
したがって「必ず成功する」ことを証明するには、条件が落とす行の上でも式が失敗しないことが要る。`IF` や `SAFE_DIVIDE` のように、式そのものを安全に書けばよい。
ただし `IF`・`CASE`・`COALESCE`・`AND`・`OR` は、その中の副問い合わせと外部の関数の呼び出しを守らない（`IN (SELECT …)` の左の式も守らない）。条件は、`IF(x = 0, NULL, DIV(10, x)) IN (SELECT …)` のように左の式の中か、副問い合わせの中に書く。
値を 1 つ返す副問い合わせを囲む式も同じで、中の `WHERE` が落とす行の値で計算されうるものとする（`SET n = DIV(6, (SELECT a FROM t WHERE id = 1))` では、`id` が 1 でない行の `a` が 0 でも、失敗が起こりうる）。スクリプトでは、`SET a = (SELECT …); SET n = DIV(6, a);` と 2 つの文に分ければ、決まった値だけで計算する。

**結合とエラー。** 結合の相手が無いことを `IF(r.rate IS NULL, ERROR('no rate'), a.amount * r.rate)` のように確かめる式は、`LEFT JOIN` のすぐ上にあり、「どの注文にも、対応する行がある」と前提か上流の証明から言えれば、失敗しないと証明できる。
次のときは言えない。式は、条件や結合が後で落とす行の上でも計算されうるからである。

- 結合の上に、行を落とす条件か内部結合がある（`WHERE r.rate > 0`、その結果を読むビューの条件、`UNNEST` との結合を含む）。
- 式が、`LEFT JOIN` の右側の問い合わせの中にある。

直し方は 2 つある。相手の無い行でも失敗しない式にする（`ERROR` の代わりに NULL を残し、要件で述べる）。条件を、結合の左側の副問い合わせに移す。
また、`SUM` の桁あふれは、3 つ目の表との結合が後で落とす組も足した和について調べる。

**時間帯について。** 時間帯は、次の順に決まる。

1. SQL に書いた時間帯。`DATE(ts, 'Asia/Tokyo')`、`CURRENT_DATE('Asia/Tokyo')`、`TIMESTAMP '… +09:00'`、`AT TIME ZONE` など。外部の前提は加えない。
2. 同じスクリプトの前の方の `SET @@time_zone = 'Asia/Tokyo'`。その後の文の、時間帯を書いていないところすべてに及ぶ。繰り返しと `BEGIN … END` の外にも残り、スクリプトの終わりで終わる。既定の時間帯についての前提は加えない。
   SQL の関数の本体は、一時的な関数でも、`CREATE OR REPLACE FUNCTION` で残る関数でも、呼び出しのときの時間帯で計算する（公式文書には無く、観測による）。
   Dataform の `pre_operations` と増分更新の文のように、ツールが 1 つのスクリプトとして送る文の間でも同じである。
   名前が定数でなければ（変数や問い合わせなら）、どの時間帯かを決めずに読む。`EXECUTE IMMEDIATE "SET @@time_zone = …"` も、同じ `SET` として読む。有効な名前でなければ、文は失敗する。`+09:00` のような時差は、名前ではない。
3. どちらも無ければ、公式文書の既定である UTC。プロジェクト、組織、ジョブが別の既定を設定していないことは SQL から分からないので、外部で確認する前提として 1 度だけ示す。別の既定を使うプロジェクトでは、時間帯を書くか、`SET @@time_zone` を書く。
   `CREATE TABLE` の `PARTITION BY DATE(ts)` や `TIMESTAMP_TRUNC(ts, DAY)` は、どの場合も UTC で分ける（公式文書）。`SET @@time_zone` の後でも同じで（観測）、この式のためには前提を示さない。問い合わせや条件に書いた `DATE(ts)` は、分割を選ぶためのものでも、上の順で決まる時間帯に従う。
   `DEFAULT` の無い `DECLARE ts TIMESTAMP` は NULL を入れるだけなので、どこにあっても時間帯の前提を示さず、断りもしない。
   対象がビューで、その値が既定の時間帯によりうるときは、もう 1 つ前提を示す。ビューを読むクエリも（マテリアライズドビューでは、答えのもとになりうる行を保存した、前の更新も）、既定が UTC の環境で実行することである。既定は、ビューを作った文ではなく、読む文のものだからである。ビューの SQL に時間帯を書けば、この前提は無くなる。

- 時計の進み方を製品が述べている名前は 548 ある（`America/New_York`、`Europe/London` など）。述べるのは 1970 年から、名前ごとに決めた年（遅くとも 2026 年）までである。その間は、夏時間も含めて値が決まる。2 度ある時刻は先のほう、飛ばされる時刻は 1 時間後を表す（公式文書）。
  `Asia/Tokyo` は、1888 年から 1947 年までと、1952 年以後のすべての年で決まる（その間では、1949 年と 1950 年の境の冬だけ）。
- それ以外の年と名前では、値を決めない。検証できるのは、どの値でも成り立つ要件だけである。日付や時刻の定数にそのような時間帯を書いたときは、扱いは 5 章の「定数」のとおりである。
- `TO_JSON_STRING`・`TO_JSON` の中と、`FORMAT('%t', ts)` の TIMESTAMP はいつも UTC で書かれ、時間帯によらない。
- 起点を省いた `TIMESTAMP_BUCKET` は、既定の時間帯での 1950-01-01 の始まりから区切る。`SET @@time_zone` が無ければ前提を示し、あればその時間帯の起点で計算する。値が決まるのは、UTC、時差、`Asia/Tokyo` のときである。ほかの名前では値を決めないので、起点を書くとよい。
- 文字列で書いた DATETIME（定数、文字列からの変換、`PARSE_DATETIME`）は、書いたとおりに読む。公式文書は、これもプロジェクトか組織の既定の時間帯の影響を受けると述べるが、どう変わるかは述べていないので、その設定が無いことを、別の前提として示す。`SET` がその影響を消すとは述べていないので、`SET @@time_zone` の後の文でも示す。
- 断るもの（4）: `@@time_zone` のほかのシステム変数への `SET`、条件の下と、手続きの中と、`ROLLBACK` で終わるトランザクションの中の `SET @@time_zone`、その後の手続きの `CALL`、
  `SET @@time_zone` の後の文が、時間帯を書いていないビュー（論理ビューとマテリアライズドビュー）を読むこと（どの時間帯で計算されるかを公式文書が述べていない。時刻のある定数には、どちらのビューでも時間帯を書けばよい。変換には、論理ビューでは時間帯を書けばよい。マテリアライズドビューの中では、時間帯を書いた変換も、保存した値と計算した値が違いうるので断る。TIMESTAMP の列のまま残して、読む側の文で変換するか、論理ビューにする）、
  ビューのノード自身の文（Dataform の `pre_operations` など）が `SET @@time_zone` を実行し、ビューの SQL が時間帯を書いていないこと（ビューは読む側の文の中で計算されるので、作るときの `SET` は及ばない。ビューの SQL に時間帯を書けばよい）、
  `SET @@time_zone` の後の、時間帯の無い TIMESTAMP を中に持つ配列や STRUCT の変換と定数、
  `SET @@time_zone` の後の `INSERT` などが、既定の時間帯によりうる列の `DEFAULT` を使うこと（テーブルを `SET` の前に作ったときも同じ。列に値を書けばよい）、
  `SET @@time_zone` の後の `CREATE TABLE` や `ALTER TABLE` が、`DEFAULT CAST(TIMESTAMP '…' AS STRING)` のように、TIMESTAMP を通って変換した定数を `DEFAULT` に書くこと（変換した結果の文字列や日付を、そのまま書けばよい）、時間帯を書かない TIMESTAMP の定数を `DEFAULT` に書くこと（BigQuery は受け付け、セッションの時間帯で読む。`'2024-01-15 03:00:00+09'` のように、時間帯を定数の中に書けば、`CREATE TABLE` は読める。その既定の値を `SET` の後の `INSERT` が使うことは、時間帯を書いても断るので、列に値を書く）。

**深い JSON と長いパターンについて。** BigQuery には、データの深さや長さによって失敗する処理がある。モデルは、次の失敗を許される結果に含める。

- `JSON_VALUE`・`JSON_QUERY` など、STRING に書いた JSON を読む関数。配列とオブジェクトの入れ子が 1,000 段を超える文字列では失敗しうる。
- `TO_JSON`・`JSON_ARRAY`・`JSON_OBJECT`・`JSON_SET`・`JSON_ARRAY_APPEND`・`JSON_ARRAY_INSERT`。結果の入れ子が 500 段を超えると失敗する。JSON を含まない型の値や、短い定数の場所と浅い値だけなら、起こらない。
- `LIKE` と `LIKE ANY`・`LIKE ALL`。1,000 文字を超えるパターンでは失敗しうるものとして扱う。短い定数のパターンでは起こらない。

例えば、STRING の列 `payload` を読む `JSON_VALUE(payload, '$.status')` が必ず成功することを証明するには、列についての前提を要件に書く。前提は、「`payload` の始まりのかっこ（`[` と `{`）は、どの行でも 1,000 個以下」や「`payload` は 1,000 文字以下」でよく、
補題 `deepText_brackets`・`deepText_short` が、そこから失敗しないことを導く。前提は、外部で確かめるものとして報告される。JSON 型の列を読むときは、何も要らない。
前提を置けなければ、SQL を `JSON_VALUE(SAFE.PARSE_JSON(payload), '$.status')` に変える。深すぎる文字列や正しくない JSON では NULL になる（`SAFE.JSON_VALUE` は、解析器は受け付けるが、BigQuery が受け付けないことを観測した）。
当たる呼び出しのあるノードは、`assess` の印 `fails for some data: …` と、作業パッケージの `normalExecution.failsForSomeData` が挙げる。

**失敗しないとみなす根拠について。** モデルが挙げた場合のほかに関数が失敗しないことは、証明ではなく、公式文書のページ、公開されている GoogleSQL のソース、BigQuery での観測を根拠に信頼している。根拠は、関数ごとに形式仕様（`Flowtract.GoogleSql.Core.Fn.grounds` など）に書いてあり、カタログで読める。
ページがすべての失敗を挙げているとは限らず、BigQuery が公開されているソースと一致するとも限らない。根拠の無い関数は、どの引数でも失敗しうるものとして扱う。

**今の日付と時刻について。** `CURRENT_DATE`・`CURRENT_TIMESTAMP` などを使う文があると、Flowtract は、その文と対象を作る文が、2000-01-01 以後、2100-01-01 より前（UTC）に、実行の順に始まること（読むノードの文や、同じノードの前の文より前には始まらないこと）を前提に加え、目標と報告に示す。
製品で共通の、実行環境についての前提であり、外部で確認するものとして挙げる。使う文が無ければ加えない。
この前提のもとで、`DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)` や `CURRENT_DATE('Asia/Tokyo')` は失敗しない。
入力テーブルの列など、データの中の日付や時刻については、何も仮定しない。`DATE_SUB(<日付の列>, INTERVAL 7 DAY)` は、1 年 1 月 1 日に近い値では失敗しうるものとして扱う。

**深すぎる文について。** 解析器の答えの木が、Flowtract の読む深さの限界を超える文は、「statement nested deeper than the reader follows」として断る（4）。`a + b + c + …` のような式は、項の数だけ深い木になるので、括弧の無い長い和でも起こる。SQL の誤りではない。括弧で部分ごとにまとめるか、前の問い合わせの列に分ける。

**大きすぎる文について。** Flowtract は、`WITH` の問い合わせを、読む所のそれぞれに展開して変換する。前の問い合わせを 2 度読む `WITH` が続くと、展開した大きさは段ごとに 2 倍になる。それが限界を超える文は、「statement too large with its common table expressions in place」として断る（4。理由に、文の大きさと限界を書く）。これも SQL の誤りではない。途中の `WITH` を、テーブルかビューに分ける。

**ビューについて。** テーブルは、ノードが実行されたときの結果を持ち続ける。ビューは問い合わせを持つだけで、読まれるたびに評価される。
テーブルを上流に持つビューを対象にすると、依存閉包の実行が終わったあとに、ビューを 1 回読んだ結果を扱う。読むときに、上流のテーブルがその実行の結果のままであることは、外部で確認する前提になる。ビューが直接読む外部入力テーブルは、実行のときと違う行を持っていてよい。
対象の論理ビューの行は、ほかの SQL が読むときの値のままで、NULL の配列は NULL である（ビューの行をそのまま返す問い合わせは、それを `[]` と示す）。
形式モデルでは、このようなノードを `.table` でなく `.reading` と書き、JSON の答えには `rowsAsRead` が付く。

## 6. 終了コード

| コード | 意味 | 例 |
|---|---|---|
| 0 | 変換の結果を出した。**検証の結果ではない** | |
| 2 | 使い方の誤り | 必須のオプションが無い。Dataform に `--compiled-full-refresh` |
| 3 | 入力が使えない | `read` が 3 とするもの。外部入力テーブルの宣言が無い・形が悪い。`flowtract.toml` に `schemas` が無い。契約の宣言が使えない。ノードの問い合わせが読むテーブルが、宣言された依存に無い（大文字・小文字の違いを含む）。dbt の増分更新のモデルに要るコンパイル結果を渡していない。書けない場所への `--out`。1,024 MB より小さい `--memory-limit`。**形式パッケージの名前で要求されたパッケージのモジュールが、このツールがビルドされたときのものでない（`formalPackageNotOfThisTool`。`verify` と同じ規則）。プロジェクトに `lakefile.toml` か `lake-manifest.json` が無い、宣言のモジュールがビルドできない、ビルド領域（`.flowtract`）がプロジェクト自身のものでない、ソースを写せない、ソースや成果物が、実行の初めに読んでいる間に変わり続けた**（`verify` と同じ区分。`docs/verify-guide.md` 7 章） |
| 4 | 対応範囲外 | `read` が 4 とするもの（対応していない更新の方式を含む）。契約の無い外部の関数・モデル。5 章の断られるもの（深すぎる文、大きすぎる文を含む）。**プロジェクトの構成が `lakefile.lean` で書かれている。** **解析器が文を拒否した場合**（不正な SQL と、この解析器のビルドや宣言されたスキーマが受け付けない SQL を、見分けられないため、3 ではなく 4。メッセージに解析器の文が出る） |
| 5 | ツールの失敗 | このビルドに解析器が入っていない。解析器のモジュールが固定したものでない。解析器の答えを読めない。上限（時間、メモリ、解析器の固定の上限）で止まった。この実行がコンパイルに使った形式パッケージのコンパイル済みのモジュールが、途中で無くなった。`lake` を起動できない（ツールチェーンが無い）。ビルド領域を作れない、ロックできない。Flowtract の Lean のプログラムが使うツールチェーンが見つからない（メッセージが取得のコマンドを示す）。起動した Lean の実行ファイルが異常に終わった。**SQL についての判定ではない** |

0 以外で終わった実行は、変換を出力せず、ファイルも書かない。

## 7. この結果が意味しないこと

- 検証が成立したこと、要件が満たされたこと、SQL が正しいこと。
- SQL が BigQuery で有効であること、BigQuery が同じ結果を返すこと。解析器は、GoogleSQL の公式ソースを Flowtract が自前で WebAssembly にビルドしたもので、
  Google が提供するものでも、動作や正しさを保証するものでもない。実際の BigQuery との照合は有限回で、証明ではない。
- 実環境のテーブルが、宣言したスキーマを持つこと。作られるテーブルが、導出した列を持つこと。
- フレームワークが、想定した文でテーブルとビューを作り、更新すること。更新の文は、成果物の宣言から Flowtract が書いたもので、実際に送られた文ではない。BigQuery が、ビューを読む問い合わせを、形式モデルと同じに評価すること（5 章の「ビューについて」）。
- 与えた成果物のほかの条件（別の日時、環境変数、コンパイル変数）で生成される SQL についての何か。

形式仕様の中で証明してあること（1 つの文の変換が意味を変えないこと、落とした列が結果に影響しないこと、前提のもとでの閉包の全体の健全性、`translate` が出した変換がその前提を満たすこと、
解析器の答えの復号と読み取りについての定理）と、証明の及ばないこと（解析器の答えがその依頼に対するものであること、関数のシグネチャ番号の意味、Rust と Lean の受け渡し、ほか）は、
答えの `trustBoundary` と、`docs/implementation-notes.md`（英語）にある。
