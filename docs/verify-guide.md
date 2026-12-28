# `flowtract verify`・`check`・`instruct` の使い方

コンパイル済みの SQL が、Lean で書いた要件を満たすことを、Lean の証明で検証するコマンドの、実用上の手引きである。
この文書は、実装者（AI）が書いたもので、オーナーの承認を受けていない。コマンドの構成、`flowtract.toml` のキー、ファイル名、
この文書が「実装者の判断」と書く終了コードの分類は、どれも実装者の設計で、承認されていない。
形式仕様（`formal/Flowtract/Verify.lean`、`formal/Flowtract/Cli.lean`）と食い違う場合は、形式仕様が正しい。

**最初に知っておくこと。**

- **証明を書くのは、Flowtract ではない。** Flowtract は、SQL を形式モデルに変換し、証明目標を作り、与えられた証明を Lean のカーネルで検査する。
  証明は、外部の AI か人が書く。Flowtract は AI を呼ばない。
- **「検証成立」（終了コード 0）が意味すること**: 与えられたコンパイル成果物の形式モデルについて、要件体系のすべての形式命題が、
  報告に並ぶ前提と外部の前提のもとで、Lean の証明で証明された。**意味しないこと**: 要件が正しい要件であること、Lean の文が意図どおりであること、
  前提が実際の環境で成り立つこと、実データで確かめたこと、リリースしてよいこと（8 章）。
- 対応している SQL の範囲は `docs/translate-guide.md` 5 章にある。範囲の外の処理を含む対象は、理由つきで断られる（終了コード 4）。
  中身の分からない処理（BigQuery ML のモデルなど）は、その契約を Lean で宣言すれば扱える（3.1 節）。
- Flowtract は、BigQuery に接続せず、SQL を実行せず、Dataform も dbt も実行しない。
- **文書の中の `testdata/shop/` について。** 例として挙げる `testdata/shop/dataform/` と `testdata/shop/dbt/` の Lean のプロジェクトは、配布物の `examples/shop/` にある。それ以外（`contracts/`、`history/`、`readings/` など）は、
  配布物には無く、https://github.com/januaraid/flowtract/tree/main/testdata/shop にある。使っている版のものを見るには、`main` の代わりに、その版のタグを選ぶ。形式パッケージの例（`Flowtract/Examples/`、`Flowtract/GoogleSql/Core/Cases/`）は、パッケージの中にある。
- **`lake build` は、プロジェクトの Lean のコードを、呼び出した人の権限で実行しうる**（7 章）。外部の AI が書いた証明のファイルも、ビルドのときにコードを実行しうる。
  信頼できないプロジェクトや証明は、隔離した環境で扱う。
- **3 つのコマンドは、ビルド領域のロックを取った時点（別の実行が在れば、それが終わったあと）のソースの写しを、プロジェクトの中の Flowtract 自身のビルド領域（`.flowtract`）に取り、その写しをビルドする**（7 章）。
  利用者のビルドの出力（`.lake/build`）は、読まず、書かず、消さない。実行の途中でソースを編集しても、その実行は、開始時点の内容を検証する。
  `.flowtract` は、Git の管理から外す（`.gitignore` に `.flowtract/` と書く）。
  Windows では、プロジェクトを短いパスに置く。ビルド領域の中のパスが約 253 文字になったとき、Lean が `.olean` のファイルについて `failed to create file` と述べて止まり、終了コードが 3 になった。11 文字短い場所では通った。Windows のパスの長さの制限によると推測している（確かめてはいない）。
- 配布物は、開発版（プレリリース）の圧縮ファイルである（GitHub Releases。入手と最初の実行の手順は、`README.md` の「Installation and a first run」と、圧縮ファイルの中の `README.txt`。英語）。安定版ではない。ソースからビルドして使うこともできる。報告は、保存すればカタログで見られる（6.1 節）。版ごとの変更と、1 つ前の開発版のプロジェクトを直す手順は `CHANGELOG.md`（英語）にある。それより前の開発版のプロジェクトは、`flowtract upgrade` で版を合わせ、残ったエラーを手で直す（正式版の前は、その手順を用意しない）。
- **反例の検査**: SQL が要件を満たさないとき、または実行時エラーになりうるとき、その具体例（反例）を Lean で書けば、`verify` がそれを検査して報告する（5.1 節）。
  反例を自動で探す機能は無い。反例は、形式モデルの上の反例であり、BigQuery での再現を確かめたものではない。

**コマンド自身の説明。** `flowtract describe [--format human|json]` は、操作とオプション、終了コード、資源の上限の既定値、作業の種類ごとの規則の文、
作業の手順、Flowtract が判断しないこと、対応している関数と、受け付ける引数と結果の型の表（`--format json` の `functions`）、この版が実装しているオプションの組み合わせ（`builtForms`。それ以外の組み合わせは 4 か 2）を出す（形式 `flowtract-describe-output/1`）。何も読まず、書かず、検証しない。外部の AI は最初にこれを読む。

## 1. 全体の流れ（8 つの手順）

| # | 誰が | 何をするか | コマンド |
|---|---|---|---|
| 1 | 外部の AI・人 | 業務要件を Lean で形式化する（3 章） | `flowtract check --artifact requirement` で構造を確かめる |
| 2 | 利用者 | Dataform または dbt で SQL をコンパイルする | Flowtract の外（`dataform compile --json`、`dbt compile`） |
| 3 | Flowtract | コンパイル成果物を読み取る | 4〜7 の各コマンドが、毎回行う（`flowtract read` と同じ規則） |
| 4 | Flowtract | SQL を形式モデルへ変換する | 同上（`flowtract translate` と同じ定義 `Translate.step`） |
| 5 | Flowtract | 証明目標と作業パッケージを生成する | `flowtract instruct --task prove ... --out <dir>`（4 章） |
| 6 | 外部の AI・人 | Lean で証明を書き、証拠の一覧に並べる（5 章） | `flowtract check --artifact proof` で確かめる |
| 7 | Flowtract | 証明を検査する | `flowtract verify ...`（6 章） |
| 8 | Flowtract | すべての形式命題の検証が成立したときだけ、終了コード 0 を返す | 同上 |

3 と 4 は、独立した手順として実行する必要は無い。`instruct`・`check --artifact proof`・`verify` は、どれも、与えられたコンパイル成果物を
その場で読み、変換し直す。**前の実行の結果は、何も引き継がれない。**

## 2. 用意するもの

1. **コンパイル成果物。** `flowtract read`・`translate` と同じもの（`docs/translate-guide.md` 1 章）。
2. **Lean のプロジェクト**（Lake のプロジェクト）。`flowtract.toml` を置く。推奨の場所は、Dataform・dbt のリポジトリの中の `flowtract/` である。
   新しいプロジェクトは `flowtract init --out <dir> [--name <モジュールの名前>]` が作る（既にあるファイルは置き換えず、1 つでもあれば、また `lakefile.lean` か `lake-manifest.json` があれば、何も書かずに 3 で終わる。ネットワークには接続しないので、そのあと `lake update flowtract-formal` と `lake build` を実行する）。既存のプロジェクトを使っている `flowtract` のリリースに合わせるのは `flowtract upgrade --project <dir>` で、既定は変更の一覧と仕様の移行の手順（1 つ前の開発版より前の変更についての手順は無い）の報告だけ、`--apply yes` を付けたときだけ、`lakefile.toml` の形式パッケージの `rev`・`subDir` の行と `lean-toolchain` を書き換える（ほかの依存と行は変えない。要求に `rev` の行が無ければ、その要求は変えずに報告する。ツールチェーンを変えるときは、ほかの依存の版が新しいツールチェーンに合うかを利用者が確かめる。一時ファイル `<名前>.flowtract-upgrade` が既にあれば、何も書かずに 3）。
   `init` と `upgrade --apply yes` は、配布物に入っている形式パッケージのコンパイル済みのモジュールを、`.lake/packages/flowtract-formal/.lake/build` に置く（最初の検証で数分のコンパイルを待たなくて済む。`lake update` の前でも後でもよい）。既にそこにコンパイルしたものがあれば、置き換えも削除もしない: 版を変える `upgrade` は `build-before-<新しい版>` に移してから置き（移したものは、要らなければ削除してよい）、版が変わらなければ何もしない。
   途中のディレクトリがリンクのとき、写せないとき、配布物の `VERSION` に書かれたダイジェストと合わないとき（配布物が壊れている）は、置かずに、そう知らせる。使うかどうかは `lake` が決め、今のソースと合わないモジュールや欠けたモジュールは、ソースからコンパイルする。置いたモジュールにも、検証のたびに、8 章の確認をすべて行う。自分でコンパイルしたいとき、またはファイルが壊れて、ビルドが失敗するか、検証が `formalPackageNotOfThisTool` で終わるときは、`.lake/packages/flowtract-formal/.lake/build` を削除して `lake build` を実行する。
   Flowtract の形式パッケージ（`formal/`）に依存させる。配布物を使うときは、プロジェクトの `lakefile.toml` の `[[require]]` に `name = "flowtract-formal"`、`git = "https://github.com/januaraid/flowtract"`、`rev = "lean-v<版>"` と書く（形式パッケージだけを持つタグ。`flowtract --version` が、その実行ファイルのリリースの書き方を表示する）。`lake update` が書く `lake-manifest.json` が、コミットを固定する。タグは、使っている `flowtract` のリリースのものにする（違うと、意味論ダイジェストが一致せず、検証は成立しない）。別のリリースに移る手順は、`flowtract upgrade` が順に表示する。このリポジトリの中のフィクスチャは、`formal/` へのパスで指している。
3. **Lean のツールチェーン。** `flowtract setup` を 1 回実行して用意する（あれば何もしない。`--plan yes` で、取得元と書き込み先だけを見られる）。
   ほかの操作は取得しない。無ければ、`flowtract setup` を案内して、終了コード 5 で終わる。
   **プロジェクトのツールチェーンは、検証器がビルドされたものと同じでなければならない**（いまは Lean 4.36.0。7 章）。違えば検証は成立しない（終了コード 5。`setup` が自分の場所に入れたツールチェーンを使うときは、ビルドの前に分かり、3）。
   `flowtract` は、自分の Lean のプログラム（`flowtract-verify` など）を、このツールチェーンの共有ライブラリで動かす。場所は `flowtract` が自分で見つけるので、
   **検索パスやライブラリのパスの設定は要らない**（elan のツールチェーン、`PATH` にある `lean` のツールチェーン、`setup` が入れたものを、版を確かめて使う）。
   自分で `lake update`・`lake build` を打つには、`lake` が検索パスに要る。elan が無ければ、`setup` が示すディレクトリを加える。
4. **解析器を組み込んだ `flowtract`** と、その隣の `flowtract-verify`・`flowtract-model`。
   このリポジトリでビルドした開発用の実行ファイル `flowtract-dev` を使うこともできる。この文書のコマンドの `flowtract <操作>` は、開発用の形では、
   操作の名前のすぐ後ろに、Lean の実行ファイルと解析器の場所を書く（ほかのオプションは同じ）:

   ```
   flowtract-dev verify \
     --verifier <formal/.lake/build/bin/flowtract-verify> --generator <formal/.lake/build/bin/flowtract-model> \
     --analyzer-bundle <analyzer/out のディレクトリ> \
     --framework dataform --dialect googlesql --engine bigquery --project flowtract --compiled compiled.json --target <対象>
   ```

   `check` と `instruct` も同じ（`flowtract-dev check --verifier … --generator … [--analyzer-bundle …] --artifact proof …`）。使われるのは、どちらの場合も、
   ビルドのときに組み込んだ解析器（環境変数 `FLOWTRACT_ANALYZER_BUNDLE`）である。`--analyzer-bundle` を書くと、そのディレクトリのファイルが、実行ファイルをビルドしたときのものと同じかを比べるだけで、違えば 5 で終わる。作業パッケージの説明の文章に出るコマンドは、製品の形（`flowtract …`）である。

### `flowtract.toml`

```toml
[catalog]
roots = ["Shop"]
lib = ".lake/build/lib/lean"
src = "."
schemas = "Shop.inputs"            # 外部入力テーブルの宣言スキーマの定数（translate-guide 2 章）
contracts = "Shop.contracts"       # 外部の処理の契約の一覧の定数。SQL が外部の処理を呼ぶときだけ要る（3.1 節）

[verify]
systems = "Shop.systems"           # 要件体系の一覧の定数（List Flowtract.Spec.System）
evidence = "Shop.evidence"         # 証拠の一覧の定数（List Flowtract.Spec.Evidence）
specification = ["Shop.Requirements"]   # 要件体系・要件の文・宣言スキーマを定義するモジュール
proofs = ["Shop.Proofs"]           # 証明と、証拠の一覧を定義するモジュール
goals = "Shop.Goals"               # 生成される証明目標のモジュールの名前（名前空間でもある）
```

`[verify]` の 5 つのキーは、すべて必要である。`[verify]` が無いプロジェクトは、入力として使えない（終了コード 3）。
`specification` のモジュールは、`proofs` のモジュールにも、生成されるモジュールにも依存してはならない（生成されるモジュールが、これらを import する）。
依存していれば、入力として使えない（3）。**要件体系の定数（`systems`）、要件の文、前提は、`specification` のモジュール（またはそれが import する、
プロジェクトのモジュール）に置く。** `proofs` のモジュールで定義した文や前提を、要件体系が名前で指していても、使えない（3）。
宣言スキーマの定数も、`specification` のモジュール、またはそれが import するモジュールに置く。import するモジュールは、チームで共有するローカルのパッケージのものでもよい。証拠の定数（`evidence`）と定理は、`proofs` のモジュールに置く。
**プロジェクトは、形式パッケージのほかの Lean のパッケージ（Mathlib など）を使える**（7 章。例は `testdata/shop/mathlib-example`）。
プロジェクトの構成は `lakefile.toml` で書く（`lakefile.lean` のプロジェクトは、いまは対応範囲外。7 章）。

## 3. 要件を書く（手順 1）

### 3.0 業務の資料と項目定義書から、要件を言葉で書く

Lean を書く前に、条件を言葉で書き、業務を知る人に見てもらう。元にするのは、業務の資料と、テーブルの項目定義書である。**いまの SQL は、要件の根拠にしない。** 言葉の要件ができた後で SQL と比べ、違いは疑問か反例にする。

**定義書の欄を、条件に直す。**

| 定義書の欄 | 書くもの |
|---|---|
| 列の名前、型、順序 | 出力の列（`columns`） |
| 主キー、集計の単位 | 1 行が何を表すか。同じキーの行が 2 つ無いこと |
| 必須、NULL の可否 | その列が NULL でないこと。可なら、どんなときに NULL になるか |
| 区分の値、コードの一覧 | 値が、一覧のどれかであること |
| 参照先 | 値が、参照先のテーブルに在ること |
| 説明、算出の方法 | どの行を対象に、何を、どう計算した値か |
| 保持の期間、対象の期間 | どの期間の行が在るか。境目の日を含むか、どの時間帯の日付か |
| 更新の時刻、担当者、アクセス権 | 要件にしない（運用の事項で、Flowtract の外にある） |

上は、最終テーブルの定義書の読み方である。外部入力テーブルの定義書に書かれた一意性や区分の値は、証明に要るときだけ、前提として提案する。

**定義書だけでは抜けやすいことを、テーブルごとに考える。** 資料に無ければ、尋ねる。

- **在るべき行が、すべて在ること。** 項目の説明は、在る行の値しか述べないことが多い。それだけなら、空のテーブルでも満たす。
- 元の値が NULL のとき、割る数が 0 のとき、結合の相手が無いとき、どうするか。
- 元のデータに同じキーの行が 2 つ在るとき、どれを採るか。順位が同じとき、どちらでもよいか。
- 合計は、一致を求めるか。FLOAT64 の合計は、足す順で変わりうるので、一致する値を述べる要件は、ふつう証明できない。金額なら NUMERIC か、最小の単位の INT64 にできないかを尋ねる。

**根拠で分ける。**

| 根拠 | 扱い |
|---|---|
| 資料か定義書に書いてある | 条件にする。レビューのときに、どこに書いてあるかを示す |
| 資料どうしが食い違う | 一致する部分だけを条件にし、食い違いは、両方の場所を示して尋ねる |
| どこにも書いていない | 尋ねる。答えがあるまでは、命題の無い条件に、疑問を理由（`notFormal`）として書く |
| いまの SQL だけがそうしている | 要件にしない。意図したことかを尋ねる |

例（架空）。定義書に「`sales_date` DATE 主キー 売上日」「`store_id` INT64 主キー 店舗」「`amount` NUMERIC 必須 売上の合計」、業務の資料に「取り消した注文は、売上に含めない」とある。

- 条件: 同じ売上日と店舗の行は、2 つ無い（主キー）。
- 条件: `amount` は NULL でない（必須）。
- 条件: `amount` は、その日のその店舗の、取り消していない注文の金額の合計である（説明と、業務の資料）。
- 条件: 取り消していない注文のある日と店舗には、行が在る（業務の資料から読めるが、明記は無い。レビューで確かめる）。
- 疑問: 取り消しの欄が NULL の注文は含めるか。売上日は、どの時間帯の日付か。注文の無い店舗の行は要るか。

疑問は、答えを選べる形にし、答えで何が変わるかを添えて、まとめて尋ねる。人に見せるのは、条件、根拠の場所、疑問の 3 つでよい。対応の表を、要件とは別に保守しない（要件の正本は Lean である）。

### Lean で書くもの

例は `testdata/shop/dataform/flowtract/Shop/Requirements.lean` にある。書くものは 3 種類である。

**要件の文（`Flowtract.ReqDef`）。** 最終テーブルの出力の列（名前と型、順序どおり）と、そのテーブルについて成り立つべきことを、Lean の命題として書く。

```lean
def columns : List Flowtract.OutputColumn :=     -- 出力の列。どの文からも、この定数を使う
  [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]

def amountsPositive : Flowtract.ReqDef :=
  { target := "my-project.mart.valid_orders"       -- 対象のテーブルの完全な名前
    columns := columns
    post := fun _db output =>                      -- 入力のデータベースと、対象のテーブルの内容についての命題
      ∀ row ∈ output, ∃ amount : Int, row[2]? = some (Flowtract.GoogleSql.Core.Value.int amount) ∧ 0 < amount }
```

- **出力の列は、SQL の出力の列と、名前・型・順序のすべてが一致しなければならない。** 一致しなければ、証明があっても検証は成立しない。
  名前の大文字と小文字の違いも区別する（BigQuery は区別しないが、テーブルを読む側が区別しないとは限らない）。
  どの文も同じ一覧を述べる。一覧が空、名前が空、名前の重複（大文字と小文字だけの違いを含む）、文どうしの違いは、仕様の不備である（3）。
  一覧は、書かれた値として読む。一覧・名前・型を定数で共有してよいが、計算で作った一覧（`++` や `map`）は断る（3）。
  確かめるのは SQL の出力の列で、実際のテーブル、下流のビュー、列の説明、STRUCT の中の順序は確かめない。
  名前は、SQL から写すのではなく、テーブルを読む側との約束から決める。
- **宣言スキーマのモードが REQUIRED の列は、NULL でないものとして扱われる。** Flowtract が、どの目標（事後条件、`success`、正常実行、充足可能性）にも、
  前提 `inputsConform` の一部として入れるので、要件体系の前提に書き直す必要は無い（使い方は 5 章）。NULLABLE の列には、何も入らない。
  STRUCT の中の REQUIRED の項目も同じで、存在する STRUCT では NULL を持たないものとして扱われる（STRUCT そのものが NULL の場合は、何も求めない）。報告では `address.city` のように書く。
  実際のテーブルのその列が REQUIRED であることは、外部で確かめる前提として報告に並ぶ。PRIMARY KEY のように BigQuery が守らせない制約は、宣言には無く、前提にもならない
  （一意性が要るなら、前提として自分で述べる）。中間のテーブルと最終テーブルの列、増分更新のテーブルの実行の前の内容は、どれも NULL がありうるものとして扱われる。
- 行は、値のリストである。入力テーブルの行は、宣言スキーマの列のうち、値のモデルに残る列（値の意味を持つ型: BOOL、INT64、FLOAT64、NUMERIC、BIGNUMERIC、STRING、BYTES、DATE、TIME、DATETIME、TIMESTAMP、INTERVAL、JSON、GEOGRAPHY、DATE・DATETIME・TIMESTAMP の RANGE と、それらの STRUCT と ARRAY。照合順序つきの列は残らない）を、宣言の順に並べたものである。
  値は、NULL なら `none`。テーブルは、行のリストで、順序に意味は無く、重複（多重度）には意味がある。
- **FLOAT64 の `0.0` と `-0.0` を区別する要件を書かない。** Lean の `=` では違う値だが、SQL では等しく、BigQuery のテーブルには `0.0` しか入らない。
  モデルも、テーブルに書く `-0.0` を `0.0` に変える。対象が論理ビューのときは、何も書かないので、`-0.0` のままである。
  計算で生じた `-0.0` を `TO_JSON_STRING` で文字列にした結果は、`0` のことも `-0` のこともあり、同じ引数でも、呼び出しごとに違いうる。`x + 0.0` は `-0.0` にならない。
  2 つの呼び出しの結果が違うことに頼る反例は、`.written`（`asWritten`）でも、BigQuery で起こるとは限らない（5.1 節）。
  「出力の列は入力の列と等しい」という結論は、`=` で書いてよい。出力の列についての「等しくない」「重複が無い」という結論、`0` との比較、`=` を条件の側に置いた命題では、
  SQL と同じ比べ方を使う（`Float.Model` の `beq`・`lt`・`le`、NULL でない値なら `Flowtract.GoogleSql.Core.eqD`。値や行の `==` は、Lean の `=` と同じである）。前提と契約でも同じである。
- **対象が論理ビューなら、行の値は、ほかの SQL がそのビューを読んだときの値である。** `CAST(NULL AS ARRAY<INT64>)` の列は NULL で、空の配列ではない。
  BigQuery は、ビューの行をそのまま返す問い合わせ（`SELECT * FROM ビュー` の結果画面など）では、同じ列を `[]` と示す。
  「配列は NULL でない」は、テーブルでは保存の規則から従うが、論理ビューでは SQL から示す。NULL の要素を持つ配列は、そのまま返す問い合わせが失敗するので、
  どの読み方でも失敗しうるものとして扱う。
- **証明したい結論を、前提に置かない。** 出力が空なら成り立ってしまう性質だけでは、要件として弱い（「どの行も…」だけでなく、「有効な入力の行は、すべて出力に在る」も書く）。
- 入力のデータについての仮定（一意性など）が要るなら、**前提**（`Flowtract.AssumptionDef`）として書き、命題の `assumptions` か、要件体系の
  `commonAssumptions` に名前を並べる。前提は、それが語るテーブルを宣言する。語れるのは、対象の依存閉包の SQL が読む外部入力テーブルと、閉包の中の増分更新のテーブル（前の内容を持ち越す操作のテーブルを含む）の、実行の前の内容（3.2 節）だけである。ほかのテーブルを語る前提は、使えない（3）。
  前提は、報告に「外部での確認が必要」として残る。**前提を足すことは、要件の変更であり、要件の持ち主が決める。**
- **ハッシュで作ったキー**（`MD5`・`SHA1`・`SHA256`・`SHA512`・`FARM_FINGERPRINT`）が衝突しないことは、証明できない。異なる値が同じハッシュ値になることは、ありうるからである。要るなら、**テーブルに在る値の中では衝突しない**という前提を書く。
  例: テーブル `t` の先頭の列なら `Hash.NoCollision Hash.md5 (t.filterMap (Hash.textAt 0))`（`Flowtract.GoogleSql.Core` を `open` する。複数の列をつなげてから渡す SQL では、行から、つなげた文字列の `Txt.utf8` を作る関数を `filterMap` に渡す）。
  すべての文字列について衝突しないという前提は偽なので、書かない。証明では `NoCollision.eq_iff`・`str_iff`・`nodup` と、`TO_HEX` のための `Hash.toHex_inj` を使う。短い値の計算は `by decide +kernel` で確かめられる。
- **前提の種類は 2 つだけである。** **共通の前提**（要件体系の `commonAssumptions`）は、要件体系の全体に置く前提で、どの命題の目標にも、正常実行の目標にも入る。
  **個別の前提**（命題の `assumptions`）は、特定の命題に置く前提で、その命題の目標と、正常実行の目標に入る。
  命題の目標は「共通の前提、続いてその命題の個別の前提」のもとで、正常実行の目標は「共通の前提と、すべての命題の個別の前提を合わせたもの」のもとで述べられる。
  これ以外の種類は無い。**正常実行にだけ必要な前提（桁あふれを除く値の範囲など）は、共通の前提として書く。**
  充足可能性の定理（5 章）は、それぞれの目標が置く前提の集合そのものについて要る。正常実行では合わせた集合の全体についてなので、
  互いに矛盾する前提を置いた要件体系は、空虚には成立しない（成立しない）。
  報告は、前提ごとに、共通か個別か（個別なら、どの命題のものか）を示す（JSON の `scope`・`statedForPropositions`、`assumptions.stated`、命題と正常実行の `commonAssumptions`・`individualAssumptions`）。

**要件体系（`Flowtract.Spec.System`）。** 最終テーブル 1 つにつき 1 つ。要件、条件（言葉）、条件ごとの形式命題（識別子と、文の定数の名前）を並べる。

```lean
def systems : List Flowtract.Spec.System :=
  [ { target := "my-project.mart.valid_orders"
      title := "有効な注文の一覧"
      requirements :=
        [ { id := "R-01"
            title := "最終テーブルの金額は、すべて正の数である。"
            conditions :=
              [ { text := "どの行も、金額が NULL でない正の数である。"
                  propositions := [ { id := "R-01.amounts-positive", statement := ``amountsPositive } ] },
                { text := "まだ形式化していない条件。" } ] } ] } ]      -- 命題の無い条件は、報告に「未形式化」として残る
```

**人に向けた説明（任意）。** 要件体系、要件、条件には、`description` に、役割ごとに分けた説明を書ける
（`Flowtract.Describe`。欄の一覧は `docs/lean-spec-conventions.md` 13 章）。条件には、すべて利用シーンを書く。書いていない条件は、`flowtract docs` の品質検査（`quality.txt`）が挙げる。検証の判定には影響しない。

```lean
              [ { text := "どの行も、金額が NULL でない正の数である。"
                  propositions := [ … ]
                  description := {
                    scene := some {
                      who := "売上の集計を作る担当者"
                      situation := "取消や入力の誤りで、0 円の注文が元データに残っていることがある"
                      wants := "有効な注文の表を、そのまま合計に使う" } } } ]
```

説明は、カタログ（`flowtract docs`）に表示される。**書いても、書かなくても、検証の判定と終了コードは変わらない。** 説明を変えると、
報告にある要件体系の識別は変わるが、命題の識別と証明目標は変わらない。書き方の不備（「誰が」が空など）は、カタログに表示の問題として出る。
`[[catalog.index]]` を 1 つも書かないプロジェクトでは、`flowtract docs` は、`systems` の要件体系を要件の一覧として表示する。

**読まれ方。** `systems` と `evidence` は、**書かれたとおりのリテラルとして**読まれる（名前と文字列のリテラルを、構造体の記法で並べたもの）。
計算で作った一覧（`map` など）は、「リテラルでない」として断られる（3）。プロジェクトのコードは、検証器の中では評価されない。
ただし、人に向けた文 ― 説明（`description`）、要件体系と要件の題名（`title`）と目的（`purpose`）、条件の文（`Condition.text`）― は表示用の情報で、
検証器は判定に使わず、カーネルが確かめる要件体系の木にも入らない（`Flowtract.Spec.System.withoutDisplay`、`Flowtract.Verify.outcome_display_irrelevant`）。
説明は読まない（空の説明として扱う）。例外は、命題の無い条件に書いた、形式化していない理由（`notFormal`）だけで、報告に並べるために読む。題名・目的・条件の文は、文字列リテラルなら報告と作業パッケージに示すために読み、リテラルでなければ評価せず、
代わりに「(not a text literal: not read by the verifier, …)」と示す。どれも、リテラルで書いても、定数で共有しても、計算した文で書いてもよく、
検証の判定と終了コードは変わらない。検証が使い、証明書で確かめるのは、対象、要件と命題の識別子、命題の種類・文・前提、条件の並び、共通の前提である。
カタログ（`flowtract docs`）はこれらの文を読み、読めないもの（リテラルでないものなど）は、書かれていないものとして示し、その項目の「説明の書き方の問題」（`unreadable`）として挙げる。カタログ全体は断らない。

**確かめる。** `flowtract check --artifact requirement --project <dir> [--target <名前>]`。構造の問題（識別子の重複、同じ対象の要件体系が 2 つ以上あること、対象と文の食い違い、
存在しない定数、型の合わない定数など）を並べる。パイプラインは読まない。終了コード 0 は「問題が見つからなかった」で、**検証ではない**。
命題が 1 つも無い下書きも、ほかに問題が無ければ通る。

**要件を書く作業のパッケージ。** 外部の AI（または人）に要件を書かせるときは、作業パッケージを出す。どれもパイプラインを読まず、
仕様のモジュールだけをビルドする（`check --artifact requirement` と同じ）。終了コード 0 は「作業パッケージを出した」で、**検証ではない**。

```
flowtract instruct --task formalize --project flowtract --target my-project.mart.valid_orders --out <プロジェクトの外のディレクトリ>
flowtract instruct --task amend     --project flowtract --target my-project.mart.valid_orders --out <…>
flowtract instruct --task repair --artifact requirement --project flowtract [--target <名前>] --out <…>
```

- `formalize`: 対象の要件体系がまだ無いときに使う。既にあれば 3 で終わり、`amend` を案内する。
- `amend`: 対象の現行の要件体系（要件、条件、命題、利用シーンの有無）と、その文と前提の Lean の本文を載せる。対象の要件体系がちょうど 1 つでなければ 3。
- `repair --artifact requirement`: `check --artifact requirement` が報告するのと同じ問題を、現行の要件体系と一緒に載せる。
  `--target` があれば `check` と同じ規則で要件体系を選び（無い・あいまいなら 3）、無ければプロジェクトの唯一の要件体系を使う（無い・複数なら 3）。
  `repair --artifact proof` は、この版では 4 で終わる（`check --artifact proof` と `instruct --task prove` を使う）。
- `formalize`・`amend`・`repair --artifact requirement` は、`--compiled` などのパイプラインのオプションを受け取らない（付けると、呼び出し方の誤り 2）。いまのパイプラインが何をするかは、外部の AI や人が、ソースコードとコンパイル成果物を自分で読むか、`flowtract read`・`flowtract translate` で調べる。調べて分かったことは実装の事実で、正しい業務要件とは限らない。
- `--out` には、`flowtract-work-package.json`（形式 `flowtract-work-package/4`。`task` が `formalize`・`amend`・`repair`。
  `currentSystem`、`otherTargets`、`unformalizedConditions`、`problems`、`checkCommand`、規則の文 `directiveTexts`、手順と Flowtract が判断しない事項の文 `workflowTexts`・`notJudgedTexts`（証明の作業パッケージにもある。`workflow`・`notJudged` はどちらでも名前の一覧）を持ち、形式モデルと証明目標は持たない）と
  `FLOWTRACT-INSTRUCTIONS.md`（最初に、行番号の付いた目次。第 1 部が作業に要るもので、書き方、雛形、利用シーンの手順、宣言スキーマの作り方、規則、確かめ方、作者が使う形式パッケージの定義）の 2 つを書く。
  生成物の印と上書きの規則は 4 章と同じ。

### 3.1 外部の処理の契約

`ML.PREDICT` のように、中で何が起こるかを Flowtract が知りえない処理を SQL が呼ぶときは、その処理について分かっていることを**契約**として Lean で宣言する。
証明目標は、契約が許すすべての振る舞いについて述べられる。契約に書いていないことは、何も使えない。例は `testdata/shop/contracts/` にある。

```lean
def churnPrediction : Flowtract.GoogleSql.Core.Contract where
  callee := { fn := "ML.PREDICT", model := some "my-project.ml.churn" }
  form := .rowwise [.int64] [("score", .float64)]   -- 1 行ごとに呼ぶ。入力の列の型と、足される列のすべて
  inputs := ["customer_id"]                         -- 契約が述べる列だけ。渡す表がほかの列を持っていてもよい
  rows := { min := 1, max := some 1 }               -- 入力の 1 行に、ちょうど 1 行を返す
  allows := Clause.eachRow (Clause.floatBetween 0 (.ofInt 0) (.ofInt 1))
  fails := Clause.never                             -- 書かなければ、いつでも失敗しうる

def contracts : List Flowtract.GoogleSql.Core.Contract := [churnPrediction]
```

**書かなかったことは、何も約束しない。** 約束の無い振る舞いは、どれも起こりうるものとして扱う。

| 条項 | 書かないと | 書くと言えること |
|---|---|---|
| `same` | 同じ値を渡しても、呼び出すたびに違う結果が返りうる | 渡す値が同じなら結果も同じ。`⟨.statement, none⟩` は 1 つの文の中、`⟨.run, none⟩` は 1 回の実行の全体 |
| `allows` | 型の合うどの値も返りうる。NULL も返りうる | 渡した値と結果の間に成り立つこと |
| `fails` | どの値を渡しても失敗しうる | 失敗しうるのは、書いた条件に当たるときだけ。`Clause.never` なら失敗しない |
| `rows` | 何行でも返りうる。0 行もある | 1 回の呼び出しが返す行の数の範囲 |

- **別の実行との間には、約束を書けない。** `.run` と書いても、昨日の実行と今日の実行が同じ値を返すことは言えない。対象がテーブルを読むビューなら、実行が終わった後にビューを読むことも、実行とは別である。
  保存した値と、ビューを読むときに計算した値が等しいことは、契約からは証明できない。両方をテーブルに保存すれば、1 回の実行の中のことになる。
- **`rowwise` で `same` を書くなら、結果を決める列を `inputs` にすべて挙げる。** 挙げない列があると、「結果はその列に依らない」という約束にもなる。SQL がそのような列を渡していれば、`translate` と `verify` は、列の名前を挙げて、
  外部で確かめる前提にする。結果が依るなら `inputs` に加え、分からなければ `same` を外す。
- 失敗しうる呼び出しがあると、正常実行は証明できない。SQL が失敗の条件（たとえば NULL の入力）を避けているなら、`fails` にその条件だけを書けばよい。避けるとは、渡す値がその条件に当たらないことである。呼び出しを `IF` や `CASE` で囲んでも、避けたことにはならない。
- **形**（`form`）は 6 つある。式の中の関数は `.scalar`、集約は `.aggregate`、ウィンドウ関数は `.window`、行ごとに呼ぶ表関数は `.rowwise`、1 つの表を受け取る表関数は `.table`、2 つ以上の表を受け取るか、表を受け取らない表関数は `.tables`。
- **名前のある引数**は、`AI.GENERATE` のような式の中の関数では `inputs` に、表関数の定数の引数では `options` に、名前を並べる（型は `consts`）。契約は、ちょうどその引数を渡す呼び出しだけに使える。呼び方が 2 通りあれば契約を 2 つ書き、`callee` の `variant` に別々の語を付ける。表関数では、どちらの契約を使うかは、渡す列と、定数の引数の型と値から決まる。
- **表関数の契約には、関数が返す列をすべて挙げる。使わない列も挙げる**（`rowwise` では、足される列のすべて）。挙げていない列があると、SQL がその名前を書いていなくても、`PIVOT` などの結果が変わりうる。どの列が返るかは、`flatten_json_output` のような定数の引数の値にもよる。そのような値は、`fixed` に、引数の位置、項目の名前、値を書く。例: `fixed := [⟨0, "flatten_json_output", .bool true⟩]`。違う値の呼び出しは、その契約では扱わない。
  `ML.GENERATE_TEXT` と `ML.GENERATE_EMBEDDING` に `flatten_json_output` を渡すとき、`ML.GENERATE_TEXT` に `ground_with_google_search` を渡すとき、`VECTOR_SEARCH` の行数を約束するのに `top_k` を渡すときは、値を書かないと、使えない宣言として断る。
- 値を `fixed` に書かなかった定数の引数については、SQL が書いた値について契約が成り立つことを、外部で確かめる。
- 行ごとに呼ぶ表関数（`rowwise`）の結果の列は、名前で読む。`SELECT *` のように列の順序に左右されうる文は、対応範囲外になる。参照文書が、新しい列の置き場所を定めていないからである。
  持ち主が順序を確かめたときだけ、`placement := some .before`（入力の表の列の前。`.after` なら後）と書けば、そのような文も扱う。書いた順序は、外部で確かめる前提になる。
- スクリプトが呼び出す手続きと、計算できない `EXECUTE IMMEDIATE` は、`effect` を書いた契約で宣言する（`docs/external-contracts.md` 2.1 節）。
- 入力の列が変わらずに写ることと、入力の 1 行に返る行の数も、外部で確かめる。参照文書が 1 行と述べているのは、`ML.PREDICT`・`ML.GENERATE_TEXT`・`ML.GENERATE_EMBEDDING` の中では `ML.PREDICT` だけである。
- 結果の文字列に照合順序が無いこと、表関数の列の名前と順序、`same` の約束が求めることは、報告が、契約の前提として示す（`docs/external-contracts.md` 2 章）。
- **契約は、できるだけ弱く書く。** その処理の文書が約束していることを書き、証明に要るからという理由では足さない。最終テーブルの要件を契約に書いてはならない。
  外部の AI への規則は `contractSaysWhatIsKnown`（`flowtract describe` が表示する）。
- 矛盾した契約（どんな結果も許さない契約）からは、何も成立しない。充足可能性の定理が、宣言した契約をすべて守れることも求めるからである。
- 実際の処理が契約を守ることは、外部で確かめる前提として、報告に並ぶ。契約の内容は識別に入り、変えると、保存した結果は再検証が必要になる。
- Flowtract が意味を与えている関数（`flowtract describe` の `functions`）の代わりに、契約を置くことはできない。`flowtract translate` は、契約の要る呼び出しと、契約が無いことを示す。

**写して使える例。** 利用者が定義した関数 `tools.grade` で顧客の格付けを保存し、次のテーブルで、もう一度計算した値と並べる。

```sql
-- mart.grades
SELECT customer_id, `my-project.tools.grade`(customer_id) AS grade FROM `my-project.raw.customers`
-- mart.grade_check
SELECT customer_id, grade, `my-project.tools.grade`(customer_id) AS grade_now FROM `my-project.mart.grades`
```

1. 契約を書き、`flowtract.toml` の `[catalog]` に `contracts = "Shop.contracts"` と書く。契約を新しいモジュールに書いたら、そのモジュールを、`[verify]` の `specification` に挙げたモジュール（`Shop.Requirements` など）で `import` する。ほかのモジュールは、契約とスキーマを読むときにビルドされない。

```lean
import Flowtract.Verify

namespace Shop

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: 格付けは、1 回の実行の中で、同じ顧客番号に同じ値を返し、失敗しない -/
def grade : Contract where
  callee := { fn := "my-project.tools.grade" }   -- SQL に書かれているとおりの名前
  form := .scalar [.int64] .int64                -- 引数の型と、結果の型
  same := some ⟨.run, none⟩
  fails := Clause.never

def contracts : List Contract := [grade]

end Shop
```

2. 要件を書く。

```lean
/-- 題名: 保存した格付けと、計算し直した格付けは等しい -/
def gradesAgree : ReqDef :=
  { target := "my-project.mart.grade_check"
    columns := [⟨"customer_id", .int64⟩, ⟨"grade", .int64⟩, ⟨"grade_now", .int64⟩]
    post := fun _ output => ∀ row ∈ output, row[1]? = row[2]? }
```

3. `flowtract translate` で、契約が SQL の呼び出しに使われること（答えの `contracts`）と、外部で確かめる前提を見る。あとは 4 章と 5 章のとおりに進める。
   証明の中で契約を使うところは、次の形になる。`E` は 1 回の実行、`s` と `s'` は 2 つの呼び出しの場所（ノードと、その中での位置）である（`model` は、生成されたモジュールの定義。証明のモジュールでは、
   `Flowtract`、`Flowtract.Verify`、`Flowtract.GoogleSql.Core` と、生成されたモジュールの名前空間を開いておく）。

```lean
/-- 題名: 契約の `same` により、どのノードのどの呼び出しでも、同じ顧客番号の格付けは等しい -/
theorem equal {E : RunWorld} (hE : E.Conforms (model.decls contracts).contracts)
    {s s' : Site} {a v u : Value} (ha : Row.Typed [a] [.int64])
    (h1 : E.ext s grade.callee ⟨[], [[a]]⟩ = .ok [[v]])
    (h2 : E.ext s' grade.callee ⟨[], [[a]]⟩ = .ok [[u]]) : v = u := by
  have typed : grade.TypedArgs ⟨[], [[a]]⟩ :=
    ⟨trivial, fun _ hr => List.mem_singleton.1 hr ▸ ha, fun _ => rfl⟩
  have := (hE s.node grade List.mem_cons_self).same _ rfl s s' _ _ _ _
    trivial typed typed (grade.alike_refl _ _) h1 h2
  simpa using List.perm_singleton.1 this
```

この契約から、条項を 1 つずつ外すと、次のようになる。

| 外すもの | 証明できなくなること |
|---|---|
| `same` | 要件 `gradesAgree`。2 回の呼び出しが、違う値を返しうる |
| `.run` を `.statement` に弱める | 要件 `gradesAgree`。2 つの値は、別々のテーブルを作る文が計算する |
| `fails` | 正常実行。どの呼び出しも失敗しうる |

どの行でも、反例を書いて確認できる。契約が許す答えを反例の `answers` に書くと、`verify` は反例を報告し、1 で終わる（反例の書き方は 5.1 節）。

契約には、値が NULL でないとは書いていない。だから、「`grade` は NULL でない」という要件は、証明できない（これも反例になる）。関数の定義を読んで確かめたなら、`allows := Clause.eachRow fun r => Clause.notNull 0 r` を加える。
証明まで揃った例は `testdata/shop/contracts/flowtract/Contracts/ChurnScores/`、関数の形ごとの契約の例は `Contracts/Examples.lean` にある。

**組み込み関数の値で、文書が定めていないもの。** 契約の要らない組み込み関数にも、値の一部しか分からないものがある（ASCII でない文字列の `UPPER`、FLOAT64 を書いた文字列など）。Flowtract は、分かっていることだけを使い、残りは、どの値もありうるとして扱う。
そのとき、結果が引数のほかに何に**依る**かも区別する（Lean の定義では `rests`）。

| 結果が依るもの | 例 | 同じ引数なら同じ値と言える範囲 |
|---|---|---|
| 引数だけ | `UPPER`、`REGEXP_EXTRACT` | 1 回の実行の全体と、その後にビューを読むとき |
| 実行の時点、利用者、鍵、タイムゾーンの規則 | 年を省いた `CAST(… AS DATE FORMAT …)`、`SESSION_USER`、時計の進み方を製品が述べていない年の `DATE(ts, 'America/New_York')`（3.6 節） | 1 つのノードの中 |
| 桁や書き方を文書が定めていない計算 | `EXP`、`ST_ASTEXT`、FLOAT64、GEOGRAPHY、小数や 19 桁以上の数を含む JSON を文字列にする `TO_JSON_STRING` と `FORMAT` | 1 つのノードの中。ただし、`-0.0` でありうる FLOAT64 の `TO_JSON_STRING` は、呼び出しごとに違いうる |

同じ式を 2 つのテーブルで計算し、値が等しいことに頼る要件は、上の表の下の 2 行の関数では証明できない。1 度だけ計算して保存し、次のテーブルでは保存した列を読む。

### 3.2 増分更新のテーブルの要件

増分更新のテーブルは、実行の前の内容によって結果が変わる。自分のテーブルを `CREATE TABLE IF NOT EXISTS` で作ってから書く操作（Dataform の operations）のテーブルも同じで、この節の「増分更新のテーブル」は、それを含む（操作に全件更新は無い）。Flowtract は、次の**すべての場合**について、要件と正常実行の証明を求める。

- テーブルがまだ無い（初回の作成）
- テーブルが在る（更新）
- 全件更新を求めた実行（プロジェクトが許しているとき）

依存閉包に増分更新のテーブルが複数あれば、その組み合わせのすべてである。1 つの場合だけの証明では、検証は成立しない。

要件の文の書き方は、ほかのテーブルと同じである。`post` の 1 つめの引数（入力のデータベース）で増分更新のテーブルの名前を引くと、**実行の前の内容**が得られる。まだ無ければ `none` である。2 つめの引数が、実行の後の内容である。

ノードが、後で作られるテーブルを読んで前回の結果を使うとき（`docs/translate-guide.md` の 5 章）は、`"<テーブル> (before)"` という名前のテーブルが、その内容である。これも、在る場合と無い場合のすべてについて証明を求める。
無い場合（最初の実行）は、読むノードが失敗するので、正常実行には反例があり、検証は成立しない。要件の文の命題は、証明できる。読む前にテーブルを無ければ作る文を送れば（同じ章）、最初の実行では行の無いテーブルを読むものとなり、正常実行も証明できる。
その内容についての前提は、この名前のテーブルについて書く。もとのテーブルが行を持ち越すなら、
生成されるモデルの `among` が、2 つの名前を同じ行に結び付ける。

全件更新を求めた実行かどうかは、要件の文からは分からない。`db "<テーブル>" = none` を条件にした文が述べるのは、初回の作成だけであり、在るテーブルの全件更新は含まない。`db "<テーブル>" = some old → …` の文は、更新だけでなく、在るテーブルの全件更新についても述べる。どちらの条件も無い文は、すべての場合に成り立たなければならない。

更新は前の内容を引き継ぐので、多くの要件には、前の内容についての前提が要る。前提は `Flowtract.Verify.stateSatisfies "<テーブル>" <性質>` と書く（`Flowtract.Verify.Cases` を import する。テーブルの名前は、文字列のまま書く）。

```lean
import Flowtract.Verify.Cases

open Flowtract Flowtract.GoogleSql.Core

def amountsArePositive (rows : Table) : Prop :=
  ∀ row ∈ rows, ∃ amount : Int, row[2]? = some (Value.int amount) ∧ 0 < amount

/-- 題名: 実行の前の金額は、すべて正の数である -/
def amountsPositiveBefore : AssumptionDef :=
  Flowtract.Verify.stateSatisfies "my-project.mart.orders_current" amountsArePositive

def amountsPositiveAfter : ReqDef :=
  { target := "my-project.mart.orders_current"
    columns := columns
    post := fun _before output => amountsArePositive output }
```

`columns` は、上の例と同じく、出力の列を述べる定義である。

- **この前提は、テーブルがまだ無い実行では、何も求めない。** 初回の作成は、前提に頼らずに証明する。
- 書かない前提は、補われない。Flowtract が加えるのは、テーブルが在るなら、SQL が作るのと同じ列と型を持つことだけである。重複が無いこと、NULL が無いことなどは、含まない。そのテーブルの内容だけについての性質は、`AssumptionDef` を直接書かず、`stateSatisfies` で述べる（2 つのテーブルにわたる性質は、3.3 節の `idsApart` のように `AssumptionDef` で書く）。テーブルがまだ無い場合が正しく扱われ、`stateSatisfies_holds` や `Program.after_every_run` をそのまま使える。
- **前提と同じことを、実行の後の行についての要件としても書く**（上の例の `amountsPositiveAfter`）。前の内容を作るのも、このパイプラインである。要件が作成、更新、全件更新のすべてで証明されて初めて、次の実行の前にも前提が成り立つと言える。要件にせず前提だけを書くと、その性質を壊す SQL の欠陥が、前提の陰に隠れる。
  例外は、SQL が保てず、外からしか分からないことである。例えば、前からの記録の時刻がこの実行より前であること（3.3 節の `recordsBefore`）や、このパイプラインより前に作られたデータの性質がある。
- **日付で絞る更新には、前の日付についての前提と、同じことについての要件と、入力の日付についての前提が要る。** 更新で `WHERE d >= DATE_SUB((SELECT MAX(d) FROM {{ this }}), INTERVAL 3 DAY)` のように読むと、`DATE_SUB` は、結果が西暦 1 年より前になる日付で失敗する。前の内容にそのような日付が無いことは、型からは分からないので、前提が無ければ、正常に終わることを証明できない（目標が偽になる）。
  「前の内容の日付は、どれも 1900 年以後である」のような前提を、`stateSatisfies` で書く。前の内容を作るのはこのパイプラインなので、「実行の後の日付も、どれも 1900 年以後である」を要件にもする。その証明には「入力の日付は、どれも 1900 年以後である」という前提が要る。`WHERE` の条件は、古い日付を除かないからである。最大の日付が 1900-01-01 なら 1899-12-29 の行も通り、作成の文には条件が無い。
  証明では、`DATE_SUB` が上のように副問い合わせの外にあれば `Rel.daysBack_above_safe` を、`(SELECT DATE_SUB(MAX(d), INTERVAL 3 DAY) FROM {{ this }})` のように中にあれば `Rel.daysBack_safe` を使う。どの行が残るかは `Rel.daysBack_mem` が述べる（`DATE_SUB` が外にある形）。前の内容に日付が 1 つも無ければ、1 行も残らない。2 つの例は、形式パッケージの `Flowtract/GoogleSql/Core/Cases/DateWindow.lean` にある。
  この期間より遅れて届いた行は読まれない。「元データのどの行も最終テーブルに在る」は、行がどれだけ遅れて届きうるかを限る前提が無ければ、更新の後には成り立たない。その前提だけでも足りない。
  テーブルが在って日付が 1 つも無いと、どんなに新しい行も読まれず、前の日付と比べる前提は、比べる相手が無いので、そのときいつも真になる。日付が NULL の元データの行も、条件が落とす。どれかが起こりうるなら、反例を書く。
  SQL を変えてよければ、`WHERE d IS NULL OR d >= COALESCE(DATE_SUB((SELECT MAX(d) FROM {{ this }}), INTERVAL 3 DAY), DATE '0001-01-01')` で、この 2 つは起こらない。日付が NULL の行は実行のたびに読まれるので、キーで更新しなければ重なっていく。この形に `Rel.daysBack_mem` は使えない。
- 報告は、実行の前の行についての前提を区別する。確認すべき前提の行に `About the rows of <テーブル> before the run` と書かれ（JSON では `stateBeforeRun`）、命題の `runs covered` は、テーブルが在る実行での証明が、そうした前提を使うかを述べる。その性質が要件にもなっているかは、報告は判定しない。

**何回も実行した後のこと。** 1 回の検証が示すのは、1 回の実行についてである。対象のテーブルの内容だけについての性質で、前提が「前の内容は性質を満たす」、要件が「後の内容も同じ性質を満たす」なら、定理 `Flowtract.Verify.Program.after_every_run` によって、成功した実行を何回重ねた後にも性質が成り立つことを導ける。それには、次のことも要る。 dbt の `copy_partitions` のように、途中で止まると一部のパーティションだけが置き換わる更新では、止まった実行を含めた定理 `Flowtract.Verify.Program.after_partial_copies` を使う（`Flowtract.Verify.Stopped`）。導けるのは、検証の対象のテーブルの、パーティション 1 つずつについての性質だけである。同じテーブルの行を変える `pre-hook` や `post-hook` があるときは、途中の内容がこの形にならないので、この定理は使えない。そのときは、残りうる内容を自分で述べて `Flowtract.Verify.Program.after_stopped_runs` を使う。上流のテーブルが `copy_partitions` で更新されるときの、その途中の内容についても、この定理は述べない。止まった実行のコピーのジョブが、次の実行の始まる時に、まだ動いていないことは、外部で確認する。失敗したノードだけの再実行（`dbt retry`）は対象に含まれず、閉包の全体を新しく実行する。テーブル全体でのキーの一意性は、止まった実行の後に崩れていることがあるので、それを前提に置くなら、次の実行の前に確かめる。

- どの実行も、検証したのと同じ SQL によること。SQL を変える前の実行については、何も述べない。
- 数え始める実行の前にテーブルが在ったなら、その内容が性質を満たすこと。SQL を変えた後の最初の実行でも同じである。
- どの実行でも、ほかの前提が成り立つこと。
- パイプラインの外から、テーブルが書き換えられないこと。

どれも、外部で確かめる。Flowtract は、この定理を自動では使わない。

途中で止まった実行（権限の不足、容量の上限、中断など）があっても、対象を 1 つの文だけが書くなら、同じ証明から、同じことが言える。定理は `Flowtract.Verify.Program.after_every_stop_once` で、条件 `program.writtenOnce = true` は計算で決まる。上に挙げたことのほかに、止まった実行の文が、次の実行の始まった後に書き終えないことも、外部で確かめる。対象を複数の文で書く場合と、テーブルの間の性質は、この定理では扱えない。

### 3.3 実行の時点を使う要件と前提

「直近 7 日の注文は、どれも出力に在る」のような要件は、実行の時点を基準にする。要件の文（`post`）と前提（`pred`）の中では、次の 2 つを使える。

- `RunMoment.now`: 実行の時点。1970-01-01 00:00:00 UTC からのマイクロ秒で、`Datum.timestamp` と同じ数え方である。
- `RunMoment.today`: その時点の、UTC での日付。1970-01-01 からの日数で、`Datum.date` と同じ数え方である。

指すのは、**最終テーブルを作る文を始める時点**である。ビューなら、それを読む文を始める時点になる。使わない要件と前提では、何も書かなくてよい。

実行の**ほかの文**の時点は、`RunMoment.nowOf "<文の名前>"` と `RunMoment.todayOf "<文の名前>"` で名指しする。文の名前は、`Goals.lean` のモデルの `clocks` に並ぶ名前である。ほかの名前を書くと、検証は、書ける名前を挙げて終了コード 3 で終わる。
どの文も 2000 年から 2099 年の間に始まり、先の文は後の文より後には始まらない。これは、どの証明目標にも仮定として入っている（`MomentsFit`）。作成者が前提に書く必要は無い。

```lean
/-- 題名: 直近 7 日の注文は、どれも出力に在る -/
def recentOrdersAreKept : ReqDef :=
  { target := "my-project.mart.recent_orders"
    columns := columns
    post := fun db output => ∀ orders, db "my-project.raw.orders" = some orders →
      ∀ row ∈ orders, ∀ at_ : Int, row[1]? = some (some (.timestamp at_)) →
        RunMoment.now - 7 * 86400000000 ≤ at_ → row ∈ output }

/-- 題名: どの注文の日時も、実行の時点より後ではない -/
def noOrderAfterTheRun : AssumptionDef :=
  { tables := ["my-project.raw.orders"]
    pred := fun db => ∀ orders, db "my-project.raw.orders" = some orders →
      ∀ row ∈ orders, ∀ at_ : Int, row[1]? = some (some (.timestamp at_)) → at_ ≤ RunMoment.now }
```

- 条件を別の定義に分けて書き、その中で `RunMoment.now` か `RunMoment.today` を使うなら、その定義の引数に `[RunMoment]` を加える。
- **時点を名指しする前提は、時点の範囲を狭めることがある。** たとえば、古い注文が在ると、上の前提は、それより前に始まる実行を除く。報告は、そうした前提のそれぞれに、そのことを添える（6 章）。
- どの要件の文にも使える補題を自分で書いているなら、その仮定の `s.post db t` は、どの時点についても述べる形（`∀ {_ : RunMoment} db t, …`）にする。前提が成り立つこと（`a.holds db`）を述べる自分の補題には、引数 `{_ : RunMoment}` を加える。どちらも `[RunMoment]` とは書かない。そう書くと、補題を使う所で、時点が見つからずに失敗する。
- 時点を名指しする文への反例には、名指しした文の時点を `days` か `times` に書く（5.1 節）。

**dbt の snapshot。** 記録の識別子 `dbt_scd_id` は、鍵と更新の時刻の MD5 である。新しい記録の識別子が、終わらせる記録の識別子と同じだと、MERGE は 1 つの行に 2 つの行を対応させ、失敗する。

| 設定 | 更新の時刻 | 正常に終わることの証明に要る前提 |
|---|---|---|
| `strategy='timestamp'`、または `updated_at` のある `strategy='check'` | データの列 | 識別子のもとの文字列で MD5 が衝突しないこと。`check` では、値が変われば `updated_at` も変わること |
| `updated_at` の無い `strategy='check'` | 差分を求める文を始めた時点 | MD5 が衝突しないこと。**実行の前の記録が、どれもその時点より前のものであること** |

2 行目の前提は、差分を求める文の時点を名指しする。最終テーブルの時点より前だと述べるだけでは足りない。

```lean
/-- 題名: 実行の前の記録は、どれも、この実行が差分を求め始める時点より前のものである -/
def recordsAreOlder : AssumptionDef := recordsBefore "my-project.mart.plans" (time := 3)
```

`recordsBefore` には `import Flowtract.Verify.Records` が、下の `intChars` には `import Flowtract.GoogleSql.Core.Lib.Cast.Write` が要る。

残りの 2 つの前提、「前からの行が履歴の表であること」と「MD5 が衝突しないこと」は、次のように書ける。前者（下の `historyKept`）は、snapshot が自分で保つべき性質なので、実行の後の行についての要件としても書き、証明する（3.2 節）。鍵が INT64 で、列が `member_id`、`plan_code`、`dbt_scd_id`、`dbt_updated_at`、`dbt_valid_from`、`dbt_valid_to` のときの例である。INT64 の鍵を文字列にしたものは `String.ofList (intChars n)`、STRING の鍵なら、その文字列である。

```lean
open Snapshot (recordId idText)

/-- 題名: 識別子は鍵と時刻から作られ、重複せず、1 つの鍵の有効な記録は 1 つまでである -/
def historyKept : AssumptionDef :=
  stateSatisfies "my-project.mart.plans" fun rows =>
    (∀ r ∈ rows, ∃ n u, r[0]? = some (Value.int n) ∧ r[3]? = some (some (.timestamp u)) ∧
      r[2]? = some (some (.str (recordId (String.ofList (intChars n)) u)))) ∧
    (rows.map (·[2]?)).Nodup ∧ ((rows.filter fun r => decide (r[5]? = some none)).map (·[0]?)).Nodup

/-- 意味: 行の鍵（列 0）と時刻 `u` から作る識別子の、もとの文字列。どちらかが無ければ、なし。 -/
def keyText (u : Row → Option Int) (r : Row) : Option (List UInt8) :=
  match r[(0 : Nat)]?, u r with
  | some (some (.int n)), some u => some (idText (String.ofList (intChars n)) u)
  | _, _ => none

/-- 意味: 記録の時刻（列 3）。 -/
def timeOf (r : Row) : Option Int := match r[(3 : Nat)]? with | some (some (.timestamp u)) => some u | _ => none

/-- 題名: 識別子のもとになる文字列のうち、実際に現れるものの中では、MD5 が衝突しない -/
def idsApart : AssumptionDef :=
  { tables := ["my-project.raw.members", "my-project.mart.plans"]
    pred := fun db => Hash.NoCollision Hash.md5
      (((db "my-project.raw.members").getD []).filterMap (keyText fun _ => some (RunMoment.nowOf (stagingOf "my-project.mart.plans"))) ++
        ((db "my-project.mart.plans").getD []).filterMap (keyText timeOf)) }
```

ほかに、snapshot の問い合わせの行で、鍵が重複しないことも前提に要る（`membersUnique` のように、入力テーブルについて述べる）。`idsApart` は、snapshot のテーブルがまだ無い実行については何も述べない。その実行が正常に終わることには、要らない。

`time` は、記録の時刻の列（`dbt_updated_at`）の番号で、先頭が 0 である。1 行目の設定では、この前提は要らず、時点の問題になる文が無ければ書いても終了コード 3 になる。`unique_key` が一覧で書かれているか、`dbt_valid_to_current` がある snapshot では、差分を求める文の名前の `@after@0` が `@after@1` になることがある（Flowtract が、NULL の鍵の扱いを表す変数の文を前に加えるため）。そのときは `(staging := "…")` を加える。名前は、終了コード 3 の診断に並ぶ。

識別子が違うことは `recordsBefore_apart`（`updated_at` があるときは `Snapshot.recordId_inj`）から、dbt の式が `Snapshot.recordId` を求めることは `Snapshot.idOf_eval` から出る。`strategy='timestamp'` では、終わっていない記録の `dbt_valid_from` が `dbt_updated_at` と同じであることも、前提に述べる。

「1 つの鍵の有効な記録は多くても 1 つ」は、どちらの方法でも `Snapshot.one_open` から出る。証明の順は、差分を求める文の行について、識別子と、新しく入れる行の鍵がそれぞれ重複しないことを示し、`Merge.by_key` で MERGE が失敗しないことを、`Snapshot.one_open` でその後の表を示す、である。snapshot を読むテーブルが対象のときは、そのまま次の文へ進む。

`unique_key` が 1 つの snapshot では、この順を 2 つの補題がまとめて済ませる（`Flowtract.GoogleSql.Core.Merge.SnapshotSteps`）。記録と、問い合わせの行を、それぞれ構造体で書き、行への変換を関数で与える。`Snapshot.staged` は、差分を求める文の行が、新しい記録と、終わらせる記録に、ちょうど分かれることを、`Snapshot.merge_steps` は、MERGE の後のテーブルも記録のリストで、1 つの鍵の有効な記録が多くても 1 つであり、在るはずの記録がすべて在る（`Snapshot.Kept`）ことを述べる。ただし、前からの記録と識別子が同じ新しい行は、MERGE が追加しない。終わった記録と同じ鍵と時刻の行がもう 1 度来ると、そうなる。
「どの顧客にも、今の値の有効な記録がある」のような要件には、そのような行が来ないという前提が要る。例は、形式パッケージの `Flowtract/GoogleSql/Core/Cases/SnapshotMerge.lean` にある。どれも `Flowtract.Verify.Toolbox` から使える。

| snapshot の設定 | `Snapshot.staged` | `Snapshot.merge_steps` |
|---|---|---|
| `hard_deletes: invalidate` | 使えない | 使える（一時テーブルの行について、別に示す） |
| `hard_deletes: new_record` | 使えない | 使えない |
| `dbt_valid_to_current` | 形が合うかを確かめていない | 使えない |
| `unique_key` が一覧か、問い合わせの列でない式 | 形が合うかを確かめていない | 使えない |
| FLOAT64 か配列の列がある | 問い合わせの行については使える | 使えない（目標が `Closure.StoredSteps` になる。`Merge.steps_stored` を使う） |

使えないときは、上の順で証明する。

### 3.4 行が期限で消えるテーブル

途中のテーブルや入力テーブルの古い分割の行が期限で消えるとき（docs/settings.md の「期限」）、「入力の注文がすべて出力に在る」は成り立たない。「直近の日の注文は、どれも出力に在る」は証明できる。日ごとの分割で期限が 30 日なら、要件は次のように書ける。

```lean
/-- 意味: 日付 `d` が、実行の日の 28 日前以降で、日ごとの分割を持つ最後の日（2159-12-31）までにあること。 -/
def Recent [RunMoment] (d : Int) : Prop := RunMoment.today - 28 ≤ d ∧ d ≤ 69395
```

反例の報告は、実行時の文脈（`executionContext`）に、期限のある表の名前を挙げる。その行は、表を読む場所ごとに別々に消えていてよい。どの場所でどの行が消えているかは証明の中にあり、報告には印刷しない。ある文で消えていた行が、後の文では在る実行も含む。BigQuery では、行が削除された後、いまのテーブルを読む文は、文がその行を書かない限り、それを見つけない。そのため、実際には起こらない反例と、それだけが理由で証明できない要件がありうる。反例がこれに基づくかは、報告には示さない。Lean の証拠から分かる。BigQuery の 1 つの問い合わせが、その中でこのような違いを見せうるかは、確認していない。

証明では、`Flowtract.GoogleSql.Tree.Kept` の次の定義と定理を使う（名前の前に `Flowtract.GoogleSql.Tree.Aging.` が付く）。

| 名前 | 何か |
|---|---|
| `survivors` | 証明目標の計画の中の、期限のあるテーブルを読む部分。長い条件式の代わりに書く |
| `survivors_mem` | 期限に達していない分割の行は、必ず読まれる |
| `survivors_from` | 読まれる行は、どれもテーブルの行である |
| `survivors_risks` | この部分は、エラーになりうる計算を加えない |
| `stays_day` | 日ごとの分割で期限が n 日なら、文を始めた日の n - 2 日前からの日の行は、期限に達していない（期限は、分割の日の始まりから数える。docs/settings.md の「期限」） |
| `stays_before` | 後の文の時点で期限に達していない行は、前の文の時点でも達していない |

`RunMoment` は最終テーブルを作る文の時点なので、途中のテーブルの行については `stays_before` で移す。文の順は、目標の前提の `ordered` にある。

### 3.5 実行の間にも書かれる入力

外部の入力テーブルは、パイプラインの実行の間にも書かれうる。複数の文が同じ入力を読むなら、読んだ内容は、文ごとに違うことがある。Flowtract は、同じだとは仮定しない。

要件を書くときに考えるのは、内容が同じかどうかではなく、**その要件にとって、どの文が読んだかの区別が要るか**である。`mart.customers` と `mart.sales` の 2 つが `raw.orders` を読むとき、次のようになる。

| 要件 | 書き方 | 理由 |
| --- | --- | --- |
| 出力の注文番号は NULL でなく、金額は正の数である | 入力を引かない | 出力だけについて述べている |
| 出力のうち番号が 1000 より小さい注文は、注文のテーブルに、同じ金額で在る。その注文は、もう加わらず、変わらない（前提 `fixedRows`） | `raw.orders` と書く | どの文が読んだ内容と比べても成り立つ |
| 売上の合計は、注文の金額の合計に等しい | `raw.orders@mart.sales` と書く | どちらの文が読んだ注文と比べるかで、結果が変わる |

これらと、前提のもとでテーブルの名前だけを使う要件（移した注文は、もう変わらない）を書いた例は `testdata/shop/readings/` にある。

**読み取りの名前。** データベース `db` から入力を引くときの名前である。どれも、プロジェクトからの完全な名前で書く。

| 入力を読む文 | 名前 |
| --- | --- |
| 対象の依存閉包の中で、どの実行でも 1 つまで | `raw.orders`（テーブルの名前だけ） |
| 複数のノードが読む | `raw.orders@mart.sales` のように、読むノードを付ける。最後に読む文も同じ |
| 1 つのノードの中に複数ある | `raw.orders@ops.load/mart.log` のように、その文が書くテーブルも付ける |
| そのうち、同じテーブルを書く文が複数ある | `raw.orders@ops.load/mart.log(1/2)` のように、何番目かも付ける |

増分更新のノードの作成、更新、全件更新は、1 回の実行にどれか 1 つである。それぞれが入力を 1 度だけ読むなら、名前は同じである。更新だけが 2 度読むなら、作成は `raw.orders@mart.log/mart.log`、更新は `raw.orders@mart.log/mart.log(1/2)` と `(2/2)` のように、場合によって名前が違う。その場合に起こらない読み取りの行については、何も言えない。反例のデータで、テーブルの名前だけの行が、その実行で起こらない読み取りの行になっていると、反例は確認されず、`the plain name of an input stands for a reading that does not happen in this run, or the data do not say enough …` という理由が出る。入力を読む文が 1 つも無い場合では、テーブルの名前だけの名前も、宣言に合うどんな内容でもありうる。

スクリプトの `IF` の分岐にある文の読み取りも、その分岐に入らなかった実行を含めて、いつも 1 つに数える。だから、テーブルの名前だけで書いた要件は、実行されなかった文が読むはずだった内容と比べても、成り立たなければならない。それでは強すぎるときは、比べたい文の読み取りの名前（例えば `raw.orders@mart.sales`）で書く。反例では逆に、実行されなかった文の読み取りは、起こる読み取りに数えない。

1 つの SQL の文は、入力を 1 度だけ読むものと数える。`MERGE` の条件や値の副問い合わせが同じ入力を引いていても、読み取りは 1 つである。`FOR SYSTEM_TIME AS OF` で決まった過去の時点を読む文は、現在の内容の読み取りには数えない。

名前の一覧は、対象について `flowtract translate` を実行すると、答えの `readings` にある。そこに無い入力は、テーブルの名前のままである。

名前は、対象ごとに決まる。同じ読み取りが、ある対象では `raw.orders`、別の対象では `raw.orders@mart.sales` になりうる。複数の対象で共有する定義は、名前を引数にし（`def uniqueOrders (r : String) : AssumptionDef := everyRead [r] …`）、対象ごとに定数を 1 つ書く。

- 複数の文が読む入力では、テーブルの名前だけの `raw.orders` は、その場合（作成、更新、全件更新）に起こる読み取りのどれか 1 つの内容を指し、どれであるかは決まっていない。だから、この名前を使った要件は、どの読み取りと読んでも成り立つときにだけ、証明できる。`everyRead` で読み取りのすべてについて述べた前提は、この名前にも効く。既定で最後の読み取りになることは無い。
- 後から、同じ入力を読む文を加えると、`raw.orders` だけで書いていた要件は、証明できなくなることがある。黙って別の読み取りを指すようになることは無い。
- `(1/2)` のように順番で見分ける文は、**順番を入れ替えると、名前の指す文も入れ替わり、Flowtract はそれに気づけない。** 作業パッケージ、`check`、報告は、名前の横に、それが指す文の位置と最初の行を示すので、見比べる。

**読み取りの間の関係が要るとき。** 要件に要る、いちばん弱い前提を選ぶ。どれも、実際の運用で成り立つことを、外部で確かめる。`rs` は、読み取りの名前の一覧である。どれも、型 `AssumptionDef` の定数として書き、要件体系の前提に挙げる。

```lean
import Flowtract.Verify.Reads

def uniqueOrders : AssumptionDef :=
  Flowtract.Verify.everyRead ["raw.orders@mart.customers", "raw.orders@mart.sales"] fun rows => (rows.map (·[0]?)).Nodup
```

| 前提（`Flowtract.Verify.Reads` を import する） | 述べること | 例 |
| --- | --- | --- |
| `everyRead rs P` | どの読み取りの内容も `P` を満たす | 注文番号は、いつ読んでも重複しない |
| `fixedRows rs f` | `f` が真の行は、どの読み取りでも同じ | 30 日より前の注文は、もう変わらない |
| `rowsOnlyAdded rs` | 一覧の順に、行が加わるだけである | 書き足すだけの、出来事の記録 |
| `unchanged t rs` | どの読み取りも同じで、`t` がその内容を指す | 夜間に 1 度だけ書かれるテーブル |

`rowsOnlyAdded` の `rs` は、実際に読まれる順に書く。順序が実際と合うことも、前提の一部である。

前提が、複数の文の読む入力を、テーブルの名前だけで挙げていると、終了コード 3 で断り、読み取りの名前を示す。例外は、`unchanged` のように、読み取りのすべても挙げている前提である。読み取りでない `raw.orders@…` を挙げたときも、3 で断る。読む文が 1 つに減ったときは、テーブルの名前だけでよいことを示す。どの文も読まないテーブルや、名前を書き誤ったテーブルを挙げたときも 3 である。

前提は、実行の前から在る行についてだけ書ける。同じ実行の文が、読むより先にそのテーブルに書くか、書いたかもしれないなら、その読み取りを挙げた前提は、書くものの名前を挙げて 3 で断る。その行がどのようなものかは、書く文で決まるからである。書くことが先と決まっていても、順序が決まらないだけでも、同じである。書くのは、同じノードの前の文、閉包のほかのノード、閉包の外の操作やノード、dbt のフックのどれでもよく、テーブルやビューを丸ごと作る文も数える。ノードが実行をまたいで持つ自身のテーブルに、閉包の外の要素が書くときも、同じである。

| だれがいつ書くか | 前提 |
| --- | --- |
| 必ず後に、行を書く（書く要素が、読むノードに依存する。dbt の `on-run-end`） | 書ける |
| 必ず後に動くが、その名前を、ビューか外部テーブルにしうる | 3 で断る。次の実行は、それを通して、その実行がほかの所に書いた行を読みうる |
| 対象がビューで、その読むテーブルに、だれかが書く | 3 で断る。ビューは、実行の後のいつ読まれるかが決まらないので、どの書き込みも先とする |
| 先に書くか、順序が決まらない | 3 で断る |
| 前後の文を持つノードだけが書くログ（`INSERT`）を、そのノードが読む | 書ける。テーブルの名前は、ノードが書く前の内容を指す。書いた行は SQL から導かれる |
| することのすべては文から分からない要素がある（手続き、計算で作る文など） | 書ける。要素の名前が、外部で確認する前提に挙がる |

断られたときの道は 3 つある。テーブルを作る文を、プロジェクトのノード（モデル）にして依存先に宣言すれば、行は SQL から導かれる。どんな行があっても成り立つ要件にすれば、前提は要らない。行を書く要素なら、読むノードを依存先に宣言して（dbt のフックなら `on-run-end` に移して）、後に動くようにする。最後の道は、次のときには無い。対象がビューのとき（行をテーブルに保存すれば、対象はビューでなくなる）。要素がビューか外部テーブルを作るとき。

後に動くことは、読むノードと書く要素の間の、宣言された依存に入る要素を、すべて動かす実行について言う。間に入る要素は、警告が名前を挙げる。選んだ要素だけの実行がそれを省くと、順序は保たれないことがある。

前提を書かなくても、閉包の読むテーブルに書く要素は、警告が名前と順序とともに挙げる。`on-run-end` のフックのように、後に動く要素だけがテーブルやビューを作るなら、最初の実行にはそれが無く、その実行は失敗する。警告は、実行の前からテーブルが在ることの確認を求める。プロジェクトの外の誰かが、入力の名前に、この実行の書くものを見せるビューを作っていることは、成果物からは分からない。外部で確認する前提（閉包の外からの干渉が無いこと）に入る。

`instruct --task prove`、`check --artifact proof`、`verify` は、どれも同じに断る。

**対象が中身を持ち越すテーブルのとき**。増分モデルなどのテーブルを、閉包の外の要素（`on-run-start` のフック、先に動く操作、順序の決まらない要素）が、無ければ作りうるなら、対応範囲外（4）として、要素の名前を挙げて断る。`CREATE TABLE IF NOT EXISTS` も、行を入れて作る文も、同じである。先に作られると、最初の実行でも更新の処理が動き、テーブルの列はクエリの列と違いうるからである。その文を除けば、テーブルはノード自身が作る。

**実行が自分で書いた行は、前提にできない。** 同じ実行のより前の文が書いたテーブルを読む読み取りの名前を、作成者の前提が挙げていると、終了コード 3 で断り、文の場所を示す。書いた文とは、同じノードの文、読むノードが待つほかのノードの文、どのモデルよりも先に動くフックである。証明目標は、その読み取りがどんな行を見つけることも許すので、行の性質を前提にすると、パイプラインが作るデータを仮定することになる。直し方は 3 つある。

- 前提を、最初の書き込みより前の読み取りの名前で述べる。実行の前からある行についての前提として、受け付ける。
- そのような読み取りが無ければ、書き込みより前に、必要な行を一時テーブルに読む。
- 後の文が見つける行そのものが要件に要るなら、テーブルを読み直さず、書いた行を求める問い合わせから読む。

過去の版（`FOR SYSTEM_TIME AS OF`）を実行の中で計算する時点で選ぶ読み取りも、書いた後なら断る。1 日前の時点でも同じである。Flowtract は、時点が書き込みより前かどうかを決めない。先に書いたかどうかが順序から決まらない読み取りについての前提は断らず、どちらの場合にも成り立つ必要があると報告する。

対象がビューのときは、実行の後に対象を読む問い合わせも、入力を読む文の 1 つに数える。その読み取りの名前は `raw.orders@mart.view` である。例えば、`mart.view` と、その上流の `mart.customers` がどちらも `raw.orders` を読むなら、読み取りは `raw.orders@mart.customers` と `raw.orders@mart.view` の 2 つになる。マテリアライズドビューでは、それを計算する文の読み取りがもう 1 つあり、`raw.orders@mart.view/refresh` である。

要件の文が引く名前は、次のどれかである。ほかの名前は、終了コード 3 で断り、使える名前を示す。

- 入力と、その読み取り。
- 実行の前から在る、増分更新のテーブルの内容。
- 宣言してあるのに、SQL のどの文も読まないテーブル。例えば「返金済みの注文は出力に無い」という要件が `raw.refunds` を引き、SQL が結合を忘れているときである。このテーブルも証明目標の入力になる。要件は、どんな行があっても成り立つときにだけ証明できる。反例は、このテーブルの行も `inputs` に書く。報告は、要件の横に `unreadTables`（文の報告では `table not read`）を付け、結合の書き忘れを疑うよう述べる。作成者の前提は、このようなテーブルについて述べられない（3）。前に使えていた前提がこの理由で断られたら、SQL から結合が消えていないかを確かめる。要件がこのようなテーブルを新しく引くと、モデルの入力が増えるので、対象のどの証明目標も変わる。

断られる名前には、途中で作るテーブル（`mart.customers`）が含まれる。それについての要件は、元になる入力について書く。対象そのものの行は、データベースからは引かず、文の引数の出力で述べる。

名前を定義から読めないことがある。一覧や項目から取った名前、式を埋め込んだ文字列（`s!"…"`）などである。そのときは断らず、要件の横に `tableNames`（文の報告では `names of tables`）を付ける。名前が入力のものかを確かめていない、という印である。確認された反例にも付く。その反例は、名前の書き誤りだけから生じていることがある。1 つのテーブルにつき 1 回ずつ、名前を文字列か `++` でつないだ文字列で書けば、確かめられる。

反例の `inputs` には、読み取りの名前のそれぞれと、テーブルの名前だけのものの、どの内容も書く。テーブルの名前だけのものの行は、読み取りのどれか 1 つと同じにする。報告は、反例の表の横に、その名前が指す文を示す（`inputsReadBy`、`read by`）。順序を宣言せずに読む読み取りが 2 つ以上あり、互いの順序が結び付いていないときは、反例の説明（`context`）がそれを述べる。その反例は、どの実行にも無い組み合わせによることがある。前提の充足可能性の証拠も同じである。

どの読み取りについての要件か、業務の言葉から決まらないときは、選ばずに、業務の担当者に尋ねる。外部の AI への規則は `nameTheReading` である。

### 3.6 タイムゾーン

TIMESTAMP の値は 1 つの瞬間であり、それが何日かは、時間帯によって変わる。「注文の日」がどの時間帯の日かは要件の一部なので、要件と SQL の両方に書く。

| SQL の書き方 | 時間帯 | 加わる前提 |
|---|---|---|
| `DATE(ts, 'Asia/Tokyo')`、`CURRENT_DATE('Asia/Tokyo')`、`TIMESTAMP '2026-01-01 00:00:00+09:00'` | 書いた時間帯 | 無し。型の変換（`CAST(ts AS STRING FORMAT … AT TIME ZONE …)` など）や、配列や STRUCT の中の定数が文にあるときは、時間帯を書いてあっても、既定が UTC であることの確認が、「時間帯の欠けたところがあるときだけ関わる」という但し書き付きで加わる |
| 同じスクリプトの前の方に `SET @@time_zone = 'Asia/Tokyo'` があり、文には書いていない | `SET` の時間帯 | 無し。ただし、`SET` より前に `@@time_zone` を読む文があれば、次の行の前提が加わる（`IF` などの条件の下の `SET @@time_zone` は断る） |
| どちらも無い `DATE(ts)`、`CURRENT_DATE()`、`CAST(ts AS STRING)` | BigQuery の既定の UTC | プロジェクト、組織、ジョブが、別の既定を設定していないこと。対象がビューなら、ビューを読む側もそうであること |
| 文のどこかに DATETIME がある | 書いた日時のまま | プロジェクトと組織が、別の既定を設定していないこと。関わるのは、DATETIME を文字列で書くか、文字列から変換するとき（`DATETIME '2026-01-01 09:00:00'`、`PARSE_DATETIME`）だけである。公式文書が、既定の設定に影響される書き方として挙げているため。前に `SET @@time_zone` があっても加わる |
| 時間帯の要らない計算（TIMESTAMP の比較、`TIMESTAMP_ADD`、`TIMESTAMP_DIFF` など） | ― | 無し |

- **上の 3 行目の前提を無くすには、時間帯を SQL に書く。** ビューでも同じである。別の既定を設定しているプロジェクトでは、必ず書く。書かなければ、前提が成り立たず、検証の結果を使えない。
- UTC からの時差（`+09:00`）、`UTC`、`Asia/Tokyo` では、これから先の年も含めて値が決まる（`Asia/Tokyo` は、1888 年より前と、日本に夏時間のあった 1948 年から 1951 年の大部分を除く）。
- 夏時間のある時間帯（`America/New_York` など）で値が決まるのは、製品が時計の進み方を述べている年までである（遅くとも 2026 年。`docs/translate-guide.md` の「時間帯について」）。規則は、国が変えることがある。
  それより後の日付については、UTC の日付と 1 日より多くは違わないことと、1 つのノードの中では同じ瞬間が同じ日付になることだけを使える。日付そのものを述べる要件は、証明できない。

要件の文では、`Datum.timestamp` は 1970-01-01 00:00:00 UTC からのマイクロ秒、`Datum.date` は 1970-01-01 からの日数である。日本の日付は、9 時間を足してから 1 日のマイクロ秒で割ると求まる。

```lean
/-- 意味: 時刻 `t` の、日本での日付。 -/
def tokyoDay (t : Int) : Int := (t + 32400000000) / 86400000000

/-- 題名: 注文の日は、注文の時刻の日本での日付である -/
def orderDayIsTokyoDay : ReqDef :=
  { target := "my-project.mart.order_days"
    columns := [⟨"ordered_at", .timestamp⟩, ⟨"order_day", .date⟩]
    post := fun _ output => ∀ row ∈ output, ∀ t : Int,
      row[0]? = some (some (.timestamp t)) → row[1]? = some (some (.date (tokyoDay t))) }
```

- SQL の `DATE(ts, 'Asia/Tokyo')` がこの値になることは、定理 `Flowtract.GoogleSql.Core.TimeFact.dateAt_tokyo` が述べる。1952 年からの時刻について使えるので、古い時刻がありうるなら、入力についての前提か SQL の条件で除く。
- 実行の日を日本の日付で述べるには、`tokyoDay RunMoment.now` と書く。`RunMoment.today` は UTC の日付であり、日本の 0 時から 9 時までは前の日を指す。

## 4. 証明目標と作業パッケージを作る（手順 5）

```
flowtract instruct --task prove \
  --framework dataform --dialect googlesql --engine bigquery \
  --project flowtract --compiled compiled.json \
  --target my-project.mart.valid_orders \
  --out flowtract/Shop
```

（dbt では、`--compiled <target>`、`--compiled-incremental <target>`、`--compiled-full-refresh <target>`。）

`--out` のディレクトリに、3 つのファイルを書く。

| ファイル | 内容 |
|---|---|
| `<goals の最後の部分>.lean`（例: `Goals.lean`） | **生成された Lean のモジュール。** 今回の SQL の形式モデル（`model`。増分更新のテーブルや、複数の文で作るテーブルがあれば `program`）と、命題ごとの証明目標の定義（`«R-01.amounts-positive».post`）、その前提が同時に成り立ちうることの目標（`….post.sat`）。1 行目は、生成物の印である。**編集しない。** プロジェクトのソースの中の、`goals` の名前のモジュールになる場所に置く |
| `flowtract-work-package.json` | 作業パッケージ（形式 `flowtract-work-package/4`）。出力の列と SQL との違い（`outputColumns`）、増分更新のテーブルとその列（`model` の `tablesThatKeepTheirContent`）、文について外で確認する前提（`model` の `statementPremises`。`verify` の報告と同じもの）、目標、要件の文と前提の本文、使える定義と補題、対応している関数と型の組の表（`functions`）、読み取りが外での確認を求めること（`warnings`）、規則、識別情報 |
| `FLOWTRACT-INSTRUCTIONS.md` | Lean 4 は知っていて Flowtract は知らない外部の AI が読む文章。最初に、行番号の付いた目次がある。第 1 部が作業に要るもの、第 2 部が引くための参照。目標、形式モデル、プロジェクトの文、形式パッケージの定義、補題、規則、確かめ方 |

**説明の文章に入っているもの、入っていないもの。**

- **形式パッケージの定義**: 証明目標の定義（`postGoal`、`successGoal`、`runGoal`、`satGoal`、`satShown`）と、下の補題の文が、直接に、またはほかの定義を通して使う
  形式パッケージの宣言を、ソースに書かれたとおりに載せる（機械的に求めた推移閉包。Lean の配布物の宣言は載せない）。
  **SQL の関数 1 つずつの意味と、少数の集計関数の意味は、文章には載せない。** 大部分を占めるが、読むのは SQL が呼ぶ関数だけだからである。文章は、それがあるモジュールの名前を挙げる。
  本文は、作業パッケージの `definitions` と、形式パッケージのソースにある。ほかの定義は、載っている定義に現れるなら、それ自体も載っている。
- **よく役に立つ補題**（`Flowtract.GoogleSql.Core.Lemmas` ほか）: 証明済みの一般的な補題。文書コメントと、Lean が表示する文だけを載せる（証明は載せない）。
  内容を保つテーブルについての補題は、そのようなテーブルのあるモデルのときだけ、文章に載せる。
- **宣言スキーマ**: 今回読んだ値を Flowtract が書き出したもの（そう明記してある）。プロジェクトのソースそのものではない。
- **載っていないもの**は、「Not available or not printed」の節に並ぶ: Lean の配布物の宣言、一覧にない形式パッケージの補題、
  プロジェクトの文が参照していて載せられなかった宣言（あれば、名前が並ぶ）。
- **外部のパッケージ（Mathlib など）の定義と補題は、載らない。** 作業パッケージが載せるのは、形式パッケージの定義と補題である。
  プロジェクトの文が使う定義で、ほかのパッケージが定めるものは、`definitionsNotIncluded` に、名前・モジュール・ライブラリが並ぶ。
  どこにあるかが分かるので、`usable` は偽にならない。プロジェクトの lakefile が
  ほかのパッケージを要求していれば、証明は、それを import して使える（7 章）。
- 確かめるためのコマンドは、`instruct` に書かれたとおりのオプションで載る。**相対パスは、`instruct` を実行したディレクトリからの相対である**
  （Flowtract は、そのディレクトリを記録しない）。

- `--out` が無ければ、作業パッケージ（`--format json`）か説明の文章を標準出力に出し、ファイルは書かない。
- 既にあるファイル: **Flowtract が生成したままで、誰も変更していないファイルだけが、`--overwrite yes` が無くても、次の実行に置き換えられる。**
  `instruct --out` が書く 3 つのファイルは、どれも、1 行目が生成物の印で、2 行目以降の全体の SHA-256 を持つ
  （生成されるモジュールは Lean のコメント `-- GENERATED BY FLOWTRACT. … Content: <SHA-256>`、作業パッケージは JSON の最初のメンバー
  `"generated": "GENERATED BY FLOWTRACT. … Content: <SHA-256>"`、説明の文章は HTML のコメント `<!-- GENERATED BY FLOWTRACT. … Content: <SHA-256> -->`）。
  既にあるファイルの 1 行目が、そのファイルの残りの内容に対する印の行であるときに限り、「変更されていない」と判定する。だから、**同じ `--out` への
  2 回目の `instruct` は、3 つのファイルを、誰も変更していなければ書き直す。** 1 行でも変更・追加・削除された
  ファイル、1 行目だけが印であるファイル、そのほかの既存のファイルが 1 つでもあれば、**`--overwrite yes` が無ければ、どのファイルも置き換えず、何も書かずに終わる（3）。**
  コメントの印だけを頼りに、利用者の変更を上書きすることは無い（変更した内容のハッシュ値を、自分で 1 行目に書いた場合は、区別できない）。
  `--out` を付けずに標準出力に出す作業パッケージと説明の文章には、印の行は無い。`verify --out` の報告、`--save-result` の保存結果（6.1 節）、`translate --out` の変換の結果のファイルも、同じ印を 1 行目に持ち、同じ規則で書き直される。
- **人が書いたソースと、人が手を入れた生成ファイルは、`--overwrite yes` があっても置き換えない。** 出力先はプロジェクトの中のディレクトリでもよいが、そこに、出力と同じ名前で、生成したままでないファイルがあれば、
  何も書かずに終わる（3）。プロジェクトと、ローカルのパスで要求したパッケージの中のファイルが対象である。要らなくなったファイルなら削除するか名前を変え、残すなら別の出力先を指定する。
  場所は、リンク、Windows の短い名前、大文字小文字の違いをたどった、実際の場所で見分ける。
- 改行を CRLF に変換したファイル、先頭に BOM を付けたファイルは、変更されたファイルである（Git の改行の自動変換を使うなら、生成されたファイルを対象から外す。すでに変換されたファイルは、人が手を入れていなければ、削除してから `instruct` をもう一度実行する）。
  プロジェクトのディレクトリそのもの、`flowtract.toml`、ライブラリのディレクトリ、`.lake`、ビルド領域（`.flowtract`）、`--compiled…` が指す場所には、書かない。
- **生成されたモジュール（`Goals.lean`）を Git で管理してよい。** それは、レビューと参照のための資料である。検証のときには、目標は、必ず今回の入力から
  作り直され、定理の型と比べられる。
- 終了コード 0 は「作業パッケージを出した」で、検証ではない。出力の最初に、そう書いてある。
- `prove` のほかに、`formalize`・`amend`・`repair --artifact requirement` がある（上の「要件を書く作業のパッケージ」）。これらに成果物（`--compiled`）を付けると呼び出し方の誤り（2）、`repair --artifact proof` は対応範囲外（4）である。
- 作業パッケージは、依存の情報が得られないものを「無い」とは扱わない。得られないものがあれば、`usable` が偽になり、何が得られなかったかが並ぶ。

**生成されたモジュールは、検証の入力ではない。** `verify` は、目標をコンパイル成果物から作り直し、定理の型がその目標であるかを Lean のカーネルで比べる。
古いモジュールや、書き換えたモジュールに対して書いた証明は、型が今回の目標と一致しないので、「証明されていない」になる（1）。

## 5. 証明を書く（手順 6）

`proofs` のモジュールに、生成されたモジュールを import して、定理を書く。命題 1 つにつき、2 つの定理が要る。

```lean
import Shop.Goals

theorem amountsPositive_proof : Shop.Goals.«R-01.amounts-positive».post := by
  ...
theorem amountsPositive_sat : Flowtract.Verify.satShown Shop.Goals.model [] [] .filled := by
  ...                                     -- 行のある入力テーブルでの証人

def Shop.evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "R-01.amounts-positive"
      proof := `amountsPositive_proof
      witness := `amountsPositive_sat } ]
```

**1 つのプロジェクトに最終テーブルがいくつもあるとき。** `systems` に対象ごとの要件体系を、`evidence` にすべての対象の証拠を並べてよい。検証は `--target` の要件体系だけについて行い、
ほかの対象についての証拠は使わず、その件数だけを報告に書く。命題の識別子がほかの要件体系にだけあれば、ほかの対象の証拠と分かる。正常実行の証拠と、識別子が重なる命題の証拠では
区別できないので、`target := "<対象の完全な名前>"` を書く。書かなければ、この対象の証拠として扱い、目標の証明でないとされる。
証明目標のモジュール（`goals`）の名前は、`flowtract.toml` に 1 つしか書けない。対象ごとに別の名前のモジュールを使い、`instruct` を動かす前に、その対象のものに書き換える。`verify` では、書かれているのがほかの
対象のモジュールでも判定は変わらず、証明目標のモジュールがこの実行のものと違うという注記が出る。証明のモジュールは、どの対象の検証でもすべてビルドされるので、1 つの対象の証明がビルドできないと、ほかの対象も検証できない（3）。
これを避けるには、対象ごとに Lean のプロジェクトを分け、共通の定義とスキーマをローカルのパッケージに置く。

**「証明済み」が及ぶ範囲。** 出力についての命題の「証明済み」は、形式モデルで成功する実行について述べる。正常実行も証明されて初めて、SQL の
どの実行にも及ぶ。エラーが起こりうるままでは、モデルには失敗しか無いのに、実際のエンジンが成功することがある（失敗しうる式の列を誰も
読まないときなど）。その結果については、何も保証しない。検証が成立するのは、両方が証明されたときだけである。

**正常実行の要件（Flowtract が加える）。** どの要件体系にも、Flowtract が要件 `flowtract:normal-execution` を 1 つ加える。条件 1 つと命題 1 つを持ち、書く必要は無く、外すことも、同じ識別子を要件や命題に使うこともできない（3）。要件一覧と要件詳細には、Flowtract が加えた要件としてほかの要件と同じ形で出る。業務の目的・目標・手段には結び付けない。命題は次のとおりである: 「宣言スキーマと、要件体系に明示されたすべての前提
（共通の前提と、各命題の前提を重複なく並べたもの）を満たすどの入力でも、パイプラインの実行は成功して終わる（実行時エラーも、結果の無い実行も無い）」。
**これが証明されなければ、ほかの命題がすべて証明済みでも、検証は成立しない（1。理由のコードは `normalExecutionNotProved`）。**
作成者の命題が 1 つも無い要件体系では、この要件だけで検証が成立することは無い（「検証するものが無い」のままである）。書くのは、証明と証拠の項目である:

```lean
theorem run_proof : Shop.Goals.normalExecution := by
  ...
-- 証拠の一覧に、次の項目を加える（識別子と種類は、いつもこのとおり）
    { proposition := "flowtract:normal-execution", kind := .success
      proof := `run_proof, witness := `amountsPositive_sat }
```

目標は `Flowtract.Verify.runGoal model <契約の一覧> [前提…]` で、生成されるモジュールの `normalExecution` である（`program` のあるモジュールでは `Flowtract.Verify.Program.runGoal program …`）。

**書き方の 1 つ。** `goals_iff` は、正常実行と事後条件を 1 つの命題 `Closure.Goal` にまとめる。`Closure.Goal.tables`（配列か FLOAT64 の列があれば `Closure.Goal.storedTables`）が、それを
テーブルごとの段に分ける。1 つの段で示すことは 2 つである: エラーが起こりえないこと（`Rel.Risks`。式が列の参照や比較だけなら `exprsSafe_static (by decide)`）と、テーブルの行（`Rel.project_rows` などの補題）。
結合の結果に届く行は `Rel.join_reach`、`LEFT JOIN` のどの行にも相手があることは `Rel.left_join_paired` が述べる。
実行計画を書き出した骨組みは、`instruct` が作る説明の文章にある。証明の例は `testdata/shop/dataform/flowtract/Shop/Proofs.lean` と、形式パッケージの `Flowtract/Examples/TwoTables.lean` である。

- **パイプラインが主キーか外部キーを宣言するとき。** 正常実行は、書く行がキーを守ることも含む（`docs/translate-guide.md` の、キーの宣言の項）。モデルには、名前が `#keyed` で終わるノードとその前のノードの 2 つが、確認ごとに並ぶ。外部キーの参照先の行が、確認の後に期限で消えうるときは、キーが、確認が見つけた行について守られていることまでを証明している。読む前に確かめたと言えないキーがあれば、変換を断る（4）。BigQuery が、消えた行がまだ在るとみなして返す結果が、モデルの許す結果に入ることは、まだ証明していない。
  主キーは `Closure.Steps.primaryKey <テーブル> <列の数> <キーの列の位置>`、外部キーは `Closure.Steps.foreignKey <テーブル> <参照先> <列の数> <列> <参照先の列>` が、この 2 つを 1 度に進める。示すのは、行がキーを守ること（`KeyHolds`、`RefHolds`）である。
  `GROUP BY` の列が重ならないことは `Rel.agg_nodup` が述べる。エラーの有無を問わず、結果の行のキーが入力の行のものであることは `Rel.agg_source`。契約の NOT NULL の検査は `Rel.checked_risks` と `Rel.checked_rows` で通す。入力から行をそのまま写す SQL では、入力についての前提（重複と NULL が無い）が要る。増分更新では、実行の前から残る行についての前提も要る。キーを使わないなら、宣言を外せば義務は無くなる。例は `testdata/shop/keys/` にある（Dataform の文と、dbt の契約。キーを破る SQL と、その反例も）。
- **モジュールに `program` があるとき**（場合のある証明）。目標は、すべての場合 `p` についての命題で、`program.at p` がその場合のモデルである。
  `intro p` のあと、増分更新のテーブルごとに `p "<テーブル>"` で場合を分けると、それぞれが、場合の無いモデルについての目標になる。テーブル 1 つの作成、更新、全件更新を別々の定理にするには、`Program.postGoal_parts`・`Program.runGoal_parts`（`Flowtract.Verify.CaseParts`）を使う。
  増分更新のテーブルの結果は、モデルの中では `<テーブル>@after` という名前を持つ。もとの名前は、実行の前の内容を指す。
  複数の文で作るテーブルでは、途中の文にも名前が付く。どれも、生成されたモジュールに書いてある。
  MERGE や INSERT の行を扱う補題と、証明の例は 5.3 節にある。
- 入力の行が宣言スキーマに合うことは、前提 `inputsConform` を `inputsConform_iff` で開いて取り出す。得られるのは、行ごとの `InputRow` で、列の型と、REQUIRED の列が NULL でないこと（`InputRow.notNull`）を述べる。外部テーブルのファイルの行（`<テーブル>@@files`）については、NULL でないことは述べない。`InputRow.modes` を直接使う証明では、ファイルの行でないことを `(by decide)` で渡す。
- **充足可能性の証人**には、`satShown … .filled`（行のある入力テーブルで示した、の意）を勧める。空のテーブルだけの証人（`satShown_nil`）も受け入れられるが、
  報告は、行のある入力で両立することは示されていないと補足する。増分更新のテーブルがあれば、**そのすべてが在る場合**で示す（`Flowtract.Verify.Program.satShown <Goals>.program …`）。テーブルがまだ無い場合だけの証人は、受け入れられない。`.filled` では、その内容にも行が要る。契約があれば、守れることも示す（`Contract.realizable_of_row` など）。

**`+` や合計は、桁あふれで失敗しうる。** 実行時エラーがありうるなら、SQL の側で処理するか、起こらないことを上流の SQL から証明するか、
それを除く入力の性質を、前提として Lean に明示する（前提は、外部で確かめるものとして報告される）。偽の目標を、こじつけて証明しない。
COUNT の結果が、許されたどの計算の順でも、条件や結合が落とす行の上でも、許されたどの結果を選んでも、外部の処理のどの答えについても INT64 に収まることのように、実行環境から来る前提（容量と、次に述べる実行の時点）だけは、Flowtract が必要なときに加え、目標と報告に示す。

**今の日付と時刻を使う文は、2000-01-01 以後、2100-01-01 より前（UTC）に始まるものとする。** 対象を作る文も、対象がビューなら実行の後にそれを読む問い合わせも同じである。これらの文は実行の順に始まる。どの文も、同じノードの前の文や、そのノードが依存するノードの文より前には始まらず、対象を読む問い合わせは、どれよりも後に始まる。Flowtract がこの前提を加え、目標（`Runs` の `clock`）と報告に示す。
`DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)` や `CURRENT_DATE('Asia/Tokyo')` が失敗しないことは、補題 `Clock.InService.today`・`.sub`・`.add`・`.dateAt` で示せる。
反例に書く時刻も、この範囲になければならない。データの中の日付や時刻については、何も仮定しない（docs/translate-guide.md の 5 章「今の日付と時刻について」）。

**WHERE の条件は、SELECT の式の実行時エラーを、モデルの上では除かない（モデルの限界）。** 形式意味論は、条件と SELECT の式の
評価の順序を仮定せず、**WHERE が落とす行の上でも、SELECT の式の失敗を許す**。たとえば `SELECT x + 1 FROM t WHERE x < 100` は、
`x` が INT64 の最大値の行を条件が落とすのに、モデルの上では桁あふれで失敗しうる。そのままでは正常実行を証明できない。
JOIN も同じで、両側の列を使う式は、ON の条件に合わない行の組の上でも計算されうる。桁あふれを除く前提は、キーの等しい組だけでなく、すべての組について書く。
方法は 3 つ: 入力についての前提（すべての行について値の範囲を限るもの）を Lean に明示するか、IF や CASE で計算そのものを避けるか、関数の `SAFE.` の形を使う。
**ただし IF、CASE、COALESCE、AND、OR は、その中の副問い合わせと外部の関数の呼び出しを守らない。** `IF(x = 0, FALSE, DIV(10, x) IN (SELECT y FROM u))` は、`x = 0` の行でも 0 による割り算で失敗しうる。
公式の文書はこれを除いておらず、`IN`・`EXISTS`・`ARRAY` の副問い合わせでは、BigQuery が実際にそう失敗することを観測した（有限回）。スカラー副問い合わせのように失敗を観測しなかった形についても、モデルは失敗を許す。
条件は、左の式の中に書く（`IF(x = 0, NULL, DIV(10, x)) IN (SELECT y FROM u)`）か、副問い合わせの中で、失敗しうる式を囲む。
この種の反例（5.1 節の `.early`）は、実際の BigQuery で起こるとは限らない。
形式仕様の例: `Flowtract/Examples/Counterexamples.lean` の `overflow_refutes` と `overflow_only_early`。

**反対に、落とす行の上での集約の失敗は、モデルが数えない。** `SELECT SUM(v) FROM t WHERE keep` で、落とす行も足したときだけ合計があふれるなら、その失敗は、正常な実行の証明の対象に入っていない。
そのように計算する実行のしかたを、読んだ公式の文書とソースのどれも挙げていないので、モデルに入れていない。補助として、これを試した 16 の文を 5 回以上ずつ実行し、この失敗は無かった（`research/googlesql-full/bigquery-d20`）。証明ではない。起こらないと述べるページも無いので、報告に挙げる。
失敗しうる集約関数か窓関数（`SUM`、`AVG` など）か外部の表関数が、条件、結合（`UNNEST` とのものを含む）、`DISTINCT`、`LIMIT`、副問い合わせの値、一部の行だけから計算した値（`COUNT(DISTINCT v)`、`ANY_VALUE(v HAVING MAX d)`、範囲の付いた窓関数や先頭からの合計など）、行ごとに呼び出す外部の関数の上に立つとき（それらが副問い合わせの中にあるときを含む）と、
呼び出しに `DISTINCT`、`HAVING MAX`、`HAVING MIN`、`IGNORE NULLS`、`LIMIT` か、`ROWS` などの範囲が付いているとき、
報告は、このことを外部で確認する前提として、ノードの名前とともに挙げる。`COUNT`、`MIN`、`MAX` のように失敗しない関数だけなら、挙げない。
別々の `GROUP BY` のグループか `PARTITION BY` の区画の行を混ぜた計算は、数えない。前提の文が一般に述べるだけで、それだけのためにはノードを挙げない。

**外側の行を読む副問い合わせは、外側の行ごとに計算されるとは限らない。** エンジンは、これを JOIN に直して、外側のどの行も求めない行まで先に計算することがある。
一意なキーで 1 行を引く `(SELECT u.x FROM u WHERE u.id = t.id)` は、失敗の種を足さない（2 行以上が当たる行が無いことは、キーの一意性の前提から示す）。計算を含むときは、次の 2 つの形に注意する。

- **副問い合わせの中の失敗。** `SELECT (SELECT DIV(1, s.y) FROM s WHERE s.k = a.k) FROM a` は、`y` が 0 の行の `k` が `a` に無くても、0 による割り算で失敗しうる。`SELECT (SELECT SUM(s.y) FROM s WHERE s.k = a.k) FROM a` も、
  `a` に無い `k` の合計が桁あふれすれば失敗しうる。どちらも、BigQuery が実際に失敗することを観測した（有限回）。
  直し方は 3 つ: 失敗しうる式そのものを守る（`DIV(1, NULLIF(s.y, 0))`、`IF(s.y <> 0, DIV(1, s.y), NULL)`、`SAFE_DIVIDE(1, s.y)`、`SUM(CAST(s.y AS NUMERIC))`、`SUM(IF(s.y BETWEEN 0 AND 1000, s.y, 0))`）か、
  `s` の**すべての行**についての前提（`y` は 0 でない、など）を明示するか、上流の SQL から示す。
  **副問い合わせの WHERE に `AND s.y <> 0` と足すだけでは足りない。** モデルは、WHERE が落とす行の上の失敗も許すからである。
- **0 行のときの値。** `SELECT o.id FROM o WHERE DIV(10, (SELECT COUNT(*) FROM o AS p WHERE p.k = o.k)) > 0` の件数は、`k` が NULL でない行では必ず 1 以上なのに、モデルの上では 0 による割り算で失敗しうる。
  副問い合わせの値を使う条件が、その値と同じ問い合わせか外側の問い合わせの WHERE にあると、相手の行を先に落とした後の値（COUNT なら 0、ほかは NULL）でも式が計算されうるとするからである
  （`SELECT … FROM (SELECT DIV(o.x, (SELECT COUNT(*) …)) AS a FROM o) WHERE id > 0` も同じ）。これは BigQuery で観測したことではなく、公式の文書が除いていないので残してある。**この失敗は、入力についての前提では除けない。**
  直し方: `NULLIF(…, 0)`、`GREATEST(1, …)`、`SAFE_DIVIDE` で値を守る。外側の WHERE を、件数を求める問い合わせの中に移す。`COUNT(*) OVER (PARTITION BY k)` か、`k` ごとに数えたテーブルとの JOIN で書く。
  `IF((SELECT COUNT(*) …) > 0, DIV(x, (SELECT COUNT(*) …)), NULL)` は、2 つの副問い合わせの値がそろうとは限らないので、直しにならない。

**正常実行の命題は、明示された前提のすべてを合わせたもののもとで述べる。** その証明には、それらの前提が同時に成り立ちうることの
定理（`normalExecution.sat`）が要る。したがって、**互いに両立しない前提を、別々の命題に付けた要件体系は、検証が成立しない**（正常実行が証明済みにならない。1）。
理由: 正常実行は要件体系の全体についての 1 つの命題で、命題ごとに別の前提のもとで述べると、どの入力について実行が成功するのかが定まらない。両立しない前提のもとでの
証明は、中身の無い証明でありうる。そのような要件体系は、前提を両立するものに改めるか、要件体系を分ける。

- 証明の方法は自由である。検査されるのは、最後の定理だけである。
- 許される公理は `propext`、`Classical.choice`、`Quot.sound` だけ。`sorry`（公理 `sorryAx`）、プロジェクトが宣言した `axiom`、
  `native_decide` に依存する定理は、受け入れられない（1）。
- `witness`（前提が同時に成り立ちうることの定理）が無い証明は、前提が矛盾していて中身の無い証明かもしれないので、受け入れられない。
- 命題に明示された前提より少ない前提で証明してよい。そのときは、証拠の `used` に、使う前提を目標の順に並べる。
  **要件体系が明示していない前提を `used` に書いた証拠は、その定理がその前提のもとの目標を本当に証明していても、受け入れられない（1）。**
- 目標が偽である（SQL が要件を満たさない）と分かったら、証明をこじつけず、反例を書く（5.1 節）。命題を SQL に合わせて書き換えたり、命題の無い条件に変えたりしない。直すのが SQL か要件かは、その持ち主が決める。

### 5.1 目標が偽のとき: 反例を書く

「証明が書けない」ことと「実装が要件に反している」ことは、別のことである。後者を示すのが**反例**で、Flowtract は、書かれた反例の候補を検査する。
反例を探すのは、外部の AI か人である（Flowtract は探さない）。

反例は 2 つからなる。

1. **データ**: 型 `Flowtract.Verify.Counterexample` の定数。欄は次のとおり。
   - `inputs`: 宣言した外部入力テーブルごとの行。行は、値のモデルの列の値を、宣言の順に、**過不足なく**並べたものである。
     `Value.int 7`、`Value.int (-3)`、`Value.bool true`、`Value.str "a"`、NULL は `none` と書く。ほかの型は、`some (.date 0)`、`some (.float (.ofBits 0))`（64 ビットの並びを数で）、`some (.bytes [1, 2])` のように書く。列ごとの見本は、作業パッケージにある。
     内容を保つテーブル（増分更新）が実行の前から在る場合は、**その前の内容も `inputs` に書く**（行が無くても `("mart.sales", [])` と書く）。書かなければ、そのテーブルがまだ無い、初回の作成の反例になる。
   - `refresh`: 全件更新を求めるノードの名前。プロジェクトが全件更新を許しているノードだけを書ける。
   - `shown`: 実行が示すもの。成功なら `.success [行…]` で対象テーブルの行、実行時エラーなら `.failure <エラーの種類>`。
     INTERVAL を 0 で割った失敗の種類は `.argument` で、`.divByZero` と書いた候補は確認されない（ほかの割り算では `.divByZero`）。
   - `answers`: 外部の処理（契約のある呼び出し）が返す答え。呼び出しごとに、ノード、クエリの中の位置、関数とモデル、定数の引数、行、答え（失敗なら `none`）を書く。
     **契約が許す答えでなければならない。** 実際の処理がそう答えるとは限らず、報告もそう述べる。
   - `days`: ノードごとの実行日（その日の 0 時 UTC に始まる実行とみなす）。日付か時刻を読むクエリだけ。
     `days`、`times`、`answers`、`builtins`、`cause` のノードは、モデルの中での名前で書く。増分更新のテーブルの結果は `<テーブル>@after`、途中の文は生成されたモジュールにある名前である。違う名前では、反例は確認されない。
   - `times`: 0 時でない時刻が要るとき、`days` の代わりに書く。1970-01-01 00:00:00 UTC からのマイクロ秒。
   - `builtins`: Flowtract が値を定めきっていない組み込み関数（ASCII でない文字列の `UPPER` など）の値として仮定するもの。分かっていることに合う値だけを書ける。
     **結果が引数のほかのものに依る関数**（3.1 節の最後の表の、下の 2 行）では、`node` に、その値を返すノードの名前も書く（ノードごとに違う値でよい）。書かなければ、データの形が整っていないものとして、反例は確認されない。結果が引数だけで決まる関数に書いたときも同じである。
     どちらであるかは、引数によっても変わる。`#eval BuiltinFn.lasting <関数> <引数の値の並び>` が `false` なら、`node` を書く。
     実際の関数がその値を返すとは限らず、報告もそう述べる。
   - `cause`: 実行時エラーの原因（省略可。下）。
   - `reference`: どの評価で起こるか（省略すると `.written`。下）。
   - `note`: 作成者の説明。Flowtract は確かめない。

   **宣言のモードが REQUIRED の列には、NULL を書けない**（宣言されたスキーマを持つテーブルの内容ではありえないので、候補は確認されない。報告が列を挙げる）。
   証明目標が語る入力と、反例に書ける入力は、**同じ条件（`inputsConform`）で決まる**。反例には、宣言された入力テーブルと、内容を保つテーブルのほかのテーブルを書けないが、変換した文はそれらを読まない。
   **データは書かれたとおりに読まれる**（表・行・値を書き下したリテラル。計算やほかの定数の参照、`{ x with … }` は読めず、その候補は確認されない）。
2. **定理**: そのデータが、今回のモデルの反例であること。
   - 事後条件（`post`）の命題に対して: `Flowtract.Verify.postRefutes <Goals>.model <契約の一覧> <文> [<その命題の目標が置く前提のすべて>] <データ>`。
     入力が宣言スキーマに適合し（どの行も値のモデルの列をちょうど、宣言の型の値で持ち、REQUIRED の列に NULL が無い）、**その命題の目標が置く前提（共通の前提と、その命題の個別の前提）をすべて**満たし、モデルがその成功する実行を許し、その結果のテーブルが文を満たさない。
     ほかの命題の個別の前提は、満たさなくてよい。
   - 正常実行（と `success` の種類の命題）に対して: `Flowtract.Verify.runRefutes <Goals>.model <契約の一覧> [<目標が置く前提のすべて>] <データ>`。
     入力については同じ（**正常実行では、要件体系に明示されたすべての前提**: 共通の前提と、すべての命題の個別の前提）。その実行で、述べた種類のエラーが起こりうる。

   前提の並びは、その命題の目標（生成されたモジュール）と同じに書く。前提を 1 つでも満たさない入力は、反例ではない。

   モジュールに `program` があるときは、`Flowtract.Verify.Program.postRefutes <Goals>.program …` と `Flowtract.Verify.Program.runRefutes <Goals>.program …` である。残りの引数は同じ。
   証明は `⟨by decide +kernel, postRefutes_of …⟩` の形になる（初めの `by decide +kernel` は、`refresh` のテーブルが全件更新を許されていること）。1 つの場合の反例があれば、すべての場合についての目標は成り立たない。

   契約の一覧は、契約を使わないモデルでは `[]` である。

**実行時エラーの原因（`cause`）。** `some ⟨"<ノード>", ⟨<演算の位置>, <式>, <式の中の位置>, <行>, <エラーの種類>⟩⟩` と書く。

- 演算の位置は、実行計画の根から、何番目の入力へ進むかの並び（0 から数える。根なら `[]`）。
- 式は、その演算の式の番号（`some 0` が先頭）。合計や外部の処理のように、演算そのものがエラーになるなら `none`。
- 式の中の位置は、式の全体から、エラーを起こす関数の呼び出しまで、何番目のオペランドへ進むかの並び（全体なら `[]`）。
- 行は、その式を評価した行の値。どの値も `some` で包む: `[some (Value.int 0), some none]`（`some none` は NULL、`none` はまだ計算されていない列）。`some` を省いても Lean は通すが、データとして読み取れず、その候補は確認されない。

原因の候補は計算で並べられる。`.written` なら `Closure.failures (<データ>.world plainWorld) <Goals>.model.nodes <Goals>.model.target (fun _ => {}) <データ>.db`、`.early` なら同じ引数の `Closure.causes`。`program` のあるモジュールでは、`<Goals>.model` の代わりに `(<データ>.model <Goals>.program)` と書く（`same_run` が通らないときの `#eval` も同じ）。
2 つの一覧は、別の実行計画（条件を書かれた位置に置いたものと、評価される場所に移したもの）の中の位置を述べるので、取り違えない。

**書いた原因は、証明する命題の一部になる**（定理 `runRefutes_cause`、`.written` では `runRefutes_written`）。報告は、ノード、箇所、呼び出した関数、行、エラーの種類を、**カーネルが確認した事実**として示す。
呼び出しの引数の値と、行の列を渡したテーブルは、Lean の定義がその原因から計算して示す（正しさは定理 `callOf_fact` と `sourceOf_fact`）。
ただし、**形式モデルの上に在る原因の 1 つ**であり、唯一の原因とは述べない。書かなければ、確認されるのはエラーの種類だけで、報告は、箇所は確認されていないと述べる。
**書けるときは、原因を書く。** 事後条件の命題の反例のデータには、原因を書かない。

**宣言されたキーを破る反例。** 原因は、いつも `some ⟨"<テーブル>@<番号>#keyed", ⟨[0], some 1, [2], [some (.bool false)], .argument⟩⟩` の形である（ノードの名前はモデルから引く。`.written` で書ける）。キーを破る入力を、入力のテーブルに書く。

**どの評価で起こるか（`reference`）。** BigQuery の文書は、式を評価する順序を約束していない。そのため形式モデルは、WHERE が落とす行の上で SELECT の式が先に計算される、といった実行も許す。
反例は、次の 2 つを分けて述べる。

- `.written`: SQL を書かれたとおりに評価した実行で起こる。確認されるのは、こちらのほうが強い。書かれた順とは、SQL の解析器の答えの問い合わせの順序である（下の「HAVING、QUALIFY、LIMIT のある SELECT」）。示すエラーと原因は、その実行が結果を持たない原因の 1 つでなければならない（一覧は `Closure.failures`）。
  残った行で割り算が失敗し、WHERE が除く行で桁あふれが起こりうる SQL なら、0 による除算は `.written` で書けるが、桁あふれは `.early` でしか書けない。
  **例外: `TO_JSON_STRING` の `-0.0`。** `.written` が述べるのは、評価の順序だけである。`-0.0` を `0` と書くか `-0` と書くかは、モデルでは呼び出しごとに決まらず、`.written` の実行も、どちらの書き方も取りうる。
  BigQuery がその呼び出しをその書き方にするとは言えない（`IF(TO_JSON_STRING(x) = TO_JSON_STRING(x), 1, ERROR('differs'))` の失敗は `.written` で確認されうるが、BigQuery で試すと、2 つの書き方は同じだった）。
- `.early`: 早い評価が許されることに依る。BigQuery で起こるとは限らない。ただし、MERGE でテーブルの 1 行にソースの複数の行が対応する失敗（`.manyRows`）は、モデルが副問い合わせの失敗として計算するので、書かれた順の実行で起こるものでも `.early` で書く。
  報告は、この失敗を MERGE の失敗として示し、早い評価についての注意は付けない。示すのは、MERGE が書くテーブル、ON が比べる列の値、MERGE の前のテーブルの行、それに対応するソースの行である（JSON では `outcome` の `cause` の `merge`。エラーの `code` は `mergeSourceRows`）。
  カーネルが確認するのは、その MERGE がこのように失敗しうることである。**行は、エンジンが何も選ばない実行について Flowtract がデータから計算したもので、カーネルは確認していない**（`confirmedByKernel` が `false`）。計算できなければ、行は示さない。
  句の当てはまるソースの行が 2 行以上あり、どれかの句がテーブルの行を書くなら、示した行については、失敗は確かである（`certain` が `true`）。カーネルが確認するのは失敗しうることだけなので、画面は、このときも「このエラーになり得ます」と述べる。ソースにどの行があるかがエンジンの選び方によるとき（並びの決まりきらない `LIMIT` など）は、選び方が違えば、失敗しないこともある。句の当てはまる行が 1 行だけのときと、当てはまる句がどれも削除のときは、公式の文書からは決まらない（`false`）。
  書く値が列の制限に合わない失敗（NOT NULL の列への NULL、長さの上限を超える値）は、これに当たらない。`ERROR` の呼び出しの失敗として、エラーは `.argument`、評価は `.written` で書ける。INSERT が書かない列に NULL が入るときも、列を宣言して `CREATE TABLE … AS SELECT` で作るときも同じである。
  `NOT NULL` の列に `DEFAULT NULL` を書いた文では、行を書く前に、テーブルを作る文が失敗する。原因のノードは、その値を計算する途中の状態（`x@1` など）である。
  検査するのは文が書く行だけなので、示せるのは、書く行が制限に合わない実行だけである。`WHERE` などが落とす行の NULL では、この失敗は起こらない。報告のエラーの説明は、列に合わない値と、SQL に書かれた `ERROR` を分けて書く（`a value that does not fit the column it is written to …`、`an ERROR the SQL calls`）。
  **式の中の副問い合わせか、行ごとの外部の関数の呼び出しが失敗する実行は、いつもこちらで書く**（`DIV(10, x) IN (SELECT …)` の割り算のような、IN の左の式の失敗も同じ）。それらは、囲む IF や OR が必要としない行でも計算されるので、
  書かれたとおりの評価で起こるとは言えず、`.written` と書いた候補は確認されない。それらが失敗しない実行（`SELECT DIV(10, x) … WHERE id IN (SELECT …)` の、残った行の割り算の失敗など）と、出力についての反例には、この制限は無い。

  **スクリプトの `ASSERT` か、条件の下の `RAISE` による失敗は、条件に副問い合わせがあっても `.written` で書ける。** 条件の値は、先に 1 つのノードで計算し終えるからである。失敗するのは、名前の終わりが `#check` のノードで、
  エラーは `.argument`、原因は `⟨[0], some 1, [2], [some (some (.bool false))], .argument⟩` の形になる。一方、条件や `SET` の値の**計算の途中で、副問い合わせの中が失敗する**実行（`SET x = (SELECT ERROR('…'))` など）は、確かに失敗するものでも `.early` でしか書けない。

  **名前が `#guess` で終わるノードの失敗は、いつも `.early` で書く。** Flowtract がスクリプトから計算したこと（`EXECUTE IMMEDIATE` の文字列、`LIMIT` や `OFFSET` の後ろの数、繰り返しの回数）を確かめる所で、作者の文ではない。
  計算したことがその入力で違っていても、スクリプトそのものは失敗するとは限らないので、`.early` でしか書けない。報告は、Flowtract の読み取りがその入力では成り立たないことを、最初の行と、反例ごとに述べる
  （JSON では `counterexamples` の `reason` と、`outcome` の `ownCheck`。原因を述べていない反例では、そうかもしれないことを述べる）。この反例は、SQL が要件に反することを示さない。

  合計の失敗（桁あふれ）は、同じ集計のほかの式が失敗する入力でも、グループの鍵がどの行でも値を持ち、その合計の引数がそのグループのどの行でも値を持つなら、一覧に入る。鍵が失敗する行があるときの合計と、
  窓関数の引数か並べ替えの式が失敗する行があるときの窓関数の合計は、一覧に入らないので、`.written` では書けない。そのときは、失敗した式のほうを書く。

**HAVING、QUALIFY、LIMIT のある SELECT では、SELECT の並びが、その条件より前に計算される。** 解析器の答えの問い合わせがその順序だからであり、条件が除くグループや行の上の失敗も、`.written` で確認される。ただし HAVING では、SELECT の並びの中のウィンドウ関数と、その値を使う計算は、HAVING より後に計算される（ウィンドウ関数の引数の中の集約は、HAVING より前に計算される）。
`SELECT k, DIV(10, SUM(x)) FROM t GROUP BY k HAVING SUM(x) <> 0` は、合計が 0 のグループがあるとき、そうなる。**これは、BigQuery がそのグループについて割り算をする、という意味ではない。** 公式の文書は、どちらとも保証していない。
BigQuery で試した少数の文では、0 による除算は、QUALIFY が除く行と `ORDER BY … LIMIT` が除く行では失敗し、HAVING が除くグループでは失敗しなかった（有限回の観測であり、証明ではない。モデルは、観測に合わせて狭めない）。

**どこからも読まれないものも計算される。** 書かれた順の評価は、外側の問い合わせが使わない列と、順序が何にも効かない `ORDER BY`（`LIMIT` の無い副問い合わせの中、`INSERT` の問い合わせの中）の式も計算し、そこでの失敗も `.written` で確認される。
`WITH q AS (SELECT order_id, DIV(1, a) AS z FROM t) SELECT order_id FROM q` は、`a` が 0 の行があるとき、そうなる。**これも、BigQuery が失敗する、という意味ではない。** 公式の文書はどちらとも保証しておらず、BigQuery で試したこの種の少数の文は、どれも失敗しなかった
（有限回の観測。`ARRAY(SELECT … ORDER BY DIV(1, x))` のように、順序が結果に効く `ORDER BY` では失敗した）。使わない列と `ORDER BY` を消せば、この反例は無くなる。

HAVING、QUALIFY、LIMIT の場合の避け方は 2 つあり、モデルでの効き目が違う。

- 失敗しうる式そのものを守る: `DIV(10, NULLIF(SUM(x), 0))`、`IF(SUM(x) = 0, NULL, DIV(10, SUM(x)))`、`SAFE.DIV(10, SUM(x))`、`SAFE_DIVIDE(10, SUM(x))`。
  **この 0 による除算は、モデルのどの実行でも起こらない。** HAVING などの条件は、そのまま書いてよい。合計そのものの桁あふれは残るので、別に扱う。
- 条件を副問い合わせに移す: `SELECT k, DIV(10, s) FROM (SELECT k, SUM(x) AS s FROM t GROUP BY k) WHERE s <> 0`（副問い合わせの中に HAVING、QUALIFY、LIMIT を書いて、外で割り算をする形も同じ）。
  書かれた順の評価では失敗しなくなり、`.written` の反例は確認されない。しかし、モデルは早い評価を許すので、`.early` の反例は残り、**これだけでは正常実行を証明できない**。

`.written` で書いて `by same_run` が通らず、`.early` なら通るとき、その反例は早い評価に依っている。報告は、どちらであるかを述べる（JSON では `evaluation`）。

**定理の示し方。** 実行は計算なので、定理はたいてい計算で示せる。補題 `postRefutes_of`・`runRefutes_of` に、順に次を渡す。

1. データに書いていない部分の世界（`plainWorld`）と、エンジンの選択（`fun _ => {}`: 既定のまま）
2. `rfl`、`by decide +kernel`（データの形と、書いた行での大きさ: 宣言された入力テーブルをちょうど挙げ、どの行も宣言の型の値か `none` を持つ、など）
3. 外部の処理の答えが契約に合うこと（呼ばなければ `conforms_nil rfl`。呼ぶなら `Counterexample.world_conforms`。同じ引数に同じ結果を約束する契約（`same`）では、
   並べた答えそのものを返す、契約に従う世界を `plainWorld` の代わりに選び、`Counterexample.world_conforms_of_base` を使う）
4. 明示された前提が入力で成り立つこと（無ければ `nofun`。書き方は、この節の終わりの「書いた行の上で、前提が成り立つこと」）
5. `by same_run`（実行が、データの述べるとおりの結果を示すこと）
6. `postRefutes_of` だけ: 結果のテーブルが文を満たさないこと

**計算が大きすぎるとき。** 2 番目に `by decide` と書かない。Lean が、カーネルの前に自分でも計算を展開するので、実行を計算する命題では、必要なメモリが、SQL の大きさよりずっと速く増える
（IF が 14 続くスクリプトの測定では、13 GB を超えて止まった。`verify` は 5、理由 `memoryLimit` で終わる）。`by decide +kernel` は、同じ命題を、カーネルだけの計算で示す（同じ例で 5 秒、1.4 GB）。変数の残る命題には使えない。
モデルの全体や実行を計算するほかの証明（充足可能性の `satShown_of_input`、`satShown_empty`、`satShown_computed`）でも同じである。
「deep recursion」「maximum recursion depth」と出るのは別のことで、長い文字列や多くの行で起こる。定理の前に `set_option maxRecDepth 1000000` を書く。
それでも足りなければ、行を減らし、値を短くする。計画の性質は、全体を計算せず、段ごとの補題で示す。

`same_run` が通らないときは、エラーの文が、どれが原因かを述べる: 実行の結果が `shown` と違う、`cause` が原因の 1 つでない、書かれた順の評価では示されない（`.early` なら示される）、
データに書いていない値に依るので計算できない。`#eval (<Goals>.model.run (<データ>.world plainWorld) <データ>.db fun _ => {})` で、実行の結果を見る（確かめたら消す）。
`plainWorld` の代わりに `askWorld` を使うと、データに書いていない外部の呼び出しが表示される。

```lean
import Shop.Goals
import Flowtract.Verify.Counterexample   -- 反例の定義と補題

namespace Shop.Cx

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

/-- 金額が 0 の注文 1 件。SQL からフィルタが消えていて、この注文が出力に入る。 -/
def zeroOrder : Counterexample where
  inputs := [("my-project.raw.orders", [[Value.int 7, Value.int 3, Value.int 0, Value.bool false]])]
  shown := .success [[Value.int 7, Value.int 3, Value.int 0]]
  note := "金額 0 の注文が出力に入る。"

theorem zeroOrder_refutes : postRefutes Shop.Goals.model [] Shop.amountsPositive [] zeroOrder :=
  postRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel)
    (conforms_nil rfl)      -- 外部の処理を呼ばない
    nofun                   -- 明示された前提は無い
    (by same_run)           -- 実行は、データの述べる行を示す
    (by                     -- そのテーブルは文を満たさない
      intro h
      obtain ⟨amount, ha, hlt⟩ := h _ (List.mem_singleton.2 rfl)
      cases ha
      omega)

/-- `amount_cents + 1` が INT64 の上限で桁あふれする（実行時エラー）。原因も述べる。 -/
def largestAmount : Counterexample where
  inputs := [("my-project.raw.orders", [[Value.int 1, Value.int 10, Value.int 9223372036854775807, Value.bool false]])]
  shown := .failure .overflow
  cause := some ⟨"my-project.mart.valid_orders",      -- 失敗するノード
    ⟨[], some 2, [],                                    -- 根の演算（射影）の、3 番目の式の全体
      [some (Value.int 1), some (Value.int 10), some (Value.int 9223372036854775807), some (Value.bool false)], .overflow⟩⟩

theorem largestAmount_refutes : runRefutes Shop.Goals.model [] [] largestAmount :=
  runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run)

end Shop.Cx
```

**証拠の一覧**では、反例は欄 `counterexample` を持つ項目である。`proof` に定理を書き、`used` と `witness` は書かない。

```lean
{ proposition := "R-01.amounts-positive", counterexample := some ``Shop.Cx.zeroOrder, proof := ``Shop.Cx.zeroOrder_refutes },
{ proposition := "flowtract:normal-execution", kind := .success,
  counterexample := some ``Shop.Cx.largestAmount, proof := ``Shop.Cx.largestAmount_refutes }
```

**「反例」と報告されるのは、次がすべて確かめられたときだけである**: 定理がプロジェクトに在る。カーネルが、その定理を、**今回のコンパイル成果物から作り直したモデル**・
その命題の文・その命題の目標が置く前提のすべて（共通の前提と、その命題の個別の前提。正常実行では、明示されたすべての前提）・定数から読んだデータ（述べた原因を含む）についての、
反駁の証明として受け入れる。許される公理だけに依存する。BigQuery での再現は、確認の条件ではない。
確かめられなかった候補は「確認されなかった候補」として理由つきで報告され、反例とは呼ばれない（その命題の結果は、ほかに証明が無ければ「証明されていない」。
証拠が、確認されなかった候補だけである命題の理由のコードは `counterexampleNotConfirmed` である）。JSON の証拠の項目は、欄 `role` で、証明（`proof`）と反例の候補
（`counterexampleCandidate`）を分ける（候補の `accepted` は `null`。証明として検査していないからである）。たとえば:

- 入力が宣言スキーマに適合しない、または明示された前提を満たさない（そのデータについての定理は証明できない。前提を外した定理は、今回の反駁ではない）。
- 変更前の実装についての反例（定理が別のモデルについてのもの。生成されたモジュールが古いままでも、モデルは実行のたびに作り直されるので、受け入れられない）。
- 別の文・別のデータについての定理（原因だけが違うデータも、別のデータである）、`sorry` に依存する定理、リテラルでないデータ（数の書き方に別の意味を与えるインスタンスを使ったデータも、読まれない）。

**報告**: 確認された反例があると、`verify` は終了コード 1 で終わり、その命題の結果は `counterexample`（文章では `COUNTEREXAMPLE`）、`reason` のコードは `counterexample` である。
JSON の `counterexamples` に、反例ごとに、反する要件・条件・形式命題（`requirement`、`condition`、`statement`、`refutedGoal`。条件の名前は `conditionLabel`。正常実行なら `violates` が `normalExecution`、`requirement` が `flowtract:normal-execution`）、
最終テーブル（`target`）、上流（`upstream`）、成り立っている前提（`premisesThatHold`）、期待される性質（`expected`）、理由（`reason`）、
具体的な入力の行と、形式モデルでの実行の結果または実行時エラー（`content`）、機械的に確かめた事実（`confirmed`）と作成者の説明（`content.authorNote`。`checkedByFlowtract` は `false`）が、分けて並ぶ。

- **この実行で変わった行**（`content.outcome.change`）。最終テーブルが実行の前から在り、実行が成功する反例では、現れた行（`added`）、無くなった行（`removed`）、残った行の数（`keptRows`）が並ぶ。
  データから計算したもので、書く必要は無い。行が同じとは、どの値も同じことである（全件更新で同じ値に書き直した行は、残った行に数える）。**どの行が要件に反したかは述べない**（要件の文は、テーブル全体について述べるため）。それ以外の反例では `null` である。
- **スクリプトのどの分岐を通ったか**（`content.branches`）。`IF` と `CASE` の分岐の中に行を変える文があるときだけ並ぶ。条件ごとに、ノード（`node`）、条件の番号（`condition`。文を実行するかどうかを決める
  `IF`、`ELSEIF`、`WHEN` を、書かれた順に 1 から数える。繰り返しと手続きの中の条件は、回ごと、呼び出しごとに新しい番号になり、作成と更新のスクリプトは、それぞれを 1 から数える）、`ELSE` の側か（`otherSide`）、その側の文を実行したか（`taken`。実行がそこまで進まなければ `null`）を書く。
  Flowtract がデータから計算したもので、カーネルが確かめた事実ではない（`confirmedByKernel` は `false`）。エンジンが自分では何も選ばない実行が、示したとおりに終わらないときは、`conditions` が `null` である。
- **実行時エラーの原因**（`content.outcome.cause`）は、データが述べた原因で、反例が確認されたとき `confirmedByKernel` が `true` である。ノード、演算、式、式の中の位置（`subexpression`）、
  呼び出した関数（`function`。`callText` は、呼び出しを列名で書いたもの。例: `+(orders.amount_cents, 1)`）、引数とその値（`operands`: `[{"text": <式>, "value": <型と値>}, …]`。値が 1 つに決まらなければ `null`）、行、エラーの種類を持つ。`text` は、原因の 1 つであって唯一の原因ではないことを述べる。
  列は、いつも、値を読んだテーブルの列として `orders.order_id` のように書く。SQL の中での名前ではない。SQL はその場所で、この値を別の名前で呼んでいるかもしれず、同じ名前で別の値を呼んでいるかもしれない
  （FROM の副問い合わせ、ビュー、WITH、SELECT の並び、パイプ演算子は、列に別の名前を付けられる）。`orders.amount_cents (column 8)` のような添え書きは、自己結合などで同じ列が行に 2 つ以上あるときの、その列の位置（先頭が 0）である。テーブルの名前は、モデルのほかのテーブルと見分けられる、終わりの部分だけを書く。名前は表示であり、カーネルが確認した内容には入らない（`namesText`）。
  `#keyed` で終わるノードが原因なら、`error` は `declaredKeyBroken` で、`text` は、宣言されたキーを行が破ることを述べる。文は失敗しない。
  データが原因を述べていなければ `cause` は `null` で、`causeText` が、箇所は確認されていないと述べる。確認されなかった候補の `cause` は、`confirmedByKernel` が `false` である（作成者が述べただけ）。
- **どの評価で起こるか**（`evaluation`）。`reference` が `asWritten` なら、SQL を書かれたとおりに（解析器の答えの問い合わせの順序で）評価した実行で起こる。HAVING、QUALIFY、LIMIT が除くグループや行の上の、SELECT の並びの失敗と、どこからも読まれない列や、効かない `ORDER BY` の式の失敗も含み、それらと、`TO_JSON_STRING` の `-0.0` の書き方に頼る反例では、BigQuery で起こるとは限らない（5.1 節）。`earlyEvaluation` なら、早い評価が許されることに依り、BigQuery で起こるとは限らない。
- **どの場合の実行か**（`content.case`）。`tablesThatKeepTheirContent` に、増分更新のテーブルごとに、実行の前に在るか（`beforeTheRun`: `present` か `absent`）と、全件更新か（`fullRefresh`）が並ぶ。増分更新のテーブルが無ければ `null`。
  実行の前の行は、`content.inputs` に入る。文章の報告では、見出しが `input table` でなく `table before the run` になる。
- **外部の処理の答え**は、仮定として並ぶ。契約が許すことは確かめてあるが、実際の処理がそう答えることは確かめていない。
- **値は、型つきで書かれる。** NULL は `null`、BOOL は `{"type":"BOOL","value":true}`、INT64 は `{"type":"INT64","value":"9223372036854775807"}`。
  **INT64 の値は、JSON の数ではなく、10 進の数字の文字列である**（JSON の数を浮動小数点として読む実装が、2^53 を超える桁を失わないように）。
  テーブルごとに、列の名前（`columns`）と型（`columnTypes`）が並ぶので、NULL の型も分かる。作業パッケージと `translate` の答えの中のモデルの式でも、INT64 の定数の値は文字列である。
- **形式の版。** 今の形式は `flowtract-verify-output/5`・`flowtract-work-package/4`・`flowtract-check-output/3`・`flowtract-translate-output/3` である。
  読むプログラムは、版を確かめてから読む。版ごとの違いは `CHANGELOG.md`（英語）にある。
- **入力が実現できること**（`realizability`）。確認された反例の入力について、宣言されたすべてのテーブルとすべての列（値のモデルに入らない型の列も）を持ち、宣言スキーマに適合し、
  REQUIRED で値のモデルに残る列に NULL を持たず、明示された前提を満たす、完全な入力データベースが**形式モデルの上に**在ることは、形式仕様の定理である（`Flowtract.Verify.confirmed_counterexample_realizable`。
  `inFormalModel` は `theorem`）。**実際の環境にそのようなデータが在りうるかどうかは、確認されていない**（`inRealEnvironment` は `notConfirmed`）: 値のモデルに入らない列の中身は、
  モデルの上では抽象的で（その型の値を作っていない。値のモデルに入らない REQUIRED の列については、マスの中身がその抽象的な値であることしか述べない）、
  実際のテーブルのほかの制約は、Lean で前提として述べないかぎり、モデルの前提ではない。
  **宣言されたテーブルが持てない値のある候補は、確認されない**（型の違う値、REQUIRED の場所の NULL、NULL の配列、NULL の要素を持つ配列、FLOAT64 の -0.0）。外部テーブルのファイルの行（`<テーブル>@@files`）では、型の違う値だけが当たる。ほかの値は、ファイルから読めるので、候補に書いてよい。その列は、`realizability.unfitColumns` と、文章の報告に並ぶ
  （確認された反例では、常に空である）。
  **違反する実行を、形式モデルだけでなく SQL の解決済みの文も許すこと**（`runOfTheSql`）は、書かれたとおりの評価の反例について、この定理が述べる（`proved` が `true`）。出力を示す反例では、その出力を許すことを、
  実行時エラーの反例では、エラーになる実行を許すことを述べる。文が許すエラーの種類と場所が、示したものと同じことまでは述べない（モデルが記録するエラーには、条件が除く行の上の評価のものも入る）。
  `.early` の反例については証明していない（`false`）。形式モデルは、解決済みの文が許す実行を落とさないが、それより多くを許すことがある。
  `reproducedOnBigQuery` は、常に `false` である（Flowtract は BigQuery に接続しない）。
文章の報告は、確認された反例ごとに、反するもの（要件の識別子と題、条件、文）、期待される性質、理由、最終テーブル・上流の入力テーブル・依存閉包、カーネルが確かめた内容、
成り立っている前提、入力の行、実行の結果、作成者の説明を並べる。**作成者が書いた文字列（説明、題、条件の文など）の改行は、文章の報告では `\n` と、制御文字と文字の向きの制御は `\u001b` のような番号で書かれる**
（作成者の文字列が、報告の行のように見える行を作れないようにするため。JSON では、文字列はそのまま入る）。
標準エラーに出る最初の行（`--format json` や `--out` のとき）と、`check` の文章の答えの行（最初の行、問題、確認された反例）も、同じ書き方である（命題の識別子に改行があっても、1 行になる）。

**反例は、形式モデルの上の反例である。** BigQuery で SQL を実行して再現を確かめたものではない。形式モデルは、文書化された意味論が排除しない結果を広く許す
（評価の順序を仮定しない）ので、モデルが許す実行が、実際の BigQuery で起こるとは限らない。報告は、この限界を `scope`・`scopeText` で述べる。
定理は「ある実行文脈で、モデルがこの実行を許す」ことを言い、その実行文脈は、報告には一部（`executionContext`。期限のある表の名前など）しか出ない。

有効な証明と、確認された反例が、同じ命題について同時に受け入れられたら、検査の仕組みの異常であり、終了コード 5 で終わる（健全なカーネルでは起こらない）。
前提が明示されている命題では、反例は**その命題の目標が置く前提のすべて**（共通の前提と、その命題の個別の前提。正常実行では、明示されたすべての前提）のもとで示す。
証明のように、一部の前提だけを選ぶことはできない。

**書いた行の上で、前提が成り立つこと。** 反例の 4 番目の引数と、行のある充足可能性の証人（`satShown_of_input`、`satShown_computed`）で、同じことを示す。
`intro a ha` のあと、前提ごとに場合を分ける（`simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl`）。
`a.holds db` は、「前提の宣言するテーブルがどれも在る」という事実を受け取る関数なので、初めに `intro _` と書く。

| 前提の書き方 | 示し方 |
| --- | --- |
| `∃ rows, db "p.raw.orders" = some rows ∧ …` | `intro _; exact ⟨_, rfl, by decide +kernel⟩` |
| `∀ rows, db "p.raw.orders" = some rows → …` | `intro _ rows h; obtain rfl := Option.some.inj h; decide +kernel` |
| `everyRead [読み取り, …] P` | `refine (everyRead_holds (by decide +kernel)).2 fun r hr rows h => ?_` のあと、`hr` から読み取りごとに分け、上と同じく `rows` を書いた行にする |
| `stateSatisfies "p.mart.sales" P` | `refine stateSatisfies_holds.2 fun rows h => ?_` のあと、同じ |

`decide +kernel` は、書き下した行についての性質（鍵が重ならない `Nodup`、数の比較など）を計算する。すべての数についての `∀`、`∃` は計算しないので、`List.mem_singleton`・`List.mem_cons` で行を 1 つずつ取り出し、数を名指しする。
証明が書けないときは、`#eval` で行の値を確かめる。前提を満たさない行を書いているなら、直すのは行である。

### 5.2 確かめる

**確かめる。** `flowtract check --artifact proof <verify と同じパイプラインのオプション>`。証拠の問題を並べる。0 は「問題が見つからなかった」で、検証ではない。
証拠が 1 件も無い場合も「問題なし」になる。成立したかどうかを決めるのは `verify` だけである。
**確認された反例は、証拠の欠陥ではない。** `check` は、それを問題の数に数える（終了コードは 0 にならない）が、別の節（文章では「Confirmed counterexamples」、JSON では
`confirmedCounterexamples`）に「形式モデルの上で確認された反例。今回の目標は成り立たない」と書き、直すべき証拠の問題とは分けて示す。
**生成されたモジュールが今回のものと違うときは、最初に 1 度、`STALE GOALS` と、最初に違う行、`flowtract instruct` のやり直しを示す**（証拠が無いときも。`verify` の報告にも、証明がビルドできずに 3 で終わるときのメッセージにも出る）。
出力の列も違うときは、先に列を直し、その後で `flowtract instruct` をやり直す。
命題ごとの行は、証明として出した定理が今回の目標でないとき、別のモデルについて述べているのか、別の命題の目標を述べているのか（その命題の識別子）を示す。出力の列の名前だけが違うときは、証明が受け入れられたことを示す。
JSON では、`check` の `notes`（文の一覧）と、`check` と `verify` の報告の `goalsModule`（モジュールの名前、`isTheOneOfThisRun`、最初に違う行 `firstDifference`）である。どれも診断で、判定と終了コードには関わらない。

### 5.3 増分更新のテーブルの要件を証明する

要件の書き方は 3.2 節にある。ここでは、その証明に使える補題を挙げる。証明のそろった例は `testdata/shop/dataform/flowtract/Shop/` に 3 つ、`testdata/shop/history/flowtract/ShopHistory/` に 2 つある。

- `IncrementalTest/`: 注文番号をキーとする MERGE。最終テーブルの注文番号は重複しない。
- `AppendTest/`: 新しい出来事を足す更新。ログの行は元データの出来事で、同じ出来事は 2 度現れない。Dataform は INSERT を送り、dbt は ON FALSE の MERGE を送るので、dbt の証明は
  `testdata/shop/dbt/flowtract/Shop/AppendTest/` に別にある。
- `OverwriteTest/`: 読んだ出来事の日のパーティションを入れ替える `insert_overwrite`。実行の時点から見て直近 2 日の出来事は、どれも出力に在る。要件の文が実行の時点を名指しする（3.3 節）。変数に入れる値が違うので、dbt の証明は別にある。
- `Events/`（dbt の microbatch）: 1 日分ずつ置き換えるログ。ログの行は元データの行で、同じ出来事は 2 度現れない。
- `Orders/`（dbt の snapshot）: 注文の履歴。1 つの注文の、有効な記録は、多くても 1 つである。

**1. 場合に分ける。** 内容を保つテーブルが 1 つなら、`Program.goals_by_branch "<テーブル>"`（`Flowtract.Verify.Branches`）が、正常実行と要件の 2 つの目標を、まとめて場合ごとの目標に変える。
2 つ以上なら、場合の組み合わせ（10 個のテーブルで約 100 万通り）を数え上げず、`Program.goals_by_node` を使う。名前を挙げたノードごとに、そのノードの 4 通りの場合だけを示せば、どの組み合わせについても 2 つの目標が得られる。
挙げなくてよいのは、文が形だけから失敗しないと分かり、行の性質を使わないノードである（配列の列を持つノードは含まない）。MERGE のソースのキーが重複しないことや、実行の前の内容の性質は、挙げたノードごとに示すか、前提として述べる。
作成と全件更新は、ふつうの、作り直すテーブルの証明である。問い合わせが同じなら、1 つの証明で済む。
内容を保つテーブルが無く、マテリアライズドビューだけがあるなら、場合ごとの違いは無いので、`Program.goals_of_one` で 1 つの目標にする。マテリアライズドビューのノードは `Closure.Steps.kept` で進む。
示すのは、ビューの問い合わせが失敗しないことだけで、後は論理ビューと同じである。

**2. 更新の文を、行についての文に変える。** MERGE は、モデルでは 3 つのテーブル（`<テーブル>@after#old`、`<テーブル>@after#acts`、`<テーブル>@after`）になる。1 つずつは扱わず、次の補題で一度に進む。
行の番号や副問い合わせは、残る証明に現れない。

MERGE では、上から順に見て、最初に合うものを使う。

| 更新の文 | 補題 | 後の内容 |
|---|---|---|
| キーで更新・追加する MERGE（Dataform の `uniqueKey`、dbt の `unique_key`）で、前からの行のキーについて何も仮定しないとき | `Merge.unique_key`。キーは、テーブルとソースの列の位置で渡す。1 つの列なら `0 0`、複数の列なら `[0, 1] [0, 1]` と書き、ソースのキーについて示すことは、それぞれ `KeyedAt 0 src`、`KeyHolds [0, 1] src` になる。`unique_key` が文字列の dbt の ON は NULL どうしの対応も許しうる形（変数 `flowtract_nulls_match`。対応するかどうかは成果物から分からないので、値は TRUE でも FALSE でもありうる）だが、ソースのキーのどの列も NULL でなければ、結果は変わらない | `Merge.Upserted`: どの行も、前からの行かソースの行。ソースの行はすべて在る。ソースにキーが無い前からの行は残る。前からの行でキーが重複しないなら、後でも重複しない |
| 同じ MERGE で、更新が一部の列だけを書くとき（dbt の `merge_update_columns`、`merge_exclude_columns`） | `Merge.unique_key_columns`。`upd a b` が、前からの行 `a` に、ソースの行 `b` から一部の列を書いた行 | `Merge.Patched`: テーブルの行の、ちょうどすべて。`Patched.mem`（どの行も、残った行、更新した行、追加した行のどれか）と `Patched.keyed`（前からの行でキーが重複しないなら、後でも重複しない。UPDATE がキーを変えず、INSERT がソースのキーを書くことも要る） |
| ON FALSE の MERGE | `Merge.replace` | DELETE の条件に合わない前からの行と、ソースの行 |
| `insert_overwrite` の MERGE（除く行を、変数の一覧が決めるもの） | `Merge.replace_listed`（`go` は `Merge.deletes`） | 同じ |
| `unique_key` が 1 つの dbt の snapshot | `Snapshot.merge_steps`（使える範囲は 3.3 節の snapshot の項） | 記録のリスト。在るはずの記録はすべて在り、1 つの鍵の有効な記録は多くても 1 つ。例外: 前からの記録と識別子が同じ新しい行は、追加されない |
| ほかの snapshot と、1 つの列のキーで対応づけ、句はどのようなものでもよい MERGE | `Merge.by_key`。前からの行のキーが NULL でないことと、ソースのキーが重複しないことを示す | `Merge.Rules.result` |
| ほかの、式が失敗しない MERGE | `Merge.steps` と、`Merge.Rules` の補題（`insertOnly_rows`、`updateOnly_rows` など） | 補題の結論のとおり |
| 同じく、更新と追加の MERGE で、前からの行のキーも NULL でなく重複しないと前提で述べるとき | `Merge.upsert`（UPDATE がキーの列を書かないときは `Merge.upsert_key`） | キーがソースに無い、前からの行と、ソースのすべての行 |
| 列を読まない、失敗しうる式を含む MERGE（`DATE_SUB(CURRENT_DATE(), …)` を使う `updatePartitionFilter` や `incremental_predicates`） | キーによる更新と追加なら `Merge.unique_key_fixed`、ほかは `Merge.steps_fixed` | 条件の外にある前からの行と、残りの行についての `Merge.Upserted`。`Merge.steps_fixed` は `Merge.steps` と同じ |
| INSERT | `Merge.append_step` | 前からの行と、ソースの行 |

**列による形の違い。** 上の補題には、テーブルの列に応じた形がある。「制約」は、書く行について計画が検査する NOT NULL、長さ、精度である（dbt の強制する契約など）。

| 補題 | 制約なし | 制約あり | FLOAT64 か配列の列 | 制約と、FLOAT64 か配列の列 |
|---|---|---|---|---|
| キー | `Merge.unique_key` | `Merge.unique_key_checked` | `Merge.unique_key_stored`（配列なし）、`Merge.unique_key_arrays` | `Merge.unique_key_checked_arrays` |
| 一部の列だけの更新 | `Merge.unique_key_columns` | `Merge.steps_checked` | `Merge.unique_key_columns_stored`（配列なし）、`Merge.unique_key_columns_arrays` | `Merge.steps_checked_stored` |
| `Merge.replace`、`Merge.steps` など、式が失敗しない MERGE | 上の表のとおり | `Merge.steps_checked` | `Merge.steps_stored` | `Merge.steps_checked_stored` |
| 列を読まない、失敗しうる式 | `Merge.unique_key_fixed`、`Merge.steps_fixed` | `Merge.steps_fixed_checked` | `Merge.unique_key_fixed_stored`、`Merge.steps_fixed_stored` | `Merge.steps_fixed_checked_stored` |

「制約あり」の形では、加えて、書く行がどれも制約に反しないことを示す。空のテーブルを作ってから検査した行を入れる作成は、`Closure.Steps.checked`（右の 2 列なら `Closure.StoredSteps.checked`）で 1 度に進む。
検査のある INSERT と、条件の下にあるノードは、`Rel.checked_risks` と `Rel.checked_rows` で 1 つずつ進める。
宣言されたキーの確認（`#keyed`）は、MERGE の後に来る。MERGE の補題の `next` の中で、`Closure.Steps.primaryKey` か `Closure.Steps.foreignKey` を使う（この章の初めの、キーを宣言するときの項）。

ON FALSE の MERGE になるのは、パーティションを入れ替える `insert_overwrite` と、`unique_key` の無い dbt の増分更新（行を足すだけで、DELETE は無い）である。
`insert_overwrite` では、入れ替えるパーティションの一覧が変数のテーブルに入る。その値（`vs`）は、前の段の証明で分かったものを渡す。変数に一覧を入れる文は、Dataform なら `Rel.setTo` と `Rel.setTo_risks`・`Rel.setTo_rows`、STRUCT から取り出す dbt なら `Rel.setToField` と `Rel.setToField_risks`・`Rel.setToField_rows` で進む（`Flowtract.GoogleSql.Core.Merge.Variable`）。`_rows` の補題は、一覧の値 `x` と、変数の行 `v` を渡す。`x` が NULL のとき（`IFNULL` の無い `ARRAY_AGG` に行が無かったときなど）、`v` は NULL か、空の配列である（`Value.HeldAs`）。証明は、どちらの場合にも成り立たなければならない。変数を宣言するだけの文は `Partitions.declared_step` で進む。`copy_partitions` では、分割の値が NULL か 1000 年より前の行が無いことを確かめる ASSERT が、その前に加わる。この ASSERT は、条件の値のノードと、それを確かめるノードの 2 つになる。条件のノードは `Rel.askedNone_risks` と、中間テーブルにそのような行が無いことを使う `Rel.askedNone_rows`（値が TRUE になる）で、確かめるノードは `Rel.holds_risks` で進む（`Flowtract.GoogleSql.Core.Merge.Asserts`）。
BigQuery は NULL の要素を持つ配列を書き込めないので、一覧に NULL が無いことを示す（`Rel.arrayAgg_ignoreNulls`、`Rel.arrayAgg_rows`）。変数を読む文が失敗しないことは `Rel.reads_variable` で分かる。
配列の列があるので、場合ごとの証明は `Goal.storedTables` で始める。例は `OverwriteTest/` にある。

**FLOAT64 や配列の列があるテーブル。** 目標は `Closure.StoredSteps` になる（`Closure.Goal.storedTables` で始める）。FLOAT64 の `-0.0` は、保存すると `0.0` になるので、テーブルの行は、問い合わせの行そのものではなく、それを書き込んだもの（`Row.kept`）である。
MERGE の補題は上の表の右の 2 列、INSERT は `Merge.append_stored`、ふつうのテーブルは `Closure.StoredSteps.floats` を使う。ほかの列の値が変わらないことは `Row.kept_get` で分かる。`Row.kept` の行が、テーブルに在りうる行（`Row.Stored`）であることは、`Row.Stored.of_write` と `Row.write_kept` で分かる。
配列の列があるとき（配列か FLOAT64 を中に持つ STRUCT の列も同じ）は、INSERT には `Merge.append_arrays` を使う。NULL の要素を持つ配列は保存できないので、書く行が保存できることを、加えて示す。NULL の配列は、空の配列になる。書く行が保存できるかは、配列などの列だけで決まる（ほかの列は `Row.write_cons_iff` で飛ばせる）。どの補題にも、生成される形の計画での例が、形式パッケージの `Flowtract/GoogleSql/Core/Cases/MergeStored.lean` にある。
残りの文がこれらの型の列に書かないなら、`Closure.Steps.stored` で `Closure.Steps` に変えれば、上の補題をそのまま使える（変数だけに配列が入る `insert_overwrite` など）。
`Merge.steps_stored` などで書く行は、`Merge.Rules.storing` が述べる。

これらの補題は、句や ON の条件に、失敗しうる式がある MERGE（`Shape.calm` が偽）には使えない。その式が列を読まないなら、キーによる更新と追加には `Merge.unique_key_fixed` を、ほかには `Merge.steps_fixed` を使う。Dataform の `updatePartitionFilter: "d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)"` や、
dbt の `incremental_predicates` がこの形である。失敗しうる式については、列を読まないもの（`x.fixed` の 1 つずつ）が失敗しないことを示せばよい。キーの比較など、MERGE の計算のほかの部分が失敗しないことは、行の型から分かる。実行の時点についての前提は、目標の仮定にある。
`Merge.unique_key_fixed` では、キーのほかの条件がテーブルのどの行について TRUE になるか（`F`）を渡し、残りは `Merge.unique_key` と同じように示す。`Merge.steps_fixed` では、`Merge.steps` と同じく、ソースが失敗しないこと、前からの 1 行に対応するソースの行が高々 1 つであること、残りのノードを示す。ソースも、ふつうは WHERE で同じ日付を読む。その条件が失敗しないことは、`exprsSafe_fixed` で示す。
例は、形式パッケージの `Flowtract/GoogleSql/Core/Cases/MergeFiltered.lean` にある。フィルターの外にある前からの行は、同じキーのソースの行と対応しない。そのソースの行は追加されるので、キーが重複しないことを言うには、「同じキーの行の日付は後から変わらない」のような、データについての前提が要る（`Merge.Upserted.keyed_split`。例の `once`）。**この前提で足りるのは、ソースがフィルターの外の行を読まないときだけである。** つまり、ソースの WHERE に、同じか、より狭い条件があり、それが MERGE と同じ文の中にあるときである。前の文やノードで絞っても、そのときの日付は MERGE の日付と違いうる。
そうでなければ、ソースにある古い行は、実行のたびにもう一度追加される。それは SQL の欠陥なので、前提ではなく、そのような行での反例を書く（5.1 節）。
列を読む式が失敗しうる MERGE（`T.a / S.b` など）では、3 つのテーブルを `Closure.Steps.table` で 1 つずつ進める。
増分の条件によくある `TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 2 DAY)` は、実行の時点についての前提のもとで失敗しない。`Clock.InService.sub`（日付なら `.subDays`）で示す。

`Merge.upsert` と `Merge.upsert_key` が求めるのは、テーブルとソースのそれぞれでキーが NULL でなく、重複しないことである。`Merge.unique_key` は、それをソースにだけ求める。ソースのキーが重複すると、MERGE は実行時エラーになりうるからである。
キーの列の型は、`=` が値の一致と同じ意味になるもの（`Value.plain`）に限る。FLOAT64 のキーには使えない。

**3. ソースの行について示す。**

- 演算（結合、GROUP BY、窓関数など）ごとの、行を述べる補題は、`instruct` が作る説明の文章に、SQL の形から引ける表がある。
- 失敗しないこと: `Rel.quiet_risks _ (by decide)`。失敗しうる計算を含む問い合わせでは、`by decide` が通らない。その計算が失敗しないことを、別に示す。
- 入力の行から高々 1 度ずつ作られること: `Den.Keeps` の補題（`scan`、`filter`、`project`、`apply`、`window`、`join`）。問い合わせの形に沿って並べる。
- 左外部結合で、相手が高々 1 行のとき、左のキーが重複しないままであること: `Den.matched_one` と `Den.Keeps.join`。
- 型の付いた行を列ごとの値に分けること: `Row.Typed.each`。条件が TRUE の行の列の値: `Expr.col_true`（`列 = 定数`）。
- テーブルの最も新しい行より新しい行だけを読むこと（`WHERE t > (SELECT MAX(t) FROM <自身>)`）: `Rel.newer_rows`。最も新しい日付の `n` 日前から読むこと（`WHERE d >= DATE_SUB((SELECT MAX(d) FROM <自身>), INTERVAL n DAY)`）: `Rel.daysBack_above_safe`、`Rel.daysBack_mem`（日付が NULL の行と、ほかの条件も付いたフィルタについては述べない）。
- `GROUP BY` の行の `COUNT(*)` が、同じキーの行の数で、1 以上であること: `Rel.agg_count`。

**4. キーが重複しないこと。** 追加では `keyed_append`、入れ替えでは `Merge.overwrite_keyed`、どの形の MERGE でも `Merge.Rules.result_keyed` が使える。

**5. 前提が両立すること。** MERGE を含むモデルや、COUNT、行番号、文字列の長さを使うモデルでは、測る大きさが前提に入るので、`satShown_of_input` は使えない。
代わりに `satShown_computed` を使う。書いた行での 1 回の実行を計算し（`by decide +kernel`）、行のあるテーブルで両立することを示す。
外部の処理を呼ぶ SQL では使えない。計算に時間がかかりすぎるときや、契約があるときは、`satShown_empty` で空のテーブルについて示す。報告は、行のある入力では示されていないと補足する。

**目標が偽のとき。** 作成では成り立つが、更新で壊れる要件がある。反例の `inputs` に、テーブルの実行の前の行も書くと、更新の反例になる。例は `LateOrderTest/` にある。
遅れて届いた注文（更新時刻が、テーブルの最も新しい行より古いもの）は読まれないので、「元データのどの注文も最終テーブルに在る」は、更新の後には成り立たない。

### 5.4 スクリプトの条件の付いた文を証明する

`IF` や `WHILE` の中で行を変える文は、条件が成り立つ実行でだけ計算される。失敗しうる計算を条件で避けた SQL は、そのまま証明できる。

```sql
DECLARE n INT64 DEFAULT (SELECT COUNT(*) FROM raw.days);
IF n > 0 THEN
  INSERT INTO mart.log SELECT id, DIV(k, n) FROM raw.u;
END IF;
```

`instruct` の骨組みでは、変数と条件が、それぞれ 1 行のテーブルになり、条件の付いた文は `Closure.Steps.gated`（配列か FLOAT64 の列があれば `Closure.StoredSteps.gated`）で進む。示すことは次のとおり。

1. **変数の値。** `Rel.assigned_risks`・`Rel.assigned_rows` と、`COUNT(*)` なら `Rel.count_rows` から、`n` は行の数である。
2. **条件の値。** 条件の文が失敗しないことは `Rel.reads_variable`、その 1 行は `Rel.variable_select` で分かる。
3. **条件が成り立つときだけ、文が失敗しないこと。** `Closure.Steps.gated` は、条件のテーブルが TRUE の 1 行であること（`ho`）を仮定として渡す。ここから `0 < n` を取り出す。割り算が出会う行は `Rel.variable_reach` が述べ、
   正の数による `DIV` が失敗しないことは `Expr.div_errs` で示せる。
4. **文の後の行。** 仮定は 2 つに分かれる: 条件が成り立ち、文の問い合わせの行になるか、成り立たず、文の直前の行のまま残るか。要件は、両方で示す。

条件を付けなければ、`raw.days` が空のときに 0 で割るので、正常実行は成り立たない（反例は、`raw.days` を空にし、`raw.u` に 1 行を置いたもの）。
「条件が付いている」ことだけでは、何も証明されない。条件が、失敗を実際に除いていることを示す。

**分岐の中の MERGE、INSERT、宣言されたキーの確認。** `Merge.unique_key`、`Merge.append_step`、`Closure.Steps.primaryKey` などは、条件の無い文についての補題である。条件のテーブルが TRUE の 1 行だと分かれば、
`Closure.Steps.opened k flag` で、次の `k` 個のテーブルから条件を除いてから使う（MERGE は 3、INSERT は 1、キーの確認は 2。配列か FLOAT64 の列があれば `Closure.StoredSteps.opened`）。条件が成り立たない側は、`Closure.Steps.skipped` で、前の行のまま進む（1 回に 1 つのテーブル。MERGE なら 3 回使う）。
配列か FLOAT64 の列があるパイプラインには、`skipped`、`created`、`constant` に当たる補題は無い。条件の付いた文には `Closure.StoredSteps.gated` を、ほかの文には、条件の無いテーブルの補題（5.3 節）を使う。
そのために、`cases` で、条件の値が TRUE の場合とそうでない場合に分けておく。

- `IF EXISTS (…)` の条件の値: `Rel.exists_rows`。`ELSE` の側の条件は、その否定で、`Rel.reads_variable` と `Rel.variable_select` が使える。
- 列だけを書いた `CREATE TABLE`: `Closure.Steps.created`。`FOR` の 1 回分の変数や、定数を入れる `SET`: `Closure.Steps.constant`。
- 追加する行を `WHERE id NOT IN (SELECT …)` か `WHERE NOT EXISTS (… t.id = s.id)` で選ぶ INSERT: `Rel.apply_in` か `Rel.apply_exists` で、残る行のキーがテーブルのどのキーとも違うことを示し、`keyed_append` に渡す。このほかに、次の 2 つが要る。どちらの書き方も、それを保証しない。
  - **ソースのキーが NULL でないこと。** `NOT EXISTS` は、キーが NULL の行をいつも残すので、実行のたびに、その行がもう一度追加される。`NOT IN` が残すのは、`SELECT` が行を返さないときだけである。NULL でないことが、REQUIRED の宣言か SQL の条件から分からなければ、反例を書く（5.1 節）。
  - **追加する行どうしのキーが違うこと。** ソースに同じキーの行が 2 つあれば、2 つとも残る。`GROUP BY` などで 1 行にしてあれば、`Rel.agg_nodup` で示せる。

  `NOT IN (SELECT …)` の値に NULL が 1 つでもあると、1 行も追加されない。`SELECT` に `WHERE id IS NOT NULL` を付ければ、これは起こらない。
- いくつもの文が同じ入力を読むスクリプト: 要件が入力の名前をそのまま使うと、それは、どの読み取りの内容か決まらない。スクリプトの間に入力が変わらないことが要るなら、共通の前提 `Flowtract.Verify.unchanged` を書く（外部で確認する前提になる）。

## 6. 検証する（手順 7・8）と、報告の読み方

```
flowtract verify \
  --framework dataform --dialect googlesql --engine bigquery \
  --project flowtract --compiled compiled.json \
  --target my-project.mart.valid_orders \
  [--format human|json] [--out <dir>] [--save-result <dir>] [--overwrite yes] [--time-limit <秒>] [--memory-limit <MB>]
```

行うこと（順に）: コマンドラインの判定 → `flowtract.toml` → **コンパイル済みの成果物（Dataform・dbt）の読み取り**（実行の初めに 1 回。2 回読んで同じ内容であることを確かめる） →
`lakefile.toml` を読み、`lake-manifest.json` が在ることを確かめ、**ビルド領域（`<project>/.flowtract`）を用意して、ロックを取る**
（領域のビルドの出力 `.flowtract/build` を消し、この実行のための新しい空のディレクトリを作る。前の実行がコンパイルしたものは使わない。7 章） →
**ソースの写しを取る**（プロジェクトのディレクトリと、ローカルのパスで要求されたパッケージのディレクトリ。以後、読むのは写しだけである。7 章） →
**第 1 段のビルド**（写しのディレクトリで `lake build`。`specification` のモジュールと、意味論のダイジェストに要る形式パッケージのモジュール。証明は含めない） →
ツールチェーンの照合と、モジュールの出どころの確認 → **検証器が、読み込んだ仕様の宣言の識別値を計算する**（仕様として読むコンパイル済みのファイルの SHA-256 も記録する） → 宣言スキーマの読み取り →
**第 2 段のビルド**（同じく。`proofs` のモジュール。生成されたモジュールは、これが import する） → 記録したファイルのバイト列が変わっていないことの確認 →
成果物の変換（`translate` と同じ） → **判定する検証器が、モジュールを自分のメモリに読み込み、同じ識別値を計算して、第 1 段の値と比べる** → 要件体系と証拠をリテラルとして読む → 意味論のダイジェストの照合 →
証拠 1 件ごとに、今回の目標を組み立て、定理がその目標の証明であるかをカーネルで確かめ（下の「モデルの証明書」）、定理とそれが依存するものをカーネルで検査し直し、
公理を集める → 形式仕様の定義（`Verify.outcome`）で結果を決める → 記録したファイルのバイト列を、もう一度確かめる → 報告。

**報告**（既定は人が読む文章。`--format json` は形式 `flowtract-verify-output/5`。`--out` があれば `flowtract-verify-report.txt` / `.json` にも書く。
成立しなかった報告も書く）。
**`--format json` と `--out` を併せると、報告の全体はファイル（`flowtract-verify-report.json`）にだけ書かれ、標準出力は、終わりを述べる短い 1 つの JSON 文書になる**
（`schema`、`message`、`established`、`target`、`exit`、`reason`、`detail`、書いたファイルの名前の `files`）。`--out` が無ければ、標準出力が報告の全体である。
ファイルの内容は、`--out` の無い実行の標準出力と、バイト単位で同じである。

- **1 行目**: `VERIFICATION ESTABLISHED: every formal proposition of the requirement system of <対象> …` か `VERIFICATION NOT ESTABLISHED for <対象>: <理由>`。JSON では `established`、`exit`、`reason`。
  `--format json` のとき、この 1 行は標準エラーにも出る。
- **`--format json` では、どの終わり方でも、標準出力は 1 つの JSON 文書である**（7 章）。報告に至らなかった終わり（2・3・4・5）も同じ。
- **出力の列**: 仕様が述べる列と、SQL の出力の列が一致するか。違えば、1 行目がそれを言い、違う列を位置・仕様の列・SQL の列で並べる。
  JSON では `outputColumns`（`agree`、`stated`、`sql`、`differences`。`position` は先頭が 0）。理由のコードは `outputColumns` で、どの命題も証明済みと示さない。
  証明の無い命題の理由と、確認された反例は、列の違いがあっても変わらずに並ぶ。反例の出力の行は、仕様が述べる列の名前で示す。
- **識別**: 対象、要件体系の定数とそれを定義するモジュール（証拠の定数も）、要件体系のダイジェスト、成果物のファイルの SHA-256、依存閉包のノードとその定義のダイジェスト、フレームワーク・方言・エンジン、
  解析器のモジュール、宣言スキーマ、意味論のダイジェスト（プロジェクトがビルドされた形式パッケージのものと、ツールのもの。**異なれば成立しない**）、ツールの版。
- **命題ごと**: `proved`（証明済み）、`notProved`（証明されていない）、`counterexample`（形式モデルの上の反例が確認された。5.1 節）と、その理由（証拠が無い、定理の型が今回の目標でない、カーネルが受け入れない、
  許されない公理、充足可能性の定理が無い、など）。「証明済み」は、並んでいる前提のもとで、という意味である。
  文章の報告は、定理ごとに、検査の事実（プロジェクトに在るか、カーネルが受け入れたか、型が今回の目標か、公理）と、受け入れられなかった理由を並べる。
  **事後条件（`post`）の命題の「証明済み」は、成功した実行についての言明である**: 許される入力でパイプラインが成功したとき、結果のテーブルが文を満たす。
  実行が成功することは言わない（報告の `scope` の行。成功することを言うのは、正常実行の命題と、`success` の種類の命題である）。
  **正常実行が証明されていない間、この言明は、形式モデルで成功する実行についてだけのものである。** エラーが起こりうる SQL では、モデルが挙げない結果を、文が許すことがある
  （エンジンが、エラーになる式を評価せずに済ませた場合など）。正常実行も証明されれば、この言明は、文が許すどの実行にも当てはまる。
- **正常実行**: Flowtract が加えた要件 `flowtract:normal-execution` の命題の結果。作成者の命題とは別の節に出る（JSON では `propositions` に入らず、`normalExecution`）。
  読み飛ばした文（`GRANT` など）があれば、ここに文とノードを挙げる（JSON では `passedOver`）。それらの成功は、この結果に含まれない。
  業務の命題がすべて証明済みで、これだけが証明されていないとき、1 行目と `reason`（コード `normalExecutionNotProved`）が、そう言う。
- **形式命題の無い条件**: 言葉だけの条件と、作成者が書いた、形式化していない理由（JSON では `notFormalizedBecause`）。何も主張されない。残っていても、成立を妨げない。成立したときは、1 行目がその件数を言う。
- **前提**: 「外部での確認が必要」（今回成立した証明の目標の仮定に入っている。**証明に論理的に必要という意味ではない**）、
  「今回の証明では未使用」（**成り立つことが示されたという意味でも、要らないという意味でもない**）、「使用を判定できなかった」。
  外部入力テーブルの宣言スキーマも、前提として並ぶ（`schema:<テーブル>`）。増分更新のテーブルが在るなら SQL の作る列を持つことも並ぶ（`state:schema:<テーブル>`）。
  行を次の実行に持ち越すテーブルが在るなら、行アクセスポリシーやデータマスキングが、実行するアカウントからその行と値を隠していないことも並ぶ（`rowsVisible`）。モデルでのテーブルの内容は、**実行するアカウントに見えるもの**である。外部の入力テーブルについて前提を確かめるときも、そのアカウントで見る。1 つの入力を複数のアカウントが読むときは、どのアカウントにも同じ行と値が見えることも、入力についての前提に含まれる。
  対象のテーブルの実行の前の内容について作成者が述べた前提は、JSON の `about` が `stateBeforeUpdate` である。この前提に頼る「証明済み」は、過去のすべての実行についての証明ではない（3.2 節）。
  対象が増分更新のテーブルなら、証明された命題ごとに、証明がどの実行に及ぶかを、テーブルがまだ無い実行と在る実行に分けて述べる（JSON の `coverage` の `tableAbsent`・`tablePresent`）。要件の文ごとのまとめは `assumptions.runsCovered` にあり、証明が使う、実行の前の行についての前提も挙げる。上流の増分更新のテーブルについての前提には、`stateBeforeRun` が付く。前後の文が書くほかのテーブル（ログなど）についての前提にも付く。この項目の名前は `stateBeforeRun` だが、入る文は、その読み取りの時点のものである。実行の前の行、もう書かれているかが分からない行、過去の版（`FOR SYSTEM_TIME AS OF`）の行の 3 種類があり、書いたばかりの行が在りうるなら、そのことを述べる。同じ実行のより前の文が書いた後の行についての前提は、受け付けない（3.5 節）。もう書いたかもしれないものに数えるのは、順序の分からないほかの要素（閉包の外のモデル、シードなど）である。実行するもののすべては成果物から分からない要素（Python のモデルなど）も、そうである。1 つの読み取りの名前が、作成と更新で違う時点を指すなら、`名前 [query 2 of mart.m (update)]` のように、どの場合のことかを付けて、それぞれの文を並べる。Flowtract は、前提を、実行が書いた行とは比べない。
  実行の時点を名指しする前提と文には、JSON の `momentOfRun` が付く。最終テーブルを作る文のほかの文の時点を名指しするなら、その文の名前が `momentsOfStatements` に並ぶ。その前提は、入力データだけでなく時点の範囲を狭めることがあるので、報告がそのことを添える（3.3 節）。
- **外部の前提**: 実際の環境のテーブルが宣言スキーマのとおりであること（どのテーブルのどの列が何であるかが、具体的に並ぶ。実際のテーブルは読んでいない）、
  増分更新のテーブルが在るなら、報告に並ぶとおりの列を持つこと（SQL から導いたもので、これも実際のテーブルは読んでいない）、
  成果物が公式 CLI の出力そのままであること、閉包の外から書き込まれないこと、フレームワークが標準の文でテーブルを作り、更新すること、など。
  対象がテーブルを読む論理ビューなら、テーブルができた後に読むこと、読むときに上流のテーブルがその実行の結果のままであることも並ぶ。ビューが直接読む外部入力テーブルの行は、その実行のときと違ってよい（読み取りの 1 つとして扱う。3.5 節）。読む時刻と読む人は、実行のときと違ってよい（ビューの中の `SESSION_USER` は、読む人のもの）。
  **コンパイル済みの SQL が BigQuery で有効であること（外部の前提）は、データに依る実行時エラーが無いことを含まない。** それは前提ではなく、
  正常実行の命題として証明する。割り当て、資源の上限、権限、フレームワークやジョブの失敗は、形式意味論に無く、対象外である（正常実行の節が、そう述べる）。
  それぞれを何で確かめるかは、6.2 節の表にある。
  対象がビューのとき検証していないことは、前提ではないので、前提には並ばない。1 行目の近くの `Scope of a view target` にある（JSON では `targetScope`）。
- **信頼境界**: この検証が拠っていて、証明していないこと（解析器、形式意味論が BigQuery の意味であること、Lean のカーネルとツールチェーン、ほか）。
- **どの命題にも当たらない証拠**（あれば、検証は成立しない）、読み取りの警告、解析しなかったノード。

### 6.1 検証結果を保存して、あとでレビューに使う

**保存するかどうかは利用者が決める。** 何も指定しなければ、何も保存しない。保存するときは、`verify` に `--save-result <dir>` を付ける。

```
flowtract verify --project flowtract ... --save-result flowtract-results
```

`<dir>` に、`<対象の完全な名前>.flowtract-result.json` を 1 つ書く（形式 `flowtract-saved-result/6`）。形式仕様や証明と一緒に Git で管理し、レビューで差分を読むための文書である。

> **注意（機密情報）。** このファイルには、対象と依存閉包のコンパイル済みの SQL（リテラルを含む）、テーブルと列の名前、要件の文、解析しなかったノードの名前、反例があればその入力データが入る。
> 機密でありうる。リポジトリに入れるか、共有するか、公開するかは、利用者が決める。`docs --results` で作ったカタログのデータ（`results.json`）と、それから `docs-site` で組み立てたページにも、同じ内容が入る（`docs` は、そのとき警告を出す）。ページを公開するかどうかも、利用者が決める。

- **入っているもの**: 成立したかどうか、終了コードと理由。命題ごとの結果と、それが属する要件と条件（条件は `R-01#1` のように、要件の識別子と位置で指し、文も記録する）。正常実行の結果。証拠についての事実。外部で確認が要るもの（前提の区分ごとの一覧、入力テーブルのスキーマ、外部の前提）。形式化されていない条件。
  確認された反例。依存閉包のノードごとのコンパイル済みの SQL（1 行ずつ）と、宣言された依存先。`verify` がビルド領域に写したソースファイルの一覧（置き場所、パス、SHA-256。絶対パスは無い）。比べるための識別（下の表）。来歴（ツールと Lean の版、意味論のダイジェスト、解析器の識別）。信頼境界。
- **入っていないもの**: 実行の日時、所要時間、メモリの使用量、この計算機のパス、一時ファイルの名前。だから、同じ入力と同じ版のツールからは、同じバイト列になる。
  依存閉包の外の、対応していないノードについては、名前と機能の名前だけを書き、宣言された内容は書かない（報告には出る）。
- **成立しなかった結果も、理由とともに保存する。** ただし、報告の無い終わり（コマンドラインの誤り、使えない入力、対応範囲外の SQL、処理の失敗、制限による停止など）では、何も保存しない。このとき、すでに保存されている前の結果はそのまま残る。
- **書く場所と置き換え**: 規則は `--out` と同じで（実行が読む場所には書かない）、加えて、**Lean プロジェクトの中と、プロジェクトがローカルのパスで指定したパッケージの中は、保存先にできない**（何も実行する前に 3 で終わる）。
  そこに置くと、保存結果が、次の `verify` が写してビルドするソースに入り、検証の対象の一部になってしまうからである（記録したソースの一覧とも合わなくなる）。プロジェクトの隣のディレクトリ（例: `flowtract-results`）を指定する。
  1 行目が生成物の印で、残りの内容の SHA-256 を持つ。だれも変更していない保存結果は、次の実行が置き換える。
  変更されたファイルは `--overwrite yes` が無ければ置き換えず、3 で終わる。
- **終了コードへの影響**: 保存は、検証の判定を変えず、終了コードを 0 にすることもない。ただし、保存先が断られれば 3（何も実行する前）、文書を作れないか書き込めなければ 5 で終わる（`--out` と同じ）。
- **置き方**: 1 つのディレクトリに、1 つのプロジェクト・1 つのフレームワークの結果を置く（同じ対象の結果が 2 つあると、カタログに取り込むときに断る）。改行は LF で書く。
  Git が改行を変換しても読み取れるが、変換された保存結果も「変更されていない」と扱うのは読み取りのときだけである。`.gitattributes` に `*.flowtract-result.json text eol=lf` と書いておくとよい。

**カタログの出力先（`docs --out`）。** 新しいディレクトリ、空のディレクトリ、または以前のカタログ（`--overwrite yes` が要る）を指定する。実行が読む場所と、`.lake`・`.flowtract`・`.git` の中には書けない（3）。
以前のカタログの記録に無いファイルは、削除も置き換えもしない。カタログのファイルと同じ名前のものがあれば、何も変えずに断る（3）。
書き込みの途中で強制終了しても、同じコマンドをもう一度実行すればよい。途中まで書かれたファイルは、次の実行が片づける。強制終了のあとに人が変更したファイルがあれば、何も変えずに断る（3）。
`--results` が無ければ、プロジェクトの下の、カタログに載せるモジュールのソースが無いディレクトリも指定できる。ただし、そこに置いたカタログは次の `verify` がソースの一部として数えるので、保存結果は再検証が必要になる。
`--results` を付けると、プロジェクトと、ローカルのパスで要求したパッケージのすべてのファイルを保存結果と比べるために読むので、その中には書けない（`--baseline` のプロジェクトとパッケージも同じ扱いにする）。`flowtract/` の隣のディレクトリを使えば、どちらの場合も問題が無い。
同じ出力先に 2 つの実行が同時に書こうとすると、片方が理由を示して終わることがある（3）。

**カタログに取り込む。**

```
flowtract docs --requirements flowtract --out <dir> --results flowtract-results \
  [--framework dataform --dialect googlesql --engine bigquery --compiled compiled.json]
```

`--results` のディレクトリの直下にある `*.flowtract-result.json` をすべて読み、現在の対象と比べて、カタログのデータ（`results.json`）に入れる。**SQL の変換も、ビルドも、証明の検査もしない。**
比べる相手は、次の 3 つである。

- **`lake build` 済みのプロジェクト**（カタログを作るのと同じ、`.lake/build` のコンパイル済みのモジュール）: 仕様、宣言スキーマ、証明、プロジェクトの意味論の識別を、ここから計算する。
  **題名、目的、条件の文、説明、利用シーン、命題の無い条件は比べない。** 証明に影響しないので、書き換えても、書き加えても、再検証は要らない（変更は、`docs --baseline` の要件の差分に出る）。Lean のソースのコメント、改行、並べ方も比べない。
  ただし、コンパイル済みのモジュールは、いまのソースのものとは限らない。`verify` は自分の領域でコンパイルするので、いまのソースが保存結果の記録と同じでも、利用者の `.lake/build` は古いことがある。それを使うのは、次のすべてが成り立つときだけである。そうでなければ、これらの識別は「比べられない」になり、一致を確認できない。
  - Lean のソースと `flowtract.toml` が、保存結果の記録とバイト単位で同じか、どのソースもコンパイル中にファイルを読まないと言える。
  - `lake build --no-build` が「最新である」と答えた。`lake` は、`flowtract` が見つけたツールチェーンの中のものを直接起動する（何もビルドせず、パッケージの取得もチェックアウトもしない。リビジョンを固定したパッケージは、`verify` と同じく先に確かめ〔7 章の `packageNotAsPinned`〕、その場所の一覧を、システムの一時ファイルで `lake` に渡して、終わったら消す（`flowtract` が強制終了・中断されると、残る。中身は、パッケージの名前と場所）。プロジェクトの `.lake/package-overrides.json` が在っても、マニフェストが名指すパッケージの場所は、マニフェストで決める。マニフェストに無いパッケージの項目だけは、一覧に加える。JSON として読めなければ、「確認できない」とする。最新でないモジュールの隣に、lake が `.trace.nobuild` というファイルを残すことがある）。
    最新でなければ、示された手順（7 章「`lake` を動かす前に」）でビルドしてから、カタログを作り直す。ツールチェーンが無いか、プロジェクトの `lean-toolchain` が別の版なら、尋ねずに「確認できない」とし、取得のコマンドを示す。
  - 読む場所が、どれも `lake` のものである。`lake env` が答えるコンパイル先と、`flowtract.toml` の `lib`、必要なパッケージの既定のコンパイル先、環境変数 `LEAN_PATH` が挙げる場所とを、リンクを解いて比べる（`src` は、`lake` が答えるソースの場所と比べる）。
    `lakefile.toml` の `buildDir` と `lib` が食い違うと、「確認できない」になり、理由が、読んだ場所と `lake` の場所を示す。
    同じモジュールのコンパイル済みのファイルが、2 か所に在ってもならない。モジュールをプロジェクトからパッケージへ（または逆に）移すと、前の場所に古いファイルが残り、そちらが読まれうるからである。理由が、モジュールと 2 つの場所を示すので、ソースがもう無い側のファイルを消す。示すのは最初の 1 つなので、ほかにもあれば、作り直すたびに次が出る。2 つのパッケージが、同じ名前のモジュール（どちらも `Main` など）をコンパイルしているだけでも、「確認できない」になる（安全側）。そのときは、使わない側をビルドしないでおく。
  - `lake` に尋ねる前から読み終えるまで、読むファイルが変わっていない。コンパイル済みのファイルと、要件のモジュールのソースは大きさと更新時刻で、プロジェクトとローカルのパッケージのファイルは内容で、前後を比べる。途中で変えてビルドし直すと「確認できない」になる。

  `--results` を付けないときも、同じことを確かめる（ファイルの内容の比較を除く）。どれかが分からなければ、カタログは作るが、コンパイル済みのモジュールがソースより古いかもしれないと標準エラーに警告し、出力の `compiledUpToDate` を `false` にし、カタログの概要にも 1 文で示す。
  `--baseline` のプロジェクトにも同じことを確かめ、`baselineUpToDate` に示す（比較元が無ければ `null`）。

  別の `.lean` ファイルや `flowtract.toml` を文字として読むソース（`include_str` など）があると、読まれる側の変更は `lake` に見えず、`lake build` でも直らない。そのときは、**どれか 1 つの Lean のソースか `flowtract.toml` が違うだけで「確認できない」になり、`verify` をやり直すほかない。**
  読むかもしれないかは、プロジェクトとローカルのパッケージのソースに現れる語で、安全側に判断する（`include_str`、`IO`、`elab`、`initialize`、`#eval` など。一覧は `Flowtract.Verify.Saved.readingWords`。コメントや題名の中の語も数える）。
- **Lean のソースでないファイル**: プロジェクトと、ローカルのパスで指定したパッケージのファイルのうち、`.lean` で終わらないもの（`lakefile.toml`、`lean-toolchain`、`include_str` で読む文書など。`.lake`・`.flowtract`・`.git` の中と、プロジェクトの `flowtract.toml` を除く）。パスと中身の SHA-256 を、記録と比べる。
  Lean のコードがコンパイル中に読むかもしれず、`lake` はその変更を追わないので、**変更・追加・削除・移動のどれでも「再検証が必要」になる。** README や `instruct --out` の作業パッケージをプロジェクトの中に置くと、それが変わったときにもそうなる（安全側）。改行の変換（LF と CRLF）も違いになるので、システムをまたいで共有するときは、`.gitattributes` に `* text=auto eol=lf` と書いて改行を固定する。
  **見つからない変更が残る。** ビルドが読むが `verify` が写さないファイル（プロジェクトの外を絶対パスで読む `include_str` のファイル、リポジトリのリビジョンで指定したパッケージのソース）の変更と、上の語をソースに書かずに別の `.lean` ファイルや `flowtract.toml` を読む場合（固定した版のパッケージのマクロが読む、語が現れないように名前を組み立てる）の、読まれるファイルの変更である。このとき、`verify` をやり直せば別の仕様を検証することになる場合でも「一致」と表示されうる。
  これは、プロジェクトのコードについての信頼境界である。
- 指定されたときは、**コンパイル済みの成果物**。

| 比べる識別 | 何が変わると違うか |
|---|---|
| `configuration` | フレームワーク、SQL の方言、実行エンジン |
| `otherFiles` | プロジェクトとローカルのパッケージの、Lean のソースでないファイル（パスと中身の SHA-256）。`flowtract.toml` を除く |
| `specification` | 対象の要件体系のうち、証明に影響しうるもの: 要件の識別子と並び、命題のある条件の並び、各条件の命題、命題の文と前提（それが依存する定義を含む）。題名・目的・条件の文・説明と、命題の無い条件は含まない |
| `schemas` | 外部入力テーブルの宣言スキーマ |
| `contracts` | プロジェクトが宣言した外部の処理の契約（条項と、それが依存する定義を含む） |
| `implementation` | 依存閉包のノード、その SQL、定義、依存先 |
| `proofs` | 証拠と、証明の本体を含む定理 |
| `projectSemantics`・`toolSemantics` | 意味論のダイジェスト（プロジェクトの側と、ツールの側） |
| `acceptance` | ツールが証明を受理し、検証を成立と認める規則（目標と定理の照合、公理の監査、成立の条件など）。仕様の定義と検証器のプログラムの内容から、検証器をビルドするときに計算する。コマンドライン、報告の文、Rust の部分は入らない。`v0.1.0-dev.6` が保存した結果には無く、そのときは「一致を確認できない」以上にはならない |
| `analyzer` | GoogleSQL の解析器のモジュールとディスクリプタ |
| `statements` | 検証が信頼しているものを述べる Flowtract の文。保存した側は文書に書かれている文、現在の側はこの版の Flowtract の文。文書の `identity` には項目が無く、文から計算する |

| 状態 | いつ |
|---|---|
| `corresponds`（記録された識別が、カタログを作った時点の対象から計算したものとすべて一致） | 12 個すべてが両方にあり、すべて等しい。記録と一致したということであり、検証をやり直したのではない |
| `needsReverification`（再検証が必要） | 1 つでも違う。どれが違うかも入る |
| `cannotBeConfirmed`（一致を確認できない） | 違いは無いが、比べられないものがある（成果物を指定していない、ソースを編集したあとコンパイルしていない、など）。理由も入る |

- **状態は、カタログを作った時点のものである。** あとでソースや SQL が変わっても、作ったカタログの表示は変わらない。
- **一致は、検証のやり直しではない。** 保存された結果は、だれでも書ける JSON である。一致は、結果が正しいことも、Flowtract が書いたことも示さない。確かめるには、`verify` をもう一度実行する。
- **保存された結果は、`verify` の根拠にならない。** `verify` の入力には保存された結果の項目が無く、保存先はソースの外に限られ、毎回すべての命題を検査する（`verify` に保存結果を渡すオプションが無いことは定理 `no_input_of_verify` が述べるが、これはコマンドラインについての事実だけである。プロジェクトのコードが実行中にファイルを読むことは、従来どおり信頼境界である）。
- **属する条件の変化**: 命題ごとに、記録した条件といまの条件を比べ、「別の条件に移った」「条件の位置が変わった」「条件の文が変わった」を示す。命題と証明は同じなので、それだけでは再検証を求めず、命題と条件の文が合っているかを人が見直すために示す。再検証を求めるのは、同じ条件に属する命題の組が変わったとき、命題のある条件や要件の順が変わったとき、命題が別の要件に移ったときである。
- **前の版の形式のファイル**（`flowtract-saved-result/1`〜`/5`。`/5` は `v0.1.0-dev.5` が書いたもの）: そのファイルだけを「使えないファイル」として理由とともに示し、残りの結果は示す。ほかの版の形式を読み替えず、足りない情報（`/1`・`/2` には命題が属する条件が無い）を推測で補わない。そのファイルだけが挙げる対象は、有効性を確認できないと示す。今の版の `verify --save-result` で書き直す。
- **同じ形式で、文の言い回しだけが別の版のもの**: 矛盾とは扱わず、記録として読む。確かめるのは事実（成立したか、終了コード、理由のコードと命題、契約、列の違い）だけである。`message`、理由の文、読み手への注意の言い回しの違いは、再検証の理由にもならない。`message` が、事実からこの版が作る行と違うときは、画面の保存結果の記録に、違うことと、作った行を示す。信頼境界の文が違えば、`statements` の違いとして名前を挙げ、ほかの識別がすべて等しくても「再検証が必要」になる。文は、書かれているままカタログのデータに入る。画面が出すのは、保存した実行の `message` と、一致する結果の信頼境界の文であり、別の版の信頼境界の文そのものは表示しない。
- **読まないもの（3）**: 保存結果の形式でないもの、1 行目のハッシュ値が残りの内容と合わないもの（手で変えたもの）、項目が過不足のあるもの、
  **自分自身と矛盾するもの**（成立したか・終了コード・理由・最初の行・出力の列の違いが、残りの内容から計算したものと違う。結果が頼るという契約が、前提の行の契約と違う。「成立」なのに証明されていない命題や反例がある。どれなのかを、理由が述べる）、表示する SQL が記録された実装の識別と合わないもの、並べたファイルのうち Lean のソースでないものが、記録された識別と合わないもの、
  同じ対象の結果が 2 つあるもの。大きさの上限は無い（`flowtract` 自身は、ファイルの全体をメモリに読む。必要な量は、1 度の測定で、ファイルの合計の約 8 倍だった。`docs` の時間とメモリの上限は、`flowtract` が起動するプログラムに掛かり、`flowtract` 自身には掛からない）。1 つでもあれば、理由を出して 3 で終わり、カタログを書かない。
- 成果物を指定するときは、`--framework`・`--dialect`・`--engine`・`--compiled` をすべて、`--results` と一緒に指定する（そうでなければ 2）。
- **画面での見え方**（`flowtract docs-site` で組み立てたページ。`docs/viewer-spa-design.md` 5 章）: 保存した結果は、照合の状態（「一致」「一致しない（再検証が必要）」「一致するか確認できない」）と、何と何を比べたか（開くと識別ごとの値と結果）と一緒に示す。一致するときだけ、命題・条件・要件の証明状況と目的ツリーの数を、いまの状況として示す。一致しないか確認できないときは、それらを「保存した時点の対象についての記録」として要件詳細にだけ、保存したときの条件の文とともに示し（ほかの要件を変えても失われない）、一覧・横の一覧・目的ツリーには ⚠ の印だけを出す。状況は、識別子・種類・要件・属する条件・文（名前とダイジェスト）・前提がいまの命題と同じ記録にだけ付く。命題の前提には、保存した実行での使われ方（使った・使わなかった・確定できない）を添える。検証結果が無いときも、要件のレビューに使える（状況は示さない）。
- **置き方の例**: 同じ Git リポジトリの中で、`flowtract/`（要件と証明）の横に `flowtract-results/` を置く（[reference.md](reference.md) の「Recommended layout of a user's repository」）。

### 6.2 外部の前提を、何で確かめるか

文の報告は、確認することだけを、同じことは 1 度だけ書く。その項目の名前（かっこの中は、カタログでの名前）から引く。並ぶのは、このパイプラインに当たるものだけである。理由などの説明を含む全文は、JSON の `outsidePremises` にある。確かめるのは Flowtract の外で、Flowtract は結果を受け取らない。
「個別」は、このパイプラインのテーブルや設定を見るもの。「共通」は、実行のしかたを一度決めれば、どのパイプラインでも同じもの。

| 項目 | 確かめること | 確かめ方 | |
|---|---|---|---|
| `Input tables`（外部入力テーブルのスキーマ） | 列の名前、型、順序、`REQUIRED`、照合順序が、宣言のとおり。強制されない制約（主キーなど）を付けているなら、データが破っていない。`REQUIRED` の列が、実行するアカウントに NULL と見えない。**外部テーブルのファイルの行（`<テーブル>@@files`）では**、列の名前、型、順序だけで、`REQUIRED` と、配列が NULL でないことは、前提にしていない。**入力が外部テーブルなら**、読むたびにファイルを読むことができ、行が列に合い、読んでいる間は変わらない。**入力がビューか外部テーブルなら**、配列が NULL でも NULL の要素を持つものでもなく、要素の数が INT64 に収まり、`FLOAT64` に -0.0 が無い | `bq show --format=prettyjson <テーブル>` の出力を宣言と見比べるか、`flowtract import-bq-schema` で作り直して差分を見る。主キーは dbt の `unique`・`not_null`、Dataform の `uniqueKey`・`nonNull` のテスト。`type` が `EXTERNAL` なら、パイプラインを実行するアカウントで `SELECT *` の問い合わせを 1 度動かして、どの行も読めることを見る（利用料の対象になりうる。Google スプレッドシートでは、そのアカウントに、Google ドライブのファイルへのアクセスも要る）。同じアカウントで、`COUNTIF(列 IS NULL)`、`COUNTIF(EXISTS (SELECT 1 FROM UNNEST(列) x WHERE x IS NULL))`、`COUNTIF(列 = 0 AND CAST(列 AS STRING) LIKE '-%')` を数えれば、NULL の配列、NULL の要素、-0.0 があるかが分かる。どれも、その時点のファイルについての確認である。ファイルを置き換える処理が、実行と重ならないことも見る。`type` が `VIEW` なら、ビューの SQL を見る（配列は `IFNULL(列, [])` と `ARRAY_AGG(… IGNORE NULLS)`、-0.0 は `列 + 0.0` で除ける）。`REQUIRED` の列の `policyTags` に、NULL に見せるマスキングが無いことを見る | 個別 |
| `Existing tables`（既にあるテーブルのスキーマ） | 増分更新のテーブルが、報告に並ぶ列を持ち、作成の文に無い制限を持たない | 同じ `bq show`。最後に作り直した後で、SQL の列や設定を変えていないかを、Git の履歴で見る | 個別 |
| `Contracts`（外部の処理の契約） | モデルや関数が、契約の条項を守る | 契約に書いた根拠（公式文書の箇所など）を見直す。根拠が文書に無い条項は、そのモデルや関数の管理者に聞く | 個別 |
| 作成者が明示した前提 | 前提の文のとおり | dbt のテスト、Dataform のアサーション、または 1 回の集計クエリ。データで分からないものは、元のシステムの担当者に聞く | 個別 |
| `Expiration`（テーブルと行の期限） | 期限の前に読む。宣言に無い分割の期限が無い | `bq show --format=prettyjson` で、テーブルの `expirationTime` と `timePartitioning.expirationMs`、データセットの `defaultTableExpirationMs` と `defaultPartitionExpirationMs` を見る | 個別 |
| `Default collation`（既定の照合順序） | テーブルを作るデータセットに、既定の照合順序が無い | `bq show --format=prettyjson <データセット>` に `defaultCollation` が無いこと | 個別 |
| `Default time zone`（既定のタイムゾーン） | 文を実行する環境の既定が UTC。対象がビューなら、読む側も | パイプラインと同じプロジェクトと設定で `SELECT @@time_zone` を実行する。ビューを読む側は、読む人に聞く。SQL に `'Asia/Tokyo'` などと書けば、結果は既定によらない。それでも、TIMESTAMP を定数で書くか変換する SQL では、時間帯を書かないところがあるときだけ関わる、と述べる弱い項目が残る（見落としが無いことを証明していないため） | 個別 |
| `Hidden rows and values`（行と値を隠す設定） | 実行するアカウントに、すべての行が本当の値で見える | `bq ls --row_access_policies <テーブル>` と、`bq show --format=prettyjson` の列の `policyTags`。分からなければ、データの管理者に聞く | 個別 |
| `Inputs that one statement may read several times`（1 つの文が何度も読みうる入力） | 並ぶ入力が、文の途中で変わらない | `bq show` の `type` が `TABLE` なら、それでよい。`EXTERNAL` や `VIEW` なら、もとのファイルや関数を見る | 個別 |
| `Contents at an earlier point in time`（過去の時点の内容） | 時点がタイムトラベルの期間の中にあり、そのとき、宣言した列を持つテーブルだった | データセットの `maxTimeTravelHours`、テーブルの作成日時と変更の履歴 | 個別 |
| `Reading the view`（ビューを読む時点） | もとのテーブルが、最後まで終わった 1 回の実行の結果のとき読む。マテリアライズドビューでは、もとのテーブルを、ビューの後に作り直していない | 読む時刻と実行の時刻を比べる。マテリアライズドビューは、一度読んでみて、断られないこと | 個別 |
| `Contents behind the rows of the view`（ビューが返す行の時点） | 古い内容や、時点の違う内容でも、明示した前提が成り立つ | 前提を 1 つずつ見て、1 行ごとのものか、複数の行やテーブルにわたるものかを分ける。わたるものがあれば、`max_staleness` を外す | 個別 |
| `Statements of single nodes`（ノードが送る文の条件） | 報告に文ごとに並ぶこと | 並ぶ文に従う。丸め方の既定は `bq show` の `defaultRoundingMode` で分かる | 個別 |
| `Full-refresh flag`（フルリフレッシュの指定。dbt） | 並ぶモデルの SQL が、`--full-refresh` の有無で変わらない | モデルとマクロを `FULL_REFRESH` で検索する | 個別 |
| `Jobs sent again`（ジョブの送り直し） | 並ぶノードで、途中で止まったジョブを、自動で送り直さない | Dataform は `--action-retry-limit` を付けない。BigQuery の内部エラーの後には、Dataform が自分で送り直すことがあるので、実行の記録で、1 度だけ送られたことを見る。dbt は、接続の設定の `job_retries` を 0 にする。止まったときは、全件更新でやり直すか、書かれた行を見てから続ける | 共通 |
| `Moment of the run`（実行の時点） | 文が、実行の順に始まる。日時が 2000 年から 2099 年まで | 実行の順序を変えて動かさない | 共通 |
| `Capacity of the environment`（実行環境の容量） | 件数、行の番号、長さが、実行環境が計算しうるどの所でも（許されたどの順でも、条件や結合が落とす行の上でも、`RAND` や `ANY_VALUE` の許されたどの結果でも、外部の処理のどの答えについても）INT64 に収まる | 桁の見当で足りる（9,223,372,036,854,775,807 まで） | 共通 |
| `Compiled artifacts`（成果物） | 検証した成果物が、実行するプロジェクトを、実行と同じ設定でコンパイルしたもの | 実行と同じコミット、同じ変数と対象で、公式 CLI がコンパイルしたものを渡す。報告のファイルの SHA-256 で、どれを検証したかが分かる | 共通 |
| `Compile results of dbt`（コンパイル時の状態） | 結果を、申告した状態で作った。SQL が、時刻や環境やコンパイル中のクエリの結果で変わらない | `docs/assess-guide.md` 1 章の「dbt の 3 つの結果」の手順で作る。モデルとマクロを `run_query`・`env_var`・`run_started_at`・`target` で検索する | 共通 |
| `Tool version`（ツールのバージョン） | 調べていない版でも、形式と送る文が同じ | 報告の警告に出る版の変更履歴を見るか、調べた版を使う | 共通 |
| `Other writers`（ほかの処理からの書き込み） | 検証したテーブルに、ほかの何も書き込まない。SQL の使う関数、手続き、モデルも、ほかの何も変えない。契約の述べるものは、実行の前から在り、実行の間とビューを読む間に変わらなければよい | 報告が挙げる、閉包の外のノードの SQL を見る。ほかのプロジェクトや手作業は、テーブルに書ける人とサービスアカウントの一覧と、ジョブの履歴（`INFORMATION_SCHEMA.JOBS` の `destination_table`）で見る。関数と手続きは、`INFORMATION_SCHEMA.ROUTINES` の `last_altered`、モデルは、`bq show --model` の `lastModifiedTime` と、再学習の予定が実行の時間と重ならないことで見る。再学習は、予定の始まりでなく、終わる時刻で比べる。どちらの時刻も、最後の変更だけを示す。モデルの時刻は、説明を変えただけでも進む。消されたものは、時刻を残さない。次の変更は、どちらの時刻にも現れないので、管理する人に尋ねる: リモート関数の先のコード、リモートモデルの先のエンドポイント、`library` のファイル、中から呼ぶほかの関数やモデル（1 つずつ同じように見る）。変えられる人の一覧も見る | 共通 |
| `The run`（ノードの実行） | SQL が BigQuery で有効で、全部のノードが、依存の順に成功する。並ぶ `GRANT` などの文も成功する。並ぶノードで、集約関数が、落とす行のために失敗することが無い | 落とす行も足した合計が型の限界からずっと離れていれば、集約の項目は満たされる。ほかは、前もってなら、ドライラン（`dataform run --dry-run`、`bq query --dry_run`）。後なら、実行の記録 | 共通 |
| `Statements of the framework`（作成・更新の処理） | フレームワークが送る文が、Flowtract の書いた文と同じ | 信頼するもの。疑うときだけ、ジョブの履歴の SQL と、`flowtract translate` の出力を比べる | 共通 |
| `Macros of the project`（プロジェクトのマクロ。dbt） | 警告 `macro_may_replace_builtin` が挙げるマクロが、dbt の送る文を変えない | 挙がったマクロの本体を読み、組み込みのものと比べる。分からなければ、ジョブの履歴の SQL と、`flowtract translate` の出力を比べる | 個別 |

## 7. 終了コードと、断られる場合

| コード | 意味 | 例 |
|---|---|---|
| 0 | `verify`: 検証成立。`check`: 問題なし（検証ではない）。`instruct`: 作業パッケージを出した（検証ではない） | |
| 1 | `verify`: 証明されていない命題がある、反例が確認された（5.1 節）、SQL の出力の列の名前が仕様と違う、または検証するものが無い。`check`: 問題がある | 証拠が無い。定理の型が今回の目標でない（SQL が変わった、生成されたモジュールが古い・書き換えられた、別の命題の定理）。`sorry` や余分な公理。命題が 1 つも無く、証拠も無い。**正常実行の命題（Flowtract が生成する。5 章）が証明されていない** |
| 2 | コマンドラインの誤り | 必要なオプションが無い。`check` に `--out` |
| 3 | 入力が使えない | `[verify]` が無い。**プロジェクトがビルドできない**（`lake build` の出力を添える）。`systems`・`evidence` の定数が無い、リテラルでない。対象の要件体系が無い、複数ある。命題が 1 つも無いのに証拠がある。要件の文が、入力でも宣言されたテーブルでもない名前を引く。前提が、どの読み取りかを言わずに、または無い読み取りの名前で、入力を挙げる（3.5）。成果物の不足・不整合（`read` と同じ。dbt の増分更新のモデルに要るコンパイル結果を渡していないことを含む）。宣言スキーマが無い。書き込みが許されない。**プロジェクトのモジュールの出どころが、決まりに合わない**（下の「断られるプロジェクトの構成」）。**仕様のコンパイル済みのファイルが、証明のビルドの間に変わった**。**ソースを写せない、または、ソースや成果物が、実行の初めに読んでいる間に変わり続けた** |
| 4 | 対応範囲外 | 対応していない SQL と更新の方式（`translate` と同じ）。`instruct --task repair --artifact proof`。`instruct`・`check`・`verify` の `--requirements`。**プロジェクトの構成が `lakefile.lean` で書かれている** |
| 5 | ツールの失敗、資源の上限 | `lake` が起動できない（ツールチェーンが無い。Windows では、ビルド領域の中の実行のディレクトリのパスが 258 文字を超える場合も: メッセージが、何文字短い場所に移せばよいかを言う）。**モデルの項、要件体系の読み取り、証拠の読み取り、契約の読み取り、外部入力テーブルの宣言の読み取りのどれかを、カーネルが確かめなかった（モデルの証明書。8 章）。** **プロジェクトの Lean のツールチェーンが、検証器がビルドされたものと違う。** ビルド領域を作れない、ロックできない、消せない、写しの lakefile やマニフェストを書けない。`lake` が、終了コードを返さずに終わった（強制終了など）。`lake env` が失敗し、`lake --version` も動かない。時間・メモリの上限で止まった。検査を行えなかった（カーネルの資源切れなど）。コンパイル済みのモジュールを読めない。解析器の異常 |

**要件体系そのものの欠陥は、証明をビルドする前に断る。** 対象の要件体系が無い、要件の文を読み取れない、要件の文が `columns` に無い出力の列を引く、などの、
仕様の定数だけで決まる誤りでは、`verify` と `instruct` は、証明のビルドも SQL の変換も待たずに 3 で終わる。このとき出すのは終わりの理由だけで、
対象の識別や依存閉包を載せた報告は出さない。

標準エラーに `NOTE: the answers of the SQL analyzer are asked for in rounds, …` と出ることがある。解析器への問い合わせを、1 つの会話にまとめられず、
1 段ずつ別のプロセスで行ったことと、その理由を述べる。結果は同じで、時間が長くかかるだけである。保存した結果には入らない。

- **検査を行えなかったことは、「証明されていない」ではなく、ツールの失敗（5）である。** 失敗（5）は、SQL や証明についての言明ではない。
- 0 でない終了では、「成立」と書いた報告は出ない。上限で止まった実行は、報告を書かない。
- ビルドできないときのメッセージは、`lake` が出力したものを添える。その中の、プロジェクトのディレクトリ（コマンドラインに書かれた形に置き換える）、
  ツールチェーンのディレクトリ（`<lean toolchain>`）、依存パッケージのディレクトリ（`<package>`）、ホームディレクトリ（`<home>`）は、置き換える。
  置き換えは文字列の一致で行う。**これらの外の場所のパスや、別の綴り（8.3 形式の短い名前、シンボリックリンクを解決した形など）で出力されたパスは、
  そのまま残りうる。** 検証の報告、作業パッケージ、生成されるモジュールには、この機械のパスは入らない（コマンドラインに書かれた引数は、書かれたとおりに現れることがある）。
- **`--format json` の終わり方。** 標準出力は、必ず 1 つの JSON 文書で、`schema`（`flowtract-verify-output/5`、`flowtract-check-output/3`、
  `flowtract-instruct-output/1`）、`message`、`exit`（プロセスの終了コードと同じ）、`reason`（`code` と `text`）を持つ。`verify` では `established`、
  `check`・`instruct` では `verification: "none"` も持つ。報告に至らなかった終わりの文書は、これらと `target`、`detail` を持ち、
  モジュールの出どころの決まりやビルドで終わったときは、どの決まりで終わったかを表す語 `cause` も持つ（下の表。`reason.code` より細かい。終了コードには関わらない）。
  文書の言葉は、検証器（Lean）が決める。検証器を起動できないときだけ、シェル（Rust）が同じ形の文書を作る（`reason.code` は `usage`・`input`・`failed`）。
  例外: `instruct --format json` で `--out` が無いときは、標準出力は作業パッケージそのもの（形式 `flowtract-work-package/4`）である。
- **検証器を起動できないとき**（Lean のツールチェーンが取得されていない、など）は、何が起動できなかったかと、取得のコマンドを書いたメッセージで終わる（5）。
- **ツールチェーンの照合。** 検証器は、読み込んだ Lean の配布物のモジュール（`Init` など）のヘッダ（Lean の版とリビジョン）が、検証器がビルドされたときのものと
  同じであることを確かめる。違えば 5 で、SQL や証明についての言明ではない。報告の「Tools」に、検証器がビルドされた Lean の版とリビジョンが出る。
  比べるのはヘッダだけで、配布物のモジュールの内容は比べない（信頼境界。8 章）。
- **ビルドできないときの終了コード**（原因が入力に在れば 3、Flowtract 自身の処理の失敗なら 5）。`lake build` が失敗の終了コード
  （1〜255）で終われば 3（`projectDoesNotBuild`。原因は、ソース、lakefile、依存パッケージに在る）。ただし、資源の上限への到達が原因と特定できたとき（Flowtract が生成した証明目標のモジュールを、Lean が上限のために読めなかったときを含む）は、どの OS でも 5（下の「上限」）。`lake` が終了コードを返さずに終わったとき
  （強制終了など）は 5。`lake env` が失敗したときは、`lake --version` が動けば 3（プロジェクトの設定を `lake` が読めない）、動かなければ 5
  （ツールチェーンの問題）。`lake` を起動できないときは 5。
- **`sorry` を含むファイルは、ビルドは通り、1 になる**（Lean は `sorry` を警告にする。プロジェクトが警告をエラーにしていれば 3 になる）。
- SQL を変えたあとは、生成されたモジュールが古くなる。古いモジュールに対する証明が、そのままビルドできれば 1、できなければ 3 になる。
  ただし、SQL の変更が今回の目標を変えないとき（たとえば、注釈や空白だけを変えたとき）は、古いままでも成立する。出力の列の名前だけを変えたときは、目標は変わらないが、仕様の述べる列と違うので成立しない。
  列の数か、型の並びが変わったときは、仕様の文が対象のテーブルの列に合わないので、`verify` は 3（`types`）で終わる。同じ型の列が入れ替わっただけなら、列の名前の違いであり、1（`outputColumns`）で終わる。
  `instruct` で作り直す。

**資源の上限。** `--time-limit`（秒。実行の全体。既定 3,600）と `--memory-limit`（MB。起動したプログラム 1 つごと。既定 8,192）。
**既定の値は、オプションで変える**（設定ファイルは無い）。たとえば、Mathlib の全体を import する証明で、検証器が既定のメモリの上限で止まる（5、理由 `memoryLimit`）ときは、
`flowtract verify … --memory-limit 28000` のように、MB の数を付けて実行する（下の「資源の目安」）。時間も同じで、`--time-limit 7200` のように秒の数を付ける。
時間の上限は、どの OS でも働く。メモリの上限は、Windows と Linux だけで、起動したプログラムのメモリを数ミリ秒ごとに測って止める方法である
（**macOS には、メモリの上限は無い**。できる範囲での実装である）。`lake` が起動するコンパイラにも、1 つずつ上限がかかる（Linux では 1 秒に数回測って止める。ファイルから読み込んだ共有のページは数えない）。`flowtract` 自身のメモリには上限が無い。
ビルドが失敗したときの終了コードは、どの OS でも同じ規則で決まる: 資源の上限に達したことが特定できれば 5（理由 `memoryLimit` など）、特定できなければ 3（プロジェクトがビルドできない）。
特定できることは OS によって違う。Windows では、コンパイラが上限に達したことが OS の記録から分かる（それがビルドの失敗の原因であることは推定で、診断もそう書く）。
Linux では、測っている間に上限に達したコンパイラを止めたときに分かる。macOS では、メモリについては分からない。出力にメモリ不足を思わせる文があるだけのときは 3 のままで、診断に推定として書く。
`lake` が起動したプログラムは、`lake` とともに終わる: Windows ではジョブオブジェクトによる。Linux と macOS では、`lake` を独自のプロセスグループで起動し、

**大きいモデルと、Lean の上限。** 列が数百、分岐や定数が数百から数千、依存が 200 近いテーブルでは、Lean の既定の上限（再帰の深さと、1 つの定義の計算時間）で、証明目標のモジュールが
読めない。そのため `instruct` は、大きいモジュールの先頭に `set_option maxRecDepth 1000000` と `set_option maxHeartbeats 0` を書く（`import-bq-schema` が書くスキーマのモジュールも同じ）。
定義の内容も、カーネルの検査も変わらない。小さいモジュールには書かない。**この設定は import した側には届かない**ので、証明のモジュールにも同じ 2 行を書く（作業パッケージの骨組みに入っている）。
それでも Lean が証明目標のモジュールを読み切れなければ、`verify` は 5 で終わり、モジュールの名前、上限の種類、大きさを示す（モジュールが今回のものと同じときだけ。違えば `STALE GOALS`、3）。
`instruct` はモジュールをコンパイルしないので、これは `verify` で分かる。証明のモジュールの失敗は、上限によるものでも 3 である（作者が設定できる）。
約 2,000 を超える列を、要件のモジュール（`outputColumns` など）に書くときも、そのモジュールの先頭に同じ 2 行が要る。
**1 つの文が選ぶ列の数の目安**（Linux の 1 台での測定。保証ではない）: 列を 500 選ぶ文は、既定のメモリの上限（8,192 MB）で検証できた（最大 5.9 GB）。1,000 では上限を超えて 5 で終わる（`--memory-limit` で広げる）。
2,000 では 13,500 MB でも足りなかった。カーネルが列を 1 つずつ探すので、選ぶ列の数の 2 乗でメモリを使うからである。

**メモリが多く要りうる形**（同じ測定）: 前提が両立することの証明（`satShown_computed`、例の入力でのパイプラインの計算）は、行数を測る演算の下だけを計算して済ませる。それで決まらないとき（行数などが上限を超えうるとき、
文字列や配列の長さを式で測るとき、大きさを副問い合わせや再帰の中で測るとき）は、パイプラインの全体を計算するので、メモリが数 GB 増えうる。例の入力の行を減らし、値を短くすると、減る。

上限で止めるとき、`lake` が終わったとき、端末やセッションからのシグナル（SIGINT〔Ctrl-C〕、SIGQUIT〔Ctrl-\\〕、SIGTERM、SIGHUP）を受けたときに、グループの全体を止める
（シグナルで終わったときの終了コードは、128 にシグナルの番号を足した値である）。
`flowtract` 自身が強制終了（SIGKILL）されたときと、グループを離れたプログラムは、止められない（コンパイラが残りうる）。
止めるのは、ふつう、`lake` の終了状態を受け取る前である。それができないとき（Linux と macOS 以外の Unix 系の OS など）は、直後に止めるので、そのわずかな間に同じ番号で作られた別のグループを止める可能性が、理屈の上では残る。
残ったコンパイラが書くのは、その実行のディレクトリで、あとの実行は、それを読まない（7 章）。

**断られるプロジェクトの構成（`lakefileNotToml` は 4、ほかは 3。`--format json` の `cause` の語）。**

メッセージは、**どのパスが**、**なぜ**断られ、**どうすればよいか**（`What to do:` のあと）を書く。`--format json` では、そのパスが、`cause` と並ぶメンバー `path` にも出る
（`lakefileNotToml`・`manifestMissing`・`buildAreaNotOwn`・`sourcesNotCopied`・`namedPathNotFollowed`・`namedPathAccessDenied`・`namedPathNotUsable`・`sourcesChanging`・`formalPackageNotOfThisTool`・`packageNotAsPinned`。プログラムや外部 AI が読むためのもの）。
書き方は、利用者が指定したとおりのプロジェクトのパスに、`/` と、その下のパスを続けたものである（ローカルのパスで要求されたパッケージは、マニフェストの `dir` を続ける。`dir` が絶対パスなら、
それを出力せず、`<package 名前>` と書く）。1 つのパスに決まらないときは、`path` は無い。

| `cause` | 何が断られるか |
|---|---|
| `lakefileNotToml` | プロジェクトのディレクトリに `lakefile.lean` が在る（`lake` は、それを `lakefile.toml` より優先する）。Flowtract は、ソースの写しの lakefile から出力先のキーを取り除き、取得済みのパッケージの場所を書くので、機械的に読み書きできる `lakefile.toml` のプロジェクトだけに対応する（対応範囲外、4）。**ローカルのパスで要求したパッケージ（写してコンパイルし直すもの）に `lakefile.lean` が在る場合も、同じく 4 で断る**（`verify`・`check`・`instruct`・`translate` のどれも）。**`lake-manifest.json` が、ローカルのパスで要求したパッケージの設定ファイル（`configFile`）として `lakefile.toml` 以外を挙げている場合も、4 で断る**（`lake` は、マニフェストが挙げる設定ファイルを読む。Flowtract が出力先のキーを取り除くのは `lakefile.toml` だけなので、別の名前の設定ファイルは扱わない。マニフェストを手で書き換えた場合に起こる）。対処: そのディレクトリで `lake translate-config toml` を実行すると、`lakefile.lean` から `lakefile.toml` を作れる（Lean で計算している設定は失われるので、見比べる）。`lakefile.lean` を消し、`lake build` で確かめ、プロジェクトで `lake update` を実行してマニフェストを書き直させる。外部 AI に任せられる作業である。リビジョンを固定したパッケージ（Mathlib など）の lakefile は、どちらの形でもよい |
| `manifestMissing` | プロジェクトに `lake-manifest.json` が無い。`lake` は、無ければ、依存パッケージを解決し直して、このファイルをプロジェクトに書く。Flowtract は、ビルド領域の外のプロジェクトに何も書かせず、パッケージの版も選ばない。**プロジェクトのディレクトリで `lake update` を 1 回実行して作り、プロジェクトと一緒に管理する**（依存パッケージが無いプロジェクトでも要る）。パッケージのディレクトリが既に在れば、**先に消す**（この章の「`lake` を動かす前に」） |
| `buildAreaNotOwn` | `.flowtract`、`.flowtract/build` または `.flowtract/lock` が、プロジェクトの中の本物のディレクトリ（ファイル）でない（リンク、ジャンクション、別の場所に解決されるパス）。何も消さず、何もビルドしない。対処: その場所に在るものを確かめて、よそへ移す（領域は、次の実行が自分で作る） |
| `sourcesNotCopied` | ソースの写しを取れない: 読めないファイル、**ファイルまたはディレクトリを指すリンク（シンボリックリンク、ジャンクション）が、プロジェクトのディレクトリか、ローカルのパスで要求されたパッケージのディレクトリの中に在る**（写しは、リンクをたどらない。対処: リンクの代わりに、ファイルやディレクトリそのものを置く。共有する定義のディレクトリなら、ローカルのパスのパッケージとして要求する。どこも指していないリンクは、飛ばすだけで、断らない）、ローカルのパスで要求されたパッケージに `lakefile.toml` が無い（または、出力先のキーを取り除けるところまで TOML として読めない）、リビジョンを固定したパッケージの名前がディレクトリの名前にならない、Unicode でない名前、`lake-manifest.json` が読めない、マニフェストがローカルのパスで指すパッケージのディレクトリが無い、マニフェストが同じディレクトリを 2 つのパッケージとして（またはプロジェクト自身のディレクトリをパッケージとして）指している、名前が `.lake`・`.flowtract`・`.git` と大文字・小文字だけが違うファイルやディレクトリが在る（それが写さないディレクトリかどうかは、ファイルシステムによって変わるので、推測しない。名前を変える）、マニフェストに、この版が知らない種類のパッケージが在る |
| `namedPathNotFollowed` | 指定されたパス（`--project`、`--compiled…`、ローカルのパスのパッケージのディレクトリ）の途中に、Flowtract が自分でたどれないリンクが在る（7 章「指定されたパスの途中のリンク」）。メッセージは、途中のどのリンクかを挙げる。対処: リンクの指す先の場所を、直接指定する（パッケージなら、`lakefile.toml` の `[[require]]` の `path` を直して `lake update`）。または、ふつうのディレクトリのパスを指すリンクとして作り直す |
| `namedPathAccessDenied` | 指定されたパスの途中に、この利用者が見ることのできない（属性も読めない）ディレクトリが在る。Windows は、上のディレクトリに権限が無くても、その下の、権限の在るディレクトリを使わせるので、Flowtract 以外では問題なく使えている場所でも起こる（共有ドライブの、下のディレクトリだけに権限をもらっている場合など）。Flowtract は、途中の項目が読んでいる間に入れ替わらなかったことを確かめるために、それぞれを見る。見られない項目は見張れないので、**リンクが無くても断る**（対応範囲の制限）。メッセージは、どのディレクトリかを挙げる。対処: そのディレクトリの属性を読む権限をもらう。または、途中のどのディレクトリも見られる場所に、プロジェクトや成果物を移す |
| `namedPathNotUsable` | 指定されたパスが、ファイルやディレクトリの名前として使えない: ワイルドカード（`*`・`?`。展開しない）など、名前に使えない文字が在る、装置の名前である（Windows の `NUL` など）、途中の項目がディレクトリではなくファイルである、または、システムが途中の項目を見られない。メッセージが、どれかを挙げる |
| `sourcesChanging` | ソース（プロジェクトと、ローカルのパスで要求されたパッケージ）またはコンパイル済みの成果物が、読んでいる間に変わり続けた（ソースと成果物をひとまとめにして、3 回まで読み直す）。メッセージは、最後に見つけた違いのファイル（またはディレクトリ）の名前を挙げる。**プロジェクトの中に、ほかのプログラムが書き続けるファイル（ログなど）が在ると、どの実行も、これで終わる**: そういうファイルは、プロジェクトやパッケージのディレクトリの外か、写さないディレクトリ（`.lake`・`.git` など）の中に置く。2 回読んだバイト列が同じでも、その間にファイルが置き換えられた・書き直された・ディレクトリにファイルが足された（消された）ことを、ファイルシステムの情報（どのファイルか、大きさ、最終変更の時刻）から見つけたときも、これである。ほかのプログラム（エディタの保存、コンパイル中の Dataform・dbt、生成スクリプト）が書き終わってから、もう一度実行する |
| `moduleNotFound` | プロジェクトが読み込むモジュールのコンパイル済みのファイルが、`lake` の示した場所に見つからない |
| `moduleNotOfThisRun`・`constantNotOfThisRun` | `[verify]` が名前を挙げたモジュール、または要件体系・文・前提・証拠の定数が、ビルド領域にコンパイルされたモジュール（プロジェクト自身のモジュール）に無い。別のパッケージに置いた要件体系は、これで断られる。**また、プロジェクトが読み込むモジュール（Lean の配布物のものを除く）が、この実行のディレクトリ（プロジェクトの写しと、ローカルのパスで要求されたパッケージの写しのビルド）でも、在るままを使う場所（取得済みのパッケージのディレクトリ、形式パッケージ）でもない場所から読まれた**（`moduleNotOfThisRun`。`translate` が使うモデル生成器も、同じ規則で断る） |
| `formalPackageNotOfThisTool` | プロジェクトが読み込むモジュールのうち、形式パッケージのモジュールの名前を持つものが、**どこから読まれたものであっても、このツールがビルドされたときの形式パッケージのコンパイル済みのモジュールではない**（コンパイル済みのファイルの大きさか内容〔64 ビットのハッシュ〕が違う）。または、ローカルのパスで、形式パッケージの名前（`flowtract-formal`）で要求しているパッケージから、ツールに無いモジュールを読み込んでいる。または、そのパッケージの `lakefile.toml` が出力先（`buildDir` など）を指定している（`lakefile.toml` が無い、`lakefile.lean` が在る場合も）。形式パッケージを書き換えてコンパイルし直した、別の版の Flowtract の形式パッケージである、名前だけが同じ別のパッケージである、コンパイル済みのファイルが壊れている、のどれでも、こうなる。対処: このリリースのタグで要求しているのにこうなるときは、ファイルが壊れている。プロジェクトの `.lake/packages/flowtract-formal/.lake/build` を削除して、もう一度実行する（ソースからコンパイルし直す。削除のあとで `flowtract upgrade --apply yes` を実行すれば、配布物のモジュールを置き直す）。そうでなければ、この版の Flowtract に属する形式パッケージを、変えずに、コンパイル済みのまま要求する（形式パッケージを変えたのなら、ツールの実行ファイルもビルドし直す）。別のパッケージなら、別の名前にする（ローカルのパスのパッケージとして、写してコンパイルし直される） |
| `packageNotAsPinned` | マニフェストが**リビジョンを固定したパッケージ**（Mathlib など）が、プロジェクトのパッケージのディレクトリに無い、それ自身の Git のリポジトリでない、またはマニフェストと別のリビジョンに在る。**`lake` を起動する前に確かめる**（まずファイルを読み、`.git` に `HEAD`・`objects`・`refs` が在ること。`git` は、どれかが欠けたものをリポジトリと認めず、上のディレクトリのリポジトリ、つまり利用者のリポジトリを操作する。空の `refs` は、空のディレクトリを消す道具やコピーで失われることがある）。次に、`git` に、そこで操作するリポジトリのルート・`.git`・コミットを問い〔`git rev-parse`。読むだけ〕、パッケージのディレクトリ自身のものであることを、リンクと大文字・小文字を解決して比べる（設定 `core.worktree` は、ここで分かる。`git` を起動できないときは、ファイルだけで決める）。`lake` は起動せず、何も取得しない。使えないパッケージを、**すべて**、1 つのメッセージで挙げる。`git` が答えない（60 秒）ときと、別の利用者が所有するので `git` が断る（`safe.directory`）とき、そのほかの誤り（読めない設定ファイルなど）で終わるときは、壊れているとは言わず、`git` の言葉を添えて、その理由と直し方を示す（壊れていると言うのは、`git` が、そこをリポジトリと認めないか、コミットが無いと言うとき）。リンクの先に在って、別のリビジョンのものは、壊れているものと同じに扱う。対処は、全体で 1 つで、メッセージが示す（この章の「`lake` を動かす前に」） |
| `releaseWouldBeReplaced` | リビジョンを固定したパッケージの `.lake` に、コンパイル済みの配布物のファイルが在るが、`lake` が、いまのパッケージの配布物だと認めない（横の記録 `.trace` が無い、別のタグのもの）。配布物を必要とするビルドでは、`lake` は、そのファイルを消して、ダウンロードし直そうとする。Flowtract は、ダウンロードせず、パッケージの中のものを消さないので、その前に断る。このビルドで配布物が要るかどうかまでは調べないので、要らない場合にも断る。対処: そのファイルを、パッケージの `.lake` の外へ移す（任意の配布物なら、`lake` がソースからビルドする）。必須なら、メッセージが示す手順で、`lake` に取得させる |
| `specificationImportsProofs` | `specification` のモジュールが、`proofs` のモジュールか、生成されるモジュール（`goals`）を import している（`flowtract.toml` で `proofs` のモジュールを `specification` に並べた場合を含む） |
| `constantNotOfSpecification` | 要件体系の定数、要件の文、前提、宣言スキーマの定数が、`specification` のモジュール（とそれが import するモジュール）でなく、証明と一緒にビルドされるモジュールで定義されている |
| `firstPhaseBuiltMore` | 第 1 段のビルド（仕様のモジュールだけを頼む）が、仕様が import しないモジュールを、実行のディレクトリ（実行の初めには空）にコンパイルした: lakefile が、頼まれた以上のものをビルドさせている |
| `specificationChanged` | 判定のときに検証器が読み込んだ仕様（要件体系、文、前提と、それらと証明目標の定義が参照する、プロジェクト、形式パッケージ、ほかのパッケージの宣言）が、第 1 段のあとに検証器が識別したものと違う。または、仕様として読むコンパイル済みのファイルが、第 1 段のあとに変わった、消えた、別の場所から読まれた。または、判定のときに読んだ宣言スキーマか契約が、SQL の変換に使ったものと違う。実行の途中でプロジェクトのソースを保存しても、これにはならない（実行は、開始時点の写しをビルドする）。原因になりうるのは、証明のファイルがビルドのときに動かすコード、実行の途中で変わった、写さないパッケージ（形式パッケージ）のソース、ほかのプログラムである |
| `projectDoesNotBuild` | `lake build` が失敗した（第 1 段か第 2 段かを、メッセージに書く）。または、`lake` がプロジェクトの構成を読み込めない（lakefile、マニフェスト、要求するパッケージが使えない）。`lake` の出力が `lake update` などを勧めているときは、その前に、パッケージの状態に合う手順を示すので、そちらに従う |

**外部の Lean のパッケージ（Mathlib など）を使える。** 関係のないパッケージが在るだけで断られることは無い。パッケージは、マニフェスト（`lake-manifest.json`）での指し方で、扱いが 2 つに分かれる。

| パッケージ | 扱い |
|---|---|
| **ローカルのパスで要求されたもの**（マニフェストの `type` が `path`。別のパッケージを通して要求されたものを含む） | **プロジェクト自身と同じく、実行のたびに、ソースの写しを取って、コンパイルし直す。ディレクトリがどこに在っても同じである**（プロジェクトの外、プロジェクトの中、`.lake` の下、取得済みのパッケージのディレクトリ〔`.lake/packages` や `packagesDir` で指定した場所〕の中。扱いを決めるのは、マニフェストの `type` だけである）。`lakefile.toml` で構成する（`lakefile.lean` が在れば 4）。 前の実行や、利用者の `lake build` がコンパイルしたものは、使わない。パッケージのモジュールが処理の途中で読むファイル（`include_str` など）だけが変わっても、次の実行は、いまの内容で判定する |
| **リビジョンを固定したもの**（`type` が `git`。Mathlib など。`lake` が、プロジェクトのパッケージのディレクトリ〔ふつう `.lake/packages`〕に取得したもの） | **在るままを使う**（信頼境界。8 章）。それ自身のリポジトリとして、マニフェストのリビジョンに在ることを、`lake` の起動の前に確かめる（違えば 3、`packageNotAsPinned`。手元の変更は、探さない）。コンパイル済みのモジュールは、`lake` が古いと判断したものだけを作り直す |
| **Flowtract の形式パッケージ**（名前 `flowtract-formal`。ローカルのパスで要求していても） | **在るままを使う**（写さない）。ただし、**名前では識別しない**: プロジェクトが読み込む、形式パッケージのモジュールの名前を持つモジュールの 1 つ 1 つが、**どこから読まれたものでも**、このツールがビルドされたときの形式パッケージのモジュールと、大きさと 64 ビットのハッシュで一致し、そのパッケージからほかのモジュールを読み込まず、そのパッケージの `lakefile.toml` が出力先を指定していないときだけである。そうでなければ 3（`formalPackageNotOfThisTool`）。だから、名前だけが同じ別のパッケージや、書き換えてコンパイルし直した形式パッケージが、コンパイルし直しの規則を免れることは無い（残る限界は 8 章）。形式パッケージを毎回コンパイルし直すと、開発機で 約 35 秒・約 158 MB が、実行のたびに掛かる（測定 1 回）ので、こうしている。この扱い（形式パッケージだけを、コンパイルし直しの例外にして、照合に替えること）は、実装者の判断である |

- 証明も、要件の文も、パッケージの定義と定理を使える。共有の定義や前提を、別のパッケージに置いて import することもできる。
  ただし、**`[verify]` が名前を挙げるモジュールと、要件体系・文・前提・証拠の定数そのものは、プロジェクト自身のモジュールに置く**（`moduleNotOfThisRun`・`constantNotOfThisRun`）。
- **公理の検査は、パッケージの中まで及ぶ。** 証拠の定理が、直接または間接に依存する公理を、パッケージの宣言を通って集める。許されるのは
  `propext`・`Classical.choice`・`Quot.sound` だけで、パッケージが宣言した公理に依る証明は、受け付けない（1）。
- **仕様の識別値は、パッケージの定義の内容を含む。** 要件の文や前提が参照するパッケージの宣言は、型・定義の本体・構成子まで、識別値に入る。
  パッケージの版を変えて、要件が参照する定義が変われば、識別値（報告の `Specification` と、文ごとの識別値）が変わる。
- **`lake` を動かす前に（パッケージを取り直すとき）。** 壊れたパッケージ（`.git` が欠けているなど）が在ると、`lake` と `git` は、上のディレクトリのリポジトリ、つまり利用者のリポジトリを操作し、取得元・タグ・作業ツリーを書き換えうる。
  `flowtract` のメッセージは、`lake` を勧める前に、パッケージの状態を見て、次のどれかを示す。自分で `lake update` や `lake build` を動かすときも、同じにする。
  1. **壊れたものが 1 つでもある、マニフェストが無い・読めない（どれが正しいか分からない）、別のリビジョンに在るものがリンクの先に在る**: パッケージのディレクトリ（ふつう `.lake/packages`）を**丸ごと消してから**、`lake` を動かす（Mathlib は、ビルドの前に `lake exe cache get`）。挙がったものだけを消して動かさない。手を加えたパッケージがあれば、先に写しを取る。
     **リンクは、リンクだけを消す**（Windows の cmd では `rmdir <リンク>`、ほかでは `rm <リンク>`）。リンクの先は、別に使っているリポジトリかもしれないので、消さない。
  2. **無いものと、別のリビジョンのものだけ**: `lake build` を 1 回。
  3. **`git` が答えない、所有者が違う、`git` が別の誤りで終わる**: 壊れているとは限らないので、すぐには消さない。示された原因を直して、`flowtract` をもう一度動かす。
  プロジェクトに `.lake/package-overrides.json` が在ると、利用者の `lake` は、マニフェストよりそれに従う。`flowtract` は、マニフェストに従う。名指すものが違えば、`lake build` をしても合わないので、先に消すか、内容を lakefile に書く。
- **パッケージの取得とビルドは、Flowtract の外である**（信頼境界。8 章）。Flowtract は、何も取得せず、`lake` に、パッケージの取得もチェックアウトもさせない:
  マニフェスト（`lake-manifest.json`）が固定した版のパッケージは、先に、プロジェクトで `lake build` を実行して取得しておく（Mathlib は、その前に `lake exe cache get`）。無ければ 3（`packageNotAsPinned`）。
  写しには、これらのパッケージの場所を書いた一覧（`lake` の `.lake/package-overrides.json`）を置くので、`lake` は、取得やチェックアウトのための `git` を動かさない。
  パッケージが、自分の lakefile で、コンパイル済みの配布物を求めるとき（`needs = ["@<パッケージ>:release"]`、`optRelease`）も、ダウンロードさせない（`lake` がダウンロードに使うプログラムを指す変数 `CURL` に、在りもしない名前を渡す）。手元に在って、`lake` の記録（`<配布物>.trace`）が、いまのパッケージの配布物のものだと言えば、それを使う。記録が無いか、別の配布物（別のタグなど）のものなら、`lake` は、そのファイルを消してからダウンロードしようとするので、ビルドの前に `lake` に尋ね（`lake build --no-build`）、消されるときは、何もビルドせずに断る（3、`releaseWouldBeReplaced`。ファイルはそのまま残る）。配布物のファイルは、`.lake` の中の `.tar.gz` で終わるものと、パッケージの lakefile が名前をそのまま書いたもので見分ける（lakefile.lean が別の名前を計算で作るものは、見分けられない。そのときは、`lake` が消しうる）。無ければ、必須の配布物ならビルドが失敗し（3、`projectDoesNotBuild`）、任意の配布物なら `lake` がソースからビルドする。
  Flowtract は、`lake` に `--update` を渡さない。在るままを使うパッケージのコンパイル済みのモジュールは、作り直さず、ハッシュも取らない。
- 在るままを使うパッケージは、それぞれ自分のディレクトリにビルドされる（`lake` の動作）。ビルド領域に入るのは、プロジェクト自身のモジュールと、
  ローカルのパスで要求されたパッケージのモジュールである。後者のパッケージのディレクトリ（利用者がそこでビルドした `.lake/build` を含む）は、読みも書きもしない。
- **写しが覆わないもの**: lakefile がソースとして指す、またはソースが処理の途中で読む、プロジェクトとパッケージのディレクトリの外のファイル（絶対パスや、`..` でパッケージの外に出るパス）は、
  その場所から、ビルドが読む時点の内容で読まれる。プロジェクトの `.lake/package-overrides.json` は、写さないので、使われない（マニフェストのとおりに解決される。写しに在る同じ名前のファイルは、Flowtract がマニフェストから作る）。
  ローカルのパスで要求されたパッケージが大きいと、その写しとコンパイルの時間が、実行のたびに掛かる。
- **外部のパッケージを使わないプロジェクトの目安**（Linux、4 コア、メモリ 16 GB の機械での測定。目安であって、保証ではない）。`instruct` も `verify` も、最終テーブル 1 つにつき 約 40〜60 秒、
  起動したプログラムを合わせたメモリの最大は 約 3.3〜4.3 GB であった（30 ノード程度の Dataform と dbt のプロジェクトの `instruct` と、契約の見本などの `verify`）。
- **Mathlib を使うときの目安**（Windows での測定。`testdata/shop/mathlib-example`。目安であって、保証ではない）。検証器は、プロジェクトが import する
  モジュールのすべてを、自分のメモリに読み込むので、**メモリは、import するパッケージのモジュールの量に比例して要る。**
  Mathlib の一部（`Mathlib.Algebra.Order.BigOperators.Group.List` など）だけを import する例では、1 回の検証が 約 30 秒（Mathlib をまだ読み込んでいない最初の実行は 約 1 分）、検証器のメモリの最大は 約 5.5 GiB である。
  **証明のファイルが Mathlib の全体を import する（`import Mathlib`）と、既定のメモリの上限（8,192 MB）で止まる（5）。** `--memory-limit 28000` を付けると成立し、約 65 秒、約 17.5 GiB であった。
  必要なモジュールだけを import するか、`--memory-limit` を上げる。Mathlib 自体のディスクの量は、コンパイル済みのものを含めて 約 6.8 GiB であった。
- Mathlib を要求するだけで、どこからも import しないプロジェクトは、Mathlib が無いときと同じ識別値で成立する。

**実行されるもの（隔離はしない）。** `lake build` は、プロジェクトの lakefile と Lean のファイルの処理を実行する。Lean のファイルは、処理の途中で任意のコードを、
呼び出した人の権限で実行できる（`#eval`、マクロ、エラボレータ、`initialize` など）。**証明のファイルも同じである。** Flowtract は、これを制限しない。プロジェクトが別のツールチェーンを求め、`PATH` の `lake` が elan のものなら、elan がそれを取得しようとする
（Flowtract 自身は、どこにも接続しない。依存パッケージの取得は、させない）。パッケージの lakefile などのコードが、自分で `git` を動かしたり通信したりすることは、防がない。検証器は、コンパイル済みのモジュールをデータとして読み、プロジェクトのコードを評価しない。
ビルドの出力は、プロジェクトの中のビルド領域（`.flowtract`）に書かれる。

**ビルド領域（`<project>/.flowtract`）。** `verify`・`check`・`instruct`・`translate` は、利用者のビルドの出力（`.lake/build`）を、読まず、書かず、消さない。
代わりに、プロジェクトの中に、Flowtract 自身の領域を持つ。

| 領域の中 | 何か |
|---|---|
| `build/` | **実行のたびに、中身ごと消して作り直す。** 中には、この実行のための新しい空のディレクトリが 2 つ在る: 実行のディレクトリ（`r…`）と、`lake` に成果物のキャッシュの場所として渡すディレクトリ（`c…`）。名前は、実行ごとに違う |
| `build/r…/project/` | **プロジェクトのディレクトリの写し**（実行がロックを取ったあとの一時点の内容）。`lake` は、ここで起動され、ここの `.lake/build` にコンパイルする |
| `build/r…/packages/p0/` … | ローカルのパスで要求されたパッケージの、ディレクトリごとの写し（番号は、マニフェストでの順番。プロジェクトのディレクトリの中の、プロジェクトと一緒に写される場所に在るパッケージは、プロジェクトの写しの中に在る） |
| `lock` | 実行の間、OS の排他ロックを掛けるファイル。**同じプロジェクトへの 2 つめの実行は、1 つめが終わるまで待つ**（待っていることを、標準エラーに 1 行書く。待つ時間も、時間の上限に数える。`lake` 自身にはロックが無い）。ロックは、実行が強制終了されても、プロセスとともに外れる |

- **検証されるのは、一時点の、ひとまとまりの内容である（ソースと、コンパイル済みの成果物の両方）。** 実行は、まずビルド領域のロックを取り、そのあとで、プロジェクトのディレクトリと、ローカルのパスで要求された
  パッケージのディレクトリの、すべてのファイルを領域に写し、同じときに成果物（`--compiled…` が指すもの。写さない）を読む。名前が `.lake`・`.flowtract`・`.git` のディレクトリの中は除き、Git が無視するファイルは写す。
  **そのあとにソースを編集・保存しても、その実行は、写した内容をビルドし、検証する。** 古い内容と新しい内容が混ざったものが、検証成立と報告されることは無い。何を検証したかは、報告の識別値（仕様、文、証明、成果物のファイルごとの SHA-256）で分かる。
  写しの大きさに上限は無く、ファイルは 1 つずつ全体をメモリに読む。写しは、そのプロジェクトの次の実行が消すまで、ディスクに残る。
  - **確かめ方**: どのファイルも 2 回読み、バイト列と、ファイルシステムの情報（どのファイルか、大きさ、最終書き込みと最終変更の時刻）が同じことを求める。違えば読み直し、3 回とも違えば 3、`sourcesChanging` で終わる。
    メッセージは、違いを見つけたファイル、または途中の項目が変わったパスを挙げる。
  - **見つけられないもの**（信頼境界。通常の開発操作で起こる意図しない不整合は防ぐが、外部のプログラムが検証の間に意図的に差し替えて元に戻すことへの完全な防御は、対象外である）: メモリマップ越しに変えて、戻す書き込み。
    ファイルを書き換えたうえで、時刻を元に戻すプログラム。上の情報を持たない、または時刻が粗いファイルシステムと、この機械と時計がずれているファイルサーバー。途中のリンクが、間を置かずに付け替えられて元に戻されること。
    途中のディレクトリが、名前の付け替えで別のものと入れ替えられ、元に戻されること。また、ほかのプログラムが書く途中で長いあいだ止まっているファイルは、書きかけの内容が「その時点の内容」になる（ふつうはコンパイルできずに 3 で終わる）。
  - **写すディレクトリと成果物のディレクトリの中のリンクは、たどらない。** ファイルやディレクトリを指すリンク（シンボリックリンク、ジャンクション）がソースに在れば、3、`sourcesNotCopied` で断る。どこも指していないリンク（エディタのロックファイルなど）は、飛ばす。
  - **指定されたパスの途中のリンクは、たどる。** `--project`、`--compiled…` のそれぞれと、ローカルのパスで指すパッケージのディレクトリは、それ自身がリンクでも、リンクの下に在ってもよい（リリースを指す `current` のリンク、macOS の `/tmp` など）。
    ロックを取ったあとに解決し、読み終えたあとにもう一度解決して、途中の項目が同じであることを求める（違えば読み直し、3 回とも違えば `sourcesChanging`。ロックを待つ間に `--project` のリンクが付け替えられた場合は、読み直さずに 3）。
    Flowtract が自分でたどれないリンクと、続けて 40 個を超えるリンクは、3、`namedPathNotFollowed` で断る。
  - 写しの `lakefile.toml` からは、出力先のキー（`buildDir`・`leanLibDir`・`nativeLibDir`・`binDir`・`irDir`）を取り除き、`packagesDir` と `lake-manifest.json` のパッケージの場所を、写しと取得済みの場所に向ける。ほかは変えない。
  - `flowtract read` も、成果物を同じ方法で読む（ロックは取らず、ソースを読まない）。
- `lake` が出力するメッセージの中の、写しの場所は、コマンドラインに書かれたプロジェクトの場所（パッケージは、マニフェストが指す場所）に置き換える。行番号は、ソースのものと同じである
  （プロジェクトの `lakefile.toml` だけは、写しの先頭に 1 行足しているので、1 行ずれる）。
- **前の実行がコンパイルした、プロジェクト自身のモジュールは、使わない。どの実行も、`.flowtract/build` を消して、プロジェクトのモジュールを、いまのソースから
  コンパイルし直す。** `lake` は、自分の記録（トレース）が「最新」と言うコンパイル済みのファイルの中身を見ないので、領域に置かれた、または書き換えられた
  コンパイル済みのファイルに気づかない。また、`lake` の記録が追うのは、ソースの文面とその import であって、ソースが処理の途中で読むファイル
  （`include_str`、ファイルを読むマクロやエラボレータ）ではないので、そういうファイルだけが変わっても、コンパイルし直さない。
  Flowtract は毎回コンパイルし直すので、どちらも関わらない。ローカルのパスで要求されたパッケージも、同じ扱いである。
  リビジョンを固定したパッケージ（Mathlib など）と形式パッケージのコンパイル済みのモジュールは、在るままを使う（8 章）。
- **証明の結果も、引き継がない。** どの実行でも、証明目標は今回の入力から作り直され、証拠の定理は、1 つ残らず、カーネルに検査され直す。
- **消すのは `.flowtract/build` だけ**で、それも、`.flowtract` と `.flowtract/build` が、プロジェクトの中の本物のディレクトリであるときに限る
  （リンクやジャンクションなら、何も消さずに 3、`buildAreaNotOwn`）。ソース、`flowtract.toml`、`.lake` には触れない。**`lake-manifest.json` も書かない**
  （無ければ、`lake` を起動する前に 3、`manifestMissing` で終わる）。
- `.flowtract` は、消してよい（次の実行が作り直す）。Git の管理からは外す。自分のファイルを置かないこと（`build/` に置いたファイルは、次の実行で消される）。
  ファイル `.flowtract/seal` が在っても、読まれず、消されない（消してよい）。
- `flowtract docs` と、エディタの Lean のサーバーは、利用者のビルドの出力（`.lake/build`）を使う。4 つのコマンドの
  あとに、`lake build` をやり直す必要は無い。`verify`・`check`・`instruct`・`translate` は、宣言スキーマも、ビルド領域から読む（`[catalog] lib` は使わない）。
  **4 つのコマンドの、ビルドの扱いは同じである**:

  | コマンド | 読むコンパイル済みのモジュール | ビルドするもの（写しの中で） | 古いビルドを使うか |
  |---|---|---|---|
  | `verify` | 要件体系、文、前提、証拠、証明、宣言スキーマ | 第 1 段: `[verify] specification`、第 2 段: `[verify] proofs` | 使わない（毎回、写しからコンパイル） |
  | `check --artifact proof` | 同じ | 同じ | 使わない |
  | `check --artifact requirement` | 要件体系、文、前提 | `[verify] specification` | 使わない |
  | `instruct` | 要件体系、文、前提、宣言スキーマ | `[verify] specification` | 使わない |
  | `translate` | 宣言スキーマ | `[verify]` が在れば `[verify] specification`、無ければ `[catalog] roots` | 使わない |
  | `docs` | カタログのモジュール | ビルドしない（利用者の `[catalog] lib` と、`lake-manifest.json` が名指すパッケージの `.lake/build/lib/lean` を読む。先に `lake build` が要る） | 利用者のビルドのまま（検証ではない） |

  どのコマンドも、ローカルのパスで要求されたパッケージは写してコンパイルし直し、リビジョンを固定したパッケージと形式パッケージは在るままを使う。
- 利用者が lakefile に書いた `buildDir`・`leanLibDir`・`nativeLibDir`・`binDir`・`irDir` は、4 つのコマンドには関わらない（写しでは、取り除かれる。
  キーを、エスケープを含む文字列で書いても同じである）。その場所には、何も書かれない。
- **時間。** 毎回コンパイルし直すので、何を変えたかによる差は無い。小さなプロジェクトでは、解析器と検証器の時間が大半である。プロジェクト自身のモジュールや、
  ローカルのパスで要求されたパッケージのモジュールが多い、またはコンパイルに時間が掛かるプロジェクトでは、その時間が、実行のたびに掛かる。
  リビジョンを固定したパッケージと形式パッケージは、コンパイルし直さない。
- **Lake の成果物のキャッシュは、使われない。** コンパイル済みのモジュールが、実行の前から在ったキャッシュから復元されることも、`lake` がダウンロードすることも無い（Lake 4.36 の設定の読み方に拠る）。
  呼び出し側の `LEAN_PATH`・`LEAN_SRC_PATH`・`LEAN_GITHASH`、キャッシュの設定、リポジトリの場所を指す `GIT_DIR` などは、`lake` に渡さない。ツールチェーンを選ぶ変数（`PATH`、`ELAN_*`、`LEAN_SYSROOT` など）と `LAKE_CONFIG` は、そのまま渡す。
- 閉じていないこと（8 章）: 実行がロックを持っている間に、ほかのプログラムが実行のディレクトリに書くこと（ロックは、Flowtract の実行どうしの間のものである）。
  リビジョンを固定したパッケージと形式パッケージのコンパイル済みのモジュールは、在るままを使う。写しの外のファイルを、ビルドが読むこと。

**ビルドは 2 段に分け、判定を、第 1 段の仕様の内容に結び付ける（証明のファイルが、仕様を差し替えられないように）。** 証明のファイルは、外部の AI が書く、信頼しない入力である。
そのビルドは、コードを実行できるので、証明のファイルの 1 行（`#eval`）が、要件のコンパイル済みのファイルを弱い要件のものに差し替えることができる。
ファイルのバイト列を、別のプログラムが、ある時点で比べるだけでは、「差し替えて、比べられる前に戻す」ことを防げない。そこで、

1. 第 1 段で、`specification` のモジュール（とそれが import するもの）だけをビルドする。証明のモジュールと生成されるモジュールは、まだビルドしない
   （この実行では、証明のファイルのコードは、まだ 1 行も動いていない）。
2. 検証器が、コンパイル済みの仕様を読み込み、**読み込んだ宣言から識別値（SHA-256）を計算する**。対象は、要件体系の定数、要件体系が名前を挙げるすべての文と前提、
   証明目標と意味論の定義（意味論のダイジェストの出発点）、および、これらが型・定義の本体・構成子を通じて参照する、プロジェクト、形式パッケージ、プロジェクトが要求するほかのパッケージのすべての宣言
   （名前、種類、型、定義の本体、構成子の名前）。Lean の配布物の宣言は、名前・種類・型で入る（本体は入らない）。シェルは、この値を運ぶだけである。
   シェルは、仕様として読むコンパイル済みのファイルの SHA-256 も記録する。宣言スキーマも、ここで（証明のビルドの前に）読む。
3. 第 2 段で、`proofs` のモジュールをビルドする。
4. 判定する検証器は、モジュールを**自分のプロセスだけのメモリに**読み込む。Lean のランタイムは、ふつう、コンパイル済みのファイルをメモリに写像して読む。
   写像されたメモリは、ファイルと共有されたままで、ファイルをその場で書き換えると、読み込み済みの宣言が変わる（Windows で確かめた）。そこで、同じモジュールを 2 回
   読み込み、2 回目（ランタイムが、写像でなく、プロセスのメモリに読み込む）だけを使う。2 回目のどの部分も写像でないことを、ランタイムに尋ねて確かめる（仮定しない）。
5. 判定する検証器は、読み込んだものから、2 と同じ識別値を計算し、第 1 段の値と**等しくなければ、何も判定せずに終わる**（3、`specificationChanged`）。
   要件体系の読み取り、目標の項の組み立て、型の比較、カーネルによる再検査、公理の収集は、どれも、この同じ読み込みを使う。
   目標の項が参照する定数（モデルの項の定数、目標の定義、前提の型）が識別の範囲の外に在れば、ツールの失敗（5）で終わる
   （文と前提は、識別の出発点である）。
6. シェルは、これとは別に、記録したファイルのバイト列を、第 2 段のあとと、検証器が答えたあとに比べ直す（違えば 3、`specificationChanged`）。
   これは、差し替えたままのファイルを早く見つけるためのもので、上の保証は、これに拠らない。

したがって、第 1 段のあとに仕様のコンパイル済みのファイルを差し替えても（そのままにしても、戻しても）、判定する検証器が読み込んだ宣言が変われば実行は終わり、
変わらなければ判定に関わらない。証拠の一覧は、定理の名前を挙げるだけで、定理はどこで定義されていても、カーネルが検査し直す。生成されるモジュールは、読まれない
（目標は、検証器が組み立てる）。**これは、任意のコードの実行への防御ではない。閉じていないことは、8 章に書く。**

## 8. この結果が意味しないこと、信頼していること

文の報告は、信頼していることを題名だけで挙げる。全文は、JSON の `trustBoundary` に、同じ順にある。次は、その要点である。

証明が保証するのは、「形式仕様が定めた形式モデルについて、Lean の文が成り立つ」ことである。次は、どれも保証されない。

- **要件が正しい要件であること、Lean の文が言葉の条件のとおりであること。** 人が判断する。独立した AI のレビューは助けになるが、忠実さの数学的な保証ではない。
- **前提と宣言スキーマが、実際の環境で成り立つこと。** Flowtract の外（dbt・Dataform のテストなど）で確かめる。Dataform のアサーションを、検証するテーブルの `dependencies` に入れてもよい。実行の順序の情報としてだけ扱い、報告の `ordering.dependencies` に挙げる。成り立つことを前提にはせず、失敗してテーブルが更新されないことも、検証は除外しない。
- **SQL が読まない依存先。** 宣言されていて SQL が読みも呼びもしない依存先は、報告の `ordering.unread` に挙がる。テーブルなら、その処理も正常実行の対象である。論理ビューは、ノードが読むところでだけ評価する。外部のテーブルなら、検証の入力に入らず、それについての前提も無い（そのテーブルを対象とする前提を書くと、3 で終わる）。文が名前で挙げるテーブルは、参照されない `WITH` の中だけにあっても、読むものとする。この依存だけからは、依存先の内容について何も言えない。
- **形式意味論が、BigQuery の実際の動作であること。** 解析器（公式の GoogleSQL のソースを、Flowtract が WebAssembly にビルドしたもの。Google の保証は無い）が
  BigQuery と同じように SQL を解決すること、フレームワークが標準の文を送ること。増分更新の文は、成果物の宣言から Flowtract が書いたもので、実際に送られた文ではない。
- **検証した成果物が、本番で動くものであること。** コンパイルの条件が網羅されていること。閉包の外から書き込まれないこと。
- 実データでの確認、リリースの可否。

**検証器（`flowtract-verify`）について、証明されておらず、信頼していること**:

- Lean のカーネルとツールチェーン。コンパイル済みのモジュール（`.olean`）の読み込み。検証器は Lean のランタイムとカーネルを内蔵せず、入っているツールチェーンの
  共有ライブラリのものを使う。版とリビジョンは確かめるが、ライブラリの内容は何とも比べない。
- **モデルの証明書。** 検証器は、実行のモデルを Lean の項として作る（大きな項。その作り方は**信頼しない**）。同じモデルを、数・文字列・並びだけの木
  （`Verify.Program.toTree`。木が同じならモデルは同じ、という定理がある）としても書き、(1) モデルの項の木がその木であること、(2) 証拠の定理が、
  その木を持つどのモデルについても目標を証明すること（`certPost_intro` などを通した型検査）を、カーネルに確かめさせる。要件体系と証拠の読み取りも、
  プロジェクトの定数の木と、読み取った値の木が等しいことを、カーネルが確かめる。どれかが確かめられなければ、処理の失敗（5）で終わる。
  信頼しているのは: 木を項として書く短い関数（数値・文字列のリテラルと、並びの構成子だけ）、木を計算する仕様の定義をコンパイルしたコード、
  文・前提・定理・定数を名前で指すこと、カーネルへの問い合わせを組み立てて答えを記録するコード。
- 検証器のプログラムのそのほか: 公理の収集、ダイジェストの計算。
  これらは、形式仕様の定義ではなく、Lean で書いた入出力のコードである。結果を決める規則（`Verify.outcome` と、それが使うもの）は、形式仕様の定義をそのまま実行する。
- **プロジェクトのモジュールとソースの対応**: プロジェクト自身のモジュールと、ローカルのパスで要求されたパッケージのモジュールは、どの実行でも、ビルド領域の、
  その実行のための新しい空のディレクトリに取ったソースの写しから、空のキャッシュで、`lake` がコンパイルする（前の実行のコンパイル結果は使わない。7 章）。信頼しているのは、`lake` と Lean のコンパイラが
  ソースをコンパイルすること、どのファイルをコンパイルするかを lakefile が決めること
  （Flowtract が lakefile について変えるのは、ビルドの出力先のキーと、取得済みのパッケージの場所だけである。lakefile は、プロジェクトの外のソースを指すこともでき、そのファイルは写しに入らない）、
  **在るままを使うパッケージ（リビジョンを固定したもの、形式パッケージ）については、ソースやその依存が変わったモジュールを `lake` がコンパイルし直すこと**（`lake` のトレース。パッケージのモジュールが
  処理の途中で読むファイルの変化は、`lake` は追わない）、**ソースを写し、読み直して、バイト列とファイルシステムの情報を比べるプログラム**（写しが一時点の内容であることは、これに拠る。2 回の読み取りの間に変えて戻し、時刻も元に戻されたファイルは、見つけられない。7 章）、
  写しのマニフェストを書くプログラム、領域を消して作り直すプログラムとロックのプログラム
  （どれもシェルのコード。証明は無い。ロックは、Flowtract の実行どうしの間のもので、ほかのプログラムは止めない）である。
- **ビルドのときに動くコード（隔離は無い）**: lakefile、仕様のモジュール、証明のモジュールは、ビルドのときに、呼び出した人の権限でコードを実行できる。
  2 段のビルドと、検証器の中での識別値の照合（7 章）は、判定を「第 1 段が与えた仕様」に結び付ける。**第 1 段が与えたものが、ソースのコンパイル結果であることは、示さない。**
  **Flowtract は、通常の開発環境で使われることを前提にする。**悪意のある外部のプロセスによる書き換え（検証の間に差し替えて元に戻すことを含む）、侵害された検証環境、
  あらかじめ書き換えられた Flowtract・形式パッケージ・ツールチェーン、プロジェクトや依存パッケージに含まれる悪意のあるコードは、信頼境界である。
  **閉じていないこと**（どれも、ソースが支持しない「成立」を報告させうる）:
  (a) 実行が始まる前から動いているプログラム（以前の実行、以前のビルド——以前の実行の証明のファイルを含む——、そのほかが残したもの）が、第 1 段のビルドや識別の間に
  コンパイル済みのファイルを書き換えること。識別値は、書き換えられた仕様のものになる。
  (b) lakefile や仕様のモジュール自身のコード（第 1 段で動く）。
  (c) Flowtract の実行ファイル、Lean のツールチェーン（そのコンパイル済みのモジュールを含む。内容は照合しない）、`lake`、実行中のプログラムのメモリを書き換えるコード。
  識別値の計算、自分のメモリへの読み込み、照合は、検証器のプログラムで、証明は無い。証明のファイルがコンパイル済みのファイルを遅れて差し替える場合は、Windows では 3 か 1、macOS では 3 で終わり、Linux では失敗の 5 で終わる（検証器が、シグナル 11 で終わる。対応づけているファイルが、その場で上書きされるためと、実装者は解釈している）。0 で終わった実行は無い。Windows では、実行が起動したプログラムは、実行の終わりに終わる（ジョブオブジェクト）。
  Linux と macOS では、`lake` をプロセスグループごと止める（7 章。そのコードのうち、どこまでを Unix 系の OS でコンパイルして動かしたかも、そこに書いてある）。グループを離れたプログラム、
  `flowtract` 自身が強制終了されたときのプログラムは、ビルドや実行のあとに残りうる（次の実行にとっての (a) になる。残ったコンパイラがその実行のディレクトリに書くことは、関わらない）。
  信頼できないコードは、利用者が用意する隔離した環境で扱い、実行は、以前の実行やビルドのプログラムが残っていない状態から始める（隔離は、必須ではない）。
- **リビジョンを固定したパッケージ（Mathlib など）と、形式パッケージのコンパイル済みのモジュールは、在るままを使う**（ローカルのパスで要求されたほかのパッケージは、
  写してコンパイルし直すので、ここには入らない。7 章）。
  `lake` がプロジェクトのために解決した場所のファイルで、`lake` が古いと判断すれば、そのパッケージのディレクトリでビルドし直される。
  リビジョンを固定したパッケージについて `lake` の起動の前に確かめるのは、それ自身のリポジトリで、マニフェストのリビジョンに在ることで、手元の変更は探さない。
  Flowtract は、作り直さない。**リビジョンを固定したパッケージのバイト列は、何とも比べない。形式パッケージは、プロジェクトが読み込む、形式パッケージのモジュールの名前を持つ
  コンパイル済みのモジュールの 1 つ 1 つを、どこから読まれたものでも、ツールがビルドされたときのモジュールと、ファイルの大きさと 64 ビットのハッシュ（Lean のランタイムのハッシュ関数。暗号学的な
  ハッシュではない）で比べ、違えば 3 で終わる**（`formalPackageNotOfThisTool`。検証器と、`translate` が使うモデル生成器の両方）。この比較の限界: 比較はプログラムのコードで、
  証明は無い。モジュールを読み込んだあとで、ファイルをもう一度読んで比べる（その間に差し替えられたファイルは見えない）。同じ大きさ・同じハッシュになるように作られた
  ファイルは見つけられない（意図的な改ざんで、信頼境界）。ツールがビルドされたときのモジュールが、形式パッケージのソースのコンパイル結果であることは、ツールのビルドへの信頼である。
  形式パッケージを、リビジョンを固定したパッケージとして取得する構成でも、モジュールの名前が同じである限り、この比較は行う。これらのパッケージについて、ほかに確かめるのは、
  (1) 意味論のダイジェストが覆う宣言（目標の定義、意味論、変換）がツールの値と同じであること、(2) 証拠の定理と目標が参照する宣言を、カーネルが
  検査し直し、公理を、パッケージの中まで集めること（型が正しいことは分かるが、ソースのコンパイル結果であることは分からない）、
  (3) 仕様と証明目標が参照するパッケージの宣言が、識別値に内容ごと入り、実行の途中（第 1 段のあと）で変わらないこと（7 章）、である。
  **実行の前から書き換えられていたパッケージのコンパイル済みのモジュールは、これらの識別が覆う宣言が違わない限り、検出しない。**
  そのようなモジュールは、宣言を 1 つも変えずに、マクロ・記法・エラボレータ・インスタンス・型強制を足すだけで、**プロジェクトのソースがコンパイルされるときの意味を変えられる**
  （ソースに `False` と書いた要件が、`True` としてコンパイルされる、など）。覆われる宣言の内容を変えた場合は、検証は、書き換えられた内容について行われ、
  報告の識別値は、ソースのものと違う値になる。
  同じことは、パッケージの設計としても起こる: 仕様が import するパッケージの記法・インスタンス・タクティクは、要件のソースの意味に関わる。
  識別され、判定されるのは、コンパイルされた宣言である。
  在るままを使うパッケージのディレクトリは、信頼できる状態に保つこと（`.lake/packages` と、形式パッケージの `.lake/build`）。
  パッケージの取得、ビルド、実行環境は、信頼境界である。
- **`.olean` の改ざんへの備え**: 証拠の定理と、それが依存する宣言のうち、Lean のツールチェーンに付属するモジュール（`Init` など）以外のものを、
  付属のモジュールだけを読み込んだ新しい環境で、カーネルに検査させ直す。プロジェクトと形式パッケージの `.olean` に、カーネルが受け入れない定理が
  書き込まれていても、ここで落ちる。ツールチェーンに付属するモジュールの `.olean` そのものは、信頼する。
- 意味論のダイジェスト: ツールの値は、検証器をビルドしたときに、コンパイルされた形式仕様から計算して埋め込んだものである。プロジェクトの値は、
  実行のたびに、プロジェクトがビルドした形式パッケージから、同じ計算で求める。2 つが異なれば、成立しない。計算のコードとハッシュ関数は、信頼する。
- Rust のシェル: ファイルの読み取り、`lake` と検証器の起動、文書の受け渡し、ファイルの書き込み、上限の適用。判定は行わない。
- 解析器と、その答えの受け渡し（`translate` と同じ）。解析器のモジュールは、起動のたびにコンパイルせず、実行ファイルをビルドするときに機械語にコンパイルして埋め込んである。
  その機械語がモジュールの正しいコンパイル結果であること、報告されるモジュールの SHA-256 が、コンパイルしたモジュールのものであることは、ビルドに拠り、実行時には確かめない。
  実行時に確かめるのは、機械語の中のコンパイラの記録（ランタイムのメジャーバージョン、NaN の正規化、アーキテクチャの設定がすべて無効であること）と、ランタイム自身の検査までである
  （報告の信頼境界の文と、`docs/translate-guide.md`）。

OS ごとの確認の状況、計測、未解決の事項は、`docs/completion-plan.md` にある。確認していない OS を、確認済みとは言わない。
