# GoogleSQL 形式化の棚卸しと標準関数レジストリ案（技術レビュー用・未承認）
2026-12-09 の調査（基準コミット `aa67211`）。責任範囲に関わる記述は、2026-12-12 の決定（4 回目までを含む）に合わせてある: 外部の関数や処理のための契約の仕組みは設けず、それらに求める性質は Lean に明示した前提として書く。前提を書くだけでは、未対応の SQL の機能は検証できるようにならない。等価性検証は無い。
本書は**報告と方針案**であり、Lean の実装、既存要件の変更、製品実装には着手していない。

> **2026-12-22 の照合（この文書は 2026-12-09 の調査の記録であり、今の一覧は別にある）。** 今の一覧と評価は `docs/googlesql-full-support-study.md` と `research/googlesql-full/inventory/` にある。照合で分かった違い:
> - 標準関数は 419 件・38 カテゴリになった（公式の最終更新の表示は 2026-12-10）。増えたのは `fpe_functions` の 2 件（`FPE_ENCRYPT`、`FPE_DECRYPT`）で、消えたものは無い。ML・AI の名前 92 件は変わらない（ページは 120）。
> - 「左ナビゲーションは取得できない」（0 章）は、今は当たらない。ページの HTML に入っており、これからリファレンスの全ページを数えた。0 章の「残存範囲」のうち、DCL、読み込み・書き出しの文、グラフ、`query-syntax` の後半は、節の見出しと例まで取得した。
> - 2 章の「現行」の列は調査の時点のもので、今とは違う（関数の登録簿 `Registry.lean`、式と条件の統一、DML の意味の定理は、その後にできた）。この照合の時点の対応範囲は `docs/completion-plan.md` の 3.7 節にある。
> - 3.2 節の分類（F・S・R・C・K）は、評価の軸を増やした新しい表（A〜F と 8 段階）に置き換わる。
>
> **その後の決定。** この文書が「外部の関数や処理のための契約の仕組みは設けない」と書くところ（前文、4 章、5 章）は、17 回目の指示（2026-12-22）で変わった。契約は基礎モデルの一部であり、書き方は `docs/external-contracts.md` にある。今の対応範囲は変換から計算して出し（`flowtract describe`、`docs/translate-guide.md` 5 章）、作業の状態は `docs/completion-plan.md` の 3.42 節にある。

## 0. 調査方法と出典
- **出典:** BigQuery の GoogleSQL 公式リファレンス（`https://cloud.google.com/bigquery/docs/reference/standard-sql/` 配下）を 2026-12-09 に取得した。
- **取得したページ:** `functions-all`（全関数表）、`data-types`、`operators`、`conditional_expressions`、`query-syntax`、`subqueries`、`window-function-calls`、`aggregate-function-calls`、`pipe-syntax`、`dml-syntax`、`data-definition-language`、`procedural-language`、`lexical`、`format-elements`、`collation-concepts`、`conversion_rules`。原文は保存せず、関数名・構文要素名・件数だけを抽出した（付録 A・B）。
- **標準関数:** 公式の全関数表に **417 件・37 カテゴリ**ある。
- **ML・AI 関数:** 全関数表には含まれない。公式リファレンスのナビゲーションから **92 件**（`ML.*` 67、`AI.*` 25）を抽出した。
- **未取得の情報:** UDF・リモート関数・テーブル関数のページは今回の取得 URL では本文を得られなかった（別パスにあるとみられる）。これらは DDL ページの `CREATE FUNCTION` / `CREATE AGGREGATE FUNCTION`（SQL / JavaScript）/ `CREATE TABLE FUNCTION` の節で存在を確認した。Python UDF などそれ以外の UDF 種別の有無は**要確認**とし、推測で一覧に加えていない。
- **追加調査（2026-12-09、統合計画レビュー指摘に基づく）:** `docs/user-defined-functions`、`user-defined-functions-python`、`remote-functions`、`table-functions`、`user-defined-aggregates`、`search-intro`、`vector-search-intro`、`vector-search`、`vector-index`、`text-analysis-search`、`reference/standard-sql/search_functions` の本文を取得した。確認した事実:
  - UDF の種別は SQL UDF、JavaScript UDF、**Python UDF（Preview）**、リモート関数、SQL / JavaScript の集約 UDF（UDAF）、テーブル関数（TVF）。§0 で「要確認」とした Python UDF は公式に存在する。
  - 永続 UDF はデータを変更できず、外部システムとも通信できない（公式の制限事項）。
  - JavaScript UDF はサンドボックスで実行され、タイムアウトし得る。ビット演算は上位 32 ビットのみを扱う。
  - Python UDF の戻り値は「常に非決定的と仮定」され、結果はキャッシュされない。外部サービスの呼び出しも可能。
  - リモート関数は Cloud Run 等のエンドポイントで実行され、BigQuery が**再試行することがある**（冪等性が論点になる）。タイムアウトし得る。
  - `VECTOR_SEARCH` は `top_k`、`distance_type`（EUCLIDEAN / COSINE / DOT_PRODUCT）、`options`（`use_brute_force`、`fraction_lists_to_search` など）を取る。ベクトル索引を使う場合は近似最近傍探索（ANN。再現率は索引設定に依存）で、`use_brute_force` を指定した場合、または使える索引がない場合は総当たりの厳密探索になる。
  - 継続クエリ（continuous queries）という実行方式がある（SQL UDF のみ使用可）。
- **網羅性の確認と残り:** 関数は公式全関数表の全 417 件（同ページは「GoogleSQL for BigQuery がサポートする全関数」と記載）と、ML / AI 関数ナビゲーションの全 92 件を付録に収録した。UDF 種別・実行方式・検索とベクトルの機能区分は、上記の追加調査で公式資料により確認した。**残る確認範囲:** BigQuery ML の文（CREATE MODEL、EXPORT MODEL など ML 用 DDL）と、ML / AI 関数ごとのリファレンス本文は未取得である。これらは G8（外部に依存する機能）の着手時に取得し、関数単位で、形式モデル上の扱いと、前提として書く必要のある性質を確定する。
- **未調査範囲の確認（2026-12-10、G0 独立レビュー指摘 G0-RV-04 に基づく）:** 公式リファレンスの `introduction` と `query-syntax` を取得し直し、本文からリンクされているページと構文要素を、これまでの取得ページ一覧と照合した。リファレンスの左ナビゲーション（ページの全一覧）は取得した内容に含まれず、**ページ一覧の網羅性は確認できていない**（記憶で補っていない）。確認できた残存範囲と調査予定は次のとおり。
  | 残存範囲（公式資料での確認状況） | 調査予定 |
  |---|---|
  | `data-control-language`（DCL）、`load-statements`、`export-statements`: `introduction` からのリンクで存在を確認。本文は未取得 | 文の意味論はパイプラインの実行方式（G6 以降）で扱う。その着手時に取得 |
  | `graph-sql-queries`（`GRAPH_TABLE`、グラフクエリ）: `query-syntax` からのリンクで存在を確認。本文は未取得。§1 の機能一覧に未収載 | クエリ構文の拡張（L2 以降）の計画時に取得し、§1.3 に追加 |
  | `query-syntax` の `MATCH_RECOGNIZE`・`TABLESAMPLE`・`PIVOT`・`UNPIVOT`・`FOR SYSTEM_TIME AS OF`・`WITH RECURSIVE`: 構文の存在を確認。同ページは 23 万字超で、後半（約 10 万字）は今回読めていない | L2 の着手時に全文を読み、§1.3 と照合 |
  | 関数ごとのリファレンス本文（417 件の各節: シグネチャ、NULL・エラー条件、決定性） | 関数をレジストリに登録するときに該当節を取得し、`Basis` に記録（G1 以降、カテゴリ単位） |
  | BigQuery ML の文と ML・AI 関数ごとの本文（既記） | G8 |
  | 型変換規則（`conversion_rules`）・照合順序・書式要素・タイムゾーンの詳細: ページは取得済みだが、名前と件数の抽出だけで規則の内容は未精査 | 型の拡張（G1）と各関数カテゴリの着手時 |
  | リファレンスのナビゲーション全体（未知のページの有無） | G1 の着手前に、ナビゲーションまたはサイトマップを取得できる方法で全ページ一覧を確定する |
- **調査規則（2026-12-10、G0 再レビュー指示）:** 上表の調査は、対応する機能の形式化に**先立って**実施する（各フェーズの着手条件）。長文ページは節単位に分割して取得・読解する。全ページ一覧を取得できない場合は、公式の索引（全関数表 `functions-all`、`introduction` の文種別リンク）やカテゴリ別ページから補完する。公式仕様の未確認部分は推測で形式化しない。
- **注意:** 本書の「意味論の分類」は公式ドキュメントの記述に基づく**暫定判断**である。各関数の正式な分類は、レジストリへの登録時に該当節を根拠として確定する（§4 の `basis`）。

## 1. GoogleSQL の網羅的な機能一覧
### 1.1 データ型（公式 Data type list、18 区分）
ARRAY, BOOL, BYTES, DATE, DATETIME, GEOGRAPHY, GRAPH_ELEMENT, GRAPH_PATH, INTERVAL, JSON, MEASURE, 数値型（INT64, NUMERIC, BIGNUMERIC, FLOAT64）, RANGE, STRING, STRUCT, TIME, TIMESTAMP。
加えて型の性質（nullable / orderable / groupable / comparable / collatable）、パラメータ化型（STRING(L)、BYTES(L)、NUMERIC(P,S) など）、照合順序（collation）、型変換規則（強制・暗黙変換・上位型、`conversion_rules`）がある。

### 1.2 演算子と条件式
- **演算子:** フィールドアクセス、配列・構造体・JSON の添字（OFFSET / ORDINAL / SAFE_*）、算術、日付算術、DATETIME 減算、INTERVAL 算術、ビット演算、論理演算、比較、EXISTS、IN、IS、IS DISTINCT FROM、LIKE と量化 LIKE（ANY / SOME / ALL）、連結、WITH 式、グラフの論理演算子・述語（ALL_DIFFERENT、IS SOURCE / DESTINATION、SAME）。
- **条件式:** CASE expr、CASE、COALESCE、IF、IFNULL、NULLIF。公式には評価順序と短絡評価の規定がある。
- **SAFE. 接頭辞:** 多くのスカラー関数で、エラーの代わりに NULL を返す。

### 1.3 クエリ構文
- **SELECT の各形:** SELECT *、expression、expression.*、* EXCEPT / REPLACE、DISTINCT / ALL、AS STRUCT / AS VALUE。
- **FROM 句と結合:** FROM、UNNEST（暗黙・明示）、PIVOT / UNPIVOT、TABLESAMPLE、MATCH_RECOGNIZE、GRAPH_TABLE。結合は INNER / CROSS / カンマ / FULL / LEFT / RIGHT と相関結合。
- **絞り込み・集約・並び替え:** WHERE、GROUP BY（ROLLUP / CUBE / GROUPING SETS を含む）、HAVING、ORDER BY、QUALIFY、WINDOW 句、集合演算（UNION / INTERSECT / EXCEPT の ALL / DISTINCT）、LIMIT / OFFSET。
- **その他の句:** WITH（RECURSIVE を含む）、AGGREGATION_THRESHOLD 句、差分プライバシー句、値テーブル、テーブル関数呼び出し。
- **サブクエリ:** スカラー、ARRAY、IN、EXISTS、テーブル、相関、volatile。
- **パイプ構文:** SELECT / EXTEND / SET / DROP / RENAME / AS / WHERE / AGGREGATE / DISTINCT / JOIN / CALL / ORDER BY / LIMIT / UNION / INTERSECT / EXCEPT / TABLESAMPLE / WITH / PIVOT / UNPIVOT / MATCH_RECOGNIZE の各パイプ演算子。
- **関数呼び出しの共通規則:** 集約関数呼び出し（DISTINCT、IGNORE / RESPECT NULLS、ORDER BY、LIMIT、HAVING MAX / MIN）、ウィンドウ関数呼び出し（OVER、PARTITION BY、ORDER BY、ROWS / RANGE フレーム、名前付きウィンドウ）。

### 1.4 標準関数（付録 A、417 件、37 カテゴリ）
- **数値・文字列系:** 数学 50、文字列 54（正規表現 7 を含む）、変換 4、ビット 1。
- **日時系:** DATE 12、DATETIME 10、TIME 9、TIMESTAMP 16、INTERVAL 5、RANGE 8、時系列 6（APPENDS / CHANGES / GAP_FILL / *_BUCKET）。
- **集約・ウィンドウ系:** 集約 19、統計的集約 9、近似集約 4、HLL 4、KLL 11、差分プライバシー集約 4、ナビゲーション 7、番号付け 6。
- **複合型:** 配列 11、JSON 29。
- **地理空間 71。**
- **検索・ベクトル:** 検索 2（SEARCH、VECTOR_SEARCH）、ベクトルインデックス 1、テキスト分析 3。ベクトル距離関数（COSINE_DISTANCE、EUCLIDEAN_DISTANCE）は数学関数に含まれる。
- **暗号・圧縮:** 暗号（AEAD・鍵セット）16、DLP 3、ハッシュ 5、圧縮 3。
- **その他:** ネットワーク 10、セキュリティ 2、デバッグ 1（ERROR）、連携クエリ 1（EXTERNAL_QUERY）、オブジェクト参照 5（OBJ.*）、組み込みテーブル関数 1、ユーティリティ 2（GENERATE_UUID、TYPEOF）、グラフ 12。

### 1.5 BigQuery ML・AI 関数（付録 B、92 件）
- **推論・生成:** ML.PREDICT、ML.FORECAST、ML.GENERATE_TEXT、ML.GENERATE_EMBEDDING、AI.GENERATE*、AI.EMBED、AI.CLASSIFY、AI.IF、AI.RANK、AI.SCORE、AI.SIMILARITY など。
- **評価・説明:** ML.EVALUATE、ML.EXPLAIN_* など。
- **特徴量変換:** ML.STANDARD_SCALER、ML.ONE_HOT_ENCODER、ML.BUCKETIZE など。
- **画像・文書・音声:** ML.DECODE_IMAGE、ML.PROCESS_DOCUMENT、ML.TRANSCRIBE など。
- **モデル情報:** ML.WEIGHTS、ML.TRAINING_INFO など。

### 1.6 DML・DDL・手続き言語
- **DML:** INSERT、DELETE、TRUNCATE TABLE、UPDATE（FROM 句付きを含む）、MERGE。
- **パイプラインに関わる DDL:**
  - テーブルとビュー: CREATE [OR REPLACE] TABLE [AS SELECT]、CREATE VIEW、CREATE MATERIALIZED VIEW、CREATE EXTERNAL TABLE、CREATE TABLE LIKE / COPY / CLONE / SNAPSHOT。
  - 関数・手続き: CREATE FUNCTION（SQL / JavaScript / リモート）、CREATE AGGREGATE FUNCTION（SQL / JavaScript）、CREATE TABLE FUNCTION、CREATE PROCEDURE。
  - インデックス: CREATE SEARCH INDEX / VECTOR INDEX / AI INDEX。
  - 制約・スキーマ変更: 主キー・外部キー制約（非強制）、ALTER TABLE / COLUMN。
- **手続き言語:** DECLARE、SET、EXECUTE IMMEDIATE、BEGIN...END、BEGIN...EXCEPTION...END、CASE、IF、ラベル、LOOP / REPEAT / WHILE / BREAK / LEAVE / CONTINUE / ITERATE / FOR...IN、トランザクション（BEGIN / COMMIT / ROLLBACK）、RAISE、RETURN、CALL。

### 1.7 実行方式（Dataform・dbt）とデータアクセス
- **Dataform / dbt の実行方式:**
  - table（CREATE OR REPLACE）と view。
  - incremental: 追記、unique key による MERGE、insert_overwrite（パーティション置換）、microbatch（dbt）。
  - materialized view、ephemeral（dbt。インライン展開）、snapshot（dbt。SCD2）、operations / 前後処理（pre/post hooks）、assertions / tests。
  - パーティション・クラスタリング、`require_partition_filter`。
- **データアクセス:**
  - 時点指定: タイムトラベル（FOR SYSTEM_TIME AS OF）、APPENDS / CHANGES。
  - 参照先の種類: ワイルドカードテーブル、INFORMATION_SCHEMA、外部表・連携クエリ。
  - 実行時の値: クエリパラメータ、セッション・実行コンテキスト（現在時刻、既定タイムゾーン、ユーザー、プロジェクト）。

## 2. 現行 Lean 形式仕様との差分
### 2.1 現行で形式化済みの範囲
- **値:** nullable INT64 のみ（`GoogleSql.Value := Option Int`）、検査付き加算（overflow は失敗）。
- **式と条件:** 列参照（位置）、リテラル、`=`、`<`、IS NULL、AND / OR / NOT（Kleene 三値論理）。
- **クエリ:** 単一表の SELECT 式列 / WHERE。bag 意味論と、評価順序による失敗の非決定性を扱う。ORDER BY / LIMIT と不透明関数は拒否する。
- **パイプライン:** full refresh の table / view を、トポロジカル順に原子的に置換する DAG 合成（`RunDag`）。
- **結果が厳密に決まる範囲:** 列参照・定数・比較・三値論理だけの最小構文（`GoogleSql.Exact`、`Pipeline.exactDag`）。

### 2.2 差分（機能群別）
| 機能群 | 現行 | 差分 |
|---|---|---|
| 型（§1.1） | INT64 のみ。BOOL は値ではなく条件の真理値 | 17 区分・パラメータ化型・照合・型変換規則が未形式化。**値の型付き領域とスキーマ型がない**（行は位置リストで型を持たない） |
| 演算子・条件式（§1.2） | 加算・=・<・IS NULL・論理演算 | 他の算術、比較全般、IN / LIKE / BETWEEN / IS DISTINCT FROM、CASE / IF / COALESCE、SAFE 接頭辞、添字演算子、連結、短絡評価の公式規定 |
| 標準関数（417） | 0 件（すべて不透明関数として拒否） | 全件。**関数呼び出しの共通基盤（レジストリ）がない** |
| ML・AI（92） | 0 件 | 全件（§5。外部に依存する機能） |
| クエリ構文（§1.3） | 単一表 SELECT / WHERE | 結合、集約、GROUP BY 拡張、DISTINCT、集合演算、サブクエリ（相関を含む）、WITH / RECURSIVE、UNNEST、PIVOT / UNPIVOT、ウィンドウ / QUALIFY、ORDER BY / LIMIT / OFFSET（順序付き関係）、TABLESAMPLE、MATCH_RECOGNIZE、GRAPH_TABLE、パイプ構文、値テーブル、テーブル関数、差分プライバシー・集約しきい値 |
| DML・DDL・手続き（§1.6） | CREATE OR REPLACE 相当（暗黙） | INSERT / UPDATE / DELETE / TRUNCATE / MERGE の状態遷移、CREATE 各種、手続き言語、トランザクション、EXECUTE IMMEDIATE |
| 実行方式（§1.7） | table / view。incremental のうち、追記と、キーによる MERGE（述語・更新列の限定・スキーマ変更の扱いの無いもの）は、更新前の状態を入力とする形式モデルがある（REQ-32。実際の成果物の読み取りは未実装、実際の挙動との照合は未実施） | incremental のほかの戦略（insert_overwrite、microbatch、delete+insert、述語つき MERGE など）・materialized view・ephemeral・snapshot・前後処理・パーティション。いずれも現行は UNSUPPORTED |
| 実行コンテキスト | なし | 現在時刻、タイムゾーン、ユーザー、クエリパラメータ、タイムトラベル時点、メタデータ |
| エラー意味論 | overflow・未知列・未知表、種類は観測しない | 関数ごとのエラー条件、SAFE 変換、ERROR 関数、実行時エラー（MERGE の重複一致など）、エラー種別の観測要否 |
| UDF | なし | SQL UDF（本体の再帰的形式化）、テンプレート引数（ANY TYPE）、テーブル関数、JavaScript UDF、リモート関数、集約 UDF |

### 2.3 現行設計を拡張するときの構造上の制約
1. **値領域:** `Value := Option Int` は1型だけである。型付きの値領域とスキーマ（列名・型・モード）が必要。
2. **式と条件:** BOOL が式の値でなく、条件（`Cond`）に分離されている。式言語を統一する必要がある。
3. **関数呼び出しの構成子がない:** レジストリ識別子による呼び出し `Expr.call` が必要。
4. **関係代数の構成子:** 単一表・射影・選択だけなので、結合・集約・ウィンドウ・集合演算・サブクエリを入れた構成子が必要。順序付き関係（ORDER BY の結果）と bag の両方を扱う。
5. **非決定性の一般化:** 現在は短絡評価とエラーの過大近似だけを扱う。関数・集約ごとの非決定性（ANY_VALUE、ARRAY_AGG の順序、FLOAT64 集約、近似、乱数、TABLESAMPLE、同順位）を、許容結果の関係として一般化する必要がある。
6. **実行コンテキスト:** 意味論の引数として現在時刻・タイムゾーン・パラメータなどを明示する必要がある。
7. **保守的拡張:** 既存の定理（`lowerQ_sound`、`exactDag_*`、検証の成立条件に関する定理）を壊さないよう、新しい意味論を旧断片に制限すると旧意味論と一致すること（保守的拡張定理）を証明する。

## 3. 共通意味論で形式化できる機能群
### 3.1 層構造（案）
| 層 | 内容 | 主な対象 |
|---|---|---|
| L0 値と型 | 型付き値領域、スキーマ、型の性質、照合、型変換規則（強制・暗黙・上位型）、SAFE 変換 | §1.1 全型（GEOGRAPHY・GRAPH は抽象型から） |
| L1 式 | 統一式言語、`call fid args`、評価関係 `Ctx → Row → Expr → Outcome Value → Prop`（エラー、短絡・評価順序の公式規定、非決定性） | 演算子、条件式、スカラー関数 |
| L2 関係 | bag と順序付き関係の代数: scan、filter、project、各種 join、aggregate（GROUP BY / GROUPING SETS）、distinct、集合演算、UNNEST、ウィンドウ（パーティション・順序・フレーム、同順位の非決定性）、ORDER BY / LIMIT / OFFSET、サブクエリ（相関）、WITH（非再帰は束縛、再帰は最小不動点と停止性）、TABLESAMPLE（部分集合の関係）、QUALIFY、PIVOT / UNPIVOT（集約への脱糖）、パイプ構文（同じ代数への脱糖） | §1.3 の大部分 |
| L3 文と状態 | データベース状態の遷移: INSERT / UPDATE / DELETE / TRUNCATE / MERGE（公式の実行時エラー条件を含む）、CREATE [OR REPLACE] TABLE AS / VIEW、手続き言語（逐次・変数・ループ。発散を Outcome で扱う）、トランザクション（原子性） | §1.6 |
| L4 実行方式 | Dataform / dbt の materialization を L3 のプログラムとして定義: table、view、incremental（追記・MERGE・パーティション置換・microbatch。前回状態を入力に含む）、snapshot（SCD2）、materialized view（ビュー意味論＋鮮度コンテキスト）、前後処理、assertion | §1.7 |
| L5 コンテキスト | 実行コンテキスト記録: 現在時刻、既定タイムゾーン、セッションユーザー、クエリパラメータ、タイムトラベル時点、メタデータ（INFORMATION_SCHEMA は文脈の表） | CURRENT_*、SESSION_USER、FOR SYSTEM_TIME AS OF、APPENDS / CHANGES |

### 3.2 カテゴリ別の意味論の分類（暫定）
**F 完全意味論:** 公開仕様から入出力関係を一意または関係として定義できる。
**S 公開標準依存:** 公式仕様が外部の公開標準を参照する。標準を形式化すれば F になるが、規模が大きい。標準を形式化するまでの扱い（未対応とするか、型と決定性だけを定めた意味論として対応範囲に入れ、それ以上の性質は Lean に明示した前提として書くか）は、対応範囲を広げるときに決める。
**R 関係（非決定・近似）:** 許容出力の集合として形式化する。
**C 外部依存:** §5。公開仕様から入出力の関係が決まらない。
**K コンテキスト依存:** L5 の値を入力に取る。

| カテゴリ | 件数 | 分類 | 根拠・補足 |
|---|---|---|---|
| mathematical_functions | 50 | F（整数・NUMERIC・BIGNUMERIC）、R（FLOAT64 の丸めは IEEE 754 に基づく関係）、R（RAND）、F（COSINE / EUCLIDEAN_DISTANCE は FLOAT64 の関係） | Lean の `Float` はカーネルで簡約できないため、IEEE 754 binary64 の抽象モデル（有理数と丸め関係）が必要 |
| string_functions | 54 | F（大半）、S（NORMALIZE・大小変換・照合は Unicode、正規表現 7 件は RE2 構文） | Unicode・RE2 の版を根拠にする |
| conversion_functions, conversion rules | 4 | F（CAST 規則）、R（FLOAT64 の文字列化など公式が一意に定めない部分） | `format-elements` を根拠にする |
| bit_functions | 1 | F | |
| date / datetime / time / timestamp | 47 | F（民間暦の算術）、S（タイムゾーンは IANA tz）、K（CURRENT_*、既定タイムゾーン） | FORMAT / PARSE は `format-elements` を根拠にする |
| interval / range | 13 | F | |
| time-series-functions | 6 | F（*_BUCKET、GAP_FILL）、K（APPENDS / CHANGES は表の変更履歴） | |
| array_functions | 11 | F | ARRAY の NULL 要素規則を含む |
| json_functions | 29 | F（JSON 値モデル・JSONPath）、S（RFC 8259） | 数値精度の規定を根拠にする |
| aggregate_functions | 19 | F（COUNT / SUM 整数 / MIN / MAX / LOGICAL_* / COUNTIF / MAX_BY / MIN_BY の同順位以外）、R（ANY_VALUE、ARRAY_AGG / STRING_AGG の順序未指定、FLOAT64 の SUM / AVG） | 集約呼び出しの DISTINCT / ORDER BY / LIMIT / NULLS を共通で扱う |
| statistical_aggregate_functions | 9 | R（FLOAT64） | |
| navigation / numbering | 13 | F（順序が全順序のとき）、R（同順位） | PERCENTILE_CONT は FLOAT64 の関係 |
| approximate / hll / kll | 19 | R | 公式に記載された保証だけを関係に含める。記載のない誤差限界は仮定しない |
| aggregate-dp-functions, 差分プライバシー句 | 4 | R（乱数ノイズ）、C（プライバシー保証は機能的正しさとは別の性質） | |
| net_functions | 10 | F | |
| hash_functions | 5 | S（FIPS 180-4 / MD5 / FarmHash） | 要件の証明には決定性と型だけで足りることが多い |
| compression-functions | 3 | C（Zstandard。展開∘圧縮＝恒等などの性質は、前提として書く） | |
| aead_encryption_functions, dlp_functions | 19 | C（鍵管理・暗号ライブラリ・KMS） | DETERMINISTIC_* の決定性は、前提として書く |
| geography_functions | 71 | S / C（球面幾何。公式は S2 ライブラリに基づく計算） | 述語・構成子は公開仕様の範囲で関係として定義可能。数値結果は外部依存 |
| search_functions, vectorindex, text-analysis | 6 | C（インデックス・アナライザー依存）、R（VECTOR_SEARCH の近似） | ベクトル索引なしの距離計算は F / R |
| graph-sql-functions, GRAPH_TABLE | 12 | F（グラフ要素とパスの抽象モデル） | 規模が大きいため後段 |
| objectref_functions, table-functions-built-in | 6 | C（Cloud Storage などの外部オブジェクト） | |
| federated_query_functions | 1 | C（外部 DB） | |
| security_functions | 2 | K | |
| debugging_functions | 1 | F（常にエラー） | |
| utility-functions | 2 | R（GENERATE_UUID の一意性は確率的。形式のみ保証）、F（TYPEOF） | |
| ML.* / AI.* | 92 | C | §5 |

## 4. 標準関数の形式仕様レジストリ案
### 4.1 目的
標準関数を個別の特殊処理で実装せず、共通のレジストリに登録した**仕様**から、型検査・評価関係・lowering・厳密性判定・対応表を一様に導く。

### 4.2 Lean の型（当初案。現行の定義は `formal/Flowtract/GoogleSql/Registry.lean`: シグネチャ単位の `SigSpec`、呼出し規約 `FnBody`）
```lean
/-- 関数の種類（呼び出し規約が異なる）。 -/
inductive FnKind | scalar | aggregate | window | tableValued

/-- 引数・戻り値の型。型変数（同一型制約・上位型）とパラメータ化型を表せる。 -/
inductive TypeExpr | base (t : SqlType) | var (v : Nat) | array (e : TypeExpr) | struct (fs : List (String × TypeExpr)) | any

structure Overload where
  params    : List ParamSpec           -- 名前・型・必須/任意・可変長・定数要求（例: 書式文字列）
  ret       : TypeExpr
  coercion  : CoercionPolicy           -- 共通の `conversion_rules` への参照（暗黙変換・上位型）

inductive NullPolicy
  | strict                             -- いずれかの引数が NULL なら NULL
  | custom                             -- NULL の扱いは関係 `rel` で個別に定める（COALESCE 等）

inductive Determinism
  | deterministic                      -- `rel` は関数的
  | nondeterministic                   -- `rel` は許容出力の関係
  | contextual (fields : List CtxField)-- 実行コンテキストに依存（同一コンテキストでは決定的か否かを併記）

inductive Precision | exact | ieee754Binary64 | approximate (guarantee : Option GuaranteeId)

inductive SemanticsKind
  | full                               -- 公開仕様に基づく完全意味論
  | partial (domain : DomainId)        -- 定義域の一部のみ形式化（範囲外は UNSUPPORTED）
  | unsupported

structure Basis where                  -- 根拠となる公式仕様
  url : String; anchor : String; retrieved : String; contentDigest : Digest; external : List String  -- 参照する外部標準（Unicode 版、RE2、IANA tz、IEEE 754 等）

/-- 呼び出し規約ごとの意味関係。 -/
inductive FnRel
  | scalar    (rel : Ctx → List Value → Outcome Value → Prop)
  | aggregate (rel : Ctx → AggCallOpts → Bag (List Value) → Outcome Value → Prop)         -- DISTINCT / ORDER BY / LIMIT / NULLS を含む
  | window    (rel : Ctx → WindowCallOpts → OrderedPartition (List Value) → Frame → Outcome (List Value) → Prop)
  | tableValued (rel : Ctx → List Value → Database → Outcome Table → Prop)

structure FnSpec where
  id          : FnId                   -- 公式名（`SAFE.` 版はレジストリが一様に導出）
  kind        : FnKind
  overloads   : List Overload
  pre         : Ctx → List Value → Prop       -- 入力値の制約（違反時の扱いは `errors`）
  rel         : FnRel                          -- 入出力の意味関係（エラー・発散を Outcome で表す）
  nulls       : NullPolicy
  errors      : Ctx → List Value → Prop       -- エラーとなる条件（公式記載のもの）
  determinism : Determinism
  precision   : Precision
  context     : List CtxField
  trust       : TrustRef                       -- 外部信頼境界（なし／外部標準）
  semantics   : SemanticsKind
  basis       : Basis
```

### 4.3 各エントリに課す整合性の証明義務
レジストリに登録した時点で機械検査する。
1. **型整合:** `rel` が返す値は、選ばれたオーバーロードの戻り値型に属する。
2. **NULL 整合:** `strict` なら、NULL 引数で NULL 以外を返さない。
3. **エラー整合:** `errors` が成り立つ入力では、失敗だけを許す。成り立たない入力では、失敗を許さない（公式が「エラーになり得る」と書く場合は「失敗も許す」と明記する）。
4. **決定性整合:** `deterministic` なら、`rel` は同一コンテキスト・同一入力で単一の結果に限る。
5. **SAFE 変換の一様性:** `SAFE.f` の関係は「`f` が失敗し得る入力では NULL、それ以外は `f` と同じ」と、レジストリから一様に導出する。
6. **非空虚性:** `pre` を満たす入力が存在する。
7. **根拠の存在:** `basis` が空でない。外部標準を参照する場合は、その版が記録されている。

### 4.4 レジストリと他の仕様の接続
- **式評価:** `Expr.call fid args` の評価は、レジストリの `rel` だけを通る。
- **lowering と判定:**
  - `semantics` が `full` なら通常どおり lowering する。
  - 外部に依存する関数（§5）のための、契約による意味論の種類は設けない。そのような関数は、形式モデルへ変換する方法が対応範囲に入るまで UNSUPPORTED である。関数に求める性質を Lean に前提として書いても、UNSUPPORTED は変わらない（REQ-31）。
  - `partial` は定義域外を UNSUPPORTED とする。
  - `unsupported` は fail-closed とする。
- **結果が厳密に決まる範囲（`GoogleSql.Exact`）:** `deterministic ∧ precision = exact`（またはコンテキスト固定で決定的）な関数だけからなる式を、この範囲に加える。
- **対応表（REQ-33）:** レジストリから自動導出する。

### 4.5 対応状況の管理（指示 §5）
**現行（G0-RV-03 対応後）:** 対応表はシグネチャ単位（`SupportRecord.signature`）。関数全体を `full` と表示できるのは、公式シグネチャをすべて登録した宣言があり全シグネチャが `full` のときだけ（`FnSpec.level_full_iff`）。以下は当初案。
対応度と4つの成熟度軸を独立に記録する。
```lean
inductive SupportLevel | full | partial | unsupported

structure SupportRecord where
  item            : FeatureId          -- 構文要素または関数（オーバーロード単位）
  level           : SupportLevel
  hasFormalSpec   : Bool               -- 形式仕様の存在
  loweringProved  : Bool               -- 変換の意味保存証明（Lean 定理名で参照）
  implemented     : Bool               -- 製品実装
  implProved      : Bool               -- 実装の正当性証明（Aeneas または差分試験の方式を併記）
  evidence        : List TheoremRef
```
報告の正当性（REQ-33）は次の定理で保つ。
- `level = full` なら、`hasFormalSpec` と `loweringProved` が成り立つ。
- `implemented ∧ ¬implProved` の項目は、対応表で「対応」と表示しない。
- 成熟度は単調にしか上げられない（証跡に基づく）。

### 4.6 カスタム関数
| 種別 | 扱い | 判定 |
|---|---|---|
| SQL UDF（スカラー・集約） | 関数本体を L1 / L2 の式として再帰的に形式化する。テンプレート引数（ANY TYPE）は呼び出しごとに具体化する。再帰が許されるかは公式仕様を根拠に判定し、許される場合は停止性の義務を課す | 本体に未対応要素があれば、その判定を引き継ぐ |
| SQL テーブル関数 | 本体クエリを L2 で形式化する | 同上 |
| JavaScript UDF | ECMAScript の意味論を形式化する選択肢もあるが規模が大きい。形式化するまでは UNSUPPORTED。関数に求める性質（決定性・型・NULL・例外の扱い）は、Lean に明示した前提として書く | 形式モデルへ変換する方法が対応範囲に入るまで UNSUPPORTED。前提を書いても変わらない |
| リモート関数 | 本体は BigQuery の外にある。関数に求める性質（エンドポイントの挙動、決定性、障害時の扱い）は、Lean に明示した前提として書く | 同上 |
| Python UDF | 公式に常に非決定的と仮定される。形式モデルでは、決定性を主張しない許容出力の関係として表すことになる | 同上 |
| SQL / JavaScript UDAF | SQL は本体を集約の意味論で形式化、JavaScript は JavaScript UDF に準じる | SQL UDF・JavaScript UDF に準じる |

## 5. 外部に依存する機能と、前提として書くことになる内容
| 機能 | 公開仕様から意味が決まらない理由 | 前提として書くことになる内容 |
|---|---|---|
| ML.*（67）・AI.*（25） | 学習済みモデル・生成 AI の出力は公開仕様から決まらない。モデル版・プロンプト・外部エンドポイントに依存し、非決定的 | 入出力の型と形状、NULL・エラー時の挙動、決定性の有無、モデル識別子の固定、検証が保証しない性質（出力内容の正しさ）の明記 |
| リモート関数・JavaScript UDF・Python UDF | 本体が BigQuery の外、JavaScript エンジン、または Python 実行環境で実行される。Python UDF は公式に常に非決定的と仮定される。リモート関数は再試行され得る | 同上と、版、冪等性（リモート）、タイムアウト時の挙動 |
| EXTERNAL_QUERY・外部表・OBJ.*・EXTERNAL_OBJECT_TRANSFORM | 外部 DB・オブジェクトストレージの内容と挙動 | 参照する時点についての前提、スキーマ、失敗時の挙動 |
| AEAD・DLP・鍵関数 | 暗号ライブラリ・鍵管理（KMS）に依存し、鍵は外部の秘密 | 復号∘暗号化＝恒等（同じ鍵）、DETERMINISTIC_* の決定性、鍵が不正なときの失敗 |
| 圧縮（ZSTD） | 圧縮形式は外部標準 | 展開∘圧縮＝恒等、出力型 |
| 地理空間（数値結果を返す関数） | 計算は S2 ライブラリに依存し、浮動小数点の結果を公開仕様は一意に定めない | 述語の意味（公開仕様の範囲）と許容誤差。仕様にない誤差限界は仮定しない |
| SEARCH・VECTOR_SEARCH（索引利用＝ANN）・テキスト分析 | 索引・アナライザーの挙動、近似最近傍探索（再現率は索引設定に依存） | 返す行の型と件数の上限（`top_k`）、総当たり探索との関係として公式が述べる範囲。**総当たり（`use_brute_force`）の VECTOR_SEARCH は外部に依存せず、距離関数と top-k（同距離は関係）として完全意味論で形式化できる** |
| 差分プライバシー | 出力はノイズ付き。プライバシー保証は機能的な正しさとは別 | 許容出力の関係（公式記載の範囲）、プライバシー予算は検証の対象外であることの明記 |
| 近似集約・HLL・KLL | 公式に誤差限界の記載がない、または限定的 | 公式記載の保証のみ |

方針（オーナー決定 2026-12-12。REQ-08・16・31、`docs/requirements.md` 5.3）: 外部のテーブル、関数、処理について、種類ごとの契約の仕組みは設けない。それらに求める性質は、利用者が現在の Lean 仕様に前提として明示する。Flowtract は、前提を証明目標に組み込み、明示されていない前提を使った証明を退け、外部で確かめる必要のある前提を報告する。前提が成り立つことは保証しない。2 つのことを区別する: (1) 外部の関数の呼び出しなどを形式モデルへ変換できること（SQL の意味論の対応範囲。この表の機能は、いずれも現在は未対応である）、(2) その関数に求める性質を前提として書くこと。前提を書くだけでは、未対応の SQL の機能は検証できるようにならない。この表の機能を形式モデルでどう表すか（たとえば、型だけが決まる許容出力の関係）は決まっておらず、対応範囲を広げるときに決める。

## 6. 形式化の実施順序と依存関係
> 本節は、対応範囲を広げるときの順序の案である。G0（基盤）は形式仕様に入っている。G1 以降の着手は決まっていない（`docs/completion-plan.md` 5 章・7 章）。

```
G0 基盤改修（型付き値・統一式・call・レジストリ核・Outcome/非決定性の一般化・Ctx・保守的拡張定理）
 ├─ G1 スカラー基礎: BOOL/INT64/NUMERIC/BIGNUMERIC/STRING/BYTES、演算子、条件式、CAST/SAFE_CAST、整数・NUMERIC の数学、基本文字列
 │    └─ G2 関係の核: JOIN 各種、GROUP BY＋基本集約（COUNT/SUM/MIN/MAX/COUNTIF/LOGICAL_*/AVG(NUMERIC)）、DISTINCT、集合演算、サブクエリ、WITH
 │         ├─ G3 複合型と日時: ARRAY/STRUCT/UNNEST、DATE/DATETIME/TIME/TIMESTAMP（tz データベースは版を固定する）、INTERVAL/RANGE、JSON、正規表現（RE2 版付き）
 │         ├─ G4 順序と窓: ORDER BY/LIMIT/OFFSET（順序付き関係）、ウィンドウ関数・QUALIFY、ナビゲーション・番号付け（同順位の関係）
 │         └─ G5 状態と実行方式: DML（INSERT/UPDATE/DELETE/TRUNCATE/MERGE）、incremental 各戦略、snapshot、前後処理、トランザクション、手続き言語の部分集合
 ├─ G6 数値の非決定性: FLOAT64（IEEE 754 抽象モデル）、統計集約、近似集約・スケッチ、RAND/UUID、TABLESAMPLE、差分プライバシー
 ├─ G7 外部標準依存: Unicode 正規化・照合、地理空間、ネット、ハッシュ、検索・ベクトル（完全探索側）
 ├─ G8 外部依存: ML/AI、リモート、JS UDF、外部表・連携、OBJ、暗号・DLP・圧縮
 └─ G9 大規模構文: PIVOT/UNPIVOT・パイプ構文（脱糖）、MATCH_RECOGNIZE、GRAPH_TABLE、再帰 WITH、手続き言語全体
```
- **G0 がすべての前提:** 現行の `Value := Option Int`・`Cond` 分離・関数呼び出しなしの構造では、レジストリを載せられない。
- **G2 が実務上の最初の山場:** 多くの Dataform / dbt パイプラインが必要とする JOIN と集約を含む。結果が厳密に決まる範囲（`GoogleSql.Exact`）も、決定的な集約で拡張する。
- **G5 は REQ-32（増分更新）に直結する。** 増分更新は、更新前のテーブルの状態を入力の一部とする形式モデルとして扱い、専用の検証方式は設けない（オーナー決定 2026-12-12）。追記とキーによる MERGE の 2 つの更新方式は、クエリの結果をテーブルの状態に適用する規則として形式化済みである（`Pipeline.nodeSem`）。DML の文（INSERT・MERGE など）そのものの意味論と、ほかの更新方式は G5 に残る。
- **G6・G7・G8 は G1 以降と並行して進められる:** レジストリのエントリ追加として独立性が高い。
- **全段で共通の受入条件:** 既存の保証を一般の定理として保つ（回帰の例ではなく）。公理監査・監査の自己検査・独立カーネル検査を維持する。公式仕様の該当節をダイジェスト付きで根拠として記録する。
- **各段に加える工程（計画。オーナーの方針の指示 2026-12-13）: 形式化した意味論と、実際の BigQuery の挙動の比較。** 形式化の対象を広げる段ごとに、
  その段で定めた意味論（とくに、NULL と 3 値論理、型変換、境界値、実行時エラー、MERGE・INSERT のような、公式の資料の記述だけでは決めにくいもの）を、
  試験ケースで実際の BigQuery の結果と比べる。最初に行うのは、検証エンジンの E2（現在の対応範囲）である（`docs/completion-plan.md` 5.3 節）。
  位置づけ: **意味論の妥当性を判断する補助であり、有限回の一致は証明ではなく、そう報告しない。** BigQuery の実装が形式意味論に適合することは、
  信頼境界のままである（`EngineConformance`）。食い違いは、形式意味論の誤りの候補として報告する。比較は、リポジトリの外の開発・検証用の環境で
  開発者が行う。製品は BigQuery に接続せず、SQL を実行しない。CI も接続しない。リポジトリに入れるのは、一般化した方法と、架空の名前を使った
  再現できる試験ケースだけで、環境に固有の情報は入れない。比べる項目と試験ケースの置き方の細目は決まっていない（`docs/completion-plan.md` 6 章の 10）。

## 7. 既存の棚卸し・要件との関係
- **REQ-07・31・33 と D01 の具体化:** 本書は、`docs/requirements.md` のこれらの要件を具体化する。レジストリの対応状況（§4.5）は REQ-33 の対応表の正本になる。
- **既存要件は変更していない:** レジストリの導入、対応状況の 4 軸の管理を要件にする場合は、オーナーの判断を経て Lean の要件の一覧に書く。
- **将来の対応範囲と仕様不足の区別:** 構文・関数の追加は将来の対応範囲の拡張である。一方、G0 の基盤（型付き値・関数呼び出し・レジストリ）がないことは、拡張を可能にするための**現在の構造上の不足**として扱う。

## 8. レビューで判断いただきたい点
1. 層構造（§3.1）と G0 の基盤改修を先行すること。既存の証明は保守的拡張定理で引き継ぐ。
2. レジストリの型案（§4.2）と、エントリごとの整合性の証明義務（§4.3）。
3. 意味論の分類（F / S / R / C / K）と、S（公開標準依存）を標準の形式化までどう扱うか。
4. 外部に依存する機能の一覧（§5）と、それらを形式モデルでどう表すか（求める性質を Lean に明示した前提として書くことは、決定済みである）。
5. 実施順序（§6）。特に G2（JOIN・集約）を実務上の最初の目標とすること。
6. 未確認事項（Python UDF など §0 の UDF 種別、各関数の正式な分類）を、登録時に公式の該当節で確定する運用。

## 付録A 標準関数一覧（公式 all-functions 表、417件、カテゴリ＝公式リファレンスのページ）

| カテゴリ（公式ページ） | 件数 | 関数 |
|---|---|---|
| `aead_encryption_functions` | 16 | `AEAD.DECRYPT_BYTES`, `AEAD.DECRYPT_STRING`, `AEAD.ENCRYPT`, `DETERMINISTIC_DECRYPT_BYTES`, `DETERMINISTIC_DECRYPT_STRING`, `DETERMINISTIC_ENCRYPT`, `KEYS.ADD_KEY_FROM_RAW_BYTES`, `KEYS.KEYSET_CHAIN`, `KEYS.KEYSET_FROM_JSON`, `KEYS.KEYSET_LENGTH`, `KEYS.KEYSET_TO_JSON`, `KEYS.NEW_KEYSET`, `KEYS.NEW_WRAPPED_KEYSET`, `KEYS.REWRAP_KEYSET`, `KEYS.ROTATE_KEYSET`, `KEYS.ROTATE_WRAPPED_KEYSET` |
| `aggregate-dp-functions` | 4 | `AVG (Differential Privacy)`, `COUNT (Differential Privacy)`, `PERCENTILE_CONT (Differential Privacy)`, `SUM (Differential Privacy)` |
| `aggregate_functions` | 19 | `AGG`, `ANY_VALUE`, `ARRAY_AGG`, `ARRAY_CONCAT_AGG`, `AVG`, `BIT_AND`, `BIT_OR`, `BIT_XOR`, `COUNT`, `COUNTIF`, `GROUPING`, `LOGICAL_AND`, `LOGICAL_OR`, `MAX`, `MAX_BY`, `MIN`, `MIN_BY`, `STRING_AGG`, `SUM` |
| `approximate_aggregate_functions` | 4 | `APPROX_COUNT_DISTINCT`, `APPROX_QUANTILES`, `APPROX_TOP_COUNT`, `APPROX_TOP_SUM` |
| `array_functions` | 11 | `ARRAY`, `ARRAY_CONCAT`, `ARRAY_FIRST`, `ARRAY_LAST`, `ARRAY_LENGTH`, `ARRAY_REVERSE`, `ARRAY_SLICE`, `ARRAY_TO_STRING`, `GENERATE_ARRAY`, `GENERATE_DATE_ARRAY`, `GENERATE_TIMESTAMP_ARRAY` |
| `bit_functions` | 1 | `BIT_COUNT` |
| `compression-functions` | 3 | `ZSTD_COMPRESS`, `ZSTD_DECOMPRESS_TO_BYTES`, `ZSTD_DECOMPRESS_TO_STRING` |
| `conversion_functions` | 4 | `CAST`, `PARSE_BIGNUMERIC`, `PARSE_NUMERIC`, `SAFE_CAST` |
| `date_functions` | 12 | `CURRENT_DATE`, `DATE`, `DATE_ADD`, `DATE_DIFF`, `DATE_FROM_UNIX_DATE`, `DATE_SUB`, `DATE_TRUNC`, `EXTRACT`, `FORMAT_DATE`, `LAST_DAY`, `PARSE_DATE`, `UNIX_DATE` |
| `datetime_functions` | 10 | `CURRENT_DATETIME`, `DATETIME`, `DATETIME_ADD`, `DATETIME_DIFF`, `DATETIME_SUB`, `DATETIME_TRUNC`, `EXTRACT`, `FORMAT_DATETIME`, `LAST_DAY`, `PARSE_DATETIME` |
| `debugging_functions` | 1 | `ERROR` |
| `dlp_functions` | 3 | `DLP_DETERMINISTIC_DECRYPT`, `DLP_DETERMINISTIC_ENCRYPT`, `DLP_KEY_CHAIN` |
| `federated_query_functions` | 1 | `EXTERNAL_QUERY` |
| `geography_functions` | 71 | `S2_CELLIDFROMPOINT`, `S2_COVERINGCELLIDS`, `ST_ANGLE`, `ST_AREA`, `ST_ASBINARY`, `ST_ASGEOJSON`, `ST_ASTEXT`, `ST_AZIMUTH`, `ST_BOUNDARY`, `ST_BOUNDINGBOX`, `ST_BUFFER`, `ST_BUFFERWITHTOLERANCE`, `ST_CENTROID`, `ST_CENTROID_AGG`, `ST_CLOSESTPOINT`, `ST_CLUSTERDBSCAN`, `ST_CONTAINS`, `ST_CONVEXHULL`, `ST_COVEREDBY`, `ST_COVERS`, `ST_DIFFERENCE`, `ST_DIMENSION`, `ST_DISJOINT`, `ST_DISTANCE`, `ST_DUMP`, `ST_DWITHIN`, `ST_ENDPOINT`, `ST_EQUALS`, `ST_EXTENT`, `ST_EXTERIORRING`, `ST_GEOGFROM`, `ST_GEOGFROMGEOJSON`, `ST_GEOGFROMTEXT`, `ST_GEOGFROMWKB`, `ST_GEOGPOINT`, `ST_GEOGPOINTFROMGEOHASH`, `ST_GEOHASH`, `ST_GEOMETRYTYPE`, `ST_HAUSDORFFDISTANCE`, `ST_HAUSDORFFDWITHIN`, `ST_INTERIORRINGS`, `ST_INTERSECTION`, `ST_INTERSECTS`, `ST_INTERSECTSBOX`, `ST_ISCLOSED`, `ST_ISCOLLECTION`, `ST_ISEMPTY`, `ST_ISRING`, `ST_LENGTH`, `ST_LINEINTERPOLATEPOINT`, `ST_LINELOCATEPOINT`, `ST_LINESUBSTRING`, `ST_MAKELINE`, `ST_MAKEPOLYGON`, `ST_MAKEPOLYGONORIENTED`, `ST_MAXDISTANCE`, `ST_NPOINTS`, `ST_NUMGEOMETRIES`, `ST_NUMPOINTS`, `ST_PERIMETER`, `ST_POINTN`, `ST_REGIONSTATS`, `ST_SIMPLIFY`, `ST_SNAPTOGRID`, `ST_STARTPOINT`, `ST_TOUCHES`, `ST_UNION`, `ST_UNION_AGG`, `ST_WITHIN`, `ST_X`, `ST_Y` |
| `graph-sql-functions` | 12 | `DESTINATION_NODE_ID`, `EDGES`, `ELEMENT_ID`, `IS_ACYCLIC`, `IS_SIMPLE`, `IS_TRAIL`, `LABELS`, `NODES`, `PATH_FIRST`, `PATH_LAST`, `PATH_LENGTH`, `SOURCE_NODE_ID` |
| `hash_functions` | 5 | `FARM_FINGERPRINT`, `MD5`, `SHA1`, `SHA256`, `SHA512` |
| `hll_functions` | 4 | `HLL_COUNT.EXTRACT`, `HLL_COUNT.INIT`, `HLL_COUNT.MERGE`, `HLL_COUNT.MERGE_PARTIAL` |
| `interval_functions` | 5 | `EXTRACT`, `JUSTIFY_DAYS`, `JUSTIFY_HOURS`, `JUSTIFY_INTERVAL`, `MAKE_INTERVAL` |
| `json_functions` | 29 | `BOOL`, `FLOAT64`, `INT64`, `JSON_ARRAY`, `JSON_ARRAY_APPEND`, `JSON_ARRAY_INSERT`, `JSON_EXTRACT`, `JSON_EXTRACT_ARRAY`, `JSON_EXTRACT_SCALAR`, `JSON_EXTRACT_STRING_ARRAY`, `JSON_FLATTEN`, `JSON_KEYS`, `JSON_OBJECT`, `JSON_QUERY`, `JSON_QUERY_ARRAY`, `JSON_REMOVE`, `JSON_SET`, `JSON_STRIP_NULLS`, `JSON_TYPE`, `JSON_VALUE`, `JSON_VALUE_ARRAY`, `LAX_BOOL`, `LAX_FLOAT64`, `LAX_INT64`, `LAX_STRING`, `PARSE_JSON`, `STRING (JSON)`, `TO_JSON`, `TO_JSON_STRING` |
| `kll_functions` | 11 | `KLL_QUANTILES.EXTRACT_FLOAT64`, `KLL_QUANTILES.EXTRACT_INT64`, `KLL_QUANTILES.EXTRACT_POINT_FLOAT64`, `KLL_QUANTILES.EXTRACT_POINT_INT64`, `KLL_QUANTILES.INIT_FLOAT64`, `KLL_QUANTILES.INIT_INT64`, `KLL_QUANTILES.MERGE_FLOAT64`, `KLL_QUANTILES.MERGE_INT64`, `KLL_QUANTILES.MERGE_PARTIAL`, `KLL_QUANTILES.MERGE_POINT_FLOAT64`, `KLL_QUANTILES.MERGE_POINT_INT64` |
| `mathematical_functions` | 50 | `ABS`, `ACOS`, `ACOSH`, `ASIN`, `ASINH`, `ATAN`, `ATAN2`, `ATANH`, `CBRT`, `CEIL`, `CEILING`, `COS`, `COSH`, `COSINE_DISTANCE`, `COT`, `COTH`, `CSC`, `CSCH`, `DIV`, `EUCLIDEAN_DISTANCE`, `EXP`, `FLOOR`, `GREATEST`, `IEEE_DIVIDE`, `IS_INF`, `IS_NAN`, `LEAST`, `LN`, `LOG`, `LOG10`, `MOD`, `POW`, `POWER`, `RAND`, `RANGE_BUCKET`, `ROUND`, `SAFE_ADD`, `SAFE_DIVIDE`, `SAFE_MULTIPLY`, `SAFE_NEGATE`, `SAFE_SUBTRACT`, `SEC`, `SECH`, `SIGN`, `SIN`, `SINH`, `SQRT`, `TAN`, `TANH`, `TRUNC` |
| `navigation_functions` | 7 | `FIRST_VALUE`, `LAG`, `LAST_VALUE`, `LEAD`, `NTH_VALUE`, `PERCENTILE_CONT`, `PERCENTILE_DISC` |
| `net_functions` | 10 | `NET.HOST`, `NET.IPV4_FROM_INT64`, `NET.IPV4_TO_INT64`, `NET.IP_FROM_STRING`, `NET.IP_NET_MASK`, `NET.IP_TO_STRING`, `NET.IP_TRUNC`, `NET.PUBLIC_SUFFIX`, `NET.REG_DOMAIN`, `NET.SAFE_IP_FROM_STRING` |
| `numbering_functions` | 6 | `CUME_DIST`, `DENSE_RANK`, `NTILE`, `PERCENT_RANK`, `RANK`, `ROW_NUMBER` |
| `objectref_functions` | 5 | `OBJ.FETCH_METADATA`, `OBJ.GET_ACCESS_URL`, `OBJ.GET_READ_URL`, `OBJ.LIST`, `OBJ.MAKE_REF` |
| `range-functions` | 8 | `GENERATE_RANGE_ARRAY`, `RANGE`, `RANGE_CONTAINS`, `RANGE_END`, `RANGE_INTERSECT`, `RANGE_OVERLAPS`, `RANGE_SESSIONIZE`, `RANGE_START` |
| `search_functions` | 2 | `SEARCH`, `VECTOR_SEARCH` |
| `security_functions` | 2 | `SECURE_CONTEXT`, `SESSION_USER` |
| `statistical_aggregate_functions` | 9 | `CORR`, `COVAR_POP`, `COVAR_SAMP`, `STDDEV`, `STDDEV_POP`, `STDDEV_SAMP`, `VARIANCE`, `VAR_POP`, `VAR_SAMP` |
| `string_functions` | 54 | `ASCII`, `BYTE_LENGTH`, `CHARACTER_LENGTH`, `CHAR_LENGTH`, `CHR`, `CODE_POINTS_TO_BYTES`, `CODE_POINTS_TO_STRING`, `COLLATE`, `CONCAT`, `CONTAINS_SUBSTR`, `EDIT_DISTANCE`, `ENDS_WITH`, `FORMAT`, `FROM_BASE32`, `FROM_BASE64`, `FROM_HEX`, `INITCAP`, `INSTR`, `LEFT`, `LENGTH`, `LOWER`, `LPAD`, `LTRIM`, `NORMALIZE`, `NORMALIZE_AND_CASEFOLD`, `OCTET_LENGTH`, `REGEXP_CONTAINS`, `REGEXP_EXTRACT`, `REGEXP_EXTRACT_ALL`, `REGEXP_EXTRACT_GROUPS`, `REGEXP_INSTR`, `REGEXP_REPLACE`, `REGEXP_SUBSTR`, `REPEAT`, `REPLACE`, `REVERSE`, `RIGHT`, `RPAD`, `RTRIM`, `SAFE_CONVERT_BYTES_TO_STRING`, `SOUNDEX`, `SPLIT`, `STARTS_WITH`, `STRPOS`, `SUBSTR`, `SUBSTRING`, `TO_BASE32`, `TO_BASE64`, `TO_CODE_POINTS`, `TO_HEX`, `TRANSLATE`, `TRIM`, `UNICODE`, `UPPER` |
| `table-functions-built-in` | 1 | `EXTERNAL_OBJECT_TRANSFORM` |
| `text-analysis-functions` | 3 | `BAG_OF_WORDS`, `TEXT_ANALYZE`, `TF_IDF` |
| `time-series-functions` | 6 | `APPENDS`, `CHANGES`, `DATETIME_BUCKET`, `DATE_BUCKET`, `GAP_FILL`, `TIMESTAMP_BUCKET` |
| `time_functions` | 9 | `CURRENT_TIME`, `EXTRACT`, `FORMAT_TIME`, `PARSE_TIME`, `TIME`, `TIME_ADD`, `TIME_DIFF`, `TIME_SUB`, `TIME_TRUNC` |
| `timestamp_functions` | 16 | `CURRENT_TIMESTAMP`, `EXTRACT`, `FORMAT_TIMESTAMP`, `PARSE_TIMESTAMP`, `STRING (Timestamp)`, `TIMESTAMP`, `TIMESTAMP_ADD`, `TIMESTAMP_DIFF`, `TIMESTAMP_MICROS`, `TIMESTAMP_MILLIS`, `TIMESTAMP_SECONDS`, `TIMESTAMP_SUB`, `TIMESTAMP_TRUNC`, `UNIX_MICROS`, `UNIX_MILLIS`, `UNIX_SECONDS` |
| `utility-functions` | 2 | `GENERATE_UUID`, `TYPEOF` |
| `vectorindex_functions` | 1 | `VECTOR_INDEX.STATISTICS` |
| 合計 | 417 | |

## 付録B BigQuery ML・AI 関数一覧（公式リファレンスのナビゲーションから抽出、92件）

- `AI.*`（25件）: `AI.AGG`, `AI.CAUSAL_EFFECT`, `AI.CHUNK_DOCUMENT`, `AI.CLASSIFY`, `AI.COUNT_TOKENS`, `AI.DETECT_ANOMALIES`, `AI.EMBED`, `AI.EVALUATE`, `AI.FORECAST`, `AI.GENERATE`, `AI.GENERATE_BOOL`, `AI.GENERATE_DOUBLE`, `AI.GENERATE_EMBEDDING`, `AI.GENERATE_INT`, `AI.GENERATE_TABLE`, `AI.GENERATE_TEXT`, `AI.IF`, `AI.KEY_DRIVERS`, `AI.PARSE_DOCUMENT`, `AI.PREDICT`, `AI.RANK`, `AI.SCORE`, `AI.SEARCH`, `AI.SIMILARITY`, `AI.TRANSLATE`
- `ML.*`（67件）: `ML.ADVANCED_WEIGHTS`, `ML.ANNOTATE_IMAGE`, `ML.ARIMA_COEFFICIENTS`, `ML.ARIMA_EVALUATE`, `ML.BAG_OF_WORDS`, `ML.BUCKETIZE`, `ML.CENTROIDS`, `ML.CONFUSION_MATRIX`, `ML.CONVERT_COLOR_SPACE`, `ML.CONVERT_IMAGE_TYPE`, `ML.CORRELATION`, `ML.DECODE_IMAGE`, `ML.DESCRIBE_DATA`, `ML.DETECT_ANOMALIES`, `ML.DETECT_CHANGE_POINTS`, `ML.DISTANCE`, `ML.ENTITY_FEATURES_AT_TIME`, `ML.EVALUATE`, `ML.EXPLAIN_FORECAST`, `ML.EXPLAIN_PREDICT`, `ML.FEATURES_AT_TIME`, `ML.FEATURE_CROSS`, `ML.FEATURE_IMPORTANCE`, `ML.FEATURE_INFO`, `ML.FORECAST`, `ML.GENERATE_EMBEDDING`, `ML.GENERATE_TEXT`, `ML.GET_INSIGHTS`, `ML.GLOBAL_EXPLAIN`, `ML.HASH_BUCKETIZE`, `ML.HOLIDAY_INFO`, `ML.IMPUTER`, `ML.LABEL_ENCODER`, `ML.LP_NORM`, `ML.MAX_ABS_SCALER`, `ML.METRICS`, `ML.MIN_MAX_SCALER`, `ML.MULTI_HOT_ENCODER`, `ML.NGRAMS`, `ML.NORMALIZER`, `ML.ONE_HOT_ENCODER`, `ML.POLYNOMIAL_EXPAND`, `ML.PREDICT`, `ML.PRINCIPAL_COMPONENTS`, `ML.PRINCIPAL_COMPONENT_INFO`, `ML.PROCESS_DOCUMENT`, `ML.QUANTILE_BUCKETIZE`, `ML.RECOMMEND`, `ML.RECONSTRUCTION_LOSS`, `ML.RESIZE_IMAGE`, `ML.ROBUST_SCALER`, `ML.ROC_CURVE`, `ML.SEASONALITY`, `ML.STANDARD_SCALER`, `ML.TFDV_DESCRIBE`, `ML.TFDV_VALIDATE`, `ML.TF_IDF`, `ML.TRAINING_INFO`, `ML.TRANSCRIBE`, `ML.TRANSFORM`, `ML.TRANSLATE`, `ML.TREND`, `ML.TRIAL_INFO`, `ML.UNDERSTAND_TEXT`, `ML.VALIDATE_DATA_DRIFT`, `ML.VALIDATE_DATA_SKEW`, `ML.WEIGHTS`
