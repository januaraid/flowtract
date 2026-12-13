# E2: 実際の BigQuery との比較

開発時の補助的な品質確認である。製品コードではない。製品は BigQuery に接続せず、SQL を実行せず、データを取得しない。
ここにあるのは、開発者が開発用の BigQuery 環境で有限個の文を実行し、その結果を

- Flowtract 自身がビルドした GoogleSQL analyzer の WebAssembly モジュール(`/analyzer`、tzdata 2026f)の解析結果
- Lean の形式仕様の定義(`formal/Flowtract`)から機械的に計算した期待値

と並べたものである。

**有限個の一致は証明ではない。** 一致は「この一覧の文について違いが見つからなかった」ことだけを意味する。BigQuery が形式意味論に
従うことは、引き続き明示された信頼境界である。すべて実装者が一台の開発機で行ったもので、レビューも承認もされていない。

名前はすべて架空である(プロジェクト `flowtract-fixture`、データセット `raw` / `e2` / `out` / `dml`)。実環境の名前、ジョブ、
処理量、費用、実行時刻、場所はここに含めていない。

## 構成

    cases/analyzer.json     A 群 970 件(時間帯、定数畳み込み、型推論)
    cases/semantics.json    B, N, C, E 群 170 件と、その表の定義および行
    cases/dml.json          D 群 21 件と前提の確認 7 件(更新前の表、ソース、文、モデルへの引数)
    tools/build_cases.py    上の 3 ファイルを生成する(決定的)
    tools/bq_compare.py     BigQuery 側の実行(setup / analyzer / semantics / dml / teardown)。プロジェクトなどは環境変数からのみ読む
    tools/module_values.py  モジュールの応答(Resolved AST)から出力列の型と畳み込まれたリテラルを取り出す
    lean/Expected.lean      形式仕様の定義を呼び出して期待値を計算するドライバ(下記)
    tools/compare.py        三者を突き合わせて分類する
    results/bigquery/*.json BigQuery の結果(架空名に戻し、ジョブ ID・時刻・バイト数・位置・場所を除いたもの)
    results/module-analyzer.json  モジュールの結果(A 群)
    results/lean-semantics.json   読み取り・変換・評価の期待値(B, N, C, E 群)
    results/lean-dml.json         DML 意味論の期待値(D 群)
    results/comparison.json       全 1,168 件の分類
    results/comparison.md         件数表と、相違・エラー・列名・未使用列・範囲外・DML の一覧表

## 方法

1. `build_cases.py` が事例を生成する。A 群は `../own-module/probes-tz2` の 750 件すべて、`../official-native/probes-tz` の 57 件
   すべて、ホスト依存の時間帯名と入れ子の形 72 件、定数畳み込み 61 件、暗黙の型変換 30 件。
2. `lean/Expected.lean requests` が、製品と同じ定義(`Analyzer.analyzeRequest`、`Analyzer.settings`、`Proto.encode`)で
   analyzer への要求を作る。表のスキーマは事例ファイルの定義から与える。
3. モジュール(`analyzer/out/flowtract_analyzer.wasm`)を `analyzer/selftest` の実行器で走らせる。
4. `lean/Expected.lean expected` が応答を製品の定義で読む(`Proto.decode`、`Resolved.read`、`Resolved.convert`、
   `derivedColumns`、`Schema.Table.kept`)。受理された文は、事例ファイルの行に対して形式意味論で評価する。
   - 厳密な断片(`Query.exactB`)では `rowResult` の値がそのまま期待値であり、ドライバの列挙と一致することも確認している。
   - それ以外(エラーの可能性がある式、AND / OR)では、行ごとに「許される結果の集合」を列挙し、「成功しうるか」「失敗しうるか」
     「成功するときの行」を出す。関数の値は仕様の定義(`Registry.core.entry`、`SafeSpec.apply`、`Conn.strict`、
     `Conn.absorbing`)を呼ぶ。**列挙の組み立て(`eagerLift`、`Conn.Out`、`Query.RowSem` / `RowErr` に対応する部分)は
     ドライバ内の手書きであり、仕様の命題そのものではない。** 命題と列挙が一致することは証明していない。
5. `lean/Expected.lean dml` が `Dml.keyMerge`、`Dml.insertOnly`、`Dml.sourceColumns`、`MergeClauses.fails` / `rows` を
   呼んで更新後の表を計算する。対象の表が無い場合を失敗とする部分(`Stmt.Sem` に対応)は手書きである。
6. `bq_compare.py` が BigQuery で実行する。表を参照しない文は実行し、表を参照する文は、行が必要な事例だけ実行し、
   それ以外はドライラン。実行ジョブにはすべて、問い合わせごとのバイト数の上限を付ける。作った表は状態ファイルに記録し、
   `teardown` がそれだけを削除して、接頭辞の付いた表が残っていないことを確認する。
7. `compare.py` が分類する。**一致**: 比較できる範囲で同じ。**相違**: 違う。**比較対象外**: 製品が文を拒否する、または
   モデルの前提の外。

## 結果(件数)

| 群 | 内容 | 件数 | 一致 | 相違 | 比較対象外 |
|---|---|---|---|---|---|
| A | analyzer モジュール対 BigQuery(時間帯 807、時間帯名 72、畳み込み 61、型変換 30) | 970 | 916 | 54 | 0 |
| B | 形式意味論対 BigQuery(三値論理 23、INT64 21、空の表 6、実行時エラー 36) | 86 | 82 | 0 | 4 |
| N | CREATE TABLE AS SELECT の出力列(名前、順序、型、モード) | 23 | 7 | 0 | 16 |
| C | 未対応型の未使用列 | 28 | 10 | 0 | 18 |
| E | 対応範囲外の機能 | 33 | 0 | 0 | 33 |
| D | 表に書き込む文(MERGE、INSERT、CREATE OR REPLACE) | 21 | 21 | 0 | 0 |
| P | DML 意味論の前提の確認 | 7 | 1 | 5 | 1 |
| 計 | | 1,168 | 1,037 | 59 | 72 |

A 群の「一致」の内訳: 型と値が同じ 563、比較演算の中で TIMESTAMP に変換されたリテラルが BigQuery の同じ文字列の CAST の値と
同じ 109、型が同じでモジュールが畳み込まないため値の比較なし 87、両方が拒否 73、両方が受理しモジュールは畳み込まず BigQuery は
実行時に失敗 49、判定と型のみ一致 35。

一件ごとの内容は `results/comparison.md` と `results/comparison.json` にある。

## 相違とその分析

分類はすべて実装者の判断である。

### 1. NULL AND エラー がフィルタにあるとき(B_r16, B_r20, B_r27)— 形式意味論が狭かった。意味論を広げて解消(現在の件数表では一致)

    SELECT id FROM t WHERE keep AND ABS(x) = 1      -- keep が NULL で ABS(x) がエラーになる行がある

- 形式意味論(`Conn.Out`): エラーを避けられるのは、もう一方の被演算子が吸収値(AND なら FALSE)のときだけ。NULL AND エラー は
  エラーしか許さない。したがってモデルではこの問い合わせは**失敗のみ**。
- BigQuery: **成功した**(その行を落として残りの行を返した)。`x + y` のオーバーフローでも同じ(B_r27)。
- 同じ式でも、被演算子の順を逆にしたフィルタ(B_r21)、選択リスト(B_r22, B_r23)、`NOT (…)` で包んだフィルタ(B_r28)、
  OR(B_r24〜B_r26)では BigQuery は失敗した。これらはモデルが許す範囲にある。
- 解釈: WHERE の最上位の連言の一方が TRUE でない(FALSE または NULL)行について、BigQuery は残りの連言を評価しないことがある。
  NULL のままでは行が残らないので、結果は変わらない。
- 影響: モデルが「成功しない」とする問い合わせが現実には成功する。成功した場合の事後条件を述べる命題は、モデルでは成功する実行が
  無いために空虚に成り立ってしまう。これはモデルが現実より狭い方向の相違であり、放置できない。
- 対応の案(`formal/Flowtract/Sql/CoreFns.lean` の `Conn.Out`、または `Source.lean` のフィルタの意味):
  (a) AND について「一方が NULL、他方がエラー」のとき NULL も許す(OR は対称に「一方が NULL、他方がエラー」で NULL を許すかを
  別に検討。今回 OR で BigQuery が成功した例は無い)。選択リストでは BigQuery は失敗したが、許される結果を広げる方向なので安全側。
  (b) フィルタの意味の側で、最上位の連言が TRUE でない行は残りの連言のエラーにかかわらず落としてよい、とする。
  どちらを採るかは形式仕様の設計であり、ここでは決めていない。
- **対応**: (a) を採り、`Conn.Out` を広げた(一方が NULL で他方がエラーのとき、NULL も許される結果とする。OR にも同じ自由を
  与えたのは実装者の判断で、OR で BigQuery が成功した例は無い)。`lean/Expected.lean` の手書きの列挙も合わせた。上の箇条書きの
  「形式意味論」「影響」は、広げる前の定義についての記録である。
- **再比較**: 広げたあとの定義で `results/lean-semantics.json` を作り直し(解析器の答えは前回の実行で保存したものを使い、
  解析器は再実行していない)、**保存してある BigQuery の結果**(`results/bigquery/`。BigQuery には接続していない)と
  `tools/compare.py` で比べ直した。上の件数表と `results/comparison.*` はその結果である。変わったのは B 群の実行時エラーの 12 件
  (B_r16、B_r20〜B_r30)だけで、ほかの 158 件の期待値は前回と同じだった。
  - B_r16、B_r20、B_r27(BigQuery は成功): モデルは成功も失敗も許すようになり、成功するときの行は BigQuery の行と同じ
    (`[[3]]`、`[[2]]`、0 行)。相違 3 件が一致になった。
  - B_r21〜B_r26、B_r28〜B_r30(BigQuery は失敗): モデルは前は失敗のみ、今は成功も失敗も許す。BigQuery の失敗は許される範囲に
    あるので、分類は一致のまま。モデルが許す結果は現実より広くなった(これらの文について「必ず失敗する」とは言えなくなった)。
  - これは有限個の観測に合わせて許される結果を広げたものであり、BigQuery がこの規則の外の結果を出さないことの証明ではない。
    BigQuery は被演算子の評価の順を規定していない。

### 2. ホスト依存の時間帯名を BigQuery は受理する(32 件 + 時間帯名群 7 件 + A_f59)— 所有者の判断が必要

`localtime`、`posixrules`、`/etc/localtime`、`file:Asia/Tokyo`、`file:/etc/localtime`、`libc:localtime`、`libc:UTC`、
`Etc/Unknown`。

- BigQuery: すべて受理して値を返した。`localtime`、`/etc/localtime`、`libc:localtime` は 1 月に UTC+8 時間、7 月に +7 時間の
  ずれ(A_f59)で、`America/Los_Angeles`(A_f60, A_f61)と同じ値だった。`posixrules` は +5 時間、`file:Asia/Tokyo` は
  `Asia/Tokyo` と同じ、`libc:UTC` と `Etc/Unknown` は UTC と同じ。BigQuery を動かしているホストの設定が見えていると読める。
- モジュール: これらの名前を時間帯として認めない(埋め込んだ tzdata だけを使い、ホストを見ない設計)。リテラルは拒否、比較の中の
  リテラルも拒否、`CAST` は畳み込まずに残す。**`SAFE_CAST` は NULL に畳み込む**(入れ子の
  `CAST(SAFE_CAST(…) AS STRING / DATE)` も NULL)。BigQuery は値を返すので、ここは値の相違である。
- 分類: モジュールの欠陥ではなく、意図した設計(どの OS でも同じ結果、ホストの時間帯設定に依存しない)と BigQuery の実際の挙動の
  食い違い。ただし「SAFE_CAST が診断なしに誤った NULL になる」という、所有者が除去を求めた現象と同じ形が、これらの名前に限って
  残っている。
- 現在の製品への影響: TIMESTAMP 型の式は値の意味論が無いため読み取りで拒否される(`WHERE SAFE_CAST('… localtime' AS TIMESTAMP)
  IS NULL` などを製品の定義に通して確認した。「TIMESTAMP 型の式」として拒否)。したがって今はこの NULL が検証結果に入り込む経路は
  見つかっていない。TIMESTAMP を対応範囲に入れるときには必ず扱う必要がある。
- 対応の案: (a) モジュール側で、埋め込んだデータに無い時間帯名を含む定数の `SAFE_CAST` を畳み込まない、または診断を付ける。
  (b) 変換側で、時間帯名を含む文字列から TIMESTAMP への変換のうち、名前が埋め込みデータに無いものを拒否する。
  (c) これらの名前の意味は実行環境次第であるとして、外部前提または対応範囲外とする。

### 3. `Factory`(5 件)— 意図した相違に近い。記録のみ

モジュールは tzdata の `Factory` を時間帯として受理し UTC として畳み込む。BigQuery は拒否する(`SAFE_CAST` は NULL)。
モジュールが BigQuery の拒否する文を受理する方向。TIMESTAMP が未対応である間は製品に影響しない。対応するなら名前を個別に拒否する。

### 4. `Europe/Amsterdam` の 1937 年(5 件)— データの版ではなく、データの作り方の違い(根拠あり)

1937-06-30 12:00 の現地時刻に対し、モジュールは 11:00 UTC、BigQuery は 10:40:28 UTC。BigQuery の値は Amsterdam 固有の歴史
(+1:19:32)で、モジュールの値は tzdata 2022b 以降の既定の構成(Amsterdam は Brussels へのリンク)である。
一方、BigQuery は `Europe/Kyiv`(2022b)、`America/Ciudad_Juarez`(2022g)、`America/Coyhaique`(2025b)を知っており、値も
モジュールと一致した。したがって「BigQuery のデータが古い」のではなく、「新しいデータを backzone 込みで作っている」と読むのが
観察に合う。BigQuery の tzdata の版そのものは分からない。1970 年より前の、統合された地域の時刻に限って値が違いうる。
対応するなら、モジュールの tzdata を backzone 込み(`PACKRATDATA`)で作るかどうかの判断になる(`/analyzer` のビルド)。

### 5. 配列への CAST(3 件: A_t31, A_t32, A_t36)— 言語機能の設定の差

`CAST(['…'] AS ARRAY<TIMESTAMP>)` をモジュールは受理して畳み込み、BigQuery は「要素の型が異なる配列の間の CAST は未対応」として
拒否する。モジュールの言語機能の設定が BigQuery より広い。製品は配列も CAST も拒否するので影響しないが、
「モジュールが受理する = BigQuery で有効」ではない例である。

### 6. NULL 要素を持つ配列(A_z742)— BigQuery の出力の制約

モジュールは `[値, NULL]` に畳み込む。BigQuery は式としては受理し、結果を書き出す段階で「配列は NULL 要素を持てない」として
失敗する。モジュールの欠陥ではない。

### 7. DML の前提(P 群の相違 5 件)— 意味論が明記している前提のとおり

- P_01, P_02(問い合わせの列の順が表と違う): 実際の文は列を名前で対応させ、モデルは位置で対応させる。モデルの前提 2 のとおり相違。
- P_04(問い合わせの列が表より少ない): 実際の文は拒否され、`sourceColumns` は NULL で埋める。前提 3 のとおり相違。
- P_05, P_06(REQUIRED 列への NULL の書き込み): BigQuery は失敗し表は変わらない。モデルは書き込む。前提 5 のとおり相違。
- P_03(列が多い)は一致、P_07(表の列が文より多い)は幅の前提の外で比較対象外。
- 前提に無い相違は見つからなかった。

## 相違以外の観察

- **三値論理、=、<、IS NULL、+、ABS、SAFE.ABS、WHERE**(B): 厳密な断片の事例はすべて行の多重集合が一致。WHERE は TRUE の行だけを
  残す。重複行の多重度は保たれる。空の表は空の結果で、定数のオーバーフローを含む式でも成功した(B_e04, B_e06。モデルも成功のみ)。
- **保持される行のエラー**: + のオーバーフロー、ABS(最小の INT64)とも BigQuery は問い合わせ全体を失敗させ、モデルも失敗のみ。
- **フィルタが落とす行のエラー**: BigQuery は今回すべて成功した(B_r04〜B_r09, B_r13〜B_r15, B_r18, B_r19)。モデルは成功と失敗の
  両方を許す。BigQuery がいつも成功するとは言えない(下の OR の例のように失敗もする)。
- **CREATE TABLE AS SELECT の列**(N): 製品が受理した 7 件は、名前(大文字小文字を含む)、順序、型が導出したスキーマと一致。
  元の列が REQUIRED でも、作られた表の列は**すべて NULLABLE** だった。無名の列、重複した名前(大文字小文字だけが違うものを含む)、
  予約された接頭辞の名前は、問い合わせとしては BigQuery で動くが CREATE TABLE AS は拒否され、製品も拒否する(同じ向き)。
  空白を含む名前、数字で始まる名前、非 ASCII の名前は BigQuery が表を作り、製品は拒否する(製品の制限)。
- **未使用列**(C): 未対応型(TIMESTAMP、JSON、GEOGRAPHY)の列の値だけが違う二つの表で、製品が受理した 5 種の文
  (`SELECT order_id … WHERE is_valid = TRUE`、`SELECT * EXCEPT (未対応型の列)` など)の BigQuery の結果は二つの表で同じで、
  モデルの行とも一致。`SELECT *`、`* REPLACE`、未対応型の列を読むフィルタ・出力、DISTINCT、行全体の STRUCT、COUNT(*)、
  行全体の比較は製品が拒否する(BigQuery では `DISTINCT *` 以外は有効。`DISTINCT *` は JSON 列のため BigQuery も拒否)。
- **対応範囲外**(E): 33 件すべて BigQuery のドライランは受理し、製品は理由を付けて拒否した。BigQuery が拒否したのではなく、
  製品の制限である。3 項以上の AND、`CAST(NULL AS INT64)` のような型付き NULL リテラル、`x - y`、`>` なども現在は拒否される
  (B 群の比較対象外 4 件も同じ理由)。表の別名(`a.id`)は受理される。
- **DML**(D): 21 件すべて一致。一致で更新・不一致で挿入、NULL のキーは一致しない、重複したソース行はすべて挿入、対象の一行に
  ソースの複数行が一致すると失敗して表は変わらない(UPDATE 節が無ければ失敗しない)、挿入のみの MERGE と INSERT … SELECT は
  重複を保つ、存在しない表への INSERT / MERGE は失敗、CREATE OR REPLACE は表の有無にかかわらず置き換える。
- **定数畳み込みと型推論**(A): `'abc' + 1` は両方が同じ理由で拒否。`CAST('abc' AS INT64)`、範囲外の CAST、`9223372036854775807 + 1`、
  `5 / 0` などは、モジュールは畳み込まずに残し、BigQuery はドライランで受理して実行時に失敗する(矛盾しない)。
  `NULL = NULL`(リテラル)は両方が拒否。暗黙の型変換 30 件は型がすべて一致。
- **名前付き時間帯**: 上の相違を除き、夏時間の切り替え、存在しない時刻・重複する時刻、歴史的な変更、将来の日付、日付の境界、
  UTC からのずれの表記、リンク名、存在しない名前の拒否は、値・判定とも一致。Asia/Tokyo を含む。

## 限界

- 有限個の事例である。一致は証明ではない。
- 一つの開発用環境、一つの時点の BigQuery の挙動である。BigQuery の版、tzdata の版、実行計画は分からず、変わりうる。
  特にエラーと行の除去の順序は実行計画に依存し、小さな表での観察は大きな表での挙動を保証しない。
- BigQuery 側の既定の時間帯は UTC のままで比較した。既定の時間帯を変えた場合は比較していない。
- A 群で表を参照する文はドライラン(判定と型)だけで、値は比較していない。モジュールが畳み込まない式も値の比較は無い。
- 期待値の列挙と DML の文の包みはドライバの手書きの部分を含む(上記)。
- フレームワークが生成する実際の DML 文そのものとの比較ではない。D 群の文は標準的な形を手で書いたものである。
- 作られた表のモードは表のメタデータから読んだ。パーティション、クラスタリング、ビュー、その他の属性は比較していない。
- macOS など他の OS でのモジュールの実行はここでは行っていない(一台の Windows 開発機)。

## 再実行

    python tools/build_cases.py <research/googlesql-analyzer> cases
    (formal/ で) lake env lean --run ../research/googlesql-analyzer/bigquery-e2/lean/Expected.lean requests <descriptor set> cases/<file>.json <requests dir>
    <analyzer selftest の実行器> <wasm> run <requests dir> <answers dir>
    (formal/ で) lake env lean --run …/Expected.lean expected <descriptor set> cases/semantics.json <answers dir> results/lean-semantics.json
    (formal/ で) lake env lean --run …/Expected.lean dml cases/dml.json results/lean-dml.json
    python tools/module_values.py <descriptor set> cases/analyzer.json <answers dir> results/module-analyzer.json
    python tools/bq_compare.py setup|analyzer|semantics|dml|teardown . <state file>     # 開発用環境の中でのみ
    python tools/compare.py .

`bq_compare.py` は `FLOWTRACT_BQ_PROJECT`、`FLOWTRACT_BQ_DATASET`、`FLOWTRACT_BQ_PREFIX` を環境変数から読む。値をファイルに
書かないこと。状態ファイルは公開されない場所に置くこと。CI はこれを実行しない。
