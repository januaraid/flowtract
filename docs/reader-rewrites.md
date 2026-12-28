# 読み取りが自分で書くもの（一覧）

解析器の答えを意味の付いた木にするとき、Flowtract が答えに無い形を自分で書く所の一覧。フェーズ 20 の実装者の調査であり、承認されたものではない。
対象は `Translate.step` が通る経路、コミット `5b5a5c43`。探し方: `Scan.keyed`・`.grouping`・`.withExpr` を作る定義のすべて、`Tree.answerRule` の規則のうち
`Rule.build`・`Rule.check` で木を作るもの、`Tree.read` の前に答えを変える関数、`Tree/Script/` の各ファイルの先頭の説明。スクリプトの側（4 章）は、ファイルの説明と
`TrustBoundary.lean` の「Scripts」から集めたもので、証明の中身は読んでいない。

「独立の意味」は、書いた本体を使わずに、もとの SQL の形について述べた意味。「向き」の「失わない」は、もとの形に許される結果がどれも、書いた形にも許されること（健全性に要る向き）。「両方向」は、加えて、書いた形が余分な結果を許さないこと。
`read_written` は、読んだ木から答えを書き戻せることを述べる。書いた形の意味については何も述べない。

## 1. 独立の意味も定理も無いもの

`Scan.Ev` の `keyed` と `grouping` の規則は、本体の意味をそのまま走査の意味とする。したがって、独立の意味と定理が無ければ、本体の誤りをどの定理も見つけない。
この 2 つの規則を使うもののうち、`FOR SYSTEM_TIME AS OF` の版の名前（`timed`、3 章）には、独立の意味も定理も無い。ほかのものには、2 章の定理がある。

**2 章の定理は、どれも、走査 1 つについて、同じ入力の上で述べる。** 問い合わせの全体について、書いた本体での意味が、本体の無い意味に許される結果をすべて許すことは、まだ 1 つの定理になっていない。足した関数に契約が無いこと（`case_keys`・`case_flags`・`case_marks`）も、その定理につながっていない。

**これを 1 つの定理にする案**（実装者の案。まだ行っていない。`Sem.lean` を変えるので、ほかの作業と時期を合わせる）:

1. `Meaning` に、本体を読むか、独立の意味を使うかを表す項目 `said : Bool := false` を足す。いまの規則 `keyed`・`keyedErr`・`grouping`・`groupingErr` に `M.said = false` を求める。製品の意味 `meaning D w node` では、いまと同じ関係になる。
2. 同じ相互帰納の中に、`M.said = true` のときの規則を足す。GROUP BY・DISTINCT（`KeyGroups.Ev`）、集合演算（`SetGroups.Ev`）、PIVOT（`PivotGroups.Ev`）、窓関数（`Windows.Ev`）、GROUPING SETS（`GroupingSets.Ev`）の規則を、入れ子の無い形で書き、いまの定義と同じことを
   それぞれ補題で示す。
3. 定理: `said` を真にした意味で許される結果は、製品の意味でも許される。相互帰納で示す。ほかの規則はそのまま移り、上の 5 つでは、入力と式についての帰納の仮定に `keyedAggregate_all` などを当てる。前提は、読み取りの検査（`keysApart`・`setFits`・`pivotApart`・`windowsApart`・`groupingReasons`）が
   木のどこでも通っていることと、足した関数に契約が無いこと（`case_keys`・`case_flags`・`case_marks`・`case_totals`）で、どちらも製品の変換から出す。
4. 影響: `Sem.lean` の相互帰納は 150 の規則から成る。`keyed` か `grouping` の場合を持つ証明は 11 のファイルにあり、相互帰納の原理を直に使う証明は 3 つのファイル（ReferenceParts.lean、Wider.lean、Calls.lean）にある。


## 2. 独立の意味があるもの

| 書くもの | 定義 | 独立の意味 | 定理 | 向き・残り |
|---|---|---|---|---|
| `WITH(x AS …, …)` の式 | `withBody`（WithExpr.lean） | `With.Ev` | `withExpr_sound`・`withExpr_read`・`withExpr_direct` | 失わない |
| `GROUP BY`: 組を表す文字列をキーにし、列は `ANY_VALUE`（キーが FLOAT64・INTERVAL、またはそれを含む配列・STRUCT） | `readAggregate`・`keyedAggregate`（Keys.lean） | `KeyGroups.Ev`（KeyedMean.lean） | `keyedAggregate_all` | 失わない。列そのものでないキーも含む（`keyedOnce`）。列の番号を見分けられることは、読み取りが確かめる（`keysApart`。違えば断る）。足した 2 つの関数に契約が無いことは `Translate.case_keys`。組のどの値が表示されるかは観察に基づく仮定。読んだ木の中のどの走査も検査を通っていることは `read_as_written` |
| `UNION DISTINCT`・`INTERSECT DISTINCT`・`EXCEPT DISTINCT`: 入力の行を合わせた `GROUP BY`（同じ型の列があるとき） | `readSetOp`・`keyedUnion`・`keyedSources`（Keys.lean） | `SetGroups.Ev`（KeyedSet.lean） | `keyedSet_all` | 失わない。前提は、読み取りの検査 `setApart`（違えば断る）と、足した関数に契約が無いこと（`Translate.case_keys`・`case_flags`）。どの行の値が表示されるかは、同じ仮定 |
| `PIVOT`: 印を `HAVING MAX` にした `GROUP BY`（キーに同じ型の列があるとき） | `readPivot`・`Agg.marked`（Keys.lean） | `PivotGroups.Ev`（KeyedPivot.lean） | `keyedPivot_all` | 失わない。前提は、読み取りの検査 `pivotApart`（違えば断る）と、`Translate.case_keys`・`case_marks`。どの行の値が表示されるかは、同じ仮定 |
| ウィンドウ関数の `PARTITION BY`: 組を表す文字列の列（同じ型の列で分けるとき） | `readAnalytic`・`keyedAnalytic`（Keys.lean） | `Windows.Ev`（KeyedWindows.lean） | `keyedWindows_all` | 失わない。前提は、読み取りの検査 `windowsApart`（違えば断る）と、`Translate.case_keys`。独立の意味は、区画の列に、どの行も値を持つことを求める。変換できた入力ではいつもそうである（`partsValued_converted`。計画がエラーに会わないとき） |
| `GROUPING SETS`・`ROLLUP`・`CUBE`: 集合ごとの集約の `UNION ALL` | `groupingBody`（Grouping.lean） | `GroupingSets.Ev`（GroupingMean.lean） | `grouping_all`、項目の表す集合の `rollup_sets`・`cube_sets` | 失わない。前提は、読み取りの検査 `groupingReasons` が理由を挙げないことだけで、読んだ木では `read_as_written` が満たす |
| 条件の付いた `UNNEST` の結合 | `arrayOn`（ArrayOn.lean） | `Unnest.Ev` | `UnnestOn.arrayOn_all`、逆向きの `arrayOn_ok`・`arrayOn_error` | 両方向（エラーは、要素の数が INT64 を超える場合だけ増える） |
| 計算し直すと変わる項目の結合 | `againScan`・`againScanRule`（Again.lean、AgainPass.lean） | `Again.Ev` | `againScan_all`・`againJoin_all` | 失わない。書けない形は前提 `evaluationsPremise` |
| `TO_JSON_STRING` の引数の、ゼロの符号 | `drawnArgs`・`jsonArgument`（Read.lean、Signed.lean） | `Meaning.zeros` | `signedCall_ev`・`json_written` | 失わない |
| `PIVOT`・`UNPIVOT`・`TABLESAMPLE`・集合演算・`UNNEST`（変換の前。読み取りではない） | `Stmt.plain`（Plain.lean ほか） | `Stmt.Ev` | `Stmt.plain_ev` | 両方向 |
| 実体化ビューの、保存した値としない値 | `Stmt.answered`（Answered.lean） | 書いた列の意味 | `Stmt.answered_ev` | 両方向 |

## 3. 名前や形だけを変えるもの

本体は作らない。書き戻せることは `read_written` が述べる。変えた形が同じ意味であることは、公式の文書を根拠とする信頼で、定理は無い。
関係「答えが木を言う」の文面には、次を名前で挙げる。

| 変えるもの | 定義 | 根拠 |
|---|---|---|
| `MAX_BY(x, y)`・`MIN_BY(x, y)` → `ANY_VALUE(x HAVING MAX/MIN y)` | `Agg.byRead` | 公式の「Aggregate functions」が同義と書く |
| `BIT_AND` などの `mode => 'STRICT'` を外す | `Agg.values` | 核の関数が STRICT。ほかの値は断る |
| 書式・長さ・桁の付いた `CAST` → `$cast_format`・`$type_length`・`$type_digits` の呼び出し | `castExpr` | 関数の意味は名前の表にある |
| JSON の項目 → `$json_field` の呼び出し | `writtenCall` | 同上 |
| 評価のたびに変わる関数に、`GENERATE_UUID()` の引数を足す | `drawnArgs` | 同じ引数でも同じ値とは言わなくなるだけ |
| `FOR SYSTEM_TIME AS OF` → 時点の式を名前に持つ別のテーブル | `timed`（Past.lean） | 版の中身については何も言わない。名前が衝突しないことは `current_version` |
| 集合演算の列の対応、`WITH RECURSIVE` の語 → 走査の注記 | `matched`・`withQueries`・`recursiveOf` | 意味は変えない。`UNION ALL` でない再帰は断る |

`Tree.read` の前に、答えそのものを変えるもの。

| 変えるもの | 定義 | 在るもの | 残り |
|---|---|---|---|
| 文字列から計算された TIMESTAMP の定数、`FOR SYSTEM_TIME AS OF` の時刻、`PARTITION BY` のタイムゾーン | `stated`・`statedMsg`・`pastExpr`（Script/Zoned.lean） | `stated_tables`・`stated_structs`・`stated_congr`、変える所の一覧 `Restated` と、ほかを変えないこと `stated_rewritten` | 書き直した所に立つものは `AnewFrom` が述べる。それがもとの SQL と同じ意味であることは、公式の文書を根拠とする信頼 |
| 値の意味を持たない列の型 | `blinded`（Script/Blind.lean） | `blinded_same` | 漏れた列は、変換が断る |
| CREATE・INSERT などから問い合わせを取り出す | `createdQuery`（Created.lean） | 読むテーブルについての `createdQuery_tables`・`createdQuery_keeps`、取り出したものの関係 `AsksFor` と `stated_says` | |
| 場所、名前、設定などの、意味に使わない項目を外す | `unplaced`・`uncompared`・`undecorated` | 規則の表に根拠、名前の一覧 `leftOut` | |

読み取りが木に足し、答えの言わないもの（集約の引数の後ろに並べた ORDER BY のキーの式、長さや桁の付いた `CAST` の内側の `CAST` の型と数の定数の型、2 章の本体）は、木の条件
`Stmt.Written` が、それぞれの定義がほかの部分から作るものであることを求める。`AnswerSays` は、この条件を含む。

- 読んだ木は、どれもこの条件を満たす（`read_as_written`）。グループ化、集合演算、`PIVOT`、ウィンドウ関数の走査は、どの深さのものも、検査 `groupingReasons`・`setApart`・`pivotApart`・`windowsApart` を通っている。
- この条件のもとで、1 つの答えの言う問い合わせは 1 つしか無い（`says_unique`）。それは読んだ木である（`read_only`）。

読む前の書き直し（上の表の `stated`）は、書き直す所のすべてと、そこに立つものを述べる関係 `AnewFrom` で述べる（`Anew`・`Hidden`、Say/Anew.lean）。書き直した定数は、メッセージを作る
関数ではなく、木の式 `zonedCall` で述べる。値の意味を持たない列の型は、型の上の定義 `fineTy` と一致する（`finer_said`）。読み取りの行う書き直しは、この関係のとおりで（`anewFrom_iff`）、
1 つの答えの言う問い合わせは 1 つしか無く、読んだ木がそれである（`answer_unique`・`answer_only`）。テーブルを作る文の答えでも成り立つ。

**読み取りと共有するもの:** 文の字句の切り方（`textTokens`）、書き直さなくてよい文字列の判定（`harmless`）、値の意味を持たない列の行き先（`blindOf`・`links`）、定数でない
`FOR SYSTEM_TIME AS OF` の時点と `PARTITION BY` に使う `inZone`。後の 2 つは問い合わせの値ではない。テーブルを探す `tablesOf`、定数の場所と、そこの文字列
（`placeOf`・`textAt`）、定数の型の名前（`enumsIn`）、答えから先に外すもの（`withoutSyntax`）、時点の式の書き直し（`statedExpr`）も共有する。どの列を値の意味を持たない列としたかは、`step_answers_say` が、今回の入力から決まるもの（`Asked`）として述べる。

## 4. スクリプトの文を読むときに書くもの

定理の範囲は `TrustBoundary.lean` の「Scripts」に従う。ここでは残りだけを太字にする。

スクリプトの文は 2 段で読む。まず、答えをそのまま写した `RawStmt` にし、次に、それから文のすること（`Command`）を作る。

- 1 段目: 読めた文の答えは、その写しを公式の名前で言う（`raw_says`、規則についての `rawRule_says`。Say/Raw.lean）。INSERT・UPDATE・DELETE・MERGE・TRUNCATE・CREATE TABLE・CREATE FUNCTION・DROP・ASSERT・GRANT・REVOKE・ALTER の
  すべての項目について述べる。比べる答えは、下の表のうち、読む前に答えへ書き入れるもの（関数の本体、変数のテーブル、既定のタイムゾーン）を入れた後のもの。設定の値、既定の値、関数の署名と本体は、写しのまま述べる。
- 2 段目: INSERT・UPDATE・DELETE・MERGE・TRUNCATE について、文のすること（列と値の対応、MERGE の句の当たる行、書かれていない条件）を、読み取りの定義を使わずに述べ（`Change.Does`。Say/Does.lean）、読み取りの作るコマンドがそれであり、
  ほかに無いことを示した（`dml_does`・`does_unique`。文 1 つの読み取りの全体について `item_change`。Say/ItemDoes.lean）。文が値を与えない列の既定の値は、テーブルについて分かっているもの（`ScopeTable.defaults`）を使う（`DefaultIs`）。
  どの既定の値と制限がどの列のものかは、列の位置で述べる（`At`・`LimitIs`）。共有しているのは、値を列の桁数や丸め方に合わせる `Limit.rounded` と、変数の 1 行を足す `sourceWith`。CREATE TABLE・DROP TABLE・ASSERT も同じ（`Change.Makes`・`created`・`makes_unique`・`item_makes`。Say/Makes.lean）。作ったテーブルの列と、NOT NULL・長さ・桁数が、宣言のとおりに後の文から見えることも述べる。共有しているのは、列 1 つの制限の読み取り（`columnLimit`・`roundingOf`）、
  `Limit.rounded`、`pathName`、`likeWritten`、`Schema.reservedName`、`Scan.only`。**ALTER TABLE・DECLARE・SET と、文の後に覚えておくもののうち既定の値、分割、キー、期限については、まだ無い。**
- 1 つの答えの言う写しは、既定の値の意味を除いて 1 つだけで、読んだものがそれである（`raw_unique`・`raw_as_written`・`raw_only`。Say/RawOnly.lean）。答えの言わない部分は、問い合わせと同じく、読み取りの定義の作るものであることを求める
  （`RawStmt.Written`）。既定の値の写しは CREATE TABLE と ALTER の答えにあり、その意味は、読み取りの定義 `readDefault` が作る。**写し 1 つに意味が 1 つであることは示していない。**

| 書くもの | 定義 | 定理 | 残り |
|---|---|---|---|
| IF・CASE・RAISE の `ASSERT` と条件 | Script/Control・Aim | `Control.flat_permits`・`item_aimed`・`written_permits` | |
| ループの回の並び、FOR の行 | Script/Loops・Listed | `Control.loops_ok`・`for_round`・`for_unturned` | 回の順序 |
| `INTO`、`SET (a, b) = …` | Script/Fields | `item_into`・`fields_permits`・`layered_permits` | **INTO のために取っておく表が、読むときに問い合わせの行を持つこと** |
| 変数 → 1 行の表、関数の呼び出し → 本体 | Script/Variables・Inline | `item_rewritten`・`item_inner`・`step_calls_mean` | **タイムゾーンを決めたスクリプトでの、2 つの置き換えの合成** |
| DECLARE・SET → `CAST` の付いた問い合わせ | Script/Read | 値の書き方の `Reference.Assigns` | 同じ意味であることは信頼 |
| 既定のタイムゾーンの書き入れ | `inZone`（Script/Zoned.lean） | 関数の本体について `zonedB_both`・`step_calls_mean` | **文の全体について同じことを述べる定理は見つからなかった** |
| CALL の書き下し | `callPieces`・`backPieces` | 変数を戻すこと `call_restores` | **書き下しの全体** |
| `EXECUTE IMMEDIATE` の文 | `textPieces` | `hidden_unseen`・`visible_seen`。計算した文字列は `ASSERT` で確かめる | その文字列の構文 |
| ROLLBACK のための控えのテーブル | Script/Items | `WrittenItems.rollback` | |
| INSERT・UPDATE・DELETE・MERGE → 問い合わせ | Script/Steps・Updates | `Translate.step_statements` | |
| 列の長さと桁の制限 | `columnLimits`（Script/Limits・Inside） | `limited_all`・`limited_ev` | |
| 宣言したキーの検査、省いた列の既定値 | `Scope.keyChecks`・Script/Refilled | `keyCheck_assert`・`refilled_from` | |
| 期限で消える行 | `losses`・`loseRows`（Script/Fading・Lossy） | `Stmt.losses_ev`・`Target.lose_some` | |
| `copy_partitions` の代わりの MERGE | `Adapter.DbtUpdate.jobs`・Script/CopyForm | `copyForm?` と `Translate.CopyRows` | |

解析器が展開する関数（ANY TYPE の引数、本体に問い合わせ）は、Flowtract が書くものではなく、解析器への信頼に入る。

## 5. 順序の提案

1. 4 章の太字。
2. 読む前の書き直しで、読み取りと共有するもの（3 章の最後）。

## 6. 番号で書かれる値

解析器の答えでは、日付の単位、ROUND の丸め方、NORMALIZE の形、BIT_AND の mode が、名前でなく番号で届く。4 つとも、公式のソース（コミット
`2222014a4f44d99f2e2029f7fc315329ba451efd` の `datetime.proto`・`rounding_mode.proto`・`normalize_mode.proto`・`bitwise_agg_mode.proto`）と比べ、読み取りの使う 27 個の番号のどれにも違いは無かった。

- `Tree.officialNumbers` は、番号と公式の名前の一覧。`Tree.numberFault?` は、それを記述子集合と比べる。今の記述子集合にはこの 4 つのファイルが無いので、まだ `step` から呼べない。
- `Proto.Descriptors.checked` は、`descriptor.proto` の手書きの番号を確かめる。`step` が、実行ごとに 1 度呼ぶ（`Translate.checkBundle_says`。違えば、道具の失敗として終わる）。記述子集合を、それから作った表で復号し、公式の名前だけで読んだ宣言が、番号で読んだ宣言と同じことを求める。今の記述子集合で成り立つ。

記述子集合は `analyzer/BUILD.bazel` の独立したターゲットで、WebAssembly のモジュールを作り直さずに広げられる。`descriptor_set` の `deps` を次の 5 つにし、`//:descriptor_set` だけを作る
（`DO_NOT_TRACK=1` を付ける）。その後に `analyzer/bundle.sha256` と `Pinned.lean` の記述子集合の SHA-256 を直す。

```
"@googlesql//googlesql/local_service:local_service_proto",
"@googlesql//googlesql/public/functions:datetime_proto",
"@googlesql//googlesql/public/functions:normalize_mode_proto",
"@googlesql//googlesql/public/functions:rounding_mode_proto",
"@googlesql//googlesql/public/functions:bitwise_agg_mode_proto",
```

予想は 42 ファイル、480,315 バイト、SHA-256 `2f8ef1386132f005c3085a05b799f6869f0f37cfdc2dae8955d2d51ba5f8c48f`。今の集合の後ろに、protoc で作った 4 ファイルをつないだものから計算した
**予想であり、Bazel では作っていない**。この予想の集合では、`numberFault?` は違いを答えない。
