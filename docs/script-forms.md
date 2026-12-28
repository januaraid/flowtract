# 受け付けるスクリプトの形と、書かれたままの意味との対応の証明の状態

## 一覧（形式仕様から作る）

次の表は、`Flowtract.Translate.formsTable` から作る（`formal/scripts/WriteTables.lean`）。読み取りの、スクリプトの部分の構成子（`Shape`、`Control.Prog`）のどれにも、形が付いていて、構成子を足すと、形を決めるまでビルドが通らない。
`formal/scripts/verify.sh commit` が、この文書の表と比べる。「渡された変換について済」は、`step_said_run` の受け付ける場所と同じであることを証明している（`partRole_form`）。そのほかの状態は、手で書いたものである。

<!-- forms -->
| 形 | 状態 | 条件か、足りないもの |
|---|---|---|
| SELECT、INSERT、UPDATE、DELETE、MERGE、TRUNCATE | 渡された変換について済 | 1 つの文として読んだもの。キーや既定の値の検査が付いて、いくつもの文になるものは、条件を仮定して済 |
| CREATE、DROP、ALTER など | 渡された変換について済 | 1 つの文として読んだ CREATE と DROP。CREATE FUNCTION と、読む文の無いもの（GRANT、SET OPTIONS）は、条件を仮定して済。列を変える ALTER も、列の型のどれにも値の意味があるなら、条件を仮定して済 |
| ASSERT など | 渡された変換について済 |  |
| IF、ELSEIF、CASE WHEN の条件 | 渡された変換について済 |  |
| RAISE | 渡された変換について済 | 伝える文言は、区別しない |
| IF、CASE による分岐 | 渡された変換について済 | どちらの部分も、この表の「渡された変換について済」の形だけか、必ず失敗するもの |
| BEGIN … EXCEPTION WHEN ERROR | 条件を仮定して済 | ハンドラーが必ず失敗するものだけ。普通に終わりうるハンドラーは、断る |
| FOR … IN | 条件を仮定して済 | 行に FLOAT64 があるものは、断る |
| WHILE、LOOP、REPEAT | 条件を仮定して済 |  |
| DECLARE | 渡された変換について済 | 名前 1 つに、値を入れる文を 1 つ読む。配列、配列や STRUCT の中の長さや桁数の制限、変数の型と違う型の定数は、条件を仮定して済。FLOAT64 を含む変数は、断る（0 の符号が失われるため） |
| SET x = e | 渡された変換について済 | DECLARE と同じ |
| SET (x, y) = e | 条件を仮定して済 |  |
| CASE x の x | 条件を仮定して済 |  |
| CASE x WHEN v の比較 | 条件を仮定して済 |  |
| 繰り返しの条件 | 条件を仮定して済 |  |
| FOR の 1 回分の行 | 条件を仮定して済 |  |
| 行の無い FOR | 条件を仮定して済 |  |
| BEGIN … END の終わり | 条件を仮定して済 |  |
| EXECUTE IMMEDIATE | 条件を仮定して済 | 計算できる文字列だけ。INTO の列は、変数と同じ型だけ（違えば断る）。契約によるものは、未証明 |
| スクリプトの作る手続きの CALL の始まり | 条件を仮定して済 | 既定の時間帯を設定した後のものは、断る |
| その終わり | 条件を仮定して済 |  |
| 外の手続きの CALL（契約による） | 未証明 | 契約の効果を、書かれた処理と比べる定理が無い |
| CREATE OR REPLACE PROCEDURE | 条件を仮定して済 |  |
| BEGIN TRANSACTION と COMMIT | 条件を仮定して済 | 中の CREATE と DROP は、一時テーブルのものだけ（ほかは断る） |
| BEGIN TRANSACTION と ROLLBACK | 条件を仮定して済 | 同上 |
| SET @@time_zone = e | 条件を仮定して済 | 定数だけ。計算した時間帯は、未証明 |
| 最後の RETURN | 条件を仮定して済 | 呼び出した手続きの中のものは、断る |
| 分岐の部分と RAISE の場所の印 | 条件を仮定して済 | 文ではないので、読むものは無い |
| ほかの文 | 断る |  |
<!-- forms end -->

「渡された変換について済」の定理の前提: 1 つのジョブであること。スクリプトがテーブルの写しで働かないこと（警告 `works_on_copy` に載らないこと）。スクリプト自身か前のノードの書いた行が、文と文の間に期限で消える実行は、書かれたスクリプトの意味に無い。前の文より早い時刻が、後の文に与えられないこと。前後の文が書くほかのテーブルを、その間にほかの者が変えないこと（`Delivered.Moments`。読むだけの入力は、文と文の間に変わってよい）。1 つの文を 1 つの文として読んだこと。書かれたスクリプトの時刻と外の答えが、製品の 1 つの世界のものであること。
読むビューが、書くテーブルに依存しないこと（`World.Still`）。パイプラインが失敗しえないこと（検証が成立したときに成り立つ）。
結論に例外は無い。検証の対象にした文の並びが失敗しえないなら、書かれたスクリプトの成功する実行はどれもその並びに許され、書かれたスクリプトは失敗しない。書かれたスクリプトの実行が、許される結果の 1 つも無い文に着くとき（`Outcome.unknown`）は、成功にも失敗にも数えず、何も述べない。
スクリプトの文のノードの名前が、前のノードの名前と違うことは、前提ではない。変換が、プロジェクトのノードについて確かめる（`Stages.signed`、`step_lines_run`）。通らないのは、ほかのノードの名前に `@` と番号（か `@after@` と番号）を付けた名前のノードだけである。

## 形ごとの詳しい状態（手で書いたもの）

出どころ: 制御は `statementFlow`、`loopFlow`、`ladder` の分岐と `Shape`、条件の下での拒否は `Cut.allowed`、文は `RawStmt`、`RawAction`、`RawStmt.commands`、書き換えは `Cut.pieces`、`Script.Item.steps`。一覧に漏れが無いことは証明していない。

状態の記号:

- **済**: `Matched` に構成子があり、`straight_sim` が述べる（下の「どの形にも付く条件」のもとで）
- **済\***: `Matched` に構成子があるが、足りないものの欄の条件のもとでだけ述べる
- **葉**: 参照の意味（`Code`）には規則があるが、`Matched` に構成子が無い
- **定義**: 参照の側に、書かれたままの文を表す定義が無い。いまの `Code` では、Flowtract が作り直した後の `Command` を書くしかない

「済」は、読んだ木（`Stmt`、`Command`）と書かれた文の対応を仮定した上でのものである。渡された変換が `Matched` を満たすことは、上の表の「渡された変換について済」の形についてだけ証明した。

## 制御

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 空の並び、文の並び | `Prog.done`、`append` | 済 | |
| `BEGIN … END` | `Shape.close` | 済 | |
| `BEGIN … EXCEPTION WHEN ERROR` で、ハンドラーが必ず失敗するもの | `Prog.guarded` | 済 | |
| 普通に終わりうるハンドラー | `Flow.flat` が断る | 断る | 受け付けていないので、証明するものは無い |
| `IF`、`ELSEIF`、`ELSE`、`CASE WHEN c` | `Prog.ifs`、`Shape.test none` | 済 | |
| `CASE x WHEN v` | `Shape.subject`、`Shape.test (some _)` | 済 | 条件は、`x` を入れた変数と `v` の比較 |
| `RAISE`（`USING MESSAGE` も） | `Prog.raise` | 済 | |
| `RETURN`（最後に実行する文だけ） | `Shape.leave` | 済\* | 一番外側だけ（`Code.trail`）。手続きの中の RETURN は、参照ではスクリプトの全体を終えてもよく、読んだ側にはそれが無いので、断る。両方を扱うことは、未完了 |
| `WHILE c DO` | `Prog.loop`、`Shape.turn` | 済 | 書いた回数で足りなければ、読んだ側が失敗しうる |
| `LOOP`（中に `IF c THEN BREAK; END IF` が 1 つ） | 同上、`exitIn` | 済 | 同上 |
| `REPEAT … UNTIL c` | 同上 | 済 | 同上 |
| `FOR x IN (SELECT … FROM UNNEST([…]))`、`GENERATE_ARRAY` | `Prog.each`、`Shape.row` | 済\* | 行の並びが、どの時刻にも同じこと。行に FLOAT64 があるものは、断る。渡された変換について行の並びを示す部品は `Tree.for_round` |
| 行が 0 の `FOR` | `Shape.unturned` | 済 | |
| ラベル、ほかの `BREAK`、`CONTINUE` | — | 断る | |

## 変数とシステム変数

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| `DECLARE x …`（型、既定の値の有無によらない） | `Shape.declare [x]` | 済 | |
| `DECLARE x, y …` | `Shape.declare` | 済 | 名前 1 つに、値を入れる文を 1 つ読む（`Stmt.only`、`Reference.GivesOne`）。名前ごとに、値も時刻も違ってよい |
| 繰り返しの回ごとに書き直された、同じ `DECLARE`（ほかの同名の `DECLARE` は断る） | `Scope.holdsAll` | 葉 | ブロックを出た変数と同じ名前の表が残ること |
| `SET x = e` | `Shape.set` | 済 | |
| `SET (x, y) = (e, f)`、`STRUCT(…)`、`(SELECT AS STRUCT …)` | `Shape.fields`、`Scope.fieldsQuery` | 済\* | 読んだ問い合わせが値を分けること（`Splits`）を、渡された変換について示すこと。部品に `Tree.fields_permits` |
| `SET @@time_zone = e` | `Shape.zone`、`Scope.inZone`、`holdZone` | 済\* | 定数だけ。前提は、その名前を BigQuery が知っていること（`World.isZone`）。計算した時間帯（`holdZone`）は葉 |

## EXECUTE IMMEDIATE と CALL

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 計算できる文字列（問い合わせだけのものも） | `textPieces` | 済\* | 前提は、`World.read` の答えが、読んだ文であること（文字列から文への対応は、解析器の答えとしてしか与えられない）。文字列の中で関数を作るときは、後に残るかどうかが書かれていないので、含まれない |
| `USING`（`?`、`@名前`） | `holders` | 済 | `LIMIT` の数を確かめる ASSERT も含む（`Tests`）。ASSERT の条件に結果があることは前提 |
| `INTO x` | `intoPieces`、`ItemKind.into` | 済\* | 列の型は、変数の型と同じでなければ断る（4）。公式文書は同じ型を求め、違う型のとき、変換するか失敗するかを述べていない（観測では、INT64 から FLOAT64 は変換し、試したほかの組は失敗した） |
| `INTO x, y` | 同上 | 済\* | 同上。変数に配列と FLOAT64 が無いこと（どちらも読み取りが断る） |
| 文字列が `SET @@time_zone` | `zoneItem` | 済\* | `SET` と同じ。時間帯は、その後に残る。公式文書が、同じスクリプトの中で前に設定した時間帯は、すべての日付と時刻の式に及ぶと述べる（観測も同じ） |
| 計算できない文字列（契約） | `effectPieces` | 葉 | 参照は、`World.read` か `World.outside` の 1 つの効果。読んだ側は、ASSERT、代入、`CREATE OR REPLACE`、中身の入れ替えの並び。契約が満たされることから、並びが効果を許すことを導く |
| スクリプトの作る手続きの `CALL` | `Shape.call`、`back` | 済\* | 既定の時間帯が設定されていないこと（本体が、設定する前の時間帯で始まることも、参照は許す）。設定した後の CALL と、手続きの中の設定は、読み取りが断る（4）。本体が関数を作らず、時間帯を変えないこと。`OUT` と `INOUT` に配列が無いこと |
| 外の手続きの `CALL`（契約） | `Shape.outside`、`effectPieces` | 葉 | 契約のある EXECUTE IMMEDIATE と同じ |
| `CREATE OR REPLACE PROCEDURE` | `Shape.defined` | 済\* | 前提は、本体の検査で断られないこと（`World.refuses`）。下の「失敗の扱い」 |

## トランザクション

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| `BEGIN`、`COMMIT` | `Shape.transaction _ none` | 済\* | 始まりと終わりが同じ並びにあるもの。中の現在時刻は始まりのもの。中の、永続するものへの DDL は、読み取りが断る。`DROP TABLE` は、1 つの部分だけの名前（一時テーブル）のものだけを受け入れる |
| `BEGIN … ROLLBACK` | `Shape.transaction _ (some _)` | 済\* | 上に加えて、始まりにテーブルにある行が、読み取った列に合うこと（`Undoes.rows`）と、前からある変数、関数、既定の時間帯を中で変えないこと。後の二つは読み取りが確かめる |

## テーブルについての文

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 問い合わせ、`ASSERT` | `query`、`assert` | 済 | |
| `INSERT`、`UPDATE`、`DELETE`、`MERGE`、`TRUNCATE` | `insert` など | 済 | 書かない列の既定の値は、読むときに入れる。`UPDATE … FROM` は、`MERGE` として読む。どちらも読んだ木の側にあり、対応は述べていない |
| `CREATE TABLE … AS`、列だけの `CREATE TABLE`（`TEMP`、`OR REPLACE`、`IF NOT EXISTS`） | `create` | 済 | `IF NOT EXISTS` も `Step.Ev` にある |
| `CREATE TABLE LIKE`、`COPY`、`CLONE` | `create` | 済 | 問い合わせに直した後の `Command` について |
| クエリの前の文が、ノード自身のテーブルを `CREATE TABLE IF NOT EXISTS` で作るスクリプト | `parted`、`freshScript`、`rebuildScript` | 済 | テーブルが実行の前に無い場合と在る場合を、別のスクリプトとして読む。`step_said_run`、`step_live_run`、`step_branches_run` は、どちらの場合のものも含む（`Chosen` の `first`、`again`、`fresh`、`rebuild`）。1 つのジョブで送られることは、ほかと同じく要る。dbt の `pre-hook` は別のジョブなので、書かれたスクリプトから始まる定理（`step_said_run`、`step_live_run`）は述べず、答えの警告（`several_jobs`）が名前を挙げる |
| `DROP TABLE [IF EXISTS]` | `drop` | 済 | |
| 前のジョブで終わった一時テーブルと同じ名前を作るか消す文 | `Scope.ended` | 済\* | 先に付く静かな DROP について、同上 |
| 1 つの文から複数の `Command` になるもの（キーの検査、既定の値の検査が付く文） | `keyChecks`、`RawStmt.checks` | 済\* | 読んだ文の並びが書かれた文のすることをすること（`Covers`）を、渡された変換について示すこと |
| `CREATE FUNCTION`（SQL、一時的なものも） | `function`、`Scope.functionOf` | 済\* | 作る文は済み。後に残る関数の前提は、本体の検査で断られないこと。呼び出しを本体に置き換えることは、式ごとの条件（`VarTypes.Sees`）で、渡された変換について示すことは残る。部品に `Tree.item_rewritten`、`item_inner` |
| `CREATE TEMP FUNCTION … LANGUAGE js`（契約） | 同上 | 葉 | 契約の関数としての意味 |
| `ALTER TABLE` の列の追加、削除、改名、型の変更 | `alter`、`Scope.alterOf` | 済\* | 書かれた文の意味は `Altered`（ReferenceAlter.lean）。読んだ文（内容を作り直す `CREATE OR REPLACE TABLE`、変わらなければ無し）がそのすることをすることは `altered_read`、読み取りとの結び付きは `alterOf_replaced`、葉は `sim_altered`。条件: 前後のどの列の型にも値の意味があること、`W.refuses` でないこと、トランザクションの外であること |
| `ALTER TABLE` の既定の値、NOT NULL、キー、`SET OPTIONS`（列の設定も）、`ALTER VIEW SET OPTIONS` | `alter`、`options` | 済\* | 読んだ文は無い。前提は、渡した一覧に挙がる文が成功すること（`World.Confirmed`）。既定の値などを後の文が使うことは、読んだ木の側にある |
| `GRANT` | `access false` | 済\* | 同上。トランザクションの中は、読み取りが断る |
| 契約のある処理が行だけを変えるテーブル | `ItemKind.refill` | 葉 | 契約の効果の一部。部品に `item_refilled` |

## どの形にも付く条件

「済」の形にも、次のどれかに当たるものは、まだ含まれない。

1. 関数の本体が別の関数を呼ぶとき（`VarTypes.Sees` を示していない）。
2. 関数の本体がテーブルを読むとき。
3. なし（変数の型が FLOAT64 を含むものは、読み取りが断る。`arrayInside`。変数の表に書くと `-0` が `0` になり、BigQuery の変数では符号が残るため）。
4. NULL の配列が入りうる変数と、文書が型変換を定めていない組（`Takes`）。
5. 契約の関数と、結果が全部は決まらない組み込み関数（`Core.BuiltinFn.rests`）を使うとき。`World.Agrees` は使えず、`timely_all` で述べる。
6. 読むビューが、スクリプトの書くテーブルに依存するとき（`World.Still`）。
7. 参照に結果の無い文に行き着く実行（`Outcome.unknown`）。
8. 期限で消える行、ほかの者も書くテーブルの写し（P1-3 で扱う）。

## 失敗の扱い

参照が許す失敗を、読んだ文がまったく持たない形がある。扱いは次のとおり。

- 行も列も変えないので読まない文（`GRANT`、`SET OPTIONS`、`ALTER` の一部）: 参照では「失敗するか、何もしない」とする（`Code.passed`）。前提は `World.Confirmed` で、渡した前提の文が挙げる文についてだけ、成功すると言う。一覧に無い文については、何も言わない（`sim_passed`）。`REVOKE` は、読み取りが断る。
- `CREATE PROCEDURE`、`CREATE FUNCTION`: スクリプト自身が決めることは、意味の側で述べる（`Made`、`Creates`）。実行の前の状態が決めることを前提にする形は無い。後に残るものを作る文では、読み取りが OR REPLACE のものだけを受け入れ、`CREATE PROCEDURE p` と `CREATE FUNCTION p.d.f` を断るからである。このため、前の実行が残したもので 2 回目の実行が失敗することも無い。残るのは、BigQuery が本体を調べて断ることで、SQL が正しいという前提に当たる。
- 行を変える文の成功は、前提にしない。
