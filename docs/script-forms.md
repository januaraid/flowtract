# 受け付けるスクリプトの形と、書かれたままの意味との対応の証明の状態

## 一覧（形式仕様から作る）

次の表は、`Flowtract.Translate.formsTable` から作る（`formal/scripts/WriteTables.lean`）。読み取りの、スクリプトの部分の構成子（`Shape`、`Control.Prog`）のどれにも、形が付いていて、構成子を足すと、形を決めるまでビルドが通らない。
`formal/scripts/verify.sh commit` が、この文書の表と比べる。「渡された変換について済」は、`step_said_run` の受け付ける場所と同じであることを証明している（`partRole_form`）。そのほかの状態は、手で書いたものである。
どの形の「済」にも、下の「どの形にも付く条件」が付く。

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
| DECLARE | 渡された変換について済 | 名前 1 つに、値を入れる文を 1 つ読む。配列の変数も含む（NULL の配列は、NULL のままと空の配列の両方を許す）。配列や STRUCT の中の長さや桁数の制限、変数の型と違う型の定数は、条件を仮定して済。FLOAT64 を含む変数は、断る（0 の符号が失われるため） |
| SET x = e | 渡された変換について済 | DECLARE と同じ |
| SET (x, y) = e | 条件を仮定して済 |  |
| CASE x の x | 条件を仮定して済 |  |
| CASE x WHEN v の比較 | 条件を仮定して済 |  |
| 繰り返しの条件 | 条件を仮定して済 |  |
| FOR の 1 回分の行 | 条件を仮定して済 |  |
| 行の無い FOR | 条件を仮定して済 |  |
| BEGIN … END の終わり | 条件を仮定して済 |  |
| EXECUTE IMMEDIATE | 条件を仮定して済 | 計算できる文字列だけ。INTO の列は、変数と同じ型だけ（違えば断る）。契約によるものは、未証明 |
| スクリプトの作る手続きの CALL の始まり | 条件を仮定して済 | 既定の時間帯を設定した後のものと、OUT か INOUT の引数が配列のものは、断る |
| その終わり | 条件を仮定して済 |  |
| 外の手続きの CALL（契約による） | 未証明 | 契約の効果を、書かれた処理と比べる定理が無い |
| CREATE OR REPLACE PROCEDURE | 条件を仮定して済 |  |
| BEGIN TRANSACTION と COMMIT | 条件を仮定して済 | 中の CREATE と DROP は、一時テーブルのものだけ（ほかは断る） |
| BEGIN TRANSACTION と ROLLBACK | 条件を仮定して済 | 同上 |
| SET @@time_zone = e | 条件を仮定して済 | 定数だけ。計算した時間帯は、証明ができるまで断る |
| 最後の RETURN | 条件を仮定して済 | 呼び出した手続きの中のものは、断る |
| 分岐の部分と RAISE の場所の印 | 条件を仮定して済 | 文ではないので、読むものは無い |
| ほかの文 | 断る |  |
<!-- forms end -->

「渡された変換について済」の定理の前提: 1 つのジョブであること。スクリプトがテーブルの写しで働かないこと（警告 `works_on_copy` に載らないこと）。書かれたスクリプトの周りで期限によって消える行（`World.gone`）が、期限のあるテーブルの、期限を過ぎた行であること（`Overdue`。写しで働きうるノードでは、消える行の無いこと）。前のノードの書いた行と、スクリプトの前から在る行が、文と文の間に期限で消える実行は、述べない。前の文より早い時刻が、後の文に与えられないこと。前後の文が書くほかのテーブルを、その間にほかの者が変えないこと（`Delivered.Moments`。読むだけの入力は、文と文の間に変わってよい）。1 つの文を 1 つの文として読んだこと。書かれたスクリプトの時刻と外の答えが、製品の 1 つの世界のものであること。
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
| `SET @@time_zone = e` | `Shape.zone`、`Scope.inZone` | 済\* | 定数だけ。前提は、その名前を BigQuery が知っていること（`World.isZone`）。計算した時間帯は、一時的に断る（下の「一時的に断る形」） |

## EXECUTE IMMEDIATE と CALL

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 計算できる文字列（問い合わせだけのものも） | `textPieces` | 済\* | 前提は、`World.read` の答えが、読んだ文であること（文字列から文への対応は、解析器の答えとしてしか与えられない）。文字列の中で関数か手続きを作るものは、一時的に断る |
| `USING`（`?`、`@名前`） | `holders` | 済 | `LIMIT` の数を確かめる ASSERT も含む（`Tests`）。ASSERT の条件に結果があることは前提 |
| `INTO x` | `intoPieces`、`ItemKind.into` | 済\* | 列の型は、変数の型と同じでなければ断る（4）。公式文書は同じ型を求め、違う型のとき、変換するか失敗するかを述べていない（観測では、INT64 から FLOAT64 は変換し、試したほかの組は失敗した） |
| `INTO x, y` | 同上 | 済\* | 同上。変数に配列と FLOAT64 が無いこと（どちらも読み取りが断る） |
| 文字列が `SET @@time_zone` | `zoneItem` | 済\* | `SET` と同じ。時間帯は、その後に残る。公式文書が、同じスクリプトの中で前に設定した時間帯は、すべての日付と時刻の式に及ぶと述べる（観測も同じ） |
| 計算できない文字列（契約） | `effectPieces` | 済\* | 書かれた文を、契約の 1 つの効果（`World.outside`）を持つ処理として述べる。補題 `outside_matched` と、読んだ文から条件を計算する検査 `servesB`（`Said/Outside.lean`、`Said/Serves.lean`）。前提は、処理が契約のとおりにすること（`World.Keeps`。外で確かめる）、トランザクションが開いていないこと、既定の時間帯が設定されていないこと。引数と、値を受け取る変数に、配列と FLOAT64 が無いこと。残り: 渡された変換が `servesB` に合うこと。`Says` の構成子。`flowtract_into_…` の名前の一時テーブルを、変数のテーブルと同じに扱うこと |
| スクリプトの作る手続きの `CALL` | `Shape.call`、`back` | 済\* | 既定の時間帯が設定されていないこと（本体が、設定する前の時間帯で始まることも、参照は許す）。設定した後の CALL と、手続きの中の設定は、読み取りが断る（4）。本体が関数を作らず、時間帯を変えないこと。`OUT` と `INOUT` に配列が無いこと |
| 外の手続きの `CALL`（契約） | `Shape.outside`、`effectPieces` | 済\* | 契約のある EXECUTE IMMEDIATE と同じ |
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
| `DROP TABLE [IF EXISTS]` | `drop` | 済 | |
| 前のジョブで終わった一時テーブルと同じ名前を作るか消す文 | `Scope.ended` | 済\* | 先に付く静かな DROP について、同上 |
| 1 つの文から複数の `Command` になるもの（キーの検査、既定の値の検査が付く文） | `keyChecks`、`RawStmt.checks` | 済\* | 読んだ文の並びが書かれた文のすることをすること（`Covers`）を、渡された変換について示すこと |
| `CREATE FUNCTION`（SQL、一時的なものも） | `function`、`Scope.functionOf` | 済\* | 作る文は済み。後に残る関数の前提は、本体の検査で断られないこと。呼び出しを本体に置き換えることは、渡された変換のどの文についても示した（`step_functions_said`、`step_makes_said`）。ただし、本体が別の関数を呼ぶものと、既定の時間帯を設定した後は、含まない |
| `CREATE TEMP FUNCTION … LANGUAGE js`（契約） | 同上 | 済\* | `CREATE FUNCTION` と同じ。契約の述べること（同じ結果、失敗しないことなど）より多くは使わない。計算した引数が `WITH(…)` に包まれる呼び出しは、含まない |
| `ALTER TABLE` の列の追加、削除、改名、型の変更 | `alter`、`Scope.alterOf` | 済\* | 書かれた文の意味は `Altered`（ReferenceAlter.lean）。読んだ文（内容を作り直す `CREATE OR REPLACE TABLE`、変わらなければ無し）がそのすることをすることは `altered_read`、読み取りとの結び付きは `alterOf_replaced`、葉は `sim_altered`。条件: 前後のどの列の型にも値の意味があること、`W.refuses` でないこと、トランザクションの外であること |
| `ALTER TABLE` の既定の値、NOT NULL、キー、`SET OPTIONS`（列の設定も）、`ALTER VIEW SET OPTIONS` | `alter`、`options` | 済\* | 読んだ文は無い。前提は、渡した一覧に挙がる文が成功すること（`World.Confirmed`）。既定の値などを後の文が使うことは、読んだ木の側にある |
| `GRANT` | `access false` | 済\* | 同上。トランザクションの中は、読み取りが断る |
| 契約のある処理が行だけを変えるテーブル | `ItemKind.refill` | 済\* | 契約の効果の一部として、`outside_matched` に含む。条件は、契約による `CALL` と同じ |

## どの形にも付く条件

「済」の形にも、次のどれかに当たるものは、まだ含まれない。

1. 関数の本体が別の関数を呼ぶとき（検査 `functionsB` が受け付けない）。
2. 関数の本体がテーブルを読むとき。
3. なし（変数の型が FLOAT64 を含むものは、読み取りが断る。`arrayInside`。変数の表に書くと `-0` が `0` になり、BigQuery の変数では符号が残るため）。
4. 文書が型変換を定めていない組（`Takes`）。NULL の配列は、含む。変数に入れると、NULL のままか、空の配列になり、どちらになるかは入れるたびに決まるとして、書かれた文の意味（`Stored`）も、読んだ文の意味（`Rests`、`heldValue`）も、両方を許す。
5. 契約の関数と、結果が全部は決まらない組み込み関数（`Core.BuiltinFn.rests`）を使うとき。式の意味は `functions_matched` が含む。実行の全体は、`World.Agrees` が使えず、`timely_all` で述べる。
6. 読むビューが、スクリプトの書くテーブルに依存するとき（`World.Still`）。
7. 参照に結果の無い文に行き着く実行（`Outcome.unknown`）。
8. 前のノードの書いた行か、スクリプトの前から在る行が、文と文の間に期限で消える実行と、ほかの者も書くテーブルの写し（P1-3 で扱う）。
9. なし（トランザクションの中で期限を過ぎる行は、含む。始まりの前と終わりの後には消えてよく、中では消えない。中で消えないことは、公式文書のスナップショット分離から取った。この場合を名指しする文は無いので、`transactionNote` が、確かめることとして挙げる）。

## 失敗の扱い

参照が許す失敗を、読んだ文がまったく持たない形がある。扱いは次のとおり。

- 行も列も変えないので読まない文（`GRANT`、`SET OPTIONS`、`ALTER` の一部）: 参照では「失敗するか、何もしない」とする（`Code.passed`）。前提は `World.Confirmed` で、渡した前提の文が挙げる文についてだけ、成功すると言う。一覧に無い文については、何も言わない（`sim_passed`）。`REVOKE` は、読み取りが断る。
- `CREATE PROCEDURE`、`CREATE FUNCTION`: スクリプト自身が決めることは、意味の側で述べる（`Made`、`Creates`）。実行の前の状態が決めることを前提にする形は無い。後に残るものを作る文では、読み取りが OR REPLACE のものだけを受け入れ、`CREATE PROCEDURE p` と `CREATE FUNCTION p.d.f` を断るからである。このため、前の実行が残したもので 2 回目の実行が失敗することも無い。残るのは、BigQuery が本体を調べて断ることで、SQL が正しいという前提に当たる。
- 行を変える文の成功は、前提にしない。

## 一時的に断る形

証明が無いので、いまは断る（4）形である。どれも、要求からは外さない。証明ができたら、断ることをやめる。

| 形 | 断る所 | 証明に足りないもの | 避け方 |
|---|---|---|---|
| 定数の名前でない値への `SET @@time_zone` | `zoneComputed`（`Script.Item.steps`） | `Matched.zone` は、どの時刻にも同じ値の時間帯だけを扱う。計算した値を変数に持つ読み方（`ZoneSet.held`）が、書かれた時間帯で計算するのと同じであること | 名前を定数で書く。必要な関数に、時間帯を引数で渡す |
| `OUT` と `INOUT` の引数が配列の手続きの `CALL` | `scalarOut`（`callPieces`） | 変数が NULL の配列を保つか、空の配列にするかを、公式文書が述べていないので、書かれた文の意味も、読んだ文の意味も、両方を許す。手続きの終わりに写す並びが、書かれた `CALL` のすることを許すことの証明が要る | 配列でない引数にする。手続きの中で、一時テーブルに入れる |
| 関数か手続きを作る、計算した `EXECUTE IMMEDIATE` の文字列 | `Dynamic.makesRoutine`（`textPieces`。前から断っている） | 文字列の中で作ったものが、後に残るかどうかが、公式文書に無い | 文字列にせずに書く |

## 形ごとの証明の分担

1 つの形を、ほかの形のファイルに触れずに証明するための決まりと、形ごとの作業である。大きさや見込みは、実装者の見積もりで、確かめたものではない。

### 決まり

- 広げる定理は `step_said_run`（`Translate/ReferenceSaid.lean`）で、受け付ける形は `Says`（`Tree/Script/ReferenceSaid.lean`）の構成子である。この 2 つと、`covered`、`partRole`、`ScriptForm.state` は、P1-7 の担当だけが変える。
- 形の担当は、新しいファイル `Tree/Script/Said/<形>.lean` に、次の 3 つを書く。
  1. **形の条件** `<Form>`。構文木の場所、読んだ文（`Reading`）、見えるもの（`Scene`）だけから計算できる事実で述べる。関数の意味（`Meaning`）と実行についての条件を置かない。名前は、対応する `Matched` の構成子が求める条件のうち、計算で決まるものと同じにする。
  2. **補題** `<form>_matched`。結論は、1 つの場所か、続いた場所の並びについての `Matched W S P rd wr Can (places α) Γ code f Γ'`。前提は、`<Form>` と、`said_matched` の `hC`（どの場所でも、`W` のどの時刻の意味も選べる）、`hL`（制限を当てはめる関数の意味）、場所ごとの `Reading.Uses`、中に文の並びがあるなら、その並びについての `Matched`。`Γ` は、変数だけのものに限らず、どの `Scene` についても述べる。
  3. **検査** `<form>B` と、`<form>B … = true → <Form> …`。読んだものから、形に当たるかを計算する。どの実行も述べない形になっていないことを、`<form>B` が真になる 1 つの例で確かめる（例は残さない）。
- 渡された変換が `<Form>` を満たすことは、`Translate/Said/<Form>.lean` に、`step` が渡したものについて述べる。変換が確かめていないことが要ると分かったら、確かめを足す場所と、断る理由の文を書いて知らせる。
- `Says` の構成子、`said_matched` の場合、`covered` の場合は、P1-7 の担当が、上の 3 つから 1 行ずつ足す。`Says` は、`Scene`（変数、関数、手続き、時間帯、開いているトランザクション）を見る。計算で確かめる `covered` は、まだ変数だけを見るので、関数を作る形を足すときに、P1-7 の担当が広げる。

形を足すときに触れるのは、次の所だけである。

| 足すもの | ファイル（`formal/Flowtract/GoogleSql/Tree/Script/`） | 付ける所 |
|---|---|---|
| 新しい形の構成子 | `ReferenceSaid.lean` の `Says` | 1 つの形に構成子 1 つ。前後の `Scene` と、`<Form>` と、続き `Says … Γ' q p r Γ''` を取る |
| その場合の証明 | 同じファイルの `said_matched` | 1 行。`<form>_matched` を当てる |
| 書かれたスクリプトの終わり | 同じファイルの `Says.trail` | 1 行。RETURN のほかは、`Code.trail` が変えない |
| 計算で確かめる検査 | 同じファイルの `covered` と、その正しさ `covered_said` | 無くてもよい。読んだものだけから、`Says` を満たす `code` があることを計算する。製品の経路では使わない |
| 場所の役目 | `Translate/ReferenceSaid.lean` の `partRole` | 形の `Shape` に、`other` でない役目を付ける。`ScriptForm.state` も合わせる（`partRole_form` が比べる） |

形ごとに付ける所は、次のとおり。

- **トランザクション**: `Matched.committed` と `Matched.undone`。`Says` の構成子は、中の並びについて `∀ v, Says … { Γ with saved := some v } … { Γ' with saved := some v }` を求める。`Says.stmt` は、開いている中では、禁じられていない文（`Command.barred` が `some false`）だけを受け入れるので、変えなくてよい。時計を読む時刻 `j` と行う時刻 `k` が違うことは、`KeepsSaid` の前提と `said_matched` の `hC` が、もう扱う。
- **契約による `CALL` と `EXECUTE IMMEDIATE`**: `Matched.outside`。前提は、読んだ並びについての `Sim` 1 つで、形の補題が、契約が満たされることから示す。
- **JavaScript の関数と、性質だけの分かる関数**: 構成子は足さない。`Stands` の `VarTypes.Sees`（読んだ定義が、書かれた定義に許される結果を許す）と、場所で選べる意味 `Can` で述べる。
- **中の制限と、型付きの定数**: 構成子は足さない。`Gave` の中の `Assigns` を、`Assigns ∨ AssignsMore` にする。
- **`CREATE FUNCTION`、`CREATE PROCEDURE`、`CALL`**: `Matched.function`、`Matched.procedure`、`Matched.call`。`Scene` の `funs` と `procs` を変える構成子を足す。
- **ほかの形**: 下の表の、`Matched` の構成子。

### 形ごとの作業

期限の作業で、`Matched` までの部品は次のとおり変わった。

- 状態の対応 `Level` は、読んだ側の状態から `World.Off` の行が消えたものが `Like` で対応すること、と読む。葉の補題は `Like` のままで述べ、`Level.even`、`Meets.lag`、`Level.map`（`ReferenceLag.lean`、`ReferenceSim.lean`）でつなぐ。
- `readsAny` は、時刻ごとに消えてよい行 `g` を受け取る。`World` の値を作るときは、欄 `gone` を与える（消えないなら `fun _ _ _ => False`）。
- `execute_enters` は、本体の始まりの状態を、消えた後のものとして返す。
- 開いているトランザクションの中では、`World.Ages` は行を消さない（`ages_inside`）。`Level` には、トランザクションについての部分が無い。
- `Matched.committed` は、中の並びの `Matched` のほかに、期限についての仮定を持たない。
- `Matched.undone` は、中の文について、`p.Calm W Γ.procs`（中の文が、消えない周り `W.still` でも同じことをすること）と、`W.still` での `Sim` を取る。前者は `Code.Plain.calm`（中の文、呼べる手続き、読む文字列に `COMMIT` と `ROLLBACK` が無いこと。`ReferenceCalm.lean`）から、後者は、中の並びの `Matched W.still …` に `straight_sim` を当てて出る。`ROLLBACK` で戻す行を、読んだ側が中で失っていないことに要る。
- `job_permits` と `sim_permits` は、消えてよい行 `G` と、`World.Off` から `G` への対応（`Drops`）を受け取る。

「独立」は、期限で消える行の作業（`docs/written-run-plan.md` の 6 の 2〜5）を待たず、そこで変えるファイルにも触れないこと。どの補題も `Matched` までなので、期限の作業で `Matched` の使い方が変わっても、書き直しは要らない見込みである。

| 形 | `Matched` の構成子 | 計算できる事実から示すこと | 使える部品 | 独立 |
|---|---|---|---|---|
| 読み飛ばした文 | `passed` | `World.refuses` が無いことを、`World.Confirmed` と `statementPremises` から。書かれた文の名前と、読み飛ばした文の一覧の対応 | `sim_passed`、`Passed.lean` | はい |
| `SET (x, y) = e` | `fields` | `Splits`。読んだ問い合わせが値を分けること | `Tree.fields_permits`、`Fields.lean` | はい |
| `CASE x`、比較、`BEGIN … END` | `hold`、`ifs`、`block` | 値を持つ変数が新しい名前であること、比較の式が `x = v` を読んだものであること | `ReferenceHold.lean` | はい |
| 必ず失敗するハンドラー | `guarded` | ハンドラーが失敗すること（`Code.Fails`）。ハンドラーの中は読まないこと | `Says.failsYes` と同じ形 | はい |
| 最後の `RETURN` | （`Code.trail`） | 後に行う文が無いこと。`Says.trail` を、RETURN のあるものに広げる | `ReferenceTrail.lean` | P1-7 の担当（`Says` の外側） |
| `WHILE`、`REPEAT`、`LOOP` | `whilstLast`、`whilstTurn` など | 回ごとに読んだものが、同じ `code` を読んだものであること。最後の回の後に行き着かないこと | `ReferenceLoops.lean` | はい |
| `FOR` | `each` | `Rows` の並びが、どの時刻にも、読んだ回の行であること（`Fills`、`Linked`） | `Tree.for_round`、`ReferenceRows.lean` | はい |
| 回ごとの同じ `DECLARE` | `block` の中の `declare` | 前の回の変数の表が残っていても、入れ直した値だけが読まれること。読んだ側の `Like` に、使わない表が残ることを許す | `Scope.holdsAll` | いいえ（`Like` に触れる） |
| キーや既定の値の検査が付く文 | `tables` | `Covers`。検査が、条件を満たす実行で何も変えないこと | `Covers.before`、`Covers.behind`、`Keys.lean` の定理 | はい |
| 列を変える `ALTER` | `alter` | `Altered` を読んだもの。`W.refuses` は `World.Alterable` から | `altered_read`、`alterOf_replaced`、`alter_told` | P1-7 の担当 |
| 落とす行の上の計算が付く `UPDATE`、`MERGE` | `tables`（場所が 2 つ以上） | `Covers`。加えた問い合わせが何も変えず、どれも同じ時点を読むこと | `Target.beside`、`Matched.tables` は、場所の並びに 1 つの意味を選ばせる | P1-7 の担当 |
| 計算できる `EXECUTE IMMEDIATE` | `execute`、`lookup`、`into`、`intos` | `Prologue`（`Texts`、`Tests`）。計算した文字列と、解析器に渡した文字列が等しいこと。`World.read` は、解析器の答えが表すもの（信頼境界）で、計算は証明する | `textPieces`、`item_into`、`ReferenceInto.lean` | はい |
| スクリプトの手続きの `CALL` | `call` | `Calls`、`Backs`。写しの並びが、引数と変数の値を保つこと | `sound_opened`、`ReferenceCall.lean` | はい |
| `CREATE PROCEDURE`、`CREATE FUNCTION` | `procedure`、`function` | `Creates`。本体の検査で断られないことを、示す前提に結び付けること。後の呼び出しを本体に置き換えること（`VarTypes.Sees`） | `Tree.item_rewritten`、`item_inner` | はい |
| トランザクション | `committed`、`undone` | `Undoes`。`rows` は、始まりのテーブルの行が、読む列に合うこと。`undone` の `Calm` は、`Code.Plain.calm` から | `step_rollbacks`、`WrittenItems.rollback`、`ReferenceUndo.lean` | はい |
| JavaScript の関数、性質だけの分かる関数 | （どの構成子でも、式の意味） | 関数の答えが、選んだ意味の答えの 1 つであること。`World.Agrees` は使わない。答えを 1 つの世界にまとめること | `timely_all`、`ReferenceTime.lean`、`case_limiting` の形 | はい |
| 中の制限、型付きの定数 | `set`、`declare` | `Assigns` の `type`、`coerced`、`Bounded` を広げること。結論は `Takes`、`Ty.steady`、`Computes`。配列の変数は済み（`settled_steady`。NULL の配列は、NULL のままと空の配列の両方を許す）。残りは、中の制限と、型付きの定数 | `ReferenceAssign.lean`、`ReferenceLimits.lean` | はい。`Assigns` は変えず、`AssignsMore` を足す |
| 契約による `CALL` と `EXECUTE IMMEDIATE` | `outside`（条件は `Sim` のまま） | 契約の 1 つの効果（`World.outside`）を、読んだ文の並びが許すこと。`outside` の求める `Sim` を、`sim_tables` と同じ形の補題で示す | `step_effects`、`item_refilled`、`refilled_keeps` | はい |

