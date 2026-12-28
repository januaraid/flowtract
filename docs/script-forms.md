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
| SET (x, y) = e | 条件を仮定して済 | `(SELECT AS STRUCT …)` は、いつも 1 行のもの（FROM が無いか、GROUP BY の無い集計）だけ。変数のテーブルと結合したものは、まだ |
| CASE x の x | 条件を仮定して済 |  |
| CASE x WHEN v の比較 | 条件を仮定して済 |  |
| 繰り返しの条件 | 条件を仮定して済 |  |
| FOR の 1 回分の行 | 条件を仮定して済 |  |
| 行の無い FOR | 条件を仮定して済 |  |
| BEGIN … END の終わり | 条件を仮定して済 |  |
| EXECUTE IMMEDIATE | 条件を仮定して済 | 計算できる文字列だけ。INTO の列は、変数と同じ型だけ（違えば断る）。契約によるもの（計算できない文字列）は、文字列が NULL なら失敗することも含めて、下の、外の手続きの CALL と同じ条件 |
| スクリプトの作る手続きの CALL の始まり | 条件を仮定して済 | 既定の時間帯を設定した後のものと、OUT か INOUT の引数が配列のものは、断る。引数の値に、値かエラーのどちらかがあることを仮定する（検査が示すのは、定数、変数と、モデルに意味のある関数と型の変換からなる式だけ。引数の型と違う型は、暗黙に変換されるものを含む） |
| その終わり | 条件を仮定して済 |  |
| 外の手続きの CALL（契約による） | 条件を仮定して済 | 契約の 1 つの効果を持つ処理として比べる。処理が契約のとおりにすること（外で確認）、トランザクションが開いていないこと、既定の時間帯が設定されていないことを仮定する |
| CREATE OR REPLACE PROCEDURE | 条件を仮定して済 |  |
| CREATE TABLE FUNCTION | 未証明 | 行も列も変えない文として読み飛ばし、成功を外部の確認とする。書かれたスクリプトの対応する形と比べる定理が無い |
| BEGIN TRANSACTION と COMMIT | 条件を仮定して済 | 中の CREATE と DROP は、一時テーブルのものだけ（ほかは断る） |
| BEGIN TRANSACTION と ROLLBACK | 条件を仮定して済 | 同上 |
| SET @@time_zone = e | 条件を仮定して済 | 定数だけ。計算した時間帯は、証明ができるまで断る |
| RETURN | 条件を仮定して済 | IF か、x の無い CASE の THEN の側で終わる RETURN の後の文は、ELSE の側に移して読む。ELSE の側で終わり THEN の側が続くもの、後ろに文のあるブロックと `CASE x` の中のもの、繰り返しとハンドラーの文の中のものと、呼び出した手続きの中のものは、断る。ハンドラーで守られた側（BEGIN から EXCEPTION まで）の RETURN は、後ろに文が無ければ受け付ける |
| 分岐の部分と RAISE の場所の印 | 条件を仮定して済 | 文ではないので、読むものは無い |
| ほかの文 | 断る |  |
<!-- forms end -->

「渡された変換について済」の定理の前提: 1 つのジョブであること（下の `step_told_run` と `step_shown_run` は、いくつものジョブについても述べる）。スクリプトがテーブルの写しで働かないこと（警告 `works_on_copy` に載らないこと）。書かれたスクリプトの周りで期限によって消える行（`World.gone`）が、期限のあるテーブルの、期限を過ぎた行であること（`Overdue`。写しで働きうるノードでは、消える行の無いこと）。読むだけのテーブルの行は、前のノードの書いたものも、入力も、文の読む時点で期限を過ぎていれば欠けていてよく、前から在る対象のテーブルの行も、期限を過ぎれば消えてよい（`Aged`）。前の文より早い時刻が、後の文に与えられないこと。前後の文が書くほかのテーブルを、その間にほかの者が変えないこと（`Delivered.Moments`。読むだけの入力は、文と文の間に変わってよい）。1 つの文を 1 つの文として読んだこと。書かれたスクリプトの時刻と外の答えが、製品の 1 つの世界のものであること。
読むビューが、書くテーブルに依存しないこと（`World.Still`）。パイプラインが、どの選び方でも失敗しえないこと（変換からは出ない。検証の成立からは、枝を選んだ後の実行についてだけ導いてある（`verified_branches`）。書かれたスクリプトの実行の選ぶ世界について導くことは、残っている）。
結論に例外は無い。検証の対象にした文の並びが失敗しえないなら、書かれたスクリプトの成功する実行はどれもその並びに許され、書かれたスクリプトは失敗しない。書かれたスクリプトの実行が、許される結果の 1 つも無い文に着くとき（`Outcome.unknown`）は、成功にも失敗にも数えず、何も述べない。
ブロック、必ず失敗するハンドラー、`CASE x WHEN`、いくつもの変数の `SET`、検査の付く文、関数、繰り返し、トランザクション、`RETURN` についても、同じ結論を、渡された変換のノードについて証明した（`step_told_run`。ビューについての前提と、読み書きする名前を変換から求めたものは `step_shown_run`）。
入力、前のノード、前から在る対象のテーブルの行が、文と文の間に期限で消える実行も含む（`step_told_run`、`step_shown_run` の始まりは `Scene.first F O Q`。`F` と `Q` は、始まりに在る関数と手続き。前から在るテーブル `O` は行を失いうるので、`AtPlace.since O` で述べる）。ただし、読んだものが `Told`（`Said/Told.lean`）の形であることが前提で、渡された変換がその形を持つことは証明していない。だから、上の表では「条件を仮定して済」のままである。`EXECUTE IMMEDIATE`、`CALL`、`SET @@time_zone`、列を変える `ALTER`、`CREATE PROCEDURE`、本体が必ず失敗する `WHILE` は、`Told` に入っていない。
ノードがいくつものジョブを送るとき: どのジョブも `Told` の形で、ジョブの間が `Between` でつながるなら、書かれたジョブを順に行う成功する実行（`Chained`）はどれもノードの並びに許され、どのジョブも失敗せず、繰り返しの外の BREAK や CONTINUE で終わらず、いつまでも終わらないこともない（`ChainFails`、`Code.Breaks`。`jobs_permit`、`step_told_run` と `step_shown_run` の 2 つ目の部分）。ジョブの間では、開いたままのトランザクションが取り消され、行が期限で消えてよく、変数、一時テーブル、一時関数は残らない。`Between` を満たすものは、トランザクションを開いたまま終わらないどのジョブの後にもある（`between_some`）。次のジョブが始めに見つける関数と手続きは、ジョブごとの組 `Leg` が持つ。
全体の実行の定義（`Whole/Run.lean` の `Jobs`）とは、文だけからなるジョブについてつないだ（`Whole/Chain.lean` の `jobs_chain`）: 記録の中のノードの実行は、書かれたジョブを順に行う実行（`Chained`）であり、普通に終わらなければ、どれかのジョブが、失敗するか、繰り返しの外の BREAK や CONTINUE で終わるか、いつまでも終わらない（`ChainFails`、`Code.Breaks`）か、成功とも失敗とも言えない所に行き着く（`ChainAstray`）。初めの 3 つを、読んだものの失敗で受け止める `jobs_permit` は、読んだものが `Told` の形で、`Between` でつながることを前提にする。`ChainAstray` に行き着かないことは、まだ証明していない（済んだところは `Whole/Astray.lean`）。ビューを作るか消すジョブと、API でテーブルを消すジョブは、入っていない。
後のジョブが、前のジョブの一時テーブルと同じ名前のテーブルを作るか消すスクリプトは、変換が断る（4。`Scope.unended`、`step_ended`）。別の名前を使うか、前のジョブの終わりに `DROP TABLE` で消すか（`nextJob_dropped`）、2 つを 1 つのジョブにする。後のジョブの、列を変える `ALTER TABLE IF EXISTS` も、その名前なら断る。BigQuery では、一時テーブルはジョブとともに終わるので、書いてよい形である。モデルでは、終わったテーブルの中身が後のジョブの状態に残るので、この形には証明が無い。
前のジョブの変数と一時関数とは、名前がぶつからない。変数は、ジョブの番号の入った名前のテーブルに置き（`varTable`）、一時関数は、呼び出しに本体を置いて読み、状態に残らない。
`ROLLBACK` のあるスクリプトでは、行の控えの名前（`heldName`）を持つテーブルが前から無いことも前提で、変換は確かめていない。
スクリプトの文のノードの名前が、前のノードの名前と違うことは、前提ではない。変換が、プロジェクトのノードについて確かめる（`Stages.signed`、`step_lines_run`）。通らないのは、ほかのノードの名前に `@` と番号（か `@after@` と番号）を付けた名前のノードだけである。

## 形ごとの詳しい状態（手で書いたもの）

出どころ: 制御は `statementFlow`、`loopFlow`、`ladder` の分岐と `Shape`、条件の下での拒否は `Cut.allowed`、文は `RawStmt`、`RawAction`、`RawStmt.commands`、書き換えは `Cut.pieces`、`Script.Item.steps`。一覧に漏れが無いことは証明していない。

状態の記号:

- **済\***: `Matched` に構成子があり、`straight_sim` が、条件のもとで述べる。条件は、下の「どの形にも付く条件」と、足りないものの欄に書いたもの。条件の無い「済」は、この表には無い
- **葉**: 参照の意味（`Code`）には規則があるが、`Matched` に構成子が無い
- **定義**: 参照の側に、書かれたままの文を表す定義が無い。いまの `Code` では、Flowtract が作り直した後の `Command` を書くしかない

「済\*」は、読んだ木（`Stmt`、`Command`）と書かれた文の対応を仮定した上でのものである。渡された変換が `Matched` を満たすことは、上の表の「渡された変換について済」の形についてだけ証明した。

条件を満たす例: トランザクション（列の違う CREATE を 2 度したものと、ALTER で列を加えたものを含む）、CASE とハンドラー、`SET (x, y)`、読み飛ばす文とキーの検査（値の意味を持たない列のあるテーブルを含む）、4 つの繰り返しのそれぞれについて、前提をすべて証明した例が、1 つずつ `ReferenceWorkedForms.lean` にある（繰り返しは、どの回数についても）。どの例も、スクリプトの始まりから述べる。形の受け付けるすべてのスクリプトが条件を満たすことは、述べていない。例の木は、読み取りの受け付ける形で書いたもので、解析器がその木を返すことは確かめていない。

## 制御

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 空の並び、文の並び | `Prog.done`、`append` | 済\* | |
| `BEGIN … END` | `Shape.close` | 済\* | 葉は `block_matched`（`Said/Blocks.lean`） |
| `BEGIN … EXCEPTION WHEN ERROR` で、ハンドラーが必ず失敗するもの | `Prog.guarded` | 済\* | 葉は `guarded_matched`。読んだハンドラーの条件は `Shut`（検査は `shutB`）で、読み取りの作るどのハンドラーも満たす（`read_shut`）。書かれたハンドラーが普通に終わらないことは、形から `raises_fails` が示す |
| 普通に終わりうるハンドラー | `Flow.flat` が断る | 断る | 受け付けていないので、証明するものは無い |
| `IF`、`ELSEIF`、`ELSE`、`CASE WHEN c` | `Prog.ifs`、`Shape.test none` | 済\* | |
| `CASE x WHEN v` | `Shape.subject`、`Shape.test (some _)` | 済\* | 条件は、`x` を入れた変数と `v` の比較。葉は `hold_matched` と `choice_matched`、`x` を読んだ文の条件は `Keeps`（検査は `keepsB`） |
| `RAISE`（`USING MESSAGE` も） | `Prog.raise` | 済\* | |
| `RETURN`（後に行う文が無いものと、IF か、x の無い CASE の THEN の側で終わるもの） | `Shape.leave` | 済\* | 一番外側だけ。書かれた側は `Code.trail`、読む側は `onward` が、後の文を ELSE の側に移す（`run_trail`、`told_returned`）。読む側の組み立て方が、書かれた側の `Code.trail` と同じ形になることは `gathers_trail`、`script_shaped` と `listFlow_gathers`、`ladder_gathers`、`statementFlow_gathers`（場所だけでなく、条件、`CASE x` の値、RAISE のメッセージ、文が、書かれたものに対応することを含む。対応そのものは `Pairing` の仮定で、`Told` を計算するときに与える）。ELSE の側だけが RETURN で終わるもの、ブロックと `CASE x` の中で後ろに文のあるもの、続く道が 2 つあるものは、断る（証明した形が無い）。`CASE x` のどの道も RETURN か RAISE に着くなら、IF の成り立つ側の終わりに書ける。繰り返しの中と、ハンドラーの文の中も断る（ハンドラーで守られた側では、後ろに文が無ければ受け付ける）。手続きの中の RETURN は、参照ではスクリプトの全体を終えてもよく、読んだ側にはそれが無いので、断る。両方を扱うことは、未完了 |
| `WHILE c DO` | `Prog.loop`、`Shape.turn` | 済\* | 書いた回数で足りなければ、読んだ側が失敗しうる。葉は `whilst_matched`、`repeats_matched`、`loop_matched`（`Said/Loops.lean`）。抜ける所で何も読まないことは `leave_empty` と `out_rests`。どの回も、同じ書かれた条件と本体を読んだものであることは、前提で、渡された変換については、まだ述べていない |
| `LOOP`（中に `IF c THEN BREAK; END IF` が 1 つ） | 同上、`exitIn` | 済\* | 同上 |
| `REPEAT … UNTIL c` | 同上 | 済\* | 同上 |
| `FOR x IN (SELECT … FROM UNNEST([…]))`、`GENERATE_ARRAY` | `Prog.each`、`Shape.row` | 済\* | 行の並びが、どの時刻にも同じこと。行に FLOAT64 があるものは、断る。渡された変換について行の並びを示す部品は `Tree.for_round`。葉は `each_matched`（行の無いものは `unturned_matched`）で、行の並びは `listed_rounds`。行が 2 つ以上なら `WITH OFFSET` の順の `ORDER BY` が要る。無いものは、一時的に断る（下の「一時的に断る形」）。書かれた FOR の意味は、`ORDER BY` が無ければ、どの順も許す |
| 行が 0 の `FOR` | `Shape.unturned` | 済\* | |
| ラベル、ほかの `BREAK`、`CONTINUE` | — | 断る | |

## 変数とシステム変数

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| `DECLARE x …`（型、既定の値の有無によらない） | `Shape.declare [x]` | 済\* | |
| `DECLARE x, y …` | `Shape.declare` | 済\* | 名前 1 つに、値を入れる文を 1 つ読む（`Stmt.only`、`Reference.GivesOne`）。名前ごとに、値も時刻も違ってよい |
| 繰り返しの回ごとに書き直された、同じ `DECLARE`（ほかの同名の `DECLARE` は断る） | `Scope.holdsAll` | 葉 | ブロックを出た変数と同じ名前の表が残ること |
| `SET x = e` | `Shape.set` | 済\* | |
| `SET (x, y) = (e, f)`、`STRUCT(…)`、`(SELECT AS STRUCT …)` | `Shape.fields`、`Scope.fieldsQuery` | 済\* | 葉は `fields_matched`（`(e, f)`、`STRUCT(…)`）と `picked_matched`（`(SELECT AS STRUCT …)`）、検査は `laysB` と `picksB`（`Said/Fields.lean`）。残る前提は、前者では、変数に入るどの式にも結果があること（`Ready`。`Expr.outcome` から示す）、後者では、STRUCT が NULL にならないこと（いつも 1 行のもの、つまり FROM が無いか GROUP BY の無い集計は、`struct_never`。変数のテーブルとの結合は、まだ） |
| `SET @@time_zone = e` | `Shape.zone`、`Scope.inZone` | 済\* | 定数だけ。前提は、その名前を BigQuery が知っていること（`World.isZone`）。計算した時間帯は、一時的に断る（下の「一時的に断る形」） |

## EXECUTE IMMEDIATE と CALL

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 計算できる文字列（問い合わせだけのものも） | `textPieces` | 済\* | 前提は、`World.read` の答えが、読んだ文であること（文字列から文への対応は、解析器の答えとしてしか与えられない）。文字列の中で関数か手続きを作るものは、一時的に断る |
| `USING`（`?`、`@名前`） | `holders` | 済\* | `LIMIT` の数を確かめる ASSERT も含む（`Tests`）。ASSERT の条件に結果があることは前提 |
| `INTO x` | `intoPieces`、`ItemKind.into` | 済\* | 列の型は、変数の型と同じでなければ断る（4）。公式文書は同じ型を求め、違う型のとき、変換するか失敗するかを述べていない（観測では、INT64 から FLOAT64 は変換し、試したほかの組は失敗した） |
| `INTO x, y` | 同上 | 済\* | 同上。変数に配列と FLOAT64 が無いこと（どちらも読み取りが断る） |
| 文字列が `SET @@time_zone` | `zoneItem` | 済\* | `SET` と同じ。時間帯は、その後に残る。公式文書が、同じスクリプトの中で前に設定した時間帯は、すべての日付と時刻の式に及ぶと述べる（観測も同じ） |
| 計算できない文字列（契約） | `effectPieces` | 済\* | 書かれた文を、契約の 1 つの効果（`World.outside`）を持つ処理として述べる。文字列の式も書かれた側にあり、読む側では、NULL でないことを確かめる ASSERT が先頭に付く。補題 `outside_matched` と、読んだ文から条件を計算する検査 `servesB`（`Said/Outside.lean`、`Said/Serves.lean`）。前提は、文字列に値かエラーがあること（変数と定数からなる式は `settledB_ok` が示す。サブクエリの文字列では前提として残る）、処理が契約のとおりにすること（`World.Keeps`。外で確かめる）、トランザクションが開いていないこと、既定の時間帯が設定されていないこと。引数と、値を受け取る変数に、配列と FLOAT64 が無いこと。書かれる行が、そこまでにテーブルの内容について分かっていること（`Scene.holds`）に反しないこと。残り（証明できるまで、この文を使うどの検証も、これに頼っている。決着した信頼境界ではない）: 渡された変換が `servesB` に合うこと。`servesB` を呼ぶ所は、製品にも、渡された変換についての定理にも、まだ無い。`Says` の構成子。`flowtract_into_…` の名前の一時テーブルを、変数のテーブルと同じに扱うこと |
| スクリプトの作る手続きの `CALL` | `Shape.call`、`back` | 済\* | 既定の時間帯が設定されていないこと（本体が、設定する前の時間帯で始まることも、参照は許す）。設定した後の CALL と、手続きの中の設定は、読み取りが断る（4）。本体が関数を作らず、時間帯を変えないこと。`OUT` と `INOUT` に配列が無いこと。引数の式は、引数の型と同じ型か、暗黙に変換される型のもの。引数の値に、値かエラーのどちらかがあること（検査 `handB` が示すのは `settledB` を通る式だけで、サブクエリの引数では前提として残る） |
| 外の手続きの `CALL`（契約） | `Shape.outside`、`effectPieces` | 済\* | 契約のある EXECUTE IMMEDIATE と同じ |
| `CREATE OR REPLACE PROCEDURE` | `Shape.defined` | 済\* | 前提は、本体の検査で断られないこと（`World.refuses`）。下の「失敗の扱い」 |

## トランザクション

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| `BEGIN`、`COMMIT` | `Shape.transaction _ none` | 済\* | 始まりと終わりが同じ並びにあるもの。中の現在時刻は始まりのもの。中の、永続するものへの DDL は、読み取りが断る。`DROP TABLE` は、1 つの部分だけの名前（一時テーブル）のものだけを受け入れる。葉は `committed_matched`、中の文は `inside_matched`（`Said/Transaction.lean`） |
| `BEGIN … ROLLBACK` | `Shape.transaction _ (some _)` | 済\* | 葉は `undone_matched`、形の条件は `Restored`（検査は `restoredB`）。渡された変換が条件を満たすことは `made_restored`（`Translate/Said/Transaction.lean`）。残る条件: (1) `BEGIN` までに書いた、元に戻すテーブルの行が、`BEGIN` でのその列に合うこと（`Scene.holds` の条件。`Matched.holds` が文ごとに置き直し、作り直す CREATE では `Matched.made`、列を変える ALTER では `Matched.altered` が示す。`ReferenceFit.lean`）。(2) `BEGIN` までに書いたとは限らないテーブルでは、スクリプトの前のそのテーブルに、列に合う行があり、内容が 1 つに決まるか、読むと失敗すること（`Stood`。モデルの外の前提）。(3) 中の文が、前からある変数を変えないこと（`made_restored` の `fresh`。書かれた文については、読み取りが断ることを `kept_variables` で示した。読んだ文までのつながりは、まだ述べていない）。(4) 行を控えるテーブルの名前のテーブルが、前に無いこと（`heldName`。`isScriptVar` は、この名前に当たらない） |

## テーブルについての文

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 問い合わせ、`ASSERT` | `query`、`assert` | 済\* | |
| `INSERT`、`UPDATE`、`DELETE`、`MERGE`、`TRUNCATE` | `insert` など | 済\* | 書かない列の既定の値は、読むときに入れる。`UPDATE … FROM` は、`MERGE` として読む。どちらも読んだ木の側にあり、対応は述べていない |
| `CREATE TABLE … AS`、列だけの `CREATE TABLE`（`TEMP`、`OR REPLACE`、`IF NOT EXISTS`） | `create` | 済\* | `IF NOT EXISTS` も `Step.Ev` にある |
| `CREATE TABLE LIKE`、`COPY`、`CLONE` | `create` | 済\* | 問い合わせに直した後の `Command` について |
| `DROP TABLE [IF EXISTS]` | `drop` | 済\* | |
| 前のジョブで終わった一時テーブルと同じ名前を作るか消す文 | `Scope.unended` | 断る（4） | 別の名前を使うか、前のジョブの終わりに消すか、1 つのジョブにする。`DROP TABLE IF EXISTS` は除く。`step_ended`、`nextJob_dropped` |
| 1 つの文から複数の `Command` になるもの（キーの検査、既定の値の検査が付く文） | `keyChecks`、`RawStmt.checks` | 済\* | 読んだ文の並びが書かれた文のすることをすること（`Covers`）を、渡された変換について示すこと。葉は `checked_matched`（`Said/Checks.lean`）。キーの検査にいつも結果があることは `keyChecks_weigh` で、キーのあるテーブルとその指すテーブルの行に、値の意味を持つどの列の値もあること（`Scope.Full`、`Stocked`）を前提とする。既定の値の検査は `tried_weighs` |
| `CREATE FUNCTION`（SQL、一時的なものも） | `function`、`Scope.functionOf` | 済\* | 作る文は済み。後に残る関数の前提は、本体の検査で断られないこと。呼び出しを本体に置き換えることは、渡された変換のどの文についても示した（`step_functions_said`、`step_makes_said`）。ただし、本体が別の関数を呼ぶものと、既定の時間帯を設定した後は、含まない |
| `CREATE TEMP FUNCTION … LANGUAGE js`（契約） | 同上 | 済\* | `CREATE FUNCTION` と同じ。契約の述べること（同じ結果、失敗しないことなど）より多くは使わない。計算した引数が `WITH(…)` に包まれる呼び出しは、含まない |
| `ALTER TABLE` の列の追加、削除、改名、型の変更 | `alter`、`Scope.alterOf` | 済\* | 書かれた文の意味は `Altered`（ReferenceAlter.lean）。読んだ文（内容を作り直す `CREATE OR REPLACE TABLE`、変わらなければ無し）がそのすることをすることは `altered_read`、読み取りとの結び付きは `alterOf_replaced`、葉は `sim_altered`。条件: 前後のどの列の型にも値の意味があること、`W.refuses` でないこと、トランザクションの外であること |
| `ALTER TABLE` の既定の値、NOT NULL、キー、`SET OPTIONS`（列の設定も）、`ALTER VIEW SET OPTIONS` | `alter`、`options` | 済\* | 読んだ文は無い。前提は、渡した一覧に挙がる文が成功すること（`World.Confirmed`）。期限を付ける `SET OPTIONS` の後に、行が後から消えることは、参照の意味に無く、前提の文（`fadeNote`）が言う。既定の値などを後の文が使うことは、読んだ木の側にある |
| `GRANT` | `access false` | 済\* | 同上。葉は `passed_matched`（`Said/Checks.lean`）で、対象についての前提の文が、少なくとも 1 つあることは `silent_asks`（文のどの部分も挙げてあることは、述べない）。トランザクションの中は、読み取りが断る |
| 契約のある処理が行だけを変えるテーブル | `ItemKind.refill` | 済\* | 契約の効果の一部として、`outside_matched` に含む。条件は、契約による `CALL` と同じ |

## どの形にも付く条件

「済\*」の形にも、次のどれかに当たるものは、まだ含まれない。

1. 関数の本体が別の関数を呼ぶとき（検査 `functionsB` が受け付けない）。
2. 関数の本体がテーブルを読むとき。
3. なし（変数の型が FLOAT64 を含むものは、読み取りが断る。`arrayInside`。変数の表に書くと `-0` が `0` になり、BigQuery の変数では符号が残るため）。
4. 文書が型変換を定めていない組（`Takes`）。NULL の配列は、含む。変数に入れると、NULL のままか、空の配列になり、どちらになるかは入れるたびに決まるとして、書かれた文の意味（`Stored`）も、読んだ文の意味（`Rests`、`heldValue`）も、両方を許す。
5. 契約の関数と、結果が全部は決まらない組み込み関数（`Core.BuiltinFn.rests`）を使うとき。式の意味は `functions_matched` が含む。実行の全体は、`World.Agrees` が使えず、`timely_all` で述べる。
6. 読むビューが、スクリプトの書くテーブルに依存するとき（`World.Still`）。
7. 参照に結果の無い文に行き着く実行（`Outcome.unknown`）。
8. ほかの者も書くテーブルの写しで働きうるスクリプトで、期限で行が消える実行（P1-3 で扱う）。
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
| 2 回以上の `FOR` で、`ORDER BY` の無い `UNNEST` か `GENERATE_ARRAY` の行を回すもの（`v0.1.0-dev.6` は受け付けた） | `unordered`（`loopFlow`）、`Stmt.rounds` | 公式文書は、`UNNEST` の返す順を述べない（FOR の頁は、順序が決まっていないものから `UNNEST` を除くが、どの順かを書かず、配列の頁は、順序が失われると書く）。どの順でも結果が同じ本体については、その検査と定理があれば受け付けられる。どの回も、ほかの回の書く変数とテーブルを読まないことだけでは足りない。文の時刻は後戻りしないので、回の結果が時刻によるもの（`CURRENT_TIMESTAMP()` や、実行の途中でほかの誰かが書きうる入力を読むもの）では、順を替えると、行と時刻の組が替わる。だから、時刻によらないことも要る | `FROM UNNEST([…]) AS x WITH OFFSET AS i ORDER BY i` と書く |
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
- **契約による `CALL` と `EXECUTE IMMEDIATE`**: `Matched.outside`。前提は、読んだ並びについての `Sim` 1 つで、`outside_matched` が、契約が満たされること（`World.Keeps`）から示す。計算できない文字列は、その式も書かれた側に持ち、NULL かエラーなら失敗する。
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
- 書かれたスクリプトは、テーブルの無い状態からではなく、行が期限で消えうる、前から在る対象のテーブルを持つ状態 `{ funs := F, tables := O }` から始まる（`Like.opened`）。`Matched` と `Says` の構成子は、どちらも変わらない。
- `Matched W S' …` の `S'` は、パイプラインの見つける内容そのものではなく、期限を過ぎた行の欠けたものでありうる。構成子の証明が、`S'` について使ってよいのは、`W.Still rd wr S'` だけである。
- `job_permits` と `sim_permits` は、消えてよい行 `G` と、`World.Off` から `G` への対応（`Drops`）を受け取る。

「独立」は、期限で消える行の作業（`docs/written-run-plan.md` の 6 の 2〜5）を待たず、そこで変えるファイルにも触れないこと。どの補題も `Matched` までなので、期限の作業で `Matched` の使い方が変わっても、書き直しは要らない見込みである。

| 形 | `Matched` の構成子 | 計算できる事実から示すこと | 使える部品 | 独立 |
|---|---|---|---|---|
| 読み飛ばした文 | `passed` | `World.refuses` が無いことを、`World.Confirmed` と `statementPremises` から。書かれた文の名前と、読み飛ばした文の一覧の対応 | `passed_matched`、`silent_asks`、検査は `asksB`（`Said/Checks.lean`） | はい |
| `SET (x, y) = e` | `fields` | `Splits`。対応する状態で、読んだ問い合わせが値を分けること | `splits_lays`、`splits_picks`（`Said/Fields.lean`） | はい |
| `CASE x`、比較、`BEGIN … END` | `hold`、`ifs`、`block` | 値を持つ変数が新しい名前であること、比較の式が `x = v` を読んだものであること | `hold_matched`、`choice_matched`、`block_matched`、検査は `keepsB`（`Said/Blocks.lean`） | はい |
| 必ず失敗するハンドラー | `guarded` | ハンドラーが失敗すること（`Code.Stops`）。ハンドラーの中は読まないこと | `guarded_matched`、`raises_fails`、`read_shut`、検査は `shutB`（`Said/Blocks.lean`） | はい |
| `RETURN` | （`Code.trail`） | 済み（`Told` の側）。形は `returned_trail`、読む側の形との一致は `gathers_trail` と `script_shaped`、組み立ては `told_returned` | `ReferenceTrail.lean`、`ReferenceOnward.lean`、`ReferenceStatements.lean`、`Said/Returns.lean` | P1-7 の担当（`Says` の外側） |
| `WHILE`、`REPEAT`、`LOOP` | `whilstLast`、`whilstTurn` など | 回ごとに読んだものが、同じ `code` を読んだものであること。最後の回の後に行き着かないこと | `whilst_matched`、`repeats_matched`、`loop_matched`、`turns_whilst`、`turns_repeats`、`turns_loop`（`Said/Loops.lean`） | はい |
| `FOR` | `each` | `Rows` の並びが、どの時刻にも、読んだ回の行であること（`Fills`、`Linked`） | `each_matched`、`unturned_matched`、検査は `filled?`（`Said/Loops.lean`）、`Tree.for_round` | はい |
| 回ごとの同じ `DECLARE` | `block` の中の `declare` | 前の回の変数の表が残っていても、入れ直した値だけが読まれること。読んだ側の `Like` に、使わない表が残ることを許す | `Scope.holdsAll` | いいえ（`Like` に触れる） |
| キーや既定の値の検査が付く文 | `tables` | `Covers`。検査が、条件を満たす実行で何も変えないこと | `checked_matched`、`passed_checked_matched`、`keyChecks_weigh`、`tried_weighs`（`Said/Checks.lean`） | はい |
| 列を変える `ALTER` | `alter` | `Altered` を読んだもの。`W.refuses` は `World.Alterable` から | `altered_read`、`alterOf_replaced`、`alter_told`、`alter_exact`。文の前の列が報告の挙げる列であることは `step_columns_before`、`known_schema_of_run`。制限が前から在るテーブルから来る写し（LIKE、COPY、CLONE）は `created_drawn` | P1-7 の担当 |
| 落とす行の上の計算が付く `UPDATE`、`MERGE` | `tables`（場所が 2 つ以上） | `Covers`。加えた問い合わせが何も変えず、どれも同じ時点を読むこと | `Target.beside`、`Conveys.whole`、`names_apart`、`momentOf_tied`。加えた計算は、読んだ文の並びに入らず（場所は 1 つ）、その文の時点を読む | 済み |
| 計算できる `EXECUTE IMMEDIATE` | `execute`、`lookup`、`into`、`intos` | `Prologue`（`Texts`、`Tests`）。計算した文字列と、解析器に渡した文字列が等しいこと。`World.read` は、解析器の答えが表すもの（信頼境界）で、計算は証明する | `textPieces`、`item_into`、`ReferenceInto.lean` | はい |
| スクリプトの手続きの `CALL` | `call` | `Calls`、`Backs`。写しの並びが、引数と変数の値を保つこと | `sound_opened`、`ReferenceCall.lean` | はい |
| `CREATE PROCEDURE`、`CREATE FUNCTION` | `procedure`、`function` | `Creates`。本体の検査で断られないことを、示す前提に結び付けること。後の呼び出しを本体に置き換えること（`VarTypes.Sees`） | `Tree.item_rewritten`、`item_inner` | はい |
| トランザクション | `committed`、`undone` | `Undoes`。`written` は、`BEGIN` までに書いた行が、読む列に合うこと、`before` は、書いたとは限らないテーブルの、スクリプトの前の中身についての前提。`undone` の `Calm` は、`Code.Plain.calm` から | `committed_matched`、`undone_matched`、`made_restored`、`Matched.made`、`Matched.altered`、`step_rollbacks`、`WrittenItems.rollback`、`ReferenceUndo.lean` | はい |
| JavaScript の関数、性質だけの分かる関数 | （どの構成子でも、式の意味） | 関数の答えが、選んだ意味の答えの 1 つであること。`World.Agrees` は使わない。答えを 1 つの世界にまとめること | `timely_all`、`ReferenceTime.lean`、`case_limiting` の形 | はい |
| 中の制限、型付きの定数 | `set`、`declare` | `Assigns` の `type`、`coerced`、`Bounded` を広げること。結論は `Takes`、`Ty.steady`、`Computes`。配列の変数は済み（`settled_steady`。NULL の配列は、NULL のままと空の配列の両方を許す）。残りは、中の制限と、型付きの定数 | `ReferenceAssign.lean`、`ReferenceLimits.lean` | はい。`Assigns` は変えず、`AssignsMore` を足す |
| 契約による `CALL` と `EXECUTE IMMEDIATE` | `outside`（条件は `outside_matched` が示す） | 契約の 1 つの効果（`World.outside`）を、読んだ文の並びが許すこと。残るのは、渡された変換が検査 `servesB` を通ること | `outside_matched`、`servesB_ok` | はい |

