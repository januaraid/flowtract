# 受け付けるスクリプトの形と、書かれたままの意味との対応の証明の状態

基準: ブランチ `wip/d20-script`。読み取り側の定義の構成子から手で作った一覧で、`Shape.forms` からは作っていない。一覧に漏れが無いことは証明していない。

出どころ: 制御は `statementFlow`、`loopFlow`、`ladder` の分岐と `Shape`、条件の下での拒否は `Cut.allowed`、文は `RawStmt`、`RawAction`、`RawStmt.commands`、書き換えは `Cut.pieces`、`Script.Item.steps`。

状態の記号:

- **済**: `Matched` に構成子があり、`straight_sim` が述べる（下の「どの形にも付く条件」のもとで）
- **葉**: 参照の意味（`Code`）には規則があるが、`Matched` に構成子が無い
- **定義**: 参照の側に、書かれたままの文を表す定義が無い。いまの `Code` では、Flowtract が作り直した後の `Command` を書くしかない

「済」は、読んだ木（`Stmt`、`Command`）と書かれた文の対応を仮定した上でのものである。渡された変換が `Matched` を満たすこと（手順 6）は、どの形についてもまだ証明していない。

## 制御

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 空の並び、文の並び | `Prog.done`、`append` | 済 | |
| `BEGIN … END` | `Shape.close` | 済 | |
| `BEGIN … EXCEPTION WHEN ERROR` で、ハンドラーが必ず失敗するもの | `Prog.guarded` | 済 | |
| 普通に終わりうるハンドラー | `Flow.flat` が断る | 断る | 受け付けていないので、証明するものは無い |
| `IF`、`ELSEIF`、`ELSE`、`CASE WHEN c` | `Prog.ifs`、`Shape.test none` | 済 | |
| `CASE x WHEN v` | `Shape.subject`、`Shape.test (some _)` | 葉 | `Code.hold` と、`x` を入れる変数への代入。条件は `x = v` に書き直される |
| `RAISE`（`USING MESSAGE` も） | `Prog.raise` | 済 | |
| `RETURN`（最後に実行する文だけ） | `Shape.leave` | 葉 | `Code.return` の終わり方 `returned` を、並びの普通の終わりに対応させる規則 |
| `WHILE c DO` | `Prog.loop`、`Shape.turn` | 葉 | 回数を確かめる ASSERT との対応。回数が足りなければ並びが失敗しうることは `Control.loops_ok` にある |
| `LOOP`（中に `IF c THEN BREAK; END IF` が 1 つ） | 同上、`exitIn` | 葉 | 同上と、`Code.leave` |
| `REPEAT … UNTIL c` | 同上 | 葉 | 同上。UNTIL の条件は否定で読む |
| `FOR x IN (SELECT … FROM UNNEST([…]))`、`GENERATE_ARRAY` | `Prog.each`、`Shape.row` | 葉 | 行の並びと順序が `Rows` と同じこと、`x` の宣言と終わり。部品に `Tree.for_round` |
| 行が 0 の `FOR` | `Shape.unturned` | 葉 | 本体を行わないこと |
| ラベル、ほかの `BREAK`、`CONTINUE` | — | 断る | |

## 変数とシステム変数

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| `DECLARE x …`（型、既定の値の有無によらない） | `Shape.declare [x]` | 済 | |
| `DECLARE x, y …` | `Shape.declare` | 葉 | 書き直した文は、値の式を変数の数だけ並べた 1 つの問い合わせである（`itemOf`）。1 つの問い合わせの中の `RAND()` や時刻の値が、参照の許すものを全部含むことを確かめる |
| 繰り返しの回ごとに書き直された、同じ `DECLARE`（ほかの同名の `DECLARE` は断る） | `Scope.holdsAll` | 葉 | ブロックを出た変数と同じ名前の表が残ること |
| `SET x = e` | `Shape.set` | 済 | |
| `SET (x, y) = (e, f)`、`STRUCT(…)`、`(SELECT AS STRUCT …)` | `Shape.fields`、`Scope.fieldsQuery` | 葉 | 部品に `Tree.fields_permits` |
| `SET @@time_zone = e` | `Shape.zone`、`Scope.inZone`、`holdZone` | 葉 | `Code.zone` と、後の文の意味がその時間帯のものになること。確かな名前の定数でなければ、読んだ文は `e` を計算し、NULL か名前でない値で失敗する |

## EXECUTE IMMEDIATE と CALL

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 計算できる文字列 | `textPieces` | 葉 | 文字列を確かめる ASSERT と、`World.read` の答えが、読んだ文であること。文字列から文への対応は、解析器の答えとしてしか与えられない |
| `USING`（`?`、`@名前`） | `holders` | 葉 | 値を入れる変数。`LIMIT` の数を確かめる ASSERT |
| `INTO x` | `intoPieces`、`ItemKind.into` | 葉 | 部品に `Tree.item_into`、`picks_permits` |
| `INTO x, y` | 同上 | 葉 | 一時テーブルを通すこと。部品に `held_permits` |
| 文字列が `SET @@time_zone` | `zoneItem` | 葉 | 上の 2 つ |
| 計算できない文字列（契約） | `effectPieces` | 葉 | 参照は、`World.read` か `World.outside` の 1 つの効果。読んだ側は、ASSERT、代入、`CREATE OR REPLACE`、中身の入れ替えの並び。契約が満たされることから、並びが効果を許すことを導く |
| スクリプトの作る手続きの `CALL` | `Shape.call`、`back` | 葉 | `Code.call` と、引数、同じ名前の変数の取り置き、`OUT`、`INOUT`。部品に `call_hides`、`call_restores` |
| 外の手続きの `CALL`（契約） | `Shape.outside`、`effectPieces` | 葉 | 契約のある EXECUTE IMMEDIATE と同じ |
| `CREATE OR REPLACE PROCEDURE` | `Shape.defined` | 葉 | 読んだ文は無い。参照は、手続きを作る文が失敗しうるとする（本体の検査）。読んだ側には、その失敗が無い |

## トランザクション

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| `BEGIN`、`COMMIT` | `Shape.transaction _ none` | 葉 | 参照は、対になっていなければ失敗し、中の現在時刻を始まりのものにする |
| `BEGIN … ROLLBACK` | `Shape.transaction _ (some _)` | 葉 | 写しへの取り置きと戻し。部品に `WrittenItems.rollback` |

## テーブルについての文

| 形 | 読み取り側 | 状態 | 足りないもの |
|---|---|---|---|
| 問い合わせ、`ASSERT` | `query`、`assert` | 済 | |
| `INSERT`、`UPDATE`、`DELETE`、`MERGE`、`TRUNCATE` | `insert` など | 済 | 書かない列の既定の値は、読むときに入れる。`UPDATE … FROM` は、`MERGE` として読む。どちらも読んだ木の側にあり、対応は述べていない |
| `CREATE TABLE … AS`、列だけの `CREATE TABLE`（`TEMP`、`OR REPLACE`、`IF NOT EXISTS`） | `create` | 済 | `IF NOT EXISTS` も `Step.Ev` にある |
| `CREATE TABLE LIKE`、`COPY`、`CLONE` | `create` | 済 | 問い合わせに直した後の `Command` について |
| `DROP TABLE [IF EXISTS]` | `drop` | 済 | |
| 前のジョブで終わった一時テーブルと同じ名前を作るか消す文 | `Scope.ended` | 葉 | 先に付く静かな DROP |
| 1 つの文から複数の `Command` になるもの（キーの検査、既定の値の検査が付く文） | `keyChecks`、`RawStmt.checks` | 葉 | Flowtract の加える ASSERT が、通れば何も変えないこと |
| `CREATE FUNCTION`（SQL、一時的なものも） | `function`、`Scope.functionOf` | 葉 | `Code.function` と、呼び出しを本体に置き換えること。部品に `Tree.item_rewritten`、`item_inner` |
| `CREATE TEMP FUNCTION … LANGUAGE js`（契約） | 同上 | 葉 | 契約の関数としての意味 |
| `ALTER TABLE` の列の追加、削除、改名、型の変更 | `alter`、`Scope.alterOf` | 定義 | 読んだ側は、内容を作り直す `CREATE OR REPLACE TABLE` にする。`ALTER` そのものの意味が要る。部品に `remake_rows` |
| `ALTER TABLE` の既定の値、NOT NULL、キー、`SET OPTIONS`（列の設定も）、`ALTER VIEW SET OPTIONS` | `alter`、`options` | 定義 | 読んだ文は無い。書かれた文が失敗しうることを言えない。成功は、いまは外部確認の前提 |
| `GRANT` | `access false` | 定義 | 同上 |
| 契約のある処理が行だけを変えるテーブル | `ItemKind.refill` | 葉 | 契約の効果の一部。部品に `item_refilled` |

## どの形にも付く条件

「済」の形にも、次のどれかに当たるものは、まだ含まれない。

1. 関数の本体が別の関数を呼ぶとき（`VarTypes.Sees` を示していない）。
2. 関数の本体がテーブルを読むとき。
3. 変数の型が FLOAT64 を含むとき（`Ty.steady`。変数の表に書くと `-0` が `0` になる）。
4. NULL の配列が入りうる変数と、文書が型変換を定めていない組（`Takes`）。
5. 契約の関数と、結果が全部は決まらない組み込み関数（`Core.BuiltinFn.rests`）を使うとき。`World.Agrees` は使えず、`timely_all` で述べる。
6. 読むビューが、スクリプトの書くテーブルに依存するとき（`World.Still`）。
7. 参照に結果の無い文に行き着く実行（`Outcome.unknown`）。
8. 期限で消える行、ほかの者も書くテーブルの写し（P1-3 で扱う）。

## 失敗の扱いで決めることが要る所

参照が許す失敗を、読んだ文がまったく持たない形がある。このままでは、「書かれた文の実行は、失敗も含めて、どれも許される」は偽である。

- 読んだ文が無く、参照にも定義が無いもの: `GRANT`、`SET OPTIONS`、`ALTER` の一部
- 読んだ文が無く、参照は作るときの失敗を許すもの: `CREATE PROCEDURE` と、`CREATE FUNCTION` のうち、残るもの、`OR REPLACE` か `IF NOT EXISTS` の付くもの、本体がテーブルや、スクリプトの作っていない関数を名指しするもの（`Made`）

文が失敗しうることを読んだ側に加えると、これらを使うスクリプトは検証が成立しなくなる。もう 1 つの道は、成功を定理の前提として名指しし、同じことを外部確認として報告することである。実装者の案は後者である。どの文について、成功がいまもう報告されているかは、文ごとに確かめる。関数を作る文については、まだ確かめていない。
