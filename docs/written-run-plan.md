# 書かれた SQL から検証の成立までを 1 つの定理にする計画（P1-8）

2026-12-28、`wip/d20-script` の b4fc273e の時点。実装者の計画であり、オーナーの決定でも承認でもない。証明の済んだことの記録は `formal/Flowtract/TrustBoundary.lean` と、`formal/Flowtract/Traceability.lean` の各条件の「述べていないこと」にある。この文書は、残る仮定と、それを誰が引き受けるかを挙げる。

## 1. 目標の命題

検証が成立したなら、**書かれたままの文**の、許されるどの実行も、正常に終わり、どの要求も満たす。

```
theorem verified_written (i : Input) (L : Project)
  (hstep  : step sha si = .done format toFile i.translation)          -- この変換が渡された
  (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape)       -- 仕様の形
  (hf     : FactsHold i L)                                            -- カーネルの答え
  (h      : Cli.exitCode (outcome i) = 0)                             -- 検証の成立
  (c : Case)                                                          -- テーブルの有無と全件更新
  (hH : i.translation.History c H) (hin : 宣言のとおりの入力)         -- 文ごとに見つける内容
  (R : 書かれた閉包の実行)                                            -- 下の 2
  (hR : R は、H と E と c に合う)  -- 変換の作った `start`、`before` を使わずに述べる
  (ha : 述べた前提が成り立つ) :
  R は成功で終わる ∧
  ∀ p ∈ i.spec.propositions, p.kind = .post → 対象の内容は、p の命題を満たす
```

結論に「または」と「ある」を置かない。`Outcome.unknown`（規則が何も定めない文に着くこと）は成功に数えないので、結論の 1 つ目は、そこに着かないことも述べる。着きうる形は、仮定に移して隠さず、4 の表に残す。

## 2. 書かれた閉包の実行

`Reference*.lean` の `Code.Run` を、閉包の全体に広げる。変換の定義の名前は、使わない。

* 閉包のノードを、依存の順に実行する。ノードのジョブを、送る順に実行する。ジョブごとに、変数・一時テーブル・トランザクションを新しくする。
* ジョブの本体は、送る文字列の構文木と、場所ごとの解析の答えが表す `Code`（`Says`）である。
* 文が前からあるテーブルから見つける内容は、`H` のその文の時点のものである。閉包の前のノードが作ったテーブルは、そのノードの実行が残した内容である。
* 前からあるビューは、読むときに評価する（`World.before`）。
* どのノードかが失敗すれば、閉包の実行は失敗である。

## 3. つなぐ順序

1. 書かれた `Code` の実行から、枝を選んだ後の文の並びの実行へ（`Code.run_said`、`step_said_run` の中身。済）。
2. それを、文ごとの内容 `H` で言い直す（済。`Delivered.Moments`）。
3. 文の並びの実行から、期限で消える行と、ほかの者も書くテーブルの写しを含む実行へ（`step_meanwhile` の `Leaves`。`Leaves` から先は済）。
4. 閉包の全体の変換の実行 `Delivered.EvAt` へ（`step_meanwhile`。済）。
5. 正常終了と要求へ（`verified_history`。済）。

3 が残る。`step_meanwhile` は、文の並びが行き詰まる実行については何も言わないので、行き詰まらないことも要る。

## 4. 残る仮定と、引き受けるもの

引き受けるものは、次の 4 つのどれかである。**定理**（変換から証明する）、**変換の確認**（`step` が計算して、成り立たなければ断る）、**検証の成立**（終了コード 0 から出る）、**示す前提**（答えが利用者に示す）。

| 仮定 | 今どこにあるか | 引き受けるもの | 状態 |
|---|---|---|---|
| パイプラインが失敗しえない | `step_said_run` の `normal` | 検証の成立（正常終了の証明。`verified_history` の 1 つ目の結論） | `verified_branches` で、枝を選んだ後についてだけ、つないだ。書かれたスクリプトについては残る |
| 外の処理の答えが、製品の 1 つの世界のもの | `World` と `RunWorld` の対応 | 契約の内容は示す前提。答えを 1 つの世界にまとめることは定理（`timely_all`） | 答えの 1 つずつが入ることは済。まとめることは残る |
| 外の処理の答えが、宣言した数の列を持つ | `Hands.total` など | 示す前提（契約の一部） | 答えの文に名前を挙げた（b4fc273e） |
| 関数の意味が、文の始まりの時刻の順に並ぶ | `Chosen.ordered`、`hA` | 定理（`MomentsFit` から。`E` は、実行の時刻から選ぶ） | 残る |
| 読むだけの入力の内容が、文の間で変わらない | 仮定ではなくなった | 済み：`step_said_run`、`step_branches_run`、`verified_branches` は、時点ごとの内容 `T` で述べる | 済 |
| 前後の文が書くほかのテーブルを、その間にほかの者が変えない | `Delivered.Moments` の `alone` | ほかの者が書かないと分かるものは示す前提（`aloneText`）。ほかは、写しを加える形で定理（3 の 3） | 残る。前提か警告 `written_alone` がテーブルの名前を挙げる（`Translate.step_alone_named`） |
| 1 つの文を、いくつもの問い合わせとして読んだとき、どれも同じ時点を読む | `splitWarning n.name ∈ d.warnings → ∀ i j, T i = T j` | 定理（そのような文を `Says` の形に加え、時点を共有させる） | 残る。警告 `statement_in_parts` がノードの名前を挙げる |
| 期限で消える行のために加えた文が、書かれたスクリプトの結果を失わせない | 仮定ではなくなった | 済み：`WearPlan.conveys`。期限つきの依存先の内容の形は、変換が `wearsKnown` を計算する | 済。形の分からないノードは、警告 `works_on_copy` が名前を挙げる |
| ほかの者も書くテーブルの写しで働かない | `copyWarning n.name ∉ d.warnings` | 定理（写しを加える形。3 の 3 の残り） | 残る。それまで、警告 `works_on_copy` がノードの名前を挙げる |
| 前のノードの書いた行と、スクリプトの前から在る行が、文と文の間に期限で消えない | 仮定ではなくなった | 済み：読むだけのテーブルは `Elapsed`、前から在る対象のテーブルは `Opened`、書かれたスクリプトの側は 2 つを合わせた `Aged`（`step_written_run` から `step_live_run` まで）。行が期限を過ぎていることは `Elapsed` の中と `Overdue` が述べる | 済。写しで働きうるノード（警告 `works_on_copy`）では、行の消えない実行だけを述べる |
| 欠けている行、消える行は、期限を宣言したテーブルの、宣言した期限を過ぎた行だけである | `Aged.found`（中の `Elapsed`）、`Overdue` | 示す前提（`Adapter.expirationPremise`：宣言のほかに古さで消えるものは無く、期限は宣言より短くなく、行は文の始まりから 24 時間以内に読む） | 済。`Aged.opens` は世界について何も求めない（前から在る行を状態に置くという定めで、内容から決まる） |
| 開いているトランザクションの間に、行が期限で消えない | `Code.Run` の `World.Ages`、`World.still` | 示す前提（`transactionNote`）と信頼境界（公式文書のスナップショット分離） | 済 |
| 1 つの時刻の世界では、どのノードの現在の時刻も同じである | `Overdue` の 3 つ目 | 定理（1 つの実行から世界を選ぶときに、そう選ぶ） | 選び方については済み：世界の時計を時刻だけから取れば成り立つ（`overdue_clock`）。全体の実行の世界（`wip/d20-sound` の `Lawful.means`）はそう取る。つなぐまで、警告 `statements_added` が、証明していない前提として述べる |
| 途中の RETURN の後の文を、書かれた側と同じ所に移した | 仮定ではなくなった（形について） | 済み：`listFlow_gathers`、`ladder_gathers`、`gathers_trail`。1 つの文から読んだもの（ブロック、ハンドラー、`CASE x`、CALL、繰り返しの組み立て）が `Gathers` の形であることは、`statementFlow` の式から見て取れるが、定理は、文の並びと、IF と CASE の分岐の並びについてだけ | 残りは、`Told` を計算するときに合わせて扱う |
| 1 つの文が、行の消える前と後の両方を見ることはない | `History.one` | 信頼境界（BigQuery の文は 1 つの時点を読む） | 述べてある |
| スクリプトの読むビューが、書くテーブルに依存しない | `World.Still` | 済み：変換が `viewsBefore` を計算し、`step_live_run` が証明する | 無くなった。ビューが書くテーブルを指すノードは、断る（`viewsFault?`） |
| ノードの送るジョブが 1 つである | `texts.length ≤ 1` | なくす（ジョブを順につなぐ） | `Told` の形については仮定ではなくなった：書かれたジョブを順に行う実行（`Chained`）は、読んだジョブの並びにもノードの並びにも許される（`jobs_permit`、`step_told_run` と `step_shown_run` の 2 つ目の部分）。残りは 2 つ：渡された変換のジョブがその形であること（1 つのジョブのときと同じ）と、後のジョブが、前のジョブの一時テーブルと同じ名前を作る形（`Between.left`。読んだ側は、先に DROP と CREATE を加える）。それまで、警告 `several_jobs` がノードの名前を挙げる（`step_one_job`） |
| `ALTER` を BigQuery が断らない | `¬ W.refuses` | 対象のテーブルの列だけで決まるものは、変換の確認（`Pipeline.expectedTables`）。残りは示す前提（`alterNote`） | 済：文の前の列は報告の挙げる列と同じ（`step_columns_before`、`known_schema_of_run`）で、長さと NOT NULL を当てにする文には前提の文がある（`alter_exact`）。`W.refuses` を渡された変換から導くことは、`Told` に ALTER を加えるときに行う |
| 読み飛ばした文が成功する | `World.Confirmed` | 示す前提（`Delivered.statementPremises`） | 済 |
| 変数に付ける名前を持つテーブルが無い | `isScriptVar m → F m = none` | 変換の確認（`step_checked` の `named` が、入力とノードの名前について確かめている）から定理 | 残る。答えの文に名前を挙げた |
| 時間帯の名前が、正しい名前である | `W.isZone z` | 定数なら変換の確認。計算したものは、断る（`zoneComputed`） | 済。計算した時間帯は、定理ができるまで断る。要件は残る |
| 列の数と型が、宣言のとおり | `Regular`、`Fits` | 検証の成立の `Setting` と、示す前提（スキーマ） | `verified_history` では済。書かれたスクリプトの側から出すことは残る |
| 規則が何も定めない所に着かない | `Outcome.unknown` | 定理のある形では、形ごとの定理。定理の無い形では、引き受けるものがまだ無い | 残る。残る形は `docs/script-forms.md` にある |
| スクリプトの形が、`step_said_run` の述べる形である | `Says` | 定理。証明しない形は、断る | ほかの形は、次の行の `Told` として確かめる |
| スクリプトの形が `Told` である（`step_told_run`、`step_shown_run`） | 仮定ではなくなった | 変換が計算する（`Desk.shapes`。`Desk.follows` の一部）。通れば `Told` であることは定理（`shapesOf_ok`、`step_shaped_run`） | 済。通らないスクリプトは断る（下の「断る形」） |
| 検査が、別に示すこととして返したもの（`Owed`）：確かめの文に結果があること（`weighs`、`around`、`ready`） | `step_shaped_run` の `Owed.Met` | 定理（確かめの文は、どの内容にも結果がある）。証明しない間は、報告に載せる | **残る。報告に載っていない** |
| 同じく、何も読まなかった CREATE TABLE IF NOT EXISTS のテーブルが、その前に在ること（`stands`） | `Owed.Met` | 定理（変換は、テーブルが在ると分かる所でだけ、何も読まない）。証明しない間は、報告に載せる | **残る。報告に載っていない** |
| 場所のために読んだ文、条件、式が、その場所の文字列への解析器の答えである | `step_shaped_run` の書かれたコード | 定理（`wip/d20-branch` の `AnswerFor`、`item_change`、`item_makes`）につなぐ。`Told` は、構文木だけから分かるもの（変数の名前、宣言の型、文の種類、書くテーブル）を場所と比べる（`StatementKind.fits`） | **残る。報告に載っていない** |
| 同じく、行も列も変えない文と、関数を作る文を、BigQuery が断らないこと（`accepted`、`makes`） | `Owed.Met` | 示す前提（`Delivered.statementPremises` と、SQL が BigQuery で正しいこと） | 前提の文はある。`Owed.Met` をそこから出す定理は、残る |
| 同じく、外の処理に渡す式に、値かエラーのどちらかがあること（`total`） | `Owed.Met` | 定理。変数と定数からなる式は、変換が計算する（`settledB`）。契約の無い関数と型の変換を含む式は、モデルに意味があることから示せる（`case_settles`） | **残る。報告に載っていない** |
| 同じく、外の処理が、契約の述べるとおりにすること（`keeps`） | `Owed.Met` | 示す前提（`effectNote`） | 前提の文はある。計算できない文字列の値は契約の入力でないこと、それで結果が変わるなら `same` を書かないことは、`docs/external-contracts.md` にある |
| 控えのテーブルの名前（`heldName`）を持つテーブルが、前から無い | 仮定ではなくなった | 変換が確かめる（`Desk.apart`、`Desk.apart_held`）。名前は `flowtract_saved_` と数字だけのものに限った | 済（宣言した入力とノード自身のテーブルについて） |
| 宣言した入力とノード自身のテーブルのほかに、名前の部分が 3 つでないテーブルが、前から無い | `step_shaped_run` の最後の仮定 | BigQuery のテーブルの名前についての前提。前のノードの名前については、変換の確認にできる | **残る。報告に載っていない** |
| BEGIN と ROLLBACK の間の文が、BEGIN の前の変数に書かない（`fresh`） | `made_restored` | 変換が計算する | 残る。`ROLLBACK` は、それまで断るので、いまは使われない |
| トランザクションの中で、期限により行が消えない（`Calm`） | `Told.undone`、`Matched.undone` | 目標の側は、開いているトランザクションの文の間にも行が消えることを許す（`plannedOf` が、どの文の後にも置く）。だから、`COMMIT` の形では要らない | `ROLLBACK` の形にだけ残る。いまは断る |
| ROLLBACK が戻すテーブルが、BEGIN の前に在って列が合う（`Stood`） | `Told.undone` | 変換が計算する | 残る。いまは断る |
| 時間帯を設定した後の、GENERATE_ARRAY の意味（`Generates`） | `step_told_run` | 定理 | 残る。`SET @@time_zone` は、それまで断る |
| 計算した EXECUTE IMMEDIATE の文字列を、BigQuery が、読んだ文と読む（`reads`、`picks`） | `Owed.Met`、`Prologue` の `W.read m t` | 定理。確かめる文と中の文を同じ文字列から書くことは `EffectsDeclared` にあり、USING の値を書き込むことと、解析器の答えにつなぐことが要る。書き込みは Flowtract のものなので、信頼境界には入れない | **残る。報告に載っていない** |
| 後の文の時刻が、前の文の時刻より早くならない | `World.Ages` | 示す前提（公式文書に無い。答えの文に名前を挙げた） | 済 |
| 構文木と、解析器の答えが、書かれた文字列を表す | `Says`、`t.parsed` | 信頼境界 | 述べてある |
| 送る文が、枠組みの標準の文である。閉包の外の者が書かない。ノードがどれも成功する順に実行される | 示す前提 | 示す前提 | 済 |
| 1 つの式や文の中で、終わり方が黙って消えない | `Reference.lean` の頭書き（`Expr.Ev`、`Stmt.Ev`、`Step.Ev` の中では、部分の値のうち、残りに終わり方が無いものは、終わり方のある値と並べば、`unknown` にならずに消える。INSERT、UPDATE、DELETE、MERGE も同じ） | 定理（受け付ける形では、部分のどの値にも、残りの終わり方がある）か、参照の側で `unknown` にする規則 | 残る。形ごとの「`unknown` が無い、終わらない実行が無い」（`docs/whole-run-design.md` の X1）と一緒に扱う。INSERT、UPDATE、DELETE、TRUNCATE、MERGE については、`wip/d20-sound` の `ReferenceChanges.lean`（`Dml.outcome`、条件は `Dml.Fits`）が証明する。統合の後は、その名前を使う |

引き受けるものの決まっていない仮定は、`Outcome.unknown` のうち、定理の無い形のものである。新しい仮定が要ると分かったら、この表に、引き受けるものとともに加える。

### 断る形

変換は、どのスクリプトも、書かれたスクリプトと比べる。比べられないものは 4 で断り、止まった所を理由に書く（`shapeText`）。要件は残る。どれも、足りないものを足せば受け付ける。

| 形 | 足りないもの | 利用者の逃げ道 |
|---|---|---|
| ROLLBACK | 組み立て（`candidate`）と、`Told.undone` の条件（`fresh`、`Stood`、`Calm`）の計算。`Told` と `Matched` の構成子はある | 書く前に `IF` で分ける |
| 既定の時間帯を設定する文字列の EXECUTE IMMEDIATE | `SET @@time_zone` と同じ | 関数ごとに時間帯を書く |
| 引数の型に長さか桁数のある手続き、本体で関数を作る手続き、一番外側でない所の CREATE PROCEDURE | 手続きと CALL は比べられるようになった（`Told.procedure`、`called`）。これらは、引数の制限、本体の後に残る関数、手続きの見える範囲についての計算が無い | 制限を書かない。一番外側で作る |
| SET @@time_zone | 設定の後の文についての `Stands`（いまは、時間帯の設定が無い所だけを述べる）と、`Generates` | 関数ごとに時間帯を書く |
| 列を変える ALTER | 書かれた操作から `Code.alter` を組み立てること。`Matched.alter` はある | `CREATE OR REPLACE TABLE … AS SELECT` |
| 本体に問い合わせのある関数、ANY TYPE の引数を持つ関数 | 関数の定義についての条件（`Flat`、`outsideB`）を広げること | 本体を直接書く |
| CREATE TABLE FUNCTION | 書かれたスクリプトの対応する形 | 本体を直接書く |
| 本体が必ず失敗する WHILE | 本体を読まないので、書かれた本体が失敗することを確かめる方法 | `IF` と `RAISE` で書く |

## 5. 順序

1. `World.Still` を証明する（済。`step_live_run`）。
2. 文ごとの内容で、枝を選んだ後の実行を述べ直す。同時に、期限と写しを含める（3 の 2 と 3）。
3. 時刻の順と、外の処理の世界をまとめる。
4. いくつものジョブをつなぐ。`Told` の形については済み（`jobs_permit`、`step_told_run`）。全体の定理の `Jobs` につなぐことが残る。
5. `ALTER` の確認（済）。
6. 閉包の実行を定義し、`verified_written` を証明する。受け付ける形のうち、定理の無い形は、条件を分けて、命題の無い条件として残す。

## 6. 文と文の間に期限で消える行

BigQuery は、スクリプト自身か前のノードの書いた行が、文と文の間に期限で消える実行を許す。検証の目標は、そのような実行を既に含む（`step_meanwhile`）。残るのは、書かれたスクリプトの意味 `Code.Run` にそれを許し、目標まで定理でつなぐことである。段は次のとおりで、下から順に進める。

1. 読んだ文の並び（`Script.Skips`）の文のそれぞれの後に、行の損失（`Command.Fades`）を許し、検証の対象の並びがそれを含むことを示す（済。`Script.read_written`、`script_read`、`Conveys.runs`）。どの行が消えていてよいかは、書き加えた DELETE が消してよいことで述べる（`MayGo`）。
2. 変数と分岐のある並び（`Original.Ev`、`Parts.Does`、`written_permits`、`JobsRead`）に、同じ損失を足す。変数のテーブルからは、行は消えない（済。`Original.Wears`、`Original.Wears.skips`）。
3. ノードまで（`turned_lines`、`KeepsLines`、`step_branches_run`、`verified_branches`）。（済。スクリプトの書いたテーブルは `Lapsing`、`LossPlaces` で、消えうるテーブルは `Lapses` が述べる。前のノードの書いたテーブルと入力の行が消えることは、文の意味ごとの内容の違い `Elapsed` として述べ、走査ごとに欠けてよい行に含める。スクリプトの前から在る対象の行は、最初から状態に置き（`Opened`）、最初の文の前の DELETE に含める。）
4. 参照の意味。`World.During` の前に、その時刻までに消えていてよい行の損失を置く。どの行が消えていてよいかは `World` の新しい欄で、宣言した期限との対応は、示す前提である。葉の証明は、損失の前後で `Like` が保たれることを 1 度使う。（済。`World.gone`、`Level`、`lapsing_gone`）
5. 時刻。書き加えた DELETE の時点は、次に実行する文の時点とする（`Rising` を保つ）。（済。`timeAt`、最後の文の後は、書かれた実行の終わりの時刻）

読んだ側の損失の場所（済）: 損失は、文の後ではなく、文と条件のそれぞれの始まる前に起きる。条件を計算した後の状態は、`Control.World.test` が返す。だから、条件と、その先の部分の最初の文の間に消えた行も含む。`G` は、始まる文や条件の意味で引き、最後の文の後の損失は `last` で別に述べる（`Original.Wears`、`Parts.Does`、`AlongBranches`、`Lapsing`）。加えた計算の文の前の損失は、その計算の前に移せる（`goneBefore`、`Original.Wears.skips`）。

段 4 の設計（証明した。トランザクションのあるものも含む）:

- 損失は、書かれたスクリプトのつなぎ目に置く。前の文と後の文の間、条件と分岐の間、繰り返しの回の間、手続きと計算した文字列の本体の前と後である。どの観測の前にもつなぎ目があるので、文の途中には要らない。葉の補題（文 1 つの対応）は、変えずに使う。
- どの行が消えていてよいかは `World` の新しい欄 `gone : Nat → Perish`（その時刻までに消えていてよい行。時刻が進むと増える）で、宣言した期限との対応は、示す前提である。変数のテーブルは入らない。
- 読むものの無い文では、書かれた側だけで行が消える。その遅れを、状態の対応に入れる（読んだ側の状態から、`gone` の許す行が消えたものが、`Level` で対応する）。遅れは、次の文の始まる前の損失になる。
- 開いているトランザクションの中では、行は消えない。始まりの前（`World.Started`）と、終わりの後に消える。根拠は、公式文書のスナップショット分離で、期限の場合を名指しする文は無いので、`transactionNote` が挙げる。`ROLLBACK` で終わるものは、中の実行を、消えない周り（`World.still`）の実行に移して証明する（`ReferenceCalm.lean`）。
- `gone` は、文の時刻で引く。トランザクションの外では、現在の時刻を返す関数の時刻と、文の始まる時刻は同じなので、時刻は場所ごとに 1 つで足りる。
- `Lapsing` の `MayGo` は、書き加えた DELETE の時点で期限を過ぎていることを求める。その時点を、次の文の時刻とする（段 5）。

前から在る対象の行を、外の内容ではなく状態に置く理由: 外の内容の違いは、読むたびに独立に欠けてよい、としか言えない。対象の行は、消えたら戻らず、後の文が書き足す行と合わせて残るので、書いた行と同じ扱いが要る。

期限つきのテーブルの上のビュー: ビューの問い合わせは、読む文の時点で計算され、その走査は、消えうる行が欠けてよいものに替えてある（`Stmt.lossy`）。だから、ビューについて新しい仮定は要らない（`World.ViewsBut`）。読んだ時点の結果を写し取ったビューは対象だけで、それを読むノードは無い。

これらは、`ReferenceSim.lean`、`ReferenceStraight.lean`、`ReferenceJoin.lean`、`ReferenceNodes.lean` と、葉の証明のファイルに触れる。`docs/script-forms.md` の表で「独立」とした形の、新しいファイルには触れない。
