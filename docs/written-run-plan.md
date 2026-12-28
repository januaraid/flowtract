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
| スクリプト自身か前のノードの書いた行が、文と文の間に期限で消えない | `Code.Run` に、その規則が無い。前のノードの内容 `its` は、文の間で変わらない | 参照の意味に規則を足し、定理（`Script.Skips` と `MayGo` を通す） | 残る。読んだ文から検証の対象の並びまでは済（`WearPlan.conveys`）。続きは 6 |
| 1 つの文が、行の消える前と後の両方を見ることはない | `History.one` | 信頼境界（BigQuery の文は 1 つの時点を読む） | 述べてある |
| スクリプトの読むビューが、書くテーブルに依存しない | `World.Still` | 済み：変換が `viewsBefore` を計算し、`step_live_run` が証明する | 無くなった。ビューが書くテーブルを指すノードは、断る（`viewsFault?`） |
| ノードの送るジョブが 1 つである | `texts.length ≤ 1` | なくす（ジョブを順につなぐ） | 残る。それまで、警告 `several_jobs` がノードの名前を挙げる（`step_one_job`） |
| `ALTER` を BigQuery が断らない | `¬ W.refuses` | 対象のテーブルの列だけで決まるものは、変換の確認（`Pipeline.expectedTables`）。残りは示す前提（`alterNote`） | 前提の文との結び付きは済（`World.Alterable`、`alter_told`）。変換の確認は残る |
| 読み飛ばした文が成功する | `World.Confirmed` | 示す前提（`Delivered.statementPremises`） | 済 |
| 変数に付ける名前を持つテーブルが無い | `isScriptVar m → F m = none` | 変換の確認（`step_checked` の `named` が、入力とノードの名前について確かめている）から定理 | 残る。答えの文に名前を挙げた |
| 時間帯の名前が、正しい名前である | `W.isZone z` | 定数なら変換の確認。計算したものは、断る（`zoneComputed`） | 済。計算した時間帯は、定理ができるまで断る。要件は残る |
| 列の数と型が、宣言のとおり | `Regular`、`Fits` | 検証の成立の `Setting` と、示す前提（スキーマ） | `verified_history` では済。書かれたスクリプトの側から出すことは残る |
| 規則が何も定めない所に着かない | `Outcome.unknown` | 定理のある形では、形ごとの定理。定理の無い形では、引き受けるものがまだ無い | 残る。残る形は `docs/script-forms.md` にある |
| スクリプトの形が、`step_said_run` の述べる形である | `Says` | 定理。証明しない形は、断る | 残る。ほかの形も、今の変換は受け付けている（`docs/script-forms.md`） |
| 計算した EXECUTE IMMEDIATE の文字列の構文木が、その文字列を表す | `Prologue` の `W.read m t` | 定理か、断る。この計算は Flowtract のものなので、信頼境界には入れない | 残る |
| 後の文の時刻が、前の文の時刻より早くならない | `Rises` | 示す前提（公式文書に無い。答えの文に名前を挙げた） | 済 |
| 構文木と、解析器の答えが、書かれた文字列を表す | `Says`、`t.parsed` | 信頼境界 | 述べてある |
| 送る文が、枠組みの標準の文である。閉包の外の者が書かない。ノードがどれも成功する順に実行される | 示す前提 | 示す前提 | 済 |

引き受けるものの決まっていない仮定は、`Outcome.unknown` のうち、定理の無い形のものである。新しい仮定が要ると分かったら、この表に、引き受けるものとともに加える。

## 5. 順序

1. `World.Still` を証明する（済。`step_live_run`）。
2. 文ごとの内容で、枝を選んだ後の実行を述べ直す。同時に、期限と写しを含める（3 の 2 と 3）。
3. 時刻の順と、外の処理の世界をまとめる。
4. いくつものジョブをつなぐ。
5. `ALTER` の確認。
6. 閉包の実行を定義し、`verified_written` を証明する。受け付ける形のうち、定理の無い形は、条件を分けて、命題の無い条件として残す。

## 6. 文と文の間に期限で消える行

BigQuery は、スクリプト自身か前のノードの書いた行が、文と文の間に期限で消える実行を許す。検証の目標は、そのような実行を既に含む（`step_meanwhile`）。残るのは、書かれたスクリプトの意味 `Code.Run` にそれを許し、目標まで定理でつなぐことである。段は次のとおりで、下から順に進める。

1. 読んだ文の並び（`Script.Skips`）の文のそれぞれの後に、行の損失（`Command.Fades`）を許し、検証の対象の並びがそれを含むことを示す（済。`Script.read_written`、`script_read`、`Conveys.runs`）。どの行が消えていてよいかは、書き加えた DELETE が消してよいことで述べる（`MayGo`）。
2. 変数と分岐のある並び（`Original.Ev`、`Parts.Does`、`written_permits`、`JobsRead`）に、同じ損失を足す。変数のテーブルからは、行は消えない（済。`Original.Wears`、`Original.Wears.skips`）。
3. ノードまで（`turned_lines`、`KeepsLines`、`step_branches_run`、`verified_branches`）。スクリプトの書いたテーブルについては済（`Lapsing`、`LossPlaces`。消えうるテーブルは `Lapses` が述べる）。前のノードと、スクリプトの前からある対象の行が消えることは、時点ごとの内容の違いとして述べ、走査ごとに欠けてよい行（`Finds`）と、最初の文の前の DELETE に含める。
4. 参照の意味。`World.During` の前に、その時刻までに消えていてよい行の損失を置く。どの行が消えていてよいかは `World` の新しい欄で、宣言した期限との対応は、示す前提である。葉の証明は、損失の前後で `Like` が保たれることを 1 度使う。
5. 時刻。書き加えた DELETE の時点は、次に実行する文の時点とする（`Rising` を保つ）。

段 4 の設計（調べた結果。まだ証明していない）:

- 損失は、`World.During` の、選んだ時刻の状態で `Q` を問う前に置く。`State.Worn (W.gone s)` で、`W.gone : Nat → Perish` が新しい欄である。書かれた条件（`World.Choice`）も `During` を使うので、損失は、文の前だけでなく、IF の条件の前にも起きる。
- 読んだ側の `Control.World.test` は、状態を返さない。だから、条件と次の文の間に消えた行を、そのままでは表せない。`Control.lean`、`Loops.lean`、`Followed.lean` の全体に状態を足す代わりに、読んだスクリプトの、文と条件のそれぞれの前に、何もしない文を 1 つ足した `Flow (α ⊕ α)` を作り、損失をその文の後に置く。
  `written_permits` は、そのまま使える（`Control.Op.For` の `plain` と `gated`）。できた並びから、何もしない文を除き、その損失を 1 つ前の文の後へ移す補題（`Original.Wears` について）を足す。最初の文の前の状態は空なので、移す先の無い損失は無い。
- `G` は、文の意味ごとの損失である。違う場所の文が同じ意味を持たないように、場所ごとに違う番号を `Meaning.on` で付ける。
- `readsAny` は、文と条件の前に損失を許す形に変える。`Like` が損失の前後で保たれること（`Like.drift`）は、`State.More.worn` から出る。変数のテーブルは、`W.gone` に入らない。
- `Lapsing` の `MayGo` は、書き加えた DELETE の時点で期限を過ぎていることを求める。その時点を、次の文の時刻とする（段 5）。

これらは、`ReferenceSim.lean`、`ReferenceStraight.lean`、`ReferenceJoin.lean`、`ReferenceNodes.lean` と、葉の証明のファイルに触れる。`docs/script-forms.md` の表で「独立」とした形の、新しいファイルには触れない。
