# 前までの実行の内容を読むパイプラインの試行と、順序の無い参照の測定

検討の記録であり、製品の一部でも、常設のテストでもない。例はすべて架空で、BigQuery には接続していない。結果の読み方と判断は [docs/earlier-contents-design.md](../../docs/earlier-contents-design.md) にある。

## 中身

- `mk.py`: 架空の Dataform のコンパイル結果を書く関数。Dataform が出力したものではない。
- `cases.py`、`extra.py`: 変換の試行に使った入力を、実行した場所に書く。
- `measure.py k s 出力先 [fixed]`: 順序の無い参照が `k` 個、作る側の文が `s` 個の入力を書く。`fixed` を付けると、見る内容の組を 1 つに固定する。
- `proof.py k s [fixed]`: その入力についての証明を書く。
- `lean/`: 試行に使った入力のスキーマ、要件、証明（`begun`、`beguninc`、`past`）。`lean/measure/`: 測定に使ったスキーマと要件。
- `unordered.py`: 順序の決まらない読み取りの、変換の試行に使った入力（`d_` で始まるもの）。`lean/unordered/`: そのうち `d_left` のスキーマ、要件、証明。

## 2026-12-28 の結果

道具は、`82977bea` からビルドした Lean のプログラム 4 つと、公開版 `v0.1.0-dev.6` のコマンド（同じアナライザーを含む）。Linux、4 コア、メモリ 15 GB。

| 入力 | 内容 | `verify` |
|---|---|---|
| `begun` | 読む前に `CREATE TABLE IF NOT EXISTS` を送る。最終テーブルは毎回作り直す | 0（初回の実行を含めて成立） |
| `beguninc` | 同じ。最終テーブルは内容を保つ | 0（初回の実行を含めて成立） |
| `past` | 読む前に作らない | 1（行の性質は証明済み。初回の実行が失敗する反例を確認） |

`measure.py` の 8 つの入力は、すべて 0 で終わった。

順序の決まらない読み取りを変換に入れた後（同じ日の、より後のビルド）。

| 入力 | 内容 | 結果 |
|---|---|---|
| `d_left` | 1 つの文が、順序の決まらないテーブルを自分自身と結合する | `verify` 1（要件は証明済み。最初の実行が失敗する反例を確認。予想どおり） |
| `d_two`、`d_both`、`d_readers`、`d_target`、`d_unclear` | 参照が 2 つ、対象も同じテーブルを読む、読むノードが 2 つ、対象が読む、書くか分からない要素がある | `translate` 0 |
| `d_viewr`、`d_viewa`、`d_incm`、`d_incr`、`d_writer`、`d_pre`、`d_circle` | 読む側か作る側がビューか増分更新、ほかに書くもの、前の文、輪 | `translate` 4（理由と道を示す） |
| `d_nodecl` | 列の宣言が無い（`mart.a (before)` を宣言しないスキーマで動かす） | `translate` 3 |
| `d_cols`、`d_colsx` | 宣言した列が、パイプラインの作る列と違う（それぞれの宣言で動かす） | `translate` 4 |

`d_circle` には、`mart.r (before)` の宣言も要る。

読む前にテーブルを無ければ作る文と合わせたもの（`mart.mk` が `CREATE TABLE IF NOT EXISTS mart.a` を送る）。

| 入力 | 内容 | 結果 |
|---|---|---|
| `db_ok` | 読むノードと作るノードの両方が `mart.mk` に依存する | `verify` 0（最初の実行を含めて成立。証明は `lean/unordered-begun/`） |
| `db_prev`、`db_two` | 前の文で送る別のテーブルのノード、読むノードが 2 つ | `translate` 0 |
| `db_reader`、`db_maker` | 片方だけが依存する | `translate` 4（理由と道を示す） |
| `db_part` | 作るノードと違う分割で作る | `translate` 4 |

ログのテーブル `raw.log` に、対象のノードと、順序の決まらない `mart.g` の両方が書くもの（`logs.py`。`raw.log` をスキーマに宣言し、それについての前提を要件に書いた）。

| 入力 | 内容 | `instruct` |
|---|---|---|
| `l_pre` | 対象のノードの前の文が、自分が書く前に `raw.log` を読む | 3（先に書いたかもしれない行についての前提を断る） |
| `l_op` | 対象は `raw.log` を読むだけで、別の操作が書く | 0。**この形は、まだ断れていない。** 対象のノードが書かないテーブルについては、ほかに書くものの順序を、変換が前提の検査に渡していない |

ビューと、後から書くノードや、順序の決まらないノードが重なるもの（`views.py`）。BigQuery は、ビューを、読むたびに計算する。

| 入力 | 内容 | `translate` |
|---|---|---|
| `w_late`・`w_ve`・`w_ev`・`w_mid`・`w_mid2`・`w_self`・`w_declared` | `raw.log` のビューがあり、ほかのノードの前後の文が `raw.log` に書く。順序は、ビューの後、決まらない、ビューの前など | 4 |
| `w_past` | ビューが、`mart.a` の前までの内容を読み、それを読むノードは、必ず `mart.a` より先に終わる | 0 |
| `w_pastno` | 同じビューで、`mart.a` との順序が決まらない | 4 |
| `w_pastaft`・`w_begin` | `mart.a` が、自分の前までの内容を読むビューを待つか、読む | 4 |

順序の決まらない読み取りの読む側か作る側に、列や行を変えずに別の要素が触れるもの（`late.py`。`mart.r` が `mart.a` を、順序を宣言せずに読む）。

| 入力 | 内容 | `translate` |
|---|---|---|
| `q_keyr` | 別の操作が、読む側の `mart.r` に主キーを付ける | 4（読む側に、問い合わせのほかのものが付くため） |
| `q_keya` | 別の操作が、作る側の `mart.a` に主キーを付ける | 4（`mart.a` にほかに書くものがあるとして、読み取りの段階で断る） |
| `q_fn`・`q_fnno` | 読む側が、別の操作の作る関数を呼ぶ | 4（読む側に、問い合わせのほかのものが付くため） |

## もう一度行うとき

`Day/` に `Inputs.lean`、`Requirements.lean`、`Proofs.lean` を置いた Lean のプロジェクトを作り、`flowtract instruct --task prove` で `Day/Goals.lean` を作ってから、`flowtract verify` を動かす。対象は `demo-shop.mart.final`、定数は `Day.inputs`、`Day.systems`、`Day.evidence`。
