# UI の形式化の試作（研究用）

結論と比較は `docs/ui-formal-study.md` にある。ここには、何があるか、どう再現するか、何が失敗したかを書く。

製品でも `formal/` でもない。どちらからも参照しない。画面は 3 つの例（一覧の幅、目的ツリー、検証結果）だけを持ち、
製品のビューワーの代わりにはならない。`formal/` の `Flowtract.Verify.Status` と `Verify.Saved.Correspondence` は、写さずにそのまま使う。

## 中身

| 場所 | 内容 |
|---|---|
| `lean/UiStudy/Html.lean` | 画面の型。要素、操作、操作が起こす変更。「画面がその操作を提供する」（`Offers`）の定義 |
| `lean/UiStudy/Data.lean`、`App.lean` | 表示するデータ、画面の状態、変更（`update`）、画面（`view`） |
| `lean/UiStudy/Props.lean` | 定理 |
| `lean/UiStudy/Css.lean` | 様式をデータとして持つ。型は「隠す」宣言を持たず、長さに上限を付ける。様式を書き出す関数には及ばない |
| `lean/UiStudy/Wire.lean` | 画面を文字列で渡す形式と、その往復の定理。外から呼ぶ入口 |
| `lean/UiStudy/Reqs.lean`、`claims.txt` | 要件の一覧と、その命題、命題が使う定義を印字した控え。`view` などの実装は、変わるものなので控えに入れない |
| `lean/UiStudy/Decl.lean` | 案 C（宣言の文書を JS が解釈する） |
| `lean/UiStudy/Probe.lean` | 手書きの JS の関数を境界値で呼ぶ |
| `js/` | 案 B。Lean の中間表現（IR）から JavaScript を作る `EmitJs.lean` と、手書きの土台 `prim.js` |
| `wasm/` | 案 A。Lean の C をランタイムごと WebAssembly にする |
| `shell/` | 描画とイベントの受け渡しだけをする JS。3 つの案で同じものを使う |
| `inventory.txt` | 画面が提供する操作の控え |
| `sample/` | 架空の店のデータ（`testdata/shop/review` から作ったカタログの変換結果）、操作の列 `shop-tree.events`、製品が計算した状態。`shop-tree` はすべて証明済みと未形式化、`shop-cx` は未証明と反例を持つ |
| `tools/` | 変換、組み立て、比較、ブラウザの検査、喪失の実験、測定 |

## 再現の手順

必要なもの: Lean 4.36.0、Python 3.10 以降、Node、Chrome と playwright-core（`PLAYWRIGHT` に場所、`CHANNEL=chrome`）。
Windows では `PYTHONUTF8=1` を設定する。`<out>` は作業用の場所。`lean/` 以外のコマンドは、このディレクトリで実行する。

```
cd lean && lake build UiStudy ui-native                          # 型検査と証明
lake env lean --run ../tools/Claims.lean                         # claims.txt と比べる
lake env lean --run ../js/EmitJs.lean UiStudy.Wire ../js/prim.js <out>/gen.js UiStudy.Wire.uiStart=start \
  UiStudy.Wire.uiEvent=event UiStudy.Wire.uiEnv=env UiStudy.Wire.uiView=view UiStudy.Wire.uiWidth=width
cd ..
python tools/probe.py lean <ui-native> js/prim.js <out>/probe.js # 土台の関数の境界値
python tools/compare.py <ui-native> <out>/gen.js - 300 5 sample/shop-tree.txt
python tools/check_states.py <ui-native> sample/shop-tree.txt sample/shop-tree.json   # shop-cx も同じに
python tools/inventory.py <ui-native> sample/shop-tree.txt sample/shop-tree.events  # inventory.txt と比べる
<ui-native> css > <out>/ui.css
cat <out>/gen.js shell/core_js.js > <out>/core.js
python tools/make_page.py js <out>/core.js sample/shop-tree.txt <out>/ui.css <out>/page.html
MODEL=<out>/core.js DATA=sample/shop-tree.txt node tools/browser_check.js <out>/page.html 100 21
```

操作の列は `python tools/traces.py <ui-native> sample/shop-tree.txt sample/shop-tree.events 600 5`（操作の数、乱数の種）で作った。
操作の控えは、この列が通った画面だけから集める。列を変えれば、控えの行が増減しうる。

ほかのカタログのデータは `tools/convert.py <カタログのディレクトリ> <出力> <状態の出力>` で作る。

喪失の実験（写しの上で変更し、製品にもこのディレクトリにも書かない）:

```
python tools/loss_study.py <repo> sample/shop-tree.txt sample/shop-tree.events sample/shop-tree.json <空の作業場所> [番号 ...]
python tools/loss_present.py <repo> <現行のページ.html> <カタログのディレクトリ> <作業場所>
```

どちらも、動かなかった段階を「実行できなかった」と印字し、1 で終わる。「通る」は、動いて何も見つけなかった段階だけに付く。

`loss_present.py` のページは `flowtract docs-site` で作り、カタログに `shop-tree` を含める。

WebAssembly（案 A）: Emscripten 7.0.5（emsdk の公式リポジトリ、commit `5ae2b4675db7bf3f066f9b2c74f6e45837e2c0dd`）と、Lean の
公式リポジトリのタグ `v4.36.0` のソースを自分の場所に置く。`wasm/gen_c.py` で Init と Std の C を作り、`wasm/build.py` で組み立てる。
引数は各ファイルの先頭にある。C の無いモジュールがあれば、その名前を印字して 1 で終わる。

測定: `node tools/measure.js 10 present=<ページ>#<プロジェクト>#<要件> study=<ページ>#<名前>#<要件> ...`

## 失敗したことと直し方

| 起きたこと | 原因と対処 |
|---|---|
| Lean のランタイムが単一スレッドの設定で翻訳できない | `thread.h` の単一スレッドの枝が `<mutex>` を読んでいない。`compat.h` で読む |
| wasm のページが始まらない | Emscripten は、宣言しない `wasmBinary` を黙って無視する。設定で宣言する |
| 定理を 1 つ足すと wasm のモジュールが 24 増えた | 証明のための import も、実行時の初期化の閉包に入る。証明を別のモジュールに置くと避けられる（未実施） |
| 土台の JS に入れた誤りのうち 2 つを、操作の列の比較が見逃した | 画面の値はその境界に届かない。`Probe.lean` を足し、2 つとも検出することを確かめた |
| 生成器に入れた誤りで、生成した JS が終わらなくなった | 比較に時間の制限を付けた |
| 「汎用の」ブラウザ検査が、殻がドラッグを渡さない誤りを見逃した | 操作のたびに、同じプログラムを横で動かした結果と比べるようにした |
| ツリーの状態の比較が、要件のページから条件が消えたことに気付かなかった | `check_states.py` が、製品の側にあってページに無い条件も数えるようにした |

検査を直した 3 件は、実験の途中で見つかったものである。直す前の検査では見逃していた。

独立したレビュー（R79）が見つけ、その後に直したもの:

| 起きたこと | 直し方 |
|---|---|
| 操作の列が `.gitignore` に当たり、コミットされていなかった。別の列では、控えの行が 1 つ増えた | 名前を変えてコミットし、作り方を書いた。控えも作り直した |
| Node やブラウザが起動しなくても「通る」と印字した | 終了コードと、最後の行を確かめる。存在しないブラウザを指定して、「実行できなかった」になることを確かめた |
| 画面の文が見えるかを、操作できる要素についてしか見ていなかった | すべての文について、大きさ、覆い、はみ出し、濃さ、対比、様式が足す文を見る |
| その検査も、乱数の操作だけでは、文の出る画面を見ずに終わることがあった（直した後の最初の実行で見つけた） | 最初の画面のリンクを順にすべて開いて見る |
| 控えが、命題の文だけを印字し、命題が使う定義を印字しなかった | 使う定義をたどって印字する（製品の定義はハッシュ） |
| ツリーの定理が、画面ではなく部品について述べていた | 画面についての `tree_complete` に替えた。未形式化、反例、古い結果の定理も、画面について述べる形に直した |

再レビューが見つけ、その後に直したもの:

| 起きたこと | 直し方 |
|---|---|
| 状態から画面の言葉への段に、証明も検査も無かった。「未証明」を「証明済み」と書く変更が、すべての段階を通った | `Words.lean` に、言葉そのものを書いた定理を置き、要件に足した。控えに言葉の関数が入る。`check_states.py` が命題の結果と件数も比べる |
| 見本に未証明の命題が無く、上の変更が画面にも現れなかった | 製品の保存結果（反例のもの）から `shop-cx` を足し、`loss_study.py` が 2 つとも比べる |
| `transform` で文を縮めても見つからなかった | 描かれた高さを測る。`filter`、回転、裏返しは残る |
| 足した命題の比較が、つまみの無い画面では条件の場所を取り違え、つまみを消す変更を「状態の違い」と数えた（通しの 1 回目で見つけた） | 場所を画面から決める。通しをやり直した |
