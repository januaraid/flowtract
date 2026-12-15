# 形式命題の読み下し: 調査 E5-A の報告

この文書は、Lean の形式命題を、Lean や論理記号を読めない人がレビューできる日本語の仕様風の文に、
**決定的に**読み下せるかを調べた結果である。調査用の試作（`research/readback/`、製品コードではない）を作り、
Flowtract 自身の仕様と題材プロジェクトの命題すべてに実際にかけて、その出力で評価した。

- 書いたのは実装者（AI）である。ここにある設計、評価、推奨はどれも**承認されていない**。採否はオーナーの判断である。
- この文書に載せた「読み下し」は、すべて試作プログラムが出力した文字列を、スクリプトで機械的に貼り込んだものである。
  人や AI が書いた読み下しは 1 つも無い。著者（仕様を書いた人）の文は「著者の記述」と明示して区別してある。
- 数は、1 台の Windows 開発機での 1 回の実行（2 回実行して出力がバイト単位で一致）の結果である。有限回の実行であり、証明ではない。
- 独立したレビューは受けていない。人による読みやすさの評価（利用者テスト）も行っていない。5 章の講評は実装者のものである。

## 1. 結論の要約

1. **機械的な読み下しは成立する**。両方のコーパスの 774 命題すべてに読み下しが出た（読み下せなかった命題は 0）。
   Lean の表記のまま残った部分があるのは 8 命題（`match` 式 8 か所と証明項 1 か所）だけである。
2. **ただし「読める」と「理解できる」は別である**。読み下しの語のおよそ 3 分の 1 は、仕様が定義した名前
   （`mkReport`、`HasAnomaly`、`expectedRows` …）をそのまま出したものである。論理の骨組み（誰について、何が前提で、
   何が結論か、「かつ」か「または」か）は日本語になるが、名前の意味は、著者の説明か、定義の展開をたどらないと分からない。
   固定の句だけで読めた命題（区分 A）は、Flowtract 自身の仕様には 1 つも無く、題材の要件の文に 3 つある。
3. **業務要件に近い命題ほどよく読める**。題材の要件の文（金額が正、行の個数の比較）は、定義を 1 段たどれば
   業務の言葉に近い文になる。Flowtract 自身の仕様の大きな定理（検証の成立条件など）は、正しく読み下されるが、
   長さと名前の多さで、業務担当者が単独でレビューできる文にはならない。
4. **対応の保証は「構造」までである**。読み下しの木が元の項と同じ構造であることは、実行のたびに 2 段の逆変換で照合する。
   句の言い回しが意味に合っていること、日本語として誤読されないことは、機械では保証できず、固定の句の表
   （110 個）を人が一度レビューする必要がある。
5. **推奨**（7 章）: 構造化した文（入れ子の箇条書き）を主、表の形を従として E5-C で製品に入れる。定義は名前のまま出して、
   その場で展開できるようにする。数式と Lean の表記は今のまま残し、読み下しはそれらと同じ表示モデルから作って、
   部分ごとに対応づける。読み下しは「機械が命題から作った文」と表示し、著者の説明とは常に区別する。

## 2. 調べた範囲と方法

### 2.1 コーパス

| コーパス | 中身 | 命題の数 | 表示モデルの節の数 |
|---|---|---|---|
| `flowtract` | `Flowtract.Traceability.requirements` の条件に挙がっている定理の文（条件 254、うち形式命題のある条件 221） | 463 | 22,297 |
| `flowtract-supporting` | 同じ索引の、条件の下ではなく要件の定理一覧だけに挙がっている定理の文 | 287 | 11,262 |
| `project` | 題材プロジェクト（testdata/shop の Dataform 側）の要件の文 5、前提の条件 1、生成された証明目標 18 | 24 | 254 |

- 題材の内訳: `Shop`（`amountsPositive`、`onlyQualifyingOrders`、`allQualifyingOrders` と、その事後条件・正常実行・
  充足可能性の目標）、`Shop.PipelineTest`、`Shop.CounterexampleTest`。
- 「節の数」は、カタログの数式と同じ表示モデル（`Generator.Math` の `N`）の節の数で、命題の大きさの目安に使った。
- 要件の文と前提の条件は、`ReqDef` の `post`、`AssumptionDef` の `pred` を取り出して読んだ。

### 2.2 方法

試作は Lean で書き、コンパイル済みの実物の環境（形式パッケージと題材プロジェクト）を読み込んで動く。製品のコマンドと
カタログの出力は変えていない（`formal/` 以下は 1 行も変更していない）。処理は次の順である。

1. 命題の項を、カタログの数式と同じ規則表（`Generator.Math.conv`）で表示モデル `N` にする。`N` から項を組み直し、
   元の項と一致するかを照合する（カタログの数式と同じ照合）。
2. `N` を「読みのモデル」`Rd` にまとめる。`Rd` は、対象と前提の並びと結論（∀ と → の連なり）、存在（∃ と条件）、
   「すべて」「少なくとも 1 つ」「否定」「同値」、それ以外の 1 つの文、のどれかである。`Rd` から `N` に戻し、
   そこから組み直した項が元の項と一致するかを、もう一度照合する。
3. `Rd` を、固定の句の表（`Readback/Vocab.lean`）で文にする。同じ木から、構造化した文、表の形、逐語の 1 行の 3 つを出す。
4. どの規則でも読めない部分は、Lean の表記のまま `‹ … ›` で囲んで出し、理由の符号を付ける。

出力は命題ごとの JSON（`research/readback/README.md` に形を書いた）で、読み下しの木の各節は、種類、固定の句の識別子、
部分項の位置（パス）、由来の区分（固定の句・定義の名前・変数・リテラル・Lean の表記）を持つ。

### 2.3 構文要素の出現数（機械的に数えたもの）

読み下しの規則が当たった回数と、その規則が 1 回以上当たった命題の数である（`flowtract` は 463 命題、
`flowtract-supporting` は 287 命題、`project` は 24 命題）。

| 構文要素 | 規則 | flowtract（回; 命題） | supporting（回; 命題） | project（回; 命題） |
|---|---|---|---|---|
| 全称 ∀ | `all` | 1,689; 456 | 898; 220 | 2; 2 |
| 範囲つきの全称 ∀ x ∈ l | `all-in` | 272; 175 | 80; 55 | 4; 4 |
| 存在 ∃（範囲つきを含む） | `ex` | 277; 152 | 97; 58 | 10; 6 |
| 含意 →（前提） | `imp` | 778; 323 | 372; 149 | 0 |
| 同値 ↔ | `iff` | 134; 118 | 72; 69 | 0 |
| かつ ∧ | `and` | 335; 212 | 174; 116 | 7; 6 |
| または ∨ | `or` | 65; 56 | 10; 9 | 0 |
| 否定 ¬ | `not` | 89; 65 | 19; 16 | 0 |
| 等しい = | `eq` | 766; 321 | 321; 168 | 1; 1 |
| 等しくない ≠ | `ne` | 120; 89 | 32; 23 | 1; 1 |
| `x = some v`（値が在る） | `eq-some` | 282; 170 | 85; 64 | 9; 6 |
| `x = none`（値が無い） | `eq-none` | 64; 51 | 41; 34 | 0 |
| Bool の値との比較 `= true` / `= false` / `≠ true` | `eq-true` ほか | 222; — | 156; — | 0 |
| 大小 <、≤（Nat、Int） | `lt-*`、`le-*` | 10; 6 | 2; 1 | 4; — |
| リストの要素である ∈ | `mem-list` | 216; 110 | 53; 35 | 0 |
| 関数適用（定義の名前） | `call` | 1,878; 455 | 1,311; 283 | 20; 20 |
| 関数適用（変数やフィールドを関数として） | `app` | 230; 124 | 109; 59 | 4; 4 |
| フィールドの参照 `x.f` | `proj` | 2,038; 321 | 650; 163 | 0 |
| 構造体をその場で書いたもの `{ f := v, … }` | `struct` | 42; 28 | 100; 43 | 0 |
| 定数（定義、構成子） | `const` | 2,243; 457 | 1,793; 285 | 51; 21 |
| 束縛変数の参照 | `var` | 5,633; 454 | 2,604; 247 | 38; 6 |
| `some v`、`none`（項として） | `some`、`none` | 100; — | 102; — | 1; 1 |
| Bool の定数、`&&`、`!`、`==` | `true-b` ほか | 273; — | 196; — | 0 |
| 関数の式 `fun x => …` | `lam` | 61; 32 | 78; 46 | 0 |
| if 式 | `ite` | 1; 1 | 2; 2 | 0 |
| `decide`（命題を Bool にする） | `decide` | 1; 1 | 1; 1 | 0 |
| `let`（構造体の更新 `{ s with … }` を含む） | `let` | 5; 2 | 26; 13 | 0 |
| `match` 式 | （規則なし） | 6; 6 | 2; 2 | 0 |
| リストの個数 `List.count` | `count` | 0 | 0 | 4; 2 |
| 位置での取り出し `l[i]?` | `getElem?` | 1; 1 | 3; 3 | 6; 4 |
| リストのリテラル、組 | `list`、`pair` | 175; — | 441; — | 19; 19 |
| `map`、`filter`、`length`、`take`、`++`、`::`、並べ替え | 各規則 | 89; — | 105; — | 0 |
| NULL（`Value.null`、`Datum` 上の `none`） | `null` ほか | 0 | 9; — | 0 |
| NULL でない値（`Value.int` / `Value.bool`） | `value-*` | 0 | 17; — | 3; 3 |
| 実行の結果（成功・失敗） | `success`、`failure` | 38; — | 33; — | 0 |
| 表示上の別名（6.3 節） | `alias` | 315; 97 | 170; 45 | 0 |

読み取れること:

- Flowtract 自身の仕様は、ほぼ「∀ … 前提 → 結論」の形で、結論は等式か、定義された述語の適用である。
  束縛変数とフィールドの参照、定義の名前が、節の大半を占める。
- 大小の比較、個数、位置での取り出し、NULL といった、業務要件らしい要素は、Flowtract 自身の仕様の定理の文には
  ほとんど現れず、題材の要件の文と、それが使う定義の中に現れる。題材は小さい（要件の文 5 つ）ので、業務要件での
  出現の傾向は、この調査では分からない。
- `match` は定理の文には 8 か所しか無いが、定義の本体には多い（7.2 節の限界）。

## 3. 読み下しの設計

### 3.1 3 つの形の比較

同じ命題（証明目標が同じなら、その 5 つの成分も同じ、という定理）を、3 つの形で出したものを並べる。

Lean の文:

```text
∀ {s s' : SpecIdentity} {v v' : VersionIdentity} {p p' : PropSpec} {u u' : AssumptionSet},
  genGoal s v p u = genGoal s' v' p' u' →
    p.kind = p'.kind ∧ s.target = s'.target ∧ v = v' ∧ p.statement = p'.statement ∧ u = u'
```

(a) 逐語の形（記号を 1 つずつ言葉に置き換えて 1 行にしたもの。試作の出力）:

```text
（すべての s（SpecIdentity） について （すべての s'（SpecIdentity） について （すべての v（VersionIdentity） について （すべての v'（VersionIdentity） について （すべての p（PropSpec） について （すべての p'（PropSpec） について （すべての u（AssumptionSet） について （すべての u'（AssumptionSet） について （genGoal(s, v, p, u) は genGoal(s', v', p', u') に等しい ならば （p の kind は p' の kind に等しい かつ （s の target は s' の target に等しい かつ （v は v' に等しい かつ （p の statement は p' の statement に等しい かつ u は u' に等しい）））））））））））））
```

(b) 構造化した文（入れ子の箇条書き。試作の出力）:

```text
すべての s（SpecIdentity）、s'（SpecIdentity）、v（VersionIdentity）、v'（VersionIdentity）、p（PropSpec）、p'（PropSpec）、u（AssumptionSet）、u'（AssumptionSet）について、
次の前提が成り立つならば、
　・genGoal(s, v, p, u) は genGoal(s', v', p', u') に等しい。
次のすべてが成り立つ。
　・p の kind は p' の kind に等しい。
　・s の target は s' の target に等しい。
　・v は v' に等しい。
　・p の statement は p' の statement に等しい。
　・u は u' に等しい。
```

(c) 表の形（対象・前提・結論。試作の出力。〔著者の記述: …〕は docstring の `変数:` から写したもの）:

```text
【対象】
　・すべての s（SpecIdentity） 〔著者の記述: 1つ目の仕様〕
　・すべての s'（SpecIdentity） 〔著者の記述: 2つ目の仕様〕
　・すべての v（VersionIdentity） 〔著者の記述: 1つ目の実装の版〕
　・すべての v'（VersionIdentity） 〔著者の記述: 2つ目の実装の版〕
　・すべての p（PropSpec） 〔著者の記述: 1つ目の条件〕
　・すべての p'（PropSpec） 〔著者の記述: 2つ目の条件〕
　・すべての u（AssumptionSet） 〔著者の記述: 1つ目の目標で証明が使う前提〕
　・すべての u'（AssumptionSet） 〔著者の記述: 2つ目の目標で証明が使う前提〕
【前提】（これが成り立つとき）
　1. genGoal(s, v, p, u) は genGoal(s', v', p', u') に等しい。
【結論】（すべての行が成り立つ）
　項目 ＝ 期待値
　・p の kind ＝ p' の kind
　・s の target ＝ s' の target
　・v ＝ v'
　・p の statement ＝ p' の statement
　・u ＝ u'
```

| 観点 | (a) 逐語 | (b) 構造化した文 | (c) 表の形 |
|---|---|---|---|
| 元の式との対応 | 1 対 1 で最も直接 | 連なりをまとめるが、節ごとに対応 | 対象を前に集めるので、順序が元の式と変わる |
| 入れ子が深いとき | 括弧が重なり、読めない | 字下げで追える。12 段まで出た | 最上位だけを表にし、中は (b) と同じ |
| 結びつきのあいまいさ | 括弧で必ず示すので無いが、人は括弧を数えられない | 箇条書きの枠の文で示す | 同じ |
| 向く命題 | 小さな原子的な文 | どれにも使える | 「∀ … 前提 → 結論」の形。等式の並びは「項目 ＝ 期待値」の表 |
| 向かない命題 | 節が 20 を超えるもの | 1 行の項が長いもの（5 章の例 8） | 最上位が同値や存在のもの（表にする意味が薄い） |

判断（実装者）: 主の形は (b)、条件が合う命題に (c) を出す。(a) は、(b) の 1 行の中（原子的な文の中）でだけ使う。
試作でも、(b) の箇条書きの 1 行は (a) の規則で作っている。

表の形についての注意が 1 つある。(c) は、結論側にある ∀ を前に集めて【対象】に並べる
（`前提 → ∀ t, 結論` を `∀ t, 前提 → 結論` の形で見せる）。あとから束縛される変数は前提に現れえないので、
この並べ替えは意味を変えない。ただし、これは変換の作り方から言えることで、命題ごとに機械で照合してはいない。
(b) は順序を変えない。

### 3.2 固定の句

句は 110 個で、3 種類ある（全部が `readings.json` の `phrases` に出る）。

- 論理の枠（「すべての … について、」「次の前提がすべて成り立つならば、」「次のすべてが成り立つ。」
  「次の少なくとも 1 つが成り立つ（2 つ以上が成り立ってもよい）。」「次は成り立たない。」
  「次の 2 つは同値である（一方が成り立つのは、他方が成り立つとき、かつそのときに限る）。」
  「次のすべてを満たす … が少なくとも 1 つ存在する。」など）。
- 関係（「{0} は {1} に等しい」「{0} は {1} 以下である」「{0} は {1} に現れる」「{0} は在り、その値は {1} である」
  「{0} は「無し」である」「{0} は true である」など）。左辺がリテラルの大小は向きを入れ替えた句を使う
  （`0 < x` は「x は 0 より大きい」）。
- 項（Lean の標準ライブラリの演算と、SQL の値の構成子だけ: 「{0} の中で {1} が現れる回数」
  「{0} の {1} 番目の値（先頭を 0 番目と数える。その位置に値が無ければ「無し」）」
  「NULL でない整数値 {0}」「成功（結果 {0}）」など）。

決めたこと:

- **仕様が定義した名前には、手書きの句を付けない**。`mkReport` も `expectedRows` も、名前のまま出す。
  名前に句を付けると、その句が定義の意味と合っているかを誰も機械で確かめられず、規則表が仕様ごとに増え続けるからである。
  句を付けるのは、意味が Lean の標準ライブラリで固定されているものと、SQL の値のごく少数の構成子に限った。
- 句は規則の識別子で選び、文字列の置き換えはしない。規則は、表示モデルの規則（頭の定数、型、インスタンスで決まる）に
  対応する。同じ記号でも型が違えば別の規則である（`<` は Nat、Int、その他で別）。
- 「または」は必ず「少なくとも 1 つ（2 つ以上が成り立ってもよい）」と書く。日本語の「または」は排他的に読まれやすいからである。
- 「ならば」は「次の前提が成り立つならば、… 次が成り立つ。」の枠にする。前提が成り立たない場合について何も言っていない
  ことは、この枠からは読み取りにくい（6.1 節の空虚な真）。
- 同じ名前の束縛変数が 2 つ以上あるときは、2 つ目以降を `p#2`、`p#3` と出す。docstring の `変数:` の書き方
  （docs/lean-spec-conventions.md 11 章）と同じ規則にしたので、著者が書いた変数の役割と結び付けられる。
  展開した定義の中の変数が、外の変数と同じ名前のときは `′` を付ける。

### 3.3 定義された述語の展開

`HasAnomaly(c, r, p) が成り立つ。 ▸` のように、定義された述語の適用は、まず名前のまま 1 行で出し、
展開できるものに印（`▸`）を付ける。展開は、その適用を定義の本体に置き換え（定義の展開、引数の代入、
その場に書かれた構造体のフィールドの取り出し）、できた命題を同じ規則で読み下して、その行の下に入れ子で出す。

- 展開した命題が元の適用と定義上等しいことを、Lean の `isDefEq` で確かめる。確かめられなければ展開しない。
- 展開しないもの: Lean の配布物の定数、固定の句がある定数、再帰的な定義、展開した結果に `match`・再帰子・`let` が
  含まれるもの（名前のままのほうが読める）、大きさの上限を超えるもの、深さ 4 を超えるもの。
- 既定の表示は畳んだ形にする。全部を開くと長くなりすぎる（`flowtract` コーパスの全命題の行数は、畳んで 4,854 行、
  全部開いて 9,489 行。最長の命題は 27 行が 183 行になる）。
- 展開は「定義を見る」操作であり、命題を言い換えてはいない。展開の中の文も、同じ 2 段の照合を通ったものだけを出す。

展開の例（題材の、金額が正であることの証明目標。試作の出力、全部開いた形）:

```text
生成された証明目標（Flowtract が要件体系と実装のモデルから作った命題）。
postGoal(model, amountsPositive, []) が成り立つ。
　↳ postGoal の定義を展開すると：
　　すべての ctx（Ctx）について、次が成り立つ。
　　　・PartialCorrect(modelSem(ctx, model), Contract〔admissible: Admissible(model, [])、post: amountsPositive の post、requireSuccess: false〕) が成り立つ。
　　　　↳ PartialCorrect の定義を展開すると：
　　　　　すべての i（Database）、s（Sql.Table）について、
　　　　　次の前提がすべて成り立つならば、
　　　　　　・Admissible(model, [], i) が成り立つ。
　　　　　　　↳ Admissible の定義を展開すると：
　　　　　　　　次のすべてが成り立つ。
　　　　　　　　　・inputsConform(model, i) が成り立つ。
　　　　　　　　　　↳ inputsConform の定義を展開すると：
　　　　　　　　　　　model の inputs に現れるすべての t（Schema.Table）について、次が成り立つ。
　　　　　　　　　　　　・holds(schemaAssumption(t), i) が成り立つ。
　　　　　　　　　・[] に現れるすべての a（AssumptionDef）について、次が成り立つ。
　　　　　　　　　　・holds(a, i) が成り立つ。
　　　　　　　　　　　↳ holds の定義を展開すると：
　　　　　　　　　　　　次のすべてが成り立つ。
　　　　　　　　　　　　　・a の absent に現れるすべての n（String）について、次が成り立つ。
　　　　　　　　　　　　　　・i(n) は「無し」である。
　　　　　　　　　　　　　・（a の pred）(restrictTo(i, a の tables)) が成り立つ。
　　　　　　・modelSem(ctx, model, i, 成功（結果 s）) が成り立つ。
　　　　　　　↳ modelSem の定義を展開すると：
　　　　　　　　closureSem(srcSem(coreEnv(ctx)), queryReads, queryUnfiltered, model の nodes, model の target, i, 成功（結果 s）) が成り立つ。
　　　　　次が成り立つ。
　　　　　　・（amountsPositive の post）(i, s) が成り立つ。
　　　　　　　↳ amountsPositive の定義を展開すると：
　　　　　　　　s に現れるすべての row（Row）について、次が成り立つ。
　　　　　　　　　・次のすべてを満たす amount（Int） が少なくとも 1 つ存在する。
　　　　　　　　　　・row の 2 番目の値（先頭を 0 番目と数える。その位置に値が無ければ「無し」） は在り、その値は NULL でない整数値 amount である。
　　　　　　　　　　・amount は 0 より大きい。
```

### 3.4 表示上の別名

同じ式が何度も出る命題（issue #3）には、別名を付ける。規則は決定的である。

- 対象は、命題でない部分項で、表示モデルの節が 4 以上、2 回以上現れ、自由変数が、命題の引数と先頭の ∀ の変数だけで
  あるもの（内側で束縛される変数を含む式には付けない。だから変数の取り込みは起きない）。
- 大きい式から先に選び、【式1】【式2】… と番号を振る。凡例に、その式の読み下しを出す。
- 別名は表示だけのもので、読み下しの木の中では、別名の節が元の式の読み下しを持っている（開ける）。
  凡例には「表示上の略記であり、命題の一部ではない」と必ず出す。

例（試作の出力。表の形。結論が等式だけなので「項目 ＝ 期待値」の表になる。issue #4）:

```text
【対象】
　・すべての c（Checkers） 〔著者の記述: 検査の一式（修正の作業で診断に使うもの。この命題の結論には関わらない）〕
　・すべての ctx（Context） 〔著者の記述: 実行中のツールが知っている情報（定義ライブラリなど）〕
　・すべての target（String） 〔著者の記述: 新しく要件を書く対象の名前〕
【結論】（すべての行が成り立つ）
　項目 ＝ 期待値
　・【式1】 の target ＝ 「有り: target」
　・【式1】 の current ＝ 「無し」
　・【式1】 の definitions ＝ materials(ctx, ctx の library)
　・【式1】 の goals ＝ []
　・【式1】 の undetermined ＝ []
ここで、次の別名を使う（表示上の略記であり、命題の一部ではない）。
【式1】 ＝ package(c, ctx, formalize(target))
```

`flowtract` コーパスでは 98 命題に別名が付いた。等式だけの結論が表になった命題は 22 である。

## 4. 命題との対応: 何が機械的に保証され、何が保証されないか

### 4.1 機械的に確かめていること（実行のたびに）

| 何を | どうやって | 限界 |
|---|---|---|
| 表示モデルが元の項を表していること | 表示モデルから項を組み直し、元の項と一致するかを比べる（カタログの数式と同じ照合） | 表示しない引数（型、インスタンス、暗黙の引数）は元の項から持ち越す。それだけが違う 2 つの項は同じに読める |
| 読みのモデル（対象・前提・結論・存在・かつ・または・否定・同値のまとめ方）が表示モデルと同じ構造であること | 読みのモデルを表示モデルに戻し、そこから組み直した項が元の項と一致するかを比べる | まとめ方の照合であり、句の照合ではない |
| 展開した命題が元の適用と同じ命題であること | `isDefEq`（Lean の定義上の等しさの判定） | カーネルの検査ではなく、エラボレータの判定である |
| 読めない部分を黙って落とさないこと | 文にする関数は、規則に当たらない節をすべて「Lean の表記のまま」の節にする作りである | 作りからそうなるという主張で、定理ではない |
| 同じ入力から同じ出力が出ること | 時刻、乱数、環境に依存する処理が無い。2 回の実行で出力がバイト単位で一致した | 2 回の実行の観察である |
| 関係・結合子・量化子を取り違える句が無いこと | 各命題の表示モデルで、<と≤、>と≥、=と≠、∧と∨、∀と∃ を 1 か所ずつ入れ替えた変種を作り、読み下しの文が変わるかを見る | 下の結果。入れ替えた種類だけの検査で、句の意味の正しさの検査ではない |
| 違う命題が同じ文にならないこと | 全命題の文を比べる | 下の結果。有限個の比較 |
| 読み下しの各節のパスが、数式の表示モデルの節を指していること | 出力の JSON を別のスクリプトでたどる | 下の結果 |

結果（今回の実行）:

- 2 段の照合に落ちて読み下しが出なかった命題: 774 のうち 0。
- 入れ替えた変種: `flowtract` 4,562 個のうち 4,553 個で文が変わった。変わらなかった 9 個は、すべて
  `match` 式の中（Lean の表記のまま出す部分）の入れ替えである。そこは Lean の印字機能が項から文字を作るので、
  句の表は使われず、この検査の対象にならない。`flowtract-supporting` は 1,932 個すべて、`project` は 41 個すべてで変わった。
- 別の命題なのに同じ文になった組: 2 組。どちらも題材の生成された証明目標で、別々の要件体系の `model` という定数
  （`Shop.Goals.model` と `Shop.PipelineTest.Goals.model` など）が、短い名前では同じ `model` と出るためである。
  JSON の節は完全な名前を持っているので区別はできるが、文だけを見ると区別できない。製品では、
  ページの中で短い名前が衝突するときに長い名前を出す、といった規則が要る（8 章）。Flowtract 自身の仕様の 750 命題には、
  同じ文になった組は無い。
- パス: 読み下しの節 66,814 個のうち、65,737 個のパスが数式の表示モデルの節に解決できた。残る 1,077 個は、
  数式の木に対応する節が無い特別な位置（`let` の 2 つの部分、引数として渡された命題の中）である。

### 4.2 機械では保証できないこと

- **句の言い回しが、その規則の意味に合っていること**。「{0} は {1} 以下である」が ≤ の意味であること、
  「次の少なくとも 1 つが成り立つ」が ∨ の意味であることは、人が句の表を読んで確かめるしかない。
  表は固定で 110 個なので、一度レビューすれば、命題ごとのレビューは要らない。これが、この方式の中心の考え方である。
- **日本語として誤読されないこと**（6 章）。
- **定義の名前が、名前から想像される意味を持つこと**。`amountsPositive` という名前の定義が本当に「金額が正」かどうかは、
  読み下しは保証しない。展開して読めば分かるが、展開をたどるのは読む人である。
- **著者の記述**（docstring の `意味:`、`例:`、`変数:`、要件の索引の題と説明）と命題の一致。これは今のカタログと同じで、
  写して出すだけで、照合しない。読み下しは、著者の記述と命題を見比べる材料にはなる。
- **画面での描画**（字下げ、折りたたみ、強調）。

### 4.3 単射性についての議論

「違う命題は違う読み下しになる」を定理として証明してはいない。言えることは次のとおりである。

- 読み下しの**木**（JSON）は、節ごとに規則の識別子とパスを持つ。表示しない引数を除けば、木から表示モデルを
  決められる作りである（読みのモデルを表示モデルに戻す関数が実際にあり、毎回照合している）。
- 読み下しの**文**は、木を句の表で文字にしたものである。句の文字列が規則ごとに違い、結びつきがあいまいになりうる
  所に括弧を付ける限り、文から木を決められるはずだが、これは証明していない。句の文字列が同じ規則の組が 6 つある。
  4 つは箇条書きの枠の句が位置によって同じ文を使っているもの、1 つは `Value.null` と `Datum` 上の `none`
  （どちらも「NULL」）、1 つは 2 種類の `++` である。どれも意味の違いを隠さないと実装者は判断したが、レビューの対象である。
- 表示しない引数だけが違う命題、短い名前が同じ別の定数を使う命題は、文が同じになりうる（上の 2 組）。

製品に入れるなら、(1) 読みのモデルと逆変換を Lean の定義にして、「戻すと元の表示モデルになる」を定理にする、
(2) 句の表に「どの 2 つの規則の句も、もう一方の句にならない」という検査を付ける、の 2 つが、機械で保証できる範囲を
広げる候補である（今回は作っていない）。

## 5. 実物での評価

### 5.1 読めた割合

区分は命題ごとに、機械的に付けた。

- A: 固定の句だけで読めた（定義の名前を含まない）。
- B1: 仕様が定義した名前を含み、その名前すべてに著者の `意味:` がある。
- B2: 仕様が定義した名前を含み、`意味:` の無い名前が 1 つ以上ある。
- C: Lean の表記のまま残った部分がある。
- D: 読み下しが出ない。

| コーパス | A | B1 | B2 | C | D |
|---|---|---|---|---|---|
| `flowtract`（463 命題） | 0 | 263（56.8%） | 194（41.9%） | 6（1.2%） | 0 |
| 同、大きさで重み付け（22,297 節） | 0 | 44.7% | 52.0% | 3.1% | 0 |
| `flowtract-supporting`（287 命題） | 0 | 83（28.9%） | 202（70.3%） | 2（0.6%） | 0 |
| 同、大きさで重み付け（11,262 節） | 0 | 23.0% | 76.3% | 0.6% | 0 |
| `project`（24 命題） | 3（12.5%） | 3（12.5%） | 18（75.0%） | 0 | 0 |
| 同、大きさで重み付け（254 節） | 39.7% | 27.9% | 32.2% | 0 | 0 |

読み下しの節を由来で分けた数（`flowtract`）: 固定の句 6,657（35.9%）、変数 5,633（30.3%）、リテラル 82（0.4%）、
定義の名前 6,159（33.2%）、Lean の表記のまま 6。

この表の読み方についての注意:

- **「D が 0、C が 1% 」は、「99% が理解できる」ではない**。B1 と B2 は「定義の名前がそのまま出ている」命題である。
  名前の意味が分からなければ、文は読めても内容は分からない。B1 は、名前ごとに著者の説明を出せるというだけである。
- `project` の B2 が多いのは、生成された証明目標 18 個が `postGoal(model, amountsPositive, [])` のような 1 行で、
  題材が作った定数 `model`（実装のモデル）に `意味:` が無いためである。
- C の 8 命題の Lean の表記の部分は、`match` 式 8 か所と証明項 1 か所である。型（`Prop` など）が Lean の表記で出る所は、
  `match` の中にしか無かった。

### 5.2 読めなかった構文と理由

| 構文 | 出現 | 今の扱い | 理由 |
|---|---|---|---|
| `match` 式（定理の文の中） | 8 か所（8 命題） | 式全体を Lean の表記のまま出す | Lean は `match` を補助定数（`….match_1`）の適用にコンパイルする。場合分けの枝と型を、補助定数の型から組み立て直して照合する規則が要るが、作っていない |
| `match` や再帰を使う定義の本体 | 用語集の定義 910 のうち、再帰で読まなかったもの 62、大きすぎたもの 1。`match` を含んで展開しなかった数は数えていない | 名前のまま出し、展開しない | 同上。再帰は、展開が止まらない |
| 証明項（構造体のフィールドに証明が入っているもの） | 1 か所 | Lean の表記のまま（証明の名前）を出す | 証明の中身は命題の意味に関わらないので、読み下さない |
| `let` | 31 か所 | 「〔x を … と置いて、…〕」と読む | 読めるが、構造体の更新（`{ s with f := v }`）は Lean が全フィールドを書き出した形にするので、長い 1 行になる（例 8） |
| Nat、Int 以外の型の数値 | 19 か所 | 「1（ColId 型の数）」と読む | 読める |

題材と Flowtract 自身の仕様に現れなかったもの（したがって、この調査では評価できていないもの）: 算術の式が主になる命題
（`+` は 1 回）、集合の記法、文字列の操作、有限の和、型クラスを使った抽象的な命題、依存型のはっきり現れる命題、
Mathlib の記法。testdata/shop/mathlib-example は読んでいない。

### 5.3 難しい命題での出力と講評

人が読むのに苦労する命題を 9 つ選び、Lean の文と、試作の出力をそのまま載せる。講評は実装者のものである。
「業務」は業務担当者、「開発」はデータ開発者の立場での見え方である。

#### 例 1（よく読めた例）: 出力の金額はすべて正の整数である — `Shop.amountsPositive`

```text
fun x output =>
  ∀ (row : Flowtract.Sql.Row),
    row ∈ output → ∃ amount, row[2]? = some (Flowtract.Sql.Value.int amount) ∧ 0 < amount
```

試作の出力（構造化した文）:

```text
要件の文（ReqDef の post）。第 1 引数は入力のデータベース、第 2 引数はできあがった対象テーブルの内容である。
引数 x（Database）、output（Table） について：
output に現れるすべての row（Row）について、次が成り立つ。
　・次のすべてを満たす amount（Int） が少なくとも 1 つ存在する。
　　・row の 2 番目の値（先頭を 0 番目と数える。その位置に値が無ければ「無し」） は在り、その値は NULL でない整数値 amount である。
　　・amount は 0 より大きい。
```

- 業務: 「output に現れるすべての row について … amount は 0 より大きい」は読める。「2 番目の値（先頭を 0 番目と数える…）」は
  正確だが、どの列かは分からない（要件が列を位置で指しているため。列名は命題に無いので、機械は補えない）。
  「在り、その値は NULL でない整数値 amount である」は、NULL でないことと整数であることを一度に言っていて、正確である。
- 開発: 十分に読める。最初の引数（入力のデータベース）が使われていないことも分かる。
- 先頭の 1 行（「要件の文（ReqDef の post）。…」）は、引数が何であるかを言う固定の文で、命題から読んだものではなく、
  形式パッケージのインターフェースについての決まった説明である。

#### 例 2（よく読めた例）: 条件に合う注文以外は出力されない — `Shop.onlyQualifyingOrders`

```text
fun db output =>
  ∃ orders,
    db ordersTable = some orders ∧
      ∀ (row : Flowtract.Sql.Row), List.count row output ≤ List.count row (expectedRows orders)
```

試作の出力:

```text
要件の文（ReqDef の post）。第 1 引数は入力のデータベース、第 2 引数はできあがった対象テーブルの内容である。
引数 db（Database）、output（Table） について：
次のすべてを満たす orders（Table） が少なくとも 1 つ存在する。
　・db(ordersTable) は在り、その値は orders である。
　・すべての row（Row）について、次が成り立つ。
　　・output の中で row が現れる回数 は expectedRows(orders) の中で row が現れる回数 以下である。
```

この命題が使う定義 `expectedRows` の、用語集での出力（1 行目は著者の記述ではなく引数の表示。その下が読み下し）:

```text
引数 orders（Table） について：
（orders のうち qualifies が true になる要素だけを、順序と重複を保って残したリスト） の各要素を outputOf で写したリスト（順序と重複を保つ）
```

- 業務: 「output の中で row が現れる回数 は expectedRows(orders) の中で row が現れる回数 以下である」は、
  重複行の個数まで含めて「余計な行が無い」ことを正確に言っている。ただし、これが「条件に合う注文以外は出力されない」
  という意味だと気付くには、個数の比較による言い方に慣れが要る。`expectedRows` の中身は 1 段たどれば読めるが、
  その先の `qualifies`、`outputOf` をさらにたどる必要がある。
- 開発: 読める。`db(ordersTable) は在り、その値は orders である` は、テーブルが存在することを前提ではなく結論の側で
  要求していることまで正しく出ている。

#### 例 3（よく読めた例）: 新しく要件を書く作業のパッケージの中身 — `Flowtract.Assist.formalize_package`

```text
∀ (c : Checkers) (ctx : Context) (target : String),
  (package c ctx (Work.formalize target)).target = some target ∧
    (package c ctx (Work.formalize target)).current = none ∧
      (package c ctx (Work.formalize target)).definitions = materials ctx ctx.library ∧
        (package c ctx (Work.formalize target)).goals = [] ∧
          (package c ctx (Work.formalize target)).undetermined = []
```

試作の出力（表の形）は 3.4 節に載せた。Lean の文では同じ式が 5 回繰り返されるが、別名 1 つと 5 行の表になる。

- 業務・開発とも: 「項目 ＝ 期待値」の表は、元の式よりはっきり読みやすい。issue #3、#4 が求めた形である。
- 注意: 別名の凡例を読み飛ばすと【式1】が何か分からない。凡例は式のすぐ下に必ず出す必要がある。

#### 例 4: 検証が終了コード 1 で終わるのはいつか — `Flowtract.Cli.exit_verify_one_iff`

```text
∀ (c : Checkers) (r : Request),
  exitCode (verifyOutcome c r) = 1 ↔
    (∀ (p : PropSpec), p ∈ r.spec.propositions → ¬HasAnomaly c r p) ∧
      r.spec.WellFormed ∧
        r.spec.target = r.target ∧
          c.spec r.spec.specDigest r.target = some r.spec ∧
            BindingsValid r ∧
              EvidenceMatched r ∧
                VersionValid c r.spec.target r.impl.version r.closureOrder ∧
                  closureStatus c r.impl.version = ClosureStatus.supported ∧
                    TypesValid c r ∧
                      (r.spec.propositions = [] ∨
                        ∃ p, p ∈ r.spec.propositions ∧ rowResult c r p ≠ Result.proved)
```

試作の出力（畳んだ形）:

```text
すべての c（Checkers）、r（Request）について、次が成り立つ。
　・次の 2 つは同値である（一方が成り立つのは、他方が成り立つとき、かつそのときに限る）。
　　・exitCode(verifyOutcome(c, r)) は 1 に等しい。
　　・次のすべてが成り立つ。
　　　・r の spec の propositions に現れるすべての p（PropSpec）について、次が成り立つ。
　　　　・次は成り立たない。
　　　　　・HasAnomaly(c, r, p) が成り立つ。 ▸
　　　・WellFormed(r の spec) が成り立つ。 ▸
　　　・r の spec の target は r の target に等しい。
　　　・（c の spec）(r の spec の specDigest, r の target) は在り、その値は r の spec である。
　　　・BindingsValid(r) が成り立つ。 ▸
　　　・EvidenceMatched(r) が成り立つ。 ▸
　　　・VersionValid(c, r の spec の target, 【式1】, r の closureOrder) が成り立つ。 ▸
　　　・closureStatus(c, 【式1】) は supported に等しい。
　　　・TypesValid(c, r) が成り立つ。 ▸
　　　・次の少なくとも 1 つが成り立つ（2 つ以上が成り立ってもよい）。
　　　　・r の spec の propositions は [] に等しい。
　　　　・次を満たす p#2（PropSpec。r の spec の propositions に現れるもの） が少なくとも 1 つ存在する。
　　　　　・rowResult(c, r, p#2) は proved に等しくない。
ここで、次の別名を使う（表示上の略記であり、命題の一部ではない）。
【式1】 ＝ version(r の impl)
```

- 業務: 「同値」の両側と、右側が 10 個の条件の「すべて」であること、最後が「少なくとも 1 つ」であることは追える。
  しかし `WellFormed`、`BindingsValid`、`VersionValid` … は名前のままで、それぞれを開くと全体は 165 行になる。
  単独でのレビューは無理で、著者の説明（条件の文）と見比べる読み方になる。
- 開発: 構造は Lean の文より明らかに追いやすい。「次は成り立たない。／・HasAnomaly(c, r, p) が成り立つ。」の 2 行は、
  否定を 1 行にできず冗長である。

#### 例 5: 前提の充足可能性の食い違いは報告に載る — `Flowtract.assumptionConflict_reported`

```text
∀ (c : Checkers) (r : Request),
  (∀ (d : AssumptionConflict),
      d ∈ (mkReport c r).assumptionConflicts →
        subAssumptions d.contradicted d.assumptions = true ∧
          d.witnesses ≠ [] ∧
            d.contradictions ≠ [] ∧
              (∀ (w : SatEvidence),
                  w ∈ d.witnesses ↔
                    ∃ p,
                      p ∈ r.spec.propositions ∧
                        ∃ e,
                          e ∈ r.evidence ∧
                            e.key = p.key ∧
                              CarriesSat c r p e d.assumptions SatResult.witnessed ∧
                                propositionPrecheck c r p = none ∧
                                  w = { key := p.key, attempt := attemptRow c r p e }) ∧
                ∀ (w : SatEvidence),
                  w ∈ d.contradictions ↔
                    ∃ p,
                      p ∈ r.spec.propositions ∧
                        ∃ e,
                          e ∈ r.evidence ∧
                            e.key = p.key ∧
                              CarriesSat c r p e d.contradicted SatResult.contradictory ∧
                                propositionPrecheck c r p = none ∧
                                  w = { key := p.key, attempt := attemptRow c r p e }) ∧
    (∀ (W C : AssumptionSet),
        subAssumptions C W = true →
          HasSatClaim c r W SatResult.witnessed →
            HasSatClaim c r C SatResult.contradictory →
              ∃ d,
                d ∈ (mkReport c r).assumptionConflicts ∧
                  sameAssumptions d.assumptions W = true ∧
                    sameAssumptions d.contradicted C = true) ∧
      ∀ (p : PropSpec),
        p ∈ r.spec.propositions →
          HasSatConflict c r p →
            ∃ d,
              d ∈ (mkReport c r).assumptionConflicts ∧
                ((∃ w, w ∈ d.witnesses ∧ w.key = p.key) ∨ ∃ w, w ∈ d.contradictions ∧ w.key = p.key)
```

試作の出力（畳んだ形。44 行）:

```text
すべての c（Checkers）、r（Request）について、次のすべてが成り立つ。
　・【式1】 に現れるすべての d（AssumptionConflict）について、次のすべてが成り立つ。
　　・subAssumptions(d の contradicted, d の assumptions) は true である。
　　・d の witnesses は [] に等しくない。
　　・d の contradictions は [] に等しくない。
　　・すべての w（SatEvidence）について、次が成り立つ。
　　　・次の 2 つは同値である（一方が成り立つのは、他方が成り立つとき、かつそのときに限る）。
　　　　・w は d の witnesses に現れる。
　　　　・次のすべてを満たす p（PropSpec。r の spec の propositions に現れるもの）、e（ProofEvidence。r の evidence に現れるもの） の組が少なくとも 1 つ存在する。
　　　　　・e の key は PropSpec.key(p) に等しい。
　　　　　・CarriesSat(c, r, p, e, d の assumptions, witnessed) が成り立つ。 ▸
　　　　　・propositionPrecheck(c, r, p) は「無し」である。
　　　　　・w は SatEvidence〔key: PropSpec.key(p)、attempt: attemptRow(c, r, p, e)〕 に等しい。
　　・すべての w#2（SatEvidence）について、次が成り立つ。
　　　・次の 2 つは同値である（一方が成り立つのは、他方が成り立つとき、かつそのときに限る）。
　　　　・w#2 は d の contradictions に現れる。
　　　　・次のすべてを満たす p#2（PropSpec。r の spec の propositions に現れるもの）、e#2（ProofEvidence。r の evidence に現れるもの） の組が少なくとも 1 つ存在する。
　　　　　・e#2 の key は PropSpec.key(p#2) に等しい。
　　　　　・CarriesSat(c, r, p#2, e#2, d の contradicted, contradictory) が成り立つ。 ▸
　　　　　・propositionPrecheck(c, r, p#2) は「無し」である。
　　　　　・w#2 は SatEvidence〔key: PropSpec.key(p#2)、attempt: attemptRow(c, r, p#2, e#2)〕 に等しい。
　・次の条件が成り立つ：
　　すべての W（AssumptionSet）、C（AssumptionSet）について、
　　次の前提がすべて成り立つならば、
　　　・subAssumptions(C, W) は true である。
　　　・HasSatClaim(c, r, W, witnessed) が成り立つ。 ▸
　　　・HasSatClaim(c, r, C, contradictory) が成り立つ。 ▸
　　次が成り立つ。
　　　・次のすべてを満たす d#2（AssumptionConflict。【式1】 に現れるもの） が少なくとも 1 つ存在する。
　　　　・sameAssumptions(d#2 の assumptions, W) は true である。
　　　　・sameAssumptions(d#2 の contradicted, C) は true である。
　・次の条件が成り立つ：
　　r の spec の propositions に現れるすべての p#3（PropSpec）について、
　　次の前提が成り立つならば、
　　　・HasSatConflict(c, r, p#3) が成り立つ。 ▸
　　次が成り立つ。
　　　・次を満たす d#3（AssumptionConflict。【式1】 に現れるもの） が少なくとも 1 つ存在する。
　　　　・次の少なくとも 1 つが成り立つ（2 つ以上が成り立ってもよい）。
　　　　　・次を満たす w#3（SatEvidence。d#3 の witnesses に現れるもの） が少なくとも 1 つ存在する。
　　　　　　・w#3 の key は PropSpec.key(p#3) に等しい。
　　　　　・次を満たす w#4（SatEvidence。d#3 の contradictions に現れるもの） が少なくとも 1 つ存在する。
　　　　　　・w#4 の key は PropSpec.key(p#3) に等しい。
ここで、次の別名を使う（表示上の略記であり、命題の一部ではない）。
【式1】 ＝ assumptionConflicts(mkReport(c, r))
```

- 業務: 読めない。正しく読み下されているが、同値の中の存在、その中の 4 条件、という入れ子と、`w#2`、`p#3`、`d#3` といった
  番号つきの変数が続き、何を言っているかを文から組み立てるのは難しい。
- 開発: 3 つの主張（報告の各行の中身、食い違いがあれば行があること、命題ごとの対応）に分かれていることは見える。
  ただし、1 つ目の主張はそのまま箇条書きの 1 行で始まり、2 つ目と 3 つ目は「次の条件が成り立つ：」という枠の行で始まるので、
  3 つが並列であることは、字下げを数えないと分かりにくい。試作の体裁の弱い所である。
- 同じ名前の変数に番号を付ける規則は、取り違えは防ぐが、読みやすくはない。

#### 例 6: 前提が入れ子の命題 — `Flowtract.Pipeline.nodeSem_keeps_schema`

```text
∀ {α : Type} (sem : α → Semantics Sql.Database Sql.Table) (n : String) (P : NodeProgram α)
  (s : Sql.Schema) (db : Sql.Database),
  (∀ (t : Sql.Table),
      sem P.create (if P.incremental.isSome = true then dropTable db n else db)
          (Outcome.success t) →
        ∀ (r : Sql.Row), r ∈ t → r.HasSchema s) →
    (∀ (inc : Incremental α),
        P.incremental = some inc →
          ∀ (t : Sql.Table),
            sem (P.refreshQuery inc) (dropTable db n) (Outcome.success t) →
              ∀ (r : Sql.Row), r ∈ t → r.HasSchema s) →
      (∀ (inc : Incremental α) (pre : Sql.Table),
          P.incremental = some inc →
            db n = some pre →
              ∀ (t : Sql.Table),
                sem inc.query db (Outcome.success t) → ∀ (r : Sql.Row), r ∈ t → r.HasSchema s) →
        P.methodSupported = true →
          (∀ (pre : Sql.Table), db n = some pre → ∀ (r : Sql.Row), r ∈ pre → r.HasSchema s) →
            ∀ (t : Sql.Table),
              nodeSem sem n P db (Outcome.success t) → ∀ (r : Sql.Row), r ∈ t → r.HasSchema s
```

試作の出力（畳んだ形）:

```text
すべての α（Type）、sem（α → Semantics Database Table）、n（String）、P（NodeProgram α）、s（Schema）、db（Database）について、
次の前提がすべて成り立つならば、
　・次の条件が成り立つ：
　　すべての t（Table）について、
　　次の前提が成り立つならば、
　　　・sem(P の create, 〔もし isSome(P の incremental) は true である ならば 【式1】、そうでなければ db〕, 成功（結果 t）) が成り立つ。
　　t に現れるすべての r（Row）について、
　　次が成り立つ。
　　　・HasSchema(r, s) が成り立つ。 ▸
　・次の条件が成り立つ：
　　すべての inc（Incremental α）について、
　　次の前提が成り立つならば、
　　　・P の incremental は在り、その値は inc である。
　　すべての t#2（Table）について、
　　次の前提が成り立つならば、
　　　・sem(refreshQuery(P, inc), 【式1】, 成功（結果 t#2）) が成り立つ。
　　t#2 に現れるすべての r#2（Row）について、
　　次が成り立つ。
　　　・HasSchema(r#2, s) が成り立つ。 ▸
　・次の条件が成り立つ：
　　すべての inc#2（Incremental α）、pre（Table）について、
　　次の前提がすべて成り立つならば、
　　　・P の incremental は在り、その値は inc#2 である。
　　　・db(n) は在り、その値は pre である。
　　すべての t#3（Table）について、
　　次の前提が成り立つならば、
　　　・sem(inc#2 の query, db, 成功（結果 t#3）) が成り立つ。
　　t#3 に現れるすべての r#3（Row）について、
　　次が成り立つ。
　　　・HasSchema(r#3, s) が成り立つ。 ▸
　・methodSupported(P) は true である。
　・次の条件が成り立つ：
　　すべての pre#2（Table）について、
　　次の前提が成り立つならば、
　　　・db(n) は在り、その値は pre#2 である。
　　pre#2 に現れるすべての r#4（Row）について、
　　次が成り立つ。
　　　・HasSchema(r#4, s) が成り立つ。 ▸
すべての t#4（Table）について、
次の前提が成り立つならば、
　・nodeSem(sem, n, P, db, 成功（結果 t#4）) が成り立つ。
t#4 に現れるすべての r#5（Row）について、
次が成り立つ。
　・HasSchema(r#5, s) が成り立つ。 ▸
ここで、次の別名を使う（表示上の略記であり、命題の一部ではない）。
【式1】 ＝ dropTable(db, n)
```

- 業務: 読めない。前提のそれぞれが「すべての … について、前提が成り立つならば、… について、次が成り立つ」という
  小さな命題で、前提の中の前提と、全体の前提の区別を、字下げだけで追うことになる。
- 開発: 5 つの前提と結論に分かれていること、そのうち 4 つが同じ形（ある問い合わせの結果の行はすべてスキーマ s を持つ）で
  あることは見える。表の形（下）のほうが、前提に番号が付く分だけ追いやすい。
- 誤読の危険: 枠の中で、「次の前提が成り立つならば、」とその箇条書きのあとに、「t に現れるすべての r について、」
  「次が成り立つ。」が同じ字下げで続く。後者が前者の結論であることは、文の順序からしか分からない。

試作の出力（表の形）:

```text
【対象】
　・すべての α（Type）
　・すべての sem（α → Semantics Database Table） 〔著者の記述: クエリの意味〕
　・すべての n（String） 〔著者の記述: ノードの名前〕
　・すべての P（NodeProgram α） 〔著者の記述: ノードの解決済みの定義〕
　・すべての s（Schema） 〔著者の記述: 期待する列の型の並び〕
　・すべての db（Database） 〔著者の記述: 入力のデータベース（更新前の状態を含む）〕
　・すべての t#4（Table）
　・t#4 に現れるすべての r#5（Row）
【前提】（すべて成り立つとき）
　1. すべての t（Table）について、
　　次の前提が成り立つならば、
　　　・sem(P の create, 〔もし isSome(P の incremental) は true である ならば 【式1】、そうでなければ db〕, 成功（結果 t）) が成り立つ。
　　t に現れるすべての r（Row）について、
　　次が成り立つ。
　　　・HasSchema(r, s) が成り立つ。 ▸
　2. すべての inc（Incremental α）について、
　　次の前提が成り立つならば、
　　　・P の incremental は在り、その値は inc である。
　　すべての t#2（Table）について、
　　次の前提が成り立つならば、
　　　・sem(refreshQuery(P, inc), 【式1】, 成功（結果 t#2）) が成り立つ。
　　t#2 に現れるすべての r#2（Row）について、
　　次が成り立つ。
　　　・HasSchema(r#2, s) が成り立つ。 ▸
　3. すべての inc#2（Incremental α）、pre（Table）について、
　　次の前提がすべて成り立つならば、
　　　・P の incremental は在り、その値は inc#2 である。
　　　・db(n) は在り、その値は pre である。
　　すべての t#3（Table）について、
　　次の前提が成り立つならば、
　　　・sem(inc#2 の query, db, 成功（結果 t#3）) が成り立つ。
　　t#3 に現れるすべての r#3（Row）について、
　　次が成り立つ。
　　　・HasSchema(r#3, s) が成り立つ。 ▸
　4. methodSupported(P) は true である。
　5. すべての pre#2（Table）について、
　　次の前提が成り立つならば、
　　　・db(n) は在り、その値は pre#2 である。
　　pre#2 に現れるすべての r#4（Row）について、
　　次が成り立つ。
　　　・HasSchema(r#4, s) が成り立つ。 ▸
　6. nodeSem(sem, n, P, db, 成功（結果 t#4）) が成り立つ。
【結論】
　1. HasSchema(r#5, s) が成り立つ。 ▸
ここで、次の別名を使う（表示上の略記であり、命題の一部ではない）。
【式1】 ＝ dropTable(db, n)
```

#### 例 7（読めなかった部分がある例）: 検証の成立が意味すること — `Flowtract.Verify.verified_run`

```text
∀ {U : Type} (sha : ByteArray → String) (si : Translate.StepInput) (format : Cli.Format)
  (toFile : Bool) (i : Input) (L : ReqLib),
  Translate.step sha si = Translate.StepOutput.done format toFile i.translation →
    L.shape = (libOf i.consts).shape →
      (∀ (en : Entry),
          en ∈ entries i →
            en.proofAccepted = true → en.proofClean = true → Entry.ProofHolds i L en) →
        Cli.exitCode (outcome i) = 0 →
          ∀ (p : PropSpec),
            p ∈ i.spec.propositions →
              ∃ user rd as,
                (∀ (a : String × Digest), a ∈ user → a ∈ i.spec.statedFor p) ∧
                  L.req p.statement = some rd ∧
                    List.map L.assume user = List.map some as ∧
                      ∀ (ctx : Sql.Ctx) (db : Resolved.FullDb U),
                        Resolved.FullConforms i.translation.sources db →
                          (∀ (t : Schema.Table),
                              t ∈ i.translation.sources → (db t.table).isSome = true) →
                            (∀ (a : AssumptionDef),
                                a ∈ as → a.holds (Resolved.erase (layout i.translation) db)) →
                              verified_run.match_1 (fun x => Prop) p.kind
                                (fun _ =>
                                  ∀ (t : Sql.Table),
                                    Translate.closureStmtsSem (coreEnv ctx) (layout i.translation)
                                        i.translation.stmts i.translation.target db
                                        (Outcome.success t) →
                                      rd.post (Resolved.erase (layout i.translation) db) t)
                                fun _ =>
                                (∃ t,
                                    Translate.closureStmtsSem (coreEnv ctx) (layout i.translation)
                                      i.translation.stmts i.translation.target db
                                      (Outcome.success t)) ∧
                                  ∀ (o : Outcome Sql.Table),
                                    Translate.closureStmtsSem (coreEnv ctx) (layout i.translation)
                                        i.translation.stmts i.translation.target db o →
                                      ∃ t, o = Outcome.success t
```

試作の出力（畳んだ形）:

```text
すべての U（Type）、sha（ByteArray → String）、si（StepInput）、format（Format）、toFile（Bool）、i（Input）、L（ReqLib）について、
次の前提がすべて成り立つならば、
　・step(sha, si) は done(format, toFile, i の translation) に等しい。
　・shape(L) は shape(libOf(i の consts)) に等しい。
　・次の条件が成り立つ：
　　entries(i) に現れるすべての en（Entry）について、
　　次の前提がすべて成り立つならば、
　　　・proofAccepted(en) は true である。
　　　・proofClean(en) は true である。
　　次が成り立つ。
　　　・ProofHolds(i, L, en) が成り立つ。 ▸
　・exitCode(outcome(i)) は 0 に等しい。
spec(i) の propositions に現れるすべての p（PropSpec）について、
次が成り立つ。
　・次のすべてを満たす user（AssumptionSet）、rd（ReqDef）、as（List AssumptionDef） の組が少なくとも 1 つ存在する。
　　・user に現れるすべての a（String × Digest）について、次が成り立つ。
　　　・a は statedFor(spec(i), p) に現れる。
　　・（L の req）(p の statement) は在り、その値は rd である。
　　・user の各要素を L の assume で写したリスト（順序と重複を保つ） は as の各要素を some で写したリスト（順序と重複を保つ） に等しい。
　　・次の条件が成り立つ：
　　　すべての ctx（Ctx）、db（FullDb U）について、
　　　次の前提がすべて成り立つならば、
　　　　・FullConforms(i の translation の sources, db) が成り立つ。 ▸
　　　　・i の translation の sources に現れるすべての t（Table）について、次が成り立つ。
　　　　　・isSome(db(t の table)) は true である。
　　　　・as に現れるすべての a#2（AssumptionDef）について、次が成り立つ。
　　　　　・holds(a#2, erase(【式1】, db)) が成り立つ。 ▸
　　　次が成り立つ。
　　　　・‹verified_run.match_1 (fun x => Prop) p.kind (fun _ => ∀ (t : Sql.Table), Translate.closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts i.translation.target db (Outcome.success t) → rd.post (Resolved.erase (layout i.translation) db) t) fun _ => (∃ t, Translate.closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts i.translation.target db (Outcome.success t)) ∧ ∀ (o : Outcome Sql.Table), Translate.closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts i.translation.target db o → ∃ t, o = Outcome.success t› が成り立つ。
ここで、次の別名を使う（表示上の略記であり、命題の一部ではない）。
【式1】 ＝ layout(i の translation)
【式2】 ＝ stmts(i の translation)
```

- この定理は Flowtract の中心の主張（終了コード 0 が何を意味するか）だが、結論の最も大事な部分が `match` 式で、
  Lean の表記のまま残った（`‹ … ›` の部分）。事後条件の命題と正常終了の命題とで結論が分かれる所である。
- 業務: 前半（どういう条件のもとで）は読めるが、肝心の結論が読めない。
- 開発: `match` の部分は Lean を読める人にしか読めない。`match` の読み下しが無い限り、この種の定理は
  読み下しだけではレビューできない。
- 読めない部分を黙って省かず、理由（`match`）を付けてそのまま出している点は、設計どおりである。

#### 例 8（読みにくい例）: 構造体の更新を含む命題 — `Flowtract.report_ignores_unformalized`

```text
∀ (c : Checkers) (r : Request) (u : List String) (read : Digest → String → Option SpecIdentity),
  (read r.spec.specDigest r.target =
        some
          (have __src := r.spec;
          { target := __src.target, specDigest := __src.specDigest,
            propositions := __src.propositions, commonAssumptions := __src.commonAssumptions,
            unformalized := u }) ↔
      c.spec r.spec.specDigest r.target = some r.spec) →
    mkReport
        { kernel := c.kernel, audit := c.audit, counterexample := c.counterexample,
          satWitness := c.satWitness, satRefutation := c.satRefutation, resolve := c.resolve,
          lib := c.lib, registry := c.registry, catalog := c.catalog, graph := c.graph,
          config := c.config, semantics := c.semantics, spec := read }
        { target := r.target,
          spec :=
            have __src := r.spec;
            { target := __src.target, specDigest := __src.specDigest,
              propositions := __src.propositions, commonAssumptions := __src.commonAssumptions,
              unformalized := u },
          impl := r.impl, closureOrder := r.closureOrder, evidence := r.evidence } =
      have __src := mkReport c r;
      { target := __src.target, specDigest := __src.specDigest, impl := __src.impl,
        conditions := __src.conditions, obligations := __src.obligations,
        unmatched := __src.unmatched, unused := __src.unused, refutations := __src.refutations,
        closure := __src.closure, nodes := __src.nodes, functions := __src.functions,
        signatures := __src.signatures, assumptions := __src.assumptions,
        assumptionRows := __src.assumptionRows, unformalized := u,
        notGuaranteed := __src.notGuaranteed, expectedTables := __src.expectedTables,
        outsidePremises := __src.outsidePremises, outsideWriters := __src.outsideWriters }
```

試作の出力（畳んだ形）:

```text
すべての c（Checkers）、r（Request）、u（List String）、read（Digest → String → Option SpecIdentity）について、
次の前提が成り立つならば、
　・次の 2 つは同値である（一方が成り立つのは、他方が成り立つとき、かつそのときに限る）。
　　・read(r の spec の specDigest, r の target) は在り、その値は 〔__src を r の spec と置いて、SpecIdentity〔target: __src の target、specDigest: __src の specDigest、propositions: __src の propositions、commonAssumptions: __src の commonAssumptions、unformalized: u〕〕 である。
　　・（c の spec）(r の spec の specDigest, r の target) は在り、その値は r の spec である。
次が成り立つ。
　・mkReport(Checkers〔kernel: c の kernel、audit: c の audit、counterexample: c の counterexample、satWitness: c の satWitness、satRefutation: c の satRefutation、resolve: c の resolve、lib: c の lib、registry: c の registry、catalog: c の catalog、graph: c の graph、config: c の config、semantics: c の semantics、spec: read〕, Request〔target: r の target、spec: 〔__src を r の spec と置いて、SpecIdentity〔target: __src の target、specDigest: __src の specDigest、propositions: __src の propositions、commonAssumptions: __src の commonAssumptions、unformalized: u〕〕、impl: r の impl、closureOrder: r の closureOrder、evidence: r の evidence〕) は 〔__src を mkReport(c, r) と置いて、Report〔target: __src の target、specDigest: __src の specDigest、impl: __src の impl、conditions: __src の conditions、obligations: __src の obligations、unmatched: __src の unmatched、unused: __src の unused、refutations: __src の refutations、closure: __src の closure、nodes: __src の nodes、functions: __src の functions、signatures: __src の signatures、assumptions: __src の assumptions、assumptionRows: __src の assumptionRows、unformalized: u、notGuaranteed: __src の notGuaranteed、expectedTables: __src の expectedTables、outsidePremises: __src の outsidePremises、outsideWriters: __src の outsideWriters〕〕 に等しい。
```

- 業務・開発とも: 読めない。Lean のソースでは `{ r.spec with unformalized := u }` と短く書かれている所が、Lean の内部では
  全フィールドを書き出した構造体になっていて、読み下しはそれを忠実に 1 行で出す。最長の行は 1,212 文字になった。
- 「形式命題の無い条件の一覧だけを取り替えても、報告のほかの部分は変わらない」という単純な内容が、文からは読み取れない。
  「s のうち f だけを v に替えたもの」と読む規則（ほかのフィールドがすべて元の値の写しであることを確かめた上で）が
  あれば大きく改善するはずだが、作っていない。
- `flowtract` コーパスで、200 文字を超える行を持つ命題は 14 ある。

#### 例 9（展開すると長くなる例）: 正常実行の証明目標 — `Shop.Goals.normalExecution`

```text
Flowtract.Verify.runGoal model []
```

試作の出力（全部開いた形）:

```text
生成された証明目標（Flowtract が要件体系と実装のモデルから作った命題）。
runGoal(model, []) が成り立つ。
　↳ runGoal の定義を展開すると：
　　すべての ctx（Ctx）について、次が成り立つ。
　　　・TotalSuccess(modelSem(ctx, model), Contract〔admissible: Admissible(model, [])、post: 〔x（Database） を受け取り 〔x′（Sql.Table） を受け取り （常に成り立つ命題 True） を返す関数〕 を返す関数〕、requireSuccess: true〕) が成り立つ。
　　　　↳ TotalSuccess の定義を展開すると：
　　　　　すべての i（Database）について、
　　　　　次の前提が成り立つならば、
　　　　　　・Admissible(model, [], i) が成り立つ。
　　　　　　　↳ Admissible の定義を展開すると：
　　　　　　　　次のすべてが成り立つ。
　　　　　　　　　・inputsConform(model, i) が成り立つ。
　　　　　　　　　　↳ inputsConform の定義を展開すると：
　　　　　　　　　　　model の inputs に現れるすべての t（Schema.Table）について、次が成り立つ。
　　　　　　　　　　　　・holds(schemaAssumption(t), i) が成り立つ。
　　　　　　　　　・[] に現れるすべての a（AssumptionDef）について、次が成り立つ。
　　　　　　　　　　・holds(a, i) が成り立つ。
　　　　　　　　　　　↳ holds の定義を展開すると：
　　　　　　　　　　　　次のすべてが成り立つ。
　　　　　　　　　　　　　・a の absent に現れるすべての n（String）について、次が成り立つ。
　　　　　　　　　　　　　　・i(n) は「無し」である。
　　　　　　　　　　　　　・（a の pred）(restrictTo(i, a の tables)) が成り立つ。
　　　　　次のすべてが成り立つ。
　　　　　　・次を満たす s（Sql.Table） が少なくとも 1 つ存在する。
　　　　　　　・modelSem(ctx, model, i, 成功（結果 s）) が成り立つ。
　　　　　　　　↳ modelSem の定義を展開すると：
　　　　　　　　　closureSem(srcSem(coreEnv(ctx)), queryReads, queryUnfiltered, model の nodes, model の target, i, 成功（結果 s）) が成り立つ。
　　　　　　・次の条件が成り立つ：
　　　　　　　すべての o（Outcome Sql.Table）について、
　　　　　　　次の前提が成り立つならば、
　　　　　　　　・modelSem(ctx, model, i, o) が成り立つ。
　　　　　　　　　↳ modelSem の定義を展開すると：
　　　　　　　　　　closureSem(srcSem(coreEnv(ctx)), queryReads, queryUnfiltered, model の nodes, model の target, i, o) が成り立つ。
　　　　　　　次が成り立つ。
　　　　　　　　・次を満たす s（Sql.Table） が少なくとも 1 つ存在する。
　　　　　　　　　・o は 成功（結果 s） に等しい。
```

- 畳んだ形は「runGoal(model, []) が成り立つ。 ▸」の 1 行で、何も伝えない。開くと 36 行になる。
- 業務: 「前提を満たすどの入力についても、成功する実行があり、どの実行も成功する」という内容は、
  下から 10 行ほどに正しく出ているが、そこにたどり着くまでに `Contract〔…〕` の行や `inputsConform` の展開を
  読み飛ばす必要がある。著者の `意味:`（「正常実行」の説明）を先に読み、読み下しは確認に使う、という順序でないと
  読めない。
- 「[] に現れるすべての a について、次が成り立つ。」は、空のリストについての全称（何も要求していない）を、
  そのまま出している。読み手が「前提は 1 つも無い」と読み取れるかは怪しい（6.1 節）。機械が「これは空虚である」と
  書き足すことはしていない（命題に無いことは補わない）。
- `modelSem` の展開は `closureSem(…)` の 1 行で止まる。その先は再帰と `match` で、読み下せない。SQL の意味そのもの
  （実装のモデルが何をするか）は、読み下しの対象の外にある。

### 5.4 評価のまとめ

- 規則と句の表で**変換できる割合**は高い（読み下しが出ない命題は無く、Lean の表記が残るのは 8 命題）。
  しかし、この数は有用性を表していない。
- **読んで内容が分かる**と実装者が判断するのは、(1) 題材の要件の文のように、標準の演算（個数、位置、比較、NULL）で
  書かれた小さな命題、(2) 等式を並べた定理、(3) 「∀ … 前提 → 結論」で結論が短い定理、である。
- **正しく読み下されるが、読んでも分からない**のは、(4) 定義の名前が 10 個以上並ぶ定理、(5) 同値の中に存在や全称が
  入れ子になる定理、(6) 前提が命題の形をしている定理、(7) 構造体の更新や大きな項を含む定理、である。
  Flowtract 自身の仕様の中心の定理の多くは (4) から (7) にあたる。
- **読み下せない**のは、`match` と再帰を使う部分である。
- 業務担当者にとっての有用性は、Flowtract 自身の仕様ではなく、利用者が書く要件体系の読みやすさで決まる。
  その実物は、今のところ題材の 5 つの文と 1 つの前提しか無い。実務の要件（JOIN、集計、日付を含むもの）が
  どう読み下されるかは、E6.5 と E7 を待たないと評価できない。これは、この調査のいちばん大きな限界である。
- 行数（`flowtract`、畳んだ形）: 命題あたりの中央値は 8 行、最長は 57 行。全部開いた形の最長は 183 行。入れ子の深さは最大 12。

## 6. 誤読の危険

### 6.1 項目ごとの検討

| 危険 | 試作での扱い | 残る危険 |
|---|---|---|
| 日本語の作用域のあいまいさ（「すべての x について A かつ B」の B は x の中か外か） | 1 行に 2 つ以上の結合子を並べない。作用域は字下げと「次のすべてが成り立つ。」の枠で示す。1 行の中に入る論理式は必ず括弧で囲む | 字下げが失われる環境（読み上げ、コピー）ではあいまいになる。字下げだけで続く段（例 5、例 6）は見落としやすい |
| 「または」の排他的な読み | 「少なくとも 1 つが成り立つ（2 つ以上が成り立ってもよい）」と書く | 1 行の中の「または」（括弧つき）には、この注記が付かない |
| 「ならば」と空虚な真 | 枠の文で前提と結論を分ける | 前提が成り立たないとき、範囲が空のとき（例 9 の `[]`）に、命題が何も要求しないことは、文から読み取りにくい。機械は「空虚である」とは書かない。前提が互いに矛盾していて全体が空虚、という場合は、読み下しでは分からない（検証の側は充足可能性の証人で防いでいる） |
| 長い入れ子 | 字下げ。畳む | 深さ 12 は人には追えない。畳むと、見ていない部分があることを忘れる。「▸」の付いた行は「中身をまだ読んでいない」印であることを、画面で常に示す必要がある |
| 展開の爆発 | 既定は畳む。深さ 4 で止める。`match`、再帰、大きすぎる結果は展開しない | 展開が止まった所の名前（`closureSem` など）は、読み下しでは意味が分からないまま残る |
| 古典論理と構成的論理 | 存在は「少なくとも 1 つ存在する」、否定は「成り立たない」と読む。これは古典的な読み方である | 仕様は `Classical.choice` を許す公理に含めているので、命題の読みとしては問題にならないと実装者は考える。二重否定や「存在しないわけではない」の形は、そのまま 2 段の否定で出る |
| Bool と Prop | `b = true` は「b は true である」、命題は「… が成り立つ」と、別の句で読む。`decide` は「… かどうかの判定」、`&&`、`!`、`==` は記号のまま出す | 「true である」と「成り立つ」の違いは、読む人には区別が付かない（区別する必要も普通は無い）。`&&` などを記号のまま出しているのは、Bool の式を日本語にすると命題の「かつ」と混ざるからである |
| NULL と三値論理 | `Value` 上の `none` と `Value.null` は「NULL」、`Value.int n` は「NULL でない整数値 n」と読む。型が `Datum` のときだけ「NULL」と読み、ほかの `Option` の `none` は「無し」と読む | SQL の式の評価（`NULL = NULL` が NULL になる、WHERE が NULL の行を落とす、など）は、SQL の意味の定義の中にあり、要件の文には現れない。読み下しは三値論理を説明しない。要件の文が「NULL でない」を明示的に言っていれば、それは読める（例 1） |
| Option | `x = some v` は「x は在り、その値は v である」、`x = none` は「x は「無し」である」 | 「在り」は、テーブルが存在する（`db(t)` が在る）ことにも、位置に値がある（`row[2]?` が在る）ことにも、同じ句を使う。「値が無い」と「NULL である」は別の句なので混ざらないが、読む人がこの 2 つを区別して読むかは別である |
| 位置の番号 | 「2 番目の値（先頭を 0 番目と数える。…）」と、毎回 0 始まりを言う | 長い。それでも「2 番目」を 3 列目と読まずに 2 列目と読む危険は残る |
| 同じ名前の変数 | 2 つ目以降に `#2`、`#3`。展開の中は `′` | 読みにくい（例 5） |
| 名前からの思い込み | 名前はそのまま出す。意味は著者の記述か展開で確かめる | `amountsPositive` という名前の定義が「0 以上」でも、畳んだ読み下しは同じである。**畳んだ読み下しだけでレビューした、と言ってはいけない** |
| 読み下しを「保証された説明」と受け取る | — | 読み下しは命題を言い換えただけで、要件が業務として正しいことも、命題が自然言語の要件に忠実であることも、何も言わない。画面と文書でそう書く必要がある |

### 6.2 著者の記述との区別

- 読み下しの JSON では、機械が命題から作った部分（`fixed`、`var`、`const`、`lit`、`type`、`lean`）と、著者の記述
  （`author`、`context`、`typeAuthor`。どれも `provenance: "author"`）は、別のメンバーである。混ざることは無い。
- 表の形では、【対象】の各行に、docstring の `変数:` に書かれた役割を「〔著者の記述: …〕」と付けて出した。
  これは読みやすさを大きく上げるが、著者の記述が命題と合っていることは照合していない（著者が `c` を「検査の一式」と
  書いていても、機械はそれを確かめない）。
- 要件や前提、証明目標の先頭に出す「要件の文（ReqDef の post）。第 1 引数は …」は、機械が命題から読んだものでも、
  著者が書いたものでもなく、形式パッケージのインターフェースについての固定の文である。3 種類目の由来として区別した。

## 7. 実装と保守の負担、数式との共存

### 7.1 規模

- 試作: Lean で 1,968 行（モデルと展開 330、句の表 166、文と JSON 734、コーパス・別名・表・検査・統計 738）。
  表示モデルと逆変換、印字は、既存の `Generator.Math` と `Generator.Pretty` をそのまま使った。
- 句: 110 個。表示モデルの規則（数式の規則表）1 つに、句が 1 つ対応するのが基本で、数式の規則を増やすときに
  句も 1 つ増やす、という保守になる。
- 実行時間: 774 命題と用語集 2,099 項目で約 8 秒（1 台の開発機。入れ替えた変種 6,535 個の読み下しを含む）。
- 出力: `readings.json` は約 37 MB（数式の表示モデル、3 つの形の文、用語集をすべて含む調査用の形）。製品では、
  数式と同じ表示モデルから読み下しをブラウザ側で組み立てれば、追加のデータは句の表だけで済む可能性がある。
  ただし、それは「ブラウザに意味の判断を持たせない」という今の方針との関係を整理する必要がある（8 章）。

### 7.2 語彙が増えたとき

- **GoogleSQL の対応範囲を広げたとき**（E6.5）: 句が要るのは、要件の文に現れる値と演算（STRING、日付、NUMERIC の
  値の構成子、文字列や日付の比較など）で、SQL の関数 1 つずつではない。SQL の関数は実装のモデルの側にあり、
  要件の文には、著者が選んだ Lean の式で現れる。型と演算の種類ごとに数個ずつ、と見込むが、測ってはいない。
- **利用者が定義した語彙**（`expectedRows`、`qualifies` など）: 句は付けず、名前と著者の `意味:` と展開で見せる。
  したがって、利用者の語彙が増えても、Flowtract の句の表は増えない。読みやすさは、利用者が付ける名前と
  `意味:` の質、定義を小さく保つかどうかで決まる。これは、要件の書き方の指針（docs/lean-spec-conventions.md と
  `Assist.taskDirectives`）に書くべきことになる。
- **利用者が定義に「読み方」を付けられるようにするか**（たとえば docstring に `読み: {0} は有効な注文である`）は、
  読みやすさを大きく上げうるが、その文は著者の記述であり、定義の意味と合っていることを機械は確かめられない。
  機械の読み下しの中に著者の文が混ざることになるので、由来の表示を 1 語の単位で持つ必要がある。採否はオーナーの判断である（8 章）。
- **`match` の読み下し**は、作るなら規則 1 つだが、補助定数から場合分けを組み立て直して照合する部分が要り、
  今回の句の追加とは質の違う作業である。定義の本体の多くが `match` を使うので、用語集の読み下しを広げるには必要になる。
- **言語**: 句の表は日本語である。製品は利用者が書いた言語をそのまま見せる方針なので、英語の句の表が要るかどうかも
  決める必要がある（表を差し替えるだけで済む作りにはなっている）。

### 7.3 数式・Lean の表記との共存

- 読み下しは、数式と**同じ表示モデル**から作る。別の解析はしない。したがって、数式に出る式と読み下しに出る式が
  食い違うことは、作りの上で起きない（どちらも同じ照合を通った同じ木から出る）。
- 画面の順序の案: 条件の文（著者）→ 読み下し（機械）→ 数式 → Lean の表記。読み下しが出せない部分、
  Lean の表記が残る部分は、その場に理由を出す。数式と Lean の表記は、今のまま残す（読み下しは置き換えではない）。
- 数式のほうが読みやすい命題もある（例 8 は、数式でも長いが、構造体の表として見たほうが分かる）。
  読み下しと数式のどちらを先に開くかは、利用者が選べるのがよい。

### 7.4 相互の強調（読み下しと数式の対応する部分を光らせる）

- 読み下しの木の節と、その中の句の穴に入った部分は、すべて部分項のパスを持つ。数式の JSON も同じ木である。
  今回の出力で、読み下しの節 66,814 個のうち 65,737 個のパスが、数式の木の節に解決できることを、スクリプトで確かめた
  （残りは `let` と、引数として渡された命題の中で、数式の木に対応する節が無い）。
- したがって、読み下しの 1 句にポインタを置くと数式の対応する部分を強調する、その逆も、データの上では可能である。
  画面での実装と確認は、ビューワーの試作の担当に渡した（`readings.json`）。この調査では画面は作っていない。
- 展開した定義の中は、展開した命題の数式（`expand.formula`）に対するパスになる。別名は、凡例の読み下しがパスを持つ。
- 表の形で【対象】に集めた変数は、束縛の位置のパスを持つので、元の式のどこで束縛されているかを示せる。

## 8. 推奨と限界、オーナーに決めていただきたいこと

### 8.1 E5-C への推奨（実装者の提案。承認されていない）

1. **方式**: 数式と同じ表示モデルから、固定の句の表で読み下す決定的な変換を、Lean の定義として形式パッケージの
   カタログ生成に入れる。LLM は使わない。読みのモデルへのまとめ方は、逆変換との照合を毎回行い、通らなければ読み下しを出さない。
2. **形**: 主は構造化した文（入れ子の箇条書き）。最上位が「∀ … 前提 → 結論」の命題には表の形（対象・前提・結論）を、
   結論が等式の並びなら「項目 ＝ 期待値」の表を出す。逐語の 1 行は、1 行の中の式にだけ使う。
3. **定義**: 仕様が定義した名前には句を付けず、名前のまま出して、著者の `意味:` と、その場で開ける展開
   （定義上等しいことを確かめたもの）を付ける。既定は畳む。畳んだ行には、開いていない印を常に出す。
4. **別名**: 3.4 節の規則で、表示上の別名を付ける。凡例を式のすぐ下に出し、命題の一部でないことを書く。
5. **表示**: 読み下しは「命題から機械的に作った文」と表示し、著者の記述と常に区別する。読めない部分は Lean の表記のまま
   理由を付けて出す。数式と Lean の表記は残す。読み下しがあることを、要件が正しいことや、命題が要件に忠実であることの
   根拠として表示しない。

### 8.2 限界（この方式でできないこと）

- 定義の名前の意味は伝わらない。読み下しは、論理の骨組みを日本語にするだけである。
- `match`、再帰を使う定義は読み下せない（今回の範囲では）。SQL の意味そのものは対象の外である。
- 大きな定理は、正しく読み下しても、単独でレビューできる文にはならない。著者の説明と見比べる使い方になる。
- 句の言い回しの正しさ、日本語としての読みやすさは、人のレビューによる。機械の保証は構造までである。
- 業務要件での有用性は、題材が小さいため、ほとんど評価できていない。
- 利用者テストをしていない。5 章の「読める」「読めない」は実装者（AI）の判断で、Lean を読めない人の判断ではない。

### 8.3 オーナーに決めていただきたいこと

| 番号 | 事項 | 実装者の案 |
|---|---|---|
| RB-1 | 読み下しを製品（カタログ）に入れるか。入れるなら、主の形と従の形 | 入れる。主は構造化した文、従は表の形（8.1） |
| RB-2 | 固定の句の表（110 個）を誰がレビューし、承認するか。変更の手続き | 表は人が書いた固定の文として、記号の説明（数式の symbol reference）と同じ扱いにする。独立した AI のレビューのあと、オーナーが読む |
| RB-3 | 利用者が定義に「読み方」の文を付けられるようにするか（著者の記述が機械の読み下しの中に入る） | 当面は入れない。名前と `意味:` と展開で足りるかを、実務の要件で見てから決める |
| RB-4 | 読み下しの位置づけの文言。「機械が命題から作った文であり、句の言い回しは人がレビューしたもので、忠実さの数学的な保証ではない」と画面と文書に書くこと | 書く。カタログの信頼境界（数式の照合の限界と同じ節）に加える |
| RB-5 | 表の形での並べ替え（結論側の ∀ を対象に集める）、`x = some v` を「在り、その値は v」と読むこと、`∀ x ∈ l` を「l に現れるすべての x」と読むこと、のように、式の形を少し変えて見せる読み方を認めるか | 認める。どれも意味を変えないが、命題ごとに機械で照合しているのは後の 2 つだけである（読みのモデルの逆変換）。表の並べ替えは照合の対象に加える |
| RB-6 | 読み下しを組み立てる場所。Lean で全部作る（データが大きくなる）か、ブラウザで表示モデルと句の表から組み立てる（ブラウザに規則の適用を持たせる）か | Lean で作る。ブラウザは描画だけ、という今の方針を保つ。データの大きさは測ってから対処する |
| RB-7 | 句の表の言語（日本語だけか、英語も持つか） | Flowtract 自身の仕様は日本語なので、まず日本語。英語は利用者の要望が出てから |
| RB-8 | `match` の読み下しと、構造体の更新（`{ s with … }`）の読み下しを E5-C の範囲に入れるか | 構造体の更新は入れる（効果が大きく、照合もできる）。`match` は、定理の文の 8 か所と中心の定理（例 7）に効くので入れたいが、作業の量を見積もってから |
| RB-9 | 読み下しの生成を、製品の信頼境界と義務（Obligations.lean）にどう載せるか | 読み下しは検証の判定に関わらないレビューの補助なので、数式と同じく、照合とその限界を書く。新しい義務は、読みのモデルの逆変換を Lean の定義にした時点で検討する |

## 9. 実行したこと、していないこと

- 実行した: `research/readback/` での `lake build`（成功）、`bash research/readback/run.sh`（終了コード 0。2 回実行し、
  `readings.json` がバイト単位で一致）、出力の JSON のパスの解決の検査（スクリプト）。
- 変更していない: `formal/` 以下、製品のコード、カタログの出力。したがって `formal/scripts/verify.sh` は実行していない
  （対象に変更が無い）。
- していない: 独立したレビュー、利用者テスト、ブラウザでの表示、dbt 側の題材と testdata/shop/mathlib-example の読み下し、
  macOS と Linux での実行、読みのモデルの性質の証明。
