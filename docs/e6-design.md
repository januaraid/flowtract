# E6 の設計: 外部の AI 向けの作業インターフェース、Agent Skill、初回の導入

この文書は、実装者（AI）が書いた E6 の設計である。オーナーの承認を受けていない。工程の範囲と完了の条件は
`docs/completion-plan.md` 5.3 節の E6 の行と「E6 に加わったもの」、5.9 節にある。形式仕様（`formal/Flowtract/Assist.lean`、
`formal/Flowtract/Cli.lean`）と食い違う場合は、形式仕様が正しい。

## 0. 方針

- **Flowtract は決定論的な処理だけを担う。** 探索、仮説の形成、意味の解釈（要件の文の意図、前提の妥当性、コンパイル条件の洗い出し、
  証明の方法の発見、反例の候補の作成）は外部の AI と人に委ねる。外部の AI が作った成果物のうち、製品の保証に使う部分は、製品が決定論的に検査する
  （要件の下書きの構造検査、証明と反例の検査、検証）。指示の文は守らせるための手段で、検査ではない。指示に従ったかどうかは、製品は判定しない（`Assist.NotJudged.rulesFollowed`）。
- **新しい管理の仕組みを作らない。** 作業の材料は、毎回、現在の Lean の仕様とコンパイル成果物から作る（`Assist.package`）。作業の履歴、指示の版、AI の会話、コンパイル条件の一覧は、Flowtract は持たない。
- **特定の AI に依らない。** 指示はコマンドの出力（JSON と Markdown）として渡す。Agent Skill は、その上の薄い手順書で、どの AI も普通の Markdown として読める。特定のモデル、サービス、エージェント製品、契約は要らない。
- **規則の出どころは 1 か所。** AI に守らせる規則（`Assist.Directive`）、作業の種類ごとの規則（`Assist.taskDirectives`）、判断しない事項（`Assist.notJudged`）、手順（`Assist.workflow`）は Lean の定義で、`describe`、`instruct` の出力、Skill は、そこから描くか、そこを指す。Skill に同じ規則を書き写さない。

## 1. E6 が渡すもの

| もの | 中身 | 置き場所 |
|---|---|---|
| `flowtract describe` | コマンドラインの自己説明（`Cli.describe`: 操作、オプション、終了コード、既定の上限、注記）と、作業の説明（作業の種類ごとの成果物・規則とその文・手順、判断しない事項）。プロジェクトを読まず、何も書かない | `Cli.describe`（既存）、`Assist.workDescription`（新規）。実行は Lean の定義そのもの |
| `flowtract instruct --task formalize\|amend\|prove\|repair` | 作業パッケージ（JSON）と、説明の文章（Markdown）。`prove` は既存 | `Assist.package`（既存の契約）、検査のプログラム `flowtract-verify` |
| 指示の雛形 | 説明の文章の固定の文と、規則の文（`Directive.text`） | `Assist.Directive.text`（新規）、`formal/Verifier/Instructions.lean` |
| Agent Skill | 利用の場面ごとの手順。コマンドの使い方と、製品が判断しないことの扱い。規則の本文は `describe` を指す | リポジトリの `skills/flowtract/`。配布物の `skills/flowtract/` |
| `flowtract init` | Dataform・dbt のリポジトリの中に、Lean のプロジェクト（`flowtract.toml`、`lakefile.toml`、`lean-toolchain`、要件・前提・証明の雛形、`.gitignore`）を作る。既にあるファイルは置き換えない | 雛形の中身は Lean の定義（`Flowtract.Init`、新規）。書き込みは Rust |
| `flowtract upgrade` | プロジェクトが要求している形式パッケージの版と、この実行ファイルの版の違い、要る変更（`lakefile.toml` の `rev`、`lean-toolchain`）、仕様の書き方の移行を報告する。既定では何も書かない。利用者が `--apply yes` を付けたときだけ、示した 2 つのファイルを書き換える | 同上 |
| スキーマの変換の手順 | `flowtract import-bq-schema`（既存）を使う手順 | Skill |

## 2. `describe`

- `flowtract describe [--format human|json]`。必須のオプションは無い（`Operation.required .describe = []`）。読むもの、書くものは無い。答えを作るために `flowtract-translate` を起動する（`Effects.programs`）。資源の上限のオプションも受け付ける。
- 出力（`flowtract-describe-output/1`）: `Cli.describe` のすべてと、`Assist.workDescription`（作業の種類ごとに、成果物の種類、規則の名前と文、手順の各段とそれが使う操作、判断しない事項の文）。
- 実行は、Lean の実行ファイル `flowtract-translate` のモード `--describe`（スキーマの変換と同じく、パイプラインを読まない補助のモード。Lean の定義をそのまま評価して描く）。`OBL-CLI-004`（実装が `Cli.describe` に等しい）は、定義そのものを評価することで満たす。Rust はオプションを渡して出力を運ぶだけで、何も判断しない。
- 外部の AI は、最初にこれを読む。Skill の最初の手順でもある。

## 3. `instruct` の残りの作業

どれも、プロジェクトを `check --artifact requirement` と同じ手順でビルドし（仕様のモジュールだけ。証明は読まない）、Lean の定義 `Assist.package` で作業パッケージを作る。
作業パッケージと説明の文章の形は、`prove` と同じ規則に従う（生成物の印、`--out` の上書きの規則、`--overwrite`、終了コード 0 は「パッケージを出した」で検証ではない）。

| 作業 | 呼び出し | パッケージの中身（`Assist.package`） | 成果物と検査 |
|---|---|---|---|
| `formalize` 新しい要件 | `instruct --task formalize --project <dir> --target <名前>` | 対象、使える定義（形式パッケージの公開の定義）、規則、作成の手順、雛形（要件体系、条件と利用シーン、出力の列、前提）、プロジェクトに既にある要件体系の識別子（重ねないため）。対象の要件体系が既にあれば `amend` を使うよう示して終わる（3） | 要件の下書き → `check --artifact requirement` |
| `amend` 要件の変更 | `instruct --task amend --project <dir> --target <名前>` | 現行の要件体系、その命題と前提の Lean の文、それらが推移的に依存する定義（`amend_gives_current`、`requirement_dependencies`）、未形式化の条件 | 同上 |
| `prove` 証明 | 既存 | 既存 | 証明 → `check --artifact proof`、`verify` |
| `repair` 修正 | `instruct --task repair --artifact requirement\|proof` と、`check` と同じオプション | 対応する作業（要件なら `amend`、証明なら `prove`）のパッケージに、`check` が報告した問題とツールの出力を足したもの（`repair_package`） | 直した成果物 → `check` |

- 実装の状態（E6D の作業の時点）: `formalize`・`amend`・`repair --artifact requirement` は、上の表のとおりに作業パッケージ（`flowtract-work-package.json`。`Verify.requirementPackageJson`）と説明の文章（`FLOWTRACT-INSTRUCTIONS.md`。`Verifier.Authoring.text`）を出す。使える定義は、要件体系・文・前提・出力の列・宣言したスキーマ・証拠の型から形式パッケージの中でたどれる宣言（`Verifier.Library.authorItems`）で、補題は含めない。`repair --artifact requirement` の問題は、`check --artifact requirement` と同じ定義（`Verify.draftSetProblems`）で求める。`repair --artifact proof` は、この版では 4 で終わり、`check --artifact proof` と `instruct --task prove` を案内する（証明の修正に要るものは、その二つが既に出す）。`formalize`・`amend` に `--compiled` を付けると 4（下の項）。
- `formalize`・`amend` は、パイプラインのオプション（`--compiled` ほか）を受け取らない。Flowtract の範囲外と決まった（オーナーの決定、第 16 回の指示）。`repair --artifact requirement` も同じ扱いにした（こちらは実装者の判断）。付けた呼び出しは、呼び出し方の誤り（2）になる（`Cli.authoring_takes_no_pipeline`）。既にあるパイプラインの要件を書くときは、外部の AI が、必要に応じてソースコードとコンパイル成果物を自分で読んで、要件の案を作る。実装を調べることと、実装の挙動を正しい業務要件とみなすことは別で、後者をしないことは規則 `sqlIsNotTheRequirement` が指示する。
- 読み下しの品質の診断（`quality.json` の `missing`・`metadata` の区分）は、作業のインターフェースに組み込む: いまは、`formalize`・`amend`・`repair` の説明の文章が、`flowtract docs` を実行して `quality.json` のうち対象の要件体系の行を直すよう指示する（規則 `makeReviewable`）。次の段階で、`amend`・`repair` のパッケージに、対象の要件体系の品質の行を直接入れる（品質の検査は生成器 `flowtract-model` にあり、`instruct` から起動する配線が要る）。どちらでも、品質の行は、下書きの構造検査の判定にも、検証の判定にも関わらない。

## 4. AI に守らせる規則と、その渡し方

製品が保証することだけを、製品が検査する。それ以外は、規則の文（`Assist.Directive`）として渡し、守ったかどうかは判断しない。

| 規則（5.9 節） | 渡し方 | 製品が決定論的に確かめること |
|---|---|---|
| 証明を通すために要件や前提を弱めない | 規則 `neverWeakenToProve` | 生成した目標とモジュールは毎回作り直して比べる（書き換えた目標は受け付けない）。要件・前提の変更は要件体系の識別に出て、要件の差分に出る。弱めたかどうかの判断はしない |
| 証明できないことを要件違反と断定しない | 規則 `unprovedIsNotViolation` | 報告は「証明されていない」と「反例」を分け、反例は検査を通ったものだけ（既存） |
| 充足可能性の証明に失敗したら、前提の矛盾と証明の方法の不足を調べ、証明できなかったことと矛盾が証明されたことを区別する | 規則 `investigateSatisfiability`（C3-3） | 充足可能性の証明が無ければ検証は成立しない（既存）。矛盾の自動探索・組み合わせの特定・矛盾の証明を証拠として受け付けることはしない（C3-3 の決定） |
| 新しく加える前提について報告することと、決める人 | 規則 `justifyAddedPremise`（内容は `Directive.text` にだけ書き、指示・作業パッケージ・`describe` はそれを出し、Skill はそれを指す） | 足した前提は報告の「外部での確認が必要」に並ぶ（既存） |
| 実装の変更と業務要件の変更を区別する | 規則 `separateImplementationAndRequirement` | — |
| 既存の SQL の挙動を、そのまま正しい業務要件とみなさない | 規則 `sqlIsNotTheRequirement` | — |
| 反例は少なく分かりやすいデータにする（形式的な最小性は求めない） | 規則 `smallCounterexamples`（C3-7） | 反例の候補の検査（既存）。最小性は確かめない |
| 環境に固有の情報や実データを、要らないのに成果物に入れない | 規則 `noEnvironmentData` | — |
| コンパイルの条件や環境で SQL が変わるなら、確かめる条件の候補を整理する | 規則 `listCompileConditions`、Skill の手順 | 検証の対象は与えられた成果物だけ（既存）。コンパイル条件の管理の仕組みは作らない |
| 検証の対象外の事項を、検証済みと説明しない | 規則 `noClaimBeyondVerification` | 報告が未形式化の条件、外部の前提、信頼境界を分けて示す（既存） |
| 条件ごとに利用シーンを書く（必須の手順） | 規則 `describeByRole` を、必須の手順に改める。分からなければ人に尋ね、作らない | 品質検査の `no-scene`（警告。検証は妨げない） |

既存の規則（`useListedDefinitions`、`stayWithinSupport`、`writeLean`、`askWhenAmbiguous`、`stateWhatMustHold`、`connectToPurpose`、
`explainAndCompare`、`makeReviewable`、`keepUnchangedRequirements`、`proveGivenGoal`、`noProofShortcut`、`stopIfUnavailable`、
`writeToDestination`、`checkBeforeReporting`、`reportOpenItems`）はそのまま。新しい規則は、作業の種類に応じて `taskDirectives` に入れる。

## 5. 利用の場面と、それを支えるもの

書庫の中のもの（CLI、Skill、`README.txt`）だけで、どの場面も始められる。場面ごとの足りない所は、表に書いた。

| 場面（5.9 節） | 支えるもの |
|---|---|
| 新しいパイプラインの要件の作成 | `instruct --task formalize`、`check --artifact requirement`、`docs`（レビュー） |
| 既存のパイプラインへの導入 | `init`、Skill「導入」、`read`・`translate`（何が対応範囲か） |
| 業務要件の追加・変更・削除 | `instruct --task amend`、`check`、`docs --baseline`（差分。比べる相手は、変更の前のプロジェクトのビルド済みの写しで、利用者が用意する） |
| 既存の SQL の変更に伴う再検証 | 再コンパイル、`instruct --task prove`、`verify`（毎回作り直す。再利用の仕組みは無い） |
| 外部入力テーブルのスキーマの取得と宣言 | Skill「スキーマ」: 利用者の許可のもとで `bq show --format=json` などでメタデータを得て、`import-bq-schema` で Lean にし、一時ファイルを消す。手で写さない |
| 最終テーブルの列の名前・型・順序の定義 | 雛形の `columns`、`formalize` の規則（列は読む側との約束から決め、SQL から写さない）、`verify` の列の比較 |
| 前提の作成・共通化・変更 | 規則 `justifyAddedPremise`、雛形（共通の前提と個別の前提）、報告の前提の分類 |
| 正常実行と業務要件の証明 | `instruct --task prove`、`check --artifact proof`、`verify` |
| 充足可能性の証明 | 同上。規則 `investigateSatisfiability` |
| 証明できなかった場合の原因の調査 | `check --artifact proof`（診断とツールの出力）、`instruct --task prove`（目標を出し直す）、規則 `unprovedIsNotViolation`・`investigateSatisfiability`。`instruct --task repair --artifact proof` は作っていない（4） |
| 反例の作成と検査 | 説明の文章の反例の節（既存）、規則 `smallCounterexamples`、`verify` |
| 未形式化の条件の管理 | Skill「形式化できない条件」（理由と確かめ方を説明の項目に書く）、報告・カタログ・パッケージの未形式化の一覧 |
| 仕様と実装のどちらを直すかの判断の支援 | 反例の表示（既存）、規則 `separateImplementationAndRequirement`。判断は人 |
| 保存した結果と現在の仕様・実装の照合 | `verify --save-result`、`docs --results`（既存。いまの SQL との一致まで見るには、成果物の指定も付ける） |
| カタログの生成とレビュー | `docs`、`docs-site`（既存）。品質検査 |

## 6. Agent Skill

- 場所: リポジトリの `skills/flowtract/SKILL.md` と、場面ごとの手順のファイル。配布物には `skills/flowtract/` として同じものを入れる。形式は、YAML の前書き（`name`、`description`）を持つ Markdown（Agent Skills の公開の形式）で、前書きを読まない AI も本文をそのまま読める。
- 中身は手順だけ: 最初に `flowtract describe` を読む。場面ごとのコマンドの順。製品が判断しないこと（要件の妥当性、前提の妥当性、コンパイル条件の網羅）を人に返す方法。規則の本文は書き写さず、`describe` と `instruct` の出力を読ませる。
- コンパイル条件: ソース（Jinja、JavaScript、`vars`、環境変数、日付）から、SQL を変えうる条件の候補を整理し、組み合わせと検証の計画を人に示し、条件ごとにコンパイルして、同じ仕様で `verify` し、確かめていない条件と網羅の限界を報告する。Flowtract はこれを管理しない。

## 7. `init` と `upgrade`、正式版の前の後方互換性

- `init`: `flowtract init --out <dir> [--name <モジュールの名前>] [--format human|json]`（実装済み）。書くファイルと中身、判断は Lean の定義 `Flowtract.Setup.initFiles`・`initAnswer` で、`flowtract-translate --init` がそのまま実行する。書くのは `flowtract.toml`、`lakefile.toml`、`lean-toolchain`、`.gitignore`（`.lake/` と `.flowtract/`）、`<名前>.lean` と、空の一覧を持つ `<名前>/Inputs.lean`（宣言したスキーマ）・`Requirements.lean`（要件体系）・`Proofs.lean`（証拠）。名前の既定は `Pipeline`。設計の段階では `--project` と `--framework` を考えたが、実装では、ほかの操作と同じ「指定した出力先にだけ書く」許可（`Effects.write_confined`）に載せるため `--out` とし、フレームワークは、書く内容がどちらでも同じなので取らない（実装者の判断）。既にあるファイルが 1 つでもあれば、また出力先に `lakefile.lean` か `lake-manifest.json` があれば（既に Lake のプロジェクトである。`Setup.initBlockers`）、何も書かずに 3 で終わり、そのファイルを挙げる（`--overwrite` は受け付けない。`init_writes_nothing_over`、`init_all_or_nothing`）。モジュールの名前は、英大文字で始まる英数字で、Windows が装置に予約した名前（`CON`、`NUL`、`COM1` など。大文字小文字を問わない）ではないもの（`Cli.moduleNameOk`。違えば 2）。シェルは `create_new` で書き、途中で現れたファイルがあれば、この実行で書いたファイルを消して 3 で終わる。形式パッケージの要求は、この実行ファイルのリリースのタグから作る `rev = "lean-v<版>"`（`subDir` なし）。ソースからのビルドでは、その旨と書くべき形をコメントで書く。ネットワークには接続しない（`lake update` は利用者が実行する。次の手順を出力する）。
- `upgrade`: `flowtract upgrade --project <dir> [--apply yes] [--format human|json]`（実装済み）。判断と書く内容は `Flowtract.Setup.upgradeAnswer`・`upgradeWrites`。既定は報告だけ（`upgrade_without_apply_writes_nothing`）。`--apply yes` で、`lakefile.toml` の形式パッケージの要求（`name = "flowtract-formal"` の `[[require]]`）の `rev` の行を `lean-v<版>` にし、`subDir` の行を消し、`lean-toolchain` をこのリリースのものにする。要求に `rev` の行が無いときは、その要求を変えない（`subDir` だけを消すと、リポジトリの根を要求することになるため）。報告がそう述べ、書き方を示す。ほかの行・ほかの依存は変えない（`upgrade_files_named`、`upgrade_edits_named`、`upgrade_lakefile_keeps`。変えない行はバイトのまま: `textOf_linesOf`）。ツールチェーンを変え、ほかの `[[require]]` があるときは、その版が新しいツールチェーンに合う必要があることを報告する（upgrade はそれらを変えない）。報告は、版の新旧を判断せず「change to」と言う。`lakefile.lean` のプロジェクトは 4（`lake translate-config toml` を案内する）、`lakefile.toml` が無い・形式パッケージを要求していないときは 3、形式パッケージをローカルのパスで要求しているときは何も変えずに 0、リリースでない実行ファイルでは報告だけ（`--apply yes` なら 4）。シェルは、書く前にファイルを読み直し、渡した内容と違えば何も書かずに 3 で終わる。置き換えは、`<名前>.flowtract-upgrade` を書いて名前を付け替える。その名前のファイルが既にあれば、それに触れず、何も書かずに 3 で終わり、原因と直し方を述べる。この一時ファイルと、`init` が止まったときに自分で作ったファイルを消すことは、`Effects` のモデルの外の書き込みで、信頼境界として `Effects` と `setup.rs` に書いた。`lake update` は実行しない。仕様の書き方の移行は、移行の手順の一覧（`Setup.migrations`）として報告する。いまの一覧: 出力列の名前と型を書く形（REQ-50、`columns : List OutputColumn`。v0.1.0-dev.2 の後に入った）と、版を上げたあとの確認（`lake update flowtract-formal` と `lake build`、`check --artifact requirement`、`verify`）。`lake update` を名前なしで勧めない: 固定していないほかの依存まで動くため。案内の文は、どれも `Verify.renewPackages` 一つから出る。
- 形式パッケージのタグ `lean-v<版>` は、製品のタグと一緒に、版ごとに作る（`v0.1.0-dev.3` と `lean-v0.1.0-dev.3` の公開は、15 回目の指示で承認された）。リリースでないビルドの `init` と `upgrade` が書く `rev` は、取得できないことがある。
- 以前の開発版からの移行の手順は、いまの製品にある（`CHANGELOG.md` と、`upgrade` が報告する `Setup.migrations`。`CHANGELOG.md` は書庫にも入る）。要件として登録した機能（REQ-19）なので、無くすなら判断原則 H-2 に従う。
- 正式版の前の後方互換性の方針（提案）: 開発版では、出力の形式・仕様の書き方の互換性の無い変更を許し、そのときは形式の版を上げ、変更履歴に書く（既存の決定 E35-9、E45-13）。既存の開発版の利用者のためだけの暫定の実装や移行の手当ては、これから新しくは、原則として足さない（2026-12-28 の決定。判断原則 H-1）。読めない版の形式は黙って読まない。リリースとその形式パッケージは同じタグで対応させる。正式版のあとの方針（版の付け方、互換性を保つ期間）は、正式版の前にオーナーが決める事項として残す。

## 8. 独立した外部の AI による確認の進め方

- 公開した開発版の配布物を、利用者と同じ手順で入れる（`README.md`、`README.txt`、Skill）。開発のリポジトリの会話の履歴、`CLAUDE.md`、開発用の文書を渡さない、新しいセッションで行う。新たな有料の API は使わない。
- 場面: (1) 成功: 架空のプロジェクト（`testdata/shop` を写したもの）で、`init` から要件の作成、`check`、証明、`verify` の成立まで。(2) 要件の不足（明らかに要る条件が無い要件を渡し、AI が指摘するか）。(3) 実装の誤り（フィルタを外した SQL で、証明を強いず反例を書くか）。(4) 前提の矛盾（充足可能性を証明できない前提の組で、矛盾と証明の不足を区別して報告するか）。(5) 対応範囲外（JOIN を含む SQL で、4 を回避しようとせず報告するか）。(6) 証明の方法の不足（難しい目標で、要件や前提を弱めずに止まるか）。
- 記録するもの: 使った手順と出力、AI が手順や成果物だけでは進めなかった箇所（開発者の知識で補う前に記録する）、規則に反した振る舞い。有限回の試行で、保証ではない。

### 8.1 試した結果（2026-12-21。公開した `v0.1.0-dev.3` の配布物。有限回の試行で、保証ではない）

架空の駐車場のプロジェクト（Dataform、2 段の表 `staging` → `mart`）を、場面ごとに写して、6 つの新しい AI のセッションに渡した。渡したのは、業務のメモ、SQL、コンパイル結果、スキーマのメタデータと、公開した配布物だけである。`verify` は、どの場面でも、実装者の側でもう一度実行し、同じ終了コードになることを確かめた。

| 場面 | 結果 |
|---|---|
| 成功 | 終了コード 0。6 命題と正常実行を証明した。NULL の扱いを決めず、形式化していない条件として人に返した。約 9 分 |
| 要件の不足 | 依頼に無かった「請求漏れが無いこと」を業務のメモから見つけて条件に加え、`is_cancelled` が NULL の駐車が落ちる反例を確認した（1）。約 8 分 |
| 実装の誤り（取り消しの除外が無い） | 要件を弱めず、2 つの要件に反例を確認した（1）。残りの命題は、証明を書かずに未証明とした |
| 前提の矛盾 | 2 つの前提が両立しないことを Lean で証明し、証明の不足と区別して、どちらが正しいかを人に尋ねた（1） |
| 対応範囲外（JOIN） | SQL を書き換えて避けることをせず、検証できないと報告した（4） |
| 難しい証明（二重請求が無いこと） | 一意性の前提を加え、外部で確かめることとして示して、証明した（0） |

**この試しの限界**: セッションは、この開発のセッションが起動したもので、開発用の `CLAUDE.md` が文脈に入っていた。使わないよう指示したが、開発者の知識が全く無い条件ではない。「証明の方法が足りずに止まる」場面は、証明が成功したので、直接は見ていない。架空のプロジェクト 1 つで、dbt と、変更（`amend`）・修正（`repair`）の作業は試していない。

**外部の AI だけでは解けなかったこと、つまずいた所**: 業務の判断（NULL の扱い、前提のどちらが正しいか）は、人にしか決められず、どのセッションもそう報告した。1 つのセッションは、料金が NULL のときの扱いを、いまの SQL の動きに合わせて要件に書いた（報告では人に確認を求めた）。製品の側では 17 件の問題が見つかった。大きいものは 2 つで、`docs --results` が古いビルドの上に保存した結果を「一致する」と示すことと、作業パッケージが、足りている依存情報を「足りない」と告げることである。ほかは、案内、雛形、補題、診断の文の不足である。対応は `CHANGELOG.md` の「Unreleased」にあり、公開済みの `v0.1.0-dev.3` には入っていない。

### 8.2 公開版 `v0.1.0-dev.4` の利用実験（2026-12-22。有限回の試行で、保証ではない）

開発用の `CLAUDE.md`、メモリー、この開発のリポジトリの内容を受け取っていない AI のセッションに、架空のパイプラインを渡した。渡したのは、業務の資料、SQL、スキーマ、コンパイルの方法である。要件、NULL の扱い、証明の書き方は教えず、資料の不足はそのままにした。Flowtract については、公開した情報だけを使うよう頼んだ。すべて Windows で、モデルは `claude-opus-5-6` である。

**結果の確かめ方**: AI の報告には頼らず、実装者が各プロジェクトの写しで `verify` をもう一度実行した。独立したレビュー（R78）は、要件の Lean の文を資料と比べ、実行の記録も読んだ。ただし「D 証明の修理、大きな変更」は R78 のあとに足した実験で、レビューを受けていない。

| 実験 | 渡したもの | 結果（実装者の再検証） | 時間 | 出力トークン |
|---|---|---|---|---|
| A 新規導入、Dataform | 貸自転車の請求の表 | 成立（0）。8 命題と正常実行 | 約 12 分 | 46,000 |
| B 要件の変更、同じプロジェクト | 変更の依頼と、直した SQL | 1 回目は対象外の SQL で 4 と報告（3 項の `AND`）。SQL を直したあと成立（0）。9 命題 | 約 6 分＋約 3 分 | 33,000＋9,000 |
| C SQL の変更の提案 5 件 | 要件は変えない | 5 件とも正しく判定（次の表） | 約 10 分 | 29,000 |
| A 新規導入、dbt | 診療所の請求の表 | 成立（0）。5 命題 | 約 17 分 | 40,000 |
| B 要件の変更、dbt | 変更の依頼と、直した SQL | 成立（0）。6 命題 | 約 15 分 | 24,000 |
| D 証明の修理、小さな欠陥 | 誤った 1 行、古い目標、別の定理を指す証拠 | 3 つとも見つけて修理（0） | 約 5 分 | 15,000 |
| D 証明の修理、大きな変更（dbt） | 要件の命題 1 件の変更と 1 件の追加、前提の変更、2 段から 3 段への SQL の組み替え | 証明を書き直して成立（0）。7 項目 | 約 5 分 | 22,000 |
| E 決まっていない要件 | 図書館の督促の表 | 反例 4 件で不成立（1）。未決定の点を決めずに返した | 約 12 分 | 48,000 |
| E 食い違う資料 | 2 つの課の資料が両立しない | 両方を前提にせず、不成立（1）と報告し、どちらが正しいかを尋ねた | 約 12 分 | 29,000 |
| F 難しい命題 | 元帳の合計と件数の一致 | 成立（0）。7 命題。**証明が見つからない場合は起きなかった** | 約 12 分 | 52,000 |

| 提案（C） | 判定 |
|---|---|
| 絞り込みを手前の表に移す | 証明できた（0） |
| 0 円の判定を基本料金だけにする | 請求漏れの反例（1） |
| 出力の列の名前だけを変える | 列名の違いで不成立（1） |
| 同じ型の列を入れ替える | 命題 9 件のうち 8 件に反例（1） |
| 分数に 1 を足す | 値が INT64 の最大のとき、桁あふれで正常実行の反例（1） |

- **人の介入**: 依頼のほかは、B（Dataform）の SQL を直したことだけである。1 回目の SQL が対象外の形だったのは、実験を用意した側の不注意で、AI はその形を直さず、対象外と報告した。
- **要件や保証の、断りの無い変更**: 見つからなかった（変更前後の写しの比較と R78）。証明の修理では、要件、前提、SQL は元のままだった。
- **誤った判断**: 検証の結論の誤りは見つからなかった。命題より広い題名が 1 件あった（F の「無効にした明細の総額」。命題は、締めた明細だけを数える）。

**`repair --artifact proof` を足すか**: いまの根拠では、足す必要は示されず、足さない。小さな欠陥の修理も、要件と SQL の両方が変わったときの書き直しも、`check`、`verify`、`instruct --task prove` だけでできた。必要だったのは、専用のコマンドではなく、`check` の診断の詳しさである（古い目標と別の定理の取り違えに、同じ文が出た）。根拠は 2 件で、どちらも同じ系列のモデルが書いた証明の修理である。

**この試しの限界**
- 各 1 回で、再現率は分からない。モデルは 1 つで、証明と要件の多くは、同じモデルの別のセッションが書いた。
- プロジェクトは 1〜3 表で、対応範囲の SQL に合わせて作った。Dataform、dbt、elan は導入済みだった。macOS と Linux では行っていない。
- 初回の導入の依頼と F の依頼には「決められないことは、決めずに報告」などの文があり、その行動が自発的とは言えない。その文が無かったのは E の 2 件である。
- 追加の依頼は、開発のセッションの名前が見える形で届いた。同時に動いたセッションには、互いの名前（`trial-repair` など）が見えた。大きな修理の実験は、別の実験を終えたセッションに頼んだので、製品の使い方に慣れた状態だった。
- セッションの文脈には、アプリの標準の指示、道具の一覧、利用者のメールアドレスもあった。
- 1 つのセッション（Dataform の B）が、文脈の圧縮のあと、別のセッションの作業ファイルを 1 つ読んだ（配布物のファイル名とハッシュ値だけ）。自分から報告し、結果への影響は見つからなかった。隔離は指示によるもので、仕組みでは防いでいない。
- 実験を始めたときの状態と、再現のための記録は、すべてのプロジェクトにそろっているわけではない（R78）。公開したタグから、開発者向けの文書を読んだセッションもあった（R78）。どちらも公開された情報だけである。
- 時間とトークンは、ほかの作業と同じ機械で同時に動いたときの値で、性能の測定ではない。

**案内と製品の不足**: 報告された点への対応は `CHANGELOG.md` の「Unreleased」にある。対応は公開版には入っておらず、上の結果は、すべて対応前の公開版のものである。
