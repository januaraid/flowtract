import Flowtract.Words.Sql
import Flowtract.Words.Verify
import Flowtract.Words.Assist
import Flowtract.Words.CoreA
import Flowtract.Words.CoreB
import Flowtract.Assist
import Flowtract.Verify.EndToEnd

/-!
# Flowtract.Words — what the definitions of Flowtract are called in a reading

Entries are written for definitions, never for a theorem, and each is used wherever its
definition occurs. An entry says what the definition means as far as a reader needs it to
follow a sentence; the definition itself is one step away in the list of terms, where the
`note` stands. Names of variables of single declarations are at the end.
-/

namespace Flowtract.Words

open Flowtract Flowtract.Sql Flowtract.Pipeline Flowtract.Resolved Flowtract.Translate

/-! ## Translation of the compiled SQL -/

reading_noun translation : "変換結果" note "コンパイル済み SQL から変換した形式モデル。対象テーブル、入力テーブルの宣言、依存するすべての SQL を含む。" := Translation
reading_noun stepInput : "変換の入力" note "コンパイル済みの成果物、入力テーブルの宣言、SQL 解析器の答えなど、変換に渡すもの全体。" := StepInput
reading_phrase translationTarget (t : Translation) : "{t}の対象テーブル名" := t.target
reading_phrase translationSources (t : Translation) : "{t}の入力テーブル宣言一覧" := t.sources
reading_phrase stepDone (sha : ByteArray → String) (si : StepInput) (f : Cli.Format) (b : Bool) (t : Translation) :
    "{sha}を使って{si}を処理すると変換に成功し、その答えは{t}、{f}、{b}からなる" := step sha si = StepOutput.done f b t
reading_noun format : "出力形式" := Cli.Format
reading_phrase fullDb (U : Type) : "宣言された全列を持つデータベース（対象外の列には{U}を使う）"
  note "テーブル名から、そのテーブルの行を引く。値の意味を扱わない型の列（対象外の列。TIMESTAMP や STRING など）も、中身を問わずに持つ。その中身がどんな型のデータであってもよいことを、型の引数で表す。" := FullDb U
reading_phrase hasTable {U : Type} (db : FullDb U) (n : String) : "{db}には{n}という名前のテーブルがある" := (db n).isSome = true
reading_phrase fullConforms {U : Type} (s : List Schema.Table) (db : FullDb U) : "{db}にあるテーブルの内容は、{s}に適合する"
  note "宣言されたテーブルが存在するなら、そのどの行も宣言どおりの数の列を持ち、INT64 と BOOL の列の値は宣言された型を持つ（NULL も許す）。テーブルが存在することまでは述べない。" := FullConforms s db
reading_phrase fullRequired {U : Type} (s : List Schema.Table) (db : FullDb U) : "{db}にあるテーブルでは、{s}で REQUIRED と宣言された列の値は NULL でない"
  note "対象は、値の意味を扱う列（いまは INT64 と BOOL）だけである。それ以外の型の列については、何も述べない。" := Verify.FullRequired s db
reading_phrase keptInput {U : Type} (t : Translation) (db : FullDb U) : "{db}から、{t}が値を扱う列だけを残した入力"
  note "各テーブルの各行から、値の意味を扱う型（いまは INT64 と BOOL）の列の値だけを、順に取り出したもの。行の数は変わらない。" := erase (Verify.layout t) db
reading_alias keptInputName {U : Type} (t : Translation) (db : FullDb U) : "絞り込み後の入力" := erase (Verify.layout t) db
reading_phrase canSucceed {U : Type} (c : Ctx) (t : Translation) (db : FullDb U) (o : Table) :
    "{c}のもとで{t}の SQL を{db}に対して実行すると、成功して{o}が得られることがある"
  note "形式モデルが、この結果になる実行を許すこと。許される実行は 1 通りとは限らない。" := closureStmtsSem (Verify.coreEnv c) (Verify.layout t) t.stmts t.target db (.success o)
reading_phrase canEnd {U : Type} (c : Ctx) (t : Translation) (db : FullDb U) (o : Outcome Table) :
    "{o}は、{c}のもとで{t}の SQL を{db}に対して実行したときに許される結果の1つである"
  note "形式モデルが、この結果になる実行を許すこと。許される実行は 1 通りとは限らない。" := closureStmtsSem (Verify.coreEnv c) (Verify.layout t) t.stmts t.target db o

/-! ## A verification -/

reading_phrase sameShape (l m : ReqLib) : "{l}は{m}と、要件の文と前提が述べる性質を除いて同じである"
  note "どの識別値についても、定義の有無、対象テーブル名、列の型、前提が挙げるテーブル名が一致する。" := l.shape = m.shape
reading_phrase libShape (l : ReqLib) : "{l}の形" note "要件の文の対象テーブル名と列の型、前提が挙げるテーブル名だけを残し、条件の中身を取り除いたもの。" := l.shape
reading_noun verifyInput : "検証" note "1 回の検証。検証に渡すもの全体で表す。変換結果、要件体系、証拠、Lean が証拠の定理について答えた事実の表など。" := Verify.Input
reading_phrase inputTranslation (i : Verify.Input) : "{i}の変換結果" := i.translation
reading_phrase inputConsts (i : Verify.Input) : "{i}の定数一覧" := i.consts
reading_phrase inputSpec (i : Verify.Input) : "{i}の仕様" := i.spec
reading_phrase libOf (c : List Spec.ConstInfo) : "{c}から作る計算用定義集" := Verify.libOf c
reading_noun evidenceEntry : "証拠の項目" note "証拠 1 件に、Lean がその定理について答えた事実と、今回の実行が求める証明目標を添えたもの。" := Verify.Entry
reading_phrase inputEntries (i : Verify.Input) : "{i}の証拠の全項目" := Verify.entries i
reading_phrase accepted (e : Verify.Entry) : "{e}の証明は、今回の証明目標の証明として受理されたと記録されている"
  note "記録とは、検証プログラムが Lean のカーネルに問うて作った事実の表のこと。" := e.proofAccepted = true
reading_phrase clean (e : Verify.Entry) : "{e}の証明は、認められた公理だけを使うと記録されている"
  note "認められた公理は propext、Classical.choice、Quot.sound の 3 つ。" := e.proofClean = true
reading_phrase proofHolds (i : Verify.Input) (l : ReqLib) (e : Verify.Entry) : "{i}が{e}に求めた証明目標は、{l}のもとで実際に成り立つ" := e.ProofHolds i l
reading_phrase outcomeOf (i : Verify.Input) : "{i}の終わり方" := Verify.outcome i
reading_phrase exitCode (o : Cli.Outcome) : "{o}の終了コード" := Cli.exitCode o
reading_phrase exitsZero (i : Verify.Input) : "{i}は、終了コード 0（検証の成立）で終わる" := Cli.exitCode (Verify.outcome i) = 0

reading_phrase outcomeWith (i : Verify.Input) (L : ReqLib) : "名前で挙げた定数の定義を{L}としたときの、{i}の終わり方"
  note "製品の検証は、プロジェクトから読んだ定数の形から作った定義集で判定する（outcome）。定理では、定数の実際の定義を表す任意の定義集で述べる。" := Verify.outcomeWith i L
reading_phrase exitsZeroWith (i : Verify.Input) (L : ReqLib) : "名前で挙げた定数の定義を{L}としたとき、{i}は終了コード 0（検証の成立）で終わる" := Cli.exitCode (Verify.outcomeWith i L) = 0
reading_phrase inputModel (i : Verify.Input) : "{i}の形式モデル" note "今回の実行で変換した結果から作った形式モデル。" := i.model
reading_phrase inputImpl (i : Verify.Input) : "{i}の実装の識別"
  note "コンパイル済みの成果物、依存閉包、設定、意味論のダイジェストなどから決まる、検証した実装の識別。" := i.impl
reading_phrase modelOfTranslation (t : Translation) : "{t}から作る形式モデル"
  note "対象テーブル名、宣言された入力テーブル、変換が渡す依存閉包（テーブルと論理ビュー）からなる。" := Verify.modelOf t
reading_phrase entryGoal (e : Verify.Entry) : "{e}の目標の識別情報"
  note "証拠が対応する命題について、検証で求める証明目標の識別。種類、対象テーブル、実装の版、命題の文の識別値、前提（証明なら使う前提、反例なら命題に明示された前提のすべて）からなる。対応する命題が無ければ値なし。" := e.goal
reading_phrase entryWitnesses (e : Verify.Entry) (as : AssumptionSet) (d : Digest) :
    "{e}は反例の証拠ではなく、{as}が同時に成り立ちうることを示す識別値{d}の定理が、カーネルに受理され認められた公理だけに依ると記録されている"
  note "記録とは、検証プログラムが Lean のカーネルに問うて作った事実の表のこと。命題に明示された前提の並びか、証明が使う前提の並びについての定理。" := e.witnesses as d = true
reading_phrase modelTree (m : Verify.Model) : "{m}の木"
  note "モデルの対象の名前、入力テーブルの宣言、依存閉包のノードとクエリのすべてを、数・文字列・並びだけで書いたもの。検査のプログラムが Lean のカーネルに問うときに使う。" := m.toTree
reading_phrase certPostWords (T : Verify.Tree) (rd : ReqDef) (as : List AssumptionDef) :
    "木が{T}に等しいどのモデルについても（ほかで名前の付いたものと同じとは限らぬ）、前提{as}のもとで{rd}についての事後条件の証明目標が成り立つ"
  note "検査のプログラムがカーネルに問う形の命題。木が同じモデルは 1 つしかないので、モデルの木について述べれば、そのモデルの事後条件の証明目標と同じである。" := Verify.certPost T rd as
reading_phrase certSuccessWords (T : Verify.Tree) (rd : ReqDef) (as : List AssumptionDef) :
    "木が{T}に等しいどのモデルについても（ほかで名前の付いたものと同じとは限らぬ）、前提{as}のもとで{rd}についての成功の保証の証明目標が成り立つ" := Verify.certSuccess T rd as
reading_phrase certRunWords (T : Verify.Tree) (as : List AssumptionDef) :
    "木が{T}に等しいどのモデルについても（ほかで名前の付いたものと同じとは限らぬ）、前提{as}のもとで正常実行の証明目標が成り立つ" := Verify.certRun T as
reading_phrase certSatWords (T : Verify.Tree) (as : List AssumptionDef) :
    "木が{T}に等しいどのモデルについても（ほかで名前の付いたものと同じとは限らぬ）、その入力テーブルの宣言と前提{as}を同時に満たす入力がある" := Verify.certSat T as

/-! ## Work packages for external AI -/

open Assist in
reading_noun checkers : "検査プログラムの一式" := Checkers
open Assist in
reading_noun toolContext : "ツールの実行環境" note "実行中のツールが知っている情報。版、意味論の識別値、使ってよい定義の一覧、定義の本文など。" := Context
open Assist in
reading_phrase contextLibrary (c : Context) : "{c}の利用可能な定義一覧" := c.library
open Assist in
reading_noun work : "作業" := Work
open Assist in
reading_phrase workFormalize (t : String) : "{t}の要件を新しく作成する作業" := Work.formalize t
open Assist in
reading_noun workPackage : "作業パッケージ" note "外部の AI に 1 つの作業を渡すための情報のまとまり。" := Package
open Assist in
reading_phrase makePackage (c : Checkers) (x : Context) (w : Work) : "{c}と{x}を使い、{w}のために生成する作業パッケージ" := package c x w
open Assist in
reading_alias generatedPackage (c : Checkers) (x : Context) (w : Work) : "生成された作業パッケージ" := package c x w
open Assist in
reading_phrase packageTarget (p : Package) : "{p}の対象テーブル名" := p.target
open Assist in
reading_phrase packageCurrent (p : Package) : "{p}の現行の要件（使わぬ作業では値なし）" := p.current
open Assist in
reading_phrase packageDefinitions (p : Package) : "{p}の参照用定義一覧" := p.definitions
open Assist in
reading_phrase packageStatements (p : Package) : "{p}の命題・前提一覧" := p.statements
open Assist in
reading_phrase packageGoals (p : Package) : "{p}の証明目標一覧" := p.goals
open Assist in
reading_phrase packageUndetermined (p : Package) : "{p}の依存関係未確定の項目一覧"
  note "依存する定義を突き止められなかった命題と前提の一覧。「依存なし」ではなく「未確定」として報告するためのもの。" := p.undetermined
open Assist in
reading_phrase packageTargetSet (p : Package) (t : String) : "{p}の対象テーブル名には、{t}が設定されている" := p.target = some t
open Assist in
reading_phrase packageNoCurrent (p : Package) : "{p}には、既存の要件が設定されていない" := p.current = none
open Assist in
reading_phrase materialsOf (c : Context) (ds : List Digest) : "{ds}のそれぞれに、{c}から引いた本文を添えた一覧"
  note "本文が手に入らない定義も一覧から落とさず、本文なしとして残す。一覧が空のこともある。" := materials c ds

/-! ## The abstract model of a verification (requests, evidence, verdicts) -/

reading_noun verificationRequest : "検証の依頼"
  note "対象テーブル、仕様の識別情報、実装の識別情報、依存閉包のノード名の並び、命題ごとの証拠をまとめたもの。" := Flowtract.Request
reading_phrase requestTarget (r : Flowtract.Request) : "{r}の対象テーブル名" := r.target
reading_phrase requestSpec (r : Flowtract.Request) : "{r}の仕様の識別情報" := r.spec
reading_phrase requestImpl (r : Flowtract.Request) : "{r}の実装の識別情報" := r.impl
reading_phrase requestEvidence (r : Flowtract.Request) : "{r}の証拠一覧" := r.evidence
reading_phrase requestOrder (r : Flowtract.Request) : "{r}の依存閉包のノード名の並び"
  note "対象テーブルが依存するノードの名前を、依存の順に並べたもの。" := r.closureOrder
reading_noun digestWord : "識別値"
  note "内容から計算する識別子（ダイジェスト）。SQL、命題の文、前提の定義、証拠などを、その内容で特定する。" := Digest
reading_noun implIdentity : "実装の識別情報"
  note "検証にかける実装の版の内容と、使ったツールの版。" := ImplIdentity
reading_noun versionIdentity : "実装の版"
  note "ソースの版、コンパイル済み成果物、依存閉包、実行設定、意味論の識別値。ツールの版は含まない。" := VersionIdentity
reading_phrase implVersion (i : ImplIdentity) : "{i}が指す実装の版" := i.version
reading_phrase propKey (p : PropSpec) : "{p}の要件IDと種別" := p.key
reading_noun proofEvidence : "証拠"
  note "命題 1 件に対する証拠。どの命題のものか、出どころ、証明したと申告する目標、提出物（証明・反例・時間切れなど）。" := ProofEvidence
reading_phrase evidenceKey (e : ProofEvidence) : "{e}が対象とする要件IDと種別" := e.key
reading_phrase evidenceArtifact (e : ProofEvidence) : "{e}の提出物" := e.artifact
reading_phrase checkersSound (E : Elab) (c : Checkers) : "{c}の答えは、{E}のもとで正しい"
  note "検査器が「証明を受理」「反例を受理」などと答えたなら、実際にそのとおりであること。検証の外への信頼の条件をまとめたもの。" := CheckersSound E c
reading_phrase verifySound (c : Checkers) (g : Flowtract.Request → Bool) : "{g}が受け入れる依頼では、{c}のもとで検証の成立の条件が満たされる"
  note "依頼ごとに真偽を返す判定が健全であること。" := VerifySound c g
reading_noun elabWord : "SQL の解釈環境"
  note "関数の登録簿と実行文脈、コンパイル済みの定義の解決、明示された要件ライブラリの組。" := Elab
reading_noun sqlQuery : "SQL クエリ"
  note "`SELECT 式の並び FROM テーブル WHERE 条件` の形のクエリ。" := Query
reading_noun sqlExpr : "SQL の式"
  note "名前解決を終えた式。列の参照、定数、関数（演算子や AND・OR を含む）の呼び出しのいずれか。" := Sql.Expr
reading_noun sqlEnv : "SQL の評価環境"
  note "関数の登録簿と、実行時の文脈（現在時刻、タイムゾーンなど）の組。" := Env
reading_noun registryWord : "関数登録簿"
  note "製品が意味を知っている関数・演算子の定義の一覧。" := Registry
reading_phrase envRegistry (e : Env) : "{e}が使う関数登録簿" := e.reg
reading_phrase registryConsistent (g : Registry) : "{g}は整合している"
  note "関数の名前に重複が無く、どの関数の定義も、結果の型や NULL・エラーの扱いの宣言どおりであること。" := g.Consistent
reading_phrase nodeIncremental {α : Type} (n : NodeProgram α) : "{n}の増分実行の宣言" := n.incremental
reading_noun dependencyGraph : "依存グラフ" := Dependency.Graph
reading_phrase queryMeaning (env : Env) (q : Query) : "{env}のもとでの{q}の意味"
  note "入力データベースごとに、許される実行結果（成功して得られるテーブル、または失敗）を定める。" := srcSem env q
reading_phrase evidenceVerdictWords (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (e : ProofEvidence) :
    "{s}と{v}から{p}について生成した証明目標に対して、{c}で{e}を検査した判定" := evidenceVerdict c s v p e
reading_phrase rowResultWords (c : Checkers) (r : Flowtract.Request) (p : PropSpec) : "{c}で検査した{r}の、{p}の結果" := rowResult c r p
reading_phrase reportOf (c : Checkers) (r : Flowtract.Request) : "{c}で{r}を検証した報告書" := mkReport c r
reading_phrase verifyHolds (c : Checkers) (r : Flowtract.Request) : "{c}による{r}の検証は成立する"
  note "基準の定義 `verify` が真を返すこと。" := verify c r = true
reading_phrase verifyValue (c : Checkers) (r : Flowtract.Request) : "{c}による{r}の検証の成否（真偽値）" := verify c r
reading_phrase goalOf (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (used : AssumptionSet) :
    "{s}、{v}、{p}、前提{used}から生成した証明目標" := genGoal s v p used
reading_phrase closureStatusOf (c : Checkers) (v : VersionIdentity) : "{c}で調べた{v}の依存閉包の状態" := closureStatus c v
reading_noun closureSupported : "対応範囲内の状態"
  note "依存閉包の全ノードが解決でき、更新方式に意味が定められており、変換でき、型が合っている状態。" := ClosureStatus.supported
reading_noun verdictProved : "証明済みの判定" := Verdict.proved
reading_noun verdictRefuted : "反証の判定" := Verdict.refuted
reading_noun resultProved : "証明済みの結果" := Result.proved
reading_noun resultNotProved : "未証明の結果" := Result.notProved
reading_phrase precheckOf (c : Checkers) (r : Flowtract.Request) (p : PropSpec) : "{c}で調べた、{r}の{p}の検査を形式化された意味論の中で行えない理由"
  note "行えるときは「値なし」。" := propositionPrecheck c r p
reading_phrase goalClaim (E : Elab) (g : Goal) : "{g}が{E}のもとで主張することが成り立つ" := g.denote E
reading_noun invocation : "コマンドの呼び出し"
  note "確認を通った呼び出し。どの操作かと、指定されたオプションと値の並び。" := Cli.Invocation

reading_phrase semanticsOf (I S : Type) : "{I}から{S}への実行の意味"
  note "入力ごとに、どの結果が許されるかを定める関係。1 つの入力に複数の結果が許されることがある。" := Semantics I S
reading_phrase nodeProgramOf (α : Type) : "ノードの定義（クエリの型は{α}）"
  note "テーブルを作るクエリと、増分更新のノードなら増分実行の宣言。" := NodeProgram α
reading_phrase incrementalOf (α : Type) : "増分実行の宣言（クエリの型は{α}）"
  note "増分クエリ、更新方式、全件更新のクエリと、全件更新を許すかどうか。" := Incremental α
reading_phrase nodeMeaning {α : Type} (sem : α → Semantics Database Table) (n : String) (P : NodeProgram α) :
    "{sem}でクエリを解釈したときの、名前{n}のノード{P}の実行の意味"
  note "増分更新のノードでは、許されるどの実行（増分実行と、許されるなら全件更新）の結果も許される。" := nodeSem sem n P
reading_phrase queryMeaningIn (env : Env) : "{env}のもとでの SQL クエリの意味" := srcSem env
reading_phrase reportExitClass (x : Report) : "{x}の終了の大分類" := x.exitClass
reading_noun adapterJson : "JSON の値" := Adapter.Json
reading_noun nodeDefinition : "ノードのコンパイル済みの定義"
  note "ノードの種別、作成のクエリのコンパイル済み SQL、増分更新のノードならその宣言、意味を定めていない宣言された機能の一覧。" := Adapter.Definition
reading_noun adapterExtraction : "コンパイル結果から読み取ったもの"
  note "どのフレームワークか、コンパイル結果を書いたツールの名前と版、検証の対象になる内容。" := Adapter.Extraction
reading_noun adapterContent : "読み取った検証対象の内容" note "ノードの一覧と、宣言されたソースの名前の一覧。" := Adapter.Content
reading_phrase contentNodes (c : Adapter.Content) : "{c}のノード一覧" := c.nodes
reading_noun counterexampleData : "反例のデータ"
  note "宣言された外部入力テーブルそれぞれの内容、提示する実行の結果、作成者の覚え書き。" := Verify.Counterexample
reading_noun columnTypes : "列の型の並び" note "テーブルの各列の型を、位置の順に並べたもの（列名は持たない）。" := Sql.Schema
reading_noun signatureWord : "解決済みのシグネチャ" note "1 つの関数呼び出しについて決まった、引数の型の並びと結果の型。" := Sql.Signature
reading_noun grantWord : "許可の根拠" note "一回のコマンド実行に与えられる許可の根拠。コマンドの呼び出し内容だけからなる。" := Effects.Grant
reading_phrase specDigestOf (s : SpecIdentity) : "{s}の仕様の本文の識別値" := s.specDigest
reading_phrase evidenceGoal (e : ProofEvidence) : "{e}が証明したと申告する証明目標" := e.goal
reading_phrase invocationOperation (v : Cli.Invocation) : "{v}の選んだ操作" := v.operation

/-! ## Names of variables -/

reading_names Flowtract.Assist.formalize_package : target => "指定された対象テーブル名"
reading_names Flowtract.Verify.verified_run : U => "対象外の列の値の型", sha => "ハッシュ関数", toFile => "ファイル出力の指定",
  user => "使用する前提", as => "使用する前提の定義一覧", a => "前提の参照", "a#2" => "個々の前提", db => "入力データベース",
  "t#2" => "出力テーブル", "t#3" => "出力テーブル", "t#4" => "出力テーブル"

reading_names Flowtract.Verify.established_goals : user => "使用する前提", as => "使用する前提の定義一覧", a => "前提の参照"
reading_names Flowtract.Verify.postGoal_run : U => "対象外の列の値の型", sha => "ハッシュ関数", toFile => "ファイル出力の指定",
  as => "前提の定義一覧", a => "個々の前提", db => "入力データベース"
reading_names Flowtract.Verify.successGoal_run : U => "対象外の列の値の型", sha => "ハッシュ関数", toFile => "ファイル出力の指定",
  as => "前提の定義一覧", a => "個々の前提", db => "入力データベース"
reading_names Flowtract.Verify.established_accepted : used => "使用する前提", a => "前提の参照"
reading_names Flowtract.Verify.certPost_iff : as => "前提の定義一覧"
reading_names Flowtract.Verify.certSuccess_iff : as => "前提の定義一覧"
reading_names Flowtract.Verify.certRun_iff : as => "前提の定義一覧"
reading_names Flowtract.Verify.certSat_iff : as => "前提の定義一覧"

end Flowtract.Words
