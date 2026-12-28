import Flowtract.Words.Assess
import Flowtract.Words.Provision
import Flowtract.Words.Core
import Flowtract.Help

/-! # Flowtract.Words.Help — words for the overview of a diagnosis, the help and the steps to a diagnosis

Written after reading the definitions of `Flowtract.Assess.Overview`, `Flowtract.Help` and
`Flowtract.Applicability`; at the end, words for the theorems that read a closure node by node. -/

namespace Flowtract.Words
open Flowtract

/-! ## The overview of a diagnosis -/

section
open _root_.Flowtract.Assess

reading_noun ovStanding : "位置づけ" note "冒頭の件数のために、テーブルごとに 1 つに決めるもの。範囲内、契約があれば範囲内、情報が足りない、判定できない、範囲外、欠陥、の 6 つ。" := Standing
reading_noun ovStandingAll : "位置づけの一覧" := Standing.all
reading_noun ovWithin : "範囲内という位置づけ" := Standing.within
reading_noun ovOutside : "範囲外という位置づけ" := Standing.outside
reading_noun ovDefective : "欠陥があり判定しないという位置づけ" := Standing.defective
reading_noun ovUndetermined : "判定できないという位置づけ" := Standing.undetermined
reading_noun ovNeeds : "契約を宣言すれば範囲内という位置づけ" := Standing.needsDefinition
reading_noun ovMissingInformation : "情報が足りないという位置づけ" := Standing.missingInformation
reading_phrase ovStandingOf (cs : List Class) (l u : Bool) :
    "区分{cs}と、渡せば済む情報が足りないか（{l}）と、ほかに判定できないことがあるか（{u}）から決まる位置づけ" := standing cs l u
reading_phrase ovTargetUndecided (t : TargetReport) : "{t}に、ほかの妨げの結果ではない、判定できない妨げがあるかどうか" := t.undecided
reading_phrase ovObstacleFollows (o : Obstacle) : "{o}が、別に挙がっている妨げの結果にすぎないかどうか" := o.follows
reading_phrase ovTargetStanding (t : TargetReport) : "{t}の位置づけ" := t.standing
reading_phrase ovTargetLacks (t : TargetReport) : "{t}に、渡せば済む情報が足りないかどうか" := t.lacks
reading_phrase ovFeatureLacks (f : Feature) : "{f}が、渡せば済む情報の不足かどうか" := f.lacks
reading_phrase ovWithinUnderContract (ts : List TargetReport) : "{ts}のうち、範囲内で、外部契約に頼る対象の一覧" := withinUnderContract ts
reading_noun ovContractNeed : "契約の候補"
  note "外部契約を宣言すれば除けるはずの妨げ 1 つと、契約の案を作るために分かっていること。" := ContractNeed
reading_phrase ovNeedNode (x : ContractNeed) : "{x}のノードの名前" := x.node
reading_phrase ovNeedObstacle (x : ContractNeed) : "{x}の妨げ" := x.obstacle
reading_phrase ovContractsNeeded (r : _root_.Flowtract.Assess.Result) : "{r}の、契約の候補の一覧" := contractsNeeded r
reading_phrase ovNeedLines (x : ContractNeed) : "{x}について書く行" := needLines x
reading_noun ovNeedJson : "契約の候補の JSON を作る関数" := needJson
reading_phrase ovFeatureFunction (w : Word functionNames) : "関数{w}という機能" := Feature.function w
reading_phrase ovCount (ts : List TargetReport) (s : Standing) : "{ts}のうち、位置づけが{s}であるものの数" := standingCount ts s
reading_phrase ovCountFn (ts : List TargetReport) : "位置づけごとに、{ts}の中の件数を求める関数" := standingCount ts
reading_noun ovUnsupported : "未対応の機能という区分" := Class.unsupported
reading_noun ovDefectiveInput : "成果物の欠陥という区分" := Class.defectiveInput
reading_noun ovAdditional : "追加の定義が必要という区分" := Class.additionalDefinition
reading_phrase ovFeatureMatter (m : Matter) : "妨げの種類{m}" := Feature.matter m
reading_phrase ovObstacleFeature (o : Obstacle) : "{o}が何についてのものか" := o.feature
reading_noun ovDefectiveDependency : "依存先に欠陥があること" := Matter.defectiveDependency
reading_noun ovMissingCompileResult : "dbt のコンパイル結果が足りないこと" := Matter.missingCompileResult
reading_noun ovUnknownTable : "宣言されていないテーブルを読むこと" := Matter.unknownTable
reading_noun ovNextStep : "次にできること" := NextStep
reading_phrase ovRepair (ns : List String) : "欠陥のあるノード{ns}を直すこと" := NextStep.repair ns
reading_phrase ovCorrectDeclaration (ns : List String) : "操作{ns}が作るテーブルの宣言を直すこと" := NextStep.correctDeclaration ns
reading_phrase ovCompileResults (ns : List String) : "{ns}のために、足りないコンパイル結果を渡すこと" := NextStep.compileResults ns
reading_phrase ovMetadata (ts : List String) : "外部の入力テーブル{ts}の列の情報を渡すこと" := NextStep.metadata ts
reading_phrase ovDeclareMade (ts : List String) : "プロジェクトの操作が作るテーブル{ts}の列を、作る文から宣言すること" := NextStep.declareMade ts
reading_phrase ovDeclareSource (ns : List String) : "{ns}が読むか書く、宣言の無いテーブルについて確かめること" := NextStep.declareSource ns
reading_phrase ovContract (ns : List String) : "{ns}が呼び出す処理について、契約を宣言すること" := NextStep.contract ns
reading_phrase ovReport (ns : List String) : "{ns}が使う、未対応の機能を報告すること" := NextStep.unsupported ns
reading_phrase ovExamine (ts : List String) : "解析できなかったか全体を調べられなかった{ts}について、妨げの文を読むこと" := NextStep.examine ts
reading_phrase ovToReport {sha : ByteArray → String} (b : Base sha) (r : _root_.Flowtract.Assess.Result) : "{b}と{r}の中で、未対応の機能を報告するとよいノードの一覧" := toReport b r
reading_phrase ovFormalize (ts : List String) : "{ts}の要件を書き始めること" := NextStep.formalize ts
reading_phrase ovStepNames (x : NextStep) : "{x}が挙げる名前の一覧" := x.names
reading_phrase ovNodesWhere (r : _root_.Flowtract.Assess.Result) (p : Obstacle → Bool) : "{r}の中で、条件{p}に当てはまる妨げを持つノードの一覧" := nodesWhere r p
reading_phrase ovSwitchedOff (f : Feature) : "{f}が、ノードを止めてある設定かどうか" := f.switchedOff
reading_phrase ovReportable (o : Obstacle) : "{o}が、未対応の機能として報告するとよいものかどうか" := o.reportable
reading_phrase ovNextSteps {sha : ByteArray → String} (b : Base sha) (r : _root_.Flowtract.Assess.Result) : "{b}と{r}から決まる、次にできることの一覧" := nextSteps b r
reading_phrase ovWithoutSchema {sha : ByteArray → String} (b : Base sha) (r : _root_.Flowtract.Assess.Result) :
    "{b}と{r}で、スキーマが要るのに分からない外部の入力テーブルの一覧" := withoutSchema b r
reading_phrase ovMakes (r : _root_.Flowtract.Assess.Result) (s : String) : "{r}の中の操作が、自分のテーブルのほかに{s}を作るかどうか" := r.makes s
reading_phrase ovToFetch {sha : ByteArray → String} (b : Base sha) (r : _root_.Flowtract.Assess.Result) :
    "{b}と{r}で、スキーマが要るのに分からず、プロジェクトの操作が作るのでもない外部の入力テーブルの一覧" := toFetch b r
reading_phrase ovBeyondContract (n : NodeReport) : "{n}に、契約では除けない妨げがあるかどうか" := n.beyondContract
reading_phrase ovExternalInputs {sha : ByteArray → String} (b : Base sha) : "{b}の、外部の入力テーブルの一覧" := externalInputs b
reading_phrase ovSetOf (xs : List String) : "{xs}の集まり" := Lookup.setOf xs
reading_phrase ovReads (r : NodeReport) : "{r}のクエリが読むテーブルの一覧" := r.reads
reading_phrase ovUnread (r : NodeReport) : "{r}の、宣言だけされてクエリが読まない依存先の一覧" := r.unread
reading_phrase ovSchemas (p : Project) : "{p}の、分かっているスキーマの表" := p.schemas

/-! ## The document of a diagnosis -/

reading_phrase ovJson {sha : ByteArray → String} (b : Base sha) (r : _root_.Flowtract.Assess.Result) : "{b}と{r}から作る、診断の JSON" := json b r
reading_phrase ovOverviewJson (ts : List TargetReport) : "{ts}の位置づけごとの件数の JSON" := overviewJson ts
reading_noun ovNextJson : "次にできること 1 つの JSON を作る関数" := nextJson
reading_noun ovNodeJson : "ノードの診断の JSON を作る関数" := nodeJson
reading_noun ovTargetJson : "対象の診断の JSON を作る関数" := targetJson
reading_phrase ovReadTables (r : _root_.Flowtract.Assess.Result) : "{r}で、クエリの入力テーブルの集まり" := readTables r
reading_phrase ovContractedInputs {sha : ByteArray → String} (b : Base sha) (r : _root_.Flowtract.Assess.Result) :
    "{b}と{r}で、契約が名前を挙げるモデルとルーチンの一覧" := contractedInputs b r
reading_phrase ovSchemaState {sha : ByteArray → String} (b : Base sha) (cs ms : List String) (s : String) :
    "{b}で、{s}のスキーマがどこから来たかを述べる語（契約の対象名は{cs}、SQL がモデルとして挙げる名前は{ms}）" := schemaState b cs ms s
reading_phrase ovSchemaUse {sha : ByteArray → String} (b : Base sha) : "{b}で、渡されたスキーマの情報をどう使ったか" := b.schemaUse
reading_phrase ovRefused (u : SchemaUse) : "{u}のうち、使えなかった項目とその理由" := u.refused
reading_phrase ovUnrelated (u : SchemaUse) : "{u}のうち、ノードでも宣言された入力でもないテーブルの一覧" := u.unrelated
reading_phrase ovCollationUnknown {sha : ByteArray → String} (b : Base sha) :
    "{b}で、文字の照合順序がメタデータからは分からないテーブルの一覧" := collationUnknown b
reading_phrase ovDefectsNote {sha : ByteArray → String} (b : Base sha) : "{b}の、欠陥についての注記" := defectsNote b
reading_noun ovNotes : "どの診断にも付く注記" := notes
reading_noun ovDelivered : "診断が届いたことを述べる文" := deliveredMessage
reading_noun ovFormat : "診断の JSON の形式の名前" := Assess.format
reading_phrase ovFramework (f : Cli.Framework) : "フレームワーク{f}を表す語" := frameworkName f
reading_phrase ovMetadataQuery (ts : List String) : "{ts}の列の情報を求める問い合わせの行" note "表示するだけで、Flowtract は実行しない。" := metadataQuery ts
reading_phrase ovOneLine (s : String) : "改行を記号に置き換えて 1 行にした{s}" := oneLine s
reading_phrase ovConfirm (w : Adapter.Warning) : "{w}について確かめること" := w.confirm
reading_noun ovVerificationState : "検証を行っていないことを示す語" := Adapter.verificationState
reading_phrase ovIntercalate (s : String) (xs : List String) : "{xs}を、間に{s}をはさんでつないだ文字列" := String.intercalate s xs
end

reading_names Flowtract.Assess.standing : cs => "区分の一覧", lacks => "情報不足の有無", undecided => "判定不能の有無"
reading_names Flowtract.Assess.withinUnderContract : ts => "対象の一覧"
reading_names Flowtract.Assess.mem_withinUnderContract : ts => "対象の一覧"
reading_names Flowtract.Assess.contract_need_shown : sha => "識別値の計算", l => "行", fields => "JSONの項目"
reading_names Flowtract.Assess.standingCount : ts => "対象の一覧"
reading_names Flowtract.Assess.standingCount_total : ts => "対象の一覧"
reading_names Flowtract.Assess.withoutSchema : sha => "識別値の計算", nodes => "テスト以外のノードの診断", needed => "要るテーブルの集まり", named => "クエリの入力テーブルの集まり"
reading_names Flowtract.Assess.nextSteps : sha => "識別値の計算", matter => "種類の判定", ms => "種類の一覧", unsupported => "未対応のノード"
reading_names Flowtract.Assess.missing_schema_asked : sha => "識別値の計算", ts => "手順のテーブル"
reading_names Flowtract.Assess.beyondContract_counted : t => "対象の診断", n => "ノードの診断"
reading_names Flowtract.Assess.missing_schema_shown : sha => "識別値の計算", fields => "JSONの項目"
reading_names Flowtract.Assess.json : sha => "識別値の計算", read => "読まれるテーブル", contracted => "契約の対象名"

/-! ## The help and the steps to a diagnosis -/

section
open _root_.Flowtract.Applicability

reading_noun apPermission : "許しの要る行為" note "利用者に尋ねてからでなければ、外部の AI が行ってはならない行為。" := Permission
reading_noun apChangeProject : "プロジェクトを変えること" := Permission.changeProject
reading_noun apWriteInProject : "プロジェクトの中に、取得や生成したファイルを書くこと" := Permission.writeInProject
reading_noun apFetchPackages : "他者のパッケージを取得するか動かすこと" := Permission.fetchPackages
reading_noun apRunPipeline : "パイプラインや、書き込む文を実行すること" := Permission.runPipeline
reading_noun apConnect : "利用者のアカウントで接続すること" := Permission.connect
reading_noun apReadRows : "実際のテーブルの行を読むこと" := Permission.readRows
reading_noun apCredentials : "認証情報を扱うこと" := Permission.credentials
reading_noun apSendOut : "SQL や診断などを外へ送ること" := Permission.sendOut
reading_noun apChangeSystem : "管理者の権限を使うか、システムの設定を変えること" := Permission.changeSystem
reading_phrase apPermissionText (p : Permission) : "{p}について述べる文" := p.text
reading_noun apStep : "診断までの手順" := Step
reading_noun apStepAll : "診断までの手順の一覧" := Step.all
reading_phrase apStepText (s : Step) : "手順{s}の内容を述べる文" := s.text
reading_noun apStepLines : "診断までの手順を、番号を付けて書いた行" := stepLines
end

section
open _root_.Flowtract.Help

reading_phrase hpText (w : Option String) : "語{w}についてのヘルプ" note "語が無ければ全体のヘルプ。知らない語なら値なし。" := Help.text w
reading_noun hpTable : "実行ファイルに組み込むヘルプの表" := Help.table
reading_noun hpWords : "ヘルプのある語の一覧" := Help.words
reading_phrase hpAbout (o : Cli.Operation) : "{o}の 1 行の説明" := about o
reading_phrase hpOption (x : Cli.Opt) : "{x}の、値の書き方と説明" := option x
reading_phrase hpOptionLine (x : Cli.Opt) : "{x}を説明する行" := optionLine x
reading_phrase hpUsage (o : Cli.Operation) : "{o}の使い方の行" := usageLine o
reading_noun hpAssess : "assess のヘルプにだけ書く行" := assessLines
reading_noun hpPermission : "許しの要る行為を挙げる行" := permissionLines
reading_phrase hpOperation (o : Cli.Operation) : "{o}のヘルプの行" := operationLines o
reading_noun hpOverview : "全体のヘルプの行" := overviewLines
reading_noun hpAids : "操作のほかのコマンドと、その説明の一覧" := SelfDescription.aids
reading_noun hpForms : "操作ごとの、一緒に使うオプションの説明" := SelfDescription.builtForms
reading_phrase hpExitText (k : ExitClass) : "終了の大分類{k}の意味を述べる文" := SelfDescription.exitClassText k
reading_noun hpOperations : "操作の一覧" := Cli.Operation.all
reading_noun hpDocsSite : "操作 docs-site" := Cli.Operation.docsSite
reading_phrase hpRequired (o : Cli.Operation) : "{o}に必ず要るオプションの一覧" := o.required
reading_phrase hpOptional (o : Cli.Operation) : "{o}で省けるオプションの一覧" := o.optional
reading_noun hpExitClasses : "終了の大分類の一覧" := Cli.exitClasses
reading_phrase hpFind (w : String) : "名前が{w}である操作（無ければ値なし）" := Cli.findOperation w
end

reading_names Flowtract.Help.text : word => "語", join => "行の連結", ls => "行の一覧"
reading_names Flowtract.Help.operationLines : ls => "その操作の説明の一覧"

/-! ## `setup` -/

reading_noun pvUnsupported : "対応しない計算機であること" := Provision.Failure.unsupported
reading_noun pvArchiveUnreadable : "渡された書庫が読めないこと" := Provision.Failure.archiveUnreadable
reading_noun pvArchiveWrong : "渡された書庫の内容が違うこと" := Provision.Failure.archiveWrong

/-! ## A closure node by node, the runs of a goal -/

reading_noun witnessEmpty : "空の入力テーブルで両立することだけが示されていること" := Verify.WitnessRows.empty
reading_names Flowtract.Verify.runGoal_total : all => "契約の一覧", as => "前提の一覧"
reading_names Flowtract.Verify.satShown_total : all => "契約の一覧"
reading_names Flowtract.Dependency.unread_dependency_accepted : root => "対象の名前"

end Flowtract.Words
