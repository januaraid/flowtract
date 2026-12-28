import Flowtract.Words.EngineMore
import Flowtract.Traceability.Open
import Flowtract.Translate.Refusal

/-! # Flowtract.Words.Run — words for the runs of `verify` and `check`, and for the lists of the printed report -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.Pipeline

/-! ## The check of a draft and of proofs -/

reading_phrase vrDraftProblems (cs : List Spec.ConstInfo) (d : Digest) (s : Spec.System) (t : Option String) :
    "製品の下書き検査が挙げる{s}の問題（定数の一覧{cs}、識別値{d}、指定した対象{t}）" := Verify.draftProblems cs d s t
reading_phrase vrDraftOutcome (cs : List Spec.ConstInfo) (d : Digest) (s : Spec.System) (t : Option String) :
    "製品の下書き検査の{s}についての結果（定数の一覧{cs}、識別値{d}、指定した対象{t}）" := Verify.draftOutcome cs d s t
reading_phrase vrProofOutcome (i : Verify.Input) : "{i}の証拠を検査した結果" := Verify.proofOutcome i
reading_phrase vrSystemProblems (cs : List Spec.ConstInfo) (s : Spec.System) : "{s}の書き方の問題の一覧（定数の一覧{cs}に照らす）"
  note "対象や識別子が空、識別子の重なり、正常実行のための識別子の使用、名前で挙げた定数の問題。" := s.problems cs
reading_phrase vrEvidenceProblems (cs : List Spec.ConstInfo) (s : Spec.System) (es : List Spec.Evidence) :
    "証拠の一覧{es}の書き方の問題の一覧（要件体系{s}と定数の一覧{cs}に照らす）" := Spec.evidenceProblems cs s es

reading_phrase vrSystemFor (t : String) (ss : List Spec.System) (c : String) : "定数{c}が挙げる要件体系の一覧{ss}から、対象{t}のものを選んだ結果" := Verify.systemFor t ss c
reading_phrase vrInputUsable (c : Checkers) (r : Request) : "{c}が{r}の入力を使えると認めるかの判定"
  note "仕様が整っている、対象の一致、読み取りとの一致、証拠の来歴、証拠と命題の対応、実装の識別。" := inputUsable c r
reading_phrase vrRangeSupported (c : Checkers) (r : Request) : "{r}の処理が{c}の対応範囲に収まるかの判定"
  note "実行設定と依存閉包の条件。" := rangeSupported c r

/-! ## Results from another origin -/

reading_phrase vrSameContent (t t' : Translate.Delivered) : "変換の結果{t}と{t'}の内容（対象、ノード、入力テーブルのスキーマ、契約）が同じである" := Verify.SameContent t t'
reading_phrase vrInputFrom (i : Verify.Input) (t : Translate.Delivered) (rv : Digest) : "{i}の変換の結果を{t}に、ソースの版を{rv}に置き換えた入力" := i.from t rv
reading_phrase vrDbtWithVersion (c : Adapter.Dbt.Compiled) (v : String) : "dbt のコンパイル結果{c}の、マニフェストの dbt の版の値だけを{v}に置き換えたもの" := c.withVersion v
reading_noun vrRenderJson : "JSON の文字への書き出し（定義どおりのもの）" := @Translate.renderJson
reading_noun vrRenderFast : "JSON の文字への書き出し（実行される高速なもの）" := @Translate.renderFast
reading_noun vrFeeds : "改行の変換（定義どおりのもの）" := @Verify.Saved.feeds
reading_noun vrFeedsFast : "改行の変換（実行される高速なもの）" := @Verify.Saved.feedsFast

/-! ## The rows of the printed report -/

reading_phrase vrObligationJson (i : Verify.Input) (row : ObligationRow) : "{i}の JSON の報告に書かれる、命題の行{row}" := Verify.obligationJson i row
reading_phrase vrNormalExecutionJson (i : Verify.Input) (row : ObligationRow) : "{i}の JSON の報告に、正常実行の行として書かれる{row}" := Verify.normalExecutionJson i row
reading_phrase vrEntryJson (i : Verify.Input) (en : Verify.Entry) : "{i}の JSON の報告に書かれる、{en}" := Verify.entryJson i en
reading_phrase vrTheoremFactJson (f : Verify.TheoremFact) : "JSON の報告に書かれる、{f}" := Verify.theoremFactJson f

/-! ## A run -/

reading_phrase vrInputConsts (i : Verify.Input) : "{i}で読み取った定数の一覧" := i.consts
reading_phrase vrInputEvidence (i : Verify.Input) : "{i}の証拠の一覧" := i.evidence
reading_phrase vrInputFacts (i : Verify.Input) : "{i}の確認事実の一覧" := i.facts
reading_phrase vrInputPremises (i : Verify.Input) : "{i}の実行が自分で置く前提の一覧" := i.premises
reading_phrase vrInputTranslation (i : Verify.Input) : "{i}の、SQL の変換の結果" := i.translation
reading_phrase vrInputAdd (i : Verify.Input) (e : Spec.Evidence) (f : Option Verify.EvidenceFact) :
    "{i}に証拠{e}（確かめた事実は{f}）を足した入力" := i.add e f

reading_phrase vrRequest (i : Verify.Input) : "{i}から作る検証の依頼" := Verify.request i
reading_phrase vrFault (i : Verify.Input) : "{i}について、報告の前に検証を終わらせる事情"
  note "検査の失敗、カーネルが確かめなかったデータ、使えない入力。そのような事情が無ければ値なし。" := Verify.fault i
reading_phrase vrCheckFailure (i : Verify.Input) : "{i}の検査で、検査そのものが失敗した理由"
  note "失敗が無ければ値なし。" := Verify.checkFailure i
reading_phrase vrExpected (s : Spec.System) (e : Spec.Evidence) : "{s}について、証拠{e}の定理に求める形"
  note "証明の定理、充足可能性の定理に求める型の組。証拠が指す命題が無ければ値なし。" := Verify.expected s e
reading_phrase vrWitnessHolds (i : Verify.Input) (L : Verify.Project) (en : Verify.Entry) :
    "{i}の{en}の充足可能性の定理について、{L}のもとで、カーネルの答えは正しい"
  note "受理された定理について、問うた充足可能性の目標が成り立つこと。" := en.WitnessHolds i L
reading_phrase vrEntryGoal (e : Verify.Entry) : "{e}に割り当てた証明目標"
  note "証拠が指す命題について、今回の実行で生成した目標。指す命題が無ければ値なし。" := e.goal
reading_phrase vrEntryDigest (e : Verify.Entry) : "{e}の証明の定理の識別値" := e.proofDigest
reading_phrase vrFactAxioms (f : Verify.TheoremFact) : "{f}に記録された、依存する公理の一覧（作れなかったときは値なし）" := f.axioms
reading_phrase vrFactDigest (f : Verify.TheoremFact) : "{f}の定理の識別値" := f.digest

reading_phrase vrEntryAcceptedValue (e : Verify.Entry) : "{e}の証明が今回の証明目標の証明として受理されたかの記録" := e.proofAccepted
reading_noun vrAllowedAxioms : "許可する公理の一覧"
  note "propext、Classical.choice、Quot.sound の 3 つ。" := Verify.allowedAxioms
reading_phrase vrIdentity (cs : List Spec.ConstInfo) (d : Digest) (ps : AssumptionSet) (s : Spec.System) :
    "{s}を、検証が判定する形にした仕様（定数の一覧{cs}、識別値{d}、実行が加える前提{ps}）" := s.identity cs d ps
reading_phrase vrSystemUnformalized (s : Spec.System) : "要件体系{s}の、言葉だけの条件の名前の一覧" := s.unformalized
reading_phrase vrRequirementUnformalized (r : Spec.Requirement) : "要件{r}の、言葉だけの条件の名前の一覧" := r.unformalized
reading_phrase vrInputRevision (i : Verify.Input) : "{i}に添えた版の名札" := i.revision
reading_phrase vrInputArtifact (i : Verify.Input) : "{i}が読んだ成果物から求めた識別の文字列" := i.artifactId
reading_phrase vrInputClosure (i : Verify.Input) : "{i}のノードごとの識別値の一覧" := i.closure
reading_phrase vrInputConfig (i : Verify.Input) : "{i}の設定から求めた識別の文字列" := i.configId
reading_phrase vrInputProjectSemantics (i : Verify.Input) : "{i}のプロジェクト側の意味論ダイジェスト" := i.projectSemantics
reading_phrase vrInputToolVersions (i : Verify.Input) : "{i}で使ったツールの一覧" := i.toolVersions
reading_phrase vrNatJson (n : Nat) : "数{n}の JSON" := Translate.nat n

/-! ## The goals asked of the theorems -/

reading_phrase vrGoalPost (s : Lean.Name) (as : List Lean.Name) : "文{s}の、前提{as}のもとでの事後条件の目標" := Verify.GoalTerm.post s as
reading_phrase vrGoalSuccess (s : Lean.Name) (as : List Lean.Name) : "文{s}の、前提{as}のもとでの成功の目標" := Verify.GoalTerm.success s as
reading_phrase vrGoalRun (as : List Lean.Name) : "前提{as}のもとでの正常実行の目標" := Verify.GoalTerm.run as
reading_phrase vrGoalPostRefutes (s : Lean.Name) (as : List Lean.Name) (c : Lean.Name) :
    "データ{c}が、前提{as}のもとで文{s}の事後条件への反例であること" := Verify.GoalTerm.postRefutes s as c
reading_phrase vrGoalRunRefutes (as : List Lean.Name) (c : Lean.Name) :
    "データ{c}が、前提{as}のもとで正常実行への反例であること" := Verify.GoalTerm.runRefutes as c

/-! ## The printed report -/

reading_phrase vrConfirmed (i : Verify.Input) (r : Report) : "{i}の検証の報告{r}に並ぶ反例（命題の行と証拠の組）の一覧" := Verify.confirmedCounterexamples i r
reading_phrase vrConfirmedJson (i : Verify.Input) (row : ObligationRow) (en : Verify.Entry) :
    "{i}の報告に書く、命題の行{row}の反例{en}の JSON" := Verify.confirmedJson i row en
reading_phrase vrCounterexampleData (i : Verify.Input) (b : Bool) (cx : Verify.Counterexample) :
    "{i}の報告に書く、反例のデータ{cx}の JSON（確認の有無：{b}）" := Verify.counterexampleDataJson i b cx
reading_phrase vrRowsOnce (r : Report) : "{r}の前提の行から、重なりを除いた一覧" := Verify.rowsOnce r
reading_phrase vrUnformalizedConditions (s : Spec.System) : "報告に並べる、{s}の言葉だけの条件の一覧" := Verify.unformalizedConditions s
reading_noun vrUnformalizedCondition : "言葉だけの条件の記載" := Verify.UnformalizedCondition
reading_phrase vrUnformalizedConditionMk (l r t w : String) : "名前{l}、要件{r}、文{t}、形式化していない理由{w}からなる、報告に書く条件" := Verify.UnformalizedCondition.mk l r t w
reading_phrase vrFlatText (t : Describe.Text) : "説明の文{t}を 1 つにつないだ文" := Verify.flatText t
reading_phrase vrReportJson (i : Verify.Input) (g : Verify.Origin) (o : Cli.Outcome) : "{i}の検証が結果{o}で終わったときの JSON の報告（出どころ{g}）" := Verify.reportJson i g o
reading_phrase vrReasonJson (o : Cli.Outcome) (m : Bool) : "結果{o}の機械可読の理由（反例が Flowtract の読み取りの確認の失敗だけか：{m}）" := Verify.reasonJson o m
reading_phrase vrHeadline (t : String) (o : Cli.Outcome) (m : Bool) : "対象{t}の検証が結果{o}で終わったときの見出し（反例が Flowtract の読み取りの確認の失敗だけか：{m}）" := Verify.headline t o m
reading_phrase vrMisread (i : Verify.Input) (o : Cli.Outcome) : "{i}の検証の結果{o}で、正常実行への反例が Flowtract の読み取りの確認の失敗だけであること" := Verify.misread i o
reading_noun vrOrigin : "出どころの記録" := Verify.Origin

/-! ## The items both reports print -/

reading_noun vrItemKind : "報告項目の種別" := Verify.ItemKind
reading_noun vrReportItem : "報告の項目" := Verify.ReportItem
reading_phrase vrReportItems (i : Verify.Input) (r : Report) (k : Verify.ItemKind) : "{i}の検証の報告{r}に並べる、種別{k}の項目の一覧" := Verify.reportItems i r k
reading_phrase vrItemJson (i : Verify.Input) (x : Verify.ReportItem) : "{i}の報告の項目{x}を JSON の値にしたもの" := Verify.itemJson i x
reading_phrase vrItemLines (i : Verify.Input) (x : Verify.ReportItem) : "{i}の報告の項目{x}を文の行にしたもの" := Verify.itemLines i x
reading_phrase vrJsonItems (d : Adapter.Json) (k : Verify.ItemKind) : "JSON の報告{d}に書かれた、種別{k}の項目の並び"
  note "その項目を書く場所が見つかったときの値。" := Verify.jsonItems d k
reading_phrase vrReportLines (i : Verify.Input) (g : Verify.Origin) (o : Cli.Outcome) : "{i}の検証が結果{o}で終わったときの文の報告の行の並び（出どころ{g}）" := Verify.reportLines i g o
reading_phrase vrTextSections (i : Verify.Input) (r : Report) : "{i}の検証の報告{r}を書く、文の報告の節の並び" := Verify.textSections i r
reading_noun vrTextSection : "文の報告の節" := Verify.TextSection
reading_phrase vrSectionKinds (s : Verify.TextSection) : "{s}に書く種別の並び" := s.kinds
reading_phrase vrOneLine (s : String) : "{s}の改行と制御文字を、見える文字に直した 1 行" := Verify.oneLine s
reading_phrase vrResultWord (r : Result) : "文の報告で結果{r}を表す語" := Verify.resultWord r
reading_phrase vrResultName (r : Result) : "JSON の報告で結果{r}を表す名前" := Verify.resultName r
reading_phrase vrItemProposition (row : ObligationRow) : "作成者の命題の行{row}からなる項目" := Verify.ReportItem.proposition row
reading_phrase vrItemRun (row : ObligationRow) : "正常実行の行{row}からなる項目" := Verify.ReportItem.run row
reading_noun vrKindUnread : "宣言されていて読まれない依存先という種別" := Verify.ItemKind.unreadDependencies
reading_phrase vrItemUnread (n d : String) : "ノード{n}が宣言し、読みも呼びもしない依存先{d}という項目" := Verify.ReportItem.unread n d
reading_names Flowtract.Verify.unread_reported : "n" => "変換済みのノード", "d" => "依存先", "c" => "呼ばれる外部の処理"
reading_noun vrKindReadings : "入力の読み取りの名前という種別" := Verify.ItemKind.readings
reading_names Flowtract.Verify.deliverable_of_step : "sha" => "ハッシュの計算", "i" => "渡された入力", "format" => "出力の形式", "toFile" => "ファイル出力", "v" => "検証の入力"
reading_noun vrKindReadingWarnings : "成果物の読み取りが確認を求めることという種別" := Verify.ItemKind.readingWarnings
reading_phrase vrItemWarning (w : Adapter.Warning) : "読み取りの警告{w}からなる項目" := Verify.ReportItem.warning w
reading_phrase vrBatchLines (i : Verify.Input) : "{i}の閉包に microbatch のモデルがあるとき、報告の言う実行が 1 つのバッチを指すことを述べる、報告の行" := Verify.batchLines i
reading_phrase vrBatchNodes (ws : List Adapter.Warning) : "警告{ws}が、1 つのバッチだけを検証したと述べるノードの一覧" := Adapter.batchNodes ws
reading_noun vrBatchPremise : "1 つのバッチだけを検証したことと、バッチについて外で確認することを述べる文" := Adapter.Dbt.batchPremise
reading_phrase vrToConfirm (d : Translate.Delivered) : "変換{d}が、外で確認するよう求めることの一覧" := Translate.Delivered.toConfirm d
reading_names Flowtract.Verify.warnings_in_text : "g" => "定義の出どころ", "before" => "前の行", "after" => "後の行"
reading_names Flowtract.Verify.one_batch_said : "row" => "命題の行", "w" => "読み取りの警告"
reading_names Flowtract.Translate.render_warns : "before" => "前の文字列", "after" => "後の文字列", "w" => "読み取りの警告"
reading_noun vrKindPremises : "外部で確認する前提という種別" := Verify.ItemKind.outsidePremises

/-! ## Drafts of several requirement systems -/

reading_phrase vrDraftSet (t : Option String) (ds : List (Spec.System × List Spec.ConstInfo × Digest)) :
    "製品の下書き検査が、要件体系と読み取った事実の組の一覧{ds}の全体について挙げる問題（指定した対象{t}）" := Verify.draftSetProblems t ds

/-! ## The order in which `translate` refuses -/

reading_phrase vrEndsWith (o : Translate.StepOutput) (n : Nat) : "{o}は、理由を示して終了コード{n}で断る答えである" := o.EndsWith n
reading_phrase vrStepStopped (c : Cli.Outcome) (m : String) : "理由の文{m}を示して、結果{c}で断る答え" := Translate.StepOutput.stopped c m
reading_phrase vrStepRefused (a : Adapter.Answer) : "読み取りの答え{a}をそのまま返して終わる答え" := Translate.StepOutput.refused a
reading_phrase vrInvocationFault (o : List (String × String)) : "コマンドライン{o}だけで決まる、実行の終わり"
  note "コマンドラインが正しいときは値なし。" := Translate.invocationFault? o
reading_phrase vrCommandAccepted (i : Translate.StepInput) : "{i}のコマンドラインは正しく、渡された項目と一致する" := Translate.CommandAccepted i
reading_phrase vrTargetRead (i : Translate.StepInput) (rep : Adapter.ReadReport) (tr : Adapter.TargetReport) :
    "{i}のコマンドラインが受け付けられ、成果物の読み取りが報告{rep}を届け、その対象の報告が{tr}である" := Translate.TargetRead i rep tr
reading_phrase vrAnalyzerPinned (sha : ByteArray → String) (i : Translate.StepInput) :
    "{i}が伝える解析器・ランタイム・型の表は、固定したものと同じである（SHA-256 は{sha}で求める）" := Translate.AnalyzerPinned sha i
reading_phrase vrDependenciesReached (sha : ByteArray → String) (i : Translate.StepInput) (g : Dependency.Graph) (t : String) (c : List String) :
    "{i}の変換は、それより前の判定を通り、対象{t}の依存閉包{c}を依存グラフ{g}に照らす判定に至った（SHA-256 は{sha}で求める）"
  note "SQL が読むテーブルの名前についての、解析器の答えがそろっている。" := Translate.DependenciesReached sha i g t c
reading_phrase vrNamesReached (sha : ByteArray → String) (i : Translate.StepInput) (n : String) (r : Translate.Request) :
    "{i}の変換は、それより前の判定を通り、ノード{n}のテーブル名を尋ねた要求{r}への答えを見るところに至った（SHA-256 は{sha}で求める）"
  note "依存の順でそれより前のノードへの答えも、すべて受け付けられている。" := Translate.NamesReached sha i n r
reading_phrase vrNamesAnswered (sha : ByteArray → String) (i : Translate.StepInput) (n : Adapter.RawNode) (names : List String) :
    "{i}の変換は、それより前の判定を通り、テーブル名についての解析器の答えがすべてそろい、ノード{n}の SQL が挙げるテーブルの名前は{names}である（SHA-256 は{sha}で求める）" := Translate.NamesAnswered sha i n names
reading_phrase vrAnalysisReached (sha : ByteArray → String) (i : Translate.StepInput) (n : String) (r : Translate.Request) :
    "{i}の変換は、それより前の判定を通り、ノード{n}の SQL の解析を求めた要求{r}への答えを見るところに至った（SHA-256 は{sha}で求める）"
  note "宣言された依存との照合も通り、依存の順でそれより前のノードの変換も誤りなく済んでいる。" := Translate.AnalysisReached sha i n r

reading_names Flowtract.Translate.step_command_line_first : "sha" => "SHA-256の計算", "o" => "実行の終わり"
reading_names Flowtract.Translate.step_reading_refused : "sha" => "SHA-256の計算"
reading_names Flowtract.Translate.step_analyzer_refused : "sha" => "SHA-256の計算", "rep" => "読み取りの報告", "tr" => "対象の報告"
reading_names Flowtract.Translate.step_schema_missing_refused : "cs" => "契約の一覧", "sha" => "SHA-256の計算", "rep" => "読み取りの報告", "tr" => "対象の報告", "declared" => "宣言の一覧", "s" => "外部テーブル名", "t" => "宣言"
reading_names Flowtract.Translate.step_view_statements_refused : "cs" => "契約の一覧", "sha" => "SHA-256の計算", "rep" => "読み取りの報告", "tr" => "対象の報告", "declared" => "宣言の一覧", "s" => "外部テーブル名", "t" => "宣言", "m" => "閉包のノード名", "raw" => "成果物のノード", "n" => "論理ビューのノード"
reading_names Flowtract.Translate.step_several_refused : "cs" => "契約の一覧", "sha" => "SHA-256の計算", "rep" => "読み取りの報告", "tr" => "対象の報告", "declared" => "宣言の一覧", "s" => "外部テーブル名", "t" => "宣言", "m" => "閉包のノード名", "raw" => "成果物のノード", "n" => "クエリのみのノード"
reading_names Flowtract.Translate.step_dependencies_refused : "sha" => "SHA-256の計算", "target" => "対象名", "closure" => "依存閉包"
reading_names Flowtract.Translate.step_assertion_refused : "sha" => "SHA-256の計算", "n" => "ノード", "names" => "名前の一覧", "view" => "ビュー名"
reading_names Flowtract.Translate.step_rejection_refused : "sha" => "SHA-256の計算", "node" => "ノード名", "r" => "要求", "a" => "答え", "payload" => "答えの内容", "x" => "前の段の答え"
reading_names Flowtract.Translate.step_stopped_exit : "sha" => "SHA-256の計算", "c" => "断りの結果", "t" => "理由の文"
reading_names Flowtract.Verify.reports_same_items : "g" => "出どころの記録", "k" => "種別", "x" => "項目", "l" => "行", "before" => "前の行", "after" => "後の行"
reading_names Flowtract.Verify.result_forms_agree : "row" => "命題の行", "item" => "項目", "rest" => "行の残り", "tail" => "続きの行"
reading_names Flowtract.Verify.draftSetProblems_nil_iff : "target" => "指定した対象", "ds" => "下書きの一覧", "d" => "下書き", "x" => "一覧の要件体系"

/-! ## Violations of an incremental update -/

/-! ## The requirements themselves (`Flowtract.Traceability`) -/

reading_noun vrRequirements : "製品の要件の一覧" := Traceability.requirements
reading_noun vrEntryNoun : "製品の要件" := Traceability.Entry
reading_noun vrGuaranteeNoun : "製品の要件の条件" := Traceability.Guarantee
reading_phrase vrGuarantees (e : Traceability.Entry) : "{e}の条件の一覧" := e.guarantees
reading_phrase vrStatements (g : Traceability.Guarantee) : "{g}が挙げる命題の名前の一覧" := g.statements
reading_phrase vrDescription (g : Traceability.Guarantee) : "{g}に添えた説明" := g.description
reading_phrase vrNotFormal (d : Describe.ConditionText) : "{d}に書いた、形式化を見送った理由" := d.notFormal
reading_phrase vrConfirm (d : Describe.ConditionText) : "{d}に書いた、確かめることと確かめ方の一覧" := d.confirm
reading_noun vrConfirmNoun : "確認事項" := Describe.Confirm
reading_phrase vrConfirmWhat (k : Describe.Confirm) : "{k}の、確かめること" := k.what
reading_phrase vrConfirmHow (k : Describe.Confirm) : "{k}の確かめ方" := k.how

reading_phrase vrOptionList {α : Type} (o : Option α) : "{o}の値だけを並べた一覧" := o.toList

/-! ## Variables -/

reading_names Flowtract.Verify.draftProblems_nil_iff : "consts" => "定数の一覧", "t" => "指定した対象", "a" => "名指しした前提", "p" => "作成者の命題"
reading_names Flowtract.Verify.draft_words_only_ok : "consts" => "定数の一覧"
reading_names Flowtract.Verify.draftOutcome_zero : "consts" => "定数の一覧", "t" => "指定した対象"
reading_names Flowtract.Verify.established_satisfiable : "as" => "前提の定義一覧", "user" => "名指しした前提の一覧"
reading_names Flowtract.Verify.goals_input_premise : "all" => "契約の一覧", "st" => "各ノードの選択", "as" => "前提の一覧", "db" => "入力データ"
reading_names Flowtract.Verify.evidence_keeps_question : "es" => "別の証拠の一覧", "fs" => "別の事実の一覧"
reading_names Flowtract.Verify.extra_proof_no_harm : "p" => "対象の命題", "e" => "足す証拠", "f" => "追加分の事実", "en" => "既存の証拠", "g" => "追加された事実", "x" => "受け取った事実"
reading_names Flowtract.Verify.established_every_proposition : "p" => "対象の命題", "q" => "判定する命題"
reading_names Flowtract.Verify.expected_kind : "p" => "対象の命題", "x" => "求める定理の形", "st" => "文の名前", "as" => "前提の名前の一覧", "c" => "データの名前"
reading_names Flowtract.Verify.evidence_printed : "en" => "対象の証拠"
reading_names Flowtract.Verify.reportJson_exit : "g" => "出どころの記録"
reading_names Flowtract.Verify.reportJson_no_result : "g" => "出どころの記録"
reading_names Flowtract.coverage_success_every_prestate : "cv" => "証明の及ぶ範囲", "db" => "入力データ", "sem" => "実装の版の意味", "pre" => "更新前の状態"
reading_names Flowtract.partialCorrect_only_success : "run" => "実行の意味", "run'" => "別の実行の意味", "c" => "契約", "s" => "成功した結果"
reading_names Flowtract.Spec.System.identity_keys : "consts" => "定数の一覧", "p" => "対象の命題"
reading_names Flowtract.Spec.System.identity : "consts" => "定数の一覧", "p" => "対象の命題"
reading_names Flowtract.Verify.systemFor_unique : "t" => "対象名", "ss" => "要件体系の一覧", "c" => "定数の名前", "s" => "選ばれた要件体系", "s'" => "別の要件体系", "x" => "対象の要件体系"
reading_names Flowtract.Traceability.open_conditions_explained : "r" => "対象の要件", "c" => "対象の条件", "k" => "記載事項"

end Flowtract.Words
