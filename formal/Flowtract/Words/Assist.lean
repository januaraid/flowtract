import Flowtract.Traceability

/-! # Flowtract.Words.Assist — words for requirement systems, the semantics digest and the work interface for external AI -/

namespace Flowtract.Words
open Flowtract

/-! ## Requirement systems as a project declares them (`Flowtract.Spec`) -/

section
open Flowtract.Spec

reading_noun vaSystem : "要件体系"
  note "最終テーブル 1 つの要件体系。対象テーブルの名前、要件の並び、すべての命題に共通の前提の定数の名前、任意の表題・目的・説明。" := System
reading_phrase vaAllPropositions (s : System) : "{s}の検証の対象になる命題のすべて"
  note "作成者の命題（要件の順、条件の順、命題の順）に、Flowtract が加える正常実行の命題を続けたもの。作成者の命題が 1 つも無ければ、正常実行の命題も加わらない。" := s.allPropositions
reading_phrase vaCommonAssumptions (s : System) : "{s}の共通の前提の名前一覧" := s.commonAssumptions
reading_noun vaProposition : "要件体系の形式命題"
  note "条件 1 つに付ける形式命題 1 つ。識別子、種類（事後条件か成功の保証か）、要件の文の定数の名前、この命題のために明示する前提の定数の名前からなる。" := Proposition
reading_phrase vaPropositions (s : System) : "{s}の作成者の命題一覧"
  note "要件の順、条件の順、命題の順に並べたもの。Flowtract が加える正常実行の命題は含まない。" := s.propositions
reading_phrase vaPropAssumptions (p : Proposition) : "{p}に明示した前提の名前一覧" := p.assumptions
reading_phrase vaRefOf (cs : List ConstInfo) (n : Lean.Name) : "{cs}から引いた、名前{n}の定数の参照（名前の文字列と内容の識別値の組）"
  note "名前が見つからなければ、識別値は空の文字列になる。その識別値を持つ定義は無い。" := refOf cs n
reading_phrase vaPropKind (p : Proposition) : "{p}の種類" := p.kind
reading_phrase vaWithoutDisplay (s : System) : "{s}から人に見せる文（題名、目的、条件の文、説明）をすべて取り除いた要件体系"
  note "対象、要件と条件の識別子と並び、命題、前提は元のまま。" := s.withoutDisplay
reading_noun vaEvidence : "証拠の宣言"
  note "プロジェクトが命題 1 つについて書く証拠 1 件。命題の識別子と種類、証明の定理の名前、使う前提の名前、前提が同時に成り立ちうることを示す定理の名前、反例のデータの定数の名前（任意）。書くのは名前だけで、中身は検証のたびに確かめる。" := Evidence
reading_phrase vaPropStatement (p : Proposition) : "{p}の要件の文の定数名" := p.statement
reading_phrase vaSystemRequirements (s : System) : "{s}の要件一覧" := s.requirements
reading_phrase vaSystemAssumptions (s : System) : "{s}が名前で挙げる前提のすべて"
  note "共通の前提、続いて命題ごとの前提。重複は取り除かない。" := s.assumptions
reading_phrase vaEvidenceProposition (e : Evidence) : "{e}が指す命題の識別子" := e.proposition
reading_phrase vaEvidenceKind (e : Evidence) : "{e}が指す命題の種類" := e.kind
reading_phrase vaEvidenceCounterexample (e : Evidence) : "{e}が挙げる反例のデータの定数名（無ければ値なし）" := e.counterexample
reading_phrase vaRunAssumptions (s : System) : "{s}の命題ごとの前提のうち、共通の前提に無いもの"
  note "最初に現れた順に 1 回ずつ並べたもの。正常実行の命題の、命題ごとの前提になる。" := s.runAssumptions
reading_noun vaRequirement : "要件体系の中の要件"
  note "識別子、条件の並び、任意の表題・目的・説明からなる。" := Requirement
reading_phrase vaRequirementConditions (r : Requirement) : "{r}の条件一覧" := r.conditions
reading_noun vaCondition : "要件の条件"
  note "言葉で書いた条件の文と、それを述べる形式命題の並び。命題が 1 つも無い条件は、形式化されていない条件である。" := Condition
reading_phrase vaConditionPropositions (c : Condition) : "{c}の形式命題一覧" := c.propositions
reading_phrase vaRunProposition (s : System) : "{s}の正常実行の命題（作成者の命題が無ければ値なし）"
  note "Flowtract が加える命題。種類は成功の保証で、命題の前提の欄には、共通の前提に無い命題ごとの前提を重複なく並べる（証明目標は、共通の前提と合わせて、要件体系が明示した前提のすべてのもとで立てる）。文には、最初の命題の文を挙げる。" := s.runProposition
reading_phrase vaNormalExecution (s : System) : "{s}の正常実行の命題"
  note "Flowtract が加える正常実行の要件の、ただ 1 つの命題。種類は成功の保証。" := s.normalExecution
reading_phrase vaCommonRequirement (s : System) : "Flowtract が{s}に加える正常実行の要件"
  note "予約された識別子 flowtract:normal-execution を持ち、条件 1 つと正常実行の命題 1 つからなる。作成者は書かず、外すこともできない。" := s.commonRequirement
reading_phrase vaAllRequirements (s : System) : "{s}のすべての要件（作成者の要件と、Flowtract が加える正常実行の要件）" := s.allRequirements
reading_phrase vaVerifiedRequirements (s : System) : "{s}の検証の対象になる要件の一覧"
  note "作成者の要件と、作成者の命題が 1 つでもあれば、Flowtract が加える正常実行の要件。作成者の命題が 1 つも無ければ、正常実行の要件は入らない。" := s.verifiedRequirements
reading_noun vaNormalExecutionId : "正常実行のために予約された識別子" note "flowtract:normal-execution。正常実行の要件とその命題が使い、作成者は使えない。" := normalExecutionId
reading_phrase vaSpecRequirementId (r : Requirement) : "{r}の識別子" := r.id
reading_phrase vaSystemRefs (cs : List ConstInfo) (s : System) : "{s}が名前で挙げる文と前提の、{cs}から引いた参照（名前と内容の識別値）の一覧" := s.refs cs
reading_phrase vaSpecificationTree (cs : List ConstInfo) (s : System) : "{s}のうち証明に影響しうるものの木（文と前提の内容は{cs}から引く）"
  note "対象、要件の識別子、命題のある条件ごとの命題、前提と、名前で挙げた文と前提の内容の識別値。題名、目的、条件の文、説明と、命題の無い条件は入らない。" := specificationTree cs s
reading_phrase vaSystemFormalized (s : System) : "{s}から命題の無い条件を除いた要件体系"
  note "条件が 1 つも残らない要件も除く。正常実行のために予約された識別子を使う要件は残す。" := s.formalized
reading_phrase vaDuplicates (xs : List String) : "{xs}の中で 2 度以上現れる要素の一覧" := duplicates xs
reading_phrase vaSpecificationIdentity (sha : ByteArray → String) (cs : List ConstInfo) (s : System) : "{sha}で計算した、{s}の仕様の識別（文と前提の内容は{cs}から引く）"
  note "内容が求められないものがあれば値なし。題名、目的、条件の文、説明と、命題の無い条件は入らない。" := specificationIdentity sha cs s
reading_phrase vaConditionWithoutDisplay (c : Condition) : "{c}から人に見せる文を取り除いた条件"
  note "条件の文と説明を取り除く。命題は元のまま。" := c.withoutDisplay
reading_phrase vaRequirementWithoutDisplay (r : Requirement) : "{r}から人に見せる文を取り除いた要件"
  note "要件の題名・目的・説明と、その条件の文と説明を取り除く。識別子、条件の並び、命題は元のまま。" := r.withoutDisplay
reading_phrase vaSystemDescription (s : System) : "{s}の説明" := s.description
reading_phrase vaPropId (p : Proposition) : "{p}の識別子" := p.id
reading_noun vaConstInfo : "読み取った定数の項目"
  note "要件体系や証拠の宣言が名前で挙げた定数 1 つについて、名前、内容の識別値、何であるか（要件の文、前提、そのどちらでもない）。" := ConstInfo
reading_phrase vaConstDigest (c : ConstInfo) : "{c}の内容の識別値"
  note "その宣言と、そこから参照をたどって届く宣言の全体のダイジェスト。" := c.digest
reading_phrase vaShape (c : ConstInfo) : "{c}の述べるもの" note "要件の文、前提、そのほかのどれか。" := c.shape
reading_phrase vaAssumptionShape (ts : List String) : "名前{ts}についての前提" := ConstShape.assumption ts
reading_phrase vaLookup (cs : List ConstInfo) (n : Lean.Name) : "{cs}の中の、名前{n}の定数の項目（無ければ値なし）" := lookup cs n
reading_phrase vaSystemTarget (s : System) : "{s}が対象とする最終テーブルの名前" := s.target
reading_phrase vaSystemTitle (s : System) : "{s}の表題" := s.title
reading_phrase vaSystemPurpose (s : System) : "{s}の目的の文" := s.purpose

reading_phrase vaSystemTree (s : System) : "{s}の要件体系の木（題名・目的・説明などの表示用の情報を除く）"
  note "対象、要件の木の並び（要件の識別と、条件ごとの形式命題の並び。条件の文は含まない）、共通の前提の名前を、数・文字列・並びだけで書いたもの。検査のプログラムが Lean のカーネルに問うときに使う。" := systemTree s
reading_phrase vaSystemsTree (ss : List System) : "{ss}の要件体系一覧の木（題名・目的・説明などの表示用の情報を除く）" := systemsTree ss
reading_phrase vaRequirementTree (r : Requirement) : "{r}の要件の木（題名・目的・説明などの表示用の情報を除く）" := requirementTree r
reading_phrase vaNameTree (n : Lean.Name) : "{n}の名前の木" := nameTree n
reading_phrase vaEvidenceItemTree (e : Evidence) : "証拠の宣言{e}を書いた木"
  note "命題の識別子と種類、証明の定理・使う前提・充足可能性の定理・反例のデータの名前を、数・文字列・並びだけで書いたもの。" := evidenceItemTree e
reading_phrase vaEvidenceTree (es : List Evidence) : "証拠の宣言の一覧{es}を書いた木" := evidenceTree es

end

/-! ## The semantics digest (`Flowtract.SemanticsDigest`) -/

section
open Flowtract.SemanticsDigest

reading_noun vaClosure : "宣言の参照閉包"
  note "出発点の宣言の内容識別子（一覧の順）と、そこから参照をたどって届く宣言それぞれの内容識別子と、その宣言が直接参照する宣言の内容識別子の一覧。ダイジェストはこれから計算する。" := Closure
reading_phrase vaSerialize (c : Closure) : "{c}を直列化したバイト列"
  note "どの並びにも要素の数を、どの文字列にも UTF-8 のバイト数を先頭に付けた符号。違う参照閉包は違うバイト列になる。" := c.serialize
reading_phrase vaClosureEntries (c : Closure) : "{c}の項目一覧（宣言と、その直接の参照先）" := c.entries
reading_phrase vaClosureOf (limit : Nat) (x : Catalog.Extraction) (names : List String) :
    "{x}の中で{names}の宣言から参照をたどって届く参照閉包（歩数の上限は{limit}、決まらなければ値なし）"
  note "出発点が見つからない、届く宣言の参照先が手に入らない、歩数の上限に達した、のいずれかなら値なし。" := closure limit x names
reading_noun vaRootNames : "意味論のダイジェストの出発点の宣言名（文字列）の一覧" := rootNames
reading_phrase vaRootIds (x : Catalog.Extraction) (names : List String) : "{names}の宣言の、{x}での内容識別子の一覧（見つからない名前があれば値なし）" := rootIds x names
reading_phrase vaDigest (h : Closure → Digest) (limit : Nat) (x : Catalog.Extraction) :
    "{x}について、意味論の出発点から届く参照閉包を{h}で要約した意味論のダイジェスト（歩数の上限は{limit}、決まらなければ値なし）" := digest h limit x
reading_phrase vaClosureRoots (c : Closure) : "{c}の出発点の内容識別子一覧" := c.roots
reading_noun vaRoots : "意味論のダイジェストの出発点の宣言一覧"
  note "証明目標の意味、前提の充足可能性の意味、依存閉包が対応範囲にあるかの判定、関数登録簿、SQL の変換、具体的な証明目標とその木の形など。選択であり、ここから届く宣言は機械的に決まる。" := roots
reading_phrase vaEncList {α : Type} (enc : α → List UInt8) (xs : List α) : "{xs}を、要素の数に続けて各要素を{enc}で符号にして並べたバイト列" := encList enc xs
reading_phrase vaEncString (s : String) : "{s}を、UTF-8 のバイト数とそのバイト列で符号にしたもの" := encString s
reading_phrase vaEncEntry (e : Digest × List Digest) : "参照閉包の項目{e}の符号" := encEntry e
reading_phrase vaClosureMk (rs : List Digest) (es : List (Digest × List Digest)) : "出発点：{rs}と項目：{es}からなる参照閉包" := Closure.mk rs es

end

/-! ## The work interface for external AI (`Flowtract.Assist`) -/

section
open Flowtract.Assist

/-! ### Products and their check -/

reading_noun vaProduct : "検査させる成果物"
  note "外部の AI や人が作って Flowtract に検査させるもの。要件の下書きか、命題の証明の証拠。" := Product
reading_phrase vaProductProof (ev : ProofEvidence) : "証明の成果物として出した{ev}" := Product.proof ev
reading_phrase vaProductRequirement (d : Assist.Requirement) : "要件の下書きとして出した{d}" := Product.requirement d
reading_noun vaAssistRequirement : "作業の対象の要件"
  note "一つの対象についての要件。仕様の識別情報（対象、本文の識別値、命題の一覧、前提）一つからなる。" := Assist.Requirement
reading_phrase vaAssistRequirementSpec (d : Assist.Requirement) : "{d}が表す仕様" := d.spec
reading_phrase vaAssistRequirementMk (s : SpecIdentity) : "仕様：{s}からなる要件" := Assist.Requirement.mk s
reading_noun vaSubject : "検査の照合先"
  note "成果物を何に照らして検査するか。対象の名前だけ（要件の下書きの検査）か、パイプラインとその現在の仕様を指す検証の依頼。" := Subject
reading_phrase vaSubjectPipeline (r : Flowtract.Request) : "{r}が指すパイプラインとその仕様に照らした検査" := Subject.pipeline r
reading_phrase vaSubjectDraft (t : String) : "{t}を対象とする下書きとしての検査" := Subject.draft t
reading_phrase vaSpecDigests (s : SpecIdentity) : "{s}を構成する Lean の文の識別値一覧"
  note "命題の文の識別値、続いてすべての前提の識別値。" := specDigests s
reading_phrase vaDraftProblems (c : Checkers) (t : String) (d : Assist.Requirement) :
    "{c}で調べた、{t}を対象とする下書きとしての{d}の構造上の問題一覧"
  note "仕様の形が整っていない、対象が違う、前提の定義がライブラリに無い、命題の文がその対象の要件としてライブラリに定義されていない、を調べる。パイプラインも証明も使わない。命題が無いことは問題ではない。" := draftProblems c t d
reading_phrase vaDiagnose (c : Checkers) (s : Subject) (p : Product) : "{c}で{s}に照らして調べた、{p}の問題一覧" := diagnose c s p
reading_phrase vaAcceptable (c : Checkers) (s : Subject) (p : Product) : "{p}は、{c}で{s}に照らして受け入れられる"
  note "要件の下書きなら構造的に健全であること。証明の証拠なら、依頼の仕様と実装に結び付き、該当する命題があり、その判定が「証明済み」であること。パイプラインなしの証明の証拠は受け入れられない。" := Acceptable c s p
reading_noun vaProductKind : "成果物の種類" := ProductKind
reading_noun vaProductKindRequirement : "要件の下書きという成果物の種類" := ProductKind.requirement
reading_noun vaProductKindProof : "証明の証拠という成果物の種類" := ProductKind.proof
reading_phrase vaDestination (k : ProductKind) : "{k}の成果物の書き出し先ディレクトリ名" := k.destination
reading_phrase vaKindSchema (k : ProductKind) : "{k}の成果物が従う仕様の構造の名前一覧" := k.schema
reading_phrase vaDraftOk (c : Checkers) (t : String) (d : Assist.Requirement) : "{d}は、{c}のもとで{t}を対象とする下書きとして構造的に健全である"
  note "仕様の形が整っており、指定した対象についてのもので、前提と命題の文がすべてライブラリに定義されていること。命題が無くてもよい。形式化や証明を意味しない。" := DraftOk c t d
reading_phrase vaStatementDefined (c : Checkers) (t : String) (p : PropSpec) :
    "{p}の文が、{c}のライブラリで{t}を対象とする要件の文として定義されているかの判定（真偽値）" := statementDefined c t p
reading_phrase vaStatementDefinedTrue (c : Checkers) (t : String) (p : PropSpec) :
    "{p}の文は、{c}のライブラリで{t}を対象とする要件の文として定義されていると判定される" := statementDefined c t p = true
reading_noun vaNotWellFormed : "仕様の形が整っていないという問題"
  note "命題の要件IDと種別の組が一意でないか、同じ前提の名前に 2 つの内容がある。" := DraftProblem.notWellFormed
reading_noun vaWrongTarget : "仕様の対象が指定と違うという問題" := DraftProblem.wrongTarget
reading_phrase vaAssumptionUndefined (a : String × Digest) : "前提{a}の定義がライブラリに無いという問題" := DraftProblem.assumptionUndefined a
reading_phrase vaStatementUndefined (k : String × ObligationKind) : "{k}の命題の文が、対象の要件としてライブラリに定義されていないという問題" := DraftProblem.statementUndefined k
reading_phrase vaProofProblems (c : Checkers) (r : Flowtract.Request) (ev : ProofEvidence) : "{c}で{r}に照らして調べた、{ev}の証明としての問題一覧"
  note "この依頼の仕様と実装のものでない、該当する命題が無い、命題についての判定が「証明済み」でない、SQL の出力の列が文の述べる列と違う、を挙げる。" := proofProblems c r ev
reading_phrase vaNotProvedDiagnostic (e d : Goal) (o : Observation) (v : Verdict) :
    "証明が成立していないという診断（今回の証明目標{e}、宣言された証明目標{d}、検査器の観察結果{o}、判定{v}）" := Diagnostic.notProved e d o v
reading_noun vaPipelineNeeded : "パイプラインが必要という診断"
  note "証明の成果物が、パイプラインなしに出されたこと。照らし合わせる証明目標が無い。" := Diagnostic.pipelineNeeded
reading_phrase vaCheck (c : Checkers) (m : Product → List String) (s : Subject) (p : Product) :
    "{m}をツールの出力として、{c}で{s}に照らして{p}を検査した結果" := check c m s p
reading_phrase vaCheckResultProblems (r : CheckResult) : "{r}で見つかった問題一覧" := r.problems
reading_phrase vaCheckOutcome (c : Checkers) (m : Product → List String) (s : Subject) (p : Product) :
    "{m}をツールの出力として、{c}で{s}に照らして{p}を検査したコマンドの終わり方"
  note "見つかった問題の件数を伴う「検査した」という終わり方。ツールのメッセージは件数に影響しない。" := checkOutcome c m s p
reading_phrase vaWithEvidence (r : Flowtract.Request) (p : Product) : "{r}に{p}を証拠として出した依頼"
  note "証明の成果物なら、依頼の証拠一覧の末尾に足す。要件の下書きなら、依頼は変わらない。" := withEvidence r p

/-! ### The rules of the work -/

reading_phrase vaTaskDirectives (t : Cli.Task) : "{t}の作業で守る規則一覧" := taskDirectives t
reading_noun vaCommonDirectives : "全作業に共通の規則一覧"
  note "利用できない内容があれば止める、出力先にだけ書く、報告前に検査する、判断しない事項を報告する、証明を通すために要件を弱めない、環境に固有の情報を入れない、検証の対象外を検証済みと言わない。" := commonDirectives
reading_noun vaUseListedDefinitions : "挙げられた定義・型・モジュールだけを使うという規則" := Directive.useListedDefinitions
reading_noun vaStayWithinSupport : "対応範囲の外のものは回避せず対応外と報告するという規則" := Directive.stayWithinSupport
reading_noun vaWriteLean : "要件を Lean で書き、目的や背景は文書コメントに書くという規則" := Directive.writeLean
reading_noun vaAskWhenAmbiguous : "曖昧な点は解釈を選ばずに人に尋ねるという規則" := Directive.askWhenAmbiguous
reading_noun vaStateWhatMustHold : "要件の表題を成り立つべきことを言う文にし、要件と条件を分けて条件ごとに文を挙げるという規則" := Directive.stateWhatMustHold
reading_noun vaConnectToPurpose : "要件を書かれた目的・目標・手段につなげ、埋めるためだけにはつながないという規則" := Directive.connectToPurpose
reading_noun vaExplainAndCompare : "定義と変数に意味と例を書き、報告の前に文を命題と読み比べるという規則" := Directive.explainAndCompare
reading_noun vaDescribeByRole : "人に向けた文を役割ごとの項目に書き、条件ごとに利用シーンを書くことを必須の手順とするという規則"
  note "利用シーンは作らない。分からなければ人に尋ね、それまでは空のまま報告する。" := Directive.describeByRole
reading_noun vaMakeReviewable : "Lean を読めない人がレビューできるように、題名と語彙を整えるという規則"
  note "形式命題ごとの題名、命題が使う定義の言葉、変数の名前、意図して原語のまま示す名前とその理由。読み下しの品質検査で不足を埋める。" := Directive.makeReviewable
reading_noun vaKeepUnchangedRequirements : "変えない要件の要件ID・文・前提をそのままにするという規則" := Directive.keepUnchangedRequirements
reading_noun vaProveGivenGoal : "生成された証明目標を書き換えずに証明するという規則" := Directive.proveGivenGoal
reading_noun vaNoProofShortcut : "証明の穴埋め・公理の追加・カーネルを迂回する評価を使わないという規則" := Directive.noProofShortcut
reading_noun vaStopIfUnavailable : "利用できない内容を挙げる作業パッケージからは作業しないという規則" := Directive.stopIfUnavailable
reading_noun vaWriteToDestination : "成果物の出力先にだけ書き、仕様のディレクトリには書かないという規則" := Directive.writeToDestination
reading_noun vaCheckBeforeReporting : "報告の前に成果物を検査し、挙がった問題を直すという規則" := Directive.checkBeforeReporting
reading_noun vaReportOpenItems : "Flowtract が判断しない事項を報告するという規則" := Directive.reportOpenItems
reading_noun vaNeverWeakenToProve : "証明を通すために要件・条件・文・前提を弱めたり外したりしないという規則" := Directive.neverWeakenToProve
reading_noun vaUnprovedIsNotViolation : "証明できないことを要件の違反と断定しないという規則" := Directive.unprovedIsNotViolation
reading_noun vaInvestigateSatisfiability : "充足可能性を証明できないとき、前提の矛盾と証明の方法の不足を調べ、どちらかを区別して報告するという規則" := Directive.investigateSatisfiability
reading_noun vaJustifyAddedPremise : "新しく加える前提に、必要な理由・根拠・保証が狭まる範囲・実データでの確かめ方・種類を添えるという規則" := Directive.justifyAddedPremise
reading_noun vaContractSaysWhatIsKnown : "外部の処理の契約には、その処理について分かっていることだけを、できるだけ弱く書くという規則" := Directive.contractSaysWhatIsKnown
reading_noun vaNameTheReading : "複数の文が読む入力について、読み取りの区別が要る要件には、どの読み取りかを書き、分からなければ人に尋ねるという規則" := Directive.nameTheReading
reading_noun vaSeparateImplementationAndRequirement : "実装の変更と業務要件の変更を分けるという規則" := Directive.separateImplementationAndRequirement
reading_noun vaSqlIsNotTheRequirement : "いまの SQL の挙動を業務要件とみなさないという規則" := Directive.sqlIsNotTheRequirement
reading_noun vaSmallCounterexamples : "反例は、違反を示すのに要るだけの少ない行と単純な値で書くという規則" := Directive.smallCounterexamples
reading_noun vaNoEnvironmentData : "環境に固有の情報や実データを、要らないのに成果物に入れないという規則" := Directive.noEnvironmentData
reading_noun vaListCompileConditions : "コンパイル済み SQL を変えうるコンパイルの条件の候補を整理するという規則" := Directive.listCompileConditions
reading_noun vaNoClaimBeyondVerification : "検証の対象外のことを検証済みと説明しないという規則" := Directive.noClaimBeyondVerification
reading_phrase vaDirectiveText (d : Directive) : "{d}を説明する文" := d.text
reading_phrase vaNotJudgedText (n : NotJudged) : "{n}が何かを述べる文" := n.text
reading_phrase vaStepText (s : Step) : "作業の手順の段{s}の文" := s.text
reading_noun vaTaskDoc : "外部AIへの作業説明"
  note "作業の種類、成果物の種類、規則（名前と文）、成果物を検査する操作。" := TaskDoc
reading_noun vaWorkDescription : "外部の AI 向けの作業の説明"
  note "作業の種類ごとの成果物と規則、作業の手順、判断しない事項。作業パッケージと同じ定義から求める。" := workDescription
reading_noun vaAllTasks : "作業の種類のすべて" := allTasks
reading_phrase vaWorkDescriptionTasks (w : WorkDescription) : "{w}の作業の種類ごとの説明一覧" := w.tasks
reading_phrase vaTaskDocTask (d : TaskDoc) : "{d}が説明する作業の種類" := d.task
reading_phrase vaTaskDocDirectives (d : TaskDoc) : "{d}の規則（名前と文）の一覧" := d.directives
reading_phrase vaTaskDocProducts (d : TaskDoc) : "{d}の成果物の種類一覧" := d.products

reading_noun vaNotJudgedAll : "Flowtract が判断しない事項のすべて"
  note "忠実性、要件の妥当性、要件の網羅性、前提の受け入れ可否、言葉とつながりの適否、規則が守られたか。" := notJudged
reading_noun vaFidelity : "命題が意図したことを述べているか（判断しない事項）" := NotJudged.fidelity
reading_noun vaValidity : "要件が正しい要件であるか（判断しない事項）" := NotJudged.validity
reading_noun vaCompleteness : "足りない要件が無いか（判断しない事項）"
  note "要件の集まりが網羅的であるかは調べない。調べるのは、与えられた要件がどれも検証されることだけ。" := NotJudged.completeness
reading_noun vaAssumptionOk : "前提が受け入れられるものであるか（判断しない事項）" := NotJudged.assumption
reading_noun vaWordingAndConnection : "表題・目的・条件・説明が適切で命題と合っているか、要件が挙げられた手段・目標・目的に役立つか（判断しない事項）" := NotJudged.wordingAndConnection
reading_noun vaRulesFollowed : "AI が作業の規則を守ったか（判断しない事項）"
  note "代わりに成果物を検査する。" := NotJudged.rulesFollowed
reading_phrase vaTaskProducts (t : Cli.Task) : "{t}の作業が作る成果物の種類一覧" := taskProducts t
reading_noun vaWorkflow : "作業の手順"
  note "作業パッケージを得る、成果物を作る、検査する、直す、判断しない事項を報告する、カタログを生成する、の順。" := workflow

/-! ### What the running tool knows -/

reading_phrase vaContextText (c : Context) (d : Digest) : "{c}が持つ、識別値{d}の Lean の文（無ければ値なし）" := c.text d
reading_phrase vaContextToolVersions (c : Context) : "{c}のツールの名前と版の一覧" := c.toolVersions
reading_phrase vaContextSemanticsDigest (c : Context) : "{c}の意味論のダイジェスト" := c.semanticsDigest
reading_phrase vaContextImports (c : Context) : "{c}で取り込んでよいライブラリのモジュール一覧" := c.imports
reading_phrase vaContextDeps (c : Context) : "{c}が持つ、定義どうしの直接の依存の情報"
  note "識別値ごとに、その文が直接に依存する定義の一覧。手に入らなければ値なし（「依存なし」とは区別する）。" := c.deps
reading_phrase vaContextGoalText (c : Context) (g : Goal) : "{c}が持つ、{g}の Lean の文（無ければ値なし）" := c.goalText g
reading_phrase vaContextLowered (c : Context) (d : Digest) : "{c}が持つ、識別値{d}のコンパイル済み SQL から得た Lean のコード（無ければ値なし）" := c.lowered d
reading_phrase vaContextMessages (c : Context) (p : Product) : "{c}が持つ、{p}についてツールが出力したメッセージ" := c.messages p

/-! ### The content of a package -/

reading_phrase vaMaterialText (m : Material) : "{m}の本文（手に入らなければ値なし）" := m.text
reading_phrase vaMaterialDigest (m : Material) : "{m}の識別値" := m.digest
reading_phrase vaMaterialMk (d : Digest) (t : Option String) : "識別値：{d}と本文：{t}の組" := Material.mk d t
reading_phrase vaGoalInputLean (g : GoalInput) : "{g}の Lean の文（無ければ値なし）" := g.lean
reading_phrase vaGoalInputKey (g : GoalInput) : "{g}が対応する命題の要件IDと種別" := g.key
reading_phrase vaGoalInputGoal (g : GoalInput) : "{g}の証明目標" := g.goal
reading_phrase vaGoalInputMk (k : String × ObligationKind) (g : Goal) (l : Option String) :
    "命題{k}の証明目標：{g}と、その Lean の文：{l}の組" := GoalInput.mk k g l
reading_phrase vaNodeInputLean (n : NodeInput) : "{n}の SQL から得た Lean のコード（無ければ値なし）" := n.lean
reading_phrase vaNodeInputName (n : NodeInput) : "{n}のノード名" := n.name
reading_phrase vaNodeInputMk (n : String) (s : Digest) (l : Option String) :
    "ノード{n}（SQL の識別値：{s}）と、その Lean のコード：{l}の組" := NodeInput.mk n s l

reading_phrase vaPackageNodes (p : Package) : "{p}のノード一覧（Lean のコードつき）" := p.nodes
reading_phrase vaPackageTask (p : Package) : "{p}が扱う作業の種類" := p.task
reading_phrase vaPackageToolVersions (p : Package) : "{p}を作ったツールの名前と版の一覧" := p.toolVersions
reading_phrase vaPackageSemanticsDigest (p : Package) : "{p}を作ったツールの意味論のダイジェスト"
  note "証明目標は、この意味論のもとで述べられる。" := p.semanticsDigest
reading_phrase vaPackageImports (p : Package) : "{p}が許す、取り込んでよいモジュール一覧" := p.imports
reading_phrase vaPackageDirectives (p : Package) : "{p}が課す規則一覧" := p.directives
reading_phrase vaPackageNotJudged (p : Package) : "{p}が挙げる、Flowtract が判断しない事項" := p.notJudged
reading_phrase vaPackageProduct (p : Package) : "{p}の直す成果物（無ければ値なし）" := p.product
reading_phrase vaPackageDiagnostics (p : Package) : "{p}の、直す成果物の診断一覧" := p.diagnostics
reading_phrase vaPackageMessages (p : Package) : "{p}の、直す成果物についてのツールのメッセージ" := p.messages
reading_phrase vaPackageProducts (p : Package) : "{p}の成果物の出し方一覧" := p.products
reading_phrase vaPackageFunctions (p : Package) : "{p}に載る、関数ごとの対応表" := p.functions
reading_phrase vaPackageCheck (p : Package) : "{p}の成果物を検査する操作" := p.check
reading_phrase vaPackageWorkflow (p : Package) : "{p}の作業手順" := p.workflow
reading_phrase vaPackageUnavailable (p : Package) : "{p}が名前を挙げながら内容を渡せないものの一覧"
  note "本文の無い定義・文、Lean の文の無い証明目標、Lean のコードの無いノード、依存が未確定の文。" := p.unavailable
reading_phrase vaPackageUsable (p : Package) : "{p}が作業に使えるかの判定（真偽値）" := p.usable
reading_phrase vaPackageUsableTrue (p : Package) : "{p}は、作業に使えると判定される"
  note "名前を挙げたものの内容がすべて渡されていること。" := p.usable = true

reading_noun vaProductSpec : "成果物の出し方" := ProductSpec
reading_phrase vaProductSpecMk (k : ProductKind) (d : String) (s : List Lean.Name) :
    "種類：{k}、書き出し先：{d}、従う構造：{s}の成果物の出し方" := ProductSpec.mk k d s
reading_phrase vaProductSpecKind (x : ProductSpec) : "{x}の成果物の種類" := x.kind
reading_phrase vaProductSpecDestination (x : ProductSpec) : "{x}の書き出し先" := x.destination
reading_phrase vaProductSpecSchema (x : ProductSpec) : "{x}の従う構造の名前一覧" := x.schema

/-! ### Work and the assembly of a package -/

reading_phrase vaWorkAmend (cur : Assist.Requirement) : "{cur}を改訂する作業" := Work.amend cur
reading_phrase vaWorkProve (r : Flowtract.Request) : "{r}の命題を証明する作業" := Work.prove r
reading_phrase vaWorkRepair (s : Subject) (p : Product) : "{s}に照らして検査した{p}を直す作業" := Work.repair s p
reading_phrase vaWorkTask (w : Work) : "{w}が属する作業の種類" := w.task
reading_phrase vaBasePackage (ctx : Context) (t : Cli.Task) : "{ctx}から作る、{t}の作業パッケージの土台"
  note "作業の種類、ツールの版と意味論のダイジェスト、規則、ライブラリの定義（本体つき）、対応関数の表、成果物の出し方、検査の操作、判断しない事項、手順。対象、現行の要件、命題、証明目標、ノードはまだ入っていない。" := basePackage ctx t
reading_phrase vaWithRequirement (ctx : Context) (d : Assist.Requirement) (p : Package) :
    "{p}の現行の要件を{d}に置き換え、文と依存の不明な文をその要件について{ctx}から求めたものに置き換え、定義を足した作業パッケージ"
  note "現行の要件は与えた要件そのもの、命題と前提の文と、依存を突き止められなかった文の一覧は文脈から求めたものに置き換え（元のパッケージにあったものは残らない）、要件が推移的に依存する定義（突き止められた範囲）は元の定義の後ろに足す。" := withRequirement ctx d p
reading_phrase vaUndeterminedOf (ctx : Context) (d : Assist.Requirement) : "{d}の命題・前提のうち、{ctx}で依存を突き止められないものの識別値一覧" := undeterminedOf ctx d
reading_phrase vaRequirementDefinitions (ctx : Context) (d : Assist.Requirement) : "{d}が推移的に依存する定義の識別値一覧（{ctx}で突き止められた範囲）"
  note "突き止められないものは、依存が未確定の一覧に別に挙がる。" := requirementDefinitions ctx d
reading_phrase vaClosureOfDigest (ctx : Context) (d : Digest) : "{ctx}で識別値{d}の文から依存をたどって届く全体（突き止められなければ値なし）"
  note "各項目に、その直接の依存先の一覧が付く。たどり方はカタログと同じ。" := closureOf ctx d

/-! ## Round 2 (E5-C2) -/

reading_phrase vaRefOfFn (cs : List Spec.ConstInfo) : "{cs}から名前で定数の参照を引く関数" := Spec.refOf cs
reading_phrase vaWithoutDisplayFn : "要件体系から人に見せる文を取り除く関数" := Spec.System.withoutDisplay

end

end Flowtract.Words
