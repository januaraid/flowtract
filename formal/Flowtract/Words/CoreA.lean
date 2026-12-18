import Flowtract.Traceability

/-! # Flowtract.Words.CoreA — words for the abstract model of a verification (evidence, checkers, verdicts, report rows) -/

namespace Flowtract.Words
open Flowtract Flowtract.Sql Flowtract.Pipeline

/-! ## Runs, contracts and the trust in the engine (`Flowtract.Core.Outcome`, `TrustBoundary`, `Sql.Lowering`) -/

reading_phrase vcOutcome (S : Type) : "成功・失敗・停止しない実行（失敗とは別の、結果の得られない実行）のいずれかになる実行の結果（成功のときは{S}の値つき）"
  note "1 回の実行で許される結果の 1 つ。成功（値つき）、実行時エラーによる失敗、停止しない実行（失敗とは別の、結果の得られない実行）、のどれか。" := Outcome S
reading_phrase vcContract (I S : Type) : "要件の契約（入力は{I}、成功の結果は{S}）"
  note "入力の条件（前提）、成功した結果が満たすべき条件（事後条件）、成功そのものまで求めるかどうか、の 3 つの組。" := Contract I S
reading_phrase vcContractAdmissible {I S : Type} (c : Contract I S) : "{c}の入力の条件" := c.admissible
reading_phrase vcContractPost {I S : Type} (c : Contract I S) : "{c}の事後条件" := c.post
reading_phrase vcContractRequireSuccess {I S : Type} (c : Contract I S) : "{c}が成功まで求めるかどうか" := c.requireSuccess
reading_phrase vcContractMk {I S : Type} (a : I → Prop) (p : I → S → Prop) (b : Bool) :
    "入力の条件：{a}、事後条件：{p}、成功まで求めるかどうか：{b}からなる契約" := Contract.mk a p b
reading_phrase vcPartialCorrect {I S : Type} (run : Semantics I S) (c : Contract I S) :
    "{run}は{c}について部分正当である"
  note "入力の条件を満たすどの入力でも、成功した結果はすべて事後条件を満たすこと。失敗することがあるか、停止しないことがあるかは述べない。" := PartialCorrect run c
reading_phrase vcCorrect {I S : Type} (run : Semantics I S) (c : Contract I S) :
    "{run}は{c}を満たす"
  note "部分正当であり、さらに契約が成功まで求めるなら、入力の条件を満たすどの入力でも成功する結果が少なくとも 1 つあり、失敗も結果なしも許されないこと。" := Correct run c
reading_phrase vcPostViolation {I S : Type} (run : Semantics I S) (c : Contract I S) :
    "{run}には、{c}の事後条件を破る成功の実行がある"
  note "入力の条件を満たす入力と、その入力で許される成功の結果のうち、事後条件を満たさないものが存在すること（部分正当性への反例）。" := PostViolation run c
reading_phrase vcEngineConformance {I S : Type} (real model : Semantics I S) :
    "{real}で起こりうる結果は、どれも{model}でも許される"
  note "実エンジンが形式意味論に従うという、外部への信頼の条件。この仕様の中では証明されない。" := EngineConformance real model
reading_phrase vcEngineLiveness {I S : Type} (real : Semantics I S) (adm : I → Prop) :
    "{adm}を満たすどの入力でも、{real}には少なくとも 1 つの結果がある"
  note "実エンジンが入力に対して何らかの結果を出すという、外部への信頼の条件。この仕様の中では証明されない。" := EngineLiveness real adm
reading_phrase vcLoweringSound {A B I S : Type} (lower : A → Option B) (source : A → Semantics I S) (target : B → Semantics I S) :
    "{lower}が変換に成功したものでは、{source}による意味と{target}による意味で許される結果がちょうど同じである"
  note "変換の正しさの条件。どの入力についても、変換前に許される結果と変換後に許される結果が一致すること。変換できないもの（値なし）については何も述べない。" := LoweringSound lower source target

/-! ## Identification of an implementation and of evidence (`Flowtract.Identity`) -/

reading_phrase vcImplRevision (i : ImplIdentity) : "{i}のソースの版の識別値"
  note "何を検証するかは、この識別値ではなく、成果物と依存閉包で決まる。" := i.implRevision
reading_phrase vcImplCompiled (i : ImplIdentity) : "{i}のコンパイル済み成果物の識別値" := i.compiledArtifact
reading_phrase vcImplClosure (i : ImplIdentity) : "{i}の依存閉包の並び"
  note "最終テーブルが依存するすべてのノードの名前と、そのコンパイル済み SQL の識別値の組を、依存の順に並べたもの。" := i.closure
reading_phrase vcImplConfiguration (i : ImplIdentity) : "{i}の実行設定の識別値"
  note "マテリアライズや書込みの方式、SQL の方言、実行エンジンなどの設定の識別値。" := i.configuration
reading_phrase vcImplSemantics (i : ImplIdentity) : "{i}の形式意味論の識別値"
  note "証明目標の意味を定める形式意味論の内容から機械的に計算した値（意味論のダイジェスト）。" := i.semanticsDigest
reading_phrase vcImplTools (i : ImplIdentity) : "{i}が使ったツールの名前と版の一覧"
  note "Flowtract 自身の版も 1 項目として含む。証拠の来歴と報告には入るが、証明目標には入らない。" := i.toolVersions
reading_phrase vcImplMk (rev art : Digest) (cl : List (String × Digest)) (cfg sem : Digest) (tv : List (String × String)) :
    "ソースの版：{rev}、成果物：{art}、依存閉包：{cl}、実行設定：{cfg}、意味論：{sem}、ツールの版：{tv}からなる実装の識別情報" :=
  ImplIdentity.mk rev art cl cfg sem tv

reading_noun vcGoal : "証明目標"
  note "何を証明しなければならないか。保証の種別、対象テーブル、実装の版、命題の文の識別値、使う前提からなる。製品が生成し、証明する側は選べない。" := Goal
reading_phrase vcGoalKind (g : Goal) : "{g}の保証の種別" := g.kind
reading_phrase vcGoalTarget (g : Goal) : "{g}の対象テーブル名" := g.target
reading_phrase vcGoalImpl (g : Goal) : "{g}の対象の実装の版" := g.impl
reading_phrase vcGoalStatement (g : Goal) : "{g}の命題の文の識別値" := g.statement
reading_phrase vcGoalAssumptions (g : Goal) : "{g}の仮定の前提一覧" note "証明が使ってよい前提の参照一覧。" := g.assumptions

reading_noun vcEvidenceBinding : "来歴"
  note "その証拠がどのツールの版で作られ、どの仕様の本文に対して作られたかの記録。証明の正しさの判定には使わない。" := EvidenceBinding
reading_phrase vcBindingTools (b : EvidenceBinding) : "{b}に記録されたツールの版の一覧" := b.toolVersions
reading_phrase vcBindingSpec (b : EvidenceBinding) : "{b}に記録された仕様の本文の識別値" := b.specDigest
reading_phrase vcBindingMk (tv : List (String × String)) (d : Digest) :
    "ツールの版：{tv}と仕様の本文：{d}からなる来歴" := EvidenceBinding.mk tv d

reading_phrase vcEvidenceBindingOf (e : ProofEvidence) : "{e}の来歴" := e.binding
reading_phrase vcEvidenceStatedSat (e : ProofEvidence) : "{e}に添えた、明示された前提の充足可能性の提出物"
  note "命題に明示された前提がすべて同時に成り立ちうることを示す実例、前提が矛盾することの証明、または何も無いこと。" := e.statedSat
reading_phrase vcEvidenceUsedSat (e : ProofEvidence) : "{e}に添えた、証明が使った前提の充足可能性の提出物"
  note "証明が使った前提がすべて同時に成り立ちうることを示す実例、前提が矛盾することの証明、または何も無いこと。" := e.usedSat
reading_phrase vcEvidenceMk (k : String × ObligationKind) (b : EvidenceBinding) (g : Goal) (a : Artifact) (s u : SatArtifact) :
    "命題の識別：{k}、来歴：{b}、申告する目標：{g}、提出物：{a}、明示された前提の充足可能性の提出物：{s}、使った前提の充足可能性の提出物：{u}からなる証拠" :=
  ProofEvidence.mk k b g a s u

reading_noun vcArtifact : "提出物"
  note "証拠を作った側が命題 1 つについて出すもの。証明、反例、または自分の探索についての申告（時間切れ、探索を尽くした、対応範囲外、ツールの失敗）。申告は、その命題が証明されていないことを意味するだけである。" := Artifact
reading_phrase vcArtifactProof (d : Digest) (used : AssumptionSet) : "識別値{d}の証明（使うと申告する前提は{used}）" := Artifact.proof d used
reading_phrase vcArtifactCounterexample (w : Digest) : "識別値{w}の反例" := Artifact.counterexample w
reading_phrase vcArtifactTimeout : "探索が時間切れになったという申告"
  note "証拠を作った側の申告。Flowtract の検証が資源の上限で中断されたこと（終了コード 5）とは別である。" := Artifact.timeout
reading_phrase vcArtifactExhausted : "探索を尽くしても証明も反例も見つからなかったという申告" := Artifact.exhausted
reading_phrase vcArtifactUnsupported : "対応範囲の外の処理を含むため証明も反例も作れなかったという申告"
  note "証拠を作った側の申告。Flowtract の検査が対応範囲外と判定すること（終了コード 4）とは別で、命題が未証明であるにとどまる。" := Artifact.unsupported
reading_phrase vcArtifactToolFailure : "探索のツールが失敗したという申告"
  note "証拠を作った側の申告。Flowtract 自身の検査器の失敗ではない。" := Artifact.toolFailure
reading_phrase vcArtifactUsed (a : Artifact) : "{a}の証明が使うと申告する前提（証明でなければ空）" := a.used

/-! ## Checkers and the trusted elaboration (`Flowtract.Verification`, `Flowtract.Obligation`) -/

reading_phrase vcCheckersKernel (c : Checkers) : "{c}の証明検査器"
  note "証明目標と証明の識別値を受け取り、その証明がその目標の証明として検査を通れば真を返す。" := c.kernel
reading_phrase vcCheckersAudit (c : Checkers) : "{c}の依存の監査"
  note "証明の識別値を受け取り、認められていない公理や未完成の証明に依存していなければ真を返す。" := c.audit
reading_phrase vcCheckersCounterexample (c : Checkers) : "{c}の反例検査器"
  note "証明目標と反例の識別値を受け取り、それが確かにその目標の反例なら真を返す。" := c.counterexample
reading_phrase vcCheckersSatWitness (c : Checkers) : "{c}の充足可能性の実例の検査器"
  note "前提の参照一覧と実例の識別値を受け取り、その実例がすべての前提を満たせば真を返す。" := c.satWitness
reading_phrase vcCheckersSatRefutation (c : Checkers) : "{c}の前提の矛盾の証明の検査器"
  note "前提の参照一覧と矛盾の証明の識別値を受け取り、前提が矛盾することが確かめられれば真を返す。" := c.satRefutation
reading_phrase vcCheckersResolve (c : Checkers) : "{c}のノード定義の読取り器"
  note "ノードのコンパイル済みの定義の識別値から、作成のクエリと、増分更新のノードならその宣言を得る。解決できなければ値なし。" := c.resolve
reading_phrase vcCheckersLib (c : Checkers) : "{c}が検査に使う定義集" := c.lib
reading_phrase vcCheckersRegistry (c : Checkers) : "{c}が検査に使う関数登録簿" := c.registry
reading_phrase vcCheckersCatalog (c : Checkers) : "{c}の入力テーブルの列の型の読取り器"
  note "コンパイル済み成果物の識別値から、テーブル名ごとの列の型の表を読む。" := c.catalog
reading_phrase vcCheckersGraph (c : Checkers) : "{c}の依存グラフの読取り器"
  note "コンパイル済み成果物の識別値から、ノードの依存グラフを読む。読めなければ値なし。" := c.graph
reading_phrase vcCheckersConfig (c : Checkers) : "{c}の実行設定の読取り器"
  note "実行設定の識別値から、書込みが不可分か、方言、エンジンを読む。読めなければ値なし。" := c.config
reading_phrase vcCheckersSemantics (c : Checkers) : "{c}が使う形式意味論の識別値"
  note "実行中のツールが、自分の Lean の環境から機械的に計算した値。手で書く値でも、入力から読む値でもない。" := c.semantics
reading_phrase vcCheckersSpec (c : Checkers) : "{c}の仕様の読取り器"
  note "仕様の本文の識別値と対象テーブル名から、その本文がその対象について述べている内容（命題、共通の前提、形式命題の無い条件）を読む。読めなければ値なし。" := c.spec

reading_phrase vcElabMk (env : Env) (h : env.reg.Consistent) (r : Digest → Option (NodeProgram Query)) (lib : ReqLib) :
  "評価環境{env}、その関数登録簿の無矛盾性{h}、ノード定義の対応{r}、定義集{lib}からなる、SQL の解釈の定め"
  note "評価環境の関数登録簿に矛盾が無いことの証明を伴う。証明の中身は読み下しに出さない（どの証明でも同じ値になる）。" := Elab.mk env h r lib
reading_phrase vcElabEnv (E : Elab) : "{E}が使う SQL の評価環境" := E.env
reading_phrase vcElabResolve (E : Elab) : "{E}が信頼するノード定義の対応"
  note "ノードのコンパイル済みの定義の識別値から、その定義への、信頼される対応。解決できなければ値なし。" := E.resolve
reading_phrase vcElabLib (E : Elab) : "{E}が信頼する定義集" note "明示された要件ライブラリ。要件の文と前提の定義を識別値から引く。" := E.lib

reading_noun vcExecConfig : "実行設定"
  note "テーブルへの書込みが不可分か、SQL の方言、実行エンジン。どの意味論で検証するかは実行設定が選ぶものではない。" := ExecConfig
reading_phrase vcExecAtomic (x : ExecConfig) : "{x}で書込みが不可分かどうか" note "書きかけのテーブルが外から見えないなら真。" := x.atomicWrites
reading_phrase vcExecDialect (x : ExecConfig) : "{x}の SQL の方言名" := x.dialect
reading_phrase vcExecEngine (x : ExecConfig) : "{x}の実行エンジン名" := x.engine
reading_phrase vcExecMk (a : Bool) (d e : String) : "書込みの不可分さ：{a}、方言：{d}、エンジン：{e}からなる実行設定" := ExecConfig.mk a d e

/-! ## Assumptions and what they are about -/

reading_phrase vcAssumptionDeclared (d : AssumptionDef) : "{d}が宣言したテーブル名の全部"
  note "前提が内容を読むテーブルと、存在しないと述べるテーブルを合わせたもの。" := d.declared
reading_phrase vcAssumptionAboutOf (d : AssumptionDef) (target : String) : "{d}が{target}に対して何についての前提かの区分"
  note "宣言だけから決まり、条件の中身は読まない。対象を存在しないと宣言していれば初期状態、そうでなく対象を内容を読むテーブルに宣言していれば更新前の状態、どちらでもなければほかの入力。" := d.about target
reading_phrase vcAssumptionDefMk (ts ab : List String) (p : Database → Prop) :
    "内容を読むテーブル：{ts}、存在しないと述べるテーブル：{ab}、条件：{p}からなる前提の定義" := AssumptionDef.mk ts ab p

reading_noun vcAssumptionAbout : "前提の対象の区分"
  note "明示された前提が、対象テーブルに対して何についての前提か。初期状態、更新前の状態、ほかの入力のどれか。" := AssumptionAbout
reading_phrase vcAboutInitial : "初期状態についての前提"
  note "対象テーブルが実行前に存在しないと述べる前提。これに依る証明は、テーブルがまだ無い状態からの実行だけについての証明である。" := AssumptionAbout.initialState
reading_phrase vcAboutPreState : "更新前の状態についての前提"
  note "対象テーブルの更新前の内容について述べる前提。それが実際の更新前の状態で成り立つことは、証明からは出てこない。" := AssumptionAbout.preState
reading_phrase vcAboutOther : "ほかの入力についての前提"
  note "対象テーブルの更新前の状態を宣言していない前提。通常の入力テーブルや、ほかの増分更新のノードの更新前の状態についての前提。" := AssumptionAbout.otherInputs

reading_noun vcAssumptionUse : "前提の使用の区分"
  note "明示された前提が今回の検証でどう使われたか。外部確認が必要、今回の証明では未使用、使用状況が未確定のどれか。「証明によって解消された」という区分は無い。" := AssumptionUse
reading_phrase vcUseNeeds : "外部確認が必要"
  note "今回受理された証明のどれかが、この前提を仮定に持つ証明目標を証明している。前提が実データで成り立つかは Flowtract の外で確かめる。" := AssumptionUse.needsConfirmation
reading_phrase vcUseUnused : "今回の証明では未使用"
  note "検証が成立していて、受理された証明のどれもこの前提を仮定に持たない。前提が成り立つことが示されたという意味ではない。" := AssumptionUse.unused
reading_phrase vcUseUndetermined : "使用状況が未確定"
  note "この前提を使う受理された証明は無いが、検証が成立していないので、未使用とは言えない。" := AssumptionUse.undetermined

reading_phrase vcLegitimateInput (g : Dependency.Graph) (order : List String) (t : String) :
    "{t}は、{g}と依存閉包の並び{order}のもとで、検証対象の正当な入力である"
  note "閉包のどれかのノードが依存先として宣言したソースであるか、閉包のノードで増分更新のもの（その名前は更新前の状態を指す）であること。計算されるテーブルや、閉包が読まないソースは正当な入力ではない。" := LegitimateInput g order t
reading_phrase vcAssumptionsScoped (c : Checkers) (r : Flowtract.Request) :
    "{r}について、{c}で実装の依存グラフが読め、仕様が明示したどの前提にも定義があり、その定義が宣言したテーブルはすべてそのグラフのもとで正当な入力である"
  note "依存グラフが読め、どの前提にも定義があり、その定義が宣言したテーブル（内容を読むものと存在しないと述べるもの）がすべて検証対象の正当な入力であること。" := AssumptionsScoped c r

/-! ## Conditions of a request -/

reading_phrase vcBindingsValid (r : Flowtract.Request) : "{r}に添えたどの証拠の来歴も、その依頼の仕様の本文とツールの版に一致する"
  note "来歴は証拠を作った側の記録であり、判定には使わない。一致するかどうかは、証拠がこの実行のものかを決める。" := BindingsValid r
reading_phrase vcEvidenceMatched (r : Flowtract.Request) : "{r}に添えたどの証拠も、その依頼の仕様のいずれかの命題に対応する"
  note "証拠が申告する要件 ID と種別の組を持つ命題が、仕様にあること。" := EvidenceMatched r

/-! ## Observations, verdicts and reasons (`Flowtract.Verdict`) -/

reading_noun vcObservation : "検査器が確かめた事実"
  note "証拠 1 件について、信頼する検査器が確かめたこと。判定はこの事実だけから決まり、提出者の申告からは決まらない。" := Observation
reading_phrase vcObsProof (sm ok w : Bool) (s u : SatResult) :
    "目標の一致：{sm}、再検査と監査の合格：{ok}、明示された前提だけの使用：{w}、明示された前提の充足可能性：{s}、使った前提の充足可能性：{u}という証明の観測" :=
  Observation.proof sm ok w s u
reading_phrase vcObsCounterexample (v : Bool) : "反例の観測（確認できたか：{v}）"
  note "明示された前提のもとで確かに反例だと確認できたかを記録する。" := Observation.counterexample v
reading_phrase vcObsTimeout : "時間切れの申告の観測" := Observation.timeout
reading_phrase vcObsExhausted : "探索を尽くしたという申告の観測" := Observation.exhausted
reading_phrase vcObsUnsupported : "対応範囲外という申告の観測" := Observation.unsupported
reading_phrase vcObsToolFailure : "ツールの失敗の申告の観測" := Observation.toolFailure
reading_phrase vcObsCheckedProofTrue (o : Observation) : "{o}は、目標が一致し検査と監査を通り明示された前提だけを使う証明を示すと判定される"
  note "充足可能性の確認があるかどうか、前提の矛盾が示されているかどうかは見ない。判定「証明済み」にはこれに加えて充足可能性の確認が要る。" := o.checkedProof = true
reading_phrase vcObsCheckedProof (o : Observation) : "{o}が、目標が一致し検査と監査を通り、明示された前提だけを使う証明を示すかどうか" := o.checkedProof
reading_phrase vcObsStatedSat (o : Observation) : "{o}から読む、明示された前提の充足可能性の検査結果"
  note "目標が一致し、検査と監査を通り、明示された前提だけを使う証明に添えられたものだけを読む。それ以外は未検査。" := o.statedSat
reading_phrase vcObsUsedSat (o : Observation) : "{o}から読む、証明が使った前提の充足可能性の検査結果"
  note "目標が一致し、検査と監査を通り、明示された前提だけを使う証明に添えられたものだけを読む。それ以外は未検査。" := o.usedSat

reading_noun vcNotProvedReason : "未証明の理由" := NotProvedReason
reading_phrase vcReasonNoEvidence : "証拠なしという理由" note "この命題への証拠が一件も出されていない。試みて失敗したのではなく、試みが無い。" := NotProvedReason.noEvidence
reading_phrase vcReasonConflicting : "証拠の食い違いという理由"
  note "検査器の答えどうしが食い違う（検査を通った証明と確認済みの反例、または前提の集合の充足可能性の実例とその部分集合の矛盾の証明）。技術的な異常であり、検証は処理エラー（終了コード 5）で終わる。" := NotProvedReason.conflictingEvidence
reading_phrase vcReasonUnstated : "明示されていない前提の使用という理由"
  note "証明は検査を通ったが、仕様が明示していない前提を使っている。条件付きの証明であり、無条件の証明としては示さない。" := NotProvedReason.unstatedAssumption
reading_phrase vcReasonInvalid : "前提の矛盾という理由"
  note "明示された前提、または明示された前提だけを使う証明の使った前提が、互いに矛盾していると示された。" := NotProvedReason.invalidAssumptions
reading_phrase vcReasonUnknown : "不明という理由" note "時間切れ、探索の打ち切り、または前提が同時に成り立ちうることの確認が欠けている。" := NotProvedReason.unknown
reading_phrase vcReasonUnsupported : "対応範囲外という理由" := NotProvedReason.unsupported
reading_phrase vcReasonError : "エラーという理由"
  note "証明目標の不一致、証明の再検査や依存の監査の失敗、確認できない反例、証拠を作った側が申告したツールの失敗。Flowtract 自身の検査の失敗は入らない。" := NotProvedReason.error
reading_phrase vcReasonUnusable : "入力が使えないという理由"
  note "証拠の中身を見る前に検査が成り立たない（実装の版の入力が使えない、または命題の文が定義集に無いか対象テーブルに合わない）。" := NotProvedReason.unusableInput

/-! ## Evidence of one proposition: verdicts present, conflicts, satisfiability -/

reading_phrase vcHasVerdict (c : Checkers) (r : Flowtract.Request) (p : PropSpec) (v : Verdict) :
    "{r}で{p}に出された証拠の中に、{c}で検査し直した判定が{v}のものがある"
  note "判定は、今回生成した証明目標に対して検査器を実行し直して決めたもの。" := HasVerdict c r p v
reading_phrase vcHasCheckedProof (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{r}で{p}に出された証拠の中に、{c}で検査と監査を通り明示された前提だけを使う証明がある"
  note "今回生成した証明目標に対して決める。充足可能性の実例の有無は見ない。" := HasCheckedProof c r p
reading_phrase vcHasConflict (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{c}で検査した{r}の{p}には、検査を通った証明と確認済みの反例の両方がある"
  note "その命題の検査が形式化された意味論の中で行えることを含む。証明は、検査と監査を通り明示された前提だけを使うもの。検査器が健全なら起こらない技術的な異常である。" := HasConflict c r p
reading_phrase vcCarriesSat (c : Checkers) (r : Flowtract.Request) (p : PropSpec) (e : ProofEvidence) (S : AssumptionSet) (x : SatResult) :
    "{r}で{p}に出された{e}は、{c}で検査した前提の集合{S}についての充足可能性の検査結果{x}を持つ"
  note "前提の集合が、命題に明示された前提か証明が使った前提と、並び順と重複を除いて同じで、その検査結果がその値であること。数えるのは、検査と監査を通り明示された前提だけを使う証明に添えられたものだけ。" := CarriesSat c r p e S x
reading_phrase vcHasSatClaim (c : Checkers) (r : Flowtract.Request) (S : AssumptionSet) (x : SatResult) :
    "{r}の証拠のどこかで、{c}によって前提の集合{S}の充足可能性の検査結果{x}が有効と判定されている"
  note "仕様のどれかの命題について、その検査が形式化された意味論の中で行え、その命題の証拠がその集合についてその結果を持つこと。" := HasSatClaim c r S x
reading_phrase vcHasSubContradiction (c : Checkers) (r : Flowtract.Request) (W : AssumptionSet) :
    "{r}の仕様のどれかの命題で、その検査が形式化された意味論の中で行え、その命題に出された証拠が、命題に明示された前提の集合か証明が使った前提の集合で{W}に含まれるものについて、{c}で有効と判定された矛盾の証明を持つ"
  note "含まれる集合には、同じ集合も含む。数えるのは、検査と監査を通り明示された前提だけを使う証明に添えられた矛盾の証明だけ。" := HasSubContradiction c r W
reading_phrase vcHasSuperWitness (c : Checkers) (r : Flowtract.Request) (C : AssumptionSet) :
    "{r}の仕様のどれかの命題で、その検査が形式化された意味論の中で行え、その命題に出された証拠が、命題に明示された前提の集合か証明が使った前提の集合で{C}を含むものについて、{c}で有効と判定された充足可能性の実例を持つ"
  note "含む集合には、同じ集合も含む。数えるのは、検査と監査を通り明示された前提だけを使う証明に添えられた実例だけ。" := HasSuperWitness c r C
reading_phrase vcHasSatConflict (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{c}で検査した{r}の{p}の証拠は、前提の充足可能性についての食い違いに加わっている"
  note "この命題の証拠が、ある前提の集合の有効な実例を持ち、その集合に含まれる集合の矛盾の証明がどこかで有効と判定されている。または、有効な矛盾の証明を持ち、その集合を含む集合の実例がどこかで有効と判定されている。" := HasSatConflict c r p
reading_phrase vcHasAnomaly (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{c}で検査した{r}の{p}には、検証の仕組みの技術的な異常がある"
  note "証拠の矛盾（検査を通った証明と確認済みの反例の両方）か、前提の充足可能性についての食い違いのどちらか。検査器が健全なら起こらず、異常のある検証は処理エラー（終了コード 5）で終わる。" := HasAnomaly c r p

/-! ## The report: exit classes, aspects, rows (`Flowtract.Report`) -/

reading_noun vcExitClass : "終了の大分類"
  note "成功（0）、成立しない（1）、呼び出し方の誤り（2）、入力が使えない（3）、対応範囲外（4）、処理エラー（5）の六つ。" := ExitClass
reading_phrase vcExitCode (e : ExitClass) : "{e}に付く終了コード" := e.code
reading_phrase vcExitSuccess : "成功（終了コード 0）"
  note "検証であれば、命題が 1 つ以上あり、そのすべてが証明済みで、入力と証拠の整合も確かめられた。形式命題の無い条件や外部で確かめる前提が残っていても成功である。" := ExitClass.success
reading_phrase vcExitNotEstablished : "成立しない（終了コード 1）"
  note "未証明または反例ありの命題がある。検証する命題が一つも無い場合もここに入る。" := ExitClass.notEstablished
reading_phrase vcExitUsage : "呼び出し方の誤り（終了コード 2）" := ExitClass.usage
reading_phrase vcExitUnusable : "入力が使えない（終了コード 3）"
  note "入力が不正であることは、要件が成り立たないことではない。" := ExitClass.unusableInput
reading_phrase vcExitUnsupported : "対応範囲外（終了コード 4）"
  note "対応していないことは、証明できなかったことでも、反例があることでもない。" := ExitClass.unsupported
reading_phrase vcExitFailure : "処理エラー（終了コード 5）"
  note "Flowtract 自身の処理の失敗、資源の上限による中断、または検証の仕組みの技術的な異常。要件が成り立たないことも、反例があることも意味しない。" := ExitClass.failure

reading_noun vcAspect : "検証の条件の観点" note "整合、来歴、形式証明の三つ。報告は観点ごとに示し、一つを別の一つに含めない。" := Aspect
reading_phrase vcAspectConsistency : "整合の観点" note "仕様と実装がかみ合っていること（仕様の形、対象テーブル、対応範囲、型など）。" := Aspect.consistency
reading_phrase vcAspectProvenance : "来歴の観点" note "証拠が今回のツールの版と今回の仕様の本文に対して作られ、どれも仕様の命題に対応すること。" := Aspect.provenance
reading_phrase vcAspectProof : "形式証明の観点" note "仕様の命題すべてに、矛盾のない受理済みの証明があること。" := Aspect.proof

reading_noun vcAttemptRow : "報告書の証拠の行"
  note "1 つの命題に出された証拠 1 件の行。判定、検査済みかどうか、検査器が確かめた事実、来歴、来歴が今回のものか、提出物。" := AttemptRow
reading_phrase vcAttemptVerdict (a : AttemptRow) : "{a}に載る判定" := a.verdict
reading_phrase vcAttemptKernel (a : AttemptRow) : "{a}に載る、証拠が検査済みかどうかの判定値"
  note "申告した目標が生成した目標と一致し、再検査と監査に合格した証明なら真。判定とは別に記録する。" := a.kernelChecked
reading_phrase vcAttemptObservation (a : AttemptRow) : "{a}に載る、検査器が確かめた事実" := a.observation
reading_phrase vcAttemptBinding (a : AttemptRow) : "{a}に載る来歴" := a.binding
reading_phrase vcAttemptCurrent (a : AttemptRow) : "{a}に載る来歴が今回の実行のものかどうか"
  note "判定には影響しない。" := a.provenanceCurrent
reading_phrase vcAttemptArtifact (a : AttemptRow) : "{a}に載る提出物" := a.artifact
reading_phrase vcAttemptMk (v : Verdict) (k : Bool) (o : Observation) (b : EvidenceBinding) (cur : Bool) (a : Artifact) :
    "判定：{v}、検査済みかどうか：{k}、確かめた事実：{o}、来歴：{b}、来歴が今回のものか：{cur}、提出物：{a}からなる証拠の行" :=
  AttemptRow.mk v k o b cur a

reading_noun vcPreStateCoverage : "増分更新の対象での証明の及ぶ範囲"
  note "テーブルがまだ無い状態からの実行（初回の作成）についてと、テーブルが既にある実行（増分実行と、許されていれば全件更新）についての二つ。" := PreStateCoverage
reading_phrase vcCoverageInitial (x : PreStateCoverage) : "{x}のうち初回の作成についての範囲" := x.initial
reading_phrase vcCoverageUpdate (x : PreStateCoverage) : "{x}のうち既にあるテーブルへの実行についての範囲" := x.update
reading_phrase vcCoverageMk (i u : RunCoverage) : "初回の作成について：{i}、既にあるテーブルへの実行について：{u}という範囲" := PreStateCoverage.mk i u

reading_noun vcCoveringRow : "文ごとのまとめに載る命題の行"
  note "命題の識別、その種類の実行に及ぶ範囲、受理された証明が使う前提の一覧。" := CoveringRow
reading_phrase vcCoveringKey (x : CoveringRow) : "{x}に載る命題の識別" := x.key
reading_phrase vcCoveringCoverage (x : CoveringRow) : "{x}の受理された証明がその種類の実行に及ぶ範囲" := x.coverage
reading_phrase vcCoveringUsed (x : CoveringRow) : "{x}に載る、証明が使う前提の一覧" := x.used
reading_phrase vcCoveringMk (k : String × ObligationKind) (cv : RunCoverage) (u : List UsedAssumption) :
    "命題：{k}、範囲：{cv}、使う前提：{u}からなる、まとめの行" := CoveringRow.mk k cv u

reading_noun vcConflict : "証明対反例の食い違いの診断"
  note "対象の命題（識別、文、明示された前提）と、食い違っている証拠（検査を通った証明の行と、確認済みの反例の行）。どちらが正しいかは述べない。" := Conflict
reading_phrase vcConflictKey (x : Conflict) : "{x}の対象の命題の識別" := x.key
reading_phrase vcConflictStatement (x : Conflict) : "{x}の対象の命題の文の識別値" := x.statement
reading_phrase vcConflictAssumptions (x : Conflict) : "{x}の対象の命題に明示された前提" := x.assumptions
reading_phrase vcConflictProofs (x : Conflict) : "{x}の検査を通った証明の行の一覧"
  note "検査と監査を通り明示された前提だけを使う証明の行。判定は証明済み、不明、前提の矛盾のどれか。" := x.proofs
reading_phrase vcConflictCounterexamples (x : Conflict) : "{x}の確認済みの反例の行の一覧" := x.counterexamples
reading_phrase vcConflictMk (k : String × ObligationKind) (s : Digest) (as : AssumptionSet) (ps cs : List AttemptRow) :
    "命題：{k}、文：{s}、前提：{as}、証明の行：{ps}、反例の行：{cs}からなる証明対反例の食い違いの診断" := Conflict.mk k s as ps cs

reading_noun vcAssumptionConflict : "前提の充足可能性の食い違いの診断"
  note "充足可能性の実例が有効と判定された前提の集合、それに含まれ矛盾の証明が有効と判定された集合、両側の証拠（それぞれ出された命題の識別つき）。どちらが正しいかは述べない。" := AssumptionConflict
reading_phrase vcAcAssumptions (x : AssumptionConflict) : "{x}の実例の側の前提の集合" := x.assumptions
reading_phrase vcAcContradicted (x : AssumptionConflict) : "{x}の矛盾の側の前提の集合"
  note "実例の側の集合に含まれる（同じ集合でも真部分集合でもよい）。" := x.contradicted
reading_phrase vcAcWitnesses (x : AssumptionConflict) : "{x}の実例の側の証拠の一覧" := x.witnesses
reading_phrase vcAcContradictions (x : AssumptionConflict) : "{x}の矛盾の側の証拠の一覧" := x.contradictions
reading_phrase vcAcMk (a b : AssumptionSet) (w cs : List SatEvidence) :
    "実例の側の前提：{a}、矛盾の側の前提：{b}、実例の側の証拠：{w}、矛盾の側の証拠：{cs}からなる食い違いの診断" :=
  AssumptionConflict.mk a b w cs

reading_noun vcAssumptionRow : "報告書の前提の行"
  note "明示された前提一件について、宣言したテーブル、対象テーブルに対する区分、今回の検証での使用の区分。" := AssumptionRow
reading_phrase vcArowAssumption (x : AssumptionRow) : "{x}に載る前提の参照" := x.assumption
reading_phrase vcArowDeclared (x : AssumptionRow) : "{x}に載る、前提が宣言したテーブル名の一覧" note "定義が無ければ空。" := x.declared
reading_phrase vcArowAbout (x : AssumptionRow) : "{x}に載る前提の対象の区分" note "定義が無ければ値なし。" := x.about
reading_phrase vcArowUse (x : AssumptionRow) : "{x}に載る使用の区分" := x.use
reading_phrase vcArowMk (a : String × Digest) (d : List String) (ab : Option AssumptionAbout) (u : AssumptionUse) :
    "前提：{a}、宣言したテーブル：{d}、対象の区分：{ab}、使用の区分：{u}からなる前提の行" := AssumptionRow.mk a d ab u

reading_noun vcNodeSupport : "ノードの対応状況" note "ノードのコンパイル済みの定義が形式化の範囲内か、範囲外ならその理由。" := NodeSupport
reading_phrase vcNodeSupported : "ノードが形式化の範囲内であること"
  note "解決でき、更新方式に意味が定められており、どのクエリも順序に依存せず、呼び出す関数はすべて登録簿に使える項目がある。" := NodeSupport.supported
reading_phrase vcNodeUnresolved : "ノードの定義を解決できないこと" := NodeSupport.unresolved
reading_phrase vcNodeOrderDependent : "ノードのクエリが行の順序に依存すること" note "ORDER BY や LIMIT など。形式的な意味を与えられない。" := NodeSupport.orderDependent
reading_phrase vcNodeUnsupportedCalls (calls : List (FnRef × Signature)) : "登録簿に使える項目の無い関数呼び出し{calls}を含むこと" := NodeSupport.unsupportedCalls calls
reading_phrase vcNodeUnsupportedUpdate (m : String) : "意味の定められていない更新方式{m}の増分更新であること" := NodeSupport.unsupportedUpdate m

reading_noun vcNodeRow : "報告書のノードの行" note "パイプラインのノード一つの名前、コンパイル済み定義の識別値、対応状況、型付けの失敗、意味の定められていない宣言。" := NodeRow
reading_phrase vcNodeRowName (x : NodeRow) : "{x}に載るノード名" := x.name
reading_phrase vcNodeRowSql (x : NodeRow) : "{x}に載るコンパイル済み SQL の識別値" := x.sql
reading_phrase vcNodeRowSupport (x : NodeRow) : "{x}に載る対応状況" := x.support
reading_phrase vcNodeRowTypeFault (x : NodeRow) : "{x}に載る型付けの失敗の理由"
  note "依存閉包の型が合わず、このノードが依存の順で最初に型付けに失敗するノードのときだけ値がある。値なしは、このノードの型が合っているという意味ではない。" := x.typeFault
reading_phrase vcNodeRowDeclared (x : NodeRow) : "{x}に載る、意味の定められていない宣言済みの機能の一覧"
  note "一つでもあれば、このノードは対応範囲外。依存グラフを読めないときは空。" := x.declaredUnsupported
reading_phrase vcNodeRowMk (n : String) (s : Digest) (sp : NodeSupport) (tf : Option TypeFault) (du : List (String × String)) :
    "ノード名：{n}、定義：{s}、対応状況：{sp}、型付けの失敗：{tf}、意味の無い宣言：{du}からなるノードの行" := NodeRow.mk n s sp tf du

/-! ## Status of a whole closure -/

reading_phrase vcClosureUnresolved : "解決できないノードがある状態" := ClosureStatus.unresolved
reading_phrase vcClosureNotLowerable : "変換できないノードがある状態"
  note "順序に依存するクエリ、または解決されたシグネチャに使える登録簿の項目が無い関数呼び出しがある。" := ClosureStatus.notLowerable
reading_phrase vcClosureIllTyped : "型が合わないノードがある状態"
  note "カタログに対して型が合わない。増分更新のノードでは、増分クエリの列が作成のクエリと違うか、キーが列でない場合も含む。" := ClosureStatus.illTyped
reading_phrase vcClosureUnsupportedUpdate : "意味の定められていない更新方式のノードがある状態"
  note "例: dbt の insert_overwrite。" := ClosureStatus.unsupportedUpdate

end Flowtract.Words
