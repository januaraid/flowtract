import Flowtract.Traceability

/-! # Flowtract.Words.CoreB — words for verdicts, the verification of a request and its report -/

namespace Flowtract.Words
open Flowtract Flowtract.Sql Flowtract.Pipeline

/-! ## Identities, requirement libraries, assumptions (`Flowtract.Identity`, `Flowtract.Obligation`) -/

reading_phrase vdPropSpecMk (i : String) (k : ObligationKind) (s : Digest) (l : AssumptionSet) :
    "要件ID：{i}、種別：{k}、文の識別値：{s}、個別の前提：{l}からなる検証対象の命題" := PropSpec.mk i k s l
reading_phrase vdSpecMk (t : String) (d : Digest) (ps : List PropSpec) (cs : AssumptionSet) (u : List String) :
    "対象：{t}、本文の識別値：{d}、命題：{ps}、共通の前提：{cs}、形式化されていない条件：{u}からなる仕様の識別情報" :=
  SpecIdentity.mk t d ps cs u
reading_phrase vdSpecAll (s : SpecIdentity) : "{s}に現れる前提のすべて"
  note "共通の前提と、各命題に付く個別の前提を、この順に並べたもの。" := s.allAssumptions
reading_phrase vdSpecWellFormed (s : SpecIdentity) : "{s}は整っている"
  note "命題のキー（要件IDと種別の組）に重複が無く、同じ名前の前提が違う識別値で現れないこと。" := s.WellFormed
reading_phrase vdSpecUnformalized (s : SpecIdentity) : "{s}の未形式化の条件の一覧"
  note "仕様に言葉で書かれ、形式命題の無い条件。報告に並べるだけで、検証はこれを読まない。" := s.unformalized
reading_phrase vdRequestMk (t : String) (s : SpecIdentity) (i : ImplIdentity) (o : List String) (e : List ProofEvidence) :
    "対象：{t}、仕様：{s}、実装：{i}、依存閉包の並び：{o}、証拠：{e}からなる検証の依頼" := Flowtract.Request.mk t s i o e

reading_phrase vdVersionClosure (v : VersionIdentity) : "{v}の依存閉包の記録"
  note "最終テーブルが依存するノードの名前と、そのコンパイル済み SQL の識別値の組を、依存の順に並べたもの。" := v.closure
reading_phrase vdVersionArtifact (v : VersionIdentity) : "{v}に記録されたコンパイル済み成果物の識別値" := v.compiledArtifact
reading_phrase vdVersionConfig (v : VersionIdentity) : "{v}に記録された実行設定の識別値"
  note "マテリアライズの方式、書き込み方式、SQL の方言、実行エンジンなどの設定を指す。" := v.configuration
reading_phrase vdVersionSemantics (v : VersionIdentity) : "{v}に記録された意味論のダイジェスト"
  note "証明目標の意味を定める形式意味論の定義から、機械的に計算した識別値。手で付ける版名ではない。" := v.semanticsDigest

reading_phrase vdLibAssume (l : ReqLib) : "{l}の前提の定義を引く表"
  note "前提（名前と識別値の組）から、その定義を引く。定義の無い前提には値が無い。" := l.assume
reading_phrase vdLibAssumeAt (l : ReqLib) (a : String × Digest) : "{l}で引いた前提{a}の定義（無ければ値なし）" := l.assume a
reading_phrase vdLibAssumeIs (l : ReqLib) (a : String × Digest) (d : AssumptionDef) :
    "{l}には前提{a}の定義があり、それは{d}である" := l.assume a = some d
reading_phrase vdLibReq (l : ReqLib) : "{l}の要件の文の定義を引く表"
  note "要件の文の識別値から、その定義（対象テーブル名、列の型、条件）を引く。定義の無い識別値には値が無い。" := l.req
reading_phrase vdLibReqAt (l : ReqLib) (d : Digest) : "{l}で引いた識別値{d}の要件の文（無ければ値なし）" := l.req d

reading_phrase vdAsDenote (E : Elab) (as : AssumptionSet) (db : Database) : "{db}は、{E}のもとで前提{as}をすべて満たす"
  note "どの前提にも要件ライブラリの定義があり、その定義が入力で成り立つこと。前提の条件は、その前提が宣言したテーブルだけを見る。" := asDenote E as db
reading_phrase vdSatDenote (E : Elab) (as : AssumptionSet) : "{E}のもとで、前提{as}をすべて同時に満たす入力データがある"
  note "前提の集合が充足可能であること。矛盾した前提からの中身の無い証明を退けるために使う。" := satDenote E as
reading_phrase vdVersionSem (E : Elab) (v : VersionIdentity) (t : String) :
    "{E}のもとでの、{v}が対象テーブル{t}について表す実行の意味（解決できなければ値なし）"
  note "依存閉包の全ノードの定義を解決し、ノードごとの意味を依存の順に合成したもの。増分更新のノードでは、コードが許すどの実行の結果も許される。" := versionSem E v t

/-! ## Contracts (`Flowtract.Core.Outcome`) -/

reading_phrase vdSatisfiable {I S : Type} (c : Contract I S) : "{c}の前提を満たす入力がある"
  note "前提が中身を持つこと（実例があること）だけを述べる。前提が業務上妥当かは述べない。" := Satisfiable c
reading_phrase vdTotalSuccess {I S : Type} (run : Semantics I S) (c : Contract I S) : "{run}は、{c}のもとで必ず成功する"
  note "前提を満たすどの入力にも成功する結果が少なくとも 1 つあり、失敗する結果も停止しない結果も許されないこと。" := TotalSuccess run c
reading_phrase vdSuccessViolation {I S : Type} (run : Semantics I S) (c : Contract I S) : "{run}には、{c}の成功の保証を破る入力がある"
  note "前提を満たす入力で、成功する結果が 1 つも無いか、失敗が許されるか、停止しない（失敗とは別の、結果の得られない実行）ことが許されるものがあること。" := SuccessViolation run c

/-! ## Verdicts and results (`Flowtract.Verdict`) -/

reading_noun vdVerdict : "証拠への判定"
  note "証拠 1 件に対する判定。証明済み、条件付き、反証、不明、対象外、前提不正、エラーの 7 つのどれか。" := Verdict
reading_noun vdVerdictConditional : "条件付きの判定"
  note "証明は検査を通ったが、仕様が明示していない前提を使っている。明示された前提のもとでの証明ではない。" := Verdict.conditional
reading_noun vdVerdictUnknown : "不明の判定"
  note "時間切れ、探索の打ち切り、または前提が同時に成り立ちうることの確認が欠けている。" := Verdict.unknown
reading_noun vdVerdictUnsupported : "対象外の判定"
  note "形式的な意味が定められていない処理が含まれ、何も結論しない。" := Verdict.unsupported
reading_noun vdVerdictInvalid : "前提不正の判定"
  note "明示された前提の矛盾が示された。または、明示された前提だけを使う証明について、使った前提の矛盾が示された。" := Verdict.invalidAssumptions
reading_noun vdVerdictError : "エラーの判定"
  note "証拠を作った側のツールの失敗の申告、目標の不一致、再検査や監査の失敗、確認できない反例のどれか。Flowtract 自身の検査の失敗ではない。" := Verdict.error
reading_phrase vdVerdictResult (v : Verdict) : "{v}を利用者に示す結果"
  note "証明済みの判定は証明済み、反証の判定は反例あり、それ以外はすべて未証明。" := v.result
reading_phrase vdVerdictReason (v : Verdict) : "{v}から決まる未証明の理由（無ければ値なし）"
  note "証明済みと反証の判定には理由が無い。" := v.reason

reading_noun vdResult : "利用者に示す結果" note "証明済み、未証明、反例ありの 3 つのどれか。総合評価ではない。" := Result
reading_noun vdResultRefuted : "反例ありの結果"
  note "提出された反例が、明示された前提のもとで確かに反例であると確認された。" := Result.refuted

reading_noun vdSatResult : "前提の充足可能性の検査結果"
  note "前提の集合が同時に成り立ちうるかを、提出された成果物から検査した結果。確認済み、矛盾、未検査のどれか。" := SatResult
reading_noun vdSatWitnessed : "充足可能と確認された検査結果"
  note "前提をすべて同時に満たす実例が、検査を通った。" := SatResult.witnessed
reading_noun vdSatContradictory : "矛盾が示された検査結果"
  note "前提が同時には成り立たないことの証明が、検査を通った。" := SatResult.contradictory
reading_noun vdSatUnchecked : "未検査を表す検査結果"
  note "有効と確認された実例も矛盾の証明も無い（出されていない、検査に通らなかった、または検査を通った証明に添えられていない）。" := SatResult.unchecked

reading_phrase vdClassify (o : Observation) : "{o}から決まる証拠への判定"
  note "検査器が確かめた事実だけから決める（classify）。提出者の自己申告からは決まらない。" := classify o
reading_phrase vdKernelChecked (o : Observation) : "{o}は、目標が一致し再検査と監査を通った証明であると判定される"
  note "判定とは別に記録される。前提の充足可能性は見ない。" := kernelChecked o = true
reading_phrase vdWithinStated (s u : AssumptionSet) : "{u}の前提は、どれも{s}にあると判定される"
  note "名前と識別値の組で比べる。並び順と重複は問わない。" := withinStated s u = true
reading_phrase vdWithinStatedValue (s u : AssumptionSet) : "{u}の前提がどれも{s}にあるかの判定値" := withinStated s u
reading_phrase vdSame (a b : AssumptionSet) : "{a}と{b}は、集合として同じと判定される"
  note "一方に現れる前提の識別がどれも他方に現れ、逆も成り立つこと。並び順と重複は問わない。" := sameAssumptions a b = true
reading_phrase vdSameValue (a b : AssumptionSet) : "{a}と{b}が集合として同じかの判定値" := sameAssumptions a b
reading_phrase vdSub (a b : AssumptionSet) : "{a}は、集合として{b}に含まれると判定される"
  note "{a}に現れる前提の識別がどれも{b}に現れること。並び順と重複は問わない。同じ集合も含まれる。" := subAssumptions a b = true
reading_phrase vdSubValue (a b : AssumptionSet) : "{a}が集合として{b}に含まれるかの判定値" := subAssumptions a b

/-! ## Evidence (`Flowtract.Identity`) -/

reading_noun vdSatArtifact : "充足可能性の成果物"
  note "証拠に添える、前提の集合についての成果物。前提を同時に満たす実例、前提の矛盾の証明、なしのどれか。" := SatArtifact
reading_phrase vdSatArtifactWitness (d : Digest) : "識別値{d}の、前提を同時に満たす実例" := SatArtifact.witness d
reading_phrase vdSatArtifactContradiction (d : Digest) : "識別値{d}の、前提の矛盾の証明" := SatArtifact.contradiction d
reading_noun vdSatArtifactNone : "充足可能性の成果物が無いこと" := SatArtifact.none
reading_phrase vdGenBinding (s : SpecIdentity) (i : ImplIdentity) : "{s}と{i}から決まる、今回の証拠が持つべき来歴"
  note "{i}のツールの版と、{s}の仕様の本文の識別値の組。" := genBinding s i
reading_phrase vdGenGoalFor (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) :
    "{s}、{v}、{p}から、証明が使う前提ごとに証明目標を作る対応" := genGoal s v p

/-! ## Checking evidence (`Flowtract.Verification`) -/

reading_phrase vdSatResultOf (c : Checkers) (as : AssumptionSet) (x : SatArtifact) :
    "{c}で前提{as}について{x}を検査した充足可能性の検査結果"
  note "実例が検査を通れば確認済み、矛盾の証明が検査を通れば矛盾、それ以外は未検査。" := satResult c as x
reading_phrase vdObserveWith (c : Checkers) (st : AssumptionSet) (g : AssumptionSet → Goal) (d : Goal) (a : Artifact) (sa ua : SatArtifact) :
    "{c}で、明示された前提：{st}と目標の作り方：{g}のもとで、申告された目標：{d}、提出物：{a}、明示された前提についての{sa}、使った前提についての{ua}を検査し直して得た事実"
  note "証明なら、申告した目標が証明の使う前提から作った目標と一致するか、再検査と監査、明示された前提だけを使うか、2 つの充足可能性の検査結果を記録する。反例なら、明示された前提から作った目標の反例として検査を通るかを記録する。" :=
  observeWith c st g d a sa ua
reading_phrase vdEvidenceVerdictFor (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) :
    "{s}と{v}から{p}について生成した証明目標に対して、{c}で証拠ごとに下す判定" := evidenceVerdict c s v p
reading_phrase vdRequirementVerdict (c : Checkers) (r : Flowtract.Request) (p : PropSpec) (e : ProofEvidence) :
    "{c}で検査した、{r}の{p}について報告する{e}の判定"
  note "命題の検査が形式化された意味論の中で行えるときだけ証拠の判定そのもの。実行環境か依存閉包が対応範囲外なら対象外、入力が使えないか文が対象テーブルに合わなければエラー。" :=
  requirementVerdict c r p e
reading_phrase vdCheckedProof (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (e : ProofEvidence) :
    "{e}は、{s}と{v}から{p}について生成した目標に対して、{c}で検査と監査を通り明示された前提だけを使う証明と判定される"
  note "前提の充足可能性の確認があるかどうかは見ない。判定が証明済みになるには、それも要る。" :=
  checkedProof c s v p e = true
reading_phrase vdCheckedProofValue (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (e : ProofEvidence) :
    "{e}が、{s}と{v}から{p}について生成した目標に対して{c}で検査と監査を通り明示された前提だけを使う証明かの判定値" :=
  checkedProof c s v p e
reading_phrase vdStatedSatOf (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (e : ProofEvidence) :
    "{c}で{s}と{v}のもとで読む、{e}に添えられた、{p}に明示された前提の充足可能性の検査結果"
  note "証拠が、今回生成した目標について検査と監査を通り明示された前提だけを使う証明であるときだけ読む。それ以外は未検査。" :=
  statedSatOf c s v p e
reading_phrase vdUsedSatOf (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (e : ProofEvidence) :
    "{c}で{s}、{v}、{p}のもとで読む、{e}の証明が使った前提の充足可能性の検査結果"
  note "証拠が、今回生成した目標について検査と監査を通り明示された前提だけを使う証明であるときだけ読む。それ以外は未検査。" :=
  usedSatOf c s v p e
reading_phrase vdSatConflict (c : Checkers) (r : Flowtract.Request) : "{r}の証拠で、{c}の充足可能性についての答えが食い違っている"
  note "ある前提の集合の実例と、それに含まれる集合（同じ集合を含む）の矛盾の証明の両方が、有効と判定されていること。数えるのは、検査と監査を通り明示された前提だけを使う証明に添えられたものだけ。健全な検査器では起こらない、検証の仕組みの異常。" :=
  SatConflict c r

reading_phrase vdProvedNoConflict {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) :
    "{xs}のうち{rel}が選ぶものに、{v}が証明済みとするものがあり、反証や前提不正とするものが無い" :=
  ProvedNoConflict xs rel v
reading_phrase vdProvedNoConflictOk {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) :
    "{xs}のうち{rel}が選ぶものに、{v}が証明済みとするものがあり、反証や前提不正とするものが無いと判定される" :=
  provedNoConflict xs rel v = true
reading_phrase vdProvedNoConflictValue {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) :
    "{xs}のうち{rel}が選ぶものに、{v}が証明済みとするものがあり反証や前提不正とするものが無いかの判定値" :=
  provedNoConflict xs rel v

reading_phrase vdBindingsOk (r : Flowtract.Request) : "{r}の証拠の来歴は、どれもこの依頼のものと判定される"
  note "どの証拠の来歴も、依頼の仕様と実装から作る来歴（genBinding）と一致すること。" := bindingsOk r = true
reading_phrase vdBindingsValue (r : Flowtract.Request) : "{r}の証拠の来歴がどれもこの依頼のものかの判定値" := bindingsOk r
reading_phrase vdMatchedOk (r : Flowtract.Request) : "{r}の証拠は、どれも仕様の命題のどれかに対応すると判定される"
  note "証拠が申告する要件IDと種別の組を持つ命題が、仕様にあること。" := evidenceMatchedOk r = true
reading_phrase vdMatchedValue (r : Flowtract.Request) : "{r}の証拠がどれも仕様の命題に対応するかの判定値" := evidenceMatchedOk r

reading_noun vdDialect : "対応している SQL の方言の名前（googlesql）"
  note "実行設定がこの方言を指定しているときだけ検証が成立しうる。" := supportedDialect
reading_noun vdEngine : "対応している実行エンジンの名前（bigquery）"
  note "実行設定がこのエンジンを指定しているときだけ検証が成立しうる。" := supportedEngine
reading_phrase vdSupportedKind (g : Dependency.Graph) (n : String) :
    "{n}は、{g}にある対応する種類のノードで、意味を定めていない機能を宣言していないと判定される"
  note "対応する種類は table、view、incremental。グラフに無いノードは偽。" := supportedKind g n = true
reading_phrase vdSupportedKindValue (g : Dependency.Graph) (n : String) : "{n}が{g}にある対応する種類のノードかの判定値" := supportedKind g n
reading_phrase vdSupportedKindFor (g : Dependency.Graph) : "{g}について、対応する種類のノードかをノードごとに決める判定" := supportedKind g
reading_phrase vdReadsDeclared (g : Dependency.Graph) (res : Digest → Option (NodeProgram Query)) (n : String) :
    "{g}のノード{n}について、{res}で解決した定義は依存グラフと合っていると判定される"
  note "作成のクエリと、別に持つ全件更新のクエリが読むのは宣言された依存先。増分の宣言があるのは種別が incremental のとき、かつそのときに限る。増分クエリが読むのは依存先か、グラフが参照を記録している自分自身。キーによる更新にはキーがある。グラフに無いノードは偽、定義を解決できないノードは真。" :=
  readsDeclared g res n = true
reading_phrase vdReadsDeclaredValue (g : Dependency.Graph) (res : Digest → Option (NodeProgram Query)) (n : String) :
    "{g}のノード{n}の、{res}で解決した定義が依存グラフと合っているかの判定値" := readsDeclared g res n
reading_phrase vdReadsDeclaredFor (g : Dependency.Graph) (res : Digest → Option (NodeProgram Query)) :
    "{g}と{res}について、解決した定義が依存グラフと合っているかをノードごとに決める判定" := readsDeclared g res

reading_phrase vdVersionOk (c : Checkers) (t : String) (v : VersionIdentity) (o : List String) :
    "{v}は、{c}のもとで対象：{t}と依存閉包の並び：{o}について検査済みで対応範囲内と判定される"
  note "依存グラフと実行設定が読め、並びが対象の依存閉包で、その識別値が版の記録と一致し、意味論のダイジェストがツールのもので、書き込みが不可分で、方言とエンジンが対応済みで、全ノードが対応する種類で、定義が依存グラフと合っていること。" :=
  versionOk c t v o = true
reading_phrase vdVersionOkValue (c : Checkers) (t : String) (v : VersionIdentity) (o : List String) :
    "{c}のもとで、{v}が対象：{t}と並び：{o}について検査済みで対応範囲内かの判定値" := versionOk c t v o
reading_phrase vdVersionValid (c : Checkers) (t : String) (v : VersionIdentity) (o : List String) :
    "{v}は、{c}のもとで対象：{t}と依存閉包の並び：{o}について検査済みで対応範囲内である"
  note "versionOk が計算する内容を、命題として述べたもの。" := VersionValid c t v o
reading_phrase vdIdentityOk (c : Checkers) (t : String) (v : VersionIdentity) (o : List String) :
    "{c}のもとで、{v}の入力は対象：{t}と依存閉包の並び：{o}について使えると判定される"
  note "依存グラフと実行設定が読め、並びが対象の依存閉包で、その識別値が版の記録と一致し、各ノードの定義が依存グラフと合っていること。対応範囲内かどうかは含まない。" :=
  identityOk c t v o = true
reading_phrase vdIdentityOkValue (c : Checkers) (t : String) (v : VersionIdentity) (o : List String) :
    "{c}のもとで、{v}の入力が対象：{t}と並び：{o}について使えるかの判定値" := identityOk c t v o
reading_phrase vdEnvironmentOk (c : Checkers) (v : VersionIdentity) (o : List String) :
    "{c}のもとで、{v}の実行環境は依存閉包の並び{o}について対応範囲内と判定される"
  note "意味論のダイジェストがツールのもので、書き込みが不可分で、方言とエンジンが対応済みで、全ノードが対応する種類であること。依存グラフか実行設定が読めなければ偽。" :=
  environmentOk c v o = true
reading_phrase vdEnvironmentOkValue (c : Checkers) (v : VersionIdentity) (o : List String) :
    "{c}のもとで、{v}の実行環境が並び{o}について対応範囲内かの判定値" := environmentOk c v o
reading_phrase vdTargetSchema (c : Checkers) (v : VersionIdentity) (t : String) :
    "{c}で{v}の依存閉包を型付けして得る、{t}の列の型の並び（得られなければ値なし）"
  note "閉包が解決できない、型が合わない、対象テーブルを作らない、のどれかなら値なし。" := targetSchema c v t
reading_phrase vdReqTypeOk (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{p}の文は、{c}のもとで{r}の対象テーブルとその列の型に合うと判定される"
  note "文が要件ライブラリに定義され、対象テーブル名が一致し、宣言した列の型の並びが実装の対象テーブルの型の並びと一致すること。" :=
  reqTypeOk c r p = true
reading_phrase vdReqTypeOkValue (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{p}の文が{c}のもとで{r}の対象テーブルとその列の型に合うかの判定値" := reqTypeOk c r p
reading_phrase vdReqTypeOkFor (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、命題の文が{r}の対象テーブルとその列の型に合うかを命題ごとに決める判定" := reqTypeOk c r
reading_phrase vdReqTypeValid (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{p}の文は、{c}のもとで{r}の対象テーブルとその列の型に合う" := ReqTypeValid c r p
reading_phrase vdLegitimate (g : Dependency.Graph) (o : List String) (t : String) :
    "{t}は、{g}と依存閉包の並び{o}のもとで検証対象の正当な入力と判定される"
  note "正当な入力は、閉包のどれかのノードが依存先に宣言しているソースと、閉包の増分更新のノード（その名前は更新前の状態を指す）。" :=
  legitimateInput g o t = true
reading_phrase vdLegitimateValue (g : Dependency.Graph) (o : List String) (t : String) :
    "{t}が{g}と並び{o}のもとで検証対象の正当な入力かの判定値" := legitimateInput g o t
reading_phrase vdLegitimateFor (g : Dependency.Graph) (o : List String) :
    "{g}と並び{o}について、検証対象の正当な入力かを名前ごとに決める判定" := legitimateInput g o
reading_phrase vdScopedOk (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の明示された前提が宣言したテーブルは、すべて検証対象の正当な入力と判定される"
  note "依存グラフが読めないとき、定義の無い前提があるときは偽。" := assumptionsScopedOk c r = true
reading_phrase vdScopedValue (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の明示された前提が宣言したテーブルがすべて正当な入力かの判定値"
  note "依存グラフが読めないとき、定義の得られない前提があるときは偽。" := assumptionsScopedOk c r
reading_phrase vdScopeViolations (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の明示された前提が宣言したテーブルのうち、正当な入力でないものの一覧"
  note "前提と、そのテーブルの名前の組。依存グラフが読めないときや、定義の無い前提については何も挙げない。" := assumptionScopeViolations c r
reading_phrase vdTypesOk (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の命題の文が対象テーブルとその列の型に合い、前提がすべて定義され、前提の対象が正当な入力であると判定される" :=
  typesOk c r = true
reading_phrase vdTypesOkValue (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の命題の文と前提が対象テーブルと正当な入力に合うかの判定値" := typesOk c r
reading_phrase vdTypesValid (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の命題の文が対象テーブルとその列の型に合い、前提がすべて定義され、前提の対象が正当な入力である" :=
  TypesValid c r
reading_phrase vdObligationsOk (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の仕様のどの命題にも証明済みの証拠があり、反証や前提不正の証拠が無いと判定される" :=
  obligationsOk c r = true
reading_phrase vdObligationsOkValue (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の仕様のどの命題も証明済みで食い違う証拠が無いかの判定値" := obligationsOk c r
reading_phrase vdVerifyFor (c : Checkers) : "{c}による、依頼ごとの検証の成否の判定"
  note "基準の定義 verify を、依頼を受け取る判定として見たもの。" := verify c
reading_phrase vdVerifyValid (c : Checkers) (r : Flowtract.Request) : "{r}は、{c}のもとで検証が成立する条件をすべて満たす"
  note "仕様が整い、対象が一致し、仕様が入力の仕様そのもので、命題が 1 つ以上あり、証拠の来歴と命題への対応が正しく、実装の版が検査済みで対応範囲内、閉包が翻訳でき、型が合い、どの命題も証明済みで食い違う証拠が無いこと。" :=
  VerifyValid c r

/-! ## The conditions of a verification (`Flowtract.Report`) -/

reading_phrase vdFirstFailed {α : Type} (cs : List (α × Bool)) : "{cs}で、並び順で最初に成り立っていない条件（無ければ値なし）" := firstFailed cs
reading_phrase vdExitClassOf {α : Type} (cls : α → ExitClass) (cs : List (α × Bool)) :
    "{cs}と分類{cls}から決まる終了の大分類"
  note "成り立たない条件が無ければ成功。あれば、並び順で最初に成り立たない条件の分類。" := exitClassOf cls cs
reading_phrase vdAttemptsOf (r : Flowtract.Request) (p : PropSpec) : "{r}の証拠のうち、{p}に出されたもの"
  note "要件IDと種別の組が{p}と同じ証拠を、出された順に並べたもの。" := attemptsOf r p
reading_phrase vdConsistentOk (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}のどの命題にも検証の仕組みの異常が無いと判定される"
  note "異常とは、検査を通った証明と確認済みの反例が同じ命題に並ぶこと、または前提の充足可能性についての検査器の答えの食い違いに加わること。" :=
  evidenceConsistentOk c r = true
reading_phrase vdConsistentValue (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}のどの命題にも検証の仕組みの異常が無いかの判定値" := evidenceConsistentOk c r

reading_noun vdCondition : "検証の条件の名前"
  note "検証の成立の条件それぞれを指す名前。報告書では、終了の大分類を決める順に並ぶ。" := VerifyCondition
reading_noun vdCondConsistent : "証拠に矛盾が無いことの条件" := VerifyCondition.evidenceConsistent
reading_noun vdCondWellFormed : "仕様が整っていることの条件" := VerifyCondition.wellFormed
reading_noun vdCondTarget : "対象テーブルが一致することの条件" := VerifyCondition.target
reading_noun vdCondSpecification : "依頼の仕様が入力の仕様そのものであることの条件" := VerifyCondition.specification
reading_noun vdCondBindings : "証拠の来歴がこの依頼のものであることの条件" := VerifyCondition.bindings
reading_noun vdCondMatched : "証拠が仕様の命題に対応することの条件" := VerifyCondition.evidenceMatched
reading_noun vdCondImplementation : "実装の版の入力が使えることの条件"
  note "成果物と実行設定が読め、依存閉包が検査済みで記録と一致し、各ノードの定義が依存グラフと合っていること。" := VerifyCondition.implementation
reading_noun vdCondEnvironment : "実行環境が対応範囲内であることの条件"
  note "意味論のダイジェスト、不可分な書き込み、SQL の方言、実行エンジン、ノードの種類。" := VerifyCondition.environment
reading_noun vdCondSupport : "依存閉包の全体が翻訳できることの条件" := VerifyCondition.support
reading_noun vdCondTypes : "文が対象テーブルに合い、前提が定義されて正当な入力だけを対象にすることの条件" := VerifyCondition.types
reading_noun vdCondNonempty : "命題が 1 つ以上あることの条件" := VerifyCondition.nonempty
reading_noun vdCondObligations : "どの命題も証明済みであることの条件"
  note "仕様のどの命題にも証明済みの証拠があり、反証や前提不正の証拠が無いこと。" := VerifyCondition.obligations
reading_phrase vdCondAspect (k : VerifyCondition) : "{k}が属する観点" := k.aspect
reading_phrase vdCondExitClass (k : VerifyCondition) : "{k}が成り立たないときの終了の大分類" := k.exitClass
reading_phrase vdVerifyConditions (c : Checkers) (r : Flowtract.Request) : "{c}で調べた、{r}の検証の条件と成否の一覧"
  note "証拠に矛盾が無いこと、入力が使えるかの条件、対応範囲の条件、型の条件、証明についての条件の順に並ぶ。" := verifyConditions c r

/-! ## Rows of a report: propositions, evidence, assumptions -/

reading_phrase vdAttemptRow (c : Checkers) (r : Flowtract.Request) (p : PropSpec) (e : ProofEvidence) :
    "{c}で検査した、{r}の{p}についての{e}の行"
  note "その証拠への判定、再検査と監査の記録、検査器が確かめた事実、来歴、来歴が今回のものか、提出物を持つ。" := attemptRow c r p e
reading_phrase vdAttemptRowFor (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{c}で検査した、{r}の{p}について証拠ごとに行を作る対応" := attemptRow c r p
reading_phrase vdRowOutcome (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{c}で検査した{r}における{p}の結果と未証明の理由の組" := rowOutcome c r p
reading_phrase vdRowReasons (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{c}で検査した{r}における{p}が未証明である理由の一覧"
  note "結果が証明済みか反例ありなら空。" := rowReasons c r p
reading_phrase vdRowUsed (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{c}で検査した{r}で、{p}の受理された証明が使う明示された前提"
  note "結果が証明済みのときの、証明済みと判定された証明のどれかが使う前提。証明済みでなければ空。使うとは、検査された証明目標の仮定に入っていること。" :=
  rowUsed c r p
reading_phrase vdAssumptionUse (c : Checkers) (r : Flowtract.Request) (a : String × Digest) :
    "{c}で検査した{r}での、前提{a}の使用の区分"
  note "受理された証明のどれかが使えば外部確認が必要、そうでなく検証が成立していれば今回の証明では未使用、それ以外は確定していない。" :=
  assumptionUse c r a
reading_phrase vdAboutOf (c : Checkers) (r : Flowtract.Request) (a : String × Digest) :
    "{c}のもとで、前提{a}が{r}の対象テーブルに対して何についての前提か（定義が無ければ値なし）"
  note "初期状態、更新前の状態、ほかの入力のどれか。前提の宣言だけから決まる。" := aboutOf c r a
reading_phrase vdAboutOfFor (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、前提ごとに{r}の対象テーブルに対する区分を決める対応" := aboutOf c r

reading_noun vdUsedAssumption : "受理された証明が使う前提の行" note "前提と、それが対象テーブルに対して何についての前提かの区分。" := UsedAssumption
reading_phrase vdUsedAssumptionOf (u : UsedAssumption) : "{u}が示す前提" := u.assumption
reading_phrase vdUsedAssumptionAbout (u : UsedAssumption) : "{u}が示す前提が、対象テーブルの何についての前提か（定義が無ければ値なし）" := u.about
reading_phrase vdUsedAssumptionMk (a : String × Digest) (b : Option AssumptionAbout) :
    "前提：{a}と、それが対象テーブルの何についての前提か：{b}からなる、受理された証明が使う前提の項目" := UsedAssumption.mk a b

reading_noun vdRunCoverage : "証明が及ぶ実行の範囲"
  note "増分更新の対象テーブルについて、受理された証明が、ある種類の実行（テーブルが無い状態からの実行、またはテーブルが既にある実行）のどこまでに及ぶか。前提の宣言だけから決まる。総合評価ではない。" := RunCoverage
reading_noun vdCoverageEvery : "その種類の実行すべてに及ぶ範囲" := RunCoverage.every
reading_noun vdCoverageUnderPre : "更新前の状態の前提を満たす実行に限って及ぶ範囲"
  note "その前提がどの状態で成り立つかは、宣言からは決まらない。" := RunCoverage.underPreState
reading_noun vdCoverageNothing : "何も確立していない範囲"
  note "その種類の実行で命題が成り立たない、という意味ではない。" := RunCoverage.nothing
reading_noun vdCoverageUndetermined : "確定していない範囲"
  note "受理された証明が使う前提に、定義が得られないものがある。" := RunCoverage.undetermined
reading_phrase vdCoverageOf (res : Result) (ab : List (Option AssumptionAbout)) :
    "結果：{res}と前提の区分：{ab}から決まる、証明が及ぶ範囲" := coverageOf res ab
reading_phrase vdTargetIncremental (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の対象テーブルは増分更新のノードと判定される"
  note "依存閉包の記録で対象の定義を解決し、増分実行の宣言を持つこと。解決できなければ偽。" := targetIncremental c r = true
reading_phrase vdTargetIncrementalValue (c : Checkers) (r : Flowtract.Request) :
    "{c}のもとで、{r}の対象テーブルが増分更新のノードかの判定値" := targetIncremental c r
reading_phrase vdRowCoverage (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{c}で検査した{r}における{p}の証明が及ぶ範囲（対象が増分更新でなければ値なし）" := rowCoverage c r p
reading_phrase vdObligationRow (c : Checkers) (r : Flowtract.Request) (p : PropSpec) :
    "{c}で検査した{r}における{p}の行"
  note "命題の識別、文、明示された前提、結果、未証明の理由、証拠ごとの行、受理された証明が使う前提、証明が及ぶ範囲を持つ。" := obligationRow c r p
reading_phrase vdObligationRowFor (c : Checkers) (r : Flowtract.Request) :
    "{c}で検査した{r}における命題ごとに行を作る対応" := obligationRow c r

reading_noun vdStatementCoverage : "文ごとの確立状況のまとめ"
  note "増分更新の対象テーブルについて、命題の文と種別の組ごとに、テーブルが無い状態からの実行と、既にある実行のそれぞれについて、範囲が「何も確立していない」でない行（確定していない行を含む）を並べたもの。評価ではない。" := StatementCoverage
reading_phrase vdCoverageStatement (s : StatementCoverage) : "{s}がまとめる文の識別値" := s.statement
reading_phrase vdCoverageKind (s : StatementCoverage) : "{s}がまとめる保証の種別" := s.kind
reading_phrase vdCoverageInitial (s : StatementCoverage) : "{s}のうち、対象テーブルが無い状態からの実行についての範囲が、何も確立していない範囲でない行" := s.initial
reading_phrase vdCoverageUpdate (s : StatementCoverage) : "{s}のうち、対象テーブルが既にある実行についての範囲が、何も確立していない範囲でない行" := s.update
reading_phrase vdCoveringRows (rows : List ObligationRow) (st : Digest) (k : ObligationKind) (sel : PreStateCoverage → RunCoverage) :
    "命題の行{rows}のうち、範囲を持ち、文：{st}と種別：{k}を持ち、{sel}が選ぶ種類の実行についての範囲が、何も確立していない範囲でない行のまとめ"
  note "範囲が確定していない行も含む。範囲を持つのは、対象テーブルが増分更新のノードであるときの行。" :=
  coveringRows rows st k sel
reading_phrase vdStatementCoverageOf (rows : List ObligationRow) :
    "命題の行{rows}から読み取る、文ごとの確立状況のまとめの一覧" := statementCoverageOf rows

/-! ## Satisfiability conflicts in a report -/

reading_noun vdSatEvidence : "充足可能性の食い違いに加わる証拠" note "出された命題の識別と、その証拠の行。" := SatEvidence
reading_phrase vdSatEvidenceKey (s : SatEvidence) : "{s}が出された命題の要件IDと種別" := s.key
reading_phrase vdSatEvidenceAttempt (s : SatEvidence) : "{s}の証拠の行" := s.attempt
reading_phrase vdSatEvidenceMk (k : String × ObligationKind) (a : AttemptRow) :
    "要件IDと種別{k}の命題に出された、行{a}の証拠" := SatEvidence.mk k a
reading_phrase vdSatEvidenceOf (rows : List ObligationRow) (S : AssumptionSet) (x : SatResult) :
    "命題の行{rows}のうち、前提の集合{S}について充足可能性の検査結果{x}を持つ証拠の一覧" := satEvidence rows S x
reading_phrase vdSatCandidates (rows : List ObligationRow) : "命題の行{rows}に現れる前提の集合の一覧"
  note "行ごとの明示された前提の集合と、証拠ごとの証明が使った前提の集合。" := satCandidates rows
reading_phrase vdDistinctSets (l : List AssumptionSet) : "{l}から、集合として同じものの二つ目以降を除いた並び" := distinctAssumptionSets l
reading_phrase vdConflictsOf (rows : List ObligationRow) :
    "命題の行{rows}から読み取る、前提の充足可能性の食い違いの診断の一覧"
  note "ある集合の実例と、それに含まれる集合（同じ集合を含む）の矛盾の証明が、どちらも有効と判定されている組ごとの診断。" := assumptionConflictsOf rows

/-! ## Evidence that is not counted -/

reading_noun vdUnmatched : "どの命題にも対応しない証拠の行"
  note "申告する要件IDと種別の組を持つ命題が仕様に無い証拠。判定は持たない。1 件でもあれば検証は成立しない。" := UnmatchedEvidence
reading_phrase vdUnmatchedKey (u : UnmatchedEvidence) : "{u}が申告する要件IDと種別" := u.key
reading_phrase vdUnmatchedBinding (u : UnmatchedEvidence) : "{u}に記録された来歴" := u.binding
reading_phrase vdUnmatchedArtifact (u : UnmatchedEvidence) : "{u}に記録された提出物" := u.artifact
reading_phrase vdUnmatchedCurrent (u : UnmatchedEvidence) : "{u}の来歴が今回の実行のものかの記録" := u.provenanceCurrent
reading_phrase vdUnmatchedMk (k : String × ObligationKind) (b : EvidenceBinding) (pc : Bool) (a : Artifact) :
    "申告：{k}、来歴：{b}、来歴の一致：{pc}、提出物：{a}からなる、どの命題にも対応しない証拠の行" := UnmatchedEvidence.mk k b pc a
reading_phrase vdUnmatchedOf (r : Flowtract.Request) : "{r}の証拠のうち、どの命題にも対応しないものの行の一覧" := unmatchedEvidence r

reading_noun vdUnusedReason : "不使用の理由"
  note "申告した証明目標が、今回生成した証明目標と違うときの違い方。" := UnusedReason
reading_noun vdOtherSemantics : "別の意味論についての目標という理由"
  note "申告した目標の意味論のダイジェストが、検証している版のものと違う。" := UnusedReason.otherSemantics
reading_noun vdOtherImplementation : "別の実装の版についての目標という理由"
  note "意味論のダイジェストは同じだが、成果物、依存閉包、実行設定、ソースの版のどれかが違う。" := UnusedReason.otherImplementation
reading_noun vdOtherGoal : "同じ版の別の目標という理由"
  note "実装の版は同じだが、文、種別、対象テーブル、前提のどれかが違う。" := UnusedReason.otherGoal
reading_phrase vdMismatchReason (d v : VersionIdentity) : "申告された版{d}と{v}との違いから決まる、使われなかった理由" := mismatchReason d v
reading_phrase vdGoalMismatch (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (e : ProofEvidence) :
    "{e}が申告する目標と、{s}と{v}から{p}について生成した目標の違いの理由（違わなければ値なし）"
  note "証明は使った前提から作った目標と、反例は明示された前提から作った目標と比べる。時間切れなどの申告は値なし。" :=
  declaredGoalMismatch s v p e

reading_noun vdUnused : "使われなかった証拠の行"
  note "仕様の命題に対応するが、申告した証明目標が今回生成した目標と違う証拠。命題の結果を変えず、検証の成立も妨げない。" := UnusedEvidence
reading_phrase vdUnusedKey (u : UnusedEvidence) : "{u}の対象である命題の要件IDと種別" := u.key
reading_phrase vdUnusedReasonOf (u : UnusedEvidence) : "{u}が使われなかった理由" := u.reason
reading_phrase vdUnusedDeclared (u : UnusedEvidence) : "{u}が申告した証明目標" := u.declared
reading_phrase vdUnusedBinding (u : UnusedEvidence) : "{u}が持つ来歴" := u.binding
reading_phrase vdUnusedArtifact (u : UnusedEvidence) : "{u}が持つ提出物" := u.artifact
reading_phrase vdUnusedCurrent (u : UnusedEvidence) : "{u}の来歴が今回の実行と一致するかの記録" := u.provenanceCurrent
reading_phrase vdUnusedMk (k : String × ObligationKind) (x : UnusedReason) (g : Goal) (b : EvidenceBinding) (pc : Bool) (a : Artifact) :
    "命題{k}についての、理由：{x}、申告した目標：{g}、来歴：{b}、来歴の一致：{pc}、提出物：{a}からなる使われなかった証拠の行" :=
  UnusedEvidence.mk k x g b pc a
reading_phrase vdUnusedOf (r : Flowtract.Request) : "{r}の証拠のうち、申告した目標が違うために使われなかったものの行の一覧" := unusedEvidence r

/-! ## Nodes of the closure in a report -/

reading_phrase vdNodeSupport (c : Checkers) (d : Digest) : "{c}で調べた、定義の識別値{d}のノードの対応状況"
  note "解決できない、更新方式に意味が無い、行の順序に依存する、登録簿に無い関数を呼ぶ、のどれかなら対応範囲外とその理由。" := nodeSupport c d
reading_phrase vdNodeRow (c : Checkers) (v : VersionIdentity) (nd : String × Digest) : "{c}で調べた{v}の、閉包の項目{nd}のノードの行" := nodeRow c v nd
reading_phrase vdNodeRowFor (c : Checkers) (v : VersionIdentity) : "{c}で調べた{v}の、閉包の項目ごとにノードの行を作る対応" := nodeRow c v
reading_phrase vdNodeRows (c : Checkers) (v : VersionIdentity) : "{c}で調べた{v}の、依存閉包のノードごとの行の一覧" := nodeRows c v
reading_phrase vdTypeCulprit (c : Checkers) (v : VersionIdentity) :
    "{c}で調べた{v}の依存閉包で、最初に型付けに失敗するノードの名前とその理由（無ければ値なし）"
  note "依存閉包の状態が型が合わないでなければ値なし。" := closureTypeCulprit c v

/-! ## The report -/

reading_noun vdReport : "検証の報告書"
  note "何を検証したか、検証の各条件とその成否、命題ごとの結果、パイプラインの対応状況、明示された前提、形式化されていない条件などを並べる。成否は並べた条件から読み取る。" := Report
reading_phrase vdReportTarget (x : Report) : "{x}が報告する対象テーブル名" := x.target
reading_phrase vdReportSpecDigest (x : Report) : "{x}が記録する仕様の本文の識別値" := x.specDigest
reading_phrase vdReportImpl (x : Report) : "{x}が記録する実装の識別情報" := x.impl
reading_phrase vdReportConditions (x : Report) : "{x}の条件と成否の一覧" note "終了の大分類を決める順に並ぶ。" := x.conditions
reading_phrase vdReportObligations (x : Report) : "{x}の命題ごとの行の一覧" := x.obligations
reading_phrase vdReportUnmatched (x : Report) : "{x}のどの命題にも対応しない証拠の一覧" := x.unmatched
reading_phrase vdReportUnused (x : Report) : "{x}の使われなかった証拠の一覧" := x.unused
reading_phrase vdReportRefutations (x : Report) : "{x}の形式モデル上の反例の一覧" := x.refutations
reading_phrase vdReportClosure (x : Report) : "{x}の依存閉包の対応状況" := x.closure
reading_phrase vdReportNodes (x : Report) : "{x}のノードごとの行の一覧" := x.nodes
reading_phrase vdReportFunctions (x : Report) : "{x}の関数ごとの対応表" := x.functions
reading_phrase vdReportSignatures (x : Report) : "{x}の引数と結果の型の組み合わせごとの対応表" := x.signatures
reading_phrase vdReportAssumptions (x : Report) : "{x}が挙げる明示された前提の全体" := x.assumptions
reading_phrase vdReportAssumptionRows (x : Report) : "{x}の前提ごとの行の一覧"
  note "前提、宣言したテーブル、何についての前提か、今回の検証での使用の区分を持つ。" := x.assumptionRows
reading_phrase vdReportUnformalized (x : Report) : "{x}の未形式化の条件の一覧" := x.unformalized
reading_phrase vdReportEstablished (x : Report) : "{x}では、並んだ条件がすべて成り立つと記録されている" := x.established = true
reading_phrase vdReportEstablishedValue (x : Report) : "{x}の条件がすべて成り立つかの判定値" := x.established
reading_phrase vdReportAspect (x : Report) (a : Aspect) : "{x}で、観点{a}に属する条件がすべて成り立つと記録されている" := x.aspect a = true
reading_phrase vdReportAspectValue (x : Report) (a : Aspect) : "{x}で観点{a}に属する条件がすべて成り立つかの判定値" := x.aspect a
reading_phrase vdReportFailed (x : Report) : "{x}で成り立っていない条件の一覧" := x.failed
reading_phrase vdReportExitReason (x : Report) : "{x}の終了の理由である条件（成立なら値なし）"
  note "報告書の並び順で最初に成り立たない条件。" := x.exitReason
reading_phrase vdReportConflicts (x : Report) : "{x}の、証明対反例の食い違いの診断の一覧" := x.conflicts
reading_phrase vdReportAssumptionConflicts (x : Report) : "{x}の、前提の充足可能性の食い違いの診断の一覧" := x.assumptionConflicts
reading_phrase vdReportStatementCoverage (x : Report) : "{x}の、文ごとの確立状況のまとめの一覧" := x.statementCoverage
reading_phrase vdReportAssumptionsWith (x : Report) (u : AssumptionUse) : "{x}で、使用の区分が{u}である明示された前提の一覧" := x.assumptionsWith u

/-! ## Round 2 (E5-C2): the fields of a row of a proposition, and partial applications -/

reading_noun vdObligationRowWord : "命題の報告の行"
  note "報告書の、命題 1 つの行。命題の識別、文、明示された前提、結果、未証明の理由、証拠ごとの行、受理された証明が使う前提、増分更新の対象なら証明の及ぶ範囲。" := ObligationRow
reading_phrase vdObRowKey (o : ObligationRow) : "{o}の命題の識別子" := o.key
reading_phrase vdObRowStatement (o : ObligationRow) : "{o}の文の識別値" := o.statement
reading_phrase vdObRowAssumptions (o : ObligationRow) : "{o}の明示された前提" := o.assumptions
reading_phrase vdObRowResult (o : ObligationRow) : "{o}の示す結果" := o.result
reading_phrase vdObRowReasons (o : ObligationRow) : "{o}の未証明の理由の一覧" := o.reasons
reading_phrase vdObRowAttempts (o : ObligationRow) : "{o}の証拠の行の一覧" := o.attempts
reading_phrase vdObRowUsed (o : ObligationRow) : "{o}の受理された証明の使う前提"
  note "結果が証明済みのときだけ空でない。前提それぞれに、対象テーブルに対して何についての前提かを添える。" := o.used
reading_phrase vdObRowCoverage (o : ObligationRow) : "{o}の証明の及ぶ範囲"
  note "対象が増分更新のノードのときだけ値がある。" := o.coverage
reading_phrase vdObRowCarriesSat (o : ObligationRow) (a : AttemptRow) (S : AssumptionSet) (x : SatResult) :
    "{o}の証拠の行{a}が前提の集合{S}について充足可能性の検査結果{x}を持つかの判定値"
  note "明示された前提の集合が S と同じで、明示された前提についての検査結果が x であるか、証明が使った前提の集合が S と同じで、使った前提についての検査結果が x であり、かつ、その行の判定が検査の事実から決まる判定であること。" := o.carriesSat a S x
reading_phrase vdObRowConflict (o : ObligationRow) : "{o}の、証明対反例の食い違いの診断（無ければ値なし）"
  note "検査を通った証明と反証の判定の証拠の両方があるときだけ値がある。" := o.conflict
reading_phrase vdPropSpecKeyFn : "検証対象の命題からその要件IDと種別を求める関数" := PropSpec.key
reading_phrase vdAsDenoteAt (E : Elab) (as : AssumptionSet) : "入力データが{E}のもとで前提{as}を満たすという条件"
  note "入力データについて、どの前提にも要件ライブラリの定義があり、その定義が成り立つこと。" := asDenote E as
end Flowtract.Words
