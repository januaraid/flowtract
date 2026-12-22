import Flowtract.Traceability

/-! # Flowtract.Words.Status — words for the states of proof the catalog shows from saved results

Each entry is written after reading its definition in `formal/Flowtract/Verify/Status.lean`.
The result of a proposition recorded in a saved result (`Verify.Status.Verdict`) is a different
type from the verdict on one piece of evidence (`Flowtract.Verdict`), and its words differ. -/

namespace Flowtract.Words
open Flowtract Flowtract.Verify.Status

/-! ## Results and states -/

reading_noun vsVerdict : "記録された命題の結果"
  note "保存した検証結果に記録された、形式命題 1 つの結果。証明済み、未証明、反例あり（確認済みの反例）のどれか。" := Verify.Status.Verdict
reading_noun vsVerdictProved : "証明済みという記録" := Verify.Status.Verdict.proved
reading_noun vsVerdictNotProved : "未証明という記録" := Verify.Status.Verdict.notProved
reading_noun vsVerdictCounterexample : "反例ありという記録" := Verify.Status.Verdict.counterexample
reading_noun vsState : "証明状況"
  note "条件または要件の、保存した結果から求めた状況。証明済み、証明済み・未形式化あり、未証明、反例あり、未形式化のどれか。" := State
reading_noun vsStateProved : "証明済みの状況" := State.proved
reading_noun vsStateProvedWith : "証明済み・未形式化ありの状況"
  note "命題はすべて証明済みで、命題の無い条件がある。" := State.provedWithUnformalized
reading_noun vsStateNotProved : "未証明の状況" := State.notProved
reading_noun vsStateCounterexample : "反例ありの状況" := State.counterexample
reading_noun vsStateUnformalized : "未形式化の状況" note "命題が 1 つも無い。" := State.unformalized
reading_phrase vsConditionStatus (vs : List Verify.Status.Verdict) : "命題の結果{vs}から決まる条件の証明状況"
  note "命題が無ければ未形式化。反例ありの命題があれば反例あり。なければ、未証明の命題があれば未証明。すべて証明済みなら証明済み。" := conditionStatus vs
reading_phrase vsRequirementStatus (cs : List (List Verify.Status.Verdict)) : "条件ごとの命題の結果{cs}から決まる要件の証明状況"
  note "命題が 1 つも無ければ未形式化。反例ありの命題があれば反例あり。なければ、未証明の命題があれば未証明。すべて証明済みで命題の無い条件があれば証明済み・未形式化あり。それ以外は証明済み。" := requirementStatus cs

/-! ## What has to be confirmed of the real environment -/

reading_noun mcEntry : "報告が挙げる前提" note "検証の報告が外部の前提として挙げる 1 件。種類、文、関わるテーブルを持つ。" := Verify.ModelConditions.Entry
reading_noun mcTopic : "確認する事実の種類" note "実行環境について確認する事実の種類。知らない文は「その他」として、その文のまま持つ。" := Verify.ModelConditions.Topic
reading_phrase mcEntryText (e : Verify.ModelConditions.Entry) : "{e}に書かれた文" := e.text
reading_phrase mcEntryTables (e : Verify.ModelConditions.Entry) : "{e}の関わるテーブル" := e.tables
reading_noun mcItem : "まとめた項目" note "同じ事実についての前提を 1 つにまとめたもの。" := Verify.ModelConditions.Item
reading_phrase mcItemTopic (i : Verify.ModelConditions.Item) : "{i}の事実" := i.topic
reading_phrase mcItemSources (i : Verify.ModelConditions.Item) : "{i}に残したもとの文" := i.sources
reading_phrase mcItemTables (i : Verify.ModelConditions.Item) : "{i}の関わるテーブル" := i.tables
reading_phrase mcTopicOf (e : Verify.ModelConditions.Entry) : "{e}が述べる事実" := Verify.ModelConditions.topicOf e
reading_phrase mcItemsOf (es : List Verify.ModelConditions.Entry) : "前提の一覧{es}を事実ごとに 1 項目にまとめたもの" := Verify.ModelConditions.itemsOf es
reading_noun mcReadingTopics : "読み取りが挙げる前提の文と、それが述べる事実の表" := Verify.ModelConditions.readingTopics

/-! ## Counts -/

reading_noun vsBreakdown : "条件の状況別の数" note "証明済み、未証明、反例あり、未形式化の条件の数。" := Breakdown
reading_phrase vsBreakdownProved (b : Breakdown) : "{b}の証明済みの条件の数" := b.proved
reading_phrase vsBreakdownNotProved (b : Breakdown) : "{b}の未証明の条件の数" := b.notProved
reading_phrase vsBreakdownCounterexample (b : Breakdown) : "{b}の反例ありの条件の数" := b.counterexample
reading_phrase vsBreakdownUnformalized (b : Breakdown) : "{b}の未形式化の条件の数" := b.unformalized
reading_phrase vsBreakdownOf (cs : List (List Verify.Status.Verdict)) : "条件ごとの命題の結果{cs}から数えた、条件の状況ごとの数" := breakdown cs
reading_noun vsMark : "条件の印"
  note "条件を数えるときの区別。証明済み、未証明、反例あり、未形式化、形式化済み（命題はあるが、現在の対象についての検証結果が無い）のどれか。証明が外部の処理の契約を前提とする証明済みは、別の印である。" := Mark
reading_phrase vsMarksOf (formal : List Bool) (x : Option RequirementState) : "状況{x}（無ければ、形式命題の有無の並び{formal}）から決まる、条件ごとの印の並び"
  note "状況が無ければ、形式命題のある条件は形式化済み、無い条件は未形式化になる。" := marksOf formal x
reading_noun vsGoalBreakdown : "下にある条件の印ごとの数"
  note "目的・目標・手段の下にある条件を、印（証明済み、未証明、反例あり、未形式化、形式化済み）ごとに数えたもの。目的や目標そのものの状況は含まない。" := GoalBreakdown
reading_phrase vsGoalBreakdownProved (b : GoalBreakdown) : "{b}の証明済みの条件の数" := b.proved
reading_phrase vsGoalBreakdownNotProved (b : GoalBreakdown) : "{b}の未証明の条件の数" := b.notProved
reading_phrase vsGoalBreakdownCounterexample (b : GoalBreakdown) : "{b}の反例ありの条件の数" := b.counterexample
reading_phrase vsGoalBreakdownUnder (b : GoalBreakdown) : "{b}の証明済みの条件のうち契約を前提とするものの数" := b.underContracts
reading_phrase vsGoalBreakdownTotal (b : GoalBreakdown) : "{b}の数の合計" := b.total
reading_phrase vsGoalBreakdownOf (marks : Catalog.ItemRef → List Mark) (refs : List Catalog.ItemRef) :
    "要件の参照{refs}が指す要件の条件を、{marks}で求めた印ごとに、同じ要件の条件は 1 度だけ数えたもの" := goalBreakdown marks refs

/-! ## The end of a saved run -/

reading_noun vsRunKind : "保存した実行の終わり方"
  note "通常の終わり（終了コード 0 か 1）、入力の不備、対応範囲外、証拠の矛盾、中断、処理の失敗、誤用、分からない終わり方のどれか。" := RunKind
reading_noun vsRunKindNormal : "通常の終わり方" note "終了コード 0 か 1。" := RunKind.normal
reading_noun vsRunKindConflicting : "証拠の矛盾による終わり方" note "終了コード 5、理由のコード evidenceConsistent。" := RunKind.conflictingEvidence
reading_noun vsRunKindInterrupted : "資源の上限による中断" note "終了コード 5、理由のコード timeLimit か memoryLimit。" := RunKind.interrupted
reading_noun vsRunKindInvalid : "入力の不備による終わり方" note "終了コード 3。" := RunKind.invalidInput
reading_noun vsRunKindAnomaly : "処理の失敗による終わり方" note "それ以外の終了コード 5。" := RunKind.technicalAnomaly
reading_phrase vsRunKindOf (e : Nat) (c : String) : "終了コード：{e}と理由のコード：{c}から決まる実行の終わり方" := runKind e c

/-! ## Records and present propositions -/

reading_noun vsRecorded : "命題の記録"
  note "保存した結果に記録された、命題 1 つの識別子、種類、属する要件と条件、文の名前と識別値（正常実行の命題には無い）、前提（先頭にスキーマの前提が並ぶことがある）、結果。" := Recorded
reading_phrase vsRecordedResult (x : Recorded) : "{x}の記録した結果" := x.result
reading_noun vsPresentProp : "現在の命題の識別"
  note "コンパイル済みのプロジェクトから検証と同じ方法で求めた、命題 1 つの識別子、種類、属する要件、同じ条件に属する命題の一覧、文の名前と識別値（正常実行の命題には無い）、前提。" := PresentProp
reading_phrase vsPresentPropOf (ref : Lean.Name → String × String) (s : Spec.System) (r : Spec.Requirement) (c : Spec.Condition) (p : Spec.Proposition) :
    "{s}の{r}の{c}の命題としての{p}の、{ref}で求めた現在の識別" := PresentProp.of ref s r c p
reading_phrase vsRecordedMatches (x : Recorded) (p : PresentProp) : "{x}が{p}についての記録である"
  note "識別子、種類、要件、属する条件（同じ条件に属する命題の一覧）が同じで、文の名前と識別値が同じ（識別値が求められなければ一致しない）で、前提が同じ（記録の並びが、実行がすべての命題に置くスキーマの前提に続いて、現在の前提と順序どおり同じで、現在の前提の識別値がすべて求められていること）。" := x.matches p = true
reading_phrase vsVerdictFor (recs : List Recorded) (p : PresentProp) : "記録の一覧{recs}にある、{p}についての記録の結果（無ければ値なし）" := verdictFor recs p
reading_noun vsRecordedSystem : "要件体系の記録"
  note "保存した結果に記録された、命題とその結果（作成者の命題に続けて正常実行の命題）、命題の無い条件。" := RecordedSystem
reading_phrase vsRecordedSystemProps (x : RecordedSystem) : "{x}の命題の記録の一覧" := x.propositions
reading_phrase vsStructureMatches (x : RecordedSystem) (r : Spec.Requirement) : "{r}の形が{x}の記録と同じである"
  note "命題（識別子、種類）の並びと、命題ごとの、同じ条件に属する命題の一覧が、記録と同じ。命題の無い条件は比べない。" := structureMatches x r = true

/-! ## States of requirements and of a requirement system -/

reading_noun vsConditionState : "条件の証明状況の記録" note "条件の名前、状況、命題ごとの結果。" := ConditionState
reading_phrase vsConditionStateProps (c : ConditionState) : "{c}の命題ごとの結果" := c.propositions
reading_noun vsRequirementState : "要件の証明状況の記録" note "要件の識別子、状況、条件の状況ごとの数、条件ごとの状況。" := RequirementState
reading_phrase vsRequirementStateId (x : RequirementState) : "{x}の要件の識別子" := x.id
reading_phrase vsRequirementStateConditions (x : RequirementState) : "{x}の条件ごとの状況" := x.conditions
reading_phrase vsAssumptionsMatch (stated present : List (String × String)) : "記録された前提{stated}が、現在の前提{present}と一致するかの判定" := assumptionsMatch stated present
reading_phrase vsRequirementStateContracts (x : RequirementState) : "{x}の状況が前提とする外部の処理の契約の一覧" := x.contracts
reading_phrase vsRecordedSystemContracts (x : RecordedSystem) : "{x}の結果が頼る外部の処理の契約の一覧" := x.contracts
reading_phrase vsRequirementStateOf (x : RecordedSystem) (ref : Lean.Name → String × String) (s : Spec.System) (r : Spec.Requirement) :
    "{x}の記録から、識別の求め方{ref}で求めた、{s}の{r}の証明状況（求められなければ値なし）"
  note "要件の形が記録と同じで、すべての命題にその命題についての記録があるときだけ求める。" := requirementState x ref s r
reading_phrase vsRequirementsBelow (goals : List Catalog.Purpose) (id : String) : "{goals}のうち識別子{id}の項目とその下の項目が挙げる要件の参照の一覧"
  note "同じ要件は 1 度だけ。Flowtract が加える正常実行の要件は入れない。" := requirementsBelow goals id
reading_noun vsStates : "要件体系の証明状況"
  note "要件ごとの状況と正常実行の結果、通常でない実行の終わり方、または状況を求められない理由のどれか。" := States
reading_phrase vsStatesStates (rs : List RequirementState) (n : Option Verify.Status.Verdict) : "要件ごとの状況：{rs}と正常実行の結果：{n}" := States.states rs n
reading_phrase vsStatesAbnormal (k : RunKind) : "実行が{k}で終わったため状況が無いこと" := States.abnormal k
reading_phrase vsStatesOf (k : RunKind) (x : RecordedSystem) (ref : Lean.Name → String × String) (s : Spec.System) :
    "{k}で終わった実行の記録{x}から、識別の求め方{ref}で求めた、{s}の証明状況（求められなければその理由）"
  note "通常の終わり方で、現在のすべての要件（作成者の要件と、Flowtract が加える正常実行の要件）の形が記録と同じで、すべての命題にその命題についての記録があるときだけ、要件ごとの状況を求める。" := statesOf k x ref s

reading_noun vsChangeMoved : "別の条件に移ったという違い" note "要件が違うか、読めた文について、条件の位置も文も違うか、今の文が、保存したときは別の条件の文だった。" := ChangeKind.moved
reading_phrase vsChangeOf (o : List String) (x : Recorded) (t : Verify.PropositionText) : "記録{x}と現在の所属{t}の、条件についての違い（別の条件の文として記録されたもの：{o}、無ければ値なし）"
  note "別の条件に移った、条件の位置が変わった、条件の文が変わった、文を読めないので移ったかどうか分からない、のどれか。" := changeOf o x t
reading_phrase vsRecordedRequirementOf (x : Recorded) : "記録{x}が示す要件の識別子" := x.requirement
reading_phrase vsRecordedCondition (x : Recorded) : "記録{x}が示す条件の名前" := x.condition
reading_phrase vsRecordedWords (x : Recorded) : "記録{x}が示す条件の文（無ければ値なし）" := x.words
reading_phrase vsTextCondition (t : Verify.PropositionText) : "所属の記述{t}が示す条件の文" := t.condition
reading_noun vsNotReadText : "読めない文の代わりに置く決まった文" note "文字列として書かれていないため、検証器が読まなかった文。" := Spec.notReadText
reading_phrase vsRecordsOf (x : RecordedSystem) (id : String) : "{x}のうち要件{id}についての記録（命題の記録の一覧と、命題の無い条件の記録の一覧の組）" := recordsOf x id
reading_noun vsRecordedRequirement : "要件の過去の記録" note "保存した結果が要件 1 つについて記録した、状況、条件の状況ごとの数、条件ごとの文と状況と命題の結果。" := RecordedRequirement
reading_phrase vsRecordedRequirementFn (x : RecordedSystem) (id : String) : "{x}から作った、要件{id}の過去の記録（作れなければ値なし）"
  note "その要件の記録だけから作る。条件の名前が位置 1 から順にそろっていなければ値なし。" := recordedRequirement x id
reading_phrase vsRecordedRequirementState (x : RecordedRequirement) : "{x}の状況" := x.state
reading_phrase vsRecordedRequirementConditions (x : RecordedRequirement) : "{x}の条件ごとの記録" := x.conditions
reading_noun vsRecordedCondition' : "条件の過去の記録" note "保存したときの条件の名前と文、状況、命題ごとの記録。" := RecordedCondition
reading_phrase vsRecordedConditionProps (c : RecordedCondition) : "{c}の命題ごとの記録" := c.propositions
reading_noun vsUnusable : "使えない保存ファイル" note "別の版の形式で書かれた保存結果のファイル。ファイル名、名前を挙げた対象、理由。" := Unusable
reading_phrase vsUnusableStates (u : Unusable) (t : String) : "{u}だけが挙げた対象{t}についてカタログが持つ内容" note "状況は無く、有効性は確認できないとする。" := u.states t
reading_noun vsPropositionText : "命題の所属の記述" note "命題と、それが属する要件と条件。条件は、要件の識別子と位置で決まる名前で指す。文は表示のためだけに持つ。" := Verify.PropositionText
reading_phrase vsPropositionTexts (s : Spec.System) : "{s}の命題の所属の一覧"
  note "作成者の命題と、それぞれが属する要件と条件。" := Verify.propositionTexts s
reading_phrase vsPropositionTextProposition (t : Verify.PropositionText) : "所属の記述{t}が指す命題" := t.proposition
reading_phrase vsPropositionTextRequirement (t : Verify.PropositionText) : "所属の記述{t}が示す要件の識別子" := t.requirement
reading_phrase vsPropositionTextLabel (t : Verify.PropositionText) : "所属の記述{t}が示す条件の名前" := t.label
reading_phrase vsKindName (k : ObligationKind) : "種類{k}を報告に書く名前" := Verify.kindName k
reading_phrase vsConditionLabel (r : String) (k : Nat) : "要件{r}の位置{k}（先頭が位置 0）の条件の名前" note "要件の識別子、#、1 から数えた位置。" := Spec.conditionLabel r k

/-! ## Targets -/

reading_noun vsTargetStates : "対象の証明状況" note "対象、保存した結果と現在の対象との照合結果、要件体系の証明状況。" := TargetStates
reading_phrase vsTargetStatesTarget (t : TargetStates) : "{t}の対象テーブル名" := t.target
reading_phrase vsTargetStatesCorrespondence (t : TargetStates) : "{t}の対応" := t.correspondence
reading_phrase vsTargetStatesStates (t : TargetStates) : "{t}の状況" := t.states
reading_phrase vsPresentKnown (ts : List TargetStates) : "{ts}のうち、保存した結果が現在の対象と一致する対象の要件の状況（対象と組にしたもの）" := presentKnown ts
reading_phrase vsStateOf (known : List (String × RequirementState)) (r : Catalog.ItemRef) : "{known}にある{r}の要件の証明状況の記録（無ければ値なし）" := stateOf known r
reading_noun vsHeadline : "概要の最初の文"
  note "対象 1 つについて、概要で最初に示す結論。証明済み、未証明あり、反例あり、形式化された条件なし、通常でない終わり方、状況を求められない、再検証が必要、確認できない、のどれか。" := Headline
reading_phrase vsHeadlineAbnormal (k : RunKind) : "実行が{k}で終わったことを述べる文" := Headline.abnormal k
reading_noun vsHeadlineAllProved : "形式化済みの条件がどれも証明済みという文" := Headline.allProved
reading_noun vsCorrespondence : "照合結果" note "保存した検証結果と現在の対象との対応。一致する、再検証が要る、確認できない、のどれか。検証の結果とは別の情報である。" := Verify.Saved.Correspondence
reading_phrase vsHeadlineOf (c : Verify.Saved.Correspondence) (e : Bool) (d : ColumnsState) (st : States) : "照合結果{c}、検証が成立したか{e}、出力の列の違い{d}、状況{st}から決まる、概要の最初の文" := headline c e d st
reading_phrase vsVerdictsIn (rs : List RequirementState) : "要件の状況の一覧{rs}に現れる命題ごとの結果の並び" := verdictsIn rs

/-! ## Classes of the premises in a saved result -/

reading_noun vsUse : "前提の使われ方の分類"
  note "保存した実行の報告が前提に付けた分類。証明が使った（外で確かめる前提）、この実行の証明は使わなかった、使ったかどうか決められない、のどれか。「使った」は論理的に必要という意味ではない。" := Use
reading_noun vsUseUsed : "証明が使ったという扱い" := Use.used
reading_noun vsUseUnused : "この実行の証明は使わなかったという扱い" := Use.unused
reading_noun vsUseUndetermined : "使ったかどうか決められないという扱い" := Use.undetermined
reading_phrase vsRecordedSystemUses (x : RecordedSystem) : "{x}の前提ごとの使われ方の一覧" := x.uses
reading_phrase vsAssumptionUse (rec : RecordedSystem) (a : String × String) : "{rec}にある、名前と識別値が{a}に等しい前提の使われ方の分類（無ければ値なし）" := Verify.Status.assumptionUse rec a
reading_phrase vsPremisesUse (rec : RecordedSystem) (ref : Lean.Name → String × String) (s : Spec.System) (p : Spec.Proposition) : "{s}の共通の前提と{p}の前提を順に、名前を{ref}で求めて並べ、それぞれに{rec}にある使われ方の分類（無ければ値なし）を添えた一覧" := Verify.Status.premisesUse rec ref s p

end Flowtract.Words
