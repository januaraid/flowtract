import Flowtract.Verify.SavedColumns
import Flowtract.Traceability

/-! # Flowtract.Words.Verify — words for the definitions of a verification run, its counterexamples, certificates and saved results -/

namespace Flowtract.Words
open Flowtract Flowtract.Sql Flowtract.Pipeline

/-! ## The model of a run (`Flowtract.Verify`) -/

reading_phrase vvModelInputs (m : Verify.Model) : "{m}が宣言する外部入力テーブルの一覧"
  note "外部入力テーブルごとの、宣言されたスキーマ（列の名前、型、モードなど）。" := m.inputs
reading_phrase vvModelNodes (m : Verify.Model) : "{m}の依存閉包のノード一覧"
  note "依存の順に並べた、ノードの名前と形式モデルでの定義の組。各ノードはテーブルか論理ビューかを区別する。" := m.nodes
reading_phrase vvModelTarget (m : Verify.Model) : "{m}の対象の名前"
  note "検証の対象のテーブル、または論理ビューの名前。" := m.target
reading_phrase vvModelMk (t : String) (i : List Schema.Table) (n : List (String × ClosureNode Query)) :
    "対象：{t}、外部入力テーブルの宣言：{i}、ノード：{n}からなる形式モデル" := Verify.Model.mk t i n
reading_phrase vvCoreEnv (ctx : Ctx) : "中核の関数登録簿と{ctx}からなる評価環境"
  note "証明目標が使う評価環境。関数は製品の中核の関数登録簿のもの、実行時の文脈は与えたもの。" := Verify.coreEnv ctx
reading_phrase vvModelRun (c : Ctx) (m : Verify.Model) (db : Database) :
    "評価器が{c}のもとで計算した、{db}に対する{m}の実行結果（計算しない形なら値なし）"
  note "テーブルだけの閉包を、ノードの順に評価器で実行して、対象のテーブルを取り出したもの。論理ビュー、増分更新、ORDER BY・LIMIT などは計算せず値なし。値ありなら、その結果はモデルが許す結果である（Model.run_sound）。" := Verify.Model.run c m db
reading_phrase vvRunPrograms (c : Ctx) (ns : List (String × NodeProgram Query)) (db : Database) :
    "評価器が{c}のもとで{db}に対して{ns}を順に実行した結果のデータ（計算しない形なら値なし）"
  note "各ノードを、そのクエリについて計算した出力で置き換える。ある行がエラーになると計算されれば失敗。増分更新のノード、ORDER BY や LIMIT のあるクエリ、参照元のテーブルが無いとき、結果を計算しない式があるときは値なし。" := Verify.runPrograms c ns db
reading_phrase vvTablesOf (ns : List (String × ClosureNode Query)) : "{ns}をテーブルの定義として並べたもの（論理ビューがあれば値なし）"
  note "閉包のノードがすべてテーブルなら、その定義の並び。論理ビューが 1 つでもあれば値なし。" := Verify.tablesOf ns
reading_noun vvCxCtx : "反例の計算に使う固定の実行時の文脈"
  note "時刻 0、タイムゾーン UTC、利用者なし、パラメータなし。中核の関数登録簿の関数は、どれも文脈を読まない。" := Verify.cxCtx
reading_phrase vvInputRowB (t : Schema.Table) (r : Row) : "{r}は{t}の宣言に合う行であると計算される"
  note "値のモデルの列をちょうど、その型の値で持ち、REQUIRED と宣言された列の位置に NULL を持たないことを計算した判定が真であること。" := Verify.inputRowB t r = true

/-! ## Counterexamples (`Flowtract.Verify.Counterexample`) -/

reading_phrase vvCxOutcome (cx : Verify.Counterexample) : "{cx}が提示する実行結果"
  note "反例のデータが、モデルの実行の結果として示すもの。対象のテーブルを返す成功、または失敗など。" := cx.outcome
reading_phrase vvCxDb (cx : Verify.Counterexample) : "{cx}が表す入力データ"
  note "名前で挙げたテーブルはその内容を持ち、挙げていない名前のテーブルは存在しない。" := cx.db
reading_phrase vvCxInputs (cx : Verify.Counterexample) : "{cx}が挙げる入力テーブルの名前と内容の一覧"
  note "宣言された外部入力テーブルそれぞれの名前と内容。内容は値のモデルでの行（値の意味論が扱う列だけを宣言の順に並べたもの）。" := cx.inputs
reading_phrase vvCxCause (cx : Verify.Counterexample) : "{cx}が述べる失敗の原因（述べていなければ値なし）"
  note "書いた場合、その内容は反例の命題の一部になり、カーネルが確かめる。書かなければ、原因については何も主張しない。" := cx.cause
reading_phrase vvCxNote (cx : Verify.Counterexample) : "{cx}の作成者の覚え書き"
  note "説明のための文。Flowtract はその内容を確かめない。" := cx.note
reading_phrase vvCxMk (i : List (String × Table)) (o : Outcome Table) (n : String) (c : Option Verify.Cause) :
    "入力：{i}、提示する結果：{o}、覚え書き：{n}、原因：{c}からなる反例のデータ" := Verify.Counterexample.mk i o n c
reading_phrase vvCxPresents (m : Verify.Model) (as : List AssumptionDef) (cx : Verify.Counterexample) :
    "{cx}は、{m}と前提{as}について、反例の候補として確かめる条件をすべて満たす"
  note "(1) 挙げるテーブルが宣言された外部入力テーブルで、同じ名前を 2 回挙げていない。(2) その入力が宣言に合い（REQUIRED の列に NULL が無いことを含む）、並べた前提をすべて満たす。(3) 提示した結果は、ある実行時の文脈でモデルがその入力に許す結果である。(4) 失敗の原因を述べていれば、提示した結果が失敗で、その原因がモデルの上で成り立つ。" := cx.Presents m as
reading_phrase vvCxCaused (m : Verify.Model) (cx : Verify.Counterexample) (c : Verify.Cause) :
    "{c}は、{cx}の入力の上で{m}が失敗する原因として成り立つ"
  note "閉包がテーブルだけからなり、ある実行時の文脈で、原因のノードより前のノードが成功して実行でき、その後のデータで、原因のノードのクエリ（ORDER BY も LIMIT も無い）の参照元のテーブルが述べた行を持ち、述べた箇所がその行で述べたエラーを許すこと。呼び出しを述べた場合は、その箇所の式の中のその関数の呼び出しが、述べた引数の値でそのエラーになり、式の中のどの呼び出しも引数の数がシグネチャに合うこと。失敗を許す原因がほかに無いことは述べない。" := cx.Caused m c
reading_phrase vvCxCauseHolds (m : Verify.Model) (cx : Verify.Counterexample) :
    "{cx}が述べる失敗の原因は、提示した結果が失敗であることと合わせて、{m}の上で成り立つ"
  note "原因を述べていないデータについては、何も求めない（そのとき常に成り立つ）。述べていれば、提示した結果が失敗で、その原因がモデルの上で成り立つこと（Counterexample.Caused）。" := cx.CauseHolds m
reading_phrase vvCxToTree (cx : Verify.Counterexample) : "{cx}を書いた木"
  note "テーブルの名前、すべての行のすべての値、提示する結果、覚え書き、述べた原因を、数・文字列・並びだけで書いたもの。木が同じ 2 つのデータは同じデータである（toTree_injective）。" := cx.toTree
reading_phrase vvCxCauseChecks (m : Verify.Model) (cx : Verify.Counterexample) :
    "{cx}が述べる失敗の原因は、{m}について評価器で成り立つと計算される"
  note "原因を述べていなければ真。述べていれば、提示した結果が失敗で、閉包がテーブルだけからなり、評価器が原因の成立を計算すること。真なら CauseHolds が成り立つ。偽は何も意味しない。" := cx.causeChecks m = true
reading_phrase vvCxCauseChecksValue (m : Verify.Model) (cx : Verify.Counterexample) :
    "{cx}が述べる失敗の原因が{m}について成り立つかの、評価器による判定" := cx.causeChecks m
reading_phrase vvCxConforms (m : Verify.Model) (cx : Verify.Counterexample) :
    "{cx}の入力は、{m}の外部入力テーブルの宣言に合うと計算される"
  note "宣言されたどのテーブルもデータにあり、どの行も値のモデルの列をちょうど、その型の値で持ち、REQUIRED の列の位置に NULL を持たないと計算されること。" := cx.conforms m = true
reading_phrase vvCxConformsValue (m : Verify.Model) (cx : Verify.Counterexample) :
    "{cx}の入力が{m}の外部入力テーブルの宣言に合うかの判定" := cx.conforms m
reading_phrase vvCxRuns (m : Verify.Model) (cx : Verify.Counterexample) :
    "{cx}は、{m}について、評価器が計算した結果と一致する反例の候補であると判定される"
  note "挙げるテーブルが宣言された外部入力テーブルで重複が無く、入力が宣言に合い、提示した結果が評価器 Model.run の計算した結果と同じで、述べた原因が成り立つと計算されること。真なら、前提なしの Presents が成り立つ。偽は何も意味しない。" := cx.runs m = true
reading_phrase vvCxRunsValue (m : Verify.Model) (cx : Verify.Counterexample) :
    "{cx}が{m}について評価器の計算と一致する反例の候補かの判定" := cx.runs m
reading_phrase vvCxFails (m : Verify.Model) (cx : Verify.Counterexample) :
    "{cx}は、{m}について、述べた原因による失敗を示す反例の候補であると判定される"
  note "テーブルの名前、宣言、スキーマは Counterexample.runs と同じで、提示した結果が失敗、原因が述べられていて、その原因が成り立つと計算されること。実行全体の評価器が失敗を計算することは求めない。" := cx.fails m = true
reading_phrase vvCxFailsValue (m : Verify.Model) (cx : Verify.Counterexample) :
    "{cx}が{m}について述べた原因による失敗を示す候補かの判定" := cx.fails m
reading_phrase vvPostRefutes (m : Verify.Model) (rd : ReqDef) (as : List AssumptionDef) (cx : Verify.Counterexample) :
    "{cx}は、前提{as}のもとでの、{m}の{rd}についての事後条件への反例である"
  note "反例の候補として確かめる条件（Presents）がすべて成り立ち、提示した結果がテーブルを返す成功で、そのテーブルが要件の文の条件を満たさないこと。形式モデルの上の反例であり、実際の BigQuery で再現したことは述べない。" := Verify.postRefutes m rd as cx
reading_phrase vvRunRefutes (m : Verify.Model) (as : List AssumptionDef) (cx : Verify.Counterexample) :
    "{cx}は、前提{as}のもとでの、{m}の正常実行への反例である"
  note "反例の候補として確かめる条件（Presents）がすべて成り立ち、提示した結果が成功でない（形式意味論の実行時エラーによる失敗、または停止しない実行）こと。成功の保証の命題への反例でもある。形式モデルの上の反例である。" := Verify.runRefutes m as cx
reading_phrase vvCertPostRefutes (T : Verify.Tree) (rd : ReqDef) (as : List AssumptionDef) (C : Verify.Tree) :
    "木が{T}に等しいどのモデルと木が{C}に等しいどの反例のデータについても、そのデータは前提{as}のもとでの{rd}についての事後条件への反例である"
  note "検査のプログラムがカーネルに問う形の命題。木が同じモデルもデータも高々 1 つなので、モデルとデータの木について述べれば、事後条件への反例の命題そのものである。" := Verify.certPostRefutes T rd as C
reading_phrase vvCertRunRefutes (T : Verify.Tree) (as : List AssumptionDef) (C : Verify.Tree) :
    "木が{T}に等しいどのモデルと木が{C}に等しいどの反例のデータについても、そのデータは前提{as}のもとでの正常実行への反例である"
  note "検査のプログラムがカーネルに問う形の命題。木が同じモデルもデータも高々 1 つなので、モデルとデータの木について述べれば、正常実行への反例の命題そのものである。" := Verify.certRunRefutes T as C

/-! ## The cause of a failing run -/

reading_noun vvCause : "失敗の原因"
  note "失敗する実行の原因として述べる 1 つ。どのノードのクエリの、どの箇所が（WHERE の条件か SELECT の何番目の式か）、参照元のテーブルのどの行で、どの種類のエラーになるか。任意で、その箇所の中のどの関数呼び出しが、どの引数の値でそのエラーになるか。ほかの行や箇所が失敗しないことは述べない。" := Verify.Cause
reading_phrase vvCauseNode (c : Verify.Cause) : "{c}のノードの名前" := c.node
reading_phrase vvCausePart (c : Verify.Cause) : "{c}の失敗する箇所"
  note "WHERE の条件、またはSELECT の式の並びの何番目か。" := c.part
reading_phrase vvCauseRow (c : Verify.Cause) : "{c}の失敗する行"
  note "原因のノードのクエリの参照元のテーブルの行（値のモデルでの行）。" := c.row
reading_phrase vvCauseError (c : Verify.Cause) : "{c}のエラーの種類" := c.error
reading_phrase vvCauseCall (c : Verify.Cause) : "{c}が述べる関数呼び出しと引数の値（述べていなければ値なし）" := c.call
reading_phrase vvCauseMk (n : String) (p : ErrorPart) (r : Row) (e : SqlError) (x : Option (FnRef × List Value)) :
    "ノード{n}の箇所{p}が行{r}でエラー{e}になるという原因（関数呼び出し：{x}）" := Verify.Cause.mk n p r e x
reading_phrase vvCauseAt (c : Ctx) (cause : Verify.Cause) (ns : List (String × NodeProgram Query)) (db : Database) :
    "{cause}が、{c}のもとで{db}から{ns}を順に実行したときに成り立つかの、評価器による判定"
  note "原因のノードより前のノードは評価器が計算した出力で置き換え、原因のノードで、参照元のテーブルが述べた行を持ち、述べた箇所（と呼び出し）がその行で述べたエラーになると計算されるか。真なら原因は成り立つ（causeAt_sound）。偽は何も意味しない。" := Verify.causeAt c cause ns db

/-! ## Trees (`Flowtract.Verify.Tree`) -/

reading_noun vvTree : "検査用の木"
  note "数・文字列・並びだけで書いた値。モデル、要件体系、反例のデータを、Lean の項として書き下ろすのが自明な形に写した先。" := Verify.Tree
reading_phrase vvTreeNode (cs : List Verify.Tree) : "{cs}を順に並べた木" := Verify.Tree.node cs
reading_phrase vvTreeStr (s : String) : "文字列{s}だけからなる木" := Verify.Tree.str s
reading_phrase vvTreeOfList {α : Type} (f : α → Verify.Tree) (xs : List α) : "{xs}の各要素を{f}で書いて順に並べた木" := Verify.Tree.ofList f xs
reading_phrase vvTreeOfOption {α : Type} (f : α → Verify.Tree) (o : Option α) : "{o}を{f}で書いた木（値なしなら空の並び）" := Verify.Tree.ofOption f o
reading_phrase vvNamedRowsTree (x : String × Table) : "テーブルの名前と内容の組{x}の木" := Verify.namedRowsTree x
reading_phrase vvOutcomeTree (o : Outcome Table) : "実行結果{o}の木"
  note "成功は 0 と出力の行の木、失敗は 1、停止しないことは 2。" := Verify.outcomeTree o
reading_phrase vvCauseTree (c : Verify.Cause) : "失敗の原因{c}の木"
  note "ノードの名前、箇所、行、エラーの種類、（あれば）呼び出しを並べたもの。" := Verify.causeTree c

/-! ## The facts and the input of a run (`Flowtract.Verify.Run`) -/

reading_phrase vvInputSystem (i : Verify.Input) : "{i}の要件体系" := i.system
reading_phrase vvInputStated (i : Verify.Input) : "{i}の要件体系が名前で挙げた前提すべての参照"
  note "共通の前提と、すべての命題の前提の、検証での参照（名前と識別値）。" := i.stated
reading_phrase vvInputCertificates (i : Verify.Input) : "{i}の、木の照合についてのカーネルの答え"
  note "プログラムが項として書いたモデル、要件体系、証拠について、その木がプログラムの読み取った値の木と等しいことをカーネルが認めたかの答え。" := i.certificates
reading_phrase vvAllCertified (i : Verify.Input) : "{i}では、モデル・要件体系・証拠の木の照合のどれについても、カーネルの答えが肯定である"
  := i.certificates = ⟨.yes, .yes, .yes⟩
reading_phrase vvCertificatesMk (a : Verify.Check) (b : Verify.Check) (c : Verify.Check) :
    "モデルの木について：{a}、要件体系の木について：{b}、証拠の木について：{c}というカーネルの答えの組" := Verify.Certificates.mk a b c
reading_phrase vvCertificatesModel (c : Verify.Certificates) : "{c}のうち、モデルの木についての答え"
  note "プログラムが組み立てたモデルの項について、その木が今回の実行のモデルの木のリテラルと等しいという定理をカーネルが受理したか。" := c.model
reading_phrase vvCertificatesSystems (c : Verify.Certificates) : "{c}のうち、要件体系の木についての答え" := c.systems
reading_phrase vvCertificatesEvidence (c : Verify.Certificates) : "{c}のうち、証拠の木についての答え" := c.evidence
reading_noun vvCheckYes : "肯定の答え（はい）"
  note "検査のプログラムが 1 つの問いに返す答えのうち「はい」。ほかは「いいえ」と、検査そのものの失敗。" := Verify.Check.yes

reading_phrase vvEntryEvidence (e : Verify.Entry) : "{e}のもとになった証拠の宣言"
  note "プロジェクトが書いた証拠 1 件（命題、種類、定理の名前、使う前提、反例のデータの名前など）。" := e.evidence
reading_phrase vvEntryFact (e : Verify.Entry) : "{e}について検査のプログラムが確かめた事実（問いが無ければ値なし）" := e.fact
reading_phrase vvEntryExpected (e : Verify.Entry) : "{e}の定理が持つべき型の組（対応する命題が無ければ値なし）" := e.expected
reading_phrase vvEntryRefutes (e : Verify.Entry) : "{e}の反例は、確認されたと記録されている"
  note "証拠が反例の証拠で、データを名前の定数から読み取れ、挙げた定理が在り、今回の実行の反例の命題の証明としてカーネルに受理され、認められた公理だけに依存すると、事実の表が述べていること。" := e.refutes = true
reading_phrase vvEntryRefutesValue (e : Verify.Entry) : "{e}の反例が確認されたと記録されているかの判定" := e.refutes
reading_phrase vvEntryNotAccepted (e : Verify.Entry) : "{e}の証明は、今回の証明目標の証明として受理されたとは記録されていない"
  note "記録とは、検証プログラムが Lean のカーネルに問うて作った事実の表のこと。反例の証拠もこれにあたる。" := e.proofAccepted = false
reading_phrase vvEntryRefutationHolds (i : Verify.Input) (L : ReqLib) (e : Verify.Entry) :
    "{i}が{e}に求めた反例の命題は、{L}のもとで実際に成り立つ"
  note "今回の実行がその証拠に求める反例の命題を、今回の実行のモデルの木と、プログラムが読み取ったデータの木で述べた形が成り立つこと。カーネルの答えが正しいという仮定にあたる。" := e.RefutationHolds i L

reading_noun vvEvidenceFact : "証拠の定理の確認事実"
  note "証拠 1 件が挙げた定理（証明、充足可能性、使う前提の充足可能性）について確かめた事実と、反例の証拠なら読み取ったデータ。" := Verify.EvidenceFact
reading_phrase vvEvidenceFactCounterexample (f : Verify.EvidenceFact) : "{f}にある、読み取った反例のデータ（読めなければ値なし）"
  note "検査のプログラムが、反例のデータの定数からリテラルとして読み取った値。" := f.counterexample
reading_phrase vvEvidenceFactProof (f : Verify.EvidenceFact) : "{f}のうち、証明の定理についての事実"
  note "反例の証拠では、反例の定理についての事実。" := f.proof
reading_phrase vvTheoremFactAccepted (f : Verify.TheoremFact) (t : Verify.GoalTerm) :
    "{f}は、その定理が目標{t}の定理として受理されたことを表している"
  note "定理が在り、型を比べた相手が目標で、型が一致し、カーネルが受理したこと。" := f.accepted t = true
reading_phrase vvTheoremFactAcceptedValue (f : Verify.TheoremFact) (t : Verify.GoalTerm) :
    "{f}が目標{t}の定理として受理されたことを表すかの判定" := f.accepted t
reading_phrase vvTheoremFactClean (f : Verify.TheoremFact) : "{f}の定理は、認められた公理だけに依存すると記録されている"
  note "認められた公理は propext、Classical.choice、Quot.sound の 3 つ。" := f.clean = true
reading_phrase vvTheoremFactCleanValue (f : Verify.TheoremFact) : "{f}の定理が認められた公理だけに依存するかの判定" := f.clean
reading_noun vvExpected : "証拠の定理が持つべき型の組"
  note "証明の定理の目標、明示された前提の充足可能性の目標、（挙げていれば）使う前提の充足可能性の目標。" := Verify.Expected
reading_phrase vvExpectedProof (x : Verify.Expected) : "{x}のうち、証明の定理が持つべき型"
  note "反例の証拠では、反例の定理が持つべき型。" := x.proof
reading_phrase vvGoalTermRefuted (cs : List Spec.ConstInfo) (L : ReqLib) (T : Verify.Tree) (C : Verify.Tree) (g : Verify.GoalTerm) :
    "{cs}と{L}で名前を解決したとき、モデルの木：{T}とデータの木：{C}について{g}が述べる反例の命題が成り立つ"
  note "項が挙げる文と前提を定義集で定義に解決し、木で述べた反例の命題（certPostRefutes か certRunRefutes）が成り立つこと。反例の項でなければ成り立たない。" := g.Refuted cs L T C
reading_phrase vvPropositionOf (s : Spec.System) (e : Spec.Evidence) : "{s}の中で{e}が指す命題（無ければ値なし）"
  note "識別子と種類が同じ、検証の対象になる最初の命題。作成者の命題と、Flowtract が加える正常実行の命題から探す。" := Verify.propositionOf s e
reading_phrase vvCheckers (i : Verify.Input) (L : ReqLib) : "{i}の、{L}を使う検査器の一式"
  note "証明の受理、公理の監査、充足可能性、反例の確認を、事実の表から答える。前提の矛盾の証明は受理しない。ノードの定義はモデルのもの、定義集は L にスキーマの前提を加えたもの。" := Verify.checkers i L

/-! ## The elaboration of a run (`Flowtract.Verify.Bridge`) -/

reading_phrase vvModelElab (m : Verify.Model) (ctx : Ctx) (closure : List (String × Digest)) (ref : Schema.Table → String × Digest) (L : ReqLib) :
    "{ctx}のもとで、{m}、{closure}、{ref}、{L}から決まる識別値の解釈"
  note "検証のモデルの識別値が、この実行で何を意味するか。関数は中核の関数登録簿、ノードの識別値はモデルのその位置のノードの定義、要件の文と前提の参照は定義集の定義、スキーマの前提の参照はその前提。" := m.elab ctx closure ref L
reading_phrase vvResolveOf (closure : List (String × Digest)) (m : Verify.Model) :
    "{closure}の識別値から{m}のノードの定義を引く対応"
  note "並びの同じ位置のノードを、テーブルの定義として返す（論理ビューは、そのクエリによる全件置換として見る。型付けと依存の検査のためで、目標の意味には使わない）。" := Verify.resolveOf closure m
reading_phrase vvWithPremises (L : ReqLib) (ps : List ((String × Digest) × AssumptionDef)) :
    "{L}に、実行が自分で置く前提{ps}を加えた定義集"
  note "前提の一覧にある参照はその前提を、それ以外の参照は元の定義集の定義を指す。" := Verify.withPremises L ps
reading_phrase vvSchemaPremises (ref : Schema.Table → String × Digest) (m : Verify.Model) :
    "{m}の外部入力テーブルごとのスキーマの前提を、{ref}が決める参照と組にした一覧" := Verify.schemaPremises ref m
reading_phrase vvResolves (m : Verify.Model) (closure : List (String × Digest)) (ref : Schema.Table → String × Digest) (L : ReqLib)
    (st : Digest) (rd : ReqDef) (user : AssumptionSet) (as : List AssumptionDef) :
    "{L}のもとで、文{st}が{rd}に、{closure}が{m}のノードに、前提の参照{user}が{as}に解決され、{ref}による入力テーブルの参照が互いに異なる"
  note "実行がカーネルに問う前に確かめること。文の対象がモデルの対象であること、並べた前提の参照がスキーマの前提の参照と重ならないことも含む。" := Verify.Resolves m closure ref L st rd user as

/-! ## Reports (`Flowtract.Verify.Render`) -/

reading_noun vvSummary : "報告の要約"
  note "報告の条件（並び順のまま）と、命題ごとの識別子、正常実行の命題かどうか、結果。報告の最初の行と機械可読の理由は、これから決まる。" := Verify.Summary
reading_phrase vvSummaryConditions (s : Verify.Summary) : "{s}の検証の条件とその成否の並び" := s.conditions
reading_phrase vvSummaryEstablished (s : Verify.Summary) : "{s}から読み取る検証の成否"
  note "条件がすべて成り立つときに真。" := s.established
reading_phrase vvSummaryExitCode (s : Verify.Summary) : "{s}から決まる終了コード"
  note "最初に成り立たない条件の分類のコード。すべて成り立てば 0。" := s.exitCode
reading_phrase vvVerifiedReason (s : Verify.Summary) : "{s}から作る機械可読の理由" := Verify.verifiedReason s
reading_phrase vvVerifiedHeadline (target : String) (s : Verify.Summary) : "{s}から作る、{target}についての報告の最初の行"
  note "条件がすべて成り立つときだけ VERIFICATION ESTABLISHED で始まり、それ以外は VERIFICATION NOT ESTABLISHED。" := Verify.verifiedHeadline target s
reading_noun vvTrustStatements : "検証の信頼境界の文の一覧"
  note "検証が拠って立ち、検証自身では確かめられないこと。変換の信頼境界の文に続けて、どの報告にも書く。" := Verify.trustStatements

/-! ## Saved results (`Flowtract.Verify.Saved`) -/

reading_noun vvSavedIdentities : "種類ごとの識別"
  note "1 つの対象の識別。比べる識別の種類ごとに、識別の値、または値なし。空の文字列も値なしとして扱う。" := Verify.Saved.Identities
reading_noun vvSavedKind : "比べる識別の種類"
  note "実行設定、Lean のソースでないファイル、仕様（表示用の文を除く）、スキーマ、実装、証明、プロジェクトの意味論、ツールの意味論、解析器の 9 つ。これ以外は比べない。" := Verify.Saved.Kind
reading_noun vvSavedKindAll : "比べる識別の種類の全一覧" := Verify.Saved.Kind.all
reading_noun vvSavedKindConfiguration : "実行設定の識別の種類" note "フレームワーク、SQL の方言、実行エンジンの組。" := Verify.Saved.Kind.configuration
reading_noun vvSavedKindOtherFiles : "Lean のソースでないファイルの識別の種類"
  note "プロジェクトと、ローカルのパスで指定されたパッケージのファイルのうち、Lean のソースでないもの（flowtract.toml を除く）の、パスと中身の SHA-256 の一覧。" := Verify.Saved.Kind.otherFiles
reading_noun vvSavedKindSchemas : "スキーマの識別の種類" := Verify.Saved.Kind.schemas
reading_noun vvSavedKindProofs : "証明の識別の種類" note "証拠と、それが挙げる定理（証明の中身を含む）。" := Verify.Saved.Kind.proofs
reading_noun vvSavedKindProjectSemantics : "プロジェクトの意味論の識別の種類" := Verify.Saved.Kind.projectSemantics
reading_noun vvSavedKindToolSemantics : "ツールの意味論の識別の種類" := Verify.Saved.Kind.toolSemantics
reading_noun vvSavedKindAnalyzer : "解析器の識別の種類" := Verify.Saved.Kind.analyzer
reading_noun vvSavedKindImplementation : "実装の識別の種類"
  note "対象と、その依存閉包のノードの名前、種別、コンパイル済みの SQL、依存先。" := Verify.Saved.Kind.implementation
reading_phrase vvSavedCompare (a : Option String) (b : Option String) : "識別{a}と{b}を比べた結果"
  note "どちらも空でない値があり等しければ等しい、違えば違う。どちらかに値が無いか空なら比べられない。" := Verify.Saved.compare a b
reading_noun vvSavedComparisonDifferent : "識別が違うという比較の結果" := Verify.Saved.Comparison.different
reading_noun vvSavedComparisonMissing : "識別を比べられないという比較の結果"
  note "どちらかに識別が無いか、空であること。" := Verify.Saved.Comparison.missing
reading_phrase vvSavedCorrespondence (saved : Verify.Saved.Identities) (current : Verify.Saved.Identities) :
    "保存した識別：{saved}と現在の識別：{current}の対応の判定"
  note "1 つでも違う識別があれば再検証が必要、違うものは無いが比べられない識別があれば一致を確認できない、すべて両方にあり等しいときだけ一致する。検証の結果とは別の情報である。" := Verify.Saved.correspondence saved current
reading_noun vvSavedCorrespondenceType : "照合の判定" note "一致する、再検証が必要、一致を確認できない、のどれか。" := Verify.Saved.Correspondence
reading_noun vvSavedCorresponds : "一致するという判定"
  note "比べる識別が、すべて両方にあり、すべて等しい。検証をし直したことは意味しない。" := Verify.Saved.Correspondence.corresponds
reading_noun vvSavedNeedsReverification : "再検証が必要という判定"
  note "両方にある識別のうち、違うものがある。保存した結果は別の対象についてのものである。" := Verify.Saved.Correspondence.needsReverification
reading_noun vvSavedCannotBeConfirmed : "一致を確認できないという判定"
  note "違うものは無いが、どちらかに無い識別がある。" := Verify.Saved.Correspondence.cannotBeConfirmed

reading_noun vvSavedSourceFile : "ソースファイルの記録"
  note "ソースファイル 1 つの置き場所（プロジェクトか、プロジェクトの外のローカルのパッケージ）、そのディレクトリからのパス、中身の SHA-256。絶対パスは持たない。" := Verify.Saved.SourceFile
reading_phrase vvSavedFilesDigest (sha : ByteArray → String) (xs : List Verify.Saved.SourceFile) :
    "{sha}で計算した、ファイルの一覧{xs}の Lean のソースでないファイルの識別"
  note "flowtract.toml も除く。置き場所、パス、中身のハッシュ値を並べた一覧全体を、与えた関数でハッシュした値。ファイルの変更、追加、削除、移動のどれでも一覧は変わる（識別値が変わるかはハッシュ関数による）。" := Verify.Saved.filesDigest sha xs
reading_phrase vvSavedOtherFiles (xs : List Verify.Saved.SourceFile) : "ファイルの一覧{xs}から選んだ、Lean のソースでないファイル"
  note "flowtract.toml も除く。" := Verify.Saved.otherFiles xs
reading_phrase vvSavedLeanSources (xs : List Verify.Saved.SourceFile) : "ファイルの一覧{xs}から選んだ Lean のソース" := Verify.Saved.leanSources xs
reading_phrase vvSavedFilesTree (xs : List Verify.Saved.SourceFile) : "ソースファイルの記録一覧{xs}の木" := Verify.Saved.filesTree xs
reading_phrase vvUtf8 (s : String) : "{s}の UTF-8 のバイト列" := s.toUTF8
reading_phrase vvTreeBytes (t : Verify.Tree) : "{t}のバイト列" note "木を、要約関数に渡すバイト列にしたもの。違う木は違うバイト列になる。" := t.bytes
reading_noun vvSavedObject : "対象の記述"
  note "実行設定、ファイルの一覧、仕様（読み取った定数と要件体系）、スキーマ、実装、証明、プロジェクトとツールの意味論、解析器。それぞれ、そのもの、または、無い理由。" := Verify.Saved.Object
reading_phrase vvSavedObjectFiles (o : Verify.Saved.Object) : "対象の記述{o}が持つファイルの一覧（無ければ理由）" := o.files
reading_phrase vvSavedObjectSpecification (o : Verify.Saved.Object) : "対象の記述{o}が持つ仕様（無ければ理由）"
  note "読み取った定数と要件体系の組。" := o.specification
reading_phrase vvSavedObjectImplementation (o : Verify.Saved.Object) : "対象の記述{o}が持つ実装（無ければ理由）" := o.implementation
reading_phrase vvSavedObjectCurrent (sha : ByteArray → String) (o : Verify.Saved.Object) : "{sha}で計算した、対象の記述{o}の識別（無ければ理由）"
  note "比べる識別の種類ごとの値、または、無い理由。" := o.current sha
reading_phrase vvSavedObjectCurrentAt (sha : ByteArray → String) (o : Verify.Saved.Object) (k : Verify.Saved.Kind) : "{sha}で計算した、対象の記述{o}の、種類{k}の識別（無ければ理由）" := o.current sha k
reading_phrase vvSavedTargetNames (recorded : Schema.Table) (saved : Verify.Saved.Identities) (current : Verify.Saved.Identities) :
  "{saved}と{current}を比べて決まる、{recorded}のうち名前として示すもの"
  note "保存した検証結果が現在の対象と一致すれば、記録した列。そうでなければ、なし（位置で示す）。" := Verify.Saved.targetNames recorded saved current
reading_phrase vvSavedCurrentIdentities (c : Verify.Saved.Current) : "{c}から理由を除いた識別"
  note "値の無い種類は、値なしになる。" := c.identities
reading_phrase vvSavedObjectHashed (o : Verify.Saved.Object) : "対象の記述{o}を要約するときのバイト列の一覧"
  note "仕様、実装、Lean のソースでないファイル。" := o.hashed
reading_phrase vvSavedCompiledIsPresent (was : List Verify.Saved.SourceFile) (files : Except String (List Verify.Saved.SourceFile)) (texts : List (Verify.Saved.SourceFile × String)) (up : Except String Unit) :
    "記録されたファイル{was}、現在のファイル{files}、現在の Lean のソースの内容{texts}、lake の答え{up}から決まる、コンパイル済みの内容を使えるかの判断"
  note "Lean のソースと flowtract.toml が記録とバイト単位で同じなら使える。違うときは、どのソースもコンパイル中にファイルを読まないと言えて、Lean のソースが同じか、コンパイル済みのモジュールが最新だと lake が答えたときだけ使える。" := Verify.Saved.compiledIsPresent was files texts up
reading_phrase vvSavedAsksLake (was : List Verify.Saved.SourceFile) (files : Except String (List Verify.Saved.SourceFile)) (texts : List (Verify.Saved.SourceFile × String)) :
    "記録されたファイル{was}、現在のファイル{files}、ソースの内容{texts}について lake に尋ねる必要があるかの判定値" := Verify.Saved.asksLake was files texts
reading_phrase vvSavedReadsNothing (texts : List (Verify.Saved.SourceFile × String)) (now : List Verify.Saved.SourceFile) :
    "内容{texts}から見て、ファイルの一覧{now}のどの Lean のソースもコンパイル中にファイルを読まないと言えるかの判定値"
  note "内容が分からないソースと、ファイルを読む手段になりうる語（include_str、IO、elab など）を含むソースは、読むかもしれないとする。" := Verify.Saved.readsNothing texts now
reading_phrase vvSavedViaCompiled (xs : List Verify.Saved.SourceFile) : "ファイルの一覧{xs}から選んだ、Lean のソースと flowtract.toml" := Verify.Saved.viaCompiled xs
reading_phrase vvSavedObjectGate (o : Verify.Saved.Object) (k : Except String Unit) : "対象の記述{o}のコンパイル済みの内容を、判断{k}に応じて残した記述"
  note "コンパイル済みのプロジェクトから求めた内容（仕様、スキーマ、証明、プロジェクトの意味論）を、それが現在のソースのものだと分かっているときだけ残す。分かっていなければ、理由に置き換える。" := o.gate k
reading_phrase vvSavedSourcesJson (xs : List Verify.Saved.SourceFile) : "ソースファイルの記録一覧{xs}を書いた JSON の値" := Verify.Saved.sourcesJson xs
reading_phrase vvSavedSourcesIn (j : Adapter.Json) : "{j}が挙げるソースファイルの記録一覧（読めなければ値なし）" := Verify.Saved.sourcesIn j
reading_phrase vvSavedSourceIn (j : Adapter.Json) : "{j}から読んだソースファイルの記録 1 つ（読めなければ値なし）"
  note "ちょうど place、path、sha256 の 3 項目を持つオブジェクトだけを読む。" := Verify.Saved.sourceIn j

reading_noun vvSavedImplementation : "保存結果に書く実装の記録"
  note "対象の名前、依存の順に並べた依存閉包のノード（名前、種別、依存先、コンパイル済みの SQL、定義の識別）、閉包が読む外部入力テーブル。" := Verify.Saved.Implementation
reading_phrase vvSavedImplementationTarget (x : Verify.Saved.Implementation) : "{x}に書かれた対象の名前" := x.target
reading_phrase vvSavedImplementationToJson (x : Verify.Saved.Implementation) : "実装の記録{x}を書いた JSON の文書" := x.toJson
reading_phrase vvSavedImplementationTree (x : Verify.Saved.Implementation) : "実装の記録{x}の木" := x.tree
reading_phrase vvSavedImplementationDigest (sha : ByteArray → String) (x : Verify.Saved.Implementation) :
    "{sha}で計算した、実装の記録{x}全体の識別"
  note "対象、外部入力テーブル、ノードの名前、種別、定義の識別、依存先、SQL の全体のハッシュ値。" := x.digest sha

reading_noun vvSavedDocument : "読み取った保存結果"
  note "保存された検証結果から読み取った、対象、記録されている識別、実装の記録、文書の項目。本物であること（Flowtract が書いたこと）は分からない。" := Verify.Saved.Document
reading_phrase vvSavedDocumentTarget (d : Verify.Saved.Document) : "{d}が名指す対象" := d.target
reading_phrase vvSavedDocumentSources (d : Verify.Saved.Document) : "{d}に記録されたファイルの一覧" := d.sources
reading_phrase vvSavedDocumentIdentities (d : Verify.Saved.Document) : "{d}の記録された識別" := d.identities
reading_phrase vvSavedDocumentImplementation (d : Verify.Saved.Document) : "{d}に記録された実装の記録" := d.implementation
reading_noun vvSavedFormat : "保存結果の形式の名前と版" note "flowtract-saved-result/3。" := Verify.Saved.format
reading_phrase vvSavedRead (hash : ByteArray → String) (text : String) (j : Adapter.Json) :
    "{hash}を使い、ファイルの本文：{text}と JSON の値：{j}から保存結果を読み取った結果"
  note "形式名、最初の行のハッシュによる改変の検出、項目の形、実装とソースの識別、検証の 12 個の条件、自己矛盾の無さを順に確かめ、最初に満たさなかったものを理由として断る。ハッシュは本文について、ほかの検査は JSON の値について行い、この定義は両者の関係を確かめない（製品は同じ本文を読んだ JSON の値を渡す。それはこの定義の外のこと）。" := Verify.Saved.read hash text j
reading_phrase vvSavedLineFeeds (s : String) : "{s}の改行 CR LF を LF にそろえた文字列" := Verify.Saved.lineFeeds s
reading_phrase vvSavedFeeds (cs : List Char) : "文字の並び{cs}の CR LF を LF にした並び" := Verify.Saved.feeds cs
reading_noun vvSavedConditionOrder : "検証の 12 個の条件の決まった並び"
  note "どの報告も、検証の条件をこの順に並べる。" := Verify.Saved.conditionOrder
reading_phrase vvSavedSummaryIn (j : Adapter.Json) : "{j}が述べる報告の要約（読めなければ値なし）" := Verify.Saved.summaryIn j
reading_phrase vvSavedConditionsClosed (j : Adapter.Json) : "{j}が述べる条件は、検証の条件の決まった並びのとおりであると判定される"
  note "欠け、重複、追加、順の違いが無いこと。" := Verify.Saved.conditionsClosed j = true
reading_phrase vvSavedConditionsClosedValue (j : Adapter.Json) : "{j}が述べる条件が検証の条件の決まった並びのとおりかの判定" := Verify.Saved.conditionsClosed j
reading_phrase vvSavedExpected (j : Adapter.Json) : "{j}の残りの内容から計算した、文書が持つべき項目の値（計算できなければ値なし）"
  note "成立したか、終了コード、理由、最初の行は要約と対象から計算し、読み手への注意と信頼境界の文は、この版の決まった文。" := Verify.Saved.expected j
reading_phrase vvSavedConsistent (j : Adapter.Json) : "{j}は、確かめる範囲で自分自身と矛盾しないと判定される"
  note "持つべき項目がどれも残りの内容から計算したとおりに書かれ、成立と書いた文書では命題が 1 つ以上あり、命題と正常実行がすべて証明済みで反例の一覧が空であること。" := Verify.Saved.consistent j = true
reading_phrase vvSavedConsistentValue (j : Adapter.Json) : "{j}が自分自身と矛盾しないかの判定" := Verify.Saved.consistent j
reading_phrase vvSavedSameJson (a : Adapter.Json) (b : Adapter.Json) : "{a}と{b}が、オブジェクトの項目の順を除いて同じ書き方かの判定" := Verify.Saved.sameJson a b
reading_phrase vvSavedCanonical (j : Adapter.Json) : "{j}のオブジェクトの項目を、どの深さでも名前の順に並べ直した値" := Verify.Saved.canonical j
reading_phrase vvSavedRowsProved (j : Adapter.Json) :
    "{j}では、命題が少なくとも 1 つあり、命題と正常実行の結果がどれも証明済みで、反例の一覧が空であると判定される"
  := Verify.Saved.rowsProved j = true
reading_phrase vvSavedRowsProvedValue (j : Adapter.Json) : "{j}に命題が少なくとも 1 つあり、命題と正常実行の各結果が証明済みで、反例の一覧が空であるかの判定"
  note "命題の一覧が無いか空なら偽。反例の一覧が書かれていなければ偽。" := Verify.Saved.rowsProved j
reading_noun vvSavedNotice : "保存結果の読み手への注意の文"
  note "保存結果は検証ではなく、検証の根拠にならず、誰が書いたかを示さず、機密でありうる内容を含むこと。" := Verify.Saved.notice

/-! ## The examples of the limit on rows the filter drops (`Flowtract.Verify.Example`) -/

reading_noun vvGuardedPlus : "限界を示す例のクエリ"
  note "SELECT x + 1 FROM t WHERE x < 100（x は INT64 の列）。" := Verify.Example.guardedPlus
reading_noun vvGuardedModel : "限界を示す例の形式モデル"
  note "外部入力テーブル t（INT64 の列 x が 1 つ）と、例のクエリの結果で作るテーブル out。" := Verify.Example.guardedModel
reading_noun vvLargestX : "INT64 の最大値の行を持つ例の反例のデータ"
  note "t に、x が INT64 の最大値である行が 1 つ。提示する結果は失敗。原因は述べない。" := Verify.Example.largestX
reading_noun vvLargestXCause : "原因を述べた例の反例のデータ"
  note "同じ入力と失敗に、原因（ノード out の SELECT の 0 番目の式が、その行で $add の桁あふれになる）を加えたもの。" := Verify.Example.largestXCause

/-! ## Round 2 (E5-C2) -/

reading_phrase vvModelSemAt (ctx : Ctx) (m : Verify.Model) (db : Database) (o : Outcome Table) : "{ctx}のもとで、{m}は入力{db}に対して実行結果{o}を許す" := Verify.modelSem ctx m db o
reading_phrase vvCxDbAt (cx : Verify.Counterexample) (n : String) : "{cx}が表す入力データで名前{n}のテーブル（無ければ値なし）" := cx.db n
reading_noun vuPath : "更新の実行の経路" note "初回の作成（テーブルがまだ無い）、増分実行、全件更新（プロジェクトが許すとき）のどれか。" := Verify.Update.UpdatePath
reading_noun vuPathCreation : "初回の作成の経路" := Verify.Update.UpdatePath.creation
reading_noun vuPathIncremental : "増分実行の経路" := Verify.Update.UpdatePath.incremental
reading_noun vuPathFullRefresh : "全件更新の経路" := Verify.Update.UpdatePath.fullRefresh
reading_noun vuCounterexample : "増分更新の実行の提示"
  note "更新前の対象テーブルの状態、今回の入力データ、実行の経路、更新後の状態、違反した行（表示のため）。" := Verify.Update.UpdateCounterexample
reading_phrase vuPre (c : Verify.Update.UpdateCounterexample) : "{c}の更新前の状態" := c.preState
reading_phrase vuInputs (c : Verify.Update.UpdateCounterexample) : "{c}の今回の入力データ" := c.inputs
reading_phrase vuPathOf (c : Verify.Update.UpdateCounterexample) : "{c}の実行の経路" := c.path
reading_phrase vuPost (c : Verify.Update.UpdateCounterexample) : "{c}の更新後の状態" := c.postState
reading_phrase vuViolation (c : Verify.Update.UpdateCounterexample) : "{c}の違反を示す行" note "表示のため。確認は反駁の定理による。" := c.violation
reading_phrase vuDb (c : Verify.Update.UpdateCounterexample) (n : String) : "{c}の今回の入力で、ノード{n}のテーブルだけを更新前の状態に差し替えたデータ" := c.db n
reading_phrase vuAdmissible (I : Database → Prop) (P : PreState → Prop) (c : Verify.Update.UpdateCounterexample) :
    "{c}の今回の入力は{I}を満たし、更新前の状態は{P}を満たす" := Verify.Update.Admissible I P c
reading_phrase vuPermits {α : Type} (sem : α → Semantics Database Table) (n : String) (P : NodeProgram α) (inc : Incremental α) (db : Database) (p : Verify.Update.UpdatePath) (o : Outcome Table) :
    "意味{sem}のもとで、ノード{n}の定義{P}（増分更新の宣言：{inc}）の経路{p}は、データ{db}に対して結果{o}を許す"
  note "初回の作成はテーブルが無いときの作成のクエリ、全件更新は許されているときの全件更新のクエリ（自分のテーブルを見せない）、増分実行はテーブルがあるときの増分クエリの結果の宣言された方式での適用。" := Verify.Update.Permits sem n P inc db p o
reading_phrase vuViolatesPost {α : Type} (sem : α → Semantics Database Table) (n : String) (P : NodeProgram α) (inc : Incremental α) (post : Table → Prop) (c : Verify.Update.UpdateCounterexample) :
    "提示{c}は、意味{sem}のもとで、ノード{n}の定義{P}（増分更新の宣言：{inc}）の事後条件{post}に違反する"
  note "経路がそのデータで許され、更新後の状態が、事後条件の成り立たないテーブルであること。" := Verify.Update.ViolatesPost sem n P inc post c

reading_noun obligationWord : "証明義務" note "Rust の項目が、Lean の参照定義と同じ値を計算する、または働きかけが許可の範囲内であるという義務。" := Obligations.Obligation
reading_phrase obligationId (o : Obligations.Obligation) : "{o}の識別子" := o.id
reading_noun obligationCatalog : "証明義務の一覧" := Obligations.catalog
reading_phrase stmtCli001 (f : Cli.Raw → Except Cli.UsageError Cli.Invocation) : "{f}はどの入力でもコマンドラインの構文解析の定義と同じ結果を返す" := Obligations.Stmt.CLI_001 f
reading_phrase stmtCli002 (f : Cli.Outcome → Nat) : "{f}はどの操作の結果にも、定義どおりの終了コードを返す" := Obligations.Stmt.CLI_002 f
reading_phrase stmtCli005 (f : Cli.Invocation → Cli.Limits) : "{f}はどの呼び出しにも、定義どおりの資源の上限を返す" := Obligations.Stmt.CLI_005 f
reading_phrase stmtCli006 (f : Checkers → Flowtract.Request → Cli.Outcome) : "{f}はどの検査器と依頼にも、定義が報告から作る検証の結果を返す" := Obligations.Stmt.CLI_006 f
reading_phrase stmtEffect002 {ι : Type} (f : Effects.Grant → ι → List Effects.Effect) : "{f}が行う働きかけは、どの許可の根拠と入力でも、どれも許されている" := Obligations.Stmt.EFFECT_002 f

end Flowtract.Words
