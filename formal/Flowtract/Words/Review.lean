import Flowtract.Reading.Ja
import Flowtract.Extract
import Flowtract.Effects
import Flowtract.Reading.Document
import Flowtract.Reading.Template
import Flowtract.Reading.Logic
import Flowtract.Reading.Term
import Flowtract.Reach
import Flowtract.RequirementDiff
import Flowtract.Table
import Flowtract.Examples.Incremental
import Flowtract.Examples.Dml
import Flowtract.ReviewModel

/-!
# Flowtract.Words.Review — words for the catalog, its comparison, the command line and the readings

How the readings call the definitions of the requirement catalog (`Flowtract.Catalog`, the
display model of `Flowtract.Extract`, the comparison of two sets of requirements), of the
command line and its permitted effects (`Flowtract.Cli`, `Flowtract.Effects`), of the readings
themselves (`Flowtract.Reading`) and of the folded tables (`Flowtract.Table`). Each entry was
written after reading its definition. Nothing here changes a definition or a proof; without
these words the readings show the Lean names. Whether the words say what the definitions mean
is for a person to judge.
-/

namespace Flowtract.Words

open Flowtract Flowtract.Catalog

/-! ## The project the catalog is made from -/

reading_noun catalogProject : "カタログのもとのプロジェクト"
  note "最終テーブルごとの要件成果物、最終テーブルに属さない要件、Lean の宣言を内容識別子から引く表、依存の表などをまとめたもの。" := Catalog.Project
reading_phrase projectArtifacts (p : Catalog.Project) : "{p}の要件成果物の一覧" := p.artifacts
reading_phrase projectGeneral (p : Catalog.Project) : "{p}の、プロジェクト全体についての要件の一覧" := p.general
reading_phrase projectLibrary (p : Catalog.Project) : "{p}の宣言を内容識別子から引く表"
  note "内容識別子から Lean の宣言を引く。宣言が手に入らないときは「値なし」。" := p.library
reading_phrase projectDeps (p : Catalog.Project) : "{p}の直接の依存を引く表"
  note "内容識別子から、その宣言が直接依存する宣言の内容識別子の一覧を引く。依存の情報が手に入らないときは「値なし」で、「依存なし」とは区別する。" := p.deps
reading_noun requirementArtifact : "要件成果物"
  note "1 つの最終テーブルについての要件の仕様と、属する区分の名前の組。" := Catalog.Artifact
reading_phrase artifactSpec (a : Catalog.Artifact) : "{a}が定める要件の仕様" := a.spec
reading_phrase artifactGroup (a : Catalog.Artifact) : "{a}の属する区分" := a.group
reading_phrase artifactsOfWords (p : Catalog.Project) (t : String) : "{p}にある、最終テーブル{t}の要件成果物の一覧" := artifactsOf p t
reading_phrase uniqueArtifactWords (p : Catalog.Project) (t : String) : "{p}にある最終テーブル{t}のただ 1 つの要件成果物"
  note "ちょうど 1 件あるときだけそれを指し、0 件または 2 件以上なら「値なし」。" := uniqueArtifact p t

/-! ## Requirements and conditions as the catalog shows them -/

reading_noun shownRequirement : "カタログの要件"
  note "索引に挙がった要件 1 つ。題名、区分、目的の文、条件、それを述べる文の内容識別子などを持つ。" := Catalog.GeneralItem
reading_phrase shownRequirementParts (g : Catalog.GeneralItem) : "{g}の表示する条件の一覧" := g.parts
reading_phrase shownRequirementStatements (g : Catalog.GeneralItem) : "{g}に付いた文の内容識別子の全部"
  note "要件を直接述べる文も、それを支える文も含む。" := g.statements
reading_phrase shownRequirementKey (g : Catalog.GeneralItem) : "{g}の識別（索引、検証対象、識別子）" := g.key
reading_phrase shownRequirementId (g : Catalog.GeneralItem) : "{g}の索引上の識別子" := g.id
reading_noun shownCondition : "カタログの条件"
  note "要件の条件 1 つ。作者が書いた題名と説明と、それを直接述べる文の内容識別子。" := Catalog.Part
reading_phrase shownConditionTitle (p : Catalog.Part) : "{p}の表示する題名" := p.title
reading_phrase shownConditionAbout (p : Catalog.Part) : "{p}の表示する説明文" := p.about
reading_phrase shownConditionDescription (p : Catalog.Part) : "{p}の表示する役割ごとの説明" := p.description
reading_phrase shownConditionStatements (p : Catalog.Part) : "{p}を述べる文の内容識別子の一覧" := p.statements
reading_phrase shownConditionPropositions (p : Catalog.Part) : "{p}の表示する形式命題の情報" := p.propositions
reading_noun indexRequirement : "索引に書かれた要件"
  note "抽出器が Lean の索引から取り出した要件 1 つ。文は Lean の名前で持つ。" := Catalog.IndexItem
reading_phrase indexRequirementId (i : Catalog.IndexItem) : "{i}に書かれた要件の識別子" := i.id
reading_phrase indexRequirementParts (i : Catalog.IndexItem) : "{i}に書かれた条件の一覧" := i.parts
reading_noun indexCondition : "索引に書かれた条件"
  note "抽出器が Lean の索引から取り出した条件 1 つ。文は Lean の名前で持つ。" := Catalog.IndexPart
reading_phrase indexConditionTitle (p : Catalog.IndexPart) : "{p}に書かれた題名" := p.title
reading_phrase indexConditionAbout (p : Catalog.IndexPart) : "{p}に書かれた説明文" := p.about
reading_phrase indexConditionDescription (p : Catalog.IndexPart) : "{p}に書かれた役割ごとの説明" := p.description
reading_phrase indexConditionStatements (p : Catalog.IndexPart) : "{p}を述べる文の名前の一覧" := p.statements
reading_phrase indexConditionPropositions (p : Catalog.IndexPart) : "{p}に書かれた形式命題の情報" := p.propositions
reading_noun purposeItem : "目的のツリーの項目"
  note "目的・目標・手段のどれか 1 つ。識別子、種別、題名、説明、親の項目、挙げている要件を持つ。" := Catalog.Purpose
reading_phrase purposeItemId (g : Catalog.Purpose) : "{g}の項目の識別子" := g.id

/-! ## The extraction and the declarations -/

reading_noun extraction : "抽出結果"
  note "抽出器が 1 つのプロジェクトから取り出したものの全体。モジュール、宣言、要件の索引、検証対象の説明、目的の構成など。表示モデルはこれだけから作る。" := Catalog.Extraction
reading_phrase extractionDecls (x : Catalog.Extraction) : "{x}の宣言の一覧" := x.decls
reading_phrase extractionIndex (x : Catalog.Extraction) : "{x}の要件の索引" := x.index
reading_phrase extractionFind (x : Catalog.Extraction) (n : String) : "{x}で名前{n}の宣言"
  note "無ければ「値なし」。" := x.find n
reading_noun extractedDecl : "抽出した宣言"
  note "宣言 1 件に、内容識別子、モジュール、原文の行、公理などを添えたもの。" := Catalog.Decl
reading_phrase declEntry (c : Catalog.Decl) : "{c}の宣言の中身" := c.entry
reading_phrase declDigest (c : Catalog.Decl) : "{c}の内容識別子"
  note "名前、種類、型、本体から計算する。原文や説明コメントは含まない。" := c.digest
reading_phrase declExternal (c : Catalog.Decl) : "{c}が外部のモジュールのものであること（真偽値）" := c.external
reading_noun libraryEntry : "Lean の宣言の中身"
  note "名前、種類、原文、説明コメント、型、本体、参照する名前など。" := Catalog.Entry
reading_phrase entryName (e : Catalog.Entry) : "{e}の宣言の名前" := e.name
reading_phrase entryType (e : Catalog.Entry) : "{e}の宣言の型"
  note "定理なら主張そのもの、定義なら引数と結果の形。" := e.type
reading_phrase entryValue (e : Catalog.Entry) : "{e}の宣言の本体"
  note "定義の中身。定理の証明は含めない（無ければ「値なし」）。" := e.value
reading_phrase entryTerm (e : Catalog.Entry) : "{e}の意味を表す式"
  note "定義なら本体、本体の無いものは型（定理の主張）。" := e.term
reading_phrase entryRefs (e : Catalog.Entry) : "{e}が参照する名前の一覧" := e.refs
reading_phrase entrySource (e : Catalog.Entry) : "{e}に書かれた原文" := e.source
reading_phrase entryDoc (e : Catalog.Entry) : "{e}に書かれた説明コメント" := e.doc
reading_phrase entryKind (e : Catalog.Entry) : "{e}の宣言の種類" := e.kind
reading_noun leanTerm : "Lean の式" note "エラボレートした Lean の項を、カタログが扱える形にしたもの。" := Catalog.Tm
reading_noun logicNode : "論理構造の木" note "式を、量化、前提、結論、連言などの構造に分けたもの。" := Catalog.Node
reading_phrase nodeToTm (n : Catalog.Node) : "{n}が表す式" := n.toTm
reading_phrase ofTmWords (t : Catalog.Tm) : "{t}を論理構造に分けたもの" := ofTm t

/-! ## What the catalog shows of a statement or a declaration -/

reading_noun statementShown : "文の表示" note "1 つの文について、原文、説明コメント、論理構造、完全形、参照を、手に入る範囲で持つ。" := Catalog.StatementView
reading_phrase statementViewWords (n : Nat) (p : Catalog.Project) (d : Digest) : "{p}で内容識別子{d}の文の表示（依存をたどる歩数の上限は{n}）" := statementView n p d
reading_phrase statementComplete (v : Catalog.StatementView) : "{v}に示す完全形"
  note "折りたたみも省略もしない語の並び。ここから元の式が 1 つに決まる。" := v.complete
reading_phrase statementSource (v : Catalog.StatementView) : "{v}に示す原文" := v.source
reading_phrase statementDoc (v : Catalog.StatementView) : "{v}に示す説明コメント" := v.doc
reading_phrase statementLogic (v : Catalog.StatementView) : "{v}に示す論理構造" := v.logic
reading_phrase statementSignature (v : Catalog.StatementView) : "{v}に示す型の構造" := v.signature
reading_phrase statementKind (v : Catalog.StatementView) : "{v}に示す文の種類" := v.kind
reading_phrase statementReferences (v : Catalog.StatementView) : "{v}に示す参照の一覧" := v.references
reading_noun declShown : "宣言の表示" note "宣言の型と本体の論理構造、型と本体の完全形、参照の一覧。" := Catalog.DeclView
reading_phrase declViewWords (f : String → Option Catalog.Decl) (u : List String) (x : Catalog.Extraction) (c : Catalog.Decl) :
    "{x}での{c}の表示（名前の引き方は{f}、参照元は{u}）" := declView f u x c
reading_phrase declViewTypeForm (v : Catalog.DeclView) : "{v}に示す宣言の型の完全形" := v.typeForm
reading_phrase declViewValueForm (v : Catalog.DeclView) : "{v}に示す宣言の本体の完全形" := v.valueForm
reading_phrase declViewSignature (v : Catalog.DeclView) : "{v}に示す宣言の型の構造" := v.signature
reading_phrase declViewBody (v : Catalog.DeclView) : "{v}に示す宣言の本体の構造" := v.body

/-! ## The display model -/

reading_noun displayModel : "表示モデル" note "閲覧画面に渡すもの全体。カタログ、モジュールごとの宣言、表示できなかったものの診断、比較の結果など。" := Catalog.Display
reading_phrase displayWords (n : Nat) (x : Catalog.Extraction) (b : Option Catalog.Extraction) : "{x}から作る表示モデル（比較の基準は{b}、依存は{n}歩まで）" := display n x b
reading_phrase displayCatalog (d : Catalog.Display) : "{d}の要件カタログ" := d.catalog
reading_noun requirementCatalog : "要件カタログ" note "最終テーブルごとのページ、最終テーブルに属さない要件のページ、重複した最終テーブル、比較の結果。" := Catalog.Catalog
reading_phrase catalogGeneral (c : Catalog.Catalog) : "{c}の、プロジェクト全体についての要件のページ一覧" := c.general
reading_phrase catalogPages (c : Catalog.Catalog) : "{c}の最終テーブルごとのページ一覧" := c.pages
reading_phrase catalogDiff (c : Catalog.Catalog) : "{c}の比較の結果" := c.diff
reading_noun generalPage : "要件のページ" note "最終テーブルに属さない要件 1 つと、その文の表示の一覧。" := Catalog.GeneralPage
reading_phrase generalPageItem (g : Catalog.GeneralPage) : "{g}に載る要件" := g.item
reading_phrase generalPageStatements (g : Catalog.GeneralPage) : "{g}の文の表示の一覧" := g.statements
reading_noun targetPage : "最終テーブルのページ" := Catalog.Page
reading_phrase pageGroup (g : Catalog.Page) : "{g}のページの区分" := g.group
reading_phrase pageView (g : Catalog.Page) : "{g}の仕様から機械的に求めた内容" := g.view
reading_phrase pageResults (g : Catalog.Page) : "{g}に示す検証結果" := g.results

/-! ## Comparing two sets of requirements -/

reading_noun comparison : "要件の比較結果"
  note "2 つの要件の集合を比べたもの。最終テーブルの追加・削除・曖昧なもの、最終テーブルごとの違い、最終テーブルに属さない要件と目的の違い。" := Catalog.Diff
reading_phrase diffWords (n : Nat) (o m : Catalog.Project) : "{o}（古い方）と{m}（新しい方）の比較結果（依存をたどる歩数の上限は{n}）" := diff n o m
reading_phrase diffTargetsAdded (d : Catalog.Diff) : "{d}で、新しい方にだけ要件がある最終テーブル" := d.targetsAdded
reading_phrase diffTargetsRemoved (d : Catalog.Diff) : "{d}で、古い方にだけ要件がある最終テーブル" := d.targetsRemoved
reading_phrase diffAmbiguous (d : Catalog.Diff) : "{d}で、要件成果物が複数あって比べなかった最終テーブル" := d.ambiguousTargets
reading_phrase diffTargets (d : Catalog.Diff) : "{d}の最終テーブルごとの違い" := d.targets
reading_phrase diffGeneral (d : Catalog.Diff) : "{d}の、プロジェクト全体についての要件の追加と削除" := d.general
reading_phrase diffGeneralAffected (d : Catalog.Diff) : "{d}で、それ自体は同じで依存の先が変わった要件" := d.generalAffected
reading_phrase diffGeneralUnconfirmed (d : Catalog.Diff) : "{d}で、それ自体は同じで依存の比較が未確認の要件" := d.generalUnconfirmed
reading_noun targetDifference : "最終テーブルの要件の違い"
  note "同じ最終テーブルの古い成果物と新しい成果物を比べたもの。命題の追加・変更・削除、前提の違い、形式命題の無い条件の追加・削除、影響の可能性があるもの、影響が未確認のもの。" := Catalog.TargetDiff
reading_phrase targetDiffWords (n : Nat) (po : Catalog.Project) (a : Catalog.Artifact) (pn : Catalog.Project) (b : Catalog.Artifact) :
    "{po}の{a}と{pn}の{b}を比べた、最終テーブルの要件の違い（依存をたどる歩数の上限は{n}）" := targetDiff n po a pn b
reading_phrase targetDiffAdded (t : Catalog.TargetDiff) : "{t}で追加された命題" := t.added
reading_phrase targetDiffChanged (t : Catalog.TargetDiff) : "{t}で変更された命題" := t.changed
reading_phrase targetDiffRemoved (t : Catalog.TargetDiff) : "{t}で削除された命題" := t.removed
reading_phrase targetDiffAffected (t : Catalog.TargetDiff) : "{t}で影響の可能性がある命題"
  note "文も前提も同じで、推移的な依存の先が違うもの。意味が変わったことは示さない。" := t.affected
reading_phrase targetDiffUnconfirmed (t : Catalog.TargetDiff) : "{t}で影響が未確認の命題"
  note "依存をたどりきれなかったもの。「変わっていない」とはしない。" := t.unconfirmed
reading_phrase targetDiffUnformalized (t : Catalog.TargetDiff) : "{t}の、形式命題の無い条件の追加と削除" := t.unformalized
reading_phrase targetDiffAssumptions (t : Catalog.TargetDiff) : "{t}の前提の追加と削除" := t.assumptions
reading_phrase targetDiffTarget (t : Catalog.TargetDiff) : "{t}の最終テーブル名" := t.target
reading_phrase changeAdded {α : Type} (c : Catalog.Change α) : "{c}の追加の一覧" := c.added
reading_phrase changeRemoved {α : Type} (c : Catalog.Change α) : "{c}の削除の一覧" := c.removed
reading_phrase changeWords {α : Type} [DecidableEq α] (o n : List α) : "{o}から{n}への追加と削除" := change o n
reading_noun impactWord : "依存の影響の判定" := Catalog.Impact
reading_noun impactUnaffected : "影響なし" note "起点が同じで、推移的な依存も両方の集合で同じと確かめられたこと。" := Catalog.Impact.unaffected
reading_noun impactUnconfirmed : "影響未確認" note "どちらかの集合で、依存をたどりきれなかったこと。" := Catalog.Impact.unconfirmed
reading_phrase impactWords (n : Nat) (po pn : Catalog.Project) (ro rn : List Digest) : "起点{ro}（{po}）と起点{rn}（{pn}）の依存の影響の判定（依存をたどる歩数の上限は{n}）" := impact n po pn ro rn
reading_phrase rootsWords (s : SpecIdentity) (p : PropSpec) : "{s}で{p}の依存をたどる起点" := roots s p
reading_phrase partChangesWords (o n : Catalog.Part) : "条件{o}（古い方）から{n}（新しい方）への違いの種類" := partChanges o n
reading_noun partChangeWord : "条件の変化の分類" := Catalog.PartChange
reading_noun partDelta : "条件の違い" note "新しい方にだけある条件、古い方にだけある条件、題名で対応づけた違いのある条件の組。" := Catalog.PartDelta
reading_phrase partDeltaAdded (d : Catalog.PartDelta) : "{d}で、新しい方にだけある条件" := d.added
reading_phrase partDeltaRemoved (d : Catalog.PartDelta) : "{d}で、古い方にだけある条件" := d.removed
reading_phrase partDeltaChanged (d : Catalog.PartDelta) : "{d}で、題名で組にした、違いのある条件" := d.changed
reading_phrase conditionDeltaWords (o n : Catalog.GeneralItem) : "要件{o}（古い方）と{n}（新しい方）の条件の違い" := conditionDelta o n
reading_phrase conditionsRearrangedWords (o n : Catalog.GeneralItem) : "要件{o}と{n}の条件の違いが並び替えだけであること（真偽値）" := conditionsRearranged o n
reading_phrase itemChangesWords (o n : Catalog.GeneralItem) : "要件{o}（古い方）から{n}（新しい方）への違いの種類" := itemChanges o n
reading_noun purposeChangeWord : "目的のツリーの項目の変化の分類" := Catalog.PurposeChange
reading_phrase purposeChangesWords (o n : Catalog.Purpose) : "項目{o}（古い方）から{n}（新しい方）への違いの種類" := purposeChanges o n
reading_noun purposeDelta : "目的のツリーの違い" := Catalog.PurposeDelta
reading_phrase purposeDeltaAdded (d : Catalog.PurposeDelta) : "{d}で、新しい方にだけある項目" := d.added
reading_phrase purposeDeltaRemoved (d : Catalog.PurposeDelta) : "{d}で、古い方にだけある項目" := d.removed
reading_phrase purposeDeltaChanged (d : Catalog.PurposeDelta) : "{d}で、識別子で組にした、違いのある項目" := d.changed
reading_phrase goalDeltaWords (o n : List Catalog.Purpose) : "目的のツリー{o}（古い方）と{n}（新しい方）の違い" := goalDelta o n

/-! ## Following dependencies -/

reading_phrase coversWords (deps : Digest → Option (List Digest)) (roots : List Digest) (r : List (Digest × List Digest)) :
    "{r}は、{deps}で{roots}からたどった依存の全体である"
  note "起点をすべて含み、各項目の依存先は表のとおりで、依存先もまた一覧に含まれる。" := Reach.Covers deps roots r

/-! ## The command line -/

reading_phrase invocationGet (v : Cli.Invocation) (o : Cli.Opt) : "{v}で{o}に指定された値"
  note "指定されていなければ「値なし」。" := v.get o
reading_phrase invocationLimits (v : Cli.Invocation) : "{v}に適用される資源の上限"
  note "オプションで指定された値があればその値、無ければ既定の値。設定ファイルは読まない。" := v.limits
reading_phrase invocationOptions (v : Cli.Invocation) : "{v}で指定されたオプションと値の組の並び" := v.options
reading_noun limitsWord : "資源の上限" note "1 回の実行に課す時間（秒）とメモリ（メガバイト）の上限。どちらも有限の自然数で、「無制限」を表す値は無い。" := Cli.Limits
reading_phrase limitsTime (l : Cli.Limits) : "{l}の時間の上限（秒）" := l.timeSeconds
reading_phrase limitsMemory (l : Cli.Limits) : "{l}のメモリの上限（メガバイト）" := l.memoryMegabytes
reading_noun defaultLimitsWord : "既定の資源の上限" note "呼び出しが上限を指定しないときに使う値。暫定の値で、実際のパイプラインで計測したあとに調整する。" := Cli.defaultLimits
reading_phrase parseLimitWords (s : String) : "{s}を上限の値として読んだ数"
  note "正の十進の整数だけを読む。0 や数でない文字列は「値なし」。" := Cli.parseLimit s
reading_noun limitKind : "資源の上限の種類（時間かメモリか）" := Cli.LimitKind
reading_noun cliOption : "コマンドラインのオプション" := Cli.Opt
reading_phrase optName (o : Cli.Opt) : "{o}のオプション名" := o.name
reading_noun optTimeLimit : "時間の上限のオプション" note "--time-limit。値は正の整数（秒）。" := Cli.Opt.timeLimit
reading_noun optMemoryLimit : "メモリの上限のオプション" note "--memory-limit。値は正の整数（メガバイト）。" := Cli.Opt.memoryLimit
reading_noun optOut : "出力先のオプション" note "--out。操作が書き込んでよいディレクトリ。" := Cli.Opt.out
reading_noun optSaveResult : "結果の保存先のオプション" note "--save-result。verify が検証の結果を保存するディレクトリ。" := Cli.Opt.saveResult
reading_noun cliOperation : "コマンドの操作" note "コマンドラインで選ぶ操作（verify、check、docs など）。" := Cli.Operation
reading_phrase operationName (o : Cli.Operation) : "{o}の操作の語" := o.name
reading_phrase operationAllowed (o : Cli.Operation) : "{o}で使えるオプションの一覧" := o.allowed
reading_noun rawInput : "打たれたままのコマンドの入力" note "操作の語と、オプション名と値の組の並び。まだ何も確かめていない。" := Cli.Raw
reading_phrase rawOperation (r : Cli.Raw) : "{r}に打たれた操作の語" := r.operation
reading_phrase rawOptions (r : Cli.Raw) : "{r}に打たれたオプション名と値の組の並び" := r.options
reading_phrase parseWords (r : Cli.Raw) : "{r}を確かめた結果（コマンドの呼び出しか、呼び出し方の誤り）" := Cli.parse r
reading_phrase wellFormedWords (v : Cli.Invocation) : "{v}は整った呼び出しである"
  note "その操作で使えるオプションだけが指定され、同じオプションが 2 度無く、必須のオプションがあり、値が受け付けられる形であること。" := Cli.WellFormed v
reading_noun cliOutcome : "操作の結果" := Cli.Outcome
reading_phrase outcomeFailed (s : String) : "処理の失敗（{s}）" note "Flowtract 自身の処理が失敗した。何も結論しない。" := Cli.Outcome.failed s
reading_phrase outcomeInterrupted (k : Cli.LimitKind) : "{k}の上限による中断" note "資源の上限を超えたので実行を止めた。報告は伴わず、何も結論しない。" := Cli.Outcome.interrupted k
reading_phrase outcomeUsage (e : Cli.UsageError) : "呼び出し方の誤り（{e}）" := Cli.Outcome.usage e
reading_phrase outcomeInput (e : Cli.InputError) : "入力が使えないこと（{e}）" := Cli.Outcome.input e
reading_phrase outcomeUnsupported (e : Cli.UnsupportedError) : "対応範囲外であること（{e}）" := Cli.Outcome.unsupported e
reading_phrase outcomeVerified (r : Report) : "判定の出た検証（報告は{r}）" := Cli.Outcome.verified r
reading_noun usageError : "呼び出し方の誤りの種類" := Cli.UsageError
reading_noun inputError : "入力が使えない理由" := Cli.InputError
reading_noun unsupportedError : "対応範囲外である理由" := Cli.UnsupportedError

/-! ## What an operation may do -/

reading_phrase allowedWords (g : Effects.Grant) (e : Effects.Effect) : "{g}のもとで働きかけ{e}が許されること（真偽値）"
  note "読み取りは操作が読む場所だけ、書き込みは指定された出力先へ単純な名前でだけ、置き換えは明示のオプションがあるときだけ、起動はその操作のプログラムだけ。外部との通信は許されない。" := Effects.allowed g e
reading_phrase grantInvocation (g : Effects.Grant) : "{g}のもとになるコマンドの呼び出し" := g.invocation
reading_phrase permittedWords (g : Effects.Grant) (es : List Effects.Effect) : "{es}の働きかけは、{g}のもとでどれも許されている" := Effects.Permitted g es
reading_noun effectWord : "働きかけ" note "操作が外に対して行うこと 1 つ。ファイルの読み書き、通信、プログラムの起動。" := Effects.Effect
reading_phrase effectReadFile (d n : String) : "ディレクトリ{d}のファイル{n}を読むこと" := Effects.Effect.readFile d n
reading_phrase effectCreateFile (d n : String) : "ディレクトリ{d}にファイル{n}を新しく作ること" := Effects.Effect.createFile d n
reading_phrase effectReplaceFile (d n : String) : "ディレクトリ{d}の既にあるファイル{n}を置き換えること" := Effects.Effect.replaceFile d n
reading_phrase effectReplaceGenerated (d n : String) : "ディレクトリ{d}の、生成したまま誰も変えていないファイル{n}を置き換えること" := Effects.Effect.replaceGenerated d n
reading_phrase effectSpawn (p : Effects.Program) : "プログラム{p}を起動すること" := Effects.Effect.spawn p
reading_phrase effectClass (e : Effects.Effect) : "{e}の大分類" := e.cls
reading_noun localWrite : "手元のファイルへの書き込み" := Effects.EffectClass.localWrite
reading_noun programWord : "起動できる外部プログラム" note "決まった一覧（Lean の解釈プログラム、証明検査プログラム、表示モデルの生成プログラムなど）。" := Effects.Program
reading_phrase programsOf (o : Cli.Operation) : "{o}が起動してよいプログラムの一覧" := Effects.programs o
reading_phrase readsOf (o : Cli.Operation) : "{o}が読む場所を指すオプションの一覧" := Effects.reads o
reading_phrase safeNameWords (n : String) : "{n}が単純なファイル名であること（真偽値）"
  note "英数字と -、_、. だけからなり、空でも . でも .. でもない名前。" := Effects.safeName n

/-! ## Readings -/

reading_noun readingBlocks : "読み下しの構造" note "1 行の文と、その下に字下げして並ぶまとまりの入れ子。" := Reading.Blocks
reading_phrase blocksText (b : Reading.Blocks) : "{b}の文字列" := b.text
reading_phrase blocksSegments (b : Reading.Blocks) : "{b}の、画面に渡す断片の並び" := b.segments
reading_noun readingText : "読み下しの文字の列" := Reading.Txt
reading_noun readingGrammar : "読み下しの文法" note "決まった言い方と、定義ごとの型板。カタログ全体で 1 つ。" := Reading.Grammar
reading_phrase blocksOk (G : Reading.Grammar) (b : Reading.Blocks) : "{b}は{G}の読み下しの形である"
  note "外側の段に箇条の項目が無く、行が 1 つ以上あり、どの行の構造も、それより前の行で導入された名前のもとで文法に合うこと。" := b.Ok G
reading_phrase readWords {G : Reading.Grammar} (ix : Reading.Index G) (cs : Reading.Txt) : "{cs}を{ix}で読み戻した構造"
  note "構造がただ 1 つに決まらなければ「値なし」。文字列と文法だけを使う。" := Reading.read ix cs
reading_phrase acceptedWords {G : Reading.Grammar} (ix : Reading.Index G) (b : Reading.Blocks) : "{b}は、{ix}のもとで示してよい読み下しである"
  note "自分の文字列から、自分自身だけが読み戻されること。" := Reading.Accepted ix b
reading_phrase joinedWords (s : List Reading.Segment) : "{s}をつないだ文字列" := Reading.joined s
reading_noun templateWord : "型板" note "決まった語と、名前の付いた穴の並び。" := Reading.Template
reading_phrase templateNames (t : Reading.Template) : "{t}の穴の名前の並び" := t.names
reading_phrase templateCheck (shown : List String) (t : Reading.Template) (own : Bool) : "示すべき引数{shown}についての{t}の検査の結果（作者の型板かどうかは{own}）" := t.check shown own

/-! ## Folded tables -/

reading_noun foldedRow : "畳んだ表の行" := Table.Folded
reading_noun fullRow : "完全な表の行" note "入力の欄と結果。" := Table.Row
reading_phrase agreesWords (f : List Table.Folded) (r : List Table.Row) : "畳んだ表{f}が完全な表{r}の検査に通ること（真偽値）" := Table.agrees f r

/-! ## Propositions compared by key -/

reading_phrase reqDiffAdded (o n : List PropSpec) : "{o}から{n}への比較で追加された命題" := RequirementDiff.added o n
reading_phrase reqDiffChanged (o n : List PropSpec) : "{o}から{n}への比較で変更された命題" := RequirementDiff.changed o n
reading_phrase reqDiffRemoved (o n : List PropSpec) : "{o}から{n}への比較で削除された命題" := RequirementDiff.removed o n

/-! ## Descriptions -/

reading_noun overviewText : "プロジェクトの説明" := Describe.OverviewText
reading_noun outlineText : "目的・目標・手段の説明" := Describe.OutlineText
reading_noun requirementText : "要件の説明" := Describe.RequirementText
reading_noun conditionText : "条件の説明" := Describe.ConditionText
reading_phrase overviewSections (t : Describe.OverviewText) : "{t}を役割つきの節に並べたもの" := t.sections
reading_phrase outlineSections (t : Describe.OutlineText) : "{t}を役割つきの節に並べたもの（目的・目標・手段）" := t.sections
reading_phrase requirementSections (t : Describe.RequirementText) : "{t}を役割つきの節に並べたもの（要件）" := t.sections
reading_phrase conditionSections (t : Describe.ConditionText) : "{t}を役割つきの節に並べたもの（条件）" := t.sections

/-! ## The fixtures of the examples (examples only; no real data) -/

reading_phrase exOrder (i a : Int) : "例の注文の行（注文 ID {i}、金額 {a}）" := Examples.Incremental.order i a
reading_phrase exOrderDml (i a : Int) : "例の MERGE の行（注文 ID {i}、金額 {a}）" := Examples.Dml.order i a
reading_phrase exFixed (t : Sql.Table) : "どの入力でも{t}を返して成功する例のクエリの意味" := Examples.Incremental.fixed t
reading_phrase exSalesAppend (fr : Pipeline.FullRefresh) : "例の、追加で更新する増分更新のノード（全件更新の宣言は{fr}）"
  note "作成のクエリの結果は注文 1・2、増分クエリの結果は注文 3。" := Examples.Incremental.salesAppend fr
reading_noun exDbAbsent : "mart.sales がまだ無い例の入力" := Examples.Incremental.dbAbsent
reading_phrase exDbWith (rows : Sql.Table) : "mart.sales があって行が{rows}である例の入力" := Examples.Incremental.dbWith rows
reading_phrase exWorld (res : Digest → Option (Pipeline.NodeProgram Sql.Query)) (g : Dependency.Graph) (sp : SpecIdentity) :
    "例の検査器の一式（解決表{res}、依存グラフ{g}、仕様{sp}）" := Examples.Incremental.world res g sp
reading_phrase exResInc (m : Pipeline.UpdateMethod) : "更新方式が{m}の、例の増分更新の解決表" := Examples.Incremental.resInc m
reading_noun exGOk : "増分クエリの自己参照を記録した例の依存グラフ" := Examples.Incremental.gOk
reading_phrase exGInc (k : Dependency.NodeKind) (r : Option (List String)) : "mart.sales の種別が{k}、増分クエリの参照が{r}の、例の依存グラフ" := Examples.Incremental.gInc k r
reading_phrase exReqOf (sp : SpecIdentity) (used : AssumptionSet) : "仕様{sp}と、前提{used}を使う証明 1 件の、例の検証の依頼" := Examples.Incremental.reqOf sp used
reading_noun exAPre : "例の、更新前の状態についての前提（既存の mart.sales に金額が NULL の行が無い）" := Examples.Incremental.aPre
reading_noun exSpec0 : "例の仕様（mart.sales、命題 P1、共通の前提 A1）" := Examples.spec₀
reading_noun exImpl0 : "例の実装の識別情報" := Examples.impl₀
reading_noun exOrder0 : "例の依存閉包の並び（stg.orders、mart.sales）" := Examples.order₀
reading_noun exByIdMerge : "例の MERGE の句（キーは列 0、列は 2 つ）" := Examples.Dml.byId

/-! ## Further words of the command line (asked for by the readings of REQ-17 to REQ-22) -/

reading_phrase verifyOutcomeWords (c : Checkers) (r : Flowtract.Request) : "{c}で{r}を判定した操作の結果"
  note "報告を伴う「判定の出た検証」という結果。" := Cli.verifyOutcome c r
reading_noun combinationWord : "処理の軸の組合せ" note "パイプラインの枠組み、SQL の方言、実行エンジンの名前の組。" := Cli.Combination
reading_phrase combinationFramework (k : Cli.Combination) : "{k}の枠組みの名前" := k.framework
reading_phrase combinationSupported (k : Cli.Combination) : "{k}が処理する組合せの一覧にあること（真偽値）" := k.supported
reading_phrase invocationCombination (v : Cli.Invocation) : "{v}が明示した処理の軸の組合せ"
  note "枠組み、方言、実行エンジンの 3 つのオプションがそろったときだけ値がある。" := v.combination
reading_phrase combinationOutcomeWords (v : Cli.Invocation) (f : Cli.Framework) (c : ExecConfig) :
    "{v}の軸の組合せを、読み取った枠組み{f}と実行設定{c}に照らした結果"
  note "食い違いか対応範囲外なら、その結果。問題が無ければ「値なし」で、処理に進む。" := Cli.combinationOutcome v f c
reading_phrase parseFrameworkWords (s : String) : "{s}を枠組みの名前として読んだもの" := Cli.parseFramework s
reading_noun operationVerify : "要件検証の操作（verify）" := Cli.Operation.verify
reading_noun markingsWord : "生成したファイルの種類の一覧" note "Lean のモジュール、JSON の文書、Markdown の文書。" := Effects.markings
reading_phrase generatedAsWords (m : Effects.Marking) (h : String → String) (b : String) : "{m}の印の行（{h}による本体{b}のハッシュ値）に本体を続けた内容" := Effects.generatedAs m h b
reading_phrase refutationsWords (c : Checkers) (r : Flowtract.Request) : "{c}で調べた、{r}について表示する反例の一覧"
  note "異常のある命題のものは載せない。" := Review.refutations c r

/-! ## The check of a reading against the original proposition -/

reading_noun readingLogic : "読み下しが述べる論理" note "どの行がどこまで効くかを表す形。前提と結論、まとめの行と項目。" := Reading.Logic
reading_phrase blocksLogic (b : Reading.Blocks) : "{b}が述べる論理" note "1 行でも使われずに残れば「値なし」。" := b.logic
reading_phrase understandWords {G : Reading.Grammar} (ix : Reading.Index G) (cs : Reading.Txt) : "{cs}を{ix}で読み取った論理"
  note "文字列と文法だけを使う。構造がただ 1 つに決まらなければ「値なし」。" := Reading.understand ix cs
reading_noun readingTerm : "照合用の Lean の項の写し" note "束縛された変数は、内側から数えた番号で表す。" := Reading.Term
reading_phrase termWritten (x : Reading.Term) : "{x}の書かれる部分"
  note "Lean が推論する部分（書かれない引数、束縛の型、照合関数）を空欄にした形。" := x.written
reading_phrase termGapless (x : Reading.Term) : "{x}が空欄無しであること（真偽値）"
  note "Lean の原文のままの部分も、書かれない証明も含まないこと。" := x.gapless
reading_noun readingAsk : "Lean に任せる問い" := Reading.Ask
reading_noun readingJudge : "Lean の判断" note "照合が Lean に任せた問いへの、信頼する答え。" := Reading.Judge
reading_phrase correspondsWords (O : Reading.Judge) (p : List Nat) (a b : Reading.Term) : "{b}は、{O}のもとで、位置{p}にある{a}に対応する"
  note "同じ場所に同じ定数、同じ束縛された変数、同じ種類の束縛、同じ明示の引数、同じ場合分けの枝。" := Reading.Corresponds O p a b
reading_phrase answeredWords (O : Reading.Judge) (ans : Reading.Ask → Bool) (qs : List Reading.Ask) : "問い{qs}についての{ans}は、{O}と合っている" := Reading.Answered O ans qs
reading_phrase checkDifference (ans : Reading.Ask → Bool) (p : List Nat) (a b : Reading.Term) : "{a}と{b}を照合して（開始位置は{p}、Lean の答えは{ans}）見つけた違いの場所"
  note "違いが無ければ「値なし」。" := (Reading.check ans p a b).1
reading_phrase checkQuestions (ans : Reading.Ask → Bool) (p : List Nat) (a b : Reading.Term) : "{a}と{b}を照合して（開始位置は{p}、Lean の答えは{ans}）Lean に任せた問い" := (Reading.check ans p a b).2

end Flowtract.Words
