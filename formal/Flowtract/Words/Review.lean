import Flowtract.Reading.Ja
import Flowtract.Extract
import Flowtract.Describe.Check
import Flowtract.Effects
import Flowtract.Reading.Document
import Flowtract.Reading.Template
import Flowtract.Reading.Columns
import Flowtract.Reading.Parts
import Flowtract.Reading.Logic
import Flowtract.Reading.Term
import Flowtract.Reach
import Flowtract.Table
import Flowtract.Describe.Check
import Flowtract.Notation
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

reading_noun catalogProject : "カタログの元のプロジェクト"
  note "索引に挙がった要件、Lean の宣言を内容識別子から引く表、依存の表などをまとめたもの。" := Catalog.Project
reading_phrase projectGeneral (p : Catalog.Project) : "{p}の索引の要件一覧"
  note "最終テーブルに属するものも属さないものも含む、索引に挙がった要件。" := p.general
reading_phrase projectLibrary (p : Catalog.Project) : "{p}の宣言の表"
  note "内容識別子から Lean の宣言を引く。宣言が手に入らないときは「値なし」。" := p.library
reading_phrase projectDeps (p : Catalog.Project) : "{p}の直接依存の表"
  note "内容識別子から、その宣言が直接依存する宣言の内容識別子の一覧を引く。依存の情報が手に入らないときは「値なし」で、「依存なし」とは区別する。" := p.deps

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
reading_phrase shownConditionDescription (p : Catalog.Part) : "{p}の役割別の説明" := p.description
reading_phrase shownConditionStatements (p : Catalog.Part) : "{p}の文の内容識別子の一覧" := p.statements
reading_phrase shownConditionPropositions (p : Catalog.Part) : "{p}の表示する形式命題の情報" := p.propositions
reading_noun indexRequirement : "索引記載の要件"
  note "抽出器が Lean の索引から取り出した要件 1 つ。文は Lean の名前で持つ。" := Catalog.IndexItem
reading_phrase indexRequirementId (i : Catalog.IndexItem) : "{i}に書かれた要件の識別子" := i.id
reading_phrase indexRequirementTitle (i : Catalog.IndexItem) : "{i}に書かれた要件の題名" := i.title
reading_phrase indexRequirementAttributes (i : Catalog.IndexItem) : "{i}に書かれた属性の一覧" := i.attributes
reading_noun addedByFlowtractWords : "Flowtract が加えたという属性" note "作成者が書いたのではない要件（正常実行）に付く。" := Catalog.addedByFlowtract
reading_phrase indexRequirementParts (i : Catalog.IndexItem) : "{i}に書かれた条件の一覧" := i.parts
reading_noun indexCondition : "索引記載の条件"
  note "抽出器が Lean の索引から取り出した条件 1 つ。文は Lean の名前で持つ。" := Catalog.IndexPart
reading_phrase indexConditionTitle (p : Catalog.IndexPart) : "{p}に書かれた題名" := p.title
reading_phrase indexConditionAbout (p : Catalog.IndexPart) : "{p}に書かれた説明文" := p.about
reading_phrase indexConditionDescription (p : Catalog.IndexPart) : "{p}に書かれた役割ごとの説明" := p.description
reading_phrase indexConditionStatements (p : Catalog.IndexPart) : "{p}を述べる文の名前の一覧" := p.statements
reading_phrase indexConditionPropositions (p : Catalog.IndexPart) : "{p}に書かれた形式命題の情報" := p.propositions
reading_noun purposeItem : "目的のツリーの項目"
  note "目的・目標・手段のどれか 1 つ。識別子、種別、題名、説明、親の項目、挙げている要件を持つ。" := Catalog.Purpose
reading_phrase purposeItemId (g : Catalog.Purpose) : "{g}の識別子" := g.id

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
reading_phrase declExternal (c : Catalog.Decl) : "{c}がカタログの対象外のモジュールのものかどうかの判定値" := c.external
reading_noun libraryEntry : "Leanの宣言の中身"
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
reading_noun leanTerm : "Leanの式" note "エラボレートした Lean の項を、カタログが扱える形にしたもの。" := Catalog.Tm
reading_noun logicNode : "論理構造の木" note "式を、量化、前提、結論、連言などの構造に分けたもの。" := Catalog.Node
reading_phrase nodeToTm (n : Catalog.Node) : "{n}が表す式" := n.toTm
reading_phrase ofTmWords (t : Catalog.Tm) : "{t}を論理構造に分けたもの" := ofTm t

/-! ## What the catalog shows of a statement or a declaration -/

reading_noun statementShown : "文の表示" note "要件のページが文ごとに持つもの。内容識別子と、宣言が手に入るかどうか。" := Catalog.StatementView
reading_phrase statementViewWords (p : Catalog.Project) (d : Digest) : "{p}で内容識別子{d}の文の表示" := statementView p d
reading_noun declShown : "宣言の内容の表示" note "宣言の型の論理構造、型と本体の完全形、参照の一覧。" := Catalog.DeclView
reading_phrase declViewWords (f : String → Option Catalog.Decl) (t : Option (List String)) (u g : List String) (c : Catalog.Decl) :
    "{c}の内容の表示（名前の引き方は{f}、名前だけを示す宣言を経た参照は{t}、参照元は{u}、元になって作られた宣言は{g}）" := declView f t u g c
reading_noun shownWord : "宣言について示すもの" note "内容、人の書いた文、名前とその理由のいずれか。" := Catalog.Shown
reading_phrase shownContent (v : Catalog.DeclView) : "内容まで（{v}）" := Catalog.Shown.content v
reading_phrase shownTexts (c : Catalog.Decl) (g : List String) : "{c}の題名・説明・場所・原文と、それを元に Lean が作った宣言の名前{g}" := Catalog.Shown.texts c g
reading_phrase shownNamed (c : Catalog.Decl) (r : Catalog.Reason) : "{c}の名前だけ（理由は{r}）" := Catalog.Shown.named c r
reading_noun reasonWord : "名前だけを示す理由" := Catalog.Reason
reading_phrase reasonApart (o : String) : "要件からは届かず、Lean が{o}を元に作ったこと" := Catalog.Reason.apart o
reading_phrase reasonReadOff (f : Catalog.Form) (o : String) : "{o}という名前の定義から、{f}として読み取れること" := Catalog.Reason.readOff f o
reading_noun readOffForm : "読み取り方の決まった形" note "構成子、フィールドの取り出し、場合分けの規則など。元の定義を読めば、宣言の述べることが分かる。" := Catalog.Form
reading_phrase declForm (c : Catalog.Decl) : "{c}の、読み取り方の決まった形と元の定義の名前"
  note "決まった形の宣言でなければ「値なし」。" := c.form
reading_phrase displayReadOff (d : Catalog.Display) (x : Catalog.Extraction) (c : Catalog.Decl) (f : Catalog.Form) (o : Catalog.Decl) :
    "{x}を示す{d}で、{c}は、名前だけを示し、内容と原文まで示した{o}から、{f}として読み取れる" := d.ReadOff x c f o
reading_phrase relationsReached (x : Catalog.Extraction) (n : String) : "{x}で、要件が{n}という名前の宣言に届くか、届くかどうかを決められないか" := (Catalog.relationsOf x).reached n
reading_phrase relationsNamed (x : Catalog.Extraction) (n : String) : "{x}で、{n}という名前の宣言を名前だけで示すか" := (Catalog.relationsOf x).named n
reading_phrase extractionPasses (x : Catalog.Extraction) (c : Catalog.Decl) (n : String) : "{x}で、{c}の参照から、名前だけで示す宣言だけを通って、{n}という名前に届く" := Catalog.Passes x.find (Catalog.relationsOf x).named c n
reading_phrase extractionSteps (x : Catalog.Extraction) (n : String) : "{x}で、{n}という名前の宣言が参照する名前の一覧"
  note "カタログの対象外の宣言と、宣言の無い名前では、空。" := Catalog.stepsOf x.find n
reading_phrase extractionShown (x : Catalog.Extraction) (c : Catalog.Decl) : "{x}の中の{c}について示すもの" := x.shown c
reading_phrase displayHas (d : Catalog.Display) (s : Catalog.Shown) : "{d}は、モジュールの中か、どのモジュールにも属さないものの中に、{s}を示す" := d.Has s
reading_phrase extractionLeads (x : Catalog.Extraction) (a b : Catalog.Decl) : "{x}で、{a}から参照を 0 回以上たどって{b}に届く"
  note "途中の宣言は、Lean が作ったものでもよい。再帰を書き直した本体からは、それを使う定義にも届く。カタログの対象外の宣言から先はたどらない。" := x.Leads a b
reading_phrase generatedForWords (x : Catalog.Extraction) (n : String) : "{x}の中で、{n}という名前の宣言を元に Lean が作った宣言の名前の一覧" := (Catalog.relationsOf x).generatedFor n
reading_phrase declViewTypeForm (v : Catalog.DeclView) : "{v}に示す宣言の型の完全形" := v.typeForm
reading_phrase declViewValueForm (v : Catalog.DeclView) : "{v}に示す宣言の本体の完全形"
  note "本体の無い宣言では「値なし」。" := v.valueForm
reading_phrase declViewSignature (v : Catalog.DeclView) : "{v}に示す宣言の型の構造" := v.signature

/-! ## The display model -/

reading_phrase displayWords (n : Nat) (x : Catalog.Extraction) (b : Option Catalog.Extraction) : "{x}から作る表示モデル（比較の基準は{b}、依存は{n}歩まで）" := display n x b
reading_phrase displayCatalog (d : Catalog.Display) : "{d}の要件カタログ" := d.catalog
reading_phrase catalogGeneral (c : Catalog.Catalog) : "{c}の、索引に挙がった要件ごとのページ一覧" := c.general
reading_phrase catalogDiff (c : Catalog.Catalog) : "{c}の比較の結果" := c.diff
reading_noun generalPage : "要件のページ" note "索引に挙がった要件 1 つ（最終テーブルに属するものも属さないものも）と、その文の表示の一覧。" := Catalog.GeneralPage
reading_phrase generalPageItem (g : Catalog.GeneralPage) : "{g}に載る要件" := g.item
reading_phrase generalPageStatements (g : Catalog.GeneralPage) : "{g}の文の表示の一覧" := g.statements

/-! ## Comparing two sets of requirements -/

reading_noun comparison : "要件の比較結果"
  note "2 つの要件の集合を比べて、要件は同じでも依存先に違いのあるもの、依存先を比べられないもの、検証対象の説明の増減を挙げたもの。" := Catalog.Diff
reading_phrase diffWords (n : Nat) (o m : Catalog.Project) : "{o}（古い方）と{m}（新しい方）の比較結果（依存をたどる歩数の上限は{n}）" := diff n o m
reading_phrase diffImpacts (d : Catalog.Diff) : "{d}の、影響があるか確かめられない要件の一覧"
  note "両方の集合にある要件のうち、文と前提の下に違いがあるか、確かめられないもの。ほかに何が変わっていても挙げる。違うのが要件自身の文か前提だけなら、挙げない（要件の変更として挙がる）。" := d.impacts
reading_phrase itemImpactOf (o n : Catalog.GeneralItem) (i : Catalog.Impact) : "要件{o}（古い方）と{n}（新しい方）の影響の判定が{i}であるという結果" := Catalog.ItemImpact.mk o n i
reading_phrase changeAdded {α : Type} (c : Catalog.Change α) : "{c}の追加の一覧" := c.added
reading_phrase changeRemoved {α : Type} (c : Catalog.Change α) : "{c}の古い方にだけある項目の一覧"
  note "変わった項目の古い姿も含む。" := c.removed
reading_phrase changeWords {α : Type} [DecidableEq α] (o n : List α) : "{o}から{n}への追加と削除" := change o n
reading_noun impactWord : "依存の影響の判定" := Catalog.Impact
reading_noun impactUnaffected : "影響なし" note "起点が同じで、推移的な依存も両方の集合で同じと確かめられたこと。" := Catalog.Impact.unaffected
reading_noun impactUnconfirmed : "影響未確認" note "どちらかの集合で、依存をたどりきれなかったこと。" := Catalog.Impact.unconfirmed
reading_phrase impactWords (n : Nat) (po pn : Catalog.Project) (ro rn : List Digest) : "起点{ro}（{po}）と起点{rn}（{pn}）の依存の影響の判定（依存をたどる歩数の上限は{n}）" := impact n po pn ro rn
reading_phrase partChangesWords (o n : Catalog.Part) : "条件{o}（古い方）から{n}（新しい方）への違いの種類" := partChanges o n
reading_noun partChangeWord : "条件の変化の分類" := Catalog.PartChange
reading_noun partDelta : "条件の違い" note "新しい方にだけある条件、古い方にだけある条件、題名で対応づけた違いのある条件の組。" := Catalog.PartDelta
reading_phrase partDeltaAdded (d : Catalog.PartDelta) : "{d}で、新しい方にだけある条件" := d.added
reading_phrase partDeltaRemoved (d : Catalog.PartDelta) : "{d}で、古い方にだけある条件" := d.removed
reading_phrase partDeltaChanged (d : Catalog.PartDelta) : "{d}で、題名で組にした、違いのある条件" := d.changed
reading_noun describeRole : "説明の役割" note "概要、利用シーン、対象外など、説明の中の節の役割。" := Describe.Role
reading_noun describeRoleChange : "説明の変わり方" note "追加、削除、変更のどれか。" := Describe.RoleChange
reading_phrase roleChangesOf (o n : Describe.Description) : "説明{o}（古い方）と{n}（新しい方）で違う役割と、その変わり方の一覧" := Describe.roleChanges o n
reading_noun describeSection : "説明の節" note "説明の中の 1 つの節。役割と中身の組。" := Describe.Section
reading_noun describeDescription : "構造化した説明" note "役割と中身を持つ節の並び。空なら、構造化した説明は無い。" := Describe.Description
reading_phrase sectionRole (s : Describe.Section) : "{s}の役割" := s.role
reading_phrase conditionDeltaWords (o n : Catalog.GeneralItem) : "要件{o}（古い方）と{n}（新しい方）の条件の違い" := conditionDelta o n
reading_phrase conditionsRearrangedWords (o n : Catalog.GeneralItem) : "要件{o}と{n}の条件の違いが並び替えだけであること（真偽値）" := conditionsRearranged o n
reading_phrase substanceWords (o n : Catalog.GeneralItem) : "要件{o}（古い方）から{n}（新しい方）への、保証に関わる変更の種類" := substance o n
reading_noun propositionInfoWord : "命題の記載" note "索引が 1 つの命題について書いていること。識別子、種類、文の名前、前提の名前。" := Catalog.PropositionInfo
reading_phrase propositionCoreWords (p : Catalog.PropositionInfo) : "{p}の、前提を除いた部分（識別子・種類・文）" := p.core
reading_noun substanceWord : "保証に関わる変更の分類" := Catalog.Substance
reading_noun substanceUnformalized : "条件の形式命題が無くなったこと" := Catalog.Substance.unformalized
reading_noun substanceConditionRemoved : "条件が無くなったこと" := Catalog.Substance.conditionRemoved
reading_phrase targetChangesWords (o n : Catalog.Project) (so sn : Schema.Declared) (co cn : DeclaredContracts.Declared) (g : Catalog.GeneralItem) : "{o}（古い方、入力スキーマは{so}、契約は{co}）から{n}（新しい方、入力スキーマは{sn}、契約は{cn}）への、要件{g}の検証対象の、出力の列と宣言の変更の種類"
  note "出力の列が違うこと、前からあった入力テーブルの宣言が変わったこと、外部の処理の契約が違うこと、それぞれが比べられないこと。" := targetChanges o n so sn co cn g
reading_phrase statedColumnsWords (p : Catalog.Project) (t : String) : "{p}が検証対象{t}の出力の列について述べていること（読み取れた列と、その問題）" := p.statedColumns t
reading_phrase reviewEntryChanges (e : Catalog.ReviewEntry) : "{e}に付く、保証に関わる変更の種類" := e.changes
reading_noun reviewGroupTarget : "検証対象の変更" note "要件自身の変更は無く、検証対象の出力の列か、入力テーブルの宣言か、外部の処理の契約が変わったもの。" := Catalog.ReviewGroup.target
reading_phrase reviewListWords (o n : Catalog.Project) (so sn : Schema.Declared) (co cn : DeclaredContracts.Declared) (d : Catalog.Diff) : "{o}（古い方、入力スキーマは{so}、契約は{co}）と{n}（新しい方、入力スキーマは{sn}、契約は{cn}）の両方にある要件の違いの一覧（参照する宣言についての判定は{d}による）"
  note "違いのある要件ごとに 1 行。どの行も、見る目的で分けたまとまりを 1 つ持つ。" := reviewList o n so sn co cn d
reading_noun reviewEntryWord : "違いの一覧の 1 行" note "要件の古い方と新しい方、入れるまとまり、保証に関わる変更の種類。" := Catalog.ReviewEntry
reading_phrase reviewEntryOld (e : Catalog.ReviewEntry) : "{e}の古い方の要件" := e.old
reading_phrase reviewEntryNew (e : Catalog.ReviewEntry) : "{e}の新しい方の要件" := e.new
reading_phrase reviewEntryGroup (e : Catalog.ReviewEntry) : "{e}のまとまり" := e.group
reading_noun reviewGroupWord : "違いのまとまり" note "保証に関わる変更、検証対象の変更、影響未確認、影響の可能性、表示の文だけの変更のどれか。" := Catalog.ReviewGroup
reading_noun reviewGroupText : "表示の文だけの変更" := Catalog.ReviewGroup.text
reading_noun reviewGroupGuarantee : "保証に関わる変更" := Catalog.ReviewGroup.guarantee
reading_phrase itemChangesWords (o n : Catalog.GeneralItem) : "要件{o}（古い方）から{n}（新しい方）への違いの種類" := itemChanges o n
reading_noun purposeChangeWord : "目的のツリーの項目の変化の分類" := Catalog.PurposeChange
reading_phrase purposeChangesWords (o n : Catalog.Purpose) : "項目{o}（古い方）から{n}（新しい方）への違いの種類" := purposeChanges o n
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
reading_phrase invocationOptions (v : Cli.Invocation) : "{v}の指定されたオプションの並び"
  note "オプションと値の組の並び。" := v.options
reading_noun limitsWord : "資源の上限" note "1 回の実行に課す時間（秒）とメモリ（メガバイト）の上限。どちらも有限の自然数で、「無制限」を表す値は無い。" := Cli.Limits
reading_phrase limitsTime (l : Cli.Limits) : "{l}の時間の上限（秒）" := l.timeSeconds
reading_phrase limitsMemory (l : Cli.Limits) : "{l}のメモリの上限（メガバイト）" := l.memoryMegabytes
reading_noun defaultLimitsWord : "既定の資源の上限" note "呼び出しが上限を指定しないときに使う値。暫定の値で、実際のパイプラインで計測したあとに調整する。" := Cli.defaultLimits
reading_phrase parseLimitWords (s : String) : "{s}を上限の値として読んだ数"
  note "正の十進の整数だけを読む。0 や数でない文字列は「値なし」。" := Cli.parseLimit s
reading_noun buildEndWord : "ビルドの終わり方" note "ビルドツールの終了ステータスと、達したと特定できた資源の上限。" := Cli.BuildEnd
reading_phrase buildEndStatus (b : Cli.BuildEnd) : "{b}のうち、ビルドツールの終了ステータス" note "自分で終わらなかったときは値なし。" := b.status
reading_phrase buildEndReached (b : Cli.BuildEnd) : "{b}のうち、達したと特定できた資源の上限" note "特定できなければ値なし。特定できることは OS によって違う。" := b.reached
reading_phrase buildOutcomeWords (b : Cli.BuildEnd) (d : String) : "{b}から決まる、実行の終わり方（詳しい内容は{d}、ビルドが成功なら値なし）" := Cli.buildOutcome b d
reading_noun limitSeenWord : "上限に達したことについて分かっていること" note "シェルが止めたのか、失敗したビルドの中のプログラムが達していたのか。" := Cli.LimitSeen
reading_noun limitKind : "時間かメモリかの別" note "資源の上限の種類（時間かメモリか）。" := Cli.LimitKind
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
reading_phrase rawOperation (r : Cli.Raw) : "{r}の入力された操作の語" := r.operation
reading_phrase rawOptions (r : Cli.Raw) : "{r}の入力されたオプションの並び"
  note "オプション名と値の組を、入力された順に並べたもの。" := r.options
reading_phrase parseWords (r : Cli.Raw) : "{r}を確かめた結果（コマンドの呼び出しか、呼び出し方の誤り）" := Cli.parse r
reading_phrase wellFormedWords (v : Cli.Invocation) : "{v}は整った呼び出しである"
  note "その操作で使えるオプションだけが指定され、同じオプションが 2 度無く、必須のオプションがあり、値が受け付けられる形であること。" := Cli.WellFormed v
reading_noun cliOutcome : "操作の結果" := Cli.Outcome
reading_phrase outcomeFailed (s : String) : "処理の失敗（{s}）" note "Flowtract 自身の処理が失敗したか、実行環境に必要なもの（ツールチェーンなど）が無い。何も結論しない。" := Cli.Outcome.failed s
reading_phrase outcomeInterrupted (k : Cli.LimitKind) : "{k}の上限による中断" note "資源の上限を超えたので実行を止めた。報告は伴わず、何も結論しない。" := Cli.Outcome.interrupted k
reading_phrase outcomeUsage (e : Cli.UsageError) : "呼び出し方の誤り（{e}）" := Cli.Outcome.usage e
reading_phrase outcomeInput (e : Cli.InputError) : "入力が使えないこと（{e}）" := Cli.Outcome.input e
reading_phrase outcomeUnsupported (e : Cli.UnsupportedError) : "対応範囲外であること（{e}）" := Cli.Outcome.unsupported e
reading_phrase outcomeVerified (r : Report) : "判定の出た検証（報告は{r}）" := Cli.Outcome.verified r
reading_noun usageError : "呼び出し方の誤りの種類" := Cli.UsageError
reading_noun inputError : "入力の欠陥の理由" := Cli.InputError
reading_noun unsupportedError : "対応範囲外の理由" := Cli.UnsupportedError

/-! ## What an operation may do -/

reading_phrase allowedWords (g : Effects.Grant) (e : Effects.Effect) : "{g}のもとで働きかけ{e}が許されること（真偽値）"
  note "読み取りは操作が読む場所だけ、書き込みは指定された出力先へ単純な名前でだけ。既にあるファイルの置き換えは、上書きのオプションがあるときか、生成し直す操作が生成したファイルとして置き換えるとき（この判定はファイルが変えられていないかを見ない。それを確かめて置き換え方を選ぶのは、書き方の決定 writeEffect である）だけ。ビルド領域への働きかけ（領域のファイルを書く、ビルド用ディレクトリを作り直す、ソースの写しを置く）は、プロジェクトをビルドする操作が、呼び出しの指定したプロジェクトに対して行うときだけ（オプションは要らない）。パッケージを調べるのは、git に問える呼び出しが、その指定したプロジェクトについて行うときだけ。写す・調べるパッケージは、プロジェクトのマニフェストが挙げるディレクトリだけ。起動はその操作のプログラムだけ（docs の二つの問いは、保存された検証結果の指定があるときだけ）。一時ファイルでの受け渡しは、その docs のビルドツールへの問いだけ。外部との通信は許されない。" := Effects.allowed g e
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
reading_noun programWord : "起動可能な外部プログラム" note "決まった一覧（Lean の解釈プログラム、証明検査プログラム、表示モデルの生成プログラムなど）。" := Effects.Program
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
reading_phrase agreesWords (f : List Table.Folded) (r : List Table.Row) : "畳んだ表{f}が完全な表{r}の検査に通るかどうか" := Table.agrees f r

/-! ## Propositions compared by key -/


/-! ## Descriptions -/

reading_noun overviewText : "プロジェクトか最終テーブルの要件体系の説明" := Describe.OverviewText
reading_noun outlineText : "目的や目標や手段の説明" := Describe.OutlineText
reading_noun requirementText : "要件の説明" := Describe.RequirementText
reading_noun conditionText : "条件の説明" := Describe.ConditionText
reading_phrase overviewSections (t : Describe.OverviewText) : "{t}を役割つきの節に並べたもの" := t.sections
reading_phrase outlineSections (t : Describe.OutlineText) : "{t}を役割つきの節に並べたもの（目的・目標・手段）" := t.sections
reading_phrase requirementSections (t : Describe.RequirementText) : "{t}を役割つきの節に並べたもの（要件）" := t.sections
reading_phrase conditionSections (t : Describe.ConditionText) : "{t}を役割つきの節に並べたもの（条件）" := t.sections

/-! ## The fixtures of the examples (examples only; no real data) -/


/-! ## Further words of the command line (asked for by the readings of REQ-17 to REQ-22) -/

reading_phrase verifyOutcomeWords (c : Checkers) (r : Flowtract.Request) : "{c}で{r}を判定した操作の結果"
  note "報告を伴う「判定の出た検証」という結果。" := Cli.verifyOutcome c r
reading_noun combinationWord : "処理の軸の組合せ" note "パイプラインの枠組み、SQL の方言、実行エンジンの名前の組。" := Cli.Combination
reading_phrase combinationFramework (k : Cli.Combination) : "{k}の枠組みの名前" := k.framework
reading_phrase combinationSupported (k : Cli.Combination) : "{k}が処理する組合せの一覧にあること（真偽値）" := k.supported
reading_phrase invocationCombination (v : Cli.Invocation) : "{v}が明示した処理の軸の組合せ"
  note "枠組み、方言、実行エンジンの 3 つのオプションがそろったときだけ値がある。" := v.combination
reading_phrase combinationOutcomeWords (v : Cli.Invocation) (f : Cli.Framework) (c : ExecConfig) :
    "{v}の軸の組合せを、読み取った枠組み：{f}と実行設定：{c}に照らした結果"
  note "食い違いか対応範囲外なら、その結果。問題が無ければ「値なし」で、処理に進む。" := Cli.combinationOutcome v f c
reading_phrase parseFrameworkWords (s : String) : "{s}を枠組みの名前として読んだもの" := Cli.parseFramework s
reading_noun operationVerify : "要件検証の操作（verify）" := Cli.Operation.verify
reading_noun markingsWord : "生成したファイルの種類の一覧" note "Lean のモジュール、JSON の文書、Markdown の文書、普通のテキスト。" := Effects.markings
reading_phrase generatedAsWords (m : Effects.Marking) (h : String → String) (b : String) : "{m}の印の行（{h}による本体{b}のハッシュ値）に本体を続けた内容" := Effects.generatedAs m h b
reading_phrase refutationsWords (c : Checkers) (r : Flowtract.Request) : "{c}で調べた、{r}について表示する反例の一覧"
  note "異常のある命題のものは載せない。" := Review.refutations c r

/-! ## The check of a reading against the original proposition -/

reading_noun readingLogic : "読み下しの述べる論理" note "どの行がどこまで効くかを表す形。前提と結論、まとめの行と項目。" := Reading.Logic
reading_phrase blocksLogic (b : Reading.Blocks) : "{b}が述べる論理" note "1 行でも使われずに残れば「値なし」。" := b.logic
reading_phrase understandWords {G : Reading.Grammar} (ix : Reading.Index G) (cs : Reading.Txt) : "{cs}を{ix}で読み取った論理"
  note "文字列と文法だけを使う。構造がただ 1 つに決まらなければ「値なし」。" := Reading.understand ix cs
reading_noun readingTerm : "照合用のLeanの項の写し" note "束縛された変数は、内側から数えた番号で表す。" := Reading.Term
reading_phrase termWritten (x : Reading.Term) : "{x}の書かれる部分"
  note "Lean が推論する部分（書かれない引数、束縛の型、照合関数）を空欄にした形。" := x.written
reading_phrase termGapless (x : Reading.Term) : "{x}が空欄無しであること（真偽値）"
  note "Lean の原文のままの部分も、書かれない証明も含まないこと。" := x.gapless
reading_noun readingAsk : "Lean に任せる問い" := Reading.Ask
reading_noun readingJudge : "Leanの判断" note "照合が Lean に任せた問いへの、信頼する答え。" := Reading.Judge
reading_phrase correspondsWords (O : Reading.Judge) (p : List Nat) (a b : Reading.Term) : "{b}は、{O}のもとで、位置{p}にある{a}に対応する"
  note "同じ場所に同じ定数、同じ束縛された変数、同じ種類の束縛、同じ明示の引数、同じ場合分けの枝。書かれない引数、証明、照合関数は、Lean の判断で同じとされればよい。Lean の表記のまま示した部分は元の部分そのもの。" := Reading.Corresponds O p a b
reading_phrase answeredWords (O : Reading.Judge) (ans : Reading.Ask → Bool) (qs : List Reading.Ask) : "問い{qs}についての{ans}は、{O}と合っている" := Reading.Answered O ans qs
reading_phrase checkDifference (ans : Reading.Ask → Bool) (p : List Nat) (a b : Reading.Term) : "{a}と{b}を照合して（開始位置は{p}、Lean の答えは{ans}）見つけた違いの場所"
  note "違いが無ければ「値なし」。" := (Reading.check ans p a b).1
reading_phrase checkQuestions (ans : Reading.Ask → Bool) (p : List Nat) (a b : Reading.Term) : "{a}と{b}を照合して（開始位置は{p}、Lean の答えは{ans}）Lean に任せた問い" := (Reading.check ans p a b).2

/-! ## Round 2 (E5-C2): the catalog as a whole, its pages, results and references -/

reading_phrase projectGoals (p : Catalog.Project) : "{p}の目的のツリー" := p.goals
reading_phrase projectTargetNames (p : Catalog.Project) : "{p}のすべての検証対象の名前"
  note "作者が説明した検証対象、続いて要件が属する検証対象。それぞれ 1 度だけ。" := p.targetNames
reading_phrase projectOfWords (x : Catalog.Extraction) : "{x}から作る、カタログのもとのプロジェクト"
  note "宣言の表と直接依存の表は、抽出した宣言から作る。" := projectOf x
reading_phrase catalogWords (n : Nat) (p : Catalog.Project) (b : Option Catalog.Project) :
    "{p}の要件カタログ（比較の基準：{b}、依存をたどる歩数の上限：{n}）" := catalog n p b
reading_phrase generalItemDirect (g : Catalog.GeneralItem) : "{g}を直接述べる文の内容識別子の一覧"
  note "作者が条件に割り当てた文。" := g.direct
reading_phrase generalItemSupporting (g : Catalog.GeneralItem) : "{g}に付いた文のうち、どの条件にも割り当てられていないものの内容識別子"
  note "要件を支える文・関連する文。" := g.supporting
reading_noun itemRefWord : "要件の参照" note "検証対象の名前と、要件の識別子の組。" := Catalog.ItemRef
reading_phrase itemRefTarget (r : Catalog.ItemRef) : "{r}の検証対象名" := r.target
reading_phrase itemRefId (r : Catalog.ItemRef) : "{r}の要件識別子" := r.id
reading_phrase itemRefNames (r : Catalog.ItemRef) (g : Catalog.GeneralItem) : "{r}が{g}を指すかの判定値" := r.names g
reading_phrase purposeRequirements (g : Catalog.Purpose) : "{g}の挙げる要件の一覧" := g.requirements
reading_phrase purposeTargets (g : Catalog.Purpose) : "{g}の関わる検証対象の一覧" := g.targets
reading_phrase rootedWords (gs : List Catalog.Purpose) (n : Nat) (id : String) : "{gs}で項目{id}から親を{n}歩以内たどると根に着く" := rooted gs n id = true
reading_phrase outlineProblemsWords (p : Catalog.Project) : "{p}の目的のツリーと要件の整理の構造上の問題の一覧"
  note "同じ識別の要件、同じ検証対象の説明、同じ識別子の目的が 2 つ以上あること、親が無いこと、根に着かないこと、参照先の要件が無いか 1 つに決まらないこと、説明も使用も無い検証対象を挙げること。" := outlineProblems p

/-! ### Results -/


/-! ### References of a statement -/

reading_phrase statementViewDigest (v : Catalog.StatementView) : "{v}の内容識別子" := v.digest
reading_phrase statementViewAvailable (v : Catalog.StatementView) : "{v}の宣言が手に入るかどうかの判定値" := v.available
reading_noun moduleViewWord : "モジュールの表示" := Catalog.ModuleView
reading_phrase moduleViewDecls (m : Catalog.ModuleView) : "{m}の宣言の表示の一覧" := m.decls
reading_phrase displayModules (d : Catalog.Display) : "{d}のモジュールごとの表示" := d.modules
reading_phrase displayUnplaced (d : Catalog.Display) : "{d}のどのモジュールにも属さない宣言の表示"
  note "黙って落とさず、ここに示す。" := d.unplaced
reading_phrase extractionFindFn (x : Catalog.Extraction) : "{x}で名前から宣言を探す関数" := x.find
reading_phrase generalOfWords (f : String → Option Catalog.Decl) (i : Catalog.IndexItem) : "索引の要件{i}を、文の名前を{f}で内容識別子に直して表示する形にしたもの"
  note "見つからない名前の文は落とす（索引の診断として別に報告する）。" := generalOf f i
reading_noun itemDeltaWord : "要件の違い" note "新しい方にだけある要件、古い方にだけある要件、同じキーで違いのある要件の組。" := Catalog.ItemDelta
reading_phrase itemDeltaAdded (d : Catalog.ItemDelta) : "{d}の追加された要件" := d.added
reading_phrase itemDeltaChanged (d : Catalog.ItemDelta) : "{d}の変更された要件" := d.changed
reading_phrase requirementDeltaWords (o n : List Catalog.GeneralItem) : "{o}（古い方）と{n}（新しい方）の要件の違い"
  note "両方に同じ内容である要件は除く。キー（索引・最終テーブル・識別子）が同じで違いのある要件が、どちらにもちょうど 1 件あるときだけ、変更として組にする。" := requirementDelta o n
reading_phrase itemDeltaRemoved (d : Catalog.ItemDelta) : "{d}の削除された要件" := d.removed

/-! ### What a requirement page shows of a specification (`Flowtract.Review`) -/

reading_noun refutationScopeModel : "形式モデルの上での反例という範囲"
  note "モデルが許す結果のどれかが文に反するということで、実際の実行環境で起こるとは限らない。" := Review.RefutationScope.formalModel
reading_noun refutationWord : "反例の表示"
  note "どの命題のどの文への反例か、満たす前提、保存された反例の識別値、及ぶ範囲、対象テーブル、通過する依存閉包。どのノードが原因かは示さない。" := Review.Refutation
reading_phrase refutationKey (x : Review.Refutation) : "{x}の反する命題の識別" := x.key
reading_phrase refutationStatement (x : Review.Refutation) : "{x}が反する文の識別値" := x.statement
reading_phrase refutationAssumptions (x : Review.Refutation) : "{x}の満たす前提" := x.assumptions
reading_phrase refutationWitness (x : Review.Refutation) : "{x}の反例の識別値" := x.witness
reading_phrase refutationScope (x : Review.Refutation) : "{x}の及ぶ範囲" := x.scope
reading_phrase refutationTarget (x : Review.Refutation) : "{x}の対象テーブル" := x.target
reading_phrase refutationClosure (x : Review.Refutation) : "{x}の通過する依存閉包" note "文脈として示すもので、原因の診断ではない。" := x.closure
reading_phrase refutationOfWords (c : Checkers) (r : Flowtract.Request) (p : PropSpec) (e : ProofEvidence) :
    "{c}で検査した{r}における{p}への{e}の反例の表示（反例と確認されなければ値なし）"
  note "提出物が反例で、証拠の識別が命題と同じで、要件の判定が反証のときだけ。" := Review.refutationOf c r p e

/-! ### The command line (`Flowtract.Cli`), round 2 -/

reading_noun frameworkWord : "パイプラインの枠組み" note "Dataform か dbt。" := Cli.Framework
reading_noun frameworkDataform : "枠組み Dataform" := Cli.Framework.dataform
reading_noun frameworkDbt : "枠組み dbt" := Cli.Framework.dbt
reading_noun taskWord : "外部のAIの作業の種類" note "要件の形式化、要件の改訂、証明、成果物の修正のどれか。" := Cli.Task
reading_noun taskFormalize : "要件の形式化の作業" := Cli.Task.formalize
reading_noun taskAmend : "要件の改訂の作業" note "既にある要件に、追加、変更、廃止を行う。" := Cli.Task.amend
reading_noun taskProve : "証明の作業" := Cli.Task.prove
reading_noun taskRepair : "成果物の修正の作業" := Cli.Task.repair
reading_phrase parseTaskWords (s : String) : "{s}を作業の種類の名前として読んだ結果"
  note "formalize、amend、prove、repair のどれでもなければ「値なし」。" := Cli.parseTask s
reading_phrase taskOfWords (opts : List (Cli.Opt × String)) : "{opts}が指定する作業の種類"
  note "--task の値から読む。--task が無いか、値が作業の名前でなければ「値なし」。" := Cli.taskOf opts
reading_names Flowtract.Cli.taskOf : "opts" => "オプションの並び"
reading_noun artifactKindRequirement : "要件という成果物の種類" := Cli.ArtifactKind.requirement
reading_noun artifactKindProof : "証明という成果物の種類" := Cli.ArtifactKind.proof
reading_phrase parseArtifactWords (s : String) : "{s}を成果物の種類の名前として読んだ結果"
  note "requirement、proof のどちらでもなければ「値なし」。" := Cli.parseArtifact s
reading_phrase artifactOfWords (opts : List (Cli.Opt × String)) : "{opts}が指定する成果物の種類"
  note "--artifact の値から読む。--artifact が無いか、値が成果物の種類の名前でなければ「値なし」。" := Cli.artifactOf opts
reading_names Flowtract.Cli.artifactOf : "opts" => "オプションの並び"
reading_noun operationDescribe : "操作 describe" note "コマンドライン自身を説明する。" := Cli.Operation.describe
reading_noun operationInstruct : "操作 instruct" note "作業パッケージを渡す。" := Cli.Operation.instruct
reading_noun operationDocs : "カタログを作る操作（docs）" := Cli.Operation.docs
reading_noun operationCheck : "操作 check" note "検証を判定せずに成果物を検査する。" := Cli.Operation.check
reading_noun operationRead : "操作 read" note "コンパイル済み成果物を読み取り、読み取った内容を報告する。SQL は解析せず、何も検証しない。" := Cli.Operation.read
reading_noun operationTranslate : "操作 translate" note "対象と依存閉包のコンパイル済み SQL を形式モデルに変換する。検証ではない。" := Cli.Operation.translate
reading_noun optFrameworkWord : "枠組みのオプション" note "--framework。" := Cli.Opt.framework
reading_noun optDialect : "SQL の方言のオプション" note "--dialect。" := Cli.Opt.dialect
reading_noun optEngine : "実行エンジンのオプション" note "--engine。" := Cli.Opt.engine
reading_noun optProject : "プロジェクトのオプション" note "--project。利用者の Lean プロジェクトのディレクトリ。" := Cli.Opt.project
reading_noun optCompiled : "コンパイル済み成果物のオプション" note "--compiled。" := Cli.Opt.compiled
reading_noun optCompiledIncremental : "増分実行のコンパイル結果のオプション" note "--compiled-incremental（dbt だけ）。" := Cli.Opt.compiledIncremental
reading_noun optCompiledFullRefresh : "全件更新のコンパイル結果のオプション" note "--compiled-full-refresh（dbt だけ）。" := Cli.Opt.compiledFullRefresh
reading_noun optTask : "作業の種類のオプション" note "--task。" := Cli.Opt.task
reading_noun optArtifact : "成果物の種類のオプション" note "--artifact。" := Cli.Opt.artifact
reading_noun optTarget : "対象のオプション" note "--target。" := Cli.Opt.target
reading_noun optResults : "保存した検証結果のオプション" note "--results（docs だけ）。" := Cli.Opt.results
reading_noun optOverwrite : "上書きのオプション" note "--overwrite。" := Cli.Opt.overwrite
reading_phrase rawMk (o : String) (os : List (String × String)) : "操作の語：{o}とオプションの並び：{os}からなる、打たれたままの入力" := Cli.Raw.mk o os
reading_phrase combinationDialect (k : Cli.Combination) : "{k}の方言の名前" := k.dialect
reading_phrase combinationEngine (k : Cli.Combination) : "{k}の実行エンジンの名前" := k.engine
reading_phrase inputErrorArtifact (d : String) : "コンパイル済み成果物・仕様・与えられた作成物のどれかが無い・読めない・食い違っていること（{d}）" := Cli.InputError.artifact d
reading_phrase outcomeChecked (n : Nat) : "検査した成果物（問題{n}件）" note "0 件なら問題の無い成果物。" := Cli.Outcome.checked n
reading_noun outcomeDelivered : "答えを届けたこと" note "説明、作業パッケージ、カタログなど。" := Cli.Outcome.delivered
reading_phrase outcomeExitClass (o : Cli.Outcome) : "{o}から決まる終了の大分類" := o.exitClass
reading_phrase resolveTargetWords (g : Dependency.Graph) (n : String) : "{g}で名前{n}が指す対象のノード（候補がちょうど 1 つのときだけ）"
  note "候補が無ければ不明、複数あれば候補をすべて挙げた「あいまい」の誤り。優先の規則で選ばない。" := Cli.resolveTarget g n
reading_noun describeWord : "コマンドラインの説明" note "操作とそのオプション、終了コードと大分類、既定の資源の上限、注記。構文解析と終了コードが使う表から求める。" := Cli.describe
reading_noun descriptionWord : "コマンドラインの説明の内容" := Cli.Description
reading_phrase descriptionExitCodes (d : Cli.Description) : "{d}の終了コードと大分類の一覧" := d.exitCodes
reading_phrase descriptionOperations (d : Cli.Description) : "{d}の操作の説明の一覧" := d.operations

/-! ### Effects, round 2 -/

reading_phrase effectWriteArea (p n : String) : "プロジェクト{p}のビルド領域に Flowtract のファイル{n}を書くこと"
  note "ファイルはロックのファイルだけ。" := Effects.Effect.writeArea p n
reading_phrase effectClearArea (p : String) : "プロジェクト{p}のビルド領域のビルドのディレクトリを作り直すこと" := Effects.Effect.clearArea p
reading_phrase effectFillArea (p : String) (ps : List String) : "プロジェクト{p}とローカルパスのパッケージ{ps}のソースの写しを、そのプロジェクトのビルド領域の、この実行のディレクトリに置くこと"
  note "プロジェクトと、ローカルパスで挙げたパッケージのファイル（.lake、.flowtract、.git を除く）。リンクはたどらない。" := Effects.Effect.fillArea p ps
reading_phrase effectLookAtPackages (p : String) (ps : List String) : "プロジェクト{p}のパッケージ{ps}を調べること"
  note "リビジョンを固定したものは、在ることと、それ自身のリポジトリであることを確かめる。ローカルパスのものは、docs が、保存された結果と比べるためにソースを読む。書き込みはしない。" := Effects.Effect.lookAtPackages p ps
reading_phrase effectHandOver (p : Effects.Program) : "プログラム{p}に一時ファイルで一覧を渡すこと"
  note "システムの一時ファイルのディレクトリの、新しいファイル。プログラムが終わったら消す（Flowtract が強制終了されれば残る）。" := Effects.Effect.handOver p
reading_noun effectClassHandOver : "一時ファイルでの受け渡しという分類" := Effects.EffectClass.handOver
reading_noun buildStateQueryWord : "ビルドツールへの問い" note "コンパイル済みのモジュールが今のソースのものかどうか。何もビルドしない。" := Effects.Program.buildStateQuery
reading_phrase isQuestionWords (p : Effects.Program) : "{p}は、答えを聞くためだけに起動するプログラムである"
  note "git への問いと、ビルドツールへの問い。" := p.isQuestion = true
reading_phrase projectOptionWords (o : Cli.Operation) : "{o}のプロジェクトを指すオプション"
  note "docs では、仕様のディレクトリのオプション。" := Effects.projectOption o
reading_phrase looksAtPackagesWords (i : Cli.Invocation) : "{i}はパッケージを調べる"
  note "git に問える呼び出し。" := Effects.looksAtPackages i = true
reading_phrase effectReadOutput (d n : String) : "出力先{d}に既にあるファイル{n}を読むこと" := Effects.Effect.readOutput d n
reading_phrase effectRemoveRecorded (d n : String) : "出力先{d}にある、以前のカタログのファイル{n}を削除すること" := Effects.Effect.removeRecorded d n
reading_noun effectClassRemoval : "以前のカタログのファイルの削除という分類" := Effects.EffectClass.outputRemoval
reading_phrase effectReadsFrom (e : Effects.Effect) : "{e}が中のファイルを読むディレクトリの一覧" := e.readsFrom
reading_phrase effectRemoves (e : Effects.Effect) : "{e}は、既にあるものを削除する働きかけである" := e.removes = true
reading_phrase writesCatalogWords (o : Cli.Operation) : "{o}はカタログを書く操作である" := Effects.writesCatalog o = true
reading_phrase nameOkWords (o : Cli.Operation) (n : String) : "{o}が出力先に書いてよいファイルの名前は{n}を含む"
  note "素直な名前。docs では、部分がすべて素直な名前の相対パスも。" := Effects.nameOk o n = true
reading_phrase safePathWords (n : String) : "{n}は、部分がすべて単純な名前の相対パスである" note "区切りは /。親のディレクトリ（..）を含まない。" := Effects.safePath n = true
reading_phrase recordedFilesWords (h : String → String) (c : String) : "記録{c}から読む、以前のカタログのファイルの名前の一覧（ハッシュ：{h}、Flowtract が書いたままの記録でなければ値なし）" := Effects.recordedFiles h c
reading_phrase effectNetwork (h : String) : "相手{h}との通信" := Effects.Effect.network h
reading_noun effectClassWrite : "ビルド領域への働きかけという分類" := Effects.EffectClass.buildArea
reading_noun effectClassNetwork : "手元の計算機の外との通信という分類" := Effects.EffectClass.externalCommunication
reading_phrase buildsWords (o : Cli.Operation) : "{o}は利用者の Lean プロジェクトをビルドする"
  note "Lean のビルドツールを起動できる操作。これらだけがビルド領域を使う。" := Effects.builds o = true
reading_noun areaFilesWord : "ビルド領域にある Flowtract 自身のファイルの一覧" note "ロックのファイルだけ。" := Effects.areaFiles
reading_phrase writableWords (g : Effects.Grant) (d n : String) : "{g}のもとで、ディレクトリ{d}にファイル{n}を書いてよい"
  note "操作が書き込む操作で、d が呼び出しの指定した出力先で、操作の読む場所でなく、名前が単純であること。この判定は書き込みの種類を区別しない。既にあるファイルの置き換えに上書きの指定が要ることや、生成し直す操作が変更されていない生成ファイルを置き換える場合は、許可の判定 allowed と書き方の決定 writeEffect が定める。" := Effects.writable g d n = true
reading_noun markingWord : "印の行の書き方" note "ハッシュ値の前に置く文字列と後に置く文字列。" := Effects.Marking
reading_phrase markingLine (m : Effects.Marking) (h : String) : "{m}によるハッシュ値{h}の印の行" := m.line h
reading_phrase unchangedWords (h : String → String) (c : String) : "内容{c}は、{h}で求めた印の行から、生成したまま変更されていないと判定される"
  note "1 行目が、残り全体のハッシュ値を持つどれかの種類の印の行と一致するとき。" := Effects.unchanged h c = true
reading_phrase writeEffectWords (h : String → String) (rg ov inp : Bool) (ex : Option String) (d n : String) :
    "既にある内容{ex}のもとで、ディレクトリ{d}にファイル{n}を書くときの働きかけ（生成し直すものか：{rg}、上書きの指定：{ov}、入力として読むファイルか：{inp}、ハッシュ：{h}、書かないなら値なし）"
  note "ファイルが無ければ作る。上書きの指定があれば置き換える。ただし、入力として読むファイルには、上書きの指定は効かない。生成し直すもので変更されていなければ生成したファイルとして置き換える。それ以外は書かない。" := Effects.writeEffect h rg ov inp ex d n
reading_phrase changedWords (h : String → String) (c : String) : "内容{c}は、{h}で求めた印の行から、生成したままではないと判定される"
  note "Flowtract が生成したファイルではないか、人が手を入れている。" := Effects.unchanged h c = false
reading_noun textMarkingWord : "普通のテキストの印の行の書き方" := Effects.textMarking
reading_noun filesWord : "ファイル一式" note "ディレクトリとファイル名の組ごとの、そこにあるファイルの内容（無ければ値なし）。" := Effects.Files
reading_noun outputFileWord : "出力ファイル" note "ディレクトリ、ファイル名、書く内容。" := Effects.Output
reading_phrase outputPlace (o : Effects.Output) : "{o}の場所" note "ディレクトリとファイル名の組。" := o.place
reading_noun outputPlaceFn : "書き込み位置の取り出し" note "出力ファイルに、そのディレクトリとファイル名の組を対応させる関数。" := Effects.Output.place
reading_phrase replaceCatalogWords (inp : String × String → Bool) (fs : Effects.Files) (rs : List (String × String)) (os : List Effects.Output) :
    "{fs}のもとで、記録に挙がった場所{rs}のファイルを除き、カタログの出力ファイル{os}を書いたあとのファイルの内容（読むファイルの場所：{inp}、書き直せないなら値なし）"
  note "読むファイルの場所や、記録に無い既存のファイルの場所が含まれるときは、何も削除せず、何も書かない。" := Effects.replaceCatalog inp fs rs os
reading_phrase writeOutputsWords (h : String → String) (rg ov : Bool) (inp : String × String → Bool) (fs : Effects.Files) (os : List Effects.Output) :
    "{fs}のもとで出力ファイル{os}を書いたあとのファイルの内容（生成し直すものか：{rg}、上書きの指定：{ov}、入力として読む場所：{inp}、ハッシュ：{h}、1 つでも書けなければ何も書かず値なし）"
  note "すべての出力ファイルの書き方を先に決め、1 つでも書けないものがあれば何も書かない。" := Effects.writeOutputs h rg ov inp fs os

/-! ### Readings (`Flowtract.Reading`), round 2 -/

reading_phrase readingIndexOf (G : Reading.Grammar) : "{G}の読み戻しの索引"
  note "速さのためだけの表。どの規則がどこから書けるかを引く。" := Reading.Index G
reading_phrase termPlain (x : Reading.Term) : "{x}が欠けた所の無い写しであるかの判定値"
  note "Lean の原文の部分、書かれない証明、写せなかった部分のどれも含まないこと。元の命題の写しは、いつもこれを満たす。" := x.plain
reading_phrase argsPlain (as : Reading.Args) : "引数の並び{as}に、Lean の表記のままの部分・書かれていない証明・不明な部分が無いかの判定値" := as.plain
reading_phrase termKnown (x : Reading.Term) : "{x}が写せなかった部分を含まないかの判定値"
  note "Lean の原文の部分と書かれない証明は許す。" := x.known
reading_phrase argsKnown (as : Reading.Args) : "引数の並び{as}が写せなかった部分を含まないかの判定値" := as.known
reading_phrase termProofless (x : Reading.Term) : "{x}が書かれない証明を含まないかの判定値" := x.proofless
reading_phrase termResolved (x : Reading.Term) : "{x}の原文の部分を Lean が読んだ項に置き換えたもの" := x.resolved
reading_noun readingArgs : "照合用の引数の並び" note "引数ごとに、書かれるかどうかの印と、その項の写し。" := Reading.Args
reading_phrase argsCorrespondWords (O : Reading.Judge) (p : List Nat) (i : Nat) (as bs : Reading.Args) :
    "引数の並び{bs}は、{O}のもとで、位置{p}の{i}番目の場所から順に{as}に対応する"
  note "書かれる引数は対応し、書かれない引数は等しいか Lean にとって同じで、書かれるかどうかの印も同じ。" := Reading.ArgsCorrespond O p i as bs

/-! ### Dependencies, tables, obligations -/

reading_phrase reachWords (deps : Digest → Option (List Digest)) (n : Nat) (ws : List Digest) (acc : List (Digest × List Digest)) :
    "{deps}をたどって、起点{ws}から届くものを、それまでの結果{acc}に、それぞれの直接の依存先つきで加えた一覧（{n}歩以内に決まらなければ値なし）"
  note "届く範囲のどこかで依存の情報が入手できないときも値なしで、「依存なし」とは扱わない。一度訪れたものは再び訪れない。" := Reach.reach deps n ws acc
reading_phrase reachImplWords (deps : Digest → Option (List Digest)) (n : Nat) (ws : List Digest) (acc : List (Digest × List Digest)) :
    "実行される高速な探索で、{deps}をたどって起点{ws}から届くものを{acc}に加えた一覧（歩数の上限：{n}）" := Reach.reachImpl deps n ws acc
reading_phrase tableApplies (cs : List Table.Cell) (ss : List String) : "折りたたんだ行{cs}が入力{ss}に当てはまるかの判定値"
  note "同じ数の欄で、欄ごとに当てはまること。" := Table.applies cs ss
reading_phrase tableCellValue (t : String) : "値{t}の欄" := Table.Cell.value t

/-! ### Round 2: partial applications and constructors -/

reading_phrase changeOf (α : Type) : "{α}の追加と削除の一覧の組" := Catalog.Change α
reading_phrase partMk (t a : String) (ss : List Digest) (d : Describe.Description) (ps : List Catalog.PropositionInfo) :
    "題名：{t}、説明文：{a}、文の内容識別子：{ss}、役割別の説明：{d}、形式命題の情報：{ps}からなるカタログの条件" := Catalog.Part.mk t a ss d ps
reading_phrase itemRefNamesFn (r : Catalog.ItemRef) : "要件ごとに{r}が指すかを判定する関数" := r.names
reading_phrase statementViewFn (p : Catalog.Project) : "{p}で内容識別子から文の表示を作る関数" := Catalog.statementView p
reading_phrase extractionViewWords (x : Catalog.Extraction) (c : Catalog.Decl) : "{x}での宣言{c}の表示"
  note "参照元の一覧つき。" := x.view c
reading_noun nodeToTmFn : "論理構造の木を式に戻す関数" := Catalog.Node.toTm
reading_noun reachFn : "依存の探索（定義どおりのもの）" := @Reach.reach
reading_noun reachImplFn : "依存の探索（実行される高速なもの）" := @Reach.reachImpl

/-! ### Round 2: the logical structure of a statement as the catalog extracts it (`Flowtract.Catalog.Node`) -/

reading_noun binderKindDefault : "明示の束縛" := Catalog.BinderKind.default
reading_noun binderWord : "先頭の束縛" note "全称の変数と型、または前提。" := Catalog.Binder
reading_phrase binderVar (x : String) (k : Catalog.BinderKind) (p : Bool) (ty : Catalog.Node) : "変数{x}の束縛（種類：{k}、型が命題か：{p}、型：{ty}）" := Catalog.Binder.var x k p ty
reading_phrase binderHyp (x : String) (k : Catalog.BinderKind) (a : Catalog.Node) : "前提{x}の束縛（種類：{k}、前提：{a}）" := Catalog.Binder.hyp x k a
reading_phrase litStr (s : String) : "文字列の定数{s}" := Catalog.Lit.str s
reading_phrase nodeVar (i : Nat) (n : String) : "変数{n}（内側から数えて位置{i}の束縛、最も内側が位置 0）の構造" := Catalog.Node.var i n
reading_phrase nodeRef (n : String) (ls : List Catalog.Lvl) : "定義{n}への参照（宇宙レベル：{ls}）の構造" := Catalog.Node.ref n ls
reading_phrase nodeLit (l : Catalog.Lit) : "定数{l}の構造" := Catalog.Node.lit l
reading_phrase nodeApp (f a : Catalog.Node) : "{f}を{a}に適用した構造" := Catalog.Node.app f a
reading_phrase nodeAll (x : String) (k : Catalog.BinderKind) (p : Bool) (ty b : Catalog.Node) : "全称の束縛{x}（種類：{k}、型が命題か：{p}、型：{ty}）の下の{b}という構造" := Catalog.Node.all x k p ty b
reading_phrase nodeImp (x : String) (k : Catalog.BinderKind) (a b : Catalog.Node) : "前提{x}（種類：{k}）：{a}の下の{b}という構造" := Catalog.Node.imp x k a b
reading_phrase nodeEx (ls : List Catalog.Lvl) (x : String) (k : Catalog.BinderKind) (ty b : Catalog.Node) : "存在の束縛{x}（宇宙レベル：{ls}、種類：{k}、型：{ty}）の下の{b}という構造" := Catalog.Node.ex ls x k ty b
reading_phrase nodeAnd (a b : Catalog.Node) : "{a}と{b}の連言の構造" := Catalog.Node.and a b
reading_phrase nodeEq (ls : List Catalog.Lvl) (ty a b : Catalog.Node) : "型{ty}（宇宙レベル：{ls}）での{a}と{b}の等式の構造" := Catalog.Node.eq ls ty a b
reading_phrase tmApp (f a : Catalog.Tm) : "式{f}を式{a}に適用した式" := Catalog.Tm.app f a
reading_noun tokWord : "完全形の語" note "表記そのものの語（記号）、式の中の名前や文字列、数のいずれか。" := Catalog.Tok
reading_phrase tokSym (s : String) : "記号の語{s}" := Catalog.Tok.sym s
reading_phrase tokStr (s : String) : "名前・文字列の語{s}" := Catalog.Tok.str s
reading_phrase tmTokens (t : Catalog.Tm) : "{t}の完全形の語の並び" note "前置の表記で、すべての欄を順に並べたもの。省略も折りたたみもしない。" := t.tokens
reading_phrase telescopeWords (n : Catalog.Node) : "{n}の先頭の束縛の並びと、残り（結論）の組" := Catalog.telescope n
reading_phrase closeWords (bs : List Catalog.Binder) (n : Catalog.Node) : "束縛の並び{bs}を{n}の前に戻した構造" := Catalog.close bs n

/-! ### Round 2: values of structures shown in readings, and the remaining command-line words -/

reading_phrase diffTargetInfos (d : Catalog.Diff) : "{d}の説明された検証対象の増減" := d.targetInfos
reading_phrase changeMk {α : Type} (a r : List α) : "追加：{a}と削除：{r}の組" := Catalog.Change.mk a r
reading_phrase combinationMk (f d e : String) : "枠組み：{f}、方言：{d}、実行エンジン：{e}の組合せ" := Cli.Combination.mk f d e
reading_phrase invocationMk (o : Cli.Operation) (os : List (Cli.Opt × String)) : "操作：{o}とオプションの並び：{os}からなるコマンドの呼び出し" := Cli.Invocation.mk o os
reading_phrase invocationFormat (v : Cli.Invocation) : "{v}の出力の形式"
  note "指定が無ければ、その操作の既定の形式。" := v.format
reading_phrase invocationRequirementsRoot (v : Cli.Invocation) : "{v}で仕様を読むディレクトリ（無ければ値なし）"
  note "指定されたディレクトリ、または プロジェクトそのもの。" := v.requirementsRoot
reading_noun formatJson : "機械可読の形式（JSON）" := Cli.Format.json
reading_phrase outputFormat (x : Cli.Output) : "{x}の形式" := x.format
reading_phrase outputOutcome (x : Cli.Output) : "{x}の出力する結果" := x.outcome
reading_phrase outputMk (f : Cli.Format) (o : Cli.Outcome) : "形式{f}で書いた結果{o}" := Cli.Output.mk f o
reading_noun operationDocWord : "操作の説明" note "操作、その語、必須のオプション、任意のオプション。" := Cli.OperationDoc
reading_phrase operationDocOperation (d : Cli.OperationDoc) : "{d}の操作" := d.operation
reading_phrase operationDocName (d : Cli.OperationDoc) : "{d}の操作名" := d.name
reading_phrase operationDocRequired (d : Cli.OperationDoc) : "{d}の必須のオプションの名前" := d.required
reading_phrase operationDocOptional (d : Cli.OperationDoc) : "{d}の任意のオプションの名前" := d.optional
reading_phrase usageUnknownOption (n : String) : "知らないオプション{n}" := Cli.UsageError.unknownOption n
reading_phrase usageDuplicateOption (o : Cli.Opt) : "{o}が 2 度以上指定されていること" := Cli.UsageError.duplicateOption o
reading_phrase usageMissingOption (o : Cli.Opt) : "必須の{o}が無いこと" := Cli.UsageError.missingOption o
reading_phrase usageInvalidValue (o : Cli.Opt) (v : String) : "{o}に受け付けない値{v}が指定されていること" := Cli.UsageError.invalidValue o v
reading_noun exitCodeFn : "操作の結果から終了コードを求める関数" := Cli.exitCode
reading_phrase readRootsWords (v : Cli.Invocation) : "{v}が読んでよい場所（ディレクトリかファイル）の一覧" := Effects.readRoots v
reading_phrase outRootsWords (v : Cli.Invocation) : "{v}が書き込み先として指定したディレクトリの一覧"
  note "出力ディレクトリと、検証結果の保存先。" := Effects.outRoots v
reading_phrase writesWords (o : Cli.Operation) : "{o}は出力先にファイルを書くことのある操作である" := Effects.writes o = true

/-! ### Round 2: the extractor's diagnostics and comparisons of declarations -/

reading_phrase diagReported (p : Catalog.Problem) : "抽出器が報告した問題{p}" := Catalog.Diagnostic.reported p
reading_phrase diagUnresolved (d n : String) : "宣言{d}の参照する名前{n}が解決できないこと" := Catalog.Diagnostic.unresolved d n
reading_phrase diagNoDependencies (d : String) : "宣言{d}の依存が手に入らないこと" := Catalog.Diagnostic.noDependencies d
reading_phrase diagMissingStatement (i n : String) : "索引の要件{i}が挙げる文{n}が抽出されていないこと" := Catalog.Diagnostic.missingStatement i n
reading_phrase diagnosticsWords (f : String → Option Catalog.Decl) (x : Catalog.Extraction) : "{x}の、名前の引き方{f}による診断の一覧"
  note "抽出器の報告、宣言ごとの診断（原文が無い、名前が解決できない、依存が手に入らない、モジュールに属さない）、索引の文が抽出されていないこと。" := Catalog.diagnostics f x
reading_phrase displayDiagnostics (d : Catalog.Display) : "{d}の診断の一覧" := d.diagnostics
reading_phrase extractionProblems (x : Catalog.Extraction) : "{x}の抽出器の報告した問題の一覧" := x.problems
reading_phrase extractionByDigest (x : Catalog.Extraction) (d : Digest) : "{x}で内容識別子{d}の宣言（無ければ値なし）" := x.byDigest d
reading_phrase indexItemStatements (i : Catalog.IndexItem) : "{i}の文の名前の一覧" := i.statements
reading_phrase entryMembers (e : Catalog.Entry) : "{e}の構成要素の名前の一覧" note "帰納型の構成子、構造体の項目など、その意味をなすもの。" := e.members
reading_phrase declViewThrough (v : Catalog.DeclView) : "{v}の、名前だけで示す宣言を通した参照の一覧" note "名前ごとの解決の結果つき。すべてはたどれないときは「値なし」。" := v.through
reading_phrase declViewReferences (v : Catalog.DeclView) : "{v}の参照の一覧" note "名前ごとの解決の結果つき。" := v.references
reading_phrase depsOfWords (f : String → Option Catalog.Decl) (c : Catalog.Decl) : "名前の引き方{f}で求めた{c}の直接の依存（手に入らなければ値なし）"
  note "外部の宣言は依存の無い葉。参照する宣言のどれかが抽出されていなければ値なし。" := Catalog.depsOf f c
reading_phrase nameTableWords (x : Catalog.Extraction) : "{x}の名前から宣言を引く表" := Catalog.nameTable x
reading_phrase tableOfWords {α β : Type} (k : α → String) (v : α → β) (l : List α) : "{l}の要素を{k}で表引きし、最初の要素の{v}を値とする表" := Catalog.tableOf k v l
reading_phrase usersWords (x : Catalog.Extraction) (p : String → Bool) (t : Catalog.Decl → List String) : "{x}で名前ごとに、それを参照する宣言を引く表（名前だけを示すものは{p}、それを経た参照は{t}）" := Catalog.users x p t
reading_noun declChangeConclusionUnconfirmed : "結論を比べられないという変化" note "2 つの文の変数と前提の数が違い、結論の変数を名前で対応づけられない。同じとも違うとも言わない。" := Catalog.DeclChange.conclusionUnconfirmed
reading_phrase declChangesAdded (d : Catalog.DeclChanges) : "{d}の追加された宣言" := d.added
reading_phrase declChangesChanged (d : Catalog.DeclChanges) : "{d}の変更された宣言" := d.changed
reading_phrase declChangesRemoved (d : Catalog.DeclChanges) : "{d}の削除された宣言" := d.removed
reading_phrase declChangesWords (o n : Catalog.Extraction) : "{o}（古い方）から{n}（新しい方）への宣言の追加・削除・変更" := Catalog.declChanges o n
reading_phrase declChangeKindsWords (o n : Catalog.Entry) : "宣言の中身{o}（古い方）から{n}（新しい方）への変化の種類の一覧" := Catalog.declChangeKinds o n
reading_phrase conclusionChangeWords (a b : List Catalog.Binder × Node) : "{a}から{b}への結論の変化の一覧"
  note "変数と前提の数が同じなら結論をそのまま比べる。違えば、変数を名前で対応づけて比べ、対応づけられなければ（前提を指す所があるときも）結論の比較は未確認とする。" := Catalog.conclusionChange a b
reading_phrase textChangeName (t : Catalog.TextChange) : "{t}の宣言の名前" := t.name
reading_phrase textChangesWords (o n : Catalog.Extraction) : "{o}（古い方）から{n}（新しい方）への原文と説明の変化の一覧" := Catalog.textChanges o n
reading_phrase isChainWords (r : String → List String) (l : List String) : "{l}の各宣言が{r}で次の宣言を参照するかの判定値" := Catalog.isChain r l
reading_phrase mkAppWords (f a : Catalog.Node) : "{f}を{a}に適用した論理構造（論理の定数なら、その構造）" := Catalog.mkApp f a

/-! ### Round 2: more partial applications and constructors -/

reading_phrase depsOfFn (f : String → Option Catalog.Decl) : "名前の引き方{f}で宣言の直接の依存を求める関数"
  note "対象外のモジュールの宣言は、依存の無いものとして扱う（たどらない）。参照する名前のどれかが見つからなければ「値なし」。" := Catalog.depsOf f
reading_phrase generalOfFn (f : String → Option Catalog.Decl) : "名前の引き方{f}で索引の要件を表示する形にする関数" := Catalog.generalOf f
reading_noun cellValueFn : "値から、その値の欄を作る関数" := Flowtract.Table.Cell.value
reading_phrase regeneratesValue (o : Cli.Operation) : "{o}が生成し直すファイルを書くかの判定値" := Effects.regenerates o

/-! ## The pages of a requirement system, and the symbols of the formulas (E5-C3) -/

reading_phrase systemItemsWords (g : String) (s : Spec.System) : "{s}の要件から作る、索引{g}の要件の一覧"
  note "作成者の要件に続けて、Flowtract が加える正常実行の要件が並ぶ。" := Describe.Check.systemItems g s
reading_phrase shownRequirementsWords (s : Spec.System) : "{s}のうちカタログに並べる要件（それぞれに、Flowtract が加えたかどうかの真偽値が付く）の一覧"
  note "作成者の要件に続けて、Flowtract が加える正常実行の要件が並ぶ。どちらかは、識別子ではなく、どこから来た要件かで決まる。" := Describe.Check.shownRequirements s
reading_phrase shownStatementWords (a : Bool) (p : Spec.Proposition) : "{p}の内容として示す定数の名前（Flowtract が加えたか：{a}）"
  note "作成者の命題なら要件の文、Flowtract が加えた正常実行の命題なら証明目標の定義の名前。" := Describe.Check.shownStatement a p
reading_phrase propositionInfoWords (a : Bool) (p : Spec.Proposition) : "{p}についてカタログが持つ情報（Flowtract が加えたか：{a}）"
  note "識別子、種類、内容として示す定数の名前（作成者の命題なら要件の文、Flowtract が加えた正常実行の命題なら証明目標の定義）、その命題だけに置く前提の名前。" := Describe.Check.propositionInfo a p
reading_phrase shownCommonWords (g : Catalog.GeneralItem) : "{g}に載る共通の前提の名前の一覧" := Describe.Check.shownCommonAssumptions g
reading_phrase kindWordWords (k : ObligationKind) : "{k}をカタログに示す語" := Describe.Check.kindWord k
reading_phrase indexRequirementStatements (i : Catalog.IndexItem) : "{i}が挙げる文の名前の一覧" := i.statements
reading_noun notationRule : "記号の規則" note "数学記法の規則 1 つと、その説明の項目。記号、値の種類、読み方、意味など。" := Notation.Rule
reading_phrase notationRuleId (r : Notation.Rule) : "{r}の識別子" := r.id
reading_phrase notationRuleSym (r : Notation.Rule) : "{r}の記号" := r.sym
reading_phrase notationRuleGroup (r : Notation.Rule) : "{r}の値の種類" := r.group
reading_phrase notationRuleRead (r : Notation.Rule) : "{r}の読み方" := r.read
reading_phrase notationRuleMean (r : Notation.Rule) : "{r}の意味の説明" := r.mean
reading_noun notationRules : "記号の規則の一覧" := Notation.rules
reading_phrase notationEntries (u : List String) : "規則{u}の説明の項目の一覧（項目の無い規則があれば値なし）" := Notation.entries? u

reading_phrase propositionInfoFn (a : Bool) : "要件体系の形式命題から、カタログが持つ情報を作る関数（Flowtract が加えたか：{a}）" := Describe.Check.propositionInfo a
reading_phrase propositionInfoId (p : Catalog.PropositionInfo) : "{p}の命題の識別子" := p.id
reading_phrase propositionInfoKind (p : Catalog.PropositionInfo) : "{p}の命題の種類を示す語" := p.kind
reading_phrase propositionInfoStatement (p : Catalog.PropositionInfo) : "{p}の文の定数の名前" := p.statement
reading_phrase propositionInfoAssumptions (p : Catalog.PropositionInfo) : "{p}の命題だけに置く前提の名前の一覧" := p.assumptions
reading_phrase propositionInfoMk (i k s : String) (a : List String) : "識別子：{i}、種類：{k}、文：{s}、前提：{a}の命題の情報" := Catalog.PropositionInfo.mk i k s a
reading_phrase nameToString (n : Lean.Name) : "名前{n}の文字列" := n.toString
reading_phrase specConditionText (c : Spec.Condition) : "{c}に書かれた本文" := c.text
reading_phrase specConditionDescription (c : Spec.Condition) : "{c}に付けた説明" := c.description
reading_phrase specRequirementTitle (r : Spec.Requirement) : "{r}に付けた題名" := r.title
reading_phrase indexRequirementTarget (i : Catalog.IndexItem) : "{i}に書かれた最終テーブル" := i.target
reading_phrase shownRequirementTarget (g : Catalog.GeneralItem) : "{g}の属する最終テーブル" := g.target
reading_phrase shownRequirementTitle (g : Catalog.GeneralItem) : "{g}のページに示す題名" := g.title
reading_phrase declViewDecl (v : Catalog.DeclView) : "{v}が持つ、抽出した宣言" := v.decl
reading_phrase generalPageMk (g : Catalog.GeneralItem) (l : List Catalog.StatementView) : "要件：{g}、文の表示：{l}のページ" := Catalog.GeneralPage.mk g l
reading_phrase displayItemDelta (d : Catalog.Display) : "{d}の要件の違い（比較の相手が無ければ値なし）" := d.itemDelta
reading_phrase displayDeclChanges (d : Catalog.Display) : "{d}の宣言の増減（比較の相手が無ければ値なし）" := d.declChanges
reading_phrase displayDeclKinds (d : Catalog.Display) : "{d}の変わった宣言ごとの違いの種類" := d.declKinds
reading_phrase displayTextChanges (d : Catalog.Display) : "{d}の文言の変更の一覧" := d.textChanges
reading_phrase shownRequirementPremises (g : Catalog.GeneralItem) : "{g}の置く前提の内容識別子" := g.premises
reading_phrase indexRequirementPremises (i : Catalog.IndexItem) : "{i}に書かれた前提の名前" := i.premises
reading_phrase shownRequirementRoots (g : Catalog.GeneralItem) : "{g}が拠って立つ宣言"
  note "文と前提。それぞれ内容識別子で持つ。" := g.roots
reading_phrase shownRequirementMissing (g : Catalog.GeneralItem) : "{g}の読み取れなかった文と前提の名前" := g.missing
reading_phrase shownRequirementCommon (g : Catalog.GeneralItem) : "{g}の置く共通の前提の名前" := g.commonPremises
reading_phrase indexRequirementCommon (i : Catalog.IndexItem) : "{i}に書かれた共通の前提の名前" := i.commonPremises
reading_phrase indexRequirementNames (i : Catalog.IndexItem) : "{i}が挙げる文と前提の名前の一覧" := i.allStatements
reading_phrase shownRequirementPropositions (g : Catalog.GeneralItem) : "{g}の形式命題の一覧" := g.propositions
reading_phrase propositionPremises (g : Catalog.GeneralItem) (p : Catalog.PropositionInfo) : "{g}の命題{p}の置く前提の名前" := g.premisesOf p
reading_phrase premiseMovesWords (o n : Catalog.GeneralItem) : "{o}（古い方）と{n}（新しい方）の、置く前提の変わった命題の一覧" := premiseMoves o n
reading_phrase projectDistributed (p : Catalog.Project) (d : Digest) : "内容識別子{d}の宣言が、{p}の、Lean の配布物にある宣言か（真偽値）" := p.distributed d
reading_phrase unpairedPropositionsWords (a b : Catalog.GeneralItem) : "{a}の命題のうち、対応する命題（識別子と種類が同じもの）を{b}に欠くもの" := unpairedPropositions a b
reading_noun premiseMoveWord : "置く前提の変わった命題" := Catalog.PremiseMove
reading_phrase premiseMoveProposition (m : Catalog.PremiseMove) : "{m}の命題識別子" := m.proposition
reading_phrase premiseMoveKind (m : Catalog.PremiseMove) : "{m}の命題種別" := m.kind
reading_phrase premiseMoveAdded (m : Catalog.PremiseMove) : "{m}に加わった前提の名前" := m.added
reading_phrase premiseMoveRemoved (m : Catalog.PremiseMove) : "{m}から外れた前提の名前" := m.removed
reading_phrase extractionSchemas (x : Catalog.Extraction) : "{x}の入力スキーマの宣言" := x.schemas
reading_phrase displaySchemas (d : Catalog.Display) : "{d}の入力スキーマの違い（比較の相手が無ければ値なし）" := d.schemas
reading_phrase extractionContracts (x : Catalog.Extraction) : "{x}の、外部の処理の契約の宣言" := x.contracts
reading_phrase extractionConstants (x : Catalog.Extraction) : "{x}の、契約とスキーマを並べた定数の名前" := x.constants
reading_phrase displayContracts (d : Catalog.Display) : "{d}の契約の違い（比較の相手が無ければ値なし）" := d.contracts
reading_noun declaredContractsWord : "契約の宣言" := DeclaredContracts.Declared
reading_noun contractEntryWord : "宣言した契約" := DeclaredContracts.Entry
reading_phrase contractEntryName (e : DeclaredContracts.Entry) : "{e}の定数名" := e.name
reading_phrase declaredContractsList (d : DeclaredContracts.Declared) : "契約の宣言{d}にある契約の一覧" := d.list
reading_phrase declaredContractsWhy (d : DeclaredContracts.Declared) : "契約の宣言{d}の、読み取れない理由（読み取れていれば値なし）" := d.why
reading_phrase contractsCompareWords (o n : DeclaredContracts.Declared) : "{o}（古い方）と{n}（新しい方）の契約の比較" := DeclaredContracts.compare o n
reading_phrase contractsCompared (cs : List DeclaredContracts.Change) : "違いのある契約{cs}を挙げた比較" := DeclaredContracts.Comparison.compared cs
reading_noun contractChangeWord : "契約の違い" := DeclaredContracts.Change
reading_phrase contractChangeName (c : DeclaredContracts.Change) : "{c}の契約の定数名" := c.name
reading_phrase contractsPremiseChanged (c : DeclaredContracts.Comparison) : "契約の比較{c}が前提の変更に当たるか（真偽値）" := c.premiseChanged
reading_noun contractsComparisonWord : "契約の比較結果" := DeclaredContracts.Comparison
reading_phrase contractsNotCompared (o n : Option String) : "契約を比べていないという結果（古い方の理由：{o}、新しい方の理由：{n}）" := DeclaredContracts.Comparison.notCompared o n
reading_phrase contractsUnread (w : String) : "理由{w}で読み取れなかった契約の宣言" := DeclaredContracts.Declared.unread w
reading_noun schemaComparisonWord : "入力スキーマの比較結果" := Schema.Comparison
reading_phrase tableChangeOld (c : Schema.TableChange) : "{c}の、古い方の宣言" := c.old
reading_noun declaredSchemasWord : "入力スキーマの宣言" := Schema.Declared
reading_phrase declaredUnread (w : String) : "理由{w}で読み取れなかった宣言" := Schema.Declared.unread w
reading_phrase declaredList (d : Schema.Declared) : "{d}のテーブルの一覧" := d.list
reading_phrase declaredWhy (d : Schema.Declared) : "{d}を読み取れなかった理由（読み取れていれば値なし）" := d.why
reading_phrase schemaCompareWords (o n : Schema.Declared) : "{o}（古い方）と{n}（新しい方）の入力スキーマの比較" := Schema.compare o n
reading_phrase schemaCompared (ts : List Schema.TableChange) : "違いのあるテーブル{ts}を挙げた比較" := Schema.Comparison.compared ts
reading_phrase schemaNotCompared (o n : Option String) : "比べていないという結果（古い方の理由：{o}、新しい方の理由：{n}）" := Schema.Comparison.notCompared o n
reading_noun tableChangeWord : "テーブルの違い" := Schema.TableChange
reading_phrase tableChangeTable (c : Schema.TableChange) : "{c}のテーブル名" := c.table
reading_phrase schemaPremiseChanged (c : Schema.Comparison) : "{c}を前提の変更として知らせるか（真偽値）" := c.premiseChanged
reading_phrase deltaByWords {α κ : Type} [DecidableEq α] [DecidableEq κ] (k : α → κ) (o n : List α) : "{o}（古い方）と{n}（新しい方）の、見出し{k}ごとの違い" := Schema.deltaBy k o n
reading_noun itemChangePremises : "前提の違い" := Catalog.ItemChange.premises
reading_noun itemChangeWord : "要件の変化の分類" := Catalog.ItemChange
reading_noun itemChangeGuarantees : "条件の文の違い" := Catalog.ItemChange.guarantees
reading_noun itemChangeStatements : "挙げている命題の違い" := Catalog.ItemChange.statements

/-! ## The names of columns, the parts of a reading -/

reading_phrase modelNamesWords (t : Schema.Table) : "{t}の値を扱う列の名前の一覧"
  note "値の意味を扱う列だけを、行の値の順に並べたもの。" := Reading.modelNames t
reading_phrase posOfIs (ns : List String) (n : String) (i : Nat) : "{ns}で、{n}は位置{i}だけを表す" := Reading.posOf? ns n = some i
reading_phrase nameAtIs (ns : List String) (i : Nat) (n : String) : "{ns}で、位置{i}は{n}という名前で示される" := Reading.nameAt? ns i = some n
reading_phrase columnsForIs (ds : List Schema.Table) (t : String) (ns : List String) : "{ds}から、{t}の表の列名は{ns}と 1 つに決まる" := Reading.columnsFor? ds t = some ns
reading_phrase partKindTechnical (f : String) : "{f}は、技術的な定義として扱われる項目である" := (Reading.partKind f).technical = true
reading_phrase restrictToWords (db : GoogleSql.Core.Database) (ts : List String) : "{db}のうち、{ts}にあるテーブルだけを残した見え方" := restrictTo db ts
reading_phrase rowKindFolded (f : String) (ns : Option (List String)) : "{f}は、値から読み取れたテーブル名の一覧が{ns}のとき、たたんで示す項目である" := (Reading.rowKind f ns).folded = true

end Flowtract.Words
