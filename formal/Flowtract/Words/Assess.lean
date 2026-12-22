import Flowtract.Words
import Flowtract.Words.EngineArtifact
import Flowtract.Assess.Render
import Flowtract.Effects

/-! # Flowtract.Words.Assess — words for `flowtract assess`

Written after reading the definitions of `Flowtract.Assess`. -/

namespace Flowtract.Words
open Flowtract Flowtract.Assess

reading_noun asClass : "診断の区分"
  note "範囲内、追加の定義が必要、未対応の機能、成果物の欠陥、判定できない、の 5 つ。" := Class
reading_phrase asInRange : "範囲内" := Class.inRange
reading_noun asFeature : "機能"
  note "決まった一覧にある SQL の関数・構文・型、または妨げの種類。一覧に無い名前は「その他」になり、名前を持たない。" := Feature
reading_phrase asCls (f : Feature) : "{f}が妨げになるときの区分" := f.cls
reading_noun asObstacle : "妨げ"
  note "変換が渡されない理由の 1 つ。何についてのものか、どのクエリか、何を根拠に分かったか、説明の文を持つ。" := Obstacle
reading_phrase asObstacleCls (o : Obstacle) : "{o}の区分" := o.cls
reading_phrase asClassesOf (c : Bool) (os : List Obstacle) : "変換の成否が{c}で、妨げが{os}のときに示す区分の一覧"
  note "妨げが無く変換できたときは「範囲内」だけ。それ以外は、妨げの区分をすべて。" := classesOf c os
reading_noun asBase (sha : ByteArray → String) : "診断の始まりで決まったもの（識別値の計算は{sha}）"
  note "受け付けたコマンドライン、読み取った成果物、使うスキーマ、診断するノード。" := Base sha
reading_phrase asBaseNodes {sha : ByteArray → String} (b : Base sha) : "{b}の診断するノードの一覧" := b.nodes
reading_phrase asBaseTemplate {sha : ByteArray → String} (b : Base sha) : "{b}の、対象によらない translate への引き渡し" := b.template
reading_phrase asBaseInv {sha : ByteArray → String} (b : Base sha) : "{b}の受け付けたコマンドライン" := b.inv
reading_phrase asBaseShared {sha : ByteArray → String} (b : Base sha) : "{b}の、対象によらず 1 回だけ計算した部分" := b.shared
reading_phrase asBaseProject {sha : ByteArray → String} (b : Base sha) : "{b}のプロジェクトの内容" := b.project
reading_noun asShared : "対象によらず 1 回だけ計算した部分" := Shared
reading_phrase asSharedOf (sha : ByteArray → String) (i : Translate.StepInput) (a b : Bool) :
  "引き渡し{i}から、対象によらない部分を 1 回だけ計算したもの（識別値の計算は{sha}、増分更新の結果が与えられたかは{a}、完全再作成の結果が与えられたかは{b}）" := Shared.of sha i a b
reading_noun asNodes : "名前からノードを引く表" := Nodes
reading_phrase asSharedNodes (s : Shared) : "{s}の、名前からノードを引く表" := s.nodes
reading_phrase asSharedBuild (sha : ByteArray → String) (i : Translate.StepInput) (r : Except String Adapter.Reading) :
  "引き渡し{i}と読み取り{r}から、対象によらない部分を 1 回だけ計算したもの（識別値の計算は{sha}）" := Shared.build sha i r
reading_phrase asSharedOrder (s : Shared) : "{s}の、依存の順" := s.order
reading_phrase asAttempt (sha : ByteArray → String) (s : Shared) (a b : Bool) (j : Translate.StepInput) :
  "{s}を使って、引き渡し{j}の変換を行った結果（識別値の計算は{sha}、増分更新の結果が与えられたかは{a}、完全再作成の結果が与えられたかは{b}）" := attempt sha s a b j
reading_phrase asSameProject (i j : Translate.StepInput) : "{i}と{j}は、対象のほかは同じ引き渡しである"
  note "成果物、スキーマ、解析器、記述子集合が同じであること。対象と、答えの一覧は違ってよい。" := SameProject i j
reading_noun asProject : "プロジェクトの内容" := Project
reading_phrase asProjectContent (p : Project) : "{p}の、成果物から読み取った内容" := p.content
reading_phrase asClosure (nodes : Nodes) (order : Option (List String)) (t : String) :
  "{t}の依存閉包（ノードを引く表は{nodes}、依存の順は{order}）" := targetClosure nodes order t
reading_phrase asBaseReading {sha : ByteArray → String} (b : Base sha) : "{b}の、読み取った成果物" := b.reading
reading_phrase asBaseHealthy {sha : ByteArray → String} (b : Base sha) : "{b}の、欠陥のあるノードを除いた読み取り" := b.healthy
reading_phrase asBaseSound {sha : ByteArray → String} (b : Base sha) : "{b}の成果物に、欠陥のあるノードが無いかどうか" := b.sound
reading_phrase asBaseNames {sha : ByteArray → String} (b : Base sha) : "{b}の、診断に現れるべきノードの名前の一覧"
  note "診断するノードと、成果物に欠陥のあるノード。" := b.names
reading_phrase asWithoutDefects (i : Adapter.ReadInput) (r : Adapter.Reading) : "{r}から、欠陥のあるノードを除いた読み取り（受け取った成果物は{i}）" := withoutDefects i r
reading_phrase asContentOf (r : Except String Adapter.Reading) : "{r}から取り出した成果物の中身" := contentOf r
reading_phrase asNamesApart (c : Adapter.Content) : "{c}のノードの、変換の結果での名前が互いに異なるかどうか" := namesApart c
reading_noun asMemo {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String) (pool : Pool) :
  "1 回だけ変換したノードの表（始まりは{b}、送った要求は{asked}、答えは{pool}）" := Memo b asked pool
reading_phrase asAsAsked (asked : Std.HashMap String String) (xs : List Translate.Exchange) :
  "{xs}の要求がどれも、実際に送った要求{asked}と同じかどうか" := asAsked asked xs
reading_phrase asClosureObstacles (t : String) (ns : List Adapter.RawNode) :
  "対象{t}の閉包{ns}について、ノードの種別だけから分かる妨げの一覧"
  note "論理ビューが対象で、閉包にテーブルがあること。" := closureObstacles t ns
reading_phrase asClosureRawNodes {sha : ByteArray → String} (b : Base sha) (x : String) : "{x}の依存閉包のノードの一覧（始まりは{b}）" := closureRawNodes b x
reading_noun asSplit : "欠陥のあるノードと、それ以外に分けた内容" := Split
reading_phrase asSplitOf (c : Adapter.Content) : "{c}を、欠陥のあるノードと、それ以外に分けたもの"
  note "欠陥のあるノードに依存するノードも、欠陥のあるノードに入る。" := split c
reading_phrase asSplitHealthy (s : Split) : "{s}の、欠陥の無い部分" := s.healthy
reading_phrase asSplitDefective (s : Split) : "{s}の、欠陥のあるノードとその欠陥の一覧" := s.defective
reading_noun asMatter : "妨げの種類" := Matter
reading_phrase asDefectiveReport (m : Std.HashMap String Schema.Table) (x : Adapter.RawNode × Defect × List Defect) :
  "欠陥のあるノード{x}の診断（メタデータは{m}）" := defectiveReport m x
reading_noun asPartReport : "クエリ 1 つの診断" := PartReport
reading_phrase asPartOf (q : PartReport) : "{q}が、どのクエリのものか" := q.part
reading_phrase asPartConverted (q : PartReport) : "{q}のクエリが変換できたかどうか" := q.converted
reading_phrase asAssemble (p : Project) (n : Adapter.RawNode) (ps : List PartReport) :
  "クエリの診断{ps}から組み立てた、{n}の診断（プロジェクトは{p}）" := assemble p n ps
reading_phrase asViewNotChecked : "論理ビューの失敗の確認が済んでいないという項目" := viewNotChecked
reading_phrase asLines (i : String) (d : Doc) : "{d}を、字下げ{i}の行にしたもの" := d.lines i
reading_phrase asFixedText (s : String) : "{s}は、決まった一覧の文字、件数、真偽、決まった区切りだけをつないだものである" := FixedText s
reading_noun asNodeReport : "ノードの診断" := NodeReport
reading_phrase asNodeName (r : NodeReport) : "{r}のノードの名前" := r.name
reading_phrase asNodeObstacles (r : NodeReport) : "{r}の妨げの一覧" := r.obstacles
reading_noun asTargetReport : "対象の診断" := TargetReport
reading_phrase asTargetName (t : TargetReport) : "{t}の対象の名前" := t.name
reading_phrase asTargetBelow (t : TargetReport) : "{t}の、閉包のノードごとの妨げの一覧" := t.below
reading_phrase asTargetClasses (t : TargetReport) : "{t}の区分の一覧" := t.classes
reading_phrase asJudgeOne {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String) (pool : Pool)
    (memo : Memo b asked pool) (apart : Bool) (reports : Std.HashMap String NodeReport) (final : Bool) (n : Adapter.RawNode) :
  "{n}を対象とする診断（始まりは{b}、送った要求は{asked}、答えは{pool}、1 回だけ変換したノードの表は{memo}、変換の結果の名前が互いに異なるかは{apart}、ノードの診断は{reports}、最終のテーブルかは{final}）" := judgeOne b asked pool memo apart reports final n
reading_phrase asTargetInput {sha : ByteArray → String} (b : Base sha) (pool : Pool) (t : String) (C : List String) :
  "対象{t}についての translate への引き渡し（始まりは{b}、答えは{pool}のうち{C}のノードのもの）" := targetInput b pool t C
reading_noun asResult : "診断の結果" := Assess.Result
reading_phrase asResultNodes (r : Assess.Result) : "{r}のノードの診断の一覧" := r.nodes
reading_phrase asResultTargets (r : Assess.Result) : "{r}の対象の診断の一覧" := r.targets
reading_noun asPool : "解析器の答えの一覧（名前で引く）" := Pool
reading_noun asTable (α β : Type) [BEq α] [Hashable α] : "{α}から{β}を引く表" := Std.HashMap α β
reading_phrase asRun (sha : ByteArray → String) (i : Translate.StepInput) : "引き渡し{i}についての translate の変換の結果（識別値の計算は{sha}）" := Translate.run sha i
reading_phrase asInputTarget (i : Translate.StepInput) : "{i}の対象の名前" := i.target
reading_phrase asReadArtifacts (i : Adapter.ReadInput) : "{i}の成果物のファイルの一覧" := i.artifacts
reading_phrase asFinalStderr (f : Translate.Final) : "{f}の、標準エラーに出す文字" := f.stderr
reading_phrase asOptSummary : "オプション `--summary`" := Cli.Opt.summary
reading_phrase asOperation : "操作 `assess`" := Cli.Operation.assess
reading_noun asState : "ノードの診断の途中の状態" := State
reading_phrase asResultOf {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String) (pool : Pool) (s : State) :
  "{s}から作る診断の結果（始まりは{b}、送った要求は{asked}、答えは{pool}）" := result b asked pool s
reading_noun asSession (sha : ByteArray → String) : "解析器とのやりとりの状態（識別値の計算は{sha}）" := Session sha
reading_noun asTurn : "やりとりの 1 段の答え" := Turn
reading_phrase asDone (r : Assess.Result) : "診断の結果{r}を渡して終わる" := Turn.done r
reading_phrase asReachable {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn) : "{x}は、{b}から始めたやりとりで到達する状態と答えの組である"
  note "解析器の答えの内容には、何も仮定しない。" := Reachable b x
reading_noun asSummary : "診断の集計"
  note "件数と、決まった語彙の値だけからなる。文字を入れる項目が無い。" := Summary
reading_phrase asSummarise {sha : ByteArray → String} (b : Base sha) (r : Assess.Result) : "{r}の集計（始まりは{b}）" := summarise b r
reading_noun asDoc : "集計の出力の内容"
  note "決まった文字、件数、真偽、それらの並びと項目だけからなる。" := Doc
reading_phrase asSummaryDoc (s : Summary) (f : Cli.SummaryForm) : "{s}を形{f}で出力するときの内容" := s.doc f
reading_phrase asDocJson (d : Doc) : "{d}の JSON" := d.toJson
reading_phrase asCountFree (d : Doc) : "{d}に件数が一つも含まれないかどうか" := d.countFree
reading_phrase asFixedJson (j : Adapter.Json) : "{j}の文字はどれも決まった一覧にあり、数はどれも自然数である"
  note "一覧は、出力の項目の名前と決まった文、機能の名前、SQL での語、ノードの種類の名前、区分の名前からなり、パイプラインに依らない。" := FixedJson j
reading_noun asForm : "集計の形"
  note "件数つき（counts）か、有無だけ（presence）。" := Cli.SummaryForm
reading_phrase asPresence : "有無だけの形" := Cli.SummaryForm.presence
reading_phrase asCounts : "件数つきの形" := Cli.SummaryForm.counts
reading_phrase asParseSummary (s : String) : "{s}を集計の形として読んだ結果" := Cli.parseSummary s
reading_phrase asParseSummaryFn : "集計の形を文字から読む関数" := Cli.parseSummary
reading_phrase asSummaryText (f : Cli.Format) (form : Cli.SummaryForm) (s : Summary) : "{s}を形{form}、書式{f}で書いた文字" := summaryText f form s
reading_phrase asDeliver {sha : ByteArray → String} (b : Base sha) (r : Assess.Result) : "{r}を渡す実行の終わり（始まりは{b}）" := deliver b r
reading_phrase asRefusals (m : Proto.Msg) : "{m}について診断が集める、読み取りの拒否の一覧" := Walk.refusals m
reading_phrase asTranslatorProgram : "SQL を形式モデルに変換するプログラム" := Effects.Program.translator
reading_phrase asAnalyzerProgram : "GoogleSQL の解析器" := Effects.Program.analyzer
reading_noun asDefect : "欠陥"
  note "欠陥の種類と、その内容を述べた文の組。" := Defect
reading_phrase asMissingSql : "コンパイル済みの SQL が無いこと" := Matter.missingSql
reading_noun asPart : "ノードのどのクエリか"
  note "作成、増分更新、完全再作成のどれか。" := Part
reading_phrase asPartCreate : "作成のクエリ" := Part.create
reading_phrase asPartsOf (n : Adapter.RawNode) : "{n}の診断するクエリの一覧（どのクエリかと SQL）" := partsOf n
reading_phrase asBlank (s : String) : "{s}が空か、空白だけであるかどうか" := Adapter.blank s
reading_phrase asEmptySql (c : Adapter.Content) : "{c}のうち、SQL が空か空白だけのノードと、その欠陥の一覧" := emptySql c
reading_phrase asOfProblem (e : Adapter.AdapterError) : "読み取りの規則が見つけた問題{e}を、どのノードのどの欠陥かで表したもの" := ofProblem e
reading_phrase asOfProblemFn : "読み取りの規則が見つけた問題を、どのノードのどの欠陥かで表す関数" := ofProblem
reading_phrase asFoundIn (c : Adapter.Content) : "{c}に見つかった欠陥の一覧（ノードの名前と欠陥）"
  note "循環は含まない。循環は、ノードごとに別に調べる。" := foundIn c
reading_phrase asBlamed (c : Adapter.Content) (f : List (String × Defect)) (x : String) :
  "{x}は、欠陥のあるノードか、依存の循環の上のノードか、そのようなノードに依存するノードである（内容は{c}、見つかった欠陥は{f}）" := Blamed c f x
reading_phrase asSplitMk (c : Adapter.Content) (d : List (Adapter.RawNode × Defect × List Defect)) :
  "欠陥の無い部分が{c}で、欠陥のあるノードの一覧が{d}である分け方" := Split.mk c d
reading_phrase asBaseContent {sha : ByteArray → String} (b : Base sha) : "{b}の、欠陥を含む成果物の全体の内容" := b.content
reading_phrase asBaseGiven {sha : ByteArray → String} (b : Base sha) : "{b}の、名前から成果物のノードを引く表" := b.given
reading_phrase asBaseTarget {sha : ByteArray → String} (b : Base sha) : "{b}の、指定された対象" := b.target
reading_phrase asBaseWantInc {sha : ByteArray → String} (b : Base sha) : "{b}で、増分更新のコンパイル結果が与えられたかどうか" := b.wantInc
reading_phrase asBaseWantFr {sha : ByteArray → String} (b : Base sha) : "{b}で、完全再作成のコンパイル結果が与えられたかどうか" := b.wantFr
reading_phrase asReachableFrom (next : String → List String) (fuel : Nat) (xs : List String) (seen : Std.HashSet String) :
  "{xs}から、{next}を高々{fuel}段たどって着ける名前を、{seen}に加えた集まり" := reachable next fuel xs seen
reading_phrase asReachableNodes (t : Nodes) (c : Adapter.Content) (x : String) :
  "{x}と、そこから宣言された依存をたどって着けるノードの名前の一覧（内容は{c}、ノードを引く表は{t}）" := reachableNodes t c x
reading_phrase asEmptySet : "空の集まり" := (∅ : Std.HashSet String)
reading_phrase asSetContains (s : Std.HashSet String) (x : String) : "{x}が{s}にあるかどうか" := s.contains x
reading_phrase asSetContainsFn (s : Std.HashSet String) : "名前が{s}にあるかどうかを答える関数" := s.contains
reading_phrase asLook (t : Nodes) (x : String) : "{t}で{x}を引いた結果" := t.look x
reading_phrase asIsNode (t : Nodes) (x : String) : "{t}が{x}をノードとして持つかどうか" := t.isNode x
reading_phrase asIsNodeFn (t : Nodes) : "名前を{t}がノードとして持つかどうかを答える関数" := t.isNode
reading_phrase asExternal (t : Nodes) (x : String) : "{x}が{t}で外部の入力であるかどうか" := t.external x
reading_phrase asExternalFn (t : Nodes) : "名前が{t}で外部の入力であるかどうかを答える関数" := t.external
reading_phrase asDepsOf (t : Nodes) (x : String) : "{t}での、{x}の宣言された依存先の一覧" := depsOf t x
reading_phrase asDepsOfFn (t : Nodes) : "名前から、{t}での宣言された依存先の一覧を求める関数" := depsOf t
reading_phrase asByName {α : Type} (f : α → String) (xs : List α) : "{xs}を、名前（{f}）で引く表"
  note "同じ名前が複数あれば、並びで最初のもの。" := Lookup.byName f xs
reading_phrase asClosureOk (deps : String → List String) (node ext : String → Bool) (t : String) (c : List String) :
  "{c}が{t}の依存閉包として正しいかどうか（依存先は{deps}、ノードかは{node}、外部の入力かは{ext}）" := Lookup.closureOk deps node ext t c
reading_phrase asNodeSort (r : NodeReport) : "{r}に書かれた、テーブルかビューかなどの別" := r.sort
reading_phrase asSortTest : "テストかアサーション" := NodeSort.test
reading_phrase asNodeClasses (r : NodeReport) : "{r}の、ノードとしての区分の一覧" := r.classes
reading_phrase asNodeConverted (r : NodeReport) : "{r}のクエリがどれも変換できたかどうか"
  note "クエリの無いノードでは「いいえ」。" := r.converted
reading_phrase asNodeRemarks (r : NodeReport) : "{r}の補足の一覧"
  note "妨げではなく、区分を決めない。" := r.remarks
reading_phrase asTargetClosure (t : TargetReport) : "{t}の依存閉包のノードの名前の一覧" := t.closure
reading_phrase asTargetOwn (t : TargetReport) : "{t}の、閉包の全体についての妨げの一覧" := t.own
reading_phrase asTargetObstacles (t : TargetReport) : "{t}の、対象としての妨げの一覧" := t.obstacles
reading_noun asLabel : "出力の項目の名前か決まった文" := Label
reading_phrase asLabelDefects : "欠陥についての項目の名前" := Label.defects
reading_phrase asLabelDefectsText : "欠陥があるあいだ成果物の全体が断られることを述べる、決まった文" := Label.defectsText
reading_phrase asAtomLabel (l : Label) : "{l}を表す文字列" := Atom.label l
reading_phrase asDocText (a : Atom) : "{a}だけの内容" := Doc.text a
reading_phrase asDocObj (fs : List (Label × Doc)) : "項目{fs}からなる内容" := Doc.obj fs
reading_noun asKept : "1 回だけ変換したノード"
  note "要求と答え、変換の結果、解析器とのやりとりの識別値を持つ。" := Kept
reading_phrase asKeptAsked (k : Kept) : "{k}の要求と答え" := k.asked
reading_phrase asKeptOut (k : Kept) : "{k}の変換の結果" := k.out
reading_phrase asKeptExchanges (k : Kept) : "{k}の解析器とのやりとりの一覧" := k.exchanges
reading_phrase asKeep (sha : ByteArray → String) (ds : Proto.Descriptors) (pool : Pool) (c : Adapter.Content) (n : Adapter.RawNode) (ts : List Schema.Table) :
  "{n}を、テーブル{ts}を渡して 1 回変換した結果（内容は{c}、答えは{pool}、記述子は{ds}、識別値の計算は{sha}）" := keep sha ds pool c n ts
reading_phrase asFaithful (sha : ByteArray → String) (ds : Proto.Descriptors) (pool : Pool) (c : Adapter.Content) (m : Std.HashMap String Kept) :
  "{m}のどの項目も、その名前のノードを変換したものである（内容は{c}、答えは{pool}、記述子は{ds}、識別値の計算は{sha}）" := Faithful sha ds pool c m
reading_phrase asAnswersFor (pool : Pool) (c : List String) : "{c}のノードについての要求への答えを、{pool}から集めたもの" := answersFor pool c
reading_phrase asNodeTables (src : String → Option Schema.Table) (m : Std.HashMap String Kept) (ds : List String) :
  "依存先{ds}を解析するときに渡すテーブルの一覧（入力のテーブルは{src}、変換したノードは{m}）" := Assess.tablesOf src m ds
reading_phrase asCertified (s : Shared) (m : Std.HashMap String Kept) (apart a b : Bool) (i : Translate.StepInput) (c : List String) :
  "変換し直さない確認が、引き渡し{i}と依存閉包{c}について通るかどうか（{s}、変換したノードは{m}、名前が互いに異なるかは{apart}、増分更新の結果が与えられたかは{a}、完全再作成の結果が与えられたかは{b}）" := certified s m apart a b i c
reading_phrase asStatic (s : Shared) (i : Translate.StepInput) : "{s}を使って、引き渡し{i}の、解析器に聞く前の確認を行った結果" := static s i
reading_phrase asSameWants (i : Adapter.ReadInput) (a b : Bool) :
  "{i}が、増分更新の結果の有無{a}と完全再作成の結果の有無{b}に合うかどうか" := sameWants i a b
reading_phrase asReadInputOf (i : Translate.StepInput) : "引き渡し{i}が read に渡すもの" := readInputOf i
reading_phrase asSharedDescriptors (s : Shared) : "{s}の、記述子を読んだ結果" := s.descriptors
reading_phrase asMentionedNode (m : Translate.Mentioned) : "{m}に対応するノード" := m.node
reading_phrase asMentionedSql (m : Translate.Mentioned) : "{m}の SQL" := m.sql
reading_phrase asProgressMk (d : List Translate.NodeOut) (n : List Translate.Request) (x : List Translate.Exchange) :
  "変換できたノードが{d}、まだ答えの無い要求が{n}、やりとりが{x}である進み具合" := Translate.Progress.mk d n x
reading_phrase asProgressDone (p : Translate.Progress) : "{p}の、変換できたノードの一覧" := p.done
reading_phrase asProgressNeeded (p : Translate.Progress) : "{p}の、まだ答えの無い要求の一覧" := p.needed
reading_phrase asProgressExchanges (p : Translate.Progress) : "{p}の、やりとりの一覧" := p.exchanges
reading_noun asReply : "解析器の 1 回の呼び出しの結果"
  note "状態と内容、またはトラップ。" := Translate.Reply
reading_phrase asResponseMk (id : String) (r : Translate.Reply) : "識別名{id}の要求への答え{r}" := Translate.Response.mk id r
reading_phrase asNamesId (n : String) : "{n}の SQL が挙げるテーブルを聞く要求の識別名" := Translate.namesId n
reading_phrase asStaticSources (s : Translate.Static) : "{s}の、入力のテーブルの一覧" := s.sources
reading_phrase asStaticSqls (s : Translate.Static) : "{s}の、閉包のノードとその SQL の一覧" := s.sqls
reading_phrase asStaticTr (s : Translate.Static) : "{s}の、読み取りが示す対象" := s.tr
reading_phrase asTranslationExchanges (t : Translate.Translation) : "{t}の、解析器とのやりとりの一覧" := t.exchanges
reading_phrase asFinish (i : Translate.StepInput) (s : Translate.Static) (p : Translate.Progress) :
  "引き渡し{i}の変換を、{s}と{p}から仕上げた結果" := Translate.finish i s p
reading_names Flowtract.Assess.result_inRange_translates : "sha" => "SHA-256の計算", "b" => "診断の始まり", "asked" => "送った要求の識別値", "pool" => "解析器の答え", "s" => "途中の状態", "t" => "対象の診断", "format" => "書式", "toFile" => "ファイルへ書くかどうか", "T" => "変換の結果"
reading_names Flowtract.Assess.inRange_translates : "sha" => "SHA-256の計算", "b" => "診断の始まり", "asked" => "送った要求の識別値", "pool" => "解析器の答え", "memo" => "変換済みのノードの表", "reports" => "各ノードの診断", "final" => "最終のテーブルか", "n" => "対象のノード", "C" => "依存閉包", "format" => "書式", "toFile" => "ファイルへ書くかどうか", "T" => "変換の結果"
reading_names Flowtract.Assess.attempt_eq : "sha" => "SHA-256の計算", "i" => "共通の引き渡し", "j" => "各対象の引き渡し", "wantInc" => "増分更新の結果の有無", "wantFr" => "完全再作成の結果の有無"
reading_names Flowtract.Assess.inRange_iff : "converted" => "変換の成否", "os" => "妨げの一覧"
reading_names Flowtract.Assess.obstacle_class_listed : "converted" => "変換の成否", "os" => "妨げの一覧", "o" => "妨げ"
reading_names Flowtract.Assess.classesOf_ne_nil : "converted" => "変換の成否", "os" => "妨げの一覧"
reading_names Flowtract.Assess.below_listed : "sha" => "SHA-256の計算", "b" => "診断の始まり", "asked" => "送った要求の識別値", "pool" => "解析器の答え", "reports" => "各ノードの診断", "final" => "最終のテーブルか", "memo" => "変換済みのノードの表", "apart" => "名前の重複の無さ", "n" => "対象のノード", "x" => "閉包のノードの名前", "r" => "そのノードの診断", "o" => "妨げ"
reading_names Flowtract.Assess.Walk.refusals_first : "m" => "解析器の答えの木", "e" => "最初の拒否"
reading_names Flowtract.Assess.all_nodes_reported : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "到達した組", "r" => "診断の結果", "n" => "ノード"
reading_names Flowtract.Assess.closure_checked : "sha" => "SHA-256の計算", "b" => "診断の始まり", "asked" => "送った要求の識別値", "pool" => "解析器の答え", "memo" => "変換済みのノードの表", "apart" => "名前の重複の無さ", "reports" => "各ノードの診断", "final" => "最終のテーブルか", "n" => "対象のノード", "o" => "妨げ"
reading_names Flowtract.Assess.view_checked_or_said : "p" => "プロジェクトの内容", "n" => "ノード", "parts" => "クエリの診断", "q" => "クエリの診断の一つ"
reading_names Flowtract.Assess.split_complete : "e" => "成果物の内容", "n" => "ノード"
reading_names Flowtract.Assess.defective_not_inRange : "metadata" => "メタデータ", "x" => "欠陥のあるノード"
reading_names Flowtract.Assess.lines_fixed : "d" => "出力の内容", "indent" => "字下げ", "line" => "行"
reading_names Flowtract.Assess.toJson_fixed : "d" => "出力の内容"
reading_names Flowtract.Assess.deliver_summary : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果", "form" => "集計の形"
reading_names Flowtract.Assess.deliver_exit : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果"
reading_names Flowtract.Assess.presence_countFree : "s" => "集計"
reading_names Flowtract.Assess.every_node_reported : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "到達した組", "r" => "診断の結果", "n" => "ノード", "t" => "指定された対象"
reading_names Flowtract.Assess.Base.content : "sha" => "SHA-256の計算"
reading_names Flowtract.Assess.defects_announced : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果", "form" => "集計の形", "fields" => "出力の項目"
reading_names Flowtract.Assess.split_blame : "e" => "成果物の内容", "x" => "ノードの名前"
reading_names Flowtract.Assess.reachableNodes : "fuel" => "たどる段数の上限", "seen" => "着けた名前の集まり"
reading_names Flowtract.Assess.answersFor : "pool" => "解析器の答え", "id" => "要求の識別名", "reply" => "答え"
reading_names Flowtract.Assess.Faithful : "sha" => "SHA-256の計算", "ds" => "記述子", "pool" => "解析器の答え", "kept" => "変換したノードの表"
reading_names Flowtract.Assess.certified : "apart" => "名前の重複の無さ", "kept" => "変換したノードの表", "ks" => "変換したノード", "source" => "入力のテーブルの表", "st" => "解析前の確認の結果", "wantInc" => "増分更新の結果の有無", "wantFr" => "完全再作成の結果の有無"
reading_names Flowtract.Assess.certified_attempt : "sha" => "SHA-256の計算", "ds" => "記述子", "pool" => "解析器の答え", "kept" => "変換したノードの表", "reading" => "読み取り", "wantInc" => "増分更新の結果の有無", "wantFr" => "完全再作成の結果の有無"

end Flowtract.Words
