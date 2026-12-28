import Flowtract.Words
import Flowtract.Words.EngineArtifact
import Flowtract.Assess.Refused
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
reading_phrase asBaseSentFor {sha : ByteArray → String} (b : Base sha) (x : String) : "ノード{x}が、ビューの前後の文だけを持つものなら、そのビューの名前（始まりは{b}）" note "ほかのノードでは、値なし。" := b.sentFor x
reading_phrase asBaseShown {sha : ByteArray → String} (b : Base sha) (x : String) : "ノード{x}について示す名前（始まりは{b}）" note "ビューの前後の文だけを持つノードなら、ビューの名前。" := b.shown x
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
reading_noun asConverted (sha : ByteArray → String) (s : Shared) : "文ごとに 1 回だけ行った変換（対象によらない部分は{s}、識別値の計算は{sha}）"
  note "プロジェクトのノードの文を 1 回ずつ読んで変換した結果。どの対象の変換にも使い回す。" := Converted sha s
reading_phrase asBaseOnce {sha : ByteArray → String} (b : Base sha) (pool : Pool) : "{b}のノードの文を、答え{pool}を使って 1 回ずつ変換したもの" := b.once pool
reading_phrase asAttempt (sha : ByteArray → String) (s : Shared) (c : Option (Converted sha s)) (a b : Bool) (j : Translate.StepInput) :
  "{s}と{c}を使って、引き渡し{j}の変換を行った結果（識別値の計算は{sha}、増分更新の結果が与えられたかは{a}、完全再作成の結果が与えられたかは{b}）" := attempt sha s c a b j
reading_phrase asSameProject (i j : Translate.StepInput) : "{i}と{j}は、対象のほかは同じ引き渡しである"
  note "成果物、スキーマ、契約、解析器、記述子集合が同じであること。対象と、答えの一覧は違ってよい。" := SameProject i j
reading_noun asProject : "プロジェクトの内容" := Project
reading_phrase asProjectContent (p : Project) : "{p}の、成果物から読み取った内容" := p.content
reading_phrase asProjectContracts (p : Project) : "{p}の、宣言された契約の一覧" := p.contracts
reading_phrase asHoistCanFail (h : GoogleSql.Tree.Hoist) : "先に行う計算{h}が失敗しうるかどうか" := h.canFail
reading_phrase asExprHoists (D : GoogleSql.Tree.Decls) (e : GoogleSql.Tree.Expr) : "式{e}の変換が、式の前に別に計算する、失敗しうる部分を作るかどうか（宣言は{D}）" := e.hoists D
reading_phrase asClosure (nodes : Nodes) (order : Option (List String)) (t : String) :
  "{t}の依存閉包（ノードを引く表は{nodes}、依存の順は{order}）" := targetClosure nodes order t
reading_phrase asBaseReading {sha : ByteArray → String} (b : Base sha) : "{b}の、読み取った成果物" := b.reading
reading_phrase asBaseHealthy {sha : ByteArray → String} (b : Base sha) : "{b}の、欠陥のあるノードを除いた読み取り" := b.healthy
reading_phrase asBaseSound {sha : ByteArray → String} (b : Base sha) : "{b}の成果物に、欠陥のあるノードが無いかどうか" := b.sound
reading_phrase asBaseNames {sha : ByteArray → String} (b : Base sha) : "{b}の、診断に現れるべきノードの名前の一覧"
  note "診断するノードと、成果物に欠陥のあるノード。" := b.names
reading_phrase asWithoutDefects (i : Adapter.ReadInput) (r : Adapter.Reading) : "{r}から、欠陥のあるノードを除いた読み取り（受け取った成果物は{i}）" := withoutDefects i r
reading_phrase asContentOf (r : Except String Adapter.Reading) : "{r}から取り出した成果物の中身" := contentOf r
reading_phrase asAsAsked (asked : Std.HashMap String String) (xs : List Translate.Exchange) :
  "{xs}の要求がどれも、実際に送った要求{asked}と同じかどうか" := asAsked asked xs
reading_phrase asClosureRawNodes {sha : ByteArray → String} (b : Base sha) (x : String) : "{x}の依存閉包のノードの一覧（始まりは{b}）" := closureRawNodes b x
reading_noun asSplit : "欠陥のあるノードと、それ以外に分けた内容" := Split
reading_phrase asSplitOf (c : Adapter.Content) : "{c}を、欠陥のあるノードと、それ以外に分けたもの"
  note "欠陥のあるノードに依存するノードも、欠陥のあるノードに入る。" := split c
reading_phrase asSplitHealthy (s : Split) : "{s}の、欠陥の無い部分" := s.healthy
reading_phrase asSplitDefective (s : Split) : "{s}の、欠陥のあるノードとその欠陥の一覧" := s.defective
reading_noun asMatter : "妨げの種類" := Matter
reading_phrase asDefectiveReport (cs : List Translate.ContractDecl) (m : Std.HashMap String Schema.Table) (x : Adapter.RawNode × Defect × List Defect) :
  "欠陥のあるノード{x}の診断（メタデータは{m}、契約は{cs}）" := defectiveReport cs m x
reading_noun asPartReport : "クエリ 1 つの診断" := PartReport
reading_phrase asContractible (w : String) : "名前{w}の関数の契約を書けるかどうかの判定値" note "呼び出しの形をした関数で、Flowtract が意味を与えていないもの。" := contractible w
reading_phrase asPartOf (q : PartReport) : "{q}が、どのクエリのものか" := q.part
reading_phrase asPartConverted (q : PartReport) : "{q}のクエリが変換できたかどうか" := q.converted
reading_phrase asAssemble (p : Project) (n : Adapter.RawNode) (ps : List PartReport) :
  "クエリの診断{ps}から組み立てた、{n}の診断（プロジェクトは{p}）" := assemble p n ps
reading_phrase asLines (i : String) (d : Doc) : "{d}を、字下げ{i}の行にしたもの" := d.lines i
reading_phrase asFixedText (s : String) : "{s}は、決まった一覧の文字、件数、真偽、決まった区切りだけをつないだものである" := FixedText s
reading_noun asNodeReport : "ノードの診断" := NodeReport
reading_phrase asNodeName (r : NodeReport) : "{r}のノードの名前" := r.name
reading_phrase asNodeObstacles (r : NodeReport) : "{r}の妨げの一覧" := r.obstacles
reading_noun asTargetReport : "対象の診断" := TargetReport
reading_phrase asTargetName (t : TargetReport) : "{t}の対象の名前" := t.name
reading_phrase asTargetBelow (t : TargetReport) : "{t}の、閉包のノードごとの妨げの一覧" := t.below
reading_phrase asTargetClasses (t : TargetReport) : "{t}の区分の一覧" := t.classes
reading_phrase asLabelRestsOn : "最終テーブルが何に頼るかを集計する項目の名前" := Label.restsOn
reading_phrase asLabelPremise : "頼るものの名前を書く項目の名前" := Label.premise
reading_phrase asDocArr (xs : List Doc) : "出力の配列（要素は{xs}）" := Doc.arr xs
reading_noun asMark : "何に頼るかの印"
  note "外部契約、Flowtract が生成する前提の種類、条件に守られない式、テーブルを読む論理ビュー、実行の前からあるテーブルの列、既定のタイムゾーン、文字列で書いた DATETIME、テーブルを過去の時点の内容で読むこと、文について外で確かめること、行が宣言されたキーを守ることの証明が要ること、のどれか。" := Mark
reading_phrase asMarkContract : "外部契約に頼ることを示す印" := Mark.contract
reading_phrase asMarkSize (k : GoogleSql.Core.SizeKind) : "{k}についての前提に頼ることを示す印" := Mark.size k
reading_phrase asMarkMoment : "書式を指定した CAST の結果が実行の時点に依りうることを示す印" := Mark.moment
reading_phrase asMarkSession : "結果が実行する人に依りうることを示す印" := Mark.session
reading_phrase asMarkUnprotected : "条件に守られない式があることを示す印" := Mark.unprotected
reading_phrase asMarkLimit (k : GoogleSql.Tree.DataLimit) : "データによる上限のある呼び出し（{k}）があることを示す印" := Mark.limit k
reading_phrase asMarkLaterRead : "テーブルができた後に読む論理ビューかマテリアライズドビューであることを示す印" := Mark.laterRead
reading_phrase asMarkState : "実行の前からあるテーブルの列に頼ることを示す印" := Mark.state
reading_phrase asMarkZone : "既定のタイムゾーンが UTC であることに頼ることを示す印" := Mark.zone
reading_phrase asMarkDatetime : "文字列で書いた DATETIME が、オプション default_time_zone の影響を受けないことに頼ることを示す印" := Mark.datetime
reading_phrase asMarkKeys : "行が宣言されたキーを守ることの証明が要ることを示す印" := Mark.keys
reading_phrase asMarkOpenInput : "入力テーブルが、パーティションの絞り込みを要求しないことに頼ることを示す印" := Mark.openInput
reading_phrase asIsOpenInput (t : String) : "文についての前提の文{t}が、入力テーブルが絞り込みを要求しないことについてのものであること" := GoogleSql.Tree.isOpenInput t
reading_phrase asMarkStatements : "文について、ほかに外で確かめることがあると示す印" := Mark.statements
reading_phrase asDeliveredKeyed (d : Translate.Delivered) : "{d}の、行が宣言されたキーを守ることを文の後で確かめるノードの一覧" := d.keyed
reading_phrase asDeliveredStates (d : Translate.Delivered) : "{d}の、実行の前の内容を持ち越すテーブルの、期待するスキーマの一覧" := d.states
reading_phrase asViewReadingPremise : "テーブルを読む論理ビューを、テーブルができた後に読むという前提の文" := Translate.viewReadingPremise
reading_phrase asMarkEarlier : "テーブルを過去の時点の内容で読むことを示す印" := Mark.earlier
reading_phrase asVisible (p : Project) (ts : List Schema.Table) : "{p}で、クエリの変換に見せるテーブル（{ts}と、その過去の版の宣言）" := p.visible ts
reading_noun asReadingTexts : "対象のビューを、テーブルができた後に読むという前提の文の一覧" note "論理ビュー、いつも最新のマテリアライズドビュー、もとのテーブルより古い行を返しうるマテリアライズドビュー、の 3 つの文。" := Translate.readingTexts
reading_phrase asMarkName (m : Mark) : "{m}を述べる決まった文" := m.name
reading_phrase asAtomMark (m : Mark) : "{m}の決まった文を表す文字列" := Atom.mark m
reading_phrase asMarkNameFn : "印ごとの決まった文を引く関数" := Mark.name
reading_noun asRests : "証明が頼ることになるもの"
  note "変換された対象について、呼び出す契約の相手、生成する前提、条件に守られない式を持つノード、テーブルを読む論理ビューかどうか、実行の前からあるテーブル、文について外で確かめることのあるノード、既定のタイムゾーンに頼るかどうか、DATETIME を文字列で書いているかどうか、テーブルを過去の時点の内容で読むかどうか、変換が述べる前提の文の一覧。" := Rests
reading_phrase asMarkPremises (m : Mark) : "{m}が述べる、変換の前提の文の一覧" := m.premises
reading_phrase asPremisesOf {sha : ByteArray → String} (b : Base sha) (r : Assess.Result) : "{r}に示す、診断した表に共通の前提の文の一覧（始まりは{b}）" := premisesOf b r
reading_phrase asShortForm (p : String) : "前提の文{p}の短い形" note "当たるノードも期限の宣言も無い対象について、変換が代わりに述べる文。形が 1 つの文では、その文のまま。" := shortForm p
reading_phrase asToldElsewhere {sha : ByteArray → String} (b : Base sha) (r : Assess.Result) : "{r}の、共通の一覧か印が述べる前提の文の全体（始まりは{b}）" := toldElsewhere b r
reading_phrase asOthers (told : List String) (t : TargetReport) : "{t}について変換が述べる前提の文のうち、{told}に無いもの" := t.others told
reading_noun asTablePremise : "一部のテーブルについてだけ外で確かめる前提" note "前提の文と、それが当たるテーブルの名前の一覧を持つ。" := TablePremise
reading_phrase asTablePremiseText (x : TablePremise) : "{x}の文" := x.text
reading_phrase asTablePremiseTables (x : TablePremise) : "{x}が当たるテーブルの名前の一覧" := x.tables
reading_phrase asTablePremises {sha : ByteArray → String} (b : Base sha) (r : Assess.Result) : "{r}の、一部のテーブルについてだけ外で確かめる前提の一覧（始まりは{b}）" := tablePremises b r
reading_phrase asPremiseTopic (p : String) : "前提の文{p}が述べる事実" := premiseTopic p
reading_phrase asTopicName (t : Verify.ModelConditions.Topic) : "事実{t}の呼び名（英語）" := t.nameEn
reading_phrase asTopicAll : "事実の一覧" := Verify.ModelConditions.Topic.all
reading_phrase asAtomTopic (i : Fin Verify.ModelConditions.Topic.all.length) : "一覧の{i}番目の事実の呼び名を表す文字列" := Atom.topic i
reading_phrase asLabelTablePremises : "一部のテーブルについてだけ外で確かめる前提を集計する項目の名前" := Label.tablePremises
reading_phrase asLabelAbout : "前提が何についてのものかを書く項目の名前" := Label.about
reading_phrase asTablePremiseLine (x : TablePremise) : "{x}を文字の出力に書いた行" := tablePremiseLine x
reading_phrase asTablePremiseJson (x : TablePremise) : "{x}を書いた JSON" := tablePremiseJson x
reading_phrase asTablePremiseJsonFn : "一部のテーブルについてだけの前提を JSON に書く関数" := tablePremiseJson
reading_phrase asRestsOf (cs : List Translate.ContractDecl) (T : Translate.Delivered) : "変換{T}が頼るもの（プロジェクトの契約は{cs}）" := Rests.of cs T
reading_phrase asRestsContracts (r : Rests) : "{r}の契約の相手の一覧" := r.contracts
reading_phrase asTargetRests (t : TargetReport) : "{t}の、証明が頼ることになるもの" := t.rests
reading_phrase asTargetMarks (t : TargetReport) : "{t}に付いた印の一覧" := t.marks
reading_phrase asTargetJson (t : TargetReport) : "対象ごとの診断{t}を書いた JSON" := targetJson t
reading_phrase asRestsText (t : TargetReport) : "文字の出力で、{t}の行に続けて書く行の一覧" := restsText t
reading_phrase asScanUnprotected (D : GoogleSql.Tree.Decls) (s : GoogleSql.Tree.Scan) : "走査{s}の中に、条件に守られない式があるかどうか（宣言は{D}）"
  note "`IF` などの 2 番目以降の部分に、副問い合わせか外部の処理の呼び出しがあること。変換は、それを条件に関わらず計算する。" := s.unprotected D
reading_phrase asBlockedAbove (t : TargetReport) : "{t}の依存閉包にある、妨げのあるほかのノードの名前の一覧" := blockedAbove t
reading_phrase asHeadline (p : String) (t : TargetReport) : "{t}の区分を書いた文字（頼るものを書いた場所は{p}）" := headline p t
reading_phrase asWithClosure (f : Bool) (n : NodeReport) (t : TargetReport) :
  "ノードの一覧で、{n}の行に続けて、{t}が閉包について述べる文字（初めの一覧に書いた対象かは{f}）" := withClosure f n t
reading_phrase asObstacleLine (k : String) (o : Obstacle) : "文字の出力のノードの一覧で、種類{k}のノードの妨げ{o}について書く行" := obstacleLine k o
reading_phrase asFinalLines (t : TargetReport) : "文字の出力の初めの一覧で、{t}について書く行の一覧" := finalLines t
reading_phrase asNodeLines {sha : ByteArray → String} (b : Base sha) (r : Assess.Result) (n : NodeReport) :
  "文字の出力のノードの一覧で、{n}について書く行の一覧（始まりは{b}、結果は{r}）" := nodeLines b r n
reading_phrase asTextLines {sha : ByteArray → String} (b : Base sha) (r : Assess.Result) : "{r}を文字で出力した行の全体（始まりは{b}）" := textLines b r
reading_phrase asInfix {α : Type} (xs ys : List α) : "{xs}は、{ys}の中に、続いた並びとして現れる" := xs <:+: ys
reading_phrase asSummarised {sha : ByteArray → String} (b : Base sha) (r : Assess.Result) : "{r}のうち、集計する対象の一覧（始まりは{b}）" := summarised b r
reading_phrase asJudgeOne {sha : ByteArray → String} (b : Base sha) (once : Option (Converted sha b.shared)) (asked : Std.HashMap String String) (pool : Pool) (reports : Std.HashMap String NodeReport) (final : Bool) (n : Adapter.RawNode) :
  "{n}を対象とする診断（始まりは{b}、1 回だけ行った変換は{once}、送った要求は{asked}、答えは{pool}、ノードの診断は{reports}、最終のテーブルかは{final}）" := judgeOne b once asked pool reports final n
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
reading_phrase asJoinSent (f : String → Option String) (rs : List NodeReport) : "診断の並び{rs}のうち、ビューの前後の文だけのノードのものを、そのビュー（{f}による）の診断にまとめたもの" := joinSent f rs
reading_phrase asNodeSort (r : NodeReport) : "{r}に書かれた、テーブルかビューかなどの別" := r.sort
reading_phrase asSortTest : "テストかアサーション" := NodeSort.test
reading_phrase asNodeClasses (r : NodeReport) : "{r}の、ノードとしての区分の一覧" := r.classes
reading_phrase asNodeConverted (r : NodeReport) : "{r}のクエリがどれも変換できたかどうか"
  note "クエリの無いノードでは「いいえ」。" := r.converted
reading_phrase asTargetClosure (t : TargetReport) : "{t}の依存閉包のノードの名前の一覧" := t.closure
reading_phrase asTargetOwn (t : TargetReport) : "{t}の、閉包の全体についての妨げの一覧" := t.own
reading_phrase asTargetObstacles (t : TargetReport) : "{t}の、対象としての妨げの一覧" := t.obstacles
reading_noun asLabel : "出力の項目の名前か決まった文" := Label
reading_phrase asLabelDefects : "欠陥についての項目の名前" := Label.defects
reading_phrase asLabelDefectsText : "欠陥があるあいだ成果物の全体が断られることを述べる、決まった文" := Label.defectsText
reading_phrase asAtomLabel (l : Label) : "{l}を表す文字列" := Atom.label l
reading_phrase asDocText (a : Atom) : "{a}だけの内容" := Doc.text a
reading_phrase asDocObj (fs : List (Label × Doc)) : "項目{fs}からなる内容" := Doc.obj fs
reading_phrase asAnswersFor (pool : Pool) (c : List String) : "{c}のノードについての要求への答えを、{pool}から集めたもの" := answersFor pool c
reading_phrase asReadInputOf (i : Translate.StepInput) : "引き渡し{i}が read に渡すもの" := readInputOf i
reading_noun asReply : "解析器の 1 回の呼び出しの結果"
  note "状態と内容、またはトラップ。" := Translate.Reply
reading_phrase asNamesId (n : String) : "{n}の SQL が挙げるテーブルを聞く要求の識別名" := Translate.namesId n
reading_names Flowtract.Assess.result_inRange_translates : "sha" => "SHA-256の計算", "b" => "診断の始まり", "asked" => "送った要求の識別値", "pool" => "解析器の答え", "s" => "途中の状態", "t" => "対象の診断", "format" => "書式", "toFile" => "ファイルへ書くかどうか", "T" => "変換の結果", "cs" => "契約の一覧"
reading_names Flowtract.Assess.inRange_translates : "sha" => "SHA-256の計算", "b" => "診断の始まり", "once" => "使い回す変換", "asked" => "送った要求の識別値", "pool" => "解析器の答え", "reports" => "各ノードの診断", "final" => "最終のテーブルか", "n" => "対象のノード", "C" => "依存閉包", "format" => "書式", "toFile" => "ファイルへ書くかどうか", "T" => "変換の結果", "cs" => "契約の一覧"
reading_names Flowtract.Assess.attempt_eq : "sha" => "SHA-256の計算", "i" => "共通の引き渡し", "j" => "各対象の引き渡し", "wantInc" => "増分更新の結果の有無", "wantFr" => "完全再作成の結果の有無", "c" => "使い回す変換"
reading_names Flowtract.Assess.contract_marked : "sha" => "SHA-256の計算", "b" => "診断の始まり", "asked" => "送った要求の識別値", "pool" => "解析器の答え", "s" => "途中の状態", "t" => "対象の診断", "format" => "書式", "toFile" => "ファイルへ書くかどうか", "T" => "変換の結果", "n" => "変換済みのノード", "f" => "呼び出し先", "r" => "頼るもの", "p" => "生成した前提", "u" => "実行の前からあるテーブル", "q" => "文の前提"
reading_names Flowtract.Assess.blocked_not_inRange : "t" => "対象の診断", "first" => "既出の判定", "n" => "ノードの診断", "place" => "頼るものの位置", "more" => "続きの文字"
reading_names Flowtract.Assess.targets_reported : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "到達した組", "r" => "診断の結果", "t" => "対象の診断"
reading_names Flowtract.Assess.marks_shown : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "到達した組", "r" => "診断の結果", "block" => "続いた行", "n" => "ノードの診断", "t" => "対象の診断", "m" => "印", "fields" => "項目の一覧", "rests" => "頼るものの項目の一覧", "line" => "出力の行", "more" => "行の残り"
reading_names Flowtract.Assess.premise_told : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果", "cs" => "プロジェクトの契約", "t" => "対象の診断", "T" => "変換", "p" => "前提の文", "q" => "一覧の文", "m" => "印", "x" => "テーブル別の前提"
reading_names Flowtract.Assess.table_premise_shown : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果", "x" => "テーブル別の前提", "fields" => "項目の一覧"
reading_names Flowtract.Assess.premises_summarised : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果", "form" => "集計の形", "t" => "対象の診断", "p" => "前提の文", "fields" => "項目の一覧", "entries" => "前提の内容の一覧", "entry" => "前提の項目の一覧", "i" => "事実の位置"
reading_names Flowtract.Assess.marks_summarised : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果", "form" => "集計の形", "t" => "対象の診断", "m" => "印", "fields" => "項目の一覧", "entries" => "印の内容の一覧", "entry" => "印の項目の一覧"
reading_names Flowtract.Assess.inRange_iff : "converted" => "変換の成否", "os" => "妨げの一覧"
reading_names Flowtract.Assess.obstacle_class_listed : "converted" => "変換の成否", "os" => "妨げの一覧", "o" => "妨げ"
reading_names Flowtract.Assess.classesOf_ne_nil : "converted" => "変換の成否", "os" => "妨げの一覧"
reading_names Flowtract.Assess.below_listed : "sha" => "SHA-256の計算", "b" => "診断の始まり", "once" => "使い回す変換", "asked" => "送った要求の識別値", "pool" => "解析器の答え", "reports" => "各ノードの診断", "final" => "最終のテーブルか", "n" => "対象のノード", "x" => "依存先の名前", "r" => "そのノードの診断", "o" => "妨げ"
reading_names Flowtract.Assess.all_nodes_reported : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "到達した組", "r" => "診断の結果", "n" => "ノード"
reading_names Flowtract.Assess.split_complete : "e" => "成果物の内容", "n" => "ノード"
reading_names Flowtract.Assess.defective_not_inRange : "contracts" => "契約の一覧", "metadata" => "メタデータ", "x" => "欠陥のあるノード"
reading_names Flowtract.Assess.lines_fixed : "d" => "出力の内容", "indent" => "字下げ", "line" => "行"
reading_names Flowtract.Assess.toJson_fixed : "d" => "出力の内容"
reading_names Flowtract.Assess.deliver_summary : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果", "form" => "集計の形"
reading_names Flowtract.Assess.deliver_exit : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果"
reading_names Flowtract.Assess.presence_countFree : "s" => "集計"
reading_names Flowtract.Assess.obstacle_shown : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果", "n" => "ノード", "o" => "妨げ", "more" => "続きの文字", "rest" => "残りの行", "fields" => "JSONの項目", "node" => "ノードのJSONの項目"
reading_names Flowtract.Assess.every_node_reported : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "到達した組", "r" => "診断の結果", "n" => "ノード", "t" => "指定された対象"
reading_names Flowtract.Assess.Base.content : "sha" => "SHA-256の計算"
reading_names Flowtract.Assess.defects_announced : "sha" => "SHA-256の計算", "b" => "診断の始まり", "r" => "診断の結果", "form" => "集計の形", "fields" => "出力の項目"
reading_names Flowtract.Assess.split_blame : "e" => "成果物の内容", "x" => "ノードの名前"
reading_names Flowtract.Assess.reachableNodes : "fuel" => "たどる段数の上限", "seen" => "着けた名前の集まり"
reading_names Flowtract.Assess.answersFor : "pool" => "解析器の答え", "id" => "要求の識別名", "reply" => "答え"
reading_phrase asAnalysed (D : GoogleSql.Tree.Decls) (p : Part) (n s : String) (rs : List String) (m : Proto.Msg) :
  "解析の答え{m}から作る、{n}の{p}の診断（SQL は{s}、宣言は{D}、読むテーブルは{rs}）" := analysed D p n s rs m
reading_phrase asPartObstacles (q : PartReport) : "{q}が挙げる妨げの並び" := q.obstacles
reading_phrase asObstacleDetail (o : Obstacle) : "{o}の説明の文" := o.detail
reading_phrase asUnexamined (D : GoogleSql.Tree.Decls) (s : String) (m : Proto.Msg) :
  "解析の答え{m}に、全体としては調べられなかった部分があるかどうか（SQL は{s}、宣言は{D}）" := Walk.unexamined D s m
reading_phrase asUndetermined : "判定できない" := Class.undetermined
reading_names Flowtract.Assess.analysed_reasons : "D" => "変換の宣言", "part" => "どのクエリか", "node" => "ノードの名前", "sql" => "SQLの文", "reads" => "読むテーブル", "m" => "解析器の答えの木", "l" => "断る理由の一覧", "msg" => "断る文", "x" => "理由", "o" => "妨げ"
reading_names Flowtract.Assess.unexamined_undetermined : "D" => "変換の宣言", "part" => "どのクエリか", "node" => "ノードの名前", "sql" => "SQLの文", "reads" => "読むテーブル", "m" => "解析器の答えの木", "stop" => "終わりの理由"
reading_phrase asUnderstood (D : GoogleSql.Tree.Decls) (n s : String) (m : Proto.Msg) :
  "解析の答え{m}を木として読んで変換した結果（ノードは{n}、SQL は{s}、宣言は{D}）" := Translate.understood D n s m
reading_noun asStop : "変換が渡されない終わり方"
  note "解析器への要求が残っている、成果物の読み取りの規則が断った、結果の無い終了、のどれか。" := Translate.Stop
reading_phrase asStopped (o : Cli.Outcome) (t : String) : "{o}を結果とする終了（述べる文は{t}）" := Translate.Stop.stopped o t
reading_phrase asUnsupportedArtifact (l : List (String × String × String)) : "成果物にある、対応範囲外のもの{l}" := Cli.UnsupportedError.artifact l
reading_phrase asExchanges (d : Translate.Delivered) : "{d}が記録した、解析器とのやりとりの識別の一覧" := d.exchanges
reading_noun asNotAccepted : "解析の答えを読めない理由" := GoogleSql.Tree.ReadRefusal
reading_phrase asDescribe (r : GoogleSql.Tree.ReadRefusal) : "{r}を述べた文" := r.describe
reading_phrase asWalkReasons (D : GoogleSql.Tree.Decls) (s : String) (m : Proto.Msg) :
  "解析の答え{m}について、読み取りと変換が断る理由の一覧（SQL は{s}、宣言は{D}）" := Walk.reasons D s m
reading_phrase asOutputFaults (D : GoogleSql.Tree.Decls) (s : String) (m : Proto.Msg) :
  "解析の答え{m}について、出力の列の名前と型を断る文の一覧（SQL は{s}、宣言は{D}）" := Walk.outputFaults D s m
reading_names Flowtract.Assess.Walk.understood_listed : "D" => "変換の宣言", "node" => "ノードの名前", "sql" => "SQLの文", "m" => "解析器の答えの木", "l" => "断る理由の一覧", "msg" => "断る文", "x" => "理由"
reading_noun asNever : "受け付けられない設定の規則"
  note "Flowtract の対応範囲によらず、BigQuery かツールが受け付けない設定。断る理由、当てはまるノードの種別、受け付けない相手、根拠を持つ。" := Adapter.Never
reading_phrase asNevers : "受け付けられない設定の規則の一覧" := Adapter.nevers
reading_phrase asNeverReason (r : Adapter.Never) : "{r}の理由の名前" := r.reason
reading_phrase asNeverKinds (r : Adapter.Never) : "{r}が当てはまるノードの種別の一覧（空なら、すべて）" := r.kinds
reading_phrase asNeverOn (r : Adapter.Never) (v : String) : "{r}が、書かれた値{v}について断る理由" := r.on v
reading_phrase asMissingKind (k : Dependency.NodeKind) : "種別{k}が、必要なコンパイル結果が無いことを表すかどうか" := Adapter.missingResultKind k
reading_phrase asKindText (k : Dependency.NodeKind) : "種別{k}の名前" := Adapter.kindName k
reading_phrase asArtifactObstacles (n : Adapter.RawNode) : "成果物の記載だけから分かる、{n}の妨げの一覧" := artifactObstacles n
reading_noun asWhoRefuses : "受け付けない相手と根拠" := Refusal
reading_phrase asWhoRefusesOf (k : String) (o : Obstacle) : "種別{k}のノードの{o}について示す、受け付けない相手と根拠" := refusal? k o
reading_noun asBasis : "妨げの根拠" := Basis
reading_phrase asObstacleBasis (o : Obstacle) : "{o}の根拠" := o.basis
reading_phrase asBasisArtifact : "成果物の記載" := Basis.artifact
reading_phrase asBasisAnalysis : "解析の結果" := Basis.analysis
reading_names Flowtract.Assess.refused_marked : "n" => "ノード", "r" => "規則", "value" => "書かれた値", "o" => "妨げ"
reading_names Flowtract.Assess.refusal_grounded : "kind" => "ノードの種別", "o" => "妨げ"

/-! ## What a contract does not help, statements of other kinds, tables an operation makes -/

reading_phrase asSafeNames (before ts : List GoogleSql.Tree.Token) : "読んだ語が{before}（後ろから）のとき、続く語{ts}の中で、直前に SAFE. の付いた、契約でしか意味を与えられない関数の名前の一覧" := Wanted.safeNames before ts
reading_phrase asSafeObstacles (p : Part) (s : String) : "{p}の SQL {s}の中で、契約でしか意味を与えられない関数の前に SAFE. を書いた呼び出しによる妨げの一覧" := safeObstacles p s
reading_phrase asStatementKind (t : String) : "解析器のメッセージ{t}が述べる、対応していない文の種類（述べていなければ値なし）" := Translate.statementKind? t
reading_phrase asUncontracted (cs : List Translate.ContractDecl) (s : String) : "SQL {s}が呼ぶのに契約{cs}の中に無く、解析器に聞く前に断る関数の一覧" := Translate.uncontracted cs s
reading_phrase asMakerOf (p : Project) (done : Std.HashMap String NodeReport) (t : String) : "{p}の、診断の済んだ操作{done}の中で、テーブル{t}を作るもの（無ければ値なし）" := makerOf? p done t
reading_phrase asWrittenElsewhere (p : Project) (n : Adapter.RawNode) (o : Obstacle) : "{o}が、{p}の{n}の文がほかのテーブルへ書くか、宣言の無いテーブルを読むことによるものなら、そのとおりに述べ直したもの" := writtenElsewhere p n o
reading_phrase asReadInFunction (cs : List String) (n : Adapter.RawNode) (o : Obstacle) : "{o}が、{n}の呼ぶ関数の本体がほかのテーブルを読むことによるものなら、そのとおりに述べ直したもの（契約のある関数は{cs}）" := readInFunction cs n o
reading_phrase asOwnMaterialization (m : Adapter.Json) (n : Option String) : "{m}の中のマクロ{n}が定める、組み込みのどれでもないマテリアライゼーションの名前（無ければ値なし）" := Adapter.Dbt.ownMaterialization m n
reading_phrase asMacroPremise (m : Adapter.Json) (n : Option String) : "{m}の中のマクロ{n}について、外で確認すること" := Adapter.Dbt.macroPremise m n

end Flowtract.Words
