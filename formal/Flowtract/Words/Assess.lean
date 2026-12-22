import Flowtract.Words
import Flowtract.Words.EngineArtifact
import Flowtract.Assess.Render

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
reading_phrase asContentOf (r : Except String Adapter.Reading) : "{r}の内容" := contentOf r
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

end Flowtract.Words
