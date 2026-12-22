import Flowtract.Assess.Certificate
import Flowtract.Assess.Walk
import Flowtract.Assess.Provisional
import Flowtract.Assess.Metadata

/-!
# Flowtract.Assess.Diagnosis — obstacles, classes and the diagnosis of nodes and targets

**What the classes mean.** `Class.inRange` says one thing only: the conversion of the product
delivers. It does not say that a requirement can be proved, nor that a verification will be
established. The three other classes can hold at once, and each comes from obstacles that are
listed; none hides another (`classesOf`).

**Node and target.** A node is in range if its own statement converts
(`Translate.translateNode`) and nothing else about it stands in the way. A target is in range
if no node of its dependency closure has an obstacle and `Translate.run` — run for this very
target — delivers its translation.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Content RawNode)
open Flowtract.Translate (M Stop StepInput)

/-! ## Classes -/

/-- 意味: 診断の区分。`inRange` は「現在の技術的な対応範囲内」、`additionalDefinition` は「外部契約などの
追加の定義が要る」、`unsupported` は「対応していない機能がある」、`defectiveInput` は「コンパイル結果の
その部分に欠陥がある」（直すのは入力であって、対応範囲の問題ではない）、`undetermined` は「情報の不足や
解析できないことにより判定できない」。`inRange` 以外は同時に成り立ちうる。 -/
inductive Class where
  | inRange
  | additionalDefinition
  | unsupported
  | defectiveInput
  | undetermined
  deriving DecidableEq, Repr

namespace Class

def all : List Class := [.inRange, .additionalDefinition, .unsupported, .defectiveInput, .undetermined]

def name : Class → String
  | .inRange => "within the technical range"
  | .additionalDefinition => "additional definition needed"
  | .unsupported => "unsupported feature"
  | .defectiveInput => "defective input"
  | .undetermined => "cannot be determined"

/-- The word of the machine-readable output. -/
def word : Class → String
  | .inRange => "inRange"
  | .additionalDefinition => "additionalDefinition"
  | .unsupported => "unsupported"
  | .defectiveInput => "defectiveInput"
  | .undetermined => "undetermined"

theorem mem_all (c : Class) : c ∈ all := by cases c <;> decide

end Class

/-- The class of an obstacle, from what it is about. It is never `inRange`.

意味: 妨げが、どの区分に当たるか。情報の不足、入力の食い違い、解析できないこと、道具の失敗は「判定
できない」。利用者や第三者が定義した関数と、モデルを呼び出す関数（`ML.`・`AI.` で始まるもの、
`EXTERNAL_QUERY`）は、その意味を外から与える必要があるので「追加の定義が要る」。それ以外は「対応して
いない機能」。 -/
def Feature.cls : Feature → Class
  | .matter m =>
    match m with
    | .nodeKind | .incrementalUpdate | .updateMethod | .artifact | .unknownType | .conversion
    | .orderOnlyDependency | .viewOverTable | .viewMayFail => .unsupported
    | .missingSql | .duplicateNode | .undeclaredDependency | .nodeAndSource | .updateDeclaration
    | .dependencyCycle | .defectiveDependency => .defectiveInput
    | .missingSchema | .unknownTable | .upstreamColumns | .missingCompileResult | .rejected
    | .dependencies | .unusableInput | .viewNotChecked | .notExamined | .toolFailure => .undetermined
  | .userFunction | .unknownFunction => .additionalDefinition
  | .function w =>
    if (Feature.after? "ML." w.text).isSome || (Feature.after? "AI." w.text).isSome || w.text == "EXTERNAL_QUERY"
    then .additionalDefinition else .unsupported
  | _ => .unsupported

theorem Feature.cls_ne_inRange (f : Feature) : f.cls ≠ .inRange := by
  unfold Feature.cls
  split
  · split <;> decide
  · decide
  · decide
  · split <;> decide
  · decide

/-! ## Obstacles -/

/-- 意味: 分かったことの根拠。成果物の記載、解析器による解析の結果、SQL の字面だけ、変換の結果。 -/
inductive Basis where
  | artifact
  | analysis
  | syntaxOnly
  | provisional
  | conversion
  deriving DecidableEq, Repr

def Basis.word : Basis → String
  | .artifact => "artifact"
  | .analysis => "analysis"
  | .syntaxOnly => "syntaxOnly"
  | .provisional => "provisional"
  | .conversion => "conversion"

/-- What a basis establishes, and what it does not. -/
def Basis.text : Basis → String
  | .artifact => "stated in the compiled artifact"
  | .analysis => "from the analysis of the statement"
  | .syntaxOnly =>
    "from the words of the SQL text only: the statement was not analysed, types and implicit conversions are not known, and what was not found is not excluded"
  | .provisional =>
    "from an analysis in which a function the analyzer does not know was declared provisionally, with any arguments and an assumed result type: what depends on that type, the output columns among it, is not known, and what was not found is not excluded"
  | .conversion => "from the conversion into the formal model"

/-- 意味: ノードのどのクエリか。作成のクエリ、増分クエリ、全件更新のクエリ。 -/
inductive Part where
  | create
  | incremental
  | fullRefresh
  deriving DecidableEq, Repr

def Part.word : Part → String
  | .create => "create"
  | .incremental => "incremental"
  | .fullRefresh => "fullRefresh"

/-- One reason why something is not in range, or why this is not known.

意味: 妨げ 1 つ。何についてか（`feature`。区分はここから決まる）、どのクエリか（クエリについてのもので
なければ「なし」）、根拠、内容を述べた文。 -/
structure Obstacle where
  feature : Feature
  part : Option Part := none
  basis : Basis
  detail : String
  deriving DecidableEq

def Obstacle.cls (o : Obstacle) : Class := o.feature.cls

/-- **The classes of a node or a target**: in range if and only if it converts and has no
obstacle; otherwise the classes of all obstacles, and "cannot be determined" where there is
none although it does not convert.

意味: 区分。変換でき、妨げが一つも無いときだけ「範囲内」。そうでなければ、すべての妨げの区分。変換
できないのに妨げが見つかっていなければ「判定できない」。 -/
def classesOf (converted : Bool) (obstacles : List Obstacle) : List Class :=
  match obstacles with
  | [] => if converted then [.inRange] else [.undetermined]
  | os => Class.all.filter fun c => os.any (·.cls == c)

/-- 題名: 「範囲内」と区分されるのは、変換でき、妨げが一つも無いとき、かつそのときに限る -/
theorem inRange_iff (converted : Bool) (os : List Obstacle) :
    .inRange ∈ classesOf converted os ↔ converted = true ∧ os = [] := by
  unfold classesOf
  cases os with
  | nil => cases converted <;> simp
  | cons o rest =>
    simp only [List.mem_filter, List.any_eq_true, beq_iff_eq, reduceCtorEq, and_false, iff_false, not_and,
      not_exists]
    exact fun _ x _ => Feature.cls_ne_inRange x.feature

/-- 題名: どの妨げの区分も、区分の一覧に現れる（ほかの妨げに隠れない） -/
theorem obstacle_class_listed (converted : Bool) (os : List Obstacle) (o : Obstacle) (h : o ∈ os) :
    o.cls ∈ classesOf converted os := by
  unfold classesOf
  cases os with
  | nil => cases h
  | cons a rest =>
    exact List.mem_filter.2 ⟨Class.mem_all _, List.any_eq_true.2 ⟨o, h, by simp⟩⟩

/-- 題名: 区分が空になることは無い -/
theorem classesOf_ne_nil (converted : Bool) (os : List Obstacle) : classesOf converted os ≠ [] := by
  cases os with
  | nil => unfold classesOf; cases converted <;> simp
  | cons o rest => exact List.ne_nil_of_mem (obstacle_class_listed converted _ o (List.mem_cons_self ..))

/-! ## Obstacles from the refusals of the product -/

/-- 意味: 値の意味論が扱わない型の種類の名前（`TYPE_STRING` など）から。 -/
def ofKind (k : String) : Feature := Feature.ofType ((Feature.after? "TYPE_" k).getD k)

/-- 意味: 規則の無いフィールド（メッセージ `m` の `f`）が、何についてのものか。値（`ValueProto`）の
フィールドは、その型についてのもの、シグネチャの選択肢は、その選択肢についてのものである。 -/
def ofField (m f : String) : Feature :=
  let m := (Feature.after? "googlesql." m).getD m
  if f = "has_explicit_type" then Feature.ofArm "cast"
  else if m = "FunctionArgumentTypeOptionsProto" ∨ m = "FunctionSignatureOptionsProto" then
    Feature.ofSignatureOption f
  else match m == "ValueProto", f.splitOn "_value" with
    | true, [kind, ""] => Feature.ofType (Feature.upper kind)
    | _, _ => Feature.ofArm f

/-- 意味: 読み取りの拒否が、何についてのものか。 -/
def ofReadRefusal : GoogleSql.Resolved.ReadRefusal → Feature
  | .field m f => ofField m f
  | .value _ f _ _ => if f = "has_explicit_type" then Feature.ofArm "cast" else Feature.ofArm f
  | .node _ arm => Feature.ofArm arm
  | .exprType k => ofKind k
  | .noValueRead _ _ k => ofKind k
  | .function n _ _ => Feature.ofAnalyzerFunction n
  | .inconsistent _ _ => .matter .toolFailure

/-- 意味: 理由をすべて挙げる読み取りの拒否が、何についてのものか。 -/
def ofTreeRefusal : GoogleSql.Tree.ReadRefusal → Feature
  | .field m f => ofField m f
  | .value _ f _ _ => if f = "has_explicit_type" then Feature.ofArm "cast" else Feature.ofArm f
  | .node _ arm => Feature.ofArm arm
  | .exprType k | .noValueRead _ _ k => ofKind (String.ofList (k.toList.takeWhile fun c => c != '<' && c != ' '))
  | .function n _ => Feature.ofAnalyzerFunction n
  | .external _ n => Feature.ofSqlFunction (Feature.upper n)
  | .inconsistent _ _ => .matter .toolFailure

/-- 意味: `found` に、理由をすべて挙げる読み取りが見つけた妨げを加える。同じものについての妨げは
1 つでよい。名前の付かない構文は、説明が違えば別の妨げである。 -/
def withTree (part : Part) (basis : Basis) (m : Proto.Msg) (found : List Obstacle) : List Obstacle :=
  (Walk.treeReasons m).foldl (fun acc e =>
    let o : Obstacle := ⟨ofTreeRefusal e, some part, basis, e.describe⟩
    if acc.any fun x => x.feature == o.feature && (o.feature != .otherConstruct || x.detail == o.detail) then acc
    else acc ++ [o]) found

/-- 意味: 答えの中の、妨げをすべて調べたとは言えない場所。「判定できない」の妨げとして挙げる。 -/
def notExamined (part : Part) (basis : Basis) (m : Proto.Msg) : List Obstacle :=
  (Walk.unexamined m).map fun x => ⟨.matter .notExamined, some part, basis,
    "the inside of the field " ++ x.2 ++ " of " ++ x.1 ++
      " was looked at for functions, kinds of expressions and their types only; other obstacles in it are not known"⟩

/-- 意味: 変換の拒否が、何についてのものか。 -/
def ofRefusal (r : GoogleSql.Resolved.Refusal) : Feature :=
  match r with
  | .noValueRead _ _ k => ofKind k
  | .noValueOutput _ _ k => ofKind k
  | r => match r.kind with
    | .unsupported => .matter .conversion
    | .toolFailure => .matter .toolFailure

/-- 意味: 変換が変換を渡さずに終わったときの、妨げ。 -/
def ofStop (part : Option Part) : Stop → Obstacle
  | .need _ _ => ⟨.matter .toolFailure, part, .conversion, "the conversion asks for an analysis that was not made"⟩
  | .refused a =>
    match a.outcome with
    | .unsupported _ => ⟨.matter .conversion, part, .conversion, "the reading of the artifact refuses the target"⟩
    | _ => ⟨.matter .unusableInput, part, .conversion, "the reading of the artifact finds the input unusable"⟩
  | .stopped o m =>
    match o with
    | .unsupported _ => ⟨.matter .conversion, part, .conversion, m⟩
    | .input _ => ⟨.matter .unusableInput, part, .conversion, m⟩
    | _ => ⟨.matter .toolFailure, part, .conversion, m⟩

/-! ## The project under diagnosis -/

/-- What is fixed during a diagnosis.

意味: 診断のあいだ変わらないもの。読み取った内容、名前で引く表、依存の順、記述子集合、入力テーブルの
列（宣言とメタデータ）、ノードのテーブルについてのメタデータ（上流の列が SQL から分からないときに
使う）、参照を解決するための依存グラフ。 -/
structure Project where
  content : Content
  look : String → Option RawNode
  order : List String
  descriptors : Proto.Descriptors
  schemas : Std.HashMap String Schema.Table
  nodeMetadata : Std.HashMap String Schema.Table
  graph : Dependency.Graph

/-- 意味: ノードのクエリ（どのクエリかと SQL）。テストのクエリは、テーブルを作らないので含めない。
Python のモデルのコードは、SQL ではないので含めない。全件
更新のクエリは、作成のクエリと同じなら含めない。 -/
def partsOf (n : RawNode) : List (Part × String) :=
  if NodeSort.of n.kind = .test || NodeSort.of n.kind = .pythonModel then [] else
    (n.compiledSql.map (Part.create, ·)).toList ++
      ((n.incremental.bind (·.query)).map (Part.incremental, ·)).toList ++
      (((n.incremental.bind (·.refresh)).filter fun s => n.compiledSql ≠ some s).map (Part.fullRefresh, ·)).toList

/-- 意味: 要求の識別名。作成のクエリでは、`translate` の要求と同じ名前にする（同じ答えを変換にも使う）。 -/
def requestId (base : String → String) (part : Part) (node : String) : String :=
  match part with
  | .create => base node
  | p => p.word ++ "/" ++ base node

/-- 意味: クエリ 1 つの診断。使っているもの、その根拠、読むテーブル、妨げ、変換できたか、出力の列。 -/
structure PartReport where
  part : Part
  used : List Feature
  basis : Basis
  reads : List String
  obstacles : List Obstacle
  converted : Bool
  columns : Option Schema.Table

/-- 意味: ノード 1 つの診断。 -/
structure NodeReport where
  name : String
  sort : NodeSort
  /-- The kind as the reading names it. -/
  kind : String
  deps : List String
  parts : List PartReport
  /-- Obstacles that belong to no single query. -/
  own : List Obstacle
  /-- What is said besides: it is no obstacle and decides no class. -/
  remarks : List Obstacle := []
  /-- The table its readers are analysed against. -/
  table : Option Schema.Table

def NodeReport.obstacles (r : NodeReport) : List Obstacle := r.own ++ r.parts.flatMap (·.obstacles)

/-- 意味: ノードの文がどれも変換できたか。クエリの無いノードは偽。 -/
def NodeReport.converted (r : NodeReport) : Bool := !r.parts.isEmpty && r.parts.all (·.converted)

def NodeReport.classes (r : NodeReport) : List Class := classesOf r.converted r.obstacles

/-- 意味: ノードについて数え、示す妨げ。テストとアサーションは、テーブルを作らず、解析しないので、成果物の欠陥
だけを示す。 -/
def NodeReport.counted (r : NodeReport) : List Obstacle :=
  if r.sort = .test then r.obstacles.filter (·.cls == .defectiveInput) else r.obstacles

/-- 意味: ノードについて示す区分。欠陥の無いテストとアサーションには、区分が無い。 -/
def NodeReport.countedClasses (r : NodeReport) : List Class :=
  if r.sort = .test then (r.counted.map (·.cls)).eraseDups else r.classes

/-- 意味: ノードのクエリが読むテーブルがすべて分かっているか。解析器がテーブルの名前を挙げられなかった
クエリがあれば偽。 -/
def listed (parts : List PartReport) : Bool :=
  !parts.isEmpty && parts.all fun q => !(q.basis == .syntaxOnly && q.reads.isEmpty)

/-- 意味: ノードが読むテーブル。クエリから分からなければ、宣言された依存先のすべて。 -/
def NodeReport.reads (r : NodeReport) : List String :=
  if listed r.parts then r.parts.flatMap (·.reads) else r.deps

def NodeReport.used (r : NodeReport) : List Feature := (r.parts.flatMap (·.used)).eraseDups

/-! ## One query -/

/-- 意味: 要求への答えを、`translate` と同じ規則（`Translate.answerOf`）で読む。 -/
def answer (p : Project) (pool : Pool) (node id : String) (entry : GoogleSql.Analyzer.Entry) :
    M (Option (Proto.Msg × ByteArray)) :=
  match pool[id]? with
  | none => .ok none
  | some reply => Translate.answerOf p.descriptors [⟨id, reply⟩] node ⟨id, entry, ByteArray.empty⟩

/-- Whether the product has no rule for a feature that was found in the words of a query. The
answer comes from the rules themselves: a scan and an expression of that kind are given to
`scanRule` and `exprRule`, a function is looked up in the table of built-in functions.

意味: 字面から見つけたものに、変換の規則が無いか。構文は、その種類の走査と式を読み取りの規則に当てて
確かめ、関数と演算子は、意味を定めている組み込み関数の表を引く。型の変換（`cast`）は、解析器が取り除く
ことがあるので、無いとは言わない。型と、解析器の木に現れない書き方についても言わない。疑似列は、宣言に書く
場所が無いので、必ず断られる。 -/
def withoutRule (f : Feature) : Bool :=
  match f with
  | .construct w =>
    let refuses (rule : Proto.Msg → Bool) (type : String) : Bool :=
      ["_node", "_base_node"].all fun e => rule (.mk type [("resolved_" ++ w.text ++ e, [.msg (.mk "" [])])])
    w.text == "pseudo_column" || w.text != "cast" && constructNames.contains w.text &&
      refuses (fun m => match (GoogleSql.Resolved.scanRule 1).parse m with | .error (.node _ _) => true | _ => false)
        GoogleSql.Resolved.anyScanT &&
      refuses (fun m => match (GoogleSql.Resolved.exprRule [] 1).parse m with | .error (.node _ _) => true | _ => false)
        GoogleSql.Resolved.anyExprT
  | .function _ | .operator _ | .otherFunction | .unknownFunction =>
    !GoogleSql.Resolved.builtins.any fun b => Feature.ofAnalyzerFunction b.name == f
  | _ => false

/-- 意味: 解析できなかったクエリの診断。字面から分かることと、解析できない理由 `why`。字面に、意味を
外から与える必要のある関数か、変換の規則の無い構文・関数があれば、それも妨げとして挙げる。 -/
def unanalysed (part : Part) (sql : String) (reads : List String) (why : List Obstacle) : PartReport :=
  let used := Tokens.features sql
  let seen := (used.filter fun f => !why.any (·.feature == f)).filterMap fun f =>
    let found (detail : String) : Option Obstacle := some ⟨f, some part, .syntaxOnly, detail⟩
    if f.cls == .additionalDefinition then
      found "a function whose meaning has to be given from outside, by an external contract"
    else if withoutRule f then found "in the words of the SQL; no rule exists for it"
    else none
  { part, used, basis := .syntaxOnly, reads, obstacles := why ++ seen, converted := false, columns := none }

/-- The name in a message of the analyzer that says that a function is not found:
`Function not found: <name> [at l:c]`, `Table-valued function not found: <name> [at l:c]`.

意味: 「関数が見つからない」という解析器のメッセージに書かれた、関数の名前。ほかのメッセージでは
「なし」。 -/
def notFound? (message : String) : Option String :=
  -- a name in back quotes can hold blanks
  let rec name (quoted : Bool) : List Char → List Char
    | [] => []
    | c :: cs =>
      if c == '`' then c :: name (!quoted) cs
      else if !quoted && (c == ' ' || c == ';') then []
      else c :: name quoted cs
  let rec go : List Char → Option (List Char)
    | [] => none
    | c :: cs =>
      match Feature.after? "unction not found: " (String.ofList (c :: cs)) with
      | some rest => some (name false rest.toList)
      | none => go cs
  (go message.toList).map String.ofList

/-- 意味: 解析器が知らない関数による妨げ。`path` は名前の部分の並び。 -/
def ofUnknown (part : Part) (path : List String) : Obstacle :=
  let name := ".".intercalate path
  ⟨Feature.ofSqlFunction (Feature.upper name), some part, .analysis,
    "the function " ++ name ++
      " is not known to the analyzer: a function defined outside, or a built-in function this version does not support"⟩

/-- 意味: 解析器の拒否・失敗による妨げ。拒否は「解析器が文を拒否した」とし、対応していない機能だとは
決めつけない（SQL の誤り、宣言した列の誤り、この解析器が知らない機能のどれかである）。解析器が、関数が
見つからないと言っているときは、その関数も妨げとして挙げる（外で定義された関数か、対応していない
組み込みの関数かは、名前から分かる範囲で分ける）。 -/
def ofAnswerStop (part : Part) : Stop → List Obstacle
  | .stopped (.unsupported _) m =>
    ⟨.matter .rejected, some part, .analysis, m⟩ ::
      match notFound? m with
      | some name => [ofUnknown part (Provisional.pathOf name)]
      | none => []
  | s => [ofStop (some part) s]

/-- Whether the query of a logical view can fail on some input, by the check the conversion makes
of every view of a closure (`Pipeline.exactOut`). The tables are those the statement was analysed
against; a view among them counts as a table with its columns, so that each view answers for its
own query.

意味: 論理ビューのクエリが失敗しうる（失敗しない範囲に無い）ときの妨げ。検査は、変換が閉包のビューに
ついて行うもの（`Pipeline.exactOut`）である。 -/
def viewMayFail (part : Part) (tables : List Schema.Table) (q : GoogleSql.Query) : List Obstacle :=
  if (Pipeline.exactOut GoogleSql.Registry.core (Translate.catalogOf tables) [] q).isSome then []
  else [⟨.matter .viewMayFail, some part, .conversion,
    "the query of this logical view can fail on some input; no meaning is given to a reader of such a view, so the view and every table that depends on it are refused"⟩]

/-- 意味: 解析された文 1 つの診断。変換は `translate` の `translateNode` そのものである。妨げは、読み取りの
規則の拒否（`Walk.refusals`）か、変換の拒否。論理ビュー（`view`）では、変換できたクエリについて、失敗
しうるかも調べる。 -/
def analysed (view : Bool) (part : Part) (node : String) (tables : List Schema.Table) (reads : List String)
    (m : Proto.Msg) : PartReport :=
  let used := Walk.features m
  let raw := (Walk.outputColumns? m).map (Schema.Table.mk node)
  match Translate.translateNode tables node reads m with
  | .ok (_, q, cols, _) =>
    { part, used, basis := .analysis, reads, converted := true
      obstacles := if view then viewMayFail part tables q else []
      columns := some (Translate.internalTable node cols) }
  | .error stop =>
    let output := (Walk.outputRefusals m).map fun e =>
      (⟨ofReadRefusal e, some part, .analysis, "the statement outputs a column of this type, which has no value semantics"⟩ :
        Obstacle)
    let found :=
      match Walk.refusals m, GoogleSql.Resolved.read m with
      | [], .ok r =>
        match GoogleSql.Resolved.convert tables r with
        | .error e => [⟨ofRefusal e, some part, .conversion, Translate.refusalText e⟩]
        | .ok _ => [ofStop (some part) stop]
      | [], .error e => [⟨ofReadRefusal e, some part, .analysis, e.describe⟩]
      | es, _ => es.map fun e => ⟨ofReadRefusal e, some part, .analysis, e.describe⟩
    let found := withTree part .analysis m found
    let obstacles := found ++ (output.filter fun o => !found.any (·.feature == o.feature)) ++
      notExamined part .analysis m
    { part, used, basis := .analysis, reads, obstacles, converted := false, columns := raw }

/-- 題名: 調べきれない場所がある文は、変換できなければ「判定できない」にも区分される

A part that was not examined is never silent: the class "cannot be determined" is shown.

変数:
* `view` — ノードが論理ビューか
* `part`、`node`、`tables`、`reads` — 診断するクエリと、それが読むテーブル
* `m` — 解析器の答えの木
* `stop` — 変換が渡されない理由 -/
theorem unexamined_undetermined (view : Bool) (part : Part) (node : String) (tables : List Schema.Table)
    (reads : List String) (m : Proto.Msg) (stop : Stop)
    (h : Translate.translateNode tables node reads m = .error stop) (hu : Walk.unexamined m ≠ []) :
    .undetermined ∈ classesOf false (analysed view part node tables reads m).obstacles := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hu
  have hm : ∃ o ∈ notExamined part .analysis m, o.cls = .undetermined :=
    ⟨_, List.mem_map_of_mem hx, rfl⟩
  obtain ⟨o, ho, hc⟩ := hm
  rw [← hc]
  refine obstacle_class_listed _ _ o ?_
  unfold analysed
  rw [h]
  exact List.mem_append_right _ ho

/-- 意味: 解析器が、行ごとの関数を知らないと述べて文を断ったときの、その関数の名前の部分の並び。
テーブル関数では「なし」（列が分からないので、仮に宣言しても解析できない）。 -/
def unknownScalar? : Stop → Option (List String)
  | .stopped (.unsupported _) m =>
    if (m.splitOn "able-valued function not found: ").length > 1 then none
    else (notFound? m).map Provisional.pathOf
  | _ => none

/-- 意味: 知らない関数を仮に宣言して解析できた文の診断。断られたことと知らない関数は、妨げのまま残る。
仮定した型についての妨げは挙げない。変換できたとは決して言わず、出力の列も下流に渡さない。 -/
def lookedBehind (part : Part) (reads : List String) (why : List Obstacle) (ds : List Provisional.Declared)
    (m : Proto.Msg) : PartReport :=
  let unknown := (ds.map (ofUnknown part ·.path)).filter fun o => !why.any (·.detail == o.detail)
  let assumed := ds.map fun d => Feature.ofType d.result
  let ours (o : Obstacle) : Bool := assumed.contains o.feature ||
    (o.detail.splitOn (Provisional.group ++ ":")).length > 1
  let present := (Walk.refusals m).map fun e =>
    (⟨ofReadRefusal e, some part, .provisional, e.describe⟩ : Obstacle)
  let seen := (withTree part .provisional m present).filter fun o => !ours o
  let start := why ++ unknown
  { part, basis := .provisional, reads, converted := false, columns := none
    used := ((Walk.features m).filter (fun f => f != .userFunction && !assumed.contains f) ++
      ds.map fun d => Feature.ofSqlFunction (Feature.upper (".".intercalate d.path))).eraseDups
    obstacles := start ++ (seen.filter fun o => !start.any (·.feature == o.feature)) ++
      notExamined part .provisional m }

/-- What is known about a table a query reads. -/
inductive Known where
  | table (t : Schema.Table)
  | missing (o : Obstacle)

/-- 意味: クエリが読むテーブルの列。入力テーブルは宣言かメタデータから、上流のノードはその診断から
（SQL から分からなければ、そのテーブルのメタデータから）。 -/
def known (p : Project) (done : Std.HashMap String NodeReport) (part : Part) (name : String) : Known :=
  match p.look name with
  | some _ =>
    match (done[name]?.bind (·.table)) with
    | some t => .table t
    | none => .missing ⟨.matter .upstreamColumns, some part, .analysis,
        "the columns of " ++ name ++ ", which this query reads, are not known, because that node could not be analysed"⟩
  | none =>
    match p.schemas[name]? with
    | some t => .table t
    | none =>
      if p.content.sources.contains name then
        .missing ⟨.matter .missingSchema, some part, .artifact,
          "the schema of the external input table " ++ name ++
            " is not known: declare it in the Lean project (--project) or give metadata of the table (--metadata)"⟩
      else
        .missing ⟨.matter .unknownTable, some part, .analysis,
          "the SQL reads " ++ name ++ ", which is neither a node nor a declared source of the project"⟩

/-- What the diagnosis of one query needs or gives. -/
inductive Progress (α : Type) where
  | need (requests : List Translate.Request)
  | done (a : α)

/-- 意味: 解析器が知らない行ごとの関数があるとき、それを仮に宣言してもう一度解析を求め、文のほかの所に
ある妨げを調べる（`Provisional`）。`id` は元の要求の識別名、`why` は元の拒否。解析できなければ、字面から
分かることだけを答える。 -/
def lookBehind (p : Project) (pool : Pool) (node : String) (tables : List Schema.Table) (part : Part)
    (sql : String) (reads : List String) (id : String) (why : List Obstacle) :
    (fuel : Nat) → List Provisional.Declared → Option (List Provisional.Declared) → Progress PartReport
  | fuel + 1, _, some ds =>
    let id' := id ++ "/provisional/" ++ toString fuel
    let giveUp := unanalysed part sql reads
      (why ++ (ds.map (ofUnknown part ·.path)).filter fun o => !why.any (·.detail == o.detail))
    match answer p pool node id' .analyze with
    | .ok (some (m, _)) => .done (lookedBehind part reads why ds m)
    | .error s => lookBehind p pool node tables part sql reads id why fuel ds (Provisional.next ds (unknownScalar? s))
    | .ok none =>
      match Provisional.request tables sql ds with
      | .error _ => .done giveUp
      | .ok m =>
        match Translate.encodeRequest p.descriptors id' .analyze m with
        | .ok r => .need [r]
        | .error _ => .done giveUp
  | _, tried, _ => .done (unanalysed part sql reads
      (why ++ (tried.map (ofUnknown part ·.path)).filter fun o => !why.any (·.detail == o.detail)))

/-- **The diagnosis of one query.** The tables handed to the analyzer are, for a creation
query whose dependencies are all known, those of `Translate.nodeTables`: the declared
dependencies in their order.

意味: クエリ 1 つの診断。SQL が挙げるテーブルを解析器に聞き、その列がすべて分かれば解析を求め、分から
なければ、分からないテーブルのすべてを挙げて、字面から分かることだけを答える。 -/
def diagnosePart (p : Project) (pool : Pool) (done : Std.HashMap String NodeReport) (n : RawNode)
    (self : Option Schema.Table) (part : Part) (sql : String) : Progress PartReport :=
  let namesId := requestId Translate.namesId part n.name
  match answer p pool n.name namesId .extractTableNames with
  | .error s => .done (unanalysed part sql [] (ofAnswerStop part s))
  | .ok none =>
    match Translate.encodeRequest p.descriptors namesId .extractTableNames
        (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings sql) with
    | .ok r => .need [r]
    | .error s => .done (unanalysed part sql [] [ofStop (some part) s])
  | .ok (some (m, _)) =>
    match GoogleSql.Analyzer.tableNames? m with
    | none => .done (unanalysed part sql []
        [⟨.matter .toolFailure, some part, .analysis, "the answer of the analyzer is not a list of table names"⟩])
    | some names =>
      let reads := (names.map fun r => (p.graph.resolve r).getD r).eraseDups
      let ordered := n.declaredDeps.eraseDups.filter reads.contains ++
        reads.filter (!n.declaredDeps.contains ·)
      let found := ordered.map fun t =>
        if t = n.name then
          match part, self with
          | .incremental, some s => Known.table s
          | .incremental, none => .missing ⟨.matter .upstreamColumns, some part, .analysis,
              "the columns of the table before the update are not known, because the creation query could not be analysed"⟩
          | _, _ => .missing ⟨.matter .dependencies, some part, .analysis, "the query reads its own table"⟩
        else known p done part t
      let missing := found.filterMap fun | .missing o => some o | _ => none
      let tables := found.filterMap fun | .table t => some t | _ => none
      if !missing.isEmpty then .done (unanalysed part sql reads missing)
      else
        let id := requestId Translate.analyzeId part n.name
        match answer p pool n.name id .analyze with
        | .error s =>
          let why := ofAnswerStop part s
          match unknownScalar? s with
          | none => .done (unanalysed part sql reads why)
          | some path => lookBehind p pool n.name tables part sql reads id why Provisional.attempts []
              (Provisional.next [] (some path))
        | .ok (some (m, _)) => .done (analysed (n.kind == .view) part n.name tables reads m)
        | .ok none =>
          match Translate.analyzeRequestOf p.descriptors tables n.name sql with
          | .ok r => .need [{ r with id := id }]
          | .error (.stopped (.unsupported _) m) =>
            .done (unanalysed part sql reads [⟨.matter .unknownType, some part, .conversion, m⟩])
          | .error s => .done (unanalysed part sql reads [ofStop (some part) s])

/-! ## One node -/

/-- 意味: 成果物の記載だけから分かる、ノードの妨げ。読み取りが「対応範囲の外」とする理由
（`RawNode.unsupported`）のすべて、足りないコンパイル結果、変換に製品の経路が無い増分更新、SQL の
無いこと。 -/
def artifactObstacles (n : RawNode) : List Obstacle :=
  (if Adapter.missingResultKind n.kind then
    [⟨.matter .missingCompileResult, none, .artifact, Adapter.kindName n.kind⟩]
   else n.unsupported.map fun f => ⟨Feature.ofSetting f.1, none, .artifact, f.1 ++ ": " ++ f.2⟩) ++
  (match Translate.checkKinds "" [n] with
   | .ok _ => []
   | .error s => [{ ofStop none s with feature := .matter .incrementalUpdate, basis := .artifact }]) ++
  (if n.compiledSql.isNone && Adapter.supportedNodeKind n.kind then
    [⟨.matter .missingSql, none, .artifact, "the artifact has no compiled SQL for this node"⟩] else [])

/-- 意味: 宣言された依存先のうち、SQL が読まないもの。実行の順だけを決める依存（Dataform のアサーションへの
依存など）である。SQL が読むテーブルが分からないときは、テストとアサーションだけを挙げる。 -/
def orderOnly (p : Project) (n : RawNode) (parts : List PartReport) : List String :=
  let reads := parts.flatMap (·.reads)
  if listed parts then n.declaredDeps.eraseDups.filter fun d => d != n.name && !reads.contains d
  else n.declaredDeps.eraseDups.filter fun d => (p.look d).any fun x => NodeSort.of x.kind == .test

/-- 意味: 宣言された依存と、SQL が読むテーブルとの食い違い。SQL が読まない依存先は、「実行の順だけを決める
依存」として挙げる。そのほかの食い違いの判定は、変換が使う検査（`Dependency.nodeOk`）そのもの。 -/
def dependencyObstacles (p : Project) (n : RawNode) (parts : List PartReport) : List Obstacle :=
  let unread := orderOnly p n parts
  let order := unread.map fun d =>
    let what := if (p.look d).any fun x => NodeSort.of x.kind == .test then ", a test or assertion," else ""
    (⟨.matter .orderOnlyDependency, none, .analysis,
      "the dependency on " ++ d ++ what ++
        " orders the execution only: the SQL is not known to read it. This version of the conversion does not accept such a dependency. Nothing has to be supplied for it"⟩ :
      Obstacle)
  if !listed parts then order
  else
    let readsOf (q : Part) : List String := ((parts.find? (·.part == q)).map (·.reads)).getD []
    let node := { Adapter.RawNode.toNode (fun _ => []) (fun _ => "") n with
      declaredDeps := n.declaredDeps.filter fun d => !unread.contains d
      sqlRefs := readsOf .create ++ readsOf .fullRefresh
      incrementalRefs := (n.incremental.bind (·.query)).map fun _ => readsOf .incremental }
    let g := { p.graph with nodes := p.graph.nodes.map fun x => if x.name == n.name then node else x }
    if Dependency.nodeOk g p.order n.name then order
    else order ++ [⟨.matter .dependencies, none, .analysis, Translate.closureDiagnosis g [n.name]⟩]

/-- Whether a view of the closure can fail is a check of the closure. It needs the converted query; where
there is none, that the check was not made is an item of its own.

意味: 「論理ビューが失敗しうるかを確かめていない」という項目。 -/
def viewNotChecked : Obstacle :=
  ⟨.matter .viewNotChecked, none, .conversion,
    "whether the query of this logical view can fail on some input was not checked, because the query was not converted; a view whose query can fail is refused together with every table that depends on it"⟩

/-- 意味: 論理ビューの作成のクエリが変換できなかったなら、`viewNotChecked`。そのビューに別の妨げ `found` があれば、
断られる理由はそれで足りており、これは妨げではなく補足として示す。 -/
def viewUnchecked (n : RawNode) (parts : List PartReport) : List Obstacle :=
  if n.kind == .view && !parts.any fun q => q.part == .create && q.converted then [viewNotChecked] else []

/-- 意味: 診断したクエリから、ノードの診断を組み立てる。 -/
def assemble (p : Project) (n : RawNode) (parts : List PartReport) : NodeReport :=
  let sort := NodeSort.of n.kind
  let found := artifactObstacles n ++ dependencyObstacles p n parts
  let unchecked := viewUnchecked n parts
  let alone := (found ++ parts.flatMap (·.obstacles)).isEmpty
  let derived := (parts.find? (·.part == .create)).bind (·.columns)
  { name := n.name, sort, kind := Adapter.kindName n.kind, deps := n.declaredDeps, parts
    own := if alone then found ++ unchecked else found
    remarks := if alone then [] else unchecked
    table := match derived.filter fun t => Schema.wellFormed [t] with
      | some t => some t
      | none => p.nodeMetadata[n.name]? }

/-- 題名: 変換できなかった論理ビューには、「失敗しうるかを確かめていない」ことが必ず示される。補足として示すのは、別の妨げがあるときだけである

変数:
* `n` — 論理ビューのノード
* `parts` — そのクエリの診断。作成のクエリは変換できていない -/
theorem view_checked_or_said (p : Project) (n : RawNode) (parts : List PartReport) (hv : n.kind = .view)
    (h : ∀ q ∈ parts, q.part = .create → q.converted = false) :
    viewNotChecked ∈ (assemble p n parts).obstacles ∨
      viewNotChecked ∈ (assemble p n parts).remarks ∧ (assemble p n parts).obstacles ≠ [] := by
  have hu : (parts.any fun q => q.part == .create && q.converted) = false := by
    rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq] at hc
    rw [h q hq hc.1] at hc
    cases hc.2
  have hw : viewUnchecked n parts = [viewNotChecked] := by simp [viewUnchecked, hv, hu]
  unfold assemble NodeReport.obstacles
  dsimp only
  rw [hw]
  by_cases ha : (artifactObstacles n ++ dependencyObstacles p n parts ++ parts.flatMap (·.obstacles)).isEmpty = true
  · left
    rw [ha]
    simp
  · right
    rw [Bool.not_eq_true] at ha
    rw [ha]
    refine ⟨by simp, fun he => ?_⟩
    rw [show (artifactObstacles n ++ dependencyObstacles p n parts ++ parts.flatMap (·.obstacles)) = [] by simpa using he] at ha
    cases ha

/-- 意味: ノード 1 つの診断。作成のクエリを先に診断し、増分クエリには、その出力の列を持つ、更新前の
テーブルを渡す。 -/
def diagnoseNode (p : Project) (pool : Pool) (done : Std.HashMap String NodeReport) (n : RawNode) :
    Progress NodeReport :=
  let step (acc : List Translate.Request × List PartReport) (x : Part × String) :=
    let self := (acc.2.find? (·.part == .create)).bind (·.columns)
    -- the update is looked at after the creation query
    if x.1 ≠ .create && !acc.1.isEmpty && self.isNone then acc
    else
      match diagnosePart p pool done n self x.1 x.2 with
      | .need rs => (acc.1 ++ rs, acc.2)
      | .done r => (acc.1, acc.2 ++ [r])
  let (requests, parts) := (partsOf n).foldl step ([], [])
  if requests.isEmpty then .done (assemble p n parts) else .need requests

/-! ## The rounds -/

/-- 意味: 診断の途中の状態。診断の終わったノードと、まだのノード（依存の順）。 -/
structure State where
  finished : List NodeReport := []
  done : Std.HashMap String NodeReport := ∅
  waiting : List RawNode

/-- 意味: まだのノードを依存の順にたどり、依存先の診断が済んでいて答えのそろったものを診断する。足りない
要求を集める。`blocked` は、まだ済んでいないノードの名前。 -/
def advance (p : Project) (pool : Pool) (blocked : Std.HashSet String) : List RawNode → State →
    List Translate.Request → State × List Translate.Request
  | [], s, rs => ({ s with waiting := s.waiting.reverse }, rs)
  | n :: rest, s, rs =>
    if n.declaredDeps.any blocked.contains then
      advance p pool (blocked.insert n.name) rest { s with waiting := n :: s.waiting } rs
    else
      match diagnoseNode p pool s.done n with
      | .need more => advance p pool (blocked.insert n.name) rest { s with waiting := n :: s.waiting } (rs ++ more)
      | .done r =>
        advance p pool blocked rest { s with finished := r :: s.finished, done := s.done.insert n.name r } rs

/-- 意味: 最初にまとめて求める要求: どのクエリについても、読むテーブルの名前。 -/
def firstRequests (p : Project) (nodes : List RawNode) : List Translate.Request :=
  nodes.flatMap fun n => (partsOf n).filterMap fun x =>
    match Translate.encodeRequest p.descriptors (requestId Translate.namesId x.1 n.name) .extractTableNames
        (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings x.2) with
    | .ok r => some r
    | .error _ => none

/-- One round: the requests that can be made now, or the reports of all nodes.

意味: 診断の 1 段。答え `pool` のもとで進められるだけ進める。足りない要求があればそれを、無ければ全ノードの
診断を返す。 -/
def round (p : Project) (pool : Pool) (s : State) : State × List Translate.Request :=
  advance p pool ∅ s.waiting { s with waiting := [] } []

/-- 題名: 診断の 1 段で、ノードが失われることは無い

A round loses no node: every node is finished or still waiting.

変数:
* `p`、`pool` — 診断の対象と、これまでの答え
* `blocked` — まだ済んでいないノードの名前
* `l` — まだ見ていないノード
* `s`、`rs` — それまでの状態と要求
* `x` — ノードの名前 -/
theorem advance_keeps (p : Project) (pool : Pool) (blocked : Std.HashSet String) (l : List RawNode) (s : State)
    (rs : List Translate.Request) (x : String)
    (h : x ∈ l.map (·.name) ∨ x ∈ s.waiting.map (·.name) ∨ x ∈ s.finished.map (·.name)) :
    x ∈ (advance p pool blocked l s rs).1.waiting.map (·.name) ∨
      x ∈ (advance p pool blocked l s rs).1.finished.map (·.name) := by
  induction l generalizing s rs blocked with
  | nil =>
    simp only [advance, List.map_reverse, List.mem_reverse]
    rcases h with h | h | h
    · cases h
    · exact Or.inl h
    · exact Or.inr h
  | cons n rest ih =>
    have name_done : ∀ r, diagnoseNode p pool s.done n = .done r → r.name = n.name := by
      intro r hr
      unfold diagnoseNode at hr
      simp only at hr
      split at hr
      · cases hr; rfl
      · cases hr
    unfold advance
    split
    · apply ih
      rcases h with h | h | h
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inl h
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · exact Or.inr (Or.inr h)
    · split
      · apply ih
        rcases h with h | h | h
        · rcases List.mem_cons.1 h with h | h
          · exact Or.inr (Or.inl (by simp [h]))
          · exact Or.inl h
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
        · exact Or.inr (Or.inr h)
      · rename_i r hr
        apply ih
        rcases h with h | h | h
        · rcases List.mem_cons.1 h with h | h
          · exact Or.inr (Or.inr (by simp [h, name_done r hr]))
          · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))

end Flowtract.Assess
