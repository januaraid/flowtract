import Flowtract.Assess.Attempt
import Flowtract.Assess.Walk
import Flowtract.Assess.Provisional
import Flowtract.Assess.Metadata
import Flowtract.Assess.Wanted
import Flowtract.Assess.Paused
import Flowtract.Assess.Reference

/-!
# Flowtract.Assess.Diagnosis — obstacles, classes and the diagnosis of nodes and targets

**What the classes mean.** `Class.inRange` says one thing only: the conversion of the product
delivers. It does not say that a requirement can be proved, nor that a verification will be
established. The three other classes can hold at once, and each comes from obstacles that are
listed; none hides another (`classesOf`).

**Node and target.** A node is in range if its own statement converts
(`Translate.understood`) and nothing else about it stands in the way. A target is in range
if no node of its dependency closure has an obstacle and `Translate.run` — run for this very
target — delivers its translation.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Content RawNode)
open Flowtract.Translate (M Stop StepInput Reply Response ContractDecl)

/-- 意味: 解析器の答え。要求の識別名で引く。 -/
abbrev Pool := Std.HashMap String Reply

/-- 意味: 番号 `k` から順に、名前 `id k` の答えが続く限り集めたもの。 -/
def answersFrom (pool : Pool) (id : Nat → String) : (fuel k : Nat) → List Response
  | 0, _ => []
  | fuel + 1, k =>
    match pool[id k]? with
    | some reply => ⟨id k, reply⟩ :: answersFrom pool id fuel (k + 1)
    | none => []

/-- 意味: ノード `n` が送るジョブの、構文木と文についての答え。 -/
def scriptAnswers (pool : Pool) (n : String) : List Response :=
  ["create", "incremental", "refresh"].flatMap fun path =>
    let jobs := answersFrom pool (Translate.parseId n path) pool.size 0
    jobs ++ (List.range jobs.length).flatMap fun j => answersFrom pool (Translate.statementId n path j) pool.size 0

/-- 意味: ノード `n` のスクリプトを、試す契約を加えて読んだ要求への答え。要求の名前は、初めの部分 `mark`（`Provisional.trialMark`）を除いたものにする。 -/
def trialAnswers (mark : String) (pool : Pool) (n : String) : List Response :=
  ["create", "incremental", "refresh"].flatMap fun path =>
    let named (id : Nat → String) : List Response :=
      ((List.range (answersFrom pool (mark ++ id ·) pool.size 0).length).zip (answersFrom pool (mark ++ id ·) pool.size 0)).map fun x => ⟨id x.1, x.2.reply⟩
    let jobs := named (Translate.parseId n path)
    jobs ++ (List.range jobs.length).flatMap fun j => named (Translate.statementId n path j)

/-- 意味: 閉包 `C` のノードについての要求への答えを、`pool` から集めたもの。 -/
def answersFor (pool : Pool) (C : List String) : List Response :=
  C.flatMap fun n =>
    ([Translate.namesId n, Translate.analyzeId n].filterMap fun id => (pool[id]?).map fun reply => ⟨id, reply⟩) ++ scriptAnswers pool n

/-! ## Classes -/

/-- 意味: 診断の区分。`inRange` は「現在の技術的な対応範囲内」、`additionalDefinition` は「外部契約などの
追加の定義が要る」、`unsupported` は「対応していない機能がある」、`defectiveInput` は「コンパイル結果の
その部分に欠陥がある」か「宣言した列が、操作の作る列と違う」（直すのは入力であって、対応範囲の問題ではない）、`undetermined` は「情報の不足や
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

/-- The words of the outputs for people; `Standing.text` and the texts around them are made from these. -/
def name : Class → String
  | .inRange => "within the range"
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
できない」。利用者や第三者が定義した関数、Flowtract が意味を与えておらず、契約を宣言できる名前の関数（`contractible`。`ML.PREDICT` など）、
契約の無いモデル、契約と違う呼び出しは、その意味を外部契約で与えられるので「追加の定義が要る」。それ以外は「対応していない機能」。解析器も公開の
一覧も知らない 1 語の名前も、ここに入る。

どの名前の契約を宣言できるかは、契約の宣言を受け付ける規則（`Translate.names`、`Translate.notCalls`、`Tree.hasMeaning`）で決める。診断は自分の一覧を持たない。 -/
def Feature.cls : Feature → Class
  | .matter m =>
    match m with
    | .nodeKind | .incrementalUpdate | .surroundingSql | .updateMethod | .artifact | .unknownType | .conversion
    | .declaration | .externalTableColumns | .spelling | .constantForm
    | .typeOperation | .outputColumn | .nesting | .size | .statement | .safeCall | .microbatch
    | .previousRead | .unorderedRead | .ownTableMade => .unsupported
    | .missingContract | .contractMismatch => .additionalDefinition
    | .missingSql | .duplicateNode | .undeclaredDependency | .nodeAndSource | .updateDeclaration
    | .dependencyCycle | .defectiveDependency | .wrongDeclaration | .ownTableAbsent => .defectiveInput
    | .missingSchema | .unknownTable | .upstreamColumns | .assumedColumns | .statedColumns | .missingCompileResult | .rejected
    | .dependencies | .ownTableUnsure | .metadataView | .contractList | .unusableInput | .notExamined | .toolFailure => .undetermined
  | .userFunction => .additionalDefinition
  | .function w =>
    if contractible w.text then .additionalDefinition else .unsupported
  | _ => .unsupported

theorem Feature.cls_ne_inRange (f : Feature) : f.cls ≠ .inRange := by
  unfold Feature.cls
  split
  · split <;> decide
  · decide
  · split <;> decide
  · decide

/-- The published names are in capitals. They are compared character by character (`Flowtract.Ask`, "Telling two texts apart"). -/
private theorem functionNames_upper : ∀ n ∈ functionNames, Feature.upper n = n := by
  have capital {l : List Char} (h : l.map Char.toUpper = l) : Feature.upper (String.ofList l) = String.ofList l := by rw [Feature.upper, String.toList_ofList, h]
  unfold functionNames
  repeat refine List.forall_mem_cons.2 ⟨capital rfl, ?_⟩
  exact List.forall_mem_nil _

/-- 題名: 公開されている名前の関数が「追加の定義が必要」に区分されるのは、その名前の契約を宣言できるときだけである

**The class never asks for a contract that would be refused for its name.**

変数:
* `w` — 関数の名前。例: `ML.PREDICT` -/
theorem Feature.additional_declarable (w : Word functionNames) (h : (Feature.function w).cls = .additionalDefinition) :
    (Translate.names w.text).isSome = true ∧ contractible w.text = true := by
  have hu : Feature.upper w.text = w.text := functionNames_upper _ w.text_mem
  have h' : (if contractible w.text then Class.additionalDefinition else Class.unsupported) = .additionalDefinition := h
  split at h'
  · rename_i hc
    refine ⟨?_, hc⟩
    simp only [contractible, hu, Bool.and_eq_true] at hc
    exact hc.1.2
  · cases h'

/-! ### Information that is missing -/

/-- 意味: 妨げが、誰かが渡せば済む情報の不足か。外部の入力テーブルのスキーマ、宣言の無いテーブルの宣言、dbt のコンパイル結果の
どれかが無いこと。上流の列が分からないことは含めない。列の分からないノードは同じ依存閉包にあり、そのノード自身の妨げが理由を述べる。 -/
def Feature.lacks : Feature → Bool
  | .matter .missingSchema | .matter .unknownTable | .matter .metadataView | .matter .missingCompileResult => true
  | _ => false

theorem Feature.lacks_undetermined {f : Feature} (h : f.lacks = true) : f.cls = .undetermined := by
  unfold Feature.lacks at h
  split at h
  · rfl
  · rfl
  · rfl
  · rfl
  · cases h

/-! ## Obstacles -/

/-- 意味: 分かったことの根拠。成果物の記載、解析器による解析の結果、SQL の字面だけ、知らない関数の型を仮定した解析、契約の無い関数の型に、プロジェクトの文の書いたものを使った解析、変換の結果、メタデータの列を使った解析。 -/
inductive Basis where
  | artifact
  | analysis
  | syntaxOnly
  | provisional
  | statedType
  | conversion
  | assumedColumns
  deriving DecidableEq, Repr

def Basis.word : Basis → String
  | .artifact => "artifact"
  | .analysis => "analysis"
  | .syntaxOnly => "syntaxOnly"
  | .provisional => "provisional"
  | .statedType => "statedType"
  | .conversion => "conversion"
  | .assumedColumns => "assumedColumns"

/-- What a basis establishes, and what it does not. -/
def Basis.text : Basis → String
  | .artifact => "stated in the compiled artifact"
  | .analysis => "from the analysis of the statement"
  | .syntaxOnly =>
    "from the words of the SQL text only: the statement was not analysed, types and implicit conversions are not known, and what was not found is not excluded"
  | .provisional =>
    "from an analysis in which a function the analyzer does not know was declared provisionally, with any arguments and an assumed result type: what depends on that type, the output columns among it, is not known, and what was not found is not excluded"
  | .statedType =>
    "from an analysis in which a function without an external contract was declared with the result type, or the columns, that the statement of the project that makes it writes (CREATE FUNCTION … RETURNS …), here or for a table of the project that is read: a contract has to state the same types. The calls were compared with the argument types of that statement; an argument written as ANY TYPE was not compared"
  | .conversion => "from the conversion into the formal model"
  | .assumedColumns =>
    "from an analysis in which the columns of another table of the project were taken from the given metadata, because its SQL does not show them yet: when that SQL can be analysed, the columns can turn out otherwise, and this obstacle with them"

/-- 意味: ノードのどのクエリか。作成のクエリ、増分クエリ、全件更新のクエリ。`statements` は、更新の文と、クエリの前後に実行する文。 -/
inductive Part where
  | create
  | incremental
  | fullRefresh
  | statements
  deriving DecidableEq, Repr

def Part.word : Part → String
  | .create => "create"
  | .incremental => "incremental"
  | .fullRefresh => "fullRefresh"
  | .statements => "statements"

/-- What an obstacle says of one function, by the name that was resolved and not by the words of its text.

意味: 妨げが、どの関数の、何についてのものか。`fn` は、関数の名前。

* `unknown` — 解析器が、この関数を知らないこと
* `safe` — この関数を `SAFE.` 付きで呼ぶこと
* `refused` — 読み取りか変換が、この関数の呼び出しを断ったこと -/
inductive About where
  | unknown (fn : String)
  | safe (fn : String)
  | refused (fn : String)
  deriving DecidableEq

/-- 意味: 断る理由が、1 つの関数についてのものなら、その関数。スクリプトの作った関数では、書かれたとおりの名前にする。 -/
def About.ofReason (e : GoogleSql.Tree.ReadRefusal) : Option About :=
  e.about?.map fun n => .refused ((Feature.after? (GoogleSql.Tree.scriptGroup ++ ":") n).getD n)

/-- One reason why something is not in range, or why this is not known.

意味: 妨げ 1 つ。何についてか（`feature`。区分はここから決まる）、どのクエリか（クエリについてのもので
なければ「なし」）、根拠、内容を述べた文、ほかの妨げの結果にすぎないなら、もとの妨げのあるノード（`roots`）、1 つの関数についてのものなら、その関数（`about`）。 -/
structure Obstacle where
  feature : Feature
  part : Option Part := none
  basis : Basis
  detail : String
  /-- The nodes with the obstacles that this one only follows from. Empty: it is an obstacle of its own. -/
  roots : List String := []
  /-- The function it is about, where it is about one. -/
  about : Option About := none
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
  else if f = "generic_argument_list" then Feature.ofArm "lambda"
  else match m == "ValueProto", f.splitOn "_value" with
    | true, [kind, ""] => Feature.ofType (Feature.upper kind)
    | _, _ =>
      -- a field without a name of its own in the vocabulary is named by the construct it belongs to
      match Feature.ofArm f with
      | .otherConstruct => Feature.ofMessage m
      | x => x

/-- The word a described type begins with. -/
private def kindWord (k : String) : String := String.ofList (k.toList.takeWhile fun c => c != '<' && c != ' ')

/-- 意味: 読み取りか変換が断った理由が、何についてのものか。 -/
def ofReason (D : GoogleSql.Tree.Decls) : GoogleSql.Tree.ReadRefusal → Feature
  | .field m f => ofField m f
  | .value m f _ _ => if m = "script" && f = "statement" then .matter .statement else if f = "effects of outside processing" then .matter .missingContract else ofField m f
  | .node _ arm =>
    match Feature.ofArm arm with
    | .otherConstruct => Feature.ofMessage arm
    | x => x
  | .exprType k | .noValueRead _ _ k => ofKind (kindWord k)
  | .function n _ => Walk.ofCalled D n
  -- a contract is there and does not help: the conversion takes no call with `SAFE.` under a contract
  | .call n form => if D.externs.any (·.name = n) && (form.splitOn "written with SAFE.").length > 1 then .matter .safeCall else Walk.ofCalled D n
  -- a contract with this name is there, and it is about another form of the function
  | .code n _ _ declared => if declared = .none then Walk.ofCalled D n else .matter .contractMismatch
  -- a function the script defines, whose body is read: what is refused is the form of the call, which no contract changes
  | .external form n => if form = "model" then .matter .missingContract else if n.startsWith (GoogleSql.Tree.scriptGroup ++ ":") then .matter .safeCall else Walk.ofCalled D n
  | .constant _ | .folded _ => .matter .constantForm
  | .spelled .. | .written .. => .matter .spelling
  | .types _ => .matter .typeOperation
  | .arguments .. | .ordered _ => .matter .contractMismatch
  | .tooLarge .. => .matter .size
  | .enforced _ => .matter .outputColumn
  | .inconsistent .. => .matter .toolFailure

/-- 意味: 断った理由が何についてのものか。シグネチャの選択肢についての理由は、その選択肢の名前では優先順位を付けられないので、文 `m` の
呼び出しのうち、その選択肢を持つ関数を挙げる。見つからなければ、選択肢の名前を挙げる。 -/
def featuresOfReason (D : GoogleSql.Tree.Decls) (m : Proto.Msg) (e : GoogleSql.Tree.ReadRefusal) : List Feature :=
  match ofReason D e, e with
  | .signatureOption w, .field t f | .signatureOption w, .value t f _ _ =>
    match Walk.calledWith D m t f with
    | [] => [.signatureOption w]
    | c :: cs => c :: cs
  | x, _ => [x]

theorem featuresOfReason_ne_nil (D : GoogleSql.Tree.Decls) (m : Proto.Msg) (e : GoogleSql.Tree.ReadRefusal) : featuresOfReason D m e ≠ [] := by
  unfold featuresOfReason
  repeat' split
  all_goals simp_all

/-- 意味: 解析器への要求を作れない理由による妨げ。利用者の宣言の誤りは「使えない入力」、解析器に渡せない宣言は「対応していない」。契約の宣言の誤りは、どれも契約の一覧そのものの誤りで、どのクエリも解析されないので、それだけの種類にする。
どのクエリにも同じ文が付くので、後で 1 つにまとめる（`shareLists`）。 -/
def ofAskRefusal (part : Part) (x : Translate.AskRefusal) : Obstacle :=
  let feature : Matter := match x with
    | .table (.unknownType ..) => .unknownType
    | _ => .unusableInput
  match x with
  | .contract _ =>
      ⟨.matter .contractList, some part, .conversion, x.describe ++ ". The list of the contracts is used for every query, so no query of the project is analysed before this is corrected", [], none⟩
  | _ => ⟨.matter feature, some part, .conversion, x.describe, [], none⟩

/-- 意味: 変換が変換を渡さずに終わったときの、妨げ。 -/
def ofStop (part : Option Part) : Stop → Obstacle
  | .need _ _ => ⟨.matter .toolFailure, part, .conversion, "the conversion asks for an analysis that was not made", [], none⟩
  | .refused a =>
    match a.outcome with
    | .unsupported _ => ⟨.matter .conversion, part, .conversion, "the reading of the artifact refuses the target", [], none⟩
    | _ => ⟨.matter .unusableInput, part, .conversion, "the reading of the artifact finds the input unusable", [], none⟩
  | .stopped o m =>
    match o with
    | .unsupported _ => ⟨.matter .conversion, part, .conversion, m, [], none⟩
    | .input _ => ⟨.matter .unusableInput, part, .conversion, m, [], none⟩
    | _ => ⟨.matter .toolFailure, part, .conversion, m, [], none⟩

/-! ## The project under diagnosis -/

/-- What is fixed during a diagnosis.

意味: 診断のあいだ変わらないもの。読み取った内容、名前で引く表、依存の順、記述子集合、入力テーブルの
列（宣言とメタデータ）、外部の処理の契約、ノードのテーブルについてのメタデータ（上流の列が SQL から
分からないときに使う）、参照を解決するための依存グラフ。 -/
structure Project where
  content : Content
  look : String → Option RawNode
  order : List String
  descriptors : Proto.Descriptors
  schemas : Std.HashMap String Schema.Table
  /-- The declared tables at an earlier point in time (`GoogleSql.Tree.Past`). -/
  versions : List Schema.Table
  contracts : List ContractDecl
  nodeMetadata : Std.HashMap String Schema.Table
  graph : Dependency.Graph
  /-- The declared order, for reads that no dependency declares. -/
  sights : Adapter.Order
  /-- The SQL of every element of the artifact. -/
  writers : List Adapter.Writer
  /-- 意味: ノードの名前から、その SQL が名前を挙げる、依存先に宣言されていないノード。診断の順を決めるためだけに使う。 -/
  mentions : Std.HashMap String (List String) := ∅
  /-- 意味: 1 つの対象の変換に要る答えを集めるだけの実行か（`Assess.Collect`）。診断の報告は作らない。 -/
  collecting : Bool := false
  /-- 意味: `VECTOR_SEARCH` の名前を書いているノード。プロジェクトがこの関数の契約を述べていれば、空。答えの中の呼び出しの形（`Translate.Searched`）は、これらのノードが
  あるときだけ調べる。 -/
  searching : Std.HashSet String := ∅
  /-- 意味: プロジェクトの作り手のすべて（`Adapter.makers`）。ノードでないフックも入る。変換が契約と比べるものと同じである。 -/
  makers : List Adapter.Maker := []
  /-- 意味: dbt がどのモデルよりも先に動かすフックが作る関数のうち、変換が受け付けるもの（`Translate.hookFunctions`）。 -/
  hooked : List Translate.HookFunction := []
  /-- 意味: ノードが、どのノードを待つか。 -/
  waits : Adapter.Waits := Adapter.waitsOf []
  /-- 意味: プロジェクト全体のフックの名前。どのノードも、フックを待てない。 -/
  turns : List String := []

/-- 意味: 関数 `fn` を作るか、変えるか、消しうる要素で、ノード `n` の依存閉包の外のものの名前。受け付けるフックは除く。変換は、これがあれば契約を断る（`Translate.elsewhereFault?`）。 -/
def Project.outside? (p : Project) (n : RawNode) (fn : String) : Option String :=
  match p.makers.filter fun x => x.makes (.answered fn) && x.entry.name != n.origin && !Translate.accepted p.hooked x.entry (.answered fn) with
  | [] => none
  | ms => let before := p.waits.before n.declaredDeps; (ms.find? fun x => !before.contains x.entry.name).map (·.entry.name)

/-- 意味: ノード `n` の部分 `part` より前に、ある種類の実行で送る文字列。問い合わせの後の文は、入らない。文の全体の部分では、その種類の実行で送るすべて。 -/
def sentBefore (n : RawNode) (part : Part) (path : Adapter.RunPath) : List String :=
  if part == .statements then n.textsOn path else
    ((n.runs.on path).flatten.takeWhile fun x => !(x matches .main)).filterMap fun | .sql _ s => some s | _ => none

/-- 意味: 部分 `part` を送る実行の種類。 -/
def pathsOf : Part → List Adapter.RunPath
  | .create => [.create]
  | .incremental => [.incremental]
  | .fullRefresh => [.refresh]
  | _ => Adapter.RunPath.all

/-- **No contract is asked for where the conversion would refuse the next moment.** The conversion asks `Translate.makerFault?` when every node is read; a node that lacks a contract is not read yet, so the
two parts of it that need no answer of the analyzer are asked here, by the same definitions (`Adapter.provides`, `Adapter.isSettled`).

意味: ノード `n` の部分 `part` が呼ぶ関数 `fn` について、契約があっても変換が断ると、作る文の字面から分かる理由。先に終わる作り手が、どの種類の実行でも作るとは分からないか、ノード自身が作りうるのに、呼ぶ前の文が確かには作らないこと。無ければ「なし」。
関数の本体や、読むビューが、また使うものは、ここでは調べない。 -/
def Project.loose? (p : Project) (n : RawNode) (part : Part) (fn : String) : Option String :=
  let o : Adapter.Made := .answered fn
  let ms := p.makers.filter (·.makes o)
  ((ms.find? fun x => x.entry.name != n.origin && !Adapter.provides p.content.nodes x o).map fun x => Translate.looseMakerText o x.entry.name).or <|
    if ms.any (·.entry.name == n.origin) && !((pathsOf part).any fun path =>
        let l := Adapter.sentStatements (sentBefore n part path)
        if part == .statements then (List.range (l.length + 1)).any fun k => Adapter.isSettled o (l.take k) else Adapter.isSettled o l)
      then some (Translate.ownMakerText o) else none

/-- 意味: ノード `n` の部分 `part` が呼ぶ関数 `fn` に、契約を勧めない理由。作るものが依存閉包の外にあるか（`Project.outside?`）、使う前に確かに作られるとは分からないか（`Project.loose?`）。 -/
def Project.blocked? (p : Project) (n : RawNode) (part : Part) (fn : String) : Option String :=
  ((p.outside? n fn).map fun m => "the call " ++ Translate.elsewhereText fn m (p.turns.contains m)).or (p.loose? n part fn)

/-- 意味: ノード `n` が使うモデル `model` を、プロジェクトの別の要素が作りうるために、契約があっても変換が断る理由。先に終わると決まらないか、先に終わるがどの種類の実行でも作るとは分からないこと。
変換と同じ定義（`Adapter.isBefore`、`Adapter.provides`）で調べ、同じ文で述べる。無ければ「なし」。 -/
def Project.modelMade? (p : Project) (n : RawNode) (model : String) : Option String :=
  let o : Adapter.Made := .model model
  match p.makers.filter fun x => x.makes o && x.entry.name != n.origin with
  | [] => none
  | ms =>
    let links := Adapter.waitLinks p.content.nodes
    let before := links.from n.behind
    ((ms.find? fun x => !Adapter.isBefore before x).map fun x => Translate.lateMakerText o x.entry.name (Adapter.turnOf ((Adapter.NodeTurns.of p.content.nodes).at n) x.entry)).or <|
      (ms.find? fun x => !Adapter.provides p.content.nodes x o).map fun x => Translate.looseMakerText o x.entry.name

/-- 意味: これまでの答えの中の `VECTOR_SEARCH` の呼び出しの形 `made` から作った契約を、加えたもの。 -/
def Project.with (p : Project) (made : List Translate.Searched) : Project := { p with contracts := Translate.withSearches p.contracts made }

/-- 意味: 宣言された依存先のうち、表ではなく、契約が名前を挙げるモデルかルーチンであるもの（`Translate.Fixed.external` と
同じ決め方）。 -/
def Project.externalsOf (p : Project) (n : RawNode) : List String :=
  n.declaredDeps.eraseDups.filter fun d => Translate.isExternal p.contracts d && (p.look d).isNone && (p.schemas[d]?).isNone

/-- 意味: ノードの SQL の呼び出しが `MODEL` の後に挙げる名前（大文字）。 -/
def modelNames (n : RawNode) : List String :=
  ((n.compiledSql.toList ++ ((n.incremental.bind (·.query)).toList ++ (n.incremental.bind (·.refresh)).toList) ++ n.runs.sqls.map (·.2)).flatMap fun s =>
    Wanted.modelsIn (GoogleSql.Tree.tokensSeen s.toList)).eraseDups

/-- A model has no columns, so a schema is never what is missing. What is missing is a contract of the function that is called with it.

意味: 宣言された依存先のうち、ノードの SQL がモデルとして挙げるもので、契約もスキーマも無いもの。契約のあるものは `Project.externalsOf` に入る。 -/
def Project.modelsOf (p : Project) (n : RawNode) : List String :=
  match n.declaredDeps.eraseDups.filter fun d => (p.look d).isNone && (p.schemas[d]?).isNone && !Translate.isExternal p.contracts d with
  | [] => []
  | ds => let ms := modelNames n
    ds.filter fun d => ms.any (GoogleSql.mayName d)

/-- 意味: クエリの変換に見せるテーブル。クエリが読むテーブルと、その過去の版の宣言。解析器には、版を渡さない。 -/
def Project.visible (p : Project) (tables : List Schema.Table) : List Schema.Table :=
  tables ++ p.versions.filter fun v => tables.any (·.table = GoogleSql.Tree.current v.table)

/-- 意味: ノードのクエリ（どのクエリかと SQL）。テストのクエリは、テーブルを作らないので含めない。
Python のモデルのコードは、SQL ではないので含めない。全件
更新のクエリは、作成のクエリと同じなら含めない。操作には、クエリと呼べる部分が無い。その SQL は、文として調べる（`diagnoseStatements`）。 -/
def partsOf (n : RawNode) : List (Part × String) :=
  if NodeSort.of n.kind = .test || NodeSort.of n.kind = .pythonModel || n.kind == .operation then [] else
    (n.compiledSql.map (Part.create, ·)).toList ++
      ((n.incremental.bind (·.query)).map (Part.incremental, ·)).toList ++
      (((n.incremental.bind (·.refresh)).filter fun s => n.compiledSql ≠ some s).map (Part.fullRefresh, ·)).toList

/-- 意味: 契約が `cs` のとき、`VECTOR_SEARCH` の呼び出しの形を調べるノード（`Project.searching`）。 -/
def searchingNodes (cs : List ContractDecl) (nodes : List RawNode) : Std.HashSet String :=
  if cs.any (·.callee.fn = Translate.vectorSearch) then ∅
  else Lookup.setOf ((nodes.filter fun n => (n.runs.sqls.map (·.2) ++ (partsOf n).map (·.2)).any fun s =>
    Translate.callsFn Translate.vectorSearch [] (GoogleSql.Tree.tokensSeen s.toList)).map (·.name))

/-- 意味: 診断で SQL として調べるものを、変換と同じにしたノード。プログラムが作るテーブルでは、契約から書いた問い合わせ（`Translate.queryOf`）が
SQL の代わりになる。それを書けなければ、元のまま（調べる SQL は無い）。 -/
def asked (cs : List ContractDecl) (n : RawNode) : RawNode :=
  if n.external.isSome then
    match Translate.queryOf cs n with
    | .ok sql => { n with compiledSql := some sql }
    | .error _ => n
  else n

/-- 意味: 要求の識別名。作成のクエリでは、`translate` の要求と同じ名前にする（同じ答えを変換にも使う）。 -/
def requestId (base : String → String) (part : Part) (node : String) : String :=
  match part with
  | .create => base node
  | p => p.word ++ "/" ++ base node

/-- 意味: クエリ 1 つ（か、クエリの前後の文と更新の文の全体。`Part.statements`）の診断。使っているもの、その根拠、読むテーブル、妨げ、変換できたか、出力の列、使っているもののうち、外部契約が意味を与えるもの。 -/
structure PartReport where
  part : Part
  used : List Feature
  basis : Basis
  reads : List String
  obstacles : List Obstacle
  converted : Bool
  columns : Option Schema.Table
  /-- What the query calls and an external contract gives the meaning of. -/
  underContract : List Feature := []
  /-- What is known of the calls an external contract could give the meaning of. -/
  wanted : List Wanted := []
  /-- The texts to begin the contracts of temporary JavaScript functions with. -/
  codes : List String := []
  /-- The calls of functions the analyzer does not know, as far as a provisional analysis shows them. -/
  calls : List Provisional.Call := []
  /-- The node is an operation whose table is there before the run and keeps its content (`Translate.keptStep`). -/
  keeps : Bool := false
  /-- The tables the statements leave to later nodes beside the table of the node (`Stage.others`). -/
  makes : List String := []
  /-- Those tables with the columns the statements give them (`Translate.leftTables`). -/
  leaves : List Schema.Table := []

/-- 意味: ノード 1 つの診断。 -/
structure NodeReport where
  name : String
  sort : NodeSort
  /-- The kind as the reading names it. -/
  kind : String
  deps : List String
  /-- The declared dependencies no query of the node reads: they order the execution. -/
  unread : List String := []
  /-- The tables that statements around the query write and that no query reads. -/
  beside : List String := []
  /-- The declared dependencies the SQL names as a model, without a contract. -/
  models : List String := []
  parts : List PartReport
  /-- Obstacles that belong to no single query. -/
  own : List Obstacle
  /-- The table its readers are analysed against. -/
  table : Option Schema.Table
  /-- What the given metadata state for this table. -/
  given : Option Schema.Table := none
  /-- The columns are not derived from the SQL alone: `table` is what the metadata state, or was found by reading a table with such columns, its own one. -/
  fromMetadata : Bool := false
  /-- The queries were given to the analyzer; not so for a node with a defect. -/
  examined : Bool := false
  /-- The tables of the project this node was examined with before their own nodes, with the columns the metadata state (`tooEarly`). -/
  early : List String := []
  /-- The columns rest on the metadata, directly or through a table that was read (`assumeAll`). -/
  rests : Bool := false
  /-- The columns rest on the types that statements of the project write for functions without a contract, in the query of the node or through a table that was read (`leaning`). -/
  leans : Bool := false
  /-- The declared inputs as they are after the node, where an operation up to and including it makes them (`leftAfter`). -/
  left : List Schema.Table := []

/-- 意味: ノードのクエリが読むテーブルがすべて分かっているか。解析器がテーブルの名前を挙げられなかった
クエリがあれば偽。 -/
def listed (parts : List PartReport) : Bool :=
  !parts.isEmpty && parts.all fun q => !(q.basis == .syntaxOnly && q.reads.isEmpty)

/-- 意味: ノードが読むテーブル。クエリから分からなければ、宣言された依存先のうち、モデルでないもののすべて。 -/
def NodeReport.reads (r : NodeReport) : List String :=
  if listed r.parts then r.parts.flatMap (·.reads) else r.deps.filter (!r.models.contains ·)

/-- 意味: 変換が列を求めるテーブル。クエリが読むもの、読まれずに依存先に宣言されたもの、前後の文だけが書くもの。 -/
def NodeReport.needsColumns (r : NodeReport) : List String := r.reads ++ r.unread ++ r.beside

/-- **The statements around a view are told as part of the view.** The node that holds them is Flowtract's own (`Adapter.RawNode.apart`).

意味: ビューの診断に、その前後の文だけのノードの診断 `ss` を加えたもの。 -/
def NodeReport.withSent (r : NodeReport) (ss : List NodeReport) : NodeReport :=
  if ss.isEmpty then r else
  { r with
    examined := r.examined && ss.all (·.examined)
    deps := r.deps.filter fun d => !ss.any (·.name == d)
    unread := r.unread.filter fun d => !ss.any fun s => s.reads.contains d
    beside := r.beside ++ ss.flatMap (·.beside)
    early := r.early ++ ss.flatMap (·.early)
    own := r.own ++ ss.flatMap (·.own)
    parts := r.parts ++ ss.flatMap fun s => s.parts.filter fun q => q.part == .statements || !q.obstacles.isEmpty }

def NodeReport.obstacles (r : NodeReport) : List Obstacle := r.own ++ r.parts.flatMap (·.obstacles)

theorem withSent_obstacles {r : NodeReport} {ss : List NodeReport} {o : Obstacle} (h : o ∈ r.obstacles ∨ ∃ s ∈ ss, o ∈ s.obstacles) : o ∈ (r.withSent ss).obstacles := by
  unfold NodeReport.withSent
  split
  · rename_i he
    rcases h with h | ⟨s, hs, -⟩
    · exact h
    · rw [List.isEmpty_iff.1 he] at hs; cases hs
  · simp only [NodeReport.obstacles, List.mem_append, List.mem_flatMap] at h ⊢
    rcases h with (h | ⟨q, hq, ho⟩) | ⟨s, hs, h | ⟨q, hq, ho⟩⟩
    · exact .inl (.inl h)
    · exact .inr ⟨q, .inl hq, ho⟩
    · exact .inl (.inr ⟨s, hs, h⟩)
    · refine .inr ⟨q, .inr ⟨s, hs, List.mem_filter.2 ⟨hq, ?_⟩⟩, ho⟩
      cases e : q.obstacles with
      | nil => rw [e] at ho; cases ho
      | cons _ _ => simp

theorem withSent_from {r : NodeReport} {ss : List NodeReport} {o : Obstacle} (h : o ∈ (r.withSent ss).obstacles) : o ∈ r.obstacles ∨ ∃ s ∈ ss, o ∈ s.obstacles := by
  unfold NodeReport.withSent at h
  split at h
  · exact .inl h
  · simp only [NodeReport.obstacles, List.mem_append, List.mem_flatMap] at h ⊢
    rcases h with (h | ⟨s, hs, h⟩) | ⟨q, hq | ⟨s, hs, hq⟩, ho⟩
    · exact .inl (.inl h)
    · exact .inr ⟨s, hs, .inl h⟩
    · exact .inl (.inr ⟨q, hq, ho⟩)
    · exact .inr ⟨s, hs, .inr ⟨q, (List.mem_filter.1 hq).1, ho⟩⟩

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

def NodeReport.used (r : NodeReport) : List Feature := (r.parts.flatMap (·.used)).eraseDups

def NodeReport.underContract (r : NodeReport) : List Feature := (r.parts.flatMap (·.underContract)).eraseDups

/-! ## One query -/

/-- 意味: 要求への答えを、`translate` と同じ規則（`Translate.answerOf`）で読む。 -/
def answer (p : Project) (pool : Pool) (node id : String) (entry : GoogleSql.Analyzer.Entry) (say : String → String := fun s => s) :
    M (Option (Proto.Msg × ByteArray)) :=
  match pool[id]? with
  | none => .ok none
  | some reply => Translate.answerOf p.descriptors [⟨id, reply⟩] node ⟨id, entry, ByteArray.empty⟩ say

/-- Whether the product has no rule for a feature that was found in the words of a query. The
answer comes from the rules themselves: a scan and an expression of that kind are given to
the rules of the reader, a function is looked up in the tables of the functions with a meaning.

意味: 字面から見つけたものに、変換の規則が無いか。構文は、その種類の走査と式を読み取りの規則に当てて
確かめ、関数と演算子は、意味を定めている関数の表を引く（`EXTRACT` のように、解析器が演算子として述べるものも
ある）。型の変換（`cast`）は、解析器が取り除くことがあるので、無いとは言わない。型と、解析器の木に現れない
書き方についても言わない。疑似列も、宣言にあれば読めるので、無いとは言わない。`ARRAY(SELECT …)` や `GROUPING` のように、関数の呼び出しに見えて構文で
あるもの（`Translate.notCalls`）についても言わない。

`cast` と疑似列（`pseudo_column`）の扱いは、規則から導けないので、ここに手で書いている。効くのは、解析できなかったクエリの、字面だけに基づく妨げの
一覧だけである。 -/
def withoutRule (f : Feature) : Bool :=
  let names := GoogleSql.Tree.lazyNames ++ GoogleSql.Tree.sqlNames
  match f with
  | .construct w =>
    let (e, s) := GoogleSql.Tree.rules (GoogleSql.Tree.Decls.env (Translate.treeDecls [] [])) 1
    let unruled (r : GoogleSql.Tree.V Unit) (arm : String) : Bool :=
      r.reasons.any fun | .node _ a => a == arm | _ => false
    let refused (arm : String) : Bool :=
      let m (type : String) : Proto.Msg := .mk type [(arm, [.msg (.mk "" [])])]
      unruled ((s.parse (m "googlesql.AnyResolvedScanProto")).map fun _ => ()) arm &&
        unruled ((e.parse (m "googlesql.AnyResolvedExprProto")).map fun _ => ()) arm
    w.text != "cast" && w.text != "pseudo_column" && constructNames.contains w.text &&
      ["_node", "_base_node"].all fun x => refused ("resolved_" ++ w.text ++ x)
  | .function w => !(Translate.notCalls.contains (Feature.upper w.text) || GoogleSql.Tree.hasMeaning (Translate.ownAnswered w.text) ||
      names.any fun n => Feature.ofAnalyzerFunction n == f || n == "GoogleSQL:$" ++ w.text.toLower)
  | .operator _ | .otherFunction | .unknownFunction => !names.any fun n => Feature.ofAnalyzerFunction n == f
  | _ => false

/-- 意味: 契約でしか意味を与えられない関数の前に `SAFE.` を書いた呼び出しによる妨げ。変換は、契約のある関数を `SAFE.` 付きで呼ぶ文を断るので、
契約を書いても範囲に入らない。契約を書く前に言うために、字面から見つける。 -/
def safeObstacles (part : Part) (sql : String) : List Obstacle :=
  let ts := GoogleSql.Tree.tokensSeen sql.toList
  (Wanted.safeNames [] ts).eraseDups.map fun n => ⟨.matter .safeCall, some part, .syntaxOnly,
    "SAFE. stands before " ++ Wanted.writtenIn sql.toList n ++ ", a function whose meaning only an external contract can give; Flowtract takes no call with SAFE. under a contract, so a contract does not help here: call the function without SAFE.", [], some (.safe (Wanted.writtenIn sql.toList n))⟩

/-- 意味: 契約の無い呼び出しの説明に加える、モデルの名前。 -/
def withModels (ms : List String) : String :=
  if ms.isEmpty then "" else "; it is called with the model " ++ ", ".intercalate ms ++ ", and the contract has to name the function and the model"

/-- 意味: 妨げ `o` が、`u` と同じ関数の同じことについてのもので（どちらも関数についてのものでなくてもよい）、その説明が、`u` の説明で始まること。解析器の述べたことなどを後に書き足しても、同じことを述べている。 -/
def Obstacle.tells (o u : Obstacle) : Bool := o.about == u.about && u.detail.toList.isPrefixOf o.detail.toList

/-- 意味: 契約が無いことによる妨げに、字面から分かる呼び出し `wanted` のうち、その関数のものならモデルの名前を、そのモデルのものなら関数の名前を書き足したもの。 -/
def namedCall (wanted : List Wanted) (o : Obstacle) : Obstacle :=
  if o.cls != .additionalDefinition then o else
  if o.feature == .matter .missingContract then
    match (wanted.filter fun w => w.models.any fun m => ((Feature.upper o.detail).splitOn (Feature.upper m)).length > 1).map (·.function) with
    | [] => o
    | fs => { o with detail := o.detail ++ "; it is given to " ++ ", ".intercalate fs.eraseDups }
  else { o with detail := o.detail ++ withModels ((wanted.filter fun w => Feature.ofSqlFunction w.function == o.feature).flatMap (·.models)).eraseDups }

/-- 意味: 解析器が列の名前を知らないと述べて断った文 `sql` に、結果の列を契約が決める呼び出しがあれば、その契約と列を挙げて書き足したもの。知られていない名前がその列のことだとは決めない。 -/
def besideContract (cs : List ContractDecl) (sql : String) (o : Obstacle) : Obstacle :=
  if o.feature != .matter .rejected || !["Unrecognized name: ", " not found inside ", "Column "].any fun w => (o.detail.splitOn w).length > 1 then o else
  match cs.filter fun c => Translate.mentions sql c && !(Translate.outOf c.form).isEmpty with
  | [] => o
  | used => { o with detail := o.detail ++ ". If this name is meant to be a column of the result of an external function, compare it with the contract, which alone says what the columns are: " ++
      "; ".intercalate (used.map fun c => c.callee.fn ++ (match c.callee.model with | some m => " with the model " ++ m | none => "") ++ " gives " ++ ", ".intercalate ((Translate.outOf c.form).map (·.1))) ++
      ". Options written in the call can change the columns" }

/-- 意味: 解析できなかったクエリの診断。字面から分かることと、解析できない理由 `why`。字面に、意味を
外から与える必要のある関数か、変換の規則の無い構文・関数があれば、それも妨げとして挙げる。契約 `cs` のある関数は
挙げない。ノードの文が自分で作る関数 `made` も挙げない。 -/
def unanalysed (made : List String) (cs : List ContractDecl) (part : Part) (sql : String) (reads : List String) (why : List Obstacle) : PartReport :=
  let used := Tokens.features sql made
  let declared := cs.map fun c => Feature.ofSqlFunction c.callee.fn
  let wanted := Wanted.ofWords (cs.map (·.callee.fn) ++ made) sql
  let seen := (used.filter fun f => !why.any (·.feature == f) && !declared.contains f).filterMap fun f =>
    let found (detail : String) : Option Obstacle := some ⟨f, some part, .syntaxOnly, detail, [], none⟩
    if f.cls == .additionalDefinition then
      found ("a function whose meaning has to be given from outside, by an external contract" ++
        withModels ((wanted.filter fun w => Feature.ofSqlFunction w.function == f).flatMap (·.models)).eraseDups)
    else if withoutRule f then found "in the words of the SQL; no rule exists for it"
    else none
  { part, used, basis := .syntaxOnly, reads, obstacles := why.map (namedCall wanted ∘ besideContract cs sql) ++ safeObstacles part sql ++ seen, converted := false, columns := none, wanted }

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

/-- 意味: Dataform と dbt が、更新の文で、表に付ける別名（`Adapter.DataformUpdate.statements`、`Adapter.DbtUpdate.jobs`）。 -/
def toolAliases : List String := ["DBT_INTERNAL_SOURCE", "DBT_INTERNAL_DEST", "DATAFORM_SOURCE", "DATAFORM_DEST"]

/-- 意味: 関数の名前 `path` の先頭が、ツールが付けた別名であるときの、その別名。更新のキーが式のとき、ツールはその前に別名を書くので、
式の中の関数が、別名の付いた名前になる。そのような関数は無く、契約でも与えられない。

例: キー `CONCAT(a, b)` から、`DBT_INTERNAL_SOURCE.CONCAT(a, b)`。 -/
def aliasOf? : List String → Option String
  | a :: _ :: _ => if toolAliases.contains (Feature.upper a) then some a else none
  | _ => none

/-- 意味: 契約から宣言した関数に、この引数の呼び出しに合うものが無い、という解析器のメッセージか。宣言した関数は、`組:名前` の形で名指しされる
（GoogleSQL の関数には組の名前が付かない）。 -/
def unmatched (message : String) : Bool :=
  match message.splitOn "No matching signature for " with
  | _ :: rest :: _ => ((rest.splitOn "\n").headD "").toList.contains ':'
  | _ => false

/-- 意味: 解析器が知らない関数による妨げの、関数の名前の後の言葉。 -/
def notKnownText : String := " is not known to the analyzer"

/-- 意味: 解析器が知らない関数による妨げ。`path` は名前の部分の並び。名前の先頭がツールの別名なら、更新の宣言の誤り。 -/
def ofUnknown (part : Part) (path : List String) : Obstacle :=
  match aliasOf? path with
  | some a => ⟨.matter .updateDeclaration, some part, .analysis,
      "the key of the incremental update is an expression; the tool writes the alias " ++ a ++ " before it, so that the statement calls a function " ++
        ".".intercalate path ++ ", which does not exist. Make the expression a column of the query and name that column as the key", [], none⟩
  | none =>
  let name := ".".intercalate path
  ⟨Feature.ofSqlFunction name, some part, .analysis,
    "the function " ++ name ++ notKnownText ++
      ": a function defined outside, or a built-in function this version does not support", [], some (.unknown name)⟩

/-- 意味: 解析器の述べた文の前に書く言葉。 -/
def saysText : String := ". The analyzer says: "

/-- 意味: 解析器が文を断ったことによる妨げであること。知らない関数やモデルのために断られたときは、その名前の妨げになっている。 -/
def Obstacle.refusal (o : Obstacle) : Bool := o.feature == .matter .rejected || (o.detail.splitOn saysText).length > 1

/-- One refusal of the analyzer is one obstacle.

意味: 解析器の拒否・失敗による妨げ。拒否は「解析器が文を拒否した」とし、対応していない機能だとは
決めつけない（SQL の誤り、宣言した列の誤り、この解析器が知らない機能のどれかである）。解析器が、関数かモデルが
見つからないと言っているときは、代わりにその関数かモデルの妨げとし、解析器の文を書き添える（外で定義された関数か、対応していない
組み込みの関数かは、名前から分かる範囲で分ける）。外部の表関数に渡す表の列の名前が断られたとき（`Translate.refusedColumns`）は、
対応の限界であって、SQL の誤りではない。文が深すぎて読めないときも同じである。 -/
def ofAnswerStop (part : Part) : Stop → List Obstacle
  | .stopped (.unsupported (.artifact l)) m =>
    if l.any fun x => (Translate.statementKind? x.2.2).isSome then [⟨.matter .statement, some part, .analysis, m, [], none⟩]
    else if l.any fun x => x.2.1 == Translate.nestingFeature then [⟨.matter .nesting, some part, .analysis, m, [], none⟩]
    else if l.any fun x => x.2.1 == Translate.unprintableFeature then [⟨.matter .typeOperation, some part, .analysis, m, [], none⟩]
    else if l.any fun x => Translate.refusedColumns x.2.2 then [⟨.matter .externalTableColumns, some part, .analysis, m, [], none⟩]
    else
      let named := (match notFound? m with
        | some name => [ofUnknown part (Provisional.pathOf name)]
        | none => []) ++
        ((l.filterMap fun x => Feature.after? "Model not found: " x.2.2).map fun rest => ⟨.matter .missingContract, some part, .analysis,
          "the model " ++ String.ofList ((rest.toList.takeWhile fun c => c != ' ' && c != ';').filter (· != '`')) ++
            " is not known: a call that uses a model needs an external contract of the function with this model", [], none⟩) ++
        if unmatched m then [⟨.matter .contractMismatch, some part, .analysis,
          "the function has an external contract, but none for a call with these arguments: a contract of its own is needed for each set of arguments", [], none⟩]
        else []
      if named.isEmpty then [⟨.matter .rejected, some part, .analysis, m, [], none⟩]
      else named.map fun o => { o with detail := o.detail ++ saysText ++ "; ".intercalate (l.map (·.2.2)) }
  | s => [ofStop (some part) s]

/-- **A contract does not help where a call does not fit the statement that makes the function**, because it has to state the types of that statement (`Translate.TypesStated`).

意味: 妨げ `o` が、作る文の書いた型で宣言した関数 `fns` のどれかの呼び出しが、その型に合わないというものなら、そのことを述べ直したもの。契約が足りないのではなく、SQL の文が断られたことにする。ほかの妨げは、そのまま。 -/
def misfitting (fns : List String) (o : Obstacle) : Obstacle :=
  if o.feature != .matter .contractMismatch then o else
  match o.detail.splitOn saysText with
  | _ :: said :: rest =>
    let said := "".intercalate ((saysText.intercalate (said :: rest)).splitOn "ROUTINE:")
    match fns.find? fun f => 1 < ((Feature.upper said).splitOn (Feature.upper f)).length with
    | some f => { o with feature := .matter .rejected, about := none
                         detail := "a call of the function " ++ f ++ " does not fit the arguments that the statement that makes the function writes. An external contract has to state the same types, so that a contract does not help here: correct the call or that statement" ++ saysText ++ said }
    | none => o
  | _ => o

/-- 意味: 断る理由 `reasons` による妨げに、解析された文 `m` の、SAFE の付いた呼び出し、出力の列、調べられなかった部分についてのものを加えたもの。 -/
abbrev refusedFor (D : GoogleSql.Tree.Decls) (part : Part) (basis : Basis) (sql : String) (whole m : Proto.Msg) (reasons : List GoogleSql.Tree.ReadRefusal) : List Obstacle :=
  let found := reasons.flatMap fun e => (featuresOfReason D m e).map fun f => (⟨f, some part, basis, e.describe, [], About.ofReason e⟩ : Obstacle)
  found ++ (if found.any (·.feature == .matter .safeCall) then [] else safeObstacles part sql) ++
    (Walk.outputFaults D sql m ++ (GoogleSql.Tree.dbtReasons sql whole).map (·.describe)).map (fun t => ⟨.matter .outputColumn, some part, basis, t, [], none⟩) ++
    if Walk.unexamined D sql m then [⟨.matter .notExamined, some part, basis,
      "the statement could not be examined as a whole, only those expressions and subqueries in it that can be read on their own; other obstacles in it are not known", [], none⟩]
    else []

/-- 意味: 解析された文の、読み取りか変換が断る理由による妨げ。理由は `Walk.reasons` と `Walk.outputFaults` と `Tree.dbtReasons` のすべてで、ここで加える
判断は無い。文の全体を調べられなかったときは、それも妨げとする。 -/
def refused (D : GoogleSql.Tree.Decls) (part : Part) (basis : Basis) (sql : String) (whole : Proto.Msg) : List Obstacle :=
  let m := GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery whole)
  refusedFor D part basis sql whole m (Walk.reasons D sql m)

/-- 意味: `refused` のうち、ほかの妨げがもう述べている理由（`known`）によるものを除いたもの。 -/
def refusedBut (known : GoogleSql.Tree.ReadRefusal → Bool) (D : GoogleSql.Tree.Decls) (part : Part) (basis : Basis) (sql : String) (whole : Proto.Msg) : List Obstacle :=
  let m := GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery whole)
  refusedFor D part basis sql whole m ((Walk.reasons D sql m).filter (!known ·))

/-- 意味: 解析された文 1 つの診断。読み取りと変換は `translate` のもの（`Translate.understood`）そのものである。 -/
def analysed (D : GoogleSql.Tree.Decls) (part : Part) (node sql : String) (reads : List String)
    (m : Proto.Msg) : PartReport :=
  let body := GoogleSql.Tree.createdQuery m
  let used := Walk.features D body
  match Translate.understood D node sql m with
  | .ok (_, cols, q) =>
    { part, used, basis := .analysis, reads, converted := true
      obstacles := if q.tables.all fun n => reads.contains (GoogleSql.Tree.current n) then [] else [⟨.matter .toolFailure, some part, .conversion,
          "the converted query reads a table the analyzer did not list for the statement", [], none⟩]
      columns := some (Translate.outputTable node cols)
      underContract := Walk.underContract D body, wanted := Wanted.ofAnswer D body }
  | .error stop =>
    let found := refused D part .analysis sql m
    { part, used, basis := .analysis, reads, converted := false
      obstacles := if found.isEmpty then [ofStop (some part) stop] else found
      columns := (Walk.outputColumns? body).map fun cs => { table := node, columns := cs }
      underContract := Walk.underContract D body, wanted := Wanted.ofAnswer D body }

/-- 題名: 変換が文を断る理由は、どれも、診断の妨げの説明として現れる

**No reason of the conversion is hidden.** What `flowtract translate` states for this answer of the analyzer
stands, word for word, among the obstacles.

変数:
* `D` — 文から見えるテーブルと契約
* `part`、`node`、`sql`、`reads` — 診断するクエリと、読むテーブル
* `m` — 解析器の答えの木
* `l` — 変換が断るときに述べる理由（ノード、見出し、理由の文）
* `msg` — そのときの文 -/
theorem analysed_reasons {D : GoogleSql.Tree.Decls} {part : Part} {node sql : String} {reads : List String}
    {m : Proto.Msg} {l : List (String × String × String)} {msg : String}
    (h : Translate.understood D node sql m = .error (.stopped (.unsupported (.artifact l)) msg)) :
    ∀ x ∈ l, ∃ o ∈ (analysed D part node sql reads m).obstacles, o.detail = x.2.2 := by
  intro x hx
  have hr : ∃ o ∈ refused D part .analysis sql m, o.detail = x.2.2 := by
    rcases List.mem_append.1 (List.append_assoc .. ▸ Walk.understood_listed h x hx) with h1 | h1
    · obtain ⟨e, he, hd⟩ := List.mem_map.1 h1
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (featuresOfReason_ne_nil D (GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery m)) e)
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, List.mem_map_of_mem hf⟩))), hd⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h1)), rfl⟩
  obtain ⟨o, ho, hd⟩ := hr
  refine ⟨o, ?_, hd⟩
  unfold analysed
  rw [h]
  have hne : (refused D part .analysis sql m).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨o, ho⟩
  simp only [hne]
  exact ho

/-- 題名: 全体を調べられなかった文は、「判定できない」にも区分される

A statement that was not examined as a whole is never silent: the class "cannot be determined" is shown.

変数:
* `D` — 文から見えるテーブルと契約
* `part`、`node`、`sql`、`reads` — 診断するクエリと、読むテーブル
* `m` — 解析器の答えの木
* `stop` — 変換が渡されない理由 -/
theorem unexamined_undetermined (D : GoogleSql.Tree.Decls) (part : Part) (node sql : String) (reads : List String)
    (m : Proto.Msg) (stop : Stop)
    (h : Translate.understood D node sql m = .error stop) (hu : Walk.unexamined D sql (GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery m)) = true) :
    .undetermined ∈ classesOf false (analysed D part node sql reads m).obstacles := by
  have hm : ∃ o ∈ refused D part .analysis sql m, o.cls = .undetermined := by
    unfold refused refusedFor
    dsimp only
    rw [hu]
    exact ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩
  obtain ⟨o, ho, hc⟩ := hm
  rw [← hc]
  refine obstacle_class_listed _ _ o ?_
  unfold analysed
  rw [h]
  have hne : (refused D part .analysis sql m).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨o, ho⟩
  simp only [hne]
  exact ho

/-- 意味: 解析器が、関数を知らないと述べて文を断ったときの、表関数として探したかと、その関数の名前の部分の並び。
ツールの別名が付いた名前（`aliasOf?`）では「なし」。 -/
def unknownFunction? : Stop → Option (Bool × List String)
  | .stopped (.unsupported _) m =>
    (((notFound? m).map Provisional.pathOf).filter fun p => (aliasOf? p).isNone).map (decide (1 < (m.splitOn "able-valued function not found: ").length), ·)
  | _ => none

/-- 意味: ノード `n` の部分 `part` が呼ぶ関数 `fn` について、プロジェクトの作り手の文が書いたこと（`Provisional.agreed`）。作り手が無いか、契約があっても変換が断る呼び出しなら「なし」。 -/
def Project.written? (p : Project) (n : RawNode) (part : Part) (fn : String) : Option (Bool × Bool × Translate.WrittenTypes) :=
  let makers := p.makers.filter (·.makes (.answered fn))
  if makers.isEmpty || (p.blocked? n part fn).isSome then none else
    Provisional.agreed fn ((makers.map (·.entry.name)).eraseDups.map fun e => (makers.filter (·.entry.name == e)).flatMap (·.entry.texts))

/-- Only what a contract could be written for: where the conversion would refuse a contract for this call (`Project.blocked?`), the statement is not used either.

意味: ノード `n` の部分 `part` を断った理由が、解析器の知らない関数なら、それを解析器に宣言する仕方（`Provisional.declare`）。プロジェクトの作り手の文が、結果の型を書いていれば、それを使う。1 つの要素が、成果物の要素としても、読んだノードとしても作り手に在るので、文は要素の名前ごとに集める（dbt の関数の文は、ノードの側だけに在る）。 -/
def Project.declare (p : Project) (n : RawNode) (part : Part) (s : Stop) : Option Provisional.Declared :=
  (unknownFunction? s).bind fun (table, path) => Provisional.declare (p.written? n part (".".intercalate path)) table path

/-- 意味: 知らない関数を宣言して解析できた文の診断。断られたことと知らない関数は、妨げのまま残る。
宣言した関数に契約が無いという理由（`Provisional.lacking`）は、もう述べたので、挙げない。それは、理由がどの関数についてのものかで決め、説明の文では決めない。仮定した型についての妨げも挙げない。
解析器の答えの食い違いは、仮の宣言によるものかもしれないので、道具の失敗ではなく、調べられなかったこととする。変換できたとは決して言わない。出力の列は、どの結果の型も関数を作る文の書いたものであるときだけ、下流に渡す。 -/
def lookedBehind (D : GoogleSql.Tree.Decls) (part : Part) (node sql : String) (reads : List String) (why : List Obstacle)
    (ds : List Provisional.Declared) (m : Proto.Msg) : PartReport :=
  let unknown := (ds.map (ofUnknown part ·.path)).filter fun o => !why.any (·.tells o)
  let stated := Provisional.allStated ds
  let basis : Basis := if stated then .statedType else .provisional
  let assumed := ds.filterMap fun d => match d.result with | .guess r => some (Feature.ofType r) | _ => none
  let tables := (ds.filter (·.result.isTable)).map fun d => d.path.getLastD ""
  let plain (o : Obstacle) : Obstacle :=
    let o := { o with detail := Provisional.plainText o.detail }
    if o.feature == .matter .toolFailure then { o with feature := .matter .notExamined } else o
  let start := why ++ unknown
  let body := GoogleSql.Tree.createdQuery m
  { part, basis, reads, converted := false, calls := Provisional.calls ds sql body
    columns := if stated then (Walk.outputColumns? body).map fun cs => { table := node, columns := cs } else none
    wanted := Wanted.ofAnswer D body stated ++ (Wanted.ofWords [] sql).filter fun w => tables.any fun t => (Feature.upper w.function).endsWith (Feature.upper t)
    used := ((Walk.features D body).filter (fun f => f != .userFunction && f != .unknownFunction && !assumed.contains f) ++
      ds.map fun d => Feature.ofSqlFunction (".".intercalate d.path)).eraseDups
    obstacles := start ++ ((refusedBut (Provisional.lacking (D.contracts.map (·.callee.fn)) ds) D part basis sql m).filter fun o => !assumed.contains o.feature).map plain }

theorem Obstacle.tells_self (o : Obstacle) : o.tells o = true := by simp [Obstacle.tells]

/-- 題名: 知らない関数を宣言して解析したクエリの診断には、その関数のどれについても、解析器が知らないという妨げが残り、変換できたとはされない

**Declaring a function for the diagnosis never removes the obstacle that its contract is missing**, whether its result type is a guess or written by the project.

変数:
* `D` — 文から見えるテーブルと契約
* `part`、`node`、`sql`、`reads` — 診断するクエリと、読むテーブル
* `why` — 元の拒否による妨げ
* `ds` — 宣言した関数
* `m` — 解析器の答えの木
* `d` — 宣言した関数の 1 つ -/
theorem behind_told (D : GoogleSql.Tree.Decls) (part : Part) (node sql : String) (reads : List String) (why : List Obstacle) (ds : List Provisional.Declared) (m : Proto.Msg)
    {d : Provisional.Declared} (hd : d ∈ ds) :
    (lookedBehind D part node sql reads why ds m).converted = false ∧ ∃ o ∈ (lookedBehind D part node sql reads why ds m).obstacles, o.tells (ofUnknown part d.path) = true := by
  refine ⟨rfl, ?_⟩
  unfold lookedBehind
  dsimp only
  by_cases h : why.any (·.tells (ofUnknown part d.path)) = true
  · obtain ⟨o, ho, ht⟩ := List.any_eq_true.1 h
    exact ⟨o, List.mem_append_left _ (List.mem_append_left _ ho), ht⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_map_of_mem hd, by simpa using h⟩)), Obstacle.tells_self _⟩

/-- What is known about a table a query reads. -/
inductive Known where
  | table (t : Schema.Table)
  /-- Without an obstacle where one that is told for the node as a whole explains it (`Project.reference`). -/
  | missing (o : Option Obstacle)

/-- 意味: 表 `name` を、自分のテーブルのほかに作る操作の名前。もう診断の済んだ操作の中から探す。 -/
def makerOf? (p : Project) (done : Std.HashMap String NodeReport) (name : String) : Option String :=
  p.order.find? fun n => (done[n]?).any fun r => r.parts.any (·.makes.contains name)

/-- 意味: `name` を作る操作 `n` があるときに、スキーマの不足の説明に加える文。 -/
def madeText : Option String → String
  | some n => ". The operation " ++ n ++ " of the project makes this table, so it need not exist yet: its columns can be declared from that statement"
  | none => ""

/-- 意味: 宣言された入力テーブルのうち、ノード `n` より前に終わる操作が作るもの。列は文の作るとおりで、期限は宣言のもの。変換でも、
後のノードは、宣言ではなくこれを見る（`Translate.tablesAfter`）。1 つのテーブルを書く操作は、閉包に 1 つしかない（`Translate.writeFault?`）。 -/
def leftBefore (done : Std.HashMap String NodeReport) (n : RawNode) : List Schema.Table :=
  n.declaredDeps.foldl (init := []) fun l d => match done[d]? with
    | some r => l ++ r.left.filter fun t => !l.any (·.table == t.table)
    | none => l

/-- 意味: 前の操作が作ったテーブル `before` に、ノードの文が作るテーブルを加えたもの。 -/
def leftAfter (p : Project) (before : List Schema.Table) (parts : List PartReport) : List Schema.Table :=
  let own := parts.flatMap (·.leaves)
  own.map (fun t => if t.expires = .anyRow then t else Translate.inherited (before ++ own.filterMap fun t => p.schemas[t.table]?) t) ++ before.filter fun t => !own.any (·.table == t.table)

/-- 意味: クエリが読むテーブルの列。入力テーブルは宣言かメタデータから、上流のノードはその診断から
（SQL から分からなければ、そのテーブルのメタデータから）。前の操作が作る入力テーブル（`left`。`leftBefore`）は、宣言があっても、文の作る列にする。宣言と違うことは、
作る操作の妨げとして言う（`wronglyDeclared`）。宣言が無ければ、作る操作があっても、足りないとする。変換には宣言が要る。 -/
def known (p : Project) (reader : String) (done : Std.HashMap String NodeReport) (left : List Schema.Table) (part : Part) (name : String) : Known :=
  match p.look name with
  | some m =>
    match done[name]? with
    | some r => match r.table with
      | some t => .table t
      | none => .missing (if m.kind == .other "assertion" then none else some ⟨.matter .upstreamColumns, some part, .analysis,
          "the columns of " ++ name ++ ", which this query reads, are not known, because that node could not be analysed", [name], none⟩)
    | none => match p.nodeMetadata[name]? with
      | some t => .table t
      | none => .missing (some ⟨.matter .upstreamColumns, some part, .analysis, "the columns of " ++ name ++
          ", which this query reads, were not known when the query was examined: this node does not wait for " ++ name ++ ", so that node is examined later", [reader], none⟩)
  | none =>
    match p.schemas[name]? with
    | some t => .table ((left.find? (·.table == name)).getD t)
    | none =>
      if p.content.sources.contains name then
        .missing (some ⟨.matter .missingSchema, some part, .artifact,
          "the schema of the external input table " ++ name ++
            " is not known: declare it in the Lean project (--project) or give metadata of the table (--metadata)" ++ madeText (makerOf? p done name), [], none⟩)
      else match p.nodeMetadata[name]? with
        | some t => .table t
        | none => .missing none

/-- What the diagnosis of one query needs or gives. -/
inductive Progress (α : Type) where
  | need (requests : List Translate.Request)
  | done (a : α)

/-- 意味: 解析器が知らない関数があるとき、それを宣言して（`declare`）もう一度解析を求め、文のほかの所に
ある妨げを調べる（`Provisional`）。`id` は元の要求の識別名、`why` は元の拒否。解析できなければ、字面から
分かることだけを答える。どの結果の型も関数を作る文の書いたものなら、そのときの拒否も妨げに挙げる。設定からテーブルを作る文ではなく、クエリ `sql` だけを調べる。設定の誤りが、クエリの妨げを隠さないためである。 -/
def lookBehind (made : List String) (p : Project) (declare : Stop → Option Provisional.Declared) (pool : Pool) (node : String) (tables : List Schema.Table) (part : Part)
    (sql : String) (reads : List String) (id : String) (why : List Obstacle) :
    (fuel : Nat) → List Provisional.Declared → Option (List Provisional.Declared) → Progress PartReport
  | fuel + 1, _, some ds =>
    let id' := id ++ "/provisional/" ++ toString fuel
    let giveUp := unanalysed made p.contracts part sql reads
      (why ++ (ds.map (ofUnknown part ·.path)).filter fun o => !why.any (·.tells o))
    match answer p pool node id' .analyze with
    | .ok (some (m, _)) => .done (lookedBehind (Translate.treeDecls (p.visible tables) p.contracts) part node sql reads why ds m)
    | .error s =>
      match Provisional.next ds (declare s) with
      | some ds' => lookBehind made p declare pool node tables part sql reads id why fuel ds (some ds')
      | none => .done (if !Provisional.allStated ds then giveUp else
          let why := why ++ (ds.map (ofUnknown part ·.path)).filter fun o => !why.any (·.tells o)
          unanalysed made p.contracts part sql reads (why ++ (((ofAnswerStop part s).map (misfitting (ds.map (".".intercalate ·.path)))).filter fun o => !why.any (·.tells o)).map fun o => { o with basis := .statedType, detail := Provisional.rejectedText o.detail }))
    | .ok none =>
      match Provisional.request tables p.contracts sql ds with
      | .error _ => .done giveUp
      | .ok m =>
        match Translate.encodeAnalysis p.descriptors id' "" m with
        | .ok r => .need [r]
        | .error _ => .done giveUp
  | _, tried, _ => .done (unanalysed made p.contracts part sql reads
      (why ++ (tried.map (ofUnknown part ·.path)).filter fun o => !why.any (·.tells o)))

/-- 意味: ノードの設定からテーブルを作る文の全体を解析器が拒否したとき（道具の失敗や、上限によるものではないとき）、クエリだけの解析を求める。クエリも断られれば、妨げはクエリのものである。ただし、クエリが知らない関数のために断られれば、文の全体が断られたのは別の理由なので、
どちらの理由も挙げ、その関数を宣言して調べる（`lookBehind`）。断られなければ、妨げは設定か出力の列の名前に
あり、`why` をそう述べる。クエリの使うもの、読むテーブル、出力の列は、クエリだけの答えから分かる。 -/
def queryAlone (made : List String) (p : Project) (declare : Stop → Option Provisional.Declared) (pool : Pool) (node : String) (tables : List Schema.Table) (part : Part) (sql : String) (reads : List String) (id : String) (why : List Obstacle) (say : String → String) :
    Progress PartReport :=
  let setting := why.map fun o => { o with detail := "the analyzer accepts the query of this node, and refuses the statement that Flowtract writes around it as the tool does (CREATE … AS, with the clauses, the columns and the options from the settings of the node). The reason is in the settings, or in a name of an output column: " ++ o.detail }
  match answer p pool node id .analyze say with
  | .error s =>
    let own := ofAnswerStop part s
    match declare s with
    | some d => lookBehind made p declare pool node tables part sql reads id (why ++ own) Provisional.attempts [] (Provisional.next [] (some d))
    | none => .done (unanalysed made p.contracts part sql reads (if own.any (·.refusal) then own else why ++ own))
  | .ok (some (m, _)) =>
    let r := analysed (Translate.treeDecls (p.visible tables) p.contracts) part node sql reads m
    .done { r with converted := false, obstacles := setting ++ r.obstacles }
  | .ok none =>
    match Translate.ask (GoogleSql.Tree.scriptSettings GoogleSql.Analyzer.settings) tables p.contracts sql with
    | .error l => .done (unanalysed made p.contracts part sql reads (l.eraseDups.map (ofAskRefusal part)))
    | .ok q =>
      match Translate.encodeAnalysis p.descriptors id "" q with
      | .ok r => .need [r]
      | .error s => .done (unanalysed made p.contracts part sql reads [ofStop (some part) s])

/-- **The diagnosis of one query.** The tables handed to the analyzer are, for a creation
query whose tables are all known, those of `Translate.nodeStep`: the declared
dependencies the SQL reads, in their order.

意味: クエリ 1 つの診断。SQL が挙げるテーブルを解析器に聞き、その列がすべて分かれば解析を求め、分から
なければ、分からないテーブルのすべてを挙げて、字面から分かることだけを答える。同じノードの
前の文が作るテーブルの名前（`Translate.madeByNode`）は、読むテーブルに入れず（`Translate.Mentioned.refs` と同じ規則）、前までの実行が残した内容を読む名前は、その内容の名前にし（`Adapter.RawNode.meant`）、クエリは文と一緒に調べる
（`diagnoseStatements`）。 -/
def diagnosePart (p : Project) (pool : Pool) (done : Std.HashMap String NodeReport) (n : RawNode)
    (self : Option Schema.Table) (part : Part) (sql : String) : Progress PartReport :=
  let made := Tokens.made (n.runs.sqls.map (·.2))
  let left := leftBefore done n
  let namesId := requestId Translate.namesId part n.name
  match answer p pool n.name namesId .extractTableNames (Translate.alonePlaces n sql) with
  | .error s => .done (unanalysed made p.contracts part sql [] (ofAnswerStop part s))
  | .ok none =>
    match Translate.encodeRequest p.descriptors namesId .extractTableNames
        (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings sql) with
    | .ok r => .need [r]
    | .error s => .done (unanalysed made p.contracts part sql [] [ofStop (some part) s])
  | .ok (some (m, _)) =>
    match GoogleSql.Analyzer.tableNames? m with
    | none => .done (unanalysed made p.contracts part sql []
        [⟨.matter .toolFailure, some part, .analysis, "the answer of the analyzer is not a list of table names", [], none⟩])
    | some names =>
      let before := (names.filter (Translate.madeByNode n)).eraseDups
      let reads := (((names.filter (!before.contains ·)).map n.meant).map fun r => (p.graph.resolve r).getD r).eraseDups
      let ordered := n.declaredDeps.eraseDups.filter reads.contains ++
        reads.filter (!n.declaredDeps.contains ·)
      let found := ordered.map fun t =>
        if t = n.name then
          match part, self with
          | .incremental, some s => Known.table s
          | .incremental, none => match p.nodeMetadata[t]? with
            | some s => .table s
            | none => .missing (some ⟨.matter .upstreamColumns, some part, .analysis,
              "the columns of the table before the update are not known, because the creation query could not be analysed", [n.name], none⟩)
          | _, _ => match p.nodeMetadata[t]? with
            | some s => .table s
            | none => .missing none
        else known p n.name done left part t
      let missing := (found.filterMap fun | .missing o => o | _ => none) ++ before.map fun t =>
        (⟨.matter .notExamined, some part, .analysis, "the query reads " ++ t ++
          ", a table that only a statement before the query can make; the query could not be examined on its own", [], none⟩ : Obstacle)
      let tables := found.filterMap fun | .table t => some t | _ => none
      if !missing.isEmpty || tables.length != found.length then .done (unanalysed made p.contracts part sql reads missing)
      else
        let id := requestId Translate.analyzeId part n.name
        let sent := if Translate.queryOnly n then n.wholeText sql else sql
        match answer p pool n.name id .analyze (if sent == sql then Translate.alonePlaces n sql else Translate.queryPlaces n sql) with
        | .error s =>
          let why := ofAnswerStop part s
          match p.declare n part s with
          | none => if sent == sql || !why.any (·.refusal) then .done (unanalysed made p.contracts part sql reads why) else queryAlone made p (p.declare n part) pool n.name tables part sql reads (id ++ "/query") why (Translate.alonePlaces n sql)
          | some d => lookBehind made p (p.declare n part) pool n.name tables part sql reads id why Provisional.attempts []
              (Provisional.next [] (some d))
        | .ok (some (m, _)) => .done (analysed (Translate.treeDecls (p.visible tables) p.contracts) part n.name sent reads m)
        | .ok none =>
          match Translate.ask (GoogleSql.Tree.scriptSettings GoogleSql.Analyzer.settings) tables p.contracts sent with
          | .error l => .done (unanalysed made p.contracts part sql reads (l.eraseDups.map (ofAskRefusal part)))
          | .ok q =>
            match Translate.encodeAnalysis p.descriptors id "" q with
            | .ok r => .need [r]
            | .error s => .done (unanalysed made p.contracts part sql reads [ofStop (some part) s])

/-! ## One node -/

/-- 意味: 成果物の記載だけから分かる、ノードの妨げ。読み取りが「対応範囲の外」とする理由
（`RawNode.unsupported`）のすべて、足りないコンパイル結果、論理ビューに宣言された更新か NULL を許さない列、SQL の
無いこと。論理ビューの前後に送る SQL は、文を読んで判定する（`diagnoseStatements`）。 -/
def artifactObstacles (n : RawNode) : List Obstacle :=
  (if Adapter.missingResultKind n.kind then
    [⟨.matter .missingCompileResult, none, .artifact, Adapter.kindName n.kind, [], none⟩]
   else n.reasons.map fun f => ⟨Feature.ofSetting f.1, none, .artifact, f.1 ++ ": " ++ f.2, [], none⟩) ++
  (match Translate.checkKinds [n] with
   | .ok _ => []
   | .error s => [{ ofStop none s with feature := .matter .surroundingSql, basis := .artifact }]) ++
  (if n.compiledSql.isNone && n.external.isNone && Adapter.supportedNodeKind n.kind then
    [⟨.matter .missingSql, none, .artifact, "the artifact has no compiled SQL for this node", [], none⟩] else [])

/-- 意味: プログラムが作るテーブルについての妨げ。判定は、変換が使うもの（`Translate.queryOf`）そのもの。契約が無いこと、契約が合わないこと、
契約を書いても断られること（プログラムがモデルや関数に依存する、前後に文がある）を分ける。最後のものを、契約の不足とは言わない。 -/
def externalObstacles (p : Project) (n : RawNode) : List Obstacle :=
  if n.external.isNone then [] else
  match Translate.queryOf p.contracts n with
  | .ok _ => []
  | .error (.stopped (.unsupported (.artifact l)) _) =>
    l.map fun x => ⟨.matter (if x.2.1 == Translate.programFeature then .missingContract else .conversion), none, .artifact, x.2.2, [], none⟩
  | .error s => [{ ofStop none s with feature := .matter .contractMismatch, basis := .artifact }]

/-! ### The statements a node sends -/

/-- 意味: 読めなかった文の答えと、断った理由と、文の場所。`Translate.Desk.items` と同じ順にたどり、最初に断られた文で止まる。 -/
def unreadItem (t : Translate.Desk) (j : Nat) : Nat → GoogleSql.Tree.Scope → List GoogleSql.Tree.Script.Item →
    Option (Proto.Msg × GoogleSql.Tree.Refusals × String) ⊕ GoogleSql.Tree.Scope
  | _, s, [] => .inr s
  | k, s, it :: its =>
    match (t.statement j k s it).bind (Translate.answerOf t.ds t.responses t.node ·) with
    | .ok (some (m, _)) =>
      match t.reads s it m with
      | .error e => .inl (some (t.view it m, e, " " ++ Translate.itemPlaces t.queries it "[at 1:1]"))
      | .ok (_, s') => unreadItem t j (k + 1) s' its
    | _ => .inl none

/-- 意味: 文の並びをたどって分かったこと。

* `scope` — 断られた文の前か、最後の文の後に見えるもの
* `seen` — 解析器の答えを読んだ文の SQL。断られた文は、断った理由のすべてを、その答えから挙げたものなので、これに入る
* `ended` — どの文も断られなかったこと
* `refused` — 解析器の答えの無い文か、解析器が断った文で止まったときの、その SQL -/
structure Reached where
  scope : GoogleSql.Tree.Scope
  seen : List String
  ended : Bool
  refused : Option String := none

/-- 意味: `unreadItem` と同じ順に文をたどって分かったこと。 -/
def reachedItem (t : Translate.Desk) (j : Nat) : Nat → Reached → List GoogleSql.Tree.Script.Item → Reached
  | _, r, [] => r
  | k, r, it :: its =>
    match (t.statement j k r.scope it).bind (Translate.answerOf t.ds t.responses t.node ·) with
    | .ok (some (m, _)) =>
      let seen := it.sql :: r.seen
      match t.reads r.scope it m with
      | .error _ => { r with seen, ended := false }
      | .ok (_, s') => reachedItem t j (k + 1) { r with scope := s', seen } its
    | _ => { r with ended := false, refused := some it.sql }

/-- 意味: `unreadJob` と同じ順にジョブをたどって分かったこと。本体を読めた関数（`Scope.callable`）には、契約は要らない。 -/
def reachedJob (t : Translate.Desk) : Nat → Reached → List String → Reached
  | _, r, [] => r
  | j, r, text :: texts =>
    match (t.parse j text).bind (Translate.answerOf t.ds t.responses t.node ·) with
    | .ok (some (m, _)) =>
      match GoogleSql.Tree.Script.items t.served (t.joined j) text m with
      | .error _ => { r with ended := false }
      | .ok its =>
        let r' := reachedItem t j 0 r its
        if r'.ended then reachedJob t (j + 1) { r' with scope := r'.scope.nextJob } texts else r'
    | _ => { r with ended := false }

/-- 意味: スクリプトのジョブのうち、最初に断られた文の答えと、断った理由。 -/
def unreadJob (t : Translate.Desk) : Nat → GoogleSql.Tree.Scope → List String → Option (Proto.Msg × GoogleSql.Tree.Refusals × String)
  | _, _, [] => none
  | j, s, text :: texts =>
    match (t.parse j text).bind (Translate.answerOf t.ds t.responses t.node ·) with
    | .ok (some (m, _)) =>
      match GoogleSql.Tree.Script.items t.served (t.joined j) text m with
      | .error e => some (m, e, "")
      | .ok its =>
        match unreadItem t j 0 s its with
        | .inl r => r
        | .inr s' => unreadJob t (j + 1) s'.nextJob texts
    | _ => none

/-- 意味: ジョブの文字列 `texts` の文が作る、ジョブの後にも残る関数の名前と、作る文。解析器の答えの無い所は、除く。 -/
def definitionsMade (t : Translate.Desk) (texts : List String) : List (String × String) :=
  texts.zipIdx.flatMap fun (text, j) => match (t.parse j text).bind (Translate.answerOf t.ds t.responses t.node ·) with
    | .ok (some (m, _)) => match GoogleSql.Tree.Script.items t.served (t.joined j) text m with
      | .ok its => (its.filter (·.body.isSome)).flatMap fun it => (Adapter.definedFunctions it.whole).map (·, it.whole)
      | .error _ => []
    | _ => []

/-- 意味: ノードの文が断られた理由による妨げ。断られた文が分かれば、その文の理由のすべてを挙げる。 -/
def refusedStatement (D : GoogleSql.Tree.Decls) (stop : Stop) (found : Option (Proto.Msg × GoogleSql.Tree.Refusals × String)) : List Obstacle :=
  match found with
  | some (m, e, place) => ((e.known D.env.declared).all.flatMap fun e => (featuresOfReason D m e).map fun f => (⟨f, some .statements, .analysis, e.describe ++ place, [], About.ofReason e⟩ : Obstacle)).eraseDups
  | none =>
    match stop with
    | .stopped (.unsupported (.artifact l)) _ =>
      if l.any fun x => (Feature.after? "a function or a model" x.2.1).isSome || (Feature.after? "a table given to" x.2.1).isSome ||
          (Feature.after? "statement rejected" x.2.1).isSome || (Translate.tableNotFound? x.2.2).isSome || (Translate.statementKind? x.2.2).isSome || x.2.1 == Translate.nestingFeature || x.2.1 == Translate.unprintableFeature
      then ofAnswerStop .statements stop
      else l.map fun x => ⟨.matter .surroundingSql, some .statements, .conversion, x.2.2, [], none⟩
    | _ => [ofStop (some .statements) stop]

/-- 意味: 契約の宣言の一覧 `cs` そのものの誤りのうち、変換が文について断った理由の文に書かれているもの。 -/
def listFaults (cs : List Translate.ContractDecl) : Stop → List Obstacle
  | .stopped _ m => (((Translate.refusals (cs.filter (!·.made))).filter fun r => 1 < (m.splitOn r.describe).length).map (ofAskRefusal .statements ∘ .contract)).eraseDups
  | _ => []

/-- 意味: 文の初めの語から分かる、その文が行を書くテーブルの名前（大文字）。書く文でなければ空。 -/
def writtenAt : List GoogleSql.Tree.Token → List String
  | .word "INSERT" :: .word "INTO" :: ts | .word "DELETE" :: .word "FROM" :: ts | .word "MERGE" :: .word "INTO" :: ts
  | .word "TRUNCATE" :: .word "TABLE" :: ts | .word "INSERT" :: ts | .word "DELETE" :: ts | .word "MERGE" :: ts | .word "UPDATE" :: ts => [nameAt ts]
  | _ => []

/-- 意味: 語の並びの中の文が、行を書くテーブルの名前（大文字）。`start` は、文の初めにいるか。 -/
def writtenTables : (start : Bool) → List GoogleSql.Tree.Token → List String
  | _, [] => []
  | start, t :: ts => (if start then writtenAt (t :: ts) else []) ++
      writtenTables (t = .sign ';' || [.word "BEGIN", .word "THEN", .word "ELSE", .word "DO", .word "LOOP"].contains t) ts

/-- 意味: 要素 `w` が、宣言された順序か、最後に動くフックであることから、ノード `n` より後にしか動かないこと。 -/
def Project.runsAfter (p : Project) (n : String) (w : Adapter.Writer) : Bool := w.last || (p.sights.before w.name).contains n

/-- A read of a table that the node does not declare, by what the node would find there. The reasons are those of the refusal of the conversion (`Translate.sightText`).

意味: ノード `n` が、依存先に宣言されていないテーブル `t` を読むことの妨げ。自分のテーブル、アサーションのビュー、後に作られるテーブル、順序の決まっていないテーブル、BigQuery が
情報を答えるビュー、知られていない名前を分ける。`part` は、読むのがどのクエリか。 -/
def Project.reference (p : Project) (n : RawNode) (part : Part) (t : String) : Obstacle :=
  let as (m : Matter) (text : String) : Obstacle := ⟨.matter m, some part, .analysis, text, [], none⟩
  if t = n.name then
    let c := selfRead (p.runsAfter n.name) p.writers n (if part = .fullRefresh then .refresh else .create)
    as (if n.kind == .view then .ownTableAbsent else c.matter) (selfText n c)
  else
  match Translate.assertionRead? n [t] with
  | some r => as .nodeKind (Translate.assertionReadText r)
  | none =>
    match p.sights.sight n.name t (p.look t) with
    | some .before => as .previousRead ("the SQL reads " ++ t ++ Translate.sightText t (some .before))
    | some (.either b) => as .unorderedRead ("the SQL reads " ++ t ++ Translate.sightText t (some (.either b)))
    | some s => as .dependencies ("the SQL reads " ++ t ++ Translate.sightText t (some s))
    | none =>
      if (p.look t).isSome then as .nodeKind ("the SQL reads " ++ t ++ ", the view of an assertion that is disabled or not among the declared dependencies of the node")
      else if Schema.metadataName t then as .metadataView (metadataText t)
      else as .unknownTable (unknownText (p.content.names ++ p.content.sources) t)

/-- 意味: 解析器がテーブルを見つけられないと述べた妨げのうち、ノード `n` の文がそのテーブルへ書くものか、宣言されていないテーブルを読むものを、そのとおりに述べ直したもの。SQL の誤りでは
ない。操作は、宣言されたテーブルにも書けるので、宣言が足りないものとする。ほかのノードの前後の文は、宣言があっても、そのノードのテーブルにしか書けない。 -/
def writtenElsewhere (p : Project) (n : RawNode) (o : Obstacle) : Obstacle :=
  match if o.feature == .matter .rejected then Translate.tableNotFound? o.detail else none with
  | some t =>
    let sqls := n.runs.sqls.map (·.2) ++ (if n.kind == .operation then n.compiledSql.toList else [])
    if t == n.name && n.kind != .operation then
      let c := selfRead (p.runsAfter n.name) p.writers n .create
      { o with feature := .matter c.statement, detail := ownStatementText n c }
    else if sqls.any fun s => (writtenTables true (GoogleSql.Tree.tokensSeen s.toList)).contains (Feature.upper t) then
      if t == n.name then { o with feature := .matter .statement, detail := Translate.ownAbsent n.name }
      else if n.kind == .operation then { o with feature := .matter .unknownTable, detail := "the operation writes the table " ++ t ++ ", which the project neither makes nor declares: declare it, with its schema" }
      else { o with feature := .matter .statement, detail := "a statement sent before or after the query writes the table " ++ t ++ ", which is not the table of this node; Flowtract follows writes to the table of the node, to temporary tables and to a table project.dataset.table that no node makes and whose schema is declared; around a view, a materialized view included, only where the statements do not name the view and have no function, call, computed text, transaction or @@variable" }
    else if t == n.name then { o with feature := .matter .statement, detail := Translate.ownAbsent n.name }
    else match p.graph.resolve t with
      | some x => if n.declaredDeps.contains x then o else { p.reference n .statements x with part := o.part }
      | none => if (t.splitOn ".").length < 3 then o else { p.reference n .statements t with part := o.part }
  | none => o

/-- The definition of a function is read before the statement that calls it, with the tables of the calling node. Where its body reads another one, the analyzer says that a table is
not found, at a place in a text the author of the calling node did not write. The message then names the function and what to do.

意味: 解析器がテーブルを見つけられないと述べた妨げのうち、ノード `n` が呼ぶ、プロジェクトの関数の本体がそのテーブルを読むことによるものを、そのとおりに述べ直したもの。
`contracted` は、契約のある関数の名前。契約があれば、足りないのは依存の宣言だけである。 -/
def readInFunction (contracted : List String) (n : RawNode) (o : Obstacle) : Obstacle :=
  match if o.feature == .matter .rejected then Translate.tableNotFound? o.detail else none with
  | some t =>
    let reading := (n.runs.sqls.filter (·.1 == .library)).filter fun x => (GoogleSql.Tree.tokensSeen x.2.toList).contains (.word (Feature.upper t))
    match reading.findSome? fun x => (Adapter.definedFunctions x.2).head? with
    | some f =>
      let known := contracted.contains f
      { o with feature := if known then .matter .unknownTable else Feature.ofSqlFunction f
               detail := "the function " ++ f ++ ", which this node calls, reads the table " ++ t ++ " in its body. Flowtract does not read such a body: " ++
                 (if known then "its external contract is used, but" else "declare an external contract for the function, and") ++
                 " this node must also declare the table as a dependency (its result depends on it)" }
    | none => o
  | none => o

/-- 意味: 契約が無いことによる妨げが、手続きの呼び出しによるものなら、呼ぶ手続きの名前。 -/
def calledProcedure? (o : Obstacle) : Option String :=
  if o.feature != .matter .missingContract then none else
  match o.detail.splitOn "effects of outside processing = CALL " with
  | [_, rest] => (rest.splitOn " in script").head?
  | _ => none

/-- 意味: 契約が無いことによる妨げのうち、プロジェクトの作り手 `makers` のどれかが作りうる手続きを呼ぶものを、契約では除けないものとして述べ直したもの。変換は、
呼ぶノードがそれを待っていてもいなくても、そのような契約を断る（`Translate.twofoldFault?`、`Translate.elsewhereFault?`）。 -/
def procedureElsewhere (makers : List Adapter.Maker) (o : Obstacle) : Obstacle :=
  match (calledProcedure? o).bind fun f => (makers.find? (·.makes (.answered f))).map fun x => (f, x.entry.name) with
  | some x => { o with feature := .matter .statement, detail := "the statement calls the procedure " ++ x.1 ++ ", which " ++ x.2 ++
      " of this project makes in another job. Flowtract follows a procedure only in the job that makes it, and accepts no contract in its place, because it does not compare the effects a contract states with the body: write CREATE OR REPLACE PROCEDURE into the script that calls it, before the call" }
  | none => o

/-- 意味: 番号 `j` のジョブ `text` の文のうち、Flowtract が加えた宣言（`Script.Item.added`）の番号。利用者の SQL ではないので、使っているものに挙げない。 -/
def addedItems (t : Translate.Desk) (j : Nat) (text : String) : List Nat :=
  if !Adapter.addedVariables.any fun v => (text.splitOn v).length != 1 then [] else
  match t.parse j text with
  | .error _ => []
  | .ok r => match Translate.answerOf t.ds t.responses t.node r with
    | .ok (some (m, _)) => match GoogleSql.Tree.Script.items t.served (t.joined j) text m with
      | .ok its => its.zipIdx.filterMap fun x => if x.1.added then some x.2 else none
      | .error _ => []
    | _ => []

/-- 意味: ノード `n` が送る文の、解析器の答えの木。答えの無い文と、読めない答えと、テーブルを作る文の `OPTIONS` と、`added` が実行の種類とジョブごとに挙げる番号の文は除く。 -/
def statementTrees (ds : Proto.Descriptors) (pool : Pool) (n : String) (added : String → Nat → List Nat) : List Proto.Msg :=
  ["create", "incremental", "refresh"].flatMap fun path =>
    (List.range (answersFrom pool (Translate.parseId n path) pool.size 0).length).flatMap fun j =>
      let without := (added path j).map (Translate.statementId n path j)
      ((answersFrom pool (Translate.statementId n path j) pool.size 0).filter fun r => !without.contains r.id).filterMap fun r =>
        match Translate.answerOf ds [r] n ⟨r.id, .analyze, ByteArray.empty⟩ with
        | .ok (some (m, _)) => some (GoogleSql.Tree.undecorated m)
        | _ => none

/-- 意味: 作者がクエリの前後に書いた SQL を、変換できなかったときの報告。字面から分かることだけを述べ、読むテーブルは挙げない
（分からないので、宣言された依存先のすべてを読むとみなす）。契約のある関数 `declared` のほかの呼び出しも、字面から挙げる。そのような SQL が無ければ空。 -/
def unreadStatements (n : RawNode) (declared : List String := []) : List PartReport :=
  if n.runs.sqls.isEmpty then [] else
    let made := Tokens.made (n.runs.sqls.map (·.2))
    let sqls := n.runs.sqls.map fun x => Adapter.withoutAdded x.2
    [{ part := .statements, used := (sqls.flatMap (Tokens.features · made)).eraseDups, basis := .syntaxOnly
       wanted := (sqls.flatMap (Wanted.ofWords (declared ++ made))).eraseDups
       reads := [], obstacles := [], converted := false, columns := none : PartReport }]

/-- 意味: 文を読むときに見える依存先。契約が名前を挙げるものと、SQL がモデルとして挙げるものと、出力を宣言しない操作を除く。 -/
def statementDeps (p : Project) (n : RawNode) : List String :=
  let external := p.externalsOf n ++ p.modelsOf n
  n.declaredDeps.filter fun d => !external.contains d && !(p.look d).any fun m => m.kind == .operation && m.relation == ""

/-- 意味: 文を読むときに見えるテーブル。列の分からない依存先は除く。 -/
def statementTables (p : Project) (done : Std.HashMap String NodeReport) (n : RawNode) : List Schema.Table :=
  let left := leftBefore done n
  (statementDeps p n).filterMap fun d => match known p n.name done left .statements d with | .table t => some { t with expires := (((p.look d).map (·.expires)).filter (·.loses)).getD t.expires } | .missing _ => none

/-- 意味: 操作 `op` が宣言された入力テーブルを作るとき、その列が宣言と違うこと。比べ方と文は、変換のもの（`Translate.declaredFault?`）と同じ定義である。変換は、対象の閉包に
ほかの妨げが無いときにだけ、これを言うので、診断では操作そのものの妨げにする。 -/
def wronglyDeclared (p : Project) (op : String) (s : GoogleSql.Tree.Stage) : List Obstacle :=
  (s.others op).filterMap fun o => (p.schemas[o.1]?).bind fun t =>
    if Translate.declaredAs t (s.columnsOf o.2) then none
    else some ⟨.matter .wrongDeclaration, some .statements, .analysis, Translate.declaredText op t (s.columnsOf o.2), [], none⟩

/-- 意味: クエリだけを、前後の文を知らずに調べて見つけた妨げに添える言葉。 -/
def aloneText : String := " (Seen in the query examined alone, without the other statements this node sends.)"

/-- 意味: クエリだけを調べたときの妨げ `o` が、前後の文を知らないためかもしれないこと。クエリに、調べ終わっていない所があるという妨げにする。 -/
def Obstacle.unsure (o : Obstacle) : Obstacle :=
  { o with feature := .matter .notExamined, about := none, roots := []
           detail := "the query could be examined only alone, without the other statements this node sends, and was refused so. That may come from not knowing what those statements make or declare; what else stands in the query is not known. The reason given: " ++ o.detail }

/-- 意味: 妨げ `o` を、文の理由 `reasons` の横に挙げる形。同じ言葉で始まる理由がもうあれば「なし」。`only` が偽なら、つまり、文が関数のほかのものも作るなら、解析器の拒否は、調べ終わっていないとし、
ほかのものには、クエリだけを調べたことを添える。 -/
def Obstacle.aloneIn (only : Bool) (reasons : List Obstacle) (o : Obstacle) : Option Obstacle :=
  if reasons.any (o.detail.toList.isPrefixOf ·.detail.toList) then none else
    some (if only then o else if o.refusal then o.unsure else { o with detail := o.detail ++ aloneText })

theorem Obstacle.aloneIn_none {only : Bool} {reasons : List Obstacle} {o : Obstacle} (h : o.aloneIn only reasons = none) : ∃ r ∈ reasons, o.detail.toList <+: r.detail.toList := by
  unfold Obstacle.aloneIn at h
  split at h
  · rename_i c
    obtain ⟨r, hr, hb⟩ := List.any_eq_true.1 c
    exact ⟨r, hr, List.isPrefixOf_iff_prefix.1 hb⟩
  · cases h

/-- **Nothing found is left out without a word**: an obstacle is left out only if the statements themselves say it, or if it asks for a contract of a function whose body they read. By the function an obstacle is
about (`Obstacle.about`); texts are compared only so that what is about no function is not said twice. A name that only may be the same (`GoogleSql.mayName`) leaves nothing out.

意味: 前後の文を知らずに、クエリだけを調べて見つけた妨げ `o` を、文の理由 `reasons` の横に挙げる形。「なし」は、挙げないこと。`only` は、ノードがクエリのほかに送る文が、関数を作る文だけであること。
`readable` は、文の本体を読めた関数。`made` は、ノードの文が作る関数。

* 知らない関数。本体を読めた関数と、文の理由がもう述べた関数は除く。読めなかった文が作る関数なら、調べ終わっていないとする
* `SAFE.` 付きの呼び出し。契約を書いても範囲に入らない。本体を読めた関数なら、そのことを述べる文に替える
* ほかの妨げ。`only` が偽なら、解析器の拒否は、前後の文を知らないためかもしれないので、調べ終わっていないとする（`Obstacle.unsure`）。クエリの木か字面に見えたものは、クエリだけを調べたことを添えて挙げる -/
def besideReasons (only : Bool) (readable made : List String) (reasons : List Obstacle) (o : Obstacle) : Option Obstacle :=
  let read (f : String) : Bool := readable.any (GoogleSql.sureName f)
  match o.about with
  | some (.unknown f) => if read f || reasons.any (·.about == o.about) then none else if made.any (GoogleSql.mayName f) then some o.unsure else some o
  | some (.safe f) => if reasons.any (·.about == some (.refused f)) then none else Obstacle.aloneIn only reasons (if read f then { o with detail := Translate.safeText f } else o)
  | _ => o.aloneIn only reasons

/-- 題名: クエリだけを調べて見つけた妨げを挙げないのは、本体を読めた関数に契約を求めるものか、文の理由が、同じ関数について、または同じ言葉で、もう述べているときだけである

変数:
* `only` — クエリのほかの文が、関数を作る文だけであること
* `readable` — 文の本体を読めた関数
* `made` — ノードの文が作る関数
* `reasons` — 文の理由
* `o` — 見つけた妨げ -/
theorem besideReasons_none {only : Bool} {readable made : List String} {reasons : List Obstacle} {o : Obstacle} (h : besideReasons only readable made reasons o = none) :
    (∃ f, o.about = some (.unknown f) ∧ ∃ r ∈ readable, GoogleSql.sureName f r = true) ∨ (∃ f, o.about = some (.safe f) ∧ ∃ r ∈ reasons, r.about = some (.refused f) ∨ (Translate.safeText f).toList <+: r.detail.toList) ∨
      ∃ r ∈ reasons, r.about = o.about ∨ o.detail.toList <+: r.detail.toList := by
  unfold besideReasons at h
  split at h
  · rename_i f e
    by_cases c : (readable.any (GoogleSql.sureName f) || reasons.any (·.about == o.about)) = true
    · rcases (Bool.or_eq_true _ _).mp c with c | c
      · exact .inl ⟨f, e, List.any_eq_true.1 c⟩
      · obtain ⟨r, hr, hb⟩ := List.any_eq_true.1 c
        exact .inr (.inr ⟨r, hr, .inl (eq_of_beq hb)⟩)
    · dsimp only at h
      rw [ite_eq_right c] at h
      split at h <;> cases h
  · rename_i f e
    split at h
    · rename_i c
      obtain ⟨r, hr, hb⟩ := List.any_eq_true.1 c
      exact .inr (.inl ⟨f, e, r, hr, .inl (eq_of_beq hb)⟩)
    · obtain ⟨r, hr, hb⟩ := Obstacle.aloneIn_none h
      split at hb
      · exact .inr (.inl ⟨f, e, r, hr, .inr hb⟩)
      · exact .inr (.inr ⟨r, hr, .inr hb⟩)
  · obtain ⟨r, hr, hb⟩ := Obstacle.aloneIn_none h
    exact .inr (.inr ⟨r, hr, .inr hb⟩)

/-- 意味: クエリだけを調べた項目 `q` の妨げのうち、文の理由 `reasons` の横に挙げるもの（`besideReasons`）。文が関数のほかのものも作り（`only` が偽）、クエリだけでは一度も解析できなかったなら、
調べ終わっていないという妨げが、少なくとも 1 つ入る。 -/
def foundBehind (only : Bool) (readable made : List String) (reasons : List Obstacle) (q : PartReport) : List Obstacle :=
  let os := (q.obstacles.filterMap (besideReasons only readable made reasons)).eraseDups
  if only || q.basis != .syntaxOnly || os.any (·.feature == .matter .notExamined) then os else
    os ++ [⟨.matter .notExamined, some q.part, .syntaxOnly, "the analyzer accepted this query neither with the statements this node sends nor alone; beyond the words of the SQL, what else stands in the query is not known", [], none⟩]

/-- 意味: 文を読むときに見えるテーブルと契約 `cs`。`moved` は、更新されるので、更新の後の名前でも見えるテーブル。 -/
def statementDecls (p : Project) (cs : List ContractDecl) (moved : List String) (tables : List Schema.Table) : GoogleSql.Tree.Decls :=
  tables.foldl (init := Translate.treeDecls (p.visible tables) cs) fun D t =>
    if moved.contains t.table then { D with tables := fun x => if x = GoogleSql.Core.after t.table then D.tables t.table else D.tables x } else D

/-- 意味: ノード `n` の文を、契約 `cs` のもとで読むための状況。 -/
def nodeDesk (p : Project) (cs : List ContractDecl) (responses : List Response) (D : GoogleSql.Tree.Decls) (n : RawNode) (tables : List Schema.Table) (path : String) : Translate.Desk :=
  ⟨p.descriptors, responses, tables, cs, D.env, n.name, path, Translate.jobPlaces n path, n.creations, Translate.authored n, n.ordering⟩

/-- 意味: 列が `cols` のテーブルに、`path` の種類の実行でノード `n` が送るジョブ。 -/
def sentTexts (n : RawNode) (cols : List String) (path : Adapter.RunPath) : List String :=
  let sent := if n.kind.computed then { n with contract := [] } else n
  (sent.jobs (sent.destination cols) path).getD []

/-- 意味: ノード `n` の文のうち、最初に断られたものの答えと、断った理由（`unreadJob`）。作成の文を読めれば、更新と全件更新の文から探す。 -/
def refusedAt (desk : String → Translate.Desk) (n : RawNode) (tables : List Schema.Table) : Option (Proto.Msg × GoogleSql.Tree.Refusals × String) :=
  let start := GoogleSql.Tree.Scope.start n.name none (Translate.aroundTables n tables)
  let creation := sentTexts n [] .create
  match (desk "create").jobs 0 start creation with
  | .ok (.read cs s _) =>
    (s.table? n.name).bind fun own =>
      let cols := own.cols.map (·.1)
      let there := GoogleSql.Tree.Scope.start n.name (some own) (Translate.aroundTables n tables)
      if n.kind == .operation then
        if Translate.keepsOwn n cs then unreadJob (desk "incremental") 0 there creation else none
      else
        (unreadJob (desk "incremental") 0 there (sentTexts n cols .incremental)).or (unreadJob (desk "refresh") 0 start (sentTexts n cols .refresh))
  | _ => unreadJob (desk "create") 0 start creation

/-- 意味: ノード `n` の文が、契約 `cs` のもとで断られた理由 `stop`、`found` による妨げを、プロジェクトの中の作り手や、テーブルの書き手を挙げて述べたもの。 -/
def statementReasons (p : Project) (cs : List ContractDecl) (D : GoogleSql.Tree.Decls) (n : RawNode) (stop : Stop) (found : Option (Proto.Msg × GoogleSql.Tree.Refusals × String)) : List Obstacle :=
  let faults := if found.isNone then listFaults cs stop else []
  if !faults.isEmpty then faults else (refusedStatement D stop found).map
    (besideContract cs ("\n".intercalate (n.runs.sqls.map (·.2) ++ n.compiledSql.toList)) ∘ procedureElsewhere p.makers ∘ readInFunction (D.contracts.map (·.callee.fn)) n ∘ writtenElsewhere p n)

/-- 意味: 契約が無いために断られたノード `n` の文を、読み進めるために試す契約。これまでの `cs` に 1 つ加える。加えるのは、作る文が型をすべて書いた関数（`Provisional.contractOf`）か、型の分かる JavaScript の一時的な関数の
契約だけ。集計関数が `OVER` を付けて呼ばれて断られれば、その契約を、窓関数の形に替える。ほかの理由で断られたか、型が分からなければ「なし」。 -/
def Project.trial? (p : Project) (n : RawNode) (cs : List ContractDecl) (stop : Stop) (found : Option (Proto.Msg × GoogleSql.Tree.Refusals × String)) : Option (List ContractDecl) :=
  match found with
  | some (m, e, _) => (e.all.findSome? fun | .code fn variant _ _ => some (fn, variant) | _ => none).bind fun x => (Provisional.contractOfCode x.1 x.2 m).bind (Provisional.withTrial p.contracts cs)
  | none => match unknownFunction? stop with
    | some (table, path) =>
      let fn := ".".intercalate path
      ((p.written? n .statements fn).filter (·.2.1 == table)).bind fun x => (Provisional.contractOf fn x).bind (Provisional.withTrial p.contracts cs)
    | none => match stop with
      | .stopped (.unsupported _) text => if (text.splitOn "does not support an OVER clause").length < 2 then none else
          match cs.reverse with
          | c :: rest => match c.form with
            | .aggregate ps r => if ((Feature.upper text).splitOn (Feature.upper c.callee.fn)).length < 2 then none else some (rest.reverse ++ [{ c with form := .window ps r }])
            | _ => none
          | [] => none
      | _ => none

/-- 意味: 契約を試して、文を読み進めた結果。

* `obstacles` — 途中と終わりで見つけた妨げ
* `seen` — 答えを読んだ文の SQL
* `refused` — 解析器が断った文で終わったときの、その SQL
* `columns` — 終わりまで変換できたとき、ノードのテーブルの列 -/
structure Tried where
  obstacles : List Obstacle
  seen : List String
  refused : Option String
  columns : Option (List (String × GoogleSql.Core.SqlType))

/-- **The conversion itself reads on, with contracts on trial** (`Provisional.contractOf`), so what it refuses there it refuses with every contract that has the types the statement writes. Nothing comes within the range by it: the report
of the node is made from the refusal without these contracts, and keeps it (`diagnoseStatements`).

意味: 契約 `cs` を加えて、ノード `n` の文を最初から読んだ結果。また契約が無いために断られれば、それも加えて読み直す（`Project.trial?`）。`k` は、何回目の試みか。要求の名前には、その番号を付ける（`Provisional.trialMark`）。 -/
def tryStatements (p : Project) (pool : Pool) (around : Translate.Around) (moved : List String) (tables : List Schema.Table) (n : RawNode) (last : Tried) :
    (fuel k : Nat) → List ContractDecl → Progress Tried
  | 0, _, _ => .done last
  | fuel + 1, k, cs =>
    let mark := Provisional.trialMark k
    let responses := trialAnswers mark pool n.name
    let all := p.contracts ++ cs
    let D := statementDecls p all moved tables
    match Translate.namingLate n (Translate.scriptStep (fun _ => "") p.descriptors responses all around D moved tables ⟨n, "", ⟨"", .analyze, ByteArray.empty⟩, [], ByteArray.empty⟩) with
    | .ok (.wait rs) => .need (rs.map fun r => { r with id := mark ++ r.id })
    | .ok (.done _ cols _) => .done { last with seen := last.seen ++ n.compiledSql.toList, refused := none, columns := some cols }
    | .error stop =>
      let desk := nodeDesk p all responses D n tables
      let found := refusedAt desk n tables
      let reached := reachedJob (desk "create") 0 ⟨GoogleSql.Tree.Scope.start n.name none (Translate.aroundTables n tables), [], true, none⟩ (sentTexts n [] .create)
      let replaced := found.isNone && (unknownFunction? stop).isNone
      let more := (statementReasons p all D n stop found).map fun o =>
        let o := misfitting (cs.map (·.callee.fn)) o
        { o with basis := .statedType, feature := if o.feature == .matter .toolFailure then .matter .notExamined else o.feature }
      let next := p.trial? n cs stop found
      let now : Tried := ⟨if replaced && next.isSome then last.obstacles else (last.obstacles ++ more).eraseDups, last.seen ++ reached.seen, reached.refused, none⟩
      match next with
      | some cs' => tryStatements p pool around moved tables n now fuel (k + 1) cs'
      | none => .done now

/-- 意味: ノード `n` の文が断られたときの、クエリごとの診断と、文についての妨げ。`reasons` は、プロジェクトの契約だけで断られた理由、`tried` は、契約を試して読み進めた結果（`tryStatements`）、`parts` は、クエリだけを調べた診断、`queries` は、その SQL、
`declared` は、契約のある関数の名前、`readable`、`defs`、`read` は、断られた文の前で作られた関数の名前と、作る文と、その名前かどうか。 -/
def refusedParts (n : RawNode) (parts : List PartReport) (queries : List (Part × String)) (declared : List String)
    (found : Option (Proto.Msg × GoogleSql.Tree.Refusals × String)) (readable : List String) (defs : List (String × String)) (read : String → Bool)
    (reasons : List Obstacle) (tried : Tried) : List PartReport × List Obstacle :=
  -- a refusal after every statement was read names no construct; the query examined alone names it, where it finds the same
  let vague := tried.obstacles.any (·.feature == .matter .surroundingSql)
  let named (o : Obstacle) : Bool := o.feature == .matter .surroundingSql && parts.any fun q => q.basis != .analysis && q.obstacles.any fun r => r.detail != "" && 1 < (o.detail.splitOn r.detail).length
  let reasons := reasons ++ tried.obstacles.filter fun o => !named o && !reasons.any fun r => (o.about.isSome && r.about == o.about) || r.detail == o.detail
  let made := tried.columns.map (Translate.outputTable n.name)
  ((parts.map fun q =>
    let holds (w : String) : Bool := (queries.find? (·.1 == q.part)).any fun x => 1 < (w.splitOn x.2).length
    let whole := tried.columns.isSome || !vague && tried.seen.any holds
    -- the analyzer refused this very query, with contracts on trial: that refusal stands, not the one of the query alone
    let again := tried.refused.any holds
    { q with
    converted := false
    wanted := (q.wanted.filter fun w => !read w.function).map (Wanted.withDefinition defs)
    calls := q.calls.filter fun c => !read (".".intercalate c.path)
    basis := if q.columns.isNone && made.isSome then .statedType else q.basis
    columns := q.columns.or made
    obstacles := if q.basis == .analysis || reasons.isEmpty then q.obstacles else if whole then [] else
      foundBehind (n.ownTexts.all Adapter.onlyFunctions) readable (Tokens.made (n.runs.sqls.map (·.2))) reasons (if again then { q with obstacles := q.obstacles.filter fun o => !(o.refusal && o.about.isNone) } else q) }) ++
      (unreadStatements n declared).map fun q => { q with
        basis := if n.kind == .operation && n.relation != "" && made.isSome then .statedType else q.basis
        columns := if n.kind == .operation && n.relation != "" then made else none
        codes := (found.map fun x => x.2.1.all.filterMap fun | .code _ _ c _ => some c | _ => none).getD [] }, reasons)

/-- **What was found with contracts on trial never brings a node within the range**: no query of it counts as converted, and every reason found with the contracts of the project alone stays.

意味: 契約を試した結果が何であっても、どのクエリも変換できたことにはならず、プロジェクトの契約だけで断られた理由は、すべて残ること。 -/
theorem refusedParts_told (n : RawNode) (parts : List PartReport) (queries : List (Part × String)) (declared : List String)
    (found : Option (Proto.Msg × GoogleSql.Tree.Refusals × String)) (readable : List String) (defs : List (String × String)) (read : String → Bool) (reasons : List Obstacle) (tried : Tried) :
    (∀ q ∈ (refusedParts n parts queries declared found readable defs read reasons tried).1, q.converted = false) ∧
      ∀ o ∈ reasons, o ∈ (refusedParts n parts queries declared found readable defs read reasons tried).2 := by
  refine ⟨fun q hq => ?_, fun o ho => List.mem_append_left _ ho⟩
  simp only [refusedParts, List.mem_append, List.mem_map] at hq
  rcases hq with ⟨_, _, rfl⟩ | ⟨x, hx, rfl⟩
  · rfl
  · unfold unreadStatements at hx
    split at hx
    · cases hx
    · simp only [List.mem_singleton] at hx
      subst hx; rfl

/-- 意味: 前後に文を実行するノードと更新するノードの、文についての妨げ。文の読み取りは `translate` のもの（`Translate.scriptStep`）そのもので
ある。文の並びを読めれば、クエリはその中で変換できたことになり、クエリだけを切り出して解析したときの妨げ（前の文が宣言した変数を知らない、など）は
挙げない。文が使うもの、読むテーブル、呼ぶ契約は、クエリとは別の項目（`Part.statements`）にする。クエリだけでは解析できなかったとき、クエリの
使うものとして、文の全体が使うもの（クエリのものを含む）を示す。操作では、文の全体の項目が、作るテーブルの列も持つ。ほかのノードの文と時点が合わないことは、対象を
決めた変換で見つける（`Translate.writeFault?`）。読めなければ、文の理由と、クエリを解析して見つけた理由を挙げる。クエリだけを調べて見つけたものも、文の理由が述べていないかぎり挙げる（`foundBehind`）。クエリの文そのものを、文の並びの中で終わりまで読んだときは、その文の理由がすべてなので、挙げない。関数に契約が無いために断られたときは、作る文の書いた型の契約を試して、読み進める（`tryStatements`）。そこで見つけた理由も挙げ、そこで分かった
列を、契約の無い関数の型に頼るものとして下流に渡す。変換できたとはしない。文を調べられないときは、調べていないことを、その理由
（クエリの SQL が無い、列の分からない依存先がある）とともに妨げとして挙げる。 -/
def diagnoseStatements (p : Project) (pool : Pool) (done : Std.HashMap String NodeReport) (n : RawNode) (parts : List PartReport) : Progress (List PartReport × List Obstacle) :=
  let skipped (why : String) (roots : List String) := (⟨.matter .notExamined, some .statements, .artifact,
    "the statements this node sends" ++ (if n.kind == .operation then "" else " beside its query") ++ " were not examined, because " ++ why ++
      "; obstacles in them are not known", roots, none⟩ : Obstacle)
  if Translate.queryOnly n then .done (parts, [])
  else if parts.isEmpty && n.kind != .operation then .done (parts, [skipped "no SQL of the query itself is known (the compiled artifact has none, or a program makes the rows)" []])
  else
    let deps := statementDeps p n
    let tables := statementTables p done n
    let unknown := deps.filter fun d => match known p n.name done [] .statements d with | .table _ => false | .missing _ => true
    if !unknown.isEmpty then .done (parts ++ unreadStatements n (p.contracts.map (·.callee.fn)), [skipped ("the columns of " ++ ", ".intercalate unknown ++ ", which it depends on, are not known")
      (unknown.map fun d => if (p.look d).isSome then d else n.name).eraseDups])
    else
      let moved := deps.filter fun d => ((p.look d).bind (·.incremental)).isSome || done[d]?.any fun r => r.parts.any (·.keeps)
      let D := statementDecls p p.contracts moved tables
      let responses := scriptAnswers pool n.name
      let around : Translate.Around := {
        nodes := p.content.nodes.map (·.name), helpers := p.content.nodes.flatMap (·.helpers), sources := p.content.sources
        ages := if n.kind == .operation then Translate.agesOf p.schemas.values else [] }
      let x : Translate.Mentioned := ⟨n, "", ⟨"", .analyze, ByteArray.empty⟩, [], ByteArray.empty⟩
      match Translate.namingLate n (Translate.scriptStep (fun _ => "") p.descriptors responses p.contracts around D moved tables x) with
      | .ok (.wait rs) => .need rs
      | .ok (.done d cols _) =>
        let added (path : String) (j : Nat) : List Nat :=
          let sent := if n.kind.computed then { n with contract := [] } else n
          let run : Adapter.RunPath × List String := if path = "create" then (.create, []) else (if path = "refresh" then .refresh else .incremental, cols.map (·.1))
          (((sent.jobs (sent.destination run.2) run.1).getD [])[j]?).elim [] (addedItems
            ⟨p.descriptors, responses, tables, p.contracts, D.env, n.name, path, Translate.jobPlaces n path, n.creations, Translate.authored n, n.ordering⟩ j)
        let stated := ((statementTrees p.descriptors pool n.name added).flatMap (Walk.features D)).eraseDups
        let called := (d.calls.map fun c => Feature.ofSqlFunction c.fn).eraseDups
        .done ((parts.map fun q => { q with
          converted := true, obstacles := [], basis := .analysis, columns := some (Translate.outputTable n.name cols)
          used := if q.basis == .analysis then q.used else stated
          underContract := if q.basis == .analysis then q.underContract else called }) ++
          [{ part := .statements, used := stated, basis := .analysis, reads := d.reads, obstacles := [], converted := true
             columns := if n.kind == .operation && n.relation != "" then some (Translate.outputTable n.name cols) else none
             underContract := called, keeps := n.kind == .operation && d.source.isUpdate, makes := (d.source.others n.name).map (·.1)
             leaves := (Translate.leftTables n.name d.source).map (Translate.faded d.fading) : PartReport }],
          wronglyDeclared p n.name d.source ++ ((Translate.otherDefinition? p.hooked p.contracts [d]).map fun x => (⟨.matter .missingContract, some .statements, .analysis, x.2.2, [], none⟩ : Obstacle)).toList)
      | .error stop =>
        let desk := nodeDesk p p.contracts responses D n tables
        let start := GoogleSql.Tree.Scope.start n.name none (Translate.aroundTables n tables)
        let creation := sentTexts n [] .create
        let found := refusedAt desk n tables
        let reasons := statementReasons p p.contracts D n stop found
        let defs := definitionsMade (desk "create") creation
        let reached := reachedJob (desk "create") 0 ⟨start, [], true, none⟩ creation
        let readable := reached.scope.callable
        let read (f : String) : Bool := readable.any (GoogleSql.sureName f)
        let queries := partsOf (asked p.contracts n)
        let tried : Progress Tried := match p.trial? n [] stop found with
          | some cs => tryStatements p pool around moved tables n ⟨[], reached.seen, none, none⟩ Provisional.attempts 0 cs
          | none => .done ⟨[], reached.seen, none, none⟩
        match tried with
        | .need rs => .need rs
        | .done tried =>
        .done (refusedParts n parts queries (D.contracts.map (·.callee.fn)) found readable defs read reasons tried)

/-- 意味: 宣言された依存先のうち、どのクエリも読まないもの。前後の文が書くテーブルと、ビューの前後の文だけのノードは、利用者の宣言ではないので含めない。契約が名前を挙げるモデルとルーチンは含めない。妨げではない。クエリが
読むテーブルが分からないときは空。プログラムが作るテーブルでは、契約がどの依存先の行も受け取るので、空。 -/
def unread (p : Project) (n : RawNode) (parts : List PartReport) : List String :=
  let reads := parts.flatMap (·.reads)
  let external := p.externalsOf n ++ p.modelsOf n
  let written := n.beside ++ (n.declaredDeps.filter Adapter.isSentName).flatMap fun d => ((p.look d).map (·.beside)).getD []
  if listed parts && n.external.isNone then n.declaredDeps.eraseDups.filter fun d => d != n.name && !reads.contains d && !external.contains d && !written.contains d && !Adapter.isSentName d else []

/-- 意味: ノードの前後の文が書き、前の内容が要るテーブルのうち、どのクエリも読まないもの。契約が名前を挙げるモデルとルーチンは含めない（`unread` と同じ）。読むテーブルが分からないときは空。 -/
def unreadBeside (p : Project) (n : RawNode) (parts : List PartReport) : List String :=
  if listed parts then n.beside.filter fun d => n.declaredDeps.contains d && !(parts.flatMap (·.reads)).contains d && !(p.externalsOf n ++ p.modelsOf n).contains d else []

/-- 意味: どのクエリも読まないのに、変換がスキーマの宣言を求め、その宣言もメタデータも無い外部の入力テーブル。ビューの前後の文だけのノードでは、文が書くテーブルだけ。 -/
def schemaAsked (p : Project) (n : RawNode) (parts : List PartReport) : List String :=
  (if n.sentFor.isSome then unreadBeside p n parts else unread p n parts ++ unreadBeside p n parts).filter fun d =>
    (p.look d).isNone && (p.schemas[d]?).isNone && p.content.sources.contains d

/-- 意味: クエリの診断 `parts` に挙がった、宣言された依存先にないテーブルと、それを読むクエリ。増分クエリが読む自分のテーブルは、更新前の状態なので除く。 -/
def undeclared (n : RawNode) (parts : List PartReport) : List (Part × String) :=
  parts.flatMap fun q => (q.reads.filter fun t => !n.declaredDeps.contains t && !(t == n.name && q.part == .incremental)).map (q.part, ·)

/-- 意味: 宣言された依存先にないテーブルを読むことの妨げ。テーブルごとに 1 つ。 -/
def referenceObstacles (p : Project) (n : RawNode) (parts : List PartReport) : List Obstacle :=
  let xs := undeclared n parts
  (xs.map (·.2)).eraseDups.map fun t => p.reference n (((xs.find? (·.2 == t)).map (·.1)).getD .create) t

/-- 題名: クエリが読むテーブルは、どれも、宣言された依存先にあるか、増分クエリの読む自分のテーブルか、そのテーブルについての妨げが挙がるかのどれかである

**No undeclared read is passed over**, and none is told as an error of the SQL that the analyzer found.

変数:
* `p`、`n` — プロジェクトと、そのノード
* `parts` — ノードのクエリの診断
* `q` — その 1 つ
* `t` — クエリが読むテーブル -/
theorem undeclared_told {p : Project} {n : RawNode} {parts : List PartReport} {q : PartReport} (hq : q ∈ parts) {t : String} (ht : t ∈ q.reads) :
    t ∈ n.declaredDeps ∨ (t = n.name ∧ q.part = .incremental) ∨ ∃ part, p.reference n part t ∈ referenceObstacles p n parts := by
  by_cases hd : t ∈ n.declaredDeps
  · exact .inl hd
  by_cases ho : t = n.name ∧ q.part = .incremental
  · exact .inr (.inl ho)
  refine .inr (.inr ⟨_, List.mem_map.2 ⟨t, List.mem_eraseDups.2 (List.mem_map.2 ⟨(q.part, t), ?_, rfl⟩), rfl⟩⟩)
  exact List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simpa using ⟨hd, Decidable.not_and_iff_not_or_not.1 ho⟩⟩, rfl⟩⟩

/-- 意味: 宣言された依存についての妨げ。クエリが読まない外部の入力テーブルにも、変換はスキーマの宣言を求めるので、無ければ挙げる。ビューの前後の文だけのノードでは、文が書くテーブルについてだけ挙げる。ほかはビューが挙げる。
クエリが読むテーブルとの食い違いの判定は、変換が使う検査（`Dependency.nodeOk`）そのもの。 -/
def dependencyObstacles (p : Project) (n : RawNode) (parts : List PartReport) : List Obstacle :=
  let bare := (schemaAsked p n parts).map fun d =>
    if n.beside.contains d then
      ⟨.matter .missingSchema, some .statements, .artifact, "the schema of the table " ++ d ++ ", which a statement before or after the query writes, is not known: declare it in the Lean project (--project) or give metadata of the table (--metadata)", [], none⟩
    else (⟨.matter .missingSchema, none, .artifact, "the schema of the external input table " ++ d ++
      ", a declared dependency no query of the node reads, is not known: declare it in the Lean project (--project)" ++
      (if n.runs.sqls.isEmpty && !n.declaredDeps.any Adapter.isSentName then ", give metadata of the table (--metadata), or remove the dependency"
        else " or give metadata of the table (--metadata). The SQL sent before or after the query was not examined and may read this table: do not remove the dependency on the ground of this message"), [], none⟩ :
      Obstacle)
  let told := referenceObstacles p n parts
  if !listed parts then told
  else
    let readsOf (q : Part) : List String := ((parts.find? (·.part == q)).map (·.reads)).getD []
    let node := { Adapter.RawNode.toNode (fun _ => []) (fun _ => "") n with
      declaredDeps := n.declaredDeps.filter fun d => !(p.externalsOf n).contains d
      sqlRefs := readsOf .create ++ readsOf .fullRefresh
      incrementalRefs := (n.incremental.bind (·.query)).map fun _ => readsOf .incremental }
    let g := { p.graph with nodes := p.graph.nodes.map fun x => if x.name == n.name then node else x }
    if Dependency.nodeOk g p.order n.name || !told.isEmpty then bare ++ told
    else bare ++ [⟨.matter .dependencies, none, .analysis, Translate.closureDiagnosis (Translate.seenIn p.content) g [n.name], [], none⟩]

theorem reference_listed {p : Project} {n : RawNode} {parts : List PartReport} {o : Obstacle} (h : o ∈ referenceObstacles p n parts) : o ∈ dependencyObstacles p n parts := by
  have hne : (!(referenceObstacles p n parts).isEmpty) = true := by
    cases e : referenceObstacles p n parts with
    | nil => rw [e] at h; cases h
    | cons _ _ => rfl
  unfold dependencyObstacles
  simp only [hne, Bool.or_true, ite_true]
  split
  · exact h
  · exact List.mem_append_right _ h

/-- One missing contract is one obstacle: where another one already names the model, nothing is added. A model that the project itself can make is another matter: a contract alone does not
help, since the conversion would refuse the next moment (`Translate.makerFault?`), so its obstacle always stands (`blocked`).

意味: 宣言された依存先 `models` のそれぞれがモデルであり、要るのは契約であることを述べる妨げ。`found` の、契約が無いことによる妨げのどれかが名前を挙げるモデルは除く。
`blocked` が、契約があっても変換が断る理由を述べるモデルは、除かずに、その理由を述べる。宣言された依存先でなくても、問い合わせの呼び出しが挙げるものは、入る。 -/
def modelObstacles (blocked : String → Option String) (models : List String) (parts : List PartReport) (found : List Obstacle) : List Obstacle :=
  let names (t d : String) : Bool := ((Feature.upper t).splitOn (Feature.upper d)).length > 1
  let part (d : String) : Option Part := (parts.find? fun q => q.wanted.any (·.models.any (GoogleSql.mayName d))).map (·.part)
  let called := (parts.flatMap fun q => q.wanted.flatMap (·.models)).eraseDups.filter fun m => !models.any (GoogleSql.mayName · m)
  let made := (models ++ called).filterMap fun d => (blocked d).map (d, ·)
  (made.map fun x => ⟨.matter .dependencies, part x.1, .artifact, x.2 ++ ". An external contract of the function that is called with the model is needed as well", [], none⟩) ++
  (models.filter fun d => !made.any (·.1 == d) && !found.any fun o => o.cls == .additionalDefinition && names o.detail d).map fun d =>
    ⟨.matter .missingContract, part d, .artifact,
      "the declared dependency " ++ d ++ " is a model: the SQL names it behind MODEL. It has no columns to declare. What is needed is an external contract of the function that is called with it, which names the function and the model", [], none⟩

/-- 意味: 診断 `parts` のクエリのどれかが自分のテーブル `n` を読み、その列が作成のクエリから分からないこと。更新のクエリが、作成のクエリの作る列のテーブルを読むことと、変換が読み終えた前後の文は除く。 -/
def ownAssumed (n : String) (parts : List PartReport) : Bool :=
  !(parts.any fun q => q.part == .statements && q.converted) &&
    parts.any fun q => q.reads.contains n && !(q.part == .incremental && ((parts.find? (·.part == .create)).bind (·.columns)).isSome)

/-- 意味: 解析器が知らないと述べた関数による妨げのうち、`blocked` が契約を勧めない理由を述べるものを、その理由で述べ直したもの。文は、変換のもの（`Project.blocked?`）である。 -/
def functionElsewhere (blocked : String → Option String) (o : Obstacle) : Obstacle :=
  match o.about with
  | some (.unknown f) => match blocked f with
    | some t => { o with feature := .matter .dependencies, detail := t }
    | none => o
  | _ => o

/-- 意味: クエリか文の診断のうち、契約についての部分を、変換が受け付けるものに合わせたもの。待たない要素が作る関数と、使う前に確かに作られるとは分からない関数には、契約を勧めない。フックが作る関数には、その文を述べる契約を勧める。 -/
def PartReport.steered (blocked : Part → String → Option String) (p : Project) (q : PartReport) : PartReport := { q with
  wanted := (q.wanted.filter fun w => (blocked q.part w.function).isNone).map (Wanted.withDefinition (p.hooked.map fun h => (h.name, h.text)))
  obstacles := q.obstacles.map (functionElsewhere (blocked q.part)) }

/-- 意味: `Project.blocked?`。文の全体の部分では、その関数を呼ぶクエリの部分について先に調べる。クエリの後の文が作る関数は、クエリが呼ぶときには、まだ無い。 -/
def Project.blockedIn? (p : Project) (n : RawNode) (parts : List PartReport) (part : Part) (fn : String) : Option String :=
  (if part == .statements then (parts.filter fun q => q.part != .statements && q.wanted.any (·.function == fn)).findSome? fun q => p.blocked? n q.part fn else none).or (p.blocked? n part fn)

/-- 意味: 診断したクエリと、その前後の文から、ノードの診断を組み立てる。依存についての妨げは、クエリだけから判定する（前後の文の依存は、
`Translate.scriptStep` が確かめる）。プログラムが作るテーブルでは、使っているものとして、契約の相手だけを挙げる（調べた問い合わせは
Flowtract が書いたもので、利用者の SQL ではない）。 -/
def assemble (p : Project) (n : RawNode) (parts : List PartReport) (statements : List Obstacle) : NodeReport :=
  let sort := NodeSort.of n.kind
  let blocked := p.blockedIn? n parts
  let parts := parts.map (·.steered blocked p)
  let statements := statements.map (functionElsewhere (blocked .statements))
  let parts := if n.external.isSome then parts.map fun q => { q with used := q.underContract } else parts
  let read := parts.flatMap (·.reads)
  let models := (p.modelsOf n).filter (!read.contains ·)
  let depends := dependencyObstacles p n (parts.filter (·.part != .statements))
  -- the statements are refused for the same read
  let statements := statements.filter fun o => !depends.any fun d => d.detail == o.detail || (d.feature.ownRead && o.feature.ownRead)
  let found := artifactObstacles n ++ externalObstacles p n ++ depends ++ statements
  let found := found ++ modelObstacles (p.modelMade? n) models parts (found ++ parts.flatMap (·.obstacles))
  let derived := ((parts.find? (·.part == .create)).bind (·.columns)).or ((parts.find? (·.part == .statements)).bind (·.columns))
  { name := n.name, sort, kind := Adapter.kindName n.kind, deps := n.declaredDeps, unread := unread p n parts, beside := unreadBeside p n (parts.filter (·.part != .statements)), models, parts
    own := found
    table := match derived.filter fun t => Schema.wellFormed [t] with
      | some t => some t
      | none => p.nodeMetadata[n.name]?
    given := p.nodeMetadata[n.name]?
    fromMetadata := (p.nodeMetadata[n.name]?).isSome && ((derived.filter fun t => Schema.wellFormed [t]).isNone || ownAssumed n.name parts)
    examined := true }

/-- 題名: どのクエリも読まないテーブルのスキーマが無いことを妨げに挙げるとき、そのテーブルは、ノードの診断が列を要るとするテーブルにも入る

**A table counted as "information missing" is among those whose columns are asked for**, also where the statements beside the query
could not be examined.

変数:
* `p`、`n` — プロジェクトと、そのノード
* `parts`、`statements` — ノードのクエリの診断と、前後の文の妨げ
* `d` — テーブルの完全な名前。例: 前後の文が記録を書くテーブル -/
theorem schemaAsked_needed (p : Project) (n : RawNode) (parts : List PartReport) (statements : List Obstacle) {d : String}
    (h : d ∈ schemaAsked p n ((assemble p n parts statements).parts.filter (·.part != .statements))) :
    d ∈ (assemble p n parts statements).needsColumns := by
  have hb : (assemble p n parts statements).beside = unreadBeside p n ((assemble p n parts statements).parts.filter (·.part != .statements)) := rfl
  have hu : (assemble p n parts statements).unread = unread p n (assemble p n parts statements).parts := rfl
  have hd : (assemble p n parts statements).deps = n.declaredDeps := rfl
  have hm' : ∀ x ∈ (assemble p n parts statements).models, x ∈ p.modelsOf n := fun x hx => (List.mem_filter.1 hx).1
  generalize assemble p n parts statements = r at *
  unfold schemaAsked at h
  replace h := (List.mem_filter.1 h).1
  unfold NodeReport.needsColumns
  rw [List.mem_append, List.mem_append]
  have beside : d ∈ unreadBeside p n (r.parts.filter (·.part != .statements)) → d ∈ r.beside := fun h => hb ▸ h
  split at h
  · exact .inr (beside h)
  rcases List.mem_append.1 h with h | h
  · unfold unread at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨hm, hk⟩ := List.mem_filter.1 h
      simp only [Bool.and_eq_true] at hc hk
      by_cases hl : listed r.parts = true
      · by_cases hr : d ∈ r.parts.flatMap (·.reads)
        · exact .inl (.inl (by unfold NodeReport.reads; rw [ite_eq_left hl]; exact hr))
        · refine .inl (.inr ?_)
          rw [hu]
          unfold unread
          dsimp only
          rw [hl, hc.2, ite_eq_left (by rfl)]
          refine List.mem_filter.2 ⟨hm, ?_⟩
          have hr' : (r.parts.flatMap (·.reads)).contains d = false := by simpa using hr
          simp only [hk, hr', Bool.not_false, Bool.and_true]
      · refine .inl (.inl ?_)
        unfold NodeReport.reads
        rw [ite_eq_right hl, hd]
        refine List.mem_filter.2 ⟨List.mem_eraseDups.1 hm, ?_⟩
        have hx := hk.1.1.2
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at hx ⊢
        exact fun h => hx.2 (hm' d h)
    · cases h
  · exact .inr (beside h)

/-- What a node asks a schema of has none, and no contract names it. -/
theorem schemaAsked_plain {p : Project} {n : RawNode} {parts : List PartReport} {d : String} (h : d ∈ schemaAsked p n parts) :
    (p.schemas[d]?).isNone = true ∧ Translate.isExternal p.contracts d = false := by
  unfold schemaAsked at h
  obtain ⟨h, hk⟩ := List.mem_filter.1 h
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨hl, hs⟩, -⟩ := hk
  refine ⟨hs, ?_⟩
  have key : d ∈ n.declaredDeps → (p.externalsOf n ++ p.modelsOf n).contains d = false → Translate.isExternal p.contracts d = false := by
    intro hd hn
    cases he : Translate.isExternal p.contracts d with
    | false => rfl
    | true =>
      have : d ∈ p.externalsOf n := List.mem_filter.2 ⟨List.mem_eraseDups.2 hd, by simp [he, hl, hs]⟩
      rw [List.contains_iff_mem.2 (List.mem_append_left _ this)] at hn
      cases hn
  have beside : d ∈ unreadBeside p n parts → Translate.isExternal p.contracts d = false := by
    intro h
    unfold unreadBeside at h
    split at h
    · have := (List.mem_filter.1 h).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact key (List.contains_iff_mem.1 this.1.1) this.2
    · cases h
  split at h
  · exact beside h
  rcases List.mem_append.1 h with h | h
  · unfold unread at h
    dsimp only at h
    split at h
    · obtain ⟨hd, hk⟩ := List.mem_filter.1 h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
      exact key (List.mem_eraseDups.1 hd) hk.1.1.2
    · cases h
  · exact beside h

/-- 意味: ノードのクエリのうち、書かれたままのものを解析器に聞くもの。文で送られるノードについて、変換が聞くのは文だけなので、答えを集めるだけの
実行（`Project.collecting`）では聞かない。 -/
def queriesOf (p : Project) (n : RawNode) : List (Part × String) :=
  if p.collecting && !Translate.queryOnly n then [] else partsOf (asked p.contracts n)

/-- 意味: 解析器に聞かないクエリの、診断の代わり。 -/
def PartReport.unasked (part : Part) : PartReport :=
  { part, used := [], basis := .syntaxOnly, reads := [], obstacles := [], converted := false, columns := none }

/-- 意味: `queriesOf` が除いたクエリの、診断の代わり。 -/
def unaskedOf (p : Project) (n : RawNode) : List PartReport :=
  if p.collecting && !Translate.queryOnly n then (partsOf (asked p.contracts n)).map fun x => .unasked x.1 else []

/-- 意味: ノードの診断 `r` の妨げのそれぞれを、`f` で変えたもの。 -/
def NodeReport.mapObstacles (f : Obstacle → Obstacle) (r : NodeReport) : NodeReport :=
  { r with own := r.own.map f, parts := r.parts.map fun q => { q with obstacles := q.obstacles.map f } }

theorem NodeReport.obstacles_map (f : Obstacle → Obstacle) (r : NodeReport) : (r.mapObstacles f).obstacles = r.obstacles.map f := by
  simp [NodeReport.obstacles, NodeReport.mapObstacles, List.map_flatMap, List.flatMap_map]

/-- 意味: 診断 `r` のノードが依存先に宣言したテーブルと、クエリが読むテーブル。自分のテーブルを読めば、それも入る。 -/
def NodeReport.touched (r : NodeReport) : List String := (r.deps ++ r.parts.flatMap (·.reads)).eraseDups

/-- 意味: 診断 `r` のノードが読むテーブルのうち、そのときまでに診断の済んだもの（`done`）に無く、それゆえ渡されたメタデータの列で調べたもの（`known`）。宣言の無い読みで、読む相手が依存の順で後にあるときに起こる。 -/
def tooEarly (p : Project) (done : Std.HashMap String NodeReport) (r : NodeReport) : List String :=
  r.touched.filter fun d => (done[d]?).isNone && d != r.name && (p.look d).isSome && (p.nodeMetadata[d]?).isSome

/-- 意味: 診断 `r` のクエリが読むテーブルと、読むテーブルを挙げられないクエリがあれば、依存先に宣言したもの。列の分からないまま断られた文も、依存先の列で調べられている。 -/
def NodeReport.lookedAt (r : NodeReport) : List String := r.parts.flatMap (·.reads) ++ if listed r.parts then [] else r.deps

/-- 意味: 調べたノードが、`s` のテーブルを使うなら（使うものは `uses`）、そのノード自身も `s` にあること。 -/
def closedUnder (uses : NodeReport → List String) (rs : List NodeReport) (s : Std.HashSet String) : Bool :=
  rs.all fun r => !(r.examined && (uses r).any s.contains) || s.contains r.name

/-- 意味: `s` に、`s` のテーブルを使うノードを、もう増えなくなるまで加えたもの。`fuel` 回で増え終わらなければ、すべてのノードとする。 -/
def spread (uses : NodeReport → List String) (rs : List NodeReport) : (fuel : Nat) → Std.HashSet String → Std.HashSet String
  | 0, _ => Lookup.setOf (rs.map (·.name))
  | n + 1, s => if closedUnder uses rs s then s else
    spread uses rs n (rs.foldl (fun s r => if r.examined && (uses r).any s.contains then s.insert r.name else s) s)

theorem spread_closed (uses : NodeReport → List String) (rs : List NodeReport) (n : Nat) (s : Std.HashSet String) : closedUnder uses rs (spread uses rs n s) = true := by
  induction n generalizing s with
  | zero =>
    refine List.all_eq_true.2 fun r hr => ?_
    simp only [spread, Lookup.setOf_contains, List.contains_iff_mem.2 (List.mem_map_of_mem hr), Bool.or_true]
  | succ n ih =>
    unfold spread
    split
    · assumption
    · exact ih _

theorem spread_keeps {uses : NodeReport → List String} {rs : List NodeReport} {x : String} (hx : x ∈ rs.map (·.name)) (n : Nat) {s : Std.HashSet String} (h : s.contains x = true) :
    (spread uses rs n s).contains x = true := by
  induction n generalizing s with
  | zero => rw [spread, Lookup.setOf_contains, List.contains_iff_mem]; exact hx
  | succ n ih =>
    unfold spread
    split
    · exact h
    · rename_i hc
      refine ih ?_
      clear ih hx hc
      induction rs generalizing s with
      | nil => exact h
      | cons r rs ih =>
        rw [List.foldl_cons]
        split
        · exact ih (by rw [Std.HashSet.contains_insert, h, Bool.or_true])
        · exact ih h

/-- 意味: テーブル `x.1` の列が、渡されたメタデータによると分かっていて、それを使って調べたことの妨げ。`x.2` のノードの妨げの結果である。 -/
def assumedObstacle (x : String × String) : Obstacle :=
  ⟨.matter .assumedColumns, none, .artifact, "the columns of " ++ x.1 ++ " were not known from its SQL alone when this node was examined: they rest on the given metadata" ++
    ". What was found only that way is counted apart; the node is not within the range before the SQL shows the columns", [x.2], none⟩

/-- 意味: 列が分からなくても、テーブルの名前だけから分かる妨げ。 -/
def Obstacle.ofName (o : Obstacle) : Bool :=
  [Matter.dependencies, .previousRead, .unorderedRead, .ownTableMade, .ownTableAbsent, .ownTableUnsure, .metadataView, .unknownTable].any (o.feature == .matter ·)

/-- 意味: ノードの診断 `r` に、テーブル `ds` の列を仮定したことを書いたもの。解析か変換から分かった妨げの根拠は、名前だけから分かるもの（`Obstacle.ofName`）を除いて、仮定した列に基づくものになる。`ds` が空なら、そのまま。 -/
def NodeReport.assuming (r : NodeReport) (ds : List (String × String)) : NodeReport :=
  if ds.isEmpty then r else
  let r := r.mapObstacles fun o => if (o.basis == .analysis || o.basis == .statedType || o.basis == .conversion) && !o.ofName then { o with basis := .assumedColumns } else o
  { r with own := r.own ++ ds.map assumedObstacle }

theorem NodeReport.assuming_name (r : NodeReport) (ds : List (String × String)) : (r.assuming ds).name = r.name := by
  unfold NodeReport.assuming
  split <;> rfl

/-- 題名: 仮の列で調べたノードには、そのテーブルごとに、仮の列で調べたという妨げが必ず挙がる

**Assumed columns never bring a node, or a table that depends on it, within the range**: within means that no obstacle is listed.

変数:
* `r` — 診断
* `ds` — 列を仮定したテーブルと、そうなったもとのノード
* `x` — その 1 つ -/
theorem assumed_told (r : NodeReport) {ds : List (String × String)} {x : String × String} (h : x ∈ ds) : assumedObstacle x ∈ (r.assuming ds).obstacles := by
  unfold NodeReport.assuming
  cases ds with
  | nil => cases h
  | cons y ys => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))

/-- 意味: 列がメタデータによるノードの名前。SQL から列が分からないもの、まだ分からない列で調べたもの、それらを読むもの。 -/
def resting (rs : List NodeReport) : Std.HashSet String :=
  spread (·.touched) rs (rs.length + 1) (Lookup.setOf ((rs.filter fun r => r.fromMetadata || (r.examined && !r.early.isEmpty)).map (·.name)))

/-- 意味: テーブル `d` の列が、契約の無い関数の型に頼っていて、それを使って調べたことの妨げ。`d` のノードの妨げの結果である。 -/
def statedObstacle (d : String) : Obstacle :=
  ⟨.matter .statedColumns, none, .statedType, "the columns of " ++ d ++ ", with which this node was examined, rest on the result type of a function that has no external contract yet, as the statement of the project that makes the function writes it" ++
    ". A contract has to state the same type; the node is not within the range before the contract is declared", [d], none⟩

/-- 意味: ノードの診断 `r` に、列が契約の無い関数の型に頼るテーブル `ds` を使って調べたことを書いたもの。解析か変換から分かった妨げの根拠は、名前だけから分かるものを除いて、
その型によるものになる。`ds` が空なら、そのまま。 -/
def NodeReport.leaningOn (r : NodeReport) (ds : List String) : NodeReport :=
  if ds.isEmpty then r else
  let r := r.mapObstacles fun o => if (o.basis == .analysis || o.basis == .conversion) && !o.ofName then { o with basis := .statedType } else o
  { r with own := r.own ++ ds.map statedObstacle }

/-- 意味: 列が契約の無い関数の型に頼るノードの名前。作成のクエリを、関数を作る文の書いた型で調べて列を得たものと、それらを読むもの。 -/
def leaning (rs : List NodeReport) : Std.HashSet String :=
  spread (·.lookedAt) rs (rs.length + 1) (Lookup.setOf ((rs.filter fun r => r.parts.any fun q => (q.part == .create || q.part == .statements) && q.basis == .statedType && q.columns.isSome).map (·.name)))

/-- 意味: 診断 `r` に、列が契約の無い関数の型に頼るテーブル（`by_` にあるもの。自分のものを除く）と、列がメタデータによるテーブル（`on` にあるものと、`r.early`）を使って調べたことを書いたもの。成果物に欠陥のあるノードは調べていないので、妨げは加えない。 -/
def NodeReport.told (on by_ : Std.HashSet String) (r : NodeReport) : NodeReport :=
  let x := if r.examined then (r.leaningOn (r.lookedAt.eraseDups.filter fun d => by_.contains d && d != r.name)).assuming
    ((r.touched.filter on.contains).map (fun d => (d, d)) ++ (r.early.filter (!on.contains ·)).map (·, r.name)) else r
  { x with rests := on.contains x.name, leans := by_.contains x.name }

/-- 意味: 診断の並びに、メタデータによる列か、契約の無い関数の型に頼る列で調べたことを書いたもの。どのテーブルの列がそうかは、すべての診断から決める。 -/
def assumeAll (rs : List NodeReport) : List NodeReport := rs.map (.told (resting rs) (leaning rs))

theorem NodeReport.assuming_same (r : NodeReport) (ds : List (String × String)) :
    (r.assuming ds).examined = r.examined ∧ (r.assuming ds).fromMetadata = r.fromMetadata ∧ (r.assuming ds).touched = r.touched := by
  unfold NodeReport.assuming
  split
  · exact ⟨rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_⟩
    simp [NodeReport.touched, NodeReport.mapObstacles, List.flatMap_map]

theorem NodeReport.leaningOn_same (r : NodeReport) (ds : List String) :
    (r.leaningOn ds).examined = r.examined ∧ (r.leaningOn ds).fromMetadata = r.fromMetadata ∧ (r.leaningOn ds).touched = r.touched ∧ (r.leaningOn ds).name = r.name ∧
      (r.leaningOn ds).early = r.early := by
  unfold NodeReport.leaningOn
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    simp [NodeReport.touched, NodeReport.mapObstacles, List.flatMap_map]

/-- 題名: 列が契約の無い関数の型に頼るテーブルを使って調べたノードには、そのテーブルごとに、そのことの妨げが必ず挙がる

変数:
* `r` — 診断
* `ds` — そのテーブル
* `d` — その 1 つ -/
theorem stated_told (r : NodeReport) {ds : List String} {d : String} (h : d ∈ ds) : statedObstacle d ∈ (r.leaningOn ds).obstacles := by
  unfold NodeReport.leaningOn
  cases ds with
  | nil => cases h
  | cons y ys => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))

theorem NodeReport.told_name (on by_ : Std.HashSet String) (r : NodeReport) : (r.told on by_).name = r.name := by
  unfold NodeReport.told
  dsimp only
  split
  · exact (NodeReport.assuming_name _ _).trans (r.leaningOn_same _).2.2.2.1
  · rfl

theorem assumeAll_names (rs : List NodeReport) : (assumeAll rs).map (·.name) = rs.map (·.name) := by
  unfold assumeAll
  rw [List.map_map]
  exact List.map_congr_left fun x _ => NodeReport.told_name _ _ x

/-- 意味: `u` が調べたノードなら、その依存先に宣言したテーブルか、クエリの読むテーブルのうち、`v` の列がメタデータによるものであれば、そのことの妨げが `u` にあること。 -/
def Tells (u v : NodeReport) : Prop :=
  u.examined = true → v.fromMetadata = true ∨ v.rests = true → v.name ∈ u.touched →
    ∃ o ∈ u.obstacles, o.feature = .matter .assumedColumns ∧ o.detail = (assumedObstacle (v.name, v.name)).detail

theorem assumeAll_tells {rs : List NodeReport} {u v : NodeReport} (hu : u ∈ assumeAll rs) (hv : v ∈ assumeAll rs) : Tells u v := by
  intro he hm ht
  unfold assumeAll at hu hv
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hu
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
  have on : (resting rs).contains b.name = true := by
    rcases hm with hm | hm
    · refine spread_keeps (List.mem_map_of_mem hb) _ ?_
      rw [Lookup.setOf_contains, List.contains_iff_mem]
      refine List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, ?_⟩, rfl⟩
      have : b.fromMetadata = true := by
        unfold NodeReport.told at hm
        dsimp only at hm
        split at hm
        · rw [(NodeReport.assuming_same _ _).2.1, (b.leaningOn_same _).2.1] at hm; exact hm
        · exact hm
      rw [this, Bool.true_or]
    · unfold NodeReport.told at hm
      dsimp only at hm
      split at hm
      · rw [NodeReport.assuming_name, (b.leaningOn_same _).2.2.2.1] at hm; exact hm
      · exact hm
  rw [NodeReport.told_name] at ht ⊢
  have ha : a.examined = true := by
    unfold NodeReport.told at he
    dsimp only at he
    split at he
    · assumption
    · exact he
  unfold NodeReport.told at ht ⊢
  dsimp only at ht ⊢
  rw [ite_eq_left ha] at ht ⊢
  replace ht := (a.leaningOn_same _).2.2.1 ▸ (NodeReport.assuming_same (a.leaningOn _) _).2.2 ▸ (show b.name ∈ ((a.leaningOn _).assuming _).touched from ht)
  exact ⟨_, assumed_told _ (List.mem_append_left _ (List.mem_map.2 ⟨b.name, List.mem_filter.2 ⟨ht, on⟩, rfl⟩)), rfl, rfl⟩

/-- 題名: 調べたノードが、列がメタデータによるテーブルを使うなら、そのノードのテーブルの列も、メタデータによるとされる -/
theorem assumeAll_spreads {rs : List NodeReport} {u v : NodeReport} (hu : u ∈ assumeAll rs) (hv : v ∈ assumeAll rs)
    (he : u.examined = true) (hm : v.rests = true) (ht : v.name ∈ u.touched) : u.rests = true := by
  unfold assumeAll at hu hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv
  have rest : ∀ x : NodeReport, (NodeReport.told (resting rs) (leaning rs) x).rests = (resting rs).contains x.name := fun x => by
    conv => rhs; rw [← NodeReport.told_name (resting rs) (leaning rs) x]
    rfl
  have hx : a.examined = true ∧ b.name ∈ a.touched := by
    rw [NodeReport.told_name] at ht
    unfold NodeReport.told at he ht
    dsimp only at he ht
    split at he
    · rename_i h
      rw [ite_eq_left h] at ht
      replace ht := (a.leaningOn_same _).2.2.1 ▸ (NodeReport.assuming_same (a.leaningOn _) _).2.2 ▸ (show b.name ∈ ((a.leaningOn _).assuming _).touched from ht)
      exact ⟨h, ht⟩
    · rename_i h; exact absurd he h
  rw [rest] at hm ⊢
  have closed : closedUnder (·.touched) rs (resting rs) = true := spread_closed _ _ _ _
  have := List.all_eq_true.1 closed a ha
  have hany : a.touched.any (resting rs).contains = true := List.any_eq_true.2 ⟨_, hx.2, hm⟩
  rw [hx.1, hany] at this
  simpa using this

/-- 意味: SQL から分かった列と、渡されたメタデータの列が、名前（大文字と小文字は区別しない）か型か順序で違うこと。 -/
def NodeReport.differs (r : NodeReport) : Bool :=
  let shape (t : Schema.Table) := (t.columns.filter (!·.pseudo)).map fun c => (Feature.upper c.name, c.type.name)
  match r.table, r.given with
  | some t, some g => !r.fromMetadata && shape t != shape g
  | _, _ => false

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
  let (requests, parts) := (queriesOf p n).foldl step ([], unaskedOf p n)
  if !requests.isEmpty then .need requests
  else
    match diagnoseStatements p pool done n parts with
    | .need rs => .need rs
    | .done (parts, found) =>
      let r := { assemble p n parts found with left := leftAfter p (leftBefore done n) parts }
      .done { r with early := tooEarly p done r }

/-- 題名: ノードを調べるときに、まだ診断の済んでいないプロジェクトのテーブルを、渡されたメタデータの列で読んだなら、そのテーブルは、残らず記録される

変数:
* `p`、`n` — プロジェクトと、そのノード
* `pool` — 解析器の答え
* `done` — そのときまでに済んだ診断
* `r` — ノードの診断
* `d` — テーブルの名前 -/
theorem early_recorded {p : Project} {pool : Pool} {done : Std.HashMap String NodeReport} {n : RawNode} {r : NodeReport}
    (h : diagnoseNode p pool done n = .done r) {d : String} (hr : ∃ q ∈ r.parts, d ∈ q.reads) (hd : done[d]? = none) (hn : d ≠ n.name)
    (hp : (p.look d).isSome = true) (hm : (p.nodeMetadata[d]?).isSome = true) : d ∈ r.early := by
  unfold diagnoseNode at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      obtain ⟨q, hq, hr⟩ := hr
      refine List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, hr⟩)), ?_⟩
      have hn : (d != n.name) = true := by simpa using hn
      simp only [hd, hp, hm, Option.isNone_none, Bool.true_and, Bool.and_true]
      exact hn

/-- 意味: 診断 `r` が調べたものなら、その前後の文のほかのクエリが読むテーブル `t` のどれについても、`ns` に同じ名前のノードがあり、`t` はその宣言された依存先か、増分クエリの読む自分のテーブルか、
`t` についての妨げが `r` にあるかのどれかであること。 -/
def ReadsTold (p : Project) (ns : List RawNode) (r : NodeReport) : Prop :=
  r.examined = true → ∀ q ∈ r.parts, q.part ≠ .statements → ∀ t ∈ q.reads, ∃ n ∈ ns, n.name = r.name ∧
    (t ∈ n.declaredDeps ∨ (t = n.name ∧ q.part = .incremental) ∨
      ∃ part, ∃ o ∈ r.obstacles, o.feature = (p.reference n part t).feature ∧ o.detail = (p.reference n part t).detail)

theorem diagnoseNode_reads {p : Project} {pool : Pool} {done : Std.HashMap String NodeReport} {n : RawNode} {r : NodeReport}
    (h : diagnoseNode p pool done n = .done r) {ns : List RawNode} (hn : n ∈ ns) : ReadsTold p ns r := by
  unfold diagnoseNode at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  intro _ q hq hs t ht
  refine ⟨n, hn, rfl, ?_⟩
  have hq' := List.mem_filter (p := fun q : PartReport => q.part != .statements).2 ⟨hq, by simpa using hs⟩
  rcases undeclared_told (p := p) (n := n) hq' ht with h | h | ⟨part, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  refine .inr (.inr ⟨part, _, ?_, rfl, rfl⟩)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  exact reference_listed h

/-- 意味: `b` が `a` に妨げを加えたか、妨げの根拠ともとの場所を書き換えただけのものであること。 -/
structure Keeps (a b : NodeReport) : Prop where
  name : b.name = a.name
  examined : b.examined = a.examined
  early : b.early = a.early
  parts : ∀ q ∈ b.parts, ∃ q' ∈ a.parts, q'.part = q.part ∧ q'.reads = q.reads
  obstacles : ∀ o ∈ a.obstacles, ∃ o' ∈ b.obstacles, o'.feature = o.feature ∧ o'.detail = o.detail

theorem Keeps.refl (a : NodeReport) : Keeps a a := ⟨rfl, rfl, rfl, fun q h => ⟨q, h, rfl, rfl⟩, fun o h => ⟨o, h, rfl, rfl⟩⟩

theorem Keeps.trans {a b c : NodeReport} (h : Keeps a b) (k : Keeps b c) : Keeps a c where
  name := k.name.trans h.name
  examined := k.examined.trans h.examined
  early := k.early.trans h.early
  parts q hq := by
    obtain ⟨q1, h1, e1, e2⟩ := k.parts q hq
    obtain ⟨q2, h2, e3, e4⟩ := h.parts q1 h1
    exact ⟨q2, h2, e3.trans e1, e4.trans e2⟩
  obstacles o ho := by
    obtain ⟨o1, h1, e1, e2⟩ := h.obstacles o ho
    obtain ⟨o2, h2, e3, e4⟩ := k.obstacles o1 h1
    exact ⟨o2, h2, e3.trans e1, e4.trans e2⟩

theorem mapObstacles_keeps {f : Obstacle → Obstacle} (hf : ∀ o, (f o).feature = o.feature ∧ (f o).detail = o.detail) (r : NodeReport) : Keeps r (r.mapObstacles f) where
  name := rfl
  examined := rfl
  early := rfl
  parts q hq := by
    obtain ⟨q', h, rfl⟩ := List.mem_map.1 hq
    exact ⟨q', h, rfl, rfl⟩
  obstacles o ho := ⟨f o, by rw [NodeReport.obstacles_map]; exact List.mem_map_of_mem ho, hf o⟩

theorem NodeReport.told_keeps (on by_ : Std.HashSet String) (r : NodeReport) : Keeps r (r.told on by_) := by
  have h' : ∀ ds, Keeps r (r.leaningOn ds) := fun ds => by
    unfold NodeReport.leaningOn
    split
    · exact .refl r
    refine (mapObstacles_keeps (f := _) (fun o => ?_) r).trans ⟨rfl, rfl, rfl, fun q h => ⟨q, h, rfl, rfl⟩, fun o h => ⟨o, ?_, rfl, rfl⟩⟩
    · split <;> exact ⟨rfl, rfl⟩
    · rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
  have h : ∀ (r : NodeReport) ds, Keeps r (r.assuming ds) := fun r ds => by
    unfold NodeReport.assuming
    split
    · exact .refl r
    refine (mapObstacles_keeps (f := _) (fun o => ?_) r).trans ⟨rfl, rfl, rfl, fun q h => ⟨q, h, rfl, rfl⟩, fun o h => ⟨o, ?_, rfl, rfl⟩⟩
    · split <;> exact ⟨rfl, rfl⟩
    · rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
  unfold NodeReport.told
  dsimp only
  split
  · exact ((h' _).trans (h _ _)).trans ⟨rfl, rfl, rfl, fun q h => ⟨q, h, rfl, rfl⟩, fun o h => ⟨o, h, rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, fun q h => ⟨q, h, rfl, rfl⟩, fun o h => ⟨o, h, rfl, rfl⟩⟩

theorem ReadsTold.keeps {p : Project} {ns : List RawNode} {a b : NodeReport} (h : ReadsTold p ns a) (k : Keeps a b) : ReadsTold p ns b := by
  intro he q hq hs t ht
  obtain ⟨q', hq', e1, e2⟩ := k.parts q hq
  obtain ⟨n, hn, hname, hr⟩ := h (k.examined ▸ he) q' hq' (e1 ▸ hs) t (e2 ▸ ht)
  refine ⟨n, hn, hname.trans k.name.symm, hr.imp id (Or.imp (fun h => ⟨h.1, e1 ▸ h.2⟩) ?_)⟩
  rintro ⟨part, o, ho, e3, e4⟩
  obtain ⟨o', ho', e5, e6⟩ := k.obstacles o ho
  exact ⟨part, o', ho', e5.trans e3, e6.trans e4⟩

/-- 意味: 調べたノードの診断が、先に調べたテーブル（`early`）のどれについても、仮の列で調べたという妨げを持つこと。 -/
def EarlyTold (r : NodeReport) : Prop :=
  r.examined = true → ∀ d ∈ r.early, ∃ o ∈ r.obstacles, o.feature = .matter .assumedColumns ∧ o.detail = (assumedObstacle (d, d)).detail

theorem told_early (on by_ : Std.HashSet String) (r : NodeReport) (h : ∀ d ∈ r.early, d ∈ r.touched) : EarlyTold (r.told on by_) := by
  intro he d hd
  rw [(r.told_keeps on by_).examined] at he
  rw [(r.told_keeps on by_).early] at hd
  unfold NodeReport.told
  dsimp only
  rw [ite_eq_left he]
  by_cases hc : on.contains d = true
  · exact ⟨_, assumed_told _ (List.mem_append_left _ (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨h d hd, hc⟩, rfl⟩)), rfl, rfl⟩
  · exact ⟨_, assumed_told _ (List.mem_append_right _ (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, by simpa using hc⟩, rfl⟩)), rfl, rfl⟩

/-- 題名: 調べたノードのクエリが、列が契約の無い関数の型に頼るほかのテーブルを読むなら、そのことの妨げが挙がる -/
theorem told_stated (on by_ : Std.HashSet String) (r : NodeReport) (he : r.examined = true) {q : PartReport} (hq : q ∈ r.parts) {d : String} (hd : d ∈ q.reads) (hb : by_.contains d = true) (hn : d ≠ r.name) :
    ∃ o ∈ (r.told on by_).obstacles, o.feature = .matter .statedColumns ∧ o.detail = (statedObstacle d).detail := by
  have h := stated_told r (ds := r.lookedAt.eraseDups.filter fun d => by_.contains d && d != r.name)
    (List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨q, hq, hd⟩)), by simpa [hb] using hn⟩)
  unfold NodeReport.told
  dsimp only
  rw [ite_eq_left he]
  generalize r.leaningOn _ = x at h ⊢
  generalize List.map _ _ ++ List.map _ _ = l
  show ∃ o ∈ (x.assuming l).obstacles, _
  unfold NodeReport.assuming
  split
  · exact ⟨_, h, rfl, rfl⟩
  · rw [NodeReport.obstacles] at h
    rcases List.mem_append.1 h with h | h
    · refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h)), ?_⟩
      split <;> exact ⟨rfl, rfl⟩
    · obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 h
      refine ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hq, List.mem_map_of_mem h⟩), ?_⟩
      split <;> exact ⟨rfl, rfl⟩

theorem EarlyTold.keeps {a b : NodeReport} (h : EarlyTold a) (k : Keeps a b) : EarlyTold b := by
  intro he d hd
  obtain ⟨o, ho, e1, e2⟩ := h (k.examined ▸ he) d (k.early ▸ hd)
  obtain ⟨o', ho', e3, e4⟩ := k.obstacles o ho
  exact ⟨o', ho', e3.trans e1, e4.trans e2⟩

/-! ## The rounds -/

/-- **Where the scripts of a node wait** after `diagnoseNode` asked for `requests`. The next rounds go on from there (`Paused.next`)
and read the node as a whole again only when a script ends or is refused: every report is one of `diagnoseNode`. Answers are found by the
name of a request, so another request under the same name would give `diagnoseNode` a wrong answer. That is why the requests of the places are
compared as a whole here; for the later ones of the same script see `stopJobs_resume`. That a whole node goes on asking what `diagnoseNode` would
ask is not stated as a theorem.

意味: `diagnoseNode` が要求 `requests` を出したノード `n` の、止まっているスクリプト。作成の文が止まっていればその場所、読み終えていれば、更新と全件更新の文が
止まっている場所。そこで要る要求が `requests` と、名前も入口も内容も同じでなければ「なし」で、次の段もノードを最初から読む。 -/
def pausedAt (p : Project) (pool : Pool) (done : Std.HashMap String NodeReport) (n : RawNode) (requests : List Translate.Request) : Option Paused :=
  if Translate.queryOnly n then none else
  let tables := statementTables p done n
  let env := (Translate.treeDecls (p.visible tables) p.contracts).env
  let desk (responses : List Response) (path : String) : Translate.Desk := ⟨p.descriptors, responses, tables, p.contracts, env, n.name, path, Translate.jobPlaces n path, n.creations, Translate.authored n, n.ordering⟩
  let responses := scriptAnswers pool n.name
  let asked (r : Translate.Request) := (r.id, r.entry, r.payload)
  let sent := if n.kind.computed then { n with contract := [] } else n
  let texts (cols : List String) (path : Adapter.RunPath) : List String := (sent.jobs (sent.destination cols) path).getD []
  let start := GoogleSql.Tree.Scope.start n.name none (Translate.aroundTables n tables)
  let creation := texts [] .create
  let stop (path : String) (s : GoogleSql.Tree.Scope) (texts : List String) : List ((String × Place) × List Translate.Request) :=
    ((stopJobs (desk responses path) 0 s texts).map fun x => ((path, x.1), x.2)).toList
  let found : List ((String × Place) × List Translate.Request) := match stop "create" start creation with
    | [] =>
      match (desk responses "create").jobs 0 start creation with
      | .ok (.read cs s _) =>
        match s.table? n.name with
        | none => []
        | some own =>
          let cols := own.cols.map (·.1)
          let there := GoogleSql.Tree.Scope.start n.name (some own) (Translate.aroundTables n tables)
          if n.kind == .operation then if Translate.keepsOwn n cs then stop "incremental" there creation else []
          else stop "incremental" there (texts cols .incremental) ++
            (if texts cols .refresh = creation then [] else stop "refresh" start (texts cols .refresh))
      | _ => []
    | l => l
  if found.flatMap (fun x => x.2.map asked) = requests.map asked then some ⟨desk, found.map (·.1)⟩ else none

/-- 意味: 診断の途中の状態。診断の終わったノードと、まだのノード（依存の順）、まだのノードのうち、スクリプトが答えを待って止まっているもの。 -/
structure State where
  finished : List NodeReport := []
  done : Std.HashMap String NodeReport := ∅
  waiting : List RawNode
  paused : Std.HashMap String Paused := ∅

/-- 意味: まだのノードを依存の順にたどり、依存先（SQL が名前を挙げるだけのものも、順で前にあれば）の診断が済んでいて答えのそろったものを診断する。足りない
要求を集める。`blocked` は、まだ済んでいないノードの名前。 -/
def advance (p : Project) (pool : Pool) (blocked : Std.HashSet String) : List RawNode → State →
    List Translate.Request → State × List Translate.Request
  | [], s, rs => ({ s with waiting := s.waiting.reverse }, rs)
  | n :: rest, s, rs =>
    if (n.declaredDeps ++ p.mentions.getD n.name []).any blocked.contains then
      advance p pool (blocked.insert n.name) rest { s with waiting := n :: s.waiting } rs
    else match (s.paused[n.name]?).bind (·.next (scriptAnswers pool n.name)) with
    | some (w, more) => advance p pool (blocked.insert n.name) rest { s with waiting := n :: s.waiting, paused := s.paused.insert n.name w } (rs ++ more)
    | none =>
      match diagnoseNode p pool s.done n with
      | .need more => advance p pool (blocked.insert n.name) rest { s with
          waiting := n :: s.waiting
          paused := match pausedAt p pool s.done n more with
            | some w => s.paused.insert n.name w
            | none => s.paused.erase n.name } (rs ++ more)
      | .done r =>
        advance p pool blocked rest { s with finished := r :: s.finished, done := s.done.insert n.name r, paused := s.paused.erase n.name } rs

/-- 意味: 済んだ診断の並び（新しいものが先）で、どの診断も、それより先に済んだ診断の並びとの間に `P` の関係があること。 -/
def EachAfter (P : NodeReport → List NodeReport → Prop) (l : List NodeReport) : Prop :=
  ∀ later a earlier, l = later ++ a :: earlier → P a earlier

theorem EachAfter.cons {P : NodeReport → List NodeReport → Prop} {r : NodeReport} {l : List NodeReport} (hr : P r l) (h : EachAfter P l) :
    EachAfter P (r :: l) := by
  intro later a earlier e
  cases later with
  | nil => cases e; exact hr
  | cons b later => cases e; exact h later a earlier rfl

/-- 意味: 診断の 1 段で、済んだ診断の表 `done` には、済んだ診断の並びにある名前だけが載り、どの診断も、それより先に済んだ診断の表のもとで `diagnoseNode` が出したもののままである。 -/
theorem advance_after {p : Project} {pool : Pool} {P : NodeReport → List NodeReport → Prop} {ns : List RawNode}
    (hP : ∀ n ∈ ns, ∀ done finished r, (∀ d, d ∉ finished.map NodeReport.name → done[d]? = none) → diagnoseNode p pool done n = .done r → P r finished)
    (blocked : Std.HashSet String) (l : List RawNode) (s : State) (rs : List Translate.Request) (hl : ∀ n ∈ l, n ∈ ns)
    (hd : ∀ d, d ∉ s.finished.map NodeReport.name → s.done[d]? = none) (hf : EachAfter P s.finished) :
    (∀ d, d ∉ (advance p pool blocked l s rs).1.finished.map NodeReport.name → (advance p pool blocked l s rs).1.done[d]? = none) ∧
      EachAfter P (advance p pool blocked l s rs).1.finished := by
  induction l generalizing s rs blocked with
  | nil => exact ⟨hd, hf⟩
  | cons n rest ih =>
    have hr := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    unfold advance
    split
    · exact ih _ _ _ hr hd hf
    split
    · exact ih _ _ _ hr hd hf
    split
    · exact ih _ _ _ hr hd hf
    · rename_i r hn
      have hname : r.name = n.name := by
        unfold diagnoseNode at hn
        simp only at hn
        split at hn
        · cases hn
        split at hn
        · cases hn
        cases hn; rfl
      refine ih _ _ _ hr (fun d hm => ?_) (hf.cons (hP n (hl n List.mem_cons_self) _ _ _ hd hn))
      simp only [List.map_cons, List.mem_cons, not_or] at hm
      show (s.done.insert n.name r)[d]? = none
      rw [Std.HashMap.getElem?_insert, ite_eq_right (by simpa [← hname] using fun h => hm.1 h.symm)]
      exact hd d hm.2

/-- 意味: 最初にまとめて求める要求: どのクエリについても、読むテーブルの名前。操作にはクエリが無いが、変換は操作についてもこの要求の答えを求めるので、
変換と同じ要求（`Translate.namesRequests`）を加える。 -/
def firstRequests (p : Project) (nodes : List RawNode) : List Translate.Request :=
  nodes.flatMap fun n => if n.kind == .operation then (Translate.namesRequests p.descriptors [(n, "")]).toOption.getD [] else
    ((partsOf (asked p.contracts n)).filter fun x => x.1 == .create || !p.collecting || Translate.queryOnly n).filterMap fun x =>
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
      · cases hr
      · split at hr
        · cases hr
        · cases hr; rfl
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

/-- 意味: どの段でも、済んだ診断は、まだのノードの診断か、前からのもので、まだのノードは、前からのものである。 -/
theorem advance_all {p : Project} {pool : Pool} {P : NodeReport → Prop} {ns : List RawNode}
    (hP : ∀ n ∈ ns, ∀ done r, diagnoseNode p pool done n = .done r → P r) (blocked : Std.HashSet String) (l : List RawNode) (s : State)
    (rs : List Translate.Request) (hl : ∀ n ∈ l, n ∈ ns) (hw : ∀ n ∈ s.waiting, n ∈ ns) (hf : ∀ r ∈ s.finished, P r) :
    (∀ n ∈ (advance p pool blocked l s rs).1.waiting, n ∈ ns) ∧ ∀ r ∈ (advance p pool blocked l s rs).1.finished, P r := by
  induction l generalizing s rs blocked with
  | nil => exact ⟨fun n hn => hw n (List.mem_reverse.1 hn), hf⟩
  | cons n rest ih =>
    have hr := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    have hn := hl n List.mem_cons_self
    have hw' : ∀ m ∈ n :: s.waiting, m ∈ ns := fun m hm => (List.mem_cons.1 hm).elim (· ▸ hn) (hw m)
    unfold advance
    split
    · exact ih _ _ _ hr hw' hf
    split
    · exact ih _ _ _ hr hw' hf
    split
    · exact ih _ _ _ hr hw' hf
    · rename_i r hd
      exact ih _ _ _ hr hw fun x hx => (List.mem_cons.1 hx).elim (· ▸ hP n hn _ _ hd) (hf x)

end Flowtract.Assess
