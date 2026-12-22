import Flowtract.Translate
import Flowtract.Translate.Contracts
import Flowtract.Translate.Declare
import Flowtract.GoogleSql.Tree.PipelineSim

/-!
# Flowtract.Translate.Step — the step of `translate`, with the core as its result

The rounds, the reading of the artifacts and the requests for the names of tables are those of
`Flowtract.Translate`. What is different is what happens to a node.

1. The nodes are asked for in the order of their dependencies. The request (`ask`) holds the
   declared schemas, the outputs of the nodes before it, and the declarations made of the contracts.
2. The answer is read as a tree (`Tree.read`) and converted (`Tree.Stmt.conv`), so that a node
   that cannot be handled ends the run at once, with every reason found in it.
3. When every node has its tree, the whole pipeline is converted once more, as one value, by
   `Tree.Pipeline.conv`. **The result of the run is the result of this one function**: the theorem
   about it (`Tree.Pipeline.preserved`) is about what is delivered (`step_preserved`).

## A dependency that is no table

A model, or a routine that is an external function, can be a declared dependency. The analyzer does not
list it among the tables of the statement. If a contract names it and it is no node of the project, it
is no table to declare; that the statement calls it is checked on the converted query. A model
that a node of the project creates belongs to the closure, and such a node is outside the supported range.
-/

namespace Flowtract.GoogleSql.Core

/-! ### What a plan calls -/

def AggFn.callees : AggFn → List Callee
  | .ext f _ => [f]
  | _ => []

def WinFn.callees : WinFn → List Callee
  | .ext f _ => [f]
  | .whole a => a.callees
  | _ => []

/-- 意味: 実行計画が呼ぶ、外部の処理の並び。 -/
def Rel.callees : Rel → List Callee
  | .scan _ | .values .. => []
  | .filter _ q | .project _ q | .unnest _ _ q | .distinct q | .limit _ _ q => q.callees
  | .join _ _ _ _ l r | .union l r => l.callees ++ r.callees
  | .agg _ as q => as.flatMap (·.fn.callees) ++ q.callees
  | .window _ _ f _ q => f.callees ++ q.callees
  | .apply _ _ s q => s.callees ++ q.callees
  | .call f _ _ q | .rowwise f _ _ q | .table f _ q => f :: q.callees

end Flowtract.GoogleSql.Core

namespace Flowtract.Translate.OnCore

open Flowtract.Adapter (Json RawNode Content)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Core (SqlType Rel Callee Closure)
open Flowtract.GoogleSql.Tree (ReadRefusal Refusals)

/-! ## Refusals -/

/-- 意味: 解析木の読み取りか変換が断った理由のすべてを、実行の終わりにする。対応範囲の外の理由が 1 つでもあれば終了コード 4、
木の不整合だけなら道具の失敗（終了コード 5）。 -/
def stopReasons {α : Type} (node : String) (r : Refusals) : M α :=
  let texts := ((r.all.filter (·.kind = .unsupported)).map (·.describe)).eraseDups
  match texts with
  | [] => stopFailed ("node " ++ node ++ ": " ++ "; ".intercalate (r.all.map (·.describe)).eraseDups)
  | t :: ts =>
    .error (.stopped (.unsupported (.artifact ((t :: ts).map (node, "SQL", ·))))
      ("outside the supported range: " ++ node ++ ": SQL: " ++ "; ".intercalate (t :: ts) ++ "." ++ GoogleSql.unsupportedAdvice))

/-- The analyzer cannot be asked. -/
def stopAsk {α : Type} (node : String) (l : List AskRefusal) : M α :=
  let text := "; ".intercalate (l.map (·.describe))
  if l.any fun | .table (.unknownType ..) => true | .contract (.builtin _) => true | _ => false then
    stopUnsupported node "a declaration the analyzer does not take" text
  else stopInput text

/-! ## The contracts of the project -/

/-- 意味: 契約の文書を読み、識別値を計算し直して確かめる。 -/
def contractsOf (sha : ByteArray → String) (i : StepInput) : M (List ContractDecl) :=
  match i.contracts with
  | none => .ok []
  | some (_, doc, digest) =>
    match contractsOfJson doc with
    | .error e =>
      if e = Schema.nestedTooDeeply then stopUnsupported "" "contract" ("a type is nested deeper than " ++ toString Schema.maxDepth ++ " levels")
      else stopFailed ("the document of the contracts cannot be read: " ++ e)
    | .ok cs =>
      if sha ((contractsJson cs).render ++ "\n").toUTF8 ≠ digest then stopFailed "the contracts handed over do not have the digest stated for them"
      else .ok cs

/-- 意味: 名前が、契約の相手の関数かモデルであること。 -/
def isExternal (cs : List ContractDecl) (n : String) : Bool := cs.any fun c => c.callee.fn = n || c.callee.model = some n

/-- 意味: 解析器の答えを見る前に決まること。`external` は、契約が名前を挙げる、表でない依存先（モデルとルーチン）。 -/
structure Fixed where
  static : Static
  contracts : List ContractDecl
  external : List String

/-- Without the dependencies that are no tables. -/
def tablesOnly (external : List String) (n : RawNode) : RawNode := { n with declaredDeps := n.declaredDeps.filter (¬ external.contains ·) }

/-- Steps 1 to 5, as `Flowtract.Translate.static`, with the contracts. -/
def fixed (sha : ByteArray → String) (i : StepInput) : M Fixed := do
  let inv ← invocation i.read.options
  checkHandOver i inv
  let (report, tr) ← targetReading i
  let content := report.reading.extraction.content
  checkBundle sha i
  let (declared, schemasDigest) ← declaredSchemas sha i content
  let cs ← contractsOf sha i
  let external := tr.sources.filter fun n => isExternal cs n && !declared.any (·.table = n)
  let sources ← sourcesOf declared (tr.sources.filter (¬ external.contains ·))
  let nodes ← closureNodes content tr.closure
  checkKinds tr.name nodes
  let sqls ← nodeSqls nodes
  pure ⟨⟨inv, report, tr, schemasDigest, sources, sqls⟩, cs, external⟩

/-- Step 6: round A, and the declared dependencies against the tables the SQL mentions. -/
def prepared (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (f : Fixed) : M (List Mentioned × Dependency.Graph) := do
  checkResponses (f.static.sqls.map (·.1)) responses
  let asked ← namesRequests ds f.static.sqls
  let mentioned ← roundA ds responses f.static.sqls asked
  let content := { f.static.content with nodes := f.static.content.nodes.map (tablesOnly f.external) }
  let g := graphOf sha content mentioned
  if !Dependency.checkClosure g f.static.tr.name f.static.tr.closure then stopInput (closureDiagnosis g f.static.tr.closure)
  pure (mentioned, g)

/-! ## The output of a node, as a table for the nodes after it -/

mutual
def colType : SqlType → Schema.ColType
  | .bool => .bool | .int64 => .int64 | .float64 => .float64 | .string => .string
  | .date => .date | .timestamp => .timestamp | .json => .json
  | .array t => colType t
  | .struct fs => .struct (colFields fs)
def colFields : List (String × SqlType) → List Schema.Field
  | [] => []
  | (n, t) :: fs => .mk n (colType t) (modeOf t) :: colFields fs
def modeOf : SqlType → Schema.Mode
  | .array _ => .repeated
  | _ => .nullable
end

/-- 意味: ノードの出力を、それを読む文の解析のために宣言した表。 -/
def outputTable (name : String) (cols : List (String × SqlType)) : Schema.Table :=
  { table := name, columns := cols.map fun c => { name := c.1, type := colType c.2, mode := modeOf c.2 } }

/-- 意味: 出力の列の名前を断る理由。名前が無いか解析器が付けた名前、英数字と `_` 以外を含む名前、BigQuery が表で予約している名前、
大文字と小文字だけが違う重複。 -/
def nameFault? : List String → Option String
  | [] => none
  | n :: ns =>
    if n = "" ∨ n.startsWith "$" then some "an output column has no name of its own"
    else if !isIdent n then some ("the output column name " ++ n ++ " is not a letter or _ followed by letters, digits or _")
    else if ["_partition", "_table_", "_file_", "_row_timestamp", "__root__", "_colidentifier"].any ((fold n).startsWith ·) then
      some ("the output column name " ++ n ++ " begins like a name BigQuery reserves")
    else if ns.any (fold · = fold n) then some ("two output columns are named " ++ n ++ " (letter case ignored)")
    else nameFault? ns

/-! ## One node -/

/-- 意味: 解析木を得たノード。`tables` は、解析のときに宣言した表。 -/
structure Done where
  raw : RawNode
  sql : String
  tables : List Schema.Table
  stmt : GoogleSql.Tree.Stmt
  columns : List String
  calls : List Callee
  reads : List String

def Done.node (d : Done) : GoogleSql.Tree.Node := ⟨d.raw.name, d.raw.kind == .view, d.stmt⟩

/-- 意味: 実行の途中の状態。`decls` は、次のノードの文から見える名前。 -/
structure Progress where
  decls : GoogleSql.Tree.Decls
  tables : List Schema.Table
  done : List Done := []
  needed : List Request := []
  exchanges : List Exchange := []

/-- The request for the analysis of one node. -/
def request (ds : Descriptors) (tables : List Schema.Table) (cs : List ContractDecl) (node sql : String) : M Request :=
  match ask GoogleSql.Analyzer.settings tables cs sql with
  | .ok m => encodeRequest ds (analyzeId node) .analyze m
  | .error l => stopAsk node l

/-- 意味: 答えを木として読み、変換できることを確かめる。結果は、木、出力の列、実行計画。 -/
def understood (D : GoogleSql.Tree.Decls) (node sql : String) (m : Msg) : M (GoogleSql.Tree.Stmt × List (String × SqlType) × Rel) :=
  match GoogleSql.Tree.read D.env sql m with
  | .error r => stopReasons node r
  | .ok s =>
    match s.conv D with
    | .error r => stopReasons node r
    | .ok (cols, q) =>
      match nameFault? (cols.map (·.1)) with
      | some f => stopUnsupported node "SQL" f
      | none =>
        match cols.find? (!·.2.exists) with
        | some c => stopUnsupported node "SQL" ("the output column " ++ c.1 ++ " has the type " ++ c.2.text ++ ", which BigQuery cannot store")
        | none => .ok (s, cols, q)

/-- Steps 7 and 8 for one node: skipped while a node it reads is not done; asked for when its answer is
missing; otherwise read. -/
def nodeStep (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (f : Fixed) (g : Dependency.Graph)
    (p : Progress) (x : Mentioned) : M Progress :=
  let deps := x.node.declaredDeps.filter (¬ f.external.contains ·)
  if !deps.all fun d => p.tables.any (·.table = d) then .ok p
  else
    let tables := deps.filterMap fun d => p.tables.find? (·.table = d)
    match request ds tables f.contracts x.node.name x.sql with
    | .error e => .error e
    | .ok r =>
      match answerOf ds responses x.node.name r with
      | .error e => .error e
      | .ok none => .ok { p with needed := p.needed ++ [r] }
      | .ok (some (m, payload)) =>
        match understood p.decls x.node.name x.sql m with
        | .error e => .error e
        | .ok (s, cols, q) =>
          if !q.tables.all ((x.names.filterMap g.resolve).contains ·) then
            stopFailed ("node " ++ x.node.name ++ ": the converted query reads a table the analyzer did not list for the statement")
          else match x.node.declaredDeps.find? fun d => f.external.contains d && !q.callees.any (fun c => c.fn = d || c.model = some d) with
            | some d => stopInput ("node " ++ x.node.name ++ " declares the dependency " ++ d ++ ", which its SQL does not call")
            | none => .ok
              { p with
                decls := p.decls.add x.node.name (cols.map (·.2))
                tables := p.tables ++ [outputTable x.node.name cols]
                done := p.done ++ [⟨x.node, x.sql, tables, s, cols.map (·.1), q.callees.eraseDups, q.tables.eraseDups⟩]
                exchanges := p.exchanges ++
                  [⟨x.request.id, x.request.entry.name, sha x.request.payload, sha x.payload⟩, ⟨r.id, r.entry.name, sha r.payload, sha payload⟩] }

/-! ## The result -/

/-- 意味: 閉包が呼ぶ契約。 -/
def usedContracts (cs : List ContractDecl) (done : List Done) : List ContractDecl := cs.filter fun c => done.any (·.calls.contains c.callee)

/-- 意味: 閉包の全体の変換が使う宣言。契約は、閉包が呼ぶものだけ。 -/
def finalDecls (f : Fixed) (done : List Done) : GoogleSql.Tree.Decls :=
  { treeDecls f.static.sources f.contracts with contracts := (usedContracts f.contracts done).map (·.contract) }

/-- One converted node with what is known of it. -/
def coreNode (sha : ByteArray → String) (d : Done) (n : GoogleSql.Core.Node) : CoreNode :=
  { name := d.raw.name
    definitionDigest := sha d.raw.definition.canonical.toUTF8
    kind := Adapter.kindName d.raw.kind
    view := n.isView
    query := match n with | .view q _ | .table q _ => q
    columns := n.cols.zipIdx.map fun x => (d.columns[x.2]?.getD "", x.1)
    reads := d.reads
    calls := d.calls
    stmt := d.stmt }

/-- The translation of a finished run, from the converted closure `cl`. -/
def assembled (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Progress) (cl : Closure) : Delivered :=
  { framework := i.framework
    target := f.static.tr.name
    nodes := List.zipWith (fun d x => coreNode sha d x.2) p.done cl
    inputs := f.static.sources
    contracts := usedContracts f.contracts p.done
    unusedContracts := f.contracts.filter fun c => !p.done.any (·.calls.contains c.callee)
    constants := ⟨i.schemasConstant, f.static.schemasDigest, i.contracts.map (·.1), i.contracts.map (·.2.2)⟩
    ordering := p.done.flatMap fun d => d.raw.ordering.map (⟨d.raw.name, ·⟩)
    bundle := i.bundle
    settings := GoogleSql.Analyzer.settings
    artifacts := i.read.artifacts.flatMap fun a =>
      a.files.map (fun x => (a.option, x.name, x.sha256)) ++ a.texts.map (fun t => (a.option, t.path, t.sha256))
    exchanges := p.exchanges
    warnings := f.static.report.reading.warnings
    readingPremises := Adapter.outsidePremises f.static.report.reading
    notAnalysed := f.static.tr.outside }

/-- The end of the rounds: the requests still needed, or the conversion of the whole pipeline. -/
def finished (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Progress) : M Delivered :=
  if !p.needed.isEmpty then .error (.need p.needed (f.static.sqls.length - p.done.length - 1))
  else if p.done.length ≠ f.static.sqls.length then stopFailed "a node of the closure could be neither converted nor asked for"
  else match GoogleSql.Tree.Pipeline.conv (finalDecls f p.done) (p.done.map (·.node)) f.static.tr.name with
    | .error r => stopReasons f.static.tr.name r
    | .ok cl =>
      let d := assembled sha i f p cl
      if d.Checked then .ok d else stopFailed "the converted pipeline does not pass its own checks"

/-- 意味: 1 段の判定。成功した変換か、それ以外の終わり。 -/
def run (sha : ByteArray → String) (i : StepInput) : M (Cli.Format × Bool × Delivered) :=
  match fixed sha i with
  | .error e => .error e
  | .ok f =>
    match Descriptors.ofFileDescriptorSet i.descriptor with
    | .error e => stopFailed ("the descriptor set cannot be read: " ++ e)
    | .ok ds =>
      match prepared sha ds i.responses f with
      | .error e => .error e
      | .ok mg =>
        match mg.1.foldlM (nodeStep sha ds i.responses f mg.2) ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], []⟩ with
        | .error e => .error e
        | .ok p =>
          match finished sha i f p with
          | .error e => .error e
          | .ok d => .ok (f.static.inv.format, (f.static.inv.get .out).isSome, d)

/-- 意味: 1 段の答え。解析器への要求、`read` の規則による拒否、変換の規則による終了、成功した変換のいずれか。 -/
inductive StepOutput where
  | need (requests : List Request) (roundsLeft : Nat)
  | refused (answer : Adapter.Answer)
  | stopped (outcome : Cli.Outcome) (message : String)
  | done (format : Cli.Format) (toFile : Bool) (result : Delivered)

def outputOf : Stop → StepOutput
  | .need rs n => .need rs n
  | .refused a => .refused a
  | .stopped o m => .stopped o m

/-- **One step of the operation `translate`.** `sha` computes the SHA-256 of bytes, in lower-case hexadecimal.

意味: 操作 `translate` の 1 段。シェルが渡したものから、解析器への次の要求か、実行の終わりを決める。状態を持たず、同じ入力には
同じ答えを返す。 -/
def step (sha : ByteArray → String) (i : StepInput) : StepOutput :=
  match run sha i with
  | .ok (format, toFile, d) => .done format toFile d
  | .error e => outputOf e

theorem step_done {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}
    (h : step sha i = .done format toFile d) : run sha i = .ok (format, toFile, d) := by
  unfold step at h
  split at h
  · cases h; assumption
  · rename_i e _; cases e <;> cases h

end Flowtract.Translate.OnCore
