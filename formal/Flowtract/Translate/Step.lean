import Flowtract.Translate.Phases
import Flowtract.Translate.Render
import Flowtract.Translate.Declare
import Flowtract.GoogleSql.Tree.PipelineSim
import Flowtract.GoogleSql.Tree.Obstacles

/-!
# Flowtract.Translate.Step — the operation `translate`, one step at a time

`translate` converts the compiled SQL of one target and of its dependency closure into the formal
model. The pinned analyzer module, which the shell runs, analyses SQL. Everything else — what is asked
of the analyzer, what its answers mean, and the whole judgement with its exit code — is the function
`step` of this file, run as it is by the executable `flowtract-translate`.

`step` is pure and keeps no state. The shell calls it with everything it has: the command line as typed
and the content of the compiled artifacts, the declared schemas and contracts, what it observed of the
analyzer and its runtime, the descriptor set, and the answers to every request so far. `step` answers with
the requests it still needs (`need`) or with the end of the run.

## The number of rounds

Every `need` states `roundsLeft`, an upper bound of the number of further ones: the number of nodes for
the first (the table names of every node), and `nodes − d − 1` when `d` nodes are done, because the
answers finish at least one more. A `need` whose `roundsLeft` is not smaller than that of the one before is
a failure of the tool (5); the shell checks it. That the value falls is described here and not proved.

## The order of the judgement

0. Before the first step the shell asks for the judgement of the command line alone (`proceed?`) and
   obtains the schemas and contracts from the Lean project (`flowtract-model`). A project the generator
   cannot use ends the run there; that end is decided by the shell from the exit code of the generator.
1. **The command line** (`invocation`, `checkHandOver`): wrong use is 2.
2. **The reading of the artifacts**, unchanged (`Adapter.readAnswer`): what `read` refuses is refused here
   with the same outcome.
3. **The analyzer, its runtime and the descriptor set** must be the pinned ones: otherwise 5.
4. **The declared schemas and contracts**: the documents must be readable and have the digest stated for
   them (5: our own program wrote them); a type nested too deeply is 4; declarations must be well formed,
   every external input needs one and no node of the project may have one (3).
5. **The kinds of the nodes** (`checkKinds`): an incremental node, and a view target over a table, are 4.
6. **The tables each query mentions** (`roundA`): the declared dependencies and the tables the SQL mentions
   must agree (`Dependency.checkClosure`), otherwise 3. A dependency on a Dataform assertion orders the runs only
   and takes no part.
7. **Each node, in dependency order** (`nodeStep`). The request holds the declared schemas, the outputs of the
   nodes before it, and the declarations made of the contracts (`ask`; a declaration that cannot be made
   is 3, one the analyzer does not take is 4). A statement the analyzer rejects is 4 with its message
   verbatim: whether the SQL is invalid or this build does not accept it cannot be told apart. A trap, a
   failure or an unreadable answer is 5. The answer is read as a tree (`Tree.read`) and converted
   (`Tree.Stmt.conv`), so that a node that cannot be handled ends the run at once, with every reason found in it
   (`Tree.Stmt.reasons`); the message says that there can be more.
8. **The whole pipeline** is converted once more, as one value, by `Tree.Pipeline.conv` (`finished`). The result
   of the run is the result of this one function, which the theorems are about.

## A dependency that is no table

A model, or a routine that is an external function, can be a declared dependency. The analyzer does not
list it among the tables of the statement. If a contract names it and it is no node of the project, it
is no table to declare; that the statement calls it is checked on the converted query. A model
that a node of the project creates belongs to the closure, and such a node is outside the supported range.

## Resource limits

The limits of the invocation are stated to the shell before anything is started (`proceed?`), with the end of
the run for each (`interruptedFinal`: 5, nothing translated, no file). The memory of the analyzer is
the fixed limit of the pinned runtime, which the option does not change; a smaller limit is refused (3) rather
than ignored. Enforcing the limits is done by the shell and is not proved.

## Proved and trusted

Proved about `step`: `Flowtract.Translate.StepSound`, `Faithful` and `Refusal`. An answer of the analyzer repeats
neither the SQL nor the catalog, so it is matched with its request by the identifier the shell returns with
it, and by nothing else. That the shell sent the bytes of the request, returned those of the answer, and
hands the same answers to every call of a run is trusted (`trustStatements`).
-/

namespace Flowtract.GoogleSql.Core

/-! ### What a plan calls -/

def AggFn.callees : AggFn → List Callee
  | .ext f _ => [f]
  | .of _ a => a.callees
  | _ => []

def WinFn.callees : WinFn → List Callee
  | .ext f _ => [f]
  | .whole a | .frame a .. => a.callees
  | _ => []

/-- 意味: 実行計画が呼ぶ、外部の処理の並び。 -/
def Rel.callees : Rel → List Callee
  | .scan _ | .values .. => []
  | .filter _ q | .project _ q | .unnest _ _ q | .distinct q | .limit _ _ q => q.callees
  | .join _ _ _ _ l r | .union l r => l.callees ++ r.callees
  | .agg _ as q => as.flatMap (·.fn.callees) ++ q.callees
  | .window _ _ f _ q => f.callees ++ q.callees
  | .apply _ _ s q => s.callees ++ q.callees
  | .call f _ _ q | .rowwise f _ _ _ q | .table f _ q => f :: q.callees

end Flowtract.GoogleSql.Core

namespace Flowtract.Translate

open Flowtract.Adapter (Json Answer RawNode Content)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Core (SqlType Rel Callee Closure)
open Flowtract.GoogleSql.Tree (ReadRefusal Refusals)

/-! ## Refusals -/

/-- What a list of reasons does not say. -/
def moreText : String :=
  " There can be more: the first node that cannot be handled ends the run, the nodes after it are not looked at, and what surrounds these places is examined only in part."

/-- 意味: 解析木の読み取りか変換が断った理由のすべてを、実行の終わりにする。対応範囲の外の理由が 1 つでもあれば終了コード 4、
木の不整合だけなら道具の失敗（終了コード 5）。`more` は、木の外で分かった、対応範囲の外の理由。 -/
def stopReasons {α : Type} (node : String) (r : Refusals) (more : List String := []) : M α :=
  let texts := ((r.all.filter (·.kind = .unsupported)).map (·.describe) ++ more).eraseDups
  match texts with
  | [] => stopFailed ("node " ++ node ++ ": " ++ "; ".intercalate (r.all.map (·.describe)).eraseDups)
  | t :: ts =>
    .error (.stopped (.unsupported (.artifact ((t :: ts).map (node, "SQL", ·))))
      ("outside the supported range: " ++ node ++ ": SQL: " ++ "; ".intercalate (t :: ts) ++ "." ++ moreText ++ GoogleSql.unsupportedAdvice))

/-- The analyzer cannot be asked. -/
def stopAsk {α : Type} (node : String) (l : List AskRefusal) : M α :=
  let text := "; ".intercalate (l.map (·.describe))
  if l.any fun | .table (.unknownType ..) => true | .contract (.builtin _) => true | .contract (.sharedModel ..) => true | _ => false then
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

/-- Steps 1 to 5, with the contracts. -/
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
  | .numeric => .numeric | .bignumeric => .bignumeric | .bytes => .bytes | .time => .time | .datetime => .datetime | .interval => .interval | .geography => .geography
  | .range .date => .range .date | .range .datetime => .range .datetime | .range .timestamp => .range .timestamp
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
  | .error r => let x := GoogleSql.Tree.unreadReasons D sql m r; stopReasons node x.1 (nameFault? x.2).toList
  | .ok s =>
    match s.conv D with
    | .error r => stopReasons node (s.reasons D r) (nameFault? (s.output.map (·.1))).toList
    | .ok (cols, q) =>
      match nameFault? (cols.map (·.1)) with
      | some f => stopUnsupported node "SQL" f
      | none =>
        match cols.find? (!·.2.exists) with
        | some c => stopUnsupported node "SQL" ("the output column " ++ c.1 ++ " has the type " ++ c.2.text ++ ", which BigQuery cannot store")
        | none => .ok (s, cols, q)

/-- Steps 7 and 8 for one node: skipped while a node it reads is not done; asked for when its answer is
missing; otherwise read. The analyzer is given the declared dependencies the SQL mentions; one that is declared and not
read is no part of the request. -/
def nodeStep (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (f : Fixed) (g : Dependency.Graph)
    (p : Progress) (x : Mentioned) : M Progress :=
  let deps := (x.node.declaredDeps.filter (¬ f.external.contains ·)).filter (x.names.filterMap g.resolve).contains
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
          else .ok
            { p with
              decls := p.decls.add x.node.name (cols.map (·.1)) (cols.map (·.2))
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
    dependencies := d.raw.declaredDeps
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
    warnings := f.static.report.reading.warnings.filter fun w => w.node.isEmpty || f.static.tr.closure.contains w.node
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

/-! ## The answer of a step -/

/-- 意味: 1 段の答え。解析器への要求（`need`）、`read` の規則による拒否（その結果のまま）、変換の
規則による終了（結果と文）、成功した変換、のいずれか。 -/
inductive StepOutput where
  /-- The requests still needed; never empty. `roundsLeft` is an upper bound of the number
  of further `need` answers of the run once these requests are answered. -/
  | need (requests : List Request) (roundsLeft : Nat)
  /-- The reading refused: the answer of `read`, unchanged. -/
  | refused (answer : Answer)
  /-- The translation ends without a result. -/
  | stopped (outcome : Cli.Outcome) (message : String)
  /-- The translation succeeded. `toFile` says whether an output directory was named. -/
  | done (format : Cli.Format) (toFile : Bool) (result : Delivered)

/-- 意味: 終了の結果（要求のときは「なし」）。終了コードはここから決まる。 -/
def StepOutput.outcome? : StepOutput → Option Cli.Outcome
  | .need _ _ => none
  | .refused a => some a.outcome
  | .stopped o _ => some o
  | .done _ _ _ => some .delivered

/-- **The end of a run, as the shell prints it.** A successful translation is written to
the standard output; in the Lean format the first statement goes to the standard error,
because the standard output is Lean source. With `--out`, the translation is written
instead as the one file `outputFileName` into the named directory (the write is subject
to `Flowtract.Effects.allowed`: the directory is none the invocation reads, and an
existing file is replaced only with `--overwrite yes`), nothing goes to the standard
output and the first statement goes to the standard error. A run that does not end with
exit code 0 writes no file (`final_file_only_on_success`).
Every other end prints one line on the standard error and nothing on the standard
output. `readMessage` is the one-line text of a refusal of the reading, the same text
`flowtract read` prints.

意味: 実行の終わりにシェルが出すもの。成功した変換は標準出力に書く（Lean の形式では、最初の文は
標準エラーに出す）。`--out` があるときは、標準出力の代わりに、指定されたディレクトリの決まった名前の
ファイル 1 つに書き、最初の文は標準エラーに出す。それ以外の終了は、標準エラーに 1 行だけ出し、標準
出力には何も出さない。終了コードが 0 でない実行は、ファイルを書かない。 -/
def StepOutput.final? (readMessage : Answer → String) : StepOutput → Option Final
  | .need _ _ => none
  | .refused a => some ⟨Cli.exitCode a.outcome, "", readMessage a ++ "\n", none⟩
  | .stopped o m => some ⟨Cli.exitCode o, "", m ++ "\n", none⟩
  | .done f true t =>
    some ⟨0, "", t.message ++ "\n",
      some (outputFileName f, match f with
        | .lean => t.render
        | _ => renderJson t.toJson ++ "\n")⟩
  | .done .lean false t => some ⟨0, t.render, t.message ++ "\n", none⟩
  | .done _ false t => some ⟨0, renderJson t.toJson ++ "\n", "", none⟩

/-- 題名: 変換の実行の終わりが書くファイルを持つなら、終了コードは 0 である

A run that does not end with exit code 0 names no file to write.

意味: 終了コードが 0 でない実行は、書くファイルを持たない。 -/
theorem final_file_only_on_success (readMessage : Answer → String) (o : StepOutput) (f : Final)
    (h : o.final? readMessage = some f) (hf : f.file.isSome) : f.exit = 0 := by
  cases o with
  | need => cases h
  | refused a => cases h; cases hf
  | stopped o m => cases h; cases hf
  | done fmt toFile t =>
    cases toFile <;> cases fmt <;> simp only [StepOutput.final?, Option.some.injEq] at h <;>
      subst h <;> first | rfl | cases hf

def Stop.output : Stop → StepOutput
  | .need requests roundsLeft => .need requests roundsLeft
  | .refused answer => .refused answer
  | .stopped outcome message => .stopped outcome message

/-- The end of a run that the command line alone decides, if it decides one. The shell may
ask for it before it starts anything else; `step` makes the same judgement first.

意味: コマンドラインだけで決まる実行の終わり（あれば）。シェルは、ほかの何かを始める前にこれを
求めてよい。`step` も最初に同じ判定をする。 -/
def invocationFault? (options : List (String × String)) : Option StepOutput :=
  match invocation options with
  | .ok _ => none
  | .error o => some o.output

/-- **The judgement of the command line alone, with the limits of the run.** Either the end
of the run (`invocationFault?`), or the limits the shell applies to everything it starts
and the two ends for a run a limit stops.

意味: コマンドラインだけの判定と、実行の上限。実行の終わり（あれば）か、シェルが起動するものすべてに
課す上限と、上限で止めたときの 2 通りの実行の終わり。 -/
def proceed? (options : List (String × String)) : Except StepOutput Proceed :=
  match invocation options with
  | .error o => .error o.output
  | .ok inv =>
    .ok ⟨inv.limits, interruptedFinal inv.limits .time, interruptedFinal inv.limits .memory,
      interruptedFinal inv.limits .memory .buildFailed⟩

/-- **One step of the operation `translate`.** `sha` computes the SHA-256 of bytes, in lower-case hexadecimal.

意味: 操作 `translate` の 1 段。シェルが渡したものから、解析器への次の要求か、実行の終わりを決める。状態を持たず、同じ入力には
同じ答えを返す。 -/
def step (sha : ByteArray → String) (i : StepInput) : StepOutput :=
  match run sha i with
  | .ok (format, toFile, d) => .done format toFile d
  | .error e => e.output

theorem step_done {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}
    (h : step sha i = .done format toFile d) : run sha i = .ok (format, toFile, d) := by
  unfold step at h
  split at h
  · cases h; assumption
  · rename_i e _; cases e <;> cases h

end Flowtract.Translate
