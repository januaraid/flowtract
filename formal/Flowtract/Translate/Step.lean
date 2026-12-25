import Flowtract.Translate.Phases
import Flowtract.Translate.Render
import Flowtract.Translate.Scripts
import Flowtract.GoogleSql.Tree.PipelineSim
import Flowtract.GoogleSql.Core.Exact
import Flowtract.GoogleSql.Tree.Mentions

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

Every `need` states `roundsLeft`, an upper bound of the number of further ones: `requestLimit` without the answers given
so far (`step_need`). A round answers at least one request, so the value falls from one `need` to the next and the rounds
end (`rounds_fall`). How many rounds a pipeline takes is not known in advance: what a script asks for depends on its
statements. A `need` whose `roundsLeft` is not smaller than that of the one before is a failure of the tool (5); the shell
checks it.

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
   A wildcard table that a table of the closure belongs to is 4 (`checkWildcards`).
   A dbt seed is an external input; a declaration that contradicts the artifact is 3 (`checkSeeds`).
5. **The kinds of the nodes** (`checkKinds`): a logical or materialized view with an update or a column that is NOT NULL is 4. Other SQL beside the
   query of a view is judged in step 7 (`viewStep`): it is 4 unless it changes neither rows nor columns.
6. **The tables each query mentions** (`roundA`): the declared dependencies and the tables the SQL mentions
   must agree (`Dependency.checkClosure`), otherwise 3. A dependency on a Dataform assertion orders the runs only
   and takes no part. A name of one part in the query of a node of several statements is a temporary table that an earlier
   statement makes; it is left to step 7 (`Mentioned.refs`).
7. **Each node, in dependency order** (`nodeStep`). The request holds the declared schemas, the outputs of the
   nodes before it, and the declarations made of the contracts (`ask`; a declaration that cannot be made
   is 3, one the analyzer does not take is 4). A statement the analyzer rejects is 4 with its message
   verbatim: whether the SQL is invalid or this build does not accept it cannot be told apart. A trap, a
   failure or an unreadable answer is 5. The answer is read as a tree (`Tree.read`) and converted
   (`Tree.Stmt.conv`), so that a node that cannot be handled ends the run at once, with every reason found in it
   (`Tree.Stmt.reasons`); the message says that there can be more.
8. **The whole pipeline** is converted once more, as one value, by `Tree.Pipeline.conv` (`finished`). The result
   of the run is the result of this one function, which the theorems are about. A materialized view whose stored rows could differ
   from its query is 4 (`cachedFault?`).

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
  | .recur _ b st => b.callees ++ st.callees

end Flowtract.GoogleSql.Core

namespace Flowtract.Translate

open Flowtract.Adapter (Json Answer RawNode Content)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Core (SqlType Rel Callee Closure)
open Flowtract.GoogleSql.Tree (ReadRefusal Refusals)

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
  checkWildcards sources tr.closure
  let nodes ← closureNodes content tr.closure
  checkKinds nodes
  let sqls ← nodeSqls nodes
  checkSeeds report.reading.fileTables sources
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

/-! ## The names of the output columns -/

/-- 意味: 出力の列の名前を断る理由。名前が無いか解析器が付けた名前、英数字と `_` 以外を含む名前、BigQuery が表で予約している名前、
大文字と小文字だけが違う重複。 -/
def nameFault? : List String → Option String
  | [] => none
  | n :: ns =>
    if n = "" ∨ n.startsWith "$" then some "an output column has no name of its own"
    else if !isIdent n then some ("the output column name " ++ n ++ " is not an ASCII letter or _ followed by ASCII letters, digits or _ (a limit of Flowtract: the flexible column names of BigQuery, with other characters, are not supported)")
    else if Schema.reservedPrefixes.any ((fold n).startsWith ·) then
      some ("the output column name " ++ n ++ " begins like a name BigQuery reserves")
    else if ns.any (fold · = fold n) then some ("two output columns are named " ++ n ++ " (letter case ignored)")
    else nameFault? ns

/-- 意味: 出力の列を断る理由。名前のほか、テーブルに保存できない型。 -/
def columnFault? (cols : List (String × SqlType)) : Option String :=
  match nameFault? (cols.map (·.1)) with
  | some f => some f
  | none => (cols.find? (!·.2.exists)).map fun c => "the output column " ++ c.1 ++ " has the type " ++ c.2.text ++ ", which BigQuery cannot store"

/-! ## One node -/

/-- 意味: 解析木を得たノード。`tables` は、解析のときに宣言した表。`reads` は、そのうち、文が名前で挙げるもの。参照されない WITH の中の表も含む。`source` は、ノードの処理の木。`notes` は、モデルの外で確かめることの文で、
実行環境の全体についてのもの（`Tree.environmentPremises`）も含む。 -/
structure Done where
  raw : RawNode
  sql : String
  tables : List Schema.Table
  source : GoogleSql.Tree.Stage
  calls : List Callee
  reads : List String
  notes : List String

/-- 意味: ノードのクエリの結果を、テーブルに写し取るもの。 -/
def Done.atReading (d : Done) : Done :=
  match d.source with
  | .single true s => { d with source := .single false s }
  | .cached s => { d with source := .single false s }
  | _ => d

/-- **A target that is a logical view over tables of the pipeline** is read after the tables were built. The model has it as a
last table: the rows of the query of the view, evaluated once, at a time of its own, on the tables the run left. How a row is
returned and how it is stored is the same (`Rel.answer`). That the external inputs the view reads itself are still those of the
run is a premise (`viewReadingPremise`). A view over views stays a view. A target that is a materialized view is always read so.

意味: 対象が、テーブルの上の論理ビューか、マテリアライズドビューであるとき、その対象を、読んだ時点の結果を写し取ったテーブルとしたノードの並び。 -/
def settled (target : String) (ds : List Done) : List Done :=
  if ds.any (!·.source.isView) then ds.map fun d => if d.raw.name = target then d.atReading else d else ds

/-- 意味: 読んだ時点の結果としてモデルに載せる対象のノード `n` について、外部で確認する前提の文。 -/
def targetPremise (n : RawNode) : String :=
  match n.kind with
  | .materializedView => if n.serves = .current then materializedReadingPremise else staleReadingPremise
  | _ => viewReadingPremise

theorem targetPremise_mem (n : RawNode) : targetPremise n ∈ readingTexts := by
  unfold targetPremise readingTexts
  split
  · split <;> simp
  · simp

/-- 意味: 種別 `k` のノードの、1 つの問い合わせ `s` からなる処理。テーブル、論理ビュー、マテリアライズドビューのどれか。 -/
def queryStage (k : Dependency.NodeKind) (s : GoogleSql.Tree.Stmt) : GoogleSql.Tree.Stage :=
  match k with
  | .view => .single true s
  | .materializedView => .cached s
  | _ => .single false s

/-- 意味: 実行の途中の状態。`decls` は、次のノードの文から見える名前。`moved` は、実行の前の状態を持つノードの名前。後のノードは、
その後の内容（`after`）を読む。 -/
structure Progress where
  decls : GoogleSql.Tree.Decls
  tables : List Schema.Table
  moved : List String := []
  done : List Done := []
  needed : List Request := []
  exchanges : List Exchange := []

def Progress.settled (p : Progress) (target : String) : Progress := { p with done := Translate.settled target p.done }

/-- 意味: 後のノードが読む、テーブルの内容の名前。 -/
def now (moved : List String) (n : String) : String := if moved.contains n then GoogleSql.Core.after n else n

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
      match columnFault? cols with
      | some f => stopUnsupported node "SQL" f
      | none => .ok (s, cols, q)

/-- 意味: 文が、実行の前の状態を持つノードを読むなら、その後の内容を読むように名前を替えたもの。 -/
def reading (moved : List String) (q : Rel) (s : GoogleSql.Tree.Stmt) : GoogleSql.Tree.Stmt :=
  if q.tables.any moved.contains then s.rename (now moved) else s

/-- What the look at one node gives.

意味: ノード 1 つを見た結果。`wait` は、まだ要る要求。`done` は、読み終えたノードと、その列と、やり取りの記録。 -/
inductive Looked where
  | wait (requests : List Request)
  | done (d : Done) (cols : List (String × SqlType)) (exchanges : List Exchange)

/-- 意味: 読み終えたノードの後の文から見える宣言。更新するノードには、その後の内容の名前も加わる。 -/
def seen (D : GoogleSql.Tree.Decls) (d : Done) (cols : List (String × SqlType)) : GoogleSql.Tree.Decls :=
  let D := D.add d.raw.name (cols.map (·.1)) (cols.map (·.2))
  if d.source.isUpdate then D.add (GoogleSql.Core.after d.raw.name) (cols.map (·.1)) (cols.map (·.2)) else D

/-- 意味: 1 つのノードを見た後の状態。 -/
def Progress.next (p : Progress) : Looked → Progress
  | .wait rs => { p with needed := p.needed ++ rs }
  | .done d cols ex =>
    { p with
      decls := seen p.decls d cols
      tables := p.tables ++ [outputTable d.raw.name cols]
      moved := if d.source.isUpdate then p.moved ++ [d.raw.name] else p.moved
      done := p.done ++ [d]
      exchanges := p.exchanges ++ ex }

def exchange (sha : ByteArray → String) (r : Request) (payload : ByteArray) : Exchange := ⟨r.id, r.entry.name, sha r.payload, sha payload⟩

/-- A node whose run is one query. The analyzer is given the declared dependencies the SQL mentions (`tables`); one that is declared
and not read is no part of the request. -/
def queryStep (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (f : Fixed) (D : GoogleSql.Tree.Decls)
    (moved : List String) (tables : List Schema.Table) (x : Mentioned) : M Looked :=
  match request ds tables f.contracts x.node.name x.sql with
  | .error e => .error e
  | .ok r =>
    match answerOf ds responses x.node.name r with
    | .error e => .error e
    | .ok none => .ok (.wait [r])
    | .ok (some (m, payload)) =>
      match understood D x.node.name x.sql m with
      | .error e => .error e
      | .ok (s, cols, q) =>
        let reads := (q.tables ++ s.scan.mentions).eraseDups
        if !reads.all ((tables.map (·.table)).contains ·) then
          stopFailed ("node " ++ x.node.name ++ ": the converted query reads a table the analyzer did not list for the statement")
        else .ok (.done ⟨x.node, x.sql, tables, queryStage x.node.kind (reading moved q s), q.callees.eraseDups, reads, GoogleSql.Tree.environmentNotes x.sql m⟩ cols
          [exchange sha x.request x.payload, exchange sha r payload])

/-! ## A node of several statements -/

/-- 意味: 文の並びを順に変換した、それぞれの列と実行計画。断られた文があれば、その理由。 -/
def convertedAll (node : String) : GoogleSql.Tree.Decls → List GoogleSql.Tree.Node → M (List (List (String × SqlType) × Rel))
  | _, [] => .ok []
  | D, x :: xs =>
    match x.stmt.conv D with
    | .error r => stopReasons node (x.stmt.reasons D r)
    | .ok (cols, q) =>
      match convertedAll node (D.add x.name (cols.map (·.1)) (cols.map (·.2))) xs with
      | .error e => .error e
      | .ok rest => .ok ((cols, q) :: rest)

/-- What the nodes of a script are made from.

意味: スクリプトを直すのに渡すもの。

* `path` — 実行の種類
* `texts` — ジョブの文字列
* `before` — 最初の文の前に見えるもの
* `start` — スクリプトの前に分かっていること
* `helpers` — 書いてよい、ほかのテーブル
* `final` — 対象の最後の版の名前
* `dynamic` — 更新の文が `EXECUTE IMMEDIATE` で実行されるときの、その文が読む途中のテーブル
* `own` — 作成の後のテーブル。作成そのもののスクリプトでは「なし」
* `staged` — ツールが既存のテーブルと列を比べる途中のテーブルと、型も比べるかどうか -/
structure Script where
  path : String
  texts : List String
  before : GoogleSql.Tree.Scope
  start : GoogleSql.Tree.Names
  helpers : List String
  final : String
  dynamic : Option String
  own : Option GoogleSql.Tree.ScopeTable
  staged : Option (String × Bool)

/-- 意味: `EXECUTE IMMEDIATE` で実行される文 `c` が、スクリプトの変数を読むこと。そこからは、ツールが渡すもののほかは見えない。 -/
def Script.leaks (w : Script) (c : GoogleSql.Tree.Command) : Bool :=
  w.dynamic.any fun t => c.leaks t (w.before.varTable Adapter.dataformPassed)

/-- With a schema change setting other than IGNORE a difference of the columns stops the update or changes the table, at every run.

意味: ツールが列を比べるとき、途中のテーブルを作る文が在り、途中のテーブルか対象を作る文がどれも、作成の後のテーブルと同じ列を作ること。 -/
def Script.keepsColumns (w : Script) (cs : List GoogleSql.Tree.Command) : Bool :=
  match w.own, w.staged with
  | some own, some (t, types) =>
    (cs.any fun c => c.makes?.any fun m => m.1 == t) &&
      cs.all fun c => c.makes?.all fun m => !(m.1 == t || m.1 == w.before.target) || GoogleSql.Tree.sameColumns types own.cols m.2
  | _, _ => true

/-- 意味: スクリプトの後の対象のテーブルが、作成の後と同じ列に、同じ制限（NOT NULL、長さ）を持つこと。`s` は、最後の文の後に見えるもの。 -/
def Script.keepsLimits (w : Script) (s : GoogleSql.Tree.Scope) : Bool :=
  w.own.all fun own => (s.table? w.before.target).any fun t => decide (t.limited = own.limited)

/-- The message for columns that differ. -/
def Script.columnsText (w : Script) (cs : List GoogleSql.Tree.Command) : String :=
  let names (l : List (String × GoogleSql.Tree.Ty)) : String := ", ".intercalate (l.map (·.1))
  let made := (cs.filterMap (·.makes?)).filter fun m => w.staged.any (·.1 == m.1) || m.1 == w.before.target
  "the columns of the query that creates the table (" ++ names ((w.own.map (·.cols)).getD []) ++
    ") are not those of the query that updates it (" ++ "; ".intercalate (made.map fun m => names m.2) ++
    "): names are compared with letter case, and for dbt the types too. With this schema change setting every such run fails or changes the columns of the table; give both queries the same columns, or set onSchemaChange to IGNORE (dbt: on_schema_change to ignore)"

/-- The message for limits that differ. -/
def Script.limitsText (w : Script) (s : GoogleSql.Tree.Scope) : String :=
  let said (t : Option GoogleSql.Tree.ScopeTable) : String :=
    let ls := (t.map (·.limitTexts)).getD []
    if ls.isEmpty then "none" else ", ".intercalate ls
  "the run leaves the table with other NOT NULL columns, lengths or precisions (" ++ said (s.table? w.before.target) ++ ") than its creation (" ++ said w.own ++
    "), or without the table; write the same limits in the statements that create it"

/-- 意味: スクリプトを、パイプラインの文の並びに直したもの。3 つ目は、最後の文の後に見えるもの。 -/
def Script.read (w : Script) (desk : String → Desk) (sha : ByteArray → String) :
    M (List Request ⊕ (List GoogleSql.Tree.Node × GoogleSql.Tree.Scope × List Exchange)) := do
  match ← (desk w.path).jobs 0 w.before w.texts with
  | .wait rs => .ok (.inl rs)
  | .read cs s ex =>
    if cs.any w.leaks then
      stopUnsupported (desk w.path).node "update" "with onSchemaChange other than IGNORE Dataform sends the update through EXECUTE IMMEDIATE, where the variables of the script are not visible, and a condition of the update reads one"
    else if !w.keepsColumns cs then stopUnsupported (desk w.path).node "schema change" (w.columnsText cs)
    else if !w.keepsLimits s then stopUnsupported (desk w.path).node "update" (w.limitsText s)
    else match GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final cs with
    | .error r => stopReasons (desk w.path).node r
    | .ok (ns, _) => .ok (.inr (ns, s, ex.map fun x => exchange sha x.1 x.2))

/-- 意味: 文の並び `ns` が、スクリプトのジョブの文字列を、文に切り、文ごとの答えを読んで直したもので、`s` が、最後の文の後に見えるもので
あること。`EXECUTE IMMEDIATE` で実行される文は、そこから見えない変数を読まない。作成の後のテーブルが分かっているときは、列の制限が変わらず、
ツールが列を比べるなら、列も変わらない。 -/
def Script.Ends (w : Script) (desk : String → Desk) (ns : List GoogleSql.Tree.Node) (s : GoogleSql.Tree.Scope) : Prop :=
  ∃ cs ms, Jobs (desk w.path) 0 w.before w.texts cs s ∧ GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final cs = .ok (ns, ms) ∧
    cs.any w.leaks = false ∧ w.keepsColumns cs = true ∧ w.keepsLimits s = true

/-- 意味: 文の並び `ns` が、スクリプトを読んで直したものであること（`Script.Ends`）。 -/
def Script.Gives (w : Script) (desk : String → Desk) (ns : List GoogleSql.Tree.Node) : Prop := ∃ s, w.Ends desk ns s

/-- The jobs of a node, or the reason why they cannot be written. -/
def jobsOf (n : RawNode) (columns : List String) (path : Adapter.RunPath) : M (List String) :=
  match n.snapshotFault? columns path with
  | some why => stopUnsupported n.name "update" why
  | none =>
    match n.jobs (n.destination columns) path with
    | some js => .ok js
    | none => stopUnsupported n.name "update" "the statements the tool sends cannot be written from what the artifact declares"

/-- 題名: 更新の文を正確に書けない列を持つ snapshot は、文を作らずに断る

変数:
* `n` — ノード。例: 列 `dbt_valid_to` を出力する `snapshot`
* `columns` — 作られるテーブルの列
* `path` — 実行の種類。例: 増分更新
* `why` — その理由
* `js` — ジョブの文字列の並び -/
theorem snapshot_fault_refused {n : RawNode} {columns : List String} {path : Adapter.RunPath} {why : String}
    (h : n.snapshotFault? columns path = some why) (js : List String) : jobsOf n columns path ≠ .ok js := by
  have h2 : jobsOf n columns path = stopUnsupported n.name "update" why := by
    simp only [jobsOf, h]
  rw [h2]
  unfold stopUnsupported
  intro hj
  cases hj

/-- 意味: 実行の前の状態に応じて変わらないノードの、スクリプト。 -/
def tableScript (n : RawNode) (start : GoogleSql.Tree.Names) (texts : List String) : Script :=
  ⟨"create", texts, .start n.name none, start, n.helpers, n.name, none, none, none⟩

/-- 意味: 更新するノードの、テーブルが無いときのスクリプト。 -/
def createScript (n : RawNode) (start : GoogleSql.Tree.Names) (texts : List String) : Script :=
  ⟨"create", texts, .start n.name none, { start with has := (n.name, false) :: start.has }, n.helpers, GoogleSql.Core.after n.name, none, none, none⟩

/-- 意味: 更新するノードの、テーブルが在るときのスクリプト。`own` は、作成の後のテーブル。 -/
def updateScript (n : RawNode) (start : GoogleSql.Tree.Names) (own : GoogleSql.Tree.ScopeTable) (texts : List String) : Script :=
  let before : GoogleSql.Tree.Scope := .start n.name (some own)
  let names := before.names n.name
  ⟨"incremental", texts, before, ⟨names.cur ++ start.cur, names.has ++ start.has, start.temps, names.types ++ start.types, names.used ++ start.used⟩,
    n.helpers, GoogleSql.Core.after n.name, n.dynamicSource, some own, n.staging?⟩

/-- 意味: 全件更新のスクリプト。テーブルは、在ることも無いこともある。送る文字列が作成のときと同じなら、同じ要求の答えを使う。
`own` は、作成の後のテーブル。 -/
def refreshScript (n : RawNode) (start : GoogleSql.Tree.Names) (own : GoogleSql.Tree.ScopeTable) (created texts : List String) : Script :=
  ⟨if texts = created then "create" else "refresh", texts, .start n.name none, start, n.helpers, GoogleSql.Core.after n.name, none, some own, none⟩

/-- 意味: スクリプトの前に分かっている、依存先の名前。 -/
def startNames (moved deps : List String) : GoogleSql.Tree.Names :=
  let changed := deps.filter moved.contains
  { cur := changed.map fun d => (d, GoogleSql.Core.after d), used := changed.map GoogleSql.Core.after }

/-- 意味: 読み終えたスクリプトのノード。`parts` は、実行の種類ごとの、文から見える宣言と文の並びで、最初のものが作成。列は、作成の
文のうち、ノードのテーブルを作るものの列である。 -/
def scripted (sha : ByteArray → String) (moved : List String) (tables : List Schema.Table) (x : Mentioned) (source : GoogleSql.Tree.Stage)
    (parts : List (GoogleSql.Tree.Decls × List GoogleSql.Tree.Node)) (notes : List String) (ex : List Exchange) : M Looked := do
  let conv ← parts.mapM fun part => convertedAll x.node.name part.1 part.2
  let out := if source.isUpdate then GoogleSql.Core.after x.node.name else x.node.name
  match ((parts.flatMap (·.2)).zip conv.flatten).find? (·.1.name == out) with
  | none => stopFailed ("node " ++ x.node.name ++ ": a script without a statement that makes the table")
  | some (_, cols, _) =>
    let plans := conv.flatten.map (·.2)
    let read := plans.flatMap (·.tables) ++ (parts.flatMap (·.2)).flatMap (·.stmt.scan.mentions)
    let deps := (tables.map (·.table)).filter fun d => read.contains (now moved d)
    .ok (.done ⟨x.node, x.sql, tables, source, (plans.flatMap (·.callees)).eraseDups, deps, notes.eraseDups⟩ cols (exchange sha x.request x.payload :: ex))

/-- 意味: スクリプトの読み取りの、まだ要る要求。 -/
def waiting {α : Type} (l : List (List Request ⊕ α)) : List Request := l.flatMap fun | .inl rs => rs | .inr _ => []

/-- 意味: 全件更新のスクリプト。宣言が許さなければ、無い。 -/
def refreshScripts (n : RawNode) (start : GoogleSql.Tree.Names) (own : GoogleSql.Tree.ScopeTable) (creation columns : List String) (inc : Adapter.RawIncremental) :
    M (List Script) :=
  if inc.fullRefresh = .allowed then (jobsOf n columns .refresh).map fun ts => [refreshScript n start own creation ts] else .ok []

mutual
/-- 意味: 型の中の STRUCT に、NOT NULL の項目があること。 -/
def requiredInside : Schema.ColType → Bool
  | .struct fs => requiredField fs
  | _ => false
/-- 意味: 項目の並びに、NOT NULL の項目があること。項目の型の中も見る。 -/
def requiredField : List Schema.Field → Bool
  | [] => false
  | .mk _ t m :: fs => decide (m = .required) || requiredInside t || requiredField fs
end

/-- 意味: スクリプトの外のテーブルを LIKE、COPY、CLONE の元にしたもののうち、宣言されたスキーマに NOT NULL の列か項目、または、長さや桁の指定のある列を持つ最初の
もの。新しいテーブルはこれらを引き継ぐが、読み取りは、無いものとしている（`GoogleSql.Tree.Scope.inherited`）。 -/
def copiedLimit (tables : List Schema.Table) (s : GoogleSql.Tree.Scope) : Option String :=
  s.copied.findSome? fun name => (tables.find? (·.table == name)).bind fun t =>
    (t.columns.find? fun c => decide (c.mode = .required) || requiredInside c.type || !c.params.isEmpty).map fun c => name ++ ", whose column " ++ c.name

/-- **What a script leaves is what the next one was told.** `own` is the table after its creation: an update reads it as the table that is there
before the run, so that no run may leave another default value.

意味: スクリプトの後に見えるもの `scopes` の確認。LIKE、COPY、CLONE の元の宣言に、引き継がれる制限が無いこと。`own`（作成の後のテーブル）で分かっている
既定の値が、どのスクリプトの後でも同じであること。 -/
def checkScopes (n : RawNode) (tables : List Schema.Table) (own : Option GoogleSql.Tree.ScopeTable) (scopes : List GoogleSql.Tree.Scope) : M Unit :=
  match scopes.findSome? (copiedLimit tables) with
  | some x => stopUnsupported n.name "CREATE TABLE LIKE, COPY or CLONE" ("of " ++ x ++
      " is declared NOT NULL, or with a NOT NULL field, a length or a precision: the new table takes this over. Write the columns of the new table instead")
  | none =>
    match own.bind fun own => scopes.findSome? fun s => (s.table? n.name).bind own.difference with
    | some c => stopUnsupported n.name "update" ("a run leaves another default value of the column " ++ c ++
        " than the creation of the table, so that the next run would not find what was read. Write the same default value in the statements that create the table")
    | none => .ok ()

/-- 意味: 作成の文の並び `c` のうち、テーブルを作るものの列の型が、作成の後に見えるもの `own` の列の型と同じであること。更新の文は、`own` の列の
テーブルを読む。 -/
def madeAs (n : String) (own : GoogleSql.Tree.ScopeTable) (c : List GoogleSql.Tree.Node) : Bool :=
  c.all fun y => y.name != GoogleSql.Core.after n || y.stmt.types == own.cols.filterMap (·.2.sql?)

/-- **The update of a table that exists**: the update and the full refresh are read when the creation is, because the statements
that the tools write name its columns. -/
def updateStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (x : Mentioned)
    (start : GoogleSql.Tree.Names) (creation : List String) (inc : Adapter.RawIncremental) : M Looked := do
  let n := x.node
  let tables := (desk "").tables
  match ← (createScript n start creation).read desk sha with
  | .inl rs => .ok (.wait rs)
  | .inr (c, s, ex) =>
    match s.table? n.name with
    | none => stopFailed ("node " ++ n.name ++ ": its creation leaves no table")
    | some own =>
      if !madeAs n.name own c then stopFailed ("node " ++ n.name ++ ": its creation does not make the columns that are known of it")
      let columns := own.cols.map (·.1)
      let update := updateScript n start own (← jobsOf n columns .incremental)
      let refresh ← refreshScripts n start own creation columns inc
      let read ← (update :: refresh).mapM (·.read desk sha)
      checkScopes n tables (some own) (s :: read.filterMap fun
        | .inr (_, s, _) => some s
        | .inl _ => none)
      if !(waiting read).isEmpty then .ok (.wait (waiting read))
      else
        let seen := D.add n.name columns (own.cols.filterMap (·.2.sql?))
        match read with
        | [.inr (u, s1, ex1)] => scripted sha moved tables x (.update c u none) [(D, c), (seen, u)] (own.limitNotes ++ s.notes ++ s1.notes) (ex ++ ex1)
        | [.inr (u, s1, ex1), .inr (r, s2, ex2)] =>
          scripted sha moved tables x (.update c u (some r)) [(D, c), (seen, u), (D, r)] (own.limitNotes ++ s.notes ++ s1.notes ++ s2.notes) (ex ++ ex1 ++ ex2.filter fun e => !ex.any (·.id == e.id))
        | _ => stopFailed ("node " ++ n.name ++ ": a script was not read")

/-- 意味: Flowtract が決めた、途中のテーブルの名前を、ノードの SQL もプロジェクトも使っていず、プロジェクトのワイルドカードテーブルにも合わないことと、
読むテーブルの列 `columns` に、Flowtract が加える変数と同じ名前（大文字と小文字は区別しない）が無いことの確認。同じ名前なら、変数の位置で列が読まれる。 -/
def namesFree (names columns : List String) (n : RawNode) : M Unit :=
  match n.taken? with
  | some t => stopUnsupported n.name "SQL" ("the text contains " ++ t ++ ", a name that the statements of the tool use")
  | none =>
    match n.helpers.find? fun x => names.any fun s => s == x || Schema.Table.covers ⟨s, []⟩ x with
    | some h => stopUnsupported n.name "update" ("the project has a table " ++ h ++ ", or a wildcard table whose name matches it, and this is the intermediate table of the tool")
    | none =>
      match columns.find? fun c => Adapter.addedVariables.any fun v => v == c.toLower with
      | some c => stopUnsupported n.name "SQL" ("a table the node reads has a column " ++ c ++ ", a name that Flowtract uses for a variable")
      | none => .ok ()

/-- 題名: 途中のテーブルの名前とプロジェクトのテーブルの名前は重ならず、読むテーブルの列は Flowtract が加える変数の名前を持たない -/
theorem namesFree_ok {names columns : List String} {n : RawNode} (h : namesFree names columns n = .ok ()) :
    (∀ x ∈ n.helpers, ∀ s ∈ names, s ≠ x ∧ Schema.Table.covers ⟨s, []⟩ x = false) ∧
      ∀ c ∈ columns, c.toLower ∉ Adapter.addedVariables := by
  unfold namesFree at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hf
      split at h
      · cases h
      · rename_i hv
        refine ⟨fun x hx s hs => ?_, fun c hc hm => ?_⟩
        · have := List.find?_eq_none.1 hf x hx
          simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, not_exists, not_and, not_or, Bool.not_eq_true] at this
          exact this s hs
        · exact List.find?_eq_none.1 hv c hc (List.any_eq_true.2 ⟨_, hm, beq_self_eq_true _⟩)

/-- 意味: プロジェクトのテーブルの名前。 -/
def Fixed.tableNames (f : Fixed) : List String := f.static.content.nodes.map (·.name) ++ f.static.content.sources

/-- **A logical or materialized view with other SQL beside its query.** Its jobs are read as those of a table, that is, as if the query were stored under the
name of the view. They are accepted if nothing but the query is left of them: a statement that writes a table, queries, sets a variable or checks something
gives a node of its own (`GoogleSql.Tree.Command.nodes`); GRANT, REVOKE and an ALTER of descriptions (`Scope.passOver`) and DROP … IF EXISTS of the view before it is
made give none. CREATE TEMP FUNCTION gives none either and is refused here, because BigQuery lets no view use a temporary function. The query is then the
definition of the view, which is computed when the view is read. The columns of a contract are written for a table only. -/
def viewStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (tables : List Schema.Table) (x : Mentioned)
    (start : GoogleSql.Tree.Names) : M Looked := do
  let texts ← jobsOf { x.node with contract := [] } [] .create
  match ← (tableScript x.node start texts).read desk sha with
  | .inl rs => .ok (.wait rs)
  | .inr (ns, s, ex) =>
    if !s.functions.isEmpty then
      stopUnsupported x.node.name "statements around a view"
        ("the statements of the view create the temporary function " ++ ", ".intercalate s.functions ++ "; BigQuery does not let a view use a temporary function")
    else match ns with
    | [c] => scripted sha moved tables x (queryStage x.node.kind c.stmt) [(D, [c])] s.notes ex
    | _ =>
      stopUnsupported x.node.name "statements around a view"
        "what a view shows is computed when it is read, and the SQL sent before and after its query is run when it is created; beside the query of a view only statements that change neither rows nor columns are supported (GRANT, REVOKE, ALTER … SET OPTIONS of descriptions and labels)"

/-- A node that sends more than one query, or that updates its table. The analyzer is given all its declared dependencies. -/
def scriptStep (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (cs : List ContractDecl) (names : List String) (D : GoogleSql.Tree.Decls)
    (moved : List String) (tables : List Schema.Table) (x : Mentioned) : M Looked := do
  let n := x.node
  let desk (path : String) : Desk := ⟨ds, responses, tables, cs, D.env, n.name, path⟩
  namesFree names (tables.flatMap fun t => t.columns.map (·.name)) n
  let start := startNames moved (tables.map (·.table))
  let creation ← jobsOf n [] .create
  match n.incremental with
  | some inc => updateStep sha desk D moved x start creation inc
  | none =>
    if n.kind.computed then viewStep sha desk D moved tables x start
    else
      match ← (tableScript n start creation).read desk sha with
      | .inl rs => .ok (.wait rs)
      | .inr (ns, s, ex) =>
        checkScopes n tables none [s]
        scripted sha moved tables x (.script ns [(n.name, n.name)]) [(D, ns)] s.notes ex

/-- Steps 7 and 8 for one node: skipped while a node it reads is not done; asked for when an answer is missing; otherwise read. -/
def nodeStep (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (f : Fixed) (g : Dependency.Graph)
    (p : Progress) (x : Mentioned) : M Progress :=
  let declared := x.node.declaredDeps.filter (¬ f.external.contains ·)
  let deps := if queryOnly x.node then declared.filter (x.names.filterMap g.resolve).contains else declared
  if !deps.all fun d => p.tables.any (·.table = d) then .ok p
  else
    let tables := deps.filterMap fun d => p.tables.find? (·.table = d)
    (if queryOnly x.node then queryStep sha ds responses f p.decls p.moved tables x
      else scriptStep sha ds responses f.contracts f.tableNames p.decls p.moved tables x).map p.next

/-! ## The result -/

/-- 意味: 閉包が呼ぶ契約。 -/
def usedContracts (cs : List ContractDecl) (done : List Done) : List ContractDecl := cs.filter fun c => done.any (·.calls.contains c.callee)

/-- **The external input tables a premise is stated about.** A dependency may be declared only to order the execution; the pipeline then says
nothing about its table, and a premise about it would be one about a table no SQL reads.

意味: 閉包の文が名前で挙げる、外部の入力テーブル。実行の順序のためだけに宣言されたものは入らない。 -/
def usedInputs (f : Fixed) (done : List Done) : List Schema.Table := f.static.sources.filter fun t => done.any (·.reads.contains t.table)

/-- 意味: 閉包の全体の変換が使う宣言。入力テーブルは、文が名前で挙げるものだけ、契約は、閉包が呼ぶものだけ。 -/
def finalDecls (f : Fixed) (done : List Done) : GoogleSql.Tree.Decls :=
  { treeDecls (usedInputs f done) f.contracts with contracts := (usedContracts f.contracts done).map (·.contract) }

/-- One converted node with what is known of it. -/
def coreNode (sha : ByteArray → String) (d : Done) (x : GoogleSql.Tree.Converted) : CoreNode :=
  { name := d.raw.name
    definitionDigest := sha d.raw.identityText.toUTF8
    kind := Adapter.kindName d.raw.kind
    stage := x.stage
    columns := x.cols
    dependencies := d.raw.declaredDeps
    reads := d.reads
    calls := d.calls
    source := d.source }

/-- 意味: 読んだ成果物のファイル。渡したオプション、名前、内容の SHA-256。 -/
def artifactsOf (r : Adapter.ReadInput) : List (String × String × String) :=
  r.artifacts.flatMap fun a => a.files.map (fun x => (a.option, x.name, x.sha256)) ++ a.texts.map (fun t => (a.option, t.path, t.sha256))

/-- The translation of a finished run, from the converted nodes `cs`. -/
def assembled (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Progress) (cs : List GoogleSql.Tree.Converted) : Delivered :=
  { framework := i.framework
    target := f.static.tr.name
    nodes := List.zipWith (coreNode sha) p.done cs
    inputs := usedInputs f p.done
    contracts := usedContracts f.contracts p.done
    unusedContracts := f.contracts.filter fun c => !p.done.any (·.calls.contains c.callee)
    constants := ⟨i.schemasConstant, f.static.schemasDigest, i.contracts.map (·.1), i.contracts.map (·.2.2)⟩
    ordering := p.done.flatMap fun d => d.raw.ordering.map (⟨d.raw.name, ·⟩)
    bundle := i.bundle
    settings := GoogleSql.Analyzer.settings
    artifacts := artifactsOf i.read
    exchanges := p.exchanges
    warnings := (f.static.report.reading.warnings.filter fun w =>
        w.node.isEmpty || f.static.tr.closure.contains w.node || f.static.tr.sources.contains w.node) ++
      (f.static.report.reading.projectInputs.filter fun t =>
        !(usedInputs f p.done).any (·.table == t) && (usedInputs f p.done).any (·.covers t)).map (fun t =>
        ({ code := "wildcard_covers_input", subject := t, node := t
           confirm := "the name of this table of the project (a dbt seed, or a disabled Dataform table), which the closure does not read by its name, matches a wildcard table the closure reads: confirm that nothing loads or writes it while the closure runs, that no expiration, hook or other setting of it changes its rows meanwhile, and that the rows of the wildcard table with this table satisfy the stated premises" } : Adapter.Warning)) ++
      (f.static.content.nodes.filter fun n => !f.static.tr.closure.contains n.name && (usedInputs f p.done).any (·.covers n.name)).map fun n =>
        ({ code := "wildcard_covers_node", subject := n.name, node := n.name
           confirm := "the name of this node of the project, which is outside the dependency closure, matches a wildcard table the closure reads: confirm that the node does not write its table while the closure runs, and that the rows of the wildcard table with this table satisfy the stated premises" } : Adapter.Warning)
    statementPremises := p.done.flatMap fun d => (d.notes.filter fun t => !GoogleSql.Tree.environmentPremises.contains t).map (d.raw.name, ·)
    readingPremises := (Adapter.outsidePremises f.static.report.reading ++
        GoogleSql.Tree.environmentPremises.filter fun t => p.done.any (·.notes.contains t)) ++
      ((p.done.filter fun d => d.raw.kind.computed && !d.source.isRead).map fun d => targetPremise d.raw)
    notAnalysed := f.static.tr.outside }

/-- 意味: 変換したノードの、出力の列を断る理由。列そのもの（`columnFault?`）のほか、分割かクラスタ化の句が挙げる列が、作成の後の
テーブルに無いこと。列の名前は、大文字と小文字を区別しない。 -/
def outputFault? (f : Fixed) (x : GoogleSql.Tree.Converted) : Option String :=
  match columnFault? x.cols with
  | some t => some t
  | none =>
    ((f.static.content.nodes.find? fun n => n.name == x.name).bind fun n =>
      n.layout.find? fun c => !x.cols.any fun d => fold d.1 == fold c).map fun c =>
        "the table is declared to be partitioned or clustered by " ++ c ++ ", and the table its SQL makes has no column of this name: BigQuery refuses to create it"

theorem outputFault_none {f : Fixed} {x : GoogleSql.Tree.Converted} (h : outputFault? f x = none) : columnFault? x.cols = none := by
  unfold outputFault? at h
  split at h
  · cases h
  · assumption

/-- 意味: 断られなかったノードのテーブルには、分割とクラスタ化の句が挙げる列が、どれも在る。 -/
theorem outputFault_layout {f : Fixed} {x : GoogleSql.Tree.Converted} (h : outputFault? f x = none) {n : RawNode}
    (hn : (f.static.content.nodes.find? fun n => n.name == x.name) = some n) : ∀ c ∈ n.layout, ∃ d ∈ x.cols, fold d.1 = fold c := by
  unfold outputFault? at h
  split at h
  · cases h
  · intro c hc
    simp only [hn, Option.bind_some, Option.map_eq_none_iff] at h
    have h1 := List.find?_eq_none.1 h c hc
    cases hq : (x.cols.any fun d => fold d.1 == fold c) with
    | true =>
      obtain ⟨d, hd, he⟩ := List.any_eq_true.1 hq
      exact ⟨d, hd, by simpa using he⟩
    | false => exact (h1 (by simp only [hq, Bool.not_false])).elim

/-! ### Materialized views inside the closure

A reader may get rows that BigQuery stored, rows it computes again, or both. The model has the computed ones. The two are the same only where
storing changes nothing and computing twice gives the same. -/

/-- 意味: 依存閉包の中のマテリアライズドビューを断る理由。`q` は、論理ビューを開いた後の問い合わせの計画、`cols` は、その列の型。 -/
def cachedReason? (d : Done) (q : Rel) (cols : List SqlType) : Option (String × String) :=
  if !cols.all (·.storedAsIs) then
    some ("materialized view", "a materialized view with a column that holds an array or a FLOAT64 value: a stored NULL array is read as an empty one and a stored -0.0 as 0.0, computed ones are not. Make the node a logical view or a table, leave the column out, or convert a FLOAT64 value, for example to NUMERIC")
  else if !q.callees.isEmpty then
    some ("materialized view", "a materialized view that calls an external function: whether a reader gets the stored answer or a new one is not known. Make the node a table")
  else if q.uses fun f => f.readsClock || f.isOpen then
    some ("materialized view", "a materialized view that uses the current time, or a function of which only facts are known: stored and computed rows can differ. Make the node a logical view or a table, or compute the value in the node that reads it")
  else if d.raw.serves != Adapter.Freshness.current then
    some ("materialized view", "a materialized view inside the closure that may answer with older rows (max_staleness, allow_non_incremental_definition): a node that reads it can combine them with present rows, also where every run creates the view again. Drop the option, or make the node a table or a logical view")
  else none

/-- 意味: 後のノードが問い合わせの代わりに読む計画の並び `vs` に、変換したノード `x` を加えたもの。テーブルなら、変わらない。 -/
def shown (vs : GoogleSql.Core.Views) (x : GoogleSql.Tree.Converted) : GoogleSql.Core.Views :=
  match x.stage with
  | .view q _ | .cached q _ => (x.name, vs.plan q) :: vs
  | _ => vs

/-- 意味: ノードを順にたどり、最初に断られるマテリアライズドビューの、名前と理由。 -/
def cachedFaults : GoogleSql.Core.Views → List Done → List GoogleSql.Tree.Converted → Option (String × String × String)
  | vs, d :: ds, x :: xs =>
    match (match x.stage with | .cached q cols => cachedReason? d (vs.plan q) cols | _ => none) with
    | some t => some (x.name, t)
    | none => cachedFaults (shown vs x) ds xs
  | _, _, _ => none

/-! ### A target that may answer with older rows

A goal speaks of one content of every table. An answer that mixes contents of different moments is covered only if some admissible input yields
it: always, if the view rests on external inputs alone (whatever they contributed is an input), and if it rests on one table of the pipeline whose every
content was left by a complete run. -/

/-- 意味: 名前 `reads` のうちのビューを、それが読むものに開いた、もとのテーブルの名前。`m` は、前のノードのビューについて求めたもの。 -/
def opened (m : List (String × List String)) (reads : List String) : List String := (reads.flatMap fun n => (m.lookup n).getD [n]).eraseDups

/-- 意味: ノードの並びのビューごとの、もとのテーブルの名前。 -/
def viewBases (done : List Done) : List (String × List String) :=
  done.foldl (fun m d => if d.source.isView || d.source.isCached then (d.raw.name, opened m d.reads) :: m else m) []

/-- Batches of a `microbatch` model are written one after another, and SQL beside the query writes more than once.

意味: ノードのテーブルを、1 回の実行が 1 つの文で書くこと。そのとき、どの時点の内容も、最後まで終わった 1 回の実行が残したものである。 -/
def writtenOnce (n : RawNode) : Bool :=
  n.runs.onlyMain && match n.incremental with
    | none => n.kind == .table
    | some inc => match inc.statement with
      | .dbt u => u.declarations.isEmpty
      | .unknown _ => false
      | _ => true

/-- 意味: 古い行を返してよいと宣言された対象のマテリアライズドビュー `d` が、もとのテーブルの、どの時点の内容の組み合わせで答えても、前提を満たすある
入力での結果であると言えるか。もとのテーブルが外部の入力だけか、分割されていないビューの、1 回で書かれるただ 1 つのテーブルであるとき。 -/
def staleCovered (done : List Done) (d : Done) : Bool :=
  let bases := opened (viewBases done) d.reads
  (done.all fun b => !bases.contains b.raw.name) ||
    (d.raw.serves == .older && done.any fun b => bases == [b.raw.name] && writtenOnce b.raw)

/-- 意味: 古い行を返してよい対象のマテリアライズドビューのうち、断るもの。 -/
def staleFault? (done : List Done) : Option Done :=
  done.find? fun d => d.raw.serves != .current && !d.source.isCached && !staleCovered done d

/-- dbt replaces a materialized view through relations named `<view>__dbt_tmp` and `<view>__dbt_backup`, and drops what it finds there.

意味: マテリアライズドビューがあるために変換を断る理由。ノードの名前、特徴、文。`inputs` は、外部の入力テーブルの名前。 -/
def cachedFault? (inputs : List String) (done : List Done) (cs : List GoogleSql.Tree.Converted) : Option (String × String × String) :=
  let names := inputs ++ done.map (·.raw.name)
  match done.findSome? fun d =>
      if d.raw.kind == .materializedView then
        (names.find? fun m => m = d.raw.name ++ "__dbt_tmp" || m = d.raw.name ++ "__dbt_backup").map (d.raw.name, ·)
      else none with
  | some (n, m) => some (n, "materialized view", "the pipeline has a table " ++ m ++ ", a name that dbt uses and drops when it replaces this materialized view. Rename that table")
  | none =>
    match staleFault? done with
    | some d => some (d.raw.name, "materialized view", "a materialized view that may answer with older rows (max_staleness, allow_non_incremental_definition) and rests on tables of the pipeline: an answer can combine contents of different moments that no single run leaves, and a requirement of it speaks of one run. Supported are such a view over external inputs only, and an unpartitioned one over a single table that a run writes with one statement. Drop the option, or make the node a table or a logical view")
    | none => cachedFaults [] done cs

theorem cachedReason?_none {d : Done} {q : Rel} {cols : List SqlType} (h : cachedReason? d q cols = none) :
    cols.all (·.storedAsIs) = true ∧ q.callees = [] ∧ (q.uses fun f => f.readsClock || f.isOpen) = false ∧ d.raw.serves = .current := by
  unfold cachedReason? at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  rename_i h4
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

theorem cachedFaults_none : ∀ {ds : List Done} {xs : List GoogleSql.Tree.Converted} {k : Nat} {vs : GoogleSql.Core.Views} {d : Done} {x : GoogleSql.Tree.Converted}
    {q : Rel} {cols : List SqlType}, cachedFaults vs ds xs = none → ds[k]? = some d → xs[k]? = some x → x.stage = .cached q cols →
    cachedReason? d (((xs.take k).foldl shown vs).plan q) cols = none
  | [], _, _, _, _, _, _, _, _, hd, _, _ => by simp at hd
  | _ :: _, [], _, _, _, _, _, _, _, _, hx, _ => by simp at hx
  | d' :: ds, x' :: xs, 0, vs, d, x, q, cols, h, hd, hx, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hx
    subst hd; subst hx
    simp only [cachedFaults, hs] at h
    split at h
    · cases h
    · rename_i h1; exact h1
  | d' :: ds, x' :: xs, k + 1, vs, d, x, q, cols, h, hd, hx, hs => by
    simp only [cachedFaults] at h
    split at h
    · cases h
    · simp only [List.take_succ_cons, List.foldl_cons]
      exact cachedFaults_none h (by simpa using hd) (by simpa using hx) hs

/-- 題名: 変換が断られなかった依存閉包の中のマテリアライズドビューは、配列か FLOAT64 の値を含む列を持たず、外部の処理も、時刻も、事実だけが分かっている関数も使わず、古い行を返してよいという宣言を持たない

述べていないこと: そのようなマテリアライズドビューについて、BigQuery が保存した行と計算した行が同じであること。

変数:
* `inputs` — 外部の入力テーブルの名前
* `done` — 読み終えたノードの並び
* `cs` — その変換の並び
* `k` — 並びの中の位置
* `d`、`x` — その位置のノードと、その変換
* `q`、`cols` — マテリアライズドビューの問い合わせの計画と、列の型 -/
theorem cachedFault?_sound {inputs : List String} {done : List Done} {cs : List GoogleSql.Tree.Converted} (h : cachedFault? inputs done cs = none)
    {k : Nat} {d : Done} {x : GoogleSql.Tree.Converted} {q : Rel} {cols : List SqlType} (hd : done[k]? = some d) (hx : cs[k]? = some x)
    (hs : x.stage = .cached q cols) :
    cols.all (·.storedAsIs) = true ∧ (((cs.take k).foldl shown []).plan q).callees = [] ∧
      ((((cs.take k).foldl shown []).plan q).uses fun f => f.readsClock || f.isOpen) = false ∧ d.raw.serves = .current := by
  unfold cachedFault? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact cachedReason?_none (cachedFaults_none h hd hx hs)

/-- 題名: 変換が断られなかった、古い行を返してよい対象のマテリアライズドビューは、外部の入力テーブルだけにもとづくか、分割されておらず、1 回の実行が 1 つの文で書くただ 1 つのテーブルにもとづく

述べていないこと: BigQuery の答えが、公式文書の述べる範囲に収まること。

変数:
* `inputs` — 外部の入力テーブルの名前
* `done` — 読み終えたノードの並び
* `cs` — その変換の並び
* `d` — 対象のマテリアライズドビュー
* `b` — もとのテーブルを作るノード -/
theorem cachedFault?_stale {inputs : List String} {done : List Done} {cs : List GoogleSql.Tree.Converted} (h : cachedFault? inputs done cs = none)
    {d : Done} (hd : d ∈ done) (ho : d.raw.serves ≠ .current) (hc : d.source.isCached = false) :
    (∀ b ∈ done, b.raw.name ∉ opened (viewBases done) d.reads) ∨
      (d.raw.serves = .older ∧ ∃ b ∈ done, opened (viewBases done) d.reads = [b.raw.name] ∧ writtenOnce b.raw = true) := by
  unfold cachedFault? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hf
      have h1 := List.find?_eq_none.1 hf d hd
      simp only [hc, Bool.not_false, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq, ho, not_false_eq_true, true_and, Bool.not_eq_true',
        Bool.not_eq_false] at h1
      unfold staleCovered at h1
      simpa using h1

/-- The end of the rounds: the requests still needed, or the conversion of the whole pipeline. -/
def finished (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Progress) : M Delivered :=
  if !p.needed.isEmpty then stopNeed i.responses p.needed
  else if p.done.length ≠ f.static.sqls.length then stopFailed "a node of the closure could be neither converted nor asked for"
  else match GoogleSql.Tree.Stages.conv (finalDecls f p.done) (p.done.map fun d => (d.raw.name, d.source)) f.static.tr.name with
    | .error r => stopReasons f.static.tr.name r
    | .ok cs =>
      match cs.findSome? fun x => (outputFault? f x).map (x.name, ·) with
      | some (n, t) => stopUnsupported n "SQL" t
      | none =>
        match cachedFault? (f.static.sources.map (·.table)) p.done cs with
        | some (n, c, t) => stopUnsupported n c t
        | none =>
          let d := assembled sha i f p cs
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
        match mg.1.foldlM (nodeStep sha ds i.responses f mg.2) ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], [], []⟩ with
        | .error e => .error e
        | .ok p =>
          match finished sha i f (p.settled f.static.tr.name) with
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
