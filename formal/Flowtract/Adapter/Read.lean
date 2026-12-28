import Flowtract.Adapter.Dataform
import Flowtract.Adapter.Dbt
import Flowtract.Adapter.Copies
import Flowtract.Adapter.Logs
import Flowtract.Adapter.Drawn
import Flowtract.Adapter.OneName
import Flowtract.Ask

/-!
# Flowtract.Adapter.Read — the operation `read`

`flowtract read` reads the official compiled artifacts of a Dataform or dbt project and
answers what was read. This module defines the whole judgement of that operation as one
function, `readAnswer`, from the content the shell hands over (`ReadInput`: the command
line as typed and the content of the files it names) to the outcome and the report. The
product runs this definition as it is; the shell reads files and prints, and decides
nothing.

The order of the judgement, and the exit class of each step:

1. the command line is parsed by `Cli.parse` (usage, 2); `--compiled-incremental` or
   `--compiled-full-refresh` together with `--framework dataform` is a usage error — a
   Dataform artifact holds both queries and rebuilds with its creation query
   (`misapplied`);
2. a combination of framework, dialect and engine that is not supported: unsupported (4);
3. the artifact is missing, unreadable, not JSON, or not recognisable as the artifact of
   a framework: unusable (3). The framework is recognised from the artifact itself — a
   file whose document has `dataformCoreVersion`, a directory with `manifest.json` — never
   taken from the option;
4. the reading rule of the recognised framework is applied; what it finds unusable
   (`Reading.malformed`): unusable (3);
5. the named framework, dialect and engine are compared with the recognised framework and
   with what the artifact says about where it runs (`Cli.combinationOutcome`): a
   disagreement is unusable (3);
6. the defects of the extraction (`problems`: missing SQL, duplicate names, dangling
   dependencies, incomplete declarations of updates, a dependency cycle): unusable (3);
7. what the artifact as a whole declares without formal meaning: unsupported (4);
8. if a target is named: a name that does not denote exactly one node is unusable (3); a
   node in the closure of the target over the declared dependencies for which a required
   compile result was not given (`closureMissing`: a dbt incremental model without the
   compile result of the incremental state or, where its full refresh is allowed, without
   the one of the explicit full refresh) is unusable (3) — a missing required compile
   result is missing input, not an unsupported feature (owner decision, eighth directive);
   anything else outside the supported range in the closure: unsupported (4);
9. otherwise the answer is delivered (0).

This order is **decided by the definition** (`readAnswer`, `judge`) and is the judgement of
the implementer, not a decision of the owner. Two consequences that are not the plain
order "usage, input, unsupported": an unsupported combination (4, step 2) is judged before
the artifact is looked at, so it wins over a missing or broken artifact (3); and what the
artifact as a whole declares without formal meaning (4, step 7) is judged before the
target is resolved, so it wins over a target name that denotes no node (3, step 8). A
usage error (2) always comes first, an unusable artifact (3, steps 3 to 6) always before
anything unsupported in the artifact.

**The format of the answer** (`answerFormat`) is the one `--format` names when the command
line passes `Cli.parse`, and `human` when it does not: an option of a command line that
cannot be parsed is not relied on, so a usage error found by the parser is printed in the
human format even when `--format json` was typed. A usage error found after parsing
(`--compiled-incremental` or `--compiled-full-refresh` with Dataform) is printed in the
named format.

**Exit code 0 of `read` is not a verification.** A delivered answer says that the
artifacts were read and are consistent, and — with a target — that nothing the reading
can see puts its closure outside the supported range. It never says that a verification
was established: `read` analyses no SQL and proves nothing. The first sentence of the
message of every delivered answer says so (`ReadReport.deliveredMessage`), the report
carries the field `verification` with the fixed value `verificationState` (`none`), and
the outside premises of any later verification are listed (`outsidePremises`,
`Reading.warnings`). A `read` without `--target` stays exit code 0 (owner decision,
seventh directive).

**What "required" means** (the implementer's reading of the eighth directive, not
reviewed): a compile result is required for a node when the reading cannot know one of the
queries of that node without it, and it is required *of a request* when that node is in
the dependency closure of the named target — the closure is what a verification is about.
Without `--target` no table is named, nothing is required of the request, and the reading
is delivered (0) with every such model listed as not read as an incremental node, together
with the compile result it lacks. A node outside the closure of the target that lacks a
compile result does not make the request unusable either; it is listed with the other
nodes that were not analysed.

**Without a target, nodes outside the supported range do not prevent a delivered
answer**: the report lists them per node. A project usually has such nodes somewhere, and
whether they matter is decided by the target. In that case **the supported range was not
judged for any table**: the report says so in a field (`ReadReport.rangeJudged` is false)
and in a note (`targetNotes`). With a target, exit code 0 says that nothing the reading
can see puts the closure outside the supported range (`read_delivered`). It never says
that the SQL is supported — the SQL is not analysed — and it is not a verification
result.

**The closure is not everything that determines a table.** It follows the declared
dependencies of the tables' own definitions. Nodes outside it that are not supported
nodes — operations, hooks, tests, tables with statements run before or after their query
— may write a table of the closure; their SQL is not analysed. The target report lists
them (`TargetReport.outside`) and a note says so whenever the list is not empty. They do
not change the outcome: that nothing outside the closure interferes is an outside premise.
An operation inside the closure is part of the model.

Rule for unusable (3) against unsupported (4): unusable is an artifact that does not
describe one well-formed pipeline in the form the reading rules read (broken, incomplete,
inconsistent, of another format); unsupported is an artifact that was read and says
something the formal semantics does not cover.
-/

namespace Flowtract.Adapter

open Flowtract Flowtract.Dependency

/-- 意味: シェルから渡された、JSON のファイル一つ。名前、内容の SHA-256、大きさ、解釈した JSON の
値（解釈できなければ「なし」と、その誤りの文）。 -/
structure FileIn where
  name : String
  sha256 : String
  bytes : Nat
  json : Option Json
  error : String

/-- 意味: シェルから渡された、テキストのファイル一つ（dbt の `compiled/` の下）。相対パス、内容の
SHA-256、大きさ、内容（UTF-8 でなければ「なし」）。 -/
structure TextIn where
  path : String
  sha256 : String
  bytes : Nat
  text : Option String
  error : String

/-- 意味: シェルから渡された、オプション一つが指す成果物。オプションの名前、ディスク上で何で
あったか（`file`、`directory`、`missing`、`unreadable`）、その内容。 -/
structure ArtifactIn where
  option : String
  kind : String
  detail : String
  files : List FileIn
  texts : List TextIn

/-- What the shell hands over: the command line as typed and the content of the artifacts.

意味: シェルが渡すもの全体。打たれたままのコマンドライン（操作の語と、オプションの名前と値の
並び）と、成果物の内容。 -/
structure ReadInput where
  operation : String
  options : List (String × String)
  artifacts : List ArtifactIn
  /-- 意味: 作者が Lean で宣言したスキーマ。前までの実行が残した内容を読むこと（`pastNodes`）を認めるのに使う。操作 `read` には渡されないので、空。 -/
  declared : List Schema.Table := []

/-- 意味: 成果物（ディレクトリ）から、dbt のコンパイル結果一つ分を取り出す。`manifest.json` と
`run_results.json` が無い・JSON として解釈できないことは、欠陥として記録する。 -/
def compiledOf (a : ArtifactIn) : Dbt.Compiled :=
  let label := "--" ++ a.option
  let file (n : String) : Option FileIn := a.files.find? (·.name == n)
  let problem (n : String) : List String :=
    match file n with
    | none => [label ++ ": " ++ n ++ " is missing"]
    | some f => if f.json.isSome then [] else [label ++ ": " ++ n ++ " could not be read as JSON: " ++ f.error]
  { label := label
    manifest := (file "manifest.json").bind (·.json)
    runResults := (file "run_results.json").bind (·.json)
    texts := a.texts.map fun t => (t.path, t.text)
    problems := problem "manifest.json" ++ problem "run_results.json" }

/-- 意味: プロジェクトが作るテーブルとビューの名前と、それを作るものの名前。ノード、ノードのほかに書かれるビュー、ツールが読み込むファイルのテーブル。 -/
def Reading.made (r : Reading) : List (String × String) :=
  r.extraction.content.nodes.map (fun n => (n.name, n.name)) ++ r.pointers ++ r.fileTables.map fun t => (t.name, t.name)

/-- 意味: `Reading.linked` のノード。 -/
def Reading.linkedNodes (r : Reading) (declared : List Schema.Table) : List RawNode :=
  let ws := unsureTables r.made
  let made := (r.extraction.content.nodes.flatMap fun n => n.name :: n.writesBeside.map (·.1)).eraseDups
  let names := (made ++ r.extraction.content.sources).eraseDups
  let byEntry := declaredKeys names r.writers r.extraction.content.nodes
  let procs := knownProcedures names made r.writers
  let unread := (r.writers.flatMap fun w => w.keysUnread names made procs).eraseDups
  let keys := (byEntry.map (·.2)).eraseDups
  let implied := impliedNodes r.extraction.content.sources r.extraction.content.nodes
  let ns := besideNodes (r.fileTables.map (·.name)) r.extraction.content.sources r.writers (linkFunctions
    (drawnNodes r.extraction.content.sources (senders r.writers) declared implied (pastNodes r.extraction.content.sources (senders r.writers) declared implied)))
  let beside := ns.flatMap (·.beside)
  let starts := if byEntry.isEmpty then [] else byEntry.map (·.1) ++ ns.map (·.origin)
  let turns := turnsOf r.writers (edges r.order) starts
  let split := r.writers.map (·.split)
  let calls := r.writers.map (·.called.split)
  ns.map fun m =>
    let n := m.withKeys byEntry unread split beside keys calls r.extraction.content.nodes ((ns.filter (·.remakes)).map (·.name)) turns
    n.withReasons (pointerReasons r.pointers (r.fileTables.map (·.name)) n ++ (unsureReasons ws n ++ quotedReasons n))

/-- 意味: 読み取ったもののノードのそれぞれに、呼ぶ関数を定義する操作の SQL を加え（`linkFunctions`）、待つと宣言されていないノードが作る関数についての
警告（`makerWarnings`）を加えたもの。ノードのほかに書かれるビュー（`Reading.pointers`）と同じ名前のテーブルを作るノードは断り、同じ名前のものを
読むか呼ぶノードには警告を加える。名前の表すものが分からないテーブルが、作るか読むテーブルでありうるノードは断る（`unsureReasons`）。前後の文が書くほかのテーブルを、ノードと外部の入力に加える（`besideNodes`）。プロジェクトの宣言するキーを、ノードに加える（`RawNode.withKeys`）。
SQL に名前のあるテーブルのうち、宣言が無くても順序の決まっているものを、依存先に加える（`impliedNodes`）。前までの実行が残した内容を読むと
作者が宣言したものには、それを表すノードを加える（`pastNodes`。`declared` は、作者の宣言したスキーマ）。順序の決まっていない読み取りにも、見る内容を表すノードを加える（`drawnNodes`）。 -/
def Reading.linked (r : Reading) (declared : List Schema.Table) : Reading :=
  let nodes := r.linkedNodes declared
  { r with extraction := { r.extraction with content := { r.extraction.content with nodes, sources := besideSources r.extraction.content.sources nodes } }
           warnings := r.warnings ++ makerWarnings r.writers r.extraction.content.sources nodes ++
             pointerReads r.pointers r.extraction.content.sources (r.fileTables.map (·.name)) r.extraction.content.nodes }

/-- 題名: ツールがノードのほかに書くビューと同じ名前のテーブルを作るノードは、対応範囲の外とされる

**Two writers of one name inside the project are never resolved by a guess.**

変数:
* `r` — 規則が成果物から作ったもの。例: dbt のコンパイル結果の読み取り
* `declared` — 作者の宣言したスキーマ
* `p` — ノードのほかに書かれるビューの名前と、もとのノード。例: `p.mart.orders` と `p.mart.orders_v2`
* `n` — 読み取ったノード。例: 名前 `p.mart.orders` のモデル -/
theorem pointer_taken_unsupported (r : Reading) (declared : List Schema.Table) (p : String × String) (hp : p ∈ r.pointers) (n : RawNode)
    (hn : n ∈ (r.linked declared).extraction.content.nodes) (h : p.1.toLower = n.name.toLower) : n.unsupported ≠ [] := by
  obtain ⟨n', -, rfl⟩ := List.mem_map.1 hn
  have h1 : sameName p.1 n'.name = true := beq_iff_eq.2 h
  refine List.ne_nil_of_mem ((RawNode.withReasons_unsupported _ _ _).2 (.inr (List.mem_append_left _ (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, ?_⟩, rfl⟩))))
  simp only [RawNode.withKeys, h1, Bool.true_or]

/-- **A node whose name can stand for a table is taken for a writer of it.** Whether it is in the dependency closure makes no difference.

題名: プロジェクトが、名前の表すものが分からないテーブルを作り、その名前が、あるノードの作るか読むテーブルを表しうるなら、そのノードは対応範囲の外とされる

変数:
* `r` — 規則が成果物から作ったもの。例: dbt のコンパイル結果の読み取り
* `declared` — 作者の宣言したスキーマ
* `w` — 作られるテーブルの名前と、それを作るもの。例: `p.raw.order\x73`
* `n` — 読み取ったノード
* `d` — `n` か、`n` が依存すると宣言されたテーブルか、`n` のスクリプトが書いてよい途中のテーブルの名前。例: `p.raw.orders` -/
theorem unsure_writer_unsupported (r : Reading) (declared : List Schema.Table) {w : String × String} (hw : w ∈ r.made) (hu : Schema.unsure w.1 = true) {n : RawNode}
    (hn : n ∈ (r.linked declared).extraction.content.nodes) {d : String} (hd : d = n.name ∨ d ∈ n.declaredDeps ∨ d ∈ n.helpers) (hne : d ≠ w.1)
    (h : Schema.mayStandFor (w.1.toList.map Char.toLower) (d.toList.map Char.toLower) = true) : n.unsupported ≠ [] := by
  obtain ⟨n', -, rfl⟩ := List.mem_map.1 hn
  refine List.ne_nil_of_mem ((RawNode.withReasons_unsupported _ _ _).2 (.inr (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨w, List.mem_filter.2 ⟨hw, hu⟩, List.mem_map.2 ⟨d, List.mem_filter.2 ⟨List.mem_eraseDups.2 ?_, ?_⟩, rfl⟩⟩)))))
  · exact List.mem_cons.2 (hd.imp_right List.mem_append.2)
  · simpa [hne] using h

/-- Recognise the artifact and apply the reading rule of its framework. The framework is
recognised from the artifact, never from the option.

意味: 渡された成果物がどの枠組みのものかを、成果物そのものから見分けて、その枠組みの読み取りの
規則を当てる。ファイルで、その文書に `dataformCoreVersion` があれば Dataform。ディレクトリで、
`manifest.json` があれば dbt。成果物が無い・読めない・JSON でない・どちらとも見分けられない
ときは、理由を返す。`wantIncremental`・`wantFullRefresh` は、呼び出しが `--compiled-incremental`・
`--compiled-full-refresh` を指定したかどうか。指定されたのに渡されていない・ディレクトリでない
ときは、理由を返す（指定されたコンパイル結果を、無いものとして読み進めることはしない）。 -/
def recognise (i : ReadInput) (wantIncremental wantFullRefresh : Bool) : Except String Reading :=
  let second (want : Bool) (opt : String) : Except String (Option Dbt.Compiled) :=
    if want then
      match i.artifacts.find? (·.option == opt) with
      | none => .error ("--" ++ opt ++ ": no artifact was handed over")
      | some b =>
        if b.kind == "directory" then .ok (some (compiledOf b))
        else .error ("--" ++ opt ++ ": not a directory that can be read (" ++ b.kind ++
          (if b.detail == "" then "" else ": " ++ b.detail) ++ ")")
    else .ok none
  match i.artifacts.find? (·.option == "compiled") with
  | none => .error "--compiled: no artifact was handed over"
  | some a =>
    if a.kind == "file" then
      match a.files with
      | [f] =>
        match f.json with
        | none => .error ("--compiled: the file could not be read as JSON: " ++ f.error)
        | some j =>
          if (j.get? "dataformCoreVersion").isSome then .ok ((Dataform.read j).linked i.declared)
          else .error "--compiled: the file is not recognised as a Dataform compile result (no dataformCoreVersion); a dbt compile result is given as a directory"
      | _ => .error "--compiled: exactly one file is expected"
    else if a.kind == "directory" then
      if (a.files.find? (·.name == "manifest.json")).isNone then
        .error "--compiled: the directory has no manifest.json: not recognised as a dbt compile result; a Dataform compile result is given as a file"
      else
        match second wantIncremental "compiled-incremental",
            second wantFullRefresh "compiled-full-refresh" with
        | .error msg, _ => .error msg
        | .ok _, .error msg => .error msg
        | .ok inc, .ok fr => .ok ((Dbt.read (compiledOf a) inc fr).linked i.declared)
    else .error ("--compiled: cannot be read (" ++ a.kind ++
      (if a.detail == "" then "" else ": " ++ a.detail) ++ ")")

/-- 意味: 読み取った内容を受け付けない理由を、文にしたもの。 -/
def AdapterError.describe : AdapterError → String
  | .missingCompiledSql n => "node " ++ n ++ " has no compiled SQL"
  | .duplicateNode n => "the name " ++ n ++ " is used by more than one node"
  | .danglingDependency n d =>
    "node " ++ n ++ " depends on " ++ d ++ ", which is neither a node nor a declared source"
  | .sourceIsNode n => "the name " ++ n ++ " is both a node and a declared source"
  | .missingIncrementalDeclaration n =>
    "incremental node " ++ n ++ " has no declaration of its update"
  | .missingIncrementalQuery n =>
    "incremental node " ++ n ++ " has no compiled incremental query (for dbt: the compile result given with --compiled-incremental has no compiled code for this node; for Dataform: the table has no incrementalQuery, and Dataform would send query in its place, which Flowtract does not supply)"
  | .incrementalOnOtherKind n =>
    "node " ++ n ++ " is not incremental but has a declaration of an incremental update"
  | .noDependencyOrder stuck =>
    "the declared dependencies have a cycle; nodes that cannot be ordered: " ++
      ", ".intercalate stuck

/-- 意味: 対象についての報告。決まった対象の名前、宣言された依存の上での依存閉包（依存先が先）、
閉包が外から受け取る入力（ソース）、閉包の中で対応範囲の外にあるもの、閉包の外にあって対応して
いるノードでないもの。 -/
structure TargetReport where
  name : String
  closure : List String
  sources : List String
  unsupported : List (String × String × String)
  /-- 意味: 閉包の外にあるノードのうち、対応しているノードでないもの（`outsideUnanalysed`）。
  その SQL は解析していないので、閉包の中のテーブルに書き込むかどうかは分からない。 -/
  outside : List (String × String × String)
  /-- 意味: 閉包の中の増分更新のノードのうち、与えられた 2 つのコンパイル結果のコンパイル済み
  コードが同じもの（dbt）。分岐（`is_incremental()`）を持たないモデルでは正当にそうなる。分岐を
  持つモデルでそうなるのは、2 つ目のコンパイル結果が増分の状態でコンパイルされていないときで
  ある。どちらであるかは成果物からは分からない（どちらがどの状態かは呼び出し側の申告）。判定は
  変えない。 -/
  sameBranches : List String
  deriving DecidableEq, Repr

/-- 意味: `unmodifiedPremise` が、外部で確認するよう求めること。 -/
def unmodifiedAsks : List Ask :=
  [
    { en := "The compiled artifacts are the unmodified output of the official CLI for the project that is run, compiled with the settings with which it is run (Dataform: the settings of the project and every override of them, compilation variables among them; dbt: the variables, the target and the flags, except that the result given with --compiled-full-refresh is compiled with the full-refresh flag on purpose)."
      ja := "コンパイル済み成果物は、実行されるプロジェクトについての公式 CLI の無改変の出力であり、実行と同じ設定でコンパイルされている（Dataform では、プロジェクトの設定と、コンパイル変数などの上書きのすべて。dbt では、変数、target、フラグ。ただし、--compiled-full-refresh で渡す結果は、全件更新のフラグを付けてコンパイルしたものである）。" } ]

/-- 意味: 成果物が、実行されるプロジェクトの公式のコンパイル結果そのもので、実行と同じ設定でコンパイルされたことを、外部で確認する前提として述べる文。 -/
def unmodifiedPremise : String := Ask.full unmodifiedAsks

/-- 意味: `noInterferencePremise` が、外部で確認するよう求めること。 -/
def noInterferenceAsks : List Ask :=
  [
    { en := "Nothing outside the dependency closure (another action, hook or operation, another project, a manual change) writes or alters a table of the closure, sets a masking on its columns, or creates, replaces, alters or drops a function, a procedure or a model that the SQL of the closure uses, directly or through another function. Excepted are a function, a procedure or a model that an external contract describes and that the closure does not make itself, and every one that the SQL reaches only through such a one, with or without a contract of its own: for these, only the next condition is asked."
      ja := "依存閉包の外の何物も（ほかのアクション、フック、操作、ほかのプロジェクト、手作業の変更）、依存閉包の表に書き込んだり、それを変えたり、その列にマスキングを設定したりせず、依存閉包の SQL が、直接に、またはほかの関数を通して使う関数、手続き、モデルを作ったり、置き換えたり、変えたり、消したりもしない。ただし、外部契約が述べ、依存閉包が自分で作らない関数、手続き、モデルと、SQL がそれらを通してだけ使うもの（それ自身の契約の有無によらない）は除く。これらについては、次の条件だけを求める。"
      more := "With a masking, a later statement would read other values than were written. An input that somebody made outside the project as a view or an external table over what this run writes counts as written by the run. Entries of the project outside the closure whose text names an input table or such an object in a way that can change it are listed as warnings."
      moreJa := "マスキングがあると、後の文が、書かれたものと違う値を読む。入力が、この実行の書くものを見せるビューか外部テーブルとして、プロジェクトの外で作ってあれば、この実行が書くのと同じである。プロジェクトの、依存閉包の外の要素のうち、読む入力テーブルか、これらのものを変えうることが文に書かれているものは、警告に挙がる。" },
    { en := "A function, a procedure or a model that an external contract describes and that the closure does not make itself is there before every run of the closure, the first included, and nothing creates, replaces, alters or drops it, or one that the SQL reaches only through it, during a run or while a view of the closure is read. Every version of it that a run or such a reading meets satisfies the contract: the columns and types of its results and whatever else the contract promises. A function that a hook makes before the models of every run (dbt: on-run-start) need not be there before the run, and that hook may create or replace it then; the premise that names the function and its hook asks that the hook does."
      ja := "外部契約が述べ、依存閉包が自分で作らない関数、手続き、モデルは、初回を含むどの実行の前からも在り、実行の間と、依存閉包のビューを読む間は、何物も、それと、SQL がそれを通してだけ使うものを、作ったり、置き換えたり、変えたり、消したりしない。実行かビューの読み取りが使うどの版も、契約を満たす（結果の列と型と、契約が約束するほかのすべて）。フックが、どの実行でもモデルより先に作る関数（dbt の on-run-start）は、実行の前から在る必要がなく、そのフックが、そこで作ったり置き換えたりしてよい。フックが作ることは、その関数とフックを名指しする前提が求める。"
      more := "Between runs it may be replaced, for example when a model is trained again: a proof holds for every behaviour that the contract permits, chosen anew in every run, and no contract promises equal results in two runs."
      moreJa := "実行と実行の間に置き換えるのは、かまわない（モデルの再学習など）。証明は、契約の許すどの振る舞いについても成り立ち、振る舞いは実行ごとに別でよい。2 つの実行の結果が等しいことを約束する契約は無い。" } ]

/-- 意味: 依存閉包の外から干渉が無いことを、外部で確認する前提として述べる文。 -/
def noInterferencePremise : String := Ask.full noInterferenceAsks

/-- 意味: `standardStatementsPremise` が、外部で確認するよう求めること。 -/
def standardStatementsAsks : List Ask :=
  [
    { en := "The framework creates and updates the tables with exactly the statements that Flowtract writes for the declared settings: the same texts, order and division into jobs, including the statements before and after the query of a node. It sends each of these jobs once; it does not send a job again that has ended normally."
      ja := "フレームワークは、宣言された設定について Flowtract が書く文で、ちょうどそのとおりに表を作成・更新する。文の内容、順序、ジョブへの分け方が同じで、ノードの問合せの前後の文も含む。どのジョブも送るのは 1 回で、普通に終わったジョブをもう一度送ることは無い。"
      more := "The compiled artifacts hold the queries and the declared settings, not these statements. Flowtract verifies what the statements do; that the framework sends them was compared with a finite number of runs of the examined versions, and is not proved."
      moreJa := "コンパイル済み成果物にあるのは、問合せと宣言された設定であり、これらの文ではない。Flowtract は、これらの文が行うことを検証する。フレームワークがこれらの文を送ることは、調べた版の有限回の実行と比べたことであり、証明したことではない。" },
    { en := "A table of the closure that is there before the run has the partitioning and the clustering that the settings of its node declare, none where they declare none. This matters where Dataform replaces the table, and where a statement around the query of an incremental run drops, renames or converts one of its columns."
      ja := "依存閉包のテーブルが実行の前からあれば、その分割とクラスタ化は、ノードの設定が宣言するものと同じである（宣言が無ければ、どちらも無い）。関係するのは、Dataform がテーブルを置き換えるときと、増分の実行の、クエリの前後の文が、そのテーブルの列を消すか、名前を変えるか、別の型にするときである。"
      more := "Dataform replaces a table with CREATE OR REPLACE TABLE, which BigQuery refuses when the partitioning differs. After a change of these settings the table has to be dropped once. Where dbt replaces the table, this needs no confirmation: dbt-bigquery compares both itself (is_replaceable) and drops a table that differs before it creates it again (read in its version " ++ Studied.Product.dbtBigquery.version ++ "). A node that reads the table without a declared order can fail in between; the premise about that reading then asks for this confirmation. One change it does not notice: from a partitioning by day to one by integer ranges on the same column; after that the table has to be dropped once as well. An incremental run of either tool leaves the partitioning and the clustering as they are: after a change of the settings without a full refresh, BigQuery refuses to drop, rename or convert a column by which the table is still partitioned or clustered."
      moreJa := "Dataform は、CREATE OR REPLACE TABLE でテーブルを置き換える。分割が違うと、BigQuery はそれを拒む。この設定を変えた後は、テーブルを 1 度消す必要がある。dbt がテーブルを置き換えるときは、確認は要らない。dbt-bigquery が自分で両方を比べ（is_replaceable）、違うテーブルを消してから作り直す（版 " ++ Studied.Product.dbtBigquery.version ++ " で読んだこと）。順序を宣言せずにそのテーブルを読むノードは、その間に失敗しうる。そのときは、その読み取りについての前提が、この確認を求める。ただし、日ごとの分割を、同じ列の整数の範囲での分割に変えたことには気づかない。そのときは、テーブルを 1 度消す必要がある。どちらのツールでも、増分の実行は、分割とクラスタ化を元のまま残す。設定を変えた後に全体を作り直していなければ、まだ分割かクラスタ化に使われている列を消すこと、名前を変えること、別の型にすることを、BigQuery は拒む。" } ]

/-- 意味: `ownMacrosPremise` が、外部で確認するよう求めること。 -/
def ownMacrosAsks : List Ask :=
  [
    { en := "dbt: the macros that the warnings of this run name (macro_may_replace_builtin) leave the statements that Flowtract writes for the declared settings as they are; one that defines a materialization of its own makes its tables as their contracts state."
      ja := "dbt：この実行の警告（macro_may_replace_builtin）が挙げるマクロは、宣言された設定について Flowtract が書く文を変えない。独自のマテリアライゼーションを定めるマクロは、その契約のとおりに表を作る。"
      more := "Flowtract reads the body of no macro. The warnings name the macros of the project and of its packages that have the name of a built-in one or define a materialization."
      moreJa := "Flowtract は、マクロの本体を読まない。警告が挙げるのは、プロジェクトとそのパッケージのマクロのうち、組み込みのマクロと同じ名前のものと、マテリアライゼーションを定めるものである。" } ]

/-- 意味: dbt で、組み込みのマクロに取って代わりうるマクロが、フレームワークの送る文を変えないという前提の文。そのようなマクロがあるときだけ挙げる。 -/
def ownMacrosPremise : String := Ask.full ownMacrosAsks

/-- 意味: 組み込みのマクロに取って代わりうるマクロが、成果物にあるか。 -/
def Reading.ownMacros (r : Reading) : Bool := r.warnings.any (·.code == "macro_may_replace_builtin")

/-- 意味: フレームワークが、Flowtract が成果物から書いた文をそのまま送ることを、外部で確認する前提として述べる文。 -/
def standardStatementsPremise : String := Ask.full standardStatementsAsks

/-- 意味: `retryPremise` が、外部で確認するよう求めること。 -/
def retryAsks : List Ask :=
  [
    { en := "When a job of several statements stops part way, it is not sent again: the statements already carried out would be carried out twice (Dataform can repeat the script of a table after an internal error of BigQuery and with --action-retry-limit; dbt can repeat a job with job_retries)."
      ja := "複数の文からなるジョブが途中で止まったとき、同じジョブを送り直すことは無い。途中までの文がすでに実行されていて、二度実行されることになるからである（Dataform は、BigQuery の内部エラーの後と --action-retry-limit で、表のスクリプトを送り直すことがある。dbt は、job_retries でジョブを送り直すことがある）。" } ]

/-- 意味: 途中で止まったジョブが送り直されないことを、外部で確認する前提として述べる文。1 つの文だけを送るノードには、当たらない。 -/
def retryPremise : String := Ask.full retryAsks

/-- What Dataform does beside the statements that are written here when it compares columns: read in `buildIncrementalSchemaChangeTasks` of version 3.2.1.

意味: `emptyTablePremise` が、外部で確認するよう求めること。 -/
def emptyTableAsks : List Ask :=
  [
    { en := "Dataform, with onSchemaChange other than IGNORE: a table that is there before the run has its columns under exactly the names the SQL gives them, letter case included, and it is not partitioned by the time of ingestion."
      ja := "Dataform で、onSchemaChange が IGNORE でないとき、実行の前に在るテーブルの列の名前は、SQL の作る列の名前と、大文字と小文字も含めて同じである。そのテーブルは、取り込みの時刻で分割したものではない。"
      more := "Dataform compares the names with letter case, although BigQuery finds a column without it. If the table has ID where the SQL makes id, the update fails with FAIL and EXTEND; with SYNCHRONIZE Dataform drops ID and adds id, which is NULL in every row that was there. BigQuery lists the hidden column _PARTITIONTIME of a table partitioned by the time of ingestion as well, and Dataform takes it for a column that the SQL does not make. Read in Dataform " ++ Studied.Product.dataform.version ++ "."
      moreJa := "BigQuery は、列を、大文字と小文字を区別せずに見つけるが、Dataform は、名前を、区別して比べる。SQL が id を作り、テーブルに ID が在れば、FAIL と EXTEND では、更新は失敗する。SYNCHRONIZE では、Dataform は、ID を消して id を足し、前から在る行の id は、どれも NULL になる。取り込みの時刻で分割したテーブルでは、BigQuery は、隠れた列 _PARTITIONTIME も挙げるので、Dataform は、SQL の作らない列とみなす。Dataform " ++ Studied.Product.dataform.version ++ " のソースで読んだことである。" },
    { en := "Dataform, with onSchemaChange other than IGNORE: an incremental run creates for a moment, in the dataset of the table, an empty table <table>_df_temp_<16 random hexadecimal digits>_empty and reads INFORMATION_SCHEMA.COLUMNS there. The account may create, read and drop such a table, and nothing else uses a table of this name."
      ja := "Dataform で、onSchemaChange が IGNORE でないとき、増分の実行は、テーブルのデータセットに、空のテーブル <テーブル>_df_temp_<16 桁の不規則な十六進数>_empty を一時的に作り、そこの INFORMATION_SCHEMA.COLUMNS を読む。実行するアカウントは、そのようなテーブルを作り、読み、消すことができ、ほかの何もこの名前のテーブルを使わない。"
      more := "Dataform replaces a table that has this name, and drops it. After an error in the script it drops the table too; a script that is cancelled can leave it behind. While it is there, a wildcard table whose name matches, and a list of the tables of the dataset, contain it: it has no rows, but a wildcard table can take its columns from it. Without the rights the run of the node fails before the table is updated. Read in Dataform " ++ Studied.Product.dataform.version ++ "; Flowtract does not write these steps into the statements it verifies."
      moreJa := "この名前のテーブルがすでに在れば、Dataform は、それを置き換えて、消す。スクリプトの中でエラーが起きても消すが、スクリプトが取り消されると、残ることがある。在る間は、名前の合うワイルドカードテーブルと、データセットのテーブルの一覧に含まれる。行は無いが、ワイルドカードテーブルの列が、このテーブルから取られることがある。権限が無ければ、ノードの実行は、テーブルを更新する前に失敗する。Dataform " ++ Studied.Product.dataform.version ++ " で読んだことである。Flowtract は、検証する文に、この手順を書かない。" } ]

/-- 意味: Dataform が、更新の前に列を比べることについて、外部で確認する前提として述べる文。列の名前の大文字と小文字と、そのために一時的に作る空のテーブルについて述べる。列を比べないノードには、当たらない。 -/
def emptyTablePremise : String := Ask.full emptyTableAsks

/-- 意味: `completeRunPremise` が、外部で確認するよう求めること。 -/
def completeRunAsks : List Ask :=
  [
    { en := "A run executes every node of the dependency closure, in the order of their dependencies. Where a node waits for another only through an assertion, the run executes the assertion too."
      ja := "実行は、依存閉包のすべてのノードを、依存の順に実行する。ノードが、アサーションを通してだけほかのノードを待つなら、そのアサーションも実行される。"
      more := "A new run of the whole closure after a failure is covered: it starts from the tables the failed run left, and the stated premises have to hold of them. A run of only the nodes that failed or were skipped (such as dbt retry), a run of another part of the closure and a run in another order are not covered: the tables are not those of the formal model."
      moreJa := "失敗の後に、閉包の全体を新しく実行することは、検証の対象に含まれる。その実行は、失敗した実行が残した表から始まり、述べた前提は、その表について成り立たなければならない。失敗したノードと飛ばされたノードだけの実行（dbt retry など）、閉包のほかの一部だけの実行、違う順の実行は、対象に含まれない。表が、形式モデルのものではないからである。" },
    { en := "No statement of the closure fails for a reason that the formal model does not have: a missing right, a quota, a limit or a failure of the service, a cancelled job, an input that cannot be read (files of an external table that are missing or do not fit its columns, a view whose own query fails), or something already in the warehouse that a statement cannot replace or change (such as a materialized view or an external table under the name of a node)."
      ja := "依存閉包のどの文も、形式モデルに無い理由では失敗しない。権限の不足、割り当て、サービスの上限や障害、ジョブの取り消し、読めない入力（ファイルが無いか列に合わない外部テーブル、それ自身の問い合わせが失敗するビュー）、文が置き換えることも変えることもできないものが倉庫にすでに在ること（ノードの名前のマテリアライズドビューや外部テーブルなど）である。"
      more := "Errors of the SQL itself that depend on the data are no part of this premise: that none occurs is what a verification has to prove."
      moreJa := "データに依存する、SQL そのもののエラーは、この前提に含まれない。それが起きないことは、検証が証明しなければならないことである。" } ]

/-- 意味: 閉包のすべてのノードが、依存の順に実行され、形式モデルに無い理由では失敗しないことを、外部で確認する前提として述べる文。SQL のエラーが起きないことは、含まない。 -/
def completeRunPremise : String := Ask.full completeRunAsks

/-- 意味: `compileStatePremise` が、外部で確認するよう求めること。 -/
def compileStateAsks : List Ask :=
  [
    { en := "dbt: each compile result was compiled in the state the option names (--compiled: the incremental tables do not exist; --compiled-incremental: they exist; --compiled-full-refresh: with the full-refresh flag)."
      ja := "dbt：各コンパイル結果は、オプションが名指す状態でコンパイルされている（--compiled：増分の表は存在しない。--compiled-incremental：それらは存在する。--compiled-full-refresh：全件再作成のフラグ付き）。" },
    { en := "dbt: the SQL does not depend on anything else that differs between compile and run (variables, target, environment, time, results of queries during rendering)."
      ja := "dbt：SQL は、コンパイルと実行の間で異なるほかの何物（変数、target、環境、時刻、レンダリング中の問合せの結果）にも依存しない。" },
    { en := "dbt: the account that runs it can list the tables of every dataset in which the project has incremental models or snapshots."
      ja := "dbt：実行するアカウントは、増分更新のモデルかスナップショットのあるどのデータセットでも、表の一覧を取得できる。"
      more := "Without this right dbt only prints a warning and treats every table there as missing: it creates an existing incremental table or snapshot anew, also one that is never to be rebuilt (full_refresh: false), and the earlier rows are gone."
      moreJa := "この権限が無いと、dbt は警告を出すだけで、そこの表をどれも無いものとして扱う。在る増分の表やスナップショットを、作り直さないと宣言されたもの（full_refresh: false）でも新しく作り、前の行は無くなる。" } ]

/-- 意味: dbt のコンパイル結果のそれぞれが、申告した状態のものであることを、外部で確認する前提として述べる文。 -/
def compileStatePremise : String := Ask.full compileStateAsks

/-- 意味: `compileSamePremise` が、外部で確認するよう求めること。 -/
def compileSameAsks : List Ask :=
  [
    { en := "dbt: the SQL does not depend on anything that differs between compile and run (variables, target, environment, time, the tables that exist, results of queries during rendering)."
      ja := "dbt：SQL は、コンパイルと実行の間で異なる何物（変数、target、環境、時刻、在る表、レンダリング中の問合せの結果）にも依存しない。" } ]

/-- 意味: 閉包に増分更新のノードが無いときの、dbt のコンパイル結果についての前提の文。どの状態でコンパイルしたかで変わるのは、増分更新のノードだけなので、
SQL がコンパイルと実行の間で変わらないことだけを述べる。 -/
def compileSamePremise : String := Ask.full compileSameAsks

/-- 意味: `versionPremise` が、外部で確認するよう求めること。 -/
def versionAsks : List Ask :=
  [
    { en := "The tool is not of the examined version: the format of its artifacts and the statements it sends are the same as with that version."
      ja := "ツールのバージョンは、調べたものではない。成果物の形式と、実行される文が、調べたバージョンと同じである。"
      more := "This is assumed, not confirmed."
      moreJa := "これは仮定であり、確認していない。" } ]

/-- 意味: ツールの版が調べた版でないときの前提の文。 -/
def versionPremise : String := Ask.full versionAsks

/-- 意味: `expirationPremise` が、外部で確認するよう求めること。 -/
def expirationAsks : List Ask :=
  [
    { en := "Nothing removes rows or tables of the closure by age while they are read, beyond the loss of rows the project declares (a partition expiration in the settings of a node, or the member expires of an input table)."
      ja := "依存閉包の表とその行が、読まれる間に、プロジェクトが宣言した行の消失（ノードの設定のパーティションの期限と、入力の表の宣言の expires）のほかに、古さによって消されることは無い。" },
    { en := "Every table or view with an expiration, also one that comes from a default of its dataset, is read before that time."
      ja := "期限のある表やビューは、期限がデータセットの既定から来たものでも、その時刻より前に読む。" },
    { en := "No table, neither an input nor one that the pipeline makes, has a partition expiration that is not declared, neither of its own nor from the default partition expiration of its dataset."
      ja := "宣言に無いパーティションの期限は、入力の表にも、パイプラインが作る表にも無い。表そのものの設定にも、データセットの既定の期限にも無い。"
      more := "Every new partitioned table takes that default. Such settings are not in the compiled artifacts."
      moreJa := "新しいパーティション分割テーブルは、どれもその既定を引き継ぐ。こうした設定は、コンパイル済み成果物には無い。" },
    { en := "Where a declared partition expiration is used to tell which rows can be gone: the table has the declared partitioning, its expiration is and was never shorter than declared, every statement has read its rows within 24 hours after it began, and every reader of the results reads them within 24 hours after the last statement that wrote them began."
      ja := "宣言されたパーティションの期限を使って、消えうる行を決めるところでは、表は宣言のとおりに分割され、期限は、これまでも今も、宣言より短くなく、どの文も、始まってから 24 時間以内に行を読み終え、結果を読む側は、結果を書いた最後の文が始まってから 24 時間以内に読む。" },
    { en := "No row leaves the target of a statement with a declared expiration while that statement runs: Flowtract lets such rows go between the statements, not from the target while a statement changes it."
      ja := "期限が宣言された表の行を変える文の実行の間に、その期限でその表の行が消えることは無い。Flowtract は、行が文と文の間で消えるものとし、文が変えている間は、その表からは消えないものとする。"
      more := "No page of the documentation says it. If it is not so, a MERGE could insert a row where it would have updated the one that is gone, and no proof covers that run."
      moreJa := "これを述べる公式の文書は無い。成り立たなければ、MERGE が、消えた行を更新するはずのところで新しい行を挿入しうる。その実行は、どの証明の範囲にも無い。" } ]

/-- 意味: 閉包の表が古さによって消えないという前提の文。宣言された分割の期限に頼る事項（3）を含む。 -/
def expirationPremise : String := Ask.full expirationAsks

/-- 意味: `undeclaredExpirationPremise` が、外部で確認するよう求めること。 -/
def undeclaredExpirationAsks : List Ask :=
  [
    { en := "Nothing removes rows or tables of the closure by age while they are read."
      ja := "依存閉包の表とその行が、読まれる間に、古さによって消されることは無い。" },
    { en := "Every table or view with an expiration, also one that comes from a default of its dataset, is read before that time."
      ja := "期限のある表やビューは、期限がデータセットの既定から来たものでも、その時刻より前に読む。" },
    { en := "No table, neither an input nor one that the pipeline makes, has a partition expiration, neither of its own nor from the default partition expiration of its dataset."
      ja := "パーティションの期限は、入力の表にも、パイプラインが作る表にも無い。表そのものの設定にも、データセットの既定の期限にも無い。"
      more := "Every new partitioned table takes that default. No node of the closure and no input table of the closure states an expiration, and the compiled artifacts do not show a setting made elsewhere."
      moreJa := "新しいパーティション分割テーブルは、どれもその既定を引き継ぐ。依存閉包のノードにも、依存閉包の入力の表にも、期限は書かれておらず、ほかの場所での設定は、コンパイル済み成果物からは分からない。" } ]

/-- 意味: 閉包の表が古さによって消えないという前提の文のうち、閉包のノードにも、閉包の入力の表にも、分割の期限の宣言が無いときのもの。 -/
def undeclaredExpirationPremise : String := Ask.full undeclaredExpirationAsks

/-- 意味: `fullRefreshPremise` が、外部で確認するよう求めること。 -/
def fullRefreshAsks : List Ask :=
  [
    { en := "dbt: the SQL of the tables, of the views, of the snapshots, of the functions and of the models declared never to be rebuilt (full_refresh: false) does not depend on whether a run asks for a full refresh (flags.FULL_REFRESH)."
      ja := "dbt：表、ビュー、スナップショット、関数、作り直さないと宣言されたモデル（full_refresh: false）の SQL は、実行が全件再作成を求めるかどうか（flags.FULL_REFRESH）に依存しない。"
      more := "The flag reaches the body of every model; the formal model has one query for a table or view, one definition of a function, and no full-refresh run for a snapshot or a model that is never rebuilt. Without --compiled-full-refresh nothing was compared; with it one rendering under the flag was compared, and a table, a view, a snapshot or a function for which it differs is refused. Warnings name those for which nothing was compared (flag_dependence_not_checked) and the models that are never rebuilt for which one rendering was compared (flag_dependence_one_rendering); a table, a view, a snapshot or a function that was compared has neither of these warnings."
      moreJa := "このフラグは、すべてのモデルの本体に届く。形式モデルは、表やビューについては 1 つの問合せを、関数については 1 つの定義を持ち、スナップショットと、決して作り直されないモデルについては全件再作成の実行を持たない。--compiled-full-refresh が無ければ、何も比べられていない。それがあれば、フラグのもとでの 1 つのレンダリングが比べられていて、それが違う表、ビュー、スナップショット、関数は断られる。警告が名指しするのは、何も比べられていないもの（flag_dependence_not_checked）と、作り直されないモデルのうち 1 つのレンダリングが比べられたもの（flag_dependence_one_rendering）である。比べられた表、ビュー、スナップショット、関数には、この 2 つの警告は付かない。" } ]

/-- 意味: dbt で、テーブル、ビュー、作り直さないモデルの SQL が、全件更新の指定に依存しないという前提の文。 -/
def fullRefreshPremise : String := Ask.full fullRefreshAsks

/-- 意味: `plainObjectsPremise` が、外部で確認するよう求めること。 -/
def plainObjectsAsks : List Ask :=
  [
    { en := "Dataform: before the run there is, under the name of each table and each logical view of the closure, nothing, a table or a logical view."
      ja := "Dataform：実行の前に、依存閉包の表と論理ビューのどの名前にも、何も無いか、表か論理ビューが在る。"
      more := "Under such a name there is no materialized view, external table or snapshot. The tool does not know these kinds and goes on as if the name were free."
      moreJa := "そうした名前に、マテリアライズドビュー、外部テーブル、スナップショットは無い。ツールは、これらの種類を知らず、名前に何も無いものとして進む。" } ]

/-- 意味: Dataform の作るテーブルとビューの名前に、ツールの知らない種類のものが無いという前提の文。 -/
def plainObjectsPremise : String := Ask.full plainObjectsAsks

/-- 意味: `viewOverViewPremise` が、外部で確認するよう求めること。 -/
def viewOverViewAsks : List Ask :=
  [
    { en := "dbt: if something stands under the name of a logical view of the closure when the run starts, before any hook, it is a logical view, or the run asks for a full refresh."
      ja := "dbt：実行の始まり（どのフックよりも前）に、依存閉包の論理ビューの名前に何かが在れば、それは論理ビューであるか、実行が全件再作成を求めている。"
      more := "Otherwise dbt sends the statements of the hooks before this model, reports that what stands there has the wrong type, and stops at this model. It makes no difference whether a table, a materialized view, an external table or a snapshot stands there (read in dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ ")."
      moreJa := "そうでなければ、dbt は、このモデルの前のフックの文を送った後、そこに在るものの種類が違うと報告して、このモデルで止まる。在るのが、テーブル、マテリアライズドビュー、外部テーブル、スナップショットのどれでも同じである（dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ " で読んだこと）。" } ]

/-- 意味: dbt の作る論理ビューの名前に、ビューでないものが無いという前提の文。 -/
def viewOverViewPremise : String := Ask.full viewOverViewAsks

/-- 意味: `incrementalOverPremise` が、外部で確認するよう求めること。 -/
def incrementalOverAsks : List Ask :=
  [
    { en := "dbt: if something stands under the name of an incremental model of the closure when the run starts, before any hook, it is an ordinary table or a logical view."
      ja := "dbt：実行の始まり（どのフックよりも前）に、依存閉包の増分更新のモデルの名前に何かが在れば、それは通常のテーブルか論理ビューである。"
      more := "A materialized view, an external table or a snapshot of BigQuery there is treated as if it were the table of the model: dbt sends the statements that update or replace a table (read in dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ ")."
      moreJa := "そこにマテリアライズドビュー、外部テーブル、BigQuery のスナップショットが在ると、dbt は、それをモデルのテーブルとして扱い、テーブルを更新する文か、置き換える文を送る（dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ " で読んだこと）。" } ]

/-- dbt drops only a logical view, or, where it builds the table anew, what has another partitioning or clustering (macros/materializations/incremental.sql:109-126); anything else it takes for a table. A model of the kind `table` needs no such sentence: whatever is no table is dropped there (macros/materializations/table.sql:20-22).

意味: dbt の増分更新のモデルの名前に、テーブルでも論理ビューでもないものが無いという前提の文。 -/
def incrementalOverPremise : String := Ask.full incrementalOverAsks

/-- 意味: `snapshotOverPremise` が、外部で確認するよう求めること。 -/
def snapshotOverAsks : List Ask :=
  [
    { en := "dbt: if something stands under the name of a dbt snapshot of the closure when the run starts, it is an ordinary table."
      ja := "dbt：実行の始まりに、依存閉包の dbt の snapshot の名前に何かが在れば、それは通常のテーブルである。"
      more := "Otherwise, also over a logical view, dbt reports that what stands there has the wrong type and stops at this snapshot before it sends anything (read in dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ ")."
      moreJa := "そうでなければ、論理ビューが在るときも、dbt は、そこに在るものの種類が違うと報告し、この snapshot について何も送らずに止まる（dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ " で読んだこと）。" } ]

/-- dbt stops before the first hook (dbt-adapters, macros/materializations/snapshots/snapshot.sql:16-18).

意味: dbt の `snapshot` の名前に、テーブルでないものが無いという前提の文。 -/
def snapshotOverPremise : String := Ask.full snapshotOverAsks

/-- 意味: `materializedOverPremise` が、外部で確認するよう求めること。 -/
def materializedOverAsks : List Ask :=
  [
    { en := "dbt: if something stands under the name of a materialized view of the closure when the run starts, it is an ordinary table, a logical view or a materialized view."
      ja := "dbt：実行の始まりに、依存閉包のマテリアライズドビューの名前に何かが在れば、それは通常のテーブルか、論理ビューか、マテリアライズドビューである。"
      more := "Over an external table or a snapshot of BigQuery dbt writes a statement that BigQuery does not know, and the run fails (read in dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ ")."
      moreJa := "外部テーブルか BigQuery のスナップショットが在ると、dbt は BigQuery の知らない文を書き、実行は失敗する（dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ " で読んだこと）。" } ]

/-- For any other kind dbt writes `drop` with its own name for the kind, which is no statement of GoogleSQL (dbt-adapters, macros/relations/replace.sql and macros/relations/drop.sql).

意味: dbt のマテリアライズドビューの名前に、dbt の置き換えられないものが無いという前提の文。 -/
def materializedOverPremise : String := Ask.full materializedOverAsks

/-- The premises of every later verification result about a target that the reading cannot
establish and that have to be confirmed outside Flowtract.

意味: この読み取りをもとにした検証結果が前提とすることのうち、読み取りでは確かめられず、Flowtract の
外で確認しなければならないことの一覧（決まった文）。成果物が、実行されるプロジェクトの公式の
コンパイル結果そのものであること。依存閉包の外の処理（閉包の外のアクション・フック、ほかの
プロジェクト、手作業の変更）が、閉包のテーブルに干渉しないこと。テーブルを作る・更新する処理が、
枠組みの標準のものであること。途中で止まったジョブが送り直されないこと。Dataform が列を比べるために一時的に作る空のテーブルが、ほかの何にも使われないこと。ノードの名前に、ツールが扱えない種類のものが無いこと。閉包のすべてのノードが、依存の順に実行され、形式モデルに無い理由では失敗しないこと。期限によって行やテーブルが
消えないこと。dbt では、どのコンパイル結果がどの状態のものかという申告が正しい
こと。ツールの版が調べた版でなければ、互換性。組み込みのマクロに取って代わりうるマクロがあれば、それが文を変えないこと。ノードごとに挙げる具体的な事項（設定、マクロ、版など）は
`Reading.warnings` にある。これらは、成り立つことを Flowtract が確かめた事項ではない。 -/
def outsidePremises (r : Reading) : List String :=
  [ unmodifiedPremise,
    noInterferencePremise,
    standardStatementsPremise,
    retryPremise,
    completeRunPremise,
    expirationPremise ] ++
  (if r.extraction.framework = .dbt then
    [ compileStatePremise,
      fullRefreshPremise,
      viewOverViewPremise,
      incrementalOverPremise,
      snapshotOverPremise,
      materializedOverPremise ]
   else [ emptyTablePremise,
      plainObjectsPremise ]) ++
  (if r.versionConfirmed then [] else
    [ versionPremise ]) ++
  if r.ownMacros then [ ownMacrosPremise ] else []

/-- Whether the full-refresh request of a run can change what this node sends beyond what the model has: true unless the node is an
incremental one that may be rebuilt, for which the query of the full refresh is read and verified apart.

意味: ノードの SQL が全件更新の指定に依存しないことを、外で確認しなければならないかどうか。全件更新が許された増分更新のノードでは、
全件更新のクエリを別に読んで検証するので、要らない。 -/
def RawNode.refreshMatters (n : RawNode) : Bool := !n.incremental.any (·.fullRefresh == .allowed)

/-- 意味: ノードが、どの実行でも、自分のテーブルかビューを作る 1 つの文だけを送ると分かっているか。前後の文、増分更新、操作、プログラムがあれば、偽。 -/
def RawNode.sendsOne (n : RawNode) : Bool :=
  n.kind != .operation && n.incremental.isNone && n.external.isNone && n.runs.onlyMain

/-- 意味: Dataform が、更新の前に、空のテーブルを作って列を比べるノードであること（`onSchemaChange` が `IGNORE` でない増分テーブル）。 -/
def RawNode.makesEmpty (n : RawNode) : Bool :=
  match (n.incremental.map (·.statement) : Option UpdateStatement) with
  | some (.dataform d) => d.compared
  | _ => false

/-- 意味: ツールが、名前に在るものを見てから、そこにテーブルか論理ビューを作るノードであること（操作と、マテリアライズドビューのほか）。 -/
def RawNode.standsByName (n : RawNode) : Bool := n.kind == .table || n.kind == .view || n.kind == .incremental

/-- 意味: dbt の `snapshot` を読み取ったノードであること。 -/
def RawNode.isSnapshot (n : RawNode) : Bool :=
  match (n.incremental.map (·.statement) : Option UpdateStatement) with
  | some (.snapshot _) => true
  | _ => false

/-- The premises that speak about some nodes only.

意味: 当たるノードがあるときだけ挙げる前提の文。 -/
def nodePremises : List String := [retryPremise, compileStatePremise, fullRefreshPremise, emptyTablePremise, plainObjectsPremise, viewOverViewPremise,
  incrementalOverPremise, snapshotOverPremise, materializedOverPremise]

/-- 意味: `nodePremises` の文 `p` が、ノード `n` に当たるかどうか。ほかの文と、前までの実行が残した内容を表すノード（`pastNode`）と、順序の決まっていない読み取りが見る内容を表すノード（`seenNode`。どちらもモデルの中だけのもので、実際には何も送らない）では、偽。 -/
def RawNode.concerned (n : RawNode) (p : String) : Bool :=
  !isPastName n.name && !isSeenName n.name && (p == retryPremise && !n.sendsOne || p == compileStatePremise && n.incremental.isSome || p == fullRefreshPremise && n.refreshMatters ||
    p == emptyTablePremise && n.makesEmpty || p == plainObjectsPremise && n.standsByName || p == viewOverViewPremise && n.kind == .view ||
    p == incrementalOverPremise && n.updates || p == snapshotOverPremise && n.isSnapshot || p == materializedOverPremise && n.kind == .materializedView)

/-- 意味: 前提の文 `p` を、閉包のノード `nodes` に合わせたもの。一部のノードについての文（`nodePremises`）は、当たるノードがあるときだけ残す。ただし、
dbt のコンパイル結果の状態についての文は、当たるノードが無ければ、SQL が変わらないことだけの文にする。期限についての文は、
分割の期限の宣言が無ければ（`declared` が偽）、宣言に頼る事項を除いた文にする。ほかの文は、そのまま残す。 -/
def premiseFor (nodes : List RawNode) (declared : Bool) (p : String) : Option String :=
  if p ∈ nodePremises ∧ nodes.any (·.concerned p) = false then (if p = compileStatePremise then some compileSamePremise else none)
  else if p = expirationPremise ∧ declared = false then some undeclaredExpirationPremise
  else some p

/-- **The premises of the reading for one closure.** `declared` says whether a node or an input table of the closure declares a partition
expiration; where that is not known, it is given as true.

意味: 依存閉包のノード `nodes` についての、外部で確認する前提の一覧。閉包の何にも当たらない前提は、挙げない。分割の期限の宣言が在るか
どうかが分からないときは、在るものとして挙げる。 -/
def closurePremises (r : Reading) (nodes : List RawNode) (declared : Bool) : List String :=
  (outsidePremises r).filterMap (premiseFor nodes declared)

/-- 意味: 一部のノードについての前提の文のそれぞれと、当たるノードの名前。 -/
@[irreducible] def concernedNodes (r : Reading) (nodes : List RawNode) : List (String × List String) :=
  (nodePremises.filter (outsidePremises r).contains).map fun p => (p, (nodes.filter (·.concerned p)).map (·.name))

/-- 意味: 一つのモデルの SQL が全件更新の指定に依存しうることについての警告の種類。成果物のすべてのモデルについて挙げる。 -/
def flagCodes : List String := ["flag_dependence_not_checked", "flag_dependence_one_rendering"]

/-- 意味: 全件更新の指定についての警告に、そのモデルが対象の依存閉包 `closure` にあるかどうかを加えたもの。ほかの警告は変えない。 -/
def Warning.placed (closure : List String) (w : Warning) : Warning :=
  if flagCodes.contains w.code then
    { w with inClosure := some (closure.contains w.subject) }
  else w

/-- 意味: 操作 `read` の答えが、検証について述べること。決まった語 `none`: 検証は行っておらず、
成立もしていない。操作 `read` のどの答えでも、この値である。 -/
def verificationState : String := "none"

/-- 意味: ノードの種別が、「必要なコンパイル結果が与えられていない増分更新のモデル」を運ぶ種別
（dbt。`Dbt.noIncrementalResult`、`Dbt.noFullRefreshResult` の名前の「その他」）かどうか。 -/
def missingResultKind (k : NodeKind) : Bool :=
  k == .other Dbt.noIncrementalResult || k == .other Dbt.noFullRefreshResult

/-- The nodes of a closure for which a required compile result was not given, each with
what is missing.

意味: 依存閉包 `C` のノードのうち、必要なコンパイル結果が与えられていないもの（ノードの名前と、
何が与えられていないか）の一覧。これは入力の不足であり、対応していない機能ではない。

例: 増分の状態のコンパイル結果を渡さずに、増分更新のモデル `mart.orders_current` を対象にした
ときは、（その名前、「増分の状態のコンパイル結果が与えられていない」）。 -/
def closureMissing (e : Content) (C : List String) : List (String × String) :=
  C.flatMap fun name =>
    match e.nodes.find? (·.name == name) with
    | some n => if missingResultKind n.kind then [(name, kindName n.kind)] else []
    | none => []

/-- 意味: 必要なコンパイル結果が与えられていないノードが対象の依存閉包にあるときの、「入力が
使えない」の理由の文。 -/
def missingResultMessage (target : String) (m : String × String) : String :=
  "target " ++ target ++ ": a compile result required for node " ++ m.1 ++
    " of its dependency closure was not given (" ++ m.2 ++ ")"

/-- The judgement about a named target.

意味: 対象が指定されたときの判定。名前がちょうど一つのノードを指さなければ「入力が使えない」。
対象の依存閉包（宣言された依存の上）に、必要なコンパイル結果が与えられていないノードがあれば
「入力が使えない」（入力の不足であり、対応範囲外ではない。第 8 次指示）。
そのうえで、依存閉包に、対応範囲の外にあるものがあれば「対応範囲外」（閉包の
ノード自身の処理の一部である、意味を定めていない書き込み — 前後に実行する文、フック — は、その
ノードの「意味を定めていない宣言された機能」として、ここに入る）。無ければ「答えを届けた」。
閉包の外に書き込みうるものがあることだけを理由に、対象を拒否することはしない。閉包の外にあって対応しているノードでないもの、閉包の中で 2 つのコンパイル済みコードが同じ増分更新のノード（`same` の
うち閉包にあるもの）は、報告に挙げるだけで、判定を変えない。 -/
def judgeTarget (e : Content) (same : List String) (t : String) :
    Cli.Outcome × Option TargetReport :=
  match resolveTarget e t with
  | .error err => (.input (.target err), none)
  | .ok x =>
    match targetClosure e x with
    | none =>
      (.input (.artifact ("target " ++ x ++ " is an external input (a declared source; a dbt seed, whose rows are loaded from a file; or a disabled Dataform table, which no run writes), not a node of the pipeline: there is no SQL to verify. Name a table that reads it, and state what is needed of its rows as an assumption")),
        none)
    | some C =>
      match closureMissing e C with
      | m :: _ => (.input (.artifact (missingResultMessage x m)), none)
      | [] =>
        match closureUnsupported e C with
        | [] =>
          (.delivered,
            some ⟨x, C, closureSources e C, [], outsideUnanalysed e C, C.filter same.contains⟩)
        | u :: us =>
          (.unsupported (.artifact (u :: us)),
            some ⟨x, C, closureSources e C, u :: us, outsideUnanalysed e C,
              C.filter same.contains⟩)

/-- The judgement about a reading (steps 4 to 9 of the order above).

意味: 読み取ったものについての判定。使えない理由があれば「入力が使えない」。明示された組合せが
成果物と食い違えば「入力が使えない」。読み取った内容に欠陥があれば「入力が使えない」。成果物
全体について対応範囲の外にあるものがあれば「対応範囲外」。対象が指定されていれば対象についての
判定。それ以外は「答えを届けた」。 -/
def judge (inv : Cli.Invocation) (r : Reading) : Cli.Outcome × Option TargetReport :=
  match r.malformed with
  | m :: _ => (.input (.artifact m), none)
  | [] =>
    match Cli.combinationOutcome inv r.extraction.framework r.config with
    | some o => (o, none)
    | none =>
      match problems r.extraction.content with
      | p :: _ => (.input (.artifact p.describe), none)
      | [] =>
        match r.unsupported with
        | u :: us => (.unsupported (.artifact (u :: us)), none)
        | [] =>
          match inv.get .target with
          | none => (.delivered, none)
          | some t => if r.extraction.content.nodes.any (fun n => n.name == t && n.sentFor.isSome) then (.input (.artifact (sentTarget t)), none) else judgeTarget r.extraction.content r.sameBranches t

/-- The report of a reading.

意味: 読み取りの報告。読み取ったもの、依存の順（循環があれば「なし」）、読み取った内容の欠陥、
対象が指定されたかどうか、対象についての報告（対象が指定され、決まったとき）。検証結果ではない。 -/
structure ReadReport where
  reading : Reading
  order : Option (List String)
  problems : List AdapterError
  /-- 意味: 呼び出しが対象（`--target`）を指定したかどうか。 -/
  targetNamed : Bool
  target : Option TargetReport

/-- 意味: 答え `rep` に載せる前提の一覧。対象が決まっていれば、その閉包のものにする。入力の表の宣言は読まないので、期限についての文は、そのまま載せる。 -/
def ReadReport.premises (rep : ReadReport) : List String :=
  match rep.target with
  | some t => closurePremises rep.reading (rep.reading.extraction.content.nodes.filter fun n => t.closure.contains n.name) true
  | none => outsidePremises rep.reading

/-- 意味: 答え `rep` に載せる警告の一覧。どれも残し、対象が決まっていれば、全件更新の指定についての警告に、閉包の中かどうかを加える。 -/
def ReadReport.warningsShown (rep : ReadReport) : List Warning :=
  match rep.target with
  | some t => rep.reading.warnings.map (·.placed t.closure)
  | none => rep.reading.warnings

/-- 意味: この報告で、対応範囲にあるかどうかの判定が、あるテーブルについて行われたかどうか。対象が
指定され、その依存閉包が決まったときだけ真。偽のとき、終了コード 0 は「成果物を読み取れた」と
いうことだけを表し、どのテーブルについても「対応範囲にある」とは言っていない。 -/
def ReadReport.rangeJudged (rep : ReadReport) : Bool := rep.targetNamed && rep.target.isSome

/-- 意味: 対象に関わる注記。対象が指定されていなければ、対応範囲の判定をしていないこと。対象の
閉包の外に、対応しているノードでないものがあれば、その数と、それらを解析していないこと。閉包の
中に、2 つのコンパイル済みコードが同じ増分更新のノードがあれば、その名前と、それが何を意味しうるか。 -/
def targetNotes (named : Bool) (t : Option TargetReport) : List String :=
  (if named then [] else
    [ "NO TARGET WAS NAMED (--target): whether any table is inside the supported range was NOT judged. Exit code 0 says only that the artifacts were read and are consistent; nodes outside the supported range are listed per node and did not affect the exit code." ]) ++
  (match t with
    | some tr =>
      (if tr.outside.isEmpty then [] else
        [ "NOT ANALYSED: " ++ toString (tr.outside.map (·.1)).eraseDups.length ++
          " node(s) outside the closure of the target are not supported nodes or run SQL beside their query (operations, hooks, tests, nodes with declared features without formal meaning, statements before and after a query; listed in target.notAnalysed). That SQL is not analysed: whether one of them writes a table of the closure is not known. This is information, not a rejection: that nothing outside the closure interferes with its tables is an outside premise (outsidePremises). The closure follows the declared dependencies of the tables' own definitions only." ]) ++
      (if tr.sameBranches.isEmpty then [] else
        [ "SAME COMPILED CODE IN BOTH COMPILE RESULTS: " ++ ", ".intercalate tr.sameBranches ++
          " (incremental model(s) in the closure of the target; listed in target.sameBranches). This is legitimate for a model without an is_incremental() branch. Otherwise the second compile result was not compiled in the incremental state, and the query read as the incremental query is not the one that runs; which compile result is of which state is the caller's statement and is not checked." ])
    | none => [])

/-- 意味: `read` が挙げる前提が、`translate` と `verify` が挙げるものより多いことがあることと、その理由についての注記。 -/
def premisesNote : String :=
  "outsidePremises can list more here than translate and verify list for a table. read does not read the declarations of the input tables, so it always gives the premise about expirations with its part on declared partition expirations; without --target it gives the premises for any table of the artifacts. translate and verify leave out what concerns nothing in the dependency closure of the target."

/-- 意味: 報告に載せる注記の全体。読み取りの規則の注記、対象に関わる注記、前提の一覧についての注記、そして、この報告が
検証結果ではないこと。 -/
def ReadReport.notes (rep : ReadReport) : List String :=
  rep.reading.notes ++ targetNotes rep.targetNamed rep.target ++
    [ premisesNote,
      "This is a report of what was read from the compiled artifacts. It is not a verification result: no SQL was analysed and nothing was proved. Exit code 0 of read means that reading succeeded, never that a verification was established." ]

/-- 意味: 読み取ったノードのうち、増分の状態のコンパイル結果が与えられなかったために、増分更新の
ノードとして読み取られなかったもの（dbt。種別「その他」、名前は `Dbt.noIncrementalResult`）の数。 -/
def ReadReport.withoutIncrementalResult (rep : ReadReport) : Nat :=
  (rep.reading.extraction.content.nodes.filter fun n =>
    n.kind == .other Dbt.noIncrementalResult).length

/-- 意味: 読み取ったノードのうち、全件更新のコンパイル結果が与えられなかったために、増分更新の
ノードとして読み取られなかったもの（dbt。種別「その他」、名前は `Dbt.noFullRefreshResult`）の数。 -/
def ReadReport.withoutFullRefreshResult (rep : ReadReport) : Nat :=
  (rep.reading.extraction.content.nodes.filter fun n =>
    n.kind == .other Dbt.noFullRefreshResult).length

/-- 意味: 操作 `read` が答えを届けたときの、最初の文。読み取りが成功したこと、検証を行っておらず成立も
していないことを述べる。 -/
def readingOnlySentence : String :=
  "READING SUCCEEDED; NO VERIFICATION WAS PERFORMED OR ESTABLISHED. "

/-- The message of a delivered answer (exit code 0). Its first sentence says that reading
succeeded and that this is not a verification; then it says, in the first lines a reader
sees, what the exit code does not cover.

意味: 「答えを届けた」（終了コード 0）ときの、答えの先頭に出す文。最初の文で、「読み取りが成功
した」ことと、それが「検証が成立した」ことではないことを述べる（`read` の終了コード 0 を、検証の
成立と読み違えないようにする）。続けて、終了コード 0 が述べていないことを、注記の一覧を読まなくても
分かるように書く。警告があれば、その数。全件更新のコンパイル結果が与えられず、増分更新のノードと
して読み取られなかったモデルがあれば、その数。対象が指定されていなければ、対応範囲の
判定をしていないこと。対象が指定されていれば、閉包の外にあって解析していないノードの数、閉包の
中で 2 つのコンパイル済みコードが同じ増分更新のモデルの数とその意味。増分の状態のコンパイル結果が
与えられず、増分更新のノードとして読み取られなかったモデルがあれば、その数。最後に、検証結果では
ないこと。

例: 対象を指定し、閉包の外に対応していないノードが 13 個あるとき、文は「…13 node(s) outside the
closure of the target are not supported nodes or run SQL beside their query, which was NOT analysed…」を含む。 -/
def ReadReport.deliveredMessage (rep : ReadReport) : String :=
  readingOnlySentence ++
  (match rep.targetNamed, rep.target with
    | true, some tr =>
      "The compiled artifacts were read; nothing the reading can see puts the closure of the target outside the supported range (the SQL was not analysed)." ++
      (if tr.outside.isEmpty then "" else
        " " ++ toString (tr.outside.map (·.1)).eraseDups.length ++
        " node(s) outside the closure of the target are not supported nodes or run SQL beside their query, which was NOT analysed (target.notAnalysed): whether one of them writes a table of the closure is not known.") ++
      (if tr.sameBranches.isEmpty then "" else
        " " ++ toString tr.sameBranches.length ++
        " incremental model(s) of the closure have the same compiled code in both compile results (target.sameBranches): legitimate for a model without an is_incremental() branch; otherwise the second compile result was not compiled in the incremental state, which is the caller's statement and is not checked.")
    | _, _ =>
      "The compiled artifacts were read. No target was named: whether any table is inside the supported range was not judged.") ++
  (if rep.withoutIncrementalResult = 0 then "" else
    " No incremental compile result was given (--compiled-incremental): " ++
    toString rep.withoutIncrementalResult ++
    " incremental model(s) were not read as incremental nodes: required input is missing, and a target whose closure contains one is unusable input (exit code 3).") ++
  (if rep.withoutFullRefreshResult = 0 then "" else
    " No full-refresh compile result was given (--compiled-full-refresh): " ++
    toString rep.withoutFullRefreshResult ++
    " incremental model(s) whose full refresh is allowed were not read as incremental nodes: required input is missing, and a target whose closure contains one is unusable input (exit code 3).") ++
  (if rep.reading.warnings.isEmpty then "" else
    " " ++ toString rep.reading.warnings.length ++
    " warning(s) name what has to be confirmed outside Flowtract (warnings); they concern the whole artifact, not only the closure of a target.") ++
  " Exit code 0 of read is not a verification result."

/-- The first option on the command line that names a second compile result of dbt
although the framework is given as Dataform.

意味: 枠組みが Dataform と指定されているのに付いている、dbt だけのオプション（増分の状態の
コンパイル結果、全件更新のコンパイル結果）のうち、最初のもの。無ければ「なし」。Dataform の成果物は
一つで両方のクエリを持ち、全件更新は作成のクエリを使うので、これらは呼び出し方の誤りである。 -/
def misapplied (inv : Cli.Invocation) : Option Cli.Opt :=
  if inv.get .framework = some "dataform" then
    [Cli.Opt.compiledIncremental, .compiledFullRefresh].find? fun o => (inv.get o).isSome
  else none

/-- 意味: 操作 `read` の答え。結果（終了コードはここから決まる）と、作れたところまでの報告。 -/
structure Answer where
  outcome : Cli.Outcome
  report : Option ReadReport

/-- **The operation `read`**: from what the shell hands over to the outcome and the report.

意味: 操作 `read` の判定の全体。シェルが渡したもの（打たれたままのコマンドラインと成果物の内容）
から、結果と報告を作る。コマンドラインの確認、組合せの確認、成果物の見分けと読み取り、
読み取ったものについての判定を、この順に行う。 -/
def readAnswer (i : ReadInput) : Answer :=
  match Cli.parse ⟨i.operation, i.options⟩ with
  | .error e => ⟨.usage e, none⟩
  | .ok inv =>
    if inv.operation ≠ .read then ⟨.usage (.unknownOperation i.operation), none⟩
    else if (misapplied inv).isSome then
      ⟨.usage (.notApplicable ((misapplied inv).getD .compiledIncremental)), none⟩
    else
      match inv.combination with
      | none => ⟨.usage (.missingOption .framework), none⟩
      | some k =>
        if k.supported = false then ⟨.unsupported (.combination k), none⟩
        else
          match recognise i (inv.get .compiledIncremental).isSome
              (inv.get .compiledFullRefresh).isSome with
          | .error msg => ⟨.input (.artifact msg), none⟩
          | .ok r =>
            ⟨(judge inv r).1,
              some ⟨r, dependencyOrder r.extraction.content, problems r.extraction.content,
                (inv.get .target).isSome, (judge inv r).2⟩⟩

/-- The format in which the answer is printed.

意味: 答えを出す形式。コマンドラインが確認（`Cli.parse`）を通ったときは、`--format` が指定した
形式。通らなかったときは、人が読む形式（確認を通らないコマンドラインのオプションは当てにしない
ので、`--format json` と打たれていても、確認で見つかった呼び出し方の誤りは人が読む形式で出る）。 -/
def answerFormat (i : ReadInput) : Cli.Format :=
  match Cli.parse ⟨i.operation, i.options⟩ with
  | .ok inv => inv.format
  | .error _ => .human

/-! ## The identification of a node's definition -/

/-- 意味: 対応づけた更新を、JSON の値にしたもの。 -/
def DeclaredUpdate.toJson : DeclaredUpdate → Json
  | .append => .obj [("kind", .str "append")]
  | .mergeByKey cols => .obj [("kind", .str "mergeByKey"), ("columns", .arr (cols.map .str))]
  | .byStatement => .obj [("kind", .str "byStatement")]
  | .other reason => .obj [("kind", .str "other"), ("name", .str reason)]

/-- 意味: 全件更新を許すかどうかを、文字にしたもの。 -/
def fullRefreshName : Pipeline.FullRefresh → String
  | .allowed => "allowed"
  | .never => "never"

/-- 意味: 文字列か「なし」を、JSON の値にしたもの。 -/
def optStr : Option String → Json
  | some s => .str s
  | none => .null

/-- 意味: ジョブの並びを、JSON の値にしたもの。ジョブごとに、部分を送る順に並べる。 -/
def jobsJson (jobs : List (List Piece)) : Json :=
  .arr (jobs.map fun job => .arr (job.map fun
    | .main => .obj [("piece", .str "main")]
    | .sql role text => .obj [("piece", .str "sql"), ("role", .str role.name), ("text", .str text)]))

/-- 意味: 実行の種類ごとのジョブを、JSON の値にしたもの。 -/
def Runs.toJson (r : Runs) : Json :=
  .obj [("create", jobsJson r.create), ("refresh", jobsJson r.refresh), ("incremental", jobsJson r.incremental)]

/-- 意味: 分割の宣言を、JSON の値にしたもの。 -/
def ContractColumn.toJson (c : ContractColumn) : Json :=
  .obj [("name", .str c.name), ("type", .str c.dataType), ("notNull", .bool c.notNull), ("constraints", .arr (c.beside.map .str))]

def PartitionSpec.toJson (p : PartitionSpec) : Json :=
  .obj [("field", .str p.field), ("dataType", .str p.dataType), ("granularity", .str p.granularity),
    ("range", match p.range with
      | some (a, b, c) => .arr [.str a, .str b, .str c]
      | none => .null)]

/-- 意味: 更新の文を書くもとになる宣言を、JSON の値にしたもの。宣言のすべての部分を含む。 -/
def UpdateStatement.toJson : UpdateStatement → Json
  | .unknown reason => .obj [("tool", .null), ("reason", .str reason)]
  | .snapshot u => .obj
    [ ("tool", .str "dbt"),
      ("method", match u.strategy with
        | .timestamp at_ => .obj [("kind", .str "snapshotTimestamp"), ("updatedAt", .str at_)]
        | .check columns at_ => .obj
          [ ("kind", .str "snapshotCheck"),
            ("columns", match columns with
              | some cs => .arr (cs.map .str)
              | none => .null),
            ("updatedAt", optStr at_) ]),
      ("key", match u.key with
        | .one e => .str e
        | .listed es => .arr (es.map .str)),
      ("hardDeletes", .str (match u.hardDeletes with
        | .ignore => "ignore"
        | .invalidate => "invalidate"
        | .newRecord => "new_record")),
      ("validToCurrent", optStr u.validToCurrent),
      ("columnNames", .arr ([u.names.validFrom, u.names.validTo, u.names.scdId, u.names.updatedAt, u.names.isDeleted].map .str)),
      ("partition", match u.partition with
        | some p => p.toJson
        | none => .null),
      ("clusterBy", .arr (u.clusterBy.map .str)) ]
  | .dataform d => .obj
    [ ("tool", .str "dataform"),
      ("method", match d.method with
        | .insert => .obj [("kind", .str "insert")]
        | .merge keys => .obj [("kind", .str "merge"), ("keys", .arr (keys.map .str))]
        | .overwrite by_ => .obj [("kind", .str "overwrite"), ("partitionBy", .str by_)]),
      ("where", optStr d.condition), ("partitionFilter", optStr d.partitionFilter),
      ("predicates", .arr (d.predicates.map .str)), ("columnsCompared", .bool d.compared) ]
  | .dbt d => .obj
    [ ("tool", .str "dbt"),
      ("method", match d.method with
        | .merge .none => .obj [("kind", .str "merge"), ("key", .null)]
        | .merge (.columns names) => .obj [("kind", .str "merge"), ("key", .arr (names.map .str))]
        | .merge (.expression k) => .obj [("kind", .str "merge"), ("key", .str k)]
        | .overwriteDynamic p => .obj [("kind", .str "overwriteDynamic"), ("partition", p.toJson)]
        | .overwriteStatic p ps => .obj
          [("kind", .str "overwriteStatic"), ("partition", p.toJson), ("partitions", .arr (ps.map .str))]),
      ("predicates", .arr (d.predicates.map .str)),
      ("partition", match d.partition with
        | some p => p.toJson
        | none => .null),
      ("requirePartitionFilter", .bool d.requireFilter),
      ("updateColumns", .arr (d.updateColumns.map .str)),
      ("excludeColumns", .arr (d.excludeColumns.map .str)), ("columnsCompared", .bool d.compared),
      ("header", optStr d.header),
      ("contract", .arr (d.contract.map (·.toJson))),
      ("clusterBy", .arr (d.clusterBy.map .str)), ("declarations", .arr (d.declarations.map .str)),
      ("copyPartitions", .bool d.copied) ]

/-- The canonical text of a node's definition: what its digest is computed from. It names
every part of the definition: kind, creation query, the declaration of the update (query,
strategy and key as written, mapped update, full-refresh declaration, the full-refresh
query where the node has one of its own, the declaration of the statement), the declared
features without formal meaning, the jobs of every run, the columns written into the creating statement, the program that makes the
table where there is no SQL and, where a materialized view may show older rows, this.

意味: ノードのコンパイル済みの定義の、正準な文字列。識別値は、この文字列の SHA-256 とする。定義の
すべての部分（種別、作成のクエリ、更新の宣言、意味を定めていない宣言された機能、送るジョブ、テーブルを作る文に
書かれる列、SQL の代わりにテーブルを作るプログラム、マテリアライズドビューが古い行を返してよいときはそのこと）を、決まった順に書く。対応している種別と同じ名前の「その他」の種別を区別するため、「その他」には接頭辞を
付ける。 古い分割の行が消える期限を設定するノードでは、文字列の前に、`expires:` と、分割の列、単位、長さを置く。ほかのノードの文字列は `{` で始まるので、
区別できる。 -/
def Definition.canonical (d : Definition) : String :=
  (match d.expires with
    | .never => ""
    | .anyRow => "expires:"
    | .partitions c u ms => "expires:" ++ Json.quote c ++ ":" ++ u.name ++ ":" ++ toString ms ++ ":") ++
  (Json.obj <|
    [ ("kind", .str (match d.kind with
        | .other name => "other:" ++ name
        | k => kindName k)),
      ("createSql", optStr d.createSql),
      ("incremental", match d.incremental with
        | none => .null
        | some inc => .obj
          [ ("query", optStr inc.query), ("declaredStrategy", optStr inc.strategy),
            ("declaredKey", .str inc.uniqueKey.written), ("method", inc.update.toJson),
            ("fullRefresh", .str (fullRefreshName inc.fullRefresh)),
            ("refresh", optStr inc.refresh), ("statement", inc.statement.toJson) ]),
      ("declaredUnsupported", .arr (d.declaredUnsupported.map fun f =>
        .arr [.str f.1, .str f.2])),
      ("runs", d.runs.toJson), ("contract", .arr (d.contract.map (·.toJson))),
      ("external", optStr d.external) ] ++
    match d.serves with
    | .current => []
    | .older => [("serves", .str "older")]
    | .olderByPartition => [("serves", .str "olderByPartition")]).render

/-- What identifies a node of a closure: its name and its definition. The name belongs to it: a script and an update write under the name of
the node, so two nodes with the same definition have different meanings, and `Verify.resolveOf` finds a node by this digest alone.

意味: ノードの識別値を計算する文字列。ノードの名前と、コンパイル済みの定義の正準な文字列からなる。

例: 同じクエリを追記する `mart.a` と `mart.b` は、定義が同じでも、別の文字列になる。 -/
def RawNode.identityText (n : RawNode) : String := (Json.arr [.str n.name, .str n.definition.canonical]).render

/-! ## What the operation guarantees -/

/-- 意味: 結果が、操作 `read` の出しうる種類（答えを届けた、呼び出し方の誤り、入力が使えない、
対応範囲外）であること。検証の判定や成果物の検査の結果ではない。 -/
def readKind : Cli.Outcome → Bool
  | .delivered | .usage _ | .input _ | .unsupported _ => true
  | _ => false

/-- 題名: 組合せの確認が返す結果は、操作 read の出しうる種類のどれかで、「答えを届けた」ではない

補助定理: 組合せの確認が返す結果は、操作 `read` の出しうる種類で、「答えを届けた」ではない
（`judge_kind`、`judge_delivered` の証明に使う）。

変数:
* `inv` — コマンドの呼び出し。例: `read --framework dbt …`
* `f` — 成果物から見分けた枠組み。例: Dataform
* `cfg` — 成果物に書かれた実行先から決まる設定。例: 方言 `googlesql`、エンジン `bigquery`
* `o` — 確認が返した結果。例: 枠組みの食い違いによる「入力が使えない」 -/
theorem combinationOutcome_kind (inv : Cli.Invocation) (f : Cli.Framework) (cfg : ExecConfig)
    (o : Cli.Outcome) (h : Cli.combinationOutcome inv f cfg = some o) :
    readKind o = true ∧ o ≠ .delivered := by
  unfold Cli.combinationOutcome at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · cases h; exact ⟨rfl, by simp⟩
      · cases h; exact ⟨rfl, by simp⟩
    · cases h; exact ⟨rfl, by simp⟩

/-- 題名: 対象についての判定の結果は、操作 read の出しうる種類（答えを届けた・呼び出し方の誤り・入力が使えない・対応範囲外）のどれかである

補助定理: 対象についての判定の結果は、操作 `read` の出しうる種類である。

変数:
* `e` — 読み取った内容。例: ノード `mart.sales`、`stg.orders`
* `same` — 2 つのコンパイル済みコードが同じ増分更新のノードの名前。例: 空
* `t` — 指定された対象の名前。例: `mart.sales` -/
theorem judgeTarget_kind (e : Content) (same : List String) (t : String) :
    readKind (judgeTarget e same t).1 = true := by
  unfold judgeTarget
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- 題名: 読み取ったものについての判定の結果は、操作 read の出しうる種類のどれかである

補助定理: 読み取ったものについての判定の結果は、操作 `read` の出しうる種類である。

変数:
* `inv` — コマンドの呼び出し。例: `read --framework dataform …`
* `r` — 読み取ったもの。例: Dataform のコンパイル結果の読み取り -/
theorem judge_kind (inv : Cli.Invocation) (r : Reading) : readKind (judge inv r).1 = true := by
  unfold judge
  split
  · rfl
  · split
    · rename_i o ho
      exact (combinationOutcome_kind _ _ _ o ho).1
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact judgeTarget_kind _ _ _

/-- 題名: 操作 read の結果は、答えを届けた・呼び出し方の誤り・入力が使えない・対応範囲外のどれかである

補助定理: 操作 `read` の結果は、答えを届けた・呼び出し方の誤り・入力が使えない・対応範囲外の
どれかである（`read_exit_zero_iff` の証明に使う）。

変数:
* `i` — シェルが渡したもの。例: `read --framework dbt …` のコマンドラインと成果物の内容 -/
theorem readAnswer_kind (i : ReadInput) : readKind (readAnswer i).outcome = true := by
  unfold readAnswer
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact judge_kind _ _

/-- 題名: 操作 read の終了コードが 0 になるのは、結果が「答えを届けた」のとき、かつそのときに限る

**操作 `read` の終了コードが 0 になるのは、結果が「答えを届けた」のとき、ちょうどそのときで
ある。** 呼び出し方の誤り、使えない入力、対応範囲外で 0 になることはない。

変数:
* `i` — シェルが渡したもの。例: `read --framework dbt …` のコマンドラインと、2 つのディレクトリの内容 -/
theorem read_exit_zero_iff (i : ReadInput) :
    Cli.exitCode (readAnswer i).outcome = 0 ↔ (readAnswer i).outcome = .delivered := by
  have hk := readAnswer_kind i
  rw [Cli.exit_zero_iff]
  constructor
  · rintro (h | ⟨r, h, -⟩ | h)
    · exact h
    · rw [h] at hk; cases hk
    · rw [h] at hk; cases hk
  · exact Or.inl

/-- 題名: 読み取りの判定が「答えを届けた」なら、成果物は使えて組合せが一致し、内容は整合して対応範囲外のものが無く、指定された対象の閉包にも不足や対応範囲外の理由が無い

**If the judgement of a reading is "delivered", the reading was accepted in full**:
nothing makes the artifacts unusable, the named framework, dialect and engine agree with
the artifact, the extraction is consistent (so its common graph exists and has no cycle),
nothing in the artifact as a whole is outside the supported range, and — if a target is
named — the name denotes exactly one node and nothing the reading can see puts a node of
its closure over the declared dependencies outside the supported range.

**読み取ったものについての判定が「答えを届けた」なら、読み取りは全面的に受け付けられている。**
成果物を使えなくする理由が無く、明示された枠組み・方言・エンジンが成果物と一致し、読み取った
内容は整合しており（したがって共通の依存グラフが得られ、循環が無い）、成果物全体について
対応範囲の外にあるものが無い。対象が指定されていれば、その名前はちょうど一つのノードを指し、
その依存閉包（宣言された依存の上）のどのノードにも、与えられていない必要なコンパイル結果が無く、
読み取りの時点で分かる「対応範囲の外にある理由」も無い。SQL が対応範囲にあることは、ここからは言えない（SQL は解析していない）。
閉包の外にあって対応しているノードでないもの（操作、フックなど）は、報告に挙がるだけで、この
判定を変えない。それらが閉包の中のテーブルに書き込まないことも、ここからは言えない。閉包の中で
2 つのコンパイル済みコードが同じ増分更新のノードも、報告に挙がるだけで、この判定を変えない
（増分クエリとして読んだものが、実際に実行される増分クエリであることは、ここからは言えない）。
対象が指定されていなければ、対応範囲の判定は、どのテーブルについても行われていない。

変数:
* `inv` — コマンドの呼び出し。例: `read --framework dataform … --target p.mart.sales`
* `r` — 読み取ったもの。例: Dataform のコンパイル結果の読み取り
* `t` — 指定された対象の名前。例: `p.mart.sales`
* `x` — その名前が指すノード。例: `p.mart.sales`
* `C` — 対象の依存閉包。例: `p.stg.orders`、`p.mart.sales` -/
theorem judge_delivered (inv : Cli.Invocation) (r : Reading)
    (h : (judge inv r).1 = .delivered) :
    r.malformed = [] ∧
      Cli.combinationOutcome inv r.extraction.framework r.config = none ∧
      Consistent r.extraction.content ∧ r.unsupported = [] ∧
      ∀ t, inv.get .target = some t →
        ∃ x C, resolveTarget r.extraction.content t = .ok x ∧
          targetClosure r.extraction.content x = some C ∧
          closureMissing r.extraction.content C = [] ∧
          closureUnsupported r.extraction.content C = [] ∧
          (judge inv r).2 = some ⟨x, C, closureSources r.extraction.content C, [],
            outsideUnanalysed r.extraction.content C, C.filter r.sameBranches.contains⟩ := by
  unfold judge at h ⊢
  cases hm : r.malformed with
  | cons m ms => simp [hm] at h
  | nil =>
    simp only [hm] at h ⊢
    cases hc : Cli.combinationOutcome inv r.extraction.framework r.config with
    | some o =>
      simp only [hc] at h
      exact absurd h (combinationOutcome_kind _ _ _ o hc).2
    | none =>
      simp only [hc] at h ⊢
      cases hp : problems r.extraction.content with
      | cons p ps => simp [hp] at h
      | nil =>
        simp only [hp] at h ⊢
        cases hu : r.unsupported with
        | cons u us => simp [hu] at h
        | nil =>
          simp only [hu] at h ⊢
          refine ⟨trivial, trivial, (problems_eq_nil_iff _).1 hp, trivial, fun t ht => ?_⟩
          simp only [ht] at h ⊢
          split at h
          · cases h
          rw [ite_eq_right ‹_›]
          unfold judgeTarget at h ⊢
          cases hr : resolveTarget r.extraction.content t with
          | error err => simp [hr] at h
          | ok x =>
            simp only [hr] at h ⊢
            cases hcl : targetClosure r.extraction.content x with
            | none => simp [hcl] at h
            | some C =>
              simp only [hcl] at h ⊢
              cases hcm : closureMissing r.extraction.content C with
              | cons m ms => simp [hcm] at h
              | nil =>
                simp only [hcm] at h ⊢
                cases hcu : closureUnsupported r.extraction.content C with
                | cons u us => simp [hcu] at h
                | nil =>
                  refine ⟨x, C, ?_, ?_, hcm, hcu, ?_⟩
                  · first | rfl | exact hr
                  · first | rfl | exact hcl
                  · first | rfl | simp [hcu]

/-- 題名: 使えない理由が 1 つでもある読み取りの判定は、何が指定されていても「入力が使えない」（終了コード 3）である

**A reading that is unusable ends with "unusable input" (exit code 3)**, whatever
else the artifact says and whatever target is named.

**使えない理由が一つでもある読み取りについての判定は、「入力が使えない」（終了コード 3）である。**
ほかに何が書かれていても、どの対象が指定されていても、対応範囲外（4）や「答えを届けた」（0）に
なることはない。Dataform の `graph_errors_unusable`、dbt の `run_unusable`・`wrong_role_unusable` が
「使えない理由がある」と述べる読み取りは、これにより
終了コード 3 になる。

変数:
* `inv` — コマンドの呼び出し。例: `read --framework dbt …`
* `r` — 読み取ったもの。例: `--empty` を付けてコンパイルした結果の読み取り -/
theorem malformed_unusable (inv : Cli.Invocation) (r : Reading) (h : r.malformed ≠ []) :
    (∃ m, (judge inv r).1 = .input (.artifact m)) ∧ Cli.exitCode (judge inv r).1 = 3 := by
  unfold judge
  cases hm : r.malformed with
  | nil => exact absurd hm h
  | cons m ms => exact ⟨⟨m, rfl⟩, rfl⟩

/-- 題名: 対象の依存閉包に、必要なコンパイル結果が与えられていないノードがあれば、対象の判定は「入力が使えない」（終了コード 3）である

**A target whose closure contains a node that lacks a required compile result ends
with "unusable input" (exit code 3)**, never with "unsupported" (4) and never delivered.

**対象の依存閉包に、必要なコンパイル結果が与えられていないノードが一つでもあれば、対象に
ついての判定は「入力が使えない」（終了コード 3）である。** 対応範囲外（4）にも「答えを届けた」（0）
にもならない。必要なコンパイル結果の不足は入力の不備であり、対応していない機能ではない
（第 8 次指示）。どのノードが当たるかは、dbt の読み取りの規則が決める
（`Dbt.incremental_without_result_missing`、`Dbt.incremental_without_refresh_missing`）。対象を
指定しない読み取りと、当たるノードが対象の依存閉包の外にあるだけの読み取りには、この命題は
何も述べない（そのときは、ノードごとの一覧に理由が挙がる）。

変数:
* `e` — 読み取った内容。例: 増分の状態のコンパイル結果なしで読んだ dbt のプロジェクト
* `same` — 2 つのコンパイル済みコードが同じ増分更新のノードの名前。例: 空
* `t` — 指定された対象の名前。例: `mart.orders_current`
* `x` — その名前が指すノード。例: `shop.mart.orders_current`
* `C` — 対象の依存閉包。例: `stg_orders`、`orders_current` -/
theorem missing_result_unusable (e : Content) (same : List String) (t x : String)
    (C : List String) (hr : resolveTarget e t = .ok x) (hc : targetClosure e x = some C)
    (hm : closureMissing e C ≠ []) :
    (∃ m, (judgeTarget e same t).1 = .input (.artifact m)) ∧
      Cli.exitCode (judgeTarget e same t).1 = 3 := by
  unfold judgeTarget
  simp only [hr, hc]
  cases hcm : closureMissing e C with
  | nil => exact absurd hcm hm
  | cons m ms => exact ⟨⟨_, rfl⟩, rfl⟩

/-- 題名: 操作 read が終了コード 0 で終わったなら、コマンドラインは確認を通った read で、成果物は見分けられて読み取られ、判定は「答えを届けた」、内容に欠陥は無く依存の順がある

**If `read` ends with exit code 0, the command line was a well-formed `read`, the
artifacts were recognised and read, and the reading was accepted in full**
(`judge_delivered`); the report carries the reading, a dependency order of all nodes and
no defect.

**操作 `read` が終了コード 0 で終わったなら、コマンドラインは確認を通った `read` の呼び出しで
あり、成果物は見分けられて読み取られ、読み取りは全面的に受け付けられている。** 報告は、その
読み取りと、すべてのノードの依存の順を持ち、読み取った内容の欠陥は無い。枠組みが食い違う
成果物、使えない成果物、循環のある成果物、対応範囲の外にあるものを対象の依存閉包に含む成果物で、
終了コードが 0 になることはない。

変数:
* `i` — シェルが渡したもの。例: `read --framework dbt …` のコマンドラインと、2 つのディレクトリの内容
* `inv` — 確認を通った呼び出し。例: 操作 `read`、枠組み `dbt`
* `rep` — 読み取りの報告。例: ノード 31 個の読み取りの報告 -/
theorem read_delivered (i : ReadInput) (h : Cli.exitCode (readAnswer i).outcome = 0) :
    ∃ inv rep, Cli.parse ⟨i.operation, i.options⟩ = .ok inv ∧ inv.operation = .read ∧
      (readAnswer i).report = some rep ∧
      recognise i (inv.get .compiledIncremental).isSome
        (inv.get .compiledFullRefresh).isSome = .ok rep.reading ∧
      (judge inv rep.reading).1 = .delivered ∧
      rep.problems = [] ∧ rep.order.isSome = true ∧ rep.target = (judge inv rep.reading).2 := by
  have hd := (read_exit_zero_iff i).1 h
  unfold readAnswer at hd ⊢
  cases hp : Cli.parse ⟨i.operation, i.options⟩ with
  | error e => simp [hp] at hd
  | ok inv =>
    simp only [hp] at hd ⊢
    by_cases hop : inv.operation ≠ .read
    · simp [hop] at hd
    · simp only [hop, ↓reduceIte] at hd ⊢
      by_cases hdf : (misapplied inv).isSome = true
      · simp [hdf] at hd
      · simp only [hdf] at hd ⊢
        cases hk : inv.combination with
        | none => simp [hk] at hd
        | some k =>
          simp only [hk] at hd ⊢
          by_cases hs : k.supported = false
          · simp [hs] at hd
          · simp only [hs] at hd ⊢
            cases hr : recognise i (inv.get .compiledIncremental).isSome
                (inv.get .compiledFullRefresh).isSome with
            | error msg => simp [hr] at hd
            | ok r =>
              simp only [hr] at hd ⊢
              have hj := judge_delivered inv r hd
              refine ⟨inv, _, rfl, by simpa using hop, rfl, hr, hd, ?_, ?_, rfl⟩
              · exact (problems_eq_nil_iff _).2 hj.2.2.1
              · exact hj.2.2.1.ordered

/-- 題名: 操作 read が答えを届けて対象についての報告があるなら、組合せは成果物と一致し、対象は 1 つに決まり、閉包は宣言された依存の閉包で、不足も対応範囲外の理由も無い

**操作 `read` が答えを届け、対象についての報告があるなら、その報告の対象・依存閉包・外部の入力は、
読み取った内容から決まるものである。** 明示された組合せは対応しているもので、成果物の枠組み・方言・
エンジンと一致する。対象の名前はちょうど 1 つのノードを指し、依存閉包は宣言された依存の上での閉包
（`targetClosure`）で、必要なコンパイル結果の不足も、読み取りの時点で分かる対応範囲外の理由も無い。

変数:
* `i` — シェルが渡したもの。例: `read --framework dbt … --target mart.sales` のコマンドラインと成果物の内容
* `rep` — 読み取りの報告。例: ノード 31 個の読み取りの報告
* `tr` — 対象についての報告。例: `mart.sales` とその依存閉包
* `inv` — 確認を通った呼び出し。例: 操作 `read`、枠組み `dbt`
* `k` — 明示された組合せ。例: dbt・googlesql・bigquery
* `t` — コマンドで指定された対象の名前。例: `mart.sales` -/
theorem delivered_target (i : ReadInput) (rep : ReadReport) (tr : TargetReport)
    (h : (readAnswer i).outcome = .delivered) (hr : (readAnswer i).report = some rep)
    (ht : rep.target = some tr) :
    ∃ inv k t, Cli.parse ⟨i.operation, i.options⟩ = .ok inv ∧ inv.combination = some k ∧
      (k.supported = true ∧ Cli.parseFramework k.framework = some rep.reading.extraction.framework ∧
        rep.reading.config.dialect = k.dialect ∧ rep.reading.config.engine = k.engine) ∧
      rep.reading.malformed = [] ∧ rep.reading.unsupported = [] ∧
      Consistent rep.reading.extraction.content ∧
      resolveTarget rep.reading.extraction.content t = .ok tr.name ∧
      targetClosure rep.reading.extraction.content tr.name = some tr.closure ∧
      closureMissing rep.reading.extraction.content tr.closure = [] ∧
      closureUnsupported rep.reading.extraction.content tr.closure = [] ∧
      tr.sources = closureSources rep.reading.extraction.content tr.closure := by
  obtain ⟨inv, rep', hp, -, hr', -, hj, -, -, htj⟩ :=
    read_delivered i ((read_exit_zero_iff i).2 h)
  rw [hr] at hr'
  cases hr'
  obtain ⟨hm, hc, hcons, hu, htarget⟩ := judge_delivered inv rep.reading hj
  rw [ht] at htj
  cases hg : inv.get .target with
  | none =>
    exfalso
    have hprob := (problems_eq_nil_iff _).2 hcons
    simp [judge, hm, hc, hprob, hu, hg] at htj
  | some t =>
    obtain ⟨x, C, hres, hcl, hmiss, huns, hrep⟩ := htarget t hg
    rw [hrep] at htj
    cases htj
    have hk : ∃ k, inv.combination = some k := by
      cases hk : inv.combination with
      | some k => exact ⟨k, rfl⟩
      | none =>
        exfalso
        unfold readAnswer at h
        simp only [hp, hk] at h
        split at h
        · cases h
        · split at h <;> cases h
    obtain ⟨k, hk⟩ := hk
    exact ⟨inv, k, t, hp, hk, Cli.combination_checked inv _ _ hc k hk, hm, hu, hcons, hres, hcl,
      hmiss, huns, rfl⟩

/-- 題名: 依存閉包に、必要なコンパイル結果が与えられていない dbt の増分更新のモデルがあれば、ほかに拒否する理由の無い読み取りは「入力が使えない」（終了コード 3）で終わる

**対象の依存閉包に、必要なコンパイル結果が与えられていないモデルとして読み取られたノードがあれば、
対象についての判定は「入力が使えない」（終了コード 3）である。** 前提にあるのは、判定が対象まで進む
こと（成果物が使えて、組合せが一致し、内容が整合し、成果物の全体について対応範囲外のものが無い）で
ある。どれかが欠ければ、その理由で先に終わり、答えは届かない（`judge_delivered`）。

変数:
* `inv` — コマンドの呼び出し。例: `read --framework dbt … --target shop.mart.orders_current`
* `r` — 読み取ったもの。例: 増分の状態のコンパイル結果なしで読んだ dbt のプロジェクト
* `t` — 指定された対象の名前。例: `shop.mart.orders_current`
* `x` — その名前が指すノード。例: `shop.mart.orders_current`
* `C` — 対象の依存閉包。例: `stg_orders`、`orders_current`
* `n` — 依存閉包にある、必要なコンパイル結果が与えられていないノード。例: `orders_current` -/
theorem missing_result_judged (inv : Cli.Invocation) (r : Reading) (t x : String)
    (C : List String) (n : RawNode)
    (hm : r.malformed = []) (hc : Cli.combinationOutcome inv r.extraction.framework r.config = none)
    (hp : Consistent r.extraction.content) (hu : r.unsupported = [])
    (ht : inv.get .target = some t) (hr : resolveTarget r.extraction.content t = .ok x)
    (hC : targetClosure r.extraction.content x = some C)
    (hn : n ∈ r.extraction.content.nodes) (hnC : n.name ∈ C)
    (hk : n.kind = .other Dbt.noIncrementalResult ∨ n.kind = .other Dbt.noFullRefreshResult) :
    (∃ m, (judge inv r).1 = .input (.artifact m)) ∧ Cli.exitCode (judge inv r).1 = 3 := by
  have hmiss : closureMissing r.extraction.content C ≠ [] := by
    have : (n.name, kindName n.kind) ∈ closureMissing r.extraction.content C := by
      unfold closureMissing
      refine List.mem_flatMap.2 ⟨n.name, hnC, ?_⟩
      rw [find_by_name _ hp.unique n hn]
      have : missingResultKind n.kind = true := by
        rcases hk with h | h <;> simp [missingResultKind, h]
      simp [this]
    exact List.ne_nil_of_mem this
  have hj : (∃ m, (judge inv r).1 = .input (.artifact m)) ∨ judge inv r = judgeTarget r.extraction.content r.sameBranches t := by
    simp only [judge, hm, hc, (problems_eq_nil_iff _).2 hp, hu, ht]
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr rfl
  rcases hj with ⟨m, hj⟩ | hj
  · exact ⟨⟨m, hj⟩, by rw [hj]; rfl⟩
  rw [hj]
  exact missing_result_unusable _ _ t x C hr hC hmiss

/-- 題名: 依存閉包の外のノードと宣言が違っても、依存閉包の中の対応範囲外の理由は変わらない

**2 つの読み取り結果で、依存閉包のどの名前を引いても同じノードが見つかるなら、依存閉包の中の
「対応範囲の外にある理由」は同じである。** 閉包の外に何があるか（操作、フック、前後に文を実行する
テーブル）は、この判定に入らない。

変数:
* `e` — 読み取った内容。例: 操作 `op_purge_old_events` を含む内容
* `e'` — 別の内容。例: その操作の無い内容
* `C` — 対象の依存閉包。例: `stg.orders`、`mart.sales`
* `n` — 依存閉包の名前。例: `stg.orders` -/
theorem closureUnsupported_congr (e e' : Content) (C : List String)
    (h : ∀ n ∈ C, e.nodes.find? (·.name == n) = e'.nodes.find? (·.name == n)) :
    closureUnsupported e C = closureUnsupported e' C := by
  unfold closureUnsupported
  induction C with
  | nil => rfl
  | cons a C ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun n hn => h n (List.mem_cons_of_mem _ hn)]

/-- 題名: 依存閉包に不足も対応範囲外の理由も無ければ、閉包の外に何があっても対象は拒否されず、外にあるものは一覧に挙がるだけである

**対象の名前が決まり、その依存閉包に、必要なコンパイル結果の不足も、対応範囲外の理由も無ければ、
対象についての判定は「答えを届けた」である。** 閉包の外にあって対応しているノードでないものは、
報告の一覧（`outsideUnanalysed`）に挙がるだけで、判定を変えない。

変数:
* `e` — 読み取った内容。例: 操作 `op_purge_old_events` を含む内容
* `same` — 2 つのコンパイル済みコードが同じ増分更新のノードの名前。例: 空
* `t` — 指定された対象の名前。例: `mart.sales`
* `x` — その名前が指すノード。例: `mart.sales`
* `C` — 対象の依存閉包。例: `stg.orders`、`mart.sales` -/
theorem outside_never_rejects (e : Content) (same : List String) (t x : String)
    (C : List String) (hr : resolveTarget e t = .ok x) (hc : targetClosure e x = some C)
    (hm : closureMissing e C = []) (hu : closureUnsupported e C = []) :
    judgeTarget e same t = (.delivered,
      some ⟨x, C, closureSources e C, [], outsideUnanalysed e C, C.filter same.contains⟩) := by
  simp only [judgeTarget, hr, hc, hm, hu]

/-- 題名: 依存閉包の外からの干渉が無いことは、どの読み取りでも、外部で確認する前提の一覧に挙がる

変数:
* `r` — 読み取ったもの。例: Dataform のコンパイル結果の読み取り -/
theorem noInterference_listed (r : Reading) : noInterferencePremise ∈ outsidePremises r := by
  rw [outsidePremises]
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ List.mem_cons_self))

/-- 題名: 閉包について挙げる前提から外れるのは、一部のノードについての文で、閉包のどのノードにも当たらないものだけであり、期限についての文は、宣言が無いときに短い文に替わる

コンパイル結果の状態についての文は、当たるノードが無くても、無くなるのではなく、SQL が変わらないことだけの文に替わる。

**A premise is left out only where nothing in the closure is concerned.**

変数:
* `r` — 読み取ったもの。例: dbt のコンパイル結果の読み取り
* `nodes` — 閉包のノード
* `declared` — 閉包に、分割の期限の宣言があるかどうか
* `p` — 前提の文 -/
theorem closurePremises_spec (r : Reading) (nodes : List RawNode) (declared : Bool) (p : String) (h : p ∈ outsidePremises r) :
    p ∈ closurePremises r nodes declared ∨
      (p ∈ nodePremises ∧ (∀ n ∈ nodes, n.concerned p = false) ∧ (p = compileStatePremise → compileSamePremise ∈ closurePremises r nodes declared)) ∨
      (p = expirationPremise ∧ declared = false ∧ undeclaredExpirationPremise ∈ closurePremises r nodes declared) := by
  by_cases h1 : p ∈ nodePremises ∧ nodes.any (·.concerned p) = false
  · exact .inr (.inl ⟨h1.1, by simpa using h1.2, fun e => List.mem_filterMap.2 ⟨p, h, by rw [premiseFor, ite_eq_left h1, ite_eq_left e]⟩⟩)
  · by_cases h2 : p = expirationPremise ∧ declared = false
    · exact .inr (.inr ⟨h2.1, h2.2, List.mem_filterMap.2 ⟨p, h, by rw [premiseFor, ite_eq_right h1, ite_eq_left h2]⟩⟩)
    · exact .inl (List.mem_filterMap.2 ⟨p, h, by rw [premiseFor, ite_eq_right h1, ite_eq_right h2]⟩)

theorem placed_filterReader (closure : List String) (a t : String) : (filterReader a t).placed closure = filterReader a t := by
  have h : flagCodes.contains (filterReader a t).code = false := show flagCodes.contains "setting_premise" = false by decide +kernel
  rw [Warning.placed, h]; rfl

theorem expiration_listed (r : Reading) : expirationPremise ∈ outsidePremises r := by
  simp only [outsidePremises, List.mem_append, List.mem_cons, true_or, or_true]

-- a long text is one term per character
set_option maxRecDepth 4000 in
theorem expiration_general : expirationPremise ∉ nodePremises := by
  simp only [nodePremises, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨Ask.full_ne rfl, Ask.full_ne rfl, Ask.full_ne rfl, Ask.full_ne rfl, Ask.full_ne rfl, Ask.full_ne rfl, Ask.full_ne rfl, Ask.full_ne rfl, Ask.full_ne rfl⟩

theorem concernedNodes_mem {r : Reading} {nodes : List RawNode} {n : RawNode} {p : String} (hn : n ∈ nodes) (hp : p ∈ outsidePremises r)
    (h : n.concerned p = true) : ∃ x ∈ concernedNodes r nodes, x.1 = p ∧ n.name ∈ x.2 := by
  have hm : p ∈ nodePremises := by
    simp only [RawNode.concerned, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨-, (((((((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩⟩ <;> simp only [nodePremises, List.mem_cons, h, true_or, or_true]
  unfold concernedNodes
  exact ⟨_, List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hm, List.contains_iff_mem.2 hp⟩, rfl⟩, rfl, List.mem_map.2 ⟨n, List.mem_filter.2 ⟨hn, h⟩, rfl⟩⟩

-- a long text is one term per character
set_option maxRecDepth 4000 in
theorem noInterference_kept (r : Reading) (nodes : List RawNode) (declared : Bool) :
    noInterferencePremise ∈ closurePremises r nodes declared := by
  rcases closurePremises_spec r nodes declared noInterferencePremise (noInterference_listed r) with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · simp only [nodePremises, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> exact absurd h (Ask.full_ne rfl)
  · exact absurd h (Ask.full_ne rfl)

/-- 題名: 操作 read が答えを届けたときの文は、どの報告でも、読み取りだけが成功し検証は行われていないことを述べる文で始まる

変数:
* `rep` — 読み取りの報告。例: ノード 31 個の読み取りの報告
* `rest` — その後に続く文。例: 対象を指定していないことを述べる文 -/
theorem deliveredMessage_first (rep : ReadReport) :
    ∃ rest : String, rep.deliveredMessage = readingOnlySentence ++ rest := by
  unfold ReadReport.deliveredMessage
  simp only [String.append_assoc]
  exact ⟨_, rfl⟩

/-- 題名: 操作 read の答えが、検証の報告になることは無い

**操作 `read` の結果が「検証の報告」になることは、どの入力でも無い。** 終了コード 0 で終わるのは、
「答えを届けた」ときだけである（`read_exit_zero_iff`）。

変数:
* `i` — シェルが渡したもの。例: `read --framework dbt …` のコマンドラインと成果物の内容
* `r` — 検証の報告（どの報告でもない） -/
theorem readAnswer_never_verifies (i : ReadInput) (r : Report) :
    (readAnswer i).outcome ≠ .verified r := by
  intro h
  have := readAnswer_kind i
  rw [h] at this
  cases this

end Flowtract.Adapter
