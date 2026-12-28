import Flowtract.Assess.Summary

/-!
# Flowtract.Assess.Overview — the whole picture first, and what to do next

A diagnosis lists every obstacle. A reader first wants to know something else: of how many final
tables is what known (`Standing`), and what can be done now. Both are computed from the diagnosis; no
priority is proposed, and nothing is guessed.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Json)

/-! ## What to do next -/

/-- 意味: 名前が、問い合わせの文にそのまま書いてよい文字だけからなるか。成果物の名前は信頼できない入力なので、
それ以外の文字を含む名前を、実行される文に入れない。 -/
def plainName (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => c.isAlphanum || c == '_' || c == '-'

/-- 意味: テーブルの完全な名前を、データセットとテーブルの名前に分ける。使ってよい文字だけの 3 つの部分でなければ「なし」。
`INFORMATION_SCHEMA.COLUMNS` は、BigQuery の情報のビュー自身の列を答えないので、その名前（`Schema.metadataName`）も「なし」。 -/
def datasetOf (table : String) : Option (String × String) :=
  if Schema.metadataName table then none else
  match table.splitOn "." with
  | [p, d, t] => if plainName p && plainName d && plainName t then some (p ++ "." ++ d, t) else none
  | _ => none

/-- The statement that asks for the columns of the given tables; none if no name can be written
into it. It reads `INFORMATION_SCHEMA` only, no row of a table. The second view states the collation of the texts inside a STRUCT, the third the kind of the table.

意味: 挙げたテーブルの列と、STRUCT の中の文字の照合順序と、テーブルの種別を、`INFORMATION_SCHEMA` から取り出す問い合わせの行。テーブルの行は読まない。名前を書ける
テーブルが無ければ空。Flowtract はこれを表示するだけで、実行しない。 -/
def metadataQuery (tables : List String) : List String :=
  let known := tables.filterMap datasetOf
  let sets := (known.map (·.1)).eraseDups
  sets.zipIdx.flatMap fun (d, k) =>
    (if k = 0 then [] else ["UNION ALL"]) ++
      ["SELECT c.table_catalog, c.table_schema, c.table_name, c.column_name, c.ordinal_position, c.is_nullable, c.data_type, c.collation_name, f.field_collations, t.table_type",
       "FROM `" ++ d ++ ".INFORMATION_SCHEMA.COLUMNS` AS c",
       "LEFT JOIN (SELECT table_name, column_name, ARRAY_AGG(STRUCT(field_path, collation_name)) AS field_collations",
       "  FROM `" ++ d ++ ".INFORMATION_SCHEMA.COLUMN_FIELD_PATHS` WHERE field_path != column_name AND data_type LIKE '%STRING%' GROUP BY table_name, column_name) AS f",
       "ON f.table_name = c.table_name AND f.column_name = c.column_name",
       "LEFT JOIN `" ++ d ++ ".INFORMATION_SCHEMA.TABLES` AS t ON t.table_name = c.table_name",
       "WHERE c.table_name IN (" ++ ", ".intercalate ((known.filter (·.1 == d)).map fun x => "'" ++ x.2 ++ "'") ++ ")"]

/-- A step the reader can take now.

意味: 診断の結果から決まる、次にできること。順序は優先順位ではなく、先に済ませないと次が分からない順である。 -/
inductive NextStep where
  /-- Nodes of the compiled project have a defect. -/
  | repair (nodes : List String)
  /-- These operations make a declared input table with other columns than are declared. -/
  | correctDeclaration (nodes : List String)
  /-- The list of the declared contracts has a fault, shown at the first node that meets it. -/
  | correctContracts (nodes : List String)
  /-- Compile results of incremental models are missing. -/
  | compileResults (nodes : List String)
  /-- The columns of these external input tables are not known. -/
  | metadata (tables : List String)
  /-- The SQL of these tables of the project does not show their columns, and other nodes read them. -/
  | nodeColumns (tables : List String)
  /-- The columns of these external input tables are not known, and an operation of the project makes the tables. -/
  | declareMade (tables : List String)
  /-- Tables the SQL reads without the project declaring them. -/
  | declareSource (nodes : List String)
  /-- Nodes that read a table of the project without a declared order. -/
  | declareOrder (nodes : List String)
  /-- Nodes that read their own table where nothing is seen to make it first. -/
  | firstRun (nodes : List String)
  | contract (nodes : List String)
  | unsupported (nodes : List String)
  /-- The SQL behind these tables could not be analysed or not be examined as a whole, and no missing information explains it. -/
  | examine (tables : List String)
  | formalize (tables : List String)

def NextStep.word : NextStep → String
  | .repair _ => "repairProject"
  | .correctDeclaration _ => "correctDeclaration"
  | .correctContracts _ => "correctContracts"
  | .compileResults _ => "addCompileResults"
  | .metadata _ => "getMetadata"
  | .nodeColumns _ => "getMetadataOfProjectTables"
  | .declareMade _ => "declareMadeTables"
  | .declareSource _ => "declareSource"
  | .declareOrder _ => "declareDependency"
  | .firstRun _ => "checkFirstRun"
  | .contract _ => "declareContract"
  | .unsupported _ => "reportUnsupported"
  | .examine _ => "readObstacles"
  | .formalize _ => "canFormalize"

def NextStep.names : NextStep → List String
  | .repair ns | .correctDeclaration ns | .correctContracts ns | .compileResults ns | .metadata ns | .nodeColumns ns | .declareMade ns | .declareSource ns | .declareOrder ns | .firstRun ns | .contract ns | .unsupported ns | .examine ns | .formalize ns => ns

/-- 意味: 未対応の機能を報告する先と、そこに書いてはならないこと。送るのは利用者であり、許しなく送らないことは `Applicability.Permission.sendOut` が述べる。 -/
def reportPlace : String :=
  "https://github.com/januaraid/flowtract/issues/new?template=feature_request.yml (public: nothing confidential belongs there, so no SQL, no name of a table or a project and no part of this diagnosis; name the feature and make up an example; https://github.com/januaraid/flowtract/blob/main/docs/feedback-guide.md says how)."

def NextStep.text : NextStep → String
  | .repair _ => "The compiled project has nodes with a defect. Show them to the user; after the repair, compile again. Until then translate and verify refuse the whole project."
  | .correctContracts _ => "The external contracts declared in the Lean project cannot be used as they are. The details of these nodes say what to correct. No query is analysed before, so little else is known yet: correct the contracts first and run the diagnosis again."
  | .correctDeclaration _ => "These operations make a table whose declared columns differ from those the statements give it. The details of the node show both. Correct the declaration in the Lean project (or the metadata), or show the user the SQL if the declaration is what is meant. Until then translate and verify refuse every table that depends on the operation."
  | .compileResults _ => "These incremental models need the other compile results of dbt (--compiled-incremental, --compiled-full-refresh)."
  | .metadata _ => "The columns of these external input tables are not known. The conversion needs them for every declared dependency, and the SQL that reads such a table could not be analysed. With the user's permission, get their metadata (names and types of columns, no rows) and run the same command with --metadata <file>. This can settle what is not determined yet; a table counted as outside the range has a feature that metadata does not make supported."
  | .nodeColumns _ => "The columns of these tables of the project are not known, because their own SQL could not be analysed; the nodes that read them were looked at by their words only. If the tables exist, metadata of them (names and types of columns, no rows; with the user's permission) lets the next diagnosis look behind them: put them into the same file and run the same command with --metadata <file>. What is found that way is marked as resting on assumed columns and counted apart, and no table comes within the range by it."
  | .declareMade _ => "The columns of these external input tables are not known either, but an operation of the project itself makes the tables, so they need not exist yet and metadata of them can be missing or old. Take the columns from the statement that makes the table (the details of the node that reads it name the operation) and declare them in the Lean project; flowtract translate compares the declaration with that statement."
  | .declareSource _ => "The SQL of these nodes reads or writes a table that is neither built nor declared by the project. The details of the node name it, and a name of the project that resembles it; ask the user whether the declaration is missing. To let the diagnosis go on, get metadata of the table (bq show --format=json <project>:<dataset>.<table>; with the user's permission), put them into the same file and run the same command with --metadata <file>; nothing has to be compiled again. The missing declaration stays an obstacle until the project declares the table and the node refers to it (ref, source or dependencies)."
  | .declareOrder _ => "These nodes read a table that the project makes, and no declared dependency says which of the two runs first. What they read can then differ from run to run. Ask the user what is meant: if the rows of the same run, declare the dependency (Dataform: ref; dbt: ref); if the rows of earlier runs, Flowtract does not follow that in this place yet."
  | .firstRun _ => "These nodes read their own table at a point where nothing in the artifact is seen to have made it, or where that cannot be told. A run without the table then fails. The details of the node say what is known and how to repair it. Whether the table exists already is not known from the artifact: ask the user, and whether the first run has to work."
  | .contract _ => "These nodes call a function or a model whose meaning is not known to Flowtract. The diagnosis is complete without it. To go on, find out with the user what may be relied on; it is declared as an external contract in the Lean project (flowtract describe, rule contractSaysWhatIsKnown), which the next diagnosis reads with --project <dir>. What the SQL shows about each call stands under DETAILS (contractsNeeded in the JSON form); the type of a result is known from it only for a built-in function the analyzer knows."
  | .unsupported _ => "These nodes, each a final table or one it depends on, use a feature this version does not support; the details of each node say which. The user can report it: " ++ reportPlace ++ " Do not rewrite the SQL only to get past it."
  | .examine _ => "The SQL behind these tables could not be analysed or not be examined as a whole, and no missing information was found that explains it. Read the message of the node under DETAILS. If it names an error in the SQL, show it to the user: BigQuery may refuse the statement too. If BigQuery runs the SQL, or the message says that a part was not examined, the user can report it: " ++ reportPlace
  | .formalize _ => "For these final tables requirements can be written now: flowtract init, then flowtract instruct --task formalize. Whether a requirement can be proved is not known yet."

/-- 意味: ノード自身の妨げか、対象の閉包の全体についての妨げに、`p` に当てはまるものがあるノードの名前。 -/
def nodesWhere (r : Result) (p : Obstacle → Bool) : List String :=
  ((r.nodes.filter fun n => n.counted.any p).map (·.name) ++ (r.targets.filter fun t => t.own.any p).map (·.name)).eraseDups

/-- 意味: 妨げが、ノードを止めてある設定（Dataform の `disabled`、dbt の `enabled`）についてのものか。利用者が選んだことであり、足りない機能ではない。 -/
def Feature.switchedOff : Feature → Bool
  | .setting w => w.text == "disabled" || w.text == "enabled"
  | _ => false

/-- 意味: 未対応の機能として報告するとよい妨げか。止めてあることと、順序を宣言せずに読むことは、区分は「対応していない機能」のままだが、報告するものには数えない。 -/
def Obstacle.reportable (o : Obstacle) : Bool := o.cls == .unsupported && !o.feature.switchedOff && o.feature != .matter .unorderedRead

/-- 意味: 報告するとよい、未対応の機能を使うノード。最終テーブルでも、その依存閉包のノードでもないものは、詳しい一覧（`DETAILS`）だけに載る。 -/
def toReport {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let under := Lookup.setOf (underFinals b r)
  (nodesWhere r (·.reportable)).filter under.contains

/-- 意味: ある操作が、自分のテーブルのほかに作るテーブルか。 -/
def Result.makes (r : Result) (s : String) : Bool := r.nodes.any fun n => n.parts.any (·.makes.contains s)

/-- 意味: スキーマの分からない外部の入力テーブルのうち、プロジェクトの操作が作るのではないもの。メタデータを求めるのは、これだけである。 -/
def toFetch {sha : ByteArray → String} (b : Base sha) (r : Result) : List String := (withoutSchema b r).filter fun s => !r.makes s

/-- 意味: 列が SQL からもメタデータからも分からず、ほかのノードが読むか依存するプロジェクトのテーブル。これのメタデータがあれば、その下流を調べられる。契約の一覧に誤りがあれば、直すまでどのクエリも解析できないので、空。 -/
def columnsWanted {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  if r.nodes.any (·.obstacles.any (·.feature == .matter .contractList)) then [] else
  let read := Lookup.setOf (r.nodes.flatMap fun n => (n.deps ++ n.reads).filter (· != n.name))
  (r.nodes.filter fun n => n.sort.buildsRelation && n.table.isNone && (b.sentFor n.name).isNone && read.contains n.name).map (·.name)

/-- 意味: 次にできることの一覧。当てはまるものだけを挙げる。未対応の機能も使うノードには、契約を求めない。契約だけでは範囲に入らないからである。 -/
def nextSteps {sha : ByteArray → String} (b : Base sha) (r : Result) : List NextStep :=
  let matter (ms : List Matter) (o : Obstacle) : Bool := ms.any fun m => o.feature == .matter m
  let unsupported := nodesWhere r (·.cls == .unsupported)
  [NextStep.repair (nodesWhere r fun o => o.cls == .defectiveInput && !matter [.defectiveDependency, .wrongDeclaration, .ownTableAbsent] o),
    .correctDeclaration (nodesWhere r (matter [.wrongDeclaration])),
    .correctContracts (nodesWhere r fun o => matter [.contractList] o && o.roots.isEmpty),
    .compileResults (nodesWhere r (matter [.missingCompileResult])),
    .metadata (toFetch b r),
    .nodeColumns (columnsWanted b r),
    .declareMade ((withoutSchema b r).filter r.makes),
    .declareSource (nodesWhere r (matter [.unknownTable, .metadataView])),
    .declareOrder (nodesWhere r (matter [.unorderedRead])),
    .firstRun (nodesWhere r (matter [.ownTableAbsent, .ownTableUnsure])),
    .contract ((nodesWhere r (·.cls == .additionalDefinition)).filter fun n => !unsupported.contains n),
    .unsupported (toReport b r),
    .examine (((summarised b r).filter (·.standing == .undetermined)).map (·.name)),
    .formalize (((summarised b r).filter (·.classes.contains .inRange)).map (·.name))].filter (!·.names.isEmpty)

/-- 題名: クエリが読むか依存先に宣言されているのに、スキーマの分からない外部の入力テーブルがあれば、そのすべての名前を挙げて、メタデータを求めるか、作る文から宣言する手順が示される

**A missing schema always leads to a next step that names it**: to get metadata, or, where an operation of the project makes the table,
to declare its columns from that statement.

変数:
* `s` — テーブルの完全な名前。例: `my-project.raw.orders` -/
theorem missing_schema_asked {sha : ByteArray → String} (b : Base sha) (r : Result) (s : String) :
    s ∈ withoutSchema b r ↔ ∃ x ∈ nextSteps b r, ∃ ts, x = (if r.makes s then .declareMade ts else .metadata ts) ∧ s ∈ ts := by
  constructor
  · intro h
    cases hm : r.makes s with
    | false =>
      have hs : s ∈ toFetch b r := List.mem_filter.2 ⟨h, by simp [hm]⟩
      refine ⟨.metadata (toFetch b r), List.mem_filter.2 ⟨by simp, ?_⟩, _, by simp, hs⟩
      have : toFetch b r ≠ [] := List.ne_nil_of_mem hs
      simpa [NextStep.names] using this
    | true =>
      have hs : s ∈ (withoutSchema b r).filter r.makes := List.mem_filter.2 ⟨h, hm⟩
      refine ⟨.declareMade ((withoutSchema b r).filter r.makes), List.mem_filter.2 ⟨by simp, ?_⟩, _, by simp, hs⟩
      have : (withoutSchema b r).filter r.makes ≠ [] := List.ne_nil_of_mem hs
      simpa only [NextStep.names, Bool.not_eq_true', List.isEmpty_eq_false_iff] using this
  · rintro ⟨x, hx, ts, rfl, hs⟩
    have := (List.mem_filter.1 hx).1
    cases hm : r.makes s with
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_cons, reduceCtorEq, NextStep.metadata.injEq, false_or, List.not_mem_nil, or_false] at this
      exact (List.mem_filter.1 (this ▸ hs)).1
    | true =>
      simp only [hm, ↓reduceIte, List.mem_cons, reduceCtorEq, NextStep.declareMade.injEq, false_or, List.not_mem_nil, or_false] at this
      exact (List.mem_filter.1 (this ▸ hs)).1

/-- 題名: 最終テーブルか、その依存閉包のノードで、止めてあることと、順序を宣言せずに読むことのほかに、未対応の機能が 1 つでもあるものは、報告できるノードとして挙がる

**Only a node that is merely switched off, or on which no final table depends, is left out** of the nodes whose feature is
worth reporting. What is left out stands under DETAILS (`obstacle_shown`).

変数:
* `n` — ノードの診断
* `o` — その妨げ。例: 種別が materialized view であること
* `t` — そのノード自身か、そのノードを依存閉包に持つ最終テーブル -/
theorem unsupported_reported {sha : ByteArray → String} (b : Base sha) (r : Result) (n : NodeReport) (hn : n ∈ r.nodes)
    (o : Obstacle) (ho : o ∈ n.counted) (hc : o.cls = .unsupported) (hs : o.feature.switchedOff = false) (hu' : o.feature ≠ .matter .unorderedRead)
    (t : TargetReport) (ht : t ∈ summarised b r) (hin : n.name = t.name ∨ n.name ∈ t.closure) :
    ∃ x ∈ nextSteps b r, ∃ ns, x = .unsupported ns ∧ n.name ∈ ns := by
  have hu : n.name ∈ underFinals b r := List.mem_flatMap.2 ⟨t, ht, List.mem_cons.2 hin⟩
  have h : n.name ∈ toReport b r := by
    refine List.mem_filter.2 ⟨?_, by rw [Lookup.setOf_contains]; exact List.contains_iff_mem.2 hu⟩
    refine List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hn, ?_⟩)))
    exact List.any_eq_true.2 ⟨o, ho, by simp [Obstacle.reportable, hc, hs, hu']⟩
  refine ⟨.unsupported (toReport b r), List.mem_filter.2 ⟨by simp, ?_⟩, _, rfl, h⟩
  have : toReport b r ≠ [] := List.ne_nil_of_mem h
  simpa [NextStep.names] using this

/-- 題名: 順序を宣言せずにプロジェクトのテーブルを読むノードは、どれも、順序を宣言するという手順に名前が挙がる

`unsupported_reported` が除くものである。

変数:
* `n` — ノードの診断
* `o` — その妨げ -/
theorem unordered_reported {sha : ByteArray → String} (b : Base sha) (r : Result) (n : NodeReport) (hn : n ∈ r.nodes)
    (o : Obstacle) (ho : o ∈ n.counted) (hf : o.feature = .matter .unorderedRead) :
    ∃ x ∈ nextSteps b r, ∃ ns, x = .declareOrder ns ∧ n.name ∈ ns := by
  have h : n.name ∈ nodesWhere r (fun o => [Matter.unorderedRead].any fun m => o.feature == .matter m) :=
    List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hn, List.any_eq_true.2 ⟨o, ho, by simp [hf]⟩⟩)))
  refine ⟨.declareOrder _, List.mem_filter.2 ⟨by simp, ?_⟩, _, rfl, h⟩
  have := List.ne_nil_of_mem h
  simpa only [NextStep.names, Bool.not_eq_true', List.isEmpty_eq_false_iff] using this

/-- 題名: 冒頭で「判定できない」に数えられる最終テーブルは、どれも、次にすることの中に名前が挙がる

**A table that could not be analysed is never left without a next step.**

変数:
* `t` — 集計する対象の 1 つ -/
theorem undetermined_step {sha : ByteArray → String} (b : Base sha) (r : Result) (t : TargetReport) (ht : t ∈ summarised b r)
    (h : t.standing = .undetermined) : ∃ x ∈ nextSteps b r, ∃ ns, x = .examine ns ∧ t.name ∈ ns := by
  have hm : t.name ∈ ((summarised b r).filter (·.standing == .undetermined)).map (·.name) :=
    List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simp [h]⟩)
  refine ⟨.examine _, List.mem_filter.2 ⟨by simp, ?_⟩, _, rfl, hm⟩
  have := List.ne_nil_of_mem hm
  simpa only [NextStep.names, Bool.not_eq_true', List.isEmpty_eq_false_iff] using this

/-! ## Contracts that could be declared -/

/-- 意味: 外部契約を宣言すれば除けるはずの妨げ 1 つと、契約の案を作るために分かっていること。ノード、妨げ、呼び出し、ノードに、契約が無いことの結果ではない
ほかの妨げ（`Obstacle.follows`）もあるか。 -/
structure ContractNeed where
  node : String
  obstacle : Obstacle
  calls : List Provisional.Call
  /-- What is known of the calls in this part where `calls` has nothing: table functions, models, aggregate functions, built-in functions
  without a meaning, and statements only the words of which are known. -/
  forms : List Wanted
  others : Bool

/-- 意味: 妨げ `o` がいう関数の、ノードの中の呼び出し。 -/
def callsFor (n : NodeReport) (o : Obstacle) : List Provisional.Call :=
  n.parts.flatMap fun p => p.calls.filter fun c => o.part == some p.part && o.tells (ofUnknown p.part c.path)

/-- 意味: 妨げ `o` のあるクエリの中の、契約を書ける呼び出し。妨げの文に、関数かモデルの名前が出るものがあれば、それだけ。無ければ（モデルが分からない
など）、そのクエリのもののすべて。 -/
def formsFor (n : NodeReport) (o : Obstacle) : List Wanted :=
  let ws := n.parts.flatMap fun p => if o.part == some p.part then p.wanted else []
  let named := ws.filter fun w => (w.function :: w.models).any fun x => ((Feature.upper o.detail).splitOn (Feature.upper x)).length > 1
  if named.isEmpty then ws else named

/-- 意味: ノードに、契約では除けない妨げがあるか。冒頭の件数（`standing`）と同じく、契約が無いことの結果にすぎないもの（`Obstacle.follows`）は数えない。 -/
def NodeReport.beyondContract (n : NodeReport) : Bool := n.counted.any fun o => o.cls != .additionalDefinition && !o.follows

/-- 意味: 「追加の定義が必要」に区分された、ノードの妨げのすべて。 -/
def contractsNeeded (r : Result) : List ContractNeed :=
  r.nodes.flatMap fun n => (n.counted.filter (·.cls == .additionalDefinition)).map fun o =>
    ⟨n.name, o, callsFor n o, if (callsFor n o).isEmpty then formsFor n o else [], n.beyondContract⟩

/-- 意味: 書くことになる契約の書き出しと、それぞれを使うノードの名前。同じ契約で足りる呼び出しは、1 つにまとめる。 -/
def contractTexts (r : Result) : List (String × List String) :=
  let all := r.nodes.flatMap fun n => ((n.counted.filter (·.cls == .additionalDefinition)).flatMap fun o =>
    match n.parts.flatMap fun p => if o.part == some p.part then p.codes else [] with
    | [] => (formsFor n o).map (·.contract)
    | codes => codes).map fun t => (t, n.name)
  (all.map (·.1)).eraseDups.map fun t => (t, ((all.filter (·.1 = t)).map (·.2)).eraseDups)

/-- 題名: 契約の候補に「契約では除けない妨げもある」と書かれるノードは、「契約があれば範囲内」に数えられる対象の依存閉包には無い

**The list of contracts and the counts at the top say the same**: a table that is counted as waiting only for a contract has no node
of which the list says that a contract does not remove its other obstacles.

変数:
* `t` — 診断の対象
* `n` — その依存閉包のノードの診断。妨げは、どれも対象の妨げに入っている
* `h` — その対象が「契約があれば範囲内」に数えられること -/
theorem beyondContract_counted (t : TargetReport) (n : NodeReport) (hn : ∀ o ∈ n.counted, o ∈ t.obstacles) (h : t.standing = .needsDefinition) :
    n.beyondContract = false := by
  unfold NodeReport.beyondContract
  rw [List.any_eq_false]
  intro o ho
  rcases (needs_definition t h).2 o (hn o ho) with hc | ⟨_, hf⟩
  · simp [hc]
  · simp [hf]

/-- 題名: 外部契約が要るという妨げは、どのノードのものも、契約の候補の一覧に必ず載る

**No obstacle that a contract could remove is missing from the list.**

変数:
* `r` — 渡された結果
* `n` — ノードの診断
* `o` — その妨げ。例: 契約の無い関数の呼び出し -/
theorem contract_need_listed (r : Result) (n : NodeReport) (hn : n ∈ r.nodes) (o : Obstacle) (ho : o ∈ n.counted)
    (hc : o.cls = .additionalDefinition) : ∃ x ∈ contractsNeeded r, x.node = n.name ∧ x.obstacle = o := by
  refine ⟨⟨n.name, o, callsFor n o, if (callsFor n o).isEmpty then formsFor n o else [], n.beyondContract⟩, ?_, rfl, rfl⟩
  exact List.mem_flatMap.2 ⟨n, hn, List.mem_map.2 ⟨o, List.mem_filter.2 ⟨ho, by simp [hc]⟩, rfl⟩⟩

def callJson (c : Provisional.Call) : Json :=
  .obj [("function", .str c.name), ("nameCanBeDeclared", .bool (contractible c.name)),
    ("written", match c.written with | some s => .str s | none => .null),
    ("argumentTypes", Translate.strs c.arguments), ("argumentTypesRestOnAssumption", .bool (!c.settled)),
    ("resultType", if c.known then .str c.result else .null), ("analysedAsIfResultWere", if c.known then .null else .str c.result)]

def formJson (w : Wanted) : Json :=
  .obj [("function", .str w.function), ("form", .str w.form),
    ("arguments", .arr (w.params.map fun p => .obj [("name", if p.name = "" then .null else .str p.name),
      ("type", match p.type with | some t => .str t | none => .null)])),
    ("resultType", match w.result with | some t => .str t | none => .null), ("columnsRead", Translate.strs w.columns),
    ("notKnown", Translate.strs w.unknown)]

def needJson (x : ContractNeed) : Json :=
  .obj ([("node", .str x.node), ("feature", .str x.obstacle.feature.name)] ++
    (match x.obstacle.part with | some p => [("query", .str p.word)] | none => []) ++
    [("basis", .str x.obstacle.basis.word), ("detail", .str x.obstacle.detail), ("nodeHasOtherObstacles", .bool x.others),
      ("calls", .arr (x.calls.map callJson)), ("forms", .arr (x.forms.map formJson))])

/-! ## As a document and as text -/

/-- 意味: 対象の並びの件数の JSON。集計（`--summary counts`）の件数と同じもの。 -/
def overviewJson (ts : List TargetReport) : Json := (Counts.of ts).doc.toJson

def nextJson (x : NextStep) : Json :=
  .obj [("step", .str x.word), ("text", .str x.text), ("names", Translate.strs x.names)]

end Flowtract.Assess
