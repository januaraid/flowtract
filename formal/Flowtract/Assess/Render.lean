import Flowtract.Assess.Overview
import Flowtract.Assess.Cause

/-!
# Flowtract.Assess.Render — the diagnosis as a document and as text

The full diagnosis (`flowtract-assess-output/1`) names nodes, tables and columns of the
pipeline and quotes messages of the analyzer: it stays with the user. Every answer begins with
the statement that nothing was verified (`deliveredMessage`).
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Json)
open Flowtract.Translate (strs nat Final)

def format : String := "flowtract-assess-output/1"

/-- **The first statement of every diagnosis.**

意味: どの診断の答えも、最初に述べる文。診断を渡したこと、検証は何もしていないこと、「範囲内」が
要件の証明可能性を意味しないこと。 -/
def deliveredMessage : String :=
  "DIAGNOSIS DELIVERED; NOTHING WAS VERIFIED. A table \"" ++ Class.inRange.name ++ "\" is one whose compiled SQL, with its dependency closure, flowtract translate converts into the formal model. This does not say that a requirement can be proved for it, nor that a verification will be established. Exit code 0 of assess is not a verification result."

/-- 意味: 診断の限界と読み方。どの答えにも付ける、決まった文。 -/
def notes : List String :=
  [ "The classes: " ++ Class.inRange.name ++ " — the conversion delivers; " ++ Class.additionalDefinition.name ++
      " — a function or a model whose meaning has to be stated from outside (an external contract in the Lean project), or a call that differs from its contract; " ++ Class.unsupported.name ++
      " — a feature the present version gives no meaning to, or not in this form: the text of the obstacle says what is known about it; " ++ Class.defectiveInput.name ++
      " — a node of the compiled artifact has a defect, or depends on one that has: repair the project and compile again; or an operation makes a declared table with other columns than are declared: correct the declaration; " ++ Class.undetermined.name ++
      " — information is missing or the statement could not be analysed. Several can hold for one table; every obstacle found is listed.",
    "\"" ++ Class.inRange.name ++ "\" is not \"unconditional\": what a proof for the table will rest on or has to deal with is listed with the table (in the lines below it; restsOn in the JSON form): each of these where it applies: " ++ "; ".intercalate (Mark.all.map Mark.name) ++ ". Not listed, because they hold for every table: that the external input tables have the declared schemas, and the outside premises and the warnings of the reading (in the text form before these notes; outsidePremises and warnings in the JSON form). What else has to be confirmed for some of the tables stands before these notes too, with the number of tables (premisesOfTables in the JSON form, with the names and the full text). " ++ Mark.text .unprotected,
    "In the list of the nodes, \"no obstacle of its own\" speaks of the node alone; what its closure makes of it stands beside it. In the JSON form the classes under nodes are those of the node alone, and those of the table with its closure are under tables.",
    "The list of obstacles is not claimed to be complete: removing the listed ones can bring up others. Where an analysed statement could not be examined as a whole, that is an obstacle of its own (" ++
      Matter.name .notExamined ++ ") and the table counts as " ++ Class.undetermined.name ++ " too. Where a statement was not analysed (basis syntaxOnly), " ++
      Basis.text .syntaxOnly ++ ".",
    "Basis provisional: " ++
      Basis.text .provisional ++ ". It is done for the diagnosis only, to see what stands around the call, and never puts a table within the range. For a table function this is not possible: beyond the words of the SQL nothing of that statement is known.",
    "Basis statedType: " ++
      Basis.text .statedType ++ ". The contract is still missing, and nothing comes within the range by it. The columns that such a query gives are passed on, and a node that reads them has an obstacle of its own that says so (" ++ Matter.name .statedColumns ++ ").",
    "A statement the analyzer rejects may be invalid SQL, may rest on a schema that is not the real one, or may use a feature this analyzer build does not know; which of them is not known. Obstacles of such a statement can be missing from the list.",
    "Where an obstacle is \"not accepted by\" BigQuery or dbt itself (refusedBy in the JSON form), the pipeline cannot run as it is written, whatever Flowtract supports: repair it. Without these words nothing is said about whether BigQuery accepts it; above all, a statement the analyzer rejects is not known to be refused by BigQuery.",
    "Schemas that came from --metadata are what the file says. flowtract translate and verify read schemas from the Lean project only: before using them, declare the same columns there. That the real tables have these columns is confirmed outside Flowtract.",
    "Tests and assertions create no table; their SQL is not analysed, and they count neither as final tables nor among the nodes of a feature, except for a defect of the artifact, which is named for them too. A dependency on one only orders the execution. The code of a Python model is no SQL and is not looked at.",
    "The final tables are the tables and views no other table or view of the project reads, as far as the SQL shows it (where it does not, every declared dependency counts as read). An operation that declares an output (hasOutput) counts as a table, unless its statements are seen to make only external tables, models or indexes; such operations are counted apart; a table that another operation, a notebook or a data preparation writes is not known to be one and is not counted. Whether they are the ones that matter is for the people who own the pipeline." ]

def frameworkName : Cli.Framework → String
  | .dataform => "dataform"
  | .dbt => "dbt"

/-- 意味: 原因の内容。どこまで分かっているか、何の限界か、候補の見分け方。 -/
def causeJson (c : Cause) : Json :=
  .obj [("certainty", .str c.certainty.word), ("of", .arr (c.of.map fun x =>
    .obj ([("limit", .str x.limit.word), ("text", .str x.limit.text)] ++ if x.tell = "" then [] else [("tell", .str x.tell)])))]

/-- 意味: 種別 `kind` のノードの妨げの内容。BigQuery かツール自身が受け付けないと分かっていれば、その相手と根拠も書く。 -/
def obstacleJson (kind : String) (o : Obstacle) : Json :=
  .obj ([("feature", .str o.feature.name)] ++
    (match o.feature.words with | some w => [("inSql", .str w)] | none => []) ++
    [("class", .str o.cls.word)] ++
    (match o.part with | some p => [("query", .str p.word)] | none => []) ++
    [("basis", .str o.basis.word), ("detail", .str o.detail)] ++
    (match refusal? kind o with
      | some x => [("refusedBy", .str x.by_.word), ("ground", .str x.ground)]
      | none => []) ++
    if o.roots.isEmpty then [("cause", causeJson (cause kind o))] else [("comesFrom", strs o.roots)])

def classesJson (cs : List Class) : Json := strs (cs.map Class.word)

def modeName : Schema.Mode → String
  | .nullable => "NULLABLE"
  | .required => "REQUIRED"
  | .repeated => "REPEATED"

def columnJson (c : Schema.Column) : Json :=
  [("name", .str c.name), ("type", .str c.type.name), ("mode", .str (modeName c.mode))] |> fun fs => .obj (if c.pseudo then fs ++ [("pseudo", .bool true)] else fs)

def nodeJson (r : NodeReport) : Json :=
  .obj [("name", .str r.name), ("kind", .str r.kind), ("sort", .str r.sort.name),
    ("makesInsteadOfATable", match r.apart with | some a => .str a.name | none => .null),
    ("dependencies", strs r.deps), ("unreadDependencies", strs r.unread), ("classes", classesJson r.countedClasses),
    ("queries", .arr (r.parts.map fun p =>
      .obj [("query", .str p.part.word), ("basis", .str p.basis.word), ("reads", strs p.reads),
        ("uses", strs (p.used.map Feature.name)), ("usesUnderContract", strs (p.underContract.map Feature.name)), ("converted", .bool p.converted)])),
    ("columnsFrom", match r.table with | none => .null | some _ => .str (if r.rests || r.fromMetadata then "metadata" else if r.leans then "sqlAndStatedTypes" else "sql")),
    ("columns", match r.table with
      | some t => .arr (t.columns.map columnJson)
      | none => .null),
    ("obstacles", .arr (r.obstacles.map (obstacleJson r.kind)))]

/-- 意味: 契約の相手の書き方。例: `ML.PREDICT with the model shop.churn`。 -/
def calleeText (c : GoogleSql.Core.Callee) : String := c.fn ++ (match c.model with | some m => " with the model " ++ m | none => "") ++
  if c.variant = "" then "" else " (" ++ c.variant ++ ")"

/-- 意味: 変換された対象についての証明が、何に頼ることになるか。 -/
def restsFields (marks : List Mark) (r : Rests) : List (String × Json) :=
  [("statements", strs (marks.map Mark.name)), ("externalContracts", strs (r.declared.map calleeText)),
    ("propertiesFromDocumentation", strs (r.documented.map calleeText)),
    ("generatedPremises", .arr <| (r.premises.map fun p =>
      .obj [("kind", .str (Translate.sizeName p.1)), ("nodes", strs p.2)]) ++
      if r.clock.isEmpty then [] else [.obj [("kind", .str "currentTime"), ("nodes", strs r.clock)]]),
    ("datePartsFromTheMomentOfTheRun", strs r.moment), ("dependsOnWhoRuns", strs r.session),
    ("notProtectedByCondition", strs r.unprotected),
    ("failsForSomeData", .arr (r.limits.map fun p => .obj [("kind", .str (Mark.limit p.1).name), ("nodes", strs p.2)])), ("readAfterItsTablesWereBuilt", .bool r.laterRead),
    ("tablesThereBeforeTheRun", strs r.states), ("defaultTimeZoneUtc", .bool r.zone), ("writesDatetimeAsText", .bool r.datetime), ("inputsReadWithoutPartitionFilter", strs r.openInputs), ("statementsToConfirm", strs r.statements), ("nodesWithDeclaredKeys", strs r.keys),
    ("readsAnEarlierPointInTime", .bool r.earlier)]

def targetJson (t : TargetReport) : Json :=
  .obj [("name", .str t.name), ("kind", .str t.sort.name), ("final", .bool t.final),
    ("classes", classesJson t.classes), ("restsOn", (t.rests.map (.obj <| restsFields t.marks ·.shown)).getD .null), ("closure", strs (t.closure.filter (!Adapter.isSentName ·))), ("externalInputs", strs t.sources),
    ("obstacles", .arr (t.own.map (obstacleJson ""))),
    ("obstaclesOfNodes", .arr (((t.below.map (·.1)).eraseDups).map fun n =>
      .obj [("node", .str n), ("features", strs
        (((t.below.filter (·.1 == n)).map (·.2.feature.name)).eraseDups))]))]

/-- 意味: 入力テーブルのスキーマの出所。`contract` は、テーブルではなく、契約が名前を挙げるモデルかルーチンで、スキーマが要らないもの。`models` は、SQL がモデルとして挙げるもので、要るのはスキーマではなく契約であるもの。 -/
def schemaState {sha : ByteArray → String} (b : Base sha) (contracted models : List String) (s : String) : String :=
  if b.schemaUse.declared.contains s then "declared"
  else if b.schemaUse.metadata.contains s then "metadata"
  else if contracted.contains s then "contract"
  else if models.contains s then "model"
  else "missing"

/-- 意味: メタデータから列を得たテーブルのうち、文字の照合順序がメタデータからは分からないもの。照合順序は無いものとして診断する。 -/
def collationUnknown {sha : ByteArray → String} (b : Base sha) : List String :=
  b.schemaUse.metadata.filter b.schemaUse.collationUnknown.contains

/-- 意味: メタデータから列を得たテーブルについて、メタデータが述べ、列からは分からないこと。 -/
def metadataNotes {sha : ByteArray → String} (b : Base sha) : List (String × String) :=
  b.schemaUse.notes.filter fun n => b.schemaUse.metadata.contains n.1

/-- 意味: 欠陥のあるノードがある成果物についての注意。無ければ空。 -/
def defectsNote {sha : ByteArray → String} (b : Base sha) : List String :=
  if b.sound then [] else [Label.text .defectsText]

/-- 意味: 一部のテーブルについてだけ外で確かめる前提の、JSON での項目。何についてのものか、文の全体、テーブルの名前。 -/
def tablePremiseJson (x : TablePremise) : Json :=
  .obj [("about", .str (premiseTopic x.text).nameEn), ("text", .str x.text), ("tables", strs x.tables)]

/-- 意味: メタデータのうち、ノードでも宣言された入力でもなく、どのクエリも読まないテーブル。 -/
def unusedTables {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let read := readTables r
  b.schemaUse.unrelated.filter (!read.contains ·)

/-- The document `flowtract-assess-output/1`. -/
def json {sha : ByteArray → String} (b : Base sha) (r : Result) : Json :=
  let x := b.reading
  let read := readTables r
  let contracted := contractedInputs b r
  let models := uncontractedModels b r
  .obj [("schema", .str format), ("message", .str deliveredMessage), ("verification", .str Adapter.verificationState),
    ("framework", .str (frameworkName x.extraction.framework)),
    ("producer", .obj [("name", .str x.extraction.producer.1), ("version", .str x.extraction.producer.2),
      ("confirmed", .bool x.versionConfirmed)]),
    ("artifacts", .arr ((Translate.artifactsOf b.template.read).map fun a =>
      .obj [("option", .str a.1), ("name", .str a.2.1), ("sha256", .str a.2.2)])),
    ("target", match b.target with | some t => .str t | none => .null),
    ("overview", .obj [("finalTables", overviewJson (summarised b r)), ("allTables", overviewJson r.targets)]),
    ("nextSteps", .arr ((nextSteps b r).map nextJson)),
    ("missingSchemas", strs (withoutSchema b r)),
    ("contractsNeeded", .arr ((contractsNeeded r).map needJson)),
    ("contractTemplates", .arr ((contractTexts r).map fun x => .obj [("contract", .str x.1), ("nodes", strs x.2)])),
    ("metadataQuery", match metadataQuery (toFetch b r ++ columnsWanted b r) with | [] => .null | q => .str ("\n".intercalate q)),
    ("externalInputs", .arr ((externalInputs b).map fun s =>
      .obj [("table", .str s), ("schemaFrom", .str (schemaState b contracted models s)), ("read", .bool (read.contains s))])),
    ("collationUnknown", strs (collationUnknown b)),
    ("metadataNotes", .arr ((metadataNotes b).map fun n => .obj [("table", .str n.1), ("text", .str n.2)])),
    ("metadataNotUsed", .obj [("unrelatedTables", nat (unusedTables b r).length), ("unrelatedNames", strs (unusedTables b r)),
      ("refused", .arr (b.schemaUse.refused.map fun p => .obj [("table", .str p.1), ("reason", .str p.2)]))]),
    ("metadataOfUndeclaredTables", strs (b.schemaUse.unrelated.filter read.contains)),
    ("metadataDiffers", .arr ((r.nodes.filter (·.differs)).map fun n => .obj [("table", .str n.name),
      ("fromSql", .arr (((n.table.map (·.columns)).getD []).map columnJson)), ("fromMetadata", .arr (((n.given.map (·.columns)).getD []).map columnJson))])),
    ("tables", .arr (r.targets.map targetJson)),
    ("nodes", .arr (r.nodes.map nodeJson)),
    ("warnings", .arr (x.warnings.map Translate.warningJson)),
    ("outsidePremises", strs (premisesOf b r)), ("premisesOfTables", .arr ((tablePremises b r).map tablePremiseJson)),
    ("notes", strs (defectsNote b ++ notes))]

/-! ## The text for people -/

def classesText (cs : List Class) : String := " + ".intercalate (cs.map Class.name)

/-- 意味: 1 行に収めるため、改行を `\n` と書く。 -/
def oneLine (s : String) : String := (s.replace "\r" "").replace "\n" "\\n"

def featureText (f : Feature) : String :=
  f.name ++ (match f.words with | some w => " (" ++ w ++ ")" | none => "")

/-- 意味: 「範囲内」の対象の行に続けて書くこと。頼るものが無ければ空。どの印も、その名前で現れる。 -/
def restsText (t : TargetReport) : List String :=
  t.marks.map fun m => "      " ++ m.name ++ (match t.rests.map Rests.shown, m with
    | some r, .contract => " (" ++ toString r.declared.length ++ "): " ++ oneLine (", ".intercalate (r.declared.map calleeText))
    | some r, .documented => " (" ++ toString r.documented.length ++ "): " ++ oneLine (", ".intercalate (r.documented.map calleeText))
    | some r, .size k => ": " ++ oneLine (", ".intercalate ((r.premises.filter (·.1 == k)).flatMap (·.2)))
    | some r, .clock => ": " ++ oneLine (", ".intercalate r.clock)
    | some r, .moment => ": " ++ oneLine (", ".intercalate r.moment)
    | some r, .session => ": " ++ oneLine (", ".intercalate r.session)
    | some r, .unprotected => ": " ++ oneLine (", ".intercalate r.unprotected)
    | some r, .limit k => ": " ++ oneLine (", ".intercalate ((r.limits.filter (·.1 == k)).flatMap (·.2)))
    | some r, .state => ": " ++ oneLine (", ".intercalate r.states)
    | some r, .keys => ": " ++ oneLine (", ".intercalate r.keys)
    | some r, .openInput => ": " ++ oneLine (", ".intercalate r.openInputs)
    | some r, .statements => ": " ++ oneLine (", ".intercalate r.statements)
    | some _, .laterRead | some _, .zone | some _, .datetime | some _, .earlier => ""
    | none, _ => "")

/-- 意味: 対象の行に書く区分。何かに頼る「範囲内」は、無条件ではないと、同じ行で述べる。`place` は、頼るものを書いた場所。 -/
def headline (place : String) (t : TargetReport) : String :=
  classesText t.classes ++ (if t.marks.isEmpty then "" else ", not unconditional: see " ++ place)

def countText (n : Nat) (what : String) : String := toString n ++ " " ++ what

/-- 意味: 閉包の全体についての妨げ（ノードの妨げではないもの）を書く行。 -/
def ownText (t : TargetReport) : List String :=
  t.own.map fun o => "      the closure as a whole: " ++ o.feature.name ++ ": " ++ oneLine o.detail

/-- 意味: 文字の出力の初めの一覧で、対象 `t` について書く行。対象の行と、頼るもの。 -/
def finalLines (t : TargetReport) : List String :=
  ("  " ++ oneLine t.name ++ " — " ++ headline "below" t ++
    (if t.classes.contains .inRange then "" else
      " [" ++ countText ((t.below.map (·.1)).eraseDups.length) "node(s) with obstacles, of " ++ toString (t.closure.filter (!Adapter.isSentName ·)).length ++ " in its closure]")) :: restsText t

/-- 意味: 対象の依存閉包のうち、妨げのある、対象以外のノード。 -/
def blockedAbove (t : TargetReport) : List String := ((t.below.map (·.1)).eraseDups).filter (· != t.name)

/-- 意味: ノード自身について書くこと。テーブルやビューが「範囲内」かどうかは、閉包で決まるので、ここでは言わない。 -/
def itself (n : NodeReport) : String :=
  if n.counted.isEmpty && n.sort = .test then "not analysed: a test creates no table"
  else if n.countedClasses.contains .inRange then "no obstacle of its own"
  else classesText n.countedClasses

/-- 意味: ノードの行に続けて、そのノードを対象とした診断が閉包について述べること。ノード自身の妨げで尽きているときは、書かない。
`first` は、初めの一覧にもう書いた対象か。 -/
def withClosure (first : Bool) (n : NodeReport) (t : TargetReport) : String :=
  let above := blockedAbove t
  if !n.counted.isEmpty && above.isEmpty && t.own.isEmpty then ""
  else "; with its closure: " ++ headline (if first then "above" else "below") t ++
    (if above.isEmpty then "" else
      " (obstacles in " ++ oneLine (", ".intercalate (above.take 5)) ++ (if 5 < above.length then ", …)" else ")"))

/-- 意味: 種類 `kind` のノードの妨げ 1 つについて書く行。機能、区分、何から分かったか、理由、BigQuery やフレームワーク自身が受け付けないものなら、その根拠。 -/
def obstacleLine (kind : String) (o : Obstacle) : String :=
  "      " ++ (featureText o.feature ++ " — " ++ o.cls.name ++ " [" ++ o.basis.word ++
    (match o.part with | some .create | none => "" | some p => ", " ++ p.word ++ " query") ++ "]: " ++ oneLine o.detail ++
    (match refusal? kind o with
      | some x => " — not accepted by " ++ x.by_.word ++ " itself: " ++ x.ground
      | none => "") ++ " — " ++ causeText kind o)

/-- 意味: ノードの一覧で、ノード `n` について書く行。ノード自身のことと、閉包を含めたことを分けて書き、対象としての診断が
何かに頼るなら、続く行に必ず書く。 -/
def nodeLines {sha : ByteArray → String} (b : Base sha) (r : Result) (n : NodeReport) : List String :=
  let targets := r.targets.filter (·.name == n.name)
  let first (t : TargetReport) : Bool := b.target.isSome || t.final
  ("  " ++ oneLine n.name ++ " (" ++ n.sort.name ++ ") — " ++ itself n ++
    (if targets.isEmpty then (if n.sort.buildsRelation && n.counted.isEmpty then "; its closure is not judged in this run" else "")
      else String.join (targets.map fun t => withClosure (first t) n t))) ::
  (targets.filter (!first ·)).flatMap (fun t => restsText t ++ ownText t) ++
  (if n.deps.isEmpty || n.sort = .test && n.counted.isEmpty then [] else
    ["      depends on " ++ oneLine (", ".intercalate n.deps) ++
      (if n.unread.isEmpty then "" else " (declared and not read by the SQL: " ++ oneLine (", ".intercalate n.unread) ++ ")")]) ++
  (if n.differs then ["      the given metadata state other columns than the SQL makes; those of the SQL are used (a table that a later run will change, or an older artifact)"] else []) ++
  n.counted.map (obstacleLine n.kind)

/-- 意味: 呼び出しの形 1 つについて書く行。 -/
def formLine (w : Wanted) : String :=
  "      " ++ oneLine (w.function ++ "(" ++ ", ".intercalate (w.params.map fun p =>
      (if p.name = "" then "" else p.name ++ " => ") ++ p.type.getD "?") ++ ")" ++
    (match w.result with | some t => " → " ++ t | none => "") ++ " — " ++ w.form)

/-- 意味: 「いまある情報で変換できる」の件数の後に書く、そのうち外部の処理に頼るものの件数と、`VECTOR_SEARCH` の契約が無いので、まだ検証を成立させられないものの件数。0 件なら書かない。 -/
def restingText (ts : List TargetReport) : String :=
  let under := withinUnderContract ts
  let open_ := under.filter (·.marks.contains .documented)
  (if under.isEmpty then "" else "; " ++ toString under.length ++ " of them only as far as external processing behaves as a contract or the BigQuery documentation says") ++
    if open_.isEmpty then "" else "; " ++ toString open_.length ++ " of them cannot be verified (flowtract verify) before the project states an external contract for VECTOR_SEARCH"

/-- 意味: 件数の行。最終テーブルと、すべてのテーブルとビューについて。0 件の位置づけは書かない。 -/
def overviewLines {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let finals := summarised b r
  ["", "IN SHORT",
    (if b.target.isSome then "The target:" else "Final tables: " ++ toString finals.length ++ " (tables and views no other table or view reads)")] ++
  (Standing.all.filterMap fun s => match standingCount finals s with
    | 0 => none
    | n => some ("  " ++ toString n ++ "  " ++ s.text ++
        (if s == .within then restingText finals else ""))) ++
  (if b.target.isSome then [] else
    ["All tables and views: " ++ toString (standingCount r.targets .within) ++ " of " ++ toString r.targets.length ++ " " ++ Class.inRange.name]) ++
  (match apartCounts r with
    | [] => []
    | xs => ["Not counted as tables, because no statement of theirs leaves a table or a view: operations that make " ++ ", ".intercalate (xs.map fun x => countText x.2 (x.1.name ++ "(s)"))])

/-- 意味: 次にできることを書く行。スキーマの分からないテーブルは、すべて挙げる。ほかの名前は、多ければ初めの 10 個だけを書く。 -/
def nextLines (x : NextStep) : List String :=
  ("- " ++ x.text) :: match x with
    | .metadata ts => ts.map (fun s => "      " ++ oneLine s) ++
      match metadataQuery ts with
      | [] => []
      | q => ["  One way: save this query as metadata.sql, outside the repository, and run",
          "    bq query --use_legacy_sql=false --format=json --max_rows=1000000 < metadata.sql > metadata.json",
          "  (in PowerShell inside cmd /c \"…\"; the query can cost money; datasets in different locations need one query each,",
          "  all their rows in ONE flat JSON array, no array inside it, not one object per line). Another way, table by table: bq show --format=json <project>:<dataset>.<table>",
          "  The same file later gives the declarations in the Lean project (flowtract import-bq-schema).",
          "  Without bq, the user can run the query in the BigQuery console and save the result as a JSON file."] ++
          q.map ("    " ++ ·)
    | .nodeColumns ts => ts.map (fun s => "      " ++ oneLine s) ++ match metadataQuery ts with
      | [] => []
      | q => ["  One way: save this query as columns.sql, outside the repository, run",
          "    bq query --use_legacy_sql=false --format=json --max_rows=1000000 < columns.sql > columns.json",
          "  and put its rows into the same flat JSON array as those of the external input tables."] ++ q.map ("    " ++ ·)
    | .declareMade ts => ts.map fun s => "      " ++ oneLine s
    | _ => (x.names.take 10).map (fun s => "      " ++ oneLine s) ++
      (if 10 < x.names.length then ["      … " ++ toString x.names.length ++ " in all; --format json lists them"] else [])

def headLines {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let s := summarise b r
  [deliveredMessage, "",
    "Read: " ++ frameworkName b.reading.extraction.framework ++ " " ++ oneLine b.reading.extraction.producer.2 ++ ", " ++
      ", ".intercalate (s.nodes.map fun p => countText p.2 p.1.name) ++ "; " ++
      countText (inputTables b r).length "external input table(s)" ++ ", " ++ countText (withoutSchema b r).length "without a schema that the conversion needs"] ++
  (defectsNote b).map ("Note: " ++ ·) ++ overviewLines b r ++
  ["", "WHAT TO DO NEXT (in the order in which one step can depend on another, not by importance)"] ++
  (nextSteps b r).flatMap nextLines ++
  ["", "DETAILS",
    (if b.target.isSome then "The target:" else "Final tables (" ++ toString (summarised b r).length ++ " of " ++ toString r.targets.length ++ " tables and views):")]

/-- 意味: 契約の候補 1 つについて書く行。ノードと妨げの説明、続いて呼び出しごとの行。 -/
def needLines (x : ContractNeed) : List String :=
  ("  " ++ oneLine x.node ++ ": " ++ oneLine x.obstacle.detail ++
    (if x.others then " [this node has other obstacles, which a contract does not remove]" else "")) ::
  (x.forms.map formLine ++ x.calls.map fun c =>
    "      " ++ oneLine (c.written.getD c.name) ++ " — types of the arguments: " ++
      (if c.arguments.isEmpty then "none" else ", ".intercalate c.arguments) ++
      (if c.settled then "" else " (they can rest on the assumed result of another call)") ++
      "; type of the result: " ++ (if c.known then c.result ++ " (written by the statement that makes the function)" else "not known (analysed as if it were " ++ c.result ++ ")") ++
      (if contractible c.name then "" else "; a contract needs the full name project.dataset.function"))

def contractLines (r : Result) : List String :=
  if (contractsNeeded r).isEmpty then [] else
    ["", "Contracts that could be declared (for a table function or a model, the columns that are handed over stand in the compiled SQL):"] ++
      (contractsNeeded r).flatMap needLines ++
      (if (contractTexts r).isEmpty then [] else
        ["", "Contracts to begin with: " ++ toString (contractTexts r).length ++ ", one for each way a function is called. Fill in every ‹…›. They promise nothing; add a promise (rows, same, allows, fails) only with a ground:"] ++
          (contractTexts r).flatMap fun x => ("  for " ++ oneLine (", ".intercalate x.2)) :: (x.1.splitOn "\n").map ("    " ++ oneLine ·))

def middleLines {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let s := summarise b r
  let finals := summarised b r
  let blocking := s.features.filter fun c => 0 < c.blocked + c.finals + c.behind
  let used := s.features.filter fun c => 0 < c.using_
  let under := Lookup.setOf (underFinals b r)
  let nodesWith (f : Feature) : List String :=
    (r.nodes.filter fun n => (n.blocking under).any (·.feature == f)).map (·.name)
  (finals.flatMap fun t => t.own.map fun o => "    " ++ oneLine t.name ++ ": " ++ o.feature.name ++ ": " ++ oneLine o.detail) ++
  (if s.marks.isEmpty then [] else
    ["", "What these final tables rest on:"] ++ s.marks.map fun x => "  " ++ x.1.name ++ " — " ++ countText x.2 "final table(s). " ++ x.1.text) ++
  (if b.schemaUse.refused.isEmpty then [] else
    ["", "Metadata that was not used:"] ++ b.schemaUse.refused.map fun p => "  " ++ oneLine (p.1 ++ ": " ++ p.2)) ++
  (match unusedTables b r with
    | [] => []
    | ts => ["", "Tables in the metadata that are neither built nor declared by the project, and that no SQL reads (" ++ toString ts.length ++ "):"] ++ (ts.take 10).map ("  " ++ oneLine ·) ++
      if 10 < ts.length then ["  … the others: metadataNotUsed in the JSON form"] else []) ++
  (match collationUnknown b with
    | [] => []
    | ts => ["", "The metadata do not say the collation of every STRING in these tables: the member collation_name is missing, or the STRING stands inside a STRUCT and the member field_collations does not name it (the query under WHAT TO DO NEXT and bq show state it). They were taken as having none; translate and verify refuse to read a table with a collated column:"] ++
      ts.map fun x => "  " ++ oneLine x) ++
  (if (metadataNotes b).isEmpty then [] else
    ["", "What the metadata say and the columns do not show:"] ++ (metadataNotes b).map fun n => "  " ++ oneLine (n.1 ++ ": " ++ n.2)) ++
  contractLines r ++
  (if blocking.isEmpty then [] else
    ["", "What stands in the way of a final table (feature — class — nodes, final tables; the obstacles of every other node stand in the list of the nodes below):"] ++
      blocking.flatMap fun c =>
        let ns := nodesWith c.feature
        ["  " ++ featureText c.feature ++ " — " ++ c.feature.cls.name ++ " — " ++ toString c.blocked ++ ", " ++ toString c.finals ++
          (if c.behind = 0 then "" else "; seen with assumed columns only: " ++ toString c.behind ++ " more node(s)")] ++
          (if ns.isEmpty then [] else
            ["      in " ++ oneLine (", ".intercalate (ns.take 5)) ++ (if 5 < ns.length then ", …" else "")])) ++
  ["", "Used by the SQL (feature — nodes):"] ++
  used.map (fun c => "  " ++ featureText c.feature ++ " — " ++ toString c.using_ ++
    (if c.syntaxOnly = 0 then "" else " (" ++ toString c.syntaxOnly ++ " from the words of the SQL only)") ++
    (if c.underContract = 0 then "" else " (" ++ toString c.underContract ++ " under an external contract, or properties taken from the BigQuery documentation)")) ++
  ["", "Nodes (first the node itself, then the table with everything in its closure):"]

/-- 意味: 前提の文の、最初の文。文の途中では切らない。 -/
def firstSentence (s : String) : String :=
  match s.splitOn ". " with
  | x :: _ :: _ => x ++ "."
  | _ => s

/-- 意味: 成果物の読み取りについて、外で確認する前提の行。どの前提も 1 行ずつ、最初の文だけを書く。全文は JSON の `outsidePremises` にある。 -/
def premiseLines (premises : List String) : List String :=
  ["", "To be confirmed outside Flowtract, for all these tables together (translate and verify name those of one table; in short; in full in outsidePremises of --format json):"] ++
    premises.map fun p => "  " ++ oneLine (firstSentence p)

/-- 意味: 一部のテーブルについてだけ外で確かめる前提の、文字の出力での行。何についてのものか、テーブルの数、文の初めの一文。 -/
def tablePremiseLine (x : TablePremise) : String :=
  "  " ++ oneLine ((premiseTopic x.text).nameEn ++ " (" ++ toString x.tables.length ++ (if x.tables.length = 1 then " table): " else " tables): ") ++ firstSentence x.text)

/-- 意味: 一部のテーブルについてだけ外で確かめる前提の行。無ければ空。 -/
def tablePremiseLines (xs : List TablePremise) : List String :=
  if xs.isEmpty then [] else
    ["", "To be confirmed outside Flowtract, for some of the tables within the range (in short; in full and with the tables in premisesOfTables of --format json):"] ++
      xs.map tablePremiseLine

def tailLines {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  (if b.reading.warnings.isEmpty then [] else
    ["", "Warnings of the reading (to be confirmed outside Flowtract):"] ++
      b.reading.warnings.map fun w => "  " ++ oneLine (w.code ++ ": " ++ w.subject ++ ": " ++ w.confirm)) ++
  premiseLines (premisesOf b r) ++ tablePremiseLines (tablePremises b r) ++
  ["", "How to read this:"] ++ notes.map ("  * " ++ ·) ++
  ["  * The JSON form (--format json) has the used features, columns and closures per node and table. For a summary without names: --summary counts or --summary presence."]

/-- 意味: 文字の出力の行の全体。 -/
def textLines {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  headLines b r ++ (summarised b r).flatMap finalLines ++ middleLines b r ++ r.nodes.flatMap (nodeLines b r) ++ tailLines b r

def text {sha : ByteArray → String} (b : Base sha) (r : Result) : String :=
  String.join ((textLines b r).map (· ++ "\n"))

private theorem infix_flatMap {α β : Type} (f : α → List β) {l : List α} {a : α} (h : a ∈ l) : f a <:+: l.flatMap f := by
  obtain ⟨x, y, rfl⟩ := List.append_of_mem h
  exact ⟨x.flatMap f, y.flatMap f, by simp⟩

/-- 題名: 対象に付いた印は、JSON の出力ではその対象の項目に、文字の出力では、その対象の名前で始まる行に続く行に、必ず現れる。最終のテーブルでなくてもよい

**No output form hides a mark**, for a table in the middle of the pipeline as for a final one. In the text form the
lines stand together in the output: the block of the final table, or the block of the node of that name.

変数:
* `b` — 診断の始まりで決まったもの
* `x` — やりとりを重ねて到達した状態
* `r` — 渡された結果
* `t` — 結果の中の対象
* `m` — 付いた印。例: 外部契約に頼る -/
theorem marks_shown {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn) (h : Reachable b x) (r : Result)
    (hr : x.2 = .done r) (t : TargetReport) (ht : t ∈ r.targets) (m : Mark) (hm : m ∈ t.marks) :
    (∃ fields rests, targetJson t = .obj fields ∧ ("restsOn", .obj rests) ∈ fields ∧
      ("statements", strs (t.marks.map Mark.name)) ∈ rests) ∧
    ∃ block, (block = finalLines t ∨ ∃ n ∈ r.nodes, n.name = t.name ∧ block = nodeLines b r n) ∧
      block <:+: textLines b r ∧ ∃ line ∈ block, ∃ more, line = "      " ++ m.name ++ more := by
  have line : ∃ line ∈ restsText t, ∃ more, line = "      " ++ m.name ++ more := ⟨_, List.mem_map_of_mem hm, _, rfl⟩
  obtain ⟨l, hl, hmore⟩ := line
  refine ⟨?_, ?_⟩
  · cases hr : t.rests with
    | none => simp [TargetReport.marks, hr] at hm
    | some r =>
      refine ⟨_, restsFields t.marks r.shown, rfl, ?_, List.mem_cons_self⟩
      rw [hr]
      simp only [List.mem_cons, Option.map_some, Option.getD_some, true_or, or_true]
  · by_cases hs : (b.target.isSome || t.final) = true
    · have hin : t ∈ summarised b r := by
        unfold summarised
        split
        · exact ht
        · rename_i hb
          exact List.mem_filter.2 ⟨ht, by simpa [hb] using hs⟩
      refine ⟨finalLines t, .inl rfl, (infix_flatMap finalLines hin).trans ?_, l, List.mem_cons_of_mem _ hl, hmore⟩
      exact ⟨headLines b r, middleLines b r ++ r.nodes.flatMap (nodeLines b r) ++ tailLines b r, by
        simp only [textLines, List.append_assoc]⟩
    · have hnone : b.target = none := by
        cases hb : b.target with
        | none => rfl
        | some _ => simp [hb] at hs
      obtain ⟨n, hn, he⟩ := List.mem_map.1 (targets_reported b x h r hr hnone t ht)
      refine ⟨nodeLines b r n, .inr ⟨n, hn, he, rfl⟩, (infix_flatMap (nodeLines b r) hn).trans ?_, l, ?_, hmore⟩
      · exact ⟨headLines b r ++ (summarised b r).flatMap finalLines ++ middleLines b r, tailLines b r, rfl⟩
      · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ?_, List.mem_append_left _ hl⟩))))
        exact List.mem_filter.2 ⟨List.mem_filter.2 ⟨ht, by simp [he]⟩, by simpa using hs⟩

/-- 題名: 一部のテーブルについてだけ外で確かめる前提は、文字の出力でも JSON の出力でも、1 つ残らず示される

**No output form leaves out a premise of single tables.** The JSON form has the full text and the tables.

変数:
* `x` — 前提の文と、それが当たるテーブル -/
theorem table_premise_shown {sha : ByteArray → String} (b : Base sha) (r : Result) (x : TablePremise) (h : x ∈ tablePremises b r) :
    tablePremiseLine x ∈ textLines b r ∧
      ∃ fields, json b r = .obj fields ∧ ("premisesOfTables", .arr ((tablePremises b r).map tablePremiseJson)) ∈ fields := by
  constructor
  · have h1 : tablePremiseLine x ∈ tablePremiseLines (tablePremises b r) := by
      have he : (tablePremises b r).isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.2 ⟨x, h⟩
      unfold tablePremiseLines
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_map_of_mem h)
    have h2 : tablePremiseLine x ∈ tailLines b r := by
      unfold tailLines
      simp only [List.mem_append]
      simp [h1]
    exact List.mem_append_right _ h2
  · exact ⟨_, rfl, by simp⟩

/-- 題名: 閉包のほかのノードに妨げがある対象は、文字の出力のノードの一覧で「範囲内」と書かれない

**A table that something upstream blocks is never called "within the range"** in the list of the nodes: what is
written about it with its closure starts with other classes.

変数:
* `first` — 初めの一覧にもう書いた対象か
* `n` — ノードの診断
* `t` — そのノードを対象とした診断 -/
theorem blocked_not_inRange (t : TargetReport) (h : blockedAbove t ≠ []) : .inRange ∉ t.classes ∧
    ∀ first n, ∃ place more, withClosure first n t = "; with its closure: " ++ headline place t ++ more := by
  refine ⟨fun hc => h ?_, fun first n => ⟨if first then "above" else "below", " (obstacles in " ++ oneLine (", ".intercalate ((blockedAbove t).take 5)) ++ (if 5 < (blockedAbove t).length then ", …)" else ")"), ?_⟩⟩
  · have hb : t.below = [] := by
      have := ((inRange_iff _ _).1 hc).2
      simpa using (List.append_eq_nil_iff.1 this).2
    simp [blockedAbove, hb]
  · unfold withClosure
    simp only [List.isEmpty_eq_false_iff.2 h, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- 題名: クエリが読むか依存先に宣言されているのに、スキーマの分からない外部の入力テーブルは、文字の出力でも JSON の出力でも、1 つ残らず名前が挙がる

**No output form leaves out a missing schema.** In the text form every name has a line of its own.

変数:
* `s` — テーブルの完全な名前。例: `my-project.raw.orders` -/
theorem missing_schema_shown {sha : ByteArray → String} (b : Base sha) (r : Result) (s : String)
    (h : s ∈ withoutSchema b r) :
    ("      " ++ oneLine s) ∈ textLines b r ∧
      ∃ fields, json b r = .obj fields ∧ ("missingSchemas", strs (withoutSchema b r)) ∈ fields := by
  constructor
  · obtain ⟨x, hx, ts, rfl, hs⟩ := (missing_schema_asked b r s).1 h
    have hl : ("      " ++ oneLine s) ∈ (nextSteps b r).flatMap nextLines := by
      refine List.mem_flatMap.2 ⟨_, hx, ?_⟩
      split
      · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨s, hs, rfl⟩)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))
    have hh : ("      " ++ oneLine s) ∈ headLines b r := by
      unfold headLines
      exact List.mem_append_left _ (List.mem_append_right _ hl)
    simp only [textLines, List.mem_append]
    exact .inl (.inl (.inl (.inl hh)))
  · exact ⟨_, rfl, by simp⟩

/-- 題名: 契約の候補は、文字の出力でも JSON の出力でも、1 つ残らず示される

**No output form leaves out a contract that could be declared.** With `contract_need_listed`: no obstacle of the class
"additional definition needed" either.

変数:
* `x` — 契約の候補。例: `mart.scores` が呼ぶ `my-project.fn.score` -/
theorem contract_need_shown {sha : ByteArray → String} (b : Base sha) (r : Result) (x : ContractNeed)
    (h : x ∈ contractsNeeded r) :
    (∀ l ∈ needLines x, l ∈ textLines b r) ∧
      ∃ fields, json b r = .obj fields ∧ ("contractsNeeded", .arr ((contractsNeeded r).map needJson)) ∈ fields := by
  constructor
  · intro l hl
    have h1 : l ∈ contractLines r := by
      have he : (contractsNeeded r).isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.2 ⟨x, h⟩
      unfold contractLines
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, h, hl⟩))
    have h2 : l ∈ middleLines b r := by
      unfold middleLines
      simp only [List.mem_append, h1, true_or, or_true]
    simp only [textLines, List.mem_append, h2, true_or, or_true]
  · exact ⟨_, rfl, by simp⟩

/-- 題名: ノードについて示す妨げは、最終テーブルが依存しないノードのものも、文字の出力ではそのノードの名前で始まる行に続く行に、JSON の出力ではそのノードの項目に、1 つ残らず現れる

**Nothing that a shorter list leaves out is lost.** The next steps and the counts name only what stands in the way of a final table
(`toReport`, `NodeReport.blocking`); the list of the nodes under DETAILS has every obstacle of every node.

変数:
* `n` — ノードの診断。例: どのテーブルも依存しない操作
* `o` — その妨げ。例: 対応していない文 -/
theorem obstacle_shown {sha : ByteArray → String} (b : Base sha) (r : Result) (n : NodeReport) (hn : n ∈ r.nodes) (o : Obstacle)
    (ho : o ∈ n.counted) :
    (nodeLines b r n <:+: textLines b r ∧ obstacleLine n.kind o ∈ nodeLines b r n ∧
      ∃ more rest, nodeLines b r n = ("  " ++ oneLine n.name ++ more) :: rest) ∧
    ∃ fields node, json b r = .obj fields ∧ ("nodes", .arr (r.nodes.map nodeJson)) ∈ fields ∧
      nodeJson n = .obj node ∧ ("name", .str n.name) ∈ node ∧ ("obstacles", .arr (n.obstacles.map (obstacleJson n.kind))) ∈ node ∧ o ∈ n.obstacles := by
  refine ⟨⟨(infix_flatMap (nodeLines b r) hn).trans ?_, List.mem_append_right _ (List.mem_map_of_mem ho), ?_⟩, ?_⟩
  · exact ⟨headLines b r ++ (summarised b r).flatMap finalLines ++ middleLines b r, tailLines b r, rfl⟩
  · exact ⟨_, _, by simp only [nodeLines, List.cons_append, String.append_assoc]; rfl⟩
  · refine ⟨_, _, rfl, by simp, rfl, by simp, by simp, ?_⟩
    unfold NodeReport.counted at ho
    split at ho
    · exact (List.mem_filter.1 ho).1
    · exact ho

/-! ## The end of a run -/

/-- 意味: 集計の出力。JSON か、同じ内容の文字。 -/
def summaryText (format : Cli.Format) (form : Cli.SummaryForm) (s : Summary) : String :=
  match format with
  | .json => Translate.renderJson (s.doc form).toJson ++ "\n"
  | _ => String.join (((s.doc form).lines "").map (· ++ "\n"))

/-- 意味: 渡された診断の、実行の終わり。`--summary` があれば集計だけを出す。終了コードは「答えを届けた」の
もので、診断の内容に依らない。 -/
def deliver {sha : ByteArray → String} (b : Base sha) (r : Result) : Final :=
  let out := match (b.inv.get .summary).bind Cli.parseSummary with
    | some form => summaryText b.inv.format form (summarise b r)
    | none => match b.inv.format with
      | .json => Translate.renderJson (json b r) ++ "\n"
      | _ => text b r
  ⟨Cli.exitCode .delivered, out, "", none⟩

/-- 題名: 診断を渡した実行は、診断の内容に依らず終了コード 0 で終わり、ファイルを書かない -/
theorem deliver_exit {sha : ByteArray → String} (b : Base sha) (r : Result) :
    (deliver b r).exit = 0 ∧ (deliver b r).file = none := ⟨rfl, rfl⟩

/-- 題名: 集計を求めた実行の出力は、集計の値だけから決まる

With `--summary`, what is printed is a function of the format, the form and the `Summary`, a type
that has no place for a text: nothing else of the pipeline takes part. -/
theorem deliver_summary {sha : ByteArray → String} (b : Base sha) (r : Result) (form : Cli.SummaryForm)
    (h : (b.inv.get .summary).bind Cli.parseSummary = some form) :
    (deliver b r).stdout = summaryText b.inv.format form (summarise b r) ∧ (deliver b r).stderr = "" := by
  unfold deliver
  rw [h]
  exact ⟨rfl, rfl⟩

end Flowtract.Assess
