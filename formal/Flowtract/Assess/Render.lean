import Flowtract.Assess.Summary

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
  "DIAGNOSIS DELIVERED; NOTHING WAS VERIFIED. A table \"within the technical range\" is one whose compiled SQL, with its dependency closure, flowtract translate converts into the formal model. This does not say that a requirement can be proved for it, nor that a verification will be established. Exit code 0 of assess is not a verification result."

/-- 意味: 診断の限界と読み方。どの答えにも付ける、決まった文。 -/
def notes : List String :=
  [ "The classes: " ++ Class.inRange.name ++ " — the conversion delivers; " ++ Class.additionalDefinition.name ++
      " — a function whose meaning has to be stated from outside (an external contract); " ++ Class.unsupported.name ++
      " — a feature the present version gives no meaning to; " ++ Class.defectiveInput.name ++
      " — a node of the compiled artifact has a defect, or depends on one that has: repair the project and compile again; " ++ Class.undetermined.name ++
      " — information is missing or the statement could not be analysed. Several can hold for one table; every obstacle found is listed.",
    "The list of obstacles is not claimed to be complete: removing the listed ones can bring up others. Where the inside of a part of an analysed statement was not examined in full, that is an obstacle of its own (" ++
      Matter.name .notExamined ++ ") and the table counts as " ++ Class.undetermined.name ++ " too. Where a statement was not analysed (basis syntaxOnly), " ++
      Basis.text .syntaxOnly ++ ".",
    "Basis provisional: " ++
      Basis.text .provisional ++ ". It is done for the diagnosis only, to see what stands around the call, and never puts a table within the range. For a table function this is not possible: beyond the words of the SQL nothing of that statement is known.",
    "A statement the analyzer rejects may be invalid SQL, may rest on a schema that is not the real one, or may use a feature this analyzer build does not know; which of them is not known. Obstacles of such a statement can be missing from the list.",
    "Schemas that came from --metadata are what the file says. flowtract translate and verify read schemas from the Lean project only: before using them, declare the same columns there. That the real tables have these columns is confirmed outside Flowtract.",
    "Tests and assertions create no table; their SQL is not analysed, and they count neither as final tables nor among the nodes of a feature, except for a defect of the artifact, which is named for them too. A dependency on one only orders the execution. The code of a Python model is no SQL and is not looked at.",
    "What stands behind \"besides\" (remarks) is no obstacle of its own and decides no class: it can become one when the listed obstacles are gone.",
    "The final tables are the tables and views no other table or view of the project reads, as far as the SQL shows it (where it does not, every declared dependency counts as read); whether they are the ones that matter is for the people who own the pipeline." ]

def frameworkName : Cli.Framework → String
  | .dataform => "dataform"
  | .dbt => "dbt"

def obstacleJson (o : Obstacle) : Json :=
  .obj ([("feature", .str o.feature.name)] ++
    (match o.feature.words with | some w => [("inSql", .str w)] | none => []) ++
    [("class", .str o.cls.word)] ++
    (match o.part with | some p => [("query", .str p.word)] | none => []) ++
    [("basis", .str o.basis.word), ("detail", .str o.detail)])

def classesJson (cs : List Class) : Json := strs (cs.map Class.word)

def modeName : Schema.Mode → String
  | .nullable => "NULLABLE"
  | .required => "REQUIRED"
  | .repeated => "REPEATED"

def columnJson (c : Schema.Column) : Json :=
  .obj [("name", .str c.name), ("type", .str c.type.name), ("mode", .str (modeName c.mode))]

def nodeJson (r : NodeReport) : Json :=
  .obj [("name", .str r.name), ("kind", .str r.kind), ("sort", .str r.sort.name),
    ("dependencies", strs r.deps), ("classes", classesJson r.countedClasses),
    ("queries", .arr (r.parts.map fun p =>
      .obj [("query", .str p.part.word), ("basis", .str p.basis.word), ("reads", strs p.reads),
        ("uses", strs (p.used.map Feature.name)), ("converted", .bool p.converted)])),
    ("columns", match r.table with
      | some t => .arr (t.columns.map columnJson)
      | none => .null),
    ("obstacles", .arr (r.obstacles.map obstacleJson)), ("remarks", .arr (r.remarks.map obstacleJson))]

def targetJson (t : TargetReport) : Json :=
  .obj [("name", .str t.name), ("kind", .str t.sort.name), ("final", .bool t.final),
    ("classes", classesJson t.classes), ("closure", strs t.closure), ("externalInputs", strs t.sources),
    ("obstacles", .arr (t.own.map obstacleJson)),
    ("obstaclesOfNodes", .arr (((t.below.map (·.1)).eraseDups).map fun n =>
      .obj [("node", .str n), ("features", strs
        (((t.below.filter (·.1 == n)).map (·.2.feature.name)).eraseDups))]))]

/-- 意味: 入力テーブルのスキーマの出所。 -/
def schemaState {sha : ByteArray → String} (b : Base sha) (s : String) : String :=
  if b.schemaUse.declared.contains s then "declared"
  else if b.schemaUse.metadata.contains s then "metadata"
  else "missing"

/-- 意味: 欠陥のあるノードがある成果物についての注意。無ければ空。 -/
def defectsNote {sha : ByteArray → String} (b : Base sha) : List String :=
  if b.sound then [] else [Label.text .defectsText]

/-- The document `flowtract-assess-output/1`. -/
def json {sha : ByteArray → String} (b : Base sha) (r : Result) : Json :=
  let x := b.reading
  let read := readTables r
  .obj [("schema", .str format), ("message", .str deliveredMessage), ("verification", .str Adapter.verificationState),
    ("framework", .str (frameworkName x.extraction.framework)),
    ("producer", .obj [("name", .str x.extraction.producer.1), ("version", .str x.extraction.producer.2),
      ("confirmed", .bool x.versionConfirmed)]),
    ("target", match b.target with | some t => .str t | none => .null),
    ("externalInputs", .arr ((externalInputs b).map fun s =>
      .obj [("table", .str s), ("schemaFrom", .str (schemaState b s)), ("read", .bool (read.contains s))])),
    ("metadataNotUsed", .obj [("unrelatedTables", nat b.schemaUse.unrelated),
      ("refused", .arr (b.schemaUse.refused.map fun p => .obj [("table", .str p.1), ("reason", .str p.2)]))]),
    ("tables", .arr (r.targets.map targetJson)),
    ("nodes", .arr (r.nodes.map nodeJson)),
    ("warnings", .arr (x.warnings.map fun w =>
      .obj [("code", .str w.code), ("subject", .str w.subject), ("confirm", .str w.confirm)])),
    ("outsidePremises", strs (Adapter.outsidePremises x)),
    ("notes", strs (defectsNote b ++ notes))]

/-! ## The text for people -/

def classesText (cs : List Class) : String := " + ".intercalate (cs.map Class.name)

/-- 意味: 1 行に収めるため、改行を `\n` と書く。 -/
def oneLine (s : String) : String := (s.replace "\r" "").replace "\n" "\\n"

def featureText (f : Feature) : String :=
  f.name ++ (match f.words with | some w => " (" ++ w ++ ")" | none => "")

def countText (n : Nat) (what : String) : String := toString n ++ " " ++ what

def text {sha : ByteArray → String} (b : Base sha) (r : Result) : String :=
  let s := summarise b r
  let finals := summarised b r
  let inputs := externalInputs b
  let missing := withoutSchema b r
  let blocking := s.features.filter fun c => 0 < c.blocked + c.finals
  let used := s.features.filter fun c => 0 < c.using_
  let nodesWith (f : Feature) : List String :=
    (r.nodes.filter fun n => n.counted.any (·.feature == f)).map (·.name)
  let line (o : Obstacle) : String :=
    featureText o.feature ++ " — " ++ o.cls.name ++ " [" ++ o.basis.word ++
      (match o.part with | some .create | none => "" | some p => ", " ++ p.word ++ " query") ++ "]: " ++ oneLine o.detail
  let ls : List String :=
    [deliveredMessage, "",
      "Read: " ++ frameworkName b.reading.extraction.framework ++ " " ++ oneLine b.reading.extraction.producer.2 ++ ", " ++
        ", ".intercalate (s.nodes.map fun p => countText p.2 p.1.name) ++ "; " ++
        countText inputs.length "external input table(s)" ++ ", " ++ countText missing.length "read without a schema"] ++
    (defectsNote b).map ("Note: " ++ ·) ++
    ["",
      (if b.target.isSome then "The target:" else "Final tables (" ++ toString finals.length ++ " of " ++ toString r.targets.length ++ " tables and views):")] ++
    finals.map (fun t => "  " ++ oneLine t.name ++ " — " ++ classesText t.classes ++
      (if t.classes.contains .inRange then "" else
        " [" ++ countText ((t.below.map (·.1)).eraseDups.length) "node(s) with obstacles, of " ++ toString t.closure.length ++ " in its closure]")) ++
    (finals.flatMap fun t => t.own.map fun o => "    " ++ oneLine t.name ++ ": " ++ o.feature.name ++ ": " ++ oneLine o.detail) ++
    (if missing.isEmpty then [] else
      ["", "External input tables without a schema (give --metadata, or declare them in the Lean project):"] ++
        missing.map fun x => "  " ++ oneLine x) ++
    (if b.schemaUse.refused.isEmpty then [] else
      ["", "Metadata that was not used:"] ++ b.schemaUse.refused.map fun p => "  " ++ oneLine (p.1 ++ ": " ++ p.2)) ++
    (if blocking.isEmpty then [] else
      ["", "What stands in the way (feature — class — nodes, final tables):"] ++
        blocking.flatMap fun c =>
          let ns := nodesWith c.feature
          ["  " ++ featureText c.feature ++ " — " ++ c.feature.cls.name ++ " — " ++ toString c.blocked ++ ", " ++ toString c.finals] ++
            (if ns.isEmpty then [] else
              ["      in " ++ oneLine (", ".intercalate (ns.take 5)) ++ (if 5 < ns.length then ", …" else "")])) ++
    ["", "Used by the queries (feature — nodes):"] ++
    used.map (fun c => "  " ++ featureText c.feature ++ " — " ++ toString c.using_ ++
      (if c.syntaxOnly = 0 then "" else " (" ++ toString c.syntaxOnly ++ " from the words of the SQL only)")) ++
    ["", "Nodes:"] ++
    r.nodes.flatMap (fun n =>
      ["  " ++ oneLine n.name ++ " (" ++ n.sort.name ++ ") — " ++
        (if n.counted.isEmpty && n.sort = .test then "not analysed: a test creates no table" else classesText n.countedClasses)] ++
      (if n.deps.isEmpty || n.sort = .test && n.counted.isEmpty then [] else
        ["      depends on " ++ oneLine (", ".intercalate n.deps)]) ++
      (n.counted.map fun o => "      " ++ line o) ++
      n.remarks.map fun o => "      besides: " ++ oneLine o.detail) ++
    (if b.reading.warnings.isEmpty then [] else
      ["", "Warnings of the reading (to be confirmed outside Flowtract):"] ++
        b.reading.warnings.map fun w => "  " ++ oneLine (w.code ++ ": " ++ w.subject ++ ": " ++ w.confirm)) ++
    ["", "How to read this:"] ++ notes.map ("  * " ++ ·) ++
    ["  * The JSON form (--format json) has the used features, columns and closures per node and table. For a summary without names: --summary counts or --summary presence."]
  String.join (ls.map (· ++ "\n"))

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
