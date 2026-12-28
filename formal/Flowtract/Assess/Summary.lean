import Flowtract.Assess.Standing
import Flowtract.Verify.Topics

/-!
# Flowtract.Assess.Summary — the summary without anything of the user's

The summary of a diagnosis exists so that people can say which features stand in the way
without showing their pipeline. It is **built from a closed type, not cleaned afterwards**:
`Summary` has no field that can hold a text, `Doc` — what is printed — has no constructor
that can, and the texts come from fixed lists (`toJson_fixed` for JSON, `lines_fixed` for text). SQL, names of projects,
datasets, tables, columns, functions and models, literals, comments, paths and messages of
the analyzer have no way in.

What it does contain: how many nodes and tables there are and which publicly known features
they use. Whether that may leave an organisation is the decision of its people, not
Flowtract's; the output says so. `--summary presence` leaves the numbers out.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Json)
open Flowtract.Verify.ModelConditions (Topic topicOf)

/-! ## What is counted -/

/-- 意味: 1 つの機能についての件数。使っているノード、そのうち字面だけから分かったもの、妨げになって
いるノード、その妨げを依存閉包に含む最終テーブル、使っているノードのうち、外部契約が意味を与えているもの。`behind` は、列を仮定した解析だけで妨げと分かったノードで、妨げになっているノードには入れない。妨げになっているノードは、最終テーブルか、その依存閉包にあるものだけを数える（`NodeReport.blocking`）。ノードの件数に、テストとアサーションは入れない。ただし、成果物の
欠陥については入れる。 -/
structure FeatureCount where
  feature : Feature
  using_ : Nat
  syntaxOnly : Nat
  blocked : Nat
  finals : Nat
  /-- The nodes in which it was seen as an obstacle only in an analysis with assumed columns. None of them is among `blocked`. -/
  behind : Nat
  /-- Of the nodes that use it: those in which an external contract, or what is taken from the documentation, gives it its meaning. -/
  underContract : Nat

/-- 意味: 対象を、妨げのある場所で分けた件数。自身のノードだけ、上流のノードだけ、その両方、どちらにも無い。閉包の全体についての妨げは、自身のものに数える。 -/
structure Origins where
  own : Nat
  upstream : Nat
  both : Nat
  neither : Nat

/-- The summary. No field can hold a text.

意味: 診断の集計。件数と、決まった語彙の値だけからなる。 -/
structure Summary where
  framework : Cli.Framework
  /-- Whether one target was named, or the whole project was diagnosed. -/
  oneTarget : Bool
  nodes : List (NodeSort × Nat)
  /-- Whether no node of the artifact has a defect, those outside the closure of a named target included. -/
  sound : Bool
  /-- Of the diagnosed nodes: those with a defect in the artifact, and those that depend on one. -/
  defective : Nat
  externalInputs : Nat
  externalInputsWithoutSchema : Nat
  targets : List (List Class × Nat)
  finals : List (List Class × Nat)
  /-- What the final tables within the range rest on, with the number of tables. -/
  marks : List (Mark × Nat)
  /-- The final tables within the range that rest on external contracts of the project, by the number of external functions and models they call under one. -/
  byContracts : List (Nat × Nat)
  features : List FeatureCount
  /-- The sets of features that stand in the way of a final table, with the number of tables. -/
  blockingSets : List (List Feature × Nat)
  /-- Where the obstacles of the tables stand: of all tables, and of the final ones. -/
  origins : Origins
  finalOrigins : Origins
  /-- The facts to be confirmed outside for some tables only (`tablePremises`), by their place in `Topic.all`, with the number of final tables. -/
  premises : List (Fin Topic.all.length × Nat)
  /-- Every table in one count, as at the top of the diagnosis: of the final tables, and of all. -/
  finalCounts : Counts
  allCounts : Counts
  /-- The operations that leave neither a table nor a view, by what they make. They are in no count of tables. -/
  apart : List (Apart × Nat)

/-- 意味: 妨げのある場所で分けた、対象の件数。どの対象も、ちょうど 1 つに数える。 -/
def originsOf (ts : List TargetReport) : Origins :=
  let own (t : TargetReport) : Bool := !t.own.isEmpty || t.below.any (·.1 == t.name)
  let upstream (t : TargetReport) : Bool := t.below.any (·.1 != t.name)
  ⟨ts.countP fun t => own t && !upstream t, ts.countP fun t => !own t && upstream t,
    ts.countP fun t => own t && upstream t, ts.countP fun t => !own t && !upstream t⟩

instance : Hashable Feature := ⟨fun f => hash f.name⟩

/-- 意味: 件数を数える。 -/
def tally {α : Type} [BEq α] [Hashable α] (xs : List α) : Std.HashMap α Nat :=
  xs.foldl (fun h x => h.insert x (h.getD x 0 + 1)) ∅

/-- 意味: 区分の組み合わせごとの件数。決まった順に並べ、0 件のものは除く。 -/
def classCounts (ts : List TargetReport) : List (List Class × Nat) :=
  let rec subsets : List Class → List (List Class)
    | [] => [[]]
    | c :: cs => (subsets cs).flatMap fun s => [s, c :: s]
  (subsets Class.all).filterMap fun s =>
    match (ts.filter fun t => t.classes = s).length with
    | 0 => none
    | n => some (s, n)

/-- 意味: 集計する対象。最終テーブル。対象が指定されていれば、その対象。 -/
def summarised {sha : ByteArray → String} (b : Base sha) (r : Result) : List TargetReport :=
  if b.target.isSome then r.targets else r.targets.filter (·.final)

/-- 意味: 集計する対象と、その依存閉包のノードの名前。ここに無いノード（どの最終テーブルも依存しない操作、dbt の `on-run-start` と `on-run-end`、
使う側のクエリに書き込まれた ephemeral モデル、テスト）の妨げは、どの最終テーブルの妨げにもならない。 -/
def underFinals {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  (summarised b r).flatMap fun t => t.name :: t.closure

/-- 意味: ノード `n` の妨げのうち、最終テーブルの検証を妨げるもの。`under` は `underFinals` の名前の集まり。成果物の欠陥は、どのノードのものも、成果物の全体を
断らせるので、必ず入る。 -/
def NodeReport.blocking (under : Std.HashSet String) (n : NodeReport) : List Obstacle :=
  if under.contains n.name then n.counted else n.counted.filter (·.cls == .defectiveInput)

/-- 意味: 診断の対象の、外部の入力テーブル。全体の診断では、宣言されたソースのすべて。対象が指定されて
いれば、対象とその依存先が依存するもの。 -/
def externalInputs {sha : ByteArray → String} (b : Base sha) : List String :=
  if b.target.isSome then
    ((b.nodes.flatMap (·.declaredDeps) ++ b.defective.flatMap (·.deps)).filter b.given.external).eraseDups
  else b.content.sources.filter b.given.external

/-- 意味: クエリが読む（か、読まないとは分からない）テーブルの集まり。 -/
def readTables (r : Result) : Std.HashSet String :=
  Lookup.setOf ((r.nodes.filter (·.sort != .test)).flatMap (·.reads))

/-- 意味: スキーマが要るのに、宣言にもメタデータにも無い外部の入力テーブル。変換は、読まれなくても、宣言された依存先なら
スキーマを求める。契約が名前を挙げるモデルとルーチンには求めない（クエリがテーブルとして読むと分かっているときは求める）。 -/
def withoutSchema {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let nodes := r.nodes.filter (·.sort != .test)
  let needed := Lookup.setOf (nodes.flatMap (·.needsColumns))
  let named := Lookup.setOf (nodes.flatMap fun n => n.parts.flatMap (·.reads))
  (externalInputs b).filter fun s => needed.contains s && !b.project.schemas.contains s &&
    (named.contains s || !Translate.isExternal b.project.contracts s)

/-- 題名: どのクエリも読まないテーブルのスキーマが無いことを妨げに挙げるとき、そのテーブルは、スキーマの分からない外部の入力テーブルの一覧に入る

**What a node counts as a missing schema is in the list of missing schemas.** With `missing_schema_asked` it is asked for by name.
The theorem ends at two hypotheses: `hk` holds by definition for the report of the node itself, and for the node with the
statements around a view because the report of the view keeps `beside` (`NodeReport.withSent`); that the run puts one of these
reports into `r.nodes`, and that a source of the artifact is an external input of the diagnosis, is not proved here.

変数:
* `b`、`r` — 診断の始まりで決まったものと、結果
* `n`、`parts`、`statements` — ノードと、そのクエリの診断と、前後の文の妨げ
* `x` — そのノードを載せた診断。ビューの前後の文だけのノードでは、そのビューの診断
* `d` — テーブルの完全な名前 -/
theorem schemaAsked_missing {sha : ByteArray → String} (b : Base sha) (r : Result) (n : Adapter.RawNode) (parts : List PartReport)
    (statements : List Obstacle) {x : NodeReport} (hx : x ∈ r.nodes) (ht : x.sort ≠ .test)
    (hk : ∀ t ∈ (assemble b.project n parts statements).needsColumns, t ∈ x.needsColumns) {d : String} (hd : d ∈ externalInputs b)
    (h : d ∈ schemaAsked b.project n ((assemble b.project n parts statements).parts.filter (·.part != .statements))) :
    d ∈ withoutSchema b r := by
  obtain ⟨hs, he⟩ := schemaAsked_plain h
  have hc : b.project.schemas.contains d = false := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, ← Option.not_isNone, hs]; rfl
  have hn : (Lookup.setOf ((r.nodes.filter (·.sort != .test)).flatMap (·.needsColumns))).contains d = true := by
    rw [Lookup.setOf_contains, List.contains_iff_mem]
    exact List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using ht⟩, hk d (schemaAsked_needed _ n parts statements h)⟩
  refine List.mem_filter.2 ⟨hd, ?_⟩
  rw [hn, hc, he]
  simp

/-- 意味: 外部の入力として宣言されたもののうち、テーブルではなく、契約が名前を挙げるモデルかルーチンであるもの。 -/
def contractedInputs {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let missing := Lookup.setOf (withoutSchema b r)
  (externalInputs b).filter fun s => Translate.isExternal b.project.contracts s && !b.project.schemas.contains s && !missing.contains s

/-- 意味: 外部の入力として宣言されたもののうち、SQL がモデルとして挙げ、どのクエリもテーブルとしては読まないもので、契約もスキーマも無いもの。 -/
def uncontractedModels {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let models := Lookup.setOf (r.nodes.flatMap (·.models))
  let missing := Lookup.setOf (withoutSchema b r)
  (externalInputs b).filter fun s => models.contains s && !missing.contains s

/-- 意味: 外部の入力テーブル。契約が名前を挙げるモデルとルーチン、SQL がモデルとして挙げるものは含めない。 -/
def inputTables {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let named := Lookup.setOf (contractedInputs b r ++ uncontractedModels b r)
  (externalInputs b).filter fun s => !named.contains s

/-! ## What has to be confirmed for some tables only

`translate` states the outside premises of a target in one list (`Delivered.readingPremises`). The diagnosis tells of all of them, and takes
them from that list: those of the reading once for all tables (`premisesOf`), those a mark stands for by the mark (`Mark.premises`), every
other one here, with its text. A premise added to `translate` therefore cannot be missing in the diagnosis. -/

/-- 意味: 診断した表のどれかに当たる、外部で確認する前提の一覧。`translate` と同じ規則で、診断した表の依存閉包の何にも当たらない全件更新の指定についての文は
挙げない。SQL が BigQuery で有効であることも、`translate` と同じ文で挙げる。期限についての文は、いつも、宣言した期限に頼る事項を含めて挙げる。操作の文が設定する期限を、診断の結果は持たないので、期限の宣言が無いとは言えない。 -/
def premisesOf {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  let closures : Std.HashSet String := r.targets.foldl (fun s t => s.insertMany t.closure) ∅
  Adapter.closurePremises b.reading (b.content.nodes.filter fun n => closures.contains n.name) true ++ [Translate.sqlValidityStatement]

/-- `translate` takes the short form for a target no node of which the long one concerns; the long one says more.

意味: 前提の文 `p` の、当たるノードも期限の宣言も無い対象について `translate` が代わりに述べる、短い形。形が 1 つの文では、`p` のまま。 -/
def shortForm (p : String) : Option String := Adapter.premiseFor [] false p

/-- 意味: 診断が、表に共通の一覧（`premisesOf`）か印で述べる前提の文の全体。一覧の文の、短い形も含める。 -/
def toldElsewhere {sha : ByteArray → String} (b : Base sha) (r : Result) : List String :=
  premisesOf b r ++ (premisesOf b r).filterMap shortForm ++ Mark.all.flatMap Mark.premises

/-- 意味: 変換された対象について、`translate` が外で確かめることとして述べる前提の文。変換されなかった対象では空。 -/
def TargetReport.stated (t : TargetReport) : List String := (t.rests.map (·.stated)).getD []

/-- 意味: そのうち、`told` に無いもの。 -/
def TargetReport.others (told : List String) (t : TargetReport) : List String := t.stated.filter (!told.contains ·)

/-- 意味: 一部のテーブルについてだけ外で確かめる前提。文と、それが当たるテーブル。 -/
structure TablePremise where
  text : String
  tables : List String

/-- 意味: 前提の文が述べる事実。報告と同じ決め方による。 -/
def premiseTopic (p : String) : Topic := topicOf ⟨"statement", p, []⟩

/-- 意味: 一部のテーブルについてだけ外で確かめる前提の一覧。同じ文は 1 度だけ挙げ、当たるテーブルを並べる。 -/
def tablePremises {sha : ByteArray → String} (b : Base sha) (r : Result) : List TablePremise :=
  let told := toldElsewhere b r
  let ts := r.targets.map fun t => (t.name, t.others told)
  (ts.flatMap (·.2)).eraseDups.map fun p => ⟨p, (ts.filter (·.2.contains p)).map (·.1)⟩

/-- 題名: 「範囲内」のテーブルについて translate が外で確かめることとして述べる前提は、印か、すべてのテーブルに共通の一覧か、テーブルの名前を添えた一覧のどれかが、必ず述べる

**No outside premise of a translation is missing in the diagnosis.** The list of the translation is the only source: a premise that neither a
mark nor the common list (`premisesOf`, which is what is shown) stands for is listed with its text and its tables.

変数:
* `cs` — プロジェクトの契約
* `t` — 結果の中の、変換された対象
* `T` — その対象についての translate の変換
* `p` — 前提の文。例: テーブルを作るデータセットに既定の照合順序が無いこと -/
theorem premise_told {sha : ByteArray → String} (b : Base sha) (r : Result) (cs : List Translate.ContractDecl) (t : TargetReport)
    (ht : t ∈ r.targets) (T : Translate.Delivered) (hT : t.rests = some (Rests.of cs T)) (p : String) (hp : p ∈ T.readingPremises) :
    p ∈ premisesOf b r ∨ (∃ q ∈ premisesOf b r, shortForm q = some p) ∨ (∃ m ∈ t.marks, p ∈ m.premises) ∨ ∃ x ∈ tablePremises b r, x.text = p ∧ t.name ∈ x.tables := by
  by_cases h : p ∈ toldElsewhere b r
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_filterMap.1 h))
    · obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 h
      refine .inr (.inr (.inl ⟨m, ?_, hm⟩))
      simp only [TargetReport.marks, hT, Option.map_some, Option.getD_some]
      exact Rests.premise_marked hm hp
  · have ho : p ∈ t.others (toldElsewhere b r) :=
      List.mem_filter.2 ⟨by simpa [TargetReport.stated, hT, Rests.of] using hp, by simpa using h⟩
    have hx := List.mem_map_of_mem (f := fun t : TargetReport => (t.name, t.others (toldElsewhere b r))) ht
    refine .inr (.inr (.inr ⟨_, List.mem_map_of_mem (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨_, hx, ho⟩)), rfl, ?_⟩))
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hx, List.contains_iff_mem.2 ho⟩, rfl⟩

/-- 意味: 事実の一覧の `i` 番目の事実について、一部のテーブルだけの前提を持つ対象の数。 -/
def premiseCount (told : List String) (ts : List TargetReport) (i : Fin Topic.all.length) : Nat :=
  (ts.filter fun t => (t.others told).any fun p => (premiseTopic p).nameEn == Topic.all[i].nameEn).length

/-- 意味: テーブルにもビューにも数えない操作の、作るものの種類ごとの数。0 件のものは除く。 -/
def apartCounts (r : Result) : List (Apart × Nat) :=
  Apart.all.filterMap fun a =>
    match (r.nodes.filter (·.apart == some a)).length with
    | 0 => none
    | n => some (a, n)

/-- 意味: 診断の結果を集計する。テストとアサーションは、テーブルを作らないので、成果物の欠陥のほかは、妨げの件数に
入れない。 -/
def summarise {sha : ByteArray → String} (b : Base sha) (r : Result) : Summary :=
  let nodes := r.nodes.filter (·.sort != .test)
  let finals := summarised b r
  let used := tally (nodes.flatMap (·.used))
  let syn := tally (nodes.flatMap fun n =>
    let found := (n.parts.filter (·.basis != .syntaxOnly)).flatMap (·.used)
    ((n.parts.filter (·.basis == .syntaxOnly)).flatMap (·.used)).eraseDups.filter (!found.contains ·))
  let under := Lookup.setOf (underFinals b r)
  let seen (os : List Obstacle) : List Feature := ((rootObstacles (os.filter (·.basis != .assumedColumns))).map (·.feature)).eraseDups
  let blocked := tally (r.nodes.flatMap fun n => seen (n.blocking under))
  let behind := tally (r.nodes.flatMap fun n =>
    let os := n.blocking under
    (((os.filter (·.basis == .assumedColumns)).map (·.feature)).eraseDups.filter fun f => !(seen os).contains f))
  let sets := finals.map fun t => seen t.obstacles
  let blockedFinals := tally sets.flatten
  let inputs := inputTables b r
  let contracted := tally (nodes.flatMap (·.underContract))
  let calls := (finals.filterMap fun t => t.rests.map (·.declared.length)).filter (0 < ·)
  { framework := b.reading.extraction.framework
    oneTarget := b.target.isSome
    nodes := NodeSort.all.filterMap fun s =>
      match (r.nodes.filter (·.sort == s)).length with
      | 0 => none
      | n => some (s, n)
    sound := b.sound
    defective := b.defective.length
    externalInputs := inputs.length
    externalInputsWithoutSchema := (withoutSchema b r).length
    targets := classCounts r.targets
    finals := classCounts finals
    marks := Mark.all.filterMap fun m =>
      match (finals.filter (·.marks.contains m)).length with
      | 0 => none
      | n => some (m, n)
    byContracts := (calls.eraseDups.mergeSort (· ≤ ·)).map fun n => (n, calls.count n)
    features := Feature.all.filterMap fun f =>
      let c : FeatureCount := ⟨f, used.getD f 0, syn.getD f 0, blocked.getD f 0, blockedFinals.getD f 0, behind.getD f 0, contracted.getD f 0⟩
      if c.using_ + c.blocked + c.finals + c.behind + c.underContract = 0 then none else some c
    blockingSets :=
      let ordered := (sets.filter (!·.isEmpty)).map fun s => Feature.all.filter s.contains
      let counted := ordered.eraseDups.map fun s => (s, (ordered.filter (· == s)).length)
      counted.mergeSort fun x y => y.2 ≤ x.2
    origins := originsOf r.targets
    finalOrigins := originsOf finals
    premises := (List.finRange Topic.all.length).filterMap fun i =>
      match premiseCount (toldElsewhere b r) finals i with
      | 0 => none
      | n => some (i, n)
    finalCounts := .of finals
    allCounts := .of r.targets
    apart := apartCounts r }

/-! ## What is printed -/

/-- 意味: 出力に現れる決まった文字（項目の名前と、決まった文）。 -/
inductive Label where
  | schema | schemaValue | message | messageText | decision | decisionText
  | verification | none_ | framework | dataform | dbt | scope | wholeProject | oneTarget
  | nodes | kind | count | externalInputs | total | withoutSchema
  | tables | finalTables | classes
  | features | feature | inSql | class_ | nodesUsing | nodesUsingSyntaxOnly | nodesBlocked | finalTablesBlocked | nodesBlockedBehind
  | blockingSets | present | blocking
  | restsOn | premise | contracts | contractCounts | usesContract | nodesUsingUnderContract | explanation
  | origins | ownOnly | upstreamOnly | ownAndUpstream | noObstacle
  | tablePremises | about
  | counted | countedText | defectiveNodes | defects | defectsText
  | overview | allTables | restingOnContract | standing (s : Standing)
  | withoutRows | apart (a : Apart)
  deriving DecidableEq

def Label.all : List Label :=
  [.schema, .schemaValue, .message, .messageText, .decision, .decisionText, .verification, .none_,
    .framework, .dataform, .dbt, .scope, .wholeProject, .oneTarget, .nodes, .kind, .count, .externalInputs,
    .total, .withoutSchema, .tables, .finalTables, .classes, .features, .feature, .inSql, .class_,
    .nodesUsing, .nodesUsingSyntaxOnly, .nodesBlocked, .finalTablesBlocked, .nodesBlockedBehind, .blockingSets, .present, .blocking,
    .restsOn, .premise, .contracts, .contractCounts, .usesContract, .nodesUsingUnderContract, .explanation,
    .origins, .ownOnly, .upstreamOnly, .ownAndUpstream, .noObstacle,
    .tablePremises, .about, .counted, .countedText, .defectiveNodes, .defects, .defectsText,
    .overview, .allTables, .restingOnContract, .withoutRows] ++ Standing.all.map .standing ++ Apart.all.map .apart

theorem Label.mem_all (l : Label) : l ∈ Label.all := by
  cases l with
  | standing s => cases s <;> decide
  | apart a => cases a <;> decide
  | _ => decide

def Label.text : Label → String
  | .schema => "schema"
  | .schemaValue => "flowtract-assess-summary/1"
  | .message => "message"
  | .messageText =>
    "SUMMARY OF A DIAGNOSIS; NOTHING WAS VERIFIED. \"" ++ Class.inRange.name ++ "\" means that the conversion into the formal model delivers; it does not mean that a requirement can be proved."
  | .decision => "decision"
  | .decisionText =>
    "This summary is built from a fixed vocabulary and numbers only: no SQL, name, literal, comment, path or message can be in it. Whether it may leave your organisation is decided by you, not by Flowtract."
  | .verification => "verification"
  | .none_ => "none"
  | .framework => "framework"
  | .dataform => "dataform"
  | .dbt => "dbt"
  | .scope => "scope"
  | .wholeProject => "whole project"
  | .oneTarget => "one target with its dependency closure"
  | .nodes => "nodes"
  | .kind => "kind"
  | .count => "count"
  | .externalInputs => "externalInputs"
  | .total => "total"
  | .withoutSchema => "withoutSchema"
  | .tables => "tables"
  | .finalTables => "finalTables"
  | .classes => "classes"
  | .features => "features"
  | .feature => "feature"
  | .inSql => "inSql"
  | .class_ => "class"
  | .nodesUsing => "nodesUsing"
  | .nodesUsingSyntaxOnly => "nodesUsingFromSyntaxOnly"
  | .nodesBlocked => "nodesBlocked"
  | .finalTablesBlocked => "finalTablesBlocked"
  | .nodesBlockedBehind => "nodesBlockedBehindAssumedColumns"
  | .blockingSets => "blockingSets"
  | .present => "present"
  | .blocking => "blocking"
  | .restsOn => "finalTablesRestOn"
  | .premise => "restsOn"
  | .contracts => "externalContracts"
  | .contractCounts => "finalTablesByNumberOfContracts"
  | .usesContract => "underExternalContract"
  | .nodesUsingUnderContract => "nodesUsingUnderExternalContract"
  | .explanation => "meaning"
  | .origins => "obstaclesFrom"
  | .ownOnly => "ownNodeOnly"
  | .upstreamOnly => "upstreamNodesOnly"
  | .ownAndUpstream => "ownAndUpstreamNodes"
  | .noObstacle => "noObstacle"
  | .tablePremises => "finalTablesWithPremisesAbout"
  | .about => "about"
  | .counted => "counted"
  | .countedText =>
    "overview: every table in exactly one count, by where it stands, as at the top of the diagnosis; withinRestingOnContract is a part of within: the tables that rest on an external contract of the project or on properties taken from the BigQuery documentation. tables, finalTables by classes: the classes of a table can be several, so a count there is that of one combination of classes. nodes: every node, tests and assertions among them. defectiveNodes: of the whole project, or of the one target with its closure. features: nodes without tests and assertions, whose SQL is not analysed; for a defect of the artifact, tests and assertions too. nodesBlocked: of the nodes a final table is or depends on, and every node with a defect; an obstacle of a node on which no final table depends blocks none, and only the full diagnosis lists it. An obstacle that only follows from others (comesFrom in the full diagnosis) is not counted in nodesBlocked, finalTablesBlocked and blockingSets where the node, or the table with its closure, has another obstacle: these counts can be smaller than the number of nodes that list it. A name that is given to several nodes counts once there. tables: every table and view, and every operation that declares an output, except those in operationsWithoutTable. operationsWithoutTable: the operations whose statements make only external tables, models or indexes, by the first of these. finalTables: the tables and views no other table or view reads, or the one target. obstaclesFrom: these tables by where their obstacles stand: in the node of the table alone, in the nodes above it alone, in both, or nowhere; every table counts once. externalInputs, withoutSchema: declared input tables (without the models and routines an external contract names), and those a query reads or a node declares as a dependency and no schema is known of. finalTablesRestOn: the final tables within the range whose result is not unconditional, by what it rests on; one table can count several times. finalTablesByNumberOfContracts: those of them that rest on external contracts of the project, by the number of different functions and models called under one in the closure. nodesUsingUnderExternalContract, underExternalContract: the function is used under an external contract of the project or, for VECTOR_SEARCH without one, under properties taken from the BigQuery documentation. finalTablesWithPremisesAbout: the final tables within the range for which something else has to be confirmed outside Flowtract, by what it is about; what holds for every table is not counted."
  | .overview => "overview"
  | .allTables => "allTables"
  | .restingOnContract => "withinRestingOnContract"
  | .standing s => s.word
  | .withoutRows => "operationsWithoutTable"
  | .apart a => a.name
  | .defectiveNodes => "defectiveNodes"
  | .defects => "defects"
  | .defectsText =>
    "The compiled artifact has nodes with a defect. Until they are repaired, flowtract read, translate and verify refuse the whole artifact; what is said of the other tables holds for the artifact without those nodes."

/-- One text of the output. Closed: no constructor carries a text.

意味: 出力に現れる文字 1 つ。どの構成子も文字を持たない。 -/
inductive Atom where
  | label (l : Label)
  | feature (f : Feature)
  /-- The words of SQL for a feature; empty where the fixed table has none. -/
  | inSql (f : Feature)
  | sort (s : NodeSort)
  | cls (c : Class)
  | mark (m : Mark)
  | markText (m : Mark)
  /-- The name of a fact to confirm outside, by its place in the fixed list. -/
  | topic (i : Fin Topic.all.length)

def Atom.text : Atom → String
  | .label l => l.text
  | .feature f => f.name
  | .inSql f => f.words.getD ""
  | .sort s => s.name
  | .cls c => c.name
  | .mark m => m.name
  | .markText m => m.text
  | .topic i => Topic.all[i].nameEn

/-- The whole output of a summary, before it is written as JSON or as text.

意味: 集計の出力の全体。文字は `Atom` だけ、数は自然数だけ。 -/
inductive Doc where
  | text (a : Atom)
  | count (n : Nat)
  | flag (b : Bool)
  | arr (items : List Doc)
  | obj (fields : List (Label × Doc))

/-- 意味: 対象の並びの件数の出力。 -/
def Counts.doc (c : Counts) : Doc :=
  .obj ((.total, .count c.total) :: (.restingOnContract, .count c.underContract) ::
    c.standings.map fun x => (.standing x.1, .count x.2))

/-- 意味: 集計の出力。`presence` のときは、機能の有無だけで、件数を一つも持たない。 -/
def Summary.doc (s : Summary) (form : Cli.SummaryForm) : Doc :=
  let l (x : Label) : Doc := .text (.label x)
  let feature (f : Feature) : List (Label × Doc) :=
    [(.feature, .text (.feature f))] ++ (if f.words.isSome then [(.inSql, .text (.inSql f))] else [])
  -- the class is that of an obstacle: a feature that stands in no way has none
  let cls (c : FeatureCount) : List (Label × Doc) :=
    if 0 < c.blocked + c.finals + c.behind then [(.class_, .text (.cls c.feature.cls))] else []
  -- a feature an external contract gives the meaning of is told apart from a built-in one
  let contracted (c : FeatureCount) : List (Label × Doc) := if 0 < c.underContract then [(.usesContract, .flag true)] else []
  let mark (m : Mark) : List (Label × Doc) := [(.premise, .text (.mark m)), (.explanation, .text (.markText m))]
  let head : List (Label × Doc) :=
    [(.schema, l .schemaValue), (.message, l .messageText), (.decision, l .decisionText),
      (.verification, l .none_),
      (.framework, l (match s.framework with | .dataform => .dataform | .dbt => .dbt))] ++
      (if s.sound then [] else [(.defects, l .defectsText)])
  match form with
  | .presence =>
    .obj (head ++ [(.features, .arr (s.features.map fun c =>
      .obj (feature c.feature ++ cls c ++ contracted c ++ [(.blocking, .flag (0 < c.blocked + c.finals + c.behind))]))),
      (.restsOn, .arr (s.marks.map fun x => .obj (mark x.1))),
      (.tablePremises, .arr (s.premises.map fun x => .obj [(.about, .text (.topic x.1))]))])
  | .counts =>
    let classes (xs : List (List Class × Nat)) : Doc := .arr (xs.map fun x =>
      .obj [(.classes, .arr (x.1.map fun c => .text (.cls c))), (.count, .count x.2)])
    let origins (o : Origins) : Doc :=
      .obj [(.ownOnly, .count o.own), (.upstreamOnly, .count o.upstream), (.ownAndUpstream, .count o.both), (.noObstacle, .count o.neither)]
    .obj (head ++
      [(.scope, l (if s.oneTarget then .oneTarget else .wholeProject)),
        (.counted, l .countedText),
        (.overview, .obj [(.finalTables, s.finalCounts.doc), (.allTables, s.allCounts.doc)]),
        (.nodes, .arr (s.nodes.map fun x => .obj [(.kind, .text (.sort x.1)), (.count, .count x.2)])),
        (.withoutRows, .arr (s.apart.map fun x => .obj [(.kind, .text (.label (.apart x.1))), (.count, .count x.2)])),
        (.defectiveNodes, .count s.defective),
        (.externalInputs, .obj [(.total, .count s.externalInputs), (.withoutSchema, .count s.externalInputsWithoutSchema)]),
        (.tables, classes s.targets), (.finalTables, classes s.finals),
        (.origins, .obj [(.tables, origins s.origins), (.finalTables, origins s.finalOrigins)]),
        (.restsOn, .arr (s.marks.map fun x => .obj (mark x.1 ++ [(.finalTables, .count x.2)]))),
        (.tablePremises, .arr (s.premises.map fun x => .obj [(.about, .text (.topic x.1)), (.finalTables, .count x.2)])),
        (.contractCounts, .arr (s.byContracts.map fun x => .obj [(.contracts, .count x.1), (.finalTables, .count x.2)])),
        (.features, .arr (s.features.map fun c => .obj (feature c.feature ++ cls c ++
          [(.nodesUsing, .count c.using_), (.nodesUsingSyntaxOnly, .count c.syntaxOnly),
            (.nodesUsingUnderContract, .count c.underContract), (.nodesBlocked, .count c.blocked), (.finalTablesBlocked, .count c.finals),
            (.nodesBlockedBehind, .count c.behind)]))),
        (.blockingSets, .arr (s.blockingSets.map fun x =>
          .obj [(.features, .arr (x.1.map fun f => .text (.feature f))), (.finalTables, .count x.2)]))])

mutual
/-- 意味: 出力を JSON の値にする。 -/
def Doc.toJson : Doc → Json
  | .text a => .str a.text
  | .count n => .num (toString n)
  | .flag b => .bool b
  | .arr xs => .arr (Doc.listJson xs)
  | .obj fs => .obj (Doc.fieldsJson fs)
def Doc.listJson : List Doc → List Json
  | [] => []
  | x :: xs => x.toJson :: Doc.listJson xs
def Doc.fieldsJson : List (Label × Doc) → List (String × Json)
  | [] => []
  | (l, d) :: rest => (l.text, d.toJson) :: Doc.fieldsJson rest
end

/-- 意味: 文字だけの並びを、1 行に書いたもの。文字でないものがあれば「なし」。 -/
def Doc.words? : List Doc → Option (List String)
  | [] => some []
  | .text a :: xs => (Doc.words? xs).map (a.text :: ·)
  | _ :: _ => none

mutual
/-- 意味: 出力を、字下げした文字にする。 -/
def Doc.lines (indent : String) : Doc → List String
  | .text a => [indent ++ a.text]
  | .count n => [indent ++ toString n]
  | .flag b => [indent ++ toString b]
  | .arr xs => match Doc.words? xs with
    | some ws => [indent ++ " + ".intercalate ws]
    | none => Doc.itemLines indent xs
  | .obj fs => Doc.fieldLines indent fs
def Doc.itemLines (indent : String) : List Doc → List String
  | [] => []
  | x :: xs =>
    (match x with
     | .obj ((_, d) :: rest) =>
       -- the first member of an entry is its name
       d.lines (indent ++ "- ") ++ Doc.fieldLines (indent ++ "    ") rest
     | d => d.lines (indent ++ "- ")) ++ Doc.itemLines indent xs
def Doc.fieldLines (indent : String) : List (Label × Doc) → List String
  | [] => []
  | (l, d) :: rest =>
    (match d with
     | .text a => [indent ++ l.text ++ ": " ++ a.text]
     | .count n => [indent ++ l.text ++ ": " ++ toString n]
     | .flag b => [indent ++ l.text ++ ": " ++ toString b]
     | .arr xs => match Doc.words? xs with
       | some ws => [indent ++ l.text ++ ": " ++ " + ".intercalate ws]
       | none => (indent ++ l.text ++ ":") :: Doc.itemLines (indent ++ "  ") xs
     | .obj fs => (indent ++ l.text ++ ":") :: Doc.fieldLines (indent ++ "  ") fs) ++ Doc.fieldLines indent rest
end

/-- 意味: 集計に現れうる文字の全体。パイプラインに依らない、決まった一覧。 -/
def fixedTexts : List String :=
  Label.all.map Label.text ++ Feature.all.map Feature.name ++
    Feature.all.map (fun f => f.words.getD "") ++ NodeSort.all.map NodeSort.name ++ Class.all.map Class.name ++
    Mark.all.map Mark.name ++ Mark.all.map Mark.text ++ Topic.all.map Topic.nameEn

/-- Every text of a JSON value — keys and strings — is one of the fixed texts, and every number
is a natural number.

意味: JSON の値の文字（キーと文字列）がどれも決まった一覧にあり、数がどれも自然数であること。 -/
inductive FixedJson : Json → Prop where
  | str {s : String} (h : s ∈ fixedTexts) : FixedJson (.str s)
  | num (n : Nat) : FixedJson (.num (toString n))
  | bool (b : Bool) : FixedJson (.bool b)
  | arr {xs : List Json} (h : ∀ x ∈ xs, FixedJson x) : FixedJson (.arr xs)
  | obj {fs : List (String × Json)} (hk : ∀ f ∈ fs, f.1 ∈ fixedTexts)
      (h : ∀ f ∈ fs, FixedJson f.2) : FixedJson (.obj fs)

theorem Label.text_fixed (l : Label) : l.text ∈ fixedTexts := by
  simp only [fixedTexts, List.mem_append]
  simp [List.mem_map_of_mem l.mem_all]

theorem Atom.text_fixed (a : Atom) : a.text ∈ fixedTexts := by
  cases a with
  | label l => exact l.text_fixed
  | feature f => simp only [fixedTexts, List.mem_append]; simp [Atom.text, List.mem_map_of_mem (f := Feature.name) f.mem_all]
  | inSql f =>
    have h : f.words.getD "" ∈ Feature.all.map fun f => f.words.getD "" := List.mem_map_of_mem (f := fun f : Feature => f.words.getD "") f.mem_all
    simp only [fixedTexts, List.mem_append, Atom.text]; simp only [h, or_true, true_or]
  | sort s => simp only [fixedTexts, List.mem_append]; simp [Atom.text, List.mem_map_of_mem (f := NodeSort.name) s.mem_all]
  | cls c => simp only [fixedTexts, List.mem_append]; simp [Atom.text, List.mem_map_of_mem (f := Class.name) c.mem_all]
  | mark m => simp only [fixedTexts, List.mem_append]; simp [Atom.text, List.mem_map_of_mem (f := Mark.name) m.mem_all]
  | markText m => simp only [fixedTexts, List.mem_append]; simp [Atom.text, List.mem_map_of_mem (f := Mark.text) m.mem_all]
  | topic i =>
    have h : Topic.all[i].nameEn ∈ Topic.all.map Topic.nameEn := List.mem_map_of_mem (List.getElem_mem i.2)
    simp only [fixedTexts, List.mem_append, Atom.text]; exact .inr h

theorem keys_fixed : ∀ (fs : List (Label × Doc)), ∀ f ∈ Doc.fieldsJson fs, f.1 ∈ fixedTexts
  | [], _, h => by cases h
  | (l, d) :: rest, f, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact l.text_fixed
    · exact keys_fixed rest f h

mutual
/-- 題名: 集計に現れる文字は、どれもパイプラインに依らない決まった一覧の中にある

**The summary contains nothing of the user's.** Every key and every string of the document is
in `fixedTexts`, a list that does not depend on the pipeline, and every number is a count.
So no SQL text, no name, no literal, no comment, no path and no message of the analyzer is in
it, whatever the pipeline contains.

変数:
* `d` — 出力。例: あるプロジェクトの診断の集計 -/
theorem toJson_fixed : ∀ d : Doc, FixedJson d.toJson
  | .text a => .str a.text_fixed
  | .count n => .num n
  | .flag b => .bool b
  | .arr xs => .arr (listJson_fixed xs)
  | .obj fs => .obj (keys_fixed fs) (fieldsJson_fixed fs)
theorem listJson_fixed : ∀ (xs : List Doc), ∀ x ∈ Doc.listJson xs, FixedJson x
  | [], _, h => by cases h
  | d :: ds, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact toJson_fixed d
    · exact listJson_fixed ds x h
theorem fieldsJson_fixed : ∀ (fs : List (Label × Doc)), ∀ f ∈ Doc.fieldsJson fs,
    FixedJson f.2
  | [], _, h => by cases h
  | (l, d) :: rest, f, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact toJson_fixed d
    · exact fieldsJson_fixed rest f h
end

/-! ### The text form -/

/-- 意味: 文字の形の出力で、項目と値のあいだに置かれる決まった文字。 -/
def layoutTexts : List String := ["", "  ", "    ", "- ", ":", ": ", " + "]

/-- A line of the text form is made of the fixed texts, counts, truth values and the fixed
layout, and of nothing else.

意味: 1 行の文字が、決まった一覧の文字、件数、真偽、決まった区切りだけをつないだものであること。 -/
inductive FixedText : String → Prop where
  | layout {s : String} (h : s ∈ layoutTexts) : FixedText s
  | text {s : String} (h : s ∈ fixedTexts) : FixedText s
  | num (n : Nat) : FixedText (toString n)
  | bool (b : Bool) : FixedText (toString b)
  | append {a b : String} (ha : FixedText a) (hb : FixedText b) : FixedText (a ++ b)

theorem intercalate_fixed (sep : String) (hs : FixedText sep) :
    ∀ ws : List String, (∀ w ∈ ws, FixedText w) → FixedText (sep.intercalate ws)
  | [], _ => by rw [String.intercalate_nil]; exact .layout (by decide)
  | [w], h => by rw [String.intercalate_singleton]; exact h w List.mem_cons_self
  | w :: x :: ws, h => by
    rw [String.intercalate_cons_cons]
    exact .append (.append (h w List.mem_cons_self) hs)
      (intercalate_fixed sep hs (x :: ws) fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem words_fixed : ∀ (xs : List Doc) (ws : List String), Doc.words? xs = some ws → ∀ w ∈ ws, FixedText w
  | [], ws, h, w, hw => by cases h; cases hw
  | .text a :: xs, ws, h, w, hw => by
    unfold Doc.words? at h
    cases hr : Doc.words? xs with
    | none => rw [hr] at h; cases h
    | some rest =>
      rw [hr] at h
      cases h
      rcases List.mem_cons.1 hw with rfl | hw
      · exact .text a.text_fixed
      · exact words_fixed xs rest hr w hw
  | .count _ :: _, _, h, _, _ | .flag _ :: _, _, h, _, _ | .arr _ :: _, _, h, _, _ | .obj _ :: _, _, h, _, _ => by
    cases h

mutual
/-- 題名: 集計を文字で出した形にも、パイプラインから来た文字は無い

**The text form of the summary contains nothing of the user's either.** Every line is made of the
fixed texts, of counts and of a fixed layout.

変数:
* `d` — 出力。例: あるプロジェクトの診断の集計
* `indent` — 行の先頭の字下げ
* `line` — 出力の行の一つ -/
theorem lines_fixed : ∀ (d : Doc) (indent : String), FixedText indent → ∀ line ∈ d.lines indent, FixedText line
  | .text a, i, hi, l, h => by
    rw [Doc.lines, List.mem_singleton] at h
    exact h ▸ .append hi (.text a.text_fixed)
  | .count n, i, hi, l, h => by
    rw [Doc.lines, List.mem_singleton] at h
    exact h ▸ .append hi (.num n)
  | .flag b, i, hi, l, h => by
    rw [Doc.lines, List.mem_singleton] at h
    exact h ▸ .append hi (.bool b)
  | .arr xs, i, hi, l, h => by
    rw [Doc.lines] at h
    split at h
    · rename_i ws hw
      rw [List.mem_singleton] at h
      exact h ▸ .append hi (intercalate_fixed _ (.layout (by decide)) ws (words_fixed xs ws hw))
    · exact itemLines_fixed xs i hi l h
  | .obj fs, i, hi, l, h => by
    rw [Doc.lines] at h
    exact fieldLines_fixed fs i hi l h
theorem itemLines_fixed : ∀ (xs : List Doc) (indent : String), FixedText indent →
    ∀ line ∈ Doc.itemLines indent xs, FixedText line
  | [], _, _, _, h => by cases h
  | .obj ((k, d) :: rest) :: xs, i, hi, l, h => by
    rw [Doc.itemLines, List.mem_append, List.mem_append] at h
    rcases h with (h | h) | h
    · exact lines_fixed d _ (.append hi (.layout (by decide))) l h
    · exact fieldLines_fixed rest _ (.append hi (.layout (by decide))) l h
    · exact itemLines_fixed xs i hi l h
  | .obj [] :: xs, i, hi, l, h => by
    simp only [Doc.itemLines, List.mem_append] at h
    rcases h with h | h
    · simp [Doc.lines, Doc.fieldLines] at h
    · exact itemLines_fixed xs i hi l h
  | .text a :: xs, i, hi, l, h => by
    simp only [Doc.itemLines, List.mem_append] at h
    rcases h with h | h
    · exact lines_fixed (.text a) _ (.append hi (.layout (by decide))) l h
    · exact itemLines_fixed xs i hi l h
  | .count n :: xs, i, hi, l, h => by
    simp only [Doc.itemLines, List.mem_append] at h
    rcases h with h | h
    · exact lines_fixed (.count n) _ (.append hi (.layout (by decide))) l h
    · exact itemLines_fixed xs i hi l h
  | .flag b :: xs, i, hi, l, h => by
    simp only [Doc.itemLines, List.mem_append] at h
    rcases h with h | h
    · exact lines_fixed (.flag b) _ (.append hi (.layout (by decide))) l h
    · exact itemLines_fixed xs i hi l h
  | .arr ys :: xs, i, hi, l, h => by
    simp only [Doc.itemLines, List.mem_append] at h
    rcases h with h | h
    · exact lines_fixed (.arr ys) _ (.append hi (.layout (by decide))) l h
    · exact itemLines_fixed xs i hi l h
theorem fieldLines_fixed : ∀ (fs : List (Label × Doc)) (indent : String), FixedText indent →
    ∀ line ∈ Doc.fieldLines indent fs, FixedText line
  | [], _, _, _, h => by cases h
  | (k, d) :: rest, i, hi, l, h => by
    have head : FixedText (i ++ k.text) := .append hi (.text k.text_fixed)
    have colon : FixedText (i ++ k.text ++ ": ") := .append head (.layout (by decide))
    rw [Doc.fieldLines.eq_def] at h
    replace h := List.mem_append.1 h
    rcases h with h | h
    · match d, h with
      | .text a, h => rw [List.mem_singleton] at h; exact h ▸ .append colon (.text a.text_fixed)
      | .count n, h => rw [List.mem_singleton] at h; exact h ▸ .append colon (.num n)
      | .flag b, h => rw [List.mem_singleton] at h; exact h ▸ .append colon (.bool b)
      | .arr xs, h =>
        dsimp only at h
        split at h
        · rename_i ws hw
          rw [List.mem_singleton] at h
          exact h ▸ .append colon (intercalate_fixed _ (.layout (by decide)) ws (words_fixed xs ws hw))
        · rcases List.mem_cons.1 h with h | h
          · exact h ▸ .append head (.layout (by decide))
          · exact itemLines_fixed xs _ (.append hi (.layout (by decide))) l h
      | .obj fs, h =>
        rcases List.mem_cons.1 h with h | h
        · exact h ▸ .append head (.layout (by decide))
        · exact fieldLines_fixed fs _ (.append hi (.layout (by decide))) l h
    · exact fieldLines_fixed rest i hi l h
end

mutual
/-- 意味: 出力に件数が一つも無いこと。 -/
def Doc.countFree : Doc → Bool
  | .count _ => false
  | .text _ | .flag _ => true
  | .arr xs => Doc.listFree xs
  | .obj fs => Doc.fieldsFree fs
def Doc.listFree : List Doc → Bool
  | [] => true
  | x :: xs => x.countFree && Doc.listFree xs
def Doc.fieldsFree : List (Label × Doc) → Bool
  | [] => true
  | (_, d) :: rest => d.countFree && Doc.fieldsFree rest
end

/-- 題名: 有無だけの集計には、件数が一つも無い

変数:
* `s` — 集計 -/
theorem presence_countFree (s : Summary) : (s.doc .presence).countFree = true := by
  have free : ∀ {α : Type} (g : α → Doc), (∀ x, (g x).countFree = true) → ∀ xs : List α, Doc.listFree (xs.map g) = true := by
    intro α g hg xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, Doc.listFree, ih, hg, Bool.and_true]
  unfold Summary.doc
  simp only [List.append_assoc]
  cases hd : s.sound <;>
    simp only [↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append, Doc.countFree, Doc.fieldsFree, Bool.true_and,
      Bool.and_true, Bool.and_eq_true] <;>
    refine ⟨free _ (fun c => ?_) _, free _ (fun x => rfl) _, free _ (fun x => rfl) _⟩ <;>
    cases hw : c.feature.words <;> by_cases hb : 0 < c.blocked + c.finals + c.behind <;> by_cases hc : 0 < c.underContract <;> simp [hb, hc] <;> rfl

/-- 題名: どれか 1 つの最終テーブルが外部契約などに頼っていれば、集計のどの形にも、そのことが必ず書かれる

**The summary never hides what a table rests on.**

変数:
* `b`、`r` — 診断の始まりで決まったものと、結果
* `form` — 集計の形
* `t` — 集計する対象の 1 つ
* `m` — それに付いた印。例: 外部契約に頼る -/
theorem marks_summarised {sha : ByteArray → String} (b : Base sha) (r : Result) (form : Cli.SummaryForm) (t : TargetReport)
    (ht : t ∈ summarised b r) (m : Mark) (hm : m ∈ t.marks) :
    ∃ fields entries entry, (summarise b r).doc form = .obj fields ∧ (.restsOn, .arr entries) ∈ fields ∧ .obj entry ∈ entries ∧
      (.premise, .text (.mark m)) ∈ entry := by
  have hx : ∃ n, (m, n) ∈ (summarise b r).marks := by
    have hp : 0 < ((summarised b r).filter (·.marks.contains m)).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨ht, List.contains_iff_mem.2 hm⟩)
    refine ⟨((summarised b r).filter (·.marks.contains m)).length, List.mem_filterMap.2 ⟨m, m.mem_all, ?_⟩⟩
    split
    · rename_i h; rw [h] at hp; cases hp
    · rfl
  obtain ⟨n, hn⟩ := hx
  unfold Summary.doc
  cases form
  · exact ⟨_, (summarise b r).marks.map fun x => .obj [(Label.premise, .text (.mark x.1)), (.explanation, .text (.markText x.1)), (.finalTables, .count x.2)], _, rfl,
      List.mem_append_right _ (by simp [List.mem_cons]), List.mem_map_of_mem (f := fun x : Mark × Nat => Doc.obj [(Label.premise, .text (.mark x.1)), (.explanation, .text (.markText x.1)), (.finalTables, .count x.2)]) hn, List.mem_cons_self⟩
  · exact ⟨_, (summarise b r).marks.map fun x => .obj [(Label.premise, .text (.mark x.1)), (.explanation, .text (.markText x.1))], _, rfl,
      List.mem_append_right _ (by simp [List.mem_cons]), List.mem_map_of_mem (f := fun x : Mark × Nat => Doc.obj [(Label.premise, .text (.mark x.1)), (.explanation, .text (.markText x.1))]) hn, List.mem_cons_self⟩

/-- 題名: 一部のテーブルについてだけ外で確かめる前提が、最終テーブルのどれか 1 つにでもあれば、集計のどの形にも、それが何についてのものかが必ず書かれる

**The summary never hides that something has to be confirmed for some of the final tables.** It names the fact by a fixed word, not the text.

変数:
* `b`、`r` — 診断の始まりで決まったものと、結果
* `form` — 集計の形
* `t` — 集計する対象の 1 つ
* `p` — その対象についての、印にも共通の一覧にも無い前提の文 -/
theorem premises_summarised {sha : ByteArray → String} (b : Base sha) (r : Result) (form : Cli.SummaryForm) (t : TargetReport)
    (ht : t ∈ summarised b r) (p : String) (hp : p ∈ t.others (toldElsewhere b r)) :
    ∃ fields entries entry i, (summarise b r).doc form = .obj fields ∧ (.tablePremises, .arr entries) ∈ fields ∧ .obj entry ∈ entries ∧
      (.about, .text (.topic i)) ∈ entry ∧ Topic.all[i].nameEn = (premiseTopic p).nameEn := by
  obtain ⟨x, hx, he⟩ := List.mem_map.1 (premiseTopic p).nameEn_listed
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  let i : Fin Topic.all.length := ⟨k, hk⟩
  have hn : ∃ n, (i, n) ∈ (summarise b r).premises := by
    have h0 : 0 < premiseCount (toldElsewhere b r) (summarised b r) i :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨ht, List.any_eq_true.2 ⟨p, hp, beq_iff_eq.2 he.symm⟩⟩)
    refine ⟨premiseCount (toldElsewhere b r) (summarised b r) i, List.mem_filterMap.2 ⟨i, List.mem_finRange i, ?_⟩⟩
    split
    · rename_i h; rw [h] at h0; cases h0
    · rfl
  obtain ⟨n, hn⟩ := hn
  unfold Summary.doc
  cases form
  · exact ⟨_, (summarise b r).premises.map fun x => .obj [(Label.about, .text (.topic x.1)), (.finalTables, .count x.2)], _, i, rfl,
      List.mem_append_right _ (by simp [List.mem_cons]),
      List.mem_map_of_mem (f := fun x : Fin Topic.all.length × Nat => Doc.obj [(Label.about, .text (.topic x.1)), (.finalTables, .count x.2)]) hn,
      List.mem_cons_self, he⟩
  · exact ⟨_, (summarise b r).premises.map fun x => .obj [(Label.about, .text (.topic x.1))], _, i, rfl,
      List.mem_append_right _ (by simp [List.mem_cons]),
      List.mem_map_of_mem (f := fun x : Fin Topic.all.length × Nat => Doc.obj [(Label.about, .text (.topic x.1))]) hn, List.mem_cons_self, he⟩

/-- 題名: 成果物のどこかに欠陥があれば、どの集計にも、成果物の全体が断られることが必ず書かれる

**A defect anywhere in the artifact is announced**, also when it lies outside the closure of the named
target: `translate` refuses the whole artifact until it is repaired.

変数:
* `b`、`r` — 診断の始まりで決まったものと、結果
* `form` — 集計の形 -/
theorem defects_announced {sha : ByteArray → String} (b : Base sha) (r : Result) (form : Cli.SummaryForm)
    (h : b.sound = false) :
    ∃ fields, (summarise b r).doc form = .obj fields ∧ (.defects, .text (.label .defectsText)) ∈ fields := by
  have hs : (summarise b r).sound = false := h
  unfold Summary.doc
  cases form <;> refine ⟨_, rfl, ?_⟩ <;> simp [hs]

end Flowtract.Assess
