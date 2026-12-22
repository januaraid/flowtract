import Flowtract.Assess.Diagnosis
import Std.Data.HashSet

/-!
# Flowtract.Assess.Run — the operation `assess`

What the executable runs, in the order in which it runs it:

1. `invocation` and `proceed?`: the judgement of the command line and the limits of the run;
2. `begin`: the artifacts are read by the rules of `read`, the analyzer is compared with the
   pinned one, the schemas of the external input tables are taken from the Lean declarations
   (if a project is named) and from the metadata (if given). Unusable input ends the run (3);
3. `Session`: the requests for the analyzer, round by round, and the diagnosis of every node
   (`Flowtract.Assess.Diagnosis`);
4. `result`: the diagnosis of every target. The verdict "within the technical range" is given
   only if `Translate.run` delivers for this very target, on the answers the diagnosis was made
   from (`inRange_translates`).

A diagnosis that was made is delivered with exit code 0, whatever it says; it verifies nothing.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Content RawNode Json ReadInput)
open Flowtract.Translate (M Stop StepInput Final)

/-! ## The command line -/

/-- 意味: コマンドラインの判定。誤りは呼び出し方の誤り（2）。解析器に固定したメモリの上限より小さい
メモリの上限は、`translate` と同じく、使えない入力（3）として断る。 -/
def invocation (options : List (String × String)) : M Cli.Invocation :=
  match Cli.parse ⟨Cli.Operation.assess.name, options⟩ with
  | .error (.notApplicable o) =>
    .error (.stopped (.usage (.notApplicable o)) ("option --" ++ o.name ++ " cannot be used with assess"))
  | .error e => .error (.stopped (.usage e) (Translate.usageMessage e))
  | .ok inv =>
    if inv.limits.memoryMegabytes * Translate.megabyte < GoogleSql.Analyzer.pinnedRuntime.memoryLimit then
      Translate.stopInput ("option --" ++ Cli.Opt.memoryLimit.name ++ " " ++
        toString inv.limits.memoryMegabytes ++ " is below the fixed memory of the analyzer (" ++
        toString (GoogleSql.Analyzer.pinnedRuntime.memoryLimit / Translate.megabyte) ++
        " megabytes), which this version cannot lower: the limit cannot be applied")
    else .ok inv

/-- 意味: 資源の上限で止めた診断の終わり。終了コード 5。診断は何も出さない。 -/
def interruptedFinal (limits : Cli.Limits) (k : Cli.LimitKind) (seen : Cli.LimitSeen := .stopped) : Final :=
  ⟨Cli.exitCode (.interrupted k), "",
    Cli.limitText limits k seen ++
      "; no diagnosis was delivered. This is a technical interruption, not a result about the pipeline.\n", none⟩

/-- 意味: 終わり方 1 つを、終了コードと出力の文字にする。 -/
def stopFinal : Stop → Final
  | .need _ _ => ⟨5, "", "failure of the tool: a request without a session\n", none⟩
  | s =>
    match (s.output).final? fun a => match a.outcome with
        | .input (.artifact d) => "unusable input: " ++ d
        | .unsupported (.combination k) =>
          "the combination " ++ k.framework ++ " / " ++ k.dialect ++ " / " ++ k.engine ++ " is not supported"
        | _ => "the compiled artifacts cannot be used" with
    | some f => f
    | none => ⟨5, "", "failure of the tool: an end without an answer\n", none⟩

/-- 意味: コマンドラインだけの判定と、実行の上限。 -/
def proceed? (options : List (String × String)) : Except Final Translate.Proceed :=
  match invocation options with
  | .error s => .error (stopFinal s)
  | .ok inv =>
    .ok ⟨inv.limits, interruptedFinal inv.limits .time, interruptedFinal inv.limits .memory,
      interruptedFinal inv.limits .memory .buildFailed⟩

/-! ## The beginning -/

/-- What the shell hands over.

意味: シェルが渡すもの。打たれたままのオプション、成果物の内容、プロジェクトが宣言したスキーマの文書と
その識別値（`--project` があるとき）、メタデータの値（`--metadata` があるとき。JSON として読めなければ、
その理由）、解析器の束と記述子集合。 -/
structure Input where
  options : List (String × String)
  read : ReadInput
  declared : Option (Json × String)
  metadata : Option (Except String Json)
  bundle : Translate.Bundle
  descriptor : ByteArray

/-- 意味: 対象 `target` についての `translate` の呼び出しのオプション。`--project` は、スキーマの
宣言の場所であり、変換の判定には使われない。指定が無ければ `.` とする。 -/
def translateOptions (inv : Cli.Invocation) (target : String) : List (String × String) :=
  [Cli.Opt.framework, .dialect, .engine, .compiled, .compiledIncremental, .compiledFullRefresh].filterMap
      (fun o => (inv.get o).map (o.name, ·)) ++
    [(Cli.Opt.project.name, (inv.get .project).getD "."), (Cli.Opt.target.name, target),
      (Cli.Opt.format.name, "json")]

/-- Where the schemas came from.

意味: 入力テーブルのスキーマの出所と、使わなかったメタデータ。 -/
structure SchemaUse where
  declared : List String := []
  metadata : List String := []
  /-- Entries of the metadata that could not be used, with the reason. -/
  refused : List (String × String) := []
  /-- Tables of the metadata that no node of the project reads as an external input. -/
  unrelated : Nat := 0

/-- What a run knows before it asks the analyzer anything.

意味: 解析器に聞く前に決まるもの。呼び出し、`translate` への引き渡しのひな形（対象と答えが空のもの）、
対象によらない共通の部分（`shared_eq` が、`Shared.of` で計算したものであることを保証する）、読み取り、
診断の対象、診断するノード（依存の順）、指定された対象。 -/
structure Base (sha : ByteArray → String) where
  inv : Cli.Invocation
  template : StepInput
  wantInc : Bool
  wantFr : Bool
  shared : Shared
  shared_eq : shared = Shared.of sha template wantInc wantFr
  reading : Adapter.Reading
  project : Project
  nodes : List RawNode
  target : Option String
  schemaUse : SchemaUse

/-- 意味: メタデータのテーブルを、宣言の無い入力テーブルのスキーマとして加える。宣言が優先する。同じ
テーブルが 2 度あれば、同じ内容なら 1 つとし、違えばあとのものを使わずに理由を残す。 -/
def addMetadata (content : Content) (declared : List Schema.Table) (m : Metadata.Read) :
    List Schema.Table × Std.HashMap String Schema.Table × SchemaUse :=
  let declaredNames := declared.map (·.table)
  let isNode : Std.HashSet String := Std.HashSet.ofList content.names
  let isSource : Std.HashSet String := Std.HashSet.ofList content.sources
  let step (acc : List Schema.Table × Std.HashMap String Schema.Table × SchemaUse) (t : Schema.Table) :=
    let (used, nodes, use) := acc
    if isNode.contains t.table then (used, nodes.insertIfNew t.table t, use)
    else if !isSource.contains t.table then (used, nodes, { use with unrelated := use.unrelated + 1 })
    else if declaredNames.contains t.table then
      (used, nodes, { use with refused := use.refused ++ [(t.table, "the Lean project declares this table; the declaration is used")] })
    else if !Schema.wellFormed [t] then
      (used, nodes, { use with refused := use.refused ++ [(t.table, "the columns are not well formed (" ++ Schema.wellFormedRule ++ ")")] })
    else
      match used.find? (·.table == t.table) with
      | some u =>
        if u = t then acc
        else (used, nodes, { use with refused := use.refused ++ [(t.table, "the table is given twice with different columns; the first is used")] })
      | none => (used ++ [t], nodes, { use with metadata := use.metadata ++ [t.table] })
  m.tables.foldl step ([], ∅, { declared := declaredNames, refused := m.refused })

/-- 意味: スキーマの文書と、その識別値（`translate` が確かめるもの）。 -/
def schemaDocument (sha : ByteArray → String) (tables : List Schema.Table) : Json × String :=
  (Schema.toJson tables, sha ((Schema.toJson tables).render ++ "\n").toUTF8)

/-- **The beginning of a diagnosis**: everything that can end the run before the analyzer is
asked.

意味: 診断の始まり。コマンドライン、成果物の読み取り（`read` の判定。成果物全体について対応範囲の外に
あるものは、診断を止めずに妨げとして残す）、解析器の束、スキーマの宣言とメタデータ、対象を確かめる。 -/
def begin (sha : ByteArray → String) (i : Input) : M (Base sha) :=
  match invocation i.options with
  | .error e => .error e
  | .ok inv =>
    let wantInc := (inv.get .compiledIncremental).isSome
    let wantFr := (inv.get .compiledFullRefresh).isSome
    let read : ReadInput := { i.read with options := translateOptions inv "" }
    let bare : StepInput :=
      { framework := (inv.get .framework).getD "", dialect := (inv.get .dialect).getD ""
        engine := (inv.get .engine).getD "", target := "", format := "json", read
        schemas := .null, schemasSha256 := "", bundle := i.bundle, descriptor := i.descriptor
        responses := [] }
    let recognised := Adapter.recognise read wantInc wantFr
    let answer := readAnswer (Shared.build sha bare recognised)
      { operation := Cli.Operation.read.name
        options := (Translate.readOptions read.options).filter (·.1 != Cli.Opt.target.name)
        artifacts := read.artifacts }
    match recognised, answer.outcome with
    | .error _, _ => .error (.refused answer)
    | .ok _, .usage _ | .ok _, .input _ | .ok _, .unsupported (.combination _) => .error (.refused answer)
    | .ok reading, _ =>
      let content := reading.extraction.content
      match Translate.checkBundle sha bare with
      | .error e => .error e
      | .ok _ =>
        let declared : M (List Schema.Table) :=
          match i.declared with
          | none => .ok []
          | some (doc, digest) =>
            (Translate.declaredSchemas sha { bare with schemas := doc, schemasSha256 := digest } content).map (·.1)
        match declared with
        | .error e => .error e
        | .ok declared =>
          let metadata : M Metadata.Read :=
            match i.metadata with
            | none => .ok {}
            | some (.error e) => Translate.stopInput ("the file --metadata names cannot be used: " ++ e)
            | some (.ok j) => .ok (Metadata.ofJson j)
          match metadata with
          | .error e => .error e
          | .ok m =>
            let (added, nodeMetadata, schemaUse) := addMetadata content declared m
            let tables := declared ++ added
            if !Schema.wellFormed tables then
              Translate.stopInput ("the declared schemas and the metadata together are not well formed (" ++ Schema.wellFormedRule ++ ")")
            else
              let (doc, digest) := schemaDocument sha tables
              let template : StepInput := { bare with schemas := doc, schemasSha256 := digest }
              let shared := Shared.build sha template recognised
              match shared.order, shared.descriptors with
              | some order, .ok descriptors =>
                let project : Project :=
                  { content, look := shared.look, order, descriptors
                    schemas := tables.foldl (fun h t => h.insert t.table t) ∅
                    nodeMetadata
                    graph := { nodes := content.nodes.map (Adapter.RawNode.toNode (fun _ => []) fun _ => "")
                               sources := content.sources } }
                let done (names : List String) (target : Option String) : M (Base sha) :=
                  .ok { inv, template, wantInc, wantFr, shared, shared_eq := rfl, reading, project
                        nodes := names.filterMap shared.look, target, schemaUse }
                match inv.get .target with
                | none => done order none
                | some t =>
                  match Adapter.resolveTarget content t with
                  | .error (.unknown n) =>
                    Translate.stopInput ("target " ++ n ++ " does not name a node; a target is named by its full name (database.schema.name)")
                  | .error (.ambiguous n cs) =>
                    Translate.stopInput ("target " ++ n ++ " is ambiguous: " ++ ", ".intercalate cs)
                  | .ok x =>
                    match targetClosure shared.look shared.order content x with
                    | some C => done C (some x)
                    | none => Translate.stopInput ("target " ++ x ++ " is a declared source, not a node of the pipeline")
              | none, _ => Translate.stopFailed "the nodes could not be ordered by their dependencies"
              | _, .error e => Translate.stopFailed ("the descriptor set cannot be read: " ++ e)

/-! ## The diagnosis of a target -/

/-- 意味: 対象 1 つの診断。名前、種類、ほかのノードに読まれない最終のテーブルか、依存閉包、閉包が読む
外部入力、対象そのものについての妨げ、閉包のノードの妨げ、変換が渡されたか。 -/
structure TargetReport where
  name : String
  sort : NodeSort
  final : Bool
  closure : List String
  sources : List String
  own : List Obstacle
  /-- The obstacles of the nodes of the closure, with the node. -/
  below : List (String × Obstacle)
  converted : Bool

def TargetReport.obstacles (r : TargetReport) : List Obstacle := r.own ++ r.below.map (·.2)

def TargetReport.classes (r : TargetReport) : List Class := classesOf r.converted r.obstacles

/-- The hand-over of `translate` for one target, with the answers that were collected.

意味: 対象 `t` についての `translate` への引き渡し。答えは、閉包 `C` のノードについて集めたもの。 -/
def targetInput {sha : ByteArray → String} (b : Base sha) (pool : Pool) (t : String) (C : List String) :
    StepInput :=
  { b.template with
    target := t
    read := { b.template.read with options := translateOptions b.inv t }
    responses := C.flatMap fun n =>
      [Translate.namesId n, Translate.analyzeId n].filterMap fun id =>
        (pool[id]?).map fun reply => ⟨id, reply⟩ }

/-- 意味: 変換が使った要求が、診断のあいだに実際に解析器へ送った要求と、バイト列として同じか（SHA-256 で
比べる）。違えば、答えは別の要求への答えであり、その変換は使わない。 -/
def sameRequests (asked : Std.HashMap String String) (T : Translate.Translation) : Bool :=
  T.exchanges.all fun x => asked[x.id]? == some x.requestSha256

/-- **The diagnosis of a target.** The conversion is tried when no node of the closure has an
obstacle.

意味: 対象 1 つの診断。閉包のノードにも成果物全体にも妨げが無いときに、`translate` の変換を行い、
変換が渡されたときだけ「変換できた」とする。 -/
def judgeOne {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String) (pool : Pool)
    (reports : Std.HashMap String NodeReport) (final : Bool) (n : RawNode) : TargetReport :=
  match targetClosure b.shared.look b.shared.order b.project.content n.name with
  | none =>
    { name := n.name, sort := NodeSort.of n.kind, final, closure := [n.name], sources := [], below := []
      own := [⟨.matter .toolFailure, none, .artifact, "the dependency closure could not be computed"⟩]
      converted := false }
  | some C =>
    let artifact := b.reading.unsupported.map fun u =>
      (⟨if u.2.1 = "node kind" then .matter .nodeKind else Feature.ofSetting u.2.1, none, .artifact,
        (if u.1 = "" then "" else u.1 ++ ": ") ++ u.2.1 ++ " = " ++ u.2.2⟩ : Obstacle)
    let below := C.flatMap fun x =>
      match reports[x]? with
      | some r => r.obstacles.map (x, ·)
      | none => [(x, ⟨.matter .toolFailure, none, .artifact, "the node was not diagnosed"⟩)]
    let (converted, own) : Bool × List Obstacle :=
      if !artifact.isEmpty || !below.isEmpty then (false, artifact)
      else
        match attempt sha b.shared b.wantInc b.wantFr (targetInput b pool n.name C) with
        | .ok (_, _, T) =>
          if sameRequests asked T then (true, [])
          else (false, [⟨.matter .toolFailure, none, .conversion,
            "the conversion of this target asks the analyzer something else than the diagnosis asked"⟩])
        | .error s => (false, [ofStop none s])
    { name := n.name, sort := NodeSort.of n.kind, final, closure := C
      sources := closureSources b.shared.look b.project.content C, own, below, converted }

/-- 題名: 対象が「範囲内」と診断されたなら、`translate` はその対象の変換を渡す。その変換は、意味保存の定理の前提を満たす

**"Within the technical range" is the conversion of the product.** If the diagnosis of a target
says so, then `Translate.step` — the function behind `flowtract translate`, and the one the goals
of `flowtract verify` are built from —, applied to the hand-over for this target with the
answers of this run, delivers a translation, and the translation satisfies the premises of the
preservation theorem. Conversely: a target `translate` refuses is never called within the
range. Nothing is said about any requirement: whether one can be proved is a different question.

変数:
* `b` — 診断の始まりで決まったもの
* `asked`、`pool` — 解析器への要求の識別値と、その答え
* `reports` — ノードの診断
* `final` — 最終のテーブルか
* `n` — 対象のノード。例: `mart.valid_orders` -/
theorem inRange_translates {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String)
    (pool : Pool) (reports : Std.HashMap String NodeReport) (final : Bool) (n : RawNode)
    (h : .inRange ∈ (judgeOne b asked pool reports final n).classes) :
    ∃ C format toFile T,
      targetClosure b.shared.look b.shared.order b.project.content n.name = some C ∧
      Translate.step sha (targetInput b pool n.name C) = .done format toFile T ∧
      Translate.Established (targetInput b pool n.name C) T := by
  have hc := ((inRange_iff _ _).1 h).1
  unfold judgeOne at hc
  split at hc
  · cases hc
  · rename_i C hC
    simp only at hc
    split at hc
    · cases hc
    · split at hc
      · rename_i f tf T hT
        rw [b.shared_eq, attempt_eq sha b.template (targetInput b pool n.name C) _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩] at hT
        have hs : Translate.step sha (targetInput b pool n.name C) = .done f tf T := by
          unfold Translate.step; rw [hT]
        exact ⟨C, f, tf, T, hC, hs, Translate.step_translated _ _ _ _ _ hs⟩
      · cases hc

/-- 題名: 閉包のノードの妨げは、どれも対象の妨げであり、その区分は対象の区分に現れる -/
theorem below_listed {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String)
    (pool : Pool) (reports : Std.HashMap String NodeReport) (final : Bool) (n : RawNode)
    (C : List String) (hC : targetClosure b.shared.look b.shared.order b.project.content n.name = some C)
    (x : String) (hx : x ∈ C) (r : NodeReport) (hr : reports[x]? = some r) (o : Obstacle)
    (ho : o ∈ r.obstacles) :
    (x, o) ∈ (judgeOne b asked pool reports final n).below ∧
      o.cls ∈ (judgeOne b asked pool reports final n).classes := by
  have hm : (x, o) ∈ (judgeOne b asked pool reports final n).below := by
    unfold judgeOne
    rw [hC]
    refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
    rw [hr]
    exact List.mem_map.2 ⟨o, ho, rfl⟩
  exact ⟨hm, obstacle_class_listed _ _ o
    (List.mem_append_right _ (List.mem_map.2 ⟨(x, o), hm, rfl⟩))⟩

/-! ## The whole result -/

/-- 意味: 診断の結果の全体。ノードの診断（依存の順）と、対象の診断。 -/
structure Result where
  nodes : List NodeReport
  targets : List TargetReport

/-- 意味: 最終のテーブル: ほかのテーブルやビューを作るノードに読まれないもの。 -/
def isFinal (nodes : List RawNode) : String → Bool :=
  let read : Std.HashSet String := nodes.foldl (fun s n =>
    if (NodeSort.of n.kind).buildsRelation || NodeSort.of n.kind == .ephemeral then
      n.declaredDeps.foldl (fun s d => if d == n.name then s else s.insert d) s else s) ∅
  fun x => !read.contains x

/-- 意味: 診断する対象。対象が指定されていればそのノード、いなければ、テーブルやビューを作るすべての
ノード。 -/
def targetsOf {sha : ByteArray → String} (b : Base sha) : List RawNode :=
  match b.target with
  | some t => b.nodes.filter (·.name == t)
  | none => b.nodes.filter fun n => (NodeSort.of n.kind).buildsRelation

/-- 意味: ノードの診断がそろったあとの、結果。 -/
def result {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String) (pool : Pool)
    (s : State) : Result :=
  let final := isFinal b.project.content.nodes
  { nodes := s.finished.reverse
    targets := (targetsOf b).map fun n => judgeOne b asked pool s.done (final n.name) n }

/-- 題名: 結果の中で「範囲内」とされた対象は、どれも `translate` が変換を渡す -/
theorem result_inRange_translates {sha : ByteArray → String} (b : Base sha)
    (asked : Std.HashMap String String) (pool : Pool) (s : State) (t : TargetReport)
    (ht : t ∈ (result b asked pool s).targets) (h : .inRange ∈ t.classes) :
    ∃ j format toFile T, j.target = t.name ∧ j.read.artifacts = b.template.read.artifacts ∧
      Translate.step sha j = .done format toFile T ∧ Translate.Established j T := by
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 ht
  obtain ⟨C, f, tf, T, hC, hs, he⟩ := inRange_translates b asked pool s.done _ n h
  refine ⟨targetInput b pool n.name C, f, tf, T, ?_, rfl, hs, he⟩
  unfold judgeOne
  rw [hC]
  rfl

/-! ## The session -/

/-- 意味: 解析器とのやりとりの途中。要求の識別値（SHA-256）、これまでの答え、ノードの診断の状態。 -/
structure Session (sha : ByteArray → String) where
  base : Base sha
  asked : Std.HashMap String String := ∅
  pool : Pool := ∅
  state : State

/-- 意味: 1 段の答え。解析器への要求か、結果か、終わり。 -/
inductive Turn where
  | need (requests : List Translate.Request)
  | done (r : Result)
  | failed (message : String)

def Session.ask {sha : ByteArray → String} (s : Session sha) (rs : List Translate.Request) : Session sha :=
  { s with asked := rs.foldl (fun h r => h.insert r.id (sha r.payload)) s.asked }

/-- 意味: いまある答えで進めるだけ進め、次の要求か結果を返す。 -/
def Session.advance {sha : ByteArray → String} (s : Session sha) : Session sha × Turn :=
  let (state, requests) := round s.base.project s.pool s.state
  let s := { s with state }
  if requests.isEmpty then
    if state.waiting.isEmpty then (s, .done (result s.base s.asked s.pool state))
    else (s, .failed "a node could be neither diagnosed nor asked for")
  else (s.ask requests, .need requests)

/-- 意味: 診断の最初の段。すべてのクエリについて、読むテーブルの名前をまとめて求める。 -/
def Session.start {sha : ByteArray → String} (b : Base sha) : Session sha × Turn :=
  let s : Session sha := { base := b, state := { waiting := b.nodes } }
  match firstRequests b.project b.nodes with
  | [] => s.advance
  | rs => (s.ask rs, .need rs)

/-- 意味: 答えを受け取って進める。求めていない要求への答えは、道具の失敗とする。 -/
def Session.next {sha : ByteArray → String} (s : Session sha) (answers : List Translate.Response) :
    Session sha × Turn :=
  match answers.find? fun a => (s.asked[a.id]?).isNone || (s.pool[a.id]?).isSome with
  | some a => (s, .failed ("an answer to the request " ++ a.id ++ ", which was not asked or was answered before"))
  | none =>
    Session.advance { s with pool := answers.foldl (fun h a => h.insert a.id a.reply) s.pool }

/-- 意味: `s` から答えを受け取って到達しうる状態。 -/
inductive Reachable {sha : ByteArray → String} (b : Base sha) : Session sha × Turn → Prop where
  | start : Reachable b (Session.start b)
  | next (x : Session sha × Turn) (answers : List Translate.Response) (h : Reachable b x) :
      Reachable b (x.1.next answers)

private def Covers {sha : ByteArray → String} (b : Base sha) (s : Session sha) : Prop :=
  s.base = b ∧ ∀ n ∈ b.nodes, n.name ∈ s.state.waiting.map (·.name) ∨ n.name ∈ s.state.finished.map (·.name)

private theorem advance_covers {sha : ByteArray → String} {b : Base sha} {s : Session sha} (h : Covers b s) :
    Covers b s.advance.1 ∧ ∀ r, s.advance.2 = .done r → ∀ n ∈ b.nodes, n.name ∈ r.nodes.map (·.name) := by
  have hk : ∀ n ∈ b.nodes,
      n.name ∈ (round s.base.project s.pool s.state).1.waiting.map (·.name) ∨
        n.name ∈ (round s.base.project s.pool s.state).1.finished.map (·.name) := by
    intro n hn
    apply advance_keeps
    rcases h.2 n hn with hw | hf
    · exact Or.inl hw
    · exact Or.inr (Or.inr hf)
  unfold Session.advance
  dsimp only
  split
  · split
    · rename_i hw
      refine ⟨⟨h.1, hk⟩, ?_⟩
      intro r hr n hn
      cases hr
      rcases hk n hn with hx | hx
      · rw [List.isEmpty_iff.1 hw] at hx; cases hx
      · simpa [result] using hx
    · exact ⟨⟨h.1, hk⟩, fun r hr => by cases hr⟩
  · exact ⟨⟨h.1, hk⟩, fun r hr => by cases hr⟩

/-- 題名: 渡された診断には、診断の対象にしたノードがすべて現れる

**No node is lost.** Whatever the analyzer answered, a delivered diagnosis has every node
that was to be diagnosed: the whole project, or the dependency closure of the named target
(`begin`).

変数:
* `b` — 診断の始まりで決まったもの
* `x` — やりとりを重ねて到達した状態
* `r` — 渡された結果 -/
theorem all_nodes_reported {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn)
    (h : Reachable b x) (r : Result) (hr : x.2 = .done r) :
    ∀ n ∈ b.nodes, n.name ∈ r.nodes.map (·.name) := by
  have key : Covers b x.1 ∧ ∀ r, x.2 = .done r → ∀ n ∈ b.nodes, n.name ∈ r.nodes.map (·.name) := by
    clear hr r
    induction h with
    | start =>
      have h0 : Covers b ({ base := b, state := { waiting := b.nodes } } : Session sha) :=
        ⟨rfl, fun n hn => Or.inl (List.mem_map.2 ⟨n, hn, rfl⟩)⟩
      unfold Session.start
      dsimp only
      split
      · exact advance_covers h0
      · exact ⟨h0, fun r hr => by cases hr⟩
    | next x answers _ ih =>
      unfold Session.next
      split
      · exact ⟨ih.1, fun r hr => by cases hr⟩
      · exact advance_covers ⟨ih.1.1, ih.1.2⟩
  exact key.2 r hr

end Flowtract.Assess
