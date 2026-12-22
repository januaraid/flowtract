import Flowtract.Translate
import Flowtract.Assess.Lookup
import Flowtract.Assess.Once

/-!
# Flowtract.Assess.Attempt — the conversion of `translate`, for many targets of one project

"Within the range" is said of a target only when the conversion the product runs —
`Flowtract.Translate.run`, the function behind `flowtract translate` and the goals of
`flowtract verify` — delivers for it. A project has many targets, and `run` starts every time
by recognising the whole artifact, ordering the whole project and reading the schemas again.

`attempt` is `run` with these parts computed once (`Shared`), and with every statement read and
converted once (`Flowtract.Assess.Once`). It decides nothing by itself:
**`attempt_eq` states that it is `Translate.run`**, for every input.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Content RawNode Reading ReadInput AdapterError TargetReport)
open Flowtract.Translate (M StepInput Fixed Mentioned ContractDecl)

/-! ## The nodes of a project, by tables -/

/-- What the searches in the content of a project need.

意味: プロジェクトの中を調べるための表。名前でノードを引く、ノードの名前か、外から与えられる入力の名前か、
読み取りの時点で対応範囲の外にある理由を持つノード（成果物の順）。 -/
structure Nodes where
  look : String → Option RawNode
  isNode : String → Bool
  external : String → Bool
  unsupported : List RawNode

/-- 意味: 読み取った内容の表。 -/
def Nodes.of (e : Content) : Nodes :=
  let map := Lookup.byName (·.name) e.nodes
  let names := Lookup.setOf e.names
  let sources := Lookup.setOf e.sources
  { look := fun x => map[x]?
    isNode := names.contains
    external := fun x => sources.contains x && !names.contains x
    unsupported := e.nodes.filter fun n => !n.unsupported.isEmpty }

theorem Nodes.of_look (e : Content) : (Nodes.of e).look = fun x => e.nodes.find? (·.name == x) :=
  funext fun x => Lookup.byName_get (fun n : RawNode => n.name) e.nodes x

theorem Nodes.of_isNode (e : Content) : (Nodes.of e).isNode = e.names.contains :=
  funext fun x => Lookup.setOf_contains e.names x

theorem Nodes.of_external (e : Content) : (Nodes.of e).external = e.external :=
  funext fun x => by
    show ((Lookup.setOf e.sources).contains x && !(Lookup.setOf e.names).contains x) = _
    rw [Lookup.setOf_contains, Lookup.setOf_contains]; rfl

/-! ## The judgement of the reading, with its parts given -/

section Judge
variable (t : Nodes) (order : Option (List String)) (probs : List AdapterError)

def depsOf (name : String) : List String := ((t.look name).map (·.declaredDeps)).getD []

/-- 意味: 対象の依存閉包（依存の順）。`Adapter.targetClosure` と同じもの（`targetClosure_eq`）。 -/
def targetClosure (target : String) : Option (List String) :=
  order.bind fun S =>
    let C := Lookup.closure (depsOf t) target S
    if Lookup.closureOk (depsOf t) t.isNode t.external target C then some C else none

def closureSources (C : List String) : List String :=
  ((C.flatMap (depsOf t)).filter t.external).eraseDups

def closureUnsupported (C : List String) : List (String × String × String) :=
  C.flatMap fun name =>
    match t.look name with
    | some n => n.unsupported.map fun f => (name, f.1, f.2)
    | none => []

def closureMissing (C : List String) : List (String × String) :=
  C.flatMap fun name =>
    match t.look name with
    | some n => if Adapter.missingResultKind n.kind then [(name, Adapter.kindName n.kind)] else []
    | none => []

def outsideUnanalysed (C : List String) : List (String × String × String) :=
  let inside := Lookup.setOf C
  (t.unsupported.filter fun n => !inside.contains n.name).flatMap fun n =>
    n.unsupported.map fun f => (n.name, f.1, f.2)

def judgeTarget (e : Content) (same : List String) (target : String) : Cli.Outcome × Option TargetReport :=
  match Adapter.resolveTarget e target with
  | .error err => (.input (.target err), none)
  | .ok x =>
    match targetClosure t order x with
    | none =>
      (.input (.artifact ("target " ++ x ++ " is a declared source, not a node of the pipeline")), none)
    | some C =>
      match closureMissing t C with
      | m :: _ => (.input (.artifact (Adapter.missingResultMessage x m)), none)
      | [] =>
        match closureUnsupported t C with
        | [] =>
          (.delivered,
            some ⟨x, C, closureSources t C, [], outsideUnanalysed t C, C.filter same.contains⟩)
        | u :: us =>
          (.unsupported (.artifact (u :: us)),
            some ⟨x, C, closureSources t C, u :: us, outsideUnanalysed t C, C.filter same.contains⟩)

def judge (inv : Cli.Invocation) (r : Reading) : Cli.Outcome × Option TargetReport :=
  match r.malformed with
  | m :: _ => (.input (.artifact m), none)
  | [] =>
    match Cli.combinationOutcome inv r.extraction.framework r.config with
    | some o => (o, none)
    | none =>
      match probs with
      | p :: _ => (.input (.artifact p.describe), none)
      | [] =>
        match r.unsupported with
        | u :: us => (.unsupported (.artifact (u :: us)), none)
        | [] =>
          match inv.get .target with
          | none => (.delivered, none)
          | some x => judgeTarget t order r.extraction.content r.sameBranches x

end Judge

theorem depsOf_eq (e : Content) : depsOf (Nodes.of e) = e.depsOf := by
  funext x
  unfold depsOf Content.depsOf
  rw [Nodes.of_look]

/-- 題名: 表で求めた依存閉包は、`read` の依存閉包と同じである -/
theorem targetClosure_eq (e : Content) (x : String) :
    targetClosure (Nodes.of e) (Adapter.dependencyOrder e) x = Adapter.targetClosure e x := by
  unfold targetClosure Adapter.targetClosure
  congr 1
  funext S
  have h : Lookup.closure (depsOf (Nodes.of e)) x S = Adapter.closureCandidate e x S := by
    rw [Lookup.closure_eq, depsOf_eq]; rfl
  dsimp only
  rw [h, Lookup.closureOk_eq, depsOf_eq, Nodes.of_isNode, Nodes.of_external]
  rfl

theorem closureSources_eq (e : Content) (C : List String) :
    closureSources (Nodes.of e) C = Adapter.closureSources e C := by
  unfold closureSources
  rw [depsOf_eq, Nodes.of_external]
  rfl

theorem outsideUnanalysed_eq (e : Content) (C : List String) :
    outsideUnanalysed (Nodes.of e) C = Adapter.outsideUnanalysed e C := by
  unfold outsideUnanalysed Adapter.outsideUnanalysed
  show ((e.nodes.filter fun n => !n.unsupported.isEmpty).filter _).flatMap _ = _
  generalize e.nodes = l
  induction l with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.filter_cons, Lookup.setOf_contains] at ih ⊢
    cases hu : n.unsupported with
    | nil => by_cases hc : C.contains n.name <;> simp_all
    | cons u us => by_cases hc : C.contains n.name <;> simp_all

theorem judge_eq (inv : Cli.Invocation) (r : Reading) :
    judge (Nodes.of r.extraction.content)
      (Adapter.dependencyOrder r.extraction.content) (Adapter.problems r.extraction.content) inv r =
      Adapter.judge inv r := by
  have ht : ∀ x, judgeTarget (Nodes.of r.extraction.content) (Adapter.dependencyOrder r.extraction.content)
      r.extraction.content r.sameBranches x = Adapter.judgeTarget r.extraction.content r.sameBranches x := by
    intro x
    unfold judgeTarget Adapter.judgeTarget closureMissing closureUnsupported
    simp only [targetClosure_eq, closureSources_eq, outsideUnanalysed_eq, Nodes.of_look]
    rfl
  unfold judge Adapter.judge
  simp only [ht]
  rfl

/-! ## What is computed once -/

/-- What the attempts for all targets of a project have in common.

意味: プロジェクトのどの対象についても同じになる部分。成果物の読み取り、ノードを調べる表、依存の順、
読み取った内容の欠陥、ノードの定義の識別値、解析器の束の検査の結果、スキーマの宣言、契約、記述子集合。 -/
structure Shared where
  reading : Except String Reading
  nodes : Nodes
  order : Option (List String)
  problems : List AdapterError
  digests : List String
  bundle : M Unit
  schemas : M (List Schema.Table × String)
  contracts : M (List ContractDecl)
  descriptors : Except String Proto.Descriptors

/-- 意味: 読み取った内容。読み取れなかったときは空。 -/
def contentOf (r : Except String Reading) : Content :=
  match r with
  | .ok r => r.extraction.content
  | .error _ => ⟨[], []⟩

/-- 意味: 共通の部分を、成果物の読み取り `reading` から計算する。 -/
def Shared.build (sha : ByteArray → String) (i : StepInput) (reading : Except String Reading) : Shared :=
  let e := contentOf reading
  { reading
    nodes := Nodes.of e
    order := Adapter.dependencyOrder e
    problems := Adapter.problems e
    digests := e.nodes.map fun n => sha n.definition.canonical.toUTF8
    bundle := Translate.checkBundle sha i
    schemas := Translate.declaredSchemas sha i e
    contracts := Translate.contractsOf sha i
    descriptors := Proto.Descriptors.ofFileDescriptorSet i.descriptor }

/-- 意味: 共通の部分を計算する。`wantInc`・`wantFr` は、増分・全件更新のコンパイル結果が指定されたか。 -/
def Shared.of (sha : ByteArray → String) (i : StepInput) (wantInc wantFr : Bool) : Shared :=
  Shared.build sha i (Adapter.recognise i.read wantInc wantFr)

/-! ## The attempt -/

/-- `Adapter.readAnswer` for an invocation of `read`, with the shared parts. -/
def readAnswer (s : Shared) (i : ReadInput) : Adapter.Answer :=
  match Cli.parse ⟨i.operation, i.options⟩ with
  | .error e => ⟨.usage e, none⟩
  | .ok inv =>
    if inv.operation ≠ .read then ⟨.usage (.unknownOperation i.operation), none⟩
    else if (Adapter.misapplied inv).isSome then
      ⟨.usage (.notApplicable ((Adapter.misapplied inv).getD .compiledIncremental)), none⟩
    else
      match inv.combination with
      | none => ⟨.usage (.missingOption .framework), none⟩
      | some k =>
        if k.supported = false then ⟨.unsupported (.combination k), none⟩
        else
          match s.reading with
          | .error msg => ⟨.input (.artifact msg), none⟩
          | .ok r =>
            let j := judge s.nodes s.order s.problems inv r
            ⟨j.1, some ⟨r, s.order, s.problems, (inv.get .target).isSome, j.2⟩⟩

/-- 意味: `read` への呼び出しが、増分・全件更新のコンパイル結果を、共通の部分を計算したときと同じ
ように指定しているか。 -/
def sameWants (i : ReadInput) (wantInc wantFr : Bool) : Bool :=
  match Cli.parse ⟨i.operation, i.options⟩ with
  | .error _ => true
  | .ok inv =>
    (inv.get .compiledIncremental).isSome == wantInc && (inv.get .compiledFullRefresh).isSome == wantFr

/-- The input of `read` that `Translate.StepInput.reading` hands over. -/
def readInputOf (i : StepInput) : ReadInput :=
  { operation := Cli.Operation.read.name, options := Translate.readOptions i.read.options
    artifacts := i.read.artifacts }

/-- `Translate.closureNodes` by the table of the nodes. -/
def closureNodes (t : Nodes) (closure : List String) : M (List RawNode) :=
  closure.mapM fun n =>
    match t.look n with
    | some node => .ok node
    | none => Translate.stopFailed ("node " ++ n ++ " of the closure is not in the reading")

theorem closureNodes_eq (e : Content) (C : List String) :
    closureNodes (Nodes.of e) C = Translate.closureNodes e C := by
  unfold closureNodes Translate.closureNodes
  rw [Nodes.of_look]
  rfl

/-- `Translate.fixed` with the shared parts. -/
def fixed (s : Shared) (i : StepInput) : M Fixed := do
  let inv ← Translate.invocation i.read.options
  Translate.checkHandOver i inv
  let a := readAnswer s (readInputOf i)
  let (report, tr) ← (match a.outcome, a.report with
    | .delivered, some rep =>
      match rep.target with
      | some tr => .ok (rep, tr)
      | none => Translate.stopFailed "the reading delivered no target"
    | _, _ => .error (.refused a) : M (Adapter.ReadReport × TargetReport))
  s.bundle
  let (declared, schemasDigest) ← s.schemas
  let cs ← s.contracts
  let external := tr.sources.filter fun n => Translate.isExternal cs n && !declared.any (·.table = n)
  let sources ← Translate.sourcesOf declared (tr.sources.filter (¬ external.contains ·))
  let nodes ← closureNodes s.nodes tr.closure
  Translate.checkKinds tr.name nodes
  let sqls ← Translate.nodeSqls nodes
  pure ⟨⟨inv, report, tr, schemasDigest, sources, sqls⟩, cs, external⟩

/-- `Translate.graphOf` with the digests of the definitions given. -/
def graphOf (digests : List String) (content : Content) (mentioned : List Mentioned) : Dependency.Graph :=
  let refsOf (node : String) : String → List String := fun _ =>
    ((mentioned.find? fun x => x.node.name == node).map (·.names)).getD []
  { nodes := List.zipWith (fun n d => Adapter.RawNode.toNode (refsOf n.name) (fun _ => d) n)
      content.nodes digests
    sources := content.sources }

/-- `Translate.prepared` with the digests of the definitions given. -/
def prepared (digests : List String) (ds : Proto.Descriptors) (responses : List Translate.Response)
    (f : Fixed) : M (List Mentioned × Dependency.Graph) := do
  Translate.checkResponses (f.static.sqls.map (·.1)) responses
  let asked ← Translate.namesRequests ds f.static.sqls
  let mentioned ← Translate.roundA ds responses f.static.sqls asked
  let content := { f.static.content with nodes := f.static.content.nodes.map (Translate.tablesOnly f.external) }
  let g := graphOf digests content mentioned
  if !Dependency.checkClosure g f.static.tr.name f.static.tr.closure then
    Translate.stopInput (Translate.closureDiagnosis g f.static.tr.closure)
  pure (mentioned, g)

/-- Every statement of the project, converted once in this run.

意味: プロジェクトの文を 1 回ずつ変換した結果。どの記述子集合と契約についてのものかの証明を伴う。 -/
structure Converted (s : Shared) where
  ds : Proto.Descriptors
  cs : List ContractDecl
  descriptors : s.descriptors = .ok ds
  contracts : s.contracts = .ok cs
  once : Std.HashMap String (Once ds cs)

/-- 意味: `nodes`（依存の順）の文を 1 回ずつ変換する。`tables` は入力テーブル、`replies` は、ノードの名前から解析器の答えを引くもの。 -/
def Converted.of (s : Shared) (tables : List Schema.Table) (replies : String → Option Translate.Reply) (nodes : List RawNode) : Option (Converted s) :=
  match hd : s.descriptors, hc : s.contracts with
  | .ok ds, .ok cs => some ⟨ds, cs, hd, hc,
      convertedOnce ds cs (tables.foldl (fun h t => h.insertIfNew t.table (Translate.layout t)) ∅) replies nodes⟩
  | _, _ => none

/-- **The conversion of `translate` for one target of the project.** With the shared parts where
they were computed for the same choice of compile results, and `Translate.run` itself
otherwise.

意味: プロジェクトの対象 1 つについての、`translate` の変換。共通の部分と、1 回だけ行った変換 `c` を使い回すほかは、
`Translate.run` と同じ（`attempt_eq`）。 -/
def attempt (sha : ByteArray → String) (s : Shared) (c : Option (Converted s)) (wantInc wantFr : Bool) (i : StepInput) :
    M (Cli.Format × Bool × Translate.Delivered) :=
  match c with
  | none => Translate.run sha i
  | some c =>
    if sameWants (readInputOf i) wantInc wantFr then
      match fixed s i with
      | .error e => .error e
      | .ok f =>
        match prepared s.digests c.ds i.responses f with
        | .error e => .error e
        | .ok mg =>
          match mg.1.foldlM (nodeStep sha (c.once[·]?) i.responses f mg.2)
              (⟨(Translate.treeDecls f.static.sources c.cs).tables, f.static.sources, [], [], []⟩ : Partial c.ds c.cs) with
          | .error e => .error e
          | .ok p =>
            match finished sha i f p with
            | .error e => .error e
            | .ok d => .ok (f.static.inv.format, (f.static.inv.get .out).isSome, d)
    else Translate.run sha i

theorem fixed_contracts {s : Shared} {i : StepInput} {f : Fixed} {cs : List ContractDecl} (hc : s.contracts = .ok cs) (h : fixed s i = .ok f) :
    f.contracts = cs := by
  unfold fixed at h
  simp only [bind, Except.bind, hc] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

/-! ## It is the conversion of `translate` -/

theorem graphOf_eq (sha : ByteArray → String) (content : Content) (mentioned : List Mentioned) :
    graphOf (content.nodes.map fun n => sha n.definition.canonical.toUTF8) content mentioned =
      Translate.graphOf sha content mentioned := by
  unfold graphOf Translate.graphOf
  simp only [List.zipWith_map_right, List.zipWith_self]
  rfl

theorem readAnswer_eq (sha : ByteArray → String) (i : StepInput) (wantInc wantFr : Bool) (ri : ReadInput)
    (ha : ri.artifacts = i.read.artifacts) (hw : sameWants ri wantInc wantFr = true) :
    readAnswer (Shared.of sha i wantInc wantFr) ri = Adapter.readAnswer ri := by
  unfold readAnswer Adapter.readAnswer
  unfold sameWants at hw
  cases hp : Cli.parse ⟨ri.operation, ri.options⟩ with
  | error e => rfl
  | ok inv =>
    rw [hp] at hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    have hrec : Adapter.recognise ri wantInc wantFr = (Shared.of sha i wantInc wantFr).reading := by
      unfold Shared.of Shared.build Adapter.recognise
      rw [ha]
    cases hr : (Shared.of sha i wantInc wantFr).reading with
    | error m => simp only [hw.1, hw.2, hrec, hr]; rfl
    | ok r =>
      have hc : contentOf (Adapter.recognise i.read wantInc wantFr) = r.extraction.content := by
        have : Adapter.recognise i.read wantInc wantFr = .ok r := hr
        rw [this]; rfl
      have hl : (Shared.of sha i wantInc wantFr).nodes = Nodes.of r.extraction.content := by
        show Nodes.of (contentOf _) = _
        rw [hc]
      have ho : (Shared.of sha i wantInc wantFr).order = Adapter.dependencyOrder r.extraction.content := by
        show Adapter.dependencyOrder (contentOf _) = _
        rw [hc]
      have hq : (Shared.of sha i wantInc wantFr).problems = Adapter.problems r.extraction.content := by
        show Adapter.problems (contentOf _) = _
        rw [hc]
      simp only [hw.1, hw.2, hrec, hr, hl, ho, hq, judge_eq]; rfl

/-- The parts of a hand-over that `Shared.of` reads are the same.

意味: 2 つの引き渡しで、成果物、スキーマの宣言、契約、解析器の束、記述子集合が同じであること。対象、出力の
形式、コマンドライン、解析器の答えは違ってよい。 -/
structure SameProject (i j : StepInput) : Prop where
  artifacts : j.read.artifacts = i.read.artifacts
  schemas : j.schemas = i.schemas
  schemasSha256 : j.schemasSha256 = i.schemasSha256
  contracts : j.contracts = i.contracts
  bundle : j.bundle = i.bundle
  descriptor : j.descriptor = i.descriptor

theorem reading_content {sha : ByteArray → String} {i : StepInput} {wantInc wantFr : Bool} {ri : ReadInput}
    {rep : Adapter.ReadReport} (h : (readAnswer (Shared.of sha i wantInc wantFr) ri).report = some rep) :
    contentOf (Adapter.recognise i.read wantInc wantFr) = rep.reading.extraction.content := by
  unfold readAnswer at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i r hr
       cases h
       have : Adapter.recognise i.read wantInc wantFr = .ok r := hr
       rw [this]; rfl)

theorem fixed_eq (sha : ByteArray → String) (i j : StepInput) (wantInc wantFr : Bool)
    (same : SameProject i j) (hw : sameWants (readInputOf j) wantInc wantFr = true) :
    fixed (Shared.of sha i wantInc wantFr) j = Translate.fixed sha j := by
  have hread : readAnswer (Shared.of sha i wantInc wantFr) (readInputOf j) = j.reading :=
    readAnswer_eq sha i wantInc wantFr (readInputOf j) same.artifacts hw
  have hcontent := fun rep => @reading_content sha i wantInc wantFr (readInputOf j) rep
  rw [hread] at hcontent
  have hb : (Shared.of sha i wantInc wantFr).bundle = Translate.checkBundle sha j := by
    show Translate.checkBundle sha i = _
    unfold Translate.checkBundle
    rw [same.bundle, same.descriptor]
  have hs : (Shared.of sha i wantInc wantFr).schemas =
      Translate.declaredSchemas sha j (contentOf (Adapter.recognise i.read wantInc wantFr)) := by
    show Translate.declaredSchemas sha i _ = _
    unfold Translate.declaredSchemas
    rw [same.schemas, same.schemasSha256]
  have hn : (Shared.of sha i wantInc wantFr).nodes =
      Nodes.of (contentOf (Adapter.recognise i.read wantInc wantFr)) := rfl
  have hc : (Shared.of sha i wantInc wantFr).contracts = Translate.contractsOf sha j := by
    show Translate.contractsOf sha i = _
    unfold Translate.contractsOf
    rw [same.contracts]
  unfold fixed Translate.fixed Translate.targetReading
  simp only [hread, hb, hs, hc, hn, closureNodes_eq]
  cases ho : j.reading.outcome <;> cases hr : j.reading.report <;> try rfl
  rename_i rep
  rw [hcontent rep hr]
  cases Translate.invocation j.read.options with
  | error e => rfl
  | ok inv =>
    simp only [bind, Except.bind]
    cases Translate.checkHandOver j inv with
    | error e => rfl
    | ok u => cases rep.target <;> rfl

/-- 題名: 診断が対象ごとに行う変換は、`translate` が行う変換そのものである

**`attempt` is `Translate.run`.** For every hand-over `j` about the same project as the one the
shared parts were computed from, whatever its target and command line.

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `i` — 共通の部分を計算した引き渡し。例: プロジェクト全体の診断の入力
* `j` — 対象 1 つについての引き渡し。例: `mart.valid_orders` を対象とするもの
* `c` — 1 回だけ行った変換（あれば）。例: 同じプロジェクトのほかの対象のためにも使うもの
* `wantInc`、`wantFr` — 増分・全件更新のコンパイル結果が指定されたか -/
theorem attempt_eq (sha : ByteArray → String) (i j : StepInput) (wantInc wantFr : Bool)
    (c : Option (Converted (Shared.of sha i wantInc wantFr))) (same : SameProject i j) :
    attempt sha (Shared.of sha i wantInc wantFr) c wantInc wantFr j = Translate.run sha j := by
  unfold attempt
  split
  · rfl
  rename_i c
  split
  · rename_i hw
    have hcs := @fixed_contracts (Shared.of sha i wantInc wantFr) j
    rw [fixed_eq sha i j wantInc wantFr same hw]
    unfold Translate.run
    cases hst : Translate.fixed sha j with
    | error e => rfl
    | ok f =>
      have hd : (Shared.of sha i wantInc wantFr).descriptors =
          Proto.Descriptors.ofFileDescriptorSet j.descriptor := by
        show Proto.Descriptors.ofFileDescriptorSet i.descriptor = _
        rw [same.descriptor]
      have hg : (Shared.of sha i wantInc wantFr).digests =
          (f.static.content.nodes.map (Translate.tablesOnly f.external)).map fun n => sha n.definition.canonical.toUTF8 := by
        show (contentOf (Adapter.recognise i.read wantInc wantFr)).nodes.map _ = _
        have hread : readAnswer (Shared.of sha i wantInc wantFr) (readInputOf j) = j.reading :=
          readAnswer_eq sha i wantInc wantFr (readInputOf j) same.artifacts hw
        have hrep : j.reading.report = some f.static.report := by
          have h := hst
          unfold Translate.fixed at h
          simp only [bind, Except.bind] at h
          split at h
          · cases h
          split at h
          · cases h
          split at h
          · cases h
          rename_i x hx
          unfold Translate.targetReading at hx
          split at hx
          · rename_i rep _ hrep
            split at hx
            · cases hx
              repeat' split at h
              all_goals first
                | (cases h; done)
                | (cases h; exact hrep)
            · cases hx
          · cases hx
        rw [reading_content (sha := sha) (rep := f.static.report) (by rw [hread]; exact hrep)]
        rw [List.map_map]
        rfl
      have hj : Proto.Descriptors.ofFileDescriptorSet j.descriptor = .ok c.ds := hd.symm.trans c.descriptors
      have hp : prepared (Shared.of sha i wantInc wantFr).digests c.ds j.responses f =
          Translate.prepared sha c.ds j.responses f := by
        have hq : ∀ m, graphOf (Shared.of sha i wantInc wantFr).digests
            { f.static.content with nodes := f.static.content.nodes.map (Translate.tablesOnly f.external) } m =
            Translate.graphOf sha
              { f.static.content with nodes := f.static.content.nodes.map (Translate.tablesOnly f.external) } m :=
          fun m => by rw [hg]; exact graphOf_eq sha _ m
        unfold prepared Translate.prepared
        simp only [hq]
      have hf : f.contracts = c.cs := hcs c.contracts ((fixed_eq sha i j wantInc wantFr same hw).trans hst)
      rw [hj]; dsimp only
      rw [hp]
      cases Translate.prepared sha c.ds j.responses f with
      | error e => rfl
      | ok mg =>
        dsimp only
        have hs := steps_eq sha (c.once[·]?) j.responses f hf mg.2 mg.1
          ⟨(Translate.treeDecls f.static.sources c.cs).tables, f.static.sources, [], [], []⟩
        have h0 : (⟨(Translate.treeDecls f.static.sources c.cs).tables, f.static.sources, [], [], []⟩ : Partial c.ds c.cs).plain =
            ⟨Translate.treeDecls f.static.sources f.contracts, f.static.sources, [], [], []⟩ := by
          rw [hf, ← declared_all]; rfl
        rw [h0] at hs
        rw [← hs]
        generalize mg.1.foldlM (nodeStep sha (c.once[·]?) j.responses f mg.2) _ = y
        cases y with
        | error e => rfl
        | ok p =>
          show (match finished sha j f p with | .error e => _ | .ok d => _) = (match Translate.finished sha j f p.plain with | .error e => _ | .ok d => _)
          rw [finished_eq sha j f hf p]
  · rfl

theorem attempt_of {sha : ByteArray → String} {i j : StepInput} {wantInc wantFr : Bool} {s : Shared} (hs : s = Shared.of sha i wantInc wantFr)
    (c : Option (Converted s)) (same : SameProject i j) : attempt sha s c wantInc wantFr j = Translate.run sha j := by
  subst hs; exact attempt_eq sha i j wantInc wantFr c same

end Flowtract.Assess
