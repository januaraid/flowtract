import Flowtract.Translate
import Std.Data.HashMap.Lemmas

/-!
# Flowtract.Assess.Attempt — the conversion of `translate`, for many targets of one project

"Within the range" is said of a target only when the conversion the product runs —
`Flowtract.Translate.run`, the function behind `flowtract translate` and the goals of
`flowtract verify` — delivers for it. A project has many targets, and `run` starts every time
by recognising the whole artifact, ordering the whole project and reading the schemas again.

`attempt` is `run` with these parts computed once (`Shared`). It decides nothing by itself:
**`attempt_eq` states that it is `Translate.run`**, for every input.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Content RawNode Reading ReadInput AdapterError TargetReport)
open Flowtract.Translate (M StepInput Static Progress Mentioned)

/-! ## Finding a node by its name -/

/-- 意味: ノードを名前で引く表。同じ名前が複数あれば、並びで最初のもの。 -/
def nodeMap (nodes : List RawNode) : Std.HashMap String RawNode :=
  nodes.foldr (fun n m => m.insert n.name n) ∅

/-- 題名: 名前で引く表の結果は、ノードの並びを先頭から探した結果と同じである -/
theorem nodeMap_get (nodes : List RawNode) (x : String) :
    (nodeMap nodes)[x]? = nodes.find? (·.name == x) := by
  induction nodes with
  | nil => simp [nodeMap]
  | cons n rest ih =>
    have h : nodeMap (n :: rest) = (nodeMap rest).insert n.name n := rfl
    rw [h, Std.HashMap.getElem?_insert, List.find?_cons, ih]
    cases h' : n.name == x <;> simp

/-! ## The judgement of the reading, with its parts given -/

section Judge
variable (look : String → Option RawNode) (order : Option (List String)) (probs : List AdapterError)

def depsOf (name : String) : List String := ((look name).map (·.declaredDeps)).getD []

def closureOk (e : Content) (target : String) (C : List String) : Bool :=
  decide C.Nodup && C.contains target &&
    C.all (fun n => e.names.contains n && (depsOf look n).all fun d =>
      (C.contains d && decide (C.idxOf d < C.idxOf n)) || e.external d) &&
    C.all (fun n => n == target || C.any fun m => (depsOf look m).contains n)

def closureCandidate (target : String) (S : List String) : List String :=
  let needed := S.reverse.foldl (fun acc n =>
    if n == target || acc.any (fun m => (depsOf look m).contains n) then acc ++ [n] else acc) []
  S.filter needed.contains

def targetClosure (e : Content) (target : String) : Option (List String) :=
  order.bind fun S =>
    if closureOk look e target (closureCandidate look target S) then some (closureCandidate look target S)
    else none

def closureSources (e : Content) (C : List String) : List String :=
  ((C.flatMap (depsOf look)).filter e.external).eraseDups

def closureUnsupported (C : List String) : List (String × String × String) :=
  C.flatMap fun name =>
    match look name with
    | some n => n.unsupported.map fun f => (name, f.1, f.2)
    | none => []

def closureMissing (C : List String) : List (String × String) :=
  C.flatMap fun name =>
    match look name with
    | some n => if Adapter.missingResultKind n.kind then [(name, Adapter.kindName n.kind)] else []
    | none => []

def judgeTarget (e : Content) (same : List String) (t : String) : Cli.Outcome × Option TargetReport :=
  match Adapter.resolveTarget e t with
  | .error err => (.input (.target err), none)
  | .ok x =>
    match targetClosure look order e x with
    | none =>
      (.input (.artifact ("target " ++ x ++ " is a declared source, not a node of the pipeline")), none)
    | some C =>
      match closureMissing look C with
      | m :: _ => (.input (.artifact (Adapter.missingResultMessage x m)), none)
      | [] =>
        match closureUnsupported look C with
        | [] =>
          (.delivered,
            some ⟨x, C, closureSources look e C, [], Adapter.outsideUnanalysed e C, C.filter same.contains⟩)
        | u :: us =>
          (.unsupported (.artifact (u :: us)),
            some ⟨x, C, closureSources look e C, u :: us, Adapter.outsideUnanalysed e C,
              C.filter same.contains⟩)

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
          | some t => judgeTarget look order r.extraction.content r.sameBranches t

end Judge

theorem judge_eq (inv : Cli.Invocation) (r : Reading) :
    judge (fun x => r.extraction.content.nodes.find? (·.name == x))
      (Adapter.dependencyOrder r.extraction.content) (Adapter.problems r.extraction.content) inv r =
      Adapter.judge inv r := rfl

/-! ## What is computed once -/

/-- What the attempts for all targets of a project have in common.

意味: プロジェクトのどの対象についても同じになる部分。成果物の読み取り、名前で引く表、依存の順、
読み取った内容の欠陥、ノードの定義の識別値、解析器の束の検査の結果、スキーマの宣言、記述子集合。 -/
structure Shared where
  reading : Except String Reading
  look : String → Option RawNode
  order : Option (List String)
  problems : List AdapterError
  digests : List String
  bundle : M Unit
  schemas : M (List Schema.Table × String)
  descriptors : Except String Proto.Descriptors

/-- 意味: 読み取った内容。読み取れなかったときは空。 -/
def contentOf (r : Except String Reading) : Content :=
  match r with
  | .ok r => r.extraction.content
  | .error _ => ⟨[], []⟩

/-- 意味: 共通の部分を、成果物の読み取り `reading` から計算する。 -/
def Shared.build (sha : ByteArray → String) (i : StepInput) (reading : Except String Reading) : Shared :=
  let e := contentOf reading
  let map := nodeMap e.nodes
  { reading
    look := fun x => map[x]?
    order := Adapter.dependencyOrder e
    problems := Adapter.problems e
    digests := e.nodes.map fun n => sha n.definition.canonical.toUTF8
    bundle := Translate.checkBundle sha i
    schemas := Translate.declaredSchemas sha i e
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
            let j := judge s.look s.order s.problems inv r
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

/-- `Translate.static` with the shared parts. -/
def static (s : Shared) (i : StepInput) : M Static := do
  let inv ← Translate.invocation i.read.options
  Translate.checkHandOver i inv
  let a := readAnswer s (readInputOf i)
  let (report, tr) ← (match a.outcome, a.report with
    | .delivered, some rep =>
      match rep.target with
      | some tr => .ok (rep, tr)
      | none => Translate.stopFailed "the reading delivered no target"
    | _, _ => .error (.refused a) : M (Adapter.ReadReport × TargetReport))
  let content := report.reading.extraction.content
  s.bundle
  let (declared, schemasDigest) ← s.schemas
  let sources ← Translate.sourcesOf declared tr.sources
  let nodes ← Translate.closureNodes content tr.closure
  Translate.checkKinds tr.name nodes
  let sqls ← Translate.nodeSqls nodes
  pure ⟨inv, report, tr, schemasDigest, sources, sqls⟩

/-- `Translate.graphOf` with the digests of the definitions given. -/
def graphOf (digests : List String) (content : Content) (mentioned : List Mentioned) : Dependency.Graph :=
  let refsOf (node : String) : String → List String := fun _ =>
    ((mentioned.find? fun x => x.node.name == node).map (·.names)).getD []
  { nodes := List.zipWith (fun n d => Adapter.RawNode.toNode (refsOf n.name) (fun _ => d) n)
      content.nodes digests
    sources := content.sources }

/-- `Translate.prepare` with the digests of the definitions given. -/
def prepare (digests : List String) (ds : Proto.Descriptors) (responses : List Translate.Response)
    (st : Static) : M (List Mentioned × Dependency.Graph) := do
  Translate.checkResponses (st.sqls.map (·.1)) responses
  let asked ← Translate.namesRequests ds st.sqls
  let mentioned ← Translate.roundA ds responses st.sqls asked
  let g := graphOf digests st.content mentioned
  if !Dependency.checkClosure g st.tr.name st.tr.closure then
    Translate.stopInput (Translate.closureDiagnosis g st.tr.closure)
  pure (mentioned, g)

/-- **The conversion of `translate` for one target of the project.** With the shared parts where
they were computed for the same choice of compile results, and `Translate.run` itself
otherwise.

意味: プロジェクトの対象 1 つについての、`translate` の変換。共通の部分を使い回すほかは、
`Translate.run` と同じ（`attempt_eq`）。 -/
def attempt (sha : ByteArray → String) (s : Shared) (wantInc wantFr : Bool) (i : StepInput) :
    M (Cli.Format × Bool × Translate.Translation) :=
  if sameWants (readInputOf i) wantInc wantFr then
    match static s i with
    | .error e => .error e
    | .ok st =>
      match s.descriptors with
      | .error e => Translate.stopFailed ("the descriptor set cannot be read: " ++ e)
      | .ok ds =>
        match prepare s.digests ds i.responses st with
        | .error e => .error e
        | .ok mg =>
          match mg.1.foldlM (Translate.roundBStep sha ds i.responses st.content.names st.sources mg.2)
              (⟨[], [], []⟩ : Progress) with
          | .error e => .error e
          | .ok progress => Translate.finish i st progress
  else Translate.run sha i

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
      have hl : (Shared.of sha i wantInc wantFr).look =
          fun x => r.extraction.content.nodes.find? (·.name == x) := by
        funext x
        show (nodeMap (contentOf _).nodes)[x]? = _
        rw [hc, nodeMap_get]
      have ho : (Shared.of sha i wantInc wantFr).order = Adapter.dependencyOrder r.extraction.content := by
        show Adapter.dependencyOrder (contentOf _) = _
        rw [hc]
      have hq : (Shared.of sha i wantInc wantFr).problems = Adapter.problems r.extraction.content := by
        show Adapter.problems (contentOf _) = _
        rw [hc]
      simp only [hw.1, hw.2, hrec, hr, hl, ho, hq, judge_eq]; rfl

/-- The parts of a hand-over that `Shared.of` reads are the same.

意味: 2 つの引き渡しで、成果物、スキーマの宣言、解析器の束、記述子集合が同じであること。対象、出力の
形式、コマンドライン、解析器の答えは違ってよい。 -/
structure SameProject (i j : StepInput) : Prop where
  artifacts : j.read.artifacts = i.read.artifacts
  schemas : j.schemas = i.schemas
  schemasSha256 : j.schemasSha256 = i.schemasSha256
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

theorem static_eq (sha : ByteArray → String) (i j : StepInput) (wantInc wantFr : Bool)
    (same : SameProject i j) (hw : sameWants (readInputOf j) wantInc wantFr = true) :
    static (Shared.of sha i wantInc wantFr) j = Translate.static sha j := by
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
  unfold static Translate.static Translate.targetReading
  simp only [hread, hb, hs]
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
* `wantInc`、`wantFr` — 増分・全件更新のコンパイル結果が指定されたか -/
theorem attempt_eq (sha : ByteArray → String) (i j : StepInput) (wantInc wantFr : Bool)
    (same : SameProject i j) :
    attempt sha (Shared.of sha i wantInc wantFr) wantInc wantFr j = Translate.run sha j := by
  unfold attempt
  split
  · rename_i hw
    rw [static_eq sha i j wantInc wantFr same hw]
    unfold Translate.run
    cases hst : Translate.static sha j with
    | error e => rfl
    | ok st =>
      have hd : (Shared.of sha i wantInc wantFr).descriptors =
          Proto.Descriptors.ofFileDescriptorSet j.descriptor := by
        show Proto.Descriptors.ofFileDescriptorSet i.descriptor = _
        rw [same.descriptor]
      have hg : (Shared.of sha i wantInc wantFr).digests =
          st.content.nodes.map fun n => sha n.definition.canonical.toUTF8 := by
        show (contentOf (Adapter.recognise i.read wantInc wantFr)).nodes.map _ = _
        have hread : readAnswer (Shared.of sha i wantInc wantFr) (readInputOf j) = j.reading :=
          readAnswer_eq sha i wantInc wantFr (readInputOf j) same.artifacts hw
        have hrep : j.reading.report = some st.report := by
          have h := hst
          unfold Translate.static at h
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
        rw [reading_content (sha := sha) (rep := st.report) (by rw [hread]; exact hrep)]
        rfl
      simp only [hd]
      cases Proto.Descriptors.ofFileDescriptorSet j.descriptor with
      | error e => rfl
      | ok ds =>
        have hp : prepare (Shared.of sha i wantInc wantFr).digests ds j.responses st =
            Translate.prepare sha ds j.responses st := by
          unfold prepare Translate.prepare
          simp only [hg, graphOf_eq]
        simp only [hp]
        rfl
  · rfl

end Flowtract.Assess
