import Flowtract.Spec
import Flowtract.Verify.Bridge
import Flowtract.Verify.LibShape
import Flowtract.Translate

/-!
# Flowtract.Verify.Run — one verification, assembled from what was established

`flowtract verify` decides with the definitions that exist already: `verify`, `mkReport`
and `Cli.verifyOutcome` over a set of trusted checkers (`Checkers`) and a request
(`Request`). This file defines, as one pure function, **how the checkers and the request
of a run are built** from

* the translation of this run (the success value of `Translate.step`),
* the requirement system and the evidence read from the compiled project
  (`Flowtract.Spec`), with the content identities of the constants they name,
* a table of **facts** that the verifier program established with the Lean kernel
  (`EvidenceFact`): for every theorem an item of evidence names — does it exist, is its
  type the concrete goal of **this run** (`Expected`), did the kernel accept it and
  everything it depends on again, which axioms does it depend on,
* the semantics digest of the project environment and the one of the tool, and the tool
  versions.

Nothing else decides. In particular:

* A proof counts only if the fact table says that the kernel accepted a theorem whose
  type is the goal generated in this run from the model of this run, and that it depends
  on no axiom outside `allowedAxioms`. A missing fact, a theorem that does not exist, a
  type that is another proposition (a proof made for another model, another statement or
  other assumptions) — none of them is ever "proved" (`established_accepted`,
  `unaccepted_not_established`).
* A question the checking program could not answer (`Check.failed`) is a failure of the
  tool: the outcome is `Outcome.failed` (exit code 5), never a result of a proposition.
* A requirement system without any proposition never ends with exit code 0
  (`no_proposition_not_established`).

What the fact table means is a trust boundary: that the program asked the kernel the
question the fact records, about the goal term this file names (`Expected`), in the
environment of the project. Under the hypothesis that the accepted facts are true, the
checkers are sound in the sense of the verification model (`checkers_sound`), and an
established verification means that every goal holds (`established_denotes`); by
`goal_post_iff` and `goal_success_iff` that is `postGoal` and `successGoal`.

The checkers contain a requirement library. The product builds it from the **shapes** of
the named constants (`libOf`: target, columns, declared tables; the propositional content
is not data). The report and the outcome do not depend on the propositional content
(`outcome_lib_irrelevant`), so the run of the product is the run with the real library.
-/

namespace Flowtract.Verify

open Flowtract.Sql Flowtract.Pipeline Flowtract.Translate

/-! ## The facts -/

/-- **The axioms a proof may depend on.** Any other axiom makes the audit fail.

意味: 証明が依存してよい公理の一覧（`propext`、`Classical.choice`、`Quot.sound`）。これ以外の公理に
依存する定理は、監査を通らない（省いた証明は、省いたことを表す公理に依存するので通らない）。 -/
def allowedAxioms : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The answer of the checking program to one question.

意味: 検査のプログラムが 1 つの問いに返す答え。「はい」「いいえ」「検査そのものが失敗した」（理由
つき）。3 つ目は命題の結果ではなく、ツールの処理の失敗である。 -/
inductive Check where
  | yes
  | no
  | failed (detail : String)
  deriving DecidableEq, Repr

/-- **A concrete goal, as a term to build.** The verifier builds the Lean term from it and
compares the type of a theorem with that term: `post s as` is
`Flowtract.Verify.postGoal model s [as…]`, `success s as` is
`Flowtract.Verify.successGoal model s [as…]`, `sat as` is
`Flowtract.Verify.satGoal model [as…]`, where `model` is the model of this run, `s` the
statement constant and `as` the assumption constants, in this order.

意味: 具体的な証明目標を、組み立てる項として表したもの。検査のプログラムはこれから Lean の項を作り、
定理の型と比べる。`post s as` は `postGoal model s [as…]`、`success s as` は
`successGoal model s [as…]`、`sat as` は `satGoal model [as…]`（`model` は今回の実行のモデル、`s` は
要件の文の定数、`as` は前提の定数。この順）。

例: `post Shop.amountsPositive []`。 -/
inductive GoalTerm where
  | post (statement : Lean.Name) (assumptions : List Lean.Name)
  | success (statement : Lean.Name) (assumptions : List Lean.Name)
  | sat (assumptions : List Lean.Name)
  deriving DecidableEq, Repr

/-- What the verifier established about one named theorem.

意味: 名前で挙げられた定理 1 つについて、検査のプログラムが確かめた事実。環境に在るか、内容の
識別値、型を比べた相手の目標（`goal`）、型がその目標と一致したか（定義の展開を除いて同じか）、
カーネルがその定理と依存する宣言をもう一度受理したか、依存する公理の一覧。

例: `Shop.Proofs.amountsPositive` は在り、型は `post Shop.amountsPositive []` と一致し、カーネルが
受理し、公理は `propext` だけ。 -/
structure TheoremFact where
  name : Lean.Name
  present : Bool
  digest : Digest
  goal : GoalTerm
  typeMatches : Check
  replayed : Check
  axioms : List Lean.Name
  deriving DecidableEq, Repr

/-- 意味: 定理についての事実が「目標 `t` の定理として受理された」を表しているか。定理が在り、型を
比べた相手が `t` で、型が一致し、カーネルが受理した。 -/
def TheoremFact.accepted (f : TheoremFact) (t : GoalTerm) : Bool :=
  f.present && f.goal == t && f.typeMatches == .yes && f.replayed == .yes

/-- 意味: 定理が、認められた公理（`allowedAxioms`）だけに依存しているか。 -/
def TheoremFact.clean (f : TheoremFact) : Bool := f.axioms.all allowedAxioms.contains

/-- 意味: 証拠 1 件が挙げた定理についての事実。証明の定理、明示された前提の充足可能性の定理、
（挙げていれば）使う前提の充足可能性の定理。 -/
structure EvidenceFact where
  proof : TheoremFact
  witness : TheoremFact
  usedWitness : Option TheoremFact := none
  deriving DecidableEq, Repr

/-- The goals the theorems of one item of evidence must have.

意味: 証拠 1 件が挙げた定理が持つべき型。証明の定理の目標、明示された前提の充足可能性の目標、
（挙げていれば）使う前提の充足可能性の目標。 -/
structure Expected where
  proof : GoalTerm
  witness : GoalTerm
  usedWitness : Option GoalTerm
  deriving DecidableEq, Repr

/-- 意味: 証拠が指す命題（識別子と種類が同じ、要件体系の最初の命題）。無ければ「なし」。 -/
def propositionOf (s : Spec.System) (e : Spec.Evidence) : Option Spec.Proposition :=
  s.propositions.find? fun p => p.id == e.proposition && p.kind == e.kind

/-- **The goals of this run for one item of evidence.** The proof must prove the goal of
the proposition under the assumptions the evidence says it uses; the witness must show
that the assumptions stated for the proposition (the common ones, then its own) can hold
together. No proposition: no goal, and nothing is asked.

意味: 証拠 1 件について、今回の実行の証明目標。証明の定理は、命題の文を、証拠が「使う」と述べた
前提のもとで述べた目標。充足可能性の定理は、その命題に明示された前提（共通の前提、続いて命題の
前提）についての目標。証拠が指す命題が要件体系に無ければ目標は無く、何も問わない。

例: 命題 `R-01.positive`（事後条件、文 `Shop.amountsPositive`、前提なし）の証拠なら、証明は
`post Shop.amountsPositive []`、充足可能性は `sat []`。 -/
def expected (s : Spec.System) (e : Spec.Evidence) : Option Expected :=
  (propositionOf s e).map fun p =>
    { proof := match p.kind with
        | .post => .post p.statement e.used
        | .success => .success p.statement e.used
      witness := .sat (s.commonAssumptions ++ p.assumptions)
      usedWitness := e.usedWitness.map fun _ => .sat e.used }

/-! ## The input of a run -/

/-- **Everything a verification is decided from.**

意味: 1 回の検証を判定するための入力のすべて。今回の変換の結果、呼び出しが指定した方言とエンジン、
プロジェクトから読んだ要件体系と証拠、名前で挙げられた定数の識別値と形、要件体系の識別値、証拠と
同じ順に並べた事実（問いが無かった証拠は「なし」）、プロジェクトの環境の意味論のダイジェスト、
ツールの意味論のダイジェスト、ツールの版、ソースの版の識別子（任意）。 -/
structure Input where
  translation : Translation
  dialect : String
  engine : String
  system : Spec.System
  evidence : List Spec.Evidence
  consts : List Spec.ConstInfo
  specDigest : Digest
  /-- One entry per item of evidence, in the same order; `none` where `expected` is `none`. -/
  facts : List (Option EvidenceFact)
  projectSemantics : Digest
  toolSemantics : Digest
  toolVersions : List (String × String)
  revision : Digest := ""

/-- **The model of a translation**: the target, the declared input tables, and every node
of the closure as a node that is replaced by the result of its query.

意味: 変換の結果から作る形式モデル。対象、宣言された外部入力テーブル、依存閉包の各ノード（その
クエリの結果で全件置換されるノード。ビューもテーブルと同じに扱う: 変換の信頼境界）。 -/
def modelOf (t : Translation) : Model :=
  { target := t.target
    inputs := t.sources
    nodes := t.nodes.map fun n => (n.name, NodeProgram.table n.query) }

/-- The reference of the schema premise of a declared input table: the name `schema:`
followed by the table name, and the SHA-256 of the declared schemas of this run.

意味: 宣言された外部入力テーブルのスキーマの前提を指す参照。名前は `schema:` にテーブル名を続けた
もの、識別値は今回の実行で読んだスキーマの宣言全体の SHA-256。

例: （`schema:flowtract-fixture.raw.orders`、`66f0…`）。 -/
def schemaRef (schemasSha256 : String) (t : Schema.Table) : String × Digest :=
  ("schema:" ++ t.table, schemasSha256)

namespace Input

/-- 意味: 今回の実行の形式モデル。 -/
def model (i : Input) : Model := modelOf i.translation

/-- 意味: スキーマの前提の参照を決める対応。 -/
def ref (i : Input) : Schema.Table → String × Digest := schemaRef i.translation.schemasSha256

/-- 意味: 今回の実行が全命題に置く前提（外部入力テーブルごとのスキーマの前提）の参照。 -/
def premises (i : Input) : AssumptionSet := i.model.inputs.map i.ref

/-- 意味: 検証が使う形の、要件体系の識別。 -/
def spec (i : Input) : SpecIdentity := i.system.identity i.consts i.specDigest i.premises

/-- 意味: 依存閉包の識別（ノード名と定義の識別値。依存の順）。 -/
def closure (i : Input) : List (String × Digest) :=
  i.translation.nodes.map fun n => (n.name, n.definitionDigest)

/-- The identification of the compiled artifacts: the files that were read, each with its
option and SHA-256.

意味: コンパイル済み成果物の識別。読んだファイルそれぞれの、オプション名と SHA-256 を並べた文字列。 -/
def artifactId (i : Input) : Digest :=
  "artifacts:" ++ String.intercalate "," (i.translation.artifacts.map fun a => a.1 ++ "=" ++ a.2.2)

/-- The identification of the configuration: framework, dialect, engine, the declared
schemas and the analyzer build.

意味: 実行設定の識別。枠組み、方言、エンジン、スキーマの宣言の SHA-256、解析器のモジュールと
記述子の SHA-256 を並べた文字列。 -/
def configId (i : Input) : Digest :=
  "framework=" ++ i.translation.framework ++ ";dialect=" ++ i.dialect ++ ";engine=" ++ i.engine ++
    ";schemas=" ++ i.translation.schemasSha256 ++ ";analyzer=" ++ i.translation.bundle.moduleSha256 ++
    ";descriptor=" ++ i.translation.bundle.descriptorSha256

/-- 意味: 実装の識別。意味論のダイジェストは、プロジェクトの環境から計算されたもの。 -/
def impl (i : Input) : ImplIdentity :=
  { implRevision := i.revision
    compiledArtifact := i.artifactId
    closure := i.closure
    configuration := i.configId
    semanticsDigest := i.projectSemantics
    toolVersions := i.toolVersions }

/-- 意味: 証拠が「使う」と述べた前提の、検証での並び。スキーマの前提、続いて挙げた前提。 -/
def usedRefs (i : Input) (e : Spec.Evidence) : AssumptionSet :=
  i.premises ++ e.used.map (Spec.refOf i.consts)

/-- 意味: 証拠が指す命題の、検証での識別（識別子と種類が同じ最初の命題）。 -/
def propOf (i : Input) (e : Spec.Evidence) : Option PropSpec :=
  i.spec.propositions.find? fun p => p.key == (e.proposition, e.kind)

end Input

/-! ## One item of evidence with what was established about it -/

/-- 意味: 証拠 1 件と、それについて決まること。証拠、対応する事実、今回の目標（項として）、検証での
証明目標と前提の並び。 -/
structure Entry where
  evidence : Spec.Evidence
  fact : Option EvidenceFact
  expected : Option Expected
  /-- The goal of the verification model for the proposition and the used assumptions. -/
  goal : Option Goal
  /-- The assumptions stated for the proposition. -/
  stated : Option AssumptionSet
  used : AssumptionSet

namespace Entry

/-- 意味: 証明の定理の内容の識別値（事実が無ければ空）。 -/
def proofDigest (en : Entry) : Digest := (en.fact.map (·.proof.digest)).getD ""

/-- 意味: 事実の表が「証明の定理は、今回の目標の定理としてカーネルに受理された」と述べているか。 -/
def proofAccepted (en : Entry) : Bool :=
  match en.fact, en.expected with
  | some f, some x => f.proof.accepted x.proof
  | _, _ => false

/-- 意味: 証明の定理が、認められた公理だけに依存しているか。 -/
def proofClean (en : Entry) : Bool :=
  match en.fact with
  | some f => f.proof.clean
  | none => false

/-- 意味: 事実の表が「前提の並び `as` が同時に成り立ちうることを示す、識別値 `d` の定理が、
カーネルに受理され、認められた公理だけに依存している」と述べているか。明示された前提についての定理と、
使う前提についての定理のどちらでもよい。 -/
def witnesses (en : Entry) (as : AssumptionSet) (d : Digest) : Bool :=
  match en.fact, en.expected with
  | some f, some x =>
    (en.stated == some as && f.witness.digest == d && f.witness.accepted x.witness &&
        f.witness.clean) ||
      (en.used == as &&
        match f.usedWitness, x.usedWitness with
        | some w, some t => w.digest == d && w.accepted t && w.clean
        | _, _ => false)
  | _, _ => false

end Entry

/-- 意味: 証拠と事実を、順に組にして、それぞれについて決まることを添えたもの。 -/
def entries (i : Input) : List Entry :=
  i.evidence.zipIdx.map fun (e, k) =>
    { evidence := e
      fact := (i.facts[k]?).join
      expected := expected i.system e
      goal := (i.propOf e).map fun p => genGoal i.spec i.impl.version p (i.usedRefs e)
      stated := (i.propOf e).map i.spec.statedFor
      used := i.usedRefs e }

/-- 意味: 証拠 1 件を、検証のモデルの証拠にしたもの。申告する証明目標は今回生成した目標、提出物は
証明（定理の内容の識別値と、使う前提）、充足可能性の証拠は定理の内容の識別値。 -/
def Entry.toEvidence (i : Input) (en : Entry) : ProofEvidence :=
  { key := (en.evidence.proposition, en.evidence.kind)
    binding := genBinding i.spec i.impl
    goal := en.goal.getD ⟨en.evidence.kind, i.translation.target, i.impl.version, "", en.used⟩
    artifact := .proof en.proofDigest en.used
    statedSat := match en.fact with
      | some f => .witness f.witness.digest
      | none => .none
    usedSat := match en.fact.bind (·.usedWitness) with
      | some w => .witness w.digest
      | none => .none }

/-- **The request of the run.**

意味: 今回の実行の、検証の依頼。対象は変換の対象、仕様は読んだ要件体系の識別、実装は今回の変換の
識別、依存閉包の順は変換の順、証拠は読んだ証拠すべて。 -/
def request (i : Input) : Request :=
  { target := i.translation.target
    spec := i.spec
    impl := i.impl
    closureOrder := i.translation.nodes.map (·.name)
    evidence := (entries i).map (Entry.toEvidence i) }

/-! ## The checkers of a run -/

/-- 意味: 変換の結果に書かれたノードの種別を、依存グラフの種別にする。`table` と `view` 以外は
「その他」（対応する種類として扱われない）。 -/
def kindOf (kind : String) : Dependency.NodeKind :=
  if kind = "table" then .table else if kind = "view" then .view else .other kind

/-- The dependency graph of the closure, from the translation: every node with the tables
its translated query reads, and the declared input tables as sources. (`Translate.step`
has already compared what each query reads with the dependency information of the
artifact.)

意味: 変換の結果から作る、依存閉包の依存グラフ。各ノードは、変換したクエリが読むテーブルを依存先に
持つ。宣言された外部入力テーブルがソース。（各クエリが読むテーブルと成果物の依存情報の照合は、
変換が済ませている。） -/
def graphOf (t : Translation) : Dependency.Graph :=
  { nodes := t.nodes.map fun n =>
      { name := n.name, kind := kindOf n.kind, aliases := [], declaredDeps := n.reads,
        sqlRefs := n.reads, sqlDigest := n.definitionDigest }
    sources := t.sources.map (·.table) }

/-- **The library the product computes with**: for every named constant its shape. The
propositional content is replaced by `True`; nothing the verification computes reads it
(`outcome_lib_irrelevant`).

意味: 製品が計算に使う要件ライブラリ。名前で挙げられた定数それぞれの「形」（要件の文なら対象と列、
前提なら宣言したテーブル）だけを持ち、命題としての中身は `True` で置き換えてある。検証の計算は
中身を読まない。 -/
def libOf (consts : List Spec.ConstInfo) : ReqLib :=
  { req := fun d =>
      if d = "" then none else
        consts.findSome? fun c =>
          match c.shape with
          | .statement target columns =>
            if c.digest = d then some ⟨target, columns, fun _ _ => True⟩ else none
          | _ => none
    assume := fun a =>
      if a.2 = "" then none else
        consts.findSome? fun c =>
          match c.shape with
          | .assumption tables absent =>
            if c.name.toString = a.1 ∧ c.digest = a.2 then some ⟨tables, absent, fun _ => True⟩
            else none
          | _ => none }

/-- **The checkers of a run**, for a library `L` of the project's statements and
assumptions (`libOf i.consts` in the product).

* `kernel g prf`: some item of evidence has the goal `g`, a proof theorem with the
  identity `prf`, and the fact table says the kernel accepted it for the goal of this run.
* `audit prf`: every theorem with the identity `prf` depends on allowed axioms only.
* `satWitness as d`: the fact table says the kernel accepted a theorem with the identity
  `d` showing that `as` can hold together, with allowed axioms only.
* No counterexample and no proof of contradiction is checked (never accepted).
* The node definitions are those of the model; the library is `L` with the schema
  premises; the catalog is the one of the declared input tables; the graph and the
  configuration are those of the translation, read under their identifications only.

意味: 今回の実行の検査器の一式。`kernel` は「目標 `g` と識別値 `prf` を持つ証拠があり、事実の表が
その証明の定理を今回の目標の定理として受理されたと述べている」、`audit` は「識別値 `prf` の定理は
どれも認められた公理だけに依存する」、`satWitness` は「前提の並び `as` についての識別値 `d` の定理が
受理され、認められた公理だけに依存する」。反例と前提の矛盾の証明は検査しない（受理しない）。ノードの
定義はモデルのもの、ライブラリは `L` にスキーマの前提を加えたもの、カタログは宣言された入力
テーブルのもの、依存グラフと実行設定は変換の結果のもの。 -/
def checkers (i : Input) (L : ReqLib) : Checkers :=
  { kernel := fun g prf => (entries i).any fun en =>
      en.goal == some g && en.proofDigest == prf && en.proofAccepted
    audit := fun prf => (entries i).any (fun en => en.proofDigest == prf) &&
      (entries i).all fun en => en.proofDigest != prf || en.proofClean
    counterexample := fun _ _ => false
    satWitness := fun as d => (entries i).any fun en => en.witnesses as d
    satRefutation := fun _ _ => false
    resolve := resolveOf i.closure i.model
    lib := withPremises L (schemaPremises i.ref i.model)
    registry := Registry.core
    catalog := fun _ => i.model.catalog
    graph := fun d => if d = i.artifactId then some (graphOf i.translation) else none
    /- Every write is atomic: the standard update statements replace a table as a whole.
    That the framework sends them is the outside premise `standardUpdate` of the report. -/
    config := fun d => if d = i.configId then some ⟨true, i.dialect, i.engine⟩ else none
    semantics := i.toolSemantics
    spec := fun d target =>
      if d = i.specDigest ∧ target = i.system.target then some i.spec else none }

/-! ## The outcome -/

/-- 意味: 事実の表の中の「検査そのものが失敗した」の理由（最初のもの）。無ければ「なし」。 -/
def checkFailure (i : Input) : Option String :=
  let ofCheck : Check → Option String := fun
    | .failed d => some d
    | _ => none
  let ofFact : TheoremFact → Option String := fun f =>
    (ofCheck f.typeMatches).orElse fun _ => ofCheck f.replayed
  i.facts.findSome? fun
    | none => none
    | some f =>
      ((ofFact f.proof).orElse fun _ => ofFact f.witness).orElse fun _ =>
        f.usedWitness.bind ofFact

/-- What must hold of the input before the checkers mean what the bridge theorems say:
the schema premises have pairwise different references, no named assumption has the
reference of a schema premise, and the digests of the closure resolve to the nodes of the
model.

意味: 検査器の答えが橋渡しの定理の言うとおりの意味を持つために、入力について成り立っていなければ
ならないこと。スキーマの前提の参照が互いに異なる、名前で挙げた前提の参照がスキーマの前提の参照と
重ならない、依存閉包の識別値がモデルのノードに解決される。 -/
def premisesOk (i : Input) : Bool :=
  decide i.premises.Nodup &&
    ((i.system.assumptions ++ i.evidence.flatMap (·.used)).all fun n =>
      !i.premises.contains (Spec.refOf i.consts n)) &&
    pipelineNodes (resolveOf i.closure i.model) i.closure == some i.model.nodes

/-- 意味: 報告を作る前に実行を終わらせる事情。検査そのものが失敗した（処理の失敗、終了コード 5）、
または入力が `premisesOk` を満たさない（入力が使えない、終了コード 3）。無ければ「なし」。 -/
def fault (i : Input) : Option Cli.Outcome :=
  match checkFailure i with
  | some d => some (.failed ("the proof check did not complete: " ++ d))
  | none =>
    if premisesOk i then none
    else some (.input (.artifact
      "the declared input tables, the named assumptions or the node definitions of the closure cannot be told apart by their identifications"))

/-- **The outcome of a verification**, for a library `L`.

意味: 検証の結果。検査そのものが失敗していれば処理の失敗、入力が使えなければ入力の誤り、そうで
なければ、検査器の一式と依頼から既存の定義（`Cli.verifyOutcome`、つまり `mkReport`）が決める報告。 -/
def outcomeWith (i : Input) (L : ReqLib) : Cli.Outcome :=
  match fault i with
  | some o => o
  | none => Cli.verifyOutcome (checkers i L) (request i)

/-- **The outcome of `flowtract verify`**: the outcome with the library of shapes.

意味: `flowtract verify` の結果。名前で挙げられた定数の形から作ったライブラリでの結果。 -/
def outcome (i : Input) : Cli.Outcome := outcomeWith i (libOf i.consts)

/-! ## The propositional content of the library is not read -/

theorem withPremises_shape (L L' : ReqLib) (ps : List ((String × Digest) × AssumptionDef))
    (h : L.shape = L'.shape) : (withPremises L ps).shape = (withPremises L' ps).shape := by
  have hreq : ∀ d, (L.req d).map ReqDef.shape = (L'.req d).map ReqDef.shape := fun d =>
    congrFun (congrArg ReqLib.req h) d
  have hass : ∀ a, (L.assume a).map AssumptionDef.shape = (L'.assume a).map AssumptionDef.shape :=
    fun a => congrFun (congrArg ReqLib.assume h) a
  unfold ReqLib.shape withPremises
  congr 1
  · exact funext hreq
  · funext a
    show Option.map AssumptionDef.shape (match ps.find? (·.1 == a) with
        | some p => some p.2
        | none => L.assume a) =
      Option.map AssumptionDef.shape (match ps.find? (·.1 == a) with
        | some p => some p.2
        | none => L'.assume a)
    cases ps.find? (·.1 == a) with
    | some p => rfl
    | none => exact hass a

/-- **The outcome does not depend on the propositional content of the library.** Two
libraries with the same shapes (targets, columns, declared tables) give the same outcome,
report included. So the run of the product, which computes with shapes only, is the run
with the library of the real definitions.

**検証の結果は、ライブラリの命題としての中身に依らない。** 形（対象、列、宣言したテーブル）が同じ
2 つのライブラリは、報告を含めて同じ結果を与える。したがって、形だけで計算する製品の実行は、実際の
定義のライブラリでの実行と同じである。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — ライブラリ。例: 形だけのライブラリ `libOf i.consts`
* `L'` — 形が同じ別のライブラリ。例: プロジェクトの実際の定義のライブラリ -/
theorem outcome_lib_irrelevant (i : Input) (L L' : ReqLib) (h : L.shape = L'.shape) :
    outcomeWith i L = outcomeWith i L' := by
  have key : ∀ M : ReqLib, Cli.verifyOutcome (checkers i M) (request i) =
      Cli.verifyOutcome ((checkers i M).withLib (checkers i M).lib.shape) (request i) :=
    fun M => (congrFun (Cli.verifyOutcome_libShape (checkers i M)) (request i)).symm
  unfold outcomeWith
  cases fault i with
  | some o => rfl
  | none =>
    simp only []
    rw [key L, key L']
    have : (checkers i L).withLib (checkers i L).lib.shape =
        (checkers i L').withLib (checkers i L').lib.shape := by
      simp only [checkers, Checkers.withLib]
      rw [withPremises_shape L L' _ h]
    rw [this]

/-! ## What exit code 0 rests on -/

theorem outcome_zero (i : Input) (L : ReqLib) (h : Cli.exitCode (outcomeWith i L) = 0) :
    verify (checkers i L) (request i) = true := by
  unfold outcomeWith at h
  cases hf : fault i with
  | none =>
    rw [hf] at h
    exact (Cli.exit_verify _ _).1 h
  | some o =>
    rw [hf] at h
    unfold fault at hf
    cases hc : checkFailure i with
    | some d =>
      rw [hc] at hf
      cases hf
      simp [Cli.exitCode, Cli.Outcome.exitClass, ExitClass.code] at h
    | none =>
      rw [hc] at hf
      by_cases hp : premisesOk i = true
      · simp [hp] at hf
      · simp only [hp] at hf
        cases hf
        simp [Cli.exitCode, Cli.Outcome.exitClass, ExitClass.code] at h

/-- **A proof the checkers accept is a theorem the fact table accepts.** If the kernel
checker and the audit of a run accept the identity `prf` for the goal `g`, then some item
of evidence has exactly this goal, and the fact table says of its proof theorem: it
exists, its type is the goal of this run, the kernel accepted it, and it depends on
allowed axioms only.

**検査器が受理する証明は、事実の表が受理する定理である。** 実行のカーネルの検査と監査が、目標 `g` に
ついて識別値 `prf` を受理するなら、ちょうどその目標を持つ証拠があり、事実の表はその証明の定理に
ついて「在り、型は今回の目標で、カーネルが受理し、認められた公理だけに依存する」と述べている。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — ライブラリ。例: `libOf i.consts`
* `g` — 検証のモデルの証明目標。例: 命題 `R-01.positive` の目標
* `prf` — 定理の内容の識別値。例: `sha256:1b…` -/
theorem kernel_accepted (i : Input) (L : ReqLib) (g : Goal) (prf : Digest)
    (hk : (checkers i L).kernel g prf = true) (ha : (checkers i L).audit prf = true) :
    ∃ en ∈ entries i, en.goal = some g ∧ en.proofAccepted = true ∧ en.proofClean = true := by
  simp only [checkers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hk ha
  obtain ⟨en, hen, ⟨hg, hd⟩, hacc⟩ := hk
  refine ⟨en, hen, hg, hacc, ?_⟩
  rcases ha.2 en hen with h | h
  · exact absurd hd h
  · exact h

/-- **Exit code 0 rests on accepted theorems only.** If a verification ends with exit code
0, then for every proposition of the requirement system there are assumptions `used`
among those stated for it such that

* some item of evidence has the goal of this proposition under `used`, and the fact table
  says of its proof theorem that it exists, that its type is the concrete goal of this
  run, that the kernel accepted it, and that it depends on allowed axioms only; and
* the fact table says the same of a theorem showing that the assumptions stated for the
  proposition can hold together.

**終了コード 0 は、受理された定理だけに基づく。** 検証が終了コード 0 で終わるなら、要件体系のどの
命題についても、その命題に明示された前提の中から選んだ前提 `used` があって、(1) その命題の `used` の
もとでの目標を持つ証拠があり、事実の表はその証明の定理について「在り、型は今回の実行の具体的な
目標で、カーネルが受理し、認められた公理だけに依存する」と述べており、(2) その命題に明示された前提が
同時に成り立ちうることを示す定理についても、事実の表は同じことを述べている。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — ライブラリ。例: `libOf i.consts`
* `p` — 要件体系の命題（検証での識別）。例: `R-01.positive` の事後条件
* `used` — 証明が使う前提。例: スキーマの前提だけ
* `d` — 充足可能性の定理の内容の識別値。例: `sha256:8e…` -/
theorem established_accepted (i : Input) (L : ReqLib)
    (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ used, (∀ a ∈ used, a ∈ i.spec.statedFor p) ∧
      (∃ en ∈ entries i, en.goal = some (genGoal i.spec i.impl.version p used) ∧
        en.proofAccepted = true ∧ en.proofClean = true) ∧
      ∃ d, ∃ en ∈ entries i, en.witnesses (i.spec.statedFor p) d = true := by
  intro p hp
  have hv := (verify_iff _ _).1 (outcome_zero i L h)
  obtain ⟨⟨e, _, _, hpr⟩, _⟩ := hv.obligations p hp
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observeWith_proved hpr
  refine ⟨used, withinStated_sub hw, kernel_accepted i L _ prf hk hau, d, ?_⟩
  simpa [checkers, List.any_eq_true, request] using hsat

/-- **Without an accepted theorem for its goal, a proposition prevents exit code 0.** If,
for some proposition, the fact table accepts no proof theorem for a goal of that
proposition — because no theorem was named, because it does not exist, because its type
is not the goal generated from the model of this run (a proof made for another model,
another statement or other assumptions), or because the kernel did not accept it — the
verification does not end with exit code 0.

**目標の定理が受理されていない命題があれば、終了コード 0 にはならない。** ある命題について、事実の
表が、その命題の目標の証明の定理を 1 つも受理していないなら（定理が挙げられていない、存在しない、
型が今回の実行のモデルから生成した目標でない ― 別のモデル、別の文、別の前提についての証明 ―、
カーネルが受理しなかった、のどれでも）、検証は終了コード 0 で終わらない。

変数:
* `i` — 検証の入力。例: SQL を変更した後の `mart.valid_orders` の検証の入力
* `L` — ライブラリ。例: `libOf i.consts`
* `p` — 要件体系の命題。例: `R-01.positive` の事後条件
* `en` — 証拠と事実の組。例: 変更前のモデルについての定理を挙げた証拠
* `used` — 証明が使う前提。例: スキーマの前提だけ -/
theorem unaccepted_not_established (i : Input) (L : ReqLib) (p : PropSpec)
    (hp : p ∈ i.spec.propositions)
    (hno : ∀ en ∈ entries i, ∀ used, en.goal = some (genGoal i.spec i.impl.version p used) →
      en.proofAccepted = false) :
    Cli.exitCode (outcomeWith i L) ≠ 0 := by
  intro h
  obtain ⟨used, _, ⟨en, hen, hg, hacc, _⟩, _⟩ := established_accepted i L h p hp
  rw [hno en hen used hg] at hacc
  cases hacc

/-- **A requirement system without a proposition never ends with exit code 0.**

**命題が 1 つも無い要件体系の検証は、終了コード 0 で終わらない。**

変数:
* `i` — 検証の入力。例: 条件を言葉で書いただけの要件体系の検証の入力
* `L` — ライブラリ。例: `libOf i.consts` -/
theorem no_proposition_not_established (i : Input) (L : ReqLib)
    (h : i.system.propositions = []) : Cli.exitCode (outcomeWith i L) ≠ 0 := by
  intro h0
  have hv := (verify_iff _ _).1 (outcome_zero i L h0)
  exact hv.nonempty (by simp [request, Input.spec, Spec.System.identity, h])

/-! ## What exit code 0 means, if the facts are true -/

/-- **If the accepted facts are true, the checkers of the run are sound.** Let `E` be an
elaboration with the node definitions, the library and the registry of the run. Suppose
that whenever the fact table accepts a proof theorem with allowed axioms for an item of
evidence, the goal of that item holds in `E`; and whenever it accepts a satisfiability
theorem for a list of assumptions, they are satisfiable in `E`. Then the checkers are
sound for `E` in the sense of the verification model.

The two suppositions are what the trust in the proof check amounts to; with
`goal_post_iff`, `goal_success_iff` and `sat_iff` they say: a theorem of type
`postGoal …` (`successGoal …`, `satGoal …`) that the kernel accepted is true.

**受理された事実が正しければ、実行の検査器の一式は健全である。** `E` を、実行のノードの定義・
ライブラリ・レジストリを持つ翻訳とする。事実の表が、ある証拠の証明の定理を認められた公理だけで
受理しているときは、その証拠の目標が `E` で成り立ち、ある前提の並びの充足可能性の定理を受理して
いるときは、その並びが `E` で充足可能である、と仮定する。このとき、検査器の一式は、検証のモデルの
意味で `E` に対して健全である。

2 つの仮定が、証明の検査への信頼の中身である。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義のライブラリ。例: `Shop.amountsPositive` の定義を持つライブラリ
* `E` — 信頼される翻訳。例: `i.model.elab ctx i.closure i.ref L`
* `en` — 証拠と事実の組。例: 証明 `Shop.Proofs.amountsPositive` を挙げた証拠
* `g` — その証拠の目標。例: 命題 `R-01.positive` の目標
* `as` — 前提の並び。例: スキーマの前提だけ
* `d` — 充足可能性の定理の内容の識別値。例: `sha256:8e…` -/
theorem checkers_sound (i : Input) (L : ReqLib) (E : Elab)
    (hres : E.resolve = resolveOf i.closure i.model)
    (hlib : E.lib = withPremises L (schemaPremises i.ref i.model))
    (hreg : E.env.reg = Registry.core)
    (hproof : ∀ en ∈ entries i, ∀ g, en.goal = some g → en.proofAccepted = true →
      en.proofClean = true → g.denote E)
    (hsat : ∀ en ∈ entries i, ∀ as d, en.witnesses as d = true → satDenote E as) :
    CheckersSound E (checkers i L) where
  kernel := fun g prf hk ha => by
    obtain ⟨en, hen, hg, hacc, hclean⟩ := kernel_accepted i L g prf hk ha
    exact hproof en hen g hg hacc hclean
  counterexample := fun _ _ h => by simp [checkers] at h
  satWitness := fun as d h => by
    simp only [checkers, List.any_eq_true] at h
    obtain ⟨en, hen, hw⟩ := h
    exact hsat en hen as d hw
  satRefutation := fun _ _ h => by simp [checkers] at h
  resolve := hres.symm
  lib := hlib.symm
  registry := hreg.symm

/-- **An established verification means that every goal holds, if the accepted facts are
true.** Under the suppositions of `checkers_sound`: if the verification ends with exit
code 0, then for every proposition of the requirement system the goal under the
assumptions stated for it holds in `E`, and those assumptions are satisfiable.

Read with `goal_post_iff` and `goal_success_iff` (for `E` the elaboration of the run in
an arbitrary execution context) the conclusion is `postGoal` or `successGoal` of the
model, the statement and the stated assumptions.

**受理された事実が正しければ、成立した検証は、すべての目標が成り立つことを意味する。**
`checkers_sound` の仮定のもとで、検証が終了コード 0 で終わるなら、要件体系のどの命題についても、
その命題に明示された前提のもとでの目標が `E` で成り立ち、その前提は充足可能である。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義のライブラリ。例: `Shop.amountsPositive` の定義を持つライブラリ
* `E` — 信頼される翻訳。例: `i.model.elab ctx i.closure i.ref L`
* `p` — 要件体系の命題。例: `R-01.positive` の事後条件 -/
theorem established_denotes (i : Input) (L : ReqLib) (E : Elab)
    (hc : CheckersSound E (checkers i L)) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ p ∈ i.spec.propositions,
      (genGoal i.spec i.impl.version p (i.spec.statedFor p)).denote E ∧
        satDenote E (i.spec.statedFor p) :=
  verify_semantic_sound E (checkers i L) hc (verify (checkers i L)) (verify_isSound _)
    (request i) (outcome_zero i L h)

/-! ## Checking one product (`flowtract check`) -/

/-- **The problems of a requirement draft**: the structural problems of the concrete form
(`Spec.System.problems`) and those of the abstract draft check (`Assist.draftProblems`),
as lines of text. A draft without any proposition has no problem unless something else is
wrong. `target` is the target named on the command line, if one was.

意味: 要件の下書きの問題の一覧（1 行ずつの文）。具体的な書き方の構造上の問題と、抽象的な下書きの
検査の問題。命題が 1 つも無い下書きは、ほかに問題が無ければ、問題なしである。`target` は、
コマンドラインで対象を指定したときの対象。 -/
def draftProblems (consts : List Spec.ConstInfo) (specDigest : Digest) (s : Spec.System)
    (target : Option String) : List String :=
  let c : Checkers :=
    { kernel := fun _ _ => false, audit := fun _ => false, counterexample := fun _ _ => false,
      satWitness := fun _ _ => false, satRefutation := fun _ _ => false, resolve := fun _ => none,
      lib := libOf consts, registry := Registry.core, catalog := fun _ _ => none,
      graph := fun _ => none, config := fun _ => none, semantics := "", spec := fun _ _ => none }
  (s.problems consts).map Spec.Problem.describe ++
    (Assist.draftProblems c (target.getD s.target) ⟨s.identity consts specDigest []⟩).map fun
      | .notWellFormed => "the requirement system is not well formed: a proposition key is repeated, or one assumption name has two contents"
      | .wrongTarget => "the requirement system is about " ++ s.target ++ ", not about the named target"
      | .assumptionUndefined a => "the assumption " ++ a.1 ++ " is not defined"
      | .statementUndefined k => "the statement of proposition " ++ k.1 ++ " is not defined for the target"

/-- 意味: 要件の下書きの検査（`flowtract check --artifact requirement`）の結果。問題の件数を伴う
「成果物を検査した」。 -/
def draftOutcome (consts : List Spec.ConstInfo) (specDigest : Digest) (s : Spec.System)
    (target : Option String) : Cli.Outcome :=
  .checked (draftProblems consts specDigest s target).length

/-- 意味: 証明の検査（`flowtract check --artifact proof`）の結果。検査そのものが失敗していれば処理の
失敗、入力が使えなければ入力の誤り、そうでなければ、証拠それぞれについての既存の診断
（`Assist.proofProblems`）と、構造上の問題の件数を伴う「成果物を検査した」。 -/
def proofOutcome (i : Input) : Cli.Outcome :=
  match fault i with
  | some o => o
  | none =>
    .checked ((Spec.evidenceProblems i.consts i.system i.evidence).length +
      ((request i).evidence.flatMap
        (Assist.proofProblems (checkers i (libOf i.consts)) (request i))).length)

end Flowtract.Verify
