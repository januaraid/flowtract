import Flowtract.Spec
import Flowtract.Verify.Bridge
import Flowtract.Verify.Certificate
import Flowtract.Verify.Refutation
import Flowtract.Verify.LibShape
import Flowtract.Translate.Delivered
import Flowtract.Verify.ReadNames
import Flowtract.Translate.Phases

/-!
# Flowtract.Verify.Run — one verification, assembled from what was established

`flowtract verify` decides with the definitions that exist already: `verify`, `mkReport`
and `Cli.verifyOutcome` over a set of trusted checkers (`Checkers`) and a request
(`Request`). This file defines, as one pure function, **how the checkers and the request
of a run are built** from

* the translation of this run (`Translate.Delivered`, the success value of the conversion step),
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

* Every requirement system with a proposition gets one more proposition, which the author
  cannot remove: **normal execution** (`Spec.System.runProposition`, goal
  `Flowtract.Verify.runGoal` under all the assumptions the system states). Exit code 0
  needs its proof like that of every other proposition.

What the fact table means is a trust boundary: that the program asked the kernel the
question the fact records, about the goal term this file names (`Expected`), in the
environment of the project. The question is about the **certified goal**
(`Flowtract.Verify.Certificate`): the goal for every model whose tree is the tree of the
model of this run, written as a literal of numbers, texts and lists
(`GoalTerm.Certified`). Under the hypothesis that the accepted facts are true, an
established verification means that every concrete goal holds (`established_goals`:
`postGoal` or `successGoal` of the model of this run, for every model, with or without
logical views) — the step from the certified goal to the goal of the model is a theorem
(`certPost_iff`), not a matter of trust in the term the program built for the model. In the terms of the
verification model: the checkers are sound (`checkers_sound`) and every goal holds as `Goal.denote`
(`established_denotes`), which by `goal_post_iff` and `goal_success_iff` is the same statement.

**The contracts of external calls** are definitions of the project's author: the constant the project names. The
program reads their data (`ContractDecl`); the goals refer to the constant itself. That the two agree, that no
callee has two contracts and that the closure is well typed under them is one more question to the kernel
(`Certificates.declared`, `certDeclared`).

**The declared schemas of the input tables** are a constant of the project, too. The goals state them as data the program read. That
what was read (`Input.declared`) is what the constant says is a question to the kernel (`Certificates.schemas`, `schemasTree`), and
that every input table of the model is the one declaration of that table in it is decided here (`declaredInputs`). So a wrong
reading adds no premise to a goal that is accepted.

**The translation of the input is the success value of `Translate.step`** (the program
runs `step` itself on the hand-over of this run and never reads a rendered translation).
What `step` refuses therefore never reaches this file. So that this does not rest on the
caller alone, `fault` repeats the last checks of `step` (`Delivered.Checked`) on the
translation it is given and ends with a failure of the tool when they do not pass
(`established_deliverable`). A node that updates its table is in the model with all its cases (`Program`). What exit code 0 then says about the resolved statements of the run is
`Flowtract.Verify.verified_run` (`Flowtract.Verify.EndToEnd`).

The checkers contain a requirement library. The product builds it from the **shapes** of
the named constants (`libOf`: target, columns, declared tables; the propositional content
is not data). The report and the outcome do not depend on the propositional content
(`outcome_lib_irrelevant`), so the run of the product is the run with the real library.
-/

namespace Flowtract.Verify

open Flowtract.Pipeline Flowtract.Translate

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

/-- **A concrete goal, as a term to build.** `post s as` stands for
`Flowtract.Verify.postGoal model all s [as…]`, `success s as` for
`Flowtract.Verify.successGoal model all s [as…]`, `run as` for
`Flowtract.Verify.runGoal model all [as…]` and `sat as` for
`Flowtract.Verify.satGoal model all [as…]`, where `model` is the model of this run, `all` the constant of the contracts the project names (`[]` if it names none), `s` the
statement constant and `as` the assumption constants, in this order. A theorem the
evidence names has to have this type. What the verifier asks the kernel is the
**certified** form (`GoalTerm.Certified`): with the tree `T` of the model of this run
written as a literal, whether the theorem, passed through `certPost_intro` (and its
siblings) together with a kernel-accepted proof of `Program.toTree M = T` for the model
term `M` the program built, is a proof of `certPost all T s [as…]` (`certSuccess`, `certRun`,
`certSat`).

意味: 具体的な証明目標を、組み立てる項として表したもの。`post s as` は `postGoal model all s [as…]`、
`success s as` は `successGoal model all s [as…]`、`run as` は `runGoal model all [as…]`、`sat as` は
`satGoal model all [as…]`（`model` は今回の実行のモデル、`all` はプロジェクトが指定する契約の定数で、無ければ `[]`、`s` は要件の文の定数、`as` は前提の定数。この順）。
証拠が挙げる定理は、この型を持たなければならない。検査のプログラムがカーネルに問うのは、木で述べた形
（`GoalTerm.Certified`）である: 今回の実行のモデルの木 `T` をリテラルとして書き、プログラムが組み立てた
モデルの項 `M` について `Program.toTree M = T` の証明をカーネルが受理したうえで、定理を
`certPost_intro`（など）に通した項が `certPost all T s [as…]`（`certSuccess`、`certRun`、`certSat`）の証明で
あるかどうか。

`postRefutes s as c` と `runRefutes as c` は、反例の証拠の定理が持つべき型である:
`Flowtract.Verify.postRefutes model all s [as…] c`、`Flowtract.Verify.runRefutes model all [as…] c`（`c` は反例の
データの定数）。カーネルに問うのは、モデルの木 `T` と、プログラムが `c` から読み取ったデータの木 `C` で
述べた形（`certPostRefutes all T s [as…] C`、`certRunRefutes all T [as…] C`。`GoalTerm.Refuted`）である。

例: `post Shop.amountsPositive []`。 -/
inductive GoalTerm where
  | post (statement : Lean.Name) (assumptions : List Lean.Name)
  | success (statement : Lean.Name) (assumptions : List Lean.Name)
  | run (assumptions : List Lean.Name)
  | sat (assumptions : List Lean.Name)
  | postRefutes (statement : Lean.Name) (assumptions : List Lean.Name) (data : Lean.Name)
  | runRefutes (assumptions : List Lean.Name) (data : Lean.Name)
  deriving DecidableEq, Repr

/-- What the verifier established about one named theorem.

意味: 名前で挙げられた定理 1 つについて、検査のプログラムが確かめた事実。環境に在るか、内容の
識別値、問いの相手の目標（`goal`）、カーネルが「その定理は、今回の実行のモデルの木で述べた目標
（`GoalTerm.Certified`）の証明になる」と答えたか（`typeMatches`。定理を `certPost_intro` などに通した
項をカーネルが型検査し、その型が木で述べた目標と、定義の展開を除いて同じであること）、カーネルが
その定理と依存する宣言をもう一度受理したか、依存する公理の一覧。

例: `Shop.Proofs.amountsPositive` は在り、型は `post Shop.amountsPositive []` と一致し、カーネルが
受理し、公理は `propext` だけ。 -/
structure TheoremFact where
  name : Lean.Name
  present : Bool
  digest : Digest
  goal : GoalTerm
  typeMatches : Check
  replayed : Check
  axioms : Option (List Lean.Name)
  deriving DecidableEq, Repr

/-- 意味: 定理についての事実が「目標 `t` の定理として受理された」を表しているか。定理が在り、型を
比べた相手が `t` で、型が一致し、カーネルが受理した。 -/
def TheoremFact.accepted (f : TheoremFact) (t : GoalTerm) : Bool :=
  f.present && f.goal == t && f.typeMatches == .yes && f.replayed == .yes

/-- 意味: 定理が、認められた公理（`allowedAxioms`）だけに依存しているか。 -/
def TheoremFact.clean (f : TheoremFact) : Bool := f.axioms.any (·.all allowedAxioms.contains)

/-- 意味: 定理が依存する公理のうち、認められていないもの。一覧が無ければ、空。 -/
def TheoremFact.barred (f : TheoremFact) : List Lean.Name := (f.axioms.getD []).filter fun a => !allowedAxioms.contains a

/-- 意味: 報告に書く、定理が依存する公理。一覧を作れなかったことは、公理が無いことと別に書く。 -/
def TheoremFact.axiomsShown (f : TheoremFact) : String :=
  match f.axioms with
  | none => "not listed"
  | some [] => "none"
  | some l => ", ".intercalate (l.map (·.toString)) ++ if f.clean then "" else " (NOT ALLOWED)"

/-- 意味: 証拠 1 件が挙げた定理についての事実。証明の定理、明示された前提の充足可能性の定理、
（挙げていれば）使う前提の充足可能性の定理。反例の証拠では、`proof` は反例の定理についての事実で、
`counterexample` は、検査のプログラムが反例のデータの定数から読み取った値（リテラルとして読めなければ
「なし」）である。反例の定理についての `typeMatches` が「はい」のとき、カーネルは、その定数の木が
読み取った値の木と等しいことも確かめている（`certPostRefutes_intro`）。`witnessRows` は、明示された前提の両立の定理が、入力テーブルの
行の有無について述べていて、カーネルがその形（`certShown`）の証明として受理したもの。述べていなければ `unstated`。報告にだけ使う。
`unread` は、反例のデータを読み取れなかったときの、読み取れなかった箇所と理由。報告にだけ使う。 -/
structure EvidenceFact where
  proof : TheoremFact
  witness : TheoremFact
  usedWitness : Option TheoremFact := none
  counterexample : Option Counterexample := none
  witnessRows : WitnessRows := .unstated
  unread : String := ""
  deriving DecidableEq

/-- The goals the theorems of one item of evidence must have.

意味: 証拠 1 件が挙げた定理が持つべき型。証明の定理の目標、明示された前提の充足可能性の目標、
（挙げていれば）使う前提の充足可能性の目標。 -/
structure Expected where
  proof : GoalTerm
  witness : GoalTerm
  usedWitness : Option GoalTerm
  deriving DecidableEq, Repr

/-- 意味: 証拠が指す命題（識別子と種類が同じ、検証の対象になる最初の命題。作成者の命題と、
Flowtract が加える正常実行の命題）。無ければ「なし」。 -/
def propositionOf (s : Spec.System) (e : Spec.Evidence) : Option Spec.Proposition :=
  s.allPropositions.find? fun p => p.id == e.proposition && p.kind == e.kind

/-- 意味: 命題が、正常実行の命題の形（識別子が `Spec.normalExecutionId` で、種類が成功の保証）か。 -/
def isRun (p : Spec.Proposition) : Bool :=
  p.id == Spec.normalExecutionId && p.kind == .success

/-- **The goals of this run for one item of evidence.** The proof must prove the goal of
the proposition under the assumptions the evidence says it uses (for the proposition of
normal execution: the goal of normal execution, `GoalTerm.run`); the witness must show
that the assumptions stated for the proposition (the common ones, then its own) can hold
together. No proposition: no goal, and nothing is asked.

意味: 証拠 1 件について、今回の実行の証明目標。証明の定理は、命題の文を、証拠が「使う」と述べた
前提のもとで述べた目標（正常実行の命題なら、正常実行の目標 `run`）。充足可能性の定理は、その命題に明示された前提（共通の前提、続いて命題の
前提）についての目標。証拠が指す命題が要件体系に無ければ目標は無く、何も問わない。

例: 命題 `R-01.positive`（事後条件、文 `Shop.amountsPositive`、前提なし）の証拠なら、証明は
`post Shop.amountsPositive []`、充足可能性は `sat []`。 -/
def expected (s : Spec.System) (e : Spec.Evidence) : Option Expected :=
  (propositionOf s e).map fun p =>
    match e.counterexample with
    | none =>
      { proof :=
          if isRun p then .run e.used
          else match p.kind with
            | .post => .post p.statement e.used
            | .success => .success p.statement e.used
        witness := .sat (s.commonAssumptions ++ p.assumptions)
        usedWitness := e.usedWitness.map fun _ => .sat e.used }
    | some c =>
      /- A counterexample: the theorem must state the refutation under every assumption
      stated for the proposition; for a success proposition (normal execution among them)
      a run that is not a success, for a postcondition a successful run that violates the
      statement. -/
      { proof :=
          match p.kind with
          | .post => .postRefutes p.statement (s.commonAssumptions ++ p.assumptions) c
          | .success => .runRefutes (s.commonAssumptions ++ p.assumptions) c
        witness := .sat (s.commonAssumptions ++ p.assumptions)
        usedWitness := none }

/-! ## The input of a run -/

/-- **What the kernel answered about the data of the run that the program wrote as
terms.** `model`: the kernel accepted a theorem `Program.toTree M = T` for the model term
`M` the program built and the tree literal `T` of the model of this run. `systems`,
`evidence`: the kernel found the tree of the project's constant of the requirement
systems (of the evidence) equal to the tree literal of the value the program read from
it.

意味: 実行のデータをプログラムが項として書いたものについて、カーネルが答えたこと。`model`:
プログラムが組み立てたモデルの項 `M` と、今回の実行のモデルの木のリテラル `T` について、定理
`Program.toTree M = T` をカーネルが受理したか。`systems`・`evidence`: プロジェクトの要件体系（証拠）の
定数の木が、プログラムがそこから読み取った値の木のリテラルと等しいと、カーネルが認めたか。`declared`: 木 `T` のモデルが読み取った契約が
プロジェクトの定数にある契約と同じで、契約の相手が互いに異なり、そのもとで閉包に型が付くこと（`certDeclared`）を、カーネルが受理したか。
`schemas`: プロジェクトが外部入力テーブルを宣言した定数の木が、そこから読み取った値の木のリテラルと等しいと、カーネルが認めたか。
「はい」でないものが 1 つでもあれば、検証は処理の失敗で終わる（`fault`）。 -/
structure Certificates where
  model : Check
  systems : Check
  evidence : Check
  declared : Check
  schemas : Check
  deriving DecidableEq, Repr

/-- 意味: プロジェクトに在る、生成された証明目標のモジュールを、今回の実行が生成するものと比べた結果。
`difference` は、最初に違う行（行の番号、プロジェクトの行、今回の行）。同じなら「なし」。 -/
structure GoalsOnDisk where
  module : String
  difference : Option (Nat × String × String)
  deriving DecidableEq, Repr

/-- **What helps to explain why a proof was not accepted, and decides nothing**
(`outcome_aids_irrelevant`, `proofOutcome_aids_irrelevant`): how the goals module of the
project compares with the one this run generates (`none`: the project has no such file), and,
for theorems the evidence names, which goal their type states (a theorem that is not here: its
type was not recognised as a goal). Read by program code from the project, never checked by the
kernel.

意味: 証明が受理されなかった理由を説明するための情報。判定には使わない。プロジェクトに在る証明目標の
モジュールと今回の実行が生成するものとの比較（ファイルが無ければ「なし」）と、証拠が挙げた定理の型が
述べている目標。ほかに、報告に添える題名。 -/
structure Aids where
  goals : Option GoalsOnDisk := none
  states : List (Lean.Name × GoalTerm) := []
  elsewhere : Nat := 0
  /-- 意味: 名前で挙げた定数の、作成者が説明文に書いた題名。報告が、定数の名前だけでなく題名を示すために使う。 -/
  titles : List (String × String) := []
  deriving DecidableEq, Repr

/-- **Everything a verification is decided from**, and `aids`, from which nothing is decided.

意味: 1 回の検証を判定するための入力のすべて。今回の変換の結果、呼び出しが指定した方言とエンジン、
プロジェクトから読んだ外部入力テーブルの宣言（`declared`）と、そのうち要件の文が名前を挙げるのに SQL が読まないもの（`unread`）と、要件体系と証拠、名前で挙げられた定数の識別値と形、要件体系の識別値、証拠と
同じ順に並べた事実（問いが無かった証拠は「なし」）、実行のデータの項についてのカーネルの答え
（`certificates`）、プロジェクトの環境の意味論のダイジェスト、ツールの意味論のダイジェスト、ツールの版、
ソースの版の識別子（任意）。 -/
structure Input where
  translation : Delivered
  dialect : String
  engine : String
  declared : List Schema.Table
  /-- Declared tables a statement of the requirement system looks up and no statement of the closure reads: inputs of the goals, too (`unreadOf`). -/
  unread : List Schema.Table := []
  system : Spec.System
  evidence : List Spec.Evidence
  consts : List Spec.ConstInfo
  specDigest : Digest
  /-- One entry per item of evidence, in the same order; `none` where `expected` is `none`. -/
  facts : List (Option EvidenceFact)
  certificates : Certificates
  projectSemantics : Digest
  toolSemantics : Digest
  toolVersions : List (String × String)
  revision : Digest := ""
  aids : Aids := {}

/-- **The model of a translation**: the target, the declared input tables, the contracts of the external calls
of the closure, the expected schemas of the tables that keep their content, and what every node runs in every case.

意味: 変換の結果から作る形式モデル。対象、宣言された外部入力テーブル、実行の前の状態に期待するスキーマ、閉包が呼ぶ相手の契約、依存閉包の
各ノードが、場合ごとに実行する処理。行を持ち越すテーブルに前までの実行が残した内容の名前は、そのテーブルの実行の前の状態と同じものを指す（`Delivered.tied`）。文ごとに内容の違いうる入力は、読み取りの名前ごとに 1 つの入力になる（`Delivered.goal`）。`unread` は、要件の文だけが名前を挙げる、宣言されたテーブルで、これも入力になる。だから、読み忘れた
テーブルに行がある場合も、目標と反例の対象に入る。 -/
def modelOf (t : Delivered) (unread : List Schema.Table := []) : Program :=
  { target := t.target
    inputs := t.goal.inputs ++ unread
    states := t.goal.states
    contracts := t.goal.goalContracts
    nodes := t.goal.stages
    among := t.among ++ t.goal.tied }

/-- The reference of the schema premise of a declared input table: the name `schema:`
followed by the table name, and the SHA-256 of the declared schemas of this run.

意味: 宣言された外部入力テーブルのスキーマの前提を指す参照。名前は `schema:` にテーブル名を続けた
もの、識別値は今回の実行で読んだスキーマの宣言全体の SHA-256。

例: （`schema:flowtract-fixture.raw.orders`、`66f0…`）。 -/
def schemaRef (schemasSha256 : String) (t : Schema.Table) : String × Digest :=
  ("schema:" ++ t.table, schemasSha256)

namespace Input

/-- 意味: 今回の実行の形式モデル。 -/
def model (i : Input) : Program := modelOf i.translation i.unread

/-- 意味: 依存閉包のノードの、プロジェクトの名前での定義。識別値が指すのは、これである。証明目標は、読み取りの名前を分けたもの（`model`）について述べる。 -/
def stages (i : Input) : GoogleSql.Core.Stages := i.translation.stages

/-- 意味: スキーマの前提の参照を決める対応。 -/
def ref (i : Input) : Schema.Table → String × Digest := schemaRef i.translation.constants.schemasSha256

/-- 意味: 今回の実行が全命題に置く前提の参照。外部入力テーブルごとのスキーマ、閉包が呼ぶ相手の契約、大きさを測る処理があれば
実行環境の容量。 -/
def premises (i : Input) : AssumptionSet := i.model.premiseRefs i.ref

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
schemas, the contracts of the project and the analyzer build.

意味: 実行設定の識別。枠組み、方言、エンジン、スキーマの宣言の SHA-256、契約の SHA-256（契約の定数が無ければ `none`）、解析器のモジュールと
記述子の SHA-256 を並べた文字列。 -/
def configId (i : Input) : Digest :=
  "framework=" ++ i.translation.framework ++ ";dialect=" ++ i.dialect ++ ";engine=" ++ i.engine ++
    ";schemas=" ++ i.translation.constants.schemasSha256 ++
    ";contracts=" ++ i.translation.constants.contractsSha256.getD "none" ++ ";analyzer=" ++ i.translation.bundle.moduleSha256 ++
    ";descriptor=" ++ i.translation.bundle.descriptorSha256

/-- 意味: 実装の識別。意味論のダイジェストは、プロジェクトの環境から計算されたもの。 -/
def impl (i : Input) : ImplIdentity :=
  { implRevision := i.revision
    compiledArtifact := i.artifactId
    closure := i.closure
    configuration := i.configId
    semanticsDigest := i.projectSemantics
    toolVersions := i.toolVersions }

/-- 意味: この実行の翻訳。識別値が何を意味するかを、モデルとプロジェクトの実際の定義で定める。 -/
def «elab» (i : Input) (L : Project) : Elab := i.model.elab (resolveOf i.closure i.stages) i.ref L

/-- 意味: 証拠が「使う」と述べた前提の、検証での並び。実行が自分で置く前提、続いて挙げた前提。 -/
def usedRefs (i : Input) (e : Spec.Evidence) : AssumptionSet :=
  i.premises ++ e.used.map (Spec.refOf i.consts)

/-- 意味: 証拠が指す命題の、検証での識別（識別子と種類が同じ最初の命題）。 -/
def propOf (i : Input) (e : Spec.Evidence) : Option PropSpec :=
  i.spec.propositions.find? fun p => p.key == (e.proposition, e.kind)

/-- 意味: 証拠の目標が置く前提の、検証での並び。証明の証拠なら、証拠が「使う」と述べた前提
（`usedRefs`）。反例の証拠なら、その命題に明示された前提のすべて（反例は、明示された前提をすべて満たす
入力でなければならない）。 -/
def goalRefs (i : Input) (e : Spec.Evidence) (p : PropSpec) : AssumptionSet :=
  if e.counterexample.isSome then i.spec.statedFor p else i.usedRefs e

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
  en.evidence.counterexample.isNone &&
    match en.fact, en.expected with
    | some f, some x => f.proof.accepted x.proof
    | _, _ => false

/-- **Whether the fact table says that the counterexample of the item was confirmed**: the
item is a counterexample, its data were read from the named constant, and the theorem it
names exists, was accepted by the kernel as a proof of the refutation of this run — for
the model of this run, the statement and every assumption stated for the proposition, and
the data that were read — and depends on allowed axioms only.

意味: 事実の表が「この証拠の反例は確認された」と述べているか。証拠が反例の証拠で、反例のデータを
名前の定数から読み取れ、挙げた定理が在り、今回の実行の反例の命題（今回の実行のモデル、命題の文と
その命題に明示された前提のすべて、読み取ったデータについての `postRefutes` または `runRefutes`）の証明
としてカーネルに受理され、認められた公理だけに依存している。 -/
def refutes (en : Entry) : Bool :=
  en.evidence.counterexample.isSome &&
    match en.fact, en.expected with
    | some f, some x => f.proof.accepted x.proof && f.proof.clean && f.counterexample.isSome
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
  en.evidence.counterexample.isNone &&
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
      goal := (i.propOf e).map fun p => genGoal i.spec i.impl.version p (i.goalRefs e p)
      stated := (i.propOf e).map i.spec.statedFor
      used := i.usedRefs e }

/-- 意味: 証拠 1 件を、検証のモデルの証拠にしたもの。申告する証明目標は今回生成した目標、提出物は
証明（定理の内容の識別値と、使う前提）、充足可能性の証拠は定理の内容の識別値。反例の証拠の提出物は
反例（反例の定理の内容の識別値）で、充足可能性の証拠は無い。 -/
def Entry.toEvidence (i : Input) (en : Entry) : ProofEvidence :=
  { key := (en.evidence.proposition, en.evidence.kind)
    binding := genBinding i.spec i.impl
    goal := en.goal.getD ⟨en.evidence.kind, i.translation.target, i.impl.version, "", en.used⟩
    artifact :=
      if en.evidence.counterexample.isSome then .counterexample en.proofDigest
      else .proof en.proofDigest en.used
    statedSat := match en.evidence.counterexample, en.fact with
      | none, some f => .witness f.witness.digest
      | _, _ => .none
    usedSat := match en.evidence.counterexample, en.fact.bind (·.usedWitness) with
      | none, some w => .witness w.digest
      | _, _ => .none }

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

/-- The output columns of a translated node, as the translation derived them from its resolved
statement.

意味: 変換したノードの、SQL の出力の列の名前と型を、出力の順に並べたもの。ノードが無ければ「なし」。 -/
def outputColumnsOf (t : Delivered) (node : String) : Option (List OutputColumn) :=
  (t.nodes.find? (·.name == node)).map fun n => n.columns.map fun c => ⟨c.1, c.2⟩

/-- **The library the product computes with**: for every named constant its shape. The
propositional content is replaced by `True`; nothing the verification computes reads it
(`outcome_lib_irrelevant`).

意味: 製品が計算に使う要件ライブラリ。名前で挙げられた定数それぞれの「形」（要件の文なら対象と列、
前提なら宣言したテーブル）だけを持ち、命題としての中身は `True` で置き換えてある。契約の中身も持たない。検証の計算は
中身を読まない。 -/
def libOf (consts : List Spec.ConstInfo) : Project :=
  { contracts := []
    schemas := []
    req := fun d =>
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
          | .assumption tables =>
            if c.name.toString = a.1 ∧ c.digest = a.2 then some ⟨.author, tables, .ifThere, fun _ _ => True⟩
            else none
          | _ => none }

/-- **The checkers of a run**, for a library `L` of the project's statements and
assumptions (`libOf i.consts` in the product).

* `kernel g prf`: some item of evidence has the goal `g`, a proof theorem with the
  identity `prf`, and the fact table says the kernel accepted it for the goal of this run.
* `audit prf`: every theorem with the identity `prf` depends on allowed axioms only.
* `satWitness as d`: the fact table says the kernel accepted a theorem with the identity
  `d` showing that `as` can hold together, with allowed axioms only.
* `counterexample g w`: some item of evidence is a counterexample with the goal `g` (the
  goal of its proposition under every assumption stated for it) and a theorem with the
  identity `w`, and the fact table says the counterexample was confirmed (`Entry.refutes`).
* No proof of contradiction is checked (never accepted).
* The node definitions are those of the model; the library is `L` with the premises the run states
  itself; the contracts are the data the translation read; the catalog is the one of the declared input tables; the graph and the
  configuration are those of the translation, read under their identifications only.

意味: 今回の実行の検査器の一式。`kernel` は「目標 `g` と識別値 `prf` を持つ証拠があり、事実の表が
その証明の定理を今回の目標の定理として受理されたと述べている」、`audit` は「識別値 `prf` の定理は
どれも認められた公理だけに依存する」、`satWitness` は「前提の並び `as` についての識別値 `d` の定理が
受理され、認められた公理だけに依存する」。`counterexample` は「目標 `g`（命題に明示された前提のすべての
もとでの目標）と識別値 `w` の定理を持つ反例の証拠があり、事実の表がその反例を確認されたと述べている
（`Entry.refutes`）」。前提の矛盾の証明は検査しない（受理しない）。ノードの
定義はモデルのもの、ライブラリは `L` に実行が自分で置く前提を加えたもの、契約は変換が読み取ったデータ、カタログは宣言された入力
テーブルのもの、依存グラフと実行設定は変換の結果のもの。 -/
def checkers (i : Input) (L : Project) : Checkers :=
  -- decided once, not at every question a check asks
  let items := entries i
  { kernel := fun g prf => items.any fun en =>
      en.goal == some g && en.proofDigest == prf && en.proofAccepted
    audit := fun prf => items.any (fun en => en.proofDigest == prf) &&
      items.all fun en => en.proofDigest != prf || en.proofClean
    counterexample := fun g w => items.any fun en =>
      en.goal == some g && en.proofDigest == w && en.refutes
    satWitness := fun as d => items.any fun en => en.witnesses as d
    satRefutation := fun _ _ => false
    resolve := resolveOf i.closure i.stages
    lib := withPremises L.toReqLib (i.model.premises i.ref L.contracts)
    contracts := i.translation.data.contracts
    catalog := fun _ => i.translation.data.tables
    graph := fun d => if d = i.artifactId then some i.translation.graph else none
    inputOf := inputOf i.translation.readings
    unread := i.unread.map (·.table)
    outputColumns := fun d t => if d = i.artifactId then outputColumnsOf i.translation t else none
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

/-! Two plans are compared by their trees. -/

mutual
/-- 意味: 2 つの木が同じかどうか。 -/
def Tree.same : Tree → Tree → Bool
  | .nat a, .nat b => a == b
  | .str a, .str b => a == b
  | .node a, .node b => Tree.sames a b
  | _, _ => false
def Tree.sames : List Tree → List Tree → Bool
  | [], [] => true
  | a :: as, b :: bs => Tree.same a b && Tree.sames as bs
  | _, _ => false
end

mutual
theorem Tree.beq_iff : ∀ a b : Tree, Tree.same a b = true ↔ a = b
  | .nat a, .nat b => by simp [Tree.same]
  | .str a, .str b => by simp [Tree.same]
  | .node a, .node b => by simp [Tree.same, Tree.beqs_iff a b]
  | .nat _, .str _ | .nat _, .node _ | .str _, .nat _ | .str _, .node _ | .node _, .nat _ | .node _, .str _ => by simp [Tree.same]
theorem Tree.beqs_iff : ∀ a b : List Tree, Tree.sames a b = true ↔ a = b
  | [], [] => by simp [Tree.sames]
  | [], _ :: _ | _ :: _, [] => by simp [Tree.sames]
  | a :: as, b :: bs => by simp [Tree.sames, Tree.beq_iff a b, Tree.beqs_iff as bs]
end

instance : DecidableEq Tree := fun a b => decidable_of_iff _ (Tree.beq_iff a b)
instance : DecidableEq GoogleSql.Core.Rel := fun a b => decidable_of_iff _ (relTree_inj a b)
instance : DecidableEq GoogleSql.Core.Stage := fun a b => decidable_of_iff _ (stageTree_inj a b)

/-- What must hold of the input before the checkers mean what the bridge theorems say:
the premises the run states itself have pairwise different references, no named assumption has the
reference of one of them, and the digests of the closure resolve to the nodes of the
model.

意味: 検査器の答えが橋渡しの定理の言うとおりの意味を持つために、入力について成り立っていなければ
ならないこと。実行が自分で置く前提の参照が互いに異なる、名前で挙げた前提の参照がそれらと重ならない、依存閉包の識別値がモデルのノードに解決される。 -/
def premisesOk (i : Input) : Bool :=
  decide i.premises.Nodup &&
    ((i.system.assumptions ++ i.evidence.flatMap (·.used)).all fun n =>
      !i.premises.contains (Spec.refOf i.consts n)) &&
    decide (pipelineNodes (resolveOf i.closure i.stages) i.closure = some i.stages)

/-- 意味: 変換が渡した外部入力テーブルの宣言が、プロジェクトの宣言どおりであること。どの入力テーブルについても、その名前の宣言が
プロジェクトにちょうど 1 つあり、列の名前・型・モード・パラメータ・照合順序と順序まで、それと同じである。期限は、同じ行について述べるほかの宣言の
ものを加えて比べる（`Translate.aged`）。変換と同じ規則である（`deliverable_of_step`）。

例: プロジェクトが `amount` を NULLABLE と宣言しているのに、変換が REQUIRED としていれば、満たさない。 -/
def declaredInputs (i : Input) : Bool :=
  i.translation.inputs.all fun t => decide ((i.declared.filter (·.table = t.table)).map (Translate.aged (Translate.agesOf i.declared)) = [t])

/-- 意味: `modelOf` の、SQL の読む入力だけのもの。要件の文だけが名前を挙げるテーブルは入らない。 -/
def readModel (t : Delivered) : Program := { modelOf t with inputs := t.goal.inputs }

/-- 意味: 要件体系の文が内容を引くテーブルの名前のうち、定義から読めたもの。 -/
def lookedNames (s : Spec.System) (consts : List Spec.ConstInfo) : List String :=
  s.statements.flatMap fun n => (Spec.lookup consts n).elim [] (·.tables)

/-- 意味: 変換 `t` の閉包が作るテーブルの名前。操作が自分の名前のほかに残すテーブルも入る。 -/
def madeNames (t : Delivered) : List String := t.nodes.flatMap fun n => n.name :: (n.source.others n.name).map (·.1)

/-- **The declared tables a requirement speaks about and the SQL forgot.** They become inputs of the goals, so that a requirement about them is judged, and a
counterexample shows rows of them.

意味: 宣言されたテーブルのうち、要件の文が名前 `names` で内容を引くのに、閉包のどの文も読まず、閉包が作りもしないもの。期限は、読まれる入力と同じく、同じ行に
ついて述べるほかの宣言のものを加える。

例: 「返金済みの注文は出力に無い」が `raw.refunds` を引き、SQL が結合を忘れているなら、`raw.refunds` の宣言。 -/
def unreadOf (t : Delivered) (declared : List Schema.Table) (names : List String) : List Schema.Table :=
  (declared.filter fun d => names.contains d.table && !(t.goal.inputs ++ t.goal.states).any (·.table == d.table) && !(madeNames t).contains d.table).map
    (Translate.aged (Translate.agesOf declared))

/-- Whether the translation of the input passes the checks the conversion makes of its own result
(`Delivered.Checked`: the closure is well typed with the written column types, the target is a node of the closure, a view as
the target has views only upstream, no callee has two contracts). The step guarantees it of what it delivers; it is
repeated here so that no decision of this file is made for a translation the step would have refused.

Its input tables have to be the declared ones, too (`declaredInputs`).

意味: 入力の変換が、変換の段が自分の結果について確かめること（`Delivered.Checked`）を満たし、その入力テーブルがプロジェクトの宣言どおりか。変換が断ったはずのものについては何も
判定しないように、ここでもう一度確かめる。目標の入力に加えたテーブルが、要件の文の引く、読まれないもののちょうど全部であることも確かめる。 -/
def deliverable (i : Input) : Bool :=
  decide i.translation.Checked && declaredInputs i && decide (i.unread = unreadOf i.translation i.declared (lookedNames i.system i.consts))

/-- 意味: 実行のデータの項についてのカーネルの答えのうち、「はい」でないものの説明（最初のもの）。
すべて「はい」なら「なし」。 -/
def certificateFailure (c : Certificates) : Option String :=
  let ofCheck : String → Check → Option String := fun what k =>
    match k with
    | .yes => none
    | .no => some ("the kernel did not confirm " ++ what)
    | .failed d => some ("the kernel could not be asked about " ++ what ++ ": " ++ d)
  ((((ofCheck "the term built for the model of this run" c.model).orElse fun _ =>
    ofCheck "the requirement systems as they were read from the project" c.systems).orElse fun _ =>
    ofCheck "the evidence as it was read from the project" c.evidence).orElse fun _ =>
    ofCheck "the contracts as they were read from the project, or the types of the queries under them" c.declared).orElse fun _ =>
    ofCheck "the schemas of the external input tables as they were read from the project" c.schemas

/-- 意味: 証明目標のデータベースが内容を定める名前。入力とその読み取り、実行の前の状態。 -/
def heldNames (i : Input) : List String := (i.model.inputs ++ i.model.states).map (·.table)

/-- 意味: パイプラインに与えられるテーブルの名前。どれかの文が読む入力とその読み取り、実行の前の状態。要件の文だけが引くテーブルは含めない。 -/
def givenNames (i : Input) : List String := (heldNames i).filter fun n => !(i.unread.map (·.table)).contains n

/-- 意味: 要件体系の文のうち、内容を引くテーブルの名前に誤りのあるものと、その誤り。定義から読めた名前について調べる。 -/
def lookedFaults (i : Input) : List (Lean.Name × NameFault) :=
  i.system.statements.flatMap fun n => ((Spec.lookup i.consts n).elim [] (·.tables)).filterMap fun t =>
    (lookedFault? i.translation.readings (heldNames i) (madeNames i.translation) i.translation.target t).map (n, ·)

/-- 意味: 要件体系の前提のうち、宣言するテーブルの名前に誤りのあるものと、その誤り。 -/
def nameFaults (i : Input) : List (Lean.Name × NameFault) :=
  i.system.assumptions.filterMap fun n => ((Spec.lookup i.consts n).bind fun c => match c.shape with
    | .assumption ts => (writtenFault? i.translation.readings i.translation.keptWritten ts) |>.or (declaredFault? i.translation.readings ts) |>.or (unreadFault? (givenNames i) ts)
    | _ => none).map (n, ·)

/-- **A moment nothing speaks about.** Of a statement that does not use the current time a goal knows no moment, so a condition on it would say nothing about the pipeline.

意味: 要件体系の文と前提のうち、時点が問題にならない文の時点を名指しするものと、その名前。定義から読めた名前について調べる。

例: スナップショットの名前だけを書き、差分を求める文の名前を書かなかった前提。 -/
def momentFaults (i : Input) : List (Lean.Name × NameFault) :=
  (i.system.statements ++ i.system.assumptions).flatMap fun n => (((Spec.lookup i.consts n).elim [] (·.moments)).filter fun m => !i.model.clocks.contains m).map
    fun m => (n, .untimed m i.model.clocks)

/-- 意味: 報告を作る前に実行を終わらせる事情。検査そのものが失敗した（処理の失敗、終了コード 5）、
実行のデータの項（モデル、読み取った要件体系・証拠・契約・入力テーブルの宣言）をカーネルが確かめなかった（処理の失敗、
終了コード 5）、入力の変換が `Translate.step` の渡すものでない（処理の失敗、終了コード 5。`step` の
成功した値を渡す限り起こらない）、作成者の要件か命題が正常実行のための識別子を使っている（入力が
使えない、終了コード 3）、要件の文を読み取れないか、仕様の述べる出力の列に問題がある（入力が使えない、終了コード 3。列が無い、名前が空、
名前の重複、文どうしの違い）、前提が、どの読み取りかの決まらない名前か、読み取りでない名前か、パイプラインに与えられないテーブルか、同じ実行のほかの要素が先に書いたかもしれない読み取りを宣言している（入力が使えない、終了コード 3）、要件の文が、入力でも
実行の前の状態でもない名前の内容を引いている（入力が使えない、終了コード 3）、文か前提が、時点の問題にならない文の時点を名指ししている（入力が使えない、終了コード 3）、または入力が `premisesOk` を満たさない（入力が使えない、終了コード 3）。
無ければ「なし」。 -/
def fault (i : Input) : Option Cli.Outcome :=
  match checkFailure i with
  | some d => some (.failed ("the proof check did not complete: " ++ d))
  | none =>
    match certificateFailure i.certificates with
    | some d => some (.failed ("the proof check did not complete: " ++ d))
    | none =>
      if !deliverable i then
        some (.failed "the translation handed to the verification is not one that the translation delivers")
      else if i.system.propositions.any (·.id == Spec.normalExecutionId) then
        some (.input (.artifact (Spec.Problem.describe .reservedProposition)))
      else if i.system.requirements.any (·.id == Spec.normalExecutionId) then
        some (.input (.artifact (Spec.Problem.describe .reservedRequirement)))
      else if (i.system.statementFaults i.consts).isEmpty = false then
        some (.input (.artifact ("; ".intercalate ((i.system.statementFaults i.consts).map Spec.Problem.describe))))
      else if (nameFaults i ++ lookedFaults i ++ momentFaults i).isEmpty = false then
        some (.input (.artifact ("; ".intercalate ((nameFaults i ++ lookedFaults i ++ momentFaults i).map fun x => x.1.toString ++ ": " ++ x.2.text))))
      else if premisesOk i then none
      else some (.input (.artifact
        "the declared input tables, the contracts, the named assumptions or the node definitions of the closure cannot be told apart by their identifications"))

/-- **What ends a run by the requirement system alone**: the branches of `fault` that look at nothing but the system and the shapes of the
constants it names. The verifier asks it after the first phase of the build, before the SQL is translated and the proofs are built.

意味: `fault` の事情のうち、要件体系と、それが挙げる定数の形だけで決まるもの。正常実行のための識別子の使用、読み取れない要件の文、
出力の列の問題。無ければ「なし」。 -/
def systemFault? (consts : List Spec.ConstInfo) (s : Spec.System) : Option Cli.Outcome :=
  if s.propositions.any (·.id == Spec.normalExecutionId) then some (.input (.artifact (Spec.Problem.describe .reservedProposition)))
  else if s.requirements.any (·.id == Spec.normalExecutionId) then some (.input (.artifact (Spec.Problem.describe .reservedRequirement)))
  else if (s.statementFaults consts).isEmpty = false then
    some (.input (.artifact ("; ".intercalate ((s.statementFaults consts).map Spec.Problem.describe))))
  else none

/-- 題名: 検査、証明書、渡される変換のどれにも問題が無ければ、要件体系だけで決まる終わり方は、判定（`fault`）の終わり方と同じである

**Asked early, the answer is the one of `fault`**, on the condition that what `fault` looks at first finds nothing: the checks, the certificates and
the translation. Where one of these gives another end, `fault` gives that one; in no case is there a report. About the steps before `fault` (the
second build, the refusal of a translation) the theorem says nothing: a run asked early no longer reaches them.

変数:
* `i` — 検証の入力
* `o` — 要件体系だけで決まった終わり方 -/
theorem fault_of_systemFault {i : Input} {o : Cli.Outcome} (h : systemFault? i.consts i.system = some o) :
    (checkFailure i = none → certificateFailure i.certificates = none → deliverable i = true → fault i = some o) ∧ fault i ≠ none := by
  have key : checkFailure i = none → certificateFailure i.certificates = none → deliverable i = true → fault i = some o := by
    intro h1 h2 h3
    unfold systemFault? at h
    unfold fault
    simp only [h1, h2, h3]
    split at h
    · rename_i a; simpa [a] using h
    · split at h
      · rename_i a b; simpa [a, b] using h
      · split at h
        · rename_i a b c; simpa [a, b, c] using h
        · cases h
  refine ⟨key, fun hn => ?_⟩
  by_cases h1 : checkFailure i = none
  · by_cases h2 : certificateFailure i.certificates = none
    · by_cases h3 : deliverable i = true
      · rw [key h1 h2 h3] at hn; cases hn
      · unfold fault at hn; simp [h1, h2, h3] at hn
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h2
      unfold fault at hn; simp [h1, hd] at hn
  · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h1
    unfold fault at hn; simp [hd] at hn

/-- 題名: 要件体系だけで決まる終わり方は、定数の形だけで決まる

変数:
* `c`、`c'` — 名前で挙げられた定数の一覧。例: 内容の識別値を求める前のものと、求めた後のもの
* `s` — 要件体系 -/
theorem systemFault_shapes {c c' : List Spec.ConstInfo} (s : Spec.System)
    (h : ∀ n, (Spec.lookup c n).map (·.shape) = (Spec.lookup c' n).map (·.shape)) : systemFault? c s = systemFault? c' s := by
  have hs : Spec.statedColumns c = Spec.statedColumns c' := by
    funext n; have := h n; unfold Spec.statedColumns
    cases h1 : Spec.lookup c n <;> cases h2 : Spec.lookup c' n <;> simp_all
  have hp : Spec.statementProblem c = Spec.statementProblem c' := by
    funext n; have := h n; unfold Spec.statementProblem
    cases h1 : Spec.lookup c n <;> cases h2 : Spec.lookup c' n <;> simp_all
  have hf : s.statementFaults c = s.statementFaults c' := by
    unfold Spec.System.statementFaults Spec.System.columnProblems Spec.System.outputColumns; rw [hs, hp]
  unfold systemFault?; rw [hf]

/-- **The outcome of a verification**, for a library `L`.

意味: 検証の結果。検査そのものが失敗していれば処理の失敗、入力が使えなければ入力の誤り、そうで
なければ、検査器の一式と依頼から既存の定義（`Cli.verifyOutcome`、つまり `mkReport`）が決める報告。 -/
def outcomeWith (i : Input) (L : Project) : Cli.Outcome :=
  match fault i with
  | some o => o
  | none => Cli.verifyOutcome (checkers i L) (request i)

/-- **The outcome of `flowtract verify`**: the outcome with the library of shapes.

意味: `flowtract verify` の結果。名前で挙げられた定数の形から作ったライブラリでの結果。 -/
def outcome (i : Input) : Cli.Outcome := outcomeWith i (libOf i.consts)

/-! ## Display data are not used -/

/-- 題名: 診断のための情報（プロジェクトの証明目標のモジュールとの比較、定理が述べる目標）は、検証の終わり方を変えない

変数:
* `i` — 検証の入力
* `a` — 診断のための情報 -/
theorem outcome_aids_irrelevant (i : Input) (a : Aids) : outcome { i with aids := a } = outcome i := rfl

/-- 題名: 要件体系から表示用の情報（題名、目的、条件の文、説明）を除いても、検証の終わり方（判定、報告の内容、終了コード）は変わらない

**No text for people changes the outcome of a verification.** The outcome — the verdicts,
the report data of `Cli.Outcome` and the exit code — is the same for a requirement system and
for the same system without its display data (titles, purposes, the words of conditions, the
descriptions: usage scenes, notes, what to confirm outside, ...), everything else of the
input being equal. (The text report the verifier prints shows the titles and the words of
conditions it read, `Render`; they are display, and no verdict or exit code is computed from
them.)

**要件体系に書いた人向けの文（題名、目的、条件の文、利用シーン・補足・外部で確認することなどの説明）は、
検証の結果を変えない。** ほかの入力が同じなら、これらをすべて取り除いた要件体系の結果と、判定のデータも
終了コードも同じである。

補足: 要件体系の内容の識別値（`Input.specDigest`）はこれらの文も含むので、書き換えた実行では別の
値になる。この定理は、その値も含めて、表示用の情報以外の入力が同じ場合を述べる。読み取りの段について:
検証器は説明を読まず（どの説明も空として読む）、題名・目的・条件の文は文字列リテラルのときだけ報告の
ために読み（それ以外は `Spec.notReadText`）、カーネルが確かめる木にはどれも入らない
（`Spec.systemTree_eq_iff`）。そのため、書き方（リテラル、共有した定数、計算した文）は、判定を変える
ことも、読み取りを失敗させることもない（`outcome_of_systemTree`）。

変数:
* `i` — 検証の入力。例: 題名を共有の定数で書いた要件体系の検証の入力 -/
theorem outcome_display_irrelevant (i : Input) :
    outcome { i with system := i.system.withoutDisplay } = outcome i := by
  have hp := i.system.withoutDisplay_propositions
  have hc : i.system.withoutDisplay.commonAssumptions = i.system.commonAssumptions := rfl
  have ht : i.system.withoutDisplay.target = i.system.target := rfl
  have ha : i.system.withoutDisplay.assumptions = i.system.assumptions := by
    simp only [Spec.System.assumptions, hp, hc]
  have hall : i.system.withoutDisplay.allPropositions = i.system.allPropositions := by
    simp only [Spec.System.allPropositions, Spec.System.runProposition, Spec.System.runAssumptions,
      hp, hc]
  have hpo : propositionOf i.system.withoutDisplay = propositionOf i.system := by
    funext e; simp only [propositionOf, hall]
  have hid : ∀ a b c, i.system.withoutDisplay.identity a b c = i.system.identity a b c :=
    fun a b c => i.system.withoutDisplay_identity a b c
  have hspec : Input.spec { i with system := i.system.withoutDisplay } = i.spec := hid _ _ _
  have hexp : expected i.system.withoutDisplay = expected i.system := by
    funext e; simp only [expected, hpo, hc]
  have hent : entries { i with system := i.system.withoutDisplay } = entries i := by
    simp only [entries, Input.propOf, Input.goalRefs, hspec, hexp]
    rfl
  have hreq : request { i with system := i.system.withoutDisplay } = request i := by
    simp only [request, hspec, hent]
    rfl
  have hchk : ∀ L, checkers { i with system := i.system.withoutDisplay } L = checkers i L := by
    intro L
    simp only [checkers, hspec, hent, ht]
    rfl
  have hfault : fault { i with system := i.system.withoutDisplay } = fault i := by
    have hr : i.system.withoutDisplay.requirements.any (·.id == Spec.normalExecutionId) =
        i.system.requirements.any (·.id == Spec.normalExecutionId) := by
      simp only [Spec.System.withoutDisplay, List.any_map]; rfl
    have hcp : i.system.withoutDisplay.statementFaults i.consts = i.system.statementFaults i.consts :=
      Spec.System.statementFaults_statements _ (by simp only [Spec.System.statements, hp])
    have hst : i.system.withoutDisplay.statements = i.system.statements := by simp only [Spec.System.statements, hp]
    have hl : lookedFaults { i with system := i.system.withoutDisplay } = lookedFaults i := by
      simp only [lookedFaults, hst]; rfl
    have hm : momentFaults { i with system := i.system.withoutDisplay } = momentFaults i := by
      simp only [momentFaults, hst, ha]; rfl
    have hd : deliverable { i with system := i.system.withoutDisplay } = deliverable i := by
      simp only [deliverable, lookedNames, hst]; rfl
    simp only [fault, hl, hm, hd, nameFaults, premisesOk, hp, ha, hr, hcp]
    rfl
  simp only [outcome, outcomeWith, hreq, hchk, hfault]

/-- 意味: 検証の終わり方から、形式命題の無い条件の一覧だけを空にしたもの。報告に至らなかった終わり方は、
そのままである。 -/
def withoutUnformalized : Cli.Outcome → Cli.Outcome
  | .verified r => .verified { r with unformalized := [] }
  | o => o

/-- 題名: 命題の無い条件をすべて除いた要件体系の検証の終わり方は、報告の「形式化されていない条件」の一覧を除いて、元の要件体系のものと同じである

**Conditions without a proposition change nothing in the outcome of a run but their own list.**
With every such condition taken out of the requirement system (and every requirement of which
nothing is left), everything else of the input being equal, the run ends in the same way: the same
verdicts, reasons, assumptions and exit code; only the list of the conditions not formalized is empty.

**命題の無い条件は、検証の終わり方を変えない。** ほかの入力が同じなら、命題の無い条件を書き加えても、直しても、
消しても、命題ごとの結果、理由、前提の区分、終了コードは同じで、変わるのは、形式化されていない条件の一覧だけである。

変数:
* `i` — 検証の入力。例: 5 つの条件のうち 1 つに命題が無い要件体系の検証の入力 -/
theorem outcome_formalized (i : Input) :
    outcome { i with system := i.system.formalized } = withoutUnformalized (outcome i) := by
  have hp := i.system.formalized_propositions
  have hc : i.system.formalized.commonAssumptions = i.system.commonAssumptions := rfl
  have ht : i.system.formalized.target = i.system.target := rfl
  have ha : i.system.formalized.assumptions = i.system.assumptions := by
    simp only [Spec.System.assumptions, hp, hc]
  have hall : i.system.formalized.allPropositions = i.system.allPropositions := by
    simp only [Spec.System.allPropositions, Spec.System.runProposition, Spec.System.runAssumptions,
      hp, hc]
  have hpo : propositionOf i.system.formalized = propositionOf i.system := by
    funext e; simp only [propositionOf, hall]
  have hspec : Input.spec { i with system := i.system.formalized } =
      { i.spec with unformalized := [] } := by
    show Spec.System.identity _ _ _ _ = { Spec.System.identity _ _ _ _ with unformalized := [] }
    simp only [Spec.System.identity, hall, hc, ht, i.system.formalized_unformalized]
    rfl
  have hexp : expected i.system.formalized = expected i.system := by
    funext e; simp only [expected, hpo, hc]
  have hent : entries { i with system := i.system.formalized } = entries i := by
    simp only [entries, Input.propOf, Input.goalRefs, hspec, hexp]
    rfl
  have hreq : request { i with system := i.system.formalized } =
      { request i with spec := { (request i).spec with unformalized := [] } } := by
    simp only [request, hspec, hent]
    rfl
  have hchk : ∀ L, checkers { i with system := i.system.formalized } L =
      { checkers i L with
        spec := fun d target =>
          if d = i.specDigest ∧ target = i.system.target then
            some { i.spec with unformalized := [] } else none } := by
    intro L
    simp only [checkers, hspec, hent, ht]
    rfl
  have hfault : fault { i with system := i.system.formalized } = fault i := by
    have hcp : i.system.formalized.statementFaults i.consts = i.system.statementFaults i.consts :=
      Spec.System.statementFaults_statements _ (by simp only [Spec.System.statements, hp])
    have hst : i.system.formalized.statements = i.system.statements := by simp only [Spec.System.statements, hp]
    have hl : lookedFaults { i with system := i.system.formalized } = lookedFaults i := by
      simp only [lookedFaults, hst]; rfl
    have hm : momentFaults { i with system := i.system.formalized } = momentFaults i := by
      simp only [momentFaults, hst, ha]; rfl
    have hd : deliverable { i with system := i.system.formalized } = deliverable i := by
      simp only [deliverable, lookedNames, hst]; rfl
    simp only [fault, hl, hm, hd, nameFaults, premisesOk, hp, ha, i.system.formalized_reserved, hcp]
    rfl
  have hno : ∀ o, fault i = some o → withoutUnformalized o = o := by
    intro o h
    unfold fault at h
    (repeat' split at h) <;> first | (cases h; rfl) | cases h
  simp only [outcome, outcomeWith, hfault]
  cases hf : fault i with
  | some o => exact (hno o hf).symm
  | none =>
    show Cli.verifyOutcome _ _ = withoutUnformalized (Cli.verifyOutcome _ _)
    rw [hreq, hchk]
    refine congrArg Cli.Outcome.verified (report_ignores_unformalized (checkers i (libOf i.consts)) (request i) [] _ ?_)
    by_cases h : i.spec.specDigest = i.specDigest ∧ i.translation.target = i.system.target
    · exact iff_of_true (ite_eq_left h) (ite_eq_left h)
    · exact iff_of_false (fun e => nomatch (ite_eq_right h).symm.trans e)
        (fun e => nomatch (ite_eq_right h).symm.trans e)

/-- **Two requirement systems that differ only in their display data give the same outcome.**

**表示用の情報（題名、目的、条件の文、説明）だけが異なる 2 つの要件体系は、ほかの入力が同じなら、
同じ検証の結果になる。**

変数:
* `s` — 要件体系。例: プロジェクトの定数が定める要件体系
* `s'` — 説明だけが異なる要件体系。例: 検証器が読み取った要件体系（説明は空、計算された題名は `Spec.notReadText`）
* `i` — 検証の入力（要件体系以外）。例: `mart.valid_orders` の検証の入力 -/
theorem outcome_same_without_display {s s' : Spec.System}
    (h : s.withoutDisplay = s'.withoutDisplay) (i : Input) :
    outcome { i with system := s } = outcome { i with system := s' } := by
  have hs := outcome_display_irrelevant { i with system := s }
  have hs' := outcome_display_irrelevant { i with system := s' }
  simp only at hs hs'
  rw [← hs, ← hs', h]

/-- 題名: カーネルが確かめる木が同じ 2 つの要件体系では、検証の終わり方は同じである

**What the kernel certifies about a requirement system fixes the outcome.** The kernel
checks that the tree of the project's constant is the tree of what was read
(`Spec.systemsTree`); display data are not in the tree. Whatever the titles, purposes, words of
conditions and descriptions of the constant are, and however they are written, the outcome is
the one of the system that was read.

**証明書で木が一致した要件体系は、表示用の情報がどう書かれていても、読み取った要件体系と同じ検証の結果になる。**

変数:
* `s` — プロジェクトの定数が定める要件体系。例: 題名と説明を定数で共有している要件体系
* `s'` — 検証器が読み取った要件体系。例: 説明が空で、題名が `Spec.notReadText` の、同じ要件体系
* `i` — 検証の入力（要件体系以外）。例: `mart.valid_orders` の検証の入力 -/
theorem outcome_of_systemTree {s s' : Spec.System} (h : Spec.systemTree s = Spec.systemTree s')
    (i : Input) : outcome { i with system := s } = outcome { i with system := s' } :=
  outcome_same_without_display ((Spec.systemTree_eq_iff s s').1 h) i

/-! ## The propositional content of the library is not read -/

theorem find_shape (a : String × Digest) : ∀ (ps ps' : List ((String × Digest) × Premise)),
    ps.map (fun p => (p.1, p.2.shape)) = ps'.map (fun p => (p.1, p.2.shape)) →
    (ps.find? (·.1 == a)).map (·.2.shape) = (ps'.find? (·.1 == a)).map (·.2.shape)
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | p :: ps, q :: ps', h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rw [List.find?_cons, List.find?_cons, h.1.1]
    split
    · simp [h.1.2]
    · exact find_shape a ps ps' h.2

theorem withPremises_shape (L L' : ReqLib) (ps ps' : List ((String × Digest) × Premise)) (h : L.shape = L'.shape)
    (hp : ps.map (fun p => (p.1, p.2.shape)) = ps'.map fun p => (p.1, p.2.shape)) :
    (withPremises L ps).shape = (withPremises L' ps').shape := by
  have hreq : ∀ d, (L.req d).map ReqDef.shape = (L'.req d).map ReqDef.shape := fun d =>
    congrFun (congrArg ReqLib.req h) d
  have hass : ∀ a, (L.assume a).map Premise.shape = (L'.assume a).map Premise.shape :=
    fun a => congrFun (congrArg ReqLib.assume h) a
  unfold ReqLib.shape withPremises
  congr 1
  · exact funext hreq
  · funext a
    have hf := find_shape a ps ps' hp
    dsimp only
    cases h1 : ps.find? (·.1 == a) <;> cases h2 : ps'.find? (·.1 == a) <;> simp_all

theorem premises_shape (m : Program) (ref : Schema.Table → String × Digest) (all all' : List GoogleSql.Core.Contract) :
    (m.premises ref all).map (fun p => (p.1, p.2.shape)) = (m.premises ref all').map fun p => (p.1, p.2.shape) := by
  simp only [Program.premises, List.map_append, List.map_map]
  rfl

/-- 題名: 形（対象・列・宣言したテーブル）が同じ 2 つのプロジェクトの定義は、契約の条項の中身も含めて何が違っても、同じ検証の結果を与える

**The outcome does not depend on the propositional content of the library, nor on the constant of contracts.** Two
libraries with the same shapes (targets, columns, declared tables) give the same outcome,
report included. What the contracts say enters through the questions to the kernel. So the run of the product, which computes with shapes only, is the run
with the library of the real definitions.

**検証の結果は、ライブラリの命題としての中身に依らない。** 形（対象、列、宣言したテーブル）が同じ
2 つのライブラリは、報告を含めて同じ結果を与える。したがって、形だけで計算する製品の実行は、実際の
定義のライブラリでの実行と同じである。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — ライブラリ。例: 形だけのライブラリ `libOf i.consts`
* `L'` — 形が同じ別のライブラリ。例: プロジェクトの実際の定義のライブラリ -/
theorem outcome_lib_irrelevant (i : Input) (L L' : Project) (h : L.toReqLib.shape = L'.toReqLib.shape) :
    outcomeWith i L = outcomeWith i L' := by
  have key : ∀ M : Project, Cli.verifyOutcome (checkers i M) (request i) =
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
      rw [withPremises_shape _ _ _ _ h (premises_shape i.model i.ref L.contracts L'.contracts)]
    rw [this]

/-! ## What exit code 0 rests on -/

/-- 題名: 報告の前に終わる検証は、終了コード 0 で終わらない

A run that ends before a report never ends with exit code 0.

変数:
* `i` — 検証の入力
* `o` — 報告の前に終わらせる結果。例: 処理の失敗 -/
theorem fault_exit (i : Input) (o : Cli.Outcome) (h : fault i = some o) : Cli.exitCode o ≠ 0 := by
  unfold fault at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; simp [Cli.exitCode, Cli.Outcome.exitClass, ExitClass.code])

/-- Without a fault, the translation of the input satisfies `Translate.Delivered.Checked`, the
identifications can be told apart, and the kernel confirmed the terms built for the data
of the run. -/
theorem fault_none (i : Input) (h : fault i = none) :
    deliverable i = true ∧ premisesOk i = true ∧ certificateFailure i.certificates = none := by
  unfold fault at h
  repeat' split at h
  all_goals try cases h
  rename_i hc hd _ _ _ _ hp
  exact ⟨by simpa using hd, hp, hc⟩

/-- 題名: 前提の宣言する名前に誤りがあれば、検証は判定に進まない

変数:
* `i` — 検証の入力。例: 2 つの文が読む `raw.orders` を、テーブル名だけで宣言した前提を持つもの -/
theorem fault_none_names (i : Input) (h : fault i = none) : nameFaults i = [] ∧ lookedFaults i = [] ∧ momentFaults i = [] := by
  unfold fault at h
  repeat' split at h
  all_goals try cases h
  rename_i hp _
  simpa [and_assoc] using hp

/-- 題名: 検証、証明目標の作成、証拠の検査のどれも、作成者の前提が、パイプラインに与えられないテーブルか、同じ実行の文が読むより先に書くか、書いたかもしれないと分かるテーブルについてのものなら、判定にも成果物にも進まない

**One judgement for `verify`, `instruct` and `check`**: each of them ends with what `fault` answers.

変数:
* `i` — 検証の入力
* `n` — 要件体系の前提。例: `Shop.uniqueOrders`
* `c`、`ts` — その前提について読み取った項目と、宣言する名前。例: `raw.orders@mart.sales` -/
theorem fault_none_given (i : Input) (h : fault i = none) {n : Lean.Name} (hn : n ∈ i.system.assumptions) {c : Spec.ConstInfo}
    (hc : Spec.lookup i.consts n = some c) {ts : List String} (hs : c.shape = .assumption ts) : ∀ t ∈ ts, t ∈ givenNames i ∧ ∀ w ∈ rowsBefore i.translation.readings i.translation.keptWritten t, w.untouched = true := by
  have h1 := List.filterMap_eq_nil_iff.1 (fault_none_names i h).1 n hn
  rw [hc] at h1
  simp only [Option.bind_some, hs, Option.map_eq_none_iff, Option.or_eq_none_iff] at h1
  exact fun t ht => ⟨unreadFault_none.1 h1.2 t ht, writtenFault_none.1 h1.1.1 t ht⟩

/-- 題名: 検証が判定に進むなら、要件の文が内容を引く名前のうち、定義から読めたものは、どれも、入力か、その読み取りか、SQL の読まない宣言されたテーブルか、実行の前の状態である

**A name that is read from a statement and stands for nothing ends the run.** What is read is program code: a name the program could not read is reported
(`Render.openNames`).

変数:
* `i` — 検証の入力
* `n` — 要件の文。例: `Shop.amountsAddUp`
* `c` — その文について読み取った項目
* `t` — 文が内容を引く名前。例: `raw.orders@mart.sales` -/
theorem fault_none_looked (i : Input) (h : fault i = none) {n : Lean.Name} (hn : n ∈ i.system.statements) {c : Spec.ConstInfo}
    (hc : Spec.lookup i.consts n = some c) {t : String} (ht : t ∈ c.tables) : t ∈ heldNames i := by
  have h1 := List.flatMap_eq_nil_iff.1 (fault_none_names i h).2.1 n hn
  rw [hc] at h1
  exact lookedFault_none.1 (Option.map_eq_none_iff.1 (List.filterMap_eq_nil_iff.1 h1 t ht))

/-- 題名: 検証が判定に進むなら、要件の文と前提が時点を名指しする文は、どれも、現在の日付か時刻を求める文か、対象を作る文である

**Every moment that is named is one the premise on the moments of the run speaks about.** What is read is program code (`Render.namesMoment`).

変数:
* `i` — 検証の入力
* `n` — 要件の文か前提。例: `Shop.historyBeforeRun`
* `c` — それについて読み取った項目
* `m` — 時点を名指しする文の名前 -/
theorem fault_none_timed (i : Input) (h : fault i = none) {n : Lean.Name} (hn : n ∈ i.system.statements ++ i.system.assumptions) {c : Spec.ConstInfo}
    (hc : Spec.lookup i.consts n = some c) {m : String} (hm : m ∈ c.moments) : m ∈ i.model.clocks := by
  have h1 := List.flatMap_eq_nil_iff.1 (fault_none_names i h).2.2 n hn
  rw [hc, List.map_eq_nil_iff] at h1
  simpa using List.filter_eq_nil_iff.1 h1 m hm

/-- 題名: 要件の文が名前を挙げる、宣言されたテーブルは、SQL のどの文も読まなくても、証明目標の入力である

**A table the SQL forgot is an input of the goals.** So a requirement about it is judged, its declared columns can be used in a proof, and a counterexample lists its
rows (`Counterexample.Checks`). The tables the pipeline makes are no inputs.

変数:
* `i` — 検証の入力
* `hu` — 目標の入力に加えたテーブルが、`unreadOf` の決めるとおりであること。判定に進む検証では、いつも成り立つ（`deliverable`）
* `d` — テーブルの宣言。例: `raw.refunds` のもの -/
theorem declared_held (i : Input) (hu : i.unread = unreadOf i.translation i.declared (lookedNames i.system i.consts)) {d : Schema.Table} (hd : d ∈ i.declared)
    (hn : d.table ∈ lookedNames i.system i.consts) (hm : d.table ∉ madeNames i.translation) : d.table ∈ heldNames i := by
  have key : (i.translation.goal.inputs ++ i.translation.goal.states).any (·.table == d.table) = true ∨ d.table ∈ i.unread.map (·.table) := by
    cases h : (i.translation.goal.inputs ++ i.translation.goal.states).any (·.table == d.table) with
    | true => exact .inl rfl
    | false =>
      refine .inr (hu ▸ List.mem_map.2 ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hd, ?_⟩), (Translate.aged_same _ d).1⟩)
      simp only [h, Bool.not_false, Bool.and_true, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true']
      exact ⟨hn, by simpa using hm⟩
  simp only [heldNames, Input.model, modelOf, List.map_append, List.mem_append]
  rcases key with h | h
  · obtain ⟨t, ht, e⟩ := List.any_eq_true.1 h
    have e : t.table = d.table := beq_iff_eq.1 e
    rcases List.mem_append.1 ht with h | h
    · exact .inl (.inl (e ▸ List.mem_map_of_mem h))
    · exact .inr (e ▸ List.mem_map_of_mem h)
  · exact .inl (.inr h)

/-- 題名: 仕様の述べる出力の列に問題があれば、検証は判定に進まない

Without a fault, the stated output columns have no problem: every statement states the same
columns, at least one, each with a name, no name twice (`Spec.problems_nil_columns`).

変数:
* `i` — 検証の入力。例: 2 つの列に `order_id` と `ORDER_ID` という名前を付けた要件体系の検証の入力 -/
theorem fault_none_columns (i : Input) (h : fault i = none) :
    i.system.columnProblems i.consts = [] := by
  unfold fault at h
  repeat' split at h
  all_goals try cases h
  rename_i hp _ _
  simp only [Spec.System.statementFaults, List.isEmpty_iff, Bool.not_eq_false, List.append_eq_nil_iff] at hp
  exact hp.2

/-- 題名: 要件の文として挙げた定数に読み取れないものがあれば、検証は判定に進まない

Without a fault, every constant named as a statement was read as a statement with its target and its output
columns; otherwise the run ends with the reason that names the constant.

変数:
* `i` — 検証の入力。例: 列の一覧を 2 つの一覧の連結で書いた要件の文を含む要件体系の検証の入力
* `n` — 要件の文として挙げた定数の名前。例: `Shop.amountPositive` -/
theorem fault_none_statements (i : Input) (h : fault i = none) (n : Lean.Name)
    (hn : n ∈ i.system.statements) : ∃ cs, Spec.statedColumns i.consts n = some cs := by
  unfold fault at h
  repeat' split at h
  all_goals try cases h
  rename_i hp _ _
  simp only [Spec.System.statementFaults, List.isEmpty_iff, Bool.not_eq_false, List.append_eq_nil_iff,
    List.filterMap_eq_nil_iff] at hp
  have := hp.1 n (List.mem_eraseDups.2 hn)
  unfold Spec.statementProblem at this
  unfold Spec.statedColumns
  cases hl : Spec.lookup i.consts n with
  | none => simp [hl] at this
  | some c =>
    simp only [hl] at this
    split at this
    · rename_i hs; simp [hs]
    · cases this

/-- 題名: 終了コード 0 のとき、モデル・要件体系・証拠・契約・入力テーブルの宣言の 5 つの証明書をカーネルがすべて確かめている

**Exit code 0 is reached only when the kernel confirmed the terms the program built
for the data of the run**: the model term (its tree is the tree literal of the model of
this run), the contracts and the types under them (`certDeclared`), and the reading of the requirement systems, of the evidence and of the declared schemas (the trees of the
project's constants are the tree literals of what was read).

**終了コード 0 になるのは、実行のデータについてプログラムが組み立てた項を、カーネルが確かめたとき
だけである。** モデルの項（その木が、今回の実行のモデルの木のリテラルと等しいこと）と、要件体系と
証拠の読み取り（プロジェクトの定数の木が、読み取った値の木のリテラルと等しいこと）、入力テーブルの宣言の読み取り（同じく木が等しいこと）、契約と型付け（`certDeclared`）の 5 つとも、
答えが「はい」である。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — ライブラリ。例: `libOf i.consts` -/
theorem established_certified (i : Input) (L : Project)
    (h : Cli.exitCode (outcomeWith i L) = 0) :
    i.certificates = ⟨.yes, .yes, .yes, .yes, .yes⟩ := by
  unfold outcomeWith at h
  cases hf : fault i with
  | some o =>
    rw [hf] at h
    exact absurd h (fault_exit i o hf)
  | none =>
    have hc := (fault_none i hf).2.2
    rcases hi : i.certificates with ⟨m, s, e, d, t⟩
    rw [hi] at hc
    cases m <;> cases s <;> cases e <;> cases d <;> cases t <;> simp [certificateFailure, Option.orElse] at hc ⊢

/-- 題名: 製品の検証が終了コード 0 で終わるなら、検証が成立する条件がすべて満たされている

Exit code 0 of the run implies that the request of the run is verified (`Flowtract.verify`).

変数:
* `i` — 検証の入力
* `L` — ライブラリ -/
theorem outcome_zero (i : Input) (L : Project) (h : Cli.exitCode (outcomeWith i L) = 0) :
    verify (checkers i L) (request i) = true := by
  unfold outcomeWith at h
  cases hf : fault i with
  | none =>
    rw [hf] at h
    exact (Cli.exit_verify _ _).1 h
  | some o =>
    rw [hf] at h
    exact absurd h (fault_exit i o hf)

/-- 題名: 終了コード 0 のとき、変換は自分の結果についての検査（型付け、対象、ビューの依存、契約の相手の重複）を通っている

**Exit code 0 is reached only for a translation that passes the checks of the conversion**, whatever the input of
the run is.

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの定義。例: `libOf i.consts` -/
theorem established_deliverable (i : Input) (L : Project) (h : Cli.exitCode (outcomeWith i L) = 0) : i.translation.Checked := by
  unfold outcomeWith at h
  cases hf : fault i with
  | some o =>
    rw [hf] at h
    exact absurd h (fault_exit i o hf)
  | none => exact of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (fault_none i hf).1).1).1

/-- 題名: 終了コード 0 のとき、変換が渡したどの外部入力テーブルの宣言も、プロジェクトから読み取った宣言の中の、そのテーブルのただ 1 つの宣言に、ほかの宣言が同じ行について述べる期限を加えたものである

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの定義。例: `libOf i.consts`
* `t` — 閉包が読む外部入力テーブルの宣言。例: `raw.orders` の 6 列 -/
theorem established_inputs (i : Input) (L : Project) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ t ∈ i.translation.inputs, (i.declared.filter (·.table = t.table)).map (Translate.aged (Translate.agesOf i.declared)) = [t] := by
  unfold outcomeWith at h
  cases hf : fault i with
  | some o =>
    rw [hf] at h
    exact absurd h (fault_exit i o hf)
  | none => exact fun t ht => of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (fault_none i hf).1).1).2 t ht)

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
theorem kernel_accepted (i : Input) (L : Project) (g : Goal) (prf : Digest)
    (hk : (checkers i L).kernel g prf = true) (ha : (checkers i L).audit prf = true) :
    ∃ en ∈ entries i, en.goal = some g ∧ en.proofAccepted = true ∧ en.proofClean = true := by
  simp only [checkers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hk ha
  obtain ⟨en, hen, ⟨hg, hd⟩, hacc⟩ := hk
  refine ⟨en, hen, hg, hacc, ?_⟩
  rcases ha.2 en hen with h | h
  · exact absurd hd h
  · exact h

/-- 題名: 終了コード 0 のとき、どの命題にも、受理され認められた公理だけに依る証明と、前提が両立することの証明がある（事実の表の記録として）

**Exit code 0 rests on accepted theorems only.** If a verification ends with exit code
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
theorem established_accepted (i : Input) (L : Project)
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

/-- 題名: ある命題の目標の証明の定理を事実の表が 1 つも受理していなければ、終了コード 0 にはならない

**Without an accepted theorem for its goal, a proposition prevents exit code 0.** If,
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
theorem unaccepted_not_established (i : Input) (L : Project) (p : PropSpec)
    (hp : p ∈ i.spec.propositions)
    (hno : ∀ en ∈ entries i, ∀ used, en.goal = some (genGoal i.spec i.impl.version p used) →
      en.proofAccepted = false) :
    Cli.exitCode (outcomeWith i L) ≠ 0 := by
  intro h
  obtain ⟨used, _, ⟨en, hen, hg, hacc, _⟩, _⟩ := established_accepted i L h p hp
  rw [hno en hen used hg] at hacc
  cases hacc

/-- 題名: 作成者の命題が 1 つも無い要件体系の検証は、終了コード 0 で終わらない

**A requirement system without a proposition of its author never ends with exit code 0.** The
common requirement of normal execution, which Flowtract adds to every requirement system
(`Spec.System.commonRequirement`), changes nothing here: no evidence for it, and no proof of
it, establishes a verification of a system in which the author stated nothing formally.

**作成者の命題が 1 つも無い要件体系の検証は、終了コード 0 で終わらない。** どの要件体系にも加わる
正常実行の要件だけが証明されても、検証は成立しない。

変数:
* `i` — 検証の入力。例: 条件を言葉で書いただけの要件体系の検証の入力
* `L` — ライブラリ。例: `libOf i.consts` -/
theorem no_proposition_not_established (i : Input) (L : Project)
    (h : i.system.propositions = []) : Cli.exitCode (outcomeWith i L) ≠ 0 := by
  intro h0
  have hv := (verify_iff _ _).1 (outcome_zero i L h0)
  exact hv.nonempty (by
    simp [request, Input.spec, Spec.System.identity, Spec.System.allPropositions_nil _ h])

/-- 題名: 作成者の要件か命題が正常実行の識別子を使っている要件体系の検証は、終了コード 0 で終わらない

**A requirement system whose author uses the reserved identifier never ends with exit code
0**: neither a requirement nor a proposition of the author can take the place of the common
requirement of normal execution or of its proposition.

**作成者の要件か命題が、正常実行のための識別子を使っている要件体系の検証は、終了コード 0 で終わらない。**
作成者が、正常実行の要件を弱い命題で置き換えることはできない。

変数:
* `i` — 検証の入力。例: 要件 `flowtract:normal-execution` を自分で書いた要件体系の検証の入力
* `L` — ライブラリ。例: `libOf i.consts` -/
theorem reserved_identifier_not_established (i : Input) (L : Project)
    (h : (∃ r ∈ i.system.requirements, r.id = Spec.normalExecutionId) ∨
      ∃ p ∈ i.system.propositions, p.id = Spec.normalExecutionId) :
    Cli.exitCode (outcomeWith i L) ≠ 0 := by
  intro h0
  have hf : fault i = none := by
    unfold outcomeWith at h0
    cases hf : fault i with
    | none => rfl
    | some o =>
      exfalso
      rw [hf] at h0
      exact fault_exit i o hf h0
  unfold fault at hf
  repeat' split at hf
  all_goals try cases hf
  rename_i hp hr _ _ _
  rcases h with ⟨r, hr', he⟩ | ⟨p, hp', he⟩
  · exact hr (List.any_eq_true.2 ⟨r, hr', by simp [he]⟩)
  · exact hp (List.any_eq_true.2 ⟨p, hp', by simp [he]⟩)

/-! ## What exit code 0 means, if the facts are true -/

/-- **If the accepted facts are true, the checkers of the run are sound**, for the elaboration of the run.

The three suppositions are what the trust in the proof check amounts to; `goal_post_iff`, `goal_success_iff` and `sat_iff` say
that they are about the propositions the kernel was asked.

**受理された事実が正しければ、実行の検査器の一式は健全である。** 事実の表が受理している証明の目標が成り立ち、確認されたと述べている反例の
目標が成り立たず、受理している充足可能性の定理の前提が同時に成り立ちうると仮定する。このとき、検査器の一式は、検証のモデルの意味で、
この実行の翻訳に対して健全である。3 つの仮定が、証明の検査への信頼の中身である。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義。例: `Shop.amountsPositive` の定義を持つライブラリ
* `en` — 証拠と事実の組。例: 証明 `Shop.Proofs.amountsPositive` を挙げた証拠
* `g` — その証拠の目標。例: 命題 `R-01.positive` の目標 -/
theorem checkers_sound (i : Input) (L : Project)
    (hproof : ∀ en ∈ entries i, ∀ g, en.goal = some g → en.proofAccepted = true →
      en.proofClean = true → g.denote (i.elab L))
    (hrefute : ∀ en ∈ entries i, ∀ g, en.goal = some g → en.refutes = true → ¬ g.denote (i.elab L))
    (hsat : ∀ en ∈ entries i, ∀ as d, en.witnesses as d = true → satDenote (i.elab L) as) :
    CheckersSound (i.elab L) (checkers i L) where
  kernel := fun g prf hk ha => by
    obtain ⟨en, hen, hg, hacc, hclean⟩ := kernel_accepted i L g prf hk ha
    exact hproof en hen g hg hacc hclean
  counterexample := fun g w h => by
    simp only [checkers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨en, hen, ⟨hg, -⟩, hr⟩ := h
    exact hrefute en hen g hg hr
  satWitness := fun as d h => by
    simp only [checkers, List.any_eq_true] at h
    obtain ⟨en, hen, hw⟩ := h
    exact hsat en hen as d hw
  satRefutation := fun _ _ h => by simp [checkers] at h
  resolve := rfl
  lib := rfl
  meaning := fun _ _ _ _ _ => ⟨_, rfl⟩

/-- 題名: 検査器が健全なら、終了コード 0 のとき、どの命題の目標も明示された前提のもとで成り立ち、その前提は同時に成り立ちうる

**An established verification means that every goal holds, if the accepted facts are true**, in the terms of the verification
model. By `goal_post_iff` and `goal_success_iff` these are the goals of the model.

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義。例: `Shop.amountsPositive` の定義を持つライブラリ
* `p` — 要件体系の命題。例: `R-01.positive` の事後条件 -/
theorem established_denotes (i : Input) (L : Project)
    (hc : CheckersSound (i.elab L) (checkers i L)) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ p ∈ i.spec.propositions,
      (genGoal i.spec i.impl.version p (i.spec.statedFor p)).denote (i.elab L) ∧
        satDenote (i.elab L) (i.spec.statedFor p) :=
  verify_semantic_sound (i.elab L) (checkers i L) hc (verify (checkers i L)) (verify_isSound _)
    (request i) (outcome_zero i L h)

/-! ## What exit code 0 means for the concrete goals, if the facts are true

`checkers_sound` and `established_denotes` speak through `Goal.denote`. The statements below
say the same of the propositions the kernel is asked about — `postGoal` and `successGoal` of
the model of this run —, without that detour. -/

/-- **What the kernel is asked about a goal term**, read in a library `L` of the
definitions of the project (by their identities): `L` defines the statement the term
names as `rd` and the assumptions it names as `ds`, and the **certified goal** for the
tree `T` holds — `certPost T rd ds` for `post`, `certSuccess T rd ds` for `success`,
`certRun T ds` for `run`, `certSat T ds` for `sat`. With `T` the tree of the model of the
run this is the proposition whose proof the kernel accepted when the fact table says
`typeMatches = yes`: its only ingredients from the run are the tree literal and the names
of constants of the project.

意味: 目標の項についてカーネルに問うこと。ライブラリ `L`（プロジェクトの定義を、内容の識別値から
引くもの）が、項の挙げる文を `rd` に、前提を `ds` に定め、木 `T` で述べた目標が成り立つこと。`post`
なら `certPost T rd ds`、`success` なら `certSuccess T rd ds`、`run` なら `certRun T ds`、`sat` なら
`certSat T ds`。`T` が今回の実行のモデルの木のとき、これは、事実の表が「型が一致した」と述べるときに
カーネルが証明を受理した命題である。実行から来る材料は、木のリテラルと、プロジェクトの定数の名前
だけである。

例: `post Shop.amountsPositive []` なら「`certPost T Shop.amountsPositive []` が成り立つ」。 -/
def GoalTerm.Certified (consts : List Spec.ConstInfo) (L : Project) (T : Tree) : GoalTerm → Prop
  | .post s as => ∃ rd ds, L.req (Spec.refOf consts s).2 = some rd ∧
      (as.map (Spec.refOf consts)).map L.assume = ds.map (some ·.toPremise) ∧ certPost L.contracts T rd ds
  | .success s as => ∃ rd ds, L.req (Spec.refOf consts s).2 = some rd ∧
      (as.map (Spec.refOf consts)).map L.assume = ds.map (some ·.toPremise) ∧ certSuccess L.contracts T rd ds
  | .run as => ∃ ds, (as.map (Spec.refOf consts)).map L.assume = ds.map (some ·.toPremise) ∧ certRun L.contracts T ds
  | .sat as => ∃ ds, (as.map (Spec.refOf consts)).map L.assume = ds.map (some ·.toPremise) ∧ certSat L.contracts T ds
  | .postRefutes _ _ _ => False
  | .runRefutes _ _ => False

/-- **The proposition the proof theorem of an item of evidence proves, if the kernel's
answer is right**: the goal term this run expects for the proof of the item
(`expected`), in its certified form over the tree of the model of this run
(`GoalTerm.Certified`). This is exactly what the kernel was asked; nothing in it depends
on the term the program built for the model.

意味: 証拠 1 件の証明の定理が（カーネルの答えが正しければ）証明している命題。今回の実行がその証拠の
証明に求める目標の項（`expected`）を、今回の実行のモデルの木で述べた形（`GoalTerm.Certified`）。
カーネルに問うたのは、ちょうどこの命題である。プログラムがモデルについて組み立てた項には依らない。

例: 命題 `R-01.positive` の証拠なら「`certPost ‹モデルの木› Shop.amountsPositive []` が成り立つ」。 -/
def Entry.ProofHolds (i : Input) (L : Project) (en : Entry) : Prop :=
  ∃ x, en.expected = some x ∧ x.proof.Certified i.consts L i.model.toTree

/-- The proposition an item of evidence names, in the form the verification decides on. -/
theorem propOf_propositionOf (i : Input) (e : Spec.Evidence) :
    i.propOf e = (propositionOf i.system e).map fun sp =>
      ⟨sp.id, sp.kind, (Spec.refOf i.consts sp.statement).2,
        sp.assumptions.map (Spec.refOf i.consts)⟩ := by
  simp only [Input.propOf, Input.spec, Spec.System.identity, propositionOf, List.find?_map]
  congr 2

/-- 補助定理: 事実の表が、命題 `p` の目標の証明の定理を、認められた公理だけで受理し、実行が判定に進んでいれば、その命題についての今回の実行の目標が、証明の使う前提のもとで成り立つ。
検証全体が成立したかどうかには依らない。 -/
theorem accepted_goal (i : Input) (L : Project) (hproof : ∀ en ∈ entries i, en.proofAccepted = true → en.proofClean = true → en.ProofHolds i L)
    (hf : fault i = none) {p : PropSpec} {rd0 : ReqDef} (hrd0' : L.req p.statement = some rd0) {used : AssumptionSet} (hsub : ∀ a ∈ used, a ∈ i.spec.statedFor p)
    {en : Entry} (hen : en ∈ entries i) (hg : en.goal = some (genGoal i.spec i.impl.version p used)) (hacc : en.proofAccepted = true) (hclean : en.proofClean = true) :
    ∃ (user : AssumptionSet) (rd : ReqDef) (as : List AssumptionDef),
      (∀ a ∈ user, a ∈ i.spec.statedFor p) ∧ (∀ a ∈ user, a ∉ i.premises) ∧
      L.req p.statement = some rd ∧ user.map L.assume = as.map (some ·.toPremise) ∧
      match p.kind with
      | .post => i.model.postGoal L.contracts rd as
      | .success => i.model.successGoal L.contracts rd as := by
  obtain ⟨x, hx, hcert⟩ := hproof en hen hacc hclean
  simp only [entries, List.mem_map] at hen
  obtain ⟨⟨e, k⟩, hek, rfl⟩ := hen
  have he : e ∈ i.evidence := List.fst_mem_of_mem_zipIdx hek
  have hcx : e.counterexample = none := by
    simp only [Entry.proofAccepted, Bool.and_eq_true, Option.isNone_iff_eq_none] at hacc
    exact hacc.1
  have hnp : ∀ a ∈ e.used.map (Spec.refOf i.consts), a ∉ i.premises := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    have hok := (fault_none i hf).2.1
    simp only [premisesOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hok
    exact hok.1.2 n (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hn⟩))
  simp only [expected, hcx, Option.map_eq_some_iff] at hx
  obtain ⟨sp, hsp, rfl⟩ := hx
  simp only [propOf_propositionOf, hsp, Option.map_some, Option.some.injEq, genGoal,
    Goal.mk.injEq, Input.goalRefs, hcx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hg
  obtain ⟨hkind, -, -, hstmt, hused⟩ := hg
  have hmem : ∀ a ∈ e.used.map (Spec.refOf i.consts), a ∈ i.spec.statedFor p := fun a ha =>
    hsub a (by rw [← hused]; exact List.mem_append_right _ ha)
  cases hr : isRun sp with
  | true =>
    simp only [hr, ↓reduceIte, GoalTerm.Certified] at hcert
    obtain ⟨ds, hasm, hgoal⟩ := hcert
    have hk : sp.kind = .success := by
      simp only [isRun, Bool.and_eq_true, beq_iff_eq] at hr
      exact hr.2
    refine ⟨e.used.map (Spec.refOf i.consts), rd0, ds, hmem, hnp, hrd0', hasm, ?_⟩
    rw [← hkind, hk]
    exact (certRun_iff _ _ _).1 hgoal
  | false =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at hcert
    cases hk : sp.kind with
    | post =>
      simp only [hk, GoalTerm.Certified] at hcert
      obtain ⟨rd, ds, hreq, hasm, hgoal⟩ := hcert
      refine ⟨e.used.map (Spec.refOf i.consts), rd, ds, hmem, hnp, hstmt ▸ hreq, hasm, ?_⟩
      rw [← hkind, hk]
      exact (certPost_iff _ _ _ _).1 hgoal
    | success =>
      simp only [hk, GoalTerm.Certified] at hcert
      obtain ⟨rd, ds, hreq, hasm, hgoal⟩ := hcert
      refine ⟨e.used.map (Spec.refOf i.consts), rd, ds, hmem, hnp, hstmt ▸ hreq, hasm, ?_⟩
      rw [← hkind, hk]
      exact (certSuccess_iff _ _ _ _).1 hgoal

/-- `established_goals`, with one more fact about the assumptions of the proof: none of
them is a schema premise of the run (they are assumptions the evidence names).

意味: `established_goals` に、証明が使う前提についての事実を 1 つ加えたもの。`user` のどれも、実行が
置くスキーマの前提ではない（証拠が名前で挙げた前提である）。 -/
theorem established_goals_named (i : Input) (L : Project)
    (hproof : ∀ en ∈ entries i, en.proofAccepted = true → en.proofClean = true →
      en.ProofHolds i L)
    (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ (user : AssumptionSet) (rd : ReqDef) (as : List AssumptionDef),
      (∀ a ∈ user, a ∈ i.spec.statedFor p) ∧ (∀ a ∈ user, a ∉ i.premises) ∧
      L.req p.statement = some rd ∧ user.map L.assume = as.map (some ·.toPremise) ∧
      match p.kind with
      | .post => i.model.postGoal L.contracts rd as
      | .success => i.model.successGoal L.contracts rd as := by
  intro p hp
  have hv := (verify_iff _ _).1 (outcome_zero i L h)
  obtain ⟨rd0, hrd0, -, -⟩ := hv.types.1 p hp
  have hrd0' : L.req p.statement = some rd0 := hrd0
  obtain ⟨used, hsub, ⟨en, hen, hg, hacc, hclean⟩, -⟩ := established_accepted i L h p hp
  exact accepted_goal i L hproof (by
    cases hf : fault i with
    | none => rfl
    | some o =>
      unfold outcomeWith at h
      rw [hf] at h
      exact absurd h (fault_exit i o hf)) hrd0' hsub hen hg hacc hclean

/-- 題名: 終了コード 0 のとき、各命題の今回の証明目標が成り立つこと（受理された事実が正しいという仮定のもとで）

**An established verification means that every concrete goal holds, if the accepted
facts are true.** Suppose that whenever the fact table accepts the proof theorem of an
item of evidence with allowed axioms, the certified goal the kernel was asked about holds
(`Entry.ProofHolds`: the kernel's answer is right, and `L` is what the named constants
are). If the verification ends with exit code 0, then for every proposition the
verification decides on — the propositions of the requirement system and the proposition
of normal execution — there are assumptions `user` among those stated for it, which `L`
defines as `as`, such that the goal of this run for the statement `rd` of the proposition
holds under `as`: `postGoal` of the model for a postcondition, `successGoal` for a
success proposition (for the proposition of normal execution this is `runGoal`,
`successGoal_iff_runGoal`). The schema premises of the declared input tables are part of
both goals (`Admissible`).

The step from the certified goal to the goal of the model of the run is `certPost_iff`
(`certSuccess_iff`, `certRun_iff`): it rests on the injectivity of `Program.toTree`, not on
the model term of the verifier.

The goals are stated through `Verify.Program.at`, which is `GoogleSql.Core.Closure.run`.

**受理された事実が正しければ、成立した検証は、具体的な証明目標がすべて成り立つことを意味する。**
事実の表が、ある証拠の証明の定理を認められた公理だけで受理しているときは、カーネルに問うた、木で
述べた目標が成り立つ（`Entry.ProofHolds`）と仮定する。検証が終了コード 0 で終わるなら、検証が判定する
どの命題（要件体系の命題と、正常実行の命題）についても、その命題に明示された前提の中の前提 `user`
（`L` での定義は `as`）があって、命題の文 `rd` についての今回の実行の目標 ― 事後条件なら `postGoal`、
成功の保証なら `successGoal`（正常実行の命題では、これは `runGoal` である）― が、`as` のもとで
成り立つ。宣言された入力テーブルのスキーマの前提は、どちらの目標にも含まれている。

木で述べた目標から、実行のモデルの目標への一歩は定理（`certPost_iff` など）であり、`Program.toTree` の
単射性による。検査のプログラムが組み立てたモデルの項への信頼には依らない。

`established_denotes` と違い、論理ビューのあるモデルでも成り立つ（目標は `Verify.Program.at`、つまり
`GoogleSql.Core.Closure.run` を通して述べられている）。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義のライブラリ。例: `Shop.amountsPositive` の定義を持つライブラリ
* `en` — 証拠と事実の組。例: 証明 `Shop.Proofs.amountsPositive` を挙げた証拠
* `p` — 検証が判定する命題（検証での識別）。例: `R-01.positive` の事後条件
* `user` — 証明が使う、名前で挙げた前提の参照。例: なし
* `rd` — 命題の文の定義。例: 「金額はすべて正」
* `as` — `user` の定義。例: なし -/
theorem established_goals (i : Input) (L : Project)
    (hproof : ∀ en ∈ entries i, en.proofAccepted = true → en.proofClean = true →
      en.ProofHolds i L)
    (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ (user : AssumptionSet) (rd : ReqDef) (as : List AssumptionDef),
      (∀ a ∈ user, a ∈ i.spec.statedFor p) ∧
      L.req p.statement = some rd ∧ user.map L.assume = as.map (some ·.toPremise) ∧
      match p.kind with
      | .post => i.model.postGoal L.contracts rd as
      | .success => i.model.successGoal L.contracts rd as := by
  intro p hp
  obtain ⟨user, rd, as, hsub, -, hreq, hasm, hgoal⟩ := established_goals_named i L hproof h p hp
  exact ⟨user, rd, as, hsub, hreq, hasm, hgoal⟩

/-! ## A confirmed counterexample

A counterexample is evidence like a proof: a theorem the author names, which the kernel
checks against a proposition Flowtract builds from the model of this run. What the
verification reports as "counterexample" is decided by the existing definitions
(`evidenceVerdict`, `mkReport`) from the checker `counterexample` of the run; the
statements below say what that checker rests on and what it means. -/

/-- 題名: 検査器が反例を受理するなら、その目標を持ち、事実の表が反例と確認した証拠がある

**A counterexample the checkers accept is one the fact table confirms.**

**検査器が受理する反例は、事実の表が確認した反例である。** 実行の反例の検査が、目標 `g` について
識別値 `w` を受理するなら、ちょうどその目標を持つ反例の証拠があり、事実の表はその証拠について
「データを読み取れ、反例の定理は今回の実行の反例の命題の証明としてカーネルに受理され、認められた公理
だけに依存する」と述べている。

変数:
* `i` — 検証の入力。例: WHERE の条件を外した `mart.valid_orders` の検証の入力
* `L` — ライブラリ。例: `libOf i.consts`
* `g` — 検証のモデルの証明目標。例: 命題 `R-01.positive` の、明示された前提すべてのもとでの目標
* `w` — 反例の定理の内容の識別値。例: `sha256:5c…` -/
theorem counterexample_accepted (i : Input) (L : Project) (g : Goal) (w : Digest)
    (h : (checkers i L).counterexample g w = true) :
    ∃ en ∈ entries i, en.goal = some g ∧ en.refutes = true := by
  simp only [checkers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨en, hen, ⟨hg, -⟩, hr⟩ := h
  exact ⟨en, hen, hg, hr⟩

/-- 題名: 事実の表がどの証拠についても反例を確認していない目標には、検査器は反例を受理しない

**A candidate that was not confirmed is never a counterexample.** If the fact table
does not confirm the counterexample of any item of evidence with the goal `g` — the data
could not be read, the theorem does not exist, it does not state the refutation of this
run (it is about another model, another statement, other assumptions or other data), the
kernel did not accept it, or it depends on an axiom that is not allowed —, the checker
accepts no counterexample for `g`.

**確認されなかった候補が、反例になることは無い。** 目標 `g` を持つどの証拠についても、事実の表が反例を
確認していないなら（データを読み取れない、定理が無い、定理が今回の実行の反例の命題を述べていない ―
別のモデル、別の文、別の前提、別のデータについての定理 ―、カーネルが受理しなかった、認められていない
公理に依存する、のどれでも）、検査器は `g` の反例を受理しない。

変数:
* `i` — 検証の入力。例: SQL を変更した後の `mart.valid_orders` の検証の入力
* `L` — ライブラリ。例: `libOf i.consts`
* `g` — 検証のモデルの証明目標。例: 命題 `R-01.positive` の目標
* `w` — 定理の内容の識別値。例: 変更前のモデルについての反例の定理の識別値 -/
theorem unconfirmed_not_counterexample (i : Input) (L : Project) (g : Goal) (w : Digest)
    (hno : ∀ en ∈ entries i, en.goal = some g → en.refutes = false) :
    (checkers i L).counterexample g w = false := by
  cases h : (checkers i L).counterexample g w with
  | false => rfl
  | true =>
    obtain ⟨en, hen, hg, hr⟩ := counterexample_accepted i L g w h
    rw [hno en hen hg] at hr
    cases hr

/-- **What the kernel is asked about the theorem of a counterexample**, read in a library
`L` of the definitions of the project: `L` defines the statement the term names as `rd`
and the assumptions it names as `ds`, and the certified refutation for the tree `T` of the
model and the tree `C` of the data holds — `certPostRefutes T rd ds C` for `postRefutes`,
`certRunRefutes T ds C` for `runRefutes`.

意味: 反例の定理についてカーネルに問うこと。ライブラリ `L` が、項の挙げる文を `rd` に、前提を `ds` に
定め、モデルの木 `T` とデータの木 `C` で述べた反例の命題が成り立つこと（`postRefutes` なら
`certPostRefutes T rd ds C`、`runRefutes` なら `certRunRefutes T ds C`）。

例: `postRefutes Shop.amountsPositive [] Shop.Counterexamples.zeroAmount` なら
「`certPostRefutes T Shop.amountsPositive [] C` が成り立つ」。 -/
def GoalTerm.Refuted (consts : List Spec.ConstInfo) (L : Project) (T C : Tree) : GoalTerm → Prop
  | .postRefutes s as _ => ∃ rd ds, L.req (Spec.refOf consts s).2 = some rd ∧
      (as.map (Spec.refOf consts)).map L.assume = ds.map (some ·.toPremise) ∧ certPostRefutes L.contracts T rd ds C
  | .runRefutes as _ => ∃ ds, (as.map (Spec.refOf consts)).map L.assume = ds.map (some ·.toPremise) ∧
      certRunRefutes L.contracts T ds C
  | _ => False

/-- **The proposition the theorem of a counterexample proves, if the kernel's answer is
right**: the refutation this run expects for the item (`expected`), in its certified form
over the tree of the model of this run and the tree of the data the program read.

意味: 反例の証拠の定理が（カーネルの答えが正しければ）証明している命題。今回の実行がその証拠に求める
反例の命題（`expected`）を、今回の実行のモデルの木と、プログラムが読み取ったデータの木で述べた形。

例: 命題 `R-01.positive` の反例の証拠なら「`certPostRefutes ‹モデルの木› Shop.amountsPositive []
‹データの木›` が成り立つ」。 -/
def Entry.RefutationHolds (i : Input) (L : Project) (en : Entry) : Prop :=
  ∃ x cx, en.expected = some x ∧ en.fact.bind (·.counterexample) = some cx ∧
    x.proof.Refuted i.consts L i.model.toTree cx.toTree

/-- 題名: （カーネルの答えが正しいという仮定のもとで）確認された反例は、今回の実行のモデルについて前提を満たす入力で要件に反する実行を示す

**A confirmed counterexample is a counterexample of the model of this run, if the
kernel's answer is right.** Let an item of evidence be a confirmed counterexample
(`Entry.refutes`), and suppose the certified refutation the kernel was asked about holds
(`Entry.RefutationHolds`). Then the item names a proposition `sp` of the requirement
system, the program read data `cx`, the assumptions stated for `sp` are defined by `L` as
`ds`, and:

* the candidate is confirmed for the case it is about (`Counterexample.model`: a table that keeps its content is there if the
  data list it, and a full refresh is asked for where the data say so and the project allows it), with `Counterexample.Presents`: the
  data name declared input tables, and tables that keep their content between runs, only, each once; the input conforms to the declared
  schemas and satisfies every assumption stated for the proposition; the assumed answers of external calls
  keep the contracts; and the presented result or error is one of a run the model permits on that input, whatever
  the external calls answer that the data do not list;
* for a postcondition: the presented outcome is a success whose table does not satisfy
  the statement `rd` of the proposition, and the goal `postGoal` of this run is false;
* for a success proposition — the proposition of normal execution among them —: the
  presented outcome is not a success, and the goal of normal execution `runGoal` (and
  with it every success goal, `runRefutes_not_success`) is false.

The data in the conclusion are the data the program read and the report prints: the step
from the trees to the model and the data is `certPostRefutes_iff` (`certRunRefutes_iff`),
by the injectivity of `Program.toTree` and `Counterexample.toTree`.

**確認された反例は、カーネルの答えが正しければ、今回の実行のモデルでの反例である。** ある証拠が確認された
反例（`Entry.refutes`）で、カーネルに問うた、木で述べた反例の命題が成り立つ（`Entry.RefutationHolds`）と
する。このとき、その証拠は要件体系の命題 `sp` を指し、プログラムはデータ `cx` を読み取っており、`sp` に
明示された前提の `L` での定義を `ds` として、(1) 候補は、それが示す場合（状態を持つテーブルは、データが挙げていれば在る。全件更新は、データが求め、プロジェクトが許すとき）の、
今回の実行のモデルについて確かめられている
（`Counterexample.Presents`: データは宣言された入力テーブルと、実行の間で内容を保つテーブルだけを重複なく挙げ、入力は宣言された
スキーマに合い、命題に明示された前提をすべて満たし、仮定した外部の処理の答えは契約に従い、提示した結果やエラーは、モデルがその入力に許す
実行のものである。データに無い外部の答えが何であっても、これは変わらない）。
(2) 事後条件の命題なら、提示した結果は成功で、そのテーブルは命題の文 `rd` の条件を満たさず、今回の実行の
目標 `postGoal` は偽である。(3) 成功の保証の命題（正常実行の命題を含む）なら、提示した結果は成功でなく、
正常実行の目標 `runGoal` は偽である。

結論のデータは、プログラムが読み取り、報告に書くデータである。木からモデルとデータへの一歩は定理
（`certPostRefutes_iff`、`certRunRefutes_iff`）であり、検査のプログラムへの信頼には依らない。

変数:
* `i` — 検証の入力。例: WHERE の条件を外した `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義のライブラリ。例: `Shop.amountsPositive` の定義を持つライブラリ
* `en` — 証拠と事実の組。例: データ `Shop.Counterexamples.zeroAmount` と定理を挙げた反例の証拠
* `sp` — 証拠が指す命題。例: `R-01.positive` の事後条件
* `cx` — 読み取った反例のデータ。例: 金額が `0` の注文 1 件と、その注文を含む出力
* `ds` — 命題に明示された前提の定義。例: なし
* `rd` — 命題の文の定義。例: 「金額はすべて正」
* `t` — 提示した出力のテーブル。例: 1 行 -/
theorem confirmed_counterexample (i : Input) (L : Project) (en : Entry) (hen : en ∈ entries i)
    (hr : en.refutes = true) (hh : en.RefutationHolds i L) :
    ∃ (sp : Spec.Proposition) (cx : Counterexample) (ds : List AssumptionDef),
      propositionOf i.system en.evidence = some sp ∧
      en.fact.bind (·.counterexample) = some cx ∧
      ((i.system.commonAssumptions ++ sp.assumptions).map (Spec.refOf i.consts)).map L.assume =
        ds.map (some ·.toPremise) ∧
      cx.RefreshOk i.model ∧ (∃ base st, cx.Presents (cx.model i.model) L.contracts ds base st) ∧
      match sp.kind with
      | .post => ∃ rd, L.req (Spec.refOf i.consts sp.statement).2 = some rd ∧
          (∃ t, cx.shown = .success t ∧ ∀ base, ¬ @rd.post (i.model.moment (cx.world base)) cx.db t) ∧ ¬ i.model.postGoal L.contracts rd ds
      | .success => (∃ e, cx.shown = .failure e) ∧ ¬ i.model.runGoal L.contracts ds := by
  obtain ⟨x, cx, hx, hfact, href⟩ := hh
  simp only [entries, List.mem_map] at hen
  obtain ⟨⟨e, k⟩, -, rfl⟩ := hen
  simp only [Entry.refutes, Bool.and_eq_true, Option.isSome_iff_exists] at hr
  obtain ⟨c, hc⟩ := hr.1
  simp only [expected, hc, Option.map_eq_some_iff] at hx
  obtain ⟨sp, hsp, rfl⟩ := hx
  cases hk : sp.kind with
  | post =>
    simp only [hk, GoalTerm.Refuted] at href
    obtain ⟨rd, ds, hreq, hasm, hcert⟩ := href
    have h := (certPostRefutes_iff _ _ _ _ _).1 hcert
    exact ⟨sp, cx, ds, hsp, hfact, hasm, h.1, h.2.1, by
      rw [hk]
      exact ⟨rd, hreq, h.2.2, Program.postRefutes_not_goal h⟩⟩
  | success =>
    simp only [hk, GoalTerm.Refuted] at href
    obtain ⟨ds, hasm, hcert⟩ := href
    have h := (certRunRefutes_iff _ _ _ _).1 hcert
    exact ⟨sp, cx, ds, hsp, hfact, hasm, h.1, h.2.1, by
      rw [hk]
      exact ⟨h.2.2, Program.runRefutes_not_goal h⟩⟩

/-- 題名: 要件体系のある命題の今回の目標について反例が確認されていれば、終了コードは 0 にならない

**A confirmed counterexample of a proposition prevents exit code 0.** If the fact
table confirms a counterexample for the goal of a proposition of the requirement system
under the assumptions stated for it, the verification does not end with exit code 0,
whatever other evidence is given.

**ある命題の反例が確認されていれば、終了コード 0 にはならない。** 事実の表が、要件体系のある命題の、
明示された前提すべてのもとでの目標について、反例を確認しているなら、ほかにどんな証拠があっても、
検証は終了コード 0 で終わらない。

変数:
* `i` — 検証の入力。例: WHERE の条件を外した `mart.valid_orders` の検証の入力
* `L` — ライブラリ。例: `libOf i.consts`
* `p` — 要件体系の命題（検証での識別）。例: `R-01.positive` の事後条件
* `en` — 証拠と事実の組。例: 確認された反例の証拠 -/
theorem counterexample_not_established (i : Input) (L : Project) (p : PropSpec)
    (hp : p ∈ i.spec.propositions) (en : Entry) (hen : en ∈ entries i)
    (hk : (en.evidence.proposition, en.evidence.kind) = p.key)
    (hg : en.goal = some (genGoal i.spec i.impl.version p (i.spec.statedFor p)))
    (hr : en.refutes = true) : Cli.exitCode (outcomeWith i L) ≠ 0 := by
  intro h
  have hv := (verify_iff _ _).1 (outcome_zero i L h)
  have hmem : Entry.toEvidence i en ∈ (request i).evidence := List.mem_map.2 ⟨en, hen, rfl⟩
  have hcx : en.evidence.counterexample.isSome = true := by
    simp only [Entry.refutes, Bool.and_eq_true] at hr
    exact hr.1
  have hc : (checkers i L).counterexample (genGoal i.spec i.impl.version p (i.spec.statedFor p))
      en.proofDigest = true := by
    simp only [checkers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨en, hen, ⟨hg, rfl⟩, hr⟩
  refine ((hv.obligations p hp).2 _ hmem (by simp [Entry.toEvidence, hk])).1 ?_
  show classify (observeWith (checkers i L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p)
    (Entry.toEvidence i en).goal (Entry.toEvidence i en).artifact _ _) = .refuted
  have hgoal : (Entry.toEvidence i en).goal =
      genGoal i.spec i.impl.version p (i.spec.statedFor p) := by
    simp [Entry.toEvidence, hg]
  have hart : (Entry.toEvidence i en).artifact = .counterexample en.proofDigest := by
    simp [Entry.toEvidence, hcx]
  rw [hgoal, hart]
  simp [observeWith, hc, classify]

/-! ## Checking one product (`flowtract check`) -/

/-- The checkers of a draft: the statements and assumptions of the project, and nothing that
could accept a proof.

意味: 下書きの検査に使う検査器の一式。プロジェクトの要件の文と前提だけを持ち、証明も反例も受理しない。 -/
def draftCheckers (consts : List Spec.ConstInfo) : Checkers :=
  { kernel := fun _ _ => false, audit := fun _ => false, counterexample := fun _ _ => false,
    satWitness := fun _ _ => false, satRefutation := fun _ _ => false, resolve := fun _ => none,
    lib := (libOf consts).toReqLib, contracts := [], catalog := fun _ _ => none,
    graph := fun _ => none, outputColumns := fun _ _ => none, config := fun _ => none,
    semantics := "", spec := fun _ _ => none }

/-- **The problems of a requirement draft**: the structural problems of the concrete form
(`Spec.System.problems`) and those of the abstract draft check (`Assist.draftProblems`),
as lines of text. A draft without any proposition has no problem unless something else is
wrong. `target` is the target named on the command line, if one was.

意味: 要件の下書きの問題の一覧（1 行ずつの文）。具体的な書き方の構造上の問題と、抽象的な下書きの
検査の問題。命題が 1 つも無い下書きは、ほかに問題が無ければ、問題なしである。`target` は、
コマンドラインで対象を指定したときの対象。 -/
def draftProblems (consts : List Spec.ConstInfo) (specDigest : Digest) (s : Spec.System)
    (target : Option String) : List String :=
  (s.problems consts).map Spec.Problem.describe ++
    (Assist.draftProblems (draftCheckers consts) (target.getD s.target) ⟨s.identity consts specDigest []⟩).filterMap fun
      | .notWellFormed => some "the requirement system is not well formed: a proposition key is repeated, or one assumption name has two contents"
      | .wrongTarget => some ("the requirement system is about " ++ s.target ++ ", not about the named target")
      | .assumptionUndefined a => some ("the assumption " ++ a.1 ++ " is not defined")
      | .statementUndefined k =>
        /- The proposition of normal execution names the statement of the first proposition:
        the same problem is already reported for that one. A statement that cannot be read is already
        reported by its name. -/
        if k.1 = Spec.normalExecutionId ∨ s.propositions.any (fun p =>
            (p.id, p.kind) == k && (Spec.statementProblem consts p.statement).isSome) then none
        else some ("the statement of proposition " ++ k.1 ++ " is not defined for the target")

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

/-- 題名: 診断のための情報は、証拠の検査の終わり方を変えない

変数:
* `i` — 検証の入力
* `a` — 診断のための情報 -/
theorem proofOutcome_aids_irrelevant (i : Input) (a : Aids) :
    proofOutcome { i with aids := a } = proofOutcome i := rfl

end Flowtract.Verify
