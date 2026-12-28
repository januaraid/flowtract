import Flowtract.Verify.Named
import Flowtract.Verify.Render
import Flowtract.Adapter.Read
import Flowtract.GoogleSql.Analyzer.Pinned
import Flowtract.Verify.ReportJa
import Flowtract.Verify.SavedIdentity

/-!
# Flowtract.Verify.Saved — a verification result saved for review

A user who wants to keep a result of `verify` beside the specification, the implementation
and the proofs names a directory (`--save-result`); without it nothing is saved. What is
written is one document, `flowtract-saved-result/6`, meant to be kept in a version control
system and to be read in a review. This module defines

* the document (`document`, `fileText`): the results of the report with the same members
  as the report (`Verify.resultMembers`), the identifications a later reading compares
  (`Identities`), the compiled SQL of every node of the closure line by line, the
  dependencies, and the source files `verify` copied into its build area with the SHA-256
  of each (`SourceFile`). It contains no time of the run, no duration, no memory use, no path of the
  machine, and no digest of a compiled artifact file or of an exchange with the analyzer:
  a compiled artifact of dbt records times and identifiers of the compile, which are not
  content of the implementation. Every member and every element stands on a line of its
  own, lines end with a line feed on every system;
* the reading of such a document (`read`), which is **untrusted input**: an unknown format
  or version, a file that was changed after Flowtract wrote it, a member this version does
  not know and a document that contradicts itself are refused with a reason. A document whose
  sentences are worded as another version of Flowtract words them contradicts nothing: only facts are
  compared. It keeps its own sentences; if its trust statements differ from those of this version, it
  can never correspond (`other_statements_not_corresponds`);
* the judgement what a saved result has to do with the present object
  (`correspondence`): *corresponds*, *needs re-verification*, *cannot be confirmed*.

**A saved result is never a ground of a verification.** This rests on the design, not on a
theorem: the input of a verification (`Verify.Input`) has no field for an earlier result and
no module of the verifier reads one; and the shell refuses a directory for `--save-result`
inside the Lean project or inside the directory of a package the project requires by a
local path, so that a saved result is never among the sources a later run copies and builds.
What is proved about it is only a fact of the command line (`no_input_of_verify`): the
option that names saved results is not an option of `verify`, and neither option is among
the options whose places `verify` reads. Project code that reads files while it is
elaborated (`include_str`) could read a saved result that lies elsewhere; that is the
existing trust boundary of the code of the project.

**What is identified, and what is not.** Compared is what can affect a proof (`Object`, the one
definition both sides are identified by): the framework, dialect and engine; the specification of
the target — its requirements, conditions and propositions by identifier and place, the statements
and assumptions by name and content (`Spec.specificationIdentity`) —; the declared schemas; the
contracts of external processing, each by its whole content; the implementation; the proofs; the formal semantics of the project and of the tool; the rules by which the tool
accepts a proof and calls a verification established (`acceptance`: a later version may have corrected one); the analyzer; the files of the project that are not Lean
sources (`otherFiles`); and the statements a result carries of what it trusts
(`statements`): a result whose limits are stated otherwise than this version states them is not shown
as a result of the present object. **Not compared**, because no
verification depends on it (`Verify.outcome_display_irrelevant`): titles, purposes, the words of
conditions, descriptions, scenes of use, comments and the layout of the Lean sources — and the
conditions without a proposition, of which no verification states anything. A change of those calls for a review by a person, not for a new verification, and is shown in the requirement
difference (`docs --baseline`, `Flowtract.Catalog.itemChanges`).

**Why an old proof is not applied to another object.** *Corresponds* means that every
identification is present on both sides and equal (`corresponds_iff`); and equal identifications
mean the same formalized specification up to its display data, the same implementation and the same other
files, unless the hash collides (`corresponds_same_object`). The identifications of the
specification, the schemas, the contracts, the proofs and the semantics of the project are computed from the
**compiled** project, which can be older than its sources. They are therefore used only when the
compiled project is known to be the one of the present files (`Object.gate`, `compiledIsPresent`):
`lake` confirmed, without building anything, that the compiled modules are up to date with the
present sources — also when these are the ones the saved result recorded, because `verify` compiles
in an area of its own and leaves the project as the user has it compiled —, and moreover

* the Lean sources and `flowtract.toml` are byte for byte those the saved result recorded; or
* no present source of the project or of a package required by a local path can read a file while
  it is compiled (`readsNothing`).

Otherwise the correspondence cannot be confirmed, and the result is not shown as a present one
(`corresponds_compiled`, `reading_not_corresponds`). The last two are asked for, because `lake`
does not track a Lean source or `flowtract.toml` that another module reads as a text
(`include_str`): the module that reads it is not compiled again, so neither `lake build` nor the
answer of `lake` shows the change. The remedy there is a new verification, which compiles
everything from its sources.

**The files that are not Lean sources** are compared by their bytes, line ends included: whether
Lean code reads one of them while it is compiled (`include_str`) is not known, `lake` does not
track it, and a change of it is never passed over. A change of a note beside the sources therefore
asks for a new verification although it may affect nothing. `flowtract.toml` of the project is
treated like a Lean source: what it names is compared by content (the requirement system, the
evidence, the schemas), and the rest of it is display data of the catalog.

**The limit.** Whether a source can read a file is judged by its words (`readingWords`): the
elaborators that read files, the names of `IO` and the ways to write an elaborator or to run code
while compiling. The judgement errs on the safe side — the same word in a comment counts. Not seen
is: a macro or an elaborator of a package at a fixed revision, or of Lean, that reads a file of the
project and whose use needs none of these words; a name put together so that the word does not
appear; a file outside the copy of `verify` (an absolute path outside the project, the sources of a
package at a fixed revision in `.lake/packages`). This is the trust boundary of the code of the
project. *Corresponds* does not mean
that Flowtract wrote the document: the first line of the file shows a change that was made without
writing the hash again, and anybody can write a file with a fitting hash. So the reading of a saved
result establishes nothing and says nothing about the authenticity of the result.

Trust boundary: parsing the JSON text, the hash function, the computation of the digests of
constants, schemas, proofs and semantics from the compiled project, and the question put to `lake`
are program code (`Verifier`, the shell).
-/

namespace Flowtract.Verify.Saved

open Flowtract.Adapter (Json)
open Flowtract.Translate (renderJson quote strs nat)

/-- 意味: 保存する検証結果の文書の形式の名前と版。読めなくなる変更をするときは、版を上げる。 -/
def format : String := "flowtract-saved-result/6"

/-! ## The identifications that are compared -/

/-- **What a saved result is about, as far as it is compared.** A closed list.

意味: 保存した検証結果が何についてのものかを表す識別のうち、現在の対象と比べるものの種類。これ以外は
比べない。

例: 仕様の識別、実装の識別、証明の識別。 -/
inductive Kind where
  /-- 意味: フレームワーク、SQL の方言、実行エンジンの組。例: `dataform, googlesql, bigquery`。 -/
  | configuration
  /-- 意味: プロジェクトと、ローカルのパスで指定されたパッケージのファイルのうち、Lean のソースでないもの
  （`otherFiles`）。ディレクトリからのパスと、中身の SHA-256。 -/
  | otherFiles
  /-- 意味: 対象の要件体系のうち、証明に影響しうるもの（`Spec.specificationTree`）。要件の識別子と並び、
  どの命題が同じ条件に属するか、命題の文と前提の内容。題名や説明などの表示用の情報と、命題の無い条件は
  入らない。 -/
  | specification
  /-- 意味: 外部入力テーブルについて宣言されたスキーマ。 -/
  | schemas
  /-- 意味: プロジェクトが宣言した外部の処理の契約の全体。契約ごとに、条項の命題とその依存先まで含む内容の識別値を持つ。契約の
  定数が無ければ、無いことを述べる文になる。例: 契約 `ML.PREDICT` の条項を 1 つ強めると、値が変わる。 -/
  | contracts
  /-- 意味: 対象と、その依存閉包のノードの種別、コンパイル済みの SQL、依存先。 -/
  | implementation
  /-- 意味: 証拠と、それが挙げる定理（証明の中身を含む）。 -/
  | proofs
  /-- 意味: プロジェクトがビルドされた、Flowtract の形式意味論。 -/
  | projectSemantics
  /-- 意味: 検証した Flowtract に組み込まれた形式意味論。 -/
  | toolSemantics
  /-- 意味: 検証した Flowtract が、証明を受理し、検証を成立と認める規則。目標と定理の照合、公理の監査、成立の条件などの、
  仕様の定義と検証器のプログラムの両方。内容から計算し、手で付ける番号は無い。例: 許す公理を 1 つ減らした版では、値が違う。 -/
  | acceptance
  /-- 意味: 固定した GoogleSQL の解析器（モジュールと記述子集合）。 -/
  | analyzer
  /-- 意味: 検証が信頼しているものを述べる決まった文。保存した側は文書に書かれている文、現在の
  側はこの版の文から計算する。文書は、この識別を別の項目としては持たない。例: 信頼境界の文が 1 つ書き直された版で読むと、値が違う。 -/
  | statements
  deriving DecidableEq, Repr

def Kind.all : List Kind :=
  [.configuration, .otherFiles, .specification, .schemas, .contracts, .implementation, .proofs, .projectSemantics,
   .toolSemantics, .acceptance, .analyzer, .statements]

/-- 意味: 文書が項目 `identity` に書く識別の種類。決まった文の識別は、書かれている文から計算するので、書かない。 -/
def Kind.recorded : List Kind := Kind.all.filter (· != .statements)

theorem Kind.mem_all (k : Kind) : k ∈ Kind.all := by cases k <;> simp [Kind.all]

def Kind.name : Kind → String
  | .configuration => "configuration"
  | .otherFiles => "otherFiles"
  | .specification => "specification"
  | .schemas => "schemas"
  | .contracts => "contracts"
  | .implementation => "implementation"
  | .proofs => "proofs"
  | .projectSemantics => "projectSemantics"
  | .toolSemantics => "toolSemantics"
  | .acceptance => "acceptance"
  | .analyzer => "analyzer"
  | .statements => "statements"

/-- What each identification is about, in words, for the person who reads a comparison. -/
def Kind.text : Kind → String
  | .configuration => "framework, SQL dialect and execution engine"
  | .otherFiles => "the files of the Lean project and of the packages it requires by a local path that are not Lean sources, flowtract.toml left out: each by its path and the SHA-256 of its bytes (Lean code can read such a file while it is compiled)"
  | .specification => "the requirement system of the target: its requirements by identifier, the propositions of each condition that has one, and the statements and assumptions with everything they depend on; titles, purposes, condition texts, descriptions and conditions without a proposition are not compared"
  | .schemas => "the declared schemas of the external input tables"
  | .contracts => "the contracts of external processing the project declares, each with its clauses and everything they depend on"
  | .implementation => "the target, and of every node of its dependency closure the name, the kind, the compiled SQL and the declared dependencies"
  | .proofs => "the evidence and the theorems it names, with the content of the proofs"
  | .projectSemantics => "the formal semantics of the Flowtract package the project is built against"
  | .toolSemantics => "the formal semantics built into the Flowtract tool"
  | .acceptance => "the rules by which the Flowtract tool accepts a proof and calls a verification established: the definitions of the specification and the program code of the verifier, by their content; a result saved by a version that did not record them has none"
  | .analyzer => "the GoogleSQL analyzer module and its descriptor set"
  | .statements => "the statements of Flowtract about what a verification trusts: those written in the saved result, and those of this version of Flowtract"

/-- 意味: 識別の種類ごとの、何を識別するかの日本語の文（カタログの画面に示す。`Kind.text` と同じ内容）。 -/
def Kind.textJa : Kind → String
  | .configuration => "フレームワーク、SQL の方言、実行エンジン"
  | .otherFiles => "Lean のプロジェクトと、ローカルのパスで要求するパッケージのファイルのうち、Lean のソースでないもの（flowtract.toml を除く）。ファイルごとのパスと内容の SHA-256（Lean のコードがコンパイル中に読むことがあるため）"
  | .specification => "対象の要件体系。要件の識別子と、命題のある条件ごとの命題、命題の文と前提（それが依存する定義を含む）。題名・目的・条件の文・説明と、命題の無い条件は比べない"
  | .schemas => "外部の入力テーブルの、宣言されたスキーマ"
  | .contracts => "プロジェクトが宣言した外部の処理の契約（条項と、それが依存する定義を含む）"
  | .implementation => "検証対象と、その依存の閉包のすべてのノードの名前・種類・コンパイル済みの SQL・宣言された依存"
  | .proofs => "証拠と、それが挙げる定理（証明の内容を含む）"
  | .projectSemantics => "プロジェクトがビルドされた Flowtract パッケージの形式意味論"
  | .toolSemantics => "Flowtract のツールに組み込まれた形式意味論"
  | .acceptance => "Flowtract のツールが証明を受理し、検証を成立と認める規則（仕様の定義と、検証器のプログラムの、内容）。これを記録しない版が保存した結果には無い"
  | .analyzer => "GoogleSQL の解析器のモジュールと、その記述子の集合"
  | .statements => "検証が信頼しているものを述べる、Flowtract の決まった文。保存された結果に書かれている文と、この版の Flowtract の文"

/-- The identifications of one object: per kind a text, or nothing.

意味: 1 つの対象の識別。種類ごとに、識別の値、または「なし」。空の文字列も「なし」として扱う。 -/
abbrev Identities := Kind → Option String

/-- What the comparison of one kind gave.

意味: 1 つの種類を比べた結果。等しい、違う、どちらかが無い（比べられない）。 -/
inductive Comparison where
  | equal
  | different
  | missing
  deriving DecidableEq, Repr

/-- Compares two identifications of one kind. An empty text is no identification. -/
def compare : Option String → Option String → Comparison
  | some a, some b =>
    if a = "" ∨ b = "" then .missing else if a = b then .equal else .different
  | _, _ => .missing

/-- 意味: 対応の判定。両方にある識別に 1 つでも違うものがあれば「再検証が必要」。違うものは無いが、
どちらかに無い識別があれば「一致を確認できない」。すべて両方にあり、すべて等しいときだけ「一致する」。

例: 仕様の識別が違えば、ほかがすべて等しくても「再検証が必要」。コンパイル済み成果物が与えられず、
現在の実装の識別が無ければ、ほかがすべて等しくても「一致を確認できない」。 -/
def correspondence (saved current : Identities) : Correspondence :=
  if Kind.all.any fun k => compare (saved k) (current k) == .different then .needsReverification
  else if Kind.all.any fun k => compare (saved k) (current k) == .missing then .cannotBeConfirmed
  else .corresponds

theorem compare_equal_iff (a b : Option String) :
    compare a b = .equal ↔ ∃ v, v ≠ "" ∧ a = some v ∧ b = some v := by
  cases a with
  | none => simp [compare]
  | some a =>
    cases b with
    | none => simp [compare]
    | some b =>
      by_cases ha : a = "" <;> by_cases hb : b = "" <;> by_cases he : a = b <;>
        simp_all [compare, eq_comm]

theorem compare_different_iff (a b : Option String) :
    compare a b = .different ↔
      ∃ v w, v ≠ "" ∧ w ≠ "" ∧ v ≠ w ∧ a = some v ∧ b = some w := by
  cases a with
  | none => simp [compare]
  | some a =>
    cases b with
    | none => simp [compare]
    | some b =>
      by_cases ha : a = "" <;> by_cases hb : b = "" <;> by_cases he : a = b <;>
        simp_all [compare]
      exact ⟨a, ha, b, hb, he, rfl, rfl⟩

/-- 題名: 保存した結果が「一致する」と判定されるのは、比べる識別がすべて両方にあり、空でなく等しいとき、かつそのときに限る

**A saved result corresponds exactly when every identification that is compared is present
on both sides, not empty, and equal.**

**「一致する」と判定されるのは、比べる識別のすべてが、保存した結果と現在の対象の両方にあり、空でなく、すべて等しい
とき、かつそのときに限る。** 1 つでも無ければ、空であれば、また 1 つでも違えば、「一致する」にはならない。

変数:
* `saved` — 保存した結果が記録している識別。例: 仕様 `sha256:7a…`、実装 `sha256:c1…` など
* `current` — 現在の対象から計算した識別。例: プロジェクトのコンパイル済みモジュールと成果物から計算した値
* `k` — 識別の種類。例: 仕様
* `v` — その種類の識別の値。例: `sha256:7a…` -/
theorem corresponds_iff (saved current : Identities) :
    correspondence saved current = .corresponds ↔
      ∀ k, ∃ v, v ≠ "" ∧ saved k = some v ∧ current k = some v := by
  have key : correspondence saved current = .corresponds ↔
      ∀ k, compare (saved k) (current k) = .equal := by
    unfold correspondence
    constructor
    · intro h k
      split at h
      · cases h
      · rename_i hd
        split at h
        · cases h
        · rename_i hm
          simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hd hm
          cases hc : compare (saved k) (current k)
          · rfl
          · exact absurd hc (hd k (Kind.mem_all k))
          · exact absurd hc (hm k (Kind.mem_all k))
    · intro h
      simp [h]
  rw [key]
  exact forall_congr' fun k => compare_equal_iff _ _

/-- 題名: 「再検証が必要」と判定されるのは、両方にある空でない識別のうち値の違うものがあるとき、かつそのときに限る

**Re-verification is asked for exactly when two identifications of the same kind that are
both present and not empty differ.**

**「再検証が必要」と判定されるのは、両方にある空でない識別のうち、値の違うものがあるとき、かつそのときに限る。**
識別が無いことだけを理由に「再検証が必要」とは言わない。

変数:
* `saved` — 保存した結果が記録している識別。例: 実装 `sha256:c1…`
* `current` — 現在の対象から計算した識別。例: 実装 `sha256:d4…`
* `k` — 違いのある識別の種類。例: 実装
* `v` — 保存した結果の値。例: `sha256:c1…`
* `w` — 現在の対象の値。例: `sha256:d4…` -/
theorem needsReverification_iff (saved current : Identities) :
    correspondence saved current = .needsReverification ↔
      ∃ k v w, v ≠ "" ∧ w ≠ "" ∧ v ≠ w ∧ saved k = some v ∧ current k = some w := by
  have key : correspondence saved current = .needsReverification ↔
      ∃ k, compare (saved k) (current k) = .different := by
    unfold correspondence
    constructor
    · intro h
      split at h
      · rename_i hd
        obtain ⟨k, _, hk⟩ := List.any_eq_true.1 hd
        exact ⟨k, by simpa using hk⟩
      · split at h <;> cases h
    · rintro ⟨k, hk⟩
      have : (Kind.all.any fun k => compare (saved k) (current k) == .different) = true :=
        List.any_eq_true.2 ⟨k, Kind.mem_all k, by simp [hk]⟩
      simp [this]
  rw [key]
  exact exists_congr fun k => compare_different_iff _ _

/-- 題名: 保存した結果か現在の対象のどちらかに無い識別が 1 つでもあれば、「一致する」とは判定されない

**An identification that is missing on either side never gives "corresponds".**

**どちらかに無い識別が 1 つでもあれば、「一致する」とは判定されない。**

変数:
* `saved` — 保存した結果が記録している識別。例: 仕様 `sha256:7a…`、実装 `sha256:c1…` など
* `current` — 現在の対象から計算した識別。例: 成果物が与えられず、実装の識別が無いもの
* `k` — 無い識別の種類。例: 実装 -/
theorem missing_not_corresponds (saved current : Identities) (k : Kind)
    (h : saved k = none ∨ current k = none) : correspondence saved current ≠ .corresponds := by
  intro hc
  obtain ⟨v, _, hs, hcur⟩ := (corresponds_iff saved current).1 hc k
  rcases h with h | h
  · rw [h] at hs; cases hs
  · rw [h] at hcur; cases hcur

/-- 題名: 検証のコマンドには保存した結果を読む場所を指すオプションが無く、結果の保存先も読む場所に入らない

**No option of `verify` names a saved result to read.** A fact of the command line only:
the option that names saved results (`results`) is not an option of `verify`, and neither it
nor the option of the place `verify` saves into (`save-result`) is among the options whose
places `verify` reads (`Effects.reads`). It says nothing about places on the disk: that a
saved result is not part of what `verify` reads is the design stated in the module text (no
field of `Verify.Input`, the refusal of a place to save into inside the sources), not this
theorem.

**`verify` には、保存した検証結果を読む場所を指すオプションが無い。** コマンドラインについての事実だけを
述べる: 保存した結果の場所を指すオプション（`results`）は `verify` のオプションではなく、それも、結果を
保存する場所のオプション（`save-result`）も、`verify` が読む場所を指すオプションには入らない。ディスク上の
場所については何も述べない。保存した結果が検証の入力にならないことは、設計による（検証の入力に、その
項目が無いこと。保存先がソースの中なら断ること）。 -/
theorem no_input_of_verify :
    Cli.Opt.results ∉ Cli.Operation.verify.allowed ∧
      Cli.Opt.saveResult ∉ Effects.reads .verify ∧ Cli.Opt.results ∉ Effects.reads .verify := by
  decide

/-! ## The implementation, as the compiled artifacts give it -/

/-- One node of the closure, as the compiled artifacts give it.

意味: 依存閉包のノード 1 つ。完全な名前、種別、宣言された依存先、コンパイル済みの SQL（成果物に書かれた
まま）、定義の識別。 -/
structure Node where
  name : String
  kind : String
  dependencies : List String
  sql : String
  definitionDigest : String
  deriving DecidableEq, Repr

/-- The implementation of a target: the closure in dependency order and the external tables
it reads.

意味: 対象の実装。依存の順に並べた依存閉包のノードと、閉包が読む外部入力テーブル。 -/
structure Implementation where
  target : String
  nodes : List Node
  inputTables : List String
  deriving DecidableEq, Repr

/-- **The implementation of the target in the compiled artifacts**, from the reading alone
(`Adapter.readAnswer`): no SQL is analysed and nothing is proved. Saving a result and
comparing a saved one with the present artifacts use this same function. `error`: why
there is none.

意味: 成果物から読み取った、対象の実装。`read` の読み取りだけから作る。SQL の解析も、証明の検査もしない。
検証結果を保存するときと、保存した結果を現在の成果物と比べるときに、この同じ定義を使う。プログラムが作るテーブルでは、SQL の代わりに、
プログラムと、その入力の設定を書いた JSON を載せる。 -/
def implementationOf (sha : String → String) (i : Adapter.ReadInput) :
    Except String Implementation :=
  let answer := Adapter.readAnswer i
  match answer.outcome, answer.report.bind fun r => r.target.map fun t => (r, t) with
  | .delivered, some (r, t) => do
    let nodes ← t.closure.mapM fun n =>
      match r.reading.extraction.content.nodes.find? (·.name == n) with
      | none => Except.error ("the node " ++ n ++ " of the closure is not in the artifacts")
      | some x =>
        match x.compiledSql.orElse fun _ => x.external with
        | none => Except.error ("the node " ++ n ++ " has no compiled SQL")
        | some sql => Except.ok
            { name := x.name, kind := Adapter.kindName x.kind, dependencies := x.declaredDeps
              sql, definitionDigest := sha x.identityText }
    pure { target := t.name, nodes, inputTables := t.sources }
  | .delivered, none => .error "the compiled artifacts were read and give no dependency closure of the target"
  | o, _ => .error ("the compiled artifacts could not be read for the target (`flowtract read` with the same options ends with exit code " ++
      toString (Cli.exitCode o) ++ " and says why)")

/-- 意味: SQL を行の並びにしたもの。改行で分け、ほかの文字はそのまま残す。 -/
def sqlLines (sql : String) : List String := sql.splitOn "\n"

def Node.toJson (n : Node) : Json :=
  .obj [("node", .str n.name), ("kind", .str n.kind), ("definitionDigest", .str n.definitionDigest),
    ("dependencies", strs n.dependencies), ("sql", strs (sqlLines n.sql))]

def Implementation.toJson (x : Implementation) : Json :=
  .obj [("target", .str x.target), ("inputTables", strs x.inputTables),
    ("closure", .arr (x.nodes.map Node.toJson))]

/-- 意味: 実装の木。対象、外部入力テーブル、ノードごとの名前・種別・定義の識別・依存先・SQL。 -/
def Implementation.tree (x : Implementation) : Tree :=
  .node [.str x.target, Tree.ofList .str x.inputTables,
    Tree.ofList (fun n : Node => .node [.str n.name, .str n.kind, .str n.definitionDigest,
      Tree.ofList .str n.dependencies, .str n.sql]) x.nodes]

theorem Implementation.tree_inj {x y : Implementation} (h : x.tree = y.tree) : x = y := by
  have hs : ∀ a b : String, Tree.str a = Tree.str b ↔ a = b := fun a b => by simp
  have hn : ∀ a b : Node, (Tree.node [.str a.name, .str a.kind, .str a.definitionDigest,
      Tree.ofList .str a.dependencies, .str a.sql]) = .node [.str b.name, .str b.kind,
      .str b.definitionDigest, Tree.ofList .str b.dependencies, .str b.sql] ↔ a = b := by
    intro a b
    cases a; cases b
    simp [Tree.ofList_inj hs]
    grind
  cases x; cases y
  simp [Implementation.tree, Tree.ofList_inj hs, Tree.ofList_inj hn] at h
  simp [h]

/-- The identification of an implementation: the hash of its tree, so of everything the
saved result shows of it (the SQL included).

意味: 実装の識別。実装の全体（ノードの名前、種別、依存先、SQL、外部入力テーブル）の要約値。
保存した結果が表示する SQL は、この値が覆う。 -/
def Implementation.digest (sha : ByteArray → String) (x : Implementation) : String :=
  x.tree.identity sha

/-! ## The sources, as `verify` copied them -/

/-- **One source file**: where it lies (`project`, or `package NAME` for a package the
project requires by a local path whose directory is not inside the project), its path below
that directory with `/`, and the SHA-256 of its bytes. No absolute path.

意味: ソースファイル 1 つ。置き場所（プロジェクトなら `project`、プロジェクトの外にあるローカルの
パッケージなら `package 名前`）、そのディレクトリからのパス（区切りは `/`）、中身の SHA-256。
絶対パスは持たない。 -/
structure SourceFile where
  place : String
  path : String
  sha256 : String
  deriving DecidableEq, Repr

def sourcesJson (xs : List SourceFile) : Json :=
  .arr (xs.map fun f => .obj [("place", .str f.place), ("path", .str f.path), ("sha256", .str f.sha256)])

/-- 意味: Lean のソースファイルか（名前が `.lean` で終わる）。 -/
def leanSource (f : SourceFile) : Bool := f.path.endsWith ".lean"

/-- 意味: プロジェクトの設定ファイル `flowtract.toml` か。それが挙げる要件体系・証拠・スキーマは、内容で比べる。 -/
def settingsFile (f : SourceFile) : Bool := f.place == "project" && f.path == "flowtract.toml"

/-- 意味: 一覧のうち、Lean のソース。 -/
def leanSources (xs : List SourceFile) : List SourceFile := xs.filter leanSource

/-- **The files that are compared by their bytes**: those that are no Lean source, the settings of
the project apart.

意味: 中身のバイト列で比べるファイル。Lean のソースでないもの（`flowtract.toml` を除く）。Lean のコードが
コンパイル中に読むかどうかは分からないので、違いを見過ごさない。 -/
def otherFiles (xs : List SourceFile) : List SourceFile :=
  xs.filter fun f => !leanSource f && !settingsFile f

def filesTree (xs : List SourceFile) : Tree :=
  Tree.ofList (fun f : SourceFile => .node [.str f.place, .str f.path, .str f.sha256]) xs

theorem filesTree_inj {xs ys : List SourceFile} (h : filesTree xs = filesTree ys) : xs = ys := by
  refine (Tree.ofList_inj ?_).1 h
  intro a b
  cases a; cases b
  simp

/-- **The identification of the files that are not Lean sources**: the hash of the list of
`otherFiles` (places, paths and contents, in the order given: the shell sorts it). A file that was
changed, added, removed or moved changes the list.

意味: Lean のソースでないファイルの識別。その一覧（置き場所、パス、中身のハッシュ値）の要約値。変更、追加、
削除、移動のどれでも、一覧が変わる。 -/
def filesDigest (sha : ByteArray → String) (xs : List SourceFile) : String :=
  (filesTree (otherFiles xs)).identity sha

def sourceIn (j : Json) : Option SourceFile :=
  if j.keys.length == 3 && ["place", "path", "sha256"].all j.keys.contains then do
    pure { place := ← j.getStr? "place", path := ← j.getStr? "path", sha256 := ← j.getStr? "sha256" }
  else none

/-- The source files a document lists. -/
def sourcesIn (j : Json) : Option (List SourceFile) := do
  (← (← j.get? "sources").items?).mapM sourceIn

/-! ## The object, as it is identified -/

/-- **The object of a verification, as far as it is compared**: per kind the thing itself or why it
is not available. The one form in which the run that saves a result and `docs`, which compares it,
describe what they are about; `Object.current` gives the identifications of both.

意味: 比べる範囲での、検証の対象。種類ごとに、そのもの、または、無い理由。結果を保存する検証も、保存した結果と
現在の対象を比べる `docs` も、この形で対象を述べ、識別は `Object.current` だけで求める。 -/
structure Object where
  configuration : Except String String
  /-- 意味: プロジェクトとローカルのパッケージのファイルの一覧（Lean のソースを含む）。 -/
  files : Except String (List SourceFile)
  specification : Except String (List Spec.ConstInfo × Spec.System)
  schemas : Except String String
  contracts : Except String String
  implementation : Except String Implementation
  proofs : Except String String
  projectSemantics : Except String String
  toolSemantics : Except String String
  /-- 意味: ツールが証明を受理し、検証を成立と認める規則の識別。 -/
  acceptance : Except String String
  analyzer : Except String String

/-- One identification of the present object per kind: the value, or why there is none.

意味: 現在の対象の識別。種類ごとに、値、または、無い理由。 -/
abbrev Current := Kind → Except String String

def Current.identities (c : Current) : Identities := fun k => (c k).toOption

/-- The reason when a constant the requirement system names has no content identity. -/
def noSpecificationText : String :=
  "the content of a statement or an assumption the requirement system names could not be identified from the compiled project"

/-- **The fixed statements of what a verification trusts**, as a result carries them. The notice to the reader is
not among them: it bears on no proof.

意味: 検証が信頼しているもの（信頼境界）を述べる、結果に添える決まった文。読み手への注意は、証明に関わらないので入らない。 -/
structure Statements where
  trustBoundary : List String
  deriving DecidableEq, Repr

/-- 意味: 決まった文の木。 -/
def Statements.tree (x : Statements) : Tree :=
  .node [Tree.ofList .str x.trustBoundary]

theorem Statements.tree_inj {x y : Statements} (h : x.tree = y.tree) : x = y := by
  have hs : ∀ a b : String, Tree.str a = Tree.str b ↔ a = b := fun a b => by simp
  cases x; cases y
  simp [Statements.tree, Tree.ofList_inj hs] at h
  simp [h]

/-- 意味: 決まった文の識別。文の全体（順序を含む）の要約値。 -/
def Statements.digest (sha : ByteArray → String) (x : Statements) : String := x.tree.identity sha

/-- What a reader of a saved result must know; written into every document.

意味: 保存した検証結果の読み手が知っておくべきこと。どの文書にも書く。 -/
def notice : List String :=
  ["This is a record of one verification, written by `flowtract verify --save-result` for review. It is not a verification: whether it is about the present specification, implementation and proofs is only said by a comparison (`flowtract docs --results`), as of the moment that comparison is made.",
   "It is never a ground of a verification: `flowtract verify` takes no saved result and proves every proposition again.",
   "It proves nothing about who wrote it: anybody can write a file of this form. To check its claims, run `flowtract verify` again on the specification, the compiled artifacts and the proofs.",
   "It contains the compiled SQL of the target and of its dependency closure with every literal, the names of tables and columns, the texts of the requirements, the names of the nodes of the project that were not analysed, the names of the external functions and models it calls and, if there are any, the data of counterexamples (input rows and assumed answers of external processing). These can be confidential. Whether the file is kept in a repository, shared or published is decided by whoever saves it."]

/-- 意味: この版の Flowtract が結果に添える、決まった文。 -/
def Statements.present : Statements :=
  { trustBoundary := Translate.trustStatements ++ trustStatements }

/-- 意味: 対象の識別。種類ごとに、値、または、無い理由。決まった文の識別は、対象によらず、この版の文から計算する。 -/
def Object.current (sha : ByteArray → String) (o : Object) : Current
  | .configuration => o.configuration
  | .otherFiles => o.files.map (filesDigest sha)
  | .specification => o.specification.bind fun x =>
      (Spec.specificationIdentity sha x.1 x.2).elim (.error noSpecificationText) .ok
  | .schemas => o.schemas
  | .contracts => o.contracts
  | .implementation => o.implementation.map (Implementation.digest sha)
  | .proofs => o.proofs
  | .projectSemantics => o.projectSemantics
  | .toolSemantics => o.toolSemantics
  | .acceptance => o.acceptance
  | .analyzer => o.analyzer
  | .statements => .ok (Statements.present.digest sha)

/-! ### Sources that can read a file while they are compiled -/

/-- **The words by which a Lean source can read a file while it is compiled**: the elaborators that
read files, the names of `IO` (reading, processes), the ways to run code at compile time and to
write an elaborator, and the ways to run code that Lean does not see. The names below `IO`
(`IO.FS`, `IO.Process`, `readFile`, ...) are not listed: a source cannot use them without writing
`IO` itself, also after `open`, and some of them are ordinary words of titles and comments.

意味: Lean のソースが、コンパイル中にファイルを読む手段になりうる語。`IO` の下の名前（`IO.Process` など）は、
`IO` を書かずには使えないので挙げない（題名や注釈にふつうに現れる語もある）。ファイルを読む構文（`include_str` など）、
`IO` の名前、コンパイル中にコードを実行する構文、elaborator を書くための名前、外部のコードを呼ぶ指定。 -/
def readingWords : List String :=
  ["include_str", "include_bytes", "includeStr", "includeBytes", "elabIncludeStr", "elabIncludeBytes",
   "IO", "EIO", "BaseIO", "FilePath",
   "#eval", "#eval!", "run_cmd", "run_elab", "run_meta", "run_tac", "run_io", "by_elab",
   "elab", "elab_rules", "term_elab", "command_elab", "Elab", "TermElabM", "CommandElabM", "TacticM",
   "MetaM", "CoreM", "AttrM", "simproc", "dsimproc", "simproc_decl", "dsimproc_decl",
   "initialize", "builtin_initialize", "evalDecl", "evalConst", "evalConstCheck", "evalExpr",
   -- (two words are put together here, because the check of this specification forbids them in its sources)
   "extern", "implemented" ++ "_by", "un" ++ "safe", "bv_check", "load_dynlib"]

/-- 意味: 語を作る文字か（英数字、`_`、`#`、`!`、`?`、`'`）。`.` は語を分ける。 -/
def wordChar (c : Char) : Bool := c.isAlphanum || "_#!?'".contains c

/-- 意味: 文字の並びを語に分ける。 -/
def wordsOf (text : String) : List String :=
  (text.splitToList fun c => !wordChar c).filter (· != "")

/-- 意味: ソースの中の、ファイルを読む手段になりうる最初の語。無ければ「なし」。 -/
def readingWord (text : String) : Option String :=
  (wordsOf text).find? readingWords.contains

/-- 意味: 一覧のうち、内容で比べず、コンパイルした結果によって比べるファイル（Lean のソースと `flowtract.toml`）。 -/
def viaCompiled (xs : List SourceFile) : List SourceFile :=
  xs.filter fun f => leanSource f || settingsFile f

/-- **Why a present Lean source may read a file while it is compiled**: its text is not known
(`texts` has none with its place, path and SHA-256), or it has a word of `readingWords`. `none`: it
can read none.

意味: 現在の Lean のソース 1 つが、コンパイル中にファイルを読むかもしれない理由。内容が分からないか、
`readingWords` の語を含むとき。読まないと言えれば「なし」。 -/
def mayRead (texts : List (SourceFile × String)) (f : SourceFile) : Option String :=
  match texts.lookup f with
  | none => some (f.path ++ " (" ++ f.place ++ "): its content could not be read as text")
  | some t => (readingWord t).map fun w => f.path ++ " (" ++ f.place ++ "): " ++ w

/-- **Whether no source can read a file while it is compiled**, over all present Lean sources of the
project and of the packages required by a local path.

意味: 現在の Lean のソースのどれも、コンパイル中にファイルを読まないと言えるか。 -/
def readsNothing (texts : List (SourceFile × String)) (now : List SourceFile) : Bool :=
  (leanSources now).all fun f => (mayRead texts f).isNone

/-- The reason when a changed source may have been read as a text. -/
def mayReadText (texts : List (SourceFile × String)) (now : List SourceFile) : String :=
  "a Lean source or flowtract.toml is not the one this result was saved for, and a source of the project can read files while it is compiled (" ++
    ((leanSources now).findSome? (mayRead texts)).getD "" ++
    "): lake does not see that such a file changed, so what the compiled project says cannot be matched with the present files. Run `flowtract verify` again, which compiles everything from its sources"

/-- **What the shell found out about the compiled modules it reads**, each `ok` or why it does not hold or
is not known. The comparison of directories and of files is made on the real file system (a trust boundary).

意味: カタログと照合が読むコンパイル済みのモジュールについて、シェルが確かめた 3 つの事実。どれも、成り立つか、
成り立たない（または分からない）理由。

* `upToDate` — `lake` が、自分のコンパイル済みのモジュールは現在のソースについて最新だと答えた。
* `directories` — 読んだ場所は、どれも、`lake` がコンパイルの結果を置く場所で、同じモジュールが 2 か所に無い。
* `unchanged` — `lake` に尋ねる前から読み終えるまで、読むファイルは変わっていない。

例: `flowtract.toml` の `lib` が、以前のコンパイル結果の写しを指していると、`directories` が成り立たない。 -/
structure Compiled where
  upToDate : Except String Unit
  directories : Except String Unit
  unchanged : Except String Unit

/-- 意味: 3 つの事実がすべて成り立つか。そうでなければ、最初の理由。 -/
def Compiled.known (c : Compiled) : Except String Unit :=
  match c.upToDate, c.directories, c.unchanged with
  | .ok _, .ok _, r => r
  | .ok _, .error why, _ => .error why
  | .error why, _, _ => .error why

private theorem Compiled.known_ok {c : Compiled} (h : c.known = .ok ()) :
    c.upToDate = .ok () ∧ c.directories = .ok () ∧ c.unchanged = .ok () := by
  rcases c with ⟨_ | _, _ | _, r⟩ <;> simp_all [Compiled.known]

/-- **Whether the compiled project is known to be the one of the present files**: the modules read are the
ones `lake` compiles, `lake` said that they are up to date with the present sources, and nothing changed
meanwhile (`Compiled`); and
that answer can be relied on, because the Lean sources and `flowtract.toml` are those the saved
result recorded, byte for byte, or no source can read a file while it is compiled.

Equal sources alone are not enough: `verify` compiles the present sources in an area of its own, so
the project as the user has it compiled can be older than the sources a result was saved for.

意味: コンパイル済みのプロジェクトが、現在のファイルのものだと分かっているか。読んだモジュールが `lake` の
コンパイルしたもので、最新であると `lake` が答え、その間にファイルが変わらず、しかも、その答えに頼れるとき。頼れるのは、Lean のソースと `flowtract.toml` が、保存した
結果が記録したものとバイト単位で同じときか、どのソースもコンパイル中にファイルを読まないと言えるときである。
そうでなければ、その理由。

例: 題名だけを書き換えてコンパイルした普通のプロジェクトでは、分かっている。ソースを書き換えて `verify` で
検証しただけで、利用者のプロジェクトをコンパイルし直していなければ、ソースが記録と同じでも、分かっていることには
ならない。 -/
def compiledIsPresent (saved : List SourceFile) (files : Except String (List SourceFile))
    (texts : List (SourceFile × String)) (compiled : Compiled) : Except String Unit :=
  match files with
  | .error why => .error why
  | .ok now =>
    if viaCompiled saved = viaCompiled now ∨ readsNothing texts now = true then compiled.known
    else .error (mayReadText texts now)

/-- **The present object with what was computed from the compiled project only if that is the
compilation of the present sources**; otherwise the reason why it is not used.

意味: コンパイル済みのプロジェクトから求めた内容（仕様、スキーマ、契約、証明、意味論）を、それが現在のソースの
ものだと分かっているときだけ使い、分かっていなければ、使わない理由に置き換えた対象。 -/
def Object.gate (o : Object) (known : Except String Unit) : Object :=
  match known with
  | .ok _ => o
  | .error why =>
    { o with specification := .error why, schemas := .error why, contracts := .error why, proofs := .error why
             projectSemantics := .error why }

private theorem gate_ok {sha : ByteArray → String} {saved : Identities} {o : Object}
    {k : Except String Unit}
    (h : correspondence saved ((o.gate k).current sha).identities = .corresponds) : k = .ok () := by
  obtain ⟨v, -, -, hv⟩ := (corresponds_iff _ _).1 h .proofs
  cases k with
  | error why => simp [Current.identities, Object.gate, Object.current, Except.toOption] at hv
  | ok _ => rfl

/-- 題名: 「一致する」と判定されるのは、コンパイル済みのプロジェクトが現在のファイルのものだと分かっているときだけである

**A saved result never corresponds through a compiled project that may be older than its
sources, or that read a file nobody tracks.**

**「一致する」と判定されるなら、コンパイル済みのモジュールが最新であると `lake` が答え、読んだ場所は `lake` が
コンパイルの結果を置く場所で、その間に読むファイルは変わっていない。** そのうえ、現在のファイルの一覧が分かっていて、現在の Lean のソースと `flowtract.toml` が、記録されたものとバイト単位で同じで
あるか、どのソースもコンパイル中にファイルを読まないと言える。

変数:
* `sha` — バイト列を要約値にする関数。例: SHA-256
* `saved` — 保存した結果が記録している識別
* `o` — 現在の対象
* `was` — 保存した結果が記録したファイルの一覧
* `texts` — 現在の Lean のソースの内容
* `compiled` — コンパイル済みのモジュールについて確かめた事実（最新か、読んだ場所、読む間の変更） -/
theorem corresponds_compiled (sha : ByteArray → String) (saved : Identities) (o : Object)
    (was : List SourceFile) (texts : List (SourceFile × String)) (compiled : Compiled)
    (h : correspondence saved
      ((o.gate (compiledIsPresent was o.files texts compiled)).current sha).identities = .corresponds) :
    compiled.upToDate = .ok () ∧ compiled.directories = .ok () ∧ compiled.unchanged = .ok () ∧ ∃ now, o.files = .ok now ∧
      (viaCompiled was = viaCompiled now ∨ readsNothing texts now = true) := by
  have hk := gate_ok h
  unfold compiledIsPresent at hk
  split at hk
  · cases hk
  · rename_i now hf
    split at hk
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := Compiled.known_ok hk
      exact ⟨h1, h2, h3, now, hf, hc⟩
    · cases hk

/-- 題名: Lean のソースか `flowtract.toml` が保存したときと違い、ファイルを読むかもしれないソースがあれば、`lake` がどう答えても「一致する」とは判定されない

**A changed source that another one may have read as a text never gives "corresponds"**: whatever
the identifications computed from the compiled project say and whatever `lake` answers.

**Lean のソースまたは `flowtract.toml` に違いがあり、現在のソースの中に、コンパイル中にファイルを読むかも
しれないものがあれば、「一致する」とは判定されない。** 別のソースを文字として読むモジュールは、`lake build` では
コンパイルし直されない。その古い内容によって、以前の証明が現在のものとして示されることは無い。

変数:
* `sha` — バイト列を要約値にする関数。例: SHA-256
* `saved` — 保存した結果が記録している識別
* `o` — 現在の対象
* `was` — 保存した結果が記録したファイルの一覧
* `now` — 現在のファイルの一覧。例: `include_str` で読まれる Lean のソースを書き換えたもの
* `texts` — 現在の Lean のソースの内容
* `compiled` — コンパイル済みのモジュールについて確かめた事実。例: 3 つとも成り立つ -/
theorem reading_not_corresponds (sha : ByteArray → String) (saved : Identities) (o : Object)
    (was now : List SourceFile) (texts : List (SourceFile × String)) (compiled : Compiled)
    (hf : o.files = .ok now) (hd : viaCompiled was ≠ viaCompiled now)
    (hr : readsNothing texts now = false) :
    correspondence saved
      ((o.gate (compiledIsPresent was o.files texts compiled)).current sha).identities ≠ .corresponds := by
  intro h
  obtain ⟨-, -, -, now', h1, h2⟩ := corresponds_compiled sha saved o was texts compiled h
  rw [hf] at h1
  cases h1
  rcases h2 with h2 | h2
  · exact hd h2
  · rw [hr] at h2; cases h2

/-- 意味: 対象のうち、木にして要約する 3 つ（仕様、実装、Lean のソースでないファイル）のバイト列。 -/
def Object.hashed (o : Object) : List ByteArray :=
  (o.specification.toOption.map fun x => (Spec.specificationTree x.1 x.2).bytes).toList ++
    (o.implementation.toOption.map fun x => x.tree.bytes).toList ++
    (o.files.toOption.map fun x => (filesTree (otherFiles x)).bytes).toList

private theorem toOption_some {α : Type} {e : Except String α} {v : α} (h : e.toOption = some v) :
    e = .ok v := by
  cases e with
  | error _ => cases h
  | ok _ => simp only [Except.toOption, Option.some.injEq] at h; rw [h]

/-- 題名: 2 つの対象が「一致する」なら、要約関数が衝突しない限り、仕様は命題のある条件について表示用の情報を除いて同じで、実装、Lean のソースでないファイル、スキーマ・契約・証明・意味論・受理の規則・解析器の識別も同じである

**What "corresponds" means about the two objects.** Let the identifications of the saved result be
those of the object `a` and the present ones those of `b`. If they correspond, then, unless the
hash collides on two of the byte strings concerned: the requirement systems are the same up to
their display data and their conditions without a proposition, with the same content of every statement and assumption they name; the
implementations are the same (every node with its SQL, kind and dependencies, the input tables);
the files that are no Lean sources are the same; and the framework, dialect and engine, the
declared schemas, the contracts, the proofs, the semantics of the project and of the tool, the rules of acceptance and the analyzer
are equal as identified. (The trust statements are compared too; they belong to the version of Flowtract and not
to the object.) So leaving out titles and texts opens no way by which the result of one
object is shown as the result of another. The verdict of a verification is the same for
requirement systems that differ in their display data only (`Verify.outcome_same_without_display`).

**「一致する」と判定された 2 つの対象は、要約関数が衝突しない限り、題名や説明などの表示用の情報と、命題の無い条件を除いて同じ
要件体系（文と前提の内容を含む）、同じ実装、同じ「Lean のソースでないファイル」を持ち、フレームワークなどの構成、
スキーマ、契約、証明、プロジェクトとツールの意味論、ツールの受理の規則、解析器の識別も同じである。** 題名や説明を比べないことによって、別の
対象の結果が現在の対象の結果として示されることは無い。

変数:
* `sha` — バイト列を要約値にする関数。例: SHA-256
* `a` — 結果を保存した検証の対象
* `b` — 現在の対象 -/
theorem corresponds_same_object (sha : ByteArray → String) (a b : Object)
    (hcoll : ∀ x ∈ a.hashed, ∀ y ∈ b.hashed, sha x = sha y → x = y)
    (h : correspondence (a.current sha).identities (b.current sha).identities = .corresponds) :
    (∃ x y, a.specification = .ok x ∧ b.specification = .ok y ∧
        x.2.formalized.withoutDisplay = y.2.formalized.withoutDisplay ∧ x.2.refs x.1 = y.2.refs y.1) ∧
      (∃ x, a.implementation = .ok x ∧ b.implementation = .ok x) ∧
      (∃ x y, a.files = .ok x ∧ b.files = .ok y ∧ otherFiles x = otherFiles y) ∧
      ∀ k ∈ [Kind.configuration, .schemas, .contracts, .proofs, .projectSemantics, .toolSemantics, .acceptance, .analyzer],
        ∃ v, a.current sha k = .ok v ∧ b.current sha k = .ok v := by
  have key : ∀ k, ∃ v, a.current sha k = .ok v ∧ b.current sha k = .ok v := fun k => by
    obtain ⟨v, -, h1, h2⟩ := (corresponds_iff _ _).1 h k
    exact ⟨v, toOption_some h1, toOption_some h2⟩
  refine ⟨?_, ?_, ?_, fun k _ => key k⟩
  · obtain ⟨v, h1, h2⟩ := key .specification
    simp only [Object.current] at h1 h2
    cases ha : a.specification with
    | error _ => rw [ha] at h1; cases h1
    | ok x =>
      cases hb : b.specification with
      | error _ => rw [hb] at h2; cases h2
      | ok y =>
        rw [ha] at h1; rw [hb] at h2
        simp only [Except.bind] at h1 h2
        cases hx : Spec.specificationIdentity sha x.1 x.2 with
        | none => rw [hx] at h1; cases h1
        | some vx =>
          cases hy : Spec.specificationIdentity sha y.1 y.2 with
          | none => rw [hy] at h2; cases h2
          | some vy =>
            rw [hx] at h1; rw [hy] at h2
            simp only [Option.elim, Except.ok.injEq] at h1 h2
            subst h1
            subst h2
            refine ⟨x, y, rfl, rfl, Spec.specificationIdentity_same sha x.1 y.1 x.2 y.2 _
              (hcoll _ ?_ _ ?_) hx hy⟩
            · simp [Object.hashed, ha, Except.toOption]
            · simp [Object.hashed, hb, Except.toOption]
  · obtain ⟨v, h1, h2⟩ := key .implementation
    simp only [Object.current] at h1 h2
    cases ha : a.implementation with
    | error _ => rw [ha] at h1; cases h1
    | ok x =>
      cases hb : b.implementation with
      | error _ => rw [hb] at h2; cases h2
      | ok y =>
        rw [ha] at h1; rw [hb] at h2
        simp only [Except.map, Except.ok.injEq] at h1 h2
        have : x = y := Implementation.tree_inj (Tree.identity_inj
          (hcoll _ (by simp [Object.hashed, ha, Except.toOption]) _
            (by simp [Object.hashed, hb, Except.toOption])) (h1.trans h2.symm))
        exact ⟨x, rfl, by rw [this]⟩
  · obtain ⟨v, h1, h2⟩ := key .otherFiles
    simp only [Object.current] at h1 h2
    cases ha : a.files with
    | error _ => rw [ha] at h1; cases h1
    | ok x =>
      cases hb : b.files with
      | error _ => rw [hb] at h2; cases h2
      | ok y =>
        rw [ha] at h1; rw [hb] at h2
        simp only [Except.map, Except.ok.injEq] at h1 h2
        exact ⟨x, y, rfl, rfl, filesTree_inj (Tree.identity_inj
          (hcoll _ (by simp [Object.hashed, ha, Except.toOption]) _
            (by simp [Object.hashed, hb, Except.toOption])) (h1.trans h2.symm))⟩

/-- 題名: Lean のソースでないファイルが保存したときと違えば、要約関数が衝突しない限り、ほかの識別によらず「再検証が必要」と判定される

**A difference of a file that is no Lean source is never passed over**: when the files the saved
result recorded and the present ones differ (a changed, added, removed or moved file), the saved
result needs re-verification, whatever the other identifications say, unless the hash collides on
the two lists.

**Lean のソースでないファイル（`flowtract.toml` を除く）に、変更、追加、削除、移動が 1 つでもあれば、ほかの識別が
どうであっても「再検証が必要」と判定される。** Lean のコードがコンパイル中に読むかもしれないファイルの違いを、
見過ごさない。

変数:
* `sha` — バイト列を要約値にする関数。例: SHA-256
* `saved` — 保存した結果が記録している識別
* `current` — 現在の対象から計算した識別
* `a` — 保存した結果のファイルの一覧
* `b` — 現在のファイルの一覧。例: `include_str` で読む文書を書き換えたもの -/
theorem files_differ (sha : ByteArray → String) (saved current : Identities)
    (a b : List SourceFile) (ha : saved .otherFiles = some (filesDigest sha a))
    (hb : current .otherFiles = some (filesDigest sha b))
    (hcoll : sha (filesTree (otherFiles a)).bytes = sha (filesTree (otherFiles b)).bytes →
      (filesTree (otherFiles a)).bytes = (filesTree (otherFiles b)).bytes)
    (hd : otherFiles a ≠ otherFiles b) :
    correspondence saved current = .needsReverification :=
  (needsReverification_iff saved current).2
    ⟨.otherFiles, _, _, Tree.identity_ne _ _, Tree.identity_ne _ _,
      fun he => hd (filesTree_inj (Tree.identity_inj hcoll he)), ha, hb⟩

/-! ## The document -/

/-- 意味: 契約の識別。定数があれば、その文書の要約値。無ければ、契約が宣言されていないことを述べる文。 -/
def contractsIdentity : Option String → String
  | some sha => sha
  | none => "no contracts declared"

/-- The identification of the analyzer this version is pinned to. -/
def analyzerIdentity : String :=
  GoogleSql.Analyzer.pinned.moduleSha256 ++ " " ++ GoogleSql.Analyzer.pinned.descriptorSha256

def configurationIdentity (framework dialect engine : String) : String :=
  framework ++ ", " ++ dialect ++ ", " ++ engine

def identitiesJson (x : Identities) : Json :=
  .obj (Kind.recorded.map fun k => (k.name, optStr (x k)))

/-- The identifications a document states. -/
def identitiesIn (j : Json) : Identities := fun k => j.getStr? k.name

/-- **What is written is what is read back**: the identifications in the document are those
of the result. That of the fixed statements is not written: it is computed from the statements in the document.

**文書に書いた識別は、読み戻した識別と同じである。** 決まった文の識別だけは書かれず、文書にある文から計算する。

変数:
* `x` — 保存する結果の識別。例: 仕様 `sha256:7a…`、証明は「なし」
* `k` — 識別の種類。例: 仕様 -/
theorem identities_written (x : Identities) (k : Kind) (hk : k ≠ .statements) : identitiesIn (identitiesJson x) k = x k := by
  have h : ∀ o : Option String, (optStr o).str? = o := by intro o; cases o <;> rfl
  cases k <;> first | exact absurd rfl hk | exact h _

/-- The warning printed when a result is saved.

意味: 検証結果を保存したときに表示する警告。 -/
def confidentialityWarning : String :=
  "the saved result contains the compiled SQL of the target and of its dependency closure with every literal, table and column names, requirement texts, the names of nodes that were not analysed, the names of external functions and models and the data of counterexamples; these can be confidential, and whether the file is committed, shared or published is your decision"

/-- The nodes of the project outside the closure that the reading does not support, as they
are saved: their name and the feature. What the project declares there — it can be SQL of
processing that has nothing to do with the target — is in the report and is not saved.

意味: 保存する「解析していないノード」の一覧。依存閉包の外にあって対応していないノードの、名前と機能の名前
だけを書く。そこに宣言された内容（対象と関係のない処理の SQL を含みうる）は、報告にはあるが、保存しない。 -/
def notAnalysedJson (i : Input) : Json :=
  .arr (i.translation.notAnalysed.map fun f => .obj [("node", .str f.1), ("feature", .str f.2.1)])

/-- **The saved result.** `x`: the implementation read from the artifacts of the run; `ids`:
the identifications of the run. `none`: the implementation is not the one the run was
about (another list of nodes or another definition of one).

意味: 保存する検証結果の文書の項目の並び。報告（`reportJson`）と同じ結果の項目に、比べるための識別、来歴、
依存閉包のノードごとのコンパイル済みの SQL と依存先、`verify` が写したソースファイルの一覧を加えたもの。渡された実装のノードの名前と定義の識別が、
この検証の依存閉包のものと一致しなければ「なし」（保存しない）。検証が成立しなかった結果も、理由とともに、
同じ形で書く。 -/
def document (i : Input) (g : Origin) (r : Report) (x : Implementation)
    (src : List SourceFile) (ids : Identities) : Option (List (String × Json)) :=
  if x.nodes.map (fun n => (n.name, n.definitionDigest)) = i.closure ∧
      x.target = i.translation.target then
    some (
      [("schema", .str format),
       ("notice", strs notice),
       ("target", .str i.translation.target),
       ("established", .bool r.established),
       ("exit", nat (Cli.exitCode (.verified r))),
       ("reason", reasonJson (.verified r) (misread i (.verified r))),
       ("message", .str (verifiedHeadline i.translation.target (Summary.of r (misread i (.verified r))) (contractsHeadline (contractNames r)))),
       ("identity", identitiesJson ids),
       ("provenance", .obj
         [("toolVersions", .arr (i.toolVersions.map fun v =>
            .obj [("name", .str v.1), ("version", .str v.2)])),
          ("specification", g.toJson),
          ("compiledArtifacts", .arr (i.translation.artifacts.map fun a =>
            .obj [("option", .str a.1), ("name", .str a.2.1)])),
          ("analyzer", strs GoogleSql.Analyzer.pinnedIdentityLines)]),
       ("targetScope", if viewTarget i.translation then .str (viewScopeOf i.translation) else .null),
       ("implementation", x.toJson),
       ("sources", sourcesJson src)] ++
      resultMembers i r ++
      (basisMembers i).filter (fun m => m.1 ≠ "notAnalysed") ++ [("notAnalysed", notAnalysedJson i)])
  else none

/-- 意味: 保存した検証結果の項目の値の形。文字列、真偽値、数、配列、オブジェクト、オブジェクトか `null`、
文字列か `null`。 -/
inductive Shape where
  | text
  | flag
  | number
  | list
  | object
  | objectOrNull
  | textOrNull
  deriving DecidableEq, Repr

def Shape.fits : Shape → Json → Bool
  | .text, .str _ => true
  | .flag, .bool _ => true
  | .number, .num _ => true
  | .list, .arr _ => true
  | .object, .obj _ => true
  | .objectOrNull, .obj _ => true
  | .objectOrNull, .null => true
  | .textOrNull, .str _ => true
  | .textOrNull, .null => true
  | _, _ => false

/-- **The members of a saved result and their shapes.** A closed list, in the order they are
written: a document with another member is of another version.

意味: 保存した検証結果の項目と、その値の形の一覧。書かれる順。これ以外の項目を持つ文書は、この版の文書では
ない。 -/
def members : List (String × Shape) :=
  [("schema", .text), ("notice", .list), ("target", .text), ("established", .flag),
   ("exit", .number), ("reason", .object), ("message", .text), ("identity", .object),
   ("provenance", .object), ("targetScope", .textOrNull), ("implementation", .object),
   ("sources", .list), ("outputColumns", .object),
   ("conditions", .list), ("propositions", .list), ("normalExecution", .objectOrNull),
   ("counterexamples", .list), ("unformalizedConditions", .list), ("assumptions", .object),
   ("closure", .object), ("unmatchedEvidence", .list),
   ("readings", .list), ("outsidePremises", .list), ("contracts", .object), ("ordering", .object), ("trustBoundary", .list), ("warnings", .list),
   ("notAnalysed", .list)]

/-- **What is saved has exactly the members the reading expects, in that order.**

**保存する文書の項目は、読み取りが受け付ける項目と、順番まで同じである。**

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `g` — 要件体系と証拠の出どころ。例: 定数 `Shop.systems` と `Shop.evidence`
* `r` — 検証の報告。例: 成立した報告
* `x` — 成果物から読み取った実装。例: `mart.valid_orders` の依存閉包
* `src` — `verify` が写したソースファイルの一覧。例: `Shop/Requirements.lean` とその SHA-256 など
* `ids` — 保存する識別。例: 仕様 `sha256:7a…` など
* `fs` — 保存する文書の項目の並び -/
theorem document_members (i : Input) (g : Origin) (r : Report) (x : Implementation)
    (src : List SourceFile) (ids : Identities) (fs : List (String × Json))
    (h : document i g r x src ids = some fs) :
    fs.map (·.1) = members.map (·.1) := by
  unfold document at h
  split at h
  · cases h
    rfl
  · cases h

/-! ### Writing: one fact per line -/

def indent (n : Nat) : String := String.ofList (List.replicate (2 * n) ' ')

mutual
/-- 意味: JSON の値を、項目と要素を 1 つずつ別の行に置いて書いたもの。字下げは空白 2 つ。空の配列と
オブジェクトは `[]` と `{}`。文字列・数・真偽値は `renderJson` と同じ書き方（改行を含む制御文字は
エスケープする）。 -/
def pretty (d : Nat) : Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num t => t
  | .str s => quote s
  | .arr xs => if xs.isEmpty then "[]" else "[\n" ++ prettyItems (d + 1) xs ++ "\n" ++ indent d ++ "]"
  | .obj fs => if fs.isEmpty then "{}" else "{\n" ++ prettyFields (d + 1) fs ++ "\n" ++ indent d ++ "}"
def prettyItems (d : Nat) : List Json → String
  | [] => ""
  | [x] => indent d ++ pretty d x
  | x :: y :: xs => indent d ++ pretty d x ++ ",\n" ++ prettyItems d (y :: xs)
def prettyFields (d : Nat) : List (String × Json) → String
  | [] => ""
  | [(k, v)] => indent d ++ quote k ++ ": " ++ pretty d v
  | (k, v) :: y :: xs => indent d ++ quote k ++ ": " ++ pretty d v ++ ",\n" ++ prettyFields d (y :: xs)
end

/-- **The text of the file**: a generated file (`Effects.generatedAs`): the marker line with
the hash of the rest, then one member or element per line.

意味: 保存するファイルの内容。1 行目は、残りの内容のハッシュ値を持つ、生成したファイルの印。2 行目から、
項目と要素を 1 行ずつ。改行はどの OS でも LF で、末尾は改行で終わる。 -/
def fileText (hash : String → String) (fs : List (String × Json)) : String :=
  Effects.generatedAs Effects.jsonMarking hash (prettyFields 1 fs ++ "\n}\n")

/-- The end of the name of a file with a saved result. -/
def fileSuffix : String := ".flowtract-result.json"

def plainChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- **The name of the file for a target**: the target itself, if it is at most 100 lower-case
letters, digits, `-`, `_` and `.`; otherwise every other character is replaced by `_`, the
name is cut, and the beginning of the hash of the target is appended, so that two targets
do not share a file (on a system that does not tell upper from lower case either), as far
as the beginnings of their hashes differ.

意味: 対象の検証結果を保存するファイルの名前。対象の名前が、100 文字までの小文字・数字・`-`・`_`・`.` だけ
なら、その名前に決まった語尾を付ける。それ以外の文字があれば `_` に置き換え、対象の名前のハッシュ値の初めを
付けて、別の対象と同じ名前にならないようにする。

例: `shop.mart.valid_orders` は `shop.mart.valid_orders.flowtract-result.json`。 -/
def fileName (hash : String → String) (target : String) : String :=
  let cs := target.toList
  let stem :=
    if cs.length ≤ 100 ∧ (cs.all fun c => plainChar c && !c.isUpper) = true then cs
    else cs.take 100 ++ '-' :: (hash target).toList.take 12
  String.ofList ((stem.map fun c => if plainChar c then c else '_') ++ fileSuffix.toList)

/-- **The name is a plain file name**, whatever the target is called.

**対象がどのような名前でも、ファイルの名前は単純な名前である**（パスの区切りや「..」にはならない）。

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `target` — 対象の名前。例: `shop.mart.valid_orders`、または `../x` -/
theorem fileName_safe (hash : String → String) (target : String) :
    Effects.safeName (fileName hash target) = true := by
  have hs : ∀ c ∈ fileSuffix.toList, plainChar c = true := by decide
  have hlen : 3 ≤ (fileName hash target).toList.length := by
    have : fileSuffix.toList.length = 22 := by decide
    simp only [fileName, String.toList_ofList, List.length_append, this]
    omega
  have hne : ∀ s : String, s.toList.length < 3 → fileName hash target ≠ s := by
    intro s hl he
    rw [he] at hlen
    omega
  simp only [Effects.safeName, Bool.and_eq_true, bne_iff_ne, List.all_eq_true]
  refine ⟨⟨⟨hne _ (by decide), hne _ (by decide)⟩, hne _ (by decide)⟩, ?_⟩
  intro c hc
  change plainChar c = true
  simp only [fileName, String.toList_ofList, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨d, _, rfl⟩ | hc
  · split
    · assumption
    · decide
  · exact hs c hc

/-! ## Reading a saved result -/

/-- 意味: 読み取った、保存された検証結果。対象、識別（記録されているものと、書かれている決まった文から計算したもの）、実装、
ファイルの一覧、文書の項目。 -/
structure Document where
  target : String
  identities : Identities
  implementation : Implementation
  /-- 意味: 記録されたファイルの一覧（Lean のソースを含む）。 -/
  sources : List SourceFile
  content : Json

def feeds : List Char → List Char
  | [] => []
  | c :: cs =>
    match c, cs with
    | '\r', '\n' :: rest => '\n' :: feeds rest
    | c, cs => c :: feeds cs

/-- `feeds` with an accumulator: what is run, so that a long file needs no deep stack. -/
def feedsTo (acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | c :: cs =>
    match c, cs with
    | '\r', '\n' :: rest => feedsTo ('\n' :: acc) rest
    | c, cs => feedsTo (c :: acc) cs

theorem feedsTo_eq (acc cs : List Char) : feedsTo acc cs = acc.reverse ++ feeds cs := by
  fun_induction feedsTo acc cs with
  | case1 acc => simp [feeds]
  | case2 acc rest ih => rw [ih]; simp [feeds]
  | case3 acc c cs h ih =>
    rw [ih]
    have : feeds (c :: cs) = c :: feeds cs := by
      rw [feeds.eq_def]
      split
      · rename_i h'; cases h'
      · rename_i c' cs' h'
        cases h'
        split
        · rename_i rest; exact absurd rfl (h rest rfl)
        · rfl
    simp [this]

def feedsFast (cs : List Char) : List Char := feedsTo [] cs

/-- 題名: 保存した結果の改行を変換する、実行される高速な処理は、定義どおりの変換と等しい -/
@[csimp] theorem feeds_eq_fast : @feeds = @feedsFast := by
  funext cs; simp [feedsFast, feedsTo_eq]

/-- The text with the line ends of another system (`\r\n`) written as line feeds: a version
control system may have converted them, and the writer never writes a carriage return (it
is escaped).

意味: 改行 `\r\n` を `\n` に戻した文字列。バージョン管理システムが改行を変換したファイルも読めるように
する。書く側が復帰文字をそのまま書くことは無い（エスケープする）。 -/
def lineFeeds (s : String) : String := String.ofList (feeds s.toList)

/-- The object has exactly the members named, in any order (a JSON object has no order; a
repeated key is refused before, when the text is parsed). -/
def hasExactly (j : Json) (names : List String) : Bool :=
  j.keys.length == names.length && names.all j.keys.contains

def nodeIn (j : Json) : Option Node :=
  if hasExactly j ["node", "kind", "definitionDigest", "dependencies", "sql"] then do
    pure { name := ← j.getStr? "node", kind := ← j.getStr? "kind"
           dependencies := ← (← j.get? "dependencies").strs?
           sql := "\n".intercalate (← (← j.get? "sql").strs?)
           definitionDigest := ← j.getStr? "definitionDigest" }
  else none

def implementationIn (j : Json) : Option Implementation :=
  if hasExactly j ["target", "inputTables", "closure"] then do
    pure { target := ← j.getStr? "target"
           inputTables := ← (← j.get? "inputTables").strs?
           nodes := ← (← (← j.get? "closure").items?).mapM nodeIn }
  else none

/-- The conditions of a verification, in the order every report lists them.

意味: 検証の条件の、どの報告も並べる順の一覧（13 個）。 -/
def conditionOrder : List VerifyCondition :=
  [.evidenceConsistent, .wellFormed, .target, .specification, .bindings,
   .evidenceMatched, .implementation, .environment, .support, .types, .outputColumns, .nonempty,
   .obligations]

/-- 題名: 検証の報告は、検証の 13 個の条件をいつも決まった順に並べる

**Every report lists exactly the conditions `conditionOrder`, in that order**: a document
`verify` writes has these conditions, and `read` refuses any other list (`conditionsClosed`).

**どの報告も、条件 `conditionOrder` をちょうどこの順に並べる。** `verify` が書く文書の条件はこの並びで、
`read` はほかの並び（空、欠け、重複、順の違い）を断る。

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: `mart.valid_orders` についての依頼 -/
theorem verifyConditions_order (c : Checkers) (r : Request) :
    (verifyConditions c r).map (·.1) = conditionOrder := rfl

/-- 意味: 条件の名前から条件を引いたもの。知らない名前なら「なし」。 -/
def conditionNamed (n : String) : Option VerifyCondition :=
  conditionOrder.find? (conditionName · == n)

/-- 意味: 結果の名前から結果を引いたもの。知らない名前なら「なし」。 -/
def resultNamed (n : String) : Option Result :=
  [Result.proved, .notProved, .refuted].find? (resultName · == n)

def rowIn (run : Bool) (x : Json) : Option (String × Bool × Result) := do
  pure (← x.getStr? "id", run, ← resultNamed (← x.getStr? "result"))

/-- 意味: 保存した文書の、出力の列の並び（`stated` か `sql`）を読んだもの。`null` なら、中身が「なし」の値。読めなければ
「なし」。 -/
def columnsIn (j : Json) (side : String) : Option (Option (List OutputColumn)) := do
  match ← (← j.get? "outputColumns").get? side with
  | .null => pure none
  | x => do
    let cs ← (← x.items?).mapM fun c => do
      let name ← c.getStr? "name"
      match c.get? "typeStructure" with
      | some t => pure ⟨name, ← (Translate.typeOfJson Schema.maxDepth t).toOption⟩
      | none => do
        let t ← c.getStr? "type"
        pure ⟨name, ← Translate.simpleTypes.find? (·.text == t)⟩
    pure (some cs)

/-- 意味: 保存した文書が述べる、結果が頼る契約の名前。 -/
def contractsIn (j : Json) : Option (List String) := do (← (← j.get? "contracts").get? "used").strs?

/-- 意味: 保存した文書の前提の行のうち、出どころが契約であるものの名前。 -/
def contractRowsIn (j : Json) : List String :=
  ["needingOutsideConfirmation", "unusedInThisRun", "undetermined"].flatMap fun k =>
    ((((j.get? "assumptions").bind (·.get? k)).bind Json.items?).getD []).filterMap fun x =>
      if x.getStr? "origin" == some (originName .contract) then x.getStr? "name" else none

/-- **The summary a document states** (`Verify.Summary`): its conditions, and the rows of its
propositions followed by the row of normal execution, as in a report.

意味: 文書が述べている要約。条件の並びと、命題の行、そのあとに正常実行の行（報告と同じ並び）。 -/
def summaryIn (j : Json) : Option Summary := do
  let conditions ← (← (← j.get? "conditions").items?).mapM fun c => do
    pure (← conditionNamed (← c.getStr? "condition"), ← (← c.get? "holds").bool?)
  let rows ← (← (← j.get? "propositions").items?).mapM (rowIn false)
  let run ← match ← j.get? "normalExecution" with
    | .null => pure []
    | x => do pure [← rowIn true x]
  let stated ← columnsIn j "stated"
  let actual ← columnsIn j "sql"
  let own := (((j.get? "counterexamples").bind Json.items?).getD []).filter fun c => c.getStr? "violates" == some "normalExecution"
  let certain (c : Json) : Bool :=
    ((((c.get? "content").bind (·.get? "outcome")).bind (·.get? "ownCheck")).bind (·.get? "certain")).bind Json.bool? == some true
  pure { conditions, rows := rows ++ run
         differences := match stated, actual with
           | some s, some a => columnDifferences s a
           | _, _ => []
         misread := !own.isEmpty && own.all certain }

/-- **The facts a document has to state, computed from the rest of it**: whether the
verification is established, the exit code, the reason and the difference of the output columns,
from its summary. They are compared without their sentences (`sameFacts`), and the first line, the
notice and the trust statements are not among them: another version of Flowtract may word them otherwise.

意味: 文書の残りの内容から計算した、文書が述べるべき事実。成立したか、終了コード、理由、出力の列の違いを、要約から計算する。
比べるときは、文を除く（`sameFacts`）。最初の行、読み手への注意、信頼境界の文は入らない。言い回しは、Flowtract の版によって
違いうるからである。 -/
def expected (j : Json) : Option (List (String × Json)) := do
  let s ← summaryIn j
  let _ ← contractsIn j
  pure [("established", .bool s.established), ("exit", nat s.exitCode),
    ("reason", verifiedReason s),
    ("outputColumns", outputColumnsJson (← columnsIn j "stated") (← columnsIn j "sql"))]

/-- 意味: 文書に書かれている、検証が信頼しているものの文（文字列の並びとして読めなければ「なし」）。この版の文とは限らない。 -/
def statementsIn (j : Json) : Option Statements := do
  pure { trustBoundary := ← (← j.get? "trustBoundary").strs? }

/-- What a document that says "established" must state besides: there is at least one
proposition, the result of every proposition and of normal execution is `proved`, and no
counterexample is listed; and the output columns of the SQL are the stated ones. -/
def rowsProved (j : Json) : Bool :=
  let rows := ((j.get? "propositions").bind (·.items?)).getD []
  ((j.get? "outputColumns").bind (·.get? "agree")).bind Json.bool? == some true &&
  !rows.isEmpty &&
    (rows ++ [(j.get? "normalExecution").getD .null]).all (fun x =>
      x.getStr? "result" == some "proved") &&
    (((j.get? "counterexamples").bind (·.items?)).map List.isEmpty == some true)

/-- **The conditions a document states are exactly those of a verification**: every
condition of `conditionOrder` once, in that order (none missing, none repeated, none
added), as every report lists them (`verifyConditions_order`).

意味: 文書が述べる条件が、ちょうど検証の条件の一覧 `conditionOrder` の順のとおりである（欠け、重複、
追加、順の違いが無い）。 -/
def conditionsClosed (j : Json) : Bool :=
  match summaryIn j with
  | some s => decide (s.conditions.map (·.1) = conditionOrder)
  | none => false

/-- The members of `expected` that hold a sentence about the facts beside them, and no fact.

意味: `expected` の項目の中で、隣の事実を説明する文だけを持つ項目の名前。 -/
def wording : List String := ["text", "characters"]

mutual
/-- 意味: JSON の値の、説明の文（`wording`）を除き、オブジェクトの項目を名前の順に並べ直したもの（どの深さでも）。JSON の
オブジェクトには順序が無く、読み取りが項目の順を保つとは限らないので、比べるときはこの形にそろえる。 -/
def canonical : Json → Json
  | .arr xs => .arr (canonicalItems xs)
  | .obj fs => .obj (((canonicalFields fs).filter fun f => !wording.contains f.1).mergeSort fun a b => decide (a.1 ≤ b.1))
  | x => x
def canonicalItems : List Json → List Json
  | [] => []
  | x :: xs => canonical x :: canonicalItems xs
def canonicalFields : List (String × Json) → List (String × Json)
  | [] => []
  | (k, v) :: fs => (k, canonical v) :: canonicalFields fs
end

/-- 意味: 2 つの JSON の値が、オブジェクトの項目の順を除いて同じ書き方になるか。 -/
def sameFacts (a b : Json) : Bool := renderJson (canonical a) == renderJson (canonical b)

/-- What is wrong when a member of `expected` is not what the rest of the document gives. -/
def memberFault : String → String
  | "established" => "whether the verification is established is not what its conditions and the results of its propositions give"
  | "exit" => "the exit code is not what its conditions and the results of its propositions give"
  | "reason" => "the reason is not what its conditions and the results of its propositions give"
  | "outputColumns" => "the comparison of the output columns is not what the stated columns and those of the SQL give"
  | m => "the member " ++ m ++ " is not what the rest of the document gives"

/-- **Where a document contradicts itself**, one text for each place, as far as this is checked: a
member of `expected` whose facts are not those computed from the rest (`sameFacts`: sentences and the
order of the members of an object apart); contracts it says the results rest on that are not those among its
assumptions; and a document that says "established" without stating every proposition and normal
execution as proved and no counterexample. The one source of the judgement (`consistent`) and of the
reason `read` gives.

意味: 文書が自分自身と矛盾する点の一覧（確かめる範囲で）。点ごとに、何が食い違うかを述べる。残りの内容から計算したとおりに
書かれていない項目、前提の行と一致しない契約の一覧、「成立」と書いたのに証明されていない命題や反例があること。 -/
def contradictions (j : Json) : List String :=
  match expected j with
  | none => ["its target, its conditions, its results, its contracts or its output columns cannot be read, so nothing it concludes from them can be compared"]
  | some fs =>
    (fs.filter fun m => ((j.get? m.1).map (sameFacts m.2)) != some true).map (memberFault ·.1) ++
      (if ((contractsIn j).getD []).all (contractRowsIn j).contains && (contractRowsIn j).all ((contractsIn j).getD []).contains then []
        else ["the contracts it says its results rest on are not those among its assumptions"]) ++
      (match j.get? "established" with
        | some (.bool true) => if rowsProved j then [] else ["it says established, and it has no proposition, a proposition or normal execution that is not proved, a counterexample, or output columns that differ"]
        | _ => [])

/-- **The document does not contradict itself**, as far as this is checked: `contradictions` finds nothing.

意味: 文書が自分自身と矛盾しない（確かめる範囲で）。矛盾する点の一覧 `contradictions` が空であること。文の言い回しが
この版のものと違うことは、矛盾に数えない。 -/
def consistent (j : Json) : Bool := (contradictions j).isEmpty

/-- **Whether a document is a saved result of another version of the format**: it names
`flowtract-saved-result/` with another version. Such a file is listed as unusable and the others are
shown (`Status.Unusable`); any other file that cannot be read ends the run.

意味: 保存した検証結果の、別の版の形式で書かれた文書か。 -/
def otherVersion (j : Json) : Bool :=
  match j.getStr? "schema" with
  | some s => s.startsWith "flowtract-saved-result/" && s != format
  | none => false

/-- 意味: 読み取った文書の識別。決まった文の識別は、文書に書かれている文から計算し、ほかは、記録されているもの。 -/
def documentIdentities (hash : ByteArray → String) (ids : Json) (said : Statements) : Identities
  | .statements => some (said.digest hash)
  | k => identitiesIn ids k

/-- **The reading of a saved result.** `text` is the content of the file, `j` the JSON value
parsed from it. The document is untrusted input; everything it has to satisfy is checked,
in this order, and the first violation is the reason of the refusal:

1. the member `schema` names the format of this version;
2. the file is as it was when its first line was written: that line carries the hash of the
   rest (`Effects.unchanged`), line ends apart;
3. it has exactly the members of the format, each with its shape;
4. the implementation can be read, is about the target the document names, and has the
   identification the document states; the list of source files can be read and the files in it
   that are no Lean sources have the identification the document states; its trust statements are
   a list of texts;
5. its conditions are exactly the conditions of a verification (`conditionOrder`), each once and in the
   order every report lists them (`conditionsClosed`);
6. the document does not contradict itself (`consistent`): whether it is established, its
   exit code, its reason and the difference of its output columns are, sentences apart, what they are
   computed to be from its conditions and the results of its propositions; the contracts it names are
   those among its assumptions; and when it says "established", every proposition and normal
   execution are stated as proved and no counterexample is listed. The reason names each place.

No sentence needs to be worded as this version words it. The sentences stay in the document as they are
written; the identification of the trust statements is computed from them, so that a document with other
trust statements is read as a record and never corresponds (`other_statements_not_corresponds`).

意味: 保存した検証結果の読み取り。文書は信頼しない入力として扱い、上の 6 つを順に確かめ、最初に
満たさなかったものを理由として断る。受け付けた文書が本物であること（Flowtract が書いたこと）は、
これでは分からない。文の言い回しは確かめず、書かれているまま残す。信頼境界の文の違いだけは、
比べる識別の 1 つとして示すので、「一致する」にはならない。ほかの版の形式は、読み替えも、足りない情報を推測で補うこともせず、理由を付けて断る。 -/
def read (hash : ByteArray → String) (text : String) (j : Json) : Except String Document :=
  if j.getStr? "schema" ≠ some format then
    .error (match j.getStr? "schema" with
      | some s => "its format is " ++ quote s ++ ", which this version of Flowtract does not read (it reads " ++
          format ++ "). Whether it is about the present object cannot be confirmed from a format this version does not read, and nothing is filled in by guessing. Write it again with `flowtract verify --save-result` of this version"
      | none => "it is not a saved verification result: it names no format (expected " ++ format ++ ")")
  else if Effects.unchanged (fun s => hash s.toUTF8) (lineFeeds text) ≠ true then
    .error "it was changed after it was written: its first line does not carry the SHA-256 of the rest; write it again with `flowtract verify --save-result`"
  else if hasExactly j ("generated" :: members.map (·.1)) ≠ true then
    .error ("its members are not those of the format " ++ format)
  else if (members.all fun m => ((j.get? m.1).map m.2.fits).getD false) ≠ true then
    .error ("a member does not have the form the format " ++ format ++ " gives it")
  else
    match (j.get? "implementation").bind implementationIn, j.getStr? "target", j.get? "identity",
        sourcesIn j, statementsIn j with
    | some x, some target, some ids, some src, some said =>
      if x.target ≠ target then
        .error "its implementation is about another target than the one it names"
      else if identitiesIn ids .implementation ≠ some (x.digest hash) then
        .error "the SQL and the dependencies it shows do not have the identification of the implementation it states"
      else if identitiesIn ids .otherFiles ≠ some (filesDigest hash src) then
        .error "the files it lists do not have the identification of the files it states"
      else if conditionsClosed j ≠ true then
        .error "its conditions are not exactly the conditions of a verification, each once and in the order a report lists them"
      else if consistent j ≠ true then
        .error ("it contradicts itself: " ++ "; ".intercalate (contradictions j))
      else
        .ok { target, identities := documentIdentities hash ids said, implementation := x, sources := src
              content := .obj (members.filterMap fun m => (j.get? m.1).map fun v => (m.1, v)) }
    | _, _, _, _, _ => .error "its implementation, its list of source files, its target, its identification or its trust statements cannot be read"

/-- 題名: 読み取りが受け付ける保存結果は、既知の形式で 1 行目が残りと合い、13 個の条件を順に並べ、自分と矛盾せず、SQL とソースが記録された識別どおりである

**What is accepted is of the known format, has a first line that fits the rest, states
exactly the conditions of a verification in their order (`conditionsClosed`), does not
contradict itself (`consistent`), the SQL it shows is the SQL its identification of the
implementation is about, and the files it lists that are no Lean sources are those its
identification of the files is about.** Anything else is refused. Its trust statements
may be those of another version: then it never corresponds (`other_statements_not_corresponds`). Not stated: that the document is authentic,
and that a document `verify` writes is accepted — the agreement of the writer and this
reading is no theorem and rests on the finite runs of `scripts/check_saved_results.py`.

**受け付けるのは、知っている形式と版の文書で、1 行目のハッシュ値が残りの内容と合い、条件がちょうど検証の
13 個の条件をその順に並べたもので（`conditionsClosed`）、自分自身と矛盾せず
（`consistent`）、表示する SQL と依存先が、記録されている実装の識別どおりのもので、並べたソースファイルが、
Lean のソースを除いて、記録されているファイルの識別どおりのものだけである。** 信頼境界の文は、別の版のものでもよい（そのときは「一致する」にはならない）。本物であること（Flowtract が書いたこと）は、この
命題は述べていない。ハッシュ値は、だれでも計算して書ける。`verify` が書いた文書をこの読み取りが受け付ける
こと（書き手と読み手の一致）も、この命題は述べていない。それは定理ではなく、`check_saved_results.py` の実行
（有限回）で確かめているだけである。

変数:
* `hash` — バイト列のハッシュ関数。例: SHA-256 の 16 進表記
* `text` — ファイルの内容。例: `shop.mart.valid_orders.flowtract-result.json` の内容
* `j` — その内容を JSON として読んだ値
* `d` — 読み取った結果 -/
theorem read_accepted (hash : ByteArray → String) (text : String) (j : Json) (d : Document)
    (h : read hash text j = .ok d) :
    j.getStr? "schema" = some format ∧ Effects.unchanged (fun s => hash s.toUTF8) (lineFeeds text) = true ∧
      conditionsClosed j = true ∧ consistent j = true ∧ d.identities .implementation = some (d.implementation.digest hash) ∧
      d.implementation.target = d.target ∧
      (∃ src, sourcesIn j = some src ∧ d.sources = src ∧ d.identities .otherFiles = some (filesDigest hash src)) ∧
      ∃ said, statementsIn j = some said ∧ d.identities .statements = some (said.digest hash) := by
  unfold read at h
  split at h
  · cases h
  rename_i hf
  split at h
  · cases h
  rename_i hu
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i x target ids src said _ _ _ hsrc hsaid
    split at h
    · cases h
    rename_i ht
    split at h
    · cases h
    rename_i hi
    split at h
    · cases h
    rename_i hs
    split at h
    · cases h
    rename_i hcl
    split at h
    · cases h
    rename_i hc
    cases h
    exact ⟨Decidable.not_not.1 hf, Decidable.not_not.1 hu, Decidable.not_not.1 hcl,
      Decidable.not_not.1 hc,
      Decidable.not_not.1 hi, Decidable.not_not.1 ht, ⟨src, hsrc, rfl, Decidable.not_not.1 hs⟩, said, hsaid, rfl⟩
  · cases h

/-- 題名: 自分と矛盾しない保存結果では、成立したか・終了コード・理由・出力の列の違いが、文の言い回しを除いて、残りの内容から計算したとおりである

**In a document that does not contradict itself, the members `established`, `exit`,
`reason` and `outputColumns` state the facts computed from the rest** (`expected`; compared by
`sameFacts`: sentences and the order of the members of an object apart). This is the
unfolding of `consistent`, nothing more. The first line, the notice and the trust statements are not among them.

**自分自身と矛盾しない文書では、成立したか、終了コード、理由、出力の列の違いが、文の言い回しを除いて、残りの内容から
計算したとおりである。** 最初の行、読み手への注意、信頼境界の文は、ここに入らない。したがって、たとえば「成立した」と書き換えるには、
条件と命題の結果も書き換えなければならず、そうした文書は、ほかの項目どおりに読まれる。

変数:
* `j` — 保存された検証結果として読んだ JSON の値
* `fs` — 残りの内容から計算した項目の値
* `m` — その項目の 1 つ。例: `exit` と、要約から計算した終了コード -/
theorem consistent_expected (j : Json) (h : consistent j = true) :
    ∃ fs, expected j = some fs ∧ ∀ m ∈ fs, ∃ v, j.get? m.1 = some v ∧ sameFacts m.2 v = true := by
  unfold consistent contradictions at h
  split at h
  · cases h
  · rename_i fs he
    refine ⟨fs, he, fun m hm => ?_⟩
    simp only [List.isEmpty_iff, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
    have hm' := h.1.1 m hm
    cases hv : j.get? m.1 with
    | none => simp [hv] at hm'
    | some v => exact ⟨v, rfl, by simpa [hv] using hm'⟩

/-- 題名: 信頼境界の文がこの版のものと違う保存結果は、要約関数が衝突しない限り、対象が何であっても「再検証が必要」と判定され、「一致する」とは判定されない

**A document that carries other trust statements than those of this version never corresponds**: whatever the
present object is and whatever the other identifications say, re-verification is asked for, unless the
hash collides on the two lists of statements. The notice is not compared. So nothing it records is counted as a present state
(`Verify.Status.presentKnown_corresponds`), although it is read and shown as a record.

**読み取った保存結果に書かれている信頼境界の文が、この版の Flowtract の文と違えば、ほかの識別が
すべて等しくても「再検証が必要」と判定される。** 結果が何を信頼し、何を保証しないかの述べ方が、この版と違うからである。記録としては
読めるが、現在の対象についての結果としては示されない。

変数:
* `hash` — バイト列のハッシュ関数。例: SHA-256 の 16 進表記
* `text` — ファイルの内容
* `j` — その内容を JSON として読んだ値
* `d` — 読み取った結果
* `said` — 文書に書かれている決まった文。例: 信頼境界の文の 1 つが、前の版の書き方のもの
* `o` — 現在の対象。例: 結果を保存したときと何も変わっていないプロジェクトと成果物 -/
theorem other_statements_not_corresponds (hash : ByteArray → String) (text : String) (j : Json) (d : Document)
    (said : Statements) (o : Object) (h : read hash text j = .ok d) (hs : statementsIn j = some said)
    (hd : said ≠ Statements.present)
    (hcoll : hash said.tree.bytes = hash Statements.present.tree.bytes → said.tree.bytes = Statements.present.tree.bytes) :
    correspondence d.identities (o.current hash).identities = .needsReverification := by
  obtain ⟨-, -, -, -, -, -, -, said', hs', hi⟩ := read_accepted hash text j d h
  rw [hs] at hs'
  cases hs'
  exact (needsReverification_iff _ _).2 ⟨.statements, _, _, Tree.identity_ne _ _, Tree.identity_ne _ _,
    fun he => hd (Statements.tree_inj (Tree.identity_inj hcoll he)), hi, rfl⟩

private theorem lookup_kept {α β : Type} (ms : List (String × α)) (f : String → Option β) (n : String)
    (hn : n ∈ ms.map (·.1)) : (ms.filterMap fun m => (f m.1).map fun v => (m.1, v)).lookup n = f n := by
  have hnone : ∀ ms : List (String × α), f n = none →
      (ms.filterMap fun m => (f m.1).map fun v => (m.1, v)).lookup n = none := by
    intro ms hf
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      cases hm : f m.1 with
      | none => simpa [List.filterMap_cons, hm] using ih
      | some v =>
        have hb : (n == m.1) = false := by
          simp only [beq_eq_false_iff_ne]; rintro rfl; rw [hf] at hm; cases hm
        simpa only [List.filterMap_cons, hm, Option.map_some, List.lookup, hb] using ih
  cases hf : f n with
  | none => exact hnone ms hf
  | some w =>
    induction ms with
    | nil => cases hn
    | cons m ms ih =>
      by_cases he : n = m.1
      · subst he
        simp [hf]
      · have hb : (n == m.1) = false := by simpa using he
        have ih := ih (by simpa [he] using hn)
        cases hm : f m.1 with
        | none => simpa only [List.filterMap_cons, hm, Option.map_none] using ih
        | some v => simpa only [List.filterMap_cons, hm, Option.map_some, List.lookup, hb] using ih

/-- 題名: 読み取った保存結果の内容は、読み手への注意と信頼境界の文を含めて、文書に書かれているままである

**The content read from a document is what stands in it**: every member of the format has in the content that goes
into the data of the catalog the value the document gives it. So the sentences of a document of another version stay its own
there and are never replaced by those of this version. Which of them the page draws is not said here: it does not draw the
notice, and the trust statements only of a result that corresponds.

**読み取った結果の内容（カタログのデータに入るもの）の項目は、どれも、文書に書かれている値のままである。** 別の版が書いた文も、
この版の文に置き換えられない。画面がどれを表示するかは述べていない。読み手への注意は表示されず、信頼境界の文は、一致する結果に
ついてだけ表示される。

変数:
* `hash` — バイト列のハッシュ関数。例: SHA-256 の 16 進表記
* `text` — ファイルの内容
* `j` — その内容を JSON として読んだ値
* `d` — 読み取った結果
* `n` — 項目の名前。例: `trustBoundary` -/
theorem read_shows_own (hash : ByteArray → String) (text : String) (j : Json) (d : Document) (n : String)
    (h : read hash text j = .ok d) (hn : n ∈ members.map (·.1)) : d.content.get? n = j.get? n := by
  have hc : d.content = .obj (members.filterMap fun m => (j.get? m.1).map fun v => (m.1, v)) := by
    unfold read at h
    repeat' split at h
    all_goals first | cases h; rfl | cases h
  rw [hc]
  exact lookup_kept members j.get? n hn

/-! ## The comparison, as it is shown -/

def comparisonName : Comparison → String
  | .equal => "equal"
  | .different => "different"
  | .missing => "missing"

def comparisonsJson (saved : Identities) (c : Current) : Json :=
  .arr (Kind.all.map fun k =>
    .obj [("identification", .str k.name), ("about", .str k.text), ("aboutJa", .str k.textJa),
      ("saved", optStr (saved k)), ("current", optStr (c.identities k)),
      ("result", .str (comparisonName (compare (saved k) (c.identities k)))),
      ("whyNotAvailable", match c k with
        | .error e => .str e
        | .ok _ => .null)])

/-- What the state means, shown with it.

意味: 対応の状態の意味。状態に必ず添えて示す。 -/
def Correspondence.text : Correspondence → String
  | .corresponds => "Every identification listed is equal in the saved result and in the present object as docs computed it when this catalog was generated. Titles, purposes, condition texts and descriptions are not compared: they affect no proof, and a change of them is shown in the requirement difference. This is a match of what was recorded with what was found at that moment, not a verification: nothing was verified again, and it is not known whether Flowtract wrote the file."
  | .needsReverification => "At least one identification differs: the saved result is about another object than the present one, or it was made by a version of Flowtract that accepts proofs by other rules or states what it trusts otherwise. Which of these it is stands in the comparison. Nothing of it is shown as a present result; run `flowtract verify` for the present specification, implementation and proofs."
  | .cannotBeConfirmed => "No identification that could be compared differs, but at least one could not be compared, for the reason given with it. Whether the saved result is about the present object is not known."

/-- 意味: 対応の状態の意味を日本語で言う文（`Correspondence.text` と同じ内容。画面に示す）。 -/
def Correspondence.textJa : Correspondence → String
  | .corresponds => "比べた識別は、保存された結果と、このカタログを生成した時点で docs が求めた現在の対象とで、すべて等しい。題名・目的・条件の文・説明は、証明に影響しないので比べていない（変更は要件の差分に示す）。これは記録されたものと、その時点で見つかったものの照合で、検証ではない。検証をやり直してはおらず、ファイルを Flowtract が書いたことも確かめていない。"
  | .needsReverification => "違う識別が 1 つ以上ある。保存された結果は、現在の対象とは別の対象についての結果であるか、証明を受理する規則か、検証が信頼しているものを述べる文が、この版とは違う Flowtract によるものである。どれであるかは、照合の表に示す。保存された結果のどの内容も、現在の検証結果としては示さない。現在の仕様・実装・証明については flowtract verify を実行し直す。"
  | .cannotBeConfirmed => "比べられた識別に違うものは無いが、比べられなかった識別が 1 つ以上ある（理由は識別ごとに示す）。保存された結果が現在の対象についてのものかどうかは分からない。"

/-- **The columns a counterexample does not show**: per counterexample of the document (in its
order) and per input table of its data, the columns of the declared schema of that table (the
outside premise `inputSchema` of the document) that the data of the counterexample do not have —
the columns the value model leaves out, whose content the formal model keeps abstract. A table
whose declared schema the document does not list gets no entry.

意味: 反例ごとに（文書の順）、そのデータの入力テーブルごとの、宣言されたスキーマ（文書の外部の前提
`inputSchema`）にあって、反例のデータに無い列（宣言の順）。値のモデルが除く列で、形式モデルはその中身を
抽象的に扱う。宣言されたスキーマが文書に無いテーブルには何も添えない。 -/
def leftOutJson (content : Json) : Json :=
  let declared : List (String × List String) :=
    (((content.get? "outsidePremises").bind Json.items?).getD []).filterMap fun p =>
      if p.getStr? "kind" == some "inputSchema" then
        (p.getStr? "table").map fun t =>
          (t, (((p.get? "columns").bind Json.items?).getD []).filterMap (·.getStr? "name"))
      else none
  .arr ((((content.get? "counterexamples").bind Json.items?).getD []).map fun c =>
    .arr ((((c.get? "content").bind (·.get? "inputs")).bind Json.items? |>.getD []).filterMap fun t => do
      let tb ← t.getStr? "table"
      let shown := ((t.get? "columns").bind Json.strs?).getD []
      let decl ← (declared.find? (·.1 == tb)).map (·.2)
      pure (.obj [("table", .str tb), ("leftOut", strs (decl.filter (fun n => !shown.contains n)))])))

/-! The English texts below stand in two places, where they are printed and in `ReportJa`. If one of them is changed without its
Japanese, the build stops here. -/
#guard (Translate.trustStatements ++ trustStatements ++ [assumedValuesText, premiseText .standardUpdate, Translate.versionPremise, Translate.droppedPremise, Translate.operationPremise, GoogleSql.Tree.keyPremise] ++ Translate.readingTexts ++ Translate.externalTexts).all fun s => (ReportJa.ja s).isSome
#guard (ReportJa.pairs (premiseJson .standardUpdate)).length == 1 && (ReportJa.pairs (premiseJson (.noInterference []))).length == 1
#guard (ReportJa.ja (GoogleSql.Tree.templateNote "p.d.f")).isSome
#guard [RowsAt.beforeRun, .perhaps, .version].all fun k => (ReportJa.ja k.text).isSome
#guard ((ReportJa.picks [RowsAt.beforeRun, .perhaps, .version]).filter (2 ≤ ·.length)).all fun ks =>
  (ReportJa.ja (statesText (ks.map fun k => (["p.d.a", "p.d.b"], k)))).any fun s => (s.splitOn "p.d.a, p.d.b について：これは").length == ks.length + 1
#guard (ReportJa.ja (GoogleSql.Tree.contractedNote "p.d.f")).isSome
#guard (ReportJa.ja (GoogleSql.Tree.unreadNote "p.d.f" "the language js")).isSome
#guard (ReportJa.ja (GoogleSql.Tree.tableFunctionNote "p.d.f")).isSome
#guard (ReportJa.ja (Translate.hookNote "on-run-start-0" "p.d.f")).isSome
#guard (ReportJa.ja (GoogleSql.Tree.bodyNote "p.d.f" "p.raw.a, p.raw.b" "")).isSome && (ReportJa.ja (GoogleSql.Tree.closedBodyNote "p.d.f" "js")).isSome
#guard [("temp:p.d.t:f", "library gs://a/b.js\nparameter x\nreturn x;"), ("p.d.f", ""), ("d.f", ""), ("p.d.f", Translate.definitionKey "CREATE FUNCTION"), ("d.f", Translate.definitionKey "CREATE FUNCTION")].all fun x =>
  (ReportJa.ja (Translate.contractStatement "Shop.contracts" none { index := 0, callee := { fn := x.1, variant := x.2 }, form := .scalar [.string] .string, consts := [], rows := {}, same := none, digest := "" })).isSome
#guard [executionContextText, executionContextText ++ expiredRowsText ++ "p.d.a, p.d.b.", executionContextText ++ untiedText ++ "a, b.", executionContextText ++ untiedText ++ "a, b." ++ expiredRowsText ++ "p.d.a."].all fun s => (ReportJa.ja s).isSome
#guard ([GoogleSql.Tree.grantEffect, GoogleSql.Tree.optionEffect, GoogleSql.Tree.alterEffect].map (GoogleSql.Tree.passedNote "GRANT a TO b: c" "p.d.t") ++
    [GoogleSql.Tree.fadeNote "ALTER TABLE SET OPTIONS (partition_expiration_days = 3)" "p.d.t", GoogleSql.Tree.historyNote "p.d.t",
      GoogleSql.Tree.passedNote "ALTER TABLE SET OPTIONS (partition_expiration_days = NULL)" "p.d.t" GoogleSql.Tree.clearEffect,
      GoogleSql.Tree.absentNote "ALTER TABLE DROP COLUMN x" "p.d.t",
      GoogleSql.Tree.alterNote "ALTER TABLE DROP COLUMN x" "p.d.t" true true, GoogleSql.Tree.alterNote "ALTER TABLE DROP COLUMN x" "p.d.t" true false,
      GoogleSql.Tree.alterNote "ALTER TABLE DROP COLUMN x" "p.d.t" false true, GoogleSql.Tree.alterNote "ALTER TABLE DROP COLUMN x" "p.d.t" false false]).all fun n =>
  (ReportJa.ja n).isSome
#guard (ReportJa.ja (GoogleSql.Tree.fadeNote (GoogleSql.Tree.shortly (some "line 3, column 1 of SQL text 2 the artifact gives to run before the query, incremental run")
    fun all => "ALTER TABLE x " ++ GoogleSql.Tree.unsaid all) "p.d.t")).any fun s => (s.splitOn "（一部を省いた。文の場所は 行 3、文字 1、成果物がクエリの前に実行する 2 番目の SQL（増分更新））").length == 2
#guard (ReportJa.ja (GoogleSql.Tree.absentNote (GoogleSql.Tree.shortly none fun all => "ALTER TABLE x " ++ GoogleSql.Tree.unsaid all) "p.d.t")).isSome
#guard [Adapter.RunPath.create, .refresh, .incremental].all fun p => ReportJa.placeJa (Adapter.placeName none 2 (Adapter.runWords p)) |>.startsWith "Flowtract がクエリのために"
#guard ([some .before, some .after, some .header, some .declaration, some .operation, some .library] : List (Option Adapter.Role)).all fun r =>
  [Adapter.RunPath.create, .refresh, .incremental].all fun p => ReportJa.placeJa ("line 3, column 1 of " ++ Adapter.placeName r 2 (Adapter.runWords p)) |>.startsWith "行 3、文字 1、"
#guard (ReportJa.ja (Translate.viewKeptNote "p.d.v" ["p.d.f"])).any fun s => (s.splitOn "p.d.v").length == 2
#guard (ReportJa.ja (Translate.textCallsNote ["p.d.f", "p.d.g"])).any fun s => (s.splitOn "[p.d.f, p.d.g]").length == 2
#guard [["code NOT NULL and length 10", "n precision 10"], []].all fun ls => (ReportJa.ja (GoogleSql.Tree.exactNote "p.d.t" ls)).any fun s => (s.splitOn "p.d.t").length == 2
#guard [true, false].all fun even => (ReportJa.ja (GoogleSql.Tree.modeNote "p.d.t" even)).any fun s => (s.splitOn "p.d.t").length == 2
#guard (ReportJa.ja (Translate.keptNote "p.d.t")).any fun s => (s.splitOn "p.d.t").length == 2
#guard [true, false].all fun own => [true, false].all fun filter => [Translate.takenNote "p.d.t" own filter, GoogleSql.Tree.thereTakenNote "p.d.t" filter].all fun n => (ReportJa.ja n).any fun s => (s.splitOn "p.d.t").length == 3
#guard (ReportJa.ja (Translate.takenColumnsNote ⟨"p.d.t", [{ name := "id", type := .int64 }, { name := "tags", type := .string, mode := .repeated }], .never, false⟩)).any fun s =>
  (s.splitOn "id INT64 NULLABLE, tags STRING REPEATED").length == 2
#guard [true, false].all fun timed => (ReportJa.ja (Translate.splitNote "p.d.t" timed)).any fun s => (s.splitOn "p.d.t").length == 3
#guard (GoogleSql.Tree.rolesNotes ["projects/p/roles/a", "organizations/1/roles/b"]).all fun n => (ReportJa.ja n).isSome
#guard [some "p.d.m", none].all fun m => (ReportJa.ja (GoogleSql.Tree.unnamedNote ⟨"ML.PREDICT", m, "all"⟩ ["amount", "day"])).isSome
#guard (ReportJa.ja (GoogleSql.Tree.onceNote ["RAND", "AEAD.ENCRYPT"])).any fun s => (s.splitOn "[RAND, AEAD.ENCRYPT]").length == 2
#guard (ReportJa.ja (GoogleSql.Tree.columnInputNote [GoogleSql.Tree.columnInput "p.d.t" ["a", "b"], GoogleSql.Tree.columnInput "p.d.u" ["c"]])).any fun s => (s.splitOn "[p.d.t (a or b), p.d.u (c)]").length == 2
#guard (ReportJa.ja (GoogleSql.Tree.openInputNote ["p.d.t", "p.d.u"])).any fun s => (s.splitOn "[p.d.t, p.d.u]").length == 2
#guard (ReportJa.ja ("CREATE TABLE p.d.t" ++
  " demands a partition filter. Every query that reads this table has a condition that refers to the partitioning column only; a query without one fails.")).isSome

/-- **The first line the facts of a document give**, in the words of this version: from its target, its summary and the contracts it
rests on, as `verify` makes it (`verifiedHeadline`). `none`: they cannot be read.

意味: 文書の事実（対象、要約、頼る契約）から、この版が作る最初の行。 -/
def messageFrom (j : Json) : Option String := do
  pure (verifiedHeadline (← j.getStr? "target") (← summaryIn j) (contractsHeadline (← contractsIn j)))

/-- **The mark of a message that is not the one the facts give**: the computed line, where the document has another one; `null`
where it is the same. The reading does not refuse such a document, because another version may word the line otherwise; so the page
has to show that the words are not backed by the facts.

意味: 文書のメッセージが、事実から作った行と違うときの、作った行。同じなら `null`。 -/
def messageMark (j : Json) : Json :=
  match messageFrom j with
  | some m => if j.getStr? "message" = some m then .null else .str m
  | none => .null

/-- **A saved result as the catalog carries it**: the state and every comparison beside the
document, so that no result is given without what it was matched to.

意味: カタログのデータに入れる、保存された検証結果 1 件。対応の状態、比べた識別ごとの値と結果、文書の内容。
状態なしに結果だけを渡すことはない。文書の英語の定型文の日本語の訳を、訳す英語の文と組にして添える
（`ReportJa.pairs`。英語の文と完全に一致するものだけ）。 -/
def shownJson (file : String) (d : Document) (c : Current) : Json :=
  let s := correspondence d.identities c.identities
  .obj [("file", .str file), ("target", .str d.target), ("correspondence", .str s.name),
    ("correspondenceText", .str s.text), ("correspondenceTextJa", .str s.textJa),
    ("comparisons", comparisonsJson d.identities c), ("messageComputed", messageMark d.content),
    ("result", d.content),
    -- the Japanese of the fixed English texts of the document, each with the exact English it translates
    ("textsJa", .arr ((ReportJa.pairs d.content).map fun (e, j) => .arr [.str e, .str j])),
    -- per counterexample, the declared columns its data leave out
    ("leftOut", leftOutJson d.content)]

end Flowtract.Verify.Saved
