import Flowtract.Verify.Render
import Flowtract.Adapter.Read
import Flowtract.Analyzer.Pinned

/-!
# Flowtract.Verify.Saved — a verification result saved for review

A user who wants to keep a result of `verify` beside the specification, the implementation
and the proofs names a directory (`--save-result`); without it nothing is saved. What is
written is one document, `flowtract-saved-result/1`, meant to be kept in a version control
system and to be read in a review. This module defines

* the document (`document`, `fileText`): the results of the report with the same members
  as the report (`Verify.resultMembers`), the identifications a later reading compares
  (`Identities`), the compiled SQL of every node of the closure line by line, and the
  dependencies. It contains no time of the run, no duration, no memory use, no path of the
  machine, and no digest of a compiled artifact file or of an exchange with the analyzer:
  a compiled artifact of dbt records times and identifiers of the compile, which are not
  content of the implementation. Every member and every element stands on a line of its
  own, lines end with a line feed on every system;
* the reading of such a document (`read`), which is **untrusted input**: an unknown format
  or version, a file that was changed after Flowtract wrote it, a member this version does
  not know and a document that contradicts itself are refused with a reason;
* the judgement what a saved result has to do with the present object
  (`correspondence`): *corresponds*, *needs re-verification*, *cannot be confirmed*.

**A saved result is never a ground of a verification.** No operation but `docs` takes one:
the option that names saved results is not an option of `verify`, the place `verify` saves
into is not a place it reads (`no_input_of_verify`), and the input of a verification
(`Verify.Input`) has no field for an earlier result.

**What the judgement says and what it does not.** *Corresponds* means that every
identification listed here is present on both sides and equal (`corresponds_iff`), at the
moment the comparison was made. It does not mean that Flowtract wrote the document: the
first line of the file shows a change that was made without writing the hash again, and
anybody can write a file with a fitting hash. So the reading of a saved result establishes
nothing and says nothing about the authenticity of the result.

Trust boundary: parsing the JSON text, the hash function, and the computation of the
identifications from the compiled project are program code (`Verifier`).
-/

namespace Flowtract.Verify.Saved

open Flowtract.Adapter (Json)
open Flowtract.Translate (renderJson quote strs nat)

/-- 意味: 保存する検証結果の文書の形式の名前と版。読めなくなる変更をするときは、版を上げる。 -/
def format : String := "flowtract-saved-result/1"

/-! ## The identifications that are compared -/

/-- **What a saved result is about, as far as it is compared.** A closed list.

意味: 保存した検証結果が何についてのものかを表す識別のうち、現在の対象と比べるものの種類。これ以外は
比べない。

例: 仕様の識別、実装の識別、証明の識別。 -/
inductive Kind where
  /-- 意味: フレームワーク、SQL の方言、実行エンジンの組。例: `dataform, googlesql, bigquery`。 -/
  | configuration
  /-- 意味: 要件体系と、それが依存する定義（要件、条件、命題、前提）。 -/
  | specification
  /-- 意味: 外部入力テーブルについて宣言されたスキーマ。 -/
  | schemas
  /-- 意味: 対象と、その依存閉包のノードの種別、コンパイル済みの SQL、依存先。 -/
  | implementation
  /-- 意味: 証拠と、それが挙げる定理（証明の中身を含む）。 -/
  | proofs
  /-- 意味: プロジェクトがビルドされた、Flowtract の形式意味論。 -/
  | projectSemantics
  /-- 意味: 検証した Flowtract に組み込まれた形式意味論。 -/
  | toolSemantics
  /-- 意味: 固定した GoogleSQL の解析器（モジュールと記述子集合）。 -/
  | analyzer
  deriving DecidableEq, Repr

def Kind.all : List Kind :=
  [.configuration, .specification, .schemas, .implementation, .proofs, .projectSemantics,
   .toolSemantics, .analyzer]

theorem Kind.mem_all (k : Kind) : k ∈ Kind.all := by cases k <;> simp [Kind.all]

def Kind.name : Kind → String
  | .configuration => "configuration"
  | .specification => "specification"
  | .schemas => "schemas"
  | .implementation => "implementation"
  | .proofs => "proofs"
  | .projectSemantics => "projectSemantics"
  | .toolSemantics => "toolSemantics"
  | .analyzer => "analyzer"

/-- What each identification is about, in words, for the person who reads a comparison. -/
def Kind.text : Kind → String
  | .configuration => "framework, SQL dialect and execution engine"
  | .specification => "the requirement systems the project declares, and the statements, assumptions and definitions they depend on"
  | .schemas => "the declared schemas of the external input tables"
  | .implementation => "the target, and of every node of its dependency closure the name, the kind, the compiled SQL and the declared dependencies"
  | .proofs => "the evidence and the theorems it names, with the content of the proofs"
  | .projectSemantics => "the formal semantics of the Flowtract package the project is built against"
  | .toolSemantics => "the formal semantics built into the Flowtract tool"
  | .analyzer => "the GoogleSQL analyzer module and its descriptor set"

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

/-- **What a saved result has to do with the present object.**

意味: 保存した検証結果と、現在の対象との対応。検証の結果（証明済みかどうか）とは別の情報である。 -/
inductive Correspondence where
  /-- 意味: 比べる識別が、すべて両方にあり、すべて等しい。 -/
  | corresponds
  /-- 意味: 両方にある識別のうち、違うものがある。再検証が要る。 -/
  | needsReverification
  /-- 意味: 違うものは無いが、どちらかに無い識別がある。対応を確認できない。 -/
  | cannotBeConfirmed
  deriving DecidableEq, Repr

def Correspondence.name : Correspondence → String
  | .corresponds => "corresponds"
  | .needsReverification => "needsReverification"
  | .cannotBeConfirmed => "cannotBeConfirmed"

/-- 意味: 対応の判定。両方にある識別に 1 つでも違うものがあれば「再検証が必要」。違うものは無いが、
どちらかに無い識別があれば「対応を確認できない」。すべて両方にあり、すべて等しいときだけ「対応する」。

例: 仕様の識別が違えば、ほかがすべて等しくても「再検証が必要」。コンパイル済み成果物が与えられず、
現在の実装の識別が無ければ、ほかがすべて等しくても「対応を確認できない」。 -/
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

/-- **A saved result corresponds only if every identification that is compared is present on
both sides and equal.**

**「対応する」と判定されるのは、比べる識別のすべてが、保存した結果と現在の対象の両方にあり、すべて等しい
とき、かつそのときに限る。** 1 つでも無ければ、また 1 つでも違えば、「対応する」にはならない。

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

/-- **Re-verification is asked for exactly when two identifications that are both present
differ.**

**「再検証が必要」と判定されるのは、両方にある識別のうち、値の違うものがあるとき、かつそのときに限る。**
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

/-- **An identification that is missing on either side never gives "corresponds".**

**どちらかに無い識別が 1 つでもあれば、「対応する」とは判定されない。**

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

/-- **`verify` takes no saved result.** The option that names saved results is not an option
of `verify`; and the place `verify` saves into is none of the places it reads.

**`verify` は、保存した検証結果を受け取らない。** 保存した結果の場所を指すオプション（`results`）は
`verify` のオプションではなく、`verify` が結果を保存する場所（`save-result`）は、`verify` が読む場所では
ない。保存した結果が、新しい検証の成立の根拠になることはない。 -/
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
検証結果を保存するときと、保存した結果を現在の成果物と比べるときに、この同じ定義を使う。 -/
def implementationOf (sha : String → String) (i : Adapter.ReadInput) :
    Except String Implementation :=
  let answer := Adapter.readAnswer i
  match answer.outcome, answer.report.bind fun r => r.target.map fun t => (r, t) with
  | .delivered, some (r, t) => do
    let nodes ← t.closure.mapM fun n =>
      match r.reading.extraction.content.nodes.find? (·.name == n) with
      | none => Except.error ("the node " ++ n ++ " of the closure is not in the artifacts")
      | some x =>
        match x.compiledSql with
        | none => Except.error ("the node " ++ n ++ " has no compiled SQL")
        | some sql => Except.ok
            { name := x.name, kind := Adapter.kindName x.kind, dependencies := x.declaredDeps
              sql, definitionDigest := sha x.definition.canonical }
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

/-- The identification of an implementation: the hash of its document, so of everything the
saved result shows of it (the SQL included).

意味: 実装の識別。実装の文書の全体（ノードの名前、種別、依存先、SQL、外部入力テーブル）のハッシュ値。
保存した結果が表示する SQL は、この値が覆う。 -/
def Implementation.digest (sha : String → String) (x : Implementation) : String :=
  "sha256:" ++ sha (renderJson x.toJson)

/-! ## The document -/

/-- The identification of the analyzer this version is pinned to. -/
def analyzerIdentity : String :=
  Analyzer.pinned.moduleSha256 ++ " " ++ Analyzer.pinned.descriptorSha256

def configurationIdentity (framework dialect engine : String) : String :=
  framework ++ ", " ++ dialect ++ ", " ++ engine

def identitiesJson (x : Identities) : Json :=
  .obj (Kind.all.map fun k => (k.name, optStr (x k)))

/-- The identifications a document states. -/
def identitiesIn (j : Json) : Identities := fun k => j.getStr? k.name

/-- **What is written is what is read back**: the identifications in the document are those
of the result.

**文書に書いた識別は、読み戻した識別と同じである。**

変数:
* `x` — 保存する結果の識別。例: 仕様 `sha256:7a…`、証明は「なし」
* `k` — 識別の種類。例: 仕様 -/
theorem identities_written (x : Identities) (k : Kind) : identitiesIn (identitiesJson x) k = x k := by
  have h : ∀ o : Option String, (optStr o).str? = o := by intro o; cases o <;> rfl
  cases k <;> exact h _

/-- What a reader of a saved result must know; written into every document.

意味: 保存した検証結果の読み手が知っておくべきこと。どの文書にも書く。 -/
def notice : List String :=
  ["This is a record of one verification, written by `flowtract verify --save-result` for review. It is not a verification: whether it is about the present specification, implementation and proofs is only said by a comparison (`flowtract docs --results`), as of the moment that comparison is made.",
   "It is never a ground of a verification: `flowtract verify` takes no saved result and proves every proposition again.",
   "It proves nothing about who wrote it: anybody can write a file of this form. To check its claims, run `flowtract verify` again on the specification, the compiled artifacts and the proofs.",
   "It contains the compiled SQL of the target and of its dependency closure with every literal, the names of tables and columns, the texts of the requirements, the names of the nodes of the project that were not analysed and, if there are any, the input data of counterexamples. These can be confidential. Whether the file is kept in a repository, shared or published is decided by whoever saves it."]

/-- The warning printed when a result is saved.

意味: 検証結果を保存したときに表示する警告。 -/
def confidentialityWarning : String :=
  "the saved result contains the compiled SQL of the target and of its dependency closure with every literal, table and column names, requirement texts, the names of nodes that were not analysed and the data of counterexamples; these can be confidential, and whether the file is committed, shared or published is your decision"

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
依存閉包のノードごとのコンパイル済みの SQL と依存先を加えたもの。渡された実装のノードの名前と定義の識別が、
この検証の依存閉包のものと一致しなければ「なし」（保存しない）。検証が成立しなかった結果も、理由とともに、
同じ形で書く。 -/
def document (i : Input) (g : Origin) (r : Report) (x : Implementation) (ids : Identities) :
    Option (List (String × Json)) :=
  if x.nodes.map (fun n => (n.name, n.definitionDigest)) = i.closure ∧
      x.target = i.translation.target then
    some (
      [("schema", .str format),
       ("notice", strs notice),
       ("target", .str i.translation.target),
       ("established", .bool r.established),
       ("exit", nat (Cli.exitCode (.verified r))),
       ("reason", reasonJson (.verified r)),
       ("message", .str (headline i.translation.target (.verified r))),
       ("identity", identitiesJson ids),
       ("provenance", .obj
         [("toolVersions", .arr (i.toolVersions.map fun v =>
            .obj [("name", .str v.1), ("version", .str v.2)])),
          ("specification", g.toJson),
          ("compiledArtifacts", .arr (i.translation.artifacts.map fun a =>
            .obj [("option", .str a.1), ("name", .str a.2.1)])),
          ("analyzer", strs Analyzer.pinnedIdentityLines)]),
       ("targetScope", if viewTarget i.model then .str viewScope else .null),
       ("implementation", x.toJson)] ++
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
   ("conditions", .list), ("propositions", .list), ("normalExecution", .objectOrNull),
   ("counterexamples", .list), ("unformalizedConditions", .list), ("assumptions", .object),
   ("closure", .object), ("unusedEvidence", .list), ("unmatchedEvidence", .list),
   ("outsidePremises", .list), ("trustBoundary", .list), ("warnings", .list),
   ("notAnalysed", .list)]

/-- **What is saved has exactly the members the reading expects, in that order.**

**保存する文書の項目は、読み取りが受け付ける項目と、順番まで同じである。**

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `g` — 要件体系と証拠の出どころ。例: 定数 `Shop.systems` と `Shop.evidence`
* `r` — 検証の報告。例: 成立した報告
* `x` — 成果物から読み取った実装。例: `mart.valid_orders` の依存閉包
* `ids` — 保存する識別。例: 仕様 `sha256:7a…` など
* `fs` — 保存する文書の項目の並び -/
theorem document_members (i : Input) (g : Origin) (r : Report) (x : Implementation)
    (ids : Identities) (fs : List (String × Json)) (h : document i g r x ids = some fs) :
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

/-- 意味: 読み取った、保存された検証結果。対象、記録されている識別、実装、文書の項目。 -/
structure Document where
  target : String
  identities : Identities
  implementation : Implementation
  content : Json

def feeds : List Char → List Char
  | [] => []
  | c :: cs =>
    match c, cs with
    | '\r', '\n' :: rest => '\n' :: feeds rest
    | c, cs => c :: feeds cs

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

/-- What a document that says "established" must state: there is at least one proposition,
and the result of every proposition and of normal execution is `proved`. -/
def rowsProved (j : Json) : Bool :=
  let rows := ((j.get? "propositions").bind (·.items?)).getD []
  !rows.isEmpty &&
    (rows ++ [(j.get? "normalExecution").getD .null]).all fun x =>
      x.getStr? "result" == some "proved"

/-- The exit code and the rows agree with the member `established`. -/
def consistent (j : Json) : Bool :=
  let zero : Bool := match j.get? "exit" with
    | some (.num t) => t == "0"
    | _ => false
  match j.get? "established" with
  | some (.bool true) => zero && rowsProved j
  | some (.bool false) => !zero
  | _ => false

/-- **The reading of a saved result.** `text` is the content of the file, `j` the JSON value
parsed from it. The document is untrusted input; everything it has to satisfy is checked,
in this order, and the first violation is the reason of the refusal:

1. the member `schema` names the format of this version;
2. the file is as it was when its first line was written: that line carries the hash of the
   rest (`Effects.unchanged`), line ends apart;
3. it has exactly the members of the format, each with its shape;
4. the implementation can be read, is about the target the document names, and has the
   identification the document states;
5. the document does not contradict itself: it says "established" exactly when its exit
   code is 0, and then every proposition and normal execution are stated as proved.

意味: 保存した検証結果の読み取り。文書は信頼しない入力として扱い、上の 5 つを順に確かめ、最初に
満たさなかったものを理由として断る。受け付けた文書が本物であること（Flowtract が書いたこと）は、
これでは分からない。 -/
def read (hash : String → String) (text : String) (j : Json) : Except String Document :=
  if j.getStr? "schema" ≠ some format then
    .error (match j.getStr? "schema" with
      | some s => "its format is " ++ quote s ++ ", which this version of Flowtract does not read (it reads " ++
          format ++ "); write it again with `flowtract verify --save-result` of this version"
      | none => "it is not a saved verification result: it names no format (expected " ++ format ++ ")")
  else if Effects.unchanged hash (lineFeeds text) ≠ true then
    .error "it was changed after it was written: its first line does not carry the SHA-256 of the rest; write it again with `flowtract verify --save-result`"
  else if hasExactly j ("generated" :: members.map (·.1)) ≠ true then
    .error ("its members are not those of the format " ++ format)
  else if (members.all fun m => ((j.get? m.1).map m.2.fits).getD false) ≠ true then
    .error ("a member does not have the form the format " ++ format ++ " gives it")
  else
    match (j.get? "implementation").bind implementationIn, j.getStr? "target", j.get? "identity" with
    | some x, some target, some ids =>
      if x.target ≠ target then
        .error "its implementation is about another target than the one it names"
      else if identitiesIn ids .implementation ≠ some (x.digest hash) then
        .error "the SQL and the dependencies it shows do not have the identification of the implementation it states"
      else if consistent j ≠ true then
        .error "it contradicts itself: whether the verification is established, the exit code and the results of the propositions and of normal execution disagree"
      else
        .ok { target, identities := identitiesIn ids, implementation := x
              content := .obj (members.filterMap fun m => (j.get? m.1).map fun v => (m.1, v)) }
    | _, _, _ => .error "its implementation, its target or its identification cannot be read"

/-- **What is accepted is of the known format, has a first line that fits the rest, does not
contradict itself, and the SQL it shows is the SQL its identification is about.** Anything
else is refused.

**受け付けるのは、知っている形式と版の文書で、1 行目のハッシュ値が残りの内容と合い、自分自身と矛盾せず、
表示する SQL と依存先が、記録されている実装の識別どおりのものだけである。** 本物であること（Flowtract が
書いたこと）は、この命題は述べていない。ハッシュ値は、だれでも計算して書ける。

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `text` — ファイルの内容。例: `shop.mart.valid_orders.flowtract-result.json` の内容
* `j` — その内容を JSON として読んだ値
* `d` — 読み取った結果 -/
theorem read_accepted (hash : String → String) (text : String) (j : Json) (d : Document)
    (h : read hash text j = .ok d) :
    j.getStr? "schema" = some format ∧ Effects.unchanged hash (lineFeeds text) = true ∧
      consistent j = true ∧ d.identities .implementation = some (d.implementation.digest hash) ∧
      d.implementation.target = d.target := by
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
  · split at h
    · cases h
    rename_i ht
    split at h
    · cases h
    rename_i hi
    split at h
    · cases h
    rename_i hc
    cases h
    exact ⟨Decidable.not_not.1 hf, Decidable.not_not.1 hu, Decidable.not_not.1 hc,
      Decidable.not_not.1 hi, Decidable.not_not.1 ht⟩
  · cases h

/-! ## The comparison, as it is shown -/

/-- One identification of the present object per kind: the value, or why there is none.

意味: 現在の対象の識別。種類ごとに、値、または、無い理由。 -/
abbrev Current := Kind → Except String String

def Current.identities (c : Current) : Identities := fun k => (c k).toOption

def comparisonName : Comparison → String
  | .equal => "equal"
  | .different => "different"
  | .missing => "missing"

def comparisonsJson (saved : Identities) (c : Current) : Json :=
  .arr (Kind.all.map fun k =>
    .obj [("identification", .str k.name), ("about", .str k.text),
      ("saved", optStr (saved k)), ("current", optStr (c.identities k)),
      ("result", .str (comparisonName (compare (saved k) (c.identities k)))),
      ("whyNotAvailable", match c k with
        | .error e => .str e
        | .ok _ => .null)])

/-- What the state means, shown with it.

意味: 対応の状態の意味。状態に必ず添えて示す。 -/
def Correspondence.text : Correspondence → String
  | .corresponds => "Every identification listed is equal in the saved result and in what this catalog was generated from, at the moment it was generated. Nothing was verified again, and it is not known whether Flowtract wrote the file."
  | .needsReverification => "At least one identification differs: the saved result is about another object than the present one. Run `flowtract verify` for the present specification, implementation and proofs; nothing of the saved result is a result about them."
  | .cannotBeConfirmed => "No identification that could be compared differs, but at least one could not be compared. Whether the saved result is about the present object is not known."

/-- **A saved result as the catalog carries it**: the state and every comparison beside the
document, so that no result is given without what it was matched to.

意味: カタログのデータに入れる、保存された検証結果 1 件。対応の状態、比べた識別ごとの値と結果、文書の内容。
状態なしに結果だけを渡すことはない。 -/
def shownJson (file : String) (d : Document) (c : Current) : Json :=
  let s := correspondence d.identities c.identities
  .obj [("file", .str file), ("target", .str d.target), ("correspondence", .str s.name),
    ("correspondenceText", .str s.text), ("comparisons", comparisonsJson d.identities c),
    ("result", d.content)]

end Flowtract.Verify.Saved
