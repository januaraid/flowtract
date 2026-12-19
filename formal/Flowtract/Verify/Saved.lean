import Flowtract.Verify.Render
import Flowtract.Adapter.Read
import Flowtract.Analyzer.Pinned
import Flowtract.Verify.ReportJa

/-!
# Flowtract.Verify.Saved — a verification result saved for review

A user who wants to keep a result of `verify` beside the specification, the implementation
and the proofs names a directory (`--save-result`); without it nothing is saved. What is
written is one document, `flowtract-saved-result/2`, meant to be kept in a version control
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
  not know and a document that contradicts itself are refused with a reason;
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

**What the judgement says and what it does not.** *Corresponds* means that every
identification listed here is present on both sides and equal (`corresponds_iff`), at the
moment the comparison was made. Among them are the source files: `docs` hashes the files of
the project and of its packages required by a local path as they are when it runs, by the
rule `verify` copies them by, and compares the bytes (line ends included: a version control
system that converts line ends makes the sources differ). An edited source of that copy that
was not compiled again is therefore a difference (`sources_differ` states the step from two
different identifications of the sources to "needs re-verification"; that two different
lists give different identifications rests on the hash function and is not proved). The
identifications of the specification, the schemas, the proofs and the semantics of the
project are computed by `docs` from the compiled project (`.lake/build`), which `verify`
does not update: a compiled project older than its sources can make them differ although the
sources agree (needs re-verification, a false alarm on the safe side). **The scope of the
comparison of sources is the copy of `verify`**: a file the build reads that is not in it —
a file read while elaborating by an absolute path (`include_str` of a place outside the
project), the sources of a package required at a revision of a repository as they lie in
`.lake/packages` — is compared by no identification; when such a file was changed and the
compiled project was not built again, the stale compiled project can give the saved
identifications, and the saved result is shown as *corresponds* although a new `verify`
would verify another specification. This is the existing trust boundary of the code of the
project and of the packages at a fixed revision. It does not mean that Flowtract wrote the document: the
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
def format : String := "flowtract-saved-result/2"

/-! ## The identifications that are compared -/

/-- **What a saved result is about, as far as it is compared.** A closed list.

意味: 保存した検証結果が何についてのものかを表す識別のうち、現在の対象と比べるものの種類。これ以外は
比べない。

例: 仕様の識別、実装の識別、証明の識別。 -/
inductive Kind where
  /-- 意味: フレームワーク、SQL の方言、実行エンジンの組。例: `dataform, googlesql, bigquery`。 -/
  | configuration
  /-- 意味: `verify` がビルド領域に写したソースファイル。プロジェクトと、ローカルのパスで指定された
  パッケージのファイルの、ディレクトリからのパスと、中身の SHA-256。 -/
  | sources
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
  [.configuration, .sources, .specification, .schemas, .implementation, .proofs, .projectSemantics,
   .toolSemantics, .analyzer]

theorem Kind.mem_all (k : Kind) : k ∈ Kind.all := by cases k <;> simp [Kind.all]

def Kind.name : Kind → String
  | .configuration => "configuration"
  | .sources => "sources"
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
  | .sources => "the source files of the Lean project and of the packages it requires by a local path, as verify copies them into its build area (directories named .lake, .flowtract and .git left out): each file by its path below the directory of the project or of the package and the SHA-256 of its bytes"
  | .specification => "the requirement systems the project declares, and the statements, assumptions and definitions they depend on"
  | .schemas => "the declared schemas of the external input tables"
  | .implementation => "the target, and of every node of its dependency closure the name, the kind, the compiled SQL and the declared dependencies"
  | .proofs => "the evidence and the theorems it names, with the content of the proofs"
  | .projectSemantics => "the formal semantics of the Flowtract package the project is built against"
  | .toolSemantics => "the formal semantics built into the Flowtract tool"
  | .analyzer => "the GoogleSQL analyzer module and its descriptor set"

/-- 意味: 識別の種類ごとの、何を識別するかの日本語の文（カタログの画面に示す。`Kind.text` と同じ内容）。 -/
def Kind.textJa : Kind → String
  | .configuration => "フレームワーク、SQL の方言、実行エンジン"
  | .sources => "Lean のプロジェクトと、ローカルのパスで要求するパッケージのソースファイル（verify が作業領域に写す範囲。.lake、.flowtract、.git という名前のディレクトリを除く）。ファイルごとの、プロジェクトかパッケージのディレクトリから見たパスと、内容の SHA-256"
  | .specification => "プロジェクトが宣言する要件体系と、それが依存する文・前提・定義"
  | .schemas => "外部の入力テーブルの、宣言されたスキーマ"
  | .implementation => "検証対象と、その依存の閉包のすべてのノードの名前・種類・コンパイル済みの SQL・宣言された依存"
  | .proofs => "証拠と、それが挙げる定理（証明の内容を含む）"
  | .projectSemantics => "プロジェクトがビルドされた Flowtract パッケージの形式意味論"
  | .toolSemantics => "Flowtract のツールに組み込まれた形式意味論"
  | .analyzer => "GoogleSQL の解析器のモジュールと、その記述子の集合"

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
  /-- 意味: 違うものは無いが、どちらかに無い識別がある。一致を確認できない。 -/
  | cannotBeConfirmed
  deriving DecidableEq, Repr

def Correspondence.name : Correspondence → String
  | .corresponds => "corresponds"
  | .needsReverification => "needsReverification"
  | .cannotBeConfirmed => "cannotBeConfirmed"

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

/-- **The identification of the sources**: the hash of the whole list (places, paths and
contents, in the order given: the shell sorts it). A file that was changed, added, removed
or moved changes the list.

意味: ソースの識別。一覧全体（置き場所、パス、中身のハッシュ値）のハッシュ値。変更、追加、削除、移動の
どれでも、一覧が変わる。 -/
def sourcesDigest (sha : String → String) (xs : List SourceFile) : String :=
  "sha256:" ++ sha (renderJson (sourcesJson xs))

def sourceIn (j : Json) : Option SourceFile :=
  if j.keys.length == 3 && ["place", "path", "sha256"].all j.keys.contains then do
    pure { place := ← j.getStr? "place", path := ← j.getStr? "path", sha256 := ← j.getStr? "sha256" }
  else none

/-- The source files a document lists. -/
def sourcesIn (j : Json) : Option (List SourceFile) := do
  (← (← j.get? "sources").items?).mapM sourceIn

/-- 題名: 保存した結果と現在のソースファイルの一覧の識別が違えば、ほかの識別によらず「再検証が必要」と判定される

**Two different identifications of the source files give "needs re-verification".** When
the saved result records the identification of one list of source files, `docs` computes the
identification of another list, and the two identifications differ — which is a hypothesis
of this theorem —, the saved result needs re-verification, whatever the other
identifications say. That two different lists give different identifications is not stated
here: it rests on the hash function (and on the injectivity of the rendering of the list,
which is not proved).

**ソースファイルの一覧の識別が違えば「再検証が必要」になる。** 保存した結果が記録したソースの一覧の識別と、
`docs` が現在のファイルから計算した一覧の識別が違えば（これはこの定理の仮定である）、ほかの識別がどうであっても
「再検証が必要」と判定される。違う一覧から違う識別が計算されることは、この定理は述べていない。それは
ハッシュ関数に任されている（一覧の書き方が単射であることも証明していない）。

変数:
* `sha` — ハッシュ関数。例: SHA-256 の 16 進表記
* `saved` — 保存した結果が記録している識別
* `current` — 現在の対象から計算した識別
* `a` — 保存した結果のソースファイルの一覧。例: `Shop/Requirements.lean` とその SHA-256 など
* `b` — 現在のソースファイルの一覧。例: 題名を書き換えた `Shop/Requirements.lean` とその SHA-256 など -/
theorem sources_differ (sha : String → String) (saved current : Identities)
    (a b : List SourceFile) (ha : saved .sources = some (sourcesDigest sha a))
    (hb : current .sources = some (sourcesDigest sha b))
    (hd : sourcesDigest sha a ≠ sourcesDigest sha b) :
    correspondence saved current = .needsReverification := by
  have ne : ∀ xs, sourcesDigest sha xs ≠ "" := by
    intro xs h
    have := congrArg String.length h
    simp [sourcesDigest] at this
  exact (needsReverification_iff saved current).2
    ⟨.sources, _, _, ne a, ne b, hd, ha, hb⟩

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
   ("sources", .list),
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

/-- The conditions of a verification, in the order every report lists them.

意味: 検証の条件の、どの報告も並べる順の一覧（12 個）。 -/
def conditionOrder : List VerifyCondition :=
  [.evidenceConsistent, .wellFormed, .target, .specification, .bindings,
   .evidenceMatched, .implementation, .environment, .support, .types, .nonempty,
   .obligations]

/-- 題名: 検証の報告は、検証の 12 個の条件をいつも決まった順に並べる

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
  pure { conditions, rows := rows ++ run }

/-- **The members a document has to have, computed from the rest of it**: whether the
verification is established, the exit code, the reason and the first line from its summary
and its target; the notice and the trust statements are those of this version.

意味: 文書の残りの内容から計算した、文書が持つべき項目の値。成立したか、終了コード、理由、最初の行は、
要約と対象から計算する。読み手への注意と信頼境界の文は、この版の決まった文である。 -/
def expected (j : Json) : Option (List (String × Json)) := do
  let target ← j.getStr? "target"
  let s ← summaryIn j
  pure [("established", .bool s.established), ("exit", nat s.exitCode),
    ("reason", verifiedReason s), ("message", .str (verifiedHeadline target s)),
    ("notice", strs notice), ("trustBoundary", strs (Translate.trustStatements ++ trustStatements))]

/-- What a document that says "established" must state besides: there is at least one
proposition, the result of every proposition and of normal execution is `proved`, and no
counterexample is listed. -/
def rowsProved (j : Json) : Bool :=
  let rows := ((j.get? "propositions").bind (·.items?)).getD []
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

mutual
/-- 意味: JSON の値の、オブジェクトの項目を名前の順に並べ直したもの（どの深さでも）。JSON のオブジェクトには
順序が無く、読み取りが項目の順を保つとは限らないので、比べるときはこの形にそろえる。 -/
def canonical : Json → Json
  | .arr xs => .arr (canonicalItems xs)
  | .obj fs => .obj ((canonicalFields fs).mergeSort fun a b => decide (a.1 ≤ b.1))
  | x => x
def canonicalItems : List Json → List Json
  | [] => []
  | x :: xs => canonical x :: canonicalItems xs
def canonicalFields : List (String × Json) → List (String × Json)
  | [] => []
  | (k, v) :: fs => (k, canonical v) :: canonicalFields fs
end

/-- 意味: 2 つの JSON の値が、オブジェクトの項目の順を除いて同じ書き方になるか。 -/
def sameJson (a b : Json) : Bool := renderJson (canonical a) == renderJson (canonical b)

/-- **The document does not contradict itself**, as far as this is checked: every member of
`expected` is written as it is computed from the rest (`sameJson`: the order of the members
of an object apart), and a document that says
"established" states every proposition and normal execution as proved and no
counterexample.

意味: 文書が自分自身と矛盾しない（確かめる範囲で）。`expected` のどの項目も、残りの内容から計算した
とおりに書かれていて、「成立」と書いた文書では、どの命題も正常実行も証明済みで、反例が無い。 -/
def consistent (j : Json) : Bool :=
  match expected j with
  | none => false
  | some fs =>
    (fs.all fun m => ((j.get? m.1).map (sameJson m.2)) == some true) &&
      (match j.get? "established" with
        | some (.bool true) => rowsProved j
        | _ => true)

/-- **The reading of a saved result.** `text` is the content of the file, `j` the JSON value
parsed from it. The document is untrusted input; everything it has to satisfy is checked,
in this order, and the first violation is the reason of the refusal:

1. the member `schema` names the format of this version;
2. the file is as it was when its first line was written: that line carries the hash of the
   rest (`Effects.unchanged`), line ends apart;
3. it has exactly the members of the format, each with its shape;
4. the implementation can be read, is about the target the document names, and has the
   identification the document states; the list of source files can be read and has the
   identification of the sources the document states;
5. its conditions are exactly the twelve conditions of a verification, each once and in the
   order every report lists them (`conditionsClosed`);
6. the document does not contradict itself (`consistent`): whether it is established, its
   exit code, its reason and its first line are what they are computed to be from its
   conditions and the results of its propositions; its notice and its trust statements are
   those of this version; and when it says "established", every proposition and normal
   execution are stated as proved and no counterexample is listed.

意味: 保存した検証結果の読み取り。文書は信頼しない入力として扱い、上の 6 つを順に確かめ、最初に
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
    match (j.get? "implementation").bind implementationIn, j.getStr? "target", j.get? "identity",
        sourcesIn j with
    | some x, some target, some ids, some src =>
      if x.target ≠ target then
        .error "its implementation is about another target than the one it names"
      else if identitiesIn ids .implementation ≠ some (x.digest hash) then
        .error "the SQL and the dependencies it shows do not have the identification of the implementation it states"
      else if identitiesIn ids .sources ≠ some (sourcesDigest hash src) then
        .error "the source files it lists do not have the identification of the sources it states"
      else if conditionsClosed j ≠ true then
        .error "its conditions are not exactly the twelve conditions of a verification, each once and in the order a report lists them"
      else if consistent j ≠ true then
        .error "it contradicts itself: whether the verification is established, the exit code, the reason or the first line is not what its conditions and the results of its propositions give, its notice or its trust statements are not those of this version, or it says established and lists a proposition that is not proved or a counterexample"
      else
        .ok { target, identities := identitiesIn ids, implementation := x
              content := .obj (members.filterMap fun m => (j.get? m.1).map fun v => (m.1, v)) }
    | _, _, _, _ => .error "its implementation, its list of source files, its target or its identification cannot be read"

/-- 題名: 読み取りが受け付ける保存結果は、既知の形式で 1 行目が残りと合い、12 個の条件を順に並べ、自分と矛盾せず、SQL とソースが記録された識別どおりである

**What is accepted is of the known format, has a first line that fits the rest, states
exactly the conditions of a verification in their order (`conditionsClosed`), does not
contradict itself (`consistent`), the SQL it shows is the SQL its identification of the
implementation is about, and the source files it lists are those its identification of the
sources is about.** Anything else is refused. Not stated: that the document is authentic,
and that a document `verify` writes is accepted — the agreement of the writer and this
reading is no theorem and rests on the finite runs of `scripts/check_saved_results.py`.

**受け付けるのは、知っている形式と版の文書で、1 行目のハッシュ値が残りの内容と合い、条件がちょうど検証の
12 個の条件をその順に並べたもので（`conditionsClosed`）、自分自身と矛盾せず
（`consistent`）、表示する SQL と依存先が、記録されている実装の識別どおりのもので、並べたソースファイルが、
記録されているソースの識別どおりのものだけである。** 本物であること（Flowtract が書いたこと）は、この
命題は述べていない。ハッシュ値は、だれでも計算して書ける。`verify` が書いた文書をこの読み取りが受け付ける
こと（書き手と読み手の一致）も、この命題は述べていない。それは定理ではなく、`check_saved_results.py` の実行
（有限回）で確かめているだけである。

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `text` — ファイルの内容。例: `shop.mart.valid_orders.flowtract-result.json` の内容
* `j` — その内容を JSON として読んだ値
* `d` — 読み取った結果 -/
theorem read_accepted (hash : String → String) (text : String) (j : Json) (d : Document)
    (h : read hash text j = .ok d) :
    j.getStr? "schema" = some format ∧ Effects.unchanged hash (lineFeeds text) = true ∧
      conditionsClosed j = true ∧ consistent j = true ∧ d.identities .implementation = some (d.implementation.digest hash) ∧
      d.implementation.target = d.target ∧
      ∃ src, sourcesIn j = some src ∧ d.identities .sources = some (sourcesDigest hash src) := by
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
  · rename_i x target ids src _ _ _ hsrc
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
      Decidable.not_not.1 hi, Decidable.not_not.1 ht, src, hsrc, Decidable.not_not.1 hs⟩
  · cases h

/-- 題名: 自分と矛盾しない保存結果では、成立したか・終了コード・理由などの項目が、残りの内容から計算したとおりに書かれている

**In a document that does not contradict itself, the members `established`, `exit`,
`reason`, `message`, `notice` and `trustBoundary` are written exactly as they are computed
from the rest** (`expected`; the order of the members of an object apart). This is the
unfolding of `consistent`, nothing more.

**自分自身と矛盾しない文書では、成立したか、終了コード、理由、最初の行、読み手への注意、信頼境界の
文が、残りの内容から計算したとおりに書かれている。** したがって、たとえば「成立した」と書き換えるには、
条件と命題の結果も書き換えなければならず、そうした文書は、ほかの項目どおりに読まれる。

変数:
* `j` — 保存された検証結果として読んだ JSON の値
* `fs` — 残りの内容から計算した項目の値
* `m` — その項目の 1 つ。例: `message` と、要約から計算した最初の行 -/
theorem consistent_expected (j : Json) (h : consistent j = true) :
    ∃ fs, expected j = some fs ∧ ∀ m ∈ fs, ∃ v, j.get? m.1 = some v ∧ sameJson m.2 v = true := by
  unfold consistent at h
  split at h
  · cases h
  · rename_i fs he
    refine ⟨fs, he, fun m hm => ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have hm' := h.1 m hm
    cases hv : j.get? m.1 with
    | none => simp [hv] at hm'
    | some v => exact ⟨v, rfl, by simpa [hv] using hm'⟩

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
    .obj [("identification", .str k.name), ("about", .str k.text), ("aboutJa", .str k.textJa),
      ("saved", optStr (saved k)), ("current", optStr (c.identities k)),
      ("result", .str (comparisonName (compare (saved k) (c.identities k)))),
      ("whyNotAvailable", match c k with
        | .error e => .str e
        | .ok _ => .null)])

/-- What the state means, shown with it.

意味: 対応の状態の意味。状態に必ず添えて示す。 -/
def Correspondence.text : Correspondence → String
  | .corresponds => "Every identification listed is equal in the saved result and in the present object as docs computed it when this catalog was generated: the source files of the Lean project and of its packages named by a local path (path and SHA-256 of every file, as verify copies them), the compiled artifacts named to docs, the framework, dialect and engine, the specification, the declared schemas, the proofs and the semantics computed from the compiled project, and the analyzer. This is a match of what was recorded with what was found at that moment, not a verification: nothing was verified again, and it is not known whether Flowtract wrote the file."
  | .needsReverification => "At least one identification differs: the saved result is about another object than the present one. Run `flowtract verify` for the present specification, implementation and proofs; nothing of the saved result is a result about them. (If the sources are equal and only identifications computed from the compiled project differ, the compiled project .lake/build may be older than its sources: `lake build` and generate the catalog again.)"
  | .cannotBeConfirmed => "No identification that could be compared differs, but at least one could not be compared. Whether the saved result is about the present object is not known."

/-- 意味: 対応の状態の意味を日本語で言う文（`Correspondence.text` と同じ内容。画面に示す）。 -/
def Correspondence.textJa : Correspondence → String
  | .corresponds => "比べた識別は、保存された結果と、このカタログを生成した時点で docs が求めた現在の対象とで、すべて等しい。比べたのは、Lean のプロジェクトとローカルのパスで要求するパッケージのソースファイル（verify が写すとおりの、すべてのファイルのパスと SHA-256）、docs に渡したコンパイル済み成果物、フレームワーク・方言・実行エンジン、仕様、宣言されたスキーマ、証明、コンパイル済みのプロジェクトから求めた意味論、解析器である。これは記録されたものと、その時点で見つかったものの照合で、検証ではない。検証をやり直してはおらず、ファイルを Flowtract が書いたことも確かめていない。"
  | .needsReverification => "違う識別が 1 つ以上ある。保存された結果は、現在の対象とは別の対象についての結果である。現在の仕様・実装・証明については flowtract verify を実行し直す。保存された結果のどの内容も、現在の対象についての結果ではない。（ソースが等しく、コンパイル済みのプロジェクトから求めた識別だけが違うときは、.lake/build がソースより古い可能性がある。lake build をしてカタログを生成し直す。）"
  | .cannotBeConfirmed => "比べられた識別に違うものは無いが、比べられなかった識別が 1 つ以上ある。保存された結果が現在の対象についてのものかどうかは分からない。"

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

/-- **A saved result as the catalog carries it**: the state and every comparison beside the
document, so that no result is given without what it was matched to.

意味: カタログのデータに入れる、保存された検証結果 1 件。対応の状態、比べた識別ごとの値と結果、文書の内容。
状態なしに結果だけを渡すことはない。文書の英語の定型文の日本語の訳を、訳す英語の文と組にして添える
（`ReportJa.pairs`。英語の文と完全に一致するものだけ）。 -/
def shownJson (file : String) (d : Document) (c : Current) : Json :=
  let s := correspondence d.identities c.identities
  .obj [("file", .str file), ("target", .str d.target), ("correspondence", .str s.name),
    ("correspondenceText", .str s.text), ("correspondenceTextJa", .str s.textJa),
    ("comparisons", comparisonsJson d.identities c),
    ("result", d.content),
    -- the Japanese of the fixed English texts of the document, each with the exact English it translates
    ("textsJa", .arr ((ReportJa.pairs d.content).map fun (e, j) => .arr [.str e, .str j])),
    -- per counterexample, the declared columns its data leave out
    ("leftOut", leftOutJson d.content)]

end Flowtract.Verify.Saved
