import Flowtract.Whole.OneVerified

/-!
# Flowtract.Whole.Sent — what the official tool sends for an artifact, and what BigQuery takes the text to mean

The third part of the reference side. It starts at the bytes that were handed over: the artifact as JSON, and nothing Flowtract read from it. It ends at the nodes of a run (`Whole.Node`).

* `Sent` — from the artifact to the nodes and the texts of their jobs. Ground: the source of the official tool (Dataform 3.2.1, `publishTasks` of the CLI)
* `Speech` — what BigQuery takes a text to mean. Nothing is supposed of it but `Spoken`
* `Spoken` — the trust in the official analyzer: where a run of Flowtract holds an answer of the analyzer about a text, BigQuery takes the text to mean the same

**What these definitions have to satisfy** (`docs/whole-run-design.md`): `Sent` depends on what the tool looks at before the run and mentions no outcome of a run. `Spoken` says nothing of runs, failures, values or contents of tables. A text without a meaning
makes its node stop (`Node.Did`), so a missing answer makes a claim fail and never makes a run disappear.

**What is written so far** is a Dataform table of one query that stands alone: `Dataform.Plain` says which entries these are. For every other artifact `Sent` holds of nothing, so nothing is claimed. That is unfinished work and no decision on the range: every
shape Flowtract accepts needs its case here.
-/

namespace Flowtract.Whole

open Adapter (Json ReadInput)
open Translate (StepInput)
open GoogleSql.Tree (Stmt Meaning Tables)
open GoogleSql.Core (Err)

/-- 意味: 文字列を送ったとき、BigQuery がそれをどの働きの並びと受け取るか。受け取れない文字列では「なし」。 -/
abbrev Speech := String → Option (List Act)

/-! ## The artifact -/

/-- 意味: 渡された成果物が、Dataform のコンパイル結果 `j` であること。 -/
def Dataform.Compiled (i : ReadInput) (j : Json) : Prop :=
  ∃ a f, i.artifacts.find? (·.option == "compiled") = some a ∧ a.kind = "file" ∧ a.files = [f] ∧ f.json = some j ∧ (j.get? "dataformCoreVersion").isSome = true

/-- 意味: 文書 `j` の、名前 `k` の節の要素。節が無ければ空。 -/
def Dataform.section (j : Json) (k : String) : List Json := ((j.get? k).bind Json.items?).getD []

/-- 意味: 名前を表すオブジェクト `o` が、テーブル `T` を指すこと。 -/
def Dataform.Names (o : Json) (T : String) : Prop :=
  ∃ d s n, o.getStr? "database" = some d ∧ o.getStr? "schema" = some s ∧ o.getStr? "name" = some n ∧ T = d ++ "." ++ s ++ "." ++ n

/-- **An entry that is one table, made anew at every run from one query, with nothing around it.**

意味: `tables` の要素 `t` が、問い合わせ `sql` 1 つから、実行のたびに作り直す、通常のテーブル `T` であること。前後に送る SQL、分割やクラスタ化などの BigQuery の設定、実行時に SQL を作るプログラムは、どれも無い。無効にされてもいない。 -/
structure Dataform.Plain (t : Json) (T sql : String) : Prop where
  target : ∃ o, t.get? "target" = some o ∧ Names o T
  type : t.getStr? "type" = some "table"
  enumType : t.getStr? "enumType" = some "TABLE"
  query : t.getStr? "query" = some sql
  bare : t.get? "preOps" = none ∧ t.get? "postOps" = none ∧ t.get? "bigquery" = none
  compiled : t.get? "jitCode" = none ∧ (t.get? "actionDescriptor").bind (·.getStr? "compilationMode") ≠ some "ACTION_COMPILATION_MODE_JIT"
  enabled : (t.get? "disabled").bind Json.bool? ≠ some true

/-- 意味: 要素 `t` の待つものが、どれも、実行する要素でないこと。待つものは、宣言された入力だけになる。 -/
def Dataform.Alone (j t : Json) : Prop :=
  ∀ o ∈ Dataform.section t "dependencyTargets", ∀ T, Dataform.Names o T → ∀ k ∈ ["tables", "operations", "assertions", "notebooks", "dataPreparations", "propertyGraphs"], ∀ a ∈ Dataform.section j k,
    ∀ o', a.get? "target" = some o' → ¬ Dataform.Names o' T

/-! ## The texts -/

/-- **The texts of the job for a plain table**, in their order. The tool looks once, before the run, at what stands under the name; a view there is dropped first, because `CREATE OR REPLACE TABLE` does not replace a view. Whether a full refresh is asked changes
nothing for such a table.

意味: 通常のテーブル `T` のために送るジョブの文。`object` は、その名前に、ツールが実行の前に見たもの。文は `;` で区切られ、1 つのジョブとして送られる。データセットが無ければ、ツールは、それを作る文も先に送る。テーブルの内容には関わらないので、ここには書かない。 -/
def Dataform.texts (T sql : String) (object : Object) : List String :=
  (if object = .view then ["drop view if exists `" ++ T ++ "`"] else []) ++ ["create or replace table `" ++ T ++ "` as " ++ sql]

/-- 意味: 文 `ts` を 1 つのジョブとして送ったときの働き。どれかの文の意味が無ければ「なし」。 -/
def Speech.job (speech : Speech) (ts : List String) : Option (List Act) := (ts.mapM speech).map List.flatten

/-- 意味: 通常のテーブル `T` を作るノード。待つノードは無い。 -/
def Dataform.node (speech : Speech) (T sql : String) : Node := ⟨T, [], fun look => (speech.job (texts T sql (look.object T))).map ([·])⟩

/-- **What the tool runs for the final table `T`.**

意味: 対象 `T` と、それが待つものを、渡された成果物からツールが実行するときの、ノードが `ns` であること。

いまあるのは、入力だけを読む、通常のテーブル 1 つの場合だけである。 -/
def Sent (i : StepInput) (speech : Speech) (T : String) (ns : List Node) : Prop :=
  ∃ j, Dataform.Compiled i.read j ∧ ∃ t ∈ Dataform.section j "tables", ∃ sql, Dataform.Plain t T sql ∧ Dataform.Alone j t ∧ ns = [Dataform.node speech T sql]

/-! ## The meaning of a text -/

/-- 意味: 2 つの問い合わせが、同じ名前と型の列を出し、どの意味とどのテーブルの上でも、同じ結果を許すこと。解析器の付ける番号などは、違ってよい。 -/
structure Same (q q' : Stmt) : Prop where
  columns : q.output.map (fun c => (c.1, c.2.type)) = q'.output.map fun c => (c.1, c.2.type)
  rows : ∀ (M : Meaning) (x : Tables) r, Stmt.Ev M x q r ↔ Stmt.Ev M x q' r

/-- **The trust in the official analyzer**, and the only thing that is supposed of `Speech`.

意味: 解析器の答えが、BigQuery の受け取り方と合っていること。`cs` は、プロジェクトの契約。

* `created` — 今回の実行の答えの中に、テーブル `T` を作り直す文への答えがあり、それが問い合わせ `q` と読めるなら、BigQuery も、その文を、`q` と同じ問い合わせからテーブル `T` を作り直す文と受け取る。答えは、プロジェクトの宣言した列を持つテーブル `ts` を知らせて得たもの。`q` と読むのは
  Flowtract の処理だが、答えのうち意味に関わる所を落とさないことは、証明してある（`Tree.read_determines`）
* `dropped` — ビューを消す決まった形の文は、そのビューを消す文である。解析器には尋ねていない -/
structure Spoken (i : StepInput) (cs : List Translate.ContractDecl) (speech : Speech) : Prop where
  created : ∀ ds, Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds → ∀ ts, (∀ t ∈ ts, ∃ u ∈ i.declared, u.table = t.table ∧ t = { u with expires := t.expires }) → ∀ T sql q,
    Translate.Answers ds i.responses cs (Translate.treeDecls [] cs).env ts T ("create or replace table `" ++ T ++ "` as " ++ sql) q →
      ∃ q', Same q q' ∧ speech ("create or replace table `" ++ T ++ "` as " ++ sql) = some [.code (.tables [.create T .replace false q'])]
  dropped : ∀ T, speech ("drop view if exists `" ++ T ++ "`") = some [.drop true T]

theorem Same.types {q q' : Stmt} (h : Same q q') : q.types = q'.types := by
  have := congrArg (List.filterMap fun c => c.2.sql?) h.columns
  rw [List.filterMap_map, List.filterMap_map] at this
  exact this

theorem Same.said {q q' : Stmt} (h : Same q q') {cs : List OutputColumn} (hc : q.Columns cs) : q'.Columns cs := by
  have h1 := congrArg (List.map (·.1)) h.columns
  have h2 := congrArg (List.mapM fun c : String × GoogleSql.Tree.Ty => GoogleSql.Tree.sqlType c.2) h.columns
  simp only [List.map_map, List.mapM_map, Function.comp_def] at h1 h2
  exact ⟨h1.symm.trans hc.1, h2.symm.trans hc.2⟩

/-- What a plain table sends, once the analyzer's answer about its text is known. -/
theorem Dataform.node_sends {i : StepInput} {cs} {speech : Speech} (h : Spoken i cs speech) {T sql : String} {q : Stmt}
    (hq : speech ("create or replace table `" ++ T ++ "` as " ++ sql) = some [.code (.tables [.create T .replace false q])]) (look : Look) :
    (Dataform.node speech T sql).sends look = some [making (decide (look.object T = .view)) T q] := by
  unfold Dataform.node Speech.job Dataform.texts making
  dsimp only
  by_cases e : look.object T = .view
  · simp [e, h.dropped, hq]
  · simp [e, hq]

end Flowtract.Whole
