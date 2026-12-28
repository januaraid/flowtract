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
open Proto (Msg)
open GoogleSql.Tree (Stmt Meaning Tables)
open GoogleSql.Core (Err)

/-- 意味: BigQuery が文字列をどう受け取るか。

* `acts` — 送った文字列が、どの働きの並びであるか。受け取れない文字列では「なし」
* `resolves` — 解析器の形の答えが、BigQuery がその文字列をどう解くかを、正しく述べること。同じことを述べる答えは、いくつあってもよい（番号の付け方など） -/
structure Speech where
  acts : String → Option (List Act)
  resolves : String → Msg → Prop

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

意味: `tables` の要素 `t` が、問い合わせ `sql` 1 つから、実行のたびに作り直す、通常のテーブル `T` であること。前後に送る SQL、分割やクラスタ化などの BigQuery の設定、実行時に SQL を作るプログラムは、どれも無い。無効にされてもいない。名前は、一時テーブルの名前の形ではない。 -/
structure Dataform.Plain (t : Json) (T sql : String) : Prop where
  target : ∃ o, t.get? "target" = some o ∧ Names o T
  type : t.getStr? "type" = some "table"
  enumType : t.getStr? "enumType" = some "TABLE"
  query : t.getStr? "query" = some sql
  bare : t.get? "preOps" = none ∧ t.get? "postOps" = none ∧ t.get? "bigquery" = none
  compiled : t.get? "jitCode" = none ∧ (t.get? "actionDescriptor").bind (·.getStr? "compilationMode") ≠ some "ACTION_COMPILATION_MODE_JIT"
  enabled : (t.get? "disabled").bind Json.bool? ≠ some true
  lasts : lasting T = true

/-- 意味: 要素 `t` の待つものが、どれも、実行する要素でないこと。待つものは、宣言された入力だけになる。 -/
def Dataform.Alone (j t : Json) : Prop :=
  ∀ o ∈ Dataform.section t "dependencyTargets", ∀ T, Dataform.Names o T → ∀ k ∈ ["tables", "operations", "assertions", "notebooks", "dataPreparations", "propertyGraphs"], ∀ a ∈ Dataform.section j k,
    ∀ o', a.get? "target" = some o' → ¬ Dataform.Names o' T

/-! ## The texts -/

/-- 意味: テーブル `T` を、問い合わせ `sql` から作り直す文。 -/
def Dataform.creating (T sql : String) : String := "create or replace table `" ++ T ++ "` as " ++ sql

/-- 意味: ビュー `T` を、あれば消す文。 -/
def dropping (T : String) : String := "drop view if exists `" ++ T ++ "`"

/-- **The texts of the job for a plain table**, in their order. The tool looks once, before the run, at what stands under the name; a view there is dropped first, because `CREATE OR REPLACE TABLE` does not replace a view. Whether a full refresh is asked changes
nothing for such a table.

意味: 通常のテーブル `T` のために送るジョブの文。`object` は、その名前に、ツールが実行の前に見たもの。文は `;` で区切られ、1 つのジョブとして送られる。データセットが無ければ、ツールは、同じジョブの中で、`create schema if not exists` の後のブロックに、文の全体を入れる。その形は、ここにはまだ書いていない。 -/
def Dataform.texts (T sql : String) (object : Object) : List String :=
  (if object = .view then [dropping T] else []) ++ [creating T sql]

/-- 意味: 文 `ts` を 1 つのジョブとして送ったときの働き。どれかの文の意味が無ければ「なし」。 -/
def Speech.job (speech : Speech) (ts : List String) : Option (List Act) := (ts.mapM speech.acts).map List.flatten

/-- 意味: 通常のテーブル `T` を作るノード。待つノードは無い。設定が無いので、期限の宣言も無い。 -/
def Dataform.node (speech : Speech) (T sql : String) : Node :=
  ⟨T, [], false, fun look => (speech.job (texts T sql (look.object T))).map ([·]), fun _ => [(creating T sql, speech.resolves (creating T sql))]⟩

/-- **What the tool runs for the final table `T`.**

意味: 対象 `T` と、それが待つものを、渡された成果物からツールが実行するときの、ノードが `ns` であること。

いまあるのは、入力だけを読む、通常のテーブル 1 つの場合だけである。 -/
def Sent (i : StepInput) (speech : Speech) (T : String) (ns : List Node) : Prop :=
  ∃ j, Dataform.Compiled i.read j ∧ ∃ t ∈ Dataform.section j "tables", ∃ sql, Dataform.Plain t T sql ∧ Dataform.Alone j t ∧ ns = [Dataform.node speech T sql]

/-! ## The meaning of a text -/

/-- 意味: 今回の実行の渡された答えの中に、テーブル `T` のための文 `text` への答え `m` があること。答えは、今回の実行が `T` のために知らせた表 `ts` とともに尋ねたもので、`blind` は、読むときに値の意味を持たないものとする列。どちらも、渡されたものから 1 つに決まる
（`Translate.Asked.unique`）。 -/
def Heard (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) (T text : String) (blind : String → List Nat) (m : Msg) : Prop :=
  ∃ ds ts r, Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Translate.Asked sha i T ts blind ∧ (∀ t ∈ ts, ∃ u ∈ i.declared, u.table = t.table ∧ t = { u with expires := t.expires }) ∧
    Translate.request ds ts cs T text = .ok r ∧ Translate.Answered ds i.responses r m

/-- **Two answers to one text are one answer.** So `Spoken.created` never asks two different things of one text. -/
theorem Heard.unique {sha : ByteArray → String} {i : StepInput} {cs} {T text : String} {b b' : String → List Nat} {m m' : Msg} (h : Heard sha i cs T text b m) (h' : Heard sha i cs T text b' m') : b = b' ∧ m = m' := by
  obtain ⟨ds, ts, r, h1, h2, -, h3, resp, p, h4, h5, h6⟩ := h
  obtain ⟨ds', ts', r', g1, g2, -, g3, resp', p', g4, g5, g6⟩ := h'
  obtain ⟨rfl, rfl⟩ := h2.unique g2
  cases h1.symm.trans g1; cases h3.symm.trans g3; cases h4.symm.trans g4; cases h5.symm.trans g5; cases h6.symm.trans g6
  exact ⟨rfl, rfl⟩

/-- 意味: 文 `text` への答え `m` を、`blind` の列を値の意味を持たないものとして、問い合わせ `q` と読むこと。 -/
abbrev Saying := (blind : String → List Nat) → (text : String) → (m : Msg) → (q : Stmt) → Prop

/-- 意味: Flowtract の読み取り（`Tree.read`）が、そう読むこと。 -/
def readAs (cs : List Translate.ContractDecl) : Saying := fun blind text m q =>
  GoogleSql.Tree.read (Translate.treeDecls [] cs).env text (GoogleSql.Tree.stated blind text false (GoogleSql.Tree.createdQuery m)) = .ok q

/-- **The trust in the official analyzer**, and the only thing that is supposed of `Speech`.

意味: 解析器の答えが、BigQuery の受け取り方と合っていること。`cs` は、プロジェクトの契約、`T` は、作り直すテーブル。`Says` は、答えが述べる問い合わせ。

* `resolved` — 今回の実行の答えの中に、`T` のための文への答えがあれば、それは、BigQuery がその文をどう解くかを、正しく述べている
* `created` — その答えの述べる問い合わせが `q` なら、BigQuery も、その文を、`q` と同じ問い合わせから `T` を作り直す文と受け取る
* `dropped` — ビューを消す決まった形の文は、そのビューを消す文である。解析器には尋ねていない

**`Says` is a parameter**, because what is trusted has to be readable without the function by which Flowtract reads an answer. `one_table_verified` supposes that this function never says anything that `Says` does not. As long as `Says` is `readAs`, the reading stands in the trust: that it drops nothing that
bears on the meaning is proved (`Tree.read_determines`), that it gives each part the right meaning is not. -/
structure Spoken (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) (Says : Saying) (speech : Speech) (T : String) : Prop where
  resolved : ∀ sql blind m, Heard sha i cs T (Dataform.creating T sql) blind m → speech.resolves (Dataform.creating T sql) m
  created : ∀ sql blind m q, Heard sha i cs T (Dataform.creating T sql) blind m → Says blind (Dataform.creating T sql) m q →
    ∃ q', Same q q' ∧ speech.acts (Dataform.creating T sql) = some [.code (.tables [.create T .replace false q'])]
  dropped : speech.acts (dropping T) = some [.drop true T]

theorem creating_apart (T sql : String) : Dataform.creating T sql ≠ dropping T := by
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp [Dataform.creating, dropping, String.toList_append] at this

open Classical in
/-- **There is a BigQuery of this kind for every hand-over**, whatever the analyzer answered. So the trust contradicts nothing that Flowtract is given. -/
theorem spoken_some (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) (T : String) : ∃ speech, Spoken sha i cs (readAs cs) speech T := by
  let P : String → Stmt → Prop := fun text q => ∃ blind m, Heard sha i cs T text blind m ∧ readAs cs blind text m q
  refine ⟨⟨fun text => if text = dropping T then some [.drop true T] else if h : ∃ q, P text q then some [.code (.tables [.create T .replace false h.choose])] else none, fun _ _ => True⟩, fun _ _ _ _ => trivial, fun sql blind m q h1 h2 => ?_, ite_eq_left rfl⟩
  have hx : ∃ q, P (Dataform.creating T sql) q := ⟨q, blind, m, h1, h2⟩
  have e : hx.choose = q := by
    obtain ⟨b', m', h3, h4⟩ := hx.choose_spec
    obtain ⟨rfl, rfl⟩ := h1.unique h3
    exact Except.ok.inj (h4.symm.trans h2)
  refine ⟨q, .refl q, ?_⟩
  dsimp only
  rw [ite_eq_right (creating_apart T sql), dite_eq_left hx, e]

/-- What a plain table sends, once the analyzer's answer about its text is known. -/
theorem Dataform.node_sends {sha : ByteArray → String} {i : StepInput} {cs} {Says : Saying} {speech : Speech} {T sql : String} (h : Spoken sha i cs Says speech T) {q : Stmt}
    (hq : speech.acts (Dataform.creating T sql) = some [.code (.tables [.create T .replace false q])]) (look : Look) :
    (Dataform.node speech T sql).sends look = some [making (decide (look.object T = .view)) T q] := by
  unfold Dataform.node Speech.job Dataform.texts making
  dsimp only
  by_cases e : look.object T = .view
  · simp [e, h.dropped, hq]
  · simp [e, hq]

end Flowtract.Whole
