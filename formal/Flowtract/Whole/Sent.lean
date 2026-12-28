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

/-- **What BigQuery takes a text of a job to mean**, behind the texts `before` of the same job: a temporary table, a variable or a function made there has a meaning in it.

意味: BigQuery が、ジョブの中の文字列をどう受け取るか。`before` は、同じジョブの中で、その文字列の前に送る文字列。

* `acts` — 送った文字列が、どの働きの並びであるか。受け取れない文字列では「なし」
* `resolves` — `Line.resolves` のもの。1 つの文なら、その文と答え 1 つの並び、`BEGIN … END` なら、中の文ごとの並びになる。同じことを述べる並びは、いくつあってもよい（番号の付け方など） -/
structure Speech where
  acts : (before : List String) → (text : String) → Option (List Act)
  resolves : (before : List String) → (text : String) → List (String × Msg) → Prop

/-- 意味: 文字列 `ts` を、`before` の後に、順に 1 つのジョブとして送るもの。 -/
def Speech.after (speech : Speech) : List String → List String → List Line
  | _, [] => []
  | before, t :: ts => ⟨t, speech.acts before t, speech.resolves before t⟩ :: speech.after (before ++ [t]) ts

/-- 意味: 文字列 `ts` を、順に 1 つのジョブとして送るもの。 -/
def Speech.job (speech : Speech) (ts : List String) : List Line := speech.after [] ts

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
  /-- No name of the model only (`Adapter.pastName`, `Adapter.seenName`): these have parentheses, which the name of a table in BigQuery cannot have. -/
  real : Adapter.isPastName T = false ∧ Adapter.isSeenName T = false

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

/-- 意味: 通常のテーブル `T` を作るノード。待つノードは無い。設定が無いので、期限の宣言も無い。ツールが倉庫を見るのは、実行の前の 1 度だけである。 -/
def Dataform.node (speech : Speech) (T sql : String) : Node := ⟨T, [], false, fun look => .job (speech.job (texts T sql (look.object T))) .done⟩

/-- **What the tool runs for the final table `T`.**

意味: 対象 `T` と、それが待つものを、渡された成果物からツールが実行するときの、ノードが `ns` であること。

いまあるのは、入力だけを読む、通常のテーブル 1 つの場合だけである。 -/
def Sent (i : StepInput) (speech : Speech) (T : String) (ns : List Node) : Prop :=
  ∃ j, Dataform.Compiled i.read j ∧ ∃ t ∈ Dataform.section j "tables", ∃ sql, Dataform.Plain t T sql ∧ Dataform.Alone j t ∧ ns = [Dataform.node speech T sql]

/-! ## The meaning of a text -/

/-- **What this run of Flowtract holds of the analyzer about a text.** One case per way in which Flowtract asks about it.

意味: 今回の実行の渡された答えの中に、テーブル `T` のための、`before` の後の文字列 `text` への答えがあり、それが並び `as` であること。`blind` は、読むときに値の意味を持たないものとする列。どちらも、渡されたものから 1 つに決まる（`Heard.unique`）。

* `query` — 問い合わせ 1 つのノードの文。前にはビューを消す文しか無い。答えは、今回の実行が `T` のために知らせた表 `ts` とともに尋ねたもの -/
inductive Heard (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) (T : String) : (before : List String) → (text : String) → (blind : String → List Nat) → (as : List (String × Msg)) → Prop
  | query {before text blind m ds ts r} : (∀ b ∈ before, b = dropping T) → Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds → Translate.Asked sha i T ts blind →
      (∀ t ∈ ts, ∃ u ∈ i.declared, u.table = t.table ∧ t = { u with expires := t.expires }) → Translate.request ds ts cs T text = .ok r → Translate.Answered ds i.responses r m → Heard sha i cs T before text blind [(text, m)]

/-- **Two answers to one text are one answer.** So `Spoken.heard` never asks two different things of one text. -/
theorem Heard.unique {sha : ByteArray → String} {i : StepInput} {cs} {T text : String} {before} {b b' : String → List Nat} {as as'} (h : Heard sha i cs T before text b as) (h' : Heard sha i cs T before text b' as') : b = b' ∧ as = as' := by
  obtain ⟨-, h1, h2, -, h3, resp, p, h4, h5, h6⟩ := h
  obtain ⟨-, g1, g2, -, g3, resp', p', g4, g5, g6⟩ := h'
  obtain ⟨rfl, rfl⟩ := h2.unique g2
  cases h1.symm.trans g1; cases h3.symm.trans g3; cases h4.symm.trans g4; cases h5.symm.trans g5; cases h6.symm.trans g6
  exact ⟨rfl, rfl⟩

/-- 意味: 文 `text` への答え `m` を、`blind` の列を値の意味を持たないものとして、問い合わせ `q` と読むこと。 -/
abbrev Saying := (blind : String → List Nat) → (text : String) → (m : Msg) → (q : Stmt) → Prop

/-- 意味: Flowtract の読み取り（`Tree.read`）が、そう読むこと。 -/
def readAs (cs : List Translate.ContractDecl) : Saying := fun blind text m q =>
  GoogleSql.Tree.read (Translate.treeDecls [] cs).env text (GoogleSql.Tree.stated blind text false (GoogleSql.Tree.createdQuery m)) = .ok q

/-- **What the answers to a text say that it does.** One case per form of statement. A case has to demand an answer for every statement in the text that names a table, a function or a value, and to say in the comment beside it which statements have none: only then do the premises that are judged by the answers (`Node.Written`) see all of the text.

意味: 文字列 `text` への答えの並び `as` が、働きの並び `acts` を述べること。`Says` は、答えが述べる問い合わせ。

* `table` — テーブル `T` を問い合わせから作り直す文 -/
inductive Tells (Says : Saying) (T : String) (blind : String → List Nat) : (text : String) → List (String × Msg) → List Act → Prop
  | table {sql m q} : Says blind (Dataform.creating T sql) m q → Tells Says T blind (Dataform.creating T sql) [(Dataform.creating T sql, m)] [.code (.tables [.create T .replace false q])]

/-- 意味: 2 つの働きが、中の問い合わせの、意味を変えない違い（`Same`）のほかは、同じこと。 -/
inductive Act.Same : Act → Act → Prop
  | refl {a} : Act.Same a a
  | create {n mode temp q q'} : Whole.Same q q' → Act.Same (.code (.tables [.create n mode temp q])) (.code (.tables [.create n mode temp q']))
  | view {n q q'} : Whole.Same q q' → Act.Same (.view n q) (.view n q')

/-- **The trust in the official analyzer**, and the only thing that is supposed of `Speech`.

意味: 解析器の答えが、BigQuery の受け取り方と合っていること。`cs` は、プロジェクトの契約、`T` は、ノードの名前。`Says` は、答えが述べる問い合わせ。

* `resolved` — 今回の実行の答えの中に、`T` のための文字列への答えがあり、それが何かの働きを述べていれば、それは、BigQuery がその文字列をどう解くかを、正しく述べている
* `heard` — その答えの述べる働きが `as` なら、BigQuery も、その文字列を、同じ働きと受け取る
* `dropped` — ビューを消す決まった形の文は、そのビューを消す文である。解析器には尋ねておらず、解く名前も値も無い

**`Says` is a parameter**, because what is trusted has to be readable without the function by which Flowtract reads an answer. `one_table_verified` supposes that this function never says anything that `Says` does not. As long as `Says` is `readAs`, the reading stands in the trust: that it drops nothing that
bears on the meaning is proved (`Tree.read_determines`), that it gives each part the right meaning is not. -/
structure Spoken (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) (Says : Saying) (speech : Speech) (T : String) : Prop where
  resolved : ∀ before text blind as acts, Heard sha i cs T before text blind as → Tells Says T blind text as acts → speech.resolves before text as
  heard : ∀ before text blind as acts, Heard sha i cs T before text blind as → Tells Says T blind text as acts → ∃ acts', GoogleSql.Core.Each Act.Same acts acts' ∧ speech.acts before text = some acts'
  dropped : ∀ before, speech.acts before (dropping T) = some [.drop true T] ∧ speech.resolves before (dropping T) []

theorem creating_apart (T sql : String) : Dataform.creating T sql ≠ dropping T := by
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp [Dataform.creating, dropping, String.toList_append] at this

/-- **What a relation has to satisfy to stand for the meaning of an answer.** Without it `Spoken` can hold of no `speech`, and a theorem that supposes it says nothing.

意味: `Says` の、1 つの答えについて述べる問い合わせが、意味を変えない違いのほかは 1 つだけであること。 -/
def Saying.Settled (Says : Saying) : Prop := ∀ blind text m q q', Says blind text m q → Says blind text m q' → Same q q'

theorem readAs_settled (cs : List Translate.ContractDecl) : Saying.Settled (readAs cs) := fun _ _ _ _ _ h h' => by cases Except.ok.inj (h.symm.trans h'); exact .refl _

open Classical in
/-- **There is a BigQuery of this kind for every hand-over**, whatever the analyzer answered, and for every relation that says one thing of an answer. So the trust contradicts nothing that Flowtract is given. -/
theorem spoken_some (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) {Says : Saying} (hsays : Says.Settled) (T : String) : ∃ speech, Spoken sha i cs Says speech T := by
  let P : List String → String → List Act → Prop := fun before text acts => ∃ blind as, Heard sha i cs T before text blind as ∧ Tells Says T blind text as acts
  refine ⟨⟨fun before text => if text = dropping T then some [.drop true T] else if h : ∃ acts, P before text acts then some h.choose else none, fun _ _ _ => True⟩, fun _ _ _ _ _ _ _ => trivial,
    fun before text blind as acts h1 h2 => ?_, fun _ => ⟨ite_eq_left rfl, trivial⟩⟩
  have hx : ∃ acts, P before text acts := ⟨acts, blind, as, h1, h2⟩
  have e : GoogleSql.Core.Each Act.Same acts hx.choose := by
    obtain ⟨b', as', h3, h4⟩ := hx.choose_spec
    generalize hx.choose = acts' at h4
    obtain ⟨rfl, rfl⟩ := h1.unique h3
    cases h2 with
    | table h2 =>
      generalize ht : Dataform.creating T _ = text at h4 h2
      cases h4 with
      | table h4 => exact ⟨.create (hsays _ _ _ _ _ h2 h4), trivial⟩
  have hne : text ≠ dropping T := by cases h2; exact creating_apart T _
  refine ⟨_, e, ?_⟩
  dsimp only
  rw [ite_eq_right hne, dite_eq_left hx]

/-- 意味: 通常のテーブル `T` のためのジョブで、テーブルを作る文の前に送る文字列。 -/
def Dataform.ahead (T : String) (object : Object) : List String := if object = .view then [dropping T] else []

theorem Dataform.ahead_drops {T : String} {object : Object} : ∀ b ∈ Dataform.ahead T object, b = dropping T := by
  unfold Dataform.ahead
  split
  · simp
  · simp

/-- What a plain table sends, once the analyzer's answer about its text is known. -/
theorem Dataform.node_sends {sha : ByteArray → String} {i : StepInput} {cs} {Says : Saying} {speech : Speech} {T sql : String} (h : Spoken sha i cs Says speech T) {q : Stmt} {look : Look}
    (hq : speech.acts (Dataform.ahead T (look.object T)) (Dataform.creating T sql) = some [.code (.tables [.create T .replace false q])]) : (Dataform.node speech T sql).Anew look q := by
  refine ⟨_, rfl, ?_⟩
  unfold Speech.job Dataform.texts making
  unfold Dataform.ahead at hq
  show _ = some ((if decide (look.object T = .view) = true then _ else _) ++ _)
  by_cases e : look.object T = .view
  · simp only [e, ite_true] at hq
    simp [e, Speech.after, actsOf, (h.dropped []).1, hq, Dataform.node]
  · simp only [e, ite_false] at hq
    simp [e, Speech.after, actsOf, hq, Dataform.node]

/-- 意味: 通常のテーブルのために送るどの文字列も、消す文か、テーブルを作る文であり、その文を BigQuery がどう解くかを `m` が正しく述べること。 -/
theorem Dataform.node_written {sha : ByteArray → String} {i : StepInput} {cs} {Says : Saying} {speech : Speech} {T sql : String} (h : Spoken sha i cs Says speech T) {m : Msg} {look : Look}
    (hm : speech.resolves (Dataform.ahead T (look.object T)) (Dataform.creating T sql) [(Dataform.creating T sql, m)]) :
    ∀ js, ((Dataform.node speech T sql).sends look).Path js → ∀ ls ∈ js, ∀ l ∈ ls, l.resolves [] ∨ l.resolves [(Dataform.creating T sql, m)] := by
  intro js hj ls hls l hl
  cases hj with
  | job hj =>
    cases hj
    cases List.mem_singleton.1 hls
    unfold Speech.job Dataform.texts at hl
    unfold Dataform.ahead at hm
    by_cases e : look.object T = .view
    · simp only [e, ite_true] at hm hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact .inl (h.dropped []).2
      · cases List.mem_singleton.1 hl; exact .inr hm
    · simp only [e, ite_false] at hm hl
      cases List.mem_singleton.1 hl; exact .inr hm

end Flowtract.Whole
