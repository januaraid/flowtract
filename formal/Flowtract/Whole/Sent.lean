import Flowtract.GoogleSql.Tree.Script.ReferenceStatements
import Flowtract.Whole.Heard
import Flowtract.Whole.OneVerified

/-!
# Flowtract.Whole.Sent — what the official tool sends for an artifact, and what BigQuery takes the text to mean

The third part of the reference side. It starts at the bytes that were handed over: the artifact as JSON, and nothing Flowtract read from it. It ends at the nodes of a run (`Whole.Node`).

* `Sent` — from the artifact to the nodes and the texts of their jobs. Ground: the source of the official tool (Dataform 3.2.1, `publishTasks` of the CLI)
* `Speech` — what BigQuery takes a text to mean. Nothing is supposed of it but `Spoken`
* `Spoken` — the trust in the official analyzer: where a run of Flowtract holds an answer of the analyzer about a text, BigQuery takes the text to mean the same

**What these definitions have to satisfy** (`docs/whole-run-design.md`): `Sent` depends on what the tool looks at before the run and mentions no outcome of a run. `Spoken` says nothing of runs, failures, values or contents of tables. A text without a meaning
makes its node stop (`Node.Did`), so a missing answer makes a claim fail and never makes a run disappear.

**What is written so far.** `Heard`, `Tells` and `Spoken` have a case for a node of one query and one for a script. `Sent` has only a Dataform table of one query that stands alone: `Dataform.Plain` says which entries these are. For every other artifact `Sent` holds of nothing, so nothing is claimed. That is unfinished work and no decision on the range: every
shape Flowtract accepts needs its case here.
-/

namespace Flowtract.Whole

open Adapter (Json ReadInput)
open Translate (StepInput)
open Proto (Msg)
open GoogleSql.Tree (Stmt Meaning Tables)
open GoogleSql.Core (Err)

/-- **What BigQuery takes a text of a job to mean**, behind the texts `before` of the same job: a temporary table, a variable or a function made there has a meaning in it.

The same text can mean different things at different places, because other tables stand there. So the place is an argument; more is left open by it, and nothing more is supposed.

意味: BigQuery が、ジョブの中の文字列をどう受け取るか。`place` は、送る所、`before` は、同じジョブの中で、その文字列の前に送る文字列。

* `acts` — 送った文字列が、どの働きの並びであるか。受け取れない文字列では「なし」
* `resolves` — `Line.resolves` のもの。1 つの文なら、その文と答え 1 つの並び、`BEGIN … END` なら、中の文ごとの並びになる。同じことを述べる並びは、いくつあってもよい（番号の付け方など） -/
structure Speech where
  acts : (place : Place) → (before : List String) → (text : String) → Option (List Act)
  resolves : (place : Place) → (before : List String) → (text : String) → List (String × Msg) → Prop

/-- 意味: 所 `p` で、文字列 `ts` を、`before` の後に、順に 1 つのジョブとして送るもの。 -/
def Speech.after (speech : Speech) (p : Place) : List String → List String → List Line
  | _, [] => []
  | before, t :: ts => ⟨t, speech.acts p before t, speech.resolves p before t⟩ :: speech.after p (before ++ [t]) ts

/-- 意味: 所 `p` で、文字列 `ts` を、順に 1 つのジョブとして送るもの。 -/
def Speech.job (speech : Speech) (p : Place) (ts : List String) : List Line := speech.after p [] ts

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
def Dataform.node (speech : Speech) (T sql : String) : Node := ⟨T, [], false, fun look => .job (speech.job ⟨T, .query⟩ (texts T sql (look.object T))) .done⟩

/-- **What the tool runs for the final table `T`.**

意味: 対象 `T` と、それが待つものを、渡された成果物からツールが実行するときの、ノードが `ns` であること。

いまあるのは、入力だけを読む、通常のテーブル 1 つの場合だけである。 -/
def Sent (i : StepInput) (speech : Speech) (T : String) (ns : List Node) : Prop :=
  ∃ j, Dataform.Compiled i.read j ∧ ∃ t ∈ Dataform.section j "tables", ∃ sql, Dataform.Plain t T sql ∧ Dataform.Alone j t ∧ ns = [Dataform.node speech T sql]

/-! ## The meaning of a text -/

/-- **What this run of Flowtract holds of the analyzer about a text.** One case per way in which Flowtract asks about it.

意味: 今回の実行の渡された答えの中に、所 `p` で `before` の後に送る文字列 `text` への答えがあり、それが `as` であること。`blind` は、読むときに値の意味を持たないものとする列。どちらも、渡されたものから 1 つに決まる（`Heard.unique`）。

* `query` — 問い合わせ 1 つのノードの文。前にはビューを消す文しか無い。答えは、今回の実行がノードのために知らせた表 `ts` とともに尋ねたもの
* `script` — ジョブの全体である文字列。答えは、構文木と、文ごとの答え（`ScriptHeard`） -/
inductive Heard (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) : Place → (before : List String) → (text : String) → (blind : String → List Nat) → Answers → Prop
  | query {T before text blind m ds ts r} : (∀ b ∈ before, b = dropping T) → Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds → Translate.Asked sha i T ts blind →
      (∀ t ∈ ts, ∃ u ∈ i.declared, u.table = t.table ∧ t = { u with expires := t.expires }) → Translate.request ds ts cs T text = .ok r → Translate.Answered ds i.responses r m →
      Heard sha i cs ⟨T, .query⟩ before text blind ⟨none, [(text, m)]⟩
  | script {T way j text blind m as} : ScriptHeard sha i cs T way j text blind m as → Heard sha i cs ⟨T, .job way j⟩ [] text blind ⟨some m, as⟩

/-- **Two answers to one text at one place are one answer.** So `Spoken.heard` never asks two different things of one text. -/
theorem Heard.unique {sha : ByteArray → String} {i : StepInput} {cs} {p : Place} {text : String} {before} {b b' : String → List Nat} {as as'} (h : Heard sha i cs p before text b as) (h' : Heard sha i cs p before text b' as') : b = b' ∧ as = as' := by
  cases h with
  | query _ h1 h2 _ h3 h4 =>
    cases h' with
    | query _ g1 g2 _ g3 g4 =>
      obtain ⟨rfl, rfl⟩ := h2.unique g2
      cases h1.symm.trans g1; cases h3.symm.trans g3; cases Translate.answered_unique h4 g4
      exact ⟨rfl, rfl⟩
  | script h =>
    cases h' with
    | script h' => obtain ⟨rfl, rfl, rfl⟩ := h.unique h'; exact ⟨rfl, rfl⟩

/-- 意味: 文 `text` への答え `m` を、`blind` の列を値の意味を持たないものとして、問い合わせ `q` と読むこと。 -/
abbrev Saying := (blind : String → List Nat) → (text : String) → (m : Msg) → (q : Stmt) → Prop

/-- 意味: Flowtract の読み取り（`Tree.read`）が、そう読むこと。 -/
def readAs (cs : List Translate.ContractDecl) : Saying := fun blind text m q =>
  GoogleSql.Tree.read (Translate.treeDecls [] cs).env text (GoogleSql.Tree.stated blind text false (GoogleSql.Tree.createdQuery m)) = .ok q

/-! ### A script -/

/-- 意味: 構文木 `m` のスクリプトの、いちばん外側の文の並び。読めない形なら「なし」。 -/
def stepsOf (m : Msg) : Option (List Msg) :=
  ((GoogleSql.Tree.oneMsg m "parsed_script").bind (GoogleSql.Tree.oneMsg · "statement_list_node")).bind fun l => ((l.get? "statement_list").getD []).mapM fun | .msg z => some z | _ => none

/-- **What the answers say of the places of a syntax tree.** Blocks, handlers, IF, CASE, RAISE and RETURN are none of them: what these do is in the tree (`Reference.codeOf`).

意味: 構文木の節の、書かれたもの。

* `parts` — ほかの文から組み立てたのでない文、繰り返し、条件など（`Reference.Syntax`）
* `acts` — いちばん外側の文のうち、スクリプトの状態に形の無いもの（ビューを作る文と消す文、それを中に持つ、ハンドラーの無いブロック）の、働きの並び -/
structure Writing where
  parts : GoogleSql.Tree.Reference.Syntax
  acts : Msg → Option (List Act)

/-- 意味: 文 `z` の働き。形の無いものは `w.acts` のとおりで、ほかは、構文木から組み立てたスクリプト。入れ子は 64 段まで追う。それより深い所は 1 つの文とみなし、`w.parts` が述べる。 -/
def Writing.act (w : Writing) (z : Msg) : List Act := (w.acts z).getD [.code (GoogleSql.Tree.Reference.codeOf w.parts 64 z)]

/-- 意味: スクリプト `text` の構文木 `m` と、文ごとの答え `as` が、構文木の場所に書かれたものを `w` と述べること。 -/
abbrev Scripting := (blind : String → List Nat) → (text : String) → (m : Msg) → (as : List (String × Msg)) → (w : Writing) → Prop

/-- **What the answers to a text say that it does.** One case per form of statement. A case has to demand an answer for every statement in the text that names a table, a function or a value, and to say in the comment beside it which statements have none: only then do the premises that are judged by the answers (`Node.Written`) see all of the text.

意味: 文字列 `text` への答え `as` が、働きの並び `acts` を述べること。`Says` は、答えが述べる問い合わせ、`Writes` は、答えが述べる、スクリプトの場所に書かれたもの。

* `table` — テーブル `T` を問い合わせから作り直す文
* `script` — スクリプト。働きは、いちばん外側の文を順に並べたもの。答えは、`ScriptHeard` では、Flowtract の切り出したどの文にもある。切り出しがどの文も落とさないことは `Tree.cutItems_cover`。ビューを消す決まった形の文 1 つだけの文字列は、`Spoken.dropped` が述べるので、ここには入らない -/
inductive Tells (Says : Saying) (Writes : Scripting) (T : String) (blind : String → List Nat) : (text : String) → Answers → List Act → Prop
  | table {sql m q} : Says blind (Dataform.creating T sql) m q → Tells Says Writes T blind (Dataform.creating T sql) ⟨none, [(Dataform.creating T sql, m)]⟩ [.code (.tables [.create T .replace false q])]
  | script {text m as zs w} : text ≠ dropping T → stepsOf m = some zs → Writes blind text m as w → Tells Says Writes T blind text ⟨some m, as⟩ (zs.flatMap w.act)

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

**`Says` and `Writes` are parameters**, because what is trusted has to be readable without the functions by which Flowtract reads an answer. `one_table_verified` supposes that the reading never says anything that `Says` does not. As long as `Says` is `readAs`, the reading stands in the trust: that it drops nothing that
bears on the meaning is proved (`Tree.read_determines`), that it gives each part the right meaning is not.

**Open: no `Writes` is given yet.** What it has to state is listed in `docs/whole-run-design.md`, "What an instance of `Writes` has to state". Being settled is not enough: a relation that never holds is settled (`Scripting.Settled`), and then `Spoken` says nothing of any script. The theorem about scripts needs,
as `one_table_verified` needs `hsays`, that `Writes` holds of what the reading finds for every script that is delivered. Until both are proved nothing is claimed of a node that sends a script.

**Of which texts `resolved` speaks.** For a script these are the texts that Flowtract asked about (`ItemsHeard`), not only pieces of the text that is sent: for DECLARE, SET and a condition a `SELECT` or `ASSERT` that Flowtract writes around the expression, and behind a statement the bodies of the functions it can call
(`Translate.widened`). So here the trust is worded with the cutting of Flowtract. To word it by places of the text that is sent is open. -/
structure Spoken (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) (Says : Saying) (Writes : Scripting) (speech : Speech) (T : String) : Prop where
  resolved : ∀ a before text blind as acts, Heard sha i cs ⟨T, a⟩ before text blind as → Tells Says Writes T blind text as acts → speech.resolves ⟨T, a⟩ before text as.each
  heard : ∀ a before text blind as acts, Heard sha i cs ⟨T, a⟩ before text blind as → Tells Says Writes T blind text as acts → ∃ acts', GoogleSql.Core.Each Act.Same acts acts' ∧ speech.acts ⟨T, a⟩ before text = some acts'
  dropped : ∀ a before, speech.acts ⟨T, a⟩ before (dropping T) = some [.drop true T] ∧ speech.resolves ⟨T, a⟩ before (dropping T) []

theorem creating_apart (T sql : String) : Dataform.creating T sql ≠ dropping T := by
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp [Dataform.creating, dropping, String.toList_append] at this

/-- **What a relation has to satisfy to stand for the meaning of an answer.** Without it `Spoken` can hold of no `speech`, and a theorem that supposes it says nothing.

意味: `Says` の、1 つの答えについて述べる問い合わせが、意味を変えない違いのほかは 1 つだけであること。 -/
def Saying.Settled (Says : Saying) : Prop := ∀ blind text m q q', Says blind text m q → Says blind text m q' → Same q q'

theorem readAs_settled (cs : List Translate.ContractDecl) : Saying.Settled (readAs cs) := fun _ _ _ _ _ h h' => by cases Except.ok.inj (h.symm.trans h'); exact .refl _

/-- 意味: `Writes` の、1 つのスクリプトについて述べる働きの並びが、意味を変えない違いのほかは 1 つだけであること。 -/
def Scripting.Settled (Writes : Scripting) : Prop := ∀ blind text m as w w' zs, Writes blind text m as w → Writes blind text m as w' → stepsOf m = some zs → GoogleSql.Core.Each Act.Same (zs.flatMap w.act) (zs.flatMap w'.act)

theorem Tells.settled {Says : Saying} {Writes : Scripting} (hsays : Says.Settled) (hwrites : Writes.Settled) {T : String} {blind : String → List Nat} {text : String} {as : Answers} {acts acts' : List Act}
    (h : Tells Says Writes T blind text as acts) (h' : Tells Says Writes T blind text as acts') : GoogleSql.Core.Each Act.Same acts acts' := by
  cases h with
  | table h =>
    generalize ht : Dataform.creating T _ = text at h h'
    cases h' with
    | table h' => exact ⟨.create (hsays _ _ _ _ _ h h'), trivial⟩
  | script _ h1 h2 =>
    cases h' with
    | script _ g1 g2 => cases h1.symm.trans g1; exact hwrites _ _ _ _ _ _ _ h2 g2 h1

theorem Tells.apart {Says : Saying} {Writes : Scripting} {T : String} {blind : String → List Nat} {text : String} {as : Answers} {acts : List Act} (h : Tells Says Writes T blind text as acts) : text ≠ dropping T := by
  cases h with
  | table _ => exact creating_apart T _
  | script h _ _ => exact h

open Classical in
/-- **There is one BigQuery of this kind for all nodes of every hand-over**, whatever the analyzer answered, and for all relations that say one thing of an answer. So the trust contradicts nothing that Flowtract is given.

題名: 渡されたものが何であっても、解析器の答えのとおりに、どのノードの文字列も受け取る BigQuery がありうる

変数:
* `sha`、`i`、`cs` — 変換の段の引数と、プロジェクトの契約
* `Says`、`Writes` — 答えが述べる問い合わせと、答えが述べる、スクリプトの場所に書かれたもの -/
theorem spoken_some (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) {Says : Saying} (hsays : Says.Settled) {Writes : Scripting} (hwrites : Writes.Settled) : ∃ speech, ∀ T, Spoken sha i cs Says Writes speech T := by
  let P : Place → List String → String → List Act → Prop := fun p before text acts => ∃ blind as, Heard sha i cs p before text blind as ∧ Tells Says Writes p.node blind text as acts
  refine ⟨⟨fun p before text => if text = dropping p.node then some [.drop true p.node] else if h : ∃ acts, P p before text acts then some h.choose else none, fun _ _ _ _ => True⟩, fun T => ⟨fun _ _ _ _ _ _ _ _ => trivial,
    fun a before text blind as acts h1 h2 => ?_, fun _ _ => ⟨ite_eq_left rfl, trivial⟩⟩⟩
  have hx : ∃ acts, P ⟨T, a⟩ before text acts := ⟨acts, blind, as, h1, h2⟩
  have e : GoogleSql.Core.Each Act.Same acts hx.choose := by
    obtain ⟨b', as', h3, h4⟩ := hx.choose_spec
    obtain ⟨rfl, rfl⟩ := h1.unique h3
    exact h2.settled hsays hwrites h4
  refine ⟨_, e, ?_⟩
  dsimp only
  rw [ite_eq_right h2.apart, dite_eq_left hx]

/-- 意味: 通常のテーブル `T` のためのジョブで、テーブルを作る文の前に送る文字列。 -/
def Dataform.ahead (T : String) (object : Object) : List String := if object = .view then [dropping T] else []

theorem Dataform.ahead_drops {T : String} {object : Object} : ∀ b ∈ Dataform.ahead T object, b = dropping T := by
  unfold Dataform.ahead
  split
  · simp
  · simp

/-- What a plain table sends, once the analyzer's answer about its text is known. -/
theorem Dataform.node_sends {sha : ByteArray → String} {i : StepInput} {cs} {Says : Saying} {Writes : Scripting} {speech : Speech} {T sql : String} (h : Spoken sha i cs Says Writes speech T) {q : Stmt} {look : Look}
    (hq : speech.acts ⟨T, .query⟩ (Dataform.ahead T (look.object T)) (Dataform.creating T sql) = some [.code (.tables [.create T .replace false q])]) : (Dataform.node speech T sql).Anew look q := by
  refine ⟨_, rfl, ?_⟩
  unfold Speech.job Dataform.texts making
  unfold Dataform.ahead at hq
  show _ = some ((if decide (look.object T = .view) = true then _ else _) ++ _)
  by_cases e : look.object T = .view
  · simp only [e, ite_true] at hq
    simp [e, Speech.after, actsOf, (h.dropped .query []).1, hq, Dataform.node]
  · simp only [e, ite_false] at hq
    simp [e, Speech.after, actsOf, hq, Dataform.node]

/-- 意味: 通常のテーブルのために送るどの文字列も、消す文か、テーブルを作る文であり、その文を BigQuery がどう解くかを `m` が正しく述べること。 -/
theorem Dataform.node_written {sha : ByteArray → String} {i : StepInput} {cs} {Says : Saying} {Writes : Scripting} {speech : Speech} {T sql : String} (h : Spoken sha i cs Says Writes speech T) {m : Msg} {look : Look}
    (hm : speech.resolves ⟨T, .query⟩ (Dataform.ahead T (look.object T)) (Dataform.creating T sql) [(Dataform.creating T sql, m)]) :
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
      · exact .inl (h.dropped .query []).2
      · cases List.mem_singleton.1 hl; exact .inr hm
    · simp only [e, ite_false] at hm hl
      cases List.mem_singleton.1 hl; exact .inr hm

end Flowtract.Whole
