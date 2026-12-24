import Flowtract.Pipeline

/-!
# Flowtract.Verify.UpdateCounterexample — counterexamples to an incremental update

**Specification and plan only: no product path.** The product refuses every closure with an
incremental node (`translate`, `verify` end with 4), so no counterexample of this kind can be
given today. What this module fixes, before that path is built, is the rule the owner decided
for it (thirteenth directive): **the inputs a counterexample can present are exactly the
inputs a proof goal quantifies over**. For an incremental node the goal speaks of every
database the node can run on — the input tables of this run *and the state of the node's own
table before the update* (`Pipeline.nodeSem`: absent, present and empty, present with rows).
So a counterexample must be able to present the state before the update, and a reader must be
able to tell apart:

* the state of the target table before the update (`UpdateCounterexample.preState`);
* the input data of this run (`inputs`);
* the run of the code that was taken — first creation, incremental run with its declared
  update method, or full refresh (`UpdatePath`);
* the state after the update (`postState`);
* where the requirement is violated (`violation`).

What is proved: the databases a goal is to quantify over (those that satisfy the premises
about the inputs and about the state before the update, given as parameters) are exactly the
databases of the presentations that satisfy the same premises (`domain_eq`); the database of
a presentation shows the node exactly its pre-state and otherwise exactly the inputs (`db_self`, `db_other`); an outcome is permitted for the node on
that database exactly when it is permitted by one of the paths (`nodeSem_iff_path`), so a
confirmed presentation is a permitted run of the code, and no path of the code is left out.
Not specified here: the format of the evidence, the reading of it by the verifier, the report
— they come with the product path of incremental updates (plan, docs/completion-plan.md).
-/

namespace Flowtract.Verify.Update

open Flowtract Flowtract.Pipeline
open Flowtract.GoogleSql.Core (Database Table Row)

/-- **Which run of the code a presentation takes.**

意味: 反例が示す、コードのどの実行か。初回の作成（テーブルがまだ無い）、増分実行（宣言された更新方式で
更新前の状態に適用する）、全件更新（作り直し。プロジェクトが許しているとき）。 -/
inductive UpdatePath where
  | creation
  | incremental
  | fullRefresh
  deriving DecidableEq, Repr

/-- **A presentation of one run of an incremental node**, with the five parts kept apart.
`violation` are rows of the state after the update that show where the requirement is violated;
that they are rows of that state is part of what is confirmed (`ViolatesPost`), that they are
the cause is not.

意味: 増分更新のノード 1 回の実行の提示。更新前の対象テーブルの状態、今回の入力データ、実行の経路、
更新後の状態、要件に違反した箇所（表示のための行）を別々に持つ。 -/
structure UpdateCounterexample where
  /-- 意味: 更新前の対象テーブルの状態。「なし」はテーブルがまだ無いこと。 -/
  preState : PreState
  /-- 意味: 今回の入力データ（対象テーブル以外のテーブル）。 -/
  inputs : Database
  path : UpdatePath
  /-- 意味: 更新後の状態（または失敗）。 -/
  postState : Outcome Table
  /-- 意味: 要件に違反した箇所として示す、更新後の状態の行。 -/
  violation : List Row := []

/-- **The database a presentation runs the node on**: the inputs, with the node's own table
replaced by the state before the update.

意味: 提示した実行でノードが読むデータベース。今回の入力の、対象テーブルだけを更新前の状態に差し替えたもの。 -/
def UpdateCounterexample.db (c : UpdateCounterexample) (n : String) : Database :=
  withPre c.inputs n c.preState

theorem UpdateCounterexample.db_self (c : UpdateCounterexample) (n : String) :
    c.db n n = c.preState := by
  simp [UpdateCounterexample.db, withPre]

theorem UpdateCounterexample.db_other (c : UpdateCounterexample) (n x : String) (h : x ≠ n) :
    c.db n x = c.inputs x := by
  simp [UpdateCounterexample.db, withPre, h]

/-- **A presentation is admissible** when its inputs satisfy the premises about the inputs
of the run and its state before the update satisfies the premises about that state.

意味: 提示が前提を満たすこと。今回の入力が入力についての前提を満たし、更新前の状態が、更新前の状態に
ついての前提を満たす。 -/
def Admissible (InputsOK : Database → Prop) (PreOK : PreState → Prop) (c : UpdateCounterexample) :
    Prop :=
  InputsOK c.inputs ∧ PreOK c.preState

/-- 題名: 入力についての前提がノード自身のテーブルを読まないなら、増分更新の証明目標が量化する入力は、前提を満たす反例の提示が示せる入力とちょうど同じである

**When the premises about the inputs do not read the node's own table, the inputs a
counterexample can present are exactly the inputs a goal quantifies over.**
The goal of an incremental node is to quantify over the databases whose tables other than the
node's satisfy the premises about the inputs (`InputsOK`: the declared schemas, REQUIRED and
the stated assumptions about the inputs) and whose state of the node's own table — absent
included — satisfies the premises about the state before the update (`PreOK`: the expected
shape, `Pipeline.PreConforms`, and the stated assumptions about that state). Such a database
is the database of an admissible presentation, for any path and any state after the update
the author presents, and the database of every admissible presentation is such a database.
The one hypothesis is that the premises about the inputs do not read the node's own table
(`hI`). Both predicates are parameters: the goal of an incremental node does not exist yet
(no product path), and this theorem fixes how its domain and that of a counterexample are to
agree when it is written.

**入力についての前提がノード自身のテーブルを読まないなら、反例として示せる入力は、証明目標が量化する入力と同じである。** 増分更新のノードの証明目標は、ノード
以外のテーブルが入力についての前提（宣言したスキーマ、REQUIRED、入力についての明示した前提）を満たし、
ノード自身のテーブルの状態（無い場合を含む）が更新前の状態についての前提（期待されるスキーマの形と、
更新前の状態についての明示した前提）を満たすデータベースを量化する。そのようなデータベースは、どの経路、
どの更新後の状態についても、前提を満たすある提示のデータベースであり、前提を満たす提示のデータベースは、
どれもそのようなデータベースである。仮定は、入力についての前提がノード自身のテーブルを読まないことだけ。
二つの前提は引数である（増分更新の証明目標はまだ無い）。

変数:
* `n` — 対象のノード（テーブル）の名前。例: `mart.sales`
* `InputsOK` — 入力についての前提。例: `raw.orders` の行が宣言したスキーマに合う
* `PreOK` — 更新前の状態についての前提。例: 期待されるスキーマの形で、金額はすべて正
* `hI` — 入力についての前提がノード自身のテーブルを読まないこと
* `db` — 証明目標が量化するデータベースの候補
* `path` — 実行の経路。例: 増分実行
* `o` — 更新後の状態。例: 3 行の成功 -/
theorem domain_eq (n : String) (InputsOK : Database → Prop) (PreOK : PreState → Prop)
    (hI : ∀ db s, InputsOK (withPre db n s) ↔ InputsOK db) (db : Database) (path : UpdatePath)
    (o : Outcome Table) :
    (InputsOK db ∧ PreOK (db n)) ↔
      ∃ c : UpdateCounterexample, Admissible InputsOK PreOK c ∧ c.path = path ∧
        c.postState = o ∧ c.db n = db := by
  constructor
  · rintro ⟨hi, hp⟩
    exact ⟨{ preState := db n, inputs := db, path, postState := o }, ⟨hi, hp⟩, rfl, rfl,
      withPre_self db n⟩
  · rintro ⟨c, ⟨hi, hp⟩, -, -, rfl⟩
    refine ⟨(hI c.inputs c.preState).2 hi, ?_⟩
    rw [UpdateCounterexample.db_self]
    exact hp

/-- **What a path permits**, by the meaning of the node (`Pipeline.nodeSem`).

意味: 経路ごとに、ノードの意味が許す実行。初回の作成は、更新前の状態が「なし」のときの作成のクエリ。
全件更新は、許されているときの全件更新のクエリ（自分のテーブルを見せない）。増分実行は、更新前の状態が
「あり」のときの、増分クエリの結果の、宣言された方式での適用。 -/
def Permits {α : Type} (sem : α → Semantics Database Table) (n : String) (P : NodeProgram α)
    (inc : Incremental α) (db : Database) : UpdatePath → Outcome Table → Prop
  | .creation, o => db n = none ∧ sem P.create (dropTable db n) o
  | .fullRefresh, o => inc.fullRefresh = .allowed ∧ sem (P.refreshQuery inc) (dropTable db n) o
  | .incremental, o => ∃ pre, db n = some pre ∧ UpdateRun (sem inc.query db) inc.method pre o

/-- 題名: 増分更新のノードである結果が許されるのは、初回の作成・全件更新・増分実行のどれかの経路がそれを許すとき、かつそのときに限る

**An outcome is permitted for an incremental node exactly when one of the paths permits
it.** No path of the code is left out of what a presentation can show, and a presentation
shows only runs the code permits.

**増分更新のノードについて、ある結果が許されるのは、どれかの経路がそれを許すとき、かつそのときに限る。**
コードの経路のどれも、反例で示せるものから漏れない。

変数:
* `sem` — クエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの定義
* `inc` — その増分の宣言
* `db` — 入力のデータベース（更新前の状態を含む）
* `o` — 更新後の状態 -/
theorem nodeSem_iff_path {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (h : P.incremental = some inc) (db : Database)
    (o : Outcome Table) :
    nodeSem sem n P db o ↔ ∃ path, Permits sem n P inc db path o := by
  unfold nodeSem
  rw [h]
  simp only [Permits]
  cases hd : db n with
  | none =>
    constructor
    · rintro (h1 | h2)
      · exact ⟨.creation, rfl, h1⟩
      · exact ⟨.fullRefresh, h2⟩
    · rintro ⟨p, hp⟩
      cases p with
      | creation => exact .inl hp.2
      | fullRefresh => exact .inr hp
      | incremental => obtain ⟨_, h1, _⟩ := hp; cases h1
  | some pre =>
    constructor
    · rintro (h1 | h2)
      · exact ⟨.fullRefresh, h1⟩
      · exact ⟨.incremental, pre, rfl, h2⟩
    · rintro ⟨p, hp⟩
      cases p with
      | creation => cases hp.1
      | fullRefresh => exact .inl hp
      | incremental =>
        obtain ⟨pre', h1, h2⟩ := hp
        cases h1
        exact .inr h2

/-- **A presentation violates a postcondition** when its path is permitted on its database, the
state after the update is a table on which the postcondition fails, and the rows shown as the
place of the violation are rows of that table.

意味: 提示が事後条件に違反すること。経路がそのデータベースで許され、更新後の状態が、事後条件の成り立たない
テーブルで、違反した箇所として示す行が、どれもそのテーブルの行であること。 -/
def ViolatesPost {α : Type} (sem : α → Semantics Database Table) (n : String) (P : NodeProgram α)
    (inc : Incremental α) (post : Table → Prop) (c : UpdateCounterexample) : Prop :=
  Permits sem n P inc (c.db n) c.path c.postState ∧
    ∃ t, c.postState = .success t ∧ ¬ post t ∧ ∀ r ∈ c.violation, r ∈ t

/-- **A presentation violates normal execution** when its path is permitted on its database and
does not end with a table.

意味: 提示が正常実行に違反すること。経路がそのデータベースで許され、更新後の状態が成功ではないこと（失敗、
または停止しない）。 -/
def ViolatesSuccess {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (c : UpdateCounterexample) : Prop :=
  Permits sem n P inc (c.db n) c.path c.postState ∧ ∀ t, c.postState ≠ .success t

/-- 題名: 増分更新のノードについて違反を示す提示があれば、「ノードのどの成功した実行でも事後条件が成り立つ」は成り立たない

**A violating presentation refutes the postcondition over all successful runs of the node.**

**違反を示す提示があれば、「ノードのどの成功した実行でも事後条件が成り立つ」は成り立たない。**

変数:
* `sem` — クエリの意味
* `n` — ノードの名前
* `P` — ノードの定義
* `inc` — 増分の宣言
* `post` — 事後条件。例: 金額はすべて正
* `c` — 違反を示す提示 -/
theorem violates_refutes {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (h : P.incremental = some inc) (post : Table → Prop)
    (c : UpdateCounterexample) (hv : ViolatesPost sem n P inc post c) :
    ¬ ∀ db t, nodeSem sem n P db (.success t) → post t := by
  intro hall
  obtain ⟨hp, t, ht, hn, -⟩ := hv
  rw [ht] at hp
  exact hn (hall _ t ((nodeSem_iff_path sem n P inc h _ _).2 ⟨c.path, hp⟩))

/-- 題名: 前提を満たす提示が違反を示せば、前提を満たすどの入力についても事後条件が成り立つ、とは言えず、正常に終わる、とも言えない

**An admissible presentation refutes what is stated about the admissible inputs only.** The
domain is the one of `domain_eq`: databases that satisfy the premises about the inputs, with a
state before the update that satisfies the premises about that state.

**前提を満たす提示が違反を示せば、同じ前提を満たすデータベースに限って述べた性質も成り立たない。**
事後条件についても、正常実行（どの実行も成功で終わること）についても同じである。

変数:
* `sem` — クエリの意味
* `n` — ノードの名前
* `P` — ノードの定義
* `inc` — 増分の宣言
* `InputsOK` — 入力についての前提。ノード自身のテーブルを読まない
* `PreOK` — 更新前の状態についての前提
* `post` — 事後条件。例: 金額はすべて正
* `c` — 前提を満たす提示 -/
theorem admissible_violation_refutes {α : Type} (sem : α → Semantics Database Table) (n : String)
    (P : NodeProgram α) (inc : Incremental α) (h : P.incremental = some inc)
    (InputsOK : Database → Prop) (PreOK : PreState → Prop)
    (hI : ∀ db s, InputsOK (withPre db n s) ↔ InputsOK db) (post : Table → Prop)
    (c : UpdateCounterexample) (ha : Admissible InputsOK PreOK c) :
    (ViolatesPost sem n P inc post c →
      ¬ ∀ db, InputsOK db ∧ PreOK (db n) → ∀ t, nodeSem sem n P db (.success t) → post t) ∧
    (ViolatesSuccess sem n P inc c →
      ¬ ∀ db, InputsOK db ∧ PreOK (db n) → ∀ o, nodeSem sem n P db o → ∃ t, o = .success t) := by
  have hadm : InputsOK (c.db n) ∧ PreOK (c.db n n) :=
    ⟨(hI _ _).2 ha.1, by rw [UpdateCounterexample.db_self]; exact ha.2⟩
  refine ⟨fun hv hall => ?_, fun hv hall => ?_⟩
  · obtain ⟨hp, t, ht, hn, -⟩ := hv
    rw [ht] at hp
    exact hn (hall _ hadm t ((nodeSem_iff_path sem n P inc h _ _).2 ⟨_, hp⟩))
  · obtain ⟨t, ht⟩ := hall _ hadm _ ((nodeSem_iff_path sem n P inc h _ _).2 ⟨_, hv.1⟩)
    exact hv.2 t ht

end Flowtract.Verify.Update
