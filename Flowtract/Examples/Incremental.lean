import Flowtract.Examples.Fixtures
import Flowtract.Report

/-!
# Flowtract.Examples.Incremental — incremental updates in the formal model

Small checked examples of the formal model of incremental updates
(`Flowtract.Pipeline.nodeSem`, `Flowtract.Dependency.checkClosure`,
`Flowtract.Verification`). Reading the update method, the keys and the queries from
real Dataform / dbt artifacts is done by the operation `read` (`Flowtract.Adapter`); the
product translates and verifies no incremental node (a closure that contains one is
refused), and nothing here was checked against a real artifact or a real BigQuery run.

1. **The update of one table** — the queries are fixed tables, so that only the update is
   computed: a full-refresh node; the first run of an incremental node (the table does not
   exist) and a run on a table that exists and is empty, which are different runs; a table
   that exists and may be rebuilt, for which the full refresh and the incremental run are
   both permitted outcomes; append; merge by key (update and insert, runtime error when
   several result rows match one row, NULL keys inserted and matching nothing).
2. **Propositions about the state before and after the run**: an append keeps every
   existing row when the project declares that the table is never rebuilt, and does not
   when a full refresh is allowed; a merge by key keeps the key unique when it is unique in
   the table before the run, in the result of the incremental query and — where a full
   refresh is allowed — in the result of the creation query: for one node and for a whole
   pipeline, in the form of the contract a proof goal states.
3. **Verification** — a world of checkers proved sound (`world_sound`) in which
   `mart.sales` is an incremental table whose incremental query reads its own table:
   accepted with append and with merge by key; an update method without a formal meaning
   is outside the supported range (exit class 4) and located; an inconsistent declaration
   is unusable input (exit class 3); a proof that uses an assumption about the state
   before the run which the specification does not state is not accepted, and the same
   proof is accepted once the assumption is stated — it is then listed in the report as an
   assumption.

The illegitimate self-references and the dependency cycle on the graph are the examples of
`Flowtract.Dependency`.
-/

namespace Flowtract.Examples.Incremental

open Flowtract Flowtract.Pipeline Flowtract.Examples
open Flowtract.GoogleSql.Core (Database Table Row)

/-! ## 1. The update of one table -/

/-- 意味: 例のための注文の行。列 0 が注文 ID、列 1 が金額。

例: `order 2 200` は、注文 2、金額 200 の行。 -/
def order (id amount : Int) : Row := [some (.int id), some (.int amount)]

/-- 意味: 例のためのクエリの意味。クエリを結果のテーブルそのもので表し、どの入力でもその
テーブルを返して成功する。更新の部分だけを計算して見せるために使う。 -/
def fixed : Table → Semantics Database Table := fun t _ o => o = .success t

/-- 意味: 例の増分更新のノード。作成のクエリの結果は注文 1・2、増分クエリの結果は注文 3、
方式は「追加」。`fr` は、全件更新を許すかどうかの宣言。 -/
def salesAppend (fr : FullRefresh) : NodeProgram Table :=
  ⟨[order 1 100, order 2 200], some ⟨[order 3 300], .append, fr, none⟩⟩

/-- 意味: `mart.sales` がまだ存在しない入力。 -/
def dbAbsent : Database := fun _ => none

/-- 意味: `mart.sales` が存在し、行が `rows` である入力。 -/
def dbWith (rows : Table) : Database := fun t => if t = "mart.sales" then some rows else none

/-- A full-refresh node: the table after the run is the result of the query, whatever the
table held before. -/
example (rows : Table) (o : Outcome Table) :
    nodeSem fixed "mart.sales" (.table [order 1 100]) (dbWith rows) o ↔
      o = .success [order 1 100] := Iff.rfl

/-- 題名: 例: テーブルが無いときの初回の実行は、作成のクエリの結果を作る

**First run: the table does not exist.** The creation query runs; the result is its
result — whether or not the project allows a full refresh. -/
theorem first_run_creates (fr : FullRefresh) (o : Outcome Table) :
    nodeSem fixed "mart.sales" (salesAppend fr) dbAbsent o ↔
      o = .success [order 1 100, order 2 200] :=
  nodeSem_creation fixed "mart.sales" _ ⟨[order 3 300], .append, fr, none⟩ rfl rfl dbAbsent rfl o

/-- 題名: 例: 全件置換をしないノードで、空のテーブルがあるときは、増分実行の結果になり、初回の作成とは区別される

**The table exists and is empty: this is not the first run.** For a table the project
never rebuilds, the incremental query runs and its result is appended to the zero existing
rows. The table after the run holds order 3 only — not the orders 1 and 2 of the creation
query. -/
theorem empty_table_is_updated (o : Outcome Table) :
    nodeSem fixed "mart.sales" (salesAppend .never) (dbWith []) o ↔
      ∃ t, o = .success t ∧ List.Perm [order 3 300] t := by
  rw [nodeSem_incremental fixed "mart.sales" _ ⟨[order 3 300], .append, .never, none⟩ rfl (dbWith [])
    [] rfl rfl o]
  constructor
  · intro h
    cases h with
    | applied hq hu =>
      cases hq
      exact hu
    | fail hq => cases hq
    | diverge hq => cases hq
  · intro h
    exact .applied (q := [order 3 300]) rfl h

/-- 題名: 例: テーブルが無いことと、テーブルがあって空であることは、許される結果が違う

"Does not exist" and "exists and is empty" give different tables. -/
theorem absent_differs_from_empty :
    nodeSem fixed "mart.sales" (salesAppend .never) dbAbsent
        (.success [order 1 100, order 2 200]) ∧
    ¬ nodeSem fixed "mart.sales" (salesAppend .never) (dbWith [])
        (.success [order 1 100, order 2 200]) := by
  refine ⟨(first_run_creates _ _).2 rfl, fun h => ?_⟩
  obtain ⟨t, ht, hp⟩ := (empty_table_is_updated _).1 h
  cases ht
  have := hp.length_eq
  simp at this

/-- 題名: 例: 全件更新が許されたノードでは、テーブルがあるとき、全件更新の結果も増分実行の結果も許される

**A table that exists and may be rebuilt: the full refresh and the incremental run are
both permitted outcomes, and nothing else is.** Whether a run is a full refresh is not an
input of the model. The full refresh gives the result of the creation query (the existing
rows do not matter); the incremental run appends the result of the incremental query to the
existing rows. A proposition about this node has to hold for both. -/
theorem existing_table_permits_both_runs (rows : Table) (o : Outcome Table) :
    nodeSem fixed "mart.sales" (salesAppend .allowed) (dbWith rows) o ↔
      o = .success [order 1 100, order 2 200] ∨
        ∃ t, o = .success t ∧ List.Perm (rows ++ [order 3 300]) t := by
  rw [nodeSem_existing fixed "mart.sales" _ ⟨[order 3 300], .append, .allowed, none⟩ rfl (dbWith rows)
    rows rfl o]
  refine or_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | applied hq hu =>
      cases hq
      exact hu
    | fail hq => cases hq
    | diverge hq => cases hq
  · exact .applied (q := [order 3 300]) rfl h

/-- 題名: 例: 更新方式「追加」は、既存の行に増分クエリの結果の行を加える

**Append**: the existing rows and the result of the incremental query, as a bag. An
existing duplicate stays a duplicate. The incremental run is a permitted run whether or
not a full refresh is allowed. -/
theorem append_adds_rows (fr : FullRefresh) :
    nodeSem fixed "mart.sales" (salesAppend fr) (dbWith [order 3 300, order 9 900])
      (.success [order 3 300, order 9 900, order 3 300]) :=
  (nodeSem_existing fixed "mart.sales" _ ⟨[order 3 300], .append, fr, none⟩ rfl _
    [order 3 300, order 9 900] rfl _).2 (Or.inr (.applied (q := [order 3 300]) rfl
      ⟨_, rfl, List.Perm.refl _⟩))

/-- 題名: 例: キーによる更新と追加は、一致した行を置き換え、一致しない行を加える

**Merge by key, update and insert**: with column 0 as the key, the existing order 2 is
replaced by the new row for order 2, order 3 is inserted, order 1 is kept. -/
theorem merge_updates_and_inserts :
    mergeConflict [0] [order 1 100, order 2 200] [order 2 250, order 3 300] = false ∧
    mergeRows [0] [order 1 100, order 2 200] [order 2 250, order 3 300] =
      [order 1 100, order 2 250, order 3 300] := by decide

/-- 題名: 例: キーによる更新と追加の結果は、一致した行を置き換え一致しない行を加えた表（並び順を除く）の成功だけである

The same as an outcome of the update: success with exactly these rows, in any order. -/
theorem merge_outcome (o : Outcome Table) :
    Updated (.mergeByKey [0]) [order 1 100, order 2 200] [order 2 250, order 3 300] o ↔
      ∃ t, o = .success t ∧ List.Perm [order 1 100, order 2 250, order 3 300] t := by
  rw [updated_merge_ok _ _ _ merge_updates_and_inserts.1, merge_updates_and_inserts.2]

/-- 題名: 例: 既存の 1 行に増分クエリの結果の 2 行が一致すれば、キーによる更新と追加は失敗する

**Merge by key, runtime error**: two result rows match the existing order 2. The
update fails; no table is a permitted result. -/
theorem merge_duplicate_source_fails (o : Outcome Table) :
    Updated (.mergeByKey [0]) [order 1 100, order 2 200] [order 2 250, order 2 260] o ↔
      o = .failure :=
  updated_merge_conflict _ _ _ (by decide) o

/-- 題名: 例: 既存のどの行とも一致しない同じキーの 2 行は、どちらも挿入される

Result rows with the same key that match **no** existing row are not an error: both
are inserted. Uniqueness of the key in the table is therefore not established by the
merge itself. -/
theorem merge_duplicate_new_keys_inserted :
    mergeConflict [0] [order 1 100] [order 3 300, order 3 310] = false ∧
    mergeRows [0] [order 1 100] [order 3 300, order 3 310] =
      [order 1 100, order 3 300, order 3 310] := by decide

/-- 題名: 例: キーが NULL の行は、既存の行と一致せず、挿入される

**NULL keys**: a result row whose key is NULL matches nothing — not even an existing
row whose key is NULL — and is inserted. Run twice, it is inserted twice. -/
theorem merge_null_key_inserted :
    mergeConflict [0] [[none, some (.int 100)], order 2 200] [[none, some (.int 500)]] = false ∧
    mergeRows [0] [[none, some (.int 100)], order 2 200] [[none, some (.int 500)]] =
      [[none, some (.int 100)], order 2 200, [none, some (.int 500)]] := by decide

/-! ## 2. A proposition about the state before the run and the state after it -/

/-- 題名: 全件更新が許されない「追加」のノードでは、成功した実行の結果に、既存のテーブルのどの行も残る

**An append keeps every existing row — for a table the project never rebuilds.** A
requirement can speak about the state of the table before the run (it is part of the input)
and about the state after the run (the result), in the ordinary form of a postcondition.
For any incremental node with the append method that the project declares never to be
rebuilt, whatever its queries are: every row the table held before the run is in the table
after a successful run. Where a full refresh is allowed the proposition is false
(`full_refresh_drops_existing_rows`).

変数:
* `α` — クエリの型。例: SQL のクエリ
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの定義。例: 方式が「追加」の増分更新のノード
* `inc` — そのノードの増分実行のための宣言。例: 方式「追加」、作り直さない
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に 2 行ある入力
* `t` — 実行後のテーブル。例: 3 行
* `pre` — 更新前のテーブルの行。例: その 2 行
* `r` — 更新前の任意の行。例: 注文 1 の行 -/
theorem append_preserves_existing_rows {α : Type} (sem : α → Semantics Database Table)
    (n : String) (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc)
    (hm : inc.method = .append) (hf : inc.fullRefresh = .never) :
    PartialCorrect (nodeSem sem n P)
      ⟨fun db => ∃ pre, db n = some pre,
       fun db t => ∀ pre, db n = some pre → ∀ r ∈ pre, r ∈ t, false⟩ := by
  rintro db t ⟨pre, hpre⟩ hrun pre' hpre' r hr
  rw [hpre] at hpre'
  cases hpre'
  have h := (nodeSem_incremental sem n P inc hi db pre hpre hf _).1 hrun
  cases h with
  | applied hq hu =>
    rw [hm] at hu
    exact append_keeps_prestate_rows _ _ _ hu r hr

/-- 題名: 例: 全件更新が許されたノードでは、既存の行がすべて残るとは言えない

**The incremental query alone does not establish a proposition about an incremental
table.** The same append node, with a full refresh allowed: "every existing row is kept"
holds for the incremental run, and is false for the node, because the full refresh is a
permitted run and replaces the table by the result of the creation query. The existing
order 9 is not in the table after that run. -/
theorem full_refresh_drops_existing_rows :
    ¬ PartialCorrect (nodeSem fixed "mart.sales" (salesAppend .allowed))
      ⟨fun db => ∃ pre, db "mart.sales" = some pre,
       fun db t => ∀ pre, db "mart.sales" = some pre → ∀ r ∈ pre, r ∈ t, false⟩ := by
  intro h
  have hrun : nodeSem fixed "mart.sales" (salesAppend .allowed) (dbWith [order 9 900])
      (.success [order 1 100, order 2 200]) :=
    (existing_table_permits_both_runs _ _).2 (Or.inl rfl)
  have := h (dbWith [order 9 900]) _ ⟨_, rfl⟩ hrun [order 9 900] rfl (order 9 900) (by simp)
  revert this
  decide

/-- 題名: キーによる更新と追加のノードは、既存のテーブルと、増分クエリ・全件更新のクエリの結果でキーが一意なら、成功した結果でもキーが一意である

**A merge by key keeps the key unique** — a non-trivial postcondition about the state
before the run and the state after it, for the real node semantics `nodeSem` with any
query semantics (so also the GoogleSQL semantics `Rel.answer`), covering every run the code
allows on an existing table. For any incremental node with the method merge by key: if the
table before the run holds no two rows that match on the key, no successful result of the
incremental query on this input holds two rows that match on the key, and — where a full
refresh is allowed — no successful result of the full-refresh query (the creation query unless the node has a full-refresh query of its own; evaluated without the
node's own table) holds two rows that match on the key, then the table after a successful
run holds no two rows that match on the key. All conditions are stated in the
precondition; nothing is assumed silently. Rows with a NULL key match nothing, so the
uniqueness is about non-NULL keys.

変数:
* `α` — クエリの型。例: SQL のクエリ
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `n` — ノードの名前。例: `mart.sales`
* `P` — ノードの定義。例: 方式が「キーによる更新と追加」の増分更新のノード
* `inc` — そのノードの増分実行のための宣言。例: キーが列 0、全件更新は許される
* `keys` — キーの列の位置。例: 列 0
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に注文 1・2 の 2 行がある入力
* `pre` — 更新前のテーブルの行。例: その 2 行
* `q` — 増分クエリの成功した結果。例: 注文 2（新しい内容）と注文 3 の 2 行
* `q#2` — 作成のクエリの成功した結果。例: 注文 1・2・3 の 3 行
* `t` — 実行後のテーブル。例: 注文 1・2・3 の 3 行 -/
theorem merge_node_preserves_key_uniqueness {α : Type} (sem : α → Semantics Database Table)
    (n : String) (P : NodeProgram α) (inc : Incremental α) (hi : P.incremental = some inc)
    (keys : List Nat) (hm : inc.method = .mergeByKey keys) :
    PartialCorrect (nodeSem sem n P)
      ⟨fun db => (∃ pre, db n = some pre ∧ KeyUnique keys pre) ∧
          (∀ q, sem inc.query db (.success q) → KeyUnique keys q) ∧
          (inc.fullRefresh = .allowed →
            ∀ q, sem (P.refreshQuery inc) (dropTable db n) (.success q) → KeyUnique keys q),
       fun _ t => KeyUnique keys t, false⟩ := by
  rintro db t ⟨⟨pre, hpre, hu⟩, hq, hc⟩ hrun
  rcases (nodeSem_existing sem n P inc hi db pre hpre _).1 hrun with ⟨hf, hcr⟩ | h
  · exact hc hf t hcr
  · cases h with
    | applied hqr hup =>
      rw [hm] at hup
      simp only [Updated] at hup
      split at hup
      · cases hup
      · obtain ⟨t', ht', hp⟩ := hup
        cases ht'
        exact (merge_preserves_key_uniqueness keys pre _ hu (hq _ hqr)).perm hp

/-- 題名: 名前の重複の無いパイプラインの中のキーによる更新と追加のノードも、既存のテーブルと増分クエリの結果でキーが一意で、全件置換が許されるときはテーブルの無い状態での全件置換のクエリの結果でもキーが一意なら、成功した結果でキーが一意である

**The same for a whole pipeline**, in the form of the contract a proof goal states
(`PartialCorrect` of `dagSem`): for a pipeline whose node names are distinct and whose
target is such a merge node, if the target table of the input database — the state before
the run — holds no two rows that match on the key, no successful result of the incremental
query, on any database whose target table is that of the input, holds two rows that match
on the key, and — where a full refresh is allowed — the same holds of the creation query
on any database without the target table, then the target table after a successful run of
the pipeline holds no two rows that match on the key. The conditions on the results of the
two queries are stated hypotheses; they are not derived from the SQL here.

変数:
* `α` — クエリの型。例: SQL のクエリ
* `sem` — クエリの意味。例: GoogleSQL のクエリの意味
* `nodes` — パイプラインのノードの並び。例: `stg.orders` と `mart.sales`
* `n` — 対象テーブルの名前。例: `mart.sales`
* `P` — 対象のノードの定義。例: 方式が「キーによる更新と追加」の増分更新のノード
* `inc` — そのノードの増分実行のための宣言。例: キーが列 0、全件更新は許される
* `keys` — キーの列の位置。例: 列 0
* `db` — 入力のデータベース（更新前の状態を含む）。例: `mart.sales` に注文 1・2 の 2 行がある入力
* `pre` — 対象テーブルの更新前の行。例: その 2 行
* `db₁` — 対象テーブルが入力と同じである任意のデータベース。例: `stg.orders` が置き換わったデータベース
* `q` — 増分クエリの成功した結果。例: 注文 2（新しい内容）と注文 3 の 2 行
* `db₁#2` — 対象テーブルの無い任意のデータベース。例: `stg.orders` だけがあるデータベース
* `q#2` — 作成のクエリの成功した結果。例: 注文 1・2・3 の 3 行
* `t` — 実行後の対象テーブル。例: 注文 1・2・3 の 3 行 -/
theorem merge_pipeline_preserves_key_uniqueness {α : Type} (sem : α → Semantics Database Table)
    (nodes : List (String × NodeProgram α)) (hnd : (nodes.map (·.1)).Nodup)
    (n : String) (P : NodeProgram α) (hmem : (n, P) ∈ nodes)
    (inc : Incremental α) (hi : P.incremental = some inc)
    (keys : List Nat) (hm : inc.method = .mergeByKey keys) :
    PartialCorrect (dagSem (nodeSem sem) nodes n)
      ⟨fun db => (∃ pre, db n = some pre ∧ KeyUnique keys pre) ∧
          (∀ db₁ q, db₁ n = db n → sem inc.query db₁ (.success q) → KeyUnique keys q) ∧
          (inc.fullRefresh = .allowed →
            ∀ db₁ q, db₁ n = none → sem (P.refreshQuery inc) db₁ (.success q) → KeyUnique keys q),
       fun _ t => KeyUnique keys t, false⟩ := by
  rintro db t ⟨⟨pre, hpre, hu⟩, hq, hc⟩ hrun
  obtain ⟨db₁, h1, h2⟩ := dagSem_target_prestate (nodeSem sem) nodes hnd n P hmem db t hrun
  exact merge_node_preserves_key_uniqueness sem n P inc hi keys hm db₁ t
    ⟨⟨pre, by rw [h1]; exact hpre, hu⟩, fun q hqr => hq db₁ q h1 hqr,
      fun hf q hqr => hc hf _ q (by simp [dropTable, withPre]) hqr⟩ h2

/-- 題名: 例: 既存の表でキーが一意でも、増分クエリの結果に、既存の行と合わない同じキーの行が 2 つあれば、結果ではキーが一意にならない

The premises are needed: result rows with the same key that match no existing row are
all inserted, so the key is not unique after the merge although it was before. -/
theorem merge_needs_unique_source :
    KeyUnique [0] [order 1 100] ∧
    ¬ KeyUnique [0] (mergeRows [0] [order 1 100] [order 3 300, order 3 310]) := by
  unfold KeyUnique
  decide

/-! ## 3. Verification -/

/-- An assumption about the state before the run: the existing `mart.sales` holds no row
whose amount is NULL. -/
def aPre : String × Digest := ("PRE-NO-NULL-AMOUNT", "a:pre")

def libI : ReqLib where
  req := lib₀.req
  assume a :=
    if a = aPre then some ⟨.author, ["mart.sales"], [], fun _ db => ∀ t, db "mart.sales" = some t → ∀ r ∈ t, r ≠ [none]⟩
    else lib₀.assume a

/-- A database on which every assumption of `libI` holds: `raw.orders` and `mart.sales`
exist and are empty. -/
def dbI : Database := fun t =>
  if t = "raw.orders" then some [] else if t = "mart.sales" then some [] else none

open Dependency in
/-- `mart.sales` as an incremental table. Its creation query reads `stg.orders`; its
incremental query refers to `mart.sales` itself — the state before the run. -/
def gInc (kind : NodeKind) (incrementalRefs : Option (List String)) : Graph :=
  { nodes := [{ name := "mart.sales", kind := kind, aliases := [], declaredDeps := ["stg.orders"],
                sqlRefs := ["stg.orders"], sqlDigest := "h1", incrementalRefs := incrementalRefs },
              { name := "stg.orders", kind := .view, aliases := [], declaredDeps := ["raw.orders"],
                sqlRefs := ["raw.orders"], sqlDigest := "h0" }],
    sources := ["raw.orders"] }

/-- The resolved definitions: `stg.orders` is a full-refresh view; `mart.sales` is created
from `stg.orders` and updated, with the given method, from a query that reads
`mart.sales` itself. The project declares nothing about rebuilding: a full refresh is
allowed, so the goals of the examples speak about the full refresh and the incremental run. -/
def resInc (method : UpdateMethod) : Digest → Option (NodeProgram Statement) := fun d =>
  if d = "h0" then some (.table qStg₀)
  else if d = "h1" then some ⟨qMart₀, some ⟨⟨.scan "mart.sales", [.int64]⟩, method, .allowed, none⟩⟩
  else none

/-- The checkers of the example world, for a resolver, a graph and a specification. The
kernel fixture accepts the proof `π1` of postcondition goals for `d1` (a trivial
postcondition) whose version resolves. -/
def world (res : Digest → Option (NodeProgram Statement)) (g : Dependency.Graph)
    (sp : SpecIdentity) : Checkers where
  kernel gl prf :=
    prf == "π1" && gl.statement == "d1" && gl.kind == .post && gl.target == "mart.sales" &&
      (pipelineNodes res gl.impl.closure).isSome
  audit _ := true
  counterexample _ _ := false
  satWitness as d := d == "w" && as.all fun a => (libI.assume a).isSome
  satRefutation _ _ := false
  resolve := res
  lib := libI
  contracts := []
  semantics := "semantics:example"
  catalog _ := cat₀
  graph d := if d == "art" then some g else none
  outputColumns d t := if d == "art" && t == "mart.sales" then some [⟨"amount", .int64⟩] else none
  config d := if d == "cfg" then some ⟨true, supportedDialect, supportedEngine⟩
    else none
  spec d t := if d == sp.specDigest && t == "mart.sales" then some sp else none

theorem libI_assume_dbI (a : String × Digest) (d : Premise) (h : libI.assume a = some d) :
    d.holds world₀ dbI := by
  simp only [libI] at h
  split at h
  · cases h
    refine ⟨fun _ hn => (nomatch hn), ?_⟩
    intro t ht r hr
    have : t = [] := by simpa [restrictTo, dbI] using ht.symm
    subst this
    cases hr
  · simp only [lib₀] at h
    split at h
    · cases h
      refine ⟨fun _ hn => (nomatch hn), ?_⟩
      intro t k hk
      simp only [cat₀] at hk
      split at hk
      · rename_i ht
        subst ht
        exact ⟨[], by simp [restrictTo, dbI], fun _ hr => by cases hr⟩
      · cases hk
    · split at h
      · cases h; exact ⟨fun _ hn => (nomatch hn), trivial⟩
      · cases h

/-- 題名: 例: この例の検査器の一式は、どの解決表、依存グラフ、仕様についても健全である

The checkers of the example world are sound, for every resolver, graph and
specification: the examples below are not about an unsound world. -/
theorem world_sound (res : Digest → Option (NodeProgram Statement)) (g : Dependency.Graph)
    (sp : SpecIdentity) :
    CheckersSound (elabOf res libI) (world res g sp) where
  kernel := by
    intro gl prf hk _
    simp only [world, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hk
    obtain ⟨⟨⟨⟨_, hst⟩, hkind⟩, htgt⟩, ns, hns⟩ := hk
    have hreq : libI.req gl.statement = some ⟨"mart.sales", [⟨"amount", .int64⟩], fun _ _ => True⟩ := by
      simp [libI, lib₀, hst]
    unfold Goal.denote
    rw [hkind]
    exact ⟨_, hreq, htgt.symm, fun w =>
      ⟨dagSem (fun n => nodeSem (stmtSem w n) n) ns gl.target, by simp [versionSem, elabOf, hns], fun _ _ _ _ => trivial⟩⟩
  counterexample := by intro _ _ h; simp [world] at h
  satWitness := by
    intro as d h
    simp only [world, Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_exists] at h
    refine ⟨world₀, dbI, fun a ha => ?_⟩
    obtain ⟨d', hd'⟩ := h.2 a ha
    exact ⟨d', hd', libI_assume_dbI a d' hd'⟩
  satRefutation := by intro _ _ h; simp [world] at h
  resolve := rfl
  lib := rfl
  meaning := by
    intro w v target ns h
    have h' : pipelineNodes res v.closure = some ns := h
    exact ⟨_, by simp [elabOf, h']; rfl⟩

/-- A proof of the proposition `p₁` that uses the assumptions `used`. -/
def evOf (sp : SpecIdentity) (used : AssumptionSet) : ProofEvidence :=
  { key := p₁.key, binding := genBinding sp impl₀,
    goal := genGoal sp impl₀.version p₁ used,
    artifact := .proof "π1" used, statedSat := .witness "w", usedSat := .witness "w" }

def reqOf (sp : SpecIdentity) (used : AssumptionSet) : Request :=
  { target := "mart.sales", spec := sp, impl := impl₀, closureOrder := order₀,
    evidence := [evOf sp used] }

/-- The graph in which the incremental query's reference to `mart.sales` is recorded. -/
def gOk : Dependency.Graph := gInc .incremental (some ["mart.sales"])

-- The decisions below unfold whole requests and reports; the default limit of the
-- elaborator is too low for them.
set_option maxRecDepth 100000

/-- 題名: 例: 「追加」の増分更新のノードを含むパイプラインで、依存閉包は対応範囲内になり、検証が成立する

**A legitimate self-reference is accepted.** `mart.sales` is incremental, its
incremental query reads `mart.sales` itself, the method is append: the dependency closure
passes, the closure is supported, the verification is established. -/
theorem append_accepted :
    Dependency.checkClosure gOk "mart.sales" order₀ = true ∧
    closureStatus (world (resInc .append) gOk spec₀) impl₀.version = .supported ∧
    verify (world (resInc .append) gOk spec₀) (reqOf spec₀ [("A1", "a1")]) = true := by decide

/-- 題名: 例: 「キーによる更新と追加」の増分更新のノードを含むパイプラインで、検証が成立する

The same with merge by key on column 0. -/
theorem merge_accepted :
    verify (world (resInc (.mergeByKey [0])) gOk spec₀) (reqOf spec₀ [("A1", "a1")]) = true := by
  decide

/-- 題名: 例: 意味の定められていない更新方式（insert_overwrite）のノードがあると、検証は成立せず、終了コードは 4 で、報告がそのノードと方式を挙げる

**An update method without a formal meaning is outside the supported range.** The
proof that is accepted for append is not accepted: exit class 4, the proposition is "not
proved" with the reason "unsupported", and the report names the node and the method. -/
theorem unsupported_method_rejected :
    let rep := mkReport (world (resInc (.other "insert_overwrite")) gOk spec₀)
      (reqOf spec₀ [("A1", "a1")])
    rep.established = false ∧ rep.exitClass = .unsupported ∧ rep.exitClass.code = 4 ∧
    rep.closure = .unsupportedUpdate ∧
    rep.nodes = [⟨"stg.orders", "h0", .supported, none, []⟩,
      ⟨"mart.sales", "h1", .unsupportedUpdate "insert_overwrite", none, []⟩] ∧
    rep.obligations.map (fun x => (x.result, x.reasons)) = [(.notProved, [.unsupported])] := by
  decide

/-- 題名: 例: 増分更新の宣言と依存の記録が食い違う 4 つの場合では、終了の大分類は「入力が使えない」である

**An inconsistent declaration is unusable input** (exit class 3), whatever proof is
presented: the incremental query reads `mart.sales` but the graph records no such
reference in the incremental query; a merge without a key; an incremental query for a node
that is not incremental. -/
theorem inconsistent_declaration_unusable :
    (mkReport (world (resInc .append) (gInc .incremental (some ["stg.orders"])) spec₀)
      (reqOf spec₀ [("A1", "a1")])).exitClass = .unusableInput ∧
    (mkReport (world (resInc (.mergeByKey [])) gOk spec₀)
      (reqOf spec₀ [("A1", "a1")])).exitClass = .unusableInput ∧
    (mkReport (world (resInc .append) (gInc .table (some ["mart.sales"])) spec₀)
      (reqOf spec₀ [("A1", "a1")])).exitClass = .unusableInput ∧
    (mkReport (world (resInc .append) (gInc .table none) spec₀)
      (reqOf spec₀ [("A1", "a1")])).exitClass = .unusableInput := by decide

/-- 題名: 例: キーによる更新のキーがテーブルの列の範囲外なら、依存閉包の状態は「型が合わない」である

A merge key that is not a column of the table: the closure is not well typed (exit
class 4). -/
theorem merge_key_out_of_range :
    closureStatus (world (resInc (.mergeByKey [3])) gOk spec₀) impl₀.version = .illTyped := by
  decide

/-- 題名: 例: 仕様に明示されていない、更新前の状態についての前提を使う証明では、検証は成立しない

**A proof that uses an assumption about the state before the run which the
specification does not state is not accepted.** The proof uses `aPre` ("the existing
`mart.sales` holds no NULL amount"); the specification `spec₀` states only `A1` and `A2`.
The verification is not established. -/
theorem unstated_prestate_assumption_rejected :
    let rep := mkReport (world (resInc .append) gOk spec₀) (reqOf spec₀ [("A1", "a1"), aPre])
    verify (world (resInc .append) gOk spec₀) (reqOf spec₀ [("A1", "a1"), aPre]) = false ∧
    rep.established = false ∧ rep.exitClass ≠ .success ∧
    rep.obligations.map (fun x => x.result) = [.notProved] := by decide

/-- The specification that states the assumption about the state before the run. -/
def specPre : SpecIdentity :=
  { spec₀ with specDigest := "r4", commonAssumptions := [("A1", "a1"), aPre] }

/-- 題名: 例: 更新前の状態についての前提を明示すれば同じ証明が受理され、報告書はその前提を更新前の状態の前提として外部確認に挙げる

**The same proof is accepted once the assumption is stated**, and the report lists the
assumption: the result is "proved under its assumptions". The assumption declares
`mart.sales`, the incremental target itself, so the report classifies it as an assumption
about the state before the run; the proof that uses it holds only for runs whose earlier
state satisfies it. Nothing says that the existing table in fact satisfies it: that is to
be confirmed outside, or established by proofs about the earlier runs
(`Pipeline.invariant_after_runs`).

The report also tells the use of each stated assumption apart: `A1` and the assumption
about the state before the run are hypotheses of the goal the accepted proof proves, so
they need confirmation outside; `A2` is stated but used by no accepted proof. That does not
deny the establishment, and it does not say that `A2` holds. -/
theorem stated_prestate_assumption_listed :
    let rep := mkReport (world (resInc .append) gOk specPre) (reqOf specPre [("A1", "a1"), aPre])
    rep.established = true ∧ rep.exitClass = .success ∧
    rep.assumptions = [("A1", "a1"), aPre, ("A2", "a2")] ∧
    rep.obligations.map (fun x => (x.result, x.assumptions, x.used)) =
      [(.proved, [("A1", "a1"), aPre, ("A2", "a2")],
        [⟨("A1", "a1"), some .otherInputs, some .author⟩, ⟨aPre, some .preState, some .author⟩])] ∧
    rep.assumptionRows =
      [⟨("A1", "a1"), ["raw.orders"], some .otherInputs, some .author, .needsConfirmation⟩,
       ⟨aPre, ["mart.sales"], some .preState, some .author, .needsConfirmation⟩,
       ⟨("A2", "a2"), [], some .otherInputs, some .author, .unused⟩] ∧
    rep.assumptionsWith .needsConfirmation = [("A1", "a1"), aPre] ∧
    rep.assumptionsWith .unused = [("A2", "a2")] ∧
    rep.assumptionsWith .undetermined = [] := by decide

/-- 題名: 例: 増分更新の対象について、報告書は受理された証明が及ぶ実行の範囲を示す

**For the incremental target the report says which runs the accepted proof speaks
about.** The proof above uses an assumption about the state before the run and no
assumption "the table does not exist": the row is reported as covering, of the runs from
the absent table and of the runs on an existing table, those whose input satisfies that
assumption — which states these are is not read off the declaration, and the report does
not say. The summary of the statement lists the row on both sides with that coverage. The
same specification without an accepted proof covers nothing, and the summary lists no row. -/
theorem prestate_proof_coverage :
    let r := reqOf specPre [("A1", "a1"), aPre]
    let rep := mkReport (world (resInc .append) gOk specPre) r
    let rep' := mkReport (world (resInc .append) gOk specPre)
      { r with evidence := r.evidence.map fun e => { e with artifact := .proof "π2" [("A1", "a1"), aPre] } }
    rep.obligations.map (·.coverage) = [some ⟨.underPreState, .underPreState⟩] ∧
    rep.statementCoverage.map (fun x => (x.initial.map (·.coverage), x.update.map (·.coverage))) =
      [([.underPreState], [.underPreState])] ∧
    rep'.obligations.map (·.coverage) = [some ⟨.nothing, .nothing⟩] ∧
    rep'.statementCoverage.map (fun x => (x.initial, x.update)) = [([], [])] := by decide

/-- 題名: 例: 受理された証明が無ければ、どの前提も未使用とは報告されず、使用は「確定していない」になる

**Without an accepted proof, no assumption is reported as unused.** The same
specification with a proof the kernel fixture does not accept: the proposition is not
proved, and the use of every stated assumption is "not determined". -/
theorem usage_undetermined_without_proof :
    let r := reqOf specPre [("A1", "a1"), aPre]
    let rep := mkReport (world (resInc .append) gOk specPre)
      { r with evidence := r.evidence.map fun e => { e with artifact := .proof "π2" [("A1", "a1"), aPre] } }
    rep.exitClass = .notEstablished ∧
    rep.obligations.map (fun x => (x.result, x.used)) = [(.notProved, [])] ∧
    rep.assumptionsWith .needsConfirmation = [] ∧ rep.assumptionsWith .unused = [] ∧
    rep.assumptionsWith .undetermined = [("A1", "a1"), aPre, ("A2", "a2")] := by decide

/-- 題名: 例: 毎回作り直すテーブルの更新前の状態についての前提は正当な入力の外にあり、検証は成立せず入力が使えない（終了コード 3）で終わる

**An assumption about a table that is not an input of the verification target is
rejected.** The same specification over the pipeline in which `mart.sales` is an ordinary
table, rebuilt at every run: it has no state before the run, so `mart.sales` is not a
legitimate input and the assumption that declares it makes the input unusable (exit code
3). The diagnostic names the assumption and the table. -/
theorem assumption_outside_inputs_unusable :
    let c := world res₀ g₀ specPre
    let r := reqOf specPre [("A1", "a1")]
    verify c r = false ∧ (mkReport c r).failed = [.types] ∧
    (mkReport c r).exitClass = .unusableInput ∧
    assumptionScopeViolations c r = [(aPre, "mart.sales")] := by decide

/-- **An assumption depends only on the tables it declares**, on a concrete case: `A1`
declares `raw.orders`. A database that also holds an unrelated table with a row satisfies
`A1` exactly if the database without that table does. -/
example (extra : Table) :
    ∀ d, libI.assume ("A1", "a1") = some d →
      (d.holds world₀ (fun t => if t = "raw.customers" then some extra else dbI t) ↔ d.holds world₀ dbI) := by
  intro d _
  refine d.holds_congr _ _ _ fun n hn => ?_
  have hd : d = ⟨.author, ["raw.orders"], [], fun _ => Conforms cat₀⟩ := by
    simp_all [libI, lib₀, aPre]
  subst hd
  have : n = "raw.orders" := by simpa [Premise.declared] using hn
  subst this
  simp

/-- 題名: 健全な検査器のもとで、増分クエリが自分のテーブルを読む増分更新のノードを含む依頼の検証が成立する例がある

Non-vacuity: in a world of sound checkers the verification of an incremental table is
established, and the general theorems then say what holds. -/
theorem incremental_verification_satisfiable :
    ∃ (E : Elab) (c : Checkers) (r : Request), CheckersSound E c ∧ verify c r = true ∧
      ∃ n P inc, pipelineNodes c.resolve r.impl.closure = some [("stg.orders", .table qStg₀), (n, P)] ∧
        P.incremental = some inc ∧ inc.query.query = .scan n :=
  ⟨_, _, _, world_sound (resInc .append) gOk spec₀, append_accepted.2.2, "mart.sales",
    ⟨qMart₀, some ⟨⟨.scan "mart.sales", [.int64]⟩, .append, .allowed, none⟩⟩,
    ⟨⟨.scan "mart.sales", [.int64]⟩, .append, .allowed, none⟩,
    rfl, rfl, rfl⟩

/-! ## The node at which typing fails, a declared feature without formal meaning, and
evidence made under another semantics -/

/-- **An ill-typed closure is located.** The merge key 5 is not a column of `mart.sales`
(the table has one column): the closure is ill typed, the run ends as unsupported (4), and
the report names the node and the reason. `stg.orders`, before it in the order, carries no
reason. -/
theorem ill_typed_located :
    let rep := mkReport (world (resInc (.mergeByKey [0, 5])) gOk spec₀)
      (reqOf spec₀ [("A1", "a1")])
    rep.established = false ∧ rep.exitClass.code = 4 ∧ rep.closure = .illTyped ∧
    rep.nodes.map (fun x => (x.name, x.typeFault)) =
      [("stg.orders", none), ("mart.sales", some (.keyOutOfRange 5))] := by
  decide

open Dependency in
/-- The graph of the example with a declared feature that has no formal meaning on
`mart.sales`: extra predicates of the merge. -/
def gDeclared : Graph :=
  { gOk with nodes := gOk.nodes.map fun n =>
      if n.name = "mart.sales" then
        { n with declaredUnsupported := [("incremental_predicates", "DBT_INTERNAL_DEST.day > '2026-01-01'")] }
      else n }

/-- **A declared feature without formal meaning is rejected, not dropped.** With the same
resolved definitions and the same proof that is accepted for the append update
(`append_accepted`), the verification is not established: the run ends as unsupported (4),
the proposition is "not proved" with the reason "unsupported", and the row of `mart.sales`
lists the declared feature. -/
theorem declared_feature_rejected :
    let rep := mkReport (world (resInc .append) gDeclared spec₀) (reqOf spec₀ [("A1", "a1")])
    verify (world (resInc .append) gOk spec₀) (reqOf spec₀ [("A1", "a1")]) = true ∧
    rep.established = false ∧ rep.exitClass.code = 4 ∧
    rep.nodes.map (fun x => (x.name, x.declaredUnsupported)) =
      [("stg.orders", []),
       ("mart.sales", [("incremental_predicates", "DBT_INTERNAL_DEST.day > '2026-01-01'")])] ∧
    rep.obligations.map (fun x => (x.result, x.reasons)) = [(.notProved, [.unsupported])] := by
  decide

/-- The proof of the example, declared for the goal of the same implementation under
another semantics digest. -/
def evOtherSemantics : ProofEvidence :=
  { key := p₁.key, binding := genBinding spec₀ impl₀,
    goal := genGoal spec₀ { impl₀.version with semanticsDigest := "semantics:another" } p₁
      [("A1", "a1")],
    artifact := .proof "π1" [("A1", "a1")], statedSat := .witness "w", usedSat := .witness "w" }

/-- 題名: 例: 別の意味論のもとで作った証拠は数えられない（単独なら終了コード 1、現行の証拠と並べば 0 で未使用と挙がる。ツールに無い意味論を名指す依頼は 4）

**Evidence made under another semantics does not count.** The kernel fixture would
accept the proof `π1` for the goal it declares; it is not used, because that goal carries
another semantics digest than the implementation under verification. Alone it leaves the
proposition not proved (exit code 1) and is listed as unused with the reason "another
semantics"; next to the proof for the present goal it changes nothing (exit code 0) and is
still listed. A request whose implementation identity names a digest the running tool
does not have ends as unsupported (4). -/
theorem other_semantics_not_counted :
    let c := world (resInc .append) gOk spec₀
    let r := reqOf spec₀ [("A1", "a1")]
    let alone := mkReport c { r with evidence := [evOtherSemantics] }
    let both := mkReport c { r with evidence := r.evidence ++ [evOtherSemantics] }
    c.kernel evOtherSemantics.goal "π1" = true ∧
    alone.established = false ∧ alone.exitClass.code = 1 ∧
    alone.unused.map (·.reason) = [.otherSemantics] ∧
    alone.obligations.map (·.result) = [.notProved] ∧
    both.established = true ∧ both.exitClass.code = 0 ∧
    both.unused.map (·.reason) = [.otherSemantics] ∧
    (mkReport c { r with impl := { r.impl with semanticsDigest := "semantics:another" } }).exitClass.code = 4 := by
  decide

end Flowtract.Examples.Incremental
