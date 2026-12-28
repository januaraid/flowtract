import Flowtract.Pipeline
import Flowtract.Adapter.Json
import Flowtract.Adapter.Script

/-!
# Flowtract.Adapter.Update — from the declared update of a framework to the statement it sends

An incremental node declares, in the compiled artifact, how the result of its incremental
query is applied to the existing table: a strategy, a unique key, and whether the table may
be rebuilt. This module is the **rule** that maps such a declaration to the kind of update it means
(`DeclaredUpdate`: append, update and insert by key, an update only its statement describes) and to the declaration from which the
statement is written (`UpdateStatement`, `UpdateStatement.jobs`) — or to "no formal
meaning", with the reason. The rule is a definition and is run as it is; no second
implementation exists.

The result keeps the key **column names** as written (`DeclaredUpdate.mergeByKey`),
including their upper and lower case. Nothing is resolved here: the statement contains the names as the tool writes them, and it is
analysed against the columns of the existing table and converted like any other statement of the node
(`GoogleSql.Tree.Script`). So the columns of the incremental query are matched to those of the table **by name**, as the statement
says, and a name that denotes no column is refused there. A key list that names the same column twice **as written** is no
"update and insert by key" for this rule; the statement decides what it does.

**What the rule rests on.** For the examined versions — Dataform core 3.2.1, dbt-core
1.12.8 with dbt-bigquery 1.12.5 — the statements the rule assumes were read in the tools'
sources and compared with the statements and the resulting tables of real runs on a
BigQuery development project: the statements and the behaviour agreed for those versions.
That is a finite comparison of the cases that were run, not a proof, and other versions
were not compared. That the tools behave as the rule says is a trust boundary; the reading
reports whether the version of the artifact is one of those examined
(`Flowtract.Adapter.Reading.versionConfirmed`).

* **Dataform.** Strategy not declared, `INCREMENTAL_STRATEGY_UNSPECIFIED` or `MERGE`:
  without `uniqueKey` (absent or empty) the run is a plain `INSERT` — append; with
  `uniqueKey` it is a `MERGE` on equality of those columns — merge by key.
  `INSERT_OVERWRITE` has no method of the model and is carried by its statements
  (`DeclaredUpdate.byStatement`, `Flowtract.Adapter.Script`). An unknown strategy is refused.
  `protected: true` declares that the table is never rebuilt.
* **dbt (BigQuery).** `incremental_strategy` not declared (`null`) or `merge`: without
  `unique_key` (absent or an empty list) the statement is `MERGE … ON FALSE`, which only
  inserts — append; with a `unique_key` written as a **list** of column names it is a `MERGE`
  on plain equality of those columns — merge by key. A `unique_key` written as a **string**
  has no method of the model and is carried by its statement, in both forms it can have,
  also when the string is a column name. With the default settings a string key
  behaves like the list with that one column, but whether a NULL key matches a NULL key
  then changes with the behaviour flag `enable_truthy_nulls_equals_macro`, which is in no
  compiled artifact, and the string is pasted into the statement as an expression.
  `insert_overwrite` is carried by its statements, and so is `microbatch`: one job per time span, chosen
  at run time and verified for every span (`Dbt.batchedQuery`). An unknown name is refused. `full_refresh: false` declares that the table is never
  rebuilt. **The statements are those of the built-in macros** of the packages `dbt` and
  `dbt_bigquery`. A project or an installed package can define macros that take their
  place (a materialization, `get_merge_sql`, an adapter-dispatched `bigquery__…` /
  `default__…` macro); the compiled code does not show it. That the update follows the
  standard processing is an outside confirmation; the reading of the manifest reports a
  macro of another package that can replace a built-in one as a warning and does not
  refuse the manifest for it (`Flowtract.Adapter.Dbt.macroWarnings`; owner decision
  2026-12-13, seventh directive; the limits are stated there).
* A key entry that is not a plain column identifier (`plainColumn`) gives no merge by key:
  both tools paste the entry into the statement as text, and the statement carries it. A key
  list that names the same column twice gives no merge by key either.
* **Everything else that changes the statement** — conditions on the rows, a restriction of the
  updated columns, an intermediate table, a header — makes the update one that is carried by its
  statements (`DeclaredUpdate.settled`): it is never taken for a plain append or merge.
* **Full refresh.** `protected: true` (Dataform) and `full_refresh: false` (dbt) declare
  that the table is never rebuilt. **Without such a declaration the reading is
  `allowed`** — a default, chosen on the side on which more has to be verified (both the
  incremental run and the full refresh); an absent declaration is not a defect. In the runs that were compared, Dataform with
  `--full-refresh` on a protected table still ran the incremental statement, and only
  `--override-protected` rebuilt the table: such a run is outside the model. What a full
  refresh runs when it is allowed is the creation query (`Flowtract.Adapter.Dataform`,
  `Flowtract.Adapter.Dbt` say what that leaves open for each tool).
* First creation and full replacement (table, view) are not incremental: there is nothing
  to map.

A declaration that maps to "no formal meaning" makes the node unsupported in the common
graph (`Flowtract.Adapter.toGraph`, `Flowtract.Adapter.mapped_other_rejected`).
-/

namespace Flowtract.Adapter

open Flowtract.Pipeline

/-- The unique key of an incremental node, as the artifact writes it.

意味: 増分更新のノードの一意キーの宣言。成果物に書かれたままの形で持つ。宣言なし、文字列 1 つ、
文字列の一覧、それ以外（書かれた JSON のまま）のいずれか。

例: dbt の `unique_key: "order_id"` は「文字列」、`unique_key: ["order_id"]` は「一覧」。 -/
inductive DeclaredKey where
  /-- 意味: キーの宣言が無い（項目が無い、または `null`）。 -/
  | absent
  /-- 意味: 文字列 1 つとして書かれたキー。例: `"order_id"`。 -/
  | text (written : String)
  /-- 意味: 文字列の一覧として書かれたキー。例: `["order_id", "day"]`。 -/
  | columns (names : List String)
  /-- 意味: それ以外の形で書かれたキー（書かれた JSON のまま）。 -/
  | other (written : String)
  deriving DecidableEq, Repr

/-- 意味: 成果物のキーの項目の値から、宣言されたキーを読む。項目が無いか `null` なら「宣言なし」、
文字列なら「文字列」、文字列だけの配列なら「一覧」、それ以外は書かれた JSON のまま。

例: `["event_id"]` は一覧 `event_id`。 -/
def DeclaredKey.ofJson : Option Json → DeclaredKey
  | none => .absent
  | some .null => .absent
  | some (.str s) => .text s
  | some j =>
    match j.strs? with
    | some names => .columns names
    | none => .other j.render

/-- 意味: 宣言されたキーを、報告のために文字にしたもの。 -/
def DeclaredKey.written : DeclaredKey → String
  | .absent => ""
  | .text s => Json.quote s
  | .columns names => (Json.arr (names.map .str)).render
  | .other w => w

/-- The update a declaration means: a method of the formal model with the key column names
as written, or no formal meaning.

意味: 宣言が表す更新。「追加」、「キーによる更新と追加」（キーの列名を、成果物に書かれたまま持つ）、
「文による更新」（形式モデルの更新方式には当たらないが、ツールが送る文を正確に書ける）、または
「形式的な意味を定めていない」（理由つき）。キーがどの列かは、更新の文を解析するときに、
テーブルとクエリの列に照らして決まる。

例: Dataform の `uniqueKey: ["order_id"]` は、列 `order_id` をキーとする「キーによる更新と追加」。 -/
inductive DeclaredUpdate where
  | append
  | mergeByKey (columns : List String)
  /-- 意味: 形式モデルの更新方式には当たらず、ツールが送る文（`RawIncremental.statement`）が意味を
  決める更新。例: パーティションの置き換え、更新先を絞る条件の付いた `MERGE`。 -/
  | byStatement
  /-- 意味: 形式的な意味を定めていない更新。`reason` は、成果物に書かれた方式の名前、または
  対応づけられない理由。 -/
  | other (reason : String)
  deriving DecidableEq, Repr

/-- 意味: 文字列が、そのまま列の名前として読める識別子かどうか。英字か `_` で始まり、英数字と
`_` だけからなる。式、修飾つきの名前、引用符つきの名前、空の文字列は当たらない。

例: `order_id` は真。`a.b`、`CONCAT(a, b)`、`a, b` は偽。 -/
def plainColumn (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun d => d.isAlphanum || d == '_'

/-- 意味: 更新が「形式的な意味を定めていない」とき、そのことを、意味を定めていない宣言された機能
として表したもの（機能の名前 `update method` と理由）。それ以外では空。 -/
def DeclaredUpdate.unsupported : DeclaredUpdate → List (String × String)
  | .other reason => [("update method", reason)]
  | _ => []

/-! ## Dataform -/

/-- 意味: Dataform の方式の名前のうち、キーの有無で「追加」か「キーによる更新と追加」に決まるもの。
方式が書かれていない場合も同じ扱いである。 -/
def dataformKeyed : List String := ["INCREMENTAL_STRATEGY_UNSPECIFIED", "MERGE"]

/-- 意味: Dataform で、方式がキーの有無で決まるときの更新。キーの宣言が無いか空なら「追加」、
列名だけの、同じ名前の重複が無い一覧なら「キーによる更新と追加」、ほかの一覧（同じ列名を 2 回
挙げたもの、式を含むもの）は「文による更新」、一覧でないものは意味を定めていない。列名の大文字・
小文字は書かれたまま持つ（列への解決は、更新の文の解析で行う）。 -/
def dataformByKey : DeclaredKey → DeclaredUpdate
  | .absent => .append
  | .columns [] => .append
  | .columns names =>
    if names.all plainColumn then
      if names.Nodup then .mergeByKey names else .byStatement
    else .byStatement
  | k => .other ("uniqueKey is not a list of column names: " ++ k.written)

/-- The update a Dataform declaration means (Dataform core 3.2.x).

意味: Dataform の宣言（`incrementalStrategy` と `uniqueKey`。書かれたまま）が表す更新。方式が
書かれていない、`INCREMENTAL_STRATEGY_UNSPECIFIED`、`MERGE` のときはキーの有無で決まる。
`INSERT_OVERWRITE` は「文による更新」。それ以外の方式は、書かれた名前を理由として、意味を定めて
いない。

例: 方式の宣言なし・キーなしは「追加」。 -/
def dataformUpdate (strategy : Option String) (key : DeclaredKey) : DeclaredUpdate :=
  match strategy with
  | none => dataformByKey key
  | some s =>
    if dataformKeyed.contains s then dataformByKey key
    else if s = "INSERT_OVERWRITE" then .byStatement else .other s

/-- 意味: Dataform の `protected` の宣言から、全件更新を許すかどうかを決める。`true` のときだけ
「作り直さない」。宣言が無い、または `false` なら「許される」。

`--override-protected` を付けた実行は、この宣言に反して作り直す。そのような実行は形式モデルの
外である（信頼境界）。 -/
def dataformFullRefresh (protectedFlag : Option Bool) : FullRefresh :=
  if protectedFlag = some true then .never else .allowed

/-! ## dbt (BigQuery) -/

/-- 意味: dbt（BigQuery）で、方式が `merge`（または宣言なし）のときの更新。キーの宣言が無ければ
「追加」（空の一覧も同じ）、列名だけの、同じ名前の重複が無い空でない一覧なら「キーによる更新と
追加」、文字列で書かれたキー・列名でない要素を含む一覧・同じ列名を 2 回挙げた一覧は「文による
更新」、文字列でも一覧でもないものは意味を定めていない。
列名の大文字・小文字は書かれたまま持つ（列への解決は、更新の文の解析で行う）。 -/
def dbtByKey : DeclaredKey → DeclaredUpdate
  | .absent => .append
  | .columns [] => .append
  | .columns names =>
    if names.all plainColumn then
      if names.Nodup then .mergeByKey names else .byStatement
    else .byStatement
  | .text _ => .byStatement
  | .other w => .other ("unique_key is neither a string nor a list of strings: " ++ w)

/-- The update a dbt declaration means (dbt-core 1.12.x, dbt-bigquery 1.12.x).

意味: dbt（BigQuery）の宣言（`incremental_strategy` と `unique_key`。書かれたまま）が表す更新。
方式が書かれていない（`null`）か `merge` のときはキーで決まる。`insert_overwrite` と `microbatch` は「文による
更新」。それ以外の方式（知らない名前）は、書かれた名前を理由として、意味を定めていない。

例: 方式の宣言なし・`unique_key: ["order_id"]` は、列 `order_id` をキーとする「キーによる更新と
追加」。`unique_key: "order_id"` は「文による更新」。 -/
def dbtUpdate (strategy : Option String) (key : DeclaredKey) : DeclaredUpdate :=
  match strategy with
  | none => dbtByKey key
  | some s =>
    if s = "merge" then dbtByKey key
    else if s = "insert_overwrite" ∨ s = "microbatch" then .byStatement else .other s

/-- 意味: dbt の `full_refresh` の設定から、全件更新を許すかどうかを決める。`false` のときだけ
「作り直さない」。設定が無い（`null`）なら「許される」。`true`（常に作り直す）のモデルは、テーブルとして
読むか（`Dbt.kindOf`）、方式がほかのもの（`microbatch` など）なら、対応範囲外である。 -/
def dbtFullRefresh (fullRefresh : Option Bool) : FullRefresh :=
  if fullRefresh = some false then .never else .allowed

/-! ## The statement of the declaration -/

/-- The statement declaration of a Dataform incremental table.

意味: Dataform の宣言から、更新の文を書くもとになる宣言を作る。`rest` は方法のほかの宣言、
`partitionBy` は書かれた分割の式。対応づけの規則（`dataformUpdate`）が意味を定めないもの、
`INSERT_OVERWRITE` なのに分割の式が無いものでは、書けない理由を持つ。

例: 方式の宣言なし・`uniqueKey: ["id"]` は、キー `id` の `MERGE`。 -/
def dataformStatement (strategy : Option String) (key : DeclaredKey) (partitionBy : Option String)
    (rest : DataformUpdate) : UpdateStatement :=
  match dataformUpdate strategy key with
  | .other reason => .unknown reason
  | _ =>
    if strategy = some "INSERT_OVERWRITE" then
      match partitionBy with
      | some p => .dataform { rest with method := .overwrite p }
      | none => .unknown "INSERT_OVERWRITE without bigquery.partitionBy"
    else match key with
      | .columns (k :: ks) => .dataform { rest with method := .merge (k :: ks) }
      | _ => .dataform { rest with method := .insert }

/-- 意味: `copy_partitions` で、整数の範囲で分割したモデルを断る理由と、その根拠。 -/
def copyOfNumbers : Grounded String where
  rule := "copy_partitions with an int64 column: which partition a number names is not established"
  grounds := [.source "macros/materializations/incremental_strategy/insert_overwrite.sql (bq_copy_partitions)" Studied.Product.dbtBigquery.text,
    .conservative "dbt names the partition by the value, and what a name that is no start of a range means was not established, so that the model is refused"]

/-- The statement declaration of a dbt incremental model.

意味: dbt の宣言から、更新の文を書くもとになる宣言を作る。`rest` は方法のほかの宣言、`partitions` は
書かれた `partitions`（無ければ空）。`insert_overwrite` と `microbatch` では、分割の宣言が無ければ、書けない
理由を持つ（dbt も実行時に失敗する）。`microbatch` のバッチ一つの文は、`insert_overwrite` の文と同じである。
`copy_partitions` は、`partitions` を書かず、分割の列が整数でないときだけ書ける。

例: 方式の宣言なし・`unique_key: ["id"]` は、キー `id` の `MERGE`。 -/
def dbtStatement (strategy : Option String) (key : DeclaredKey) (partitions : List String)
    (rest : DbtUpdate) : UpdateStatement :=
  match dbtUpdate strategy key with
  | .other reason => .unknown reason
  | _ =>
    if strategy = some "insert_overwrite" ∨ strategy = some "microbatch" then
      match rest.partition with
      | none => .unknown (strategy.getD "" ++ " without partition_by")
      | some p =>
        if rest.copied ∧ ¬ partitions.isEmpty then
          .unknown "copy_partitions together with partitions: the rows of the query outside the listed partitions are not written"
        else if rest.copied ∧ p.dataType = "int64" then
          .unknown copyOfNumbers.rule
        else .dbt { rest with method := if partitions.isEmpty then .overwriteDynamic p else .overwriteStatic p partitions }
    else if rest.copied then .unknown "copy_partitions with a strategy other than insert_overwrite and microbatch: dbt stops"
    else .dbt { rest with method := .merge (match key with
      | .columns (k :: ks) => .columns (k :: ks)
      | .text s => if s.isEmpty then .none else .expression s
      | _ => .none) }

/-- 題名: パーティションを複製で置き換えるモデルの更新の文を書くのは、クエリの行の属するパーティションを置き換え、分割の列が整数でないときだけである

変数:
* `strategy`、`key`、`partitions`、`rest` — 成果物に書かれた宣言
* `d` — 更新の文を書くもとになる宣言
* `h` — その宣言から、文を書けること -/
theorem dbtStatement_copied {strategy : Option String} {key : DeclaredKey} {partitions : List String} {rest d : DbtUpdate}
    (h : dbtStatement strategy key partitions rest = .dbt d) (hc : rest.copied = true) :
    (strategy = some "insert_overwrite" ∨ strategy = some "microbatch") ∧ partitions = [] ∧
      ∃ p, rest.partition = some p ∧ p.dataType ≠ "int64" ∧ d = { rest with method := .overwriteDynamic p } := by
  unfold dbtStatement at h
  split at h
  · cases h
  · split at h
    · rename_i hs
      split at h
      · cases h
      · rename_i p hp
        by_cases he : partitions.isEmpty
        · by_cases hi : p.dataType = "int64"
          · simp [hc, he, hi] at h
          · rw [ite_eq_right (fun x => x.2 he), ite_eq_right (fun x => hi x.2), ite_eq_left he] at h
            exact ⟨hs, by simpa using he, p, hp, hi, (UpdateStatement.dbt.inj h).symm⟩
        · rw [ite_eq_left ⟨hc, he⟩] at h
          cases h
    · simp at h

/-- 意味: 更新の宣言に、方法とキーのほかに文を変えるものが無いこと（行や更新先を絞る条件、更新する列の
限定、列の違いの確認、`sql_header` のどれも無い）。 -/
def UpdateStatement.plain : UpdateStatement → Bool
  | .dataform d => d.condition.isNone && d.partitionFilter.isNone && d.predicates.all blankText && !d.compared
  | .dbt d => d.predicates.isEmpty && d.updateColumns.isEmpty && d.excludeColumns.isEmpty && !d.compared &&
      d.header.isNone
  | .snapshot _ => false
  | .unknown _ => false

/-- The update of a node, from its method and key and from everything else its statement contains.

意味: 方式とキーから決まる更新 `u` に、文 `s` のほかの内容を反映したもの。文を書けなければ、その理由で
意味を定めていない。文を変えるものがほかにあれば「文による更新」。何も無ければ `u` のまま。

例: キーによる更新と追加に `updatePartitionFilter` が付けば「文による更新」。 -/
def DeclaredUpdate.settled (u : DeclaredUpdate) (s : UpdateStatement) : DeclaredUpdate :=
  match u, s with
  | .other reason, _ => .other reason
  | _, .unknown reason => .other reason
  | u, s => if s.plain then u else .byStatement

/-! ## What the rule never does -/

/-- 題名: Dataform のキーの宣言がキーによる更新と追加に対応づけられたなら、キーは重複の無い単純な列名の空でない並びである

補助定理: Dataform で、キーから決まる更新が「キーによる更新と追加」になるのは、キーが、
列名として読める識別子だけからなる、重複の無い空でない一覧のときだけである
（`dataformUpdate_merge` の証明に使う）。

変数:
* `key` — 成果物に書かれたキー。例: 一覧 `order_id`
* `cols` — 対応づけの結果のキーの列名。例: `order_id` -/
theorem dataformByKey_merge (key : DeclaredKey) (cols : List String)
    (h : dataformByKey key = .mergeByKey cols) :
    key = .columns cols ∧ cols ≠ [] ∧ (∀ c ∈ cols, plainColumn c = true) ∧ cols.Nodup := by
  cases key with
  | absent => simp [dataformByKey] at h
  | text s => simp [dataformByKey] at h
  | other w => simp [dataformByKey] at h
  | columns names =>
    cases names with
    | nil => simp [dataformByKey] at h
    | cons a t =>
      simp only [dataformByKey] at h
      split at h
      · rename_i hp
        split at h
        · rename_i hnd
          cases h
          exact ⟨rfl, by simp, fun c hc => List.all_eq_true.1 hp c hc, hnd⟩
        · cases h
      · cases h

/-- 題名: dbt のキーの宣言がキーによる更新と追加に対応づけられたなら、キーは重複の無い単純な列名の空でない並びである

補助定理: dbt で、キーから決まる更新が「キーによる更新と追加」になるのは、キーが、列名として
読める識別子だけからなる、重複の無い空でない一覧のときだけである（`dbtUpdate_merge` の証明に使う）。

変数:
* `key` — 成果物に書かれたキー。例: 一覧 `order_id`
* `cols` — 対応づけの結果のキーの列名。例: `order_id` -/
theorem dbtByKey_merge (key : DeclaredKey) (cols : List String)
    (h : dbtByKey key = .mergeByKey cols) :
    key = .columns cols ∧ cols ≠ [] ∧ (∀ c ∈ cols, plainColumn c = true) ∧ cols.Nodup := by
  cases key with
  | absent => simp [dbtByKey] at h
  | text s => simp [dbtByKey] at h
  | other w => simp [dbtByKey] at h
  | columns names =>
    cases names with
    | nil => simp [dbtByKey] at h
    | cons a t =>
      simp only [dbtByKey] at h
      split at h
      · rename_i hp
        split at h
        · rename_i hnd
          cases h
          exact ⟨rfl, by simp, fun c hc => List.all_eq_true.1 hp c hc, hnd⟩
        · cases h
      · cases h

/-- 題名: Dataform の宣言がキーによる更新と追加に対応づけられたなら、宣言されたキーは重複の無い単純な列名の空でない並びで、戦略は、名前があれば、キーの有無で方式が決まる戦略（MERGE か未指定）である

**Dataform の宣言が「キーによる更新と追加」に対応づけられるのは、キーが、列名として読める
識別子だけからなる、同じ名前の重複が無い空でない一覧として書かれており、方式が書かれていないか、キーの有無で決まる
方式（`INCREMENTAL_STRATEGY_UNSPECIFIED`、`MERGE`）のときだけである。** そのときのキーの列名は、
成果物に書かれた一覧そのものである。

変数:
* `strategy` — 成果物に書かれた方式の名前（無ければ「なし」）。例: `INCREMENTAL_STRATEGY_UNSPECIFIED`
* `key` — 成果物に書かれたキー。例: 一覧 `order_id`
* `cols` — 対応づけの結果のキーの列名。例: `order_id` -/
theorem dataformUpdate_merge (strategy : Option String) (key : DeclaredKey) (cols : List String)
    (h : dataformUpdate strategy key = .mergeByKey cols) :
    key = .columns cols ∧ cols ≠ [] ∧ (∀ c ∈ cols, plainColumn c = true) ∧ cols.Nodup ∧
      ∀ s, strategy = some s → s ∈ dataformKeyed := by
  cases strategy with
  | none => exact ⟨(dataformByKey_merge key cols h).1, (dataformByKey_merge key cols h).2.1,
      (dataformByKey_merge key cols h).2.2.1, (dataformByKey_merge key cols h).2.2.2,
      fun s hs => by cases hs⟩
  | some s =>
    simp only [dataformUpdate] at h
    split at h
    · rename_i hk
      have := dataformByKey_merge key cols h
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, fun s' hs' => by
        cases hs'
        simpa using hk⟩
    · split at h <;> cases h

/-- 題名: Dataform の宣言が追加に対応づけられたなら、キーは無いか空で、戦略は、名前があれば、キーの有無で方式が決まる戦略（MERGE か未指定）である

**Dataform の宣言が「追加」に対応づけられるのは、キーの宣言が無いか空の一覧で、方式が書かれて
いないか、キーの有無で決まる方式のときだけである。** キーを正確に決められない宣言（文字列、
列名でない要素など）が「追加」になることは無い。

変数:
* `strategy` — 成果物に書かれた方式の名前（無ければ「なし」）。例: 「なし」
* `key` — 成果物に書かれたキー。例: 宣言なし -/
theorem dataformUpdate_append (strategy : Option String) (key : DeclaredKey)
    (h : dataformUpdate strategy key = .append) :
    (key = .absent ∨ key = .columns []) ∧ ∀ s, strategy = some s → s ∈ dataformKeyed := by
  have hk : ∀ k, dataformByKey k = .append → k = .absent ∨ k = .columns [] := by
    intro k hk
    cases k with
    | absent => exact Or.inl rfl
    | text s => simp [dataformByKey] at hk
    | other w => simp [dataformByKey] at hk
    | columns names =>
      cases names with
      | nil => exact Or.inr rfl
      | cons a t =>
        simp only [dataformByKey] at hk
        split at hk
        · split at hk <;> cases hk
        · cases hk
  cases strategy with
  | none => exact ⟨hk key h, fun s hs => by cases hs⟩
  | some s =>
    simp only [dataformUpdate] at h
    split at h
    · rename_i hc
      exact ⟨hk key h, fun s' hs' => by
        cases hs'
        simpa using hc⟩
    · split at h <;> cases h

/-- 題名: Dataform で、知らない戦略の名前は、似た方式に置き換えず、意味の無い更新方式として対応づけられる

**Dataform の方式の名前が、キーの有無で決まる方式のどれでもなく、`INSERT_OVERWRITE` でもなければ、
更新は、その名前を理由として、意味を定めていないものになる。** キーが何であっても、近い方式に
読み替えない。

変数:
* `name` — 成果物に書かれた方式の名前。例: `REPLACE_ALL`
* `key` — 成果物に書かれたキー。例: 一覧 `event_id` -/
theorem dataformUpdate_unknown (name : String) (key : DeclaredKey) (h : name ∉ dataformKeyed)
    (ho : name ≠ "INSERT_OVERWRITE") :
    dataformUpdate (some name) key = .other name := by
  simp only [dataformUpdate]
  split
  · rename_i hc
    exact absurd (by simpa using hc) h
  · rfl

/-- 題名: dbt の宣言がキーによる更新と追加に対応づけられたなら、宣言されたキーは重複の無い単純な列名の空でない並びで、戦略は名前があれば merge である

**dbt の宣言が「キーによる更新と追加」に対応づけられるのは、キーが、列名として読める識別子
だけからなる、同じ名前の重複が無い空でない一覧として書かれており、方式が書かれていないか `merge` のときだけである。**
そのときのキーの列名は、成果物に書かれた一覧そのものである。文字列で書かれたキーは、それが
列名であっても対応づけられない。

変数:
* `strategy` — 成果物に書かれた方式の名前（`null` なら「なし」）。例: 「なし」
* `key` — 成果物に書かれたキー。例: 一覧 `order_id`
* `cols` — 対応づけの結果のキーの列名。例: `order_id` -/
theorem dbtUpdate_merge (strategy : Option String) (key : DeclaredKey) (cols : List String)
    (h : dbtUpdate strategy key = .mergeByKey cols) :
    key = .columns cols ∧ cols ≠ [] ∧ (∀ c ∈ cols, plainColumn c = true) ∧ cols.Nodup ∧
      ∀ s, strategy = some s → s = "merge" := by
  cases strategy with
  | none => exact ⟨(dbtByKey_merge key cols h).1, (dbtByKey_merge key cols h).2.1,
      (dbtByKey_merge key cols h).2.2.1, (dbtByKey_merge key cols h).2.2.2,
      fun s hs => by cases hs⟩
  | some s =>
    simp only [dbtUpdate] at h
    split at h
    · rename_i hk
      have := dbtByKey_merge key cols h
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, fun s' hs' => by
        cases hs'
        exact hk⟩
    · split at h <;> cases h

/-- 題名: dbt の宣言が追加に対応づけられたなら、キーは無いか空の一覧で、戦略は名前があれば merge である

**dbt の宣言が「追加」に対応づけられるのは、キーの宣言が無いか空の一覧で、方式が書かれていないか `merge`
のときだけである。**

変数:
* `strategy` — 成果物に書かれた方式の名前（`null` なら「なし」）。例: 「なし」
* `key` — 成果物に書かれたキー。例: 宣言なし -/
theorem dbtUpdate_append (strategy : Option String) (key : DeclaredKey)
    (h : dbtUpdate strategy key = .append) :
    (key = .absent ∨ key = .columns []) ∧ ∀ s, strategy = some s → s = "merge" := by
  have hk : ∀ k, dbtByKey k = .append → k = .absent ∨ k = .columns [] := by
    intro k hk
    cases k with
    | absent => exact Or.inl rfl
    | text s => simp [dbtByKey] at hk
    | other w => simp [dbtByKey] at hk
    | columns names =>
      cases names with
      | nil => exact Or.inr rfl
      | cons a t =>
        simp only [dbtByKey] at hk
        split at hk
        · split at hk <;> cases hk
        · cases hk
  cases strategy with
  | none => exact ⟨hk key h, fun s hs => by cases hs⟩
  | some s =>
    simp only [dbtUpdate] at h
    split at h
    · rename_i hc
      exact ⟨hk key h, fun s' hs' => by
        cases hs'
        exact hc⟩
    · split at h <;> cases h

/-- 題名: dbt の知らない戦略の名前は、似た方式に置き換えず、意味の無い更新方式として対応づけられる

**dbt の方式の名前が `merge` でも `insert_overwrite` でも `microbatch` でもなければ、更新は、その名前を理由として、
意味を定めていないものになる。** 知らない名前を、近い方式に読み替えない。

変数:
* `name` — 成果物に書かれた方式の名前。例: `delete+insert`
* `key` — 成果物に書かれたキー。例: 宣言なし -/
theorem dbtUpdate_unknown (name : String) (key : DeclaredKey) (h : name ≠ "merge")
    (ho : name ≠ "insert_overwrite") (hb : name ≠ "microbatch") :
    dbtUpdate (some name) key = .other name := by
  simp [dbtUpdate, h, ho, hb]

/-- 題名: dbt のキーが文字列 1 つで書かれていれば、追加にもキーによる更新と追加にも対応づけられない

**dbt で文字列として書かれたキーは、「追加」にも「キーによる更新と追加」にもならない。** NULL の
キーの比べ方が成果物からは決まらないからである。

変数:
* `strategy` — 成果物に書かれた方式の名前（`null` なら「なし」）。例: 「なし」
* `s` — 文字列として書かれたキー。例: `order_id` -/
theorem dbtUpdate_text_key (strategy : Option String) (s : String) :
    dbtUpdate strategy (.text s) ≠ .append ∧
      ∀ cols, dbtUpdate strategy (.text s) ≠ .mergeByKey cols := by
  cases strategy with
  | none => simp [dbtUpdate, dbtByKey]
  | some n =>
    simp only [dbtUpdate, dbtByKey]
    split
    · simp
    · split <;> simp

/-- 題名: 更新が追加かキーによる更新と追加とされるのは、方式とキーからそう決まり、文を変えるものがほかに何も無いときだけである

**行や更新先を絞る条件、更新する列の限定、列の違いの確認、`sql_header` のどれかがあるか、文を正確に
書けなければ、更新は「追加」とも「キーによる更新と追加」ともされない。**

変数:
* `u` — 方式とキーから決まる更新。例: キー `order_id` による更新と追加
* `s` — 文を書くもとになる宣言。例: 条件の付かない `MERGE`
* `v` — 反映した後の更新（追加か、キーによる更新と追加）。例: キー `order_id` による更新と追加 -/
theorem DeclaredUpdate.settled_plain (u v : DeclaredUpdate) (s : UpdateStatement)
    (hv : v = .append ∨ ∃ cols, v = .mergeByKey cols) (h : u.settled s = v) :
    u = v ∧ s.plain = true := by
  have hb : v ≠ .byStatement := by rcases hv with rfl | ⟨_, rfl⟩ <;> simp
  have ho : ∀ r, v ≠ .other r := by rcases hv with rfl | ⟨_, rfl⟩ <;> simp
  unfold DeclaredUpdate.settled at h
  split at h
  · exact absurd h.symm (ho _)
  · exact absurd h.symm (ho _)
  · split at h
    · exact ⟨h, by assumption⟩
    · exact absurd h.symm hb

/-- 題名: 更新の文を書けない宣言は、必ず、意味の無い更新方式として扱われる

変数:
* `u` — 方式とキーから決まる更新。例: 追加
* `reason` — 文を書けない理由。例: `insert_overwrite without partition_by` -/
theorem DeclaredUpdate.settled_unknown (u : DeclaredUpdate) (reason : String) :
    ∃ r, u.settled (.unknown reason) = .other r := by
  cases u <;> exact ⟨_, rfl⟩

end Flowtract.Adapter
