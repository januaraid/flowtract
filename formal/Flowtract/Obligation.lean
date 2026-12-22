import Flowtract.Pipeline
import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.Obligation — requirement statements, premises, and what a generated goal means

A requirement statement and the pipeline speak about the same objects: `Database` (the input
tables and, under the name of a node, the state of its table before the run) and `Table` (the
target after the run), over the values of the relational core.

* `ReqDef`, `AssumptionDef` — what an author writes.
* `Premise` — every premise of a goal in one form, whatever its origin.
* `Elab` — what the identifications of the verification model mean; the meaning of an
  implementation is given in every world of a run.
* `Goal.denote` — a fixed template: partial correctness (`post`) or total success (`success`) in
  every world, for every input that meets the premises. The statement and the kind decide it;
  there is no free parameter.

These definitions replace those of `Flowtract.Obligation` when the one-table model is removed.
-/

namespace Flowtract

open Flowtract.GoogleSql.Core Flowtract.Pipeline

/-- 意味: SQL の文 1 つ。問い合わせの実行計画と、結果の列の型。 -/
structure Statement where
  query : Rel
  cols : List SqlType

/-- A column of the final table as the specification states it. The column names of the final
table are its interface to the people and systems that read it, so a statement says them.

意味: 最終テーブルの列 1 つ。列の名前と型からなる。列の位置は、一覧の中の順序で決まる。列の名前は、最終テーブルを
読む人やシステムに対する約束なので、仕様が明示する。

例: `⟨"amount_cents", .int64⟩`。 -/
structure OutputColumn where
  /-- 意味: 列の名前。大文字と小文字の違いも区別して、SQL の出力の列の名前と比べる。 -/
  name : String
  /-- 意味: 列の型。 -/
  type : SqlType
  deriving DecidableEq, Repr

/-- 意味: 要件の文 1 つの定義。対象テーブル名、対象テーブルの列の名前と型、対象テーブルが満たすべき条件からなる。

例: 対象が `sales_daily`、列が 2 つ、条件が「売上金額の列に負の値が無い」という定義。 -/
structure ReqDef where
  target : String
  /-- The columns of the target table, with their names and types, in order: what a position of
  a row means. Compared with the columns the compiled SQL gives the target.

  意味: 対象テーブルの列の名前と型の、順序どおりの並び。行の位置が何の列かは、これで決まる。実装の SQL が対象テーブルに
  与える列と照合される。

  例: `[⟨"order_id", .int64⟩, ⟨"amount_cents", .int64⟩]`。 -/
  columns : List OutputColumn
  /-- 意味: 要件が求める条件そのもの。入力データベースと、できあがった対象テーブルの内容について述べる。

  例: 「対象テーブルのどの行も売上金額が 0 以上である」。 -/
  post : Database → Table → Prop

/-- 意味: 要件の文が述べる列の型だけの、順序どおりの並び。 -/
def ReqDef.schema (rd : ReqDef) : Pipeline.Schema := rd.columns.map (·.type)

/-- 意味: 入力データベース `db` のうち、名前の一覧 `ts` にあるテーブルだけを残した見え方。一覧にある名前のテーブルは `db` のまま（テーブルが無いことと、あって 0 行であることの区別も残る）で、一覧に無い名前はどれも「テーブルが無い」になる。前提の条件には、この見え方だけが渡される。

例: `ts` が `raw.orders` だけなら、`raw.orders` は元の内容のまま、`raw.customers` は元の内容が何であっても「無い」と見える。 -/
def restrictTo (db : Database) (ts : List String) : Database :=
  fun n => if n ∈ ts then db n else none

/-- 意味: 明示された前提 1 つの定義。その前提が対象とするテーブルの宣言（内容を読むテーブルと、存在しないと述べるテーブル）と、宣言したテーブルについての条件からなる。条件が読めるのは宣言したテーブルだけである（`AssumptionDef.holds`）。

例: 対象が `orders`、条件が「`orders` の `customer_id` 列はどの行でも NULL でない」という前提。増分更新の対象テーブル `sales_daily` を対象に宣言し、「更新前の `sales_daily` の注文 ID は重複しない」と述べる前提。`sales_daily` を「存在しない」と宣言する前提（初回の実行についての前提）。 -/
structure AssumptionDef where
  /-- 意味: この前提が内容を読むテーブルの名前の一覧。通常の入力テーブル（ソース）の名前か、増分更新のノードの名前（そのテーブルの更新前の状態を指す）。条件 `pred` に見えるのは、ここに挙げたテーブルだけである。

  例: `orders`。更新前の状態について述べる前提なら `sales_daily`。 -/
  tables : List String
  /-- 意味: この前提が「実行前には存在しない」と述べるテーブルの名前の一覧。前提が成り立つとは、条件 `pred` に加えて、ここに挙げたテーブルがどれも入力データベースに無いことである。増分更新のノードの初回の実行（テーブルがまだ無い）についての前提を、条件の中身を読まずに見分けられるようにするための宣言である。

  例: 初回の実行についての前提なら `sales_daily`。そうでない前提では空。 -/
  absent : List String := []
  /-- 意味: 前提の内容。宣言したテーブル（`tables`）だけを残した入力データベースが満たしているはずの条件。 -/
  pred : Database → Prop

/-- 意味: 前提が対象として宣言しているテーブルの全部。内容を読むテーブルと、存在しないと述べるテーブル。

例: `tables` が `orders`、`absent` が `sales_daily` なら、`orders` と `sales_daily`。 -/
def AssumptionDef.declared (d : AssumptionDef) : List String := d.tables ++ d.absent

/-- 意味: 前提 `d` が入力データベース `db` で成り立つ、という条件。`d` が存在しないと述べるテーブルがどれも `db` に無く、かつ、`d` が宣言したテーブルだけを残した見え方（`restrictTo`）が `d` の条件を満たすこと。宣言していないテーブルの内容は、この条件に現れない。

例: 対象が `orders` の前提「`customer_id` は NULL でない」は、`orders` の内容だけで成否が決まる。 -/
def AssumptionDef.holds (d : AssumptionDef) (db : Database) : Prop :=
  (∀ n ∈ d.absent, db n = none) ∧ d.pred (restrictTo db d.tables)

/-! ## Every premise of a goal in one form

A goal has premises of four origins: the author's assumptions, the declared schemas of the input
tables, the contracts of external calls, and what Flowtract generates about the execution
environment. The first two speak about the input tables, the last two about the world of a run
(`GoogleSql.Core.RunWorld`: the day of every node and the answers of external calls). `Premise` is the
common form; only `AssumptionDef` is written by an author. -/

/-- 意味: 前提の出どころ。
* `author` — 要件の作成者が Lean で述べた前提。
* `inputSchema` — 外部入力テーブルの、宣言されたスキーマ。
* `environment` — 実行環境の容量から Flowtract が生成する前提（行数が INT64 に収まることなど）。
* `contract` — 外部の処理の契約。

例: 「`orders` の `order_id` は重複しない」は `author`、`ML.PREDICT` の契約は `contract`。 -/
inductive PremiseOrigin where
  | author
  | inputSchema
  | environment
  | contract
  deriving DecidableEq, Repr

/-- 意味: 証明の対象に入る前提 1 つの、共通の形。出どころと、対象とするテーブルの宣言と、実行の世界（外部の処理の答えを含む）と、
宣言したテーブルだけを残した入力についての条件。作成者の前提は、世界について何も述べない（`AssumptionDef.toPremise`）。

例: 作成者の前提「`orders` の `order_id` は重複しない」、「外部の処理は契約に従う」という前提。 -/
structure Premise where
  origin : PremiseOrigin
  tables : List String
  absent : List String := []
  pred : RunWorld → Database → Prop

/-- 意味: 作成者の前提を、共通の形で書いたもの。条件は同じである。 -/
def AssumptionDef.toPremise (d : AssumptionDef) : Premise := ⟨.author, d.tables, d.absent, fun _ => d.pred⟩

/-- 意味: 前提が対象として宣言しているテーブルの全部。 -/
def Premise.declared (d : Premise) : List String := d.tables ++ d.absent

/-- 意味: 前提が、実行の世界 `w` と入力のデータベース `db` で成り立つこと。 -/
def Premise.holds (d : Premise) (w : RunWorld) (db : Database) : Prop :=
  (∀ n ∈ d.absent, db n = none) ∧ d.pred w (restrictTo db d.tables)

theorem AssumptionDef.toPremise_holds (d : AssumptionDef) (w : RunWorld) (db : Database) :
    d.toPremise.holds w db ↔ d.holds db := Iff.rfl

/-- 題名: 前提が宣言したテーブルの状態が同じ二つの入力では、前提は一方で成り立つとき、かつそのときに限り他方でも成り立つ

**前提の成否は、その前提が宣言したテーブルの内容だけで決まる。** 二つの入力データベースで、前提が宣言したテーブル（内容を読むテーブルと、存在しないと述べるテーブル）の状態がどれも同じなら、ほかのテーブルの内容がどう違っていても、前提は一方で成り立つとき、かつそのときに限り、他方でも成り立つ。モデルで定義できるどの前提についても成り立ち、前提を書く人の宣言や確認には依らない: 条件に渡されるのが、宣言したテーブルだけを残した見え方だからである。

変数:
* `d` — 前提の定義。例: 対象が `orders` の「`customer_id` は NULL でない」
* `w` — 実行の世界。例: 外部の処理を呼ばないパイプラインの、任意の世界
* `db` — 一方の入力データベース。例: `orders` に 3 行、`customers` に 2 行
* `db'` — もう一方の入力データベース。例: `orders` は同じ 3 行、`customers` は 0 行
* `n` — 前提が宣言したテーブルの名前。例: `orders` -/
theorem Premise.holds_congr (d : Premise) (w : RunWorld) (db db' : Database)
    (h : ∀ n ∈ d.declared, db n = db' n) : d.holds w db ↔ d.holds w db' := by
  have ht : restrictTo db d.tables = restrictTo db' d.tables := by
    funext n
    by_cases hn : n ∈ d.tables
    · simp [restrictTo, hn, h n (List.mem_append_left _ hn)]
    · simp [restrictTo, hn]
  have ha : (∀ n ∈ d.absent, db n = none) ↔ (∀ n ∈ d.absent, db' n = none) := by
    constructor
    · intro hx n hn
      rw [← h n (List.mem_append_right _ hn)]
      exact hx n hn
    · intro hx n hn
      rw [h n (List.mem_append_right _ hn)]
      exact hx n hn
  unfold Premise.holds
  rw [ht, ha]

/-! ## What a stated assumption is about, relative to the target table

For an incremental target the state of the target table before the run is part of the
input, and an assumption may declare it. From the declaration alone — without reading the
predicate — three kinds of assumption are told apart. -/

/-- 意味: 明示された前提が、対象テーブルに対して何についての前提かの区分。前提が宣言したテーブル
だけから決まり、条件の中身は読まない。

例: 対象 `sales_daily` を「存在しない」と宣言する前提は「初期状態」。`sales_daily` を内容を読む
テーブルに宣言する前提は「更新前の状態」。`orders` だけを宣言する前提は「ほかの入力」。 -/
inductive AssumptionAbout where
  /-- 意味: 対象テーブルが実行前に存在しないと述べる前提（初回の実行についての前提）。この前提に
  依る証明は、テーブルがまだ無い状態からの実行だけについての証明である。 -/
  | initialState
  /-- 意味: 対象テーブルの更新前の状態の内容について述べる前提（対象テーブルを内容を読むテーブルに
  宣言し、存在しないとは述べていない）。保存についての証明（更新前の状態が性質を満たすなら、更新
  後も満たす）は、この種類の前提に依る。その前提が実際の更新前の状態で成り立つことは、この証明
  からは出てこない。 -/
  | preState
  /-- 意味: 対象テーブルの更新前の状態を宣言していない前提。通常の入力テーブル（ソース）や、ほかの
  増分更新のノードの更新前の状態についての前提である。対象テーブルの更新前の状態が何であっても、
  成否は変わらない。 -/
  | otherInputs
  deriving DecidableEq, Repr

/-- 意味: 前提 `d` が、対象テーブル `target` に対して何についての前提かを、宣言から決める。対象を
「存在しない」と宣言していれば「初期状態」、そうでなく対象を内容を読むテーブルに宣言していれば
「更新前の状態」、どちらでもなければ「ほかの入力」。区分は宣言だけから決まり、条件の中身は
読まない: 対象を内容を読むテーブル（`tables`）に宣言し、条件の中で「対象テーブルが存在しない」と
述べる前提は、「初期状態」ではなく「更新前の状態」に区分される。

例: `absent` に `sales_daily` を持つ前提は、対象 `sales_daily` に対して「初期状態」。 -/
def Premise.about (d : Premise) (target : String) : AssumptionAbout :=
  if target ∈ d.absent then .initialState
  else if target ∈ d.tables then .preState
  else .otherInputs

/-- 題名: 前提の、対象テーブルに対する区分（初期状態・更新前の状態・ほかの入力）は、宣言から次のとおり決まる

**前提の区分は、宣言と次のとおり対応する。** 「初期状態」は対象を存在しないと宣言している
とき、「更新前の状態」は対象を内容を読むテーブルに宣言し、存在しないとは宣言していないとき、
「ほかの入力」は対象を宣言していないとき、かつそれぞれそのときに限る。

変数:
* `d` — 前提の定義。例: `sales_daily` を内容を読むテーブルに宣言した前提
* `target` — 対象テーブルの名前。例: `sales_daily` -/
theorem Premise.about_iff (d : Premise) (target : String) :
    (d.about target = .initialState ↔ target ∈ d.absent) ∧
    (d.about target = .preState ↔ target ∈ d.tables ∧ target ∉ d.absent) ∧
    (d.about target = .otherInputs ↔ target ∉ d.declared) := by
  unfold Premise.about Premise.declared
  by_cases ha : target ∈ d.absent <;> by_cases ht : target ∈ d.tables <;> simp [ha, ht]

/-- 題名: 「初期状態」の前提が成り立つ入力では、対象テーブルは存在しない

**「初期状態」の前提が成り立つ入力では、対象テーブルは存在しない。** 条件の中身に依らず、
宣言から成り立つ。したがって、この前提を使う証明が述べるのは、対象テーブルがまだ無い状態からの
実行についてだけである。

変数:
* `d` — 前提の定義。例: `sales_daily` を存在しないと宣言した前提
* `target` — 対象テーブルの名前。例: `sales_daily`
* `db` — その前提が成り立つ入力データベース。例: `sales_daily` が無い入力 -/
theorem Premise.initialState_absent (d : Premise) (target : String) (w : RunWorld) (db : Database)
    (h : d.about target = .initialState) (hh : d.holds w db) : db target = none :=
  hh.1 target ((d.about_iff target).1.1 h)

/-- 題名: 「ほかの入力」の前提の成否は、対象テーブルの更新前の状態をどう差し替えても変わらない

**「ほかの入力」の前提の成否は、対象テーブルの更新前の状態に依らない。** 入力データベースの
対象テーブルの更新前の状態を、どの状態（テーブルが無い場合を含む）に差し替えても、前提は差し替える
前に成り立つとき、かつそのときに限り、成り立つ。

変数:
* `d` — 前提の定義。例: `orders` だけを宣言した前提
* `target` — 対象テーブルの名前。例: `sales_daily`
* `db` — 入力データベース。例: `orders` に 3 行、`sales_daily` に 2 行
* `pre` — 差し替える更新前の状態。例: テーブルが無い -/
theorem Premise.otherInputs_any_prestate (d : Premise) (target : String)
    (h : d.about target = .otherInputs) (w : RunWorld) (db : Database) (pre : PreState) :
    d.holds w (withPre db target pre) ↔ d.holds w db := by
  have hn := (d.about_iff target).2.2.1 h
  refine d.holds_congr w _ _ fun n hd => ?_
  have : n ≠ target := fun he => hn (he ▸ hd)
  simp [withPre, this]

/-- 題名: 「更新前の状態」の前提がテーブルのどの状態で成り立つかは、宣言からは決まらない（同じ宣言で正反対の 2 つの前提がある）

**「更新前の状態」の前提が、テーブルのどの状態で成り立つかは、宣言からは決まらない。**
同じ宣言（対象テーブルを内容を読むテーブルに宣言し、存在しないとは宣言していない）を持つ二つの
前提で、一方は対象テーブルが無い入力でだけ成り立ち、もう一方は対象テーブルがある入力でだけ
成り立つものがある。したがって、「更新前の状態」の前提に依る証明が、テーブルがまだ無い状態からの
実行に及ぶか、テーブルが既にある実行のどれに及ぶかを、宣言だけから述べることはできない。条件の
中身を読まない報告は、これを「確定していない」とする。

変数:
* `target` — 対象テーブルの名前。例: `sales_daily`
* `d₁` — 対象テーブルが無い入力でだけ成り立つ「更新前の状態」の前提。例: 条件が「`sales_daily` は存在しない」
* `d₂` — 対象テーブルがある入力でだけ成り立つ「更新前の状態」の前提。例: 条件が「`sales_daily` は存在する」
* `db` — 入力データベース。例: `sales_daily` に 2 行ある入力 -/
theorem Premise.preState_scope_undetermined (target : String) :
    ∃ d₁ d₂ : Premise, d₁.about target = .preState ∧ d₂.about target = .preState ∧
      d₁.tables = d₂.tables ∧ d₁.absent = d₂.absent ∧
      (∀ w db, d₁.holds w db ↔ db target = none) ∧ (∀ w db, d₂.holds w db ↔ db target ≠ none) := by
  refine ⟨⟨.author, [target], [], fun _ db => db target = none⟩, ⟨.author, [target], [], fun _ db => db target ≠ none⟩,
    ?_, ?_, rfl, rfl, fun w db => ?_, fun w db => ?_⟩
  · simp [Premise.about]
  · simp [Premise.about]
  · simp [Premise.holds, restrictTo]
  · simp [Premise.holds, restrictTo]

/-- 意味: 明示された要件ライブラリ。要件の文と前提の定義を、識別子から引く表の組。

例: 識別子 d1 から「売上金額は負にならない」という要件の文の定義を引く表。 -/
structure ReqLib where
  /-- 意味: 要件の文の識別子から、その定義（対象テーブル、列、条件）を引く表。定義されていない識別子には結果が無い。 -/
  req : Digest → Option ReqDef
  /-- 意味: 前提（名前と識別子）から、その定義を引く表。 -/
  assume : (String × Digest) → Option Premise

/-- Trusted elaboration: what the identifications of the verification model mean. The meaning of an
implementation is given in every world of a run.

意味: 識別値が何を意味するかを定める、信頼される翻訳。実装の版の意味は、実行の世界（ノードごとの日付と、外部の処理の
答え）ごとに与える。 -/
structure Elab where
  /-- 意味: 実装の版が対象テーブルについて表す意味。実行の世界ごとの、入力のデータベースと許される結果の関係。解決できない
  版には無い。 -/
  sem : RunWorld → VersionIdentity → String → Option (Semantics Database Table)
  /-- 意味: ノードのコンパイル済みの定義の識別子から、その定義への対応。型付けと依存の検査に使う。 -/
  resolve : Digest → Option (NodeProgram Statement)
  /-- 意味: 明示された要件ライブラリ。要件の文と前提の定義を識別子から引く。 -/
  lib : ReqLib

/-- 意味: 前提の集合 `as` のどれもがライブラリに定義を持ち、世界 `w` と入力 `db` で成り立つこと。

例: 前提が「注文 ID は重複しない」だけなら、注文 ID に重複の無い入力と、任意の世界。 -/
def asDenote (E : Elab) (as : AssumptionSet) (w : RunWorld) (db : Database) : Prop :=
  ∀ a ∈ as, ∃ d, E.lib.assume a = some d ∧ d.holds w db

/-- 意味: 前提の集合が充足可能であること。すべての前提を同時に満たす世界と入力が、少なくとも 1 組在る。矛盾した前提による
中身の無い証明を退けるために使う。 -/
def satDenote (E : Elab) (as : AssumptionSet) : Prop := ∃ w db, asDenote E as w db

/-- 意味: 実装の版 `v` が対象 `target` について、世界 `w` で表す意味。 -/
def versionSem (E : Elab) (w : RunWorld) (v : VersionIdentity) (target : String) : Option (Semantics Database Table) :=
  E.sem w v target

/-- **The meaning of a closure of tables, node by node**: every node by its declared update
(`Pipeline.nodeSem`), in dependency order. `s w n` is the meaning of a query at the node `n` in the
world `w`. The product gives a closure of tables and views its meaning by
`GoogleSql.Core.Closure.run`; this is the form in which the theorems about an existing table are stated.

意味: 実装の版の意味が、閉包のノードの定義をその更新のとおりに、依存の順に実行したものであること。`s` は、世界とノードごとの、
クエリの意味。 -/
def Elab.NodeByNode (E : Elab) (s : RunWorld → String → Statement → Semantics Database Table) : Prop :=
  ∀ w v target, E.sem w v target =
    (pipelineNodes E.resolve v.closure).map fun ns => dagSem (fun n => nodeSem (s w n) n) ns target

/-- 意味: 生成された証明目標 `g` が何を主張するかを、目標の項目だけから決める固定の雛形。文の定義がライブラリに在り、対象が
一致し、どの世界でも版の意味が得られることを含む。種類が事後条件なら「どの世界でも、前提を満たす入力に対して実装が成功した
とき、その結果は要件の条件を満たす」。成功の保証なら「どの世界でも、前提を満たす入力に対して、実装は必ず成功する」。

例: 対象 `sales_daily`、文「売上金額は負にならない」、種類が事後条件の目標は、「前提を満たすどの実行でも、できあがった
`sales_daily` に負の売上金額は無い」を主張する。 -/
def Goal.denote (E : Elab) (g : Goal) : Prop :=
  ∃ rd, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧ ∀ w, ∃ sem, versionSem E w g.impl g.target = some sem ∧
    match g.kind with
    | .post => PartialCorrect sem ⟨asDenote E g.assumptions w, rd.post, false⟩
    | .success => TotalSuccess sem ⟨asDenote E g.assumptions w, rd.post, true⟩

/-- 題名: 各前提が宣言したテーブルの状態が同じ二つの入力では、前提の集合は一方で満たされるとき、かつそのときに限り他方でも満たされる

**前提の集合が満たされるかどうかは、それらの前提が宣言したテーブルの内容だけで決まる。** 二つの入力データベースで、集合のどの前提についても、その前提が宣言したテーブルの状態が同じなら、前提の集合は一方で満たされるとき、かつそのときに限り、他方でも満たされる。証明目標が入力に課す条件（`Goal.denote` の中の前提の部分）は、この形の条件である。

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を「`customer_id` は NULL でない」に対応づける翻訳
* `as` — 前提の集合。例: 前提 A1 と A2
* `db` — 一方の入力データベース。例: `orders` に 3 行、`customers` に 2 行
* `db'` — もう一方の入力データベース。例: `orders` は同じ 3 行、`customers` は 0 行
* `a` — 集合の中の前提。例: A1
* `d` — その前提の定義。例: 対象が `orders` の定義
* `n` — その前提が宣言したテーブルの名前。例: `orders` -/
theorem asDenote_congr (E : Elab) (as : AssumptionSet) (w : RunWorld) (db db' : Database)
    (h : ∀ a ∈ as, ∀ d, E.lib.assume a = some d → ∀ n ∈ d.declared, db n = db' n) :
    asDenote E as w db ↔ asDenote E as w db' := by
  constructor
  · intro hd a ha
    obtain ⟨d, hdef, hh⟩ := hd a ha
    exact ⟨d, hdef, (d.holds_congr w db db' (h a ha d hdef)).1 hh⟩
  · intro hd a ha
    obtain ⟨d, hdef, hh⟩ := hd a ha
    exact ⟨d, hdef, (d.holds_congr w db db' (h a ha d hdef)).2 hh⟩

/-- 題名: 「初期状態」の前提を含む前提の集合が満たされる入力では、対象テーブルは存在しない

**「初期状態」の前提を含む前提の集合が満たされる入力では、対象テーブルは存在しない。** その
集合を仮定に持つ証明目標は、対象テーブルがまだ無い状態からの実行だけについて述べる。

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `as` — 前提の集合。例: 前提 A1 と、初期状態の前提 A0
* `target` — 対象テーブルの名前。例: `sales_daily`
* `a` — 集合の中の「初期状態」の前提。例: A0
* `d` — その前提の定義。例: `sales_daily` を存在しないと宣言した定義
* `db` — 前提の集合を満たす入力データベース。例: `sales_daily` が無い入力 -/
theorem asDenote_initialState (E : Elab) (as : AssumptionSet) (target : String)
    (a : String × Digest) (ha : a ∈ as) (d : Premise) (hd : E.lib.assume a = some d)
    (habout : d.about target = .initialState) (w : RunWorld) (db : Database) (h : asDenote E as w db) :
    db target = none := by
  obtain ⟨d', hd', hh⟩ := h a ha
  rw [hd] at hd'
  cases hd'
  exact d.initialState_absent target w db habout hh

/-- 題名: どの前提も「ほかの入力」についてなら、前提の集合が満たされるかは、対象テーブルの更新前の状態を差し替えても変わらない

**対象テーブルの更新前の状態についての前提を含まない前提の集合は、どの更新前の状態でも同じ
ように満たされる。** 集合のどの前提も「ほかの入力」についての前提なら、入力データベースの対象
テーブルの更新前の状態をどう差し替えても、前提の集合が満たされるかどうかは変わらない。したがって、
その集合を仮定に持つ証明目標は、対象テーブルのどの更新前の状態（テーブルが無い場合を含む）に
ついても述べている。

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `as` — 前提の集合。例: `orders` についての前提 A1 だけ
* `target` — 対象テーブルの名前。例: `sales_daily`
* `a` — 集合の中の前提。例: A1
* `d` — その前提の定義。例: `orders` だけを宣言した定義
* `db` — 入力データベース。例: `orders` に 3 行、`sales_daily` に 2 行
* `pre` — 差し替える更新前の状態。例: テーブルが無い -/
theorem asDenote_any_prestate (E : Elab) (as : AssumptionSet) (target : String)
    (h : ∀ a ∈ as, ∀ d, E.lib.assume a = some d → d.about target = .otherInputs)
    (w : RunWorld) (db : Database) (pre : PreState) :
    asDenote E as w (withPre db target pre) ↔ asDenote E as w db := by
  refine asDenote_congr E as w _ _ fun a ha d hd n hn => ?_
  have hnot := (d.about_iff target).2.2.1 (h a ha d hd)
  have : n ≠ target := fun he => hnot (he ▸ hn)
  simp [withPre, this]

theorem asDenote_mono {E : Elab} {a b : AssumptionSet} (h : ∀ x ∈ a, x ∈ b) {w : RunWorld} {db : Database}
    (hb : asDenote E b w db) : asDenote E a w db := fun x hx => hb x (h x hx)

/-- 題名: 成り立つ証明目標の前提を、それを含む前提の集合に広げても、目標は成り立つ

More assumptions keep a goal true (the template is antitone in admissibility). -/
theorem denote_weaken (E : Elab) (g : Goal) (b : AssumptionSet) (h : ∀ x ∈ g.assumptions, x ∈ b)
    (hg : Goal.denote E g) : Goal.denote E { g with assumptions := b } := by
  obtain ⟨rd, h1, h2, h3⟩ := hg
  refine ⟨rd, h1, h2, fun w => ?_⟩
  obtain ⟨sem, h4, h5⟩ := h3 w
  refine ⟨sem, h4, ?_⟩
  cases hk : g.kind with
  | post => rw [hk] at h5; exact fun i s ha hr => h5 i s (asDenote_mono h ha) hr
  | success => rw [hk] at h5; exact fun i ha => h5 i (asDenote_mono h ha)

/-! ## Repeated runs: an initial-state goal and a preservation goal together

One proof goal speaks about one run. The theorem below says when two goals of the same
implementation version and target — one about the runs from the absent table, one about
the runs on an existing table that satisfies a property `Q` — give `Q` after every run of
a sequence (`Pipeline.Runs`). It also says exactly what else is needed, and none of that
is checked by a verification:

* how the assumptions of the two goals relate to `Q` and to the assumptions `others` that
  are required of every run (`hinitial`, `hpreserve`);
* that the statements of the two goals give `Q` (`hpostI`, `hpostP`);
* that `others` holds at every run — a hypothesis inside `Runs`, to be confirmed outside.

A verification establishes the two goals (and reports the assumptions they use); whether
the four relations hold is a matter of the Lean definitions of the assumptions and
statements, to be proved or judged by the author and the reviewer. The report therefore
never says that a property holds after every run. -/

/-- 題名: 同じ対象テーブルと実装の版についての事後条件の、初期状態の証明目標と保存の証明目標が成り立ち、それぞれの前提が共通の前提から（初期状態のほうはテーブルが無いときに、保存のほうは更新前の表が性質を満たすときに）導かれ、それぞれの結論が性質を導くなら、テーブルが無い状態から始めて共通の前提を満たす入力で何回成功した実行の後でも、その性質が成り立つ

**初期状態についての証明目標と、保存についての証明目標の両方が成り立てば、テーブルが無い
状態から始まるどの成功した実行の列の後でも、対象テーブルは性質 `Q` を満たす。** 同じ実装の版と
同じ対象テーブルについての、事後条件の証明目標 `gI`（初期状態）と `gP`（保存）が成り立つとする。
加えて、次の関係が成り立つとする。

* (`hinitial`) 対象テーブルが無く、毎回の実行に求める前提 `others` を満たす入力は、`gI` の前提を
  すべて満たす（`gI` は、テーブルが無いことと `others` のほかには何も仮定していない）。
* (`hpreserve`) 対象テーブルがあってその内容が `Q` を満たし、`others` を満たす入力は、`gP` の
  前提をすべて満たす（`gP` は、更新前のテーブルが `Q` を満たすことと `others` のほかには何も仮定
  していない）。
* (`hpostI`、`hpostP`) `gI` と `gP` の要件の条件は、それぞれの前提を満たす入力のもとで、結果の
  テーブルが `Q` を満たすことを含む。

このとき、テーブルが無い状態から始まり、各回の更新前の状態が直前の実行の結果で、各回の世界と入力が `others` を
満たす、成功した実行の列（`Pipeline.Runs`）の後にテーブルがあれば、それは `Q` を満たす。実行の世界（日付と外部の処理の
答え）は、回ごとに違ってよい。各回の実行は、コードが許す実行のどれでもよい（初回の作成、増分
実行、許されていれば全件更新）: 証明目標がそのすべてについて述べているからである。対象テーブル
以外の入力（ソースのテーブル、上流のノードのテーブルの更新前の状態）は、回ごとに違ってよい。

仮定に置いた四つの関係は、検証では確かめない: 前提と要件の文の Lean の定義についての事柄で
あり、書く人が証明するか、レビューで判断する。各回の入力が `others` を満たすことも、仮定で
あって証明されない（外部で確かめる）。述べているのは形式モデルの上の成功した実行の列について
であり、実在のテーブルの実行の履歴についてではない。失敗した実行の後のテーブルの状態を形式
モデルは与えないので、実在のテーブルに当てはまるのは、各回の更新前の状態が直前の成功した実行の
結果であるときに限る。

変数:
* `E` — 信頼される翻訳。例: 要件の文と前提の識別子を条件に対応づける翻訳
* `gI` — 初期状態についての証明目標。例: 前提「`sales_daily` は存在しない」と A1 のもとで「注文 ID は重複しない」
* `gP` — 保存についての証明目標。例: 前提「更新前の `sales_daily` の注文 ID は重複しない」と A1 のもとで「注文 ID は重複しない」
* `others` — 毎回の実行に求める前提の集合。例: `raw.orders` についての前提 A1
* `Q` — 対象テーブルの性質。例: 注文 ID が重複しない
* `db` — 入力のデータベース。例: `raw.orders` に 3 行、`sales_daily` が無い入力
* `pre` — 対象テーブルの更新前の内容。例: 注文 2 行
* `rd` — 証明目標の文の定義。例: `sales_daily` の「注文 ID は重複しない」の定義
* `t` — 実行後の対象テーブルの内容。例: 注文 3 行
* `w` — ある回の実行の世界。例: 2 日目の日付
* `sem` — その世界での、実装の版の意味。例: 依存閉包の定義が定める入力と結果の関係
* `dbs` — 各回の実行の入力の列。例: 1 日目と 2 日目の入力
* `s'` — 最後の実行の後の状態。例: 2 日目の実行の後の `sales_daily`
* `t#2` — 最後の実行の後のテーブルの内容。例: 注文 5 行 -/
theorem goals_invariant_after_runs (E : Elab) (gI gP : Goal) (others : AssumptionSet)
    (Q : Table → Prop) (hkI : gI.kind = .post) (hkP : gP.kind = .post)
    (htarget : gP.target = gI.target) (himpl : gP.impl = gI.impl)
    (hI : Goal.denote E gI) (hP : Goal.denote E gP)
    (hinitial : ∀ w db, db gI.target = none → asDenote E others w db → asDenote E gI.assumptions w db)
    (hpreserve : ∀ w db pre, db gI.target = some pre → Q pre → asDenote E others w db → asDenote E gP.assumptions w db)
    (hpostI : ∀ rd, E.lib.req gI.statement = some rd →
      ∀ w db t, asDenote E gI.assumptions w db → rd.post db t → Q t)
    (hpostP : ∀ rd, E.lib.req gP.statement = some rd →
      ∀ w db t, asDenote E gP.assumptions w db → rd.post db t → Q t) :
    ∀ dbs s', Runs (fun db o => ∃ w sem, asDenote E others w db ∧ versionSem E w gI.impl gI.target = some sem ∧ sem db o)
      gI.target (fun _ => True) none dbs s' → ∀ t, s' = some t → Q t := by
  obtain ⟨rdI, hrI, -, hpcI⟩ := hI
  obtain ⟨rdP, hrP, -, hpcP⟩ := hP
  simp only [hkI] at hpcI
  simp only [hkP, htarget, himpl] at hpcP
  refine invariant_after_runs _ gI.target (fun _ => True) Q ?_ ?_
  · rintro db t ⟨-, hn⟩ ⟨w, sem, ha, hs, hrun⟩
    obtain ⟨sem', hs', h⟩ := hpcI w
    rw [hs] at hs'; cases hs'
    exact hpostI rdI hrI w db t (hinitial w db hn ha) (h db t (hinitial w db hn ha) hrun)
  · rintro db t ⟨-, pre, hn, hq⟩ ⟨w, sem, ha, hs, hrun⟩
    obtain ⟨sem', hs', h⟩ := hpcP w
    rw [hs] at hs'; cases hs'
    exact hpostP rdP hrP w db t (hpreserve w db pre hn hq ha) (h db t (hpreserve w db pre hn hq ha) hrun)

end Flowtract
