import Flowtract.Pipeline

/-!
# Flowtract.Obligation — shared data model and the meaning of generated goals

## Shared data model and interface
Stated requirement Lean and the Lean obtained from SQL speak about the **same**
mathematical objects:
* input: `GoogleSql.Database` — named bags of rows of nullable values (`GoogleSql.Value`): the
  ordinary input tables and, under the name of a pipeline node, the state of that node's
  table before the run (absent, or present with its rows; `Pipeline.PreState`);
* output: `GoogleSql.Table` — the bag of rows of the target table after the run (its final
  state);
* requirement library `ReqLib` (the elaborated, stated Lean files; external obligation:
  digest ↔ elaborated definition):
  - `req st`: target table, its columns with their names and types, postcondition `Database → Table → Prop`;
  - `assume a`: the tables the assumption declares and its predicate, which is given the
    input database restricted to the declared tables (`AssumptionDef.holds`).
* pipeline side: `versionSem` = composed semantics (`Pipeline.dagSem`) of the closure of
  a `VersionIdentity`, resolved by the trusted resolver, each node with its declared
  update (`Pipeline.nodeSem`).

## Denotation of a generated goal
`Goal.denote` is a **fixed template** indexed only by the goal's fields:
* `post`        → `PartialCorrect (versionSem impl target) ⟨⋀ assumptions, req.post⟩`;
* `success`     → `TotalSuccess (versionSem impl target) ⟨⋀ assumptions, _⟩`.
There are no free `post` / `requireSuccess` parameters: both come from the stated
statement and the obligation kind.
-/

namespace Flowtract

open Flowtract.GoogleSql Flowtract.Pipeline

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
def ReqDef.schema (rd : ReqDef) : Schema := rd.columns.map (·.type)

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

/-- 題名: 前提が宣言したテーブルの状態が同じ二つの入力では、前提は一方で成り立つとき、かつそのときに限り他方でも成り立つ

**前提の成否は、その前提が宣言したテーブルの内容だけで決まる。** 二つの入力データベースで、前提が宣言したテーブル（内容を読むテーブルと、存在しないと述べるテーブル）の状態がどれも同じなら、ほかのテーブルの内容がどう違っていても、前提は一方で成り立つとき、かつそのときに限り、他方でも成り立つ。モデルで定義できるどの前提についても成り立ち、前提を書く人の宣言や確認には依らない: 条件に渡されるのが、宣言したテーブルだけを残した見え方だからである。

変数:
* `d` — 前提の定義。例: 対象が `orders` の「`customer_id` は NULL でない」
* `db` — 一方の入力データベース。例: `orders` に 3 行、`customers` に 2 行
* `db'` — もう一方の入力データベース。例: `orders` は同じ 3 行、`customers` は 0 行
* `n` — 前提が宣言したテーブルの名前。例: `orders` -/
theorem AssumptionDef.holds_congr (d : AssumptionDef) (db db' : Database)
    (h : ∀ n ∈ d.declared, db n = db' n) : d.holds db ↔ d.holds db' := by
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
  unfold AssumptionDef.holds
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
def AssumptionDef.about (d : AssumptionDef) (target : String) : AssumptionAbout :=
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
theorem AssumptionDef.about_iff (d : AssumptionDef) (target : String) :
    (d.about target = .initialState ↔ target ∈ d.absent) ∧
    (d.about target = .preState ↔ target ∈ d.tables ∧ target ∉ d.absent) ∧
    (d.about target = .otherInputs ↔ target ∉ d.declared) := by
  unfold AssumptionDef.about AssumptionDef.declared
  by_cases ha : target ∈ d.absent <;> by_cases ht : target ∈ d.tables <;> simp [ha, ht]

/-- 題名: 「初期状態」の前提が成り立つ入力では、対象テーブルは存在しない

**「初期状態」の前提が成り立つ入力では、対象テーブルは存在しない。** 条件の中身に依らず、
宣言から成り立つ。したがって、この前提を使う証明が述べるのは、対象テーブルがまだ無い状態からの
実行についてだけである。

変数:
* `d` — 前提の定義。例: `sales_daily` を存在しないと宣言した前提
* `target` — 対象テーブルの名前。例: `sales_daily`
* `db` — その前提が成り立つ入力データベース。例: `sales_daily` が無い入力 -/
theorem AssumptionDef.initialState_absent (d : AssumptionDef) (target : String) (db : Database)
    (h : d.about target = .initialState) (hh : d.holds db) : db target = none :=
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
theorem AssumptionDef.otherInputs_any_prestate (d : AssumptionDef) (target : String)
    (h : d.about target = .otherInputs) (db : Database) (pre : PreState) :
    d.holds (withPre db target pre) ↔ d.holds db := by
  have hn := (d.about_iff target).2.2.1 h
  refine d.holds_congr _ _ fun n hd => ?_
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
theorem AssumptionDef.preState_scope_undetermined (target : String) :
    ∃ d₁ d₂ : AssumptionDef, d₁.about target = .preState ∧ d₂.about target = .preState ∧
      d₁.tables = d₂.tables ∧ d₁.absent = d₂.absent ∧
      (∀ db, d₁.holds db ↔ db target = none) ∧ (∀ db, d₂.holds db ↔ db target ≠ none) := by
  refine ⟨⟨[target], [], fun db => db target = none⟩, ⟨[target], [], fun db => db target ≠ none⟩,
    ?_, ?_, rfl, rfl, fun db => ?_, fun db => ?_⟩
  · simp [AssumptionDef.about]
  · simp [AssumptionDef.about]
  · simp [AssumptionDef.holds, restrictTo]
  · simp [AssumptionDef.holds, restrictTo]

/-- 意味: 明示された要件ライブラリ。要件の文と前提の定義を、識別子から引く表の組。

例: 識別子 d1 から「売上金額は負にならない」という要件の文の定義を引く表。 -/
structure ReqLib where
  /-- 意味: 要件の文の識別子から、その定義（対象テーブル、列、条件）を引く表。定義されていない識別子には結果が無い。 -/
  req : Digest → Option ReqDef
  /-- 意味: 前提（名前と識別子）から、その定義を引く表。 -/
  assume : (String × Digest) → Option AssumptionDef

/-- Trusted elaboration: SQL resolution, the function registry with the execution context
(the meaning of every function call), and the stated library. The registry comes with a
proof of its consistency: an elaboration cannot be built on an inconsistent registry. -/
structure Elab where
  /-- 意味: SQL の意味を決める環境。関数の登録簿と実行文脈を持ち、関数呼出しの意味を定める。 -/
  env : Env
  consistent : env.reg.Consistent
  /-- 意味: ノードのコンパイル済みの定義の識別子から、その定義（作成のクエリと、増分更新のノードなら増分クエリ・更新方式・全件更新を許すかどうかの宣言）への、信頼される対応。解決できない識別子には結果が無い。 -/
  resolve : Digest → Option (NodeProgram Query)
  /-- 意味: 明示された要件ライブラリ。要件の文と前提の定義を識別子から引く。 -/
  lib : ReqLib

/-- 意味: 入力データベース db が前提の集合 as をすべて満たす、という条件。どの前提もライブラリに定義があり、その前提が db で成り立つこと（`AssumptionDef.holds`: 前提の条件は、その前提が宣言したテーブルだけを見る）。入力データベースは、通常の入力テーブルと、ノードのテーブルの更新前の状態を含むので、更新前の状態についての前提（例: 「更新前の `sales_daily` の注文IDは重複しない」）も、ほかの前提と同じ明示された前提である。

例: 前提が「注文IDは重複しない」だけなら、注文IDに重複の無いデータベースがこの条件を満たす。 -/
def asDenote (E : Elab) (as : AssumptionSet) (db : Database) : Prop :=
  ∀ a ∈ as, ∃ d, E.lib.assume a = some d ∧ d.holds db

/-- 意味: 前提の集合 as が充足可能である、という条件。すべての前提を同時に満たす入力データベースが少なくとも 1 つ在ること。矛盾した前提による中身の無い証明を退けるために使う。

例: 「金額はすべて正」と「金額はすべて負」を、空でないテーブルについて同時に前提にすると成り立たない。 -/
def satDenote (E : Elab) (as : AssumptionSet) : Prop := ∃ db, asDenote E as db

/-- 意味: 実装の版 v が対象テーブル target について表す意味（入力データベースと、対象テーブルについての実行結果の関係）。依存閉包の全ノードの定義を解決し、ノードごとの意味（全件置換、または増分更新のノードについてコードが許す実行のすべて: 初回の作成、増分実行、許されていれば全件更新）を合成して得る。上流の増分更新のノードについても同じである。入力データベースは更新前の状態を含み、結果は対象テーブルの更新後の最終状態である。ある実行が全件更新かどうかは入力に無い。解決できなければ結果は無い。

例: 閉包が `stg_orders` と `sales_daily` の 2 ノードなら、2 つのノードを依存の順に実行したときの `sales_daily` の結果。 -/
def versionSem (E : Elab) (v : VersionIdentity) (target : String) :
    Option (Semantics Database Table) :=
  (pipelineNodes E.resolve v.closure).map fun ns => dagSem (nodeSem (srcSem E.env)) ns target

/-- 意味: 生成された証明目標 g が何を主張するかを、目標の項目だけから決める固定の雛形。種類が事後条件なら「前提を満たす入力（更新前の状態を含む）に対して実装が成功したとき、その結果（更新後の最終状態）は要件の条件を満たす」。成功の保証なら「前提を満たす入力に対して、実装は必ず成功する」。どの場合も、文の定義がライブラリに在り、対象テーブルが一致し、版の意味が得られることを含む。

例: 実装の版 v12、対象 `sales_daily`、文「売上金額は負にならない」、種類が事後条件の目標は、「前提を満たすどの入力でも、v12 が作る `sales_daily` に負の売上金額は無い」を主張する。 -/
def Goal.denote (E : Elab) (g : Goal) : Prop :=
  match g.kind with
  | .post => ∃ rd sem, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧
      versionSem E g.impl g.target = some sem ∧
      PartialCorrect sem ⟨asDenote E g.assumptions, rd.post, false⟩
  | .success => ∃ rd sem, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧
      versionSem E g.impl g.target = some sem ∧
      TotalSuccess sem ⟨asDenote E g.assumptions, rd.post, true⟩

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
theorem asDenote_congr (E : Elab) (as : AssumptionSet) (db db' : Database)
    (h : ∀ a ∈ as, ∀ d, E.lib.assume a = some d → ∀ n ∈ d.declared, db n = db' n) :
    asDenote E as db ↔ asDenote E as db' := by
  constructor
  · intro hd a ha
    obtain ⟨d, hdef, hh⟩ := hd a ha
    exact ⟨d, hdef, (d.holds_congr db db' (h a ha d hdef)).1 hh⟩
  · intro hd a ha
    obtain ⟨d, hdef, hh⟩ := hd a ha
    exact ⟨d, hdef, (d.holds_congr db db' (h a ha d hdef)).2 hh⟩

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
    (a : String × Digest) (ha : a ∈ as) (d : AssumptionDef) (hd : E.lib.assume a = some d)
    (habout : d.about target = .initialState) (db : Database) (h : asDenote E as db) :
    db target = none := by
  obtain ⟨d', hd', hh⟩ := h a ha
  rw [hd] at hd'
  cases hd'
  exact d.initialState_absent target db habout hh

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
    (db : Database) (pre : PreState) :
    asDenote E as (withPre db target pre) ↔ asDenote E as db := by
  refine asDenote_congr E as _ _ fun a ha d hd n hn => ?_
  have hnot := (d.about_iff target).2.2.1 (h a ha d hd)
  have : n ≠ target := fun he => hnot (he ▸ hn)
  simp [withPre, this]

theorem asDenote_mono {E : Elab} {a b : AssumptionSet} (h : ∀ x ∈ a, x ∈ b) {db : Database}
    (hb : asDenote E b db) : asDenote E a db := fun x hx => hb x (h x hx)

/-- 題名: 成り立つ証明目標の前提を、それを含む前提の集合に広げても、目標は成り立つ

More assumptions keep a goal true (the template is antitone in admissibility). -/
theorem denote_weaken (E : Elab) (g : Goal) (b : AssumptionSet) (h : ∀ x ∈ g.assumptions, x ∈ b)
    (hg : g.denote E) : ({ g with assumptions := b } : Goal).denote E := by
  unfold Goal.denote at hg ⊢
  cases hk : g.kind with
  | post =>
    rw [hk] at hg
    obtain ⟨rd, sem, h1, h2, h3, hpc⟩ := hg
    exact ⟨rd, sem, h1, h2, h3, fun i s ha hr => hpc i s (asDenote_mono h ha) hr⟩
  | success =>
    rw [hk] at hg
    obtain ⟨rd, sem, h1, h2, h3, hts⟩ := hg
    exact ⟨rd, sem, h1, h2, h3, fun i ha => hts i (asDenote_mono h ha)⟩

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

このとき、実装の版の意味が得られ、テーブルが無い状態から始まり、各回の更新前の状態が直前の
実行の結果で、各回の入力が `others` を満たす、成功した実行の列（`Pipeline.Runs`）の後にテーブルが
あれば、それは `Q` を満たす。各回の実行は、コードが許す実行のどれでもよい（初回の作成、増分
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
* `sem` — 実装の版の、対象テーブルについての意味。例: 依存閉包の定義が定める入力と結果の関係
* `dbs` — 各回の実行の入力の列。例: 1 日目と 2 日目の入力
* `s'` — 最後の実行の後の状態。例: 2 日目の実行の後の `sales_daily`
* `t#2` — 最後の実行の後のテーブルの内容。例: 注文 5 行 -/
theorem goals_invariant_after_runs (E : Elab) (gI gP : Goal) (others : AssumptionSet)
    (Q : Table → Prop) (hkI : gI.kind = .post) (hkP : gP.kind = .post)
    (htarget : gP.target = gI.target) (himpl : gP.impl = gI.impl)
    (hI : gI.denote E) (hP : gP.denote E)
    (hinitial : ∀ db, db gI.target = none → asDenote E others db →
      asDenote E gI.assumptions db)
    (hpreserve : ∀ db pre, db gI.target = some pre → Q pre → asDenote E others db →
      asDenote E gP.assumptions db)
    (hpostI : ∀ rd, E.lib.req gI.statement = some rd →
      ∀ db t, asDenote E gI.assumptions db → rd.post db t → Q t)
    (hpostP : ∀ rd, E.lib.req gP.statement = some rd →
      ∀ db t, asDenote E gP.assumptions db → rd.post db t → Q t) :
    ∃ sem, versionSem E gI.impl gI.target = some sem ∧
      ∀ dbs s', Runs sem gI.target (asDenote E others) none dbs s' → ∀ t, s' = some t → Q t := by
  unfold Goal.denote at hI hP
  rw [hkI] at hI
  rw [hkP, htarget, himpl] at hP
  obtain ⟨rdI, sem, hrI, _, hsem, hpcI⟩ := hI
  obtain ⟨rdP, sem', hrP, _, hsem', hpcP⟩ := hP
  rw [hsem] at hsem'
  cases hsem'
  refine ⟨sem, hsem, invariant_after_runs sem gI.target (asDenote E others) Q ?_ ?_⟩
  · rintro db t ⟨ha, hn⟩ hrun
    exact hpostI rdI hrI db t (hinitial db hn ha) (hpcI db t (hinitial db hn ha) hrun)
  · rintro db t ⟨ha, pre, hn, hq⟩ hrun
    exact hpostP rdP hrP db t (hpreserve db pre hn hq ha)
      (hpcP db t (hpreserve db pre hn hq ha) hrun)

end Flowtract
