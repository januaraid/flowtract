import Flowtract.Pipeline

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
-/

namespace Flowtract

open Flowtract.GoogleSql.Core Flowtract.Pipeline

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

/-- **The moment a statement or an assumption may name.** Whoever writes `post` or `pred` may use `RunMoment.now` or `RunMoment.today` in
it; who does not name it writes the same as without it. The goals fill it in: it is the moment at which the statement that makes the final
table begins (for a view: the statement that reads it). `RunMoment.nowOf` and `RunMoment.todayOf` say the same of another statement of the run, by its
name: a table upstream can depend on the moment at which its own statement begins, which is not later than that of the final table and may be earlier.

意味: 要件の文と作成者の前提が名指しできる、実行の時点。最終テーブルを作る文（ビューなら、それを読む文）を始める時点と、ほかの文を始める
時点からなる。文も前提も、使わなければ、時点によらない。

例: 「直近 2 日の注文は、どれも出力に在る」の「直近」の基準。 -/
class RunMoment where
  /-- 意味: 最終テーブルを作る文を始める時点。 -/
  clock : Clock
  /-- 意味: モデルの中での名前から、その文を始める時点。 -/
  begins : String → Clock

/-- 意味: どの文も時点 `c` に始まる実行の、名指しできる時点。 -/
abbrev RunMoment.all (c : Clock) : RunMoment := ⟨c, fun _ => c⟩

/-- 意味: 最終テーブルを作る文を始める時点。1970-01-01 00:00:00 UTC からのマイクロ秒で、TIMESTAMP の値と同じ数え方である。 -/
def RunMoment.now [m : RunMoment] : Int := m.clock.now

/-- 意味: 最終テーブルを作る文を始める時点の、UTC での日付。1970-01-01 からの日数で、DATE の値と同じ数え方である。 -/
def RunMoment.today [m : RunMoment] : Int := m.clock.today

/-- 意味: 文 `n` を始める時点。数え方は `RunMoment.now` と同じである。文の名前は、証明目標のモデルの `clocks` に並ぶ。現在の日付か時刻を求めない
文の時点は、名指しできない（`verify` が断る）。

例: スナップショットの差分を求める文の時点。どの履歴の日時も、これより前である。 -/
def RunMoment.nowOf [m : RunMoment] (n : String) : Int := (m.begins n).now

/-- 意味: 文 `n` を始める時点の、UTC での日付。数え方は `RunMoment.today` と同じである。 -/
def RunMoment.todayOf [m : RunMoment] (n : String) : Int := (m.begins n).today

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
  /-- 意味: 要件が求める条件そのもの。入力データベースと、できあがった対象テーブルの内容について述べる。実行の時点（`RunMoment.now`、
  `RunMoment.today`、`RunMoment.nowOf`）を使ってもよい。

  例: 「対象テーブルのどの行も売上金額が 0 以上である」。 -/
  post : [RunMoment] → Database → Table → Prop

/-- 意味: 要件の文が述べる列の型だけの、順序どおりの並び。 -/
def ReqDef.schema (rd : ReqDef) : Pipeline.Schema := rd.columns.map (·.type)

/-- 意味: 入力データベース `db` のうち、名前の一覧 `ts` にあるテーブルだけを残した見え方。一覧にある名前のテーブルは `db` のまま（テーブルが無いことと、あって 0 行であることの区別も残る）で、一覧に無い名前はどれも「テーブルが無い」になる。前提の条件には、この見え方だけが渡される。

例: `ts` が `raw.orders` だけなら、`raw.orders` は元の内容のまま、`raw.customers` は元の内容が何であっても「無い」と見える。 -/
def restrictTo (db : Database) (ts : List String) : Database :=
  fun n => if n ∈ ts then db n else none

/-- 意味: 明示された前提 1 つの定義。その前提が対象とするテーブルの宣言と、宣言したテーブルについての条件からなる。条件が読めるのは宣言したテーブルだけである（`AssumptionDef.holds`）。

例: 対象が `orders`、条件が「`orders` の `customer_id` 列はどの行でも NULL でない」という前提。増分更新の対象テーブル `sales_daily` を対象に宣言し、「更新前の `sales_daily` の注文 ID は重複しない」と述べる前提。 -/
structure AssumptionDef where
  /-- 意味: この前提が内容を読むテーブルの名前の一覧。通常の入力テーブル（ソース）の名前か、増分更新のノードの名前（そのテーブルの更新前の状態を指す）。条件 `pred` に見えるのは、ここに挙げたテーブルだけである。

  例: `orders`。更新前の状態について述べる前提なら `sales_daily`。テーブルがまだ無い実行では、そのテーブルについての前提は何も求めない。 -/
  tables : List String
  /-- 意味: 前提の内容。宣言したテーブル（`tables`）だけを残した入力データベースが満たしているはずの条件。実行の時点（`RunMoment.now`、
  `RunMoment.today`、`RunMoment.nowOf`）を使ってもよい。その前提は、時点の範囲を狭めることがあるので、報告はそのことを示す。

  例: 「どの注文の日時も、実行の時点より後ではない」。 -/
  pred : [RunMoment] → Database → Prop

/-- **An assumption about a table says nothing where the table is not there.** So an assumption about the content of an incremental
table before the run never takes the run that creates the table out of a proof. That an input table exists is a premise of its
schema, not of an author's assumption.

意味: 前提 `d` が入力データベース `db` で成り立つ、という条件。`d` が内容を読むテーブルがどれも在るなら、それだけを残した見え方（`restrictTo`）が `d` の条件を満たすこと。内容を読むテーブルが 1 つでも無ければ、条件は何も求めない。宣言していないテーブルの内容は、この条件に現れない。

例: 対象が `orders` の前提「`customer_id` は NULL でない」は、`orders` の内容だけで成否が決まる。`sales_daily` の更新前の内容についての前提は、`sales_daily` がまだ無い初回の作成では、何も求めない。 -/
def AssumptionDef.holds [RunMoment] (d : AssumptionDef) (db : Database) : Prop :=
  (∀ n ∈ d.tables, (db n).isSome) → d.pred (restrictTo db d.tables)

/-! ## Every premise of a goal in one form

A goal has premises of six origins: the author's assumptions, the declared schemas of the input
tables, the columns the SQL gives a table that keeps its content between the runs, the contracts of external calls, and what
Flowtract generates about the execution environment: its capacity and the moment of the run. The first three speak about tables, the others about the world of a run
(`GoogleSql.Core.RunWorld`: the day of every node and the answers of external calls). `Premise` is the
common form; only `AssumptionDef` is written by an author. -/

/-- 意味: 前提の出どころ。
* `author` — 要件の作成者が Lean で述べた前提。
* `inputSchema` — 外部入力テーブルの、宣言されたスキーマ。
* `stateSchema` — 内容を持ち越すテーブルが実行の前に在るときの、SQL から決まる列。誰も宣言しない。
* `environment` — 実行環境の容量から Flowtract が生成する前提（行数が INT64 に収まることなど）。
* `clock` — 現在の日付や時刻を使う SQL のために Flowtract が生成する、実行の時点についての前提。
* `contract` — 外部の処理の契約。

例: 「`orders` の `order_id` は重複しない」は `author`、`ML.PREDICT` の契約は `contract`。 -/
inductive PremiseOrigin where
  | author
  | inputSchema
  | stateSchema
  | environment
  | clock
  | contract
  deriving DecidableEq, Repr

/-- What a premise says about the presence of the tables it is about.

意味: 対象のテーブルの有無について、前提が何を述べるか。
* `there` — どれも在る。外部入力テーブルのスキーマの前提。
* `ifThere` — どれも在るなら、条件が成り立つ。1 つでも無ければ、何も求めない。作成者の前提と、増分更新のテーブルの、実行の前の状態についての前提。
* `either` — 有無について何も述べない。実行環境の容量と時点の前提と、外部の処理の契約。 -/
inductive Presence where
  | there
  | ifThere
  | either
  deriving DecidableEq, Repr

/-- 意味: 証明の対象に入る前提 1 つの、共通の形。出どころと、対象とするテーブルの宣言と、実行の世界（外部の処理の答えを含む）と、
宣言したテーブルだけを残した入力についての条件。作成者の前提は、世界について何も述べない（`AssumptionDef.toPremise`）。`presence` は、
対象のテーブルの有無について述べること。

例: 作成者の前提「`orders` の `order_id` は重複しない」、「外部の処理は契約に従う」という前提。 -/
structure Premise where
  origin : PremiseOrigin
  tables : List String
  presence : Presence
  pred : [RunMoment] → RunWorld → Database → Prop

/-- 意味: 作成者の前提を、共通の形で書いたもの。条件は同じである。 -/
def AssumptionDef.toPremise (d : AssumptionDef) : Premise := ⟨.author, d.tables, .ifThere, fun _ => d.pred⟩

/-- 意味: 前提が、実行の世界 `w` と入力のデータベース `db` で成り立つこと。 -/
def Premise.holds [RunMoment] (d : Premise) (w : RunWorld) (db : Database) : Prop :=
  match d.presence with
    | .there => (∀ n ∈ d.tables, (db n).isSome) ∧ d.pred w (restrictTo db d.tables)
    | .ifThere => (∀ n ∈ d.tables, (db n).isSome) → d.pred w (restrictTo db d.tables)
    | .either => d.pred w (restrictTo db d.tables)

theorem AssumptionDef.toPremise_holds [RunMoment] (d : AssumptionDef) (w : RunWorld) (db : Database) :
    d.toPremise.holds w db ↔ d.holds db := Iff.rfl

/-- 題名: 前提が宣言したテーブルの状態が同じ二つの入力では、前提は一方で成り立つとき、かつそのときに限り他方でも成り立つ

**前提の成否は、その前提が宣言したテーブルの内容だけで決まる。** 二つの入力データベースで、前提が宣言したテーブルの状態がどれも同じなら、ほかのテーブルの内容がどう違っていても、前提は一方で成り立つとき、かつそのときに限り、他方でも成り立つ。モデルで定義できるどの前提についても成り立ち、前提を書く人の宣言や確認には依らない: 条件に渡されるのが、宣言したテーブルだけを残した見え方だからである。

変数:
* `d` — 前提の定義。例: 対象が `orders` の「`customer_id` は NULL でない」
* `w` — 実行の世界。例: 外部の処理を呼ばないパイプラインの、任意の世界
* `db` — 一方の入力データベース。例: `orders` に 3 行、`customers` に 2 行
* `db'` — もう一方の入力データベース。例: `orders` は同じ 3 行、`customers` は 0 行
* `n` — 前提が宣言したテーブルの名前。例: `orders` -/
theorem Premise.holds_congr [RunMoment] (d : Premise) (w : RunWorld) (db db' : Database)
    (h : ∀ n ∈ d.tables, db n = db' n) : d.holds w db ↔ d.holds w db' := by
  have ht : restrictTo db d.tables = restrictTo db' d.tables := by
    funext n
    by_cases hn : n ∈ d.tables
    · simp [restrictTo, hn, h n hn]
    · simp [restrictTo, hn]
  have hp : (∀ n ∈ d.tables, (db n).isSome) ↔ ∀ n ∈ d.tables, (db' n).isSome :=
    forall_congr' fun n => forall_congr' fun hn => by rw [h n hn]
  unfold Premise.holds
  rw [ht, hp]

/-! ## What a premise is about, relative to the target table

For an incremental target the state of the target table before the run is part of the input, and a premise may be about it. From the
declaration and the origin alone — without reading the predicate — three kinds are told apart. -/

/-- 意味: 前提が、対象テーブルに対して何についての前提かの区分。前提の出どころと宣言だけから決まり、条件の中身は読まない。

例: `sales_daily` を宣言した作成者の前提は「更新前の状態」。`orders` だけを宣言する前提は「ほかの入力」。 -/
inductive AssumptionAbout where
  /-- 意味: 対象テーブルの更新前の内容について、作成者が述べる前提。テーブルがまだ無い実行では、何も求めない。保存についての
  証明（更新前の状態が性質を満たすなら、更新後も満たす）は、この種類の前提に依る。その前提が実際の更新前の状態で成り立つことは、
  この証明からは出てこない。 -/
  | preState
  /-- 意味: このツールが自分で置く、対象テーブルを含む前提。対象テーブルの期待するスキーマ、実行環境の容量、入力のテーブル名だけの名前が指す読み取り。業務上の内容については
  何も述べない。 -/
  | generated
  /-- 意味: 対象テーブルを宣言していない前提。対象テーブルの更新前の状態が何であっても、成否は変わらない。 -/
  | otherInputs
  deriving DecidableEq, Repr

/-- 意味: 前提 `d` が、対象テーブル `target` に対して何についての前提か。

例: `sales_daily` を宣言した作成者の前提は、対象 `sales_daily` に対して「更新前の状態」。 -/
def Premise.about (d : Premise) (target : String) : AssumptionAbout :=
  if target ∈ d.tables then if d.origin = .author ∧ d.presence = .ifThere then .preState else .generated
  else .otherInputs

/-- 題名: 前提の、対象テーブルに対する区分は、出どころと宣言から決まる。作成者が対象テーブルについて述べた前提は、どれも「更新前の状態」である

変数:
* `d` — 前提の定義。例: `sales_daily` を宣言した前提
* `target` — 対象テーブルの名前。例: `sales_daily` -/
theorem Premise.about_iff (d : Premise) (target : String) :
    (d.about target = .preState ↔ target ∈ d.tables ∧ d.origin = .author ∧ d.presence = .ifThere) ∧
    (d.about target = .otherInputs ↔ target ∉ d.tables) ∧
    ∀ a : AssumptionDef, target ∈ a.tables → a.toPremise.about target = .preState := by
  refine ⟨?_, ?_, fun a h => by simp [Premise.about, AssumptionDef.toPremise, h]⟩ <;>
    (unfold Premise.about; split <;> simp_all <;> split <;> simp_all)

/-- 題名: 「ほかの入力」の前提の成否は、対象テーブルの更新前の状態をどう差し替えても変わらない

変数:
* `d` — 前提の定義。例: `orders` だけを宣言した前提
* `target` — 対象テーブルの名前。例: `sales_daily`
* `db` — 入力データベース。例: `orders` に 3 行、`sales_daily` に 2 行
* `pre` — 差し替える更新前の状態。例: テーブルが無い -/
theorem Premise.otherInputs_any_prestate [RunMoment] (d : Premise) (target : String)
    (h : d.about target = .otherInputs) (w : RunWorld) (db : Database) (pre : PreState) :
    d.holds w (withPre db target pre) ↔ d.holds w db := by
  have hn := (d.about_iff target).2.1.1 h
  refine d.holds_congr w _ _ fun n hd => ?_
  have : n ≠ target := fun he => hn (he ▸ hd)
  simp [withPre, this]

/-- 題名: 対象のテーブルが無い実行では、更新前の状態についての前提は何も求めない

**An assumption about the content of the target before the run holds of every run that creates the target.** So a proof that uses it
covers the creation as it is, and the runs on an existing table under this assumption. In which states of an existing table the
assumption holds is not read off its declaration.

変数:
* `d` — 前提の定義。例: `sales_daily` を宣言した前提
* `target` — 対象テーブルの名前。例: `sales_daily`
* `db` — 対象テーブルが無い入力データベース -/
theorem Premise.preState_created [RunMoment] (d : Premise) (target : String) (h : d.about target = .preState)
    (w : RunWorld) (db : Database) (hn : db target = none) : d.holds w db := by
  obtain ⟨ht, -, hg⟩ := (d.about_iff target).1.1 h
  simp only [Premise.holds, hg]
  exact fun hp => absurd (hp target ht) (by simp [hn])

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
  resolve : Digest → Option Stage
  /-- 意味: 明示された要件ライブラリ。要件の文と前提の定義を識別子から引く。 -/
  lib : ReqLib
  /-- 意味: 実行の世界 `w` で、文と前提が名指しする時点。 -/
  moment : RunWorld → RunMoment
  /-- 意味: 入力のデータベースに、実行の前の状態を持つテーブルがどれも在ること。テーブルが無いだけで満たされる前提を、両立の証拠に
  しないために使う。そのようなテーブルの無いパイプラインでは、何も求めない。 -/
  full : Database → Prop := fun _ => True

/-- 意味: 前提の集合 `as` のどれもがライブラリに定義を持ち、世界 `w` と入力 `db` で成り立つこと。

例: 前提が「注文 ID は重複しない」だけなら、注文 ID に重複の無い入力と、任意の世界。 -/
def asDenote (E : Elab) (as : AssumptionSet) (w : RunWorld) (db : Database) : Prop :=
  letI := E.moment w
  ∀ a ∈ as, ∃ d, E.lib.assume a = some d ∧ d.holds w db

/-- 意味: 前提の集合が充足可能であること。すべての前提を同時に満たす世界と入力が、少なくとも 1 組在り、その入力には、実行の前の状態を
持つテーブルがどれも在る（`Elab.full`）。矛盾した前提による中身の無い証明を退けるために使う。 -/
def satDenote (E : Elab) (as : AssumptionSet) : Prop := ∃ w db, E.full db ∧ asDenote E as w db

/-- 意味: 実装の版 `v` が対象 `target` について、世界 `w` で表す意味。 -/
def versionSem (E : Elab) (w : RunWorld) (v : VersionIdentity) (target : String) : Option (Semantics Database Table) :=
  E.sem w v target

/-- 意味: 生成された証明目標 `g` が何を主張するかを、目標の項目だけから決める固定の雛形。文の定義がライブラリに在り、対象が
一致し、どの世界でも版の意味が得られることを含む。種類が事後条件なら「どの世界でも、前提を満たす入力に対して実装が成功した
とき、その結果は要件の条件を満たす」。成功の保証なら「どの世界でも、前提を満たす入力に対して、実装は必ず成功する」。

例: 対象 `sales_daily`、文「売上金額は負にならない」、種類が事後条件の目標は、「前提を満たすどの実行でも、できあがった
`sales_daily` に負の売上金額は無い」を主張する。 -/
def Goal.denote (E : Elab) (g : Goal) : Prop :=
  ∃ rd, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧ ∀ w, ∃ sem, versionSem E w g.impl g.target = some sem ∧
    match g.kind with
    | .post => PartialCorrect sem ⟨asDenote E g.assumptions w, @rd.post (E.moment w), false⟩
    | .success => TotalSuccess sem ⟨asDenote E g.assumptions w, @rd.post (E.moment w), true⟩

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
    (h : ∀ a ∈ as, ∀ d, E.lib.assume a = some d → ∀ n ∈ d.tables, db n = db' n) :
    asDenote E as w db ↔ asDenote E as w db' := by
  constructor
  · intro hd a ha
    obtain ⟨d, hdef, hh⟩ := hd a ha
    exact ⟨d, hdef, (@Premise.holds_congr (E.moment w) d w db db' (h a ha d hdef)).1 hh⟩
  · intro hd a ha
    obtain ⟨d, hdef, hh⟩ := hd a ha
    exact ⟨d, hdef, (@Premise.holds_congr (E.moment w) d w db db' (h a ha d hdef)).2 hh⟩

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
  have hnot := (d.about_iff target).2.1.1 (h a ha d hd)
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

end Flowtract
