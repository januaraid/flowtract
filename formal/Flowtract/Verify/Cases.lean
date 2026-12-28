import Flowtract.Verify
import Flowtract.GoogleSql.Core.PathCheck
import Flowtract.GoogleSql.Core.ViewReads

/-!
# Flowtract.Verify.Cases — a pipeline with tables that keep their content between the runs

What a run does with an incremental table depends on whether the table is there and on whether a full
refresh was asked for. `Program` is the model of such a pipeline, and `Program.at p` is the ordinary model
(`Verify.Model`) of the case `p`: one sequence of statements, in which the state of a table before the
run is an **input table** with a declared schema, and a table that is not there is said not to be there.

* **A goal of a program is the goal of every case.** Creation, update and full refresh are proved together, for every
  combination over all nodes of the closure, upstream nodes included. Nothing in a run or in its report chooses among them.
* What an author states about the content of a table before the run is an assumption like any other
  (`AssumptionDef`). It says nothing where the table is not there, so it cannot take the creation out
  of a proof, and it is listed among the premises.
* `Program.satGoal` asks for a run in which **every** such table is there: an assumption that no state can
  satisfy does not pass as a premise about the update.
* `Program.after_every_run`: what holds after the creation and is preserved holds after every sequence of runs.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core
open Flowtract.Translate (ContractDecl modelColumns requiredColumns)

/-- 意味: ノードごとの、実行の場合。例: `mart.sales` はテーブルがあり、全件更新ではない。 -/
abbrev Case := String → Branch

/-- 意味: 実行の前の状態を持つノードを含みうる、パイプラインの形式モデル。
* `states` — 実行の前の状態を持つテーブルの、期待するスキーマ。列は、そのノードの出力から決まる。実際のテーブルがこのとおりであることは、外部で確認する。
* `nodes` — 依存の順に並べたノード。場合ごとの文の並びを持つ。
ほかの項目は `Model` と同じである。変換の結果から作られ、人は書かない。 -/
structure Program where
  target : String
  inputs : List Schema.Table
  states : List Schema.Table := []
  contracts : List ContractDecl := []
  nodes : Stages
  among : List (String × List String) := []

/-- 意味: 時点が問題になる文の、モデルの中での名前。現在の日付か時刻を求める文と、対象を作る文。どの場合の文も含む。求める文が 1 つも
無ければ、一覧は空で、実行の時点については何も前提にしない。 -/
def Program.clocks (P : Program) : List String :=
  if P.nodes.clocked P.target = [] then [] else ((P.nodes.clocked P.target).map (·.2) ++ [P.nodes.final P.target]).eraseDups

/-- 意味: 時点が問題になる文のうち、どれがどれより後には始まらないか。1 つのノードの文は順に始まり、ノードは、読むノードの後に始まる。 -/
def Program.order (P : Program) : List (String × String) := if P.clocks = [] then [] else P.nodes.order P.clocks

theorem Program.clocks_nil {P : Program} : P.clocks = [] ↔ P.nodes.clocked P.target = [] := by
  unfold Program.clocks
  split
  · simp_all
  · rename_i h
    refine iff_of_false (fun e => ?_) h
    have : P.nodes.final P.target ∈ ([] : List String) := e ▸ List.mem_eraseDups.2 (List.mem_append_right _ (.head _))
    cases this

/-- 意味: 1 つの入力の読み取りの名前 `rs` のうち、`reads` にあるもの。1 つも無ければ、`rs` のすべて。 -/
def readingsIn (reads rs : List String) : List String :=
  if (rs.filter reads.contains).isEmpty then rs else rs.filter reads.contains

/-- **The readings of one case**: the plain name of an input stands for a reading that happens in this case. Where no statement of the case reads the input,
its rows do not matter to the run, and the plain name stands for any of the readings.

意味: 場合 `p` の、複数の文が読む入力ごとの、その場合に起こる読み取りの名前。場合の無いパイプラインでは、どの読み取りも起こる。

例: `mart.sales` の更新だけが `raw.orders` を 2 度読むなら、作成の場合の `raw.orders` は、作成の文が読んだ内容を指す。 -/
def Program.amongAt (P : Program) (p : Case) : List (String × List String) :=
  match P.nodes.states with
  | [] => P.among
  | _ :: _ => P.among.map fun x => (x.1, readingsIn (Closure.sources (P.nodes.final P.target) [] (P.nodes.closure p)) x.2)

theorem Program.mem_amongAt {P : Program} {p : Case} {y : String × List String} (h : y ∈ P.amongAt p) :
    ∃ x ∈ P.among, x.1 = y.1 ∧ (∀ r ∈ y.2, r ∈ x.2) ∧ (x.2 ≠ [] → y.2 ≠ []) := by
  unfold Program.amongAt at h
  split at h
  · exact ⟨y, h, rfl, fun _ h => h, id⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    refine ⟨x, hx, rfl, ?_, ?_⟩ <;> dsimp only [readingsIn] <;> split
    · exact fun _ h => h
    · exact fun _ h => (List.mem_filter.1 h).1
    · exact id
    · rename_i he; exact fun _ e => he (List.isEmpty_iff.2 e)

/-- **The model of one case.**

意味: 1 つの場合の形式モデル。在るテーブルの、実行の前の状態は入力テーブルになり、無いテーブルは「無い」と述べる。対象は、実行の後の
テーブルである。 -/
def Program.at (P : Program) (p : Case) : Model where
  target := P.nodes.final P.target
  inputs := P.inputs ++ P.states.filter fun t => (p t.table).present
  absent := (P.states.filter fun t => !(p t.table).present).map (·.table)
  contracts := P.contracts
  nodes := P.nodes.closure p
  clocks := P.clocks
  order := P.order
  among := P.amongAt p

/-- 意味: 要件の文と前提が名指しする時点。どの場合にも、対象を作る文を始める時点である。 -/
@[reducible] def Program.moment (P : Program) (E : RunWorld) : RunMoment := ⟨E.day (P.nodes.final P.target), E.day⟩

/-- 意味: 入力のデータベースで、実行の前の状態を持つテーブルの有無が、場合 `p` のとおりであること。 -/
def Program.Matches (P : Program) (p : Case) (db : Database) : Prop := ∀ t ∈ P.states, (p t.table).present = (db t.table).isSome

/-- 意味: 入力のデータベースが、場合 `p` のものであること。実行の前の状態を持つテーブルの有無が `p` のとおりで、複数の文が読む入力の、テーブル名だけの
名前は、その場合に起こる読み取りのどれか 1 つの内容を指す。 -/
def Program.InCase (P : Program) (p : Case) (db : Database) : Prop := P.Matches p db ∧ NamedBy (P.amongAt p) db

/-- 題名: 指すものが 1 つに決まっている名前は、どの場合の入力でも、それと同じ内容を持つ

前までの実行が残した内容の名前は、行を持ち越すテーブルでは、こうしてそのテーブルの実行の前の状態に結び付く。

変数:
* `n` — 名前。例: `mart.final (before)`
* `m` — それが指すもの。例: `mart.final`
* `p`、`db` — 場合と、入力のデータベース -/
theorem Program.InCase.same {P : Program} {n m : String} (hx : (n, [m]) ∈ P.among) {p : Case} {db : Database} (h : P.InCase p db) : db n = db m := by
  have : (n, [m]) ∈ P.amongAt p := by
    unfold Program.amongAt
    split
    · exact hx
    · refine List.mem_map.2 ⟨_, hx, ?_⟩
      dsimp only [readingsIn]
      split
      · rfl
      · rename_i he
        rw [List.filter_cons] at he ⊢
        split <;> simp_all
  obtain ⟨r, hr, e⟩ := h.2 _ this
  exact List.mem_singleton.1 hr ▸ e

/-- **The names of the refresh.** Only the statements of `n` are compared, so it does not matter how many other tables keep their content.

題名: 全件更新の文が、作成の文と同じ読み取りをするなら、テーブル名だけの名前が全件更新で指せる読み取りは、作成でも指せる

変数:
* `n` — 全件更新のできるノード。例: `mart.log`
* `h` — `n` の全件更新と作成の文が、入力の同じ読み取りをすること。プロジェクトのモデルでは、計算で確かめられる
* `p`、`db` — `n` を全件更新する場合と、入力のデータベース -/
theorem Program.refresh_named {P : Program} (n : String)
    (h : P.nodes.refreshReads (P.among.flatMap (·.2)) n [] = true := by decide +kernel) :
    ∀ (p : Case) db, (p n).refresh = true → NamedBy (P.amongAt p) db → NamedBy (P.amongAt fun m => if m = n then ⟨false, false⟩ else p m) db := by
  intro p db hp hd
  suffices e : P.amongAt (fun m => if m = n then ⟨false, false⟩ else p m) = P.amongAt p by rw [e]; exact hd
  unfold Program.amongAt
  split
  · rfl
  · refine List.map_congr_left fun x hx => congrArg (x.1, ·) ?_
    have : ∀ r ∈ x.2, (Closure.sources (P.nodes.final P.target) [] (P.nodes.closure fun m => if m = n then ⟨false, false⟩ else p m)).contains r =
        (Closure.sources (P.nodes.final P.target) [] (P.nodes.closure p)).contains r := fun r hr => by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
      exact (Stages.refresh_sources hp (by simp only [↓reduceIte]) (fun m hm => by simp only [hm, ↓reduceIte]) P.nodes h r (List.mem_flatMap.2 ⟨x, hx, hr⟩)).symm
    unfold readingsIn
    rw [List.filter_congr this]

/-! ## The goals -/

section
variable (P : Program) (all : List GoogleSql.Core.Contract)

/-- 意味: 事後条件の証明目標。どの場合についても、成功した実行の後の対象は、要件の文の条件を満たす。 -/
def Program.postGoal (rd : ReqDef) (as : List AssumptionDef) : Prop := ∀ p, Verify.postGoal (P.at p) all rd as

/-- 意味: 成功の保証の証明目標。どの場合のどの実行にも、起こりうるエラーが無い。 -/
def Program.successGoal (rd : ReqDef) (as : List AssumptionDef) : Prop := ∀ p, Verify.successGoal (P.at p) all rd as

/-- 意味: 正常実行の証明目標。どの場合のどの実行にも、起こりうるエラーが無い。 -/
def Program.runGoal (as : List AssumptionDef) : Prop := ∀ p, Verify.runGoal (P.at p) all as

/-- 意味: 実行の前の状態を持つテーブルが、どれも在る場合。 -/
def Program.Full (P : Program) (p : Case) : Prop := ∀ t ∈ P.states, (p t.table).present = true

/-- 意味: 充足可能性の証明目標。**実行の前の状態を持つテーブルがどれも在る**実行で、すべての前提を同時に満たすものが、少なくとも 1 つ在る。 -/
def Program.satGoal (as : List AssumptionDef) : Prop := ∃ p : Case, P.Full p ∧ Verify.satGoal (P.at p) all as

/-- 意味: 前提の両立について、入力テーブルの行の有無まで述べる命題。実行の前の状態も、入力テーブルとして数える。 -/
def Program.satShown (as : List AssumptionDef) : WitnessRows → Prop
  | .onlyEmpty => P.satGoal all as ∧ ∀ p E db st, Runs (P.at p) all as E db st → NoRows (P.at p) db
  | k => ∃ p : Case, P.Full p ∧ Verify.satShown (P.at p) all as k

end

section
variable {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as bs : List AssumptionDef}

theorem Program.postGoal_mono (h : ∀ a ∈ as, a ∈ bs) (hg : P.postGoal all rd as) : P.postGoal all rd bs :=
  fun p => Verify.postGoal_mono h (hg p)

theorem Program.runGoal_mono (h : ∀ a ∈ as, a ∈ bs) (hg : P.runGoal all as) : P.runGoal all bs :=
  fun p => Verify.runGoal_mono h (hg p)

theorem Program.satGoal_of_shown : ∀ {k : WitnessRows}, P.satShown all as k → P.satGoal all as
  | .unstated, ⟨p, hp, h⟩ | .empty, ⟨p, hp, h⟩ | .filled, ⟨p, hp, h⟩ => ⟨p, hp, Verify.satGoal_of_shown h⟩
  | .onlyEmpty, h => h.1

/-! ## No assumption takes a case away -/

theorem _root_.Flowtract.AssumptionDef.holds_fewer [RunMoment] {a : AssumptionDef} {db db' : Database} (h : ∀ n, db' n = none ∨ db' n = db n) (ha : a.holds db) : a.holds db' := fun hs => by
  have same : ∀ n ∈ a.tables, db' n = db n := fun n hn => (h n).resolve_left fun e => by have := hs n hn; rw [e] at this; cases this
  have e : restrictTo db' a.tables = restrictTo db a.tables := funext fun n => by unfold restrictTo; split <;> simp [*]
  rw [e]
  exact ha fun n hn => same n hn ▸ hs n hn

/-- **Assumptions that can be met together leave every case in the goals.** The satisfiability that a verification asks for is about the case in which all tables with contents from before the run are there. If the
assumptions are met there, they are met as well where some of these tables are missing, so that no assumption, whatever it says, makes a first run vacuous: an assumption that names a missing table asks nothing there, and
one that does not name it cannot see that it is missing.

題名: 実行の前の状態を持つテーブルがどれも在る入力で前提がどれも成り立つなら、そのテーブルのどれかが無いどの場合にも、宣言に合い、前提がどれも成り立つ入力が在る。前提をどう書いても、最初の実行の場合が、目標から外れることは無い

述べていないこと: 契約と、Flowtract が加える実行環境の前提と、複数の文が読む入力の名前の対応が、その場合にも満たせること。どれも、作者の前提には依らない。

変数:
* `hn` — 入力テーブルに、実行の前の状態を持つテーブルと同じ名前のものが無いこと
* `p` — どのテーブルも在る場合
* `E`、`db` — 実行の時点と、その場合の入力
* `p'` — ほかの場合。例: `p.mart.t (before)` が無い、最初の実行 -/
theorem Program.no_case_excluded (hn : ∀ t ∈ P.inputs, ∀ s ∈ P.states, t.table ≠ s.table) {p : Case} (hp : P.Full p) {E : RunWorld} {db : Database}
    (h : @Admissible (P.moment E) (P.at p) as db) (p' : Case) :
    ∃ db', @Admissible (P.moment E) (P.at p') as db' ∧ P.Matches p' db' ∧ ∀ n, n ∉ (P.at p').absent → db' n = db n := by
  classical
  let db' : Database := fun n => if n ∈ (P.at p').absent then none else db n
  have kept : ∀ n, n ∉ (P.at p').absent → db' n = db n := fun n hn => by simp only [db', hn, ite_false]
  have gone : ∀ {t : Schema.Table}, t.table ∈ (P.at p').absent → (p' t.table).present = false := by
    intro t ht
    obtain ⟨s, hs, e⟩ := List.mem_map.1 ht
    have := (List.mem_filter.1 hs).2
    rw [e] at this
    simpa using this
  have shape : ∀ t ∈ P.inputs ++ P.states, schemaHolds t db := fun t ht => h.1 t (by
    rcases List.mem_append.1 ht with ht | ht
    · exact List.mem_append_left _ ht
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨ht, hp t ht⟩))
  refine ⟨db', ⟨fun t ht => ?_, fun a ha => @AssumptionDef.holds_fewer (P.moment E) _ _ _ (fun n => ?_) (h.2 a ha)⟩, fun t ht => ?_, kept⟩
  · have hmem : t ∈ P.inputs ++ P.states ∧ t.table ∉ (P.at p').absent := by
      rcases List.mem_append.1 ht with ht | ht
      · exact ⟨List.mem_append_left _ ht, fun hx => by obtain ⟨s, hs, e⟩ := List.mem_map.1 hx; exact hn t ht s (List.mem_filter.1 hs).1 e.symm⟩
      · obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
        exact ⟨List.mem_append_right _ h1, fun hx => by rw [gone hx] at h2; cases h2⟩
    unfold schemaHolds
    rw [kept _ hmem.2]
    exact shape t hmem.1
  · by_cases hx : n ∈ (P.at p').absent
    · exact .inl (by simp only [db', hx, ite_true])
    · exact .inr (kept n hx)
  · by_cases hx : t.table ∈ (P.at p').absent
    · simp only [db', hx, ite_true, gone hx]; rfl
    · obtain ⟨rows, e, -⟩ := shape t (List.mem_append_right _ ht)
      rw [kept _ hx, e]
      cases hc : (p' t.table).present with
      | true => rfl
      | false => exact absurd (List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simp [hc]⟩)) hx

/-! ## The form of a program -/

/-- 意味: 契約の定数 `all` のもとでの、宣言された入力テーブルと契約。実行の前の状態は含まない。 -/
def Program.decls (P : Program) (all : List GoogleSql.Core.Contract) : Decls :=
  Model.decls { target := P.target, inputs := P.inputs, contracts := P.contracts, nodes := [] } all

/-- 意味: パイプラインの形が整っていること。どの場合の問い合わせにも型が付き、期待するスキーマの一覧は、実行の前の状態を持つノードと
その列に、過不足なく対応する。`among` の名前も、それが指しうる名前も、宣言された入力か、実行の前の状態を持つテーブルのもので、指しうる名前は 1 つ以上ある。 -/
structure Program.WellTyped (P : Program) (all : List GoogleSql.Core.Contract) : Prop where
  nodes : Stages.WellTyped (P.decls all) P.nodes
  states : P.states.map (fun t => (t.table, (modelColumns t).map (·.2))) = P.nodes.states.map fun x => (x.1, x.2.cols)
  among : ∀ x ∈ P.among, x.1 ∈ (P.inputs ++ P.states).map (·.table) ∧ x.2 ≠ [] ∧ ∀ r ∈ x.2, r ∈ (P.inputs ++ P.states).map (·.table)

/-- 意味: 入力テーブルの宣言を、名前から引ける木にしたもの。同じ名前が 2 度あれば、先のものが残る。 -/
def knownOf : List Schema.Table → NameTree Known
  | [] => .leaf
  -- The name is taken from the declaration by matching: the kernel then computes its number once for the tree and the queries that read it.
  | ⟨n, cols, e, o⟩ :: rest => (knownOf rest).insert n ⟨true, (modelColumns ⟨n, cols, e, o⟩).map (·.2)⟩

theorem knownOf_eq : ∀ ts : List Schema.Table, knownOf ts = .ofList (ts.map fun t => (t.table, ⟨true, (modelColumns t).map (·.2)⟩))
  | [] => rfl
  | t :: rest => by rw [knownOf, knownOf_eq rest]; rfl

/-- 意味: パイプラインの入力テーブルの宣言を、名前から引ける木にしたもの。 -/
def Program.known (P : Program) : NameTree Known := knownOf P.inputs

theorem Program.known_find (n : String) : (P.known.find n).map (·.cols) = (P.decls all).tables n := by
  unfold Program.known
  rw [knownOf_eq, NameTree.find_ofList]
  simp only [Program.decls, Model.decls, decide_nameEq, List.find?_map, Option.map_map, Function.comp_def]

theorem Program.known_isSome {n : String} : (P.known.find n).isSome = true ↔ n ∈ P.inputs.map (·.table) := by
  unfold Program.known
  rw [knownOf_eq, NameTree.find_ofList]
  simp [List.find?_isSome]

/-- 意味: 名前 `n` が、宣言された入力か、実行の前の状態を持つテーブルのものであること。入力は、木から引く。 -/
def Program.holdsName (P : Program) (T : NameTree Known) (n : String) : Bool := (T.find n).isSome || P.states.any (·.table == n)

theorem Program.holdsName_iff {n : String} : P.holdsName P.known n = true ↔ n ∈ (P.inputs ++ P.states).map (·.table) := by
  unfold Program.holdsName
  rw [Bool.or_eq_true, Program.known_isSome, List.map_append, List.mem_append]
  simp [List.any_eq_true]

/-- 意味: `Program.WellTyped` の判定。どの名前も、入力テーブルの木から引く。 -/
def Program.wellTypedB (P : Program) (all : List GoogleSql.Core.Contract) : Bool :=
  let T := P.known
  P.nodes.wellTypedIn (P.decls all) T &&
    decide (P.states.map (fun t => (t.table, (modelColumns t).map (·.2))) = P.nodes.states.map fun x => (x.1, x.2.cols)) &&
    P.among.all fun x => P.holdsName T x.1 && !x.2.isEmpty && x.2.all (P.holdsName T)

/-- 題名: 名前を木から引く判定が真であることは、パイプラインの形が整っていることと同じである -/
theorem Program.wellTypedB_iff : P.wellTypedB all = true ↔ P.WellTyped all := by
  unfold Program.wellTypedB
  simp only [Bool.and_eq_true, Stages.wellTypedIn_iff (P.known_find (all := all)), decide_eq_true_eq, List.all_eq_true, Program.holdsName_iff,
    Bool.not_eq_true', and_assoc]
  have e (l : List String) : l.isEmpty = false ↔ l ≠ [] := by cases l <;> simp
  simp only [e]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

instance : Decidable (P.WellTyped all) := decidable_of_iff _ P.wellTypedB_iff

private theorem lookup_states {ss : List Schema.Table} {us : List (String × Update)}
    (h : ss.map (fun t => (t.table, (modelColumns t).map (·.2))) = us.map fun x => (x.1, x.2.cols)) (p : Case) (n : String) :
    ((ss.filter fun t => (p t.table).present).find? (·.table = n)).map (fun t => (modelColumns t).map (·.2)) =
      match us.lookup n with
      | some u => if (p n).present then some u.cols else none
      | none => none := by
  induction ss generalizing us with
  | nil => cases us with
    | nil => rfl
    | cons => simp at h
  | cons t ss ih => cases us with
    | nil => simp at h
    | cons x us =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [List.lookup_cons, List.filter_cons]
      by_cases hn : n = x.1
      · subst hn
        simp only [beq_self_eq_true]
        cases hp : (p x.1).present with
        | true => simp [h1, hp, h2]
        | false =>
          simp only [h1, hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff, List.find?_eq_none, List.mem_filter, decide_eq_true_eq]
          rintro y ⟨-, hy⟩ e
          simp [e, hp] at hy
      · have hx : (n == x.1) = false := by simpa using hn
        simp only [hx]
        rw [← ih h3]
        split
        · rw [List.find?_cons_of_neg (by simpa [h1] using fun e => hn e.symm)]
        · rfl

/-- The declarations of a case are the inputs and the states that are there. -/
theorem Program.at_decls (h : P.WellTyped all) (p : Case) : (P.at p).decls all = P.nodes.stateDecls p (P.decls all) := by
  have : ((P.at p).decls all).tables = (P.nodes.stateDecls p (P.decls all)).tables := by
    funext n
    simp only [Model.decls, decide_nameEq, Program.at, List.find?_append, Stages.stateDecls, Program.decls]
    have := lookup_states h.states p n
    cases hf : P.inputs.find? (·.table = n) with
    | none =>
      simp only [Option.none_or, this]
      cases P.nodes.states.lookup n <;> rfl
    | some t =>
      cases hl : P.nodes.states.lookup n with
      | none => simp
      | some u =>
        have := h.nodes.inputs n (Stages.state_mem_names (Stages.lookup_state hl))
        simp [Program.decls, Model.decls, decide_nameEq, hf] at this
  calc (P.at p).decls all = ⟨((P.at p).decls all).tables, (P.at p).contractsOf all⟩ := rfl
    _ = P.nodes.stateDecls p (P.decls all) := by rw [this]; rfl

theorem Program.WellTyped.amongAt (h : P.WellTyped all) (p : Case) :
    ∀ x ∈ P.amongAt p, x.1 ∈ (P.inputs ++ P.states).map (·.table) ∧ x.2 ≠ [] ∧ ∀ r ∈ x.2, r ∈ (P.inputs ++ P.states).map (·.table) := by
  intro y hy
  obtain ⟨x, hx, e, h1, h2⟩ := Program.mem_amongAt hy
  obtain ⟨a, b, c⟩ := h.among x hx
  exact ⟨e ▸ a, h2 b, fun r hr => c r (h1 r hr)⟩

/-- 題名: 形の整ったパイプラインでは、どの場合の形式モデルも、型が付いている -/
theorem Program.WellTyped.at (h : P.WellTyped all) (p : Case) : Closure.WellTyped ((P.at p).decls all) (P.at p).nodes :=
  P.at_decls h p ▸ h.nodes.closure p

/-- 題名: 型付け、契約、前提の両立、正常実行、事後条件がそろえば、どの場合でも、中核の証明の対象が成り立つ

**What an established verification proves of every proposition, in every case.** The run that meets all premises together is one in
which every table with a state is there (`Program.satGoal`). -/
theorem Program.established (ht : P.WellTyped all)
    (hr : P.runGoal all bs) (hsub : ∀ a ∈ as, a ∈ bs) (hp : P.postGoal all rd as) (p : Case) :
    Closure.WellTyped ((P.at p).decls all) (P.at p).nodes ∧
      Closure.Goal ((P.at p).decls all) (P.at p).required (P.at p).nodes (P.at p).target (assumeOf (P.at p) bs) (postOf rd (P.at p).target) :=
  ⟨ht.at p, goals_iff.1 ⟨hr p, Verify.postGoal_mono hsub (hp p)⟩⟩

/-- 題名: 実行の時点についての前提が付かないパイプラインでは、どの場合の実行の結果もエラーも、実行の時点によらない

**The premise on the moment of the run is there wherever the moment can matter.** Where it is not listed, the run is that of the same world
at any other moment; here at 2000-01-01.

変数:
* `P` — パイプライン。例: 現在の日付も時刻も使わない `mart.sales`
* `p` — 場合。例: テーブルが既に在る
* `E` — 実行の時点と、外部の処理の答え。例: 1970-01-01 の実行 -/
theorem Program.run_anytime (ht : P.WellTyped all) (h : P.clocks = []) (p : Case) (E : RunWorld) (db : Database) (st : Nat → Step) :
    (P.at p).run { E with day := fun _ => .sample } db st = (P.at p).run E db st :=
  Closure.run_in_service (Stages.unclocked ht.nodes (P.nodes.final P.target) P.target (fun e => by simp [Stages.final, e]) (Program.clocks_nil.1 h)) E st db

/-! ## A pipeline without such tables -/

/-- 意味: 閉包のノードを、場合の無いノードとして見たもの。 -/
def stageOf : Node → Stage
  | .result q d => .result q d
  | .view q cols => .view q cols

/-- 意味: 1 つの処理だけを持つ形式モデルを、パイプラインとして見たもの。 -/
def Model.program (m : Model) : Program := ⟨m.target, m.inputs, [], m.contracts, m.nodes.map fun x => (x.1, stageOf x.2), m.among⟩

/-- 意味: 形式モデルが、場合の無いパイプラインの全体を表すこと。実行の前に無いテーブルは無く、時点の一覧は、文から計算したものである。 -/
structure Model.Alone (m : Model) : Prop where
  absent : m.absent = []
  clocks : m.program.clocks = m.clocks
  order : m.program.order = m.order

/-- 題名: 実行の前の状態を持つノードが無ければ、どの場合の形式モデルも、もとの形式モデルである -/
theorem Model.program_at {m : Model} (h : m.Alone) (p : Case) : m.program.at p = m := by
  have h1 : (m.program.nodes).states = [] := by
    simp only [Model.program, Stages.states, List.filterMap_map, List.filterMap_eq_nil_iff]
    rintro ⟨n, x⟩ -; cases x <;> rfl
  have h2 : m.program.nodes.closure p = m.nodes := by
    simp only [Model.program, Stages.closure, List.flatMap_map]
    conv => rhs; rw [← List.flatMap_singleton' m.nodes]
    congr; funext ⟨n, x⟩; cases x <;> rfl
  have h3 := h.clocks
  have h5 := h.order
  have h4 := h.absent
  cases m
  simp only [Program.at, Program.amongAt, h2, h3, h5, Stages.final, h1, Model.mk.injEq]
  simp_all [Model.program]

theorem Model.program_goals {m : Model} (h : m.Alone) :
    (m.program.postGoal all rd as ↔ Verify.postGoal m all rd as) ∧ (m.program.successGoal all rd as ↔ Verify.successGoal m all rd as) ∧
    (m.program.runGoal all as ↔ Verify.runGoal m all as) ∧ (m.program.satGoal all as ↔ Verify.satGoal m all as) ∧
    ∀ k, m.program.satShown all as k ↔ Verify.satShown m all as k := by
  haveI : Nonempty Case := ⟨fun _ => ⟨true, false⟩⟩
  have full : ∃ p : Case, m.program.Full p := ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl⟩
  have hs : m.program.satGoal all as ↔ Verify.satGoal m all as := by
    simp only [Program.satGoal, Model.program_at h]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => full.imp fun _ hp => ⟨hp, h⟩⟩
  refine ⟨?_, ?_, ?_, hs, fun k => ?_⟩
  · simp only [Program.postGoal, Model.program_at h]; exact forall_const _
  · simp only [Program.successGoal, Model.program_at h]; exact forall_const _
  · simp only [Program.runGoal, Model.program_at h]; exact forall_const _
  · cases k with
    | onlyEmpty =>
      simp only [Program.satShown, Model.program_at h, hs, Verify.satShown]
      exact and_congr_right fun _ => ⟨fun h => h fun _ => ⟨true, false⟩, fun h _ => h⟩
    | _ =>
      simp only [Program.satShown, Model.program_at h]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => full.imp fun _ hp => ⟨hp, h⟩⟩

/-! ## After every run -/

/-- 意味: 1 つの場合の、成功した 1 回の実行。入力 `db` に対して、対象に行 `t` を残す。 -/
def Program.Leaves (P : Program) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (db : Database) (t : Table) : Prop :=
  ∃ p E st, P.Matches p db ∧ Runs (P.at p) all as E db st ∧ ((P.at p).run E db st).ok = true ∧ ((P.at p).run E db st).rows = t

/-- **What a table can hold after some runs.** Every run may find other input tables, on another day, and may be a full refresh.

意味: 何回かの実行の後に、テーブル `n` に入っていうる行。最初の実行の前には、テーブルが無いか、`start` を満たす内容がある。どの実行でも、`n` 以外の
入力は変わってよい。どの実行も、前提 `as` を満たす。 -/
inductive Program.Reached (P : Program) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (n : String) (start : Table → Prop) :
    Table → Prop
  | given {t} : start t → P.Reached all as n start t
  | created {db t} : db n = none → P.Leaves all as db t → P.Reached all as n start t
  | updated {db s t} : P.Reached all as n start s → db n = some s → P.Leaves all as db t → P.Reached all as n start t

/-- 意味: テーブル `n` の、実行の前の内容が `inv` を満たすという前提。テーブルが無ければ、何も述べない。 -/
def stateSatisfies (n : String) (inv : Table → Prop) : AssumptionDef where
  tables := [n]
  pred db := ∀ t, db n = some t → inv t

theorem stateSatisfies_holds {_ : RunMoment} {n : String} {inv : Table → Prop} {db : Database} :
    (stateSatisfies n inv).holds db ↔ ∀ t, db n = some t → inv t := by
  simp only [stateSatisfies, AssumptionDef.holds, List.mem_singleton,
    forall_eq, restrictTo, ↓reduceIte]
  exact ⟨fun h t ht => h (by simp [ht]) t ht, fun h _ => h⟩

/-- 題名: 1 つのテーブルの行についての前提は、そのテーブルの行について、書かれたとおりのことを言う

**An assumption about the rows of one table, applied**: `(ha.1.2 _ (by simp)).rows hd`, without `restrictTo`.

変数:
* `h` — 前提。`ha.1.2 _ (by simp)` が渡す
* `ht` — テーブルの行
* `e` — 前提が、1 つのテーブルを宣言し、`pred := fun db => ∀ t, db "<テーブル>" = some t → P t` の形であること。この形か `stateSatisfies` で書いた前提なら、`rfl` で決まる -/
theorem _root_.Flowtract.AssumptionDef.holds.rows {_ : RunMoment} {a : AssumptionDef} {n : String} {P : Table → Prop} {db : Database} {t : Table}
    (h : a.holds db) (ht : db n = some t) (e : a = stateSatisfies n P := by rfl) : P t := by
  subst e; exact stateSatisfies_holds.1 h t ht

/-- 題名: 初回の作成で成り立ち、更新で保たれる性質は、何回実行した後にも成り立つ

**What the creation establishes and every run preserves holds after every sequence of runs.** One theorem covers both: the postcondition
goal under the assumption that the content before the run, if there is any, has the property.

述べていないこと: どの実行も、`as` の前提を満たすこと。それは外部で確かめる。テーブルが、パイプラインの外から書き換えられないことも述べない。

変数:
* `inv` — テーブルの内容の性質。例: 「注文 ID は重複しない」
* `hg` — 実行の前の内容が `inv` を満たすなら、実行の後の内容も満たす、という証明目標の証明。テーブルが無い場合を含む
* `start` — 最初の実行の前にある内容についての条件。例: 何も無いなら、常に偽 -/
theorem Program.after_every_run {n : String} {inv start : Table → Prop} (hs : ∀ t, start t → inv t)
    (hg : P.postGoal all rd (stateSatisfies n inv :: as)) (hi : ∀ [RunMoment] db t, rd.post db t → inv t) :
    ∀ {t}, P.Reached all as n start t → inv t := by
  have step : ∀ {db t}, (∀ s, db n = some s → inv s) → P.Leaves all as db t → inv t := by
    rintro db _ hn ⟨p, E, st, -, hr, hok, rfl⟩
    letI : RunMoment := P.moment E
    refine hi db _ (hg p E db st ⟨hr.world, ⟨hr.input.1, fun a ha => ?_⟩, hr.absent, hr.sizes, hr.clock, hr.named⟩ hok)
    rcases List.mem_cons.1 ha with rfl | ha
    · exact stateSatisfies_holds.2 hn
    · exact hr.input.2 a ha
  intro t h
  induction h with
  | given h => exact hs _ h
  | created h hl => exact step (fun s hs => by rw [h] at hs; cases hs) hl
  | updated _ h hl ih => exact step (fun s hs => by rw [h] at hs; cases hs; exact ih) hl

end

end Flowtract.Verify
