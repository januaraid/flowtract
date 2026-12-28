import Flowtract.Verify.CaseParts
import Flowtract.Verify.Refutation
import Flowtract.GoogleSql.Core.Nodes

/-!
# Flowtract.Verify.Branches — the goals of a program with tables that keep their content

A goal of a program speaks about every case: is the table there before the run, and is it fully refreshed. With one such table these are four
cases, and `Program.goals_by_branch` lets an author treat them one by one, both goals at once; without such a table all cases are the same
(`Program.goals_of_one`). With several, `Program.goals_by_node` asks for the four branches of each node instead of every combination.
`Closure.Steps.kept` is the step for a materialized view. `satShown_empty` is the witness for
assumptions that hold of empty tables, also where a query measures a size (a MERGE numbers rows, so it does); `satShown_computed` is the one with rows there, from one run that Lean computes.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core (Closure Branch Database Table Stages)

/-- 題名: 実行の前の内容を持つテーブルが 1 つなら、証明目標は、そのテーブルの場合ごとに示せばよい

正常実行と要件の証明目標を、いっしょに示す。

変数:
* `n` — 実行の前の内容を持つテーブル
* `h` — `b` の場合に、証明目標が成り立つこと
* `one` — ほかのテーブルについての場合が、モデルを変えないこと。具体的なパイプラインでは計算で決まる -/
theorem Program.goals_by_branch {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef} (n : String)
    (h : ∀ b : Branch, Closure.Goal ((P.at fun _ => b).decls all) (P.at fun _ => b).required (P.at fun _ => b).nodes (P.at fun _ => b).target
      (assumeOf (P.at fun _ => b) as) (postOf rd (P.at fun _ => b).target))
    (one : ∀ p : Case, P.at p = P.at fun _ => p n := by intro p; rfl) : P.runGoal all as ∧ P.postGoal all rd as :=
  ⟨fun p => by rw [one p]; exact (goals_iff.2 (h (p n))).1, fun p => by rw [one p]; exact (goals_iff.2 (h (p n))).2⟩

/-- 題名: 場合によってモデルが変わらないパイプラインなら、証明目標は、1 つの場合について示せばよい

実行の前の内容を持つテーブルが無く、マテリアライズドビューがあるパイプラインの目標は、この形で示せる。

変数:
* `h` — 1 つの場合に、証明目標が成り立つこと
* `one` — どの場合も、モデルが同じであること。具体的なパイプラインでは計算で決まる -/
theorem Program.goals_of_one {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef}
    (h : Closure.Goal ((P.at fun _ => ⟨false, false⟩).decls all) (P.at fun _ => ⟨false, false⟩).required (P.at fun _ => ⟨false, false⟩).nodes
      (P.at fun _ => ⟨false, false⟩).target (assumeOf (P.at fun _ => ⟨false, false⟩) as) (postOf rd (P.at fun _ => ⟨false, false⟩).target))
    (one : ∀ p : Case, P.at p = P.at fun _ => ⟨false, false⟩ := by intro p; rfl) : P.runGoal all as ∧ P.postGoal all rd as :=
  ⟨fun p => by rw [one p]; exact (goals_iff.2 h).1, fun p => by rw [one p]; exact (goals_iff.2 h).2⟩

/-- 題名: マテリアライズドビューのノードは、作成と更新の問い合わせが失敗しないことを示せば、論理ビューと同じに扱える

保存された行 `t` は、どのノードも読まない。読むノードの計画には、ビューの問い合わせがそのまま入る。

変数:
* `n` — マテリアライズドビューの名前
* `q`、`cols` — その問い合わせと、列の型
* `plan` — 条件を下に送った問い合わせ。`hp` は計算で決まる
* `quiet` — その問い合わせが失敗しないこと
* `h` — 残りのノードについて示すこと -/
theorem Closure.Steps.kept {E : GoogleSql.Core.RunWorld} {inv : Database → Prop} {D : GoogleSql.Core.Decls} {vs : GoogleSql.Core.Views} {n : String}
    {q : GoogleSql.Core.Rel} {cols : List GoogleSql.Core.SqlType} {rest : Closure} {db : Database} (plan : GoogleSql.Core.Rel)
    (quiet : ∀ ch, plan.Risks D (E.at (GoogleSql.Core.refreshOf n)) db ch (.top (GoogleSql.Core.refreshOf n)) (GoogleSql.Core.Row.full []))
    (h : ∀ t, Closure.Steps E inv (D.set (GoogleSql.Core.refreshOf n) cols) ((n, vs.plan q) :: vs) rest (db.set (GoogleSql.Core.refreshOf n) t))
    (hp : (vs.plan q).push [] = plan := by rfl) :
    Closure.Steps E inv D vs ((GoogleSql.Core.refreshOf n, .table q cols) :: (n, .view q cols) :: rest) db :=
  GoogleSql.Core.Closure.Steps.table plan (fun ch => ⟨quiet ch, fun _ t _ => h t⟩) hp

/-- 意味: 場合 `p` の実行について、証明の中で使えること。`db₀` は、実行の前のデータベース。
* `fits` — 宣言された入力のテーブルと、在る場合の、実行の前の内容を持つテーブルがあり、どの行もその列のものであること。
* `assumed` — 述べた前提と、無いとされたテーブルが無いこと。 -/
structure Program.Given (P : Program) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (p : Case) (E : GoogleSql.Core.RunWorld)
    (db₀ : Database) : Prop where
  conforms : E.Conforms ((P.at p).decls all).contracts
  fits : ((P.at p).decls all).Fits db₀
  required : Closure.Required (P.at p).required db₀
  assumed : assumeOf (P.at p) as E db₀

/-- 意味: ノード `n` について、作成者が示すこと。ノードを、その前のノード `pre` と後のノード `post` から切り出し（具体的なパイプラインでは
`⟨P.nodes.take k, _, P.nodes.drop (k + 1), rfl, _⟩`）、その 4 つの場合 `b` のどれでも、文が失敗せず、作るテーブルに `Good` が成り立つことを示す
（`Stages.NodeSteps`）。ほかのノードの場合は、どれでもよい。 -/
def Program.NodeShown (P : Program) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (hand : List String)
    (Good : GoogleSql.Core.RunWorld → Database → String → Table → Prop) (n : String) : Prop :=
  ∃ pre x post, P.nodes = pre ++ (n, x) :: post ∧ ∀ (b : Branch) p E db₀, p n = b → P.Given all as p E db₀ →
    Stages.NodeSteps E (P.decls all) hand (Good E db₀) pre n x b db₀

/-- 題名: 実行の前の内容を持つテーブルがいくつあっても、証明目標は、ノードごとに、そのノードの場合だけを示せばよい

正常実行と要件の証明目標を、いっしょに示す。`k` 個のテーブルの場合の組み合わせは `4 ^ k` 通りあるが、示すのは、挙げたノードごとの 4 通りである。

**What the author still has to show.** Every statement of a node outside `hand` must be one that cannot fail by its form (`Stages.quietBut`, computed):
no arithmetic, conversion or scalar subquery that could fail, and no array column. An append whose filter reads `MAX` of the table is of this kind.
For each node in `hand` its four branches are shown (`Program.NodeShown`):
* MERGE by key (`Merge.upsert`): the keys of the source are unique and present, and so are the keys of the content before the run. The
  second is an assumption of the author, or it is not known.
* `insert_overwrite` and MERGE ON FALSE (`Merge.replace`, `Merge.replace_listed`): which rows go, and that the source does not fail.
* INSERT (`Merge.append_step`): what the new rows are, where a property of the table is claimed.
* Any other statement that can fail, and every table of which a later node or the requirement uses a property.
Views need nothing of their own: their queries are part of the statements that read them. A view with a query that can fail makes these statements ones
that can fail.

**What it does not give.** The property of the content before the run comes from a stated assumption only; that a run establishes it for the next one is
`Program.after_every_run`. The target has to be a table. That the premises can hold together is shown apart (`satShown_empty`, `satShown_nil`).
The lemmas for MERGE and INSERT end in `Closure.Steps`; `Closure.Steps.stored` turns that into what is asked here, for nodes without FLOAT64 and array
columns.

変数:
* `hand` — 作成者が示すノードの名前。空なら、失敗しうる文が無いことだけが調べられ、行については何も言わない
* `Good` — 挙げたノードのテーブルについて示す性質。`Good E db₀ m t` の `m` は、モデルの中での名前（実行の前の内容を持つノードでは
  `after n`）、`t` はその行、`db₀` は実行の前のデータベース
* `nodes` — 挙げたノードごとの証明
* `post` — 対象の性質から、要件の文が従うこと
* `typed`、`quiet`、`target` — 具体的なパイプラインでは計算で決まる -/
theorem Program.goals_by_node {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef} (hand : List String)
    (Good : GoogleSql.Core.RunWorld → Database → String → Table → Prop) (nodes : ∀ n ∈ hand, P.NodeShown all as hand Good n)
    (post : ∀ p E db₀ t, P.Given all as p E db₀ → (P.target ∈ hand → Good E db₀ (P.nodes.final P.target) t) →
      postOf rd (P.nodes.final P.target) E db₀ t)
    (typed : P.WellTyped all := by decide +kernel) (quiet : P.nodes.quietBut hand = true := by decide +kernel)
    (target : (P.nodes.madeBy P.target (P.nodes.final P.target)).isSome = true := by decide +kernel) :
    P.runGoal all as ∧ P.postGoal all rd as := by
  suffices ∀ p, Closure.Goal ((P.at p).decls all) (P.at p).required (P.at p).nodes (P.at p).target (assumeOf (P.at p) as)
      (postOf rd (P.at p).target) from ⟨fun p => (goals_iff.2 (this p)).1, fun p => (goals_iff.2 (this p)).2⟩
  intro p
  obtain ⟨cols, hm⟩ := Option.isSome_iff_exists.1 target
  refine Closure.Goal.storedTables (fun E db₀ hE hf hr ha => ?_) (typed.at p).types (Stages.hasTable_of_made typed.nodes.types hm)
  have given : P.Given all as p E db₀ := ⟨hE, hf, hr, ha⟩
  rw [Program.at_decls typed p] at hE hf ⊢
  refine Stages.steps (hand := hand) (Good := Good E db₀) typed.nodes hE hf quiet (fun pre n x tail he hn => ?_) fun db h => ?_
  · obtain ⟨pre', x', tail', he', hs⟩ := nodes n hn
    have hd := quiet
    simp only [Stages.quietBut, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨rfl, rfl⟩ := Stages.split_unique hd.1 he he'
    exact hs _ p E db₀ rfl given
  · obtain ⟨t, ht, -, hg⟩ := h.made _ _ _ hm
    exact ⟨t, ht, post p E db₀ t given hg⟩

/-- An assumption sees the tables it declares, as they are. -/
theorem restrictTo_eq {db : Database} {ns : List String} {n : String} {t : Table} (h : db n = some t) (hn : n ∈ ns := by decide) :
    restrictTo db ns n = some t := by
  simp only [restrictTo, hn, ↓reduceIte, h]

/-- 題名: 作成者の前提が、テーブルがどれも空のデータベースで成り立ち、契約が満たせるなら、前提をすべて満たす実行がある

示されるのは、入力のテーブルがどれも空のときに前提が両立することだけである。実行の時点を名指しする前提は、2000-01-01 に始まる実行で成り立てばよい。 -/
theorem satShown_empty {m : Model} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef}
    (hd : ((m.contractsOf all).map (·.callee)).Nodup) (hc : ∀ c ∈ m.contractsOf all, c.Realizable)
    (h : m.nodes.calm (fun n => ((m.decls all).tables n).isSome) m.target = true)
    (ha : ∀ a ∈ as, ∀ db : Database, (∀ n t, db n = some t → t = []) → @a.pred (.all .sample) db) (hn : m.absent = [] := by rfl)
    (hm : m.amongDeclared = true := by rfl)
    (hk : ((m.contractsOf all).filterMap (·.knows)).Nodup := by first | decide | decide +kernel) : satShown m all as .empty := by
  obtain ⟨E, ⟨_, hv⟩, hE, -, -, hs⟩ := Closure.premises_together (D := m.decls all) ⟨.sample, .plain⟩ hd hc hk h
  have he : NoRows m (Closure.emptyInputs (m.decls all)) := by
    intro t ht
    have : ((m.inputs.find? (·.table = t.table))).isSome := List.find?_isSome.2 ⟨t, ht, by simp⟩
    simp [Closure.emptyInputs, Model.decls, GoogleSql.Core.decide_nameEq, this]
  have hp : ∀ a ∈ as, @a.holds (.all .sample) (Closure.emptyInputs (m.decls all)) := fun a h _ => ha a h _ fun n t ht => by
    unfold restrictTo Closure.emptyInputs at ht
    split at ht
    · split at ht <;> cases ht
      rfl
    · cases ht
  exact ⟨E, Closure.emptyInputs (m.decls all), fun _ => {}, ⟨hE, ⟨inputsConform_iff.2 fun t ht => ⟨[], he t ht, nofun⟩, by rw [Model.moment, show E.day = fun _ => .sample from funext fun n => congrArg GoogleSql.Core.Env.toClock (hv n)]; exact hp⟩, by simp [hn], hs _, sample_env hv, named_empty hm he⟩, he⟩

/-- 題名: 大きさを測る問い合わせでも、書いた行で 1 回の実行を計算して、大きさが上限を超えなければ、前提をすべて満たす実行がある

**A witness with rows where a size is measured**: `hs` is one run on the rows of `db`, computed by `by decide +kernel`. For a pipeline that calls nothing
external. A premise that names the moment of the run has to hold for a run that begins on 2000-01-01.

示すのは、行の順序をエンジンが変えず、どの条件も書かれた位置で評価される 1 回の実行についてである。 -/
theorem satShown_computed {m : Model} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef} (db : Database) (hc : m.contracts = [])
    (hs : ∀ k ∈ Closure.sizes m.nodes m.target, Closure.SizeFits plainWorld m.nodes m.target db (fun _ => {}) k)
    (ha : @Admissible (.all .sample) m as db) (hf : AllFilled m db) (hn : m.absent = [] := by rfl)
    (hm : NamedBy m.among db := by first | exact named_nil rfl | decide +kernel) : satShown m all as .filled :=
  ⟨plainWorld, db, fun _ => {}, ⟨conforms_nil hc, ha, by simp [hn], hs, sample_day rfl, hm⟩, hf⟩

end Flowtract.Verify
