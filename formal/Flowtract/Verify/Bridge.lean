import Flowtract.Verify
import Flowtract.Translate.Sound

/-!
# Flowtract.Verify.Bridge — the concrete goal and the goal of the verification model

The verification model (`Flowtract.Verification`) decides on **identifications**: a goal
is a record of digests (`Goal`), and what it means is `Goal.denote E g` for a trusted
elaboration `E` that maps digests to mathematical objects. The proposition a proof is
checked against is the **concrete** one of `Flowtract.Verify` (`postGoal`, `successGoal`,
`satGoal`). This file states that the two are the same proposition for the elaboration
of a run:

* `Model.elab` — the elaboration of a run: the core registry in an execution context, the
  node definitions of the model under the digests of the closure, and the library of the
  project extended by the schema premises of the declared input tables.
* `denote_post_iff`, `denote_success_iff` — for a goal whose statement, closure and
  assumptions the elaboration resolves to the model, the statement and the assumptions:
  `Goal.denote` is the partial correctness (the total success) of `modelSem`.
* `asDenote_premises` — the assumption part: the schema premises together with the
  resolved assumptions are exactly `Admissible`.
* `goal_post_iff`, `goal_success_iff`, `sat_iff` — the three bridges in the form the run
  uses: `Goal.denote` in **every** execution context is `postGoal` (`successGoal`), and
  `satDenote` is `satGoal`. With them, the hypotheses `CheckersSound.kernel` and
  `CheckersSound.satWitness` of the verification model say exactly: the Lean kernel
  accepted a proof of the concrete proposition.
* `postGoal_statements` — the composition with the translation: if the translated closure
  satisfies the premises of `Translate.translate_dag_sound` and the goal holds, then on
  every database with all declared columns that conforms to the declarations and whose
  value model is admissible, every successful run of the **resolved statements** gives a
  target table that satisfies the statement.

Not established here: that the translation of a run satisfies the premises of
`translate_dag_sound` (a theorem about `Translate.step`, stated elsewhere), and
everything the translation itself places in its trust boundary.
-/

namespace Flowtract.Verify

open Flowtract.Sql Flowtract.Pipeline

/-! ## The elaboration of a run -/

/-- A library extended by premises the run states itself: a reference among the premises
means that premise; every other reference means what the library says.

意味: 要件ライブラリに、実行が自分で置く前提（参照と定義の組）を加えたもの。前提の一覧にある参照は
その前提を、それ以外の参照はライブラリの定義を指す。 -/
def withPremises (L : ReqLib) (ps : List ((String × Digest) × AssumptionDef)) : ReqLib :=
  { req := L.req
    assume := fun a =>
      match ps.find? (·.1 == a) with
      | some p => some p.2
      | none => L.assume a }

/-- The schema premises of a model, each under the reference `ref` gives its table.

意味: モデルの外部入力テーブルごとのスキーマの前提を、参照（`ref` が決める名前と識別値）と組に
したもの。 -/
def schemaPremises (ref : Schema.Table → String × Digest) (m : Model) :
    List ((String × Digest) × AssumptionDef) :=
  m.inputs.map fun t => (ref t, schemaAssumption t)

/-- The node definitions of a model under the digests of a closure: the `i`-th digest
means the `i`-th node.

意味: 依存閉包の識別（ノード名と定義の識別値の並び）のもとで、識別値からモデルのノードの定義を引く
対応。並びの同じ位置のノードの定義を返す。 -/
def resolveOf (closure : List (String × Digest)) (m : Model) :
    Digest → Option (NodeProgram Query) :=
  fun d => ((closure.zip m.nodes).find? (·.1.2 == d)).map (·.2.2)

/-- **The elaboration of a run**: what the digests of the verification model mean in this
run. The functions are those of the core registry, in the execution context `ctx`; a node
digest means the node of the model at its position in the closure; a statement or
assumption reference means what the library `L` of the project says, and the reference of
a schema premise means that premise.

意味: 1 回の実行の「信頼される翻訳」。検証のモデルの識別値が、この実行で何を意味するかを定める。
関数は中核のレジストリ（実行時の文脈は `ctx`）、ノードの識別値はモデルのその位置のノードの定義、
要件の文と前提の参照はプロジェクトのライブラリ `L` の定義、スキーマの前提の参照はその前提。

例: `mart.valid_orders` の実行で、識別値 `a37b…` はそのクエリを、`schema:raw.orders` は `raw.orders` の
スキーマの前提を意味する。 -/
def Model.elab (m : Model) (ctx : Ctx) (closure : List (String × Digest))
    (ref : Schema.Table → String × Digest) (L : ReqLib) : Elab :=
  { env := coreEnv ctx
    consistent := core_consistent
    resolve := resolveOf closure m
    lib := withPremises L (schemaPremises ref m) }

/-! ## The goal of the verification model is the concrete goal -/

/-- **`Goal.denote` of a postcondition goal is the partial correctness of the model.**
When the elaboration resolves the statement of the goal to `rd`, its closure to the nodes
of `m`, and its assumptions to exactly the admissible inputs of `m` and `as`, the goal
means: every successful result of the model on an admissible input satisfies `rd`.

**検証のモデルの事後条件の証明目標は、モデルの部分正当性である。** 翻訳が、目標の文を `rd` に、
依存閉包を `m` のノードに、前提を「`m` と `as` が対象にする入力」に解決するとき、目標が主張するのは
「対象にするどの入力でも、モデルの成功した結果は `rd` の条件を満たす」ことである。

変数:
* `E` — 信頼される翻訳。例: `mart.valid_orders` の実行の翻訳
* `ctx` — その実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `m` — 形式モデル。例: `mart.valid_orders` のモデル
* `g` — 検証のモデルの証明目標。例: 文 `d1`、前提 `schema:raw.orders` の事後条件の目標
* `rd` — 文の定義。例: 「金額はすべて正」
* `as` — 前提の定義の並び。例: 前提なし
* `db` — 入力のデータベース。例: `raw.orders` に 3 行 -/
theorem denote_post_iff (E : Elab) (ctx : Ctx) (m : Model) (g : Goal) (rd : ReqDef)
    (as : List AssumptionDef) (henv : E.env = coreEnv ctx) (hk : g.kind = .post)
    (hreq : E.lib.req g.statement = some rd) (ht : rd.target = g.target)
    (hm : m.target = g.target) (hres : pipelineNodes E.resolve g.impl.closure = some m.nodes)
    (hadm : ∀ db, asDenote E g.assumptions db ↔ Admissible m as db) :
    g.denote E ↔ PartialCorrect (modelSem ctx m) ⟨Admissible m as, rd.post, false⟩ := by
  have hsem : versionSem E g.impl g.target = some (modelSem ctx m) := by
    simp [versionSem, hres, modelSem, henv, hm]
  have hA : asDenote E g.assumptions = Admissible m as := funext fun db => propext (hadm db)
  unfold Goal.denote
  rw [hk]
  constructor
  · rintro ⟨rd', sem, h1, -, h3, h4⟩
    rw [hreq] at h1
    cases h1
    rw [hsem] at h3
    cases h3
    rw [hA] at h4
    exact h4
  · intro h
    exact ⟨rd, modelSem ctx m, hreq, ht, hsem, hA ▸ h⟩

/-- **`Goal.denote` of a success goal is the total success of the model.** The same as
`denote_post_iff`, for the kind "success".

**検証のモデルの成功の保証の証明目標は、モデルが必ず成功することである。** `denote_post_iff` と同じ
対応を、種類が成功の保証の目標について述べる。

変数は `denote_post_iff` と同じ。 -/
theorem denote_success_iff (E : Elab) (ctx : Ctx) (m : Model) (g : Goal) (rd : ReqDef)
    (as : List AssumptionDef) (henv : E.env = coreEnv ctx) (hk : g.kind = .success)
    (hreq : E.lib.req g.statement = some rd) (ht : rd.target = g.target)
    (hm : m.target = g.target) (hres : pipelineNodes E.resolve g.impl.closure = some m.nodes)
    (hadm : ∀ db, asDenote E g.assumptions db ↔ Admissible m as db) :
    g.denote E ↔ TotalSuccess (modelSem ctx m) ⟨Admissible m as, rd.post, true⟩ := by
  have hsem : versionSem E g.impl g.target = some (modelSem ctx m) := by
    simp [versionSem, hres, modelSem, henv, hm]
  have hA : asDenote E g.assumptions = Admissible m as := funext fun db => propext (hadm db)
  unfold Goal.denote
  rw [hk]
  constructor
  · rintro ⟨rd', sem, h1, -, h3, h4⟩
    rw [hreq] at h1
    cases h1
    rw [hsem] at h3
    cases h3
    rw [hA] at h4
    exact h4
  · intro h
    exact ⟨rd, modelSem ctx m, hreq, ht, hsem, hA ▸ h⟩

/-! ## The assumptions of a goal are the admissible inputs -/

/-- References that a library resolves to the definitions of a list, position by
position. -/
theorem resolved_holds (assume : String × Digest → Option AssumptionDef) (db : Database) :
    ∀ (user : AssumptionSet) (as : List AssumptionDef), user.map assume = as.map some →
      ((∀ a ∈ user, ∃ d, assume a = some d ∧ d.holds db) ↔ ∀ d ∈ as, d.holds db)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: user, d :: as, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := resolved_holds assume db user as h.2
    simp only [List.mem_cons, forall_eq_or_imp, h.1, Option.some.injEq, exists_eq_left', ih]

/-- **The assumptions of a goal of a run mean exactly the admissible inputs.** The schema
premises of the model followed by references that the library resolves to the
definitions `as` are satisfied by a database exactly when the database conforms to the
declarations and satisfies every definition of `as`. Premises: different input tables
have different references (`hinj`), and no listed reference is the reference of a schema
premise (`hdisj`); the run checks both.

**実行の証明目標の前提は、「対象にする入力」と同じ条件である。** モデルのスキーマの前提の参照と、
ライブラリが定義 `as` に解決する参照を並べた前提の集合が満たされるのは、データベースが宣言に合い、
`as` のどの定義も成り立つとき、かつそのときに限る。前提: 違う入力テーブルは違う参照を持ち（`hinj`）、
並べた参照はどれもスキーマの前提の参照ではない（`hdisj`）。実行は、この 2 つを確かめる。

変数:
* `m` — 形式モデル。例: 入力が `raw.orders` のモデル
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `closure` — 依存閉包の識別。例: （`mart.valid_orders`、`a37b…`）
* `ref` — 入力テーブルから、そのスキーマの前提の参照。例: `raw.orders` から（`schema:raw.orders`、`sha256:66…`）
* `L` — プロジェクトのライブラリ。例: `Shop.ordersUnique` の定義を持つライブラリ
* `user` — 並べた前提の参照。例: （`Shop.ordersUnique`、`sha256:5c…`）
* `as` — その定義。例: 「`order_id` は重複しない」
* `db` — 入力のデータベース。例: `raw.orders` に 3 行 -/
theorem asDenote_premises (m : Model) (ctx : Ctx) (closure : List (String × Digest))
    (ref : Schema.Table → String × Digest) (L : ReqLib)
    (hinj : ∀ t ∈ m.inputs, ∀ t' ∈ m.inputs, ref t = ref t' → t = t')
    (user : AssumptionSet) (as : List AssumptionDef)
    (hdisj : ∀ a ∈ user, a ∉ m.inputs.map ref)
    (huser : user.map L.assume = as.map some) (db : Database) :
    asDenote (m.elab ctx closure ref L) (m.inputs.map ref ++ user) db ↔ Admissible m as db := by
  have hschema : ∀ t ∈ m.inputs,
      (withPremises L (schemaPremises ref m)).assume (ref t) = some (schemaAssumption t) := by
    intro t ht
    simp only [withPremises, schemaPremises]
    cases hf : (m.inputs.map fun t => (ref t, schemaAssumption t)).find? (·.1 == ref t) with
    | none =>
      have := List.find?_eq_none.1 hf (ref t, schemaAssumption t) (List.mem_map.2 ⟨t, ht, rfl⟩)
      simp at this
    | some p =>
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
      have hr : ref t' = ref t := by simpa using List.find?_some hf
      rw [hinj t' ht' t ht hr]
  have huserAssume : ∀ a ∈ user, (withPremises L (schemaPremises ref m)).assume a = L.assume a := by
    intro a ha
    simp only [withPremises, schemaPremises]
    cases hf : (m.inputs.map fun t => (ref t, schemaAssumption t)).find? (·.1 == a) with
    | none => rfl
    | some p =>
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
      have hr : ref t' = a := by simpa using List.find?_some hf
      exact absurd (List.mem_map.2 ⟨t', ht', hr⟩) (hdisj a ha)
  have hU := resolved_holds L.assume db user as huser
  unfold asDenote Admissible inputsConform
  simp only [Model.elab, List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, hU.1 fun a ha => ?_⟩
    · obtain ⟨d, hd, hh⟩ := h (ref t) (Or.inl ⟨t, ht, rfl⟩)
      rw [hschema t ht] at hd
      cases hd
      exact hh
    · obtain ⟨d, hd, hh⟩ := h a (Or.inr ha)
      rw [huserAssume a ha] at hd
      exact ⟨d, hd, hh⟩
  · rintro ⟨hs, hu⟩ a (⟨t, ht, rfl⟩ | ha)
    · exact ⟨schemaAssumption t, hschema t ht, hs t ht⟩
    · obtain ⟨d, hd, hh⟩ := hU.2 hu a ha
      exact ⟨d, (huserAssume a ha).trans hd, hh⟩

/-! ## The three bridges, as the run uses them -/

/-- What the run establishes about a goal before it asks the kernel: the statement is
defined with the target of the model, the closure resolves to the nodes of the model, the
references of the input tables are pairwise different, and the listed assumptions resolve
to definitions and are not schema premises.

意味: 実行が、カーネルに問う前に確かめていること。目標の文がライブラリにあって対象がモデルの対象で
あること、依存閉包の識別がモデルのノードに解決されること、入力テーブルの参照が互いに異なること、
並べた前提が定義に解決され、スキーマの前提の参照と重ならないこと。 -/
structure Resolves (m : Model) (closure : List (String × Digest))
    (ref : Schema.Table → String × Digest) (L : ReqLib) (statement : Digest) (rd : ReqDef)
    (user : AssumptionSet) (as : List AssumptionDef) : Prop where
  statement : L.req statement = some rd
  target : rd.target = m.target
  nodes : pipelineNodes (resolveOf closure m) closure = some m.nodes
  inputs : ∀ t ∈ m.inputs, ∀ t' ∈ m.inputs, ref t = ref t' → t = t'
  disjoint : ∀ a ∈ user, a ∉ m.inputs.map ref
  assumptions : user.map L.assume = as.map some

/-- **The postcondition goal of a run, in every execution context, is `postGoal`.** For
the goal the run generates for a proposition — the statement `statement`, the closure of
the model, the schema premises and the listed assumptions — `Goal.denote` holds in the
elaboration of every execution context exactly when `postGoal m rd as` holds. So a kernel
check of a theorem of type `postGoal m rd as` is a check of the goal of the verification
model, and nothing else.

**実行の事後条件の証明目標が、どの実行時の文脈でも成り立つことは、`postGoal` と同じである。**
実行が命題について生成する目標（文、モデルの依存閉包、スキーマの前提と並べた前提）は、どの実行時の
文脈の翻訳のもとでも成り立つとき、かつそのときに限り、`postGoal m rd as` が成り立つ。したがって、
型が `postGoal m rd as` である定理をカーネルが受理することは、検証のモデルの証明目標を確かめる
ことそのものである。

変数:
* `m` — 形式モデル。例: `mart.valid_orders` のモデル
* `closure` — 依存閉包の識別。例: （`mart.valid_orders`、`a37b…`）
* `ref` — 入力テーブルから、スキーマの前提の参照。例: `raw.orders` から `schema:raw.orders`
* `L` — プロジェクトのライブラリ。例: `Shop.amountsPositive` の定義を持つライブラリ
* `g` — 検証のモデルの証明目標。例: 文 `d1` の事後条件の目標
* `rd` — 文の定義。例: 「金額はすべて正」
* `user` — 並べた前提の参照。例: なし
* `as` — その定義。例: なし
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC) -/
theorem goal_post_iff (m : Model) (closure : List (String × Digest))
    (ref : Schema.Table → String × Digest) (L : ReqLib) (g : Goal) (rd : ReqDef)
    (user : AssumptionSet) (as : List AssumptionDef)
    (hr : Resolves m closure ref L g.statement rd user as)
    (hk : g.kind = .post) (ht : g.target = m.target) (hc : g.impl.closure = closure)
    (ha : g.assumptions = m.inputs.map ref ++ user) :
    (∀ ctx, g.denote (m.elab ctx closure ref L)) ↔ postGoal m rd as := by
  have key : ∀ ctx, g.denote (m.elab ctx closure ref L) ↔
      PartialCorrect (modelSem ctx m) ⟨Admissible m as, rd.post, false⟩ := fun ctx =>
    denote_post_iff (m.elab ctx closure ref L) ctx m g rd as rfl hk hr.statement
      (hr.target.trans ht.symm) ht.symm (by rw [hc]; exact hr.nodes)
      (fun db => by
        rw [ha]
        exact asDenote_premises m ctx closure ref L hr.inputs user as hr.disjoint hr.assumptions db)
  exact ⟨fun h ctx => (key ctx).1 (h ctx), fun h ctx => (key ctx).2 (h ctx)⟩

/-- **The success goal of a run, in every execution context, is `successGoal`.**

**実行の成功の保証の証明目標が、どの実行時の文脈でも成り立つことは、`successGoal` と同じである。**

変数は `goal_post_iff` と同じ。 -/
theorem goal_success_iff (m : Model) (closure : List (String × Digest))
    (ref : Schema.Table → String × Digest) (L : ReqLib) (g : Goal) (rd : ReqDef)
    (user : AssumptionSet) (as : List AssumptionDef)
    (hr : Resolves m closure ref L g.statement rd user as)
    (hk : g.kind = .success) (ht : g.target = m.target) (hc : g.impl.closure = closure)
    (ha : g.assumptions = m.inputs.map ref ++ user) :
    (∀ ctx, g.denote (m.elab ctx closure ref L)) ↔ successGoal m rd as := by
  have key : ∀ ctx, g.denote (m.elab ctx closure ref L) ↔
      TotalSuccess (modelSem ctx m) ⟨Admissible m as, rd.post, true⟩ := fun ctx =>
    denote_success_iff (m.elab ctx closure ref L) ctx m g rd as rfl hk hr.statement
      (hr.target.trans ht.symm) ht.symm (by rw [hc]; exact hr.nodes)
      (fun db => by
        rw [ha]
        exact asDenote_premises m ctx closure ref L hr.inputs user as hr.disjoint hr.assumptions db)
  exact ⟨fun h ctx => (key ctx).1 (h ctx), fun h ctx => (key ctx).2 (h ctx)⟩

/-- **Satisfiability in the verification model is `satGoal`.** The schema premises
together with the listed assumptions are satisfiable in the sense of the verification
model (`satDenote`) exactly when `satGoal m as` holds. The execution context plays no
part.

**検証のモデルでの充足可能性は、`satGoal` と同じである。** スキーマの前提と並べた前提が、検証の
モデルの意味で同時に成り立ちうる（`satDenote`）のは、`satGoal m as` が成り立つとき、かつそのときに
限る。実行時の文脈には依らない。

変数:
* `m` — 形式モデル。例: 入力が `raw.orders` のモデル
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `closure` — 依存閉包の識別。例: （`mart.valid_orders`、`a37b…`）
* `ref` — 入力テーブルから、スキーマの前提の参照。例: `raw.orders` から `schema:raw.orders`
* `L` — プロジェクトのライブラリ。例: `Shop.ordersUnique` の定義を持つライブラリ
* `user` — 並べた前提の参照。例: （`Shop.ordersUnique`、`sha256:5c…`）
* `as` — その定義。例: 「`order_id` は重複しない」 -/
theorem sat_iff (m : Model) (ctx : Ctx) (closure : List (String × Digest))
    (ref : Schema.Table → String × Digest) (L : ReqLib)
    (hinj : ∀ t ∈ m.inputs, ∀ t' ∈ m.inputs, ref t = ref t' → t = t')
    (user : AssumptionSet) (as : List AssumptionDef)
    (hdisj : ∀ a ∈ user, a ∉ m.inputs.map ref)
    (huser : user.map L.assume = as.map some) :
    satDenote (m.elab ctx closure ref L) (m.inputs.map ref ++ user) ↔ satGoal m as := by
  unfold satDenote satGoal
  exact exists_congr fun db => asDenote_premises m ctx closure ref L hinj user as hdisj huser db

/-! ## Composition with the translation -/

section Statements

open Flowtract.Translate Flowtract.Resolved

variable {U : Type}

/-- **A proved goal speaks about the resolved statements.** Let a closure of create-only
nodes be translated as `Translate.translate_dag_sound` requires (the names of sources and
nodes pairwise different, every node converted against the declared sources and the
derived tables of the nodes before it, the model well typed as a whole), and let the
postcondition goal hold for the model of the converted queries. Then, in every execution
context, on every database with all declared columns that conforms to the declarations
and whose value model is an admissible input, every successful run of the **resolved
statements** in dependency order gives a target table that satisfies the statement.

The premises about the translation are hypotheses here; that the answer of
`Translate.step` satisfies them is a separate theorem. That the resolved statements, run
in this way, are what the framework and BigQuery do is a trust boundary of the
translation.

**証明された目標は、解決済みの文の実行について述べている。** 全件置換のノードだけの依存閉包が、
`Translate.translate_dag_sound` の前提（入力とノードの名前が互いに異なる、各ノードが宣言された入力と
前のノードの導出した列のもとで変換された、モデルの全体が型付けできる）を満たして変換されていて、
変換後のクエリのモデルについて事後条件の証明目標が成り立つとする。このとき、どの実行時の文脈でも、
宣言されたすべての列を持ち宣言に合っているデータベースで、その値のモデルが「対象にする入力」で
あるものについて、解決済みの文を依存の順に実行して成功したときの対象のテーブルは、要件の文の条件を
満たす。

変換についての前提は、ここでは仮定である（`Translate.step` の答えがそれを満たすことは、別の定理）。
解決済みの文のこの実行が、枠組みと BigQuery の実際の実行であることは、変換の信頼境界である。

変数:
* `sources` — 入力のテーブルの宣言。例: `raw.orders` の 6 列の宣言
* `items` — 変換したノードの並び（依存の順）。例: `mart.valid_orders`
* `target` — 対象のテーブルの名前。例: `mart.valid_orders`
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の定義の並び。例: 前提なし
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `t` — 解決済みの文の実行が成功して得た対象のテーブル。例: 2 行 -/
theorem postGoal_statements (sources : List Schema.Table) (items : List Item) (target : String)
    (rd : ReqDef) (as : List AssumptionDef)
    (hnd : (sources.map (·.table) ++ items.map (·.name)).Nodup)
    (htr : Translated sources items)
    (hty : (Pipeline.typeDag Registry.core (catalogOf sources) (model items)).isSome)
    (hgoal : postGoal ⟨target, sources, model items⟩ rd as)
    (ctx : Ctx) (db : FullDb U) (hdb : FullConforms sources db)
    (hadm : Admissible ⟨target, sources, model items⟩ as
      (erase (layoutOf (schemasAfter sources items)) db))
    (t : Table)
    (hrun : stmtsSem (coreEnv ctx) (layoutOf (schemasAfter sources items)) (stmts items) target db
      (.success t)) :
    rd.post (erase (layoutOf (schemasAfter sources items)) db) t := by
  have hsem := (translate_dag_sound (env := coreEnv ctx) core_consistent sources items target hnd
    htr hty db hdb (.success t)).1 hrun
  exact hgoal ctx _ t hadm hsem

end Statements

end Flowtract.Verify
