import Flowtract.Verify
import Flowtract.Verification

/-!
# Flowtract.Verify.Bridge — the concrete goal and the goal of the verification model

The verification model (`Flowtract.Verification`) decides on **identifications**: a goal
is a record of digests (`Goal`), and what it means is `Goal.denote E g` for a trusted
elaboration `E` that maps digests to mathematical objects. The proposition a proof is
checked against is the **concrete** one of `Flowtract.Verify` (`postGoal`, `successGoal`,
`satGoal`), whose meaning is the closure of tables and logical views
(`Pipeline.closureSem`).

`Goal.denote` is defined over closures of tables (`versionSem`: `Pipeline.dagSem` over
`Pipeline.nodeSem`); it has no notion of a logical view. This file states how the two
relate:

* `Model.elab` — the elaboration of a run: the core registry in an execution context, the
  node definitions of the model under the digests of the closure — **a logical view read
  as the table its query would create** (`Model.programs`) —, and the library of the
  project extended by the schema premises of the declared input tables.
* `denote_post_iff`, `denote_success_iff`, `goal_post_iff`, `goal_success_iff` — **for a
  model without logical views**: `Goal.denote` in every execution context is `postGoal`
  (`successGoal`). So for such a model the theorems of the verification model about
  `Goal.denote` are statements about the proposition the kernel checks.
* `asDenote_premises`, `sat_iff` — the assumption part, for every model: the schema
  premises together with the resolved assumptions are exactly `Admissible`, and
  `satDenote` is `satGoal`.

**For a model with a logical view, `Goal.denote` is not the meaning of the goal**: it
would read the view as a stored table. The meaning of the goal is then `postGoal`
(`successGoal`) itself, and what a verification of the run establishes is stated
directly in those terms (`Flowtract.Verify.Input.GoalHolds`, `established_goals`, and the
theorems of `Flowtract.Verify.EndToEnd`, which hold for every delivered model, with or
without views). The decisions of the verification model that do not concern meaning
(typing, identities, evidence, exit codes) use `Model.programs` for every model; the
typing of a closure of tables and views is by definition the typing of its programs
(`Pipeline.typeClosure`).

The composition with the translation (what a proved goal says about the resolved
statements of the run) is in `Flowtract.Verify.EndToEnd`.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql Flowtract.Pipeline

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
means the `i`-th node, as a table definition (`Model.programs`: a logical view is read as
the table its query would create — for typing and the dependency checks, not for the
meaning of a goal).

意味: 依存閉包の識別（ノード名と定義の識別値の並び）のもとで、識別値からモデルのノードの定義を引く
対応。並びの同じ位置のノードの、テーブルの定義としての形（`Model.programs`。論理ビューは、その
クエリによる全件置換の定義として見る。型付けと依存の検査のためで、目標の意味には使わない）を返す。 -/
def resolveOf (closure : List (String × Digest)) (m : Model) :
    Digest → Option (NodeProgram Query) :=
  fun d => ((closure.zip m.programs).find? (·.1.2 == d)).map (·.2.2)

/-- A model no node of which is a logical view is the closure of its table definitions. -/
theorem Model.nodes_asTables (m : Model) (h : ∀ x ∈ m.nodes, x.2.isView = false) :
    m.nodes = asTables m.programs := by
  unfold Model.programs asTables
  rw [List.map_map]
  suffices ∀ l : List (String × ClosureNode Query), (∀ x ∈ l, x.2.isView = false) →
      l = l.map ((fun x : String × NodeProgram Query => (x.1, ClosureNode.table x.2)) ∘
        fun x => (x.1, x.2.program)) from this _ h
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro hl
    obtain ⟨n, c⟩ := x
    have hrest := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    cases c with
    | table P =>
      exact congrArg ((n, ClosureNode.table P) :: ·) hrest
    | view q => exact absurd (hl _ List.mem_cons_self) (by simp [ClosureNode.isView])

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

/-- **`Goal.denote` of a postcondition goal is the partial correctness of a model without
logical views.** When the model has no logical view (`hns`: its nodes are the table
definitions `ns`) and the elaboration resolves the statement of the goal to `rd`, its
closure to `ns`, and its assumptions to exactly the admissible inputs of `m` and `as`,
the goal means: every successful result of the model on an admissible input satisfies
`rd`.

**論理ビューの無いモデルについて、検証のモデルの事後条件の証明目標は、モデルの部分正当性である。**
モデルに論理ビューが無く（`hns`: ノードはテーブルの定義 `ns` である）、翻訳が、目標の文を `rd` に、
依存閉包を `ns` に、前提を「`m` と `as` が対象にする入力」に解決するとき、目標が主張するのは
「対象にするどの入力でも、モデルの成功した結果は `rd` の条件を満たす」ことである。

変数:
* `E` — 信頼される翻訳。例: `mart.valid_orders` の実行の翻訳
* `ctx` — その実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `m` — 形式モデル（論理ビューなし）。例: `mart.valid_orders` のモデル
* `ns` — そのノードの、テーブルの定義としての並び。例: `mart.valid_orders` とそのクエリ
* `g` — 検証のモデルの証明目標。例: 文 `d1`、前提 `schema:raw.orders` の事後条件の目標
* `rd` — 文の定義。例: 「金額はすべて正」
* `as` — 前提の定義の並び。例: 前提なし
* `db` — 入力のデータベース。例: `raw.orders` に 3 行 -/
theorem denote_post_iff (E : Elab) (ctx : Ctx) (m : Model) (g : Goal) (rd : ReqDef)
    (as : List AssumptionDef) (henv : E.env = coreEnv ctx) (hk : g.kind = .post)
    (hreq : E.lib.req g.statement = some rd) (ht : rd.target = g.target)
    (hm : m.target = g.target) (ns : List (String × NodeProgram Query))
    (hns : m.nodes = asTables ns) (hres : pipelineNodes E.resolve g.impl.closure = some ns)
    (hadm : ∀ db, asDenote E g.assumptions db ↔ Admissible m as db) :
    g.denote E ↔ PartialCorrect (modelSem ctx m) ⟨Admissible m as, rd.post, false⟩ := by
  have hsem : versionSem E g.impl g.target = some (modelSem ctx m) := by
    simp [versionSem, hres, modelSem_asTables ctx m ns hns, henv, hm]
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

/-- **`Goal.denote` of a success goal is the total success of a model without logical
views.** The same as
`denote_post_iff`, for the kind "success".

**検証のモデルの成功の保証の証明目標は、モデルが必ず成功することである。** `denote_post_iff` と同じ
対応を、種類が成功の保証の目標について述べる。

変数は `denote_post_iff` と同じ。 -/
theorem denote_success_iff (E : Elab) (ctx : Ctx) (m : Model) (g : Goal) (rd : ReqDef)
    (as : List AssumptionDef) (henv : E.env = coreEnv ctx) (hk : g.kind = .success)
    (hreq : E.lib.req g.statement = some rd) (ht : rd.target = g.target)
    (hm : m.target = g.target) (ns : List (String × NodeProgram Query))
    (hns : m.nodes = asTables ns) (hres : pipelineNodes E.resolve g.impl.closure = some ns)
    (hadm : ∀ db, asDenote E g.assumptions db ↔ Admissible m as db) :
    g.denote E ↔ TotalSuccess (modelSem ctx m) ⟨Admissible m as, rd.post, true⟩ := by
  have hsem : versionSem E g.impl g.target = some (modelSem ctx m) := by
    simp [versionSem, hres, modelSem_asTables ctx m ns hns, henv, hm]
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
defined with the target of the model, the closure resolves to the nodes of the model (as
table definitions, `Model.programs`), the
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
  nodes : pipelineNodes (resolveOf closure m) closure = some m.programs
  inputs : ∀ t ∈ m.inputs, ∀ t' ∈ m.inputs, ref t = ref t' → t = t'
  disjoint : ∀ a ∈ user, a ∉ m.inputs.map ref
  assumptions : user.map L.assume = as.map some

/-- 題名: 論理ビューの無いモデルで文と前提が解決されるなら、生成した事後条件の目標がどの実行時の文脈でも成り立つことは、モデルの事後条件の目標と同値

**For a model without logical views, the postcondition goal of a run, in every
execution context, is `postGoal`.** (`hv`: no node of the model is a logical view. With a
view, `Goal.denote` would read it as a stored table; the meaning of the goal is then
`postGoal` itself.) For
the goal the run generates for a proposition — the statement `statement`, the closure of
the model, the schema premises and the listed assumptions — `Goal.denote` holds in the
elaboration of every execution context exactly when `postGoal m rd as` holds. So a kernel
check of a theorem of type `postGoal m rd as` is a check of the goal of the verification
model, and nothing else.

**論理ビューの無いモデルについて、実行の事後条件の証明目標が、どの実行時の文脈でも成り立つことは、
`postGoal` と同じである。**（`hv`: モデルのどのノードも論理ビューでない。論理ビューがあるモデルでは、
`Goal.denote` はビューを保持されたテーブルとして読むので、目標の意味は `postGoal` そのものである。）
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
    (hv : ∀ x ∈ m.nodes, x.2.isView = false)
    (hk : g.kind = .post) (ht : g.target = m.target) (hc : g.impl.closure = closure)
    (ha : g.assumptions = m.inputs.map ref ++ user) :
    (∀ ctx, g.denote (m.elab ctx closure ref L)) ↔ postGoal m rd as := by
  have key : ∀ ctx, g.denote (m.elab ctx closure ref L) ↔
      PartialCorrect (modelSem ctx m) ⟨Admissible m as, rd.post, false⟩ := fun ctx =>
    denote_post_iff (m.elab ctx closure ref L) ctx m g rd as rfl hk hr.statement
      (hr.target.trans ht.symm) ht.symm m.programs (m.nodes_asTables hv)
      (by rw [hc]; exact hr.nodes)
      (fun db => by
        rw [ha]
        exact asDenote_premises m ctx closure ref L hr.inputs user as hr.disjoint hr.assumptions db)
  exact ⟨fun h ctx => (key ctx).1 (h ctx), fun h ctx => (key ctx).2 (h ctx)⟩

/-- 題名: 論理ビューの無いモデルで文と前提が解決されるなら、生成した成功の保証の目標がどの実行時の文脈でも成り立つことは、モデルの成功の保証の目標と同値

**For a model without logical views, the success goal of a run, in every execution
context, is `successGoal`.**

**論理ビューの無いモデルについて、実行の成功の保証の証明目標が、どの実行時の文脈でも成り立つことは、
`successGoal` と同じである。**

変数は `goal_post_iff` と同じ。 -/
theorem goal_success_iff (m : Model) (closure : List (String × Digest))
    (ref : Schema.Table → String × Digest) (L : ReqLib) (g : Goal) (rd : ReqDef)
    (user : AssumptionSet) (as : List AssumptionDef)
    (hr : Resolves m closure ref L g.statement rd user as)
    (hv : ∀ x ∈ m.nodes, x.2.isView = false)
    (hk : g.kind = .success) (ht : g.target = m.target) (hc : g.impl.closure = closure)
    (ha : g.assumptions = m.inputs.map ref ++ user) :
    (∀ ctx, g.denote (m.elab ctx closure ref L)) ↔ successGoal m rd as := by
  have key : ∀ ctx, g.denote (m.elab ctx closure ref L) ↔
      TotalSuccess (modelSem ctx m) ⟨Admissible m as, rd.post, true⟩ := fun ctx =>
    denote_success_iff (m.elab ctx closure ref L) ctx m g rd as rfl hk hr.statement
      (hr.target.trans ht.symm) ht.symm m.programs (m.nodes_asTables hv)
      (by rw [hc]; exact hr.nodes)
      (fun db => by
        rw [ha]
        exact asDenote_premises m ctx closure ref L hr.inputs user as hr.disjoint hr.assumptions db)
  exact ⟨fun h ctx => (key ctx).1 (h ctx), fun h ctx => (key ctx).2 (h ctx)⟩

/-- 題名: 入力テーブルの参照が互いに異なり、並べた前提の参照がそれらと重ならず、前提が解決されるなら、スキーマの前提と並べた前提の充足可能性は、モデルの充足可能性の目標と同値

**Satisfiability in the verification model is `satGoal`**, when the references of the
input tables are distinct, the references of the listed assumptions are none of them, and
the listed assumptions resolve to the definitions `as`. The schema premises
together with the listed assumptions are satisfiable in the sense of the verification
model (`satDenote`) exactly when `satGoal m as` holds. The execution context plays no
part.

**検証のモデルでの充足可能性は、`satGoal` と同じである**（入力テーブルの参照が互いに異なり、並べた前提の
参照がそのどれでもなく、並べた前提が定義 `as` に解決されるとき）。スキーマの前提と並べた前提が、検証の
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

end Flowtract.Verify
