import Flowtract.Verify

/-!
# Flowtract.Verify.Bridge — the concrete goal and the goal of the verification model

The verification model (`Flowtract.Verification`) decides on **identifications**: a goal is a record of
digests (`Goal`), and what it means is `Goal.denote E g` for a trusted elaboration `E`. The
proposition a proof is checked against is the **concrete** one of `Flowtract.Verify` (`postGoal`, `runGoal`,
`satGoal`). This file defines the elaboration of a run and proves that the two are the same statement, for every
model: with tables, with logical views, and with external calls under contracts.

* `Model.premises` — **every premise a run states itself**, each with a reference and an origin: the schema of
  every declared input table, the contract of every external call of the closure, and, where a query measures a
  size, the capacity of the execution environment. A premise that is not in this list and not named by the author
  is in no goal (`premises_iff`).
* `Model.outcomes` — the semantics of the model in a world: the outcomes of the runs in which the
  measured sizes fit.
* `goal_post_iff`, `goal_success_iff`, `sat_iff` — the bridges.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core Flowtract.Pipeline
open Flowtract.Translate (ContractDecl)

/-! ## The premises a run states itself -/

/-- 意味: 入力テーブルのスキーマの前提。条件は `schemaAssumption` と同じで、由来が入力スキーマである。 -/
def schemaPremise (t : Schema.Table) : Premise := { (schemaAssumption t).toPremise with origin := .inputSchema }

/-- The premise that external processing behaves as one contract says.

意味: 外部の処理が、契約の定数 `all` の中の、`c` が指す契約に従うこと。実際の処理が従うことは、外部で確認する。 -/
def contractPremise (all : List GoogleSql.Core.Contract) (c : ContractDecl) : Premise where
  origin := .contract
  tables := []
  pred E _ := ∀ x, all[c.index]? = some x → E.Conforms [x]

/-- **The premise on the capacity of the execution environment.** The goals speak about the runs in which every
measured size fits into INT64; as a premise on world and input it says that there is such a run.

意味: 実行環境の容量についての前提。閉包の問い合わせが測る大きさ（行数、行番号、長さ）が、どれも INT64 に収まる実行があること。
証明の対象になるのは、そのような実行である。エンジンの選び方によらずどの実行についても言えるには、
どの実行でも収まることが要り（`Closure.established` と `verified_run` の仮定）、外部で確かめるのはそのことである。桁あふれや 0 除算が起こらないことは、ここに含まれない。 -/
def Model.environmentPremise (m : Model) : Premise where
  origin := .environment
  tables := m.inputs.map (·.table)
  pred E db := ∃ st, ∀ k ∈ Closure.sizes m.nodes m.target, Closure.SizeFits E m.nodes m.target db st k

/-- 意味: 大きさの種類の名前。前提の参照と報告に使う。 -/
def sizeName : SizeKind → String
  | .count => "row count"
  | .rowNumber => "row number"
  | .length => "length"

/-- 意味: 契約の相手の名前。モデルを使う関数なら、モデルの名前も含む。 -/
def calleeName (f : Callee) : String := f.fn ++ ((f.model.map (" with model " ++ ·)).getD "")

/-- 意味: 契約の前提を指す参照。名前は `contract:` に相手の名前を続けたもの、識別値は、条項を含む契約の全体の識別値。 -/
def contractRef (c : ContractDecl) : String × Digest := ("contract:" ++ calleeName c.callee, c.digest)

/-- 意味: 実行環境の前提を指す参照。測られる大きさの種類を並べる。 -/
def Model.environmentRef (m : Model) : String × Digest :=
  ("environment:INT64", "sizes:" ++ ", ".intercalate ((Closure.sizes m.nodes m.target).map sizeName))

/-- 意味: 実行が自分で置く前提の参照の並び。入力テーブル、契約、実行環境の順。 -/
def Model.premiseRefs (m : Model) (ref : Schema.Table → String × Digest) : AssumptionSet :=
  m.inputs.map ref ++ m.contracts.map contractRef ++ if Closure.sizes m.nodes m.target = [] then [] else [m.environmentRef]

/-- **Every premise the run states itself**, under its reference. `ref` gives the reference of an input table.

意味: 実行が自分で置く前提のすべて。入力テーブルのスキーマ、閉包が呼ぶ相手の契約、大きさを測る処理があれば実行環境の容量。
作成者の前提は含まない。 -/
def Model.premises (m : Model) (ref : Schema.Table → String × Digest) (all : List GoogleSql.Core.Contract) :
    List ((String × Digest) × Premise) :=
  m.inputs.map (fun t => (ref t, schemaPremise t)) ++ m.contracts.map (fun c => (contractRef c, contractPremise all c)) ++
    if Closure.sizes m.nodes m.target = [] then [] else [(m.environmentRef, m.environmentPremise)]

theorem Model.premises_refs (m : Model) (ref : Schema.Table → String × Digest) (all : List GoogleSql.Core.Contract) :
    (m.premises ref all).map (·.1) = m.premiseRefs ref := by
  unfold Model.premises Model.premiseRefs
  split <;> simp [Function.comp_def]

/-- **The definitions of the project a verification speaks about**: its statements and assumptions, its constant of contracts and
its constant of the declared schemas.

意味: 検証が参照する、プロジェクトの定義の全体。要件の文と前提のライブラリに、契約の定数と、外部入力テーブルの宣言の定数を加えたもの。契約が無ければ、契約は空。 -/
structure Project extends ReqLib where
  contracts : List GoogleSql.Core.Contract
  schemas : List Schema.Table

/-- A library extended by premises the run states itself: a reference among the premises
means that premise; every other reference means what the library says.

意味: 要件ライブラリに、実行が自分で置く前提を加えたもの。前提の一覧にある参照はその前提を、それ以外の参照はライブラリの定義を
指す。 -/
def withPremises (L : ReqLib) (ps : List ((String × Digest) × Premise)) : ReqLib :=
  { req := L.req
    assume := fun a =>
      match ps.find? (·.1 == a) with
      | some p => some p.2
      | none => L.assume a }

/-! ## The elaboration of a run -/

/-- 意味: 閉包のノードを、更新の方式と文の組として見たもの。どのノードも全件置換である。型付けと依存の検査に使い、目標の意味には
使わない。 -/
def Model.programs (m : Model) : List (String × NodeProgram Statement) :=
  m.nodes.map fun x => (x.1, .table (match x.2 with | .view q cols | .table q cols => ⟨q, cols⟩))

/-- The node definitions of a model under the digests of a closure.

意味: 依存閉包の識別のもとで、識別値からモデルのノードの定義を引く対応。 -/
def resolveOf (closure : List (String × Digest)) (m : Model) : Digest → Option (NodeProgram Statement) :=
  fun d => ((closure.zip m.programs).find? (·.1.2 == d)).map (·.2.2)

/-- 意味: 世界 `E` での、モデルの意味。測られる大きさが収まる実行について、成功しうるなら結果の行、起こりうるエラーがあるなら
失敗。 -/
def Model.outcomes (m : Model) (E : RunWorld) : Semantics Database Table := fun db o =>
  ∃ st, (∀ k ∈ Closure.sizes m.nodes m.target, Closure.SizeFits E m.nodes m.target db st k) ∧
    match o with
    | .success t => (m.run E db st).ok = true ∧ (m.run E db st).rows = t
    | .failure => (m.run E db st).errs ≠ []
    | .divergence => False

/-- **The elaboration of a run**: what the digests of the verification model mean in this run.

意味: 1 回の実行の「信頼される翻訳」。実装の版はモデルを、ノードの識別値はモデルのその位置のノードを、要件の文と作成者の前提の
参照はプロジェクトのライブラリ `L` の定義を、実行が自分で置く前提の参照はその前提を意味する。 -/
def Model.elab (m : Model) (closure : List (String × Digest)) (ref : Schema.Table → String × Digest) (L : Project) : Elab where
  sem E _ _ := some (m.outcomes E)
  resolve := resolveOf closure m
  lib := withPremises L.toReqLib (m.premises ref L.contracts)

/-! ## The premises are exactly the hypotheses of the goals -/

section
variable {m : Model} {ref : Schema.Table → String × Digest} {L : Project} {db : Database} {E : RunWorld}

theorem schemaPremise_holds (t : Schema.Table) : (schemaPremise t).holds E db ↔ (schemaAssumption t).holds db := Iff.rfl

theorem conforms_iff : E.Conforms (m.contractsOf L.contracts) ↔ ∀ c ∈ m.contracts, (contractPremise L.contracts c).holds E db := by
  simp only [Premise.holds, contractPremise, List.not_mem_nil, false_imp_iff, implies_true, true_and]
  constructor
  · intro h c hc x hx n
    exact fun y hy => h n y (List.mem_singleton.1 hy ▸ List.mem_filterMap.2 ⟨c, hc, hx⟩)
  · intro h n x hx
    obtain ⟨c, hc, hx⟩ := List.mem_filterMap.1 hx
    exact h c hc x hx n x (List.mem_singleton.2 rfl)

theorem environment_holds (hw : Closure.WellTyped (m.decls L.contracts) m.nodes) : m.environmentPremise.holds E db ↔
    ∃ st, ∀ k ∈ Closure.sizes m.nodes m.target, Closure.SizeFits E m.nodes m.target db st k := by
  simp only [Premise.holds, Model.environmentPremise, List.not_mem_nil, false_imp_iff, implies_true, true_and]
  have he : ∀ n, ((m.decls L.contracts).tables n).isSome → restrictTo db (m.inputs.map (·.table)) n = db n := by
    intro n hn
    simp only [Model.decls, Option.isSome_map, List.find?_isSome, decide_eq_true_eq] at hn
    obtain ⟨t, ht, rfl⟩ := hn
    simp [restrictTo, List.mem_map_of_mem ht]
  exact exists_congr fun st => forall_congr' fun k => forall_congr' fun _ =>
    ⟨Closure.sizeFits_congr hw.reads fun n hn => (he n hn).symm, Closure.sizeFits_congr hw.reads he⟩

/-- References that a library resolves to the author's definitions of a list, position by position. -/
theorem resolved_holds (assume : String × Digest → Option Premise) (E : RunWorld) (db : Database) :
    ∀ (user : AssumptionSet) (as : List AssumptionDef), user.map assume = as.map (some ·.toPremise) →
      ((∀ a ∈ user, ∃ d, assume a = some d ∧ d.holds E db) ↔ ∀ d ∈ as, d.holds db)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: user, d :: as, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := resolved_holds assume E db user as h.2
    simp only [List.mem_cons, forall_eq_or_imp, h.1, Option.some.injEq, exists_eq_left', ih, AssumptionDef.toPremise_holds]

/-- What a run establishes about the references of a goal before it asks the kernel.

意味: 実行が、カーネルに問う前に、参照について確かめていること。閉包に型が付くこと、実行が自分で置く前提の参照が互いに異なること、
作成者の前提の参照がそれらと重ならず、定義に解決されること。 -/
structure Resolves (m : Model) (ref : Schema.Table → String × Digest) (L : Project)
    (user : AssumptionSet) (as : List AssumptionDef) : Prop where
  typed : Closure.WellTyped (m.decls L.contracts) m.nodes
  distinct : (m.premiseRefs ref).Nodup
  disjoint : ∀ a ∈ user, a ∉ m.premiseRefs ref
  assumptions : user.map L.assume = as.map (some ·.toPremise)

/-- 意味: 実行が自分で置く前提の参照に、作成者の前提の参照 `user` を続けた、目標の前提の並び。 -/
def Model.allRefs (m : Model) (ref : Schema.Table → String × Digest) (user : AssumptionSet) :
    AssumptionSet := m.premiseRefs ref ++ user

theorem find_ref {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → ∀ p ∈ l, l.find? (·.1 == p.1) = some p
  | [], _, _, h => nomatch h
  | q :: l, hn, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · have : (q.1 == p.1) = false := by
        simpa using fun he : q.1 = p.1 => hn.1 (he ▸ List.mem_map_of_mem hp)
      rw [List.find?_cons, this]
      exact find_ref hn.2 p hp

/-- 題名: 目標の前提の一覧が成り立つことは、契約、入力の宣言、作成者の前提、実行環境の前提がすべて成り立つことと同じである

**The listed premises are the hypotheses of the goals, no more and no less.** Nothing that a goal takes
as a premise is missing from the list, whatever its origin.

変数:
* `user` — 作成者の前提の参照。例: （`Shop.ordersUnique`、`sha256:5c…`）
* `as` — その定義。例: 「`order_id` は重複しない」 -/
theorem premises_iff {closure : List (String × Digest)} {user : AssumptionSet} {as : List AssumptionDef} (h : Resolves m ref L user as) :
    asDenote (m.elab closure ref L) (m.allRefs ref user) E db ↔
      E.Conforms (m.contractsOf L.contracts) ∧ Admissible m as db ∧
        ∃ st, ∀ k ∈ Closure.sizes m.nodes m.target, Closure.SizeFits E m.nodes m.target db st k := by
  have h1 : ∀ p ∈ m.premises ref L.contracts, (m.elab closure ref L).lib.assume p.1 = some p.2 := fun p hp => by
    simp only [Model.elab, withPremises, find_ref (m.premises_refs ref L.contracts ▸ h.distinct) p hp]
  have h2 : ∀ a ∈ user, (m.elab closure ref L).lib.assume a = L.assume a := fun a ha => by
    simp only [Model.elab, withPremises]
    cases hf : (m.premises ref L.contracts).find? (·.1 == a) with
    | none => rfl
    | some p =>
      have : p.1 = a := by simpa using List.find?_some hf
      exact absurd (m.premises_refs ref L.contracts ▸ this ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf)) (h.disjoint a ha)
  have hp : (∀ p ∈ m.premises ref L.contracts, p.2.holds E db) ↔ inputsConform m db ∧ E.Conforms (m.contractsOf L.contracts) ∧
      ∃ st, ∀ k ∈ Closure.sizes m.nodes m.target, Closure.SizeFits E m.nodes m.target db st k := by
    simp only [Model.premises, List.mem_append, or_imp, forall_and, List.forall_mem_map, schemaPremise_holds, conforms_iff (db := db), and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    split
    · rename_i hs; simp only [hs, List.not_mem_nil, false_imp_iff, implies_true, true_iff]; exact ⟨fun _ => {}, trivial⟩
    · simp [environment_holds h.typed]
  have hu : (∀ a ∈ user, ∃ d, (m.elab closure ref L).lib.assume a = some d ∧ d.holds E db) ↔ ∀ d ∈ as, d.holds db := by
    rw [← resolved_holds L.assume E db user as h.assumptions]
    exact forall_congr' fun a => forall_congr' fun ha => by rw [h2 a ha]
  have hm : (∀ a ∈ m.premiseRefs ref, ∃ d, (m.elab closure ref L).lib.assume a = some d ∧ d.holds E db) ↔
      ∀ p ∈ m.premises ref L.contracts, p.2.holds E db := by
    rw [← m.premises_refs ref L.contracts, List.forall_mem_map]
    exact forall_congr' fun p => forall_congr' fun hp => by rw [h1 p hp]; simp
  unfold asDenote Model.allRefs Admissible
  simp only [List.mem_append, or_imp, forall_and]
  rw [hm, hp, hu]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨b, ⟨a, d⟩, c⟩
  · rintro ⟨b, ⟨a, d⟩, c⟩; exact ⟨⟨a, b, c⟩, d⟩

/-! ## The bridges -/

variable {closure : List (String × Digest)} {user : AssumptionSet} {as : List AssumptionDef} {g : Goal} {rd : ReqDef}

/-- 題名: 実行が生成した事後条件の目標が成り立つことは、モデルの事後条件の目標が成り立つことと同じである

**The postcondition goal of a run is `postGoal`**, for every model, with logical views and external calls.

**実行の事後条件の証明目標は、`postGoal` と同じ命題である。** したがって、型が `postGoal m L.contracts rd as` である定理をカーネルが受理する
ことは、検証のモデルの証明目標を確かめることそのものである。

変数:
* `m` — 形式モデル。例: `mart.valid_orders` のモデル
* `L` — プロジェクトの定義。例: 契約の無いプロジェクト
* `g` — 検証のモデルの証明目標。例: 文 `d1` の事後条件の目標
* `rd` — 文の定義。例: 「金額はすべて正」
* `as` — 作成者の前提の定義。例: なし -/
theorem goal_post_iff (h : Resolves m ref L user as) (hs : L.req g.statement = some rd) (ht : rd.target = g.target)
    (hk : g.kind = .post) (ha : g.assumptions = m.allRefs ref user) :
    g.denote (m.elab closure ref L) ↔ postGoal m L.contracts rd as := by
  have he : g.denote (m.elab closure ref L) ↔ ∀ E, PartialCorrect (m.outcomes E)
      ⟨asDenote (m.elab closure ref L) (m.allRefs ref user) E, rd.post, false⟩ := by
    unfold Goal.denote
    rw [hk, ha]
    constructor
    · rintro ⟨rd', h1, -, h2⟩ E
      obtain ⟨sem, h3, h4⟩ := h2 E
      cases hs.symm.trans h1; cases h3; exact h4
    · exact fun h => ⟨rd, hs, ht, fun E => ⟨_, rfl, h E⟩⟩
  rw [he]
  constructor
  · intro hg E db st hr hok
    exact hg E db _ ((premises_iff h).2 ⟨hr.world, hr.input, st, hr.sizes⟩) ⟨st, hr.sizes, hok, rfl⟩
  · rintro hg E db t hadm ⟨st, hst, hok, rfl⟩
    obtain ⟨hw, hi, -⟩ := (premises_iff h).1 hadm
    exact hg E db st ⟨hw, hi, hst⟩ hok

/-- 題名: 実行が生成した成功の保証の目標が成り立つことは、モデルの正常実行の目標が成り立つことと同じである

**The success goal of a run is `runGoal`.** That a successful run exists is part of the goal of the verification model; it follows,
because the premise on the environment gives a run whose sizes fit.

変数は `goal_post_iff` と同じ。 -/
theorem goal_success_iff (h : Resolves m ref L user as) (hs : L.req g.statement = some rd) (ht : rd.target = g.target)
    (hk : g.kind = .success) (ha : g.assumptions = m.allRefs ref user) :
    g.denote (m.elab closure ref L) ↔ runGoal m L.contracts as := by
  have he : g.denote (m.elab closure ref L) ↔ ∀ E, TotalSuccess (m.outcomes E)
      ⟨asDenote (m.elab closure ref L) (m.allRefs ref user) E, rd.post, true⟩ := by
    unfold Goal.denote
    rw [hk, ha]
    constructor
    · rintro ⟨rd', h1, -, h2⟩ E
      obtain ⟨sem, h3, h4⟩ := h2 E
      cases hs.symm.trans h1; cases h3; exact h4
    · exact fun h => ⟨rd, hs, ht, fun E => ⟨_, rfl, h E⟩⟩
  rw [he]
  constructor
  · intro hg E db st hr
    false_or_by_contra
    rename_i hne
    obtain ⟨t, ht⟩ := (hg E db ((premises_iff h).2 ⟨hr.world, hr.input, st, hr.sizes⟩)).2 .failure ⟨st, hr.sizes, hne⟩
    cases ht
  · intro hg E db hadm
    obtain ⟨hw, hi, st, hst⟩ := (premises_iff h).1 hadm
    refine ⟨⟨_, st, hst, hg.ok ⟨hw, hi, hst⟩, rfl⟩, fun o ho => ?_⟩
    obtain ⟨st, hst, ho⟩ := ho
    cases o with
    | success t => exact ⟨t, rfl⟩
    | failure => exact absurd (hg E db st ⟨hw, hi, hst⟩) ho
    | divergence => exact ho.elim

/-- 題名: 検証のモデルでの前提の充足可能性は、モデルの充足可能性の目標と同じである

**Satisfiability in the verification model is `satGoal`**: one run meets every premise, whatever its origin.

変数は `goal_post_iff` と同じ。 -/
theorem sat_iff (h : Resolves m ref L user as) :
    satDenote (m.elab closure ref L) (m.allRefs ref user) ↔ satGoal m L.contracts as := by
  unfold satDenote satGoal
  refine exists_congr fun E => exists_congr fun db => (premises_iff h).trans ?_
  exact ⟨fun ⟨a, b, st, c⟩ => ⟨st, a, b, c⟩, fun ⟨st, a, b, c⟩ => ⟨a, b, st, c⟩⟩

end

end Flowtract.Verify
