import Flowtract.CoreBridge.Goals
import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.CoreBridge.Established — what the product establishes on the one-table model, on the core

The product proves normal execution under **all** assumptions of a requirement system and every
proposition under **its own**. `Bridge.established` starts from exactly these: from the goals and
the witness of the one-table model it gives `Core.Closure.Established` for every proposition, with
the column types written at the nodes and checked, and with a witness. No part of an established
verification of the old model is lost when the core takes its place.

Only this direction is stated. Read backwards, a goal of the core under all assumptions says less
about a proposition than the product's goal under its own (see `CoreBridge.Goals`).
-/

namespace Flowtract.GoogleSql.Bridge

open Flowtract.Pipeline Flowtract.Verify

/-! ## Types -/

theorem call_sig {f : FnRef} {o : Signature} {cols : List Core.SqlType} (h : Call f o) (as : List Expr)
    (ha : Core.Expr.types? [] cols (toExprs as) = some (o.params.map toType)) :
    (toExpr (.call f o as)).type? [] cols = some (toType o.ret) := by
  cases h <;>
    (unfold toExpr
     simp only [Core.Expr.type?, ha]
     try rfl)

mutual
theorem toExpr_type {s : Schema} : ∀ (e : Expr) {t : SqlType}, e.typeOf Registry.core s = some t →
    (toExpr e).type? [] (s.map toType) = some (toType t)
  | .col i, t, h => by
    unfold toExpr Core.Expr.type?
    simp only [List.getElem?_map]
    rw [show s[i]? = some t from h]; rfl
  | .lit u v, t, h => by
    simp only [Expr.typeOf] at h
    split at h
    · rename_i hv
      cases h
      unfold toExpr Core.Expr.type?
      exact ite_eq_left (toValue_typed.2 hv)
    · cases h
  | .call f o as, t, h => by
    obtain ⟨h1, h2, rfl⟩ := one_typed rfl h
    exact call_sig h1 as (toExprs_types as h2)
theorem toExprs_types {s : Schema} : ∀ (es : List Expr) {ts : List SqlType}, Expr.typesOf Registry.core s es = some ts →
    Core.Expr.types? [] (s.map toType) (toExprs es) = some (ts.map toType)
  | [], _, h => by cases h; rfl
  | e :: es, ts, h => by
    obtain ⟨t, us, h1, h2, rfl⟩ := Expr.typesOf_cons h
    unfold toExprs Core.Expr.types?
    rw [toExpr_type e h1, toExprs_types es h2]; rfl
end

/-- `D'` declares every table of `D` with the same types. -/
def Extends (D D' : Core.Decls) : Prop := ∀ n ts, D.tables n = some ts → D'.tables n = some ts

/-- The plan a reader of `n` finds has the types of `n`, whatever else is declared. -/
def PlanTyped (D : Core.Decls) (vs : Core.Views) (n : String) (s : Schema) : Prop :=
  ∀ D', Extends D D' → (planOf vs n).type? D' [] = some (s.map toType)

theorem Typed.plan {D D' : Core.Decls} {vs : Core.Views} {q : Query} {s os : Schema} (hq : Typed q s os)
    (hp : PlanTyped D vs q.source s) (he : Extends D D') : (vs.plan (toRel q)).type? D' [] = some (os.map toType) := by
  rw [plan_toRel]
  simp only [relOf, Core.Rel.type?, hp D' he, toExpr_type _ hq.filter, toType, ↓reduceIte, toExprs_types _ hq.select]

/-- 意味: 1 表モデルの閉包を、ノードの列の型も書いて、新しい中核の閉包で書いたもの。 -/
def typedClosure (typed : Catalog) (nodes : List (String × ClosureNode Query)) : Core.Closure :=
  nodes.map fun x => (x.1, match x.2 with
    | .table P => .table (toRel P.create) (((typed x.1).getD []).map toType)
    | .view q => .view (toRel q) (((typed x.1).getD []).map toType))

variable {c : Ctx} {cat all typed : Catalog} {views : List (String × Query)} {vs : Core.Views}

theorem typedClosure_typed : ∀ (nodes : List (String × ClosureNode Query)) {views : List (String × Query)} {vs : Core.Views}
    {cat all : Catalog} {D : Core.Decls}, Rest views vs cat all typed nodes → Known ctx₀ views vs cat all →
    (∀ n s, all n = some s → PlanTyped D vs n s) → (∀ x ∈ nodes, D.tables x.1 = none) →
    Core.Closure.typed D vs (typedClosure typed nodes) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | (n, .view q) :: rest, views, vs, cat, all, D, h, hk, hp, hn => by
    obtain ⟨hnr, hd⟩ := List.nodup_cons.1 h.distinct
    obtain ⟨os, h1, -, h3⟩ := typeDag_step h.wellTyped (by rw [program_names]; exact hnr)
    obtain ⟨s, os', hs, hq, h', hk'⟩ := h.view hk
    obtain ⟨s', hs', hq'⟩ := typed_of_typeQ h1 (h.replaced _ List.mem_cons_self).2
    obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
    obtain rfl : os = os' := Option.some.inj (hq'.select.symm.trans hq.select)
    have ht := fun D' he => hq.plan (D' := D') (hp _ _ hs) he
    simp only [typedClosure, List.map_cons, Core.Closure.typed, h3, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨ht D fun _ _ h => h, typedClosure_typed rest h' hk' (fun m s' hm D' he => ?_) fun x hx => hn x (List.mem_cons_of_mem _ hx)⟩
    by_cases hmn : m = n
    · subst hmn
      obtain rfl : os = s' := by simpa [Catalog.set] using hm
      simp only [planOf, List.lookup_cons, beq_self_eq_true, Option.getD_some]
      exact ht D' he
    · have : planOf ((n, vs.plan (toRel q)) :: vs) m = planOf vs m := by
        simp [planOf, List.lookup_cons, beq_eq_false_iff_ne.2 hmn]
      rw [this]; exact hp m s' (by simpa [Catalog.set, hmn] using hm) D' he
  | (n, .table P) :: rest, views, vs, cat, all, D, h, hk, hp, hn => by
    obtain ⟨hnr, hd⟩ := List.nodup_cons.1 h.distinct
    obtain ⟨os, h1, -, h3⟩ := typeDag_step h.wellTyped (by rw [program_names]; exact hnr)
    obtain ⟨-, s, os', hs, hq, h', hk'⟩ := h.table hk
    obtain ⟨s', hs', hq'⟩ := typed_of_typeQ h1 (h.replaced _ List.mem_cons_self).2
    obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
    obtain rfl : os = os' := Option.some.inj (hq'.select.symm.trans hq.select)
    have hnn := hn _ List.mem_cons_self
    simp only [typedClosure, List.map_cons, Core.Closure.typed, h3, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hq.plan (hp _ _ hs) fun _ _ h => h, typedClosure_typed rest h' hk' (fun m s' hm D' he => ?_) fun x hx => ?_⟩
    · have he' : Extends D D' := fun k ts hkt => he k ts (by
        have : k ≠ n := fun e => by rw [e, hnn] at hkt; cases hkt
        simpa [Core.Decls.set, this] using hkt)
      by_cases hmn : m = n
      · subst hmn
        obtain rfl : os = s' := by simpa [Catalog.set] using hm
        have : planOf vs m = .scan m := by simp [planOf, (h.fresh _ List.mem_cons_self).2.2]
        rw [this]
        exact he m _ (by simp [Core.Decls.set])
      · exact hp m s' (by simpa [Catalog.set, hmn] using hm) D' he'
    · have : x.1 ≠ n := fun e => hnr (e ▸ List.mem_map_of_mem (f := (·.1)) hx)
      simpa [Core.Decls.set, this] using hn x (List.mem_cons_of_mem _ hx)

theorem typedClosure_names (nodes : List (String × ClosureNode Query)) : (typedClosure typed nodes).map (·.1) = nodes.map (·.1) := by
  simp [typedClosure, List.map_map, Function.comp_def]

theorem toType_exists (s : Schema) : (s.map toType).all Core.SqlType.exists = true := by
  simp only [List.all_map, List.all_eq_true]
  intro t _; cases t <;> rfl

theorem Supported.wellTyped_core {m : Model} (h : Supported m.catalog m.nodes typed) :
    Core.Closure.WellTyped (declsOf m) (typedClosure typed m.nodes) := by
  obtain ⟨hr, hk⟩ := h.start (c := ctx₀)
  have hnone : ∀ x ∈ m.nodes, (declsOf m).tables x.1 = none := fun x hx => by simp [declsOf, h.fresh x hx]
  refine ⟨by rw [typedClosure_names]; exact h.distinct, fun n hn => ?_, typedClosure_typed m.nodes hr hk (fun n s hs D' he => ?_) hnone, ?_⟩
  · rw [typedClosure_names] at hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    exact hnone x hx
  · exact he n _ (by simp [declsOf, hs])
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    rcases y with ⟨n, _ | _⟩ <;> exact toType_exists _

theorem typedClosure_erase (nodes : List (String × ClosureNode Query)) : (typedClosure typed nodes).erase = toClosure nodes := by
  simp only [Core.Closure.erase, typedClosure, toClosure, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rcases x with ⟨n, _ | _⟩ <;> rfl

theorem typedClosure_asIs (nodes : List (String × ClosureNode Query)) : (typedClosure typed nodes).asIs = true := by
  simp only [Core.Closure.asIs, List.all_eq_true]
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  rcases y with ⟨n, _ | _⟩ <;> exact List.all_eq_true.1 (toType_asIs _)

/-! ## The established verification -/

/-- 題名: 1 表モデルで製品が検証を成立させたどの命題についても、新しい中核の意味で検証が成立する

**Every proposition of an established verification of the one-table model is established on the
core.** The hypotheses are what the product accepts today: the translation it delivered, normal
execution and a witness under all assumptions `bs`, the proposition under its own `as`.

**製品が渡したどのモデルについても、正常実行と両立の証人をすべての前提 `bs` のもとで、命題をその命題の前提 `as` のもとで
証明してあれば、新しい中核の `Established`（型、契約の宣言、証人、証明の対象）が成り立つ。** 旧モデルから新しいモデルへ
移っても、成立していた検証の内容は失われない。

変数:
* `rd` — 要件の文。例: 金額は正である
* `as` — その命題に適用される前提。例: 注文 ID は重複しない
* `bs` — 要件体系のすべての前提。例: 注文 ID は重複しない、金額は 10 億以下である -/
theorem established {i : Translate.StepInput} {T : Translate.Translation} (h : Translate.Established i T)
    (ht : T.target ∈ T.model.map (·.1)) {rd : ReqDef} {as bs : List AssumptionDef} (hsub : ∀ a ∈ as, a ∈ bs)
    (hrun : runGoal (modelOf T) bs) (hsat : satGoal (modelOf T) bs) (hpost : postGoal (modelOf T) rd as) :
    ∃ typed, Core.Closure.Established (declsOf (modelOf T)) (requiredOf (modelOf T)) (typedClosure typed T.model) T.target
      (assumeOf bs) (postOf rd.post) := by
  obtain ⟨typed, hs⟩ := supported_of_established h
  have hn : ((modelOf T).inputs.map (·.table)).Nodup := (List.nodup_append.1 h.nodup).1
  have hD : (declsOf (modelOf T)).Sound := ⟨List.nodup_nil, nofun⟩
  have hpost' : postGoal (modelOf T) rd bs := fun ctx db t ha hx => hpost ctx db t ⟨ha.1, fun a hm => ha.2 a (hsub a hm)⟩ hx
  have hsize : Core.Closure.sizes (typedClosure typed T.model) T.target = [] := by
    have := (Supported.plain hs).2 T.target
    change Core.Closure.sizes (toClosure T.model) T.target = [] at this
    rw [← typedClosure_erase (typed := typed)] at this
    unfold Core.Closure.sizes at this ⊢
    simpa only [Core.Closure.erase_isView, Core.Closure.erase_views, Core.Closure.erase_go] using this
  refine ⟨typed, ⟨Supported.wellTyped_core (m := modelOf T) hs, hD, ?_, ?_⟩⟩
  · obtain ⟨db, hdb⟩ := hsat
    obtain ⟨hf, hq⟩ := (inputs_iff hn (toDb db)).2 ⟨by rw [ofDb_toDb]; exact hdb.1, fun n _ => by rw [ofDb_toDb]⟩
    exact .of_input hD hsize (toDb db) hf hq fun _ _ a ha => by rw [ofDb_toDb]; exact hdb.2 a ha
  · rw [← Core.Closure.goal_erase (typedClosure_asIs _), typedClosure_erase]
    exact (goal_iff (m := modelOf T) hn hs ht h.supported rd bs).1 ⟨hrun, hpost'⟩

end Flowtract.GoogleSql.Bridge
