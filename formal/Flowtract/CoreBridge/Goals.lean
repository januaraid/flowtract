import Flowtract.CoreBridge.Product
import Flowtract.GoogleSql.Core.Tables
import Flowtract.Verify.Run

/-!
# Flowtract.CoreBridge.Goals — the proof goals of both models are the same goals

`Bridge.verified_iff` compares the models for one content of the inputs. Here the whole goals
are compared, with everything they quantify over (`goal_iff`):

* **every admissible input.** `Verify.Admissible` (the declared columns with their types,
  exactly as many, no NULL in a REQUIRED column, the stated assumptions) becomes the premises
  `Fits`, `Required` and `assume` of `Core.Closure.Goal`. An input of the core may have further
  tables, with values the one-table model does not know; the pipeline does not read them
  (`Core.Closure.holds_tables`), so nothing depends on them.
* **every execution context** of the one-table model, and every world of the core.
* **no premise about the environment** is generated: the old range measures no size
  (`Supported.plain`), so the goal of the core has no premise the goal of the one-table model had not.

`Verify.runGoal` and `Verify.postGoal` together are one goal of the core. **They are compared
under the same assumptions.** The product proves normal execution under all assumptions and a
proposition under its own; `goals_iff` states what this says under all of them. A proposition
proved under fewer assumptions than normal execution needs says, besides, something about the
successful runs of inputs on which a run may also fail; there the models permit different
successes (`CoreBridge`, first item of the list), and nothing is claimed.
-/

namespace Flowtract.GoogleSql.Bridge

open Flowtract.Pipeline Flowtract.Verify

/-! ## The old range measures no size -/

mutual
theorem toExpr_sizes : ∀ e : Expr, (toExpr e).sizes = []
  | .col _ | .lit _ _ => by unfold toExpr Core.Expr.sizes; rfl
  | .call f o args => by
    have h := toExprs_sizes args
    unfold toExpr
    dsimp only
    split <;> simp only [Core.Expr.sizes, h, List.append_nil] <;> rfl
theorem toExprs_sizes : ∀ es : List Expr, Core.Expr.sizesAll (toExprs es) = []
  | [] => by unfold toExprs Core.Expr.sizesAll; rfl
  | e :: es => by unfold toExprs Core.Expr.sizesAll; rw [toExpr_sizes e, toExprs_sizes es]; rfl
end

mutual
theorem conjs_sizes : ∀ e : Core.Expr, e.sizes = [] → Core.Expr.sizesAll e.conjs = []
  | .conn false es, h => by unfold Core.Expr.conjs; exact conjsAll_sizes es (by simpa [Core.Expr.sizes] using h)
  | .conn true _, h | .col _, h | .outer _, h | .call _ _, h | .safe _ _, h | .ite _ _ _, h | .ifNull _ _, h => by
    simp [Core.Expr.conjs, Core.Expr.sizesAll, h]
  | .lit t v, h => by
    unfold Core.Expr.conjs; split
    · rename_i he; cases he
    · rfl
    · simp [Core.Expr.sizesAll, h]
theorem conjsAll_sizes : ∀ es : List Core.Expr, Core.Expr.sizesAll es = [] → Core.Expr.sizesAll (Core.Expr.conjsAll es) = []
  | [], _ => by unfold Core.Expr.conjsAll; rfl
  | e :: es, h => by
    simp only [Core.Expr.sizesAll, List.append_eq_nil_iff] at h
    unfold Core.Expr.conjsAll
    rw [sizesAll_append, conjs_sizes e h.1, conjsAll_sizes es h.2]; rfl
theorem sizesAll_append : ∀ es fs : List Core.Expr,
    Core.Expr.sizesAll (es ++ fs) = Core.Expr.sizesAll es ++ Core.Expr.sizesAll fs
  | [], _ => rfl
  | e :: es, fs => by simp only [List.cons_append, Core.Expr.sizesAll, sizesAll_append es fs, List.append_assoc]
end

/-- A plan that measures no size, with whatever conditions are put into it. -/
def NoSizes (p : Core.Rel) : Prop := ∀ cs, Core.Expr.sizesAll cs = [] → (p.push cs).sizes = []

theorem where_sizes {cs : List Core.Expr} {p : Core.Rel} (hc : Core.Expr.sizesAll cs = []) (hp : p.sizes = []) :
    (Core.Rel.where cs p).sizes = [] := by
  unfold Core.Rel.where; split
  · exact hp
  · simp only [Core.Rel.sizes, hp, Core.Expr.sizes, hc]; rfl

theorem NoSizes.scan (n : String) : NoSizes (.scan n) := fun _ hc => where_sizes hc rfl

theorem NoSizes.relOf {p : Core.Rel} (h : NoSizes p) (q : Query) : NoSizes (relOf q p) := by
  intro cs hc
  refine where_sizes hc ?_
  simp only [Core.Rel.sizes, Core.Rel.push, toExprs_sizes, List.append_nil]
  exact h _ (by simpa using conjs_sizes _ (toExpr_sizes q.filter))

/-! ## What a closure of the old range reads and measures -/

variable {c : Ctx} {cat all typed : Catalog} {views : List (String × Query)} {vs : Core.Views}

/-- The plans of the names known so far read tables that are there, and measure nothing. -/
def Plain (vs : Core.Views) (cat all : Catalog) : Prop :=
  ∀ n s, all n = some s → (∀ m ∈ (planOf vs n).tables, cat m ≠ none) ∧ NoSizes (planOf vs n)

theorem closure_plain : ∀ (nodes : List (String × ClosureNode Query)) {views : List (String × Query)} {vs : Core.Views}
    {cat all : Catalog}, Rest views vs cat all typed nodes → Known c views vs cat all → Plain vs cat all →
    (∀ m p, vs.lookup m = some p → NoSizes p) →
    Core.Closure.Reads (fun n => cat n ≠ none) vs (toClosure nodes) ∧ Core.Closure.sizes.go vs (toClosure nodes) = [] ∧
      ∀ m p, (Core.Closure.views vs (toClosure nodes)).lookup m = some p → NoSizes p
  | [], _, _, _, _, _, _, _, hv => ⟨trivial, rfl, hv⟩
  | (n, .view q) :: rest, views, vs, cat, all, h, hk, hp, hv => by
    obtain ⟨s, os, hs, -, h', hk'⟩ := h.view hk
    obtain ⟨h1, h2⟩ := hp _ _ hs
    have hv' : ∀ m p, Core.Views.plan vs (toRel q) = p ∧ m = n ∨ vs.lookup m = some p → NoSizes p := by
      rintro m p (⟨rfl, -⟩ | hm)
      · exact h2.relOf q
      · exact hv m p hm
    obtain ⟨r1, r2, r3⟩ := closure_plain rest h' hk' (vs := (n, vs.plan (toRel q)) :: vs) (fun m s' hm => by
        by_cases he : m = n
        · subst he
          simp only [planOf, List.lookup_cons, beq_self_eq_true, Option.getD_some]
          exact ⟨h1, h2.relOf q⟩
        · have : planOf ((n, vs.plan (toRel q)) :: vs) m = planOf vs m := by
            simp [planOf, List.lookup_cons, beq_eq_false_iff_ne.2 he]
          rw [this]; exact hp m s' (by simpa [Catalog.set, he] using hm))
      (fun m p hm => hv' m p (by
        by_cases he : m = n
        · simp only [he, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hm; exact .inl ⟨hm, he⟩
        · exact .inr (by simpa [List.lookup_cons, beq_eq_false_iff_ne.2 he] using hm)))
    exact ⟨⟨h1, r1⟩, r2, r3⟩
  | (n, .table P) :: rest, views, vs, cat, all, h, hk, hp, hv => by
    obtain ⟨-, s, os, hs, -, h', hk'⟩ := h.table hk
    obtain ⟨h1, h2⟩ := hp _ _ hs
    have hset : (fun m => (cat.set n os) m ≠ none) = fun m => cat m ≠ none ∨ m = n := by
      funext m; by_cases he : m = n <;> simp [Catalog.set, he]
    obtain ⟨r1, r2, r3⟩ := closure_plain rest h' hk' (vs := vs) (fun m s' hm => by
        by_cases he : m = n
        · subst he
          have : planOf vs m = .scan m := by simp [planOf, (h.fresh _ List.mem_cons_self).2.2]
          rw [this]
          exact ⟨fun k hk => by simp only [Core.Rel.tables, List.mem_singleton] at hk; simp [Catalog.set, hk], .scan m⟩
        · obtain ⟨h3, h4⟩ := hp m s' (by simpa [Catalog.set, he] using hm)
          refine ⟨fun k hk => ?_, h4⟩
          by_cases hkn : k = n
          · simp [Catalog.set, hkn]
          · simpa [Catalog.set, hkn] using h3 k hk) hv
    rw [hset] at r1
    refine ⟨⟨h1, r1⟩, ?_, r3⟩
    change ((vs.plan (toRel P.create)).push []).sizes ++ Core.Closure.sizes.go vs (toClosure rest) = []
    rw [r2, List.append_nil]
    exact h2.relOf P.create [] rfl

theorem Supported.plain {nodes : List (String × ClosureNode Query)} (h : Supported cat nodes typed) :
    Core.Closure.Reads (fun n => cat n ≠ none) [] (toClosure nodes) ∧ ∀ target, Core.Closure.sizes (toClosure nodes) target = [] := by
  obtain ⟨hr, hk⟩ := h.start (c := ctx₀)
  obtain ⟨h1, h2, h3⟩ := closure_plain nodes hr hk (fun n s hs => ⟨fun m hm => by
    obtain rfl : m = n := by simpa [planOf, Core.Rel.tables] using hm
    simp [hs], .scan n⟩) nofun
  refine ⟨h1, fun target => ?_⟩
  unfold Core.Closure.sizes
  split
  · split
    · rename_i q hq; rw [h3 _ _ hq [] rfl]; rfl
    · rfl
  · rw [h2]; rfl

/-! ## The premises about the inputs -/

/-- 意味: 1 表モデルのモデルの、入力のテーブルの宣言を、新しい中核の宣言で書いたもの。契約は無い。 -/
def declsOf (m : Model) : Core.Decls := { tables := fun n => (m.catalog n).map (·.map toType), contracts := [] }

/-- 意味: 入力のテーブルごとの、REQUIRED と宣言された列の位置。 -/
def requiredOf (m : Model) (n : String) : List Nat := ((m.inputs.find? (·.table == n)).map (·.modelRequired)).getD []

/-- An input of the core as the one-table model sees it. -/
def ofDb (db : Core.Database) : Database := fun n => (db n).map (List.map (List.map ofValue))

@[simp] theorem ofDb_toDb (db : Database) : ofDb (toDb db) = db := by
  funext n
  simp only [ofDb, toDb, Option.map_map]
  cases db n with
  | none => rfl
  | some t => simp [toTable, toRow, List.map_map, Function.comp_def]

/-- 意味: 作成者の前提を、新しい中核の入力について述べたもの。 -/
def assumeOf (as : List AssumptionDef) (_ : Core.RunWorld) (db : Core.Database) : Prop := ∀ a ∈ as, a.holds (ofDb db)

/-- 意味: 要件の文を、新しい中核の結果について述べたもの。 -/
def postOf (post : Database → Table → Prop) (_ : Core.RunWorld) (db : Core.Database) (t' : Core.Table) : Prop :=
  ∃ t, t' = toTable t ∧ post (ofDb db) t

theorem toValue_typed {v : Value} {t : SqlType} : Core.Value.HasType (toValue v) (toType t) ↔ v.HasType t := by
  cases v with
  | none => exact ⟨fun _ => null_typed t, fun _ => nofun⟩
  | some d =>
    cases d <;> cases t <;> simp only [toValue, toType, Value.HasType, Core.Value.HasType, Option.some.injEq, forall_eq'] <;> exact Iff.rfl

/-- A row of the core whose columns have types of the one-table model is a row of that model. -/
theorem row_typed : ∀ {r : Core.Row} {s : Schema}, r.Typed (s.map toType) ↔
    ∃ r₀ : Row, r = toRow r₀ ∧ r₀.HasSchema s ∧ r₀.length = s.length
  | [], [] => ⟨fun _ => ⟨[], rfl, fun _ _ h => by simp at h, rfl⟩, fun _ => trivial⟩
  | [], _ :: _ => ⟨fun h => by simpa [Core.Row.Typed] using h.length, fun ⟨r₀, h1, _, h3⟩ => by
      cases r₀ with
      | nil => simp at h3
      | cons => simp [toRow] at h1⟩
  | _ :: _, [] => ⟨fun h => by simpa [Core.Row.Typed] using h.length, fun ⟨r₀, h1, _, h3⟩ => by
      cases r₀ with
      | nil => simp [toRow] at h1
      | cons => simp at h3⟩
  | v :: r, t :: s => by
    have hcons : Core.Row.Typed (v :: r) ((t :: s).map toType) ↔ Core.Value.HasType v (toType t) ∧ Core.Row.Typed r (s.map toType) := by
      simp only [Core.Row.Typed, List.map_cons, Core.Datum.FieldsHaveType]
      refine and_congr_left fun _ => ?_
      cases v <;> simp [Core.Datum.OptHasType, Core.Value.HasType]
    rw [hcons, row_typed (r := r) (s := s)]
    constructor
    · rintro ⟨hv, r₀, rfl, h2, h3⟩
      obtain ⟨v₀, rfl⟩ : ∃ v₀, v = toValue v₀ := by
        refine ⟨ofValue v, ?_⟩
        cases v with
        | none => rfl
        | some d =>
          have := hv d rfl
          cases d <;> cases t <;> first | rfl | (simp [toType, Core.Datum.HasType] at this)
      refine ⟨v₀ :: r₀, rfl, fun i u hi => ?_, by simp [h3]⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢; exact ⟨v₀, rfl, hi ▸ toValue_typed.1 hv⟩
      | succ i => simpa using h2 i u (by simpa using hi)
    · rintro ⟨r₀, h1, h2, h3⟩
      cases r₀ with
      | nil => simp at h3
      | cons v₀ r₀ =>
        simp only [toRow, List.map_cons, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨u, hu, ht⟩ := h2 0 t (by simp)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
        exact ⟨toValue_typed.2 (hu ▸ ht), r₀, rfl, fun i t' hi => by simpa using h2 (i + 1) t' (by simpa using hi),
          by simpa using h3⟩

theorem find_input {m : Model} (hn : (m.inputs.map (·.table)).Nodup) {t : Schema.Table} (ht : t ∈ m.inputs) :
    m.inputs.find? (·.table == t.table) = some t := by
  revert hn ht
  generalize m.inputs = l
  intro hn ht
  induction l with
  | nil => cases ht
  | cons u l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ht with rfl | ht
    · simp
    · have : (u.table == t.table) = false := beq_eq_false_iff_ne.2 fun he => hn.1 (he ▸ List.mem_map_of_mem ht)
      simp [this, ih hn.2 ht]

theorem toRow_null {r : Row} {i : Nat} : (toRow r)[i]? = some none ↔ r[i]? = some none := by
  simp only [toRow, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, h1, h2⟩
    cases v with
    | none => exact h1
    | some d => cases d <;> cases h2
  · exact fun h => ⟨none, h, rfl⟩

theorem toType_asIs (s : Schema) : (s.map toType).all Core.SqlType.storedAsIs = true := by
  simp only [List.all_map, List.all_eq_true]
  intro t _; cases t <;> rfl

/-- **The premises about the inputs are the same**, and an input of the core that satisfies
them is, on the declared tables, an input of the one-table model. -/
theorem inputs_iff {m : Model} (hn : (m.inputs.map (·.table)).Nodup) (db : Core.Database) :
    ((declsOf m).Fits db ∧ Core.Closure.Required (requiredOf m) db) ↔
      inputsConform m (ofDb db) ∧ ∀ n, m.catalog n ≠ none → toDb (ofDb db) n = db n := by
  have hcat : ∀ {n s}, m.catalog n = some s ↔ ∃ t ∈ m.inputs, t.table = n ∧ t.modelSchema = s := by
    intro n s
    simp only [Model.catalog, Option.map_eq_some_iff]
    constructor
    · rintro ⟨t, h, rfl⟩; exact ⟨t, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩
    · rintro ⟨t, h, rfl, rfl⟩; exact ⟨t, find_input hn h, rfl⟩
  rw [inputsConform_iff]
  constructor
  · rintro ⟨hf, hq⟩
    have key : ∀ t ∈ m.inputs, ∃ rows : Table, db t.table = some (toTable rows) ∧ ∀ r ∈ rows, InputRow t r := by
      intro t ht
      obtain ⟨u, h1, h2⟩ := hf t.table (t.modelSchema.map toType) (by simp [declsOf, hcat.2 ⟨t, ht, rfl, rfl⟩])
      have hu : u = toTable (u.map (List.map ofValue)) := by
        simp only [toTable, List.map_map]
        refine (List.map_id u).symm.trans (List.map_congr_left fun r hr => ?_)
        obtain ⟨r₀, rfl, -⟩ := row_typed.1 (h2 r hr).typed
        simp [toRow, List.map_map, Function.comp_def]
      refine ⟨_, hu ▸ h1, fun r hr => ?_⟩
      have hr' : toRow r ∈ u := by rw [hu]; exact List.mem_map_of_mem hr
      obtain ⟨r₀, he, h3, h4⟩ := row_typed.1 (h2 _ hr').typed
      obtain rfl := toRow_inj he
      refine ⟨h3, h4, fun p hp hnull => hq t.table u h1 p ?_ _ hr' (toRow_null.2 hnull)⟩
      simp only [requiredOf, find_input hn ht]; exact hp
    refine ⟨fun t ht => ?_, fun n hne => ?_⟩
    · obtain ⟨rows, h1, h2⟩ := key t ht
      exact ⟨rows, by simp [ofDb, h1, toTable, toRow, List.map_map, Function.comp_def], h2⟩
    · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨t, ht, rfl, -⟩ := hcat.1 hs
      obtain ⟨rows, h1, -⟩ := key t ht
      simp [toDb, ofDb, h1, toTable, toRow, List.map_map, Function.comp_def]
  · rintro ⟨hc, he⟩
    have key : ∀ t ∈ m.inputs, ∃ rows : Table, db t.table = some (toTable rows) ∧ ∀ r ∈ rows, InputRow t r := by
      intro t ht
      obtain ⟨rows, h1, h2⟩ := hc t ht
      exact ⟨rows, by rw [← he t.table (by simp [hcat.2 ⟨t, ht, rfl, rfl⟩])]; simp [toDb, h1], h2⟩
    constructor
    · intro n ts hts
      simp only [declsOf, Option.map_eq_some_iff] at hts
      obtain ⟨s, hs, rfl⟩ := hts
      obtain ⟨t, ht, rfl, rfl⟩ := hcat.1 hs
      obtain ⟨rows, h1, h2⟩ := key t ht
      refine ⟨_, h1, fun r hr => ?_⟩
      obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
      exact (Core.Row.stored_asIs (toType_asIs _)).2 (row_typed.2 ⟨r, rfl, (h2 r hm).typed, (h2 r hm).width⟩)
    · intro n u hu i hi r hr
      unfold requiredOf at hi
      cases hf : m.inputs.find? (·.table == n) with
      | none => simp [hf] at hi
      | some t =>
        have ht := List.mem_of_find?_eq_some hf
        obtain rfl : t.table = n := by simpa using List.find?_some hf
        simp only [hf, Option.map_some, Option.getD_some] at hi
        obtain ⟨rows, h1, h2⟩ := key t ht
        rw [h1] at hu; cases hu
        obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
        exact fun h => (h2 r hm).required i hi (toRow_null.1 h)

/-! ## The goals -/

/-- 題名: 1 表モデルの証明目標（正常実行と事後条件）と、新しい中核の証明目標は、同じ前提のもとで同値である

**The goals of both models are the same goals.** Normal execution and a proposition, proved in
the one-table model for every execution context and every admissible input, are exactly the
goal of the core for every world and every admissible input.

**1 表モデルの対応範囲の閉包では、正常実行の証明目標と事後条件の証明目標の両方が成り立つことと、新しい中核の証明目標が
成り立つことは、同じである。** 入力の前提（列の型、列の数、REQUIRED）と作成者の前提は、どちらでも同じものである。

変数:
* `m` — 形式モデル。`hn` は、入力のテーブルの宣言の名前が互いに異なること
* `h` — 閉包が 1 表モデルの対応範囲にある
* `ht`、`hs` — 対象は閉包のノードで、テーブルであるか、閉包が論理ビューだけである
* `rd` — 要件の文。`as` — 作成者の前提 -/
theorem goal_iff {m : Model} {typed : Catalog} (hn : (m.inputs.map (·.table)).Nodup) (h : Supported m.catalog m.nodes typed)
    (ht : m.target ∈ m.nodes.map (·.1)) (hs : targetSupported m.nodes m.target = true) (rd : ReqDef) (as : List AssumptionDef) :
    (runGoal m as ∧ postGoal m rd as) ↔
      Core.Closure.Goal (declsOf m) (requiredOf m) (toClosure m.nodes) m.target (assumeOf as) (postOf rd.post) := by
  obtain ⟨hreads, hsizes⟩ := h.plain
  constructor
  · rintro ⟨hrun, hpost⟩ E db - hf hq ha st -
    obtain ⟨hc, he⟩ := (inputs_iff hn db).1 ⟨hf, hq⟩
    have hadm : Admissible m as (ofDb db) := ⟨hc, ha⟩
    have hold : OldHolds ctx₀ m.nodes m.target (ofDb db) (rd.post (ofDb db)) := by
      obtain ⟨h1, h2⟩ := hrun ctx₀ (ofDb db) hadm
      exact ⟨h1, fun hx => (h2 _ hx).elim (fun _ h => nomatch h), fun t hx => hpost ctx₀ _ t hadm hx⟩
    have := (verified_iff h ht hs (inputsConform_catalog m _ hc) E _).1 hold
    exact Core.Closure.holds_iff.1 ((Core.Closure.holds_tables hreads fun n hn' => he n hn').1 this) st
  · intro hg
    have key : ∀ (ctx : Ctx) db, Admissible m as db → OldHolds ctx m.nodes m.target db (rd.post db) := by
      intro ctx db hadm
      obtain ⟨hf, hq⟩ := (inputs_iff hn (toDb db)).2 ⟨by rw [ofDb_toDb]; exact hadm.1, fun n _ => by rw [ofDb_toDb]⟩
      let E : Core.RunWorld := ⟨fun _ => env₀, fun _ _ _ => .error .external⟩
      have := hg.holds (E := E) (db := toDb db) (fun _ _ hc => by cases hc) hf hq
        (fun a ha => by rw [ofDb_toDb]; exact hadm.2 a ha) (fun st k hk => by rw [hsizes] at hk; cases hk)
      refine (verified_iff h ht hs (inputsConform_catalog m _ hadm.1) E _).2 ?_
      have he : postOf rd.post E (toDb db) = fun t' => ∃ t, t' = toTable t ∧ rd.post db t := by
        funext t'; simp only [postOf, ofDb_toDb]
      exact he ▸ this
    refine ⟨fun ctx db hadm => ⟨(key ctx db hadm).succeeds, fun o ho => ?_⟩, fun ctx db t hadm hx => (key ctx db hadm).post t hx⟩
    cases o with
    | success t => exact ⟨t, rfl⟩
    | failure => exact absurd ho (key ctx db hadm).noFailure
    | divergence => exact absurd ho ((key ctx db hadm).ends h hs (inputsConform_catalog m _ hadm.1))

/-- 題名: 正常実行の証明目標は、2 つのモデルで、同じ前提のもとで同値である

**Normal execution alone**: the goal of the core without a requirement statement. -/
theorem runGoal_iff {m : Model} {typed : Catalog} (hn : (m.inputs.map (·.table)).Nodup) (h : Supported m.catalog m.nodes typed)
    (ht : m.target ∈ m.nodes.map (·.1)) (hs : targetSupported m.nodes m.target = true) (as : List AssumptionDef) :
    runGoal m as ↔ Core.Closure.Goal (declsOf m) (requiredOf m) (toClosure m.nodes) m.target (assumeOf as)
      (postOf fun _ _ => True) := by
  rw [← goal_iff hn h ht hs ⟨m.target, [], fun _ _ => True⟩ as]
  exact ⟨fun h => ⟨h, fun _ _ _ _ _ => trivial⟩, And.left⟩

/-- 題名: 製品が渡すどの変換についても、証明目標は、2 つのモデルで、同じ前提のもとで同値である

**The same for every model `flowtract translate` delivers**: the conditions of `goal_iff` are
those `Translate.step` checked. This is what allows the one-table model to be deleted.

**製品が渡したどのモデルについても、すべての要件の文 `rds` が、前提 `as` のもとで正常実行とともに証明されることは、
2 つのモデルで同じである。** `as` は、その要件体系のすべての前提である。 -/
theorem goals_iff {i : Translate.StepInput} {T : Translate.Translation} (h : Translate.Established i T)
    (ht : T.target ∈ T.model.map (·.1)) (rds : List ReqDef) (as : List AssumptionDef) :
    (runGoal (modelOf T) as ∧ ∀ rd ∈ rds, postGoal (modelOf T) rd as) ↔
      Core.Closure.Goal (declsOf (modelOf T)) (requiredOf (modelOf T)) (toClosure T.model) T.target (assumeOf as)
          (postOf fun _ _ => True) ∧
        ∀ rd ∈ rds, Core.Closure.Goal (declsOf (modelOf T)) (requiredOf (modelOf T)) (toClosure T.model) T.target (assumeOf as)
          (postOf rd.post) := by
  obtain ⟨typed, hs⟩ := supported_of_established h
  have hn : ((modelOf T).inputs.map (·.table)).Nodup := (List.nodup_append.1 h.nodup).1
  have h1 := runGoal_iff (m := modelOf T) hn hs ht h.supported as
  have h2 := fun rd => goal_iff (m := modelOf T) hn hs ht h.supported rd as
  constructor
  · exact fun ⟨a, b⟩ => ⟨h1.1 a, fun rd hr => (h2 rd).1 ⟨a, b rd hr⟩⟩
  · exact fun ⟨a, b⟩ => ⟨h1.2 a, fun rd hr => ((h2 rd).2 (b rd hr)).2⟩

end Flowtract.GoogleSql.Bridge
