import Flowtract.CoreBridge.Query
import Flowtract.Pipeline

/-!
# Flowtract.CoreBridge — an established verification means the same in both models

`verified_iff`: for every closure of the range of the one-table model — tables written by full
replacement and logical views, typed over the declared columns, every view of the kind that
cannot fail —, every content of the inputs that has the declared columns and every statement
about the target, the closure is verified under `Pipeline.closureSem` exactly if it is verified
under `Core.Closure`. Verified has the three parts of an established verification: a run
succeeds, no run fails, every permitted result satisfies the statement. This is about one
content of the inputs. That replacing the model neither loses nor adds a verification of the
product needs the goals, with all they quantify over: `CoreBridge.Goals`, under the same
assumptions for normal execution and for the statement.

## Meanings that differ on purpose

They lie outside `verified_iff`, or both models refuse the verification there.

* **AND and OR with an operand that may fail.** For `NULL AND (FALSE AND <error>)` the one-table
  model permits the values NULL and FALSE besides the failure; the core computes one value
  besides it. Where a failure is permitted nothing is verified in either.
* **A view whose query may fail.** The one-table model makes a failure of the view a failure of
  its reader and evaluates the view first; the core puts the query of the view into the reader.
  The product refused such views; in the core they have a meaning.
* **Two references to one view** are two evaluations in the core.
* **A target that is a view over a table, and a target no node defines.** The one-table model
  permits every outcome for the first and shows the content of an input table for the second;
  in the core both have only failing runs. Nothing can be verified about the first in either.
* **Incremental nodes** have no meaning in `Core.Closure` yet; they stay in `Pipeline`.
* **Rows wider than the declared columns.** The one-table model lets an input row have further
  columns. `verified_iff` covers them; the goals of the core (`Closure.Goal`) speak about rows
  that have exactly the declared columns.
* **Kinds of error** are finer in the core. Only the possibility of a failure is compared.
-/

namespace Flowtract.GoogleSql.Bridge

open Flowtract.Pipeline

/-! ## The closure in the core -/

/-- The column types are left out: the old range has BOOL and INT64 only, which are stored as they
are, so the types change nothing (`Core.Closure.goal_erase`). -/
def toNode : ClosureNode Query → Core.Node
  | .table P => .table (toRel P.create) []
  | .view q => .view (toRel q) []

/-- 意味: 1 表モデルの閉包を、新しい中核の閉包で書いたもの。 -/
def toClosure (nodes : List (String × ClosureNode Query)) : Core.Closure := nodes.map fun x => (x.1, toNode x.2)

/-- The plan a reader of `n` finds: the query of the view, or the scan of the table. -/
def planOf (vs : Core.Views) (n : String) : Core.Rel := (vs.lookup n).getD (.scan n)

theorem plan_toRel (vs : Core.Views) (q : Query) : vs.plan (toRel q) = relOf q (planOf vs q.source) := rfl

theorem relOf_push (q : Query) (inner : Core.Rel) (cs : List Core.Expr) :
    (relOf q inner).push cs = .where cs ((relOf q inner).push []) := by
  simp only [relOf, Core.Rel.push]; rfl

/-! ## Rows and tables of the two models -/

theorem toTable_inj {a b : Table} (h : toTable a = toTable b) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons r a ih => cases b with
    | nil => cases h
    | cons r' b =>
      simp only [toTable, List.map_cons, List.cons.injEq] at h
      rw [toRow_inj h.1, ih h.2]

/-- An order of the rows in the core is an order of the rows in the one-table model. -/
theorem perm_toTable {T : Table} {t' : Core.Table} (h : (toTable T).Perm t') : ∃ t, T.Perm t ∧ t' = toTable t := by
  have hof : ∀ r : Row, (toRow r).map ofValue = r := fun r => by simp [toRow, List.map_map, Function.comp_def]
  refine ⟨t'.map (List.map ofValue), ?_, ?_⟩
  · have := h.map (List.map ofValue)
    simpa [toTable, List.map_map, Function.comp_def, hof] using this
  · simp only [toTable, List.map_map]
    refine (List.map_id t').symm.trans (List.map_congr_left fun r hr => ?_)
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 (h.mem_iff.2 hr)
    simp only [id, Function.comp_apply, hof]

theorem toDb_set (db : Database) (n : String) (t : Table) : toDb (setTable db n t) = (toDb db).set n (toTable t) := by
  funext x
  by_cases h : x = n <;> simp [toDb, setTable, Core.Database.set, h]

theorem result_perm (q : Query) {a b : Table} (h : a.Perm b) : (result q a).Perm (result q b) := (h.filter _).map _

/-! ## What a query reads under a name -/

abbrev core (c : Ctx) : Env := ⟨Registry.core, c⟩

/-- The one-table model: a query read in the presence of views. -/
abbrev Old (c : Ctx) (views : List (String × Query)) : Query → Semantics Database Table :=
  withViews (srcSem (core c)) queryReads queryUnfiltered views

/-- The same with every view read without its filter. -/
abbrev OldAll (c : Ctx) (views : List (String × Query)) : Query → Semantics Database Table :=
  readViews (srcSem (core c)) queryReads (unfilteredViews queryUnfiltered views)

/-- **What is found under the name `n`, in both models**: the rows `T`; the expressions of a
reader may be evaluated on the rows `U`. -/
structure Source (c : Ctx) (views : List (String × Query)) (vs : Core.Views) (n : String) (s : Schema) (db : Database)
    (T U : Table) : Prop where
  schema : ∀ r ∈ U, r.HasSchema s
  sub : ∀ r ∈ T, r ∈ U
  fails : ∀ {q os}, q.source = n → Typed q s os → (Old c views q db .failure ↔ ¬ ∀ r ∈ U, Fine q r)
  gives : ∀ {q os}, q.source = n → Typed q s os → (∀ r ∈ U, Fine q r) →
    ∀ t, Old c views q db (.success t) ↔ (result q T).Perm t
  ends : ∀ {q os}, q.source = n → Typed q s os → ¬ Old c views q db .divergence
  all : ∀ {q os}, q.source = n → Typed q s os → (∀ r ∈ U, Fine q r) →
    ∀ t, OldAll c views q db (.success t) ↔ (result q U).Perm t
  push : ∀ cs, (planOf vs n).push cs = .where cs ((planOf vs n).push [])
  reads : ∀ w ch st, Reads (((planOf vs n).push []).den w (toDb db) ch st []) T U

variable {c : Ctx} {views : List (String × Query)} {vs : Core.Views} {n v : String} {s os : Schema} {db : Database}
  {T U : Table} {q qv : Query}

theorem old_unread : ∀ {views : List (String × Query)}, q.source ∉ views.map (·.1) → Old c views q = srcSem (core c) q
  | [], _ => rfl
  | (v, qv) :: views, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [Old, withViews_unread _ _ _ _ _ _ _ (by simpa [queryReads] using Ne.symm h.1)]
    exact old_unread h.2

theorem oldAll_unread : ∀ {views : List (String × Query)}, q.source ∉ views.map (·.1) → OldAll c views q = srcSem (core c) q
  | [], _ => rfl
  | (v, qv) :: views, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    funext db o
    have hne : v ∉ queryReads q := by simpa [queryReads] using Ne.symm h.1
    have := congrFun (congrFun (oldAll_unread h.2) db) o
    rw [← this]
    simp only [OldAll, unfilteredViews, List.map_cons, readViews, hne, ↓reduceIte]

/-- A name that is no view: the table of the database. -/
theorem Source.table (hn : n ∉ views.map (·.1)) (hv : vs.lookup n = none) (ht : db n = some T)
    (hT : ∀ r ∈ T, r.HasSchema s) : Source c views vs n s db T T where
  schema := hT
  sub := fun _ h => h
  fails := fun hs hq => by subst hs; rw [old_unread hn]; exact old_failure hq ht hT
  gives := fun hs hq hf t => by subst hs; rw [old_unread hn]; exact old_success hq ht hT hf t
  ends := fun hs hq => by subst hs; rw [old_unread hn]; exact old_divergence hq
  all := fun hs hq hf t => by subst hs; rw [oldAll_unread hn]; exact old_success hq ht hT hf t
  push := fun cs => by simp only [planOf, hv, Option.getD_none, Core.Rel.push]; rfl
  reads := fun w ch st => by
    simp only [planOf, hv, Option.getD_none, Core.Rel.push]
    obtain ⟨t', hp, he⟩ := Core.Rel.scan_den (w := w) (db := toDb db) (ch := ch) (s := st) (out := [])
      (show toDb db n = some (toTable T) by simp [toDb, ht])
    change Reads ((Core.Rel.scan n).den w (toDb db) ch st []) T T
    rw [he]
    refine ⟨rfl, rfl, hp, fun c => ?_⟩
    simp only [Core.Den.reach, List.append_nil, List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hr)
      exact ⟨r', hr', rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, hp.mem_iff.2 (List.mem_map_of_mem hr), rfl⟩

theorem fine_unfiltered {r : Row} (h : Fine q r) : Fine (queryUnfiltered q) r := ⟨rfl, h.2⟩

theorem result_unfiltered (q : Query) (T : Table) : result (queryUnfiltered q) T = T.map (out q) := by
  have : T.filter (keep (queryUnfiltered q)) = T := List.filter_eq_self.2 fun _ _ => rfl
  simp only [result, this]; rfl

theorem Typed.unfiltered (hq : Typed q s os) : Typed (queryUnfiltered q) s os :=
  ⟨hq.orderFree, by
    have ht : Value.HasType (Value.bool true) .bool := Value.ofBool_hasType (some true)
    simp [queryUnfiltered, Expr.typeOf, ht], hq.select⟩

/-- A view that reads a source and cannot fail on any of its rows is a source. -/
theorem Source.view (h : Source c views vs qv.source s db T U) (hq : Typed qv s os) (hf : ∀ r ∈ U, Fine qv r)
    (hv : v ∉ views.map (·.1)) :
    Source c ((v, qv) :: views) ((v, vs.plan (toRel qv)) :: vs) v os db (result qv T) (U.map (out qv)) := by
  have hsch : ∀ r ∈ U.map (out qv), r.HasSchema os := by
    intro r hr
    obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
    exact out_schema c (h.schema r hm) hq (hf r hm)
  have hsub : ∀ r ∈ result qv T, r ∈ U.map (out qv) := by
    intro r hr
    obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
    exact List.mem_map_of_mem (h.sub r (List.mem_filter.1 hm).1)
  have hall : ∀ t, OldAll c views (queryUnfiltered qv) db (.success t) ↔ (U.map (out qv)).Perm t := by
    intro t
    rw [← result_unfiltered]
    exact h.all (q := queryUnfiltered qv) rfl hq.unfiltered (fun r hr => fine_unfiltered (hf r hr)) t
  -- a reader of a stored result of the view
  have base : ∀ {t}, (∀ r ∈ t, r ∈ U.map (out qv)) → Source c views [] v os (setTable db v t) t t := fun ht =>
    Source.table hv rfl (by simp [setTable]) fun r hr => hsch r (ht r hr)
  have hgood : ∀ t, Old c views qv db (.success t) ↔ (result qv T).Perm t := h.gives rfl hq hf
  have hT : ∀ {t}, (result qv T).Perm t → ∀ r ∈ t, r ∈ U.map (out qv) := fun hp r hr => hsub r (hp.mem_iff.2 hr)
  have hnf : ¬ Old c views qv db .failure := fun hx => (h.fails rfl hq).1 hx hf
  have hnd : ¬ Old c views qv db .divergence := h.ends rfl hq
  have hsem : ∀ {q : Query}, q.source = v → ∀ o, Old c ((v, qv) :: views) q db o ↔
      (∃ t, (result qv T).Perm t ∧ Old c views q (setTable db v t) o) ∨
      (o = .failure ∧ ∃ t, (U.map (out qv)).Perm t ∧ Old c views q (setTable db v t) .failure) := by
    intro q hs o
    rw [Old, withViews_cons, ite_eq_left (show v ∈ queryReads q by simp [queryReads, hs])]
    refine or_congr ⟨?_, ?_⟩ (and_congr .rfl (exists_congr fun t => and_congr (hall t) .rfl))
    · rintro ⟨_ | _ | _, h1, h2⟩
      · exact ⟨_, (hgood _).1 h1, h2⟩
      · exact absurd h1 hnf
      · exact absurd h1 hnd
    · rintro ⟨t, h1, h2⟩; exact ⟨.success t, (hgood t).2 h1, h2⟩
  refine ⟨hsch, hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q os' hs hq'
    rw [hsem hs]
    constructor
    · rintro (⟨t, hp, hx⟩ | ⟨-, t, hp, hx⟩) hfine
      · exact ((base (hT hp)).fails hs hq').1 hx fun r hr => hfine r (hT hp r hr)
      · exact ((base fun r hr => hp.mem_iff.2 hr).fails hs hq').1 hx fun r hr => hfine r (hp.mem_iff.2 hr)
    · exact fun hx => .inr ⟨rfl, _, .refl _, ((base fun _ h => h).fails hs hq').2 hx⟩
  · intro q os' hs hq' hfine t
    rw [hsem hs]
    constructor
    · rintro (⟨t', hp, hx⟩ | ⟨h, -⟩)
      · exact (result_perm q hp).trans (((base (hT hp)).gives hs hq' (fun r hr => hfine r (hT hp r hr)) t).1 hx)
      · cases h
    · exact fun hp => .inl ⟨_, .refl _, ((base hsub).gives hs hq' (fun r hr => hfine r (hsub r hr)) t).2 hp⟩
  · intro q os' hs hq' hx
    rcases (hsem hs _).1 hx with ⟨t, hp, hx⟩ | ⟨h, -⟩
    · exact (base (hT hp)).ends hs hq' hx
    · cases h
  · intro q os' hs hq' hfine t
    simp only [OldAll, unfilteredViews, List.map_cons, readViews_cons]
    rw [ite_eq_left (show v ∈ queryReads q by simp [queryReads, hs])]
    constructor
    · rintro ⟨_ | _ | _, h1, h2⟩
      · have hp := (hall _).1 h1
        exact (result_perm q hp).trans (((base fun r hr => hp.mem_iff.2 hr).all hs hq'
          (fun r hr => hfine r (hp.mem_iff.2 hr)) t).1 h2)
      · cases h2
      · cases h2
    · exact fun hp => ⟨.success _, (hall _).2 (.refl _), ((base fun _ h => h).all hs hq' hfine t).2 hp⟩
  · intro cs
    simp only [planOf, List.lookup_cons, beq_self_eq_true, Option.getD_some, plan_toRel]
    exact relOf_push _ _ _
  · intro w ch st
    simp only [planOf, List.lookup_cons, beq_self_eq_true, Option.getD_some, plan_toRel]
    exact (Reads.query h.push (h.reads w) h.schema hq ch st).1 hf

/-- A view that is not read changes nothing. -/
theorem Source.skip (h : Source c views vs n s db T U) (hn : n ≠ v) {p : Core.Rel} :
    Source c ((v, qv) :: views) ((v, p) :: vs) n s db T U := by
  have h1 : ∀ {q : Query}, q.source = n → Old c ((v, qv) :: views) q = Old c views q := fun hs =>
    withViews_unread _ _ _ _ _ _ _ (by simpa [queryReads, hs] using Ne.symm hn)
  have h2 : ∀ {q : Query}, q.source = n → OldAll c ((v, qv) :: views) q = OldAll c views q := fun {q} hs => by
    funext db o
    have hne : v ∉ queryReads q := by simpa [queryReads, hs] using Ne.symm hn
    simp only [OldAll, unfilteredViews, List.map_cons, readViews, hne, ↓reduceIte]
  have h3 : planOf ((v, p) :: vs) n = planOf vs n := by
    simp [planOf, List.lookup_cons, beq_eq_false_iff_ne.2 hn]
  exact {
    schema := h.schema
    sub := h.sub
    fails := fun hs => by rw [h1 hs]; exact h.fails hs
    gives := fun hs => by rw [h1 hs]; exact h.gives hs
    ends := fun hs => by rw [h1 hs]; exact h.ends hs
    all := fun hs => by rw [h2 hs]; exact h.all hs
    push := by rw [h3]; exact h.push
    reads := by rw [h3]; exact h.reads }

/-- **One node.** Without a possible failure the runs of the node give the same rows in both
models; otherwise both permit a failure. -/
theorem Source.node (h : Source c views vs q.source s db T U) (hq : Typed q s os) (w : Core.World) (node : String) :
    (Old c views q db .failure ↔ ¬ ∀ r ∈ U, Fine q r) ∧
    ((∀ r ∈ U, Fine q r) → (∀ t, Old c views q db (.success t) ↔ (result q T).Perm t) ∧
      ∀ ch, ((vs.plan (toRel q)).run w (toDb db) ch node).errs = [] ∧
        ((vs.plan (toRel q)).run w (toDb db) ch node).rows.Perm (toTable (result q T))) ∧
    ∀ ch, ((vs.plan (toRel q)).run w (toDb db) ch node).errs = [] → ∀ r ∈ U, Fine q r := by
  have hr := fun ch => Reads.query h.push (h.reads w) h.schema hq ch ⟨node, []⟩
  refine ⟨h.fails rfl hq, fun hf => ⟨h.gives rfl hq hf, fun ch => ?_⟩, fun ch => (hr ch).2⟩
  exact ⟨((hr ch).1 hf).errs, ((hr ch).1 hf).rows⟩

/-! ## A closure, node by node -/

/-- What the names typed so far mean, on every database with the tables written so far. -/
def Known (c : Ctx) (views : List (String × Query)) (vs : Core.Views) (cat all : Catalog) : Prop :=
  (∀ n s, cat n = some s → all n = some s) ∧
  ∀ n s, all n = some s → ∀ db, Conforms cat db → ∃ T U, Source c views vs n s db T U

theorem typed_of_typeQ {cat : Catalog} (h : typeQ Registry.core cat q = some os) (ho : q.OrderFree) :
    ∃ s, cat q.source = some s ∧ Typed q s os := by
  unfold typeQ at h
  split at h
  · rename_i s hs
    split at h
    · rename_i hf; exact ⟨s, hs, ho, hf, h⟩
    · cases h
  · cases h

theorem Known.table {cat all : Catalog} (h : Known c views vs cat all) (hn : all n = none) (hv : n ∉ views.map (·.1))
    (hl : vs.lookup n = none) : Known c views vs (cat.set n os) (all.set n os) := by
  have hc : cat n = none := by
    cases hc : cat n with
    | none => rfl
    | some s => rw [h.1 n s hc] at hn; cases hn
  refine ⟨fun m s hm => ?_, fun m s hm db hdb => ?_⟩
  · by_cases he : m = n
    · simpa [Catalog.set, he] using hm
    · simp only [Catalog.set, he, ↓reduceIte] at hm ⊢; exact h.1 m s hm
  · by_cases he : m = n
    · subst he
      simp only [Catalog.set, ↓reduceIte, Option.some.injEq] at hm
      obtain ⟨rows, h1, h2⟩ := hdb m s (by simp [Catalog.set, hm])
      exact ⟨rows, rows, Source.table hv hl h1 h2⟩
    · simp only [Catalog.set, he, ↓reduceIte] at hm
      refine h.2 m s hm db fun k s' hk => hdb k s' ?_
      have : k ≠ n := fun hkn => by rw [hkn, hc] at hk; cases hk
      simpa [Catalog.set, this] using hk

theorem Known.view {cat all : Catalog} (h : Known c views vs cat all) (hn : all n = none) (hv : n ∉ views.map (·.1))
    (hs : all q.source = some s) (hq : Typed q s os) (hx : (exactOut Registry.core cat views q).isSome = true) :
    Known c ((n, q) :: views) ((n, vs.plan (toRel q)) :: vs) cat (all.set n os) := by
  refine ⟨fun m s' hm => ?_, fun m s' hm db hdb => ?_⟩
  · have : m ≠ n := fun he => by rw [← he, h.1 m s' hm] at hn; cases hn
    simpa [Catalog.set, this] using h.1 m s' hm
  · by_cases he : m = n
    · subst he
      simp only [Catalog.set, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      obtain ⟨T, U, hT⟩ := h.2 _ s hs db hdb
      obtain ⟨os', hos⟩ := Option.isSome_iff_exists.1 hx
      have hnf : ¬ Old c views q db .failure := fun hf => by
        obtain ⟨t, ht, -⟩ := (exactView_read (core c) core_consistent views q cat os' hos db hdb).2.1 _ hf
        cases ht
      exact ⟨_, _, hT.view hq (Classical.byContradiction fun hc => hnf ((hT.fails rfl hq).2 hc)) hv⟩
    · simp only [Catalog.set, he, ↓reduceIte] at hm
      obtain ⟨T, U, hT⟩ := h.2 m s' hm db hdb
      exact ⟨T, U, hT.skip he⟩

/-- 意味: 1 表モデルの対応範囲の閉包。どのノードも全件置換のテーブルか論理ビューで、順序に依存しない。名前は
互いに異なり、入力のテーブルの名前とも異なる。全体に型が付き、どのビューも失敗しえない。

* `cat` — 入力のテーブルの列の宣言。例: `raw.orders` の 6 列
* `nodes` — 閉包のノード。例: ビュー `stg.open` とテーブル `mart.open_orders`
* `typed` — 実行後のカタログ -/
structure Supported (cat : Catalog) (nodes : List (String × ClosureNode Query)) (typed : Catalog) : Prop where
  replaced : ∀ x ∈ nodes, x.2.program.incremental = none ∧ x.2.program.create.OrderFree
  distinct : (nodes.map (·.1)).Nodup
  fresh : ∀ x ∈ nodes, cat x.1 = none
  wellTyped : typeClosure Registry.core cat nodes = some typed
  exact : inexactView? Registry.core typed cat [] nodes = none

theorem typeDag_cons {rest : List (String × NodeProgram Query)} {P : NodeProgram Query} {cat typed : Catalog}
    (h : typeDag Registry.core cat ((n, P) :: rest) = some typed) :
    ∃ os, typeQ Registry.core cat P.create = some os ∧ typeDag Registry.core (cat.set n os) rest = some typed := by
  obtain ⟨q, inc⟩ := P
  unfold typeDag at h
  cases hos : typeQ Registry.core cat q with
  | none => simp [hos] at h
  | some os =>
    refine ⟨os, rfl, ?_⟩
    cases inc with
    | none => simpa [hos] using h
    | some i =>
      simp only [hos] at h
      cases hb : incrementalTyped Registry.core cat n os i && refreshTyped Registry.core cat os i with
      | false => simp [hb] at h
      | true => simpa [hb] using h

theorem typeDag_other : ∀ {nodes : List (String × NodeProgram Query)} {cat typed : Catalog} {n : String},
    typeDag Registry.core cat nodes = some typed → n ∉ nodes.map (·.1) → typed n = cat n
  | [], _, _, _, h, _ => by cases h; rfl
  | (m, P) :: rest, cat, typed, n, h, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    obtain ⟨os, -, h⟩ := typeDag_cons h
    rw [typeDag_other h hn.2]; simp [Catalog.set, hn.1]

theorem typeDag_step {rest : List (String × NodeProgram Query)} {P : NodeProgram Query} {cat typed : Catalog}
    (h : typeDag Registry.core cat ((n, P) :: rest) = some typed) (hr : n ∉ rest.map (·.1)) :
    ∃ os, typeQ Registry.core cat P.create = some os ∧ typeDag Registry.core (cat.set n os) rest = some typed ∧
      typed n = some os := by
  obtain ⟨os, hos, h⟩ := typeDag_cons h
  exact ⟨os, hos, h, (typeDag_other h hr).trans (by simp [Catalog.set])⟩

/-- The part of `Supported` that is left after some nodes. -/
structure Rest (views : List (String × Query)) (vs : Core.Views) (cat all typed : Catalog)
    (nodes : List (String × ClosureNode Query)) : Prop where
  replaced : ∀ x ∈ nodes, x.2.program.incremental = none ∧ x.2.program.create.OrderFree
  distinct : (nodes.map (·.1)).Nodup
  fresh : ∀ x ∈ nodes, all x.1 = none ∧ x.1 ∉ views.map (·.1) ∧ vs.lookup x.1 = none
  wellTyped : typeDag Registry.core all (nodes.map fun x => (x.1, x.2.program)) = some typed
  exact : inexactView? Registry.core typed cat views nodes = none

variable {cat all typed : Catalog} {nodes rest : List (String × ClosureNode Query)}

theorem program_names (nodes : List (String × ClosureNode Query)) :
    (nodes.map fun x => (x.1, x.2.program)).map (·.1) = nodes.map (·.1) := by
  simp [List.map_map, Function.comp_def]

theorem Rest.table {P : NodeProgram Query} (h : Rest views vs cat all typed ((n, .table P) :: rest)) (hk : Known c views vs cat all) :
    P.incremental = none ∧ ∃ s os, all P.create.source = some s ∧ Typed P.create s os ∧
      Rest views vs (cat.set n os) (all.set n os) typed rest ∧ Known c views vs (cat.set n os) (all.set n os) := by
  obtain ⟨hinc, hof⟩ := h.replaced _ List.mem_cons_self
  obtain ⟨hn, hd⟩ := List.nodup_cons.1 h.distinct
  obtain ⟨f1, f2, f3⟩ := h.fresh _ List.mem_cons_self
  obtain ⟨os, h1, h2, h3⟩ := typeDag_step h.wellTyped (by rw [program_names]; exact hn)
  obtain ⟨s, hs, hq⟩ := typed_of_typeQ h1 hof
  refine ⟨hinc, s, os, hs, hq, ⟨fun x hx => h.replaced x (List.mem_cons_of_mem _ hx), hd, fun x hx => ?_, h2, ?_⟩,
    hk.table f1 f2 f3⟩
  · have hne : x.1 ≠ n := fun he => hn (he ▸ List.mem_map_of_mem (f := (·.1)) hx)
    have := h.fresh x (List.mem_cons_of_mem _ hx)
    exact ⟨by simpa [Catalog.set, hne] using this.1, this.2⟩
  · have := h.exact
    simp only [inexactView?, h3] at this
    exact this

theorem Rest.view (h : Rest views vs cat all typed ((n, .view q) :: rest)) (hk : Known c views vs cat all) :
    ∃ s os, all q.source = some s ∧ Typed q s os ∧
      Rest ((n, q) :: views) ((n, vs.plan (toRel q)) :: vs) cat (all.set n os) typed rest ∧
      Known c ((n, q) :: views) ((n, vs.plan (toRel q)) :: vs) cat (all.set n os) := by
  obtain ⟨-, hof⟩ := h.replaced _ List.mem_cons_self
  obtain ⟨hn, hd⟩ := List.nodup_cons.1 h.distinct
  obtain ⟨f1, f2, f3⟩ := h.fresh _ List.mem_cons_self
  obtain ⟨os, h1, h2, h3⟩ := typeDag_step h.wellTyped (by rw [program_names]; exact hn)
  obtain ⟨s, hs, hq⟩ := typed_of_typeQ h1 hof
  have hx := h.exact
  simp only [inexactView?] at hx
  split at hx
  · rename_i he
    refine ⟨s, os, hs, hq, ⟨fun x hx => h.replaced x (List.mem_cons_of_mem _ hx), hd, fun x hx => ?_, h2, hx⟩,
      hk.view f1 f2 hs hq he⟩
    have hne : x.1 ≠ n := fun he => hn (he ▸ List.mem_map_of_mem (f := (·.1)) hx)
    have := h.fresh x (List.mem_cons_of_mem _ hx)
    refine ⟨by simpa [Catalog.set, hne] using this.1, by simpa [hne] using this.2.1, ?_⟩
    simpa [List.lookup_cons, beq_eq_false_iff_ne.2 hne] using this.2.2
  · cases hx

/-- Running a closure in the one-table model. -/
abbrev OldRun (c : Ctx) (views : List (String × Query)) : List (String × ClosureNode Query) → Database → Outcome Database → Prop :=
  RunClosure (srcSem (core c)) queryReads queryUnfiltered views

/-- **Running the nodes says the same in both models**, for every statement about the tables
after the run. -/
theorem run_iff (E : Core.RunWorld) (inv : Core.Database → Prop) : ∀ (nodes : List (String × ClosureNode Query))
    {views : List (String × Query)} {vs : Core.Views} {cat all : Catalog} {db : Database},
    Rest views vs cat all typed nodes → Known c views vs cat all → Conforms cat db →
    (OldRun c views nodes db .failure ∨ ∃ d, OldRun c views nodes db (.success d)) ∧
    ((¬ OldRun c views nodes db .failure ∧ ∀ d, OldRun c views nodes db (.success d) → inv (toDb d)) ↔
      Core.Closure.Good E vs (toClosure nodes) (toDb db) inv)
  | [], views, vs, cat, all, db, _, _, _ => by
    refine ⟨.inr ⟨db, .nil _ _⟩, ?_⟩
    change _ ↔ Core.Closure.Good E vs [] _ inv
    rw [Core.Closure.good_nil]
    constructor
    · exact fun h => h.2 db (.nil _ _)
    · refine fun h => ⟨(nomatch ·), fun d' h' => ?_⟩
      cases h'; exact h
  | (n, .view q) :: rest, views, vs, cat, all, db, h, hk, hdb => by
    obtain ⟨s, os, -, -, h', hk'⟩ := h.view hk
    have ih := run_iff E inv rest h' hk' hdb
    simp only [OldRun, runClosure_view_iff]
    refine ⟨ih.1, ih.2.trans ?_⟩
    exact Core.Closure.good_view.symm
  | (n, .table P) :: rest, views, vs, cat, all, db, h, hk, hdb => by
    obtain ⟨hinc, s, os, hs, hq, h', hk'⟩ := h.table hk
    obtain ⟨T, U, hsrc⟩ := hk.2 _ s hs db hdb
    obtain ⟨h1, h2, h3⟩ := hsrc.node hq (E.at n) n
    have hnd : ¬ Old c views P.create db .divergence := hsrc.ends rfl hq
    have hsem : ∀ o, nodeSem (Old c views) n P db o ↔ Old c views P.create db o := fun o => by simp only [nodeSem, hinc]
    have hrun : ∀ o, OldRun c views ((n, .table P) :: rest) db o ↔
        (∃ t, Old c views P.create db (.success t) ∧ OldRun c views rest (setTable db n t) o) ∨
        (o = .failure ∧ Old c views P.create db .failure) := by
      intro o
      simp only [OldRun, runClosure_table_iff, hsem, hnd, and_false, or_false]
    change _ ∧ (_ ↔ Core.Closure.Good E vs ((n, .table (toRel P.create) []) :: toClosure rest) _ _)
    rw [Core.Closure.good_plain rfl]
    by_cases hf : ∀ r ∈ U, Fine P.create r
    · obtain ⟨hs2, hn2⟩ := h2 hf
      have hnf : ¬ Old c views P.create db .failure := fun hx => h1.1 hx hf
      have hconf : ∀ {t}, (result P.create T).Perm t → Conforms (cat.set n os) (setTable db n t) := by
        intro t hp m s' hm
        by_cases he : m = n
        · simp only [Catalog.set, he, ↓reduceIte, Option.some.injEq] at hm
          refine ⟨t, by simp [setTable, he], fun r hr => ?_⟩
          obtain ⟨r, hm', rfl⟩ := List.mem_map.1 (hp.mem_iff.2 hr)
          have hr := hsrc.sub r (List.mem_filter.1 hm').1
          exact hm ▸ out_schema c (hsrc.schema r hr) hq (hf r hr)
        · simp only [Catalog.set, he, ↓reduceIte] at hm
          simpa [setTable, he] using hdb m s' hm
      have ih := fun {t} (hp : (result P.create T).Perm t) => run_iff E inv rest h' hk' (hconf hp)
      constructor
      · rcases (ih (.refl _)).1 with hx | ⟨d, hx⟩
        · exact .inl ((hrun _).2 (.inl ⟨_, (hs2 _).2 (.refl _), hx⟩))
        · exact .inr ⟨d, (hrun _).2 (.inl ⟨_, (hs2 _).2 (.refl _), hx⟩)⟩
      · constructor
        · rintro ⟨ha, hb⟩ ch
          refine ⟨(hn2 ch).1, fun t' hp => ?_⟩
          obtain ⟨t, hp', rfl⟩ := perm_toTable ((hn2 ch).2.symm.trans hp)
          rw [← toDb_set]
          exact (ih hp').2.1 ⟨fun hx => ha ((hrun _).2 (.inl ⟨t, (hs2 t).2 hp', hx⟩)),
            fun d hx => hb d ((hrun _).2 (.inl ⟨t, (hs2 t).2 hp', hx⟩))⟩
        · intro hg
          have key : ∀ {t}, (result P.create T).Perm t → _ := fun {t} hp => (ih hp).2.2
            (by rw [toDb_set]; exact (hg .plain).2 _ ((hn2 .plain).2.trans (hp.map toRow)))
          refine ⟨fun hx => ?_, fun d hx => ?_⟩
          · rcases (hrun _).1 hx with ⟨t, ht, hx⟩ | ⟨-, hx⟩
            · exact (key ((hs2 t).1 ht)).1 hx
            · exact hnf hx
          · rcases (hrun _).1 hx with ⟨t, ht, hx⟩ | ⟨hx, -⟩
            · exact (key ((hs2 t).1 ht)).2 d hx
            · cases hx
    · have hx := (hrun .failure).2 (.inr ⟨rfl, h1.2 hf⟩)
      exact ⟨.inl hx, iff_of_false (fun h => h.1 hx) fun hg => hf (h3 .plain (hg .plain).1)⟩

/-- What an established verification says in the one-table model, for one content of the inputs. -/
structure OldHolds (c : Ctx) (nodes : List (String × ClosureNode Query)) (target : String) (db : Database)
    (post : Table → Prop) : Prop where
  succeeds : ∃ t, closureSem (srcSem (core c)) queryReads queryUnfiltered nodes target db (.success t)
  noFailure : ¬ closureSem (srcSem (core c)) queryReads queryUnfiltered nodes target db .failure
  post : ∀ t, closureSem (srcSem (core c)) queryReads queryUnfiltered nodes target db (.success t) → post t

theorem toClosure_cols (nodes : List (String × ClosureNode Query)) (target : String) :
    ((toClosure nodes).colsOf target).all Core.SqlType.storedAsIs = true := by
  unfold Core.Closure.colsOf
  induction nodes with
  | nil => rfl
  | cons x rest ih =>
    simp only [toClosure, List.map_cons, List.lookup_cons]
    split
    · cases x.2 <;> rfl
    · exact ih

theorem toClosure_all (nodes : List (String × ClosureNode Query)) :
    (toClosure nodes).all (·.2.isView) = nodes.all (·.2.isView) := by
  simp only [toClosure, List.all_map]
  exact congrArg (nodes.all ·) (funext fun x => by rcases x with ⟨_, _ | _⟩ <;> rfl)

/-- A target that is no view, and that the closure defines, is a table. -/
theorem table_target {target : String} : ∀ {nodes : List (String × ClosureNode Query)} {views : List (String × Query)},
    viewTarget? views nodes target = none → target ∈ nodes.map (·.1) →
    Core.Closure.hasTable (toClosure nodes) target = true ∧ nodes.all (·.2.isView) = false
  | (n, .table P) :: rest, views, h, ht => by
    refine ⟨?_, by simp [ClosureNode.isView]⟩
    by_cases hn : n = target
    · simp [Core.Closure.hasTable, toClosure, toNode, hn, Core.Node.isView]
    · simp only [viewTarget?, hn, ↓reduceIte] at h
      have := (table_target h ((List.mem_cons.1 ht).resolve_left (Ne.symm hn))).1
      simp only [Core.Closure.hasTable, toClosure, List.map_cons, List.any_cons, Bool.or_eq_true] at this ⊢
      exact .inr this
  | (n, .view q) :: rest, views, h, ht => by
    simp only [viewTarget?] at h
    split at h
    · cases h
    · rename_i hn
      obtain ⟨h1, h2⟩ := table_target h ((List.mem_cons.1 ht).resolve_left (Ne.symm hn))
      refine ⟨?_, by simp [h2]⟩
      simp only [Core.Closure.hasTable, toClosure, List.map_cons, List.any_cons, Bool.or_eq_true] at h1 ⊢
      exact .inr h1

theorem views_later {n : String} {p : Core.Rel} : ∀ {rest : List (String × ClosureNode Query)} {vs : Core.Views},
    vs.lookup n = some p → n ∉ rest.map (·.1) → (Core.Closure.views vs (toClosure rest)).lookup n = some p
  | [], _, h, _ => h
  | (m, .table _) :: rest, vs, h, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    exact views_later (rest := rest) (vs := vs) h hn.2
  | (m, .view q) :: rest, vs, h, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    refine views_later (rest := rest) (vs := (m, vs.plan (toRel q)) :: vs) ?_ hn.2
    simpa [List.lookup_cons, beq_eq_false_iff_ne.2 hn.1] using h

/-- A target that is a view over views: what both models evaluate. -/
theorem view_target {target : String} (hdb : Conforms cat db) : ∀ (nodes : List (String × ClosureNode Query))
    {views : List (String × Query)} {vs : Core.Views} {all : Catalog} {views' : List (String × Query)} {q : Query},
    Rest views vs cat all typed nodes → Known c views vs cat all → nodes.all (·.2.isView) = true →
    viewTarget? views nodes target = some (views', q) →
    ∃ vs' s os T U, Typed q s os ∧ Source c views' vs' q.source s db T U ∧
      (Core.Closure.views vs (toClosure nodes)).lookup target = some (vs'.plan (toRel q))
  | [], _, _, _, _, _, _, _, _, ht => by cases ht
  | (_, .table _) :: _, _, _, _, _, _, _, _, hall, _ => by simp [ClosureNode.isView] at hall
  | (n, .view q') :: rest, views, vs, all, views', q, h, hk, hall, ht => by
    obtain ⟨s, os, hs, hq, h', hk'⟩ := h.view hk
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [viewTarget?] at ht
    split at ht
    · rename_i hn
      subst hn
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      obtain ⟨T, U, hsrc⟩ := hk.2 _ s hs db hdb
      exact ⟨vs, s, os, T, U, hq, hsrc, views_later (vs := (n, vs.plan (toRel q')) :: vs) (by simp)
        (List.nodup_cons.1 h.distinct).1⟩
    · exact view_target hdb rest h' hk' hall.2 ht

/-- Without a possible failure every run ends. -/
theorem run_ends : ∀ (nodes : List (String × ClosureNode Query)) {views : List (String × Query)} {vs : Core.Views}
    {cat all : Catalog} {db : Database}, Rest views vs cat all typed nodes → Known c views vs cat all → Conforms cat db →
    ¬ OldRun c views nodes db .failure → ¬ OldRun c views nodes db .divergence
  | [], _, _, _, _, _, _, _, _, _ => (nomatch ·)
  | (n, .view q) :: rest, _, _, _, _, _, h, hk, hdb, hf => by
    obtain ⟨_, _, -, -, h', hk'⟩ := h.view hk
    simp only [OldRun, runClosure_view_iff] at hf ⊢
    exact run_ends rest h' hk' hdb hf
  | (n, .table P) :: rest, views, vs, cat, all, db, h, hk, hdb, hf => by
    obtain ⟨hinc, s, os, hs, hq, h', hk'⟩ := h.table hk
    obtain ⟨T, U, hsrc⟩ := hk.2 _ s hs db hdb
    have hnd : ¬ Old c views P.create db .divergence := hsrc.ends rfl hq
    have hsem : ∀ o, nodeSem (Old c views) n P db o ↔ Old c views P.create db o := fun o => by simp only [nodeSem, hinc]
    simp only [OldRun, runClosure_table_iff, hsem, not_or, not_exists, not_and, hnd, not_false_eq_true, implies_true,
      reduceCtorEq, false_implies, and_true, true_implies] at hf ⊢
    have hfine : ∀ r ∈ U, Fine P.create r := Classical.byContradiction fun hx => hf.2 ((hsrc.fails rfl hq).2 hx)
    intro t ht
    refine run_ends rest h' hk' (fun m s' hm => ?_) (hf.1 t ht)
    by_cases he : m = n
    · simp only [Catalog.set, he, ↓reduceIte, Option.some.injEq] at hm
      refine ⟨t, by simp [setTable, he], fun r hr => ?_⟩
      obtain ⟨r, hm', rfl⟩ := List.mem_map.1 (((hsrc.gives rfl hq hfine t).1 ht).mem_iff.2 hr)
      have hr := hsrc.sub r (List.mem_filter.1 hm').1
      exact hm ▸ out_schema c (hsrc.schema r hr) hq (hfine r hr)
    · simp only [Catalog.set, he, ↓reduceIte] at hm
      simpa [setTable, he] using hdb m s' hm

theorem Supported.start {nodes : List (String × ClosureNode Query)} (h : Supported cat nodes typed) :
    Rest [] [] cat cat typed nodes ∧ Known c [] [] cat cat :=
  ⟨⟨h.replaced, h.distinct, fun x hx => ⟨h.fresh x hx, by simp, rfl⟩, h.wellTyped, h.exact⟩,
    fun _ _ h => h, fun n s hn db hdb => by
      obtain ⟨rows, h1, h2⟩ := hdb n s hn
      exact ⟨rows, rows, Source.table (by simp) rfl h1 h2⟩⟩

/-- An established verification of the one-table model excludes a run that does not end. -/
theorem OldHolds.ends {target : String} {post : Table → Prop} (ho : OldHolds c nodes target db post)
    (h : Supported cat nodes typed) (hs : targetSupported nodes target = true) (hdb : Conforms cat db) :
    ¬ closureSem (srcSem (core c)) queryReads queryUnfiltered nodes target db .divergence := by
  obtain ⟨hr, hk⟩ := h.start (c := c)
  cases hv : viewTarget? [] nodes target with
  | none =>
    have hsem : ∀ o, closureSem (srcSem (core c)) queryReads queryUnfiltered nodes target db o ↔
        ∃ o', OldRun c [] nodes db o' ∧ output target o' = o := fun o => by simp only [closureSem, hv]
    rw [hsem]
    rintro ⟨_ | _ | _, hx, he⟩
    · rename_i d; cases hd : d target <;> simp [output, hd] at he
    · cases he
    · exact run_ends nodes hr hk hdb (fun hf => ho.noFailure ((hsem _).2 ⟨_, hf, rfl⟩)) hx
  | some p =>
    obtain ⟨views', q⟩ := p
    have hall : nodes.all (·.2.isView) = true := by simpa [targetSupported, hv] using hs
    obtain ⟨vs', s, os, T, U, hq, hsrc, -⟩ := view_target hdb nodes hr hk hall hv
    simp only [closureSem, hv, hall, ↓reduceIte]
    exact hsrc.ends rfl hq

/-- 題名: 1 表モデルの対応範囲の閉包と、宣言された列をもつ入力では、検証が成立することは、2 つのモデルで同じである

**An established verification means the same in both models.**

1 表モデルの対応範囲の閉包、宣言された列をもつどの入力、対象のテーブルについてのどの要求に対しても、
**1 表モデルで検証が成立することと、新しい中核で検証が成立することは、同じである。** 成立とは、成功する実行があり、
失敗しうる実行が無く、許されるどの結果も要求を満たすこと。したがって、この範囲では、モデルを置き換えても、成立していた
ことが成立しなくなることも、成立していなかったことが成立するようになることも無い。

変数:
* `h` — 閉包が 1 表モデルの対応範囲にある
* `ht`、`hs` — 対象は閉包のノードで、テーブルであるか、閉包が論理ビューだけである
* `hdb` — 入力のテーブルが、宣言された列をもつ
* `E` — 実行の環境。どの環境でも同じ結論になる
* `post` — 対象の行についての要求。例: どの行の金額も正である -/
theorem verified_iff {target : String} (h : Supported cat nodes typed) (ht : target ∈ nodes.map (·.1))
    (hs : targetSupported nodes target = true) (hdb : Conforms cat db) (E : Core.RunWorld) (post : Table → Prop) :
    OldHolds c nodes target db post ↔
      Core.Closure.Holds E (toClosure nodes) target (toDb db) fun t' => ∃ t, t' = toTable t ∧ post t := by
  obtain ⟨hr, hk⟩ := h.start (c := c)
  cases hv : viewTarget? [] nodes target with
  | none =>
    obtain ⟨h1, h2⟩ := table_target hv ht
    have hsem : ∀ o, closureSem (srcSem (core c)) queryReads queryUnfiltered nodes target db o ↔
        ∃ o', OldRun c [] nodes db o' ∧ output target o' = o := fun o => by simp only [closureSem, hv]
    obtain ⟨htot, hiff⟩ := run_iff E (fun D => ∃ t', D target = some t' ∧ ∃ t, t' = toTable t ∧ post t) nodes hr hk hdb
    rw [Core.Closure.holds_table (by rw [toClosure_all, h2]) h1, ← hiff]
    have hget : ∀ d : Database, (∃ t', toDb d target = some t' ∧ ∃ t, t' = toTable t ∧ post t) ↔ ∃ t, d target = some t ∧ post t := by
      intro d
      simp only [toDb, Option.map_eq_some_iff]
      constructor
      · rintro ⟨_, ⟨t, h3, rfl⟩, t', h4, h5⟩; exact ⟨t, h3, toTable_inj h4 ▸ h5⟩
      · rintro ⟨t, h3, h4⟩; exact ⟨_, ⟨t, h3, rfl⟩, t, rfl, h4⟩
    simp only [hget]
    constructor
    · intro ho
      refine ⟨fun hx => ho.noFailure ((hsem _).2 ⟨_, hx, rfl⟩), fun d hx => ?_⟩
      cases hd : d target with
      | none => exact absurd ((hsem _).2 ⟨_, hx, by simp [output, hd]⟩) ho.noFailure
      | some t => exact ⟨t, rfl, ho.post t ((hsem _).2 ⟨_, hx, by simp [output, hd]⟩)⟩
    · rintro ⟨hnf, hok⟩
      have hno : ¬ closureSem (srcSem (core c)) queryReads queryUnfiltered nodes target db .failure := by
        rw [hsem]
        rintro ⟨_ | _ | _, hx, he⟩
        · obtain ⟨t, h3, -⟩ := hok _ hx
          simp [output, h3] at he
        · exact hnf hx
        · cases he
      refine ⟨?_, hno, fun t hx => ?_⟩
      · obtain ⟨d, hx⟩ := htot.resolve_left hnf
        obtain ⟨t, h3, -⟩ := hok d hx
        exact ⟨t, (hsem _).2 ⟨_, hx, by simp [output, h3]⟩⟩
      · obtain ⟨_ | _ | _, hx, he⟩ := (hsem _).1 hx
        · obtain ⟨t', h3, h4⟩ := hok _ hx
          simp only [output, h3, Outcome.success.injEq] at he
          exact he ▸ h4
        · cases he
        · cases he
  | some p =>
    obtain ⟨views', q⟩ := p
    have hall : nodes.all (·.2.isView) = true := by simpa [targetSupported, hv] using hs
    obtain ⟨vs', s, os, T, U, hq, hsrc, hl⟩ := view_target hdb nodes hr hk hall hv
    have hsem : ∀ o, closureSem (srcSem (core c)) queryReads queryUnfiltered nodes target db o ↔ Old c views' q db o :=
      fun o => by simp only [closureSem, hv, hall, ↓reduceIte]
    rw [Core.Closure.holds_view_plain (toClosure_cols nodes target) (by rw [toClosure_all, hall]) hl]
    obtain ⟨h1, h2, h3⟩ := hsrc.node hq (E.at target) target
    constructor
    · intro ho ch
      have hf := Classical.byContradiction fun hf => ho.noFailure ((hsem _).2 (h1.2 hf))
      obtain ⟨h4, h5⟩ := h2 hf
      refine ⟨(h5 ch).1, fun t' hp => ?_⟩
      obtain ⟨t, hp', rfl⟩ := perm_toTable ((h5 ch).2.symm.trans hp)
      exact ⟨t, rfl, ho.post t ((hsem _).2 ((h4 t).2 hp'))⟩
    · intro hg
      have hf := h3 .plain (hg .plain).1
      obtain ⟨h4, h5⟩ := h2 hf
      refine ⟨⟨_, (hsem _).2 ((h4 _).2 (.refl _))⟩, fun hx => h1.1 ((hsem _).1 hx) hf, fun t hx => ?_⟩
      obtain ⟨t', he, hp⟩ := (hg .plain).2 _ ((h5 .plain).2.trans (((h4 t).1 ((hsem _).1 hx)).map toRow))
      exact toTable_inj he ▸ hp

end Flowtract.GoogleSql.Bridge
