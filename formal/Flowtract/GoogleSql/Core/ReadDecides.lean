import Flowtract.GoogleSql.Core.Alike
import Flowtract.GoogleSql.Core.Vary
import Flowtract.GoogleSql.Core.ReadSeveral

/-!
# Flowtract.GoogleSql.Core.ReadDecides — the columns that `Rel.partsIn` calls read decide the result

`Rel.partsIn` walks a plan down and says of every operator which columns of its rows are read. `Rel.follows` is the reason to believe it: change the tables in every other
column as you like, and whatever the engine may do over the one content, it may do over the other, with the same values in the columns that are read of the result, the same errors and
the same success. Said of every operator, also of those whose result is not fixed. `Rel.read_decides` (rows), `Rel.read_safe` (normal execution) and `Rel.read_decides_input` (the
input of an operator instead of a table) are what follows from it.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Expressions -/

private theorem flat_same {α β : Type} {f g : α → List β} {l : List α} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

private theorem or_l {a b : Bool} (h : a = true) : (a || b) = true := by simp [h]
private theorem or_r {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

variable {env : Env} {o o' : Cells} {os ts : List SqlType} {p S R : Columns}

/-- An expression that `Expr.sure` accepts has no error, on whatever row. -/
theorem Expr.sure_errs {e : Expr} {t : SqlType} {c : Cells} (h : e.sure = true) (ho : CellsTyped o os) (hc : CellsTyped c ts) (ht : e.type? os ts = some t) : (e.eval env o c).errs = [] := by
  simp only [Expr.sure, Bool.and_eq_true, List.isEmpty_iff] at h
  exact sizeOnly_nil (Expr.static_errs env ho hc e ht h.1.1) fun k hk => by have := e.size_errs env o c k hk; rw [h.1.2] at this; cases this

/-- On a row with all its columns it has a value. -/
theorem Expr.sure_ok {e : Expr} {t : SqlType} {r : Row} (h : e.sure = true) (ho : CellsTyped o os) (hc : r.Typed ts) (ht : e.type? os ts = some t) : (e.eval env o r.full).ok = true := by
  have he := Expr.sure_errs (env := env) h ho (cellsTyped_full.2 hc) ht
  simp only [Expr.sure, Bool.and_eq_true] at h
  rw [Expr.eval_alone (o' := Row.full []) h.2] at he ⊢
  exact e.eval_good env [] r he

theorem Expr.types_mem : ∀ {es : List Expr} {us : List SqlType}, Expr.types? os ts es = some us → ∀ e ∈ es, ∃ t, e.type? os ts = some t
  | e :: es, us, h, x, hx => by
    simp only [Expr.types?] at h
    split at h
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, ‹_›⟩
      · exact Expr.types_mem ‹_› x hx
    · cases h

theorem exprs_reads (hoo : ∀ i, p i = true → o[i]? = o'[i]?) {es : List Expr} (hp : Expr.outersAllList p es = true) (h : ∀ i, Expr.seesAny i es = true → S i = true) :
    Den.Reads S (exprsOf env o es) (exprsOf env o' es) := fun c c' e => by
  simp only [exprsOf, List.map_map]
  exact List.map_congr_left fun x hx => Expr.eval_sees hoo (Expr.outersList_iff.1 hp x hx) fun i hi => (mask_eq.1 e).2 i (h i (Expr.seesAny_mem hx hi))

/-- Each of the expressions reads the columns `S` only, or cannot fail. -/
theorem exprs_fits (ho : CellsTyped o os) (ho' : CellsTyped o' os) (hoo : ∀ i, p i = true → o[i]? = o'[i]?) {es : List Expr} (hp : Expr.outersAllList p es = true)
    (ht : ∀ e ∈ es, ∃ t, e.type? os ts = some t) (h : ∀ e ∈ es, (∀ i, e.sees i = true → S i = true) ∨ e.sure = true) : Den.Fits S ts (exprsOf env o es) (exprsOf env o' es) where
  errs c c' hc hc' e := by
    simp only [exprsOf, List.flatMap_map]
    refine flat_same fun x hx => ?_
    obtain ⟨t, ht⟩ := ht x hx
    rcases h x hx with hs | hs
    · rw [Expr.eval_sees hoo (Expr.outersList_iff.1 hp x hx) fun i hi => (mask_eq.1 e).2 i (hs i hi)]
    · rw [Expr.sure_errs hs ho hc ht, Expr.sure_errs hs ho' hc' ht]
  ok r r' hr hr' e := by
    simp only [rowOk, exprsOf, List.all_map]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    obtain ⟨t, ht⟩ := ht x hx
    simp only [Function.comp_apply]
    rcases h x hx with hs | hs
    · rw [Expr.eval_sees hoo (Expr.outersList_iff.1 hp x hx) fun i hi => (mask_eq.1 (mask_full e)).2 i (hs i hi)]
    · rw [Expr.sure_ok hs ho hr ht, Expr.sure_ok hs ho' hr' ht]

/-- What `readBy` names decides the columns `R` of what the expressions make. -/
theorem readBy_cells (hoo : ∀ i, p i = true → o[i]? = o'[i]?) {es : List Expr} (hp : Expr.outersAllList p es = true) {c c' : Cells} (e : mask (readBy es R) c = mask (readBy es R) c') :
    mask R ((exprsOf env o es).map (· c)) = mask R ((exprsOf env o' es).map (· c')) := by
  refine mask_eq.2 ⟨by simp [exprsOf], fun i hi => ?_⟩
  simp only [exprsOf, List.getElem?_map]
  cases he : es[i]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    rw [Expr.eval_sees hoo (Expr.outersList_iff.1 hp x (List.mem_of_getElem? he)) fun j hj => (mask_eq.1 e).2 j ?_]
    exact List.any_eq_true.2 ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.2 he, by simp [hi, hj]⟩

theorem mask_map {α β : Type} (f : α → β) {l l' : List α} (h : mask R l = mask R l') : mask R (l.map f) = mask R (l'.map f) :=
  mask_eq.2 ⟨by simpa using (mask_eq.1 h).1, fun i hi => by simp only [List.getElem?_map, (mask_eq.1 h).2 i hi]⟩

theorem readBy_or {es : List Expr} : ∀ e ∈ es, (∀ i, e.sees i = true → readBy es R i = true) ∨ e.sure = true := fun e he => by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
  cases hs : e.sure
  · exact .inl fun i hi => List.any_eq_true.2 ⟨(e, j), List.mk_mem_zipIdx_iff_getElem?.2 hj, by simp [hi, hs]⟩
  · exact .inr rfl

/-! ## Aggregates -/

/-- An aggregate that `AggCall.sure` accepts has no error. -/
theorem AggCall.sure_errs {D : Decls} {w : World} (hw : w.Conforms D.contracts) {a : AggCall} {us : List SqlType} {t : SqlType} (h : a.sure = true) (ht : a.fn.type? D us = some t) (s : Site)
    (ord : Shuffle Row) {rows : List Row} (hr : ∀ r ∈ rows, r.Typed us) : (a.fn.run w s ord rows).errs = [] := by
  simp only [AggCall.sure, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h
  exact sizeOnly_nil (AggFn.Safe.errs hw ht s ord hr (AggFn.safe_of h.1.1 _)) fun k hk => by have := AggFn.size_errs w s ord rows a.fn k hk; rw [h.1.2] at this; cases this

/-- **The aggregates of one group**, over rows that agree in the columns that are read: each reads its arguments there, or cannot fail and nobody reads its value. -/
theorem aggs_like {D : Decls} {w : World} (hw : w.Conforms D.contracts) (ho : CellsTyped o os) (ho' : CellsTyped o' os) (hoo : ∀ i, p i = true → o[i]? = o'[i]?) {aggs : List AggCall}
    {ch ch' : Choice} (hc : ch'.here.order = ch.here.order) {s : Site} {keys : List Expr} (hp : ∀ a ∈ aggs, Expr.outersAllList p a.args = true) (ht : ∀ a ∈ aggs, ∃ us t, Expr.types? os ts a.args = some us ∧ a.fn.type? D us = some t) (i : Nat) :
    (∀ g g' : List Row, (∀ r ∈ g, r.Typed ts) → (∀ r ∈ g', r.Typed ts) → g.map (mask (readInGroups keys aggs R)) = g'.map (mask (readInGroups keys aggs R)) →
      Den.Values (fun j => R (keys.length + j)) ((aggSpec w aggs ch s o).kept i g) ((aggSpec w aggs ch' s o').kept i g')) ∧
    ∀ g g' : List Cells, (∀ c ∈ g, CellsTyped c ts) → (∀ c ∈ g', CellsTyped c ts) → g.map (mask (readInGroups keys aggs R)) = g'.map (mask (readInGroups keys aggs R)) →
      Den.Early (fun j => R (keys.length + j)) ((aggSpec w aggs ch s o).early i g) ((aggSpec w aggs ch' s o').early i g') := by
  have reads : ∀ a ∈ aggs.zipIdx, (R (keys.length + a.2) = true ∨ a.1.sure = false) → ∀ j, Expr.seesAny j a.1.args = true → readInGroups keys aggs R j = true := fun a ha h j hj =>
    or_r (List.any_eq_true.2 ⟨a, ha, by rcases h with h | h <;> simp [h, hj]⟩)
  have mem : ∀ a ∈ aggs.zipIdx, a.1 ∈ aggs := fun a ha => List.fst_mem_of_mem_zipIdx ha
  constructor
  · intro g g' hg hg' e
    have same : ∀ a ∈ aggs.zipIdx, (R (keys.length + a.2) = true ∨ a.1.sure = false) → g.map (rowOf (exprsOf w.env o a.1.args)) = g'.map (rowOf (exprsOf w.env o' a.1.args)) := fun a ha h =>
      map_through e fun r _ r' _ x => (exprs_reads hoo (hp _ (mem a ha)) (reads a ha h)).row x
    have none : ∀ a ∈ aggs.zipIdx, a.1.sure = true → ∀ {x : Cells} {g : List Row} (c : Shuffle Row) (s : Site), CellsTyped x os → (∀ r ∈ g, r.Typed ts) → (a.1.fn.run w s c (g.map (rowOf (exprsOf w.env x a.1.args)))).errs = [] :=
      fun a ha h x g c s hx hg => by
        obtain ⟨us, t, h1, h2⟩ := ht _ (mem a ha)
        exact AggCall.sure_errs hw h h2 s c fun r hr => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr; exact rowOf_typed hx (hg y hy) h1
    refine ⟨?_, ?_, mask_eq.2 ⟨by simp [Den.AggSpec.kept, aggSpec], fun j hj => ?_⟩⟩
    · simp only [Den.AggSpec.kept, aggSpec, List.map_map, List.flatMap_map, Function.comp_apply]
      refine flat_same fun a ha => ?_
      cases h : a.1.sure
      · rw [same a ha (.inr h), hc]
      · rw [none a ha h _ _ ho hg, none a ha h _ _ ho' hg']
    · simp only [Den.AggSpec.kept, aggSpec, List.map_map, List.all_map]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun a => forall_congr' fun ha => ?_
      simp only [Function.comp_apply]
      cases h : a.1.sure
      · rw [same a ha (.inr h), hc]
      · rw [AggFn.run_good w _ _ _ _ (none a ha h _ _ ho hg), AggFn.run_good w _ _ _ _ (none a ha h _ _ ho' hg')]
    · simp only [Den.AggSpec.kept, aggSpec, List.map_map, List.getElem?_map, List.getElem?_zipIdx]
      cases h : aggs[j]? with
      | none => rfl
      | some a =>
        have := same (a, j) (List.mk_mem_zipIdx_iff_getElem?.2 h) (.inl hj)
        simp only [Option.map_some, Function.comp_apply, this, hc]
  · intro g g' hg hg' e
    have same : ∀ a ∈ aggs.zipIdx, (R (keys.length + a.2) = true ∨ a.1.sure = false) → g.map (cellsOf (exprsOf w.env o a.1.args)) = g'.map (cellsOf (exprsOf w.env o' a.1.args)) := fun a ha h =>
      map_through e fun r _ r' _ x => (exprs_reads hoo (hp _ (mem a ha)) (reads a ha h)).cells x
    have none : ∀ a ∈ aggs.zipIdx, a.1.sure = true → ∀ {x : Cells} {g : List Cells} (c : Shuffle Row) (s : Site), CellsTyped x os → (∀ r ∈ g, CellsTyped r ts) →
        (Den.onCellRows (exprsOf w.env x a.1.args) (a.1.fn.run w s c) g).errs = [] := fun a ha h x g c s hx hg => by
      obtain ⟨us, t, h1, h2⟩ := ht _ (mem a ha)
      unfold Den.onCellRows
      split
      · rename_i rows e
        exact AggCall.sure_errs hw h h2 s c (fullRows_typed (fun y hy => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact cellsOf_typed hx (hg z hz) h1) e)
      · rfl
    refine ⟨?_, mask_eq.2 ⟨by simp [Den.AggSpec.early, aggSpec], fun j hj => ?_⟩⟩
    · simp only [Den.AggSpec.early, aggSpec, List.map_map, List.flatMap_map, Function.comp_apply]
      refine flat_same fun a ha => ?_
      cases h : a.1.sure
      · unfold Den.onCellRows; rw [same a ha (.inr h), hc]
      · exact (none a ha h (ch.here.order (i * aggs.length + a.2)) _ ho hg).trans (none a ha h (ch'.here.order (i * aggs.length + a.2)) _ ho' hg').symm
    · simp only [Den.AggSpec.early, aggSpec, List.map_map, List.getElem?_map, List.getElem?_zipIdx]
      cases h : aggs[j]? with
      | none => rfl
      | some a =>
        have := same (a, j) (List.mk_mem_zipIdx_iff_getElem?.2 h) (.inl hj)
        simp only [Option.map_some, Function.comp_apply, Den.onCellRows, this, hc]


/-! ## The row outside -/

mutual
private theorem Expr.outers_mono {p q : Nat → Bool} (h : ∀ i, p i = true → q i = true) : ∀ {e : Expr}, e.outersAll p = true → e.outersAll q = true
  | .col _, _ | .lit _ _, _ => rfl
  | .outer j, x => h j x
  | .call _ as, x | .safe _ as, x | .conn _ as, x => Expr.outersList_mono h (es := as) x
  | .ite c a b, x => by
    simp only [Expr.outersAll, Bool.and_eq_true] at x ⊢
    exact ⟨⟨Expr.outers_mono h x.1.1, Expr.outers_mono h x.1.2⟩, Expr.outers_mono h x.2⟩
  | .ifNull a b, x => by
    simp only [Expr.outersAll, Bool.and_eq_true] at x ⊢
    exact ⟨Expr.outers_mono h x.1, Expr.outers_mono h x.2⟩
private theorem Expr.outersList_mono {p q : Nat → Bool} (h : ∀ i, p i = true → q i = true) : ∀ {es : List Expr}, Expr.outersAllList p es = true → Expr.outersAllList q es = true
  | [], _ => rfl
  | e :: es, x => by
    simp only [Expr.outersAllList, Bool.and_eq_true] at x ⊢
    exact ⟨Expr.outers_mono h x.1, Expr.outersList_mono h x.2⟩
end

private theorem Rel.outers_mono {p q : Nat → Bool} (h : ∀ i, p i = true → q i = true) : ∀ {r : Rel}, r.outersAll p = true → r.outersAll q = true := by
  intro r
  induction r <;> intro x <;> simp only [Rel.outersAll, Bool.and_eq_true, List.all_eq_true] at x ⊢
  case filter ih | unnest ih => exact ⟨Expr.outers_mono h x.1, ih x.2⟩
  case project ih | limit ih | call ih => exact ⟨Expr.outersList_mono h x.1, ih x.2⟩
  case join ih1 ih2 => exact ⟨⟨Expr.outers_mono h x.1.1, ih1 x.1.2⟩, ih2 x.2⟩
  case union ih1 ih2 | recur ih1 ih2 => exact ⟨ih1 x.1, ih2 x.2⟩
  case agg ih => exact ⟨⟨Expr.outersList_mono h x.1.1, fun a ha => Expr.outersList_mono h (x.1.2 a ha)⟩, ih x.2⟩
  case window ih => exact ⟨⟨⟨Expr.outersList_mono h x.1.1.1, Expr.outersList_mono h x.1.1.2⟩, Expr.outersList_mono h x.1.2⟩, ih x.2⟩
  case distinct ih | rowwise ih | table ih => exact ih x
  case apply ih1 ih2 => exact ih2 x

/-- Rows outside that agree in the columns a subquery reads have or lack these columns alike. -/
theorem Rel.finds_same {q : Rel} {c c' : Cells} (h : ∀ i, q.looks i = true → c[i]? = c'[i]?) : q.finds c = q.finds c' := by
  have go : ∀ {c c' : Cells}, (∀ i, q.looks i = true → c[i]? = c'[i]?) → q.finds c = true → q.finds c' = true := fun {c c'} h x => Rel.outers_of fun i hi => by
    have e : (c'.getD i none).isSome = (c.getD i none).isSome := by simp only [List.getD_eq_getElem?_getD, h i hi]
    refine e.trans (Decidable.byContradiction fun hn => ?_)
    rw [Bool.not_eq_true] at hn
    have : q.outersAll (fun j => decide (j ≠ i)) = true := Rel.outers_mono (fun j hj => by
      refine decide_eq_true fun hji => ?_
      subst hji; rw [hn] at hj; cases hj) x
    simp only [Rel.looks, this] at hi; cases hi
  exact Bool.eq_iff_iff.2 ⟨go h, go fun i hi => (h i hi).symm⟩

/-! ## A recursion whose iterations make choices of their own -/

private theorem rounds_from {d : Bool} {step step' : Nat → List Row → Den} : ∀ {f i : Nat} {seen new : List Row}, (∀ j t, i ≤ j → step j t = step' j t) →
    Den.rounds d step f i seen new = Den.rounds d step' f i seen new
  | 0, _, _, _, _ => rfl
  | f + 1, i, seen, new, h => by
    by_cases e : new = []
    · subst e; rw [Den.rounds_empty, Den.rounds_empty]
    · rw [Den.rounds_some e, Den.rounds_some e, h i new (Nat.le_refl _)]
      exact congrArg _ (funext fun n => rounds_from fun j t hj => h j t (Nat.le_of_succ_le hj))

private theorem rounds_choose {κ : Type} [Inhabited κ] {d : Bool} {step : Nat → List Row → Den} {step' : κ → Nat → List Row → Den} {P : Row → Prop} (hP : ∀ i t, (∀ r ∈ t, P r) → ∀ r ∈ (step i t).rows, P r)
    (hs : ∀ i t, (∀ r ∈ t, P r) → ∃ c, step i t = step' c i t) : ∀ {f i : Nat} {seen new : List Row}, (∀ r ∈ new, P r) →
      ∃ k : Nat → κ, Den.rounds d step f i seen new = Den.rounds d (fun i t => step' (k i) i t) f i seen new
  | 0, _, _, _, _ => ⟨fun _ => default, rfl⟩
  | f + 1, i, seen, new, hp => by
    by_cases e : new = []
    · subst e; exact ⟨fun _ => default, by rw [Den.rounds_empty, Den.rounds_empty]⟩
    · obtain ⟨c, hc⟩ := hs i new hp
      obtain ⟨k, hk⟩ := rounds_choose (d := d) hP hs (f := f) (i := i + 1) (seen := seen ++ Den.fresh d seen (step i new).rows) (new := Den.fresh d seen (step i new).rows)
        (fun r hr => hP i _ hp r (Den.mem_fresh hr))
      refine ⟨fun j => if j = i then c else k j, ?_⟩
      have tail : ∀ n : List Row, Den.rounds d (fun j t => step' (if j = i then c else k j) j t) f (i + 1) (seen ++ n) n = Den.rounds d (fun j t => step' (k j) j t) f (i + 1) (seen ++ n) n :=
        fun n => rounds_from fun j t hj => by rw [ite_eq_right (by omega)]
      rw [Den.rounds_some e, Den.rounds_some e]
      simp only [↓reduceIte, ← hc]
      unfold Den.turn
      split
      · exact congrArg _ (hk.trans (tail _).symm)
      · rfl

/-! ## The plan -/

private instance {w : World} : Inhabited ({w' : World // w.Varies w'} × Choice) := ⟨⟨w, .refl w⟩, .plain⟩

private theorem goneCell_same {k : SubKind} {cs cs' : List Cells} (h : cs.map (mask k.reads) = cs'.map (mask k.reads)) : Den.goneCell k cs = Den.goneCell k cs' := by
  cases k with
  | «exists» => simp only [Den.goneCell, show cs.isEmpty = cs'.isEmpty by simpa only [List.isEmpty_map] using congrArg List.isEmpty h]
  | scalar =>
    match cs, cs' with
    | [], [] => rfl
    | [], _ :: _ | _ :: _, [] => cases h
    | c :: _, c' :: _ => simp only [Den.goneCell, List.headD_eq_head?_getD, List.head?_eq_getElem?, (mask_eq.1 (List.cons.inj h).1).2 0 rfl]

/-- 意味: `q` の上の 2 つの計算が、列 `R` では同じこと。結果だけでなく、読む行が 1 行も無いときに返す行（`Rel.hollow`）も。 -/
def Rel.Twin (w w' : World) (R : Columns) (q : Rel) (db db' : Database) (ch ch' : Choice) (s s' : Site) (o o' : Cells) : Prop :=
  Den.Alike R (q.den w db ch s o) (q.den w' db' ch' s' o') ∧ (q.hollow w ch s o).map (mask R) = (q.hollow w' ch' s' o').map (mask R)

private theorem Rel.Twin.in {w w1 w' : World} {q : Rel} {db db' : Database} {ch ch' : Choice} {s s' : Site} (h : q.Twin w w1 R db db' ch ch' s s' o o') (ha : w1.Agree s' w') :
    q.Twin w w' R db db' ch ch' s s' o o' := by
  unfold Rel.Twin at h ⊢
  rw [Rel.den_agree _ _ _ ha, Rel.hollow_agree _ _ ha]; exact h

/-- **Whatever the engine may do over the one content, it may do over the other** (`Rel.read_decides`), said so that it can be proved operator by operator: with the early rows, with what a subquery
gives over no row, and at another place of the same node: the external answers are moved along (`World.Varies`). -/
theorem Rel.follows {w : World} : ∀ (q : Rel) {D : Decls} {db db' : Database} {R p : Columns} {os ts : List SqlType}, w.Conforms D.contracts → D.Given db → D.Given db' →
    q.type? D os = some ts → q.outersAll p = true →
      (∀ n S, (Rel.scan n, S) ∈ q.partsIn R → ∀ t t', db n = some t → db' n = some t' → (t.map (mask S)).Perm (t'.map (mask S))) →
        ∀ (s s' : Site) (o o' : Cells), s.node = s'.node → s.above = s'.above → CellsTyped o os → CellsTyped o' os → (∀ i, p i = true → o[i]? = o'[i]?) → ∀ ch, ∃ w' ch', w.Varies w' ∧ q.Twin w w' R db db' ch ch' s s' o o'
  | .scan n, _, db, db', R, _, _, _, _, hd, hd', ht, _, hb, s, s', o, o', _, _, _, _, _, ch => by
    obtain ⟨t, e, -⟩ := hd n _ ht
    obtain ⟨t', e', -⟩ := hd' n _ ht
    obtain ⟨sh, hs⟩ := (ch.here.order 0).like (hb n R (List.mem_singleton.2 rfl) t t' e e')
    refine ⟨w, .node { order := fun _ => sh } fun _ => .plain, .refl w, ?_, rfl⟩
    simp only [Rel.den, e, e']
    exact ⟨hs.symm, rfl, rfl, rfl, rfl⟩
  | .values _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ch => ⟨w, ch, .refl w, by simp only [Rel.den]; exact .refl, rfl⟩
  | .filter e q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' t hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.under e.drops) (s'.under e.drops) o o' sn (by simp [sa]) ho ho' hoo _
      obtain ⟨hc, hh⟩ := tw
      have hW := hv.conforms hw
      have re : Den.Reads (fun i => R i || e.sees i) [e.eval w.env o] [e.eval w.env o'] := fun c c' x => by
        simp only [List.map_cons, List.map_nil, Expr.eval_sees (env := w.env) hoo hp.1 fun i hi => (mask_eq.1 x).2 i (or_r hi)]
      obtain ⟨pt, h⟩ := hc.filter (q.den_given hw hd t _ _ ho) (q.den_given hW hd' t _ _ ho') (R := R) (fun i => or_l) re ch.here.part
      refine ⟨w1, .node { part := pt } fun _ => c, hv, by simp only [Rel.den, hv.env]; exact h, ?_⟩
      simp only [Rel.hollow, hv.env]
      exact filter_through hh (fun c _ c' _ x => by rw [re.one x]) fun c _ c' _ x => mask_mono (fun i => or_l) x
    · cases ht
  | .project es q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' t hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo _
      have hV : w.Varies (w.glue s' fun _ => w1) := World.glue_varies fun _ => hv
      have hW := hV.conforms hw
      obtain ⟨hc, hh⟩ := tw.in (w' := w.glue s' fun _ => w1) (World.glue_agree 0 hv.env)
      have cell : ∀ c c' : Cells, mask (readBy es R) c = mask (readBy es R) c' → mask R (cellsOf (exprsOf w.env o es) c) = mask R (cellsOf (exprsOf w.env o' es) c') := fun c c' x => by
        simpa [cellsOf, Function.comp_def] using mask_map EDen.cell (readBy_cells (env := w.env) hoo hp.1 x)
      obtain ⟨pt, h⟩ := hc.project (q.den_given hw hd t _ _ ho) (q.den_given hW hd' t _ _ ho') (R := R)
        (exprs_fits (env := w.env) ho ho' hoo hp.1 (fun e he => Expr.types_mem ht e he) readBy_or) (fun c c' _ _ x => cell c c' x)
        (fun r r' x => by simpa [rowOf, Function.comp_def] using mask_map EDen.val (readBy_cells (env := w.env) hoo hp.1 (mask_full x))) ch.here.part
      refine ⟨_, .node { part := pt } fun _ => c, hV, by simp only [Rel.den]; exact h, ?_⟩
      simp only [Rel.hollow, List.map_map]
      exact map_through hh fun c _ c' _ x => cell c c' x
    · cases ht
  | .distinct q, _, db, db', R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' t hp (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo _
      have hV : w.Varies (w.glue s' fun _ => w1) := World.glue_varies fun _ => hv
      have hW := hV.conforms hw
      obtain ⟨hc, hh⟩ := tw.in (w' := w.glue s' fun _ => w1) (World.glue_agree 0 hv.env)
      refine ⟨_, .node { part := ch.here.part } fun _ => c, hV, by simp only [Rel.den]; exact hc.distinct _, ?_⟩
      simp only [Rel.hollow]; exact congrArg _ (Den.same_all hh)
    · cases ht
  | .unnest e outer q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' t hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) ((s.at 0).under (!outer)) ((s'.at 0).under (!outer)) o o' sn (by simp [sa]) ho ho' hoo _
      have hV : w.Varies (w.glue s' fun _ => w1) := World.glue_varies fun _ => hv
      have hW := hV.conforms hw
      obtain ⟨hc, -⟩ := tw.in (w' := w.glue s' fun _ => w1) ((World.glue_agree 0 hv.env).under _)
      have re : Den.Reads (fun i => R i || e.sees i) [e.eval w.env o] [e.eval w.env o'] := fun c c' x => by
        simp only [List.map_cons, List.map_nil, Expr.eval_sees (env := w.env) hoo hp.1 fun i hi => (mask_eq.1 x).2 i (or_r hi)]
      obtain ⟨pt, h⟩ := hc.unnest (q.den_given hw hd t _ _ ho) (q.den_given hW hd' t _ _ ho') (R := R) (fun i => or_l) re (outer := outer) (gone := s.above) ch.here.part
      exact ⟨_, .node { part := pt } fun _ => c, hV, by simp only [Rel.den, ← sa]; exact h, rfl⟩
    · cases ht
  | .union l r, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i el er
      obtain ⟨w1, c, hv, tw⟩ := Rel.follows l hw hd hd' el hp.1 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_left _ x))) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo _
      obtain ⟨w2, c2, hv2, tw2⟩ := Rel.follows r hw hd hd' er hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_right _ x))) (s.at 1) (s'.at 1) o o' sn sa ho ho' hoo _
      let W := w.glue s' fun i => if i = 0 then w1 else w2
      have hV : w.Varies W := World.glue_varies fun i => by show w.Varies (if _ then _ else _); split <;> assumption
      have hW := hV.conforms hw
      obtain ⟨hc, hh⟩ := tw.in (w' := W) (World.glue_agree 0 hv.env)
      obtain ⟨hc2, hh2⟩ := tw2.in (w' := W) (World.glue_agree 1 hv2.env)
      refine ⟨W, .node {} fun i => if i = 0 then c else c2, hV, by simp only [Rel.den]; exact hc.union hc2, ?_⟩
      simp only [Rel.hollow, List.map_append]
      exact congr (congrArg _ hh) hh2
    · cases ht
  | .join k wl wr on l r, D, db, db', R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i el er
      split at ht
      · rename_i hwl
        obtain ⟨w1, c, hv, tw⟩ := Rel.follows l hw hd hd' el hp.1.2 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_left _ x))) (s.left k) (s'.left k) o o' sn (by simp [Site.left, sa]) ho ho' hoo _
        obtain ⟨w2, c2, hv2, tw2⟩ := Rel.follows r hw hd hd' er hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_right _ x))) (s.right k) (s'.right k) o o' sn (by simp [Site.right, sa]) ho ho' hoo _
        let W := w.glue s' fun i => if i = 0 then w1 else w2
        have hV : w.Varies W := World.glue_varies fun i => by show w.Varies (if _ then _ else _); split <;> assumption
        have hW := hV.conforms hw
        obtain ⟨hc, -⟩ := tw.in (w' := W) (World.glue_agree 0 hv.env)
        obtain ⟨hc2, -⟩ := tw2.in (w' := W) (World.glue_agree 1 hv2.env)
        obtain ⟨pt, h⟩ := Den.Alike.join (T := fun i => R i || on.sees i) (wl := wl) (wr := wr) (on := on.eval w.env o) (on' := on.eval w.env o')
          (fun c c' x => Expr.eval_sees hoo hp.1.1 fun i hi => (mask_eq.1 x).2 i (or_r hi)) (k := k) (gl := s.above || l.drops) (gr := s.above || r.drops) (joined := ch.here.joined) hc hc2
          (fun c h => (l.den_given hw hd el _ _ ho c h).length.trans hwl.1.symm) ch.here.part
        exact ⟨W, .node { part := pt, joined := ch.here.joined } fun i => if i = 0 then c else c2, hV, by simp only [Rel.den, ← sa]; exact h.mono fun i => or_l, rfl⟩
      · cases ht
    · cases ht
  | .agg keys aggs q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true, List.all_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      split at ht
      · rename_i ks us hk ha
        obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' e hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo _
        have hV := World.call_varies (s := s) (s' := s') hv
        have hW := hV.conforms hw
        obtain ⟨hc, hh⟩ := tw.in (World.call_agree (s := s) hv)
        have mem := aggTypes?_mem ha
        have like := fun (ch' : Choice) (hc : ch'.here.order = ch.here.order) => aggs_like (R := R) (ts := ts) hw ho ho' hoo hc (s := s) (keys := keys) hp.1.2 mem
        have fits : Den.Fits (readInGroups keys aggs R) ts (exprsOf w.env o keys ++ (aggSpec w aggs ch s o).args) (exprsOf w.env o' keys ++ (aggSpec w aggs ch s o').args) := by
          rw [aggSpec_args, aggSpec_args, ← exprsOf_append, ← exprsOf_append]
          refine exprs_fits (env := w.env) ho ho' hoo (p := p) ?_ (fun e he => ?_) fun e he => ?_
          · refine Expr.outersList_iff.2 fun e he => ?_
            rcases List.mem_append.1 he with he | he
            · exact Expr.outersList_iff.1 hp.1.1 e he
            · obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he; exact Expr.outersList_iff.1 (hp.1.2 a ha) e he
          · rcases List.mem_append.1 he with he | he
            · exact Expr.types_mem hk e he
            · obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
              obtain ⟨us, _, h1, -⟩ := mem a ha
              exact Expr.types_mem h1 e he
          · rcases List.mem_append.1 he with he | he
            · exact .inl fun i hi => or_l (Expr.seesAny_mem he hi)
            · obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
              cases hs : e.sure
              · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
                refine .inl fun i hi => or_r (List.any_eq_true.2 ⟨(a, j), List.mk_mem_zipIdx_iff_getElem?.2 hj, ?_⟩)
                have : a.sure = false := by
                  simp only [AggCall.sure, Bool.and_eq_false_iff, List.all_eq_false]
                  exact .inr ⟨e, he, by simp [hs]⟩
                simp [Expr.seesAny_mem he hi, this]
              · exact .inr rfl
        obtain ⟨pt, h⟩ := hc.agg (q.den_given hw hd e _ _ ho) (q.den_given hW hd' e _ _ ho') (R := R)
          (exprs_reads (env := w.env) hoo hp.1.1 fun i => or_l) fits (by simp [aggSpec])
          (fun i g g' x y z => by have := (like ch rfl i).1 g g' x y z; simpa [exprsOf] using this) (fun i g g' x y z => by have := (like ch rfl i).2 g g' x y z; simpa [exprsOf] using this)
          (place := ch.here.place) ch.here.part
        refine ⟨_, .node { ch.here with part := pt } fun _ => c, hV, by simp only [Rel.den]; rw [aggSpec_moved (World.call_moved sn)]; exact h, ?_⟩
        cases keys with
        | cons => rfl
        | nil =>
          simp only [Rel.hollow, List.map_cons, List.map_nil]
          rw [aggSpec_moved (World.call_moved sn)]
          refine congrArg (fun z => [z]) ?_
          have := ((like (.node { ch.here with part := pt } fun _ => c) rfl 1).2 _ _ (q.hollow_typed hw e _ _ ho) (q.hollow_typed hW e _ _ ho') hh).cell
          simp only [List.length_nil, Nat.zero_add] at this
          exact this
      · cases ht
    · cases ht
  | .window part order f args q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' e hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo _
      have hV := World.call_varies (s := s) (s' := s') hv
      have hW := hV.conforms hw
      obtain ⟨hc, -⟩ := tw.in (World.call_agree (s := s) hv)
      have r1 := exprs_reads (env := w.env) hoo hp.1.1.1 (S := fun i => R i || (Expr.seesAny i part || (Expr.seesAny i (order.map (·.1)) || Expr.seesAny i args))) fun i hi => or_r (or_l hi)
      have r2 := exprs_reads (env := w.env) hoo hp.1.1.2 (S := fun i => R i || (Expr.seesAny i part || (Expr.seesAny i (order.map (·.1)) || Expr.seesAny i args))) fun i hi => or_r (or_r (or_l hi))
      have r3 := exprs_reads (env := w.env) hoo hp.1.2 (S := fun i => R i || (Expr.seesAny i part || (Expr.seesAny i (order.map (·.1)) || Expr.seesAny i args))) fun i hi => or_r (or_r (or_r hi))
      have fits : Den.Fits (fun i => R i || (Expr.seesAny i part || (Expr.seesAny i (order.map (·.1)) || Expr.seesAny i args))) ts
          (exprsOf w.env o part ++ exprsOf w.env o (order.map (·.1)) ++ exprsOf w.env o args) (exprsOf w.env o' part ++ exprsOf w.env o' (order.map (·.1)) ++ exprsOf w.env o' args) :=
        Den.Reads.fits fun c c' x => by simp only [List.map_append, r1 c c' x, r2 c c' x, r3 c c' x]
      obtain ⟨g, g₂, pt, h⟩ := hc.window (q.den_given hw hd e _ _ ho) (q.den_given hW hd' e _ _ ho') (R := R) (fun i => or_l) r1 r2 r3 fits (dirs := order.map (·.2)) (run := winRun w f ch s)
        (fun j => ch.here.order (2 * j)) ch.here.early (place := ch.here.place) ch.here.part
      let c' : Choice := .node { ch.here with order := fun n => if n % 2 = 0 then g (n / 2) else ch.here.order n, early := g₂, part := pt } fun _ => c
      have run : winRun (w.call s s' w1) f c' s' = winRun w f ch s := by
        rw [winRun_moved (World.call_moved sn)]
        funext j rows i
        have : c'.here.order (2 * j + 1) = ch.here.order (2 * j + 1) := by show (if _ then _ else _) = _; rw [ite_eq_right (by omega)]
        unfold winRun; rw [this]
      have even : (fun j => c'.here.order (2 * j)) = g := funext fun j => by show (if _ then _ else _) = _; rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]
      refine ⟨_, c', hV, ?_, rfl⟩
      simp only [Rel.den]
      rw [run, even]
      exact h
    · cases ht
  | .limit order n q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' e hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo _
      have hV : w.Varies (w.glue s' fun _ => w1) := World.glue_varies fun _ => hv
      have hW := hV.conforms hw
      obtain ⟨hc, hh⟩ := tw.in (w' := w.glue s' fun _ => w1) (World.glue_agree 0 hv.env)
      obtain ⟨sh, pt, h⟩ := hc.limit (q.den_given hw hd e _ _ ho) (q.den_given hW hd' e _ _ ho') (R := R) (fun i => or_l) (exprs_reads (env := w.env) hoo hp.1 fun i => or_r) (dirs := order.map (·.2)) (n := n)
        (ch.here.order 0) ch.here.part
      refine ⟨_, .node { order := fun _ => sh, part := pt } fun _ => c, hV, by simp only [Rel.den]; exact h, ?_⟩
      simp only [Rel.hollow, Span.cut, List.map_take, List.map_drop]
      rw [Den.maps_mono (fun i => or_l) hh]
      rfl
    · cases ht
  | .call f consts args q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    obtain ⟨ts, e⟩ : ∃ ts, q.type? _ _ = some ts := by
      simp only [Rel.type?] at ht
      split at ht
      · exact ⟨_, ‹_›⟩
      · cases ht
    obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' e hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo _
    have hV := World.call_varies (s := s) (s' := s') hv
    have hW := hV.conforms hw
    obtain ⟨hc, -⟩ := tw.in (World.call_agree (s := s) hv)
    obtain ⟨pt, h⟩ := hc.call (q.den_given hw hd e _ _ ho) (q.den_given hW hd' e _ _ ho') (R := R) (fun i => or_l) (exprs_reads (env := w.env) hoo hp.1 fun i => or_r)
      (ext := fun i r => oneValue (extRun w f consts s i [r])) (place := ch.here.place) ch.here.part
    exact ⟨_, .node { part := pt, place := ch.here.place } fun _ => c, hV, by simp only [Rel.den]; rw [extRun_moved (World.call_moved sn)]; exact h, rfl⟩
  | .rowwise f consts is n q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    obtain ⟨ts, e⟩ : ∃ ts, q.type? _ _ = some ts := by
      simp only [Rel.type?] at ht
      split at ht
      · exact ⟨_, ‹_›⟩
      · cases ht
    obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' e hp (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo _
    have hV := World.call_varies (s := s) (s' := s') hv
    have hW := hV.conforms hw
    obtain ⟨hc, -⟩ := tw.in (World.call_agree (s := s) hv)
    exact ⟨_, .node { place := ch.here.place } fun _ => c, hV, by simp only [Rel.den]; rw [extRun_moved (World.call_moved sn)]; exact hc.rowwise (fun i => or_l) fun i hi => or_r (by simpa using hi), rfl⟩
  | .table f consts q, _, db, db', R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    obtain ⟨ts, e⟩ : ∃ ts, q.type? _ _ = some ts := by
      simp only [Rel.type?] at ht
      split at ht
      · exact ⟨_, ‹_›⟩
      · cases ht
    obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' e hp (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo _
    have hV := World.call_varies (s := s) (s' := s') hv
    have hW := hV.conforms hw
    obtain ⟨hc, -⟩ := tw.in (World.call_agree (s := s) hv)
    exact ⟨_, .node ch.here fun _ => c, hV, by
      simp only [Rel.den]
      unfold tableRun
      rw [extRun_moved (World.call_moved sn)]; exact hc.table, rfl⟩
  | .recur d b st, D, db, db', R, p, _, ts, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    obtain ⟨tb, tst, -⟩ := Rel.type?_recur ht
    obtain ⟨w1, c, hv, tw⟩ := Rel.follows b hw hd hd' tb hp.1 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_left _ x))) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo (ch.kid 0)
    obtain ⟨k, hk⟩ := rounds_choose (κ := {w' : World // w.Varies w'} × Choice) (d := d) (P := fun r => r.Typed ts)
      (step := fun i t => st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) o)
      (step' := fun c i t => st.den c.1.1 (db'.set workName t) c.2 ((s'.at 1).at i) o')
      (fun i t ht' => (st.den_given (D := D.set workName ts) hw (hd.set ht') tst (ch.kid (i + 1)) ((s.at 1).at i) ho).rows)
      (fun i t ht' => by
        obtain ⟨w2, c, hv, hc, -⟩ := Rel.follows st (D := D.set workName ts) (R := .all) hw (hd.set ht') (hd'.set ht') tst hp.2 (fun n S x u u' hu hu' => by
          by_cases hn : n = workName
          · subst hn
            simp only [Database.set, ↓reduceIte, Option.some.injEq] at hu hu'
            rw [← hu, ← hu']
          · simp only [Database.set, hn, ↓reduceIte] at hu hu'
            exact hb n S (List.mem_cons_of_mem _ (List.mem_append_right _ x)) u u' hu hu') ((s.at 1).at i) ((s'.at 1).at i) o o' sn sa ho ho' hoo (ch.kid (i + 1))
        exact ⟨(⟨w2, hv⟩, c), hc.eq⟩)
      (f := iterationLimit) (i := 0) (seen := Den.fresh d [] (b.den w db (ch.kid 0) (s.at 0) o).rows) (new := Den.fresh d [] (b.den w db (ch.kid 0) (s.at 0) o).rows)
      (fun r hr => (b.den_given hw hd tb (ch.kid 0) (s.at 0) ho).rows r (Den.mem_fresh hr))
    let G := w.glue (s'.at 1) fun i => (k i).1.1
    let W := w.glue s' fun i => if i = 0 then w1 else G
    have hV : w.Varies W := World.glue_varies fun i => by
      show w.Varies (if _ then _ else _)
      split
      · exact hv
      · exact World.glue_varies fun i => (k i).1.2
    obtain ⟨hc, -⟩ := tw.in (w' := W) (World.glue_agree 0 hv.env)
    have sub : ∀ i, (k i).1.1.Agree ((s'.at 1).at i) W := fun i => (World.glue_agree (s := s'.at 1) (f := fun i => (k i).1.1) i (k i).1.2.env).trans ((World.glue_agree (f := fun i => if i = 0 then w1 else G) 1 rfl).at i)
    refine ⟨W, .node {} fun i => match i with | 0 => c | i + 1 => (k i).2, hV, ?_, rfl⟩
    have key : Den.recur d (b.den w db (ch.kid 0) (s.at 0) o) (fun i t => st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) o) =
        Den.recur d (b.den W db' c (s'.at 0) o') fun i t => st.den W (db'.set workName t) (k i).2 ((s'.at 1).at i) o' := by
      rw [← hc.eq, show (fun i t => st.den W (db'.set workName t) (k i).2 ((s'.at 1).at i) o') = _ from funext fun i => funext fun t => Rel.den_agree _ _ _ (sub i) _]
      unfold Den.recur Den.turn
      split
      · exact congrArg _ hk
      · rfl
    simp only [Rel.den]
    rw [key]
    exact .refl
  | .apply k n sub q, D, db, db', R, p, _, _, hw, hd, hd', ht, hp, hb, s, s', o, o', sn, sa, ho, ho', hoo, ch => by
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      split at ht
      · rename_i hln
        have he : ∃ us, sub.type? D ts = some us := by
          split at ht
          · exact ⟨_, ‹_›⟩
          · exact ⟨_, ‹_›⟩
          · cases ht
        obtain ⟨us, he⟩ := he
        obtain ⟨w1, c, hv, tw⟩ := Rel.follows q hw hd hd' e hp (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_right _ x))) (s.at 0) (s'.at 0) o o' sn sa ho ho' hoo (ch.kid 0)
        have hc0 := tw.1
        have tq := q.den_given hw hd e (ch.kid 0) (s.at 0) ho
        have tq0 := q.den_given (hv.conforms hw) hd' e c (s'.at 0) ho'
        -- One subquery on two rows that agree in the columns it reads.
        have one : ∀ (i i' : Nat) (x x' : Cells), CellsTyped x ts → CellsTyped x' ts →
            mask (fun i => R i || sub.looks i) x = mask (fun i => R i || sub.looks i) x' → ∃ v : {w' : World // w.Varies w'} × Choice,
              Den.subVal k (sub.den w db (ch.kid (i + 1)) ((s.at 1).at i) x) = Den.subVal k (sub.den v.1.1 db' v.2 ((s'.at 1).at i') x') ∧
              Den.subMore k (sub.den w db (ch.kid (i + 1)) ((s.at 1).at i) x) = Den.subMore k (sub.den v.1.1 db' v.2 ((s'.at 1).at i') x') ∧
              subGone w k sub (ch.kid (i + 1)) ((s.at 1).at i) x = subGone v.1.1 k sub v.2 ((s'.at 1).at i') x' := by
          intro i i' x x' hx hx' q
          have lk : ∀ i, sub.looks i = true → x[i]? = x'[i]? := fun i hi => (mask_eq.1 q).2 i (or_r hi)
          obtain ⟨w2, c2, hv2, h1, h2⟩ := Rel.follows sub (p := fun i => sub.looks i) (R := k.reads) hw hd hd' he Rel.outers_looks (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_left _ x)))
            ((s.at 1).at i) ((s'.at 1).at i') x x' sn sa hx hx' lk (ch.kid (i + 1))
          refine ⟨(⟨w2, hv2⟩, c2), h1.subVal, h1.subMore, ?_⟩
          unfold subGone
          rw [Rel.finds_same lk, goneCell_same h2, show ((s.at 1).at i).above = ((s'.at 1).at i').above from sa]
        obtain ⟨g, hg⟩ := choose_each (κ := {w' : World // w.Varies w'} × Choice) (l := (q.den w db (ch.kid 0) (s.at 0) o).rows) (l' := (q.den w1 db' c (s'.at 0) o').rows)
          (P := fun j x x' v => Den.subVal k (sub.den w db (ch.kid (j + 1 + 1)) ((s.at 1).at (j + 1)) x.full) = Den.subVal k (sub.den v.1.1 db' v.2 ((s'.at 1).at (j + 1)) x'.full) ∧
            Den.subMore k (sub.den w db (ch.kid (j + 1 + 1)) ((s.at 1).at (j + 1)) x.full) = Den.subMore k (sub.den v.1.1 db' v.2 ((s'.at 1).at (j + 1)) x'.full) ∧
              subGone w k sub (ch.kid (j + 1 + 1)) ((s.at 1).at (j + 1)) x.full = subGone v.1.1 k sub v.2 ((s'.at 1).at (j + 1)) x'.full)
          fun j x x' e1 e2 => one (j + 1) (j + 1) _ _ (tq _ (Den.rows_reach (List.mem_of_getElem? e1))) (tq0 _ (Den.rows_reach (List.mem_of_getElem? e2))) (mask_full (at_through hc0.rows e1 e2))
        obtain ⟨v0, h01, h02, -⟩ := one 0 0 (absent n) (absent n) (hln ▸ cellsTyped_absent ts) (hln ▸ cellsTyped_absent ts) rfl
        generalize hD : q.den w db (ch.kid 0) (s.at 0) o = d at hc0 tq hg
        generalize hD' : q.den w1 db' c (s'.at 0) o' = d' at hc0 tq0 hg
        have len : d.rows.length = d'.rows.length := by simpa using congrArg List.length hc0.rows
        generalize hbb : (d.ok && d.rows.zipIdx.all fun x => (Den.subVal k (sub.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full)).ok) = b
        obtain ⟨a, hs⟩ := hc0.settle (rfl : b = b) (ch.here.part 1)
        have ts1 := tq.settle b (ch.here.part 1)
        have ts2 := tq0.settle b a
        obtain ⟨g', hg'⟩ := choose_each (κ := {w' : World // w.Varies w'} × Choice) (l := (d.settle b (ch.here.part 1)).reach) (l' := (d'.settle b a).reach)
          (P := fun j x x' v => Den.subVal k (sub.den w db (ch.kid (d.rows.length + ch.here.place j + 1 + 1)) ((s.at 1).at (d.rows.length + ch.here.place j + 1)) x) =
              Den.subVal k (sub.den v.1.1 db' v.2 ((s'.at 1).at (d'.rows.length + j + 1)) x') ∧
            Den.subMore k (sub.den w db (ch.kid (d.rows.length + ch.here.place j + 1 + 1)) ((s.at 1).at (d.rows.length + ch.here.place j + 1)) x) =
              Den.subMore k (sub.den v.1.1 db' v.2 ((s'.at 1).at (d'.rows.length + j + 1)) x') ∧
              subGone w k sub (ch.kid (d.rows.length + ch.here.place j + 1 + 1)) ((s.at 1).at (d.rows.length + ch.here.place j + 1)) x =
                subGone v.1.1 k sub v.2 ((s'.at 1).at (d'.rows.length + j + 1)) x')
          fun j x x' e1 e2 => one _ _ _ _ (ts1 _ (List.mem_of_getElem? e1)) (ts2 _ (List.mem_of_getElem? e2)) (at_through hs.reach e1 e2)
        let kids : Nat → {w' : World // w.Varies w'} × Choice := fun i => match i with | 0 => v0 | i + 1 => if i < d'.rows.length then g i else g' (i - d'.rows.length)
        have kid1 : ∀ j, j < d'.rows.length → kids (j + 1) = g j := fun j h => by show (if _ then _ else _) = _; rw [ite_eq_left h]
        have kid2 : ∀ j, kids (d'.rows.length + j + 1) = g' j := fun j => by
          show (if _ then _ else _) = _
          rw [ite_eq_right (by omega), show d'.rows.length + j - d'.rows.length = j by omega]
        let G := w.glue (s'.at 1) fun i => (kids i).1.1
        let W := w.glue s' fun i => if i = 0 then w1 else G
        have hV : w.Varies W := World.glue_varies fun i => by
          show w.Varies (if _ then _ else _)
          split
          · exact hv
          · exact World.glue_varies fun i => (kids i).1.2
        have hsub : ∀ i, (kids i).1.1.Agree ((s'.at 1).at i) W := fun i =>
          (World.glue_agree (s := s'.at 1) (f := fun i => (kids i).1.1) i (kids i).1.2.env).trans ((World.glue_agree (f := fun i => if i = 0 then w1 else G) 1 rfl).at i)
        have dW : ∀ i x, sub.den W db' (kids i).2 ((s'.at 1).at i) x = sub.den (kids i).1.1 db' (kids i).2 ((s'.at 1).at i) x := fun i x => Rel.den_agree _ _ _ (hsub i) _
        have gW : ∀ i x, subGone W k sub (kids i).2 ((s'.at 1).at i) x = subGone (kids i).1.1 k sub (kids i).2 ((s'.at 1).at i) x := fun i x => by
          unfold subGone; rw [Rel.hollow_agree _ _ (hsub i)]
        have qW : q.den W db' c (s'.at 0) o' = d' := (Rel.den_agree _ _ _ (World.glue_agree (f := fun i => if i = 0 then w1 else G) 0 hv.env) _).trans hD'
        have lt : ∀ {j : Nat} {x : Row}, d'.rows[j]? = some x → j < d'.rows.length := fun h => (List.getElem?_eq_some_iff.1 h).1
        have ready : (d'.ok && d'.rows.zipIdx.all fun x => (Den.subVal k (sub.den W db' (kids (x.2 + 1)).2 ((s'.at 1).at (x.2 + 1)) x.1.full)).ok) = b := by
          rw [← hbb, hc0.ok]
          refine congrArg _ (all_through (idx_through hc0.rows) fun x hx x' hx' q => ?_).symm
          have at1 := List.mem_zipIdx_iff_getElem?.1 hx
          have at2 := List.mem_zipIdx_iff_getElem?.1 hx'
          have q2 : x.2 = x'.2 := (Prod.mk.inj q).2
          rw [← q2] at at2 ⊢
          rw [dW (x.2 + 1), kid1 _ (lt at2), (hg x.2 _ _ at1 at2).1]
        have := Den.Alike.append (R := R) (S := fun i => R i || sub.looks i) (d := d) (d' := d')
          (one := fun i c => Den.subVal k (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c)) (one' := fun i c => Den.subVal k (sub.den W db' (kids (i + 1)).2 ((s'.at 1).at (i + 1)) c))
          (more := fun i c => Den.subMore k (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c) ++ subGone w k sub (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c)
          (more' := fun i c => Den.subMore k (sub.den W db' (kids (i + 1)).2 ((s'.at 1).at (i + 1)) c) ++ subGone W k sub (kids (i + 1)).2 ((s'.at 1).at (i + 1)) c)
          (part := ch.here.part) (part' := fun _ => a) (place := ch.here.place) (place' := id) hc0 (fun i => or_l)
          (fun j x x' e1 e2 => by
            have := hg j x x' e1 e2
            simp only [dW (j + 1), gW (j + 1)]
            simp only [kid1 _ (lt e2)]
            exact ⟨this.1, by rw [this.2.1, this.2.2]⟩)
          (by rw [hbb, ready]; exact hs)
          (fun j x x' e1 e2 => by
            rw [hbb] at e1; rw [ready] at e2
            have := hg' j x x' e1 e2
            simp only [id, dW (d'.rows.length + j + 1), gW (d'.rows.length + j + 1)]
            simp only [kid2]
            exact ⟨this.1, by rw [this.2.1, this.2.2]⟩)
        subst hD
        have h01 := h01.trans (congrArg (Den.subVal k) (dW 0 _).symm)
        have h02 := h02.trans (congrArg (Den.subMore k) (dW 0 _).symm)
        exact ⟨W, .node { part := fun _ => a } fun i => match i with | 0 => c | i + 1 => (kids i).2, hV, by
          simp only [Rel.den]
          rw [show q.den W db' (Choice.kid (.node { part := fun _ => a } fun i => match i with | 0 => c | i + 1 => (kids i).2) 0) (s'.at 0) o' = d' from qW]
          exact ⟨this.rows, this.ok, Eq.trans (congrArg (· ++ _) this.errs) (congrArg (fun z : EDen => _ ++ z.errs) h01),
            this.late, by
              simp only [Den.apply, List.map_append]
              exact Eq.trans (congrArg (· ++ _) this.lone) (congrArg (fun z : List Cell => _ ++ (z.map fun v => absent n ++ [v]).map (mask R)) h02)⟩, rfl⟩
      · cases ht
    · cases ht

/-- 題名: 読まれない列の値を変えても、計画の結果は、読まれる列では変わらず、起こりうるエラーも変わらない

テーブルの 2 つの内容 `db` と `db'` が、計画の読むどのテーブルについても、読まれるとされる列だけを見れば、並べ替えると同じ行を持つとする。
このとき、`db` の上でエンジンがどう選んでも（`ch`）、`db'` の上に、同じことの起こる選び方と外部の答え `w'` がある。`w'` のどの呼び出しも、`w` の、同じノードのどこかの呼び出しと同じ答えをするので、`w` の守る契約を、どれも守る（`World.Varies.conforms`）。同じこととは、結果の行の、列 `R` の値が、順序も含めて同じで、成功するかと、起こりうるエラーも
同じことである。値の決まらない演算（`LIMIT`、`ANY_VALUE` など）も含めて、演算の種類のすべてについて述べる。
値が読まれなくても失敗しうる式や集計が読む列は、読まれる列に入っている（`readBy`、`readInGroups`）。

述べていないこと: 結果のうち読まれない列の値。`w'` での、外部の呼び出しのほかの答え。

変数:
* `q` — 計画。例: ビューを開き、条件を下の場所に置いた、文の計画
* `R` — その結果のうち、読まれる列
* `D`、`os`、`ts` — 型を決める宣言と、外側の行の型と、結果の行の型
* `w`、`w'` — 外部の答え
* `s` — 計画の中の場所
* `p` — 外側の行の列のうち、計画の読むもの
* `o`、`o'` — 外側の行。`p` の列の値は同じ
* `ch`、`ch'` — エンジンの選択 -/
theorem Rel.read_decides {w : World} (q : Rel) {D : Decls} {db db' : Database} {R p : Columns} {os ts : List SqlType} (hw : w.Conforms D.contracts) (hd : D.Given db) (hd' : D.Given db')
    (ht : q.type? D os = some ts) (hp : q.outersAll p = true)
    (hb : ∀ n S, (Rel.scan n, S) ∈ q.partsIn R → ∀ t t', db n = some t → db' n = some t' → (t.map (mask S)).Perm (t'.map (mask S)))
    (s : Site) (o o' : Cells) (ho : CellsTyped o os) (ho' : CellsTyped o' os) (hoo : ∀ i, p i = true → o[i]? = o'[i]?) (ch : Choice) :
    ∃ w' ch', w.Varies w' ∧ (q.den w db ch s o).rows.map (mask R) = (q.den w' db' ch' s o').rows.map (mask R) ∧ (q.den w db ch s o).ok = (q.den w' db' ch' s o').ok ∧
      (q.den w db ch s o).errs = (q.den w' db' ch' s o').errs :=
  let ⟨w', ch', hv, h, _⟩ := q.follows hw hd hd' ht hp hb s s o o' rfl rfl ho ho' hoo ch
  ⟨w', ch', hv, h.rows, h.ok, h.errs⟩

/-- 題名: 読まれる列の値が同じ内容の 1 つの上で、大きさのほかの理由で失敗しない計画は、どの内容の上でも、大きさのほかの理由で失敗しない

`Rel.read_decides` から出る、正常な実行についての帰結。大きさのエラーとは、行数、行番号、配列や文字列の長さなどが INT64 に収まらないことである（`NoSize` は、それが無いこと）。証明目標は、大きさが収まる実行のどれでもエラーが無いことを
述べる（`Closure.Goal` の `SizeFits`）。テーブルの 1 つの内容 `db'` の上で、エンジンがどう選んでも、外部の呼び出しの答えを同じノードの中でどう入れ替えても（`w'`）、大きさが収まるならエラーが無いとする。
このとき、読まれる列だけを見れば同じ行を持つ `db` の上でも、大きさが収まるならエラーは無い。

変数:
* `q` — 計画
* `db`、`db'` — テーブルの 2 つの内容。計画の読む列では、並べ替えると同じ行を持つ
* `w`、`w'` — 外部の答え -/
theorem Rel.read_safe {w : World} (q : Rel) {D : Decls} {db db' : Database} {R : Columns} {os ts : List SqlType} (hw : w.Conforms D.contracts) (hd : D.Given db) (hd' : D.Given db')
    (ht : q.type? D os = some ts) (hb : ∀ n S, (Rel.scan n, S) ∈ q.partsIn R → ∀ t t', db n = some t → db' n = some t' → (t.map (mask S)).Perm (t'.map (mask S)))
    (s : Site) (o : Cells) (ho : CellsTyped o os) (h : ∀ w' ch, w.Varies w' → NoSize (q.den w' db' ch s o).errs → (q.den w' db' ch s o).errs = []) (ch : Choice) :
    NoSize (q.den w db ch s o).errs → (q.den w db ch s o).errs = [] :=
  let ⟨w', ch', hv, _, _, e⟩ := q.read_decides (p := .all) hw hd hd' ht (Rel.outers_of fun _ _ => rfl) hb s o o ho ho (fun _ _ => rfl) ch
  e ▸ h w' ch' hv

/-- 題名: 演算が、入力の 2 つの計算のどちらの行を読んでも、読まれる列の値が同じなら、結果は、読まれる列では変わらず、起こりうるエラーも変わらない

`Rel.read_decides` を、計画の途中にある演算の入力について述べたもの。計画 `q` が入力を読む所を名前 `n` とし、その行を、同じ問い合わせの 2 つの計算の行 `t` と `t'` にする。読まれるとされる
どの列の集まり `S` についても、2 つの計算の行が、その列だけを見れば並べ替えると同じなら、`t` を読んで起こりうることは、`t'` を読んでも起こりうる。

述べていないこと: 2 つの計算の行が、読まれる列で違うとき。入力の行のうち、早く計算されるもの。

変数:
* `q` — 入力を名前 `n` で読む計画。例: 結合と、その上の集約
* `t`、`t'` — 入力の行の、2 つの計算
* `us` — 入力の行の型
* `w`、`w'` — 外部の答え。`w'` は `w` の守る契約をどれも守る -/
theorem Rel.read_decides_input {w : World} (q : Rel) {n : String} {us : List SqlType} {t t' : Table} {D : Decls} {db : Database} {R : Columns} {os ts : List SqlType} (hw : w.Conforms D.contracts)
    (hd : D.Given db) (hu : ∀ r ∈ t, r.Typed us) (hu' : ∀ r ∈ t', r.Typed us) (ht : q.type? (D.set n us) os = some ts)
    (hb : ∀ S, (Rel.scan n, S) ∈ q.partsIn R → (t.map (mask S)).Perm (t'.map (mask S)))
    (s : Site) (o : Cells) (ho : CellsTyped o os) (ch : Choice) :
    ∃ w' ch', w.Varies w' ∧ (q.den w (db.set n t) ch s o).rows.map (mask R) = (q.den w' (db.set n t') ch' s o).rows.map (mask R) ∧
      (q.den w (db.set n t) ch s o).ok = (q.den w' (db.set n t') ch' s o).ok ∧ (q.den w (db.set n t) ch s o).errs = (q.den w' (db.set n t') ch' s o).errs :=
  q.read_decides (p := .all) (D := D.set n us) hw (hd.set hu) (hd.set hu') ht (Rel.outers_of fun _ _ => rfl) (fun m S hm u u' e e' => by
    by_cases h : m = n
    · subst h
      simp only [Database.set, ↓reduceIte, Option.some.injEq] at e e'
      rw [← e, ← e']; exact hb S hm
    · simp only [Database.set, h, ↓reduceIte] at e e'
      cases e.symm.trans e'; exact .refl _) s o o ho ho (fun _ _ => rfl) ch

/-! ## Another evaluation for every row that reads -/

private theorem perm_flat {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a (List.mem_cons_self ..)).append (perm_flat fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Mixed evaluations count as one**, for an operator that makes its rows for each of `L` from the rows of the item `x`: with an evaluation of its own for each of `L` the plan above reads rows
that agree, where it reads them, with those of a single evaluation. `make` says what the operator does; it has to respect the columns read of the item. -/
theorem Rel.read_mixed {w : World} (q : Rel) {n : String} {us : List SqlType} {D : Decls} {db : Database} {R : Columns} {os ts : List SqlType} {same : Callee → Bool} (hw : w.Conforms D.contracts)
    (hs : D.SameFor same) (hd : D.Given db) (ht : q.type? (D.set n us) os = some ts) {x : Rel} {reads : Columns} {os' xs : List SqlType} (hx : x.type? D os' = some xs)
    (hl : x.loose ⟨fun _ => false, same⟩ reads = false) {ox : Row} (hox : CellsTyped ox.full os') {α : Type} (L : List α) (make : α → Table → Table)
    (typed : ∀ a ∈ L, ∀ t, (∀ r ∈ t, r.Typed xs) → ∀ r ∈ make a t, r.Typed us)
    (hm : ∀ a ∈ L, ∀ t t', (∀ r ∈ t, r.Typed xs) → (∀ r ∈ t', r.Typed xs) → (t.map (mask reads)).Perm (t'.map (mask reads)) → ∀ S, (Rel.scan n, S) ∈ q.partsIn R →
      ((make a t).map (mask S)).Perm ((make a t').map (mask S)))
    (c0 : Choice) (s0 : Site) (h0 : (x.den w db c0 s0 ox.full).errs = []) (c : Nat → Choice) (sx : Nat → Site) (hn : ∀ i, (sx i).node = s0.node) (hc : ∀ i, (x.den w db (c i) (sx i) ox.full).errs = [])
    (s : Site) (o : Cells) (ho : CellsTyped o os) (ch : Choice) :
    let many := L.zipIdx.flatMap fun a => make a.1 (x.den w db (c a.2) (sx a.2) ox.full).rows
    let once := L.flatMap fun a => make a (x.den w db c0 s0 ox.full).rows
    ∃ w' ch', w.Varies w' ∧ (q.den w (db.set n many) ch s o).rows.map (mask R) = (q.den w' (db.set n once) ch' s o).rows.map (mask R) ∧
      (q.den w (db.set n many) ch s o).ok = (q.den w' (db.set n once) ch' s o).ok ∧ (q.den w (db.set n many) ch s o).errs = (q.den w' (db.set n once) ch' s o).errs := by
  intro many once
  have tx : ∀ c s, ∀ r ∈ (x.den w db c s ox.full).rows, r.Typed xs := fun c s => (x.den_given hw hd hx c s hox).rows
  have e : once = L.zipIdx.flatMap fun a => make a.1 (x.den w db c0 s0 ox.full).rows := by
    show L.flatMap _ = _
    conv => lhs; rw [← List.zipIdx_map_fst 0 L, List.flatMap_map]
  have hb : db.BagEq db := fun n => by cases db n <;> simp
  refine q.read_decides_input hw hd (fun r hr => ?_) (fun r hr => ?_) ht (fun S hS => ?_) s o ho ch
  · obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
    exact typed _ (List.fst_mem_of_mem_zipIdx ha) _ (tx _ _) r hr
  · obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
    exact typed a ha _ (tx _ _) r hr
  · rw [e, List.map_flatMap, List.map_flatMap]
    exact perm_flat fun a ha => hm a.1 (List.fst_mem_of_mem_zipIdx ha) _ _ (tx _ _) (tx _ _)
      (Rel.steady_seen x hw hs hd hd hb hl hx Rel.outers_looks (c a.2) c0 (sx a.2) s0 ox ox (hn _) hox hox (fun _ _ => rfl) (hc _) h0) S hS

theorem row_append {a b : Row} {ts us : List SqlType} (ha : a.Typed ts) (hb : b.Typed us) : Row.Typed (a ++ b) (ts ++ us) :=
  cellsTyped_full.1 (by rw [show (a ++ b).full = a.full ++ b.full from List.map_append]; exact (cellsTyped_full.2 ha).append (cellsTyped_full.2 hb))

/-- 意味: 左の行 `ls` のそれぞれについて、右の行 `rs i`（`i` は左の行の番号）を相手にして、結合 `k` が作る行。`k` は、右の相手の無い行を残す種類（FULL）ではないとする。 -/
def Rel.pairedWith (k : JoinKind) (wr : Nat) (on : CellFn) (ls : List Row) (rs : Nat → List Row) : List Row :=
  ls.zipIdx.flatMap fun a => Den.leftRows k.outerLeft wr a.1 (Den.matched on a.1 (rs a.2))

/-- 題名: 計算し直しても読まれる列の変わらない項目を、結合の相手の行ごとに計算し直しても、起こりうることは、1 回だけ計算したときに起こりうることに限られる

`step_read_again` が、所について、前提が無ければ読まれる列の値が同じだと述べることと、`Rel.read_decides_input` とを、結合についてつなぐ。結合の右側の項目 `r` が、結合の行のうち読まれる列 `T` と、結合の条件の読む列について、
計算し直すと変わりうる問い合わせ（`Rel.loose`）でないとする。左の行ごとに別の計算の行（`c i`）を相手にして結合した行を、上の計画 `q` が読んで起こりうることは、右側を 1 回だけ計算したモデルの結合の行を読んでも、起こりうる。
結果の列 `R` の値も、成功するかも、起こりうるエラーも同じである。計算し直しは、左の行ごとに違ってよい。

述べていないこと: 右の相手の無い行も残す結合（FULL）。左側の項目を計算し直すとき。結合の入力の計算が失敗するとき。早く計算される、入力の行。

変数:
* `q` — 結合の結果を名前 `n` で読む計画。例: 結合の上の集約
* `k`、`wl`、`wr`、`on`、`l`、`r` — 結合の種類、左と右の列の数、条件、左と右の項目
* `T` — 結合の行のうち、`q` の読む列
* `cj`、`sj` — 右側を 1 回だけ計算する結合の、エンジンの選択と場所
* `c` — 左の行の番号ごとの、右側の計算の選択 -/
theorem Rel.read_mixed_join {w : World} (q : Rel) {n : String} {us : List SqlType} {D : Decls} {db : Database} {R T : Columns} {os oj ts : List SqlType} {same : Callee → Bool}
    (hw : w.Conforms D.contracts) (hs : D.SameFor same) (hd : D.Given db) (ht : q.type? (D.set n us) os = some ts) (hT : ∀ S, (Rel.scan n, S) ∈ q.partsIn R → S.Sub T)
    {k : JoinKind} {wl wr : Nat} {on : Expr} {l r : Rel} (hk : k.outerRight = false) (hj : (Rel.join k wl wr on l r).type? D oj = some us)
    (hl : r.loose ⟨fun _ => false, same⟩ (fun i => T (wl + i) || on.sees (wl + i)) = false) {out : Row} (hout : CellsTyped out.full oj)
    (cj : Choice) (sj : Site) (h0 : ((Rel.join k wl wr on l r).den w db cj sj out.full).errs = [])
    (c : Nat → Choice) (hc : ∀ i, (r.den w db (c i) (sj.right k) out.full).errs = []) (s : Site) (o : Cells) (ho : CellsTyped o os) (ch : Choice) :
    let many := Rel.pairedWith k wr (on.eval w.env out.full) (l.den w db (cj.kid 0) (sj.left k) out.full).rows fun i => (r.den w db (c i) (sj.right k) out.full).rows
    let once := ((Rel.join k wl wr on l r).den w db cj sj out.full).rows
    ∃ w' ch', w.Varies w' ∧ (q.den w (db.set n many) ch s o).rows.map (mask R) = (q.den w' (db.set n once) ch' s o).rows.map (mask R) ∧
      (q.den w (db.set n many) ch s o).ok = (q.den w' (db.set n once) ch' s o).ok ∧ (q.den w (db.set n many) ch s o).errs = (q.den w' (db.set n once) ch' s o).errs := by
  intro many once
  have hg := Rel.den_good w db (.join k wl wr on l r) cj sj out h0
  obtain ⟨el, er, tl, tr, hwl, hwr, ton, hus⟩ : ∃ el er, l.type? D oj = some el ∧ r.type? D oj = some er ∧ wl = el.length ∧ wr = er.length ∧ on.type? oj (el ++ er) = some .bool ∧ us = el ++ er := by
    simp only [Rel.type?] at hj
    split at hj
    · split at hj
      · rename_i h
        exact ⟨_, _, ‹_›, ‹_›, h.1, h.2.1, h.2.2, (Option.some.inj hj).symm⟩
      · cases hj
    · cases hj
  have errs : (r.den w db (cj.kid 1) (sj.right k) out.full).errs = [] := by
    simp only [Rel.den, Den.join, List.append_eq_nil_iff] at h0
    exact h0.1.2
  have e : once = (l.den w db (cj.kid 0) (sj.left k) out.full).rows.flatMap fun a => Den.leftRows k.outerLeft wr a (Den.matched (on.eval w.env out.full) a (r.den w db (cj.kid 1) (sj.right k) out.full).rows) := by
    show ((Rel.join k wl wr on l r).den w db cj sj out.full).rows = _
    simp only [Rel.den, Den.join] at hg ⊢
    simp only [Den.settle_rows, hg, ↓reduceIte, hk, Bool.false_eq_true, List.append_nil]
  rw [e]
  refine q.read_mixed hw hs hd ht tr hl hout (l.den w db (cj.kid 0) (sj.left k) out.full).rows (fun a t => Den.leftRows k.outerLeft wr a (Den.matched (on.eval w.env out.full) a t))
    (fun a ha t htt x hx => ?_) (fun a ha t t' _ _ p S hS => ?_) (cj.kid 1) (sj.right k) errs c (fun _ => sj.right k) (fun _ => rfl) hc s o ho ch
  · have ta : a.Typed el := (l.den_given hw hd tl _ _ hout).rows a ha
    subst hus
    unfold Den.leftRows at hx
    split at hx
    · rw [List.mem_singleton.1 hx, hwr]; exact row_append ta (nulls_typed er)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact row_append ta (htt b (List.mem_filter.1 hb).1)
  · have la : a.length = wl := ((l.den_given hw hd tl _ _ hout).rows a ha).length.trans hwl.symm
    obtain ⟨t₂, p₂, e₂⟩ := perm_lift p rfl
    -- `t₂` is `t` in the order of `t'`.
    have m : (Den.matched (on.eval w.env out.full) a t₂).map (fun b => mask S (a ++ b)) = (Den.matched (on.eval w.env out.full) a t').map fun b => mask S (a ++ b) :=
      filter_through e₂ (fun b _ b' _ x => by
        show ((on.eval w.env out.full (a ++ b).full).val.isTrue) = (on.eval w.env out.full (a ++ b').full).val.isTrue
        rw [Expr.eval_sees (o' := out.full) (p := fun i => decide (i < oj.length)) (fun _ _ => rfl) (Expr.type_outers ton) fun i hi => (mask_eq.1 (mask_full (mask_append (R := on.sees) rfl (la ▸ mask_mono (fun i => or_r) x)))).2 i hi])
        fun b _ b' _ x => mask_append rfl (la ▸ mask_mono (fun i h => or_l (hT S hS _ h)) x)
    have p3 : (Den.matched (on.eval w.env out.full) a t₂).Perm (Den.matched (on.eval w.env out.full) a t) := p₂.filter _
    have lr : ∀ bs : List Row, (Den.leftRows k.outerLeft wr a bs).map (mask S) = if (bs.map fun b => mask S (a ++ b)).isEmpty && k.outerLeft then [mask S (a ++ nulls wr)] else bs.map fun b => mask S (a ++ b) := fun bs => by
      unfold Den.leftRows
      simp only [List.isEmpty_map]
      split <;> simp [Function.comp_def]
    rw [lr, lr, ← m]
    have p4 := p3.map fun b => mask S (a ++ b)
    rw [show ((Den.matched (on.eval w.env out.full) a t).map fun b => mask S (a ++ b)).isEmpty = ((Den.matched (on.eval w.env out.full) a t₂).map fun b => mask S (a ++ b)).isEmpty from
      Bool.eq_iff_iff.2 (by simp only [List.isEmpty_iff]; exact ⟨fun h => List.perm_nil.1 (h ▸ p4), fun h => List.perm_nil.1 (h ▸ p4.symm)⟩)]
    split
    · exact .refl _
    · exact p4.symm

end Flowtract.GoogleSql.Core
