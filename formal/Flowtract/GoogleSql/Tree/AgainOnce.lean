import Flowtract.GoogleSql.Tree.AgainMean
import Flowtract.GoogleSql.Tree.AgainPass
import Flowtract.GoogleSql.Tree.Preserve

/-!
# Flowtract.GoogleSql.Tree.AgainOnce — a join whose items are computed once is one of the permitted ones

`Again.Ev` is what the documentation permits for a join with an item that may be computed again. It contains every result of the join of which both items are computed once
(`once_ok`), and where that join can fail it can fail, too (`once_error`). So reading a join in that way drops no result, and never the fact that the join can fail.
-/

namespace Flowtract.GoogleSql.Tree

open Build
open Core (Value Err)

variable {M : Meaning}

/-! ## Lists of pairs -/

/-- 意味: 左の行ごとの、合う右の行との組。相手が無ければ、`g` が作る行。 -/
def pairRows {α β γ : Type} (hit : α → β → Bool) (f : α → β → γ) (g : α → List γ) (l : List α) (r : List β) : List γ :=
  l.flatMap fun a => if (r.filter (hit a)).isEmpty then g a else (r.filter (hit a)).map (f a)

theorem flatMap_split {α γ : Type} (f g : α → List γ) : ∀ l : List α, (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .refl _
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ (((flatMap_split f g l).append_left _).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- The pairs, listed by either side. -/
theorem pairs_swap {α β γ : Type} (hit : α → β → Bool) (f : α → β → γ) (r : List β) : ∀ l : List α,
    (l.flatMap fun a => (r.filter (hit a)).map (f a)).Perm (r.flatMap fun b => (l.filter (hit · b)).map (f · b))
  | [] => by simp
  | a :: l => by
    have h1 : (r.filter (hit a)).map (f a) = r.flatMap fun b => if hit a b then [f a b] else [] := by
      clear pairs_swap
      induction r with
      | nil => rfl
      | cons b r ih => rw [List.filter_cons, List.flatMap_cons, ← ih]; cases hit a b <;> rfl
    have h2 : (fun b => ((a :: l).filter (hit · b)).map (f · b)) = fun b => (if hit a b then [f a b] else []) ++ (l.filter (hit · b)).map (f · b) := by
      funext b; rw [List.filter_cons]; cases hit a b <;> rfl
    rw [List.flatMap_cons, h2, h1]
    exact ((pairs_swap hit f r l).append_left _).trans (flatMap_split _ _ r).symm

/-- The rows without a partner, apart from the pairs. -/
theorem pairRows_split {α β γ : Type} (hit : α → β → Bool) (f : α → β → γ) (g : α → List γ) (l : List α) (r : List β) :
    (pairRows hit f g l r).Perm ((l.flatMap fun a => (r.filter (hit a)).map (f a)) ++ (l.filter fun a => (r.filter (hit a)).isEmpty).flatMap g) := by
  have h1 : (l.filter fun a => (r.filter (hit a)).isEmpty).flatMap g = l.flatMap fun a => if (r.filter (hit a)).isEmpty then g a else [] := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.filter_cons, List.flatMap_cons, ← ih]; cases (r.filter (hit a)).isEmpty <;> rfl
  rw [h1]
  refine .trans (.of_eq ?_) (flatMap_split _ _ l)
  unfold pairRows
  congr 1; funext a
  cases h : r.filter (hit a) with
  | nil => rfl
  | cons b t => simp

/-- **The rows of a join, listed by either side.** -/
theorem pairRows_swap {α β γ : Type} (hit : α → β → Bool) (f : α → β → γ) (g : α → List γ) (g' : β → List γ) (l : List α) (r : List β) :
    (pairRows hit f g l r ++ (r.filter fun b => (l.filter (hit · b)).isEmpty).flatMap g').Perm
      (pairRows (fun b a => hit a b) (fun b a => f a b) g' r l ++ (l.filter fun a => (r.filter (hit a)).isEmpty).flatMap g) := by
  refine ((pairRows_split hit f g l r).append_right _).trans (.trans ?_ ((pairRows_split (fun b a => hit a b) (fun b a => f a b) g' r l).symm.append_right _))
  rw [List.append_assoc, List.append_assoc]
  exact (pairs_swap hit f r l).append List.perm_append_comm

theorem flat_if {α γ : Type} {f g : α → γ} {c : Prop} [Decidable c] {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap (fun a => if c then [f a] else []) = if c then l.map g else [] := by
  split
  · rw [← List.map_eq_flatMap]
    exact List.map_congr_left h
  · exact List.flatMap_eq_nil_iff.2 fun _ _ => rfl

/-! ## The join, by the value of its condition for every pair -/

/-- 意味: 条件の値が TRUE である組。 -/
abbrev hitBy (val : Nat → Nat → Value) (p q : Asn × Nat) : Bool := decide (val p.2 q.2 = some (.bool true))

theorem onEach_values {x : Ctx} {o a : Asn} {on : Option Expr} : ∀ {rs : List Asn} {bs : List Bool} (m : Nat), OnEach.Ev M x o on a rs (.ok bs) →
    ∃ w : Nat → Value, (∀ q ∈ rs.zipIdx m, Expr.Ev M x o (a.with q.1) (on.getD yes) (.ok (w q.2))) ∧
      bs = (rs.zipIdx m).map fun q => decide (w q.2 = some (.bool true))
  | rs, _, m, .cross => ⟨fun _ => some (.bool true), fun _ _ => .lit rfl, by
      simp only [decide_true]
      rw [show (fun _ : Asn × Nat => true) = (fun _ => true) ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]⟩
  | [], _, _, .nil => ⟨fun _ => none, fun _ h => by simp at h, rfl⟩
  | b :: rs, _, m, .cons (v := v) h1 h2 => by
    obtain ⟨w, h3, rfl⟩ := onEach_values (m + 1) h2
    have hw : ∀ q ∈ rs.zipIdx (m + 1), (if q.2 = m then v else w q.2) = w q.2 := fun q hq => by
      have := (List.mem_zipIdx hq).1
      exact ite_eq_right (by omega)
    refine ⟨fun i => if i = m then v else w i, fun q hq => ?_, ?_⟩
    · rw [List.zipIdx_cons] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · simpa using h1
      · have := h3 q hq; rw [← hw q hq] at this; exact this
    · rw [List.zipIdx_cons, List.map_cons]
      simp only [↓reduceIte]
      congr 1
      exact List.map_congr_left fun q hq => by simp only [hw q hq]

theorem zip_hits (P : Asn × Nat → Bool) : ∀ (rs : List Asn) (m : Nat),
    ((rs.zip ((rs.zipIdx m).map P)).filter (·.2)).map (·.1) = ((rs.zipIdx m).filter P).map (·.1)
  | [], _ => rfl
  | b :: rs, m => by
    rw [List.zipIdx_cons, List.map_cons, List.zip_cons_cons, List.filter_cons, List.filter_cons]
    cases P (b, m) <;> simp [zip_hits P rs (m + 1)]

theorem pairs_values {x : Ctx} {o n : Asn} {on : Option Expr} {keep : Bool} {rs : List Asn} : ∀ {ls : List Asn} {ps : List Asn} {hits : List (List Bool)} (k : Nat),
    Pairs.Ev M x o on keep n ls rs (.ok (ps, hits)) → ∃ val : Nat → Nat → Value,
      (∀ p ∈ ls.zipIdx k, ∀ q ∈ rs.zipIdx, Expr.Ev M x o (p.1.with q.1) (on.getD yes) (.ok (val p.2 q.2))) ∧
      ps = pairRows (hitBy val) (fun p q => p.1.with q.1) (fun p => if keep then [p.1.with n] else []) (ls.zipIdx k) rs.zipIdx ∧
      hits = (ls.zipIdx k).map fun p => rs.zipIdx.map (hitBy val p)
  | [], _, _, _, .nil => ⟨fun _ _ => none, fun _ h => by simp at h, rfl, rfl⟩
  | a :: ls, _, _, k, .cons h1 h2 => by
    obtain ⟨val, h3, rfl, rfl⟩ := pairs_values (k + 1) h2
    obtain ⟨w, h4, rfl⟩ := onEach_values 0 h1
    have hw : ∀ p ∈ ls.zipIdx (k + 1), (fun j => if p.2 = k then w j else val p.2 j) = val p.2 := fun p hp => by
      have := (List.mem_zipIdx hp).1
      funext j; exact ite_eq_right (by omega)
    have hh : ∀ p ∈ ls.zipIdx (k + 1), hitBy (fun i j => if i = k then w j else val i j) p = hitBy val p := fun p hp => by
      funext q; have := congrFun (hw p hp) q.2; simp only [hitBy] at this ⊢; simp only [this]
    have h0 : hitBy (fun i j => if i = k then w j else val i j) (a, k) = fun q => decide (w q.2 = some (.bool true)) := by funext q; simp [hitBy]
    refine ⟨fun i j => if i = k then w j else val i j, fun p hp q hq => ?_, ?_, ?_⟩
    · rw [List.zipIdx_cons] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · simpa using h4 q hq
      · have := congrFun (hw p hp) q.2
        simp only at this ⊢
        rw [this]; exact h3 p hp q hq
    · rw [List.zipIdx_cons]
      unfold pairRows
      rw [List.flatMap_cons, h0]
      congr 1
      · have hz := zip_hits (fun q => decide (w q.2 = some (.bool true))) rs 0
        have he : (rs.zipIdx.map fun q => decide (w q.2 = some (.bool true))).any id = !(rs.zipIdx.filter fun q => decide (w q.2 = some (.bool true))).isEmpty := by
          generalize rs.zipIdx = l
          induction l with
          | nil => rfl
          | cons q l ih => rw [List.map_cons, List.any_cons, ih, List.filter_cons]; cases decide (w q.2 = some (.bool true)) <;> rfl
        rw [he]
        cases (rs.zipIdx.filter fun q => decide (w q.2 = some (.bool true))).isEmpty with
        | true => rfl
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          rw [show (fun b : Asn × Bool => a.with b.1) = (a.with ·) ∘ Prod.fst from rfl, ← List.map_map, hz, List.map_map]; rfl
      · simp only [List.flatMap_def]
        congr 1
        exact List.map_congr_left fun p hp => by rw [hh p hp]
    · rw [List.zipIdx_cons, List.map_cons, h0]
      congr 1
      exact List.map_congr_left fun p hp => by rw [hh p hp]

/-- The rows of the right side without a partner. -/
theorem unmet_values {val : Nat → Nat → Value} {L : List (Asn × Nat)} {rs : List Asn} {q : Asn × Nat} (hq : q ∈ rs.zipIdx) :
    ((L.map fun p => rs.zipIdx.map (hitBy val p)).all fun bs => bs[q.2]? != some true) = (L.filter (hitBy val · q)).isEmpty := by
  have h : rs.zipIdx[q.2]? = some q := by
    have := List.mem_zipIdx_iff_getElem?.1 hq
    rw [List.getElem?_zipIdx, this]; simp
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.map_cons, List.all_cons, ih, List.getElem?_map, h, List.filter_cons, Option.map_some]
    cases hitBy val p q
    · rfl
    · rfl

/-! ## The same join with items computed again -/

theorem keep_values {x : Ctx} {o : Asn} {on : Expr} {ι : Type} {f : ι → Asn} {w : ι → Value} : ∀ {l : List ι}, (∀ i ∈ l, Expr.Ev M x o (f i) on (.ok (w i))) →
    Keep.Ev M x o (some on) (l.map f) (.ok ((l.filter fun i => decide (w i = some (.bool true))).map f))
  | [], _ => .nil
  | i :: l, h => by
    have ih := keep_values fun i hi => h i (List.mem_cons_of_mem _ hi)
    have h1 := h i (List.mem_cons_self ..)
    rw [List.map_cons, List.filter_cons]
    by_cases hw : w i = some (.bool true)
    · rw [hw] at h1; simp only [hw, decide_true, ↓reduceIte, List.map_cons]; exact .yes h1 ih
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]; exact .no h1 hw ih

variable {x : Ctx} {o : Asn} {h : Head} {a b : Scan} {on : Expr}

theorem driven_values {ι κ : Type} {f : ι → Asn} {g : κ → Asn} {w : ι → κ → Value} {keep : Bool} {r : List κ} (hb : Item.Ev M x o b (.ok (r.map g))) :
    ∀ {l : List ι}, (∀ i ∈ l, ∀ j ∈ r, Expr.Ev M x o ((f i).with (g j)) on (.ok (w i j))) →
      Driven.Ev M x o b on keep (l.map f) (.ok (pairRows (fun i j => decide (w i j = some (.bool true))) (fun i j => (f i).with (g j))
        (fun i => if keep then [(f i).with (nullRow b.head)] else []) l r))
  | [], _ => .nil
  | i :: l, hv => by
    have ih := driven_values (keep := keep) hb fun i hi => hv i (List.mem_cons_of_mem _ hi)
    have h1 := keep_values (hv i (List.mem_cons_self ..))
    rw [show (r.map fun j => (f i).with (g j)) = (r.map g).map (f i).with by rw [List.map_map]; rfl] at h1
    have := Driven.Ev.cons (keep := keep) hb h1 ih
    rw [List.isEmpty_map] at this
    have he : pairRows (fun i j => decide (w i j = some (.bool true))) (fun i j => (f i).with (g j)) (fun i => if keep then [(f i).with (nullRow b.head)] else []) (i :: l) r =
        (if (r.filter fun j => decide (w i j = some (.bool true))).isEmpty && keep then [(f i).with (nullRow b.head)]
          else (r.filter fun j => decide (w i j = some (.bool true))).map fun j => (f i).with (g j)) ++
        pairRows (fun i j => decide (w i j = some (.bool true))) (fun i j => (f i).with (g j)) (fun i => if keep then [(f i).with (nullRow b.head)] else []) l r := by
      unfold pairRows
      rw [List.flatMap_cons]
      congr 1
      cases hc : r.filter fun j => decide (w i j = some (.bool true)) <;> cases keep <;> rfl
    rw [he]; exact this

/-! ## The whole -/

/-- 意味: 走査の結果の行が、どれも、渡す列だけの値を持つこと。 -/
def Exact (M : Meaning) (x : Ctx) (o : Asn) (s : Scan) : Prop :=
  ∀ l, Scan.Ev M x o s (.ok l) → ∃ vs : List (Vals s.head.ids), l = vs.map (·.row)

theorem Exact.item (h : Exact M x o a) (hn : a.head.ids.Nodup) {l : List Asn} (hl : Scan.Ev M x o a (.ok l)) : Item.Ev M x o a (.ok l) := by
  obtain ⟨vs, rfl⟩ := h l hl
  exact .rows hl (again_vals hn vs) (.of_eq (by rw [List.map_map]; rfl))

theorem with_comm {is js : List ColId} (h : ∀ i ∈ is, i ∉ js) (u : List Value) (w : List Value) : (Asn.of is u).with (Asn.of js w) = (Asn.of js w).with (Asn.of is u) := by
  funext i
  by_cases hi : i ∈ is
  · have := of_out (vs := w) (h i hi)
    simp only [Asn.with, this]
    cases Asn.of is u i <;> rfl
  · have := of_out (vs := u) hi
    simp only [Asn.with, this]
    cases Asn.of js w i <;> rfl

theorem pairs_failed {x : Ctx} {o n : Asn} {on : Option Expr} {keep : Bool} {rs ls : List Asn} {e : Err} (h : Pairs.Ev M x o on keep n ls rs (.error e)) :
    ∃ r ∈ ls, ∃ r' ∈ rs, Expr.Ev M x o (r.with r') (on.getD yes) (.error e) := by
  cases h with
  | err h1 h2 =>
    cases h2 with
    | err h3 h4 => exact ⟨_, h1, _, h3, h4⟩

section
variable {on : Option Expr} {k : String} {u : Bool}

/-- **Every result of the join with both items computed once is permitted where an item may be computed again**, whichever item that is.

`k`: the kind of the join. The rows of the items hold values of their own columns only (`Exact`). -/
theorem once_ok (h1 : h.ordered = false) (hn : (a.head.ids ++ b.head.ids).Nodup) (ha : Exact M x o a) (hb : Exact M x o b) {l'}
    (hv : Scan.Ev M x o (.join h k a b on u) (.ok l')) :
    (k = "INNER" ∨ k = "LEFT" → Again.Ev M x o h a b (on.getD yes) (k = "LEFT") (.ok l')) ∧
      (k = "INNER" ∨ k = "RIGHT" → Again.Ev M x o h b a (on.getD yes) (k = "RIGHT") (.ok l')) := by
  have hna := (List.nodup_append.1 hn).1
  have hnb := (List.nodup_append.1 hn).2.1
  have hd : ∀ i ∈ a.head.ids, i ∉ b.head.ids := fun i h1 h2 => (List.nodup_append.1 hn).2.2 i h1 i h2 rfl
  cases hv with
  | join hk hl hr hp hd' =>
    rename_i ls rs ps hits
    have il := ha.item hna hl
    have ir := hb.item hnb hr
    obtain ⟨val, h3, rfl, rfl⟩ := pairs_values 0 hp
    have hls : (ls.zipIdx.map (·.1)) = ls := List.zipIdx_map_fst ..
    have hrs : (rs.zipIdx.map (·.1)) = rs := List.zipIdx_map_fst ..
    have cl : ∀ p ∈ ls.zipIdx, ∃ u, p.1 = Asn.of a.head.ids u := fun p hp => by
      obtain ⟨vs, hvs⟩ := ha _ hl
      have : p.1 ∈ ls := hls ▸ List.mem_map_of_mem hp
      rw [hvs] at this
      obtain ⟨v, -, hv⟩ := List.mem_map.1 this
      exact ⟨v.1, hv.symm⟩
    have cr : ∀ q ∈ rs.zipIdx, ∃ u, q.1 = Asn.of b.head.ids u := fun q hq => by
      obtain ⟨vs, hvs⟩ := hb _ hr
      have : q.1 ∈ rs := hrs ▸ List.mem_map_of_mem hq
      rw [hvs] at this
      obtain ⟨v, -, hv⟩ := List.mem_map.1 this
      exact ⟨v.1, hv.symm⟩
    have comm : ∀ p ∈ ls.zipIdx, ∀ q ∈ rs.zipIdx, p.1.with q.1 = q.1.with p.1 := fun p hp q hq => by
      obtain ⟨u, hu⟩ := cl p hp
      obtain ⟨w, hw⟩ := cr q hq
      rw [hu, hw]; exact with_comm hd u w
    have hrest : (rs.zipIdx.filter fun q => (ls.zipIdx.map fun p => rs.zipIdx.map (hitBy val p)).all fun bs => bs[q.2]? != some true) =
        rs.zipIdx.filter fun q => (ls.zipIdx.filter (hitBy val · q)).isEmpty := List.filter_congr fun q hq => unmet_values hq
    rw [hrest] at hd'
    have hd' := (UnnestOn.delivered_unordered h1).1 hd'
    constructor
    · intro hc
      have dl := driven_values (keep := decide (k = "LEFT")) (by rw [hrs]; exact ir) h3
      rw [hls] at dl
      refine .rows il dl ir ?_
      rcases hc with rfl | rfl <;> simpa using hd'
    · intro hc
      have dr := driven_values (keep := decide (k = "RIGHT")) (w := fun (q p : Asn × Nat) => val p.2 q.2) (by rw [hls]; exact il)
        (fun q hq p hp => by rw [← comm p hp q hq]; exact h3 p hp q hq)
      rw [hrs] at dr
      refine .rows ir dr il (hd'.trans (List.Perm.map _ ?_))
      have key := pairRows_swap (hitBy val) (fun p q => p.1.with q.1) (fun _ => []) (fun q => if k = "RIGHT" then [q.1.with (nullRow a.head)] else []) ls.zipIdx rs.zipIdx
      have e1 : (rs.zipIdx.filter fun q => (ls.zipIdx.filter (hitBy val · q)).isEmpty).flatMap (fun q => if k = "RIGHT" then [q.1.with (nullRow a.head)] else []) =
          if k = "RIGHT" then (rs.zipIdx.filter fun q => (ls.zipIdx.filter (hitBy val · q)).isEmpty).map fun q => (nullRow a.head).with q.1 else [] :=
        flat_if fun q hq => by
          obtain ⟨w, hw⟩ := cr q (List.mem_filter.1 hq).1
          rw [hw]; exact (with_comm hd _ w).symm
      have e3 : pairRows (fun q p => hitBy val p q) (fun q p => p.1.with q.1) (fun q => if k = "RIGHT" then [q.1.with (nullRow a.head)] else []) rs.zipIdx ls.zipIdx =
          pairRows (fun q p => hitBy val p q) (fun q p => q.1.with p.1) (fun q => if k = "RIGHT" then [q.1.with (nullRow a.head)] else []) rs.zipIdx ls.zipIdx := by
        unfold pairRows
        rw [List.flatMap_def, List.flatMap_def]
        congr 1
        refine List.map_congr_left fun q hq => ?_
        split
        · rfl
        · exact List.map_congr_left fun p hp => comm p (List.mem_filter.1 hp).1 q hq
      have e0 : ∀ l : List (Asn × Nat), l.flatMap (fun _ => ([] : List Asn)) = [] := fun l => List.flatMap_eq_nil_iff.2 fun _ _ => rfl
      rw [e1, e3, e0, List.append_nil] at key
      rcases hc with rfl | rfl <;> simpa using key

/-- **Where the join with both items computed once can fail, it can fail with an item computed again**, too, if both items have an outcome at all. The error may be another one: if both
items fail, the join of the page gives either error. -/
theorem once_error (hn : (a.head.ids ++ b.head.ids).Nodup) (ha : Exact M x o a) (hb : Exact M x o b) (ra : ∃ res, Scan.Ev M x o a res) (rb : ∃ res, Scan.Ev M x o b res) {e : Err}
    (hv : Scan.Ev M x o (.join h k a b on u) (.error e)) (keep : Bool) :
    (∃ e', Again.Ev M x o h a b (on.getD yes) keep (.error e')) ∧ ∃ e', Again.Ev M x o h b a (on.getD yes) keep (.error e') := by
  have hna := (List.nodup_append.1 hn).1
  have hnb := (List.nodup_append.1 hn).2.1
  have hd : ∀ i ∈ a.head.ids, i ∉ b.head.ids := fun i h1 h2 => (List.nodup_append.1 hn).2.2 i h1 i h2 rfl
  cases hv with
  | joinErr hl hr hp =>
    have il := ha.item hna hl
    have ir := hb.item hnb hr
    obtain ⟨r, h3, r', h4, h5⟩ := pairs_failed hp
    refine ⟨⟨e, .drivenErr il (.onErr h3 ir (.err (List.mem_map_of_mem h4) h5))⟩, ⟨e, .drivenErr ir (.onErr h4 il (.err (List.mem_map_of_mem h3) ?_))⟩⟩
    obtain ⟨vs, rfl⟩ := ha _ hl
    obtain ⟨ws, rfl⟩ := hb _ hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 h3
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 h4
    rw [show w.row.with v.row = v.row.with w.row from (with_comm hd _ _).symm]; exact h5
  | input hi he =>
    simp only [Scan.inputs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · refine ⟨⟨e, .itemErr (.err he)⟩, ?_⟩
      obtain ⟨_ | l, h⟩ := rb
      · exact ⟨_, .itemErr (.err h)⟩
      · exact ⟨e, .restErr (hb.item hnb h) (.err he)⟩
    · refine ⟨?_, ⟨e, .itemErr (.err he)⟩⟩
      obtain ⟨_ | l, h⟩ := ra
      · exact ⟨_, .itemErr (.err h)⟩
      · exact ⟨e, .restErr (ha.item hna h) (.err he)⟩

theorem fits_facts (hf : againFits h a b (on.getD yes) = true) : h.ordered = false ∧ (a.head.ids ++ b.head.ids).Nodup := by
  simp only [againFits, Bool.and_eq_true, Bool.not_eq_true', distinct_nodup] at hf
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact ⟨h1, by simpa [Head.ids] using h2⟩

/-- 題名: 計算し直すと値が変わる項目の結合を書き直しても、文書が許す計算し直しの結果も、1 回だけ計算した結果も、失敗しうることも、失われない

`Tree.AgainPass` は、`RAND` のような関数を呼ぶ項目のある結合を、項目を相手の行ごとに計算し直す形に書き直す（`againJoin`）。

1. 右の項目を計算し直す形は、文書が許す結果とエラー（`Again.Ev`）をすべて持つ。
2. 左の項目を計算し直す形も、同じである。2 つの項目がどちらも計算し直すと変わりうる `INNER` の結合では、右の項目について書き直せないときに、この形を使う。
3. 2 つの項目の結果の行が、どれも、渡す列だけの値を持つなら（`Exact`。変換できた項目では、計画がエラーに出会わない限りそうである：`Exact.converted`）、書き直した結合は、読んだとおりの結合の結果をすべて持つ。
4. そのうえで、2 つの項目のどちらにも、何らかの結果かエラーがあるなら、読んだとおりの結合が失敗しうるとき、書き直した結合も失敗しうる。エラーの種類は違いうる。

述べていないこと: 書き直した走査の結果が、文書の許すものだけであること（許される結果が広い分には、検証の成立は正しい）。

変数:
* `M` — 関数や演算の意味
* `x`、`o` — `WITH` の名前と、外側の行の値
* `h`、`k`、`a`、`b`、`on`、`u` — 結合の列、種類、2 つの項目、条件、`USING` で書かれたか
* `va`、`vb` — 左と右の項目が、計算し直すと違う結果になりうるか -/
theorem againJoin_all {va vb : Bool} :
    (vb = true → k = "INNER" ∨ k = "LEFT" → againFits h a b (on.getD yes) = true →
      ∀ res, Again.Ev M x o h a b (on.getD yes) (k = "LEFT") res → Scan.Ev M x o (againJoin va vb h k a b on u) res) ∧
    (va = true → k = "INNER" ∧ (vb = false ∨ againFits h a b (on.getD yes) = false) ∨ k = "RIGHT" → againFits h b a (on.getD yes) = true →
      ∀ res, Again.Ev M x o h b a (on.getD yes) (k = "RIGHT") res → Scan.Ev M x o (againJoin va vb h k a b on u) res) ∧
    (Exact M x o a → Exact M x o b →
      (∀ l, Scan.Ev M x o (.join h k a b on u) (.ok l) → Scan.Ev M x o (againJoin va vb h k a b on u) (.ok l)) ∧
      ((∃ res, Scan.Ev M x o a res) → (∃ res, Scan.Ev M x o b res) →
        ∀ e, Scan.Ev M x o (.join h k a b on u) (.error e) → ∃ e', Scan.Ev M x o (againJoin va vb h k a b on u) (.error e'))) := by
  refine ⟨?_, ?_, fun ha hb => ?_⟩
  · intro hv hk hf res h'
    have : ["INNER", "LEFT"].contains k = true := by rcases hk with rfl | rfl <;> decide
    unfold againJoin
    simp only [hv, this, hf, Bool.and_self, ↓reduceIte]
    exact againScan_all hf h'
  · intro hv hk hf res h'
    have h1 : (vb && ["INNER", "LEFT"].contains k && againFits h a b (on.getD yes)) = false := by rcases hk with ⟨-, e | e⟩ | rfl <;> simp [*]
    have h2 : ["INNER", "RIGHT"].contains k = true := by rcases hk with ⟨rfl, -⟩ | rfl <;> decide
    unfold againJoin
    simp only [hv, h1, h2, hf, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    exact againScan_all hf h'
  · unfold againJoin
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨⟨-, hk⟩, hf⟩ := hc
      obtain ⟨h1, hn⟩ := fits_facts hf
      refine ⟨fun l hv => againScan_all hf ((once_ok h1 hn ha hb hv).1 hk), fun ra rb e hv => ?_⟩
      obtain ⟨⟨e', h'⟩, -⟩ := once_error hn ha hb ra rb hv (k = "LEFT")
      exact ⟨e', againScan_all hf h'⟩
    · split
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hc
        obtain ⟨⟨-, hk⟩, hf⟩ := hc
        obtain ⟨h1, hn⟩ := fits_facts hf
        have hn : (a.head.ids ++ b.head.ids).Nodup := (List.perm_append_comm.nodup_iff).1 hn
        refine ⟨fun l hv => againScan_all hf ((once_ok h1 hn ha hb hv).2 hk), fun ra rb e hv => ?_⟩
        obtain ⟨-, e', h'⟩ := once_error hn ha hb ra rb hv (k = "RIGHT")
        exact ⟨e', againScan_all hf h'⟩
      · exact ⟨fun _ h => h, fun _ _ e h => ⟨e, h⟩⟩

end

/-- 題名: 変換が受け付け、計画がエラーに出会わない項目の結果の行は、項目の列だけの、欠けの無い行である

`againJoin_all` の 3 と 4 が 2 つの項目に求める `Exact` は、変換が受け付けた項目では、その計画がエラーに出会わない限り、いつも成り立つ。

変数:
* `s`、`P` — 項目と、その計画
* `x`、`o` — `WITH` の名前と、外側の行の値。`ρo` は、計画から見た外側の行 -/
theorem Exact.converted {D : Decls} {w : Core.World} {db : Core.Source} {node : String} {W : Withs} (hx : CtxOk D w db node W x) {O : Outer} {s : Scan} {P : Plan}
    (hc : s.conv D W O = .ok P) {ρo : Core.Row} (hO : Sees O o ρo) (clean : P.rel.DocClean w db node ρo) : Exact (meaning D w node) x o s := by
  intro l hl
  obtain ⟨_, t, ⟨⟩, -, h2, h3⟩ := Scan.sim hx s hc o ρo _ hO clean hl
  rw [conv_cols hc] at h2 h3
  clear hl
  induction l generalizing t with
  | nil => exact ⟨[], rfl⟩
  | cons r l ih =>
    cases t with
    | nil => cases h2
    | cons ρ t =>
      obtain ⟨vs, hvs⟩ := ih t h2.2 fun r hr => h3 r (List.mem_cons_of_mem _ hr)
      obtain ⟨hl, hr⟩ := h2.1
      have hw := h3 r (List.mem_cons_self ..)
      have hn : r = Asn.of s.head.ids (s.head.ids.map fun i => (r i).getD none) := by
        have hs : ∀ i ∈ s.head.ids, ∃ v, r i = some v := fun i hi => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
          obtain ⟨n, hn, e⟩ := List.getElem_of_mem hc
          have := hr n c (by simp [slots, hn, e])
          rw [this]
          exact ⟨_, List.getElem?_eq_getElem (by rw [hl]; simpa [slots] using hn)⟩
        have key : ∀ is : List ColId, (∀ i ∈ is, ∃ v, r i = some v) → ∀ i ∈ is, Asn.of is (is.map fun i => (r i).getD none) i = r i := fun is => by
          induction is with
          | nil => exact fun _ _ h => by cases h
          | cons j is ih =>
            intro h i hi
            simp only [List.map_cons, Asn.of]
            split
            · next e => obtain ⟨v, hv⟩ := h j (List.mem_cons_self ..); rw [e, hv]; rfl
            · next e => exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) i ((List.mem_cons.1 hi).resolve_left e)
        funext i
        by_cases hi : i ∈ s.head.ids
        · exact (key _ hs i hi).symm
        · rw [of_out hi]; exact hw i hi
      exact ⟨⟨s.head.ids.map fun i => (r i).getD none, by simp⟩ :: vs, by rw [List.map_cons, ← hvs]; exact congrArg (· :: l) hn⟩

end Flowtract.GoogleSql.Tree
