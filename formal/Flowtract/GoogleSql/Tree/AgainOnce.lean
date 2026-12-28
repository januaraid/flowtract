import Flowtract.GoogleSql.Tree.AgainMean
import Flowtract.GoogleSql.Tree.AgainPass

/-!
# Flowtract.GoogleSql.Tree.AgainOnce — a join whose items are computed once is one of the permitted ones

`Again.Ev` is what the documentation permits for a join with an item that may be computed again. It contains every outcome of the join of which both items are computed
once (`again_once`, and `again_once_swap` for the other order of the items). So reading a join in that way drops no outcome and no failure that the join had.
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

theorem lonely_values {ι κ : Type} {f : ι → Asn} {g : κ → Asn} {w : ι → κ → Value} {l : List ι} (ha : Item.Ev M x o a (.ok (l.map f))) :
    ∀ {r : List κ}, (∀ i ∈ l, ∀ j ∈ r, Expr.Ev M x o ((f i).with (g j)) on (.ok (w i j))) →
      Lonely.Ev M x o a on (r.map g) (.ok ((r.filter fun j => (l.filter fun i => decide (w i j = some (.bool true))).isEmpty).map fun j => (nullRow a.head).with (g j)))
  | [], _ => .nil
  | j :: r, hv => by
    have ih := lonely_values ha fun i hi j hj => hv i hi j (List.mem_cons_of_mem _ hj)
    have h1 := keep_values (f := fun i => (f i).with (g j)) (fun i hi => hv i hi j (List.mem_cons_self ..))
    rw [show (l.map fun i => (f i).with (g j)) = (l.map f).map (·.with (g j)) by rw [List.map_map]; rfl] at h1
    have := Lonely.Ev.cons ha h1 ih
    rw [List.map_cons, List.filter_cons]
    rw [List.isEmpty_map] at this
    cases hc : (l.filter fun i => decide (w i j = some (.bool true))).isEmpty with
    | true => simpa [hc] using this
    | false => simpa [hc] using this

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

/-- **Every outcome of the join with both items computed once is permitted where an item may be computed again**, whichever item that is.

`k`: the kind of the join. The rows of the items hold values of their own columns only (`Exact`). -/
theorem again_once {on : Option Expr} {k : String} (hf : againFits h a b (on.getD yes) = true) (ha : Exact M x o a) (hb : Exact M x o b) {res}
    (hv : Scan.Ev M x o (.join h k a b on false) res) :
    Again.Ev M x o h a b (on.getD yes) (k = "LEFT" ∨ k = "FULL") (k = "RIGHT" ∨ k = "FULL") res ∧
      Again.Ev M x o h b a (on.getD yes) (k = "RIGHT" ∨ k = "FULL") (k = "LEFT" ∨ k = "FULL") res := by
  simp only [againFits, Bool.and_eq_true, Bool.not_eq_true', distinct_nodup] at hf
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hn : (a.head.ids ++ b.head.ids).Nodup := by simpa [Head.ids] using h2
  have hna := (List.nodup_append.1 hn).1
  have hnb := (List.nodup_append.1 hn).2.1
  have hd : ∀ i ∈ a.head.ids, i ∉ b.head.ids := fun i h1 h2 => (List.nodup_append.1 hn).2.2 i h1 i h2 rfl
  cases hv with
  | join hk hl hr hp hd' =>
    rename_i ls rs ps hits l'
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
    have dl := driven_values (keep := decide (k = "LEFT" ∨ k = "FULL")) (by rw [hrs]; exact ir) h3
    have dr := driven_values (keep := decide (k = "RIGHT" ∨ k = "FULL")) (w := fun (q p : Asn × Nat) => val p.2 q.2) (by rw [hls]; exact il)
      (fun q hq p hp => by rw [← comm p hp q hq]; exact h3 p hp q hq)
    have lb := lonely_values (by rw [hls]; exact il) h3
    have la := lonely_values (w := fun (q p : Asn × Nat) => val p.2 q.2) (by rw [hrs]; exact ir) (fun q hq p hp => by rw [← comm p hp q hq]; exact h3 p hp q hq)
    rw [hls] at dl la
    rw [hrs] at dr lb
    constructor
    · refine .rows (u := if k = "RIGHT" ∨ k = "FULL" then (rs.zipIdx.filter fun q => (ls.zipIdx.filter (hitBy val · q)).isEmpty).map fun q => (nullRow a.head).with q.1 else [])
        il dl ir ?_ hd'
      by_cases hr : k = "RIGHT" ∨ k = "FULL"
      · simp only [hr, decide_true, ↓reduceIte]; exact lb
      · simp only [hr, decide_false, ↓reduceIte, Bool.false_eq_true]
    · refine .rows (u := if k = "LEFT" ∨ k = "FULL" then (ls.zipIdx.filter fun p => (rs.zipIdx.filter (hitBy val p)).isEmpty).map fun p => (nullRow b.head).with p.1 else [])
        ir dr il ?_ (hd'.trans (List.Perm.map _ ?_))
      · by_cases hl : k = "LEFT" ∨ k = "FULL"
        · simp only [hl, decide_true, ↓reduceIte]; exact la
        · simp only [hl, decide_false, ↓reduceIte, Bool.false_eq_true]
      · have key := pairRows_swap (hitBy val) (fun p q => p.1.with q.1) (fun p => if k = "LEFT" ∨ k = "FULL" then [p.1.with (nullRow b.head)] else [])
          (fun q => if k = "RIGHT" ∨ k = "FULL" then [q.1.with (nullRow a.head)] else []) ls.zipIdx rs.zipIdx
        have e1 : (rs.zipIdx.filter fun q => (ls.zipIdx.filter (hitBy val · q)).isEmpty).flatMap (fun q => if k = "RIGHT" ∨ k = "FULL" then [q.1.with (nullRow a.head)] else []) =
            if k = "RIGHT" ∨ k = "FULL" then (rs.zipIdx.filter fun q => (ls.zipIdx.filter (hitBy val · q)).isEmpty).map fun q => (nullRow a.head).with q.1 else [] := by
          have hc : ∀ q ∈ rs.zipIdx, q.1.with (nullRow a.head) = (nullRow a.head).with q.1 := fun q hq => by
            obtain ⟨w, hw⟩ := cr q hq
            rw [hw]; exact (with_comm hd _ w).symm
          exact flat_if fun q hq => hc q (List.mem_filter.1 hq).1
        have e2 : (ls.zipIdx.filter fun p => (rs.zipIdx.filter (hitBy val p)).isEmpty).flatMap (fun p => if k = "LEFT" ∨ k = "FULL" then [p.1.with (nullRow b.head)] else []) =
            if k = "LEFT" ∨ k = "FULL" then (ls.zipIdx.filter fun p => (rs.zipIdx.filter (hitBy val p)).isEmpty).map fun p => (nullRow b.head).with p.1 else [] := by
          have hc : ∀ p ∈ ls.zipIdx, p.1.with (nullRow b.head) = (nullRow b.head).with p.1 := fun p hp => by
            obtain ⟨u, hu⟩ := cl p hp
            rw [hu]; exact with_comm hd u _
          exact flat_if fun p hp => hc p (List.mem_filter.1 hp).1
        rw [e1, e2] at key
        have e3 : pairRows (fun q p => hitBy val p q) (fun q p => p.1.with q.1) (fun q => if k = "RIGHT" ∨ k = "FULL" then [q.1.with (nullRow a.head)] else []) rs.zipIdx ls.zipIdx =
            pairRows (fun q p => hitBy val p q) (fun q p => q.1.with p.1) (fun q => if k = "RIGHT" ∨ k = "FULL" then [q.1.with (nullRow a.head)] else []) rs.zipIdx ls.zipIdx := by
          unfold pairRows
          rw [List.flatMap_def, List.flatMap_def]
          congr 1
          refine List.map_congr_left fun q hq => ?_
          split
          · rfl
          · exact List.map_congr_left fun p hp => comm p (List.mem_filter.1 hp).1 q hq
        rw [e3] at key
        simpa only [decide_eq_true_eq] using key
  | joinErr hl hr hp =>
    have il := ha.item hna hl
    have ir := hb.item hnb hr
    obtain ⟨r, h3, r', h4, h5⟩ := pairs_failed hp
    refine ⟨.drivenErr il (.onErr h3 ir (.err (List.mem_map_of_mem h4) h5)), .drivenErr ir (.onErr h4 il (.err (List.mem_map_of_mem h3) ?_))⟩
    obtain ⟨vs, rfl⟩ := ha _ hl
    obtain ⟨ws, rfl⟩ := hb _ hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 h3
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 h4
    rw [show w.row.with v.row = v.row.with w.row from (with_comm hd _ _).symm]; exact h5
  | input hi he =>
    simp only [Scan.inputs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨.itemErr (.err he), .restErr (.err he)⟩
    · exact ⟨.restErr (.err he), .itemErr (.err he)⟩

/-- 題名: 計算し直すと値が変わる項目の結合について、相手の行ごとに計算し直した結果も、1 回だけ計算した結果も、許される結果に含める

`Tree.AgainPass` は、`RAND` のような関数を呼ぶ項目のある結合を、項目を相手の行ごとに計算し直す形に書き直す。書き直した走査は、文書が許す結果（`Again.Ev`）をすべて持つ。
読んだとおりの結合の結果も、失敗も、すべて持つので、書き直しで失われる結果は無い。

述べていないこと: 書き直した走査の結果が、文書の許すものだけであること（許される結果が広い分には、検証の成立は正しい）。書き直せない結合（`againFits` が「いいえ」のもの）は、1 回だけ
計算するものとして読み、その前提を示す。

変数:
* `M` — 関数や演算の意味
* `x`、`o` — `WITH` の名前と、外側の行の値
* `h`、`k`、`a`、`b`、`on`、`u` — 結合の列、種類、2 つの項目、条件、`USING` で書かれたか
* `res` — 結果。行の並びかエラー -/
theorem againJoin_all {on : Option Expr} {k : String} {u : Bool} (hk : k ∈ ["INNER", "LEFT", "RIGHT", "FULL"])
    (hf : againFits h a b (on.getD yes) = true) (hf' : againFits h b a (on.getD yes) = true)
    (ho : ∀ c ∈ (on.getD yes).around, c.2 = true → ∃ w, o c.1.id = some w) {res} :
    (Again.Ev M x o h a b (on.getD yes) (k = "LEFT" ∨ k = "FULL") (k = "RIGHT" ∨ k = "FULL") res → Scan.Ev M x o (againJoin true h k a b on u) res) ∧
      (Again.Ev M x o h b a (on.getD yes) (k = "RIGHT" ∨ k = "FULL") (k = "LEFT" ∨ k = "FULL") res → Scan.Ev M x o (againJoin false h k a b on u) res) ∧
        (Exact M x o a → Exact M x o b → Scan.Ev M x o (.join h k a b on false) res → ∀ vb, Scan.Ev M x o (againJoin vb h k a b on u) res) := by
  have hk' : ["INNER", "LEFT", "RIGHT", "FULL"].contains k = true := List.contains_iff_mem.2 hk
  have e1 : againJoin true h k a b on u = againScan h a b (on.getD yes) (k = "LEFT" ∨ k = "FULL") (k = "RIGHT" ∨ k = "FULL") := by
    simp only [againJoin, keepsOf, hk', hf, hf', Bool.and_self, ↓reduceIte, Bool.decide_or]
  have e2 : againJoin false h k a b on u = againScan h b a (on.getD yes) (k = "RIGHT" ∨ k = "FULL") (k = "LEFT" ∨ k = "FULL") := by
    simp only [againJoin, keepsOf, hk', hf, hf', Bool.and_self, ↓reduceIte, Bool.decide_or, Bool.false_eq_true]
  refine ⟨fun hv => e1 ▸ againScan_all hf ho hv, fun hv => e2 ▸ againScan_all hf' ho hv, fun ha hb hv vb => ?_⟩
  obtain ⟨h1, h2⟩ := again_once hf ha hb hv
  cases vb
  · exact e2 ▸ againScan_all hf' ho h2
  · exact e1 ▸ againScan_all hf ho h1

end Flowtract.GoogleSql.Tree
