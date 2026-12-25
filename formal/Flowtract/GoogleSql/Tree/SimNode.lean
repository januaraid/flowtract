import Flowtract.GoogleSql.Tree.SimJoin

/-!
# Flowtract.GoogleSql.Tree.SimNode — one scan of the tree and its plan

For every kind of scan: if its inputs and expressions correspond to their plans, the scan does.
`Tree.Preserve` puts them together.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Rel Contract)

variable {D : Decls} {w : World} {db : Source} {node : String} {x : Ctx} {O : Outer}

/-! ## Beginning and end -/

theorem ESim.one {M : Meaning} {o : Asn} {ρo : Row} {cur : Slots} {a : Expr} {e : Core.Expr} {hs : List Hoist} (h : ESim M x o w db node ρo cur a e hs) :
    LSim M x o w db node ρo cur [a] [e] hs := by simpa using LSim.cons h LSim.nil

theorem SSim.ok {M : Meaning} {s : Scan} {P : Plan} (h : SSim M x w db node O s P) {o : Asn} {ρo : Row} {res} (hO : Sees O o ρo)
    (hc : P.rel.DocClean w db node ρo) (hv : Scan.Ev M x o s res) : Ok w db node ρo P.cols P.rel res := by
  obtain ⟨l, t, e, h1, h2, h3⟩ := h o ρo res hO hc hv
  exact ⟨l, e, t, h1, h2, h3⟩

theorem ssim_intro {M : Meaning} {s : Scan} {P : Plan} {cols : List Col} (e : P.cols = cols)
    (H : ∀ {o ρo res}, Sees O o ρo → P.rel.DocClean w db node ρo → Scan.Ev M x o s res → Ok w db node ρo cols P.rel res) :
    SSim M x w db node O s P := fun o ρo res hO hc hv => by
  subst e
  obtain ⟨l, e, t, h1, h2, h3⟩ := H hO hc hv
  exact ⟨l, t, e, h1, h2, h3⟩

/-- A scan that delivers rows with the columns `cur`, of which it passes on some. -/
theorem picked_node {M : Meaning} {s : Scan} {h : Head} {cur : Slots} {r : Rel} {P P0 : Plan} (hp : pick cur h.cols r = .ok P0) (hk : checked D O P0 = .ok P)
    (H : ∀ {o ρo res}, Sees O o ρo → r.DocClean w db node ρo → Scan.Ev M x o s res →
      ∃ l', res = .ok l' ∧ ∃ k, Delivered h k l' ∧ ∃ t, r.Doc w db node ρo t ∧ Rows cur k t) : SSim M x w db node O s P := by
  cases checked_ok hk
  refine ssim_intro (picked_plan (w := w) (db := db) (node := node) (ρo := []) hp).1 fun hO hc hv => ?_
  obtain ⟨l', e, k, h1, h2⟩ := H hO ((picked_plan hp).2.1 hc) hv
  exact ⟨l', e, pick_meets hp h2 h1⟩

/-- The rows as the plan has them, in the columns of the scan. -/
theorem plain_node {M : Meaning} {s : Scan} {h : Head} {r : Rel} {P : Plan} (hk : checked D O ⟨r, h.cols⟩ = .ok P)
    (H : ∀ {o ρo res}, Sees O o ρo → r.DocClean w db node ρo → Scan.Ev M x o s res → Ok w db node ρo h.cols r res) : SSim M x w db node O s P := by
  cases checked_ok hk
  exact ssim_intro rfl H

/-! ## Scans with one input -/

theorem computed_nil {M : Meaning} {o : Asn} {l : List Asn} {res} (hv : Computed.Ev M x o [] l res) : res = .ok l := by
  induction l generalizing res with
  | nil => cases hv with
    | nil => rfl
    | err hm => cases hm
  | cons r l ih =>
    cases hv with
    | cons h1 h2 => cases h1 with | nil => cases ih h2; rfl
    | err _ h1 => cases h1 with | err hm => cases hm

section
variable {h : Head} {i : Scan} {q P P0 : Plan} (hi : SSim (meaning D w node) x w db node O i q)
include hi

theorem filter_node {p : Expr} {e : Core.Expr} {hs : List Hoist}
    (hp : ∀ {o ρo}, Sees O o ρo → ESim (meaning D w node) x o w db node ρo (slots q.cols) p e hs)
    (h1 : pick (slots q.cols ++ hs.map fun _ => none) h.cols (.filter e (hoist hs q.cols.length q.rel)) = .ok P0) (h2 : checked D O P0 = .ok P) :
    SSim (meaning D w node) x w db node O (.filter h i p) P :=
  picked_node h1 h2 fun hO hc hv => by
    have hq := (hoist_clean hs _ _ hc.1).1
    cases hv with
    | filter h3 h4 h5 =>
      obtain ⟨l, e', t, h6, h7, _⟩ := hi.ok hO hq h3
      cases e'
      obtain ⟨k, t', e', h8, h9⟩ := filter_sim (by simp [slots]) (hp hO).one hc h6 h7 h4
      cases e'; exact ⟨_, rfl, _, h5, t', h8, h9⟩
    | filterErr h3 h4 =>
      obtain ⟨l, e', t, h6, h7, _⟩ := hi.ok hO hq h3
      cases e'
      obtain ⟨k, t', e', _⟩ := filter_sim (by simp [slots]) (hp hO).one hc h6 h7 h4
      cases e'
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hi.ok hO hq h3)

theorem same_node (h1 : pick (slots q.cols) h.cols q.rel = .ok P0) (h2 : checked D O P0 = .ok P) :
    SSim (meaning D w node) x w db node O (.project h [] i) P :=
  picked_node h1 h2 fun hO hc hv => by
    cases hv with
    | project h3 h4 h5 =>
      obtain ⟨l, e', t, h6, h7, _⟩ := hi.ok hO hc h3
      cases e'; cases computed_nil h4
      exact ⟨_, rfl, _, h5, t, h6, h7⟩
    | projectErr h3 h4 => cases computed_nil h4
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hi.ok hO hc h3)

theorem project_node {cs : List (Col × Expr)} {es out : List Core.Expr} {hs : List Hoist}
    (L : ∀ {o ρo}, Sees O o ρo → LSim (meaning D w node) x o w db node ρo (slots q.cols) (cs.map (·.2)) es hs)
    (hn : distinctIds (cs.map (·.1)) = true) (hall : ∀ c ∈ cs.map (·.1), c ∈ h.cols)
    (ho : h.cols.mapM (outExpr (slots q.cols) (cs.map (·.1)) es) = .ok out)
    (h2 : checked D O ⟨.project out (hoist hs q.cols.length q.rel), h.cols⟩ = .ok P) :
    SSim (meaning D w node) x w db node O (.project h cs i) P :=
  plain_node h2 fun hO hc hv => by
    have hq := (hoist_clean hs _ _ hc.1).1
    cases hv with
    | project h3 h4 h5 =>
      obtain ⟨l, e', t, h6, h7, _⟩ := hi.ok hO hq h3
      cases e'
      obtain ⟨k, t', e', h8, h9⟩ := project_sim (by simp [slots]) (L hO) (distinct_nodup.1 hn) hall (mapM_ok ho) hc h6 h7 h4
      cases e'; exact ⟨_, rfl, delivered h8 h9 h5⟩
    | projectErr h3 h4 =>
      obtain ⟨l, e', t, h6, h7, _⟩ := hi.ok hO hq h3
      cases e'
      obtain ⟨k, t', e', _⟩ := project_sim (by simp [slots]) (L hO) (distinct_nodup.1 hn) hall (mapM_ok ho) hc h6 h7 h4
      cases e'
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hi.ok hO hq h3)

theorem aggregate_node {keys : List (Col × Expr)} {aggs : List (Col × Agg)} {ks : List Core.Expr} {gs : List Core.AggCall} {hs : List Hoist}
    (hd : distinctIds (keys.map (·.1) ++ aggs.map (·.1)) = true)
    (L : ∀ {o ρo}, Sees O o ρo → ks.length = keys.length ∧ ∃ ys : List (List Core.Expr × Core.AggCall), gs = ys.map (·.2) ∧ AggsAs D aggs ys ∧
      LSim (meaning D w node) x o w db node ρo (slots q.cols) (keys.map (·.2) ++ aggs.flatMap aggArgs) (ks ++ ys.flatMap (·.1)) hs)
    (h1 : pick (slots (keys.map (·.1) ++ aggs.map (·.1))) h.cols (.agg ks gs (hoist hs q.cols.length q.rel)) = .ok P0)
    (h2 : checked D O P0 = .ok P) : SSim (meaning D w node) x w db node O (.aggregate h i keys aggs) P :=
  picked_node h1 h2 fun hO hc hv => by
    have hq := (hoist_clean hs _ _ hc.1).1
    obtain ⟨hlk, ys, rfl, hy, L⟩ := L hO
    have key := fun {l t res} (h6 : q.rel.Doc w db node _ t) (h7 : Rows (slots q.cols) l t) => agg_sim (res := res) (by simp [slots]) hy hlk hd L hc h6 h7
    cases hv with
    | aggregate h3 h4 h5 h6 h7 =>
      obtain ⟨l, e', t, h8, h9, _⟩ := hi.ok hO hq h3
      cases e'
      obtain ⟨g, t', e', h10, h11⟩ := key h8 h9 (.inr ⟨_, _, h4, h5, h6⟩)
      cases e'; exact ⟨_, rfl, _, h7, t', h10, h11⟩
    | keyErr h3 h4 =>
      obtain ⟨l, e', t, h8, h9, _⟩ := hi.ok hO hq h3
      cases e'
      obtain ⟨g, t', e', _⟩ := key h8 h9 (.inl ⟨_, h4, rfl⟩)
      cases e'
    | aggErr h3 h4 h5 h6 =>
      obtain ⟨l, e', t, h8, h9, _⟩ := hi.ok hO hq h3
      cases e'
      obtain ⟨g, t', e', _⟩ := key h8 h9 (.inr ⟨_, _, h4, h5, h6⟩)
      cases e'
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hi.ok hO hq h3)

theorem analytic_node {gs : List WinGroup} {ass : List (List Core.Expr)} {hs : List Hoist} {cur : Slots} {r : Rel}
    (L : ∀ {o ρo}, Sees O o ρo → LSim (meaning D w node) x o w db node ρo (slots q.cols) ((gs.flatMap WinGroup.flat).flatMap WinSpec.args) ass.flatten hs)
    (hl : ∀ {o ρo}, Sees O o ρo → Each (fun (f : WinSpec) es => es.length = f.args.length) (gs.flatMap WinGroup.flat) ass)
    (hw : winsConv D O (gs.flatMap WinGroup.flat) ass (slots q.cols ++ hs.map fun _ => none) (hoist hs q.cols.length q.rel) = .ok (cur, r))
    (h1 : pick cur h.cols r = .ok P0) (h2 : checked D O P0 = .ok P) : SSim (meaning D w node) x w db node O (.analytic h i gs) P :=
  picked_node h1 h2 fun hO hc hv => by
    have hq := (hoist_clean hs _ _ (winsConv_clean hw hc)).1
    cases hv with
    | analytic h3 h4 h5 =>
      obtain ⟨l, e', t, h6, h7, _⟩ := hi.ok hO hq h3
      cases e'
      obtain ⟨k, t', e', h8, h9⟩ := analytic_sim hO (by simp [slots]) (L hO) (hl hO) hw hc h6 h7 h4
      cases e'; exact ⟨_, rfl, _, h5, t', h8, h9⟩
    | analyticErr h3 h4 =>
      obtain ⟨l, e', t, h6, h7, _⟩ := hi.ok hO hq h3
      cases e'
      obtain ⟨k, t', e', _⟩ := analytic_sim hO (by simp [slots]) (L hO) (hl hO) hw hc h6 h7 h4
      cases e'
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hi.ok hO hq h3)

theorem order_node {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (ho : orderExprs O (slots q.cols) is = .ok os)
    (h1 : pick (slots q.cols) h.cols q.rel = .ok P0) (h2 : checked D O P0 = .ok P) :
    SSim (meaning D w node) x w db node O (.orderBy h i is) P :=
  picked_node h1 h2 fun hO hc hv => by
    cases hv with
    | orderBy h3 h4 h5 =>
      obtain ⟨l, e', t, h6, h7, _⟩ := hi.ok hO hc h3
      cases e'
      obtain ⟨p, h8, h9, _⟩ := arranged (w := w) ho hO h7 h4
      exact ⟨_, rfl, _, h5, p, h6.perm _ _ _ h8.symm, h9⟩
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hi.ok hO hc h3)

theorem limit_node {c off : Option Expr} {n : Core.Span} (hn : limitSpan c off = .ok n) (h1 : pick (slots q.cols) h.cols (.limit [] n q.rel) = .ok P0)
    (h2 : checked D O P0 = .ok P) : SSim (meaning D w node) x w db node O (.limit h i c off) P :=
  picked_node h1 h2 fun hO hc hv => by
    cases hv with
    | limit h3 h4 h5 h6 =>
      obtain ⟨l, e', t, h7, h8, _⟩ := hi.ok hO hc.1 h3
      cases e'; obtain ⟨rfl, e2⟩ := limitSpan_ok hn h4 h5
      rw [e2] at h6
      exact ⟨_, rfl, _, h6, _, limit_doc h7 (.refl _) (List.pairwise_of_forall fun _ _ => rfl), Each.cut n h8⟩
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hi.ok hO hc.1 h3)

/-- LIMIT directly over ORDER BY: the first rows in that order. -/
theorem first_node {h' : Head} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} {c off : Option Expr} {n : Core.Span} {p : Plan} (hn : limitSpan c off = .ok n)
    (ho : orderExprs O (slots q.cols) is = .ok os) (hh : h'.ordered = true) (hp : pick (slots q.cols) h'.cols (.limit os n q.rel) = .ok p)
    (h1 : pick (slots p.cols) h.cols p.rel = .ok P0) (h2 : checked D O P0 = .ok P) :
    SSim (meaning D w node) x w db node O (.limit h (.orderBy h' i is) c off) P :=
  picked_node h1 h2 fun hO hc hv => by
    obtain ⟨hpc, hcl, hpick⟩ := picked_plan (w := w) (db := db) (node := node) hp
    have hq := hcl hc
    cases hv with
    | limit h3 h4 h5 h6 =>
      obtain ⟨rfl, e2⟩ := limitSpan_ok hn h4 h5
      rw [e2] at h6
      cases h3 with
      | orderBy h3 h7 h8 =>
        obtain ⟨l, e', t, h9, h10, _⟩ := hi.ok hO hq.1 h3
        cases e'
        obtain ⟨r, h11, h12, h13⟩ := arranged (w := w) ho hO h10 h7
        obtain ⟨t', h14, h15⟩ := hpick (limit_doc (n := n) h9 h11 h13) (Each.cut n h12)
        refine ⟨_, rfl, _, h6, t', h14, ?_⟩
        rw [Delivered, ite_eq_left hh] at h8
        subst h8
        change Each _ (n.cut _) _
        rw [← Core.Span.map_cut]
        refine Each.map_left.1 (Each.mono (fun a ρ h => ?_) h15)
        have := reads_only h
        rw [hpc] at this ⊢; exact this
    | input hm h3 =>
      obtain rfl := List.mem_singleton.1 hm
      cases h3 with
      | input hm h3 =>
        obtain rfl := List.mem_singleton.1 hm
        exact not_ok (hi.ok hO hq.1 h3)
end

/-! ## Joins -/

section
variable {h : Head} {l r : Scan} {p q P P0 : Plan} {on : Option Expr} {u : Bool} {c : Core.Expr}
  (hl : SSim (meaning D w node) x w db node O l p) (hr : SSim (meaning D w node) x w db node O r q)
  (cl : p.cols = l.head.cols) (cr : q.cols = r.head.cols)
include hl hr cl cr

theorem join_node {k : String} {jk : Core.JoinKind} (hk : (k = "INNER" ∧ jk = .inner) ∨ (k = "LEFT" ∧ jk = .left) ∨ (k = "FULL" ∧ jk = .full))
    (hd : separateIds p.cols q.cols = true)
    (hon : ∀ {o ρo}, Sees O o ρo → OnSim (meaning D w node) x o w db node ρo (slots (p.cols ++ q.cols)) on c)
    (h1 : pick (slots (p.cols ++ q.cols)) h.cols (.join jk p.cols.length q.cols.length c p.rel q.rel) = .ok P0) (h2 : checked D O P0 = .ok P) :
    SSim (meaning D w node) x w db node O (.join h k l r on u) P := by
  obtain ⟨pr, pc⟩ := p; obtain ⟨qr, qc⟩ := q
  cases cl; cases cr
  refine picked_node h1 h2 fun hO hc hv => ?_
  cases hv with
  | join _ h3 h4 h5 h6 =>
    obtain ⟨_, e', h7⟩ := hl.ok hO hc.1 h3
    cases e'
    obtain ⟨_, e', h8⟩ := hr.ok hO hc.2.1 h4
    cases e'
    obtain ⟨ps, hits, e', t, h9, h10⟩ := join_sim hk (separate_ids.1 hd) (hon hO) hc h7 h8 h5
    cases e'; exact ⟨_, rfl, _, h6, t, h9, h10⟩
  | joinErr h3 h4 h5 =>
    obtain ⟨_, e', h7⟩ := hl.ok hO hc.1 h3
    cases e'
    obtain ⟨_, e', h8⟩ := hr.ok hO hc.2.1 h4
    cases e'
    obtain ⟨ps, hits, e', _⟩ := join_sim hk (separate_ids.1 hd) (hon hO) hc h7 h8 h5
    cases e'
  | input hm h3 =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact not_ok (hl.ok hO hc.1 h3)
    · obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hr.ok hO hc.2.1 h3)

theorem join_right_node (hd : separateIds q.cols p.cols = true)
    (hon : ∀ {o ρo}, Sees O o ρo → OnSim (meaning D w node) x o w db node ρo (slots (q.cols ++ p.cols)) on c)
    (h1 : pick (slots (q.cols ++ p.cols)) h.cols (.join .left q.cols.length p.cols.length c q.rel p.rel) = .ok P0) (h2 : checked D O P0 = .ok P) :
    SSim (meaning D w node) x w db node O (.join h "RIGHT" l r on u) P := by
  obtain ⟨pr, pc⟩ := p; obtain ⟨qr, qc⟩ := q
  cases cl; cases cr
  refine picked_node h1 h2 fun hO hc hv => ?_
  cases hv with
  | join _ h3 h4 h5 h6 =>
    obtain ⟨_, e', h7⟩ := hl.ok hO hc.2.1 h3
    cases e'
    obtain ⟨_, e', h8⟩ := hr.ok hO hc.1 h4
    cases e'
    obtain ⟨ps, hits, e', t, h9, h10⟩ := join_right_sim (separate_ids.1 hd) (hon hO) hc h7 h8 h5
    cases e'; exact ⟨_, rfl, _, h6, t, h9, h10⟩
  | joinErr h3 h4 h5 =>
    obtain ⟨_, e', h7⟩ := hl.ok hO hc.2.1 h3
    cases e'
    obtain ⟨_, e', h8⟩ := hr.ok hO hc.1 h4
    cases e'
    obtain ⟨ps, hits, e', _⟩ := join_right_sim (separate_ids.1 hd) (hon hO) hc h7 h8 h5
    cases e'
  | input hm h3 =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact not_ok (hl.ok hO hc.2.1 h3)
    · obtain rfl := List.mem_singleton.1 hm
      exact not_ok (hr.ok hO hc.1 h3)
end

/-! ## Unions -/

/-- The inputs of a union and their plans. -/
def ISim (D : Decls) (x : Ctx) (w : World) (db : Source) (node : String) (O : Outer) (is : List (Scan × List Col)) (qs : List Rel) : Prop :=
  ∀ {o ρo res}, Sees O o ρo → (∀ q ∈ qs, q.DocClean w db node ρo) → Inputs.Ev (meaning D w node) x o is res →
    ∃ ts : List Table, res = .ok ts.flatten ∧ Each (fun (q : Rel) t => q.Doc w db node ρo t) qs ts ∧ ∀ v ∈ ts.flatten, ∃ i ∈ is, v.length = (kept i.2).length

theorem isim_nil : ISim D x w db node O [] [] := fun _ _ hv => by
  cases hv with
  | nil => exact ⟨[], rfl, trivial, nofun⟩
  | err hm => cases hm

theorem isim_cons {s : Scan} {cs : List Col} {is : List (Scan × List Col)} {q : Plan} {qs : List Rel} {ps : List Nat} (hq : SSim (meaning D w node) x w db node O s q)
    (hp : (kept cs).mapM (place (slots q.cols)) = .ok ps) (h : ISim D x w db node O is qs) :
    ISim D x w db node O ((s, cs) :: is) ((if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel) :: qs) := fun {o ρo res} hO hc hv => by
  have hs := select_doc (w := w) (db := db) (node := node) (ρo := ρo) (q := q.rel) (is := ps) (n := q.cols.length) rfl
  cases hv with
  | cons h1 h2 h3 =>
    obtain ⟨_, e, t, h4, h5, _⟩ := hq.ok hO (hs.1 (hc _ (.head _))) h1
    cases e
    obtain ⟨ts, e, h6, h7⟩ := h hO (fun q hq => hc q (.tail _ hq)) h3
    cases e
    have e : _ = t.map (at_ w ρo ps) := Each.eq_map (Each.join h5 (mapM_some.1 h2) fun a ρ v h8 h9 => by
      rw [vals_place (w := w) (ρo := ρo) h8 (mapM_ok hp)] at h9; exact Option.some.inj h9)
    subst e
    refine ⟨t.map (at_ w ρo ps) :: ts, rfl, ⟨hs.2 h4 fun ρ hρ => by simpa [slots] using Rows.length_mem h5 ρ hρ, h6⟩, fun v hv => ?_⟩
    rcases List.mem_append.1 (List.flatten_cons ▸ hv) with hv | hv
    · obtain ⟨ρ, _, rfl⟩ := List.mem_map.1 hv
      exact ⟨_, .head _, by rw [at_length, Each.length (mapM_ok hp)]⟩
    · obtain ⟨i, hi, e⟩ := h7 v hv; exact ⟨i, .tail _ hi, e⟩
  | err hm h1 =>
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact not_ok (hq.ok hO (hs.1 (hc _ (.head _))) h1)
    · obtain ⟨_, e, _⟩ := h hO (fun q hq => hc q (.tail _ hq)) (.err hm h1); cases e

theorem union_node {h : Head} {kind : String} {is : List (Scan × List Col)} {qs : List Rel} {q r : Rel} {P : Plan} (hi : ISim D x w db node O is qs)
    (hq : unionAll qs = .ok q) (hk : (kind = "UNION_ALL" ∧ r = q) ∨ (kind = "UNION_DISTINCT" ∧ r = .distinct q)) (hd : distinctIds h.cols = true)
    (hl : ∀ i ∈ is, (kept i.2).length = h.cols.length) (h2 : checked D O ⟨r, h.cols⟩ = .ok P) : SSim (meaning D w node) x w db node O (.setOp h kind is) P :=
  plain_node h2 fun {o ρo res} hO hc hv => by
    have hu := unionAll_doc (w := w) (db := db) (node := node) (ρo := ρo) hq
    have hcq : q.DocClean w db node ρo := by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hc
    have key := fun {res} (hv : Inputs.Ev (meaning D w node) x o is res) => hi hO (hu.1 hcq) hv
    cases hv with
    | unionAll h3 h4 =>
      obtain ⟨ts, e, h5, h6⟩ := key h3
      cases e
      obtain rfl : r = q := by simpa using hk
      exact ⟨_, rfl, meets_of hd (hu.2 h5) (fun v hv => by obtain ⟨i, hi, e⟩ := h6 v hv; rw [e, hl i hi]) h4⟩
    | setRows _ _ h3 => rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact h3.2.elim
    | unionDistinct h3 h4 h5 =>
      obtain ⟨ts, e, h6, h7⟩ := key h3
      cases e
      obtain rfl : r = .distinct q := by simpa using hk
      exact ⟨_, rfl, meets_of hd (distinct_doc (hu.2 h6) h4 h5) (fun v hv => by obtain ⟨i, hi, e⟩ := h7 v ((h5 v).1 hv); rw [e, hl i hi]) (.refl _)⟩
    | unionErr h3 => obtain ⟨_, e, _⟩ := key h3; cases e
    | input hm => cases hm

/-! ## UNNEST -/

/-- The input of UNNEST, or one row without columns. -/
def InputSim (D : Decls) (x : Ctx) (w : World) (db : Source) (node : String) (O : Outer) : Option Scan → Plan → Prop
  | none, q => q = ⟨.values [] [[]], []⟩
  | some i, q => SSim (meaning D w node) x w db node O i q

theorem array_node {h : Head} {i : Option Scan} {a : Expr} {c : Col} {off : Option Col} {on : Option Expr} {outer : Bool} {q P P0 : Plan} {e : Core.Expr}
    {hs : List Hoist} {p : Option Core.Expr} (hi : InputSim D x w db node O i q)
    (ha : ∀ {o ρo}, Sees O o ρo → ESim (meaning D w node) x o w db node ρo (slots q.cols) a e hs) (hd1 : distinctIds (c :: off.toList) = true) (hd2 : separateIds q.cols (c :: off.toList) = true)
    (hon : ∀ {o ρo}, Sees O o ρo → (on = none ∧ p = none) ∨ ∃ on' p', on = some on' ∧ p = some p' ∧ outer = false ∧
      ESim (meaning D w node) x o w db node ρo ((slots q.cols ++ hs.map fun _ => none) ++ [some c, off]) on' p' [])
    (h1 : pick ((slots q.cols ++ hs.map fun _ => none) ++ [some c, off]) h.cols (arrayRel e outer (hoist hs q.cols.length q.rel) p) = .ok P0)
    (h2 : checked D O P0 = .ok P) : SSim (meaning D w node) x w db node O (.array h i [a] [c] off on outer) P :=
  picked_node h1 h2 fun {o ρo res} hO hc hv => by
    have hq : q.rel.DocClean w db node ρo := (hoist_clean hs q.cols.length _ (by
      cases p with | none => exact hc.1 | some => exact hc.1.1)).1
    have hd1 := distinct_nodup.1 hd1
    have hd2 := separate_ids.1 hd2
    have hd3 : ∀ d, some d ∈ slots q.cols → d.id ∉ c.id :: (off.map (·.id)).toList := fun d hm he => by
      obtain ⟨d', h3, h4⟩ := List.mem_map.1 hm
      cases h4
      exact hd2 _ (List.mem_map.2 ⟨_, h3, rfl⟩) (by cases off <;> simpa using he)
    have hd4 : ∀ d, off = some d → d.id ≠ c.id := fun d e he => by subst e; simp [he] at hd1
    have input : ∀ {l}, InputOf.Ev (meaning D w node) x o i (.ok l) → ∃ t, q.rel.Doc w db node ρo t ∧ Rows (slots q.cols) l t := fun {l} hv => by
      cases hv with
      | none => cases hi; exact ⟨[[]], .refl _, ⟨rfl, fun i c h => by simp [slots] at h⟩, trivial⟩
      | some hv => obtain ⟨_, e, t, h3, h4, _⟩ := SSim.ok hi hO hq hv; cases e; exact ⟨t, h3, h4⟩
    cases hv with
    | array h3 h4 h5 =>
      obtain ⟨t, h6, h7⟩ := input h3
      obtain ⟨k, t', e', h8, h9⟩ := array_sim (by simp [slots]) (ha hO).one hd3 hd4 (hon hO) hc h6 h7 h4
      cases e'; exact ⟨_, rfl, _, h5, t', h8, h9⟩
    | arrayErr h3 h4 =>
      obtain ⟨t, h6, h7⟩ := input h3
      obtain ⟨k, t', e', _⟩ := array_sim (by simp [slots]) (ha hO).one hd3 hd4 (hon hO) hc h6 h7 h4
      cases e'
    | input hm h3 =>
      cases i with
      | none => cases hm
      | some i => obtain rfl := List.mem_singleton.1 hm; exact not_ok (SSim.ok hi hO hq h3)

/-! ## WITH -/

/-- 意味: 表の内容と、WITH で名付けた問い合わせが、変換に渡したものと対応すること。 -/
def CtxOk (D : Decls) (w : World) (db : Source) (node : String) (W : Withs) (x : Ctx) : Prop :=
  TablesOk D x.tables db ∧
    Each (fun (e : String × Plan) (c : String × Scan × Asn × Ctx) => e.1 = c.1 ∧ e.2.cols = c.2.1.head.cols ∧ SSim (meaning D w node) c.2.2.2 w db node {} c.2.1 e.2) W x.withs

theorem lookup_each {α β : Type} {R : α → β → Prop} {n : String} : ∀ {l : List (String × α)} {m : List (String × β)},
    Each (fun a b => a.1 = b.1 ∧ R a.2 b.2) l m → ∀ {p c}, l.lookup n = some p → m.lookup n = some c → R p c
  | [], [], _, _, _, h, _ => by cases h
  | (a, p') :: l, (b, c') :: m, h, p, c, h1, h2 => by
    obtain ⟨⟨rfl, h3⟩, h4⟩ := h
    simp only [List.lookup_cons] at h1 h2
    split at h1
    · simp_all
    · simp_all only; exact lookup_each h4 h1 h2

theorem with_node {W : Withs} {h : Head} {n : String} {p P : Plan} (hx : CtxOk D w db node W x) (hp : W.lookup n = some p) (hd : distinctIds h.cols = true)
    (hl : h.cols.length = p.cols.length) (h2 : checked D O ⟨p.rel, h.cols⟩ = .ok P) : SSim (meaning D w node) x w db node O (.withRef h n) P :=
  plain_node h2 fun {o ρo res} hO hc hv => by
    have key := fun {c : Scan × Asn × Ctx} (hx' : x.withs.lookup n = some c) => lookup_each (R := fun (e : Plan) (c : Scan × Asn × Ctx) => e.cols = c.1.head.cols ∧ SSim (meaning D w node) c.2.2 w db node {} c.1 e) hx.2 hp hx'
    cases hv with
    | withRef h3 h4 h5 h6 =>
      obtain ⟨h7, h8⟩ := key h3
      obtain ⟨_, e, t, h9, h10, _⟩ := h8.ok (Sees.empty _ _) hc h4
      cases e
      have : _ = t := (Each.eq_map (Each.join h10 (mapM_some.1 h5) fun a ρ v h11 h12 => by
        rw [Head.ids, ← h7, vals_all h11] at h12; exact Option.some.inj h12)).trans (List.map_id' t)
      subst this
      exact ⟨_, rfl, meets_of hd h9 (fun v hv => by rw [Rows.length_mem h10 v hv, hl]; simp [slots]) h6⟩
    | withErr h3 h4 =>
      obtain ⟨_, h8⟩ := key h3
      exact not_ok (h8.ok (Sees.empty _ _) hc h4)
    | input hm => cases hm

/-! ## Table functions -/

/-- The arguments of a table function: constants, a model, and tables. -/
def TSim (D : Decls) (x : Ctx) (w : World) (db : Source) (node : String) (O : Outer) (as : List TvfArg) (vs : Row) (m : Option String) (q : List (Rel × Nat)) : Prop :=
  ∀ {o ρo res}, Sees O o ρo → (∀ r ∈ q, r.1.DocClean w db node ρo) → TvfArgs.Ev (meaning D w node) x o as res →
    ∃ ags u, res = .ok ags ∧ meaning.Given D ags = some (vs, m, u) ∧ Each (fun (r : Rel × Nat) t => r.1.Doc w db node ρo t ∧ ∀ ρ ∈ t, ρ.length = r.2) q u

theorem tsim_nil : TSim D x w db node O [] [] none [] := fun _ _ hv => by
  cases hv with
  | nil => exact ⟨[], [], rfl, rfl, trivial⟩
  | scalarErr hm => cases hm
  | relationErr hm => cases hm

theorem tsim_scalar {e : Expr} {v : Value} {as : List TvfArg} {vs : Row} {m : Option String} {q : List (Rel × Nat)} (hv : constOf e = some v)
    (h : TSim D x w db node O as vs m q) : TSim D x w db node O (.scalar e :: as) (v :: vs) m q := fun hO hc hr => by
  cases hr with
  | scalar h1 h2 =>
    cases const_ev hv h1
    obtain ⟨ags, u, e, h3, h4⟩ := h hO hc h2
    cases e; exact ⟨_, u, rfl, by simp [meaning.Given, h3], h4⟩
  | scalarErr hm h1 =>
    cases hm with
    | head => cases const_ev hv h1
    | tail _ hm => obtain ⟨_, _, e, _⟩ := h hO hc (.scalarErr hm h1); cases e
  | relationErr hm h1 =>
    cases hm with | tail _ hm => obtain ⟨_, _, e, _⟩ := h hO hc (.relationErr hm h1); cases e

theorem tsim_model {n m : String} {k : Int} (hm' : D.model? n k = some m) {as : List TvfArg} {vs : Row} {q : List (Rel × Nat)}
    (h : TSim D x w db node O as vs none q) : TSim D x w db node O (.model n k :: as) vs (some m) q := fun hO hc hr => by
  cases hr with
  | model h2 =>
    obtain ⟨ags, u, e, h3, h4⟩ := h hO hc h2
    cases e; exact ⟨_, u, rfl, by simp [meaning.Given, h3, hm'], h4⟩
  | scalarErr hm h1 =>
    cases hm with | tail _ hm => obtain ⟨_, _, e, _⟩ := h hO hc (.scalarErr hm h1); cases e
  | relationErr hm h1 =>
    cases hm with | tail _ hm => obtain ⟨_, _, e, _⟩ := h hO hc (.relationErr hm h1); cases e

theorem tsim_relation {s : Scan} {cs : List Col} {p : Plan} {ps : List Nat} {as : List TvfArg} {vs : Row} {m : Option String} {q : List (Rel × Nat)}
    (hp : SSim (meaning D w node) x w db node O s p) (hc' : cs.mapM (place (slots p.cols)) = .ok ps) (h : TSim D x w db node O as vs m q) :
    TSim D x w db node O (.relation s cs :: as) vs m ((if ps = List.range p.cols.length then p.rel else .project (ps.map .col) p.rel, ps.length) :: q) := fun {o ρo res} hO hc hr => by
  have hs := select_doc (w := w) (db := db) (node := node) (ρo := ρo) (q := p.rel) (is := ps) (n := p.cols.length) rfl
  have hcq := fun r hr => hc r (.tail _ hr)
  cases hr with
  | relation h1 h2 hpr h3 =>
    rename_i _ _ rs _
    obtain ⟨_, e, t, h4, h5, _⟩ := hp.ok hO (hs.1 (hc _ (.head _))) h1
    cases e
    obtain ⟨ags, u, e, h6, h7⟩ := h hO hcq h3
    cases e
    have e : _ = t.map (at_ w ρo ps) := Each.eq_map (Each.join h5 (mapM_some.1 h2) fun a ρ v h8 h9 => by
      rw [vals_place (w := w) (ρo := ρo) h8 (mapM_ok hc')] at h9; exact Option.some.inj h9)
    subst e
    refine ⟨_, rs :: u, rfl, by simp [meaning.Given, h6], ?_, h7⟩
    exact ⟨(hs.2 h4 fun ρ hρ => by simpa [slots] using Rows.length_mem h5 ρ hρ).perm _ _ _ hpr.symm, fun ρ hρ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 (hpr.mem_iff.1 hρ); exact at_length⟩
  | scalarErr hm h1 =>
    cases hm with | tail _ hm => obtain ⟨_, _, e, _⟩ := h hO hcq (.scalarErr hm h1); cases e
  | relationErr hm h1 =>
    cases hm with
    | head => exact not_ok (hp.ok hO (hs.1 (hc _ (.head _))) h1)
    | tail _ hm => obtain ⟨_, _, e, _⟩ := h hO hcq (.relationErr hm h1); cases e

theorem tvfRel_clean {c : Contract} {vs : Row} {rs : List Kept} {n m : Nat} {q r : Rel} {ρo : Row} (h : tvfRel c vs rs n q m = some r) (hc : r.DocClean w db node ρo) : q.DocClean w db node ρo := by
  unfold tvfRel at h
  split at h
  · split at h
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact ((select_doc h.2.symm).1 hc).1
    · cases h
  · split at h
    · split at h
      · cases h; exact hc.1
      · cases h
    · cases h

theorem tvf_node {h : Head} {n a : String} {rs : List Kept} {out : List (String × Ty)} {as : List TvfArg} {is : List Nat} {sig : Sig} {c : Contract} {vs : Row}
    {qs : List (Rel × Nat)} {q r : Rel} {m : Nat} {P : Plan} (hc' : D.tvf? n sig c.callee.model rs vs = some c) (ha : TSim D x w db node O as vs c.callee.model qs)
    (hu : handedRel c.form qs = some (q, m)) (hd : distinctIds h.cols = true)
    (hl : h.cols.length = is.length) (hr : tvfRel c (givenOf vs) rs out.length q m = some r)
    (h2 : checked D O ⟨if is = List.range out.length then r else .project (is.map .col) r, h.cols⟩ = .ok P) :
    SSim (meaning D w node) x w db node O (.tvf h n a rs out as is sig) P :=
  plain_node h2 fun {o ρo res} hO hc hv => by
    have hs := select_doc (w := w) (db := db) (node := node) (ρo := ρo) (q := r) (is := is) (n := out.length) rfl
    have hcr := hs.1 hc
    have key := fun {res} (hv : TvfArgs.Ev (meaning D w node) x o as res) => ha hO (handed_clean hu (tvfRel_clean hr hcr)) hv
    cases hv with
    | tvf h3 h4 h5 h6 h7 =>
      obtain ⟨ags, u, e, h8, h9⟩ := key h3
      cases e
      obtain ⟨t0, h0, h12⟩ := handed_some hu h9
      obtain ⟨t, e, h11⟩ := tvf_sim hc' hr h0 (handed_doc hu h9 h0) h12 hcr h8 h4
      cases e
      cases select_vals (w := w) (ρo := ρo) h6
      exact ⟨_, rfl, meets_of hd (hs.2 (h11 h5) h5) (fun v hv => by obtain ⟨ρ, _, rfl⟩ := List.mem_map.1 hv; rw [at_length, hl]) h7⟩
    | tvfErr h3 h4 =>
      obtain ⟨ags, u, e, h8, h9⟩ := key h3
      cases e
      obtain ⟨t0, h0, h12⟩ := handed_some hu h9
      obtain ⟨t, e, _⟩ := tvf_sim hc' hr h0 (handed_doc hu h9 h0) h12 hcr h8 h4
      cases e
    | tvfArgErr h3 => obtain ⟨_, _, e, _⟩ := key h3; cases e
    | input hm => cases hm

end Flowtract.GoogleSql.Tree
