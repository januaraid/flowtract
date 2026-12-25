import Flowtract.GoogleSql.Tree.Over
import Flowtract.GoogleSql.Tree.RealExpr
import Flowtract.GoogleSql.Tree.SimAgg

/-!
# Flowtract.GoogleSql.Tree.RealOver — what the plan of `IN` and `ARRAY` gives, the tree permits
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Value Table Each Shuffle AggCall Rel)

variable {w : World} {G : Core.Reading} {node : String} {o ρo : Row} {M : Meaning} {x : Ctx} {to : Asn} {cur : Slots}

theorem over_runs {e : Core.Expr} {aggs : List AggCall} {q : Rel} {t : Table} (h : (over e aggs q).Runs w G node o t) :
    ∃ u vs, q.Runs w G node o u ∧ (∀ a ∈ aggs, Core.OkOn w o a.args u) ∧ Each (fun (a : AggCall) v => a.fn.Runs w node (argRows w o a u) v) aggs vs ∧
      t = [[valOf w.env o vs e]] := by
  obtain ⟨m, ⟨u, h1, h2, out, h3, h4⟩, -, h6⟩ := h
  match out, h3 with
  | [r], h3 =>
    obtain ⟨vs, rfl, h7⟩ := h3.1
    have h4 := List.singleton_perm.1 h4
    subst h4
    have h6 := List.singleton_perm.1 h6
    subst h6
    exact ⟨u, r, h1, fun a ha r hr e he => h2 r hr e (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨a, ha, he⟩))), h7, rfl⟩

/-- The rows of a subquery with one column. -/
theorem one_values {P : Plan} {l : List Asn} {t : Table} {s : Scan} (hl : P.cols.length = 1) (hcols : P.cols = s.head.cols)
    (h : Each (Reads (slots P.cols)) l t) : ∃ vs : List Value, t = vs.map (fun v => [v]) ∧ l.mapM (Asn.vals · s.head.ids) = some (vs.map fun v => [v]) := by
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 hl
  rw [hc] at h
  simp only [mapM_some, Head.ids, ← hcols, hc]
  clear hcols hc hl
  induction l generalizing t with
  | nil => match t, h with | [], _ => exact ⟨[], rfl, trivial⟩
  | cons a l ih =>
    match t, h with
    | ρ :: t, h =>
      obtain ⟨vs, rfl, h2⟩ := ih h.2
      have h3 := h.1.2 0 c rfl
      match ρ, h.1.1, h3 with
      | [v], _, h3 => exact ⟨v :: vs, rfl, mapM_some.2 ⟨h3, trivial⟩, h2⟩

theorem runs_gives {rows : List Row} {v : Value} {f : Core.AggFn} (h : f.Runs w node rows v) : f.Gives w node rows v :=
  let ⟨s, sh, h1, _, h3⟩ := h; ⟨s, sh, h1, h3⟩

theorem rsim_in {t : Ty} {kind : String} (hk : Compares kind) {ps : List (Col × Bool)} {a : Expr} {e : Core.Expr} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType} {P : Plan}
    {hs outs : List Hoist} (ha : RSim M x to w G node ρo cur a e hs) (hl : P.cols.length = 1) (hcols : P.cols = s.head.cols)
    (hc : Handing to ρo cur (cur.length + hs.length + 1) ps cols outs)
    (h : RSSim M x w G node ⟨cols, types⟩ s P) :
    RSim M x to w G node ρo cur (.subquery t kind ps (some a) s) (.col (cur.length + (hs ++ .value e :: outs).length))
      (hs ++ .value e :: outs ++ [.sub .scalar (inSub (cur.length + hs.length) P.rel)]) := by
  intro ρ _ r hh hr tail
  obtain ⟨ρ2, h0, _, ⟨_, h2, -, rfl⟩, rfl⟩ := hh.split
  obtain ⟨ρ1, h01, _, ⟨h1, rfl⟩, h02⟩ := h0.split
  obtain ⟨u, ms, h3, h4, h5, rfl⟩ := over_runs h2
  have hn : ρ2[cur.length + hs.length]? = some (valOf w.env ρo ρ1 e) := by
    obtain ⟨ext, rfl, hx⟩ := h01.ext
    obtain ⟨more, e2, -⟩ := h02.ext
    rw [e2, List.append_assoc, List.getElem?_append_right (by simp [hr.1, hx]), List.length_append, hr.1, hx, Nat.sub_self]; rfl
  have hands : Hands to r ρ2 ps cols := by
    obtain ⟨ext, rfl, hx⟩ := h01.ext
    exact hc.real (ext := ext ++ [valOf w.env ρo (ρ ++ ext) e]) hr (by simp [hr.1, hx]; omega) (by rw [← List.append_assoc]; exact h02)
  obtain ⟨p, hp⟩ := hands.exists
  obtain ⟨l, t', h6, h7, h8, -⟩ := h p _ u (hands.sees hp) h3
  replace h6 : t'.Perm u := by split at h6 <;> first | exact h6 | exact h6 ▸ .refl _
  obtain ⟨vs, rfl, h9⟩ := one_values hl hcols h8
  match ms, h5 with
  | [m1, m2], h5 =>
    have h10 := (inSub_val hn (fun x hx => h4 _ (.head _) [x] (h6.mem_iff.1 (List.mem_map.2 ⟨x, hx, rfl⟩)) _ (.head _))
      (gives_perm (h6.symm.map _) (runs_gives h5.1)) (gives_perm (h6.symm.map _) (runs_gives h5.2.1))).2
    obtain ⟨res, h11, h12⟩ := ha ρ ρ1 r h01 hr []
    rw [List.append_nil] at h11
    rw [h11.of_ok (h1 ρ1 (.head _) e (.head _))] at h12
    refine ⟨.ok (inValue (valOf w.env ρo ρ1 e) vs), ?_, .in hk h12 hp h7 h9⟩
    rw [← h10]
    exact tells_last hr.1 h0 _ tail

theorem rsim_array {t : Ty} {ty : Core.SqlType} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType} {P : Plan}
    (ho : s.head.ordered = false) (hl : P.cols.length = 1) (hcols : P.cols = s.head.cols)
    {outs : List Hoist} (hc : Handing to ρo cur cur.length ps cols outs)
    (h : RSSim M x w G node ⟨cols, types⟩ s P) :
    RSim M x to w G node ρo cur (.subquery t "ARRAY" ps none s) (.col (cur.length + outs.length)) (outs ++ [.sub .scalar (arraySub ty P.rel)]) := by
  intro ρ _ r hh hr tail
  obtain ⟨ρ1, h0, _, ⟨_, h2, -, rfl⟩, rfl⟩ := hh.split
  have hands := hc.real (ext := []) hr (by simpa using hr.1) (by simpa using h0)
  obtain ⟨u, ms, h3, -, h5, rfl⟩ := over_runs h2
  obtain ⟨p, hp⟩ := hands.exists
  have key : ∀ u, P.rel.Runs w G node ρ1 u → ∃ (l : List Asn) (vs : List Value), Scan.Ev M x p s (.ok l) ∧ u = vs.map (fun v => [v]) ∧ l.mapM (Asn.vals · s.head.ids) = some (vs.map fun v => [v]) := fun u h3 => by
    obtain ⟨l, t', h6, h7, h8, -⟩ := h p _ u (hands.sees hp) h3
    rw [ho] at h6
    obtain rfl : t' = u := h6
    obtain ⟨vs, h9, h10⟩ := one_values hl hcols h8
    exact ⟨l, vs, h7, h9, h10⟩
  obtain ⟨_, vs, -, rfl, -⟩ := key u h3
  match ms, h5 with
  | [m], h5 =>
    obtain ⟨si, sh, -, h6, rfl⟩ := h5.1
    obtain ⟨g, h7, h8⟩ := perm_map (sh.perm (vs.map fun v => [v]))
    obtain ⟨l, vs', h9, h10, h11⟩ := key _ (h3.perm _ _ _ (h7.symm.map _))
    obtain rfl : g = vs' := by rw [← firstCol_ones g, h10, firstCol_ones]
    refine ⟨.ok (some (.arr g)), ?_, .array hp h9 h11⟩
    have h12 := arrayAgg_val h6
    rw [arrArgs, h8, firstCol_ones] at h12
    rw [arrPick.2, arrArgs, h12]
    have : (if (if (vs.map fun x => [x]).isEmpty then none else some (Core.Datum.arr g) : Value) = none then some (.arr []) else
        (if (vs.map fun x => [x]).isEmpty then none else some (Core.Datum.arr g))) = some (.arr g) := by
      cases vs with
      | nil => rw [List.perm_nil.1 h7]; rfl
      | cons => rfl
    rw [this]
    exact tells_last hr.1 h0 _ tail

end Flowtract.GoogleSql.Tree
