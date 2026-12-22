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

theorem rsim_in {t : Ty} {ps : List (Col × Bool)} {a : Expr} {e : Core.Expr} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType} {P : Plan}
    (ha : RSim M x to w G node ρo cur a e []) (hl : P.cols.length = 1) (hcols : P.cols = s.head.cols)
    (hc : Each (fun (p : Col × Bool) (q : Col × Nat) => p.2 = false ∧ q.1 = p.1 ∧ place (cur ++ [none]) p.1 = .ok q.2) ps cols)
    (h : RSSim M x w G node ⟨cols, types⟩ s P) :
    RSim M x to w G node ρo cur (.subquery t "IN" ps (some a) s) (.col (cur.length + 1)) [.value e, .sub .scalar (inSub cur.length P.rel)] := by
  rintro ρ _ r ⟨_, ⟨h1, rfl⟩, _, ⟨_, h2, -, rfl⟩, rfl⟩ hr tail
  have hr' : Reads (cur ++ [none]) r (ρ ++ [valOf w.env ρo ρ e]) := hr.nones (hs := [Hoist.value e]) rfl
  obtain ⟨u, ms, h3, h4, h5, rfl⟩ := over_runs h2
  obtain ⟨p, hp⟩ := params_exist (o := to) hr' hc
  obtain ⟨l, t', h6, h7, h8, -⟩ := h p _ u (params_sees hr' hc hp) h3
  replace h6 : t'.Perm u := by split at h6 <;> first | exact h6 | exact h6 ▸ .refl _
  obtain ⟨vs, rfl, h9⟩ := one_values hl hcols h8
  match ms, h5 with
  | [m1, m2], h5 =>
    have hn : (ρ ++ [valOf w.env ρo ρ e])[cur.length]? = some (valOf w.env ρo ρ e) := by
      rw [List.getElem?_append_right (by rw [hr.1]; exact Nat.le_refl _), hr.1, Nat.sub_self]; rfl
    have h10 := (inSub_val hn (fun x hx => h4 _ (.head _) [x] (h6.mem_iff.1 (List.mem_map.2 ⟨x, hx, rfl⟩)) _ (.head _))
      (gives_perm (h6.symm.map _) (runs_gives h5.1)) (gives_perm (h6.symm.map _) (runs_gives h5.2.1))).2
    obtain ⟨res, h11, h12⟩ := ha ρ ρ r rfl hr []
    rw [List.append_nil] at h11
    rw [h11.of_ok (h1 ρ (.head _) e (.head _))] at h12
    refine ⟨.ok (inValue (valOf w.env ρo ρ e) vs), ?_, .in h12 hp h7 h9⟩
    have hh : HRuns w G node ρo [.value e] ρ (ρ ++ [valOf w.env ρo ρ e]) := ⟨_, ⟨h1, rfl⟩, rfl⟩
    rw [← h10]
    exact tells_last (hs := [.value e]) hr.1 hh _ tail

theorem rsim_array {t : Ty} {ty : Core.SqlType} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType} {P : Plan}
    (ho : s.head.ordered = false) (hl : P.cols.length = 1) (hcols : P.cols = s.head.cols)
    (hc : Each (fun (p : Col × Bool) (q : Col × Nat) => p.2 = false ∧ q.1 = p.1 ∧ place cur p.1 = .ok q.2) ps cols)
    (h : RSSim M x w G node ⟨cols, types⟩ s P) :
    RSim M x to w G node ρo cur (.subquery t "ARRAY" ps none s) (.col cur.length) [.sub .scalar (arraySub ty P.rel)] := by
  rintro ρ _ r ⟨_, ⟨_, h2, -, rfl⟩, rfl⟩ hr tail
  obtain ⟨u, ms, h3, -, h5, rfl⟩ := over_runs h2
  obtain ⟨p, hp⟩ := params_exist (o := to) hr hc
  have key : ∀ u, P.rel.Runs w G node ρ u → ∃ (l : List Asn) (vs : List Value), Scan.Ev M x p s (.ok l) ∧ u = vs.map (fun v => [v]) ∧ l.mapM (Asn.vals · s.head.ids) = some (vs.map fun v => [v]) := fun u h3 => by
    obtain ⟨l, t', h6, h7, h8, -⟩ := h p _ u (params_sees hr hc hp) h3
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
    exact tells_last (hs := []) (G := G) (node := node) hr.1 rfl _ tail

end Flowtract.GoogleSql.Tree
