import Flowtract.GoogleSql.Tree.FailScan
import Flowtract.GoogleSql.Tree.RealSorted

/-!
# Flowtract.GoogleSql.Tree.FailSorted — where the plan of a scan with an order stops, the tree permits an error
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn AggFn AggCall Shuffle)

/-- 意味: 計画が止まりうるなら、順序のある走査にもエラーが許されること。 -/
def SortedFail (M : Meaning) (x : Ctx) (w : World) (G : Core.Reading) (F : String → Row → Prop) (node : String) (O : Outer) (s : Scan) (P : OrderedPlan) : Prop :=
  ∀ o ρo, Sees O o ρo → P.rel.Fails w G F node ρo → ∃ e, Scan.Ev M x o s (.error e)

variable {D : Decls} {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

section
variable {h : Head} {i : Scan}

theorem sorted_order_fail {q : Plan} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (hf : RSFail M x w G F node O i q) :
    SortedFail M x w G F node O (.orderBy h i is) ⟨shown h.cols (slots q.cols), q.rel, os⟩ := fun o ρo hO hr => input_fails (.head _) (hf o ρo hO hr)

theorem sorted_limit_fail {P : OrderedPlan} {c off : Option Expr} {n : Core.Span} (hk : P.Keys) (hf : SortedFail M x w G F node O i P) :
    SortedFail M x w G F node O (.limit h i c off) ⟨shown h.cols P.cur, .limit P.order n P.rel, P.order⟩ := fun o ρo hO hr => by
  rcases hr with hr | ⟨_, _, hb⟩
  · exact input_fails (.head _) (hf o ρo hO hr)
  · refine (hb.columns fun e he => ?_).elim
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    exact (hk y hy).imp (fun ⟨i, _, h⟩ => ⟨i, h⟩) .inl

theorem ordered_limit_fail {Q : OrderedPlan} {P P0 : Plan} {c off : Option Expr} {n : Core.Span} (hk : Q.Keys) (hf : SortedFail M x w G F node O i Q)
    (h1 : pick Q.cur h.cols (.limit Q.order n Q.rel) = .ok P0) (h2 : checked D O P0 = .ok P) : RSFail M x w G F node O (.limit h i c off) P := fun o ρo hO hr => by
  cases checked_ok h2; exact sorted_limit_fail (h := h) hk hf o ρo hO (picked_fails h1 hr)

theorem sorted_project_fail [M.Whole] {P : OrderedPlan} {cs : List (Col × Expr)} {es : List Core.Expr} {hs : List Hoist} (hi : SortedReal M x w G node O i P)
    (hf : SortedFail M x w G F node O i P) (L : ∀ {o ρo}, Sees O o ρo → RLSim M x o w G node ρo P.cur (cs.map (·.2)) es hs)
    (L' : ∀ {o ρo}, Sees O o ρo → RLFail M x o w G F node ρo P.cur (cs.map (·.2)) hs) {c : Slots} :
    SortedFail M x w G F node O (.project h cs i) ⟨c, .project ((List.range P.cur.length).map .col ++ es) (hoist hs P.cur.length P.rel), P.order⟩ :=
  fun o ρo hO hr => by
    rcases hr with hr | ⟨u, h1, hb⟩
    · rcases hoist_fails hs _ _ (fun _ hu ρ hρ => hi.length hO hu ρ hρ) hr with h | ⟨u, h1, ρ, hρ, h2⟩
      · exact input_fails (.head _) (hf o ρo hO h)
      · obtain ⟨l, t', h3, h4, h5⟩ := hi.some hO h1
        obtain ⟨r, hr, h6⟩ := Each.of_mem h5 ρ (h3.mem_iff.2 hρ)
        obtain ⟨a, ha, H⟩ := L' hO ρ h2
        obtain ⟨p, e, h7, h8⟩ := H r h6
        exact ⟨e, .projectErr h4 (.err hr (.err ha (apart_error h7 h8)))⟩
    · obtain ⟨e, he, hb⟩ := breaks_one hb
      rcases List.mem_append.1 he with he | he
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
        exact (breaks_col hb).elim
      · obtain ⟨_, ρ, hρ, e', he', h6⟩ := hb
        cases List.mem_singleton.1 he'
        obtain ⟨u0, v, g1, g2, g3⟩ := hoist_runs hs _ _ (fun u hu ρ hρ => hi.length hO hu ρ hρ) h1
        obtain ⟨l, t', h3, h4, h5⟩ := hi.some hO g1
        obtain ⟨ρ0, h7, h8⟩ := Each.of_mem g2 ρ (g3.mem_iff.2 hρ)
        obtain ⟨r, hr, h9⟩ := Each.of_mem h5 ρ0 (h3.mem_iff.2 h7)
        obtain ⟨e', h10⟩ := (L hO).errs ⟨ρ0, ρ, [], by simp, h8, h9⟩ ⟨e, he, h6⟩
        exact ⟨e', .projectErr h4 (.err hr h10)⟩
end

theorem rfail_array_by {t : Ty} {ty : Core.SqlType} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType} {P : OrderedPlan} {j : Nat}
    {outs : List Hoist} (hc : Handing o ρo cur cur.length ps cols outs)
    (h : SortedReal M x w G node ⟨cols, types⟩ s P) (h' : SortedFail M x w G F node ⟨cols, types⟩ s P) :
    RFail M x o w G F node ρo cur (.subquery t "ARRAY" ps none s) (outs ++ [.sub .scalar (arrayBy ty P j)]) := by
  intro ρ r hh hr
  obtain ⟨ρ1, hands, (hh | ⟨t1, h1, h2⟩) | ⟨_, _, hh⟩⟩ := hc.fails (ext := []) hr (by simpa using hr.1) (by simpa using hh)
  · obtain ⟨p, hp⟩ := hands.exists
    have hk : ∀ e ∈ Core.Expr.col j :: P.order.map (·.1), e.static = true ∧ e.sizes = [] := fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨rfl, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
        rcases h.1 y hy with ⟨i, _, e⟩ | ⟨i, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
    rcases over_breaks ⟨rfl, rfl⟩ (fun a ha => by rw [List.mem_singleton.1 ha]; exact hk) hh with hh | ⟨u, h1, a, ha, s', sh, _, h2⟩
    · obtain ⟨e, he⟩ := h' p ρ1 (hands.sees hp) hh
      exact ⟨_, e, .sub, .subErr hp he⟩
    · obtain rfl := List.mem_singleton.1 ha
      obtain ⟨l, t', h4, h5, h6⟩ := h.some (hands.sees hp) h1
      have h7 : l.length = u.length := (Each.length h6).trans h4.length_eq
      refine ⟨_, _, .sub, Expr.Ev.arrayMany hp h5 fun hi => ?_⟩
      rw [h7] at hi
      have e : (Core.orderedCol (P.order.map (·.2)) none (sh.run (argRows w ρ1 ⟨.arrayAggBy none (P.order.map (·.2)), .col j :: P.order.map (·.1)⟩ u))).length = u.length := by
        rw [ordered_length, (sh.perm _).length_eq]; simp [argRows]
      rw [← e] at hi
      simp only [AggFn.run, hi, ↓reduceIte] at h2
      split at h2 <;> cases h2
  · rw [over_one h1] at h2; cases h2
  · exact hh.elim

end Flowtract.GoogleSql.Tree
