import Flowtract.GoogleSql.Tree.FailJoin
import Flowtract.GoogleSql.Tree.RealRec

/-!
# Flowtract.GoogleSql.Tree.FailRec — WITH RECURSIVE whose plan fails

The plan stops in the base, in an iteration it reaches, or because rows are left after the last iteration. The tree permits an error at
the same place.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn Breaks Contract)

variable {D : Decls} {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {M : Meaning} {x : Ctx} {O : Outer} {ts : List Core.SqlType}

theorem CtxFail.bind {W : Withs} (hx : CtxFail D w G F node W x) (hW : ∀ e ∈ W, Core.workName ∉ e.2.rel.tables) {rows rows' : Table} :
    CtxFail (D.bind ts) w (G.bind rows) (Core.workOk F) node W (x.bind rows') := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨fun n l hn ρo hf => ?_, ?_⟩
  · obtain ⟨e, hf⟩ := hf
    rw [bind_tables e] at hn
    obtain ⟨err, h3⟩ := h1 n l hn ρo hf
    exact ⟨err, by simp only [Ctx.bind, Ctx.tables, ite_eq_right e]; exact h3⟩
  · refine Each.mono_mem (l := W) (fun e he c h => ⟨h.1, fun o ρo hO hr => ?_⟩) h2
    have ha : ∀ n ∈ e.2.rel.tables, (G.bind rows).GivesAt G n ∧ ∀ o, Core.workOk F n o ↔ F n o := fun n hn => by
      have hne : n ≠ Core.workName := fun h => hW e he (h ▸ hn)
      exact ⟨fun o t => by simp only [Core.Reading.bind, ite_eq_right hne], fun o => ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩⟩
    rw [meaning_bind]
    exact h.2 o ρo hO ((Core.Rel.fails_alike _ (G := G.bind rows) (G' := G) (F := Core.workOk F) (F' := F) rfl ha ρo).1 hr)

theorem loopAt_le {S : List Row → List Row → Prop} {d : Bool} {j i : Nat} {s t seen new : List Row} (h : Core.Den.LoopAt d S j s t i seen new) : i ≤ j := by
  induction h with
  | here => exact Nat.le_refl _
  | next _ _ _ ih => omega

theorem rounds_fail {q : Rel} {st : List (Scan × List Col)} {o : Asn} {ρo : Row} {n j i : Nat} {s t seen new : Table} (hs : StepReal M x w G node o ρo n st q)
    (hf : ∀ new' : Table, new'.Perm t → (∀ v ∈ new', v.length = n) → q.Fails w (G.bind t) (Core.workOk F) node ρo → ∃ e, Inputs.Ev M (x.bind new') o st (.error e))
    (h : Core.Den.LoopAt false (fun x y => q.Runs w (G.bind x) node ρo y) j s t i seen new) (ht : t ≠ [])
    (hb : (j < Core.iterationLimit ∧ q.Fails w (G.bind t) (Core.workOk F) node ρo) ∨ j = Core.iterationLimit) :
    ∀ {seen' new' : Table}, new'.Perm new → (∀ v ∈ new', v.length = n) → ∀ {f : Nat}, i + f = Core.iterationLimit →
      i ≤ j ∧ ∃ e, Rounds.Ev M x o st f seen' new' (.error e) := by
  induction h with
  | here =>
    intro seen' new' h2 h4 f hif
    have hne := ne_nil_perm h2 ht
    refine ⟨Nat.le_refl _, ?_⟩
    rcases hb with ⟨h5, h6⟩ | h5
    · obtain ⟨e, h7⟩ := hf new' h2 h4 h6
      match f, hif with
      | 0, hif => omega
      | f + 1, _ => exact ⟨e, .err hne h7⟩
    · exact ⟨_, .limit hne (by omega)⟩
  | @next i seen new u hn hu hl ih =>
    intro seen' new' h2 h4 f hif
    obtain ⟨vs, h5, h6, h7⟩ := hs _ _ h2 h4 _ hu
    match f, hif with
    | 0, hif =>
      -- after the last iteration there is no further one
      have hij : i + 1 ≤ j := loopAt_le hl
      omega
    | f + 1, hif =>
      obtain ⟨h8, e, h9⟩ := ih (seen' := seen' ++ vs) h5 h7 (f := f) (by omega)
      exact ⟨by omega, e, .next (ne_nil_perm h2 hn) h6 h9⟩

theorem inputs_fail {is : List (Scan × List Col)} {qs : List Rel} {q : Rel} {o : Asn} {ρo : Row} (hi : IFail M x w G F node O is qs)
    (hq : unionAll qs = .ok q) (hO : Sees O o ρo) (hr : q.Fails w G F node ρo) : ∃ e, Inputs.Ev M x o is (.error e) := by
  obtain ⟨⟨s, cs⟩, h3, e, h4⟩ := hi o ρo hO (unionAll_fails hq hr)
  exact ⟨e, .err h3 h4⟩

theorem recursive_fail {h : Head} {b st : List (Scan × List Col)} {ps qs : List Rel} {p q : Rel} {P : Plan}
    (hb : IReal M x w G node O b ps) (hbf : IFail M x w G F node O b ps)
    (hs : ∀ rows rows' : Table, rows'.Perm rows → (∀ v ∈ rows', v.length = ts.length) → IReal M (x.bind rows') w (G.bind rows) node O st qs)
    (hsf : ∀ rows rows' : Table, rows'.Perm rows → (∀ v ∈ rows', v.length = ts.length) → IFail M (x.bind rows') w (G.bind rows) (Core.workOk F) node O st qs)
    (hp : unionAll ps = .ok p) (hq : unionAll qs = .ok q) (hl : ∀ i ∈ b ++ st, (kept i.2).length = h.cols.length) (ht : ts.length = h.cols.length)
    (h2 : checked D O ⟨.recur false p q, h.cols⟩ = .ok P) : RSFail M x w G F node O (.recursive h b st) P := fun o ρo hO hr => by
  cases checked_ok h2
  rcases hr with hr | ⟨u, h3, j, seen, new, h4, h5, h6⟩
  · obtain ⟨e, h3⟩ := inputs_fail hbf hp hO hr
    exact ⟨e, .recursiveBaseErr h3⟩
  · obtain ⟨vs, h7, h8, h9⟩ := inputs_real hb hp (fun i hi => hl i (List.mem_append_left _ hi)) hO h3
    have step : StepReal M x w G node o ρo h.cols.length st q := fun new new' hn hln u hu =>
      inputs_real (hs new new' hn (ht ▸ hln)) hq (fun i hi => hl i (List.mem_append_right _ hi)) hO hu
    obtain ⟨_, e, h10⟩ := rounds_fail step (fun new' hn hln hf => inputs_fail (hsf _ new' hn (ht ▸ hln)) hq hO hf) h4 h5 h6 (seen' := vs) h7 h9 (Nat.zero_add _)
    exact ⟨e, .recursiveErr h8 h10⟩

theorem ref_fail {h : Head} {lay : Layout} {ps : List Nat} {P : Plan} (hT : TablesFail D x.tables F) (hl : D.tables Core.workName = some lay)
    (h2 : checked D O ⟨if ps = List.range lay.types.length then .scan Core.workName else .project (ps.map .col) (.scan Core.workName), h.cols⟩ = .ok P) :
    RSFail M x w G F node O (.recursiveRef h) P := fun o ρo hO hr => by
  obtain ⟨e, h3⟩ := table_fail (a := "") (is := List.range h.all.length) hT hl rfl h2 o ρo hO hr
  exact ⟨e, .recursiveRef h3⟩

end Flowtract.GoogleSql.Tree
