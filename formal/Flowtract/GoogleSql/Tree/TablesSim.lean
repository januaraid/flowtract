import Flowtract.GoogleSql.Tree.SimScan
import Flowtract.GoogleSql.Tree.Tables

/-!
# Flowtract.GoogleSql.Tree.TablesSim — the one table of a call has the rows of all its tables
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Row Source Value Table Each Rel Form SqlType)

variable {w : World} {db : Source} {node : String} {ρo : Row}

theorem nulls_row {ts : List SqlType} {ρ : Row} :
    Core.rowOf (Core.exprsOf w.env ρo.full (ts.map (.lit · none))) ρ = List.replicate ts.length none := by
  simp [Core.rowOf, Core.exprsOf, List.map_map, Function.comp_def, Core.Expr.eval, List.map_const', Core.EDen.pure]

theorem uniteRow_eval {i : Nat} {b ts rest : List SqlType} {ρ : Row} (h : ρ.length = ts.length) :
    Core.rowOf (Core.exprsOf w.env ρo.full (uniteRow i b ts rest)) ρ =
      some (.int i) :: (List.replicate b.length none ++ (ρ ++ List.replicate rest.length none)) := by
  have e : ∀ l l' : List Core.Expr, Core.rowOf (Core.exprsOf w.env ρo.full (l ++ l')) ρ =
      Core.rowOf (Core.exprsOf w.env ρo.full l) ρ ++ Core.rowOf (Core.exprsOf w.env ρo.full l') ρ := by simp [Core.rowOf, Core.exprsOf]
  have h1 : Core.rowOf (Core.exprsOf w.env ρo.full ((List.range ts.length).map .col)) ρ = ρ := by rw [← h]; exact range_col
  show _ :: Core.rowOf (Core.exprsOf w.env ρo.full _) ρ = _
  rw [e, e, nulls_row, nulls_row, h1]; rfl

theorem unite_length {n : Nat} : ∀ {tss : List (List SqlType)} {us : List Table} {i b : Nat},
    Each (fun ts (u : Table) => ∀ ρ ∈ u, ρ.length = ts.length) tss us → b + tss.flatten.length = n → ∀ ρ ∈ Form.unite i b tss us, ρ.length = n + 1
  | [], [], _, _, _, _ => nofun
  | ts :: tss, u :: us, i, b, h, e => by
    intro ρ hρ
    rw [List.flatten_cons, List.length_append] at e
    rcases List.mem_append.1 hρ with hρ | hρ
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hρ
      have := h.1 r hr
      simp only [List.length_cons, List.length_append, List.length_replicate]; omega
    · exact unite_length h.2 (by omega) ρ hρ

theorem uniteRel_doc : ∀ {tss : List (List SqlType)} {qs : List (Rel × Nat)} {us : List Table} {i : Nat} {b : List SqlType},
    qs.map (·.2) = tss.map (·.length) → Each (fun (q : Rel × Nat) t => q.1.Doc w db node ρo t ∧ ∀ ρ ∈ t, ρ.length = q.2) qs us →
    (uniteRel i b tss qs).Doc w db node ρo (Form.unite i b.length tss us)
  | [], [], [], _, _, _, _ => .refl _
  | ts :: tss, q :: qs, u :: us, i, b, h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h
    refine ⟨_, _, ⟨u, h'.1.1, .refl _⟩, uniteRel_doc h.2 h'.2, ?_⟩
    rw [List.length_append]
    refine .of_eq (congrArg (· ++ _) (List.map_congr_left fun ρ hρ => ?_))
    exact uniteRow_eval ((h'.1.2 ρ hρ).trans h.1)

/-- The widths of the tables, read off the plans. -/
theorem widths_of : ∀ {tss : List (List SqlType)} {qs : List (Rel × Nat)} {us : List Table} {P : Rel × Nat → Table → Prop},
    qs.map (·.2) = tss.map (·.length) → Each (fun q t => P q t ∧ ∀ ρ ∈ t, ρ.length = q.2) qs us →
    Each (fun ts (u : Table) => ∀ ρ ∈ u, ρ.length = ts.length) tss us
  | [], [], [], _, _, _ => trivial
  | ts :: tss, q :: qs, u :: us, _, h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨fun ρ hρ => (h'.1.2 ρ hρ).trans h.1, widths_of h.2 h'.2⟩

theorem handed_some {f : Form} {qs : List (Rel × Nat)} {q : Rel} {m : Nat} (h : handedRel f qs = some (q, m)) {P : Rel × Nat → Table → Prop} {us : List Table}
    (h' : Each (fun q t => P q t ∧ ∀ ρ ∈ t, ρ.length = q.2) qs us) :
    ∃ rows, f.handed us = some rows ∧ ∀ ρ ∈ rows, ρ.length = m := by
  unfold handedRel at h
  split at h
  · split at h
    · rename_i hl; cases h
      refine ⟨_, ite_eq_left ?_, fun ρ hρ => (unite_length (widths_of hl h') (Nat.zero_add _) ρ hρ).trans (by simp [Form.united])⟩
      rw [← Each.length h', ← List.length_map (f := (·.2)), hl, List.length_map]
    · cases h
  · cases h
    rename_i hne
    match us, h' with
    | [u], h' => exact ⟨u, by unfold Form.handed; split <;> first | rfl | simp_all, h'.1.2⟩
  · cases h

/-- 意味: 1 つにまとめる実行計画が返しうる表は、呼び出しに渡される表を 1 つにまとめたもの。 -/
theorem handed_doc {f : Form} {qs : List (Rel × Nat)} {q : Rel} {m : Nat} (h : handedRel f qs = some (q, m)) {us : List Table}
    (h' : Each (fun (q : Rel × Nat) t => q.1.Doc w db node ρo t ∧ ∀ ρ ∈ t, ρ.length = q.2) qs us) {rows : Table} (e : f.handed us = some rows) :
    q.Doc w db node ρo rows := by
  unfold handedRel at h
  split at h
  · split at h
    · rename_i hl; cases h
      simp only [Form.handed, Option.ite_none_right_eq_some, Option.some.injEq] at e
      rw [← e.2]; exact uniteRel_doc (b := []) hl h'
    · cases h
  · cases h
    match us, h' with
    | [u], h' =>
      have : rows = u := by unfold Form.handed at e; split at e <;> simp_all
      rw [this]; exact h'.1.1
  · cases h

theorem uniteRel_clean : ∀ {tss : List (List SqlType)} {qs : List (Rel × Nat)} {i : Nat} {b : List SqlType},
    qs.map (·.2) = tss.map (·.length) → (uniteRel i b tss qs).DocClean w db node ρo → ∀ q ∈ qs, q.1.DocClean w db node ρo
  | [], [], _, _, _, _ => nofun
  | ts :: tss, q :: qs, i, b, h, hc => by
    simp only [List.map_cons, List.cons.injEq] at h
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hc.1.1
    · exact uniteRel_clean h.2 hc.2 r hr

theorem handed_clean {f : Form} {qs : List (Rel × Nat)} {q : Rel} {m : Nat} (h : handedRel f qs = some (q, m)) (hc : q.DocClean w db node ρo) :
    ∀ r ∈ qs, r.1.DocClean w db node ρo := by
  unfold handedRel at h
  split at h
  · split at h
    · rename_i hl; cases h; exact uniteRel_clean hl hc
    · cases h
  · cases h; exact fun r hr => by cases List.mem_singleton.1 hr; exact hc
  · cases h

end Flowtract.GoogleSql.Tree
