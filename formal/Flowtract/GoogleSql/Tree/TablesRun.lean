import Flowtract.GoogleSql.Tree.TablesSim
import Flowtract.GoogleSql.Tree.Fails

/-!
# Flowtract.GoogleSql.Tree.TablesRun — the one table of a call: its successes and its failures
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Row Table Each Rel Form SqlType)

variable {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {ρo : Row}

theorem uniteRel_runs : ∀ {tss : List (List SqlType)} {qs : List (Rel × Nat)} {i : Nat} {b : List SqlType},
    qs.map (·.2) = tss.map (·.length) → (∀ q ∈ qs, ∀ {u}, q.1.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = q.2) → ∀ {t}, (uniteRel i b tss qs).Runs w G node ρo t →
    ∃ us, Each (fun (q : Rel × Nat) t => q.1.Runs w G node ρo t) qs us ∧ t.Perm (Form.unite i b.length tss us)
  | [], [], _, _, _, _, _, h => ⟨[], trivial, h.symm⟩
  | ts :: tss, q :: qs, i, b, h, hq, t, ht => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨a, c, ⟨u, h1, -, h2⟩, h3, h4⟩ := ht
    obtain ⟨us, h5, h6⟩ := uniteRel_runs h.2 (fun q hm => hq q (.tail _ hm)) h3
    refine ⟨u :: us, ⟨h1, h5⟩, h4.symm.trans ((h2.symm.trans (.of_eq (List.map_congr_left fun ρ hρ => ?_))).append (h6.trans (.of_eq ?_)))⟩
    · exact uniteRow_eval ((hq q (.head _) h1 ρ hρ).trans h.1)
    · rw [List.length_append]

/-- 意味: 1 つにまとめる実行計画が成功して返す表は、それぞれの表の成功した結果を 1 つにまとめたもの。行の順序は問わない。 -/
theorem handed_runs {f : Form} {qs : List (Rel × Nat)} {q : Rel} {m : Nat} (h : handedRel f qs = some (q, m))
    (hq : ∀ q ∈ qs, ∀ {u}, q.1.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = q.2) {t : Table} (ht : q.Runs w G node ρo t) :
    ∃ us, Each (fun (q : Rel × Nat) t => q.1.Runs w G node ρo t) qs us ∧ (∃ rows, f.handed us = some rows ∧ t.Perm rows) ∧ ∀ ρ ∈ t, ρ.length = m := by
  have key : ∃ us, Each (fun (q : Rel × Nat) t => q.1.Runs w G node ρo t) qs us ∧ ∃ rows, f.handed us = some rows ∧ t.Perm rows := by
    unfold handedRel at h
    split at h
    · split at h
      · rename_i hl; cases h
        obtain ⟨us, h1, h2⟩ := uniteRel_runs (b := []) hl hq ht
        refine ⟨us, h1, _, ite_eq_left ?_, h2⟩
        rw [← Each.length h1, ← List.length_map (f := (·.2)), hl, List.length_map]
      · cases h
    · cases h
      exact ⟨[t], ⟨ht, trivial⟩, t, by unfold Form.handed; split <;> first | rfl | simp_all, .refl _⟩
    · cases h
  obtain ⟨us, h1, rows, h2, h3⟩ := key
  refine ⟨us, h1, ⟨rows, h2, h3⟩, fun ρ hρ => ?_⟩
  have : Each (fun (q : Rel × Nat) t => q.1.Runs w G node ρo t ∧ ∀ ρ ∈ t, ρ.length = q.2) qs us := by
    clear h h2 h3 ht
    induction qs generalizing us with
    | nil => cases us with | nil => trivial | cons => exact h1.elim
    | cons q qs ih => match us, h1 with | u :: us, h1 => exact ⟨⟨h1.1, hq q (.head _) h1.1⟩, ih (fun q hm => hq q (.tail _ hm)) us h1.2⟩
  obtain ⟨rows', h4, h5⟩ := handed_some h this
  rw [h2] at h4; cases h4
  exact h5 ρ (h3.mem_iff.1 hρ)

theorem uniteRel_fails : ∀ {tss : List (List SqlType)} {qs : List (Rel × Nat)} {i : Nat} {b : List SqlType},
    (uniteRel i b tss qs).Fails w G F node ρo → ∃ r ∈ qs, r.1.Fails w G F node ρo
  | [], _, _, _, h => by simp [uniteRel, Rel.Fails] at h
  | _ :: _, [], _, _, h => by simp [uniteRel, Rel.Fails] at h
  | ts :: tss, q :: qs, i, b, h => by
    rcases h with (h | ⟨u, _, h⟩) | h
    · exact ⟨q, .head _, h⟩
    · refine (Core.Breaks.columns h fun e he => ?_).elim
      simp only [uniteRow, List.mem_cons, List.mem_append, List.mem_map] at he
      rcases he with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact .inr (.inr ⟨_, _, rfl⟩)
      · exact .inr (.inr ⟨_, _, rfl⟩)
      · exact .inl ⟨_, rfl⟩
      · exact .inr (.inr ⟨_, _, rfl⟩)
    · obtain ⟨r, h1, h2⟩ := uniteRel_fails h; exact ⟨r, .tail _ h1, h2⟩

theorem handed_fails {f : Form} {qs : List (Rel × Nat)} {q : Rel} {m : Nat} (h : handedRel f qs = some (q, m)) (hf : q.Fails w G F node ρo) :
    ∃ r ∈ qs, r.1.Fails w G F node ρo := by
  unfold handedRel at h
  split at h
  · split at h
    · cases h; exact uniteRel_fails hf
    · cases h
  · cases h; exact ⟨_, .head _, hf⟩
  · cases h

end Flowtract.GoogleSql.Tree
