import Flowtract.GoogleSql.Tree.Sem

/-!
# Flowtract.GoogleSql.Tree.Filled — rows that have a value in every column asked for
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value)

theorem with_left {a b : Asn} {i : ColId} (h : ∃ v, a i = some v) : ∃ v, (a.with b) i = some v := by
  obtain ⟨v, h⟩ := h; unfold Asn.with; cases b i <;> simp [h]

theorem with_right {a b : Asn} {i : ColId} (h : ∃ v, b i = some v) : ∃ v, (a.with b) i = some v := by
  obtain ⟨v, h⟩ := h; exact ⟨v, by simp [Asn.with, h]⟩

theorem vals_some {r : Asn} : ∀ {ids : List ColId}, (∀ i ∈ ids, ∃ v, r i = some v) → ∃ vs, r.vals ids = some vs ∧ vs.length = ids.length
  | [], _ => ⟨[], rfl, rfl⟩
  | i :: ids, h => by
    obtain ⟨v, hv⟩ := h i (.head _)
    obtain ⟨vs, h1, h2⟩ := vals_some (r := r) (ids := ids) fun j hj => h j (.tail _ hj)
    exact ⟨v :: vs, by rw [Asn.vals] at *; simp [List.mapM_cons, hv, h1], by simp [h2]⟩

theorem mapM_total {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → ∃ bs, l.mapM f = some bs ∧ ∀ b ∈ bs, ∃ a ∈ l, f a = some b
  | [], _ => ⟨[], rfl, nofun⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (.head _)
    obtain ⟨bs, h1, h2⟩ := mapM_total (f := f) (l := l) fun x hx => h x (.tail _ hx)
    refine ⟨b :: bs, by simp [List.mapM_cons, hb, h1], fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, .head _, hb⟩
    · obtain ⟨x, hx, e⟩ := h2 y hy; exact ⟨x, .tail _ hx, e⟩

end Flowtract.GoogleSql.Tree
