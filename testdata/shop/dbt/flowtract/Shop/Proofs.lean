import Shop.Spec

/-!
# Proofs for `mart.valid_orders` (placeholder for E3)

Proofs against the hand-written placeholder model of `Shop.Spec`. They are not proofs about
the compiled SQL: the engine that derives the model from the SQL does not exist yet.
-/

namespace Shop

theorem amountsPositive_holds : amountsPositive := by
  intro orders r hr
  simp only [validOrders, List.mem_map, List.mem_filter] at hr
  obtain ⟨o, ⟨_, ho⟩, rfl⟩ := hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
  exact ho.2

theorem noRowAdded_holds : noRowAdded := by
  intro orders
  simp only [validOrders, List.length_map]
  exact List.length_filter_le _ _

end Shop
