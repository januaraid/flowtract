import Bridge.Leaf
import Bridge.Nary
import Bridge.Present
import Candidates.Nondeterminism
import Candidates.StringKernel
import Candidates.TypedRows
import Cases.Baskets
import Cases.Boundary
import Cases.Dedup
import Cases.GuardedDivision
import Cases.Holes
import Cases.IncrementalMerge
import Cases.LeftJoin
import Cases.MaskedMail
import Cases.Months
import Cases.SalesByCustomer
import Cases.ShopOrders
import Cases.TwoNodes
import Cases.ValidSales
import GModel.Typing
import Lean

/-! `lake env lean Tools/Axioms.lean` — fails if a declaration of this project depends on an
axiom other than the three permitted ones; prints the axioms of the main theorems. -/

open Lean

run_cmd do
  let env ← getEnv
  let ours := [`GModel, `Bridge, `Cases, `Candidates]
  let mut thms := 0
  let mut all := 0
  for (n, c) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      if ours.contains (env.header.moduleNames[i.toNat]!.getRoot) then
        all := all + 1
        if c matches .thmInfo _ then thms := thms + 1
        for a in ← Lean.collectAxioms n do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            logError m!"{n} depends on {a}"
  logInfo m!"{all} declarations, {thms} of them theorems, checked"

#print axioms GModel.Rel.den_sound
#print axioms GModel.Rel.verified_iff
#print axioms GModel.Rel.refuted
#print axioms GModel.Rel.det_unique
#print axioms GModel.Rel.den_at
#print axioms GModel.Rel.check_safe
#print axioms GModel.EDen.conn_assoc
#print axioms GModel.Expr.den_norm
#print axioms GModel.Rel.meets_shows
#print axioms GModel.Rel.wide
#print axioms GModel.Den.late_any
#print axioms Bridge.Nary.nary_iff
#print axioms Bridge.Nary.nesting_matters
#print axioms Bridge.Leaf.leaf_forgets
#print axioms Bridge.present_iff
#print axioms Cases.ShopOrders.verified
#print axioms Cases.Dedup.verified
#print axioms Cases.LeftJoin.verified
#print axioms Cases.SalesByCustomer.verified
#print axioms Cases.ValidSales.verified
#print axioms Cases.Holes.join_verified
#print axioms Cases.Holes.join_fault
#print axioms Cases.Holes.window_verified
#print axioms Cases.Holes.window_fault
#print axioms Cases.Holes.sub_verified
#print axioms Cases.Holes.sub_fault
#print axioms Cases.Holes.lookup_fault
#print axioms Cases.Holes.mixed_fault
#print axioms Cases.Holes.lookup_verified
#print axioms Cases.Holes.dimension_verified
#print axioms Cases.Holes.dimension_fault
#print axioms Cases.Holes.zero_alone
#print axioms Cases.GuardedDivision.guarded_runs
#print axioms Cases.Baskets.verified
#print axioms Cases.IncrementalMerge.always_unique
#print axioms Cases.MaskedMail.verified
#print axioms Cases.Months.verified
#print axioms Cases.TwoNodes.sales_ok
