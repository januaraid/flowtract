import Flowtract

/-! Prints the statement and axiom dependencies of every RV-01..11 regression theorem.
Run: `lake env lean scripts/RVRegression.lean` (in formal/). -/

open Flowtract.Regression

#check @rv01_before
#check @rv01_after
#check @rv01_after_complete
#check @rv01_equivalence
#check @rv02_before
#check @rv02_after
#check @rv03_before
#check @rv03_after
#check @rv04_before
#check @rv04_after
#check @rv05_before
#check @rv05_after
#check @rv06_before
#check @rv06_after
#check @rv07_before
#check @rv07_after
#check @rv07_conflict_unsound
#check @rv08_before
#check @rv08_after
#check @rv08_release
#check @rv09_before
#check @rv09_after
#check @rv10_before
#check @rv10_after_full
#check @rv10_after_delta
#check @rv11_before
#check @rv11_after
#print axioms rv01_before
#print axioms rv01_after
#print axioms rv01_after_complete
#print axioms rv01_equivalence
#print axioms rv02_before
#print axioms rv02_after
#print axioms rv03_before
#print axioms rv03_after
#print axioms rv04_before
#print axioms rv04_after
#print axioms rv05_before
#print axioms rv05_after
#print axioms rv06_before
#print axioms rv06_after
#print axioms rv07_before
#print axioms rv07_after
#print axioms rv07_conflict_unsound
#print axioms rv08_before
#print axioms rv08_after
#print axioms rv08_release
#print axioms rv09_before
#print axioms rv09_after
#print axioms rv10_before
#print axioms rv10_after_full
#print axioms rv10_after_delta
#print axioms rv11_before
#print axioms rv11_after
#print axioms Flowtract.gate_iff
#print axioms Flowtract.releaseGate_iff
#print axioms Flowtract.gate_closure_sound
#print axioms Flowtract.gate_full_complete
#print axioms Flowtract.gate_delta_complete
#print axioms Flowtract.Sql.exact_deterministic
#print axioms Flowtract.Sql.sql_preservation_transfer
#print axioms Flowtract.Pipeline.dagLowering_sound
#print axioms Flowtract.Repository.changed_in_delta
#print axioms Flowtract.gate_semantic_sound
#print axioms Flowtract.releaseGate_semantic_sound
#print axioms Flowtract.Dependency.checkClosure_acyclic
#print axioms Flowtract.Repository.removal_requires_retire
#print axioms Flowtract.preserves_real_of_exact
#print axioms Flowtract.Sql.lowerQ_sound
