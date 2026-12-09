import Flowtract
import FlowtractTools

/-!
# Rust obligation check (F0; CP-04, CP-05)

For every obligation in `Flowtract.Obligations.catalog`: the reference definition exists,
its current fingerprint is computed, and the status is recomputed from the recorded
evidence that matches the current fingerprint (stale evidence never counts). Fails if a
reference is missing or registration is incomplete.
-/

open Lean Elab Command FlowtractTools Flowtract.Obligations

#eval show CommandElabM Unit from do
  let entries := catalog.map (fun o => (o.id, o.leanRef, reprStr o.form, o.phase))
  let mut missing : Array String := #[]
  let mut counts : Std.HashMap String Nat := {}
  for (id, ref, form, phase) in entries do
    if !(← getEnv).contains ref then
      missing := missing.push s!"{id}: missing reference {ref}"
      continue
    let fpNow ← liftCoreM (refFingerprint ref)
    let evs := evidence.filter (·.obligation == id)
    let st := status fpNow evs
    let key := reprStr st
    counts := counts.insert key (counts.getD key 0 + 1)
    IO.println s!"{id}\t{ref}\t{form}\t{phase}\t{fpNow}\t{key}"
  let unregistered := requiredRefs.filter (fun n => !(catalog.map (·.leanRef)).contains n)
  logInfo s!"obligations {entries.length}, required refs {requiredRefs.length}, unregistered {unregistered.length}, status {counts.toList}"
  unless missing.isEmpty && unregistered.isEmpty do
    throwError s!"OBLIGATION CHECK FAILED: {missing.toList} {unregistered}"
