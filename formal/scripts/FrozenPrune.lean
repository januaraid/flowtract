import Lean
import Flowtract
import FlowtractRegression

/-! F0.1 / OPT-01: minimality of the frozen copies `Flowtract.Regression.V0x`.

Computes the declarations of the frozen modules that the regression modules
(`Flowtract.Regression.*` other than `V0x`) need, through EVERY constant reference: types,
values, proofs, inductive constructors and `all`, recursor rules, constructor parents.
Prints

* `need <module> <constants> <needed>` per frozen module, and
* `delete <module> <firstLine> <lastLine> <names>` for each top-level declaration range of a
  frozen module none of whose constants is needed (`--` the range covers the doc comment,
  attributes and the whole command).

Used as the pruning procedure (delete the printed ranges, rebuild, remove commands that no
longer elaborate, e.g. `example`s about deleted declarations) and as the minimality check of
`scripts/verify.sh phase`: after pruning it must print no `delete` line.
Run (in formal/): `lake env lean scripts/FrozenPrune.lean`. -/

open Lean Elab Command

namespace FrozenPrune

def frozenMod (m : Name) : Bool :=
  match m.components.map toString with
  | ["Flowtract", "Regression", v] => v.startsWith "V" && (v.drop 1).all Char.isDigit && v.length > 1
  | _ => false

def regMod (m : Name) : Bool :=
  match m.components.map toString with
  | ["Flowtract", "Regression", _] => !frozenMod m
  | _ => false

def refsOf (ci : ConstantInfo) : List Name :=
  let es : List Expr := match ci with
    | .defnInfo d => [d.type, d.value]
    | .thmInfo d => [d.type, d.value]
    | .opaqueInfo d => [d.type, d.value]
    | .recInfo d => d.type :: d.rules.map (·.rhs)
    | _ => [ci.type]
  let extra : List Name := match ci with
    | .inductInfo d => d.ctors ++ d.all
    | .ctorInfo d => [d.induct]
    | .recInfo d => d.all
    | _ => []
  es.foldl (fun acc e => e.getUsedConstants.toList ++ acc) extra

end FrozenPrune

open FrozenPrune in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let modOf := fun (n : Name) => (env.getModuleIdxFor? n).bind (fun i => env.header.moduleNames[i.toNat]?)
  -- 1. closure from the regression modules
  let mut todo : List Name := []
  for (n, _) in env.constants.toList do
    if (modOf n).any regMod then todo := n :: todo
  if todo.isEmpty then throwError "FrozenPrune: no regression module constants (wrong import?)"
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if (modOf n).any (fun m => frozenMod m || regMod m) then
        if let some ci := env.find? n then todo := FrozenPrune.refsOf ci ++ todo
  -- 2. declaration ranges of the frozen modules
  let mut ranges : Array (Name × Nat × Nat × Name) := #[]   -- module, first, last, constant
  let mut rangeless : Array Name := #[]
  let mut stats : Std.HashMap Name (Nat × Nat) := {}
  for (n, _) in env.constants.toList do
    let some m := modOf n | continue
    unless frozenMod m do continue
    let (a, k) := stats.getD m (0, 0)
    stats := stats.insert m (a + 1, k + (if seen.contains n then 1 else 0))
    match ← liftCoreM (findDeclarationRanges? n) with
    | some r => ranges := ranges.push (m, r.range.pos.line, r.range.endPos.line, n)
    | none => rangeless := rangeless.push n
  -- a needed constant without a range keeps the range of its nearest named prefix
  let hasRange := fun (n : Name) => ranges.any (·.2.2.2 == n)
  let mut keep : NameSet := {}
  for (_, _, _, n) in ranges do
    if seen.contains n then keep := keep.insert n
  for n in rangeless do
    if seen.contains n then
      let mut p := n.getPrefix
      while !p.isAnonymous && !hasRange p do p := p.getPrefix
      if p.isAnonymous then throwError s!"FrozenPrune: needed constant {n} has no declaration range"
      keep := keep.insert p
  -- 3. a range is deletable iff it overlaps no kept range (mutual blocks, structures, deriving)
  let kept := ranges.filter (fun (_, _, _, n) => keep.contains n)
  let overlaps := fun (m : Name) (a b : Nat) => kept.any (fun (m', a', b', _) => m == m' && a ≤ b' && a' ≤ b)
  let mut groups : Std.HashMap (Name × Nat × Nat) (Array Name) := {}
  for (m, a, b, n) in ranges do
    unless overlaps m a b do groups := groups.insert (m, a, b) ((groups.getD (m, a, b) #[]).push n)
  for (m, (a, k)) in stats.toList do
    IO.println s!"need\t{m}\t{a}\t{k}"
  let sorted := groups.toArray.qsort (fun x y => x.1.1.toString < y.1.1.toString ||
    (x.1.1 == y.1.1 && x.1.2.1 < y.1.2.1))
  for ((m, a, b), ns) in sorted do
    IO.println s!"delete\t{m}\t{a}\t{b}\t{String.intercalate "," (ns.toList.map toString)}"
