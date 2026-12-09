import Lean
import FlowtractTools.Fingerprint

/-!
# FlowtractTools.Bridge — typed bridge acceptance (F0-RV-02)

A changed property `P` of baseline `B` (frozen namespace `ns`, e.g. `Flowtract.V06`) is
accepted as *bridged* only if all of the following are machine-checked. `rename` maps
`ns.x ↦ Flowtract.x`.

1. **Old property bound.** The frozen theorem `ns.P'` (with `rename (ns.P') = P`) is a
   faithful copy of the baseline entry: its statement and dependency fingerprints, computed
   under `rename`, equal the baseline's.
2. **Changed vocabulary computed, not declared.** `D` = constants used by the old statement.
   A frozen constant in `D` is *changed* if its transitive fingerprint under `rename`
   differs from that of its current counterpart (or the counterpart is missing). An
   unchanged frozen duplicate is rejected (the frozen copy must reference the current
   constant). Frozen types occurring in `D` or in the types of changed constants form `FT`;
   only nullary, universe-monomorphic types are supported (otherwise fail closed).
3. **Embeddings.** For every `T ∈ FT`: an embedding `e : ns.T → T` (exact type) and an
   injectivity theorem of exact type `∀ a b : ns.T, e a = e b → a = b`.
4. **Agreement.** For every changed non-type `c ∈ D` with old type `∀ xs : As, B`, the image
   `c'` is the replacement adapter if one is declared, otherwise `rename c`; its type must be
   the old type read over the new vocabulary. The agreement theorem must have the exact type
   `∀ xs, R (ns.c xs) (c' (E xs))` where `E` applies the embedding to arguments of a type in
   `FT` (other argument types must not mention frozen constants), and `R` is `↔` for `Prop`,
   `fun l r => e l = r` for a result type in `FT`, and `=` otherwise.
5. **Adapters are new-side.** Embedding and replacement adapters may not depend on frozen
   constants other than the types in `FT` and their constructors, recursors and generated
   auxiliaries (so an adapter cannot re-use the old semantics).
6. **Bridge.** The bridge theorem has the exact type `New → Old'`, where `New` is the
   current statement of the new property and `Old'` is the old statement with every frozen
   constant replaced by its image (projections only when field names agree). `Old'` must be
   type-correct and a proposition.
7. The declared maps are **exactly** the required ones; all theorems use allowed axioms only.

Exact type equality is `Expr` alpha-equivalence (binder names and annotations ignored).
The canonical description of everything checked (changed set, fingerprints, statement
digests) is returned and becomes part of the approval subject (F0-RV-03).

Not machine-checked (review): that the transfer argument is complete for higher-order
statements beyond the supported shapes — unsupported shapes are rejected, never accepted.
-/

namespace FlowtractTools.Bridge

open Lean Meta

def renameFrozen (ns : Name) (n : Name) : Name :=
  if ns.isPrefixOf n then n.replacePrefix ns `Flowtract else n

structure Maps where
  embed : List (Name × Name) := []
  inj : List (Name × Name) := []
  agree : List (Name × Name) := []
  replace : List (Name × Name) := []
  deriving Repr

def parseMaps (s : String) : Except String Maps := do
  if s == "-" || s == "" then return {}
  let mut m : Maps := {}
  for item in s.splitOn ";" do
    match item.splitOn ":" with
    | [role, kv] =>
      match kv.splitOn "=" with
      | [k, v] =>
        let p := (k.toName, v.toName)
        match role with
        | "embed" => m := { m with embed := m.embed ++ [p] }
        | "inj" => m := { m with inj := m.inj ++ [p] }
        | "agree" => m := { m with agree := m.agree ++ [p] }
        | "replace" => m := { m with replace := m.replace ++ [p] }
        | _ => throw s!"maps: unknown role {role}"
      | _ => throw s!"maps: malformed {item}"
    | _ => throw s!"maps: malformed {item}"
  return m

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isTypeFormer (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun _ b => return b.isSort && !b.isProp

structure Outcome where
  errors : Array String := #[]
  /-- Canonical description of what was checked (part of the approval subject). -/
  facts : Array String := #[]

abbrev BM := StateRefT Outcome MetaM

def err (s : String) : BM Unit := modify fun o => { o with errors := o.errors.push s }
def fact (s : String) : BM Unit := modify fun o => { o with facts := o.facts.push s }

def fresh {α} (x : FpM α) : BM α := do
  let r : CoreM α := x.run' {}
  r

def lookup (l : List (Name × Name)) (k : Name) : Option Name := (l.find? (·.1 == k)).map (·.2)

def keysEq (l : List (Name × Name)) (ks : List Name) : Bool :=
  let a := l.map (·.1)
  a.length == a.eraseDups.length && a.all ks.contains && ks.all a.contains

def thmType (n : Name) : BM (Option Expr) := do
  match (← getEnv).find? n with
  | some (.thmInfo t) =>
    if !t.levelParams.isEmpty then err s!"{n}: universe-polymorphic theorems unsupported"; return none
    return some t.type
  | _ => err s!"{n}: theorem not found"; return none

def checkAxioms (n : Name) : BM Unit := do
  let axs ← collectAxioms n
  for a in axs do
    unless allowedAxioms.contains a do err s!"{n}: uses disallowed axiom {a}"

/-- Structures of all projections in `e`. -/
partial def projs : Expr → List (Name × Nat)
  | .proj s i b => (s, i) :: projs b
  | .app f a => projs f ++ projs a
  | .lam _ t b _ | .forallE _ t b _ => projs t ++ projs b
  | .letE _ t v b _ => projs t ++ projs v ++ projs b
  | .mdata _ b => projs b
  | _ => []

/-- Replace frozen constants by their images; projections of frozen structures are renamed
only if their field names agree with the current structure. -/
def transport (ns : Name) (img : Name → Name) (e : Expr) : BM Expr := do
  let env ← getEnv
  for (s, i) in (projs e).eraseDups do
    if ns.isPrefixOf s then
      let fOld := getStructureFields env s
      let fNew := getStructureFields env (renameFrozen ns s)
      if fOld[i]? != fNew[i]? || fOld.size != fNew.size || fOld.isEmpty then
        err s!"projection {s}.{i}: field names differ from {renameFrozen ns s}"
  return e.replace fun x => match x with
    | .const n us => if ns.isPrefixOf n then some (.const (img n) us) else none
    | .proj s i b => if ns.isPrefixOf s then some (.proj (renameFrozen ns s) i (b.replace fun y =>
        match y with
        | .const n us => if ns.isPrefixOf n then some (.const (img n) us) else none
        | _ => none)) else none
    | _ => none

/-- Frozen constants an adapter may depend on: the embedded types and their generated parts. -/
def adapterMayUse (env : Environment) (ft : List Name) (n : Name) : Bool :=
  ft.contains n ||
    (ft.contains n.getPrefix &&
      (match env.find? n with
        | some (.ctorInfo _) | some (.recInfo _) => true
        | _ => isAuxRecursor env n || isNoConfusion env n || (env.getProjectionFnInfo? n).isSome ||
            (match n with
              | .str _ l => ["ctorIdx", "toCtorIdx", "noConfusionType"].contains l
              | _ => false)))

structure Input where
  ns : Name
  propertyId : Name
  baseStatement : String
  baseDeps : String
  frozenThm : Name
  newThm : Name
  bridge : Name
  maps : Maps

def runCore (i : Input) : BM Unit := do
  let env ← getEnv
  let frozen := fun (n : Name) => i.ns.isPrefixOf n
  let r := renameFrozen i.ns
  -- 1. old property bound to the baseline
  if r i.frozenThm != i.propertyId then
    err s!"frozen theorem {i.frozenThm} is not the frozen copy of {i.propertyId}"
  let some oldTy ← thmType i.frozenThm | return
  let fpOld ← fresh (fingerprintR r i.frozenThm)
  if fpOld.statement != i.baseStatement || fpOld.deps != i.baseDeps then
    err s!"frozen theorem {i.frozenThm} is not faithful to the baseline entry of {i.propertyId}"
  fact s!"old {i.frozenThm} {fpOld.statement} {fpOld.deps}"
  let some newTy ← thmType i.newThm | return
  let fpNew ← fresh (fingerprint i.newThm)
  fact s!"new {i.newThm} {fpNew.statement} {fpNew.deps} {fpNew.axioms}"
  -- 2. changed vocabulary
  let d := oldTy.getUsedConstants.toList.eraseDups
  let mut changed : Array Name := #[]
  let mut ft : Array Name := #[]
  for c in d.filter frozen do
    let some ci := env.find? c | err s!"{c}: unknown"; continue
    let oldFp ← fresh (refFingerprintR r c)
    let curFp ← if env.contains (r c) then fresh (refFingerprint (r c)) else pure "absent"
    if oldFp == curFp then
      err s!"{c}: frozen duplicate of unchanged {r c} (reference the current constant)"
      continue
    if ← isTypeFormer ci.type then
      unless ft.contains c do ft := ft.push c
    else
      changed := changed.push c
      for t in ci.type.getUsedConstants do
        if frozen t then
          if let some tci := env.find? t then
            if (← isTypeFormer tci.type) && !ft.contains t then ft := ft.push t
  let ftL := (ft.qsort (fun a b => a.toString < b.toString)).toList
  let chL := (changed.qsort (fun a b => a.toString < b.toString)).toList
  fact s!"changed-types {ftL}"
  fact s!"changed {chL}"
  -- 7. exactness of the declared maps
  unless keysEq i.maps.embed ftL do err s!"embeddings must be declared exactly for {ftL}"
  unless keysEq i.maps.inj ftL do err s!"injectivity theorems must be declared exactly for {ftL}"
  unless keysEq i.maps.agree chL do err s!"agreement theorems must be declared exactly for {chL}"
  unless i.maps.replace.all (fun p => chL.contains p.1) do err "replacement adapters only for changed constants"
  -- 3. embeddings
  for t in ftL do
    let some tci := env.find? t | continue
    let t' := r t
    unless tci.levelParams.isEmpty && tci.type.isSort do
      err s!"{t}: only nullary universe-monomorphic types can be embedded"; continue
    unless env.contains t' do err s!"{t}: no current type {t'}"; continue
    let some e := lookup i.maps.embed t | continue
    unless env.contains e do err s!"embedding {e} not found"; continue
    match env.find? e with
    | some eci =>
      if frozen e then err s!"embedding {e} is frozen"
      unless eci.type == .forallE `x (.const t []) (.const t' []) .default do
        err s!"embedding {e}: type must be {t} → {t'}"
      fact s!"embed {t} {e} {← fresh (refFingerprint e)}"
    | none => err s!"embedding {e} not found"
    if let some j := lookup i.maps.inj t then
      if let some jty ← thmType j then
        let want ← withLocalDeclD `a (.const t []) fun a => withLocalDeclD `b (.const t []) fun b => do
          let h ← mkEq (mkApp (.const e []) a) (mkApp (.const e []) b)
          mkForallFVars #[a, b] (← mkArrow h (← mkEq a b))
        unless jty == want do err s!"injectivity {j}: type must be {← ppExpr want}"
        checkAxioms j
        fact s!"inj {t} {j} {statementDigest id (← getConstInfo j)}"
  -- 4. agreement
  let embOf := fun (t : Name) => (lookup i.maps.embed t).map (fun e => Expr.const e [])
  let img := fun (c : Name) => (lookup i.maps.replace c).getD (r c)
  for c in chL do
    let some ci := env.find? c | continue
    if ci matches .thmInfo _ then err s!"{c}: a theorem in a statement is unsupported"; continue
    unless ci.levelParams.isEmpty do err s!"{c}: universe-polymorphic constants unsupported"; continue
    let c' := img c
    let wantImgTy ← transport i.ns r ci.type
    match env.find? c' with
    | some cci =>
      if frozen c' then err s!"image {c'} of {c} is frozen"
      unless cci.type == wantImgTy do
        err s!"{c'}: type differs from the old type of {c} read over the new vocabulary; declare a replacement adapter"
    | none => err s!"{c}: no image {c'} (declare a replacement adapter or retire the property)"
    let want? : Option Expr ← forallTelescope ci.type fun xs b => do
      let mut args : Array Expr := #[]
      let mut ok := true
      for x in xs do
        let a ← inferType x
        match a with
        | .const t [] =>
          if ftL.contains t then
            match embOf t with
            | some e => args := args.push (mkApp e x)
            | none => ok := false
          else if frozen t then ok := false
          else args := args.push x
        | _ =>
          if a.getUsedConstants.any frozen then ok := false
          else args := args.push x
      if !ok then return none
      let lhs := mkAppN (.const c []) xs
      let rhs := mkAppN (.const c' []) args
      let rel ← if b.isProp then pure (mkApp2 (.const ``Iff []) lhs rhs)
        else match b with
          | .const t [] =>
            if ftL.contains t then
              match embOf t with
              | some e => mkEq (mkApp e lhs) rhs
              | none => return none
            else if frozen t then return none
            else mkEq lhs rhs
          | _ => if b.getUsedConstants.any frozen then return none else mkEq lhs rhs
      return some (← mkForallFVars xs rel)
    match want? with
    | none => err s!"{c}: argument or result type outside the supported shapes (fail closed)"
    | some want =>
      unless ← isTypeCorrect want do err s!"{c}: agreement statement is not type-correct"; continue
      match lookup i.maps.agree c with
      | some a =>
        if let some aty ← thmType a then
          unless aty == want do err s!"agreement {a}: type must be {← ppExpr want}"
          checkAxioms a
          fact s!"agree {c} {a} {statementDigest id (← getConstInfo a)}"
      | none => pure ()
    if let some a := lookup i.maps.replace c then
      fact s!"replace {c} {a} {← fresh (refFingerprint a)}"
  -- 5. adapters are new-side
  for (_, a) in i.maps.embed ++ i.maps.replace do
    if let some aci := env.find? a then
      for n in (depClosure env (contentOf aci)).toList do
        if frozen n && !adapterMayUse env ftL n then
          err s!"adapter {a} depends on frozen {n} (old semantics may not be re-used)"
  -- 6. bridge
  let old' ← transport i.ns img oldTy
  unless ← isTypeCorrect old' do err "old statement read over the new vocabulary is not type-correct"; return
  unless (← inferType old').isProp do err "old statement read over the new vocabulary is not a proposition"
  let want := Expr.forallE `h newTy old' .default
  let some bty ← thmType i.bridge | return
  unless bty == want do err s!"bridge {i.bridge}: type must be {← ppExpr want}"
  checkAxioms i.bridge
  checkAxioms i.frozenThm
  fact s!"bridge {i.bridge} {statementDigest id (← getConstInfo i.bridge)}"

/-- Any exception (e.g. an ill-typed constructed statement) is a rejection, never a pass. -/
def run (i : Input) : BM Unit := do
  try runCore i
  catch e => err s!"bridge check aborted: {← e.toMessageData.toString}"

def check (i : Input) : MetaM Outcome := do
  let (_, o) ← (run i).run {}
  return o

end FlowtractTools.Bridge
