import Flowtract
import FlowtractRegression
import FlowtractTools

/-! F0.1 / OPT-01: faithfulness of the frozen copies to their Git source commits.

Mode `FLOWTRACT_FROZEN_MODE=frozen` (current tree): for every constant declared in a frozen
module `Flowtract.Regression.V0x` under the namespace `Flowtract.V0x`, prints
`<module>\t<historical name>\t<digest>`, where the historical name drops `.V0x` and the
digest is the declaration digest (`serConst` as in `entryDigest`: kind, universe parameters,
type, value of definitions, inductive/constructor/recursor data; normalized by `normConst`)
computed with every `Flowtract.V0x.*` name mapped back the same way.

Mode `FLOWTRACT_FROZEN_MODE=historical` (a tree of the source commit with the current tooling
overlaid): reads names from `FLOWTRACT_FROZEN_NAMES` and prints `<name>\t<digest>` with the
identity renaming, or `<name>\tMISSING`.

`scripts/FrozenCheck.sh` requires equality for every frozen constant. -/

open Lean Elab Command FlowtractTools

namespace FrozenDigests

def frozenVersion? (m : Name) : Option String :=
  match m.components.map toString with
  | ["Flowtract", "Regression", v] =>
    if v.length > 1 && v.startsWith "V" && (v.drop 1).all Char.isDigit then some v else none
  | _ => none

/-- `Flowtract.V0x.rest` ↦ `Flowtract.rest` (other names unchanged). -/
def unrename (v : String) (n : Name) : Name :=
  let cs := n.components
  match cs with
  | a :: b :: rest =>
    if a == `Flowtract && b.toString == v then rest.foldl (fun acc c => acc ++ c) `Flowtract else n
  | _ => n

/-- Normalization applied on BOTH sides before the digest (it does not weaken the comparison of
meaning): (a) universe parameters are renamed by position (`u_1, u_2, ...`), because their
hygienic names contain the declaring module; (b) string literals of the form
`Flowtract.V0x.rest` are mapped back like names (derived `Repr` instances embed constructor
names as strings); (c) a reference to an auxiliary declaration (a matcher `*.match_n`, or a
name with an internal component such as `_sparseCasesOn_n`, `_proof_n`) is replaced by the
digest of that declaration's own normalized content without its name, because Lean shares
structurally equal auxiliary declarations within one module and names them after their first
user, which the concatenation of several source files into one frozen module changes.
Auxiliary declarations are therefore compared by content at every use, not by name. -/
def isAux (env : Environment) (n : Name) : Bool := n.isInternal || Lean.Meta.isMatcherCore env n

def normExpr (env : Environment) (v : String) (r : Name → Name) (fuel : Nat)
    (ps : List Name) (e : Expr) : Expr :=
  let canon := (List.range ps.length).map (fun i => Level.param (Name.mkSimple s!"u_{i+1}"))
  let pre := s!"Flowtract.{v}."
  (e.instantiateLevelParams ps canon).replace fun x => match x with
    | .lit (.strVal s) => if v != "" && s.startsWith pre then
        some (.lit (.strVal ("Flowtract." ++ (s.drop pre.length).toString))) else none
    | .const m us => match fuel with
      | 0 => none
      | fuel + 1 =>
        if isAux env m then
          match env.find? m with
          | some ci => some (.const (Name.mkSimple ("aux#" ++ matcherKey env v r fuel ci)) us)
          | none => none
        else none
    | _ => none
where
  matcherKey (env : Environment) (v : String) (r : Name → Name) (fuel : Nat) (ci : ConstantInfo) : String :=
    sha (serConst r Name.anonymous (normConst env v r fuel ci))

  normConst (env : Environment) (v : String) (r : Name → Name) (fuel : Nat) (ci : ConstantInfo) :
      ConstantInfo :=
    let ps := ci.levelParams
    let lp := (List.range ps.length).map (fun i => Name.mkSimple s!"u_{i+1}")
    let n := normExpr env v r fuel ps
    match ci with
    | .defnInfo d => .defnInfo { d with levelParams := lp, type := n d.type, value := n d.value }
    | .thmInfo d => .thmInfo { d with levelParams := lp, type := n d.type, value := n d.value }
    | .opaqueInfo d => .opaqueInfo { d with levelParams := lp, type := n d.type, value := n d.value }
    | .axiomInfo d => .axiomInfo { d with levelParams := lp, type := n d.type }
    | .quotInfo d => .quotInfo { d with levelParams := lp, type := n d.type }
    | .inductInfo d => .inductInfo { d with levelParams := lp, type := n d.type }
    | .ctorInfo d => .ctorInfo { d with levelParams := lp, type := n d.type }
    | .recInfo d =>
      let rules := d.rules.map (fun rl => { rl with rhs := n rl.rhs })
      .recInfo { d with levelParams := lp, type := n d.type, rules := rules }

/-- Declaration digest after normalization; auxiliary declarations themselves are not listed
(see (c)); they are compared through every reference to them. -/
def digest (env : Environment) (v : String) (r : Name → Name) (n : Name) (ci : ConstantInfo) : String :=
  sha (serConst r n (normExpr.normConst env v r 4 ci))

end FrozenDigests

open FrozenDigests in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mode := (← IO.getEnv "FLOWTRACT_FROZEN_MODE").getD ""
  if mode == "frozen" then
    let mut out : Array String := #[]
    for (n, _) in env.constants.toList do
      let some m := moduleOf env n | continue
      let some v := frozenVersion? m | continue
      unless (Name.mkSimple "Flowtract" ++ Name.mkSimple v).isPrefixOf n do continue
      let r := unrename v
      let some ci := env.find? n | continue
      if isAux env n then continue
      let d := digest env v r n ci
      out := out.push s!"{m}\t{r n}\t{d}"
    if out.isEmpty then throwError "FrozenDigests: no frozen constants"
    for l in out.qsort (· < ·) do IO.println l
  else if mode == "historical" then
    let some f ← IO.getEnv "FLOWTRACT_FROZEN_NAMES" | throwError "FLOWTRACT_FROZEN_NAMES not set"
    let names := (((← IO.FS.readFile f).replace "\r" "").splitOn "\n").filter (· ≠ "")
    if names.isEmpty then throwError "FrozenDigests: empty name list"
    for s in names do
      let n := s.toName
      if let some ci := env.find? n then
        IO.println s!"{s}\t{digest env "" id n ci}"
      else IO.println s!"{s}\tMISSING"
  else throwError "set FLOWTRACT_FROZEN_MODE to frozen or historical"
