import Flowtract
import FlowtractTools

/-!
# Property preservation check (F0, CP-01)

Compares the current specification with the active baseline (`baselines/ACTIVE` names the
file). For every baseline id one of the following must hold, otherwise the check fails:
* **unchanged**: the theorem exists and its statement, dependency and axiom fingerprints
  are all equal to the baseline;
* **changed with record**: `baselines/changes.tsv` has a line
  `id<TAB>bridged<TAB>bridgeTheorem<TAB>reason` whose bridge theorem exists, depends only
  on allowed axioms and mentions a frozen earlier version (`Flowtract.Vxx`) in its
  statement (the meaning-preservation argument itself is reviewed, see completion-plan
  §2.2), or `id<TAB>retired<TAB>approvalRef<TAB>reason` with a non-empty approval.
New theorems are reported; they enter the next reviewed baseline.
-/

open Lean Elab Command FlowtractTools

def trimS (s : String) : String := (String.trimAscii s).toString

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def parseLine (l : String) : Option (String × String × String × String) :=
  match l.splitOn "\t" with
  | [a, b, c, d] => some (a, b, c, d)
  | [a, b, c] => some (a, b, c, "")
  | _ => none

#eval show CommandElabM Unit from do
  let activeRaw ← IO.FS.readFile "baselines/ACTIVE"
  let active := trimS activeRaw
  let base ← IO.FS.readFile ("baselines/" ++ active)
  let changesTxt : String ← IO.FS.readFile "baselines/changes.tsv"
  let changeLines : List String := changesTxt.splitOn "\n"
  let changes : List (String × String × String × String) :=
    (changeLines.filter (fun l => !l.startsWith "#" && trimS l != "")).filterMap parseLine
  let env ← getEnv
  let mut errors : Array String := #[]
  let mut ok := 0
  let mut recorded := 0
  let mut seen : NameSet := {}
  for l in base.splitOn "\n" do
    if l.startsWith "#" || trimS l == "" then continue
    let some (idS, st, dep, ax) := parseLine l | errors := errors.push s!"malformed baseline line: {l}"; continue
    let id := idS.toName
    seen := seen.insert id
    let current ← liftCoreM (do
      if env.contains id then return some (← fingerprint id) else return none)
    let axNow := current.map (fun f => ",".intercalate (f.axioms.map toString))
    let same := match current with
      | some f => f.statement == st && f.deps == dep && axNow == some ax
      | none => false
    if same then
      ok := ok + 1
    else
      match changes.find? (fun c => c.1 == idS) with
      | some (_, "bridged", bridge, _) =>
        let bn := bridge.toName
        match env.find? bn with
        | some (.thmInfo t) =>
          let axs ← liftCoreM (collectAxioms bn)
          let frozen := t.type.getUsedConstants.any (fun c =>
            [`Flowtract.V03, `Flowtract.V04, `Flowtract.V05, `Flowtract.V06].any (·.isPrefixOf c))
          if axs.all allowedAxioms.contains && frozen then recorded := recorded + 1
          else errors := errors.push s!"{idS}: bridge {bridge} uses disallowed axioms or no frozen version"
        | _ => errors := errors.push s!"{idS}: bridge theorem {bridge} missing"
      | some (_, "retired", appr, _) =>
        if trimS appr != "" then recorded := recorded + 1
        else errors := errors.push s!"{idS}: retirement without approval reference"
      | _ =>
        let why := match current with
          | none => "missing"
          | some f =>
            (if f.statement != st then "statement " else "") ++
            (if f.deps != dep then "dependencies " else "") ++
            (if axNow != some ax then s!"axioms({ax} -> {axNow.getD ""}) " else "")
        errors := errors.push s!"{idS}: changed without record: {why}"
  let names ← liftCoreM catalog
  let added := names.filter (fun n => !seen.contains n)
  logInfo s!"baseline {active}: unchanged {ok}, changed-with-record {recorded}, new {added.length}, violations {errors.size}"
  for n in added do logInfo s!"new: {n}"
  unless errors.isEmpty do
    throwError s!"PROPERTY CHECK FAILED:\n{"\n".intercalate errors.toList}"
