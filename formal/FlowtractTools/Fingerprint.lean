import Lean

/-!
# FlowtractTools.Fingerprint — fingerprints of proven properties (F0, CP-01)

For a theorem `n` three fingerprints are computed:
* **statement**: the elaborated statement (`ConstantInfo.type`) rendered with the
  kernel-level `Expr` printer (`Expr.dbgToString`: fully qualified names, all implicit
  arguments, no notation), hashed with FNV-1a 64;
* **dependencies**: every constant reachable from the statement through *types and
  definition bodies* (theorem bodies are irrelevant to the statement's meaning),
  restricted to the `Flowtract` namespace for content, with names of outside constants
  (Lean core) recorded by name only; the sorted list of `name|kind|type|value` is hashed;
  this catches changes of definitions the statement depends on, including external
  assumptions such as `CheckersSound` or `EngineConformance`;
* **axioms**: the sorted list of axioms the proof depends on (`collectAxioms`).
-/

namespace FlowtractTools

open Lean

def fnv1a64 (s : String) : UInt64 := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for b in s.toUTF8.toList do
    h := (h ^^^ b.toUInt64) * 1099511628211
  return h

def hex (u : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 u.toNat)
  "".pushn '0' (16 - s.length) ++ s

def fp (s : String) : String := hex (fnv1a64 s)

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Content that defines the meaning of a constant for the purpose of statements. -/
def contentOf (ci : ConstantInfo) : List Expr :=
  match ci with
  | .defnInfo d => [d.type, d.value]
  | .opaqueInfo d => [d.type, d.value]
  | _ => [ci.type]

def inScope (n : Name) : Bool := (`Flowtract).isPrefixOf n

/-- Transitive dependency closure of a list of expressions (constants in scope). -/
partial def depClosure (env : Environment) (start : List Expr) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List Name := start.foldl (fun acc e => e.getUsedConstants.toList ++ acc) []
  while !todo.isEmpty do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if inScope n then
        if let some ci := env.find? n then
          -- inductive types: include their constructors' types
          let extra : List Name := match ci with
            | .inductInfo d => d.ctors
            | .ctorInfo d => [d.induct]
            | _ => []
          for e in contentOf ci do
            todo := e.getUsedConstants.toList ++ todo
          todo := extra ++ todo
  return seen

structure Fingerprint where
  id : Name
  statement : String
  deps : String
  axioms : List Name

def fingerprint (n : Name) : CoreM Fingerprint := do
  let env ← getEnv
  let some ci := env.find? n | throwError s!"unknown constant {n}"
  let deps := depClosure env [ci.type]
  let lines := deps.toList.map (fun d =>
    if inScope d then
      match env.find? d with
      | some dci => s!"{d}|{kindOf dci}|" ++ ";".intercalate ((contentOf dci).map Expr.dbgToString)
      | none => s!"{d}|missing"
    else s!"{d}|external")
  let sorted := lines.toArray.qsort (· < ·) |>.toList
  let axs ← collectAxioms n
  let axSorted := (axs.qsort (fun a b => a.toString < b.toString)).toList
  return { id := n, statement := fp ci.type.dbgToString, deps := fp ("\n".intercalate sorted),
           axioms := axSorted }

/-- Fingerprint of a reference definition (its own body and everything it depends on);
used to detect stale implementation evidence (CP-05). -/
def refFingerprint (n : Name) : CoreM String := do
  let env ← getEnv
  let some ci := env.find? n | throwError s!"unknown constant {n}"
  let deps := (depClosure env (contentOf ci)).insert n
  let lines := deps.toList.map (fun d =>
    if inScope d then
      match env.find? d with
      | some dci => s!"{d}|{kindOf dci}|" ++ ";".intercalate ((contentOf dci).map Expr.dbgToString)
      | none => s!"{d}|missing"
    else s!"{d}|external")
  return fp ("\n".intercalate (lines.toArray.qsort (· < ·)).toList)

/-- Catalog of proven properties: user-level theorems of the specification. Frozen
regression copies (`Flowtract.V03` …) and compiler-generated lemmas are excluded. -/
def isCatalogTheorem (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  let frozen := [`Flowtract.V03, `Flowtract.V04, `Flowtract.V05].any (·.isPrefixOf n)
  let last := match n with
    | .str _ s => s
    | _ => ""
  let generated := last.startsWith "eq_" || last.startsWith "_" || last.startsWith "match_" ||
    last.startsWith "proof_" || ["inj", "injEq", "sizeOf_spec", "eq_def", "ext", "ext_iff"].contains last
  (match ci with | .thmInfo _ => true | _ => false) && inScope n && !frozen && !n.isInternal &&
    !generated && (env.getModuleIdxFor? n).isSome

def catalog : CoreM (List Name) := do
  let env ← getEnv
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if isCatalogTheorem env n ci then out := out.push n
  return (out.qsort (fun a b => a.toString < b.toString)).toList

def render (f : Fingerprint) : String :=
  s!"{f.id}\t{f.statement}\t{f.deps}\t" ++ ",".intercalate (f.axioms.map toString)

end FlowtractTools
