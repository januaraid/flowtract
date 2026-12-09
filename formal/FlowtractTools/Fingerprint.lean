import Lean
import FlowtractTools.Sha256

/-!
# FlowtractTools.Fingerprint — fingerprints of proven properties (F0, CP-01, F0-RV-04)

## Digest
All digests are SHA-256 (`FlowtractTools.Sha256`) over a canonical serialization.

## Canonical serialization `flowtract-ser-1`
A prefix-free (hence injective) encoding of kernel terms:
* names: `a` (anonymous) | `s` name `len:` utf8 | `n` name `k;`;
* universe levels: `0` | `S` l | `M` l l | `I` l l | `P` name | `?` (metavariable; never in
  kernel-checked declarations);
* expressions: `B i;` bound variable | `T` level | `C` name `k;` levels (constant with its
  universe instances) | `A` f a | `L` bi type body | `F` bi type body | `E` type value body |
  `K n;` nat literal | `Z len:` string literal | `J` structName `i;` e (projection);
  metadata is dropped (the kernel ignores it); binder **names** are dropped (alpha-equivalence),
  binder **info** is kept; free/meta variables are tagged `?F`/`?M` (never in declarations);
* constants: `D` name kind level-params type, then per kind: definitions add value and safety,
  opaque adds value, inductives add parameters, indices, mutual block, constructors, nesting
  and flags, constructors add their inductive, index, parameters and fields, recursors add
  their block, counts, `k` and rules (constructor, fields, right-hand side).
Lengths and counts are written before variable-length parts, so no two different terms share
an encoding.

## Scope and external dependencies
A constant is **in scope** if its name is under `Flowtract` or it is declared in a module
under `Flowtract` (this also covers `_private` names and instances declared outside the
namespace). For in-scope constants the dependency closure is followed through types and
definition bodies (theorem bodies are irrelevant to meaning), including the constructors of
inductive types. A constant **outside scope** (Lean core) is recorded with the digest of its
own declaration (type and body) but is not followed: its transitive content is fixed by the
toolchain identity (Lean version and git hash) and by `lake-manifest.json`, both of which are
recorded in the baseline header and must match on every check (§2.3 of the completion plan:
changing them requires regenerating and approving the baseline).

## Fingerprints of a theorem
* **statement**: digest of level parameters and type;
* **dependencies**: digest of the sorted list `name scope entryDigest` over the closure;
* **axioms**: sorted axioms of the proof (`collectAxioms`).

A renaming `r : Name → Name` may be applied to all constant names during serialization; it is
used to compare a frozen copy (`Flowtract.V06.x`) with the baseline entry of `Flowtract.x`.
-/

namespace FlowtractTools

open Lean

def sha (s : String) : String := Sha256.ofString s

def serStr (s : String) : String := s!"{s.utf8ByteSize}:{s}"

def serName : Name → String
  | .anonymous => "a"
  | .str p s => "s" ++ serName p ++ serStr s
  | .num p k => "n" ++ serName p ++ s!"{k};"

def serLevel : Level → String
  | .zero => "0"
  | .succ l => "S" ++ serLevel l
  | .max a b => "M" ++ serLevel a ++ serLevel b
  | .imax a b => "I" ++ serLevel a ++ serLevel b
  | .param n => "P" ++ serName n
  | .mvar _ => "?"

def serBI : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

abbrev SerM := StateM String

@[inline] def emit (s : String) : SerM Unit := modify (· ++ s)

partial def serExprM (r : Name → Name) : Expr → SerM Unit
  | .bvar i => emit s!"B{i};"
  | .fvar _ => emit "?F"
  | .mvar _ => emit "?M"
  | .sort l => emit ("T" ++ serLevel l)
  | .const n ls => emit ("C" ++ serName (r n) ++ s!"{ls.length};" ++ String.join (ls.map serLevel))
  | .app f a => do emit "A"; serExprM r f; serExprM r a
  | .lam _ t b bi => do emit ("L" ++ serBI bi); serExprM r t; serExprM r b
  | .forallE _ t b bi => do emit ("F" ++ serBI bi); serExprM r t; serExprM r b
  | .letE _ t v b _ => do emit "E"; serExprM r t; serExprM r v; serExprM r b
  | .lit (.natVal n) => emit s!"K{n};"
  | .lit (.strVal s) => emit ("Z" ++ serStr s)
  | .mdata _ e => serExprM r e
  | .proj s i e => do emit ("J" ++ serName (r s) ++ s!"{i};"); serExprM r e

def serExpr (r : Name → Name) (e : Expr) : String := ((serExprM r e).run "").2

def serNames (r : Name → Name) (ns : List Name) : String :=
  s!"{ns.length};" ++ String.join (ns.map (serName ∘ r))

def serBool (b : Bool) : String := if b then "t" else "f"

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def serSafety : DefinitionSafety → String
  | .safe => "s" | .unsafe => "u" | .partial => "p"

/-- Canonical serialization of a declaration (`flowtract-ser-1`). -/
def serConst (r : Name → Name) (n : Name) (ci : ConstantInfo) : String :=
  let head := "D" ++ serName (r n) ++ serStr (kindOf ci) ++
    s!"{ci.levelParams.length};" ++ String.join (ci.levelParams.map serName) ++ serExpr r ci.type
  head ++ match ci with
  | .defnInfo d => serExpr r d.value ++ serSafety d.safety
  | .opaqueInfo d => serExpr r d.value ++ serBool d.isUnsafe
  | .thmInfo _ => ""
  | .axiomInfo d => serBool d.isUnsafe
  | .quotInfo d => serStr (match d.kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind")
  | .inductInfo d => s!"{d.numParams};{d.numIndices};" ++ serNames r d.all ++ serNames r d.ctors ++
      s!"{d.numNested};" ++ serBool d.isRec ++ serBool d.isUnsafe ++ serBool d.isReflexive
  | .ctorInfo d => serName (r d.induct) ++ s!"{d.cidx};{d.numParams};{d.numFields};" ++
      serBool d.isUnsafe
  | .recInfo d => serNames r d.all ++ s!"{d.numParams};{d.numIndices};{d.numMotives};{d.numMinors};" ++
      serBool d.k ++ serBool d.isUnsafe ++ s!"{d.rules.length};" ++
      String.join (d.rules.map (fun rl => serName (r rl.ctor) ++ s!"{rl.nfields};" ++ serExpr r rl.rhs))

/-- Content that defines the meaning of a constant for the purpose of statements. -/
def contentOf (ci : ConstantInfo) : List Expr :=
  match ci with
  | .defnInfo d => [d.type, d.value]
  | .opaqueInfo d => [d.type, d.value]
  | _ => [ci.type]

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  env.header.moduleNames[i.toNat]?

def inScope (env : Environment) (n : Name) : Bool :=
  (`Flowtract).isPrefixOf n ||
    match moduleOf env n with
    | some m => (`Flowtract).isPrefixOf m
    | none => false

/-- Transitive dependency closure (in-scope constants are followed, others recorded). -/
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
      if inScope env n then
        if let some ci := env.find? n then
          let extra : List Name := match ci with
            | .inductInfo d => d.ctors
            | .ctorInfo d => [d.induct]
            | _ => []
          for e in contentOf ci do
            todo := e.getUsedConstants.toList ++ todo
          todo := extra ++ todo
  return seen

/-- Fingerprinting context: a renaming and a cache of declaration digests. -/
structure FpState where
  entries : Std.HashMap Name String := {}

abbrev FpM := StateRefT FpState CoreM

def entryDigest (r : Name → Name) (n : Name) : FpM String := do
  if let some d := (← get).entries.get? n then return d
  let env ← getEnv
  let d := match env.find? n with
    | some ci => sha (serConst r n ci)
    | none => sha ("missing" ++ serName (r n))
  modify fun s => { s with entries := s.entries.insert n d }
  return d

def depsDigest (r : Name → Name) (closure : NameSet) : FpM String := do
  let env ← getEnv
  let mut lines : Array String := #[]
  for d in closure.toList do
    let tag := if inScope env d then "I" else "X"
    lines := lines.push (serName (r d) ++ tag ++ (← entryDigest r d))
  return sha (String.join (lines.qsort (· < ·)).toList)

def statementDigest (r : Name → Name) (ci : ConstantInfo) : String :=
  sha (s!"{ci.levelParams.length};" ++ String.join (ci.levelParams.map serName) ++ serExpr r ci.type)

structure Fingerprint where
  id : Name
  statement : String
  deps : String
  axioms : List Name

def axiomsOf (n : Name) : CoreM (List Name) := do
  let axs ← collectAxioms n
  return (axs.qsort (fun a b => a.toString < b.toString)).toList

def fingerprintR (r : Name → Name) (n : Name) : FpM Fingerprint := do
  let env ← getEnv
  let some ci := env.find? n | throwError s!"unknown constant {n}"
  let deps ← depsDigest r (depClosure env [ci.type])
  return { id := r n, statement := statementDigest r ci, deps, axioms := ← axiomsOf n }

def fingerprint (n : Name) : FpM Fingerprint := fingerprintR id n

/-- Fingerprint of a reference definition (its own declaration and everything it depends
on, transitively); used to detect stale implementation evidence (CP-05, F0-RV-07). -/
def refFingerprintR (r : Name → Name) (n : Name) : FpM String := do
  let env ← getEnv
  let some ci := env.find? n | throwError s!"unknown constant {n}"
  depsDigest r ((depClosure env (contentOf ci)).insert n)

def refFingerprint (n : Name) : FpM String := refFingerprintR id n

/-- Catalog of proven properties: user-level theorems of the specification. Frozen
regression copies (`Flowtract.Vxx`) and compiler-generated lemmas are excluded. -/
def isFrozen (n : Name) : Bool :=
  match n.components with
  | `Flowtract :: (.str .anonymous s) :: _ => s.length ≥ 2 && s.startsWith "V" && (s.drop 1).all Char.isDigit
  | _ => false

def isCatalogTheorem (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  let last := match n with
    | .str _ s => s
    | _ => ""
  let generated := last.startsWith "eq_" || last.startsWith "_" || last.startsWith "match_" ||
    last.startsWith "proof_" || ["inj", "injEq", "sizeOf_spec", "eq_def", "ext", "ext_iff"].contains last
  (match ci with | .thmInfo _ => true | _ => false) && inScope env n && !isFrozen n &&
    !n.isInternal && !generated && (env.getModuleIdxFor? n).isSome

def catalog : CoreM (List Name) := do
  let env ← getEnv
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if isCatalogTheorem env n ci then out := out.push n
  return (out.qsort (fun a b => a.toString < b.toString)).toList

def render (f : Fingerprint) : String :=
  s!"{f.id}\t{f.statement}\t{f.deps}\t" ++ ",".intercalate (f.axioms.map toString)

/-- Toolchain identity recorded in baseline headers (§2.3). -/
def toolchainId : String := s!"lean {Lean.versionString} {Lean.githash}"

/-- Digest of a text file with line endings normalized to LF (`.gitattributes` enforces LF;
the normalization keeps digests platform-independent). Equals `tr -d '\r' < f | sha256sum`. -/
def textDigest (path : System.FilePath) : IO String := do
  let s ← IO.FS.readFile path
  return sha (s.replace "\r\n" "\n")

def fileDigest (path : System.FilePath) : IO String := textDigest path

def headerLine (manifestDigest : String) : String :=
  s!"# flowtract property baseline; format 2; hash sha256; serialization flowtract-ser-1; " ++
    s!"{toolchainId}; manifest {manifestDigest}; columns: id statement dependencies axioms"

end FlowtractTools
