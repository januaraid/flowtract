import Lean
import Generator.Read
import Flowtract.SemanticsDigest

/-!
# Verifier.Closure — reading what a declaration depends on, and its digest

The part of `Verifier.Digest` that the model generator uses too: the identification of a contract
(`Generator.Contracts`) is the digest of its closure, computed as every other identification. What is
read and what is trusted: `Verifier.Digest`. Also here: which modules belong to the Lean distribution.
-/

open Lean Meta
open Flowtract Flowtract.Catalog

namespace Verifier.Kernel

/-- The module a constant comes from. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- The roots among those of `modules` that the current search path finds in the library directory `libDir` of the toolchain. -/
def distRootsAmong (modules : Array Name) (libDir : System.FilePath) : IO (List Name) := do
  let sp ← searchPathRef.get
  let lib ← IO.FS.realPath libDir
  let roots := (modules.map (·.getRoot)).toList.eraseDups
  let mut dist := []
  for r in roots do
    if let some d ← sp.findRootWithExt "olean" r then
      if (← IO.FS.realPath d) == lib then dist := r :: dist
  return dist

/-- The roots of the module names of `env` that the current search path finds in the
library directory `libDir` of the toolchain. -/
def distRootsOf (env : Environment) (libDir : System.FilePath) : IO (List Name) := distRootsAmong env.header.moduleNames libDir

/-- A field or the constructor of `Lean.ImportState`, which Lean keeps private. (Another version of Lean without it: this does not compile.) -/
elab:max "importState% " f:ident : term => return .const (mkPrivateNameCore `Lean.Environment (`Lean.ImportState ++ f.getId)) []

/-- **`Lean.importModules` with the modules of the Lean distribution first**, the order in each part as before (no module of
the distribution imports another one). Two modules may hold the same theorem, for example the equations of a definition, which
Lean makes on demand, and `moduleOf` then names the first of them. Every program that says which declarations are the
distribution's has to read the modules in this order, the one that reads the distribution on its own first (`loadOwn`) among
them: otherwise two of them could count the same theorem differently, and the identifications they compute would differ. -/
def importDistFirst (modules : Array Name) (libDir : System.FilePath) : IO Environment := do
  let imports : Array Import := modules.map fun m => { module := m }
  let (_, s) ← withImporting <| ImportStateM.run (importModulesCore imports)
  let names := importState% moduleNames s
  let dist ← distRootsAmong names libDir
  let isDist (m : Name) : Bool := dist.contains m.getRoot
  let s := importState% mk (importState% moduleNameMap s) (names.filter isDist ++ names.filter (!isDist ·))
  withImporting <| finalizeImport s imports {} (leakEnv := false) (loadExts := false)

end Verifier.Kernel

namespace Verifier.Digest

/-- The bound of the traversals (`Reach.reach`); far above the number of declarations. -/
def limit : Nat := 10000000

/-! ### The bytes of a closure, written once

`Closure.serialize` defines them as a list. The program writes them into one array of bytes, **proved equal**
(`serialize_eq`). -/

def pushNat (acc : ByteArray) (n : Nat) : ByteArray :=
  if n < 255 then acc.push (UInt8.ofNat n) else pushNat (acc.push 255) (n - 255)
termination_by n
decreasing_by omega

def pushString (acc : ByteArray) (s : String) : ByteArray := pushNat acc s.toByteArray.size ++ s.toByteArray

def pushList {α : Type} (push : ByteArray → α → ByteArray) (acc : ByteArray) (xs : List α) : ByteArray :=
  xs.foldl push (pushNat acc xs.length)

def pushEntry (acc : ByteArray) (e : Digest × List Digest) : ByteArray := pushList pushString (pushString acc e.1) e.2

def serialize (c : SemanticsDigest.Closure) : ByteArray := pushList pushEntry (pushList pushString .empty c.roots) c.entries

/-- `push` appends what `enc` gives. -/
def Writes {α : Type} (push : ByteArray → α → ByteArray) (enc : α → List UInt8) : Prop :=
  ∀ acc x, (push acc x).data.toList = acc.data.toList ++ enc x

theorem pushNat_writes : Writes pushNat SemanticsDigest.encNat := by
  intro acc n
  induction n using Nat.strongRecOn generalizing acc with
  | _ n ih =>
    rw [pushNat, SemanticsDigest.encNat]
    by_cases h : n < 255
    · simp [h, ByteArray.push]
    · simp only [h, ite_false]
      rw [ih (n - 255) (by omega)]
      simp [ByteArray.push]

theorem pushString_writes : Writes pushString SemanticsDigest.encString := by
  intro acc s
  simp only [pushString, SemanticsDigest.encString, SemanticsDigest.encBytes, ByteArray.data_append, Array.toList_append]
  rw [pushNat_writes, List.append_assoc, Array.length_toList]
  rfl

theorem pushList_writes {α : Type} {push : ByteArray → α → ByteArray} {enc : α → List UInt8} (h : Writes push enc) :
    Writes (pushList push) (SemanticsDigest.encList enc) := by
  have fold : ∀ (xs : List α) (acc : ByteArray), (xs.foldl push acc).data.toList = acc.data.toList ++ xs.flatMap enc := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; rw [List.foldl_cons, ih, h]; simp
  intro acc xs
  rw [pushList, fold, pushNat_writes]
  simp [SemanticsDigest.encList]

theorem pushEntry_writes : Writes pushEntry SemanticsDigest.encEntry := by
  intro acc e
  rw [pushEntry, pushList_writes pushString_writes, pushString_writes]
  simp [SemanticsDigest.encEntry]

/-- The bytes written are those of the definition. -/
theorem serialize_eq (c : SemanticsDigest.Closure) : serialize c = c.serialize := by
  apply ByteArray.ext
  apply Array.toList_inj.1
  rw [serialize, pushList_writes pushEntry_writes, pushList_writes pushString_writes]
  simp [SemanticsDigest.Closure.serialize]

/-- SHA-256 of the serialized closure. -/
def hash (c : SemanticsDigest.Closure) : Digest :=
  "sha256:" ++ Generator.Sha256.hex (serialize c)

/-- The hash is that of the bytes the specification defines. -/
theorem hash_same : hash = fun c => "sha256:" ++ Generator.Sha256.hex c.serialize := by
  funext c
  rw [hash, serialize_eq]

/-- The declarations the roots reach, each read once. A root or a referred name that is
not in the environment is left out (the closure then has no digest). -/
partial def gather (t : Generator.Target) (own : Name → Bool) (work : List Name)
    (seen : NameSet) (acc : Array Decl) : Generator.ConvM (NameSet × Array Decl) := do
  match work with
  | [] => return (seen, acc)
  | n :: rest =>
    if seen.contains n then gather t own rest seen acc
    else
      let seen := seen.insert n
      let some ci := t.env.find? n | gather t own rest seen acc
      let external := !own n
      let some d ← Generator.readDecl t ci external | gather t own rest seen acc
      if external then gather t own rest seen (acc.push d)
      else
        let names := (← get).names
        let next := d.entry.refs.filterMap fun r => names[r]?
        gather t own (next ++ rest) seen (acc.push d)

/-- What was read from an environment: the names looked at, with everything they reach, and the declarations. -/
structure Gathered where
  seen : NameSet := {}
  decls : Array Decl := #[]

/-- As an extraction. Its declarations do not say on which axioms they depend: the verifier asks that of the re-checked
environment (`Kernel.axiomsOf`). -/
def Gathered.extraction (g : Gathered) : Extraction := { modules := [], decls := g.decls.toList, index := [], problems := [] }

/-- The declarations the roots reach, added to those of `before`, which were read from **the same environment**: `before` holds
everything its names reach, so nothing of it is read a second time. -/
def extended (env : Environment) (own : Name → Bool) (source : Generator.Source) (before : Gathered) (roots : List Name) : IO Gathered := do
  let t : Generator.Target :=
    { env, modules := {}, source, origin := s!"Lean {Lean.versionString}", axioms := false }
  let act : MetaM (NameSet × Array Decl) := (gather t own roots before.seen before.decls).run' {}
  let ((seen, decls), _) ← act.run'.toIO
    { fileName := "<verify>", fileMap := default, maxHeartbeats := 0 } { env }
  return { seen, decls }

/-- The partial extraction for the roots. -/
def extraction (env : Environment) (own : Name → Bool) (source : Generator.Source) (roots : List Name) : IO Extraction :=
  (·.extraction) <$> extended env own source {} roots

/-! ### Many digests of one extraction

`SemanticsDigest.closure` builds its tables of the whole extraction at every call. The program builds them once
(`Tables.of`), **proved equal** (`Tables.digest_eq`). -/

structure Tables where
  names : Std.HashMap String Decl
  deps : Digest → Option (List Digest)

def Tables.of (x : Extraction) : Tables := { names := nameTable x, deps := (projectOf x).deps }

def Tables.closure (t : Tables) (names : List String) : Option SemanticsDigest.Closure :=
  (names.mapM fun n => (t.names[n]?).map (·.digest)).bind fun ds => (Reach.reach t.deps limit ds []).map fun r => ⟨ds, r⟩

/-- The digest of the closure of the named declarations. -/
def Tables.digest (t : Tables) (names : List String) : Option Digest := (t.closure names).map hash

theorem Tables.digest_eq (x : Extraction) (names : List String) :
    (Tables.of x).digest names = SemanticsDigest.closureDigest hash limit x names := by
  simp only [Tables.digest, Tables.closure, Tables.of, nameTable_get]
  rfl

/-- What the program computes is the digest of the specification with SHA-256 of the serialized closure as the hash. For the
roots of the semantics it is the digest `SemanticsDigest.digest_sensitive_sha` speaks about (`SemanticsDigest.digest_eq_closureDigest`). -/
theorem Tables.digest_same (x : Extraction) (names : List String) :
    (Tables.of x).digest names =
      SemanticsDigest.closureDigest (fun c => "sha256:" ++ Generator.Sha256.hex c.serialize) limit x names := by
  rw [Tables.digest_eq, hash_same]

/-- The digest of the closure of the named declarations. -/
def closureDigest (x : Extraction) (names : List Name) : Option Digest :=
  (Tables.of x).digest (names.map (·.toString))

end Verifier.Digest
