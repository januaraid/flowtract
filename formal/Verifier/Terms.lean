import Lean
import Flowtract.Adapter.Json
import Generator.Sha256

/-!
# Verifier.Terms — declarations as bytes, for identifications by content

One text per declaration: its kind, its name, its type and its body, every different subterm once. Two identifications are made of it:
that of the proofs (`Verifier.SavedResults.proofsDigest`) and that of the rules by which the verifier accepts
(`Verifier.Acceptance`). Unlike the reading of the requirement catalog (`Generator.readDecl`) it takes any term as it is, the body
of a theorem and of code the kernel does not unfold included. Program code and a trust boundary, like SHA-256.
-/

open Lean
open Flowtract

namespace Verifier.Terms

def sha (s : String) : String := Generator.Sha256.hex s.toUTF8

/-- The state of the serialization: the nodes written so far, each once. -/
structure Ser where
  out : String := ""
  next : Nat := 0
  nodes : Std.HashMap String Nat := {}
  exprs : Std.HashMap Expr Nat := {}

abbrev SerM := StateM Ser

/-- The number of the node with this text; a new text is written as a new line. -/
def node (text : String) : SerM Nat := do
  let s ← get
  match s.nodes[text]? with
  | some i => return i
  | none =>
    set { s with out := s.out ++ text ++ "\n", next := s.next + 1, nodes := s.nodes.insert text s.next }
    return s.next

/-- A name as a text in which its parts cannot run together. -/
def nameText : Name → String
  | .anonymous => "_"
  | .str p s => nameText p ++ ".s" ++ toString s.utf8ByteSize ++ ":" ++ Adapter.Json.quote s
  | .num p n => nameText p ++ ".n" ++ toString n

def levelText : Level → String
  | .zero => "0"
  | .succ u => "(s " ++ levelText u ++ ")"
  | .max u v => "(m " ++ levelText u ++ " " ++ levelText v ++ ")"
  | .imax u v => "(i " ++ levelText u ++ " " ++ levelText v ++ ")"
  | .param n => "(p " ++ nameText n ++ ")"
  | .mvar m => "(? " ++ nameText m.name ++ ")"

def binderText : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

/-- Writes a term: one line per different subterm, its parts by their numbers. Left out:
the names of bound variables and annotations (`mdata`), which do not change a term. -/
partial def expr (e : Expr) : SerM Nat := do
  if let some i := (← get).exprs[e]? then return i
  let i ← match e with
    | .bvar n => node s!"b {n}"
    | .fvar x => node ("f " ++ nameText x.name)
    | .mvar x => node ("v " ++ nameText x.name)
    | .sort u => node ("s " ++ levelText u)
    | .const n us => node ("c " ++ nameText n ++ " " ++ " ".intercalate (us.map levelText))
    | .app f a => do node s!"a {← expr f} {← expr a}"
    | .lam _ t b i => do node s!"l {binderText i} {← expr t} {← expr b}"
    | .forallE _ t b i => do node s!"p {binderText i} {← expr t} {← expr b}"
    | .letE _ t v b _ => do node s!"e {← expr t} {← expr v} {← expr b}"
    | .lit (.natVal n) => node s!"n {n}"
    | .lit (.strVal t) => node ("t " ++ Adapter.Json.quote t)
    | .mdata _ e => expr e
    | .proj s i e => do node s!"j {nameText s} {i} {← expr e}"
  modify fun s => { s with exprs := s.exprs.insert e i }
  return i

def kindText : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def declaration (n : Name) (ci : ConstantInfo) : SerM Unit := do
  let t ← expr ci.type
  let v ← match ci.value? (allowOpaque := true) with
    | some v => do pure (toString (← expr v))
    | none => pure "-"
  let ctors := match ci with
    | .inductInfo v => v.ctors
    | _ => []
  let _ ← node ("D " ++ kindText ci ++ " " ++ nameText n ++ " [" ++
    " ".intercalate (ci.levelParams.map nameText) ++ "] " ++ toString t ++ " " ++ v ++ " [" ++
    " ".intercalate (ctors.map nameText) ++ "]" ++ (if ci.isUnsafe then " unsafe" else ""))

/-- The hash of the declarations `decls`, ordered by their names, each written by `write`, below the texts `heads` that say from where
they were reached; and of the version of Lean, which identifies what of the distribution they refer to. -/
def digest (heads : List String) (decls : Array (Name × ConstantInfo)) (write : Name → ConstantInfo → SerM Unit) : String :=
  let sorted := (decls.map fun x => (nameText x.1, x.1, x.2)).qsort fun a b => a.1 < b.1
  let (_, s) := (do for (_, n, ci) in sorted do write n ci : SerM Unit).run {}
  "sha256:" ++ sha ("Lean " ++ Lean.versionString ++ "\n" ++ "\n".intercalate heads ++ "\n" ++ s.out)

end Verifier.Terms
