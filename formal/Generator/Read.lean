import Lean
import Generator.Budget
import Lake
import Flowtract.Extract
import Generator.Sha256
import Generator.Describe
import Flowtract.Describe.Check

/-!
# Reading a Lean environment

Gives, for every declaration of the modules the catalog is about, the `Decl` of
`Flowtract.Extract`: the elaborated type and body as `Tm`, kind, documentation comment,
source text, content identity. Every converted expression is rebuilt from its `Tm` and
compared with the original (`roundTrip`); a declaration that fails is reported and gets
no structure.
-/

open Lean Meta
open Flowtract.Catalog

namespace Generator

structure St where
  /-- The Lean name each text stands for; needed to rebuild expressions. -/
  names : Std.HashMap String Name := {}
  /-- The text of a name, where it is the only name with this text so far. -/
  texts : Std.HashMap Name String := {}
  problems : Array Problem := #[]
  /-- The axioms each constant depends on, as far as computed. -/
  axioms : Std.HashMap Name NameSet := {}
  /-- Closed subterms already converted. Their `Tm` does not depend on where they stand; equality of
  the key includes the names of binders. -/
  closed : Std.HashMap ExprStructEq Tm := {}

abbrev ConvM := StateRefT St MetaM

def problem (kind subject detail : String) : ConvM Unit :=
  modify fun s => { s with problems := s.problems.push ⟨kind, subject, detail⟩ }

/-- The text of a name. Two different names with the same text are reported. -/
def nameStr (n : Name) : ConvM String := do
  if let some s := (← get).texts[n]? then return s
  let s := n.toString (escape := true)
  match (← get).names[s]? with
  | some m => if m != n then problem "name-clash" s "two different Lean names have this text"
  | none => modify fun st => { st with names := st.names.insert s n, texts := st.texts.insert n s }
  return s

partial def lvl : Level → ConvM Lvl
  | .zero => pure .zero
  | .succ l => return .succ (← lvl l)
  | .max a b => return .max (← lvl a) (← lvl b)
  | .imax a b => return .imax (← lvl a) (← lvl b)
  | .param n => return .param (← nameStr n)
  | .mvar id => pure (.other s!"?{id.name}")

def bk : BinderInfo → BinderKind
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

def mdataText (d : MData) : String := toString (format d)

mutual
/-- The `Tm` of an expression. Binders are entered, so that the type of a domain can be
asked for; a bound variable is its distance to its binder. -/
partial def conv (stack : Array (FVarId × String)) (e : Expr) : ConvM Tm := do
  let compound := match e with
    | .app .. | .lam .. | .forallE .. | .letE .. => true
    | _ => false
  if compound && !e.hasFVar && !e.hasLooseBVars then
    if let some t := (← get).closed[ExprStructEq.mk e]? then return t
    let t ← convStep stack e
    modify fun s => { s with closed := s.closed.insert ⟨e⟩ t }
    return t
  convStep stack e

partial def convStep (stack : Array (FVarId × String)) (e : Expr) : ConvM Tm := do
  match e with
  | .bvar i => pure (.other s!"loose bound variable {i}")
  | .fvar id =>
    match stack.findIdx? (·.1 == id) with
    | some i => pure (.var (stack.size - 1 - i) stack[i]!.2)
    | none => pure (.other "free variable")
  | .mvar id => pure (.other s!"metavariable {id.name}")
  | .sort l => return .sort (← lvl l)
  | .const n ls => return .const (← nameStr n) (← ls.mapM lvl)
  | .app f a => return .app (← conv stack f) (← conv stack a)
  | .lit (.natVal n) => pure (.lit (.nat n))
  | .lit (.strVal s) => pure (.lit (.str s))
  | .mdata d b => return .mdata (mdataText d) (← conv stack b)
  | .proj s i b => return .proj (← nameStr s) i (← conv stack b)
  | .lam n ty b bi => do
    let ty' ← conv stack ty
    let x ← nameStr n
    withLocalDecl n bi ty fun fv => do
      return .lam x (bk bi) ty' (← conv (stack.push (fv.fvarId!, x)) (b.instantiate1 fv))
  | .forallE n ty b bi => do
    let ty' ← conv stack ty
    let x ← nameStr n
    -- the one question of this module that evaluates a term of the project: with a bound
    let p ← match ← (bounded? (isProp ty) : MetaM (Option Bool)) with
      | some p => pure p
      | none => do
      problem "typing" x "whether the domain of this binder is a proposition could not be determined"
      pure false
    withLocalDecl n bi ty fun fv => do
      return .all x (bk bi) p ty' (← conv (stack.push (fv.fvarId!, x)) (b.instantiate1 fv))
  | .letE n ty v b nd => do
    let ty' ← conv stack ty
    let v' ← conv stack v
    let x ← nameStr n
    withLetDecl n ty v fun fv => do
      return .bind x ty' v' (← conv (stack.push (fv.fvarId!, x)) (b.instantiate1 fv)) nd
end

/-! ## Axioms

The axioms a constant depends on, following the same constants as Lean's
`#print axioms` (`Lean.collectAxioms`): type and body, and for an inductive type its
constructors. Every constant is visited once for the whole catalog. -/

partial def axiomsOf (env : Environment) (n : Name) : ConvM NameSet := do
  if let some s := (← get).axioms[n]? then return s
  modify fun st => { st with axioms := st.axioms.insert n {} }
  let ofExpr (e : Expr) (acc : NameSet) : ConvM NameSet :=
    e.getUsedConstants.foldlM (fun a c => return a.union (← axiomsOf env c)) acc
  let s ← match env.find? n with
    | some (.axiomInfo v) => ofExpr v.type (NameSet.empty.insert n)
    | some (.defnInfo v) => do ofExpr v.value (← ofExpr v.type {})
    | some (.thmInfo v) => do ofExpr v.value (← ofExpr v.type {})
    | some (.opaqueInfo v) => do ofExpr v.value (← ofExpr v.type {})
    | some (.quotInfo _) => pure {}
    | some (.ctorInfo v) => ofExpr v.type {}
    | some (.recInfo v) => ofExpr v.type {}
    | some (.inductInfo v) => do
      v.ctors.foldlM (fun a c => return a.union (← axiomsOf env c)) (← ofExpr v.type {})
    | none => pure {}
  modify fun st => { st with axioms := st.axioms.insert n s }
  return s

/-! ## Rebuilding the expression -/

def unbk : BinderKind → BinderInfo
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

partial def unlvl (names : Std.HashMap String Name) : Lvl → Option Level
  | .zero => some .zero
  | .succ l => do return .succ (← unlvl names l)
  | .max a b => do return .max (← unlvl names a) (← unlvl names b)
  | .imax a b => do return .imax (← unlvl names a) (← unlvl names b)
  | .param n => do return .param (← names[n]?)
  | .other _ => none

def annotation (text : String) : MData := KVMap.empty.insert `text (.ofString text)

partial def back (names : Std.HashMap String Name) : Tm → Option Expr
  | .var i _ => some (.bvar i)
  | .const n ls => do return .const (← names[n]?) (← ls.mapM (unlvl names))
  | .lit (.nat n) => some (.lit (.natVal n))
  | .lit (.str s) => some (.lit (.strVal s))
  | .sort l => do return .sort (← unlvl names l)
  | .app f a => do return .app (← back names f) (← back names a)
  | .lam x k ty b => do return .lam (← names[x]?) (← back names ty) (← back names b) (unbk k)
  | .all x k _ ty b => do
    return .forallE (← names[x]?) (← back names ty) (← back names b) (unbk k)
  | .bind x ty v b nd => do
    return .letE (← names[x]?) (← back names ty) (← back names v) (← back names b) nd
  | .proj s i e => do return .proj (← names[s]?) i (← back names e)
  | .mdata t e => do return .mdata (annotation t) (← back names e)
  | .other _ => none

/-- The original with the content of every annotation replaced by its text — the text
the `Tm` carries. Nothing else is changed. -/
partial def annotationsAsText (e : Expr) : Expr :=
  e.replace fun
    | .mdata d b => some (.mdata (annotation (mdataText d)) (annotationsAsText b))
    | _ => none

/-- Convert, rebuild, compare. `none`: the `Tm` does not give back the expression. -/
def convChecked (subject what : String) (e : Expr) : ConvM (Option Tm) := do
  let t ← try conv #[] e catch ex => do
    problem "conversion" subject s!"{what}: {← ex.toMessageData.toString}"
    return none
  match back (← get).names t with
  | some e' =>
    if e'.equal (annotationsAsText e) then return some t
    problem "round-trip" subject s!"{what}: the expression rebuilt from the extracted term differs from the original"
    return none
  | none =>
    problem "round-trip" subject s!"{what}: the extracted term contains a construct that cannot be rebuilt"
    return none

/-! ## Content identity -/

def tokBytes (acc : ByteArray) : Tok → ByteArray
  | .sym s => (acc.push 1).append s.toUTF8 |>.push 0
  | .str s => ((acc.push 2).append (toString s.utf8ByteSize).toUTF8 |>.push 58).append s.toUTF8
  | .nat n => (acc.push 3).append (toString n).toUTF8 |>.push 0

/-! The bytes of the complete form, written without the list of its words, **proved equal** (`pushTm_eq`, `digestOf_eq`). -/

def pushLvl (acc : ByteArray) : Lvl → ByteArray
  | .zero => tokBytes acc (.sym "zero")
  | .succ l => pushLvl (tokBytes acc (.sym "succ")) l
  | .max a b => pushLvl (pushLvl (tokBytes acc (.sym "max")) a) b
  | .imax a b => pushLvl (pushLvl (tokBytes acc (.sym "imax")) a) b
  | .param n => tokBytes (tokBytes acc (.sym "param")) (.str n)
  | .other t => tokBytes (tokBytes acc (.sym "level")) (.str t)

def pushLvls (acc : ByteArray) : List Lvl → ByteArray
  | [] => tokBytes acc (.sym "nil")
  | l :: r => pushLvls (pushLvl (tokBytes acc (.sym "cons")) l) r

def pushTm (acc : ByteArray) : Tm → ByteArray
  | .var i n => tokBytes (tokBytes (tokBytes acc (.sym "var")) (.nat i)) (.str n)
  | .const n ls => pushLvls (tokBytes (tokBytes acc (.sym "const")) (.str n)) ls
  | .lit l => l.tokens.foldl tokBytes (tokBytes acc (.sym "lit"))
  | .sort l => pushLvl (tokBytes acc (.sym "sort")) l
  | .app f a => pushTm (pushTm (tokBytes acc (.sym "app")) f) a
  | .lam x k ty b => pushTm (pushTm (tokBytes (tokBytes (tokBytes acc (.sym "fun")) (.str x)) k.tok) ty) b
  | .all x k p ty b =>
    pushTm (pushTm (tokBytes (tokBytes (tokBytes (tokBytes acc (.sym "forall")) (.str x)) k.tok) (boolTok p)) ty) b
  | .bind x ty v b nd =>
    pushTm (pushTm (pushTm (tokBytes (tokBytes (tokBytes acc (.sym "let")) (.str x)) (boolTok nd)) ty) v) b
  | .proj s i e => pushTm (tokBytes (tokBytes (tokBytes acc (.sym "proj")) (.str s)) (.nat i)) e
  | .mdata t e => pushTm (tokBytes (tokBytes acc (.sym "annotation")) (.str t)) e
  | .other t => tokBytes (tokBytes acc (.sym "other")) (.str t)

theorem pushLvl_eq (l : Lvl) : ∀ acc, pushLvl acc l = l.tokens.foldl tokBytes acc := by
  induction l <;> intro acc <;> simp_all [pushLvl, Lvl.tokens, List.foldl_append]

theorem pushLvls_eq (ls : List Lvl) : ∀ acc, pushLvls acc ls = (lvlsTokens ls).foldl tokBytes acc := by
  induction ls <;> intro acc <;> simp_all [pushLvls, lvlsTokens, List.foldl_append, pushLvl_eq]

theorem pushTm_eq (t : Tm) : ∀ acc, pushTm acc t = t.tokens.foldl tokBytes acc := by
  induction t <;> intro acc <;> simp_all [pushTm, Tm.tokens, List.foldl_append, pushLvl_eq, pushLvls_eq]

def kindWord : DeclKind → String
  | .thm => "theorem" | .defn => "definition" | .ind => "inductive" | .struct => "structure"
  | .ctor => "constructor" | .ax => "axiom" | .opaque => "opaque" | .recursor => "recursor"
  | .quot => "quotient"

/-- Content identity: name, kind, type, body, members — and for a declaration outside
the catalog, the identity of the library it comes from. Not source text, not
documentation. -/
def digestOf (e : Entry) (origin : Option String) : String :=
  let toks : List Tok :=
    [.sym "declaration", .str e.name, .sym (kindWord e.kind)] ++ e.type.tokens ++
    (match e.value with
      | some v => .sym "body" :: v.tokens
      | none => [.sym "no-body"]) ++
    (.sym "members" :: e.members.map .str) ++
    (match origin with
      | some o => [.sym "library", .str o]
      | none => [])
  "sha256:" ++ Sha256.hex (toks.foldl tokBytes ByteArray.empty)

/-- `digestOf` as it is run. -/
def digestRun (e : Entry) (origin : Option String) : String :=
  let acc := pushTm ([.sym "declaration", .str e.name, .sym (kindWord e.kind)].foldl tokBytes ByteArray.empty) e.type
  let acc := match e.value with
    | some v => pushTm (tokBytes acc (.sym "body")) v
    | none => tokBytes acc (.sym "no-body")
  let acc := e.members.foldl (fun a m => tokBytes a (.str m)) (tokBytes acc (.sym "members"))
  "sha256:" ++ Sha256.hex (match origin with
    | some o => tokBytes (tokBytes acc (.sym "library")) (.str o)
    | none => acc)

@[csimp] theorem digestOf_eq : @digestOf = @digestRun := by
  funext e origin
  cases h : e.value <;> cases origin <;>
    simp [digestOf, digestRun, h, pushTm_eq, List.foldl_append, List.foldl_map]

/-! ## Declarations -/

def kindOf (env : Environment) : ConstantInfo → DeclKind
  | .thmInfo _ => .thm
  | .defnInfo _ => .defn
  | .inductInfo v => if isStructure env v.name then .struct else .ind
  | .ctorInfo _ => .ctor
  | .axiomInfo _ => .ax
  | .opaqueInfo _ => .opaque
  | .recInfo _ => .recursor
  | .quotInfo _ => .quot

def attributesOf (env : Environment) (ci : ConstantInfo) : List (String × String) :=
  let n := ci.name
  (match getReducibilityStatusCore env n with
    | .reducible => [("reducibility", "reducible")]
    | .irreducible => [("reducibility", "irreducible")]
    | _ => []) ++
  (if isPrivateName n then [("visibility", "private")] else []) ++
  (if isProtected env n then [("visibility", "protected")] else []) ++
  (if isNoncomputable env n then [("computation", "noncomputable")] else []) ++
  (match ci with
    | .defnInfo v => if v.safety == .partial then [("safety", "partial")] else []
    | .opaqueInfo _ => [("body", "not unfolded by the kernel")]
    | _ => [])

structure Source where
  /-- Lines of every source file found, by module. -/
  files : Std.HashMap Name (Array String) := {}

/-- Lines `a`..`b` (from 1, inclusive) of the module's file. -/
def Source.slice (s : Source) (m : Name) (a b : Nat) : Option String := do
  let ls ← s.files[m]?
  if a = 0 || b < a || b > ls.size then none
  else some ("\n".intercalate (ls.extract (a - 1) b).toList)

structure Target where
  env : Environment
  /-- The modules the catalog is about. -/
  modules : Std.HashSet Name
  source : Source
  /-- What a declaration from outside is identified with, besides its type. -/
  origin : String
  /-- Whether the axioms of a theorem are collected (`Decl.axioms`). The content identity does not hold them. -/
  axioms : Bool := true
  /-- Whether the body of a declaration from outside is read too (`Entry.value`). Its content identity does not hold it. -/
  bodies : Bool := false
  /-- Declaration set apart by Lean → the definitions that refer to it (`compiledOf`). -/
  compiled : Std.HashMap Name (Array Name) := {}

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- The declaration a generated one belongs to: the nearest prefix of its name that is a
declaration with a recorded position. -/
partial def parentOf (hasRange : Name → Bool) (env : Environment) : Name → Option Name
  | .str p _ => if p.isAnonymous then none
      else if env.contains p && hasRange p then some p else parentOf hasRange env p
  | .num p _ => if p.isAnonymous then none
      else if env.contains p && hasRange p then some p else parentOf hasRange env p
  | .anonymous => none

/-- The place of a declaration as the environment records it: line and column of its first and last character. -/
def rangeOf (env : Environment) (x : Name) : Option (Nat × Nat × Nat × Nat) :=
  ((declRangeExt.find? (level := .exported) env x).orElse fun _ => declRangeExt.find? (level := .server) env x).map fun r =>
    (r.range.pos.line, r.range.pos.column, r.range.endPos.line, r.range.endPos.column)

/-- The nearest declaration with a recorded place that a name is a part of. -/
def ownerOf (env : Environment) (n : Name) : Option Name :=
  (parentOf (fun x => (rangeOf env x).isSome) env n).orElse fun _ =>
    (privateToUserName? n).bind fun u => parentOf (fun x => (rangeOf env x).isSome) env u

/-- Whether the text at the place of a declaration is the declaration itself, not the name of a class after `deriving`
(an instance Lean derives has that place). `lines`: the lines its place lies in. -/
def saysItself (place : Nat × Nat × Nat × Nat) (lines : String) : Bool :=
  let (a, b, c, d) := place
  a != c || ((lines.toList.take d).drop b).any (·.isWhitespace)

/-- The rule by which Lean makes a declaration from another one, with that one (`Flowtract.Catalog.Form`). Constructors
and recursors are of a kind of their own, and a projection has the body of one; everything else is known by the name Lean
gives to what it makes, which counts only where the declaration has no place of its own in the source (`readOff`).
`none` for everything else. (The tables of Lean's own extensions are not loaded with the modules.) -/
def formOf (env : Environment) (ci : ConstantInfo) : Option (Flowtract.Catalog.Form × Name) :=
  let either (f : Name → Option Name) (x : Name) : Option Name := (f x).orElse fun _ => (privateToUserName? x).bind f
  let type := either fun x => match env.find? x with | some (.inductInfo _) => some x | _ => none
  let ofCtor := either fun x => match env.find? x with | some (.ctorInfo v) => some v.induct | _ => none
  let owner := ownerOf env ci.name
  let numbered (s : String) (names : List String) := names.any fun x =>
    s.startsWith (x ++ "_") && s.length > x.length + 1 && (s.drop (x.length + 1)).all Char.isDigit
  let maybeNumbered (s : String) (names : List String) := names.contains s || numbered s names
  let rec last : Expr → Expr | .lam _ _ b _ => last b | .mdata _ b => last b | b => b
  -- what takes the cases of a definition apart gives back a value of the type it is given (the motive), whatever its name
  let rec givesMotive : Expr → Bool | .forallE _ _ b _ => givesMotive b | .mdata _ b => givesMotive b | b => b.getAppFn.isBVar
  -- the last part of the name alone: what Lean makes below such a declaration (its equations, an induction rule) says
  -- something else, and so do a proof set apart, the tactic of a default argument and the compiled body of a recursion
  let named : Name → Option (Flowtract.Catalog.Form × Name)
    | .num .. | .anonymous => none
    | .str p s =>
      if numbered s ["match", "_sparseCasesOn"] && givesMotive ci.type then owner.map (.branches, ·)
      else if s == "match_on_same_ctor" || maybeNumbered s ["rec", "casesOn", "recOn", "brecOn", "below", "binductionOn", "ibelow", "ctorElim", "ctorElimType"] then
        (type p).map (.cases, ·)
      else if s == "ctorIdx" || s == "toCtorIdx" then (type p).map (.index, ·)
      else if s == "noConfusionType" || s == "noConfusion" then ((type p).orElse fun _ => ofCtor p).map (.distinct, ·)
      else if s == "elim" then (ofCtor p).map (.cases, ·)
      else if s == "inj" || s == "injEq" then (ofCtor p).map (.injective, ·)
      else if s == "sizeOf_spec" then (ofCtor p).map (.size, ·)
      else if s == "_sizeOf_inst" || numbered s ["_sizeOf"] then (type p).map (.size, ·)
      else none
  match ci with
  | .ctorInfo v => some (.constructor, v.induct)
  | .recInfo v => some (.cases, (match ci.name with | .str p _ => type p | _ => none).getD v.getMajorInduct)
  | _ =>
    match (ci.value? (allowOpaque := true)).map last with
    | some (.proj t _ (.bvar 0)) => if type ci.name.getPrefix == some t then some (.projection, t) else none
    | _ => match declFromEqLikeName env ci.name with
      | some (d, _) => some (.equation, d)
      | none => named ci.name

/-- What Lean set apart among the declarations given, each with the definitions that refer to it: a definition or an
inductive type without a place in the source and of no form (`formOf`). The body Lean compiles a recursion to is one, by
whatever name; functions defined together share it. -/
def compiledOf (env : Environment) (cs : Array ConstantInfo) : Std.HashMap Name (Array Name) := Id.run do
  let mut apart : Std.HashSet Name := {}
  for ci in cs do
    if (ci matches .defnInfo _ | .inductInfo _) && (rangeOf env ci.name).isNone && (formOf env ci).isNone then
      apart := apart.insert ci.name
  let mut m := {}
  for ci in cs do
    if let .defnInfo v := ci then
      for r in v.value.getUsedConstants do
        if r != ci.name && apart.contains r then m := m.insert r ((m.getD r #[]).push ci.name)
  return m

def readDecl (t : Target) (ci : ConstantInfo) (external : Bool) : ConvM (Option Decl) := do
  let env := t.env
  let n := ci.name
  let name ← nameStr n
  let some type ← convChecked name "type" ci.type | return none
  let value ← if external && !t.bodies then pure none else
    match ci with
    | .defnInfo v => do
      -- a proof that Lean keeps as a definition (the step of a structural recursion, `recOn` of a
      -- predicate) is treated as a theorem: what it says is its type; its term can be very large
      if (← (bounded? (isProp v.type) : MetaM (Option Bool))) == some true then pure none else
      let some b ← convChecked name "body" v.value | return none
      pure (some b)
    | _ => pure none
  let members ← match ci with
    | .inductInfo v => v.ctors.mapM nameStr
    | _ => pure []
  let ranges ← findDeclarationRanges? n
  let written := ranges.map fun r => (r.range.pos.line, r.range.endPos.line)
  let m := (moduleOf env n).getD .anonymous
  let source := written.bind fun (a, b) => t.source.slice m a b
  -- Generated for another declaration: no position of its own, or the position of a
  -- declaration whose name is a prefix of its name.
  let own := rangeOf env n
  let parent ← match ownerOf env n with
    | some p => if own.isNone || own == rangeOf env p then pure (some (← nameStr p)) else pure none
    | none => pure none
  let lines := written.orElse fun _ => ((ownerOf env n).bind (rangeOf env)).map fun p => (p.1, p.2.2.1)
  -- a form counts only where the text at the place of the other declaration is that declaration
  let form ← match formOf env ci with
    | some (f, o) =>
      let place := rangeOf env o
      let text := place.bind fun p => t.source.slice ((moduleOf env o).getD .anonymous) p.1 p.2.2.1
      if (place.bind fun p => text.map (saysItself p)).getD false then pure (some (f, ← nameStr o)) else pure none
    | none => pure none
  let axioms ← if external || !t.axioms then pure [] else
    match ci with
    | .thmInfo _ => do
      let as ← axiomsOf env n
      (as.toArray.qsort Name.lt).toList.mapM nameStr
    | _ => pure []
  let entry : Entry :=
    { name, kind := kindOf env ci, source, doc := ← findDocString? env n, type, value, members
      attributes := attributesOf env ci }
  return some
    { entry, digest := if external then digestOf { entry with value := none } (some t.origin) else digestOf entry none
      module := m.toString, lines, external, parent, axioms, form
      compiled := ← ((t.compiled[n]?).getD #[]).toList.mapM nameStr }

/-! ## Modules -/

def readModule (t : Target) (m : Name) : Flowtract.Catalog.Module :=
  let idx := t.env.header.moduleNames.idxOf? m
  let imports := match idx with
    | some i => (t.env.header.moduleData[i]!.imports.map (·.module.toString)).toList
    | none => []
  let docs := match getModuleDoc? t.env m with
    | some ds => (ds.map (·.doc)).toList
    | none => []
  -- relative to the source directory: the same on every machine
  let file := if t.source.files.contains m then
      some ("/".intercalate (m.components.map (·.toString)) ++ ".lean") else none
  { name := m.toString, file, docs, imports }

/-! ## The requirement index

A constant whose value is a list literal of structure instances. Read from the value as
it is written: local definitions (which Lean introduces for long lists) are substituted,
nothing else is evaluated. Fields: `id` and `title` (text), a list of names
(the statements), every other text field is an attribute. -/

partial def litName : Expr → Option Name
  | .const ``Lean.Name.anonymous _ => some .anonymous
  | .app (.app (.const ``Lean.Name.mkStr _) p) (.lit (.strVal s)) => do
    return .str (← litName p) s
  | .app (.app (.const ``Lean.Name.mkNum _) p) (.lit (.natVal i)) => do
    return .num (← litName p) i
  | e =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isConstOf ``Lean.Name.mkSimple || f.isConstOf ``Lean.Name.mkStr1 ||
        f.isConstOf ``Lean.Name.mkStr2 || f.isConstOf ``Lean.Name.mkStr3 ||
        f.isConstOf ``Lean.Name.mkStr4 || f.isConstOf ``Lean.Name.mkStr5 ||
        f.isConstOf ``Lean.Name.mkStr6 || f.isConstOf ``Lean.Name.mkStr7 ||
        f.isConstOf ``Lean.Name.mkStr8 then
      args.foldlM (init := Name.anonymous) fun acc a =>
        match a with
        | .lit (.strVal s) => some (.str acc s)
        | _ => none
    else none

partial def litList (e : Expr) : Option (List Expr) :=
  match e with
  | .letE _ _ v b _ => litList (b.instantiate1 v)
  | .mdata _ b => litList b
  | _ =>
  let f := e.getAppFn
  let args := e.getAppArgs
  if f.isConstOf ``List.nil then some []
  else if f.isConstOf ``List.cons && args.size == 3 then do
    return args[1]! :: (← litList args[2]!)
  else none

/-- The fields of a structure instance written as a literal, by field name. -/
def fieldsOf (env : Environment) (row : Expr) : Option (Name × List (String × Expr)) := do
  let ctor ← row.getAppFn.constName?
  let .ctorInfo cv ← env.find? ctor | none
  let info ← getStructureInfo? env cv.induct
  let args := row.getAppArgs
  let vals := args.extract cv.numParams args.size
  if vals.size != info.fieldNames.size then none
  some (cv.induct, (info.fieldNames.toList.map (·.toString)).zip vals.toList)

def strLit : Expr → Option String
  | .lit (.strVal s) => some s
  | .mdata _ e => strLit e
  | _ => none

/-- A list of names written as a literal. -/
def nameList (e : Expr) : ConvM (Option (List String)) := do
  let some es := litList e | return none
  let mut ns : Array String := #[]
  for x in es do
    let some n := litName x | return none
    ns := ns.push (← nameStr n)
  return some ns.toList

/-- The index of requirements: a list literal of structure instances. Read by the kind
of each field, nothing is evaluated:

* texts: `id`, `title`, `category`, `purpose`, `subject`, `target` (the verification
  target the requirement is filed under); any other text is an attribute;
* a constructor without arguments (an enumeration value) is an attribute whose value is
  the name of the constructor, so that its documentation comment can be shown;
* a list of texts is a list of remarks, under the name of the field;
* a list of names: statements of the requirement;
* a list of structure instances with a title, an explanation and a list of names: the
  guarantees of the requirement, each with the statements that state it;
* a structured description (`Flowtract.Describe.RequirementText` for a requirement,
  `ConditionText` for a guarantee).

Attributes and remarks are keyed by the full name of the field, so that the
documentation comment of the field can be shown as its label. -/
def readIndex (env : Environment) (constant : Name) (group : String) :
    ConvM (Except String (List IndexItem × List Unread)) := do
  let some ci := env.find? constant | return .error s!"index {constant}: no such constant"
  let some value := ci.value? | return .error s!"index {constant}: the constant has no value"
  let some rows := litList value | return .error s!"index {constant}: the value is not a list literal"
  let mut out : Array IndexItem := #[]
  let mut unread : Array Unread := #[]
  for row in rows do
    let some (struct, fields) := fieldsOf env row
      | return .error s!"index {constant}: an element is not a structure instance"
    let mut id : Option String := none
    let mut title := ""
    let mut category := ""
    let mut purpose := ""
    let mut subject := ""
    let mut target := ""
    let mut attrs : Array (String × String) := #[]
    let mut notes : Array (String × List String) := #[]
    let mut parts : Array IndexPart := #[]
    let mut others : List String := []
    let mut description : Flowtract.Describe.Description := []
    let mut rowUnread : Array (Option Nat × String) := #[]
    for (fname, v) in fields do
      let key := (struct ++ Name.mkSimple fname).toString
      if Describe.isDescription v then
        match Describe.checked env Describe.requirementText s!"index {constant}: {fname}" v with
        | .ok d => description := description ++ d.sections
        | .error e => rowUnread := rowUnread.push (none, e)
        continue
      if let some s := strLit v then
        if fname == "id" then id := some s
        else if fname == "title" then title := s
        else if fname == "category" then category := s
        else if fname == "purpose" then purpose := s
        else if fname == "subject" then subject := s
        else if fname == "target" then target := s
        else attrs := attrs.push (key, s)
        continue
      if let some c := v.constName? then
        if let some (.ctorInfo cv) := env.find? c then
          if cv.numFields == 0 then
            attrs := attrs.push (key, ← nameStr c)
            continue
      let some es := litList v | return .error s!"index {constant}: field {fname} cannot be read"
      if es.isEmpty then continue
      if es.all (strLit · |>.isSome) then
        notes := notes.push (key, es.filterMap strLit)
        continue
      if let some ns ← nameList v then
        others := others ++ ns
        continue
      for e in es do
        let some (_, pf) := fieldsOf env e
          | return .error s!"index {constant}: field {fname} cannot be read"
        let mut ptitle := ""
        let mut about := ""
        let mut stmts : List String := []
        let mut pdescription : Flowtract.Describe.Description := []
        for (pn, pv) in pf do
          if Describe.isDescription pv then
            match Describe.checked env Describe.conditionText s!"index {constant}: {fname}.{pn}" pv with
            | .ok d => pdescription := pdescription ++ d.sections
            | .error e => rowUnread := rowUnread.push (some (parts.size + 1), e)
          else if let some s := strLit pv then
            if pn == "title" then ptitle := s else about := if about.isEmpty then s else about ++ "\n" ++ s
          else
            let some ns ← nameList pv
              | return .error s!"index {constant}: field {fname}.{pn} cannot be read"
            stmts := stmts ++ ns
        parts := parts.push { title := ptitle, about, statements := stmts
                              description := pdescription }
    let some i := id | return .error s!"index {constant}: an element has no field `id`"
    for (k, e) in rowUnread do
      unread := unread.push (match k with
        | none => ⟨"requirement", [group, target, i], e⟩
        | some k => ⟨"condition", [group, target, i, toString k], e⟩)
    let direct := parts.toList.flatMap (·.statements)
    out := out.push { id := i, title, group, attributes := attrs.toList
                      statements := direct ++ others.filter (!direct.contains ·)
                      category, purpose, subject, parts := parts.toList, notes := notes.toList
                      target, description }
  return .ok (out.toList, unread.toList)

/-! ## Verification targets and the outline of purposes

Constants whose value is a list literal of structure instances, read by field name as
they are written; nothing is evaluated. -/

def rowsOf (env : Environment) (constant : Name) :
    Except String (List (List (String × Expr))) := do
  let some ci := env.find? constant | throw s!"{constant}: no such constant"
  let some value := ci.value? | throw s!"{constant}: the constant has no value"
  let some rows := litList value | throw s!"{constant}: the value is not a list literal"
  rows.mapM fun row =>
    match fieldsOf env row with
    | some (_, fs) => pure fs
    | none => throw s!"{constant}: an element is not a structure instance"

def textField (constant : Name) (fs : List (String × Expr)) (name : String) :
    Except String String :=
  match fs.lookup name with
  | none => pure ""
  | some v =>
    match strLit v with
    | some s => pure s
    | none => throw s!"{constant}: field {name} is not a text literal"

/-- The structured description of a row (`description`), read with the reader of its kind;
the empty one where the structure has no such field. A description that cannot be read is the
empty one, with why (`Unread`, completed by the caller): it never refuses the catalog. -/
def descriptionField {α : Type} (env : Environment) (constant : Name)
    (reader : String → Expr → Except String α) (empty : α) (fs : List (String × Expr)) :
    α × Option String :=
  match fs.lookup "description" with
  | none => (empty, none)
  | some v =>
    match Describe.checked env reader s!"{constant}: field description" v with
    | .ok d => (d, none)
    | .error e => (empty, some e)

def readTargets (env : Environment) (constant : Name) :
    Except String (List TargetInfo × List Unread) := do
  let rows ← (← rowsOf env constant).mapM fun fs => do
    let name ← textField constant fs "name"
    let (description, why) := descriptionField env constant Describe.overviewText {} fs
    return (({ name, title := ← textField constant fs "title"
               about := ← textField constant fs "about", description } : TargetInfo),
      why.toList.map fun w => (⟨"target", [name], w⟩ : Unread))
  return (rows.map (·.1), rows.flatMap (·.2))

def readGoals (env : Environment) (constant : Name) :
    Except String (List Purpose × List Unread) := do
  let rows ← (← rowsOf env constant).mapM fun fs => do
    let reqs ← match fs.lookup "requirements" with
      | none => pure []
      | some v =>
        let some es := litList v | throw s!"{constant}: field requirements cannot be read"
        es.mapM fun e =>
          match fieldsOf env e with
          | some (_, rf) => do
            return ({ target := ← textField constant rf "target", id := ← textField constant rf "id" } : ItemRef)
          | none => throw s!"{constant}: a requirement reference is not a structure instance"
    let targets ← match fs.lookup "targets" with
      | none => pure []
      | some v =>
        match (litList v).bind fun es => es.mapM strLit with
        | some ts => pure ts
        | none => throw s!"{constant}: field targets cannot be read"
    let id ← textField constant fs "id"
    let (description, why) := descriptionField env constant Describe.outlineText {} fs
    return (({ id, title := ← textField constant fs "title"
               about := ← textField constant fs "about", parent := ← textField constant fs "parent"
               requirements := reqs, targets, kind := ← textField constant fs "kind"
               description } : Purpose),
      why.toList.map fun w => (⟨"goal", [id], w⟩ : Unread))
  return (rows.map (·.1), rows.flatMap (·.2))

/-! ## Source files and their correspondence to the compiled modules -/

/-- Reads the source of a module and checks it against the record the build tool left
next to the compiled module: the hash of the source file it compiled. -/
def readSource (srcRoot libRoot : System.FilePath) (m : Name) :
    IO (Option (Array String) × Option Problem) := do
  let file := modToFilePath srcRoot m "lean"
  if !(← file.pathExists) then
    return (none, some ⟨"source-missing", m.toString, s!"no source file {file}"⟩)
  let text ← IO.FS.readFile file
  let lines := (text.replace "\r\n" "\n").splitOn "\n" |>.toArray
  let trace := modToFilePath libRoot m "trace"
  let unconfirmed (why : String) : Option Problem :=
    some ⟨"source-unconfirmed", m.toString,
      s!"the source text shown could not be confirmed to be the one that was compiled: {why}"⟩
  if !(← trace.pathExists) then return (some lines, unconfirmed "no build record")
  let recorded ← IO.FS.readFile trace
  let h ← Lake.computeTextFileHash file
  if (recorded.splitOn s!"\"{h}\"").length > 1 then return (some lines, none)
  return (some lines, unconfirmed "the build record does not name the hash of this file")

/-- The source of a module of a required package: beside the compiled module, where lake builds a package by default
(`<package>/.lake/build/lib/lean`), and only if the build record names its hash. `none`: not there or not confirmed; the
declaration is then shown without its source. -/
def packageSource (libs : List System.FilePath) (m : Name) : IO (Option (Array String)) := do
  for lib in libs do
    if !(← (modToFilePath lib m "olean").pathExists) then continue
    if lib.components.reverse.take 4 != ["lean", "lib", "build", ".lake"] then return none
    let some root := (((lib.parent.bind (·.parent)).bind (·.parent)).bind (·.parent)) | return none
    match ← try readSource root lib m catch _ => pure (none, none) with
    | (some ls, none) => return some ls
    | _ => return none
  return none

/-! ## Declarations outside the modules of the catalog

They are leaves: what is below them is not shown. Their content identity covers what is below them
all the same, so that the comparison notices a change in a package or in a module that the catalog
is not about. The modules of the Lean distribution are identified by the version of Lean. -/

/-- The content of declarations read for the identity of a leaf: the identity of each alone and
the names it refers to. -/
abbrev Contents := Std.HashMap Name (Option String × List Name)

/-- Reads the content of the declarations `work` reaches outside the Lean distribution. What
cannot be read has no identity; no problem is reported here (`belowDigest`). -/
partial def gatherContents (t : Target) (work : List Name) (acc : Contents) : ConvM Contents := do
  match work with
  | [] => return acc
  | n :: rest =>
    if acc.contains n then gatherContents t rest acc else
      let some ci := t.env.find? n | gatherContents t rest acc
      if ofDistribution ((moduleOf t.env n).getD .anonymous).toString then gatherContents t rest acc else
        let saved := (← get).problems
        let d ← readDecl t ci false
        modify fun s => { s with problems := saved }
        match d with
        | some d =>
          let names := (← get).names
          let next := d.entry.refs.eraseDups.filterMap fun r => names[r]?
          gatherContents t (next ++ rest) (acc.insert n (some d.digest, next))
        | none => gatherContents t rest (acc.insert n (none, []))

/-- The identity of what is below `n`: the sorted names and identities of everything it reaches;
the name of a declaration that could not be read, if there is one. -/
partial def belowDigest (cs : Contents) (n : Name) : Except Name String := do
  let mut seen : NameSet := {}
  let mut queue := #[n]
  let mut lines : Array String := #[]
  while !queue.isEmpty do
    let m := queue.back!
    queue := queue.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some (d, refs) := cs[m]? then
      let some d := d | throw m
      lines := lines.push (m.toString ++ " " ++ d)
      queue := queue ++ refs.toArray
  return Sha256.hex ("\n".intercalate (lines.qsort (· < ·)).toList).toUTF8

/-! ## The whole extraction -/

structure Request where
  roots : List Name
  indexes : List (Name × String)
  targets : Option Name := none
  goals : Option Name := none
  /-- The constant that describes the project. -/
  project : Option Name := none
  /-- The declared schemas of the external input tables. -/
  schemas : Flowtract.Schema.Declared := .none
  /-- The declared contracts of external processing. -/
  contracts : Flowtract.DeclaredContracts.Declared := .none
  /-- The constants that list these schemas and contracts. -/
  constants : List Name := []
  /-- The requirement systems a constant holds; `none` for a constant of another type. -/
  systemsOf : Name → Option (Except String (List Flowtract.Spec.System × List Unread)) :=
    fun _ => none
  srcRoot : System.FilePath
  libRoot : System.FilePath
  /-- The directories of the compiled modules of the packages the project requires. -/
  packageLibs : List System.FilePath := []

def underRoot (roots : List Name) (m : Name) : Bool := roots.any fun r => r.isPrefixOf m

def extract (env : Environment) (req : Request) :
    ConvM (Except String Extraction) := do
  let mods := env.header.moduleNames.filter (underRoot req.roots)
  let mut source : Source := {}
  for m in mods do
    let (ls, p) ← readSource req.srcRoot req.libRoot m
    if let some ls := ls then source := { files := source.files.insert m ls }
    if let some p := p then modify fun s => { s with problems := s.problems.push p }
  let target : Target :=
    { env, modules := Std.HashSet.ofList mods.toList, source
      origin := s!"Lean {Lean.versionString}" }
  -- declarations of the modules, in the order of module and position
  let mut own : Array ConstantInfo := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let some m := moduleOf env n then
      if target.modules.contains m then own := own.push ci
  let sorted := own.qsort fun a b => a.name.toString < b.name.toString
  let target := { target with bodies := true, compiled := compiledOf env sorted }
  let mut decls : Array Decl := #[]
  let mut seen : Std.HashSet String := {}
  for ci in sorted do
    if let some d ← readDecl target ci false then
      decls := decls.push d
      seen := seen.insert d.entry.name
  -- the index
  let mut index : List IndexItem := []
  let mut named : List Name := []
  let mut systemTargets : List TargetInfo := []
  let mut unread : List Unread := []
  for (c, g) in req.indexes do
    if let some systems := req.systemsOf c then
      match systems with
      | .ok (ss, us) =>
        index := index ++ ss.flatMap (Flowtract.Describe.Check.systemItems g)
        named := named ++ ss.flatMap fun s => s.statements ++ s.assumptions
        systemTargets := systemTargets ++ ss.map Flowtract.Describe.Check.systemTarget
        -- a requirement and a condition are named with the index they are filed in
        unread := unread ++ us.map fun u =>
          if u.kind == "target" then u else { u with subject := g :: u.subject }
      | .error e => return .error s!"index {e}"
      continue
    match ← readIndex env c g with
    | .ok (items, us) =>
      index := index ++ items
      unread := unread ++ us
    | .error e => return .error e
  -- declarations outside the modules of the catalog: leaves. Those the modules refer to, and every
  -- starting point (`Extraction.starts`), wherever its module lies
  let mut wanted : Std.HashSet String := {}
  for d in decls do
    for r in d.entry.refs do
      if !seen.contains r then wanted := wanted.insert r
  let given := req.contracts.list.map (·.name)
  let indexNames : Std.HashMap String Name :=
    (named ++ (index.flatMap fun i => i.allStatements.map (·.toName)) ++ given.map (·.toName) ++ req.constants).foldl
      (fun m n => m.insertIfNew n.toString n) {}
  for r in (index.flatMap (·.allStatements)) ++ given ++ req.constants.map (·.toString) do
    if !seen.contains r then wanted := wanted.insert r
  -- the goal of normal execution, which the common requirement of every requirement system states
  -- (`Flowtract.Describe.Check.shownStatement`), whether or not the project names it itself
  let goal := Flowtract.Spec.normalExecutionGoal
  if req.indexes.any (fun c => (req.systemsOf c.1).isSome) && !seen.contains goal.toString then
    wanted := wanted.insert goal.toString
  let names := (← get).names
  let mut contents : Contents := {}
  let mut packages : Source := {}
  for r in wanted.toArray.qsort (· < ·) do
    let some n := (names[r]?.orElse fun _ => indexNames[r]?).orElse
      fun _ => if r == goal.toString then some goal else none | continue
    let some ci := env.find? n | continue
    let module := ((moduleOf env n).getD .anonymous).toString
    let mut below := ""
    if !ofDistribution module then
      contents ← gatherContents target [n] contents
      match belowDigest contents n with
      | .ok d => below := " " ++ d
      | .error m =>
        -- without an identity it is not listed: what refers to it is "not confirmed", never unchanged
        problem "below-unread" r s!"the declaration {m}, which it depends on, could not be read"
        continue
    -- its body is not followed; what is written in the package is shown
    if !ofDistribution module && !packages.files.contains module.toName then
      if let some ls ← packageSource req.packageLibs module.toName then
        packages := { files := packages.files.insert module.toName ls }
    if let some d ← readDecl { target with origin := target.origin ++ below, source := packages } ci true then decls := decls.push d
  let modules := (mods.qsort fun a b => a.toString < b.toString).toList.map
    (readModule target)
  let targets ← match req.targets with
    | some c => match readTargets env c with
      | .ok (t, us) =>
        unread := unread ++ us
        pure t
      | .error e => return .error e
    | none => pure []
  let goals ← match req.goals with
    | some c => match readGoals env c with
      | .ok (g, us) =>
        unread := unread ++ us
        pure g
      | .error e => return .error e
    | none => pure []
  let overview ← match req.project with
    | some c => match (env.find? c).bind (·.value?) with
      | some v => match Describe.checked env Describe.overviewText c.toString v with
        | .ok o => pure o
        | .error e =>
          unread := unread ++ [⟨"project", [], e⟩]
          pure {}
      | none => return .error s!"{c}: no such constant, or a constant without a value"
    | none => pure {}
  -- a target the project describes itself is not described a second time
  let targets := targets ++ systemTargets.filter fun t => !targets.any (·.name == t.name)
  return .ok { modules, decls := decls.toList, index, problems := (← get).problems.toList
               targets, goals, overview, unread
               schemas := req.schemas, contracts := req.contracts, constants := req.constants.map (·.toString) }

end Generator
