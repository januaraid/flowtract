import Lean
import Generator.Read
import Generator.Budget

/-!
# The concise notation of a statement

Written by Lean's own pretty printer (delaborator), so that a statement reads as Lean
shows it: infix operators, field notation, names shortened relative to the namespace of
the declaration (Lean keeps a name long where a short one would be ambiguous), implicit
arguments and instances not shown.

**No code of the project is run for it.** The project is loaded without its extension
states (`Generator.load`). The tables the pretty printer needs — notation, parenthesizer,
formatter, classes, coercions, exported names — are taken from a second environment that
imports only modules of the Lean distribution (`coreEnvironment`) and are put in place
of the empty ones. A notation, a class or a coercion that the project itself defines is
therefore not known to the printer: it is shown as a plain application, which is valid
Lean and means the same.

This notation is an aid to reading. Nothing is decided from it; the complete form and
the source text are shown with it.
-/

open Lean Meta

namespace Generator

/-- An environment of the Lean distribution only, with its extension states. -/
unsafe def coreEnvironment : IO Environment := do
  enableInitializersExecution
  importModules #[{ module := `Init }, { module := `Std }] {} (loadExts := true)

/-- The project environment with the printing tables of the Lean distribution. -/
def graft (core env : Environment) : Environment :=
  let env := PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext.setState env
    (PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext.getState core)
  let env := PrettyPrinter.Delaborator.delabAttribute.ext.ext.setState env
    (PrettyPrinter.Delaborator.delabAttribute.ext.ext.getState core)
  let env := PrettyPrinter.formatterAttribute.ext.ext.setState env
    (PrettyPrinter.formatterAttribute.ext.ext.getState core)
  let env := PrettyPrinter.parenthesizerAttribute.ext.ext.setState env
    (PrettyPrinter.parenthesizerAttribute.ext.ext.getState core)
  let env := PrettyPrinter.combinatorFormatterAttribute.ext.setState env
    (PrettyPrinter.combinatorFormatterAttribute.ext.getState core)
  let env := PrettyPrinter.combinatorParenthesizerAttribute.ext.setState env
    (PrettyPrinter.combinatorParenthesizerAttribute.ext.getState core)
  let env := Lean.Parser.parserExtension.ext.setState env (Lean.Parser.parserExtension.ext.getState core)
  let env := Lean.Meta.coeExt.ext.setState env (Lean.Meta.coeExt.ext.getState core)
  let env := Lean.aliasExtension.setState env (Lean.aliasExtension.getState core)
  -- the state only: the entries of the imported modules stay those of `env`, whose module
  -- numbers they are indexed by (`getModuleEntries`)
  Lean.classExtension.toEnvExtension.modifyState (log := .unlogged) env fun ps =>
    { ps with state := (Lean.classExtension.toEnvExtension.getState core).state }

/-- A piece of printed text: plain, or the name of a constant as it is printed. -/
inductive Seg where
  | text (s : String)
  | const (name : String) (shown : String)

abbrev Segs := Array Seg

def Segs.push' (a : Segs) (s : String) : Segs :=
  if s.isEmpty then a else
  match a.back? with
  | some (.text t) => a.pop.push (.text (t ++ s))
  | _ => a.push (.text s)

/-- Whether a printed part has tagged parts inside. A symbol between its arguments is tagged
as the function of the whole: such a tag is not the name of the constant alone. -/
partial def hasTag : Widget.TaggedText (Nat × Nat) → Bool
  | .text _ => false
  | .append xs => xs.any hasTag
  | .tag _ _ => true

partial def segsOf (infos : SubExpr.PosMap Elab.Info) (acc : Segs) :
    Widget.TaggedText (Nat × Nat) → Segs
  | .text s => acc.push' s
  | .append xs => xs.foldl (segsOf infos) acc
  | .tag (n, _) sub =>
    let e? : Option Expr := match infos.get? n with
      | some (.ofTermInfo i) => some i.expr
      | some (.ofDelabTermInfo i) => some i.toTermInfo.expr
      | _ => none
    match e?.map (·.consumeMData) with
    | some (Expr.const c _) =>
      if hasTag sub then segsOf infos acc sub
      else acc.push (Seg.const (c.toString (escape := true)) sub.stripTags)
    | _ => segsOf infos acc sub

/-- Number of nodes of an expression, up to a bound. -/
partial def sizeUpTo (bound : Nat) (e : Expr) : Nat :=
  go e 0
where
  go (e : Expr) (n : Nat) : Nat :=
    if n > bound then n else
    match e with
    | .app f a => go a (go f (n + 1))
    | .lam _ t b _ | .forallE _ t b _ => go b (go t (n + 1))
    | .letE _ t v b _ => go b (go v (go t (n + 1)))
    | .mdata _ b | .proj _ _ b => go b (n + 1)
    | _ => n + 1

/-- Above this size an expression is not printed: its source text is shown instead. -/
def printBound : Nat := 4000

/-- The same for the body of a declaration from outside, of which the catalog has no complete form to show instead. -/
def outsideBound : Nat := 100000

def pp (e : Expr) (width : Nat := 92) (bound : Nat := printBound) : MetaM (Option Segs) := do
  if sizeUpTo bound e > bound then return none
  try
    -- the head of an application is tagged too, so that it leads to its definition
    let ⟨fmt, infos⟩ ← withOptions (·.setBool `pp.tagAppFns true) (PrettyPrinter.ppExprWithInfos e)
    return some (segsOf infos #[] (Widget.TaggedText.prettyTagged fmt (w := width)))
  catch _ => return none

structure PBinder where
  name : String
  kind : Nat
  /-- It is a premise: its type is a proposition. -/
  prop : Bool
  /-- What follows refers to it by name. -/
  dep : Bool
  type : Segs

/-- The leading variables and premises of a proposition, and its conclusion — a
conjunction as its members. -/
structure Reading where
  binders : Array PBinder := #[]
  conclusion : Array Segs := #[]

def bkNat : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

partial def conjuncts (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then conjuncts e.appArg! (acc.push e.appFn!.appArg!) else acc.push e

/-- `lam`: read leading `fun` binders (of a definition body) instead of `∀`. -/
partial def reading (lam : Bool) (e : Expr) (acc : Reading) : MetaM (Option Reading) := do
  let step (n : Name) (ty b : Expr) (bi : BinderInfo) : MetaM (Option Reading) := do
    let some t ← pp ty | return none
    let p ← try isProp ty catch _ => pure false
    let item : PBinder :=
      { name := n.toString, kind := bkNat bi, prop := p, dep := b.hasLooseBVar 0, type := t }
    withLocalDecl n bi ty fun fv =>
      reading lam (b.instantiate1 fv) { acc with binders := acc.binders.push item }
  match lam, e with
  | false, .forallE n ty b bi => step n ty b bi
  | true, .lam n ty b bi => step n ty b bi
  | _, _ =>
    let mut out : Array Segs := #[]
    for c in conjuncts e #[] do
      let some s ← pp c | return none
      out := out.push s
    return some { acc with conclusion := out }

structure Printed where
  /-- The type as one text. -/
  signature : Option Segs := none
  /-- The type as variables, premises and conclusion. -/
  statement : Option Reading := none
  /-- Of a definition whose body is a proposition: its parameters and that proposition. -/
  params : Option Reading := none
  body : Option Reading := none
  /-- The body of a definition as Lean prints it, asked for where no source text says it. Nothing is left out of it but
  proofs, which the printer marks. -/
  value : Option Segs := none
  /-- The body was asked for and is not here: too large, or the printer failed. -/
  unprinted : Bool := false

/-- What stands in the place of a type that says the cases of a match and could not be printed. -/
def casesUnprinted : String := "（この型は大きいので、書き出せなかった。どの場合があるかは、ここには示していない。）"

def printed (ci : ConstantInfo) (bare : Bool := false) (bound : Nat := printBound) (cases : Bool := false) : MetaM Printed := do
  let whole := fun (o : Options) => (o.setBool `pp.deepTerms true).set `pp.maxSteps (1000000 : Nat)
  let signature ← if cases then some <$> (·.getD #[.text casesUnprinted]) <$> withOptions whole (pp ci.type (bound := outsideBound))
    else pp ci.type
  let statement ← reading false ci.type {}
  let mut params := none
  let mut body := none
  if let .defnInfo v := ci then
    -- the body below its leading `fun`s, if that is a proposition
    let r ← try
        lambdaTelescope v.value fun xs b => do
          if !(← isProp b) then return none
          let some ps ← reading true v.value {} | return none
          let some bd ← reading false b {} | return none
          return some ({ ps with binders := ps.binders.extract 0 xs.size, conclusion := #[] }, bd)
      catch _ => pure none
    if let some (ps, bd) := r then
      params := some ps
      body := some bd
  let value ← match bare, ci.value? with
    | true, some v => if ci.isTheorem then pure none else
      withOptions whole (pp v (bound := bound))
    | _, _ => pure none
  let unprinted := bare && ci.value?.isSome && !ci.isTheorem && value.isNone
  return { signature, statement, params, body, value, unprinted }

/-! ## Places -/

/-- The place of a part of a term: 0 the function, `i + 1` the argument `i` of an application;
0 the type, 1 the body of a binder; 0 type, 1 value, 2 body of a `let`. Written with one
character for each step, so that a place begins with the places around it. -/
def placeText (p : Array Nat) : String :=
  let digits := "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ".toList
  p.foldl (fun s i => match digits[i]? with
    | some c => s.push c
    | none => s ++ "~" ++ toString i ++ "~") ""

/-- The place for a path of Lean's printer, where an application has one argument. A path to
a function with some of its arguments is the place of the whole application; nothing for a
path that is not in the term. -/
partial def placeOf (e : Expr) (path : List Nat) (acc : Array Nat := #[]) : Option (Array Nat) :=
  match e with
  | .mdata _ b => placeOf b path acc
  | .app .. => Id.run do
    let n := e.getAppNumArgs
    let mut rest := path
    let mut k := 0
    while k < n && rest.head? == some 0 do
      rest := rest.tail
      k := k + 1
    if rest.isEmpty then return some (if k == n then acc.push 0 else acc)
    if k == n then return placeOf e.getAppFn rest (acc.push 0)
    if rest.head? != some 1 then return none
    return placeOf (e.getArg! (n - 1 - k)) rest.tail (acc.push (n - k))
  | .lam _ t b _ | .forallE _ t b _ =>
    match path with
    | [] => some acc
    | 0 :: r => placeOf t r (acc.push 0)
    | 1 :: r => placeOf b r (acc.push 1)
    | _ => none
  | .letE _ t v b _ =>
    match path with
    | [] => some acc
    | 0 :: r => placeOf t r (acc.push 0)
    | 1 :: r => placeOf v r (acc.push 1)
    | 2 :: r => placeOf b r (acc.push 2)
    | _ => none
  | _ => if path.isEmpty then some acc else none

/-- The part of a term at a place, `none` if the term has no such place. -/
def partAt (e : Expr) (p : Array Nat) : Option Expr := Id.run do
  let mut e := e
  for i in p do
    while e.isMData do e := e.mdataExpr!
    match e, i with
    | .app .., 0 => e := e.getAppFn
    | .app .., i + 1 => if i < e.getAppNumArgs then e := e.getArg! i else return none
    | .lam _ t _ _, 0 | .forallE _ t _ _, 0 | .letE _ t _ _ _, 0 => e := t
    | .lam _ _ b _, 1 | .forallE _ _ b _, 1 | .letE _ _ _ b _, 2 => e := b
    | .letE _ _ v _ _, 1 => e := v
    | _, _ => return none
  while e.isMData do e := e.mdataExpr!
  return some e

/-- Whether a part can be what the printer says it printed there (a variable of the printer
stands for a bound one; the function of a part may have fewer arguments). -/
def canBe (part said : Expr) : Bool :=
  match said.getAppFn.consumeMData, part.getAppFn.consumeMData with
  | .const a _, .const b _ => a == b
  | .fvar _, .bvar _ => said.getAppNumArgs == part.getAppNumArgs
  | .const .., _ | .fvar _, _ | _, .bvar _ => false
  | a, b => a.ctorName == b.ctorName

/-- The binders that are printed together from a place on, each with its name. -/
partial def binderChain (e : Expr) (p : Array Nat) : List (Array Nat × Name) :=
  match e with
  | .mdata _ b => binderChain b p
  | .lam n _ b _ | .forallE n _ b _ => (p, n) :: binderChain b (p.push 1)
  | .letE n _ _ b _ => (p, n) :: binderChain b (p.push 2)
  | .app (.app (.const ``Exists _) _) f => binderChain f (p.push 2)
  | _ => []

/-- The binder of the variable at a place. -/
def binderOfVar (e : Expr) (p : Array Nat) : Option (Array Nat) := Id.run do
  let some (.bvar i) := partAt e p | return none
  let mut left := i
  for k in (List.range p.size).reverse do
    let body := match partAt e (p.extract 0 k), p[k]! with
      | some (.lam ..), 1 | some (.forallE ..), 1 | some (.letE ..), 2 => true
      | _, _ => false
    if body then
      if left == 0 then return some (p.extract 0 k)
      left := left - 1
  return none

structure Runs where
  out : Array (String × Array Nat × String) := #[]
  /-- The variables met: the binder each was found to have, and the run of its name. -/
  vars : List (FVarId × Option (Array Nat) × Nat) := []

/-- The printed term cut into runs, each with the innermost place it belongs to and, for the
name of a constant, that name. The printer marks the names of bound variables and of fields
with positions of their own, which are no paths in the term: a variable met for the first
time is the name at its binder and gets the place the reading gives the same name (the type
of the binder), or the empty place if the binder is not found; the name of a field belongs to
what is around it. Any other place is used only if the term has, there, what the printer
says. -/
partial def runsOf (e : Expr) (infos : SubExpr.PosMap Elab.Info) (here : Array Nat) (acc : Runs) :
    Widget.TaggedText (Nat × Nat) → Runs
  | .text s => if s.isEmpty then acc else add acc s here
  | .append xs => xs.foldl (runsOf e infos here) acc
  | .tag (n, _) sub =>
    let x? : Option Expr := match infos.get? n with
      | some (.ofTermInfo i) => some i.expr.consumeMData
      | some (.ofDelabTermInfo i) => some i.toTermInfo.expr.consumeMData
      | _ => none
    match x? with
    | none => runsOf e infos here acc sub
    | some x =>
      let place := (placeOf e (SubExpr.Pos.toArray n).toList).filter fun p => (partAt e p).any (canBe · x)
      match x with
      | .fvar v =>
        match acc.vars.find? (·.1 == v) with
        | none =>
          let text := sub.stripTags
          let b := ((partAt e here).map (binderChain · here)).getD [] |>.find? fun (p, n) =>
            let n := n.eraseMacroScopes.toString
            !acc.vars.any (·.2.1 == some p) && (n == text || text.startsWith (n ++ "_"))
          { out := acc.out.push (text, ((b.map (·.1.push 0)).getD #[]), ""), vars := (v, b.map (·.1), acc.out.size) :: acc.vars }
        | some (_, b, at_) =>
          let acc := match place.bind (binderOfVar e) with
            -- the name was given to another binder: then its place is not known
            | some b' => if some b' == b then acc else { acc with out := acc.out.modify at_ fun (t, _, c) => (t, #[], c) }
            | none => acc
          runsOf e infos (place.getD here) acc sub
      | .const c _ =>
        let p := place.getD here
        if hasTag sub then runsOf e infos (if p.back? == some 0 then p.pop else p) acc sub
        else { acc with out := acc.out.push (sub.stripTags, p, c.toString (escape := true)) }
      | _ => runsOf e infos (place.getD here) acc sub
where
  add (acc : Runs) (s : String) (p : Array Nat) : Runs :=
    match acc.out.back? with
    | some (t, p', "") =>
      -- the run of a name stands alone, so that it can be changed
      if p' == p && !acc.vars.any (·.2.2 + 1 == acc.out.size) then { acc with out := acc.out.pop.push (t ++ s, p, "") }
      else { acc with out := acc.out.push (s, p, "") }
    | _ => { acc with out := acc.out.push (s, p, "") }

/-- Whether a printed name is the name of a binder: the same, or made different by the
printer (`x_1`, `x✝`). -/
def nameFits (n : Name) (text : String) : Bool :=
  let n := n.eraseMacroScopes.toString
  n == text || text.startsWith (n ++ "_") || text == n ++ "✝"

/-- The name of the binder at a place. -/
def binderName? (e : Expr) (p : Array Nat) : Option Name :=
  match partAt e p with
  | some (.lam n ..) | some (.forallE n ..) | some (.letE n ..) => some n
  | _ => none

/-- A fault of the places given to the runs, checked independently of how they were found:
every place is one of the term; the run of the name of a variable met at its binder has the
place of the type of a binder of that name, or none; any other run at a bound variable is the
name of its binder. `none`: no fault. -/
def runFaults (e : Expr) (r : Runs) : Option String := Id.run do
  for (t, p, _) in r.out do
    if !p.isEmpty && (partAt e p).isNone then return some s!"the place of '{t}' is not in the term"
  for (_, _, i) in r.vars do
    let some (t, p, _) := r.out[i]? | return some "a run of a name is missing"
    if p.isEmpty then continue
    if p.back? != some 0 || !((binderName? e p.pop).any (nameFits · t)) then
      return some s!"the name '{t}' has the place of no binder of that name"
  -- (the run of a name has the place of the type of its binder, which may be a variable)
  for ((t, p, c), i) in r.out.zipIdx do
    if !c.isEmpty || r.vars.any (·.2.2 == i) then continue
    let some (.bvar _) := partAt e p | continue
    let fits := ((binderOfVar e p).bind (binderName? e)).any (nameFits · t.trimAscii.toString)
    if !fits then return some s!"'{t}' stands at a variable of another name"
  return none

def ppRuns (e : Expr) (width : Nat := 92) : MetaM (Option (Array (String × Array Nat × String))) := do
  if sizeUpTo printBound e > printBound then return none
  try
    let ⟨fmt, infos⟩ ← withOptions (·.setBool `pp.tagAppFns true) (PrettyPrinter.ppExprWithInfos e)
    return some (runsOf e infos #[] {} (Widget.TaggedText.prettyTagged fmt (w := width))).out
  catch _ => return none

/-- `ppRuns`, with its places checked (`runFaults`): an error names the fault, which is one of
this program. -/
def leanRuns (e : Expr) (width : Nat := 92) : MetaM (Except String (Option (Array (String × Array Nat × String)))) := do
  if sizeUpTo printBound e > printBound then return .ok none
  try
    let ⟨fmt, infos⟩ ← withOptions (·.setBool `pp.tagAppFns true) (PrettyPrinter.ppExprWithInfos e)
    let r := runsOf e infos #[] {} (Widget.TaggedText.prettyTagged fmt (w := width))
    match runFaults e r with
    | some f => return .error f
    | none => return .ok (some r.out)
  catch _ => return .ok none

/-! ## JSON -/

def jq (s : String) : String := (Json.str s).compress

def segsJ (s : Segs) : String :=
  "[" ++ ",".intercalate (s.toList.map fun
    | .text t => jq t
    | .const n t => "[" ++ jq n ++ "," ++ jq t ++ "]") ++ "]"

def readingJ (r : Reading) : String :=
  "{\"binders\":[" ++ ",".intercalate (r.binders.toList.map fun b =>
    "[" ++ jq b.name ++ "," ++ toString b.kind ++ "," ++ (if b.prop then "true" else "false") ++
      "," ++ (if b.dep then "true" else "false") ++ "," ++ segsJ b.type ++ "]") ++
  "],\"conclusion\":[" ++ ",".intercalate (r.conclusion.toList.map segsJ) ++ "]}"

def printedJ (p : Printed) : String :=
  let o {α : Type} (f : α → String) : Option α → String
    | some a => f a
    | none => "null"
  "{\"signature\":" ++ o segsJ p.signature ++ ",\"statement\":" ++ o readingJ p.statement ++
    ",\"params\":" ++ o readingJ p.params ++ ",\"body\":" ++ o readingJ p.body ++
    (match p.value with | some v => ",\"value\":" ++ segsJ v | none => "") ++
    (if p.unprinted then ",\"unprinted\":true" else "") ++ "}"

/-- The concise notation of every declaration named, by name. Printed in the namespace of
the declaration, without open namespaces. Where the work for one reaches its bound, its source
text is shown instead. `bare`: no source text says it, so its body is printed too. `cases`: its type is printed whole,
because it says the cases of a match that the source text need not show; where that fails, the place says so. -/
def printAll (env : Environment) (names : List (String × Name)) (bare outside : String → Bool)
    (cases : String → Bool := fun _ => false) :
    IO (Std.HashMap String String) := do
  let mut out : Std.HashMap String String := {}
  for (s, n) in names do
    let some ci := env.find? n | continue
    let act : MetaM String := do return printedJ (← printed ci (bare s) (if outside s then outsideBound else printBound) (cases s))
    let ctx : Core.Context :=
      { fileName := "<catalog>", fileMap := default, maxHeartbeats := partBudget
        currNamespace := n.getPrefix, openDecls := [] }
    try
      let (j, _) ← (act.run' {}).toIO ctx { env }
      out := out.insert s j
    catch _ => if cases s then out := out.insert s (printedJ { signature := some #[.text casesUnprinted] })
  return out

end Generator
