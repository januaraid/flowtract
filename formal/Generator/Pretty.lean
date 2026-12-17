import Lean
import Generator.Read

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
  Lean.classExtension.toEnvExtension.setState (log := .unlogged) env
    (Lean.classExtension.toEnvExtension.getState core)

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

def pp (e : Expr) (width : Nat := 92) : MetaM (Option Segs) := do
  if sizeUpTo printBound e > printBound then return none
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

def printed (ci : ConstantInfo) : MetaM Printed := do
  let signature ← pp ci.type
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
  return { signature, statement, params, body }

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

/-- The printed term cut into runs, each with the innermost place it belongs to and, for the
name of a constant, that name. -/
partial def runsOf (e : Expr) (infos : SubExpr.PosMap Elab.Info) (here : Array Nat) (acc : Array (String × Array Nat × String)) :
    Widget.TaggedText (Nat × Nat) → Array (String × Array Nat × String)
  | .text s =>
    if s.isEmpty then acc else
    match acc.back? with
    | some (t, p, "") => if p == here then acc.pop.push (t ++ s, p, "") else acc.push (s, here, "")
    | _ => acc.push (s, here, "")
  | .append xs => xs.foldl (runsOf e infos here) acc
  | .tag (n, _) sub =>
    let p := (placeOf e (SubExpr.Pos.toArray n).toList).getD here
    let x? : Option Expr := match infos.get? n with
      | some (.ofTermInfo i) => some i.expr
      | some (.ofDelabTermInfo i) => some i.toTermInfo.expr
      | _ => none
    match x?.map (·.consumeMData) with
    | some (Expr.const c _) =>
      if hasTag sub then runsOf e infos (if p.back? == some 0 then p.pop else p) acc sub
      else acc.push (sub.stripTags, p, c.toString (escape := true))
    | _ => runsOf e infos p acc sub

def ppRuns (e : Expr) (width : Nat := 92) : MetaM (Option (Array (String × Array Nat × String))) := do
  if sizeUpTo printBound e > printBound then return none
  try
    let ⟨fmt, infos⟩ ← withOptions (·.setBool `pp.tagAppFns true) (PrettyPrinter.ppExprWithInfos e)
    return some (runsOf e infos #[] #[] (Widget.TaggedText.prettyTagged fmt (w := width)))
  catch _ => return none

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
    ",\"params\":" ++ o readingJ p.params ++ ",\"body\":" ++ o readingJ p.body ++ "}"

/-- The concise notation of every declaration named, by name. Printed in the namespace of
the declaration, without open namespaces. -/
def printAll (env : Environment) (names : List (String × Name)) :
    IO (Std.HashMap String String) := do
  let mut out : Std.HashMap String String := {}
  for (s, n) in names do
    let some ci := env.find? n | continue
    let act : MetaM String := do return printedJ (← printed ci)
    let ctx : Core.Context :=
      { fileName := "<catalog>", fileMap := default, maxHeartbeats := 0
        currNamespace := n.getPrefix, openDecls := [] }
    try
      let (j, _) ← (act.run' {}).toIO ctx { env }
      out := out.insert s j
    catch _ => pure ()
  return out

end Generator
