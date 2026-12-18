import Generator.Reading.Vocabulary
import Flowtract.Reading.Term

/-!
# The two terms of a comparison, as data of the specification

`Flowtract.Reading.check` compares two values of `Flowtract.Reading.Term`, a first-order copy
of a Lean term. This module makes the copies: of the proposition (`original`) and of the term
rebuilt from the text of a reading (`rebuilt`). It also answers the questions the check puts
to Lean (`answer`), by walking to the place a question names in the two `Expr`s.

Trusted (stated in docs/readback-design.md and in `Flowtract.Obligations.readingDuties`):
that the copy is faithful — bound variables become their de Bruijn index, every constant keeps
its name (written so that two names never get the same text, `nameKey`) and its normalised
universe levels, every argument is marked as written exactly when Lean
marks the parameter explicit (`getFunInfoNArgs`, as the comparison always did), the shape of a
matching function is Lean's (`matcherOf`) —, that `atPlace` reaches the parts of the two terms
at the place a question names, and that the answers are Lean's.

A part of a reading shown in Lean's notation is read back like the rest of the text: its
characters are parsed and elaborated by Lean (`readLeaf`) at its place in the rebuilt term —
with the variables of the rebuilt term, which bear the names the text gives them and the types
the text gives them, with the type the rebuilt term expects there, in an environment that
depends on the text only — and the copy of what Lean read is part of the copy of the rebuilt
term (`Term.leaf s read`). The check then requires the part of the proposition to be that very
term. Nothing of the original and nothing the front end recorded is used to read it, so the
characters of a reading determine what is compared (`Flowtract.Reading.corresponds_determined`).
-/

open Lean Meta
open Flowtract.Reading (Args Ask MatchShape)

abbrev FTerm := Flowtract.Reading.Term

namespace Generator.Readings

partial def unannotated : Expr → Expr
  | .mdata _ e => unannotated e
  | e => e

/-- The parts of the rebuilt term that are not written in words. -/
structure Gaps where
  leaves : Std.HashMap MVarId String := {}
  proofs : Std.HashSet MVarId := {}
  /-- The environment the parts in Lean's notation are read in (a function of the text). -/
  leafEnv : Option Environment := none

/-- **The copy of a name**: every component, a string quoted as Lean quotes a string literal
(`String.quote`, which escapes `"` and `\`) and a number in decimal, joined by `.`. Two different
names never get the same text — the components can be read back one by one, each string from
its opening `"` to the closing one —, unlike `Name.toString`, which does not escape a name with
a component that contains `✝` (`a.«b✝»` and `«a.b✝»` both print as `a.b✝`). -/
def nameKey : Name → String
  | .anonymous => ""
  | .str p s => (if p.isAnonymous then "" else nameKey p ++ ".") ++ s.quote
  | .num p n => (if p.isAnonymous then "" else nameKey p ++ ".") ++ toString n

/-- The copy of a universe level: its normal form (`Level.normalize`), written with every
parameter by its `nameKey`, so that two different normal forms never get the same text. -/
def levelKey : Level → String
  | .zero => "0"
  | .succ u => "(succ " ++ levelKey u ++ ")"
  | .max u v => "(max " ++ levelKey u ++ " " ++ levelKey v ++ ")"
  | .imax u v => "(imax " ++ levelKey u ++ " " ++ levelKey v ++ ")"
  | .param n => "(param " ++ nameKey n ++ ")"
  | .mvar m => "(mvar " ++ nameKey m.name ++ ")"

def levelText (u : Level) : String := levelKey u.normalize

def shapeOf (c : Name) : MetaM (Option MatchShape) := do
  let some m ← matcherOf c | return none
  return some { params := m.params, discrs := m.discrs, alts := m.alts }

/-- The characters of a part shown in Lean's notation, without the brackets ‹ ›. -/
def leafBody (s : String) : String :=
  let cs := s.toList
  if cs.head? == some '‹' && cs.getLast? == some '›' then String.ofList ((cs.drop 1).dropLast) else s

/-- The names a text in Lean's notation mentions that are constants of the environment. -/
partial def leafConstants (env : Environment) (s : String) : Array Name :=
  match Parser.runParserCategory env `term (leafBody s) with
  | .error _ => #[]
  | .ok stx =>
    let rec go (acc : Array Name) : Syntax → Array Name
      | .ident _ _ n _ => if env.contains n then acc.push n else acc
      | .node _ _ args => args.foldl go acc
      | _ => acc
    go #[] stx

/-- **What Lean reads from a part shown in Lean's notation**, at the place `e` of the rebuilt
term (the metavariable that stands for the part): the characters are parsed as a term and
elaborated in the local context of the caller — the variables of the rebuilt term, with the
names the text gives them — against the type the rebuilt term expects there (if it is known),
with no implicit variables bound automatically, and every instance found; a universe nothing
decides is the lowest, as for the rest of the rebuilt term. None if Lean does not read the
characters, or leaves something open. The result depends on the characters, the place in the
rebuilt term and the environment only. -/
def readLeaf (env? : Option Environment) (s : String) (e : Expr) : MetaM (Option Expr) := do
  let act : MetaM (Option Expr) := do
    let stx ← match Parser.runParserCategory (← getEnv) `term (leafBody s) with
      | .ok stx => pure stx
      | .error _ => return none
    let low (x : Expr) : Expr := x.replaceLevel fun | .mvar _ => some .zero | _ => none
    let expected ← do
      let t ← instantiateMVars (← inferType e)
      pure (if t.hasExprMVar then none else some (low t))
    withNewMCtxDepth do
      let r ← Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
        let r ← Elab.Term.elabTermEnsuringType stx expected
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars r
      let r := low (← instantiateMVars r)
      if r.hasMVar || r.hasSorry then return none
      return some r
  let act := (try act catch _ => pure none)
  match env? with
  | some env => withEnv env act
  | none => act

/-- The copy of `e`. `vars`: the variables of the binders above, innermost last. `gaps`: only
for the rebuilt term, whose metavariables are the parts not written in words. -/
partial def toTerm (gaps : Option Gaps) (vars : Array FVarId) (e : Expr) : MetaM FTerm := do
  let e := unannotated e
  if let some g := gaps then
    if let .mvar m := e.getAppFn then
      let r ← getDelayedMVarRoot m
      if let some s := g.leaves[r]? then
        let read ← match ← readLeaf g.leafEnv s e with
          | some x => toTerm none vars x
          | none => pure (.unknown "a part in Lean's notation that Lean does not read back")
        return .leaf s read
      if g.proofs.contains r then return .proof (← toTerm gaps vars (← instantiateMVars (← inferType e)))
      return .unknown "metavariable"
  match e with
  | .bvar _ => return .unknown "loose bound variable"
  | .fvar x =>
    match vars.idxOf? x with
    | some i => return .bvar (vars.size - 1 - i)
    | none => return .unknown "free variable"
  | .mvar _ => return .unknown "metavariable"
  | .sort u => return .sort (levelText u)
  | .const c us => return .const (nameKey c) (us.map levelText) (← shapeOf c)
  | .lit (.natVal n) => return .natLit n
  | .lit (.strVal s) => return .strLit s
  | .proj s i b => return .proj (nameKey s) i (← toTerm gaps vars b)
  | .forallE n t x bi | .lam n t x bi =>
    let ty ← toTerm gaps vars t
    let body ← withLocalDecl n bi t fun fv => toTerm gaps (vars.push fv.fvarId!) (x.instantiate1 fv)
    return if e.isForall then .pi ty body else .lam ty body
  | .letE n t v x _ =>
    let ty ← toTerm gaps vars t
    let val ← toTerm gaps vars v
    let body ← withLetDecl n t v fun fv => toTerm gaps (vars.push fv.fvarId!) (x.instantiate1 fv)
    return .letE ty val body
  | .app .. =>
    let f := unannotated e.getAppFn
    let as := e.getAppArgs
    let head ← toTerm gaps vars f
    let info ← getFunInfoNArgs f as.size
    let mut args : Args := .nil
    for i in (List.range as.size).reverse do
      let w := (info.paramInfo[i]?).all (·.isExplicit)
      args := .cons w (← toTerm gaps vars as[i]!) args
    return .app head args
  | .mdata _ b => toTerm gaps vars b

/-- Characters that are not drawn or change how others are drawn. -/
def invisible (c : Char) : Bool :=
  let v := c.val
  v < 0x20 || v == 0x7f || (0x80 ≤ v && v < 0xa1) || (0x200b ≤ v && v ≤ 0x200f) ||
    (0x2028 ≤ v && v ≤ 0x202e) || (0x2060 ≤ v && v ≤ 0x206f) || v == 0xfeff

/-- **Lean's notation for a part of a proposition shown as it is**, in the local context of
the caller (whose names are the names of the variables). Printed with fixed settings and the
notations of the Lean distribution only, with nothing left out on purpose: deep terms and
proofs are printed in full. Lean's printer writes `⋯` for what it still leaves out (at its
step limit); a text with `⋯`, with more than 600 characters, with the brackets ‹ › or with
characters that are not drawn is not used (none). The front end shows a part with this text;
the check does not rely on it: it reads the characters back (`readLeaf`). -/
def leanNotation (e : Expr) : MetaM (Option String) := do
  let s ← withOptions (fun o => (((o.set `pp.maxSteps (20000 : Nat)).setBool `pp.sanitizeNames false
      ).setBool `pp.deepTerms true).setBool `pp.proofs true) do
    return (← ppExpr e).pretty 1000000
  let s := " ".intercalate ((s.splitOn "\n").map fun l => l.trimAscii.toString)
  if s.length > 600 || s.any (fun c => c == '‹' || c == '›' || c == '⋯' || invisible c) then return none
  return some ("‹" ++ s ++ "›")

/-- A place of the specification (innermost step first) as a place of the generator. -/
def posOf (p : List Nat) : Array Nat := p.reverse.toArray

/-- Walks to the place `path` in the original `a` and the rebuilt `b`, opening binders with the
types of the original, as the comparison does, and with the names of the rebuilt term (the
names the text gives the variables). -/
partial def atPlace {α : Type} (a b : Expr) (path : List Nat) (k : Expr → Expr → MetaM α)
    (none_ : MetaM α) : MetaM α := do
  let a := unannotated a
  let b := unannotated b
  match path with
  | [] => k a b
  | i :: rest =>
    match a, b with
    | .forallE _ t x _, .forallE n t' x' _ | .lam _ t x _, .lam n t' x' _ =>
      if i == 0 then atPlace t t' rest k none_
      else withLocalDeclD n t fun fv => atPlace (x.instantiate1 fv) (x'.instantiate1 fv) rest k none_
    | .letE _ t v x _, .letE n t' v' x' _ =>
      if i == 0 then atPlace t t' rest k none_
      else if i == 1 then atPlace v v' rest k none_
      else withLetDecl n t v fun fv => atPlace (x.instantiate1 fv) (x'.instantiate1 fv) rest k none_
    | .app .., .app .. =>
      let f := unannotated a.getAppFn
      let f' := unannotated b.getAppFn
      if i == 0 then return ← atPlace f f' rest k none_
      -- two different matching functions: the branches are counted after their own fixed arguments
      let j ← match f, f' with
        | .const c _, .const c' _ =>
          if c != c' then
            match ← matcherOf c, ← matcherOf c' with
            | some m, some m' => pure (i + m'.params - m.params)
            | _, _ => pure i
          else pure i
        | _, _ => pure i
      match a.getAppArgs[i - 1]?, b.getAppArgs[j - 1]? with
      | some x, some y => atPlace x y rest k none_
      | _, _ => none_
    | _, _ => none_

/-- Nothing that is open in either term is filled in by the comparison. -/
def hiddenSame (a b : Expr) : MetaM Bool := do
  if stripM a == stripM b then return true
  withNewMCtxDepth do withReducibleAndInstances (isDefEq a b)

/-- Whether the matching functions `f` and `g`, with their hidden arguments, are the same
function of the values looked at and the branches: Lean finds them equal by unfolding. -/
def sameMatcher (f g : Expr) : MetaM Bool :=
  withNewMCtxDepth do withDefault (isDefEq f g)

/-- **Lean's answer to a question of the check.** -/
def answer (a b : Expr) : Ask → MetaM Bool
  | .same p _ _ => atPlace a b (posOf p).toList (fun x y => hiddenSame x y) (pure false)
  | .proves p _ _ => atPlace a b (posOf p).toList (none_ := pure false) fun x y => do
      if !(← isProof x) then return false
      withNewMCtxDepth do isDefEq (← inferType x) (← inferType y)
  | .sameMatch p _ _ => atPlace a b (posOf p).toList (none_ := pure false) fun x y => do
      let f := unannotated x.getAppFn
      let f' := unannotated y.getAppFn
      let .const c _ := f | return false
      let .const c' _ := f' | return false
      let some m ← matcherOf c | return false
      let some m' ← matcherOf c' | return false
      sameMatcher (mkAppN f (x.getAppArgs.extract 0 (m.params + 1)))
        (mkAppN f' (y.getAppArgs.extract 0 (m'.params + 1)))

/-- The kind and place of a question: what its answer is kept under. -/
def askKey : Ask → Nat × List Nat
  | .same p _ _ => (0, p)
  | .sameMatch p _ _ => (1, p)
  | .proves p _ _ => (2, p)

/-- **The comparison of the proposition `a` with the term `b` rebuilt from a text**, by the
check of the specification (`Flowtract.Reading.check`): the first place that differs, or none.
The questions the check puts are answered by Lean and the check is run again until every
question it puts has its answer; the last run decides. -/
def compare (a b : Expr) (gaps : Gaps) : MetaM (Option (Array Nat)) := do
  let ta ← toTerm none #[] a
  let tb ← toTerm (some gaps) #[] b
  let mut known : Std.HashMap (Nat × List Nat) Bool := {}
  for _ in [0:64] do
    let ans (q : Ask) : Bool := known.getD (askKey q) true
    let (d, asked) := Flowtract.Reading.check ans [] ta tb
    let fresh := asked.filter fun q => !known.contains (askKey q)
    if fresh.isEmpty then return d.map posOf
    for q in fresh do
      if !known.contains (askKey q) then
        known := known.insert (askKey q) (← try answer a b q catch _ => pure false)
  return some #[]

end Generator.Readings
