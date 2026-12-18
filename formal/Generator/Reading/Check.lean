import Generator.Reading.Front
import Generator.Reading.Back
import Generator.Pretty

/-!
# A reading is shown only if it leads back to its proposition

`readOne` makes the reading of a proposition and checks it, every time:

1. the text is read back by the grammar of the catalog and gives exactly the logic it was
   written from (`Flowtract.Reading.understand`; that this logic is the only one with this
   text is a theorem, `understand_unique`);
2. that logic — not the one the front end made — and the dictionary are turned into a term
   (`Generator.Reading.proposition`);
3. the term is compared with the proposition (`differs`).

If a step fails, the reading is written once more with more detail: the arguments nobody
writes, brackets around every part, the Lean names, no phrases, and last the part that
fails in Lean's notation. If nothing leads back, there is no reading, and the reason is
given.

## What the comparison allows

Two terms are compared part by part, and are equal if they are the same up to

* the names of bound variables and annotations (`mdata`), which have no meaning in Lean;
* arguments Lean does not write (implicit arguments and instances) and the types of bound
  variables, where the two may differ by unfolding reducible definitions and instances: Lean
  itself takes them for the same;
* two matching functions Lean has made for the same patterns, if Lean finds them equal by
  unfolding their definitions;
* proofs, if Lean finds the propositions they prove equal;
* a part in Lean's notation: the text has to be what the printer writes for the part of the
  proposition at this place. This part is not read; it is counted as such.

Nothing else is allowed: every argument that is written has to be the same term.
-/

open Lean Meta
open Flowtract.Reading (Txt Logic Blocks Grammar Index)

namespace Generator.Readings

/-! ## The comparison -/

structure Compare where
  leaves : Std.HashMap MVarId String
  proofs : Std.HashSet MVarId
  /-- What the printer wrote for the parts of the proposition in Lean's notation. -/
  printed : Std.HashMap Pos (String × String)

abbrev C := ReaderT Compare MetaM

partial def unannotated : Expr → Expr
  | .mdata _ e => unannotated e
  | e => e

def sameLevels (a b : List Level) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => x.isEquiv y

/-- Nothing that is open in either term is filled in by the comparison. -/
def hiddenSame (a b : Expr) : MetaM Bool := do
  if stripM a == stripM b then return true
  withNewMCtxDepth do withReducibleAndInstances (isDefEq a b)

/-- Whether the matching functions `f` and `g`, with their hidden arguments, are the same
function of the values looked at and the branches: Lean finds them equal by unfolding. -/
def sameMatcher (f g : Expr) : MetaM Bool :=
  withNewMCtxDepth do withDefault (isDefEq f g)

/-- The place of the first difference between the proposition `a` and the term `b` made from
the text, or nothing. -/
partial def differs (a b : Expr) (pos : Pos) : C (Option Pos) := do
  let a := unannotated a
  let b := unannotated b
  if let .mvar m := b.getAppFn then
    let m ← getDelayedMVarRoot m
    let ctx ← read
    if let some s := ctx.leaves[m]? then
      return if (ctx.printed[pos]?).any (·.1 == s) then none else some pos
    if ctx.proofs.contains m then
      let ok ← (do
        if !(← isProof a) then return false
        withNewMCtxDepth do isDefEq (← inferType a) (← inferType b))
      return if ok then none else some pos
    return some pos
  match a, b with
  | .forallE n t x _, .forallE _ t' x' _ | .lam n t x _, .lam _ t' x' _ =>
    if let some p ← differs t t' (pos.push 0) then
      if !(← hiddenSame t t') || (← hasLeaf t') then return some p
    withLocalDeclD n t fun fv => differs (x.instantiate1 fv) (x'.instantiate1 fv) (pos.push 1)
  | .letE n t v x _, .letE _ t' v' x' _ =>
    if !(← hiddenSame t t') then return some (pos.push 0)
    if let some p ← differs v v' (pos.push 1) then return some p
    withLetDecl n t v fun fv => differs (x.instantiate1 fv) (x'.instantiate1 fv) (pos.push 2)
  | .app .., .app .. | .const .., .const .. =>
    let f := unannotated a.getAppFn
    let f' := unannotated b.getAppFn
    let as := a.getAppArgs
    let bs := b.getAppArgs
    match f, f' with
    | .const c us, .const c' us' =>
      if c != c' then
        let some m ← matcherOf c | return some pos
        let some m' ← matcherOf c' | return some pos
        let n := m.discrs + m.alts
        if m.discrs != m'.discrs || as.size != m.params + 1 + n || bs.size != m'.params + 1 + n then return some pos
        if !(← sameMatcher (mkAppN f (as.extract 0 (m.params + 1))) (mkAppN f' (bs.extract 0 (m'.params + 1)))) then
          return some pos
        for i in [0:n] do
          if let some q ← differs as[m.params + 1 + i]! bs[m'.params + 1 + i]! (pos.push (m.params + 2 + i)) then return some q
        return none
      if as.size != bs.size then return some pos
      if !sameLevels us us' then return some pos
    | _, _ =>
      if as.size != bs.size then return some pos
      if let some p ← differs f f' (pos.push 0) then return some p
    let info ← getFunInfoNArgs f as.size
    for i in [0:as.size] do
      let p := pos.push (i + 1)
      if (info.paramInfo[i]?).all (·.isExplicit) then
        if let some q ← differs as[i]! bs[i]! p then return some q
      else if !(← hiddenSame as[i]! bs[i]!) then return some pos
    return none
  | .sort u, .sort v => return if u.isEquiv v then none else some pos
  | .lit x, .lit y => return if x == y then none else some pos
  | .fvar x, .fvar y => return if x == y then none else some pos
  | _, _ => return if a == b then none else some pos
where
  hasLeaf (e : Expr) : C Bool := do
    for m in (← getMVars e) do
      if (← read).leaves.contains (← getDelayedMVarRoot m) then return true
    return false

/-! ## One reading -/

deriving instance BEq for Flowtract.Reading.Tree, Flowtract.Reading.Kids
deriving instance BEq for Logic, Flowtract.Reading.Logics

/-- How much of a proposition is in words. -/
inductive Extent where
  | full | part | none
  deriving BEq, Inhabited

structure Reading where
  blocks : Array ABlock := #[]
  logic : Option Logic := none
  text : Txt := []
  binders : Array Binder := #[]
  /-- The parts in Lean's notation, with the reason. -/
  unread : Array (Pos × String × String) := #[]
  extent : Extent := .none
  /-- Why there is no reading, or what was wrong before the way back succeeded. -/
  reasons : Array String := #[]
  level : Nat := 0
  attempts : Nat := 0
  deriving Inhabited

/-- What serves a whole catalog. -/
structure Catalog where
  vocabulary : Vocabulary
  grammar : Grammar
  index : Index grammar

def Vocabulary.grammar (v : Vocabulary) : Option Grammar :=
  let phrases := v.entries.foldl (init := (#[], ({} : Std.HashSet String))) fun (out, seen) e =>
    let k := ruleKey e.rule
    if seen.contains k then (out, seen) else (out.push e.rule, seen.insert k)
  Grammar.make Flowtract.Reading.Ja.rules phrases.1.toList
    (fun cs => v.ofShown.contains (String.ofList cs)) (fun cs => v.fields.contains (String.ofList cs))

def showPos (p : Pos) : String := ".".intercalate (p.toList.map toString)

/-- The term at a place, with its free `bvar`s. -/
def termAt (e : Expr) (p : Pos) : Option Expr :=
  p.foldl (init := some e) fun e? i => do
    match unannotated (← e?) with
    | .forallE _ t b _ | .lam _ t b _ => if i == 0 then some t else if i == 1 then some b else none
    | .letE _ t v b _ => if i == 0 then some t else if i == 1 then some v else if i == 2 then some b else none
    | e@(.app ..) => if i == 0 then some e.getAppFn else (e.getAppArgs)[i - 1]?
    | _ => none

/-- The nearest place at or above `p` with an application whose hidden arguments, or whose
number type, can be written. -/
def explicitAt (e : Expr) (p : Pos) (done : Std.HashSet Pos) : Option Pos := Id.run do
  let mut p := p
  repeat
    if let some x := termAt e p then
      let x := unannotated x
      if (x.isApp || x.isConst || x.isForall) && !done.contains p then return some p
    if p.isEmpty then return none
    p := p.pop
  return none

/-- The smallest part of a line whose text is not read back to one structure, for the report
of why a reading failed. `scope`: every name of the reading. -/
partial def culprit (cat : Catalog) (scope : List Txt) (a : A) : Option A := do
  match a with
  | .tok .. => none
  | .node r _ _ ks =>
    if let some c := ks.findSome? (culprit cat scope) then return c
    let text := a.tree.text
    match (Flowtract.Reading.parse cat.index (text.length + 1) scope r.cat text {}).1 with
    | ⟨.one _, _⟩ => none
    | ⟨.none, _⟩ => some a
    | ⟨.unsure, _⟩ => some a

partial def lineTrees (bs : Array ABlock) : Array A :=
  bs.flatMap fun | .mk _ h ks => #[h] ++ lineTrees ks

inductive Outcome where
  | ok
  | differs (p : Pos)
  /-- A part of the text has more than one structure. -/
  | unclear (a : A)
  /-- An argument of this definition is not written and cannot be found. -/
  | open_ (c : Name)
  | failed (reason : String)

/-- Steps 1 to 3 for the blocks of a front end. -/
def roundTrip (cat : Catalog) (e : Expr) (blocks : Array ABlock) (st : State) : MetaM (Outcome × Option Logic × Txt) := do
  let bs := blocksOf blocks.toList
  let text := bs.text
  let some made := bs.logic | return (.failed "the lines do not make a statement", none, text)
  let some l := Flowtract.Reading.understand cat.index text
    | let scope := st.binders.toList.map (·.name.toList)
      match (lineTrees blocks).findSome? (culprit cat scope) with
      | some a => return (.unclear a, none, text)
      | none => return (.failed "the text cannot be read back to one structure", none, text)
  if l != made then return (.failed "the text is read back to another structure", none, text)
  try
    let b ← proposition cat.vocabulary l
    if let some c := b.open_ then return (.open_ c, some l, text)
    -- a universe nothing decides is the lowest
    let t := (← instantiateMVars b.term).replaceLevel fun | .mvar _ => some .zero | _ => none
    match ← (differs e t #[]).run { leaves := b.leaves, proofs := b.proofs, printed := st.leaves } with
    | none => return (.ok, some l, text)
    | some p => return (.differs p, some l, text)
  catch ex =>
    return (.failed (← ex.toMessageData.toString), some l, text)

/-- The nouns that stand for their type somewhere in the trees. -/
partial def writtenNouns (v : Vocabulary) (ts : List A) : List String :=
  ts.flatMap fun
    | .tok .. => []
    | .node r _ p ks =>
      (if p.isSome && ks.isEmpty && v.nouns.contains (String.ofList r.head) then [String.ofList r.head] else []) ++
        writtenNouns v ks.toList

partial def blockTrees : ABlock → List A
  | .mk _ h ks => h :: ks.toList.flatMap blockTrees

/-- How often a reading is written again. -/
def attemptLimit : Nat := 24

/-- The reading of a proposition (or of a definition, `isDef`). -/
def readOne (cat : Catalog) (declaration : Name) (e : Expr) (isDef : Bool := false) : MetaM Reading := do
  let e := stripM e
  let avoid : Std.HashSet String := e.getUsedConstants.foldl (init := {}) fun s c =>
    match cat.vocabulary.shown[c]? with | some t => s.insert t | none => s
  let front (cfg : Config) : MetaM (Array ABlock × State) := do
    let act : M (Array ABlock) := if isDef then definition e #[] #[] else stmt e #[]
    (act.run cfg).run {}
  let next (cfg : Config) : Config := { cfg with level := cfg.level + 1, explicit := {}, unread := {}, bracket := {} }
  let mut cfg : Config := { vocabulary := cat.vocabulary, declaration, avoid }
  let mut reasons : Array String := #[]
  let mut n := 0
  while n < attemptLimit do
    n := n + 1
    let made ← try
        let (b1, s1) ← front { cfg with nouns := {} }
        -- words that are written as a type are the name of no variable
        let nouns := writtenNouns cat.vocabulary (b1.toList.flatMap blockTrees)
          |>.foldl (fun m s => m.insert s 2) s1.mostNouns
        pure (Except.ok (← front { cfg with nouns }))
      catch ex => pure (.error (← ex.toMessageData.toString))
    match made with
    | .error m =>
      reasons := reasons.push m
      if cfg.level ≥ 3 then break
      cfg := next cfg
    | .ok (blocks, st) =>
      let (o, l, text) ← roundTrip cat e blocks st
      match o with
      | .ok =>
        let unread := (st.leaves.toArray.map fun (p, s, w) => (p, s, w)).qsort fun a b => showPos a.1 < showPos b.1
        let whole := unread.any fun u => u.1.isEmpty
        return { blocks, logic := l, text, binders := st.binders, unread, reasons, level := cfg.level, attempts := n
                 extent := if whole then .none else if unread.isEmpty then .full else .part }
      | .differs p =>
        reasons := reasons.push s!"differs at {showPos p}"
        if let some q := explicitAt e p cfg.explicit then
          if cfg.explicit.size < 8 && p.size ≤ q.size + 2 then
            cfg := { cfg with explicit := cfg.explicit.insert q }
            continue
        if cfg.unread.contains p || cfg.unread.size ≥ 6 then
          if cfg.level ≥ 3 then break
          cfg := next cfg
        else cfg := { cfg with unread := cfg.unread.insert p }
      | .unclear a =>
        reasons := reasons.push s!"more than one structure, or none: {String.ofList a.tree.text}"
        let ps : Array Pos := match a with
          | .node _ _ _ ks => ks.filterMap fun | .node _ p _ _ => some p | _ => none
          | _ => #[]
        if ps.any (!cfg.bracket.contains ·) then
          cfg := { cfg with bracket := ps.foldl (·.insert ·) cfg.bracket }
        else
          if cfg.level ≥ 3 then break
          cfg := next cfg
      | .open_ c =>
        reasons := reasons.push s!"an argument of {c} is not written and cannot be found"
        if !cfg.inFull.contains c then cfg := { cfg with inFull := cfg.inFull.insert c }
        else
          if cfg.level ≥ 3 then break
          cfg := next cfg
      | .failed m =>
        reasons := reasons.push m
        if cfg.level ≥ 3 then break
        cfg := next cfg
  return { reasons, attempts := n, extent := .none }

/-! ## The environment of the readings -/

/-- The project with the tables of the Lean distribution for printing, classes and instances. -/
def prepare (core env : Environment) : Environment :=
  let env := withClasses (graft core env)
  let env := instanceExtension.ext.setState env (instanceExtension.ext.getState core)
  Meta.defaultInstanceExtension.toEnvExtension.modifyState (log := .unlogged) env fun ps =>
    { ps with state := (Meta.defaultInstanceExtension.toEnvExtension.getState core).state }

end Generator.Readings
