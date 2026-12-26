import Generator.Reading.Front
import Generator.Reading.Back
import Generator.Reading.Export
import Generator.Pretty

/-!
# A reading is shown only if it leads back to its proposition

`readOne` makes the reading of a proposition and checks it, every time:

1. the text is read back by the grammar of the catalog and gives exactly the logic it was
   written from (`Flowtract.Reading.understand`; that this logic is the only one with this
   text is a theorem, `understand_unique`);
2. that logic — not the one the front end made — and the dictionary are turned into a term
   (`Generator.Reading.proposition`);
3. the term is compared with the proposition, by the check of the specification
   (`Flowtract.Reading.check`, run by `compare`; its soundness is `Flowtract.Reading.check_sound`).

If a step fails, the reading is written once more with more detail: the arguments nobody
writes, brackets around every part, no words at the one place, or for the one variable, where
they could be read in two ways, the Lean names, no phrases at all, and last the part that
fails in Lean's notation. If nothing leads back, there is no reading, and the reason is
given.

## What the comparison allows

Two terms are compared part by part, and are equal if they are the same up to

* the names of bound variables and annotations (`mdata`), which have no meaning in Lean;
* arguments Lean does not write (implicit arguments and instances), where the two may differ
  by unfolding reducible definitions and instances: Lean itself takes them for the same;
* two matching functions Lean has made for the same patterns, if Lean finds them equal by
  unfolding their definitions;
* proofs, if Lean finds the propositions they prove equal;
* a part in Lean's notation: its characters are read back by Lean's elaborator at their place
  in the rebuilt term, and the part of the proposition has to be exactly the term Lean read.
  This part is not read in words; it is counted as such.

The types of the variables of ∀, ∃, `fun` and `let` are compared as terms, like everything
written. Nothing else is allowed: every argument that is written has to be the same term. A
number whose type nothing but Lean's default decides is written with its type
(`Outcome.untypedNumber`).
-/

open Lean Meta
open Flowtract.Reading (Txt Logic Blocks Grammar Index)

namespace Generator.Readings

/-! ## The comparison

The comparison is `Flowtract.Reading.check`, a definition of the specification whose soundness
is a theorem (`Flowtract.Reading.check_sound`, `written_eq`, `readback_sound`); it is run on the
copies of the two terms by `compare` (`Generator/Reading/Export.lean`). -/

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
  /-- The columns shown by name (`State.columnsShown`). -/
  columns : Array (Pos × String × Nat × String) := #[]
  /-- The variables whose `reading_rows` gave a name that is shown. -/
  namedUsed : Std.HashSet String := {}
  /-- The parts in Lean's notation, with the reason. -/
  unread : Array (Pos × String × String) := #[]
  extent : Extent := .none
  /-- Why there is no reading, or what was wrong before the way back succeeded. -/
  reasons : Array String := #[]
  level : Nat := 0
  attempts : Nat := 0
  /-- No reading was made because a limit on the work was reached, not because one was wrong. -/
  limited : Bool := false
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

/-- What the search for the part that cannot be read back keeps: the parts already looked at (an entry of the table
carries its own proof, so what an earlier part or an earlier attempt found serves as well), and the work done. -/
structure Search (G : Grammar) where
  tab : Flowtract.Reading.Tab G := {}
  work : Nat := 0

/-- One part looked at, with the table of the search: whether it has one structure, and the work it took. What was
found by a look that ended at `workLimit` is not kept: it says nothing about the parts. -/
def lookAt (cat : Catalog) (scope : List Txt) (c : Flowtract.Reading.Cat) (text : Txt) :
    StateM (Search cat.grammar) (Bool × Nat) := do
  let s ← get
  let (found, tab) := Flowtract.Reading.parse cat.index (text.length + 1) scope c text { s.tab with work := 0 }
  set { tab := if tab.work > Flowtract.Reading.workLimit then s.tab else tab, work := s.work + tab.work : Search cat.grammar }
  return (found.1 matches .one _, tab.work)

/-- The smallest part of a line whose text is not read back to one structure, for the report
of why a reading failed. `scope`: every name of the reading. Beyond `workLimit` the search
ends (`none`), however many parts are left. -/
partial def culprit (cat : Catalog) (scope : List Txt) (a : A) : StateM (Search cat.grammar) (Option A) := do
  match a with
  | .tok .. => return none
  | .node r _ _ ks =>
    for k in ks do
      if let some c ← culprit cat scope k then return some c
      if (← get).work > Flowtract.Reading.workLimit then return none
    let (one, _) ← lookAt cat scope r.cat a.tree.text
    return if one then none else some a

partial def lineTrees (bs : Array ABlock) : Array A :=
  bs.flatMap fun | .mk _ h ks => #[h] ++ lineTrees ks

/-- The places of the phrases in a part, the outermost first. -/
partial def phrasePlaces : A → Array Pos
  | .tok .. => #[]
  | .node _ p n ks => (if n.isSome then #[p] else #[]) ++ ks.flatMap phrasePlaces

/-- The names of variables that stand in a part. -/
partial def nameTexts : A → Array String
  | .tok k s _ => if k matches .var | .name then #[s] else #[]
  | .node _ _ _ ks => ks.flatMap nameTexts

inductive Outcome where
  | ok
  | differs (p : Pos)
  /-- A part of the text has more than one structure. -/
  | unclear (a : A)
  /-- An argument of this definition is not written and cannot be found. -/
  | open_ (c : Name)
  /-- The type of a number is not decided by the rest of the text: Lean's default would decide
  it, which the text does not say. -/
  | untypedNumber (values : Array Nat)
  | failed (reason : String)
  /-- The text needs more work to be read back than a reading may take. -/
  | tooLong

/-- Steps 1 to 3 for the blocks of a front end. -/
def roundTrip (cat : Catalog) (e : Expr) (blocks : Array ABlock) (st : State)
    (search : IO.Ref (Flowtract.Reading.Tab cat.grammar)) : MetaM (Outcome × Option Logic × Txt) := do
  let bs := blocksOf blocks.toList
  let text := bs.text
  let some made := bs.logic | return (.failed "the lines do not make a statement", none, text)
  let some l := Flowtract.Reading.understand cat.index text
    | let scope := st.binders.toList.map (·.name.toList)
      -- a line that needs more work than a reading may take: its parts are not looked at one by one
      let (heavy, s) := ((lineTrees blocks).anyM fun a =>
        return (← lookAt cat scope .line a.tree.text).2 > Flowtract.Reading.workLimit : StateM (Search cat.grammar) Bool).run
          { tab := ← search.get }
      if heavy then return (.tooLong, none, text)
      let (at_, s) := (do
        for a in lineTrees blocks do
          if let some c ← culprit cat scope a then return some c
          if (← get).work > Flowtract.Reading.workLimit then return none
        return none : StateM (Search cat.grammar) (Option A)).run { s with work := 0 }
      search.set s.tab
      match at_ with
      | some a => return (.unclear a, none, text)
      | none =>
        if s.work > Flowtract.Reading.workLimit then return (.tooLong, none, text)
        return (.failed "the text cannot be read back to one structure", none, text)
  if l != made then return (.failed "the text is read back to another structure", none, text)
  try
    let b ← proposition cat.vocabulary l
    if let some c := b.open_ then return (.open_ c, some l, text)
    if !b.defaulted.isEmpty then return (.untypedNumber b.defaulted, some l, text)
    -- a universe nothing decides is the lowest
    let t := (← instantiateMVars b.term).replaceLevel fun | .mvar _ => some .zero | _ => none
    -- the parts in Lean's notation are read with the instances of the modules of the constants
    -- the text names: an environment that depends on the text only
    let leafEnv ← if b.leaves.isEmpty then pure none else do
      let env ← getEnv
      let cs := b.leaves.fold (init := t.getUsedConstants) fun acc _ s => acc ++ leafConstants env s
      pure (some (← instances env (modulesOf env cs)))
    match ← compare e t { leaves := b.leaves, proofs := b.proofs, leafEnv } with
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

/-- What a reader is told where a limit on the work was reached. -/
def overLimit : String := "計算の量が上限に達したので、日本語の読み下しを示さない。Lean の原文を見る"

/-- At how many places of a reading the words are left out because they could be read in two ways.
Beyond it the words are left out everywhere. -/
def plainLimit : Nat := 8

/-- How often a reading is written again. -/
def attemptLimit : Nat := 24

/-- Work one attempt at a reading may take. Every attempt has a budget of its own, counted from its
start: what an earlier attempt, an earlier reading or the instances an earlier reading prepared
(`instances`) took is not charged to it. -/
def attemptBudget : Nat := partBudget

/-- `act` with a budget of its own (`attemptBudget`). An attempt that runs out of it, or ends with
any other error, is an attempt that failed (its message). -/
def withBudget {α : Type} (act : MetaM α) : MetaM (Except String α) := do
  match ← bounded act attemptBudget with
  | .ok a => return .ok a
  -- the limit's message, without Lean's advice on raising it
  | .error (m, limit) => return .error (if limit then ((m.splitOn "\n").headD m) else m)

/-- The reading of a proposition (or of a definition, `isDef`). -/
def readOne (cat : Catalog) (declaration : Name) (e : Expr) (isDef : Bool := false) : MetaM Reading := do
  let e := stripM e
  -- what a computed database holds has no declared columns: no table is known, on the way out and back
  let cat := if ← equatesDatabases e then
    { cat with vocabulary := { cat.vocabulary with schemas := [], schemaSources := [], targets := [] } } else cat
  let avoid : Std.HashSet String := e.getUsedConstants.foldl (init := {}) fun s c =>
    match cat.vocabulary.shown[c]? with | some t => s.insert t | none => s
  let front (cfg : Config) : MetaM (Array ABlock × State) := do
    let act : M (Array ABlock) := if isDef then definition e #[] #[] else stmt e #[]
    (act.run cfg).run {}
  let search ← IO.mkRef {}
  -- an attempt can change nothing in the text (the part that differs cannot be written otherwise). The answer depends on the
  -- text, the structure it was written from and the proposition alone, so that such a text is checked once
  let checked ← IO.mkRef ({} : Std.HashMap String (Option Logic × Outcome × Option Logic × Txt))
  let checkOnce (blocks : Array ABlock) (st : State) : MetaM (Outcome × Option Logic × Txt) := do
    let bs := blocksOf blocks.toList
    let key := String.ofList bs.text
    if let some (made, r) := (← checked.get)[key]? then
      if made == bs.logic then return r
    let r ← roundTrip cat e blocks st search
    -- (which part cannot be read back is asked of the parts of this attempt)
    unless r.1 matches .unclear _ do checked.modify (·.insert key (bs.logic, r))
    return r
  let next (cfg : Config) : Config := { cfg with level := cfg.level + 1, explicit := {}, bracket := {} }
  let mut cfg : Config := { vocabulary := cat.vocabulary, declaration, avoid }
  let mut reasons : Array String := #[]
  let mut n := 0
  while n < attemptLimit do
    n := n + 1
    -- one attempt: the front end writes the reading, the round trip checks it
    let cfg0 := cfg
    let tried ← withBudget do
      let made ← try
          let (b1, s1) ← front { cfg0 with nouns := {} }
          -- words that are written as a type are the name of no variable
          let nouns := writtenNouns cat.vocabulary (b1.toList.flatMap blockTrees)
            |>.foldl (fun m s => m.insert s 2) s1.mostNouns
          pure (Except.ok (← front { cfg0 with nouns, namedRows := some s1.namedUsed }))
        catch ex => pure (.error (← ex.toMessageData.toString))
      match made with
      | .error m => return Except.error m
      | .ok (blocks, st) => return .ok (blocks, st, ← checkOnce blocks st)
    match tried.bind id with
    | .error m =>
      reasons := reasons.push m
      -- an attempt that used up its budget is the last. Of the 7,390 declarations read for the whole specification
      -- none came to a reading after one
      if tried matches .error _ then
        return { reasons := reasons.push overLimit, attempts := n, extent := .none, limited := true }
      if cfg.level ≥ 2 then break
      cfg := next cfg
    | .ok (blocks, st, (o, l, text)) =>
      match o with
      | .ok =>
        let unread := (st.leaves.toArray.map fun (p, s, w) => (p, s, w)).qsort fun a b => showPos a.1 < showPos b.1
        let whole := unread.any fun u => u.1.isEmpty
        return { blocks, logic := l, text, binders := st.binders, columns := st.columnsShown, namedUsed := st.namedUsed, unread, reasons, level := cfg.level, attempts := n
                 extent := if whole then .none else if unread.isEmpty then .full else .part }
      | .differs p =>
        reasons := reasons.push s!"differs at {showPos p}"
        -- the arguments nobody wrote are shown at one place more, in the ordinary reading only: in the plainer readings
        -- this never helped, over the whole specification, where it had not helped here
        if cfg.level == 0 && cfg.explicit.size < 8 then
          if let some q := explicitAt e p cfg.explicit then
            if p.size ≤ q.size + 2 then
              cfg := { cfg with explicit := cfg.explicit.insert q }
              continue
        if cfg.level ≥ 2 then break
        cfg := next cfg
      | .unclear a =>
        reasons := reasons.push s!"more than one structure, or none: {String.ofList a.tree.text}"
        let ps : Array Pos := match a with
          | .node _ _ _ ks => ks.filterMap fun | .node _ p _ _ => some p | _ => none
          | _ => #[]
        if ps.any (!cfg.bracket.contains ·) then
          cfg := { cfg with bracket := ps.foldl (·.insert ·) cfg.bracket }
        -- brackets do not help: the words of this one part are left out, and the others stay
        else match (phrasePlaces a).find? (!cfg.plain.contains ·) with
        | some p =>
          if cfg.plain.size < plainLimit && cfg.level < 2 then
            cfg := { cfg with plain := cfg.plain.insert p }
          else
            if cfg.level ≥ 2 then break
            cfg := next cfg
        | none =>
          -- no words of a phrase: the words that name a variable, the longest first
          let names := (nameTexts a).filter fun s =>
            !cfg.unnamed.contains s && st.binders.any fun b => b.name == s && b.original != s
          let longest := names.foldl (fun m s => if m.any (·.length ≥ s.length) then m else some s) none
          match longest with
          | some s =>
            if cfg.unnamed.size < plainLimit && cfg.level < 1 then cfg := { cfg with unnamed := cfg.unnamed.insert s }
            else
              if cfg.level ≥ 2 then break
              cfg := next cfg
          | none =>
            if cfg.level ≥ 2 then break
            cfg := next cfg
      | .untypedNumber vs =>
        reasons := reasons.push s!"a number whose type the rest of the text does not decide: {vs}"
        if vs.any (!cfg.typedNumbers.contains ·) then
          cfg := { cfg with typedNumbers := vs.foldl (·.insert ·) cfg.typedNumbers }
        else
          if cfg.level ≥ 2 then break
          cfg := next cfg
      | .open_ c =>
        reasons := reasons.push s!"an argument of {c} is not written and cannot be found"
        if !cfg.inFull.contains c then cfg := { cfg with inFull := cfg.inFull.insert c }
        else
          if cfg.level ≥ 2 then break
          cfg := next cfg
      | .tooLong =>
        -- every further attempt writes a longer text
        return { reasons := #["the text is too long to be read back (Flowtract.Reading.workLimit)", overLimit]
                 attempts := n, extent := .none, limited := true }
      | .failed m =>
        reasons := reasons.push m
        -- the positions say what the names of columns do not: they are tried first
        if cfg.columns && !st.columnsShown.isEmpty then
          cfg := { cfg with columns := false }
          continue
        if cfg.level ≥ 2 then break
        cfg := next cfg
  return { reasons, attempts := n, extent := .none }

/-! ## The environment of the readings -/

/-- The project with the tables of the Lean distribution for printing, reading Lean's notation,
classes and instances. -/
def prepare (core env : Environment) : Environment :=
  let env := withClasses (graft core env)
  -- the macros and elaborators of the distribution read a part shown in Lean's notation
  let env := Elab.macroAttribute.ext.ext.setState env (Elab.macroAttribute.ext.ext.getState core)
  let env := Elab.Term.termElabAttribute.ext.ext.setState env (Elab.Term.termElabAttribute.ext.ext.getState core)
  let env := instanceExtension.ext.setState env (instanceExtension.ext.getState core)
  Meta.defaultInstanceExtension.toEnvExtension.modifyState (log := .unlogged) env fun ps =>
    { ps with state := (Meta.defaultInstanceExtension.toEnvExtension.getState core).state }

end Generator.Readings
