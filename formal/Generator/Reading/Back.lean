import Generator.Reading.Columns

/-!
# From the logic of a text back to a Lean term

`Back.proposition` is a function of two things: the logic that was read from the characters
of a reading (`Flowtract.Reading.understand`), and the dictionary of the catalog. **It is not
given the proposition the reading is about**, nor anything made from it. What the text does
not say — implicit arguments, instances, the type of a variable that follows from a list or a
pattern — is found by Lean's unification and instance resolution from what it says; what
cannot be found is an error.

Where more than one term fits the words, the choice is fixed by the dictionary:

* a phrase with the words of several operations (the sum of natural numbers and of integers)
  stands for the first one, in the order of the dictionary, that fits the types;
* a number whose type nothing decides is a natural number;
* a case distinction stands for the first matching function with these patterns;
* the instances are those of the Lean distribution and of the modules that declare the
  definitions the text names, with the modules these import (`instances`), so that a module
  loaded for something else changes nothing.

If such a choice is not the one of the proposition, the comparison (`Generator.Reading.Check`)
fails and the reading is written with more detail or not at all.
-/

open Lean Meta
open Flowtract.Reading (Cat Tree Kids Logic Logics Txt)

namespace Generator.Readings

/-! ## The instances a text may use -/

/-- The modules outside the distribution that declare the constants, with their imports. -/
partial def modulesOf (env : Environment) (cs : Array Name) : Std.HashSet Nat := Id.run do
  let names := env.header.moduleNames
  let outside (i : Nat) : Bool := let m := names[i]!; !(m.getRoot == `Init || m.getRoot == `Std)
  let mut seen : Std.HashSet Nat := {}
  let mut todo : Array Nat := #[]
  for c in cs do
    if let some i := env.getModuleIdxFor? c then todo := todo.push i.toNat
  while !todo.isEmpty do
    let i := todo.back!
    todo := todo.pop
    if seen.contains i || !outside i then continue
    seen := seen.insert i
    for imp in env.header.moduleData[i]!.imports do
      if let some j := env.getModuleIdx? imp.module then todo := todo.push j.toNat
  return seen

private unsafe def sameObjectImpl {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

/-- Whether `a` and `b` are one object in memory. True only for one object; false says nothing.
Used only to key a cache, which keeps the objects it compares alive. -/
@[implemented_by sameObjectImpl]
opaque sameObject {α : Type} (a b : α) : Bool

/-- The instances computed for a set of modules (`instances`), with what they were computed
from: the header of the environment (its imported modules, so its project) and the instances
the environment had before. -/
structure InstanceCacheEntry where
  header : EnvironmentHeader
  base : Meta.Instances
  out : Meta.Instances

/-- Computed instances, by the set of modules. An entry is used only for an environment with
the same header object and the same instances before (`sameObject`), so that two projects, or
two environments of one project, are never mixed; the entry keeps both objects alive. It is emptied when it is full
(`instanceCacheSize`): what it would have held is computed again. -/
initialize instanceCache : IO.Ref (Std.HashMap (Array Nat) InstanceCacheEntry) ← IO.mkRef {}

/-- How many sets of modules the instances are kept for: an entry can take about a megabyte, and a large project has
thousands of sets. -/
def instanceCacheSize : Nat := 128

/-- `env` with the instances of the distribution (`env` has them already) and of `mods`. The
result depends on `env` — its imported modules, its instances, the rest of it, so on the
project being read — and on `mods`; the cache gives the same result as computing it. -/
def instances (env : Environment) (mods : Std.HashSet Nat) : IO Environment := do
  -- a module without an instance changes nothing
  let key := (mods.toArray.filter fun i => !(instanceExtension.ext.getModuleEntries env (i : Nat)).isEmpty).qsort (· < ·)
  let base := instanceExtension.getState env
  if let some c := (← instanceCache.get)[key]? then
    if sameObject c.header env.header && sameObject c.base base then
      return instanceExtension.modifyState env fun _ => c.out
  let mut out := env
  for i in key do
    let es := instanceExtension.ext.getModuleEntries env (i : Nat)
    out := instanceExtension.modifyState out fun st => es.foldl (init := st) fun st e => match e with
      | .global a => addInstanceEntry st a
      | .scoped .. => st
  instanceCache.modify fun m => (if m.size < instanceCacheSize then m else {}).insert key { header := env.header, base, out := instanceExtension.getState out }
  return out

/-- Every class of the loaded modules is known as a class. -/
def withClasses (env : Environment) : Environment := Id.run do
  let mut out := env
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.getRoot == `Init || m.getRoot == `Std then continue
    for e in classExtension.getModuleEntries env (i : Nat) do
      out := classExtension.toEnvExtension.modifyState (log := .unlogged) out fun st =>
        { st with state := (st.state.1, st.state.2.addEntry e) }
  return out

/-! ## The state -/

structure Scope where
  vocabulary : Vocabulary
  vars : List (Txt × Expr) := []
  /-- What the text has said of tables and rows up to here (`Fact`). -/
  facts : List Fact := []
  /-- The list the next function is applied to the elements of. -/
  elements : Option Expr := none

structure BState where
  /-- Instances to find: filled in when the types are known. -/
  pending : Array MVarId := #[]
  /-- Types of numbers that nothing has decided yet. -/
  numerals : Array (MVarId × Nat) := #[]
  /-- Parts in Lean's notation. -/
  leaves : Std.HashMap MVarId String := {}
  proofs : Std.HashSet MVarId := {}
  open_ : Option Name := none
  /-- The numbers whose type was decided by nothing but the default (natural numbers). -/
  defaulted : Array Nat := #[]

abbrev B := ReaderT Scope (StateRefT BState MetaM)

def refuse {α : Type} (s : String) : B α := throwError s

def kidList : Kids → List Tree
  | .nil => []
  | .cons t ks => t :: kidList ks

def logicList : Logics → List Logic
  | .nil => []
  | .cons l r => l :: logicList r

def str (cs : Txt) : String := String.ofList cs

def Tree.named (t : Tree) : String × List Tree :=
  match t with
  | .node r ks => (r.id, kidList ks)
  | .tok .. => ("", [])

/-- Elements of `x`, `x、y` in the form `one` / `more`. -/
partial def elements (t : Tree) : B (List Tree) := do
  match Tree.named t with
  | ("one", [a]) | ("oneBinder", [a]) | ("oneChange", [a]) | ("oneBranch", [a]) => return [a]
  | ("more", [a, r]) | ("moreBinders", [a, r]) | ("moreChanges", [a, r]) | ("moreBranches", [a, r]) =>
    return a :: (← elements r)
  | _ => refuse "a list of parts of an unknown form"

/-- Types that agree up to definitions that are unfolded without being asked, else up to
unfolding at all. Only types are compared here; the terms are compared with the proposition. -/
def agree (a b : Expr) : MetaM Bool := do
  if ← withReducible (isDefEq a b) then return true
  isDefEq a b

def expect (e : Expr) (ty : Option Expr) : B Expr := do
  if let some ty := ty then
    let t ← inferType e
    if !(← agree t ty) then throwError "a part whose type does not fit its place: {e} : {t}, not {ty}"
  return e

/-- Fills in the instances whose types are known. `last`: numbers without a type are natural
numbers now. -/
partial def settle (last : Bool) : B Unit := do
  let mut again := true
  while again do
    again := false
    let mut left := #[]
    for m in (← get).pending do
      if ← m.isAssigned then again := true; continue
      let done ← m.withContext do
        let ty ← instantiateMVars (← m.getType)
        -- a type Lean finds from the others (an `outParam`) may still be open here
        let some i ← (do try synthInstance? ty catch _ => pure none) | return false
        if !(← isDefEq ty (← inferType i)) then return false
        m.assign i
        return true
      if done then again := true else left := left.push m
    modify fun st => { st with pending := left }
    if !again && last then
      -- as Lean does: one number at a time takes the default, and the others may then be
      -- decided by it
      let mut open_ := #[]
      for (m, n) in (← get).numerals do
        if let .mvar m ← instantiateMVars (.mvar m) then
          if again then open_ := open_.push (m, n)
          else
            m.assign (.const ``Nat [])
            modify fun st => { st with defaulted := st.defaulted.push n }
            again := true
      modify fun st => { st with numerals := open_ }

def getRoot (m : MVarId) : MetaM MVarId := return (← getDelayedMVarRoot m)

/-- The value of a text in quotation marks. -/
partial def unquote (cs : Txt) : Option String := do
  let rec go (cs : List Char) (acc : String) : Option String :=
    match cs with
    | ['"'] => some acc
    | '\\' :: 'n' :: r => go r (acc.push '\n')
    | '\\' :: 'u' :: '{' :: r =>
      let h := r.takeWhile (· != '}')
      let v := h.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
      if h.isEmpty then none else go ((r.drop h.length).drop 1) (acc.push (Char.ofNat v))
    | '\\' :: c :: r => if c == '"' || c == '\\' then go r (acc.push c) else none
    | '"' :: _ => none
    | c :: r => go r (acc.push c)
    | [] => none
  match cs with
  | '"' :: r => go r ""
  | _ => none

/-- Tries one of several meanings; the reason is kept for the report. It stays a message (which carries its own
context) and is written out only by who reports it: most tries fail, their reasons hold whole terms, and all but the
last are thrown away. Writing them out here took most of the time and of the budget of the readings. -/
def attempt {α : Type} (act : B α) : B (Except MessageData α) := do
  let s ← (Meta.saveState : MetaM Meta.SavedState)
  let st ← get
  try return .ok (← act) catch ex =>
    (s.restore : MetaM Unit)
    set st
    return .error ex.toMessageData

/-- The text a message begins with, without writing out the terms in it. -/
partial def beginning : MessageData → String
  | .withContext _ m | .withNamingContext _ m | .nest _ m | .group m | .tagged _ m => beginning m
  | .compose a b => let s := beginning a; if s.isEmpty then beginning b else s
  | .ofFormatWithInfos f => f.fmt.pretty
  | _ => ""

def knowing {α : Type} (f : Fact) (act : B α) : B α := withReader (fun s => { s with facts := f :: s.facts }) act
def holding {α : Type} (e : Expr) (act : B α) : B α := if Fact.useful e then knowing (.holds e) act else act

def arrow (a b : Expr) : Expr := .forallE `a a b .default

/-- The first variable of a function that is applied to the elements of a list is one. -/
def ofElements {α : Type} (l : Option Expr) (xs : Array Expr) (act : B α) : B α :=
  match l, xs[0]? with
  | some l, some x => knowing (.elem x l) act
  | _, _ => act

mutual

/-- Introduces one variable: `known` is its type where the text decides it elsewhere. -/
partial def withBinder {α : Type} (t : Tree) (known : Option Expr) (k : Expr → B α) : B α := do
  let v := (← read).vocabulary
  let (name, ty) ← match t with
    | .tok .name cs =>
      match known with
      | some ty => pure (cs, ty)
      | none =>
        -- a name that is the noun of a type stands for a value of this type
        match v.nouns[str cs]? with
        | some e => pure (cs, ← instantiateEntry e)
        | none => refuse "a variable whose type is not said"
    | _ =>
      match Tree.named t with
      | ("binderTyped", [.tok .name cs, ty]) =>
        let ty ← typeOf ty
        if let some k := known then
          if !(← agree k ty) then refuse "a variable whose type does not fit"
        pure (cs, ty)
      | _ => refuse "a variable of an unknown form"
  withLocalDeclD (.mkSimple (str name)) ty fun x =>
    withReader (fun s => { s with vars := (name, x) :: s.vars }) (k x)

partial def withBinders {α : Type} (ts : List Tree) (k : Array Expr → B α) (acc : Array Expr := #[]) : B α := do
  match ts with
  | [] => k acc
  | t :: r => withBinder t none fun x => withBinders r k (acc.push x)

partial def instantiateEntry (e : Entry) : B Expr := do
  return e.pattern.instantiateLevelParams e.levels (← mkFreshLevelMVars e.levels.length)

/-- A part that has to be a type. -/
partial def typeOf (t : Tree) : B Expr := do
  let e ← phraseB t none
  let s ← whnf (← instantiateMVars (← inferType e))
  if !s.isSort then
    let .mvar m := s | refuse "a part that is no type stands in the place of a type"
    m.assign (.sort (← mkFreshLevelMVar))
  settle false
  instantiateMVars e

/-- An application: the arguments that are written, in order; the others are found. `full`:
the arguments that are usually not written, where the text has them too. -/
partial def applied (f : Expr) (shown : List Tree) (full : Option (List Tree)) : B Expr := do
  let mut f := f
  let mut shown := shown
  let mut full := full
  let mut ty ← instantiateMVars (← inferType f)
  repeat
    if !ty.isForall then ty ← whnf ty
    let .forallE n d b bi := ty | break
    let a ← if bi.isExplicit then
        match shown with
        | [] => break
        | t :: r =>
          shown := r
          part t d
      else match full with
        | some [] => if shown.isEmpty then break else refuse "a missing argument"
        | some (t :: r) =>
          full := some r
          part t d
        | none =>
          let m ← mkFreshExprMVar d (userName := n)
          if bi.isInstImplicit then modify fun st => { st with pending := st.pending.push m.mvarId! }
          pure m
    f := mkApp f a
    ty := b.instantiate1 a
  if !shown.isEmpty || full.any (!·.isEmpty) then refuse "more arguments than the definition takes"
  return f

/-- A part of either kind, where a term of the type `ty` is expected. -/
partial def part (t : Tree) (ty : Option Expr) : B Expr := do
  match t with
  | .node r _ => if r.cat == .clause then expect (← clauseB t) ty else phraseB t ty
  | .tok .. => phraseB t ty

/-- The phrases of the vocabulary with these words. -/
partial def phraseEntry (t : Tree) (ks : List Tree) (ty : Option Expr) : B Expr := do
  let .node r _ := t | refuse "no phrase"
  let es := ((← read).vocabulary.byRule[ruleKey r]?).getD #[]
  if es.isEmpty then refuse "words that are in no phrase of the dictionary"
  let one (e : Entry) : B Expr := entryB e ks ty
  if es.size == 1 then return ← one es[0]!
  let mut why := m!""
  for e in es do
    match ← attempt (one e) with
    | .ok x => return x
    | .error m => why := m
  throwError m!"words whose types fit no phrase of the dictionary ({why})"

/-- The term of a phrase with these parts. -/
partial def entryB (e : Entry) (ks : List Tree) (ty : Option Expr) : B Expr := do
    let pat ← instantiateEntry e
    let (ms, bis, body) ← lambdaMetaTelescope pat (some e.params)
    let over := overElements body
    for (p, k) in e.places.toList.zip ks do
      let m := ms[p]!
      if let .tok .field _ := k then continue
      let elements : Option Expr := do
        let (f, l) ← over
        if body.getArg! f == m then some (body.getArg! l) else none
      let a ← withReader (fun s => { s with elements }) <| part k (← instantiateMVars (← inferType m))
      if !(← isDefEq m a) then refuse "a part that does not fit its place"
    -- the name of a column is the position it has in the table of the row
    if let some (at_, row) := e.column then
      let some (_, .tok .field cs) := (e.places.toList.zip ks).find? (·.1 == at_) | refuse "a column without a name"
      let s ← read
      let some (_, names) ← columnsOfRow s.vocabulary s.facts ms[row]! | refuse "a column of a row whose table the text does not say"
      let some i := Flowtract.Reading.posOf? names (str cs) | refuse "an unknown column"
      if !(← isDefEq ms[at_]! (positionTerm i)) then refuse "a part that does not fit its place"
    for (m, bi) in ms.zip bis do
      if bi.isInstImplicit then
        if !(← m.mvarId!.isAssigned) then modify fun st => { st with pending := st.pending.push m.mvarId! }
    expect (← instantiateMVars body) ty

/-- The condition on a value that words introduce (`reading_intro`), as a function of it. -/
partial def introB (line : String) (t : Tree) : B Expr := do
  let .node r ks := t | refuse "words that introduce no value"
  let es := (← read).vocabulary.intros.filter fun e => e.introduces == line && ruleKey e.rule == ruleKey r
  if es.isEmpty then refuse "words that introduce no value"
  let mut why := m!""
  for e in es do
    match ← attempt (entryB e (kidList ks) none) with
    | .ok x => return x
    | .error m => why := m
  throwError m!"words whose types fit nothing that introduces a value ({why})"

partial def phraseB (t : Tree) (ty : Option Expr) : B Expr := do
  let s ← read
  let over := s.elements
  withReader (fun s => { s with elements := none }) do
  match t with
  | .tok .var cs =>
    let some (_, x) := s.vars.find? (·.1 == cs) | refuse "a name that was not introduced"
    expect x ty
  | .tok .const cs =>
    expect (← constantB cs [] none) ty
  | .tok .num cs =>
    let some n := (str cs).toNat? | refuse "a number of an unknown form"
    let T ← mkFreshExprMVar (some (.sort (.succ .zero)))
    modify fun st => { st with numerals := st.numerals.push (T.mvarId!, n) }
    if let some ty := ty then if !(← agree T ty) then refuse "a number in the place of something else"
    numeral T n
  | .tok .str cs =>
    let some v := unquote cs | refuse "a text of an unknown form"
    expect (.lit (.strVal v)) ty
  | .tok .lean cs => leafB cs ty
  | .tok .. => refuse "an unknown part"
  | .node r ks =>
    let ks := kidList ks
    if r.id == Flowtract.Reading.phraseId then return ← phraseEntry t ks ty
    match r.id, ks with
    | "paren", [a] => phraseB a ty
    | "statement", [c] => expect (← clauseB c) ty
    | "sortType", [] => expect (.sort (.succ .zero)) ty
    | "sortProp", [] => expect (.sort .zero) ty
    | "arrow", [a, b] => expect (arrow (← typeOf a) (← typeOf b)) ty
    | "proof", [] =>
      let some ty := ty | refuse "a proof in a place that does not say of what"
      if !(← isProp ty) then refuse "a proof in the place of something else"
      let m ← mkFreshExprMVar ty .syntheticOpaque
      modify fun st => { st with proofs := st.proofs.insert m.mvarId! }
      return m
    | "typed", [T, .tok .num cs] =>
      let some n := (str cs).toNat? | refuse "a number of an unknown form"
      expect (← numeral (← typeOf T) n) ty
    | "list", [es] =>
      let es ← elements es
      let u ← mkFreshLevelMVar
      let T ← mkFreshExprMVar (some (.sort (.succ u)))
      if let some ty := ty then if !(← agree (mkApp (.const ``List [u]) T) ty) then refuse "a list in the place of something else"
      let mut xs := #[]
      for e in es do xs := xs.push (← part e (← instantiateMVars T))
      return xs.foldr (fun x acc => mkApp3 (.const ``List.cons [u]) T x acc) (mkApp (.const ``List.nil [u]) T)
    | "function", [bs, b] =>
      let bs ← elements bs
      withBinders bs fun xs => ofElements over xs do
        let e ← phraseB b (← codomain ty xs)
        settle true
        expect (← mkLambdaFVars xs (← instantiateMVars e)) ty
    | "condition", [bs, b] =>
      withBinders (← elements bs) fun xs => ofElements over xs do
        let e ← clauseB b
        settle true
        expect (← mkLambdaFVars xs (← instantiateMVars e)) ty
    | "char", [.tok .str cs] =>
      let some v := unquote cs | refuse "a character of an unknown form"
      let [c] := v.toList | refuse "a character of an unknown form"
      expect (mkApp (.const ``Char.ofNat []) (.lit (.natVal c.toNat))) ty
    | "letIn", [p, .tok .name cs, b] =>
      let v ← phraseB p none
      settle true
      let v ← instantiateMVars v
      withLetDecl (.mkSimple (str cs)) (← inferType v) v fun x => do
        let e ← withReader (fun s => { s with vars := (cs, x) :: s.vars }) (phraseB b ty)
        settle true
        mkLetFVars (usedLetOnly := false) #[x] (← instantiateMVars e)
    | "apply", [f, as] =>
      let as ← elements as
      match f with
      | .tok .const cs => expect (← constantB cs as none) ty
      | .node r' ks' =>
        match r'.id, kidList ks' with
        | "inFull", [.tok .const cs, hs] => expect (← constantB cs as (some (← elements hs))) ty
        | "inFull", [g, hs] => expect (← applied (← phraseB g none) as (some (← elements hs))) ty
        | _, _ => expect (← applied (← phraseB f none) as none) ty
      | _ => expect (← applied (← phraseB f none) as none) ty
    | "inFull", [.tok .const cs, hs] => expect (← constantB cs [] (some (← elements hs))) ty
    | "inFull", [g, hs] => expect (← applied (← phraseB g none) [] (some (← elements hs))) ty
    | "fieldOf", [s, .tok .field f] =>
      let s ← phraseB s none
      settle false
      let st ← structureOf s
      let v := (← read).vocabulary
      let some pn := (getStructureInfo? (← getEnv) st.1).bind fun i =>
          (v.fieldOf? i (str f)).bind i.getProjFn?
        | refuse "an unknown field"
      expect (mkApp (mkAppN (.const pn st.2.1) st.2.2) s) ty
    | "updated", [s, cs] =>
      let s ← phraseB s none
      settle false
      let st ← structureOf s
      expect (← structureB st (← elements cs) "to" (some s)) ty
    | "record", [.tok .const c, cs] =>
      let some cn := (← read).vocabulary.ofShown[str c]? | refuse "an unknown definition"
      let some (.ctorInfo ci) := (← getEnv).find? cn | refuse "not a constructor"
      let us ← mkFreshLevelMVars ci.levelParams.length
      let T := (← inferType (.const ci.induct us))
      let ps ← forallMetaTelescope T
      if let some ty := ty then
        if !(← agree (mkAppN (.const ci.induct us) ps.1) ty) then refuse "a record in the place of something else"
      expect (← structureB (ci.induct, us, ps.1) (← elements cs) "is" none) ty
    | "valueByCase", [ds, bs] | "valueByCaseFirst", [ds, bs] =>
      let bs ← (← elements bs).mapM fun b => do
        match Tree.named b with
        | ("when", [ps, v]) => return ([], ← elements ps, v)
        | ("whenWith", [xs, ps, v]) => return (← elements xs, ← elements ps, v)
        | ("whenOther", [v]) => if r.id != "valueByCaseFirst" then refuse "what holds otherwise, without an order" else return ([], [], v)
        | _ => refuse "a case of an unknown form"
      matchB (← elements ds) bs (r.id == "valueByCaseFirst") false ty fun v R => part v (some R)
    | _, _ => refuse s!"words without a meaning as a term: {r.id}"

partial def numeral (T : Expr) (n : Nat) : B Expr := do
  let u ← mkFreshLevelMVar
  let inst ← mkFreshExprMVar (some (mkApp2 (.const ``OfNat [u]) T (.lit (.natVal n))))
  modify fun st => { st with pending := st.pending.push inst.mvarId! }
  return mkApp3 (.const ``OfNat.ofNat [u]) T (.lit (.natVal n)) inst

partial def leafB (cs : Txt) (ty : Option Expr) : B Expr := do
  let T ← match ty with
    | some ty => pure ty
    | none => mkFreshExprMVar (some (.sort (← mkFreshLevelMVar)))
  let m ← mkFreshExprMVar T .syntheticOpaque
  modify fun st => { st with leaves := st.leaves.insert m.mvarId! (str cs) }
  return m

partial def constantB (cs : Txt) (as : List Tree) (full : Option (List Tree)) : B Expr := do
  let some c := (← read).vocabulary.ofShown[str cs]? | refuse "an unknown definition"
  applied (← mkConstWithFreshMVarLevels c) as full

/-- A structure type: its name, levels and parameters. -/
partial def structureOf (s : Expr) : B (Name × List Level × Array Expr) := do
  let mut T ← instantiateMVars (← inferType s)
  for _ in [0:20] do
    if let .const c us := T.getAppFn then
      if isStructure (← getEnv) c then return (c, us, T.getAppArgs)
    let some T' ← unfoldDefinition? T | break
    T := T'.headBeta
  refuse "fields of something that is no structure"

partial def structureB (st : Name × List Level × Array Expr) (cs : List Tree) (id : String) (base : Option Expr) : B Expr := do
  let (S, us, ps) := st
  let some info := getStructureInfo? (← getEnv) S | refuse "no structure"
  let ctor := getStructureCtor (← getEnv) S
  let v := (← read).vocabulary
  let mut given : List (Txt × Tree) := []
  for c in cs do
    match Tree.named c with
    | (i, [.tok .field f, v]) =>
      if i != id then refuse "fields of an unknown form"
      if given.any (·.1 == f) then refuse "a field twice"
      given := given ++ [(f, v)]
    | _ => refuse "fields of an unknown form"
  let mut e := mkAppN (.const ctor.name us) ps
  let mut used := 0
  for i in [0:info.fieldNames.size] do
    let .forallE _ d _ _ ← whnf (← instantiateMVars (← inferType e)) | refuse "no field"
    match given.find? (fun g => v.fieldOf? info (str g.1) == some i), base with
    | some (_, v), _ =>
      used := used + 1
      e := mkApp e (← part v d)
    | none, some s =>
      let some pn := info.getProjFn? i | refuse "no field"
      e := mkApp e (mkApp (mkAppN (.const pn us) ps) s)
    | none, none => refuse "a field is missing"
  if used != given.length then refuse "a field the structure does not have"
  return e

/-- The type expected for the body of a function where a function of the type `ty` is. -/
partial def codomain (ty : Option Expr) (xs : Array Expr) : B (Option Expr) := do
  let some ty := ty | return none
  let mut t ← instantiateMVars ty
  for x in xs do
    if !t.isForall then t ← whnf t
    let .forallE _ d b _ := t | return none
    if !(← agree (← inferType x) d) then return none
    t := b.instantiate1 x
  return some t

/-- A case distinction: the first matching function of the catalog with these patterns. -/
partial def matchB {β : Type} (ds : List Tree) (bs : List (List Tree × List Tree × β)) (ordered prop : Bool)
    (ty : Option Expr) (body : β → Expr → B Expr) : B Expr := do
  let env ← getEnv
  let mut why : Option MessageData := none
  for (c, m) in (← read).vocabulary.matchers do
    if m.discrs != ds.length || m.alts != bs.length then continue
    -- words that do not say "the first that applies" are no case distinction whose branches
    -- can overlap
    if m.overlaps && !ordered then
      why := some m!"branches that can overlap, read as if they could not"
      continue
    let some ci := env.find? c | continue
    let r ← attempt do
      let us ← mkFreshLevelMVars ci.levelParams.length
      let T := ci.type.instantiateLevelParams ci.levelParams us
      let (ps, _, T) ← forallMetaBoundedTelescope T m.params
      let .forallE _ mt T _ := T | refuse "no motive"
      let R ← if prop then pure (.sort .zero) else match ty with
        | some ty => pure ty
        | none => mkFreshExprMVar (some (.sort (← mkFreshLevelMVar)))
      let motive ← forallTelescope mt fun xs _ => mkLambdaFVars xs R
      if !(← isDefEq (← inferType motive) mt) then refuse "another kind of result"
      let mut f := mkApp (mkAppN (.const c us) ps) motive
      let rest ← withLocalDeclD `motive mt fun mo => do mkLambdaFVars #[mo] (T.instantiate1 mo)
      -- the values looked at
      let mut vals := #[]
      let mut D := rest.beta #[motive]
      for d in ds do
        let .forallE _ dt b _ := D | refuse "no value"
        let v ← part d (← instantiateMVars dt)
        vals := vals.push v
        D := b.instantiate1 v
      f := mkAppN f vals
      -- the branches, with the result type left open so that the patterns can be seen
      let alts ← withLocalDeclD `motive (← instantiateMVars mt) fun mo => do
        let mut A ← instantiateForall (rest.beta #[mo]) vals
        let mut out := #[]
        for (xs, pats, b) in bs do
          let .forallE _ altT r _ := A | refuse "no branch"
          A := r
          let alt ← forallTelescope (← instantiateMVars altT) fun ys res => do
            if res.getAppFn != mo then refuse "a branch of an unknown form"
            let vars ← ys.filterM fun y => do
              let t ← inferType y
              return !(t.isConstOf ``Unit && !(res.containsFVar y.fvarId!))
            -- no form of the values: what holds otherwise, the branch whose forms are its variables
            if pats.isEmpty then
              if out.size + 1 != bs.length then refuse "what holds otherwise is not the last case"
              if res.getAppArgs != vars then refuse "a branch that does not take every value"
              let e ← body b R
              settle true
              let mut lctx ← getLCtx
              for y in ys do lctx := lctx.setUserName y.fvarId! (← mkFreshUserName `other)
              let e ← instantiateMVars e
              return ← withLCtx lctx (← getLocalInstances) (mkLambdaFVars ys e)
            if vars.size != xs.length then refuse "another number of variables"
            let named := (xs.toArray.zip vars).toList
            let mut scope := (← read).vars
            for (t, y) in named do
              match t with
              | .tok .name cs => scope := (cs, y) :: scope
              | _ => refuse "a variable of an unknown form"
            withReader (fun s => { s with vars := scope }) do
              let want := res.getAppArgs
              if want.size != pats.length then refuse "another number of values"
              for (p, w) in pats.zip want.toList do
                let e ← part p (← instantiateMVars (← inferType w))
                settle true
                if !(← withReducible (isDefEq e w)) then throwError "another form of the value: {e}, not {w}"
              let e ← body b R
              settle true
              -- the variables of the branch bear the names the text gives them
              let mut lctx ← getLCtx
              for (t, y) in named do
                if let .tok .name cs := t then lctx := lctx.setUserName y.fvarId! (.mkSimple (str cs))
              let e ← instantiateMVars e
              withLCtx lctx (← getLocalInstances) (mkLambdaFVars ys e)
          out := out.push alt
        return out
      let e := mkAppN f alts
      check e
      return e
    match r with
    | .ok e => return e
    | .error m => if why.all fun w => (beginning w).startsWith "another" then why := some m
  throwError m!"a case distinction that is in no definition of the catalog ({why.getD m!""})"

/-- `a ∧ b`, `a → b`: what `a` says of tables and rows counts in `b`. -/
partial def joined (a b : Tree) : B (Expr × Expr) := do
  let a ← clauseB a
  return (a, ← holding a (clauseB b))

partial def both (c : Name) (a b : Tree) : B Expr := do
  if c == ``And then let (a, b) ← joined a b; return mkApp2 (.const c []) a b
  return mkApp2 (.const c []) (← clauseB a) (← clauseB b)

partial def existsB (xs : Array Expr) (b : Expr) : B Expr := do
  let mut e := b
  for x in xs.reverse do
    let T ← inferType x
    let u ← getLevel T
    e := mkApp2 (.const ``Exists [u]) T (← mkLambdaFVars #[x] e)
  return e

partial def clauseB (t : Tree) : B Expr := do
  match t with
  | .tok .lean cs => leafB cs (some (.sort .zero))
  | .tok .. => refuse "an unknown statement"
  | .node r ks =>
    let ks := kidList ks
    if r.id == Flowtract.Reading.phraseId then return ← phraseEntry t ks (some (.sort .zero))
    match r.id, ks with
    | "group", [a] => clauseB a
    | "holds", [a] => phraseB a (some (.sort .zero))
    | "both", [a, b] => both ``And a b
    | "either", [a, b] => both ``Or a b
    | "same", [a, b] => both ``Iff a b
    | "fails", [a] => return mkApp (.const ``Not []) (← clauseB a)
    | "implies", [a, b] => let (a, b) ← joined a b; return arrow a b
    | "forEach", [bs, b] =>
      withBinders (← elements bs) fun xs => do
        let e ← clauseB b
        settle true
        mkForallFVars xs (← instantiateMVars e)
    | "thereIs", [bs, b] =>
      withBinders (← elements bs) fun xs => do
        let e ← clauseB b
        settle true
        existsB xs (← instantiateMVars e)
    | "byCase", [ds, bs] | "byCaseFirst", [ds, bs] =>
      let bs ← (← elements bs).mapM fun b => do
        match Tree.named b with
        | ("whenHolds", [ps, v]) => return ([], ← elements ps, v)
        | ("whenHoldsWith", [xs, ps, v]) => return (← elements xs, ← elements ps, v)
        | ("whenHoldsOther", [v]) => if r.id != "byCaseFirst" then refuse "what holds otherwise, without an order" else return ([], [], v)
        | _ => refuse "a case of an unknown form"
      matchB (← elements ds) bs (r.id == "byCaseFirst") true none fun v _ => clauseB v
    | _, _ => refuse s!"words without a meaning as a statement: {r.id}"

end

/-! ## The lines -/

def nested (c : Name) (es : List Expr) : B Expr :=
  match es.reverse with
  | [] => refuse "no entries"
  | l :: r => return r.foldl (fun acc e => mkApp2 (.const c []) e acc) l

mutual

/-- Entries that all hold, one after another, then `k`: what an entry says of tables and rows
counts for what follows. -/
partial def allB {α : Type} (ls : List Logic) (k : List Expr → B α) : B α := do
  match ls with
  | [] => k []
  | l :: r =>
    let e ← stmtB l
    holding e (allB r fun es => k (e :: es))

/-- The proposition a logic states. -/
partial def stmtB (l : Logic) : B Expr := do
  match l with
  | .claim t =>
    match Tree.named t with
    | ("claim", [c]) => clauseB c
    | ("defineValue", [a, b]) =>
      let a ← phraseB a none
      let b ← phraseB b (some (← instantiateMVars (← inferType a)))
      mkEq a b
    | _ => refuse "a line of an unknown form"
  | .within t r =>
    match Tree.named t with
    | ("all", [bs]) =>
      withBinders (← elements bs) fun xs => do
        let e ← stmtB r
        settle true
        mkForallFVars xs (← instantiateMVars e)
    | ("allIn", [ls, b]) =>
      let u ← mkFreshLevelMVar
      let T ← mkFreshExprMVar (some (.sort (.succ u)))
      let xs ← part ls (some (mkApp (.const ``List [u]) T))
      settle true
      let T ← instantiateMVars T
      if T.hasExprMVar then refuse "a list of unknown elements"
      withBinder b (some T) fun x => do
        let e ← knowing (.elem x xs) (stmtB r)
        settle true
        let mem := mkAppN (.const ``Membership.mem [u, u])
          #[T, mkApp (.const ``List [u]) T, mkApp (.const ``List.instMembership [u]) T, xs, x]
        mkForallFVars #[x] (arrow mem (← instantiateMVars e))
    | ("columnNames", [.tok .var cs, .tok .str t]) =>
      let some (_, x) := (← read).vars.find? (·.1 == cs) | refuse "a name that was not introduced"
      let some t := unquote t | refuse "a text of an unknown form"
      knowing (.named x t) (stmtB r)
    | ("introValue", [c, .tok .name cs]) | ("introContent", [c, .tok .name cs]) =>
      let p ← introB (Tree.named t).1 c
      settle true
      let p ← instantiateMVars p
      let .lam _ ty _ _ := p | refuse "words that introduce no value"
      withLocalDeclD (.mkSimple (str cs)) ty fun x => do
        let c := p.beta #[x]
        let e ← withReader (fun s => { s with vars := (cs, x) :: s.vars }) (holding c (stmtB r))
        settle true
        existsB #[x] (mkApp2 (.const ``And []) c (← instantiateMVars e))
    | ("alias", [p, .tok .name cs]) =>
      let e ← phraseB p none
      settle true
      let e ← instantiateMVars e
      withReader (fun s => { s with vars := (cs, e) :: s.vars }) (stmtB r)
    | ("let", [p, .tok .name cs]) =>
      let v ← phraseB p none
      settle true
      let v ← instantiateMVars v
      withLetDecl (.mkSimple (str cs)) (← inferType v) v fun x => do
        let e ← withReader (fun s => { s with vars := (cs, x) :: s.vars }) (stmtB r)
        settle true
        mkLetFVars (usedLetOnly := false) #[x] (← instantiateMVars e)
    | _ => refuse "a line of an unknown form"
  | .implies t ps c =>
    allB (logicList ps) fun ps => do
    match Tree.named t, ps with
    | ("givenNamed", [.tok .name cs]), [p] =>
      withLocalDeclD (.mkSimple (str cs)) p fun h => do
        let e ← withReader (fun s => { s with vars := (cs, h) :: s.vars }) (stmtB c)
        settle true
        mkForallFVars #[h] (← instantiateMVars e)
    | ("given", []), _ | ("givenAll", []), _ =>
      let e ← stmtB c
      return ps.foldr arrow e
    | _, _ => refuse "a line of an unknown form"
  | .gather t parts =>
    let parts := logicList parts
    let one : B Expr := do
      let [p] := parts | refuse "another number of entries"
      stmtB p
    let all : B Expr := do allB parts (nested ``And)
    let no (e : Expr) : Expr := mkApp (.const ``Not []) e
    let some_ (bs : List Tree) : B Expr :=
      withBinders bs fun xs => do
        let e ← all
        settle true
        existsB xs (← instantiateMVars e)
    match Tree.named t with
    | ("thus", []) => one
    | ("every", []) => all
    | ("some", []) => nested ``Or (← parts.mapM stmtB)
    | ("not", []) => return no (← one)
    | ("notAll", []) =>
      let e ← one
      if !e.isForall then refuse "the words speak of all cases, and the statement does not"
      return no e
    | ("notGiven", []) =>
      let e ← one
      if !e.isForall then refuse "the words speak of a premise, and the statement has none"
      return no e
    | ("notEvery", []) => return no (← all)
    | ("iff", []) =>
      let [a, b] := parts | refuse "another number of entries"
      return mkApp2 (.const ``Iff []) (← stmtB a) (← stmtB b)
    | ("exists", [b]) | ("existsAll", [b]) => some_ [b]
    | ("existsMany", [bs]) | ("existsManyAll", [bs]) => some_ (← elements bs)
    | ("existsNone", [bs]) | ("existsNoneAll", [bs]) => return no (← some_ (← elements bs))
    | ("cases", [ds]) | ("casesFirst", [ds]) =>
      let ordered := (Tree.named t).1 == "casesFirst"
      let bs ← parts.mapM fun p => do
        let .gather h ks := p | refuse "a case of an unknown form"
        let [k] := logicList ks | refuse "a case of an unknown form"
        match Tree.named h with
        | ("case", [ps]) => return ([], ← elements ps, k)
        | ("caseWith", [xs, ps]) => return (← elements xs, ← elements ps, k)
        | ("caseOther", []) => if !ordered then refuse "what holds otherwise, without an order" else return ([], [], k)
        | _ => refuse "a case of an unknown form"
      matchB (← elements ds) bs ordered true none fun k _ => stmtB k
    | ("define", [c]) | ("defineAll", [c]) =>
      let c ← clauseB c
      return mkApp2 (.const ``Iff []) c (← holding c all)
    | _ => refuse "a line of an unknown form"

end

/-- The constants a text names, with those of its phrases. -/
partial def constantsOf (v : Vocabulary) (t : Tree) (acc : Array Name) : Array Name :=
  match t with
  | .tok .const cs => match v.ofShown[str cs]? with | some c => acc.push c | none => acc
  | .tok .. => match t with
    | .tok .name cs => match v.nouns[str cs]? with | some e => acc ++ e.body.getUsedConstants | none => acc
    | _ => acc
  | .node r ks =>
    let acc := if r.id == Flowtract.Reading.phraseId then
        ((v.byRule[ruleKey r]?).getD #[]).foldl (fun acc e => acc ++ e.body.getUsedConstants) acc
      else acc
    (kidList ks).foldl (fun acc k => constantsOf v k acc) acc

mutual
partial def constantsIn (v : Vocabulary) (l : Logic) (acc : Array Name) : Array Name :=
  match l with
  | .claim t => constantsOf v t acc
  | .within t r => constantsIn v r (constantsOf v t acc)
  | .implies t ps c => constantsIn v c ((logicList ps).foldl (fun a p => constantsIn v p a) (constantsOf v t acc))
  | .gather t ps => (logicList ps).foldl (fun a p => constantsIn v p a) (constantsOf v t acc)
end

/-- The innermost application of a definition with `m` among its arguments. -/
partial def openIn (e m : Expr) : Option Name :=
  if !e.hasExprMVar then none else
  match e with
  | .app .. =>
    let f := e.getAppFn
    let as := e.getAppArgs
    match as.findSome? (openIn · m) with
    | some c => some c
    | none => if f.isConst && as.any (fun a => a.getAppFn == m) then f.constName? else openIn f m
  | .lam _ t b _ | .forallE _ t b _ => (openIn t m).orElse fun _ => openIn b m
  | .letE _ t v b _ => ((openIn t m).orElse fun _ => openIn v m).orElse fun _ => openIn b m
  | .mdata _ b | .proj _ _ b => openIn b m
  | _ => none

/-- What was built, with the parts in Lean's notation and the proofs it has in it. -/
structure Built where
  term : Expr
  /-- The definition with an argument that is not written and cannot be found. -/
  open_ : Option Name := none
  leaves : Std.HashMap MVarId String
  proofs : Std.HashSet MVarId
  /-- The numbers of the text whose type was decided by the default only. -/
  defaulted : Array Nat := #[]

/-- **From the logic of a text and the dictionary to a term.** -/
def proposition (v : Vocabulary) (l : Logic) : MetaM Built := do
  let env ← getEnv
  let env' ← instances env (modulesOf env (constantsIn v l #[]))
  withEnv env' do
    let act : B Expr := do
      let e ← stmtB l
      settle true
      if !(← get).pending.isEmpty then
        let m := (← get).pending[0]!
        let ty ← m.withContext do instantiateMVars (← m.getType)
        throwError "an instance that cannot be found: {ty}"
      let e ← instantiateMVars e
      for m in ← getMVars e do
        let r ← getDelayedMVarRoot m
        if !(← get).leaves.contains r && !(← get).proofs.contains r then
          modify fun st => { st with open_ := openIn e (.mvar m) }
      return e
    -- as Lean's elaborator does where it finds a type constructor from its application
    let (e, st) ← approxDefEq ((act.run { vocabulary := v }).run {})
    return ⟨e, st.open_, st.leaves, st.proofs, st.defaulted⟩

end Generator.Readings
