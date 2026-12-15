import Lean
import Generator.Math
import Generator.Pretty

/-!
# The reading model

A proposition is first turned into the display model of the catalog (`Generator.Math.N`,
by `Generator.Math.conv`), which is checked by reading it back into a term
(`Generator.Math.rebuild`). From that checked model this module builds the *reading model*
`Rd`: the logical skeleton of the proposition in the shape a reading is written in —
telescopes of quantified things and premises, bounded quantifiers, flattened conjunctions
and disjunctions — with everything else left as a node of the display model (`Rd.atom`).

**Check.** `unread` turns a reading model back into a display model by the meaning of the
reading rules alone; the caller compares `rebuild (unread rd)` with the original term. A
reading is given only for a term for which they are equal, so the *structure* that is
read is the structure of the proposition. What this does not cover is said in the README.

A defined predicate applied to arguments can be *unfolded*: the application is replaced by
the body of the definition (`Lean.Meta.delta?`), reduced by beta steps and by projections
of a written structure (`cleanup`), and the result is read in the same way. The unfolded
term is compared with the application by `Meta.isDefEq`; nothing is unfolded silently —
the application stays in the reading and the unfolded reading hangs below it.
-/

open Lean Meta

namespace Readback

open Generator (jq jarr jobj)
open Generator.Math (N conv rebuild strip)

/-- The display model of a term, made once for a record: a second conversion of the same
term gives the same model with the same bound variables (the analysis of what may be left
unsaid and the rendering must speak of the same terms). `none`: no model that rebuilds to
the term. -/
initialize convRef : IO.Ref (Std.HashMap Expr (Option N)) ← IO.mkRef {}

def convC (e : Expr) : MetaM (Option N) := do
  if let some r := (← convRef.get)[e]? then return r
  let r ← (try some <$> conv e catch _ => pure none : MetaM (Option N))
  let r := match r with
    | some n => if rebuild n == e then some n else none
    | none => none
  convRef.modify (·.insert e r)
  return r

/-- A bound variable of the reading model. -/
structure B where
  name : Name
  bi : BinderInfo
  ty : Expr
  tySegs : String
  fv : Expr
  dep : Bool
  prop : Bool
  wrap : Option Expr := none
  path : String
  deriving Inhabited

mutual
/-- One step of a telescope. -/
inductive Item where
  /-- `∀ x : T, …` -/
  | var (b : B)
  /-- `∀ x, x ∈ l → …`; `mem` is the display model of `x ∈ l`. -/
  | varIn (b : B) (mem : N)
  /-- `P → …` -/
  | prem (p : Rd)
  /-- `∀ h : P, …` with `P` a proposition: a premise whose proof has a name that what
  follows may use. `p` is the reading model of `P` (checked on its own against `b.ty`). -/
  | named (b : B) (p : Rd)

/-- One variable of an existential block. -/
inductive ExItem where
  /-- `∃ x : T, …` -/
  | var (b : B)
  /-- `∃ x, x ∈ l ∧ …`; `andHead` is the head of the conjunction. -/
  | varIn (b : B) (mem : N) (andHead : Expr)

inductive Rd where
  /-- Quantified things and premises, in the order of the proposition, then a conclusion. -/
  | tele (path : String) (items : Array Item) (concl : Rd)
  | ex (path : String) (items : Array ExItem) (body : Rd)
  /-- `a ∧ (b ∧ (c ∧ …))`: a right-nested chain, at least two members. -/
  | conj (path : String) (head : Expr) (items : Array Rd)
  | disj (path : String) (head : Expr) (items : Array Rd)
  | neg (path : String) (head : Expr) (x : Rd)
  | iff (path : String) (head : Expr) (a b : Rd)
  /-- Anything else, as the display model has it. `unf`: the defined predicate unfolded —
  the name the reading says the definition is of, the unfolded term, its display model and
  its reading. -/
  | atom (path : String) (n : N) (unf : Option (Name × Expr × N × Rd))
end

instance : Inhabited Rd := ⟨.atom "" default none⟩
instance : Inhabited Item := ⟨.prem default⟩
instance : Inhabited ExItem := ⟨.var default⟩

def Rd.path : Rd → String
  | .tele p .. | .ex p .. | .conj p .. | .disj p .. | .neg p .. | .iff p .. | .atom p .. => p

def bindOf (kind : String) (b : B) (body : N) : N :=
  .bind kind b.wrap b.name b.bi b.ty b.tySegs b.fv b.dep b.prop body

/-- The display model a reading model stands for, by the meaning of its rules alone. -/
partial def unread : Rd → N
  | .tele _ items concl =>
    items.foldr (fun it acc =>
      match it with
      | .var b => bindOf "all" b acc
      | .varIn b mem => bindOf "all" b (.op "imp" default #[mem, acc])
      | .named b _ => bindOf "all" b acc
      | .prem p => .op "imp" default #[unread p, acc]) (unread concl)
  | .ex _ items body =>
    items.foldr (fun it acc =>
      match it with
      | .var b => bindOf "ex" b acc
      | .varIn b mem h => bindOf "ex" b (.op "and" h #[mem, acc])) (unread body)
  | .conj _ head items => chain "and" head items
  | .disj _ head items => chain "or" head items
  | .neg _ head x => .op "not" head #[unread x]
  | .iff _ head a b => .op "iff" head #[unread a, unread b]
  | .atom _ n _ => n
where
  chain (rule : String) (head : Expr) (items : Array Rd) : N :=
    match items.back? with
    | none => default
    | some last => items.pop.foldr (fun x acc => .op rule head #[unread x, acc]) (unread last)

/-! ## Scopes -/

/-- Run `k` with the variable of a binder of the display model in scope again. -/
def withB {α : Type} (b : B) (k : MetaM α) : MetaM α := do
  let lctx := (← getLCtx).mkLocalDecl b.fv.fvarId! b.name b.ty b.bi
  withLCtx lctx (← getLocalInstances) k

def bOf (path : String) : N → Option (String × B × N)
  | .bind kind wrap n bi ty tySegs fv dep prop body =>
    some (kind, { name := n, bi, ty, tySegs, fv, dep, prop, wrap, path }, body)
  | _ => none

/-! ## Unfolding -/

/-- A constant of the Lean distribution (its meaning is not the project's). -/
def isDistribution (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx =>
    let r := (env.header.moduleNames[idx.toNat]!).getRoot
    r == `Init || r == `Std || r == `Lean
  | none => false

/-- The body refers to itself or to a recursor: unfolding it gives no readable body. -/
def recursiveBody (env : Environment) (c : Name) (v : Expr) : Bool :=
  (v.find? fun e =>
    match e with
    | .const n _ => n == c || isAuxRecursor env n || isRecCore env n ||
        n == ``WellFounded.fix || n == ``WellFounded.Nat.fix || isMatcherCore env n && false
    | _ => false).isSome

/-- A written structure: the application of a constructor, reached by unfolding constants
of the project at the head. -/
partial def toCtor (ctor : Name) (s : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let s := s.headBeta
  if s.isAppOf ctor then return some s
  if fuel == 0 then return none
  let env ← getEnv
  match s.getAppFn with
  | .const c _ =>
    if isDistribution env c then return none
    match env.find? c with
    | some (.defnInfo v) =>
      if recursiveBody env c v.value then return none
      match ← delta? s with
      | some s' => toCtor ctor s' (fuel - 1)
      | none => return none
    | _ => return none
  | _ => return none

/-- `S.f (S.mk …) rest` to the field applied to the rest. With `fuel = 0` only a structure
that is written in place is opened; with more, a constant of the project that is defined
as a written structure is unfolded first. -/
def projStruct? (fuel : Nat) (e : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let .const c _ := e.getAppFn | return none
  let some info := env.getProjectionFnInfo? c | return none
  if info.fromClass then return none
  let args := e.getAppArgs
  if args.size ≤ info.numParams then return none
  let some s ← toCtor info.ctorName args[info.numParams]! fuel | return none
  let sargs := s.getAppArgs
  let some field := sargs[info.numParams + info.i]? | return none
  return some (mkAppN field (args.extract (info.numParams + 1) args.size)).headBeta

/-- Beta steps and projections of structures written in place, everywhere in the term. No
constant is unfolded. -/
def cleanup (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let e := e.headBeta
    match ← projStruct? 0 e with
    | some e' => return .visit e'
    | none => return .done e)

/-- A term with a part no reading rule can read: a `match`, a recursor, a `let`. -/
def unreadable (env : Environment) (e : Expr) : Bool :=
  (e.find? fun x =>
    match x with
    | .const n _ => isMatcherCore env n || isAuxRecursor env n || isRecCore env n ||
        isCasesOnRecursor env n || isBRecOnRecursor env n ||
        (match n with | .str _ s => s.startsWith "match_" || s.startsWith "_sparseCasesOn" | _ => false)
    | .letE .. => true
    | .proj .. => true
    | _ => false).isSome

structure Settings where
  /-- How many definitions deep an application is unfolded. -/
  unfoldDepth : Nat := 4
  /-- Constants that have a fixed phrase: they are not unfolded. -/
  vocab : Name → Bool := fun _ => false
  /-- Above this size an unfolded term is not read. -/
  unfoldBound : Nat := 1500

/-- The application of a defined predicate of the project, unfolded once. The name is the
constant whose definition was used. `none`: not unfolded — not a definition, of the Lean
distribution, recursive, has a fixed phrase, the result is not a proposition, is too
large, or has a part that no rule reads (`unreadable`): an unfolding is shown only if it
reads better than the application it replaces. -/
def unfoldProp? (cfg : Settings) (e : Expr) : MetaM (Option (Name × Expr)) := do
  let env ← getEnv
  let .const c _ := e.getAppFn | return none
  unless (← try isProp e catch _ => pure false) do return none
  if cfg.vocab c || isDistribution env c then return none
  let check (name : Name) (e' : Expr) : MetaM (Option (Name × Expr)) := do
    if e' == e then return none
    if Generator.sizeUpTo cfg.unfoldBound e' > cfg.unfoldBound then return none
    if unreadable env e' then return none
    unless (← try isProp e' catch _ => pure false) do return none
    unless (← try withTransparency .all (isDefEq e e') catch _ => pure false) do return none
    return some (name, e')
  if (env.getProjectionFnInfo? c).isSome then
    -- a field of a written structure: `Shop.amountsPositive.post db output`
    let some e' ← projStruct? 8 e | return none
    let owner := match (e.getAppArgs[(env.getProjectionFnInfo? c).get!.numParams]!).getAppFn with
      | .const o _ => o
      | _ => c
    return ← check owner (← cleanup e')
  match env.find? c with
  | some (.defnInfo v) =>
    if recursiveBody env c v.value then return none
    let some e1 ← delta? e | return none
    check c (← cleanup e1)
  | _ => return none

/-! ## From the display model to the reading model -/

def isMemOf (fv : Expr) (n : N) : Bool :=
  match n with
  | .op "mem-list" _ cs =>
    match (cs[1]? : Option N) with
    | some (N.var v) => v == fv && !((rebuild cs[0]!).containsFVar fv.fvarId!)
    | _ => false
  | _ => false

partial def read (cfg : Settings) (depth : Nat) (n : N) (p : String) : MetaM Rd := do
  match n with
  | .bind "all" .. =>
    let some (_, b, body) := bOf p n | unreachable!
    -- a binder whose type is a proposition is a premise with a named proof
    let named : Option Rd ← if b.prop then (try
          match ← convC b.ty with
          | some tn =>
            let r ← read cfg depth tn (p ++ "/~")
            if rebuild (unread r) == b.ty then pure (some r) else pure none
          | none => pure none
        catch _ => pure none) else pure none
    if let some r := named then
      return ← withB b do return pre p (.named b r) (← read cfg depth body (p ++ "/0"))
    withB b do
      match body with
      | .op "imp" _ cs =>
        if cs.size == 2 && isMemOf b.fv cs[0]! then
          let inner ← read cfg depth cs[1]! (p ++ "/0/1")
          return pre p (.varIn b cs[0]!) inner
        else return pre p (.var b) (← read cfg depth body (p ++ "/0"))
      | _ => return pre p (.var b) (← read cfg depth body (p ++ "/0"))
  | .op "imp" _ cs =>
    let prem ← read cfg depth cs[0]! (p ++ "/0")
    return pre p (.prem prem) (← read cfg depth cs[1]! (p ++ "/1"))
  | .bind "ex" .. =>
    let some (_, b, body) := bOf p n | unreachable!
    withB b do
      match body with
      | .op "and" h cs =>
        if cs.size == 2 && isMemOf b.fv cs[0]! then
          return preEx p (.varIn b cs[0]! h) (← read cfg depth cs[1]! (p ++ "/0/1"))
        else return preEx p (.var b) (← read cfg depth body (p ++ "/0"))
      | _ => return preEx p (.var b) (← read cfg depth body (p ++ "/0"))
  | .op "and" h cs => return .conj p h (← chain "and" cs p)
  | .op "or" h cs => return .disj p h (← chain "or" cs p)
  | .op "not" h cs => return .neg p h (← read cfg depth cs[0]! (p ++ "/0"))
  | .op "iff" h cs =>
    return .iff p h (← read cfg depth cs[0]! (p ++ "/0")) (← read cfg depth cs[1]! (p ++ "/1"))
  | _ =>
    if depth ≥ cfg.unfoldDepth then return .atom p n none
    match n with
    | .app .. | .proj .. =>
      let e := rebuild n
      match ← unfoldProp? cfg e with
      | none => return .atom p n none
      | some (c, e') =>
        let some n' ← convC (strip e') | return .atom p n none
        let rd' ← read cfg (depth + 1) n' (p ++ "!")
        if !(rebuild (unread rd') == strip e') then return .atom p n none
        return .atom p n (some (c, e', n', rd'))
    | _ => return .atom p n none
where
  pre (p : String) (it : Item) (inner : Rd) : Rd :=
    match inner with
    | .tele _ items c => .tele p (#[it] ++ items) c
    | r => .tele p #[it] r
  preEx (p : String) (it : ExItem) (inner : Rd) : Rd :=
    match inner with
    | .ex _ items c => .ex p (#[it] ++ items) c
    | r => .ex p #[it] r
  chain (rule : String) (cs : Array N) (p : String) : MetaM (Array Rd) := do
    let first ← read cfg depth cs[0]! (p ++ "/0")
    match cs[1]! with
    | .op r _ cs' =>
      if r == rule then return #[first] ++ (← chain rule cs' (p ++ "/1"))
      else return #[first, ← read cfg depth cs[1]! (p ++ "/1")]
    | _ => return #[first, ← read cfg depth cs[1]! (p ++ "/1")]

/-- The leading parameters of a predicate (`fun db output => …`), and its body. -/
partial def params (n : N) (p : String) : Array B × N × String :=
  match bOf p n with
  | some ("lam", b, body) =>
    let (bs, inner, q) := params body (p ++ "/0")
    (#[b] ++ bs, inner, q)
  | _ => (#[], n, p)

def reparam (bs : Array B) (body : N) : N :=
  bs.foldr (fun b acc => bindOf "lam" b acc) body

partial def withBs {α : Type} (bs : List B) (k : MetaM α) : MetaM α :=
  match bs with
  | [] => k
  | b :: rest => withB b (withBs rest k)

/-- Number of nodes of a display model. -/
partial def size : N → Nat
  | .op _ _ cs => cs.foldl (fun a c => a + size c) 1
  | .app _ fn args => args.foldl (fun a x => match x with | .inr n => a + size n | .inl _ => a) (1 + size fn)
  | .proj _ x _ _ => 1 + size x
  | .bind _ _ _ _ _ _ _ _ _ body => 1 + size body
  | _ => 1

end Readback
