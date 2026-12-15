import Readback.Model

/-!
# What a reading may leave unsaid

A Lean term carries arguments that nobody wrote: types, values and instances that the
elaborator filled in, the type of a written number, universe levels. A reading that drops
one of them reads two different terms alike unless the argument follows from what the
reading does say. Three reviews found such pairs for three successive rules of thumb, so
there is one rule now, and it is mechanical.

**The rule.** The reading of a term is turned back into a term with a *hole* (a fresh
metavariable) at every place the reading does not say: every argument that is not written
(of a constant or of a bound variable, of an operation, of a field), the type and the
instance of a written number, every universe level. Then a fixed procedure fills the holes
— type checking with unification, instance resolution at the type each instance hole has
then, and Lean's own default that a number whose type nothing fixes is a natural number.
The instances the resolution may use are those of the Lean distribution and of the modules
(with the modules they import) that declare a constant the reading shows; not those of the
module the proposition stands in, and not those of other modules of the run. A hole may
stay unsaid only if the procedure fills it with the same term as the original — the same
syntactically, or up to the unfolding of reducible definitions and up to proofs. Otherwise
the reading says it, the analysis is run again with it given, and so on until every
remaining hole is filled with its original. A record whose analysis does not run to its end
is not readable.

Why this is enough: the procedure is a function of the term with holes (the table of
instances follows from the constants of that term). Two terms whose readings are the same
text give the same term with holes, so the procedure fills both alike; each is equal to
what the procedure gives; so they are the same term. What this argument assumes, and no
check here covers: that the text determines the term with holes (names, phrases and the
parts in Lean's notation, below), and that the elaborator code used is deterministic. What
is said is decided per term: a term that occurs twice is said alike in both places.

A proof that is not written gets a hole that need not be filled: two proofs of one
proposition are equal by definition.

**Lean's notation.** A part no rule reads, and every type, is shown as Lean prints it. The
printed text is given back to Lean's parser and elaborator, in the context of the part and
with no expected type, and must give the same term (auxiliary `match` functions unfolded on
both sides). If the usual printing does not, the part is printed with more and more made
explicit; if nothing gives the term back, the record is not readable. The constants of such
a part whose full name the text does not show are listed with the names of the reading.
-/

open Lean Meta Elab

namespace Readback

open Generator (jq jarr)
open Generator.Math (N conv rebuild strip)

/-- The environment with the extension states (the tables of instances, notations and
elaborators) and with the table of instances of the record at hand: the instances of the
Lean distribution, and those of the modules — with the modules they import — that declare a
constant the reading shows. Which instances a reading is checked with therefore follows
from the reading itself, not from the module the proposition stands in and not from the
other modules of the run. -/
initialize instanceEnv : IO.Ref (Option Environment) ← IO.mkRef none

/-- What the readings of the record say although nobody wrote it: an application and the
position of an argument; a constant and 1000 + the position of a universe level. -/
initialize saidRef : IO.Ref (Std.HashSet (Expr × Nat)) ← IO.mkRef {}
/-- The terms analysed, with the `stamp` they were last checked against. -/
initialize analyzedRef : IO.Ref (Std.HashMap Expr Nat) ← IO.mkRef {}
initialize letRef : IO.Ref (Std.HashMap Expr (Option (N × N × Expr))) ← IO.mkRef {}
/-- Lean's notation of a term, as printed segments, once it was checked. -/
initialize rtRef : IO.Ref (Std.HashMap Expr String) ← IO.mkRef {}
/-- Set when a part in Lean's notation could not be printed so that it reads back. -/
initialize unreadableRef : IO.Ref (Option String) ← IO.mkRef none
/-- The first part that did not read back, as Lean usually prints it. -/
initialize unreadableTextRef : IO.Ref String ← IO.mkRef ""
/-- Constants inside parts in Lean's notation whose full name the text does not show. -/
initialize leanNamesRef : IO.Ref (Array Name) ← IO.mkRef #[]
/-- How many parts needed more than the usual printing (first and second step). -/
initialize ladderRef : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

/-- The environment of all roots of the run with its extension states, untouched. -/
initialize baseEnvRef : IO.Ref (Option Environment) ← IO.mkRef none
/-- The modules outside the Lean distribution whose instances the record at hand sees. -/
initialize visibleRef : IO.Ref (Std.HashSet Nat) ← IO.mkRef {}

def distributionModule (m : Name) : Bool :=
  m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean

/-- The table of instances for the modules in `visibleRef`: every instance of another module
outside the Lean distribution is taken out, as `attribute [-instance]` does. -/
def setInstanceTable : IO Unit := do
  let some base ← baseEnvRef.get | return
  let visible ← visibleRef.get
  let names := base.header.moduleNames
  let e := Meta.instanceExtension.modifyState base fun st =>
    st.instanceNames.foldl (fun acc n _ =>
      match base.getModuleIdxFor? n with
      | some i =>
        if distributionModule names[i.toNat]! || visible.contains i.toNat then acc else acc.eraseCore n
      | none => acc) st
  instanceEnv.set (some e)

/-- The reading shows these constants: the instances of their modules count from now on. -/
def see (cs : Array Name) : IO Unit := do
  let some base ← baseEnvRef.get | return
  let names := base.header.moduleNames
  let mut visible ← visibleRef.get
  let before := visible.size
  for c in cs do
    let some m := base.getModuleIdxFor? c | continue
    let mut todo : Array Nat := #[m.toNat]
    while !todo.isEmpty do
      let i := todo.back!
      todo := todo.pop
      if visible.contains i || distributionModule names[i]! then continue
      visible := visible.insert i
      for imp in base.header.moduleData[i]!.imports do
        if let some j := names.idxOf? imp.module then todo := todo.push j
  if visible.size != before then
    visibleRef.set visible
    setInstanceTable

/-- Changes when the record says more or sees more: an analysis is valid for one value. -/
def stamp : IO Nat := do
  return (← saidRef.get).size + 100000 * (← visibleRef.get).size

def resetRecord : IO Unit := do
  visibleRef.set {}
  setInstanceTable
  convRef.set {}
  saidRef.set {}
  analyzedRef.set {}
  letRef.set {}
  rtRef.set {}
  unreadableRef.set none
  unreadableTextRef.set ""
  leanNamesRef.set #[]
  ladderRef.set (0, 0)

def inModuleEnv {α : Type} (k : MetaM α) : MetaM α := do
  match ← (instanceEnv.get : IO _) with
  | some ie => withEnv ie k
  | none => k

/-! ## Text that cannot forge the frame of a reading -/

def lineBreaking (c : Char) : Bool :=
  c.val < 0x20 || c.val == 0x7f || c.val == 0x85 || c.val == 0x2028 || c.val == 0x2029

def escChar (c : Char) : String :=
  if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
  else "\\u{" ++ String.ofList (Nat.toDigits 16 c.val.toNat) ++ "}"

/-- The signs the frame of a reading is made of. -/
def frameChars : List Char :=
  ['＝', '、', '：', '【', '】', '〔', '〕', '‹', '›', '［', '］', '（', '）', '「', '」', '▸', '↳', '。', '　']

/-- A name (of a constant, of a variable, of a field) as it is emitted, everywhere: a line
break, a control character or a sign of the frame inside it is written as an escape. -/
def safeName (s : String) : String :=
  s.foldl (fun acc c => if lineBreaking c || frameChars.contains c then acc ++ escChar c else acc.push c) ""

/-- A literal, a type or a part in Lean's notation: no line break and no sign of the frame
(Lean's notation has these signs inside quoted names and string literals only). -/
def safeLine (s : String) : String := safeName s

/-- A text of an author shown inside a line. -/
def safeAuthor (s : String) : String :=
  s.foldl (fun acc c =>
    if lineBreaking c || c == '〔' || c == '〕' || c == '【' || c == '】' || c == '▸' || c == '↳' || c == '　'
    then acc ++ escChar c else acc.push c) ""

/-- The full name of a constant, as emitted (a private name keeps its module). -/
def fullName (c : Name) : String := safeName (c.toString (escape := true))

/-! ## Printed segments -/

/-- The text of printed segments (`Generator.segsJ`). -/
def segsPlain (j : String) : String :=
  match Json.parse j with
  | .ok (.arr xs) => String.join (xs.toList.map fun x =>
      match x with
      | .str s => s
      | .arr ys => match (ys[1]? : Option Json) with | some (Json.str s) => s | _ => ""
      | _ => "")
  | _ => "…"

def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (· ≠ ""))

def isMatcherName (env : Environment) (c : Name) : Bool :=
  isMatcherCore env c || (match c with | .str _ s => s.startsWith "match_" | _ => false)

/-! ## How a part that the display model leaves in Lean's notation is read -/

inductive LeafKind where
  | var
  /-- A proposition given as an argument: read like any proposition. -/
  | read (n : N)
  | letIn (x : Name) (t : Expr) (vn bn : N) (fv : Expr) (nd : Bool)
  /-- A written number of a type that is neither Nat nor Int. -/
  | numeral (k : Nat)
  | lean

def leafKind (e : Expr) : MetaM LeafKind := do
  if e.isFVar then return .var
  if !e.isSort && (← try isProp e catch _ => pure false) then
    if let some n' ← convC e then
      match n' with
      | .leaf .. => pure ()
      | _ => return .read n'
  if let .letE x t v b nd := e then
    let r ← match (← (letRef.get : IO _))[e]? with
      | some r => pure r
      | none => do
        let r ← (try
            let vn ← conv v
            withLocalDecl x .default t fun fv => do
              let bn ← conv (b.instantiate1 fv)
              let back := Expr.letE x t (rebuild vn) ((rebuild bn).abstract #[fv]) nd
              if back == e then pure (some (vn, bn, fv)) else pure none
          catch _ => pure none : MetaM (Option (N × N × Expr)))
        letRef.modify (·.insert e r)
        pure r
    if let some (vn, bn, fv) := r then return .letIn x t vn bn fv nd
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let .lit (.natVal k) := e.getArg! 1 then return .numeral k
  return .lean

/-- How an argument that is not written is shown once the reading says it. -/
inductive SaidKind where
  | type
  | inst
  | read (n : N)
  | lean

def saidKind (a : Expr) (bi : BinderInfo) : MetaM SaidKind := do
  let isTy ← try isType a catch _ => pure false
  let isPr ← try isProp a catch _ => pure false
  if isTy && !isPr then return .type
  if bi.isInstImplicit && !a.isFVar then return .inst
  match ← convC a with
  | some n => return .read n
  | none => return .lean

/-- The names and the kinds of the first `args.size` parameters of `f`. -/
def paramsOf (f : Expr) (args : Array Expr) : MetaM (Array (Name × BinderInfo)) := do
  let mut out : Array (Name × BinderInfo) := #[]
  let mut fty ← try inferType f catch _ => return #[]
  for a in args do
    fty ← try whnf fty catch _ => pure fty
    match fty with
    | .forallE n _ b bi =>
      out := out.push (n, bi)
      fty := b.instantiate1 a
    | _ => out := out.push (`_, .default)
  return out

/-! ## The term with holes -/

structure Hole where
  key : Expr × Nat
  mvar : Expr
  orig : Expr
  /-- 0: the type of a written number; 1: an argument; 3: an instance. -/
  kind : Nat
  /-- The bound variables in scope at the place of the hole. -/
  lctx : LocalContext

structure LHole where
  key : Expr × Nat
  mvar : Level
  orig : Level

structure SkSt where
  lctx : LocalContext
  holes : Array Hole := #[]
  lholes : Array LHole := #[]

abbrev SkM := StateT SkSt MetaM

def inCtx {α : Type} (x : MetaM α) : SkM α := do
  let s ← get
  (withLCtx s.lctx #[] x : MetaM α)

def addDecl (fv : Expr) (n : Name) (ty : Expr) (bi : BinderInfo) : SkM Unit :=
  modify fun s =>
    if s.lctx.contains fv.fvarId! then s else { s with lctx := s.lctx.mkLocalDecl fv.fvarId! n ty bi }

/-- A constant with a hole for every universe level the reading does not say. -/
def constSk (e : Expr) : SkM Expr := do
  let .const c ls := e | return e
  if ls.isEmpty then return e
  let said ← (saidRef.get : IO _)
  let mut out : Array Level := #[]
  let mut i := 0
  for l in ls do
    if said.contains (e, 1000 + i) then out := out.push l
    else
      let m ← mkFreshLevelMVar
      modify fun s => { s with lholes := s.lholes.push { key := (e, 1000 + i), mvar := m, orig := l } }
      out := out.push m
    i := i + 1
  return .const c out.toList

mutual
/-- `f` applied to the arguments: a written one by its own term with holes, one that is not
written by a hole, unless the reading says it. `same`: an argument that the rule of the
reading fixes to be an earlier one (the three types of `a + b`). -/
partial def applyArgs (whole f : Expr) (items : Array (Expr ⊕ N))
    (same : Nat → Option Nat := fun _ => none) (numAt : Option Nat := none) : SkM Expr := do
  let said ← (saidRef.get : IO _)
  let mut acc := f
  let mut fty ← inCtx (try inferType f catch _ => pure (mkSort Level.zero))
  let mut vals : Array Expr := #[]
  for k in [0:items.size] do
    let fty' ← inCtx (try whnf fty catch _ => pure fty)
    let (dom?, bi) := match fty' with
      | .forallE _ d _ bi => (some d, bi)
      | _ => (none, BinderInfo.default)
    let some item := items[k]? | break
    let v ← match item with
      | Sum.inr x => sk x
      | Sum.inl a =>
        match same k with
        | some j => pure vals[j]!
        | none =>
          if said.contains (whole, k) then
            match ← inCtx (saidKind a bi) with
            | .read n => sk n
            | _ => pure a
          else match dom? with
            | none =>
              -- no place for a hole: the reading says the argument
              saidRef.modify (·.insert (whole, k))
              pure a
            | some d =>
              let m ← inCtx (mkFreshExprMVar (some d))
              let proof ← inCtx (try isProof a catch _ => pure false)
              unless proof do
                let kind := if numAt == some k then 0 else if bi.isInstImplicit then 3 else 1
                modify fun s => { s with holes := s.holes.push { key := (whole, k), mvar := m, orig := a, kind, lctx := s.lctx } }
              pure m
    vals := vals.push v
    acc := mkApp acc v
    fty ← match fty' with
      | .forallE _ _ b _ => pure (b.instantiate1 v)
      | _ => inCtx (try inferType acc catch _ => pure fty')
  return acc

/-- The term a reading stands for, with a hole at every place the reading does not say. -/
partial def sk (n : N) : SkM Expr := do
  match n with
  | .var fv => return fv
  | .const e _ => constSk e
  | .lit e _ _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      applyArgs e (← constSk e.getAppFn)
        #[.inl (e.getArg! 0), .inr (.leaf (e.getArg! 1) ""), .inl (e.getArg! 2)] (numAt := some 0)
    else return e
  | .leaf e _ =>
    match ← inCtx (leafKind e) with
    | .var | .lean => return e
    | .read n' => sk n'
    | .numeral _ =>
      applyArgs e (← constSk e.getAppFn)
        #[.inr (.leaf (e.getArg! 0) ""), .inr (.leaf (e.getArg! 1) ""), .inl (e.getArg! 2)]
    | .letIn x t vn bn fv nd =>
      let vs ← sk vn
      let outer := (← get).lctx
      addDecl fv x t .default
      let bs ← sk bn
      let lam ← inCtx (mkLambdaFVars #[fv] bs)
      modify fun s => { s with lctx := outer }
      return .letE x t vs lam.bindingBody! nd
  | .op rule head cs =>
    let whole := rebuild n
    if rule == "imp" then return .forallE `a (← sk cs[0]!) (← sk cs[1]!) .default
    let f ← constSk head.getAppFn
    let hargs := head.getAppArgs
    if rule == "list" then
      let hd ← applyArgs whole f #[.inl hargs[0]!]
      let nil := mkApp (.const ``List.nil f.constLevels!) hd.appArg!
      let mut elems : Array Expr := #[]
      for c in cs do elems := elems.push (← sk c)
      return elems.foldr (fun x acc => mkApp2 hd x acc) nil
    let arith := ["add-", "sub-", "mul-", "div-", "mod-"].any (fun pre => rule.startsWith pre) && hargs.size == 4
    applyArgs whole f (hargs.map Sum.inl ++ cs.map Sum.inr)
      (same := fun k => if arith && (k == 1 || k == 2) then some 0 else none)
  | .app _ fn args =>
    let whole := rebuild n
    let f ← match fn with
      | .const e _ => constSk e
      | _ => sk fn
    applyArgs whole f args
  | .proj head x _ _ =>
    let whole := rebuild n
    applyArgs whole (← constSk head.getAppFn) (head.getAppArgs.map Sum.inl ++ #[Sum.inr x])
  | .bind kind wrap name bi ty _ fv _ prop body =>
    -- a premise with a named proof is read; any other type is shown in Lean's notation
    let tyS ← if kind == "all" && prop then
        (match ← inCtx (convC ty) with
          | some tn => sk tn
          | none => pure ty)
      else pure ty
    -- a hole is made in the scope of the binders around it, and of no other
    let outer := (← get).lctx
    addDecl fv name ty bi
    let bs ← sk body
    let r ← if kind == "lam" then inCtx (mkLambdaFVars #[fv] bs)
      else if kind == "ex" then pure (mkApp (wrap.getD default) (← inCtx (mkLambdaFVars #[fv] bs)))
      else
        match ← inCtx (mkForallFVars #[fv] bs) with
        | .forallE x _ b i => pure (.forallE x tyS b i)
        | r => pure r
    modify fun s => { s with lctx := outer }
    return r
end

/-- Is a hole filled with its original? The same term, or one that differs from it only in
what Lean itself treats as transparent everywhere: abbreviations (`abbrev`, reducible
definitions) unfolded, and proofs of one proposition. Ordinary definitions and instances
are not unfolded: two instances with the same body are different terms here. -/
def filledWith (v orig : Expr) : MetaM Bool := do
  if v == orig then return true
  if v.hasMVar then return false
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 })
      (withReducible (isDefEq v orig)))
    (fun _ => pure false)

def localInstancesOf (lctx : LocalContext) : MetaM LocalInstances := do
  let mut insts : LocalInstances := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    if let some cls ← (try isClass? d.type catch _ => pure none) then
      insts := insts.push { className := cls, fvar := d.toExpr }
  return insts

/-- One run of the procedure. `none`: every hole is filled with its original. Otherwise the
place the reading has to say next: the type of a written number first, then an argument,
then a universe level, then an instance; among equals the first in the order of reading. -/
def analyzeOnce (n : N) : MetaM (Option (Expr × Nat)) := do
  let saved ← saveState
  try
    let (skel, st) ← (sk n).run { lctx := ← getLCtx }
    let mut shown := (← instantiateMVars skel).getUsedConstants
    for d in st.lctx do shown := shown ++ d.type.getUsedConstants
    see shown
    if (← IO.getEnv "READBACK_TRACE").isSome then
      IO.eprintln s!"skeleton: {← ppExpr (← instantiateMVars skel)}"
    inModuleEnv do
      let mut go := true
      let mut fuel := 4 * st.holes.size + 8
      while go && fuel > 0 do
        go := false
        fuel := fuel - 1
        try check (← instantiateMVars skel) catch ex =>
          if (← IO.getEnv "READBACK_TRACE").isSome then
            IO.eprintln s!"check: {← ex.toMessageData.toString}"
        for h in st.holes do
          let v ← instantiateMVars h.mvar
          unless v.hasExprMVar do continue
          let insts ← withLCtx h.lctx #[] (localInstancesOf h.lctx)
          let done ← withLCtx h.lctx insts do
            let ty ← instantiateMVars (← inferType h.mvar)
            if (← try isClass? ty catch _ => pure none).isSome then
              if let some r ← (try synthInstance? ty catch _ => pure none) then
                if ← (try isDefEq v r catch _ => pure false) then
                  return (← instantiateMVars h.mvar) != v
            return false
          if done then go := true
        unless go do
          -- Lean's default: a number whose type nothing fixes is a natural number
          for h in st.holes do
            if h.kind == 0 && !go then
              let v ← instantiateMVars h.mvar
              if v.getAppFn.isMVar then
                if ← withLCtx h.lctx #[] (try isDefEq v (mkConst ``Nat) catch _ => pure false) then go := true
      let mut best : Option (Nat × (Expr × Nat)) := none
      for h in st.holes do
        let v ← instantiateMVars h.mvar
        if !(← withLCtx h.lctx #[] (filledWith v h.orig)) then
          if (best.map (fun b => decide (b.1 > h.kind))).getD true then best := some (h.kind, h.key)
      for l in st.lholes do
        let v ← instantiateLevelMVars l.mvar
        if !(v == l.orig || v.isEquiv l.orig) then
          if (best.map (fun b => decide (b.1 > 2))).getD true then best := some (2, l.key)
      return best.map (·.2)
  finally saved.restore

/-- Run the procedure for a term the record reads, saying more until nothing is left that
the procedure does not fill with its original. -/
def ensureAnalyzed (n : N) : MetaM Unit := do
  let e := rebuild n
  if (← (analyzedRef.get : IO _))[e]? == some (← stamp) then return
  -- a reading whose check did not run to its end is no reading
  let giveUp (why : String) : MetaM Unit := do
    if (← (unreadableRef.get : IO _)).isNone then
      unreadableRef.set (some why)
      unreadableTextRef.set (oneLine (toString (← ppExpr e)))
  let mut fuel := 4000
  let mut done := false
  while fuel > 0 && !done do
    fuel := fuel - 1
    match ← (try (some <$> analyzeOnce n) catch _ => pure none) with
    | none => giveUp "reading-not-checked"; done := true
    | some none => done := true
    | some (some key) =>
      if (← (saidRef.get : IO _)).contains key then giveUp "reading-not-checked"; done := true
      else saidRef.modify (·.insert key)
  unless done do giveUp "reading-not-checked"
  analyzedRef.modify (·.insert e (← stamp))

/-! ## Lean's notation that reads back -/

def unfoldMatchers (e : Expr) : CoreM Expr := do
  let env ← getEnv
  Core.transform e (pre := fun e => do
    if let .const c ls := e.getAppFn then
      if isMatcherName env c then
        if let some ci := env.find? c then
          if let some v := ci.value? then
            if ci.levelParams.length == ls.length then
              return .visit ((v.instantiateLevelParams ci.levelParams ls).beta e.getAppArgs)
    return .continue)

/-- Does `text`, parsed and elaborated in the context at hand with no expected type, give
`e`? -/
def readsBack (e : Expr) (text : String) : MetaM Bool := do
  let saved ← saveState
  try
    -- every constant of a part in Lean's notation is shown: in the text or in the names line
    let mut shown := e.getUsedConstants
    for d in ← getLCtx do shown := shown ++ d.type.getUsedConstants
    see shown
    inModuleEnv do
      let env ← getEnv
      match Parser.runParserCategory env `term text with
      | .error _ => return false
      | .ok stx =>
        let lctx ← getLCtx
        let insts ← localInstancesOf lctx
        let lps := (collectLevelParams {} e).params.toList
        let v ← withLCtx lctx insts (Term.TermElabM.run' (Term.withLevelNames lps do
            let v ← Term.elabTerm stx none
            Term.synthesizeSyntheticMVarsNoPostponing
            instantiateMVars v))
        if v.hasMVar || v.hasSyntheticSorry || v.hasSorry then return false
        if v == e then return true
        return (← unfoldMatchers v) == (← unfoldMatchers e)
  catch _ => return false
  finally saved.restore

def ladder : List (Options → Options) :=
  let o1 (o : Options) : Options :=
    ((o.setBool `pp.fullNames true).setBool `pp.funBinderTypes true).setBool `pp.numericTypes true
  let o2 (o : Options) : Options :=
    ((((((((o1 o).setBool `pp.explicit true).setBool `pp.universes true).setBool `pp.natLit true).setBool
      `pp.proofs true).setBool `pp.match false).setBool `pp.structureInstances false).setBool
      `pp.fieldNotation false).setBool `pp.coercions false
  [o1, o2]

/-- The pieces of an identifier-like token of a printed text. -/
def tokensOf (s : String) : List String :=
  ((s.replace ".{" " {").split (fun (c : Char) => c.isWhitespace || "()[]{},;:@|".toList.contains c)).toList.map (·.toString)

/-- Lean's notation of a term, as printed segments, checked to read back. -/
def leanSegs (e : Expr) : MetaM String := do
  if let some s := (← (rtRef.get : IO _))[e]? then return s
  -- a variable whose name cannot be written (`x✝`) is printed and read by its plain name,
  -- as the rest of the reading shows it; if that name then means another variable, the
  -- text does not read back
  let lctx ← getLCtx
  let lctx := lctx.foldl (fun l d =>
    if d.userName.hasMacroScopes then l.setUserName d.fvarId d.userName.eraseMacroScopes else l) lctx
  withLCtx lctx (← getLocalInstances) do
    let s0 ← Generator.segsOrText e
    let mut out := s0
    let mut ok ← readsBack e (oneLine (segsPlain s0))
    let mut step := 0
    for f in ladder do
      unless ok do
        step := step + 1
        let t ← (try inModuleEnv (withOptions f (do pure (oneLine ((← ppExpr e).pretty 100000))))
          catch _ => pure "…" : MetaM String)
        if (← IO.getEnv "READBACK_TRACE").isSome then
          IO.eprintln s!"ladder {step}: {t}\n  of: {e}"
        if !ok && (← readsBack e t) then
          out := jarr [jq t]
          ok := true
          let s := step
          ladderRef.modify fun (a, b) => if s == 1 then (a + 1, b) else (a, b + 1)
    unless ok do
      if (← (unreadableRef.get : IO _)).isNone then
        unreadableRef.set (some "notation-does-not-read-back")
        unreadableTextRef.set (oneLine (segsPlain s0))
    let toks := tokensOf (oneLine (segsPlain out))
    for c in e.getUsedConstants do
      let full := c.toString (escape := true)
      unless toks.contains full do
        leanNamesRef.modify fun a => if a.contains c then a else a.push c
    rtRef.modify (·.insert e out)
    return out

end Readback
