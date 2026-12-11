import Lean
import Generator.Pretty
import Generator.Math
import Flowtract.Table

/-!
# Views of a declaration: condition structure, table, data structure

Each view is derived from the checked declaration alone. Nothing is read from a name, a
comment or a convention, and nothing is added that the declaration does not say.

* **Condition structure** (`tree`): the connectives of a proposition — for all, there
  is, premise, and, or, not, exactly when — as a tree; everything else is a leaf, shown
  in Lean's notation. A conjunction is a list of conditions, not a sequence of steps.
* **Table** (`table`): a function all of whose arguments range over finite types,
  evaluated on every input. The inputs are enumerated here; that the enumeration is
  complete is a proposition (`∀ x, List.Mem x inputs`) whose proof term is built here
  and **checked by the Lean kernel**, and every row is checked by the kernel to be the
  value of the function (definitional equality). The folded table is shown only if it
  passes `Flowtract.Table.agrees`, run as the definition of the formal specification.
* **Data structure** (`fields`): the constructors of a type with their fields.

Where a table cannot be made, the reason is given instead; nothing is guessed.
-/

open Lean Meta

namespace Generator.Views

open Generator

/-! ## Condition structure -/

/-- The tree, and its outline: the connectives only, as a text that is compared with the
outline of the structure the formal specification gives (`Catalog.ofTm`). -/
partial def tree (e : Expr) : MetaM (String × String) := do
  let e := e.consumeMData
  let leaf : MetaM (String × String) := do
    let head := match e.getAppFn.consumeMData with
      | .const n _ => jq (n.toString (escape := true))
      | _ => "null"
    return (jobj [("k", jq "leaf"), ("text", ← segsOrText e), ("head", head)], "·")
  let two (k : String) (a b : Expr) : MetaM (String × String) := do
    let (ja, sa) ← tree a
    let (jb, sb) ← tree b
    return (jobj [("k", jq k), ("c", jarr [ja, jb])], k ++ "(" ++ sa ++ "," ++ sb ++ ")")
  match e with
  | .forallE n ty b bi =>
    let prop ← try isProp ty catch _ => pure false
    let dep := b.hasLooseBVar 0
    withLocalDecl n bi ty fun fv => do
      let (jb, sb) ← tree (b.instantiate1 fv)
      if dep then
        return (jobj [("k", jq "all"), ("var", jq n.toString), ("bk", toString (bkNat bi)),
          ("prop", if prop then "true" else "false"), ("type", ← segsOrText ty), ("c", jarr [jb])],
          "all(" ++ sb ++ ")")
      else if prop then
        let (ja, sa) ← tree ty
        return (jobj [("k", jq "imp"), ("c", jarr [ja, jb])], "imp(" ++ sa ++ "," ++ sb ++ ")")
      else leaf
  | _ =>
    if e.isAppOfArity ``And 2 then two "and" e.appFn!.appArg! e.appArg!
    else if e.isAppOfArity ``Or 2 then two "or" e.appFn!.appArg! e.appArg!
    else if e.isAppOfArity ``Iff 2 then two "iff" e.appFn!.appArg! e.appArg!
    else if e.isAppOfArity ``Not 1 then do
      let (ja, sa) ← tree e.appArg!
      return (jobj [("k", jq "not"), ("c", jarr [ja])], "not(" ++ sa ++ ")")
    else if e.isAppOfArity ``Exists 2 then
      match e.appArg! with
      | .lam n ty b bi =>
        if ty == e.appFn!.appArg! then
          withLocalDecl n bi ty fun fv => do
            let (jb, sb) ← tree (b.instantiate1 fv)
            return (jobj [("k", jq "ex"), ("var", jq n.toString), ("type", ← segsOrText ty),
              ("c", jarr [jb])], "ex(" ++ sb ++ ")")
        else leaf
      | _ => leaf
    else leaf

open Flowtract.Catalog in
/-- The outline of the structure of the formal specification. Premises that are not
propositions (`fn`) and everything that is not a connective are leaves. -/
partial def outline : Node → String
  | .all _ _ _ _ b => "all(" ++ outline b ++ ")"
  | .imp _ _ a b => "imp(" ++ outline a ++ "," ++ outline b ++ ")"
  | .and a b => "and(" ++ outline a ++ "," ++ outline b ++ ")"
  | .or a b => "or(" ++ outline a ++ "," ++ outline b ++ ")"
  | .iff a b => "iff(" ++ outline a ++ "," ++ outline b ++ ")"
  | .not a => "not(" ++ outline a ++ ")"
  | .ex _ _ _ _ b => "ex(" ++ outline b ++ ")"
  | .mdata _ e => outline e
  | _ => "·"

/-- The tree of a statement; of a definition whose body is a proposition: of that body,
under its parameters. -/
def treeOf (ci : ConstantInfo) (expected bodyExpected : Option String) : MetaM (Option String) := do
  let wrap (j s : String) (extra : List (String × String)) : String :=
    jobj ([("tree", j), ("agrees", match expected with
      | some x => if x == s then "true" else "false"
      | none => "null")] ++ extra)
  try
    match ci with
    | .thmInfo _ | .axiomInfo _ =>
      let (j, s) ← tree ci.type
      return some (wrap j s [("of", jq "statement"), ("by", jq "spec")])
    | .defnInfo v =>
      lambdaTelescope v.value fun xs b => do
        if !(← isProp b) then return none
        let (j, sb) ← tree b
        let ps ← xs.toList.mapM fun x => do
          let d ← x.fvarId!.getDecl
          return jarr [jq d.userName.toString, toString (bkNat d.binderInfo), ← segsOrText d.type]
        return some (jobj [("tree", j), ("agrees", match bodyExpected with
          | some x => if x == sb then "true" else "false"
          | none => "null"), ("of", jq "body"), ("by", jq "formula"), ("params", jarr ps)])
    | _ => return none
  catch _ => return none

/-! ## Finite types -/

/-- Why there is no table. -/
structure Reason where
  code : String
  detail : String := ""

abbrev M := MetaM

/-- No table: the reason travels as the message of the exception, `code|detail`. -/
def fail {α : Type} (code : String) (detail : String := "") : M α :=
  throwError "{code}|{detail}"

def maxInputs : Nat := 512

def typeText (e : Expr) : MetaM String := do
  try return (← ppExpr e).pretty 200 catch _ => return "?"

structure Ind where
  name : Name
  levels : List Level
  params : Array Expr
  val : InductiveVal

/-- The type as a non-recursive inductive type without indices, in `Type`. -/
def asInd (ty : Expr) : M Ind := do
  let t ← (whnf ty : MetaM Expr)
  let bad {α : Type} (code : String) : M α := do fail code (← typeText ty)
  let .const n ls := t.getAppFn | bad "not-finite"
  let some (.inductInfo iv) := (← getEnv).find? n | bad "not-finite"
  if iv.isRec || iv.numIndices != 0 || iv.all.length != 1 || iv.isNested then bad "not-finite"
  if t.getAppNumArgs != iv.numParams then bad "not-finite"
  let s ← (inferType t : MetaM Expr)
  unless s == .sort (.succ .zero) do bad "not-finite"
  return { name := n, levels := ls, params := t.getAppArgs, val := iv }

/-- The types of the fields of a constructor; none may depend on another. -/
def fieldTypes (i : Ind) (ctor : Name) : M (List (Name × Expr)) := do
  let some (.ctorInfo cv) := (← getEnv).find? ctor | fail "not-finite"
  let ty ← (instantiateForall (cv.type.instantiateLevelParams i.val.levelParams i.levels) i.params : MetaM Expr)
  let rec go (t : Expr) (acc : List (Name × Expr)) : M (List (Name × Expr)) := do
    match t with
    | .forallE n d b _ =>
      if b.hasLooseBVars then fail "not-finite" (ctor.getPrefix.toString)
      go b ((n, d) :: acc)
    | _ => return acc.reverse
  go ty []

/-- Every value of the type, as closed constructor terms. -/
partial def enumerate (ty : Expr) (depth : Nat := 0) : M (Array Expr) := do
  if depth > 16 then fail "not-finite" (← typeText ty)
  let i ← asInd ty
  let mut out : Array Expr := #[]
  for c in i.val.ctors do
    let fs ← fieldTypes i c
    let mut partials : Array Expr := #[mkAppN (.const c i.levels) i.params]
    for (_, ft) in fs do
      if ← (isProp ft : MetaM Bool) then fail "not-finite" (← typeText ty)
      let vs ← enumerate ft (depth + 1)
      if partials.size * vs.size > maxInputs then
        fail "too-many" (toString maxInputs)
      partials := partials.flatMap fun p => vs.map fun v => mkApp p v
    out := out ++ partials
    if out.size > maxInputs then fail "too-many" (toString maxInputs)
  return out

/-! ## Completeness of an enumeration, as a term for the kernel -/

def mkMem (ty x l : Expr) : Expr := mkApp3 (.const ``List.Mem [.zero]) ty x l

/-- `casesOn` on the variable, then on the fields of each constructor, down to closed
terms; there, the position of the term in the list gives the proof. -/
partial def proveMem (ty l : Expr) (at' : Expr → Option Expr) (t : Expr) :
    List Expr → M Expr
  | [] => do
    match at' t with
    | some p => return p
    | none => fail "internal" ("a value is missing from the enumeration")
  | v :: rest => do
    let i ← asInd (← (inferType v : MetaM Expr))
    let motive ← (mkLambdaFVars #[v] (mkMem ty t l) : MetaM Expr)
    let mut minors : Array Expr := #[]
    for c in i.val.ctors do
      let fs ← fieldTypes i c
      let decls := fs.toArray.map fun (n, d) => (n, fun (_ : Array Expr) => (pure d : MetaM Expr))
      let m ← withLocalDeclsD decls fun xs => do
        let val := mkAppN (mkAppN (.const c i.levels) i.params) xs
        let p ← proveMem ty l at' (t.replaceFVar v val) (xs.toList ++ rest)
        (mkLambdaFVars xs p : MetaM Expr)
      minors := minors.push m
    return mkAppN (.const (i.name ++ `casesOn) (.zero :: i.levels)) (i.params ++ #[motive, v] ++ minors)

def kernelOk {α : Type} (r : Except Kernel.Exception α) : Option α :=
  match r with
  | .ok a => some a
  | .error _ => none

/-- The values of the type, with the kernel's check that no value is missing. -/
def complete (ty : Expr) : M (Array Expr) := do
  let vs ← enumerate ty
  let nil := mkApp (.const ``List.nil [.zero]) ty
  -- the lists from each position on
  let mut suffix : Array Expr := #[nil]
  for v in vs.reverse do
    suffix := suffix.push (mkApp3 (.const ``List.cons [.zero]) ty v suffix.back!)
  let sfx := suffix.reverse
  let l := sfx[0]!
  let mut index : Std.HashMap Expr Nat := {}
  for h : k in [0:vs.size] do
    index := index.insertIfNew vs[k] k
  if index.size != vs.size then fail "internal" ("a value is enumerated twice")
  let at' (t : Expr) : Option Expr := (index[t]?).map fun k => Id.run do
    let mut p := mkApp3 (.const ``List.Mem.head [.zero]) ty vs[k]! sfx[k + 1]!
    for j in (List.range k).reverse do
      p := mkApp5 (.const ``List.Mem.tail [.zero]) ty vs[k]! vs[j]! sfx[j + 1]! p
    return p
  let proof ← withLocalDeclD `x ty fun x => do
    let p ← proveMem ty l at' x [x]
    (mkLambdaFVars #[x] p : MetaM Expr)
  let stmt := Expr.forallE `x ty (mkMem ty (.bvar 0) l) .default
  let env ← getEnv
  match kernelOk (Kernel.check env {} proof) with
  | some t =>
    if kernelOk (Kernel.isDefEq env {} t stmt) == some true then return vs
    else fail "internal" ("the kernel did not accept the completeness proof")
  | none => fail "internal" ("the kernel did not accept the completeness proof")

/-! ## Values -/

/-- The value of a closed term: constructors and literals only, by the kernel's
evaluation. -/
partial def value (e : Expr) (fuel : Nat := 4000) : M Expr := do
  if fuel == 0 then fail "no-value"
  let env ← getEnv
  let some w := kernelOk (Kernel.whnf env {} e) | fail "no-value"
  match w.getAppFn with
  | .const c _ =>
    let some (.ctorInfo cv) := env.find? c | fail "no-value"
    let args := w.getAppArgs
    let mut out : Array Expr := #[]
    for h : k in [0:args.size] do
      if k < cv.numParams then out := out.push args[k]
      else out := out.push (← value args[k] (fuel / 2 + 1))
    return mkAppN w.getAppFn out
  | .lit _ => return w
  | _ => fail "no-value"

/-- A name a person wrote; a generated one (of a pattern-matching definition) is shown by
its position. -/
def shownName (n : Name) (pos : Nat) : String :=
  if n.hasMacroScopes || n.isAnonymous then "#" ++ toString pos else n.toString

def text (e : Expr) : MetaM String := do
  try return (← ppExpr e).pretty 100000 catch _ => return "?"

/-- The cells of a value of the type (`none`: the cells of a part that the value does
not have, all empty). A type whose constructors have no fields is one cell. The fields of
a type with one constructor are cells of their own. Otherwise: one cell for the
constructor, then the cells of the fields of every constructor. -/
partial def cells (ty : Expr) (e : Option Expr) : M (Array String) := do
  let i ← asInd ty
  let mut fields : List (Name × List (Name × Expr)) := []
  for c in i.val.ctors do
    fields := fields ++ [(c, ← fieldTypes i c)]
  if fields.all (·.2.isEmpty) then
    return #[← match e with | some x => text x | none => pure ""]
  let single := fields.length == 1
  let mut out : Array String := #[]
  let head := e.bind fun x => match x.getAppFn with | .const c _ => some c | _ => none
  if !single then out := out.push ((head.map fun c => c.componentsRev.head!.toString).getD "")
  for (c, fs) in fields do
    let args := e.map (·.getAppArgs.extract i.val.numParams)
    let mut k := 0
    for (_, ft) in fs do
      let a := if head == some c then args.bind (·[k]?) else none
      out := out ++ (← cells ft a)
      k := k + 1
  return out

/-- The headings of the columns `cells` gives. -/
partial def headings (pre : String) (ty : Expr) : M (Array String) := do
  let i ← asInd ty
  let mut fields : List (List (Name × Expr)) := []
  for c in i.val.ctors do
    fields := fields ++ [← fieldTypes i c]
  if fields.all (·.isEmpty) then return #[pre]
  let mut out : Array String := #[]
  if fields.length != 1 then out := out.push pre
  for fs in fields do
    let mut k := 1
    for (n, ft) in fs do
      out := out ++ (← headings (pre ++ "." ++ shownName n k) ft)
      k := k + 1
  return out

/-! ## Folding -/

open Flowtract.Table in
/-- One column folded: a row gets "any" in the column if, with it, the row still gives
the result of every input it applies to. Rows that become equal are kept once. -/
def foldColumn (full : List Row) (j : Nat) (rows : List Folded) : List Folded := Id.run do
  let mut out : Array Folded := #[]
  for r in rows do
    let cand : Folded := (r.1.set j .any, r.2)
    -- a part the input does not have stays as it is: "any" would read as if it had one
    let ok := r.1[j]? != some (.value "") &&
      full.all fun f => !applies cand.1 f.1 || f.2 == cand.2
    let r' := if ok then cand else r
    if !out.contains r' then out := out.push r'
  return out.toList

open Flowtract.Table in
def fold (width : Nat) (full : List Row) : List Folded := Id.run do
  let mut rows : List Folded := full.map fun r => (r.1.map .value, r.2)
  for j in (List.range width).reverse do
    rows := foldColumn full j rows
  -- a row that another row covers says nothing more
  return rows

/-! ## Table of a function -/

open Flowtract.Table in
def tableOf (ci : ConstantInfo) : M String := do
  let .defnInfo v := ci | fail "skip"
  unless ci.levelParams.isEmpty do fail "skip"
  -- explicit arguments only, none depending on another
  let rec args (t : Expr) (acc : List (Name × Expr)) : M (List (Name × Expr) × Expr) := do
    match t with
    | .forallE n d b bi =>
      if bi != .default then fail "skip"
      if b.hasLooseBVars then fail "skip"
      args b ((n, d) :: acc)
    | _ => return (acc.reverse, t)
  let (as, res) ← args v.type []
  if as.isEmpty then fail "skip"
  if ← (isProp res : MetaM Bool) then fail "skip"
  if (← (whnf res : MetaM Expr)).isSort || (← (whnf res : MetaM Expr)).isForall then
    fail "skip"
  -- one type of all arguments: nested pairs
  let prodTy := as.dropLast.foldr (fun (_, d) acc => mkApp2 (.const ``Prod [.zero, .zero]) d acc)
    (as.getLast!.2)
  let mut heads : Array String := #[]
  let mut cols : Array String := #[]
  let mut argsJ : Array String := #[]
  let mut pos := 1
  let headName (t : Expr) : String := match t.getAppFn with
    | .const c _ => c.toString (escape := true)
    | _ => ""
  for (n, d) in as do
    let hs ← headings (shownName n pos) d
    heads := heads ++ hs
    cols := cols ++ hs.map fun _ => toString (pos - 1)
    argsJ := argsJ.push (jarr [jq (shownName n pos), jq (← (typeText d : MetaM String)), jq (headName d)])
    pos := pos + 1
  let inputs ← complete prodTy
  let env ← getEnv
  let fn : Expr := .const ci.name []
  let mut full : Array (List String × String) := #[]
  for i in inputs do
    -- the components of the nested pair
    let mut comps : Array Expr := #[]
    let mut cur := i
    for _ in [0:as.length - 1] do
      comps := comps.push cur.appFn!.appArg!
      cur := cur.appArg!
    comps := comps.push cur
    let call := mkAppN fn comps
    let r ← value call
    unless kernelOk (Kernel.isDefEq env {} call r) == some true do
      fail "internal" ("the kernel did not accept a row")
    let mut cs : Array String := #[]
    for (c, (_, d)) in comps.toList.zip as do
      cs := cs ++ (← cells d (some c))
    if cs.size != heads.size then fail "internal" ("columns")
    full := full.push (cs.toList, ← (text r : MetaM String))
  let rows := full.toList
  -- different inputs must read differently, or "any" could not be checked by text
  if (rows.map (·.1)).eraseDups.length != rows.length then
    fail "internal" ("two inputs are printed alike")
  let folded := fold heads.size rows
  let ok := agrees folded rows && folded.length < rows.length
  let rowJ (r : List String × String) : String := jarr (r.1.map jq ++ [jq r.2])
  let foldJ (r : Folded) : String :=
    jarr ((r.1.map fun | .value t => jq t | .any => "null") ++ [jq r.2])
  return jobj [("columns", jarr (heads.toList.map jq)), ("args", jarr argsJ.toList),
    ("cols", jarr cols.toList), ("resultName", jq (headName res)), ("result", jq (← (typeText res : MetaM String))),
    ("inputs", toString rows.length), ("rows", jarr (rows.map rowJ)),
    ("folded", if ok then jarr (folded.map foldJ) else "null")]

/-! ## Data structure -/

def fieldsOf (ci : ConstantInfo) : MetaM (Option String) := do
  let .inductInfo iv := ci | return none
  try
    let mut ctors : List String := []
    for c in iv.ctors do
      let some (.ctorInfo cv) := (← getEnv).find? c | return none
      let j ← forallTelescope cv.type fun xs _ => do
        let fs ← (xs.toList.drop cv.numParams).mapM fun x => do
          let d ← x.fvarId!.getDecl
          return jarr [jq d.userName.toString, ← segsOrText d.type]
        return jobj [("name", jq (c.toString (escape := true))),
          ("short", jq (c.componentsRev.head!.toString)), ("fields", jarr fs)]
      ctors := ctors ++ [j]
    return some (jobj [("structure", if iv.ctors.length == 1 && !iv.isRec then "true" else "false"),
      ("constructors", jarr ctors)])
  catch _ => return none

/-! ## All views of the declarations a person wrote -/

def viewsOf (ci : ConstantInfo) (expected : Option String) : MetaM String := do
  let m ← Math.mathOf ci
  let t ← treeOf ci expected (m.bind (·.2))
  let f ← fieldsOf ci
  let table ← try
      pure (some (← tableOf ci))
    catch e =>
      let m ← e.toMessageData.toString
      match m.splitOn "|" with
      | code :: rest =>
        if code == "skip" then pure none
        else pure (some (jobj [("none", jq code), ("detail", jq ("|".intercalate rest))]))
      | [] => pure none
  let o (x : Option String) : String := x.getD "null"
  return jobj [("tree", o t), ("fields", o f), ("table", o table), ("math", o (m.map (·.1)))]

def all (env : Environment) (names : List (String × Name))
    (expected : Std.HashMap String String) : IO (Std.HashMap String String) := do
  let mut out : Std.HashMap String String := {}
  for (s, n) in names do
    let some ci := env.find? n | continue
    let ctx : Core.Context :=
      { fileName := "<catalog>", fileMap := default, maxHeartbeats := 0
        currNamespace := n.getPrefix, openDecls := [] }
    try
      let (j, _) ← ((viewsOf ci expected[s]?).run' {}).toIO ctx { env }
      out := out.insert s j
    catch _ => pure ()
  return out

end Generator.Views
