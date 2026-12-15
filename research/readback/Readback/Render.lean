import Readback.Model
import Readback.Vocab

/-!
# From the reading model to a reading

A reading is a tree of nodes (`Node`); a node has a line of segments (`Seg`) and child
nodes. Every segment says where it comes from:

* `fixed` — a phrase of the tables of `Readback.Vocab` (mechanical);
* `var`, `const` — an identifier of the specification, as written (the name is the
  author's, its place is mechanical);
* `lit` — a written number or text;
* `ty` — a type, in Lean's notation;
* `lean` — a part no rule reads, in Lean's notation, with a reason code;
* `sub` — the reading of a sub-term, with the path of that sub-term in the display model,
  the rule that read it and its class (`fixed`, `named`, `lean`, `benign`, `var`, `lit`);
* `alias` — a sub-term shown under a display alias (the full reading is inside).

Texts of documentation comments never occur in a node: they are given beside the reading
(legend of variables, glossary), marked as written by the author.
-/

open Lean Meta

namespace Readback

open Generator (jq jarr jobj)
open Generator.Math (N conv rebuild strip)

/-- The environment with the instance tables loaded, used for one question only: which
instance does instance resolution find for a type. (The readings are made in an environment
loaded without extension states, as the catalog generator does.) -/
initialize instanceEnv : IO.Ref (Option Environment) ← IO.mkRef none

inductive Seg where
  | fixed (s : String)
  | var (s : String)
  | const (shown full : String)
  | lit (s : String)
  /-- A type in Lean's notation: pieces of text, a piece that names a constant with its
  full name. -/
  | ty (parts : Array (String × String))
  | lean (s why : String)
  | sub (path rule cls : String) (segs : Array Seg)
  | alias (id : Nat) (inner : Seg)
  deriving Inhabited

inductive Node where
  /-- `expand`: the name of the unfolded definition, the unfolded term in Lean's notation,
  its formula (JSON of the display model) and its reading. -/
  | mk (kind rule path : String) (head : Array Seg) (items : Array Node)
      (expand : Option (String × String × String × Node))
  deriving Inhabited

def Node.items : Node → Array Node | .mk _ _ _ _ items _ => items
def Node.head : Node → Array Seg | .mk _ _ _ head _ _ => head
def Node.kind : Node → String | .mk kind .. => kind

/-! ## Text -/

/-- A name or a literal never breaks a line of a reading: a line break inside it is written
as `\\n` (a name with a line break could otherwise forge a line). -/
def noBreak (s : String) : String := (s.replace "\n" "\\n").replace "\r" "\\r"

partial def Seg.text : Seg → String
  | .fixed s => s
  | .var s | .lit s => noBreak s
  | .ty parts => String.join (parts.toList.map (·.2))
  | .const s _ => noBreak s
  | .lean s _ => "‹" ++ s ++ "›"
  | .sub _ _ _ segs => String.join (segs.toList.map Seg.text)
  | .alias id _ => "【式" ++ toString id ++ "】"

def segsText (segs : Array Seg) : String := String.join (segs.toList.map Seg.text)

/-- The lines of a reading. `unfold`: with the unfolded definitions below their
applications; without, an application that can be unfolded ends with the mark `▸`. -/
partial def Node.lines (unfold : Bool) (indent : String) (bullet : Bool) : Node → List String
  | .mk _ _ _ head items expand =>
    let h := segsText head
    let mark := if !unfold && expand.isSome then " ▸" else ""
    -- a block without a line of its own (a condition of several steps) that is a member of
    -- a list gets the frame line `nested`, so that the list shows where it begins
    let framed := h == "" && bullet
    let own := if framed then [indent ++ "・" ++ logicPhrase "nested"]
      else if h == "" then [] else [indent ++ (if bullet then "・" else "") ++ h ++ mark]
    let inner := if h == "" && !framed then indent else indent ++ "　"
    let kids := items.toList.flatMap (Node.lines unfold inner (h != ""))
    let ex := match expand with
      | none => []
      | some (name, _, _, node) =>
        if unfold then [inner ++ "↳ " ++ name ++ logicPhrase "unfold"] ++ node.lines unfold (inner ++ "　") false
        else []
    own ++ kids ++ ex

def Node.text (n : Node) (unfold : Bool := true) : String := "\n".intercalate (n.lines unfold "" false)

/-! ## JSON -/

partial def Seg.json : Seg → String
  | .fixed s => jobj [("t", jq "fixed"), ("s", jq s)]
  | .var s => jobj [("t", jq "var"), ("s", jq (noBreak s))]
  | .const s full => jobj [("t", jq "const"), ("s", jq (noBreak s)), ("n", jq full)]
  | .lit s => jobj [("t", jq "lit"), ("s", jq (noBreak s))]
  | .ty parts => jobj [("t", jq "type"), ("s", jq (String.join (parts.toList.map (·.2)))),
      ("parts", jarr (parts.toList.map fun (full, shown) =>
        if full == "" then jq shown else jarr [jq full, jq shown]))]
  | .lean s why => jobj [("t", jq "lean"), ("s", jq s), ("why", jq why)]
  | .sub path rule cls segs =>
    jobj [("t", jq "sub"), ("path", jq path), ("rule", jq rule), ("cls", jq cls),
      ("segs", jarr (segs.toList.map Seg.json))]
  | .alias id inner => jobj [("t", jq "alias"), ("id", toString id), ("inner", inner.json)]

def segsJson (segs : Array Seg) : String := jarr (segs.toList.map Seg.json)

partial def Node.json : Node → String
  | .mk kind rule path head items expand =>
    jobj ([("kind", jq kind), ("rule", jq rule), ("path", jq path), ("head", segsJson head),
      ("items", jarr (items.toList.map Node.json))] ++
      match expand with
      | none => []
      | some (name, lean, formula, node) =>
        [("expand", jobj [("definition", jq name), ("lean", jq lean), ("formula", formula),
          ("reading", node.json)])])

/-! ## State -/

structure St where
  /-- Count the nodes (off inside unfolded definitions and repeated renderings). -/
  counting : Bool := true
  cls : Std.HashMap String Nat := {}
  rules : Std.HashMap String Nat := {}
  heads : Std.HashMap Name Nat := {}
  reasons : Std.HashMap String Nat := {}
  /-- Constants shown by name. -/
  consts : Array Name := #[]
  /-- Display aliases: the term and its number. -/
  aliases : Array (Expr × Nat) := #[]
  unfolded : Nat := 0
  /-- Every constant a reading names, those inside types included. -/
  allConsts : Array Name := #[]
  /-- The name a variable is shown by. -/
  names : Std.HashMap FVarId String := {}
  usedNames : Array String := #[]
  /-- The binders named on the way, not by `assignNames`. -/
  dyn : Array FVarId := #[]
  /-- The short name a constant is shown by (second pass). -/
  short : Std.HashMap Name String := {}

abbrev RM := StateT St MetaM

def bump {κ : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ Nat) (k : κ) : Std.HashMap κ Nat :=
  m.insert k (m.getD k 0 + 1)

def tick (cls rule : String) : RM Unit :=
  modify fun s => if s.counting then { s with cls := bump s.cls cls, rules := bump s.rules rule } else s

def nameOf (n : Name) : String :=
  if n.isAnonymous then "_"
  else if n.hasMacroScopes then
    -- a name Lean made (`__src` of a structure update, `x✝`): shown without its marks
    let s := n.eraseMacroScopes.toString
    if s == "" || s == "[anonymous]" then "_" else s
  else n.toString

def noteConst (c : Name) : RM Unit :=
  modify fun s => { s with allConsts := if s.allConsts.contains c then s.allConsts else s.allConsts.push c }

def useConst (c : Name) : RM Unit := do
  noteConst c
  modify fun s => { s with consts := if s.consts.contains c then s.consts else s.consts.push c,
                           heads := if s.counting then bump s.heads c else s.heads }

/-- A constant as it is shown: by its short name once the names of the reading are known,
by the name Lean prints before. -/
def constSeg (c : Name) (printed : String) : RM Seg := do
  noteConst c
  return .const (((← get).short[c]?).getD printed) (c.toString (escape := true))

/-- The name a variable is shown by. The first variable of a name is shown by that name;
a later one of the same name gets `#2`, `#3`, … (the convention of the documentation
comments) when it belongs to the proposition itself (`assignNames`), and primes when it
comes from an unfolded definition. -/
def varName (b : B) : RM String := do
  let s ← get
  match s.names[b.fv.fvarId!]? with
  | some n => return n
  | none =>
    let base := nameOf b.name
    let mut n := base
    while s.usedNames.contains n do n := n ++ "′"
    modify fun s => { s with names := s.names.insert b.fv.fvarId! n, usedNames := s.usedNames.push n,
                             dyn := s.dyn.push b.fv.fvarId! }
    return n

def quiet {α : Type} (k : RM α) : RM α := do
  let was := (← get).counting
  modify fun s => { s with counting := false }
  let a ← k
  modify fun s => { s with counting := was }
  return a

/-- Run `k` in the scope of a binder. A name given to the binder on the way (`varName`,
for a binder of an unfolded definition, of a function or of a `let`) is free again after
the scope, so that primes mark only a name that is really in scope twice. -/
def withBR {α : Type} (b : B) (k : RM α) : RM α := do
  let a ← (fun s => withB b (k s) : RM α)
  let st ← get
  if st.dyn.contains b.fv.fvarId! then
    if let some n := st.names[b.fv.fvarId!]? then
      set { st with usedNames := st.usedNames.erase n }
  return a

/-! ## Helpers -/

/-- The text of printed segments (`Generator.segsJ`). -/
def segsPlain (j : String) : String :=
  match Json.parse j with
  | .ok (.arr xs) => String.join (xs.toList.map fun x =>
      match x with
      | .str s => s
      | .arr ys => match (ys[1]? : Option Json) with | some (Json.str s) => s | _ => ""
      | _ => "")
  | _ => "…"

/-- The pieces of a printed type (`Generator.segsJ`): text, or a constant with its name. -/
def typeParts (j : String) : Array (String × String) :=
  match Json.parse j with
  | .ok (.arr xs) => xs.map fun x =>
      match x with
      | .str s => ("", s)
      | .arr ys => match (ys[0]? : Option Json), (ys[1]? : Option Json) with
        | some (Json.str n), some (Json.str s) => (n, s)
        | _, _ => ("", "")
      | _ => ("", "")
  | _ => #[("", "…")]

def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (· ≠ ""))

def isMatcherName (env : Environment) (c : Name) : Bool :=
  isMatcherCore env c || (match c with | .str _ s => s.startsWith "match_" | _ => false)

/-- Why a part is left in Lean's notation. -/
def whyLeaf (e : Expr) : MetaM String := do
  let env ← getEnv
  match e with
  | .sort _ => return "type"
  | .letE .. => return "let"
  | .proj .. => return "projection-primitive"
  | .lit _ => return "literal"
  | .mvar _ | .bvar _ => return "open-term"
  | _ => pure ()
  if (← try isProof e catch _ => pure false) then return "proof"
  if (← try isProp e catch _ => pure false) then return "proposition"
  if (← try isType e catch _ => pure false) then return "type"
  match e.getAppFn with
  | .const c _ =>
    if isMatcherName env c then return "match"
    if isCasesOnRecursor env c || isRecCore env c || isAuxRecursor env c ||
        isBRecOnRecursor env c || isNoConfusion env c then return "recursor"
    if c == ``OfNat.ofNat then return "numeral-of-other-type"
    if c.isInternal then return "internal-constant"
    if c == ``Exists then return "exists-without-binder"
    return "operator-shape"
  | .lam .. => return "applied-function-literal"
  | .forallE .. => return "type"
  | _ => return "no-rule"

/-- Fill the slots `{0}`, `{1}`, … of a phrase. -/
def fill (phrase : String) (args : Array Seg) : Array Seg := Id.run do
  let mut out : Array Seg := #[]
  let mut first := true
  for part in phrase.splitOn "{" do
    if first then
      first := false
      if part != "" then out := out.push (.fixed part)
    else
      match part.splitOn "}" with
      | num :: rest =>
        out := out.push (args[num.toNat!]?.getD (.fixed "?"))
        let tail := "}".intercalate rest
        if tail != "" then out := out.push (.fixed tail)
      | [] => pure ()
  return out

/-- A reading that needs no bracket when it fills a slot of another phrase. -/
def atomic : Seg → Bool
  | .sub _ rule _ _ =>
    ["var", "lit", "const", "call", "list", "pair", "struct", "leaf", "lam", "ite", "decide", "proj", "let", "numeral",
     "null", "none", "some", "true-b", "false-b", "unit", "value-null", "failure", "divergence",
     "in"].contains rule
  | .alias .. => true
  | _ => true

def bracket (s : Seg) : Seg :=
  if atomic s then s
  else match s with
    | .sub p r c segs => .sub p r c (#[.fixed "（"] ++ segs ++ #[.fixed "）"])
    | x => x

def fixedRuleOf (rule : String) : Bool :=
  !["call", "const", "proj", "leaf", "var", "lit", "struct-field"].contains rule

def symOf (rule : String) : Option String :=
  let fam := if rule.endsWith "-nat" then (rule.dropEnd 4).toString
    else if rule.endsWith "-int" then (rule.dropEnd 4).toString
    else if rule.endsWith "-inst" then (rule.dropEnd 5).toString else rule
  (symbols.find? (·.1 == fam)).map (·.2) <|> (symbols.find? (·.1 == rule)).map (·.2)

def precOf (rule : String) : Nat :=
  if rule.startsWith "mul" || rule.startsWith "div" then 5
  else if rule.startsWith "add" || rule.startsWith "sub" || rule.startsWith "mod" then 4
  else if rule.startsWith "append" || rule == "cons" then 4
  else if rule == "beq" || rule == "bne" then 3
  else if rule == "band" || rule == "bor" then 2
  else 9

def ruleOfSeg : Seg → String
  | .sub _ r _ _ => r
  | _ => ""

def settings : Settings := { vocab := hasPhrase }

/-- What is said after an operation whose result depends on the type or on an instance
that is not shown (`arithNotes`); `head` holds the arguments that are not shown. -/
def noteOf (rule : String) (head : Expr) : Option String :=
  if rule == "beq" || rule == "bne" then
    if head.isApp && eqLike head.appArg! then none else arithNote rule
  else if rule == "append-inst" then
    if (head.getAppArgs[0]?.map (·.isConstOf ``String)).getD false then arithNote "append-string" else arithNote rule
  else arithNote rule

def isNoteText (t : String) : Bool := arithNotes.any (·.2 == t)

def endsWithNote : Seg → Bool
  | .sub _ _ _ segs => match segs.back? with | some (.fixed t) => isNoteText t | _ => false
  | _ => false

/-- Written numbers only, put together with `+` and `×`: nothing in it shows its type. -/
partial def bareNumber : N → Bool
  | .lit _ kind _ => kind == "num"
  | .op rule _ cs => (rule.startsWith "add-" || rule.startsWith "mul-") && !rule.endsWith "-inst" && cs.all bareNumber
  | _ => false

/-- The pieces of a type, constants shown by their short names. -/
def typeSeg (tySegs : String) : RM Seg := do
  let mut parts : Array (String × String) := #[]
  for (full, shown) in typeParts tySegs do
    if full == "" then parts := parts.push ("", shown.replace "\n" " ")
    else
      let c := full.toName
      noteConst c
      -- only a piece that is the name of the constant is shortened; a notation (`A × B`)
      -- stays as Lean printed it
      let isName := full == shown || full.endsWith ("." ++ shown)
      let short := ((← get).short[c]?).getD shown
      parts := parts.push (full, if isName then short else shown)
  return .ty parts

def binderText (b : B) : RM (Array Seg) := do
  return #[.var (← varName b), .fixed "（", ← typeSeg b.tySegs, .fixed "）"]

/-- The field names of a structure, from the binders of its constructor. -/
def ctorFields (env : Environment) (c : Name) : Option (Array Name) :=
  match env.find? c with
  | some (.ctorInfo cv) =>
    match env.find? cv.induct with
    | some (.inductInfo iv) =>
      if iv.ctors.length == 1 && iv.numIndices == 0 && !iv.isRec && cv.numFields > 0 then
        let rec go (t : Expr) (acc : Array Name) : Array Name :=
          match t with
          | .forallE n _ b _ => go b (acc.push n)
          | _ => acc
        some ((go cv.type #[]).extract cv.numParams (cv.numParams + cv.numFields))
      else none
    | _ => none
  | _ => none

/-! ## Terms and one-line propositions -/

def relRuleOf (n : N) : Option (String × Bool) :=
  -- the rule of a relation, refined by what stands on the right; whether it is flipped
  match n with
  | .op rule _ cs =>
    if cs.size != 2 then none
    else if rule == "eq" || rule == "ne" then
      let r := rebuild cs[1]!
      if r.isConstOf ``Bool.true then some (rule ++ "-true", false)
      else if r.isConstOf ``Bool.false then some (rule ++ "-false", false)
      else if r.isAppOfArity ``Option.none 1 then
        some (if isDatum r.appArg! then rule ++ "-null" else rule ++ "-none", false)
      else some (rule, false)
    else match relations.find? (·.rule == rule) with
      | some rel =>
        let litLeft := match cs[0]! with | .lit .. => true | _ => false
        let litRight := match cs[1]! with | .lit .. => true | _ => false
        some (rule, rel.flipped != "" && litLeft && !litRight)
      | none => none
  | _ => none

mutual
/-- The reading of a term (or of a proposition inside a line). -/
partial def term (n : N) (p : String) : RM Seg := do
  let e := rebuild n
  if let some (_, id) := (← get).aliases.find? (·.1 == e) then
    let inner ← quiet (termCore n p)
    tick "fixed" "alias"
    return .alias id inner
  termCore n p

partial def termCore (n : N) (p : String) : RM Seg := do
  let env ← getEnv
  match n with
  | .var fv =>
    tick "var" "var"
    let name ← match (← get).names[fv.fvarId!]? with
      | some n => pure n
      | none => try pure (nameOf (← fv.fvarId!.getUserName)) catch _ => pure "_"
    return .sub p "var" "var" #[.var name]
  | .lit _ kind text =>
    tick "lit" "lit"
    -- a string is written as Lean writes it, with `"`, `\\` and line breaks escaped, so that
    -- its content cannot be taken for text of the reading
    return .sub p "lit" "lit" #[.lit (if kind == "str" then text.quote else text)]
  | .const e shown =>
    let c := e.constName!
    if e.isConstOf ``True then tick "fixed" "true"; return .sub p "true" "fixed" #[.fixed (logicPhrase "true")]
    if e.isConstOf ``False then tick "fixed" "false"; return .sub p "false" "fixed" #[.fixed (logicPhrase "false")]
    match findTerm c 0 #[] with
    | some ph => tick "fixed" ph.id; return .sub p ph.id "fixed" #[.fixed ph.phrase]
    | none =>
      tick "named" "const"; useConst c
      return .sub p "const" "named" #[← constSeg c shown]
  | .leaf e segs =>
    -- a variable given where a proof or a type stands (`f n h`): the variable
    if e.isFVar then
      tick "var" "var"
      let name ← match (← get).names[e.fvarId!]? with
        | some n => pure n
        | none => try pure (nameOf (← e.fvarId!.getUserName)) catch _ => pure "_"
      return .sub p "var" "var" #[.var name]
    -- a proposition given as an argument: read like any proposition
    if !e.isSort && (← try isProp e catch _ => pure false) then
      let n' ← try (conv e : MetaM N) catch _ => pure n
      match n' with
      | .leaf .. => pure ()
      | _ => if rebuild n' == e then return ← term n' (p ++ "/~")
    -- `let x := v; body`: both parts read, the term put together again and compared
    if let .letE x t v b nd := e then
      let r ← (try
          let vn ← conv v
          withLocalDecl x .default t fun fv => do
            let bn ← conv (b.instantiate1 fv)
            let back := Expr.letE x t (rebuild vn) ((rebuild bn).abstract #[fv]) nd
            if back == e then
              pure (some (vn, bn, fv, ← Generator.segsOrText t))
            else pure none
        catch _ => pure none : MetaM (Option (N × N × Expr × String)))
      if let some (vn, bn, fv, tySegs) := r then
        tick "fixed" "let"
        let b : B := { name := x, bi := .default, ty := t, tySegs, fv, dep := true, prop := false, path := p }
        let vs ← term vn (p ++ "/let")
        let name ← varName b
        let bs ← withBR b (term bn (p ++ "/in"))
        return .sub p "let" "fixed" (fill (logicPhrase "let") #[.sub p "binder" "var" #[.var name], vs, bs])
    -- a written number of a type that is neither Nat nor Int
    if e.isAppOfArity ``OfNat.ofNat 3 then
      if let .lit (.natVal k) := e.getArg! 1 then
        tick "named" "numeral"
        let tySegs ← (Generator.segsOrText (e.getArg! 0) : MetaM String)
        return .sub p "numeral" "named" (fill (logicPhrase "numeral") #[.lit (toString k), ← typeSeg tySegs])
    let why ← (whyLeaf e : MetaM String)
    -- a type is shown in Lean's notation by design; a proof term that is not a variable is
    -- a part no rule reads
    let benign := why == "type"
    tick (if benign then "benign" else "lean") "leaf"
    modify fun s => if s.counting then { s with reasons := bump s.reasons why } else s
    return .sub p "leaf" (if benign then "benign" else "lean") #[.lean (oneLine (segsPlain segs)) why]
  | .op rule head cs =>
    if let some (r, flipped) := relRuleOf n then
      return ← relation r flipped head cs p
    if rule == "imp" || rule == "and" || rule == "or" || rule == "iff" then
      tick "fixed" rule
      let a ← term cs[0]! (p ++ "/0")
      let b ← term cs[1]! (p ++ "/1")
      return .sub p "in" "fixed" (fill (logicPhrase ("in-" ++ rule)) #[a, b])
    if rule == "not" then
      tick "fixed" rule
      return .sub p "in" "fixed" (fill (logicPhrase "in-not") #[← term cs[0]! (p ++ "/0")])
    if rule == "list" then
      tick "fixed" rule
      let mut segs : Array Seg := #[.fixed "["]
      for h : i in [0:cs.size] do
        if i > 0 then segs := segs.push (.fixed ", ")
        segs := segs.push (← term cs[i] (p ++ "/" ++ toString i))
      return .sub p "list" "fixed" (segs.push (.fixed "]"))
    if rule == "length" then
      tick "fixed" rule
      return .sub p rule "fixed" (fill "{0} の長さ" #[bracket (← term cs[0]! (p ++ "/0"))])
    if rule == "bnot" then
      tick "fixed" rule
      return .sub p rule "fixed" (fill "!{0}" #[bracket (← term cs[0]! (p ++ "/0"))])
    if rule == "pair" then
      tick "fixed" rule
      return .sub p "pair" "fixed" (fill "({0}, {1})" #[← term cs[0]! (p ++ "/0"), ← term cs[1]! (p ++ "/1")])
    match symOf rule with
    | some sym =>
      tick "fixed" rule
      let note := noteOf rule head
      -- in a chain of the same operation the note is said once, at the end
      let unnote (s : Seg) : Seg :=
        match s with
        | .sub q r c segs =>
          if r == rule then
            match segs.back? with
            | some (.fixed t) => if some t == note then .sub q r c segs.pop else s
            | _ => s
          else s
        | x => x
      let wrap (s : Seg) : Seg :=
        let r := ruleOfSeg s
        let s := unnote s
        if atomic s || (precOf r > precOf rule && precOf r < 9 && !endsWithNote s) then s else bracket s
      let a ← term cs[0]! (p ++ "/0")
      let b ← term cs[1]! (p ++ "/1")
      return .sub p rule "fixed" (#[wrap a, .fixed (" " ++ sym ++ " "), wrap b] ++
        (match note with | some t => #[Seg.fixed t] | none => #[]))
    | none =>
      tick "lean" "leaf"
      modify fun s => if s.counting then { s with reasons := bump s.reasons "rule-without-phrase" } else s
      let t ← try pure (← ppExpr (rebuild n)).pretty catch _ => pure "…"
      return .sub p "leaf" "lean" #[.lean (oneLine t) "rule-without-phrase"]
  | .app "ite" _ args =>
    tick "fixed" "ite"
    let shown := args.filterMap fun | .inr n => some n | .inl _ => none
    let mut segs : Array Seg := #[]
    for h : i in [0:shown.size] do
      segs := segs.push (← term shown[i] (p ++ "/" ++ toString i))
    return .sub p "ite" "fixed" (fill (logicPhrase "ite") segs)
  | .app _ fn args =>
    let shown := args.filterMap fun | .inr n => some n | .inl _ => none
    let all := args.map fun | .inl e => e | .inr n => rebuild n
    let argSegs (wrap : Bool) : RM (Array Seg) := do
      let mut segs : Array Seg := #[]
      for h : i in [0:shown.size] do
        let s ← term shown[i] (p ++ "/" ++ toString i)
        segs := segs.push (if wrap then bracket s else s)
      return segs
    -- Arguments that are not shown and that the type of no shown argument fixes
    -- (`f 1` for `f {α} (n : Nat) : α`, `g 5` for `g {n : Nat} (x : Nat)`): they are said
    -- after the name, because two terms that differ in them only would read alike. Left out:
    -- a proof (any two proofs of a proposition are equal), an instance of `Decidable` (any
    -- two give the same decision), and an instance that is the one instance resolution
    -- finds for its type here — "the default"; that comparison is trusted elaborator code.
    let hiddenArgs : RM (Array Seg) := do
      let .const fe _ := fn | return #[]
      let some ci := env.find? fe.constName! | return #[]
      let ks ← (try forallBoundedTelescope ci.type args.size fun xs _ => do
          let ie ← (instanceEnv.get : IO _)
          -- which hidden instance arguments are the instance that resolution finds
          let mut dflt : Array Bool := Array.replicate xs.size false
          let mut skip : Array Bool := Array.replicate xs.size false
          for k in [0:xs.size] do
            let some (Sum.inl a) := (args[k]? : Option (Expr ⊕ N)) | continue
            unless (← xs[k]!.fvarId!.getBinderInfo).isInstImplicit do continue
            let aty ← try instantiateMVars (← inferType a) catch _ => pure (mkConst ``True)
            let decidable ← (try withTransparency .default (forallTelescopeReducing aty fun _ b => do
                let b ← whnf b
                pure (b.getAppFn.isConstOf ``Decidable))
              catch _ => pure false)
            let declared := (← inferType xs[k]!).getAppFn
            let decidable := decidable || [``Decidable, ``DecidableEq, ``DecidablePred, ``DecidableRel].any declared.isConstOf
            if decidable then skip := skip.set! k true; continue
            let found ← match ie with
              | some ie => (try withEnv ie (synthInstance? aty) catch _ => pure none)
              | none => pure none
            let same ← match found with
              | some d => do
                let d ← instantiateMVars d
                if d == a then pure true
                else match ie with
                  | some ie => (try withEnv ie (withTransparency .instances (isDefEq d a)) catch _ => pure false)
                  | none => pure false
              | none => pure false
            dflt := dflt.set! k same
          let mut out : Array (Nat × String × String) := #[]
          for k in [0:xs.size] do
            let some (Sum.inl a) := (args[k]? : Option (Expr ⊕ N)) | continue
            if skip[k]! || dflt[k]! then continue
            if (← try isProof a catch _ => pure false) then continue
            let mut fixed := false
            for j in [0:xs.size] do
              if let some (Sum.inr _) := (args[j]? : Option (Expr ⊕ N)) then
                if (← inferType xs[j]!).containsFVar xs[k]!.fvarId! then fixed := true
              -- an output parameter of the class of an instance that resolution finds
              if dflt[j]! then
                let cty ← inferType xs[j]!
                if let (.const cls _, some ie) := (cty.getAppFn, ie) then
                  if let some pos := getOutParamPositions? ie cls then
                    let cargs := cty.getAppArgs
                    if pos.any fun q => (cargs[q]?.map (· == xs[k]!)).getD false then fixed := true
            if fixed then continue
            let name := nameOf (← xs[k]!.fvarId!.getUserName)
            let isTy ← try isType a catch _ => pure false
            let isPr ← try isProp a catch _ => pure false
            if isTy && !isPr then out := out.push (k, "type", name)
            else if (← xs[k]!.fvarId!.getBinderInfo).isInstImplicit && !a.isFVar then out := out.push (k, "inst", name)
            else out := out.push (k, "value", name)
          return out
        catch _ => pure #[] : MetaM (Array (Nat × String × String)))
      let mut segs : Array Seg := #[]
      for (k, kind, name) in ks do
        let some (Sum.inl a) := (args[k]? : Option (Expr ⊕ N)) | continue
        if kind == "type" then
          let tySegs ← (Generator.segsOrText a : MetaM String)
          segs := segs ++ fill (logicPhrase "type-arg") #[← typeSeg tySegs]
        else if kind == "inst" then
          tick "lean" "leaf"
          modify fun s => if s.counting then { s with reasons := bump s.reasons "hidden-instance" } else s
          let t ← (Generator.segsOrText a : MetaM String)
          segs := segs ++ fill (logicPhrase "inst-arg") #[.lean (oneLine (segsPlain t)) "hidden-instance"]
        else
          let q := p ++ "/~" ++ toString k
          let tn ← (try some <$> (conv a : MetaM N) catch _ => pure none : MetaM (Option N))
          let seg ← match tn with
            | some tn =>
              if rebuild tn == a then term tn q
              else pure (Seg.sub q "leaf" "lean" #[])
            | none => pure (Seg.sub q "leaf" "lean" #[])
          let seg ← match seg with
            | .sub _ "leaf" "lean" #[] => do
              tick "lean" "leaf"
              modify fun s => if s.counting then { s with reasons := bump s.reasons "hidden-argument" } else s
              let t ← (Generator.segsOrText a : MetaM String)
              pure (Seg.sub q "leaf" "lean" #[.lean (oneLine (segsPlain t)) "hidden-argument"])
            | x => pure x
          segs := segs ++ fill (logicPhrase "hidden-arg") #[.fixed name, seg]
      return segs
    let call (cls : String) : RM Seg := do
      let f ← term fn (p ++ "/f")
      let as ← argSegs false
      let tas ← hiddenArgs
      let f := if tas.isEmpty then f else
        match f with
        | .sub q r c segs => Seg.sub q r c (segs ++ tas)
        | x => x
      if as.isEmpty then return f
      -- a field that is applied is bracketed: `（a の pred）(x)`, never `a の pred(x)`
      let head := match f with
        | .sub q "proj" c segs => Seg.sub q "proj" c (#[.fixed "（"] ++ segs ++ #[.fixed "）"])
        | _ => bracket f
      let mut segs : Array Seg := #[head, .fixed "("]
      for h : i in [0:as.size] do
        if i > 0 then segs := segs.push (.fixed ", ")
        segs := segs.push as[i]
      return .sub p "call" cls (segs.push (.fixed ")"))
    -- a character: Lean writes `'a'` as `Char.ofNat 97`
    let whole := rebuild n
    if whole.isAppOfArity ``Char.ofNat 1 then
      if let some k := (whole.appArg!.nat? <|> whole.appArg!.rawNatLit?) then
        tick "lit" "lit"
        return .sub p "lit" "lit" #[.lit (Char.ofNat k).quote]
    -- a `match` or a recursor: no rule reads it; the whole application stays in Lean's notation
    if let .const e _ := fn then
      let c := e.constName!
      let env ← getEnv
      let internal := isMatcherCore env c || isRecCore env c || isCasesOnRecursor env c || isAuxRecursor env c ||
        (match c with | .str _ t => t.startsWith "match_" || t.startsWith "_sparseCasesOn" | _ => false)
      if internal then
        tick "lean" "leaf"
        modify fun s => if s.counting then { s with reasons := bump s.reasons "match" } else s
        let segs ← (Generator.segsOrText (rebuild n) : MetaM String)
        return .sub p "leaf" "lean" #[.lean (oneLine (segsPlain segs)) "match"]
    match fn with
    | .const e _ =>
      let c := e.constName!
      match findTerm c shown.size all with
      | some ph =>
        tick "fixed" ph.id
        return .sub p ph.id "fixed" (fill ph.phrase (← argSegs true))
      | none =>
        -- a head with phrases for other instances only: no phrase, and not a named call
        if guardedOnly c shown.size all then
          tick "lean" "leaf"
          modify fun s => if s.counting then { s with reasons := bump s.reasons "instance-without-phrase" } else s
          let segs ← (Generator.segsOrText (rebuild n) : MetaM String)
          return .sub p "leaf" "lean" #[.lean (oneLine (segsPlain segs)) "instance-without-phrase"]
        match ctorFields env c with
        | some fields =>
          if fields.size == shown.size then
            tick "fixed" "struct"; useConst c
            let as ← argSegs false
            let mut inner : Array Seg := #[]
            for h : i in [0:as.size] do
              if i > 0 then inner := inner.push (.fixed "、")
              inner := inner ++ #[.const (nameOf fields[i]!) ((c.getPrefix ++ fields[i]!).toString (escape := true)),
                .fixed ": ", as[i]]
            let tyName := c.getPrefix
            let tas ← hiddenArgs
            return .sub p "struct" "named"
              (#[← constSeg tyName tyName.toString] ++ tas ++ #[.fixed "〔", .sub p "struct-fields" "named" inner, .fixed "〕"])
          else tick "named" "call"; call "named"
        | none => tick "named" "call"; call "named"
    | _ => tick "fixed" "app"; call "fixed"
  | .proj _ x field name =>
    if let some (id, _, phrase) := projPhrases.find? (·.2.1 == name) then
      tick "fixed" ("proj-" ++ id)
      return .sub p ("proj-" ++ id) "fixed" (fill phrase #[bracket (← term x (p ++ "/0"))])
    tick "named" "proj"
    useConst name.toName
    let xs ← term x (p ++ "/0")
    return .sub p "proj" "named" (fill (logicPhrase "proj") #[bracket xs, .const field name])
  | .bind kind .. =>
    let some (_, b, body) := bOf p n | unreachable!
    tick "fixed" kind
    -- `∀ h : P, …` with `P` a proposition: an implication whose premise has a named proof
    if kind == "all" && b.prop then
      let tn ← (try some <$> (conv b.ty : MetaM N) catch _ => pure none : MetaM (Option N))
      if let some tn := tn then
        if rebuild tn == b.ty then
          let ts ← term tn (p ++ "/~")
          let name ← varName b
          return ← withBR b do
            let inner ← term body (p ++ "/0")
            return .sub p "in" "fixed"
              (fill (logicPhrase "in-imp-named") #[ts, .sub p "binder" "var" #[.var name], inner])
    let v : Seg := .sub p "binder" "var" (← binderText b)
    withBR b do
      let inner ← term body (p ++ "/0")
      if kind == "lam" then return .sub p "lam" "fixed" (fill (logicPhrase "lam") #[v, inner])
      else if kind == "ex" then return .sub p "in" "fixed" (fill (logicPhrase "in-ex") #[v, inner])
      else return .sub p "in" "fixed" (fill (logicPhrase "in-all") #[v, inner])

partial def relation (r : String) (flipped : Bool) (head : Expr) (cs : Array N) (p : String) : RM Seg := do
  tick "fixed" r
  -- a side that is itself a relation is bracketed: `(a = b) = c` is not `a = (b = c)`
  let side (s : Seg) : Seg :=
    let q := ruleOfSeg s
    let q := q.replace "~" ""
    if relations.any (·.rule == q) || q.startsWith "eq-" || q.startsWith "ne-" then
      match s with
      | .sub p r c segs => .sub p r c (#[.fixed "（"] ++ segs ++ #[.fixed "）"])
      | x => x
    else s
  let a := side (← term cs[0]! (p ++ "/0"))
  let b := side (← term cs[1]! (p ++ "/1"))
  let some rel := relations.find? (·.rule == r) | return .sub p r "fixed" #[a, .fixed " ? ", b]
  let phrase := if flipped then rel.flipped else rel.phrase
  -- two sides that are written numbers only: nothing else shows whether they are natural
  -- numbers or integers
  let asType : Array Seg :=
    if cs.all bareNumber then
      let ty := if r.endsWith "-nat" then "nat" else if r.endsWith "-int" then "int"
        else if (r == "eq" || r == "ne") && head.isApp then
          (if head.appArg!.isConstOf ``Nat then "nat" else if head.appArg!.isConstOf ``Int then "int" else "")
        else ""
      if ty == "" then #[] else #[.fixed (logicPhrase ("as-" ++ ty))]
    else #[]
  return .sub p (if flipped then r ++ "~" else r) "fixed" (fill phrase #[a, b] ++ asType)
end

/-- A proposition that is not a connective, as one line. -/
def atomSegs (n : N) (p : String) : RM (Array Seg × String) := do
  -- `x = some v`: read as "x is there, and its value is v"
  if let .op "eq" _ cs := n then
    if let some (.app _ (.const e _) args) := (cs[1]? : Option N) then
      if e.isConstOf ``Option.some then
        if let some (.inr v) := (args.back? : Option (Expr ⊕ N)) then
          let datum := match (args[0]? : Option (Expr ⊕ N)) with | some (.inl t) => isDatum t | _ => false
          let id := if datum then "eq-some-datum" else "eq-some"
          tick "fixed" id
          let a ← term cs[0]! (p ++ "/0")
          let b ← term v (p ++ "/1/0")
          return (#[.sub p id "fixed" (fill (logicPhrase id) #[a, b])], id)
  match n with
  | .op .. | .leaf .. | .bind .. => let s ← term n p; return (#[s], ruleOfSeg s)
  | .const e _ =>
    if e.isConstOf ``True || e.isConstOf ``False then let s ← term n p; return (#[s], ruleOfSeg s)
    let s ← term n p
    return (#[s, .fixed (logicPhrase "holds")], "holds")
  | _ =>
    let s ← term n p
    -- a relation of the phrase table reads as a sentence already
    if ["perm", "nodup"].contains (ruleOfSeg s) then return (#[s], ruleOfSeg s)
    return (#[s, .fixed (logicPhrase "holds")], "holds")

/-! ## Blocks -/

def formulaJ (n : N) : String :=
  let (j, o) := (Generator.Math.emit n).run {}
  jobj [("m", j), ("rules", jarr (o.rules.toList.map jq)), ("vars", jarr o.vars.toList),
    ("consts", jarr (o.consts.toList.map jq)), ("hidden", toString o.hidden)]

def leanText (e : Expr) : MetaM String := do
  try return (← ppExpr e).pretty 100 catch _ => return "…"

def itemB : Item → Option B
  | .var b | .varIn b _ | .named b _ => some b
  | .prem _ => none

/-- A step that is a premise: `P → …`, or a binder whose type is a proposition. -/
def isPrem : Item → Bool
  | .prem _ | .named .. => true
  | .var b => b.prop
  | .varIn .. => false

mutual
partial def block (rd : Rd) : RM Node := do
  match rd with
  | .atom p n unf =>
    let (head, rule) ← atomSegs n p
    let expand ← match unf with
      | none => pure none
      | some (c, e', n', rd') =>
        modify fun s => if s.counting then { s with unfolded := s.unfolded + 1 } else s
        useConst c
        let node ← quiet (block rd')
        let shown := (← constSeg c c.toString).text
        pure (some (shown, ← (leanText e' : MetaM String), formulaJ n', node))
    return .mk "atom" rule p (head.push (.fixed "。")) #[] expand
  | .conj p _ items =>
    tick "fixed" "and"
    return .mk "and" "and" p #[.fixed (logicPhrase "and")] (← items.mapM block) none
  | .disj p _ items =>
    tick "fixed" "or"
    return .mk "or" "or" p #[.fixed (logicPhrase "or")] (← items.mapM block) none
  | .neg p _ x =>
    tick "fixed" "not"
    -- over a conjunction the phrase says that the whole is denied, not every member
    let ph := match x with | .conj .. => "not-and" | _ => "not"
    return .mk "not" ph p #[.fixed (logicPhrase ph)] #[← block x] none
  | .iff p _ a b =>
    tick "fixed" "iff"
    return .mk "iff" "iff" p #[.fixed (logicPhrase "iff")] #[← block a, ← block b] none
  | .ex p items body => exBlock p items.toList #[] 0 body
  | .tele p items concl =>
    if items.all (fun it => !isPrem it) then
      -- only quantified things: one sentence
      teleVars p items.toList #[] false concl
    else
      return .mk "tele" "tele" p #[] (← teleSteps p items.toList concl) none

/-- The members of a conclusion: of a conjunction its members. -/
partial def members (rd : Rd) : RM (Bool × Array Node) := do
  match rd with
  | .conj _ _ items => tick "fixed" "and"; return (true, ← items.mapM block)
  | r => return (false, #[← block r])

/-- One quantified thing of a telescope. `again`: the one before it was a plain variable
too, so "すべての" is not said again. -/
partial def varSegs (it : Item) (again : Bool) : RM (Array Seg) := do
  match it with
  | .var b =>
    tick "fixed" "all"
    let v : Seg := .sub b.path "binder" "var" (← binderText b)
    return if again then #[v] else #[.fixed (logicPhrase "all"), .fixed " ", v]
  | .varIn b mem =>
    tick "fixed" "all-in"
    let coll ← match mem with
      | .op _ _ cs => term cs[0]! (b.path ++ "/0/0/0")
      | _ => pure (.fixed "?")
    return #[bracket coll, .fixed (logicPhrase "all-in"), .sub b.path "binder" "var" (← binderText b),
      .fixed (logicPhrase "all-in-note")]
  | .prem _ | .named .. => return #[]

partial def plainVar : Item → Bool
  | .var b => !b.prop
  | _ => false

partial def teleVars (p : String) (items : List Item) (acc : Array Seg) (again : Bool) (concl : Rd) : RM Node := do
  match items with
  | [] =>
    let (isAnd, kids) ← members concl
    return .mk "forall" "all" p
      (acc ++ #[.fixed (logicPhrase "all-end"), .fixed (logicPhrase (if isAnd then "all-then-and" else "all-then"))])
      kids none
  | it :: rest =>
    let segs ← varSegs it again
    let acc := if acc.isEmpty then segs else acc ++ #[.fixed "、"] ++ segs
    match itemB it with
    | some b => withBR b (teleVars p rest acc (plainVar it) concl)
    | none => teleVars p rest acc false concl

partial def teleSteps (p : String) (items : List Item) (concl : Rd) : RM (Array Node) := do
  match items with
  | [] =>
    let (isAnd, kids) ← members concl
    return #[.mk "conclusion" "concl" concl.path #[.fixed (logicPhrase (if isAnd then "concl-and" else "concl"))] kids none]
  | it :: _ =>
    if isPrem it then premStep p items #[] concl
    else
      -- a run of quantified things
      let vs := items.takeWhile (fun it => !isPrem it)
      let rest := items.dropWhile (fun it => !isPrem it)
      varsStep p vs #[] false rest concl

/-- A premise whose proof has a name: `r` its reading model, or none (the type of the
binder is then shown in Lean's notation). -/
partial def namedPremise (b : B) (r : Option Rd) : RM Node := do
  tick "fixed" "imp"
  let inner ← match r with
    | some r => block r
    | none =>
      tick "lean" "leaf"
      modify fun s => if s.counting then { s with reasons := bump s.reasons "binder-type" } else s
      pure (Node.mk "atom" "leaf" (b.path ++ "/~") #[.lean (oneLine (segsPlain b.tySegs)) "binder-type", .fixed "。"] #[] none)
  let name ← varName b
  return .mk "premise-named" "prem-named" b.path
    (fill (logicPhrase "prem-named") #[.sub b.path "binder" "var" #[.var name]]) #[inner] none

/-- A run of premises; the proof names of the named ones stay in scope for what follows. -/
partial def premStep (p : String) (items : List Item) (acc : Array Node) (concl : Rd) : RM (Array Node) := do
  let named (b : B) (r : Option Rd) (rest : List Item) : RM (Array Node) := do
    let node ← namedPremise b r
    withBR b (premStep p rest (acc.push node) concl)
  let finish : RM (Array Node) := do
    let step : Node := .mk "premises" "imp" p
      #[.fixed (logicPhrase (if acc.size == 1 then "prem-1" else "prem-n"))] acc none
    return #[step] ++ (← teleSteps p items concl)
  match items with
  | .prem r :: rest =>
    tick "fixed" "imp"
    premStep p rest (acc.push (← block r)) concl
  | .named b r :: rest => named b (some r) rest
  | .var b :: rest =>
    if b.prop then named b none rest
    else finish
  | _ => finish

partial def varsStep (p : String) (vs : List Item) (acc : Array Seg) (again : Bool) (rest : List Item) (concl : Rd) :
    RM (Array Node) := do
  match vs with
  | [] =>
    let step : Node := .mk "forall-step" "all" p (acc.push (.fixed (logicPhrase "all-end"))) #[] none
    return #[step] ++ (← teleSteps p rest concl)
  | it :: more =>
    let segs ← varSegs it again
    let acc := if acc.isEmpty then segs else acc ++ #[.fixed "、"] ++ segs
    match itemB it with
    | some b => withBR b (varsStep p more acc (plainVar it) rest concl)
    | none => varsStep p more acc false rest concl

partial def exBlock (p : String) (items : List ExItem) (acc : Array Seg) (count : Nat) (body : Rd) : RM Node := do
  match items with
  | [] =>
    let (isAnd, kids) ← members body
    return .mk "exists" "ex" p
      (#[.fixed (logicPhrase (if isAnd then "ex-that-and" else "ex-that"))] ++ acc ++
        #[.fixed (logicPhrase (if count > 1 then "ex-n" else "ex-1"))]) kids none
  | it :: rest =>
    tick "fixed" "ex"
    let (b, segs) ← match it with
      | .var b => pure (b, #[Seg.sub b.path "binder" "var" (← binderText b)])
      | .varIn b mem _ =>
        let coll ← match mem with
          | .op _ _ cs => term cs[0]! (b.path ++ "/0/0/0")
          | _ => pure (.fixed "?")
        let bt ← binderText b
        -- `x（T。l に現れるもの）`
        pure (b, #[Seg.sub b.path "binder" "var" (bt.pop ++ #[.fixed (logicPhrase "ex-in"), coll, .fixed (logicPhrase "ex-in-end")])])
    let acc := if acc.isEmpty then segs else acc ++ #[.fixed "、"] ++ segs
    withBR b (exBlock p rest acc (count + 1) body)
end

end Readback
