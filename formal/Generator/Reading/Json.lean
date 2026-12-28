import Generator.Reading.All
import Generator.Math
import Flowtract.Reading.Quality
import Flowtract.Reading.Parts
import Generator.Premises

/-!
# The readings as data for the page

The page draws these data and composes no sentence. The characters of a reading are the
segments of the checked core (`Flowtract.Reading.Blocks.segments`), whose concatenation is the
text that was read back (`Flowtract.Reading.segments_text`); a place (`Generator.placeText`)
is the same for the reading, the formula and the printed Lean, so that a part of one can be
shown in the others. The format is described in `docs/readback-design.md`.
-/

open Lean Meta
open Flowtract.Reading (Piece Segment Tok Logic Logics)

namespace Generator.Readings

def format : String := "flowtract-reading-1"

/-- A part of a line: its rule or kind of token, its place and what it refers to. -/
structure Node where
  parent : Option Nat
  line : Nat
  what : String
  place : Pos
  /-- A phrase (by its name), a constant, or the number of a name of the reading. -/
  ref : String := "null"
  /-- The text of a token. -/
  text : String := ""

structure Nodes where
  nodes : Array Node := #[]
  at_ : Std.HashMap (Nat × List Nat) Nat := {}
  /-- The names introduced so far, with the node that introduces each. -/
  names : Array (String × Nat) := #[]

def tokKey : Tok → String
  | .const => "const" | .var => "var" | .num => "num" | .str => "str" | .lean => "lean"
  | .name => "name" | .field => "field"

structure Context where
  vocabulary : Vocabulary
  /-- Phrase → its number in the list of phrases. -/
  phrases : Std.HashMap Name Nat

partial def nodesOf (cx : Context) (a : A) (line : Nat) (path : List Nat) (parent : Option Nat) (s : Nodes) : Nodes := Id.run do
  let me := s.nodes.size
  let place (n : Node) (s : Nodes) : Nodes :=
    { s with nodes := s.nodes.push n, at_ := s.at_.insert (line, path) me }
  match a with
  | .tok k t p =>
    let name := (userNameText k t)
    let mut s := s
    let ref := match k with
      | .name => toString s.names.size
      | .var => match s.names.findIdx? (·.1 == t) with
        -- the latest one before: a name is used again only after its extent has ended
        | some _ => toString ((s.names.size - 1) - (s.names.reverse.findIdx? (·.1 == t)).getD 0)
        | none => "null"
      | .const => name
      | _ => "null"
    if k == .name then s := { s with names := s.names.push (t, me) }
    return place { parent, line, what := tokKey k, place := p, ref, text := t } s
  | .node r p phrase ks =>
    let ref := match phrase.bind (cx.phrases[·]?) with | some i => toString i | none => "null"
    let mut s := place { parent, line, what := r.id, place := p, ref } s
    for h : i in [0:ks.size] do s := nodesOf cx ks[i] line (path ++ [i]) (some me) s
    return s
where
  userNameText (k : Tok) (t : String) : String :=
    if k == .const then match cx.vocabulary.ofShown[t]? with
      | some c => jq (c.toString (escape := true)) | none => "null"
    else "null"

/-- The nesting of the logic over the lines, numbered in the order in which they are written. -/
partial def logicJ (l : Logic) (n : Nat) : String × Nat :=
  let role := roleKey l.role
  match l with
  | .claim _ => (jobj [("l", toString n), ("r", jq role)], n + 1)
  | .within _ rest =>
    let (a, n') := logicJ rest (n + 1)
    (jobj [("l", toString n), ("r", jq role), ("rest", a)], n')
  | .implies _ ps c =>
    let (xs, n') := partsJ ps (n + 1)
    let (a, n'') := logicJ c n'
    (jobj [("l", toString n), ("r", jq role), ("parts", jarr xs), ("rest", a)], n'')
  | .gather _ ps =>
    let (xs, n') := partsJ ps (n + 1)
    (jobj [("l", toString n), ("r", jq role), ("parts", jarr xs)], n')
where
  partsJ : Logics → Nat → List String × Nat
    | .nil, n => ([], n)
    | .cons l r, n =>
      let (a, n') := logicJ l n
      let (as, n'') := partsJ r n'
      (a :: as, n'')
  roleKey : Flowtract.Reading.Role → String
    | .claim => "claim" | .quantifier => "quantifier" | .naming => "naming"
    | .introduction => "introduction" | .premises => "premises"
    | .conclusion => "conclusion" | .allOf => "allOf" | .anyOf => "anyOf" | .negation => "negation"
    | .equivalence => "equivalence" | .existence => "existence" | .absence => "absence"
    | .cases => "cases" | .branch => "branch" | .definition => "definition"

partial def lineCount : Logic → Nat
  | .claim _ => 1
  | .within _ r => lineCount r + 1
  | .implies _ ps c => (logicList ps).foldl (· + lineCount ·) 1 + lineCount c
  | .gather _ ps => (logicList ps).foldl (· + lineCount ·) 1

/-- The lines of each part, first and last, from line `n` on. -/
def extents (ls : List Logic) (n : Nat) : List (Nat × Nat) × Nat :=
  ls.foldl (fun (out, n) l => (out ++ [(n, n + lineCount l - 1)], n + lineCount l)) ([], n)

/-- The rows of the table of a statement: what stands at the outermost level, by its part in
the logic. A cell is the lines from the first to the last, or one part of a line (a node). -/
partial def rowsOf (ns : Nodes) (l : Logic) (n : Nat) : List (String × List String) :=
  let lines (x : Nat × Nat) : String := jarr [toString x.1, toString x.2]
  match l with
  | .within _ r =>
    -- a line that states and names a value belongs to the conclusion
    if l.role == .introduction then [("conclusion", [lines (n, n + lineCount l - 1)])] else
    let cells := Id.run do
      let mut out := []
      for h : i in [0:ns.nodes.size] do
        let x := ns.nodes[i]
        let up := (x.parent.bind (ns.nodes[·]?)).map (·.what)
        if x.line == n && (up == some "oneBinder" || up == some "moreBinders") && x.what != "oneBinder" && x.what != "moreBinders" then
          out := out ++ [jarr [toString n, toString n, toString i]]
      return out
    let role := if l.role == .naming then "names" else "subjects"
    (role, if cells.isEmpty then [lines (n, n)] else cells) :: rowsOf ns r (n + 1)
  | .implies _ ps c =>
    let (xs, n') := extents (logicList ps) (n + 1)
    ("premises", xs.map lines) :: rowsOf ns c n'
  | .gather _ ps =>
    if l.role == .allOf || l.role == .conclusion then
      match logicList ps with
      | [one] => if one.role == .allOf then rowsOf ns one (n + 1) else [("conclusion", [lines (n + 1, n + lineCount one)])]
      | parts => [("conclusion", (extents parts (n + 1)).1.map lines)]
    else [("conclusion", [lines (n, n + lineCount l - 1)])]
  | .claim _ => [("conclusion", [lines (n, n)])]

/-- The texts of a list of texts that is written out. -/
partial def strings? (e : Expr) : Option (List String) :=
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    match e.getArg! 1, strings? (e.getArg! 2) with
    | .lit (.strVal s), some xs => some (s :: xs)
    | _, _ => none
  else none

/-- The statements about the fields of one value, if every entry of the conclusion is one:
the word of the field, the field, the first and the last line, what the entry is
(`Flowtract.Reading.rowKind`) and the names a list of names gives; and the place of the value in the first of them. -/
def fieldRows (v : Vocabulary) (ns : Nodes) (e : Expr) (l : Logic) : MetaM (Option String) := do
  let rec last (l : Logic) (n : Nat) (fuel : Nat) : Option (List Logic × Nat) :=
    match fuel, l with
    | 0, _ => none
    | f + 1, .within _ r => last r (n + 1) f
    | f + 1, .implies _ ps c => last c (extents (logicList ps) (n + 1)).2 f
    | f + 1, .gather _ ps => if l.role == .allOf then some (logicList ps, n + 1) else match logicList ps with
      | [one] => if l.role == .conclusion then last one (n + 1) f else none
      | _ => none
    | _, _ => none
  let some (parts, n) := last l 0 64 | return none
  if parts.length < 2 then return none
  let env ← getEnv
  let mut subject : Option (Expr × Pos) := none
  let mut rows : List String := []
  let mut i := n
  for part in parts do
    let some x := ns.nodes.find? (fun x => x.line == i && x.parent.isNone) | return none
    let some c := termAt e x.place | return none
    -- an entry about a field that is a function or a condition: below its variables
    let mut c := c
    let mut depth := 0
    let mut at_ := x.place
    while c.isForall do
      c := c.bindingBody!
      depth := depth + 1
      at_ := at_.push 1
    let mut found := none
    for j in [0:c.getAppNumArgs] do
      let a := c.getArg! j
      let some f := a.getAppFn.constName? | continue
      let some info := env.getProjectionFnInfo? f | continue
      if info.fromClass || a.getAppNumArgs ≤ info.numParams then continue
      let s := a.getArg! info.numParams
      if (List.range depth).any s.hasLooseBVar then continue
      found := some (f, s.lowerLooseBVars depth depth, (at_.push (j + 1)).push (info.numParams + 1))
      break
    let some (f, s, p) := found | return none
    -- the names in a list of names written out, `field = ["a", "b"]`
    let names := if depth == 0 && c.isAppOfArity ``Eq 3 then strings? (c.getArg! 2) else none
    match subject with
    | none => subject := some (s, p)
    | some (s', _) => if s' != s then return none
    rows := rows ++ [jarr [jq (v.fieldText f), jq (f.toString (escape := true)), toString i, toString (i + lineCount part - 1),
      jq (Flowtract.Reading.rowKind (f.toString (escape := false)) names).key, jarr ((names.getD []).map jq)]]
    i := i + lineCount part
  let some (_, p) := subject | return none
  let node := (ns.nodes.findIdx? (·.place == p)).map toString
  return some (jobj [("subject", node.getD "null"), ("rows", jarr rows)])

/-- The place in what is printed beside the reading, for a place in the proposition that was
read: for a definition, in its value. What has no counterpart there (the name that is
defined, the forms of the values in a branch: `noPlace`) is marked with `=`, followed by
the place of the smallest part around it that has one. -/
partial def placeIn (kind : String) (e : Expr) (numParams : Nat) (p : Pos) : String := Id.run do
  if let some i := p.findIdx? (· == noPlace) then
    let around := placeIn kind e numParams (p.extract 0 i)
    return if around.startsWith "=" then around else "=" ++ around
  if kind == "statement" then return placeText p
  let mut n := 0
  while p[n]? == some 1 do n := n + 1
  let mut x := e
  let mut depth := 0
  for _ in [0:n] do
    match x with
    | .forallE _ _ b _ => x := b; depth := depth + 1
    | _ => break
  let head := p.extract 0 depth
  let rest := p.extract depth p.size
  if rest[0]? == some 0 && x.isForall then return placeText p
  if kind == "definition" then
    let side := if x.isAppOfArity ``Iff 2 then 2 else 3
    if rest[0]? == some side then return placeText (head ++ rest.extract 1 rest.size)
    return "=" ++ placeText p
  -- fields: the entry, then as for a definition
  let mut i := 0
  let mut y := x
  let mut r := rest
  while y.isAppOfArity ``And 2 && r[0]? == some 2 do
    y := y.getArg! 1
    r := r.extract 1 r.size
    i := i + 1
  if y.isAppOfArity ``And 2 then
    if r[0]? != some 1 then return "=" ++ placeText p
    y := y.getArg! 0
    r := r.extract 1 r.size
  let inner := placeIn "definition" y 0 r
  if inner.startsWith "=" then return "=" ++ placeText p
  return placeText (head.push (numParams + i + 1)) ++ inner

def extentKey : Extent → String
  | .full => "full" | .part => "part" | .none => "none"

/-- The columns of a table: name, type, mode, the position in a row of the value model. -/
def columnsJ (t : Flowtract.Schema.Table) : String :=
  -- the position of each declared column among those of the model
  let positions := (t.columns.foldl (fun (acc : List (Option Nat) × Nat) c =>
    if (Flowtract.Translate.columnType? c).isSome then (acc.1 ++ [some acc.2], acc.2 + 1) else (acc.1 ++ [none], acc.2)) ([], 0)).1
  jarr (t.columns.zipIdx.map fun (c, i) =>
    jarr [jq c.name, jq c.type.text, jq c.mode.name, (positions[i]?.join).elim "null" toString])

/-- The schemas the catalog knows (`schemasIn`): the table, the constants that declare it, its
columns — none where the declarations do not give the same names (`Flowtract.Reading.columnsFor?`). -/
def schemasJ (v : Vocabulary) : String :=
  let all := v.schemas.zip v.schemaSources
  jarr ((v.schemas.map (·.table)).eraseDups.map fun t =>
    let ds := all.filter (·.1.table == t)
    jarr [jq t, jarr ((ds.map fun d => jq (d.2.toString (escape := true))).eraseDups),
      match Flowtract.Reading.columnsFor? v.schemas t, ds.head? with
      | some _, some d => columnsJ d.1
      | _, _ => "null"])

/-- The tables and columns the assumptions of the project read (`Generator.Premises.dependsOn`):
the declaration, then per table the columns (name, position) or none for the whole row; none
instead of the list where nothing is determined, then also the reason if a limit was reached. -/
def premisesJ (env : Environment) (v : Vocabulary) (names : List (String × Name)) : IO String := do
  let mut out := []
  for (s, n) in names do
    let some ci := env.find? n | continue
    if !ci.type.isConstOf ``Flowtract.AssumptionDef then continue
    -- a condition nested too deep is not followed, like a declaration that is read (`tooDeep?`); an
    -- error can only be the budget of Lean here
    let (r, over) ← if (tooDeep? ci).isSome then pure (none, true) else
      try runCore env attemptBudget (Premises.dependsOn n) catch _ => pure (none, true)
    let tables := r.map fun ts => jarr (ts.toList.map fun (t, cs) =>
      let names := (Flowtract.Reading.columnsFor? v.schemas t).getD []
      jarr [jq t, match cs with
        | none => "null"
        | some cs => jarr ((cs.qsort (· < ·)).toList.map fun i =>
            jarr [(Flowtract.Reading.nameAt? names i).elim "null" jq, toString i])])
    out := out ++ [jarr ([jq s, tables.getD "null"] ++ if over then [jq "計算の量が上限に達したので、読むカラムを特定していない"] else [])]
  return jarr out

/-- Of a requirement statement: the target table and, per position, the name and the type of the
column it states (none where they cannot be read from the statement); and, where the readings do not
use these names, why they show positions. -/
def targetJ (v : Vocabulary) (n : Name) : MetaM (Option String) := do
  if !((← getEnv).find? n).any (·.type.isConstOf ``Flowtract.ReqDef) then return none
  let c : Expr := .const n []
  let some t ← targetIn c | return none
  let some ts ← columnsIn (mkApp (.const ``Flowtract.ReqDef.columns []) c)
    | return some (jobj [("table", jq t), ("columns", "null"),
        ("why", jq "この要件の文が述べる列の名前を、文から直接は読み取れないため、最終テーブルの列を位置で示しています。")])
  return some (jobj ([("table", jq t), ("columns", jarr (ts.toList.zipIdx.map fun ((n, c), i) =>
    jarr [jq n, jq c.text, toString i]))] ++
    if (Flowtract.Reading.columnsFor? v.tables t).isSome then [] else
      [("why", jq "同じテーブルの列の名前が、ほかの要件の文かスキーマの宣言と一致しないか、そこから読み取れないため、このテーブルの列を位置で示しています。")]))

/-- The reading of one declaration as data. `kind`: `statement`, `definition` or `fields`;
`e`: the proposition that was read; `printed`: what Lean prints beside it. -/
def readingJ (cx : Context) (kind : String) (e printed : Expr) (numParams : Nat) (r : Reading) (extra : List (String × String) := []) :
    MetaM (String × Flowtract.Reading.Quality.ReadingFacts) := do
  let placeT (p : Pos) : String := placeIn kind e numParams p
  -- every place given must be one of the printed term, and a name the name of its binder
  -- (`runFaults`); a fault here is one of this program, and no reading is given
  let runs ← match ← leanRuns printed with
    | .ok r => pure r
    | .error f => return (jobj [("extent", jq "none"), ("of", jq kind), ("why", jq s!"printed Lean: {f}"), ("lean", "null")],
        { extent := "none", why := s!"printed Lean: {f}" })
  let lean := match runs with
    | none => "null"
    | some rs => jarr (rs.toList.map fun (t, p, c) => jarr ([jq t, jq (placeText p)] ++ if c.isEmpty then [] else [jq c]))
  let failed (why : String) : String × Flowtract.Reading.Quality.ReadingFacts :=
    (jobj [("extent", jq "none"), ("of", jq kind), ("why", jq why), ("lean", lean)], { extent := "none", why, made := !r.limited })
  let some l := r.logic | return failed (r.reasons.back?.getD "")
  if r.extent == .none then return failed (((r.unread[0]?).map (·.2.2)).getD (r.reasons.back?.getD ""))
  let trees := lineTrees r.blocks
  let ns : Nodes := Id.run do
    let mut s : Nodes := {}
    for h : i in [0:trees.size] do s := nodesOf cx trees[i] i [] none s
    return s
  let segs := (blocksOf r.blocks.toList).segments
  let (logic, count) := logicJ l 0
  -- what cannot happen if the parts above agree; a fault of this program is not shown as a reading
  if count != trees.size || String.ofList (Flowtract.Reading.joined segs) != String.ofList r.text then
    return failed "the data of the reading do not fit its text"
  let mut lines : Array (String × Array String) := trees.map fun _ => ("", #[])
  for s in segs do
    if s.kind == .newline then continue
    let t := jq (String.ofList s.text)
    if s.kind == .lead then lines := lines.modify s.line fun (_, xs) => (t, xs)
    else
      let some i := ns.at_[(s.line, s.path)]? | return failed "a piece of the text belongs to no part"
      lines := lines.modify s.line fun (a, xs) => (a, xs.push (jarr [t, toString i]))
  let binderOf (text : String) (node : Nat) : Option Binder :=
    let p := (ns.nodes[node]?).map (·.place)
    (r.binders.find? fun b => b.name == text && some b.pos == p).orElse fun _ => r.binders.find? (·.name == text)
  let names := ns.names.toList.map fun (t, i) =>
    match binderOf t i with
    | some b => jarr [jq t, jq b.original, jq b.kind, jq (String.ofList b.type.tree.text), toString i]
    | none => jarr [jq t, jq "", jq "", jq "", toString i]
  -- the names of Lean that stand in the text because nobody gave words for them; not the
  -- name a definition defines, which its reading names as written (a place with `=` that is
  -- not under `noPlace`)
  let env ← getEnv
  -- the field a `field` node names: under `fieldOf` the place is that of the projection;
  -- under `to` and `is` (a value of a structure written out or changed) it is that of the
  -- field's value in the application of the constructor
  let fieldName (n : Node) : Option Name :=
    let inValue := (n.parent.bind (ns.nodes[·]?)).any fun q => q.what == "to" || q.what == "is"
    if n.place.contains noPlace then do
      -- a value written out as the form of a branch has no place of the proposition: the field of the
      -- structure whose constructor stands in front of it
      let mut k := n.parent
      for _ in [0:ns.nodes.size] do
        let q ← ns.nodes[← k]?
        if q.what == "record" then break
        k := q.parent
      let at_ ← k
      let c ← ns.nodes.find? fun x => x.parent == some at_ && x.what == "const"
      let some (.ctorInfo ci) := env.find? (← cx.vocabulary.ofShown[c.text]?) | none
      let info ← getStructureInfo? env ci.induct
      info.getProjFn? (← cx.vocabulary.fieldOf? info n.text)
    else if inValue then do
      let i ← n.place.back?
      let x ← termAt e n.place.pop
      let some (.ctorInfo ci) := env.find? (← x.getAppFn.constName?) | none
      let info ← getStructureInfo? env ci.induct
      if i < ci.numParams + 1 then none
      info.getProjFn? (i - ci.numParams - 1)
    else do
      let f ← (termAt e n.place).bind (·.getAppFn.constName?)
      if (env.getProjectionFnInfo? f).isSome then some f else none
  let bare := Id.run do
    let mut out : Array String := #[]
    for n in ns.nodes do
      let own := (placeT n.place).startsWith "=" && !n.place.contains noPlace
      if n.what == "const" && !own && n.ref != "null" && !out.contains n.ref then out := out.push n.ref
      if n.what == "field" then
        let some f := fieldName n | continue
        let t := jq (f.toString (escape := true))
        -- by the text shown: the name of the field in Lean, also where a word for it exists
        -- and was not used
        let raw := (f.componentsRev.head?.map (·.toString (escape := false))).getD ""
        if (env.getProjectionFnInfo? f).isSome && n.text == raw && !out.contains t then
          out := out.push t
    return out.toList
  -- a column shown by its name: its number in `columns`
  let columnAt (n : Node) : Option Nat :=
    if n.what == "field" then r.columns.findIdx? fun c => c.1 == n.place && c.2.2.2 == n.text else none
  let nodes := ns.nodes.toList.map fun n =>
    if let some i := columnAt n then
      jarr [(n.parent.map toString).getD "-1", jq "column", jq (placeT n.place), toString i]
    else
    let ref := if n.what == "field" then ((fieldName n).map fun f => jq (f.toString (escape := true))).getD "null" else n.ref
    jarr ([(n.parent.map toString).getD "-1", jq n.what, jq (placeT n.place)] ++ if ref == "null" then [] else [ref])
  let rows := rowsOf ns l 0
  let table := if rows.length < 2 && (rows.head?.map (·.2.length)).getD 0 < 2 then "null" else
    jarr (rows.map fun (k, cs) => jarr [jq k, jarr cs])
  let fields := (← fieldRows cx.vocabulary ns e l).getD "null"
  let unread := r.unread.toList.map fun (p, s, w) => jarr [jq (placeT p), jq s, jq w]
  let unq (t : String) : String := if t.length ≥ 2 && t.startsWith "\"" then ((t.drop 1).dropEnd 1).toString else t
  let original (b : Binder) : String :=
    let o := b.original
    if Flowtract.Reading.nameOk o.toList && o != "[anonymous]" && !o.startsWith "_" then o else "x"
  -- a name comes from words of an author where it is neither the Lean name nor the Lean name
  -- with a number added to tell it from another
  let authored (b : Binder) : Bool :=
    let o := original b
    b.name != o && !(b.name.startsWith o && (b.name.drop o.length).all Char.isDigit)
  let facts : Flowtract.Reading.Quality.ReadingFacts :=
    { extent := extentKey r.extent
      bare := bare.map unq
      unread := r.unread.toList.map fun (p, s, w) => (placeT p, s, w)
      variables := (r.binders.toList.filter (·.kind != "alias")).map fun b =>
        { shown := b.name, original := b.original, authored := authored b, carried := b.carried, refusedNoun := b.refusedNoun }
      unresolved := (ns.nodes.toList.filter fun n => n.what == "const" && n.ref == "null").map (·.text) }
  return (jobj ([("extent", jq (extentKey r.extent)), ("of", jq kind),
    ("lines", jarr (lines.toList.map fun (a, xs) => jarr ((if a.isEmpty then jq "" else a) :: xs.toList))),
    ("nodes", jarr nodes), ("names", jarr names), ("logic", logic), ("table", table), ("fields", fields)] ++
    (if r.columns.isEmpty then [] else
      [("columns", jarr (r.columns.toList.map fun (_, t, i, n) => jarr [jq n, jq t, toString i]))]) ++
    (if bare.isEmpty then [] else [("bare", jarr bare)]) ++
    (if unread.isEmpty then [] else [("unread", jarr unread)]) ++ extra ++ [("lean", lean)]), facts)

/-- What every reading of the catalog refers to: the words of the language and the phrases. -/
def vocabularyJ (v : Vocabulary) : MetaM String := do
  let phrases ← v.entries.toList.mapM fun e => do
    let shown ← lambdaTelescope e.pattern fun _ b => do
      match (← bounded? (ppRuns b)).join with
      | some rs => return jarr (rs.toList.map fun (t, _, c) => if c.isEmpty then jq t else jarr [jq c, jq t])
      | none => return "null"
    let id := (e.name.componentsRev.head?.map (·.toString (escape := false))).getD ""
    let note := if e.note.isEmpty then Flowtract.Reading.Ja.explain (id.map fun c => if c == '_' then '-' else c) else e.note
    let about := match e.body.getAppFn.constName? with
      | some c => jq (c.toString (escape := true)) | none => "null"
    return jarr [jq (e.name.toString (escape := true)), jq e.text, jq note, shown, about, if e.own then "true" else "false"]
  let words := Flowtract.Reading.Ja.words.map fun (i, _, t) => jarr [jq i, jq t, jq (Flowtract.Reading.Ja.explain i)]
  let problems := v.problems.toList.map fun p => jarr [jq p.declaration, jq p.message, if p.used then "true" else "false"]
  return jobj [("format", jq format), ("labels", jarr (Flowtract.Reading.Ja.labels.map fun (a, b) => jarr [jq a, jq b])),
    ("words", jarr words), ("phrases", jarr phrases), ("problems", jarr problems)]

/-- The phrases a part of a reading uses. -/
partial def phrasesIn : A → Std.HashSet Name → Std.HashSet Name
  | .tok .., acc => acc
  | .node _ _ p ks, acc => ks.foldl (fun acc k => phrasesIn k acc) (match p with | some n => acc.insert n | none => acc)

/-- What the readings of a catalog give: the data of each reading by the text of the name, the
data of the vocabulary, the counts as a line, and what the quality check needs
(`Flowtract.Reading.Quality`). -/
structure All where
  /-- Whether they were made at all; the rest is empty where they were not. -/
  made : Bool := true
  readings : Std.HashMap String String := {}
  vocabulary : String := "null"
  counts : String := ""
  facts : Std.HashMap String Flowtract.Reading.Quality.ReadingFacts := {}
  /-- Declaration → the variables `reading_names` names for it. -/
  namesGiven : Std.HashMap String (List String) := {}
  kept : List (String × String) := []
  /-- Declaration, message, whether it says only that the words have a negation or a quantity. -/
  problems : List (String × String × Bool) := []
  unusedPhrases : List String := []
  /-- How many theorems and definitions had no reading made because no requirement leads to them. -/
  notReached : Nat := 0
  /-- `premisesJ`, `schemasJ`. -/
  premises : String := "[]"
  schemas : String := "[]"
  /-- `runsJ`. -/
  runs : String := "[]"
  /-- The tables whose columns the readings call by name: those declared, and the final tables with the stated output columns. -/
  inputs : List Flowtract.Schema.Table := []
  outputs : List Flowtract.Schema.Table := []

/-- The goal of normal execution of one requirement system (`Flowtract.Spec.normalExecutionGoal`), applied
to all assumptions the system states, common and individual, as `Verify.runStated` gives them, to
`Flowtract.Verify.pipelineModel` for the model of its pipeline and to `Flowtract.Verify.pipelineContracts`
for the contracts its project declares. -/
def runStatement? (env : Environment) (assumptions : List Name) : Option Expr := do
  let model := ``Flowtract.Verify.pipelineModel
  let contracts := ``Flowtract.Verify.pipelineContracts
  let goal := Flowtract.Spec.normalExecutionGoal
  if !env.contains goal || !env.contains model || !env.contains contracts || !assumptions.all env.contains then none
  let type : Expr := .const ``Flowtract.AssumptionDef []
  let list := assumptions.foldr (fun a l => mkApp3 (.const ``List.cons [.zero]) type (.const a []) l)
    (.app (.const ``List.nil [.zero]) type)
  return mkApp3 (.const goal []) (.const model []) (.const contracts []) list

/-- The readings of the declarations given, by the text of their names, and the vocabulary;
with the counts (full, part, none) of theorems and of definitions. A failure here is the
absence of readings, never a failure of the catalog. `shown`: the constants the catalog is made
from (requirements, purposes, targets, description of the project), which are not read. `systems`:
the final tables with a requirement system, each with the assumptions it states; for each the goal
of normal execution is read as the statement about its pipeline (`runStatement?`). `keep`: which of them a reading is
made for; the others count for the vocabulary only (`All.notReached`). -/
def all (basics : Array Entry) (env : Environment) (names : List (String × Name)) (shown : List Name := [])
    (systems : List (String × List Name) := []) (keep : String → Bool := fun _ => true) : IO All := do
  let cat ← match ← catalogOf basics env (names.map (·.2)) with
    | .ok c => pure c
    | .error e => return { counts := e, made := false }
  let cx : Context :=
    { vocabulary := cat.vocabulary
      phrases := Id.run do
        let mut m := {}
        for h : i in [0:cat.vocabulary.entries.size] do m := m.insert cat.vocabulary.entries[i].name i
        return m }
  let names := names.filter fun (_, n) => !(env.find? n).any givesWords
  let mut out : Std.HashMap String String := {}
  let mut facts : Std.HashMap String Flowtract.Reading.Quality.ReadingFacts := {}
  let mut counts := Array.replicate 9 0
  let mut used : Std.HashSet Name := {}
  let mut notReached := 0
  -- what those refer to: words for it are in use, although no reading shows them
  let mut usedApart : Std.HashSet Name := {}
  let mut unusedRows : List (String × String × Bool) := []
  for (s, n) in names do
    -- the constants the catalog itself shows (the requirements, the purposes) are no definitions a
    -- reader looks up: their content is the catalog, and they are counted apart
    if shown.contains n then
      facts := facts.insert s { extent := "none", why := "カタログの要件・目的の画面が、この定数の内容を示す", made := false }
      counts := counts.modify 8 (· + 1)
      continue
    unless keep s do
      match env.find? n with
      | some (.thmInfo t) => notReached := notReached + 1; usedApart := usedApart.insertMany t.type.getUsedConstants
      | some (.defnInfo d) =>
        notReached := notReached + 1; usedApart := (usedApart.insertMany d.type.getUsedConstants).insertMany d.value.getUsedConstants
      | _ => pure ()
      continue
    let some r ← readDeclaration cat env n | continue
    if let some why := (env.find? n).bind tooDeep? then
      out := out.insert s (jobj [("extent", jq "none"), ("of", jq (if (env.find? n) matches some (.thmInfo _) then "statement" else "definition")), ("why", jq why), ("lean", "null")])
      facts := facts.insert s { extent := "none", why, made := false }
      counts := counts.modify (match env.find? n with | some (.thmInfo _) => 2 | _ => 5) (· + 1)
      continue
    for (x, t) in (cat.vocabulary.rowNames[n]?).getD [] do
      if !r.namedUsed.contains x then
        unusedRows := unusedRows ++ [((privateToUserName n).toString, s!"reading_rows names the table {t} for {x}, and no column is shown by it: there is no such row variable, no written position of it, or the proposition itself says of which table the row is", false)]
    let j ← try runCore env readingLimit (inNamespace n do
        match env.find? n with
        | some (.thmInfo t) => return some (← readingJ cx "statement" (withoutDefaults t.type) (withoutDefaults t.type) 0 r)
        | some (.defnInfo d) =>
          let some (kind, e) ← saidBy d | return none
          let k ← lambdaTelescope (stripM d.value) fun _ b => do
            match b.getAppFn.constName?.bind env.find? with
            | some (.ctorInfo c) => return c.numParams
            | _ => return 0
          let target ← targetJ cat.vocabulary n
          -- a constant whose words are its own value (the name of a table): the page shows it once
          let same : Bool := match d.value.consumeMData with
            | .lit (.strVal s) => cat.vocabulary.entries.any fun w => w.noun && !w.own && w.body == .const n [] && w.text == s
            | _ => false
          return some (← readingJ cx kind (stripM e) d.value k r (target.toList.map (("target", ·)) ++ if same then [("same", "true")] else []))
        | _ => return none)
      catch e =>
        -- its reading could not be put into data within the bound: said in its place
        let why := ((toString e).splitOn "\n").headD ""
        pure (some (jobj [("extent", jq "none"), ("of", jq (if (env.find? n) matches some (.thmInfo _) then "statement" else "definition")), ("why", jq why), ("lean", "null")],
          { extent := "none", why, made := false }))
    let some (j, f) := j | continue
    -- the phrases this reading uses: in its lines, and as the types of its variables (a
    -- variable named by the noun of its type shows the noun as its name)
    for t in lineTrees r.blocks do used := phrasesIn t used
    for b in r.binders do used := phrasesIn b.type used
    out := out.insert s j
    facts := facts.insert s f
    let base := match env.find? n with | some (.thmInfo _) => 0 | _ => 3
    if r.extent == .full && (j.splitOn "\"bare\":[").length == 1 then counts := counts.modify (6 + base / 3) (· + 1)
    counts := counts.modify (base + match r.extent with | .full => 0 | .part => 1 | .none => 2) (· + 1)
  let mut runs := #[]
  let goal := Flowtract.Spec.normalExecutionGoal
  for (target, assumptions) in systems do
    -- a statement that cannot be made or read is said in its place, with the reason
    let failed (why : String) := jobj [("extent", jq "none"), ("of", jq "statement"), ("why", jq why), ("lean", "null")]
    let some e := runStatement? env assumptions
      | runs := runs.push (jarr [jq target, failed "a constant the statement names is not in the project"])
    let (blocks, j) ← try runCore env readingLimit (inNamespace goal do
        let r ← readOne cat goal e
        return (if r.extent == .none then #[] else r.blocks, (← readingJ cx "statement" e e 0 r).1))
      catch ex => pure (#[], failed (((toString ex).splitOn "\n").headD ""))
    for t in lineTrees blocks do used := phrasesIn t used
    runs := runs.push (jarr [jq target, j])
  let v ← runCore env 0 (vocabularyJ cat.vocabulary)
  let c (i : Nat) : String := toString counts[i]!
  let unusedPhrases := (cat.vocabulary.entries.toList.filter fun e => e.own && !used.contains e.name &&
      !(e.pattern.getAppFn.constName?.any usedApart.contains)).map
    fun e => (privateToUserName e.name).toString
  let premises ← premisesJ env cat.vocabulary names
  return { readings := out, vocabulary := v, facts, notReached, unusedPhrases, premises, schemas := schemasJ cat.vocabulary, runs := jarr runs.toList
           inputs := cat.vocabulary.schemas, outputs := cat.vocabulary.targets.map (·.2)
           counts := s!"theorems {c 0} full, {c 1} part, {c 2} none; definitions {c 3} full, {c 4} part, {c 5} none, {c 8} not read (shown by the catalog itself); no requirement leads to {notReached}; without a name of Lean that has no words: theorems {c 6}, definitions {c 7}"
           namesGiven := cat.vocabulary.names.fold (fun m k ps => m.insert ((userName k).toString) (ps.map (·.1))) {}
           kept := (cat.vocabulary.kept.toList.map fun (k, r) => ((userName k).toString, r)).mergeSort (·.1 ≤ ·.1)
           problems := cat.vocabulary.problems.toList.map (fun p => (p.declaration, p.message, p.notable)) ++ unusedRows }
where
  inNamespace {α : Type} (n : Name) (act : MetaM α) : MetaM α :=
    withTheReader Core.Context (fun c => { c with currNamespace := n.getPrefix, openDecls := [] }) act

end Generator.Readings
