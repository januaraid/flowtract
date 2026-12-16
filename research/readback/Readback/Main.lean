import Readback.Render
import Flowtract.Traceability

/-!
# readback — the reading of every proposition of two corpora, as JSON

Research prototype of the study E5-A (docs/readback-study.md). Not a product command.

    readback --formal-lib <dir of .olean of the formal package>
             [--project-lib <dir of .olean of a requirement project> --project-module <Module> ...]
             [--cases-lib <dir> --cases-module <Module> ... --must-differ <file>]
             --out <dir>

Corpora:

* `flowtract` — the propositions the requirements of Flowtract itself list under their
  conditions (`Flowtract.Traceability.requirements`, the field `statements` of every
  condition); `flowtract-supporting` — the other theorems the requirements list.
* `project` — of the modules given: every constant of type `Flowtract.ReqDef` (its field
  `post` is read), every constant of type `Flowtract.AssumptionDef` (its field `pred`) and
  every definition of type `Prop` (a generated goal; its body is read).

* `cases` — of the modules given with `--cases-module`: every definition of type `Prop`
  (constructed propositions that test the reading; `ReadbackCases`). `--must-differ` names
  a file of pairs of such definitions, one pair of names per line; the run ends with exit
  code 1 if the two propositions of a pair have the same reading in any of the three forms.

It writes `readings.json`, `stats.json` and `summary.txt` into the output directory, reads
compiled modules only, runs no code of a project and changes nothing else.
-/

open Lean Meta

namespace Readback

open Generator (jq jarr jobj)
open Generator.Math (N conv rebuild strip)

/-! ## What the author wrote -/

structure About where
  mean : Option String := none
  ex : Option String := none
  vars : List (String × String × Option String) := []

/-- Lines of a paragraph put together (as the catalog does): no blank between two lines
where either side of the break is not ASCII, one blank otherwise. -/
def joinLines : List String → String
  | [] => ""
  | [l] => l
  | l :: m :: rest =>
    let ascii (c : Option Char) := match c with | some c => c.toNat < 128 | none => false
    l ++ (if ascii l.back? && ascii m.front? then " " else "") ++ joinLines (m :: rest)

/-- The paragraphs `意味:` and `例:` and the lines after `変数:` of a documentation comment
(docs/lean-spec-conventions.md §11), as written. -/
def aboutOf (doc : Option String) : About :=
  match doc with
  | none => {}
  | some d =>
    let lines := (d.splitOn "\n").map fun l => l.trimAscii.toString
    let para (keys : List String) : Option String :=
      match lines.dropWhile (fun l => !keys.any (fun k => l.startsWith k)) with
      | [] => none
      | l :: rest =>
        let key := (keys.find? (fun k => l.startsWith k)).getD ""
        some (joinLines (((l.drop key.length).toString.trimAscii.toString :: rest.takeWhile (· ≠ "")).filter (· ≠ "")))
    let vars := ((lines.dropWhile (fun l => l ≠ "変数:" && l ≠ "変数：")).drop 1).takeWhile (·.startsWith "* `")
    let var (l : String) : Option (String × String × Option String) :=
      match (l.drop 3).toString.splitOn "` — " with
      | name :: rest@(_ :: _) =>
        let text := "` — ".intercalate rest
        match text.splitOn "。例: " with
        | role :: ex@(_ :: _) => some (name, role, some ("。例: ".intercalate ex))
        | _ => some (name, text, none)
      | _ => none
    { mean := para ["意味:", "意味："], ex := para ["例:", "例："], vars := vars.filterMap var }

def optJ (s : Option String) : String := match s with | some s => jq s | none => "null"

def About.json (a : About) : String :=
  if a.mean.isNone && a.ex.isNone && a.vars.isEmpty then "null"
  else jobj [("provenance", jq "author"), ("mean", optJ a.mean), ("ex", optJ a.ex),
    ("vars", jarr (a.vars.map fun (n, r, e) => jarr [jq n, jq r, optJ e]))]

def docOf (c : Name) : MetaM (Option String) := do
  try findDocString? (← getEnv) c catch _ => pure none

/-! ## Entries -/

structure Entry where
  id : Name
  corpus : String
  /-- theorem, statement (ReqDef.post), assumption (AssumptionDef.pred), goal. -/
  kind : String
  /-- Where the specification lists it: requirement, title, condition, text of the condition. -/
  context : List (String × String × String × String) := []

/-- The term that is read. -/
def Entry.term (ent : Entry) : MetaM (Option Expr) := do
  let env ← getEnv
  let some ci := env.find? ent.id | return none
  match ent.kind with
  | "theorem" => return some ci.type
  | "statement" | "assumption" =>
    let field := if ent.kind == "statement" then `Flowtract.ReqDef.post else `Flowtract.AssumptionDef.pred
    let some e ← projStruct? 8 (mkApp (mkConst field) (mkConst ent.id)) | return none
    return some (← cleanup e)
  | _ => return ci.value?

/-! ## Display aliases -/

partial def subterms (n : N) (acc : Array N) : Array N :=
  let acc := acc.push n
  match n with
  | .op _ _ cs => cs.foldl (fun a c => subterms c a) acc
  | .app _ fn args => args.foldl (fun a x => match x with | .inr m => subterms m a | .inl _ => a) (subterms fn acc)
  | .proj _ x _ _ => subterms x acc
  | .bind _ _ _ _ _ _ _ _ _ body => subterms body acc
  | _ => acc

/-- Occurrences of every sub-term, not looking inside the terms already chosen. -/
partial def occurrences (picked : Array Expr) (n : N) (acc : Std.HashMap Expr Nat) : Std.HashMap Expr Nat :=
  let e := rebuild n
  if picked.contains e then bump acc e
  else
    let acc := bump acc e
    match n with
    | .op _ _ cs => cs.foldl (fun a c => occurrences picked c a) acc
    | .app _ fn args =>
      args.foldl (fun a x => match x with | .inr m => occurrences picked m a | .inl _ => a) (occurrences picked fn acc)
    | .proj _ x _ _ => occurrences picked x acc
    | .bind _ _ _ _ _ _ _ _ _ body => occurrences picked body acc
    | _ => acc

def aliasable (n : N) : Bool :=
  match n with
  | .app "app" .. | .proj .. => true
  | .op rule .. => (symOf rule).isSome || rule == "length" || rule == "pair"
  | _ => false

/-- The display aliases of a proposition: sub-terms that are not propositions, have at
least `minSize` nodes, occur at least twice, and mention only variables in `allowed` (the
parameters and the variables of the leading telescope) — so that no alias stands for a
term with a variable bound further inside. Larger terms first; a smaller term is taken only
if it still occurs twice outside the larger ones. Numbered in the order of first
occurrence. -/
def findAliases (minSize : Nat) (allowed : Array FVarId) (body : N) : MetaM (Array (Expr × N)) := do
  let all := subterms body #[]
  let mut cands : Array (Expr × N × Nat) := #[]
  let counts := occurrences #[] body {}
  for h : i in [0:all.size] do
    let n := all[i]
    if !aliasable n || size n < minSize then continue
    let e := rebuild n
    if cands.any (·.1 == e) then continue
    if counts.getD e 0 < 2 then continue
    if e.hasLooseBVars then continue
    let fvs := (collectFVars {} e).fvarIds
    if !(fvs.all allowed.contains) then continue
    if (← try isProp e catch _ => pure true) then continue
    cands := cands.push (e, n, i)
  let sorted := cands.qsort fun a b => size a.2.1 > size b.2.1 || (size a.2.1 == size b.2.1 && a.2.2 < b.2.2)
  let mut picked : Array (Expr × N × Nat) := #[]
  for c in sorted do
    let occ := occurrences (picked.map (·.1)) body {}
    if occ.getD c.1 0 ≥ 2 then picked := picked.push c
  return (picked.qsort fun a b => a.2.2 < b.2.2).map fun (e, n, _) => (e, n)

/-! ## Names -/

/-- The names the variables of a proposition are shown by, in the order their binders
occur in the term: the first variable of a name by that name, a later one as `name#2`,
`name#3`, … — the convention of the documentation comments (`変数:`). -/
partial def assignNames (n : N) (st : Std.HashMap FVarId String × Array String × Std.HashMap String Nat) :
    Std.HashMap FVarId String × Array String × Std.HashMap String Nat :=
  match n with
  | .op _ _ cs => cs.foldl (fun a c => assignNames c a) st
  | .app _ fn args => args.foldl (fun a x => match x with | .inr m => assignNames m a | .inl _ => a) (assignNames fn st)
  | .proj _ x _ _ => assignNames x st
  | .bind _ _ name _ _ _ fv _ _ body =>
    let (names, used, seen) := st
    let base := shownBase name
    let k := seen.getD base 0 + 1
    let shown := if k == 1 then base else base ++ "#" ++ toString k
    assignNames body (names.insert fv.fvarId! shown, used.push shown, seen.insert base k)
  | _ => st

/-- The short name of every constant of a reading: the shortest ending of its name that no
other constant of the reading shares and that is neither a name a variable is shown by
(anywhere in the reading) nor a word of a fixed phrase. -/
def shortNames (consts : Array Name) (vars : Array String) : Std.HashMap Name String := Id.run do
  let comps (c : Name) : List String := (privateToUserName c).components.map (·.toString)
  let mut out : Std.HashMap Name String := {}
  for c in consts do
    let cs := comps c
    let n := cs.length
    let mut chosen := ".".intercalate cs
    for k in [1:n+1] do
      let suf := cs.drop (n - k)
      let clash := consts.any fun d =>
        d != c && (let ds := comps d; ds.length ≥ k && ds.drop (ds.length - k) == suf)
      let text := ".".intercalate suf
      if !clash && !vars.contains text && !reservedWords.contains text then
        chosen := text
        break
    out := out.insert c chosen
  return out

/-- What the two fields of a requirement project that are read stand for: fixed phrases
about the interface of the formal package. -/
def frameOf (kind : String) : Option String :=
  match kind with
  | "statement" => some "要件の文（ReqDef の post）。第 1 引数は入力のデータベース、第 2 引数はできあがった対象テーブルの内容である。"
  | "assumption" => some "前提の条件（AssumptionDef の pred）。引数は、この前提が宣言したテーブルだけを残した入力のデータベースである。"
  | "goal" => some "生成された証明目標（Flowtract が要件体系と実装のモデルから作った命題）。"
  | _ => none

/-! ## One record -/

structure Stat where
  id : String
  corpus : String
  kind : String
  size : Nat := 0
  /-- A: fixed rules only. B: also named definitions. C: a part stays in Lean's notation.
  D: no reading (a check failed or no term). -/
  cls : String := "D"
  counts : Std.HashMap String Nat := {}
  rules : Std.HashMap String Nat := {}
  heads : Std.HashMap Name Nat := {}
  reasons : Std.HashMap String Nat := {}
  consts : Array Name := #[]
  unfolded : Nat := 0
  aliases : Nat := 0
  depth : Nat := 0
  lines : Nat := 0
  linesUnfolded : Nat := 0
  glossed : Nat := 0
  bare : Nat := 0
  text : String := ""
  /-- The three forms as delivered (with aliases; unfolded). -/
  forms : List String := []
  distBare : Nat := 0
  expr : Option Expr := none
  mutants : Nat := 0
  detected : Nat := 0
  why : String := ""

partial def Node.depth : Node → Nat
  | .mk _ _ _ _ items _ => 1 + items.foldl (fun a n => max a n.depth) 0

def hmJ (m : Std.HashMap String Nat) : String :=
  jobj ((m.toList.toArray.qsort fun a b => a.1 < b.1).toList.map fun (k, v) => (k, toString v))

/-- Variants of the display model with one relation, connective or quantifier exchanged
for its neighbour: what a reader must be able to tell apart. Only the rule is exchanged;
the variants are rendered, never read back. -/
partial def mutants (n : N) : Array N :=
  let swap (r : String) : Option String :=
    let pairs := [("lt", "le"), ("le", "lt"), ("gt", "ge"), ("ge", "gt"), ("eq", "ne"), ("ne", "eq"),
      ("and", "or"), ("or", "and")]
    pairs.findSome? fun (a, b) =>
      if r == a then some b
      else if r.startsWith (a ++ "-") then some (b ++ (r.drop a.length).toString) else none
  match n with
  | .op rule head cs =>
    let own := match swap rule with | some r => #[N.op r head cs] | none => #[]
    let kids := (Array.range cs.size).flatMap fun i => (mutants cs[i]!).map fun m => N.op rule head (cs.set! i m)
    own ++ kids
  | .app rule fn args =>
    (Array.range args.size).flatMap fun i =>
      match (args[i]? : Option (Expr ⊕ N)) with
      | some (Sum.inr a) => (mutants a).map fun m => N.app rule fn (args.set! i (.inr m))
      | _ => #[]
  | .proj head x f name => (mutants x).map fun m => N.proj head m f name
  | .bind kind wrap name bi ty tySegs fv dep prop body =>
    let own := if kind == "all" && prop == false then #[N.bind "ex" wrap name bi ty tySegs fv dep prop body]
      else if kind == "ex" then #[N.bind "all" wrap name bi ty tySegs fv dep prop body] else #[]
    own ++ (mutants body).map fun m => N.bind kind wrap name bi ty tySegs fv dep prop m
  | _ => #[]

def aliasMinSize : Nat := 4

/-- The table form: quantified things, premises, conclusions. -/
def tableOf (about : About) (ps : Array B) (rd : Rd) : RM (String × String × Array (Expr × Nat)) := do
  let env ← getEnv
  modify fun s => { s with rowKeys := #[] }
  let typeAbout (b : B) : RM (Option String) := do
    match b.ty.getAppFn with
    | .const c _ => if isDistribution env c then pure none else pure (aboutOf (← (docOf c : MetaM _))).mean
    | _ => pure none
  let row (quant : String) (b : B) (range : Option Seg) (ann : Array Seg := #[]) : RM (String × String) := do
    -- the n-th variable of a name is shown, and written in the documentation comment, as `name#n`
    let name ← varName b
    let role := about.vars.find? (·.1 == name)
    let ta ← typeAbout b
    let ty := (← typeSeg b.ty).text
    let j := jobj [("name", jq name), ("type", jq ty), ("quantifier", jq quant), ("path", jq b.path),
      ("premise", if b.prop then "true" else "false"),
      ("range", match range with | some s => s.json | none => "null"),
      ("author", match role with
        | some (_, r, e) => jobj [("provenance", jq "author"), ("role", jq r), ("ex", optJ e)]
        | none => "null"),
      ("typeAuthor", match ta with
        | some m => jobj [("provenance", jq "author"), ("mean", jq m)]
        | none => "null")]
    modify fun s => { s with rowKeys := s.rowKeys ++ #[binderKey] ++
      (match range with | some r => r.keys | none => #[]) ++ ann.flatMap Seg.keys }
    let t := "　・" ++ (match range with | some s => s.text ++ " に現れる" | none => "") ++
      (if quant == "all" then "すべての " else "引数 ") ++ safeName name ++ "（" ++ ty ++ "）" ++
      (if range.isSome then logicPhrase "all-in-note" else "") ++ segsText ann ++
      (match role with | some (_, r, _) => " 〔著者の記述: " ++ safeAuthor r ++ "〕" | none => "")
    return (j, t)
  let mut vars0 : Array (String × String) := #[]
  for b in ps do vars0 := vars0.push (← row "parameter" b none)
  let vars := vars0
  let (items, concl) := match rd with
    | .tele _ items concl => (items.toList, concl)
    | r => ([], r)
  -- the telescope, with every variable in scope for what follows it
  let rec go (items : List Item) (vars : Array (String × String)) (prems : Array Node) :
      RM (Array (String × String) × Array Node × Bool × Array Node × Option (Array (Seg × Seg × String))) := do
    match items with
    | [] =>
      let (isAnd, kids) ← members concl
      let parts := match concl with | .conj _ _ xs => xs | r => #[r]
      let mut eqs : Array (Seg × Seg × String) := #[]
      let mut allEq := true
      for part in parts do
        match part with
        | .atom p (.op "eq" h cs) none =>
          -- the rows show the two sides only: where the reading has to say something about
          -- the equation itself, the conclusions are given as sentences
          if !(← quiet (saidAnn (.op "eq" h cs) p)).isEmpty then allEq := false
          eqs := eqs.push (← term cs[0]! (p ++ "/0"), ← term cs[1]! (p ++ "/1"), p)
        | _ => allEq := false
      return (vars, prems, isAnd, kids, if allEq && eqs.size ≥ 2 then some eqs else none)
    | .var b :: rest => do
      if b.prop then
        -- a binder whose type is a proposition is a premise (its type could not be read)
        let n ← namedPremise b none
        withBR b (go rest vars (prems.push n))
      else
        let r ← row "all" b none
        withBR b (go rest (vars.push r) prems)
    | .named b p :: rest => do
      let n ← namedPremise b (some p)
      withBR b (go rest vars (prems.push n))
    | .varIn b mem :: rest => do
      let coll ← match mem with
        | .op _ _ cs => term cs[0]! (b.path ++ "/0/0/0")
        | _ => pure (.fixed "?")
      let r ← row "all" b (some coll) (← saidAnn mem (b.path ++ "/0/0"))
      withBR b (go rest (vars.push r) prems)
    | .prem p :: rest => do
      let n ← block p
      go rest vars (prems.push n)
  let (vars', prems, isAnd, concls, eqs) ← go items vars #[]
  let vars := vars'
  let j := jobj [("things", jarr (vars.toList.map (·.1))),
    ("premises", jarr (prems.toList.map Node.json)),
    ("conclusions", jarr (concls.toList.map Node.json)),
    ("conclusionIsConjunction", if isAnd then "true" else "false"),
    ("equations", match eqs with
      | some rows => jarr (rows.toList.map fun (l, r, p) => jobj [("path", jq p), ("item", l.json), ("expected", r.json)])
      | none => "null")]
  let numbered (ns : Array Node) : List String :=
    (ns.toList.zipIdx).flatMap fun (n, i) =>
      match n.lines false "　　" false with
      | [] => []
      | l :: rest => ("　" ++ toString (i + 1) ++ ". " ++ (l.drop 2).toString) :: rest
  let t := "\n".intercalate (
    (if vars.isEmpty then [] else ["【対象】"] ++ vars.toList.map (·.2)) ++
    (if prems.isEmpty then [] else ["【前提】（" ++ (if prems.size == 1 then "これが成り立つとき" else "すべて成り立つとき") ++ "）"] ++ numbered prems) ++
    (match eqs with
      | some rows => ["【結論】（すべての行が成り立つ）", "　項目 ＝ 期待値"] ++
          rows.toList.map fun (l, r, _) => "　・" ++ l.text ++ " ＝ " ++ r.text
      | none => ["【結論】" ++ (if isAnd then "（すべて成り立つ）" else "")] ++ numbered concls))
  -- what the text of the table carries of `said` pieces
  let keys := (← get).rowKeys ++ prems.flatMap Node.keys ++
    (match eqs with
      | some rows => rows.flatMap fun (l, r, _) => l.keys ++ r.keys
      | none => concls.flatMap Node.keys)
  return (j, t, keys)

def process (ent : Entry) : MetaM (String × Stat) := do
  let stat : Stat := { id := ent.id.toString, corpus := ent.corpus, kind := ent.kind }
  let about := aboutOf (← docOf ent.id)
  let base := [("id", jq ent.id.toString), ("corpus", jq ent.corpus), ("kind", jq ent.kind),
    ("context", jarr (ent.context.map fun (r, t, c, a) =>
      jobj [("provenance", jq "author"), ("requirement", jq r), ("title", jq t), ("condition", jq c), ("about", jq a)])),
    ("author", about.json)]
  let fail (why : String) (lean : String) : MetaM (String × Stat) :=
    return (jobj (base ++ [("lean", jq lean), ("reading", "null"), ("none", jq why)]), { stat with why })
  let some e0 ← ent.term | fail "no-term" ""
  let e := strip e0
  let lean ← leanText e
  resetRecord
  let n ← try conv e catch _ => return ← fail "model-error" lean
  if !(rebuild n == e) then return ← fail "roundtrip" lean
  let (ps, body, bp) := params n ""
  let rd ← try withBs ps.toList (read settings 0 body bp) catch _ => return ← fail "reading-error" lean
  if !(rebuild (reparam ps (unread rd)) == e) then return ← fail "structure" lean
  let allowed := (ps.map (·.fv.fvarId!)) ++ (match rd with
    | .tele _ items _ => items.filterMap fun it => (itemB it).map (·.fv.fvarId!)
    | _ => #[])
  let aliases ← withBs ps.toList (findAliases aliasMinSize allowed body)
  let table := aliases.mapIdx fun i (e, _) => (e, i + 1)
  let (names, used, _) := assignNames n ({}, #[], {})
  let init (short : Std.HashMap Name String) (aliased counting : Bool) (checking : Bool := false) : St :=
    { aliases := if aliased then table else #[], names, usedNames := used, everNames := used, short, counting,
      checking }
  let header : RM String := do
    if ps.isEmpty then return ""
    let mut parts : Array String := #[]
    for b in ps do parts := parts.push (safeName (← varName b) ++ "（" ++ (← typeSeg b.ty).text ++ "）")
    return "引数 " ++ "、".intercalate parts.toList ++ " について："
  let run : RM (Node × String × String × String × Array (String × String) × String × Array String) := do
    let node ← block rd
    let (tj, tt, tableKeys) ← quiet (tableOf about ps rd)
    let linear ← quiet (term body bp)
    -- the legend of the aliases: each read with the smaller ones in place
    let mut legend : Array (String × String) := #[]
    let mut legendKeys : Array (Nat × Array (Expr × Nat)) := #[]
    for (ae, an) in aliases do
      let id := (table.find? (·.1 == ae)).map (·.2) |>.getD 0
      let was := (← get).aliases
      modify fun s => { s with aliases := was.filter (·.1 != ae) }
      let seg ← quiet (term an "")
      modify fun s => { s with aliases := was }
      legendKeys := legendKeys.push (id, seg.keys)
      legend := legend.push (jobj [("id", toString id), ("label", jq ("【式" ++ toString id ++ "】")),
        ("reading", seg.json), ("lean", jq (oneLine (← (leanText ae : MetaM _))))],
        "【式" ++ toString id ++ "】 ＝ " ++ seg.text)
    -- Every text form has to carry what the check of the reading took as said (`reliedRef`):
    -- each argument, universe level and type the reading says, and the type of each binder,
    -- once per occurrence. A form that does not is no reading.
    let mut faults : Array String := #[]
    let relied := ((← (reliedRef.get : IO _))[e]?).getD #[(mkNatLit 0, 9999)]
    let headKeys := ps.map fun _ => binderKey
    unless sameKeys relied (headKeys ++ node.keys) do faults := faults.push "sentences"
    -- the table has a row for every parameter
    unless sameKeys relied tableKeys do faults := faults.push "table"
    unless sameKeys relied (headKeys ++ linear.keys) do faults := faults.push "one line"
    -- an alias stands for a reading: its definition has to carry the same pieces
    for (id, keys) in node.aliasUses true ++ linear.aliasUses do
      match legendKeys.find? (·.1 == id) with
      | some (_, lk) => unless sameKeys lk keys do faults := faults.push s!"alias {id}"
      | none => faults := faults.push s!"alias {id} without a definition"
    return (node, tj, tt, linear.text, legend, ← header, faults)
  -- what the reading has to say although nobody wrote it (`Readback.Said`): the analysis of
  -- the proposition, and of every unfolded definition on the way; the passes are repeated
  -- until nothing more has to be said
  ensureAnalyzed n
  let mut (_, st1) ← (withBs ps.toList (run.run (init {} true true)) : MetaM _)
  let mut saidSize := (← (stamp : IO _))
  let mut again := true
  while again do
    ensureAnalyzed n
    let (_, st1') ← (withBs ps.toList (run.run (init {} true true)) : MetaM _)
    st1 := st1'
    let size := (← (stamp : IO _))
    again := size != saidSize
    saidSize := size
  let saidCount := (← (saidRef.get : IO _)).size
  -- first pass: which constants and variables the reading names; second pass: short names
  let short := shortNames st1.allConsts st1.everNames
  let ((node, tj, tt, linear, legend, header, faults), st) ←
    (withBs ps.toList (run.run (init short true true (checking := true))) : MetaM _)
  -- the names of the reading: a constant is shown by one name, no two constants by the same
  -- name, and no constant by a name a variable is shown by or by a word of a fixed phrase
  let mut nameFaults : Array String := #[]
  let mut shownConsts : Array String := #[]
  for c in st.allConsts do
    match short[c]? with
    | none => nameFaults := nameFaults.push s!"constant without a name of the reading: {c}"
    | some t =>
      if shownConsts.contains t || st.everNames.contains t || reservedWords.contains t then
        nameFaults := nameFaults.push s!"name shown for two things: {t}"
      shownConsts := shownConsts.push t
  for v in st.everNames do
    if reservedWords.contains v then nameFaults := nameFaults.push s!"variable named like a fixed word: {v}"
  -- the same reading without aliases and without unfolding, for the comparison of texts
  let cfg0 : Settings := { settings with unfoldDepth := 0 }
  let plainOf (m : N) : MetaM String := do
    try
      let r ← withBs ps.toList (read cfg0 0 m bp)
      let (x, _) ← (withBs ps.toList ((block r).run (init short false false)) : MetaM _)
      pure x.text
    catch _ => pure ""
  let plain ← plainOf body
  -- exchanged relations, connectives and quantifiers must read differently
  -- what the readings of the proposition itself needed, before the exchanged variants
  -- (which are not terms of the specification) are rendered
  let unreadable ← (unreadableRef.get : IO _)
  let unreadableText ← (unreadableTextRef.get : IO _)
  let leanNames0 ← (leanNamesRef.get : IO _)
  let (ladder1, ladder2) ← (ladderRef.get : IO _)
  let muts := mutants body
  let mut detected := 0
  for m in muts do
    if (← plainOf m) != plain then detected := detected + 1
  -- what the author wrote about the constants the reading names
  let env ← getEnv
  let mut glossed := 0
  let mut bare : Array String := #[]
  let mut distBare : Array String := #[]
  for c in st.consts do
    -- a constant of the Lean distribution that is shown by its name has no phrase and no
    -- text of an author: a name without explanation, like any other
    if isDistribution env c then
      distBare := distBare.push (c.toString (escape := true))
      bare := bare.push (c.toString (escape := true))
    else if (aboutOf (← docOf c)).mean.isSome then glossed := glossed + 1
    else bare := bare.push (c.toString (escape := true))
  let c (k : String) := st.cls.getD k 0
  let cls := if c "lean" > 0 then "C" else if c "named" == 0 then "A"
    else if bare.isEmpty then "B1" else "B2"
  let paramsJ := jarr (ps.toList.map fun b =>
    jobj [("name", jq (names.getD b.fv.fvarId! (nameOf b.name))), ("path", jq b.path)])
  -- a part in Lean's notation that does not read back: no reading
  if let some why := unreadable then
    return (jobj (base ++ [("lean", jq lean), ("reading", "null"), ("none", jq why),
      ("part", jq unreadableText)]), { stat with why })
  -- a text form that does not carry what the reading has to say, or a name shown for two
  -- things: no reading
  if !faults.isEmpty then
    return (jobj (base ++ [("lean", jq lean), ("reading", "null"), ("none", jq "reading-not-checked"),
      ("part", jq ("; ".intercalate faults.toList))]), { stat with why := "reading-not-checked" })
  if !nameFaults.isEmpty then
    return (jobj (base ++ [("lean", jq lean), ("reading", "null"), ("none", jq "names-not-unique"),
      ("part", jq ("; ".intercalate nameFaults.toList))]), { stat with why := "names-not-unique" })
  let frame := frameOf ent.kind
  let legendT := if legend.isEmpty then [] else
    ["ここで、次の別名を使う（表示上の略記であり、命題の一部ではない）。"] ++ legend.toList.map (·.2)
  let pre := (match frame with | some f => [f] | none => []) ++ (if header == "" then [] else [header])
  let join (xs : List String) := "\n".intercalate xs
  -- the names of the reading: every constant that is shown by a shorter name than its full
  -- one, as the last line of every text form, so that two readings that name different
  -- constants by the same short name are different texts
  let namePairs := st.allConsts.toList.filterMap fun c =>
    let full := fullName c
    let shown := safeName ((short[c]?).getD (c.toString (escape := true)))
    if shown == full then none else some (shown, full)
  -- the constants inside parts in Lean's notation whose full name the text does not show
  let leanNames := (leanNames0.toList.filter fun c => !st.allConsts.contains c).map fullName
  let namesT := (if namePairs.isEmpty then [] else
    [logicPhrase "names" ++ "、".intercalate (namePairs.map fun (a, b) => a ++ " ＝ " ++ b)]) ++
    (if leanNames.isEmpty then [] else [logicPhrase "lean-names" ++ "、".intercalate leanNames])
  let textBody := join (pre ++ [node.text false] ++ legendT)
  let textUnfoldedBody := join (pre ++ [node.text true] ++ legendT)
  let text := join ([textBody] ++ namesT)
  let textUnfolded := join ([textUnfoldedBody] ++ namesT)
  let tableText := join (pre ++ [tt] ++ legendT ++ namesT)
  -- the one-line form: the parameters, the line, the definitions of the aliases it uses
  let linear := join ((if header == "" then [] else [header]) ++ [linear] ++ legendT ++ namesT)
  let stat := { stat with
    size := size n, cls, counts := st.cls, rules := st.rules, heads := st.heads, reasons := st.reasons,
    consts := st.allConsts, unfolded := st.unfolded, aliases := aliases.size, depth := node.depth,
    lines := (textBody.splitOn "\n").length, linesUnfolded := (textUnfoldedBody.splitOn "\n").length,
    text := plain, forms := [textUnfolded, tableText, linear, text],
    distBare := distBare.size, expr := some e, mutants := muts.size, detected,
    glossed, bare := bare.size }
  let j := jobj (base ++ [
    ("lean", jq lean),
    ("checks", jobj [("displayModelReadBack", "true"), ("readingModelReadBack", "true")]),
    ("frame", optJ frame),
    ("formula", formulaJ n),
    ("parameters", paramsJ),
    ("reading", node.json),
    ("table", tj),
    ("aliases", jarr (legend.toList.map (·.1))),
    ("text", jq text),
    ("textUnfolded", jq textUnfolded),
    ("tableText", jq tableText),
    ("linearText", jq linear),
    ("names", jarr (namePairs.map fun (a, b) => jobj [("short", jq a), ("full", jq b)])),
    ("leanNames", jarr (leanNames.map jq)),
    ("said", toString saidCount),
    ("notationSteps", jarr [toString ladder1, toString ladder2]),
    ("constants", jarr (st.allConsts.toList.map fun c => jq (c.toString (escape := true)))),
    ("constantsWithoutAuthorMeaning", jarr (bare.toList.map jq)),
    ("distributionConstantsWithoutPhrase", jarr (distBare.toList.map jq)),
    ("stats", jobj [("size", toString (size n)), ("class", jq cls), ("nodes", hmJ st.cls),
      ("reasons", hmJ st.reasons), ("unfolded", toString st.unfolded), ("depth", toString node.depth),
      ("constantsWithAuthorMeaning", toString glossed), ("constantsWithout", toString bare.size),
      ("mutants", toString muts.size), ("mutantsReadDifferently", toString detected)])])
  return (j, stat)

/-! ## The glossary -/

def kindOfConst (env : Environment) (c : Name) : String :=
  match env.find? c with
  | some (.thmInfo _) => "theorem"
  | some (.defnInfo _) => if (env.getProjectionFnInfo? c).isSome then "field" else "definition"
  | some (.ctorInfo _) => "constructor"
  | some (.inductInfo _) => "type"
  | some (.axiomInfo _) => "axiom"
  | some (.opaqueInfo _) => "opaque"
  | _ => "other"

/-- A constant a reading shows by name: what its author wrote, and the reading of its body
where it is a definition that is not recursive. -/
def glossaryEntry (c : Name) : MetaM (String × Array Name) := do
  let env ← getEnv
  let about := aboutOf (← docOf c)
  let kind := kindOfConst env c
  let ty ← match env.find? c with
    | some ci => leanText ci.type
    | none => pure ""
  let base := [("name", jq (c.toString (escape := true))), ("kind", jq kind), ("type", jq (oneLine ty)),
    ("author", about.json)]
  let none' (why : String) := (jobj (base ++ [("reading", "null"), ("none", jq why)]), (#[] : Array Name))
  match env.find? c with
  | some (.defnInfo v) =>
    if kind == "field" then return none' "field"
    if recursiveBody env c v.value then return none' "recursive"
    if Generator.sizeUpTo 1500 v.value > 1500 then return none' "too-large"
    let e := strip v.value
    resetRecord
    let n ← try conv e catch _ => return none' "model-error"
    if !(rebuild n == e) then return none' "roundtrip"
    let (ps, body, bp) := params n ""
    let isP ← withBs ps.toList (try isProp (rebuild body) catch _ => pure false)
    let cfg : Settings := { settings with unfoldDepth := 0 }
    let (names, used, _) := assignNames n ({}, #[], {})
    let pass (short : Std.HashMap Name String) (checking : Bool := false) : MetaM ((Node × String) × St) :=
      withBs ps.toList (do
        let init : St := { counting := false, names, usedNames := used, everNames := used, short, checking }
        let header : RM String := do
          if ps.isEmpty then return ""
          let mut parts : Array String := #[]
          for b in ps do parts := parts.push (safeName (← varName b) ++ "（" ++ (← typeSeg b.ty).text ++ "）")
          return "引数 " ++ "、".intercalate parts.toList ++ " について：\n"
        if isP then
          let rd ← read cfg 0 body bp
          if !(rebuild (reparam ps (unread rd)) == e) then throwError "structure"
          (do let x ← block rd; return (x, ← header) : RM _).run init
        else
          (do let s ← term body bp; return (Node.mk "term" (ruleOfSeg s) bp #[s] #[] none, ← header) : RM _).run init)
    ensureAnalyzed n
    let mut (_, st1) ← pass {}
    let mut saidSize := (← (stamp : IO _))
    let mut again := true
    while again do
      ensureAnalyzed n
      let (_, st1') ← pass {}
      st1 := st1'
      let size := (← (stamp : IO _))
      again := size != saidSize
      saidSize := size
    let short := shortNames st1.allConsts st1.everNames
    let ((node, header), st) ← pass short (checking := true)
    if let some why ← (unreadableRef.get : IO _) then return none' why
    let relied := ((← (reliedRef.get : IO _))[e]?).getD #[(mkNatLit 0, 9999)]
    unless sameKeys relied (ps.map (fun _ => binderKey) ++ node.keys) do return none' "reading-not-checked"
    let mut shownConsts : Array String := #[]
    for c in st.allConsts do
      let some t := short[c]? | return none' "names-not-unique"
      if shownConsts.contains t || st.everNames.contains t || reservedWords.contains t then
        return none' "names-not-unique"
      shownConsts := shownConsts.push t
    return (jobj (base ++ [("formula", formulaJ n), ("reading", node.json), ("text", jq (header ++ node.text)),
      ("proposition", if isP then "true" else "false")]), st.allConsts)
  | _ => return none' kind

/-! ## Main -/

structure Args where
  formalLib : Option String := none
  projectLib : Option String := none
  modules : List Name := []
  casesLib : Option String := none
  cases : List Name := []
  mustDiffer : Option String := none
  out : Option String := none

def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--formal-lib" :: v :: r, a => parseArgs r { a with formalLib := some v }
  | "--project-lib" :: v :: r, a => parseArgs r { a with projectLib := some v }
  | "--project-module" :: v :: r, a => parseArgs r { a with modules := a.modules ++ [v.toName] }
  | "--cases-lib" :: v :: r, a => parseArgs r { a with casesLib := some v }
  | "--cases-module" :: v :: r, a => parseArgs r { a with cases := a.cases ++ [v.toName] }
  | "--must-differ" :: v :: r, a => parseArgs r { a with mustDiffer := some v }
  | "--out" :: v :: r, a => parseArgs r { a with out := some v }
  | x :: _, _ => .error s!"unknown or incomplete option: {x}"

def flowtractEntries : List Entry := Id.run do
  let reqs := Flowtract.Traceability.requirements
  let mut direct : Array Entry := #[]
  let mut support : Array Entry := #[]
  for r in reqs do
    for g in r.guarantees do
      for s in g.statements do
        match direct.findIdx? (·.id == s) with
        | some i => direct := direct.modify i fun e => { e with context := e.context ++ [(r.id, r.title, g.title, g.about)] }
        | none => direct := direct.push { id := s, corpus := "flowtract", kind := "theorem", context := [(r.id, r.title, g.title, g.about)] }
  for r in reqs do
    for s in r.theorems do
      if direct.any (·.id == s) then continue
      match support.findIdx? (·.id == s) with
      | some i => support := support.modify i fun e => { e with context := e.context ++ [(r.id, r.title, "", "")] }
      | none => support := support.push { id := s, corpus := "flowtract-supporting", kind := "theorem", context := [(r.id, r.title, "", "")] }
  return direct.toList ++ support.toList

def casesEntries (env : Environment) (modules : List Name) : List Entry := Id.run do
  let mut out : Array Entry := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | continue
    for c in (env.header.moduleData[idx.toNat]!).constNames do
      if c.isInternal then continue
      match env.find? c with
      | some (.defnInfo v) => if v.type.isProp then out := out.push { id := c, corpus := "cases", kind := "case" }
      | _ => pure ()
  return (out.qsort fun a b => a.id.toString < b.id.toString).toList

def projectEntries (env : Environment) (modules : List Name) : List Entry := Id.run do
  let mut out : Array Entry := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | continue
    let names := (env.header.moduleData[idx.toNat]!).constNames
    for c in names do
      if c.isInternal then continue
      match env.find? c with
      | some (.defnInfo v) =>
        if v.type.isConstOf `Flowtract.ReqDef then
          out := out.push { id := c, corpus := "project", kind := "statement" }
        else if v.type.isConstOf `Flowtract.AssumptionDef then
          out := out.push { id := c, corpus := "project", kind := "assumption" }
        else if v.type.isProp then
          out := out.push { id := c, corpus := "project", kind := "goal" }
      | _ => pure ()
  return (out.qsort fun a b => a.id.toString < b.id.toString).toList

def sortedCounts {κ : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ Nat) (key : κ → String) : List (String × Nat) :=
  ((m.toList.map fun (k, v) => (key k, v)).toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)).toList

def pct (a b : Nat) : String :=
  if b == 0 then "-" else
    let x := a * 1000 / b
    toString (x / 10) ++ "." ++ toString (x % 10) ++ "%"

unsafe def run (argv : List String) : IO UInt32 := do
  let a ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e => IO.eprintln e; return 2
  let (some formalLib, some out) := (a.formalLib, a.out)
    | IO.eprintln "--formal-lib and --out are required"; return 2
  let sysroot ← try findSysroot catch e => IO.eprintln s!"Lean toolchain: {e}"; return 5
  let paths : List System.FilePath :=
    [(formalLib : System.FilePath)] ++ (match a.projectLib with | some p => [(p : System.FilePath)] | none => [])
      ++ (match a.casesLib with | some p => [(p : System.FilePath)] | none => [])
  initSearchPath sysroot paths
  let roots := [`Flowtract.Traceability] ++ a.modules ++ a.cases
  let env0 ← try importModules (roots.toArray.map fun r => { module := r }) {}
    catch e => IO.eprintln s!"{e}"; return 3
  let core ← try Generator.coreEnvironment catch e => IO.eprintln s!"Lean distribution: {e}"; return 5
  let env := Generator.graft core env0
  -- the same modules once more, with the extension states (instances, notations,
  -- elaborators): instance resolution and the check of Lean's notation run in it
  enableInitializersExecution
  let envI ← try importModules (roots.toArray.map fun r => { module := r }) {} (loadExts := true)
    catch e => IO.eprintln s!"{e}"; return 3
  instanceEnv.set (some envI)
  baseEnvRef.set (some envI)
  let entries := flowtractEntries ++ projectEntries env a.modules ++ casesEntries env a.cases
  let conditions := Flowtract.Traceability.requirements.foldl (fun acc r => acc + r.guarantees.length) 0
  let withProp := Flowtract.Traceability.requirements.foldl
    (fun acc r => acc + (r.guarantees.filter (!·.statements.isEmpty)).length) 0
  let mut records : Array String := #[]
  let mut stats : Array Stat := #[]
  let trace := (← IO.getEnv "READBACK_TRACE").isSome
  let entries := match (← IO.getEnv "READBACK_LIMIT").bind (·.toNat?) with
    | some k => entries.take k
    | none => entries
  for ent in entries do
    let ctx : Core.Context :=
      { fileName := "<readback>", fileMap := default, maxHeartbeats := 0
        currNamespace := ent.id.getPrefix, openDecls := [] }
    let t0 ← IO.monoMsNow
    let t1 ← IO.monoMsNow
    if trace then IO.eprintln s!"{ent.id} env {t1 - t0} ms"
    let r ← try
        let (x, _) ← ((process ent).run' {}).toIO ctx { env }
        pure x
      catch ex =>
        pure (jobj [("id", jq ent.id.toString), ("corpus", jq ent.corpus), ("kind", jq ent.kind),
          ("reading", "null"), ("none", jq ("exception: " ++ toString ex))],
          { id := ent.id.toString, corpus := ent.corpus, kind := ent.kind, why := "exception" })
    if trace then IO.eprintln s!"{ent.id} done {(← IO.monoMsNow) - t1} ms"
    records := records.push r.1
    stats := stats.push r.2
  -- the glossary: constants the readings name, and the constants their bodies name (one level)
  let mut glossary : Array (Name × String) := #[]
  let mut todo : Array Name := #[]
  for s in stats do
    for c in s.consts do
      if !todo.contains c then todo := todo.push c
  let mut level := 0
  while level < 2 do
    let mut next : Array Name := #[]
    for c in todo do
      if glossary.any (·.1 == c) || isDistribution env c then continue
      let ctx : Core.Context :=
        { fileName := "<readback>", fileMap := default, maxHeartbeats := 0
          currNamespace := c.getPrefix, openDecls := [] }
      let r ← try
          let (x, _) ← ((glossaryEntry c).run' {}).toIO ctx { env }
          pure x
        catch ex => pure (jobj [("name", jq (c.toString (escape := true))), ("reading", "null"),
          ("none", jq ("exception: " ++ toString ex))], #[])
      glossary := glossary.push (c, r.1)
      for d in r.2 do
        if !next.contains d then next := next.push d
    todo := next
    level := level + 1
  -- phrases
  let phrases := allPhrases
  let fam (id : String) : String :=
    let id := if id.endsWith "~" then (id.dropEnd 1).toString else id
    if id.endsWith "-nat" then (id.dropEnd 4).toString
    else if id.endsWith "-int" then (id.dropEnd 4).toString else id
  IO.FS.createDirAll out
  let outDir : System.FilePath := out
  IO.FS.writeFile (outDir / "readings.json") (jobj [
    ("schema", jq "flowtract-readback-prototype/1"),
    ("note", jq "Research prototype of the study E5-A. Every reading is the output of the program; texts marked provenance=author are copied from documentation comments or from the requirement index."),
    ("settings", jobj [("unfoldDepth", toString settings.unfoldDepth), ("aliasMinSize", toString aliasMinSize),
      ("lean", jq Lean.versionString)]),
    ("phrases", jarr (phrases.map fun (id, p) => jobj [("id", jq id), ("phrase", jq p)])),
    ("symbols", Generator.Math.rulesJ),
    ("records", "[\n" ++ ",\n".intercalate records.toList ++ "\n]"),
    ("glossary", "[\n" ++ ",\n".intercalate (glossary.toList.map (·.2)) ++ "\n]")] ++ "\n")
  -- the summary
  let mut lines : Array String := #[]
  lines := lines.push s!"conditions of Flowtract.Traceability: {conditions}, with propositions: {withProp}"
  let corpora := ["flowtract", "flowtract-supporting", "project", "cases"]
  for cp in corpora do
    let ss := stats.filter (·.corpus == cp)
    let total := ss.size
    let sizeAll := ss.foldl (fun acc s => acc + s.size) 0
    lines := lines.push s!"\n== corpus {cp}: {total} propositions, {sizeAll} nodes of the display model"
    for k in ["A", "B1", "B2", "C", "D"] do
      let xs := ss.filter (·.cls == k)
      let sz := xs.foldl (fun acc s => acc + s.size) 0
      lines := lines.push s!"class {k}: {xs.size} ({pct xs.size total}); by size {sz} ({pct sz sizeAll})"
    let sum (k : String) := ss.foldl (fun acc s => acc + s.counts.getD k 0) 0
    let allNodes := ["fixed", "named", "lean", "benign", "var", "lit"].foldl (fun acc k => acc + sum k) 0
    for k in ["fixed", "var", "lit", "named", "lean", "benign"] do
      lines := lines.push s!"reading nodes {k}: {sum k} ({pct (sum k) allNodes})"
    let whyD := ss.filter (·.cls == "D") |>.map fun s => s.id ++ " (" ++ s.why ++ ")"
    if !whyD.isEmpty then lines := lines.push ("no reading: " ++ ", ".intercalate whyD.toList)
    let merge (f : Stat → Std.HashMap String Nat) : Std.HashMap String Nat :=
      ss.foldl (fun acc s => (f s).fold (fun m k v => m.insert k (m.getD k 0 + v)) acc) {}
    lines := lines.push ("reasons of parts left in Lean's notation: " ++
      ", ".intercalate ((sortedCounts (merge (·.reasons)) id).map fun (k, v) => s!"{k} {v}"))
    let withReason (r : String) := (ss.filter fun s => s.reasons.getD r 0 > 0).size
    lines := lines.push ("propositions with such a part: " ++ ", ".intercalate
      ((sortedCounts (merge (·.reasons)) id).map fun (k, _) => s!"{k} {withReason k}"))
    lines := lines.push ("rules (occurrences; propositions): " ++ ", ".intercalate
      ((sortedCounts (merge (·.rules)) id).map fun (k, v) =>
        s!"{k} {v};{(ss.filter fun s => s.rules.getD k 0 > 0).size}"))
    let heads : Std.HashMap Name Nat :=
      ss.foldl (fun acc s => s.heads.fold (fun m k v => m.insert k (m.getD k 0 + v)) acc) {}
    lines := lines.push (s!"named constants: {heads.size} distinct; the 40 most frequent: " ++ ", ".intercalate
      (((sortedCounts heads (·.toString)).take 40).map fun (k, v) => s!"{k} {v}"))
    let unf := ss.foldl (fun acc s => acc + s.unfolded) 0
    let al := (ss.filter (·.aliases > 0)).size
    let mu := ss.foldl (fun acc s => acc + s.mutants) 0
    let de := ss.foldl (fun acc s => acc + s.detected) 0
    lines := lines.push s!"unfolded applications: {unf}; propositions with aliases: {al}; exchanged variants: {mu}, read differently: {de}"
    let depths := ss.foldl (fun acc s => max acc s.depth) 0
    let longest := (ss.qsort fun a b => a.linesUnfolded > b.linesUnfolded).toList.take 8 |>.map fun s => s!"{s.id} {s.lines}/{s.linesUnfolded}"
    lines := lines.push s!"deepest nesting of a reading: {depths}; longest readings (lines without/with unfolding): {", ".intercalate longest}"
    let tl := ss.foldl (fun acc s => acc + s.lines) 0
    let tu := ss.foldl (fun acc s => acc + s.linesUnfolded) 0
    let gl := ss.foldl (fun acc s => acc + s.glossed) 0
    let ba := ss.foldl (fun acc s => acc + s.bare) 0
    let db := ss.foldl (fun acc s => acc + s.distBare) 0
    lines := lines.push s!"lines of all readings: {tl} without unfolding, {tu} with; named constants (per proposition, summed): {gl} with the author's 意味, {ba} without (of these {db} constants of the Lean distribution without a phrase)"
  -- Different propositions must never have the same text, in any form. Excepted and listed:
  -- records whose propositions are the same term (up to the names of bound variables), and
  -- records whose propositions are the same up to the unfolding of reducible definitions
  -- (`x > 0` and `0 < x`, an abbreviation and its body) — the notion of "the same term" of
  -- the check of what a reading leaves unsaid (`Readback.filledWith`).
  let reducibleEq (x y : Expr) : IO Bool := do
    let ctx : Core.Context := { fileName := "<readback>", fileMap := default, maxHeartbeats := 0 }
    try
      let (r, _) ← ((tryCatchRuntimeEx (withReducible (isDefEq x y)) (fun _ => pure false) : MetaM Bool).run' {}).toIO
        ctx { env }
      pure r
    catch _ => pure false
  let mut sameReducible : Array String := #[]
  let formNames := ["sentences with unfolding", "table", "one line", "sentences"]
  let mut sameText : Array String := #[]
  let mut sameProp : Array String := #[]
  for fi in [0:formNames.length] do
    let mut byText : Std.HashMap String (Array (String × Expr)) := {}
    for s in stats do
      if let some e := s.expr then
        if let some t := s.forms[fi]? then
          byText := byText.insert t ((byText.getD t #[]).push (s.id, e))
    for (_, xs) in byText.toList do
      if xs.size < 2 then continue
      let ids := ", ".intercalate ((xs.map (·.1)).qsort (· < ·)).toList
      if xs.all fun x => xs.all fun y => x.2 == y.2 then
        if !sameProp.contains ids then sameProp := sameProp.push ids
      else
        let mut allEq := true
        for x in xs do
          if allEq && !(← reducibleEq xs[0]!.2 x.2) then allEq := false
        if allEq then
          if !sameReducible.contains ids then sameReducible := sameReducible.push ids
        else sameText := sameText.push s!"{formNames[fi]!}: {ids}"
  sameText := sameText.qsort (· < ·)
  sameProp := sameProp.qsort (· < ·)
  lines := lines.push s!"\ndifferent propositions with the same reading text: {sameText.size}"
  for x in sameText do lines := lines.push ("  " ++ x)
  lines := lines.push s!"records with the same proposition (excepted): {sameProp.size}"
  for x in sameProp do lines := lines.push ("  " ++ x)
  sameReducible := sameReducible.qsort (· < ·)
  lines := lines.push s!"records with propositions that are the same up to reducible definitions (excepted): {sameReducible.size}"
  for x in sameReducible do lines := lines.push ("  " ++ x)
  -- phrases shared by rules of different families
  let mut shared : Array String := #[]
  for (i, p) in phrases do
    for (j, q) in phrases do
      if i < j && p == q && fam i != fam j then shared := shared.push s!"{i} = {j}"
  lines := lines.push s!"phrases: {phrases.length}; shared by different rules: {shared.size} {shared.toList}"
  lines := lines.push s!"glossary entries: {glossary.size}"
  IO.FS.writeFile (outDir / "summary.txt") ("\n".intercalate lines.toList ++ "\n")
  IO.FS.writeFile (outDir / "stats.json") (jarr (stats.toList.map fun s =>
    jobj [("id", jq s.id), ("corpus", jq s.corpus), ("kind", jq s.kind), ("class", jq s.cls),
      ("size", toString s.size), ("nodes", hmJ s.counts), ("reasons", hmJ s.reasons),
      ("rules", hmJ s.rules), ("unfolded", toString s.unfolded), ("aliases", toString s.aliases),
      ("depth", toString s.depth), ("lines", toString s.lines), ("linesUnfolded", toString s.linesUnfolded),
      ("constantsWithAuthorMeaning", toString s.glossed), ("constantsWithout", toString s.bare),
      ("mutants", toString s.mutants), ("mutantsReadDifferently", toString s.detected),
      ("none", jq s.why)]) ++ "\n")
  IO.println ("\n".intercalate lines.toList)
  -- the pairs of constructed propositions that must read differently, in every form
  let mut failed := 0
  if let some file := a.mustDiffer then
    let text ← try IO.FS.readFile file catch e => IO.eprintln s!"{e}"; return 3
    let mut pairs := 0
    let mut unread := 0
    for line in text.splitOn "\n" do
      let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
      match ws with
      | [x, y] =>
        if x.startsWith "#" then continue
        pairs := pairs + 1
        match stats.find? (·.id == x), stats.find? (·.id == y) with
        | some sx, some sy =>
          if sx.cls == "D" && sy.cls == "D" then
            -- neither has a reading: nothing that could be taken for the other
            unread := unread + 1
          else if sx.cls == "D" || sy.cls == "D" then
            failed := failed + 1; IO.eprintln s!"must-differ: no reading for {x} or {y}"
          else
            for (fx, fy, form) in List.zip sx.forms sy.forms |>.zip ["sentences with unfolding", "table", "one line", "sentences"] |>.map (fun ((p, q), f) => (p, q, f)) do
              if fx == fy then
                failed := failed + 1; IO.eprintln s!"must-differ: {x} and {y} read the same ({form})"
        | _, _ => failed := failed + 1; IO.eprintln s!"must-differ: {x} or {y} is not a proposition of the cases"
      | [] => pure ()
      | _ => if !(line.trimAscii.toString.startsWith "#") then
          failed := failed + 1; IO.eprintln s!"must-differ: not a pair: {line}"
    IO.println s!"\nmust-differ: {pairs} pairs, {failed} failures, {unread} pairs without any reading"
  if sameText.size > 0 then
    IO.eprintln s!"same text for different propositions: {sameText.size} groups (listed in summary.txt)"
    return 1
  if failed > 0 then return 1
  return 0

end Readback

unsafe def main (argv : List String) : IO UInt32 := do
  try Readback.run argv catch e => IO.eprintln s!"internal error: {e}"; return 5
