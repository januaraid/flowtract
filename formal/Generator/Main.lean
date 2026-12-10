import Generator.Read
import Generator.Pretty

/-!
# flowtract-model — the display model of the requirement catalog, as JSON

Reads the compiled modules of a Lean project, builds the display model with the
definitions of the formal specification (`Flowtract.Catalog.display`, run as they are)
and writes it as JSON for the renderer. Decides nothing about how it is shown.

    flowtract-model --root <Module> [--root ...] [--index <Constant>=<group> ...]
                    --lib <dir of .olean> --src <dir of .lean> --out <file>
                    [--targets <Constant>] [--goals <Constant>]
                    [--baseline-lib <dir> --baseline-src <dir>] [--limit <n>]

Exit code: 0 written; 2 usage; 3 input (a module or the index cannot be read).
-/

open Lean
open Flowtract Flowtract.Catalog

namespace Generator

/-! ## JSON -/

def q (s : String) : String := (Json.str s).compress

def arr (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

def obj (kvs : List (String × String)) : String :=
  "{" ++ ",".intercalate (kvs.map fun (k, v) => q k ++ ":" ++ v) ++ "}"

def opt {α : Type} (f : α → String) : Option α → String
  | some a => f a
  | none => "null"

def bool (b : Bool) : String := if b then "true" else "false"

def strs (xs : List String) : String := arr (xs.map q)

def pairs (xs : List (String × String)) : String := arr (xs.map fun (a, b) => arr [q a, q b])

partial def lvlJ (acc : String) : Lvl → String
  | .zero => acc ++ "[\"z\"]"
  | .succ l => lvlJ (acc ++ "[\"s\",") l ++ "]"
  | .max a b => lvlJ (lvlJ (acc ++ "[\"m\",") a ++ ",") b ++ "]"
  | .imax a b => lvlJ (lvlJ (acc ++ "[\"i\",") a ++ ",") b ++ "]"
  | .param n => acc ++ "[\"p\"," ++ q n ++ "]"
  | .other t => acc ++ "[\"o\"," ++ q t ++ "]"

def lvlsJ (acc : String) (ls : List Lvl) : String := Id.run do
  let mut a := acc ++ "["
  let mut first := true
  for l in ls do
    if !first then a := a ++ ","
    first := false
    a := lvlJ a l
  return a ++ "]"

def bkJ : BinderKind → String
  | .default => "0" | .implicit => "1" | .strictImplicit => "2" | .instImplicit => "3"

def relJ : RelOp → String
  | .lt => "\"lt\"" | .le => "\"le\"" | .gt => "\"gt\"" | .ge => "\"ge\""

/-- A node as a JSON array: a tag, then its fields in the order of the constructor. -/
partial def nodeJ (acc : String) : Node → String
  | .var i n => acc ++ "[\"v\"," ++ toString i ++ "," ++ q n ++ "]"
  | .ref n ls => lvlsJ (acc ++ "[\"c\"," ++ q n ++ ",") ls ++ "]"
  | .lit (.nat n) => acc ++ "[\"n\",\"" ++ toString n ++ "\"]"
  | .lit (.str s) => acc ++ "[\"s\"," ++ q s ++ "]"
  | .sort l => lvlJ (acc ++ "[\"S\",") l ++ "]"
  | .app f a => nodeJ (nodeJ (acc ++ "[\"a\",") f ++ ",") a ++ "]"
  | .lam x k ty b =>
    nodeJ (nodeJ (acc ++ "[\"lam\"," ++ q x ++ "," ++ bkJ k ++ ",") ty ++ ",") b ++ "]"
  | .all x k p ty b =>
    nodeJ (nodeJ (acc ++ "[\"all\"," ++ q x ++ "," ++ bkJ k ++ "," ++ bool p ++ ",") ty ++ ",") b
      ++ "]"
  | .imp x k a b =>
    nodeJ (nodeJ (acc ++ "[\"imp\"," ++ q x ++ "," ++ bkJ k ++ ",") a ++ ",") b ++ "]"
  | .fn x k a b =>
    nodeJ (nodeJ (acc ++ "[\"fn\"," ++ q x ++ "," ++ bkJ k ++ ",") a ++ ",") b ++ "]"
  | .bind x ty v b nd =>
    nodeJ (nodeJ (nodeJ (acc ++ "[\"let\"," ++ q x ++ ",") ty ++ ",") v ++ ",") b ++ "," ++
      bool nd ++ "]"
  | .proj s i e => nodeJ (acc ++ "[\"proj\"," ++ q s ++ "," ++ toString i ++ ",") e ++ "]"
  | .mdata t e => nodeJ (acc ++ "[\"md\"," ++ q t ++ ",") e ++ "]"
  | .ex ls x k ty b =>
    nodeJ (nodeJ (lvlsJ (acc ++ "[\"ex\",") ls ++ "," ++ q x ++ "," ++ bkJ k ++ ",") ty ++ ",") b
      ++ "]"
  | .and a b => nodeJ (nodeJ (acc ++ "[\"and\",") a ++ ",") b ++ "]"
  | .or a b => nodeJ (nodeJ (acc ++ "[\"or\",") a ++ ",") b ++ "]"
  | .not a => nodeJ (acc ++ "[\"not\",") a ++ "]"
  | .iff a b => nodeJ (nodeJ (acc ++ "[\"iff\",") a ++ ",") b ++ "]"
  | .eq ls ty a b =>
    nodeJ (nodeJ (nodeJ (lvlsJ (acc ++ "[\"eq\",") ls ++ ",") ty ++ ",") a ++ ",") b ++ "]"
  | .ne ls ty a b =>
    nodeJ (nodeJ (nodeJ (lvlsJ (acc ++ "[\"ne\",") ls ++ ",") ty ++ ",") a ++ ",") b ++ "]"
  | .rel op ls ty i a b =>
    nodeJ (nodeJ (nodeJ (nodeJ (lvlsJ (acc ++ "[\"rel\"," ++ relJ op ++ ",") ls ++ ",") ty ++ ",")
      i ++ ",") a ++ ",") b ++ "]"
  | .ite ls ty c i t e =>
    nodeJ (nodeJ (nodeJ (nodeJ (nodeJ (lvlsJ (acc ++ "[\"ite\",") ls ++ ",") ty ++ ",") c ++ ",")
      i ++ ",") t ++ ",") e ++ "]"
  | .verbatim t => acc ++ "[\"vb\"," ++ q t ++ "]"

/-- The complete form as one text: the tokens in order, separated by a space; a word of
the notation as it is, a text of the term in double quotes (escaped as in JSON), a
number in digits. The three kinds cannot be confused, and a quoted text ends at its
closing quote, so the tokens are recovered from the text. -/
def toksJ (ts : List Tok) : String := Id.run do
  let mut a := ""
  let mut first := true
  for t in ts do
    if !first then a := a ++ " "
    first := false
    match t with
    | .sym s => a := a ++ s
    | .str s => a := a ++ q s
    | .nat n => a := a ++ toString n
  return q a

def kindJ (k : DeclKind) : String := q (kindWord k)

def declJ (printedOf : Std.HashMap String String) (v : DeclView) : String :=
  let c := v.decl
  let e := c.entry
  obj [
    ("pp", printedOf[e.name]?.getD "null"),
    ("name", q e.name), ("kind", kindJ e.kind), ("digest", q c.digest), ("module", q c.module),
    ("lines", opt (fun (a, b) => arr [toString a, toString b]) c.lines),
    ("external", bool c.external), ("parent", opt q c.parent), ("axioms", strs c.axioms),
    ("source", opt q e.source), ("doc", opt q e.doc), ("attributes", pairs e.attributes),
    ("members", strs e.members),
    ("signature", nodeJ "" v.signature),
    ("leading", toString (telescope v.signature).1.length), ("body", opt (nodeJ "") v.body),
    ("typeForm", toksJ v.typeForm), ("valueForm", opt toksJ v.valueForm),
    ("params", arr (v.params.map bkJ)),
    ("references", arr (v.references.map fun (n, d) => arr [q n, bool d.isSome])),
    ("dependenciesAvailable", bool v.dependencies.isSome),
    ("usedBy", strs v.usedBy), ("generated", strs v.generated)]

def diagnosticJ : Diagnostic → String
  | .reported p => obj [("kind", q "reported"), ("what", q p.kind), ("subject", q p.subject),
      ("detail", q p.detail)]
  | .noSource d => obj [("kind", q "no-source"), ("subject", q d)]
  | .unresolved d n => obj [("kind", q "unresolved"), ("subject", q d), ("name", q n)]
  | .noDependencies d => obj [("kind", q "no-dependencies"), ("subject", q d)]
  | .missingStatement i n => obj [("kind", q "missing-statement"), ("subject", q i), ("name", q n)]
  | .noModule d => obj [("kind", q "no-module"), ("subject", q d)]

def itemJ (g : GeneralItem) : String :=
  obj [("id", q g.id), ("title", q g.title), ("group", q g.group),
    ("attributes", pairs g.attributes), ("statements", strs g.statements),
    ("category", q g.category), ("purpose", q g.purpose), ("subject", q g.subject),
    ("parts", arr (g.parts.map fun p =>
      obj [("title", q p.title), ("about", q p.about), ("statements", strs p.statements)])),
    ("notes", arr (g.notes.map fun n => arr [q n.1, strs n.2])), ("target", q g.target)]

def refJ (r : ItemRef) : String := arr [q r.target, q r.id]

def keyJ (g : GeneralItem) : String := arr [q g.group, q g.target, q g.id]

def goalJ (g : Purpose) : String :=
  obj [("id", q g.id), ("title", q g.title), ("about", q g.about), ("parent", q g.parent),
    ("requirements", arr (g.requirements.map refJ)), ("targets", strs g.targets)]

def targetJ (t : TargetInfo) : String :=
  obj [("name", q t.name), ("title", q t.title), ("about", q t.about)]

def problemJ : OutlineProblem → String
  | .duplicateItem g t i => obj [("kind", q "duplicate-item"), ("group", q g), ("target", q t), ("id", q i)]
  | .duplicateTarget n => obj [("kind", q "duplicate-target"), ("target", q n)]
  | .duplicateGoal i => obj [("kind", q "duplicate-goal"), ("goal", q i)]
  | .missingParent g p => obj [("kind", q "missing-parent"), ("goal", q g), ("parent", q p)]
  | .notRooted g => obj [("kind", q "not-rooted"), ("goal", q g)]
  | .missingRequirement g r => obj [("kind", q "missing-requirement"), ("goal", q g), ("ref", refJ r)]
  | .ambiguousRequirement g r => obj [("kind", q "ambiguous-requirement"), ("goal", q g), ("ref", refJ r)]
  | .unknownTarget g t => obj [("kind", q "unknown-target"), ("goal", q g), ("target", q t)]

def itemChangeJ : ItemChange → String
  | .title => q "title" | .category => q "category" | .texts => q "texts"
  | .attributes => q "attributes" | .notes => q "notes" | .guarantees => q "guarantees"
  | .statements => q "statements"

def declChangeJ : DeclChange → String
  | .kind => q "kind" | .body => q "body" | .signature => q "signature"
  | .variables => q "variables" | .premises => q "premises"
  | .conclusion => q "conclusion" | .arrangement => q "arrangement"
  | .members => q "members"

/-- A statement of a requirement. What is shown of it is the declaration with this
content identity, which is written once, with its module; here: the identity, the name
of that declaration, and the transitive dependencies in the order they were reached,
each by the name of the declaration that has that identity. -/
def statementJ (names : Std.HashMap String String) (s : StatementView) : String :=
  obj [("digest", q s.digest),
    ("name", opt q names[s.digest]?),
    ("available", bool s.logic.isSome),
    ("closure", opt (fun cl => strs (cl.map fun e => names[e.1]?.getD e.1)) s.closure)]

def impactless (d : Diff) : Bool :=
  d.targetsAdded.isEmpty && d.targetsRemoved.isEmpty && d.ambiguousTargets.isEmpty &&
    d.targets.isEmpty

/-! ## Paths of references

For a requirement that is itself unchanged while something below it differs: which
changed declarations it reaches, each with a path of references from one of its
statements. The search is a breadth-first search over the references of the extracted
declarations; a path is written only if `Catalog.isChain` accepts it. -/

structure Cause where
  name : String
  /-- "changed", "added" (in the new set), "removed" (reached in the old set). -/
  change : String
  path : List String

def refsOf (table : Std.HashMap String Decl) (n : String) : List String :=
  match table[n]? with
  | some c => if c.external then [] else c.entry.refs.eraseDups
  | none => []

/-- From the start names: every reached name with the name it was reached from. -/
partial def search (table : Std.HashMap String Decl) (start : List String) :
    Std.HashMap String (Option String) := Id.run do
  let mut seen : Std.HashMap String (Option String) := {}
  let mut queue : Array String := #[]
  for s in start do
    if !seen.contains s then
      seen := seen.insert s none
      queue := queue.push s
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    for r in refsOf table n do
      if !seen.contains r then
        seen := seen.insert r (some n)
        queue := queue.push r
  return seen

partial def pathTo (seen : Std.HashMap String (Option String)) (n : String) (acc : List String) :
    List String :=
  match seen[n]? with
  | some (some p) => pathTo seen p (n :: acc)
  | _ => n :: acc

def causesIn (table : Std.HashMap String Decl) (start : List String)
    (marks : List (String × String)) : List Cause :=
  let seen := search table start
  marks.filterMap fun (n, change) =>
    if seen.contains n then
      let path := pathTo seen n []
      if isChain (refsOf table) path then some ⟨n, change, path⟩ else some ⟨n, change, []⟩
    else none

def causeJ (c : Cause) : String :=
  obj [("name", q c.name), ("change", q c.change), ("path", strs c.path)]

structure Compared where
  old : Extraction
  /-- The concise notation of declarations of the old set. -/
  printed : Std.HashMap String String

def diffJ (x : Extraction) (cmp : Compared) (disp : Display) (d : Diff) : String :=
  let old := cmp.old
  let newT := nameTable x
  let oldT := nameTable old
  let nameOf (t : Extraction) : Std.HashMap String String :=
    t.decls.foldl (fun m c => m.insertIfNew c.digest c.entry.name) {}
  let newN := nameOf x
  let oldN := nameOf old
  let dc := disp.declChanges.getD ⟨[], [], []⟩
  -- of the project only: a declaration of a library is not a cause that is looked at
  let own (t : Std.HashMap String Decl) (n : String) : Bool := (t[n]?).any (!·.external)
  let marksNew := (dc.changed.filter (own newT)).map (·, "changed") ++
    (dc.added.filter (own newT)).map (·, "added")
  let marksOld := (dc.removed.filter (own oldT)).map (·, "removed")
  let stmts (names : Std.HashMap String String) (g : GeneralItem) : List String :=
    g.statements.map fun s => names[s]?.getD s
  let withNames (names : Std.HashMap String String) (g : GeneralItem) : String :=
    obj [("item", itemJ g), ("names", strs (stmts names g))]
  let delta := disp.itemDelta.getD ⟨[], [], []⟩
  let links := x.index.filterMap fun i =>
    let g := generalOf x.find i
    match (old.index.map (generalOf old.find)).filter (·.key == g.key) with
    | [o] =>
      let a := goalsOf old.goals o
      let b := goalsOf x.goals g
      if a == b then none else some (obj [("key", keyJ g), ("old", strs a), ("new", strs b)])
    | _ => none
  obj [("added", arr (delta.added.map (withNames newN))),
    ("removed", arr (delta.removed.map (withNames oldN))),
    ("changed", arr (delta.changed.map fun (o, n, ks) =>
      obj [("old", withNames oldN o), ("new", withNames newN n), ("kinds", arr (ks.map itemChangeJ))])),
    ("affected", arr (d.generalAffected.map fun g =>
      obj [("key", keyJ g), ("causes", arr ((causesIn newT (stmts newN g) marksNew ++
        causesIn oldT (stmts oldN g) marksOld).map causeJ))])),
    ("unconfirmed", arr (d.generalUnconfirmed.map keyJ)),
    ("goalsAdded", arr (d.goals.added.map goalJ)), ("goalsRemoved", arr (d.goals.removed.map goalJ)),
    ("targetsAdded", arr (d.targetInfos.added.map targetJ)),
    ("targetsRemoved", arr (d.targetInfos.removed.map targetJ)),
    ("links", arr links),
    ("oldGoals", arr (old.goals.map goalJ)),
    ("oldDecls", arr (old.decls.filterMap fun c =>
      if cmp.printed.contains c.entry.name || dc.removed.contains c.entry.name then
        some (obj [("name", q c.entry.name), ("kind", kindJ c.entry.kind), ("module", q c.module),
          ("lines", opt (fun (a, b) => arr [toString a, toString b]) c.lines),
          ("source", opt q c.entry.source), ("doc", opt q c.entry.doc),
          ("pp", cmp.printed[c.entry.name]?.getD "null")])
      else none))]

def displayJ (h : IO.FS.Handle) (x : Extraction) (d : Display) (cmp : Option Compared)
    (printedOf : Std.HashMap String String) (header : List (String × String)) : IO Unit := do
  -- content identity → name of the first declaration that has it (as `Extraction.byDigest`)
  let names : Std.HashMap String String :=
    x.decls.foldl (fun m c => m.insertIfNew c.digest c.entry.name) {}
  h.putStr ("{\"format\":\"flowtract-display-2\"," ++ ",".intercalate
    (header.map fun (k, v) => q k ++ ":" ++ v) ++ ",\"modules\":[")
  let mut first := true
  for m in d.modules do
    if !first then h.putStr ","
    first := false
    h.putStr ("{\"name\":" ++ q m.module.name ++ ",\"file\":" ++ opt q m.module.file ++
      ",\"docs\":" ++ strs m.module.docs ++ ",\"imports\":" ++ strs m.module.imports ++
      ",\"decls\":[")
    let mut f := true
    for v in m.decls do
      if !f then h.putStr ","
      f := false
      h.putStr (declJ printedOf v)
    h.putStr "]}"
  h.putStr "],\"unplaced\":["
  first := true
  for v in d.unplaced do
    if !first then h.putStr ","
    first := false
    h.putStr (declJ printedOf v)
  h.putStr "],\"requirements\":["
  first := true
  for g in d.catalog.general do
    if !first then h.putStr ","
    first := false
    h.putStr (obj [("item", itemJ g.item), ("statements", arr (g.statements.map (statementJ names)))])
  let project := projectOf x []
  h.putStr ("],\"duplicateTargets\":" ++ strs d.catalog.duplicateTargets)
  h.putStr (",\"targets\":" ++ arr (project.targetNames.map fun n =>
    match x.targets.find? (·.name == n) with
    | some t => obj [("name", q n), ("title", q t.title), ("about", q t.about), ("described", "true")]
    | none => obj [("name", q n), ("title", q ""), ("about", q ""), ("described", "false")]))
  h.putStr (",\"goals\":" ++ arr (x.goals.map goalJ))
  -- the listed requirements each goal refers to (`ItemRef.names`)
  h.putStr (",\"goalItems\":" ++ arr (x.goals.map fun g =>
    arr [q g.id, arr ((project.general.filter fun i => g.requirements.any (·.names i)).map keyJ)]))
  h.putStr (",\"outline\":" ++ arr (d.outline.map problemJ))
  h.putStr (",\"unlinked\":" ++ arr (d.unlinked.map keyJ))
  h.putStr (",\"bareGoals\":" ++ strs (d.bareGoals.map (·.id)))
  h.putStr (",\"diff\":" ++ (match cmp, d.catalog.diff with
    | some c, some df => diffJ x c d df
    | _, _ => "null"))
  h.putStr (",\"declChanges\":" ++ opt (fun (c : DeclChanges) =>
    obj [("added", strs c.added), ("removed", strs c.removed), ("changed", strs c.changed)])
    d.declChanges)
  h.putStr (",\"declKinds\":" ++ arr (d.declKinds.map fun (n, ks) =>
    arr [q n, arr (ks.map declChangeJ)]))
  h.putStr (",\"textChanges\":" ++ arr (d.textChanges.map fun t =>
    obj [("name", q t.name), ("source", bool t.source), ("doc", bool t.doc),
      ("spaceOnly", bool t.spaceOnly)]))
  h.putStr (",\"diagnostics\":" ++ arr (d.diagnostics.map diagnosticJ) ++ "}\n")

/-! ## Command line -/

structure Args where
  roots : List Name := []
  indexes : List (Name × String) := []
  targets : Option Name := none
  goals : Option Name := none
  lib : Option String := none
  src : Option String := none
  out : Option String := none
  baselineLib : Option String := none
  baselineSrc : Option String := none
  limit : Nat := 1000000

def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--root" :: v :: r, a => parseArgs r { a with roots := a.roots ++ [v.toName] }
  | "--index" :: v :: r, a =>
    match v.splitOn "=" with
    | [c, g] => parseArgs r { a with indexes := a.indexes ++ [(c.toName, g)] }
    | _ => .error s!"--index expects <Constant>=<group>: {v}"
  | "--targets" :: v :: r, a => parseArgs r { a with targets := some v.toName }
  | "--goals" :: v :: r, a => parseArgs r { a with goals := some v.toName }
  | "--lib" :: v :: r, a => parseArgs r { a with lib := some v }
  | "--src" :: v :: r, a => parseArgs r { a with src := some v }
  | "--out" :: v :: r, a => parseArgs r { a with out := some v }
  | "--baseline-lib" :: v :: r, a => parseArgs r { a with baselineLib := some v }
  | "--baseline-src" :: v :: r, a => parseArgs r { a with baselineSrc := some v }
  | "--limit" :: v :: r, a =>
    match v.toNat? with
    | some n => parseArgs r { a with limit := n }
    | none => .error s!"--limit expects a number: {v}"
  | x :: _, _ => .error s!"unknown or incomplete option: {x}"

def load (lib : String) (roots : List Name) : IO Environment := do
  let sysroot ← findSysroot
  initSearchPath sysroot [lib]
  -- Extension states are not loaded: that would run initializers of the project.
  importModules (roots.toArray.map fun r => { module := r }) {}

def runExtract (env : Environment) (req : Request) :
    IO (Except String Extraction × Std.HashMap String Name) := do
  let act : MetaM (Except String Extraction × St) := (extract env req).run {}
  let (r, _) ← act.run'.toIO { fileName := "<catalog>", fileMap := default, maxHeartbeats := 0 }
    { env }
  return (r.1, r.2.names)

/-- The declarations a person wrote, by the text of their name. -/
def written (x : Extraction) (names : Std.HashMap String Name) (only : String → Bool) :
    List (String × Name) :=
  x.decls.filterMap fun c =>
    if !c.external && c.parent.isNone && only c.entry.name then
      names[c.entry.name]?.map (c.entry.name, ·)
    else none

unsafe def main (argv : List String) : IO UInt32 := do
  let a ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e => IO.eprintln e; return 2
  let (some lib, some src, some out) := (a.lib, a.src, a.out)
    | IO.eprintln "--lib, --src and --out are required"; return 2
  if a.roots.isEmpty then IO.eprintln "at least one --root is required"; return 2
  if a.baselineLib.isSome != a.baselineSrc.isSome then
    IO.eprintln "--baseline-lib and --baseline-src are given together"; return 2
  let t0 ← IO.monoMsNow
  let baseline ← match a.baselineLib, a.baselineSrc with
    | some bl, some bs => do
      let env ← try load bl a.roots catch e => IO.eprintln s!"baseline: {e}"; return 3
      -- a constant the older set does not have yet is no targets and no goals
      let has := fun (c : Option Name) => c.filter env.contains
      match ← runExtract env { roots := a.roots, indexes := a.indexes, targets := has a.targets,
                               goals := has a.goals, srcRoot := bs, libRoot := bl } with
      | (.ok x, names) => pure (some (env, x, names))
      | (.error e, _) => IO.eprintln s!"baseline: {e}"; return 3
    | _, _ => pure none
  let env ← try load lib a.roots catch e => IO.eprintln s!"{e}"; return 3
  let t1 ← IO.monoMsNow
  let (x, names) ← match ← runExtract env { roots := a.roots, indexes := a.indexes,
                                             targets := a.targets, goals := a.goals,
                                             srcRoot := src, libRoot := lib } with
    | (.ok x, names) => pure (x, names)
    | (.error e, _) => IO.eprintln e; return 3
  let t2 ← IO.monoMsNow
  let d := display a.limit x (baseline.map (·.2.1))
  let n := d.modules.foldl (fun acc m => acc + m.decls.length) d.unplaced.length
  let t3 ← IO.monoMsNow
  if !d.catalog.pages.isEmpty || !(d.catalog.diff.all impactless) then
    IO.eprintln "requirement artifacts of final tables are not written by this version"; return 3
  -- the concise notation, by Lean's pretty printer with the tables of the distribution
  let core ← try coreEnvironment catch e => IO.eprintln s!"Lean distribution: {e}"; return 3
  let printedOf ← printAll (graft core env) (written x names fun _ => true)
  let cmp ← match baseline with
    | some (benv, bx, bnames) => do
      let dc := d.declChanges.getD ⟨[], [], []⟩
      let want : Std.HashSet String := Std.HashSet.ofList
        (dc.changed ++ dc.removed ++ d.textChanges.map (·.name))
      let p ← printAll (graft core benv) (written bx bnames want.contains)
      -- also declarations the old set has that changed in wording or content, without notation
      let p := want.fold (fun m k => if m.contains k then m else m.insert k "null") p
      pure (some ({ old := bx, printed := p } : Compared))
    | none => pure none
  let t4 ← IO.monoMsNow
  IO.FS.withFile out .write fun h =>
    displayJ h x d cmp printedOf [("lean", q Lean.versionString), ("roots", strs (a.roots.map (·.toString))),
      ("limit", toString a.limit), ("compared", bool baseline.isSome)]
  let t5 ← IO.monoMsNow
  IO.eprintln s!"declarations {n}, requirements {d.catalog.general.length}, diagnostics {d.diagnostics.length}"
  IO.eprintln s!"time ms: load {t1 - t0}, extract {t2 - t1}, model {t3 - t2}, notation {t4 - t3}, write {t5 - t4}"
  return 0

end Generator

unsafe def main (argv : List String) : IO UInt32 := Generator.main argv
