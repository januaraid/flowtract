import Generator.Read

/-!
# flowtract-model — the display model of the requirement catalog, as JSON

Reads the compiled modules of a Lean project, builds the display model with the
definitions of the formal specification (`Flowtract.Catalog.display`, run as they are)
and writes it as JSON for the renderer. Decides nothing about how it is shown.

    flowtract-model --root <Module> [--root ...] [--index <Constant>=<group> ...]
                    --lib <dir of .olean> --src <dir of .lean> --out <file>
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

def declJ (v : DeclView) : String :=
  let c := v.decl
  let e := c.entry
  obj [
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
    ("notes", arr (g.notes.map fun n => arr [q n.1, strs n.2]))]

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

def diffJ (d : Diff) : String :=
  obj [("added", arr (d.general.added.map itemJ)), ("removed", arr (d.general.removed.map itemJ)),
    ("affected", strs (d.generalAffected.map (·.id))),
    ("unconfirmed", strs (d.generalUnconfirmed.map (·.id)))]

def displayJ (h : IO.FS.Handle) (x : Extraction) (d : Display) (header : List (String × String)) :
    IO Unit := do
  -- content identity → name of the first declaration that has it (as `Extraction.byDigest`)
  let names : Std.HashMap String String :=
    x.decls.foldl (fun m c => m.insertIfNew c.digest c.entry.name) {}
  h.putStr ("{\"format\":\"flowtract-display-1\"," ++ ",".intercalate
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
      h.putStr (declJ v)
    h.putStr "]}"
  h.putStr "],\"unplaced\":["
  first := true
  for v in d.unplaced do
    if !first then h.putStr ","
    first := false
    h.putStr (declJ v)
  h.putStr "],\"requirements\":["
  first := true
  for g in d.catalog.general do
    if !first then h.putStr ","
    first := false
    h.putStr (obj [("item", itemJ g.item), ("statements", arr (g.statements.map (statementJ names)))])
  h.putStr ("],\"duplicateTargets\":" ++ strs d.catalog.duplicateTargets)
  h.putStr (",\"diff\":" ++ opt diffJ d.catalog.diff)
  h.putStr (",\"declChanges\":" ++ opt (fun (c : DeclChanges) =>
    obj [("added", strs c.added), ("removed", strs c.removed), ("changed", strs c.changed)])
    d.declChanges)
  h.putStr (",\"textChanges\":" ++ arr (d.textChanges.map fun t =>
    obj [("name", q t.name), ("source", bool t.source), ("doc", bool t.doc)]))
  h.putStr (",\"diagnostics\":" ++ arr (d.diagnostics.map diagnosticJ) ++ "}\n")

/-! ## Command line -/

structure Args where
  roots : List Name := []
  indexes : List (Name × String) := []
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

def runExtract (env : Environment) (req : Request) : IO (Except String Extraction) := do
  let act : ConvM (Except String Extraction) := extract env req
  let core := (act.run' {}).run'
  let (r, _) ← core.toIO { fileName := "<catalog>", fileMap := default, maxHeartbeats := 0 }
    { env }
  return r

def main (argv : List String) : IO UInt32 := do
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
      match ← runExtract env { roots := a.roots, indexes := a.indexes, srcRoot := bs, libRoot := bl } with
      | .ok x => pure (some x)
      | .error e => IO.eprintln s!"baseline: {e}"; return 3
    | _, _ => pure none
  let env ← try load lib a.roots catch e => IO.eprintln s!"{e}"; return 3
  let t1 ← IO.monoMsNow
  let x ← match ← runExtract env { roots := a.roots, indexes := a.indexes, srcRoot := src, libRoot := lib } with
    | .ok x => pure x
    | .error e => IO.eprintln e; return 3
  let t2 ← IO.monoMsNow
  let d := display a.limit x baseline
  let n := d.modules.foldl (fun acc m => acc + m.decls.length) d.unplaced.length
  let t3 ← IO.monoMsNow
  if !d.catalog.pages.isEmpty || !(d.catalog.diff.all impactless) then
    IO.eprintln "requirement artifacts of final tables are not written by this version"; return 3
  IO.FS.withFile out .write fun h =>
    displayJ h x d [("lean", q Lean.versionString), ("roots", strs (a.roots.map (·.toString))),
      ("limit", toString a.limit), ("compared", bool baseline.isSome)]
  let t4 ← IO.monoMsNow
  IO.eprintln s!"declarations {n}, requirements {d.catalog.general.length}, diagnostics {d.diagnostics.length}"
  IO.eprintln s!"time ms: load {t1 - t0}, extract {t2 - t1}, model {t3 - t2}, write {t4 - t3}"
  return 0

end Generator

def main (argv : List String) : IO UInt32 := Generator.main argv
