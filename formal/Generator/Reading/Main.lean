import Generator.Reading.All

/-!
# flowtract-readings — the readings of compiled modules, as text

A development tool of this repository, not a product command: it prints the readings the
catalog generator makes, with the count of those that are full, partial and missing, and of the
definitions not read because their value is over the size the generator reads.

    flowtract-readings --lib <dir of .olean> [--path <dir>]... --root <Module>...
        [--only <name>]... [--all] [--trace] [--must-differ <file>]

`--only` prints the readings of the declarations named; `--all` prints every one. The file
of `--must-differ` has two names in each line: two propositions that mean different things.
The run ends with 1 if two of them have the same text.
-/

open Lean Meta

namespace Generator.Readings

structure Options where
  lib : String := ""
  paths : List String := []
  roots : List Name := []
  only : List String := []
  all : Bool := false
  /-- Name each declaration before it is read. -/
  trace : Bool := false
  differ : Option String := none

def options : List String → Options → Except String Options
  | [], o => .ok o
  | "--lib" :: v :: r, o => options r { o with lib := v }
  | "--path" :: v :: r, o => options r { o with paths := o.paths ++ [v] }
  | "--root" :: v :: r, o => options r { o with roots := o.roots ++ [v.toName] }
  | "--only" :: v :: r, o => options r { o with only := o.only ++ [v] }
  | "--all" :: r, o => options r { o with all := true }
  | "--trace" :: r, o => options r { o with trace := true }
  | "--must-differ" :: v :: r, o => options r { o with differ := some v }
  | x :: _, _ => .error s!"unknown or incomplete option: {x}"

/-- The theorems and definitions of the modules below the roots, without those Lean made. -/
def declarations (env : Environment) (roots : List Name) : List Name := Id.run do
  let mut out := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if !roots.any (·.isPrefixOf m) then continue
    for ci in data.constants do
      let n := ci.name
      let u := userName n
      if u.isInternalDetail || isMatcherName n || isRecCore env n || isAuxRecursor env n || isNoConfusion env n then continue
      if (declRangeExt.find? (level := .server) env n).isNone then continue
      if givesWords ci then continue
      match ci with
      | .thmInfo _ | .defnInfo _ | .inductInfo _ => out := out.push n
      | _ => pure ()
  return out.toList

def show_ (n : Name) (r : Reading) : String :=
  let names := r.binders.toList.map fun b =>
    s!"    {b.name} = {b.original} : {String.ofList b.type.tree.text}\n"
  let un := r.unread.toList.map fun (p, s, w) => s!"    not read at {showPos p}: {s} — {w}\n"
  let why := r.reasons.toList.map fun s => s!"    tried: {s}\n"
  let e := match r.extent with | .full => "full" | .part => "part" | .none => "none"
  s!"== {n} [{e}, level {r.level}, attempts {r.attempts}]\n{String.ofList r.text}\n" ++ String.join names ++ String.join un ++ String.join why

unsafe def readings (argv : List String) : IO UInt32 := do
  let o ← match options argv {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  let t0 ← IO.monoMsNow
  let sysroot ← findSysroot
  initSearchPath sysroot ((o.lib :: o.paths).map System.FilePath.mk)
  let env ← importModules (o.roots.toArray.map fun r => { module := r }) {}
  let core ← coreEnvironment
  let env := prepare core env
  let ds := declarations env (o.roots.map (·.getRoot))
  let t1 ← IO.monoMsNow
  let cat ← match ← catalogOf (← basics) env ds with
    | .ok c => pure c
    | .error e => IO.eprintln e; return 1
  let t2 ← IO.monoMsNow
  for p in cat.vocabulary.problems do IO.println s!"vocabulary: {p.declaration}: {p.message}"
  let mut full := 0
  let mut part := 0
  let mut none_ := 0
  let mut dfull := 0
  let mut dpart := 0
  let mut dnone := 0
  let mut notRead := 0
  let mut texts : Std.HashMap String String := {}
  let mut slow : Array (Nat × Name) := #[]
  for n in ds do
    let name := (userName n).toString
    if !o.only.isEmpty && !o.only.contains name then continue
    if o.trace then IO.eprintln name
    let a ← IO.monoMsNow
    if let some w := notReadWhy env n then
      notRead := notRead + 1
      if o.all || !o.only.isEmpty then IO.println s!"== {n} [not read]\n    {w}\n"
      continue
    let some r ← readDeclaration cat env n | continue
    let b ← IO.monoMsNow
    slow := slow.push (b - a, n)
    let thm := match env.find? n with | some (.thmInfo _) => true | _ => false
    match r.extent, thm with
    | .full, true => full := full + 1
    | .part, true => part := part + 1
    | .none, true => none_ := none_ + 1
    | .full, false => dfull := dfull + 1
    | .part, false => dpart := dpart + 1
    | .none, false => dnone := dnone + 1
    texts := texts.insert name (String.ofList r.text)
    if o.all || !o.only.isEmpty then IO.println (show_ n r)
  let t3 ← IO.monoMsNow
  IO.println s!"theorems: full {full}, part {part}, none {none_}; definitions: full {dfull}, part {dpart}, none {dnone}; not read (over the size read): {notRead}"
  IO.println s!"time ms: load {t1 - t0}, vocabulary {t2 - t1}, readings {t3 - t2}; entries {cat.vocabulary.entries.size}"
  for (ms, n) in (slow.qsort (·.1 > ·.1)).toList.take 5 do IO.println s!"  {ms} ms {n}"
  let mut bad := 0
  if let some f := o.differ then
    let mut pairs := 0
    for l in (← IO.FS.lines f) do
      match (l.splitOn " ").filter (· != "") with
      | [a, b] =>
        if a.startsWith "#" then continue
        match texts[a]?, texts[b]? with
        | some x, some y =>
          pairs := pairs + 1
          if x == y && x != "" then
            bad := bad + 1
            IO.println s!"same text: {a} {b}\n{x}"
        | _, _ => bad := bad + 1; IO.println s!"not found: {a} {b}"
      | _ => pure ()
    IO.println s!"pairs {pairs}, wrong {bad}"
  return if bad == 0 then 0 else 1

end Generator.Readings
