import Flowtract.Viewer.Frame

/-!
# Flowtract.Viewer.Store — the parts of the page that were read, and what was taken out of them

The shell expands a part when it is asked for and hands over its bytes. What a page needs is taken out of them one value at a
time (`Need`); the list of names is made only when a page asks for a name.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)
open Std (HashMap)

structure Store where
  /-- The parts the page carries, by path. -/
  has : HashMap String Unit := ∅
  bytes : HashMap String ByteArray := ∅
  /-- Parts that could not be read, with the reason. -/
  failed : HashMap String String := ∅
  list : List Json := []
  projects : HashMap String Project := ∅
  known : HashMap String Known := ∅
  /-- The places of the entries of a part, by the name of each. -/
  places : HashMap String (HashMap String Nat) := ∅

namespace Store

def base (id : String) : String := "projects/" ++ id ++ "/"
def catalogOf (id : String) : String := base id ++ "catalog.json"

def unread (path : String) : String := "データの部品を展開できません（壊れている可能性があります）: " ++ path
def noPart (path : String) : String := "このページに無い部品: " ++ path

/-- What is asked of the parts: the value is there, it needs parts that are not read yet, or it cannot be had. -/
inductive Asked (α : Type) where
  | is (a : α)
  | load (paths : List String)
  | broken (why : String)

/-- The bytes of a part. -/
def part (s : Store) (path : String) : Asked ByteArray :=
  match s.bytes[path]? with
  | some b => .is b
  | none => match s.failed[path]? with
    | some why => .broken why
    | none => if s.has.contains path then .load [path] else .broken (noPart path)

/-- The catalog of a project up to its list of names, which is read apart. The command line writes that list, and the list
of parts, which the page does not use, as the last members (`scripts/check_catalog.py` checks it). -/
def catalog (b : ByteArray) : Json :=
  .obj ((Bytes.membersTo "index" b 0).map fun (k, i) => (k, Bytes.value b i))

/-- Whether a catalog has what every catalog has, in the form it has there. -/
def shaped (cat : Json) : Bool :=
  let list (k : String) : Bool := match J.get cat k with | .arr _ => true | _ => false
  (J.get cat "project").isObj && (J.get cat "conditionCounts").isObj && ["requirements", "goals", "goalItems"].all list

/-- A project, once its catalog, its vocabulary, its saved results and its difference are read. -/
def project (s : Store) (id : String) : Asked Project :=
  match s.projects[id]? with
  | some P => .is P
  | none =>
    let words := base id ++ "readings.json"
    let words? := s.has.contains words
    match s.part (catalogOf id) with
    | .broken why => .broken why
    | asked =>
    -- all at once, before anything is read: a catalog is large, and it is read one time
    let first := (catalogOf id :: [words, base id ++ "results.json", base id ++ "diff.json"]).filter fun p =>
      s.has.contains p && !s.bytes.contains p && !s.failed.contains p
    if !first.isEmpty then .load first else
    match asked with
    | .broken why => .broken why
    | .load ps => .load ps
    | .is b =>
      let cat := catalog b
      if !shaped cat then .broken (unread (catalogOf id)) else
      let results := J.s cat "savedResults"
      let paths := (if words? then [words] else []) ++ (if results != "" then [base id ++ results] else [])
        ++ (if J.has (J.get cat "project") "compared" then [base id ++ "diff.json"] else [])
      match paths.findSome? fun p => match s.part p with | .broken why => some why | _ => none with
      | some why => .broken why
      | none =>
        let left := paths.filter fun p => !s.bytes.contains p
        if !left.isEmpty then .load left else
        let read (p : String) : Option Json := s.bytes[p]?.map (Bytes.value · 0)
        .is (Project.of id cat (if words? then read words else none) (if results != "" then read (base id ++ results) else none)
          (if J.has (J.get cat "project") "compared" then read (base id ++ "diff.json") else none))

/-- The entries of a part by name: of an object its members; of a list, or of the list `generated`, the declarations. -/
def entries (b : ByteArray) (path : List String) : HashMap String Nat :=
  let at' := path.foldl (fun i k => i.bind fun i => Bytes.member b i k) (some 0)
  match at' with
  | none => ∅
  | some i =>
    if Bytes.at' b (Bytes.ws b i) == 123 then (Bytes.members b i).foldl (fun m x => m.insertIfNew x.1 x.2) ∅
    else (Bytes.elements b i).foldl (fun m i => match Bytes.member b i "name" with
      | some n => m.insertIfNew (J.text (Bytes.value b n)) i
      | none => m) ∅

/-- One entry of a part. -/
def entry (s : Store) (path : String) (inside : List String) (name : String) : Store × Asked (Option Json) :=
  match s.part path with
  | .broken why => (s, .broken why)
  | .load ps => (s, .load ps)
  | .is b =>
    let key := path ++ "#" ++ "/".intercalate inside
    let (s, m) := match s.places[key]? with
      | some m => (s, m)
      | none => let m := entries b inside; ({ s with places := s.places.insert key m }, m)
    (s, .is (m[name]?.map (Bytes.value b)))

def knownOf (s : Store) (id : String) : Known := s.known.getD id {}
def learn (s : Store) (id : String) (f : Known → Known) : Store := { s with known := s.known.insert id (f (s.knownOf id)) }

/-- What looking for a need led to. -/
inductive Found where
  | known
  | load (paths : List String)
  /-- The list of names is not made yet. -/
  | names
  | broken (why : String)

/-- Takes what a page needs out of the parts. -/
def resolve (s : Store) : Need → Store × Found
  | .part path =>
    match s.part path with
    | .is b => (match path.splitOn "/" with
      | _ :: id :: _ => s.learn id fun k => { k with modules := k.modules.insert path (J.list (Bytes.value b 0)) }
      | _ => s, .known)
    | .load ps => (s, .load ps)
    | .broken why => (s, .broken why)
  | .names id =>
    match s.part (catalogOf id) with
    | .is b => (s.learn id fun k => { k with names := some (Bytes.Index.make b ((Bytes.member b 0 "index").getD b.size)) }, .known)
    | .load ps => (s, .load ps)
    | .broken why => (s, .broken why)
  | .decl id name => take s id name (fun k v => { k with decls := k.decls.insert name v }) fun module origin =>
      some (if origin == 2 then ("external.json", []) else if origin == 1 then (s!"full/{module}.json", ["generated"]) else (s!"decl/{module}.json", []))
  | .reading id name => take s id name (fun k v => { k with readings := k.readings.insert name (v.map Reading.of) }) fun module origin =>
      if origin == 1 || !s.has.contains (base id ++ "readings.json") then none
      else some (if origin == 2 then "reading/external.json" else s!"reading/{module}.json", [])
  | .forms id name => take s id name (fun k v => { k with forms := k.forms.insert name v }) fun module origin =>
      if origin == 0 then some (s!"full/{module}.json", ["forms"]) else none
where
  take (s : Store) (id name : String) (put : Known → Option Json → Known) (place : String → Nat → Option (String × List String)) : Store × Found :=
    match (s.knownOf id).names with
    | none => (s, .names)
    | some x =>
      match (x.find name).bind fun e => place (J.ats e 1) (J.nat (J.at' e 2)) with
      | none => (s.learn id (put · none), .known)
      | some (path, inside) =>
        match s.entry (base id ++ path) inside name with
        | (s, .is v) => (s.learn id (put · v), .known)
        | (s, .load ps) => (s, .load ps)
        | (s, .broken why) => (s, .broken why)

/-- How many bytes of the parts of declarations are kept from page to page: 64 MiB. -/
def HELD : Nat := 64 * 1024 * 1024

/-- Whether a part is one of the declarations: it is read again when another entry of it is needed. -/
def ofDecls (id path : String) : Bool := ["full/", "decl/", "reading/"].any fun d => path.startsWith (base id ++ d)

/-- What is kept when another page is opened: of the project of that page what was read, and its parts, but those of the
declarations only while they are not more than `HELD`; nothing of the others but the list. What was taken out of a part
stays known, and a part that was let go is asked for again when something else in it is needed. -/
def leave (s : Store) (id : String) : Store :=
  let much := s.bytes.fold (fun n k b => if ofDecls id k then n + b.size else n) 0 > HELD
  if !much && s.projects.fold (fun b k _ => b && k == id) true then s else
  let mine (path : String) : Bool := path.startsWith (base id) && !(much && ofDecls id path)
  { s with bytes := s.bytes.filter fun k _ => mine k, projects := s.projects.filter fun k _ => k == id
           known := s.known.filter fun k _ => k == id
           places := s.places.filter fun k _ => mine k }

end Store

end Flowtract.Viewer
