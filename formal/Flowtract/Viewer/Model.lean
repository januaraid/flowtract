import Flowtract.Viewer.Dom
import Flowtract.Viewer.Bytes
import Flowtract.Verify.Named
import Std.Data.HashMap

/-!
# Flowtract.Viewer.Model — what the viewer knows: the catalogs it read, and the state of the screen

The page is a function of these (`Flowtract.Viewer.page`). Nothing here judges: states, counts, differences and readings
arrive as data that the generator computed.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)
open Std (HashMap)

/-! ## Reading the data -/

namespace J

def get (j : Json) (k : String) : Json := (j.get? k).getD .null
def list : Json → List Json
  | .arr xs => xs
  | _ => []
def l (j : Json) (k : String) : List Json := list (get j k)
/-- A value as the text a reader sees. -/
def text : Json → String
  | .str s => s
  | .num s => s
  | .bool b => if b then "true" else "false"
  | .null => ""
  | j => j.render
def s (j : Json) (k : String) : String := text (get j k)
def nat (j : Json) : Nat := (text j).toNat?.getD 0
def n (j : Json) (k : String) : Nat := nat (get j k)
def at' (j : Json) (i : Nat) : Json := (list j).getD i .null
def ats (j : Json) (i : Nat) : String := text (at' j i)
def strs (j : Json) : List String := (list j).map text
/-- Whether there is something: not absent, not `false`, not an empty text, not 0. -/
def some? : Json → Bool
  | .null => false
  | .bool b => b
  | .str s => s != ""
  | .num s => s != "0"
  | _ => true
def has (j : Json) (k : String) : Bool := some? (get j k)
def null? (j : Json) (k : String) : Bool := (get j k).isNull

end J

/-! ## A reading -/

/-- A node of the structure of a reading: the node above it, its kind, the place in the proposition, what it refers to. -/
structure RNode where
  up : Option Nat
  kind : String
  place : String
  ref : Json
  deriving Inhabited

structure Reading where
  /-- The lines: the head, and the segments with the node each belongs to. -/
  lines : Array (String × List (String × Nat))
  nodes : Array RNode
  names : Array Json
  columns : Array Json
  /-- Whether there is a reading at all; without one `raw` has the reason. -/
  read : Bool
  raw : Json
  deriving Inhabited

def Reading.of (j : Json) : Reading :=
  { lines := ((J.l j "lines").map fun ln => (J.ats ln 0, (J.list ln).drop 1 |>.map fun s => (J.ats s 0, J.nat (J.at' s 1)))).toArray
    nodes := ((J.l j "nodes").map fun x =>
      { up := (J.ats x 0).toNat?, kind := J.ats x 1, place := J.ats x 2, ref := J.at' x 3 }).toArray
    names := (J.l j "names").toArray
    columns := (J.l j "columns").toArray
    read := J.has j "lines"
    raw := j }

/-! ## A project -/

/-- A requirement of the catalog with its place in it. -/
structure Req where
  n : Nat
  item : Json
  statements : List Json
  deriving Inhabited

def sep : String := "\x00"

/-- A requirement is named by its group, its verification target and its identifier. -/
def keyOf (item : Json) : String := J.s item "group" ++ sep ++ J.s item "target" ++ sep ++ J.s item "id"
/-- A state of a saved result names a requirement by its target and its identifier. -/
def stKey (item : Json) : String := J.s item "target" ++ sep ++ J.s item "id"
def joined (k : Json) : String := sep.intercalate (J.strs k)

abbrev Table := HashMap String Json

/-- A list of pairs as a table; of two entries with one name the last counts, or the first. -/
def table (xs : List Json) (key : Json → String) (val : Json → Json) : Table :=
  xs.foldl (init := ∅) fun m x => m.insert (key x) (val x)
def tableFirst (xs : List Json) (key : Json → String) (val : Json → Json) : Table :=
  xs.foldl (init := ∅) fun m x => m.insertIfNew (key x) (val x)

/-- The difference from the catalog the caller named. -/
structure Delta where
  raw : Json
  df : Json
  /-- The kind of the difference of every requirement that has one. -/
  mark : HashMap String String
  impact : Table
  review : Table
  change : Table
  oldDecl : Table
  declKinds : Table
  declMark : HashMap String String
  textChange : Table
  sameSource : HashMap String Unit
  text : Table
  /-- The readings of the baseline: of what changed, and of propositions whose words alone read differently. -/
  oldReading : Table
  /-- The sides whose readings could not be made at all, so that no reading was compared. -/
  unmade : List String
  /-- What each of the unchanged propositions that read differently rests on and differs or could not be compared (`ReadingBasis.json`). -/
  basis : Table
  /-- The unchanged propositions of which one side only has a reading. -/
  oneSided : HashMap String String

def groupMark : String → String
  | "guarantee" => "changed" | "target" => "changed" | "unconfirmed" => "unconfirmed" | "affected" => "affected"
  | "text" => "text" | g => g

def Delta.of (d : Json) : Delta :=
  let df := J.get d "diff"
  let dc := J.get d "declChanges"
  let marks (m : HashMap String String) (k : String) (v : String) := (J.strs (J.get dc k)).foldl (fun m n => m.insert n v) m
  { raw := d, df
    mark := (J.l df "review").foldl (fun m x => m.insert (joined (J.get x "key")) (groupMark (J.s x "group")))
      ((J.l df "added").foldl (fun m x => m.insert (keyOf (J.get x "item")) "added") ∅)
    impact := table (J.l df "impacts") (fun x => joined (J.get x "key")) id
    review := table (J.l df "review") (fun x => joined (J.get x "key")) id
    change := table (J.l df "changed") (fun x => keyOf (J.get (J.get x "new") "item")) id
    oldDecl := table (J.l df "oldDecls") (J.s · "name") id
    declKinds := table (J.l d "declKinds") (J.ats · 0) (J.at' · 1)
    declMark := marks (marks (marks ∅ "added" "added") "changed" "changed") "removed" "removed"
    textChange := table (J.l d "textChanges") (J.s · "name") id
    sameSource := (J.strs (J.get df "sameSource")).foldl (fun m n => m.insert n ()) ∅
    text := (J.get d "text").fields.foldl (fun m x => m.insert x.1 x.2) ∅
    oldReading := (J.get df "oldReadings").fields.foldl (fun m x => m.insert x.1 x.2) ∅
    unmade := J.strs (J.get df "readingsUnmade")
    basis := (J.get df "readingsUnder").fields.foldl (fun m x => m.insert x.1 x.2) ∅
    oneSided := (J.get df "readingsOneSided").fields.foldl (fun m x => m.insert x.1 (J.text x.2)) ∅ }

/-- What the reading of an unchanged proposition rests on and differs or could not be compared; `none`: the data do not say. -/
def Delta.under (D : Delta) (name : String) : Option (List Json) := match D.basis[name]? with | some (.arr us) => some us | _ => none

/-- Whether a different reading of an unchanged proposition differs in its words only: the data say that nothing it rests on differs. What
they do not say never counts as that. -/
def onlyWords : Option (List Json) → Bool | some [] => true | _ => false

/-- Whether a proposition is the same and reads differently. -/
def Delta.rereads (D : Delta) (name : String) : Bool := D.declMark[name]? != some "changed" && D.oldReading.contains name

/-- Whether of such a proposition only the words of the reading differ. -/
def Delta.reworded (D : Delta) (name : String) : Bool := D.rereads name && onlyWords (D.under name)

/-- Whether something else it rests on differs too, or may. -/
def Delta.reread (D : Delta) (name : String) : Bool := D.rereads name && !onlyWords (D.under name)

/-- Whether a proposition is the same and a difference of its readings cannot be called one of words: something under it differs, or
only one side has a reading. -/
def Delta.unsettled (D : Delta) (name : String) : Bool := D.reread name || D.oneSided.contains name

/-- Whether a declaration is the same and only what is written of it for people differs: its title or description, or the words of
its reading. -/
def Delta.texts (D : Delta) (name : String) : Bool := D.textChange.contains name && !D.declMark.contains name || D.reworded name

/-- The vocabulary of the readings of a project. -/
structure Vocabulary where
  raw : Json
  phrases : Array Json
  say : Table
  labels : Table
  byHead : HashMap String (List Nat)

def Vocabulary.of (j : Json) : Vocabulary :=
  let ps := J.l j "phrases"
  { raw := j, phrases := ps.toArray
    say := table (J.l j "words") (J.ats · 0) id
    labels := table (J.l j "labels") (J.ats · 0) (J.at' · 1)
    byHead := ps.zipIdx.foldr (fun (x, i) m => m.insert (J.ats x 4) (i :: m.getD (J.ats x 4) [])) ∅ }

structure Project where
  id : String
  /-- The catalog without its list of names. -/
  cat : Json
  reqs : Array Req
  byKey : HashMap String Nat
  goals : Table
  goalItems : Table
  sym : Table
  words : Table
  /-- States of saved results that are about the present object. -/
  reqStatus : Table
  /-- States of the others: records, never shown as present. -/
  recStatus : Table
  targetStatus : Table
  goalStatus : Table
  formalGoals : Table
  premises : Table
  premiseWhy : Table
  runs : HashMap String Reading
  schemas : Table
  vocabulary : Option Vocabulary
  results : List Json
  delta : Option Delta

/-- Whether a saved result is about the present object. -/
def corresponds (ts : Json) : Bool := J.s ts "correspondence" == Verify.Saved.Correspondence.corresponds.name

def Project.of (id : String) (cat : Json) (readings results diff : Option Json) : Project :=
  let reqs := (J.l cat "requirements").zipIdx.map fun (r, n) => { n, item := J.get r "item", statements := J.l r "statements" : Req }
  let targets := J.l (J.get cat "status") "targets"
  let states (ts : List Json) (f : Json → List Json) : Table :=
    ts.foldl (init := ∅) fun m t => (f t).foldl (init := m) fun m s => m.insert (joined (J.get s "key")) s
  { id, cat, reqs := reqs.toArray
    byKey := reqs.foldl (fun m r => m.insert (keyOf r.item) r.n) ∅
    goals := table (J.l cat "goals") (J.s · "id") id'
    goalItems := table (J.l cat "goalItems") (J.ats · 0) (J.at' · 1)
    sym := table (J.l cat "symbols") (J.s · "id") id'
    words := table (J.l cat "words") (J.ats · 0) (J.at' · 1)
    reqStatus := states (targets.filter corresponds) (J.l · "requirements")
    recStatus := states targets fun t => J.l (J.get t "recorded") "requirements"
    targetStatus := table targets (J.s · "target") id'
    goalStatus := table (J.l (J.get cat "status") "goals") (J.s · "id") id'
    formalGoals := table (J.l (J.get cat "conditionCounts") "goals") (J.ats · 0) (J.at' · 1)
    premises := table (J.l cat "premises") (J.ats · 0) (J.at' · 1)
    premiseWhy := table ((J.l cat "premises").filter fun x => J.some? (J.at' x 2)) (J.ats · 0) (J.at' · 2)
    runs := (J.l cat "runs").foldl (fun m x => m.insert (J.ats x 0) (Reading.of (J.at' x 1))) ∅
    schemas := table (J.l cat "schemas") (J.ats · 0) (J.at' · 2)
    vocabulary := readings.bind fun r => if r.isNull then none else some (Vocabulary.of r)
    results := match results with | some (.arr xs) => xs | some .null => [] | some r => [r] | none => []
    delta := diff.map Delta.of }
where id' (x : Json) : Json := x

/-! ## What was fetched of a project -/

/-- Everything known of a project beside its catalog: declarations, readings and forms already taken out of their parts. -/
structure Known where
  names : Option Bytes.Index := none
  decls : HashMap String (Option Json) := ∅
  readings : HashMap String (Option Reading) := ∅
  forms : HashMap String (Option Json) := ∅
  /-- The declarations of a module, by its part. -/
  modules : HashMap String (List Json) := ∅
  /-- Parts that could not be expanded, with the reason. -/
  failed : HashMap String String := ∅

/-! ## The state of the screen -/

/-- What the reader looks at now (the pointer or the keyboard is on it). -/
inductive Look where
  /-- A place of the proposition in one group of displays; an alias stands for every place it names. -/
  | place (group p : String) (al : Option Nat)
  /-- Lines of one reading. -/
  | lines (walk : String) (ls : List Nat)
  deriving DecidableEq, Repr

/-- The state of the screen. -/
structure Ui where
  route : Route := .home
  /-- The width of the window. -/
  window : Nat := 1280
  /-- The width the reader chose for the navigation. -/
  side : Nat := 280
  /-- The reader is moving the edge: where it was taken, the width then, and whether it moved. -/
  drag : Option (Int × Nat × Bool) := none
  drawer : Bool := false
  /-- The navigation is folded away on a wide screen. -/
  folded : Bool := false
  /-- The blocks the reader turned from their first display on this page. -/
  opens : List (String × Bool) := []
  /-- The blocks of the overview, by project; they last while the tab is open. -/
  keeps : List (String × List (String × Bool)) := []
  /-- The terms explained, the last one first, each with the project it belongs to. -/
  panel : List (String × Term) := []
  picks : List (String × Nat) := []
  sticks : List (String × String × Option Nat) := []
  walks : List (String × Nat) := []
  look : Option Look := none
  split : Bool := true
  /-- The change last gone to, by the difference it is in. -/
  changes : List (String × Nat) := []
  deriving DecidableEq

/-- What a page is made from. -/
structure Ctx where
  ui : Ui
  list : List Json
  P : Project
  known : Known

/-- A value, or the data it waits for. -/
abbrev Get := Except (List Need)

/-- The page while the data arrives: a place that waits. -/
def wait : Get (List Node) → List Node
  | .ok ns => ns
  | .error needs => [.wait needs]

namespace Ctx

def failedText (c : Ctx) (path : String) : Option String := c.known.failed[path]?

/-- The entry of a name in the catalog: its module, how it came to be, its kind. -/
def entry (c : Ctx) (name : String) : Get (Option Json) :=
  match c.known.names with
  | some x => .ok (x.find name)
  | none => .error [.names c.P.id]

def hasName (c : Ctx) (name : String) : Get Bool := (·.isSome) <$> c.entry name

/-- 0 written by the author, 1 generated by Lean, 2 of a library. -/
def origin (c : Ctx) (name : String) : Get (Option Nat) := (·.map fun e => J.nat (J.at' e 2)) <$> c.entry name

/-- A declaration; nothing if the catalog has none of that name. -/
def decl (c : Ctx) (name : String) : Get (Option Json) :=
  match c.known.decls[name]? with
  | some d => .ok d
  | none => .error [.decl c.P.id name]

def reading (c : Ctx) (name : String) : Get (Option Reading) :=
  match c.known.readings[name]? with
  | some r => .ok r
  | none => .error [.reading c.P.id name]

def forms (c : Ctx) (name : String) : Get (Option Json) :=
  match c.known.forms[name]? with
  | some r => .ok r
  | none => .error [.forms c.P.id name]

/-- The declarations a module writes. -/
def module (c : Ctx) (i : Nat) : Get (List Json) :=
  let path := s!"projects/{c.P.id}/decl/{i}.json"
  match c.known.modules[path]? with
  | some r => .ok r
  | none => .error [.part path]

def isOpen (c : Ctx) (key : String) (first : Bool := false) : Bool := (c.ui.opens.lookup key).getD first
def kept (c : Ctx) (key : String) (first : Bool := false) : Bool :=
  (((c.ui.keeps.lookup c.P.id).getD []).lookup key).getD first

end Ctx

/-! ## Making elements -/

abbrev H := List Node

def el (t : Tag) (kids : H) (cls : String := "") (as : List Attr := []) (on : On := {}) : Node :=
  .el t (if cls = "" then as else .cls cls false false :: as) on kids

/-- The heading of a section. It can take the keyboard when the table of contents leads to it, and is no stop of the tabulator key. -/
abbrev sect (kids : H) (cls : String := "") (as : List Attr := []) : Node := el .h2 kids cls (.tab false :: as)

/-- A text, where the kind of the list around it does not say that it is one. -/
def tn (s : String) : Node := .text s

def code (s : String) (cls : String := "") : Node := el .code [s] cls
def link (r : Route) (kids : H) (cls : String := "") (as : List Attr := []) : Node := el .a kids cls (.href r :: as)
def none' (s : String := "書かれていない") : Node := el .span [s] "none"
def meta' (kids : H) : Node := el .p kids "meta"
def button (acts : List Act) (kids : H) (cls : String := "") (as : List Attr := []) : Node :=
  el .button kids cls (.button :: as) { click := acts }
def warn (kids : H) : Node := el .p kids "warn"

/-- Elements with a sign between them. -/
def commas (xs : List H) (by' : String := "、") : H :=
  match xs with
  | [] => []
  | x :: xs => x ++ xs.flatMap fun y => (by' : Node) :: y

def when (b : Bool) (ns : H) : H := if b then ns else []

/-- The last part of a Lean name. -/
def short (n : String) : String := (n.splitOn ".").getLastD n

/-- A block that opens and closes. Its content is made when it is open; with `always` it is in the page while it is closed
too, so that a search of the browser finds it. -/
def block (key : String) (isOpen keep : Bool) (summary : H) (content : Unit → H) (cls : String := "")
    (as : List Attr := []) (always : Bool := false) : Node :=
  el .details (el .summary summary :: if isOpen || always then content () else []) cls (if isOpen then .opened :: as else as)
    { block := some (key, keep) }

/-- A block of a page under a name of its own; what the reader opened stays open on the way back. -/
def Ctx.fold (c : Ctx) (key : String) (title : H) (content : Unit → H) (cls : String := "") (first : Bool := false)
    (as : List Attr := []) : Node :=
  block key (c.isOpen key first) false title content (if cls = "" then "fold" else "fold " ++ cls) as

/-- A block of the overview. -/
def Ctx.kfold (c : Ctx) (key : String) (title : H) (content : Unit → H) (as : List Attr := []) : Node :=
  block ("f:" ++ key) (c.kept ("f:" ++ key)) true title content "fold sm" as

/-- A button that explains a term. -/
def termBtn (t : Term) (kids : H) (cls : String := "") : Node :=
  button [.term t] kids (if cls = "" then "tl" else "tl " ++ cls)

/-- Lean's text with the names the catalog explains as buttons. -/
def Ctx.leanSegs (c : Ctx) (segs : Json) : Get H :=
  (J.list segs).mapM fun
    | .str s => pure (.text s)
    | x => do
      let n := J.ats x 0
      if (← c.hasName n) then return termBtn (.decl n) [J.ats x 1] "code" else return .text (J.ats x 1)

/-- A text of the author: a name between back quotes is drawn as code. -/
def tx (t : String) : H :=
  if !t.contains '`' then (if t = "" then [] else [t]) else go (t.splitOn "`")
where
  go : List String → H
    | a :: b :: r :: rs => .text a :: (if b = "" then .text "``" else code b) :: go (r :: rs)
    | [a, b] => [.text (a ++ "`" ++ b)]
    | [a] => if a = "" then [] else [a]
    | [] => []

end Flowtract.Viewer
