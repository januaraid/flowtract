import Flowtract.Viewer.Store
import Flowtract.Viewer.Light

/-!
# Flowtract.Viewer.Update — what every event of the browser does

`App` is the whole state; `update` answers one message with the new state and what the browser has to do beside changing the
page (`Cmd`). The shell sends every event with the way to its element and carries the commands out; it decides nothing.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)
open Std (HashMap HashSet)

/-- The way to an element: the place of a child in every step, from the element of the application. -/
abbrev Path := List Nat

/-- What the browser is asked for. -/
inductive Cmd where
  /-- The bytes of a part of the page, in a message of its own. -/
  | load (part : String)
  /-- A message when the browser has drawn. -/
  | again
  /-- The message `rest` in a moment, once for several of them. -/
  | later
  | scroll (y : Nat)
  | shift (dy : Int)
  /-- An element into view; `center`: in the middle of the window. -/
  | into (p : Path) (center : Bool)
  | focus (p : Path)
  /-- The element held gets the keyboard back. -/
  | refocus
  /-- An element that scrolls begins at its start. -/
  | top (p : Path)
  /-- The state of this page in its entry of the history; the browser adds the position. -/
  | remember (hash : String) (opens : List (String × Bool))
  /-- Kept by the browser for the tab, or for the next visit. -/
  | store (tab : Bool) (key value : String)
  /-- The pointer stays with the element pressed. -/
  | capture
  deriving DecidableEq, Repr

/-- Where the reader is to be when the page is there. -/
inductive Aim where
  | y (n : Nat)
  /-- An element by its `id`; `stay`: it gets the keyboard. -/
  | id (s : String) (stay : Bool)
  | row (key : String)
  | target (name : String)
  deriving DecidableEq, Repr

inductive Msg where
  | start (parts : List String) (hash : String) (state : Json) (window : Nat) (kept : List (String × String))
  | part (path : String) (bytes : ByteArray)
  /-- A part cannot be expanded, or it is not a JSON text. -/
  | fail (path : String)
  | again
  | click (p : Path)
  /-- The browser itself opened or closed a block (a search in the page does). -/
  | toggle (p : Path) (o : Bool)
  | key (p : Path) (k : String) (plain : Bool)
  | look (p : Path)
  | away
  | press (p : Path) (x : Int)
  | move (x : Int)
  | release
  | resize (window : Nat)
  /-- The page has rested a moment after it was moved or a block was turned. -/
  | rest
  /-- The reader moves the page. -/
  | hand
  | address (hash : String) (state : Json) (y : Nat)
  /-- Where the element held was and is, its height, and where the sheet of the panel begins if it lies over the page. -/
  | held (before top bottom : Int) (sheet : Option Int)
  /-- Where the text being read was and is, after the navigation was folded or opened. -/
  | moved (before top : Int)

structure App where
  ui : Ui := {}
  hash : String := ""
  store : Store := {}
  /-- The parts asked for that are not there yet. -/
  asked : Std.HashMap String Unit := ∅
  /-- The page without its marks, and what the browser holds. -/
  base : Node := .el .div [.id "app"] {} []
  shown : Node := .el .div [.id "app"] {} []
  aim : Option Aim := none
  /-- The purpose, goal or means an address names: the rows above it open when the project is there. -/
  reveal : Option String := none
  /-- The page has all its data: its position may be remembered. -/
  drawn : Bool := false
  /-- The page of a new address was not there yet. -/
  fresh : Bool := false
  /-- The explanation of a term is still to be shown from its beginning. -/
  told : Bool := true
  /-- The list of names may be made now: something is on the screen. -/
  names : Bool := false
  /-- The reading position of the overview of a project. -/
  ys : List (String × Nat) := []
  /-- The panel was closed by the last message. -/
  closing : Bool := false

instance : Inhabited App := ⟨{}⟩

/-- The answer to a message. -/
structure Answer where
  patch : Patch
  cmds : List Cmd := []
  /-- The browser does not do what it does by itself. -/
  prevent : Bool := false
  /-- The element whose place on the screen is to be kept, from now on. -/
  hold : Option Path := none
  /-- The shell measures the element held, before and after the change. -/
  measure : Bool := false
  /-- The text around the reading position in this element is measured before and after the change. -/
  reading : Option Path := none

/-! ## Finding an element -/

def Node.kids : Node → List Node
  | .el _ _ _ ks => ks
  | _ => []
def Node.on : Node → On
  | .el _ _ on _ => on
  | _ => {}
def Node.attrs : Node → List Attr
  | .el _ as _ _ => as
  | _ => []

def Node.at' (n : Node) : Path → Option Node
  | [] => some n
  | i :: p => n.kids[i]?.bind (·.at' p)

/-- An element on the way to another, with the way to itself. -/
structure Hit where
  node : Node
  path : Path

/-- The elements on a way, from its end outward. -/
def hits (n : Node) (p : Path) : List Hit := go n p [] []
where
  go (n : Node) : Path → Path → List Hit → List Hit
    | [], at', acc => ⟨n, at'.reverse⟩ :: acc
    | i :: p, at', acc =>
      let acc := ⟨n, at'.reverse⟩ :: acc
      match n.kids[i]? with
      | some k => go k p (i :: at') acc
      | none => acc

mutual
/-- The way to the first element with a property. -/
def Node.find (f : List Attr → Bool) (at' : Path) : Node → Option Path
  | .el _ as _ ks => if f as then some at'.reverse else Node.finds f at' 0 ks
  | _ => none
def Node.finds (f : List Attr → Bool) (at' : Path) (i : Nat) : List Node → Option Path
  | [] => none
  | k :: ks => match Node.find f (i :: at') k with
    | some p => some p
    | none => Node.finds f at' (i + 1) ks
end

mutual
/-- What the places of a page that wait ask for. -/
def Node.needs : Node → HashSet Need → HashSet Need
  | .el _ _ _ ks, acc => Node.needss ks acc
  | .wait ns, acc => ns.foldl (fun acc n => acc.insert n) acc
  | .text _, acc => acc
def Node.needss : List Node → HashSet Need → HashSet Need
  | [], acc => acc
  | k :: ks, acc => Node.needss ks (k.needs acc)
end

mutual
/-- Places whose data cannot be read say why. -/
def Node.fill (broken : List (Need × String)) : Node → Node
  | .el t as on ks => .el t as on (Node.fills broken ks)
  | .wait ns => match ns.findSome? (broken.lookup ·) with
    | some why => Viewer.el .span [tn why] "warn"
    | none => .wait ns
  | .text s => .text s
def Node.fills (broken : List (Need × String)) : List Node → List Node
  | [] => []
  | k :: ks => k.fill broken :: Node.fills broken ks
end

mutual
def Node.fillRun (broken : List (Need × String)) : Node → Node
  | .el t as on ks => .el t as on (Node.fillsRun broken ks [])
  | .wait ns => match ns.findSome? (broken.lookup ·) with
    | some why => Viewer.el .span [tn why] "warn"
    | none => .wait ns
  | .text s => .text s
def Node.fillsRun (broken : List (Need × String)) : List Node → List Node → List Node
  | [], acc => acc.reverse
  | k :: ks, acc => Node.fillsRun broken ks (k.fillRun broken :: acc)
end

mutual
theorem fillRun_eq (b : List (Need × String)) : ∀ k : Node, k.fillRun b = k.fill b
  | .text _ => by simp only [Node.fillRun, Node.fill]
  | .wait _ => by simp only [Node.fillRun, Node.fill]
  | .el _ _ _ ks => by simp [Node.fillRun, Node.fill, fillsRun_eq b ks]
theorem fillsRun_eq (b : List (Need × String)) : ∀ ks acc : List Node, Node.fillsRun b ks acc = acc.reverse ++ Node.fills b ks
  | [], _ => by simp [Node.fillsRun, Node.fills]
  | k :: ks, _ => by simp [Node.fillsRun, Node.fills, fillRun_eq b k, fillsRun_eq b ks]
end

/-- As it runs: no step of the stack per element beside another. -/
@[csimp] theorem fill_run : @Node.fill = @Node.fillRun := by funext b k; exact (fillRun_eq b k).symm

/-! ## The page of the state -/

def noProject : Project := Project.of "" .null none none none

/-- What the screen shows, the context of it, and the parts it lacks. -/
def App.view (a : App) : View × Ctx × List String :=
  let ctx (P : Project) : Ctx := { ui := a.ui, list := a.store.list, P, known := a.store.knownOf P.id }
  let list : List String := match a.store.part "projects.json" with | .load ps => ps | _ => []
  match a.ui.route with
  | .home => match a.store.part "projects.json" with
    | .broken why => (.broken why, ctx noProject, [])
    | _ => (if list.isEmpty then .list else .coming, ctx noProject, list)
  | .lost => (.nowhere, ctx noProject, list)
  | .project id pg => match a.store.project id with
    | .is P => (.page pg, ctx P, list)
    | .load ps => (.coming, ctx noProject, list ++ ps)
    | .broken why => (.broken ("プロジェクト " ++ id ++ " を読み込めない: " ++ why), ctx noProject, list)

def App.page (a : App) : Node := let (v, c, _) := a.view; c.screen v

/-- The rows above a purpose, goal or means, and its own. -/
def goalRows (P : Project) (id : String) : List (String × Bool) := (goalPath P id).map fun g => (goalKey (J.s g "id"), true)

/-- What the reader turned, with one more. -/
def turn (xs : List (String × Bool)) (more : List (String × Bool)) : List (String × Bool) :=
  more ++ xs.filter fun x => !more.any (·.1 == x.1)

def App.keep (a : App) (id : String) (more : List (String × Bool)) : App :=
  { a with ui.keeps := (id, turn ((a.ui.keeps.lookup id).getD []) more) :: a.ui.keeps.filter (·.1 != id) }

/-- A project read for the first time stays read; the rows its address names open. -/
def App.settleProject (a : App) : App :=
  match a.ui.route with
  | .project id _ => match a.store.project id with
    | .is P =>
      let a := if a.store.projects.contains id then a else { a with store.projects := a.store.projects.insert id P }
      match a.reveal with
      | some g => { a.keep id (goalRows P g) with reveal := none }
      | none => a
    | _ => a
  | _ => a

/-- What was found of the data a page asks for. -/
structure Found where
  store : Store
  /-- Something was read: the page has to be made again. -/
  more : Bool := false
  /-- The parts to load. -/
  load : List String := []
  /-- The list of names has to be made first. -/
  names : Bool := false
  broken : List (Need × String) := []

/-- Looks for one piece of data in the parts that are there; `now`: the list of names may be made. -/
def Found.add (now : Bool) (f : Found) (need : Need) : Found :=
  match need, now with
  | .names _, false => { f with names := true }
  | _, _ => match f.store.resolve need with
    | (s, .known) => { f with store := s, more := true }
    | (s, .load ps) => { f with store := s, load := f.load ++ ps }
    | (s, .names) => match need with
      | .decl id _ | .reading id _ | .forms id _ =>
        if now then { f with store := (s.resolve (.names id)).1, more := true } else { f with store := s, names := true }
      | _ => { f with store := s }
    | (s, .broken why) => { f with store := s, broken := (need, why) :: f.broken }

def App.seek (a : App) : Found := (a.page.needs ∅).fold (Found.add a.names) { store := a.store, load := a.view.2.2 }

/-- The page of the state; a place whose data cannot be had says why. -/
def App.make (a : App) (br : List (Need × String)) : App := { a with base := if br.isEmpty then a.page else a.page.fill br }

/-- Takes what the page asks for out of the parts that are there, until it asks for nothing or only for parts to come. The
result: the page, the parts to load, and whether the list of names has to be made first. -/
def App.settle : Nat → App → App × List String × Bool
  -- there may be more to take out: the rest after the browser has drawn
  | 0, a => (let a := a.settleProject; a.make a.seek.broken, [], true)
  | n + 1, a =>
    let a := a.settleProject
    let f := a.seek
    if f.more then App.settle n { a with store := f.store } else (a.make f.broken, f.load.eraseDups, f.names)

/-! ## What is due when the page is there -/

def hasId (s : String) (as : List Attr) : Bool := as.any fun | .id t => t == s | _ => false
def hasMark (m : Mark) (v : String) (as : List Attr) : Bool := as.any fun | .mark m' v' => m' == m && v' == v | _ => false

def Aim.cmds (n : Node) : Aim → List Cmd
  | .y n' => [.scroll n']
  | .id s stay => match n.find (hasId s) [] with
    | some p => .into p false :: if stay then [.focus p] else []
    | none => []
  | .row key => match n.find (hasMark .block key) [] with
    -- the row itself: an open branch can be taller than the window
    | some p => [.into (p ++ [0]) true]
    | none => []
  | .target name => match n.find (hasMark .target name) [] with
    | some p => [.into p false]
    | none => []

/-- The panel, its heading and its text in the element of the application (`Ctx.screen`). -/
def panelPath : Path := [1, 3]
def panelTitle : Path := [1, 3, 0, 1]
def panelText : Path := [1, 3, 1]
def mainPath : Path := [1, 2]
def menuPath : Path := [0, 0]
/-- The page of the address, beside its table of contents. -/
def contentPath : Path := [1, 2, 1]

def panelTold (n : Node) : Bool := match (n.at' panelText).map (·.kids) with
  | some (Node.wait _ :: _) => false
  | _ => true

def App.rememberCmd (a : App) : List Cmd := if a.drawn then [.remember a.hash a.ui.opens] else []

/-- The page after a change of the state: everything that is there is read, the rest asked for, the position found. -/
def App.refresh (a : App) : App × List Cmd :=
  let (a, load, names) := App.settle 64 a
  let ask := load.filter fun p => !a.asked.contains p
  let a := { a with asked := ask.foldl (fun m p => m.insert p ()) a.asked }
  let there := match a.view.1 with | .coming => false | _ => true
  let whole := there && load.isEmpty && !names
  let first := a.fresh && there
  let aims := if there then (a.aim.map (·.cmds a.base)).getD [] else []
  let main : List Cmd := match a.aim with | some (.id _ true) => [] | _ => if first then [.focus mainPath] else []
  let told := a.told || panelTold a.base
  let tell : List Cmd := if told && !a.told then [.focus panelTitle, .top panelPath] else []
  let drawn := a.drawn || whole
  let a' := { a with fresh := a.fresh && !there, told, drawn, aim := if whole then none else a.aim }
  (a', ask.map .load ++ (if names then [.again] else []) ++ main ++ aims ++ tell ++ if drawn && !a.drawn then [.later] else [])

/-! ## Operations -/

/-- What an operation knows of the element it was chosen on. -/
structure From where
  path : Path := []
  /-- Inside the explanation of a term. -/
  inPanel : Bool := false

def App.projectId (a : App) : String := match a.ui.route with | .project id _ => id | _ => ""

/-- The state of the overview of a project, for the tab. -/
def App.keepCmd (a : App) (id : String) : Cmd :=
  let xs := (a.ui.keeps.lookup id).getD []
  .store true ("flowtract.tree." ++ id) (Json.obj [("open", .arr ((xs.filter (·.2)).map (.str ·.1))), ("shut", .arr ((xs.filter (!·.2)).map (.str ·.1))),
    ("y", .num (toString ((a.ys.lookup id).getD 0)))]).render

/-- What the reader did inside an explanation ends with it. -/
def App.clearPanel (a : App) : App :=
  let mine (k : String) : Bool := k.startsWith "t/" || k == "t"
  { a with ui.opens := a.ui.opens.filter (!mine ·.1), ui.picks := a.ui.picks.filter (!mine ·.1), ui.walks := a.ui.walks.filter (!mine ·.1)
           ui.sticks := a.ui.sticks.filter (·.1 != "panel") }

def App.closePanel (a : App) : App := if a.ui.panel.isEmpty then a else { a.clearPanel with ui.panel := [], closing := true, told := true }

/-- The next change of a difference, or the one before; past the last comes the first. -/
def nextChange (count : Nat) (now : Option Nat) (forward : Bool) : Nat :=
  match now with
  | none => if forward then 0 else count - 1
  | some i => if forward then (i + 1) % count else (i + count - 1) % count

/-- The headings of the page of the address: the entries of its table of contents. -/
def App.headings (a : App) : List Heading := ((a.base.at' contentPath).map Viewer.headings).getD []

/-- What takes the keyboard for a heading: the heading, or the line that opens its block where it is the heading of one. -/
def App.holder (a : App) (p : Path) : Path :=
  match a.base.at' p.dropLast with | some (.el .summary ..) => p.dropLast | _ => p

def App.act (a : App) (f : From) : Act → App × List Cmd
  | .put keys o => ({ a with ui.opens := turn a.ui.opens (keys.map (·, o)) }, [])
  | .keep key o => let a := a.keep a.projectId [(key, o)]; (a, [a.keepCmd a.projectId])
  | .level l => match a.store.projects[a.projectId]? with
    | some P => let a := a.keep a.projectId (openTo P l); (a, [a.keepCmd a.projectId])
    | none => (a, [])
  | .jump keys anchor => ({ a with ui.opens := turn a.ui.opens (keys.map (·, true)), aim := some (.id anchor false) }, [])
  | .term t =>
    let stack := if f.inPanel then a.ui.panel else []
    ({ a.clearPanel with ui.panel := (a.projectId, t) :: stack, told := false }, [])
  | .back => (if a.ui.panel.length < 2 then a else { a.clearPanel with ui.panel := a.ui.panel.drop 1, told := false }, [])
  | .close => (a.closePanel, [])
  | .pick d v =>
    let rest := a.ui.picks.filter (·.1 != d)
    ({ a with ui.picks := if a.ui.picks.lookup d == some v then rest else (d, v) :: rest }, [])
  | .stick g p al =>
    let rest := a.ui.sticks.filter (·.1 != g)
    ({ a with ui.sticks := if (a.ui.sticks.lookup g).any (·.1 == p) then rest else (g, p, al) :: rest }, [])
  | .drawer => ({ a with ui.drawer := !a.ui.drawer }, [])
  | .shut => ({ a with ui.drawer := false }, [])
  | .fold => ({ a with ui.folded := !a.ui.folded }, [.store false "flowtract.side.folded" (if a.ui.folded then "0" else "1")])
  | .heading n => (a, match a.headings[n]? with
      | some h => [.into (contentPath ++ h.1) false, .focus (a.holder (contentPath ++ h.1))]
      | none => [])
  | .sides s => ({ a with ui.split := s }, [])
  | .change k count fwd =>
    let i := nextChange count (a.ui.changes.lookup k) fwd
    ({ a with ui.changes := (k, i) :: a.ui.changes.filter (·.1 != k) }, match a.base.find (hasId (changeId k i)) [] with
      | some p => [.into p true]
      | none => [])

/-- What choosing an element does: the operations it and the elements around it offer, up to one that answers alone. -/
structure Choice where
  acts : List Act := []
  prevent : Bool := false
  link : Bool := false

/-- The place an element shows, in the displays of which proposition. -/
def placeAt (hs : List Hit) : Option (String × String × Option Nat) :=
  let i := hs.findIdx fun h => h.node.attrs.any (·.place?.isSome)
  match hs[i]? with
  | none => none
  | some h =>
    let out := hs.drop i
    let j := out.findIdx fun h => h.node.attrs.any (·.disp?.isSome)
    match h.node.attrs.findSome? Attr.place?, (out.drop j).findSome? (·.node.on.group) with
    | some p, some g => some (g, p, h.node.attrs.findSome? Attr.aliasName?)
    | _, _ => none

def isTag (t : Tag) : Node → Bool
  | .el u _ _ _ => u == t
  | _ => false

def choice (hs : List Hit) : Choice :=
  let (c, alone) := go false hs {}
  match alone, placeAt hs with
  | false, some (g, p, al) => { c with acts := c.acts ++ [Act.stick g p al] }
  | _, _ => c
where
  go (control : Bool) : List Hit → Choice → Choice × Bool
    | [], c => (c, false)
    | h :: rest, c =>
      let on := h.node.on
      let c := { c with acts := c.acts ++ on.click, prevent := c.prevent || on.own, link := c.link || (isTag .a h.node && !on.own) }
      -- the heading of a block turns it, unless something in it was chosen
      let c := match control || !isTag .summary h.node, (rest.head?.map (·.node.on.block)).join, rest.head? with
        | false, some (key, keep), some d =>
          let o := d.node.attrs.any Attr.isOpened
          { c with acts := c.acts ++ [if keep then .keep key (!o) else .put [key] (!o)], prevent := true }
        | _, _, _ => c
      if on.stop then (c, true) else go (control || isTag .a h.node || isTag .button h.node) rest c

/-! ## The messages -/

/-- What has to be drawn again after a message. -/
inductive Stir where
  | nothing | marks | page
  deriving DecidableEq

def App.answer (a : App) (stir : Stir) (cmds : List Cmd := []) (prevent : Bool := false) (hold : Option Path := none) : App × Answer :=
  let (a, more) := match stir with | .page => a.refresh | _ => (a, [])
  if stir = .nothing then (a, { patch := .keep, cmds, prevent }) else
  let shown := (dress a.ui {} 0 a.base).1
  let patch := diff a.shown shown
  -- the panel opens or closes: what the reader chose stays where it was on the screen
  ({ a with shown, closing := false }, { patch, cmds := cmds ++ more, prevent, hold, measure := hold.isSome || a.closing })

/-- Runs operations one after the other. -/
def App.acts (a : App) (f : From) (acts : List Act) : App × List Cmd :=
  acts.foldl (fun (a, cs) x => let (a, more) := a.act f x; (a, cs ++ more)) (a, [])

def App.choose (a : App) (p : Path) (prevent : Bool := false) : App × Answer :=
  let hs := hits a.base p
  let c := choice hs
  -- the position is kept before a link leads away
  let keep := if c.link then a.rememberCmd else []
  if c.acts.isEmpty then a.answer .nothing keep (prevent || c.prevent) else
  let own := (hs.find? fun h => !h.node.on.click.isEmpty).getD ⟨a.base, p⟩
  let f : From := { path := own.path, inPanel := hs.any fun h => hasId "panel" h.node.attrs }
  let turned := c.acts.any fun | .put .. | .jump .. => true | _ => false
  let opening := !f.inPanel && c.acts.any fun | .term _ => true | _ => false
  let (a, cmds) := a.acts f c.acts
  let r := a.answer .page (keep ++ cmds ++ if turned then [.later] else []) (prevent || c.prevent)
    (if opening then some f.path else none)
  (r.1, { r.2 with reading := if c.acts.contains .fold then some contentPath else none })

/-- What the pointer or the keyboard is on. -/
def lookAt (hs : List Hit) : Option Look :=
  match placeAt hs with
  | some (g, p, al) => some (.place g p al)
  | none =>
    match hs.find? (!·.node.on.span.isEmpty), hs.findSome? (·.node.on.walk) with
    | some h, some (k, _) => some (.lines k h.node.on.span)
    | _, _ => none

def App.lookTo (a : App) (l : Option Look) (stir : Stir := .nothing) : App × Answer :=
  if a.ui.look = l then a.answer stir else { a with ui.look := l } |>.answer .marks

def App.setSide (a : App) (w : Int) : App := { a with ui.side := Side.clamp w a.ui.window (!a.ui.panel.isEmpty) }
def App.sideCmd (a : App) : Cmd := .store false "flowtract.side.width" (toString a.ui.side)

def keyOf? : String → Option Key
  | "ArrowRight" => some .right | "ArrowLeft" => some .left | "ArrowUp" => some .up | "ArrowDown" => some .down
  | "Home" => some .home | "End" => some .last | _ => none

/-- Where a key of the keyboard leads from a stop. -/
def walkBy (stops : Array Stop) (byLine : Bool) (i : Nat) (k : String) : Option Nat := (keyOf? k).bind (walkTo stops byLine i)

/-- A key on an element: `plain` without Alt, Ctrl and Meta. -/
def App.press (a : App) (p : Path) (k : String) (plain : Bool) : App × Answer :=
  let hs := hits a.base p
  if k = "Escape" then
    if !a.ui.panel.isEmpty then a.closePanel.answer .page [] true
    else if a.ui.drawer then { a with ui.drawer := false } |>.answer .page [.focus menuPath]
    else a.answer .nothing
  else if hs.any (·.node.on.edge) then
    if plain && (k = "ArrowLeft" || k = "ArrowRight") then
      let a := a.setSide (a.ui.width + (if k = "ArrowLeft" then -(Side.step : Int) else Side.step))
      a.answer .page [a.sideCmd] true
    else a.answer .nothing
  else
    let i := hs.findIdx fun h => h.node.attrs.any Attr.isTab
    match hs[i]?, (hs.drop i).find? (·.node.on.walk.isSome) with
    | some item, some box =>
      match box.node.on.walk with
      | none => a.answer .nothing
      | some (key, byLine) =>
        if k = "Enter" || k = " " then a.choose item.path true else
        let stops := (stopsOf [] 0 none box.node.kids).toArray
        match keyOf? k, stops.findIdx? fun s => box.path ++ s.path == item.path with
        | some _, some i => match walkBy stops byLine i k with
          | some j => { a with ui.walks := (key, j) :: a.ui.walks.filter (·.1 != key) } |>.answer .marks [.focus (box.path ++ (stops[j]!).path)] true
          | none => a.answer .nothing [] true
        | _, _ => a.answer .nothing
    | _, _ => a.answer .nothing

/-- What was open on a page the reader comes back to, and where it was read. -/
def stateOf (hash : String) (state : Json) : Option (Nat × List (String × Bool)) :=
  if J.s state "h" == hash && !J.null? state "h" && !J.null? state "y" then
    some (J.n state "y", (J.l state "o").map fun x => (J.ats x 0, J.some? (J.at' x 1)))
  else none

def Page.condition : Page → Option Nat
  | .req _ c | .named _ c => c
  | _ => none

/-- Where a page of an address begins to be read. -/
def aimOf (r : Route) (ys : List (String × Nat)) : Aim :=
  match r with
  | .project id (.overview .top) => .y ((ys.lookup id).getD 0)
  | .project _ (.overview (.goal g)) => .row (goalKey g)
  | .project _ (.overview (.target t)) => .target t
  | .project _ (.overview (.part s)) => .id s false
  | .project _ pg => match pg.condition with
    | some n => .id s!"c{n}" true
    | none => .y 0
  | _ => .y 0

/-- Another address: the page of it as it is first shown, or as the reader left it. -/
def App.go (a : App) (hash : String) (state : Json) : App :=
  let route := Route.parse hash
  let back := stateOf hash state
  let id := match route with | .project id _ => id | _ => ""
  let ui := a.ui
  { a with
    hash
    ui := { route, window := ui.window, side := ui.side, drawer := ui.drawer, folded := ui.folded, keeps := ui.keeps, split := ui.split, opens := (back.map (·.2)).getD [] }
    store := if id = "" then a.store else a.store.leave id
    aim := some (match back with | some (y, _) => .y y | none => aimOf route a.ys)
    reveal := match route with | .project _ (.overview (.goal g)) => some g | _ => none
    drawn := false, fresh := true, told := true
    names := a.names && (a.store.knownOf id).names.isSome }

/-- The width kept from an earlier visit: three digits, or it is not one. -/
def keptWidth (s : String) : Nat :=
  if s.length == 3 && s.all Char.isDigit then max Side.least (min Side.most (s.toNat?.getD Side.usual)) else Side.usual

/-- The states of the overviews kept for the tab. -/
def keptTrees (xs : List (String × String)) : List (String × List (String × Bool) × Nat) :=
  xs.filterMap fun (k, v) => if !k.startsWith "flowtract.tree." then none else
    let j := Bytes.value v.toUTF8 0
    some ((k.drop 15).toString, (J.strs (J.get j "open")).map (·, true) ++ (J.strs (J.get j "shut")).map (·, false), J.n j "y")

/-- One message. -/
def update (a : App) : Msg → App × Answer
  | .start parts hash state window kept =>
    let trees := keptTrees kept
    let a : App := { shown := a.shown, store.has := parts.foldl (fun m p => m.insert p ()) ∅, ys := trees.map fun t => (t.1, t.2.2)
                     ui := { window, side := keptWidth ((kept.lookup "flowtract.side.width").getD ""), folded := kept.lookup "flowtract.side.folded" == some "1", keeps := trees.map fun t => (t.1, t.2.1) } }
    (a.go hash state).answer .page
  | .part path bytes =>
    let s := a.store
    let s := if path = "projects.json" then { s with list := J.l (Bytes.value bytes 0) "projects" } else s
    { a with store := { s with bytes := s.bytes.insert path bytes }, asked := a.asked.erase path } |>.answer .page
  | .fail path => { a with store.failed := a.store.failed.insert path (Store.unread path), asked := a.asked.erase path } |>.answer .page
  | .again => { a with names := true } |>.answer .page
  | .click p => a.choose p
  | .toggle p o => match a.base.at' p, (a.base.at' p).bind (·.on.block) with
    | some n, some (key, keep) =>
      if n.attrs.any Attr.isOpened == o then a.answer .nothing else
      let (a, cmds) := a.act {} (if keep then .keep key o else .put [key] o)
      a.answer .page (cmds ++ if keep then [] else [.later])
    | _, _ => a.answer .nothing
  | .key p k plain => { a with aim := none }.press p k plain
  | .look p => a.lookTo (lookAt (hits a.base p))
  | .away => a.lookTo none
  | .press p x =>
    let a := { a with aim := none }
    if (hits a.base p).any (·.node.on.edge) then { a with ui.drag := some (x, a.ui.width, false) } |>.answer .page [.capture, .focus p] true
    else a.answer .nothing
  | .move x => match a.ui.drag with
    | some (x0, w, moved) =>
      if moved || x != x0 then { a.setSide (w + x - x0) with ui.drag := some (x0, w, true) } |>.answer .page else a.answer .nothing
    | none => a.answer .nothing
  | .release => match a.ui.drag with
    | some (_, _, moved) =>
      let a := { a with ui.drag := none }
      a.answer .page (if moved then [a.sideCmd] else [])
    | none => a.answer .nothing
  | .resize window => { a with ui.window := window } |>.answer .page
  | .rest => a.answer .nothing a.rememberCmd
  | .hand => { a with aim := none } |>.answer .nothing
  | .address hash state y =>
    let id := a.projectId
    match a.ui.route, a.drawn with
    | .project _ (.overview _), true =>
      let a := { a with ys := (id, y) :: a.ys.filter (·.1 != id) }
      (a.go hash state).answer .page [a.keepCmd id]
    | _, _ => (a.go hash state).answer .page
  | .held before top bottom sheet =>
    let dy := top - before
    if a.ui.panel.isEmpty then a.answer .nothing ((if dy.natAbs > 1 then [.shift dy] else []) ++ [.refocus]) else
    match sheet with
    -- the column at the side narrows the text, the sheet at the bottom covers it
    | none => a.answer .nothing (if dy.natAbs > 1 then [.shift dy] else [])
    | some s => a.answer .nothing (if bottom > s - 12 || top < 56 then [.shift (top - max 64 ((s - (bottom - top)) / 3))] else [])
  | .moved before top => a.answer .nothing (if top = before then [] else [.shift (top - before)])

/-! ## What the browser shows beside the page -/

/-- The classes of the body, the width of the navigation and the title of the window. -/
def App.frame (a : App) : String × Nat × String :=
  (" ".intercalate ((if a.ui.drawer then ["drawer"] else []) ++ (if a.ui.folded then ["noside"] else []) ++ if a.ui.panel.isEmpty then [] else ["with-panel"]), a.ui.side,
    match a.store.projects[a.projectId]? with
    | some P => projectName P ++ " — Flowtract"
    | none => "Flowtract")

end Flowtract.Viewer
