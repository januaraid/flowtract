import UiStudy.Html
import UiStudy.Data

/-!
# The program of the page: state, messages, transitions and view

Three functions of the present viewer, over the real data of a catalog: the side bar whose width can be changed, the
purpose tree, and the results of a requirement. `update` and `view` are the definitions that run in the browser.
-/

namespace UiStudy

open Flowtract Flowtract.Verify
open Flowtract.Verify.Status

/-- What can be opened. A requirement below two means is two places of the tree. -/
inductive NodeKey where
  | goal (id : String)
  | req (goal : String) (r : Nat)
  | cond (r i : Nat)
  deriving DecidableEq, Repr

inductive Page where
  | overview
  | req (r : Nat)
  deriving DecidableEq, Repr

/-- How far the tree is opened by one operation. -/
inductive Level where
  | purposes | goals | means | reqs
  deriving DecidableEq, Repr

def Level.all : List Level := [.purposes, .goals, .means, .reqs]

def Level.rank : Level → Nat
  | .purposes => 0 | .goals => 1 | .means => 2 | .reqs => 3

def Level.label : Level → String
  | .purposes => "すべて閉じる" | .goals => "目標まで" | .means => "手段まで" | .reqs => "条件まで"

structure App where
  data : Data
  width : Nat
  /-- Whether the page is wide enough for the side bar beside the text. -/
  wide : Bool
  drawer : Bool := false
  page : Page := .overview
  opened : List NodeKey := []
  form : Form := .reading

inductive Msg where
  | resize (x : Nat)
  | toggle (k : NodeKey)
  | openTo (l : Level)
  | goto (p : Page)
  | form (f : Form)
  | drawer
  /-- From the environment, not from a control. -/
  | viewport (wide : Bool)
  deriving DecidableEq, Repr

def minWidth : Nat := 180
def maxWidth : Nat := 640
def clamp (x : Nat) : Nat := max minWidth (min maxWidth x)

/-- The rank of a key of the tree: the number of the level it belongs to. -/
def goalRank (g : Catalog.Purpose) : Nat :=
  if g.kind = "means" then 2 else if g.kind = "goal" then 1 else 0

/-- Every key of the tree that can be opened, with its rank. -/
def treeKeys (d : Data) : List (NodeKey × Nat) :=
  d.goals.flatMap fun g => (NodeKey.goal g.id, goalRank g) ::
    (List.range d.reqs.length).map fun r => (NodeKey.req g.id r, 3)

/-- The keys open after opening down to a level: those above it. -/
def openAbove (d : Data) (l : Level) : List NodeKey :=
  ((treeKeys d).filter fun k => k.2 < (if l = .reqs then 4 else l.rank)).map (·.1)

def update (a : App) : Msg → App
  | .resize x => { a with width := clamp x }
  | .toggle k => { a with opened := if k ∈ a.opened then a.opened.filter (· ≠ k) else k :: a.opened }
  | .openTo l => { a with opened := openAbove a.data l }
  | .goto p => { a with page := p, drawer := false }
  | .form f => { a with form := f }
  | .drawer => { a with drawer := !a.drawer }
  | .viewport w => { a with wide := w, drawer := false }

/-! ## What the page says about the verified object -/

/-- A statement of the page about the verified object, with what it is about. A state of proof is on the page only as
one of these: `Wire` gives each its words and its icon. -/
inductive Fact where
  | goal (id kind title : String) (count : GoalBreakdown)
  | req (r : Nat) (id title : String) (marks : GoalBreakdown)
  | cond (r i : Nat) (title : String) (mark : Mark) (record : Option Mark)
  | prop (r i j : Nat) (title : String) (result : Option Status.Verdict)
  | form (r i j : Nat) (f : Form) (text : String)
  | stale (r : Nat) (c : Verify.Saved.Correspondence)

/-- The kinds of boxes; `Css` gives each its drawing. -/
inductive Box where
  | app | top | body | side | main | bar | node | row | kids | cond | limit | scene | block | title
  deriving DecidableEq, Repr

abbrev V := Html Box Fact Msg

open Html

def box (b : Box) (ks : List V) : V := .box b none ks

def goalFact (d : Data) (g : Catalog.Purpose) : Fact := .goal g.id g.kind g.title (d.goalCount g.id)
def reqFact (r : Nat) (q : ReqData) : Fact := .req r q.id q.title (countMarks q.marks)
def condFact (r : Nat) (q : ReqData) (i : Nat) (c : CondData) : Fact :=
  .cond r i c.title (condMark q.corr c) (condRecord q.corr c)

def opener (a : App) (k : NodeKey) : V :=
  .control .button (if k ∈ a.opened then "閉じる" else "開く") [.click (.toggle k)]
    [.text (if k ∈ a.opened then "▾" else "▸")]

def pageLink (r : Nat) (f : Fact) : V := .control .link "要件のページへ" [.click (.goto (.req r))] [.fact f]

/-! ## The purpose tree -/

def treeReq (a : App) (g : String) (r : Nat) (q : ReqData) : V :=
  box .node (box .row [opener a (.req g r), pageLink r (reqFact r q)] ::
    if NodeKey.req g r ∈ a.opened then
      [box .kids (q.conds.mapIdx fun i c => box .row [pageLink r (condFact r q i c)])]
    else [])

/-- The requirements a goal names, by their position. -/
def reqsOf (d : Data) (g : Catalog.Purpose) : List (Nat × ReqData) :=
  (d.reqs.mapIdx fun r q => (r, q)).filter fun x => g.requirements.contains x.2.ref

def treeGoal (a : App) : Nat → Catalog.Purpose → V
  | 0, g => box .node [box .row [.fact (goalFact a.data g)]]
  | n + 1, g => box .node (box .row [opener a (.goal g.id), .fact (goalFact a.data g)] ::
      if NodeKey.goal g.id ∈ a.opened then
        [box .kids ((reqsOf a.data g).map (fun x => treeReq a g.id x.1 x.2) ++
          (a.data.goals.filter (·.parent = g.id)).map (treeGoal a n))]
      else [])

def levelButton (l : Level) : V := .control .button l.label [.click (.openTo l)] [.text l.label]

def overview (a : App) : V :=
  box .main [box .title [.text a.data.title], box .bar (Level.all.map levelButton),
    box .kids ((a.data.goals.filter (·.parent = "")).map (treeGoal a a.data.goals.length))]

/-! ## The page of a requirement -/

def formLabel : Form → String
  | .reading => "読み下し" | .formula => "命題の式" | .source => "Lean の原文"

def formButton (f : Form) : V := .control .button (formLabel f) [.click (.form f)] [.text (formLabel f)]

def propView (a : App) (r i : Nat) (q : ReqData) (j : Nat) (p : PropData) : V :=
  box .block [.fact (.prop r i j p.title (propVerdict q.corr p)), .fact (.form r i j a.form (p.form a.form))]

/-- A condition: its text, its state and what narrows it stand outside of what is closed. -/
def condView (a : App) (r : Nat) (q : ReqData) (i : Nat) (c : CondData) : V :=
  box .cond (box .row [opener a (.cond r i), .fact (condFact r q i c)] ::
    c.limits.map (fun t => box .limit [.text t]) ++
    if NodeKey.cond r i ∈ a.opened then
      box .scene [.text c.scene] :: box .bar (Form.all.map formButton) :: c.props.mapIdx (propView a r i q)
    else [])

def staleView (r : Nat) (q : ReqData) : List V :=
  match q.corr with
  | none | some .corresponds => []
  | some c => [.fact (.stale r c)]

def reqPage (a : App) (r : Nat) (q : ReqData) : V :=
  box .main (box .title [.fact (reqFact r q)] :: staleView r q ++ q.conds.mapIdx (condView a r q))

/-! ## The frame -/

def gripLabel : String := "一覧の幅を変える"

def grip (a : App) : V :=
  .control (.separator a.width minWidth maxWidth) gripLabel
    [.drag .resize, .key .left (.resize (a.width - 16)), .key .right (.resize (a.width + 16))] []

def sideLinks (a : App) : List V :=
  .control .link "概要と目的ツリー" [.click (.goto .overview)] [.text "概要と目的ツリー"] ::
    a.data.reqs.mapIdx fun r q => pageLink r (reqFact r q)

def side (a : App) : V := .box .side (some a.width) (sideLinks a)

def menu (a : App) : V :=
  .control .button "一覧" [.click .drawer] [.text (if a.drawer then "✕ 一覧" else "☰ 一覧")]

def header (a : App) : V := box .top ((if a.wide then [] else [menu a]) ++ [.text "Flowtract"])

def mainView (a : App) : V :=
  match a.page with
  | .overview => overview a
  | .req r => match a.data.reqs[r]? with
    | some q => reqPage a r q
    | none => box .main [.text "この要件はありません。"]

def view (a : App) : V :=
  box .app [header a, box .body ((if a.wide then [side a, grip a] else if a.drawer then [side a] else []) ++ [mainView a])]

/-- One event of a user, at a place of the page now shown. -/
def step (a : App) (p : List Nat) (e : Ev) : App :=
  match (view a).fire p e with
  | some m => update a m
  | none => a

/-- The state at the start: the kept width, brought into its bounds. -/
def start (d : Data) (width : Nat) (wide : Bool) : App :=
  { data := d, width := clamp width, wide
    opened := openAbove d .goals }

end UiStudy
