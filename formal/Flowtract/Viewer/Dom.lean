import Flowtract.Viewer.Route

/-!
# Flowtract.Viewer.Dom — a page as a value

A page of the catalog is a tree of elements and texts. The kinds of elements, the names of attributes, the addresses and
the operations are closed lists: no text of a catalog can become an element, a script, a style or an address, whatever it
contains (`tag_safe`, `attr_safe`). An operation is a value the page carries (`Act`); what it does is `Flowtract.Viewer.update`.
-/

namespace Flowtract.Viewer

/-- The kinds of elements of the page. There is no script, no style, no frame, no image and no form among them. -/
inductive Tag where
  | div | span | p | a | b | button | details | summary | h1 | h2 | h3 | h4 | h5 | ul | ol | li | dl | dt | dd | pre | code | table
  | caption | tr | th | td | section | article | nav | aside | main | header | br | ins | del
  | math | mrow | mi | mo | mn | mtext | msub
  deriving DecidableEq, Repr

/-- The name of the element; `m:` stands before the elements of a formula. -/
def Tag.name : Tag → String
  | .div => "div" | .span => "span" | .p => "p" | .a => "a" | .b => "b" | .button => "button" | .details => "details"
  | .summary => "summary" | .h1 => "h1" | .h2 => "h2" | .h3 => "h3" | .h4 => "h4" | .h5 => "h5" | .ul => "ul" | .ol => "ol" | .li => "li"
  | .dl => "dl" | .dt => "dt" | .dd => "dd" | .pre => "pre" | .code => "code" | .table => "table" | .caption => "caption"
  | .tr => "tr" | .th => "th" | .td => "td" | .section => "section" | .article => "article" | .nav => "nav" | .aside => "aside"
  | .main => "main" | .header => "header" | .br => "br" | .ins => "ins" | .del => "del"
  | .math => "m:math" | .mrow => "m:mrow" | .mi => "m:mi" | .mo => "m:mo" | .mn => "m:mn" | .mtext => "m:mtext" | .msub => "m:msub"

/-- The displays of one proposition that show the same place together. -/
inductive Disp where
  | reading | table | formula | lean
  deriving DecidableEq, Repr

def Disp.name : Disp → String
  | .reading => "reading" | .table => "table" | .formula => "formula" | .lean => "lean"

/-- What an element says about itself for the checks of the page and for the style: names only, no behaviour. -/
inductive Mark where
  | of | st | record | cnt | fact | prop | run | role | sql | target | block | line | folded | condition | listed | sub | texts | columns
  deriving DecidableEq, Repr

def Mark.name : Mark → String
  | .of => "data-of" | .st => "data-st" | .record => "data-rec" | .cnt => "data-cnt" | .fact => "data-fact" | .prop => "data-prop"
  | .run => "data-run" | .role => "data-role" | .sql => "data-sql" | .target => "data-t" | .block => "data-k" | .line => "data-l"
  | .folded => "data-folded" | .condition => "data-mc" | .listed => "data-rq" | .sub => "data-sub" | .texts => "data-texts"
  | .columns => "data-disp"

/-- The attributes of the page. -/
inductive Attr where
  /-- The classes of the style; whether the place is marked as the one looked at, and as the variable chosen. -/
  | cls (names : String) (lit sel : Bool)
  | id (s : String)
  | href (r : Route)
  | title (s : String)
  | label (s : String)
  | role (s : String)
  /-- A text in English. -/
  | english
  | button
  | expanded (b : Bool)
  | silent
  | tab (stop : Bool)
  | hide
  | opened
  | rowHead
  | rowspan (n : Nat)
  | colspan (n : Nat)
  | controls (s : String)
  | vertical
  | least (n : Nat) | most (n : Nat) | now (n : Nat)
  | disp (d : Disp)
  /-- The place in the proposition a part shows. -/
  | place (p : String)
  /-- The place an alias of the reading stands for, around this part. -/
  | alias (p : String)
  | node (n : Nat)
  /-- The variable of a reading a part names, by its binder. -/
  | binder (n : Nat)
  | aliasName (n : Nat)
  /-- The variable of a formula, by its binder. -/
  | var (n : Nat)
  | const (name : String)
  | rule (id : String)
  | mark (m : Mark) (value : String)
  deriving DecidableEq, Repr

def Attr.isOpened : Attr → Bool | .opened => true | _ => false
def Attr.isHide : Attr → Bool | .hide => true | _ => false

/-- The name and the text of an attribute. -/
def Attr.pair : Attr → String × String
  | .cls s lit sel => ("class", s ++ (if lit then " hl" else "") ++ (if sel then " vsel" else ""))
  | .id s => ("id", s)
  | .href r => ("href", r.address)
  | .title s => ("title", s)
  | .label s => ("aria-label", s)
  | .role s => ("role", s)
  | .english => ("lang", "en")
  | .button => ("type", "button")
  | .expanded b => ("aria-expanded", if b then "true" else "false")
  | .silent => ("aria-hidden", "true")
  | .tab b => ("tabindex", if b then "0" else "-1")
  | .hide => ("hidden", "hidden")
  | .opened => ("open", "")
  | .rowHead => ("scope", "row")
  | .rowspan n => ("rowspan", toString n)
  | .colspan n => ("colspan", toString n)
  | .controls s => ("aria-controls", s)
  | .vertical => ("aria-orientation", "vertical")
  | .least n => ("aria-valuemin", toString n)
  | .most n => ("aria-valuemax", toString n)
  | .now n => ("aria-valuenow", toString n)
  | .disp d => ("data-disp", d.name)
  | .place p => ("data-p", p)
  | .alias p => ("data-a", p)
  | .node n => ("data-n", toString n)
  | .binder n => ("data-vr", toString n)
  | .aliasName n => ("data-al", toString n)
  | .var n => ("data-v", toString n)
  | .const s => ("data-c", s)
  | .rule s => ("data-r", s)
  | .mark m v => (m.name, v)

/-- Which reading: that of a declaration, or the statement of normal execution about a table. -/
inductive Src where
  | decl (name : String)
  | run (target : String)
  deriving DecidableEq, Repr

/-- What the term panel can explain. -/
inductive Term where
  | help
  | word (id : String)
  | sym (id : String)
  | phrase (n : Nat)
  | name (src : Src) (ref : Nat) (decl : String)
  | fvar (decl : String) (v : Nat)
  | column (src : Src) (ref : Nat)
  | decl (name : String)
  deriving DecidableEq, Repr

/-- The levels of the purpose tree that its buttons open. -/
inductive Level where
  | none | goal | means | req | cond | prop
  deriving DecidableEq, Repr

/-- The operations of the page. -/
inductive Act where
  /-- Opens or closes the blocks named. -/
  | put (keys : List String) (open' : Bool)
  /-- Opens or closes a block of the overview, which is kept while the tab is open. -/
  | keep (key : String) (open' : Bool)
  | level (l : Level)
  /-- Opens blocks and brings a place of the page into view. -/
  | jump (keys : List String) (anchor : String)
  | term (t : Term)
  | back
  | close
  /-- Chooses a variable of one display, or gives it up. -/
  | pick (disp : String) (v : Nat)
  /-- Keeps a place marked in the displays of one proposition, or gives it up. -/
  | stick (group : String) (place : String) (al : Option Nat)
  | drawer
  | shut
  /-- Folds the navigation away on a wide screen, or opens it again. -/
  | fold
  /-- To a heading of the page, by its place in the table of contents. -/
  | heading (n : Nat)
  /-- The two forms of a difference of source texts: side by side, or one column. -/
  | sides (split : Bool)
  /-- The next change of a difference of source texts, or the one before. -/
  | change (key : String) (count : Nat) (forward : Bool)
  deriving DecidableEq, Repr

/-- Data of the catalog a page asks for. -/
inductive Need where
  /-- An embedded part by its path. -/
  | part (path : String)
  | decl (project name : String)
  | reading (project name : String)
  | forms (project name : String)
  | names (project : String)
  deriving DecidableEq, Repr, Hashable

/-- What an element answers. -/
structure On where
  /-- What choosing it does. -/
  click : List Act := []
  /-- What lies around it does not answer the same click. -/
  stop : Bool := false
  /-- The browser does not follow its address. -/
  own : Bool := false
  /-- The block an element of the kind `details` is, and whether it is one of the overview. -/
  block : Option (String × Bool) := none
  /-- The parts of this display are walked with the arrow keys: its name, and whether up and down go by lines. -/
  walk : Option (String × Bool) := none
  /-- The parts of this element with the same place are marked together. -/
  group : Option String := none
  /-- The lines of the reading around it that are marked while it is looked at. -/
  span : List Nat := []
  /-- The edge of the navigation. -/
  edge : Bool := false
  deriving DecidableEq

/-- The page. -/
inductive Node where
  | text (s : String)
  | el (tag : Tag) (attrs : List Attr) (on : On) (kids : List Node)
  /-- A place that waits for data. -/
  | wait (needs : List Need)

instance : Inhabited Node := ⟨.text ""⟩
instance : Coe String Node := ⟨.text⟩

/-- A change of a page. -/
inductive Patch where
  | keep
  | text (s : String)
  | replace (n : Node)
  /-- New attributes if they differ; the change of every child both have; how many children stay, and those that follow. -/
  | el (attrs : Option (List Attr)) (kids : List Patch) (stay : Nat) (more : List Node)

def Patch.isKeep : Patch → Bool
  | .keep => true
  | _ => false

mutual
/-- The change that leads from what one page shows to what another shows. -/
def diff : Node → Node → Patch
  | .text a, .text b => if a = b then .keep else .text b
  | .el t as _ ks, .el u bs on ls =>
    if t = u then
      let ps := diffs ks ls
      let same := decide (as = bs)
      if same && ps.all Patch.isKeep && ks.length == ls.length then .keep
      else .el (if same then none else some bs) ps (min ks.length ls.length) (ls.drop ks.length)
    else .replace (.el u bs on ls)
  | .wait _, .wait _ => .keep
  | _, b => .replace b
def diffs : List Node → List Node → List Patch
  | a :: as, b :: bs => diff a b :: diffs as bs
  | _, _ => []
end

/-! As it runs: one step of the stack per level of the page, none per element beside another; a page can have tens of thousands
of these. -/

mutual
def diffRun : Node → Node → Patch
  | .text a, .text b => if a = b then .keep else .text b
  | .el t as _ ks, .el u bs on ls =>
    if t = u then
      let ps := diffsRun ks ls []
      let same := decide (as = bs)
      if same && ps.all Patch.isKeep && ks.length == ls.length then .keep
      else .el (if same then none else some bs) ps (min ks.length ls.length) (ls.drop ks.length)
    else .replace (.el u bs on ls)
  | .wait _, .wait _ => .keep
  | _, b => .replace b
def diffsRun : List Node → List Node → List Patch → List Patch
  | a :: as, b :: bs, acc => diffsRun as bs (diffRun a b :: acc)
  | _, _, acc => acc.reverse
end

mutual
theorem diffRun_eq : ∀ a b : Node, diffRun a b = diff a b
  | .text _, .text _ => by simp only [diffRun, diff]
  | .el .., .el _ _ _ ls => by simp only [diffRun, diff, diffsRun_eq _ ls [], List.reverse_nil, List.nil_append]
  | .wait _, .wait _ => by simp only [diffRun, diff]
  | .text _, .el .. | .text _, .wait _ | .el .., .text _ | .el .., .wait _ | .wait _, .text _ | .wait _, .el .. => by simp only [diffRun, diff]
theorem diffsRun_eq : ∀ (as bs : List Node) (acc : List Patch), diffsRun as bs acc = acc.reverse ++ diffs as bs
  | [], bs, acc => by simp [diffsRun, diffs]
  | _ :: _, [], acc => by simp [diffsRun, diffs]
  | a :: as, b :: bs, acc => by simp [diffsRun, diffs, diffRun_eq a b, diffsRun_eq as bs]
end

@[csimp] theorem diff_run : @diff = @diffRun := by funext a b; exact (diffRun_eq a b).symm

/-- What the browser holds of a page: elements with their attributes, and texts. -/
inductive Shown where
  | text (s : String)
  | el (tag : Tag) (attrs : List Attr) (kids : List Shown)
  | wait

mutual
/-- A page without its operations. -/
def Node.shown : Node → Shown
  | .text s => .text s
  | .el t as _ ks => .el t as (Node.showns ks)
  | .wait _ => .wait
def Node.showns : List Node → List Shown
  | [] => []
  | k :: ks => k.shown :: Node.showns ks
end

mutual
/-- What a change does to what the browser holds. The shell does the same (`patch` of `shell.js`), a trust boundary. -/
def Patch.apply : Patch → Shown → Shown
  | .keep, s => s
  | .text t, _ => .text t
  | .replace n, _ => n.shown
  | .el as ps stay more, .el t bs ks => .el t (as.getD bs) ((Patch.applies ps ks).take stay ++ Node.showns more)
  | .el .., s => s
def Patch.applies : List Patch → List Shown → List Shown
  | p :: ps, k :: ks => p.apply k :: Patch.applies ps ks
  | _, ks => ks
end

end Flowtract.Viewer
