import UiStudy.App

/-!
# The style sheet as data

A rule gives a kind of box, control or word its drawing. The declarations are a type of their own: none switches an element
off, and every length has a bound in its type, so that one rule cannot push an element out of the window. This is about the
declarations only. It says nothing about `text` below, the function that writes the sheet: a raw rule added there passes
the types and the proofs. Nor does it establish that the layout engine gives an element a place where nothing covers it,
that boxes in boxes stay within the window, or that a person can tell the colours apart. For these there is the browser check.
-/

namespace UiStudy.Css

inductive Ink where
  | text | muted | brand | good | bad
  deriving DecidableEq, Repr

def Ink.hex : Ink → String
  | .text => "#1a1a1a" | .muted => "#595959" | .brand => "#1f4e8c" | .good => "#1b6e3c" | .bad => "#b3261e"

inductive Paper where
  | page | soft | line
  deriving DecidableEq, Repr

def Paper.hex : Paper → String
  | .page => "#ffffff" | .soft => "#f5f5f5" | .line => "#8c8c8c"

inductive Decl where
  | ink (c : Ink)
  | paper (p : Paper)
  /-- Ten pixels and the given number more. -/
  | size (px : Nat) (h : px ≤ 20 := by decide)
  | bold
  | padding (v h : Nat) (bv : v ≤ 40 := by decide) (bh : h ≤ 40 := by decide)
  | gapAbove (px : Nat) (h : px ≤ 40 := by decide)
  | column | columns | fill | indent (px : Nat) (h : px ≤ 40 := by decide)
  /-- A fixed width of eight pixels and the given number more. -/
  | wide (more : Nat) (h : more ≤ 40 := by decide)
  | grab | pointer
  | rule | scroll | stick | keepLines | plain
  deriving DecidableEq, Repr

def Decl.text : Decl → String
  | .ink c => s!"color:{c.hex}" | .paper p => s!"background:{p.hex}" | .size n _ => s!"font-size:{n + 10}px"
  | .bold => "font-weight:600" | .padding v h _ _ => s!"padding:{v}px {h}px" | .gapAbove n _ => s!"margin-top:{n}px"
  | .column => "display:flex;flex-direction:column" | .columns => "display:flex;align-items:stretch"
  | .fill => "flex:1 1 0;min-width:0" | .indent n _ => s!"margin-left:{n}px"
  | .wide n _ => s!"flex:0 0 {n + 8}px" | .grab => "cursor:col-resize;touch-action:none" | .pointer => "cursor:pointer"
  | .rule => "border-top:1px solid #d0d0d0" | .scroll => "overflow:auto;height:calc(100vh - 44px)"
  | .stick => "position:sticky;top:0" | .keepLines => "white-space:pre-wrap;overflow-wrap:anywhere"
  | .plain => "border:0;background:none;text-align:left;font:inherit"

/-- What a rule is about. -/
inductive Sel where
  | box (b : Box) | button | link | separator | word (name : String)
  deriving DecidableEq, Repr

def boxName : Box → String
  | .app => "app" | .top => "top" | .body => "body" | .side => "side" | .main => "main" | .bar => "bar" | .node => "node"
  | .row => "row" | .kids => "kids" | .cond => "cond" | .limit => "limit" | .scene => "scene" | .block => "block"
  | .title => "title"

def Sel.text : Sel → String
  | .box b => ".b-" ++ boxName b | .button => ".c-button" | .link => ".c-link" | .separator => ".c-separator"
  | .word w => ".w-" ++ w

def sheet : List (Sel × List Decl) :=
  [(.box .app, [.column, .ink .text, .paper .page]), (.box .top, [.paper .soft, .padding 10 14, .bold]),
   (.box .body, [.columns]), (.box .side, [.scroll, .column, .padding 8 8]), (.box .main, [.fill, .scroll, .padding 8 20]),
   (.box .bar, [.padding 6 0]), (.box .node, [.column]), (.box .row, [.padding 3 0]), (.box .kids, [.indent 22]),
   (.box .cond, [.rule, .padding 8 0]), (.box .limit, [.ink .muted, .indent 26, .keepLines]),
   (.box .scene, [.ink .muted, .indent 26, .keepLines]), (.box .block, [.indent 26, .gapAbove 8]),
   (.box .title, [.size 10, .bold, .padding 8 0]),
   (.button, [.pointer, .padding 1 8]), (.link, [.pointer, .plain, .ink .brand]),
   (.separator, [.wide 0, .grab, .paper .line]),
   (.word "kind", [.ink .muted]), (.word "good", [.ink .good, .bold]), (.word "bad", [.ink .bad, .bold]),
   (.word "un", [.ink .muted, .bold]), (.word "old", [.ink .muted]), (.word "warn", [.ink .bad]),
   (.word "form", [.keepLines])]

/-- **The sheet has a rule for the separator** with a width of its own, a ground that differs from the page and the pointer
that says it can be dragged. -/
theorem separator_ruled : ∃ ds, (Sel.separator, ds) ∈ sheet ∧ Decl.wide 0 ∈ ds ∧ Decl.paper .line ∈ ds ∧ Decl.grab ∈ ds :=
  ⟨[.wide 0, .grab, .paper .line], by decide, by decide, by decide, by decide⟩

def text : String :=
  "*{box-sizing:border-box}body{margin:0;font:15px/1.7 system-ui,sans-serif}[tabindex]:focus-visible,button:focus-visible{outline:2px solid #1f4e8c}[class^=w-]{margin-right:6px}\n" ++
    String.join (sheet.map fun r => r.1.text ++ "{" ++ ";".intercalate (r.2.map Decl.text) ++ "}\n")

end UiStudy.Css
