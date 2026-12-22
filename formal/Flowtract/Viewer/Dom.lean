/-!
# Flowtract.Viewer.Dom — a page as a value

A page of the catalog is a tree of elements and texts without behaviour of its own. The kinds of elements are a
closed list, so no text of a catalog can become an element. The names of attributes are still plain texts here; they become
a closed list with the migration of the pages.
-/

namespace Flowtract.Viewer

/-- The kinds of elements of the page. There is no script, no frame, no image and no form among them. -/
inductive Tag where
  | div | span | p | a | button | details | summary | h1 | h2 | h3 | h4 | h5 | ul | li | dl | dt | dd | pre | code | table
  | caption | tr | th | td | section | nav | aside | main | header | br
  | math | mrow | mi | mo | mn | mtext | msub
  deriving DecidableEq, Repr

/-- The name of the element. -/
def Tag.name : Tag → String
  | .div => "div" | .span => "span" | .p => "p" | .a => "a" | .button => "button" | .details => "details"
  | .summary => "summary" | .h1 => "h1" | .h2 => "h2" | .h3 => "h3" | .h4 => "h4" | .h5 => "h5" | .ul => "ul" | .li => "li"
  | .dl => "dl" | .dt => "dt" | .dd => "dd" | .pre => "pre" | .code => "code" | .table => "table" | .caption => "caption"
  | .tr => "tr" | .th => "th" | .td => "td" | .section => "section" | .nav => "nav" | .aside => "aside" | .main => "main"
  | .header => "header" | .br => "br" | .math => "math" | .mrow => "mrow" | .mi => "mi" | .mo => "mo" | .mn => "mn"
  | .mtext => "mtext" | .msub => "msub"

/-- The page: `β` is what a part answers events with. -/
inductive Node (β : Type) where
  | text (s : String)
  | el (tag : Tag) (attrs : List (String × String)) (on : β) (kids : List (Node β))

variable {β : Type}

/-- A change of a page. -/
inductive Patch (β : Type) where
  | keep
  | text (s : String)
  | replace (n : Node β)
  /-- New attributes if they differ; the change of every child both have; how many children stay, and those that follow. -/
  | el (attrs : Option (List (String × String))) (kids : List (Patch β)) (stay : Nat) (more : List (Node β))

def Patch.isKeep : Patch β → Bool
  | .keep => true
  | _ => false

mutual
/-- The change that leads from one page to another. -/
def diff : Node β → Node β → Patch β
  | .text a, .text b => if a = b then .keep else .text b
  | .el t as _ ks, .el u bs on ls =>
    if t = u then
      let ps := diffs ks ls
      let same := decide (as = bs)
      if same && ps.all Patch.isKeep && ks.length == ls.length then .keep
      else .el (if same then none else some bs) ps (min ks.length ls.length) (ls.drop ks.length)
    else .replace (.el u bs on ls)
  | _, b => .replace b
def diffs : List (Node β) → List (Node β) → List (Patch β)
  | a :: as, b :: bs => diff a b :: diffs as bs
  | _, _ => []
end

end Flowtract.Viewer
