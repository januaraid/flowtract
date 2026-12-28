import Flowtract.Viewer.Model

/-!
# Flowtract.Viewer.Toc — the table of contents of a page

Made from the finished page itself, never from a list of its own: an entry is a heading of a section (`h2`) that is in sight,
and choosing it leads to that heading (`Act.heading`).
-/

namespace Flowtract.Viewer

/-- A heading of a page: the way to it, by the places of the children, and what stands in it. -/
abbrev Heading := List Nat × H

mutual
/-- The headings of sections in sight, before those already found, the last one first: none of an element out of sight, of a
closed block only what its own heading has. -/
def Node.heads (at' : List Nat) : Node → List Heading → List Heading
  | .el t as _ ks, acc =>
    if as.any Attr.isHide then acc else
    let acc := if t = .h2 then (at'.reverse, ks) :: acc else acc
    if t == .details && !as.any Attr.isOpened then Node.headsFirst at' ks acc else Node.headss at' 0 ks acc
  | _, acc => acc
def Node.headsFirst (at' : List Nat) : List Node → List Heading → List Heading
  | [], acc => acc
  | k :: _, acc => k.heads (0 :: at') acc
def Node.headss (at' : List Nat) (i : Nat) : List Node → List Heading → List Heading
  | [], acc => acc
  | k :: ks, acc => Node.headss at' (i + 1) ks (k.heads (i :: at') acc)
end

/-- The headings of the sections of a page, in the order of the page. -/
def headings (n : Node) : List Heading := (n.heads [] []).reverse

mutual
/-- What stands in a heading, for a place where nothing in it can be chosen: its texts and their look. -/
def Node.plain : Node → Node
  | .text s => .text s
  | .el _ as _ ks => .el .span (as.filter fun | .cls .. | .silent | .role _ | .label _ | .title _ => true | _ => false) {} (Node.plains ks)
  | .wait _ => .text ""
def Node.plains : List Node → List Node
  | [] => []
  | k :: ks => k.plain :: Node.plains ks
end

/-- A page with more sections than this has a table of contents. -/
def SECTIONS : Nat := 3

/-- One entry per heading. Choosing it leads to the heading and closes the table. -/
def tocItems (main : Node) : H := (headings main).zipIdx.map fun (h, i) =>
  el .li [button [.heading i, .put ["toc"] false] (Node.plains h.2)]

/-- The table of contents of a page: closed at first, and out of sight where the page is short. -/
def Ctx.toc (c : Ctx) (main : Node) : Node :=
  let n := (headings main).length
  el .nav [c.fold "toc" [s!"このページの目次（{n} 項目）"] fun _ => [el .ol (tocItems main)]] "toc"
    ((if n > SECTIONS then [] else [.hide]) ++ [.label "このページの目次"])

end Flowtract.Viewer
