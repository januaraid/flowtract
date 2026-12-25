import Flowtract.Viewer.Overview

/-!
# Flowtract.Viewer.ReadingDiff — two readings of one declaration, and what differs between them

The reading of the baseline is made by the same program as the present one and arrives with the difference. Lines are put
beside each other first, then the parts of two lines that stand beside each other. What both have is shown once; what only
one has stands in an element of its own, on a side that carries a sign.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-! ## Two lists beside each other -/

/-- One step through two lists: an element of each, one of the old alone, one of the new alone. -/
inductive Step (α : Type) where
  | both (a b : α)
  | old (a : α)
  | new (b : α)
  deriving DecidableEq

def Step.old? {α : Type} : Step α → Option α | .both a _ => some a | .old a => some a | .new _ => none
def Step.new? {α : Type} : Step α → Option α | .both _ b => some b | .old _ => none | .new b => some b
def olds {α : Type} (ss : List (Step α)) : List α := ss.filterMap Step.old?
def news {α : Type} (ss : List (Step α)) : List α := ss.filterMap Step.new?

section
variable {α : Type} (fit : α → α → Nat)

/-- How well two lists fit as they stand beside each other. -/
def gain : List (Step α) → Nat
  | [] => 0
  | .both a b :: ss => fit a b + gain ss
  | _ :: ss => gain ss

/-- The best way through two lists, with what it gains. -/
abbrev Best (α : Type) := Nat × List (Step α)

def better (x y : Best α) : Best α := if x.1 < y.1 then y else x

/-- The best ways from an empty old list to every end of the new one. -/
def bare : List α → List (Best α)
  | [] => [(0, [])]
  | b :: bs => let r := bare bs; (0, .new b :: (r.headD (0, [])).2) :: r

/-- The best ways with one more old element in front, from those without it (`below`), for every end of the new list. Two
elements that do not fit at all (0) never stand beside each other. -/
def lay (a : α) : List α → List (Best α) → List (Best α)
  | b :: bs, down :: below =>
    let right := lay a bs below
    let r := right.headD (0, [])
    let d := below.headD (0, [])
    let apart := better (down.1, .old a :: down.2) (r.1, .new b :: r.2)
    (if fit a b = 0 then apart else better (d.1 + fit a b, .both a b :: d.2) apart) :: right
  | _, below => let down := below.headD (0, []); [(down.1, .old a :: down.2)]

def ways : List α → List α → List (Best α)
  | [], bs => bare bs
  | a :: as, bs => lay fit a bs (ways as bs)

/-- Two lists beside each other so that as much as possible fits. -/
def beside (as bs : List α) : Best α := (ways fit as bs).headD (0, [])

end

/-- What two lists begin with alike, and the rest of each. -/
def common {α : Type} [DecidableEq α] : List α → List α → List α × List α × List α
  | a :: as, b :: bs => if a = b then let r := common as bs; (a :: r.1, r.2) else ([], a :: as, b :: bs)
  | as, bs => ([], as, bs)

/-- What two lists begin with alike, what they end with alike (from the end), and the middle of each. -/
def split {α : Type} [DecidableEq α] (as bs : List α) : (List α × List α) × (List α × List α) :=
  let x := common as bs
  let y := common x.2.1.reverse x.2.2.reverse
  ((x.1, y.1), (y.2.1.reverse, y.2.2.reverse))

/-- The largest number of pairs for which the best way is looked for: the time grows with it, and the page stands still meanwhile. -/
def PAIRS : Nat := 1000000

/-- Whether the middle of two lists is too large for that. -/
def large {α : Type} [DecidableEq α] (as bs : List α) : Bool := (split as bs).2.1.length * (split as bs).2.2.length > PAIRS

/-- Two lists beside each other: what they begin and end with alike, and between them the best way, or, where the middle is too
large, all of the old and all of the new. -/
def together {α : Type} [DecidableEq α] (fit : α → α → Nat) (as bs : List α) : List (Step α) :=
  let x := split as bs
  x.1.1.map (fun a => .both a a)
    ++ ((if large as bs then x.2.1.map .old ++ x.2.2.map .new else (beside fit x.2.1 x.2.2).2) ++ x.1.2.reverse.map fun a => .both a a)

/-! ## The lines of a reading -/

/-- A line of a reading: its head and its parts. -/
structure Line where
  head : String
  parts : List String
  deriving DecidableEq

def Line.text (l : Line) : String := l.head ++ String.join l.parts

def Reading.text (R : Reading) : List Line := R.lines.toList.map fun l => { head := l.1, parts := l.2.map (·.1) }

/-- Two parts fit if they are the same. -/
def fitPart (a b : String) : Nat := if a = b then 1 else 0

/-- Two lines fit as far as they have the same parts; a line with less than half in common is no changed line but another one.
Of two lines too long to be compared part by part nothing is known but this, so they may stand beside each other, and the page says it. -/
def fitLine (a b : Line) : Nat :=
  if a.text = b.text then 2 * max a.parts.length b.parts.length + 1 else
  let n := gain fitPart (together fitPart a.parts b.parts)
  if 2 * n < max a.parts.length b.parts.length then (if large a.parts b.parts then 1 else 0) else n

/-- The rows of the comparison: the same line, a line with what became of it, a line only one side has. -/
def rowsOf (old new : List Line) : List (Step Line) := together fitLine old new

/-! ## What is marked in a line -/

/-- The parts of one side of two lines, each with whether the other side does not have it. -/
def oldParts (a b : Line) : List (Bool × String) := (together fitPart a.parts b.parts).filterMap fun
  | .both x _ => some (false, x) | .old x => some (true, x) | .new _ => none
def newParts (a b : Line) : List (Bool × String) := (together fitPart a.parts b.parts).filterMap fun
  | .both _ y => some (false, y) | .old _ => none | .new y => some (true, y)

/-- Parts that follow each other and are marked alike, as one. -/
def runs : List (Bool × String) → List (Bool × String)
  | [] => []
  | (m, s) :: xs => match runs xs with
    | (n, t) :: ys => if m = n then (m, s ++ t) :: ys else (m, s) :: (n, t) :: ys
    | [] => [(m, s)]

/-- Texts in one line, those that are marked in an element of the kind `t`. -/
def markedParts (t : Tag) (xs : List (Bool × String)) : H := xs.map fun x => if x.1 then el t [.text x.2] else .text x.2

/-- One side of a row that differs: its sign, its head (marked where the other side has another one) and its parts. -/
def sideLine (t : Tag) (sign : String) (head : Bool) (l : Line) (xs : List (Bool × String)) : Node :=
  el .div [el .span [.text sign] "rsg", if head then el t [headEl l.head] else headEl l.head, el .span (markedParts t (runs xs)) "rb"] "rl"

def OLDSIGN : String := "−"
def NEWSIGN : String := "＋"

/-- A line only one side has is marked as a whole. -/
def loneLine (t : Tag) (sign : String) (l : Line) : Node := sideLine t sign true l [(true, String.join l.parts)]

/-- One row: a line that reads the same on both sides, once; or the old side and the new one. -/
def rowEl : Step Line → Node
  | .both a b => if a.text = b.text then el .div [headEl a.head, el .span [.text (String.join a.parts)] "rb"] "rl rsame" else
      el .div [el .div [sideLine .del OLDSIGN (a.head != b.head) a (oldParts a b)] "o",
        el .div [sideLine .ins NEWSIGN (a.head != b.head) b (newParts a b)] "nw"] "rpair"
  | .old a => el .div [el .div [loneLine .del OLDSIGN a] "o", el .div [] "non"] "rpair"
  | .new b => el .div [el .div [] "non", el .div [loneLine .ins NEWSIGN b] "nw"] "rpair"

def COARSE : String := "長い行では、違いのある範囲をまとめて示しています。その範囲には、変わっていない所も含まれます。"

/-- Whether the places of a changed line are shown as one stretch. -/
def coarse : Step Line → Bool
  | .both a b => a.text != b.text && large a.parts b.parts
  | _ => false

/-- The two readings as one text: what both have once, what differs side by side. -/
def readingDiff (old new : List Line) : Node :=
  let rows := rowsOf old new
  el .div (el .div ["− 比較対象（旧）　＋ 現在（新）"] "fh" :: (when (rows.any coarse) [el .p [.text COARSE] "fh"] ++ rows.map rowEl)) "rdiff"

/-! ## What the comparison can tell -/

/-- What two readings tell of a difference: they differ, they are the same text, or one of them is not there. -/
inductive Told where
  | differ (old new : List Line)
  | same
  | unread
  deriving DecidableEq

/-- Whether the readings show a difference. -/
def Told.shown : Told → Bool | .differ .. => true | _ => false

def told (old new : Option Reading) : Told :=
  match old.filter (·.read), new.filter (·.read) with
  | some o, some n => if o.text.map Line.text = n.text.map Line.text then .same else .differ o.text n.text
  | _, _ => .unread

def UNSEEN : String := "この変更は、読み下しには現れません。"
def UNSEENSAME : String := "読み下しの文は比較対象と同じです。Lean の原文で確かめてください。"
def UNSEENNONE : String := "比較対象か現在の読み下しが無く、比べられません。Lean の原文で確かめてください。"
def WORDING : String := "Lean の文は同じで、読み下しの言い回しだけが違います。"

/-- What the readings of a declaration tell. `changed`: its content differs, not only its words. A change the readings do not
show is said, with the way to see it. -/
def toldView (changed : Bool) : Told → H
  | .differ o n => when (!changed) [el .p [markSpan "wording", " ", .text WORDING]] ++ [readingDiff o n]
  | .same => when changed [warn [.text UNSEEN, .text UNSEENSAME]]
  | .unread => when changed [warn [.text UNSEEN, .text UNSEENNONE]]

end Flowtract.Viewer
