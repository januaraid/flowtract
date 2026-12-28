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

/-- The largest amount of work for which the best way is looked for: the page stands still meanwhile. -/
def PAIRS : Nat := 250000

/-- Two lists beside each other: what they begin and end with alike, and between them the best way, or, where that is not to be
looked for, all of the old and all of the new. -/
def together {α : Type} [DecidableEq α] (fit : α → α → Nat) (best : Bool) (as bs : List α) : List (Step α) :=
  let x := split as bs
  x.1.1.map (fun a => .both a a)
    ++ ((if best then (beside fit x.2.1 x.2.2).2 else x.2.1.map .old ++ x.2.2.map .new) ++ x.1.2.reverse.map fun a => .both a a)

/-- Two lists beside each other in their order, whatever stands in them. -/
def inOrder {α : Type} : List α → List α → List (Step α)
  | a :: as, b :: bs => .both a b :: inOrder as bs
  | as, bs => as.map .old ++ bs.map .new

/-- Between the elements that stand beside each other already, what is left of both lists is laid beside each other by `lay`.
`o` and `n`: what was met of each since the last such element, the last first. -/
def between {α : Type} (lay : List α → List α → List (Step α)) : List (Step α) → List α → List α → List (Step α)
  | [], o, n => lay o.reverse n.reverse
  | .both a b :: ss, o, n => lay o.reverse n.reverse ++ .both a b :: between lay ss [] []
  | .old a :: ss, o, n => between lay ss (a :: o) n
  | .new b :: ss, o, n => between lay ss o (b :: n)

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

/-- Two lines fit as far as they have the same parts; a line with less than half in common is no changed line but another one. -/
def fitLine (a b : Line) : Nat :=
  if a.text = b.text then 2 * max a.parts.length b.parts.length + 1 else
  let n := gain fitPart (together fitPart true a.parts b.parts)
  if 2 * n < max a.parts.length b.parts.length then 0 else n

/-- The lines both readings have, beside each other, and the others on their sides. -/
def sameLines (old new : List Line) : List (Step Line) :=
  let x := split old new
  together (fun a b => if a = b then 1 else 0) (x.2.1.length * x.2.2.length ≤ PAIRS) old new

/-- Whether the lines that differ are few and short enough to compare each old one with each new one, part by part: one measure for
the lines and for the parts in them, since the parts of all the old ones meet those of all the new ones. -/
def fine (old new : List Line) : Bool :=
  let size (ls : List Line) : Nat := (ls.map (·.parts.length + 1)).sum
  let gone := (sameLines old new).filterMap fun | .old a => some a | _ => none
  let come := (sameLines old new).filterMap fun | .new b => some b | _ => none
  size gone * size come ≤ PAIRS

/-- The rows of the comparison: the same line, a line with what became of it, a line only one side has. Which line became which is
looked for only between the lines that differ, and not where they are too many; there they stand in their order. -/
def rowsOf (old new : List Line) : List (Step Line) :=
  between (if fine old new then fun o n => (beside fitLine o n).2 else inOrder) (sameLines old new) [] []

/-! ## What is marked in a line -/

/-- The parts of one side of two lines, each with whether the other side does not have it. `best`: with the fewest marks; else the
whole stretch between what the lines begin and end with alike is marked. -/
def oldParts (best : Bool) (a b : Line) : List (Bool × String) := (together fitPart best a.parts b.parts).filterMap fun
  | .both x _ => some (false, x) | .old x => some (true, x) | .new _ => none
def newParts (best : Bool) (a b : Line) : List (Bool × String) := (together fitPart best a.parts b.parts).filterMap fun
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

def LEVEL : String := "文は同じですが、段（どこに掛かるか）が違います。"

/-- One row: a line that reads the same on both sides, once; or the old side and the new one. Where the sentence is the same, that is
said below it, so that nobody looks for a difference in it. -/
def rowEl (best : Bool) : Step Line → Node
  | .both a b => if a.text = b.text then el .div [headEl a.head, el .span [.text (String.join a.parts)] "rb"] "rl rsame" else
      let sides : H := [el .div [sideLine .del OLDSIGN (a.head != b.head) a (oldParts best a b)] "o",
        el .div [sideLine .ins NEWSIGN (a.head != b.head) b (newParts best a b)] "nw"]
      if a.parts = b.parts then el .div (sides ++ [el .p [.text LEVEL] "meta"]) "rpair level" else el .div sides "rpair"
  | .old a => el .div [el .div [loneLine .del OLDSIGN a] "o", el .div [] "non"] "rpair"
  | .new b => el .div [el .div [] "non", el .div [loneLine .ins NEWSIGN b] "nw"] "rpair"

def COARSE : String := "違いが多いため、変わった行は順に並べ、違いのある範囲をまとめて示しています。変わっていない所が範囲に含まれることや、対応しない行が並ぶことがあります。"

/-- The two readings as one text: what both have once, what differs side by side. -/
def readingDiff (old new : List Line) : Node :=
  let best := fine old new
  el .div (el .div ["− 比較対象（旧）　＋ 現在（新）"] "fh" :: (when (!best) [el .p [.text COARSE] "fh"] ++ (rowsOf old new).map (rowEl best))) "rdiff"

/-! ## What the comparison can tell -/

/-- What two readings tell of a difference: they differ, they are the same text, or they were not compared, and which is missing. -/
inductive Told where
  | differ (old new : List Line)
  | same
  | uncompared (old new : Bool)
  deriving DecidableEq

/-- Whether the readings show a difference. -/
def Told.shown : Told → Bool | .differ .. => true | _ => false

def told (old new : Option Reading) : Told :=
  match old.filter (·.read), new.filter (·.read) with
  | some o, some n => if o.text.map Line.text = n.text.map Line.text then .same else .differ o.text n.text
  | o, n => .uncompared o.isNone n.isNone

def UNSEEN : String := "この変更は、読み下しには現れません。"
def UNSEENSAME : String := "読み下しの文は比較対象と同じです。Lean の原文で確かめてください。"
def UNCOMPARED : String := "読み下しでは比べていません。この変更が読み下しに現れるかどうかは、分かりません。Lean の原文で確かめてください。"
def MAYBEUNSEEN : String := "読み下しに現れない違いが、ほかにもあり得ます。確かめるには、Lean の原文の違いも見てください。"
def WORDING : String := "Lean の文も、それが拠るもの（参照している定義、宣言された列、契約）も同じで、読み下しの言い回しだけが違います。"
def REREAD : String := "Lean の文は同じですが、読み下しが違います。言い回しだけの違いとは言えず、命題の言っていることが変わっている可能性があります。"

/-- One thing an unchanged proposition rests on that differs or could not be compared. -/
def underWord (u : Json) : String :=
  let names := J.strs (J.get u "names")
  (match J.s u "kind" with
    | "definitions" => "参照している定義"
    | "definitionsUnread" => "参照している定義（一部を読み取れず、比べられません）"
    | "inputSchemas" => "入力テーブルの宣言"
    | "outputColumns" => "仕様が述べる出力の列"
    | "externalContracts" => "外部の処理の契約"
    | "externalContractsUnread" => "外部の処理の契約（読み取れず、比べられません）"
    | k => k) ++ if names.isEmpty then "" else "（" ++ "、".intercalate names ++ "）"

/-- What of that differs, in words. -/
def underText : Option (List Json) → String
  | some us => "命題が拠りうるもののうち、比較対象と違うか、比べられないもの: " ++ "、".intercalate (us.map underWord) ++ "。"
  | none => "命題が拠るもの（参照している定義、宣言された列、契約）が同じかどうかは、データに無く、分かりません。"

/-- Why two readings were not compared. -/
def missingWhy (old new : Bool) : String :=
  if old && new then "理由: 比較対象の読み下しも、現在の読み下しもありません。" else if old then "理由: 比較対象の読み下しがありません。" else "理由: 現在の読み下しがありません。"

def wordingNote : Node := el .p [markSpan "wording", " ", .text WORDING]
def rereadNote (under : Option (List Json)) : Node := warn [.text REREAD, .text (underText under)]

/-- What the readings of a declaration tell. `changed`: its content differs. `under`: what a reading of the same content rests on and
differs; only where nothing does is a difference called one of the words. That a change does not show in the
readings is said only where they were compared; that there may be more than they show, wherever they show something. -/
def toldView (changed : Bool) (under : Option (List Json)) : Told → H
  | .differ o n => when (!changed) [if onlyWords under then wordingNote else rereadNote under] ++ [readingDiff o n] ++ when changed [meta' [.text MAYBEUNSEEN]]
  | .same => when changed [warn [.text UNSEEN, .text UNSEENSAME]]
  | .uncompared o n => when changed [warn [.text UNCOMPARED, .text (missingWhy o n)]]

end Flowtract.Viewer
