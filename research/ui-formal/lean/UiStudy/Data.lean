import Flowtract.Verify.Status

/-!
# The data the page is about

Requirements with their conditions and propositions, the outline of purposes, and what a saved result recorded. The
states shown are computed here by the definitions of the product (`Flowtract.Verify.Status`), not taken from the file.
-/

namespace UiStudy

open Flowtract Flowtract.Verify
open Flowtract.Verify.Status

/-- The three forms in which a proposition is read. -/
inductive Form where
  | reading | formula | source
  deriving DecidableEq, Repr

def Form.all : List Form := [.reading, .formula, .source]

structure PropData where
  id : String
  title : String
  reading : String
  formula : String
  source : String
  /-- What the saved result records about it. -/
  verdict : Option Status.Verdict

def PropData.form (p : PropData) : Form → String
  | .reading => p.reading
  | .formula => p.formula
  | .source => p.source

structure CondData where
  title : String
  scene : String
  /-- What narrows it: its premises, what it leaves out, why it is not formalized. -/
  limits : List String
  props : List PropData

structure ReqData where
  target : String
  id : String
  title : String
  conds : List CondData
  /-- How the saved result of its target corresponds to the present object; none: no saved result. -/
  corr : Option Verify.Saved.Correspondence

structure Data where
  title : String
  goals : List Catalog.Purpose
  reqs : List ReqData

/-- The mark of a condition for the present object: a state of proof only from a saved result that corresponds to it. -/
def condMark (corr : Option Verify.Saved.Correspondence) (c : CondData) : Mark :=
  if c.props = [] then .unformalized
  else match corr, c.props.mapM PropData.verdict with
    | some .corresponds, some vs => Mark.of (conditionStatus vs)
    | _, _ => .formalized

/-- What a saved result about another object, or one whose correspondence is not confirmed, recorded. -/
def condRecord (corr : Option Verify.Saved.Correspondence) (c : CondData) : Option Mark :=
  if c.props = [] then none
  else match corr with
    | none | some .corresponds => none
    | some _ => (c.props.mapM PropData.verdict).map fun vs => Mark.of (conditionStatus vs)

/-- The result of one proposition, for the present object only. -/
def propVerdict (corr : Option Verify.Saved.Correspondence) (p : PropData) : Option Status.Verdict :=
  match corr with
  | some .corresponds => p.verdict
  | _ => none

def ReqData.marks (r : ReqData) : List Mark := r.conds.map (condMark r.corr)

def ReqData.ref (r : ReqData) : Catalog.ItemRef := { target := r.target, id := r.id }

def Data.find (d : Data) (x : Catalog.ItemRef) : Option ReqData := d.reqs.find? (·.ref == x)

def Data.marksOf (d : Data) (x : Catalog.ItemRef) : List Mark := ((d.find x).map (·.marks)).getD []

/-- The conditions below a goal by mark, each requirement once (`goalBreakdown`, a definition of the product). -/
def Data.goalCount (d : Data) (id : String) : GoalBreakdown :=
  goalBreakdown d.marksOf (requirementsBelow d.goals id)

end UiStudy
