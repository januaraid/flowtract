import Verifier.Project
import Generator.Describe

/-!
# Requirement systems as an index of the catalog

A constant of type `List Flowtract.Spec.System` is read with the reader the verifier uses
(`Verifier.Project.readSystems`), so that the catalog shows the requirements a verification
reads, and is turned into entries of the index by the specification
(`Flowtract.Describe.Check.systemItems`).

The verifier does not certify the texts for people — the descriptions (`Flowtract.Describe`),
the titles, the purposes and the words of conditions (`Flowtract.Spec.System.withoutDisplay`).
The catalog reads them here, from the same term, **leniently**: a text that cannot be read —
one that is not written as a literal, for example a shared constant or a computed text — is
shown as not written and is reported as a description problem of its system, requirement or
condition (`Flowtract.Catalog.Unread`); the rest of the catalog is generated. Nothing is
evaluated.
-/

open Lean

namespace Generator.Structured

open Flowtract
open Flowtract.Catalog (Unread)
open Generator.Schemas (ctorApp list)

/-- A description read with its reader; the empty one and a record of why, where it cannot be
read. -/
def lenient {α : Type} (env : Environment) (reader : String → Expr → Except String α)
    (empty : α) (what kind : String) (subject : List String) (e : Expr) : α × List Unread :=
  match Generator.Describe.checked env reader what e with
  | .ok d => (d, [])
  | .error why => (empty, [⟨kind, subject, why⟩])

/-- The elements of a list literal, or none where it is not one (the verifier's reader has
then refused the system already). -/
def elems (e : Expr) : List Expr :=
  match list "" e with
  | .ok es => es
  | .error _ => []

/-- A title, a purpose or the words of a condition: the text where it is a text literal; the
empty text and a record of why otherwise. -/
def plain (field kind : String) (subject : List String) (e : Expr) : String × List Unread :=
  match Generator.Schemas.text "" e with
  | .ok t => (t, [])
  | .error _ =>
    ("", [⟨kind, subject, "the " ++ field ++ " is not written as a text literal (a shared constant or a computed text is not evaluated)"⟩])

/-- The descriptions of one condition, of one requirement and of one system, filled into what
the verifier's reader read. The subjects are those of `Flowtract.Describe.Check.ofItem`, without
the name of the index (added by the caller). -/
def condition (env : Environment) (what : String) (key : List String) (k : Nat)
    (c : Spec.Condition) (e : Expr) : Spec.Condition × List Unread :=
  match ctorApp e with
  | some (``Spec.Condition.mk, #[t, _, d]) =>
    let subject := key ++ [toString (k + 1)]
    let (text, ut) := plain "text of the condition" "condition" subject t
    let (desc, u) := lenient env Generator.Describe.conditionText {}
      (what ++ ": condition " ++ toString (k + 1)) "condition" subject d
    ({ c with text, description := desc }, ut ++ u)
  | _ => (c, [])

def requirement (env : Environment) (what target : String) (r : Spec.Requirement) (e : Expr) :
    Spec.Requirement × List Unread :=
  match ctorApp e with
  | some (``Spec.Requirement.mk, #[_, ti, pu, cs, d]) =>
    let what := what ++ ": requirement " ++ r.id
    let key := [target, r.id]
    let (title, ut) := plain "title" "requirement" key ti
    let (purpose, up) := plain "purpose" "requirement" key pu
    let (desc, u) := lenient env Generator.Describe.requirementText {} what "requirement" key d
    let u := ut ++ up ++ u
    let conds := ((r.conditions.zip (elems cs)).zipIdx).map fun ((c, ce), k) =>
      condition env what key k c ce
    ({ r with title, purpose, description := desc
              conditions := conds.map (·.1) ++ r.conditions.drop conds.length },
      u ++ conds.flatMap (·.2))
  | _ => (r, [])

def system (env : Environment) (what : String) (s : Spec.System) (e : Expr) :
    Spec.System × List Unread :=
  match ctorApp e with
  | some (``Spec.System.mk, #[_, ti, pu, rs, _, d]) =>
    let what := what ++ ": " ++ s.target
    let (title, ut) := plain "title" "target" [s.target] ti
    let (purpose, up) := plain "purpose" "target" [s.target] pu
    let (desc, u) := lenient env Generator.Describe.overviewText {} what "target" [s.target] d
    let u := ut ++ up ++ u
    let reqs := (s.requirements.zip (elems rs)).map fun (r, re) =>
      requirement env what s.target r re
    ({ s with title, purpose, description := desc
              requirements := reqs.map (·.1) ++ s.requirements.drop reqs.length },
      u ++ reqs.flatMap (·.2))
  | _ => (s, [])

/-- The requirement systems a constant holds, with their descriptions as far as they can be
read, and the descriptions that cannot; `none` for a constant of another type. -/
def systemsOf (env : Environment) (constant : Name) :
    Option (Except String (List Spec.System × List Unread)) := do
  let ci ← env.find? constant
  let t := ci.type
  if t.isAppOfArity ``List 1 && t.appArg!.isConstOf ``Flowtract.Spec.System then
    some do
      let ss ← Verifier.Project.readSystems env constant
      let es ← Verifier.Project.listConstant env Verifier.Project.systemTypes constant ``Spec.System
      let read := (ss.zip es).map fun (s, e) => system env constant.toString s e
      return (read.map (·.1) ++ ss.drop read.length, read.flatMap (·.2))
  else none

end Generator.Structured
