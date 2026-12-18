import Flowtract.Extract
import Flowtract.Describe.Doc
import Flowtract.Spec

/-!
# Flowtract.Describe.Check — display problems of a whole project, and requirement systems as catalog entries

`problems` lists the problems of how a project is described (`Describe.Fault`), each with
the thing it is about. It is a list of its own in the catalog data: it is not among the
diagnostics of the extraction, and nothing that decides about a proof reads it.

`systemItems` gives the requirement systems of a verification (`Flowtract.Spec.System`) as
entries of the requirement index, so that the catalog shows the same requirements a
verification reads. A condition without a proposition stays a condition without a
statement.
-/

namespace Flowtract.Describe.Check

open Flowtract.Catalog

/-- 意味: 書き方の問題 1 つと、それが何についてのものか（種類と、それを指す名前の並び）。

例: 種類「条件」、名前「requirements、（検証対象なし）、REQ-01、1」、問題「利用シーンの `who` が空」。 -/
structure Problem where
  /-- `project`, `target`, `goal`, `requirement`, `condition`, `declaration`. -/
  kind : String
  /-- A requirement: group, target, identifier; a condition: these and its position from 1. -/
  subject : List String
  fault : Fault
  deriving DecidableEq, Repr

/-- The problems of a requirement and of its conditions. The title of a requirement is
optional (`Flowtract.Spec.Requirement.title`), so a requirement without one has no problem
for that; the text of a condition is its name and must be written. -/
def ofItem (i : IndexItem) : List Problem :=
  let key := [i.group, i.target, i.id]
  (Ja.textFaults i.title "" i.description).map (⟨"requirement", key, ·⟩) ++
    i.parts.zipIdx.flatMap fun (p, k) =>
      (Ja.faultsOf p.title p.about p.description).map
        (⟨"condition", key ++ [toString (k + 1)], ·⟩)

/-- The names of the variables of a theorem or a definition: the binders of its type, at
any depth. `none`: for another kind of declaration nothing is said. -/
def variableNames (e : Entry) : Option (List String) :=
  match e.kind with
  | .thm | .defn => some (names e.type)
  | _ => none
where
  names : Tm → List String
    | .all x _ _ ty b => x :: (names ty ++ names b)
    | .lam x _ ty b => x :: (names ty ++ names b)
    | .bind x ty v b _ => x :: (names ty ++ names v ++ names b)
    | .app f a => names f ++ names a
    | .proj _ _ e => names e
    | .mdata _ e => names e
    | _ => []

def ofDecl (d : Decl) : List Problem :=
  if d.external || d.parent.isSome then [] else
    match d.entry.doc with
    | none => []
    | some doc =>
      (Doc.faults doc (variableNames d.entry)).map (⟨"declaration", [d.entry.name], ·⟩)

/-- **The display problems of a project.**

意味: プロジェクトの説明の、書き方の問題の一覧。表示の品質についてのもので、証明や検証の成否とは
関係が無い。 -/
def problems (x : Extraction) : List Problem :=
  (faults x.overview.sections).map (⟨"project", [], ·⟩) ++
    x.targets.flatMap (fun t =>
      (Ja.faultsOf t.name t.about t.description.sections).map (⟨"target", [t.name], ·⟩)) ++
    x.goals.flatMap (fun g =>
      (Ja.faultsOf g.title g.about g.description.sections).map (⟨"goal", [g.id], ·⟩)) ++
    x.index.flatMap ofItem ++ x.decls.flatMap ofDecl ++
    x.unread.map fun u => ⟨u.kind, u.subject, .unreadable u.why⟩

/-! ## Requirement systems -/

def kindWord : ObligationKind → String
  | .post => "post"
  | .success => "success"

/-- The names under which the assumptions of a system are listed with its requirements:
the fields of the types they are declared in. -/
def commonAssumptionsNote : String := "Flowtract.Spec.System.commonAssumptions"
def assumptionsNote : String := "Flowtract.Spec.Proposition.assumptions"

def conditionPart (c : Spec.Condition) : IndexPart :=
  { title := c.text, about := ""
    statements := c.propositions.map (·.statement.toString)
    description := c.description.sections
    propositions := c.propositions.map fun p =>
      ⟨p.id, kindWord p.kind, p.statement.toString, p.assumptions.map (·.toString)⟩ }

/-- The requirements of a requirement system as entries of the index, filed under its final
table. The title of a condition is its text.

意味: 検証の要件体系 1 つを、カタログの要件の索引の項目にしたもの。要件 1 つが項目 1 つになり、
その最終テーブルの下に並ぶ。条件の文がそのまま条件の題名になる。 -/
def systemItems (group : String) (s : Spec.System) : List IndexItem :=
  s.requirements.map fun r =>
    let parts := r.conditions.map conditionPart
    let own := (r.conditions.flatMap (·.propositions.flatMap (·.assumptions))).eraseDups
    { id := r.id, title := r.title, group, attributes := []
      statements := (parts.flatMap (·.statements)).eraseDups
      purpose := r.purpose, parts, target := s.target
      notes := (if s.commonAssumptions.isEmpty then [] else
          [(commonAssumptionsNote, s.commonAssumptions.map (·.toString))]) ++
        (if own.isEmpty then [] else [(assumptionsNote, own.map (·.toString))])
      description := r.description.sections }

/-- The final table of a requirement system as a described verification target. -/
def systemTarget (s : Spec.System) : TargetInfo :=
  { name := s.target, title := s.title, about := s.purpose, description := s.description }

/-- **カタログは、検証の要件体系のどの条件も落とさない。** 要件ごとに、条件が同じ順で並び、条件の文、
挙げた文の定数の名前、説明がそのまま入る。形式命題の無い条件は、文の無い条件として残る。

変数:
* `group` — 索引の名前。例: `requirements`
* `s` — 要件体系。例: `mart.valid_orders` の要件体系 -/
theorem systemItems_conditions (group : String) (s : Spec.System) :
    (systemItems group s).map (fun i =>
        (i.target, i.id, i.parts.map fun p => (p.title, p.statements, p.description))) =
      s.requirements.map (fun r =>
        (s.target, r.id, r.conditions.map fun c =>
          (c.text, c.propositions.map (·.statement.toString), c.description.sections))) := by
  simp [systemItems, conditionPart, Function.comp_def]

end Flowtract.Describe.Check
