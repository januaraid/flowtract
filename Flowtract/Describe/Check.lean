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

/-- 意味: 作成者の要件または命題が、正常実行のために予約された識別子を使っているという問題。Flowtract が加えた
要件には無い。 -/
def reserved (i : IndexItem) : List Problem :=
  if i.attributes.contains addedByFlowtract then [] else
    let key := [i.group, i.target, i.id]
    (if i.id == Spec.normalExecutionId then [⟨"requirement", key, .reservedIdentifier i.id⟩] else []) ++
      i.parts.zipIdx.flatMap fun (p, k) => (p.propositions.filter (·.id == Spec.normalExecutionId)).map
        fun q => ⟨"condition", key ++ [toString (k + 1)], .reservedIdentifier q.id⟩

/-- The problems of a requirement and of its conditions. The title of a requirement is
optional (`Flowtract.Spec.Requirement.title`), so a requirement without one has no problem
for that; the text of a condition is its name and must be written. -/
def ofItem (i : IndexItem) : List Problem :=
  let key := [i.group, i.target, i.id]
  reserved i ++ (Ja.textFaults i.title "" i.description).map (⟨"requirement", key, ·⟩) ++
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

/-- **The requirements of a system as they are shown**: those of the author, and after them the one
Flowtract adds, each with whether Flowtract added it. This is told by where a requirement comes
from, never by its identifier: what an author wrote is shown as the author's, also under the
reserved identifier.

意味: 要件体系のうち、カタログに並べる要件。作成者の要件に続けて、Flowtract が加える要件。それぞれに、
Flowtract が加えたものかどうかが付く。識別子では見分けない。 -/
def shownRequirements (s : Spec.System) : List (Bool × Spec.Requirement) :=
  s.requirements.map (false, ·) ++ [(true, s.commonRequirement)]

theorem shownRequirements_all (s : Spec.System) :
    (shownRequirements s).map (·.2) = s.allRequirements := by
  simp [shownRequirements, Spec.System.allRequirements, Function.comp_def]

/-- The constant shown as the content of a proposition: its statement, and for the proposition of
normal execution that Flowtract adds (`added`), which reads no statement of the author, the
definition of its goal.

意味: 命題の内容として示す定数の名前。作成者の命題なら要件の文、Flowtract が加えた正常実行の命題なら
証明目標の定義（`Spec.normalExecutionGoal`）。 -/
def shownStatement (added : Bool) (p : Spec.Proposition) : String :=
  if added then Spec.normalExecutionGoal.toString else p.statement.toString

/-- What the catalog holds of a proposition of a requirement system. -/
def propositionInfo (added : Bool) (p : Spec.Proposition) : PropositionInfo :=
  ⟨p.id, kindWord p.kind, shownStatement added p, p.assumptions.map (·.toString)⟩

def conditionPart (added : Bool) (c : Spec.Condition) : IndexPart :=
  { title := c.text, about := ""
    statements := c.propositions.map (shownStatement added)
    description := c.description.sections
    propositions := c.propositions.map (propositionInfo added) }

/-- The requirements of a requirement system as entries of the index, filed under its final
table, the common requirement of normal execution after those of the author. The common
requirement carries the attribute `addedByFlowtract`, by which a display marks it and by which it
is kept out of the purposes of the author. The title of a condition is its text.

意味: 検証の要件体系 1 つを、カタログの要件の索引の項目にしたもの。要件 1 つが項目 1 つになり、
その最終テーブルの下に並ぶ。作成者の要件に続けて、Flowtract が加える共通の要件（正常実行）が並び、
それには「Flowtract が加えた」という属性が付く。条件の文がそのまま条件の題名になる。 -/
def systemItems (group : String) (s : Spec.System) : List IndexItem :=
  (shownRequirements s).map fun (added, r) =>
    let parts := r.conditions.map (conditionPart added)
    let own := (r.conditions.flatMap (·.propositions.flatMap (·.assumptions))).eraseDups
    { id := r.id, title := r.title, group
      attributes := if added then [addedByFlowtract] else []
      statements := (parts.flatMap (·.statements)).eraseDups
      purpose := r.purpose, parts, target := s.target
      notes := (if s.commonAssumptions.isEmpty then [] else
          [(commonAssumptionsNote, s.commonAssumptions.map (·.toString))]) ++
        (if own.isEmpty then [] else [(assumptionsNote, own.map (·.toString))])
      description := r.description.sections
      premises := (s.commonAssumptions ++ own).map (·.toString)
      commonPremises := s.commonAssumptions.map (·.toString) }

/-- The final table of a requirement system as a described verification target. -/
def systemTarget (s : Spec.System) : TargetInfo :=
  { name := s.target, title := s.title, about := s.purpose, description := s.description }

/-- 題名: 要件体系から作る索引は、作成者の要件と正常実行の要件の条件を、書かれた順に、文・命題・説明とともに過不足なく持つ

**カタログは、検証の要件体系のどの条件も落とさない。** 作成者の要件に続けて Flowtract が加える正常実行の
要件が並び、要件ごとに、条件が同じ順で並び、条件の文、命題の内容として示す定数の名前（`shownStatement`）、
説明がそのまま入る。形式命題の無い条件は、文の無い条件として残る。

変数:
* `group` — 索引の名前。例: `requirements`
* `s` — 要件体系。例: `mart.valid_orders` の要件体系 -/
theorem systemItems_conditions (group : String) (s : Spec.System) :
    (systemItems group s).map (fun i =>
        (i.target, i.id, i.parts.map fun p => (p.title, p.statements, p.description))) =
      (shownRequirements s).map (fun (added, r) =>
        (s.target, r.id, r.conditions.map fun c =>
          (c.text, c.propositions.map (fun q => (propositionInfo added q).statement),
            c.description.sections))) := by
  simp [systemItems, conditionPart, propositionInfo, Function.comp_def]

/-- 題名: 一覧には、どの要件体系についても正常実行の要件が、Flowtract が加えたという属性とともに入り、作成者の要件には、識別子が何であっても、その属性は付かない

**The requirement of normal execution is listed with its mark, and no requirement of the author
carries it**, whatever identifier the author gave it.

**一覧には、どの要件体系についても正常実行の要件が、Flowtract が加えたという属性とともに入る。** 属性が
付くのは、Flowtract が加えた要件の項目だけで、ほかの項目は、どれも作成者の要件のものである。作成者が、予約された
識別子を使っても、Flowtract が加えた要件としては示さない。

変数:
* `group` — 索引の名前。例: `requirements`
* `s` — 要件体系。例: `mart.valid_orders` の要件体系
* `i` — 一覧の項目 -/
theorem systemItems_common (group : String) (s : Spec.System) :
    (∃ i ∈ systemItems group s, i.id = Spec.normalExecutionId ∧ i.target = s.target ∧
        addedByFlowtract ∈ i.attributes) ∧
      ∀ i ∈ systemItems group s,
        (addedByFlowtract ∈ i.attributes ∧ i.title = s.commonRequirement.title) ∨
          (addedByFlowtract ∉ i.attributes ∧ ∃ r ∈ s.requirements, r.id = i.id ∧ r.title = i.title) := by
  constructor
  · refine ⟨_, List.mem_map.2 ⟨(true, s.commonRequirement), List.mem_append_right _ (by simp), rfl⟩, ?_⟩
    simp [Spec.System.commonRequirement]
  · intro i hi
    obtain ⟨⟨a, r⟩, hr', rfl⟩ := List.mem_map.1 hi
    rcases List.mem_append.1 hr' with h' | h'
    · obtain ⟨r', hr, he⟩ := List.mem_map.1 h'
      cases he
      exact .inr ⟨by simp, r, hr, rfl, rfl⟩
    · cases List.mem_singleton.1 h'
      exact .inl ⟨by simp, rfl⟩

/-- 題名: 要件体系から作る索引のどの項目も、要件体系の共通の前提と、その項目の命題に置いた前提を、すべて前提として持つ

**比較で前提を見落とさない。** 項目の前提は、比較で、文と同じように違いを調べられる。

変数:
* `group` — 索引の名前。例: `requirements`
* `s` — 要件体系。例: `mart.valid_orders` の要件体系
* `i` — その要件 1 つについての項目。例: `R-01` の項目
* `a` — 共通の前提。例: `Shop.ordersUnique`
* `p` — 項目の条件。例: 「金額は正である」
* `q` — 条件の命題。例: `R-01.positive`
* `n` — 命題だけに置いた前提の名前。例: `Shop.ordersLarge` -/
theorem systemItems_premises (group : String) (s : Spec.System) (i : IndexItem)
    (hi : i ∈ systemItems group s) :
    i.commonPremises = s.commonAssumptions.map (·.toString) ∧
      (∀ a ∈ s.commonAssumptions, a.toString ∈ i.premises) ∧
      ∀ p ∈ i.parts, ∀ q ∈ p.propositions, ∀ n ∈ q.assumptions, n ∈ i.premises := by
  obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.1 hi
  refine ⟨rfl, fun a ha => List.mem_map.2 ⟨a, List.mem_append_left _ ha, rfl⟩, fun p hp q hq n hn => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
  refine List.mem_map.2 ⟨a, List.mem_append_right _ (List.mem_eraseDups.2 ?_), rfl⟩
  exact List.mem_flatMap.2 ⟨c, hc, List.mem_flatMap.2 ⟨sp, hsp, ha⟩⟩

/-- 題名: 命題の種類（事後条件・成功）は、カタログに示す語で見分けられる -/
theorem kindWord_injective : ∀ k l : ObligationKind, kindWord k = kindWord l → k = l := by
  intro k l; cases k <;> cases l <;> decide

/-- 意味: 要件のページの注記のうち、要件体系の全体に置いた共通の前提の名前。 -/
def shownCommonAssumptions (g : GeneralItem) : List String :=
  (g.notes.filter (·.1 == commonAssumptionsNote)).flatMap (·.2)

/-- 題名: 要件体系のどの要件のページも、その条件・命題・命題ごとの前提・共通の前提を、書かれた順に過不足なく持つ

**要件体系の要件（作成者の要件と、Flowtract が加える正常実行の要件）は、命題と前提つきで、過不足なく
表示モデルに入る。** ページは、条件ごとに、その文、説明、
形式命題（識別子、種類、内容として示す定数の名前、その命題だけに置く前提の名前）を、書かれた順に、ちょうどそれだけ
持つ。共通の前提も、書かれた順に、ちょうどそれだけが載る。形式命題の無い条件は、命題の無い条件として残る。

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `x` — 抽出結果。例: `mart.valid_orders` の要件体系を持つプロジェクトの抽出結果
* `b` — 比較の相手として指定された 2 つ目の抽出結果（指定が無ければ「無し」）。例: 以前の時点の抽出結果
* `group` — 索引の名前。例: `requirements`
* `s` — 要件体系。例: `mart.valid_orders` の要件体系
* `added` — その要件を Flowtract が加えたか
* `r` — その要件。例: `R-01`
* `j` — 要件体系から作った索引の項目。例: `R-01` の項目
* `g` — その要件のページ。例: `R-01` のページ
* `p` — ページの条件。例: 「金額は正である」
* `c` — 要件体系の条件。例: 「金額は正である」 -/
theorem system_shown (limit : Nat) (x : Extraction) (b : Option Extraction) (group : String)
    (s : Spec.System) (hs : ∀ j ∈ systemItems group s, j ∈ x.index)
    (added : Bool) (r : Spec.Requirement) (hr : (added, r) ∈ shownRequirements s) :
    ∃ g ∈ (display limit x b).catalog.general,
      g.item.target = s.target ∧ g.item.id = r.id ∧ g.item.title = r.title ∧
      g.item.parts.map (fun p => (p.title, p.description, p.propositions)) =
        r.conditions.map (fun c =>
          (c.text, c.description.sections, c.propositions.map (propositionInfo added))) ∧
      shownCommonAssumptions g.item = s.commonAssumptions.map (·.toString) := by
  obtain ⟨j, hj, ht, hid, hti, hp, hn⟩ : ∃ j ∈ systemItems group s,
      j.target = s.target ∧ j.id = r.id ∧ j.title = r.title ∧
      j.parts.map (fun p => (p.title, p.description, p.propositions)) =
        r.conditions.map (fun c =>
          (c.text, c.description.sections, c.propositions.map (propositionInfo added))) ∧
      (j.notes.filter (·.1 == commonAssumptionsNote)).flatMap (·.2) =
        s.commonAssumptions.map (·.toString) := by
    refine ⟨_, List.mem_map.2 ⟨(added, r), hr, rfl⟩, rfl, rfl, rfl, ?_, ?_⟩
    · simp [conditionPart, Function.comp_def]
    · have hne : (assumptionsNote == commonAssumptionsNote) = false := by decide
      simp only [List.filter_append, List.flatMap_append]
      split <;> rename_i h1 <;> split <;> simp_all
  obtain ⟨g, hg, hitem, _⟩ := display_general limit x b j (hs j hj)
  refine ⟨g, hg, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hitem]
  · exact ht
  · exact hid
  · exact hti
  · rw [← hp]; simp [generalOf, Function.comp_def]
  · exact hn

end Flowtract.Describe.Check
