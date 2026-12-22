import Flowtract.Assess.Diagnosis

/-!
# Flowtract.Assess.Defects — a project with a node that is not in order

`read`, `translate` and `verify` refuse an artifact in which one node is not in order: a table
without SQL, a dependency on something the project does not have, a name used twice, a cycle. A
diagnosis goes on: the nodes with a defect, and the nodes that depend on them, are set apart and
reported as **defective input**; the rest is diagnosed as if they were not there.

What a defect is, is not decided here: it is what `Adapter.problems` finds, and what is left has to
pass the same check (`Flowtract.Assess.begin`). A node that was set apart is never within the range
(`defective_not_inRange`), and no node of the artifact is dropped (`split_complete`).
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Content RawNode AdapterError)

/-- 意味: `next` をたどって着ける名前の集まり。`fuel` は残りの段数で、たどる矢印の数があれば足りる。 -/
def reachable (next : String → List String) : (fuel : Nat) → List String → Std.HashSet String → Std.HashSet String
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, x :: rest, seen =>
    if seen.contains x then reachable next fuel rest seen
    else reachable next fuel (next x ++ rest) (seen.insert x)

/-- 意味: 欠陥 1 つ。どの種類かと、その内容を述べた文。 -/
abbrev Defect := Matter × String

/-- A content divided into what can be diagnosed and what cannot.

意味: 読み取った内容を、欠陥の無い部分と、欠陥のあるノード（とそれに依存するノード）に分けたもの。 -/
structure Split where
  healthy : Content
  /-- One entry per name, with at least one defect. -/
  defective : List (RawNode × Defect × List Defect)

/-- 意味: 欠陥が、どのノードの、どの種類のものか。循環は、ノードごとに別に調べる。 -/
def ofProblem (p : AdapterError) : Option (String × Defect) :=
  match p with
  | .missingCompiledSql n => some (n, .missingSql, p.describe)
  | .duplicateNode n => some (n, .duplicateNode, p.describe)
  | .danglingDependency n _ => some (n, .undeclaredDependency, p.describe)
  | .sourceIsNode n => some (n, .nodeAndSource, p.describe)
  | .missingIncrementalDeclaration n | .missingIncrementalQuery n | .incrementalOnOtherKind n =>
    some (n, .updateDeclaration, p.describe)
  | .noDependencyOrder _ => none

/-- 意味: SQL が空か空白だけのノードの欠陥。`read` は、そのようなノードが 1 つでもあれば成果物の全体を断る。 -/
def emptySql (e : Content) : List (String × Defect) :=
  e.nodes.filterMap fun n =>
    if (NodeSort.of n.kind).buildsRelation && (partsOf n).any (Adapter.blank ·.2) then
      some (n.name, .missingSql, "node " ++ n.name ++ " has an empty query")
    else none

/-- 意味: 成果物が使えない理由のうち、SQL の空のノード（`emptySql`）についてのもの。文は、読み取りの規則が
書くもの（`Dataform.blankSql`、`Dbt.blankCode`）をそのまま使う。 -/
def emptySqlMessages (i : Adapter.ReadInput) : List String :=
  i.artifacts.flatMap fun a =>
    if a.kind == "file" then
      (a.files.filterMap (·.json)).flatMap fun j => (Adapter.Dataform.entries j "tables").flatMap fun t =>
        Adapter.Dataform.blankSql t "query" ++ Adapter.Dataform.blankSql t "incrementalQuery"
    else
      let c := Adapter.compiledOf a
      (c.manifest.map fun m => (Adapter.Dbt.entries m "nodes").flatMap (Adapter.Dbt.blankCode c.label)).getD []

/-- 意味: ノードごとの、見つかった欠陥の表。 -/
def defectsOf (found : List (String × Defect)) : Std.HashMap String (List Defect) :=
  found.foldl (fun h x => if (h.getD x.1 []).contains x.2 then h else h.insert x.1 (h.getD x.1 [] ++ [x.2])) ∅

/-- 意味: 欠陥 `found` のあるノードと、それに依存するノードを除いた残り。欠陥のあるノードを除いた内容を
依存の順に並べ（`Adapter.orderCandidate`）、並べられたノードだけを残す。並べられないノードは、欠陥のある
ノードに依存するか、循環の上にある。 -/
def healthyPart (e : Content) (found : List (String × Defect)) : Content :=
  let direct := defectsOf found
  let names := Lookup.setOf e.names
  let sound : Content :=
    { nodes := e.nodes.filter fun n => !direct.contains n.name
      sources := e.sources.filter fun s => !names.contains s }
  let placed := Lookup.setOf (Adapter.orderCandidate sound)
  { sound with nodes := sound.nodes.filter fun n => placed.contains n.name }

/-- 意味: 残り `healthy` に入らないノードを、その欠陥とともに並べたもの。どの名前も 1 度だけ。 -/
def defectivePart (e : Content) (found : List (String × Defect)) (healthy : Content) :
    List (RawNode × Defect × List Defect) :=
  let direct := defectsOf found
  let names := Lookup.setOf e.names
  let good := Lookup.setOf healthy.names
  let map := Lookup.byName (fun n : RawNode => n.name) e.nodes
  let deps (x : String) : List String := ((map[x]?).map (·.declaredDeps)).getD []
  let bad (x : String) : Bool := names.contains x && !good.contains x
  let next (x : String) : List String := (deps x).filter bad
  let fuel := (e.nodes.map fun n => n.declaredDeps.length + 1).sum + 1
  let defects (n : RawNode) : Defect × List Defect :=
    let below := reachable next fuel (next n.name) ∅
    let cycle : List Defect :=
      if (deps n.name).contains n.name then [(.dependencyCycle, "node " ++ n.name ++ " declares a dependency on itself")]
      else if below.contains n.name then
        [(.dependencyCycle, "node " ++ n.name ++ " depends on itself through " ++
          ", ".intercalate ((next n.name).filter fun d => (reachable next fuel [d] ∅).contains n.name))]
      else []
    let upstream := (next n.name).eraseDups.filter fun d =>
      d != n.name && !(below.contains n.name && (reachable next fuel [d] ∅).contains n.name)
    let found := direct.getD n.name [] ++ cycle ++ upstream.map fun d =>
      (.defectiveDependency, "node " ++ n.name ++ " depends on " ++ d ++ ", which has a defect in the artifact or depends on such a node")
    match found with
    | d :: ds => (d, ds)
    | [] => ((.defectiveDependency, "node " ++ n.name ++ " could not be ordered by its dependencies"), [])
  ((Adapter.Content.names e).eraseDups.filter fun x => !good.contains x).filterMap fun x =>
      (map[x]?).map fun n => (n, defects n)

/-- 意味: 内容を分ける。欠陥が無ければ、内容はそのまま。 -/
def split (e : Content) : Split :=
  match (Adapter.problems e).filterMap ofProblem ++ emptySql e, Adapter.problems e with
  | [], [] => ⟨e, []⟩
  | found, _ => ⟨healthyPart e found, defectivePart e found (healthyPart e found)⟩

/-- 題名: 欠陥が無ければ、内容はそのまま診断される -/
theorem split_clean {e : Content} (h : Adapter.problems e = []) (hs : emptySql e = []) : split e = ⟨e, []⟩ := by
  unfold split
  rw [h, hs]
  rfl

theorem defectivePart_complete (e : Content) (found : List (String × Defect)) (healthy : Content) (n : RawNode)
    (hn : n ∈ e.nodes) (h : n.name ∉ healthy.names) :
    n.name ∈ (defectivePart e found healthy).map (·.1.name) := by
  unfold defectivePart
  dsimp only
  cases hf : (Lookup.byName (fun n : RawNode => n.name) e.nodes)[n.name]? with
  | none =>
    rw [Lookup.byName_get] at hf
    have := List.find?_eq_none.1 hf n hn
    simp at this
  | some m =>
    have hm := hf
    rw [Lookup.byName_get] at hm
    have hname : m.name = n.name := by simpa using List.find?_some hm
    refine List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨n.name, List.mem_filter.2
      ⟨List.mem_eraseDups.2 (List.mem_map_of_mem hn), ?_⟩, by rw [hf]; rfl⟩, hname⟩
    rw [Lookup.setOf_contains, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
    exact h

/-- 題名: 成果物のどのノードも、診断されるか、欠陥のあるノードとして挙げられる

**No node of the artifact is dropped** when the defective ones are set apart.

変数:
* `e` — 読み取った内容
* `n` — そのノードの一つ -/
theorem split_complete (e : Content) (n : RawNode) (hn : n ∈ e.nodes) :
    n.name ∈ (split e).healthy.names ∨ n.name ∈ (split e).defective.map (·.1.name) := by
  unfold split
  split
  · exact Or.inl (List.mem_map_of_mem hn)
  · generalize (Adapter.problems e).filterMap ofProblem ++ emptySql e = found
    by_cases h : n.name ∈ (healthyPart e found).names
    · exact Or.inl h
    · exact Or.inr (defectivePart_complete e found _ n hn h)

/-! ## The report of a node with a defect -/

/-- 意味: 欠陥のあるノードの診断。クエリは解析器に渡さず、字面から分かることと、成果物の記載から分かる
妨げだけを挙げる。 -/
def defectiveReport (metadata : Std.HashMap String Schema.Table) (x : RawNode × Defect × List Defect) : NodeReport :=
  let n := x.1
  let own := (x.2.1 :: x.2.2).map fun d =>
    (⟨.matter d.1, none, .artifact, d.2 ++ "; the queries of this node were not analysed"⟩ : Obstacle)
  let parts := (partsOf n).map fun q => unanalysed q.1 q.2 [] []
  { name := n.name, sort := NodeSort.of n.kind, kind := Adapter.kindName n.kind, deps := n.declaredDeps, parts
    own := own ++ ((artifactObstacles n).filter fun o => !own.any (·.feature == o.feature)) ++ viewUnchecked n parts
    table := metadata[n.name]? }

/-- 題名: 欠陥のあるノードは、必ず妨げを持ち、「範囲内」とは区分されない -/
theorem defective_not_inRange (metadata : Std.HashMap String Schema.Table) (x : RawNode × Defect × List Defect) :
    (defectiveReport metadata x).obstacles ≠ [] ∧ .inRange ∉ (defectiveReport metadata x).classes := by
  have h : (defectiveReport metadata x).obstacles ≠ [] := by
    unfold defectiveReport NodeReport.obstacles
    simp
  exact ⟨h, fun hi => h ((inRange_iff _ _).1 hi).2⟩

end Flowtract.Assess
