import Flowtract.Assess.Diagnosis

/-!
# Flowtract.Assess.Defects — a project with a node that is not in order

`read`, `translate` and `verify` refuse an artifact in which one node is not in order: a table
without SQL, a dependency on something the project does not have, a name used twice, a cycle. A
diagnosis goes on: the nodes with a defect, and the nodes that depend on them, are set apart and
reported as **defective input**; the rest is diagnosed as if they were not there.

What a defect is, is not decided here: it is what `Adapter.problems` finds, and what is left has to
pass the same check (`Flowtract.Assess.begin`). A node that was set apart is never within the range
(`defective_not_inRange`), has a defect or reaches one (`split_blame`), and no node of the artifact is
dropped (`split_complete`).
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
    if Adapter.supportedNodeKind n.kind && (partsOf n).any (Adapter.blank ·.2) then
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

/-- 意味: 内容に見つかった欠陥の一覧。`read` の規則が見つけるもの（循環を除く）と、空の SQL。 -/
def foundIn (e : Content) : List (String × Defect) := (Adapter.problems e).filterMap ofProblem ++ emptySql e

/-- 意味: 内容を分ける。欠陥が無ければ、内容はそのまま。 -/
def split (e : Content) : Split :=
  match foundIn e, Adapter.problems e with
  | [], [] => ⟨e, []⟩
  | found, _ => ⟨healthyPart e found, defectivePart e found (healthyPart e found)⟩

/-- 題名: 欠陥が無ければ、内容はそのまま診断される -/
theorem split_clean {e : Content} (h : Adapter.problems e = []) (hs : emptySql e = []) : split e = ⟨e, []⟩ := by
  unfold split foundIn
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
  · generalize foundIn e = found
    by_cases h : n.name ∈ (healthyPart e found).names
    · exact Or.inl h
    · exact Or.inr (defectivePart_complete e found _ n hn h)

/-! ## Who is blamed

A node is set apart for a reason: it has a defect, it lies on a cycle, or it depends on such a node. -/

/-- 意味: ノード `x` が、ノード `d` への依存を宣言していること。 -/
def DependsOn (e : Content) (x d : String) : Prop :=
  d ∈ e.names ∧ ∃ n ∈ e.nodes, n.name = x ∧ d ∈ n.declaredDeps

/-- 意味: ノード `x` に欠陥があるか、`x` が依存の循環の上にあるか、そのようなノードに `x` が依存していること。 -/
inductive Blamed (e : Content) (found : List (String × Defect)) : String → Prop where
  | own {x : String} (d : Defect) (h : (x, d) ∈ found) : Blamed e found x
  | cycle {x : String} (h : Relation.TransGen (DependsOn e) x x) : Blamed e found x
  | dependent {x d : String} (h : DependsOn e x d) (hd : Blamed e found d) : Blamed e found x

private def place (e : Content) (acc : List String) (n : RawNode) : List String :=
  if !acc.contains n.name && n.declaredDeps.all (fun d => acc.contains d || e.external d)
  then acc ++ [n.name] else acc

private theorem orderPass_eq (e : Content) (placed : List String) :
    Adapter.orderPass e placed = e.nodes.foldl (place e) placed := rfl

private theorem place_length (e : Content) : ∀ (l : List RawNode) (acc : List String),
    acc.length ≤ (l.foldl (place e) acc).length
  | [], _ => Nat.le_refl _
  | n :: l, acc => by
    refine Nat.le_trans ?_ (place_length e l (place e acc n))
    unfold place
    split
    · simp
    · exact Nat.le_refl _

private theorem place_closed (e : Content) : ∀ (l : List RawNode) (acc : List String),
    (l.foldl (place e) acc).length = acc.length → ∀ n ∈ l,
      n.name ∈ acc ∨ ∃ d ∈ n.declaredDeps, d ∉ acc ∧ e.external d = false
  | [], _, _, n, hn => by cases hn
  | m :: l, acc, h, n, hn => by
    have hl : (l.foldl (place e) (place e acc m)).length = acc.length := h
    have hm : ¬ (!acc.contains m.name && m.declaredDeps.all (fun d => acc.contains d || e.external d)) = true := by
      intro hc
      have h1 := place_length e l (place e acc m)
      rw [hl] at h1
      unfold place at h1
      rw [ite_eq_left hc] at h1
      simp at h1
      omega
    have hp : place e acc m = acc := by unfold place; rw [ite_eq_right hm]
    rcases List.mem_cons.1 hn with rfl | hn
    · by_cases hin : n.name ∈ acc
      · exact Or.inl hin
      · refine Or.inr ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, not_and, Classical.not_forall] at hm
        obtain ⟨d, hd, hx⟩ := hm (by rw [← Bool.not_eq_true, List.contains_iff_mem]; exact hin)
        rw [Bool.or_eq_true, not_or, List.contains_iff_mem, Bool.not_eq_true] at hx
        exact ⟨d, hd, hx⟩
    · rw [hp] at hl
      exact place_closed e l acc hl n hn

private theorem place_names (e : Content) : ∀ (l : List RawNode) (acc : List String),
    (∀ n ∈ l, n ∈ e.nodes) → acc.Nodup → (∀ x ∈ acc, x ∈ e.names) →
      (l.foldl (place e) acc).Nodup ∧ ∀ x ∈ l.foldl (place e) acc, x ∈ e.names
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | n :: l, acc, hl, h1, h2 => by
    refine place_names e l (place e acc n) (fun m hm => hl m (List.mem_cons_of_mem _ hm)) ?_ ?_
    · unfold place
      split
      · rename_i hc
        rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hc
        rw [List.nodup_append]
        refine ⟨h1, by simp, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        exact hc.1 (hb ▸ hab ▸ ha)
      · exact h1
    · intro x hx
      unfold place at hx
      split at hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact h2 x hx
        · rw [List.mem_singleton.1 hx]
          exact List.mem_map_of_mem (hl n List.mem_cons_self)
      · exact h2 x hx

private theorem length_le_of_nodup : ∀ {S l : List String}, S.Nodup → (∀ x ∈ S, x ∈ l) → S.length ≤ l.length
  | [], _, _, _ => Nat.zero_le _
  | a :: S, l, h1, h2 => by
    rw [List.nodup_cons] at h1
    have ha := h2 a List.mem_cons_self
    have h := length_le_of_nodup h1.2 (l := l.erase a) fun x hx =>
      (List.mem_erase_of_ne (fun h : x = a => h1.1 (h ▸ hx))).2 (h2 x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem ha] at h
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem names_bound {e : Content} {S : List String} (h1 : S.Nodup) (h2 : ∀ x ∈ S, x ∈ e.names) :
    S.length ≤ e.nodes.length := by
  have := length_le_of_nodup h1 h2
  rwa [Content.names, List.length_map] at this

private theorem loop_closed (e : Content) : ∀ (fuel : Nat) (placed : List String), placed.Nodup →
    (∀ x ∈ placed, x ∈ e.names) → e.nodes.length ≤ fuel + placed.length → ∀ n ∈ e.nodes,
      n.name ∈ Adapter.orderLoop e fuel placed ∨
        ∃ d ∈ n.declaredDeps, d ∉ Adapter.orderLoop e fuel placed ∧ e.external d = false
  | 0, placed, h1, h2, hf => by
    have h := place_names e e.nodes placed (fun _ h => h) h1 h2
    have hb := names_bound h.1 h.2
    have hl := place_length e e.nodes placed
    exact place_closed e e.nodes placed (by omega)
  | fuel + 1, placed, h1, h2, hf => by
    have h := place_names e e.nodes placed (fun _ h => h) h1 h2
    unfold Adapter.orderLoop
    dsimp only
    rw [orderPass_eq]
    split
    · rename_i he
      exact place_closed e e.nodes placed he
    · rename_i he
      have hl := place_length e e.nodes placed
      exact loop_closed e fuel _ h.1 h.2 (by omega)

/-- 題名: 依存の順に並べられなかったノードには、並べられなかった依存先が必ずある -/
theorem order_stuck (e : Content) (n : RawNode) (hn : n ∈ e.nodes) (h : n.name ∉ Adapter.orderCandidate e) :
    ∃ d ∈ n.declaredDeps, d ∉ Adapter.orderCandidate e ∧ e.external d = false :=
  (loop_closed e e.nodes.length [] List.nodup_nil (fun _ h => by cases h) (by simp) n hn).resolve_left h

theorem defectsOf_contains (found : List (String × Defect)) (x : String) :
    (defectsOf found).contains x = true ↔ ∃ d, (x, d) ∈ found := by
  have key : ∀ (l : List (String × Defect)) (h : Std.HashMap String (List Defect)),
      (l.foldl (fun h x => if (h.getD x.1 []).contains x.2 then h else h.insert x.1 (h.getD x.1 [] ++ [x.2])) h).contains x
        = true ↔ h.contains x = true ∨ ∃ d, (x, d) ∈ l := by
    intro l
    induction l with
    | nil => intro h; simp
    | cons a l ih =>
      intro h
      rw [List.foldl_cons, ih]
      have ha : (if (h.getD a.1 []).contains a.2 then h else h.insert a.1 (h.getD a.1 [] ++ [a.2])).contains x = true ↔
          h.contains x = true ∨ a.1 = x := by
        split
        · rename_i hc
          refine ⟨Or.inl, fun hx => hx.elim id fun hx => ?_⟩
          subst hx
          cases hk : h.contains a.1 with
          | true => rfl
          | false => rw [Std.HashMap.getD_eq_fallback_of_contains_eq_false hk] at hc; simp at hc
        · rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq]
          exact Or.comm
      rw [ha, or_assoc]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro (rfl | ⟨d, hd⟩)
        · exact ⟨a.2, List.mem_cons_self⟩
        · exact ⟨d, List.mem_cons_of_mem _ hd⟩
      · rintro ⟨d, hd⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Or.inl rfl
        · exact Or.inr ⟨d, hd⟩
  unfold defectsOf
  rw [key]
  simp

/-- A node that is left out has a defect or a dependency that is left out too. -/
theorem left_out_step (e : Content) (x : String) (hx : x ∈ e.names) (h : x ∉ (healthyPart e (foundIn e)).names) :
    (∃ d, (x, d) ∈ foundIn e) ∨ ∃ d, DependsOn e x d ∧ d ∉ (healthyPart e (foundIn e)).names := by
  by_cases hd : ∃ d, (x, d) ∈ foundIn e
  · exact Or.inl hd
  refine Or.inr ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  have hdirect : (defectsOf (foundIn e)).contains n.name = false := by
    rw [← Bool.not_eq_true, defectsOf_contains]; exact hd
  let sound : Content :=
    { nodes := e.nodes.filter fun n => !(defectsOf (foundIn e)).contains n.name
      sources := e.sources.filter fun s => !(Lookup.setOf e.names).contains s }
  have hmem (m : RawNode) : m ∈ (healthyPart e (foundIn e)).nodes ↔
      m ∈ sound.nodes ∧ m.name ∈ Adapter.orderCandidate sound := by
    show m ∈ sound.nodes.filter _ ↔ _
    rw [List.mem_filter, Lookup.setOf_contains, List.contains_iff_mem]
  have hs : n ∈ sound.nodes := List.mem_filter.2 ⟨hn, by rw [hdirect]; rfl⟩
  have hp : n.name ∉ Adapter.orderCandidate sound := fun hc =>
    h (List.mem_map_of_mem ((hmem n).2 ⟨hs, hc⟩))
  obtain ⟨d, hdd, hdp, hde⟩ := order_stuck sound n hs hp
  have hname : d ∈ e.names := by
    refine Classical.byContradiction fun hno => ?_
    have hsrc : d ∉ e.sources := fun hsrc => by
      have h1 : d ∈ sound.sources := List.mem_filter.2 ⟨hsrc, by
        rw [Lookup.setOf_contains, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]; exact hno⟩
      have h2 : d ∉ sound.names := fun h2 => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h2
        exact hno (List.mem_map_of_mem (List.mem_filter.1 hm).1)
      unfold Content.external at hde
      rw [List.contains_iff_mem.2 h1, Bool.true_and, Bool.not_eq_false', List.contains_iff_mem] at hde
      exact h2 hde
    refine hd ⟨(.undeclaredDependency, (AdapterError.danglingDependency n.name d).describe),
      List.mem_append_left _ (List.mem_filterMap.2 ⟨.danglingDependency n.name d, ?_, rfl⟩)⟩
    unfold Adapter.problems
    simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨n, hn, List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hdd, ?_⟩, rfl⟩⟩))))
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem]
    exact not_or.2 ⟨hno, hsrc⟩
  refine ⟨d, ⟨hname, n, hn, rfl, hdd⟩, fun hc => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hc
  exact hdp ((hmem m).1 hm).2

private theorem blamed_walk (e : Content) : ∀ (fuel : Nat) (seen : List String) (x : String), seen.Nodup →
    (∀ y ∈ seen, y ∈ e.names) → e.nodes.length < fuel + seen.length →
    (∀ y ∈ seen, Relation.TransGen (DependsOn e) y x) → x ∉ seen → x ∈ e.names →
    x ∉ (healthyPart e (foundIn e)).names → Blamed e (foundIn e) x
  | 0, seen, _, h1, h2, hf, _, _, _, _ => by
    have := names_bound h1 h2
    omega
  | fuel + 1, seen, x, h1, h2, hf, hr, hx, hn, h => by
    rcases left_out_step e x hn h with ⟨d, hd⟩ | ⟨d, hd, hout⟩
    · exact .own d hd
    · by_cases hs : d ∈ x :: seen
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact .cycle (.single hd)
        · exact .cycle (.trans (.single hd) (hr d hs))
      · refine .dependent hd (blamed_walk e fuel (x :: seen) d (List.nodup_cons.2 ⟨hx, h1⟩) ?_ ?_ ?_ hs hd.1 hout)
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hn
          · exact h2 y hy
        · simp only [List.length_cons]; omega
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact .single hd
          · exact .tail (hr y hy) hd

/-- 題名: 欠陥のあるノードとして挙げられるのは、欠陥のあるノードか、循環の上にあるノードか、そのようなノードに依存するノードだけである

**No sound node is blamed.** A node that is set apart has a defect that was found, lies on a cycle
of declared dependencies, or reaches such a node.

変数:
* `e` — 読み取った内容
* `x` — 欠陥のあるノードとして挙げられた名前 -/
theorem split_blame (e : Content) (x : String) (h : x ∈ (split e).defective.map (·.1.name)) :
    Blamed e (foundIn e) x := by
  unfold split at h
  split at h
  · cases h
  · rename_i hne
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    unfold defectivePart at hy
    dsimp only at hy
    obtain ⟨z, hz, hyz⟩ := List.mem_filterMap.1 hy
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hyz
    rw [Lookup.byName_get] at hn
    have hname : n.name = z := by simpa using List.find?_some hn
    have hz' := List.mem_filter.1 hz
    show Blamed e (foundIn e) n.name
    rw [hname]
    refine blamed_walk e (e.nodes.length + 1) [] z List.nodup_nil (fun _ h => by cases h) (by simp)
      (fun _ h => by cases h) (by simp) (List.mem_eraseDups.1 hz'.1) fun hin => ?_
    have := hz'.2
    rw [Lookup.setOf_contains, List.contains_iff_mem.2 hin] at this
    cases this

/-! ## The report of a node with a defect -/

/-- 意味: 欠陥のあるノードの診断。クエリは解析器に渡さず、字面から分かることと、成果物の記載から分かる
妨げだけを挙げる。`contracts` は、プロジェクトの契約。 -/
def defectiveReport (contracts : List Translate.ContractDecl) (metadata : Std.HashMap String Schema.Table) (x : RawNode × Defect × List Defect) : NodeReport :=
  let n := x.1
  let own := (x.2.1 :: x.2.2).map fun d =>
    (⟨.matter d.1, none, .artifact, d.2 ++ "; the queries of this node were not analysed", [], none⟩ : Obstacle)
  let parts := (partsOf n).map fun q => unanalysed (Tokens.made (n.runs.sqls.map (·.2))) contracts q.1 q.2 [] []
  { name := n.name, sort := NodeSort.of n.kind, kind := Adapter.kindName n.kind, deps := n.declaredDeps, parts
    own := own ++ (artifactObstacles n).filter fun o => !own.any (·.feature == o.feature)
    table := metadata[n.name]?
    fromMetadata := (metadata[n.name]?).isSome }

/-- 題名: 欠陥のあるノードは、必ず妨げを持ち、「範囲内」とは区分されない -/
theorem defective_not_inRange (contracts : List Translate.ContractDecl) (metadata : Std.HashMap String Schema.Table) (x : RawNode × Defect × List Defect) :
    (defectiveReport contracts metadata x).obstacles ≠ [] ∧ .inRange ∉ (defectiveReport contracts metadata x).classes := by
  have h : (defectiveReport contracts metadata x).obstacles ≠ [] := by
    unfold defectiveReport NodeReport.obstacles
    simp
  exact ⟨h, fun hi => h ((inRange_iff _ _).1 hi).2⟩

end Flowtract.Assess
