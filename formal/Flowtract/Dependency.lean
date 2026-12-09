/-!
# Flowtract.Dependency — dependency closure of a final table
(REQ-05, REQ-06, REQ-26; RV-06)

The dependency graph is taken from the official CLI compiled artifact (Dataform
compilation result / dbt manifest); its faithfulness is an external obligation. This
module specifies what the product must check on that artifact. `checkClosure g root S`
takes the claimed closure `S` **in topological order** (dependencies first) as a
certificate and checks:

* node names are unique, `S` has no duplicates, declared sources are not node names
  (RV-06: duplicate ids);
* every reference in compiled SQL resolves to **exactly one** node or source
  (RV-06: ambiguous / unresolved references);
* a reference of a node to itself is accepted only for `incremental` nodes and is a
  *state reference* (previous contents of the target), never a DAG dependency; a node
  never declares itself as a dependency (RV-06: legitimate self-reference vs cycle);
* every declared dependency is referenced in SQL, and every non-self reference is
  declared (no hidden / phantom dependency);
* every declared dependency is a source or occurs **earlier** in `S` (RV-06: cycles).

Proved: reachable nodes are in `S` or are sources (`checkClosure_closed`), the dependency
relation restricted to reachable nodes is acyclic (`checkClosure_acyclic`), and references
resolve uniquely with self-references only as incremental state (`checkClosure_refs`).
-/

namespace Flowtract.Dependency

inductive NodeKind where
  | table
  | view
  | incremental
  | operation
  deriving DecidableEq, Repr

structure Node where
  name : String
  kind : NodeKind
  /-- Other names under which SQL may refer to this node (e.g. unqualified names). -/
  aliases : List String
  declaredDeps : List String
  sqlRefs : List String
  /-- Digest of the node's compiled SQL (bound into `ImplIdentity.closure`, RV-09). -/
  sqlDigest : String
  deriving DecidableEq, Repr

structure Graph where
  nodes : List Node
  sources : List String
  deriving DecidableEq, Repr

def Graph.find? (g : Graph) (n : String) : Option Node := g.nodes.find? (·.name == n)

/-- The implementation-identity view of a checked closure: every node with its compiled
SQL digest, in certificate order (RV-09). `none` if a name is not a compiled node. -/
def closureIdentity (g : Graph) (S : List String) : Option (List (String × String)) :=
  S.mapM fun n => (g.find? n).map fun nd => (n, nd.sqlDigest)

/-- Everything a reference string may denote. -/
def Graph.candidates (g : Graph) (ref : String) : List String :=
  (g.nodes.filter fun nd => nd.name == ref || nd.aliases.contains ref).map (·.name) ++
    g.sources.filter (· == ref)

/-- Unique resolution; `none` if unresolved or ambiguous. -/
def Graph.resolve (g : Graph) (ref : String) : Option String :=
  match g.candidates ref with
  | [x] => some x
  | _ => none

/-- DAG dependency edge (state self-references are not edges). -/
def Edge (g : Graph) (a b : String) : Prop :=
  ∃ node, g.find? a = some node ∧ b ∈ node.declaredDeps

inductive Path (g : Graph) : String → String → Prop
  | single {a b : String} : Edge g a b → Path g a b
  | tail {a b c : String} : Path g a b → Edge g b c → Path g a c

inductive Reach (g : Graph) (root : String) : String → Prop
  | refl : Reach g root root
  | step {m d : String} : Reach g root m → Edge g m d → Reach g root d

def nodeOk (g : Graph) (S : List String) (n : String) : Bool :=
  match g.find? n with
  | none => false
  | some node =>
    node.sqlRefs.all (fun r =>
      match g.resolve r with
      | some x => if x == n then node.kind == .incremental else node.declaredDeps.contains x
      | none => false) &&
    node.declaredDeps.all (fun d =>
      (g.sources.contains d || (S.contains d && decide (S.idxOf d < S.idxOf n))) &&
      node.sqlRefs.any (fun r => g.resolve r == some d))

def checkClosure (g : Graph) (root : String) (S : List String) : Bool :=
  decide (g.nodes.map (·.name)).Nodup && decide S.Nodup && S.contains root &&
    g.sources.all (fun s => g.nodes.all (fun nd => nd.name != s)) && S.all (nodeOk g S)

theorem find?_name {g : Graph} {n : String} {node : Node} (h : g.find? n = some node) :
    node.name = n ∧ node ∈ g.nodes := by
  unfold Graph.find? at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

structure Facts (g : Graph) (root : String) (S : List String) : Prop where
  root : root ∈ S
  disjoint : ∀ s ∈ g.sources, ∀ nd ∈ g.nodes, nd.name ≠ s
  inS : ∀ n ∈ S, ∃ node, g.find? n = some node ∧
    (∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧
      (x = n → node.kind = .incremental) ∧ (x ≠ n → x ∈ node.declaredDeps)) ∧
    (∀ d ∈ node.declaredDeps, (d ∈ g.sources ∨ (d ∈ S ∧ S.idxOf d < S.idxOf n)) ∧
      ∃ r ∈ node.sqlRefs, g.resolve r = some d)
  namesNodup : (g.nodes.map (·.name)).Nodup
  closureNodup : S.Nodup

theorem checkClosure_facts (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : Facts g root S := by
  simp only [checkClosure, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hnd, hsnd⟩, hroot⟩, hdisj⟩, hall⟩ := h
  refine ⟨hroot, fun s hs nd hnd' => hdisj s hs nd hnd', fun n hn => ?_, hnd, hsnd⟩
  have hc := hall n hn
  cases hf : g.find? n with
  | none => simp [nodeOk, hf] at hc
  | some node =>
    simp only [nodeOk, hf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hrefs, hdeps⟩ := hc
    refine ⟨node, rfl, fun r hr => ?_, fun d hd => hdeps d hd⟩
    have := hrefs r hr
    cases hres : g.resolve r with
    | none => simp [hres] at this
    | some x =>
      rw [hres] at this
      refine ⟨x, rfl, fun hx => ?_, fun hx => ?_⟩
      · simpa [hx] using this
      · simpa [hx] using this

theorem edge_from_S {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ S) (he : Edge g a b) :
    b ∈ g.sources ∨ (b ∈ S ∧ S.idxOf b < S.idxOf a) := by
  obtain ⟨node, hf, hb⟩ := he
  obtain ⟨node', hf', _, hdeps⟩ := F.inS a ha
  rw [hf] at hf'
  cases hf'
  exact (hdeps b hb).1

theorem no_edge_from_source {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ g.sources) (he : Edge g a b) : False := by
  obtain ⟨node, hf, _⟩ := he
  obtain ⟨hname, hmem⟩ := find?_name hf
  exact F.disjoint a ha node hmem hname

/-- Transitive dependency closure is contained in `S` ∪ sources. -/
theorem checkClosure_closed (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n, Reach g root n → n ∈ S ∨ n ∈ g.sources := by
  have F := checkClosure_facts g root S h
  intro n hr
  induction hr with
  | refl => exact Or.inl F.root
  | step _ he ih =>
    rcases ih with hm | hm
    · rcases edge_from_S F hm he with hs | ⟨hS, _⟩
      · exact Or.inr hs
      · exact Or.inl hS
    · exact (no_edge_from_source F hm he).elim

theorem path_decreases {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ S) (hp : Path g a b) :
    b ∈ g.sources ∨ (b ∈ S ∧ S.idxOf b < S.idxOf a) := by
  induction hp with
  | single he => exact edge_from_S F ha he
  | tail _ he ih =>
    rcases ih with hs | ⟨hS, hlt⟩
    · exact (no_edge_from_source F hs he).elim
    · rcases edge_from_S F hS he with hs' | ⟨hS', hlt'⟩
      · exact Or.inl hs'
      · exact Or.inr ⟨hS', Nat.lt_trans hlt' hlt⟩

/-- RV-06: no node of the closure lies on a dependency cycle. -/
theorem checkClosure_acyclic (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n, Reach g root n → ¬ Path g n n := by
  have F := checkClosure_facts g root S h
  intro n hr hp
  rcases checkClosure_closed g root S h n hr with hS | hs
  · rcases path_decreases F hS hp with hs | ⟨_, hlt⟩
    · obtain ⟨node, hf, _⟩ := F.inS n hS
      obtain ⟨hname, hmem⟩ := find?_name hf
      exact F.disjoint n hs node hmem hname
    · exact Nat.lt_irrefl _ hlt
  · cases hp with
    | single he => exact no_edge_from_source F hs he
    | tail _ _ =>
      rename_i b hpb heb
      exact (path_first_source F hs hpb)
where
  path_first_source {g : Graph} {root : String} {S : List String} (F : Facts g root S)
      {a b : String} (ha : a ∈ g.sources) (hp : Path g a b) : False := by
    induction hp with
    | single he => exact no_edge_from_source F ha he
    | tail _ _ ih => exact ih

/-- RV-06: every SQL reference resolves to exactly one object; a self-reference is
allowed only as incremental state and is not a dependency. -/
theorem checkClosure_refs (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n ∈ S, ∃ node, g.find? n = some node ∧
      n ∉ node.declaredDeps ∧
      ∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧
        (x = n → node.kind = .incremental) ∧ (x ≠ n → x ∈ node.declaredDeps) := by
  have F := checkClosure_facts g root S h
  intro n hn
  obtain ⟨node, hf, hrefs, hdeps⟩ := F.inS n hn
  refine ⟨node, hf, fun hself => ?_, hrefs⟩
  rcases (hdeps n hself).1 with hs | ⟨_, hlt⟩
  · obtain ⟨hname, hmem⟩ := find?_name hf
    exact F.disjoint n hs node hmem hname
  · exact Nat.lt_irrefl _ hlt

theorem checkClosure_unique_names (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : (g.nodes.map (·.name)).Nodup :=
  (checkClosure_facts g root S h).namesNodup

/-! ### Examples -/

def salesNode : Node :=
  { name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"],
    sqlRefs := ["stg.orders"], sqlDigest := "h1" }

def ordersNode : Node :=
  { name := "stg.orders", kind := .view, aliases := ["orders"], declaredDeps := ["raw.orders"],
    sqlRefs := ["raw.orders"], sqlDigest := "h0" }

def exGraph : Graph := { nodes := [salesNode, ordersNode], sources := ["raw.orders"] }

/-- Positive: complete closure in topological order. -/
example : checkClosure exGraph "mart.sales" ["stg.orders", "mart.sales"] = true := by decide

/-- Negative: order violates dependencies (certificate is not topological). -/
example : checkClosure exGraph "mart.sales" ["mart.sales", "stg.orders"] = false := by decide

/-- Negative: missing transitive dependency. -/
example : checkClosure exGraph "mart.sales" ["mart.sales"] = false := by decide

/-- Positive: an incremental model that reads its own previous state. -/
def incSales : Node :=
  { salesNode with kind := .incremental, sqlRefs := ["stg.orders", "mart.sales"] }

example : checkClosure { exGraph with nodes := [incSales, ordersNode] } "mart.sales"
    ["stg.orders", "mart.sales"] = true := by decide

/-- Negative: the same self-reference in a non-incremental table. -/
def selfTable : Node := { salesNode with sqlRefs := ["stg.orders", "mart.sales"] }

example : checkClosure { exGraph with nodes := [selfTable, ordersNode] } "mart.sales"
    ["stg.orders", "mart.sales"] = false := by decide

end Flowtract.Dependency
