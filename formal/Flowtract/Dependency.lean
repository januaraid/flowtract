/-!
# Flowtract.Dependency — dependency closure of a final table (REQ-05, REQ-06, REQ-26)

The dependency graph is taken from the official CLI compiled artifact (Dataform
compilation result / dbt manifest); its faithfulness is an external obligation
(`TrustBoundary.CompilerArtifactFaithful`). This module specifies what the product must
check on that artifact:

* every node in the claimed closure is a compiled node (no unresolved names);
* every declared dependency is in the closure or is a declared external source;
* the references found in the compiled SQL equal the declared dependencies
  (no hidden and no phantom dependency);
* declared sources are not also compiled nodes.

`checkClosure_sound` proves that acceptance implies the semantic property: every node
transitively reachable from the target is in the closure or is an external source.
Materialization / execution-context agreement is carried by `ImplIdentity.configuration`.
-/

namespace Flowtract.Dependency

structure Node where
  name : String
  declaredDeps : List String
  sqlRefs : List String
  deriving DecidableEq, Repr

structure Graph where
  nodes : List Node
  sources : List String
  deriving DecidableEq, Repr

def Graph.find? (g : Graph) (n : String) : Option Node := g.nodes.find? (·.name == n)

/-- Transitive dependency reachability from the target. -/
inductive Reach (g : Graph) (root : String) : String → Prop
  | refl : Reach g root root
  | step {m d : String} {node : Node} :
      Reach g root m → g.find? m = some node → d ∈ node.declaredDeps → Reach g root d

def ClosureSpec (g : Graph) (root : String) (S : List String) : Prop :=
  ∀ n, Reach g root n → n ∈ S ∨ n ∈ g.sources

def RefsConsistent (g : Graph) (S : List String) : Prop :=
  ∀ n ∈ S, ∃ node, g.find? n = some node ∧ ∀ x, x ∈ node.sqlRefs ↔ x ∈ node.declaredDeps

def nodeClosed (g : Graph) (S : List String) (n : String) : Bool :=
  match g.find? n with
  | none => false
  | some node =>
    node.declaredDeps.all (fun d => S.contains d || g.sources.contains d) &&
    node.sqlRefs.all (fun x => node.declaredDeps.contains x) &&
    node.declaredDeps.all (fun x => node.sqlRefs.contains x)

def checkClosure (g : Graph) (root : String) (S : List String) : Bool :=
  S.contains root && S.all (nodeClosed g S) &&
  g.sources.all (fun s => g.nodes.all (fun nd => nd.name != s))

theorem find?_name {g : Graph} {n : String} {node : Node} (h : g.find? n = some node) :
    node.name = n ∧ node ∈ g.nodes := by
  unfold Graph.find? at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

theorem checkClosure_sound (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ClosureSpec g root S ∧ RefsConsistent g S := by
  simp only [checkClosure, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  obtain ⟨⟨hroot, hall⟩, hdisj⟩ := h
  have closed : ∀ n ∈ S, ∀ node, g.find? n = some node →
      (∀ d ∈ node.declaredDeps, d ∈ S ∨ d ∈ g.sources) ∧
      (∀ x, x ∈ node.sqlRefs ↔ x ∈ node.declaredDeps) := by
    intro n hn node hf
    have hc := hall n hn
    simp only [nodeClosed, hf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    exact ⟨h1, fun x => ⟨h2 x, h3 x⟩⟩
  refine ⟨?_, ?_⟩
  · intro n hr
    induction hr with
    | refl => exact Or.inl hroot
    | @step m d node _ hf hd ih =>
      rcases ih with hm | hm
      · exact (closed m hm node hf).1 d hd
      · obtain ⟨hname, hmem⟩ := find?_name hf
        have := hdisj m hm node hmem
        simp [hname] at this
  · intro n hn
    have hc := hall n hn
    cases hf : g.find? n with
    | none => simp [nodeClosed, hf] at hc
    | some node => exact ⟨node, rfl, (closed n hn node hf).2⟩

/-! ### Examples -/

def exGraph : Graph :=
  { nodes := [{ name := "mart.sales", declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders"] },
              { name := "stg.orders", declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"] }],
    sources := ["raw.orders"] }

/-- Positive: the complete closure is accepted. -/
example : checkClosure exGraph "mart.sales" ["mart.sales", "stg.orders"] = true := by decide

/-- Negative: a missing transitive dependency is rejected. -/
example : checkClosure exGraph "mart.sales" ["mart.sales"] = false := by decide

def hiddenSales : Node :=
  { name := "mart.sales", declaredDeps := ["stg.orders"], sqlRefs := ["stg.orders", "stg.customers"] }

def stgOrders : Node := { name := "stg.orders", declaredDeps := ["raw.orders"], sqlRefs := ["raw.orders"] }

def hiddenGraph : Graph := { nodes := [hiddenSales, stgOrders], sources := ["raw.orders"] }

def unresolvedGraph : Graph := { nodes := exGraph.nodes, sources := [] }

/-- Negative: a hidden dependency (referenced in SQL, not declared) is rejected. -/
example : checkClosure hiddenGraph "mart.sales" ["mart.sales", "stg.orders"] = false := by decide

/-- Negative: an unresolved dependency (neither compiled node nor declared source). -/
example : checkClosure unresolvedGraph "mart.sales" ["mart.sales", "stg.orders", "raw.orders"]
    = false := by decide

end Flowtract.Dependency
