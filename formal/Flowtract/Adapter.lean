import Flowtract.Cli
import Flowtract.GateRejections

/-!
# Flowtract.Adapter — from the compiled artifact of a framework to the common graph
(REQ-06, REQ-21)

Flowtract does not read Dataform or dbt project sources and does not run their compilers.
Its input is the **official compiled artifact** the framework's own CLI wrote. An adapter
— one per framework — reads that artifact and extracts an `Extraction`: the nodes with
their names, kinds, aliases, declared dependencies, the references found in the compiled
SQL, and the compiled SQL itself, plus the declared sources.

What is specified here is everything **after** the extraction:

* `normalize` checks the extraction and turns it into the framework-neutral
  `Dependency.Graph`. It rejects — never repairs — a node without compiled SQL, a node
  name used twice, a declared dependency that is neither a node nor a source, and a name
  that is both a node and a source (`normalize_ok_iff`).
* Nothing after the extraction reads the framework: `normalize` does not
  (`normalize_neutral`), and the gate sees only the graph, so two extractions with the
  same content give the same decision whatever framework they came from
  (`gate_framework_independent`).
* An artifact that is missing or rejected cannot pass the gate
  (`rejected_artifact_blocks_gate`).

**Trust boundary.** Whether an adapter extracts faithfully — whether the `Extraction`
says what the official artifact says, and whether the artifact says what the framework
would run — is not established by any theorem here. It is an external obligation of each
adapter, to be discharged by review against the framework's official artifact format and
by conformance tests on that boundary. The specification does not fix the artifact
formats.
-/

namespace Flowtract.Adapter

open Flowtract Flowtract.Dependency

/-- What an adapter extracts about one node. -/
structure RawNode where
  name : String
  kind : NodeKind
  aliases : List String
  declaredDeps : List String
  /-- References found in the compiled SQL. -/
  sqlRefs : List String
  /-- The compiled SQL as written in the artifact; `none` if the artifact has none for
  this node. -/
  compiledSql : Option String
  deriving DecidableEq, Repr

/-- The content of an extraction: what the verification is about. -/
structure Content where
  nodes : List RawNode
  sources : List String
  deriving DecidableEq, Repr

/-- What an adapter extracts from one official compiled artifact. -/
structure Extraction where
  framework : Cli.Framework
  /-- Name and version of the CLI that wrote the artifact, as recorded in it. -/
  producer : String × String
  content : Content
  deriving DecidableEq, Repr

inductive AdapterError where
  | missingCompiledSql (node : String)
  | duplicateNode (name : String)
  | danglingDependency (node dependency : String)
  | sourceIsNode (name : String)
  deriving DecidableEq, Repr

def Content.names (e : Content) : List String := e.nodes.map (·.name)

/-- The defects of an extraction, in a fixed order. -/
def problems (e : Content) : List AdapterError :=
  (e.nodes.filter (·.compiledSql.isNone)).map (fun n => .missingCompiledSql n.name) ++
  (e.names.filter fun n => decide (1 < e.names.count n)).map .duplicateNode ++
  (e.nodes.flatMap fun n =>
    (n.declaredDeps.filter fun d => !(e.names.contains d || e.sources.contains d)).map
      (.danglingDependency n.name)) ++
  (e.sources.filter e.names.contains).map .sourceIsNode

/-- A consistent extraction. -/
structure Consistent (e : Content) : Prop where
  /-- Every node has its compiled SQL. -/
  compiled : ∀ n ∈ e.nodes, n.compiledSql.isSome = true
  /-- No node name twice. -/
  unique : e.names.Nodup
  /-- Every declared dependency is a node or a declared source. -/
  resolved : ∀ n ∈ e.nodes, ∀ d ∈ n.declaredDeps, d ∈ e.names ∨ d ∈ e.sources
  /-- No name is both a node and a source. -/
  disjoint : ∀ s ∈ e.sources, s ∉ e.names

theorem problems_eq_nil_iff (e : Content) : problems e = [] ↔ Consistent e := by
  simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    List.flatMap_eq_nil_iff, decide_eq_true_eq, Nat.not_lt, Bool.not_eq_true',
    Bool.not_eq_false, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true,
    Option.isNone_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun n hn => by simpa using h1 n hn, ?_, h3, fun s hs hm => ?_⟩
    · rw [List.nodup_iff_count]
      intro a
      by_cases ha : a ∈ e.names
      · exact h2 a ha
      · rw [List.count_eq_zero.2 ha]
        exact Nat.zero_le _
    · have := h4 s hs
      simp [hm] at this
  · intro hc
    refine ⟨⟨⟨fun n hn => by simpa using hc.compiled n hn, fun a _ => ?_⟩, hc.resolved⟩,
      fun s hs => ?_⟩
    · exact List.nodup_iff_count.1 hc.unique a
    · simpa using hc.disjoint s hs

/-- The common graph of an extraction. The digest of a node is the digest of its compiled
SQL (`h`). -/
def toGraph (h : String → Digest) (e : Content) : Graph :=
  { nodes := e.nodes.map fun n =>
      ⟨n.name, n.kind, n.aliases, n.declaredDeps, n.sqlRefs, h (n.compiledSql.getD "")⟩
    sources := e.sources }

def normalizeContent (h : String → Digest) (e : Content) : Except AdapterError Graph :=
  match problems e with
  | [] => .ok (toGraph h e)
  | p :: _ => .error p

/-- From an extraction to the common graph, or the first defect. -/
def normalize (h : String → Digest) (e : Extraction) : Except AdapterError Graph :=
  normalizeContent h e.content

/-- **An extraction is accepted exactly if it is consistent**, and then the graph is the
graph of its content: nothing is added, dropped or repaired. -/
theorem normalize_ok_iff (h : String → Digest) (e : Extraction) (g : Graph) :
    normalize h e = .ok g ↔ Consistent e.content ∧ g = toGraph h e.content := by
  unfold normalize normalizeContent
  cases hp : problems e.content with
  | nil =>
    simp only [Except.ok.injEq]
    exact ⟨fun hg => ⟨(problems_eq_nil_iff _).1 hp, hg.symm⟩, fun hg => hg.2.symm⟩
  | cons p ps =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hc, _⟩
    rw [(problems_eq_nil_iff _).2 hc] at hp
    cases hp

/-- A node without compiled SQL is rejected. -/
theorem missing_sql_rejected (h : String → Digest) (e : Extraction) (n : RawNode)
    (hn : n ∈ e.content.nodes) (hs : n.compiledSql = none) (g : Graph) :
    normalize h e ≠ .ok g := fun hg => by
  have := ((normalize_ok_iff h e g).1 hg).1.compiled n hn
  simp [hs] at this

/-- A declared dependency that is neither a node nor a source is rejected. -/
theorem dangling_dependency_rejected (h : String → Digest) (e : Extraction) (n : RawNode)
    (hn : n ∈ e.content.nodes) (d : String) (hd : d ∈ n.declaredDeps)
    (h1 : d ∉ e.content.names) (h2 : d ∉ e.content.sources) (g : Graph) :
    normalize h e ≠ .ok g := fun hg => by
  rcases ((normalize_ok_iff h e g).1 hg).1.resolved n hn d hd with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- In an accepted graph every node is a node of the extraction, with the digest of its
compiled SQL. -/
theorem normalize_nodes (h : String → Digest) (e : Extraction) (g : Graph)
    (hg : normalize h e = .ok g) (nd : Node) (hnd : nd ∈ g.nodes) :
    ∃ n ∈ e.content.nodes, ∃ sql, n.compiledSql = some sql ∧ nd.name = n.name ∧
      nd.declaredDeps = n.declaredDeps ∧ nd.sqlRefs = n.sqlRefs ∧ nd.sqlDigest = h sql := by
  obtain ⟨hc, rfl⟩ := (normalize_ok_iff h e g).1 hg
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
  have := hc.compiled n hn
  cases hs : n.compiledSql with
  | none => simp [hs] at this
  | some sql => exact ⟨n, hn, sql, hs, rfl, rfl, rfl, by simp⟩

/-- **`normalize` does not read the framework**: only the content of the extraction. -/
theorem normalize_neutral (h : String → Digest) (e e' : Extraction)
    (hc : e.content = e'.content) : normalize h e = normalize h e' := by
  unfold normalize
  rw [hc]

/-! ## The gate sees the common graph only -/

/-- The graph reader of the checkers, backed by adapters: the artifact with the given
digest, extracted and normalized. A missing or rejected artifact gives no graph. -/
def graphReader (h : String → Digest) (store : Digest → Option Extraction) :
    Digest → Option Graph :=
  fun d => (store d).bind fun e => (normalize h e).toOption

def withArtifacts (c : Checkers) (h : String → Digest) (store : Digest → Option Extraction) :
    Checkers :=
  { c with graph := graphReader h store }

/-- **Verification after the conversion is independent of the framework**: two artifact
stores whose extractions have the same content — whatever framework and CLI version they
came from — give the same gate decision for every request. -/
theorem gate_framework_independent (c : Checkers) (h : String → Digest)
    (store store' : Digest → Option Extraction)
    (hs : ∀ d, (store d).map (·.content) = (store' d).map (·.content)) :
    gate (withArtifacts c h store) = gate (withArtifacts c h store') := by
  have : graphReader h store = graphReader h store' := by
    funext d
    have hd := hs d
    unfold graphReader
    cases h1 : store d <;> cases h2 : store' d <;> simp only [h1, h2, Option.map_none,
      Option.map_some, reduceCtorEq, Option.some.injEq] at hd
    · rfl
    · simp only [Option.bind_some]
      rw [normalize_neutral h _ _ hd]
  unfold withArtifacts
  rw [this]

/-- **A missing or rejected artifact cannot pass**: if the artifact the request names is
absent, or its extraction is not consistent, the gate does not accept the request. -/
theorem rejected_artifact_blocks_gate (c : Checkers) (h : String → Digest)
    (store : Digest → Option Extraction) (r : Request)
    (hbad : ∀ e, store r.impl.compiledArtifact = some e → ¬ Consistent e.content) :
    gate (withArtifacts c h store) r ≠ true := by
  refine missing_graph_rejected (withArtifacts c h store) _
    (fun r hr => gate_sound _ r hr) r ?_
  show graphReader h store r.impl.compiledArtifact = none
  unfold graphReader
  cases hst : store r.impl.compiledArtifact with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    cases hn : normalize h e with
    | error _ => rfl
    | ok g => exact absurd ((normalize_ok_iff h e g).1 hn).1 (hbad e hst)

end Flowtract.Adapter
