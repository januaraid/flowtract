import Flowtract.Verify.Run

/-!
# Flowtract.Verify.Origin — the outcome does not depend on where the translation came from

The translation of a run carries the name of the framework and the list of the artifact files
(`Delivered.framework`, `Delivered.artifacts`). They are provenance: they identify the
version under verification, so they are part of every goal identity (`Goal.impl`) and of the
report. The theorems here are about the definition the product runs (`Verify.outcome`): two runs
whose inputs differ in these two fields, and in the identification of the source revision and
the tool versions, have the same goals as propositions, the same result and reasons for every
proposition, and the same exit code. The declared identities in the two reports differ, as they
must.
-/

namespace Flowtract.Verify

open Flowtract Flowtract.GoogleSql Flowtract.Pipeline Flowtract.Translate

/-! ## Two requests that the checkers answer alike -/

/-- Two requests, each with its own checkers, that agree in everything the results are computed
from. `f` gives for an item of evidence of the first the item of the second. -/
structure Alike (c c' : Checkers) (r r' : Request) (f : ProofEvidence → ProofEvidence) : Prop where
  spec : r'.spec = r.spec
  target : r'.target = r.target
  readSpec : c'.spec r'.spec.specDigest r'.target = c.spec r.spec.specDigest r.target
  evidence : r'.evidence = r.evidence.map f
  key : ∀ e, (f e).key = e.key
  artifact : ∀ e, (f e).artifact = e.artifact
  bindings : bindingsOk r' = bindingsOk r
  identity : identityOk c' r'.spec.target r'.impl.version r'.closureOrder =
    identityOk c r.spec.target r.impl.version r.closureOrder
  environment : environmentOk c' r'.impl.version r'.closureOrder =
    environmentOk c r.impl.version r.closureOrder
  closure : closureStatus c' r'.impl.version = closureStatus c r.impl.version
  types : ∀ p, reqTypeOk c' r' p = reqTypeOk c r p
  columns : ∀ p, outputColumnsOk c' r' p = outputColumnsOk c r p
  allTypes : typesOk c' r' = typesOk c r
  observed : ∀ e ∈ r.evidence, ∀ p,
    observeWith c' (r.spec.statedFor p) (genGoal r.spec r'.impl.version p) (f e).goal
        (f e).artifact (f e).statedSat (f e).usedSat =
      observeWith c (r.spec.statedFor p) (genGoal r.spec r.impl.version p) e.goal e.artifact
        e.statedSat e.usedSat

namespace Alike

variable {c c' : Checkers} {r r' : Request} {f : ProofEvidence → ProofEvidence}

private theorem exists_evidence (h : Alike c c' r r' f) {P P' : ProofEvidence → Prop}
    (hp : ∀ e ∈ r.evidence, P' (f e) ↔ P e) :
    (∃ e ∈ r'.evidence, P' e) ↔ ∃ e ∈ r.evidence, P e := by
  rw [h.evidence]
  constructor
  · rintro ⟨e', he', hx⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact ⟨e, he, (hp e he).1 hx⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨f e, List.mem_map.2 ⟨e, he, rfl⟩, (hp e he).2 hx⟩

theorem verdict (h : Alike c c' r r' f) (p : PropSpec) (e : ProofEvidence)
    (he : e ∈ r.evidence) :
    evidenceVerdict c' r'.spec r'.impl.version p (f e) =
      evidenceVerdict c r.spec r.impl.version p e := by
  unfold evidenceVerdict; rw [h.spec, h.observed e he p]

theorem checked (h : Alike c c' r r' f) (p : PropSpec) (e : ProofEvidence)
    (he : e ∈ r.evidence) :
    checkedProof c' r'.spec r'.impl.version p (f e) =
      checkedProof c r.spec r.impl.version p e := by
  unfold checkedProof; rw [h.spec, h.observed e he p]

theorem precheck (h : Alike c c' r r' f) (p : PropSpec) :
    propositionPrecheck c' r' p = propositionPrecheck c r p := by
  unfold propositionPrecheck
  rw [h.identity, h.environment, h.closure, h.types]

theorem hasVerdict (h : Alike c c' r r' f) (p : PropSpec) (v : Verdict) :
    HasVerdict c' r' p v ↔ HasVerdict c r p v :=
  h.exists_evidence fun e he => by rw [h.key, h.verdict p e he]

theorem carries (h : Alike c c' r r' f) (p : PropSpec) (e : ProofEvidence) (he : e ∈ r.evidence)
    (S : AssumptionSet) (x : SatResult) : CarriesSat c' r' p (f e) S x ↔ CarriesSat c r p e S x := by
  unfold CarriesSat statedSatOf usedSatOf
  rw [h.spec, h.observed e he p, h.artifact]

theorem conflict (h : Alike c c' r r' f) (p : PropSpec) : HasConflict c' r' p ↔ HasConflict c r p := by
  have hp : HasCheckedProof c' r' p ↔ HasCheckedProof c r p :=
    h.exists_evidence fun e he => by rw [h.key, h.checked p e he]
  unfold HasConflict
  rw [h.precheck, hp, h.hasVerdict]

private theorem sub (h : Alike c c' r r' f) (W : AssumptionSet) :
    HasSubContradiction c' r' W ↔ HasSubContradiction c r W := by
  unfold HasSubContradiction
  rw [h.spec]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [h.precheck]
  refine and_congr_left fun _ => h.exists_evidence fun e he => ?_
  simp only [h.key, h.artifact, h.carries q e he]

private theorem super (h : Alike c c' r r' f) (W : AssumptionSet) :
    HasSuperWitness c' r' W ↔ HasSuperWitness c r W := by
  unfold HasSuperWitness
  rw [h.spec]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [h.precheck]
  refine and_congr_left fun _ => h.exists_evidence fun e he => ?_
  simp only [h.key, h.artifact, h.carries q e he]

theorem anomaly (h : Alike c c' r r' f) (p : PropSpec) : HasAnomaly c' r' p ↔ HasAnomaly c r p := by
  unfold HasAnomaly
  rw [h.conflict]
  refine or_congr_right ?_
  unfold HasSatConflict
  rw [h.precheck]
  refine and_congr_left fun _ => h.exists_evidence fun e he => ?_
  simp only [h.spec, h.key, h.artifact, h.carries p e he, h.sub, h.super]

theorem attempts (h : Alike c c' r r' f) (p : PropSpec) :
    attemptsOf r' p = (attemptsOf r p).map f := by
  unfold attemptsOf
  rw [h.evidence, List.filter_map]
  congr 1
  exact List.filter_congr fun e _ => by simp [h.key]

private theorem filterMap_congr {α β : Type} {l : List α} {p q : α → Option β}
    (h : ∀ a ∈ l, p a = q a) : l.filterMap p = l.filterMap q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The result and the reasons of every proposition are the same. -/
theorem row (h : Alike c c' r r' f) (p : PropSpec) : rowOutcome c' r' p = rowOutcome c r p := by
  unfold rowOutcome
  rw [h.precheck]
  split
  · rfl
  · have hf : ((attemptsOf r' p).filterMap fun e =>
        (evidenceVerdict c' r'.spec r'.impl.version p e).reason) =
        (attemptsOf r p).filterMap fun e =>
          (evidenceVerdict c r.spec r.impl.version p e).reason := by
      rw [h.attempts, List.filterMap_map]
      refine filterMap_congr fun e he => ?_
      simp only [Function.comp, h.verdict p e (List.mem_filter.1 he).1]
    have he : (attemptsOf r' p).isEmpty = (attemptsOf r p).isEmpty := by
      rw [h.attempts, List.isEmpty_map]
    simp only [h.anomaly, h.hasVerdict, h.columns, hf, he]

private theorem all_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Every condition of the verification has the same value. -/
theorem conditions (h : Alike c c' r r' f) : verifyConditions c' r' = verifyConditions c r := by
  have h1 : evidenceConsistentOk c' r' = evidenceConsistentOk c r := by
    unfold evidenceConsistentOk
    rw [h.spec]
    simp only [h.anomaly]
  have h2 : evidenceMatchedOk r' = evidenceMatchedOk r := by
    unfold evidenceMatchedOk
    rw [h.evidence, h.spec, List.all_map]
    simp only [Function.comp_def, h.key]
  have h3 : obligationsOk c' r' = obligationsOk c r := by
    unfold obligationsOk
    rw [h.spec]
    refine all_congr fun p _ => ?_
    rw [Bool.eq_iff_iff, provedNoConflict_iff, provedNoConflict_iff,
      ← h.spec, provedNoConflict_hasVerdict, h.spec, provedNoConflict_hasVerdict]
    simp only [h.hasVerdict]
  have h4 : columnsOk c' r' = columnsOk c r := by
    unfold columnsOk
    rw [h.spec]
    exact all_congr fun p _ => h.columns p
  unfold verifyConditions
  rw [h1, h2, h3, h4, h.bindings, h.identity, h.environment, h.closure, h.allTypes, h.readSpec,
    h.spec, h.target]

end Alike

/-! ## Two runs on translations with the same content -/

private theorem columns_read (j : Input) (L : Project) (n : String) :
    (checkers j L).outputColumns (request j).impl.version.compiledArtifact n =
      outputColumnsOf j.translation n := by
  simp only [checkers]
  exact ite_eq_left rfl

/-- **The two translations say the same**: the same target, the same nodes in the same order, the same
declared input tables and contracts. Nothing is said about the rest: the framework, the artifact files,
the warnings.

意味: 2 つの変換の結果の内容が同じであること。対象、ノード（名前、種別、クエリ、定義の識別値）とその
順、宣言された外部入力テーブルのスキーマ、閉包が呼ぶ相手の契約、読み取りの名前を分けたノードと入力、内容を持ち越すテーブルに閉包の外の要素が書くことが同じ。どのフレームワークの、どの成果物ファイルから
来たかは問わない。 -/
structure SameContent (t t' : Delivered) : Prop where
  target : t'.target = t.target
  nodes : t'.nodes = t.nodes
  inputs : t'.inputs = t.inputs
  contracts : t'.contracts = t.contracts
  schemas : t'.constants.schemasSha256 = t.constants.schemasSha256
  apart : t'.apart = t.apart
  readings : t'.readings = t.readings
  kept : t'.keptWritten = t.keptWritten

/-- 題名: 内容が同じ変換の結果からは、同じ形式モデルができる -/
theorem SameContent.model {t t' : Delivered} (h : SameContent t t') (ts : List Schema.Table) : modelOf t' ts = modelOf t ts := by
  have e : t'.goal.target = t.goal.target ∧ t'.goal.nodes = t.goal.nodes ∧ t'.goal.inputs = t.goal.inputs ∧ t'.goal.contracts = t.goal.contracts := by
    unfold Delivered.goal; rw [h.apart]
    split
    · exact ⟨h.target, h.nodes, h.inputs, h.contracts⟩
    · exact ⟨h.target, rfl, rfl, h.contracts⟩
  have e' : t'.goal.tied = t.goal.tied := by unfold Delivered.tied Delivered.states; rw [e.2.1]
  simp only [modelOf, e', Delivered.among, h.apart, Delivered.goalContracts, Delivered.reader, Delivered.stages, Delivered.states, h.target, e.1, e.2.1, e.2.2.1, e.2.2.2]

private theorem SameContent.unreadOf {t t' : Delivered} (h : SameContent t t') (ds : List Schema.Table) (ns : List String) :
    unreadOf t' ds ns = unreadOf t ds ns := by
  have e := congrArg (fun p : Program => (p.inputs, p.states)) (h.model [])
  simp only [modelOf, List.append_nil, Prod.mk.injEq] at e
  simp only [Verify.unreadOf, madeNames, e.1, e.2, h.nodes]

private theorem SameContent.graph {t t' : Delivered} (h : SameContent t t') : t'.graph = t.graph := by
  have hm : t'.maker = t.maker := by funext n; simp only [Delivered.maker, h.nodes]
  have hn : t'.graphNode = t.graphNode := by funext n; simp only [Delivered.graphNode, Delivered.versionsOf, hm, h.nodes, h.inputs]
  simp only [Delivered.graph, hn, h.nodes, h.inputs]

private theorem SameContent.checked {t t' : Delivered} (h : SameContent t t') : t'.Checked ↔ t.Checked := by
  simp only [Delivered.checked_iff, Delivered.readsAgree, Delivered.namesApart, Delivered.callsListed, h.graph, Delivered.Ordered, Delivered.data, Delivered.decls, Delivered.contractsOf, Delivered.goalContracts, Delivered.reader, Delivered.stages, Delivered.states, Delivered.trees, Delivered.Drawn, Delivered.Stands, Delivered.First, Delivered.Follows, h.target, h.nodes, h.inputs, h.contracts]

/-- The input of the same verification with another translation, of sources with another
revision identifier.

意味: 検証の入力の、変換の結果とソースの版の識別子だけを入れ替えたもの。要件体系、証拠、証拠について
カーネルが答えた事実は、そのまま。 -/
def Input.from (i : Input) (t : Delivered) (revision : Digest) : Input :=
  { i with translation := t, revision := revision }

private def moved (v : VersionIdentity) (g : Goal) : Goal := { g with impl := v }

private def movedEntry (v : VersionIdentity) (en : Entry) : Entry :=
  { en with goal := en.goal.map (moved v) }

private def movedEvidence (v : VersionIdentity) (e : ProofEvidence) : ProofEvidence :=
  { e with goal := moved v e.goal }

private theorem entries_from (i : Input) (t : Delivered) (rv : Digest)
    (h : SameContent i.translation t) :
    entries (i.from t rv) = (entries i).map (movedEntry (i.from t rv).impl.version) := by
  have hm : (i.from t rv).premises = i.premises := by
    simp only [Input.premises, Input.model, Input.ref, Input.from, h.model, h.schemas]
  have hs : (i.from t rv).spec = i.spec := by unfold Input.spec; rw [hm]; rfl
  simp only [entries, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, movedEntry, Input.propOf, Input.goalRefs, Input.usedRefs, hs, hm,
    Option.map_map]
  rfl

private theorem entry_goal (i : Input) (en : Entry) (h : en ∈ entries i) (g : Goal)
    (hg : en.goal = some g) : g.impl = i.impl.version := by
  simp only [entries, List.mem_map] at h
  obtain ⟨⟨e, k⟩, -, rfl⟩ := h
  simp only [Option.map_eq_some_iff] at hg
  obtain ⟨p, -, rfl⟩ := hg
  rfl

private theorem moved_inj {v w : VersionIdentity} {g g' : Goal} (h : g.impl = v) (h' : g'.impl = v) :
    moved w g = moved w g' ↔ g = g' := by
  cases g; cases g'
  simp only at h h'
  subst h; subst h'
  simp [moved]

private theorem goal_test (i : Input) (en : Entry) (hen : en ∈ entries i) (w : VersionIdentity)
    (g : Goal) (hg : g.impl = i.impl.version) :
    ((movedEntry w en).goal == some (moved w g)) = (en.goal == some g) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  cases he : en.goal with
  | none => simp [movedEntry, he]
  | some g0 =>
    simp only [movedEntry, he, Option.map_some, Option.some.injEq]
    exact moved_inj (entry_goal i en hen g0 he) hg

private theorem any_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem graph_read (j : Input) (L : Project) :
    (checkers j L).graph (request j).impl.version.compiledArtifact = some j.translation.graph := by
  simp only [checkers]; exact ite_eq_left rfl

private theorem config_read (j : Input) (L : Project) :
    (checkers j L).config (request j).impl.version.configuration =
      some ⟨true, j.dialect, j.engine⟩ := by
  simp only [checkers]; exact ite_eq_left rfl

/-- The checkers and the request of the two runs answer alike. -/
private theorem alike_from (i : Input) (L : Project) (t : Delivered) (rv : Digest)
    (h : SameContent i.translation t) :
    Alike (checkers i L) (checkers (i.from t rv) L) (request i) (request (i.from t rv))
      (movedEvidence (i.from t rv).impl.version) := by
  have hen := entries_from i t rv h
  have hmo : (i.from t rv).model = i.model := by
    simp only [Input.model, Input.from, h.model]
  have hre : (i.from t rv).ref = i.ref := by
    simp only [Input.ref, Input.from, h.schemas]
  have hpr : (i.from t rv).premises = i.premises := by simp only [Input.premises, hmo, hre]
  have hsp : (i.from t rv).spec = i.spec := by unfold Input.spec; rw [hpr]; rfl
  have hcl : (i.from t rv).closure = i.closure := by
    simp only [Input.closure, Input.from, h.nodes]
  have hgr : t.graph = i.translation.graph := h.graph
  have hcc : (request (i.from t rv)).impl.version.closure = (request i).impl.version.closure := hcl
  have hlib : (checkers (i.from t rv) L).lib = (checkers i L).lib := by
    simp only [checkers, hmo, hre]
  have hst : (i.from t rv).stages = i.stages := by simp only [Input.stages, Input.from, Delivered.stages, h.nodes]
  have hres : (checkers (i.from t rv) L).resolve = (checkers i L).resolve := by
    simp only [checkers, hst, hcl]
  have hcat : (checkers (i.from t rv) L).catalog (request (i.from t rv)).impl.version.compiledArtifact =
      (checkers i L).catalog (request i).impl.version.compiledArtifact := by
    simp only [checkers, Input.from, Delivered.data, Delivered.decls, h.inputs]
  have hct : (checkers (i.from t rv) L).contracts = (checkers i L).contracts := by
    simp only [checkers, Input.from, Delivered.data, h.contracts]
  have hty' : (checkers (i.from t rv) L).decls (request (i.from t rv)).impl.version = (checkers i L).decls (request i).impl.version := by
    unfold Checkers.decls; rw [hct, hcat]
  have hg : (checkers (i.from t rv) L).graph (request (i.from t rv)).impl.version.compiledArtifact =
      (checkers i L).graph (request i).impl.version.compiledArtifact := by
    rw [graph_read, graph_read]; exact congrArg some hgr
  have hcf : (checkers (i.from t rv) L).config (request (i.from t rv)).impl.version.configuration =
      (checkers i L).config (request i).impl.version.configuration := by
    rw [config_read, config_read]; rfl
  have hor : (request (i.from t rv)).closureOrder = (request i).closureOrder := by
    simp only [request, Input.from, h.nodes]
  have hst : (request (i.from t rv)).spec = (request i).spec := hsp
  have hty : ∀ p, reqTypeOk (checkers (i.from t rv) L) (request (i.from t rv)) p =
      reqTypeOk (checkers i L) (request i) p := by
    intro p
    unfold reqTypeOk targetSchema
    rw [hlib, hres, hcc, hst, hty']
  have hcol : ∀ p, outputColumnsOk (checkers (i.from t rv) L) (request (i.from t rv)) p =
      outputColumnsOk (checkers i L) (request i) p := by
    intro p
    have hout : ∀ n, outputColumnsOf t n = outputColumnsOf i.translation n := by
      intro n; unfold outputColumnsOf; rw [h.nodes]
    have hread : (checkers (i.from t rv) L).outputColumns
          (request (i.from t rv)).impl.version.compiledArtifact =
        (checkers i L).outputColumns (request i).impl.version.compiledArtifact := by
      funext n
      rw [columns_read, columns_read]
      exact hout n
    unfold outputColumnsOk
    rw [hread, hst]; rfl
  have hw : ∀ as a, satResult (checkers (i.from t rv) L) as a = satResult (checkers i L) as a := by
    intro as a
    have : (checkers (i.from t rv) L).satWitness as = (checkers i L).satWitness as := by
      funext d
      simp only [checkers, hen, List.any_map]
      rfl
    cases a <;> simp only [satResult, this] <;> rfl
  have hk : ∀ g prf, g.impl = i.impl.version →
      (checkers (i.from t rv) L).kernel (moved (i.from t rv).impl.version g) prf =
        (checkers i L).kernel g prf := by
    intro g prf hgi
    simp only [checkers, hen, List.any_map]
    refine any_congr fun en he => ?_
    simp only [Function.comp, goal_test i en he _ g hgi]
    rfl
  have hx : ∀ g prf, g.impl = i.impl.version →
      (checkers (i.from t rv) L).counterexample (moved (i.from t rv).impl.version g) prf =
        (checkers i L).counterexample g prf := by
    intro g prf hgi
    simp only [checkers, hen, List.any_map]
    refine any_congr fun en he => ?_
    simp only [Function.comp, goal_test i en he _ g hgi]
    rfl
  have ha : ∀ prf, (checkers (i.from t rv) L).audit prf = (checkers i L).audit prf := by
    intro prf
    simp only [checkers, hen, List.any_map, List.all_map]
    rfl
  have hev : (request (i.from t rv)).evidence =
      (request i).evidence.map (movedEvidence (i.from t rv).impl.version) := by
    simp only [request, hen, List.map_map]
    refine List.map_congr_left fun en _ => ?_
    simp only [Function.comp, Entry.toEvidence, movedEvidence, movedEntry, hsp]
    cases en.goal with
    | none => simp only [Option.map_none, Option.getD_none, moved, Input.from, h.target]; rfl
    | some g => rfl
  refine
    { spec := hst
      target := h.target
      readSpec := ?_
      evidence := hev
      key := fun _ => rfl
      artifact := fun _ => rfl
      bindings := ?_
      identity := ?_
      environment := ?_
      closure := ?_
      types := hty
      columns := hcol
      allTypes := ?_
      observed := ?_ }
  · show (if _ then some (i.from t rv).spec else none) = (if _ then some i.spec else none)
    rw [hsp]
    simp only [request, Input.from, h.target]
    rfl
  · unfold bindingsOk
    rw [hev, List.all_map, hst]
    rfl
  · unfold identityOk
    rw [hg, hcf, hor, hcc, hres, hst]
  · unfold environmentOk
    rw [hg, hcf, hor]; rfl
  · unfold closureStatus
    rw [hres, hcc, hty']
  · unfold typesOk assumptionsScopedOk
    rw [hst, hg, hor, hlib, show (checkers (i.from t rv) L).inputOf = (checkers i L).inputOf from congrArg inputOf h.readings, show (checkers (i.from t rv) L).unread = (checkers i L).unread from rfl, show reqTypeOk (checkers (i.from t rv) L) (request (i.from t rv)) =
      reqTypeOk (checkers i L) (request i) from funext hty]
  · intro e he p
    have hgi : e.goal.impl = i.impl.version := by
      simp only [request, List.mem_map] at he
      obtain ⟨en, hen', rfl⟩ := he
      simp only [Entry.toEvidence]
      cases hgo : en.goal with
      | none => rfl
      | some g => exact entry_goal i en hen' g hgo
    have hgen : ∀ u, genGoal (request i).spec (request (i.from t rv)).impl.version p u =
        moved (i.from t rv).impl.version (genGoal (request i).spec (request i).impl.version p u) :=
      fun _ => rfl
    have heq : ∀ u, ((movedEvidence (i.from t rv).impl.version e).goal ==
        moved (i.from t rv).impl.version (genGoal (request i).spec (request i).impl.version p u)) =
        (e.goal == genGoal (request i).spec (request i).impl.version p u) := by
      intro u
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact moved_inj hgi rfl
    show observeWith _ _ _ _ e.artifact e.statedSat e.usedSat = _
    unfold observeWith
    cases e.artifact with
    | proof prf u =>
      simp only [hgen, heq]
      rw [hk _ _ rfl, ha, hw, hw]
    | counterexample w =>
      simp only [hgen, heq]
      rw [hx _ _ rfl]
    | _ => rfl

/-- 題名: 同じ内容の変換の結果からは、どのフレームワークのどの成果物から来ても、同じ証明目標ができる

**The goals do not depend on where the translation came from.** The proposition to prove for a
requirement, the one for normal execution and the one for a set of assumptions are the same.

変数:
* `t` — 一方の変換の結果。例: Dataform の成果物から作ったもの
* `t'` — もう一方の、内容が同じ変換の結果。例: dbt の成果物から作ったもの
* `ts` — 要件の文だけが名前を挙げる、宣言されたテーブル
* `all` — プロジェクトの契約の定数
* `rd` — 要件の文
* `as` — 前提の並び -/
theorem goals_same_content (t t' : Delivered) (h : SameContent t t') (ts : List Schema.Table) (all : List GoogleSql.Core.Contract) (rd : ReqDef)
    (as : List AssumptionDef) :
    ((modelOf t' ts).postGoal all rd as ↔ (modelOf t ts).postGoal all rd as) ∧
      ((modelOf t' ts).runGoal all as ↔ (modelOf t ts).runGoal all as) ∧
      ((modelOf t' ts).satGoal all as ↔ (modelOf t ts).satGoal all as) := by
  rw [h.model ts]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

private theorem fault_from (i : Input) (t : Delivered) (rv : Digest)
    (h : SameContent i.translation t) : fault (i.from t rv) = fault i := by
  have hd : deliverable (i.from t rv) = deliverable i := by
    have hi : t.inputs = i.translation.inputs := h.inputs
    have hf : ∀ x, (i.from t rv).translation.isFiles x = i.translation.isFiles x := fun x => by simp only [Delivered.isFiles, Input.from, h.nodes]
    unfold deliverable declaredInputs
    simp only [hf]
    rw [show decide (i.from t rv).translation.Checked = decide i.translation.Checked from decide_eq_decide.2 h.checked]
    simp only [Input.from, hi, h.unreadOf]
    rfl
  have hmo : (i.from t rv).model = i.model := by simp only [Input.model, Input.from, h.model]
  have hpr : (i.from t rv).premises = i.premises := by
    have hre : (i.from t rv).ref = i.ref := by simp only [Input.ref, Input.from, h.schemas]
    simp only [Input.premises, hmo, hre]
  have hcl : (i.from t rv).closure = i.closure := by
    simp only [Input.closure, Input.from, h.nodes]
  have hst : (i.from t rv).stages = i.stages := by simp only [Input.stages, Input.from, Delivered.stages, h.nodes]
  have hp : premisesOk (i.from t rv) = premisesOk i := by
    unfold premisesOk; rw [hpr, hst, hcl]; rfl
  have hn : nameFaults (i.from t rv) = nameFaults i := by
    have hr : t.readings = i.translation.readings := h.readings
    have hg : givenNames (i.from t rv) = givenNames i := by simp only [givenNames, heldNames, hmo]; rfl
    simp only [nameFaults, hg]
    simp only [Input.from, hr, h.kept]
  have hl : lookedFaults (i.from t rv) = lookedFaults i := by
    have hr : t.readings = i.translation.readings := h.readings
    simp only [lookedFaults, heldNames, hmo]
    simp only [Input.from, hr, madeNames, h.nodes, h.target]
  have hm : momentFaults (i.from t rv) = momentFaults i := by
    simp only [momentFaults, hmo]; rfl
  unfold fault
  rw [hd, hp, hn, hl, hm]
  rfl

/-- 題名: 内容が同じ変換の結果についての 2 つの検証は、フレームワークや成果物のファイルが違っても、同じ終了コードで終わり、どの命題の結果と理由も同じである

**The outcome of the run of the product does not depend on where the translation came from.**
For the same requirement system, evidence and answers of the kernel, two translations with the
same content give the same exit code, the same value of every condition of the verification, and
the same result with the same reasons for every proposition. What differs in the two reports is
the identification of what was verified. The answers of the kernel are taken as the same; the
propositions it is asked about are the same (`goals_same_content`).

変数:
* `i` — 一方の検証の入力。例: Dataform の成果物から作った変換の結果についての検証
* `L` — ライブラリ
* `t` — もう一方の変換の結果。例: 同じ SQL を持つ dbt の成果物から作ったもの
* `rv` — もう一方のソースの版の識別子
* `p` — 命題 -/
theorem outcome_same_content (i : Input) (L : Project) (t : Delivered) (rv : Digest)
    (h : SameContent i.translation t) :
    Cli.exitCode (outcomeWith (i.from t rv) L) = Cli.exitCode (outcomeWith i L) ∧
      verifyConditions (checkers (i.from t rv) L) (request (i.from t rv)) =
        verifyConditions (checkers i L) (request i) ∧
      ∀ p, rowResult (checkers (i.from t rv) L) (request (i.from t rv)) p =
          rowResult (checkers i L) (request i) p ∧
        rowReasons (checkers (i.from t rv) L) (request (i.from t rv)) p =
          rowReasons (checkers i L) (request i) p := by
  have ha := alike_from i L t rv h
  refine ⟨?_, ha.conditions, fun p => ?_⟩
  · unfold outcomeWith
    rw [fault_from i t rv h]
    cases fault i with
    | some o => rfl
    | none =>
      show (exitClassOf VerifyCondition.exitClass (verifyConditions _ _)).code =
        (exitClassOf VerifyCondition.exitClass (verifyConditions _ _)).code
      rw [ha.conditions]
  · unfold rowResult rowReasons
    rw [ha.row]
    exact ⟨rfl, rfl⟩

end Flowtract.Verify
