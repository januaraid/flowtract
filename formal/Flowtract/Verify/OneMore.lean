import Flowtract.Verify.ProductRun

/-!
# Flowtract.Verify.OneMore — a run with one more proof that uses an assumption nobody stated

`unstated_evidence_no_effect` compares two requests under the same checkers. The checkers of a product run are built from the evidence of
the run, so one more proof changes them too. Here both sides are runs of the product (`outcome`): the input, and the input with one more
item of evidence, the facts about it, and the constants only that item names.
-/

namespace Flowtract.Verify

/-- 意味: 入力 `i` の、名前で挙げられた定数の表の最後に、`cs` を足した入力。ほかは同じ。 -/
def Input.more (i : Input) (cs : List Spec.ConstInfo) : Input := { i with consts := i.consts ++ cs }

/-- 意味: 証拠 `e` と事実 `f` について、入力 `i` の実行で決まること。 -/
def Input.one (i : Input) (e : Spec.Evidence) (f : Option EvidenceFact) : Entry :=
  { evidence := e
    fact := f
    expected := expected i.system e
    goal := (i.propOf e).map fun p => genGoal i.spec i.impl.version p (i.goalRefs e p)
    stated := (i.propOf e).map i.spec.statedFor
    used := i.usedRefs e }

/-- 意味: 証拠 `o` が、前提の並び `as` が両立することの証明として、識別値 `d` の定理を挙げているか。 -/
def Entry.names (o : Entry) (as : AssumptionSet) (d : Digest) : Prop :=
  o.evidence.counterexample = none ∧ ∃ f, o.fact = some f ∧
    (o.stated = some as ∧ f.witness.digest = d ∨ o.used = as ∧ ∃ w, f.usedWitness = some w ∧ w.digest = d)

/-- **What the two items say of one theorem is the same.** The answers are given per theorem and goal, so an item that names the same
theorem for the same goal got the same answers.

意味: 証拠 `n` と `o` が同じ定理を挙げているとき、その定理について確かめた答えが同じであること。公理の確認、同じ目標の証明としての受理、
同じ前提の並びの両立の証明としての受理のそれぞれについて述べる。違う定理を挙げていれば、何も求めない。 -/
structure Entry.SameAnswers (n o : Entry) : Prop where
  /-- 意味: 同じ定理なら、認められた公理だけに依存するかどうかが同じである。 -/
  clean : o.proofDigest = n.proofDigest → o.proofClean = n.proofClean
  /-- 意味: 同じ定理を同じ目標について挙げ、`n` で受理されたなら、`o` でも受理された。 -/
  accepted : o.evidence.counterexample = none → o.goal = n.goal → o.proofDigest = n.proofDigest → n.proofAccepted = true → o.proofAccepted = true
  /-- 意味: 両立の証明として同じ定理を同じ前提の並びについて挙げ、`n` で受理されたなら、`o` でも受理された。 -/
  witnessed : ∀ as d, o.names as d → n.witnesses as d = true → o.witnesses as d = true

private theorem inj_of_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => by cases h
  | x :: xs, hd, a, b, ha, hb, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hd
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', h.symm⟩) h1
    · exact absurd (List.mem_map.2 ⟨a, ha', h⟩) h1
    · exact inj_of_nodup h2 ha' hb' h

theorem any_snoc {α : Type} (xs : List α) (x : α) (p : α → Bool) : (xs ++ [x]).any p = (p x || xs.any p) := by
  simp [Bool.or_comm]

theorem all_snoc {α : Type} (xs : List α) (x : α) (p : α → Bool) : (xs ++ [x]).all p = (p x && xs.all p) := by
  simp [Bool.and_comm]

theorem entries_one (i : Input) (e : Spec.Evidence) (f : Option EvidenceFact) (hl : i.facts.length = i.evidence.length) :
    entries (i.add e f) = entries i ++ [i.one e f] := by
  unfold entries Input.add Input.one
  simp only [List.zipIdx_append, List.map_append, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil]
  congr 1
  · refine List.map_congr_left fun x hx => ?_
    have hk : x.2 < i.facts.length := by
      have := List.snd_lt_of_mem_zipIdx hx
      omega
    simp only [List.getElem?_append_left hk]
    rfl
  · simp [← hl]
    exact ⟨rfl, rfl, rfl⟩

theorem request_one (i : Input) (e : Spec.Evidence) (f : Option EvidenceFact) (hl : i.facts.length = i.evidence.length) :
    request (i.add e f) = { request i with evidence := (request i).evidence ++ [(i.one e f).toEvidence i] } := by
  unfold request
  rw [entries_one i e f hl, List.map_append]
  rfl

theorem entry_shape {i : Input} {o : Entry} (h : o ∈ entries i) :
    o.goal = (i.propOf o.evidence).map (fun p => genGoal i.spec i.impl.version p (i.goalRefs o.evidence p)) ∧
      o.stated = (i.propOf o.evidence).map i.spec.statedFor ∧ o.used = i.usedRefs o.evidence := by
  unfold entries at h
  obtain ⟨⟨a, k⟩, -, rfl⟩ := List.mem_map.1 h
  exact ⟨rfl, rfl, rfl⟩

theorem propOf_eq {i : Input} (hwf : i.spec.WellFormed) {e : Spec.Evidence} {p : PropSpec} (hp : p ∈ i.spec.propositions)
    (hk : (e.proposition, e.kind) = p.key) : i.propOf e = some p := by
  unfold Input.propOf
  cases hq : i.spec.propositions.find? (fun p => p.key == (e.proposition, e.kind)) with
  | none => exact absurd (List.find?_eq_none.1 hq p hp) (by simp [hk])
  | some q =>
    have h1 : q.key = (e.proposition, e.kind) := by simpa using List.find?_some hq
    exact congrArg some (inj_of_nodup hwf.1 (List.mem_of_find?_eq_some hq) hp (h1.trans hk))

theorem Entry.used_toEvidence (i : Input) (o : Entry) (h : o.evidence.counterexample = none) :
    (o.toEvidence i).artifact = .proof o.proofDigest o.used := by
  unfold Entry.toEvidence; simp [h]

/-- The observation of an item of the run does not change. -/
theorem observe_add {i : Input} (L : Project) {e : Spec.Evidence} {f : Option EvidenceFact} (hl : i.facts.length = i.evidence.length) (hwf : i.spec.WellFormed)
    (hc : e.counterexample = none) (hs : ∀ o ∈ entries i, (i.one e f).SameAnswers o) {o : Entry} (ho : o ∈ entries i)
    {p : PropSpec} (hp : p ∈ i.spec.propositions) (hk : (o.toEvidence i).key = p.key) :
    observeWith (checkers (i.add e f) L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p) (o.toEvidence i).goal
        (o.toEvidence i).artifact (o.toEvidence i).statedSat (o.toEvidence i).usedSat =
      observeWith (checkers i L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p) (o.toEvidence i).goal
        (o.toEvidence i).artifact (o.toEvidence i).statedSat (o.toEvidence i).usedSat := by
  have hpo := propOf_eq hwf hp hk
  obtain ⟨hg, hst, hu⟩ := entry_shape ho
  rw [hpo] at hg hst
  simp only [Option.map_some] at hg hst
  have hS := hs o ho
  have hn : (i.one e f).refutes = false := by unfold Entry.refutes Input.one; simp [hc]
  have hcx : ∀ g w, (checkers (i.add e f) L).counterexample g w = (checkers i L).counterexample g w := fun g w => by
    show (entries (i.add e f)).any _ = (entries i).any _
    rw [entries_one i e f hl, any_snoc, hn]; simp
  have hsat : ∀ as d, o.names as d → (checkers (i.add e f) L).satWitness as d = (checkers i L).satWitness as d := fun as d hnm => by
    show (entries (i.add e f)).any _ = (entries i).any _
    rw [entries_one i e f hl, any_snoc]
    cases hw : (i.one e f).witnesses as d with
    | false => simp
    | true => exact (List.any_eq_true.2 ⟨o, ho, hS.witnessed as d hnm hw⟩).symm
  cases hoc : o.evidence.counterexample with
  | some c =>
    have ha : (o.toEvidence i).artifact = .counterexample o.proofDigest := by unfold Entry.toEvidence; simp [hoc]
    rw [ha]
    simp only [observeWith, hcx]
  | none =>
    rw [Entry.used_toEvidence i o hoc]
    simp only [observeWith]
    have hgo : o.goal = some (genGoal i.spec i.impl.version p o.used) := by
      rw [hg, hu]; unfold Input.goalRefs; simp [hoc]
    have hkern : ((checkers (i.add e f) L).kernel (genGoal i.spec i.impl.version p o.used) o.proofDigest) =
        ((checkers i L).kernel (genGoal i.spec i.impl.version p o.used) o.proofDigest) := by
      show (entries (i.add e f)).any _ = (entries i).any _
      rw [entries_one i e f hl, any_snoc]
      cases hw : ((i.one e f).goal == some (genGoal i.spec i.impl.version p o.used) && (i.one e f).proofDigest == o.proofDigest &&
          (i.one e f).proofAccepted) with
      | false => simp
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        refine (List.any_eq_true.2 ⟨o, ho, ?_⟩).symm
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨hgo, trivial⟩, hS.accepted hoc (hgo.trans hw.1.1.symm) hw.1.2.symm hw.2⟩
    have haud : (checkers (i.add e f) L).audit o.proofDigest = (checkers i L).audit o.proofDigest := by
      show ((entries (i.add e f)).any _ && (entries (i.add e f)).all _) = ((entries i).any _ && (entries i).all _)
      rw [entries_one i e f hl, any_snoc, all_snoc]
      have h1 : (entries i).any (fun en => en.proofDigest == o.proofDigest) = true := List.any_eq_true.2 ⟨o, ho, by simp⟩
      rw [h1]
      simp only [Bool.or_true, Bool.true_and]
      by_cases hd : o.proofDigest = (i.one e f).proofDigest
      · cases hcl : (i.one e f).proofClean with
        | true => simp
        | false =>
          have h2 := (hS.clean hd).trans hcl
          have h3 : (entries i).all (fun en => en.proofDigest != o.proofDigest || en.proofClean) = false :=
            List.all_eq_false.2 ⟨o, ho, by simp [h2]⟩
          rw [h3, Bool.and_false]
      · have : ((i.one e f).proofDigest != o.proofDigest) = true := by simpa using fun h => hd h.symm
        rw [this]; simp
    have hsS : satResult (checkers (i.add e f) L) (i.spec.statedFor p) (o.toEvidence i).statedSat =
        satResult (checkers i L) (i.spec.statedFor p) (o.toEvidence i).statedSat := by
      unfold Entry.toEvidence
      simp only [hoc]
      cases hf : o.fact with
      | none => rfl
      | some fo => simp only [satResult]; rw [hsat _ _ ⟨hoc, fo, hf, .inl ⟨hst, rfl⟩⟩]
    have hsU : satResult (checkers (i.add e f) L) o.used (o.toEvidence i).usedSat =
        satResult (checkers i L) o.used (o.toEvidence i).usedSat := by
      unfold Entry.toEvidence
      simp only [hoc]
      cases hf : o.fact with
      | none => rfl
      | some fo =>
        cases hw : fo.usedWitness with
        | none => simp [hw, satResult]
        | some w => simp only [Option.bind_some, hw, satResult]; rw [hsat _ _ ⟨hoc, fo, hf, .inr ⟨rfl, w, hw, rfl⟩⟩]
    rw [hkern, haud, hsS, hsU]

/-- No item of a run takes part in a conflict about whether assumptions can hold together. -/
theorem no_satConflict (i : Input) (L : Project) (r : Request) (p : PropSpec) : ¬ HasSatConflict (checkers i L) r p := by
  have hno : ∀ q e S, ¬ CarriesSat (checkers i L) r q e S .contradictory := by
    intro q e S h
    unfold CarriesSat statedSatOf usedSatOf at h
    have h1 := satResult_run i L (r.spec.statedFor q) e.statedSat
    have h2 := satResult_run i L e.artifact.used e.usedSat
    cases ha : e.artifact <;> simp only [ha, observeWith, Artifact.used, Observation.statedSat, Observation.usedSat] at h h2 <;>
      (repeat' split at h) <;> simp_all
  rintro ⟨⟨e, -, -, S, -, h⟩, -⟩
  rcases h with ⟨-, q, -, ⟨e', -, -, C, -, -, h⟩, -⟩ | ⟨h, -⟩
  · exact hno _ _ _ h
  · exact hno _ _ _ h

/-- What a run decides does not depend on the order of the evidence, nor on repetitions. -/
theorem report_order (c : Checkers) (r : Request) (xs : List ProofEvidence) (h : ∀ x, x ∈ xs ↔ x ∈ r.evidence) :
    (mkReport c { r with evidence := xs }).exitClass = (mkReport c r).exitClass ∧ verify c { r with evidence := xs } = verify c r ∧
    ∀ p, (HasAnomaly c { r with evidence := xs } p ↔ HasAnomaly c r p) ∧ rowResult c { r with evidence := xs } p = rowResult c r p := by
  have hV : ∀ p v, HasVerdict c { r with evidence := xs } p v = HasVerdict c r p v := fun p v => by unfold HasVerdict; simp only [h]
  have hA : ∀ p, HasAnomaly c { r with evidence := xs } p = HasAnomaly c r p := fun p => by
    unfold HasAnomaly HasConflict HasCheckedProof HasSatConflict HasSubContradiction HasSuperWitness
    simp only [hV, h]
    rfl
  have hR : ∀ p, rowResult c { r with evidence := xs } p = rowResult c r p := fun p => by
    have hpre : propositionPrecheck c { r with evidence := xs } p = propositionPrecheck c r p := rfl
    have hcol : outputColumnsOk c { r with evidence := xs } p = outputColumnsOk c r p := rfl
    unfold rowResult rowOutcome
    simp only [hpre, hcol, hA, hV]
    cases propositionPrecheck c r p <;> (repeat' split) <;> rfl
  have hob : obligationsOk c { r with evidence := xs } = obligationsOk c r := by
    unfold obligationsOk
    refine congrArg (fun g => r.spec.propositions.all g) (funext fun p => ?_)
    rw [Bool.eq_iff_iff, provedNoConflict_iff, provedNoConflict_iff]
    unfold ProvedNoConflict
    simp only [h]
  have hev : evidenceConsistentOk c { r with evidence := xs } = evidenceConsistentOk c r := by
    rw [Bool.eq_iff_iff, evidenceConsistentOk_iff, evidenceConsistentOk_iff]
    exact forall_congr' fun p => forall_congr' fun _ => not_congr (iff_of_eq (hA p))
  have hbi : bindingsOk { r with evidence := xs } = bindingsOk r := by
    unfold bindingsOk; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, h]
  have hma : evidenceMatchedOk { r with evidence := xs } = evidenceMatchedOk r := by
    unfold evidenceMatchedOk; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, h]
  have hcond : verifyConditions c { r with evidence := xs } = verifyConditions c r := by
    unfold verifyConditions; rw [hev, hob, hbi, hma]; rfl
  refine ⟨congrArg (exitClassOf VerifyCondition.exitClass) hcond, ?_, fun p => ⟨iff_of_eq (hA p), hR p⟩⟩
  rw [verify_eq_conditions, verify_eq_conditions, hcond]

/-- What is said of the report of a run with one more proof, for one table of constants and one library. -/
theorem report_one_more (i : Input) (L : Project) (e : Spec.Evidence) (f : Option EvidenceFact) (q : PropSpec) (a : Lean.Name)
    (hl : i.facts.length = i.evidence.length)
    (hwf : i.spec.WellFormed) (hc : e.counterexample = none) (hq : i.propOf e = some q) (ha : a ∈ e.used)
    (hn : Spec.refOf i.consts a ∉ i.spec.statedFor q) (hs : ∀ o ∈ entries i, (i.one e f).SameAnswers o) :
    (mkReport (checkers (i.add e f) L) (request (i.add e f))).exitClass = (mkReport (checkers i L) (request i)).exitClass ∧
    verify (checkers (i.add e f) L) (request (i.add e f)) = verify (checkers i L) (request i) ∧
    ∀ p ∈ i.spec.propositions,
      (HasAnomaly (checkers (i.add e f) L) (request (i.add e f)) p ↔ HasAnomaly (checkers i L) (request i) p) ∧
      rowResult (checkers (i.add e f) L) (request (i.add e f)) p = rowResult (checkers i L) (request i) p := by
  have hqm : q ∈ i.spec.propositions := List.mem_of_find?_eq_some hq
  have hqk : (e.proposition, e.kind) = q.key := by
    have := List.find?_some hq
    exact (by simpa using this : q.key = _).symm
  have hart := Entry.used_toEvidence i (i.one e f) hc
  have huns : ∀ p ∈ i.spec.propositions, ((i.one e f).toEvidence i).key = p.key →
      withinStated (i.spec.statedFor p) ((i.one e f).toEvidence i).artifact.used = false := by
    intro p hp hk
    cases (inj_of_nodup hwf.1 hqm hp (hqk.symm.trans hk))
    rw [hart]
    refine Bool.eq_false_iff.2 fun h => hn (withinStated_sub h _ ?_)
    exact List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  have h1 := unstated_evidence_no_effect (checkers (i.add e f) L) (request i) ((i.one e f).toEvidence i) rfl ⟨q, hqm, hqk⟩ huns
    fun p _ _ h => by
      have h1 := satResult_run (i.add e f) L ((request i).spec.statedFor p) ((i.one e f).toEvidence i).statedSat
      have h2 := satResult_run (i.add e f) L ((i.one e f).toEvidence i).artifact.used ((i.one e f).toEvidence i).usedSat
      unfold evidenceVerdict at h
      cases ha : ((i.one e f).toEvidence i).artifact <;> simp only [ha, observeWith, Artifact.used] at h h2 <;>
        simp only [classify] at h <;> (repeat' split at h) <;> simp_all
  have h1 : (mkReport (checkers (i.add e f) L) (request (i.add e f))).exitClass = (mkReport (checkers (i.add e f) L) (request i)).exitClass ∧
      verify (checkers (i.add e f) L) (request (i.add e f)) = verify (checkers (i.add e f) L) (request i) ∧ ∀ p ∈ i.spec.propositions,
        (HasAnomaly (checkers (i.add e f) L) (request (i.add e f)) p ↔ HasAnomaly (checkers (i.add e f) L) (request i) p) ∧
        rowResult (checkers (i.add e f) L) (request (i.add e f)) p = rowResult (checkers (i.add e f) L) (request i) p := by
    have hp := report_order (checkers (i.add e f) L) { request i with evidence := (i.one e f).toEvidence i :: (request i).evidence }
      ((request i).evidence ++ [(i.one e f).toEvidence i]) fun x => by simp [or_comm]
    rw [request_one i e f hl]
    exact ⟨hp.1.trans h1.1, hp.2.1.trans h1.2.1, fun p hm => ⟨(hp.2.2 p).1.trans (h1.2.2 p hm).1, (hp.2.2 p).2.trans (h1.2.2 p hm).2⟩⟩
  have hO : ∀ x ∈ (request i).evidence, ∀ p ∈ i.spec.propositions, x.key = p.key →
      observeWith (checkers (i.add e f) L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p) x.goal x.artifact x.statedSat x.usedSat =
        observeWith (checkers i L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p) x.goal x.artifact x.statedSat x.usedSat := by
    intro x hx p hp hk
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    exact observe_add L hl hwf hc hs ho hp hk
  have hV : ∀ p ∈ i.spec.propositions, ∀ v, HasVerdict (checkers (i.add e f) L) (request i) p v ↔ HasVerdict (checkers i L) (request i) p v :=
    fun p hp v => exists_congr fun x => and_congr_right fun hx => and_congr_right fun hk =>
      iff_of_eq (congrArg (fun o => classify o = v) (hO x hx p hp hk))
  have hP : ∀ p ∈ i.spec.propositions, HasCheckedProof (checkers (i.add e f) L) (request i) p ↔ HasCheckedProof (checkers i L) (request i) p :=
    fun p hp => exists_congr fun x => and_congr_right fun hx => and_congr_right fun hk =>
      iff_of_eq (congrArg (fun o => Observation.checkedProof o = true) (hO x hx p hp hk))
  have hA : ∀ p ∈ i.spec.propositions, HasAnomaly (checkers (i.add e f) L) (request i) p ↔ HasAnomaly (checkers i L) (request i) p := by
    intro p hp
    have hC : HasConflict (checkers (i.add e f) L) (request i) p ↔ HasConflict (checkers i L) (request i) p :=
      and_congr Iff.rfl (and_congr (hP p hp) (hV p hp _))
    exact or_congr hC (iff_of_false (no_satConflict _ L _ p) (no_satConflict _ L _ p))
  have hR : ∀ p ∈ i.spec.propositions, rowResult (checkers (i.add e f) L) (request i) p = rowResult (checkers i L) (request i) p := by
    intro p hp
    have hpre : propositionPrecheck (checkers (i.add e f) L) (request i) p = propositionPrecheck (checkers i L) (request i) p := rfl
    have hcol : outputColumnsOk (checkers (i.add e f) L) (request i) p = outputColumnsOk (checkers i L) (request i) p := rfl
    unfold rowResult rowOutcome
    rw [hpre, hcol]
    simp only [hA p hp, hV p hp]
    cases propositionPrecheck (checkers i L) (request i) p <;> (repeat' split) <;> rfl
  have hob : obligationsOk (checkers (i.add e f) L) (request i) = obligationsOk (checkers i L) (request i) := by
    unfold obligationsOk
    refine Bool.eq_iff_iff.2 ?_
    simp only [List.all_eq_true]
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    refine iff_of_eq (congrArg (· = true) ?_)
    have e1 : ∀ x ∈ (request i).evidence, (x.key == p.key) = true → evidenceVerdict (checkers (i.add e f) L) i.spec i.impl.version p x =
        evidenceVerdict (checkers i L) i.spec i.impl.version p x := fun x hx hk => congrArg classify (hO x hx p hp (by simpa using hk))
    rw [Bool.eq_iff_iff, provedNoConflict_iff, provedNoConflict_iff]
    exact and_congr (exists_congr fun x => and_congr_right fun hx => and_congr_right fun hk => iff_of_eq (congrArg (· = Verdict.proved) (e1 x hx hk)))
      (forall_congr' fun x => forall_congr' fun hx => forall_congr' fun hk =>
        iff_of_eq (congrArg (fun v => v ≠ Verdict.refuted ∧ v ≠ Verdict.invalidAssumptions) (e1 x hx hk)))
  have hev : evidenceConsistentOk (checkers (i.add e f) L) (request i) = evidenceConsistentOk (checkers i L) (request i) := by
    rw [Bool.eq_iff_iff, evidenceConsistentOk_iff, evidenceConsistentOk_iff]
    exact forall_congr' fun p => forall_congr' fun hp => not_congr (hA p hp)
  have hcond : verifyConditions (checkers (i.add e f) L) (request i) = verifyConditions (checkers i L) (request i) := by
    unfold verifyConditions; rw [hev, hob]; rfl
  refine ⟨h1.1.trans ?_, h1.2.1.trans ?_, fun p hp => ⟨(h1.2.2 p hp).1.trans (hA p hp), (h1.2.2 p hp).2.trans (hR p hp)⟩⟩
  · exact congrArg (exitClassOf VerifyCondition.exitClass) hcond
  · rw [verify_eq_conditions, verify_eq_conditions, hcond]

/-! ## The library, where the specification asks it -/

/-- What a report decides asks the library for the statements and the assumptions of the specification only. -/
theorem report_lib (c : Checkers) (M : ReqLib) (r : Request) (h1 : ∀ p ∈ r.spec.propositions, M.req p.statement = c.lib.req p.statement)
    (h2 : ∀ a ∈ r.spec.allAssumptions, M.assume a = c.lib.assume a) (n1 : ∀ p, ¬ HasSatConflict c r p) (n2 : ∀ p, ¬ HasSatConflict (c.withLib M) r p) :
    (mkReport (c.withLib M) r).exitClass = (mkReport c r).exitClass ∧ verify (c.withLib M) r = verify c r ∧
    ∀ p ∈ r.spec.propositions, (HasAnomaly (c.withLib M) r p ↔ HasAnomaly c r p) ∧ rowResult (c.withLib M) r p = rowResult c r p := by
  have hreq : ∀ p ∈ r.spec.propositions, reqTypeOk (c.withLib M) r p = reqTypeOk c r p := fun p hp => by
    unfold reqTypeOk; rw [show (c.withLib M).lib.req p.statement = c.lib.req p.statement from h1 p hp]; rfl
  have hcol : ∀ p ∈ r.spec.propositions, outputColumnsOk (c.withLib M) r p = outputColumnsOk c r p := fun p hp => by
    unfold outputColumnsOk; rw [show (c.withLib M).lib.req p.statement = c.lib.req p.statement from h1 p hp]; rfl
  have hall : ∀ {α : Type} {l : List α} {f g : α → Bool}, (∀ x ∈ l, f x = g x) → l.all f = l.all g := fun h => by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]
  have hpre : ∀ p ∈ r.spec.propositions, propositionPrecheck (c.withLib M) r p = propositionPrecheck c r p := fun p hp => by
    unfold propositionPrecheck; rw [hreq p hp]; rfl
  have hA : ∀ p ∈ r.spec.propositions, HasAnomaly (c.withLib M) r p ↔ HasAnomaly c r p := fun p hp =>
    or_congr (by unfold HasConflict; rw [hpre p hp]; exact Iff.rfl) (iff_of_false (n2 p) (n1 p))
  have hsc : assumptionsScopedOk (c.withLib M) r = assumptionsScopedOk c r := by
    unfold assumptionsScopedOk
    show (match c.graph r.impl.version.compiledArtifact with | some g => _ | none => _) = _
    cases c.graph r.impl.version.compiledArtifact with
    | none => rfl
    | some g => exact hall fun a ha => by rw [show (c.withLib M).lib.assume a = c.lib.assume a from h2 a ha]; rfl
  have hty : typesOk (c.withLib M) r = typesOk c r := by
    unfold typesOk
    rw [hsc, hall hreq, hall (f := fun a => ((c.withLib M).lib.assume a).isSome) (g := fun a => (c.lib.assume a).isSome) fun a ha => by
      rw [show (c.withLib M).lib.assume a = c.lib.assume a from h2 a ha]]
  have hco : columnsOk (c.withLib M) r = columnsOk c r := hall hcol
  have hev : evidenceConsistentOk (c.withLib M) r = evidenceConsistentOk c r := by
    rw [Bool.eq_iff_iff, evidenceConsistentOk_iff, evidenceConsistentOk_iff]
    exact forall_congr' fun p => forall_congr' fun hp => not_congr (hA p hp)
  have hcond : verifyConditions (c.withLib M) r = verifyConditions c r := by
    unfold verifyConditions; rw [hev, hty, hco]; rfl
  refine ⟨congrArg (exitClassOf VerifyCondition.exitClass) hcond, ?_, fun p hp => ⟨hA p hp, ?_⟩⟩
  · rw [verify_eq_conditions, verify_eq_conditions, hcond]
  · have hV : ∀ v, HasVerdict (c.withLib M) r p v ↔ HasVerdict c r p v := fun _ => Iff.rfl
    unfold rowResult rowOutcome
    simp only [hpre p hp, hcol p hp, hA p hp, hV]
    cases propositionPrecheck c r p <;> (repeat' split) <;> rfl

/-! ## More constants in the table -/

/-- 意味: 入力 `i` の要件体系と証拠が、名前で挙げている定数。 -/
def Input.named (i : Input) : List Lean.Name := i.system.statements ++ i.system.assumptions ++ i.evidence.flatMap (·.used)

section
variable {i : Input} {cs : List Spec.ConstInfo} (hcs : ∀ c ∈ cs, ∀ n ∈ i.named, c.name.toString ≠ n.toString)
include hcs

theorem lookup_more {n : Lean.Name} (hn : n ∈ i.named) : Spec.lookup (i.consts ++ cs) n = Spec.lookup i.consts n := by
  unfold Spec.lookup
  rw [List.find?_append, show cs.find? (·.name == n) = none from List.find?_eq_none.2 fun c hc h =>
    hcs c hc n hn (congrArg Lean.Name.toString (by simpa using h)), Option.or_none]

theorem refOf_more {n : Lean.Name} (hn : n ∈ i.named) : Spec.refOf (i.consts ++ cs) n = Spec.refOf i.consts n := by
  unfold Spec.refOf; rw [lookup_more hcs hn]

omit hcs in
theorem named_statement {n : Lean.Name} (h : n ∈ i.system.statements) : n ∈ i.named := List.mem_append_left _ (List.mem_append_left _ h)
omit hcs in
theorem named_assumption {n : Lean.Name} (h : n ∈ i.system.assumptions) : n ∈ i.named := List.mem_append_left _ (List.mem_append_right _ h)
omit hcs in
theorem named_used {e : Spec.Evidence} (he : e ∈ i.evidence) {n : Lean.Name} (h : n ∈ e.used) : n ∈ i.named :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, h⟩)

omit hcs in
theorem named_proposition {p : Spec.Proposition} (hp : p ∈ i.system.allPropositions) :
    p.statement ∈ i.system.statements ∧ ∀ n ∈ p.assumptions, n ∈ i.system.assumptions := by
  rcases List.mem_append.1 hp with hp | hp
  · exact ⟨List.mem_map_of_mem hp, fun n hn => List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, hn⟩)⟩
  · unfold Spec.System.runProposition at hp
    cases hh : i.system.propositions.head? with
    | none => simp [hh] at hp
    | some p0 =>
      simp only [hh, Option.map_some, Option.toList_some, List.mem_singleton] at hp
      subst hp
      have h0 : p0 ∈ i.system.propositions := List.mem_of_head? hh
      refine ⟨List.mem_map.2 ⟨p0, h0, rfl⟩, fun n hn => List.mem_append_right _ ?_⟩
      simpa using (List.mem_filter.1 hn).1

theorem spec_more : (i.more cs).spec = i.spec := by
  have hp : (i.system.allPropositions.map fun p => (⟨p.id, p.kind, (Spec.refOf (i.consts ++ cs) p.statement).2,
      p.assumptions.map (Spec.refOf (i.consts ++ cs))⟩ : PropSpec)) =
      i.system.allPropositions.map fun p => ⟨p.id, p.kind, (Spec.refOf i.consts p.statement).2, p.assumptions.map (Spec.refOf i.consts)⟩ :=
    List.map_congr_left fun p hp => by
      obtain ⟨h1, h2⟩ := named_proposition hp
      rw [refOf_more hcs (named_statement h1), List.map_congr_left fun n hn => refOf_more hcs (named_assumption (h2 n hn))]
  have hc : i.system.commonAssumptions.map (Spec.refOf (i.consts ++ cs)) = i.system.commonAssumptions.map (Spec.refOf i.consts) :=
    List.map_congr_left fun n hn => refOf_more hcs (named_assumption (List.mem_append_left _ hn))
  show i.system.identity (i.consts ++ cs) i.specDigest i.premises = i.system.identity i.consts i.specDigest i.premises
  unfold Spec.System.identity
  rw [hp, hc]

theorem usedRefs_more {e : Spec.Evidence} (he : e ∈ i.evidence) : (i.more cs).usedRefs e = i.usedRefs e :=
  congrArg (i.premises ++ ·) (List.map_congr_left fun _ hn => refOf_more hcs (named_used he hn))

theorem entries_more : entries (i.more cs) = entries i := by
  unfold entries
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨e, k⟩ := x
  have he : e ∈ i.evidence := List.fst_mem_of_mem_zipIdx hx
  have hu := usedRefs_more hcs he
  have hs := spec_more hcs
  have hp : (i.more cs).propOf e = i.propOf e := by unfold Input.propOf; rw [hs]
  have hg : ∀ p, (i.more cs).goalRefs e p = i.goalRefs e p := fun p => by unfold Input.goalRefs; rw [hs, hu]
  show Entry.mk _ _ _ _ _ _ = Entry.mk _ _ _ _ _ _
  rw [hp, hu, hs]
  simp only [hg]
  rfl

theorem request_more : request (i.more cs) = request i := by
  have hs := spec_more hcs
  have ht : ∀ o, Entry.toEvidence (i.more cs) o = Entry.toEvidence i o := fun o => by unfold Entry.toEvidence; rw [hs]; rfl
  unfold request
  rw [entries_more hcs, hs, funext ht]
  rfl

theorem checkers_more (L : Project) : checkers (i.more cs) L = checkers i L := by
  unfold checkers
  rw [entries_more hcs, spec_more hcs]
  rfl

theorem fault_more : fault (i.more cs) = fault i := by
  have hl : ∀ n ∈ i.named, Spec.lookup (i.more cs).consts n = Spec.lookup i.consts n := fun n hn => lookup_more hcs hn
  have hst : ∀ n ∈ i.system.statements, Spec.lookup (i.more cs).consts n = Spec.lookup i.consts n := fun n hn => hl n (named_statement hn)
  have has : ∀ n ∈ i.system.assumptions, Spec.lookup (i.more cs).consts n = Spec.lookup i.consts n := fun n hn => hl n (named_assumption hn)
  have flat : ∀ {α β : Type} {l : List α} {f g : α → List β}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := fun h => by
    simp only [List.flatMap, List.map_congr_left h]
  have hlook : lookedNames i.system (i.more cs).consts = lookedNames i.system i.consts := flat fun n hn => by rw [hst n hn]
  have h1 : deliverable (i.more cs) = deliverable i := by
    unfold deliverable
    rw [show lookedNames (i.more cs).system (i.more cs).consts = lookedNames i.system i.consts from hlook]
    rfl
  have hsc : ∀ n ∈ i.system.statements, Spec.statedColumns (i.more cs).consts n = Spec.statedColumns i.consts n := fun n hn => by
    unfold Spec.statedColumns; rw [hst n hn]
  have hfs : ∀ {α β : Type} {l : List α} {f g : α → Option β}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g := by
    intro α β l f g h
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.findSome?_cons, List.findSome?_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]
  have hfm : ∀ {α β : Type} {l : List α} {f g : α → Option β}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
    intro α β l f g h
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.filterMap_cons, List.filterMap_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]
  have hfi : ∀ {α : Type} {l : List α} {f g : α → Bool}, (∀ x ∈ l, f x = g x) → l.find? f = l.find? g := by
    intro α l f g h
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.find?_cons, List.find?_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]
  have hoc : i.system.outputColumns (i.more cs).consts = i.system.outputColumns i.consts := hfs hsc
  have h2 : i.system.statementFaults (i.more cs).consts = i.system.statementFaults i.consts := by
    unfold Spec.System.statementFaults Spec.System.columnProblems
    rw [hoc, hfi (f := fun m => (Spec.statedColumns (i.more cs).consts m).isSome) (g := fun m => (Spec.statedColumns i.consts m).isSome)
      fun n hn => by rw [hsc n hn]]
    congr 1
    · exact hfm fun n hn => by unfold Spec.statementProblem; rw [hst n (by simpa using hn)]
    · exact flat fun n hn => by rw [hsc n (by simpa using hn)]
  have h3 : nameFaults (i.more cs) = nameFaults i := hfm fun n hn => by rw [has n hn]; rfl
  have h4 : lookedFaults (i.more cs) = lookedFaults i := flat fun n hn => by rw [hst n hn]; rfl
  have h5 : momentFaults (i.more cs) = momentFaults i := flat fun n hn => by
    rw [show Spec.lookup (i.more cs).consts n = Spec.lookup i.consts n from (List.mem_append.1 hn).elim (hst n) (has n)]; rfl
  have h6 : premisesOk (i.more cs) = premisesOk i := by
    have : ((i.system.assumptions ++ i.evidence.flatMap (·.used)).all fun n => !i.premises.contains (Spec.refOf (i.more cs).consts n)) =
        (i.system.assumptions ++ i.evidence.flatMap (·.used)).all fun n => !i.premises.contains (Spec.refOf i.consts n) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun n => forall_congr' fun hn => ?_
      rw [show Spec.refOf (i.more cs).consts n = Spec.refOf i.consts n from refOf_more hcs ((List.mem_append.1 hn).elim named_assumption
        fun h => List.mem_append_right _ h)]
    unfold premisesOk
    exact congrArg (fun b => decide i.premises.Nodup && b && decide (Flowtract.Pipeline.pipelineNodes (resolveOf i.closure i.stages) i.closure = some i.stages)) this
  unfold fault
  rw [h1, h3, h4, h5, h6, show (i.more cs).system.statementFaults (i.more cs).consts = i.system.statementFaults i.consts from h2]
  rfl

end

/-- The library of shapes says of the statements and the assumptions of the specification the same with more constants. -/
theorem lib_more {i : Input} {cs : List Spec.ConstInfo} (hcs : ∀ c ∈ cs, ∀ n ∈ i.named, c.name.toString ≠ n.toString) (hf : fault i = none) :
    (∀ p ∈ i.spec.propositions, (libOf (i.consts ++ cs)).req p.statement = (libOf i.consts).req p.statement) ∧
    ∀ a ∈ i.spec.allAssumptions, a ∈ i.premises ∨ (libOf (i.consts ++ cs)).assume a = (libOf i.consts).assume a := by
  have hempty : (i.system.statementFaults i.consts) = [] := by
    unfold fault at hf
    repeat' split at hf
    all_goals first | (cases hf; done) | skip
    rename_i h _ _
    simpa using h
  constructor
  · intro p hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    have hs := (named_proposition hp0).1
    have hno : Spec.statementProblem i.consts p0.statement = none := by
      have := (List.append_eq_nil_iff.1 hempty).1
      exact List.filterMap_eq_nil_iff.1 this _ (by simpa using hs)
    show (libOf (i.consts ++ cs)).req (Spec.refOf i.consts p0.statement).2 = (libOf i.consts).req (Spec.refOf i.consts p0.statement).2
    unfold Spec.statementProblem at hno
    cases hc : Spec.lookup i.consts p0.statement with
    | none => simp [hc] at hno
    | some c =>
      have hm : c ∈ i.consts := List.mem_of_find?_eq_some hc
      have hr : (Spec.refOf i.consts p0.statement).2 = c.digest := by simp [Spec.refOf, hc]
      rw [hr]
      unfold libOf
      simp only
      split
      · rfl
      · rw [List.findSome?_append]
        cases hsh : c.shape with
        | statement t cols =>
          refine Option.or_of_isSome (List.findSome?_isSome_iff.2 ⟨c, hm, by simp [hsh]⟩)
        | _ => simp [hc, hsh] at hno
  · intro a ha
    have key : ∀ n ∈ i.system.assumptions, (libOf (i.consts ++ cs)).assume (Spec.refOf i.consts n) = (libOf i.consts).assume (Spec.refOf i.consts n) := by
      intro n hn
      unfold libOf
      simp only
      split
      · rfl
      · rw [List.findSome?_append, show List.findSome? _ cs = none from List.findSome?_eq_none_iff.2 fun c hc => ?_, Option.or_none]
        have := hcs c hc n (named_assumption hn)
        cases c.shape <;> simp [Spec.refOf, this]
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact .inl ha
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
        exact .inr (key n (List.mem_append_left _ hn))
    · obtain ⟨p, hp, hap⟩ := List.mem_flatMap.1 ha
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hap
      exact .inr (key n ((named_proposition hp0).2 n hn))

/-! ## The run of the product -/

/-- 意味: 証拠 1 件が挙げた定理のどれかについて、カーネルが答えを返さなかったこと。型の一致か、カーネルでの再検査の、どちらかの問いについて。

例: 証明の再検査が、資源の上限で止まった。 -/
def Unanswered (f : Option EvidenceFact) : Prop :=
  ∃ x, f = some x ∧ ∃ t, (t = x.proof ∨ t = x.witness ∨ x.usedWitness = some t) ∧ ∃ d, t.typeMatches = .failed d ∨ t.replayed = .failed d

theorem checkFailure_add (i : Input) (e : Spec.Evidence) (f : Option EvidenceFact) :
    checkFailure (i.add e f) = (checkFailure i).or (checkFailure { i with facts := [f] }) := by
  unfold checkFailure Input.add
  rw [List.findSome?_append]

/-- 意味: 1 つの定理についての、答えの無かった理由。型の一致の問い、再検査の問いの順に見る。 -/
private def said (t : TheoremFact) : Option String :=
  let ofCheck : Check → Option String := fun
    | .failed d => some d
    | _ => none
  (ofCheck t.typeMatches).orElse fun _ => ofCheck t.replayed

private theorem said_iff (t : TheoremFact) : said t ≠ none ↔ ∃ d, t.typeMatches = .failed d ∨ t.replayed = .failed d := by
  unfold said
  cases t.typeMatches <;> cases t.replayed <;> simp [Option.orElse]

theorem checkFailure_one (i : Input) (f : Option EvidenceFact) : checkFailure { i with facts := [f] } ≠ none ↔ Unanswered f := by
  cases f with
  | none => simp [checkFailure, Unanswered]
  | some x =>
    have h : checkFailure { i with facts := [some x] } = ((said x.proof).orElse fun _ => said x.witness).orElse fun _ => x.usedWitness.bind said := by
      unfold checkFailure
      rw [List.findSome?_cons, List.findSome?_nil]
      split <;> rename_i h <;> exact h.symm
    rw [h]
    have split3 : ∀ a b c : Option String, ((a.orElse fun _ => b).orElse fun _ => c) ≠ none ↔ a ≠ none ∨ b ≠ none ∨ c ≠ none := fun a b c => by
      cases a <;> cases b <;> cases c <;> simp [Option.orElse]
    rw [split3, said_iff, said_iff]
    unfold Unanswered
    constructor
    · rintro (h | h | h)
      · exact ⟨x, rfl, _, .inl rfl, h⟩
      · exact ⟨x, rfl, _, .inr (.inl rfl), h⟩
      · cases hu : x.usedWitness with
        | none => simp [hu] at h
        | some u => exact ⟨x, rfl, u, .inr (.inr hu), (said_iff u).1 (by simpa [hu] using h)⟩
    · rintro ⟨y, hy, t, ht, h⟩
      cases hy
      rcases ht with rfl | rfl | ht
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (by rw [ht]; exact (said_iff t).2 h))

/-- 題名: 仕様に明示されていない前提を使う証明が 1 件多い実行の終わり方は、その証明の問いにカーネルが答えていれば、それが無い実行と同じである。答えていなければ、終了コード 5 で終わる

比べるのは、製品の 2 つの実行の終わり方（`outcome`）である。どちらでも、依頼も、証明を検査する側の答えも、その実行の証拠と事実と定数の表から
作られる。足す証明について受理されたかどうか、公理や両立の証明がどうだったかは、問わない。足す証明だけが挙げる定数は、足した実行の表にだけ在る。
ほかの証拠と同じ定理を挙げているときは、その定理について確かめた答えが同じであることを仮定する。

変数:
* `i` — 検証の入力
* `cs` — 足す証拠だけが名前で挙げる定数。無ければ空。例: 仕様に無い前提の定義
* `e` — 足す証拠。例: 仕様に無い前提を使う証明
* `f` — 足す証拠について確かめた事実。確かめられなければ、無い
* `q` — 足す証拠が述べる命題
* `a` — 足す証拠が使う、仕様に無い前提
* `c` — 足した定数
* `n` — 要件体系か証拠が挙げる名前
* `o` — もとの実行の証拠
* `p` — 仕様の命題 -/
theorem run_one_more_unstated (i : Input) (cs : List Spec.ConstInfo) (e : Spec.Evidence) (f : Option EvidenceFact) (q : PropSpec) (a : Lean.Name)
    (hl : i.facts.length = i.evidence.length) (hcs : ∀ c ∈ cs, ∀ n ∈ i.named, c.name.toString ≠ n.toString)
    (hwf : i.spec.WellFormed) (hc : e.counterexample = none) (hq : i.propOf e = some q) (ha : a ∈ e.used)
    (hn : Spec.refOf (i.consts ++ cs) a ∉ i.spec.statedFor q) (hd : ∀ n ∈ e.used, Spec.refOf (i.consts ++ cs) n ∉ i.premises)
    (hs : ∀ o ∈ entries i, ((i.more cs).one e f).SameAnswers o) :
    (Unanswered f → Cli.exitCode (outcome ((i.more cs).add e f)) = 5) ∧
    (¬ Unanswered f → (outcome ((i.more cs).add e f)).exitClass = (outcome i).exitClass ∧
      (fault i = none → ∀ p ∈ i.spec.propositions,
        (HasAnomaly (checkers ((i.more cs).add e f) (libOf (i.consts ++ cs))) (request ((i.more cs).add e f)) p ↔
          HasAnomaly (checkers i (libOf i.consts)) (request i) p) ∧
        rowResult (checkers ((i.more cs).add e f) (libOf (i.consts ++ cs))) (request ((i.more cs).add e f)) p =
          rowResult (checkers i (libOf i.consts)) (request i) p)) := by
  constructor
  · intro hu
    have h := (checkFailure_one (i.more cs) f).2 hu
    have h2 : checkFailure ((i.more cs).add e f) ≠ none := by
      rw [checkFailure_add]
      cases checkFailure (i.more cs) <;> simp [h]
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h2
    exact (checkFailure_exit _ _ d hd).1
  · intro hu
    have h0 : checkFailure { i.more cs with facts := [f] } = none := Classical.byContradiction fun h => hu ((checkFailure_one (i.more cs) f).1 h)
    have hcf : checkFailure ((i.more cs).add e f) = checkFailure i := by
      rw [checkFailure_add, h0, Option.or_none]; rfl
    have hpr : premisesOk ((i.more cs).add e f) = premisesOk (i.more cs) := by
      have hx : (e.used.all fun n => !i.premises.contains (Spec.refOf (i.consts ++ cs) n)) = true :=
        List.all_eq_true.2 fun n hn => by simpa using hd n hn
      have : ((i.system.assumptions ++ (i.evidence ++ [e]).flatMap (·.used)).all fun n => !i.premises.contains (Spec.refOf (i.consts ++ cs) n)) =
          (i.system.assumptions ++ i.evidence.flatMap (·.used)).all fun n => !i.premises.contains (Spec.refOf (i.consts ++ cs) n) := by
        rw [List.flatMap_append, ← List.append_assoc, List.all_append, show [e].flatMap (·.used) = e.used by simp, hx, Bool.and_true]
      unfold premisesOk
      exact congrArg (fun b => decide i.premises.Nodup && b && decide (Flowtract.Pipeline.pipelineNodes (resolveOf i.closure i.stages) i.closure = some i.stages)) this
    have hf : fault ((i.more cs).add e f) = fault i := by
      rw [← fault_more hcs]
      unfold fault
      rw [hcf, hpr]
      rfl
    have hrep := report_one_more (i.more cs) (libOf (i.consts ++ cs)) e f q a hl (spec_more hcs ▸ hwf) hc
      (by unfold Input.propOf; rw [spec_more hcs]; exact hq) ha (by rw [spec_more hcs]; exact hn) (by rw [entries_more hcs]; exact hs)
    rw [request_more hcs, checkers_more hcs, spec_more hcs] at hrep
    have hlib : fault i = none → _ := fun h0 =>
      have hm := lib_more hcs h0
      report_lib (checkers i (libOf i.consts)) (checkers i (libOf (i.consts ++ cs))).lib (request i) hm.1 (fun a ha => by
        show (withPremises _ _).assume a = (withPremises _ _).assume a
        unfold withPremises
        simp only
        rcases hm.2 a ha with h | h
        · have hk : a ∈ (i.model.premises i.ref []).map (·.1) := by rw [Program.premises_refs]; exact h
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
          cases hfi : (i.model.premises i.ref []).find? (·.1 == x.1) with
          | none => exact absurd (List.find?_eq_none.1 hfi x hx) (by simp)
          | some y =>
            rw [show (libOf (i.consts ++ cs)).contracts = [] from rfl, show (libOf i.consts).contracts = [] from rfl, hfi]
        · rw [h]; rfl) (no_satConflict i _ _) (no_satConflict i (libOf (i.consts ++ cs)) _)
    constructor
    · unfold outcome outcomeWith
      rw [hf]
      cases h0 : fault i with
      | some o => rfl
      | none => exact hrep.1.trans (hlib h0).1
    · exact fun h0 p hp => ⟨(hrep.2.2 p hp).1.trans ((hlib h0).2.2 p hp).1, (hrep.2.2 p hp).2.trans ((hlib h0).2.2 p hp).2⟩

end Flowtract.Verify
