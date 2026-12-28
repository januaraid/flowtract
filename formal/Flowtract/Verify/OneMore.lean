import Flowtract.Verify.ProductRun

/-!
# Flowtract.Verify.OneMore — a run with one more proof that uses an assumption nobody stated

`unstated_evidence_no_effect` compares two requests under the same checkers. The checkers of a product run are built from the evidence of
the run, so one more proof changes them too. Here both sides are runs: the input, and the input with one more item of evidence and the
facts about it.
-/

namespace Flowtract.Verify

/-- 意味: 入力 `i` に、証拠 `e` と、それについて確かめた事実 `f` を 1 件足した入力。ほかは同じ。 -/
def Input.withOne (i : Input) (e : Spec.Evidence) (f : Option EvidenceFact) : Input :=
  { i with evidence := e :: i.evidence, facts := f :: i.facts }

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

theorem entries_withOne (i : Input) (e : Spec.Evidence) (f : Option EvidenceFact) :
    entries (i.withOne e f) = i.one e f :: entries i := by
  unfold entries Input.withOne Input.one
  simp only [List.zipIdx_cons, List.map_cons, List.getElem?_cons_zero, Option.join_some, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  rw [show (0 + 1) = 0 + 1 from rfl, List.zipIdx_succ, List.map_map]
  exact List.map_congr_left fun _ _ => rfl

theorem request_withOne (i : Input) (e : Spec.Evidence) (f : Option EvidenceFact) :
    request (i.withOne e f) = { request i with evidence := (i.one e f).toEvidence i :: (request i).evidence } := by
  unfold request
  rw [entries_withOne]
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
theorem observe_withOne {i : Input} (L : Project) {e : Spec.Evidence} {f : Option EvidenceFact} (hwf : i.spec.WellFormed)
    (hc : e.counterexample = none) (hs : ∀ o ∈ entries i, (i.one e f).SameAnswers o) {o : Entry} (ho : o ∈ entries i)
    {p : PropSpec} (hp : p ∈ i.spec.propositions) (hk : (o.toEvidence i).key = p.key) :
    observeWith (checkers (i.withOne e f) L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p) (o.toEvidence i).goal
        (o.toEvidence i).artifact (o.toEvidence i).statedSat (o.toEvidence i).usedSat =
      observeWith (checkers i L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p) (o.toEvidence i).goal
        (o.toEvidence i).artifact (o.toEvidence i).statedSat (o.toEvidence i).usedSat := by
  have hpo := propOf_eq hwf hp hk
  obtain ⟨hg, hst, hu⟩ := entry_shape ho
  rw [hpo] at hg hst
  simp only [Option.map_some] at hg hst
  have hS := hs o ho
  have hn : (i.one e f).refutes = false := by unfold Entry.refutes Input.one; simp [hc]
  have hcx : ∀ g w, (checkers (i.withOne e f) L).counterexample g w = (checkers i L).counterexample g w := fun g w => by
    show (entries (i.withOne e f)).any _ = (entries i).any _
    rw [entries_withOne, List.any_cons, hn]; simp
  have hsat : ∀ as d, o.names as d → (checkers (i.withOne e f) L).satWitness as d = (checkers i L).satWitness as d := fun as d hnm => by
    show (entries (i.withOne e f)).any _ = (entries i).any _
    rw [entries_withOne, List.any_cons]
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
    have hkern : ((checkers (i.withOne e f) L).kernel (genGoal i.spec i.impl.version p o.used) o.proofDigest) =
        ((checkers i L).kernel (genGoal i.spec i.impl.version p o.used) o.proofDigest) := by
      show (entries (i.withOne e f)).any _ = (entries i).any _
      rw [entries_withOne, List.any_cons]
      cases hw : ((i.one e f).goal == some (genGoal i.spec i.impl.version p o.used) && (i.one e f).proofDigest == o.proofDigest &&
          (i.one e f).proofAccepted) with
      | false => simp
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        refine (List.any_eq_true.2 ⟨o, ho, ?_⟩).symm
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨hgo, trivial⟩, hS.accepted hoc (hgo.trans hw.1.1.symm) hw.1.2.symm hw.2⟩
    have haud : (checkers (i.withOne e f) L).audit o.proofDigest = (checkers i L).audit o.proofDigest := by
      show ((entries (i.withOne e f)).any _ && (entries (i.withOne e f)).all _) = ((entries i).any _ && (entries i).all _)
      rw [entries_withOne, List.any_cons, List.all_cons]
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
    have hsS : satResult (checkers (i.withOne e f) L) (i.spec.statedFor p) (o.toEvidence i).statedSat =
        satResult (checkers i L) (i.spec.statedFor p) (o.toEvidence i).statedSat := by
      unfold Entry.toEvidence
      simp only [hoc]
      cases hf : o.fact with
      | none => rfl
      | some fo => simp only [satResult]; rw [hsat _ _ ⟨hoc, fo, hf, .inl ⟨hst, rfl⟩⟩]
    have hsU : satResult (checkers (i.withOne e f) L) o.used (o.toEvidence i).usedSat =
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

/-- 題名: 仕様に明示されていない前提を使う証明が 1 件多い実行でも、終了の大分類、検証の成否、どの命題の異常の有無と結果も、それが無い実行と同じである

比べるのは 2 つの実行である。どちらでも、依頼も、証明を検査する側の答えも、その実行の証拠と事実から作られる。足す証明について受理されたかどうか、
公理や両立の証明がどうだったかは、問わない。ほかの証拠と同じ定理を挙げているときは、その定理について確かめた答えが同じであることを仮定する。

変数:
* `i` — 検証の入力。足した証拠が名指す定数も、定数の表に入っている
* `L` — ライブラリ
* `e` — 足す証拠。例: 仕様に無い前提を使う証明
* `f` — 足す証拠について確かめた事実。確かめられなければ、無い
* `q` — 足す証拠が述べる命題
* `a` — 足す証拠が使う、仕様に無い前提
* `o` — もとの実行の証拠
* `p` — 仕様の命題 -/
theorem run_one_more_unstated (i : Input) (L : Project) (e : Spec.Evidence) (f : Option EvidenceFact) (q : PropSpec) (a : Lean.Name)
    (hwf : i.spec.WellFormed) (hc : e.counterexample = none) (hq : i.propOf e = some q) (ha : a ∈ e.used)
    (hn : Spec.refOf i.consts a ∉ i.spec.statedFor q) (hs : ∀ o ∈ entries i, (i.one e f).SameAnswers o) :
    (mkReport (checkers (i.withOne e f) L) (request (i.withOne e f))).exitClass = (mkReport (checkers i L) (request i)).exitClass ∧
    verify (checkers (i.withOne e f) L) (request (i.withOne e f)) = verify (checkers i L) (request i) ∧
    ∀ p ∈ i.spec.propositions,
      (HasAnomaly (checkers (i.withOne e f) L) (request (i.withOne e f)) p ↔ HasAnomaly (checkers i L) (request i) p) ∧
      rowResult (checkers (i.withOne e f) L) (request (i.withOne e f)) p = rowResult (checkers i L) (request i) p := by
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
  have h1 := unstated_evidence_no_effect (checkers (i.withOne e f) L) (request i) ((i.one e f).toEvidence i) rfl ⟨q, hqm, hqk⟩ huns
    fun p _ _ h => by
      have h1 := satResult_run (i.withOne e f) L ((request i).spec.statedFor p) ((i.one e f).toEvidence i).statedSat
      have h2 := satResult_run (i.withOne e f) L ((i.one e f).toEvidence i).artifact.used ((i.one e f).toEvidence i).usedSat
      unfold evidenceVerdict at h
      cases ha : ((i.one e f).toEvidence i).artifact <;> simp only [ha, observeWith, Artifact.used] at h h2 <;>
        simp only [classify] at h <;> (repeat' split at h) <;> simp_all
  rw [← request_withOne] at h1
  have hO : ∀ x ∈ (request i).evidence, ∀ p ∈ i.spec.propositions, x.key = p.key →
      observeWith (checkers (i.withOne e f) L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p) x.goal x.artifact x.statedSat x.usedSat =
        observeWith (checkers i L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p) x.goal x.artifact x.statedSat x.usedSat := by
    intro x hx p hp hk
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    exact observe_withOne L hwf hc hs ho hp hk
  have hV : ∀ p ∈ i.spec.propositions, ∀ v, HasVerdict (checkers (i.withOne e f) L) (request i) p v ↔ HasVerdict (checkers i L) (request i) p v :=
    fun p hp v => exists_congr fun x => and_congr_right fun hx => and_congr_right fun hk =>
      iff_of_eq (congrArg (fun o => classify o = v) (hO x hx p hp hk))
  have hP : ∀ p ∈ i.spec.propositions, HasCheckedProof (checkers (i.withOne e f) L) (request i) p ↔ HasCheckedProof (checkers i L) (request i) p :=
    fun p hp => exists_congr fun x => and_congr_right fun hx => and_congr_right fun hk =>
      iff_of_eq (congrArg (fun o => Observation.checkedProof o = true) (hO x hx p hp hk))
  have hA : ∀ p ∈ i.spec.propositions, HasAnomaly (checkers (i.withOne e f) L) (request i) p ↔ HasAnomaly (checkers i L) (request i) p := by
    intro p hp
    have hC : HasConflict (checkers (i.withOne e f) L) (request i) p ↔ HasConflict (checkers i L) (request i) p :=
      and_congr Iff.rfl (and_congr (hP p hp) (hV p hp _))
    exact or_congr hC (iff_of_false (no_satConflict _ L _ p) (no_satConflict _ L _ p))
  have hR : ∀ p ∈ i.spec.propositions, rowResult (checkers (i.withOne e f) L) (request i) p = rowResult (checkers i L) (request i) p := by
    intro p hp
    have hpre : propositionPrecheck (checkers (i.withOne e f) L) (request i) p = propositionPrecheck (checkers i L) (request i) p := rfl
    have hcol : outputColumnsOk (checkers (i.withOne e f) L) (request i) p = outputColumnsOk (checkers i L) (request i) p := rfl
    unfold rowResult rowOutcome
    rw [hpre, hcol]
    simp only [hA p hp, hV p hp]
    cases propositionPrecheck (checkers i L) (request i) p <;> (repeat' split) <;> rfl
  have hob : obligationsOk (checkers (i.withOne e f) L) (request i) = obligationsOk (checkers i L) (request i) := by
    unfold obligationsOk
    refine Bool.eq_iff_iff.2 ?_
    simp only [List.all_eq_true]
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    refine iff_of_eq (congrArg (· = true) ?_)
    have e1 : ∀ x ∈ (request i).evidence, (x.key == p.key) = true → evidenceVerdict (checkers (i.withOne e f) L) i.spec i.impl.version p x =
        evidenceVerdict (checkers i L) i.spec i.impl.version p x := fun x hx hk => congrArg classify (hO x hx p hp (by simpa using hk))
    rw [Bool.eq_iff_iff, provedNoConflict_iff, provedNoConflict_iff]
    exact and_congr (exists_congr fun x => and_congr_right fun hx => and_congr_right fun hk => iff_of_eq (congrArg (· = Verdict.proved) (e1 x hx hk)))
      (forall_congr' fun x => forall_congr' fun hx => forall_congr' fun hk =>
        iff_of_eq (congrArg (fun v => v ≠ Verdict.refuted ∧ v ≠ Verdict.invalidAssumptions) (e1 x hx hk)))
  have hev : evidenceConsistentOk (checkers (i.withOne e f) L) (request i) = evidenceConsistentOk (checkers i L) (request i) := by
    rw [Bool.eq_iff_iff, evidenceConsistentOk_iff, evidenceConsistentOk_iff]
    exact forall_congr' fun p => forall_congr' fun hp => not_congr (hA p hp)
  have hcond : verifyConditions (checkers (i.withOne e f) L) (request i) = verifyConditions (checkers i L) (request i) := by
    unfold verifyConditions; rw [hev, hob]; rfl
  refine ⟨h1.1.trans ?_, h1.2.1.trans ?_, fun p hp => ⟨(h1.2.2 p hp).1.trans (hA p hp), (h1.2.2 p hp).2.trans (hR p hp)⟩⟩
  · exact congrArg (exitClassOf VerifyCondition.exitClass) hcond
  · rw [verify_eq_conditions, verify_eq_conditions, hcond]

end Flowtract.Verify
