import Principles.Decision.Rules

/-!
# Principles.Decision.Proofs — what is proved about the judgement

About the functions the tool runs (`judge`, `Matter.facts`, `Matter.verdict`, `Matter.findings`) and
the registered rules themselves. That a stated fact is true is no part of any of them.
-/

namespace Principles.Decision

open Principles

/-! ## Nothing is forgotten -/

/-- 題名: 判定の根拠は、登録された規則のすべてを、同じ順に挙げる -/
theorem findings_name_every_rule (rs : List Rule) (m : Matter) :
    (m.findings rs).map (·.rule) = rs := by
  simp [Matter.findings, Function.comp_def]

/-! ## What delegation needs -/

theorem fires_eq_true {rs : List Rule} {e : Effect} {f : Facts} :
    fires rs e f = true ↔ ∃ r ∈ rs, r.effect = e ∧ r.applies.eval f = some true := by
  simp [fires]

theorem unclear_eq_true {rs : List Rule} {e : Effect} {f : Facts} :
    unclear rs e f = true ↔ ∃ r ∈ rs, r.effect = e ∧ r.applies.eval f = none := by
  simp [unclear]

theorem settled {rs : List Rule} {e : Effect} {f : Facts} (h1 : fires rs e f = false)
    (h2 : unclear rs e f = false) : ∀ r ∈ rs, r.effect = e → r.applies.eval f = some false := by
  intro r hr he
  have a : ¬ r.applies.eval f = some true := fun h => by
    have := fires_eq_true.2 ⟨r, hr, he, h⟩; simp [h1] at this
  have b : ¬ r.applies.eval f = none := fun h => by
    have := unclear_eq_true.2 ⟨r, hr, he, h⟩; simp [h2] at this
  match h : r.applies.eval f with
  | some true => exact absurd h a
  | none => exact absurd h b
  | some false => rfl

/-- 題名: 実装者が決めてよいのは、禁止・調査・オーナーの規則がどれも当てはまらないと分かり、任せる規則が当てはまり、食い違いが無いときだけである -/
theorem delegated_only_if {rs : List Rule} {c : Bool} {f : Facts}
    (h : judge rs c f = .implementer) :
    c = false ∧ (∀ r ∈ rs, r.effect ≠ .delegate → r.applies.eval f = some false) ∧
      ∃ r ∈ rs, r.effect = .delegate ∧ r.applies.eval f = some true := by
  unfold judge at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i h1 h2 h3 h4 h5
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1 h2 h3 h4
    refine ⟨h2.2, ?_, fires_eq_true.1 h5⟩
    intro r hr hne
    match he : r.effect with
    | .forbid => exact settled h1 h2.1.1.1 r hr he
    | .investigate => exact settled h2.1.1.2 h2.1.2 r hr he
    | .owner => exact settled h3 h4 r hr he
    | .delegate => exact absurd he hne
  · split at h <;> cases h

/-- 題名: 禁止の規則が当てはまれば、ほかにどの規則が当てはまっても、結果は禁止である -/
theorem prohibition_wins {rs : List Rule} {c : Bool} {f : Facts} {r : Rule} (hr : r ∈ rs)
    (he : r.effect = .forbid) (ha : r.applies.eval f = some true) : judge rs c f = .forbidden := by
  have := fires_eq_true.2 ⟨r, hr, he, ha⟩
  simp [judge, this]

/-- 題名: 述べた事実と見えた変化が食い違えば、実装者の判断にもオーナーの判断にもならない -/
theorem contradiction_is_never_delegated (rs : List Rule) (f : Facts) :
    judge rs true f = .forbidden ∨ judge rs true f = .needsFacts := by
  unfold judge; split <;> simp

theorem rule_settled {f : Facts} {c : Bool} (h : judge rules c f = .implementer) (r : Rule)
    (hr : r ∈ rules) (hne : r.effect ≠ .delegate) : r.applies.eval f = some false :=
  (delegated_only_if h).2.1 r hr hne

/-- A question whose yes stands in the way of delegation unless `lift` is a yes. -/
def blocks (q lift : Question) : Bool :=
  rules.any fun r => r.effect != .delegate && (match r.applies with
    | .both (.is a) (.no b) => a == q && b == lift
    | _ => false)

theorem blocked {q lift : Question} (hb : blocks q lift = true) {c : Bool} {f : Facts}
    (h : judge rules c f = .implementer) : f q = some false ∨ f lift = some true := by
  simp only [blocks, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
  obtain ⟨r, hr, hne, hm⟩ := hb
  have hs := rule_settled h r hr hne
  split at hm
  · rename_i a b heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rw [heq] at hs
    simp only [Cond.eval] at hs
    cases h1 : f a with
    | none => cases h2 : f b with
      | none => simp [h1, h2] at hs
      | some y => cases y <;> simp [h1, h2] at hs ⊢
    | some x => cases x with
      | false => simp
      | true => cases h2 : f b with
        | none => simp [h1, h2] at hs
        | some y => cases y <;> simp [h1, h2] at hs ⊢
  · cases hm

/-- 題名: 許可が要る操作は、許可の記録が無ければ、実装者の判断にならない -/
theorem permission_is_needed {c : Bool} {f : Facts} (h : judge rules c f = .implementer) :
    f .needsPermission = some false ∨ f .permitted = some true :=
  blocked (by decide +kernel) h

/-- 題名: 保証・前提の範囲・信頼境界・承認された要求・方針・過去の決定・利用者の制約・原則・承認・機能の消失に関わる変更は、それを決めた記録が無ければ、実装者の判断にならない

どの事項も、「当たらない」と分かっているか、オーナーの決定の記録があるかのどちらかである。 -/
theorem owner_matters_are_not_delegated {c : Bool} {f : Facts}
    (h : judge rules c f = .implementer) :
    ∀ q ∈ [Question.losesGuarantee, .narrowsRange, .widensTrust, .changesApproved, .newPolicy,
        .againstDecision, .userFlow, .conflict, .newPrinciple, .approves, .removesFeature],
      f q = some false ∨ f .covered = some true := by
  intro q hq
  refine blocked (lift := .covered) ?_ h
  revert q; decide +kernel

/-- 題名: 禁止された事項は、実装者の判断にもオーナーの判断にもならない -/
theorem forbidden_matters {c : Bool} {f : Facts} :
    ∀ q ∈ [Question.excluded, .changesPublished, .overclaims, .hidesFault, .dropsForForm,
        .mergesForProof, .limitForSpeed, .stopsOnDoubt, .downgrades],
      f q = some true → judge rules c f = .forbidden := by
  intro q hq hf
  have : ∃ r ∈ rules, r.effect = .forbid ∧ (match r.applies with | .is a => a == q | _ => false) = true := by
    clear hf; revert q; decide +kernel
  obtain ⟨r, hr, he, hm⟩ := this
  refine prohibition_wins hr he ?_
  split at hm
  · rename_i a heq
    rw [heq]; simpa [Cond.eval, beq_iff_eq.1 hm] using hf
  · cases hm

/-- 題名: 後から変えられるというだけでは、実装者の判断にならない

答えが 1 通りに決まる、方式だけの選択である、決定の記録がある、のどれでもないなら、案のあいだに
実質的な違いも重大な影響の違いも無いと分かっていなければならない。 -/
theorem reversible_is_not_enough {c : Bool} {f : Facts} (h : judge rules c f = .implementer)
    (h1 : f .determined ≠ some true) (h2 : f .methodOnly ≠ some true)
    (h3 : f .covered ≠ some true) : f .differs = some false ∧ f .userRisk = some false := by
  obtain ⟨r, hr, he, ha⟩ := (delegated_only_if h).2.2
  have hd : ∀ r ∈ rules, r.effect = .delegate → r.applies ∈
      [Cond.is .determined, .both (.no .differs) (.both (.no .userRisk) (.no .costly)),
        .is .covered, .is .methodOnly] := by decide +kernel
  have hm := hd r hr he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm <;> rw [hm] at ha
  · exact absurd ha h1
  · simp only [Cond.eval] at ha
    cases a : f .differs with
    | none => cases b : f .userRisk with
      | none => cases d : f .costly with
        | none => simp [a, b, d] at ha
        | some d' => cases d' <;> simp [a, b, d] at ha
      | some b' => cases d : f .costly with
        | none => cases b' <;> simp [a, b, d] at ha
        | some d' => cases b' <;> cases d' <;> simp [a, b, d] at ha
    | some a' => cases b : f .userRisk with
      | none => cases d : f .costly with
        | none => cases a' <;> simp [a, b, d] at ha
        | some d' => cases a' <;> cases d' <;> simp [a, b, d] at ha
      | some b' => cases d : f .costly with
        | none => cases a' <;> cases b' <;> simp [a, b, d] at ha
        | some d' => cases a' <;> cases b' <;> cases d' <;> simp [a, b, d] at ha ⊢
  · exact absurd ha h3
  · exact absurd ha h2

/-! ## More facts never overturn a judgement -/

/-- `g` knows at least what `f` knows. -/
def Refines (f g : Facts) : Prop := ∀ q b, f q = some b → g q = some b

theorem eval_refines {f g : Facts} (h : Refines f g) (c : Cond) {b : Bool} :
    c.eval f = some b → c.eval g = some b := by
  induction c generalizing b with
  | is q => exact h q b
  | no q =>
    simp only [Cond.eval, Option.map_eq_some_iff]
    rintro ⟨x, hx, rfl⟩
    exact ⟨x, h q x hx, rfl⟩
  | both a d iha ihd =>
    simp only [Cond.eval]
    intro hb
    split at hb
    · rename_i h1; rw [iha h1]; exact hb
    · rename_i h1 _; rw [ihd (by assumption)]; cases hb
      cases a.eval g with
      | none => rfl
      | some x => cases x <;> rfl
    · rename_i h1 h2; rw [iha h1, ihd h2]; exact hb
    · cases hb
  | either a d iha ihd =>
    simp only [Cond.eval]
    intro hb
    split at hb
    · rename_i h1; rw [iha h1]; exact hb
    · rename_i h1 _; rw [ihd (by assumption)]; cases hb
      cases a.eval g with
      | none => rfl
      | some x => cases x <;> rfl
    · rename_i h1 h2; rw [iha h1, ihd h2]; exact hb
    · cases hb

theorem fires_refines {rs : List Rule} {f g : Facts} (h : Refines f g) (e : Effect) :
    fires rs e f = true → fires rs e g = true := by
  rw [fires_eq_true, fires_eq_true]
  rintro ⟨r, hr, he, ha⟩
  exact ⟨r, hr, he, eval_refines h _ ha⟩

theorem quiet_refines {rs : List Rule} {f g : Facts} (h : Refines f g) (e : Effect)
    (h1 : fires rs e f = false) (h2 : unclear rs e f = false) :
    fires rs e g = false ∧ unclear rs e g = false := by
  have hs := fun r hr he => eval_refines h _ (settled h1 h2 r hr he)
  constructor <;> rw [Bool.eq_false_iff] <;> intro hc
  · obtain ⟨r, hr, he, ha⟩ := fires_eq_true.1 hc
    simp [hs r hr he] at ha
  · obtain ⟨r, hr, he, ha⟩ := unclear_eq_true.1 hc
    simp [hs r hr he] at ha

/-- 題名: 情報不足でない判定は、分からなかったことが後で分かっても変わらない -/
theorem more_facts_keep_the_verdict {rs : List Rule} {c : Bool} {f g : Facts} (h : Refines f g)
    (hv : judge rs c f ≠ .needsFacts) : judge rs c g = judge rs c f := by
  unfold judge at hv ⊢
  by_cases h1 : fires rs .forbid f = true
  · simp [h1, fires_refines h _ h1]
  by_cases h2 : (unclear rs .forbid f || fires rs .investigate f || unclear rs .investigate f || c) = true
  · simp [h1, h2] at hv
  simp only [Bool.not_eq_true] at h1 h2
  have h2' := h2
  simp only [Bool.or_eq_false_iff] at h2
  obtain ⟨⟨⟨u1, i1⟩, i2⟩, hc⟩ := h2
  obtain ⟨a1, a2⟩ := quiet_refines h _ h1 u1
  obtain ⟨b1, b2⟩ := quiet_refines h _ i1 i2
  simp only [h1, u1, i1, i2, hc, a1, a2, b1, b2, Bool.or_false, Bool.false_eq_true, ite_false] at hv ⊢
  by_cases h3 : fires rs .owner f = true
  · simp [h3, fires_refines h _ h3]
  by_cases h4 : unclear rs .owner f = true
  · simp [h3, h4] at hv
  simp only [Bool.not_eq_true] at h3 h4
  obtain ⟨d1, d2⟩ := quiet_refines h _ h3 h4
  simp only [h3, h4, d1, d2, Bool.false_eq_true, ite_false] at hv ⊢
  by_cases h5 : fires rs .delegate f = true
  · simp [h5, fires_refines h _ h5]
  by_cases h6 : unclear rs .delegate f = true
  · simp [h5, h6] at hv
  simp only [Bool.not_eq_true] at h5 h6
  obtain ⟨e1, e2⟩ := quiet_refines h _ h5 h6
  simp [h5, h6, e1, e2]

/-! ## What a matter states -/

/-- 題名: 答えの無い質問は、その領域に触れないと述べていない限り、「分からない」である -/
theorem unanswered_is_unknown {m : Matter} {q : Question} (h : ∀ a ∈ m.answers, a.question ≠ q)
    (ha : m.leavesOut q.area = false) : m.facts q = none := by
  have : m.answers.filter (·.question == q) = [] := by
    simp only [List.filter_eq_nil_iff, beq_iff_eq]; exact h
  simp [Matter.facts, Matter.stated, this, ha]

/-- 題名: 記録が要る「はい」は、道具が記録を見つけたときだけ事実になる -/
theorem yes_needs_its_record {m : Matter} {q : Question} (hq : q.needsRecord = true)
    (h : m.facts q = some true) : q ∈ m.recorded := by
  unfold Matter.facts at h
  split at h
  · split at h
    · cases h
    · rename_i hn; simpa [hq] using hn
  · rename_i hn; exact absurd h hn

/-- 題名: 触れないと述べた領域が変更に見えたら、だれの判断とも判定しない -/
theorem seen_change_is_not_ignored {m : Matter} {a : Area} (h1 : a ∈ m.observed)
    (h2 : m.leavesOut a = true) :
    m.verdict rules = .forbidden ∨ m.verdict rules = .needsFacts := by
  have : m.contradicts = true := by
    simp only [Matter.contradicts, Bool.or_eq_true, List.any_eq_true]
    exact .inl (.inl ⟨a, h1, h2⟩)
  unfold Matter.verdict
  rw [this]
  exact contradiction_is_never_delegated _ _

/-- 題名: 実装者の判断と判定された事項に許可の要る操作があれば、その許可の記録が見つかっている -/
theorem delegated_operation_has_its_record {m : Matter} (h : m.verdict rules = .implementer)
    (hp : m.facts .needsPermission = some true) : Question.permitted ∈ m.recorded := by
  rcases permission_is_needed h with h' | h'
  · rw [hp] at h'; cases h'
  · exact yes_needs_its_record rfl h'

/-- 題名: 実装者の判断と判定された事項が保証を弱めるなら、それを決めたオーナーの決定の記録が見つかっている -/
theorem delegated_weakening_has_its_record {m : Matter} (h : m.verdict rules = .implementer)
    (hp : m.facts .losesGuarantee = some true) : Question.covered ∈ m.recorded := by
  rcases owner_matters_are_not_delegated h .losesGuarantee (by simp) with h' | h'
  · rw [hp] at h'; cases h'
  · exact yes_needs_its_record rfl h'

end Principles.Decision
