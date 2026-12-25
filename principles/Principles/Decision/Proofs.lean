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

/-- 題名: 許可が要る操作、重大な危険、保証・信頼境界・要求・方針・過去の決定・利用者の制約・原則・承認・機能の消失に関わる変更は、その点について引用した文が見つからなければ、実装者の判断にならない

どの点も、「当たらない」と分かっているか、その点について引用した記録が見つかっているかの
どちらかである。別の点についての記録は、数えない。引用した文がその点を本当に決めているかは、
この定理の外にある。前提の範囲は `narrowing_is_not_delegated` が述べる。 -/
theorem owner_matters_are_not_delegated {c : Bool} {f : Facts}
    (h : judge rules c f = .implementer) :
    ∀ q ∈ [Question.needsPermission, .graveDanger, .losesGuarantee, .widensTrust,
        .changesRequirement, .newPolicy, .againstDecision, .userFlow, .conflict, .newPrinciple,
        .approves, .removesFeature],
      f.holds q = some false ∨ f.decided q = true := by
  intro q hq
  have : ∃ r ∈ rules, r.effect = .owner ∧ r.applies = .undecided q := by
    clear h; revert q; decide +kernel
  obtain ⟨r, hr, he, ha⟩ := this
  have hs := rule_settled h r hr (by rw [he]; decide)
  rw [ha] at hs
  simp only [Cond.eval] at hs
  split at hs
  · exact .inr (by assumption)
  · exact .inl hs

theorem environmentPremise_true {f : Facts} :
    Cond.environmentPremise.eval f = some true ↔ ∀ q ∈ premiseFacts, f.holds q = some true := by
  have both (a b : Cond) : (Cond.both a b).eval f = some true ↔
      a.eval f = some true ∧ b.eval f = some true := by
    simp only [Cond.eval]
    cases a.eval f with
    | none => cases b.eval f with
      | none => simp
      | some y => cases y <;> simp
    | some x => cases b.eval f with
      | none => cases x <;> simp
      | some y => cases x <;> cases y <;> simp
  rw [Cond.environmentPremise, both, both, both, both]
  simp [premiseFacts, Cond.eval]

/-- 題名: 保証の範囲を狭める前提は、範囲を狭めることを決めた記録が見つかるか、すべての利用者に共通の実行環境の前提としての 5 つの条件がすべて「はい」でない限り、実装者の判断にならない

5 つのうち 1 つでも「いいえ」か「分からない」なら、記録が要る。どちらの場合も、不備を前提で
見えなくするものではないと分かっている。答えが正しいことは、この定理の外にある。 -/
theorem narrowing_is_not_delegated {c : Bool} {f : Facts}
    (h : judge rules c f = .implementer) :
    f.holds .hidesFault = some false ∧
      (f.holds .narrowsRange = some false ∨ f.decided .narrowsRange = true ∨
        ∀ q ∈ premiseFacts, f.holds q = some true) := by
  obtain ⟨r, hr, he, ha⟩ : ∃ r ∈ rules, r.effect = .forbid ∧ r.applies = .is .hidesFault := by
    clear h; decide +kernel
  obtain ⟨s, hs, hse, hsa⟩ : ∃ r ∈ rules, r.effect = .owner ∧
      r.applies = .both (.undecided .narrowsRange) (.not .environmentPremise) := by
    clear h; decide +kernel
  have h1 := rule_settled h r hr (by rw [he]; decide)
  have h2 := rule_settled h s hs (by rw [hse]; decide)
  rw [ha] at h1
  rw [hsa] at h2
  refine ⟨h1, ?_⟩
  rw [← environmentPremise_true]
  simp only [Cond.eval] at h2
  cases hd : f.decided .narrowsRange with
  | true => simp
  | false =>
    cases hn : f.holds .narrowsRange with
    | none => cases hp : Cond.environmentPremise.eval f with
      | none => simp [hd, hn, hp] at h2
      | some y => cases y <;> simp [hd, hn, hp] at h2 ⊢
    | some x => cases x with
      | false => simp
      | true => cases hp : Cond.environmentPremise.eval f with
        | none => simp [hd, hn, hp] at h2
        | some y => cases y <;> simp [hd, hn, hp] at h2 ⊢

/-- 題名: 共通の実行環境の前提としての 5 つの条件をすべて満たす前提は、ほかの禁止・調査・オーナーの規則がどれも当てはまらないと分かっていれば、範囲を狭めることの記録が無くても、実装者の判断になる -/
theorem environment_premise_is_delegated {f : Facts} (hn : f.holds .narrowsRange = some true)
    (hp : ∀ q ∈ premiseFacts, f.holds q = some true)
    (others : ∀ r ∈ rules, r.effect ≠ .delegate → r.key ≠ "narrower-range" →
      r.applies.eval f = some false) : judge rules false f = .implementer := by
  have hc := environmentPremise_true.2 hp
  have key : ∀ r ∈ rules, r.key = "narrower-range" →
      r.applies = .both (.undecided .narrowsRange) (.not .environmentPremise) := by decide +kernel
  have off : ∀ r ∈ rules, r.effect ≠ .delegate → r.applies.eval f = some false := by
    intro r hr he
    by_cases hk : r.key = "narrower-range"
    · rw [key r hr hk]
      simp only [Cond.eval, hc, hn]
      split <;> simp_all
    · exact others r hr he hk
  have on : fires rules .delegate f = true := by
    obtain ⟨r, hr, he, ha⟩ : ∃ r ∈ rules, r.effect = .delegate ∧
        r.applies = .both (.is .narrowsRange) .environmentPremise := by
      clear others off key; decide +kernel
    refine fires_eq_true.2 ⟨r, hr, he, ?_⟩
    rw [ha]
    simp only [Cond.eval, hn, hc]
  have quiet (e : Effect) (he : e ≠ .delegate) :
      fires rules e f = false ∧ unclear rules e f = false := by
    constructor <;> rw [Bool.eq_false_iff] <;> intro h
    · obtain ⟨r, hr, hre, ha⟩ := fires_eq_true.1 h
      simp [off r hr (hre ▸ he)] at ha
    · obtain ⟨r, hr, hre, ha⟩ := unclear_eq_true.1 h
      simp [off r hr (hre ▸ he)] at ha
  simp [judge, on, quiet .forbid (by decide), quiet .investigate (by decide),
    quiet .owner (by decide)]

/-- 題名: 案のあいだに実質的な違いか重大な影響の違いがあれば、原則から 1 通りに決まるか、その点の記録が無い限り、実装者の判断にならない

原則から 1 通りに決まるというのは申告で、原則の文が引用されていることだけを道具が確かめる。
「方式だけの選択である」「後から変えられる」と述べても、この 2 つの違いは消えない。 -/
theorem differences_are_not_delegated {c : Bool} {f : Facts}
    (h : judge rules c f = .implementer) :
    ∀ q ∈ [Question.differs, .userRisk],
      f.holds q = some false ∨ f.decided q = true ∨ f.holds .determined = some true := by
  intro q hq
  have : ∃ r ∈ rules, r.effect = .owner ∧ r.applies = .both (.undecided q) (.no .determined) := by
    clear h; revert q; decide +kernel
  obtain ⟨r, hr, he, ha⟩ := this
  have hs := rule_settled h r hr (by rw [he]; decide)
  rw [ha] at hs
  simp only [Cond.eval] at hs
  cases hd : f.decided q with
  | true => simp
  | false =>
    cases h1 : f.holds q with
    | none => cases h2 : f.holds .determined with
      | none => simp [hd, h1, h2] at hs
      | some y => cases y <;> simp [hd, h1, h2] at hs ⊢
    | some x => cases x with
      | false => simp
      | true => cases h2 : f.holds .determined with
        | none => simp [hd, h1, h2] at hs
        | some y => cases y <;> simp [hd, h1, h2] at hs ⊢

/-- 題名: 禁止された事項は、実装者の判断にもオーナーの判断にもならない -/
theorem forbidden_matters {c : Bool} {f : Facts} :
    ∀ q ∈ [Question.excluded, .changesPublished, .overclaims, .hidesFault, .dropsForForm,
        .mergesForProof, .limitForSpeed, .stopsOnDoubt, .downgrades],
      f.holds q = some true → judge rules c f = .forbidden := by
  intro q hq hf
  have : ∃ r ∈ rules, r.effect = .forbid ∧ (match r.applies with | .is a => a == q | _ => false) = true := by
    clear hf; revert q; decide +kernel
  obtain ⟨r, hr, he, hm⟩ := this
  refine prohibition_wins hr he ?_
  split at hm
  · rename_i a heq
    rw [heq]; simpa [Cond.eval, beq_iff_eq.1 hm] using hf
  · cases hm

/-! ## More facts never overturn a judgement -/

/-- `g` knows at least what `f` knows. -/
def Refines (f g : Facts) : Prop :=
  (∀ q b, f.holds q = some b → g.holds q = some b) ∧ f.decided = g.decided

theorem eval_refines {f g : Facts} (h : Refines f g) (c : Cond) {b : Bool} :
    c.eval f = some b → c.eval g = some b := by
  induction c generalizing b with
  | is q => exact h.1 q b
  | no q =>
    simp only [Cond.eval, Option.map_eq_some_iff]
    rintro ⟨x, hx, rfl⟩
    exact ⟨x, h.1 q x hx, rfl⟩
  | undecided q =>
    simp only [Cond.eval, ← h.2]
    split
    · exact id
    · exact h.1 q b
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
  | not a ih =>
    simp only [Cond.eval, Option.map_eq_some_iff]
    rintro ⟨x, hx, rfl⟩
    exact ⟨x, ih hx, rfl⟩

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

/-- 題名: 情報不足でない判定は、引用した記録が同じなら、分からなかったことが後で分かっても変わらない -/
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
    (ha : m.leavesOut q.area = false) : m.facts.holds q = none := by
  have : m.answers.filter (·.question == q) = [] := by
    simp only [List.filter_eq_nil_iff, beq_iff_eq]; exact h
  simp [Matter.facts, Matter.stated, this, ha]

theorem recorded_found {m : Matter} {q : Question} (h : m.recorded q = true) :
    ∃ r ∈ m.records, r.found = true ∧ r.question = q := by
  simp only [Matter.recorded, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  exact h.1

/-- 題名: 引用した文のうち 1 つでも見つからなければ、その質問は、決まったものとして扱わない -/
theorem missing_record_decides_nothing {m : Matter} {r : Record} (hr : r ∈ m.records)
    (h : r.found = false) : m.recorded r.question = false := by
  simp only [Matter.recorded, Bool.and_eq_false_iff, List.all_eq_false]
  exact .inr ⟨r, hr, by simp [h]⟩

/-- 題名: 記録が要る「はい」は、その質問について引用した文を道具が見つけたときだけ事実になる -/
theorem yes_needs_its_record {m : Matter} {q : Question} (hq : q.needsRecord = true)
    (h : m.facts.holds q = some true) : ∃ r ∈ m.records, r.found = true ∧ r.question = q := by
  suffices m.recorded q = true from recorded_found this
  simp only [Matter.facts] at h
  split at h
  · split at h
    · cases h
    · rename_i hn; simpa [hq] using hn
  · rename_i hn; exact absurd h hn

/-- 題名: 範囲を狭める前提について 5 つの条件のどれかに答えていない事項は、範囲を狭めることの記録が見つからない限り、実装者の判断にならない

この質問ができる前に書かれた判断事項にも当てはまる。答えの無いことが「はい」と扱われることは無い。 -/
theorem unanswered_premise_fact_is_not_delegated {m : Matter} {q : Question}
    (hn : m.facts.holds .narrowsRange = some true) (hr : m.recorded .narrowsRange = false)
    (hq : q ∈ premiseFacts) (h : ∀ a ∈ m.answers, a.question ≠ q) :
    m.verdict rules ≠ .implementer := by
  intro hv
  rcases (narrowing_is_not_delegated hv).2 with h' | h' | h'
  · rw [hn] at h'; cases h'
  · exact absurd (hr ▸ h' : false = true) (by decide)
  · have hs : m.stated q ≠ some true := by
      have : m.answers.filter (·.question == q) = [] := by
        simp only [List.filter_eq_nil_iff, beq_iff_eq]; exact h
      simp only [Matter.stated, this]
      split <;> simp
    have := h' q hq
    simp only [Matter.facts] at this
    exact hs this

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

/-- 題名: 実装者の判断と判定された事項に許可の要る操作があれば、その操作の許可として引用した文が見つかっている

文が見つかったことだけを述べる。その文が本当にこの操作を許しているかは、人が読む。 -/
theorem delegated_operation_has_its_record {m : Matter} (h : m.verdict rules = .implementer)
    (hp : m.facts.holds .needsPermission = some true) :
    ∃ r ∈ m.records, r.found = true ∧ r.question = .needsPermission := by
  rcases owner_matters_are_not_delegated h .needsPermission (by simp) with h' | h'
  · rw [hp] at h'; cases h'
  · exact recorded_found h'

/-- 題名: 実装者の判断と判定された事項が保証を弱めるなら、その点を決めた記録として引用した文が見つかっている

文が見つかったことだけを述べる。その文が本当にこの点を決めているかは、人が読む。 -/
theorem delegated_weakening_has_its_record {m : Matter} (h : m.verdict rules = .implementer)
    (hp : m.facts.holds .losesGuarantee = some true) :
    ∃ r ∈ m.records, r.found = true ∧ r.question = .losesGuarantee := by
  rcases owner_matters_are_not_delegated h .losesGuarantee (by simp) with h' | h'
  · rw [hp] at h'; cases h'
  · exact recorded_found h'

end Principles.Decision
