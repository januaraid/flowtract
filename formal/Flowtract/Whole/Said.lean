import Flowtract.Whole.OneVerified

/-!
# Flowtract.Whole.Said — the printed premises rule out every departure that concerns the run

`Whole.Happens` lets anything happen in a run in which something departed from an ordinary run. Here it is shown for the list that is really printed (`Verify.printedPremises`) that its premises, taken together, leave none of these departures: a run that satisfies them is a run as `IsRun` describes it.
-/

namespace Flowtract.Whole

open Translate (StepInput Delivered)
open Verify (Case PrintedPremise Input printedPremises saidByKind)

/-- 意味: 前提の一覧 `ps` のうち、文だけで述べるもの（読み取りの前提の文と、文の成功についての文）。 -/
def said (ps : List PrintedPremise) : List String := ps.filterMap fun | .reading t _ | .statementSuccess _ t => some t | _ => none

variable {U : Type} {S : Setup U} {i : Input} {r : Report} {all : List GoogleSql.Core.Contract} {c : Case}

/-- Every premise of the reading is ruled out as a departure, whichever way the report prints it. -/
theorem without_reading (hm : ∀ p ∈ printedPremises i r, S.Means i all c p) {t : String} (ht : t ∈ i.translation.readingPremises) : S.Without t := by
  by_cases hk : t ∈ saidByKind r
  · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hk
    have h := hm (.premise p) (by
      simp only [printedPremises, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem (List.mem_append_left _ hp))))))))
    cases p <;> first | (cases Option.some.inj e; exact h) | cases e
  · exact hm (.reading t (i.translation.concerning t)) (by
      simp only [printedPremises, List.mem_append]
      exact .inl (.inr (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simpa using hk⟩, rfl⟩)))

theorem without_said (hm : ∀ p ∈ printedPremises i r, S.Means i all c p) {t : String} (ht : t ∈ said (printedPremises i r)) : S.Without t := by
  obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 ht
  cases p <;> first | (cases Option.some.inj e; exact hm _ hp) | cases e

theorem without_validity (hm : ∀ p ∈ printedPremises i r, S.Means i all c p) : S.Without Translate.sqlValidityStatement :=
  hm .sqlValidity (by simp [printedPremises])

-- a long text is one term per character
set_option maxRecDepth 4000 in
/-- What the reading always asks to confirm, whatever the project is. -/
theorem always_read {sha : ByteArray → String} {si : StepInput} {format toFile} {d : Delivered} (h : Translate.step sha si = .done format toFile d) :
    (∀ t ∈ [Adapter.unmodifiedPremise, Adapter.noInterferencePremise, Adapter.standardStatementsPremise, Adapter.completeRunPremise], t ∈ d.readingPremises) ∧
      (Adapter.expirationPremise ∈ d.readingPremises ∨ Adapter.undeclaredExpirationPremise ∈ d.readingPremises) := by
  obtain ⟨rep, _, _, -, -, -, h1, -⟩ := Translate.step_premises_kept h
  have hx : Adapter.expirationPremise ∉ Adapter.nodePremises := Adapter.expiration_general
  constructor
  · intro t ht
    have hl : t ∈ Adapter.outsidePremises rep.reading := by
      simp only [Adapter.outsidePremises, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with h | h | h | h <;> simp [h]
    rcases h1 t hl with h2 | ⟨h2, -⟩ | ⟨h2, -⟩
    · exact h2
    · simp only [Adapter.nodePremises, List.mem_cons, List.not_mem_nil, or_false] at ht h2
      rcases ht with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;> exact absurd h (Ask.full_ne rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact absurd h2 (Ask.full_ne rfl)
  · rcases h1 _ (Adapter.expiration_listed _) with h2 | ⟨h2, -⟩ | ⟨-, h2⟩
    · exact .inl h2
    · exact absurd h2 hx
    · exact .inr h2

-- a long text is one term per character
set_option maxRecDepth 4000 in
/-- **A run that satisfies the printed premises is an ordinary run**, for nodes that each only make their own table anew. For other nodes the premises about a job that is sent again, about the empty table and about hidden rows have a say, and
that these are printed for them is still to be connected here.

題名: 報告に載る前提がどれも成り立つ実行は、ツールが送る文のとおりの実行である -/
theorem ordinary {sha : ByteArray → String} {si : StepInput} {format toFile} (hstep : Translate.step sha si = .done format toFile i.translation)
    (hm : ∀ p ∈ printedPremises i r, S.Means i all c p) (hb : ∀ n ∈ S.nodes, ∃ js, n.sends S.look = some js ∧ Once js ∧ n.Rebuilds S.look)
    (h : Happens S.site S.look S.nodes (said (printedPremises i r)) S.nature S.record) :
    IsRun S.site S.look S.nodes S.record ∧ ¬ S.nature.departs .failure := by
  obtain ⟨h1, h2⟩ := always_read hstep
  have hr : ∀ t ∈ i.translation.readingPremises, S.Without t := fun t ht => without_reading hm ht
  have hf : ¬ S.nature.departs .failure := hr _ (h1 Adapter.completeRunPremise (by simp)) .failure (by simp [Departure.sentences])
  refine ⟨h.resolve_right ?_, hf⟩
  rintro ⟨d, hd, hc⟩
  cases d with
  | others => exact hr _ (h1 Adapter.noInterferencePremise (by simp)) .others (by simp [Departure.sentences]) hd
  | artifact => exact hr _ (h1 Adapter.unmodifiedPremise (by simp)) .artifact (by simp [Departure.sentences]) hd
  | statements => exact hr _ (h1 Adapter.standardStatementsPremise (by simp)) .statements (by simp [Departure.sentences]) hd
  | resent | scratch =>
    obtain ⟨n, hn, h3⟩ := hc
    obtain ⟨js, h4, h5, -⟩ := hb n hn
    exact h3 js h4 h5
  | partly => exact hr _ (h1 Adapter.completeRunPremise (by simp)) .partly (by simp [Departure.sentences]) hd
  | failure => exact hf hd
  | invalid => exact without_validity hm .invalid (by simp [Departure.sentences]) hd
  | aged =>
    rcases h2 with h2 | h2
    · exact hr _ h2 .aged (by simp [Departure.sentences]) hd
    · exact hr _ h2 .aged (by simp [Departure.sentences]) hd
  | hidden =>
    obtain ⟨n, hn, h3⟩ := hc
    obtain ⟨-, -, -, h5⟩ := hb n hn
    exact h3 h5
  | told t => exact without_said hm hc (.told t) (by simp [Departure.sentences]) hd

end Flowtract.Whole
