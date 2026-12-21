import GModel.Lemmas

/-!
# Candidates for nondeterminism: relation, list of results, oracle

One operator, ROW_NUMBER with ties, and one requirement: at most one row per key survives
`= 1`. The oracle is the model of `GModel` (`Cases/Dedup.lean`); here are the two others.
-/

namespace Candidates.Nondeterminism

open GModel

/-- Key (column 0) and order (column 1) of a row. -/
def le (a b : Row) : Bool := (a.getD 1 .null).le (b.getD 1 .null)

/-! ## Relation: a numbering is permitted if ... -/

/-- `ps` is a sorted arrangement of each partition; the relation is about its first rows. -/
def FirstRel (rows out : List Row) : Prop :=
  ∃ pick : Val → Option Row,
    (∀ k, ∀ r, pick k = some r → r ∈ rows ∧ r.getD 0 .null = k ∧
      ∀ s ∈ rows, s.getD 0 .null = k → le r s = true) ∧
    (∀ s ∈ rows, (pick (s.getD 0 .null)).isSome) ∧
    out.Perm (((rows.map (·.getD 0 .null)).eraseDups).filterMap pick)

theorem rel_unique {rows out : List Row} (h : FirstRel rows out) : (out.map (·.getD 0 .null)).Nodup := by
  obtain ⟨pick, h1, h2, h3⟩ := h
  refine ((h3.map _).nodup_iff).2 ?_
  have hks : ∀ l : List Val, l.Nodup → ((l.filterMap pick).map (·.getD 0 .null)).Nodup := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons k l ih =>
      obtain ⟨hk, hl⟩ := List.nodup_cons.1 hl
      cases hp : pick k with
      | none => rw [List.filterMap_cons_none hp]; exact ih hl
      | some r =>
        rw [List.filterMap_cons_some hp, List.map_cons]
        refine List.nodup_cons.2 ⟨fun hm => hk ?_, ih hl⟩
        obtain ⟨r', hr', he⟩ := List.mem_map.1 hm
        obtain ⟨k', hk', hp'⟩ := List.mem_filterMap.1 hr'
        rw [(h1 _ _ hp).2.1] at he
        rw [(h1 _ _ hp').2.1] at he
        exact he ▸ hk'
  exact hks _ (nodup_eraseDups _)

/-- A counterexample needs a witness of the relation, written by hand and proved. -/
example : FirstRel [[.int 1, .int 5, .str "a"], [.int 1, .int 5, .str "b"]] [[.int 1, .int 5, .str "b"]] := by
  refine ⟨fun k => if k = .int 1 then some [.int 1, .int 5, .str "b"] else none, ?_, by decide, by decide⟩
  intro k r h
  by_cases hk : k = .int 1
  · subst hk; cases h; exact ⟨by decide, rfl, by decide⟩
  · simp [hk] at h

/-! ## List of results: computable, but as many entries as orders -/

def insertAll (x : Row) : List Row → List (List Row)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def perms : List Row → List (List Row)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

def results (rows : List Row) : List Row := (perms rows).filterMap fun l => (sortBy le l).head?

def ties (n : Nat) : List Row := (List.range n).map fun i => [.int 1, .int 5, .int (i : Nat)]

example : (results (ties 3)).eraseDups.length = 3 := by decide
example : (perms (ties 5)).length = 120 := by decide +kernel

end Candidates.Nondeterminism
