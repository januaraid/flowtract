import GModel.Node

/-!
# P6. An incremental MERGE over the previous state

A node that is created by a query and later merged by its key (the first column). Two
requirements about one update: a key still occurs once, and a row whose key is not in the
new data stays as it was. What the query computes does not matter here: the statements hold
for every query whose result has a unique non-NULL key. Repeated runs follow by induction.
-/

namespace Cases.IncrementalMerge

open GModel

/-- Every row has a non-NULL key and no two rows have the same key. -/
def UniqueKey (t : Table) : Prop :=
  (∀ r ∈ t, ∃ k rest, r = k :: rest ∧ k ≠ .null) ∧ t.Pairwise fun a b => a.head? ≠ b.head?

-- begin proof
theorem keyMatch_iff {a b : Val} {s t : Row} (ha : a ≠ .null) : keyMatch 1 (a :: s) (b :: t) = true ↔ a = b := by
  simp [keyMatch, ha]

theorem UniqueKey.perm {s t : Table} (h : s.Perm t) : UniqueKey s → UniqueKey t :=
  fun ⟨h1, h2⟩ => ⟨fun r hr => h1 r (h.mem_iff.2 hr), (h.pairwise_iff fun h he => h he.symm).1 h2⟩

/-- A merged target row keeps its key. -/
theorem updated_head {src : Table} (hs : UniqueKey src) {k : Val} {rest : Row} (hk : k ≠ .null) :
    (((src.find? (keyMatch 1 (k :: rest))).getD (k :: rest))).head? = some k := by
  cases h : src.find? (keyMatch 1 (k :: rest)) with
  | none => rfl
  | some s =>
    obtain ⟨k', rest', rfl, -⟩ := hs.1 s (List.mem_of_find?_eq_some h)
    have := (keyMatch_iff hk).1 (List.find?_some h)
    simp [this]

theorem merge_unique {old src : Table} (ho : UniqueKey old) (hs : UniqueKey src) :
    UniqueKey (mergeRows 1 old src) := by
  constructor
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
      cases h : src.find? (keyMatch 1 t) with
      | none => exact ho.1 t ht
      | some s => exact hs.1 s (List.mem_of_find?_eq_some h)
    · exact hs.1 r (List.mem_filter.1 hr).1
  · refine List.pairwise_append.2 ⟨List.pairwise_map.2 (ho.2.imp_of_mem ?_), hs.2.filter _, ?_⟩
    · intro a b ha hb hne
      obtain ⟨k, r, rfl, hk⟩ := ho.1 a ha
      obtain ⟨k', r', rfl, hk'⟩ := ho.1 b hb
      rw [updated_head hs hk, updated_head hs hk']; exact hne
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      obtain ⟨k, r, rfl, hk⟩ := ho.1 t ht
      have hb := List.mem_filter.1 hb
      obtain ⟨k', r', rfl, -⟩ := hs.1 b hb.1
      rw [updated_head hs hk]
      intro he
      have : k = k' := by simpa using he
      have hn := hb.2
      simp only [Bool.not_eq_true', List.any_eq_false] at hn
      exact hn _ ht ((keyMatch_iff hk).2 this)

/-- The merge itself cannot fail when the new data have a unique key. -/
theorem no_conflict {old src : Table} (ho : UniqueKey old) (hs : UniqueKey src) :
    mergeConflict 1 old src = false := by
  refine List.any_eq_false.2 fun t ht => ?_
  obtain ⟨k, r, rfl, hk⟩ := ho.1 t ht
  have hp : (src.filter (keyMatch 1 (k :: r))).Pairwise fun _ _ => False := by
    refine (hs.2.filter _).imp_of_mem fun {x y} hx hy hne => ?_
    obtain ⟨hx, hx'⟩ := List.mem_filter.1 hx
    obtain ⟨hy, hy'⟩ := List.mem_filter.1 hy
    obtain ⟨a, _, rfl, -⟩ := hs.1 x hx
    obtain ⟨b, _, rfl, -⟩ := hs.1 y hy
    exact hne (by simp [← (keyMatch_iff hk).1 hx', ← (keyMatch_iff hk).1 hy'])
  generalize src.filter (keyMatch 1 (k :: r)) = l at hp ⊢
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp
  · simp
  · exact ((List.pairwise_cons.1 hp).1 y List.mem_cons_self).elim

/-- **Preservation**: from a state with a unique key, every permitted result of the update
has a unique key, keeps the rows the new data do not name, and the update does not fail. -/
theorem update (w : World) (db : Database) (q : Rel) (old : Table) (ho : UniqueKey old)
    (hq : Verified w q db UniqueKey) :
    ¬ (Node.merge 1 q).Sem w db (some old) .failure ∧
    ∀ t, (Node.merge 1 q).Sem w db (some old) (.success t) →
      UniqueKey t ∧ ∀ src, q.det = true → q.Sem w db (.success src) →
        ∀ r ∈ old, (∀ s ∈ src, s.head? ≠ r.head?) → r ∈ t := by
  constructor
  · rintro (⟨src, hsrc, ⟨hc, -⟩ | ⟨-, t, h, -⟩⟩ | ⟨hf, -⟩)
    · rw [no_conflict ho (hq.2.2 src hsrc)] at hc; cases hc
    · cases h
    · exact hq.2.1 hf
  · rintro t (⟨src, hsrc, ⟨-, h⟩ | ⟨-, t', h, hp⟩⟩ | ⟨-, h⟩)
    · cases h
    · cases h
      refine ⟨(merge_unique ho (hq.2.2 src hsrc)).perm hp, fun src' hdet hsrc' r hr hno => ?_⟩
      refine hp.mem_iff.1 (List.mem_append_left _ (List.mem_map.2 ⟨r, hr, ?_⟩))
      have : src.find? (keyMatch 1 r) = none := by
        refine List.find?_eq_none.2 fun s hs hm => ?_
        obtain ⟨k, rest, rfl, hk⟩ := ho.1 r hr
        obtain ⟨k', rest', rfl, -⟩ := (hq.2.2 src hsrc).1 s hs
        exact hno _ ((Rel.det_unique hdet hsrc hsrc').mem_iff.1 hs) (by simp [(keyMatch_iff hk).1 hm])
      rw [this]; rfl
    · cases h

/-- The state after any number of runs, each on its own inputs and on its own day. -/
inductive History (w : World) (q : Rel) : Option Table → Prop
  | absent : History w q none
  | run {prev db t} (day : Int) : History w q prev → Verified (w.on day) q db UniqueKey →
      (Node.merge 1 q).Sem (w.on day) db prev (.success t) → History w q (some t)

/-- **After every number of runs a key occurs once.** -/
theorem always_unique (w : World) (q : Rel) {s : Option Table} (h : History w q s) :
    ∀ t, s = some t → UniqueKey t := by
  induction h with
  | absent => intro t h; cases h
  | @run prev db t day _ hq hsem ih =>
    intro _ he; cases he
    cases prev with
    | none => exact hq.2.2 t hsem
    | some old => exact ((update (w.on day) db q old (ih old rfl) hq).2 t hsem).1
-- end proof

/-! ## Counterexamples -/

def w0 : World := ⟨0, fun _ _ => .error .raised⟩
def src (t : Table) : Database := fun n => if n = "src" then some t else none
def ins (t : Table) : Node := .merge 1 (.values t)

/-- Two source rows with one key: the MERGE fails when the key is in the table, … -/
theorem conflict_fails :
    (ins [[.int 1, .int 7], [.int 1, .int 8]]).Sem w0 (src []) (some [[.int 1, .int 0]]) .failure :=
  .inl ⟨_, ⟨.id, rfl, .refl _⟩, .inl ⟨by decide, rfl⟩⟩

/-- … and inserts both when it is not: the key is no longer unique. -/
theorem duplicate_inserted :
    (ins [[.int 1, .int 7], [.int 1, .int 8]]).Sem w0 (src []) (some []) (.success [[.int 1, .int 7], [.int 1, .int 8]]) :=
  .inl ⟨_, ⟨.id, rfl, .refl _⟩, .inr ⟨by decide, _, rfl, by decide⟩⟩

/-- A NULL key never matches: the same row is inserted again by every run. -/
theorem null_key_repeats :
    (ins [[.null, .int 7]]).Sem w0 (src []) (some [[.null, .int 7]]) (.success [[.null, .int 7], [.null, .int 7]]) :=
  .inl ⟨_, ⟨.id, rfl, .refl _⟩, .inr ⟨by decide, _, rfl, by decide⟩⟩

end Cases.IncrementalMerge
