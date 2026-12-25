import Shop.Snap.Requirements
import Flowtract.GoogleSql.Core.Builtin.CastLaws
import Flowtract.GoogleSql.Core.Merge.Forms

/-!
# Shop.Snap.Rows — what the MERGE of the snapshot does to the history, as lists of rows

No plan occurs here. `Staged` says what has to be known of the rows dbt puts into its temporary table; `history_after` follows from it.
-/

namespace Shop.Snap.ProofAux

open Flowtract Flowtract.GoogleSql.Core

abbrev int (n : Int) : Value := some (.int n)
abbrev at' (u : Int) : Value := some (.timestamp u)
abbrev str (s : String) : Value := some (.str s)

def Dated (u : Int) : Prop := timestampMin ≤ u ∧ u ≤ timestampMax
def Amount (m : Value) : Prop := m = none ∨ ∃ i, m = int i

def IsOrder (o : Row) : Prop := ∃ n u m c b d, o = [int n, c, m, b, d, at' u] ∧ Dated u ∧ Amount m
def IsRecord (r : Row) : Prop :=
  ∃ n u m s f v, r = [int n, m, s, str (recordId n u), at' u, f, v] ∧ Dated u ∧ Amount m ∧ (v = none ∨ ∃ t, v = at' t)

/-- The premises, about the rows. -/
structure Known (orders old : Table) : Prop where
  rows : ∀ o ∈ orders, IsOrder o
  ids : (orders.map (·[0]?)).Nodup
  records : ∀ r ∈ old, IsRecord r
  scds : (old.map (·[3]?)).Nodup
  opens : ((old.filter isOpen).map (·[0]?)).Nodup
  dated : ∀ o ∈ orders, ∀ r ∈ old, isOpen r = true → o[0]? = r[0]? → o[5]? = r[4]? → o[2]? = r[1]?
  apart : Hash.NoCollision Hash.md5 (orders.filterMap (idTextAt 0 5) ++ old.filterMap (idTextAt 0 4))

theorem idText_inj {n m u v : Int} (hu : Dated u) (hv : Dated v) (h : idText n u = idText m v) : n = m ∧ u = v := by
  have h := Hash.utf8_inj.1 h
  simp only [String.toList_append, String.toList_ofList, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := append_sep_inj (intChars_free (by decide) (by decide)) (intChars_free (by decide) (by decide)) h
  exact ⟨intChars_inj h1, timestampChars_inj hu hv h2⟩

variable {orders old src : Table}

/-- The key and the time of an identifier that occurs. -/
def Occurs (orders old : Table) (n u : Int) : Prop :=
  Dated u ∧ idText n u ∈ orders.filterMap (idTextAt 0 5) ++ old.filterMap (idTextAt 0 4)

theorem Known.id_inj (K : Known orders old) {n m u v : Int} (h1 : Occurs orders old n u) (h2 : Occurs orders old m v)
    (h : recordId n u = recordId m v) : n = m ∧ u = v :=
  idText_inj h1.1 h2.1 (K.apart _ h1.2 _ h2.2 (Hash.toHex_inj.1 (String.ofList_injective h)))

theorem occurs_order {n u : Int} {m c b d : Value} (h : [int n, c, m, b, d, at' u] ∈ orders) (hu : Dated u) : Occurs orders old n u :=
  ⟨hu, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)⟩
theorem occurs_record {n u : Int} {m s i f v : Value} (h : [int n, m, s, i, at' u, f, v] ∈ old) (hu : Dated u) : Occurs orders old n u :=
  ⟨hu, List.mem_append_right _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)⟩

/-- The row dbt stages for an order it has to insert. -/
def insRow (n u : Int) (m : Value) : Row := [str "insert", int n, m, at' u, int n, at' u, at' u, none, str (recordId n u)]

/-- A row dbt stages to end the record with the identifier `i`. -/
def Ends (i : Value) (b : Row) : Prop := ∃ k c1 c2 c3 c4 c5 c6 t, (k = "update" ∨ k = "delete") ∧ b = [str k, c1, c2, c3, c4, c5, c6, at' t, i]

/-- What is known of the staged rows. -/
structure Staged (orders old src : Table) : Prop where
  kinds : ∀ b ∈ src, (∃ n u m c x d, [int n, c, m, x, d, at' u] ∈ orders ∧ Dated u ∧ b = insRow n u m) ∨
    ∃ a ∈ old, isOpen a = true ∧ ∃ i, a[3]? = some i ∧ Ends i b
  key : (src.map (·[8]?)).Nodup
  once : ((src.filter fun b => decide (b[0]? = some (str "insert"))).map (·[1]?)).Nodup
  ended : ∀ n u m, insRow n u m ∈ src → ∀ a ∈ old, isOpen a = true → a[0]? = some (int n) → ∃ i, a[3]? = some i ∧ ∃ b ∈ src, Ends i b

theorem Staged.perm {src' : Table} (h : Staged orders old src) (p : src'.Perm src) : Staged orders old src' :=
  ⟨fun b hb => h.kinds b (p.mem_iff.1 hb), (p.map _).nodup_iff.2 h.key, ((p.filter _).map _).nodup_iff.2 h.once,
    fun n u m hb a ha ho hn => let ⟨i, hi, b, hb', he⟩ := h.ended n u m (p.mem_iff.1 hb) a ha ho hn; ⟨i, hi, b, p.mem_iff.2 hb', he⟩⟩

/-! ## The MERGE -/

/-- 意味: snapshot の MERGE の規則について使うこと。 -/
structure Rule (M : Merge.Rules) : Prop where
  ends : ∀ (n : Value) m s i u f k c1 c2 c3 c4 c5 c6 t j, (k = "update" ∨ k = "delete") →
    M.both [n, m, s, i, u, f, none] [str k, c1, c2, c3, c4, c5, c6, at' t, j] = (1, [n, m, s, i, u, f, at' t])
  closed : ∀ (n : Value) m s i u f t k c1 c2 c3 c4 c5 c6 c7 j, (M.both [n, m, s, i, u, f, at' t] [str k, c1, c2, c3, c4, c5, c6, c7, j]).1 = 0
  keeps : ∀ (n : Value) m s i u f v c1 c2 c3 c4 c5 c6 c7 j, (M.both [n, m, s, i, u, f, v] [str "insert", c1, c2, c3, c4, c5, c6, c7, j]).1 = 0
  target : ∀ (n : Value) m s i u f v, (M.target [n, m, s, i, u, f, v]).1 = 0
  born : ∀ n u m, M.source (insRow n u m) = (2, [int n, m, at' u, str (recordId n u), at' u, at' u, none])
  skip : ∀ k c1 c2 c3 c4 c5 c6 c7 j, (k = "update" ∨ k = "delete") → (M.source [str k, c1, c2, c3, c4, c5, c6, c7, j]).1 = 0
  writes : M.writes 0 = false ∧ M.writes 1 = true ∧ M.writes 2 = true

variable {M : Merge.Rules}

theorem open_iff {a b c d e f v : Value} : isOpen [a, b, c, d, e, f, v] = true ↔ v = none := by simp [isOpen]

theorem Staged.shape (H : Staged orders old src) (K : Known orders old) : ∀ b ∈ src, ∃ k c1 c2 c3 c4 c5 c6 c7 j,
    b = [str k, c1, c2, c3, c4, c5, c6, c7, str j] := fun b hb => by
  rcases H.kinds b hb with ⟨n, u, m, c, x, d, -, -, rfl⟩ | ⟨a, ha, -, i, hi, k, c1, c2, c3, c4, c5, c6, t, -, rfl⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · obtain ⟨n, u, m, s, f, v, rfl, -⟩ := K.records a ha
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

/-- The rows belong together that have the same identifier. -/
def On (M : Merge.Rules) (old src : Table) : Prop := ∀ a ∈ old, ∀ b ∈ src, M.on a b = true ↔ a[3]? = b[8]?

theorem single (J : On M old src) (H : Staged orders old src) : ∀ a ∈ old, (src.filter (M.on a)).length ≤ 1 :=
  Merge.Rules.one_of_key (k := (·[3]?)) (k' := (·[8]?)) H.key fun _ ha _ hb h => (J _ ha _ hb).1 h

/-- A record stays, or its end is written; an open record that a staged row ends does not stay. -/
theorem fate_cases (R : Rule M) (J : On M old src) (K : Known orders old) (H : Staged orders old src) {a : Row} (ha : a ∈ old) :
    (M.fate src a = [a] ∧ ∀ b ∈ src, ∀ i, a[3]? = some i → isOpen a = true → ¬ Ends i b) ∨
      ∃ n m s i u f t, a = [n, m, s, i, u, f, none] ∧ M.fate src a = [[n, m, s, i, u, f, at' t]] := by
  obtain ⟨n, u, m, s, f, v, rfl, -, -, hv⟩ := K.records a ha
  match e : src.filter (M.on [int n, m, s, str (recordId n u), at' u, f, v]), single J H _ ha with
  | [], _ =>
    refine .inl ⟨Merge.Rules.fate_free e (R.target _ _ _ _ _ _ _) R.writes.1, fun b hb i hi _ he => ?_⟩
    have := (J _ ha _ hb).2 (by obtain ⟨k, c1, c2, c3, c4, c5, c6, t, -, rfl⟩ := he; exact hi)
    exact absurd (e ▸ List.mem_filter.2 ⟨hb, this⟩) List.not_mem_nil
  | [b], _ =>
    obtain ⟨hb, hon⟩ := List.mem_filter.1 (e ▸ List.mem_singleton.2 rfl : b ∈ src.filter _)
    have idle : (M.both [int n, m, s, str (recordId n u), at' u, f, v] b).1 = 0 →
        M.fate src [int n, m, s, str (recordId n u), at' u, f, v] = [[int n, m, s, str (recordId n u), at' u, f, v]] := fun h =>
      Merge.Rules.fate_idle (fun x hx => by
        simp only [Merge.Rules.acts, e, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hx
        rw [hx]; exact h) R.writes.1
    rcases hv with rfl | ⟨t, rfl⟩
    · rcases H.kinds b hb with ⟨n', u', m', c, x, d, -, -, rfl⟩ | ⟨a, _, -, i, _, k, c1, c2, c3, c4, c5, c6, t, hk, rfl⟩
      · refine .inl ⟨idle (R.keeps ..), fun b' hb' i hi _ he => ?_⟩
        have : M.on [int n, m, s, str (recordId n u), at' u, f, none] b' = true :=
          (J _ ha _ hb').2 (by obtain ⟨k, c1, c2, c3, c4, c5, c6, t, -, rfl⟩ := he; exact hi)
        have : b' ∈ [insRow n' u' m'] := e ▸ List.mem_filter.2 ⟨hb', this⟩
        obtain ⟨k, c1, c2, c3, c4, c5, c6, t, hk, rfl⟩ := he
        simp only [List.mem_singleton, insRow, List.cons.injEq, Option.some.injEq, Datum.str.injEq] at this
        rcases hk with rfl | rfl <;> exact absurd this.1 (by decide)
      · refine .inr ⟨_, _, _, _, _, _, t, rfl, ?_⟩
        have h := R.ends (int n) m s (str (recordId n u)) (at' u) f k c1 c2 c3 c4 c5 c6 t i hk
        rw [Merge.Rules.fate_one e (by rw [h]; exact Int.one_ne_zero) (by rw [h]; exact R.writes.2.1), h]
    · obtain ⟨k, c1, c2, c3, c4, c5, c6, c7, j, rfl⟩ := H.shape K b hb
      exact .inl ⟨idle (R.closed ..), fun _ _ _ _ ho => absurd (open_iff.1 ho) (by simp)⟩
  | _ :: _ :: _, h => simp at h

theorem born_cases (R : Rule M) (H : Staged orders old src) {b : Row} (hb : b ∈ src) :
    (∃ n u m c x d, [int n, c, m, x, d, at' u] ∈ orders ∧ Dated u ∧ b = insRow n u m ∧
      M.born b = [[int n, m, at' u, str (recordId n u), at' u, at' u, none]]) ∨ (b[0]? ≠ some (str "insert") ∧ M.born b = []) := by
  rcases H.kinds b hb with ⟨n, u, m, c, x, d, ho, hu, rfl⟩ | ⟨a, -, -, i, -, k, c1, c2, c3, c4, c5, c6, t, hk, rfl⟩
  · exact .inl ⟨n, u, m, c, x, d, ho, hu, rfl, by simp [Merge.Rules.born, Merge.Rules.written, R.born, R.writes]⟩
  · refine .inr ⟨?_, by simp [Merge.Rules.born, Merge.Rules.written, R.skip _ _ _ _ _ _ _ _ _ hk, R.writes]⟩
    rcases hk with rfl | rfl <;> simp

/-- What stays open of the old rows, and what is added, seen by the order number. -/
theorem open_sublist {f : Row → List Row} {g : Row → Bool} {k k' : Row → Option Value} : ∀ {l : List Row},
    (∀ a ∈ l, (((f a).filter isOpen).map k).Sublist (if g a then [k' a] else [])) →
      (((l.flatMap f).filter isOpen).map k).Sublist ((l.filter g).map k')
  | [], _ => .slnil
  | a :: l, h => by
    have ih := open_sublist fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 := h a List.mem_cons_self
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.filter_cons]
    split <;> rename_i hg <;> simp only [hg, ↓reduceIte, Bool.false_eq_true] at h1
    · exact h1.append ih
    · exact h1.append ih

theorem history_after (R : Rule M) (J : On M old src) (K : Known orders old) (H : Staged orders old src) : History (M.result old src) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Merge.Rules.result_forall (fun a ha r hr => ?_) fun b hb r hr => ?_
    · obtain ⟨n, u, m, s, f, v, e, -⟩ := K.records a ha
      rcases fate_cases R J K H ha with ⟨h, -⟩ | ⟨n', m', s', i, u', f', t, e', h⟩ <;> rw [h, List.mem_singleton] at hr <;> subst hr
      · rw [e]; exact ⟨n, u, rfl, rfl, rfl⟩
      · rw [e] at e'
        simp only [List.cons.injEq] at e'
        obtain ⟨rfl, -, -, rfl, rfl, -⟩ := e'
        exact ⟨n, u, rfl, rfl, rfl⟩
    · rcases born_cases R H hb with ⟨n, u, m, c, x, d, -, -, -, h⟩ | ⟨-, h⟩ <;> rw [h] at hr
      · rw [List.mem_singleton.1 hr]; exact ⟨n, u, rfl, rfl, rfl⟩
      · cases hr
  · refine Merge.Rules.result_keyed (k' := (·[8]?)) K.scds H.key (fun a ha => ?_) (fun b hb => ?_)
      fun a ha b hb h => .inl ((J _ ha _ hb).2 h)
    · rcases fate_cases R J K H ha with ⟨h, -⟩ | ⟨n', m', s', i, u', f', t, rfl, h⟩ <;> rw [h] <;> exact .refl _
    · rcases born_cases R H hb with ⟨n, u, m, c, x, d, -, -, rfl, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact .refl _
      · exact List.nil_sublist _
  · unfold Merge.Rules.result
    rw [List.filter_append, List.map_append]
    refine List.nodup_append.2 ⟨(open_sublist (g := isOpen) (k' := (·[0]?)) fun a ha => ?_).nodup K.opens,
      (open_sublist (g := fun b => decide (b[0]? = some (str "insert"))) (k' := (·[1]?)) fun b hb => ?_).nodup
        (((List.filter_sublist.filter _).map _).nodup H.once), ?_⟩
    · rcases fate_cases R J K H ha with ⟨h, -⟩ | ⟨n', m', s', i, u', f', t, rfl, h⟩ <;> rw [h]
      · cases ho : isOpen a <;> simp [ho]
      · simp [isOpen]
    · rcases born_cases R H (List.mem_filter.1 hb).1 with ⟨n, u, m, c, x, d, -, -, rfl, h⟩ | ⟨h0, h⟩ <;> rw [h]
      · simp [isOpen, insRow]
      · simp
    · rintro x hx y hy rfl
      obtain ⟨r, hr, e1⟩ := List.mem_map.1 hx
      obtain ⟨r', hr', e2⟩ := List.mem_map.1 hy
      obtain ⟨hr, o1⟩ := List.mem_filter.1 hr
      obtain ⟨hr', -⟩ := List.mem_filter.1 hr'
      obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨b, hb, hr'⟩ := List.mem_flatMap.1 hr'
      have hb := (List.mem_filter.1 hb).1
      rcases born_cases R H hb with ⟨n, u, m, c, x, d, -, -, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] at hr'
      · rw [List.mem_singleton.1 hr'] at e2
        rcases fate_cases R J K H ha with ⟨h', stay⟩ | ⟨n', m', s', i, u', f', t, rfl, h'⟩ <;> rw [h', List.mem_singleton] at hr <;> subst hr
        · obtain ⟨i, hi, b', hb', he⟩ := H.ended n u m hb _ ha o1 (e1.trans e2.symm)
          exact stay b' hb' i hi o1 he
        · exact absurd (open_iff.1 o1) (by simp)
      · cases hr'

end Shop.Snap.ProofAux
