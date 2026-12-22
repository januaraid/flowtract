import Flowtract.GoogleSql.Lemmas

/-!
# AND and OR with any number of operands in the present model

The analyzer gives `a AND b AND c` as one call with three operands; the present model has a
rule for two (`Conn.Out`). Nesting that rule is not a definition: the permitted results depend
on the nesting (`nesting_matters`). `OutN` is a direct rule for a list of operands, and
`nary_iff` proves what it is: exactly the results that some order and some nesting of the
binary rule permits. The documentation fixes neither, so all of them are permitted.

Nothing here changes `formal/`; it shows that the rule can be stated there today.
-/

namespace Bridge.Nary

open Flowtract.GoogleSql

/-- A result of an operand of type BOOL. -/
inductive IsBool : Res → Prop
  | error (e) : IsBool (.error e)
  | null : IsBool (.ok none)
  | bool (b : Bool) : IsBool (.ok (Value.bool b))

/-- The results of combining all operands with the binary rule, in any order and nesting. -/
inductive Nest (c : Conn) : List Res → Res → Prop
  | one (r) : Nest c [r] r
  | node {xs ys zs r s t} : Nest c xs r → Nest c ys s → zs.Perm (xs ++ ys) → c.Out r s t → Nest c zs t

/-- **The direct rule**: an error of an operand may surface; a deciding operand may decide
alone; NULL is possible if an operand is NULL and no operand decides, or a failing one may
hide the decision; otherwise every operand has the other value. -/
def OutN (c : Conn) (rs : List Res) (t : Res) : Prop :=
  (∃ e, Except.error e ∈ rs ∧ t = .error e) ∨
  (.ok (Value.bool c.absorbing) ∈ rs ∧ t = .ok (Value.bool c.absorbing)) ∨
  (.ok none ∈ rs ∧ (.ok (Value.bool c.absorbing) ∈ rs → ∃ e, Except.error e ∈ rs) ∧ t = .ok none) ∨
  ((∀ r ∈ rs, r = .ok (Value.bool !c.absorbing)) ∧ t = .ok (Value.bool !c.absorbing))

theorem strict_null_null (c : Conn) : c.strict none none = .ok none := by cases c <;> rfl
theorem strict_null_other (c : Conn) : c.strict none (Value.bool !c.absorbing) = .ok none := by cases c <;> rfl
theorem strict_other_null (c : Conn) : c.strict (Value.bool !c.absorbing) none = .ok none := by cases c <;> rfl
theorem strict_other_other (c : Conn) :
    c.strict (Value.bool !c.absorbing) (Value.bool !c.absorbing) = .ok (Value.bool !c.absorbing) := by
  cases c <;> rfl

theorem abs_ne (c : Conn) : (.ok (Value.bool c.absorbing) : Res) ≠ .ok (Value.bool !c.absorbing) := by
  cases c <;> simp [Conn.absorbing, Value.bool]

/-- What the result says about the operands. -/
theorem OutN.inv {c : Conn} {rs : List Res} {t : Res} (h : OutN c rs t) :
    (∀ e, t = .error e → .error e ∈ rs) ∧
    (t = .ok (Value.bool c.absorbing) → .ok (Value.bool c.absorbing) ∈ rs) ∧
    (t = .ok none → .ok none ∈ rs ∧ (.ok (Value.bool c.absorbing) ∈ rs → ∃ e, Except.error e ∈ rs)) ∧
    (t = .ok (Value.bool !c.absorbing) → ∀ r ∈ rs, r = .ok (Value.bool !c.absorbing)) := by
  have hn := abs_ne c
  rcases h with ⟨e, h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, h', rfl⟩ | ⟨h, rfl⟩
  · exact ⟨fun _ he => he ▸ h, nofun, nofun, nofun⟩
  · exact ⟨nofun, fun _ => h, nofun, fun he => absurd he hn⟩
  · exact ⟨nofun, nofun, fun _ => ⟨h, h'⟩, nofun⟩
  · exact ⟨nofun, fun he => absurd he.symm hn, nofun, fun _ => h⟩

theorem OutN.isBool {c : Conn} {rs : List Res} {t : Res} (h : OutN c rs t) : IsBool t := by
  rcases h with ⟨e, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> constructor

/-- The four kinds of results. -/
theorem IsBool.cases' (c : Conn) {r : Res} (h : IsBool r) : (∃ e, r = .error e) ∨ r = .ok none ∨
    r = .ok (Value.bool c.absorbing) ∨ r = .ok (Value.bool !c.absorbing) := by
  cases h with
  | error e => exact .inl ⟨e, rfl⟩
  | null => exact .inr (.inl rfl)
  | bool b => cases c <;> cases b <;> simp [Conn.absorbing]

/-- Every nesting stays inside the direct rule. -/
theorem nest_outN {c : Conn} {rs : List Res} {t : Res} (h : Nest c rs t) : (∀ r ∈ rs, IsBool r) → OutN c rs t := by
  induction h with
  | one r =>
    intro hb
    rcases (hb r List.mem_cons_self).cases' c with ⟨e, rfl⟩ | rfl | rfl | rfl
    · exact .inl ⟨e, by simp, rfl⟩
    · exact .inr (.inr (.inl ⟨by simp, (fun h => by simp [Value.bool] at h), rfl⟩))
    · exact .inr (.inl ⟨by simp, rfl⟩)
    · exact .inr (.inr (.inr ⟨by simp, rfl⟩))
  | @node xs ys zs r s t _ _ hp ho ihx ihy =>
    intro hb
    have hx := ihx fun r h => hb r (hp.mem_iff.2 (List.mem_append_left _ h))
    have hy := ihy fun r h => hb r (hp.mem_iff.2 (List.mem_append_right _ h))
    have inl : ∀ {r}, r ∈ xs → r ∈ zs := fun h => hp.mem_iff.2 (List.mem_append_left _ h)
    have inr : ∀ {r}, r ∈ ys → r ∈ zs := fun h => hp.mem_iff.2 (List.mem_append_right _ h)
    obtain ⟨xe, xa, xn, xo⟩ := hx.inv
    obtain ⟨ye, ya, yn, yo⟩ := hy.inv
    rcases ho with ⟨e, h | h, rfl⟩ | ⟨h | h, rfl⟩ | ⟨⟨e, ⟨h, h'⟩ | ⟨h, h'⟩⟩, rfl⟩ | ⟨x, y, h, h', rfl⟩
    · exact .inl ⟨e, inl (xe e h), rfl⟩
    · exact .inl ⟨e, inr (ye e h), rfl⟩
    · exact .inr (.inl ⟨inl (xa h), rfl⟩)
    · exact .inr (.inl ⟨inr (ya h), rfl⟩)
    · exact .inr (.inr (.inl ⟨inr (yn h').1, fun _ => ⟨e, inl (xe e h)⟩, rfl⟩))
    · exact .inr (.inr (.inl ⟨inl (xn h).1, fun _ => ⟨e, inr (ye e h')⟩, rfl⟩))
    · subst h h'
      have nullx : (Except.ok x : Res) = .ok none → (Except.ok y : Res) = .ok none ∨ (Except.ok y : Res) = .ok (Value.bool !c.absorbing) →
          OutN c zs (.ok none) := fun h h' => .inr (.inr (.inl ⟨inl (xn h).1, fun ha => by
        rcases List.mem_append.1 (hp.mem_iff.1 ha) with ha | ha
        · exact ((xn h).2 ha).imp fun _ h => inl h
        · rcases h' with h' | h'
          · exact ((yn h').2 ha).imp fun _ h => inr h
          · exact absurd (yo h' _ ha) (abs_ne c), rfl⟩))
      rcases hx.isBool.cases' c with ⟨_, h⟩ | h | h | h
      · cases h
      · rcases hy.isBool.cases' c with ⟨_, h'⟩ | h' | h' | h'
        · cases h'
        · have := nullx h (.inl h'); cases h; cases h'; rwa [strict_null_null]
        · have ha := ya h'; cases h; cases h'
          rw [Conn.strict_absorb c _ _ _ _ rfl rfl (.inr rfl)]; exact .inr (.inl ⟨inr ha, rfl⟩)
        · have := nullx h (.inr h'); cases h; cases h'; rwa [strict_null_other]
      · have ha := xa h
        obtain ⟨q, hq⟩ : ∃ q, y.asBool = .ok q := by
          rcases hy.isBool.cases' c with ⟨_, h'⟩ | h' | h' | h' <;> cases h' <;> exact ⟨_, rfl⟩
        cases h
        rw [Conn.strict_absorb c _ _ _ _ rfl hq (.inl rfl)]; exact .inr (.inl ⟨inl ha, rfl⟩)
      · rcases hy.isBool.cases' c with ⟨_, h'⟩ | h' | h' | h'
        · cases h'
        · have hn := yn h'
          have hall := xo h
          cases h; cases h'; rw [strict_other_null]
          refine .inr (.inr (.inl ⟨inr hn.1, fun ha => ?_, rfl⟩))
          rcases List.mem_append.1 (hp.mem_iff.1 ha) with ha | ha
          · exact absurd (hall _ ha) (abs_ne c)
          · exact (hn.2 ha).imp fun _ h => inr h
        · have ha := ya h'; cases h; cases h'
          rw [Conn.strict_absorb c _ _ _ _ rfl rfl (.inr rfl)]; exact .inr (.inl ⟨inr ha, rfl⟩)
        · have allx := xo h; have ally := yo h'
          cases h; cases h'; rw [strict_other_other]
          refine .inr (.inr (.inr ⟨fun r hr => ?_, rfl⟩))
          exact (List.mem_append.1 (hp.mem_iff.1 hr)).elim (allx r) (ally r)

/-- `r` first, then the others together. -/
theorem Nest.first {c : Conn} {rs rest : List Res} {r s t : Res} (hp : rs.Perm (r :: rest))
    (h : Nest c rest s) (ho : c.Out r s t) : Nest c rs t := .node (.one r) h hp ho

/-- Some result always exists. -/
theorem nest_exists {c : Conn} : ∀ {rs : List Res}, rs ≠ [] → (∀ r ∈ rs, IsBool r) → ∃ t, Nest c rs t
  | [], h, _ => absurd rfl h
  | [r], _, _ => ⟨r, .one r⟩
  | r :: r' :: rest, _, hb => by
    obtain ⟨s, hs⟩ := nest_exists (c := c) (rs := r' :: rest) (by simp) fun r h => hb r (List.mem_cons_of_mem _ h)
    have h1 := hb r List.mem_cons_self
    have h2 := (nest_outN hs fun r h => hb r (List.mem_cons_of_mem _ h)).isBool
    cases h1 with
    | error e => exact ⟨_, .first (.refl _) hs (.inl ⟨e, .inl rfl, rfl⟩)⟩
    | null =>
      cases h2 with
      | error e => exact ⟨_, .first (.refl _) hs (.inl ⟨e, .inr rfl, rfl⟩)⟩
      | null => exact ⟨_, .first (.refl _) hs (.inr (.inr (.inr ⟨_, _, rfl, rfl, rfl⟩)))⟩
      | bool b => exact ⟨_, .first (.refl _) hs (.inr (.inr (.inr ⟨_, _, rfl, rfl, rfl⟩)))⟩
    | bool a =>
      cases h2 with
      | error e => exact ⟨_, .first (.refl _) hs (.inl ⟨e, .inr rfl, rfl⟩)⟩
      | null => exact ⟨_, .first (.refl _) hs (.inr (.inr (.inr ⟨_, _, rfl, rfl, rfl⟩)))⟩
      | bool b => exact ⟨_, .first (.refl _) hs (.inr (.inr (.inr ⟨_, _, rfl, rfl, rfl⟩)))⟩

theorem split_mem {rs : List Res} {r : Res} (h : r ∈ rs) : ∃ rest, rs.Perm (r :: rest) :=
  let ⟨a, b, h⟩ := List.append_of_mem h
  ⟨a ++ b, h ▸ List.perm_middle⟩

/-- An operand whose result decides alone whatever the others give. -/
theorem nest_alone {c : Conn} {rs : List Res} {r : Res} (hb : ∀ r ∈ rs, IsBool r) (h : r ∈ rs)
    (ho : ∀ s, c.Out r s r) : Nest c rs r := by
  obtain ⟨rest, hp⟩ := split_mem h
  cases rest with
  | nil => rw [List.perm_singleton.1 hp]; exact .one r
  | cons a l =>
    obtain ⟨s, hs⟩ := nest_exists (c := c) (rs := a :: l) (by simp) fun x hx => hb x (hp.mem_iff.2 (List.mem_cons_of_mem _ hx))
    exact .first hp hs (ho s)

/-- **The direct rule is the union of all orders and nestings of the binary rule.** -/
theorem nary_iff {c : Conn} {rs : List Res} (hne : rs ≠ []) (hb : ∀ r ∈ rs, IsBool r) (t : Res) :
    Nest c rs t ↔ OutN c rs t := by
  refine ⟨fun h => nest_outN h hb, ?_⟩
  rintro (⟨e, h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, ha, rfl⟩ | ⟨h, rfl⟩)
  · exact nest_alone hb h fun s => .inl ⟨e, .inl rfl, rfl⟩
  · exact nest_alone hb h fun s => .inr (.inl ⟨.inl rfl, rfl⟩)
  · obtain ⟨rest, hp⟩ := split_mem h
    have hbr : ∀ r ∈ rest, IsBool r := fun x hx => hb x (hp.mem_iff.2 (List.mem_cons_of_mem _ hx))
    cases rest with
    | nil => rw [List.perm_singleton.1 hp]; exact .one _
    | cons a l =>
      by_cases he : ∃ e, Except.error e ∈ rs
      · obtain ⟨e, he⟩ := he
        have he' : Except.error e ∈ a :: l := (List.mem_cons.1 (hp.mem_iff.1 he)).resolve_left nofun
        exact .first hp (nest_alone hbr he' fun s => .inl ⟨e, .inl rfl, rfl⟩) (.inr (.inr (.inl ⟨⟨e, .inr ⟨rfl, rfl⟩⟩, rfl⟩)))
      · obtain ⟨s, hs⟩ := nest_exists (c := c) (rs := a :: l) (by simp) hbr
        have hi := nest_outN hs hbr
        have up : ∀ {x}, x ∈ a :: l → x ∈ rs := fun h => hp.mem_iff.2 (List.mem_cons_of_mem _ h)
        rcases hi.isBool.cases' c with ⟨e, rfl⟩ | rfl | rfl | rfl
        · exact absurd ⟨e, up (hi.inv.1 e rfl)⟩ he
        · exact .first hp hs (.inr (.inr (.inr ⟨_, _, rfl, rfl, (strict_null_null c).symm⟩)))
        · exact absurd (ha (up (hi.inv.2.1 rfl))) he
        · exact .first hp hs (.inr (.inr (.inr ⟨_, _, rfl, rfl, (strict_null_other c).symm⟩)))
  · cases rs with
    | nil => exact absurd rfl hne
    | cons a l =>
      have h1 := h a List.mem_cons_self
      cases l with
      | nil => rw [← h1]; exact .one a
      | cons b l =>
        have hbr : ∀ r ∈ b :: l, IsBool r := fun x hx => hb x (List.mem_cons_of_mem _ hx)
        obtain ⟨s, hs⟩ := nest_exists (c := c) (rs := b :: l) (by simp) hbr
        have hi := nest_outN hs hbr
        have hall : ∀ r ∈ b :: l, r = .ok (Value.bool !c.absorbing) := fun r hr => h r (List.mem_cons_of_mem _ hr)
        rcases hi.isBool.cases' c with ⟨e, rfl⟩ | rfl | rfl | rfl
        · exact nomatch hall _ (hi.inv.1 e rfl)
        · exact nomatch hall _ (hi.inv.2.2.1 rfl).1
        · exact absurd (hall _ (hi.inv.2.1 rfl)) (abs_ne c)
        · exact .first (.refl _) hs (.inr (.inr (.inr ⟨_, _, h1, rfl, (strict_other_other c).symm⟩)))

/-- Without a failing operand there is one result; with one, a failure is permitted. So
which rule is taken for several operands does not change whether a verification of normal
execution is established. -/
theorem outN_sure {c : Conn} {rs : List Res} (hne : rs ≠ []) (hb : ∀ r ∈ rs, IsBool r) :
    ((∃ e, Except.error e ∈ rs) ↔ ∃ e, OutN c rs (.error e)) ∧
    ((¬ ∃ e, Except.error e ∈ rs) → ∃ v, ∀ t, OutN c rs t ↔ t = v) := by
  refine ⟨⟨fun ⟨e, h⟩ => ⟨e, .inl ⟨e, h, rfl⟩⟩, fun ⟨e, h⟩ => ⟨e, h.inv.1 e rfl⟩⟩, fun hno => ?_⟩
  obtain ⟨v, hv⟩ := nest_exists (c := c) hne hb
  have hv := nest_outN hv hb
  refine ⟨v, fun t => ⟨fun ht => ?_, fun h => h ▸ hv⟩⟩
  obtain ⟨te, ta, tn, to⟩ := ht.inv
  obtain ⟨ve, va, vn, vo⟩ := hv.inv
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  rcases ht.isBool.cases' c with ⟨e, h⟩ | h | h | h
  · exact absurd ⟨e, te e h⟩ hno
  all_goals
    rcases hv.isBool.cases' c with ⟨e', h'⟩ | h' | h' | h'
    · exact absurd ⟨e', ve e' h'⟩ hno
  all_goals first
    | exact h.trans h'.symm
    | exact absurd ((tn h).2 (va h')) hno
    | exact absurd ((vn h').2 (ta h)) hno
    | exact nomatch vo h' _ (tn h).1
    | exact nomatch to h _ (vn h').1
    | exact absurd (vo h' _ (ta h)) (abs_ne c)
    | exact absurd (to h _ (va h')) (abs_ne c)

/-- For two operands the direct rule is the present one. -/
theorem outN_two {c : Conn} {a b : Res} (ha : IsBool a) (hb : IsBool b) (t : Res) : OutN c [a, b] t ↔ c.Out a b t := by
  have hne : [a, b] ≠ [] := by simp
  have hbs : ∀ r ∈ [a, b], IsBool r := by simp [ha, hb]
  refine ⟨fun h => ?_, fun h => nest_outN (.node (.one a) (.one b) (.refl _) h) hbs⟩
  have na := ha.cases' c
  have nb := hb.cases' c
  rcases h with ⟨e, h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, h', rfl⟩ | ⟨h, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact .inl ⟨e, h.imp Eq.symm Eq.symm, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact .inr (.inl ⟨h.imp Eq.symm Eq.symm, rfl⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
    rcases h with rfl | rfl
    · rcases nb with ⟨e, rfl⟩ | rfl | rfl | rfl
      · exact .inr (.inr (.inl ⟨⟨e, .inr ⟨rfl, rfl⟩⟩, rfl⟩))
      · exact .inr (.inr (.inr ⟨_, _, rfl, rfl, (strict_null_null c).symm⟩))
      · exact absurd (h' (.inr rfl)) (by simp)
      · exact .inr (.inr (.inr ⟨_, _, rfl, rfl, (strict_null_other c).symm⟩))
    · rcases na with ⟨e, rfl⟩ | rfl | rfl | rfl
      · exact .inr (.inr (.inl ⟨⟨e, .inl ⟨rfl, rfl⟩⟩, rfl⟩))
      · exact .inr (.inr (.inr ⟨_, _, rfl, rfl, (strict_null_null c).symm⟩))
      · exact absurd (h' (.inl rfl)) (by simp)
      · exact .inr (.inr (.inr ⟨_, _, rfl, rfl, (strict_other_null c).symm⟩))
  · have h1 := h a (by simp); have h2 := h b (by simp)
    exact .inr (.inr (.inr ⟨_, _, h1, h2, (strict_other_other c).symm⟩))

/-- **In the present model the nesting matters**: `NULL AND (FALSE AND <error>)` permits
NULL, `(NULL AND FALSE) AND <error>` does not. -/
theorem nesting_matters (e : SqlError) :
    (∃ r, Conn.Out .and (.ok (Value.bool false)) (.error e) r ∧ Conn.Out .and (.ok none) r (.ok none)) ∧
    ¬ ∃ r, Conn.Out .and (.ok none) (.ok (Value.bool false)) r ∧ Conn.Out .and r (.error e) (.ok none) := by
  refine ⟨⟨.error e, .inl ⟨e, .inr rfl, rfl⟩, .inr (.inr (.inl ⟨⟨e, .inr ⟨rfl, rfl⟩⟩, rfl⟩))⟩, ?_⟩
  rintro ⟨r, h, h'⟩
  have hr : r = .ok (Value.bool false) := by
    rcases h with ⟨_, h | h, -⟩ | ⟨-, h⟩ | ⟨⟨_, ⟨h, -⟩ | ⟨-, h⟩⟩, -⟩ | ⟨x, y, h, h₂, rfl⟩
    · cases h
    · cases h
    · exact h
    · cases h
    · cases h
    · rw [← Except.ok.inj h, ← Except.ok.inj h₂]; rfl
  subst hr
  rcases h' with ⟨_, -, h⟩ | ⟨-, h⟩ | ⟨⟨_, ⟨h, -⟩ | ⟨h, -⟩⟩, -⟩ | ⟨x, y, -, h, -⟩ <;> cases h

end Bridge.Nary
