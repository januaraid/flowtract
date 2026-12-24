import Flowtract.GoogleSql.Tree.Preserve

/-!
# Flowtract.GoogleSql.Tree.ProgressParts — outcomes of the parts of a statement

Lemmas for `Tree.Progress`: if the expressions in it have an outcome on every row, a list of
operands, a condition, a partition, a group and so on have one.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Contract Each EDen Rel Table)

/-! ## Rows with columns -/

/-- 意味: 行 `r` に、並び `cur` のどの列の値もあること。 -/
def Filled (cur : Slots) (r : Asn) : Prop := ∀ c, some c ∈ cur → ∃ v, r c.id = some v

/-- 意味: 外側の行 `o` に、外側から見えるどの列の値もあること。 -/
def FilledOuter (O : Outer) (o : Asn) : Prop := ∃ ρ, Sees O o ρ

theorem Filled.reads {cur : Slots} {r : Asn} (h : Filled cur r) : ∃ ρ, Reads cur r ρ := by
  refine ⟨cur.map fun s => (s.bind fun c => r c.id).getD none, by simp, fun i c hc => ?_⟩
  obtain ⟨v, hv⟩ := h c (List.mem_of_getElem? hc)
  simp [hc, hv]

theorem Filled.nones {cur : Slots} {r : Asn} {α : Type} {hs : List α} (h : Filled cur r) : Filled (cur ++ hs.map fun _ => none) r := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · obtain ⟨_, _, e⟩ := List.mem_map.1 hc; cases e

theorem Filled.place {cur : Slots} {r : Asn} {c : Col} {i : Nat} (h : Filled cur r) (hp : place cur c = .ok i) : ∃ v, r c.id = some v :=
  h c (List.mem_of_getElem? (place_ok hp))

theorem filled_slots {cs : List Col} {r : Asn} : Filled (slots cs) r ↔ ∀ c ∈ cs, ∃ v, r c.id = some v := by
  simp [Filled, slots]

theorem of_filled : ∀ {ids : List ColId} {vs : List Value} {i : ColId}, i ∈ ids → ids.length ≤ vs.length → ∃ v, Asn.of ids vs i = some v
  | j :: ids, v :: vs, i, h, hl => by
    unfold Asn.of
    by_cases e : i = j
    · exact ⟨v, ite_eq_left e⟩
    · rw [ite_eq_right e]; exact of_filled ((List.mem_cons.1 h).resolve_left e) (by simpa using hl)

theorem with_left {a b : Asn} {i : ColId} (h : ∃ v, a i = some v) : ∃ v, (a.with b) i = some v := by
  obtain ⟨v, h⟩ := h; unfold Asn.with; cases b i <;> simp [h]

theorem with_right {a b : Asn} {i : ColId} (h : ∃ v, b i = some v) : ∃ v, (a.with b) i = some v := by
  obtain ⟨v, h⟩ := h; exact ⟨v, by simp [Asn.with, h]⟩

theorem vals_some {r : Asn} : ∀ {ids : List ColId}, (∀ i ∈ ids, ∃ v, r i = some v) → ∃ vs, r.vals ids = some vs ∧ vs.length = ids.length
  | [], _ => ⟨[], rfl, rfl⟩
  | i :: ids, h => by
    obtain ⟨v, hv⟩ := h i (.head _)
    obtain ⟨vs, h1, h2⟩ := vals_some (r := r) (ids := ids) fun j hj => h j (.tail _ hj)
    exact ⟨v :: vs, by rw [Asn.vals] at *; simp [List.mapM_cons, hv, h1], by simp [h2]⟩

theorem mapM_total {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → ∃ bs, l.mapM f = some bs ∧ ∀ b ∈ bs, ∃ a ∈ l, f a = some b
  | [], _ => ⟨[], rfl, nofun⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (.head _)
    obtain ⟨bs, h1, h2⟩ := mapM_total (f := f) (l := l) fun x hx => h x (.tail _ hx)
    refine ⟨b :: bs, by simp [List.mapM_cons, hb, h1], fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, .head _, hb⟩
    · obtain ⟨x, hx, e⟩ := h2 y hy; exact ⟨x, .tail _ hx, e⟩

/-! ## Lists of outcomes -/

section
variable {M : Meaning} {x : Ctx} {o : Asn}

/-- 意味: 並び `cur` の列を持つどの行に対しても、式に結果かエラーがあること。 -/
def ERun (M : Meaning) (x : Ctx) (o : Asn) (cur : Slots) (a : Expr) : Prop := ∀ r, Filled cur r → ∃ res, Expr.Ev M x o r a res

theorem ERun.nones {cur : Slots} {α : Type} {hs : List α} {a : Expr} (h : ERun M x o (cur ++ hs.map fun _ => none) a) : ERun M x o cur a :=
  fun r hr => h r hr.nones

theorem exprs_run {r : Asn} : ∀ {as : List Expr}, (∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) →
    ∃ res, Exprs.Ev M x o r as res ∧ ∀ vs, res = .ok vs → vs.length = as.length
  | [], _ => ⟨_, .nil, by rintro _ ⟨⟩; rfl⟩
  | a :: as, h => by
    obtain ⟨res, h1⟩ := h a (.head _)
    cases res with
    | error e => exact ⟨_, .err (.head _) h1, nofun⟩
    | ok v =>
      obtain ⟨res, h2, h3⟩ := exprs_run (as := as) fun b hb => h b (.tail _ hb)
      cases res with
      | ok vs => exact ⟨_, .cons h1 h2, by rintro _ ⟨⟩; simp [h3 vs rfl]⟩
      | error e => cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2, nofun⟩

theorem operands_run {r : Asn} : ∀ {as : List Expr}, (∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) → ∃ rs, Operands.Ev M x o r as rs
  | [], _ => ⟨_, .nil⟩
  | a :: as, h => by
    obtain ⟨_, h1⟩ := h a (.head _)
    obtain ⟨_, h2⟩ := operands_run (as := as) fun b hb => h b (.tail _ hb)
    exact ⟨_, .cons h1 h2⟩

theorem first_run {r : Asn} : ∀ {as : List Expr}, (∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) → ∃ res, FirstNonNull.Ev M x o r as res
  | [], _ => ⟨_, .nil⟩
  | a :: as, h => by
    obtain ⟨res, h1⟩ := h a (.head _)
    match res, h1 with
    | .error _, h1 => exact ⟨_, .err h1⟩
    | .ok (some _), h1 => exact ⟨_, .found h1⟩
    | .ok none, h1 =>
      obtain ⟨_, h2⟩ := first_run (as := as) fun b hb => h b (.tail _ hb)
      exact ⟨_, .next h1 h2⟩

theorem case_run {r : Asn} {test : Core.Expr → Core.Expr} (v : Value) : ∀ {as : List Expr} {es : List Core.Expr} {e : Core.Expr},
    caseExpr test es = some e → es.length = as.length → (∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) → ∃ res, Case.Ev M x o r v as res
  | [], [], _, h, _, _ => by simp [caseExpr] at h
  | [a], _, _, _, _, ha => by obtain ⟨_, h1⟩ := ha a (.head _); exact ⟨_, .else h1⟩
  | w :: a :: as, _ :: _ :: es, _, h, hl, ha => by
    obtain ⟨res, h1⟩ := ha w (.head _)
    cases res with
    | error e => exact ⟨_, .err h1⟩
    | ok u =>
      cases hs : sameValue v u with
      | true => obtain ⟨_, h2⟩ := ha a (.tail _ (.head _)); exact ⟨_, .hit h1 hs h2⟩
      | false =>
        simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        match es, h with
        | es, ⟨e', h2, _⟩ =>
          obtain ⟨_, h3⟩ := case_run v (as := as) h2 (by simpa using hl) fun b hb => ha b (.tail _ (.tail _ hb))
          exact ⟨_, .miss h1 hs h3⟩
  | _ :: _ :: _, [_], _, _, hl, _ => by simp at hl

/-- AND and OR of any outcomes have an outcome, unless an operand is no BOOL. -/
theorem outN_run (abs : Bool) (rs : List Res) (h : ∀ v, .ok v ∈ rs → v.isBoolish = true) : ∃ res, Core.OutN abs rs res := by
  by_cases h1 : ∃ e, Except.error e ∈ rs
  · obtain ⟨e, h1⟩ := h1; exact ⟨_, .inl ⟨e, h1, rfl⟩⟩
  by_cases h2 : .ok (some (.bool abs)) ∈ rs
  · exact ⟨_, .inr (.inl ⟨h2, rfl⟩)⟩
  by_cases h3 : .ok none ∈ rs
  · exact ⟨_, .inr (.inr (.inl ⟨h3, fun h => absurd h h2, rfl⟩))⟩
  refine ⟨_, .inr (.inr (.inr ⟨fun r hr => ?_, rfl⟩))⟩
  cases r with
  | error e => exact absurd ⟨e, hr⟩ h1
  | ok v => rcases Core.boolish_cases (h v hr) abs with rfl | rfl | rfl <;> first | exact absurd hr h3 | exact absurd hr h2 | rfl

theorem conn_run {r : Asn} {f : Fn} {t : Ty} {as : List Expr} (hf : isAnd f ∨ isOr f) (h : ∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) :
    ∃ res, Expr.Ev M x o r (.call f t as) res := by
  obtain ⟨rs, h1⟩ := operands_run h
  by_cases h2 : ∀ v, .ok v ∈ rs → v.isBoolish = true
  · rcases hf with hf | hf
    · obtain ⟨_, h3⟩ := outN_run false rs h2; exact ⟨_, .conn (.inl ⟨hf, rfl⟩) h1 h3⟩
    · obtain ⟨_, h3⟩ := outN_run true rs h2; exact ⟨_, .conn (.inr ⟨hf, rfl⟩) h1 h3⟩
  · simp only [Classical.not_forall] at h2
    obtain ⟨v, hv, h2⟩ := h2
    exact ⟨_, .connBad hf h1 hv (by simpa using h2)⟩

/-- The forms that do not evaluate all operands. -/
theorem lazy_run {r : Asn} {f : Fn} {t : Ty} {as : List Expr} {es : List Core.Expr} {e : Core.Expr} (hn : f.name ∈ lazyNames)
    (he : lazyExpr f.name es = some e) (hl : es.length = as.length) (h : ∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) :
    ∃ res, Expr.Ev M x o r (.call f t as) res := by
  simp only [lazyNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn
  · exact conn_run (.inl hn) h
  · exact conn_run (.inr hn) h
  · rw [hn] at he; simp [lazyExpr] at he
    match es, as, he, hl with
    | [_, _, _], [c, a, b], _, _ =>
      obtain ⟨res, h1⟩ := h c (.head _)
      cases res with
      | error e => exact ⟨_, .ifErr hn h1⟩
      | ok v =>
        by_cases hv : v = some (.bool true)
        · obtain ⟨_, h2⟩ := h a (by simp); exact ⟨_, .ifTrue hn (hv ▸ h1) h2⟩
        · obtain ⟨_, h2⟩ := h b (by simp); exact ⟨_, .ifElse hn h1 hv h2⟩
  · obtain ⟨_, h1⟩ := first_run h; exact ⟨_, .first (.inr hn) h1⟩
  · obtain ⟨_, h1⟩ := first_run h; exact ⟨_, .first (.inl hn) h1⟩
  · rw [hn] at he; simp [lazyExpr] at he
    obtain ⟨_, h1⟩ := case_run (some (.bool true)) he hl h; exact ⟨_, .caseNo hn h1⟩
  · rw [hn] at he; simp [lazyExpr] at he
    match es, as, he, hl with
    | _ :: w :: a :: es, b :: as, he, hl =>
      obtain ⟨res, h1⟩ := h b (.head _)
      cases res with
      | error e => exact ⟨_, .caseErr hn h1⟩
      | ok v =>
        obtain ⟨_, h2⟩ := case_run v he (by simpa using hl) fun c hc => h c (.tail _ hc)
        exact ⟨_, .caseWith hn h1 h2⟩

/-! ## Rows of a scan -/

/-- The rows a condition keeps are rows it was given. -/
theorem keep_run {p : Expr} : ∀ {l : List Asn}, (∀ r ∈ l, ∃ res, Expr.Ev M x o r p res) →
    ∃ res, Keep.Ev M x o (some p) l res ∧ ∀ k, res = .ok k → ∀ r ∈ k, r ∈ l
  | [], _ => ⟨_, .nil, by rintro _ ⟨⟩ _ ⟨⟩⟩
  | r :: l, h => by
    obtain ⟨res, h1⟩ := h r (.head _)
    cases res with
    | error e => exact ⟨_, .err (.head _) h1, nofun⟩
    | ok v =>
      obtain ⟨res, h2, h3⟩ := keep_run (l := l) fun b hb => h b (.tail _ hb)
      cases res with
      | error e =>
        cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2, nofun⟩
      | ok k =>
        by_cases hv : v = some (.bool true)
        · refine ⟨_, .yes (hv ▸ h1) h2, ?_⟩
          rintro _ ⟨⟩ a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact .head _
          · exact .tail _ (h3 k rfl a ha)
        · refine ⟨_, .no h1 hv h2, ?_⟩
          rintro _ ⟨⟩ a ha; exact .tail _ (h3 k rfl a ha)

theorem computed_run {cs : List (Col × Expr)} : ∀ {l : List Asn}, (∀ r ∈ l, ∀ a ∈ cs.map (·.2), ∃ res, Expr.Ev M x o r a res) →
    ∃ res, Computed.Ev M x o cs l res ∧ ∀ k, res = .ok k → ∀ r' ∈ k, ∃ r ∈ l, ∃ vs : List Value, vs.length = cs.length ∧ r' = r.with (.of (cs.map (·.1.id)) vs)
  | [], _ => ⟨_, .nil, by rintro _ ⟨⟩ _ ⟨⟩⟩
  | r :: l, h => by
    obtain ⟨res, h1, h1'⟩ := exprs_run (h r (.head _))
    cases res with
    | error e => exact ⟨_, .err (.head _) h1, nofun⟩
    | ok vs =>
      obtain ⟨res, h2, h3⟩ := computed_run (l := l) fun b hb => h b (.tail _ hb)
      cases res with
      | error e => cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2, nofun⟩
      | ok k =>
        refine ⟨_, .cons h1 h2, ?_⟩
        rintro _ ⟨⟩ a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨r, .head _, vs, by simpa using h1' vs rfl, rfl⟩
        · obtain ⟨b, hb, h4⟩ := h3 k rfl a ha; exact ⟨b, .tail _ hb, h4⟩

theorem argRows_run {as : List Expr} : ∀ {l : List Asn}, (∀ r ∈ l, ∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) →
    ∃ res, ArgRows.Ev M x o as l res ∧ ∀ vs, res = .ok vs → vs.length = l.length ∧ ∀ v ∈ vs, v.length = as.length
  | [], _ => ⟨_, .nil, by rintro _ ⟨⟩; simp⟩
  | r :: l, h => by
    obtain ⟨res, h1, h1'⟩ := exprs_run (h r (.head _))
    cases res with
    | error e => exact ⟨_, .err (.head _) h1, nofun⟩
    | ok v =>
      obtain ⟨res, h2, h3⟩ := argRows_run (l := l) fun b hb => h b (.tail _ hb)
      cases res with
      | error e => cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2, nofun⟩
      | ok vs =>
        refine ⟨_, .cons h1 h2, ?_⟩
        rintro _ ⟨⟩
        obtain ⟨h4, h5⟩ := h3 vs rfl
        refine ⟨by simp [h4], fun w hw => ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact h1' _ rfl
        · exact h5 w hw

/-! ## Scans -/

/-- 意味: 走査に、結果かエラーがあり、結果のどの行にも、走査が渡す列の値がすべてあること。 -/
def SRun (M : Meaning) (x : Ctx) (o : Asn) (s : Scan) : Prop :=
  ∃ res, Scan.Ev M x o s res ∧ ∀ l, res = .ok l → ∀ r ∈ l, Filled (slots s.head.cols) r

/-- The rows of an operator, passed on. -/
theorem deliver {h : Head} {k : List Asn} (hk : ∀ r ∈ k, ∀ c ∈ h.cols, ∃ v, r c.id = some v) :
    ∃ l', Delivered h k l' ∧ ∀ r ∈ l', Filled (slots h.cols) r := by
  refine ⟨k.map (Asn.only h.ids), ?_, fun r hr => ?_⟩
  · unfold Delivered; split
    · rfl
    · exact .refl _
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    refine filled_slots.2 fun c hc => ?_
    rw [Asn.only, ite_eq_left (show c.id ∈ h.ids from List.mem_map.2 ⟨c, hc, rfl⟩)]
    exact hk a ha c hc

/-- An operator over an input that has an outcome. -/
theorem SRun.over {s i : Scan} (hi : i ∈ s.inputs) (h : SRun M x o i)
    (hs : ∀ l, Scan.Ev M x o i (.ok l) → (∀ r ∈ l, Filled (slots i.head.cols) r) → SRun M x o s) : SRun M x o s := by
  obtain ⟨res, h1, h2⟩ := h
  cases res with
  | error e => exact ⟨_, .input hi h1, nofun⟩
  | ok l => exact hs l h1 (h2 l rfl)

theorem SRun.err {s : Scan} {e : Err} (h : Scan.Ev M x o s (.error e)) : SRun M x o s := ⟨_, h, nofun⟩

/-- A result whose rows are passed on. -/
theorem SRun.of {s : Scan} {k : List Asn} (h : ∀ l', Delivered s.head k l' → Scan.Ev M x o s (.ok l'))
    (hk : ∀ r ∈ k, ∀ c ∈ s.head.cols, ∃ v, r c.id = some v) : SRun M x o s := by
  obtain ⟨l', h1, h2⟩ := deliver hk
  exact ⟨_, h l' h1, by rintro _ ⟨⟩; exact h2⟩

end

/-! ## Order and partitions -/

/-- The values a row is ordered by. -/
def itemVals (o : Asn) (is : List OrderItem) (r : Asn) : List Value := is.map fun i => (Before.get o i r).getD none

theorem before_vals {o : Asn} {a b : Asn} : ∀ {is : List OrderItem} {ds : List Core.Dir}, Each (fun i d => dirOf i = .ok d) is ds →
    (∀ i ∈ is, ∃ v, Before.get o i a = some v) → (∀ i ∈ is, ∃ v, Before.get o i b = some v) →
    (Before o is b a ↔ Core.keysLe ds (itemVals o is a) (itemVals o is b) = false)
  | [], [], _, _, _ => by simp [Before, Core.keysLe]
  | i :: is, d :: ds, h, ha, hb => by
    obtain ⟨va, h1⟩ := ha i (.head _)
    obtain ⟨vb, h2⟩ := hb i (.head _)
    have h3 := before_vals h.2 (fun j hj => ha j (.tail _ hj)) (fun j hj => hb j (.tail _ hj))
    simp only [Before, h1, h2, Option.some.injEq, exists_and_left, exists_eq_left', dirOf_ok h.1, h3, itemVals, List.map_cons, Core.keysLe, Option.getD_some]
    cases Core.keyLe d va vb <;> cases Core.keyLe d vb va <;> simp

theorem item_vals {O : Outer} {o r : Asn} {cur : Slots} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (h : orderExprs O cur is = .ok os)
    (hO : FilledOuter O o) (hr : Filled cur r) : ∀ i ∈ is, ∃ v, Before.get o i r = some v := fun i hi => by
  obtain ⟨_, hO⟩ := hO
  obtain ⟨_, hr⟩ := hr.reads
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hi
  obtain ⟨e, _, h1, _⟩ := Each.get (orderExprs_ok h) hj
  exact ⟨_, col_val (w := ⟨⟨.ofDay 0 (by decide), .plain⟩, fun _ _ _ => .error .external⟩) h1 hO hr⟩

/-- Every list of rows can be put into the order of the items. -/
theorem arranged_run {O : Outer} {o : Asn} {cur : Slots} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (h : orderExprs O cur is = .ok os)
    (hO : FilledOuter O o) {l : List Asn} (hl : ∀ r ∈ l, Filled cur r) : ∃ k, Arranged o is l k := by
  let le (a b : Asn) : Bool := Core.keysLe (os.map (·.2)) (itemVals o is a) (itemVals o is b)
  have hd : Each (fun i d => dirOf i = .ok d) is (os.map (·.2)) := Each.map_right.1 (Each.mono (fun _ _ h => h.2) (orderExprs_ok h))
  have hn : ∀ r, (itemVals o is r).length = (os.map (·.2)).length := fun r => by simp [itemVals, Each.length hd]
  refine ⟨Core.sortBy le l, Core.sortBy_perm le l, ?_⟩
  have hs := Core.sortBy_sorted (le := le) (fun _ => True) (fun a b => Core.keysLe_total _ _ _)
    (fun a b c _ _ _ => Core.keysLe_trans (hn a) (hn b) (hn c)) (l := l) fun _ _ => trivial
  refine hs.imp_of_mem fun {a b} ha hb hab hc => ?_
  have hm := fun {r} (hr : r ∈ Core.sortBy le l) => item_vals h hO (hl r ((Core.sortBy_perm le l).mem_iff.1 hr))
  rw [before_vals hd (hm ha) (hm hb)] at hc
  exact absurd hab (by simp [le, hc])

theorem Arranged.self {o : Asn} {is : List OrderItem} {l k : List Asn} (h : Arranged o is l k) : Arranged o is k k := ⟨.refl _, h.2⟩

theorem partitioned_run {O : Outer} {o : Asn} {cur : Slots} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (h : orderExprs O cur is = .ok os)
    (hO : FilledOuter O o) (p : List (Col × Bool)) {l : List Asn} (hl : ∀ r ∈ l, Filled cur r) : ∃ parts, Partitioned o p is l parts := by
  let key (r : Asn) := p.map fun c => if c.2 then o c.1.id else r c.1.id
  suffices H : ∀ gs : List (List (Option Value) × List Asn), (∀ g ∈ gs, g.2 ≠ [] ∧ (∀ a ∈ g.2, key a = g.1) ∧ ∀ r ∈ g.2, Filled cur r) → (gs.map (·.1)).Nodup →
      ∃ parts, Each (fun (g : List (Option Value) × List Asn) q => q.Perm g.2 ∧ Arranged o is q q) gs parts ∧ parts.flatten.Perm (gs.flatMap (·.2)) ∧
        parts.Pairwise fun p q => ∀ a ∈ p, ∀ b ∈ q, key a ≠ key b by
    have hm : ∀ g ∈ Core.Den.groups key l, g.2 ≠ [] ∧ (∀ a ∈ g.2, key a = g.1) ∧ ∀ r ∈ g.2, Filled cur r := fun g hg => by
      obtain ⟨⟨r, hr, h1⟩, h2⟩ := Core.Den.mem_groups hg
      have h3 : ∀ a, a ∈ g.2 ↔ a ∈ l ∧ key a = g.1 := fun a => by rw [h2]; simp [Core.Den.groupOf]
      exact ⟨List.ne_nil_of_mem ((h3 r).2 ⟨hr, h1⟩), fun a ha => ((h3 a).1 ha).2, fun a ha => hl a ((h3 a).1 ha).1⟩
    obtain ⟨parts, h1, h2, h3⟩ := H (Core.Den.groups key l) hm (by simp [Core.Den.groups, Function.comp_def, Core.Den.keysOf_nodup])
    refine ⟨parts, h2.trans Core.Den.groups_perm, fun q hq => ?_, h3⟩
    obtain ⟨g, hg, h4, h5⟩ := Each.of_mem h1 q hq
    obtain ⟨h6, h7, _⟩ := hm g hg
    exact ⟨fun e => h6 (by subst e; simpa using h4), fun a ha b hb => (h7 a (h4.mem_iff.1 ha)).trans (h7 b (h4.mem_iff.1 hb)).symm, h5⟩
  intro gs
  induction gs with
  | nil => exact fun _ _ => ⟨[], trivial, .refl _, .nil⟩
  | cons g gs ih =>
    intro hg hn
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨parts, h1, h2, h3⟩ := ih (fun g hm => hg g (.tail _ hm)) hn.2
    obtain ⟨q, hq⟩ := arranged_run h hO (hg g (.head _)).2.2
    refine ⟨q :: parts, ⟨⟨hq.1, hq.self⟩, h1⟩, by simpa using hq.1.append h2, List.pairwise_cons.2 ⟨fun q' hq' a ha b hb e => ?_, h3⟩⟩
    obtain ⟨g', hg', h4, _⟩ := Each.of_mem h1 q' hq'
    rw [(hg g (.head _)).2.1 a (hq.1.mem_iff.1 ha), (hg g' (.tail _ hg')).2.1 b (h4.mem_iff.1 hb)] at e
    exact hn.1 (e ▸ List.mem_map.2 ⟨g', hg', rfl⟩)

/-! ## Functions -/

theorem out_run {d : EDen} (h : d.Good) : ∃ res, d.Out res := by
  cases he : d.errs with
  | nil => exact ⟨_, .inr ⟨h he, rfl⟩⟩
  | cons e _ => exact ⟨_, .inl ⟨e, by simp [he], rfl⟩⟩

theorem agg_good (w : World) (s : Site) (sh : Core.Shuffle Row) (rows : List Row) (f : Core.AggFn) : (f.run w s sh rows).Good := by
  cases f <;> simp only [Core.AggFn.run]
  case countStar | count | countDistinct => exact Core.sizeDen_good _ _
  case sum => exact Core.sumDen_good _
  case ext => exact Core.oneValue_good _
  case arrayAgg | arrayAggBy => (repeat' split) <;> simp [EDen.Good, EDen.pure]
  all_goals simp [EDen.Good, EDen.pure]

theorem win_good (w : World) (s : Site) (sh : Core.Shuffle Row) (rows : List Row) (i : Nat) (f : Core.WinFn) : (f.run w s sh rows i).Good := by
  cases f <;> simp only [Core.WinFn.run]
  case rowNumber => exact Core.sizeDen_good _ _
  case sumRows => exact Core.sumDen_good _
  case whole => exact agg_good _ _ _ _ _
  case ext => (repeat' split) <;> simp [EDen.Good, EDen.pure]
  all_goals simp [EDen.Good, EDen.pure]

section
variable {D : Decls} {w : World} {node : String} {x : Ctx} {o : Asn}

def noShuffle : Core.Shuffle Row := ⟨id, fun _ => .refl _⟩

theorem meaning_agg {f : Fn} {b : Bool} {es : List Core.Expr} {g : Core.AggCall} (h : aggCall D f b es = .ok g) (t : Ty) (rows : List Row) :
    ∃ res, (meaning D w node).agg f t rows res := by
  simp only [meaning]
  cases he : D.extern? f.name f.sig.context with
  | some c => obtain ⟨res, h1⟩ := out_run (agg_good w ⟨node, []⟩ noShuffle rows (.ext c.callee [])); exact ⟨res, _, _, rfl, h1⟩
  | none =>
    cases ho : aggOf f.name with
    | none => simp only [aggCall, he, ho] at h; (repeat' split at h) <;> simp_all
    | some op =>
      have : (op.den w ⟨node, []⟩ noShuffle rows).Good := by
        cases op <;> first | exact agg_good _ _ _ _ _ | exact Core.sizeDen_good _ _
      obtain ⟨res, h1⟩ := out_run this
      exact ⟨res, _, _, rfl, op, rfl, h1⟩

theorem readBy_run {n : String} (hn : defaultNulls n = true) (d : Bool) (rows : List Row) : ∃ used, ReadBy d n rows used := by
  have : n ≠ "IGNORE_NULLS" := by rintro rfl; revert hn; decide
  cases d with
  | false => exact ⟨rows, rows, by simp, by simp [this]⟩
  | true => exact ⟨rows.eraseDups, rows.eraseDups, by simp only [↓reduceIte]; exact ⟨Core.nodup_eraseDups _ _ (Nat.le_refl _), fun r => List.mem_eraseDups⟩, by simp [this]⟩

theorem agg_run {M : Meaning} {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {rows : List Asn} (hn : defaultNulls n = true)
    (hM : ∀ rows, ∃ res, M.agg f t rows res) (ha : ∀ r ∈ rows, ∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) :
    ∃ res, Agg.Ev M x o (.mk f t as d n [] none) rows res := by
  obtain ⟨res, h1, _⟩ := argRows_run ha
  cases res with
  | error e => exact ⟨_, .err h1⟩
  | ok vs =>
    obtain ⟨used, h2⟩ := readBy_run hn d vs
    obtain ⟨res, h3⟩ := hM used
    exact ⟨res, .mk (rows' := rows) ⟨.refl _, List.pairwise_of_forall fun _ _ h => h⟩ h1 h2 h3⟩

theorem aggs_run {M : Meaning} : ∀ {as : List (Col × Agg)} {rows : List Asn}, (∀ a ∈ as, ∃ res, Agg.Ev M x o a.2 rows res) →
    ∃ res, Aggs.Ev M x o as rows res ∧ ∀ vs, res = .ok vs → vs.length = as.length
  | [], _, _ => ⟨_, .nil, by rintro _ ⟨⟩; rfl⟩
  | (c, a) :: as, rows, h => by
    obtain ⟨res, h1⟩ := h (c, a) (.head _)
    cases res with
    | error e => exact ⟨_, .err (.head _) h1, nofun⟩
    | ok v =>
      obtain ⟨res, h2, h3⟩ := aggs_run (as := as) fun b hb => h b (.tail _ hb)
      cases res with
      | ok vs => exact ⟨_, .cons h1 h2, by rintro _ ⟨⟩; simp [h3 vs rfl]⟩
      | error e => cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2, nofun⟩

theorem groups_run {M : Meaning} {cs : List ColId} {as : List (Col × Agg)} {keyed : List (Asn × List Value)}
    (h : ∀ rows : List Asn, (∀ r ∈ rows, r ∈ keyed.map (·.1)) → ∀ a ∈ as, ∃ res, Agg.Ev M x o a.2 rows res) :
    ∀ ks : List (List Value), ∃ res, Groups.Ev M x o cs as keyed ks res ∧
      ∀ g, res = .ok g → ∀ r ∈ g, ∃ k ∈ ks, ∃ vs : List Value, vs.length = as.length ∧ r = (Asn.of cs k).with (.of (as.map (·.1.id)) vs)
  | [] => ⟨_, .nil, by rintro _ ⟨⟩ _ ⟨⟩⟩
  | k :: ks => by
    obtain ⟨res, h1, h1'⟩ := aggs_run (h ((keyed.filter fun r => r.2 = k).map (·.1)) fun r hr => by
      obtain ⟨a, ha, e⟩ := List.mem_map.1 hr; exact List.mem_map.2 ⟨a, (List.mem_filter.1 ha).1, e⟩)
    cases res with
    | error e => exact ⟨_, .err (.head _) h1, nofun⟩
    | ok vs =>
      obtain ⟨res, h2, h3⟩ := groups_run h ks
      cases res with
      | error e => cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2, nofun⟩
      | ok g =>
        refine ⟨_, .cons h1 h2, ?_⟩
        rintro _ ⟨⟩ r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨k, .head _, vs, h1' vs rfl, rfl⟩
        · obtain ⟨k', hk, h4⟩ := h3 g rfl r hr; exact ⟨k', .tail _ hk, h4⟩

/-! ## Window functions -/

theorem meaning_win {f : Fn} {b : Bool} {es : List Core.Expr} {g} (h : winCall D f b none es = .ok g) (t : Ty) (rows : List Row) :
    ∃ res, (meaning D w node).win f t rows res := by
  have key : ∀ fn : Core.WinFn, ∃ res : Except Err (List Value), (∃ i < rows.length, ∃ e ∈ (fn.run w ⟨node, []⟩ noShuffle rows i).errs, res = .error e) ∨
      ((∀ i < rows.length, (fn.run w ⟨node, []⟩ noShuffle rows i).ok = true) ∧ res = .ok ((List.range rows.length).map fun i => (fn.run w ⟨node, []⟩ noShuffle rows i).val)) := fun fn => by
    by_cases he : ∃ i < rows.length, ∃ e, e ∈ (fn.run w ⟨node, []⟩ noShuffle rows i).errs
    · obtain ⟨i, hi, e, he⟩ := he; exact ⟨_, .inl ⟨i, hi, e, he, rfl⟩⟩
    · refine ⟨_, .inr ⟨fun i hi => win_good _ _ _ _ _ _ (List.eq_nil_iff_forall_not_mem.2 fun e h => he ⟨i, hi, e, h⟩), rfl⟩⟩
  simp only [meaning]
  cases he : D.extern? f.name f.sig.context with
  | some c => obtain ⟨res, h1⟩ := key (.ext c.callee []); exact ⟨res, _, _, _, rfl, rfl, h1⟩
  | none =>
    cases ho : winOf f.name with
    | none => simp only [winCall, he, ho] at h; split at h <;> cases h
    | some op => obtain ⟨res, h1⟩ := key _; exact ⟨res, _, _, _, rfl, ⟨op, rfl, rfl⟩, h1⟩

/-- One outcome for each place, or an error at one of them. -/
theorem places_run {P : Nat → Res → Prop} {n : Nat} (h : ∀ i < n, ∃ res, P i res) :
    (∃ i < n, ∃ e, P i (.error e)) ∨ ∃ out : List Value, out.length = n ∧ ∀ i v, out[i]? = some v → P i (.ok v) := by
  induction n with
  | zero => exact .inr ⟨[], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨res, h1⟩ := h n (Nat.lt_succ_self n)
    cases res with
    | error e => exact .inl ⟨n, Nat.lt_succ_self n, e, h1⟩
    | ok v =>
      rcases ih fun i hi => h i (Nat.lt_succ_of_lt hi) with ⟨i, hi, h2⟩ | ⟨out, h2, h3⟩
      · exact .inl ⟨i, Nat.lt_succ_of_lt hi, h2⟩
      · refine .inr ⟨out ++ [v], by simp [h2], fun i u hu => ?_⟩
        by_cases hi : i < out.length
        · rw [List.getElem?_append_left hi] at hu; exact h3 i u hu
        · rw [List.getElem?_append_right (by omega)] at hu
          have : i - out.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hu).1; simpa using this
          rw [this] at hu; cases hu
          obtain rfl : i = n := by omega
          exact h1

theorem win_run {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {fr : Option (String × Bound × Bound)} {es : List Core.Expr} {g} {is : List OrderItem}
    (hc : winCall D f d fr es = .ok g) (hn : defaultNulls n = true) {part : List Asn} (hp : part ≠ [])
    (ha : ∀ r ∈ part, ∀ a ∈ as, ∃ res, Expr.Ev (meaning D w node) x o r a res) : ∃ res, Win.Ev (meaning D w node) x o is (.mk f t as d n fr) part res := by
  obtain ⟨res, h1, _⟩ := argRows_run ha
  cases res with
  | error e => exact ⟨_, .err h1⟩
  | ok vs =>
    have hp : 0 < part.length := List.length_pos_iff.2 hp
    match fr, hc with
    | none, hc =>
      obtain rfl : d = false := by cases d <;> simp [winCall] at hc ⊢
      obtain ⟨res, h2⟩ := meaning_win hc t vs
      exact ⟨res, .whole h1 h2⟩
    | some (u, .mk s none, .mk e none), hc =>
      simp only [winCall] at hc
      split at hc
      · rename_i hs
        obtain ⟨rfl, rfl⟩ := hs
        simp only [bind_ok] at hc
        obtain ⟨a, h2, _⟩ := hc
        have hfr : ∀ i j, j ∈ List.range part.length ↔ frameRows (Peers o is part) u ("UNBOUNDED_PRECEDING", none) ("UNBOUNDED_FOLLOWING", none) part.length i j :=
          fun i j => by simp [frameRows, frameRows.low, frameRows.high]
        obtain ⟨used, h3⟩ := readBy_run hn d ((List.range part.length).filterMap (vs[·]?))
        obtain ⟨res, h4⟩ := meaning_agg (w := w) (node := node) h2 t used
        cases res with
        | error e => exact ⟨_, .frameErr h1 rfl rfl hp List.pairwise_lt_range (hfr 0) h3 h4⟩
        | ok v =>
          refine ⟨_, .frame (out := List.replicate part.length v) h1 rfl rfl (by simp) (fun _ a ha b hb => ?_) fun i u hu => ?_⟩
          · rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]
          · rw [List.eq_of_mem_replicate (List.mem_of_getElem? hu)]
            exact ⟨_, used, List.pairwise_lt_range, hfr i, h3, h4⟩
      · split at hc
        · rename_i hs
          obtain ⟨rfl, rfl, rfl, h2, h3, h4, h5⟩ := hs
          have hM : ∀ rows, ∃ res, (meaning D w node).agg f t rows res := meaning_agg (b := false) (es := [.col 0]) (g := ⟨.sum, [.col 0]⟩) (by
            have := Option.isNone_iff_eq_none.1 h5
            simp [aggCall, this, h2, by simpa using h4]) t
          have hfr : ∀ i, i < part.length → ∀ j, j ∈ List.range (i + 1) ↔ frameRows (Peers o is part) "ROWS" ("UNBOUNDED_PRECEDING", none) ("CURRENT_ROW", none) part.length i j :=
            fun i hi j => by simp [frameRows, frameRows.low, frameRows.high]; omega
          rcases places_run (n := part.length) (P := fun i res => ∃ used, ReadBy d n ((List.range (i + 1)).filterMap (vs[·]?)) used ∧ (meaning D w node).agg f t used res)
            (fun i _ => by
              obtain ⟨used, h6⟩ := readBy_run hn d ((List.range (i + 1)).filterMap (vs[·]?))
              obtain ⟨res, h7⟩ := hM used
              exact ⟨res, used, h6, h7⟩) with ⟨i, hi, e, used, h6, h7⟩ | ⟨out, h6, h7⟩
          · exact ⟨_, .frameErr h1 rfl rfl hi List.pairwise_lt_range (hfr i hi) h6 h7⟩
          · refine ⟨_, .frame h1 rfl rfl h6 (fun h => by simp [WholeFrame] at h) fun i v hv => ?_⟩
            obtain ⟨used, h8, h9⟩ := h7 i v hv
            exact ⟨_, used, List.pairwise_lt_range, hfr i (h6 ▸ (List.getElem?_eq_some_iff.1 hv).1), h8, h9⟩
        · simp at hc
    | some (_, .mk _ (some _), _), hc | some (_, .mk _ none, .mk _ (some _)), hc => simp [winCall] at hc

theorem parts_run {M : Meaning} {is : List OrderItem} {c : Col} {f : Win} : ∀ {parts : List (List Asn)}, (∀ p ∈ parts, ∃ res, Win.Ev M x o is f p res) →
    ∃ res, Parts.Ev M x o is (c, f) parts res ∧ ∀ l, res = .ok l → ∀ r ∈ l, ∃ p ∈ parts, ∃ a ∈ p, ∃ v, r = a.with (.of [c.id] [v])
  | [], _ => ⟨_, .nil, by rintro _ ⟨⟩ _ ⟨⟩⟩
  | p :: ps, h => by
    obtain ⟨res, h1⟩ := h p (.head _)
    cases res with
    | error e => exact ⟨_, .err (.head _) h1, nofun⟩
    | ok vs =>
      obtain ⟨res, h2, h3⟩ := parts_run (parts := ps) fun q hq => h q (.tail _ hq)
      cases res with
      | error e => cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2, nofun⟩
      | ok l =>
        refine ⟨_, .cons h1 h2, ?_⟩
        rintro _ ⟨⟩ r hr
        rcases List.mem_append.1 hr with hr | hr
        · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
          rw [List.getElem?_zipWith] at hi
          split at hi
          · cases hi; exact ⟨p, .head _, _, List.mem_of_getElem? (by assumption), _, rfl⟩
          · cases hi
        · obtain ⟨q, hq, h4⟩ := h3 l rfl r hr; exact ⟨q, .tail _ hq, h4⟩

theorem wins_run {O : Outer} (hO : FilledOuter O o) : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)} {cur cur' : Slots} {q q' : Rel} {l : List Asn},
    winsConv D O ws ass cur q = .ok (cur', q') → (∀ r ∈ l, Filled cur r) →
    (∀ f ∈ ws, ∀ a ∈ f.args, ∀ r, Filled cur r → ∃ res, Expr.Ev (meaning D w node) x o r a res) →
    ∃ res, Wins.Ev (meaning D w node) x o ws l res ∧ ∀ k, res = .ok k → ∀ r ∈ k, Filled cur' r
  | [], [], _, _, _, _, _, h, hl, _ => by
    simp only [winsConv, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨_, .nil, by rintro _ ⟨⟩; exact hl⟩
  | [], _ :: _, _, _, _, _, _, h, _, _ => by simp [winsConv, bad] at h
  | (_, _, _, .mk ..) :: _, [], _, _, _, _, _, h, _, _ => by simp [winsConv, bad] at h
  | (p, is, c, .mk f t as d n fr) :: ws, es :: ass, cur, _, _, _, l, h, hl, ha => by
    simp only [winsConv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨_, _, os, h2, h3, ⟨fn, args⟩, h4, _, h⟩ := h
    obtain ⟨parts, hp⟩ := partitioned_run h2 hO p hl
    have hm : ∀ q ∈ parts, ∀ r ∈ q, r ∈ l := fun q hq r hr => hp.1.mem_iff.1 (List.mem_flatten.2 ⟨q, hq, hr⟩)
    obtain ⟨res, h5, h6⟩ := parts_run (M := meaning D w node) (x := x) (o := o) (is := is) (c := c) (f := .mk f t as d n fr) (parts := parts) fun q hq =>
      win_run h4 (by simpa using h3) (hp.2.1 q hq).1 fun r hr a hm' => ha _ (.head _) a hm' r (hl r (hm q hq r hr))
    cases res with
    | error e => exact ⟨_, .err hp h5, nofun⟩
    | ok l' =>
      obtain ⟨res, h7, h8⟩ := wins_run hO (l := l') h (fun r hr => by
        obtain ⟨q, hq, a, ha', v, rfl⟩ := h6 l' rfl r hr
        intro c' hc'
        rcases List.mem_append.1 hc' with hc' | hc'
        · exact with_left (hl a (hm q hq a ha') c' hc')
        · obtain rfl : c' = c := by simpa using hc'
          exact with_right ⟨v, by simp [Asn.of]⟩) fun f hf a ha' r hr => ha f (.tail _ hf) a ha' r fun c hc => hr c (List.mem_append_left _ hc)
      exact ⟨_, .cons hp h5 h7, h8⟩

/-! ## Joins and arrays -/

theorem onEach_run {M : Meaning} {on : Option Expr} {a : Asn} : ∀ {rs : List Asn}, (∀ p, on = some p → ∀ b ∈ rs, ∃ res, Expr.Ev M x o (a.with b) p res) →
    ∃ res, OnEach.Ev M x o on a rs res := by
  intro rs h
  cases on with
  | none => exact ⟨_, .cross⟩
  | some p =>
    induction rs with
    | nil => exact ⟨_, .nil⟩
    | cons b rs ih =>
      obtain ⟨res, h1⟩ := h p rfl b (.head _)
      cases res with
      | error e => exact ⟨_, .err (.head _) h1⟩
      | ok v =>
        obtain ⟨res, h2⟩ := ih fun p hp b hb => h p hp b (.tail _ hb)
        cases res with
        | ok bs => exact ⟨_, .cons h1 h2⟩
        | error e => cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2⟩

theorem pairs_run {M : Meaning} {on : Option Expr} {k : Bool} {n : Asn} {rs : List Asn} : ∀ {ls : List Asn},
    (∀ p, on = some p → ∀ a ∈ ls, ∀ b ∈ rs, ∃ res, Expr.Ev M x o (a.with b) p res) →
    ∃ res, Pairs.Ev M x o on k n ls rs res ∧ ∀ l hits, res = .ok (l, hits) → ∀ r ∈ l, ∃ a ∈ ls, (∃ b ∈ rs, r = a.with b) ∨ r = a.with n
  | [], _ => ⟨_, .nil, by rintro _ _ ⟨⟩ _ ⟨⟩⟩
  | a :: ls, h => by
    obtain ⟨res, h1⟩ := onEach_run (rs := rs) fun p hp b hb => h p hp a (.head _) b hb
    cases res with
    | error e => exact ⟨_, .err (.head _) h1, nofun⟩
    | ok bs =>
      obtain ⟨res, h2, h3⟩ := pairs_run (ls := ls) fun p hp a ha b hb => h p hp a (.tail _ ha) b hb
      cases res with
      | error e => cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2, nofun⟩
      | ok lh =>
        refine ⟨_, .cons h1 h2, ?_⟩
        rintro _ _ ⟨⟩ r hr
        rcases List.mem_append.1 hr with hr | hr
        · refine ⟨a, .head _, ?_⟩
          split at hr
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
            exact .inl ⟨b.1, (List.of_mem_zip ((List.mem_filter.1 hb).1)).1, rfl⟩
          · split at hr
            · exact .inr (by simpa using hr)
            · cases hr
        · obtain ⟨a', ha, h4⟩ := h3 lh.1 lh.2 rfl r hr; exact ⟨a', .tail _ ha, h4⟩

theorem keepOpt_run {M : Meaning} {on : Option Expr} {l : List Asn} (h : ∀ p, on = some p → ∀ r ∈ l, ∃ res, Expr.Ev M x o r p res) :
    ∃ res, Keep.Ev M x o on l res ∧ ∀ k, res = .ok k → ∀ r ∈ k, r ∈ l := by
  cases on with
  | none => exact ⟨_, .all, by rintro _ ⟨⟩ _ h; exact h⟩
  | some p => exact keep_run (h p rfl)

theorem unnest_run {M : Meaning} {a : Expr} {cs : List ColId} {on : Option Expr} {out : Bool} : ∀ {l : List Asn}, (∀ r ∈ l, ∃ res, Expr.Ev M x o r a res) →
    (∀ p, on = some p → ∀ r ∈ l, ∀ v i, ∃ res, Expr.Ev M x o (r.with (.of cs [v, i])) p res) →
    ∃ res, Unnest.Ev M x o a cs on out l res ∧ ∀ k, res = .ok k → ∀ r' ∈ k, ∃ r ∈ l, ∃ v i, r' = r.with (.of cs [v, i])
  | [], _, _ => ⟨_, .nil, by rintro _ ⟨⟩ _ ⟨⟩⟩
  | r :: l, ha, hp => by
    obtain ⟨res, h1⟩ := ha r (.head _)
    cases res with
    | error e => exact ⟨_, .err (.head _) h1, nofun⟩
    | ok v =>
      obtain ⟨res, h2, h2'⟩ := keepOpt_run (M := M) (x := x) (o := o) (on := on) (l := (elements v).zipIdx.map fun e => r.with (.of cs [e.1, Value.int e.2])) fun p e r' hr' => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr'; exact hp p e r (.head _) _ _
      cases res with
      | error e => exact ⟨_, .onErr (.head _) h1 h2, nofun⟩
      | ok kept =>
        obtain ⟨res, h3, h4⟩ := unnest_run (l := l) (fun r hr => ha r (.tail _ hr)) fun p e r hr => hp p e r (.tail _ hr)
        cases res with
        | error e =>
          cases h3 with
          | err hm h3 => exact ⟨_, .err (.tail _ hm) h3, nofun⟩
          | onErr hm h3 h5 => exact ⟨_, .onErr (.tail _ hm) h3 h5, nofun⟩
        | ok k =>
          refine ⟨_, .cons h1 h2 h3, ?_⟩
          rintro _ ⟨⟩ r' hr'
          rcases List.mem_append.1 hr' with hr' | hr'
          · refine ⟨r, .head _, ?_⟩
            split at hr'
            · exact ⟨_, _, by simpa using hr'⟩
            · obtain ⟨_, _, rfl⟩ := List.mem_map.1 (h2' kept rfl r' hr'); exact ⟨_, _, rfl⟩
          · obtain ⟨r, hr, h5⟩ := h4 k rfl r' hr'; exact ⟨r, .tail _ hr, h5⟩

end

end Flowtract.GoogleSql.Tree
