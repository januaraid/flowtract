import Flowtract.GoogleSql.Tree.Mean

/-!
# Flowtract.GoogleSql.Tree.Sim — a row of the tree and a row of the plan

Lemmas for `Tree.Preserve`. A row of the tree assigns values to column ids, a row of the plan is a
list. `Reads` relates them. Subqueries and external calls of an expression are computed below it
and append columns (`Hoists`). `ESim` and `LSim` say that a converted expression has the value the
tree permits, whatever the tree has chosen, wherever the expression meets no error.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Shuffle EDen)

/-! ## Successful conversions -/

@[simp] theorem refuse_ok {β : Type} {r : ReadRefusal} {b : β} : (refuse r : V β) = .ok b ↔ False := by simp [refuse]
@[simp] theorem bad_ok {β : Type} {a c : String} {b : β} : (bad a c : V β) = .ok b ↔ False := by simp [bad]
@[simp] theorem pure_ok {α : Type} {a b : α} : (pure a : V α) = .ok b ↔ a = b := by simp [pure, Except.pure]
theorem orRefuse_ok {β : Type} {r : ReadRefusal} {x : Option β} {b : β} : orRefuse r x = .ok b ↔ x = some b := by
  cases x <;> simp [orRefuse]
/-- A test that refuses. -/
theorem guard_ok {c : Prop} [Decidable c] {x : V PUnit} {β : Type} {f : PUnit → V β} {b : β} (hx : ∀ u, x ≠ .ok u) :
    ((if c then x else pure PUnit.unit) >>= f) = .ok b ↔ ¬ c ∧ f PUnit.unit = .ok b := by
  split
  · rename_i h; rw [bind_ok]; exact ⟨fun ⟨a, h1, _⟩ => absurd h1 (hx a), fun h' => absurd h h'.1⟩
  · rename_i h; rw [bind_ok]; simp only [h, not_false_eq_true, true_and, pure_ok]; first | done | exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

theorem mapM_ok {α β : Type} {f : α → V β} : ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → Each (fun a b => f a = .ok b) l l'
  | [], _, h => by simp at h; subst h; trivial
  | a :: l, l', h => by
    rw [List.mapM_cons, bind_ok] at h
    obtain ⟨b, h1, h⟩ := h
    rw [bind_ok] at h
    obtain ⟨bs, h2, h⟩ := h
    rw [pure_ok] at h; subst h
    exact ⟨h1, mapM_ok h2⟩

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' ↔ Each (fun a b => f a = some b) l l'
  | [], [] => by simp [Each]
  | [], _ :: _ => by simp [Each]
  | a :: l, [] => by simp [Each, List.mapM_cons, Option.bind_eq_some_iff]
  | a :: l, b :: l' => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq,
      Each, ← mapM_some (l := l) (l' := l')]
    exact ⟨fun ⟨_, h1, _, h2, e1, e2⟩ => ⟨e1 ▸ h1, e2 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨b, h1, l', h2, rfl, rfl⟩⟩

/-! ## Rows -/

/-- 意味: 計画の行 `ρ` が、列の並び `cur` の下で、木の行 `r` と同じ値を持つこと。 -/
def Reads (cur : Slots) (r : Asn) (ρ : Row) : Prop :=
  ρ.length = cur.length ∧ ∀ (i : Nat) (c : Col), cur[i]? = some (some c) → r c.id = ρ[i]?

/-- 意味: 外側の問い合わせの列が、木の外側の行 `o` と計画の外側の行 `ρ` で同じ値を持つこと。 -/
def Sees (O : Outer) (o : Asn) (ρ : Row) : Prop := ∀ c i, (c, i) ∈ O.cols → ∃ v, o c.id = some v ∧ ρ[i]? = some v

theorem Sees.empty (o : Asn) (ρ : Row) : Sees {} o ρ := fun _ _ h => by simp at h

theorem Reads.append {cur : Slots} {r : Asn} {ρ ext : Row} (h : Reads cur r ρ) (more : List (Option Col))
    (hl : ext.length = more.length) (hm : ∀ (i : Nat) (c : Col), more[i]? = some (some c) → r c.id = ext[i]?) :
    Reads (cur ++ more) r (ρ ++ ext) := by
  refine ⟨by simp [h.1, hl], fun i c hc => ?_⟩
  by_cases hi : i < cur.length
  · rw [List.getElem?_append_left hi] at hc
    rw [List.getElem?_append_left (h.1 ▸ hi)]; exact h.2 i c hc
  · rw [List.getElem?_append_right (by omega)] at hc
    rw [List.getElem?_append_right (by rw [h.1]; omega), h.1]; exact hm _ c hc

theorem Reads.nones {cur : Slots} {r : Asn} {ρ ext : Row} {α : Type} {hs : List α} (h : Reads cur r ρ) (hl : ext.length = hs.length) :
    Reads (cur ++ hs.map fun _ => none) r (ρ ++ ext) :=
  h.append _ (by simp [hl]) fun i c hc => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, h⟩ := hc; cases h

theorem place_ok {cur : Slots} {c : Col} {i : Nat} (h : place cur c = .ok i) : cur[i]? = some (some c) := by
  unfold place at h
  split at h
  · split at h
    · cases h; assumption
    · simp at h
  · simp at h

theorem Reads.place {cur : Slots} {r : Asn} {ρ : Row} {c : Col} {i : Nat} (h : Reads cur r ρ) (hp : place cur c = .ok i) :
    ∃ v, r c.id = some v ∧ ρ[i]? = some v := by
  have hc := place_ok hp
  have hi : i < ρ.length := by rw [h.1]; exact (List.getElem?_eq_some_iff.1 hc).1
  exact ⟨ρ[i], (h.2 i c hc).trans (List.getElem?_eq_getElem hi), List.getElem?_eq_getElem hi⟩

/-! ## Hoisted operators -/

section
variable (w : World) (db : Source) (node : String) (ρo : Row)

/-- The value one hoisted operator may append to the row `ρ`. -/
def Hoist.One (h : Hoist) (ρ : Row) (v : Value) : Prop :=
  match h with
  | .sub k q => ∃ t, q.Doc w db node ρ t ∧ v = (Core.Den.subVal k ⟨t, true, [], [], []⟩).val
  | .call f as => w.Answers node f [] [Core.rowOf (Core.exprsOf w.env ρo.full as) ρ] (.ok [[v]])
  | .value e => v = valOf w.env ρo ρ e
  | .fresh f => f.Allows v = true

def Hoists : List Hoist → Row → Row → Prop
  | [], ρ, ρ' => ρ' = ρ
  | h :: hs, ρ, ρ' => ∃ v, h.One w db node ρo ρ v ∧ Hoists hs (ρ ++ [v]) ρ'

def Hoist.Clean (h : Hoist) (ρ : Row) : Prop :=
  match h with
  | .sub k q => q.DocClean w db node ρ ∧ ∀ t, q.Doc w db node ρ t → (Core.Den.subVal k ⟨t, true, [], [], []⟩).errs = []
  | .call f as => (∀ e ∈ as, Fine w.env ρo ρ e) ∧ ∀ s : Site, s.node = node →
      (Core.oneValue (w.ext s f ⟨[], [Core.rowOf (Core.exprsOf w.env ρo.full as) ρ]⟩)).errs = []
  | .value e => Fine w.env ρo ρ e
  | .fresh _ => True

/-- No hoisted operator meets an error on the row, whatever those before it give. -/
def HClean : List Hoist → Row → Prop
  | [], _ => True
  | h :: hs, ρ => h.Clean w db node ρo ρ ∧ ∀ v, h.One w db node ρo ρ v → HClean hs (ρ ++ [v])
end

variable {w : World} {db : Source} {node : String} {ρo : Row}

theorem Hoists.ext : ∀ {hs : List Hoist} {ρ ρ' : Row}, Hoists w db node ρo hs ρ ρ' → ∃ e, ρ' = ρ ++ e ∧ e.length = hs.length
  | [], _, _, h => ⟨[], by simpa [Hoists] using h, rfl⟩
  | _ :: _, ρ, _, ⟨v, _, h⟩ => by
    obtain ⟨e, rfl, hl⟩ := Hoists.ext h
    exact ⟨v :: e, by simp, by simp [hl]⟩

theorem Hoists.append : ∀ {hs hs' : List Hoist} {ρ ρ' ρ'' : Row}, Hoists w db node ρo hs ρ ρ' → Hoists w db node ρo hs' ρ' ρ'' →
    Hoists w db node ρo (hs ++ hs') ρ ρ''
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | _ :: _, _, _, _, _, ⟨v, h1, h⟩, h' => ⟨v, h1, Hoists.append h h'⟩

theorem HClean.left : ∀ {hs hs' : List Hoist} {ρ : Row}, HClean w db node ρo (hs ++ hs') ρ → HClean w db node ρo hs ρ
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, fun v hv => HClean.left (h.2 v hv)⟩

theorem HClean.right : ∀ {hs hs' : List Hoist} {ρ ρ' : Row}, HClean w db node ρo (hs ++ hs') ρ → Hoists w db node ρo hs ρ ρ' →
    HClean w db node ρo hs' ρ'
  | [], _, _, _, h, h' => by cases h'; exact h
  | _ :: _, _, _, _, h, ⟨v, h1, h'⟩ => HClean.right (h.2 v h1) h'

theorem HClean.exists : ∀ {hs : List Hoist} {ρ : Row}, HClean w db node ρo hs ρ → ∃ ρ', Hoists w db node ρo hs ρ ρ'
  | [], ρ, _ => ⟨ρ, rfl⟩
  | h :: hs, ρ, hc => by
    have : ∃ v, h.One w db node ρo ρ v := by
      match h, hc.1 with
      | .sub k q, hc => obtain ⟨t, ht⟩ := doc_exists q hc.1; exact ⟨_, t, ht, rfl⟩
      | .call f as, hc => obtain ⟨v, hv⟩ := oneValue_ok (hc.2 (.top node) rfl); exact ⟨v, _, rfl, hv⟩
      | .value e, _ => exact ⟨_, rfl⟩
      | .fresh f, _ => exact ⟨_, f.value_allowed none⟩
    obtain ⟨v, hv⟩ := this
    obtain ⟨ρ', h'⟩ := HClean.exists (hc.2 v hv)
    exact ⟨ρ', v, hv, h'⟩

theorem Each.of_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Each R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | [], [], _, _, hx => by cases hx
  | a :: _, b :: _, h, _, .head _ => ⟨a, .head _, h.1⟩
  | _ :: _, _ :: _, h, x, .tail _ hx => let ⟨a, ha, hr⟩ := Each.of_mem h.2 x hx; ⟨a, .tail _ ha, hr⟩

theorem Each.map_left {α β γ : Type} {R : γ → β → Prop} {f : α → γ} : ∀ {l : List α} {l' : List β}, Each (fun a b => R (f a) b) l l' ↔ Each R (l.map f) l'
  | [], [] | [], _ :: _ | _ :: _, [] => .rfl
  | _ :: _, _ :: _ => and_congr .rfl Each.map_left
theorem Each.map_right {α β γ : Type} {R : α → γ → Prop} {f : β → γ} : ∀ {l : List α} {l' : List β}, Each (fun a b => R a (f b)) l l' ↔ Each R l (l'.map f)
  | [], [] | [], _ :: _ | _ :: _, [] => .rfl
  | _ :: _, _ :: _ => and_congr .rfl Each.map_right
theorem Each.flip {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Each R l l' → Each (fun b a => R a b) l' l
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, Each.flip h.2⟩
theorem Each.with_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Each R l l' → Each (fun a b => R a b ∧ b ∈ l') l l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨⟨h.1, .head _⟩, Each.mono (fun _ _ h => ⟨h.1, .tail _ h.2⟩) (Each.with_mem h.2)⟩
theorem Each.with_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : Each R l l') : Each (fun a b => R a b ∧ a ∈ l) l l' :=
  Each.flip (Each.with_mem (Each.flip h))
theorem Each.eq_map {α β : Type} {f : α → β} : ∀ {l : List α} {m : List β}, Each (fun a b => f a = b) l m → m = l.map f
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.map_cons, h.1, ← Each.eq_map h.2]
theorem Each.mono_mem {α β : Type} {R S : α → β → Prop} {l : List α} {l' : List β} (h : ∀ a ∈ l, ∀ b, R a b → S a b) (e : Each R l l') : Each S l l' :=
  Each.mono (fun a b h' => h a h'.2 b h'.1) (Each.with_mem_left e)

theorem Each.same {α : Type} {R : α → α → Prop} : ∀ {l : List α}, (∀ x ∈ l, R x x) → Each R l l
  | [], _ => trivial
  | x :: _, h => ⟨h x (.head _), Each.same fun y hy => h y (.tail _ hy)⟩

/-- All columns of a row, and one more. -/
theorem row_value {n : Nat} {ρ : Row} (e : Core.Expr) (h : ρ.length = n) :
    Core.rowOf (Core.exprsOf w.env ρo.full ((List.range n).map .col ++ [e])) ρ = ρ ++ [valOf w.env ρo ρ e] := by
  subst h
  simp only [Core.rowOf, Core.exprsOf, List.map_append, List.map_map, List.map_cons, List.map_nil, valOf]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp, Core.Expr.eval, Core.cellAt_full (List.getElem?_eq_getElem h2)]; rfl

/-! ### A column of new values -/

theorem keys_one {α β : Type} [DecidableEq β] (k : β) : ∀ l : List α, l ≠ [] → Core.Den.keysOf (fun _ => k) l = [k]
  | [], h => absurd rfl h
  | a :: l, _ => by rw [Core.Den.keysOf, List.map_cons, List.eraseDups_cons, List.filter_eq_nil_iff.2 (by simp)]; rfl

/-- Without keys all rows make one group, if there is a row. -/
theorem groups_one (env : Core.Env) (o : Core.Cells) (u : Table) (hu : u ≠ []) : Core.Den.groups (Core.rowOf (Core.exprsOf env o [])) u = [([], u)] := by
  have e : Core.rowOf (Core.exprsOf env o []) = fun _ => [] := by funext r; simp [Core.rowOf, Core.exprsOf]
  rw [e]; simp only [Core.Den.groups, keys_one [] u hu, Core.Den.groupOf]; simp

theorem fresh_run {s : Site} {sh : Shuffle Row} {f : Core.FreshFn} {rows : List Row} {i : Nat} :
    (Core.WinFn.pos (.fresh f) 0 none []).run w s sh rows i = .pure (f.value ((sh.tag i).free (Core.winArgs 0 rows))) := by
  simp [Core.WinFn.run, Core.PosFn.run, Core.PosFn.fits, Core.PosFn.number, Core.PosFn.value]

/-- Rows with a new value each, as a list of values. -/
theorem fresh_split {f : Core.FreshFn} : ∀ {u m : Table}, Each (fun ρ ρ' => ∃ v, f.Allows v = true ∧ ρ' = ρ ++ [v]) u m →
    ∃ vs : List Value, vs.length = u.length ∧ (∀ v ∈ vs, f.Allows v = true) ∧ m = List.zipWith (fun r v => r ++ [v]) u vs
  | [], [], _ => ⟨[], rfl, nofun, rfl⟩
  | _ :: _, _ :: _, ⟨⟨v, h1, h2⟩, h⟩ => by
    obtain ⟨vs, h3, h4, rfl⟩ := fresh_split h
    exact ⟨v :: vs, by simp [h3], by simpa using ⟨h1, h4⟩, by rw [h2]; rfl⟩

theorem fresh_join {f : Core.FreshFn} : ∀ {u : Table} {vs : List Value}, vs.length = u.length → (∀ v ∈ vs, f.Allows v = true) →
    Each (fun ρ ρ' => ∃ v, f.Allows v = true ∧ ρ' = ρ ++ [v]) u (List.zipWith (fun r v => r ++ [v]) u vs)
  | [], [], _, _ => trivial
  | _ :: _, v :: _, h, h' => ⟨⟨v, h' v (.head _), rfl⟩, fresh_join (Nat.succ.inj h) fun x hx => h' x (.tail _ hx)⟩

/-- Values the function may return are the values of the window of some choice. -/
theorem fresh_gives {f : Core.FreshFn} {rows : List Row} {vs : List Value} (hl : vs.length = rows.length) (hv : ∀ v ∈ vs, f.Allows v = true) :
    ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ vs = (List.range rows.length).map fun i => ((Core.WinFn.pos (.fresh f) 0 none []).run w s sh rows i).val := by
  refine ⟨(.top node), .tagged fun i => { run := id, perm := fun _ => .refl _, free := fun _ => (vs[i]?).getD none }, rfl, ?_⟩
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, fresh_run, EDen.pure, Shuffle.tag, Shuffle.tagged, List.getElem?_eq_getElem h1, Option.getD_some]
  exact (Core.FreshFn.value_self (hv _ (List.getElem_mem h1))).symm

theorem fresh_doc {f : Core.FreshFn} {q : Core.Rel} {u m : Table} (hq : q.Doc w db node ρo u)
    (h : Each (fun ρ ρ' => ∃ v, f.Allows v = true ∧ ρ' = ρ ++ [v]) u m) :
    (Core.Rel.window [] [] (.pos (.fresh f) 0 none []) [] q).Doc w db node ρo m := by
  refine ⟨u, hq, ?_⟩
  by_cases hu : u = []
  · subst hu; cases m with
    | nil => exact ⟨[], trivial, .refl _⟩
    | cons => exact h.elim
  · obtain ⟨vs, h1, h2, rfl⟩ := fresh_split h
    refine ⟨[_], ?_, by rw [List.flatten_singleton]⟩
    rw [groups_one _ _ u hu]
    exact ⟨⟨u, vs, .refl _, List.pairwise_of_forall fun _ _ => rfl, fresh_gives (by simpa using h1) h2, rfl⟩, trivial⟩

/-- The plan with the hoisted operators, row by row. -/
theorem hoist_doc : ∀ (hs : List Hoist) (n : Nat) (q : Core.Rel) {u u' : Table}, q.Doc w db node ρo u → (∀ ρ ∈ u, ρ.length = n) →
    Each (Hoists w db node ρo hs) u u' → (hoist hs n q).Doc w db node ρo u'
  | [], _, _, u, u', h, _, he => by
    have : u' = u := by
      rename_i hn; clear h hn
      induction u generalizing u' with
      | nil => cases u' with | nil => rfl | cons => exact he.elim
      | cons a u ih => cases u' with | nil => exact he.elim | cons b u' => rw [ih _ he.2, show b = a from he.1]
    subst this; exact h
  | h :: hs, n, q, u, u', hq, hn, he => by
    have : ∃ m, Each (fun ρ ρ' => ∃ v, h.One w db node ρo ρ v ∧ ρ' = ρ ++ [v]) u m ∧ Each (Hoists w db node ρo hs) m u' := by
      clear hq hn
      induction u generalizing u' with
      | nil => cases u' with | nil => exact ⟨[], trivial, trivial⟩ | cons => exact he.elim
      | cons a u ih =>
        cases u' with
        | nil => exact he.elim
        | cons b u' =>
          obtain ⟨⟨v, h1, h2⟩, he⟩ := he
          obtain ⟨m, h3, h4⟩ := ih _ he
          exact ⟨(a ++ [v]) :: m, ⟨⟨v, h1, rfl⟩, h3⟩, h2, h4⟩
    obtain ⟨m, h1, h2⟩ := this
    refine hoist_doc hs (n + 1) (h.over n q) (u := m) ?_ (fun ρ hρ => by obtain ⟨a, ha, _, _, e⟩ := Each.of_mem h1 _ hρ; simp [e, hn a ha]) h2
    match h, h1 with
    | .sub k s, h1 => exact ⟨u, hq, m, Each.mono (fun a b ⟨v, ⟨t, ht, e⟩, e'⟩ => ⟨t, ht, by rw [e', e]⟩) h1, .refl _⟩
    | .call f as, h1 => exact ⟨u, hq, m, h1, .refl _⟩
    | .value e, h1 =>
      exact ⟨u, hq, .of_eq (Each.eq_map (Each.mono_mem (fun a ha b ⟨v, h3, h4⟩ => by rw [row_value e (hn a ha), h4, h3]) h1)).symm⟩
    | .fresh f, h1 => exact fresh_doc hq h1

theorem hoist_clean : ∀ (hs : List Hoist) (n : Nat) (q : Core.Rel), (hoist hs n q).DocClean w db node ρo →
    q.DocClean w db node ρo ∧ ∀ u, q.Doc w db node ρo u → (∀ ρ ∈ u, ρ.length = n) → ∀ ρ ∈ u, HClean w db node ρo hs ρ
  | [], _, _, h => ⟨h, fun _ _ _ _ _ => trivial⟩
  | h :: hs, n, q, hc => by
    obtain ⟨h1, h2⟩ := hoist_clean hs (n + 1) (h.over n q) hc
    have hh : q.DocClean w db node ρo ∧ ∀ u, q.Doc w db node ρo u → ∀ ρ ∈ u, h.Clean w db node ρo ρ := by
      match h, h1 with
      | .sub k s, h1 => exact h1
      | .call f as, h1 => exact h1
      | .value e, h1 => exact ⟨h1.1, fun u hu ρ hρ => h1.2 u hu ρ hρ e (by simp)⟩
      | .fresh f, h1 => exact ⟨h1.1, fun _ _ _ _ => trivial⟩
    refine ⟨hh.1, fun u hu hn ρ hρ => ⟨hh.2 u hu ρ hρ, fun v hv => ?_⟩⟩
    -- the table in which this row gets `v`
    have hx : ∀ x : Row, x ∈ u → ∃ v', h.One w db node ρo x v' ∧ (x = ρ → v' = v) := fun x hx => by
      by_cases e : x = ρ
      · subst e; exact ⟨v, hv, fun _ => rfl⟩
      · have : ∃ ρ', Hoists w db node ρo [h] x ρ' := HClean.exists ⟨hh.2 u hu x hx, fun _ _ => trivial⟩
        obtain ⟨_, v', h', _⟩ := this
        exact ⟨v', h', fun e' => absurd e' e⟩
    obtain ⟨m, hm⟩ := Each.exists (l := u) (R := fun x y => ∃ v', (h.One w db node ρo x v' ∧ (x = ρ → v' = v)) ∧ y = x ++ [v'])
      fun x hx' => let ⟨v', h'⟩ := hx x hx'; ⟨_, v', h', rfl⟩
    refine h2 m ?_ (fun ρ hρ => by obtain ⟨a, ha, _, _, e⟩ := Each.of_mem hm _ hρ; simp [e, hn a ha]) _ ?_
    · match h, hm with
      | .sub k s, hm => exact ⟨u, hu, m, Each.mono (fun a b ⟨v, ⟨⟨t, ht, e⟩, _⟩, e'⟩ => ⟨t, ht, by rw [e', e]⟩) hm, .refl _⟩
      | .call f as, hm => exact ⟨u, hu, m, Each.mono (fun a b ⟨v, h, e'⟩ => ⟨v, h.1, e'⟩) hm, .refl _⟩
      | .value e, hm =>
        exact ⟨u, hu, .of_eq (Each.eq_map (Each.mono_mem (fun a ha b ⟨v, h3, h4⟩ => by rw [row_value e (hn a ha), h4, h3.1]) hm)).symm⟩
      | .fresh f, hm => exact fresh_doc hu (Each.mono (fun a b ⟨v, h3, h4⟩ => ⟨v, h3.1, h4⟩) hm)
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hρ
      obtain ⟨b, hb, v', ⟨_, e⟩, rfl⟩ := Each.get hm hi
      rw [← e rfl]; exact List.mem_of_getElem? hb

/-! ## Expressions -/

/-- 意味: 計画の式 `e` は、エラーに出会わない行では、木の結果 `res` の値を持つ。 -/
def Has (w : World) (ρo ρ : Row) (e : Core.Expr) (res : Res) : Prop := Fine w.env ρo ρ e → res = .ok (valOf w.env ρo ρ e)

section
variable (M : Meaning) (x : Ctx) (o : Asn)

/-- 意味: 列の並び `cur` の行で、木の式 `a` に許されるどの結果も、変換した式 `e` の値である。下に置いた演算 `hs` の答えは、
その結果に合わせて選べる。 -/
def ESim (w : World) (db : Source) (node : String) (ρo : Row) (cur : Slots) (a : Expr) (e : Core.Expr) (hs : List Hoist) : Prop :=
  ∀ ρ, HClean w db node ρo hs ρ → ∀ r res, Reads cur r ρ → Expr.Ev M x o r a res →
    ∃ ρ', Hoists w db node ρo hs ρ ρ' ∧ ∀ tail, Has w ρo (ρ' ++ tail) e res

/-- An outcome the tree has chosen for an expression, if it evaluates it at all: on which row, and which. -/
abbrev Pick := Option (Asn × Res)
def Picked (cur : Slots) (ρ : Row) (a : Expr) (p : Pick) : Prop := ∀ r res, p = some (r, res) → Reads cur r ρ ∧ Expr.Ev M x o r a res
def Got (w : World) (ρo ρ : Row) (e : Core.Expr) (p : Pick) : Prop := ∀ r res, p = some (r, res) → Has w ρo ρ e res

/-- The same for a list of expressions, of which the tree may have evaluated only some. -/
def LSim (w : World) (db : Source) (node : String) (ρo : Row) (cur : Slots) (as : List Expr) (es : List Core.Expr) (hs : List Hoist) : Prop :=
  ∀ ρ, HClean w db node ρo hs ρ → ρ.length = cur.length → ∀ ps, Each (Picked M x o cur ρ) as ps →
    ∃ ρ', Hoists w db node ρo hs ρ ρ' ∧ ∀ tail, Each (Got w ρo (ρ' ++ tail)) es ps
end

variable {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

theorem LSim.nil : LSim M x o w db node ρo cur [] [] [] := fun ρ _ _ ps h =>
  ⟨ρ, rfl, fun _ => by cases ps with | nil => trivial | cons => exact h.elim⟩

theorem LSim.cons {a : Expr} {as : List Expr} {e : Core.Expr} {es : List Core.Expr} {hs hs' : List Hoist}
    (h : ESim M x o w db node ρo cur a e hs) (h' : LSim M x o w db node ρo (cur ++ hs.map fun _ => none) as es hs') :
    LSim M x o w db node ρo cur (a :: as) (e :: es) (hs ++ hs') := by
  intro ρ hc hl ps hp
  match ps, hp with
  | p :: ps, hp =>
    have h1 : ∃ ρ', Hoists w db node ρo hs ρ ρ' ∧ ∀ tail, Got w ρo (ρ' ++ tail) e p := by
      match p, hp.1 with
      | none, _ => obtain ⟨ρ', h1⟩ := HClean.exists hc.left; exact ⟨ρ', h1, fun _ _ _ h => by cases h⟩
      | some (r, res), hp1 =>
        obtain ⟨hr, hv⟩ := hp1 r res rfl
        obtain ⟨ρ', h1, h2⟩ := h ρ hc.left r res hr hv
        exact ⟨ρ', h1, fun tail r' res' e => by cases e; exact h2 tail⟩
    obtain ⟨ρ', h1, h2⟩ := h1
    obtain ⟨ext, rfl, hx⟩ := h1.ext
    obtain ⟨ρ'', h3, h4⟩ := h' (ρ ++ ext) (hc.right h1) (by simp [hl, hx]) ps
      (Each.mono (fun a p hp r res e => ⟨(hp r res e).1.nones hx, (hp r res e).2⟩) hp.2)
    obtain ⟨ext', rfl, _⟩ := h3.ext
    exact ⟨_, h1.append h3, fun tail => ⟨by rw [List.append_assoc]; exact h2 _, h4 tail⟩⟩

/-- All evaluated on one row, with values. -/
theorem picks_ok {ρ : Row} {r : Asn} (hr : Reads cur r ρ) : ∀ {as : List Expr} {vs : List Value}, Exprs.Ev M x o r as (.ok vs) →
    Each (Picked M x o cur ρ) as (vs.map fun v => some (r, .ok v))
  | _, _, .nil => trivial
  | _, _, .cons h h' => ⟨fun _ _ e => by cases e; exact ⟨hr, h⟩, picks_ok hr h'⟩

/-- One of them evaluated on the row, with the outcome `res`. -/
theorem picks_one {ρ : Row} {r : Asn} {res : Res} (hr : Reads cur r ρ) : ∀ {as : List Expr} {a : Expr}, a ∈ as → Expr.Ev M x o r a res →
    ∃ ps, Each (Picked M x o cur ρ) as ps ∧ some (r, res) ∈ ps
  | a :: as, _, .head _, h => by
    refine ⟨some (r, res) :: as.map fun _ => none, ⟨fun _ _ e => by cases e; exact ⟨hr, h⟩, ?_⟩, .head _⟩
    have := Each.of_map (R := Picked M x o cur ρ) id (fun _ => none) (l := as) fun _ _ _ _ e => by cases e
    rwa [List.map_id] at this
  | _ :: as, _, .tail _ ha, h => by
    obtain ⟨ps, h1, h2⟩ := picks_one hr ha h
    exact ⟨none :: ps, ⟨fun _ _ e => (by cases e), h1⟩, .tail _ h2⟩

theorem exprs_error {r : Asn} : ∀ {as : List Expr} {e : Err}, Exprs.Ev M x o r as (.error e) → ∃ a ∈ as, Expr.Ev M x o r a (.error e)
  | _, _, .err ha h => ⟨_, ha, h⟩

/-- Values of expressions that meet no error. -/
theorem got_ok {ρ : Row} {r : Asn} : ∀ {es : List Core.Expr} {vs : List Value}, Each (Got w ρo ρ) es (vs.map fun v => some (r, .ok v)) →
    (∀ e ∈ es, Fine w.env ρo ρ e) → vs = es.map (valOf w.env ρo ρ)
  | [], [], _, _ => rfl
  | e :: es, v :: vs, h, hf => by
    have h1 := h.1 r _ rfl (hf e (.head _))
    rw [List.map_cons, ← got_ok h.2 fun e he => hf e (.tail _ he)]; cases h1; rfl

theorem got_error {ρ : Row} {r : Asn} {e : Err} {es : List Core.Expr} {ps : List Pick} (h : Each (Got w ρo ρ) es ps)
    (hm : some (r, .error e) ∈ ps) (hf : ∀ e ∈ es, Fine w.env ρo ρ e) : False := by
  obtain ⟨a, ha, hg⟩ := Each.of_mem h _ hm
  cases hg r _ rfl (hf a ha)

end Flowtract.GoogleSql.Tree
