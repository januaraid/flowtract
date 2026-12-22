import Flowtract.GoogleSql.Tree.RealExpr
import Flowtract.GoogleSql.Tree.Progress

/-!
# Flowtract.GoogleSql.Tree.RealScan — a successful run of one scan is one the tree permits

The way back from `Tree.SimNode`: if every table a plan gives in a success is one the scan of the
tree permits, for the inputs of a scan, then so it is for the scan. `Tree.Realized` puts them
together. The rows of the tree are chosen from the rows of the plan: an unordered scan in the very
order of the plan, an ordered one in the order the plan has used.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn)

variable {D : Decls} {w : World} {G : Core.Reading} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-! ## Rows of the tree beside rows with the values of the hoisted operators -/

abbrev OkRow (w : World) (ρo ρ : Row) (es : List Core.Expr) : Prop := ∀ e ∈ es, (e.eval w.env ρo.full ρ.full).ok = true

/-- 意味: 計画の行 `ρ` が、木の行 `r` と列 `cur` で一致し、その後ろに演算 `hs` の値を、さらに後ろに任意の値を持つこと。 -/
def Beside (w : World) (G : Core.Reading) (node : String) (ρo : Row) (cur : Slots) (hs : List Hoist) (r : Asn) (ρ : Row) : Prop :=
  ∃ ρ0 ρ1 tail, ρ = ρ1 ++ tail ∧ HRuns w G node ρo hs ρ0 ρ1 ∧ Reads cur r ρ0

/-- 意味: 式 `es` が値を持つ行では、木の式 `as` に、その値が許されること。 -/
def ValsAt (M : Meaning) (x : Ctx) (o : Asn) (w : World) (ρo : Row) (R : Asn → Row → Prop) (as : List Expr) (es : List Core.Expr) : Prop :=
  ∀ ⦃r ρ⦄, R r ρ → OkRow w ρo ρ es → Exprs.Ev M x o r as (.ok (es.map (valOf w.env ρo ρ)))

theorem tells_vals {ρ : Row} : ∀ {es : List Core.Expr} {rs : List Res}, Each (fun e r => Tells (evalAt w.env ρo ρ e) r) es rs → OkRow w ρo ρ es →
    rs = (es.map (valOf w.env ρo ρ)).map .ok
  | [], [], _, _ => rfl
  | e :: es, r :: rs, h, hok => by
    rw [tells_vals h.2 fun e he => hok e (.tail _ he)]
    rcases h.1 with ⟨_, h1⟩ | ⟨h1, _⟩
    · rw [h1]; rfl
    · exact absurd (hok e (.head _)) (by simpa [evalAt] using h1)

theorem RLSim.vals {as : List Expr} {es : List Core.Expr} {hs : List Hoist} (h : RLSim M x o w G node ρo cur as es hs) :
    ValsAt M x o w ρo (Beside w G node ρo cur hs) as es := by
  rintro r ρ ⟨ρ0, ρ1, tail, rfl, h1, h2⟩ hok
  obtain ⟨rs, h3, h4⟩ := h ρ0 ρ1 r h1 h2 tail
  rw [tells_vals h3 hok] at h4
  exact operands_vals h4

theorem RSim.one {a : Expr} {e : Core.Expr} {hs : List Hoist} (h : RSim M x o w G node ρo cur a e hs) : RLSim M x o w G node ρo cur [a] [e] hs := by
  simpa using RLSim.cons h RLSim.nil

theorem Exprs.one {r : Asn} {a : Expr} {v : Value} : Exprs.Ev M x o r [a] (.ok [v]) → Expr.Ev M x o r a (.ok v)
  | .cons h .nil => h

theorem Exprs.split {r : Asn} : ∀ {as bs : List Expr} {us vs : List Value}, us.length = as.length → Exprs.Ev M x o r (as ++ bs) (.ok (us ++ vs)) →
    Exprs.Ev M x o r as (.ok us) ∧ Exprs.Ev M x o r bs (.ok vs)
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | _ :: _, _, _ :: _, _, hl, .cons h h' => by
    obtain ⟨h1, h2⟩ := Exprs.split (by simpa using hl) h'
    exact ⟨.cons h h1, h2⟩

theorem perm_of_order {α : Type} {l l' : List α} {b : Bool} (h : if b then l'.Perm l else l' = l) : l'.Perm l := by
  split at h
  · exact h
  · exact h ▸ .refl _

theorem RSSim.length {i : Scan} {q : Plan} {u : Table} (hi : RSSim M x w G node O i q) (hO : Sees O o ρo) (hr : q.rel.Runs w G node ρo u) :
    ∀ ρ ∈ u, ρ.length = q.cols.length := fun ρ hρ => by
  obtain ⟨l, t', h, -, h6, -⟩ := hi o ρo u hO hr
  simpa [slots] using Rows.length_mem h6 ρ ((perm_of_order h).mem_iff.2 hρ)

/-- The rows of the input, each beside its row with the values of the hoisted operators. -/
theorem RSSim.input {i : Scan} {q : Plan} {hs : List Hoist} {u : Table} (hi : RSSim M x w G node O i q) (hO : Sees O o ρo)
    (hr : (hoist hs q.cols.length q.rel).Runs w G node ρo u) :
    ∃ l, Scan.Ev M x o i (.ok l) ∧ ∃ v, v.Perm u ∧ Each (fun r ρ => Beside w G node ρo (slots q.cols) hs r ρ ∧ Reads (slots q.cols ++ hs.map fun _ => none) r ρ) l v := by
  obtain ⟨u0, v, h1, h2, h3⟩ := hoist_runs hs _ _ (fun u hu ρ hρ => hi.length hO hu ρ hρ) hr
  obtain ⟨l, t', h4, h5, h6, -⟩ := hi o ρo u0 hO h1
  obtain ⟨v', h7, h8⟩ := Each.perm (perm_of_order h4).symm h2
  refine ⟨l, h5, v', h7.symm.trans h3, Each.trans_split (fun r ρ ρ' h9 h10 => ?_) h6 h8⟩
  obtain ⟨ext, e, hx⟩ := h10.ext
  exact ⟨⟨ρ, ρ', [], by simp, h10, h9⟩, by subst e; exact h9.nones hx⟩

/-- The rows of the input alone, in the order of the plan where it says nothing. -/
theorem RSSim.rows {i : Scan} {q : Plan} {u : Table} (hi : RSSim M x w G node O i q) (hO : Sees O o ρo) (hr : q.rel.Runs w G node ρo u) :
    ∃ l t', (if i.head.ordered then t'.Perm u else t' = u) ∧ Scan.Ev M x o i (.ok l) ∧ Each (RowIs q.cols) l t' := by
  obtain ⟨l, t', h4, h5, h6, h7⟩ := hi o ρo u hO hr
  exact ⟨l, t', h4, h5, Each.mono (fun _ _ h => ⟨h.1, h7 _ h.2⟩) (Each.with_mem_left h6)⟩

/-! ## What a scan passes on -/

theorem perm_back {α β : Type} {R : α → β → Prop} {l : List α} {t t' : List β} (h : Each R l t) (hp : t.Perm t') : ∃ l', l'.Perm l ∧ Each R l' t' := by
  obtain ⟨l', h1, h2⟩ := Each.perm hp (Each.flip h)
  exact ⟨l', h1.symm, Each.flip h2⟩

/-- The rows delivered, beside the rows of the plan. -/
theorem deliver_rows {h : Head} {k : List Asn} {t0 t : Table} (hr : Rows (slots h.cols) k t0) (hp : t0.Perm t) :
    ∃ l' t', (if h.ordered then t'.Perm t else t' = t) ∧ Delivered h k l' ∧ Rows (slots h.cols) l' t' ∧ ∀ r ∈ l', r.Within h.cols := by
  have only : ∀ {k : List Asn} {t : Table}, Rows (slots h.cols) k t → Rows (slots h.cols) (k.map (Asn.only h.ids)) t ∧ ∀ r ∈ k.map (Asn.only h.ids), r.Within h.cols :=
    fun hr => ⟨Each.map_left.1 (Each.mono (fun _ _ h => reads_only h) hr), fun r hm => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm; exact within_only⟩
  cases ho : h.ordered with
  | true => exact ⟨_, t0, by simpa using hp, by simp [Delivered, ho], only hr⟩
  | false =>
    obtain ⟨k', h1, h2⟩ := perm_back hr hp
    exact ⟨_, t, by simp, by simp only [Delivered, ho, Bool.false_eq_true, ↓reduceIte]; exact h1.map _, only h2⟩

/-- A run of the plan that passes on the columns at `is`. -/
theorem select_runs {q q' : Rel} {is : List Nat} {n : Nat} (he : q' = if is = List.range n then q else .project (is.map .col) q) {t : Table}
    (h : q'.Runs w G node ρo t) : ∃ u, q.Runs w G node ρo u ∧ ((∀ ρ ∈ u, ρ.length = n) → (u.map (at_ w ρo is)).Perm t) := by
  subst he
  split at h
  · rename_i e
    refine ⟨t, h, fun hl => ?_⟩
    have : t.map (at_ w ρo is) = t := by
      conv => rhs; rw [← List.map_id t]
      refine List.map_congr_left fun ρ hρ => ?_
      rw [e, ← hl ρ hρ]; exact range_col
    rw [this]
  · obtain ⟨u, h1, _, h2⟩ := h
    exact ⟨u, h1, fun _ => h2⟩

theorem picked_runs {cols : List Col} {q : Rel} {P : Plan} (hp : pick cur cols q = .ok P) {t : Table} (h : P.rel.Runs w G node ρo t) :
    ∃ u, q.Runs w G node ρo u ∧ ∀ {k u'}, u'.Perm u → Rows cur k u' → ∃ t', t'.Perm t ∧ Rows (slots cols) k t' := by
  obtain ⟨-, is, h1, h2⟩ := pick_ok hp
  obtain ⟨u, h3, h4⟩ := select_runs h2 h
  exact ⟨u, h3, fun {k u'} h5 h6 => ⟨u'.map (at_ w ρo is), (h5.map _).trans (h4 fun ρ hρ => Rows.length_mem h6 ρ (h5.mem_iff.2 hρ)),
    Each.map_right.1 (Each.mono (fun _ _ h => reads_place h h1) h6)⟩⟩

/-- A scan that passes on some of the columns `cur` it computes. -/
theorem picked_real {s : Scan} {h : Head} {r : Rel} {P P0 : Plan} (e : s.head = h) (hp : pick cur h.cols r = .ok P0) (hk : checked D O P0 = .ok P)
    (H : ∀ {o ρo u}, Sees O o ρo → r.Runs w G node ρo u → ∃ k u', u'.Perm u ∧ Rows cur k u' ∧ ∀ l', Delivered h k l' → Scan.Ev M x o s (.ok l')) :
    RSSim M x w G node O s P := fun o ρo t hO hr => by
  cases checked_ok hk
  obtain ⟨u, h1, h2⟩ := picked_runs hp hr
  obtain ⟨k, u', h3, h4, h5⟩ := H hO h1
  obtain ⟨t0, h6, h7⟩ := h2 h3 h4
  obtain ⟨l', t', h8, h9, h10, h11⟩ := deliver_rows h7 h6
  rw [e, (pick_ok hp).1]
  exact ⟨l', t', h8, h5 l' h9, h10, h11⟩

theorem delivered_real {s : Scan} {h : Head} {r : Rel} {P : Plan} (e : s.head = h) (hk : checked D O ⟨r, h.cols⟩ = .ok P)
    (H : ∀ {o ρo u}, Sees O o ρo → r.Runs w G node ρo u → ∃ k u', u'.Perm u ∧ Rows (slots h.cols) k u' ∧ ∀ l', Delivered h k l' → Scan.Ev M x o s (.ok l')) :
    RSSim M x w G node O s P := fun o ρo t hO hr => by
  cases checked_ok hk
  obtain ⟨k, u', h3, h4, h5⟩ := H hO hr
  obtain ⟨l', t', h8, h9, h10, h11⟩ := deliver_rows h4 h3
  rw [e]; exact ⟨l', t', h8, h5 l' h9, h10, h11⟩

/-- A scan whose rows are given by their values alone, in any order. -/
theorem plain_real {s : Scan} {h : Head} {r : Rel} {P : Plan} (hk : checked D O ⟨r, h.cols⟩ = .ok P) (hd : distinctIds h.cols = true)
    (H : ∀ {o ρo t}, Sees O o ρo → r.Runs w G node ρo t → (∀ v ∈ t, v.length = h.cols.length) ∧ Scan.Ev M x o s (.ok (t.map (Asn.of h.ids)))) :
    RSSim M x w G node O s P := fun o ρo t hO hr => by
  cases checked_ok hk
  obtain ⟨h1, h2⟩ := H hO hr
  exact ⟨_, t, by split <;> first | rfl | exact .refl _, h2, rows_of hd h1, fun r hm => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm; exact within_of⟩

theorem countOf_run {c : Expr} {n : Nat} (h : countOf c = .ok n) : CountOf (some c) (some n) := by
  unfold countOf at h
  split at h
  · split at h
    · cases h; exact ⟨‹_›, rfl⟩
    · simp at h
  · simp at h

theorem okOn_perm {es : List Core.Expr} {u v : Table} (h : OkOn w ρo es u) (hp : v.Perm u) : ∀ ρ ∈ v, OkRow w ρo ρ es := fun ρ hρ => h ρ (hp.mem_iff.1 hρ)

/-! ## Scans with one input -/

theorem keep_real {p : Expr} {e : Core.Expr} {R S : Asn → Row → Prop} (hv : ValsAt M x o w ρo R [p] [e]) (hS : ∀ r ρ, R r ρ → S r ρ) :
    ∀ {l : List Asn} {t : Table}, Each R l t → (∀ ρ ∈ t, OkRow w ρo ρ [e]) →
    ∃ k, Keep.Ev M x o (some p) l (.ok k) ∧ Each S k (t.filter fun ρ => (valOf w.env ρo ρ e).isTrue)
  | [], [], _, _ => ⟨[], .nil, trivial⟩
  | r :: l, ρ :: t, h, hok => by
    obtain ⟨k, h1, h2⟩ := keep_real hv hS h.2 fun ρ hρ => hok ρ (.tail _ hρ)
    have h3 := Exprs.one (hv h.1 (hok ρ (.head _)))
    cases hb : (valOf w.env ρo ρ e).isTrue with
    | true =>
      have : valOf w.env ρo ρ e = some (.bool true) := by
        revert hb; generalize valOf w.env ρo ρ e = v; intro hb
        unfold Core.Value.isTrue at hb; split at hb <;> first | rfl | simp_all
      rw [this] at h3
      exact ⟨_, .yes h3 h1, by simp only [List.filter_cons, hb, ↓reduceIte]; exact ⟨hS _ _ h.1, h2⟩⟩
    | false =>
      refine ⟨_, .no h3 (fun e' => ?_) h1, by simpa only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte] using h2⟩
      rw [e'] at hb; simp [Core.Value.isTrue] at hb

section
variable {h : Head} {i : Scan} {q P P0 : Plan} (hi : RSSim M x w G node O i q)
include hi

theorem filter_real {p : Expr} {e : Core.Expr} {hs : List Hoist} (hp : ∀ {o ρo}, Sees O o ρo → RSim M x o w G node ρo (slots q.cols) p e hs)
    (h1 : pick (slots q.cols ++ hs.map fun _ => none) h.cols (.filter e (hoist hs q.cols.length q.rel)) = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSSim M x w G node O (.filter h i p) P :=
  picked_real rfl h1 h2 fun hO hr => by
    obtain ⟨u, h3, h4, h5⟩ := hr
    obtain ⟨l, h6, v, h7, h8⟩ := hi.input hO h3
    obtain ⟨k, h9, h10⟩ := keep_real (R := fun r ρ => Beside w G node _ (slots q.cols) hs r ρ ∧ Reads (slots q.cols ++ hs.map fun _ => none) r ρ)
      (fun _ _ h => (hp hO).one.vals h.1) (fun _ _ h => h.2) h8 (okOn_perm h4 h7)
    exact ⟨k, _, (h7.filter _).trans h5, h10, fun l' hd => .filter h6 h9 hd⟩

theorem same_real (h1 : pick (slots q.cols) h.cols q.rel = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSSim M x w G node O (.project h [] i) P :=
  picked_real rfl h1 h2 fun {o _ _} hO hr => by
    obtain ⟨l, t', h3, h4, h5⟩ := hi.rows hO hr
    have : ∀ l : List Asn, Computed.Ev M x o [] l (.ok l) := fun l => by
      induction l with
      | nil => exact .nil
      | cons r l ih =>
        have := Computed.Ev.cons (cs := []) (r := r) (Exprs.Ev.nil (M := M) (x := x) (o := o) (r := r)) ih
        have e : r.with (Asn.of ([].map fun c : Col × Expr => c.1.id) []) = r := by funext i; simp [Asn.with, Asn.of, Asn.empty]
        rwa [e] at this
    exact ⟨l, t', perm_of_order h3, Each.mono (fun _ _ h => h.1) h5, fun l' hd => .project h4 (this l) hd⟩

theorem order_real {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (ho : orderExprs O (slots q.cols) is = .ok os)
    (h1 : pick (slots q.cols) h.cols q.rel = .ok P0) (h2 : checked D O P0 = .ok P) :
    RSSim M x w G node O (.orderBy h i is) P :=
  picked_real rfl h1 h2 fun hO hr => by
    obtain ⟨l, t', h3, h4, h5⟩ := hi.rows hO hr
    obtain ⟨k, h6⟩ := arranged_run ho ⟨_, hO⟩ (l := l) fun r hr => by
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
      obtain ⟨ρ, _, h7⟩ := Each.get h5 hj
      exact fun c hc => by
        obtain ⟨m, hm⟩ := List.getElem?_of_mem hc
        have := (List.getElem?_eq_some_iff.1 hm).1
        exact ⟨_, (h7.1.2 m c hm).trans (List.getElem?_eq_getElem (h7.1.1 ▸ this))⟩
    obtain ⟨t0, h7, h8⟩ := Each.perm h6.1.symm h5
    exact ⟨k, t0, h7.symm.trans (perm_of_order h3), Each.mono (fun _ _ h => h.1) h8, fun l' hd => .orderBy h4 h6 hd⟩

theorem limit_real {c : Expr} {n : Nat} (hc : countOf c = .ok n) (hu : i.head.ordered = false) (h1 : pick (slots q.cols) h.cols (.limit [] n q.rel) = .ok P0)
    (h2 : checked D O P0 = .ok P) : RSSim M x w G node O (.limit h i (some c) none) P :=
  picked_real rfl h1 h2 fun {o ρo u} hO hr => by
    obtain ⟨t, h3, -, p, h4, -, h5⟩ := hr
    obtain ⟨l, t', h6, h7, h8⟩ := hi.rows hO (h3.perm _ _ _ h4.symm)
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h6
    subst h6
    have hm := countOf_run hc
    exact ⟨_, _, h5, Each.take n (Each.mono (fun _ _ h => h.1) h8), fun l' hd => .limit h7 hm rfl (show Delivered h _ l' from hd)⟩
end

end Flowtract.GoogleSql.Tree
