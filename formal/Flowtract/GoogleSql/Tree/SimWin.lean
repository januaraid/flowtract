import Flowtract.GoogleSql.Tree.SimAgg

/-!
# Flowtract.GoogleSql.Tree.SimWin — window functions

The functions of a scan add their columns one after the other, and every one may order the rows of
a partition differently. The plan computes the arguments of all functions first. `wins_trace`
collects what a derivation has evaluated, row by row, and `wins_sim` follows it through the plan.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Rel AggFn AggCall WinFn EDen Shuffle)

variable {D : Decls} {w : World} {db : Source} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

/-- A test that refuses, in front of the rest. -/
@[simp] theorem refuse_else {c : Prop} [Decidable c] {r : ReadRefusal} {β γ : Type} {f : γ → V β} {y : V β} {b : β} :
    (if c then (refuse r >>= f) else y) = .ok b ↔ ¬ c ∧ y = .ok b := by
  split
  · rename_i h; exact ⟨fun h' => by rw [bind_ok] at h'; obtain ⟨_, h', _⟩ := h'; simp at h', fun h' => absurd h h'.1⟩
  · rename_i h; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
@[simp] theorem bad_else {c : Prop} [Decidable c] {r r' : String} {β γ : Type} {f : γ → V β} {y : V β} {b : β} :
    (if c then (bad r r' >>= f) else y) = .ok b ↔ ¬ c ∧ y = .ok b := by
  split
  · rename_i h; exact ⟨fun h' => by rw [bind_ok] at h'; obtain ⟨_, h', _⟩ := h'; simp at h', fun h' => absurd h h'.1⟩
  · rename_i h; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩

/-! ## One function on one partition -/

/-- 意味: 引数の値 `vals` が決まった後の、窓関数の結果。`Win.Ev` から引数の評価を除いたもの。 -/
def WinVal (M : Meaning) (o : Asn) (is : List OrderItem) : Win → List Asn → List (List Value) → Except Err (List Value) → Prop
  | .mk f t _ d _ none, _, vals, res => d = false ∧ M.win f t vals res
  | .mk f t _ d n (some (u, s, e)), part, vals, res => ∃ so eo, BoundNum s so ∧ BoundNum e eo ∧
      ((∃ out, res = .ok out ∧ out.length = part.length ∧ ∀ i v, out[i]? = some v → ∃ (idx : List Nat) (used : List (List Value)),
          idx.Pairwise (· < ·) ∧ (∀ j, j ∈ idx ↔ frameRows (Peers o is part) u so eo part.length i j) ∧
          ReadBy d n (idx.filterMap (vals[·]?)) used ∧ M.agg f t used (.ok v) ∧ (WholeFrame so eo → ∀ v' ∈ out, v = v')) ∨
        ∃ (i : Nat) (idx : List Nat) (used : List (List Value)) (err : Err), res = .error err ∧ i < part.length ∧ idx.Pairwise (· < ·) ∧
          (∀ j, j ∈ idx ↔ frameRows (Peers o is part) u so eo part.length i j) ∧
          ReadBy d n (idx.filterMap (vals[·]?)) used ∧ M.agg f t used (.error err))

def Win.args : Win → List Expr
  | .mk _ _ as _ _ _ => as

theorem win_split {is : List OrderItem} {f : Win} {part : List Asn} {res : Except Err (List Value)} (h : Win.Ev M x o is f part res) :
    (∃ e, res = .error e ∧ ArgRows.Ev M x o f.args part (.error e)) ∨ ∃ vals, ArgRows.Ev M x o f.args part (.ok vals) ∧ WinVal M o is f part vals res := by
  cases h with
  | whole h1 h2 => exact .inr ⟨_, h1, rfl, h2⟩
  | frame h1 h2 h3 h4 h5 h6 =>
    refine .inr ⟨_, h1, _, _, h2, h3, .inl ⟨_, rfl, h4, fun i v hv => ?_⟩⟩
    obtain ⟨idx, used, h7, h8, h9, h10⟩ := h6 i v hv
    exact ⟨idx, used, h7, h8, h9, h10, fun hw v' hv' => h5 hw v (List.mem_of_getElem? hv) v' hv'⟩
  | frameErr h1 h2 h3 h4 h5 h6 h7 h8 => exact .inr ⟨_, h1, _, _, h2, h3, .inr ⟨_, _, _, _, rfl, h4, h5, h6, h7, h8⟩⟩
  | err h => exact .inl ⟨_, rfl, h⟩

/-- A list of increasing numbers with the members of `range n`. -/
theorem idx_range {idx : List Nat} {n : Nat} (h : idx.Pairwise (· < ·)) (hm : ∀ j, j ∈ idx ↔ j < n) : idx = List.range n := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)) h List.pairwise_lt_range ?_
  exact (List.perm_ext_iff_of_nodup (h.imp Nat.ne_of_lt) List.nodup_range).2 fun j => by rw [hm, List.mem_range]

theorem read_first {vals : List (List Value)} {n : Nat} (h : n ≤ vals.length) : (List.range n).filterMap (vals[·]?) = vals.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih (Nat.le_of_succ_le h), List.take_add_one]
    cases h' : vals[n]? <;> simp [h']

theorem winCall_ok {f : Fn} {t : Ty} {d : Bool} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr} {fn : WinFn}
    (h : winCall D f t d fr es = .ok (fn, args)) :
    (fr = none ∧ args = es ∧ ((∃ k, D.extern? f.name f.sig.context = some k ∧ fn = .ext k.callee []) ∨
      (D.extern? f.name f.sig.context = none ∧ ∃ op, winOf f.name = some op ∧ fn = match op with | .rowNumber => .rowNumber | .lag => .lag | .lead => .lead))) ∨
    (∃ u, fr = some (u, .mk "UNBOUNDED_PRECEDING" none, .mk "UNBOUNDED_FOLLOWING" none) ∧ ∃ a, aggCall D f t d none es = .ok a ∧ fn = .whole a.fn ∧ args = a.args) ∨
    (fr = some ("ROWS", .mk "UNBOUNDED_PRECEDING" none, .mk "CURRENT_ROW" none) ∧ t.sql?.bind (aggOf f.name) = some .sum ∧ d = false ∧
      D.extern? f.name f.sig.context = none ∧ fn = .sumRows ∧ args = es) := by
  unfold winCall at h
  split at h
  · split at h
    · simp at h
    · refine .inl ⟨rfl, ?_⟩
      split at h
      · rename_i k hk
        split at h
        · split at h
          · cases h; exact ⟨rfl, .inl ⟨k, hk, rfl⟩⟩
          · simp at h
        · simp at h
      · rename_i hk
        split at h <;> first
          | (rename_i ho; cases h; exact ⟨rfl, .inr ⟨hk, _, ho, rfl⟩⟩)
          | simp at h
  · rename_i u s e
    split at h
    · rename_i hs; obtain ⟨rfl, rfl⟩ := hs
      simp only [bind_ok] at h
      obtain ⟨a, h1, h⟩ := h
      split at h
      · cases h; exact .inr (.inl ⟨u, rfl, a, h1, rfl, rfl⟩)
      · simp at h
    · split at h
      · rename_i hs; obtain ⟨rfl, rfl, rfl, h1, h2, _, h4⟩ := hs
        cases h
        exact .inr (.inr ⟨rfl, h1, by simpa using h2, by simpa using h4, rfl, rfl⟩)
      · simp at h
  · simp at h

theorem winArgs_fine {f : Fn} {t : Ty} {d : Bool} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr} {fn : WinFn}
    (h : winCall D f t d fr es = .ok (fn, args)) {ρ : Row} (hf : ∀ e ∈ args, Fine w.env ρo ρ e) : ∀ e ∈ es, Fine w.env ρo ρ e := by
  rcases winCall_ok h with ⟨_, rfl, _⟩ | ⟨_, _, a, h1, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact hf
  · exact aggArgs_fine h1 hf
  · exact hf

/-- The outcome of a window function in the tree is the column of the converted one. -/
theorem win_value {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr} {fn : WinFn}
    (h : winCall D f t d fr es = .ok (fn, args)) (hn : defaultNulls n = true) {is : List OrderItem} {part : List Asn} {p : List Row}
    (hl : part.length = p.length) (hf : ∀ ρ ∈ p, ∀ e ∈ args, Fine w.env ρo ρ e) {res : Except Err (List Value)}
    (hv : WinVal (meaning D w node) o is (.mk f t as d n fr) part (p.map fun ρ => es.map (valOf w.env ρo ρ)) res)
    (hc : ∀ (s : Site) (sh : Shuffle Row), s.node = node → ∀ i < p.length, (fn.run w s sh (argsOn w ρo args p) i).errs = []) :
    ∃ vs, res = .ok vs ∧ vs.length = p.length ∧ fn.Gives w node (argsOn w ρo args p) vs := by
  rcases winCall_ok h with ⟨rfl, rfl, hfn⟩ | ⟨u, rfl, a, ha, rfl, rfl⟩ | ⟨rfl, hs, rfl, hk, rfl, rfl⟩
  · obtain ⟨_, s, sh, fn', hs, h1, h2⟩ := hv
    have : fn' = fn := by
      rcases hfn with ⟨k, hk, rfl⟩ | ⟨hk, op, ho, rfl⟩
      · simpa [hk] using h1
      · simp only [hk] at h1
        obtain ⟨op', ho', rfl⟩ := h1
        rw [ho] at ho'; cases ho'; rfl
    subst this
    rw [← argsOn_eq] at h2
    simp only [argsOn, List.length_map] at h2 hc ⊢
    rcases h2 with ⟨i, hi, e, he, _⟩ | ⟨_, h2⟩
    · rw [hc s sh hs i hi] at he; cases he
    · exact ⟨_, h2, by simp, s, sh, hs, by simp⟩
  · obtain ⟨so, eo, rfl, rfl, hv⟩ := hv
    have all : ∀ {i : Nat} {idx : List Nat}, idx.Pairwise (· < ·) → (∀ j, j ∈ idx ↔ frameRows (Peers o is part) u ("UNBOUNDED_PRECEDING", none) ("UNBOUNDED_FOLLOWING", none) part.length i j) →
        idx.filterMap ((p.map fun ρ => es.map (valOf w.env ρo ρ))[·]?) = p.map fun ρ => es.map (valOf w.env ρo ρ) := fun h1 h2 => by
      rw [idx_range (n := p.length) h1 fun j => by rw [h2, ← hl]; simp [frameRows, frameRows.low, frameRows.high], read_first (by simp), List.take_of_length_le (by simp)]
    have clean : ∀ i < p.length, ∀ (s : Site) (sh : Shuffle Row), s.node = node → (a.fn.run w s sh (argsOn w ρo a.args p)).errs = [] := fun i hi s sh hs => hc s sh hs i hi
    rcases hv with ⟨out, rfl, h1, h2⟩ | ⟨i, idx, used, err, rfl, hi, h2, h3, h4, h5⟩
    · refine ⟨out, rfl, h1.trans hl, ?_⟩
      cases hp : p with
      | nil =>
        subst hp
        have : out = [] := List.eq_nil_of_length_eq_zero (h1.trans hl)
        exact ⟨⟨node, []⟩, default, rfl, by simp [this]⟩
      | cons ρ p' =>
        rw [← hp]
        have h0 : 0 < out.length := by rw [h1, hl, hp]; exact Nat.succ_pos _
        obtain ⟨idx, used, h3, h4, h5, h6, h7⟩ := h2 0 out[0] (List.getElem?_eq_getElem h0)
        rw [all h3 h4] at h5
        obtain ⟨v, hv, s, sh, hs, h8⟩ := agg_value_by hn ha hf h5 h6 (clean 0 (by rw [hp]; exact Nat.succ_pos _))
        cases hv
        refine ⟨s, sh, hs, ?_⟩
        simp only [WinFn.run, h8, argsOn, List.length_map, List.map_const', List.length_range]
        exact List.eq_replicate_iff.2 ⟨h1.trans hl, fun b hb => (h7 ⟨rfl, rfl⟩ b hb).symm⟩
    · rw [all h2 h3] at h4
      obtain ⟨v, hv, _⟩ := agg_value_by hn ha hf h4 h5 (clean i (hl ▸ hi))
      cases hv
  · obtain ⟨so, eo, rfl, rfl, hv⟩ := hv
    have upto : ∀ {i : Nat} {idx : List Nat} {used : List (List Value)}, i < p.length → idx.Pairwise (· < ·) →
        (∀ j, j ∈ idx ↔ frameRows (Peers o is part) "ROWS" ("UNBOUNDED_PRECEDING", none) ("CURRENT_ROW", none) part.length i j) →
        ReadBy false n (idx.filterMap ((p.map fun ρ => args.map (valOf w.env ρo ρ))[·]?)) used → ∀ {r : Res}, (meaning D w node).agg f t used r →
        r = .ok (Core.sumDen (Core.firstCol ((argsOn w ρo args p).take (i + 1)))).val := fun {i idx used} hi h1 h2 h3 {r} h4 => by
      rw [idx_range (n := i + 1) h1 fun j => by rw [h2, hl]; simp [frameRows, frameRows.low, frameRows.high]; omega, read_first (by simp; omega)] at h3
      obtain ⟨u, hu, rfl⟩ := h3
      obtain ⟨s, sh, hs', h4⟩ := h4
      simp only [hk, hs, Option.some.injEq, exists_eq_left'] at h4
      have e : AggFn.run w s sh.still (once false (withoutNulls n u)) .sum = WinFn.run w s sh (argsOn w ρo args p) i .sumRows := by
        have hn' : n ≠ "IGNORE_NULLS" := by rintro rfl; simp [defaultNulls] at hn
        simp only [once, withoutNulls, hn', Bool.false_eq_true, ↓reduceIte, AggFn.run, WinFn.run]
        rw [argsOn_eq]; exact Core.sumDen_perm (Core.firstCol_perm hu)
      rw [e] at h4
      exact out_ok h4 (hc s sh hs' i hi)
    rcases hv with ⟨out, rfl, h1, h2⟩ | ⟨i, idx, used, err, rfl, hi, h2, h3, h4, h5⟩
    · refine ⟨out, rfl, h1.trans hl, ⟨node, []⟩, default, rfl, List.ext_getElem? fun i => ?_⟩
      cases hi : out[i]? with
      | none =>
        have := List.getElem?_eq_none_iff.1 hi
        exact (List.getElem?_eq_none_iff.2 (by simp; omega)).symm
      | some v =>
        obtain ⟨idx, used, h3, h4, h5, h6, _⟩ := h2 i v hi
        have hi' : i < p.length := by rw [← hl, ← h1]; exact (List.getElem?_eq_some_iff.1 hi).1
        cases upto hi' h3 h4 h5 h6
        simp [hi', WinFn.run]
    · cases upto (hl ▸ hi) h2 h3 h4 h5

theorem winVal_length {is : List OrderItem} {f : Win} {part : List Asn} {vals : List (List Value)} {out : List Value} (hl : vals.length = part.length)
    (h : WinVal (meaning D w node) o is f part vals (.ok out)) : out.length = part.length := by
  match f, h with
  | .mk f t as d n none, ⟨_, s, sh, fn, _, _, h⟩ =>
    rcases h with ⟨_, _, _, _, h⟩ | ⟨_, h⟩
    · cases h
    · cases h; simp [hl]
  | .mk f t as d n (some (u, s, e)), ⟨so, eo, _, _, h⟩ =>
    rcases h with ⟨_, h, h1, _⟩ | ⟨_, _, _, _, h, _⟩
    · cases h; exact h1
    · cases h

/-! ## What a derivation has evaluated -/

theorem Each.and {α β : Type} {R S : α → β → Prop} : ∀ {l : List α} {m : List β}, Each R l m → Each S l m → Each (fun a b => R a b ∧ S a b) l m
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, h' => ⟨⟨h.1, h'.1⟩, Each.and h.2 h'.2⟩


abbrev WinSpec := List (Col × Bool) × List OrderItem × Col × Win
def WinSpec.args : WinSpec → List Expr
  | (_, _, _, f) => f.args

/-- The first picks of the rows are the argument values `vals`. -/
def FirstPicks (n : Nat) (part : List Traced) (vals : List (List Value)) : Prop :=
  Each (fun (z : Traced) (v : List Value) => ∃ r, z.2.take n = v.map fun v => some (r, .ok v)) part vals

/-- The rows with the new column, and what is chosen for the functions that follow. -/
def nextRows (c : ColId) (n : Nat) (part : List Traced) (out : List Value) : List Traced :=
  List.zipWith (fun z v => (z.1.with (.of [c] [v]), z.2.drop n)) part out

/-- 意味: 窓関数の並びの評価。`Wins.Ev` の、引数の値を行ごとの選択から読む形。 -/
def WChosen (M : Meaning) (o : Asn) : List WinSpec → List Traced → Except Err (List Asn) → Prop
  | [], zs, res => res = .ok (zs.map (·.1))
  | (p, is, c, f) :: ws, zs, res => ∃ parts : List (List Traced), parts.flatten.Perm zs ∧ Partitioned o p is (zs.map (·.1)) (parts.map (·.map (·.1))) ∧
      ((∃ part ∈ parts, ∃ vals e, FirstPicks f.args.length part vals ∧ WinVal M o is f (part.map (·.1)) vals (.error e)) ∨
        ∃ outs, Each (fun part out => ∃ vals, FirstPicks f.args.length part vals ∧ WinVal M o is f (part.map (·.1)) vals (.ok out)) parts outs ∧
          WChosen M o ws (List.zipWith (nextRows c.id f.args.length) parts outs).flatten res)

theorem parts_error {is : List OrderItem} {c : Col} {f : Win} {parts : List (List Asn)} {e : Err} (h : Parts.Ev M x o is (c, f) parts (.error e)) :
    ∃ part ∈ parts, Win.Ev M x o is f part (.error e) := by
  cases h with | err h1 h2 => exact ⟨_, h1, h2⟩

theorem parts_ok {is : List OrderItem} {c : Col} {f : Win} : ∀ {parts : List (List Asn)} {l : List Asn}, Parts.Ev M x o is (c, f) parts (.ok l) →
    ∃ ys : List (List (List Value) × List Value), Each (fun part y => ArgRows.Ev M x o f.args part (.ok y.1) ∧ WinVal M o is f part y.1 (.ok y.2)) parts ys ∧
      l = (List.zipWith (fun part (y : List (List Value) × List Value) => List.zipWith (fun r v => r.with (.of [c.id] [v])) part y.2) parts ys).flatten
  | _, _, .nil => ⟨[], trivial, rfl⟩
  | _, _, .cons h h' => by
    obtain ⟨ys, h1, rfl⟩ := parts_ok h'
    rcases win_split h with ⟨_, h, _⟩ | ⟨vals, h2⟩
    · cases h
    · exact ⟨(vals, _) :: ys, ⟨h2, h1⟩, rfl⟩

theorem Reads.extended {r : Asn} {ρ : Row} {c : ColId} {v : Value} (h : Reads cur r ρ) (hc : ∀ c', some c' ∈ cur → c'.id ≠ c) :
    Reads cur (r.with (.of [c] [v])) ρ :=
  ⟨h.1, fun i c' hi => by
    have := h.2 i c' hi
    simpa [Asn.with, Asn.of, hc c' (List.mem_of_getElem? hi), Asn.empty] using this⟩

section
variable {as rest : List Expr} {c : ColId}

/-- The picks of one partition: the arguments of this function, then what the rows after it have. -/
theorem regroup_part (hc : ∀ c', some c' ∈ cur → c'.id ≠ c) : ∀ {part : List Asn} {vals : List (List Value)} {out : List Value} {zs : List Traced},
    ArgRows.Ev M x o as part (.ok vals) → out.length = part.length →
    zs.map (·.1) = List.zipWith (fun r v => r.with (.of [c] [v])) part out → (∀ z ∈ zs, Permitted M x o cur rest z) →
    ∃ part' : List Traced, part'.map (·.1) = part ∧ (∀ z ∈ part', Permitted M x o cur (as ++ rest) z) ∧ FirstPicks as.length part' vals ∧
      nextRows c as.length part' out = zs ∧ ∀ p, (∃ z ∈ zs, p ∈ z.2) → ∃ z ∈ part', p ∈ z.2
  | [], [], out, zs, .nil, hl, hz, _ => by
    obtain rfl : out = [] := List.eq_nil_of_length_eq_zero hl
    obtain rfl : zs = [] := by simpa using hz
    exact ⟨[], rfl, nofun, trivial, rfl, fun p h => h⟩
  | r :: part, v :: vals, u :: out, zs, .cons h h', hl, hz, hp => by
    match zs, hz with
    | (r', ps) :: zs, hz =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at hz
      obtain ⟨rfl, hz⟩ := hz
      obtain ⟨part', h1, h2, h3, h4, h5⟩ := regroup_part hc h' (by simpa using hl) hz fun z hz => hp z (.tail _ hz)
      have hv : v.length = as.length := exprs_length h
      refine ⟨(r, (v.map fun v => some (r, .ok v)) ++ ps) :: part', by simp [h1], fun z hz => ?_, ⟨⟨r, ?_⟩, h3⟩, ?_, ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact fun ρ hr => Each.append (permitted_ok h ρ hr) (hp _ (.head _) ρ (Reads.extended hr hc))
        · exact h2 z hz
      · rw [← hv, List.take_left' (by simp)]
      · unfold nextRows at h4 ⊢
        rw [List.zipWith_cons_cons, h4, ← hv, List.drop_left' (by simp)]
      · rintro p ⟨z, hz, hp⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨_, .head _, List.mem_append.2 (.inr hp)⟩
        · obtain ⟨z', h6, h7⟩ := h5 p ⟨z, hz, hp⟩; exact ⟨z', .tail _ h6, h7⟩

theorem regroup (hc : ∀ c', some c' ∈ cur → c'.id ≠ c) : ∀ {parts : List (List Asn)} {ys : List (List (List Value) × List Value)} {zs : List Traced},
    Each (fun part (y : List (List Value) × List Value) => ArgRows.Ev M x o as part (.ok y.1) ∧ y.2.length = part.length) parts ys →
    zs.map (·.1) = (List.zipWith (fun part (y : List (List Value) × List Value) => List.zipWith (fun r v => r.with (.of [c] [v])) part y.2) parts ys).flatten →
    (∀ z ∈ zs, Permitted M x o cur rest z) →
    ∃ parts' : List (List Traced), parts'.map (·.map (·.1)) = parts ∧ (∀ z ∈ parts'.flatten, Permitted M x o cur (as ++ rest) z) ∧
      Each (fun part (y : List (List Value) × List Value) => FirstPicks as.length part y.1) parts' ys ∧
      (List.zipWith (nextRows c as.length) parts' (ys.map (·.2))).flatten = zs ∧ ∀ p, (∃ z ∈ zs, p ∈ z.2) → ∃ z ∈ parts'.flatten, p ∈ z.2
  | [], [], zs, _, hz, _ => by
    obtain rfl : zs = [] := by simpa using hz
    exact ⟨[], rfl, nofun, trivial, rfl, fun p h => h⟩
  | part :: parts, y :: ys, zs, h, hz, hp => by
    rw [List.zipWith_cons_cons, List.flatten_cons] at hz
    obtain ⟨z1, z2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hz
    obtain ⟨p', h3, h4, h5, h6, h7⟩ := regroup_part hc h.1.1 h.1.2 h1 fun z hz => hp z (List.mem_append.2 (.inl hz))
    obtain ⟨ps', h8, h9, h10, h11, h12⟩ := regroup hc h.2 h2 fun z hz => hp z (List.mem_append.2 (.inr hz))
    refine ⟨p' :: ps', by simp [h3, h8], fun z hz => ?_, ⟨h5, h10⟩, by simp [h6, h11], ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact h4 z hz
      · exact h9 z hz
    · rintro p ⟨z, hz, hp⟩
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨z', h, h'⟩ := h7 p ⟨z, hz, hp⟩; exact ⟨z', List.mem_append.2 (.inl h), h'⟩
      · obtain ⟨z', h, h'⟩ := h12 p ⟨z, hz, hp⟩; exact ⟨z', List.mem_append.2 (.inr h), h'⟩

/-- The arguments on the rows of one partition only. -/
theorem lift_part {part : List Asn} {vals : List (List Value)} (h : ArgRows.Ev M x o as part (.ok vals)) : ∀ {parts : List (List Asn)}, part ∈ parts →
    ∃ parts' : List (List Traced), parts'.map (·.map (·.1)) = parts ∧ (∀ z ∈ parts'.flatten, Permitted M x o cur (as ++ rest) z) ∧
      ∃ part' ∈ parts', part'.map (·.1) = part ∧ FirstPicks as.length part' vals := by
  have none_ : ∀ l : List Asn, (l.map fun r => ((r, (as ++ rest).map fun _ => none) : Traced)).map (·.1) = l ∧
      ∀ z ∈ l.map fun r => ((r, (as ++ rest).map fun _ => none) : Traced), Permitted M x o cur (as ++ rest) z := fun l => by
    refine ⟨by simp [Function.comp_def], fun z hz => ?_⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hz; exact permitted_none _ r
  intro parts hm
  induction hm with
  | head parts =>
    obtain ⟨p', h1, h2, h3⟩ : ∃ p' : List Traced, p'.map (·.1) = part ∧ (∀ z ∈ p', Permitted M x o cur (as ++ rest) z) ∧ FirstPicks as.length p' vals := by
      obtain ⟨zs, h1, h2, h3⟩ := argRows_trace (cur := cur) h
      refine ⟨zs.map fun z => (z.1, z.2 ++ rest.map fun _ => none), by simpa [Function.comp_def] using h1, fun z hz => ?_, ?_⟩
      · obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
        exact fun ρ hr => Each.append (h2 z hz' ρ hr) (permitted_none rest z.1 ρ hr)
      · refine Each.map_left.1 ?_
        have hl := Each.mono (R := fun (z : Traced) (v : List Value) => (z.2 = v.map fun v => some (z.1, .ok v)) ∧ v.length = as.length)
          (S := fun (z : Traced) v => ∃ r, (z.2 ++ rest.map fun _ => none).take as.length = v.map fun v => some (r, .ok v))
          (fun z v h => ⟨z.1, by rw [h.1, ← h.2, List.take_left' (by simp)]⟩) (l := zs) (l' := vals) ?_
        · exact hl
        · refine Each.mono (fun z v h => ⟨h.1, ?_⟩) (Each.with_mem h3)
          obtain ⟨_, _, h'⟩ := Each.of_mem (argRows_each ‹ArgRows.Ev M x o as part (.ok vals)›) v h.2; exact exprs_length h'
    refine ⟨p' :: parts.map fun l => l.map fun r => (r, (as ++ rest).map fun _ => none), ?_, fun z hz => ?_, p', .head _, h1, h3⟩
    · rw [List.map_cons, h1, List.map_map]
      exact congrArg _ ((List.map_congr_left fun l _ => (none_ l).1).trans (List.map_id _))
    · rcases List.mem_append.1 hz with hz | hz
      · exact h2 z hz
      · obtain ⟨l, hl, hz⟩ := List.mem_flatten.1 hz
        obtain ⟨l', _, rfl⟩ := List.mem_map.1 hl
        exact (none_ l').2 z hz
  | tail b _ ih =>
    obtain ⟨ps, h1, h2, p', h3, h4⟩ := ih
    refine ⟨(b.map fun r => (r, (as ++ rest).map fun _ => none)) :: ps, by rw [List.map_cons, (none_ b).1, h1], fun z hz => ?_, p', .tail _ h3, h4⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact (none_ b).2 z hz
    · exact h2 z hz
end

/-- **What the windows of a scan have evaluated**, row by row of the scan below: an argument that fails, or a choice as `WChosen` says. -/
theorem wins_trace : ∀ {ws : List WinSpec} {l : List Asn} {res : Except Err (List Asn)}, Wins.Ev (meaning D w node) x o ws l res →
    (∀ f ∈ ws, ∀ c', some c' ∈ cur → c'.id ≠ f.2.2.1.id) →
    ∃ zs : List Traced, zs.map (·.1) = l ∧ (∀ z ∈ zs, Permitted (meaning D w node) x o cur (ws.flatMap WinSpec.args) z) ∧
      ((∃ r e, ∃ z ∈ zs, some (r, .error e) ∈ z.2) ∨ WChosen (meaning D w node) o ws zs res)
  | [], l, _, .nil, _ => ⟨l.map fun r => (r, []), by simp [Function.comp_def], fun z hz => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hz; exact fun _ _ => trivial, .inr (by simp [WChosen, Function.comp_def])⟩
  | (p, is, c, f) :: ws, l, _, .cons h1 h2 h3, hc => by
    obtain ⟨ys, h4, rfl⟩ := parts_ok h2
    obtain ⟨zs', h5, h6, h7⟩ := wins_trace h3 fun f hf => hc f (.tail _ hf)
    obtain ⟨parts', h8, h9, h10, h11, h12⟩ := regroup (as := f.args) (hc _ (.head _)) (Each.mono (fun part y h => ⟨h.1, winVal_length (Each.length (argRows_each h.1)).symm h.2⟩) h4) h5 h6
    obtain ⟨zs, h13, h14⟩ := perm_map (f := (·.1 : Traced → Asn)) (l := parts'.flatten) (l' := l) (by rw [List.map_flatten, h8]; exact h1.1.symm)
    refine ⟨zs, h14.symm, fun z hz => h9 z (h13.mem_iff.1 hz), ?_⟩
    rcases h7 with ⟨r, e, h7⟩ | h7
    · obtain ⟨z, h15, h16⟩ := h12 _ h7
      exact .inl ⟨r, e, z, h13.mem_iff.2 h15, h16⟩
    · refine .inr ⟨parts', h13.symm, by rw [h8, ← h14]; exact h1, .inr ⟨ys.map (·.2), ?_, by rw [h11]; exact h7⟩⟩
      subst h8
      exact Each.map_right.1 (Each.mono (fun part y h => ⟨y.1, h.1, h.2.2⟩) (Each.and h10 (Each.map_left.2 h4)))
  | (p, is, c, f) :: ws, l, _, .err h1 h2, hc => by
    obtain ⟨part, h3, h4⟩ := parts_error h2
    rcases win_split h4 with ⟨e, _, h5⟩ | ⟨vals, h5, h6⟩
    · cases h5 with
      | err hm h5 =>
        obtain ⟨a, ha, hv⟩ := exprs_error h5
        obtain ⟨zs, h7, h8, h9⟩ := trace_error (cur := cur) (l := l) (h1.1.mem_iff.1 (List.mem_flatten.2 ⟨_, h3, hm⟩))
          (Exprs.Ev.err (as := ((p, is, c, f) :: ws).flatMap WinSpec.args) (List.mem_flatMap.2 ⟨_, .head _, ha⟩) hv)
        exact ⟨zs, h7, h8, .inl ⟨_, _, h9⟩⟩
    · obtain ⟨parts', h8, h9, part', h10, h11, h12⟩ := lift_part (cur := cur) (rest := ws.flatMap WinSpec.args) h5 h3
      obtain ⟨zs, h13, h14⟩ := perm_map (f := (·.1 : Traced → Asn)) (l := parts'.flatten) (l' := l) (by rw [List.map_flatten, h8]; exact h1.1.symm)
      exact ⟨zs, h14.symm, fun z hz => h9 z (h13.mem_iff.1 hz), .inr ⟨parts', h13.symm, by rw [h8, ← h14]; exact h1, .inl ⟨part', h10, vals, _, h12, by rw [h11]; exact h6⟩⟩⟩

/-! ## Through the plan -/

theorem Each.unflatten {α β : Type} {R : α → β → Prop} : ∀ {ls : List (List α)} {m : List β}, Each R ls.flatten m →
    ∃ ms : List (List β), ms.flatten = m ∧ Each (Each R) ls ms
  | [], [], _ => ⟨[], rfl, trivial⟩
  | l :: ls, m, h => by
    obtain ⟨m1, m2, rfl, h1, h2⟩ := Each.split h
    obtain ⟨ms, rfl, h3⟩ := Each.unflatten h2
    exact ⟨m1 :: ms, rfl, h1, h3⟩

/-- A division into nonempty parts of one key each is, up to order, the division into groups. -/
theorem parts_groups {β : Type} [DecidableEq β] {key : Row → β} {parts : List (List Row)} {t : Table} (hp : parts.flatten.Perm t)
    (h1 : ∀ p ∈ parts, p ≠ [] ∧ ∀ a ∈ p, ∀ b ∈ p, key a = key b) (h2 : parts.Pairwise fun p q => ∀ a ∈ p, ∀ b ∈ q, key a ≠ key b) :
    ∃ gs, (gs : List (β × List Row)).Perm (Core.Den.groups key t) ∧ Each (fun p g => p.Perm g.2) parts gs := by
  have : ∃ ks : List β, ks.Nodup ∧ (∀ k, k ∈ ks ↔ ∃ r ∈ parts.flatten, key r = k) ∧
      Each (fun p k => p = parts.flatten.filter fun r => key r = k) parts ks := by
    clear hp
    induction parts with
    | nil => exact ⟨[], .nil, by simp, trivial⟩
    | cons p parts ih =>
      obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h2
      obtain ⟨ks, h5, h6, h7⟩ := ih (fun q hq => h1 q (.tail _ hq)) h4
      obtain ⟨hne, hk⟩ := h1 p (.head _)
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p hne
      have other : ∀ r ∈ parts.flatten, key r ≠ key a := fun r hr e => by
        obtain ⟨q, hq, hr⟩ := List.mem_flatten.1 hr; exact h3 q hq a ha r hr e.symm
      refine ⟨key a :: ks, List.nodup_cons.2 ⟨fun h => ?_, h5⟩, fun k => ?_, ?_, ?_⟩
      · obtain ⟨r, hr, e⟩ := (h6 _).1 h; exact other r hr e
      · rw [List.mem_cons, h6, List.flatten_cons]
        constructor
        · rintro (rfl | ⟨r, hr, e⟩)
          · exact ⟨a, List.mem_append.2 (.inl ha), rfl⟩
          · exact ⟨r, List.mem_append.2 (.inr hr), e⟩
        · rintro ⟨r, hr, e⟩
          rcases List.mem_append.1 hr with hr | hr
          · exact .inl (by rw [← e]; exact hk r hr a ha)
          · exact .inr ⟨r, hr, e⟩
      · show p = _
        rw [List.flatten_cons, List.filter_append, List.filter_eq_self.2 fun r hr => by simpa using hk r hr a ha,
          List.filter_eq_nil_iff.2 fun r hr => by simpa using other r hr, List.append_nil]
      · refine Each.mono (fun q k h => ?_) (Each.with_mem h7)
        rw [List.flatten_cons, List.filter_append, List.filter_eq_nil_iff.2 fun r hr => ?_, List.nil_append]
        · exact h.1
        · obtain ⟨r', hr', e⟩ := (h6 k).1 h.2
          have := other r' hr'
          simp only [decide_eq_true_eq]
          intro e'
          exact this (e.trans (e' ▸ hk r hr a ha))
  obtain ⟨ks, h3, h4, h5⟩ := this
  refine ⟨ks.map fun k => (k, t.filter fun r => key r = k), ?_, Each.map_right.1 (Each.mono (fun p k h => ?_) h5)⟩
  · refine List.Perm.map _ ((List.perm_ext_iff_of_nodup h3 Core.Den.keysOf_nodup).2 fun k => ?_)
    rw [h4, Core.Den.mem_keysOf]
    exact ⟨fun ⟨r, hr, e⟩ => ⟨r, hp.mem_iff.1 hr, e⟩, fun ⟨r, hr, e⟩ => ⟨r, hp.mem_iff.2 hr, e⟩⟩
  · rw [h]; exact hp.filter _

theorem winsConv_clean {O : Outer} : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)} {cur cur' : Slots} {q q' : Rel},
    winsConv D O ws ass cur q = .ok (cur', q') → q'.DocClean w db node ρo → q.DocClean w db node ρo
  | [], [], _, _, _, _, h, hc => by cases h; exact hc
  | (p, is, c, .mk f t as d n fr) :: ws, es :: ass, _, _, _, _, h, hc => by
    simp only [winsConv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨part, _, order, _, _, ⟨fn, args⟩, _, _, h⟩ := h
    exact (winsConv_clean h hc).1
  | [], _ :: _, _, _, _, _, h, _ => by simp [winsConv, bad] at h
  | (_, _, _, .mk ..) :: _, [], _, _, _, _, h, _ => by simp [winsConv, bad] at h

theorem partKey {O : Outer} {p : List (Col × Bool)} {part : List Core.Expr} (h : Each (fun (c : Col × Bool) e => colExpr O cur c.1 c.2 = .ok e) p part)
    (hO : Sees O o ρo) {r : Asn} {ρ : Row} (hr : Reads cur r ρ) :
    (p.map fun c => if c.2 then o c.1.id else r c.1.id) = (Core.rowOf (Core.exprsOf w.env ρo.full part) ρ).map some := by
  induction p generalizing part with
  | nil => cases part with | nil => rfl | cons => exact h.elim
  | cons c p ih =>
    match part, h with
    | e :: part, h =>
      rw [List.map_cons, ih h.2, col_val (w := w) h.1 hO hr]; rfl

/-- **The window functions of a scan**: what the tree has chosen is what the plan gives. -/
theorem wins_sim {O : Outer} (hO : Sees O o ρo) : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)} {cur cur' : Slots} {q q' : Rel} {zs : List Traced}
    {t : Table} {res : Except Err (List Asn)}, WChosen (meaning D w node) o ws zs res → winsConv D O ws ass cur q = .ok (cur', q') →
    Each (fun (f : WinSpec) es => es.length = f.args.length) ws ass → q.Doc w db node ρo t → q'.DocClean w db node ρo →
    Each (fun (z : Traced) ρ => Reads cur z.1 ρ ∧ ∀ tail, Each (Got w ρo (ρ ++ tail)) ass.flatten z.2) zs t →
    ∃ l t', res = .ok l ∧ q'.Doc w db node ρo t' ∧ Rows cur' l t'
  | [], [], _, _, _, _, zs, t, _, hw, h, _, hq, _, hz => by
    cases h; cases hw
    exact ⟨_, t, rfl, hq, Each.map_left.1 (Each.mono (fun _ _ h => h.1) hz)⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [winsConv, bad] at h
  | (_, _, _, .mk ..) :: _, [], _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [winsConv, bad] at h
  | (p, is, c, .mk f ty as d n fr) :: ws, es :: ass, cur, cur', q, q', zs, t, res, hw, h, hl, hq, hc, hz => by
    simp only [winsConv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨part, h1, order, h2, hn, ⟨fn, args⟩, h3, h4, h⟩ := h
    have hcl := winsConv_clean h hc
    have hfine := (hcl.2 t hq).1
    obtain ⟨parts, h5, h6, hw⟩ := hw
    obtain ⟨t1, h7, h8⟩ := Each.perm h5.symm hz
    obtain ⟨tps, rfl, h9⟩ := Each.unflatten h8
    let key (ρ : Row) := Core.rowOf (Core.exprsOf w.env ρo.full part) ρ
    have hkey : ∀ {a b : Asn} {ρa ρb : Row}, Reads cur a ρa → Reads cur b ρb →
        (((p.map fun c => if c.2 then o c.1.id else a c.1.id) = p.map fun c => if c.2 then o c.1.id else b c.1.id) ↔ key ρa = key ρb) := fun ha hb => by
      rw [partKey (w := w) (mapM_ok h1) hO ha, partKey (w := w) (mapM_ok h1) hO hb]
      exact List.map_inj_right fun _ _ h => Option.some.inj h
    -- the parts of the plan
    have h10 : ∀ tp ∈ tps, tp ≠ [] ∧ (∀ a ∈ tp, ∀ b ∈ tp, key a = key b) ∧
        tp.Pairwise (fun a b => Core.keysLe (order.map (·.2)) (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) a)
          (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) b) = true) := fun tp htp => by
      obtain ⟨pt, hpt, h11⟩ := Each.of_mem h9 tp htp
      obtain ⟨h12, h13, h14⟩ := h6.2.1 _ (List.mem_map.2 ⟨pt, hpt, rfl⟩)
      refine ⟨fun e => ?_, fun a ha b hb => ?_, ?_⟩
      · subst e; cases pt with | nil => exact h12 rfl | cons => exact h11.elim
      · obtain ⟨za, h15, h16⟩ := Each.of_mem h11 a ha
        obtain ⟨zb, h17, h18⟩ := Each.of_mem h11 b hb
        exact (hkey h16.1 h18.1).1 (h13 _ (List.mem_map.2 ⟨za, h15, rfl⟩) _ (List.mem_map.2 ⟨zb, h17, rfl⟩))
      · refine Each.pairwise (fun a ρa b ρb ha hb hn => ?_) h11 (List.pairwise_map.1 h14.2)
        have := mt (before_keys (w := w) (orderExprs_ok h2) hO ha.1 hb.1).2 hn
        simpa using this
    have h11 : tps.Pairwise fun p q => ∀ a ∈ p, ∀ b ∈ q, key a ≠ key b := by
      refine Each.pairwise (fun pa ta pb tb ha hb hn a hma b hmb e => ?_) h9 (List.pairwise_map.1 h6.2.2)
      obtain ⟨za, h15, h16⟩ := Each.of_mem ha a hma
      obtain ⟨zb, h17, h18⟩ := Each.of_mem hb b hmb
      exact hn _ (List.mem_map.2 ⟨za, h15, rfl⟩) _ (List.mem_map.2 ⟨zb, h17, rfl⟩) ((hkey h16.1 h18.1).2 e)
    obtain ⟨gs, h12, h13⟩ := parts_groups h7.symm (fun tp h => ⟨(h10 tp h).1, (h10 tp h).2.1⟩) h11
    have hel : es.length = as.length := hl.1
    -- the values on one part
    have value : ∀ {pt : List Traced} {tp : List Row}, Each (fun (z : Traced) ρ => Reads cur z.1 ρ ∧ ∀ tail, Each (Got w ρo (ρ ++ tail)) (es :: ass).flatten z.2) pt tp →
        tp ∈ tps → ∀ {vals r}, FirstPicks as.length pt vals → WinVal (meaning D w node) o is (.mk f ty as d n fr) (pt.map (·.1)) vals r →
        ∃ vs, r = .ok vs ∧ vs.length = tp.length ∧ fn.Gives w node (argsOn w ρo args tp) vs := fun {pt tp} hpt htp {vals r} hv hw => by
      have hmem : ∀ ρ ∈ tp, ρ ∈ t := fun ρ hρ => h7.mem_iff.2 (List.mem_flatten.2 ⟨tp, htp, hρ⟩)
      have hfa : ∀ ρ ∈ tp, ∀ e ∈ args, Fine w.env ρo ρ e := fun ρ hρ e he => hfine ρ (hmem ρ hρ) e (List.mem_append.2 (.inr he))
      obtain rfl : vals = tp.map fun ρ => es.map (valOf w.env ρo ρ) := by
        refine Each.eq_map (Each.flip (Each.mono ?_ (Each.comp (Each.flip hv) (Each.with_mem hpt))))
        rintro v ρ ⟨z, ⟨r, hr⟩, ⟨_, hg⟩, hρ⟩
        obtain ⟨m1, m2, e, h14, _⟩ := Each.split (by simpa using hg [] : Each (Got w ρo ρ) (es ++ ass.flatten) z.2)
        rw [e, ← hel, Each.length h14, List.take_left] at hr
        exact (got_ok (hr ▸ h14) (winArgs_fine h3 (hfa ρ hρ))).symm
      refine win_value h3 (by simpa using hn) (by rw [List.length_map]; exact Each.length hpt) hfa hw fun s sh hs i hi => ?_
      obtain ⟨j, hj⟩ := List.getElem?_of_mem htp
      obtain ⟨g, hg, hpg⟩ := Each.get h13 hj
      exact (hcl.2 t hq).2 g (h12.mem_iff.1 (List.mem_of_getElem? hg)) tp hpg (h10 tp htp).2.2 s sh hs i hi
    rcases hw with ⟨pt, hpt, vals, e, hv, hw⟩ | ⟨outs, ho, hw⟩
    · obtain ⟨tp, htp, h14⟩ := Each.of_mem (Each.flip h9) pt hpt
      obtain ⟨_, h15, _⟩ := value h14 htp hv hw
      cases h15
    · have h14 : Each (fun (tp : List Row) out => out.length = tp.length ∧ fn.Gives w node (argsOn w ρo args tp) out) tps outs := by
        refine Each.mono ?_ (Each.comp (Each.flip (Each.with_mem h9)) ho)
        rintro tp out ⟨pt, ⟨h14, h15⟩, vals, hv, hw⟩
        obtain ⟨vs, h16, h17⟩ := value h14 h15 hv hw
        cases h16; exact h17
      have hdoc : (Rel.window part order fn args q).Doc w db node ρo (List.zipWith (fun tp out => List.zipWith (fun r v => r ++ [v]) tp out) tps outs).flatten := by
        have h15 : Each (fun (g : Row × List Row) (rs : List Row) => ∃ (p : List Row) (vs : List Value), p.Perm g.2 ∧
            p.Pairwise (fun a b => Core.keysLe (order.map (·.2)) (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) a)
              (Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) b) = true) ∧
            fn.Gives w node (p.map (Core.rowOf (Core.exprsOf w.env ρo.full args))) vs ∧ rs = List.zipWith (fun r v => r ++ [v]) p vs) gs
            (List.zipWith (fun tp out => List.zipWith (fun r v => r ++ [v]) tp out) tps outs) := by
          clear value hw ho h12 h9 h11 h7 h8
          induction tps generalizing gs outs with
          | nil => match gs, h13 with | [], _ => exact trivial
          | cons tp tps ih =>
            match gs, h13, outs, h14 with
            | g :: gs, h13, out :: outs, h14 =>
              exact ⟨⟨tp, out, h13.1, (h10 tp (.head _)).2.2, h14.1.2, rfl⟩, ih (fun tp h => h10 tp (.tail _ h)) _ h13.2 _ h14.2⟩
        obtain ⟨out, h16, h17⟩ := Each.perm h12 h15
        exact ⟨t, hq, out, h17, h16.symm.flatten⟩
      refine wins_sim hO hw h hl.2 hdoc hc ?_
      have fresh : ∀ v c', some c' ∈ cur → Asn.of [c.id] [v] c'.id = none := fun v c' hm => of_none fun e => h4 (by
        rw [List.any_eq_true]; exact ⟨_, hm, by simpa using List.mem_singleton.1 e⟩)
      have one : ∀ {pt : List Traced} {tp : List Row}, Each (fun (z : Traced) ρ => Reads cur z.1 ρ ∧ ∀ tail, Each (Got w ρo (ρ ++ tail)) (es :: ass).flatten z.2) pt tp →
          ∀ out : List Value, Each (fun (z : Traced) ρ => Reads (cur ++ [some c]) z.1 ρ ∧ ∀ tail, Each (Got w ρo (ρ ++ tail)) ass.flatten z.2)
            (nextRows c.id as.length pt out) (List.zipWith (fun r v => r ++ [v]) tp out) := fun {pt tp} h out => by
        induction pt generalizing tp out with
        | nil => cases tp with | nil => exact trivial | cons => exact h.elim
        | cons z pt ih =>
          match tp, h, out with
          | _ :: _, _, [] => exact trivial
          | ρ :: tp, h, v :: out =>
            refine ⟨⟨Reads.with h.1.1 (reads_of (cols := [c]) (vs := [v]) (by simp) rfl) (fresh v), fun tail => ?_⟩, ih h.2 out⟩
            obtain ⟨m1, m2, e, h15, h16⟩ := Each.split (h.1.2 ([v] ++ tail))
            show Each _ _ (z.2.drop as.length)
            rw [e, ← hel, Each.length h15, List.drop_left, List.append_assoc]; exact h16
      clear value hw ho h14 h13 hdoc h10 h11 h8 h7 h6 h5
      induction parts generalizing tps outs with
      | nil => cases tps with | nil => exact trivial | cons => exact h9.elim
      | cons pt parts ih =>
        match tps, h9, outs with
        | _ :: _, _, [] => exact trivial
        | tp :: tps, h9, out :: outs => exact Each.append (one h9.1 out) (ih _ h9.2 _)

end Flowtract.GoogleSql.Tree
