import Flowtract.GoogleSql.Tree.Places

/-!
# Flowtract.GoogleSql.Tree.WinRead — one window function on one partition, in the tree and in the core

`WinVal` is the rule of the tree after the arguments are evaluated. `win_sound` and `win_complete` say that a converted
function has exactly the results the tree permits on an ordered partition, errors included.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Row Value Err Res Each EDen Shuffle WinFn AggFn AggCall AggMods Dir Frame PosFn)

variable {D : Decls} {w : World} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-! ## The rule of the tree -/

/-- 意味: `n` 個の場所ごとに 1 つずつ選んだ値の並び、またはどこかの場所のエラー。 -/
def ByPlace (n : Nat) (P : Nat → Res → Prop) (res : Except Err (List Value)) : Prop :=
  (∃ out, res = .ok out ∧ out.length = n ∧ ∀ i v, out[i]? = some v → P i (.ok v)) ∨ ∃ i err, res = .error err ∧ i < n ∧ P i (.error err)

theorem ByPlace.mono {n : Nat} {P Q : Nat → Res → Prop} {res : Except Err (List Value)} (h : ∀ i < n, ∀ r, P i r → Q i r) (hp : ByPlace n P res) : ByPlace n Q res := by
  rcases hp with ⟨out, h1, h2, h3⟩ | ⟨i, err, h1, h2, h3⟩
  · exact .inl ⟨out, h1, h2, fun i v hv => h i (h2 ▸ (List.getElem?_eq_some_iff.1 hv).1) _ (h3 i v hv)⟩
  · exact .inr ⟨i, err, h1, h2, h i h2 _ h3⟩

/-- Some place has an outcome, unless there is none. -/
theorem ByPlace.some {n : Nat} {P : Nat → Res → Prop} {res : Except Err (List Value)} (h : ByPlace n P res) (hn : 0 < n) : ∃ i r, P i r := by
  rcases h with ⟨out, _, h2, h3⟩ | ⟨i, err, _, _, h⟩
  · exact ⟨0, _, h3 0 _ (List.getElem?_eq_getElem (h2 ▸ hn))⟩
  · exact ⟨i, _, h⟩

/-- 意味: 引数の値 `vals` が決まった後の、窓関数の結果。`Win.Ev` から引数の評価を除いたもの。 -/
def WinVal (M : Meaning) (o : Asn) (is : List OrderItem) : Win → List Asn → List (List Value) → Except Err (List Value) → Prop
  | .mk f t _ d n fr, part, vals, res => (d = false ∧ fr = none ∧ M.win f t vals res) ∨
      (d = false ∧ ∃ g, FrameRead is fr g ∧ ByPlace part.length (fun i r => ∃ s, SpotAt o is part vals g i s ∧ M.pos f t n s r) res) ∨
      ∃ fr' g, fr = some fr' ∧ windowFrame is fr' = some g ∧ ByPlace part.length (fun i r => ∃ (idx : List Nat) (used : List (List Value)),
        Lists idx (InFrame o is part g i) ∧ ReadBy d n (idx.filterMap (vals[·]?)) used ∧ M.agg f t used r) res

def Win.args : Win → List Expr
  | .mk _ _ as _ _ _ => as

theorem win_split {is : List OrderItem} {f : Win} {part : List Asn} {res : Except Err (List Value)} (h : Win.Ev M x o is f part res) :
    (∃ e, res = .error e ∧ ArgRows.Ev M x o f.args part (.error e)) ∨ ∃ vals, ArgRows.Ev M x o f.args part (.ok vals) ∧ WinVal M o is f part vals res := by
  cases h with
  | whole h1 h2 => exact .inr ⟨_, h1, .inl ⟨rfl, rfl, h2⟩⟩
  | place h1 h2 h3 h4 => exact .inr ⟨_, h1, .inr (.inl ⟨rfl, _, h2, .inl ⟨_, rfl, h3, h4⟩⟩)⟩
  | placeErr h1 h2 h3 h4 h5 => exact .inr ⟨_, h1, .inr (.inl ⟨rfl, _, h2, .inr ⟨_, _, rfl, h3, _, h4, h5⟩⟩)⟩
  | frame h1 h2 h3 h4 => exact .inr ⟨_, h1, .inr (.inr ⟨_, _, rfl, h2, .inl ⟨_, rfl, h3, h4⟩⟩)⟩
  | frameErr h1 h2 h3 h4 h5 h6 => exact .inr ⟨_, h1, .inr (.inr ⟨_, _, rfl, h2, .inr ⟨_, _, rfl, h3, _, _, h4, h5, h6⟩⟩)⟩
  | err h => exact .inl ⟨_, rfl, h⟩

theorem win_join {is : List OrderItem} {f : Win} {part : List Asn} {vals : List (List Value)} {res : Except Err (List Value)}
    (ha : ArgRows.Ev M x o f.args part (.ok vals)) (h : WinVal M o is f part vals res) : Win.Ev M x o is f part res := by
  obtain ⟨f, t, as, d, n, fr⟩ := f
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, g, h1, ⟨_, rfl, h2, h3⟩ | ⟨_, _, rfl, h2, _, h3, h4⟩⟩ | ⟨_, g, rfl, h1, ⟨_, rfl, h2, h3⟩ | ⟨_, _, rfl, h2, _, _, h3, h4, h5⟩⟩
  · exact .whole ha h
  · exact .place ha h1 h2 h3
  · exact .placeErr ha h1 h2 h3 h4
  · exact .frame ha h1 h2 h3
  · exact .frameErr ha h1 h2 h3 h4 h5

/-! ## What the conversion writes -/

theorem frameConv_ok {is : List OrderItem} {fr : Option (String × Bound × Bound)} {g : Option Frame} (h : frameConv is fr = .ok g) : FrameRead is fr g := by
  unfold frameConv at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; exact ⟨_, ‹_›, rfl⟩
    · simp at h

/-- The three ways a window function is written. -/
theorem winCall_ok {f : Fn} {t : Ty} {d : Bool} {n : String} {is : List OrderItem} {fr : Option (String × Bound × Bound)} {es : List Core.Expr}
    {order : List (Core.Expr × Dir)} {c : WinFn × List Core.Expr} (h : winCall D f t d n is fr es order = .ok c) :
    (∃ k, D.extern? f.name f.sig.context = some k ∧ fr = none ∧ d = false ∧ c = (.ext k.callee [], es)) ∨
    (D.extern? f.name f.sig.context = none ∧ ∃ p g, t.sql?.bind (posOf f.name · n) = some p ∧ d = false ∧ FrameRead is fr g ∧ c = posCall p es order g) ∨
    (D.extern? f.name f.sig.context = none ∧ t.sql?.bind (posOf f.name · n) = none ∧ ∃ fr' g m a, fr = some fr' ∧ windowFrame is fr' = some g ∧
      aggMods f es.length d n none [] none = .ok m ∧ aggCall D f t d m es = .ok a ∧ c = frameCall a order g) := by
  unfold winCall at h
  split at h
  · simp at h
  split at h
  · rename_i k hk
    split at h
    · split at h
      · cases h; exact .inl ⟨k, hk, rfl, rfl, rfl⟩
      · simp at h
    · simp at h
  · rename_i hk
    split at h
    · rename_i fr' p hp
      simp only [bind_ok] at h
      obtain ⟨g, h1, h⟩ := h
      split at h
      · rename_i h2; cases h; exact .inr (.inl ⟨hk, p, g, hp, h2.1, frameConv_ok h1, rfl⟩)
      · simp at h
    · simp at h
    · rename_i fr' hp
      simp only [bind_ok] at h
      obtain ⟨g, h1, m, h2, a, h3, h⟩ := h
      obtain ⟨g', h4, rfl⟩ := frameConv_ok h1
      cases h
      exact .inr (.inr ⟨hk, hp, fr', g', m, a, rfl, h4, h2, h3, rfl⟩)

theorem posCall_args (p : PosFn) (es : List Core.Expr) (order : List (Core.Expr × Dir)) (g : Option Frame) :
    (posCall p es order g).2 = es ∨ (posCall p es order g).2 = es ++ order.map (·.1) := by
  unfold posCall; split <;> first | exact .inl rfl | exact .inr rfl

theorem frameCall_args (a : AggCall) (order : List (Core.Expr × Dir)) (g : Frame) :
    (frameCall a order g).2 = a.args ∨ (frameCall a order g).2 = a.args ++ order.map (·.1) := by
  unfold frameCall; (repeat' split) <;> first | exact .inl rfl | exact .inr rfl

/-- The arguments of a converted function are those of the call, or of the aggregate call, perhaps with the keys of the order after them. -/
theorem winCall_args {f : Fn} {t : Ty} {d : Bool} {n : String} {is : List OrderItem} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr}
    {order : List (Core.Expr × Dir)} {fn : WinFn} (h : winCall D f t d n is fr es order = .ok (fn, args)) :
    ∃ base, (base = es ∨ ∃ m a, aggCall D f t d m es = .ok a ∧ base = a.args) ∧ (args = base ∨ args = base ++ order.map (·.1)) := by
  rcases winCall_ok h with ⟨k, _, _, _, e⟩ | ⟨_, p, g, _, _, _, e⟩ | ⟨_, _, _, g, m, a, _, _, _, ha, e⟩
  · cases e; exact ⟨es, .inl rfl, .inl rfl⟩
  · obtain rfl : args = (posCall p es order g).2 := congrArg Prod.snd e
    exact ⟨es, .inl rfl, posCall_args ..⟩
  · obtain rfl : args = (frameCall a order g).2 := congrArg Prod.snd e
    exact ⟨a.args, .inr ⟨m, a, ha, rfl⟩, frameCall_args ..⟩

theorem winArgs_fine {f : Fn} {t : Ty} {d : Bool} {n : String} {is : List OrderItem} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr}
    {order : List (Core.Expr × Dir)} {fn : WinFn} (h : winCall D f t d n is fr es order = .ok (fn, args)) {ρ : Row} (hf : ∀ e ∈ args, Fine w.env ρo ρ e) :
    ∀ e ∈ es, Fine w.env ρo ρ e := by
  obtain ⟨base, h1, h2⟩ := winCall_args h
  have hb : ∀ e ∈ base, Fine w.env ρo ρ e := fun e he => hf e (by rcases h2 with rfl | rfl <;> simp [he])
  rcases h1 with rfl | ⟨m, a, ha, rfl⟩
  · exact hb
  · exact aggArgs_fine ha hb

/-! ## The choices of an engine, row by row -/

theorem _root_.Flowtract.GoogleSql.Core.AggFn.run_tag {w : World} {s : Site} {rows : List Row} (sh : Nat → Shuffle Row) (i : Nat) (a : AggFn) :
    a.run w s ((Shuffle.tagged sh).tag i) rows = a.run w s (sh i) rows := by cases a <;> rfl

/-- 意味: 1 回の呼び出しの結果。行ごとの値の並び、またはどれかの行のエラー。 -/
def Outcome (w : World) (s : Site) (sh : Shuffle Row) (fn : WinFn) (rows : List Row) (res : Except Err (List Value)) : Prop :=
  (∃ i < rows.length, ∃ e ∈ (fn.run w s sh rows i).errs, res = .error e) ∨
    ((∀ i < rows.length, (fn.run w s sh rows i).ok = true) ∧ res = .ok ((List.range rows.length).map fun i => (fn.run w s sh rows i).val))

/-- A function whose choices are made anew for every row: a result is one outcome for each row. -/
theorem outcome_iff {fn : WinFn} {rows : List Row} {n : Nat} (hn : rows.length = n)
    (glue : ∀ (S : Nat → Site) (C : Nat → Shuffle Row), (∀ i, (S i).node = node) →
      ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ ∀ i < n, fn.run w s sh rows i = fn.run w (S i) (C i) rows i) {res : Except Err (List Value)} :
    (∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ Outcome w s sh fn rows res) ↔
      ByPlace n (fun i r => ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ (fn.run w s sh rows i).Out r) res := by
  subst hn
  constructor
  · rintro ⟨s, sh, hs, ⟨i, hi, e, he, rfl⟩ | ⟨h1, rfl⟩⟩
    · exact .inr ⟨i, e, rfl, hi, s, sh, hs, .inl ⟨e, he, rfl⟩⟩
    · refine .inl ⟨_, rfl, by simp, fun i v hv => ?_⟩
      have hi : i < rows.length := by have := (List.getElem?_eq_some_iff.1 hv).1; simpa using this
      have : (fn.run w s sh rows i).val = v := by simpa [hi] using hv
      exact ⟨s, sh, hs, .inr ⟨h1 i hi, by rw [this]⟩⟩
  · rintro (⟨out, rfl, h1, h2⟩ | ⟨i, err, rfl, hi, s, sh, hs, h⟩)
    · have h3 : ∀ i, ∃ c : Site × Shuffle Row, c.1.node = node ∧ ∀ v, out[i]? = some v → (fn.run w c.1 c.2 rows i).Out (.ok v) := fun i => by
        cases hi : out[i]? with
        | none => exact ⟨(⟨node, []⟩, default), rfl, nofun⟩
        | some v => obtain ⟨s, sh, hs, h⟩ := h2 i v hi; exact ⟨(s, sh), hs, by rintro _ ⟨⟩; exact h⟩
      obtain ⟨s, sh, hs, h4⟩ := glue (fun i => (h3 i).choose.1) (fun i => (h3 i).choose.2) fun i => (h3 i).choose_spec.1
      have h5 : ∀ (i : Nat) (hi : i < rows.length), (fn.run w s sh rows i).ok = true ∧ (fn.run w s sh rows i).val = out[i]'(h1 ▸ hi) := fun i hi => by
        rw [h4 i hi]
        rcases (h3 i).choose_spec.2 _ (List.getElem?_eq_getElem (h1 ▸ hi)) with ⟨_, _, h⟩ | ⟨h, h'⟩
        · cases h
        · exact ⟨h, (Except.ok.inj h').symm⟩
      refine ⟨s, sh, hs, .inr ⟨fun i hi => (h5 i hi).1, congrArg _ (List.ext_getElem (by simp [h1]) fun i h h' => ?_)⟩⟩
      simp [(h5 i (h1 ▸ h)).2]
    · rcases h with ⟨e, he, h⟩ | ⟨_, h⟩
      · cases h; exact ⟨s, sh, hs, .inl ⟨i, hi, _, he, rfl⟩⟩
      · cases h

/-! ## The functions of the core, on the rows of a partition -/

section
variable {es : List Core.Expr} {order : List (Core.Expr × Dir)} {p : List Row}

theorem argsOn_length : (argsOn w ρo es p).length = p.length := List.length_map _

theorem argsOn_take {bs : List Core.Expr} : Core.winArgs es.length (argsOn w ρo (es ++ bs) p) = argsOn w ρo es p := by
  simp only [Core.winArgs, argsOn_eq, List.map_map]
  exact List.map_congr_left fun ρ _ => by simp

theorem argsOn_keys : KeysAt w ρo order p (Core.winKey es.length (argsOn w ρo (es ++ order.map (·.1)) p)) := fun j ρ hj => by
  simp only [Core.winKey, argsOn_eq, List.getElem?_map, hj, Option.map_some, Option.getD_some, List.map_append]
  rw [List.drop_left' (by simp)]
  simp [Core.rowOf, Core.exprsOf]

theorem argsOn_some {idx : List Nat} : idx.filterMap ((argsOn w ρo es p)[·]?) = argsOn w ρo es (idx.filterMap (p[·]?)) := by
  show _ = List.map _ _
  rw [List.map_filterMap]
  refine congrFun (congrArg List.filterMap (funext fun j => ?_)) idx
  simp [argsOn]

/-- LAG and LEAD of one argument, and ROW_NUMBER, are the functions of these names. -/
theorem posCall_run {f : PosFn} {g : Option Frame} (s : Site) (sh : Shuffle Row) {i : Nat} (hi : i < p.length) {K : Nat → List Value}
    (hK : KeysAt w ρo order p K) : ∃ K', KeysAt w ρo order p K' ∧
      (posCall f es order g).1.run w s sh (argsOn w ρo (posCall f es order g).2 p) i =
        f.run ((sh.tag i).free (argsOn w ρo es p)) (Core.spotOf (argsOn w ρo es p) (order.map (·.2)) K' g i) := by
  have cell : ∀ (a : Core.Expr) (j : Nat) (c : Nat) (s : Core.Spot), s.rows = argsOn w ρo [a] p →
      s.cell j c = if c = 0 then (((argsOn w ρo [a] p)[j]?).map (·.headD none)).getD none else none := fun a j c s e => by
    simp only [Core.Spot.cell, e, argsOn_eq, List.getElem?_map]
    cases p[j]? <;> cases c <;> simp
  have row : ∀ a : Core.Expr, ((argsOn w ρo [a] p)[i]?).getD [] = [valOf w.env ρo p[i] a] := fun a => by simp [argsOn_eq, hi]
  unfold posCall
  split
  · exact ⟨K, hK, by simp only [WinFn.run, PosFn.run, PosFn.fits, PosFn.number, ↓reduceIte, Core.spotOf]⟩
  · rename_i a
    refine ⟨K, hK, ?_⟩
    simp only [WinFn.run, PosFn.run, Core.spotOf, row, PosFn.fits, PosFn.number, PosFn.value, PosFn.target, List.length_singleton, Nat.le_refl, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_nil]
    congr 1
    by_cases h0 : i = 0
    · subst h0; rw [ite_eq_right (Nat.not_succ_le_zero 0)]; simp only [↓reduceIte]; rw [cell a _ _ _ rfl]; rfl
    · rw [ite_eq_right h0, ite_eq_left (show 1 ≤ i by omega)]; simp only; rw [cell a _ _ _ rfl]; rfl
  · rename_i a
    refine ⟨K, hK, ?_⟩
    simp only [WinFn.run, PosFn.run, Core.spotOf, row, PosFn.fits, PosFn.number, PosFn.value, PosFn.target, List.length_singleton, Nat.le_refl, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_nil, Bool.false_eq_true]
    congr 1
    by_cases h0 : i + 1 < (argsOn w ρo [a] p).length
    · rw [ite_eq_left h0]; simp only; rw [cell a _ _ _ rfl]; rfl
    · rw [ite_eq_right h0]; simp only; rw [cell a _ _ _ rfl, List.getElem?_eq_none (Nat.le_of_not_lt h0)]; rfl
  · exact ⟨_, argsOn_keys (es := es), by simp only [WinFn.run, argsOn_take]⟩

theorem rows_whole (dirs : List Dir) (K : Nat → List Value) (n i : Nat) {g : Frame} (h : g.lo = .free ∧ g.hi = .free) : g.rows dirs K n i = List.range n := by
  unfold Frame.rows Frame.from Frame.upto
  rw [h.1, h.2]; simp

theorem read_first {α : Type} {vals : List α} {n : Nat} (h : n ≤ vals.length) : (List.range n).filterMap (vals[·]?) = vals.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih (Nat.le_of_succ_le h), List.take_add_one]
    cases h' : vals[n]? <;> simp [h']

theorem rows_upto (dirs : List Dir) (K : Nat → List Value) {n i : Nat} (hi : i < n) : Frame.rows ⟨false, .free, .cur⟩ dirs K n i = List.range (i + 1) := by
  refine Lists.unique (p := (· < i + 1)) (lists_filter fun j => ?_) ⟨List.pairwise_lt_range, fun j => List.mem_range⟩
  simp only [Frame.from, Frame.upto, Bool.true_and, decide_eq_true_eq]; omega

theorem frameCall_run {a : AggCall} (ha : a.fn.external = false) {g : Frame} (s : Site) (sh : Shuffle Row) {i : Nat} (hi : i < p.length) {K : Nat → List Value}
    (hK : KeysAt w ρo order p K) : ∃ K', KeysAt w ρo order p K' ∧
      (frameCall a order g).1.run w s sh (argsOn w ρo (frameCall a order g).2 p) i =
        a.fn.run w s (sh.tag i) (argsOn w ρo a.args ((g.rows (order.map (·.2)) K' p.length i).filterMap (p[·]?))) := by
  unfold frameCall
  split
  · rename_i h
    refine ⟨K, hK, ?_⟩
    rw [rows_whole _ _ _ _ h, read_first (Nat.le_refl _), List.take_length]
    simp only [WinFn.run, ha, Bool.false_eq_true, ↓reduceIte]
  · split
    · rename_i h; obtain ⟨h1, rfl⟩ := h
      refine ⟨K, hK, ?_⟩
      rw [rows_upto _ _ hi, read_first hi, h1]
      simp only [WinFn.run, AggFn.run, argsOn, List.map_take]
    · refine ⟨_, argsOn_keys (es := a.args), ?_⟩
      simp only [WinFn.run, Core.frameOf, argsOn_take, argsOn_length, argsOn_some]
end

/-! ## A converted function -/

theorem posNames_agg : ∀ e ∈ posNames, aggNames.lookup e.1 = none := by decide

/-- No name is a numbering or navigation function and an aggregate function. -/
theorem posOf_agg {name : String} {t : Option Core.SqlType} {n : String} {p : PosFn} (h : t.bind (posOf name · n) = some p) : t.bind (aggOf name) = none := by
  cases t with
  | none => rfl
  | some t =>
    simp only [Option.bind_some, posOf, Option.bind_eq_some_iff] at h
    obtain ⟨f, h1, _⟩ := h
    simp only [Option.bind_some, aggOf, posNames_agg _ (lookup_pair h1), Option.bind_none]

theorem aggCall_known {f : Fn} {t : Ty} {d : Bool} {m : Option AggMods} {es : List Core.Expr} {c : AggCall} (h : aggCall D f t d m es = .ok c)
    (hk : D.extern? f.name f.sig.context = none) : c.fn.external = false := by
  rcases aggCall_ok h with ⟨k, h1, _⟩ | ⟨_, a, ha, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, a, rfl, rfl⟩ | ⟨_, _, _, a, rfl, rfl⟩⟩
  · rw [hk] at h1; cases h1
  · exact (aggOf_known ha : a.external = false)
  · exact aggOf_known ha
  · rfl
  · rfl

section
variable {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {is : List OrderItem} {fr : Option (String × Bound × Bound)} {es args : List Core.Expr}
  {order : List (Core.Expr × Dir)} {fn : WinFn} {part : List Asn} {p : List Row}

/-- The outcome of a function of a place, for one row. -/
theorem pos_row (h2 : orderExprs O cur is = .ok order) (hO : Sees O o ρo) (hr : Each (Reads cur) part p) {f' : PosFn} {g : Option Frame}
    (hk : D.extern? f.name f.sig.context = none) (hp : t.sql?.bind (posOf f.name · n) = some f') (hg : FrameRead is fr g) {i : Nat} (hi : i < part.length) {r : Res} :
    (∃ s, SpotAt o is part (argsOn w ρo es p) g i s ∧ (meaning D w node).pos f t n s r) ↔
      ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ ((posCall f' es order g).1.run w s sh (argsOn w ρo (posCall f' es order g).2 p) i).Out r := by
  have hl := Each.length hr
  have hi' : i < p.length := hl ▸ hi
  have hK0 : KeysAt w ρo order p fun j => Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) ((p[j]?).getD []) := fun j ρ h => by simp [h]
  have hv : (argsOn w ρo es p).length = part.length := by rw [argsOn_length, hl]
  simp only [meaning, hk, true_and, hp, Option.some.injEq]
  constructor
  · rintro ⟨s, h3, _, v, rfl, h4⟩
    obtain ⟨K', hK', e⟩ := posCall_run (w := w) (ρo := ρo) (es := es) (f := f') (g := g) ⟨node, []⟩ (Shuffle.tagged fun _ => { (default : Shuffle Row) with free := fun _ => v }) hi' hK0
    refine ⟨⟨node, []⟩, Shuffle.tagged fun _ => { (default : Shuffle Row) with free := fun _ => v }, rfl, ?_⟩
    rw [e]
    obtain rfl := (spotAt_iff h2 hO hr hK' hg hi hv).1 h3
    exact h4
  · rintro ⟨s, sh, _, h4⟩
    obtain ⟨K', hK', e⟩ := posCall_run (w := w) (ρo := ρo) (es := es) (f := f') (g := g) s sh hi' hK0
    rw [e] at h4
    exact ⟨_, (spotAt_iff h2 hO hr hK' hg hi hv).2 rfl, _, _, rfl, h4⟩

/-- The outcome of an aggregate function over a frame, for one row. -/
theorem frame_row (h2 : orderExprs O cur is = .ok order) (hO : Sees O o ρo) (hr : Each (Reads cur) part p) {fr' : String × Bound × Bound} {g : Frame} {m : Option AggMods} {a : AggCall}
    (hk : D.extern? f.name f.sig.context = none) (hg : windowFrame is fr' = some g) (hm : aggMods f es.length d n none [] none = .ok m) (ha : aggCall D f t d m es = .ok a)
    (hf : ∀ ρ ∈ p, ∀ e ∈ a.args, (e.eval w.env ρo.full ρ.full).ok = true) {i : Nat} (hi : i < part.length) {r : Res} :
    (∃ (idx : List Nat) (used : List (List Value)), Lists idx (InFrame o is part g i) ∧ ReadBy d n (idx.filterMap ((argsOn w ρo es p)[·]?)) used ∧ (meaning D w node).agg f t used r) ↔
      ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ ((frameCall a order g).1.run w s sh (argsOn w ρo (frameCall a order g).2 p) i).Out r := by
  have hl := Each.length hr
  have hi' : i < p.length := hl ▸ hi
  have hx := aggCall_known ha hk
  have hK0 : KeysAt w ρo order p fun j => Core.rowOf (Core.exprsOf w.env ρo.full (order.map (·.1))) ((p[j]?).getD []) := fun j ρ h => by simp [h]
  have hfr : ∀ idx : List Nat, ∀ ρ ∈ idx.filterMap (p[·]?), ∀ e ∈ a.args, (e.eval w.env ρo.full ρ.full).ok = true := fun idx ρ hρ => by
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hρ; exact hf ρ (List.mem_of_getElem? hj)
  constructor
  · rintro ⟨idx, used, h3, h4, h5⟩
    rw [argsOn_some] at h4
    obtain ⟨s, sh, hs, h6⟩ := (call_iff_by hm ha (hfr idx)).1 ⟨used, h4, h5⟩
    obtain ⟨K', hK', e⟩ := frameCall_run (w := w) (ρo := ρo) (order := order) hx (g := g) s (Shuffle.tagged fun _ => sh) hi' hK0
    refine ⟨s, Shuffle.tagged fun _ => sh, hs, ?_⟩
    rw [e, AggFn.run_tag, ← hl]
    obtain rfl := (inFrame_iff h2 hO hr hK' hg hi).1 h3
    exact h6
  · rintro ⟨s, sh, hs, h6⟩
    obtain ⟨K', hK', e⟩ := frameCall_run (w := w) (ρo := ρo) (order := order) hx (g := g) s sh hi' hK0
    rw [e] at h6
    obtain ⟨used, h4, h5⟩ := (call_iff_by hm ha (hfr _)).2 ⟨s, _, hs, h6⟩
    exact ⟨_, used, (inFrame_iff h2 hO hr hK' hg hi).2 (by rw [hl]), by rw [argsOn_some]; exact h4, h5⟩

theorem posCall_glue {f' : PosFn} {g : Option Frame} (S : Nat → Site) (C : Nat → Shuffle Row) (hS : ∀ i, (S i).node = node) (rows : List Row) :
    ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ ∀ i, (posCall f' es order g).1.run w s sh rows i = (posCall f' es order g).1.run w (S i) (C i) rows i := by
  refine ⟨S 0, Shuffle.tagged fun i => (C i).tag i, hS 0, fun i => ?_⟩
  unfold posCall; split <;> rfl

theorem frameCall_glue {a : AggCall} (ha : a.fn.external = false) {g : Frame} (S : Nat → Site) (C : Nat → Shuffle Row) (hS : ∀ i, (S i).node = node) (rows : List Row) :
    ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ ∀ i, (frameCall a order g).1.run w s sh rows i = (frameCall a order g).1.run w (S i) (C i) rows i := by
  refine ⟨S 0, Shuffle.tagged fun i => (C i).tag i, hS 0, fun i => ?_⟩
  unfold frameCall
  (repeat' split)
  · simp only [WinFn.run, ha, Bool.false_eq_true, ↓reduceIte]
    rw [AggFn.run_tag]; exact AggFn.run_world ha
  · rfl
  · simp only [WinFn.run]
    rw [AggFn.run_tag]; exact AggFn.run_world ha

/-- **What the tree gives, the converted function gives.** -/
theorem win_sound (h : winCall D f t d n is fr es order = .ok (fn, args)) (h2 : orderExprs O cur is = .ok order) (hO : Sees O o ρo) (hr : Each (Reads cur) part p)
    (hne : part ≠ []) (hf : ∀ ρ ∈ p, ∀ e ∈ args, (e.eval w.env ρo.full ρ.full).ok = true) {res : Except Err (List Value)}
    (hv : WinVal (meaning D w node) o is (.mk f t as d n fr) part (argsOn w ρo es p) res) :
    ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ Outcome w s sh fn (argsOn w ρo args p) res := by
  have hn : 0 < part.length := List.length_pos_iff.2 hne
  have hl : ∀ es, (argsOn w ρo es p).length = part.length := fun _ => by rw [argsOn_length, Each.length hr]
  have hvw : ∀ {res}, (meaning D w node).win f t (argsOn w ρo es p) res → ∃ c, D.extern? f.name f.sig.context = some c := fun ⟨_, _, _, _, ⟨c, h, _⟩, _⟩ => ⟨c, h⟩
  rcases winCall_ok h with ⟨k, hk, rfl, rfl, e⟩ | ⟨hk, f', g, hp, rfl, hg, e⟩ | ⟨hk, hp, fr', g, m, a, rfl, hg, hm, ha, e⟩
  · cases e
    rcases hv with ⟨_, _, s, sh, _, hs, ⟨c, hc, rfl⟩, h3⟩ | ⟨_, _, _, h3⟩ | ⟨_, _, h3, _⟩
    · rw [hk] at hc; cases hc; exact ⟨s, sh, hs, h3⟩
    · obtain ⟨_, _, _, _, h4, _⟩ := h3.some hn; rw [hk] at h4; cases h4
    · cases h3
  · obtain ⟨rfl, rfl⟩ : fn = (posCall f' es order g).1 ∧ args = (posCall f' es order g).2 := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    refine (outcome_iff (hl _) fun S C hS => ?_).2 ?_
    · obtain ⟨s, sh, h3, h4⟩ := posCall_glue (w := w) (es := es) (order := order) (f' := f') (g := g) S C hS (argsOn w ρo (posCall f' es order g).2 p)
      exact ⟨s, sh, h3, fun i _ => h4 i⟩
    · rcases hv with ⟨_, _, h3⟩ | ⟨_, g', h3, h4⟩ | ⟨_, _, rfl, _, h3⟩
      · obtain ⟨c, hc⟩ := hvw h3; rw [hk] at hc; cases hc
      · obtain rfl : g' = g := by
          cases fr with
          | none => exact h3.trans hg.symm
          | some fr => obtain ⟨_, h5, rfl⟩ := h3; obtain ⟨_, h6, rfl⟩ := hg; rw [h5] at h6; exact h6
        exact h4.mono fun i hi r => (pos_row h2 hO hr hk hp hg hi).1
      · obtain ⟨_, _, _, _, _, _, h4⟩ := h3.some hn
        simp only [meaning, hk, posOf_agg hp] at h4
        obtain ⟨_, _, _, _, h4, _⟩ := h4; cases h4
  · obtain ⟨rfl, rfl⟩ : fn = (frameCall a order g).1 ∧ args = (frameCall a order g).2 := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    refine (outcome_iff (hl _) fun S C hS => ?_).2 ?_
    · obtain ⟨s, sh, h3, h4⟩ := frameCall_glue (w := w) (order := order) (aggCall_known ha hk) (g := g) S C hS (argsOn w ρo (frameCall a order g).2 p)
      exact ⟨s, sh, h3, fun i _ => h4 i⟩
    · rcases hv with ⟨_, h3, _⟩ | ⟨_, _, _, h3⟩ | ⟨_, g', h3, h4, h5⟩
      · cases h3
      · obtain ⟨_, _, _, _, _, _, _, h4, _⟩ := h3.some hn; rw [hp] at h4; cases h4
      · cases h3
        rw [hg] at h4; cases h4
        exact h5.mono fun i hi r => (frame_row h2 hO hr hk hg hm ha (fun ρ hρ e he => hf ρ hρ e (by rcases frameCall_args a order g with h | h <;> rw [h] <;> simp [he])) hi).1

/-- **What the converted function gives, the tree gives.** -/
theorem win_complete (h : winCall D f t d n is fr es order = .ok (fn, args)) (h2 : orderExprs O cur is = .ok order) (hO : Sees O o ρo) (hr : Each (Reads cur) part p)
    (hf : ∀ ρ ∈ p, ∀ e ∈ args, (e.eval w.env ρo.full ρ.full).ok = true) {res : Except Err (List Value)} {s : Site} {sh : Shuffle Row} (hs : s.node = node)
    (hv : Outcome w s sh fn (argsOn w ρo args p) res) : WinVal (meaning D w node) o is (.mk f t as d n fr) part (argsOn w ρo es p) res := by
  have hl : ∀ es, (argsOn w ρo es p).length = part.length := fun _ => by rw [argsOn_length, Each.length hr]
  rcases winCall_ok h with ⟨k, hk, rfl, rfl, e⟩ | ⟨hk, f', g, hp, rfl, hg, e⟩ | ⟨hk, hp, fr', g, m, a, rfl, hg, hm, ha, e⟩
  · cases e; exact .inl ⟨rfl, rfl, s, sh, _, hs, ⟨k, hk, rfl⟩, hv⟩
  · obtain ⟨rfl, rfl⟩ : fn = (posCall f' es order g).1 ∧ args = (posCall f' es order g).2 := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    refine .inr (.inl ⟨rfl, g, hg, ((outcome_iff (hl _) fun S C hS => ?_).1 ⟨s, sh, hs, hv⟩).mono fun i hi r => (pos_row h2 hO hr hk hp hg hi).2⟩)
    obtain ⟨s, sh, h3, h4⟩ := posCall_glue (w := w) (es := es) (order := order) (f' := f') (g := g) S C hS (argsOn w ρo (posCall f' es order g).2 p)
    exact ⟨s, sh, h3, fun i _ => h4 i⟩
  · obtain ⟨rfl, rfl⟩ : fn = (frameCall a order g).1 ∧ args = (frameCall a order g).2 := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    refine .inr (.inr ⟨fr', g, rfl, hg, ((outcome_iff (hl _) fun S C hS => ?_).1 ⟨s, sh, hs, hv⟩).mono fun i hi r =>
      (frame_row h2 hO hr hk hg hm ha (fun ρ hρ e he => hf ρ hρ e (by rcases frameCall_args a order g with h | h <;> rw [h] <;> simp [he])) hi).2⟩)
    obtain ⟨s, sh, h3, h4⟩ := frameCall_glue (w := w) (order := order) (aggCall_known ha hk) (g := g) S C hS (argsOn w ρo (frameCall a order g).2 p)
    exact ⟨s, sh, h3, fun i _ => h4 i⟩
end

end Flowtract.GoogleSql.Tree
