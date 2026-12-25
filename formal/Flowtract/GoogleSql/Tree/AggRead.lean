import Flowtract.GoogleSql.Tree.SimScan

/-!
# Flowtract.GoogleSql.Tree.AggRead — one aggregate call, in the tree and in the core

The tree says which argument rows a function reads (`ReadRows`); the core applies the modifiers of the call to the rows in the
order an engine chose (`AggMods.apply`). `readRows_iff` says that these are the same lists, and `call_iff` that a converted call has
exactly the results the tree permits, errors included.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Row Value AggFn AggCall AggMods EDen Each Shuffle Res)

variable {D : Decls} {w : World} {node : String} {ρo : Row}

/-! ## Rows a function reads -/

/-- Key lists of one length. -/
theorem keysLe_trans' : ∀ {ds : List Core.Dir} {a b c : List Value}, a.length = b.length → b.length = c.length →
    Core.keysLe ds a b = true → Core.keysLe ds b c = true → Core.keysLe ds a c = true
  | [], _, _, _, _, _, _, _ => by simp [Core.keysLe]
  | _ :: _, [], _, _, _, _, _, _ => by simp [Core.keysLe]
  | d :: ds, a :: as, b :: bs, c :: cs, h1, h2, h3, h4 => by
    simp only [Core.keysLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h3 h4 ⊢
    refine ⟨Core.keyLe_trans h3.1 h4.1, ?_⟩
    cases h : Core.keyLe d c a with
    | false => exact .inl rfl
    | true =>
      have h5 := h3.2.resolve_left (by rw [Core.keyLe_trans h4.1 h]; nofun)
      have h6 := h4.2.resolve_left (by rw [Core.keyLe_trans h h3.1]; nofun)
      exact .inr (keysLe_trans' (by simpa using h1) (by simpa using h2) h5 h6)

theorem keysBefore_iff : ∀ {is : List OrderItem} {ds : List Core.Dir}, Each (fun i d => dirOf i = .ok d) is ds → ∀ {a b : List Value},
    KeysBefore is a b ↔ Core.keysLe ds b a = false
  | [], [], _, _, _ => by simp [KeysBefore, Core.keysLe]
  | i :: is, d :: ds, h, [], _ => by simp [KeysBefore, Core.keysLe]
  | i :: is, d :: ds, h, _ :: _, [] => by simp [KeysBefore, Core.keysLe]
  | i :: is, d :: ds, h, a :: as, b :: bs => by
    simp only [KeysBefore, Core.keysLe, dirOf_ok h.1, keysBefore_iff h.2 (a := as) (b := bs)]
    cases Core.keyLe d a b <;> cases Core.keyLe d b a <;> simp

theorem extremal_eq {kind : String} {max : Bool} (h : havingOf (some kind) = .ok (some max)) (k : Nat) (rows : List Row) :
    Core.extremal max k rows = chosenRows (some kind) k rows := by
  have hk : (kind = "MAX" ∧ max = true) ∨ (kind = "MIN" ∧ max = false) := by
    simp only [havingOf] at h
    split at h
    · cases h; exact .inl ⟨‹_›, rfl⟩
    · split at h
      · cases h; exact .inr ⟨‹_›, rfl⟩
      · simp at h
  classical
  unfold Core.extremal chosenRows
  refine List.filter_congr fun r _ => ?_
  have hw : kind ≠ "WHERE" := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  rw [Bool.eq_iff_iff, ite_eq_right hw, decide_eq_true_iff, Bool.and_eq_true, List.all_eq_true]
  have none_le : ∀ v : Value, Core.Value.le none v = true := fun v => by
    cases v with
    | none => simp [Core.Value.le]
    | some d => cases d <;> simp [Core.Value.le, Core.Value.key]
  unfold Extreme
  constructor
  · rintro ⟨h1, h2⟩
    match hr : r[k]?, h1 with
    | some (some x), _ =>
      refine ⟨x, rfl, fun r' hr' y hy => ?_⟩
      have := h2 r' hr'
      rw [hr, hy] at this
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using this
  · rintro ⟨x, h1, h2⟩
    rw [h1]
    refine ⟨rfl, fun r' hr' => ?_⟩
    match hy : r'[k]? with
    | none => rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [none_le, Core.Value.isNaN]
    | some none => rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [none_le, Core.Value.isNaN]
    | some (some y) =>
      have := h2 r' hr' y hy
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using this

theorem havingOf_some {kind : String} {max : Bool} (h : havingOf (some kind) = .ok (some max)) : kind = "MAX" ∨ kind = "MIN" := by
  simp only [havingOf] at h
  split at h
  · exact .inl ‹_›
  · split at h
    · exact .inr ‹_›
    · simp at h

theorem havingOf_none {hv : Option String} (h : havingOf hv = .ok none) : hv = none := by
  cases hv with
  | none => rfl
  | some kind => simp only [havingOf] at h; (repeat' split at h) <;> simp at h

/-- The rows with the value of a row, as the tree and as the core choose them. -/
theorem rowsWith_eq (k : Nat) (x : Core.Datum) (rows : List Row) :
    rowsWith k x rows = rows.filter fun r' => Core.Value.le ((r'[k]?).getD none) (some x) && Core.Value.le (some x) ((r'[k]?).getD none) := by
  classical
  unfold rowsWith
  refine List.filter_congr fun r _ => ?_
  have le_none : Core.Value.le (some x) none = false := by cases x <;> simp [Core.Value.le, Core.Value.key]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true]
  match r[k]? with
  | none | some none => simp [le_none]
  | some (some y) => simp

theorem kept_eq {hv : Option String} {max : Option Bool} (h : havingOf hv = .ok max) {m : AggMods} (hm : m.having = max) (rows : List Row) :
    m.kept rows = chosenRows hv m.args rows := by
  subst hm
  cases hv with
  | none =>
    have : m.having = none := by simpa [havingOf] using h.symm
    simp only [AggMods.kept, this, chosenRows]
  | some kind =>
    cases hh : m.having with
    | none => rw [hh] at h; simp only [havingOf] at h; (repeat' split at h) <;> simp at h
    | some b => rw [hh] at h; simp only [AggMods.kept, hh]; exact extremal_eq h _ _

theorem limitOf_iff {l : Option Expr} {n : Option Nat} (h : limitOf l = .ok n) {n' : Option Nat} : CountOf l n' ↔ n' = n := by
  cases l with
  | none => cases h; rfl
  | some e =>
    simp only [limitOf, bind_ok, Except.ok.injEq] at h
    obtain ⟨k, h, rfl⟩ := h
    unfold countOf at h
    split at h
    · split at h
      · cases h; simp only [CountOf]; exact ⟨fun h => h.2, fun h => ⟨‹_›, h⟩⟩
      · simp at h
    · simp at h

theorem cut_eq (d i : Bool) (n : Option Nat) (nulls : String) (h : i = decide (nulls = "IGNORE_NULLS")) (rows : List Row) :
    AggMods.cut d i n rows = match n with | none => once d (withoutNulls nulls rows) | some n => (once d (withoutNulls nulls rows)).take n := by
  subst h
  unfold AggMods.cut once withoutNulls
  by_cases e : nulls = "IGNORE_NULLS" <;> cases n <;> simp [e]

theorem ignoreOf_ok {f : Fn} {nulls : String} {i : Bool} (h : ignoreOf f nulls = .ok i) :
    i = decide (nulls = "IGNORE_NULLS") ∧ (nulls = "RESPECT_NULLS" → f.respectsNulls = true) := by
  unfold ignoreOf at h
  split at h
  · rename_i e; cases h
    rcases e with e | ⟨rfl, e⟩
    · constructor
      · refine (decide_eq_false ?_).symm; rintro rfl; revert e; decide
      · rintro rfl; simp [defaultNulls] at e
    · exact ⟨rfl, fun _ => e⟩
  · split at h
    · rename_i e; cases h; subst e; exact ⟨rfl, nofun⟩
    · simp at h

theorem havingOf_ok {hv : Option String} {max : Option Bool} (h : havingOf hv = .ok max) :
    (∀ kind, hv = some kind → kind = "MAX" ∨ kind = "MIN" ∨ kind = "WHERE") ∧ max.isSome = hv.isSome := by
  cases hv with
  | none => cases h; exact ⟨nofun, rfl⟩
  | some kind =>
    simp only [havingOf] at h
    split at h
    · cases h; exact ⟨fun _ e => by cases e; exact .inl ‹_›, rfl⟩
    · split at h
      · cases h; exact ⟨fun _ e => by cases e; exact .inr (.inl ‹_›), rfl⟩
      · simp at h

theorem Each.nil_right {α β : Type} {R : α → β → Prop} {l : List α} (h : Each R l []) : l = [] := by
  cases l with | nil => rfl | cons => exact h.elim

theorem cut_plain (d : Bool) (rows : List Row) : AggMods.cut d false none rows = once d rows := by cases d <;> rfl

theorem sortBy_true : ∀ rows : List Row, Core.sortBy (fun _ _ => true) rows = rows
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by rw [Core.sortBy, sortBy_true (b :: l)]; rfl

/-- Without a modifier other than DISTINCT, the rows as they come. -/
theorem apply_plain {k : Nat} {d : Bool} {rows : List Row} (h : ∀ r ∈ rows, r.length = k) : AggMods.apply { args := k, distinct := d } rows = once d rows := by
  unfold AggMods.apply AggMods.arranged AggMods.kept
  simp only [Core.keysLe, sortBy_true, cut_plain]
  congr 1
  conv => rhs; rw [← List.map_id rows]
  exact List.map_congr_left fun r hr => by rw [← h r hr]; exact List.take_length

theorem ReadFrom.mem {f : Fn} {hv : Option String} {k : Nat} {rows rows' : List Row} (h : ReadFrom f hv k rows rows') {r : Row} (hr : r ∈ rows') : r ∈ rows :=
  h.elim (·.mem_iff.1 hr) fun h => (List.mem_filter.1 (h.2.2.mem_iff.1 hr)).1

/-- Any order of the rows read. -/
theorem ReadFrom.sorted {f : Fn} {hv : Option String} {k : Nat} {rows a b : List Row} (hp : a.Perm b) (h : ReadFrom f hv k rows b) : ReadFrom f hv k rows a :=
  h.imp hp.trans fun h => ⟨h.1, h.2.1, hp.trans h.2.2⟩

/-- Any order of the rows of the group. -/
theorem ReadFrom.group {f : Fn} {hv : Option String} {k : Nat} {rows rows' a : List Row} (h : ReadFrom f hv k rows a) (hp : rows.Perm rows') : ReadFrom f hv k rows' a :=
  h.imp (·.trans hp) fun h => ⟨h.1, h.2.1, h.2.2.trans (hp.filter _)⟩

/-- The table has no other name for `ANY_VALUE`. -/
theorem aggOf_anyValue {name : String} {t : Core.SqlType} : aggOf name t = some .anyValue ↔ name = anyValueName := by
  constructor
  · intro h
    simp only [aggOf, Option.bind_eq_some_iff] at h
    obtain ⟨g, h1, h2⟩ := h
    have key : ∀ e ∈ aggNames, ∀ t : Core.SqlType, e.2 t = some .anyValue → e.1 = anyValueName := by
      simp only [aggNames, List.forall_mem_cons]
      refine_lift ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩
      all_goals
        intro t h
        try dsimp only [sumOf, avgOf, extremeOf, textJoinOf] at h
        (repeat' split at h) <;> cases h <;> rfl
    exact key _ (lookup_pair h1) t h2
  · rintro rfl; rfl

/-- **The engine and the tree begin with the same rows.** -/
theorem given_from {f : Fn} {hv : Option String} {m : AggMods} {t : Core.SqlType} {a : AggFn} (ha : aggOf f.name t = some a) (hm : m.having.isSome = hv.isSome)
    {rows rows' : List Row} :
    ReadFrom f hv m.args rows rows' ↔ ∃ (r : List Row) (v : Value), r.Perm rows ∧ a.given m v r = rows' := by
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · refine ⟨rows', none, h, ?_⟩
      cases a <;> simp [Core.AggFn.given]
    · have : a = .anyValue := by
        have := (aggOf_anyValue (t := t)).2 h1; rw [ha] at this; cases this; rfl
      subst this
      refine ⟨rows' ++ rows.filter fun r => !((r.take m.args).headD none).isSome, Value.int 0, (h3.append_right _).trans (List.filter_append_perm _ _), ?_⟩
      have e1 : rows'.filter (fun r => ((r.take m.args).headD none).isSome) = rows' :=
        List.filter_eq_self.2 fun r hr => (List.mem_filter.1 (h3.mem_iff.1 hr)).2
      have e2 : (rows.filter fun r => !((r.take m.args).headD none).isSome).filter (fun r => ((r.take m.args).headD none).isSome) = [] :=
        List.filter_eq_nil_iff.2 fun r hr => by have := (List.mem_filter.1 hr).2; simpa using this
      simp only [Core.AggFn.given, hm, h2, Value.int, Option.isSome_some, Bool.and_self, ↓reduceIte, AggMods.present, List.filter_append, e1, e2, List.append_nil]
  · rintro ⟨r, v, h1, rfl⟩
    unfold Core.AggFn.given
    split
    · split
      · rename_i h
        simp only [Bool.and_eq_true, hm] at h
        exact .inr ⟨aggOf_anyValue.1 ha, h.1, h1.filter _⟩
      · exact .inl h1
    · exact .inl h1

/-- **The rows an aggregate function reads are those the modifiers of the core make, of the rows in some order.** -/
theorem readRows_iff {f : Fn} {width : Nat} {d : Bool} {n : String} {hv : Option String} {is : List OrderItem} {l : Option Expr} {m : Option AggMods}
    (h : aggMods f width d n hv is l = .ok m) :
    ∃ m0 : AggMods, (m = none → m0 = { args := width, distinct := d }) ∧ (∀ m', m = some m' → m0 = m') ∧ m0.having.isSome = hv.isSome ∧
      (∀ {rows used : List Row}, (∀ r ∈ rows, r.length = width) → (ReadRows f width d n hv is l rows used ↔ ∃ rows', ReadFrom f hv m0.args rows rows' ∧ used = m0.apply rows')) ∧
      ∀ {rows used : List Row}, (∀ r ∈ rows, r.length = width) → (ReadBefore f width d n hv is l rows used ↔ ∃ rows', ReadFrom f hv m0.args rows rows' ∧ used ∈ m0.tried rows') := by
  unfold aggMods at h
  simp only [bind_ok] at h
  obtain ⟨_, h1, max, h2, ds, h3, lim, h4, h⟩ := h
  have h1' := (ignoreOf_ok h1).2
  generalize hi : decide (nullsRead f n l = "IGNORE_NULLS") = i at h
  obtain ⟨hk, hs⟩ := havingOf_ok h2
  have hds := mapM_ok h3
  have key : ∀ (choose : List Row → List Row) {From : List Row → Prop} {used : List Row}, (∀ {a b : List Row}, a.Perm b → From b → From a) →
      (∀ {rows'}, From rows' → ∀ r ∈ rows', r.length = width) → (ReadOf choose From f width d n hv is l used ↔ ∃ rows', From rows' ∧ used = AggMods.cut d i lim
        ((choose (AggMods.arranged ⟨width - is.length - hv.toList.length, d, i, max, ds, lim⟩ rows')).map (·.take (width - is.length - hv.toList.length)))) := by
    intro choose From used hp hlen
    have hat : (⟨width - is.length - hv.toList.length, d, i, max, ds, lim⟩ : AggMods).keysAt = width - is.length - hv.toList.length + hv.toList.length := by
      unfold AggMods.keysAt; cases hv <;> cases max <;> first | rfl | cases hs
    have hle : ∀ a b : Row, ¬ KeysBefore is b a ↔ Core.keysLe ds a b = true := fun a b => by
      rw [keysBefore_iff hds]; simp
    simp only [cut_eq _ _ _ (nullsRead f n l) hi.symm]
    unfold ReadOf
    constructor
    · rintro ⟨rows', n', h5, -, -, h6, h7, h8⟩
      obtain rfl := (limitOf_iff h4).1 h5
      refine ⟨rows', h6, ?_⟩
      have : AggMods.arranged ⟨width - is.length - hv.toList.length, d, i, max, ds, n'⟩ rows' = rows' := by
        unfold AggMods.arranged; rw [hat]
        exact sortBy_id (h7.imp fun {a b} h => (hle _ _).1 h)
      rw [this, h8]; cases n' <;> rfl
    · rintro ⟨rows', h5, rfl⟩
      refine ⟨AggMods.arranged ⟨width - is.length - hv.toList.length, d, i, max, ds, lim⟩ rows', lim, (limitOf_iff h4).2 rfl, h1', hk,
        hp (Core.sortBy_perm _ _) h5, ?_, ?_⟩
      · unfold AggMods.arranged; rw [hat]
        exact (Core.sortBy_sorted (le := fun a b : Row => Core.keysLe ds (a.drop (width - is.length - hv.toList.length + hv.toList.length))
          (b.drop (width - is.length - hv.toList.length + hv.toList.length))) (fun r : Row => r.length = width) (fun _ _ => Core.keysLe_total _ _ _)
          (fun _ _ _ h h' h'' => keysLe_trans' (by simp [h, h']) (by simp [h', h''])) fun r hr => hlen h5 r hr).imp fun {a b} h => (hle _ _).2 h
      · cases lim <;> rfl
  refine ⟨⟨width - is.length - hv.toList.length, d, i, max, ds, lim⟩, ?_, ?_, hs, fun {rows used} hlen => ?_, fun {rows used} hlen => ?_⟩
  · rintro rfl
    split at h
    · rename_i e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain rfl := Each.nil_right hds
      cases hv with | none => rfl | some => cases hs
    · cases h
  · rintro m' rfl
    split at h
    · cases h
    · cases h; rfl
  · unfold ReadRows; rw [key _ ReadFrom.sorted fun h r hr => hlen r (h.mem hr)]
    simp only [AggMods.apply, kept_eq h2 (m := ⟨width - is.length - hv.toList.length, d, i, max, ds, lim⟩) rfl]
  · unfold ReadBefore
    have keyB : ∀ x : Core.Datum, _ := fun x => key (rowsWith (width - is.length - hv.toList.length) x) (From := fun rows' =>
        ReadFrom f hv (width - is.length - hv.toList.length) rows rows' ∧ ∃ r ∈ rows', r[width - is.length - hv.toList.length]? = some (some x)) (used := used)
      (fun hp h => ⟨ReadFrom.sorted hp h.1, h.2.imp fun r h => ⟨hp.mem_iff.2 h.1, h.2⟩⟩) (fun h r hr => hlen r (h.1.mem hr))
    simp only [keyB, rowsWith_eq]
    cases max with
    | none =>
      obtain rfl := havingOf_none h2
      simp [AggMods.tried]
    | some b =>
      cases hv with
      | none => cases hs
      | some kind =>
        have hk' : some kind = some "MAX" ∨ some kind = some "MIN" := (havingOf_some h2).imp (congrArg _) (congrArg _)
        simp only [AggMods.tried, Option.isSome_some, ↓reduceIte, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨-, x, h6, rows', ⟨hp, r, hr, h5⟩, rfl⟩
          exact ⟨rows', hp, r, ⟨hr, by rw [h5]; exact ⟨rfl, h6⟩⟩, by simp only [h5, Option.getD_some]⟩
        · rintro ⟨rows', hp, r, ⟨hr, h5, h6⟩, rfl⟩
          match e : r[width - is.length - (some kind).toList.length]?, h5 with
          | some (some x), _ => rw [e] at h6; exact ⟨hk', x, h6, rows', ⟨hp, r, hr, e⟩, by simp only [Option.getD_some]⟩

/-- The order in which the rows are given does not matter. -/
theorem ReadOf.imp {choose : List Row → List Row} {From From' : List Row → Prop} {f : Fn} {width : Nat} {d : Bool} {n : String} {hv : Option String}
    {is : List OrderItem} {l : Option Expr} {used : List Row} (hp : ∀ {r}, From r → From' r) (h : ReadOf choose From f width d n hv is l used) :
    ReadOf choose From' f width d n hv is l used := by
  obtain ⟨r, k, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, k, h1, h2, h3, hp h4, h5⟩

theorem ReadRows.perm {f : Fn} {width : Nat} {d : Bool} {n : String} {hv : Option String} {is : List OrderItem} {l : Option Expr} {rows rows' used : List Row}
    (hp : rows.Perm rows') (h : ReadRows f width d n hv is l rows used) : ReadRows f width d n hv is l rows' used :=
  ReadOf.imp (·.group hp) h

/-! ## A converted call -/

/-- How the conversion writes a call. `es` are the converted arguments, HAVING and the keys included. -/
theorem aggCall_ok {f : Fn} {t : Ty} {d : Bool} {m : Option AggMods} {es : List Core.Expr} {c : AggCall} (h : aggCall D f t d m es = .ok c) :
    (∃ k, D.extern? f.name f.sig = some k ∧ d = false ∧ m = none ∧ c = ⟨.ext k.callee [], es⟩) ∨
    (D.extern? f.name f.sig = none ∧ ∃ a, t.sql?.bind (aggOf f.name) = some a ∧
      ((∃ m', (m = some m' ∨ (m = none ∧ d = true ∧ m' = { args := es.length, distinct := true })) ∧ c = ⟨.of m' a, es⟩) ∨
        (m = none ∧ d = false ∧ c = ⟨a, es⟩) ∨
        (m = none ∧ a = .count ∧ d = true ∧ ∃ e, es = [e] ∧ c = ⟨.countDistinct, [e]⟩) ∨
        (m = none ∧ a = .lib .countIf ∧ d = false ∧ ∃ e, es = [e] ∧ c = ⟨.count, [.ite e (.lit .int64 (Value.int 1)) (.lit .int64 none)]⟩))) := by
  unfold aggCall at h
  split at h
  · simp at h
  · split at h
    · rename_i k hk
      split at h
      · split at h
        · cases h; exact .inl ⟨k, hk, rfl, rfl, rfl⟩
        · simp at h
      · simp at h
    · rename_i hk
      refine .inr ⟨hk, ?_⟩
      split at h
      · simp at h
      · rename_i a ha
        refine ⟨a, ha, ?_⟩
        split at h
        · cases h; exact .inl ⟨_, .inl rfl, rfl⟩
        · split at h
          · cases h; exact .inr (.inr (.inl ⟨rfl, rfl, rfl, _, rfl, rfl⟩))
          · cases h; exact .inl ⟨_, .inr ⟨rfl, rfl, rfl⟩, rfl⟩
        · split at h
          · cases h; exact .inr (.inr (.inr ⟨rfl, rfl, rfl, _, rfl, rfl⟩))
          · cases h; exact .inr (.inl ⟨rfl, rfl, rfl⟩)

/-- The argument values of an aggregate function on the rows `g`. -/
abbrev argsOn (w : World) (ρo : Row) (es : List Core.Expr) (g : List Row) : List Row := g.map (Core.rowOf (Core.exprsOf w.env ρo.full es))

theorem argsOn_eq {es : List Core.Expr} {g : List Row} : argsOn w ρo es g = g.map fun ρ => es.map (valOf w.env ρo ρ) := by
  refine List.map_congr_left fun ρ _ => ?_
  simp [Core.rowOf, Core.exprsOf]

theorem ite_row {ρ : Row} {c a b : Core.Expr} (h : ((Core.Expr.ite c a b).eval w.env ρo.full ρ.full).ok = true) :
    (c.eval w.env ρo.full ρ.full).ok = true ∧
    valOf w.env ρo ρ (.ite c a b) = if (valOf w.env ρo ρ c).isTrue then valOf w.env ρo ρ a else valOf w.env ρo ρ b := by
  unfold valOf at *
  simp only [Core.Expr.eval, Core.EDen.ite] at h ⊢
  cases hok : (c.eval w.env ρo.full ρ.full).ok
  · rw [hok] at h; simp at h
  · cases hB : (c.eval w.env ρo.full ρ.full).val.isBoolish
    · rw [hok, hB] at h; simp at h
    · cases ht : (c.eval w.env ρo.full ρ.full).val.isTrue <;> exact ⟨rfl, by simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]⟩

theorem count_once {vs used : List Row} (h1 : used.Nodup) (h2 : ∀ r, r ∈ used ↔ r ∈ vs) (hl : ∀ r ∈ vs, r.length = 1) :
    (Core.nonNull (Core.firstCol used)).length = (Core.nonNull (Core.firstCol vs)).eraseDups.length := by
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ?_ (Core.nodup_eraseDups _ _ (Nat.le_refl _))).2 fun v => ?_)
  · refine List.Pairwise.filter _ ?_
    unfold Core.firstCol
    refine (List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {a b} ha hb hab e => hab ?_) h1))
    have ha := hl a ((h2 a).1 ha)
    have hb := hl b ((h2 b).1 hb)
    match a, b, ha, hb, e with
    | [_], [_], _, _, e => simpa using e
  · simp only [Core.nonNull, Core.firstCol, List.mem_eraseDups, List.mem_filter, List.mem_map, h2]

theorem nonNull_standard (rows : List Row) :
    Core.nonNull (Core.firstCol (rows.map Core.Row.standard)) = (Core.nonNull (Core.firstCol rows)).map Core.Value.standard := by
  have : ∀ r : Row, (Core.Row.standard r).headD none = Core.Value.standard (r.headD none) := fun r => by cases r <;> rfl
  simp only [Core.nonNull, Core.firstCol, List.map_map, List.filter_map, Function.comp_def, this, Core.Value.standard_isSome]

/-- COUNT of the rows left by DISTINCT is COUNT(DISTINCT …) of all rows. -/
theorem count_distinct {vs rows : List Row} (hp : rows.Perm vs) (hl : ∀ r ∈ vs, r.length = 1) :
    (Core.nonNull (Core.firstCol (Core.distinctRows rows))).length = ((Core.nonNull (Core.firstCol vs)).map Core.Value.standard).eraseDups.length := by
  rw [← nonNull_standard, ← count_once (used := (Core.distinctRows rows).map Core.Row.standard) (vs := vs.map Core.Row.standard), nonNull_standard, List.length_map]
  · rw [Core.distinctRows_standard _ _ (Nat.le_refl _)]; exact Core.nodup_eraseDups _ _ (Nat.le_refl _)
  · intro r; rw [Core.distinctRows_standard _ _ (Nat.le_refl _), List.mem_eraseDups]; exact (hp.map _).mem_iff
  · intro r hr; obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr; rw [Core.Row.standard, List.length_map]; exact hl r' hr'

theorem count_if {a : Core.Expr} : ∀ {g : List Row},
    (∀ ρ ∈ g, ((Core.Expr.ite a (.lit .int64 (Value.int 1)) (.lit .int64 none)).eval w.env ρo.full ρ.full).ok = true) →
    (Core.nonNull (Core.firstCol (argsOn w ρo [.ite a (.lit .int64 (Value.int 1)) (.lit .int64 none)] g))).length =
      ((argsOn w ρo [a] g).filter fun r => r.headD none = some (.bool true)).length
  | [], _ => rfl
  | ρ :: g, h => by
    have ih := count_if (g := g) fun ρ hρ => h ρ (.tail _ hρ)
    have h1 := (ite_row (h ρ (.head _))).2
    rw [argsOn_eq, argsOn_eq] at ih ⊢
    simp only [Core.firstCol, Core.nonNull, List.map_cons, List.map_nil, List.filter_cons, List.headD_cons, h1] at ih ⊢
    by_cases ht : (valOf w.env ρo ρ a).isTrue = true
    · have := Core.Value.isTrue_iff.1 ht
      simp only [↓reduceIte, this, decide_true, List.length_cons, ← ih]
      rfl
    · have : valOf w.env ρo ρ a ≠ some (.bool true) := fun e => ht (Core.Value.isTrue_iff.2 e)
      simp only [ht, ↓reduceIte, this, decide_false, Bool.false_eq_true, ← ih]
      rfl

/-- The rows as an engine ordered them give the same value again. -/
theorem AggFn.run_ran {s : Site} {rows : List Row} (a : AggFn) (ord : Shuffle Row) : a.run w s ord.still (ord.run rows) = a.run w s ord rows := by
  have h := ord.perm rows
  cases a <;> simp only [AggFn.run, Shuffle.still_run, Shuffle.still_free]
  case countStar => rw [h.length_eq]
  case count => exact congrArg _ ((Core.firstCol_perm h).filter _).length_eq
  case countDistinct => exact congrArg _ (Core.eraseDups_perm_length (((Core.firstCol_perm h).filter _).map _))
  case sum => exact Core.sumDen_perm (Core.firstCol_perm h)
  case arrayAgg | arrayAggBy => rw [h.isEmpty_eq]; rfl
  case of => rfl

theorem AggFn.run_of {s : Site} {rows : List Row} {a : AggFn} (h : a.external = false) (m : AggMods) (ord : Shuffle Row) {res : Res} :
    ((AggFn.of m a).run w s ord rows).Out res ↔ (a.run w s ord.still (m.apply (a.given m (ord.free []) (ord.run rows)))).Out res ∨
      ∃ g ∈ m.tried (a.given m (ord.free []) (ord.run rows)), ∃ e, res = .error e ∧ (a.run w s ord.still g).Out (.error e) := by
  simp only [AggFn.run, h, Bool.false_eq_true, ↓reduceIte, Core.EDen.Out, List.mem_append, List.mem_flatMap, Except.error.injEq]
  constructor
  · rintro (⟨e, h1 | ⟨g, hg, h1⟩, rfl⟩ | h1)
    · exact .inl (.inl ⟨e, h1, rfl⟩)
    · exact .inr ⟨g, hg, e, rfl, .inl ⟨e, h1, rfl⟩⟩
    · exact .inl (.inr h1)
  · rintro ((⟨e, h1, rfl⟩ | h1) | ⟨g, hg, e, rfl, ⟨e', h1, rfl⟩ | ⟨-, h1⟩⟩)
    · exact .inl ⟨e, .inl h1, rfl⟩
    · exact .inr h1
    · exact .inl ⟨e, .inr ⟨g, hg, h1⟩, rfl⟩
    · cases h1

/-- An engine can begin with any rows the tree lets the function read. -/
theorem AggFn.given_run {s : Site} {f : Fn} {hv : Option String} {m : AggMods} {t : Core.SqlType} {a : AggFn} (ha : aggOf f.name t = some a)
    (hm : m.having.isSome = hv.isSome) {rows rows' : List Row} (h : ReadFrom f hv m.args rows rows') (sh : Shuffle Row) :
    ∃ sh' : Shuffle Row, a.given m (sh'.free []) (sh'.run rows) = rows' ∧ ∀ l, a.run w s sh'.still l = a.run w s sh.still l := by
  obtain ⟨r, v, hr, rfl⟩ := (given_from ha hm).1 h
  by_cases ea : a = .anyValue
  · subst ea
    refine ⟨{ fixed sh r with free := fun _ => v }, ?_, fun _ => rfl⟩
    show AggFn.given m v ((fixed sh r).run _) .anyValue = _
    rw [fixed_run hr.symm]
  · have e : ∀ v' l, a.given m v' l = l := fun _ _ => by unfold Core.AggFn.given; split <;> first | exact absurd rfl ea | rfl
    exact ⟨fixed sh r, by rw [fixed_run hr.symm, e, e], fun _ => rfl⟩

/-- Without HAVING, the results are those of the function on the rows it reads. -/
theorem called_plain {M : Meaning} {f : Fn} {t : Ty} {width : Nat} {d : Bool} {n : String} {is : List OrderItem} {l : Option Expr} {rows : List Row} {res : Res} :
    Called M f t width d n none is l rows res ↔ ∃ used, ReadRows f width d n none is l rows used ∧ M.agg f t used res := by
  simp [Called, ReadBefore]

/-- The order in which the rows are given does not matter. -/
theorem Called.perm {M : Meaning} {f : Fn} {t : Ty} {width : Nat} {d : Bool} {n : String} {hv : Option String} {is : List OrderItem} {l : Option Expr}
    {rows rows' : List Row} {res : Res} (hp : rows.Perm rows') (h : Called M f t width d n hv is l rows res) : Called M f t width d n hv is l rows' res := by
  rcases h with ⟨used, h1, h2⟩ | ⟨used, e, he, ⟨h1, x, h3, h4⟩, h5⟩
  · exact .inl ⟨used, h1.perm hp, h2⟩
  · exact .inr ⟨used, e, he, ⟨h1, x, h3, h4.imp fun h => ⟨h.1.group hp, h.2⟩⟩, h5⟩

/-- **A converted call has the results the tree permits, and no others.** `g` are the rows of the group. -/
theorem call_iff {f : Fn} {t : Ty} {d : Bool} {n : String} {hv : Option String} {is : List OrderItem} {l : Option Expr} {m : Option AggMods}
    {es : List Core.Expr} {c : AggCall} (hm : aggMods f es.length d n hv is l = .ok m) (hc : aggCall D f t d m es = .ok c) {g : List Row}
    (hf : ∀ ρ ∈ g, ∀ e ∈ c.args, (e.eval w.env ρo.full ρ.full).ok = true) {res : Res} :
    Called (meaning D w node) f t es.length d n hv is l (argsOn w ρo es g) res ↔
      ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ (c.fn.run w s sh (argsOn w ρo c.args g)).Out res := by
  obtain ⟨m0, h1, h2, h4, h3, h3'⟩ := readRows_iff hm
  have hl : ∀ r ∈ argsOn w ρo es g, r.length = es.length := fun r hr => by
    rw [argsOn_eq] at hr; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; simp
  unfold Called
  simp only [h3 hl, h3' hl]
  have still : m = none → ∀ {rows' : List Row}, m0.tried rows' = [] := fun e => by rw [h1 e]; exact AggMods.tried_none rfl _
  have plain : m = none → ∀ {rows'}, rows'.Perm (argsOn w ρo es g) → m0.apply rows' = once d rows' := fun e rows' hp => by
    rw [h1 e]; exact apply_plain fun r hr => hl r (hp.mem_iff.1 hr)
  have bare : m = none → hv = none := fun e => by
    rw [h1 e] at h4; cases hv with | none => rfl | some => cases h4
  -- a function without a modifier
  have one : ∀ {a : AggFn} {rows : List Row},
      (∃ (s : Site) (sh : Shuffle Row) (rows' : List Row), rows'.Perm rows ∧ s.node = node ∧ (a.run w s sh.still rows').Out res) ↔
        ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ (a.run w s sh rows).Out res := fun {a rows} =>
    ⟨fun ⟨s, sh, rows', hp, hs, h⟩ => ⟨s, _, hs, by rw [Flowtract.GoogleSql.Tree.AggFn.run_fixed hp.symm a sh.still]; exact h⟩,
      fun ⟨s, sh, hs, h⟩ => ⟨s, sh, sh.run rows, sh.perm rows, hs, by rw [AggFn.run_ran]; exact h⟩⟩
  rcases aggCall_ok hc with ⟨k, hk, rfl, e, rfl⟩ | ⟨hk, a, ha, ⟨m', hm', rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl, x, rfl, rfl⟩ | ⟨e, rfl, rfl, x, rfl, rfl⟩⟩
  · obtain rfl := bare e
    simp only [still e, List.not_mem_nil, and_false, false_and, exists_false, or_false]
    simp only [meaning, hk, ReadFrom.bare]
    rw [← one]
    constructor
    · rintro ⟨_, ⟨rows', hp, rfl⟩, s, sh, hs, h⟩
      rw [plain e hp] at h; exact ⟨s, sh, rows', hp, hs, h⟩
    · rintro ⟨s, sh, rows', hp, hs, h⟩
      exact ⟨_, ⟨rows', hp, rfl⟩, s, sh, hs, by rw [plain e hp]; exact h⟩
  all_goals simp only [meaning, hk, ha, Option.some.injEq, exists_eq_left']
  · have e0 : m0 = m' := by
      rcases hm' with hm' | ⟨hm', rfl, rfl⟩
      · exact h2 _ hm'
      · exact h1 hm'
    subst e0
    simp only [AggFn.run_of (aggOf_known ha)]
    obtain ⟨_, -, ha'⟩ := Option.bind_eq_some_iff.1 ha
    constructor
    · rintro (⟨_, ⟨rows', hp, rfl⟩, s, sh, hs, h⟩ | ⟨used, e, rfl, ⟨rows', hp, hu⟩, s, sh, hs, h⟩)
      · obtain ⟨sh', e1, e2⟩ := AggFn.given_run (w := w) (s := s) ha' h4 hp sh
        exact ⟨s, sh', hs, .inl (by rw [e1, e2]; exact h)⟩
      · obtain ⟨sh', e1, e2⟩ := AggFn.given_run (w := w) (s := s) ha' h4 hp sh
        exact ⟨s, sh', hs, .inr ⟨used, by rw [e1]; exact hu, e, rfl, by rw [e2]; exact h⟩⟩
    · rintro ⟨s, sh, hs, h | ⟨used, hu, e, rfl, h⟩⟩
      · exact .inl ⟨_, ⟨_, (given_from ha' h4).2 ⟨_, _, sh.perm _, rfl⟩, rfl⟩, s, sh, hs, h⟩
      · exact .inr ⟨used, e, rfl, ⟨_, (given_from ha' h4).2 ⟨_, _, sh.perm _, rfl⟩, hu⟩, s, sh, hs, h⟩
  · obtain rfl := bare e
    simp only [still e, List.not_mem_nil, and_false, false_and, exists_false, or_false]
    simp only [ReadFrom.bare]
    rw [← one]
    constructor
    · rintro ⟨_, ⟨rows', hp, rfl⟩, s, sh, hs, h⟩
      rw [plain e hp] at h; exact ⟨s, sh, rows', hp, hs, h⟩
    · rintro ⟨s, sh, rows', hp, hs, h⟩
      exact ⟨_, ⟨rows', hp, rfl⟩, s, sh, hs, by rw [plain e hp]; exact h⟩
  · simp only [still e, List.not_mem_nil, and_false, exists_false, false_and, or_false]
    have key : ∀ {rows' : List Row}, rows'.Perm (argsOn w ρo [x] g) → ∀ (s : Site) (sh sh' : Shuffle Row),
        AggFn.run w s sh (Core.distinctRows rows') .count = AggFn.run w s sh' (argsOn w ρo [x] g) .countDistinct := fun {rows'} hp s sh sh' => by
      simp only [AggFn.run]
      rw [count_distinct hp hl]
    obtain rfl := bare e
    simp only [ReadFrom.bare]
    constructor
    · rintro ⟨_, ⟨rows', hp, rfl⟩, s, sh, hs, h⟩
      rw [plain e hp] at h; exact ⟨s, sh, hs, by rw [← key hp s sh.still]; exact h⟩
    · rintro ⟨s, sh, hs, h⟩
      exact ⟨_, ⟨_, .refl _, rfl⟩, s, sh, hs, by rw [plain e (.refl _)]; exact (key (.refl _) s sh.still sh).symm ▸ h⟩
  · simp only [still e, List.not_mem_nil, and_false, exists_false, false_and, or_false]
    have key : ∀ {rows' : List Row}, rows'.Perm (argsOn w ρo [x] g) → ∀ (s : Site) (sh sh' : Shuffle Row),
        AggFn.run w s sh.still rows' (.lib .countIf) =
          AggFn.run w s sh' (argsOn w ρo [.ite x (.lit .int64 (Value.int 1)) (.lit .int64 none)] g) .count := fun {rows'} hp s sh sh' => by
      simp only [AggFn.run, Shuffle.still_run]
      rw [count_if fun ρ hρ => hf ρ hρ _ (.head _), ← (hp.filter _).length_eq]
      rfl
    obtain rfl := bare e
    simp only [ReadFrom.bare]
    constructor
    · rintro ⟨_, ⟨rows', hp, rfl⟩, s, sh, hs, h⟩
      rw [plain e hp] at h; exact ⟨s, sh, hs, by rw [← key hp s sh]; exact h⟩
    · rintro ⟨s, sh, hs, h⟩
      exact ⟨_, ⟨_, .refl _, rfl⟩, s, sh, hs, by rw [plain e (.refl _)]; exact (key (.refl _) s sh sh).symm ▸ h⟩

/-! ## In a window -/

theorem nullsRead_plain {f : Fn} {n : String} : nullsRead f n none = n := by simp [nullsRead]

theorem readBy_iff {f : Fn} {k : Nat} {d : Bool} {n : String} {m : Option AggMods} (hm : aggMods f k d n none [] none = .ok m) {rows used : List Row}
    (hl : ∀ r ∈ rows, r.length = k) : ReadBy d n rows used ↔ ReadRows f k d n none [] none rows used := by
  unfold aggMods at hm
  simp only [bind_ok] at hm
  obtain ⟨i, h1, -⟩ := hm
  have hr := (ignoreOf_ok h1).2
  have same : ∀ {rows' : List Row}, rows'.Perm rows → rows'.map (·.take k) = rows' := fun {rows'} hp => by
    conv => rhs; rw [← List.map_id rows']
    exact List.map_congr_left fun r h => by rw [← hl r (hp.mem_iff.1 h)]; exact List.take_length
  unfold ReadBy ReadRows ReadOf
  constructor
  · rintro ⟨rows', hp, rfl⟩
    refine ⟨rows', none, rfl, hr, nofun, .inl hp, List.pairwise_of_forall fun _ _ h => h.elim, ?_⟩
    simp only [nullsRead_plain, chosenRows, List.length_nil, Option.toList_none, Nat.sub_zero, same hp]
  · rintro ⟨rows', n', h2, -, -, hp, -, h⟩
    obtain rfl : n' = none := h2
    replace hp := ReadFrom.bare.1 hp
    refine ⟨rows', hp, ?_⟩
    simpa only [nullsRead_plain, chosenRows, List.length_nil, Option.toList_none, Nat.sub_zero, same hp] using h

/-- The same for an aggregate function of a window, which reads the rows of a frame. -/
theorem call_iff_by {f : Fn} {t : Ty} {d : Bool} {n : String} {es : List Core.Expr} {m : Option AggMods} (hm : aggMods f es.length d n none [] none = .ok m) {c : AggCall}
    (hc : aggCall D f t d m es = .ok c) {g : List Row} (hf : ∀ ρ ∈ g, ∀ e ∈ c.args, (e.eval w.env ρo.full ρ.full).ok = true) {res : Res} :
    (∃ used, ReadBy d n (argsOn w ρo es g) used ∧ (meaning D w node).agg f t used res) ↔
      ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ (c.fn.run w s sh (argsOn w ρo c.args g)).Out res := by
  rw [← call_iff hm hc hf, called_plain]
  simp only [readBy_iff hm (rows := argsOn w ρo es g) fun r hr => by
    rw [argsOn_eq] at hr; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; simp]

end Flowtract.GoogleSql.Tree
