import Flowtract.GoogleSql.Core.Seen
import Flowtract.GoogleSql.Core.Merge.Rows
import Flowtract.GoogleSql.Core.ViewReads

/-!
# Flowtract.GoogleSql.Core.Evaluations — queries that may give other rows when they are computed again

A join gives every row of one side the same evaluation of the other. The documentation lets the engine evaluate a volatile subquery once per row. Where both evaluations
give the same rows, nothing is assumed. `Rel.looseIn` finds, from the form of the plan, the queries of which this is not known, for the columns that are read of them. What is steady,
is proved so (`Rel.steady_seen`): exact aggregates, also over a window or a frame of RANGE, RANK, a recursion of steady queries, a function whose contract promises equal results.
-/

namespace Flowtract.GoogleSql.Core

/-! ## The order of the values of a type tells them apart -/

theorem bytesKey_inj {a b : List UInt8} (h : bytesKey a = bytesKey b) : a = b := by
  have key : ∀ x y : UInt8, Char.ofNat x.toNat = Char.ofNat y.toNat → x = y := by
    intro x y e
    have hv : ∀ z : UInt8, (Char.ofNat z.toNat).toNat = z.toNat := fun z => by
      have h : z.toNat.isValidChar := .inl (Nat.lt_trans z.toNat_lt (by decide))
      unfold Char.ofNat
      rw [dite_eq_left h]
      rfl
    exact UInt8.toNat_inj.1 (by rw [← hv x, ← hv y, e])
  exact (List.map_inj_right key).1 (String.ofList_injective h)

/-- Among values of one of these types, those that are equal in the order are the same. -/
theorem Value.key_inj {t : SqlType} (ht : t.groupable = true) {a b : Value} (ha : a.HasType t) (hb : b.HasType t) (h : a.key = b.key) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · cases b <;> simp [Value.key] at h
  · cases a <;> simp [Value.key] at h
  replace ha := hasType_some.1 ha
  replace hb := hasType_some.1 hb
  cases t <;> simp only [SqlType.groupable, Bool.false_eq_true] at ht <;> cases a <;> simp only [Datum.HasType] at ha <;>
    cases b <;> simp only [Datum.HasType] at hb <;> simp only [Value.key, Prod.mk.injEq, true_and, and_true] at h
  case some.some.bool.bool.bool => split at h <;> split at h <;> simp_all
  case some.some.bytes.bytes.bytes => rw [bytesKey_inj h]
  case some.some.range.range.range r a b c d =>
    obtain ⟨h1, h2, -⟩ := ha
    obtain ⟨h3, h4, -⟩ := hb
    have low : ∀ r : RangeOf, -62135596800000000 ≤ r.min := by intro r; cases r <;> decide
    have high : ∀ r : RangeOf, r.max ≤ 253402300799999999 := by intro r; cases r <;> decide
    have l := low r
    have u := high r
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d <;>
      simp only [rangeKey, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true] at * <;>
      first
        | rfl
        | (exfalso; omega)
        | (obtain rfl : a = c := by omega
           first
             | rfl
             | (obtain rfl : b = d := by omega
                rfl))
        | (obtain rfl : b = d := by omega
           rfl)
  all_goals rw [h]

theorem Value.le_antisymm {t : SqlType} (ht : t.groupable = true) {a b : Value} (ha : a.HasType t) (hb : b.HasType t) (h : a.le b = true)
    (h' : b.le a = true) : a = b := by
  refine Value.key_inj ht ha hb ?_
  simp only [Value.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h h'
  have : a.key.2.2 ≤ b.key.2.2 → b.key.2.2 ≤ a.key.2.2 → a.key.2.2 = b.key.2.2 := Std.le_antisymm
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

/-- The least value does not depend on the order in which the values are read. -/
theorem extreme_perm {le : Value → Value → Bool} (total : ∀ a b, le a b = true ∨ le b a = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true) {vs vs' : List Value}
    (anti : ∀ a ∈ vs, ∀ b ∈ vs, le a b = true → le b a = true → a = b) (h : vs.Perm vs') : extreme le vs = extreme le vs' := by
  have sorted : ∀ l : List Value, (sortBy le l).Pairwise fun a b => le a b = true := fun l =>
    sortBy_sorted (fun _ => True) total (fun a b c _ _ _ => trans a b c) fun _ _ => trivial
  have hn : (nonNull vs).Perm (nonNull vs') := h.filter _
  unfold extreme
  refine congrArg (·.headD none) (List.Perm.eq_of_pairwise (le := fun a b => le a b = true)
    (fun a b ha hb => anti a (List.mem_filter.1 ((sortBy_perm _ _).mem_iff.1 ha)).1 b
      (h.mem_iff.2 (List.mem_filter.1 ((sortBy_perm _ _).mem_iff.1 hb)).1))
    (sorted _) (sorted _) ((sortBy_perm _ _).trans (hn.trans (sortBy_perm _ _).symm)))

/-! ## Two evaluations -/

/-- 意味: 計算し直しても、行を読む順序が変わっても、同じ値になると分かっている集計関数。MIN と MAX は、等しい値が 1 つに決まる型（FLOAT64 と INTERVAL 以外）のものである。
`HAVING MAX`、`HAVING MIN`、`IGNORE NULLS`、`ORDER BY` の付いたものは、付いていないときに限って、そうである。外部の集計関数は、契約が、同じ引数に同じ結果を約束するもの（`same`）である。 -/
def AggFn.steady (same : Callee → Bool) : AggFn → Bool
  | .min | .max | .lib .countIf | .lib (.exactSum _) | .lib (.exactAvg _) => true
  | .of m a => !m.distinct && m.limit.isNone && a.steady same
  | .ext f _ => same f
  | a => a.fixed

theorem sumMore_perm {t : SqlType} {rows rows' : List Row} (h : rows.Perm rows') : sumMore t rows = sumMore t rows' := by
  unfold sumMore
  by_cases hf : TotalFits t rows'
  · rw [ite_eq_left hf, ite_eq_left (hf.perm h)]
  · rw [ite_eq_right hf, ite_eq_right fun h' => hf (h'.perm h.symm)]

private theorem extremal_perm {b : Bool} {i : Nat} {rows rows' : List Row} (h : rows.Perm rows') : (extremal b i rows).Perm (extremal b i rows') := by
  unfold extremal
  exact (h.filter _).trans (.of_eq (List.filter_congr fun r _ => by rw [h.all_eq]))

private theorem apply_perm {m : AggMods} (hd : m.distinct = false) (hl : m.limit = none) {rows rows' : List Row} (h : rows.Perm rows') : (m.apply rows).Perm (m.apply rows') := by
  have ha : (m.arranged rows).Perm (m.arranged rows') := ((sortBy_perm _ _).trans h).trans (sortBy_perm _ _).symm
  have hk : (m.kept (m.arranged rows)).Perm (m.kept (m.arranged rows')) := by
    unfold AggMods.kept; split
    · exact extremal_perm ha
    · exact ha
  unfold AggMods.apply AggMods.cut
  simp only [hd, hl, Bool.false_eq_true, ↓reduceIte]
  split
  · exact (hk.map _).filter _
  · exact hk.map _

private theorem AggFn.steady_plain {D : Decls} {w : World} {s s' : Site} {ord ord' : Shuffle Row} {rows rows' : List Row} {a : AggFn} {same : Callee → Bool} {ts : List SqlType} {t : SqlType}
    (hno : ∀ m b, a ≠ .of m b) (hne : ∀ f k, a ≠ .ext f k) (ha : a.steady same = true) (ht : a.type? D ts = some t) (hr : ∀ r ∈ rows, r.Typed ts) (h : rows.Perm rows') : a.run w s ord rows = a.run w s' ord' rows' := by
  have two : (ord.run rows).Perm (ord'.run rows') := ((ord.perm _).trans h).trans (ord'.perm _).symm
  have best : ∀ {u : SqlType}, ts = [u] → u.groupable = true → ∀ a ∈ firstCol (ord.run rows), ∀ b ∈ firstCol (ord.run rows),
      a.le b = true → b.le a = true → a = b := by
    intro u hu hg a ha b hb
    subst hu
    have := firstCol_of_typed fun r hm => hr r ((ord.perm rows).mem_iff.1 hm)
    exact Value.le_antisymm hg (this a ha) (this b hb)
  have sums : ∀ f, sumParts f (datums (ord.run rows)) = sumParts f (datums (ord'.run rows')) := fun f => by
    simp only [sumParts, sum_perm' ((datums_perm two).map _)]
  unfold AggFn.steady at ha
  split at ha
  · simp only [AggFn.type?] at ht
    split at ht
    · split at ht
      · rename_i hg
        simp only [AggFn.run]
        rw [extreme_perm Value.le_total (fun _ _ _ => Value.le_trans) (best rfl hg) (firstCol_perm two)]
      · cases ht
    · cases ht
  · simp only [AggFn.type?] at ht
    split at ht
    · split at ht
      · rename_i hg
        simp only [AggFn.run]
        rw [extreme_perm (fun a b => (Value.le_total a b).symm) (fun _ _ _ h h' => Value.le_trans h' h)
          (fun a ha b hb h h' => best rfl hg a ha b hb h' h) (firstCol_perm two)]
      · cases ht
    · cases ht
  · simp only [AggFn.run, AggLib.entry, countIfEntry]
    rw [(two.filter _).length_eq]
  · simp only [AggFn.run, AggLib.entry, sumEntry, sumMore_perm two, sumValue, sums, (datums_perm two).isEmpty_eq]
  · simp only [AggFn.run, AggLib.entry, avgEntry, sumMore_perm two, avgValue, sums, (datums_perm two).isEmpty_eq, (datums_perm two).length_eq]
  · exact absurd rfl (hno _ _)
  · exact absurd rfl (hne _ _)
  · exact AggFn.fixed_run ha h

/-- 意味: `same` の相手の契約がどれも、同じ引数に同じ結果を約束していること。 -/
def Decls.SameFor (D : Decls) (same : Callee → Bool) : Prop := ∀ f, same f = true → ∃ c k, D.contract? f = some c ∧ c.same = some k

/-- Two calls in one node, with the same arguments up to what the contract looks at, give the same rows. -/
theorem Decls.SameFor.answers {D : Decls} {w : World} (hw : w.Conforms D.contracts) {f : Callee} {c : Contract} {k : Same} (h : D.contract? f = some c) (hk : c.same = some k)
    (ho : c.form.ordered = false) {s s' : Site} (hn : s.node = s'.node) {consts : Row} {rows rows' : List Row} (ha : c.TypedArgs ⟨consts, rows⟩) (hp : rows.Perm rows') {t t' : Table}
    (ht : w.ext s f ⟨consts, rows⟩ = .ok t) (ht' : w.ext s' f ⟨consts, rows'⟩ = .ok t') : t.Perm t' := by
  obtain ⟨hm, rfl⟩ := D.contract?_mem h
  have cover : k.scope.Covers s s' := by
    cases k.scope with
    | statement => exact hn
    | run => trivial
    | apart n => show s.node = n ↔ s'.node = n; rw [hn]
  have := (hw c hm).same k hk s s' ⟨consts, rows⟩ ⟨consts, rows'⟩ t t' cover ha ⟨ha.1, fun r hr => ha.2.1 r (hp.mem_iff.2 hr), fun h => hp.length_eq ▸ ha.2.2 h⟩
    (by simp only [Contract.Alike, ho, Bool.false_eq_true, ↓reduceIte, true_and]; exact hp.map _) ht ht'
  simpa only [Contract.SameResult, ho, Bool.false_eq_true, ↓reduceIte] using this

theorem AggFn.steady_run {D : Decls} {w : World} {s s' : Site} {ord ord' : Shuffle Row} {rows rows' : List Row} {a : AggFn} {same : Callee → Bool} {ts : List SqlType} {t : SqlType}
    (hw : w.Conforms D.contracts) (hs : D.SameFor same) (hn : s.node = s'.node) (ha : a.steady same = true) (ht : a.type? D ts = some t) (hr : ∀ r ∈ rows, r.Typed ts) (h : rows.Perm rows')
    (he : (a.run w s ord rows).errs = []) (he' : (a.run w s' ord' rows').errs = []) : (a.run w s ord rows).val = (a.run w s' ord' rows').val := by
  induction a generalizing ts ord ord' rows rows' with
  | of m a ih =>
    simp only [AggFn.steady, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at ha
    simp only [AggFn.type?] at ht
    split at ht
    · rename_i hm
      have given : ∀ {v : Value} {l : List Row}, a.given m v l = l := fun {v l} => by
        cases a <;> first | rfl | (simp [AggFn.steady, AggFn.fixed] at ha)
      simp only [AggFn.run, hm.2, Bool.false_eq_true, ↓reduceIte, given, List.append_eq_nil_iff] at he he' ⊢
      exact ih ha.2 ht (AggMods.apply_typed fun r hm => hr r ((ord.perm rows).mem_iff.1 hm)) (apply_perm ha.1.1 ha.1.2 (((ord.perm _).trans h).trans (ord'.perm _).symm)) he.1 he'.1
    · cases ht
  | ext f consts =>
    obtain ⟨c, k, hc, hk⟩ := hs f ha
    simp only [AggFn.type?, hc] at ht
    split at ht
    · rename_i hcs
      split at ht
      · rename_i ps r hform
        split at ht
        · rename_i hps
          subst hps
          have at_ : ∀ {o : Except Err Table}, (oneValue o).errs = [] → ∃ v, o = .ok [[v]] := fun {o} h => by
            unfold oneValue at h
            split at h
            · exact ⟨_, rfl⟩
            · cases h
            · cases h
          simp only [AggFn.run] at he he' ⊢
          obtain ⟨v, hv⟩ := at_ he
          obtain ⟨v', hv'⟩ := at_ he'
          have := Decls.SameFor.answers hw hc hk (by rw [hform]; rfl) hn ⟨hcs, fun r hm => by rw [hform]; exact hr r ((ord.perm rows).mem_iff.1 hm), by rw [hform]; nofun⟩
            (((ord.perm _).trans h).trans (ord'.perm _).symm) hv hv'
          rw [hv, hv', ← List.singleton_perm.1 this]
        · cases ht
      · cases ht
    · cases ht
  | _ => exact congrArg EDen.val (AggFn.steady_plain (same := same) (fun _ _ => nofun) (fun _ _ => nofun) ha ht hr h)

/-! ### Window functions -/

/-- 意味: 計算し直しても、同順位の行の並びが変わっても、同じ行に同じ値を付けると分かっているウィンドウ関数。区画の全体か、`RANGE` の範囲に対する `AggFn.steady` の集計と、
RANK、PERCENT_RANK、CUME_DIST である。 -/
def WinFn.steady (same : Callee → Bool) : WinFn → Bool
  | .whole a => a.steady same
  | .frame a _ fr _ => a.steady same && fr.range
  | .pos .rank _ _ _ | .pos .percentRank _ _ _ | .pos .cumeDist _ _ _ => true
  | _ => false

private theorem filterMap_same {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by simp only [List.filterMap_cons, h x (.head _), filterMap_same fun y hy => h y (.tail _ hy)]

private theorem range_filter {rows : List Row} {p : Row → Bool} {q : Nat → Bool} (h : ∀ j r, rows[j]? = some r → q j = p r) :
    ((List.range rows.length).filter q).length = (rows.filter p).length ∧
      ∀ {β : Type} (f : Row → β), (((List.range rows.length).filter q).filterMap fun j => (rows[j]?).map f) = (rows.filter p).map f := by
  have e : rows.zipIdx.filter (fun x => q x.2) = rows.zipIdx.filter fun x => p x.1 :=
    List.filter_congr fun x hx => h _ _ (List.mem_zipIdx_iff_getElem?.1 hx)
  have r2 : (List.range rows.length).filter q = (rows.zipIdx.filter fun x => p x.1).map (·.2) := by
    rw [← e, show (fun x : Row × Nat => q x.2) = q ∘ Prod.snd from rfl, ← List.filter_map]
    congr 1
    rw [List.zipIdx_map_snd, List.range_eq_range']
  have r1 : rows.filter p = (rows.zipIdx.filter fun x => p x.1).map (·.1) := by
    rw [show (fun x : Row × Nat => p x.1) = p ∘ Prod.fst from rfl, ← List.filter_map, List.zipIdx_map_fst]
  refine ⟨by rw [r2, r1, List.length_map, List.length_map], fun f => ?_⟩
  rw [r2, r1, List.map_map, List.filterMap_map, ← List.filterMap_eq_map]
  refine filterMap_same fun x hx => ?_
  simp only [Function.comp_apply, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hx).1, Option.map_some]

private theorem frame_range {n : Nat} {fr : Frame} (hf : fr.range = true) {dirs : List Dir} : ∃ p : Row → Row → Bool, ∀ (rows : List Row) (i : Nat) (r : Row), rows[i]? = some r →
    frameOf n fr dirs rows i = (rows.filter (p r)).map (·.take n) := by
  refine ⟨fun r r' => (match fr.lo with | .free => true | b => keysLe dirs (b.key dirs (r.drop n)) (r'.drop n)) &&
    (match fr.hi with | .free => true | b => keysLe dirs (r'.drop n) (b.key dirs (r.drop n))), fun rows i r hi => ?_⟩
  unfold frameOf Frame.rows
  have at_ : ∀ {j : Nat} {r : Row}, rows[j]? = some r → winKey n rows j = r.drop n := fun h => by simp [winKey, h]
  have := (range_filter (rows := rows) (p := fun r' => (match fr.lo with | .free => true | b => keysLe dirs (b.key dirs (r.drop n)) (r'.drop n)) &&
    (match fr.hi with | .free => true | b => keysLe dirs (r'.drop n) (b.key dirs (r.drop n)))) (q := fun j => fr.from dirs (winKey n rows) i j && fr.upto dirs (winKey n rows) i j)
    fun j r' hj => by
      simp only [Frame.from, Frame.upto, hf, at_ hi, at_ hj]
      cases fr.lo <;> cases fr.hi <;> rfl).2 fun r => r.take n
  rw [← this]
  refine filterMap_same fun j _ => ?_
  simp [winArgs]

private theorem count_same {rows rows' : List Row} (h : rows.Perm rows') {n : Nat} {i i' : Nat} {r : Row} (hi : rows[i]? = some r) (hi' : rows'[i']? = some r)
    (p : List Value → List Value → Bool) : ((List.range rows.length).filter fun j => p (winKey n rows i) (winKey n rows j)).length =
      ((List.range rows'.length).filter fun j => p (winKey n rows' i') (winKey n rows' j)).length := by
  have at_ : ∀ {rows : List Row} {j : Nat} {r : Row}, rows[j]? = some r → winKey n rows j = r.drop n := fun h => by simp [winKey, h]
  rw [(range_filter (p := fun r' => p (r.drop n) (r'.drop n)) fun j r' hj => by simp only [at_ hi, at_ hj]).1,
    (range_filter (p := fun r' => p (r.drop n) (r'.drop n)) fun j r' hj => by simp only [at_ hi', at_ hj]).1, (h.filter _).length_eq]

/-- 意味: `WinFn.steady` の関数は、区画の行がどう並んでいても、同じ行 `r` に同じ値を付ける。 -/
theorem WinFn.steady_run {D : Decls} {w : World} {s s' : Site} {ord ord' : Shuffle Row} {f : WinFn} {same : Callee → Bool} {ts : List SqlType} {t : SqlType}
    (hw : w.Conforms D.contracts) (hs : D.SameFor same) (hn : s.node = s'.node) (hf : f.steady same = true)
    (ht : f.type? D ts = some t) {rows rows' : List Row} (hr : ∀ r ∈ rows, r.Typed ts) (h : rows.Perm rows') {i i' : Nat} {r : Row} (hi : rows[i]? = some r)
    (hi' : rows'[i']? = some r)
    (he : (f.run w s ord rows i).errs = []) (he' : (f.run w s' ord' rows' i').errs = []) : (f.run w s ord rows i).val = (f.run w s' ord' rows' i').val := by
  cases f with
  | whole a => exact AggFn.steady_run (a := a) hw hs hn hf ht hr h he he'
  | frame a n fr dirs =>
    simp only [WinFn.steady, Bool.and_eq_true] at hf
    obtain ⟨p, hp⟩ := frame_range (n := n) hf.2 (dirs := dirs)
    simp only [WinFn.run, hp rows i r hi, hp rows' i' r hi'] at he he' ⊢
    refine AggFn.steady_run hw hs hn hf.1 (WinFn.frame_type ht).2.2 (fun x hx => ?_) ((h.filter _).map _) he he'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact AggMods.Row.Typed.take _ (hr y (List.mem_filter.1 hy).1)
  | pos f n fr dirs =>
    have hl : (winArgs n rows).length = (winArgs n rows').length := by simp [winArgs, h.length_eq]
    have hb : (spotOf (winArgs n rows) dirs (winKey n rows) fr i).before = (spotOf (winArgs n rows') dirs (winKey n rows') fr i').before := by
      simp only [spotOf, winArgs, List.length_map]; exact count_same h hi hi' fun a b => !keysLe dirs a b
    have hu : (spotOf (winArgs n rows) dirs (winKey n rows) fr i).upto = (spotOf (winArgs n rows') dirs (winKey n rows') fr i').upto := by
      simp only [spotOf, winArgs, List.length_map]; exact count_same h hi hi' fun a b => keysLe dirs b a
    cases f <;> simp only [WinFn.steady, Bool.false_eq_true] at hf
    · simp only [WinFn.run, PosFn.run, PosFn.fits, ↓reduceIte, PosFn.number, hb]
    · simp only [WinFn.run, PosFn.run, PosFn.fits, ↓reduceIte, PosFn.number, PosFn.value, EDen.pure, hb, show ∀ (x : List Row) k i, (spotOf x dirs k fr i).rows = x from fun _ _ _ => rfl, hl]
    · simp only [WinFn.run, PosFn.run, PosFn.fits, ↓reduceIte, PosFn.number, PosFn.value, EDen.pure, hu, show ∀ (x : List Row) k i, (spotOf x dirs k fr i).rows = x from fun _ _ _ => rfl, hl]
  | _ => simp [WinFn.steady] at hf

end Flowtract.GoogleSql.Core
