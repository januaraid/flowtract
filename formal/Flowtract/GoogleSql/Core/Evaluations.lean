import Flowtract.GoogleSql.Core.Exact
import Flowtract.GoogleSql.Core.Merge.Rows
import Flowtract.GoogleSql.Core.ViewReads

/-!
# Flowtract.GoogleSql.Core.Evaluations — items of a join that may give other rows when they are computed again

A join gives every row of one side the same evaluation of the other. The documentation lets the engine evaluate a volatile subquery once per row. Where both evaluations
give the same rows, nothing is assumed. `Rel.loose` finds, from the form of the plan, the queries of which this is not known; `Rel.shared` says for every operator of which inputs
several rows may read one row; `Rel.met` lists the places of a plan where both come together, and `Rel.crossed` says whether there is one.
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

/-- 意味: 計算し直しても、行を読む順序が変わっても、同じ値になると分かっている集計関数。MIN と MAX は、等しい値が 1 つに決まる型（FLOAT64 と INTERVAL 以外）のものである。 -/
def AggFn.steady : AggFn → Bool
  | .min | .max | .lib .countIf | .lib (.exactSum _) | .lib (.exactAvg _) => true
  | a => a.fixed

theorem sumMore_perm {t : SqlType} {rows rows' : List Row} (h : rows.Perm rows') : sumMore t rows = sumMore t rows' := by
  unfold sumMore
  by_cases hf : TotalFits t rows'
  · rw [ite_eq_left hf, ite_eq_left (hf.perm h)]
  · rw [ite_eq_right hf, ite_eq_right fun h' => hf (h'.perm h.symm)]

theorem AggFn.steady_run {D : Decls} {w : World} {s s' : Site} {ord ord' : Shuffle Row} {rows rows' : List Row} {a : AggFn} {ts : List SqlType} {t : SqlType}
    (ha : a.steady = true) (ht : a.type? D ts = some t) (hr : ∀ r ∈ rows, r.Typed ts) (h : rows.Perm rows') : a.run w s ord rows = a.run w s' ord' rows' := by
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
  · exact AggFn.fixed_run ha h

/-- 意味: 計算し直すと別の行になりうる問い合わせ。計算し直しても同じ行になることが、計画の形から分からないもののすべてである。順序や同順位で結果の変わりうる集計、
FLOAT64 の合計と平均、近似の集計、ウィンドウ関数、LIMIT、RAND などの新しい値、外部の処理を含むものが、そうである。`v` は、そうであるビューの名前。 -/
def Rel.loose (v : String → Bool) : Rel → Bool
  | .scan n => v n
  | .values .. => false
  | .filter _ q | .project _ q | .distinct q | .unnest _ _ q => q.loose v
  | .join _ _ _ _ l r | .union l r | .apply _ _ l r => l.loose v || r.loose v
  | .agg _ aggs q => !aggs.all (·.fn.steady) || q.loose v
  | _ => true

/-- 意味: 条件と、行ごとに計算したサブクエリの列を除いた、もとの問い合わせ。 -/
def Rel.base : Rel → Rel
  | .filter _ q | .apply _ _ _ q => q.base
  | q => q

/-- 意味: サブクエリ `q` が、外側の行の列を読まないこと。 -/
def Rel.closed (q : Rel) : Bool := q.outersAll fun _ => false

/-- 意味: 1 つの行を、いくつもの行が読む所の種類。結合、`UNNEST`、外側の行を読む式の中のサブクエリ、1 つの行にいくつもの行を答えうる外部の表関数。 -/
inductive Beside where
  | join
  | unnest
  | subquery
  | rows (f : Callee)
  deriving DecidableEq, Repr

/-- **The inputs of an operator of which several rows may read one row**, each together with something else: the partners of the row, the elements of an array, the rows of a
subquery, the answers of a function. Said of every constructor, without a default case; `Rel.shared_of` (Core.ReadSeveral) proves that no other input is read so.

What a subquery gave for the row (`Rel.base`) was computed again for that row and is not looked at. The rows a recursion found are a table when the next iteration reads them (query
syntax: "GoogleSQL only materializes the results of recursive CTEs").

意味: 演算の入力のうち、その 1 つの行を、いくつもの行が、それぞれ別のものと並べて読みうるもの。並べるものは、結合の相手の行、配列の要素、サブクエリの行、関数の答えの行である。行ごとに計算したサブクエリの列は除く。 -/
def Rel.shared : Rel → List (Beside × Rel)
  | .join _ _ _ _ l r => [(.join, l), (.join, r)]
  | .unnest _ _ q => [(.unnest, q.base)]
  | .apply _ _ sub q => if sub.closed then [] else [(.subquery, q.base)]
  | .rowwise f _ _ _ q => [(.rows f, q.base)]
  | .scan _ | .values .. | .filter _ _ | .project _ _ | .agg _ _ _ | .window _ _ _ _ _ | .union _ _ | .distinct _ | .limit _ _ _ | .call _ _ _ _
  | .table _ _ _ | .recur _ _ _ => []

/-- 意味: 計画の中の、1 つの行をいくつもの行が読む所のうち、読まれる側が `Rel.loose` であるもの。`v` は、`Rel.loose` であるビューの名前。ビューの中は含まない。 -/
def Rel.met (v : String → Bool) : Rel → List (Beside × Rel)
  | .scan _ | .values .. => []
  | .join k wl wr on l r => (Rel.join k wl wr on l r).shared.filter (·.2.loose v) ++ (l.met v ++ r.met v)
  | .unnest e o q => (Rel.unnest e o q).shared.filter (·.2.loose v) ++ q.met v
  | .apply k n sub q => (Rel.apply k n sub q).shared.filter (·.2.loose v) ++ (sub.met v ++ q.met v)
  | .rowwise f cs is n q => (Rel.rowwise f cs is n q).shared.filter (·.2.loose v) ++ q.met v
  | .union l r => l.met v ++ r.met v
  | .recur _ b st => b.met v ++ st.met fun n => !decide (n = workName) && v n
  | .filter _ q | .project _ q | .distinct q | .agg _ _ q | .window _ _ _ _ q | .limit _ _ q | .call _ _ _ q | .table _ _ q => q.met v

/-- **Whether a query that may give other rows is read so somewhere.** Not counted are a loose query that is the only item of its FROM and a subquery in an expression that reads
nothing of the row. Two reasons, one for each: beside a lone item there is no other row for which it could be computed again, so every row is read once; and the model already gives
such a subquery other choices for every row (`Rel.den`, `.apply`), so its value is computed again for the row, also where the rows behind it (an `UNNEST` of the value) then read it.

意味: 計画の中のどこかで、`Rel.loose` の問い合わせの 1 つの行を、いくつもの行が読みうること（`Rel.met` が空でないこと）。 -/
def Rel.crossed (v : String → Bool) (q : Rel) : Bool := !(q.met v).isEmpty

/-- 意味: 計画の中のすべての部分。計画そのものと、入力、サブクエリ、再帰の繰り返し、またその中のもの。 -/
def Rel.parts : Rel → List Rel
  | .scan n => [.scan n]
  | .values ts rows => [.values ts rows]
  | .join k wl wr on l r => .join k wl wr on l r :: (l.parts ++ r.parts)
  | .apply k n sub q => .apply k n sub q :: (sub.parts ++ q.parts)
  | .union l r => .union l r :: (l.parts ++ r.parts)
  | .recur d b st => .recur d b st :: (b.parts ++ st.parts)
  | .unnest e o q => .unnest e o q :: q.parts
  | .filter p q => .filter p q :: q.parts
  | .project es q => .project es q :: q.parts
  | .distinct q => .distinct q :: q.parts
  | .agg ks as q => .agg ks as q :: q.parts
  | .window ps os f as q => .window ps os f as q :: q.parts
  | .limit os n q => .limit os n q :: q.parts
  | .call f cs as q => .call f cs as q :: q.parts
  | .rowwise f cs is n q => .rowwise f cs is n q :: q.parts
  | .table f cs q => .table f cs q :: q.parts

section
variable {v : String → Bool}
private theorem none_met {α : Type} {a b : List α} : (!(a ++ b).isEmpty) = (!a.isEmpty || !b.isEmpty) := by cases a <;> simp
theorem crossed_join {k wl wr on l r} : (Rel.join k wl wr on l r).crossed v = ((l.loose v || r.loose v) || (l.crossed v || r.crossed v)) := by
  simp only [Rel.crossed, Rel.met, Rel.shared, List.filter]; cases l.loose v <;> cases r.loose v <;> simp [none_met]
theorem crossed_unnest {e o q} : (Rel.unnest e o q).crossed v = (q.base.loose v || q.crossed v) := by
  simp only [Rel.crossed, Rel.met, Rel.shared, List.filter]; cases q.base.loose v <;> simp
theorem crossed_apply {k n sub q} : (Rel.apply k n sub q).crossed v = ((!sub.closed && q.base.loose v) || (sub.crossed v || q.crossed v)) := by
  simp only [Rel.crossed, Rel.met, Rel.shared]; cases sub.closed <;> cases h : q.base.loose v <;> simp [List.filter, h, none_met]
theorem crossed_rowwise {f cs is n q} : (Rel.rowwise f cs is n q).crossed v = (q.base.loose v || q.crossed v) := by
  simp only [Rel.crossed, Rel.met, Rel.shared, List.filter]; cases q.base.loose v <;> simp
theorem crossed_union {l r} : (Rel.union l r).crossed v = (l.crossed v || r.crossed v) := by exact none_met
theorem crossed_recur {d b st} : (Rel.recur d b st).crossed v = (b.crossed v || st.crossed fun n => !decide (n = workName) && v n) := by
  exact none_met
end

theorem aggTypes?_mem {D : Decls} {os ts : List SqlType} : ∀ {aggs : List AggCall} {us : List SqlType}, aggTypes? D os ts aggs = some us →
    ∀ a ∈ aggs, ∃ as t, Expr.types? os ts a.args = some as ∧ a.fn.type? D as = some t
  | [], _, _, _, hm => nomatch hm
  | b :: aggs, us, h, a, hm => by
    simp only [aggTypes?] at h
    split at h
    · rename_i hb hr
      rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨as, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
        exact ⟨as, _, h1, h2⟩
      · exact aggTypes?_mem hr a hm
    · cases h

/-- As `Den.keptGroups_perm`, where what is known of the groups is that their rows are among the rows. -/
theorem Den.keptGroups_perm_of {γ : Type} {keys : List CellFn} {rows rows' : List Row} (h : rows.Perm rows') {f : Row × List Row → γ}
    (hf : ∀ k g g', (∀ r ∈ g, r ∈ rows) → g.Perm g' → f (k, g) = f (k, g')) : ((Den.keptGroups keys rows).map f).Perm ((Den.keptGroups keys rows').map f) := by
  unfold Den.keptGroups
  split
  · exact .of_eq (by simp only [List.map_cons, List.map_nil, hf _ _ _ (fun _ h => h) h])
  · unfold Den.groups Den.keysOf
    rw [List.map_map, List.map_map]
    refine ((@eraseDups_perm _ instBEqOfDecidableEq _ _ _ (h.map _)).map _).trans (.of_eq (List.map_congr_left fun k _ => ?_))
    exact hf _ _ _ (fun r hr => (List.mem_filter.1 hr).1) (h.filter _)

theorem Den.keptGroups_sub {keys : List CellFn} {rows : List Row} {x : Row × List Row} (hx : x ∈ Den.keptGroups keys rows) : ∀ r ∈ x.2, r ∈ rows := by
  unfold Den.keptGroups at hx
  split at hx
  · cases List.mem_singleton.1 hx; exact fun _ h => h
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact fun r hr => (List.mem_filter.1 hr).1

theorem Den.unnest_rows {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {e : Expr} {outer : Bool} {q : Rel}
    (h : ((Rel.unnest e outer q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) o.full).errs = [] ∧
      ((Rel.unnest e outer q).den w db ch s o.full).rows =
        (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) o.full).rows.flatMap (Den.unnestRow (e.eval w.env o.full) outer) := by
  have hg := Rel.den_good w db (.unnest e outer q) ch s o h
  simp only [Rel.den, Den.unnest, Den.settle_errs, List.append_eq_nil_iff] at h hg ⊢
  simp only [Den.settle_ok, Bool.and_eq_true] at hg
  exact ⟨h.1, by simp only [Den.settle_rows, hg.1, ↓reduceIte]⟩

/-- 意味: 計画 `sub` を、式の中のサブクエリとして行 `r` で評価して、エラーなしに得られうる値 `v`。 -/
private def Yields (w : World) (db : Database) (k : SubKind) (sub : Rel) (r : Row) (v : Value) : Prop :=
  ∃ ch s, (Den.subVal k (sub.den w db ch s r.full)).errs = [] ∧ v = (Den.subVal k (sub.den w db ch s r.full)).val

private theorem subVal_perm {k : SubKind} {d d' : Den} (ho : d.ok = true) (ho' : d'.ok = true) (h : d.rows.Perm d'.rows) :
    (Den.subVal k d).val = (Den.subVal k d').val := by
  unfold Den.subVal
  simp only [ho, ho', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases k with
  | «exists» => simp only [h.isEmpty_eq]
  | scalar =>
    rcases e : d.rows with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rw [e] at h; rw [List.nil_perm.1 h]
    · rw [e] at h; rw [← List.singleton_perm.1 h]
    · rw [e] at h
      have := h.length_eq
      rcases e' : d'.rows with _ | ⟨a', _ | ⟨b', l'⟩⟩ <;> rw [e'] at this <;> simp at this

/-- **Where nothing is loose, one evaluation and another give the same rows.** Both evaluations belong to one run: the environment and the tables are the same,
the choices of the engine are not.

題名: 計算し直すと別の行になりうると示されない問い合わせは、同じ実行の中で何度計算しても、順序のほかは同じ行になる

意味: エラーなしに計算できた 2 回の評価の行は、エンジンの選択 `ch` と `ch'` が何であっても、並べ替えると一致する。 -/
theorem Rel.steady_rows {D : Decls} {w : World} {db : Database} (hw : w.Conforms D.contracts) (hdb : D.Given db) :
    ∀ (q : Rel) {os ts : List SqlType}, (q.loose fun _ => false) = false → q.type? D os = some ts → ∀ (ch ch' : Choice) (s s' : Site) (o : Row), CellsTyped o.full os →
      (q.den w db ch s o.full).errs = [] → (q.den w db ch' s' o.full).errs = [] → (q.den w db ch s o.full).rows.Perm (q.den w db ch' s' o.full).rows
  | .scan n, _, _, _, ht, ch, ch', s, s', o, _, h, h' => by
    obtain ⟨t, hn, -⟩ := hdb n _ ht
    unfold Rel.den
    rw [hn]
    exact ((ch.here.order 0).perm _).trans ((ch'.here.order 0).perm _).symm
  | .values _ _, _, _, _, _, _, _, _, _, _, _, _, _ => .refl _
  | .filter p q, _, _, hq, ht, ch, ch', s, s', o, ho, h, h' => by
    simp only [Rel.type?] at ht
    split at ht
    · rename_i e
      obtain ⟨h1, h2⟩ := Rel.filter_rows h
      obtain ⟨h1', h2'⟩ := Rel.filter_rows h'
      rw [h2, h2']
      exact (Rel.steady_rows hw hdb q hq e _ _ _ _ _ ho h1 h1').filter _
    · cases ht
  | .project es q, _, _, hq, ht, ch, ch', s, s', o, ho, h, h' => by
    simp only [Rel.type?] at ht
    split at ht
    · rename_i e
      obtain ⟨h1, h2⟩ := Rel.project_rows h
      obtain ⟨h1', h2'⟩ := Rel.project_rows h'
      rw [h2, h2']
      exact (Rel.steady_rows hw hdb q hq e _ _ _ _ _ ho h1 h1').map _
    · cases ht
  | .distinct q, _, _, hq, ht, ch, ch', s, s', o, ho, h, h' => by
    simp only [Rel.type?] at ht
    split at ht
    · rename_i e
      exact eraseDups_perm (Rel.steady_rows hw hdb q hq e (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o ho h h')
    · cases ht
  | .unnest e outer q, _, _, hq, ht, ch, ch', s, s', o, ho, h, h' => by
    simp only [Rel.type?] at ht
    split at ht
    · rename_i e
      obtain ⟨h1, h2⟩ := Den.unnest_rows h
      obtain ⟨h1', h2'⟩ := Den.unnest_rows h'
      rw [h2, h2']
      exact (Rel.steady_rows hw hdb q hq e _ _ _ _ _ ho h1 h1').flatMap_right _
    · cases ht
  | .union l r, _, _, hq, ht, ch, ch', s, s', o, ho, h, h' => by
    simp only [Rel.loose, Bool.or_eq_false_iff] at hq
    simp only [Rel.type?] at ht
    split at ht
    · rename_i el er
      obtain ⟨h1, h2, h3⟩ := Rel.union_rows h
      obtain ⟨h1', h2', h3'⟩ := Rel.union_rows h'
      rw [h3, h3']
      exact (Rel.steady_rows hw hdb l hq.1 el _ _ _ _ _ ho h1 h1').append (Rel.steady_rows hw hdb r hq.2 er _ _ _ _ _ ho h2 h2')
    · cases ht
  | .join k wl wr on l r, _, _, hq, ht, ch, ch', s, s', o, ho, h, h' => by
    simp only [Rel.loose, Bool.or_eq_false_iff] at hq
    simp only [Rel.type?] at ht
    split at ht
    · rename_i el er
      have hg := Rel.den_good w db (.join k wl wr on l r) ch s o h
      have hg' := Rel.den_good w db (.join k wl wr on l r) ch' s' o h'
      simp only [Rel.den, Den.join, List.append_eq_nil_iff] at h h' hg hg' ⊢
      have pl := Rel.steady_rows hw hdb l hq.1 el _ _ _ _ _ ho h.1.1 h'.1.1
      have pr := Rel.steady_rows hw hdb r hq.2 er _ _ _ _ _ ho h.1.2 h'.1.2
      simp only [Den.settle_rows, hg, hg', ↓reduceIte]
      refine .append (.trans (pl.flatMap_right _) (Den.flatMap_perm fun a _ => Den.leftRows_perm (pr.filter _))) ?_
      split
      · refine .map _ (.trans (pr.filter _) (.of_eq (List.filter_congr fun b _ => ?_)))
        exact pl.all_eq
      · exact .refl _
    · cases ht
  | .agg keys aggs q, _, _, hq, ht, ch, ch', s, s', o, ho, h, h' => by
    simp only [Rel.loose, Bool.or_eq_false_iff, Bool.not_eq_false', List.all_eq_true] at hq
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      split at ht
      · rename_i ks us hk ha
        obtain ⟨h1, -, h2⟩ := Rel.agg_rows h
        obtain ⟨h1', -, h2'⟩ := Rel.agg_rows h'
        have rowsTyped := fun c t => (Den.typed_iff.1 (q.den_given hw hdb e c t ho)).1
        have run : ∀ a ∈ aggs, ∀ {t t' : Site} {ord ord' : Shuffle Row} {g g' : List Row}, (∀ r ∈ g, r.Typed ts) → g.Perm g' →
            a.fn.run w t ord (g.map (rowOf (exprsOf w.env o.full a.args))) = a.fn.run w t' ord' (g'.map (rowOf (exprsOf w.env o.full a.args))) := by
          intro a hm t t' ord ord' g g' hg hp
          obtain ⟨as, u, has, hu⟩ := aggTypes?_mem ha a hm
          refine AggFn.steady_run (hq.1 a hm) hu (fun r hr => ?_) (hp.map _)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
          exact rowOf_typed ho (hg x hx) has
        let vals (g : List Row) : List Value := aggs.map fun a =>
          (a.fn.run w s default (g.map (rowOf (exprsOf w.env o.full a.args)))).val
        have key : ∀ (c : Choice) (t : Site) i (g : List Row), (∀ r ∈ g, r.Typed ts) → ((aggSpec w aggs c t o.full).kept i g).map (·.val) = vals g := by
          intro c t i g hg
          simp only [Den.AggSpec.kept, aggSpec, List.map_map, vals]
          apply List.ext_getElem? ; intro j
          simp only [List.getElem?_map, List.getElem?_zipIdx]
          cases hj : aggs[j]? with
          | none => rfl
          | some a =>
            simp only [Option.map_some, Function.comp_apply]
            rw [run a (List.mem_of_getElem? hj) hg (.refl _)]
        have rows : ∀ (c : Choice) (t : Site) {gs : List (Row × List Row)}, (∀ x ∈ gs, ∀ r ∈ x.2, r.Typed ts) →
            (gs.zipIdx.map fun x => x.1.1 ++ ((aggSpec w aggs c t o.full).kept x.2 x.1.2).map (·.val)) = gs.map fun g => g.1 ++ vals g.2 := by
          intro c t gs hgs
          have := List.map_congr_left (l := gs.zipIdx) (f := fun x => x.1.1 ++ ((aggSpec w aggs c t o.full).kept x.2 x.1.2).map (·.val))
            (g := (fun g : Row × List Row => g.1 ++ vals g.2) ∘ Prod.fst) fun x hx => by
              simp only [Function.comp_apply, key c t x.2 x.1.2 (hgs x.1 (List.fst_mem_of_mem_zipIdx hx))]
          rw [this, ← List.map_map, List.zipIdx_map_fst]
        rw [h2, h2', rows ch s fun x hx r hr => rowsTyped _ _ r (Den.keptGroups_sub hx r hr),
          rows ch' s' fun x hx r hr => rowsTyped _ _ r (Den.keptGroups_sub hx r hr)]
        refine Den.keptGroups_perm_of (Rel.steady_rows hw hdb q hq.2 e _ _ _ _ _ ho h1 h1') fun k g g' hg hp => ?_
        simp only [vals]
        congr 1
        exact List.map_congr_left fun a hm => by rw [run a hm (fun r hr => rowsTyped _ _ r (hg r hr)) hp]
      · cases ht
    · cases ht
  | .apply k n sub q, _, _, hq, ht, ch, ch', s, s', o, ho, h, h' => by
    simp only [Rel.loose, Bool.or_eq_false_iff] at hq
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      have he : ∃ us, sub.type? D ts = some us := by
        split at ht
        · split at ht
          · exact ⟨_, ‹_›⟩
          · exact ⟨_, ‹_›⟩
          · cases ht
        · cases ht
      obtain ⟨us, he⟩ := he
      obtain ⟨h1, h2, h3⟩ := Rel.apply_rows h
      obtain ⟨h1', h2', h3'⟩ := Rel.apply_rows h'
      have one : ∀ r : Row, r.Typed ts → ∀ v v', Yields w db k sub r v → Yields w db k sub r v' → v = v' := by
        rintro r hr v v' ⟨c, t, hc, rfl⟩ ⟨c', t', hc', rfl⟩
        have e1 := subVal_errs hc
        have e2 := subVal_errs hc'
        exact subVal_perm (sub.den_good w db c t r e1) (sub.den_good w db c' t' r e2)
          (Rel.steady_rows hw hdb sub hq.1 he c c' t t' r (cellsTyped_full.2 hr) e1 e2)
      classical
      let G : Row → Value := fun r => if hv : ∃ v, Yields w db k sub r v then hv.choose else none
      have hG : ∀ r : Row, r.Typed ts → ∀ v, Yields w db k sub r v → v = G r := by
        intro r hr v hv
        have hx : ∃ v, Yields w db k sub r v := ⟨v, hv⟩
        simp only [G, hx, ↓reduceDIte]
        exact one r hr _ _ hv hx.choose_spec
      have rowsTyped := fun c t => (Den.typed_iff.1 (q.den_given hw hdb e c t ho)).1
      have flat : ∀ {L : List Row} {F : Row × Nat → Value}, (∀ r ∈ L, r.Typed ts) → (∀ x ∈ L.zipIdx, Yields w db k sub x.1 (F x)) →
          (L.zipIdx.map fun x => x.1 ++ [F x]) = L.map fun r => r ++ [G r] := by
        intro L F hL hF
        have := List.map_congr_left (l := L.zipIdx) (f := fun x => x.1 ++ [F x]) (g := (fun r : Row => r ++ [G r]) ∘ Prod.fst) fun x hx => by
          simp only [Function.comp_apply, hG x.1 (hL _ (List.fst_mem_of_mem_zipIdx hx)) _ (hF x hx)]
        rw [this, ← List.map_map, List.zipIdx_map_fst]
      rw [h3, h3', flat (rowsTyped _ _) fun x hx => ⟨_, _, h2 x hx, rfl⟩, flat (rowsTyped _ _) fun x hx => ⟨_, _, h2' x hx, rfl⟩]
      exact (Rel.steady_rows hw hdb q hq.2 e _ _ _ _ _ ho h1 h1').map _
    · cases ht
  | .window .., _, _, hq, _, _, _, _, _, _, _, _, _ | .limit .., _, _, hq, _, _, _, _, _, _, _, _, _ | .call .., _, _, hq, _, _, _, _, _, _, _, _, _
  | .rowwise .., _, _, hq, _, _, _, _, _, _, _, _, _ | .table .., _, _, hq, _, _, _, _, _, _, _, _, _
  | .recur .., _, _, hq, _, _, _, _, _, _, _, _, _ => by simp [Rel.loose] at hq

theorem Rel.self_parts (q : Rel) : q ∈ q.parts := by cases q <;> simp [Rel.parts]

theorem Rel.crossed_parts : ∀ {q : Rel}, (q.crossed fun _ => false) = false → ∀ p ∈ q.parts, ∀ x ∈ p.shared, (x.2.loose fun _ => false) = false
  | .scan _, _, p, hp, x, hx | .values .., _, p, hp, x, hx => by simp only [Rel.parts, List.mem_singleton] at hp; subst hp; cases hx
  | .join k wl wr on l r, h, p, hp, x, hx => by
    simp only [crossed_join, Bool.or_eq_false_iff] at h
    simp only [Rel.parts, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · simp only [Rel.shared, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h.1.1
      · exact h.1.2
    · exact Rel.crossed_parts h.2.1 p hp x hx
    · exact Rel.crossed_parts h.2.2 p hp x hx
  | .apply k n l r, h, p, hp, x, hx => by
    simp only [crossed_apply, Bool.or_eq_false_iff] at h
    simp only [Rel.parts, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · simp only [Rel.shared] at hx
      split at hx
      · cases hx
      · rename_i ha
        rw [List.mem_singleton.1 hx]
        simpa [ha] using h.1
    · exact Rel.crossed_parts h.2.1 p hp x hx
    · exact Rel.crossed_parts h.2.2 p hp x hx
  | .unnest e o q, h, p, hp, x, hx => by
    simp only [crossed_unnest, Bool.or_eq_false_iff] at h
    simp only [Rel.parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [List.mem_singleton.1 hx]; exact h.1
    · exact Rel.crossed_parts h.2 p hp x hx
  | .rowwise f cs is n q, h, p, hp, x, hx => by
    simp only [crossed_rowwise, Bool.or_eq_false_iff] at h
    simp only [Rel.parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [List.mem_singleton.1 hx]; exact h.1
    · exact Rel.crossed_parts h.2 p hp x hx
  | .union l r, h, p, hp, x, hx => by
    simp only [crossed_union, Bool.or_eq_false_iff] at h
    simp only [Rel.parts, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · cases hx
    · exact Rel.crossed_parts h.1 p hp x hx
    · exact Rel.crossed_parts h.2 p hp x hx
  | .recur d l r, h, p, hp, x, hx => by
    simp only [crossed_recur, Bool.or_eq_false_iff, Bool.and_false] at h
    simp only [Rel.parts, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · cases hx
    · exact Rel.crossed_parts h.1 p hp x hx
    · exact Rel.crossed_parts h.2 p hp x hx
  | .filter _ q, h, p, hp, x, hx | .project _ q, h, p, hp, x, hx | .distinct q, h, p, hp, x, hx | .agg _ _ q, h, p, hp, x, hx
  | .window _ _ _ _ q, h, p, hp, x, hx | .limit _ _ q, h, p, hp, x, hx | .call _ _ _ q, h, p, hp, x, hx | .table _ _ q, h, p, hp, x, hx => by
    simp only [Rel.parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hx
    · exact Rel.crossed_parts (q := q) h p hp x hx

/-! ## Views in their places -/

theorem Rel.loose_inline {w v : String → Bool} {m : String → Option Rel} (hv : ∀ n, v n = ((m n).map (·.loose w)).getD (w n)) :
    ∀ q : Rel, (q.inline m).loose w = q.loose v
  | .scan n => by
    show ((m n).getD (.scan n)).loose w = v n
    rw [hv n]; cases m n <;> rfl
  | .values .. | .window .. | .limit .. | .call .. | .rowwise .. | .table .. | .recur .. => rfl
  | .filter _ q | .project _ q | .distinct q | .unnest _ _ q => Rel.loose_inline hv q
  | .join _ _ _ _ l r | .union l r | .apply _ _ l r => by simp only [Rel.inline, Rel.loose, Rel.loose_inline hv l, Rel.loose_inline hv r]
  | .agg _ _ q => by simp only [Rel.inline, Rel.loose, Rel.loose_inline hv q]

theorem Rel.base_loose {v : String → Bool} : ∀ {q : Rel}, q.loose v = false → q.base.loose v = false
  | .filter _ q, h => Rel.base_loose (q := q) h
  | .apply _ _ _ q, h => by
    simp only [Rel.loose, Bool.or_eq_false_iff] at h
    exact Rel.base_loose (q := q) h.2
  | .scan _, h | .values .., h | .project .., h | .join .., h | .agg .., h | .window .., h | .unnest .., h | .union .., h | .distinct _, h | .limit .., h | .call .., h
  | .rowwise .., h | .table .., h | .recur .., h => h

theorem Rel.base_inline {w v : String → Bool} {m : String → Option Rel} (hv : ∀ n, v n = ((m n).map (·.loose w)).getD (w n)) :
    ∀ {q : Rel}, q.base.loose v = false → (q.inline m).base.loose w = false
  | .filter _ q, h => Rel.base_inline hv (q := q) h
  | .apply _ _ _ q, h => Rel.base_inline hv (q := q) h
  | .scan n, h => Rel.base_loose ((Rel.loose_inline hv (.scan n)).trans h)
  | .values .., h => (Rel.loose_inline hv (.values ..)).trans h
  | .project _ _, h | .join .., h | .agg .., h | .window .., h | .unnest .., h | .union .., h | .distinct _, h | .limit .., h | .call .., h
  | .rowwise .., h | .table .., h | .recur .., h => Rel.base_loose ((Rel.loose_inline hv _).trans h)

theorem Rel.outers_inline {p : Nat → Bool} : ∀ {m : String → Option Rel} (q : Rel), (∀ n r, m n = some r → r.outersAll p = true) → q.outersAll p = true →
    (q.inline m).outersAll p = true
  | m, .scan n, hm, _ => by
    show ((m n).getD (.scan n)).outersAll p = true
    cases h : m n with
    | none => rfl
    | some r => exact hm n r h
  | _, .values .., _, _ => rfl
  | _, .filter _ q, hm, h | _, .project _ q, hm, h | _, .unnest _ _ q, hm, h | _, .agg _ _ q, hm, h | _, .window _ _ _ _ q, hm, h | _, .limit _ _ q, hm, h
  | _, .call _ _ _ q, hm, h => by
    simp only [Rel.outersAll, Bool.and_eq_true, Rel.inline] at h ⊢
    exact ⟨h.1, Rel.outers_inline q hm h.2⟩
  | _, .distinct q, hm, h | _, .apply _ _ _ q, hm, h | _, .rowwise _ _ _ _ q, hm, h | _, .table _ _ q, hm, h => Rel.outers_inline q hm h
  | _, .join _ _ _ _ l r, hm, h => by
    simp only [Rel.outersAll, Bool.and_eq_true, Rel.inline] at h ⊢
    exact ⟨⟨h.1.1, Rel.outers_inline l hm h.1.2⟩, Rel.outers_inline r hm h.2⟩
  | _, .union l r, hm, h => by
    simp only [Rel.outersAll, Bool.and_eq_true, Rel.inline] at h ⊢
    exact ⟨Rel.outers_inline l hm h.1, Rel.outers_inline r hm h.2⟩
  | m, .recur _ l r, hm, h => by
    simp only [Rel.outersAll, Bool.and_eq_true, Rel.inline] at h ⊢
    refine ⟨Rel.outers_inline l hm h.1, Rel.outers_inline r (fun n x hx => ?_) h.2⟩
    by_cases hn : n = workName
    · simp [hn] at hx
    · exact hm n x (by simpa [hn] using hx)

/-- A plan with the views in their places is crossed only where the query is, or a view. `hc`: no view reads a row outside it. -/
theorem Rel.crossed_inline : ∀ {w v : String → Bool} {m : String → Option Rel} (q : Rel), (∀ n, v n = ((m n).map (·.loose w)).getD (w n)) →
    (∀ n r, m n = some r → r.crossed w = false) → (∀ n r, m n = some r → r.closed = true) → w workName = false → q.crossed v = false → (q.inline m).crossed w = false
  | w, v, m, .scan n, _, hm, _, _, _ => by
    show ((m n).getD (.scan n)).crossed w = false
    cases h : m n with
    | none => rfl
    | some r => exact hm n r h
  | _, _, _, .values .., _, _, _, _, _ => rfl
  | _, _, _, .join _ _ _ _ l r, hv, hm, hc, hw, h => by
    simp only [crossed_join, Bool.or_eq_false_iff] at h
    simp only [Rel.inline, crossed_join, Rel.loose_inline hv, h.1.1, h.1.2, Rel.crossed_inline l hv hm hc hw h.2.1, Rel.crossed_inline r hv hm hc hw h.2.2, Bool.or_self]
  | w, v, m, .apply _ _ l r, hv, hm, hc, hw, h => by
    simp only [crossed_apply, Bool.or_eq_false_iff] at h
    have h0 : (!(l.inline m).closed && (r.inline m).base.loose w) = false := by
      cases hl : l.closed with
      | true => rw [show (l.inline m).closed = true from Rel.outers_inline l hc hl]; rfl
      | false => rw [Rel.base_inline hv (by simpa [hl] using h.1), Bool.and_false]
    simp only [Rel.inline, crossed_apply, h0, Rel.crossed_inline l hv hm hc hw h.2.1, Rel.crossed_inline r hv hm hc hw h.2.2, Bool.or_self]
  | _, _, _, .unnest e _ q, hv, hm, hc, hw, h => by
    simp only [crossed_unnest, Bool.or_eq_false_iff] at h
    simp only [Rel.inline, crossed_unnest, Rel.base_inline hv h.1, Rel.crossed_inline q hv hm hc hw h.2, Bool.or_self]
  | _, _, _, .rowwise _ _ _ _ q, hv, hm, hc, hw, h => by
    simp only [crossed_rowwise, Bool.or_eq_false_iff] at h
    simp only [Rel.inline, crossed_rowwise, Rel.base_inline hv h.1, Rel.crossed_inline q hv hm hc hw h.2, Bool.or_self]
  | _, _, _, .union l r, hv, hm, hc, hw, h => by
    simp only [crossed_union, Bool.or_eq_false_iff] at h
    simp only [Rel.inline, crossed_union, Rel.crossed_inline l hv hm hc hw h.1, Rel.crossed_inline r hv hm hc hw h.2, Bool.or_self]
  | w, v, m, .recur _ b st, hv, hm, hc, hw, h => by
    simp only [crossed_recur, Bool.or_eq_false_iff] at h
    have e : (fun n => !decide (n = workName) && w n) = w := funext fun n => by by_cases hn : n = workName <;> simp [hn, hw]
    simp only [Rel.inline, crossed_recur, Rel.crossed_inline b hv hm hc hw h.1, Bool.false_or, e]
    refine Rel.crossed_inline st (fun n => ?_) (fun n r hr => ?_) (fun n r hr => ?_) hw h.2
    · by_cases hn : n = workName
      · simp [hn, hw]
      · simp [hn, hv n]
    · by_cases hn : n = workName
      · simp [hn] at hr
      · exact hm n r (by simpa [hn] using hr)
    · by_cases hn : n = workName
      · simp [hn] at hr
      · exact hc n r (by simpa [hn] using hr)
  | _, _, _, .filter _ q, hv, hm, hc, hw, h | _, _, _, .project _ q, hv, hm, hc, hw, h | _, _, _, .distinct q, hv, hm, hc, hw, h
  | _, _, _, .agg _ _ q, hv, hm, hc, hw, h | _, _, _, .window _ _ _ _ q, hv, hm, hc, hw, h
  | _, _, _, .limit _ _ q, hv, hm, hc, hw, h | _, _, _, .call _ _ _ q, hv, hm, hc, hw, h
  | _, _, _, .table _ _ q, hv, hm, hc, hw, h => Rel.crossed_inline q hv hm hc hw h

/-! ## Conditions at their places -/

theorem Rel.where_loose {v : String → Bool} (cs : List Expr) (q : Rel) : (Rel.where cs q).loose v = q.loose v := by cases cs <;> rfl
theorem Rel.where_base (cs : List Expr) (q : Rel) : (Rel.where cs q).base = q.base := by cases cs <;> rfl
theorem Rel.where_crossed {v : String → Bool} (cs : List Expr) (q : Rel) : (Rel.where cs q).crossed v = q.crossed v := by cases cs <;> rfl

theorem Rel.push_loose {v : String → Bool} : ∀ (q : Rel) (cs : List Expr), (q.push cs).loose v = q.loose v
  | .filter _ q, cs => by simp only [Rel.push, Rel.push_loose q, Rel.loose]
  | .join .inner _ _ _ l r, cs | .join .left _ _ _ l r, cs | .join .full _ _ _ l r, cs | .union l r, cs | .apply _ _ l r, cs => by
    simp only [Rel.push, Rel.where_loose, Rel.loose, Rel.push_loose l, Rel.push_loose r]
  | .project _ q, cs | .distinct q, cs | .unnest _ _ q, cs | .agg _ _ q, cs => by simp only [Rel.push, Rel.where_loose, Rel.loose, Rel.push_loose q]
  | .scan _, cs | .values .., cs | .window .., cs | .limit .., cs | .call .., cs | .rowwise .., cs | .table .., cs | .recur .., cs => by
    simp only [Rel.push, Rel.where_loose, Rel.loose]

theorem Rel.push_base {v : String → Bool} : ∀ (q : Rel) (cs : List Expr), (q.push cs).base.loose v = q.base.loose v
  | .filter _ q, cs => by simp only [Rel.push, Rel.push_base q, Rel.base]
  | .apply _ _ l r, cs => by simp only [Rel.push, Rel.where_base, Rel.base, Rel.push_base r]
  | .join .inner _ _ _ l r, cs | .join .left _ _ _ l r, cs | .join .full _ _ _ l r, cs | .union l r, cs => by
    simp only [Rel.push, Rel.where_base, Rel.base, Rel.loose, Rel.push_loose l, Rel.push_loose r]
  | .project _ q, cs | .distinct q, cs | .unnest _ _ q, cs | .agg _ _ q, cs => by simp only [Rel.push, Rel.where_base, Rel.base, Rel.loose, Rel.push_loose q]
  | .scan _, cs | .values .., cs | .window .., cs | .limit .., cs | .call .., cs | .rowwise .., cs | .table .., cs | .recur .., cs => by
    simp only [Rel.push, Rel.where_base, Rel.base, Rel.loose]

mutual
theorem Expr.conjs_outers {p : Nat → Bool} : ∀ {e : Expr}, e.outersAll p = true → ∀ c ∈ e.conjs, c.outersAll p = true
  | .conn false es, h, c, hc => Expr.conjsAll_outers (es := es) h c hc
  | .conn true _, h, _, hc | .col _, h, _, hc | .outer _, h, _, hc | .call .., h, _, hc | .safe .., h, _, hc | .ite .., h, _, hc | .ifNull .., h, _, hc => by
    simp only [Expr.conjs, List.mem_singleton] at hc; rw [hc]; exact h
  | .lit _ _, _, _, hc => by
    unfold Expr.conjs at hc
    split at hc
    · rename_i e; cases e
    · cases hc
    · rw [List.mem_singleton.1 hc]; rfl
theorem Expr.conjsAll_outers {p : Nat → Bool} : ∀ {es : List Expr}, Expr.outersAllList p es = true → ∀ c ∈ Expr.conjsAll es, c.outersAll p = true
  | [], _, _, hc => nomatch hc
  | e :: es, h, c, hc => by
    simp only [Expr.outersAllList, Bool.and_eq_true] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact Expr.conjs_outers h.1 c hc
    · exact Expr.conjsAll_outers h.2 c hc
end

mutual
theorem Expr.drop_outers {p : Nat → Bool} {n : Nat} : ∀ e : Expr, (e.drop n).outersAll p = e.outersAll p
  | .col _ | .outer _ | .lit _ _ => rfl
  | .call _ as | .safe _ as | .conn _ as => Expr.dropList_outers as
  | .ite c a b => by simp only [Expr.drop, Expr.outersAll, Expr.drop_outers c, Expr.drop_outers a, Expr.drop_outers b]
  | .ifNull a b => by simp only [Expr.drop, Expr.outersAll, Expr.drop_outers a, Expr.drop_outers b]
theorem Expr.dropList_outers {p : Nat → Bool} {n : Nat} : ∀ es : List Expr, Expr.outersAllList p (Expr.dropList n es) = Expr.outersAllList p es
  | [] => rfl
  | e :: es => by simp only [Expr.dropList, Expr.outersAllList, Expr.drop_outers e, Expr.dropList_outers es]
end

theorem Expr.outersList_iff {p : Nat → Bool} : ∀ {es : List Expr}, Expr.outersAllList p es = true ↔ ∀ e ∈ es, e.outersAll p = true
  | [] => by simp [Expr.outersAllList]
  | e :: es => by simp [Expr.outersAllList, Expr.outersList_iff (es := es)]

theorem Rel.where_outers {p : Nat → Bool} {cs : List Expr} {q : Rel} (hc : ∀ c ∈ cs, c.outersAll p = true) (h : q.outersAll p = true) :
    (Rel.where cs q).outersAll p = true := by
  cases cs with
  | nil => exact h
  | cons c cs => exact Bool.and_eq_true_iff.2 ⟨Expr.outersList_iff.2 hc, h⟩

/-- A condition is moved, and reads the same outer columns at its place. -/
theorem Rel.push_outers {p : Nat → Bool} : ∀ (q : Rel) (cs : List Expr), (∀ c ∈ cs, c.outersAll p = true) → q.outersAll p = true → (q.push cs).outersAll p = true
  | .filter e q, cs, hc, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at h
    exact Rel.push_outers q _ (fun c hm => (List.mem_append.1 hm).elim (Expr.conjs_outers h.1 c) (hc c)) h.2
  | .join .inner wl wr on l r, cs, hc, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at h
    have all : ∀ c ∈ on.conjs ++ cs, c.outersAll p = true := fun c hm => (List.mem_append.1 hm).elim (Expr.conjs_outers h.1.1 c) (hc c)
    simp only [Rel.push, Rel.outersAll, Bool.and_eq_true]
    refine ⟨⟨Expr.outersList_iff.2 fun c hm => all c ?_, Rel.push_outers l _ (fun c hm => all c ?_) h.1.2⟩, Rel.push_outers r _ (fun c hm => ?_) h.2⟩
    · exact (List.mem_filter.1 hm).1
    · exact (List.mem_filter.1 hm).1
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
      rw [Expr.drop_outers]; exact all d (List.mem_filter.1 hd).1
  | .join .left _ _ _ l r, cs, hc, h | .join .full _ _ _ l r, cs, hc, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at h
    refine Rel.where_outers hc ?_
    simp only [Rel.outersAll, Bool.and_eq_true]
    exact ⟨⟨h.1.1, Rel.push_outers l [] nofun h.1.2⟩, Rel.push_outers r [] nofun h.2⟩
  | .union l r, cs, hc, h | .recur _ l r, cs, hc, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at h
    refine Rel.where_outers hc ?_
    simp only [Rel.outersAll, Bool.and_eq_true]
    exact ⟨Rel.push_outers l [] nofun h.1, Rel.push_outers r [] nofun h.2⟩
  | .scan _, _, hc, _ | .values .., _, hc, _ => Rel.where_outers hc rfl
  | .project _ q, cs, hc, h | .unnest _ _ q, cs, hc, h | .agg _ _ q, cs, hc, h | .window _ _ _ _ q, cs, hc, h | .limit _ _ q, cs, hc, h | .call _ _ _ q, cs, hc, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at h
    refine Rel.where_outers hc ?_
    simp only [Rel.outersAll, Bool.and_eq_true]
    exact ⟨h.1, Rel.push_outers q [] nofun h.2⟩
  | .distinct q, _, hc, h | .apply _ _ _ q, _, hc, h | .rowwise _ _ _ _ q, _, hc, h | .table _ _ q, _, hc, h =>
    Rel.where_outers hc (Rel.push_outers q [] nofun h)

/-- The plan that is run, with the conditions at their places, is crossed only where the query is. -/
theorem Rel.push_crossed : ∀ {v : String → Bool} (q : Rel) (cs : List Expr), q.crossed v = false → (q.push cs).crossed v = false
  | _, .filter _ q, _, h => Rel.push_crossed q _ h
  | _, .join .inner _ _ _ l r, cs, h | _, .join .left _ _ _ l r, cs, h | _, .join .full _ _ _ l r, cs, h => by
    simp only [crossed_join, Bool.or_eq_false_iff] at h
    simp only [Rel.push, Rel.where_crossed, crossed_join, Rel.push_loose, h.1.1, h.1.2, Rel.push_crossed l _ h.2.1, Rel.push_crossed r _ h.2.2, Bool.or_self]
  | v, .apply _ _ l r, cs, h => by
    simp only [crossed_apply, Bool.or_eq_false_iff] at h
    have h0 : (!(l.push []).closed && (r.push []).base.loose v) = false := by
      rw [Rel.push_base]
      cases hl : l.closed with
      | true => rw [show (l.push []).closed = true from Rel.push_outers l [] nofun hl]; rfl
      | false => rw [show r.base.loose v = false by simpa [hl] using h.1, Bool.and_false]
    simp only [Rel.push, Rel.where_crossed, crossed_apply, h0, Rel.push_crossed l _ h.2.1, Rel.push_crossed r _ h.2.2, Bool.or_self]
  | _, .union l r, cs, h => by
    simp only [crossed_union, Bool.or_eq_false_iff] at h
    simp only [Rel.push, Rel.where_crossed, crossed_union, Rel.push_crossed l _ h.1, Rel.push_crossed r _ h.2, Bool.or_self]
  | _, .recur _ l r, cs, h => by
    simp only [crossed_recur, Bool.or_eq_false_iff] at h
    simp only [Rel.push, Rel.where_crossed, crossed_recur, Rel.push_crossed l _ h.1, Rel.push_crossed r _ h.2, Bool.or_self]
  | _, .unnest _ _ q, cs, h => by
    simp only [crossed_unnest, Bool.or_eq_false_iff] at h
    simp only [Rel.push, Rel.where_crossed, crossed_unnest, Rel.push_base, h.1, Rel.push_crossed q _ h.2, Bool.or_self]
  | _, .rowwise _ _ _ _ q, cs, h => by
    simp only [crossed_rowwise, Bool.or_eq_false_iff] at h
    simp only [Rel.push, Rel.where_crossed, crossed_rowwise, Rel.push_base, h.1, Rel.push_crossed q _ h.2, Bool.or_self]
  | _, .scan _, cs, _ | _, .values .., cs, _ => by simp only [Rel.push, Rel.where_crossed]; rfl
  | _, .project _ q, cs, h | _, .distinct q, cs, h | _, .agg _ _ q, cs, h | _, .window _ _ _ _ q, cs, h | _, .limit _ _ q, cs, h
  | _, .call _ _ _ q, cs, h | _, .table _ _ q, cs, h => (Rel.where_crossed cs _).trans (Rel.push_crossed q [] h)

end Flowtract.GoogleSql.Core
