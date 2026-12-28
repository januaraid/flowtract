import Flowtract.GoogleSql.Core.Loose
import Flowtract.GoogleSql.Core.Push
import Flowtract.GoogleSql.Core.Tables

/-!
# Flowtract.GoogleSql.Core.Places — the places where several rows read one row

`Rel.partsIn` walks a plan from its result down and tells of every operator which of its columns are read. `Rel.sharedIn` says of an operator which of its inputs several rows
may read, and which columns they read there; `Rel.placesIn` lists these places of a whole plan. The last two sections follow the places through the opening of the views
(`Rel.inline`) and the placing of the conditions (`Rel.push`): every place of the plan that is run comes from one place of a query as it is written.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 1 つの行を、いくつもの行が読む所の種類。結合、`UNNEST`、外側の行を読む式の中のサブクエリ、1 つの行にいくつもの行を答えうる外部の表関数。 -/
inductive Beside where
  | join
  | unnest
  | subquery
  | rows (f : Callee)
  deriving DecidableEq, Repr

/-- 意味: 1 つの行をいくつもの行が読む所。読まれ方 `how` と、読まれる問い合わせ `query` と、値の同じであることを求める列 `reads`。結合、`UNNEST`、表関数では、いくつもの行に読まれうる列、サブクエリの外側の行では、すべての列。
`other` は、並べて読むもの（結合の相手、式の中のサブクエリ）。配列の要素や関数の答えと並べるときは、無い。 -/
structure Place where
  how : Beside
  query : Rel
  reads : Columns
  other : Option Rel := none

/-- 意味: 所で並べて読むものが読むテーブル。 -/
def Place.beside (y : Place) : List String := (y.other.map Rel.tables).getD []

/-- **The inputs of an operator of which several rows may read one row**, each together with something else: the partners of the row, the elements of an array, the rows of a
subquery, the answers of a function. Said of every constructor, without a default case; `Rel.shared_of` (Core.ReadSeveral) proves that no other input is read so.

* A side of a join is read so unless the other side has at most one row.
* The array of an `UNNEST` and the arguments of a table function are read once for the row; the elements and the answers read the other columns again.
* A subquery of an expression reads the columns `sub.looks`; the row around it reads what it gave, once. **All columns count here**: for the other three kinds of place a theorem says that
  evaluations that agree in the columns counted add nothing that can happen above (Core.ReadAgain); for the row around a subquery there is none, so that a premise is stated as soon as any
  column can differ.
* The rows a recursion found are a table when the next iteration reads them (query syntax: "GoogleSQL only materializes the results of recursive CTEs").

意味: 演算の入力のうち、その 1 つの行を、いくつもの行が、それぞれ別のものと並べて読みうるもの。並べるものは、結合の相手の行、配列の要素、サブクエリの行、関数の答えの行である。
`R` は、演算の結果のうち読まれる列。サブクエリの外側の行だけは、読む列を絞らず、すべての列を数える。 -/
def Rel.sharedIn (R : Columns) : Rel → List Place
  | .join _ wl _ on l r => (if r.single then [] else [⟨.join, l, fun i => R i || on.sees i, some r⟩]) ++ if l.single then [] else [⟨.join, r, fun i => R (wl + i) || on.sees (wl + i), some l⟩]
  | .unnest _ _ q => [⟨.unnest, q, R, none⟩]
  | .apply _ _ sub q => if sub.closed then [] else [⟨.subquery, q, .all, some sub⟩]
  | .rowwise f _ _ _ q => [⟨.rows f, q, R, none⟩]
  | .scan _ | .values .. | .filter _ _ | .project _ _ | .agg _ _ _ | .window _ _ _ _ _ | .union _ _ | .distinct _ | .limit _ _ _ | .call _ _ _ _
  | .table _ _ _ | .recur _ _ _ => []

/-- 意味: 演算の、`i` 番目の入力を読む所。`R` は、演算の結果のうち読まれる列。結合の入力は、左が 0、右が 1。ほかは 1 つだけ。1 つの行をいくつもの行が読むことの無い演算では、無い。 -/
def Rel.placeAt (R : Columns) (i : Nat) : Rel → Option Place
  | .join _ wl _ on l r => some (if i = 0 then ⟨.join, l, fun i => R i || on.sees i, some r⟩ else ⟨.join, r, fun i => R (wl + i) || on.sees (wl + i), some l⟩)
  | .unnest _ _ q => some ⟨.unnest, q, R, none⟩
  | .apply _ _ sub q => some ⟨.subquery, q, .all, some sub⟩
  | .rowwise f _ _ _ q => some ⟨.rows f, q, R, none⟩
  | .scan _ | .values .. | .filter _ _ | .project _ _ | .agg _ _ _ | .window _ _ _ _ _ | .union _ _ | .distinct _ | .limit _ _ _ | .call _ _ _ _
  | .table _ _ _ | .recur _ _ _ => none

/-- 意味: 計画の中のすべての部分と、それぞれの結果のうち読まれる列。計画そのもの（`R`）と、入力、サブクエリ、再帰の繰り返し、またその中のもの。
条件、キー、並べ替え、引数、配列が読む列も、結果に出る列も、読まれる列である。 -/
def Rel.partsIn (R : Columns) : Rel → List (Rel × Columns)
  | .scan n => [(.scan n, R)]
  | .values ts rows => [(.values ts rows, R)]
  | .filter p q => (.filter p q, R) :: q.partsIn fun i => R i || p.sees i
  | .project es q => (.project es q, R) :: q.partsIn (readBy es R)
  | .join k wl wr on l r => (.join k wl wr on l r, R) :: ((l.partsIn fun i => R i || on.sees i) ++ r.partsIn fun i => R (wl + i) || on.sees (wl + i))
  | .agg ks as q => (.agg ks as q, R) :: q.partsIn (readInGroups ks as R)
  | .window ps os f as q => (.window ps os f as q, R) :: q.partsIn fun i => R i || (Expr.seesAny i ps || (Expr.seesAny i (os.map (·.1)) || Expr.seesAny i as))
  | .unnest e o q => (.unnest e o q, R) :: q.partsIn fun i => R i || e.sees i
  | .union l r => (.union l r, R) :: (l.partsIn R ++ r.partsIn R)
  | .distinct q => (.distinct q, R) :: q.partsIn .all
  | .limit os n q => (.limit os n q, R) :: q.partsIn fun i => R i || Expr.seesAny i (os.map (·.1))
  | .apply k n sub q => (.apply k n sub q, R) :: (sub.partsIn k.reads ++ q.partsIn fun i => R i || sub.looks i)
  | .call f cs as q => (.call f cs as q, R) :: q.partsIn fun i => R i || Expr.seesAny i as
  | .rowwise f cs is n q => (.rowwise f cs is n q, R) :: q.partsIn fun i => R i || is.contains i
  | .table f cs q => (.table f cs q, R) :: q.partsIn .all
  | .recur d b st => (.recur d b st, R) :: (b.partsIn .all ++ st.partsIn .all)

/-- 意味: 計画の中の、1 つの行をいくつもの行が読む所のすべて。`R` は、計画の結果のうち読まれる列。 -/
def Rel.placesIn (R : Columns) (q : Rel) : List Place := (q.partsIn R).flatMap fun x => x.1.sharedIn x.2

section
variable {R : Columns}
theorem places_filter {p q} : (Rel.filter p q).placesIn R = q.placesIn fun i => R i || p.sees i := rfl
theorem places_project {es q} : (Rel.project es q).placesIn R = q.placesIn (readBy es R) := rfl
theorem places_agg {ks as q} : (Rel.agg ks as q).placesIn R = q.placesIn (readInGroups ks as R) := rfl
theorem places_window {ps os f as q} : (Rel.window ps os f as q).placesIn R =
    q.placesIn fun i => R i || (Expr.seesAny i ps || (Expr.seesAny i (os.map (·.1)) || Expr.seesAny i as)) := rfl
theorem places_unnest {e o q} : (Rel.unnest e o q).placesIn R = ⟨.unnest, q, R, none⟩ :: q.placesIn fun i => R i || e.sees i := rfl
theorem places_distinct {q} : (Rel.distinct q).placesIn R = q.placesIn .all := rfl
theorem places_limit {os n q} : (Rel.limit os n q).placesIn R = q.placesIn fun i => R i || Expr.seesAny i (os.map (·.1)) := rfl
theorem places_call {f cs as q} : (Rel.call f cs as q).placesIn R = q.placesIn fun i => R i || Expr.seesAny i as := rfl
theorem places_rowwise {f cs is n q} : (Rel.rowwise f cs is n q).placesIn R = ⟨.rows f, q, R, none⟩ :: q.placesIn fun i => R i || is.contains i := rfl
theorem places_table {f cs q} : (Rel.table f cs q).placesIn R = q.placesIn .all := rfl
theorem places_join {k wl wr on l r} : (Rel.join k wl wr on l r).placesIn R =
    (Rel.join k wl wr on l r).sharedIn R ++ ((l.placesIn fun i => R i || on.sees i) ++ r.placesIn fun i => R (wl + i) || on.sees (wl + i)) := by
  simp only [Rel.placesIn, Rel.partsIn, List.flatMap_cons, List.flatMap_append]
theorem places_apply {k n sub q} : (Rel.apply k n sub q).placesIn R =
    (Rel.apply k n sub q).sharedIn R ++ (sub.placesIn k.reads ++ q.placesIn fun i => R i || sub.looks i) := by
  simp only [Rel.placesIn, Rel.partsIn, List.flatMap_cons, List.flatMap_append]
theorem places_union {l r} : (Rel.union l r).placesIn R = l.placesIn R ++ r.placesIn R := by
  simp only [Rel.placesIn, Rel.partsIn, List.flatMap_cons, List.flatMap_append, Rel.sharedIn, List.nil_append]
theorem places_recur {d b st} : (Rel.recur d b st).placesIn R = b.placesIn .all ++ st.placesIn .all := by
  simp only [Rel.placesIn, Rel.partsIn, List.flatMap_cons, List.flatMap_append, Rel.sharedIn, List.nil_append]
end

/-! ## Reading more columns -/

/-- 意味: `R` の列がどれも `R'` の列であること。 -/
def Columns.Sub (R R' : Columns) : Prop := ∀ i, R i = true → R' i = true

section
variable {R R' : Columns} (h : R.Sub R')
include h
theorem Columns.Sub.or (S : Columns) : Columns.Sub (fun i => R i || S i) fun i => R' i || S i := fun i hi => by
  simp only [Bool.or_eq_true] at hi ⊢; exact hi.imp_left (h i)
theorem Columns.Sub.right (S : Columns) (n : Nat) : Columns.Sub (fun i => R (n + i) || S i) fun i => R' (n + i) || S i := fun i hi => by
  simp only [Bool.or_eq_true] at hi ⊢; exact hi.imp_left (h _)
theorem readBy_mono (es : List Expr) : Columns.Sub (readBy es R) (readBy es R') := fun i hi => by
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 hi
  simp only [Bool.and_eq_true] at e
  exact List.any_eq_true.2 ⟨x, hx, Bool.and_eq_true_iff.2 ⟨e.1, Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 e.2).imp_left (h _))⟩⟩
theorem readInGroups_mono (ks : List Expr) (as : List AggCall) : Columns.Sub (readInGroups ks as R) (readInGroups ks as R') := fun i hi => by
  simp only [readInGroups, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hi ⊢
  exact hi.imp_right fun ⟨x, hx, e⟩ => ⟨x, hx, e.1, e.2.imp_left (h _)⟩
end

/-- 意味: `m` で計算し直すと別になりうるビューは、`m'` でもそうであり、契約の約束は同じであること。 -/
structure Marks.Sub (m m' : Marks) : Prop where
  view : ∀ n, m.view n = true → m'.view n = true
  same : m.same = m'.same

theorem Marks.Sub.working {m m' : Marks} (h : m.Sub m') : m.working.Sub m'.working :=
  ⟨fun n hn => by simp only [Marks.working, Bool.and_eq_true] at hn ⊢; exact ⟨hn.1, h.view n hn.2⟩, h.same⟩

theorem Marks.working_sub (m : Marks) : m.working.Sub m := ⟨fun n hn => by simp only [Marks.working, Bool.and_eq_true] at hn; exact hn.2, rfl⟩

theorem Rel.loose_mono : ∀ {q : Rel} {m m' : Marks} {R R' : Columns}, m.Sub m' → R.Sub R' → q.loose m R = true → q.loose m' R' = true
  | .scan n, _, _, _, _, hm, _, h => hm.view n h
  | .values .., _, _, _, _, _, _, h => h
  | .filter _ q, _, _, _, _, hm, hr, h | .unnest _ _ q, _, _, _, _, hm, hr, h => Rel.loose_mono (q := q) hm (hr.or _) h
  | .project es q, _, _, _, _, hm, hr, h => Rel.loose_mono (q := q) hm (readBy_mono hr es) h
  | .join _ _ _ _ l r, _, _, _, _, hm, hr, h => by
    simp only [Rel.loose, Bool.or_eq_true] at h ⊢
    exact h.imp (Rel.loose_mono hm (hr.or _)) (Rel.loose_mono hm (hr.right _ _))
  | .agg _ _ q, _, _, _, _, hm, hr, h => by
    simp only [Rel.loose, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, ← hm.same] at h ⊢
    exact h.imp (fun ⟨x, hx, e⟩ => ⟨x, hx, hr _ e.1, e.2⟩) (Rel.loose_mono hm (readInGroups_mono hr _ _))
  | .window _ _ _ _ q, _, _, _, _, hm, hr, h | .call _ _ _ q, _, _, _, _, hm, hr, h | .rowwise _ _ _ _ q, _, _, _, _, hm, hr, h => by
    simp only [Rel.loose, Bool.or_eq_true (a := !_), ← hm.same] at h ⊢
    exact h.imp_right (Rel.loose_mono hm (hr.or _))
  | .table _ _ q, _, _, _, _, hm, _, h => by
    simp only [Rel.loose, Bool.or_eq_true, ← hm.same] at h ⊢
    exact h.imp_right (Rel.loose_mono hm fun _ h => h)
  | .union l r, _, _, _, _, hm, hr, h => by
    simp only [Rel.loose, Bool.or_eq_true] at h ⊢
    exact h.imp (Rel.loose_mono hm hr) (Rel.loose_mono hm hr)
  | .distinct q, _, _, _, _, hm, _, h => Rel.loose_mono (q := q) hm (fun _ h => h) h
  | .limit .., _, _, _, _, _, _, h => h
  | .apply k n sub q, _, _, _, _, hm, hr, h => by
    simp only [Rel.loose, Bool.or_eq_true (a := Rel.loose _ _ _)] at h ⊢
    exact h.imp (Rel.loose_mono hm fun _ h => h) (Rel.loose_mono hm (hr.or _))
  | .recur _ b st, _, _, _, _, hm, _, h => by
    simp only [Rel.loose, Bool.or_eq_true] at h ⊢
    exact h.imp (Rel.loose_mono hm fun _ h => h) (Rel.loose_mono hm.working fun _ h => h)

/-- 意味: 所 `y` が、`y1` と同じ所であること。読まれる列だけは、少なくてもよい。 -/
structure Place.Within (y y1 : Place) : Prop where
  how : y.how = y1.how
  reads : y.reads.Sub y1.reads
  query : y.query = y1.query
  other : y.other = y1.other

private theorem Columns.Sub.trans {R S T : Columns} (h : R.Sub S) (h' : S.Sub T) : R.Sub T := fun i hi => h' i (h i hi)

theorem Rel.places_mono : ∀ {q : Rel} {R R' : Columns} {y : Place}, R.Sub R' → y ∈ q.placesIn R → ∃ y1 ∈ q.placesIn R', y.Within y1
  | .scan _, _, _, _, _, h | .values .., _, _, _, _, h => by cases h
  | .filter _ q, _, _, _, hr, h | .window _ _ _ _ q, _, _, _, hr, h | .limit _ _ q, _, _, _, hr, h | .call _ _ _ q, _, _, _, hr, h => Rel.places_mono (q := q) (hr.or _) h
  | .project es q, _, _, _, hr, h => Rel.places_mono (q := q) (readBy_mono hr es) h
  | .agg ks as q, _, _, _, hr, h => Rel.places_mono (q := q) (readInGroups_mono hr ks as) h
  | .distinct q, _, _, _, _, h | .table _ _ q, _, _, _, _, h => Rel.places_mono (q := q) (fun _ h => h) h
  | .recur _ b st, _, _, y, _, h => ⟨y, by simpa only [places_recur] using h, rfl, fun _ h => h, rfl, rfl⟩
  | .unnest e o q, R, R', y, hr, h => by
    simp only [places_unnest, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨_, .inl rfl, rfl, hr, rfl, rfl⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_mono (hr.or _) h
      exact ⟨y0, .inr h0, e⟩
  | .rowwise f cs is n q, R, R', y, hr, h => by
    simp only [places_rowwise, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨_, .inl rfl, rfl, hr, rfl, rfl⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_mono (hr.or _) h
      exact ⟨y0, .inr h0, e⟩
  | .union l r, R, R', y, hr, h => by
    simp only [places_union, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨y0, h0, e⟩ := Rel.places_mono hr h
      exact ⟨y0, .inl h0, e⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_mono hr h
      exact ⟨y0, .inr h0, e⟩
  | .apply k n sub q, R, R', y, hr, h => by
    simp only [places_apply, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact ⟨y, .inl h, rfl, fun _ h => h, rfl, rfl⟩
    · exact ⟨y, .inr (.inl h), rfl, fun _ h => h, rfl, rfl⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_mono (hr.or _) h
      exact ⟨y0, .inr (.inr h0), e⟩
  | .join k wl wr on l r, R, R', y, hr, h => by
    simp only [places_join, List.mem_append] at h ⊢
    rcases h with h | h | h
    · simp only [Rel.sharedIn, List.mem_append] at h ⊢
      rcases h with h | h
      · split at h
        · cases h
        · rename_i hs
          rw [List.mem_singleton.1 h]
          exact ⟨⟨.join, l, fun i => R' i || on.sees i, some r⟩, .inl (.inl (by rw [ite_eq_right hs]; exact List.mem_singleton.2 rfl)), rfl, hr.or _, rfl, rfl⟩
      · split at h
        · cases h
        · rename_i hs
          rw [List.mem_singleton.1 h]
          exact ⟨⟨.join, r, fun i => R' (wl + i) || on.sees (wl + i), some l⟩, .inl (.inr (by rw [ite_eq_right hs]; exact List.mem_singleton.2 rfl)), rfl, hr.right _ _, rfl, rfl⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_mono (hr.or _) h
      exact ⟨y0, .inr (.inl h0), e⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_mono (hr.right _ _) h
      exact ⟨y0, .inr (.inr h0), e⟩

/-! ## The views in their places -/

mutual
theorem Expr.outers_none {p : Nat → Bool} : ∀ {e : Expr}, (e.outersAll fun _ => false) = true → e.outersAll p = true
  | .col _, _ | .lit _ _, _ => rfl
  | .outer _, h => by simp [Expr.outersAll] at h
  | .call _ as, h | .safe _ as, h | .conn _ as, h => Expr.outersList_none (es := as) h
  | .ite c a b, h => by
    simp only [Expr.outersAll, Bool.and_eq_true] at h ⊢; exact ⟨⟨Expr.outers_none h.1.1, Expr.outers_none h.1.2⟩, Expr.outers_none h.2⟩
  | .ifNull a b, h => by simp only [Expr.outersAll, Bool.and_eq_true] at h ⊢; exact ⟨Expr.outers_none h.1, Expr.outers_none h.2⟩
theorem Expr.outersList_none {p : Nat → Bool} : ∀ {es : List Expr}, Expr.outersAllList (fun _ => false) es = true → Expr.outersAllList p es = true
  | [], _ => rfl
  | e :: es, h => by simp only [Expr.outersAllList, Bool.and_eq_true] at h ⊢; exact ⟨Expr.outers_none h.1, Expr.outersList_none h.2⟩
end

/-- 題名: 外側の行の列を読まない問い合わせは、外側の列についてのどの条件も満たす -/
theorem Rel.closed_all {p : Nat → Bool} {q : Rel} (h : q.closed = true) : q.outersAll p = true := by
  unfold Rel.closed at h
  induction q with
  | scan | values => rfl
  | distinct q ih | apply k n sub q _ ih | rowwise f cs is n q ih | table f cs q ih => exact ih h
  | union l r ihl ihr | recur d l r ihl ihr => simp only [Rel.outersAll, Bool.and_eq_true] at h ⊢; exact ⟨ihl h.1, ihr h.2⟩
  | join k wl wr on l r ihl ihr => simp only [Rel.outersAll, Bool.and_eq_true] at h ⊢; exact ⟨⟨Expr.outers_none h.1.1, ihl h.1.2⟩, ihr h.2⟩
  | filter e q ih | unnest e o q ih => simp only [Rel.outersAll, Bool.and_eq_true] at h ⊢; exact ⟨Expr.outers_none h.1, ih h.2⟩
  | project es q ih | limit es n q ih | call f cs es q ih => simp only [Rel.outersAll, Bool.and_eq_true] at h ⊢; exact ⟨Expr.outersList_none h.1, ih h.2⟩
  | window ps os f as q ih =>
    simp only [Rel.outersAll, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨Expr.outersList_none h.1.1.1, Expr.outersList_none h.1.1.2⟩, Expr.outersList_none h.1.2⟩, ih h.2⟩
  | agg ks as q ih =>
    simp only [Rel.outersAll, Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨⟨Expr.outersList_none h.1.1, fun a ha => Expr.outersList_none (h.1.2 a ha)⟩, ih h.2⟩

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


theorem Rel.single_inline : ∀ {q : Rel} {m : String → Option Rel}, q.single = true → (q.inline m).single = true
  | .agg .., _, h | .values .., _, h => h
  | .limit _ _ q, m, h => by
    simp only [Rel.inline, Rel.single, Bool.or_eq_true] at h ⊢
    exact h.imp_right Rel.single_inline
  | .filter _ q, m, h | .project _ q, m, h | .window _ _ _ _ q, m, h | .distinct q, m, h | .apply _ _ _ q, m, h | .call _ _ _ q, m, h => Rel.single_inline (q := q) h

/-- 意味: 計画のために開いたビュー `m` の、どれも外側の行を読まず、計算し直すと別の行になりうるものは、`v` でそう印されていること。ビューでない名前についても、`w` での印は `v` にある。 -/
structure Opens (w v : Marks) (m : String → Option Rel) : Prop where
  same : w.same = v.same
  view : ∀ n r, m n = some r → r.loose w .all = true → v.view n = true
  other : ∀ n, m n = none → w.view n = true → v.view n = true

theorem Opens.working {w v : Marks} {m : String → Option Rel} (h : Opens w v m) : Opens w.working v.working fun n => if n = workName then none else m n where
  same := h.same
  view n r hr hl := by
    by_cases hn : n = workName
    · simp [hn] at hr
    · simp only [Marks.working, hn, decide_false, Bool.not_false, Bool.true_and]
      exact h.view n r (by simpa [hn] using hr) (Rel.loose_mono w.working_sub (fun _ h => h) hl)
  other n hr hl := by
    simp only [Marks.working, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hl ⊢
    exact ⟨hl.1, h.other n (by simpa [hl.1] using hr) hl.2⟩

theorem looks_inline {q : Rel} {m : String → Option Rel} (hc : ∀ n r, m n = some r → r.closed = true) : Columns.Sub (q.inline m).looks q.looks := fun i hi => by
  cases h : q.looks i with
  | true => exact h
  | false =>
    simp only [Rel.looks, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true] at h hi
    rw [Rel.outers_inline q (fun n r hr => Rel.closed_all (hc n r hr)) h] at hi
    cases hi

theorem Rel.loose_inline : ∀ {q : Rel} {w v : Marks} {m : String → Option Rel} {R : Columns}, Opens w v m → (∀ n r, m n = some r → r.closed = true) →
    (q.inline m).loose w R = true → q.loose v R = true
  | .scan n, w, v, m, R, hm, _, h => by
    replace h : ((m n).getD (.scan n)).loose w R = true := h
    cases e : m n with
    | none => rw [e] at h; exact hm.other n e h
    | some r => rw [e] at h; exact hm.view n r e (Rel.loose_mono ⟨fun _ h => h, rfl⟩ (fun _ _ => rfl) h)
  | .values .., _, _, _, _, _, _, h => h
  | .filter _ q, _, _, _, _, hm, hc, h | .unnest _ _ q, _, _, _, _, hm, hc, h | .project _ q, _, _, _, _, hm, hc, h | .distinct q, _, _, _, _, hm, hc, h =>
    Rel.loose_inline (q := q) hm hc h
  | .join _ _ _ _ l r, _, _, _, _, hm, hc, h | .union l r, _, _, _, _, hm, hc, h => by
    simp only [Rel.inline, Rel.loose, Bool.or_eq_true (a := Rel.loose _ _ _)] at h ⊢
    exact h.imp (Rel.loose_inline hm hc) (Rel.loose_inline hm hc)
  | .agg _ _ q, _, _, _, _, hm, hc, h | .window _ _ _ _ q, _, _, _, _, hm, hc, h | .call _ _ _ q, _, _, _, _, hm, hc, h | .rowwise _ _ _ _ q, _, _, _, _, hm, hc, h
  | .table _ _ q, _, _, _, _, hm, hc, h => by
    simp only [Rel.inline, Rel.loose, hm.same] at h ⊢
    exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_right (Rel.loose_inline hm hc))
  | .limit .., _, _, _, _, _, _, h => h
  | .apply k n sub q, _, _, _, _, hm, hc, h => by
    simp only [Rel.inline, Rel.loose] at h ⊢
    refine Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp (Rel.loose_inline hm hc) fun e => Rel.loose_inline hm hc (Rel.loose_mono ⟨fun _ h => h, rfl⟩ (fun i hi => ?_) e))
    simp only [Bool.or_eq_true] at hi ⊢
    exact hi.imp_right (looks_inline hc i)
  | .recur _ b st, _, _, _, _, hm, hc, h => by
    simp only [Rel.inline, Rel.loose, Bool.or_eq_true] at h ⊢
    refine h.imp (Rel.loose_inline hm hc) (Rel.loose_inline hm.working fun n r hr => ?_)
    by_cases hn : n = workName
    · simp [hn] at hr
    · exact hc n r (by simpa [hn] using hr)

/-- 意味: 計画の所 `y` が、問い合わせの所 `y0` の、ビューを開いたものであること。`m` は、開いたビュー。 -/
structure Place.Opened (m : String → Option Rel) (y y0 : Place) : Prop where
  how : y.how = y0.how
  reads : y.reads.Sub y0.reads
  query : ∃ m', (∀ n r, m' n = some r → m n = some r) ∧ y.query = y0.query.inline m' ∧ y.other = y0.other.map (·.inline m')

/-- 題名: ビューを開いた計画のどの所も、問い合わせに書かれた所か、開いたビューの中の所である -/
theorem Rel.places_inline : ∀ {q : Rel} {m : String → Option Rel} {R R' : Columns} {y : Place}, (∀ n r, m n = some r → r.closed = true) → R.Sub R' → y ∈ (q.inline m).placesIn R →
    (∃ y0 ∈ q.placesIn R', y.Opened m y0) ∨ ∃ n ∈ q.tables, ∃ r, m n = some r ∧ ∃ y1 ∈ r.placesIn .all, y.Within y1
  | .scan n, m, R, R', y, hc, hr, h => by
    replace h : y ∈ ((m n).getD (.scan n)).placesIn R := h
    cases e : m n with
    | none => rw [e] at h; cases h
    | some r => rw [e] at h; exact .inr ⟨n, List.mem_singleton.2 rfl, r, e, Rel.places_mono (fun _ _ => rfl) h⟩
  | .values .., _, _, _, _, _, _, h => by cases h
  | .filter _ q, _, _, _, _, hc, hr, h => Rel.places_inline (q := q) hc (hr.or _) h
  | .project es q, _, _, _, _, hc, hr, h => Rel.places_inline (q := q) hc (readBy_mono hr es) h
  | .agg ks as q, _, _, _, _, hc, hr, h => Rel.places_inline (q := q) hc (readInGroups_mono hr ks as) h
  | .window _ _ _ _ q, _, _, _, _, hc, hr, h | .limit _ _ q, _, _, _, _, hc, hr, h | .call _ _ _ q, _, _, _, _, hc, hr, h => Rel.places_inline (q := q) hc (hr.or _) h
  | .distinct q, _, _, _, _, hc, _, h | .table _ _ q, _, _, _, _, hc, _, h => Rel.places_inline (q := q) hc (fun _ h => h) h
  | .unnest e o q, m, R, R', y, hc, hr, h => by
    simp only [Rel.inline, places_unnest, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl ⟨_, .inl rfl, rfl, hr, m, fun _ _ h => h, rfl, rfl⟩
    · exact (Rel.places_inline hc (hr.or _) h).imp_left fun ⟨y0, h0, e⟩ => ⟨y0, .inr h0, e⟩
  | .rowwise f cs is n q, m, R, R', y, hc, hr, h => by
    simp only [Rel.inline, places_rowwise, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl ⟨_, .inl rfl, rfl, hr, m, fun _ _ h => h, rfl, rfl⟩
    · exact (Rel.places_inline hc (hr.or _) h).imp_left fun ⟨y0, h0, e⟩ => ⟨y0, .inr h0, e⟩
  | .union l r, m, R, R', y, hc, hr, h => by
    simp only [Rel.inline, places_union, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (Rel.places_inline hc hr h).imp (fun ⟨y0, h0, e⟩ => ⟨y0, .inl h0, e⟩) fun ⟨n, hn, e⟩ => ⟨n, List.mem_append_left _ hn, e⟩
    · exact (Rel.places_inline hc hr h).imp (fun ⟨y0, h0, e⟩ => ⟨y0, .inr h0, e⟩) fun ⟨n, hn, e⟩ => ⟨n, List.mem_append_right _ hn, e⟩
  | .join k wl wr on l r, m, R, R', y, hc, hr, h => by
    simp only [Rel.inline, places_join, List.mem_append] at h ⊢
    rcases h with h | h | h
    · refine .inl ?_
      simp only [Rel.sharedIn, List.mem_append] at h
      rcases h with h | h
      · split at h
        · cases h
        · rename_i hs
          rw [List.mem_singleton.1 h]
          exact ⟨⟨.join, l, _, some r⟩, .inl (by simp only [Rel.sharedIn, List.mem_append]; exact .inl (by rw [ite_eq_right fun x => hs (Rel.single_inline x)]; exact List.mem_singleton.2 rfl)),
            rfl, hr.or _, m, fun _ _ h => h, rfl, rfl⟩
      · split at h
        · cases h
        · rename_i hs
          rw [List.mem_singleton.1 h]
          exact ⟨⟨.join, r, _, some l⟩, .inl (by simp only [Rel.sharedIn, List.mem_append]; exact .inr (by rw [ite_eq_right fun x => hs (Rel.single_inline x)]; exact List.mem_singleton.2 rfl)),
            rfl, hr.right _ _, m, fun _ _ h => h, rfl, rfl⟩
    · exact (Rel.places_inline hc (hr.or _) h).imp (fun ⟨y0, h0, e⟩ => ⟨y0, .inr (.inl h0), e⟩) fun ⟨n, hn, e⟩ => ⟨n, List.mem_append_left _ hn, e⟩
    · exact (Rel.places_inline hc (hr.right _ _) h).imp (fun ⟨y0, h0, e⟩ => ⟨y0, .inr (.inr h0), e⟩) fun ⟨n, hn, e⟩ => ⟨n, List.mem_append_right _ hn, e⟩
  | .apply k n sub q, m, R, R', y, hc, hr, h => by
    simp only [Rel.inline, places_apply, List.mem_append] at h ⊢
    rcases h with h | h | h
    · refine .inl ?_
      simp only [Rel.sharedIn] at h
      split at h
      · cases h
      · rename_i hs
        rw [List.mem_singleton.1 h]
        exact ⟨⟨.subquery, q, .all, some sub⟩, .inl (by simp only [Rel.sharedIn]; rw [ite_eq_right fun x : sub.closed = true => hs (Rel.outers_inline sub hc x)]; exact List.mem_singleton.2 rfl),
          rfl, fun _ h => h, m, fun _ _ h => h, rfl, rfl⟩
    · exact (Rel.places_inline hc (fun _ h => h) h).imp (fun ⟨y0, h0, e⟩ => ⟨y0, .inr (.inl h0), e⟩) fun ⟨n, hn, e⟩ => ⟨n, List.mem_append_left _ hn, e⟩
    · refine (Rel.places_inline hc (fun i hi => ?_) h).imp (fun ⟨y0, h0, e⟩ => ⟨y0, .inr (.inr h0), e⟩) fun ⟨n, hn, e⟩ => ⟨n, List.mem_append_right _ hn, e⟩
      simp only [Bool.or_eq_true] at hi ⊢
      exact hi.imp (hr i) (looks_inline hc i)
  | .recur _ b st, m, R, R', y, hc, hr, h => by
    simp only [Rel.inline, places_recur, List.mem_append] at h ⊢
    have under : ∀ n r, (if n = workName then none else m n) = some r → m n = some r := fun n r h => by
      by_cases hn : n = workName
      · simp [hn] at h
      · simpa [hn] using h
    rcases h with h | h
    · exact (Rel.places_inline hc (fun _ h => h) h).imp (fun ⟨y0, h0, e⟩ => ⟨y0, .inl h0, e⟩) fun ⟨n, hn, e⟩ => ⟨n, List.mem_append_left _ hn, e⟩
    · rcases Rel.places_inline (fun n r hr => hc n r (under n r hr)) (fun _ h => h) h with ⟨y0, h0, e1, e2, m', e3, e4⟩ | ⟨n, ht, r, hn, e⟩
      · exact .inl ⟨y0, .inr h0, e1, e2, m', fun n r h => under n r (e3 n r h), e4⟩
      · exact .inr ⟨n, List.mem_append_right _ (List.mem_filter.2 ⟨ht, decide_eq_true fun h : n = workName => by simp [h] at hn⟩), r, under n r hn, e⟩

/-! ## The conditions at their places -/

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


mutual
theorem Expr.conjs_sees {i : Nat} : ∀ {e c : Expr}, c ∈ e.conjs → c.sees i = true → e.sees i = true
  | .conn false es, c, hc, h => Expr.conjsAll_sees (es := es) hc h
  | .conn true _, _, hc, h | .col _, _, hc, h | .outer _, _, hc, h | .call .., _, hc, h | .safe .., _, hc, h | .ite .., _, hc, h | .ifNull .., _, hc, h => by
    simp only [Expr.conjs, List.mem_singleton] at hc; rw [← hc]; exact h
  | .lit _ _, _, hc, h => by
    unfold Expr.conjs at hc
    split at hc
    · rename_i e; cases e
    · cases hc
    · rw [List.mem_singleton.1 hc] at h; cases h
theorem Expr.conjsAll_sees {i : Nat} : ∀ {es : List Expr} {c : Expr}, c ∈ Expr.conjsAll es → c.sees i = true → Expr.seesAny i es = true
  | [], _, hc, _ => nomatch hc
  | e :: es, c, hc, h => by
    simp only [Expr.seesAny, Bool.or_eq_true]
    exact (List.mem_append.1 hc).imp (fun hc => Expr.conjs_sees hc h) fun hc => Expr.conjsAll_sees hc h
end

mutual
theorem Expr.drop_sees {i n : Nat} : ∀ {e : Expr}, e.colsAll (n ≤ ·) = true → (e.drop n).sees i = true → e.sees (n + i) = true
  | .col j, hn, h => by
    simp only [Expr.colsAll, decide_eq_true_eq, Expr.drop, Expr.sees] at hn h ⊢; omega
  | .outer _, _, h | .lit _ _, _, h => by cases h
  | .call _ as, hn, h | .safe _ as, hn, h | .conn _ as, hn, h => Expr.dropList_sees (es := as) hn h
  | .ite c a b, hn, h => by
    simp only [Expr.colsAll, Expr.drop, Expr.sees, Bool.and_eq_true, Bool.or_eq_true] at hn h ⊢
    exact h.imp (Or.imp (Expr.drop_sees hn.1.1) (Expr.drop_sees hn.1.2)) (Expr.drop_sees hn.2)
  | .ifNull a b, hn, h => by
    simp only [Expr.colsAll, Expr.drop, Expr.sees, Bool.and_eq_true, Bool.or_eq_true] at hn h ⊢
    exact h.imp (Expr.drop_sees hn.1) (Expr.drop_sees hn.2)
theorem Expr.dropList_sees {i n : Nat} : ∀ {es : List Expr}, Expr.colsAllList (n ≤ ·) es = true → Expr.seesAny i (Expr.dropList n es) = true → Expr.seesAny (n + i) es = true
  | [], _, h => by cases h
  | e :: es, hn, h => by
    simp only [Expr.colsAllList, Expr.dropList, Expr.seesAny, Bool.and_eq_true, Bool.or_eq_true] at hn h ⊢
    exact h.imp (Expr.drop_sees hn.1) (Expr.dropList_sees hn.2)
end

/-- 意味: 条件 `cs` の下にある問い合わせの列のうち、読まれるもの。`R` の列と、条件が読む列。 -/
def under (R : Columns) (cs : List Expr) : Columns := fun i => R i || Expr.seesAny i cs

private theorem under_where {R : Columns} {cs : List Expr} {q : Rel} : ∃ S, S.Sub (under R cs) ∧ (∀ m, (Rel.where cs q).loose m R = q.loose m S) ∧ (Rel.where cs q).placesIn R = q.placesIn S := by
  cases cs with
  | nil => exact ⟨R, fun i hi => by simp [under, hi], fun _ => rfl, rfl⟩
  | cons c cs => exact ⟨_, fun _ h => h, fun _ => rfl, rfl⟩

private theorem mem_through {α : Type} {a : α} {l l' : List α} (e : l = l') (h : a ∈ l) : a ∈ l' := e ▸ h

private theorem under_filter {R R' : Columns} {p : Expr} {cs : List Expr} (h : Columns.Sub (under R cs) R') : Columns.Sub (under R (p.conjs ++ cs)) fun i => R' i || p.sees i := fun i hi => by
  simp only [under, Bool.or_eq_true, Expr.seesAny_iff, List.mem_append] at hi ⊢
  rcases hi with hi | ⟨c, hc | hc, e⟩
  · exact .inl (h i (by simp [under, hi]))
  · exact .inr (Expr.conjs_sees hc e)
  · exact .inl (h i (by simp only [under, Bool.or_eq_true, Expr.seesAny_iff]; exact .inr ⟨c, hc, e⟩))

private theorem under_left {R R' : Columns} {wl : Nat} {on : Expr} {cs : List Expr} (h : Columns.Sub (under R cs) R') :
    Columns.Sub (under (fun i => R i || (Expr.conn false (onBoth wl (on.conjs ++ cs))).sees i) (onLeft wl (on.conjs ++ cs))) fun i => R' i || on.sees i := fun i hi => by
  refine under_filter h i ?_
  simp only [under, Bool.or_eq_true, Expr.seesAny_iff, Expr.sees] at hi ⊢
  rcases hi with (hi | ⟨c, hc, e⟩) | ⟨c, hc, e⟩
  · exact .inl hi
  · exact .inr ⟨c, (List.mem_filter.1 hc).1, e⟩
  · exact .inr ⟨c, (List.mem_filter.1 hc).1, e⟩

private theorem under_right {R R' : Columns} {wl : Nat} {on : Expr} {cs : List Expr} (h : Columns.Sub (under R cs) R') :
    Columns.Sub (under (fun i => R (wl + i) || (Expr.conn false (onBoth wl (on.conjs ++ cs))).sees (wl + i)) (onRight wl (on.conjs ++ cs))) fun i => R' (wl + i) || on.sees (wl + i) :=
  fun i hi => by
  refine under_filter h (wl + i) ?_
  simp only [under, Bool.or_eq_true, Expr.seesAny_iff, Expr.sees] at hi ⊢
  rcases hi with (hi | ⟨c, hc, e⟩) | ⟨c, hc, e⟩
  · exact .inl hi
  · exact .inr ⟨c, (List.mem_filter.1 hc).1, e⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have := List.mem_filter.1 hd
    exact .inr ⟨d, this.1, Expr.drop_sees (Bool.and_eq_true_iff.1 this.2).2 e⟩

theorem under_nil {R R' : Columns} (h : R.Sub R') : Columns.Sub (under R []) R' := fun i hi => h i (by simpa [under, Expr.seesAny] using hi)

theorem looks_push {q : Rel} : Columns.Sub (q.push []).looks q.looks := fun i hi => by
  cases h : q.looks i with
  | true => exact h
  | false =>
    simp only [Rel.looks, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true] at h hi
    rw [Rel.push_outers q [] nofun h] at hi
    cases hi

private theorem Marks.Sub.rfl {m : Marks} : m.Sub m := ⟨fun _ h => h, Eq.refl _⟩

theorem Rel.loose_push : ∀ {q : Rel} {cs : List Expr} {m : Marks} {R R' : Columns}, Columns.Sub (under R cs) R' → (q.push cs).loose m R = true → q.loose m R' = true
  | .filter _ q, cs, _, _, _, hr, h => Rel.loose_push (q := q) (under_filter hr) h
  | .join .inner _ _ _ l r, cs, _, _, _, hr, h => by
    simp only [Rel.push, Rel.loose, Bool.or_eq_true (a := Rel.loose _ _ _)] at h ⊢
    exact h.imp (Rel.loose_push (under_left hr)) (Rel.loose_push (under_right hr))
  | .join .left wl wr on l r, cs, m, R, R', hr, h | .join .full wl wr on l r, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .join _ wl wr on (l.push []) (r.push []))
    replace h := (e m).symm.trans h
    have hS := hS.trans hr
    simp only [Rel.loose, Bool.or_eq_true (a := Rel.loose _ _ _)] at h ⊢
    exact h.imp (Rel.loose_push (under_nil (hS.or _))) (Rel.loose_push (under_nil (hS.right _ _)))
  | .union l r, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .union (l.push []) (r.push []))
    replace h := (e m).symm.trans h
    have hS := hS.trans hr
    simp only [Rel.loose, Bool.or_eq_true] at h ⊢
    exact h.imp (Rel.loose_push (under_nil hS)) (Rel.loose_push (under_nil hS))
  | .recur d l r, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .recur d (l.push []) (r.push []))
    replace h := (e m).symm.trans h
    simp only [Rel.loose, Bool.or_eq_true] at h ⊢
    exact h.imp (Rel.loose_push (under_nil fun _ h => h)) (Rel.loose_push (under_nil fun _ h => h))
  | .scan n, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .scan n)
    exact (e m).symm.trans h
  | .values ts rows, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .values ts rows)
    exact (e m).symm.trans h
  | .project es q, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .project es (q.push []))
    exact Rel.loose_push (q := q) (under_nil (readBy_mono (hS.trans hr) es)) ((e m).symm.trans h)
  | .unnest a o q, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .unnest a o (q.push []))
    exact Rel.loose_push (q := q) (under_nil ((hS.trans hr).or _)) ((e m).symm.trans h)
  | .distinct q, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .distinct (q.push []))
    exact Rel.loose_push (q := q) (under_nil fun _ h => h) ((e m).symm.trans h)
  | .agg ks as q, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .agg ks as (q.push []))
    replace h := (e m).symm.trans h
    have hS := hS.trans hr
    simp only [Rel.loose, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp (fun ⟨x, hx, e⟩ => ⟨x, hx, hS _ e.1, e.2⟩) (Rel.loose_push (under_nil (readInGroups_mono hS _ _)))
  | .window ps os f as q, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .window ps os f as (q.push []))
    replace h := (e m).symm.trans h
    simp only [Rel.loose] at h ⊢
    exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_right (Rel.loose_push (under_nil ((hS.trans hr).or _))))
  | .call f ks as q, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .call f ks as (q.push []))
    replace h := (e m).symm.trans h
    simp only [Rel.loose] at h ⊢
    exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_right (Rel.loose_push (under_nil ((hS.trans hr).or _))))
  | .rowwise f ks is n q, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .rowwise f ks is n (q.push []))
    replace h := (e m).symm.trans h
    simp only [Rel.loose] at h ⊢
    exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_right (Rel.loose_push (under_nil ((hS.trans hr).or _))))
  | .table f ks q, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .table f ks (q.push []))
    replace h := (e m).symm.trans h
    simp only [Rel.loose] at h ⊢
    exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_right (Rel.loose_push (under_nil fun _ h => h)))
  | .limit .., _, _, _, _, _, _ => rfl
  | .apply k n sub q, cs, m, R, R', hr, h => by
    obtain ⟨S, hS, e, -⟩ := under_where (R := R) (cs := cs) (q := .apply k n (sub.push []) (q.push []))
    replace h := (e m).symm.trans h
    have hS := hS.trans hr
    simp only [Rel.loose] at h ⊢
    refine Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp (Rel.loose_push (under_nil fun _ h => h)) (Rel.loose_push (under_nil fun i hi => ?_)))
    simp only [Bool.or_eq_true] at hi ⊢
    exact hi.imp (hS i) (looks_push i)

theorem Rel.where_single {cs : List Expr} {q : Rel} : (Rel.where cs q).single = q.single := by cases cs <;> rfl

theorem Rel.single_push : ∀ {q : Rel} {cs : List Expr}, q.single = true → (q.push cs).single = true
  | .filter _ q, _, h => Rel.single_push (q := q) h
  | .agg .., _, h | .values .., _, h => by simp only [Rel.push, Rel.where_single]; exact h
  | .limit _ _ q, cs, h => by
    simp only [Rel.push, Rel.where_single, Rel.single, Bool.or_eq_true] at h ⊢
    exact h.imp_right Rel.single_push
  | .project _ q, _, h | .window _ _ _ _ q, _, h | .distinct q, _, h | .apply _ _ _ q, _, h | .call _ _ _ q, _, h => by
    simp only [Rel.push, Rel.where_single, Rel.single] at h ⊢
    exact Rel.single_push h

/-- 意味: 実際に計算する計画の所 `y` が、条件を下の場所に置く前の所 `y1` であること。`cs` は、読まれる問い合わせに移した条件。それが読む列も、`y1` で読まれている。並べて読むものも、条件を下の場所に置いたものである。 -/
def Place.Pushed (y y1 : Place) : Prop := y.how = y1.how ∧ ∃ cs, Columns.Sub (under y.reads cs) y1.reads ∧ y.query = y1.query.push cs ∧ ∃ ds, y.other = y1.other.map (·.push ds)

theorem Place.Pushed.loose {y y1 : Place} (h : y.Pushed y1) {m : Marks} (hl : y.query.loose m y.reads = true) : y1.query.loose m y1.reads = true := by
  obtain ⟨-, cs, hs, e, -⟩ := h
  exact Rel.loose_push hs (e ▸ hl)

theorem Place.Pushed.reads {y y1 : Place} (h : y.Pushed y1) : y.reads.Sub y1.reads := fun i hi => by
  obtain ⟨-, cs, hs, -, -⟩ := h
  exact hs i (by simp [under, hi])

/-- 題名: 条件を下の場所に置いた計画のどの所も、置く前の所である -/
theorem Rel.places_push : ∀ {q : Rel} {cs : List Expr} {R R' : Columns} {y : Place}, Columns.Sub (under R cs) R' → y ∈ (q.push cs).placesIn R → ∃ y1 ∈ q.placesIn R', y.Pushed y1
  | .filter _ q, cs, _, _, _, hr, h => Rel.places_push (q := q) (under_filter hr) h
  | .join .inner wl wr on l r, cs, R, R', y, hr, h => by
    simp only [Rel.push, places_join, List.mem_append] at h ⊢
    rcases h with h | h | h
    · simp only [Rel.sharedIn, List.mem_append] at h
      rcases h with h | h
      · split at h
        · cases h
        · rename_i hs
          rw [List.mem_singleton.1 h]
          exact ⟨⟨.join, l, _, some r⟩, .inl (by simp only [Rel.sharedIn, List.mem_append]; exact .inl (by rw [ite_eq_right fun x => hs (Rel.single_push x)]; exact List.mem_singleton.2 rfl)),
            rfl, _, under_left hr, rfl, _, rfl⟩
      · split at h
        · cases h
        · rename_i hs
          rw [List.mem_singleton.1 h]
          exact ⟨⟨.join, r, _, some l⟩, .inl (by simp only [Rel.sharedIn, List.mem_append]; exact .inr (by rw [ite_eq_right fun x => hs (Rel.single_push x)]; exact List.mem_singleton.2 rfl)),
            rfl, _, under_right hr, rfl, _, rfl⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_left hr) h
      exact ⟨y0, .inr (.inl h0), e⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_right hr) h
      exact ⟨y0, .inr (.inr h0), e⟩
  | .join .left wl wr on l r, cs, R, R', y, hr, h | .join .full wl wr on l r, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .join _ wl wr on (l.push []) (r.push []))
    replace h := mem_through e h
    have hS := hS.trans hr
    simp only [places_join, List.mem_append] at h ⊢
    rcases h with h | h | h
    · simp only [Rel.sharedIn, List.mem_append] at h
      rcases h with h | h
      · split at h
        · cases h
        · rename_i hs
          rw [List.mem_singleton.1 h]
          exact ⟨⟨.join, l, _, some r⟩, .inl (by simp only [Rel.sharedIn, List.mem_append]; exact .inl (by rw [ite_eq_right fun x => hs (Rel.single_push x)]; exact List.mem_singleton.2 rfl)),
            rfl, [], under_nil (hS.or _), rfl, [], rfl⟩
      · split at h
        · cases h
        · rename_i hs
          rw [List.mem_singleton.1 h]
          exact ⟨⟨.join, r, _, some l⟩, .inl (by simp only [Rel.sharedIn, List.mem_append]; exact .inr (by rw [ite_eq_right fun x => hs (Rel.single_push x)]; exact List.mem_singleton.2 rfl)),
            rfl, [], under_nil (hS.right _ _), rfl, [], rfl⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_nil (hS.or _)) h
      exact ⟨y0, .inr (.inl h0), e⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_nil (hS.right _ _)) h
      exact ⟨y0, .inr (.inr h0), e⟩
  | .apply k n sub q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .apply k n (sub.push []) (q.push []))
    replace h := mem_through e h
    have hS := hS.trans hr
    simp only [places_apply, List.mem_append] at h ⊢
    rcases h with h | h | h
    · simp only [Rel.sharedIn] at h
      split at h
      · cases h
      · rename_i hs
        rw [List.mem_singleton.1 h]
        exact ⟨⟨.subquery, q, .all, some sub⟩, .inl (by simp only [Rel.sharedIn]; rw [ite_eq_right fun x : sub.closed = true => hs (Rel.push_outers sub [] nofun x)]; exact List.mem_singleton.2 rfl),
          rfl, [], under_nil fun _ h => h, rfl, [], rfl⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_nil fun _ h => h) h
      exact ⟨y0, .inr (.inl h0), e⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (R' := fun i => R' i || sub.looks i) (under_nil fun i hi => by
        simp only [Bool.or_eq_true] at hi ⊢
        exact hi.imp (hS i) (looks_push i)) h
      exact ⟨y0, .inr (.inr h0), e⟩
  | .union l r, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .union (l.push []) (r.push []))
    replace h := mem_through e h
    have hS := hS.trans hr
    simp only [places_union, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_nil hS) h
      exact ⟨y0, .inl h0, e⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_nil hS) h
      exact ⟨y0, .inr h0, e⟩
  | .recur d l r, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .recur d (l.push []) (r.push []))
    replace h := mem_through e h
    simp only [places_recur, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_nil fun _ h => h) h
      exact ⟨y0, .inl h0, e⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_nil fun _ h => h) h
      exact ⟨y0, .inr h0, e⟩
  | .unnest a o q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .unnest a o (q.push []))
    replace h := mem_through e h
    have hS := hS.trans hr
    simp only [places_unnest, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨_, .inl rfl, rfl, [], under_nil hS, rfl, [], rfl⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_nil (hS.or _)) h
      exact ⟨y0, .inr h0, e⟩
  | .rowwise f ks is n q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .rowwise f ks is n (q.push []))
    replace h := mem_through e h
    have hS := hS.trans hr
    simp only [places_rowwise, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨_, .inl rfl, rfl, [], under_nil hS, rfl, [], rfl⟩
    · obtain ⟨y0, h0, e⟩ := Rel.places_push (under_nil (hS.or _)) h
      exact ⟨y0, .inr h0, e⟩
  | .scan n, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .scan n)
    cases mem_through e h
  | .values ts rows, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .values ts rows)
    cases mem_through e h
  | .project es q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .project es (q.push []))
    exact Rel.places_push (q := q) (under_nil (readBy_mono (hS.trans hr) es)) (mem_through e h)
  | .agg ks as q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .agg ks as (q.push []))
    exact Rel.places_push (q := q) (under_nil (readInGroups_mono (hS.trans hr) ks as)) (mem_through e h)
  | .window ps os f as q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .window ps os f as (q.push []))
    exact Rel.places_push (q := q) (under_nil ((hS.trans hr).or _)) (mem_through e h)
  | .limit os n q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .limit os n (q.push []))
    exact Rel.places_push (q := q) (under_nil ((hS.trans hr).or _)) (mem_through e h)
  | .call f ks as q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .call f ks as (q.push []))
    exact Rel.places_push (q := q) (under_nil ((hS.trans hr).or _)) (mem_through e h)
  | .distinct q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .distinct (q.push []))
    exact Rel.places_push (q := q) (under_nil fun _ h => h) (mem_through e h)
  | .table f ks q, cs, R, R', y, hr, h => by
    obtain ⟨S, hS, -, e⟩ := under_where (R := R) (cs := cs) (q := .table f ks (q.push []))
    exact Rel.places_push (q := q) (under_nil fun _ h => h) (mem_through e h)

end Flowtract.GoogleSql.Core
