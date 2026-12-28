import Flowtract.GoogleSql.Core.Places

/-!
# Flowtract.GoogleSql.Core.PlacesFast — the columns that are read, computed once per operator

`Rel.loose` and `Rel.partsIn` hand down the columns that are read as a function of a function: asked at the bottom of a plan, it asks every operator above again, for each of
its columns. Here the answers are kept in an array at every operator. The definitions stay as they are written; the compiled code uses these (`csimp`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 先頭の `n` 個の列についての答え。 -/
@[noinline] def freeze (n : Nat) (R : Columns) : Array Bool := (Array.range n).map R

/-- 意味: 列の集まり `R`。答えは、`a` にあればそれを使う。 -/
@[noinline] def thaw (a : Array Bool) (R : Columns) (i : Nat) : Bool := (a[i]?).getD (R i)

@[simp] theorem thaw_freeze {n : Nat} {R : Columns} : thaw (freeze n R) R = R := by
  funext i
  unfold thaw freeze
  by_cases h : i < n
  · simp [h]
  · simp [Nat.not_lt.1 h]

/-- How many of the columns read of a query its operators ask for. Only the speed depends on it: `thaw` answers for the other columns, too. -/
def Rel.asks : Rel → Nat
  | .scan _ | .values .. | .distinct _ | .table .. | .recur .. => 0
  | .filter _ q | .window _ _ _ _ q | .unnest _ _ q | .call _ _ _ q | .rowwise _ _ _ _ q | .limit _ _ q => q.asks
  | .project es _ => es.length
  | .join _ wl _ _ l r => max l.asks (wl + r.asks)
  | .agg ks as _ => ks.length + as.length
  | .union l r => max l.asks r.asks
  | .apply _ n _ q => max (n + 1) q.asks

def Rel.looseFast (m : Marks) (R : Columns) : Rel → Bool
  | .scan n => m.view n
  | .values .. => false
  | .filter p q => let S : Columns := fun i => R i || p.sees i; q.looseFast m (thaw (freeze q.asks S) S)
  | .project es q => let S := readBy es R; q.looseFast m (thaw (freeze q.asks S) S)
  | .join _ wl _ on l r =>
    let S : Columns := fun i => R i || on.sees i; let T : Columns := fun i => R (wl + i) || on.sees (wl + i)
    l.looseFast m (thaw (freeze l.asks S) S) || r.looseFast m (thaw (freeze r.asks T) T)
  | .agg keys aggs q => (aggs.zipIdx.any fun a => R (keys.length + a.2) && !a.1.fn.steady m.same) || (let S := readInGroups keys aggs R; q.looseFast m (thaw (freeze q.asks S) S))
  | .window part order f args q => !f.steady m.same || (let S : Columns := fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1))))); q.looseFast m (thaw (freeze q.asks S) S))
  | .unnest e _ q => let S : Columns := fun i => R i || e.sees i; q.looseFast m (thaw (freeze q.asks S) S)
  | .union l r => l.looseFast m R || r.looseFast m R
  | .distinct q => q.looseFast m .all
  | .limit _ _ _ => true
  | .apply k _ sub q => sub.looseFast m k.reads || (let S : Columns := fun i => R i || sub.looks i; q.looseFast m (thaw (freeze q.asks S) S))
  | .call f _ args q => !m.same f || (let S : Columns := fun i => R i || Expr.seesAny i args; q.looseFast m (thaw (freeze q.asks S) S))
  | .rowwise f _ is _ q => !m.same f || (let S : Columns := fun i => R i || is.contains i; q.looseFast m (thaw (freeze q.asks S) S))
  | .table f _ q => !m.same f || q.looseFast m .all
  | .recur _ b st => b.looseFast m .all || st.looseFast m.working .all

private theorem looseFast_eq {q : Rel} : ∀ {m : Marks} {R : Columns}, q.looseFast m R = q.loose m R := by
  induction q <;> intro m R <;> simp_all [Rel.looseFast, Rel.loose]

@[csimp] theorem loose_fast : @Rel.loose = @Rel.looseFast := by funext m R q; exact looseFast_eq.symm

def Rel.partsFast (R : Columns) : Rel → List (Rel × Columns)
  | .scan n => [(.scan n, R)]
  | .values ts rows => [(.values ts rows, R)]
  | .filter p q => let S : Columns := fun i => R i || p.sees i; (.filter p q, R) :: q.partsFast (thaw (freeze q.asks S) S)
  | .project es q => let S := readBy es R; (.project es q, R) :: q.partsFast (thaw (freeze q.asks S) S)
  | .join k wl wr on l r =>
    let S : Columns := fun i => R i || on.sees i; let T : Columns := fun i => R (wl + i) || on.sees (wl + i)
    (.join k wl wr on l r, R) :: (l.partsFast (thaw (freeze l.asks S) S) ++ r.partsFast (thaw (freeze r.asks T) T))
  | .agg ks as q => let S := readInGroups ks as R; (.agg ks as q, R) :: q.partsFast (thaw (freeze q.asks S) S)
  | .window ps os f as q =>
    let S : Columns := fun i => R i || (Expr.seesAny i ps || (Expr.seesAny i (os.map (·.1)) || Expr.seesAny i as)); (.window ps os f as q, R) :: q.partsFast (thaw (freeze q.asks S) S)
  | .unnest e o q => let S : Columns := fun i => R i || e.sees i; (.unnest e o q, R) :: q.partsFast (thaw (freeze q.asks S) S)
  | .union l r => (.union l r, R) :: (l.partsFast R ++ r.partsFast R)
  | .distinct q => (.distinct q, R) :: q.partsFast .all
  | .limit os n q => let S : Columns := fun i => R i || Expr.seesAny i (os.map (·.1)); (.limit os n q, R) :: q.partsFast (thaw (freeze q.asks S) S)
  | .apply k n sub q => let S : Columns := fun i => R i || sub.looks i; (.apply k n sub q, R) :: (sub.partsFast k.reads ++ q.partsFast (thaw (freeze q.asks S) S))
  | .call f cs as q => let S : Columns := fun i => R i || Expr.seesAny i as; (.call f cs as q, R) :: q.partsFast (thaw (freeze q.asks S) S)
  | .rowwise f cs is n q => let S : Columns := fun i => R i || is.contains i; (.rowwise f cs is n q, R) :: q.partsFast (thaw (freeze q.asks S) S)
  | .table f cs q => (.table f cs q, R) :: q.partsFast .all
  | .recur d b st => (.recur d b st, R) :: (b.partsFast .all ++ st.partsFast .all)

private theorem partsFast_eq {q : Rel} : ∀ {R : Columns}, q.partsFast R = q.partsIn R := by
  induction q <;> intro R <;> simp_all [Rel.partsFast, Rel.partsIn]

def Rel.placesFast (R : Columns) (q : Rel) : List Place := (q.partsFast R).flatMap fun x => x.1.sharedIn x.2

@[csimp] theorem places_fast : @Rel.placesIn = @Rel.placesFast := by funext R q; simp only [Rel.placesIn, Rel.placesFast, partsFast_eq]

end Flowtract.GoogleSql.Core
