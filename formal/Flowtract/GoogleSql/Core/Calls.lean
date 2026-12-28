import Flowtract.GoogleSql.Core.Exact

/-!
# Flowtract.GoogleSql.Core.Calls — the external processing a plan calls

A plan that calls none gives the same wherever it stands: its place matters only to the answers of external processing (`Rel.den_site`).
-/

namespace Flowtract.GoogleSql.Core

def AggFn.callees : AggFn → List Callee
  | .ext f _ => [f]
  | .of _ a => a.callees
  | _ => []

def WinFn.callees : WinFn → List Callee
  | .ext f _ => [f]
  | .whole a | .frame a .. => a.callees
  | _ => []

/-- 意味: 実行計画が呼ぶ、外部の処理の並び。 -/
def Rel.callees : Rel → List Callee
  | .scan _ | .values .. => []
  | .filter _ q | .project _ q | .unnest _ _ q | .distinct q | .limit _ _ q => q.callees
  | .join _ _ _ _ l r | .union l r => l.callees ++ r.callees
  | .agg _ as q => as.flatMap (·.fn.callees) ++ q.callees
  | .window _ _ f _ q => f.callees ++ q.callees
  | .apply _ _ s q => s.callees ++ q.callees
  | .call f _ _ q | .rowwise f _ _ _ q | .table f _ q => f :: q.callees
  | .recur _ b st => b.callees ++ st.callees

theorem AggFn.run_site {w : World} {s s' : Site} {a : AggFn} (h : a.callees = []) (ord : Shuffle Row) (rows : List Row) : a.run w s ord rows = a.run w s' ord rows := by
  refine AggFn.run_world ?_
  induction a with
  | ext => cases h
  | of m a ih => exact ih h
  | _ => rfl

theorem WinFn.run_site {w : World} {s s' : Site} {f : WinFn} (h : f.callees = []) (ord : Shuffle Row) (rows : List Row) (i : Nat) : f.run w s ord rows i = f.run w s' ord rows i := by
  cases f with
  | ext => cases h
  | whole a | frame a => simp only [WinFn.run]; exact AggFn.run_site h _ _
  | _ => rfl

theorem aggSpec_site {w : World} {ch : Choice} {s s' : Site} {out : Cells} {aggs : List AggCall} (h : aggs.flatMap (·.fn.callees) = []) : aggSpec w aggs ch s out = aggSpec w aggs ch s' out := by
  unfold aggSpec
  refine List.map_congr_left fun a ha => ?_
  have : a.1.fn.callees = [] := List.flatMap_eq_nil_iff.1 h _ (List.fst_mem_of_mem_zipIdx ha)
  simp only [Prod.mk.injEq, true_and]
  exact funext fun i => funext fun rows => AggFn.run_site this _ _

theorem Rel.hollow_site {w : World} : ∀ {q : Rel}, q.callees = [] → ∀ {ch : Choice} {s s' : Site} {o : Cells}, q.hollow w ch s o = q.hollow w ch s' o
  | .agg [] aggs q, h, ch, s, s', o => by
    simp only [Rel.callees, List.append_eq_nil_iff] at h
    simp only [Rel.hollow]; rw [aggSpec_site (s' := s') h.1, Rel.hollow_site h.2]
  | .union l r, h, ch, s, s', o => by
    simp only [Rel.callees, List.append_eq_nil_iff] at h
    simp only [Rel.hollow]; rw [Rel.hollow_site h.1, Rel.hollow_site h.2]
  | .project es q, h, ch, s, s', o | .filter p q, h, ch, s, s', o | .distinct q, h, ch, s, s', o | .limit _ _ q, h, ch, s, s', o => by
    simp only [Rel.hollow]; rw [Rel.hollow_site (q := q) h]
  | .scan .., _, _, _, _, _ | .values .., _, _, _, _, _ | .join .., _, _, _, _, _ | .agg (_ :: _) _ _, _, _, _, _, _ | .window .., _, _, _, _, _ | .unnest .., _, _, _, _, _
  | .apply .., _, _, _, _, _ | .call .., _, _, _, _, _ | .rowwise .., _, _, _, _, _ | .table .., _, _, _, _, _ | .recur .., _, _, _, _, _ => rfl

/-- 題名: 外部の処理を呼び出さない計画の結果は、計画の中の場所によらない

変数:
* `q` — 計画
* `s`、`s'` — 場所。上に行を落とすものがあるかどうかは、同じ -/
theorem Rel.den_site {w : World} : ∀ {q : Rel}, q.callees = [] → ∀ {db : Database} {ch : Choice} {s s' : Site} {o : Cells}, s.above = s'.above → q.den w db ch s o = q.den w db ch s' o
  | .scan _, _, _, _, _, _, _, _ | .values .., _, _, _, _, _, _, _ => by simp only [Rel.den]
  | .filter p q, h, db, ch, s, s', o, e => by simp only [Rel.den]; rw [Rel.den_site (q := q) h (s := s.under p.drops) (s' := s'.under p.drops) (by simp [e])]
  | .project _ q, h, db, ch, s, s', o, e | .distinct q, h, db, ch, s, s', o, e | .limit _ _ q, h, db, ch, s, s', o, e => by
    simp only [Rel.den]; rw [Rel.den_site (q := q) h (s := s.at 0) (s' := s'.at 0) e]
  | .unnest _ outer q, h, db, ch, s, s', o, e => by
    simp only [Rel.den]; rw [Rel.den_site (q := q) h (s := (s.at 0).under (!outer)) (s' := (s'.at 0).under (!outer)) (by simp [e]), e]
  | .join k _ _ _ l r, h, db, ch, s, s', o, e => by
    simp only [Rel.callees, List.append_eq_nil_iff] at h
    simp only [Rel.den]
    rw [Rel.den_site (q := l) h.1 (s := s.left k) (s' := s'.left k) (by simp [Site.left, e]), Rel.den_site (q := r) h.2 (s := s.right k) (s' := s'.right k) (by simp [Site.right, e]), e]
  | .union l r, h, db, ch, s, s', o, e => by
    simp only [Rel.callees, List.append_eq_nil_iff] at h
    simp only [Rel.den]
    rw [Rel.den_site (q := l) h.1 (s := s.at 0) (s' := s'.at 0) e, Rel.den_site (q := r) h.2 (s := s.at 1) (s' := s'.at 1) e]
  | .agg _ aggs q, h, db, ch, s, s', o, e => by
    simp only [Rel.callees, List.append_eq_nil_iff] at h
    simp only [Rel.den]; rw [Rel.den_site (q := q) h.2 (s := s.at 0) (s' := s'.at 0) e, aggSpec_site (s' := s') h.1]
  | .window _ _ f _ q, h, db, ch, s, s', o, e => by
    simp only [Rel.callees, List.append_eq_nil_iff] at h
    simp only [Rel.den]
    rw [Rel.den_site (q := q) h.2 (s := s.at 0) (s' := s'.at 0) e, show winRun w f ch s = winRun w f ch s' from funext fun _ => funext fun _ => funext fun _ => WinFn.run_site h.1 _ _ _]
  | .apply k n sub q, h, db, ch, s, s', o, e => by
    simp only [Rel.callees, List.append_eq_nil_iff] at h
    simp only [Rel.den]
    rw [Rel.den_site (q := q) h.2 (s := s.at 0) (s' := s'.at 0) e]
    congr 1
    · exact funext fun i => funext fun c => Rel.den_site (q := sub) h.1 e
    · refine funext fun i => funext fun c => ?_
      unfold subGone
      rw [Rel.hollow_site h.1 (s := (s.at 1).at i) (s' := (s'.at 1).at i), show ((s.at 1).at i).above = ((s'.at 1).at i).above from e]
  | .recur _ b st, h, db, ch, s, s', o, e => by
    simp only [Rel.callees, List.append_eq_nil_iff] at h
    simp only [Rel.den]
    rw [Rel.den_site (q := b) h.1 (s := s.at 0) (s' := s'.at 0) e]
    exact congrArg _ (funext fun i => funext fun t => Rel.den_site (q := st) h.2 e)
  | .call .., h, _, _, _, _, _, _ | .rowwise .., h, _, _, _, _, _, _ | .table .., h, _, _, _, _, _, _ => by cases h

end Flowtract.GoogleSql.Core
