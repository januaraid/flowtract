import Flowtract.GoogleSql.Core.Early
import Flowtract.GoogleSql.Core.Groups

/-!
# Flowtract.GoogleSql.Core.Permitted — a failure a contract permits reaches the pipeline

A contract that does not exclude the failure of a call for some arguments permits it. If the
result of a query needs such a call, normal execution cannot be proved: there is a world that
conforms to every contract and in which the query may fail (`permitted_failure`). So the
clause `fails` cannot be forgotten without a consequence; its default permits every failure.

The same holds of a call the engine may make early, on a row, group, partition or table a
condition later drops, and of one inside a subquery (`Rel.Calls`, `permitted_failure_early`):
so a condition such as `WHERE x IS NOT NULL` below the call does not exclude a failure the
contract permits for NULL. For an early call the failure is permitted by some choices of the
engine that give the same result, not by the given ones.

The proof changes the answer of one call. Everything computed elsewhere stays as it was, since
an operator only calls at places of its own (`Rel.den_local`).
-/

namespace Flowtract.GoogleSql.Core

/-- `t` is a place inside the operator at `s`. -/
def Site.Under (s t : Site) : Prop := t.node = s.node ∧ ∃ l, t.place = l ++ s.place

theorem Site.Under.at {s t : Site} {i : Nat} (h : (s.at i).Under t) : s.Under t :=
  ⟨h.1, let ⟨l, e⟩ := h.2; ⟨l ++ [i], by rw [e]; simp [Site.at]⟩⟩

theorem Site.under_at (s : Site) (i j : Nat) : s.Under ((s.at i).at j) := ⟨rfl, [j, i], rfl⟩

theorem Site.apart {s : Site} {i j k : Nat} (h : i ≠ j) : ¬ (s.at i).Under ((s.at j).at k) := by
  rintro ⟨-, l, e⟩
  simp only [Site.at] at e
  match l, e with
  | [], e => simpa using congrArg List.length e
  | [_], e => simp at e; exact h e.2.symm
  | _ :: _ :: l, e => have := congrArg List.length e; simp at this; omega

theorem Site.Under.trans {s t u : Site} (h : s.Under t) (h' : t.Under u) : s.Under u :=
  ⟨h'.1.trans h.1, let ⟨l, e⟩ := h.2; let ⟨l', e'⟩ := h'.2; ⟨l' ++ l, by rw [e', e, List.append_assoc]⟩⟩

theorem Site.under_kid (s : Site) (i : Nat) : s.Under (s.at i) := ⟨rfl, [i], rfl⟩

/-- Two inputs of an operator have no place in common. -/
theorem Site.apart_under {s t : Site} {i j : Nat} (h : i ≠ j) (hi : (s.at i).Under t) : ¬ (s.at j).Under t := by
  rintro ⟨-, l', e'⟩
  obtain ⟨-, l, e⟩ := hi
  rw [e] at e'
  exact h (List.cons.inj (List.append_inj_right' e' rfl)).1

/-- What a query gives over no row depends on the calls at its places only. -/
theorem Rel.hollow_local {w w' : World} (he : w'.env = w.env) : ∀ (q : Rel) (ch : Choice) (s : Site) (out : Cells),
    (∀ t, s.Under t → w'.ext t = w.ext t) → q.hollow w' ch s out = q.hollow w ch s out
  | .filter p q, ch, s, out, h => by simp only [Rel.hollow, he, q.hollow_local he _ (s.under p.drops) _ h]
  | .project es q, ch, s, out, h => by simp only [Rel.hollow, he, q.hollow_local he _ (s.at 0) _ fun t ht => h t ht.at]
  | .distinct q, ch, s, out, h | .limit _ _ q, ch, s, out, h => by simp only [Rel.hollow, q.hollow_local he _ (s.at 0) _ fun t ht => h t ht.at]
  | .union l r, ch, s, out, h => by
    simp only [Rel.hollow, l.hollow_local he _ (s.at 0) _ fun t ht => h t ht.at, r.hollow_local he _ (s.at 1) _ fun t ht => h t ht.at]
  | .agg [] aggs q, ch, s, out, h => by
    have ha : aggSpec w' aggs ch s out = aggSpec w aggs ch s out := by
      unfold aggSpec
      refine List.map_congr_left fun a _ => ?_
      rw [he]
      refine congrArg _ (funext fun i => funext fun rows => ?_)
      exact AggFn.run_same (h _ (s.under_at _ _))
    simp only [Rel.hollow, ha, q.hollow_local he _ (s.at 0) _ fun t ht => h t ht.at]
  | .agg (_ :: _) _ _, _, _, _, _ | .scan _, _, _, _, _ | .values _ _, _, _, _, _ | .join _ _ _ _ _ _, _, _, _, _ | .window _ _ _ _ _, _, _, _, _
  | .unnest _ _ _, _, _, _, _ | .apply _ _ _ _, _, _, _, _ | .call _ _ _ _, _, _, _, _ | .rowwise _ _ _ _ _, _, _, _, _
  | .table _ _ _, _, _, _, _ | .recur _ _ _, _, _, _, _ => by simp only [Rel.hollow]

/-- **An operator calls at places of its own only**: two worlds that agree there give it the
same meaning. -/
theorem Rel.den_local {w w' : World} (he : w'.env = w.env) (db : Database) : ∀ (q : Rel) (ch : Choice) (s : Site) (out : Cells),
    (∀ t, s.Under t → w'.ext t = w.ext t) → q.den w' db ch s out = q.den w db ch s out := by
  intro q
  induction q generalizing db with
  | scan n => exact fun _ _ _ _ => rfl
  | values ts rows => exact fun _ _ _ _ => rfl
  | filter p q ih => exact fun ch s out h => by simp only [Rel.den, he, ih _ _ (s.under p.drops) _ h]
  | project es q ih => exact fun ch s out h => by simp only [Rel.den, he, ih _ _ (s.at 0) _ fun t ht => h t ht.at]
  | unnest e o q ih => exact fun ch s out h => by simp only [Rel.den, he, ih _ _ ((s.at 0).under (!o)) _ fun t ht => h t (show (s.at 0).Under t from ht).at]
  | distinct q ih => exact fun ch s out h => by simp only [Rel.den, ih _ _ (s.at 0) _ fun t ht => h t ht.at]
  | limit order n q ih => exact fun ch s out h => by simp only [Rel.den, he, ih _ _ (s.at 0) _ fun t ht => h t ht.at]
  | join k wl wr on l r ihl ihr =>
    intro ch s out h
    simp only [Rel.den, he, ihl _ _ (s.left k) _ fun t ht => h t (Site.Under.at (i := 0) ht), ihr _ _ (s.right k) _ fun t ht => h t (Site.Under.at (i := 1) ht)]
  | union l r ihl ihr =>
    intro ch s out h
    simp only [Rel.den, ihl _ _ (s.at 0) _ fun t ht => h t ht.at, ihr _ _ (s.at 1) _ fun t ht => h t ht.at]
  | agg keys aggs q ih =>
    intro ch s out h
    have ha : aggSpec w' aggs ch s out = aggSpec w aggs ch s out := by
      unfold aggSpec
      refine List.map_congr_left fun a _ => ?_
      rw [he]
      refine congrArg _ (funext fun i => funext fun rows => ?_)
      exact AggFn.run_same (h _ (s.under_at _ _))
    simp only [Rel.den, he, ha, ih _ _ (s.at 0) _ fun t ht => h t ht.at]
  | window part order f args q ih =>
    intro ch s out h
    have ha : winRun w' f ch s = winRun w f ch s := by
      funext j rows i
      unfold winRun
      cases f with
      | whole a | frame a => exact AggFn.run_same (h _ (s.under_at _ _))
      | _ => simp only [WinFn.run, h _ (s.under_at _ _)]
    simp only [Rel.den, he, ha, ih _ _ (s.at 0) _ fun t ht => h t ht.at]
  | apply k n sub q ihs ih =>
    intro ch s out h
    have : (fun i c => sub.den w' db (ch.kid (i + 1)) ((s.at 1).at i) c) =
        fun i c => sub.den w db (ch.kid (i + 1)) ((s.at 1).at i) c :=
      funext fun i => funext fun c => ihs _ _ _ _ fun t ht => h t ht.at.at
    have gone : (fun i c => subGone w' k sub (ch.kid (i + 1)) ((s.at 1).at i) c) = fun i c => subGone w k sub (ch.kid (i + 1)) ((s.at 1).at i) c :=
      funext fun i => funext fun c => by unfold subGone; rw [sub.hollow_local he _ _ _ fun t ht => h t ht.at.at]
    simp only [Rel.den, this, gone, ih _ _ (s.at 0) _ fun t ht => h t ht.at]
  | call f consts args q ih =>
    intro ch s out h
    have : extRun w' f consts s = extRun w f consts s := funext fun i => by unfold extRun; rw [h _ (s.under_at _ _)]
    simp only [Rel.den, he, this, ih _ _ (s.at 0) _ fun t ht => h t ht.at]
  | rowwise f consts is n q ih =>
    intro ch s out h
    have : extRun w' f consts s = extRun w f consts s := funext fun i => by unfold extRun; rw [h _ (s.under_at _ _)]
    simp only [Rel.den, this, ih _ _ (s.at 0) _ fun t ht => h t ht.at]
  | table f consts q ih =>
    intro ch s out h
    have : tableRun w' f consts ch s = tableRun w f consts ch s := by
      unfold tableRun extRun; funext i; rw [h _ (s.under_at _ _)]
    simp only [Rel.den, this, ih _ _ (s.at 0) _ fun t ht => h t ht.at]
  | recur d b st ihb ihs =>
    intro ch s out h
    simp only [Rel.den, ihb _ _ (s.at 0) _ fun t ht => h t ht.at]
    exact congrArg _ (funext fun i => funext fun t => ihs _ _ _ _ fun t ht => h t ht.at.at)

/-- **The result needs a call**: of `f` with the arguments `a`, at the place `t`. Scalar functions,
table functions, aggregates, window functions, and any of them inside a subquery that is
evaluated for a row of the result. (Calls made early: `Rel.Calls`.)

意味: 問い合わせの結果を求めるために必要な外部呼び出し。`t` は場所、`f` は相手、`a` は引数。 -/
inductive Rel.Needs (w : World) : Database → Rel → Choice → Site → Cells → Site → Callee → Args → Prop
  | rowwise {db : Database} {f consts is n q ch s out} {x : Row × Nat} : x ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows.zipIdx →
      Needs w db (.rowwise f consts is n q) ch s out ((s.at 1).at x.2) f ⟨consts, [Den.argRow is x.1]⟩
  | call {db : Database} {f consts args q ch s out r} {x : Row × Nat} : x ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows.zipIdx →
      fullRow? (cellsOf (exprsOf w.env out args) x.1.full) = some r →
      Needs w db (.call f consts args q) ch s out ((s.at 1).at x.2) f ⟨consts, [r]⟩
  | table {db : Database} {f consts q ch s out} : (q.den w db (ch.kid 0) (s.at 0) out).ok = true →
      Needs w db (.table f consts q) ch s out ((s.at 1).at 0) f
        ⟨consts, (ch.here.order 0).run (q.den w db (ch.kid 0) (s.at 0) out).rows⟩
  | agg {db : Database} {keys aggs q ch s out f consts args} {x : (Row × List Row) × Nat} {i : Nat} :
      (q.den w db (ch.kid 0) (s.at 0) out).ready (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args) = true →
      x ∈ (Den.keptGroups (exprsOf w.env out keys) (q.den w db (ch.kid 0) (s.at 0) out).rows).zipIdx →
      ((⟨.ext f consts, args⟩ : AggCall), i) ∈ aggs.zipIdx →
      Needs w db (.agg keys aggs q) ch s out ((s.at (1 + i)).at x.2) f
        ⟨consts, (ch.here.order (x.2 * aggs.length + i)).run (x.1.2.map (rowOf (exprsOf w.env out args)))⟩
  | window {db : Database} {part order f consts args q ch s out} {x : (Row × List Row) × Nat} :
      (q.den w db (ch.kid 0) (s.at 0) out).ready
        (exprsOf w.env out part ++ exprsOf w.env out (order.map (·.1)) ++ exprsOf w.env out args) = true →
      x ∈ (Den.groups (rowOf (exprsOf w.env out part)) (q.den w db (ch.kid 0) (s.at 0) out).rows).zipIdx →
      Needs w db (.window part order (.ext f consts) args q) ch s out ((s.at 1).at x.2) f
        ⟨consts, (Den.sorted (rowOf (exprsOf w.env out (order.map (·.1)))) (order.map (·.2)) (ch.here.order (2 * x.2)) x.1.2).map
          (rowOf (exprsOf w.env out args))⟩
  /-- An aggregate over the whole partition. -/
  | whole {db : Database} {part order f consts args q ch s out} {x : (Row × List Row) × Nat} :
      (q.den w db (ch.kid 0) (s.at 0) out).ready
        (exprsOf w.env out part ++ exprsOf w.env out (order.map (·.1)) ++ exprsOf w.env out args) = true →
      x ∈ (Den.groups (rowOf (exprsOf w.env out part)) (q.den w db (ch.kid 0) (s.at 0) out).rows).zipIdx →
      Needs w db (.window part order (.whole (.ext f consts)) args q) ch s out ((s.at 1).at x.2) f
        ⟨consts, (ch.here.order (2 * x.2 + 1)).run ((Den.sorted (rowOf (exprsOf w.env out (order.map (·.1)))) (order.map (·.2))
          (ch.here.order (2 * x.2)) x.1.2).map (rowOf (exprsOf w.env out args)))⟩
  /-- Inside a subquery, for a row of the result. -/
  | sub {db : Database} {k m sub q ch s out t f a} {x : Row × Nat} : x ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows.zipIdx →
      Needs w db sub (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full t f a → Needs w db (.apply k m sub q) ch s out t f a
  | input {db : Database} {q q' i s' ch s out t f a} : (q', i, s') ∈ q.inputs s → Needs w db q' (ch.kid i) s' out t f a →
      Needs w db q ch s out t f a
  /-- Inside an iteration the recursion starts with a new row. -/
  | round {db : Database} {d b st ch s out i seen new t f a} : Rel.Turns w db d b st ch s out i seen new → new ≠ [] → i < iterationLimit →
      Needs w (db.set workName new) st (ch.kid (i + 1)) ((s.at 1).at i) out t f a → Needs w db (.recur d b st) ch s out t f a

theorem Rel.inputs_under {q q' : Rel} {i : Nat} {s s' : Site} (h : (q', i, s') ∈ q.inputs s) : s.Under s' := by
  cases q <;> simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  case join | union => rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact s.under_kid _
  case filter => rw [h.2.2]; exact ⟨rfl, [], rfl⟩
  all_goals rw [h.2.2]; exact s.under_kid _

/-- A call is made at a place of the query. -/
theorem Rel.Needs.under {w : World} {db : Database} {q : Rel} {ch : Choice} {s t : Site} {out : Cells} {f : Callee} {a : Args}
    (h : q.Needs w db ch s out t f a) : s.Under t := by
  induction h with
  | input hi _ ih => exact (Rel.inputs_under hi).trans ih
  | sub _ _ ih | round _ _ _ _ ih => exact ih.at.at
  | _ => exact Site.under_at _ _ _

/-- What is computed at another place is computed as before. -/
theorem Rel.den_apart {w : World} {db : Database} {s t : Site} {i j : Nat} (hij : i ≠ j) (ht : (s.at j).Under t) (q : Rel)
    (ch : Choice) (out : Cells) (g : Callee) (b : Args) (o : Except Err Table) :
    q.den (w.answer t g b o) db ch (s.at i) out = q.den w db ch (s.at i) out := by
  refine Rel.den_local (w := w) (w' := w.answer t g b o) rfl db q ch _ out fun t' ht' => ?_
  funext g' b'
  have : t' ≠ t := fun e => Site.apart_under hij.symm ht (e ▸ ht')
  simp [World.answer, this]

/-- The input of the operator that calls is computed as before. -/
theorem Rel.den_answer {w : World} {db : Database} {s t : Site} {j : Nat} (hj : j ≠ 0) (ht : (s.at j).Under t) (q : Rel)
    (ch : Choice) (out : Cells) (g : Callee) (b : Args) (o : Except Err Table) :
    q.den (w.answer t g b o) db ch (s.at 0) out = q.den w db ch (s.at 0) out := by
  refine Rel.den_local (w := w) (w' := w.answer t g b o) rfl db q ch _ out fun t' ht' => ?_
  funext g' b'
  have : t' ≠ t := fun e => Site.apart_under hj ht (e ▸ ht')
  simp [World.answer, this]

/-- A window function whose call fails for one partition. -/
theorem Den.windowOf_errs {α β : Type} [DecidableEq β] {part : α → β} {order : α → Row} {dirs : List Dir}
    {sh : Nat → Shuffle α} {f : Nat → List α → Nat → EDen} {n : Nat → Nat} {rows : List α} {x : (β × List α) × Nat}
    (hx : x ∈ (Den.groups part rows).zipIdx) (hf : ∀ i, (f (n x.2) (Den.sorted order dirs (sh x.2) x.1.2) i).errs ≠ []) :
    (Den.windowOf part order dirs sh f n rows).flatMap (·.2.errs) ≠ [] := by
  intro hn
  obtain ⟨k, hk⟩ : ∃ r, r ∈ x.1.2 := by
    have hg := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨k, hk, he⟩ := List.mem_map.1 hg
    obtain ⟨r, hr, hrk⟩ := mem_keysOf.1 hk
    exact ⟨r, by rw [← he]; exact mem_groupOf.2 ⟨hr, hrk⟩⟩
  have hk := (sorted_perm order dirs (sh x.2) x.1.2).mem_iff.2 hk
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hk
  refine hf i (List.flatMap_eq_nil_iff.1 hn (k, f (n x.2) (Den.sorted order dirs (sh x.2) x.1.2) i) ?_)
  refine List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨(k, i), ?_, rfl⟩⟩
  exact List.mk_mem_zipIdx_iff_getElem?.2 ((List.getElem?_eq_getElem hi).trans (congrArg some he))

/-- If a needed call fails, the query may fail. -/
theorem Rel.Needs.fails {w : World} {db : Database} {q : Rel} {ch : Choice} {s t : Site} {out : Cells} {f : Callee} {a : Args}
    (h : q.Needs w db ch s out t f a) : (q.den (w.answer t f a (.error .external)) db ch s out).errs ≠ [] := by
  -- the input of the operator that calls is computed as before
  have same : ∀ {db : Database} (q : Rel) (ch : Choice) (s : Site) (out : Cells) (j i : Nat) (g : Callee) (b : Args), j ≠ 0 →
      q.den (w.answer ((s.at j).at i) g b (.error .external)) db ch (s.at 0) out = q.den w db ch (s.at 0) out := by
    intro db q ch s out j i g b hj
    refine Rel.den_local (w := w) (w' := w.answer ((s.at j).at i) g b (.error .external)) rfl db q ch _ out fun t ht => ?_
    funext g' b'
    have : t ≠ (s.at j).at i := fun e => Site.apart (Ne.symm hj) (e ▸ ht)
    simp [World.answer, this]
  have ans : ∀ t g b, (w.answer t g b (.error .external)).ext t g b = .error .external := fun t g b => by simp [World.answer]
  induction h with
  | @rowwise db f consts is n q ch s out x hx =>
    intro hn
    simp only [Rel.den, Den.rowwise, same q _ s out 1 _ _ _ Nat.one_ne_zero, List.append_eq_nil_iff] at hn
    have := List.flatMap_eq_nil_iff.1 hn.1.2 x hx
    simp only [extRun, ans] at this; cases this
  | @call db f consts args q ch s out r x hx hr =>
    intro hn
    simp only [Rel.den, Den.call, same q _ s out 1 _ _ _ Nat.one_ne_zero, List.append_eq_nil_iff] at hn
    have := hn.1
    simp only [Den.append, List.append_eq_nil_iff] at this
    have := List.flatMap_eq_nil_iff.1 this.1.2 x hx
    simp only [show (w.answer ((s.at 1).at x.2) f ⟨consts, [r]⟩ (.error .external)).env = w.env from rfl, hr, extRun, ans] at this
    cases this
  | @table db f consts q ch s out ho =>
    intro hn
    simp only [Rel.den, Den.table, same q _ s out 1 _ _ _ Nat.one_ne_zero, ho, ↓reduceIte, List.append_eq_nil_iff] at hn
    have := hn.1.2
    simp only [tableRun, extRun, ans] at this; cases this
  | @agg db keys aggs q ch s out f consts args x i hr hx ha =>
    intro hn
    generalize hw : w.answer _ f _ (.error .external) = w' at hn
    have henv : w'.env = w.env := by rw [← hw]; rfl
    have hq : q.den w' db (ch.kid 0) (s.at 0) out = q.den w db (ch.kid 0) (s.at 0) out := by
      rw [← hw]; exact same q _ s out (1 + i) _ _ _ (by omega)
    have hargs : (aggSpec w' aggs ch s out).args = (aggSpec w aggs ch s out).args := by simp only [aggSpec_args, henv]
    simp only [Rel.den, Den.agg, hq, henv, hargs, hr, Den.settle_true, Den.ready_ok hr, ↓reduceIte, List.append_eq_nil_iff] at hn
    have := List.flatMap_eq_nil_iff.1 hn.1.2 _ (List.mem_map_of_mem hx)
    have := List.flatMap_eq_nil_iff.1 this _ (List.mem_map_of_mem (List.mem_map_of_mem ha))
    simp only [AggFn.run, henv] at this
    rw [← hw, ans] at this; cases this
  | @window db part order f consts args q ch s out x hr hx =>
    intro hn
    simp only [Rel.den, Den.window, same q _ s out 1 _ _ _ Nat.one_ne_zero, List.append_eq_nil_iff] at hn
    generalize hw : w.answer _ f _ (.error .external) = w' at hn
    have henv : w'.env = w.env := by rw [← hw]; rfl
    simp only [henv, hr, Den.settle_true] at hn
    refine Den.windowOf_errs hx (fun i => ?_) hn.1.2
    simp only [winRun, WinFn.run, id]
    rw [← hw, ans]; simp
  | @whole db part order f consts args q ch s out x hr hx =>
    intro hn
    simp only [Rel.den, Den.window, same q _ s out 1 _ _ _ Nat.one_ne_zero, List.append_eq_nil_iff] at hn
    generalize hw : w.answer _ f _ (.error .external) = w' at hn
    have henv : w'.env = w.env := by rw [← hw]; rfl
    simp only [henv, hr, Den.settle_true] at hn
    refine Den.windowOf_errs hx (fun i => ?_) hn.1.2
    simp only [winRun, WinFn.run, AggFn.run, AggFn.external, ↓reduceIte, id]
    rw [← hw, ans]; simp [oneValue]
  | @sub db k m sub q ch s out t f a x hx hs ih =>
    refine Den.apply_errs (Den.append_kept_errs (x := x) ?_ (Den.subVal_errs ih))
    rw [Rel.den_answer Nat.one_ne_zero hs.under.at]; exact hx
  | input hi _ ih => exact Rel.errs_input hi (ih)
  | @round db d b st ch s out i seen new t f a ht hne hi hs ih =>
    intro hn
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ih
    -- the base and the iterations before it are computed as before
    have ht' : Rel.Turns (w.answer t f a (.error .external)) db d b st ch s out i seen new :=
      ht.agree (Rel.den_answer Nat.one_ne_zero hs.under.at _ _ _ _ _ _) fun k hk t' =>
        Rel.den_apart (Nat.ne_of_lt hk) hs.under _ _ _ _ _ _
    have hm : e ∈ ((Rel.recur d b st).den (w.answer t f a (.error .external)) db ch s out).errs := by
      rw [Rel.den]; exact Den.recur_errs_turn ht' hne hi he
    rw [hn] at hm; cases hm

/-- **A call the engine may make**, for the result or early. The early ones: a row that need not
be kept, a group or partition of an early table, an early table as a whole, a subquery for a row
that need not be kept, and a subquery started without an outer row. What the engine has early
at the input is that of the choices `ch`; by `Rel.meets_reach` and `Rel.early_late` every row and
every table of the reference (`Core.Early`) occurs so for some choices.

意味: エンジンが行うかもしれない外部呼び出し。結果に必要なものと、あとで条件が落とす行・グループ・区画・テーブルに
対して早く行うもの。早い呼び出しの番号 `i` は、結果のための呼び出しの番号より後ろの、任意の番号である。 -/
inductive Rel.Calls (w : World) : Database → Rel → Choice → Site → Cells → Site → Callee → Args → Prop
  | needed {db : Database} {q ch s out t f a} : q.Needs w db ch s out t f a → Calls w db q ch s out t f a
  | call {db : Database} {f consts args q ch s out c r i} : c ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach →
      (q.den w db (ch.kid 0) (s.at 0) out).rows.length ≤ i → fullRow? (cellsOf (exprsOf w.env out args) c) = some r →
      Calls w db (.call f consts args q) ch s out ((s.at 1).at i) f ⟨consts, [r]⟩
  | rowwise {db : Database} {f consts is m q ch s out c r i} : c ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach → Den.argRow? is c = some r →
      (q.den w db (ch.kid 0) (s.at 0) out).rows.length ≤ i →
      Calls w db (.rowwise f consts is m q) ch s out ((s.at 1).at i) f ⟨consts, [r]⟩
  | table {db : Database} {f consts q ch s out rows i} : fullRows? (q.den w db (ch.kid 0) (s.at 0) out).late = some rows → rows ≠ [] → 1 ≤ i →
      Calls w db (.table f consts q) ch s out ((s.at 1).at i) f ⟨consts, (ch.here.order i).run rows⟩
  | agg {db : Database} {keys aggs q ch s out f consts args g rows} {j i : Nat} :
      (Den.keptGroups (exprsOf w.env out keys) (q.den w db (ch.kid 0) (s.at 0) out).rows).length ≤ i →
      g ∈ Den.groups (cellsOf (exprsOf w.env out keys)) (q.den w db (ch.kid 0) (s.at 0) out).late →
      ((⟨.ext f consts, args⟩ : AggCall), j) ∈ aggs.zipIdx →
      fullRows? (g.2.map (cellsOf (exprsOf w.env out args))) = some rows →
      Calls w db (.agg keys aggs q) ch s out ((s.at (1 + j)).at i) f ⟨consts, (ch.here.order (i * aggs.length + j)).run rows⟩
  | window {db : Database} {part order f consts args q ch s out rows} {x : (Cells × List Cells) × Nat} {i : Nat} :
      (Den.keysOf (rowOf (exprsOf w.env out part)) (q.den w db (ch.kid 0) (s.at 0) out).rows).length ≤ i →
      x ∈ (Den.groups (cellsOf (exprsOf w.env out part)) (q.den w db (ch.kid 0) (s.at 0) out).late).zipIdx →
      fullRows? ((Den.sorted (Den.orderCells (exprsOf w.env out (order.map (·.1)))) (order.map (·.2)) (ch.here.early x.2)
        x.1.2).map (cellsOf (exprsOf w.env out args))) = some rows →
      Calls w db (.window part order (.ext f consts) args q) ch s out ((s.at 1).at i) f ⟨consts, rows⟩
  | whole {db : Database} {part order f consts args q ch s out rows} {x : (Cells × List Cells) × Nat} {i : Nat} :
      (Den.keysOf (rowOf (exprsOf w.env out part)) (q.den w db (ch.kid 0) (s.at 0) out).rows).length ≤ i →
      x ∈ (Den.groups (cellsOf (exprsOf w.env out part)) (q.den w db (ch.kid 0) (s.at 0) out).late).zipIdx →
      fullRows? ((Den.sorted (Den.orderCells (exprsOf w.env out (order.map (·.1)))) (order.map (·.2)) (ch.here.early x.2)
        x.1.2).map (cellsOf (exprsOf w.env out args))) = some rows →
      Calls w db (.window part order (.whole (.ext f consts)) args q) ch s out ((s.at 1).at i) f
        ⟨consts, (ch.here.order (2 * i + 1)).run rows⟩
  | sub {db : Database} {k m sub q ch s out t f a} {x : Row × Nat} : x ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows.zipIdx →
      Calls w db sub (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full t f a → Calls w db (.apply k m sub q) ch s out t f a
  | subEarly {db : Database} {k m sub q ch s out t f a c i} : c ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach →
      (q.den w db (ch.kid 0) (s.at 0) out).rows.length ≤ i →
      Calls w db sub (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c t f a → Calls w db (.apply k m sub q) ch s out t f a
  | subAlone {db : Database} {k m sub q ch s out t f a} : Calls w db sub (ch.kid (0 + 1)) ((s.at 1).at 0) (absent m) t f a →
      Calls w db (.apply k m sub q) ch s out t f a
  | input {db : Database} {q q' i s' ch s out t f a} : (q', i, s') ∈ q.inputs s → Calls w db q' (ch.kid i) s' out t f a →
      Calls w db q ch s out t f a
  /-- Inside an iteration the recursion starts with a new row. -/
  | round {db : Database} {d b st ch s out i seen new t f a} : Rel.Turns w db d b st ch s out i seen new → new ≠ [] → i < iterationLimit →
      Calls w (db.set workName new) st (ch.kid (i + 1)) ((s.at 1).at i) out t f a → Calls w db (.recur d b st) ch s out t f a

theorem Rel.Calls.under {w : World} {db : Database} {q : Rel} {ch : Choice} {s t : Site} {out : Cells} {f : Callee} {a : Args}
    (h : q.Calls w db ch s out t f a) : s.Under t := by
  induction h with
  | needed h => exact h.under
  | input hi _ ih => exact (Rel.inputs_under hi).trans ih
  | sub _ _ ih | subEarly _ _ _ ih | subAlone _ ih | round _ _ _ _ ih => exact ih.at.at
  | _ => exact Site.under_at _ _ _

theorem Choice.early_kid0 {ch c : Choice} {part : Nat → Part} {place : Nat → Nat} {sh : Nat → Shuffle Cells} :
    (ch.early part place sh (ch.setKid 0 c)).kid 0 = c := Choice.setKid_self ch c 0
theorem Choice.early_here {ch : Choice} {part : Nat → Part} {place : Nat → Nat} {sh : Nat → Shuffle Cells} {k : Nat → Choice} :
    (ch.early part place sh k).here = ⟨ch.here.order, sh, part, place, false⟩ := rfl

/-- An early partition whose window function fails. -/
theorem windowEarly_errs {w w' : World} {db : Database} {part args : List Expr} {order : List (Expr × Dir)} {f : WinFn} {q : Rel}
    {ch : Choice} {s : Site} {out : Cells} {x : (Cells × List Cells) × Nat} {i : Nat}
    (hq : q.den w' db (ch.kid 0) (s.at 0) out = q.den w db (ch.kid 0) (s.at 0) out) (he : w'.env = w.env)
    (hi : (Den.keysOf (rowOf (exprsOf w.env out part)) (q.den w db (ch.kid 0) (s.at 0) out).rows).length ≤ i)
    (hx : x ∈ (Den.groups (cellsOf (exprsOf w.env out part)) (q.den w db (ch.kid 0) (s.at 0) out).late).zipIdx)
    (hf : ∀ l, (Den.onCellRows (exprsOf w.env out args) (winRun w' f ch s i · l)
      (Den.sorted (Den.orderCells (exprsOf w.env out (order.map (·.1)))) (order.map (·.2)) (ch.here.early x.2) x.1.2)).errs ≠ []) :
    ∃ ch', ch.Same ch' ∧ ((Rel.window part order f args q).den w' db ch' s out).errs ≠ [] := by
  let t := (q.den w db (ch.kid 0) (s.at 0) out).late
  let b := (q.den w db (ch.kid 0) (s.at 0) out).ready
    (exprsOf w.env out part ++ exprsOf w.env out (order.map (·.1)) ++ exprsOf w.env out args)
  let K := (Den.keysOf (rowOf (exprsOf w.env out part)) ((q.den w db (ch.kid 0) (s.at 0) out).settle b (.pick t)).rows).length
  have hK : K ≤ i := by
    refine Nat.le_trans ?_ hi
    simp only [K, Den.settle_rows]
    cases b <;> simp [Den.keysOf]
  refine ⟨ch.early (fun _ => .pick t) (fun _ => i - K) ch.here.early (ch.setKid 0 (ch.kid 0)),
    Choice.early_same (Choice.setKid_same (.refl _)), fun hn => ?_⟩
  have ha : winRun w' f (ch.early (fun _ => .pick t) (fun _ => i - K) ch.here.early (ch.setKid 0 (ch.kid 0))) s =
    winRun w' f ch s := rfl
  simp only [Rel.den, Den.window, ha, List.append_eq_nil_iff] at hn
  have hn := hn.2
  simp only [Choice.early_kid0, Choice.early_here, hq, he, Den.settle_late (show (q.den w db (ch.kid 0) (s.at 0) out).late = t from rfl)] at hn
  refine Den.windowOf_errs hx (fun l => ?_) hn
  have : K + (i - K) = i := Nat.add_sub_cancel' hK
  show (Den.onCellRows (exprsOf w.env out args) (winRun w' f ch s (K + (i - K)) · l) _).errs ≠ []
  rw [this]; exact hf l

/-- **If a call the engine may make fails, the query may fail**: for some choices that give the
same result. -/
theorem Rel.Calls.fails {w : World} {db : Database} {q : Rel} {ch : Choice} {s t : Site} {out : Cells} {f : Callee} {a : Args}
    (h : q.Calls w db ch s out t f a) :
    ∃ ch', ch.Same ch' ∧ (q.den (w.answer t f a (.error .external)) db ch' s out).errs ≠ [] := by
  have ans : ∀ t g b, (w.answer t g b (.error .external)).ext t g b = .error .external := fun t g b => by simp [World.answer]
  have henv : ∀ t g b, (w.answer t g b (.error .external)).env = w.env := fun _ _ _ => rfl
  have same : ∀ {db : Database} (q : Rel) (ch : Choice) (s : Site) (out : Cells) (j i : Nat) (g : Callee) (b : Args), j ≠ 0 →
      q.den (w.answer ((s.at j).at i) g b (.error .external)) db ch (s.at 0) out = q.den w db ch (s.at 0) out :=
    fun q ch s out j i g b hj => Rel.den_answer hj ((s.at j).under_kid i) q ch out g b _
  induction h with
  | needed h => exact ⟨_, .refl _, h.fails⟩
  | @input db q q' i s' ch s out t f a hi _ ih =>
    obtain ⟨c, h, he⟩ := ih
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early (ch.setKid i c), Choice.early_same (Choice.setKid_same h),
      Rel.errs_input hi ?_⟩
    simpa only [Choice.early, Choice.kid, Choice.setKid_self] using he
  | @call db f consts args q ch s out c r i hc hi hr =>
    refine ⟨ch.early ch.here.part (fun _ => i - (q.den w db (ch.kid 0) (s.at 0) out).rows.length) ch.here.early ch.kid,
      Choice.early_same fun _ => .refl _, fun hn => ?_⟩
    simp only [Rel.den, Den.call, same q _ s out 1 _ _ _ Nat.one_ne_zero, List.append_eq_nil_iff] at hn
    refine Den.append_errs (one := callAt (w.answer ((s.at 1).at i) f ⟨consts, [r]⟩ (.error .external)) f consts
      (exprsOf w.env out args) s) (more := fun _ _ => []) hc hi ?_ hn.1
    simp only [callAt, hr, extRun, ans]; simp [oneValue]
  | @rowwise db f consts is m q ch s out x r i hc hr hi =>
    refine ⟨ch.early ch.here.part (fun _ => i - (q.den w db (ch.kid 0) (s.at 0) out).rows.length) ch.here.early ch.kid,
      Choice.early_same fun _ => .refl _, fun hn => ?_⟩
    simp only [Rel.den, Den.rowwise, same q _ s out 1 _ _ _ Nat.one_ne_zero, List.append_eq_nil_iff] at hn
    have hn := hn.2
    simp only [Choice.early, Choice.kid, Choice.here] at hn
    obtain ⟨j, hj, hc⟩ := List.mem_iff_getElem.1 hc
    have := List.flatMap_eq_nil_iff.1 hn _ (List.mk_mem_zipIdx_iff_getElem?.2 ((List.getElem?_eq_getElem hj).trans (congrArg some hc)))
    have hi' : (q.den w db (ch.kid 0) (s.at 0) out).rows.length + (i - (q.den w db (ch.kid 0) (s.at 0) out).rows.length) = i :=
      Nat.add_sub_cancel' hi
    simp only [Den.rowwiseErrs, hr, extRun] at this
    erw [hi', ans] at this
    cases this
  | @table db f consts q ch s out rows i hr hne hi =>
    refine ⟨ch.early (fun _ => .pick (q.den w db (ch.kid 0) (s.at 0) out).late) (fun _ => i - 1) default (ch.setKid 0 (ch.kid 0)),
      Choice.early_same (Choice.setKid_same (.refl _)), fun hn => ?_⟩
    generalize hw : w.answer _ f _ (.error .external) = w' at hn
    have hq : q.den w' db (ch.kid 0) (s.at 0) out = q.den w db (ch.kid 0) (s.at 0) out := by
      rw [← hw]; exact same q _ s out 1 _ _ _ Nat.one_ne_zero
    have ha : tableRun w' f consts (ch.early (fun _ => .pick (q.den w db (ch.kid 0) (s.at 0) out).late) (fun _ => i - 1) default
      (ch.setKid 0 (ch.kid 0))) s = tableRun w' f consts ch s := rfl
    simp only [Rel.den, Den.table, ha, List.append_eq_nil_iff] at hn
    have hn := hn.2
    simp only [Choice.early_kid0, Choice.early_here, hq, hr] at hn
    cases rows with
    | nil => exact absurd rfl hne
    | cons r rs =>
      simp only [Nat.add_sub_cancel' hi, tableRun, extRun] at hn
      rw [← hw, ans] at hn; cases hn
  | @agg db keys aggs q ch s out f consts args g rows j i hi hg hj hr =>
    let t := (q.den w db (ch.kid 0) (s.at 0) out).late
    generalize hw : w.answer _ f _ (.error .external) = w'
    have hq : q.den w' db (ch.kid 0) (s.at 0) out = q.den w db (ch.kid 0) (s.at 0) out := by
      rw [← hw]; exact same q _ s out (1 + j) _ _ _ (by omega)
    have he : w'.env = w.env := by rw [← hw]; rfl
    let b := (q.den w db (ch.kid 0) (s.at 0) out).ready (exprsOf w.env out keys ++ (aggSpec w' aggs ch s out).args)
    let K := (if ((q.den w db (ch.kid 0) (s.at 0) out).settle b (.pick t)).ok then (Den.keptGroups (exprsOf w.env out keys)
        ((q.den w db (ch.kid 0) (s.at 0) out).settle b (.pick t)).rows) else []).length
    have hK : K ≤ i := by
      refine Nat.le_trans ?_ hi
      simp only [K, Den.settle_ok, Den.settle_rows]
      cases b
      · simp
      · cases (q.den w db (ch.kid 0) (s.at 0) out).ok <;> simp
    refine ⟨ch.early (fun _ => .pick t) (fun _ => i - K) default (ch.setKid 0 (ch.kid 0)),
      Choice.early_same (Choice.setKid_same (.refl _)), fun hn => ?_⟩
    have ha : aggSpec w' aggs (ch.early (fun _ => .pick t) (fun _ => i - K) default (ch.setKid 0 (ch.kid 0))) s out =
      aggSpec w' aggs ch s out := rfl
    simp only [Rel.den, Den.agg, ha, List.append_eq_nil_iff] at hn
    have hn := hn.2
    simp only [Choice.early_kid0, Choice.early_here, hq, he, Den.settle_late (show (q.den w db (ch.kid 0) (s.at 0) out).late = t from rfl), List.length_map,
      List.length_zipIdx] at hn
    obtain ⟨l, hl, hc⟩ := List.mem_iff_getElem.1 hg
    have := List.flatMap_eq_nil_iff.1 hn _ (List.mem_map_of_mem
      (List.mk_mem_zipIdx_iff_getElem?.2 ((List.getElem?_eq_getElem hl).trans (congrArg some hc))))
    have : ((aggSpec w' aggs ch s out).early (K + (i - K)) g.2).flatMap (·.errs) = [] := this
    rw [Nat.add_sub_cancel' hK] at this
    have := List.flatMap_eq_nil_iff.1 this _ (List.mem_map_of_mem (List.mem_map_of_mem hj))
    simp only [Den.onCellRows, he, hr, AggFn.run] at this
    rw [← hw, ans] at this; cases this
  | @window db part order f consts args q ch s out rows x i hi hx hr =>
    generalize hw : w.answer _ f _ (.error .external) = w'
    have hq : q.den w' db (ch.kid 0) (s.at 0) out = q.den w db (ch.kid 0) (s.at 0) out := by
      rw [← hw]; exact same q _ s out 1 _ _ _ Nat.one_ne_zero
    have he : w'.env = w.env := by rw [← hw]; rfl
    obtain ⟨ch', h, hf⟩ := windowEarly_errs (f := .ext f consts) (args := args) (order := order) hq he hi hx (fun l => by
      simp only [Den.onCellRows, hr, winRun, WinFn.run]
      rw [← hw, ans]; simp)
    exact ⟨ch', h, hf⟩
  | @whole db part order f consts args q ch s out rows x i hi hx hr =>
    generalize hw : w.answer _ f _ (.error .external) = w'
    have hq : q.den w' db (ch.kid 0) (s.at 0) out = q.den w db (ch.kid 0) (s.at 0) out := by
      rw [← hw]; exact same q _ s out 1 _ _ _ Nat.one_ne_zero
    have he : w'.env = w.env := by rw [← hw]; rfl
    obtain ⟨ch', h, hf⟩ := windowEarly_errs (f := .whole (.ext f consts)) (args := args) (order := order) hq he hi hx (fun l => by
      simp only [Den.onCellRows, hr, winRun, WinFn.run, AggFn.run, AggFn.external, ↓reduceIte]
      rw [← hw, ans]; simp [oneValue])
    exact ⟨ch', h, hf⟩
  | @sub db k m sub q ch s out t f a x hx hs ih =>
    obtain ⟨c, h, he⟩ := ih
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early (ch.setKid (x.2 + 1 + 1) c),
      Choice.early_same (Choice.setKid_same h), Den.apply_errs (Den.append_kept_errs (x := x) ?_ (Den.subVal_errs ?_))⟩
    · rw [Rel.den_answer Nat.one_ne_zero hs.under.at]; exact hx
    · simpa only [Choice.early, Choice.kid, Choice.setKid_self] using he
  | @subEarly db k m sub q ch s out t f a c i hc hi hs ih =>
    obtain ⟨c', h', he⟩ := ih
    refine ⟨ch.early ch.here.part (fun _ => i - (q.den w db (ch.kid 0) (s.at 0) out).rows.length) ch.here.early
      (ch.setKid (i + 1 + 1) c'), Choice.early_same (Choice.setKid_same h'), Den.apply_errs ?_⟩
    have hk : (ch.early ch.here.part (fun _ => i - (q.den w db (ch.kid 0) (s.at 0) out).rows.length) ch.here.early
      (ch.setKid (i + 1 + 1) c')).kid 0 = ch.kid 0 := by simp [Choice.early, Choice.kid, Choice.setKid]
    rw [Rel.den_answer Nat.one_ne_zero hs.under.at, hk]
    refine Den.append_errs hc hi (Den.subVal_errs ?_)
    simpa only [Choice.early, Choice.kid, Choice.setKid_self] using he
  | @subAlone db k m sub q ch s out t f a _ ih =>
    obtain ⟨c, h, he⟩ := ih
    refine ⟨ch.early ch.here.part ch.here.place ch.here.early (ch.setKid 1 c),
      Choice.early_same (Choice.setKid_same h), fun hn => he ?_⟩
    simp only [Rel.den, Den.apply, List.append_eq_nil_iff] at hn
    exact Classical.byContradiction fun h => Den.subVal_errs h hn.2
  | @round db d b st ch s out i seen new t f a ht hne hi hs ih =>
    obtain ⟨c, h, he⟩ := ih
    obtain ⟨ch', hsame, hc, ho⟩ := Choice.with_kid h
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ he
    have ht' : Rel.Turns (w.answer t f a (.error .external)) db d b st ch' s out i seen new :=
      ht.agree (by rw [ho 0 (Nat.succ_ne_zero i).symm]; exact Rel.den_answer Nat.one_ne_zero hs.under.at _ _ _ _ _ _) fun k hk t' => by
        rw [ho (k + 1) (by omega)]; exact Rel.den_apart (Nat.ne_of_lt hk) hs.under _ _ _ _ _ _
    refine ⟨ch', hsame, fun hn => ?_⟩
    have hm : e ∈ ((Rel.recur d b st).den (w.answer t f a (.error .external)) db ch' s out).errs := by
      rw [← hc] at he; rw [Rel.den]; exact Den.recur_errs_turn ht' hne hi he
    rw [hn] at hm; cases hm

/-- One call fails instead; every contract that permits it is still kept, also one that promises
equal results for equal arguments: that clause speaks about results. -/
theorem World.Conforms.fail {w : World} {cs : List Contract} (h : w.Conforms cs) {f : Callee} {a : Args} (t : Site)
    (hf : ∀ c ∈ cs, c.callee = f → c.TypedArgs a → c.fails a) : (w.answer t f a (.error .external)).Conforms cs := by
  have ok : ∀ {s g b u}, (w.answer t f a (.error .external)).ext s g b = .ok u → w.ext s g b = .ok u := fun {s g b u} hu => by
    simp only [World.answer] at hu
    split at hu
    · cases hu
    · exact hu
  refine fun c hc => ⟨fun s b hb => ?_, fun k hk s s' b b' u u' hs h1 h2 hab hu hu' =>
    (h c hc).same k hk s s' b b' u u' hs h1 h2 hab (ok hu) (ok hu'), (h c hc).known⟩
  simp only [World.answer]
  split
  · rename_i e; obtain ⟨-, e, rfl⟩ := e; exact ⟨rfl, hf c hc e hb⟩
  · exact (h c hc).permits s b hb

/-- 題名: 結果に必要な呼び出しの失敗を契約が許すなら、正常な実行は証明できない

**A failure a contract permits reaches normal execution.** If the result needs a call, and
the contract does not exclude its failure for these arguments, then the query is not verified
in all conforming worlds, whatever the requirement says.

**契約が失敗を許す呼び出しを結果が必要とするなら、契約に従うすべての世界での正常な実行は成り立たない。** -/
theorem permitted_failure {w : World} {cs : List Contract} (hw : w.Conforms cs) {db : Database} {q : Rel} {post : Table → Prop}
    {node : String} {ch : Choice} {t : Site} {f : Callee} {a : Args} (hn : (q.push []).Needs w db ch (.top node) [] t f a)
    (hf : ∀ c ∈ cs, c.callee = f → c.TypedArgs a → c.fails a) :
    ¬ ∀ w' : World, w'.env = w.env → w'.Conforms cs → Holds w' q db post node := fun h =>
  (h (w.answer t f a (.error .external)) rfl (hw.fail t hf)).noFailure ⟨ch, hn.fails⟩

/-- 題名: エンジンが早く行いうる呼び出しの失敗を契約が許すなら、正常な実行は証明できない

**The same for a call the engine may make early.**

**契約が失敗を許す呼び出しを、エンジンが早く行うかもしれないなら、その行をあとで条件が落とすとしても、契約に従うすべての
世界での正常な実行は成り立たない。** 失敗を避けるには、その引数での失敗を契約が除くか、引数を条件式で安全な値にする。 -/
theorem permitted_failure_early {w : World} {cs : List Contract} (hw : w.Conforms cs) {db : Database} {q : Rel}
    {post : Table → Prop} {node : String} {ch : Choice} {t : Site} {f : Callee} {a : Args}
    (hn : (q.push []).Calls w db ch (.top node) [] t f a) (hf : ∀ c ∈ cs, c.callee = f → c.TypedArgs a → c.fails a) :
    ¬ ∀ w' : World, w'.env = w.env → w'.Conforms cs → Holds w' q db post node := fun h =>
  let ⟨ch', _, he⟩ := hn.fails
  (h (w.answer t f a (.error .external)) rfl (hw.fail t hf)).noFailure ⟨ch', he⟩

end Flowtract.GoogleSql.Core
