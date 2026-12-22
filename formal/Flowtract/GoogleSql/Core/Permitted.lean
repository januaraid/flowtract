import Flowtract.GoogleSql.Core.Early

/-!
# Flowtract.GoogleSql.Core.Permitted — a failure a contract permits reaches the pipeline

A contract that does not exclude the failure of a call for some arguments permits it. If the
result of a query needs such a call, normal execution cannot be proved: there is a world that
conforms to every contract and in which the query may fail (`permitted_failure`). So the
clause `fails` cannot be forgotten without a consequence; its default permits every failure.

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

/-- **An operator calls at places of its own only**: two worlds that agree there give it the
same meaning. -/
theorem Rel.den_local {w w' : World} (he : w'.env = w.env) (db : Database) : ∀ (q : Rel) (ch : Choice) (s : Site) (out : Cells),
    (∀ t, s.Under t → w'.ext t = w.ext t) → q.den w' db ch s out = q.den w db ch s out := by
  intro q
  induction q with
  | scan n => exact fun _ _ _ _ => rfl
  | values ts rows => exact fun _ _ _ _ => rfl
  | filter p q ih => exact fun ch s out h => by simp only [Rel.den, he, ih _ _ _ h]
  | project es q ih => exact fun ch s out h => by simp only [Rel.den, he, ih _ (s.at 0) _ fun t ht => h t ht.at]
  | unnest e o q ih => exact fun ch s out h => by simp only [Rel.den, he, ih _ (s.at 0) _ fun t ht => h t ht.at]
  | distinct q ih => exact fun ch s out h => by simp only [Rel.den, ih _ (s.at 0) _ fun t ht => h t ht.at]
  | limit order n q ih => exact fun ch s out h => by simp only [Rel.den, he, ih _ (s.at 0) _ fun t ht => h t ht.at]
  | join k wl wr on l r ihl ihr =>
    intro ch s out h
    simp only [Rel.den, he, ihl _ (s.at 0) _ fun t ht => h t ht.at, ihr _ (s.at 1) _ fun t ht => h t ht.at]
  | union l r ihl ihr =>
    intro ch s out h
    simp only [Rel.den, ihl _ (s.at 0) _ fun t ht => h t ht.at, ihr _ (s.at 1) _ fun t ht => h t ht.at]
  | agg keys aggs q ih =>
    intro ch s out h
    have ha : aggSpec w' aggs ch s out = aggSpec w aggs ch s out := by
      unfold aggSpec
      refine List.map_congr_left fun a _ => ?_
      rw [he]
      refine congrArg _ (funext fun i => funext fun rows => ?_)
      cases a.1.fn <;> simp only [AggFn.run, h _ (s.under_at _ _)]
    simp only [Rel.den, he, ha, ih _ (s.at 0) _ fun t ht => h t ht.at]
  | window part order f args q ih =>
    intro ch s out h
    have ha : winRun w' f ch s = winRun w f ch s := by
      funext j rows i
      unfold winRun
      cases f with
      | whole a => cases a <;> simp only [WinFn.run, AggFn.run, h _ (s.under_at _ _)]
      | _ => simp only [WinFn.run, h _ (s.under_at _ _)]
    simp only [Rel.den, he, ha, ih _ (s.at 0) _ fun t ht => h t ht.at]
  | apply k n sub q ihs ih =>
    intro ch s out h
    have : (fun i c => sub.den w' db (ch.kid (i + 1)) ((s.at 1).at i) c) =
        fun i c => sub.den w db (ch.kid (i + 1)) ((s.at 1).at i) c :=
      funext fun i => funext fun c => ihs _ _ _ fun t ht => h t ht.at.at
    simp only [Rel.den, this, ih _ (s.at 0) _ fun t ht => h t ht.at]
  | call f consts args q ih =>
    intro ch s out h
    have : extRun w' f consts s = extRun w f consts s := funext fun i => by unfold extRun; rw [h _ (s.under_at _ _)]
    simp only [Rel.den, he, this, ih _ (s.at 0) _ fun t ht => h t ht.at]
  | rowwise f consts n q ih =>
    intro ch s out h
    have : extRun w' f consts s = extRun w f consts s := funext fun i => by unfold extRun; rw [h _ (s.under_at _ _)]
    simp only [Rel.den, this, ih _ (s.at 0) _ fun t ht => h t ht.at]
  | table f consts q ih =>
    intro ch s out h
    have : tableRun w' f consts ch s = tableRun w f consts ch s := by
      unfold tableRun extRun; funext i; rw [h _ (s.under_at _ _)]
    simp only [Rel.den, this, ih _ (s.at 0) _ fun t ht => h t ht.at]

/-- **The result needs a call**: of `f` with the arguments `a`, at the place `t`. Scalar functions,
table functions and aggregates; calls inside a subquery, of a window function and those made
early are left out here.

意味: 問い合わせの結果を求めるために必要な外部呼び出し。`t` は場所、`f` は相手、`a` は引数。 -/
inductive Rel.Needs (w : World) (db : Database) : Rel → Choice → Site → Cells → Site → Callee → Args → Prop
  | rowwise {f consts n q ch s out} {x : Row × Nat} : x ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows.zipIdx →
      Needs w db (.rowwise f consts n q) ch s out ((s.at 1).at x.2) f ⟨consts, [x.1]⟩
  | call {f consts args q ch s out r} {x : Row × Nat} : x ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows.zipIdx →
      fullRow? (cellsOf (exprsOf w.env out args) x.1.full) = some r →
      Needs w db (.call f consts args q) ch s out ((s.at 1).at x.2) f ⟨consts, [r]⟩
  | table {f consts q ch s out} : (q.den w db (ch.kid 0) (s.at 0) out).ok = true →
      Needs w db (.table f consts q) ch s out ((s.at 1).at 0) f
        ⟨consts, (ch.here.order 0).run (q.den w db (ch.kid 0) (s.at 0) out).rows⟩
  | agg {keys aggs q ch s out f consts args} {x : (Row × List Row) × Nat} {i : Nat} :
      (q.den w db (ch.kid 0) (s.at 0) out).ready (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args) = true →
      x ∈ (Den.keptGroups (exprsOf w.env out keys) (q.den w db (ch.kid 0) (s.at 0) out).rows).zipIdx →
      ((⟨.ext f consts, args⟩ : AggCall), i) ∈ aggs.zipIdx →
      Needs w db (.agg keys aggs q) ch s out ((s.at (1 + i)).at x.2) f
        ⟨consts, (ch.here.order (x.2 * aggs.length + i)).run (x.1.2.map (rowOf (exprsOf w.env out args)))⟩
  | input {q q' i s' ch s out t f a} : (q', i, s') ∈ q.inputs s → Needs w db q' (ch.kid i) s' out t f a →
      Needs w db q ch s out t f a

/-- If a needed call fails, the query may fail. -/
theorem Rel.Needs.fails {w : World} {db : Database} {q : Rel} {ch : Choice} {s t : Site} {out : Cells} {f : Callee} {a : Args}
    (h : q.Needs w db ch s out t f a) : (q.den (w.answer t f a (.error .external)) db ch s out).errs ≠ [] := by
  -- the input of the operator that calls is computed as before
  have same : ∀ (q : Rel) (ch : Choice) (s : Site) (out : Cells) (j i : Nat) (g : Callee) (b : Args), j ≠ 0 →
      q.den (w.answer ((s.at j).at i) g b (.error .external)) db ch (s.at 0) out = q.den w db ch (s.at 0) out := by
    intro q ch s out j i g b hj
    refine Rel.den_local (w := w) (w' := w.answer ((s.at j).at i) g b (.error .external)) rfl db q ch _ out fun t ht => ?_
    funext g' b'
    have : t ≠ (s.at j).at i := fun e => Site.apart (Ne.symm hj) (e ▸ ht)
    simp [World.answer, this]
  have ans : ∀ t g b, (w.answer t g b (.error .external)).ext t g b = .error .external := fun t g b => by simp [World.answer]
  induction h with
  | @rowwise f consts n q ch s out x hx =>
    intro hn
    simp only [Rel.den, Den.rowwise, same q _ s out 1 _ _ _ Nat.one_ne_zero, List.append_eq_nil_iff] at hn
    have := List.flatMap_eq_nil_iff.1 hn.1.2 x hx
    simp only [extRun, ans] at this; cases this
  | @call f consts args q ch s out r x hx hr =>
    intro hn
    simp only [Rel.den, Den.call, same q _ s out 1 _ _ _ Nat.one_ne_zero, List.append_eq_nil_iff] at hn
    have := hn.1
    simp only [Den.append, List.append_eq_nil_iff] at this
    have := List.flatMap_eq_nil_iff.1 this.1.2 x hx
    simp only [show (w.answer ((s.at 1).at x.2) f ⟨consts, [r]⟩ (.error .external)).env = w.env from rfl, hr, extRun, ans] at this
    cases this
  | @table f consts q ch s out ho =>
    intro hn
    simp only [Rel.den, Den.table, same q _ s out 1 _ _ _ Nat.one_ne_zero, ho, ↓reduceIte, List.append_eq_nil_iff] at hn
    have := hn.1.2
    simp only [tableRun, extRun, ans] at this; cases this
  | @agg keys aggs q ch s out f consts args x i hr hx ha =>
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
  | input hi _ ih => exact Rel.errs_input hi (ih)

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
    (h c hc).same k hk s s' b b' u u' hs h1 h2 hab (ok hu) (ok hu')⟩
  simp only [World.answer]
  split
  · rename_i e; obtain ⟨-, e, rfl⟩ := e; exact ⟨rfl, hf c hc e hb⟩
  · exact (h c hc).permits s b hb

/-- **A failure a contract permits reaches normal execution.** If the result needs a call, and
the contract does not exclude its failure for these arguments, then the query is not verified
in all conforming worlds, whatever the requirement says.

**契約が失敗を許す呼び出しを結果が必要とするなら、契約に従うすべての世界での正常な実行は成り立たない。** -/
theorem permitted_failure {w : World} {cs : List Contract} (hw : w.Conforms cs) {db : Database} {q : Rel} {post : Table → Prop}
    {node : String} {ch : Choice} {t : Site} {f : Callee} {a : Args} (hn : (q.push []).Needs w db ch ⟨node, []⟩ [] t f a)
    (hf : ∀ c ∈ cs, c.callee = f → c.TypedArgs a → c.fails a) :
    ¬ ∀ w' : World, w'.env = w.env → w'.Conforms cs → Holds w' q db post node := fun h =>
  (h (w.answer t f a (.error .external)) rfl (hw.fail t hf)).noFailure ⟨ch, hn.fails⟩

end Flowtract.GoogleSql.Core
