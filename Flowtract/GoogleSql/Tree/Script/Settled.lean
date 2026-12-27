import Flowtract.GoogleSql.Tree.Script.ActsNode
import Flowtract.GoogleSql.Tree.Script.Stored
import Flowtract.GoogleSql.Tree.Filled

/-!
# Flowtract.GoogleSql.Tree.Script.Settled — expressions on the rows of a result only

`Scan.settled` puts a recursion that adds nothing between a query and the expressions above it. In the meaning of the documents this changes
no result (`settled_lax`): the rows are those of the query, and it fails exactly when the query fails. So a statement with it permits what the
statement without it permits (`insert_settled`, `update_settled`, `acts_settled`). What it changes is which rows an engine may compute early, which is no
part of this meaning and is stated for the core (`Core.Rel.passes`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

variable {M : Meaning} {T : Tables} {t : Target} {x : Ctx} {o : Asn}

/-! ## The columns every row has -/

/-- 意味: 行 `r` に、番号が `is` の列の値がすべてあること。 -/
def Asn.Has (is : List ColId) (r : Asn) : Prop := ∀ i ∈ is, ∃ v, r i = some v

theorem has_only {is js : List ColId} {r : Asn} (h : r.Has js) : (r.only is).Has (is.filter (· ∈ js)) := fun i hi => by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
  rw [only_of h1]; exact h i (by simpa using h2)

theorem has_delivered {h : Head} {k l : List Asn} {js : List ColId} (hd : Delivered h k l) (hk : ∀ r ∈ k, r.Has js) :
    ∀ r ∈ l, r.Has (h.ids.filter (· ∈ js)) := fun r hr => by
  have h1 : r ∈ k.map (Asn.only h.ids) := by
    unfold Delivered at hd
    split at hd
    · exact hd ▸ hr
    · exact hd.mem_iff.1 hr
  obtain ⟨q, h2, rfl⟩ := List.mem_map.1 h1
  exact has_only (hk q h2)

/-- 意味: `W` が、WITH で見えている問い合わせの列の数を、正しく述べること。 -/
def Counts (W : List (String × Nat)) (x : Ctx) : Prop :=
  ∀ n k, W.lookup n = some k → ∀ s o' x', x.withs.lookup n = some (s, o', x') → s.head.ids.length = k

theorem Counts.nil : Counts [] x := fun _ _ h => by cases h

theorem Counts.addAll {o : Asn} : ∀ {es : List (String × Scan)} {W : List (String × Nat)} {x : Ctx}, Counts W x →
    Counts (es.foldl (fun W e => (e.1, e.2.head.ids.length) :: W) W) (x.addAll o es)
  | [], _, _, h => h
  | e :: es, W, x, h => by
    have h1 : Counts ((e.1, e.2.head.ids.length) :: W) (x.add e.1 e.2 o) := fun n k hk s o' x' hs => by
      simp only [Ctx.add, Ctx.withs, List.lookup_cons] at hk hs
      cases hn : n == e.1 with
      | true => rw [hn] at hk hs; cases hk; cases hs; rfl
      | false => rw [hn] at hk hs; exact h n k hk s o' x' hs
    exact Counts.addAll (es := es) h1

theorem has_of {ids : List ColId} {v : List Value} (h : ids.length = v.length) : (Asn.of ids v).Has ids := fun _ hi => of_some h hi

theorem has_rows {ids : List ColId} {vs : List (List Value)} {l : List Asn} (h : l.Perm (vs.map (Asn.of ids))) (hl : ∀ v ∈ vs, v.length = ids.length) :
    ∀ r ∈ l, r.Has ids := fun r hr => by
  obtain ⟨v, h1, rfl⟩ := List.mem_map.1 (h.mem_iff.1 hr)
  exact has_of (hl v h1).symm

theorem inputs_length {n : Nat} : ∀ {is : List (Scan × List Col)} {vs : List (List Value)}, Inputs.Ev M x o is (.ok vs) →
    (∀ i ∈ is, (kept i.2).length = n) → ∀ v ∈ vs, v.length = n := by
  intro h hn v hv
  obtain ⟨vss, h1, rfl⟩ := inputs_ok.1 h
  obtain ⟨w, h2, h3⟩ := List.mem_flatten.1 hv
  obtain ⟨i, h4, l, _, h5⟩ := each_left' h1 w h2
  obtain ⟨r, _, h6⟩ := each_left' (each_mapM.1 h5) v h3
  rw [vals_length h6, List.length_map, hn i h4]
where
  each_left' {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, Each R l m → ∀ b ∈ m, ∃ a ∈ l, R a b
    | [], [], _, _, h => by cases h
    | [], _ :: _, h, _, _ => h.elim
    | a :: l, b :: m, h, c, hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨a, List.mem_cons_self, h.1⟩
      · obtain ⟨d, h1, h2⟩ := each_left' h.2 c hc; exact ⟨d, List.mem_cons_of_mem _ h1, h2⟩

theorem rounds_length {st : List (Scan × List Col)} {n : Nat} (hs : ∀ i ∈ st, (kept i.2).length = n) {x : Ctx} {o : Asn} :
    ∀ {f : Nat} {seen new res}, Rounds.Ev M x o st f seen new res → (∀ v ∈ seen, v.length = n) → ∀ r, res = .ok r → ∀ v ∈ r, v.length = n
  | _, _, _, _, .done, h, _, e => by cases e; exact h
  | _, _, _, _, .next _ h1 h2, h, r, e => rounds_length hs h2 (fun v hv => (List.mem_append.1 hv).elim (h v) (inputs_length h1 hs v)) r e
  | _, _, _, _, .err .., _, _, e => by cases e
  | _, _, _, _, .limit .., _, _, e => by cases e

theorem keep_sub {p : Option Expr} {l k : List Asn} (h : Keep.Ev M x o p l (.ok k)) : ∀ r ∈ k, r ∈ l := by
  cases p with
  | none => cases h; exact fun _ h => h
  | some p =>
    obtain ⟨vs, _, rfl⟩ := keep_ok.1 h
    intro r hr
    obtain ⟨q, h1, rfl⟩ := List.mem_map.1 hr
    exact (List.of_mem_zip (List.mem_filter.1 h1).1).1

theorem parts_has {is : List OrderItem} {w : Col × Win} {js : List ColId} : ∀ {ps : List (List Asn)} {l : List Asn}, Parts.Ev M x o is w ps (.ok l) →
    (∀ p ∈ ps, ∀ r ∈ p, r.Has js) → ∀ r ∈ l, r.Has js
  | [], _, h, _ => by cases h; simp
  | p :: ps, _, h, hp => by
    cases h with
    | cons h1 h2 =>
      intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        rw [List.getElem_zipWith]
        exact fun j hj => with_left (hp p List.mem_cons_self _ (List.getElem_mem _) j hj)
      · exact parts_has h2 (fun q hq => hp q (List.mem_cons_of_mem _ hq)) r hr

theorem wins_has {js : List ColId} : ∀ {ws : List (List (Col × Bool) × List OrderItem × Col × Win)} {l k : List Asn}, Wins.Ev M x o ws l (.ok k) →
    (∀ r ∈ l, r.Has js) → ∀ r ∈ k, r.Has js
  | [], _, _, h, hl => by cases h; exact hl
  | _ :: ws, _, _, h, hl => by
    cases h with
    | cons h1 h2 h3 =>
      exact wins_has h3 (parts_has h2 fun p hp r hr => hl r (h1.1.mem_iff.1 (List.mem_flatten.2 ⟨p, hp, hr⟩)))

theorem unnest_has {a : Expr} {cs : List ColId} {on : Option Expr} {out : Bool} {js : List ColId} : ∀ {l k : List Asn}, Unnest.Ev M x o a cs on out l (.ok k) →
    (∀ r ∈ l, r.Has js) → ∀ r ∈ k, r.Has js
  | [], _, h, _ => by cases h; simp
  | q :: l, _, h, hl => by
    cases h with
    | cons h1 h2 h3 =>
      intro r hr
      have hq := hl q List.mem_cons_self
      rcases List.mem_append.1 hr with hr | hr
      · split at hr
        · cases List.mem_singleton.1 hr; exact fun j hj => with_left (hq j hj)
        · obtain ⟨e, _, rfl⟩ := List.mem_map.1 (keep_sub h2 r hr); exact fun j hj => with_left (hq j hj)
      · exact unnest_has h3 (fun p hp => hl p (List.mem_cons_of_mem _ hp)) r hr

theorem groups_has {cs : List ColId} {as : List (Col × Agg)} {keyed : List (Asn × List Value)} : ∀ {ks : List (List Value)} {l : List Asn},
    Groups.Ev M x o cs as keyed ks (.ok l) → (∀ k ∈ ks, k.length = cs.length) → ∀ r ∈ l, r.Has (cs ++ as.map (·.1.id))
  | [], _, h, _ => by cases h; simp
  | k :: ks, _, h, hk => by
    cases h with
    | cons h1 h2 =>
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · intro i hi
        rcases List.mem_append.1 hi with hi | hi
        · exact with_left (of_some (hk k List.mem_cons_self).symm hi)
        · exact with_right (of_some (by rw [List.length_map]; exact aggs_length h1) hi)
      · exact groups_has h2 (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) r hr
where
  aggs_length : ∀ {as : List (Col × Agg)} {rows : List Asn} {vs : List Value}, Aggs.Ev M x o as rows (.ok vs) → as.length = vs.length
    | [], _, _, h => by cases h; rfl
    | _ :: _, _, _, h => by cases h with | cons _ h2 => simp [aggs_length h2]

theorem argRows_length {as : List Expr} : ∀ {l : List Asn} {kv : List (List Value)}, ArgRows.Ev M x o as l (.ok kv) → ∀ k ∈ kv, k.length = as.length
  | [], _, h => by cases h; simp
  | _ :: _, _, h => by
    cases h with
    | cons h1 h2 =>
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact Exprs.ev_length h1
      · exact argRows_length h2 k hk

theorem pairs_has {on : Option Expr} {k : Bool} {n : Asn} {il ir : List ColId} {rs : List Asn} (hr : ∀ r ∈ rs, r.Has ir) (hn : n.Has ir) :
    ∀ {ls ps : List Asn} {hits}, Pairs.Ev M x o on k n ls rs (.ok (ps, hits)) → (∀ r ∈ ls, r.Has il) → ∀ r ∈ ps, r.Has (il ++ ir)
  | [], _, _, h, _ => by cases h; simp
  | a :: ls, _, _, h, hl => by
    cases h with
    | cons h1 h2 =>
      intro r hr'
      have both : ∀ {b : Asn}, b.Has ir → (a.with b).Has (il ++ ir) := fun hb i hi =>
        (List.mem_append.1 hi).elim (fun hi => with_left (hl a List.mem_cons_self i hi)) fun hi => with_right (hb i hi)
      rcases List.mem_append.1 hr' with hr' | hr'
      · split at hr'
        · obtain ⟨b, h3, rfl⟩ := List.mem_map.1 hr'
          exact both (hr _ (List.of_mem_zip (List.mem_filter.1 h3).1).1)
        · split at hr'
          · cases List.mem_singleton.1 hr'; exact both hn
          · cases hr'
      · exact pairs_has hr hn h2 (fun r hr => hl r (List.mem_cons_of_mem _ hr)) r hr'

theorem has_null (h : Head) : (nullRow h).Has h.ids := has_of (by simp)

theorem has_sub {is js : List ColId} {r : Asn} (h : r.Has js) (hs : ∀ i ∈ is, i ∈ js) : r.Has is := fun i hi => h i (hs i hi)

theorem gives_sub {W : List (String × Nat)} (s : Scan) : ∀ i ∈ s.gives W, i ∈ s.head.ids := by
  intro i hi
  unfold Scan.gives at hi
  split at hi <;> first
    | exact (List.mem_filter.1 hi).1
    | (split at hi <;> first | exact hi | cases hi)
    | cases hi

theorem setRows_from {k : String} {vss : List (List (List Value))} {ds : List (List Value)} (h : SetRows k vss ds) : ∀ v ∈ ds, ∃ vs ∈ vss, v ∈ vs := by
  intro v hv
  obtain ⟨_, h⟩ := h
  split at h
  · exact ⟨_, List.mem_cons_self, ((h v).1 hv).1⟩
  · exact ⟨_, List.mem_cons_self, ((h v).1 hv).1⟩
  · exact h.elim

theorem table_has {W : List (String × Nat)} {h : Head} {n a : String} {is : List Nat} {l : List Asn} (he : Scan.Ev M x o (.table h n a is) (.ok l)) :
    ∀ r ∈ l, r.Has ((Scan.table h n a is).gives W) := by
  simp only [Scan.gives]
  split
  · rename_i hl
    cases he with
    | table h1 h2 h3 =>
      refine has_rows h3 fun v hv => ?_
      obtain ⟨r, _, h4⟩ := inputs_length.each_left' (each_mapM.1 h2) v hv
      rw [← hl]; exact (Core.Each.length (each_mapM.1 h4)).symm
  · simp [Asn.Has]

/-- 題名: 走査の形から分かる列の値は、結果のどの行にもある -/
theorem gives_ev : ∀ (s : Scan) {W : List (String × Nat)} {x : Ctx} {o : Asn} {l : List Asn}, Counts W x → Scan.Ev M x o s (.ok l) → ∀ r ∈ l, r.Has (s.gives W)
  | .singleRow _, _, _, _, _, _, _ | .pivot .., _, _, _, _, _, _ | .unpivot .., _, _, _, _, _, _ => fun _ _ _ h => by simp [Scan.gives] at h
  | .table h n a is, W, x, o, l, hW, he => table_has he
  | .filter h i p, W, x, o, l, hW, he => by
    cases he with
    | filter h1 h2 h3 => exact has_delivered h3 fun r hr => gives_ev i hW h1 r (keep_sub h2 r hr)
  | .orderBy h i is, W, x, o, l, hW, he => by
    cases he with
    | orderBy h1 h2 h3 => exact has_delivered h3 fun r hr => gives_ev i hW h1 r (h2.1.mem_iff.1 hr)
  | .limit h i c d, W, x, o, l, hW, he => by
    cases he with
    | limit h1 h2 h3 h4 =>
      refine has_delivered h4 fun r hr => gives_ev i hW h1 r ?_
      simp only at hr
      split at hr
      · exact List.mem_of_mem_drop (List.mem_of_mem_take hr)
      · exact List.mem_of_mem_drop hr
  | .sample h i m z u, W, x, o, l, hW, he => by
    cases he with
    | sample h1 h2 h3 => exact has_delivered h3 fun r hr => gives_ev i hW h1 r (h2.subset hr)
  | .project h cs i, W, x, o, l, hW, he => by
    cases he with
    | project h1 h2 h3 =>
      refine has_delivered h3 fun r hr => ?_
      obtain ⟨q, hq, vs, h4, rfl⟩ := inputs_length.each_left' (computed_ok.1 h2) r hr
      intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · exact with_right (of_some (by rw [Exprs.ev_length h4]; simp) hj)
      · exact with_left (gives_ev i hW h1 q hq j hj)
  | .join h k a b on u, W, x, o, l, hW, he => by
    cases he with
    | join h0 h1 h2 h3 h4 =>
      have ha := gives_ev a hW h1
      have hb := gives_ev b hW h2
      refine has_delivered h4 fun r hr => ?_
      rcases List.mem_append.1 hr with hr | hr
      · exact pairs_has hb (has_sub (has_null _) (gives_sub b)) h3 ha r hr
      · split at hr
        · obtain ⟨q, h5, rfl⟩ := List.mem_map.1 hr
          have h6 := (List.mem_filter.1 h5).1
          have h7 := List.mem_map_of_mem (f := (·.1)) h6
          rw [List.zipIdx_map_fst] at h7
          exact fun i hi => (List.mem_append.1 hi).elim (fun hi => with_left (has_null _ i (gives_sub a i hi))) fun hi => with_right (hb _ h7 i hi)
        · cases hr
  | .aggregate h i ks as, W, x, o, l, hW, he => by
    cases he with
    | aggregate h1 h2 h3 h4 h5 =>
      refine has_delivered h5 (groups_has h4 fun k hk => ?_)
      split at h3
      · rename_i e; subst e h3; simp only [List.mem_singleton] at hk; subst hk; rfl
      · rw [argRows_length h2 k ((h3.2 k).1 hk)]; simp
  | .grouping h _ _ _ _ _ b, W, x, o, l, hW, he => by
    cases he with
    | grouping h1 h2 => exact same_rows (gives_ev b hW h1) h2
  | .keyed h _ b, W, x, o, l, hW, he => by
    cases he with
    | keyed h1 h2 => exact same_rows (gives_ev b hW h1) h2
  | .withs h es q, W, x, o, l, hW, he => by
    cases he with
    | withs h1 h2 => exact same_rows (gives_ev q hW.addAll h1) h2
  | .analytic h i gs, W, x, o, l, hW, he => by
    cases he with
    | analytic h1 h2 h3 => exact has_delivered h3 (wins_has h2 (gives_ev i hW h1))
  | .setOp h k is, W, x, o, l, hW, he => by
    simp only [Scan.gives]
    split
    · rename_i hl
      simp only [List.all_eq_true, decide_eq_true_eq] at hl
      cases he with
      | unionAll h1 h2 => exact has_rows h2 (inputs_length h1 hl)
      | unionDistinct h1 h2 h3 => exact has_rows (.refl _) fun v hv => inputs_length h1 hl v ((h3 v).1 hv)
      | setRows h1 h2 h3 =>
        refine has_rows (.refl _) fun v hv => ?_
        obtain ⟨vs, h5, h6⟩ := setRows_from h3 v hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h5
        have hj' : j < is.length := h1 ▸ hj
        exact inputs_length (h2 j _ _ (List.getElem?_eq_getElem hj') (List.getElem?_eq_getElem hj)) (by simpa using hl _ (List.getElem_mem hj')) v h6
    · simp [Asn.Has]
  | .array h (some i) as cs off on out, W, x, o, l, hW, he => by
    cases he with
    | array h1 h2 h3 =>
      cases h1 with
      | some h1 => exact has_delivered h3 (unnest_has h2 (gives_ev i hW h1))
  | .array h none as cs off on out, _, _, _, _, _, _ => fun _ _ _ h => by simp [Scan.gives] at h
  | .withRef h n, W, x, o, l, hW, he => by
    simp only [Scan.gives]
    split
    · rename_i hl
      cases he with
      | withRef h1 h2 h3 h4 =>
        refine has_rows h4 fun v hv => ?_
        obtain ⟨r, _, h5⟩ := inputs_length.each_left' (each_mapM.1 h3) v hv
        rw [vals_length h5]; exact hW n _ hl _ _ _ h1
    · simp [Asn.Has]
  | .recursive h b st, W, x, o, l, hW, he => by
    simp only [Scan.gives]
    split
    · rename_i hl
      simp only [List.all_eq_true, decide_eq_true_eq, List.mem_append] at hl
      cases he with
      | recursive h1 h2 h3 => exact has_rows h3 (rounds_length (fun i hi => hl i (.inr hi)) h2 (inputs_length h1 fun i hi => hl i (.inl hi)) _ rfl)
    · simp [Asn.Has]
  | .recursiveRef h, W, x, o, l, hW, he => by
    simp only [Scan.gives]
    split
    · rename_i hl
      cases he with
      | recursiveRef he =>
        have := table_has (W := W) he
        simpa only [Scan.gives, hl, ite_true] using this
    · simp [Asn.Has]
  | .tvf h n a rs out as is sig, W, x, o, l, hW, he => by
    simp only [Scan.gives]
    split
    · rename_i hl
      cases he with
      | tvf h1 h2 h3 h4 h5 =>
        refine has_rows h5 fun v hv => ?_
        obtain ⟨r, _, h6⟩ := inputs_length.each_left' (each_mapM.1 h4) v hv
        rw [← hl]; exact (Core.Each.length (each_mapM.1 h6)).symm
    · simp [Asn.Has]
where
  same_rows {h : Head} {l l' : List Asn} {js : List ColId} (hl : ∀ r ∈ l, r.Has js) (h1 : if h.ordered then l' = l else l'.Perm l) :
      ∀ r ∈ l', r.Has (h.ids.filter (· ∈ js)) := fun r hr => by
    have : r ∈ l := by split at h1; exact h1 ▸ hr; exact h1.mem_iff.1 hr
    exact has_sub (hl r this) fun i hi => by simpa using (List.mem_filter.1 hi).2

/-! ## Scans that agree up to the order of the rows -/

theorem each_perm {α β : Type} {R : α → β → Prop} {l l' : List α} (h : l.Perm l') : ∀ {m : List β}, Each R l' m → ∃ m', Each R l m' ∧ m'.Perm m := by
  intro m h1
  obtain ⟨m', h2, h3⟩ := Each.perm h.symm h1
  exact ⟨m', h3, h2.symm⟩

/-- 意味: 並べ替えると、行ごとに列 `is` の値が同じになること。 -/
def CloseOn (is : List ColId) (l' l : List Asn) : Prop := ∃ l0, l'.Perm l0 ∧ Each (Asn.Same is) l0 l

/-- 意味: 走査 `s'` に許される結果が、`s` に許される結果と、関係 `N` で対応し、一方がエラーになりうるのは他方がなりうるときであること。 -/
structure Agrees (M : Meaning) (x : Ctx) (o : Asn) (N : List Asn → List Asn → Prop) (s' s : Scan) : Prop where
  to : ∀ l', Scan.Ev M x o s' (.ok l') → ∃ l, Scan.Ev M x o s (.ok l) ∧ N l' l
  back : ∀ l, Scan.Ev M x o s (.ok l) → ∃ l', Scan.Ev M x o s' (.ok l') ∧ N l' l
  err : (∃ e, Scan.Ev M x o s' (.error e)) ↔ ∃ e, Scan.Ev M x o s (.error e)

theorem Agrees.refl {N : List Asn → List Asn → Prop} (h : ∀ l, N l l) {s : Scan} : Agrees M x o N s s :=
  ⟨fun l h1 => ⟨l, h1, h l⟩, fun l h1 => ⟨l, h1, h l⟩, .rfl⟩

theorem each_same {is : List ColId} : ∀ l : List Asn, Each (Asn.Same is) l l
  | [] => trivial
  | _ :: l => ⟨fun _ _ => rfl, each_same l⟩

theorem CloseOn.refl {is : List ColId} (l : List Asn) : CloseOn is l l := ⟨l, .refl _, each_same l⟩

/-- 意味: 先に並べ替えだけの違いがあり、次に `CloseOn` の違いがあれば、全体も `CloseOn` の違いであること。 -/
theorem Agrees.after {is : List ColId} {s1 s2 s3 : Scan} (h : Agrees M x o (CloseOn is) s1 s2) (h' : Agrees M x o List.Perm s2 s3) : Agrees M x o (CloseOn is) s1 s3 where
  to l1 h1 := by
    obtain ⟨l2, h2, l0, h3, h4⟩ := h.to l1 h1
    obtain ⟨l3, h5, h6⟩ := h'.to l2 h2
    obtain ⟨m, h7, h8⟩ := each_perm h6.symm (each_flip h4)
    exact ⟨l3, h5, m, h3.trans h8.symm, each_flip h7⟩
  back l3 h3 := by
    obtain ⟨l2, h2, h4⟩ := h'.back l3 h3
    obtain ⟨l1, h1, l0, h5, h6⟩ := h.back l2 h2
    obtain ⟨m, h7, h8⟩ := each_perm h4.symm (each_flip h6)
    exact ⟨l1, h1, m, h5.trans h8.symm, each_flip h7⟩
  err := h.err.trans h'.err
where
  each_flip {is : List ColId} : ∀ {l m : List Asn}, Each (Asn.Same is) l m → Each (Asn.Same is) m l
    | [], [], _ => trivial
    | _ :: _, _ :: _, h => ⟨h.1.symm, each_flip h.2⟩
    | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Agrees.near {is : List ColId} {s' s : Scan} (h : Agrees M x o List.Perm s' s) : Agrees M x o (CloseOn is) s' s :=
  (Agrees.refl CloseOn.refl).after h

theorem noRows_ev {cs : List Col} {res} : Scan.Ev M x o (noRows cs) res ↔ res = .ok [] := by
  have hn : ∀ r, Each (Is M x o r) (cs.map nullOf) (cs.map fun _ => none) := fun r => .of_map _ _ fun c _ => is_null c
  have he : (cs.map fun c => (c, nullOf c)).map (·.2) = cs.map nullOf := by simp [Function.comp_def]
  have h4 : ∀ {l : List Asn} {vs : List Value}, Each (fun r v => Expr.Ev M x o r no (.ok v)) l vs → held l vs = [] := by
    intro l
    induction l with
    | nil => intro vs _; rfl
    | cons r l ih =>
      intro vs h
      cases vs with
      | nil => rfl
      | cons v vs => cases (is_no _).1 h.1; simpa [held] using ih h.2
  unfold noRows
  cases res with
  | ok l =>
    rw [filter_ok]
    constructor
    · rintro ⟨l, vs, _, h1, rfl⟩; rw [h4 h1]; rfl
    · intro h
      cases h
      refine ⟨[(Asn.empty.with (.of ((cs.map fun c => (c, nullOf c)).map (·.1.id)) (cs.map fun _ => none))).only (hd cs).ids],
        [some (.bool false)], project_ok.2 ⟨_, single_ok.2 rfl, ?_⟩, each_one (is_no _ |>.2 rfl), rfl⟩
      exact ⟨⟨_, by rw [he]; exact (exprs_is (hn _) _).2 rfl, rfl⟩, trivial⟩
  | error e =>
    simp only [filter_err, project_err, single_ok, he, reduceCtorEq, iff_false]
    rintro ((h | ⟨l, _, r, _, h⟩) | ⟨_, _, r, _, h⟩)
    · cases h
    · cases (exprs_is (hn _) _).1 h
    · cases (is_no _).1 h

theorem step_empty {cs : List Col} {res} : Inputs.Ev M x o [(noRows cs, cs)] res ↔ res = .ok [] := by
  constructor
  · intro h
    cases h with
    | cons h1 h2 h3 => cases noRows_ev.1 h1; cases h2; cases h3; rfl
    | err h1 h2 => cases List.mem_singleton.1 h1; cases noRows_ev.1 h2
  · rintro rfl
    exact .cons (noRows_ev.2 rfl) rfl .nil

theorem rounds_empty {cs : List Col} {f : Nat} (hf : 2 < f) {vs : List (List Value)} {res} : Rounds.Ev M x o [(noRows cs, cs)] f vs vs res ↔ res = .ok vs := by
  constructor
  · intro h
    cases h with
    | done => rfl
    | next h1 h2 h3 =>
      cases step_empty.1 h2
      cases h3 with
      | done => rw [List.append_nil]
      | next h => exact absurd rfl h
      | err h => exact absurd rfl h
      | limit h => exact absurd rfl h
    | err h1 h2 => cases step_empty.1 h2
    | limit h1 h2 => exact absurd hf (Nat.not_lt.2 h2)
  · rintro rfl
    cases vs with
    | nil => exact .done
    | cons v vs =>
      match f, hf with
      | f + 1, _ =>
        have := Rounds.Ev.next (M := M) (f := f) (seen := v :: vs) (List.cons_ne_nil v vs) (step_empty (x := x.bind (v :: vs)) (o := o) (cs := cs) |>.2 rfl) .done
        rwa [List.append_nil] at this

theorem mem_singled {i : ColId} : ∀ {cs : List Col}, i ∈ (singled cs).map (·.id) ↔ i ∈ cs.map (·.id)
  | [] => .rfl
  | c :: cs => by
    have ih := mem_singled (i := i) (cs := cs)
    simp only [List.mem_map] at ih
    simp only [singled, List.map_cons, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq, ← ih]
    constructor
    · rintro (h | ⟨d, ⟨h1, _⟩, h2⟩)
      · exact .inl h
      · exact .inr ⟨d, h1, h2⟩
    · rintro (h | ⟨d, h1, h2⟩)
      · exact .inl h
      · by_cases h : i = c.id
        · exact .inl h
        · exact .inr ⟨d, ⟨h1, fun e => h (h2 ▸ e)⟩, h2⟩

theorem singled_sub {c : Col} : ∀ {cs : List Col}, c ∈ singled cs → c ∈ cs
  | [], h => h
  | _ :: _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (singled_sub (List.mem_filter.1 h).1)

/-- 意味: `Scan.settled` が、いつ元の走査のままで、いつ何になるか。 -/
theorem settled_cases (s : Scan) (is : List ColId) : s.settled is = s ∨ ∃ cs : List Col, AllKept cs ∧ (∀ i, i ∈ cs.map (·.id) ↔ i ∈ s.head.ids ∧ i ∈ is) ∧
    (∀ i ∈ is, i ∈ s.gives []) ∧ s.settled is = .recursive ⟨cs, false, []⟩ [(s, cs)] [(noRows cs, cs)] := by
  unfold Scan.settled
  simp only
  split
  · rename_i h
    refine .inr ⟨_, fun c hc => ?_, fun i => ?_, h.2, rfl⟩
    · have := (List.mem_filter.1 (singled_sub hc)).1
      exact (List.mem_filter.1 this).2
    · rw [mem_singled]
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Head.ids]
      exact ⟨fun ⟨c, ⟨h1, h2⟩, h3⟩ => ⟨⟨c, h1, h3⟩, h3 ▸ h2⟩, fun ⟨⟨c, h1, h3⟩, h2⟩ => ⟨c, ⟨h1, h3 ▸ h2⟩, h3⟩⟩
  · exact .inl rfl

/-- 題名: 結果の行だけを渡す形にしても、走査に許される結果は変わらない

意味: `Scan.settled` の結果は、元の走査の結果と、順序のほかは、渡す列 `is` の値が同じである。エラーになりうるのは、元の走査がなりうるとき。 -/
theorem settled_agrees (s : Scan) (is : List ColId) {tables : Tables} : Agrees M (.mk tables []) o (CloseOn is) (s.settled is) s := by
  rcases settled_cases s is with h | ⟨cs, hk, hi, hg, h⟩
  · rw [h]; exact .refl CloseOn.refl
  rw [h]
  have h500 : 2 < Core.iterationLimit := by decide
  have hids : Head.ids ⟨cs, false, []⟩ = cs.map (·.id) := hk.ids
  have hin : ∀ i ∈ is, i ∈ cs.map (·.id) := fun i h => (hi i).2 ⟨gives_sub s i (hg i h), h⟩
  have hok : ∀ l', Scan.Ev M (.mk tables []) o (.recursive ⟨cs, false, []⟩ [(s, cs)] [(noRows cs, cs)]) (.ok l') ↔ ∃ l vs, Scan.Ev M (.mk tables []) o s (.ok l) ∧
      l.mapM (Asn.vals · (cs.map (·.id))) = some vs ∧ l'.Perm (vs.map (Asn.of (cs.map (·.id)))) := fun l' => by
    constructor
    · intro h
      cases h with
      | recursive h1 h2 h3 =>
        cases (rounds_empty h500).1 h2
        cases h1 with
        | cons h4 h5 h6 =>
          cases h6
          rw [hk.kept] at h5
          rw [List.append_nil, hids] at h3
          exact ⟨_, _, h4, h5, h3⟩
    · rintro ⟨l, vs, h1, h2, h3⟩
      refine .recursive (vs := vs) (r := vs) ?_ ((rounds_empty h500).2 rfl) (by rwa [hids])
      have := Inputs.Ev.cons (M := M) (cs := cs) h1 (by rwa [hk.kept]) (.nil (x := .mk tables []) (o := o))
      rwa [List.append_nil] at this
  have hrows : ∀ {l : List Asn} {vs}, l.mapM (Asn.vals · (cs.map (·.id))) = some vs → Each (Asn.Same is) (vs.map (Asn.of (cs.map (·.id)))) l := fun {l vs} h => by
    have h1 := each_mapM.1 h
    clear h
    induction l generalizing vs with
    | nil => cases vs with | nil => trivial | cons => exact h1.elim
    | cons r l ih =>
      cases vs with
      | nil => exact h1.elim
      | cons v vs => exact ⟨by rw [← only_vals' h1.1]; exact only_same hin, ih h1.2⟩
  refine ⟨fun l' h => ?_, fun l h => ?_, ?_, ?_⟩
  · obtain ⟨l, vs, h1, h2, h3⟩ := (hok l').1 h
    exact ⟨l, h1, _, h3, hrows h2⟩
  · have h1 := gives_ev s Counts.nil h
    obtain ⟨vs, h2, _⟩ := mapM_total (f := (Asn.vals · (cs.map (·.id)))) (l := l) fun r hr => by
      obtain ⟨vs, h, _⟩ := vals_some (r := r) (ids := cs.map (·.id)) fun i h => h1 r hr i (hg i ((hi i).1 h).2)
      exact ⟨vs, h⟩
    exact ⟨_, (hok _).2 ⟨l, vs, h, h2, .refl _⟩, _, .refl _, hrows h2⟩
  · rintro ⟨e, h⟩
    cases h with
    | recursiveBaseErr h =>
      cases h with
      | err h1 h2 => cases List.mem_singleton.1 h1; exact ⟨_, h2⟩
    | recursiveErr h1 h2 => cases (rounds_empty h500).1 h2
    | input h => simp [Scan.inputs] at h
  · rintro ⟨e, h⟩
    exact ⟨e, .recursiveBaseErr (.err List.mem_cons_self h)⟩
where
  only_vals' {r : Asn} : ∀ {is : List ColId} {vs : List Value}, r.vals is = some vs → r.only is = .of is vs
    | [], _, h => by cases h; funext i; simp [Asn.only, Asn.of, Asn.empty]
    | c :: is, _, h => by
      simp only [Asn.vals, List.mapM_cons] at h
      obtain ⟨v, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨vs, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      have ih := only_vals' h2
      funext i
      have := congrFun ih i
      simp only [Asn.only, Asn.of, List.mem_cons] at this ⊢
      by_cases hi : i = c
      · subst hi; simp [h1]
      · simpa [hi] using this

theorem settled_ids (s : Scan) {is : List ColId} (h : ∀ i ∈ s.head.ids, i ∈ is) (i : ColId) : i ∈ (s.settled is).head.ids ↔ i ∈ s.head.ids := by
  rcases settled_cases s is with h1 | ⟨cs, hk, hi, _, h1⟩
  · rw [h1]
  · rw [h1]
    show i ∈ Head.ids ⟨cs, false, []⟩ ↔ _
    rw [show Head.ids ⟨cs, false, []⟩ = cs.map (·.id) from hk.ids, hi]
    exact ⟨And.left, fun h2 => ⟨h2, h i h2⟩⟩

/-- 意味: 列を計算する走査は、入力の行が、式の読む列と渡す列で同じなら、順序のほかは同じ行を渡す。 -/
theorem project_agrees {cs cs' : List Col} {ps : List (Col × Expr)} {i i' : Scan} {is : List ColId} (h : Agrees M x o (CloseOn is) i' i)
    (hc : ∀ j, j ∈ (hd cs').ids ↔ j ∈ (hd cs).ids) (hr : ∀ j ∈ Expr.readsAll (ps.map (·.2)), j ∈ is) (ho : ∀ j ∈ (hd cs).ids, j ∈ ps.map (·.1.id) ∨ j ∈ is) :
    Agrees M x o List.Perm (.project (hd cs') ps i') (.project (hd cs) ps i) := by
  have hrow : ∀ {r q r' : Asn}, Asn.Same is r q →
      ((∃ vs, Exprs.Ev M x o r (ps.map (·.2)) (.ok vs) ∧ r' = (r.with (.of (ps.map (·.1.id)) vs)).only (hd cs').ids) ↔
        ∃ vs, Exprs.Ev M x o q (ps.map (·.2)) (.ok vs) ∧ r' = (q.with (.of (ps.map (·.1.id)) vs)).only (hd cs).ids) := fun {r q r'} hs => by
    refine exists_congr fun vs => ?_
    rw [Exprs.ev_on (hs.sub hr)]
    refine and_congr_right fun he => ?_
    have : (r.with (.of (ps.map (·.1.id)) vs)).only (hd cs').ids = (q.with (.of (ps.map (·.1.id)) vs)).only (hd cs).ids := by
      funext j
      simp only [Asn.only, hc j]
      split
      · rename_i hj
        rcases ho j hj with h1 | h1
        · obtain ⟨v, hv⟩ := of_some (vs := vs) (by rw [Exprs.ev_length he]; simp) h1
          simp [Asn.with, hv]
        · simp only [Asn.with, hs j h1]
      · rfl
    rw [this]
  have through : ∀ {l0 l k : List Asn}, Each (Asn.Same is) l0 l →
      (Each (fun r r' => ∃ vs, Exprs.Ev M x o r (ps.map (·.2)) (.ok vs) ∧ r' = (r.with (.of (ps.map (·.1.id)) vs)).only (hd cs').ids) l0 k ↔
        Each (fun r r' => ∃ vs, Exprs.Ev M x o r (ps.map (·.2)) (.ok vs) ∧ r' = (r.with (.of (ps.map (·.1.id)) vs)).only (hd cs).ids) l k) := by
    intro l0
    induction l0 with
    | nil => intro l k h; cases l with | nil => cases k <;> exact .rfl | cons => exact h.elim
    | cons r l0 ih =>
      intro l k h
      cases l with
      | nil => exact h.elim
      | cons q l => cases k with | nil => exact .rfl | cons r' k => exact and_congr (hrow h.1) (ih h.2)
  constructor
  · intro k h1
    obtain ⟨l', h2, h3⟩ := project_ok.1 h1
    obtain ⟨l, h4, l0, h5, h6⟩ := h.to l' h2
    obtain ⟨k', h7, h8⟩ := each_perm h5.symm h3
    exact ⟨k', project_ok.2 ⟨l, h4, (through h6).1 h7⟩, h8.symm⟩
  · intro k h1
    obtain ⟨l, h2, h3⟩ := project_ok.1 h1
    obtain ⟨l', h4, l0, h5, h6⟩ := h.back l h2
    obtain ⟨k', h7, h8⟩ := each_perm h5 ((through h6).2 h3)
    exact ⟨k', project_ok.2 ⟨l', h4, h7⟩, h8⟩
  · simp only [project_err, exists_or, h.err]
    refine or_congr .rfl ?_
    constructor
    · rintro ⟨e, l', h1, r, h2, h3⟩
      obtain ⟨l, h4, l0, h5, h6⟩ := h.to l' h1
      obtain ⟨q, h7, _, h8⟩ := each_mem h6 r (h5.mem_iff.1 h2)
      exact ⟨e, l, h4, q, h7, (Exprs.ev_on (h8.sub hr)).1 h3⟩
    · rintro ⟨e, l, h1, q, h2, h3⟩
      obtain ⟨l', h4, l0, h5, h6⟩ := h.back l h1
      obtain ⟨r, h7, h8⟩ := inputs_length.each_left' h6 q h2
      exact ⟨e, l', h4, r, h5.mem_iff.2 h7, (Exprs.ev_on (h8.sub hr)).2 h3⟩

/-- 意味: 列の制限を、結果の行だけに当てはめる形でも、許される結果は変わらない。 -/
theorem limited_agrees {tables : Tables} {s s' : Scan} (hs : Agrees M (.mk tables []) o List.Perm s' s) (hh : s'.head = s.head) (b : ColId) (w : Expr) (vs : List Col) (ls : List Limit) :
    Agrees M (.mk tables []) o List.Perm (s'.limited .settled b w vs ls) (s.limited .asIs b w vs ls) := by
  unfold Scan.limited
  by_cases hn : ls.all (· = {}) = true
  · simp only [hn, ite_true]; exact hs
  · simp only [hn, Bool.false_eq_true, ite_false]
    let e := ifE boolT w (misfit (vs.zip ls)) no
    let is := e.reads ++ s'.head.ids
    have h1 : Agrees M (.mk tables []) o (CloseOn is) (s'.settled is) s := (settled_agrees s' is).after hs
    have hid : ∀ j, j ∈ (hd ((s'.settled is).head.all)).ids ↔ j ∈ (hd s.head.all).ids := fun j => by
      rw [← hh]; exact settled_ids s' (fun i hi => List.mem_append_right _ hi) j
    have h2 : Agrees M (.mk tables []) o List.Perm ((s'.settled is).plus [(new b "bad" boolT, e)]) (s.plus [(new b "bad" boolT, e)]) :=
      project_agrees h1 (fun j => by simp only [mem_ids_append, hid]) (fun j hj => List.mem_append_left _ (by simpa [Expr.readsAll] using hj)) fun j hj => by
        rcases mem_ids_append.1 hj with h | h
        · exact .inr (List.mem_append_right _ (by rw [hh]; exact h))
        · obtain ⟨c, h3, _, rfl⟩ := mem_ids.1 h; exact .inl (by simpa using congrArg Col.id (by simpa using h3 : c = new b "bad" boolT))
    exact project_agrees (is := Expr.readsAll [failIf (new b "bad" boolT)] ++ (hd ((s.head.all ++ [new b "bad" boolT]) ++ [new (b + 1) "guard" intT])).ids) h2.near
      (fun j => by
        show j ∈ (hd (((s'.settled is).head.all ++ [new b "bad" boolT]) ++ [new (b + 1) "guard" intT])).ids ↔ j ∈ (hd ((s.head.all ++ [new b "bad" boolT]) ++ [new (b + 1) "guard" intT])).ids
        simp only [mem_ids_append, hid]) (fun j hj => List.mem_append_left _ hj)
      fun j hj => .inr (List.mem_append_right _ hj)

theorem stmt_agrees {s' s : Scan} (h : Agrees M (.mk T []) .empty List.Perm s' s) (out : List (String × Col)) :
    Alike (Stmt.Ev M T ⟨out, s', false⟩) (Stmt.Ev M T ⟨out, s, false⟩) := by
  constructor
  · intro rows
    simp only [stmtAt_ok]
    constructor
    · rintro ⟨us, ⟨l', h1, h2⟩, h3⟩
      obtain ⟨l, h4, h5⟩ := h.to l' h1
      obtain ⟨m, h6, h7⟩ := perm_mapM.1 ⟨_, h5, h2⟩
      exact ⟨m, ⟨l, h4, h6⟩, h3.trans h7⟩
    · rintro ⟨us, ⟨l, h1, h2⟩, h3⟩
      obtain ⟨l', h4, h5⟩ := h.back l h1
      obtain ⟨m, h6, h7⟩ := perm_mapM.1 ⟨_, h5.symm, h2⟩
      exact ⟨m, ⟨l', h4, h6⟩, h3.trans h7⟩
  · simp only [stmt_err]; exact h.err

theorem gives_agrees {s' s : Scan} (h : Agrees M x o List.Perm s' s) {cs : List Col} {v : List (List Value)} (hv : Gives M x o s' cs v) :
    ∃ w, Gives M x o s cs w ∧ v.Perm w := by
  obtain ⟨l', h1, h2⟩ := hv
  obtain ⟨l, h4, h5⟩ := h.to l' h1
  obtain ⟨m, h6, h7⟩ := perm_mapM.1 ⟨_, h5, h2⟩
  exact ⟨m, ⟨l, h4, h6⟩, h7⟩

theorem Agrees.symm {s' s : Scan} (h : Agrees M x o List.Perm s' s) : Agrees M x o List.Perm s s' :=
  ⟨fun l h1 => by obtain ⟨l', h2, h3⟩ := h.back l h1; exact ⟨l', h2, h3.symm⟩, fun l h1 => by obtain ⟨l', h2, h3⟩ := h.to l h1; exact ⟨l', h2, h3.symm⟩, h.err.symm⟩

theorem union_agrees {cs : List Col} {is' is : List (Scan × List Col)} (h : Each (fun i' i => i'.2 = i.2 ∧ Agrees M x o List.Perm i'.1 i.1) is' is) :
    Agrees M x o List.Perm (unionOf cs is') (unionOf cs is) := by
  have one : ∀ {is' is : List (Scan × List Col)}, Each (fun i' i => i'.2 = i.2 ∧ Agrees M x o List.Perm i'.1 i.1) is' is → ∀ {l},
      Scan.Ev M x o (unionOf cs is') (.ok l) → Scan.Ev M x o (unionOf cs is) (.ok l) := by
    intro is' is h l hl
    obtain ⟨vss, h1, h2⟩ := union_ok.1 hl
    have : ∀ {is' is : List (Scan × List Col)} {vss}, Each (fun i' i => i'.2 = i.2 ∧ Agrees M x o List.Perm i'.1 i.1) is' is →
        Each (fun (i : Scan × List Col) v => Gives M x o i.1 i.2 v) is' vss → ∃ wss, Each (fun (i : Scan × List Col) v => Gives M x o i.1 i.2 v) is wss ∧ vss.flatten.Perm wss.flatten := by
      intro is'
      induction is' with
      | nil =>
        intro is vss h h1
        cases is with
        | cons => exact h.elim
        | nil => cases vss with
          | nil => exact ⟨[], trivial, .refl _⟩
          | cons => exact h1.elim
      | cons i' is' ih =>
        intro is vss h h1
        cases is with
        | nil => exact h.elim
        | cons i is => cases vss with
          | nil => exact h1.elim
          | cons v vss =>
            obtain ⟨w, h2, h3⟩ := gives_agrees h.1.2 h1.1
            obtain ⟨wss, h4, h5⟩ := ih h.2 h1.2
            exact ⟨w :: wss, ⟨by show Gives M x o i.1 i.2 w; rw [← h.1.1]; exact h2, h4⟩, by simpa using h3.append h5⟩
    obtain ⟨wss, h3, h4⟩ := this h h1
    exact union_ok.2 ⟨wss, h3, h2.trans (h4.map _)⟩
  have back : ∀ {is' is : List (Scan × List Col)}, Each (fun i' i => i'.2 = i.2 ∧ Agrees M x o List.Perm i'.1 i.1) is' is →
      Each (fun i' i => i'.2 = i.2 ∧ Agrees M x o List.Perm i'.1 i.1) is is' := by
    intro is'
    induction is' with
    | nil => intro is h; cases is with | nil => trivial | cons => exact h.elim
    | cons i' is' ih => intro is h; cases is with | nil => exact h.elim | cons i is => exact ⟨⟨h.1.1.symm, h.1.2.symm⟩, ih h.2⟩
  refine ⟨fun l hl => ⟨l, one h hl, .refl _⟩, fun l hl => ⟨l, one (back h) hl, .refl _⟩, ?_⟩
  simp only [union_err]
  constructor
  · rintro ⟨e, i, h1, h2⟩
    obtain ⟨j, h3, _, h4⟩ := each_mem h i h1
    obtain ⟨e, h5⟩ := h4.2.err.1 ⟨e, h2⟩
    exact ⟨e, j, h3, h5⟩
  · rintro ⟨e, i, h1, h2⟩
    obtain ⟨j, h3, _, h4⟩ := each_mem (back h) i h1
    obtain ⟨e, h5⟩ := h4.2.err.1 ⟨e, h2⟩
    exact ⟨e, j, h3, h5⟩

/-! ## The statements -/

theorem Alike.trans {α : Type} {P Q R : Except Err α → Prop} (h : Alike P Q) (h' : Alike Q R) : Alike P R := ⟨fun a => (h.1 a).trans (h'.1 a), h.2.trans h'.2⟩

/-- 題名: INSERT で、書く行だけに列の制限を当てはめても、文に許される結果は変わらない -/
theorem insert_settled (ht : t.Sound) (b : ColId) {src : List (Scan × List Expr)} (hs : ∀ s ∈ src, s.2.length = t.cols.length) :
    Alike (Stmt.Ev M T (stmtOf t.cols (insertScan .settled b t src))) (Stmt.Ev M T (stmtOf t.cols (insertScan .asIs b t src))) := by
  rw [insertScan_asIs]
  have hk : AllKept (fresh b t.cols) := fresh_kept ht.types
  let f (s : Scan × List Expr) : Scan × List Col :=
    (.project (hd (fresh b t.cols)) ((fresh b t.cols).zip s.2) (if t.stores s.2 then s.1.settled (Expr.readsAll s.2) else s.1), fresh b t.cols)
  let g (s : Scan × List Expr) : Scan × List Col := (.project (hd (fresh b t.cols)) ((fresh b t.cols).zip s.2) s.1, fresh b t.cols)
  have h1 : Each (fun i' i => i'.2 = i.2 ∧ Agrees M (.mk T []) .empty List.Perm i'.1 i.1) (src.map f) (src.map g) := by
    refine .of_map f g fun s h => ⟨rfl, ?_⟩
    have hl : (fresh b t.cols).length = s.2.length := fresh_length.trans (hs s h).symm
    show Agrees M (.mk T []) .empty List.Perm (.project _ _ (if t.stores s.2 then s.1.settled (Expr.readsAll s.2) else s.1)) (.project _ _ s.1)
    split
    · refine project_agrees (settled_agrees _ _) (fun _ => .rfl) (by rw [zip_snd hl]; exact fun _ h => h) fun j hj => .inl ?_
      rw [show (fun p : Col × Expr => p.1.id) = (·.id) ∘ (·.1) from rfl, ← List.map_map, zip_fst hl, ← hk.ids]
      exact hj
    · exact .refl fun _ => .refl _
  have h2 := limited_agrees (s := unionOf (fresh b t.cols) (src.map g)) (s' := unionOf (fresh b t.cols) (src.map f)) (union_agrees h1) rfl
    (b + (fresh b t.cols).length) yes (fresh b t.cols) t.limits
  have h3 : Agrees M (.mk T []) .empty List.Perm t.scan t.scan := .refl fun _ => .refl _
  exact stmt_agrees (union_agrees (is' := [(t.scan, t.cols), ((unionOf (fresh b t.cols) (src.map f)).limited .settled (b + (fresh b t.cols).length) yes (fresh b t.cols) t.limits, fresh b t.cols)])
    (is := [(t.scan, t.cols), ((unionOf (fresh b t.cols) (src.map g)).limited .asIs (b + (fresh b t.cols).length) yes (fresh b t.cols) t.limits, fresh b t.cols)])
    ⟨⟨rfl, h3⟩, ⟨rfl, h2⟩, trivial⟩) _

/-- 題名: UPDATE で、書く行だけに列の制限を当てはめても、文に許される結果は変わらない -/
theorem update_settled (b : ColId) (c : Expr) (sets : List (Option Expr)) (out : List (String × Col)) :
    Alike (Stmt.Ev M T ⟨out, updateScan .settled b t c sets, false⟩) (Stmt.Ev M T ⟨out, updateScan .asIs b t c sets, false⟩) :=
  stmt_agrees (limited_agrees (.refl fun _ => .refl _) rfl _ _ _ _) _

/-- 題名: MERGE で、書く行だけに列の制限を当てはめても、2 番目の問い合わせに許される結果は変わらない -/
theorem acts_settled (b : ColId) (old : String) (s : Scan) (on : Expr) (cs : List Clause) :
    let k := mergeCols b t
    Alike (Stmt.Ev M T (stmtOf (k.row :: k.act :: k.vals) (actScan .settled k t old s on cs))) (Stmt.Ev M T (stmtOf (k.row :: k.act :: k.vals) (actScan .asIs k t old s on cs))) := by
  intro k
  have hl : k.vals.length = (t.cols.zipIdx.map (valueExpr k cs)).length := by simp [k, mergeCols, fresh]
  rw [actScan_asIs]
  unfold actScan
  refine stmt_agrees (limited_agrees ?_ ?head _ _ _ _) _
  case head => rfl
  split
  · refine project_agrees (settled_agrees _ _) (fun _ => .rfl) (by rw [zip_snd hl]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) fun j hj => ?_
    rw [show (fun p : Col × Expr => p.1.id) = (·.id) ∘ (·.1) from rfl, ← List.map_map, zip_fst hl]
    obtain ⟨c, h1, _, rfl⟩ := mem_ids.1 hj
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact .inr List.mem_cons_self
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact .inr (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact .inl (List.mem_map_of_mem h1)
  · exact .refl fun _ => .refl _

end Flowtract.GoogleSql.Tree
