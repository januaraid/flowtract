import Flowtract.GoogleSql.Tree.RealOver
import Flowtract.GoogleSql.Tree.RealAgg
import Flowtract.GoogleSql.Tree.Sorted

/-!
# Flowtract.GoogleSql.Tree.RealSorted — a scan whose rows have an order, on the way back
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn AggFn AggCall Shuffle)

variable {D : Decls} {w : World} {G : Core.Reading} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots} {O : Outer}

/-- 意味: 計画の行をキーの順に並べたどの並びも、順序のある走査に許される結果であること。 -/
def SortedReal (M : Meaning) (x : Ctx) (w : World) (G : Core.Reading) (node : String) (O : Outer) (s : Scan) (P : OrderedPlan) : Prop :=
  P.Keys ∧ ∀ o ρo t, Sees O o ρo → P.rel.Runs w G node ρo t → InOrder w ρo P.order t → ∃ l, Scan.Ev M x o s (.ok l) ∧ Rows P.cur l t

/-- Any rows can be put into the order of the keys. -/
theorem order_exists (os : List (Core.Expr × Core.Dir)) (t : Table) : ∃ t' : Table, t'.Perm t ∧ InOrder w ρo os t' := by
  let k (a : Row) := Core.rowOf (Core.exprsOf w.env ρo.full (os.map (·.1))) a
  have hk : ∀ a, (k a).length = (os.map (·.2)).length := fun a => by simp [k, Core.rowOf, Core.exprsOf]
  let le (a b : Row) : Bool := Core.keysLe (os.map (·.2)) (k a) (k b)
  exact ⟨Core.sortBy le t, Core.sortBy_perm _ _, Core.sortBy_sorted (le := le) (fun _ => True) (fun a b => Core.keysLe_total _ _ _)
    (fun a b c _ _ _ => Core.keysLe_trans (hk a) (hk b) (hk c)) fun _ _ => trivial⟩

theorem SortedReal.some {s : Scan} {P : OrderedPlan} (h : SortedReal M x w G node O s P) (hO : Sees O o ρo) {t : Table} (hr : P.rel.Runs w G node ρo t) :
    ∃ l t', t'.Perm t ∧ Scan.Ev M x o s (.ok l) ∧ Rows P.cur l t' := by
  obtain ⟨t', h1, h2⟩ := order_exists (w := w) (ρo := ρo) P.order t
  obtain ⟨l, h3, h4⟩ := h.2 _ _ _ hO (hr.perm _ _ _ h1.symm) h2
  exact ⟨l, t', h1, h3, h4⟩

theorem SortedReal.length {s : Scan} {P : OrderedPlan} (h : SortedReal M x w G node O s P) (hO : Sees O o ρo) {t : Table} (hr : P.rel.Runs w G node ρo t) :
    ∀ ρ ∈ t, ρ.length = P.cur.length := fun ρ hρ => by
  obtain ⟨l, t', h1, -, h2⟩ := h.some hO hr
  exact Rows.length_mem h2 ρ (h1.mem_iff.2 hρ)

section
variable {h : Head} {i : Scan}

theorem sorted_order_real {q : Plan} {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (hi : RSSim M x w G node O i q)
    (ho : orderExprs O (slots q.cols) is = .ok os) (hh : h.ordered = true) :
    SortedReal M x w G node O (.orderBy h i is) ⟨shown h.cols (slots q.cols), q.rel, os⟩ :=
  ⟨fun y hy => by simpa using orderExprs_key ho y hy, fun o ρo t hO hr hs => by
    obtain ⟨l, t', h8, h9, h10⟩ := hi.rows hO hr
    obtain ⟨l2, h11, h12⟩ := perm_back h10 (perm_of_order h8)
    have harr : Arranged o is l l2 := ⟨h11, Each.pairwise (fun ρa a ρb b ha hb hk hbf => by
      rw [(before_keys (w := w) (orderExprs_ok ho) hO ha.1 hb.1).1 hbf] at hk; cases hk) (Each.flip h12) hs⟩
    exact ⟨_, .orderBy h9 harr (by rw [Delivered, ite_eq_left hh]), rows_shown (Each.mono (fun _ _ h => h.1) h12)⟩⟩

/-- The rows of a range in another order are again the rows of the range. -/
theorem cut_again {α : Type} {n : Core.Span} {p t : List α} (h : t.Perm (n.cut p)) : n.cut (p.take n.skip ++ (t ++ (p.drop n.skip).drop n.count)) = t := by
  have hl := h.length_eq
  simp only [Core.Span.cut, List.length_take, List.length_drop] at hl
  unfold Core.Span.cut
  by_cases hs : n.skip ≤ p.length
  · have ha : (p.take n.skip).length = n.skip := by rw [List.length_take]; omega
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (Nat.le_of_eq ha), List.nil_append]
    by_cases hc : n.count ≤ p.length - n.skip
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · rw [List.drop_eq_nil_of_le (by rw [List.length_drop]; omega), List.append_nil, List.take_of_length_le (by omega)]
  · obtain rfl : t = [] := List.length_eq_zero_iff.1 (by omega)
    rw [List.drop_eq_nil_of_le (as := p) (by omega), List.drop_eq_nil_of_le (by simp; omega)]; simp

theorem ordered_limit_real {Q : OrderedPlan} {P P0 : Plan} {c off : Option Expr} {n : Core.Span} (hi : SortedReal M x w G node O i Q) (hn : limitSpan c off = .ok n)
    (h1 : pick Q.cur h.cols (.limit Q.order n Q.rel) = .ok P0) (h2 : checked D O P0 = .ok P) : RSSim M x w G node O (.limit h i c off) P :=
  picked_real rfl h1 h2 fun {o ρo u} hO hr => by
    obtain ⟨t, h3, -, p, h4, h5, h6⟩ := hr
    obtain ⟨l, h7, h8⟩ := hi.2 _ _ _ hO (h3.perm _ _ _ h4.symm) h5
    obtain ⟨hm, m, hm', e⟩ := limitSpan_run hn
    exact ⟨_, _, h6, Each.cut n h8, fun l' hd => .limit h7 hm hm' (by rw [e]; exact hd)⟩

theorem sorted_limit_real {P : OrderedPlan} {c off : Option Expr} {n : Core.Span} (hi : SortedReal M x w G node O i P) (hn : limitSpan c off = .ok n) (hh : h.ordered = true) :
    SortedReal M x w G node O (.limit h i c off) ⟨shown h.cols P.cur, .limit P.order n P.rel, P.order⟩ :=
  ⟨fun y hy => by simpa using hi.1 y hy, fun o ρo t hO hr hs => by
    obtain ⟨u, h1, -, p, h2, h3, h4⟩ := hr
    -- the rows left out stay before and behind, whatever the order of rows with equal keys between them
    have e : p.take n.skip ++ (n.cut p ++ (p.drop n.skip).drop n.count) = p := by rw [Core.Span.cut, List.take_append_drop, List.take_append_drop]
    have h5 : (p.take n.skip ++ (t ++ (p.drop n.skip).drop n.count)).Perm u := (((h4.symm.append_right _).append_left _).trans (by rw [e])).trans h2
    have h3' := h3
    rw [← e] at h3'
    obtain ⟨g1, g2, g3⟩ := List.pairwise_append.1 h3'
    obtain ⟨-, g4, g5⟩ := List.pairwise_append.1 g2
    have h6 : InOrder w ρo P.order (p.take n.skip ++ (t ++ (p.drop n.skip).drop n.count)) :=
      List.pairwise_append.2 ⟨g1, List.pairwise_append.2 ⟨hs, g4, fun a ha b hb => g5 a (h4.mem_iff.2 ha) b hb⟩, fun a ha b hb => g3 a ha b
        (List.mem_append.2 ((List.mem_append.1 hb).imp h4.mem_iff.2 id))⟩
    obtain ⟨l, h7, h8⟩ := hi.2 _ _ _ hO (h1.perm _ _ _ h5.symm) h6
    have h10 := Each.cut n h8
    rw [cut_again h4.symm] at h10
    obtain ⟨hm, m, hm', e2⟩ := limitSpan_run hn
    exact ⟨_, .limit h7 hm hm' (by rw [e2, Delivered, ite_eq_left hh]; rfl), rows_shown h10⟩⟩

theorem sorted_project_real {P : OrderedPlan} {cs : List (Col × Expr)} {es : List Core.Expr} {hs : List Hoist} (hi : SortedReal M x w G node O i P)
    (L : ∀ {o ρo}, Sees O o ρo → RLSim M x o w G node ρo P.cur (cs.map (·.2)) es hs) (hl : ∀ {o ρo}, Sees O o ρo → es.length = cs.length)
    (hn : distinctIds (cs.map (·.1)) = true) (hd : separateIds (P.cur.filterMap id) (cs.map (·.1)) = true) (hh : h.ordered = true) :
    SortedReal M x w G node O (.project h cs i) ⟨shown h.cols (P.cur ++ slots (cs.map (·.1))),
      .project ((List.range P.cur.length).map .col ++ es) (hoist hs P.cur.length P.rel), P.order⟩ :=
  ⟨fun y hy => (hi.1 y hy).imp (fun ⟨i, h1, h2⟩ => ⟨i, by simp; omega, h2⟩) id, fun o ρo t hO hr hs' => by
    obtain ⟨u, h3, h4, h5⟩ := hr
    obtain ⟨u0, v, h6, h7, h8⟩ := hoist_runs hs _ _ (fun u hu ρ hρ => hi.length hO hu ρ hρ) h3
    -- the rows with what is computed below them, in the order of `t`
    obtain ⟨v2, h9, rfl⟩ := perm_map (h5.symm.trans (h8.symm.map _))
    obtain ⟨u2, h10, h11⟩ := Each.perm h9.symm (Each.flip h7)
    have h12 := h6.perm _ _ _ h10
    have hlen := hi.length hO h12
    have h13 : Each (fun ρ' ρ => ρ.length = P.cur.length ∧ HRuns w G node ρo hs ρ ρ' ∧ ∃ ext, ρ' = ρ ++ ext) v2 u2 :=
      Each.mono (fun ρ' ρ h => ⟨hlen ρ h.2, h.1, let ⟨e, h, _⟩ := h.1.ext; ⟨e, h⟩⟩) (Each.with_mem h11)
    have h14 : InOrder w ρo P.order u2 := by
      refine Each.pairwise ?_ h13 (List.pairwise_map.1 hs')
      rintro _ a _ b ⟨ha, -, ea, rfl⟩ ⟨hb, -, eb, rfl⟩ hab
      rw [row_more ha, row_more hb, keys_val hi.1 ha, keys_val hi.1 hb] at hab
      exact hab
    obtain ⟨l, h15, h16⟩ := hi.2 _ _ _ hO h12 h14
    have hok : ∀ ρ ∈ v2, OkRow w ρo ρ es := fun ρ hρ e he => h4 ρ (h8.mem_iff.1 (h9.mem_iff.1 hρ)) e (List.mem_append.2 (.inr he))
    have h17 : Each (fun (a : Asn) ρ' => Beside w G node ρo P.cur hs a ρ' ∧ ∃ ρ, Reads P.cur a ρ ∧ ∃ ext, ρ' = ρ ++ ext) l v2 :=
      Each.trans_split (fun a ρ ρ' h h' => ⟨⟨ρ, ρ', [], by simp, h'.2.1, h⟩, ρ, h, h'.2.2⟩) h16 (Each.flip h13)
    obtain ⟨k, h18, h19⟩ := computed_real (S := Reads (P.cur ++ slots (cs.map (·.1))))
      (f := Core.rowOf (Core.exprsOf w.env ρo.full ((List.range P.cur.length).map .col ++ es)))
      (fun _ _ h => (L hO).vals h.1) (fun a ρ' h => by
        obtain ⟨-, ρ, hr, ext, rfl⟩ := h
        rw [row_more hr.1]
        exact with_computed hn hd hr (by simp [hl hO])) h17 hok
    exact ⟨_, .project h15 h18 (by rw [Delivered, ite_eq_left hh]), rows_shown h19⟩⟩
end

theorem rsim_array_by {to : Asn} {t : Ty} {ty : Core.SqlType} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType}
    {P : OrderedPlan} {c : Col} {j : Nat} (hcols : s.head.cols = [c]) (hj : place P.cur c = .ok j)
    {outs : List Hoist} (hc : Handing to ρo cur cur.length ps cols outs) (h : SortedReal M x w G node ⟨cols, types⟩ s P) :
    RSim M x to w G node ρo cur (.subquery t "ARRAY" ps none s) (.col (cur.length + outs.length)) (outs ++ [.sub .scalar (arrayBy ty P j)]) := by
  intro ρ _ r hh hr tail
  obtain ⟨ρ1, h0, _, ⟨_, h2, -, rfl⟩, rfl⟩ := hh.split
  have hands := hc.real (ext := []) hr (by simpa using hr.1) (by simpa using h0)
  obtain ⟨u, ms, h3, -, h5, rfl⟩ := over_runs h2
  obtain ⟨p, hp⟩ := hands.exists
  match ms, h5 with
  | [m], h5 =>
    obtain ⟨si, sh, -, h6, rfl⟩ := h5.1
    -- the rows in the order in which the array has them
    obtain ⟨u1, h7, h8⟩ := perm_map (sh.perm (argRows w ρ1 ⟨.arrayAggBy none (P.order.map (·.2)), .col j :: P.order.map (·.1)⟩ u))
    obtain ⟨u2, h9, h10⟩ := perm_map (l' := Core.sortBy (fun a b : Row => Core.keysLe (P.order.map (·.2)) a.tail b.tail)
      (argRows w ρ1 ⟨.arrayAggBy none (P.order.map (·.2)), .col j :: P.order.map (·.1)⟩ u1)) (Core.sortBy_perm _ _)
    have hlen : ∀ a : Row, a ∈ argRows w ρ1 ⟨.arrayAggBy none (P.order.map (·.2)), .col j :: P.order.map (·.1)⟩ u1 → a.tail.length = (P.order.map (·.2)).length := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      simp [Core.rowOf, Core.exprsOf]
    have h11 : InOrder w ρ1 P.order u2 := by
      have := Core.sortBy_sorted (le := fun a b : Row => Core.keysLe (P.order.map (·.2)) a.tail b.tail) (fun a : Row => a.tail.length = (P.order.map (·.2)).length)
        (fun a b => Core.keysLe_total _ _ _) (fun a b c ha hb hc => Core.keysLe_trans ha hb hc) hlen
      rw [h10] at this
      exact List.pairwise_map.1 this
    obtain ⟨l, h12, h13⟩ := h.2 _ _ _ (hands.sees hp) (h3.perm _ _ _ (h7.symm.trans h9.symm)) h11
    have h14 := column_vals (w := w) (ρo := ρ1) hj h13
    refine ⟨.ok (some (.arr (u2.map fun ρ => valOf w.env ρ1 ρ (.col j)))), ?_, .array hp h12 (by rw [Head.ids, hcols]; exact h14)⟩
    have h15 := arrayBy_val h6
    have h16 : Core.orderedCol (P.order.map (·.2)) none (argRows w ρ1 ⟨.arrayAggBy none (P.order.map (·.2)), .col j :: P.order.map (·.1)⟩ u1) =
        u2.map fun ρ => valOf w.env ρ1 ρ (.col j) := by
      unfold Core.orderedCol
      rw [h10]
      simp [Core.firstCol, Function.comp_def, Core.rowOf, Core.exprsOf]
    rw [h8, h16] at h15
    rw [arrPick.2, h15]
    have : (if (if (argRows w ρ1 ⟨.arrayAggBy none (P.order.map (·.2)), .col j :: P.order.map (·.1)⟩ u).isEmpty then none
          else some (Core.Datum.arr (u2.map fun ρ => valOf w.env ρ1 ρ (.col j))) : Value) = none then some (.arr []) else
        (if (argRows w ρ1 ⟨.arrayAggBy none (P.order.map (·.2)), .col j :: P.order.map (·.1)⟩ u).isEmpty then none
          else some (Core.Datum.arr (u2.map fun ρ => valOf w.env ρ1 ρ (.col j))))) = some (.arr (u2.map fun ρ => valOf w.env ρ1 ρ (.col j))) := by
      have hu := h9.trans h7
      cases u with
      | nil => rw [List.perm_nil.1 hu]; rfl
      | cons => rfl
    rw [this]
    exact tells_last hr.1 h0 _ tail

end Flowtract.GoogleSql.Tree
