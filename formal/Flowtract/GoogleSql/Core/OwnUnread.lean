import Flowtract.GoogleSql.Core.ViewReads

/-!
# What a creation does not read

A node is typed where its own name stands for no table: neither a declared input nor a table an earlier node makes. So nothing it runs without a state before the run can read that name before one of its own statements makes it.
-/

namespace Flowtract.GoogleSql.Core

/-- A name that is no view stays where it is when the views are opened. -/
theorem Rel.mem_leaves {n : String} : ∀ (q : Rel) (m : String → Option (List String)), m n = none → n ∈ q.tables → n ∈ q.leaves m
  | .scan k, m, h, hn => by
    simp only [Rel.tables, List.mem_singleton] at hn
    subst hn; simp [Rel.leaves, h]
  | .values .., _, _, hn => by simp [Rel.tables] at hn
  | .filter _ q, m, h, hn | .project _ q, m, h, hn | .agg _ _ q, m, h, hn | .window _ _ _ _ q, m, h, hn | .unnest _ _ q, m, h, hn | .distinct q, m, h, hn | .limit _ _ q, m, h, hn
  | .call _ _ _ q, m, h, hn | .rowwise _ _ _ _ q, m, h, hn | .table _ _ q, m, h, hn => Rel.mem_leaves q m h hn
  | .join _ _ _ _ l r, m, h, hn | .union l r, m, h, hn | .apply _ _ l r, m, h, hn => by
    simp only [Rel.tables, List.mem_append] at hn
    simp only [Rel.leaves, List.mem_append]
    exact hn.imp (Rel.mem_leaves l m h) (Rel.mem_leaves r m h)
  | .recur _ l r, m, h, hn => by
    simp only [Rel.tables, List.mem_append, List.mem_filter] at hn
    simp only [Rel.leaves, List.mem_append, List.mem_filter]
    exact hn.imp (Rel.mem_leaves l m h) fun x => ⟨Rel.mem_leaves r _ (by simp [h]) x.1, x.2⟩

theorem Views.mem_plan {vs : Views} {n : String} (h : vs.lookup n = none) {q : Rel} (hn : n ∈ q.tables) : n ∈ (vs.plan q).tables := by
  unfold Views.plan
  rw [Rel.tables_inline]
  exact Rel.mem_leaves q _ (by simp [h]) hn

/-- A typed query does not read a name that is neither a table nor a view there. -/
theorem Views.unread {D : Decls} {vs : Views} {n : String} (hv : vs.lookup n = none) (hD : D.tables n = none) {q : Rel} {ts : List SqlType}
    (h : (vs.plan q).type? D [] = some ts) : n ∉ q.tables := fun hn => by
  have := Rel.type_tables _ h n (Views.mem_plan hv hn)
  rw [hD] at this; cases this

theorem Delivery.unread {D : Decls} {n : String} (hD : D.tables n = none) {d : Delivery} (h : d.typed D = true) : n ∉ d.reads := fun hn => by
  have := Delivery.typed_reads h n hn
  rw [hD] at this; cases this

namespace Stages

theorem reads_unread {vs : Views} {n : String} (hv : vs.lookup n = none) : ∀ {s : Segment} {D : Decls}, D.tables n = none → Closure.typed D vs s.closure = true → n ∉ reads s
  | [], _, _, _ => by simp [reads]
  | (m, x) :: rest, D, hD, h => by
    simp only [Segment.closure, List.map_cons, Made.node, Closure.typed, Bool.and_eq_true, decide_eq_true_eq] at h
    intro hn
    simp only [reads, Made.reads, List.mem_append, List.mem_filter, decide_eq_true_eq] at hn
    rcases hn with (hn | hn) | ⟨hn, e⟩
    · exact Views.unread hv hD (q := x.rel) h.1.1 hn
    · exact Delivery.unread hD h.1.2 hn
    · exact reads_unread hv (D := D.left m x.delivery) (by rw [Decls.left_tables]; simp only [e, ↓reduceIte]; exact hD) h.2 hn

/-- The names a stage gives to what later nodes read are among its own names. -/
private theorem told_mem {n : String} {D : Decls} {vs : Views} {s : Segment} {outs : List Output} (h : s.ok D vs (outs.map Output.told) = true) :
    ∀ k, k ∉ Stage.names n (.script s outs) → (D.sets (outs.map Output.told)).tables k = D.tables k := fun k hk =>
  Decls.sets_other _ fun e => hk (List.mem_eraseDups.2 (out_mem h k e))

private theorem own_go : ∀ (es : Stages) {D : Decls} {vs : Views}, typed D vs es = true → (names es).Nodup → (∀ m ∈ names es, D.tables m = none ∧ vs.lookup m = none) →
    ∀ x ∈ es, x.1 ∈ x.2.names x.1 → x.1 ∉ readsOf x.2
  | [], _, _, _, _, _, _, hx, _ => nomatch hx
  | (n, y) :: rest, D, vs, h, hn, hf, x, hx, ho => by
    have hn' : (Stage.names n y ++ names rest).Nodup := hn
    have hf' : ∀ m ∈ Stage.names n y ++ names rest, D.tables m = none ∧ vs.lookup m = none := hf
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn'
    have away : ∀ m ∈ names rest, m ∉ Stage.names n y := fun m hm hk => h3 m hk m hm rfl
    have later : ∀ m ∈ names rest, D.tables m = none ∧ vs.lookup m = none := fun m hm => hf' m (List.mem_append_right _ hm)
    have beside : ∀ (q : Rel), n ∈ Stage.names n y → ∀ m ∈ names rest, D.tables m = none ∧ List.lookup m ((n, q) :: vs) = none := fun q hy m hm => by
      have e : m ≠ n := fun e => away m hm (e ▸ hy)
      exact ⟨(later m hm).1, by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact (later m hm).2⟩
    rcases List.mem_cons.1 hx with rfl | hl
    · obtain ⟨hD, hv⟩ := hf' n (List.mem_append_left _ ho)
      cases y with
      | view q cols => simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h; exact Views.unread hv hD h.1
      | cached q cols => simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h; exact Views.unread hv hD h.1
      | result q d =>
        simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
        exact fun hm => (List.mem_append.1 hm).elim (Views.unread hv hD h.1.1) (Delivery.unread hD h.1.2)
      | script s outs => simp only [typed, Bool.and_eq_true] at h; exact reads_unread hv hD (Segment.ok_iff.1 h.1).1.1
      | update u =>
        simp only [typed, Bool.and_eq_true] at h
        refine fun hm => (List.mem_append.1 hm).elim (reads_unread hv hD (Segment.ok_iff.1 h.1.1.1).1.1) ?_
        cases hr : u.refresh with
        | none => simp [reads]
        | some s =>
          have h4 := h.1.2
          simp only [hr, Option.all_some] at h4
          exact reads_unread hv hD (Segment.ok_iff.1 h4).1.1
    · cases y with
      | view q cols => simp only [typed, Bool.and_eq_true] at h; exact own_go rest h.2 h2 (beside _ (by simp [Stage.names])) x hl ho
      | cached q cols => simp only [typed, Bool.and_eq_true] at h; exact own_go rest h.2 h2 (beside _ (by simp [Stage.names])) x hl ho
      | result q d =>
        simp only [typed, Bool.and_eq_true] at h
        refine own_go rest h.2 h2 (fun m hm => ⟨?_, (later m hm).2⟩) x hl ho
        have e : m ≠ n := fun e => away m hm (by simp [Stage.names, e])
        rw [Decls.left_tables]; simp only [e, ↓reduceIte]; exact (later m hm).1
      | script s outs =>
        simp only [typed, Bool.and_eq_true] at h
        exact own_go rest h.2 h2 (fun m hm => ⟨(told_mem h.1 m (away m hm)).trans (later m hm).1, (later m hm).2⟩) x hl ho
      | update u =>
        simp only [typed, Bool.and_eq_true] at h
        refine own_go rest h.2 h2 (fun m hm => ⟨?_, (later m hm).2⟩) x hl ho
        have ha : after n ∈ Stage.names n (.update u) := by
          simp only [Stage.names, List.mem_cons, List.mem_eraseDups, List.map_append, List.mem_append]
          exact .inr (.inl (.inl (out_mem h.1.1.1 (after n) (by simp))))
        have e : m ≠ after n := fun e => away m hm (e ▸ ha)
        simp only [Decls.set, e, ↓reduceIte]; exact (later m hm).1

/-- 題名: 形の整ったパイプラインでは、実行の前の状態によらない処理（作成と全件更新）は、自分の文が作る前に、自分の名前を読まない

**A creation does not read the own table.** The creation and the full refresh of a node with a state, the script of a node that makes a table under its own name, and the query of a table or a view.

述べていないこと: 更新の処理が、実行の前の自分のテーブルを読むこと。これは許される。自分の名前のテーブルを作らない操作（`hx`）。

変数:
* `D` — 宣言された入力テーブル
* `es` — ノードの並び
* `x` — ノードの名前と処理 -/
theorem WellTyped.own_unread {D : Decls} {es : Stages} (h : WellTyped D es) {x : String × Stage} (hx : x ∈ es) (ho : x.1 ∈ x.2.names x.1) : x.1 ∉ readsOf x.2 :=
  own_go es h.types h.names (fun m hm => ⟨h.inputs m hm, rfl⟩) x hx ho

end Stages
end Flowtract.GoogleSql.Core
