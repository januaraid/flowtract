import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Tables — a pipeline depends on the tables it reads only

`Closure.holds_tables`: two contents of the warehouse that agree on the tables a pipeline
reads give the same verification. So a table that is not declared, or that no node reads,
never matters, and a counterexample need not show it.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 問い合わせが読むテーブルの名前の並び。サブクエリの中も含む。 -/
def Rel.tables : Rel → List String
  | .scan n => [n]
  | .values _ _ => []
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q
  | .call _ _ _ q | .rowwise _ _ _ q | .table _ _ q => q.tables
  | .join _ _ _ _ l r | .union l r => l.tables ++ r.tables
  | .apply _ _ sub q => sub.tables ++ q.tables

theorem Rel.where_tables (cs : List Expr) (q : Rel) : (Rel.where cs q).tables = q.tables := by cases cs <;> rfl

theorem Rel.push_tables (q : Rel) : ∀ cs, (q.push cs).tables = q.tables := by
  induction q with
  | filter p q ih => exact fun cs => ih _
  | join k wl wr on l r ihl ihr =>
    intro cs; cases k <;> simp only [Rel.push, Rel.where_tables, Rel.tables, ihl, ihr]
  | _ => intro cs; simp only [Rel.push, Rel.where_tables, Rel.tables, *]

/-- **A query depends on the tables it reads only.** -/
theorem Rel.den_tables (w : World) {db db' : Database} (q : Rel) : ∀ (ch : Choice) (s : Site) (out : Cells),
    (∀ n ∈ q.tables, db n = db' n) → q.den w db ch s out = q.den w db' ch s out := by
  induction q with
  | scan n => exact fun ch s out h => by simp only [Rel.den, h n (List.mem_singleton.2 rfl)]
  | values ts rows => exact fun _ _ _ _ => rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro ch s out h
    simp only [Rel.den, ihl _ _ _ fun n hn => h n (List.mem_append_left _ hn), ihr _ _ _ fun n hn => h n (List.mem_append_right _ hn)]
  | apply k n sub q ihs ih =>
    intro ch s out h
    simp only [Rel.den, ihs _ _ _ fun n hn => h n (List.mem_append_left _ hn), ih _ _ _ fun n hn => h n (List.mem_append_right _ hn)]
  | _ => rename_i ih; exact fun ch s out h => by simp only [Rel.den, ih _ _ _ h]

theorem Rel.run_tables (w : World) {db db' : Database} (q : Rel) (h : ∀ n ∈ q.tables, db n = db' n) (ch : Choice) (node : String) :
    q.run w db ch node = q.run w db' ch node :=
  Rel.den_tables w _ _ _ _ (by rw [Rel.push_tables]; exact h)

namespace Closure

/-- **Every node reads tables that are there**: tables with a name in `S`, or written by a node
before. A view is replaced by its query.

意味: どのノードも、`S` にある名前のテーブルか、前のノードが作るテーブルだけを読むこと。 -/
def Reads : (String → Prop) → Views → Closure → Prop
  | _, _, [] => True
  | S, vs, (n, .view q _) :: rest => (∀ m ∈ (vs.plan q).tables, S m) ∧ Reads S ((n, vs.plan q) :: vs) rest
  | S, vs, (n, .table q _) :: rest => (∀ m ∈ (vs.plan q).tables, S m) ∧ Reads (fun m => S m ∨ m = n) vs rest

variable {E : RunWorld} {target : String} {post : Table → Prop}

theorem good_tables {inv : Database → Prop} : ∀ (nodes : Closure) {S : String → Prop} {vs : Views} {db db' : Database},
    Reads S vs nodes → (∀ n, S n → db n = db' n) →
    (∀ d d' : Database, (∀ n, S n ∨ (∃ x ∈ nodes, x.1 = n ∧ x.2.isView = false) → d n = d' n) → inv d → inv d') →
    Good E vs nodes db inv → Good E vs nodes db' inv
  | [], S, vs, db, db', _, hd, hi, h => good_nil.2 (hi _ _ (fun n hn => hd n (by simpa using hn)) (good_nil.1 h))
  | (n, .view q _) :: rest, S, vs, db, db', hr, hd, hi, h => by
    refine good_view.2 (good_tables rest hr.2 hd (fun d d' hd' => hi d d' fun m hm => hd' m ?_) (good_view.1 h))
    rcases hm with hm | ⟨x, hx, he, hv⟩
    · exact .inl hm
    · rcases List.mem_cons.1 hx with rfl | hx
      · cases hv
      · exact .inr ⟨x, hx, he, hv⟩
  | (n, .table q cols) :: rest, S, vs, db, db', hr, hd, hi, h => by
    refine good_table.2 fun ch => ?_
    have he := Rel.answer_congr (cols := cols) (Rel.run_tables (E.at n) (vs.plan q) (fun m hm => hd m (hr.1 m hm)) ch n)
    obtain ⟨h1, h2⟩ := good_table.1 h ch
    rw [he] at h1 h2
    refine ⟨h1, fun t ht => good_tables rest hr.2 (fun m hm => ?_) (fun d d' hd' => hi d d' fun m hm => hd' m ?_) (h2 t ht)⟩
    · by_cases hmn : m = n
      · simp [Database.set, hmn]
      · simpa [Database.set, hmn] using hd m (hm.resolve_right hmn)
    · rcases hm with hm | ⟨x, hx, he, hv⟩
      · exact .inl (.inl hm)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl (.inr he.symm)
        · exact .inr ⟨x, hx, he, hv⟩

theorem views_tables {S : String → Prop} {plan : Rel} : ∀ (nodes : Closure) {vs : Views}, nodes.all (·.2.isView) = true →
    Reads S vs nodes → (∀ m p, vs.lookup m = some p → ∀ t ∈ p.tables, S t) →
    (views vs nodes).lookup target = some plan → ∀ t ∈ plan.tables, S t
  | [], _, _, _, hv, h => hv _ _ h
  | (_, .table ..) :: _, _, ha, _, _, _ => by simp [Node.isView] at ha
  | (n, .view q _) :: rest, vs, ha, hr, hv, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    refine views_tables rest ha.2 hr.2 (fun m p hp => ?_) h
    by_cases hm : m = n
    · simp only [hm, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hp
      exact hp ▸ hr.1
    · exact hv m p (by simpa [List.lookup_cons, beq_eq_false_iff_ne.2 hm] using hp)

/-- 題名: パイプラインが読むテーブルの内容が同じ 2 つの入力では、検証が成立することは同じである

**The verification depends on the tables the pipeline reads only.**

変数:
* `hr` — どのノードも、`S` にある名前のテーブルか、前のノードが作るテーブルだけを読む
* `hd` — 2 つの入力で、`S` にある名前のテーブルの内容が同じである -/
theorem holds_tables {nodes : Closure} {S : String → Prop} {db db' : Database} (hr : Reads S [] nodes)
    (hd : ∀ n, S n → db n = db' n) : Holds E nodes target db post ↔ Holds E nodes target db' post := by
  have key : ∀ {db db' : Database}, (∀ n, S n → db n = db' n) → Holds E nodes target db post → Holds E nodes target db' post := by
    intro db db' hd h
    cases hv : nodes.all (·.2.isView) with
    | true =>
      cases hl : (views [] nodes).lookup target with
      | some plan =>
        have he := Rel.run_tables (E.at target) plan (fun m hm => hd m (views_tables nodes hv hr nofun hl m hm))
        rw [holds_view hv hl] at h ⊢
        exact fun ch => Rel.answer_congr (he ch target) ▸ h ch
      | none => exact absurd (holds_iff.1 h fun _ => {}).1 (by simp [run, hv, hl, noRun])
    | false =>
      cases ht : hasTable nodes target with
      | true =>
        rw [holds_table hv ht] at h ⊢
        refine good_tables nodes hr hd (fun d d' he h => ?_) h
        obtain ⟨t, h1, h2⟩ := h
        refine ⟨t, (he target (.inr ?_)).symm.trans h1, h2⟩
        obtain ⟨x, hx, hn⟩ := List.any_eq_true.1 ht
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hn
        exact ⟨x, hx, hn⟩
      | false => exact absurd (holds_iff.1 h fun _ => {}).1 (by simp [run, hv, ht, noRun])
  exact ⟨key hd, key fun n hn => (hd n hn).symm⟩

end Closure

end Flowtract.GoogleSql.Core
