import Flowtract.GoogleSql.Core.Lemmas
import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.Several — goals of a pipeline of several tables

`Closure.Goal.single` reduces the goal of one table to the risks of its query and a statement
about its rows. `Closure.Goal.tables` does the same for a pipeline: one table after the other, each
over the rows the tables before it have stored.
-/

namespace Flowtract.GoogleSql.Core

theorem Decls.Fits.set {D : Decls} {db : Database} (h : D.Fits db) {n : String} {cols : List SqlType} {t : Table}
    (ht : ∀ r ∈ t, r.Stored cols) : (D.set n cols).Fits (db.set n t) := by
  intro m ts hm
  unfold Decls.set at hm
  unfold Database.set
  dsimp only at hm ⊢
  split at hm
  · cases hm; rename_i e; exact ⟨t, by simp [e], ht⟩
  · rename_i e; simpa [e] using h m ts hm

/-- What is computed above a condition was computed below it, on the rows it drops too. -/
theorem Rel.filter_reach {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {p : Expr} {q : Rel} {c : Cells}
    (h : c ∈ ((Rel.filter p q).den w db ch s out).reach) : c ∈ (q.den w db (ch.kid 0) s out).reach := by
  simp only [Rel.den, Den.filter] at h
  generalize q.den w db (ch.kid 0) s out = d at h ⊢
  have early : ∀ {c : Cells} {b : Bool} {p : Part} {f : Row → Bool}, c ∈ ((d.settle b p).rows.filter f).map Row.full ++ (d.settle b p).late →
      c ∈ d.reach := fun h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      exact Den.settle_reach_mem (Den.mem_reach.2 (.inl ⟨r, (List.mem_filter.1 hr).1, rfl⟩))
    · exact Den.settle_late_mem h
  rcases Den.mem_reach.1 h with ⟨r, hr, rfl⟩ | h | h
  · exact Den.settle_reach_mem (Den.mem_reach.2 (.inl ⟨r, (List.mem_filter.1 hr).1, rfl⟩))
  · exact early (((ch.here.part 0).sub _).subset h)
  · rcases List.mem_append.1 h with h | h
    · exact early h
    · exact Den.settle_reach_mem (Den.mem_reach.2 (.inr (.inr h)))

namespace Closure

/-- **What is left to show, table by table.** The query of a table meets its risks; and for the rows it
gives, stored in any order, the rest holds.

意味: ノードを順に進めて示すこと。テーブルごとに、残された失敗の可能性（`Rel.Risks`）が起こらず、結果の行をどの順に保存しても、
残りのノードについて同じことが言え、最後の状態が `inv` を満たすこと。ビューのノードでは、定義を覚えて先へ進む。 -/
def Steps (E : RunWorld) (inv : Database → Prop) : Decls → Views → Closure → Database → Prop
  | _, _, [], db => inv db
  | D, vs, (n, .view q _) :: rest, db => Steps E inv D ((n, vs.plan q) :: vs) rest db
  | D, vs, (n, .table q cols) :: rest, db => ∀ ch,
    ((vs.plan q).push []).Risks D (E.at n) db ch ⟨n, []⟩ (Row.full []) ∧
    ((((vs.plan q).push []).den (E.at n) db ch ⟨n, []⟩ (Row.full [])).errs = [] →
      ∀ t, (((vs.plan q).push []).den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows.Perm t →
        Steps E inv (D.set n cols) vs rest (db.set n t))

/-- **One table.** `plan` is the query with its conditions in place; `hp` is `rfl`. -/
theorem Steps.table {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {cols : List SqlType}
    {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, plan.Risks D (E.at n) db ch ⟨n, []⟩ (Row.full []) ∧
      ((plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).errs = [] →
        ∀ t, (plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows.Perm t → Steps E inv (D.set n cols) vs rest (db.set n t)))
    (hp : (vs.plan q).push [] = plan := by rfl) : Steps E inv D vs ((n, .table q cols) :: rest) db := by
  subst hp; exact h

theorem runNodes_steps {E : RunWorld} {inv : Database → Prop} : ∀ (nodes : Closure) {D : Decls} {vs : Views} {db : Database}
    (st : Nat → Step), E.Conforms D.contracts → D.Fits db → typed D vs nodes = true →
    (nodes.all fun x => x.2.cols.all SqlType.storedAsIs) = true → Steps E inv D vs nodes db →
    NoSize (runNodes E vs nodes st db).errs → (runNodes E vs nodes st db).errs = [] ∧ inv (runNodes E vs nodes st db).db
  | [], _, _, _, _, _, _, _, _, h, _ => ⟨rfl, h⟩
  | (n, .view q cols) :: rest, D, vs, db, st, hE, hf, ht, hc, h, hs => by
    simp only [typed, Bool.and_eq_true] at ht
    simp only [List.all_cons, Bool.and_eq_true] at hc
    unfold runNodes at hs ⊢
    exact runNodes_steps rest _ hE hf ht.2 hc.2 h hs
  | (n, .table q cols) :: rest, D, vs, db, st, hE, hf, ht, hc, h, hs => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [List.all_cons, Bool.and_eq_true] at hc
    have ha : cols.all SqlType.storedAsIs = true := hc.1
    obtain ⟨h1, h2⟩ := h (st 0).choice
    have hasIs := Rel.answer_asIs (q := vs.plan q) (w := E.at n) (db := db) (ch := (st 0).choice) (node := n) ha
    unfold runNodes at hs ⊢
    simp only [hasIs] at hs ⊢
    have he : ((vs.plan q).run (E.at n) db (st 0).choice n).errs = [] := by
      refine Rel.run_errs (hE n) hf ht.1 h1 fun k hk => ?_
      split at hs
      · exact hs k (List.mem_append_left _ hk)
      · exact hs k hk
    have hok : ((vs.plan q).run (E.at n) db (st 0).choice n).ok = true :=
      ((vs.plan q).push []).den_good (E.at n) db _ _ [] he
    simp only [hok, ↓reduceIte, he, List.nil_append] at hs ⊢
    have hty := Rel.answer_typed (hE n) hf ht.1 (ch := (st 0).choice) (node := n)
    have hst := Rel.answer_stored (q := vs.plan q) (cols := cols) (w := E.at n) (db := db) (ch := (st 0).choice) (node := n)
    rw [hasIs] at hty hst
    refine runNodes_steps rest (D := D.set n cols) _ hE (hf.set fun r hr => ?_) ht.2 hc.2 (h2 he _ ((st 0).stored.perm _).symm) hs
    have hr := ((st 0).stored.perm _).mem_iff.1 hr
    exact ⟨hty r hr, hst r hr⟩

/-- **The goal of a pipeline of several tables.** `hw`, `hc`, `ht` are computed. What is left is
`Steps`; `simp only [Closure.Steps]` or `intro` shows the first table.

**テーブルが複数あるパイプラインの証明は、テーブル 1 つずつの証明に分かれる。** 各テーブルで示すことは、残された失敗の可能性が
起こらないことだけで、その行について分かったことを、後のテーブルで使う。最後に、対象のテーブルの行が要件を満たすことを示す。
配列の列が無いパイプラインについて述べる。 -/
theorem Goal.tables {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (h : ∀ E db, E.Conforms D.contracts → D.Fits db → Required required db → assume E db →
      Steps E (fun db' => ∃ t, db' target = some t ∧ post E db t) D [] nodes db)
    (hw : typed D [] nodes = true := by decide)
    (hc : (nodes.all fun x => x.2.cols.all SqlType.storedAsIs) = true := by decide)
    (ht : hasTable nodes target = true := by decide) : Goal D required nodes target assume post := by
  intro E db hE hf hr ha st hs
  have hsize := sizes_enough.1 hs
  have hv : nodes.all (·.2.isView) = false := by
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 ht
    refine Bool.eq_false_iff.2 fun hall => ?_
    have := List.all_eq_true.1 hall x hx
    simp [this] at h
  unfold run at hsize ⊢
  simp only [hv, Bool.false_eq_true, ↓reduceIte, ht] at hsize ⊢
  have key : NoSize (runNodes E [] nodes st db).errs := by
    split at hsize
    · exact hsize
    · exact fun k hk => hsize k (List.mem_cons_of_mem _ hk)
  obtain ⟨h1, t, h2, h3⟩ := runNodes_steps nodes st hE hf hw hc (h E db hE hf hr ha) key
  simp only [h2]
  exact ⟨h1, h3⟩

end Closure

end Flowtract.GoogleSql.Core
