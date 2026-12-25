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
  | D, vs, (n, .result q cols) :: rest, db => ∀ ch,
    ((vs.plan q).push []).Risks D (E.at n) db ch ⟨n, []⟩ (Row.full []) ∧
    ((((vs.plan q).push []).den (E.at n) db ch ⟨n, []⟩ (Row.full [])).errs = [] →
      ∀ t, (((vs.plan q).push []).den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows.Perm t →
        Steps E inv (D.left n cols) vs rest (db.set n t))

/-- **One table.** `plan` is the query with its conditions in place; `hp` is `rfl`. -/
theorem Steps.table {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {cols : Delivery}
    {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, plan.Risks D (E.at n) db ch ⟨n, []⟩ (Row.full []) ∧
      ((plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).errs = [] →
        ∀ t, (plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows.Perm t → Steps E inv (D.left n cols) vs rest (db.set n t)))
    (hp : (vs.plan q).push [] = plan := by rfl) : Steps E inv D vs ((n, .result q cols) :: rest) db := by
  subst hp; exact h

/-- **`Steps`, also for tables with array columns.** Such a column is not stored as the query gives it: a NULL
array becomes an empty one, and an array with a NULL element makes the statement fail (`Row.write`). A FLOAT64 column is one of these too: -0.0 becomes 0.0. The rows of a view that is read after the run are not changed (`Row.give_asRead`).

意味: `Steps` を、配列の列を持つテーブルにも使える形にしたもの。テーブルごとに、結果のどの行も書き込めること（NULL の要素を持つ配列が
無いこと）も示し、残りは、書き込んだあとの行について示す。 -/
def StoredSteps (E : RunWorld) (inv : Database → Prop) : Decls → Views → Closure → Database → Prop
  | _, _, [], db => inv db
  | D, vs, (n, .view q _) :: rest, db => StoredSteps E inv D ((n, vs.plan q) :: vs) rest db
  | D, vs, (n, .result q cols) :: rest, db => ∀ ch,
    ((vs.plan q).push []).Risks D (E.at n) db ch ⟨n, []⟩ (Row.full []) ∧
    ((((vs.plan q).push []).den (E.at n) db ch ⟨n, []⟩ (Row.full [])).errs = [] →
      (∀ r ∈ (((vs.plan q).push []).den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows, r.give cols ≠ none) ∧
      ∀ t, ((((vs.plan q).push []).den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows.filterMap (·.give cols)).Perm t →
        StoredSteps E inv (D.left n cols) vs rest (db.set n t))

/-- **One table with array columns.** `plan` is the query with its conditions in place; `hp` is `rfl`. -/
theorem StoredSteps.table {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {cols : List SqlType}
    {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, plan.Risks D (E.at n) db ch ⟨n, []⟩ (Row.full []) ∧
      ((plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).errs = [] →
        (∀ r ∈ (plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows, r.write cols ≠ none) ∧
        ∀ t, ((plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows.filterMap (·.write cols)).Perm t →
          StoredSteps E inv (D.set n cols) vs rest (db.set n t)))
    (hp : (vs.plan q).push [] = plan := by rfl) : StoredSteps E inv D vs ((n, .table q cols) :: rest) db := by
  subst hp; exact h

/-- **The reading of a target that is a logical view.** Nothing is stored: the rows are those of the query as they are. Only an array with a
NULL element has to be excluded, because a query that returns the rows of the view fails for it.

意味: 論理ビューの読み取り 1 つ分。行は、問い合わせの結果のままである。NULL の要素を持つ配列が無いことだけを、別に示す。 -/
theorem StoredSteps.reading {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {cols : List SqlType}
    {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, plan.Risks D (E.at n) db ch ⟨n, []⟩ (Row.full []) ∧
      ((plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).errs = [] →
        (∀ r ∈ (plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows, r.write cols ≠ none) ∧
        ∀ t, (plan.den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows.Perm t → StoredSteps E inv (D.left n ⟨cols, true⟩) vs rest (db.set n t)))
    (hp : (vs.plan q).push [] = plan := by rfl) : StoredSteps E inv D vs ((n, .reading q cols) :: rest) db := by
  subst hp
  refine fun ch => ⟨(h ch).1, fun he => ⟨fun r hr => fun e => ((h ch).2 he).1 r hr (Row.give_none.1 e), fun t ht => ?_⟩⟩
  refine ((h ch).2 he).2 t (.trans (.of_eq ?_) ht)
  have hw := ((h ch).2 he).1
  generalize (((vs.plan q).push []).den (E.at n) db ch ⟨n, []⟩ (Row.full [])).rows = rows at hw
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨r', e⟩ := Option.ne_none_iff_exists'.1 (hw r List.mem_cons_self)
    rw [List.filterMap_cons, show r.give ⟨cols, true⟩ = some r by simp [Row.give, e], ← ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]

theorem Steps.stored {E : RunWorld} {inv : Database → Prop} : ∀ {nodes : Closure} {D : Decls} {vs : Views} {db : Database},
    (nodes.all fun x => x.2.cols.all SqlType.storedAsIs) = true → Steps E inv D vs nodes db → StoredSteps E inv D vs nodes db
  | [], _, _, _, _, h => h
  | (_, .view ..) :: _, _, _, _, hc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    unfold Steps at h; unfold StoredSteps
    exact Steps.stored hc.2 h
  | (_, .result _ cols) :: _, _, _, _, hc, h => fun ch => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    have ha : cols.types.all SqlType.storedAsIs = true := hc.1
    refine ⟨(h ch).1, fun he => ⟨fun r _ => by simp [Row.give_asIs ha], fun t ht => Steps.stored hc.2 ((h ch).2 he t ?_)⟩⟩
    rwa [show (fun r : Row => r.give cols) = some from funext (Row.give_asIs ha), List.filterMap_some] at ht

theorem runNodes_steps {E : RunWorld} {inv : Database → Prop} : ∀ (nodes : Closure) {D : Decls} {vs : Views} {db : Database}
    (st : Nat → Step), E.Conforms D.contracts → D.Fits db → typed D vs nodes = true → StoredSteps E inv D vs nodes db →
    NoSize (runNodes E vs nodes st db).errs → (runNodes E vs nodes st db).errs = [] ∧ inv (runNodes E vs nodes st db).db
  | [], _, _, _, _, _, _, _, h, _ => ⟨rfl, h⟩
  | (n, .view q cols) :: rest, D, vs, db, st, hE, hf, ht, h, hs => by
    simp only [typed, Bool.and_eq_true] at ht
    unfold runNodes at hs ⊢
    exact runNodes_steps rest _ hE hf ht.2 h hs
  | (n, .result q cols) :: rest, D, vs, db, st, hE, hf, ht, h, hs => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨h1, h2⟩ := h (st 0).choice
    have sub : ∀ k, .size k ∈ ((vs.plan q).run (E.at n) db (st 0).choice n).errs →
        .size k ∈ ((vs.plan q).answer cols (E.at n) db (st 0).choice n).errs := fun k hk => List.mem_append_left _ hk
    unfold runNodes at hs ⊢
    have he : ((vs.plan q).run (E.at n) db (st 0).choice n).errs = [] := by
      refine Rel.run_errs (hE n) hf ht.1 h1 fun k hk => ?_
      dsimp only at hs
      split at hs
      · exact hs k (List.mem_append_left _ (sub k hk))
      · exact hs k (sub k hk)
    obtain ⟨hw, h2⟩ := h2 he
    have ha : ((vs.plan q).answer cols (E.at n) db (st 0).choice n).errs = [] := Rel.answer_errs.2 ⟨he, hw⟩
    have hok := Rel.answer_good ha
    simp only [hok, ↓reduceIte, ha, List.nil_append] at hs ⊢
    refine runNodes_steps rest (D := D.left n cols) _ (by rwa [Decls.left_contracts]) (fits_left hf fun hd r hr => (Rel.answer_delivered (hE n) hf ht.1 r (((st 0).stored.perm _).mem_iff.1 hr)).stored hd) ht.2 (h2 _ ((st 0).stored.perm _).symm) hs

/-- **The goal of a pipeline of several tables**, array columns included. `hw`, `ht` are computed. What is left is
`StoredSteps`.

**配列の列があるパイプラインの証明も、テーブル 1 つずつの証明に分かれる。** `Goal.tables` と違い、配列の列がある結果の行について、
NULL の要素が無いことを示す。 -/
theorem Goal.storedTables {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (h : ∀ E db, E.Conforms D.contracts → D.Fits db → Required required db → assume E db →
      StoredSteps E (fun db' => ∃ t, db' target = some t ∧ post E db t) D [] nodes db)
    (hw : typed D [] nodes = true := by decide +kernel)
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
    · exact fun k hk => hsize k (size_mem_noTable.2 hk)
  obtain ⟨h1, t, h2, h3⟩ := runNodes_steps nodes st hE hf hw (h E db hE hf hr ha) key
  simp only [h2]
  exact ⟨h1, h3⟩

/-- 題名: 複数のテーブルからなるパイプラインの証明は、テーブル 1 つずつの証明から得られる

**The goal of a pipeline of several tables.** `hw`, `hc`, `ht` are computed. What is left is
`Steps`; `simp only [Closure.Steps]` or `intro` shows the first table.

**テーブルが複数あるパイプラインの証明は、テーブル 1 つずつの証明に分かれる。** 各テーブルで示すことは、残された失敗の可能性が
起こらないことだけで、その行について分かったことを、後のテーブルで使う。最後に、対象のテーブルの行が要件を満たすことを示す。
配列の列も FLOAT64 の列も無いパイプラインについて述べる。
どちらかがあれば `Goal.storedTables` を使う。 -/
theorem Goal.tables {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (h : ∀ E db, E.Conforms D.contracts → D.Fits db → Required required db → assume E db →
      Steps E (fun db' => ∃ t, db' target = some t ∧ post E db t) D [] nodes db)
    (hw : typed D [] nodes = true := by decide +kernel)
    (hc : (nodes.all fun x => x.2.cols.all SqlType.storedAsIs) = true := by decide)
    (ht : hasTable nodes target = true := by decide) : Goal D required nodes target assume post :=
  Goal.storedTables (fun E db hE hf hr ha => (h E db hE hf hr ha).stored hc) hw ht

end Closure

end Flowtract.GoogleSql.Core
