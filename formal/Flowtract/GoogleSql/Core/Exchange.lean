import Flowtract.GoogleSql.Core.PathsRun

/-!
# Flowtract.GoogleSql.Core.Exchange — other statements for one node, with the same result

If every run of the statements `s` has a run of `s'` with the same success, the same errors and the same table for the later
nodes, then a pipeline that contains `s` has, for every run, a run of the pipeline with `s'` in its place that has the same result.

This is used for the full refresh of a table with a state (`Stages.run_refresh`): its queries may differ from those of the creation, and
nothing of the content before the run is read.
-/

namespace Flowtract.GoogleSql.Core

namespace Closure

/-! ## A run in two parts -/

/-- 意味: 実行の状態 `s` に、続きの処理 `f` をつないだもの。`s` が失敗していれば、そこで終わる。 -/
def State.andThen (s : State) (f : Database → State) : State :=
  if s.ok then ⟨(f s.db).db, (f s.db).ok, s.errs ++ (f s.db).errs⟩ else s

theorem State.andThen_ok {s : State} {f : Database → State} (h : s.ok = true) :
    s.andThen f = ⟨(f s.db).db, (f s.db).ok, s.errs ++ (f s.db).errs⟩ := by simp only [State.andThen, h, ↓reduceIte]

theorem State.andThen_bad {s : State} {f : Database → State} (h : s.ok = false) : s.andThen f = s := by
  simp only [State.andThen, h, Bool.false_eq_true, ↓reduceIte]

theorem State.andThen_errs (s : State) (f : Database → State) (l : List Err) :
    State.andThen ⟨s.db, s.ok, l ++ s.errs⟩ f = ⟨(s.andThen f).db, (s.andThen f).ok, l ++ (s.andThen f).errs⟩ := by
  obtain ⟨d, o, e⟩ := s
  cases o <;> simp [State.andThen]

/-- 意味: 初めの `k` 個のノードでは `x` の、その後のノードでは `y` の、エンジンの選択。 -/
def joinSteps (k : Nat) (x y : Nat → Step) (i : Nat) : Step := if i < k then x i else y (i - k)

theorem joinSteps_succ (k : Nat) (x y : Nat → Step) :
    (fun i => joinSteps (k + 1) x y (i + 1)) = joinSteps k (fun i => x (i + 1)) y := by
  funext i
  simp only [joinSteps, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

theorem joinSteps_zero (x y : Nat → Step) : joinSteps 0 x y = y := by
  funext i
  simp only [joinSteps, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]

theorem joinSteps_split (k : Nat) (x : Nat → Step) : joinSteps k x (fun i => x (i + k)) = x := by
  funext i
  unfold joinSteps
  split
  · rfl
  · rename_i h
    exact congrArg x (Nat.sub_add_cancel (Nat.le_of_not_lt h))

section
variable {E : RunWorld} {vs : Views} {n target : String} {q : Rel} {cols : Delivery} {rest nodes : Closure} {st : Nat → Step} {db : Database}

theorem runNodes_ok (h : ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).ok = true) :
    runNodes E vs ((n, .result q cols) :: rest) st db =
      ⟨(runNodes E vs rest (fun i => st (i + 1))
          (db.set n ((st 0).stored.run ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).rows))).db,
        (runNodes E vs rest (fun i => st (i + 1))
          (db.set n ((st 0).stored.run ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).rows))).ok,
        ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).errs ++
          (runNodes E vs rest (fun i => st (i + 1))
            (db.set n ((st 0).stored.run ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).rows))).errs⟩ := by
  simp only [runNodes, h, ↓reduceIte]

theorem runNodes_bad (h : ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).ok = false) :
    runNodes E vs ((n, .result q cols) :: rest) st db = ⟨db, false, ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).errs⟩ := by
  simp only [runNodes, h, Bool.false_eq_true, ↓reduceIte]

/-- **Two pipelines one after the other**, with the choices of each. -/
theorem runNodes_join : ∀ (a b : Closure) (vs : Views) (x y : Nat → Step) (db : Database),
    runNodes E vs (a ++ b) (joinSteps a.length x y) db = (runNodes E vs a x db).andThen fun d => runNodes E (views vs a) b y d
  | [], b, vs, x, y, db => by
    rw [show joinSteps ([] : Closure).length x y = y from joinSteps_zero x y]
    rfl
  | (n, .view q cols) :: rest, b, vs, x, y, db => by
    have ih := runNodes_join rest b ((n, vs.plan q) :: vs) (fun i => x (i + 1)) y db
    rw [← joinSteps_succ rest.length x y] at ih
    exact ih
  | (n, .result q cols) :: rest, b, vs, x, y, db => by
    have h0 : joinSteps (rest.length + 1) x y 0 = x 0 := by simp [joinSteps]
    change runNodes E vs ((n, .result q cols) :: (rest ++ b)) (joinSteps (rest.length + 1) x y) db =
      State.andThen (runNodes E vs ((n, .result q cols) :: rest) x db) fun d => runNodes E (views vs rest) b y d
    cases hok : ((cols.pick db (vs.plan q)).answer cols (E.at n) db (x 0).choice n).ok with
    | true =>
      have h1 : ((cols.pick db (vs.plan q)).answer cols (E.at n) db (joinSteps (rest.length + 1) x y 0).choice n).ok = true := by rw [h0]; exact hok
      have ih := runNodes_join rest b vs (fun i => x (i + 1)) y
        (db.set n ((x 0).stored.run ((cols.pick db (vs.plan q)).answer cols (E.at n) db (x 0).choice n).rows))
      rw [runNodes_ok (st := joinSteps (rest.length + 1) x y) h1, runNodes_ok (st := x) hok, joinSteps_succ, h0, ih]
      exact (State.andThen_errs _ _ _).symm
    | false =>
      have h1 : ((cols.pick db (vs.plan q)).answer cols (E.at n) db (joinSteps (rest.length + 1) x y 0).choice n).ok = false := by rw [h0]; exact hok
      rw [runNodes_bad (st := joinSteps (rest.length + 1) x y) h1, runNodes_bad (st := x) hok, h0]
      rfl

theorem runNodes_append (a b : Closure) (vs : Views) (st : Nat → Step) (db : Database) :
    runNodes E vs (a ++ b) st db =
      (runNodes E vs a st db).andThen fun d => runNodes E (views vs a) b (fun i => st (i + a.length)) d := by
  have h := runNodes_join (E := E) a b vs st (fun i => st (i + a.length)) db
  rwa [joinSteps_split] at h

/-! ## Two runs with the same result -/

/-- 意味: 2 つの実行の状態が、成功したかどうかと、起こりうるエラーの種類で同じであり、成功していれば、`N` の成り立つ名前のテーブルの
内容も同じであること。 -/
structure State.Same (N : String → Prop) (a b : State) : Prop where
  ok : a.ok = b.ok
  errs : ∀ e, e ∈ a.errs ↔ e ∈ b.errs
  tables : a.ok = true → ∀ m, N m → a.db m = b.db m

theorem State.Same.refl (N : String → Prop) (a : State) : a.Same N a := ⟨rfl, fun _ => Iff.rfl, fun _ _ _ => rfl⟩

theorem State.Same.andThen {M N : String → Prop} {a b : State} {f g : Database → State} (h : a.Same M b)
    (hf : a.ok = true → (f a.db).Same N (g b.db)) : (a.andThen f).Same N (b.andThen g) := by
  cases ha : a.ok with
  | false =>
    rw [State.andThen_bad ha, State.andThen_bad (h.ok.symm.trans ha)]
    exact ⟨h.ok, h.errs, fun ok => by rw [ha] at ok; cases ok⟩
  | true =>
    have hg := hf ha
    rw [State.andThen_ok ha, State.andThen_ok (h.ok.symm.trans ha)]
    exact ⟨hg.ok, fun e => by simp only [List.mem_append, h.errs e, hg.errs e], hg.tables⟩

/-- A pipeline with a table among its nodes, seen at a target that one of them makes. -/
theorem run_nodes (hv : nodes.all (·.2.isView) = false) (ht : hasTable nodes target = true) (st : Nat → Step) (db : Database) :
    (run E nodes target st db).ok = (runNodes E [] nodes st db).ok ∧ (run E nodes target st db).errs = (runNodes E [] nodes st db).errs ∧
    ((runNodes E [] nodes st db).ok = true → (runNodes E [] nodes st db).db target = some (run E nodes target st db).rows) := by
  unfold run
  simp only [hv, Bool.false_eq_true, ↓reduceIte, ht]
  cases hd : (runNodes E [] nodes st db).db target with
  | some t => exact ⟨rfl, rfl, fun _ => rfl⟩
  | none =>
    have hk : (runNodes E [] nodes st db).ok = false := by
      cases ho : (runNodes E [] nodes st db).ok with
      | false => rfl
      | true => exact absurd hd (runNodes_target nodes [] st db ho (.inl ht))
    have he : (runNodes E [] nodes st db).errs ≠ [] := fun e => by
      have := runNodes_good nodes [] st db e
      rw [hk] at this; cases this
    exact ⟨hk.symm, by simp [noTable, he], fun h => by rw [hk] at h; cases h⟩

theorem run_noTable (hv : nodes.all (·.2.isView) = false) (ht : hasTable nodes target = false) (st : Nat → Step) (db : Database) :
    run E nodes target st db = noRun := by
  unfold run
  simp only [hv, Bool.false_eq_true, ↓reduceIte, ht]

end

end Closure

/-! ## Statements with the same result -/

/-- 意味: 文の並び `s` のどの実行にも、成功したかどうか、起こりうるエラー、表 `out` の行が同じである、文の並び `s'` の実行があること。
途中で作る表の名前と内容は、違ってよい。ビューは `vs` のとおりに読む。

例: 全件更新の文が、作成の文と違う書き方で、いつも同じ行を作る。 -/
def Segment.Refines (vs : Views) (out : String) (s s' : Segment) : Prop :=
  ∀ (E : RunWorld) (db : Database) (st : Nat → Step), ∃ st',
    (Closure.runNodes E vs s.closure st db).Same (· = out) (Closure.runNodes E vs s'.closure st' db)

theorem Segment.Refines.refl {vs : Views} {out : String} (s : Segment) : s.Refines vs out s := fun _ _ st => ⟨st, .refl _ _⟩

/-- 題名: 1 つの問い合わせどうしなら、どの入力とどの選択についても答えの同じ選択があることを示せばよい

**Two queries with the same answers.** What an author shows for a refresh query that differs from the creation query. -/
theorem Segment.Refines.of_answer {vs : Views} {out : String} {q q' : Rel} {cols : List SqlType}
    (h : ∀ (w : World) (db : Database) (ch : Choice) (node : String), ∃ ch',
      (vs.plan q).answer cols w db ch node = (vs.plan q').answer cols w db ch' node) :
    Segment.Refines vs out [(out, ⟨q, cols, none⟩)] [(out, ⟨q', cols, none⟩)] := fun E db st => by
  obtain ⟨ch', e⟩ := h (E.at out) db (st 0).choice out
  refine ⟨fun _ => ⟨ch', (st 0).stored⟩, ?_⟩
  simp only [Segment.closure, Made.node, Made.delivery, Delivery.pick_none, List.map_cons, List.map_nil, Closure.runNodes, e]
  exact .refl _ _

theorem Segment.closure_views : ∀ (s : Segment) (vs : Views), Closure.views vs s.closure = vs
  | [], _ => rfl
  | _ :: s, vs => Segment.closure_views s vs

theorem Segment.hasTable_iff {s : Segment} {t : String} : Closure.hasTable s.closure t = true ↔ t ∈ s.map (·.1) := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.any_eq_true.1 h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact List.mem_map.2 ⟨y, hy, he.1⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    exact List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨y, hy, rfl⟩, by simp [Made.node, Node.isView]⟩

/-- **The statements `s` exchanged for `s'`** between the nodes `A` and `B`. The nodes behind may read `out` and what neither writes. -/
theorem Closure.runNodes_exchange {E : RunWorld} {A B : Closure} {s s' : Segment} {out : String} {S : String → Prop}
    (hB : Closure.Reads S (Closure.views [] A) B) (hS : ∀ m, S m → m = out ∨ m ∉ s.map (·.1) ∧ m ∉ s'.map (·.1))
    (h : s.Refines (Closure.views [] A) out s') (st : Nat → Step) (db : Database) :
    ∃ st', (Closure.runNodes E [] (A ++ (s.closure ++ B)) st db).Same (fun m => S m ∨ ∃ x ∈ B, x.1 = m ∧ x.2.isView = false)
      (Closure.runNodes E [] (A ++ (s'.closure ++ B)) st' db) := by
  obtain ⟨st1, h1⟩ := h E (Closure.runNodes E [] A st db).db fun i => st (i + A.length)
  refine ⟨Closure.joinSteps A.length st (Closure.joinSteps s'.closure.length st1 fun i => st (i + s.closure.length + A.length)), ?_⟩
  rw [Closure.runNodes_append A, Closure.runNodes_join A]
  refine (Closure.State.Same.refl (fun _ => False) _).andThen fun _ => ?_
  change Closure.State.Same _
    (Closure.runNodes E (Closure.views [] A) (s.closure ++ B) (fun i => st (i + A.length)) (Closure.runNodes E [] A st db).db)
    (Closure.runNodes E (Closure.views [] A) (s'.closure ++ B)
      (Closure.joinSteps s'.closure.length st1 fun i => st (i + s.closure.length + A.length)) (Closure.runNodes E [] A st db).db)
  rw [Closure.runNodes_append s.closure, Closure.runNodes_join s'.closure, Segment.closure_views, Segment.closure_views]
  refine h1.andThen fun ok => ?_
  have hd : ∀ m, S m →
      (Closure.runNodes E (Closure.views [] A) s.closure (fun i => st (i + A.length)) (Closure.runNodes E [] A st db).db).db m =
      (Closure.runNodes E (Closure.views [] A) s'.closure st1 (Closure.runNodes E [] A st db).db).db m := fun m hm => by
    rcases hS m hm with e | ⟨h2, h3⟩
    · exact h1.tables ok m e
    · rw [← Segment.closure_names] at h2 h3
      exact (Closure.runNodes_other _ _ _ _ h2).trans (Closure.runNodes_other _ _ _ _ h3).symm
  obtain ⟨c1, c2, c3⟩ := Closure.runNodes_congr (E := E) B (st := fun i => st (i + s.closure.length + A.length)) hB hd
  exact ⟨c1, fun e => Iff.of_eq (congrArg (fun l => e ∈ l) c2), c3⟩

namespace Stages

theorem closure_congr {p q : String → Branch} : ∀ {es : Stages}, (∀ m v, (m, .kept v) ∈ es → p m = q m) → es.closure p = es.closure q
  | [], _ => rfl
  | (m, x) :: rest, h => by
    rw [closure_cons, closure_cons, closure_congr (p := p) (q := q) (es := rest) fun k v hk => h k v (List.mem_cons_of_mem _ hk)]
    cases x with
    | kept v => simp only [h m v List.mem_cons_self]
    | result | view | script | cached => rfl

/-- A full refresh with the statements of the creation is the creation. -/
theorem closure_refresh {pre post : Stages} {n : String} {u : Update} (hn : (names (pre ++ (n, .kept u) :: post)).Nodup)
    (hs : u.refresh = some u.create) {p q : String → Branch} (hp : (p n).refresh = true) (hb : (p n).present = true → u.rebuild = none) (hq : q n = ⟨false, false⟩) (hpq : ∀ m, m ≠ n → q m = p m) :
    closure (pre ++ (n, .kept u) :: post) p = closure (pre ++ (n, .kept u) :: post) q := by
  have e1 : u.segment (p n) = u.create := by cases h : (p n).present <;> simp_all [Update.segment]
  have e2 : u.segment (q n) = u.create := by simp [Update.segment, hq]
  rw [names_append] at hn
  obtain ⟨-, hn2, hn3⟩ := List.nodup_append.1 hn
  have hn2 : (Stage.names n (.kept u) ++ names post).Nodup := hn2
  have own : n ∈ Stage.names n (.kept u) := List.mem_cons_self
  have hA : closure pre q = closure pre p := closure_congr fun m v hv => hpq m fun e =>
    hn3 m (state_mem_names hv) n (List.mem_append_left _ own) e
  have hB : closure post q = closure post p := closure_congr fun m v hv => hpq m fun e =>
    (List.nodup_append.1 hn2).2.2 n own m (state_mem_names hv) e.symm
  have cp : closure (pre ++ (n, .kept u) :: post) p = closure pre p ++ (u.create.closure ++ closure post p) := by
    simp only [closure, List.flatMap_append, List.flatMap_cons, Stage.closure, e1]
  have cq : closure (pre ++ (n, .kept u) :: post) q = closure pre q ++ (u.create.closure ++ closure post q) := by
    simp only [closure, List.flatMap_append, List.flatMap_cons, Stage.closure, e2]
  rw [cp, cq, hA, hB]

/-- 題名: 全件更新の文が、作成の文と同じ結果を与えるなら、全件更新のどの実行にも、テーブルの無い状態からの作成の、結果の同じ実行がある

**A full refresh is a creation.** `db'` is the input without the content before the run. The queries of the two may differ, the names of the tables they make on
the way as well.

変数:
* `n`、`u` — 実行の前の状態を持つノードの名前と、その処理。例: `mart.daily_sales`
* `s` — 全件更新の文の並び
* `p`、`q` — 全件更新の場合と、同じノードの作成の場合。ほかのノードの場合は同じ
* `hb` — テーブルが在るときの全件更新の処理を、別に持たないこと
* `target` — 対象のテーブルの、モデルの中での名前。例: `mart.daily_sales@after`
* `db`、`db'` — 実行の前のデータベースと、そこから `n` の内容を除いたもの -/
theorem run_refresh {D : Decls} {es pre post : Stages} {n : String} {u : Update} {s : Segment} (h : WellTyped D es)
    (he : es = pre ++ (n, .kept u) :: post) (hs : u.refresh = some s) {p q : String → Branch} (hp : (p n).refresh = true)
    (hb : (p n).present = true → u.rebuild = none) (hq : q n = ⟨false, false⟩) (hpq : ∀ m, m ≠ n → q m = p m) (hr : s.Refines (Closure.views [] (closure pre p)) (after n) u.create)
    {target : String} (ht : target = after n ∨ target ∉ Stage.names n (.kept u)) {E : RunWorld} {db db' : Database}
    (hd : ∀ m, m ≠ n → db' m = db m) (st : Nat → Step) :
    ∃ st', (Closure.run E (es.closure p) target st db).ok = (Closure.run E (es.closure q) target st' db').ok ∧
      (∀ e, e ∈ (Closure.run E (es.closure p) target st db).errs ↔ e ∈ (Closure.run E (es.closure q) target st' db').errs) ∧
      ((Closure.run E (es.closure p) target st db).ok = true →
        (Closure.run E (es.closure p) target st db).rows = (Closure.run E (es.closure q) target st' db').rows) := by
  subst he
  have hm : (n, Stage.kept u) ∈ pre ++ (n, .kept u) :: post := List.mem_append_right _ List.mem_cons_self
  have e1 : u.segment (p n) = s := by cases h : (p n).present <;> simp_all [Update.segment]
  have e2 : u.segment (q n) = u.create := by simp [Update.segment, hq]
  -- the other nodes do the same in both cases
  have hn := h.names
  rw [names_append] at hn
  obtain ⟨-, hn2, hn3⟩ := List.nodup_append.1 hn
  have hn2 : (Stage.names n (.kept u) ++ names post).Nodup := hn2
  have own : n ∈ Stage.names n (.kept u) := List.mem_cons_self
  have hA : closure pre q = closure pre p := closure_congr fun m v hv => hpq m fun e =>
    hn3 m (state_mem_names hv) n (List.mem_append_left _ own) e
  have hB : closure post q = closure post p := closure_congr fun m v hv => hpq m fun e =>
    (List.nodup_append.1 hn2).2.2 n own m (state_mem_names hv) e.symm
  have cp : closure (pre ++ (n, .kept u) :: post) p = closure pre p ++ (s.closure ++ closure post p) := by
    simp only [closure, List.flatMap_append, List.flatMap_cons, Stage.closure, e1]
  have cq : closure (pre ++ (n, .kept u) :: post) q = closure pre p ++ (u.create.closure ++ closure post p) := by
    rw [← hA, ← hB]
    simp only [closure, List.flatMap_append, List.flatMap_cons, Stage.closure, e2]
  -- the names of the statements
  have in1 : ∀ m ∈ s.map (·.1), m ∈ Stage.names n (.kept u) := fun m hx =>
    (Stage.closure_names n (p n) (.kept u) m (by rw [Stage.closure, Segment.closure_names, e1]; exact hx)).1
  have in2 : ∀ m ∈ u.create.map (·.1), m ∈ Stage.names n (.kept u) := fun m hx =>
    (Stage.closure_names n (q n) (.kept u) m (by rw [Stage.closure, Segment.closure_names, e2]; exact hx)).1
  have o1 : after n ∈ s.map (·.1) := by
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 (same_columns h (mem_states.2 hm) (p n))
    rw [e1] at hx
    exact List.mem_map.2 ⟨x, hx, congrArg Prod.fst hx'⟩
  have o2 : after n ∈ u.create.map (·.1) := by
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 (same_columns h (mem_states.2 hm) (q n))
    rw [e2] at hx
    exact List.mem_map.2 ⟨x, hx, congrArg Prod.fst hx'⟩
  have view : ∀ g : Segment, after n ∈ g.map (·.1) → (closure pre p ++ (g.closure ++ closure post p)).all (·.2.isView) = false := fun g hg => by
    obtain ⟨x, hx, -⟩ := List.mem_map.1 hg
    exact List.all_eq_false.2 ⟨(x.1, x.2.node), List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩)),
      Bool.false_ne_true⟩
  have same : Closure.hasTable (closure pre p ++ (s.closure ++ closure post p)) target =
      Closure.hasTable (closure pre p ++ (u.create.closure ++ closure post p)) target := by
    have : Closure.hasTable s.closure target = Closure.hasTable u.create.closure target := by
      rw [Bool.eq_iff_iff, Segment.hasTable_iff, Segment.hasTable_iff]
      rcases ht with rfl | ht
      · exact ⟨fun _ => o2, fun _ => o1⟩
      · exact ⟨fun hx => absurd (in1 _ hx) ht, fun hx => absurd (in2 _ hx) ht⟩
    simp only [Closure.hasTable, List.any_append] at this ⊢
    rw [this]
  cases hT : Closure.hasTable (closure pre p ++ (s.closure ++ closure post p)) target with
  | false =>
    refine ⟨st, ?_⟩
    rw [cp, cq, Closure.run_noTable (view s o1) hT, Closure.run_noTable (view u.create o2) (same.symm.trans hT)]
    exact ⟨rfl, fun _ => Iff.rfl, fun _ => rfl⟩
  | true =>
    have hT' := same.symm.trans hT
    obtain ⟨st', hw⟩ := Closure.runNodes_exchange (E := E) (reads_after (p := p) h).2
      (fun m hx => by
        rcases hx with hx | hx
        · exact .inr ⟨fun hy => hx (in1 m hy), fun hy => hx (in2 m hy)⟩
        · exact .inl hx) hr st db
    -- the creation does not look at the content before the run
    have hreads := (h.closure q).reads
    rw [cq] at hreads
    have none_n : ((pre ++ (n, .kept u) :: post).stateDecls q D).tables n = none := by
      simp [stateDecls, lookup_of_mem h.names hm, hq]
    obtain ⟨c1, c2, c3⟩ := Closure.runNodes_congr (E := E) (st := st') (db := db) (db' := db') _ hreads fun m hx =>
      (hd m fun e => by
        have hx : (((pre ++ (n, .kept u) :: post).stateDecls q D).tables m).isSome = true := hx
        rw [e, none_n] at hx
        cases hx).symm
    obtain ⟨a1, a2, a3⟩ := Closure.run_nodes (E := E) (view s o1) hT st db
    obtain ⟨b1, b2, b3⟩ := Closure.run_nodes (E := E) (view u.create o2) hT' st' db'
    refine ⟨st', ?_⟩
    rw [cp, cq, a1, b1, a2, b2]
    refine ⟨hw.ok.trans c1, fun e => (hw.errs e).trans (Iff.of_eq (congrArg (fun l => e ∈ l) c2)), fun ok => ?_⟩
    have made : ∃ x ∈ closure pre p ++ (u.create.closure ++ closure post p), x.1 = target ∧ x.2.isView = false := by
      obtain ⟨x, hx, hy⟩ := List.any_eq_true.1 hT'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hy
      exact ⟨x, hx, hy⟩
    have t1 := a3 ok
    have t2 := hw.tables ok target (.inl ht.symm)
    have t3 := c3 (hw.ok.symm.trans ok) target (.inr made)
    have t4 := b3 (c1.symm.trans (hw.ok.symm.trans ok))
    exact Option.some.inj (t1.symm.trans (t2.trans (t3.trans t4)))

end Stages

end Flowtract.GoogleSql.Core
