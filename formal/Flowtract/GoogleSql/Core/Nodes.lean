import Flowtract.GoogleSql.Core.Paths
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Keeps

/-!
# Flowtract.GoogleSql.Core.Nodes — a pipeline with many tables that keep their content, node by node

With `k` tables that keep their content a run has `4 ^ k` cases, and the statements of a case are one list. Here the list is cut at the
nodes: what is shown of one node is shown for the four branches of that node only, over any content of the earlier tables that has the properties shown
of them. `StoredSteps.keep` and `StoredSteps.append` are the cut; `Stages.steps` puts the nodes together for every case.
`Verify.Program.goals_by_node` is the form for the goals.
-/

namespace Flowtract.GoogleSql.Core

/-! ## What can be stored and what cannot fail, from the form alone -/

/-- 意味: どの値も書き込める型の列であること。書き込みに失敗しうるのは、NULL の要素を持つ配列だけである。 -/
def SqlType.alwaysStored (t : SqlType) : Bool := t.storedAsIs || match t with | .float64 => true | _ => false

theorem Row.write_always : ∀ {ts : List SqlType}, ts.all SqlType.alwaysStored = true → ∀ r : Row, r.write ts ≠ none
  | _, _, [] => by unfold Row.write Datum.writeFields; exact nofun
  | [], _, _ :: _ => by unfold Row.write Datum.writeFields; exact nofun
  | t :: ts, h, v :: r => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨r', hr⟩ := Option.ne_none_iff_exists'.1 (Row.write_always h.2 r)
    have h1 := h.1
    unfold SqlType.alwaysStored at h1
    rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
    · rw [Row.write_cons_asIs h1 hr]; exact nofun
    · split at h1
      · obtain ⟨v', e⟩ := Row.write_cons_float (v := v) hr
        rw [e]; exact nofun
      · cases h1

/-! ## What a table keeps of a row -/

/-- 意味: 列の型が `ts` のテーブルに書き込んだ後の行。FLOAT64 の `-0` は `0` に、NULL の配列は空の配列になり、ほかの値は変わらない。書き込める行（`Row.write_kept_of`。配列の列が無ければ、どの行も: `Row.write_kept`）について使う。 -/
def Row.kept (ts : List SqlType) (r : Row) : Row := (r.write ts).getD r

theorem Row.write_kept_of {ts : List SqlType} {r : Row} (h : r.write ts ≠ none) : r.write ts = some (r.kept ts) := by
  obtain ⟨r', e⟩ := Option.ne_none_iff_exists'.1 h
  rw [Row.kept, e]; rfl

theorem Row.write_length : ∀ {ts : List SqlType} {r r' : Row}, r.write ts = some r' → r'.length = r.length
  | _, [], _, h | [], _ :: _, _, h => by simp [Row.write, Datum.writeFields] at h; simp [← h]
  | t :: ts, none :: r, _, h => by
    unfold Row.write Datum.writeFields at h
    obtain ⟨r₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [Row.write_length (ts := ts) h₁]
  | t :: ts, some d :: r, _, h => by
    unfold Row.write Datum.writeFields at h
    split at h
    · rename_i h₂; cases h; simp [Row.write_length (ts := ts) h₂]
    · cases h

/-- **A column whose type is stored as it is keeps its value**, whatever the types of the other columns. -/
theorem Row.write_get : ∀ {ts : List SqlType} {i : Nat} {t : SqlType} {r r' : Row}, ts[i]? = some t → t.storedAsIs = true → r.write ts = some r' →
    r'[i]? = r[i]?
  | [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _, _, [], _, _, _, h => by simp [Row.write, Datum.writeFields] at h; simp [← h]
  | u :: ts, 0, t, v :: r, r', hi, ht, h => by
    obtain rfl : u = t := by simpa using hi
    have h' := h
    unfold Row.write at h'
    have : Row.write r ts ≠ none := by
      intro e; unfold Row.write at e
      cases v <;> simp [Datum.writeFields, e] at h'
    rw [Row.write_cons_asIs ht (Row.write_kept_of this)] at h
    cases h; rfl
  | u :: ts, i + 1, t, none :: r, _, hi, ht, h => by
    unfold Row.write Datum.writeFields at h
    obtain ⟨r₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa using Row.write_get (ts := ts) (by simpa using hi) ht h₁
  | u :: ts, i + 1, t, some d :: r, _, hi, ht, h => by
    unfold Row.write Datum.writeFields at h
    split at h
    · rename_i h₂; cases h; simpa using Row.write_get (ts := ts) (by simpa using hi) ht h₂
    · cases h

theorem Row.write_kept {ts : List SqlType} (h : ts.all SqlType.alwaysStored = true) (r : Row) : r.write ts = some (r.kept ts) :=
  Row.write_kept_of (Row.write_always h r)

/-- **A column that is stored as it is keeps its value.** With it, `rfl` reads such a column of `Row.kept` where the columns before it are of this kind. -/
theorem Row.kept_cons {v : Value} {t : SqlType} {ts : List SqlType} {r : Row} (ht : t.storedAsIs = true)
    (h : ts.all SqlType.alwaysStored = true) : Row.kept (t :: ts) (v :: r) = v :: r.kept ts := by
  rw [Row.kept, Row.write_cons_asIs ht (Row.write_kept h r)]; rfl

/-- **Only the columns of type FLOAT64 can change**, whatever the row: the others hold what the query gave them. -/
theorem Row.kept_get {ts : List SqlType} {i : Nat} {t : SqlType} {r : Row} (h : ts.all SqlType.alwaysStored = true) (hi : ts[i]? = some t)
    (ht : t.storedAsIs = true) : (r.kept ts)[i]? = r[i]? := Row.write_get hi ht (Row.write_kept h r)

theorem Row.kept_typed {ts : List SqlType} {r : Row} (h : ts.all SqlType.alwaysStored = true) (ht : r.Typed ts) : (r.kept ts).Typed ts :=
  Row.write_typed ht (Row.write_kept h r)

theorem Row.kept_length {ts : List SqlType} {r : Row} (h : ts.all SqlType.alwaysStored = true) : (r.kept ts).length = r.length :=
  Row.write_length (Row.write_kept h r)

/-- The rows a table holds, where every row can be stored. -/
theorem Row.kept_rows {ts : List SqlType} (h : ts.all SqlType.alwaysStored = true) (l : Table) : l.filterMap (·.write ts) = l.map (Row.kept ts) := by
  rw [show (fun r : Row => r.write ts) = some ∘ Row.kept ts from funext (Row.write_kept h), List.filterMap_eq_map]

theorem Row.kept_asIs {ts : List SqlType} {r : Row} (h : r.write ts = some r) : r.kept ts = r := by rw [Row.kept, h]; rfl

/-- 題名: 配列の列が無いテーブルは、計算に失敗しなければ、問い合わせの行を書き込んだものを持つ

**`Closure.StoredSteps.table` for a table without an ARRAY column**: that every row can be stored needs no proof, and the table has the rows of the
query, each as `Row.kept` (a FLOAT64 -0.0 has become 0.0; `Row.kept_get` for the other columns).

変数:
* `plan` — 問い合わせ
* `h` — 問い合わせが失敗しないこと（`Rel.Risks`）と、失敗しないときの行について、残りのノードで示すこと。`t` は、できるテーブルの行 -/
theorem Closure.StoredSteps.floats {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {cols : List SqlType}
    {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, plan.Risks D (E.at n) db ch (.top n) (Row.full []) ∧
      ((plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] →
        ∀ t, ((plan.den (E.at n) db ch (.top n) (Row.full [])).rows.map (Row.kept cols)).Perm t →
          StoredSteps E inv (D.set n cols) vs rest (db.set n t)))
    (hc : cols.all SqlType.alwaysStored = true := by decide)
    (hp : (vs.plan q).push [] = plan := by rfl) : StoredSteps E inv D vs ((n, .table q cols) :: rest) db :=
  StoredSteps.table plan (fun ch => ⟨(h ch).1, fun he => ⟨fun r _ => Row.write_always hc r, fun t ht => ((h ch).2 he) t (Row.kept_rows hc _ ▸ ht)⟩⟩) hp

/-! ## Statements that cannot fail -/

/-- 意味: 文が、どのデータでも失敗しないことが、式の形だけから分かること。ビューは、読むテーブルの文の中で調べる。 -/
def Node.quiet (vs : Views) : Node → Bool
  | .view .. => true
  | .result q cols => ((vs.plan q).push []).quiet && cols.gate.isNone && cols.types.all SqlType.alwaysStored

/-! ## Cutting a list of statements -/

namespace Closure

/-- 意味: 文の並びの後で読める表。 -/
def after (D : Decls) : Closure → Decls
  | [] => D
  | (_, .view ..) :: rest => after D rest
  | (n, .result _ cols) :: rest => after (D.left n cols) rest

theorem after_contracts : ∀ (ns : Closure) {D : Decls}, (after D ns).contracts = D.contracts
  | [], _ => rfl
  | (_, .view ..) :: rest, _ => after_contracts rest
  | (_, .result _ _) :: rest, _ => (after_contracts rest).trans Decls.left_contracts

theorem after_other : ∀ (ns : Closure) {D : Decls} {m : String}, m ∉ ns.map (·.1) → (after D ns).tables m = D.tables m
  | [], _, _, _ => rfl
  | (_, .view ..) :: rest, _, _, h => after_other rest (List.not_mem_of_not_mem_cons h)
  | (n, .result _ cols) :: rest, D, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact (after_other rest (D := D.left n cols) h.2).trans (by simp [Decls.left_tables, h.1])

theorem typed_append : ∀ (ns : Closure) {D : Decls} {vs : Views} {rest : Closure},
    typed D vs (ns ++ rest) = (typed D vs ns && typed (after D ns) (views vs ns) rest)
  | [], _, _, _ => rfl
  | (n, .view q cols) :: ns, D, vs, rest => by simp only [List.cons_append, typed, typed_append ns, after, views, Bool.and_assoc]
  | (n, .result q cols) :: ns, D, vs, rest => by simp only [List.cons_append, typed, typed_append ns, after, views, Bool.and_assoc]

section
variable {E : RunWorld} {inv inv' : Database → Prop}

/-- What is shown of the last state may be weakened. -/
theorem StoredSteps.mono : ∀ {ns : Closure} {D : Decls} {vs : Views} {db : Database},
    StoredSteps E inv D vs ns db → (∀ db', inv db' → inv' db') → StoredSteps E inv' D vs ns db
  | [], _, _, _, h, hi => hi _ h
  | (_, .view ..) :: ns, _, _, _, h, hi => by unfold StoredSteps at h ⊢; exact StoredSteps.mono h hi
  | (_, .result ..) :: ns, _, _, _, h, hi => fun ch =>
    ⟨(h ch).1, fun he => ⟨((h ch).2 he).1, fun t hp => StoredSteps.mono (((h ch).2 he).2 t hp) hi⟩⟩

/-- **Statements change only the tables they make, and each has rows of its columns.** The names of the statements differ (`hn`). -/
theorem StoredSteps.keep : ∀ {ns : Closure} {D : Decls} {vs : Views} {db : Database}, E.Conforms D.contracts → D.Fits db →
    typed D vs ns = true → (ns.map (·.1)).Nodup → StoredSteps E inv D vs ns db →
    StoredSteps E (fun db' => inv db' ∧ (after D ns).Fits db' ∧ (∀ m ∉ ns.map (·.1), db' m = db m) ∧
      ∀ m q d, (m, Node.result q d) ∈ ns → ∃ t, db' m = some t ∧ ∀ r ∈ t, r.Delivered d) D vs ns db
  | [], _, _, _, _, hf, _, _, h => ⟨h, hf, fun _ _ => rfl, nofun⟩
  | (n, .view q cols) :: ns, D, vs, db, hE, hf, ht, hn, h => by
    simp only [typed, Bool.and_eq_true] at ht
    unfold StoredSteps at h ⊢
    exact (StoredSteps.keep hE hf ht.2 (List.nodup_cons.1 hn).2 h).mono fun db' ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, fun m hm => h3 m (List.not_mem_of_not_mem_cons hm), fun m q d hm => h4 m q d ((List.mem_cons.1 hm).resolve_left nofun)⟩
  | (n, .result q cols) :: ns, D, vs, db, hE, hf, ht, hn, h => fun ch => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
    refine ⟨(h ch).1, fun he => ⟨((h ch).2 he).1, fun t hp => ?_⟩⟩
    have hs : ∀ r ∈ t, r.Delivered cols := fun r hr => Rel.answer_delivered (hE n) hf (Delivery.pick_type ht.1.1 ht.1.2 db) r (hp.mem_iff.2 hr)
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.1 hn
    refine (StoredSteps.keep (D := D.left n cols) (by rwa [Decls.left_contracts]) (fits_left hf fun hd r hr => (hs r hr).stored hd) ht.2 hn2
      (((h ch).2 he).2 t hp)).mono fun db' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun m hm => ?_, fun m q' d hm => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hm
      exact (h3 m hm.2).trans (by simp [Database.set, hm.1])
    · rcases List.mem_cons.1 hm with e | hm
      · cases e; exact ⟨t, (h3 _ hn1).trans (by simp [Database.set]), hs⟩
      · exact h4 m q' d hm

/-- **The statements after a cut are shown from what holds at the cut.** -/
theorem StoredSteps.append : ∀ {ns rest : Closure} {D : Decls} {vs : Views} {db : Database}, StoredSteps E inv' D vs ns db →
    (∀ db', inv' db' → StoredSteps E inv (after D ns) (views vs ns) rest db') → StoredSteps E inv D vs (ns ++ rest) db
  | [], _, _, _, _, h, hr => hr _ h
  | (_, .view ..) :: ns, _, _, _, _, h, hr => by unfold StoredSteps at h; exact StoredSteps.append (ns := ns) h hr
  | (_, .result ..) :: ns, _, _, _, _, h, hr => fun ch =>
    ⟨(h ch).1, fun he => ⟨((h ch).2 he).1, fun t hp => StoredSteps.append (((h ch).2 he).2 t hp) hr⟩⟩

/-- 意味: 文の並びのどの文も、どのデータでも失敗しないことが、形だけから分かること。 -/
def quiet : Views → Closure → Bool
  | _, [] => true
  | vs, (n, .view q _) :: rest => quiet ((n, vs.plan q) :: vs) rest
  | vs, (_, .result q cols) :: rest => Node.quiet vs (.result q cols) && quiet vs rest

theorem StoredSteps.quiet : ∀ {ns : Closure} {D : Decls} {vs : Views} {db : Database}, Closure.quiet vs ns = true →
    StoredSteps E (fun _ => True) D vs ns db
  | [], _, _, _, _ => trivial
  | (_, .view ..) :: _, _, _, _, h => by unfold StoredSteps; exact StoredSteps.quiet h
  | (_, .result ..) :: _, _, _, _, h => fun ch => by
    simp only [Closure.quiet, Node.quiet, Bool.and_eq_true] at h
    exact ⟨Delivery.picked (P := fun p => (p.push []).Risks _ _ _ ch _ _) (Rel.quiet_risks _ h.1.1.1 _ _ _)
      fun g e => (by simp [e] at h), fun _ => ⟨fun r _ e => Row.write_always h.1.2 r (Row.give_none.1 e), fun t _ => StoredSteps.quiet h.2⟩⟩

end
end Closure

/-! ## The nodes of a pipeline -/

/-- 意味: ノードが作り、後のノードが読めるテーブルの、モデルの中での名前と列の型。実行の前の内容を持つノードでは、`after n` の名前の、
実行の後のテーブルである。論理ビューとマテリアライズドビューには無い。列の型のほかに、行をどう渡したかも持つ。 -/
def Stage.made (n : String) : Stage → List (String × Delivery)
  | .result _ cols => [(n, cols)]
  | .view .. | .cached .. => []
  | .script _ outs => outs.map fun o => (o.version, ⟨o.cols, false, none⟩)
  | .update u => [(after n, u.cols)]

/-- 意味: ノードの後で参照できるビュー。どの場合にも同じである。 -/
def Stage.views (n : String) (vs : Views) : Stage → Views
  | .view q _ | .cached q _ => (n, vs.plan q) :: vs
  | _ => vs

/-- 意味: ノードのどの場合のどの文も、どのデータでも失敗しないことが、形だけから分かること。 -/
def Stage.quiet (n : String) (vs : Views) (x : Stage) : Bool :=
  [true, false].all fun a => [true, false].all fun b => (x.closure n ⟨a, b⟩).quiet vs

theorem Stage.quiet_closure {n : String} {vs : Views} {x : Stage} (h : x.quiet n vs = true) (b : Branch) : (x.closure n b).quiet vs = true := by
  simp only [Stage.quiet, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  rcases b with ⟨_ | _, _ | _⟩
  · exact h.2.2
  · exact h.2.1
  · exact h.1.2
  · exact h.1.1

theorem Stage.closure_views (n : String) (vs : Views) (x : Stage) (b : Branch) : Closure.views vs (x.closure n b) = x.views n vs := by
  have seg : ∀ (s : Segment) (vs : Views), Closure.views vs s.closure = vs := by
    intro s
    induction s with
    | nil => exact fun _ => rfl
    | cons y s ih => exact fun vs => ih vs
  cases x with
  | script s _ => exact seg s vs
  | update u => exact seg _ vs
  | _ => rfl

namespace Stages

/-- 意味: ノードの並びの後で参照できるビュー。 -/
def views (es : Stages) : Views := es.foldl (fun vs x => x.2.views x.1 vs) []

/-- 意味: `hand` に挙げたノードのほかは、どの場合のどの文も、どのデータでも失敗しないことが、形だけから分かること。ノードの名前は互いに異なる。 -/
def quietBut (hand : List String) (es : Stages) : Bool :=
  decide (es.map (·.1)).Nodup && go [] es
where go : Views → Stages → Bool
  | _, [] => true
  | vs, x :: rest => (hand.contains x.1 || x.2.quiet x.1 vs) && go (x.2.views x.1 vs) rest

/-- 意味: 並びの中のノード `n` が作る、モデルの中での名前が `m` のテーブルの、列の型。 -/
def madeBy (es : Stages) (n m : String) : Option Delivery := (es.lookup n).bind fun x => (x.made n).lookup m

/-- 意味: ノードの並び `pre` を実行したところのデータベース `db` について、分かっていること。`db₀` は、実行の前のデータベース。
* `inputs` — 入力のテーブルは、実行の前のままであること。
* `made` — 前のノードが作ったテーブルがあり、どの行もその列のもので、`hand` に挙げたノードのテーブルでは、示した性質 `Good` も成り立つこと。 -/
structure Before (D : Decls) (hand : List String) (Good : String → Table → Prop) (pre : Stages) (db₀ db : Database) : Prop where
  inputs : ∀ m cols, D.tables m = some cols → db m = db₀ m
  made : ∀ n m cols, pre.madeBy n m = some cols → ∃ t, db m = some t ∧ (∀ r ∈ t, r.Delivered cols) ∧ (n ∈ hand → Good m t)

/-- 意味: 1 つのノードについて示すこと。ノード `n` は、並び `pre` の次にある `x` である。その 4 つの場合 `b` のどれでも、ノードの文が失敗せず、
作るテーブルに性質 `Good` が成り立つ。
* `db` — 前のノードを実行したところのデータベース。`Before` のことだけが分かっている。
* 実行の前の内容を持つノードでは、名前 `n` のテーブルは、実行の前のままである。
* 契約のほかに、宣言 `D₁` について分かることは無い。 -/
def NodeSteps (E : RunWorld) (D : Decls) (hand : List String) (Good : String → Table → Prop) (pre : Stages) (n : String) (x : Stage)
    (b : Branch) (db₀ : Database) : Prop :=
  ∀ (D₁ : Decls) (db : Database), D₁.contracts = D.contracts → Before D hand Good pre db₀ db → (x.state?.isSome = true → db n = db₀ n) →
    Closure.StoredSteps E (fun db' => ∀ o ∈ x.made n, ∃ t, db' o.1 = some t ∧ Good o.1 t) D₁ pre.views (x.closure n b) db

variable {p : String → Branch}

theorem closure_append (es fs : Stages) : closure (es ++ fs) p = closure es p ++ closure fs p := by simp [closure]

/-- Every table a node makes for the later ones is made by a statement, in every case. The statement may have a condition of its own
(`Gate`), which says nothing about the rows. -/
theorem made_mem : ∀ {es : Stages} {D : Decls} {vs : Views}, typed D vs es = true → ∀ x ∈ es, ∀ b, ∀ o ∈ x.2.made x.1,
    ∃ q g, (o.1, Node.result q { o.2 with gate := g }) ∈ x.2.closure x.1 b
  | [], _, _, _, _, hx, _, _, _ => nomatch hx
  | (n, x) :: rest, D, vs, h, y, hy, b, o, ho => by
    have seg : ∀ {s : Segment} {D₁ : Decls} {outs : List (String × List SqlType)}, s.ok D₁ vs outs = true → ∀ o ∈ outs,
        ∃ q g, (o.1, Node.result q ⟨o.2, false, g⟩) ∈ s.closure := fun hs o ho => by
      obtain ⟨z, hz, e⟩ := List.mem_map.1 ((Segment.ok_iff.1 hs).2 o ho)
      cases e
      exact ⟨z.2.rel, z.2.gate, List.mem_map.2 ⟨z, hz, rfl⟩⟩
    rcases List.mem_cons.1 hy with rfl | hr
    · cases x with
      | view | cached => cases ho
      | result q cols => obtain rfl := List.mem_singleton.1 ho; exact ⟨q, cols.gate, List.mem_singleton.2 rfl⟩
      | script s outs =>
        simp only [typed, Bool.and_eq_true] at h
        obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
        exact seg h.1 _ (List.mem_map_of_mem ho')
      | update u =>
        simp only [typed, Bool.and_eq_true] at h
        obtain rfl := List.mem_singleton.1 ho
        rcases u.segment_cases b with e | ⟨-, e⟩ | ⟨s, hs, e⟩ <;> simp only [Stage.closure, e]
        · exact seg h.1.1.1 _ (List.mem_singleton.2 rfl)
        · exact seg h.1.1.2 _ (List.mem_singleton.2 rfl)
        · rw [hs] at h; exact seg h.1.2 _ (List.mem_singleton.2 rfl)
    · cases x <;> simp only [typed, Bool.and_eq_true] at h <;> exact made_mem h.2 y hr b o ho

theorem views_closure (es : Stages) : Closure.views [] (es.closure p) = es.views := by
  have app : ∀ (a b : Closure) (vs : Views), Closure.views vs (a ++ b) = Closure.views (Closure.views vs a) b := by
    intro a
    induction a with
    | nil => exact fun _ _ => rfl
    | cons y a ih => obtain ⟨m, _ | _⟩ := y <;> exact fun b vs => ih b _
  suffices ∀ (es : Stages) vs, Closure.views vs (es.closure p) = es.foldl (fun vs x => x.2.views x.1 vs) vs from this es []
  intro es
  induction es with
  | nil => exact fun _ => rfl
  | cons x es ih => intro vs; rw [closure_cons, app, x.2.closure_views, ih]; rfl

private theorem views_snoc (es : Stages) (x : String × Stage) : views (es ++ [x]) = x.2.views x.1 es.views := by simp [views]

private theorem go_append {hand : List String} : ∀ {pre post : Stages} {vs : Views}, quietBut.go hand vs (pre ++ post) = true →
    quietBut.go hand (pre.foldl (fun vs x => x.2.views x.1 vs) vs) post = true
  | [], _, _, h => h
  | x :: pre, post, vs, h => by
    simp only [List.cons_append, quietBut.go, Bool.and_eq_true] at h
    exact go_append (pre := pre) h.2

private theorem made_names {x : String × Stage} {b : Branch} {o : String × Delivery}
    (h : ∃ q g, (o.1, Node.result q { o.2 with gate := g }) ∈ x.2.closure x.1 b) : o.1 ∈ x.2.names x.1 :=
  let ⟨_, _, h⟩ := h
  (Stage.closure_names x.1 b x.2 _ (List.mem_map.2 ⟨_, h, rfl⟩)).1

private theorem mem_of_lookup {β : Type} : ∀ {l : List (String × β)} {n : String} {v : β}, l.lookup n = some v → (n, v) ∈ l
  | (m, w) :: l, n, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [beq_iff_eq.1 e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- 題名: パイプラインのどの場合も、ノードごとに、そのノードの 4 つの場合だけを示せばよい

**The nodes put together, for one case `p` that is any case.** `hand` are the nodes for which something is shown (`hs`); the others cannot fail by their
form (`hq`), and nothing is said of their rows.

変数:
* `Good` — テーブルごとに示す性質。名前は、モデルの中での名前
* `inv` — 最後のデータベースについて示すこと -/
theorem steps {E : RunWorld} {D : Decls} {hand : List String} {Good : String → Table → Prop} {es : Stages} {db₀ : Database}
    {inv : Database → Prop} (hw : WellTyped D es) (hE : E.Conforms D.contracts) (hf : (es.stateDecls p D).Fits db₀)
    (hq : es.quietBut hand = true)
    (hs : ∀ pre n x post, es = pre ++ (n, x) :: post → n ∈ hand → NodeSteps E D hand Good pre n x (p n) db₀)
    (hi : ∀ db, Before D hand Good es db₀ db → inv db) :
    Closure.StoredSteps E inv (es.stateDecls p D) [] (es.closure p) db₀ := by
  have hc := hw.closure p
  have hnames := hw.names
  simp only [quietBut, Bool.and_eq_true, decide_eq_true_eq] at hq
  -- what holds after the nodes `pre`
  let At (pre : Stages) (db : Database) : Prop :=
    (Closure.after (es.stateDecls p D) (pre.closure p)).Fits db ∧ (∀ m ∉ (pre.closure p).map (·.1), db m = db₀ m) ∧
      ∀ x ∈ pre, ∀ o ∈ x.2.made x.1, ∃ t, db o.1 = some t ∧ (∀ r ∈ t, r.Delivered o.2) ∧ (x.1 ∈ hand → Good o.1 t)
  have before : ∀ pre post db, es = pre ++ post → At pre db → Before D hand Good pre db₀ db := by
    rintro pre post db rfl ⟨h1, h2, h3⟩
    have hsub : ∀ m ∈ (closure pre p).map (·.1), m ∈ (closure (pre ++ post) p).map (·.1) := fun m hm => by
      rw [closure_append, List.map_append]; exact List.mem_append_left _ hm
    refine ⟨fun m cols hm => h2 m fun hn => ?_, fun n m cols hm => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hsub m hn)
      obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
      rw [hw.inputs _ (List.mem_flatMap.2 ⟨z, hz, (Stage.closure_names z.1 (p z.1) z.2 _ (List.mem_map_of_mem hy)).1⟩)] at hm
      cases hm
    · obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 hm
      exact h3 (n, x) (mem_of_lookup hx) (m, cols) (mem_of_lookup ho)
  have main : ∀ post pre db, es = pre ++ post → At pre db →
      Closure.StoredSteps E inv (Closure.after (es.stateDecls p D) (pre.closure p)) pre.views (closure post p) db := by
    intro post
    induction post with
    | nil =>
      intro pre db he h
      exact hi db (by have := before pre [] db he h; rwa [show pre = es by simpa using he.symm] at this)
    | cons x post ih =>
      intro pre db he h
      have he' : es = (pre ++ [x]) ++ post := by simpa using he
      have hcon : (Closure.after (es.stateDecls p D) (pre.closure p)).contracts = D.contracts := Closure.after_contracts _
      have ht : Closure.typed (Closure.after (es.stateDecls p D) (pre.closure p)) pre.views (x.2.closure x.1 (p x.1)) = true := by
        have := hc.types
        rw [he, closure_append, closure_cons, Closure.typed_append, Closure.typed_append, views_closure, ← he] at this
        simp only [Bool.and_eq_true] at this
        exact this.2.1
      have hn := hnames
      rw [he, names_append, names_cons] at hn
      obtain ⟨-, hn2, hn3⟩ := List.nodup_append.1 hn
      have own : x.2.state?.isSome = true → db x.1 = db₀ x.1 := fun hu => h.2.1 _ fun hm => by
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
        obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
        have h1 := (Stage.closure_names z.1 (p z.1) z.2 _ (List.mem_map_of_mem hy)).1
        rw [e] at h1
        refine hn3 _ (List.mem_flatMap.2 ⟨z, hz, h1⟩) _ (List.mem_append_left _ ?_) rfl
        obtain ⟨n, x⟩ := x
        cases x <;> first | exact List.mem_cons_self | cases hu
      have step : Closure.StoredSteps E (fun db' => x.1 ∈ hand → ∀ o ∈ x.2.made x.1, ∃ t, db' o.1 = some t ∧ Good o.1 t)
          (Closure.after (es.stateDecls p D) (pre.closure p)) pre.views (x.2.closure x.1 (p x.1)) db := by
        by_cases hh : x.1 ∈ hand
        · exact (hs pre x.1 x.2 post he hh _ db hcon (before pre (x :: post) db he h) own).mono fun _ h _ => h
        · have := go_append (hand := hand) (pre := pre) (post := x :: post) (vs := []) (by rw [← he]; exact hq.2)
          simp only [quietBut.go, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, hh, false_or] at this
          exact (Closure.StoredSteps.quiet (Stage.quiet_closure this.1 (p x.1))).mono fun _ _ h => absurd h hh
      rw [closure_cons]
      have hnx : ((x.2.closure x.1 (p x.1)).map (·.1)).Nodup := by
        have := hc.names
        rw [he, closure_append, closure_cons, List.map_append, List.map_append] at this
        exact (List.nodup_append.1 (List.nodup_append.1 this).2.1).1
      refine (step.keep (hcon ▸ hE) h.1 ht hnx).append fun db' ⟨h1, h2, h3, h4⟩ => ?_
      have e1 : closure (pre ++ [x]) p = closure pre p ++ x.2.closure x.1 (p x.1) := by simp [closure]
      have := ih (pre ++ [x]) db' he' ⟨?_, ?_, ?_⟩
      · rwa [e1, after_append, views_snoc, ← x.2.closure_views x.1 pre.views (p x.1)] at this
      · rwa [e1, after_append]
      · intro m hm
        rw [e1, List.map_append, List.mem_append, not_or] at hm
        exact (h3 m hm.2).trans (h.2.1 m hm.1)
      · intro y hy o ho
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨t, ht, hg⟩ := h.2.2 y hy o ho
          refine ⟨t, (h3 o.1 fun hm => ?_).trans ht, hg⟩
          have m1 := made_names (made_mem hw.types y (he ▸ List.mem_append_left _ hy) (p y.1) o ho)
          have m2 := (Stage.closure_names x.1 (p x.1) x.2 _ hm).1
          exact hn3 _ (List.mem_flatMap.2 ⟨y, hy, m1⟩) _ (List.mem_append_left _ m2) rfl
        · obtain rfl := List.mem_singleton.1 hy
          obtain ⟨q, g, hq'⟩ := made_mem hw.types y (he ▸ List.mem_append_right _ List.mem_cons_self) (p y.1) o ho
          obtain ⟨t, ht, hr⟩ := h4 o.1 q _ hq'
          refine ⟨t, ht, fun r h => (hr r h).ungated, fun hh => ?_⟩
          obtain ⟨t', ht', hg⟩ := h1 hh o ho
          cases ht.symm.trans ht'
          exact hg
  exact main es [] db₀ rfl ⟨hf, fun _ _ => rfl, nofun⟩
where
  after_append : ∀ {a b : Closure} {D : Decls}, Closure.after D (a ++ b) = Closure.after (Closure.after D a) b
    | [], _, _ => rfl
    | (_, .view ..) :: a, _, _ => after_append (a := a)
    | (_, .result ..) :: a, _, _ => after_append (a := a)

/-- A node with a name of its own stands at one place. -/
theorem split_unique {n : String} : ∀ {es pre pre' post post' : Stages} {x x' : Stage}, (es.map (·.1)).Nodup →
    es = pre ++ (n, x) :: post → es = pre' ++ (n, x') :: post' → pre = pre' ∧ x = x'
  | _, [], [], _, _, _, _, _, h, h' => by cases h.symm.trans h'; exact ⟨rfl, rfl⟩
  | _, [], y :: pre', _, _, _, _, hn, h, h' => by
    cases h.symm.trans h'; subst h
    exact absurd (List.mem_map.2 ⟨_, List.mem_append_right pre' List.mem_cons_self, rfl⟩) (List.nodup_cons.1 hn).1
  | _, y :: pre, [], _, _, _, _, hn, h, h' => by
    cases h'.symm.trans h; subst h'
    exact absurd (List.mem_map.2 ⟨_, List.mem_append_right pre List.mem_cons_self, rfl⟩) (List.nodup_cons.1 hn).1
  | _, y :: pre, y' :: pre', post, post', _, _, hn, h, h' => by
    obtain ⟨rfl, e⟩ := List.cons.inj (h.symm.trans h')
    subst h
    obtain ⟨rfl, rfl⟩ := split_unique (List.nodup_cons.1 hn).2 rfl e
    exact ⟨rfl, rfl⟩

theorem hasTable_of_made {es : Stages} {D : Decls} (h : typed D [] es = true) {n m : String} {cols : Delivery}
    (hm : es.madeBy n m = some cols) : Closure.hasTable (es.closure p) m = true := by
  obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 hm
  obtain ⟨q, g, hq⟩ := made_mem h (n, x) (mem_of_lookup hx) (p n) (m, cols) (mem_of_lookup ho)
  exact List.any_eq_true.2 ⟨_, List.mem_flatMap.2 ⟨(n, x), mem_of_lookup hx, hq⟩, by simp [Node.isView]⟩

end Stages

end Flowtract.GoogleSql.Core
