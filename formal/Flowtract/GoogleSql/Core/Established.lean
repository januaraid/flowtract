import Flowtract.GoogleSql.Core.Early
import Flowtract.GoogleSql.Core.Tables
import Flowtract.GoogleSql.Core.Together
import Flowtract.GoogleSql.Core.NameEq

/-!
# Flowtract.GoogleSql.Core.Established — what an established verification of a requirement is

A proof of `Closure.Goal` alone is not enough. The goal is a statement about every world and
every input that meets the premises, so it is true for want of a case if the premises contradict
one another; and the meaning of a plan is the meaning in BigQuery only if the plan has a type
(grouping FLOAT64, for example, is refused by type and would be computed wrongly).
`Closure.Established` has the four parts:

* `typed` — the closure is in order: every node has a name of its own that is no input table, every
  query has a type, and it is the declared one of its node (computed). So every query reads inputs
  and earlier nodes only (`WellTyped.reads`), and nothing a premise says about a table the
  pipeline writes has an effect (`Goal.inputs_only`);
* `distinct` — the contracts have different callees;
* `witness` — **one** world, **one** content of the tables and **one** run meet all premises
  together: contracts, schemas, REQUIRED, the author's, and the sizes. So every contract permits
  some outcome for every argument of its types (`Established.answered`): no contract without an
  outcome establishes anything;
* `goal` — the goal is proved.

`Established.result`: then some run does take place, succeeds and satisfies the statement.
`Established.holds`: and so does every run on which the premises hold.

Further: what is stored or returned was written by the rule of `Row.write` and has the declared
types (`runNodes_stored`, `run_stored`, `Rel.answer_typed`), and no error of the reference in
`Core.Early` occurs at any node (`Holds.no_fault`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 契約の宣言が使えること。呼び出しの相手ごとに契約は 1 つで、どの契約も満たせる。値を定めきっていない組み込み関数ごとにも、
契約は 1 つまでである。 -/
structure Decls.Sound (D : Decls) : Prop where
  distinct : (D.contracts.map (·.callee)).Nodup
  realizable : ∀ c ∈ D.contracts, c.Realizable
  separate : (D.contracts.filterMap (·.knows)).Nodup

/-- **Contracts that are declared soundly have a conforming world for a whole run**, whatever
the moments of the nodes are, and whatever the functions left open are, unless a contract is about their values.

**契約の宣言が使えるなら、すべてのノードで、すべての契約に従う世界がある。** -/
theorem Decls.Sound.exists_world {D : Decls} (h : D.Sound) (day : String → Clock) (fns : Fns) (own : String → Fns := fun _ => fns) :
    ∃ E : RunWorld, E.day = day ∧ ((∀ c ∈ D.contracts, c.knows = none) → E.fns = fns ∧ E.own = own) ∧ E.Conforms D.contracts := by
  obtain ⟨w, -, -, hw⟩ := World.exists_conforming ⟨.ofDay 0 (by decide), fns⟩ h.distinct h.realizable h.separate
  obtain ⟨F, hF, sF⟩ := fns.exists_suiting h.separate h.realizable
  have each := fun n => (own n).exists_suiting h.separate h.realizable
  refine ⟨⟨day, F, w.ext, fun n => (each n).choose⟩, rfl, fun hn => ⟨hF hn, funext fun n => (each n).choose_spec.1 hn⟩, fun n c hc => ⟨(hw c hc).permits, (hw c hc).same, fun f hf vs => ?_⟩⟩
  simp only [RunWorld.at, RunWorld.env, Fns.mix_value]
  split
  · exact sF c hc f hf vs
  · exact (each n).choose_spec.2 c hc f hf vs

section
variable {D : Decls} {q : Rel} {cols : Delivery} {db : Database} {w : World} {ch : Choice} {node : String}

/-- 題名: 問い合わせが渡す行は、その問い合わせの列の型を持つ

The delivered rows have the types of the query. -/
theorem Rel.answer_typed (hw : w.Conforms D.contracts) (hdb : D.Fits db) (hq : q.type? D [] = some cols.types) :
    ∀ r ∈ (q.answer cols w db ch node).rows, r.Typed cols.types := by
  intro r hr
  obtain ⟨r', h1, h2⟩ := List.mem_filterMap.1 hr
  exact Row.give_typed (((q.push []).den_typed hw hdb (q.push_type hq nofun) ch (.top node) (o := [])
    (show CellsTyped [] [] from trivial)).rows r' h1) h2

/-- Each delivered row is as `cols` says: one a table can hold, or, where rows are only read, one of the types with no NULL element. -/
theorem Rel.answer_delivered (hw : w.Conforms D.contracts) (hdb : D.Fits db) (hq : q.type? D [] = some cols.types) :
    ∀ r ∈ (q.answer cols w db ch node).rows, r.Delivered cols := by
  intro r hr
  obtain ⟨r', h1, h2⟩ := List.mem_filterMap.1 hr
  exact .of_give (((q.push []).den_typed hw hdb (q.push_type hq nofun) ch (.top node) (o := [])
    (show CellsTyped [] [] from trivial)).rows r' h1) h2

theorem Rel.answer_stored : ∀ r ∈ (q.answer cols w db ch node).rows, r.give cols = some r := by
  intro r hr
  obtain ⟨r', -, h2⟩ := List.mem_filterMap.1 hr
  exact Row.give_again h2

end

namespace Closure

/-! ## Types -/

/-- 意味: ノードの条件に型が付くこと。条件のテーブルは、真偽値の 1 列を持ち、文の直前の版は、ノードと同じ列を持つ。条件の無いノードでは、いつも成り立つ。 -/
def _root_.Flowtract.GoogleSql.Core.Delivery.typed (D : Decls) (d : Delivery) : Bool := d.gate.all fun g =>
  decide (D.tables g.flag = some [.bool]) && g.before.all fun b => decide (D.tables b = some d.types)

/-- 意味: どのノードの問い合わせにも型が付き、それがノードに書かれた列の型であること。ノードの条件にも型が付くこと。 -/
def typed (D : Decls) : Views → Closure → Bool
  | _, [] => true
  | vs, (n, .view q cols) :: rest => decide ((vs.plan q).type? D [] = some cols) && typed D ((n, vs.plan q) :: vs) rest
  | vs, (n, .result q cols) :: rest => decide ((vs.plan q).type? D [] = some cols.types) && cols.typed D && typed (D.left n cols) vs rest

/-- 意味: 閉包の形が整っていること。
* `names` — ノードの名前が互いに異なる。
* `inputs` — どのノードの名前も、宣言された入力テーブルの名前ではない。パイプラインが自分で作るテーブルを、入力として
  前提に置くことはできない。
* `types` — どの問い合わせにも、書かれたとおりの型が付く。読めるのは、入力テーブルと、前のノードだけである。
* `columns` — どの列の型も、BigQuery にある型である。 -/
structure WellTyped (D : Decls) (nodes : Closure) : Prop where
  names : (nodes.map (·.1)).Nodup
  inputs : ∀ n ∈ nodes.map (·.1), D.tables n = none
  types : typed D [] nodes = true
  columns : ∀ x ∈ nodes, x.2.cols.all SqlType.exists = true

instance {D : Decls} {nodes : Closure} : Decidable (WellTyped D nodes) :=
  have := @List.nodupDecidable _ nameEq (nodes.map (·.1))
  decidable_of_iff ((nodes.map (·.1)).Nodup ∧ (∀ n ∈ nodes.map (·.1), D.tables n = none) ∧ typed D [] nodes = true ∧
    ∀ x ∈ nodes, x.2.cols.all SqlType.exists = true) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

/-! ## Every query reads inputs and earlier nodes only -/

/-- **A query that has a type reads declared tables only.** -/
theorem _root_.Flowtract.GoogleSql.Core.Rel.type_tables {D : Decls} (q : Rel) : ∀ {os ts : List SqlType}, q.type? D os = some ts →
    ∀ n ∈ q.tables, (D.tables n).isSome := by
  induction q generalizing D with
  | scan n => intro os ts h m hm; simp only [Rel.tables, List.mem_singleton] at hm; simp [hm, show D.tables n = some ts from h]
  | values => intro _ _ _ m hm; simp [Rel.tables] at hm
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro os ts h m hm
    unfold Rel.type? at h
    split at h
    · rename_i h1 h2
      rcases List.mem_append.1 hm with hm | hm
      · exact ihl h1 m hm
      · exact ihr h2 m hm
    · cases h
  | apply k n sub q ihs ih =>
    intro os ts h m hm
    unfold Rel.type? at h
    split at h
    · rename_i us h1
      rcases List.mem_append.1 hm with ha | ha
      · split at h
        · split at h
          · rename_i h2; exact ihs h2 m ha
          · rename_i h2; exact ihs h2 m ha
          · cases h
        · cases h
      · exact ih h1 m ha
    · cases h
  | recur d b st ihb ihs =>
    intro os ts h m hm
    obtain ⟨hb, hs, -⟩ := Rel.type?_recur h
    rcases List.mem_append.1 hm with hm | hm
    · exact ihb hb m hm
    · obtain ⟨hm, hne⟩ := List.mem_filter.1 hm
      have hne : m ≠ workName := of_decide_eq_true hne
      have := ihs (D := D.set workName ts) hs m hm
      simpa only [Decls.set, ite_eq_right hne] using this
  | _ =>
    rename_i ih
    intro os ts h m hm
    unfold Rel.type? at h
    split at h
    · rename_i h1
      first | exact ih h1 m hm | (rename_i h2; exact ih h2 m hm)
    · cases h

theorem _root_.Flowtract.GoogleSql.Core.Delivery.typed_iff {D : Decls} {d : Delivery} : d.typed D = true ↔ ∀ g, d.gate = some g →
    D.tables g.flag = some [.bool] ∧ ∀ b, g.before = some b → D.tables b = some d.types := by
  unfold Delivery.typed
  cases d.gate with
  | none => simp
  | some g => cases h : g.before <;> simp [h]

/-- What is computed where a condition does not hold has the types of the node. -/
theorem _root_.Flowtract.GoogleSql.Core.Delivery.pick_type {D : Decls} {d : Delivery} {q : Rel} (hq : q.type? D [] = some d.types)
    (h : d.typed D = true) (db : Database) : (d.pick db q).type? D [] = some d.types :=
  Delivery.picked (P := fun p => p.type? D [] = some d.types) hq fun g hg => by
    have h2 := (Delivery.typed_iff.1 h g hg).2
    unfold Gate.idle
    split
    · rename_i b hb; exact h2 b hb
    · rfl

theorem _root_.Flowtract.GoogleSql.Core.Delivery.typed_reads {D : Decls} {d : Delivery} (h : d.typed D = true) :
    ∀ n ∈ d.reads, (D.tables n).isSome := by
  intro n hn
  unfold Delivery.reads at hn
  split at hn
  · cases hn
  · rename_i g hg
    obtain ⟨h1, h2⟩ := Delivery.typed_iff.1 h g hg
    rcases List.mem_cons.1 hn with rfl | hn
    · simp [h1]
    · simp [h2 n (by simpa using hn)]

theorem typed_reads : ∀ (nodes : Closure) {D : Decls} {S : String → Prop} {vs : Views}, (∀ n, (D.tables n).isSome → S n) →
    typed D vs nodes = true → Reads S vs nodes
  | [], _, _, _, _, _ => trivial
  | (n, .view q cols) :: rest, D, S, vs, hS, h => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun m hm => hS m (Rel.type_tables _ h.1 m hm), typed_reads rest hS h.2⟩
  | (n, .result q cols) :: rest, D, S, vs, hS, h => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨fun m hm => (List.mem_append.1 hm).elim (fun hm => hS m (Rel.type_tables _ h.1.1 m hm)) fun hm => hS m (Delivery.typed_reads h.1.2 m hm), typed_reads rest (fun m hm => ?_) h.2⟩
    by_cases he : m = n
    · exact .inr he
    · exact .inl (hS m (by simpa [Decls.left_tables, he] using hm))

/-- 題名: 形の整った閉包では、どのノードも、宣言された入力テーブルか、前のノードが作るテーブルだけを読む

**A closure in order reads inputs and earlier nodes only.** -/
theorem WellTyped.reads {D : Decls} {nodes : Closure} (h : WellTyped D nodes) :
    Reads (fun n => (D.tables n).isSome) [] nodes := typed_reads nodes (fun _ => id) h.types

/-- 題名: 形の整った閉包の実行の結果は、宣言された入力テーブルの内容だけで決まる

**What the pipeline writes has no content before the run that matters.** `db'` may differ from `db`
at every table that is no declared input, those of the nodes included. -/
theorem WellTyped.run_inputs {D : Decls} {nodes : Closure} (h : WellTyped D nodes) {E : RunWorld} {target : String}
    {st : Nat → Step} {db db' : Database} (hd : ∀ n, (D.tables n).isSome → db n = db' n)
    (he : (run E nodes target st db).errs = []) : run E nodes target st db' = run E nodes target st db :=
  run_congr h.reads hd he

/-- 題名: パイプラインが自分で作るテーブルについての前提は、証明の対象を弱めない

**A premise about a table that is no declared input gains nothing.** From a goal proved under
`assume` the goal follows for every input that agrees, at the declared inputs, with one that meets
`assume`. In particular a premise about a table a node writes excludes no run: `inputs` says that
such a table is no declared input.

変数:
* `assume` — 作成者の前提。宣言されていないテーブルについて述べていてもよい。例: `raw.orders` の注文 ID は重複しない
* `post` — 要件の文。例: 結果の金額は正である -/
theorem Goal.inputs_only {D : Decls} {nodes : Closure} {required : String → List Nat} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop} (hw : WellTyped D nodes)
    (hg : Goal D required nodes target assume post) :
    ∀ (E : RunWorld) (db db' : Database), E.Conforms D.contracts → D.Fits db → Required required db → assume E db →
      (∀ n, (D.tables n).isSome → db n = db' n) → ∀ st,
      (∀ k ∈ sizes nodes target, SizeFits E nodes target db' st k) →
      (run E nodes target st db').errs = [] ∧ post E db (run E nodes target st db').rows := by
  intro E db db' hE hf hr ha hd st hs
  obtain ⟨h1, h2⟩ := hg E db hE hf hr ha st fun k hk => sizeFits_congr hw.reads hd (hs k hk)
  rw [hw.run_inputs hd h1]
  exact ⟨h1, h2⟩

section
variable {E : RunWorld} {D : Decls} {n target : String} {db : Database} {vs : Views} {q : Rel} {cols : Delivery}

theorem fits_left {d : Delivery} {t : Table} (h : D.Fits db) (ht : d.asRead = false → ∀ r ∈ t, r.Stored d.types) : (D.left n d).Fits (db.set n t) := by
  intro m ts hm
  rw [Decls.left_tables] at hm
  by_cases he : m = n
  · cases hd : d.asRead <;> simp only [he, hd, ↓reduceIte, Option.some.injEq, Bool.false_eq_true, reduceCtorEq] at hm
    exact ⟨t, by simp [Database.set, he], hm ▸ ht hd⟩
  · simp only [he, ↓reduceIte] at hm
    simpa [Database.set, he] using h m ts hm

theorem fits_set {cols : List SqlType} {t : Table} (h : D.Fits db) (ht : ∀ r ∈ t, r.Stored cols) : (D.set n cols).Fits (db.set n t) := by
  intro m ts hm
  by_cases he : m = n
  · simp only [Decls.set, he, ↓reduceIte, Option.some.injEq] at hm
    exact ⟨t, by simp [Database.set, he], hm ▸ ht⟩
  · simp only [Decls.set, he, ↓reduceIte] at hm
    simpa [Database.set, he] using h m ts hm

/-! ## What is stored -/

theorem runNodes_other : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), n ∉ nodes.map (·.1) →
    (runNodes E vs nodes st db).db n = db n
  | [], _, _, _, _ => rfl
  | (_, .view ..) :: rest, _, _, _, h => runNodes_other rest _ _ _ fun hn => h (List.mem_cons_of_mem _ hn)
  | (m, .result q cols) :: rest, vs, st, db, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold runNodes
    simp only
    split
    · exact (runNodes_other rest _ _ _ h.2).trans (by simp [Database.set, h.1])
    · rfl

/-- 題名: 実行が残すどのテーブルの行も、もう一度渡しても、失敗せず、変わらない

**Every table a run stores was written by the rule** (`Row.write`): writing it again changes
nothing and does not fail. Of a node whose rows are only read (`Delivery.asRead`) it says that they can be read again.

仮定は、ノードの名前が互いに異なること（`hn`）と、実行が成功したこと（`ok`）である。 -/
theorem runNodes_stored : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), (nodes.map (·.1)).Nodup →
    (runNodes E vs nodes st db).ok = true → ∀ n q cols, (n, Node.result q cols) ∈ nodes →
    ∃ t, (runNodes E vs nodes st db).db n = some t ∧ ∀ r ∈ t, r.give cols = some r
  | [], _, _, _, _, _, _, _, _, h => nomatch h
  | (_, .view ..) :: rest, vs, st, db, hn, ok, n, q, cols, h => by
    refine runNodes_stored rest _ _ _ (List.nodup_cons.1 hn).2 ok n q cols ?_
    rcases List.mem_cons.1 h with h | h
    · cases h
    · exact h
  | (m, .result p cs) :: rest, vs, st, db, hn, ok, n, q, cols, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    unfold runNodes at ok ⊢
    simp only at ok ⊢
    split at ok
    · rename_i hok
      simp only [hok, ↓reduceIte]
      rcases List.mem_cons.1 h with h | h
      · cases h
        refine ⟨(st 0).stored.run ((cs.pick db (vs.plan p)).answer cs (E.at m) db (st 0).choice m).rows,
          (runNodes_other rest _ _ _ h1).trans (by simp [Database.set]), fun r hr => ?_⟩
        exact Rel.answer_stored r (((st 0).stored.perm _).mem_iff.1 hr)
      · exact runNodes_stored rest _ _ _ h2 ok n q cols h
    · cases ok

theorem lookup_mem {x : Node} : ∀ {nodes : Closure}, (nodes.map (·.1)).Nodup → (n, x) ∈ nodes → nodes.lookup n = some x
  | (m, y) :: rest, hn, hx => by
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 hn
    rcases List.mem_cons.1 hx with h | h
    · cases h; simp
    · have : n ≠ m := fun e => h3 (e ▸ List.mem_map_of_mem (f := (·.1)) h)
      simpa [List.lookup_cons, beq_eq_false_iff_ne.2 this] using lookup_mem h4 h

/-- The rows of the target meet the rule by which they are delivered. Of a table this says that no array is NULL or has a NULL element, and that no
zero is negative; of a view only that no array has a NULL element (`Row.give_asRead`).

**対象の結果にも、NULL の要素を持つ配列は無い。対象がテーブルなら、NULL の配列も無い。** -/
theorem run_stored {nodes : Closure} (hn : (nodes.map (·.1)).Nodup) {st : Nat → Step}
    (ok : (run E nodes target st db).ok = true) :
    ∀ r ∈ (run E nodes target st db).rows, r.give (nodes.deliveryOf target) = some r := by
  unfold run at ok ⊢
  split
  · split
    · exact fun r hr => Rel.answer_stored r (((st 0).stored.perm _).mem_iff.1 hr)
    · nofun
  · rename_i h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at ok
    split
    · rename_i h2
      simp only [h2, ↓reduceIte] at ok
      obtain ⟨⟨m, x⟩, hx, hm⟩ := List.any_eq_true.1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hm
      obtain ⟨rfl, hm⟩ := hm
      cases x with
      | view => cases hm
      | result q cols =>
        have hl : nodes.deliveryOf m = cols := by simp [deliveryOf, lookup_mem hn hx, Node.delivery]
        split at ok
        · rename_i t ht
          obtain ⟨t', h5, h6⟩ := runNodes_stored nodes [] st db hn ok m q cols hx
          rw [ht] at h5; cases h5
          simp only [ht]
          exact hl ▸ h6
        · cases ok
    · nofun

/-! ## The types of the columns say nothing where there is no array -/

/-- The closure without its column types. -/
def erase (nodes : Closure) : Closure := nodes.map fun x => (x.1, match x.2 with
  | .result q d => .result q ⟨[], false, d.gate⟩
  | .view q _ => .view q [])

/-- 意味: どのノードにも、配列か FLOAT64 を含む列が無いこと。 -/
def asIs (nodes : Closure) : Bool := nodes.all fun x => x.2.cols.all SqlType.storedAsIs

theorem runNodes_erase : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), nodes.asIs = true →
    runNodes E vs nodes.erase st db = runNodes E vs nodes st db
  | [], _, _, _, _ => rfl
  | (n, .view q cols) :: rest, vs, st, db, h => by
    simp only [asIs, List.all_cons, Bool.and_eq_true] at h
    exact runNodes_erase rest _ _ _ h.2
  | (n, .result q cols) :: rest, vs, st, db, h => by
    simp only [asIs, List.all_cons, Bool.and_eq_true] at h
    change runNodes E vs ((n, .result q ⟨[], false, cols.gate⟩) :: erase rest) st db = _
    have hp : ((Delivery.pick ⟨[], false, cols.gate⟩ db (vs.plan q)).run (E.at n) db (st 0).choice n) =
        ((cols.pick db (vs.plan q)).run (E.at n) db (st 0).choice n) := by
      unfold Delivery.pick
      cases cols.gate with
      | none => rfl
      | some g =>
        simp only
        split
        · rfl
        · obtain ⟨f, _ | b⟩ := g <;> rfl
    unfold runNodes
    simp only [Rel.answer_asIs (cols := ⟨[], false, cols.gate⟩) rfl, Rel.answer_asIs (cols := cols) h.1, hp, runNodes_erase rest _ _ _ h.2]

theorem erase_isView (nodes : Closure) : nodes.erase.all (·.2.isView) = nodes.all (·.2.isView) := by
  simp only [erase, List.all_map]
  congr 1; funext x; obtain ⟨n, _ | _⟩ := x <;> rfl

theorem erase_hasTable (nodes : Closure) : hasTable nodes.erase target = hasTable nodes target := by
  simp only [hasTable, erase, List.any_map]
  congr 1; funext x; obtain ⟨n, _ | _⟩ := x <;> rfl

theorem erase_views : ∀ (nodes : Closure) (vs : Views), views vs nodes.erase = views vs nodes
  | [], _ => rfl
  | (_, .view ..) :: rest, _ => erase_views rest _
  | (_, .result ..) :: rest, _ => erase_views rest _

theorem erase_go : ∀ (nodes : Closure) (vs : Views), sizes.go vs nodes.erase = sizes.go vs nodes
  | [], _ => rfl
  | (_, .view ..) :: rest, _ => erase_go rest _
  | (_, .result q _) :: rest, vs => congrArg (((vs.plan q).push []).sizes ++ ·) (erase_go rest vs)

theorem colsOf_asIs : ∀ {nodes : Closure}, nodes.asIs = true → (nodes.colsOf target).all SqlType.storedAsIs = true
  | [], _ => rfl
  | (n, x) :: rest, h => by
    simp only [asIs, List.all_cons, Bool.and_eq_true] at h
    have ih := colsOf_asIs (nodes := rest) h.2
    unfold colsOf at ih ⊢
    simp only [List.lookup_cons]
    split
    · exact h.1
    · exact ih

theorem deliveryOf_asIs {nodes : Closure} (h : nodes.asIs = true) : (nodes.deliveryOf target).types.all SqlType.storedAsIs = true :=
  deliveryOf_types ▸ colsOf_asIs h

theorem erase_asIs (nodes : Closure) : nodes.erase.asIs = true := by
  simp only [asIs, erase, List.all_map, List.all_eq_true]
  rintro ⟨n, _ | _⟩ _ <;> rfl

theorem run_erase {nodes : Closure} (h : nodes.asIs = true) (st : Nat → Step) :
    run E nodes.erase target st db = run E nodes target st db := by
  unfold run
  simp only [erase_isView, erase_hasTable, erase_views, runNodes_erase nodes _ _ _ h,
    Rel.answer_asIs (deliveryOf_asIs h), Rel.answer_asIs (deliveryOf_asIs (erase_asIs nodes))]

/-- **Without an array the column types of the nodes do not matter**: the goal is the same.

**配列を含む列が無ければ、ノードに書かれた列の型は、証明の対象を変えない。** -/
theorem goal_erase {nodes : Closure} (h : nodes.asIs = true) {required : String → List Nat}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop} :
    Goal D required nodes.erase target assume post ↔ Goal D required nodes target assume post := by
  have hs : sizes nodes.erase target = sizes nodes target := by
    unfold sizes; simp only [erase_isView, erase_views, erase_go]
  unfold Goal SizeFits
  simp only [run_erase h, hs]

/-! ## No fault at any node -/

/-- **No fault of the reference** (`Rel.Fault`) at any node of a run: for every choice at the
node, and then, for every table it may store, at the nodes after it.

意味: パイプラインのどのノードでも、基準となる記述（`Core.Early`）のエラーが起こらないこと。前のノードが保存しうる
どのテーブルに対しても言う。 -/
def Faultless (E : RunWorld) : Views → Closure → Database → Prop
  | _, [], _ => True
  | vs, (n, .view q _) :: rest, db => Faultless E ((n, vs.plan q) :: vs) rest db
  | vs, (n, .result q cols) :: rest, db => ∀ ch,
    ¬ ((cols.pick db (vs.plan q)).push []).Fault (E.at n) db ch (.top n) [] ∧
      ∀ t, ((cols.pick db (vs.plan q)).answer cols (E.at n) db ch n).rows.Perm t → Faultless E vs rest (db.set n t)

theorem Good.faultless {inv : Database → Prop} : ∀ (nodes : Closure) {vs : Views} {db : Database}, Good E vs nodes db inv →
    Faultless E vs nodes db
  | [], _, _, _ => trivial
  | (_, .view ..) :: rest, _, _, h => Good.faultless rest (good_view.1 h)
  | (_, .result ..) :: rest, _, _, h => fun ch =>
    ⟨fun hf => let ⟨ch', _, he⟩ := Rel.fault_permitted hf
      he (Rel.answer_errs.1 (good_table.1 h ch').1).1,
     fun t ht => Good.faultless rest ((good_table.1 h ch).2 t ht)⟩

/-- 題名: 検証が成立したパイプラインでは、どのノードでも、早い評価を含めて、エラーは起こらない

**An established verification excludes every fault of the reference, at every node** — or, for a
target that is a view, in its plan. -/
theorem Holds.no_fault {nodes : Closure} {post : Table → Prop} (h : Holds E nodes target db post) :
    if nodes.all (·.2.isView) then
      ∀ plan, (views [] nodes).lookup target = some plan → ∀ ch, ¬ (plan.push []).Fault (E.at target) db ch (.top target) []
    else Faultless E [] nodes db := by
  split
  · rename_i hv
    intro plan hp ch hf
    obtain ⟨ch', _, he⟩ := Rel.fault_permitted hf
    exact he (Rel.answer_errs.1 ((holds_view hv hp).1 h ch').1).1
  · rename_i hv
    simp only [Bool.not_eq_true] at hv
    cases ht : hasTable nodes target with
    | true => exact Good.faultless nodes ((holds_table hv ht).1 h)
    | false => exact absurd (holds_iff.1 h fun _ => {}).1 (by simp [run, hv, ht, noRun])

end

/-! ## The established verification -/

/-- **One run meets all premises together.**

意味: 契約、入力のスキーマ、REQUIRED、作成者の前提、大きさの前提を、**同時に**満たす 1 つの世界、1 つの入力、1 回の
実行があること。 -/
def Witness (D : Decls) (required : String → List Nat) (nodes : Closure) (target : String)
    (assume : RunWorld → Database → Prop) : Prop :=
  ∃ (E : RunWorld) (db : Database) (st : Nat → Step), E.Conforms D.contracts ∧ D.Fits db ∧ Required required db ∧
    assume E db ∧ ∀ k ∈ sizes nodes target, SizeFits E nodes target db st k

/-- **An established verification of a requirement.** The product must accept nothing less.

意味: 1 つの要件の検証が成立していること。型が付くこと、契約の相手が互いに異なること、すべての前提を同時に満たす実行が
あること、証明の対象が証明されていることの、4 つがそろっている。 -/
structure Established (D : Decls) (required : String → List Nat) (nodes : Closure) (target : String)
    (assume : RunWorld → Database → Prop) (post : RunWorld → Database → Table → Prop) : Prop where
  typed : WellTyped D nodes
  distinct : (D.contracts.map (·.callee)).Nodup
  witness : Witness D required nodes target assume
  goal : Goal D required nodes target assume post

section
variable {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
  {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}

/-- 題名: 成立した検証には、実際に成功して要件を満たす実行がある

**An established verification is never vacuous**: there are a world and an input that meet all
premises, and a run on them that succeeds without a possible error and satisfies the statement. -/
theorem Established.result (h : Established D required nodes target assume post) :
    ∃ (E : RunWorld) (db : Database) (st : Nat → Step), E.Conforms D.contracts ∧ D.Fits db ∧ Required required db ∧
      assume E db ∧ (run E nodes target st db).ok = true ∧ (run E nodes target st db).errs = [] ∧
      post E db (run E nodes target st db).rows :=
  let ⟨E, db, st, h1, h2, h3, h4, h5⟩ := h.witness
  let g := h.goal E db h1 h2 h3 h4 st h5
  ⟨E, db, st, h1, h2, h3, h4, run_good st g.1, g.1, g.2⟩

/-- 題名: 成立した検証では、前提を満たすどの入力でも、実行は失敗せず、結果は要件を満たす -/
theorem Established.holds (h : Established D required nodes target assume post) {E : RunWorld} {db : Database}
    (hE : E.Conforms D.contracts) (hf : D.Fits db) (hr : Required required db) (ha : assume E db)
    (hs : ∀ st, ∀ k ∈ sizes nodes target, SizeFits E nodes target db st k) : Holds E nodes target db (post E db) :=
  h.goal.holds hE hf hr ha hs

/-- **A statement that is false of every table is never established.** -/
theorem Established.not_false : ¬ Established D required nodes target assume fun _ _ _ => False :=
  fun h => let ⟨_, _, _, _, _, _, _, _, _, hp⟩ := h.result; hp

/-- 題名: 検証が成立したなら、どの契約も、型の合うどの引数に対しても、許される結果を持つ

**A contract that permits no outcome establishes nothing**: the witness is a world that answers every
call as its contract permits. -/
theorem Established.answered (h : Established D required nodes target assume post) :
    ∀ c ∈ D.contracts, ∀ a, c.TypedArgs a → ∃ o, c.Permits a o :=
  let ⟨_, _, _, hE, _⟩ := h.witness
  fun c hc a ha => ⟨_, (hE target c hc).permits (.top target) a ha⟩

/-- A witness from an input, for a pipeline that measures no size. The world comes from the
contracts, so nothing has to be said about it, unless the author's premise speaks about it. -/
theorem Witness.of_input (hD : D.Sound) (hs : sizes nodes target = []) (db : Database) (hf : D.Fits db)
    (hr : Required required db) (ha : ∀ E : RunWorld, E.Conforms D.contracts → assume E db) :
    Witness D required nodes target assume :=
  let ⟨E, _, _, hE⟩ := hD.exists_world (fun _ => .sample) .plain
  ⟨E, db, fun _ => {}, hE, hf, hr, ha E hE, by simp [hs]⟩

/-- The witness of empty tables, if the author's premise allows them and `calm` is computed. -/
theorem Witness.of_empty (hD : D.Sound) (hc : nodes.calm (fun n => (D.tables n).isSome) target = true)
    (ha : ∀ E : RunWorld, E.Conforms D.contracts → assume E (emptyInputs D)) : Witness D required nodes target assume :=
  let ⟨E, _, hE, hf, hq, hs⟩ := premises_together ⟨.sample, .plain⟩ hD.distinct hD.realizable hD.separate hc
  ⟨E, emptyInputs D, fun _ => {}, hE, hf, hq required, ha E hE, hs _⟩

end

end Closure

end Flowtract.GoogleSql.Core
