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
  | .call _ _ _ q | .rowwise _ _ _ _ q | .table _ _ q => q.tables
  | .join _ _ _ _ l r | .union l r => l.tables ++ r.tables
  | .apply _ _ sub q => sub.tables ++ q.tables
  | .recur _ b st => b.tables ++ st.tables.filter fun n => decide (n ≠ workName)

/-- **The plan is one line of operations over one table**: no operation of it has two inputs, none computes a query anew for a row or a step, and none hands rows to
processing outside the model. So nothing in it reads the table a second time.

意味: 計画が、1 つのテーブルを読む所から上へ、入力が 1 つの処理だけを重ねたものであること。結合、UNION、配列の展開、副問い合わせ、再帰、外部の処理は含まない。 -/
def Rel.oneLine : Rel → Bool
  | .scan _ => true
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ _ q | .distinct q | .limit _ _ q => q.oneLine
  | .values _ _ | .join .. | .union .. | .unnest .. | .apply .. | .call .. | .rowwise .. | .table .. | .recur .. => false

/-- **An aggregate, a window function or a table function stands over a reading of the table `n`.** Asked of the recursive term of a query and its reference to itself: "A subquery with a recursive table reference can't invoke aggregate functions", the same
of window functions, and the reference "can't be used as an operand to a table-valued function" (query-syntax, recursive term rules). The numbering of the calls of `RAND` and the like (`PosFn.fresh`) is no window function of the SQL.

意味: テーブル `n` を読む計画の上に、集約関数か窓関数か表関数が立つこと。`RAND` などの呼び出しに番号を付けるための窓関数は、SQL の窓関数ではないので除く。 -/
def Rel.foldsOver (n : String) : Rel → Bool
  | .agg _ _ q | .table _ _ q => q.tables.contains n || q.foldsOver n
  | .window _ _ f _ q => (match f with | .pos (.fresh _) _ _ _ => false | _ => q.tables.contains n) || q.foldsOver n
  | .scan _ | .values _ _ => false
  | .filter _ q | .project _ q | .unnest _ _ q | .distinct q | .limit _ _ q | .call _ _ _ q | .rowwise _ _ _ _ q => q.foldsOver n
  | .join _ _ _ _ l r | .union l r | .apply _ _ l r => l.foldsOver n || r.foldsOver n
  | .recur _ b st => b.foldsOver n || (decide (n ≠ workName) && st.foldsOver n)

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
  induction q generalizing db db' with
  | scan n => exact fun ch s out h => by simp only [Rel.den, h n (List.mem_singleton.2 rfl)]
  | values ts rows => exact fun _ _ _ _ => rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro ch s out h
    simp only [Rel.den, ihl _ _ _ fun n hn => h n (List.mem_append_left _ hn), ihr _ _ _ fun n hn => h n (List.mem_append_right _ hn)]
  | apply k n sub q ihs ih =>
    intro ch s out h
    simp only [Rel.den, ihs _ _ _ fun n hn => h n (List.mem_append_left _ hn), ih _ _ _ fun n hn => h n (List.mem_append_right _ hn)]
  | recur d b st ihb ihs =>
    intro ch s out h
    simp only [Rel.den, ihb _ _ _ fun n hn => h n (List.mem_append_left _ hn)]
    refine congrArg _ (funext fun i => funext fun t => ihs _ _ _ fun n hn => ?_)
    by_cases he : n = workName
    · simp only [Database.set, he, ↓reduceIte]
    · simpa only [Database.set, he, ↓reduceIte] using h n (List.mem_append_right _ (List.mem_filter.2 ⟨hn, by simpa using he⟩))
  | _ => rename_i ih; exact fun ch s out h => by simp only [Rel.den, ih _ _ _ h]

theorem Rel.run_tables (w : World) {db db' : Database} (q : Rel) (h : ∀ n ∈ q.tables, db n = db' n) (ch : Choice) (node : String) :
    q.run w db ch node = q.run w db' ch node :=
  Rel.den_tables w _ _ _ _ (by rw [Rel.push_tables]; exact h)

theorem Delivery.pick_tables (d : Delivery) (db : Database) (q : Rel) : ∀ n ∈ (d.pick db q).tables, n ∈ d.readsBy Rel.tables q :=
  Delivery.picked (P := fun p => ∀ n ∈ p.tables, n ∈ d.readsBy Rel.tables q) (fun _ h => List.mem_append_left _ h) fun g hg n hn => by
    obtain ⟨f, _ | b⟩ := g
    · cases hn
    · exact List.mem_append_right _ (by simpa [Delivery.reads, hg] using .inr (List.mem_singleton.1 hn))

/-- **Whether a node computes its query is decided by the tables it reads.** -/
theorem Delivery.pick_congr {d : Delivery} {db db' : Database} (h : ∀ n ∈ d.reads, db n = db' n) (q : Rel) : d.pick db q = d.pick db' q := by
  unfold Delivery.reads at h
  unfold Delivery.pick
  split
  · rfl
  · rename_i g hg
    simp only [hg] at h
    rw [show g.open db = g.open db' by unfold Gate.open; rw [h _ List.mem_cons_self]]

theorem Delivery.answer_tables {d : Delivery} {db db' : Database} {q : Rel} (h : ∀ n ∈ d.readsBy Rel.tables q, db n = db' n) (w : World)
    (ch : Choice) (node : String) : (d.pick db q).answer d w db ch node = (d.pick db' q).answer d w db' ch node := by
  rw [← Delivery.pick_congr (fun n hn => h n (List.mem_append_right _ hn)) q]
  exact Rel.answer_congr (Rel.run_tables w _ (fun n hn => h n (d.pick_tables db q n hn)) ch node)

namespace Closure

/-- **Every node reads tables that are there**: tables with a name in `S`, or written by a node
before. A view is replaced by its query.

意味: どのノードも、`S` にある名前のテーブルか、前のノードが作るテーブルだけを読むこと。条件の付いたノードでは、条件が成り立つかどうかによらず、
書かれた問い合わせが読むテーブルと、条件のために読むテーブルの、すべてについて言う。 -/
def Reads : (String → Prop) → Views → Closure → Prop
  | _, _, [] => True
  | S, vs, (n, .view q _) :: rest => (∀ m ∈ (vs.plan q).tables, S m) ∧ Reads S ((n, vs.plan q) :: vs) rest
  | S, vs, (n, .result q d) :: rest => (∀ m ∈ d.readsBy Rel.tables (vs.plan q), S m) ∧ Reads (fun m => S m ∨ m = n) vs rest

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
  | (n, .result q cols) :: rest, S, vs, db, db', hr, hd, hi, h => by
    refine good_table.2 fun ch => ?_
    have he := Delivery.answer_tables (d := cols) (q := vs.plan q) (fun m hm => hd m (hr.1 m hm)) (E.at n) ch n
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
  | (_, .result ..) :: _, _, ha, _, _, _ => by simp [Node.isView] at ha
  | (n, .view q _) :: rest, vs, ha, hr, hv, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    refine views_tables rest ha.2 hr.2 (fun m p hp => ?_) h
    by_cases hm : m = n
    · simp only [hm, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hp
      exact hp ▸ hr.1
    · exact hv m p (by simpa [List.lookup_cons, beq_eq_false_iff_ne.2 hm] using hp)

/-- **A run depends on the tables the pipeline reads only**: the same rows, success and errors.

パイプラインが読むテーブルの内容が同じなら、同じ選択をした実行は、行も、成功したかどうかも、起こりうる
エラーも同じである。 -/
theorem runNodes_congr : ∀ (nodes : Closure) {S : String → Prop} {vs : Views} {st : Nat → Step} {db db' : Database},
    Reads S vs nodes → (∀ n, S n → db n = db' n) →
    (runNodes E vs nodes st db).ok = (runNodes E vs nodes st db').ok ∧
    (runNodes E vs nodes st db).errs = (runNodes E vs nodes st db').errs ∧
    ((runNodes E vs nodes st db).ok = true → ∀ n, S n ∨ (∃ x ∈ nodes, x.1 = n ∧ x.2.isView = false) →
      (runNodes E vs nodes st db).db n = (runNodes E vs nodes st db').db n)
  | [], _, _, _, _, _, _, hd => ⟨rfl, rfl, fun _ n hn => hd n (by simpa using hn)⟩
  | (n, .view q _) :: rest, _, _, _, _, _, hr, hd => by
    obtain ⟨h1, h2, h3⟩ := runNodes_congr rest hr.2 hd
    refine ⟨h1, h2, fun ok m hm => h3 ok m ?_⟩
    rcases hm with hm | ⟨x, hx, he, hv⟩
    · exact .inl hm
    · rcases List.mem_cons.1 hx with rfl | hx
      · cases hv
      · exact .inr ⟨x, hx, he, hv⟩
  | (n, .result q cols) :: rest, S, vs, st, db, db', hr, hd => by
    have he : (cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n = (cols.pick db' (vs.plan q)).answer cols (E.at n) db' (st 0).choice n :=
      Delivery.answer_tables (d := cols) (q := vs.plan q) (fun m hm => hd m (hr.1 m hm)) (E.at n) (st 0).choice n
    unfold runNodes
    simp only [he]
    split
    · rename_i hok
      obtain ⟨h1, h2, h3⟩ := runNodes_congr rest (st := fun i => st (i + 1))
        (db := db.set n ((st 0).stored.run ((cols.pick db' (vs.plan q)).answer cols (E.at n) db' (st 0).choice n).rows))
        (db' := db'.set n ((st 0).stored.run ((cols.pick db' (vs.plan q)).answer cols (E.at n) db' (st 0).choice n).rows)) hr.2 fun m hm => by
          by_cases hmn : m = n
          · simp [Database.set, hmn]
          · simpa [Database.set, hmn] using hd m (hm.resolve_right hmn)
      refine ⟨h1, by rw [h2], fun ok m hm => h3 ok m ?_⟩
      rcases hm with hm | ⟨x, hx, he, hv⟩
      · exact .inl (.inl hm)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl (.inr he.symm)
        · exact .inr ⟨x, hx, he, hv⟩
    · exact ⟨rfl, rfl, nofun⟩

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

/-- 意味: テーブル `W` を作らないどの処理も、`W` を読まないこと。ビューは、それを読む処理の中に展開する。例: `W` は、監査の記録のテーブルとその版。 -/
def Aside (W : String → Prop) : Views → Closure → Prop
  | _, [] => True
  | vs, (n, .view q _) :: rest => (W n ∨ ∀ m ∈ (vs.plan q).tables, ¬ W m) ∧ Aside W ((n, vs.plan q) :: vs) rest
  | vs, (n, .result q d) :: rest => (W n ∨ ∀ m ∈ (vs.plan q).tables ++ d.reads, ¬ W m) ∧ Aside W vs rest

theorem runNodes_aside {W : String → Prop} : ∀ (nodes : Closure) {vs : Views} {st : Nat → Step} {db db' : Database}, Aside W vs nodes →
    (∀ n, ¬ W n → db n = db' n) → (runNodes E vs nodes st db).ok = true → (runNodes E vs nodes st db').ok = true →
    ∀ n, ¬ W n → (runNodes E vs nodes st db).db n = (runNodes E vs nodes st db').db n
  | [], _, _, _, _, _, hd, _, _, n, hn => hd n hn
  | (_, .view _ _) :: rest, _, _, _, _, hr, hd, ok, ok', n, hn => runNodes_aside rest hr.2 hd ok ok' n hn
  | (k, .result q cols) :: rest, vs, st, db, db', hr, hd, ok, ok', n, hn => by
    unfold runNodes at ok ok' ⊢
    dsimp only at ok ok' ⊢
    split at ok
    case isFalse => cases ok
    rename_i h1
    split at ok'
    case isFalse => cases ok'
    rename_i h2
    simp only [h1, h2, ↓reduceIte]
    refine runNodes_aside rest hr.2 (fun m hm => ?_) ok ok' n hn
    by_cases hmk : m = k
    · subst hmk
      have he := Delivery.answer_tables (d := cols) (q := vs.plan q) (fun x hx => hd x ((hr.1.resolve_left hm) x hx)) (E.at m) (st 0).choice m
      simp [Database.set, he]
    · simpa [Database.set, hmk] using hd m hm

/-- 題名: テーブル `W` を作らないどの処理も `W` を読まなければ、パイプラインの渡す行は、実行の前に `W` に何があるかによらない

**What is written beside the pipeline has no influence on what the pipeline delivers.** Two runs with the same choices, on inputs that differ in `W` only,
leave the same rows in the target if both succeed.

述べていないこと: エラー。`W` を作る処理が `W` の前の内容を読むなら、`W` の内容によって、エラーが起こるかどうかは変わりうる。

変数:
* `W` — パイプラインの外に書くテーブルと、その版。例: `p.log.audit`
* `nodes` — 依存の順に並べた閉包
* `target` — 対象の名前。`W` ではない
* `st` — 実行の途中の選択
* `hd` — 2 つの入力で、`W` のほかのテーブルの内容が同じである
* `he`、`he'` — 2 つの実行に、起こりうるエラーが無い -/
theorem run_aside {W : String → Prop} {nodes : Closure} {st : Nat → Step} {db db' : Database} (hr : Aside W [] nodes) (ht : ¬ W target)
    (hv : nodes.all (·.2.isView) = false) (hd : ∀ n, ¬ W n → db n = db' n) (he : (run E nodes target st db).errs = [])
    (he' : (run E nodes target st db').errs = []) : (run E nodes target st db').rows = (run E nodes target st db).rows := by
  unfold run at he he' ⊢
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at he he' ⊢
  split
  · rename_i h1
    simp only [h1, ↓reduceIte] at he he'
    have key : ∀ {db : Database}, (match (runNodes E [] nodes st db).db target with
        | some t => (⟨t, (runNodes E [] nodes st db).ok, (runNodes E [] nodes st db).errs⟩ : Run)
        | none => ⟨[], false, noTable (runNodes E [] nodes st db).errs⟩).errs = [] → (runNodes E [] nodes st db).ok = true := by
      intro db h
      refine runNodes_good nodes [] st db ?_
      split at h
      · exact h
      · exact absurd h (noTable_ne _)
    rw [runNodes_aside nodes hr hd (key he) (key he') target ht]
    split <;> rfl
  · rfl

/-- 意味: 閉包の処理が読むテーブルの名前の並び。ビューは、それを読む処理の中に展開する。どの処理も読まないビューの読むものは、対象がそのビューであるときだけ
数える。条件の付いた文の読むものと、条件のために読むものは、条件が成り立つかどうかによらず数える。 -/
def reads (target : String) : Views → Closure → List String
  | vs, [] => ((vs.lookup target).map Rel.tables).getD []
  | vs, (n, .view q _) :: rest => reads target ((n, vs.plan q) :: vs) rest
  | vs, (_, .result q d) :: rest => d.readsBy Rel.tables (vs.plan q) ++ reads target vs rest

theorem runNodes_reads : ∀ (nodes : Closure) {vs : Views} {st : Nat → Step} {db db' : Database}, (∀ n ∈ reads target vs nodes, db n = db' n) →
    (runNodes E vs nodes st db).ok = (runNodes E vs nodes st db').ok ∧ (runNodes E vs nodes st db).errs = (runNodes E vs nodes st db').errs ∧
    ((runNodes E vs nodes st db).ok = true → ∀ n, db n = db' n ∨ (∃ x ∈ nodes, x.1 = n ∧ x.2.isView = false) →
      (runNodes E vs nodes st db).db n = (runNodes E vs nodes st db').db n)
  | [], _, _, _, _, _ => ⟨rfl, rfl, fun _ _ hn => hn.resolve_right fun ⟨_, h, _⟩ => nomatch h⟩
  | (n, .view q _) :: rest, _, _, _, _, hd => by
    obtain ⟨h1, h2, h3⟩ := runNodes_reads rest hd
    refine ⟨h1, h2, fun ok m hm => h3 ok m (hm.imp_right ?_)⟩
    rintro ⟨x, hx, he, hv⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hv
    · exact ⟨x, hx, he, hv⟩
  | (n, .result q cols) :: rest, vs, st, db, db', hd => by
    have he : (cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n = (cols.pick db' (vs.plan q)).answer cols (E.at n) db' (st 0).choice n :=
      Delivery.answer_tables (d := cols) (q := vs.plan q) (fun m hm => hd m (List.mem_append_left _ hm)) (E.at n) (st 0).choice n
    unfold runNodes
    simp only [he]
    split
    · have hs : ∀ (t : Table) m, db m = db' m ∨ m = n → db.set n t m = db'.set n t m := fun t m hm => by
        by_cases hmn : m = n
        · simp [Database.set, hmn]
        · simpa [Database.set, hmn] using hm.resolve_right hmn
      obtain ⟨h1, h2, h3⟩ := runNodes_reads rest (st := fun i => st (i + 1))
        (db := db.set n ((st 0).stored.run ((cols.pick db' (vs.plan q)).answer cols (E.at n) db' (st 0).choice n).rows))
        (db' := db'.set n ((st 0).stored.run ((cols.pick db' (vs.plan q)).answer cols (E.at n) db' (st 0).choice n).rows))
        fun m hm => hs _ m (.inl (hd m (List.mem_append_right _ hm)))
      refine ⟨h1, by rw [h2], fun ok m hm => h3 ok m ?_⟩
      rcases hm with hm | ⟨x, hx, he, hv⟩
      · exact .inl (hs _ m (.inl hm))
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl (hs _ m (.inr he.symm))
        · exact .inr ⟨x, hx, he, hv⟩
    · exact ⟨rfl, rfl, nofun⟩

theorem reads_views : ∀ (nodes : Closure) {vs : Views}, nodes.all (·.2.isView) = true →
    reads target vs nodes = (((views vs nodes).lookup target).map Rel.tables).getD []
  | [], _, _ => rfl
  | (_, .result ..) :: _, _, h => by simp [Node.isView] at h
  | (n, .view q _) :: rest, vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact reads_views rest h.2

/-- 題名: 閉包の処理が読むテーブルの内容が同じ 2 つの入力では、エラーの無い実行は、同じ選択をすれば同じである

**`reads` leaves out no table that matters**: a reading that it does not list has no influence on the run. By symmetry an error can
occur on one of the inputs exactly if it can on the other.

変数:
* `nodes` — 依存の順に並べた閉包
* `target` — 対象の名前
* `hd` — 2 つの入力で、閉包の処理が読むテーブルの内容が同じである
* `he` — 一方の入力での実行に、起こりうるエラーが無い -/
theorem run_reads {nodes : Closure} {st : Nat → Step} {db db' : Database} (hd : ∀ n ∈ reads target [] nodes, db n = db' n)
    (he : (run E nodes target st db).errs = []) : run E nodes target st db' = run E nodes target st db := by
  unfold run at he ⊢
  split
  · rename_i hv
    split
    · rename_i q hq
      rw [reads_views nodes hv, hq] at hd
      rw [Rel.answer_congr (cols := nodes.deliveryOf target) (Rel.run_tables (E.at target) q hd (st 0).choice target)]
    · rfl
  · rename_i hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at he
    split
    · rename_i ht
      simp only [ht, ↓reduceIte] at he
      obtain ⟨h1, h2, h3⟩ := runNodes_reads (E := E) nodes (st := st) hd
      have hs : (runNodes E [] nodes st db).errs = [] := by
        split at he
        · exact he
        · exact absurd he (noTable_ne _)
      obtain ⟨x, hx, hn⟩ := List.any_eq_true.1 ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hn
      simp only [← h3 (runNodes_good nodes [] st db hs) target (.inr ⟨x, hx, hn⟩), ← h1, ← h2]
    · rfl

/-- **The rows of the target, success and errors of a run depend on the tables read only**, where
the run succeeds; a failure stays a failure with the same errors.

**パイプラインが読むテーブルの内容が同じ 2 つの入力では、同じ選択をした実行のエラーは同じで、エラーが無ければ結果の行も
同じである。** -/
theorem run_congr {nodes : Closure} {S : String → Prop} {st : Nat → Step} {db db' : Database} (hr : Reads S [] nodes)
    (hd : ∀ n, S n → db n = db' n) (he : (run E nodes target st db).errs = []) :
    run E nodes target st db' = run E nodes target st db := by
  unfold run at he ⊢
  split
  · split
    · rename_i hv _ q hq
      rw [Rel.answer_congr (cols := nodes.deliveryOf target)
        (Rel.run_tables (E.at target) q (fun m hm => hd m (views_tables nodes hv hr nofun hq m hm)) (st 0).choice target)]
    · rfl
  · rename_i hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at he
    split
    · rename_i ht
      simp only [ht, ↓reduceIte] at he
      obtain ⟨h1, h2, h3⟩ := runNodes_congr (E := E) nodes (st := st) hr hd
      have hs : (runNodes E [] nodes st db).errs = [] := by
        split at he
        · exact he
        · exact absurd he (noTable_ne _)
      have hm : S target ∨ ∃ x ∈ nodes, x.1 = target ∧ x.2.isView = false := by
        obtain ⟨x, hx, hn⟩ := List.any_eq_true.1 ht
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hn
        exact .inr ⟨x, hx, hn⟩
      simp only [← h3 (runNodes_good nodes [] st db hs) target hm, ← h1, ← h2]
    · rfl

/-- The sizes such runs measure are the same as well, whether they succeed or not. -/
theorem sizeFits_congr {nodes : Closure} {S : String → Prop} {st : Nat → Step} {db db' : Database} {k : SizeKind}
    (hr : Reads S [] nodes) (hd : ∀ n, S n → db n = db' n) (h : SizeFits E nodes target db' st k) :
    SizeFits E nodes target db st k := by
  unfold SizeFits run at *
  split
  · rename_i hv
    simp only [hv, ↓reduceIte] at h
    split
    · rename_i q hq
      simp only [hq] at h
      rwa [Rel.answer_congr (cols := nodes.deliveryOf target)
        (Rel.run_tables (E.at target) q (fun m hm => hd m (views_tables nodes hv hr nofun hq m hm)) (st 0).choice target)]
    · simp [noRun]
  · rename_i hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
    split
    · rename_i ht
      simp only [ht, ↓reduceIte] at h
      have h2 := (runNodes_congr (E := E) nodes (st := st) hr hd).2.1
      have h' : Err.size k ∉ (runNodes E [] nodes st db').errs := by
        split at h
        · exact h
        · exact fun hk => h (size_mem_noTable.2 hk)
      rw [← h2] at h'
      dsimp only
      split
      · exact h'
      · exact fun hk => h' (size_mem_noTable.1 hk)
    · simp [noRun]

end Closure

end Flowtract.GoogleSql.Core
