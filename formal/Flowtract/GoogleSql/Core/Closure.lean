import Flowtract.GoogleSql.Core.Premise

/-!
# Flowtract.GoogleSql.Core.Closure — the run of a pipeline, and what a goal says

A pipeline is a list of nodes in the order of their dependencies.

* A **table** holds the result of its query, evaluated when the node is run, until the table
  is written again. Its rows are stored in some order (`Step.stored`).
* A **logical view** holds its query. A query that reads the view is run as one statement with
  the query of the view in the place of the view (`Rel.inline`), as the engine does. So an
  expression of the reader may be evaluated on a row the view drops, exactly as inside one
  statement; and two references to one view are two evaluations.

`Closure.run` computes a run for given choices of the engine, so that the kernel can check a
counterexample. `Closure.Holds` is what an established verification says, `Closure.Goal` the
goal: for every world that conforms to the declared contracts and every content of the input
tables that satisfies the stated premises.

A target that is a view is evaluated when it is referred to, on the inputs of that moment. It
is defined for a closure of views only: with a table upstream there would be two input states,
the one of the run and the one of the reference. Such a target, and one that no node defines,
has only failing runs here, so nothing can be established about it.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 閉包のノード。テーブルか論理ビュー。 -/
inductive Node where
  | table (q : Rel)
  | view (q : Rel)

def Node.isView : Node → Bool
  | .view _ => true
  | .table _ => false

abbrev Closure := List (String × Node)

/-- **What a run of a pipeline does not determine by itself**: the day on which each node is
run — nodes may be run before and after midnight — and the outcome of every external call.

意味: パイプラインの実行の環境と、すべての外部呼び出しの結果。日付はノードごとに異なりうる。同じ日だと言えるのは、
作成者がそれを前提として書いたときだけである。 -/
structure RunWorld where
  day : String → Env
  ext : Site → Callee → Args → Except Err Table

def RunWorld.at (E : RunWorld) (node : String) : World := ⟨E.day node, E.ext⟩

/-- 意味: すべてのノードで、外部呼び出しが、宣言された契約に従うこと。 -/
def RunWorld.Conforms (E : RunWorld) (cs : List Contract) : Prop := ∀ n, (E.at n).Conforms cs

/-- The query with the queries `v` in the place of the views it reads. -/
def Rel.inline (v : String → Option Rel) : Rel → Rel
  | .scan n => (v n).getD (.scan n)
  | .values ts rows => .values ts rows
  | .filter p q => .filter p (q.inline v)
  | .project es q => .project es (q.inline v)
  | .join k wl wr on l r => .join k wl wr on (l.inline v) (r.inline v)
  | .agg keys aggs q => .agg keys aggs (q.inline v)
  | .window part order f args q => .window part order f args (q.inline v)
  | .unnest e outer q => .unnest e outer (q.inline v)
  | .union l r => .union (l.inline v) (r.inline v)
  | .distinct q => .distinct (q.inline v)
  | .limit order n q => .limit order n (q.inline v)
  | .apply k n sub q => .apply k n (sub.inline v) (q.inline v)
  | .call f consts args q => .call f consts args (q.inline v)
  | .rowwise f consts n q => .rowwise f consts n (q.inline v)
  | .table f consts q => .table f consts (q.inline v)

/-- The views defined so far, the latest first; each with the views it reads in place. -/
abbrev Views := List (String × Rel)

def Views.plan (vs : Views) (q : Rel) : Rel := q.inline fun n => vs.lookup n

/-- 意味: 1 つのノードの実行でエンジンが選ぶこと。問い合わせの中の選択と、保存される行の順序。 -/
structure Step where
  choice : Choice := .plain
  stored : Shuffle Row := default

/-- 意味: 1 回の実行の結果。`rows` は、対象のテーブルの行。 -/
structure Run where
  rows : Table
  ok : Bool
  errs : List Err

namespace Closure

/-- 意味: ノードを順に実行した後の状態。 -/
structure State where
  db : Database
  ok : Bool
  errs : List Err

/-- **Running the nodes in order.** `st i` are the choices at the `i`-th node.

意味: ノードを順に実行する。ビューのノードでは何も評価しない。テーブルのノードが失敗したら、そこで終わる。 -/
def runNodes (E : RunWorld) : Views → Closure → (Nat → Step) → Database → State
  | _, [], _, db => ⟨db, true, []⟩
  | vs, (n, .view q) :: rest, st, db => runNodes E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .table q) :: rest, st, db =>
    let d := (vs.plan q).run (E.at n) db (st 0).choice n
    if d.ok then
      let r := runNodes E vs rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows))
      ⟨r.db, r.ok, d.errs ++ r.errs⟩
    else ⟨db, false, d.errs⟩

/-- 意味: 閉包のビューの定義の一覧。 -/
def views : Views → Closure → Views
  | vs, [] => vs
  | vs, (n, .view q) :: rest => views ((n, vs.plan q) :: vs) rest
  | vs, (_, .table _) :: rest => views vs rest

def hasTable (nodes : Closure) (target : String) : Bool := nodes.any fun x => decide (x.1 = target) && !x.2.isView

/-- A target without a meaning: it never succeeds. -/
def noRun : Run := ⟨[], false, [.unknownTable]⟩

/-- **A run of the pipeline, seen at the target.**

意味: パイプラインの 1 回の実行での、対象のテーブルの行と、起こりうるエラー。対象がビューなら（閉包がビューだけの
ときに限り）、参照した時点の入力でビューを評価した結果。 -/
def run (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) : Run :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q =>
      let d := q.run (E.at target) db (st 0).choice target
      ⟨(st 0).stored.run d.rows, d.ok, d.errs⟩
    | none => noRun
  else if hasTable nodes target then
    let s := runNodes E [] nodes st db
    match s.db target with
    | some t => ⟨t, s.ok, s.errs⟩
    | none => ⟨[], false, .unknownTable :: s.errs⟩
  else noRun

/-- 意味: 許される結果。 -/
def Sem (E : RunWorld) (nodes : Closure) (target : String) (db : Database) : Outcome → Prop
  | .success t => ∃ st, (run E nodes target st db).ok = true ∧ (run E nodes target st db).rows = t
  | .failure => ∃ st, (run E nodes target st db).errs ≠ []

/-- **What an established verification says** about one world and one content of the inputs: a
run succeeds, no run fails, every permitted content of the target satisfies the statement.

意味: 成功する実行があり、失敗する実行は無く、対象のテーブルに許されるどの内容も `post` を満たすこと。 -/
structure Holds (E : RunWorld) (nodes : Closure) (target : String) (db : Database) (post : Table → Prop) : Prop where
  succeeds : ∃ t, Sem E nodes target db (.success t)
  noFailure : ¬ Sem E nodes target db .failure
  post : ∀ t, Sem E nodes target db (.success t) → post t

section
variable {E : RunWorld} {nodes rest : Closure} {target n : String} {db : Database} {post : Table → Prop} {vs : Views}
  {q : Rel}

theorem runNodes_good : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    (runNodes E vs nodes st db).errs = [] → (runNodes E vs nodes st db).ok = true
  | [], _, _, _, _ => rfl
  | (_, .view _) :: rest, _, _, _, h => runNodes_good rest _ _ _ h
  | (n, .table q) :: rest, vs, st, db, h => by
    unfold runNodes at h ⊢
    simp only at h ⊢
    split at h
    · rename_i hok
      rw [ite_eq_left hok]
      exact runNodes_good rest _ _ _ (List.append_eq_nil_iff.1 h).2
    · rename_i hok
      exact absurd (((vs.plan q).push []).den_good (E.at n) db _ _ [] h) hok

theorem run_good (st : Nat → Step) (h : (run E nodes target st db).errs = []) : (run E nodes target st db).ok = true := by
  unfold run at h ⊢
  split
  · rename_i h1
    simp only [h1, ↓reduceIte] at h
    split
    · rename_i q hq
      simp only [hq] at h
      exact (q.push []).den_good (E.at target) db _ _ [] h
    · rename_i hq; simp [hq, noRun] at h
  · rename_i h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    split
    · rename_i h2
      simp only [h2, ↓reduceIte] at h
      dsimp only
      split
      · rename_i t ht
        simp only [ht] at h
        exact runNodes_good _ _ _ _ h
      · rename_i ht; simp [ht] at h
    · rename_i h2; simp [h2, noRun] at h

/-- **How a requirement is proved, without a loss**: for all choices of the engine no error is
possible, and the content of the target satisfies the statement.

**検証の成立は、エンジンのどの選択に対しても、起こりうるエラーが無く、対象の行が要求を満たすことと同じである。** -/
theorem holds_iff : Holds E nodes target db post ↔
    ∀ st, (run E nodes target st db).errs = [] ∧ post (run E nodes target st db).rows := by
  constructor
  · intro h st
    have he : (run E nodes target st db).errs = [] := Classical.byContradiction fun he => h.noFailure ⟨st, he⟩
    exact ⟨he, h.post _ ⟨st, run_good st he, rfl⟩⟩
  · intro h
    refine ⟨⟨_, fun _ => {}, run_good _ (h _).1, rfl⟩, ?_, ?_⟩
    · rintro ⟨st, hc⟩; exact hc (h st).1
    · rintro t ⟨st, -, rfl⟩; exact (h st).2

/-- A counterexample to a statement: the choices of one run. -/
theorem refuted (st : Nat → Step) (hok : (run E nodes target st db).ok = true)
    (hn : ¬ post (run E nodes target st db).rows) : ¬ Holds E nodes target db post :=
  fun h => hn (h.post _ ⟨st, hok, rfl⟩)

/-- A counterexample to normal execution: a run with a possible error. -/
theorem fails (st : Nat → Step) (he : (run E nodes target st db).errs ≠ []) : ¬ Holds E nodes target db post :=
  fun h => h.noFailure ⟨st, he⟩

/-! ## Node by node -/

/-- After running the nodes no error was possible, and the state satisfies `inv`. -/
def Good (E : RunWorld) (vs : Views) (nodes : Closure) (db : Database) (inv : Database → Prop) : Prop :=
  ∀ st, (runNodes E vs nodes st db).errs = [] ∧ inv (runNodes E vs nodes st db).db

open Classical in
/-- Every order of a list is the order of some shuffle. -/
theorem exists_shuffle {α : Type} {l t : List α} (h : l.Perm t) : ∃ sh : Shuffle α, sh.run l = t :=
  ⟨⟨fun x => if x = l then t else x, fun x => by split <;> simp_all [List.Perm.symm]⟩, ite_eq_left rfl⟩

theorem good_nil {inv : Database → Prop} : Good E vs [] db inv ↔ inv db :=
  ⟨fun h => (h fun _ => {}).2, fun h _ => ⟨rfl, h⟩⟩

theorem good_view {inv : Database → Prop} :
    Good E vs ((n, .view q) :: rest) db inv ↔ Good E ((n, vs.plan q) :: vs) rest db inv :=
  ⟨fun h st => h fun i => st (i - 1), fun h st => h fun i => st (i + 1)⟩

/-- **One table at a time.** The rows of the node, in any order, are the table the rest of the
nodes reads.

意味: テーブルのノードを 1 つ進める。そのノードにエラーが起こりえず、保存されるどの行の順序に対しても、残りの
ノードがよいこと。 -/
theorem good_table {inv : Database → Prop} : Good E vs ((n, .table q) :: rest) db inv ↔
    ∀ ch, ((vs.plan q).run (E.at n) db ch n).errs = [] ∧
      ∀ t, ((vs.plan q).run (E.at n) db ch n).rows.Perm t → Good E vs rest (db.set n t) inv := by
  constructor
  · intro h ch
    have key : ∀ st : Nat → Step, (st 0).choice = ch → ((vs.plan q).run (E.at n) db ch n).errs = [] := by
      intro st hs
      have := (h st).1
      unfold runNodes at this
      rw [hs] at this
      simp only at this
      split at this
      · exact (List.append_eq_nil_iff.1 this).1
      · exact this
    have he := key (fun _ => { choice := ch }) rfl
    have hok : ((vs.plan q).run (E.at n) db ch n).ok = true := ((vs.plan q).push []).den_good (E.at n) db _ _ [] he
    refine ⟨he, fun t ht st => ?_⟩
    obtain ⟨sh, hsh⟩ := exists_shuffle ht
    have := h fun i => match i with
      | 0 => ⟨ch, sh⟩
      | i + 1 => st i
    unfold runNodes at this
    simp only [hok, ↓reduceIte, hsh, List.append_eq_nil_iff] at this
    exact ⟨this.1.2, this.2⟩
  · intro h st
    obtain ⟨he, hr⟩ := h (st 0).choice
    have hok : ((vs.plan q).run (E.at n) db (st 0).choice n).ok = true :=
      ((vs.plan q).push []).den_good (E.at n) db _ _ [] he
    have := hr _ ((st 0).stored.perm _).symm fun i => st (i + 1)
    unfold runNodes
    simp only [hok, ↓reduceIte, he, List.nil_append]
    exact this

/-- The target is a table. -/
theorem holds_table (hv : nodes.all (·.2.isView) = false) (ht : hasTable nodes target = true) :
    Holds E nodes target db post ↔ Good E [] nodes db fun db' => ∃ t, db' target = some t ∧ post t := by
  rw [holds_iff]
  refine forall_congr' fun st => ?_
  unfold run
  simp only [hv, Bool.false_eq_true, ↓reduceIte, ht]
  cases (runNodes E [] nodes st db).db target with
  | none => simp
  | some t => simp

/-- The target is a view over views. -/
theorem holds_view {plan : Rel} (hv : nodes.all (·.2.isView) = true) (ht : (views [] nodes).lookup target = some plan) :
    Holds E nodes target db post ↔ ∀ ch, (plan.run (E.at target) db ch target).errs = [] ∧
      ∀ t, (plan.run (E.at target) db ch target).rows.Perm t → post t := by
  rw [holds_iff]
  unfold run
  simp only [hv, ↓reduceIte, ht]
  constructor
  · intro h ch
    refine ⟨(h fun _ => { choice := ch }).1, fun t hp => ?_⟩
    obtain ⟨sh, hsh⟩ := exists_shuffle hp
    have := (h fun _ => ⟨ch, sh⟩).2
    simp only [hsh] at this; exact this
  · exact fun h st => ⟨(h _).1, (h _).2 _ ((st 0).stored.perm _).symm⟩

/-- A pipeline of one table. -/
theorem holds_single : Holds E [(n, .table q)] n db post ↔ ∀ ch, ((Views.plan [] q).run (E.at n) db ch n).errs = [] ∧
    ∀ t, ((Views.plan [] q).run (E.at n) db ch n).rows.Perm t → post t := by
  rw [holds_table (by simp [Node.isView]) (by simp [hasTable, Node.isView]), good_table]
  refine forall_congr' fun ch => and_congr_right fun _ => forall_congr' fun t => imp_congr_right fun _ => ?_
  rw [good_nil]; simp [Database.set]

/-! ## The premises about the environment -/

/-- **The generated premises**: the kinds of sizes that the pipeline measures.

意味: 閉包について Flowtract が生成する、環境についての前提の種類。その種類の大きさを測る処理があるときだけ入る。 -/
def sizes (nodes : Closure) (target : String) : List SizeKind :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q => (q.push []).sizes.eraseDups
    | none => []
  else (go [] nodes).eraseDups
where go : Views → Closure → List SizeKind
  | _, [] => []
  | vs, (n, .view q) :: rest => go ((n, vs.plan q) :: vs) rest
  | vs, (_, .table q) :: rest => ((vs.plan q).push []).sizes ++ go vs rest

/-- **The premise of one kind, about one run**: no size of this kind exceeds INT64 in it.

意味: 環境についての前提。その実行の中で、その種類の大きさ（行数、行番号、長さ）が INT64 に収まること。 -/
def SizeFits (E : RunWorld) (nodes : Closure) (target : String) (db : Database) (st : Nat → Step) (k : SizeKind) : Prop :=
  Err.size k ∉ (run E nodes target st db).errs

instance {st : Nat → Step} {k : SizeKind} : Decidable (SizeFits E nodes target db st k) :=
  inferInstanceAs (Decidable (Err.size k ∉ (run E nodes target st db).errs))

theorem runNodes_sized : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    Sized (sizes.go vs nodes) (runNodes E vs nodes st db).errs
  | [], _, _, _ => .nil
  | (_, .view _) :: rest, _, _, _ => runNodes_sized rest _ _ _
  | (n, .table q) :: rest, vs, st, db => by
    have h1 := (((vs.plan q).push []).size_errs (E.at n) db (st 0).choice ⟨n, []⟩ []).mono fun k hk =>
      List.mem_append_left (sizes.go vs rest) hk
    unfold runNodes sizes.go
    simp only
    split
    · exact h1.append ((runNodes_sized rest _ _ _).mono fun k hk => List.mem_append_right _ hk)
    · exact h1

theorem run_sized (st : Nat → Step) : Sized (sizes nodes target) (run E nodes target st db).errs := by
  unfold run sizes
  split
  · split
    · rename_i q _
      exact ((q.push []).size_errs (E.at target) db _ _ []).mono fun k hk => by simpa using hk
    · exact .single nofun
  · split
    · simp only
      split
      · exact (runNodes_sized nodes [] st db).mono fun k hk => by simpa using hk
      · intro k hk
        rcases List.mem_cons.1 hk with hk | hk
        · cases hk
        · simpa using runNodes_sized nodes [] st db k hk
    · exact .single nofun

/-- **The generated premises are what is needed, and no more**: with the premises of the kinds
in `sizes` no size at all is exceeded; a premise of another kind would say nothing.

**生成する前提は、必要なものだけである。** 挙げた種類の前提があれば、大きさのエラーはまったく起こらない。挙げて
いない種類の前提は、いつも成り立つので、要らない。 -/
theorem sizes_enough {st : Nat → Step} : (∀ k ∈ sizes nodes target, SizeFits E nodes target db st k) ↔
    NoSize (run E nodes target st db).errs :=
  ⟨fun h k hk => h k (run_sized st k hk) hk, fun h k _ hk => h k hk⟩

theorem sizeFits_of_not_mem {st : Nat → Step} {k : SizeKind} (h : k ∉ sizes nodes target) : SizeFits E nodes target db st k :=
  fun hk => h (run_sized st k hk)

end

/-! ## Goals -/

/-- The columns of an input table that are declared REQUIRED have no NULL. -/
def Required (required : String → List Nat) (db : Database) : Prop :=
  ∀ n t, db n = some t → ∀ i ∈ required n, ∀ r ∈ t, r[i]? ≠ some none

/-- **The goal of a requirement**: in every world that conforms to the declared contracts, for
every content of the input tables with the declared schemas, under the stated premises, every
run — whatever the engine chooses — in which the generated premises about the environment hold
has no possible error, and its target satisfies the statement (`Goal.holds`).

The premises about the environment speak about the run in question and not about all runs: they
exclude no more than that run, and a counterexample is one run that a computation checks.

意味: 1 つの要求の証明の対象。前提は 4 つの出どころに分かれる。契約（`Conforms`）、入力のスキーマ（`Fits` と
`Required`）、作成者（`assume`）、環境（`SizeFits`）。

変数: `D` は宣言されたスキーマと契約、`required` は REQUIRED の列、`assume` は作成者が書いた前提、`post` は要求、
`st` は 1 回の実行でのエンジンの選択。 -/
def Goal (D : Decls) (required : String → List Nat) (nodes : Closure) (target : String)
    (assume : RunWorld → Database → Prop) (post : RunWorld → Database → Table → Prop) : Prop :=
  ∀ (E : RunWorld) (db : Database), E.Conforms D.contracts → D.Fits db → Required required db → assume E db →
    ∀ st, (∀ k ∈ sizes nodes target, SizeFits E nodes target db st k) →
      (run E nodes target st db).errs = [] ∧ post E db (run E nodes target st db).rows

section
variable {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
  {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}

/-- **What a proved goal says about the permitted outcomes**: a successful run exists, no
failure is permitted, and every permitted result satisfies the statement.

**証明された要求について言えること。成功する実行があり、失敗する実行は許されず、許されるどの結果も要求を満たす。** -/
theorem Goal.holds (h : Goal D required nodes target assume post) {E : RunWorld} {db : Database} (hE : E.Conforms D.contracts)
    (hf : D.Fits db) (hr : Required required db) (ha : assume E db)
    (hs : ∀ st, ∀ k ∈ sizes nodes target, SizeFits E nodes target db st k) : Holds E nodes target db (post E db) :=
  holds_iff.2 fun st => h E db hE hf hr ha st (hs st)

/-- **A counterexample refutes a goal**: one world that conforms, one content of the tables that
meets the premises, one run in which the sizes fit and an error is possible or the statement
fails. All but the first is a finite computation.

**反例は 1 回の実行である。前提を満たす入力と、契約に従う世界と、エンジンの選択を挙げ、エラーが起こりうるか、要求が
成り立たないことを、計算で確かめる。** -/
theorem Goal.refuted (E : RunWorld) (db : Database) (st : Nat → Step) (hE : E.Conforms D.contracts)
    (hf : D.Fits db) (hr : Required required db) (ha : assume E db) (hs : ∀ k ∈ sizes nodes target, SizeFits E nodes target db st k)
    (bad : (run E nodes target st db).errs ≠ [] ∨ ¬ post E db (run E nodes target st db).rows) :
    ¬ Goal D required nodes target assume post := fun h =>
  let g := h E db hE hf hr ha st hs
  bad.elim (fun b => b g.1) fun b => b g.2

end

/-- **A weaker contract only makes a goal harder.** Proved under contracts that promise less, a
requirement holds under contracts that promise more.

**弱い契約のもとで証明できた要求は、強い契約のもとでも成り立つ。** -/
theorem Goal.strengthen {D D' : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (h : Goal D' required nodes target assume post) (ht : D'.tables = D.tables)
    (hw : ∀ c' ∈ D'.contracts, ∃ c ∈ D.contracts, c'.Weaker c) : Goal D required nodes target assume post :=
  fun E db hE hf => h E db (fun n => (hE n).weaken hw) (by unfold Decls.Fits at *; rw [ht]; exact hf)

end Closure

end Flowtract.GoogleSql.Core
