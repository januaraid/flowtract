import Flowtract.Whole.OneTable
import Flowtract.GoogleSql.Tree.Script.ReferenceMoved
import Flowtract.GoogleSql.Tree.Script.ReferenceTables

/-!
# Flowtract.Whole.SentJob — what two things the tool puts around its statements do to the tables

`Whole/SentDataform.lean` says what the tool sends. Two parts of it have no counterpart in what Flowtract writes; here is what they do in the meaning of a run (`Whole.Run`), which knows nothing of Flowtract.

* **A missing dataset** (`Cli.Job.dataset`): the whole script stands in a block behind `CREATE SCHEMA IF NOT EXISTS`. `wrapped_ends`: such a job does what the script does alone, or it fails at the first statement, and then no statement of the script has
  stood. `wrapped_can`: whatever the script can do alone, the wrapped job can do.
* **An object of another kind** (`Cli.dropping`): the tool drops a view before it makes a table of that name, and the other way round. `dropped_made`: behind the two statements the table holds the rows of the query, and every other name holds what it held.
  `drop_unread`: a query that does not read the table, also not through a view, has the same results with the drop and without it.

**Trusted, and not said here**: that BigQuery takes the text `create schema if not exists ...; begin ... end;` to mean `enclosed`, and that the statement which makes the dataset changes no row and no column of a table (`Code.passed`).
**Not covered**: the drop of a table before a view is made; `dropped_made` is about the creation of a table.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Value Err Table)
open GoogleSql.Tree (Stmt Meaning Tables State store Command Asks Put)
open GoogleSql.Tree.Reference

/-! ## A missing dataset -/

/-- 意味: データセット `d` を、無ければ作る文（種類の名前は `what`）の後に、スクリプト `c` をブロックの中で行うもの。 -/
def enclosed (what d : String) (c : Code) : Code := .seq (.passed what d) (.block c)

/-- 意味: スクリプトの中の文が、`enclosed` の中で持つ場所。 -/
def Mark.enclosed (x : Mark) : Mark := { x with place := [1, 0] ++ x.place }

section
variable {s : Site} {k : String} {clock : Nat → Nat} {finds : Nat → Store} {f w : Store} {j a : Nat} {m : Memory} {c : Code} {what d : String} {r : Option (Store × Nat)} {S : Marks}

theorem enclosed_walk {W : World} {n : Nat} {o : Outcome} {l : Trail} : (enclosed what d c).Walk W n [] m o l ↔
    ((m.saved.isSome = true ∨ W.refuses m (.passed what d)) ∧ o = .failed m ∧ l = []) ∨ ∃ x l0, c.Walk W n [] m x l0 ∧ o = x.map (Memory.within m.vars.length) ∧ l = Trail.under [1, 0] l0 := by
  have key : (enclosed what d c).Walk W n [] m o l ↔
      andThenBy (idle (Code.Step W (fun _ _ _ => False) (.passed what d) m)) (fun t => afterBy (Memory.within t.vars.length) (c.Walk W n [1, 0] t)) o l := by
    cases n <;> exact Iff.rfl
  rw [key]
  constructor
  · rintro (⟨t, l1, l2, ⟨h1, rfl⟩, ⟨x, h2, rfl⟩, rfl⟩ | ⟨⟨h1, rfl⟩, h2⟩)
    · rcases h1 with ⟨-, e⟩ | e
      · cases e
      · cases e
        obtain ⟨l0, h3, rfl⟩ := (walk_moved (ρ := [1, 0]) (π := [])).1 h2
        exact .inr ⟨x, l0, h3, rfl, rfl⟩
    · rcases h1 with ⟨h1, rfl⟩ | rfl
      · exact .inl ⟨h1, rfl, rfl⟩
      · exact h2.elim
  · rintro (⟨h1, rfl, rfl⟩ | ⟨x, l0, h1, rfl, rfl⟩)
    · exact .inr ⟨⟨.inl ⟨h1, rfl⟩, rfl⟩, trivial⟩
    · exact .inl ⟨m, [], _, ⟨.inr rfl, rfl⟩, ⟨x, (walk_moved (ρ := [1, 0]) (π := [])).2 ⟨l0, h1, rfl⟩, rfl⟩, rfl⟩

theorem marks_enclosed {l0 : Trail} {x : Mark} {i : Nat} : marks j a (Trail.under [1, 0] l0) x.enclosed i ↔ marks j a l0 x i := by
  simp only [marks, Mark.enclosed, Trail.under, List.mem_map, Prod.mk.injEq, List.append_cancel_left_eq]
  constructor
  · rintro ⟨h1, h2, ⟨p, u⟩, h3, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, _, h3, rfl, rfl⟩

theorem enclosed_writes {W : World} {known : String → Code → Prop} {n : String} : Writes W known (enclosed what d c) n ↔ Writes W known c n := by
  constructor
  · intro h
    cases h with
    | seq₁ h => cases h
    | seq₂ h => cases h with | block h => exact h
  · exact fun h => .seq₂ (.block h)

/-- Which variables there are does not matter to the time that passes behind a script. -/
theorem ages_beside {W : World} {m m' n : Memory} (h : W.Ages m m') (h1 : n.tables = m.tables) (h2 : n.now = m.now) (h3 : n.saved = m.saved) : ∃ n', W.Ages n n' ∧ n'.tables = m'.tables ∧ n'.now = m'.now := by
  obtain ⟨u, T, a, b, c, rfl⟩ := h
  exact ⟨{ n with tables := T, now := u }, ⟨u, T, by rw [h2]; exact a, by rw [h1]; exact b, by rw [h1, h3]; exact c, rfl⟩, rfl, rfl⟩

/-- What a job leaves, without the marks. The two ends `x` and `y` differ in their variables only. -/
theorem left_beside {W : World} {x y x' : Memory} (h : W.Ages x.settled x') (h1 : y.tables = x.tables) (h2 : y.now = x.now) (h3 : y.saved = x.saved) (h4 : y.funs = x.funs) (h5 : y.procs = x.procs) :
    ∃ y', W.Ages y.settled y' ∧ ((written y'.tables).over ((routines f y).over w), y'.now) = ((written x'.tables).over ((routines f x).over w), x'.now) := by
  have st : ∀ z : Memory, z.settled.tables = z.saved.elim z.tables (·.tables) ∧ z.settled.now = z.now ∧ z.settled.saved = none := fun z => by unfold Memory.settled; cases h : z.saved <;> simp [h]
  obtain ⟨y', a, b, c⟩ := ages_beside (n := y.settled) h (by rw [(st y).1, (st x).1, h1, h3]) (by rw [(st y).2.1, (st x).2.1, h2]) (by rw [(st y).2.2, (st x).2.2])
  refine ⟨y', a, ?_⟩
  have e : routines f y = routines f x := by funext k; cases k <;> simp only [routines, h4, h5]
  rw [b, c, e]

theorem map_on {x : Outcome} {g : Memory → Memory} {t : Memory} (h : x.map g = .on t) : ∃ u, x = .on u ∧ t = g u := by cases x <;> cases h; exact ⟨_, rfl, rfl⟩
theorem map_returned {x : Outcome} {g : Memory → Memory} {t : Memory} (h : x.map g = .returned t) : ∃ u, x = .returned u ∧ t = g u := by cases x <;> cases h; exact ⟨_, rfl, rfl⟩
theorem map_going {x : Outcome} {g : Memory → Memory} : x.map g = .going ↔ x = .going := by cases x <;> simp [Outcome.map]

/-- 題名: データセットが無いときに送るジョブは、中のスクリプトだけを送ったときと同じことをするか、データセットを作る文で失敗する

**The wrapped job does what the script does alone.** If it ends normally, the script can end normally with the same tables at the same time; if it fails, the script can fail there too, or the statement that makes the dataset was refused, and then no statement of
the script has stood.

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock` — 文の番号ごとの時刻
* `finds` — 文の番号ごとの、見つけるもの
* `f` — ジョブが始めに見つけたもの
* `j` — ジョブの番号
* `a` — ジョブの中の番号
* `w` — それまでに書いたもの
* `m` — 始まりの状態
* `c` — 中のスクリプト
* `what` — データセットを作る文の種類の名前
* `d` — データセット
* `r` — 結果
* `S` — いつどの文が行われたか -/
theorem wrapped_ends (h : Job s k clock finds f j a w m [.code (enclosed what d c)] r S) :
    (r = none ∧ (m.saved.isSome = true ∨ (s.around k clock finds w).refuses m (.passed what d)) ∧ ∀ x i, ¬ S x i) ∨
      ∃ S0, Job s k clock finds f j a w m [.code c] r S0 ∧ ∀ (x : Mark) i, S0 x i ↔ S x.enclosed i := by
  have both : ∀ {A A' : Marks}, (∀ (x : Mark) i, A' x i ↔ A x.enclosed i) → ∀ (x : Mark) i, (A'.and .none) x i ↔ (A.and .none) x.enclosed i := fun h x i => by simp [Marks.and, Marks.none, h]
  cases h with
  | next g hr =>
    rcases enclosed_walk.1 g with ⟨-, e, -⟩ | ⟨x, l0, g0, e, rfl⟩
    · cases e
    · obtain ⟨u, rfl, rfl⟩ := map_on e.symm
      cases hr with
      | done ha =>
        obtain ⟨y', a1, a2⟩ := left_beside (f := f) (w := w) (y := u) ha rfl rfl rfl rfl rfl
        have z := Job.next (f := f) (j := j) (a := a) g0 (.done a1)
        rw [a2] at z
        exact .inr ⟨_, z, both fun _ _ => marks_enclosed.symm⟩
  | returned g ha =>
    rcases enclosed_walk.1 g with ⟨-, e, -⟩ | ⟨x, l0, g0, e, rfl⟩
    · cases e
    · obtain ⟨u, rfl, rfl⟩ := map_returned e.symm
      obtain ⟨y', a1, a2⟩ := left_beside (f := f) (w := w) (y := u) ha rfl rfl rfl rfl rfl
      have z := Job.returned (j := j) (a := a) (cs := []) (f := f) g0 a1
      rw [a2] at z
      exact .inr ⟨_, z, fun _ _ => marks_enclosed.symm⟩
  | stops g h1 h2 =>
    rcases enclosed_walk.1 g with ⟨h3, -, rfl⟩ | ⟨x, l0, g0, rfl, rfl⟩
    · exact .inl ⟨rfl, h3, fun x i h => by simp [marks] at h⟩
    · exact .inr ⟨_, .stops g0 (fun t => ⟨fun e => (h1 _).1 (by rw [e]; rfl), fun e => (h1 _).2 (by rw [e]; rfl)⟩) fun e => h2 (map_going.2 e), fun _ _ => marks_enclosed.symm⟩
  | endless g =>
    have : ∀ n, ∃ l0, c.Walk (s.around k clock finds w) n [] m .going l0 ∧ _ = Trail.under [1, 0] l0 := fun n => by
      rcases enclosed_walk.1 (g n) with ⟨-, e, -⟩ | ⟨x, l0, g0, e, h⟩
      · cases e
      · cases map_going.1 e.symm; exact ⟨l0, g0, h⟩
    exact .inr ⟨_, .endless fun n => (this n).choose_spec.1, fun x i => exists_congr fun n => ((iff_of_eq (congrArg (fun l => marks j a l x.enclosed i) (this n).choose_spec.2)).trans marks_enclosed).symm⟩
  | «open» _ h2 => exact absurd rfl (h2 _)
  | clash h1 h2 => exact .inr ⟨fun x i => S x.enclosed i, .clash (enclosed_writes.1 h1) h2, fun _ _ => Iff.rfl⟩

/-- 題名: スクリプトだけを送ったときにありうる結果は、どれも、データセットを作る文の後のブロックの中に置いて送っても、ありうる

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock` — 文の番号ごとの時刻
* `finds` — 文の番号ごとの、見つけるもの
* `f` — ジョブが始めに見つけたもの
* `j` — ジョブの番号
* `a` — ジョブの中の番号
* `w` — それまでに書いたもの
* `m` — 始まりの状態
* `c` — 中のスクリプト
* `what` — データセットを作る文の種類の名前
* `d` — データセット
* `r` — 結果
* `S` — いつどの文が行われたか -/
theorem wrapped_can (what d : String) (h : Job s k clock finds f j a w m [.code c] r S) :
    ∃ S', Job s k clock finds f j a w m [.code (enclosed what d c)] r S' ∧ ∀ (x : Mark) i, S x i ↔ S' x.enclosed i := by
  have both : ∀ {A A' : Marks}, (∀ (x : Mark) i, A' x i ↔ A x.enclosed i) → ∀ (x : Mark) i, (A'.and .none) x i ↔ (A.and .none) x.enclosed i := fun h x i => by simp [Marks.and, Marks.none, h]
  have to : ∀ {n x l}, c.Walk (s.around k clock finds w) n [] m x l → (enclosed what d c).Walk (s.around k clock finds w) n [] m (x.map (Memory.within m.vars.length)) (Trail.under [1, 0] l) := fun h => enclosed_walk.2 (.inr ⟨_, _, h, rfl, rfl⟩)
  cases h with
  | next g hr =>
    cases hr with
    | @done _ _ _ _ ha =>
      obtain ⟨y', a1, a2⟩ := left_beside (f := f) (w := w) (y := Memory.within m.vars.length _) ha rfl rfl rfl rfl rfl
      have z := Job.next (f := f) (j := j) (a := a) (to g) (.done a1)
      rw [a2] at z
      exact ⟨_, z, both fun _ _ => marks_enclosed.symm⟩
  | returned g ha =>
    obtain ⟨y', a1, a2⟩ := left_beside (f := f) (w := w) (y := Memory.within m.vars.length _) ha rfl rfl rfl rfl rfl
    have z := Job.returned (j := j) (a := a) (cs := []) (f := f) (to g) a1
    rw [a2] at z
    exact ⟨_, z, fun _ _ => marks_enclosed.symm⟩
  | stops g h1 h2 =>
    refine ⟨_, .stops (to g) (fun t => ⟨fun e => ?_, fun e => ?_⟩) (fun e => h2 (map_going.1 e)), fun _ _ => marks_enclosed.symm⟩
    · obtain ⟨u, e, -⟩ := map_on e; exact (h1 u).1 e
    · obtain ⟨u, e, -⟩ := map_returned e; exact (h1 u).2 e
  | endless g => exact ⟨_, .endless fun n => to (g n), fun x i => exists_congr fun n => marks_enclosed.symm⟩
  | «open» _ h2 => exact absurd rfl (h2 _)
  | clash h1 h2 => exact ⟨fun y i => ∃ x : Mark, y = x.enclosed ∧ S x i, .clash (enclosed_writes.2 h1) h2, fun x i => ⟨fun h => ⟨x, rfl, h⟩, fun ⟨y, e, h⟩ => by
      obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := y; simp only [Mark.enclosed, Mark.mk.injEq, List.append_cancel_left_eq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; exact h⟩⟩

end

/-! ## An object of another kind -/

section
variable {s : Site} {k : String} {clock : Nat → Nat} {finds : Nat → Store} {f w : Store} {j a : Nat} {m : Memory} {T : String} {q : Stmt} {cs : List Act} {l : Store} {e : Nat} {S : Marks}

/-- 意味: 書いたもの `w` と状態 `m` のジョブが、`f` を見つけた後に、置いてあるもの。 -/
def standing (f w : Store) (m : Memory) : Store := ((written m.tables).over w).over f

/-- 意味: テーブルを作り直す文が、番号 `i` に読むテーブルの内容。 -/
def reading (s : Site) (k : String) (clock : Nat → Nat) (finds : Nat → Store) (w : Store) (m : Memory) (i : Nat) : Tables :=
  let W := s.around k clock finds w
  m.tables.tables (W.before m.tables (W.meaning i i m.zone))

/-- The statement that makes the table, in a job that ends normally. -/
theorem made_next (hg : ∀ j n r, ¬ s.gone j n r) (hs : m.saved = none) (h : Job s k clock finds f j a w m (.code (.tables [.create T .replace false q]) :: cs) (some (l, e)) S) :
    ∃ i rows S', m.now ≤ i ∧ Put q.types (Stmt.Ev (m.meaning ((s.around k clock finds w).meaning i i m.zone)) (reading s k clock finds w m i) q) (.ok rows) ∧
      Job s k clock finds f j (a + 1) w { m with tables := (T, some rows) :: m.tables, now := i } cs (some (l, e)) S' := by
  cases h with
  | next g hr =>
    obtain ⟨i, M, hi, -, rfl, h | h | h⟩ := create_walk (W := s.around k clock finds w) (fun i => hg (clock i)) hs g
    · obtain ⟨rows, h1, e⟩ := h; cases e; exact ⟨i, rows, _, hi, h1, hr⟩
    · obtain ⟨_, _, e⟩ := h; cases e
    · cases h.2
  | returned g =>
    obtain ⟨i, M, -, -, -, h | h | h⟩ := create_walk (W := s.around k clock finds w) (fun i => hg (clock i)) hs g
    · obtain ⟨_, _, e⟩ := h; cases e
    · obtain ⟨_, _, e⟩ := h; cases e
    · cases h.2

theorem standing_made {rows : Table} {i : Nat} (hl : lasting T = true) : standing f w { m with tables := (T, some rows) :: m.tables, now := i } = (standing f w m).put (.table T) (some (.rows rows)) := by
  funext x
  cases x with
  | table n =>
    by_cases h : n = T
    · subst h; simp [standing, Store.over, Store.put, written, hl]
    · have h' : (n == T) = false := by simp [h]
      simp [standing, Store.over, Store.put, written, List.lookup, h, h']
  | function | procedure => simp [standing, Store.over, Store.put, written]

theorem lookup_kept {n : String} : ∀ {st : State}, List.lookup n (st.filter fun x => !lasting x.1) = if lasting n then none else st.lookup n
  | [] => by simp
  | (k, v) :: st => by
    by_cases h : n = k
    · subst h
      cases h : lasting n <;> simp [List.filter, h, lookup_kept]
    · have h' : (n == k) = false := by simp [h]
      cases h2 : lasting k <;> simp [List.filter, List.lookup, h2, h', lookup_kept]

/-- The drop of an object of another kind, in a job that ends normally. -/
theorem dropped_next {v : Bool} (hg : ∀ j n r, ¬ s.gone j n r) (h : Job s k clock finds f j a w m (.drop v T :: cs) (some (l, e)) S) :
    ∃ u, m.now ≤ u ∧ m.saved = none ∧ Job s k clock finds f j (a + 1) (((written m.tables).over w).put (.table T) none) { m with tables := m.tables.filter fun x => !lasting x.1, now := u } cs (some (l, e)) S := by
  cases h with
  | drop h1 h2 _ h4 =>
    obtain ⟨u, hu, rfl⟩ := ages_kept (fun i => hg (clock i)) h2
    exact ⟨u, hu, h1, h4⟩

theorem standing_dropped {u : Nat} : standing f (((written m.tables).over w).put (.table T) none) { m with tables := m.tables.filter fun x => !lasting x.1, now := u } = (standing f w m).put (.table T) none := by
  funext x
  cases x with
  | table n =>
    by_cases h : n = T
    · subst h; simp only [standing, Store.over, Store.put, written, lookup_kept]; cases lasting n <;> simp
    · simp only [standing, Store.over, Store.put, written, lookup_kept, Key.table.injEq, h]; cases lasting n <;> simp
  | function | procedure => simp [standing, Store.over, Store.put, written]

/-- 題名: 別の種類のものを消してからテーブルを作り直す 2 つの文の後には、そのテーブルに問い合わせの行があり、ほかの名前には、前と同じものがある

**What the drop and the making leave.** The rows are those of the query, read where the table is absent. What `standing` says is the whole of what the statements behind them find of the job.

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock` — 文の番号ごとの時刻
* `finds` — 文の番号ごとの、見つけるもの
* `f` — ジョブが始めに見つけたもの
* `j` — ジョブの番号
* `a` — ジョブの中の番号
* `w` — それまでに書いたもの
* `m` — 始まりの状態
* `v` — 消すものがビューであること
* `T` — テーブル
* `q` — 問い合わせ
* `cs` — 後の文
* `l` — ジョブが残したもの
* `e` — 終わりの番号
* `S` — いつどの文が行われたか -/
theorem dropped_made {v : Bool} (hg : ∀ j n r, ¬ s.gone j n r) (hl : lasting T = true)
    (h : Job s k clock finds f j a w m (.drop v T :: .code (.tables [.create T .replace false q]) :: cs) (some (l, e)) S) :
    ∃ i rows w1 m1 w2 m2 S', m.now ≤ i ∧ standing f w1 m1 = (standing f w m).put (.table T) none ∧
      Put q.types (Stmt.Ev (m.meaning ((s.around k clock finds w1).meaning i i m.zone)) (reading s k clock finds w1 m1 i) q) (.ok rows) ∧
      standing f w2 m2 = (standing f w m).put (.table T) (some (.rows rows)) ∧ Job s k clock finds f j (a + 2) w2 m2 cs (some (l, e)) S' := by
  obtain ⟨u, hu, hs, h⟩ := dropped_next hg h
  obtain ⟨i, rows, S', hi, hr, h⟩ := made_next hg (by exact hs) h
  refine ⟨i, rows, _, _, _, _, S', Nat.le_trans hu hi, standing_dropped (u := u), hr, ?_, h⟩
  rw [standing_made hl, standing_dropped (u := u)]
  funext x; simp only [Store.put]; split <;> rfl

/-! ### The query does not see the drop -/

/-- 意味: 名前の集まり `rd` にテーブル `T` は無く、`rd` の中のビューは、どれも、`rd` の中の名前だけを読むこと。`st` は、置いてあるもの。 -/
structure Apart (rd : String → Prop) (T : String) (st : Store) : Prop where
  not : ¬ rd T
  views : ∀ n q, rd n → st (.table n) = some (some (.view q)) → q.scan.Meets (.within rd)

/-- 意味: 名前 `n` に、`a` と `st` が述べるものと、`b` と `st'` が述べるものが、同じであること。書いた行は、置いてあるものの方（`a`）にあってもよい。 -/
def Beside (a b : Store) (st st' : State) (n : String) : Prop :=
  (st.lookup n = st'.lookup n ∧ a (.table n) = b (.table n)) ∨ (st.lookup n = none ∧ ∃ x, st'.lookup n = some x ∧ a (.table n) = some (x.map .rows))

theorem seen_beside {rd : String → Prop} {outer : Tables} {a b : Store} {st st' : State} {M : Meaning} (h : Apart rd T b) (hs : ∀ n, rd n → Beside a b st st' n) :
    ∀ d n r, rd n → (st.tables (seen outer a st M d) n r → st'.tables (seen outer b st' M d) n r) ∧ (st'.tables (seen outer b st' M d) n r → st.tables (seen outer a st M (d + 1)) n r) := by
  intro d
  induction d with
  | zero =>
    intro n r hn
    unfold State.tables
    rcases hs n hn with ⟨e, -⟩ | ⟨e1, x, e2, e3⟩
    · rw [← e]; cases st.lookup n with
      | none => exact ⟨False.elim, False.elim⟩
      | some x => cases x <;> exact ⟨id, id⟩
    · rw [e1, e2]; refine ⟨False.elim, fun h1 => ?_⟩
      show seen _ _ _ _ 1 n r; unfold seen; rw [e3]; cases x <;> exact h1
  | succ d ih =>
    intro n r hn
    unfold State.tables
    rcases hs n hn with ⟨e, e'⟩ | ⟨e1, x, e2, e3⟩
    · rw [← e]
      cases st.lookup n with
      | some x => cases x <;> exact ⟨id, id⟩
      | none =>
        dsimp only
        constructor
        · intro h1
          unfold seen at h1 ⊢
          rw [e'] at h1
          cases e : b (.table n) with
          | none => rw [e] at h1; exact h1
          | some x =>
            rw [e] at h1
            cases x with
            | none => exact h1
            | some x => cases x with
              | view q => obtain ⟨res, h2, h3⟩ := h1; exact ⟨res, h2.still (.refl rd M) (fun n r hn h4 => (ih n r hn).1 h4) (h.views n q hn e), h3⟩
              | rows | function | procedure => exact h1
        · intro h1
          unfold seen at h1 ⊢
          rw [e']
          cases e : b (.table n) with
          | none => rw [e] at h1; exact h1
          | some x =>
            rw [e] at h1
            cases x with
            | none => exact h1
            | some x => cases x with
              | view q => obtain ⟨res, h2, h3⟩ := h1; exact ⟨res, h2.still (.refl rd M) (fun n r hn h4 => (ih n r hn).2 h4) (h.views n q hn e), h3⟩
              | rows | function | procedure => exact h1
    · rw [e1, e2]
      constructor <;> intro h1
      · replace h1 : seen outer a st M (d + 1) n r := h1
        unfold seen at h1; rw [e3] at h1; cases x <;> exact h1
      · show seen _ _ _ _ (d + 1 + 1) n r; unfold seen; rw [e3]; cases x <;> exact h1

theorem tables_sees {outer : Tables} {a : Store} {st st' : State} {M : Meaning} {n : String} {r} : st.tables (Sees outer a st' M) n r ↔ ∃ d, st.tables (seen outer a st' M d) n r := by
  unfold State.tables
  cases st.lookup n with
  | none => exact Iff.rfl
  | some x => cases x <;> exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

/-- 題名: 作り直す問い合わせが、そのテーブルを、ビューを通しても読まないなら、別の種類のものを先に消しても消さなくても、問い合わせに許される結果は同じである

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock` — 文の番号ごとの時刻
* `finds` — 文の番号ごとの、見つけるもの
* `w` — それまでに書いたもの
* `m` — 消す前の状態
* `T` — テーブル
* `q` — 問い合わせ
* `rd` — 問い合わせが、ビューを通して読むものも含めて、読む名前
* `M` — 関数の意味
* `u` — 消した時刻の番号
* `i` — 文の番号
* `res` — 問い合わせの結果 -/
theorem drop_unread {rd : String → Prop} {M : Meaning} {u i : Nat} {res} (hq : q.scan.Meets (.within rd)) (h : Apart rd T (w.over (finds i))) :
    Stmt.Ev M (reading s k clock finds (((written m.tables).over w).put (.table T) none) { m with tables := m.tables.filter fun x => !lasting x.1, now := u } i) q res ↔ Stmt.Ev M (reading s k clock finds w m i) q res := by
  have hs : ∀ n, rd n → Beside ((((written m.tables).over w).put (.table T) none).over (finds i)) (w.over (finds i)) (m.tables.filter fun x => !lasting x.1) m.tables n := fun n hn => by
    have h1 : n ≠ T := fun e => h.not (e ▸ hn)
    unfold Beside
    simp only [lookup_kept, Store.over, Store.put, written, Key.table.injEq, h1]
    cases lasting n with
    | false => simp
    | true =>
      cases e : m.tables.lookup n with
      | none => simp
      | some x => exact .inr ⟨by simp, x, rfl, by simp⟩
  have key := seen_beside (outer := s.outer (clock i)) (M := { (s.world k).meaning (clock i) (clock i) m.zone with moment := i }) h hs
  constructor <;> intro h1 <;> refine h1.still (.refl rd M) (fun n r hn h2 => ?_) hq
  · obtain ⟨d, h2⟩ := tables_sees.1 h2; exact tables_sees.2 ⟨d, (key d n r hn).1 h2⟩
  · obtain ⟨d, h2⟩ := tables_sees.1 h2; exact tables_sees.2 ⟨d + 1, (key d n r hn).2 h2⟩

end
end Flowtract.Whole
