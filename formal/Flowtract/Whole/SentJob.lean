import Flowtract.Whole.OneTable
import Flowtract.GoogleSql.Tree.Script.ReferenceMoved
import Flowtract.GoogleSql.Tree.Script.ReferenceTables

/-!
# Flowtract.Whole.SentJob — what two things the tool puts around its statements do to the tables

`Whole/SentDataform.lean` says what the tool sends. Two parts of it have no counterpart in what Flowtract writes; here is what they do in the meaning of a run (`Whole.Run`), which knows nothing of Flowtract.

* **A missing dataset** (`Cli.Job.dataset`): the whole script stands in a block behind `CREATE SCHEMA IF NOT EXISTS`. `wrapped_ends`: such a job does what the script does alone, or it fails at the first statement, and then no statement of the script has
  stood. `wrapped_can`: whatever the script can do alone, the wrapped job can do.
* **An object of another kind** (`Cli.dropping`): the tool drops a view before it makes a table of that name, and the other way round. `dropped_made`: behind the two statements the table holds the rows of the query, and another name holds what it held.
  `dropped_viewed`: the same where a view is made. Rows may go by their age meanwhile; what is said of another name is said of one whose rows do not (`Lasts`).
  `drop_unread`: a query that does not read the table, also not through a view, has the same results with the drop and without it, if the rows of what it reads do not go by age.

**Trusted, and not said here**: that BigQuery takes the text `create schema if not exists ...; begin ... end;` to mean `enclosed`, and that the statement which makes the dataset changes no row and no column of a table (`Code.passed`).
**Not covered**: a job that fails between the two statements leaves the name without an object; the theorems speak of jobs in which both have ended.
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
variable {s : Site} {k : String} {clock : Nat → Nat} {finds : Nat → Store} {f w : Store} {j a : Nat} {K : String → Option Columns} {m : Memory} {c : Code} {what d : String} {r : Option (Store × Nat)} {S : Marks}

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

theorem enclosed_within {W : World} {known : String → Code → Prop} {p : Code} : Within W known (enclosed what d c) p ↔ Within W known c p := by
  constructor
  · intro h
    cases h with
    | seq₁ h => cases h
    | seq₂ h => cases h with | block h => exact h
  · exact fun h => .seq₂ (.block h)

theorem enclosed_writes {W : World} {known : String → Code → Prop} {n : String} : Writes W known (enclosed what d c) n ↔ Writes W known c n :=
  exists_congr fun _ => and_congr_left fun _ => enclosed_within

theorem enclosed_columns {W : World} {known : String → Code → Prop} {n : String} {b b' : Option Columns} : Code.columns W known n (enclosed what d c) b b' ↔ Code.columns W known n c b b' := by
  have h1 : Code.unbroken (enclosed what d c) = Code.unbroken c := by simp [enclosed, Code.unbroken]
  have h2 : Code.through n (enclosed what d c) b b' ↔ Code.through n c b b' :=
    show (∃ m, m = b ∧ Code.through n c m b') ↔ _ from ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨b, rfl, h⟩⟩
  have h3 : Reaches W known n (enclosed what d c) b b' ↔ Reaches W known n c b b' := by
    clear h1 h2
    constructor <;> intro h <;> induction h with
      | refl => exact .refl
      | step _ h2 h3 ih => first | exact .step ih (enclosed_within.1 h2) h3 | exact .step ih (enclosed_within.2 h2) h3
  unfold Code.columns
  rw [enclosed_within, h1]
  split
  · rw [h2]
  · rw [h3]

theorem enclosed_carries {W : World} {known : String → Code → Prop} {found : Nat → Store} {m m' : Memory} {K K' : String → Option Columns} : Carries W known found m m' K K' (enclosed what d c) ↔ Carries W known found m m' K K' c :=
  forall_congr' fun _ => exists_congr fun _ => and_congr_right fun _ => enclosed_columns

/-- Which variables there are does not matter to the time that passes behind a script. -/
theorem ages_beside {W : World} {m m' n : Memory} (h : W.Ages m m') (h1 : n.tables = m.tables) (h2 : n.now = m.now) (h3 : n.saved = m.saved) : ∃ n', W.Ages n n' ∧ n'.tables = m'.tables ∧ n'.now = m'.now := by
  obtain ⟨u, T, a, b, c, rfl⟩ := h
  exact ⟨{ n with tables := T, now := u }, ⟨u, T, by rw [h2]; exact a, by rw [h1]; exact b, by rw [h1, h3]; exact c, rfl⟩, rfl, rfl⟩

/-- What a job leaves, without the marks. The two ends `x` and `y` differ in their variables only. -/
theorem left_beside {W : World} {C : String → Columns} {x y x' : Memory} (h : W.Ages x.settled x') (h1 : y.tables = x.tables) (h2 : y.now = x.now) (h3 : y.saved = x.saved) (h4 : y.funs = x.funs) (h5 : y.procs = x.procs) :
    ∃ y', W.Ages y.settled y' ∧ ((written C y'.tables).over ((routines f y).over w), y'.now) = ((written C x'.tables).over ((routines f x).over w), x'.now) := by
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
* `K` — ジョブがそれまでに書いたテーブルの列
* `m` — 始まりの状態
* `c` — 中のスクリプト
* `what` — データセットを作る文の種類の名前
* `d` — データセット
* `r` — 結果
* `S` — いつどの文が行われたか -/
theorem wrapped_ends (h : Job s k clock finds f j a w K m [.code (enclosed what d c)] r S) :
    (r = none ∧ (m.saved.isSome = true ∨ (s.around k clock finds w).refuses m (.passed what d)) ∧ ∀ x i, ¬ S x i) ∨
      ∃ S0, Job s k clock finds f j a w K m [.code c] r S0 ∧ ∀ (x : Mark) i, S0 x i ↔ S x.enclosed i := by
  have both : ∀ {A A' : Marks}, (∀ (x : Mark) i, A' x i ↔ A x.enclosed i) → ∀ (x : Mark) i, (A'.and .none) x i ↔ (A.and .none) x.enclosed i := fun h x i => by simp [Marks.and, Marks.none, h]
  cases h with
  | next g hc hr =>
    rcases enclosed_walk.1 g with ⟨-, e, -⟩ | ⟨x, l0, g0, e, rfl⟩
    · cases e
    · obtain ⟨u, rfl, rfl⟩ := map_on e.symm
      cases hr with
      | done ha hC =>
        obtain ⟨y', a1, a2⟩ := left_beside (f := f) (w := w) (y := u) ha rfl rfl rfl rfl rfl
        have z := Job.next (f := f) (j := j) (a := a) g0 (enclosed_carries.1 hc) (.done a1 hC)
        rw [a2] at z
        exact .inr ⟨_, z, both fun _ _ => marks_enclosed.symm⟩
  | returned g hc hC ha =>
    rcases enclosed_walk.1 g with ⟨-, e, -⟩ | ⟨x, l0, g0, e, rfl⟩
    · cases e
    · obtain ⟨u, rfl, rfl⟩ := map_returned e.symm
      obtain ⟨y', a1, a2⟩ := left_beside (f := f) (w := w) (y := u) ha rfl rfl rfl rfl rfl
      have z := Job.returned (j := j) (a := a) (cs := []) (f := f) g0 (enclosed_carries.1 hc) hC a1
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
* `K` — ジョブがそれまでに書いたテーブルの列
* `m` — 始まりの状態
* `c` — 中のスクリプト
* `what` — データセットを作る文の種類の名前
* `d` — データセット
* `r` — 結果
* `S` — いつどの文が行われたか -/
theorem wrapped_can (what d : String) (h : Job s k clock finds f j a w K m [.code c] r S) :
    ∃ S', Job s k clock finds f j a w K m [.code (enclosed what d c)] r S' ∧ ∀ (x : Mark) i, S x i ↔ S' x.enclosed i := by
  have both : ∀ {A A' : Marks}, (∀ (x : Mark) i, A' x i ↔ A x.enclosed i) → ∀ (x : Mark) i, (A'.and .none) x i ↔ (A.and .none) x.enclosed i := fun h x i => by simp [Marks.and, Marks.none, h]
  have to : ∀ {n x l}, c.Walk (s.around k clock finds w) n [] m x l → (enclosed what d c).Walk (s.around k clock finds w) n [] m (x.map (Memory.within m.vars.length)) (Trail.under [1, 0] l) := fun h => enclosed_walk.2 (.inr ⟨_, _, h, rfl, rfl⟩)
  cases h with
  | next g hc hr =>
    cases hr with
    | done ha hC =>
      obtain ⟨y', a1, a2⟩ := left_beside (f := f) (w := w) (y := Memory.within m.vars.length _) ha rfl rfl rfl rfl rfl
      have z := Job.next (f := f) (j := j) (a := a) (to g) (enclosed_carries.2 hc) (.done a1 hC)
      rw [a2] at z
      exact ⟨_, z, both fun _ _ => marks_enclosed.symm⟩
  | returned g hc hC ha =>
    obtain ⟨y', a1, a2⟩ := left_beside (f := f) (w := w) (y := Memory.within m.vars.length _) ha rfl rfl rfl rfl rfl
    have z := Job.returned (j := j) (a := a) (cs := []) (f := f) (to g) (enclosed_carries.2 hc) hC a1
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
variable {s : Site} {k : String} {clock : Nat → Nat} {finds : Nat → Store} {f w : Store} {j a : Nat} {K : String → Option Columns} {m : Memory} {T : String} {q : Stmt} {cs : List Act} {l : Store} {e : Nat} {S : Marks}

/-- 意味: 書いたもの `w` と状態 `m` のジョブが、`f` を見つけた後に、置いてあるもの。`C` は、ジョブが書いたテーブルの列。 -/
def standing (f w : Store) (C : String → Columns) (m : Memory) : Store := ((written C m.tables).over w).over f

/-- 意味: テーブルを作り直す文が、番号 `i` に読むテーブルの内容。 -/
def reading (s : Site) (k : String) (clock : Nat → Nat) (finds : Nat → Store) (w : Store) (m : Memory) (i : Nat) : Tables :=
  let W := s.around k clock finds w
  m.tables.tables (W.before m.tables (W.meaning i i m.zone))

/-- 意味: 名前 `x` のものが、期限によって行を失うことが無いこと。テーブルのほかの名前では、いつでも真。 -/
def Lasts (s : Site) : Key → Prop
  | .table n => ∀ j r, ¬ s.gone j n r
  | _ => True

/-- Time that passes changes nothing of a table whose rows do not go. -/
theorem lookup_lasts {m m' : Memory} {n : String} (hn : Lasts s (.table n)) (h : (s.around k clock finds w).Ages m m') : m'.tables.lookup n = m.tables.lookup n := by
  obtain ⟨_, _, _, h, _, rfl⟩ := h
  rcases lookup_aged h with e | ⟨l, l', e1, e2, h3⟩
  · exact e
  · show List.lookup n _ = _
    rw [e2, h3.same fun r _ ⟨j, _, h⟩ => hn (clock j) r h, e1]

theorem standing_lasts {C : String → Columns} {m m' : Memory} {x : Key} (hx : Lasts s x) (h : (s.around k clock finds w).Ages m m') : standing f w C m' x = standing f w C m x := by
  cases x with
  | table n => simp only [standing, Store.over, written, lookup_lasts hx h]
  | function | procedure => rfl

/-- One statement that makes a table anew and ends normally. Rows of other tables may have gone by their age before it. -/
theorem create_aged {W : World} {n : Nat} {t : Memory} {tr : Trail} (hs : m.saved = none) (h : (Code.tables [.create T .replace false q]).Walk W n [] m (.on t) tr) :
    ∃ m' rows, W.Ages m m' ∧ Put q.types (Stmt.Ev (m'.meaning (W.meaning m'.now m'.now m'.zone)) (m'.tables.tables (W.before m'.tables (W.meaning m'.now m'.now m'.zone))) q) (.ok rows) ∧
      t = { m' with tables := (T, some rows) :: m'.tables } := by
  have key : W.DuringAt [] m (fun m M => answeredBy (W.Steps M m [.create T .replace false q] m.tables) fun r => idle fun o => o = wrote m r) (.on t) tr := by
    cases n <;> exact h.elim (fun h => by rw [hs] at h; cases h.1) (·.2)
  obtain ⟨m', M, l', ha, hM, h2, -⟩ := key
  have hs' : m'.saved = none := by obtain ⟨_, _, _, _, _, rfl⟩ := ha; exact hs
  have hM' : M = W.meaning m'.now m'.now m'.zone := by
    have : M = W.meaning (m'.saved.elim m'.now (·.time)) m'.now m'.zone := hM
    rw [this, hs']; rfl
  subst hM'
  rcases h2 with ⟨r, ⟨x, hx, hr⟩, ho, -⟩ | ⟨-, ho, -⟩
  · cases x with
    | none => cases hr
    | some x =>
      cases x with
      | error e => cases hr; cases ho
      | ok st =>
        cases hr
        generalize e : Except.ok st = y at hx
        cases hx with
        | run _ h => cases h with | create h5 => cases e; cases ho; exact ⟨m', _, ha, h5, rfl⟩
        | keep hc => cases hc
        | fail => cases e
        | there => cases e
  · cases ho

theorem create_goes_on {W : World} {n : Nat} {t : Memory} {tr : Trail} (hs : m.saved = none) : ¬ (Code.tables [.create T .replace false q]).Walk W n [] m (.returned t) tr := by
  intro h
  have key : W.DuringAt [] m (fun m M => answeredBy (W.Steps M m [.create T .replace false q] m.tables) fun r => idle fun o => o = wrote m r) (.returned t) tr := by
    cases n <;> exact h.elim (fun h => by rw [hs] at h; cases h.1) (·.2)
  obtain ⟨_, _, _, -, -, h2, -⟩ := key
  rcases h2 with ⟨r, -, ho, -⟩ | ⟨-, ho, -⟩
  · cases r <;> cases ho
  · cases ho

/-- The statement that makes the table, in a job that ends normally. -/
theorem made_next (hs : m.saved = none) (h : Job s k clock finds f j a w K m (.code (.tables [.create T .replace false q]) :: cs) (some (l, e)) S) :
    ∃ m' rows K' S', (s.around k clock finds w).Ages m m' ∧ K' T = some q.shown ∧ Put q.types (Stmt.Ev (m'.meaning ((s.around k clock finds w).meaning m'.now m'.now m'.zone)) (reading s k clock finds w m' m'.now) q) (.ok rows) ∧
      Job s k clock finds f j (a + 1) w K' { m' with tables := (T, some rows) :: m'.tables } cs (some (l, e)) S' := by
  cases h with
  | next g hc hr =>
    obtain ⟨m', rows, h1, h2, rfl⟩ := create_aged hs g
    obtain ⟨_, -, h3⟩ := hc T
    exact ⟨m', rows, _, _, h1, columns_made h3, h2, hr⟩
  | returned g => exact absurd g (create_goes_on hs)

theorem standing_made {C : String → Columns} {rows : Table} (hl : lasting T = true) : standing f w C { m with tables := (T, some rows) :: m.tables } = (standing f w C m).put (.table T) (some (.rows (C T) rows)) := by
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

/-- 意味: 状態 `m` から、1 つの名前を決める文が、テーブルの内容を `w` の側に移した後の状態。 -/
def Memory.moved (m : Memory) : Memory := { m with tables := m.tables.filter fun x => !lasting x.1 }

/-- The drop of an object of another kind, in a job that ends normally. -/
theorem dropped_next {v : Bool} (h : Job s k clock finds f j a w K m (.drop v T :: cs) (some (l, e)) S) :
    ∃ C m', (s.around k clock finds w).Ages m m' ∧ m.saved = none ∧ Keeps m K C ∧ Job s k clock finds f j (a + 1) (((written C m'.tables).over w).put (.table T) none) K (Memory.moved m') cs (some (l, e)) S := by
  cases h with
  | drop h1 h2 h3 _ h4 => exact ⟨_, _, h2, h1, h3, h4⟩

/-- The making of a view, in a job that ends normally. -/
theorem viewed_next (h : Job s k clock finds f j a w K m (.view T q :: cs) (some (l, e)) S) :
    ∃ C m', (s.around k clock finds w).Ages m m' ∧ m.saved = none ∧ Keeps m K C ∧ Job s k clock finds f j (a + 1) (((written C m'.tables).over w).put (.table T) (some (.view q))) K (Memory.moved m') cs (some (l, e)) S := by
  cases h with
  | view h1 h2 h3 h4 => exact ⟨_, _, h2, h1, h3, h4⟩

theorem standing_moved {C C' : String → Columns} {x : Option Thing} : standing f (((written C m.tables).over w).put (.table T) x) C' (Memory.moved m) = (standing f w C m).put (.table T) x := by
  funext y
  cases y with
  | table n =>
    by_cases h : n = T
    · subst h; simp only [Memory.moved, standing, Store.over, Store.put, written, lookup_kept]; cases lasting n <;> simp
    · simp only [Memory.moved, standing, Store.over, Store.put, written, lookup_kept, Key.table.injEq, h]; cases lasting n <;> simp
  | function | procedure => simp [standing, Store.over, Store.put, written]

/-- 題名: 別の種類のものを消してからテーブルを作り直す 2 つの文の後には、そのテーブルに問い合わせの行があり、期限で行を失わないほかの名前には、前と同じものがある

**What the drop and the making leave.** The rows are those of the query, read where the table is absent. No table is asked to keep its rows; what is said of another name is said of one that does keep them. What `standing` says is the whole of what the statements behind them find of the job.

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock` — 文の番号ごとの時刻
* `finds` — 文の番号ごとの、見つけるもの
* `f` — ジョブが始めに見つけたもの
* `j` — ジョブの番号
* `a` — ジョブの中の番号
* `w` — それまでに書いたもの
* `K` — ジョブがそれまでに書いたテーブルの列
* `m` — 始まりの状態
* `v` — 消すものがビューであること
* `T` — テーブル
* `q` — 問い合わせ
* `cs` — 後の文
* `l` — ジョブが残したもの
* `e` — 終わりの番号
* `S` — いつどの文が行われたか -/
theorem dropped_made {v : Bool} (hl : lasting T = true) (h : Job s k clock finds f j a w K m (.drop v T :: .code (.tables [.create T .replace false q]) :: cs) (some (l, e)) S) :
    ∃ C rows w1 m1 K2 m2 S', Keeps m K C ∧ m.now ≤ m1.now ∧ (∀ C' x, Lasts s x → standing f w1 C' m1 x = (standing f w C m).put (.table T) none x) ∧
      Put q.types (Stmt.Ev (m1.meaning ((s.around k clock finds w1).meaning m1.now m1.now m1.zone)) (reading s k clock finds w1 m1 m1.now) q) (.ok rows) ∧
      (∀ C', Keeps m2 K2 C' → standing f w1 C' m2 (.table T) = some (some (.rows q.shown rows)) ∧ ∀ x, x ≠ .table T → Lasts s x → standing f w1 C' m2 x = standing f w C m x) ∧
      Job s k clock finds f j (a + 2) w1 K2 m2 cs (some (l, e)) S' := by
  obtain ⟨C, m0, h0, hs, hC, h⟩ := dropped_next h
  have hs0 : (Memory.moved m0).saved = none := by obtain ⟨_, _, _, _, _, rfl⟩ := h0; exact hs
  obtain ⟨m1, rows, K2, S', h1, hK, hr, h⟩ := made_next hs0 h
  have hs1 : m1.saved = none := by obtain ⟨_, _, _, _, _, rfl⟩ := h1; exact hs0
  have t0 : m.now ≤ m0.now := by obtain ⟨_, _, t, _, _, rfl⟩ := h0; exact t
  have t1 : m0.now ≤ m1.now := by obtain ⟨_, _, t, _, _, rfl⟩ := h1; exact t
  have hk : ∀ C' x, Lasts s x → standing f (((written C m0.tables).over w).put (.table T) none) C' m1 x = (standing f w C m).put (.table T) none x := fun C' x hx => by
    rw [standing_lasts hx h1, standing_moved]
    simp only [Store.put]; split
    · rfl
    · exact standing_lasts hx h0
  refine ⟨C, rows, _, m1, _, _, S', hC, Nat.le_trans t0 t1, hk, hr, fun C' hC' => ⟨?_, fun x hx hs => ?_⟩, h⟩
  · rw [standing_made hl, hC' hs1 T _ hK]; simp [Store.put]
  · rw [standing_made hl]; simp only [Store.put, hx, ite_false]; rw [hk C' x hs]; simp [Store.put, hx]

/-- 題名: 別の種類のものを消してからビューを作り直す 2 つの文の後には、その名前に問い合わせのビューがあり、期限で行を失わないほかの名前には、前と同じものがある

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock` — 文の番号ごとの時刻
* `finds` — 文の番号ごとの、見つけるもの
* `f` — ジョブが始めに見つけたもの
* `j` — ジョブの番号
* `a` — ジョブの中の番号
* `w` — それまでに書いたもの
* `K` — ジョブがそれまでに書いたテーブルの列
* `m` — 始まりの状態
* `v` — 消すものがビューであること
* `T` — ビュー
* `q` — ビューの問い合わせ
* `cs` — 後の文
* `l` — ジョブが残したもの
* `e` — 終わりの番号
* `S` — いつどの文が行われたか -/
theorem dropped_viewed {v : Bool} (h : Job s k clock finds f j a w K m (.drop v T :: .view T q :: cs) (some (l, e)) S) :
    ∃ C w2 K2 m2, Keeps m K C ∧ m.now ≤ m2.now ∧ (∀ C', standing f w2 C' m2 (.table T) = some (some (.view q)) ∧ ∀ x, x ≠ .table T → Lasts s x → standing f w2 C' m2 x = standing f w C m x) ∧
      Job s k clock finds f j (a + 2) w2 K2 m2 cs (some (l, e)) S := by
  obtain ⟨C, m0, h0, -, hC, h⟩ := dropped_next h
  obtain ⟨C1, m1, h1, -, -, h⟩ := viewed_next h
  have t0 : m.now ≤ m0.now := by obtain ⟨_, _, t, _, _, rfl⟩ := h0; exact t
  have t1 : m0.now ≤ m1.now := by obtain ⟨_, _, t, _, _, rfl⟩ := h1; exact t
  refine ⟨C, _, _, Memory.moved m1, hC, Nat.le_trans t0 t1, fun C' => ⟨?_, fun x hx hs => ?_⟩, h⟩
  · rw [standing_moved]; simp [Store.put]
  · rw [standing_moved]; simp only [Store.put, hx, ite_false]
    rw [standing_lasts hs h1, standing_moved]; simp only [Store.put, hx, ite_false]
    exact standing_lasts hs h0

/-- 題名: ビューを作るだけのジョブが普通に終わると、その名前にビューが残り、ほかの名前には何も書かれていない

アサーションの、初めのジョブについて使う。行を数えるジョブは、読むだけである。

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock` — 文の番号ごとの時刻
* `finds` — 文の番号ごとの、見つけるもの
* `f` — ジョブが始めに見つけたもの
* `j` — ジョブの番号
* `w` — それまでに書いたもの
* `K` — ジョブがそれまでに書いたテーブルの列
* `m` — 始まりの状態
* `T` — ビュー
* `q` — ビューの問い合わせ
* `l` — ジョブが残したもの
* `e` — 終わりの番号
* `S` — いつどの文が行われたか -/
theorem view_alone (hm : m.tables = []) (h : Job s k clock finds f j a w K m [.view T q] (some (l, e)) S) : l (.table T) = some (some (.view q)) ∧ ∀ n, n ≠ T → l (.table n) = w (.table n) := by
  obtain ⟨C, m0, h1, hs, -, h⟩ := viewed_next h
  have nil : ∀ {W : World} {m m' : Memory}, m.tables = [] → W.Ages m m' → m'.tables = [] := by
    rintro W m m' e ⟨_, T, _, h, _, rfl⟩
    rw [e] at h
    cases T with
    | nil => rfl
    | cons => exact h.elim
  have e1 := nil hm h1
  cases h with
  | done h2 _ =>
    have e2 : (Memory.moved m0).settled.tables = [] := by
      have h3 : m0.saved = none := by obtain ⟨_, _, _, _, _, rfl⟩ := h1; exact hs
      unfold Memory.settled Memory.moved
      simp [h3, e1]
    have e3 := nil e2 h2
    have nothing : ∀ {C : String → Columns} {st : State}, st = [] → ∀ n, written C st (.table n) = none := by rintro _ _ rfl n; simp [written]
    refine ⟨?_, fun n hn => ?_⟩
    · simp [Store.over, nothing e3, routines, Store.put]
    · simp [Store.over, nothing e3, nothing e1, routines, Store.put, hn]

/-! ### Any job behind the statement that makes the dataset -/

/-- What a job says of the columns of a table it has not written does not matter. -/
theorem written_agrees {C C' : String → Columns} {st : State} (h : ∀ n, (st.lookup n).isSome = true → C n = C' n) : written C st = written C' st := by
  funext x
  cases x with
  | table n =>
    unfold written
    dsimp only
    split
    · cases e : st.lookup n with
      | none => rfl
      | some y => rw [h n (by rw [e]; rfl)]
    · rfl
  | function | procedure => rfl

theorem kept_lookup {W : World} {m m' : Memory} (h : W.Ages m m') (n : String) : (m'.tables.lookup n).isSome = (m.tables.lookup n).isSome := by
  obtain ⟨_, _, _, h, _, rfl⟩ := h
  show (List.lookup n _).isSome = _
  rcases lookup_aged h with e | ⟨l, l', e1, e2, _⟩
  · rw [e]
  · rw [e1, e2]; rfl

/-- 意味: 書いたテーブルの列について、2 つが同じことを述べること。 -/
def Agree (st : State) (K K' : String → Option Columns) : Prop := ∀ n, (st.lookup n).isSome = true → K n = K' n

theorem Agree.keeps {K K' : String → Option Columns} (h : Agree m.tables K K') {C : String → Columns} (hC : Keeps m K C) :
    ∃ C', Keeps m K' C' ∧ ∀ st : State, (∀ n, (st.lookup n).isSome = (m.tables.lookup n).isSome) → written C' st = written C st := by
  refine ⟨fun n => if (m.tables.lookup n).isSome then C n else (K' n).getD (C n), fun hs n c hn => ?_, fun st hst => written_agrees fun n hn => ?_⟩
  · dsimp only
    split
    · rename_i e; exact hC hs n c (by rw [h n e]; exact hn)
    · rw [hn]; rfl
  · rw [hst n] at hn; exact ite_eq_left hn

theorem Agree.moved {K K' : String → Option Columns} {W : World} {m' : Memory} (h : Agree m.tables K K') (ha : W.Ages m m') : Agree (m'.tables.filter fun x => !lasting x.1) K K' := fun n hn => by
  rw [lookup_kept] at hn
  split at hn
  · cases hn
  · rw [kept_lookup ha n] at hn; exact h n hn

theorem Agree.carries {K K' K2 : String → Option Columns} {W : World} {known : String → Code → Prop} {found : Nat → Store} {m' : Memory} {c : Code} (h : Agree m.tables K K') (hc : Carries W known found m m' K K2 c) :
    Carries W known found m m' K' K2 c := fun n => by
  obtain ⟨b, h1, h2⟩ := hc n
  refine ⟨b, ?_, h2⟩
  split
  · rename_i e; rw [ite_eq_left e] at h1; rw [h1, h n e]
  · rename_i e; rwa [ite_eq_right e] at h1

/-- **A job does not depend on what is said of the columns of a table it has not written.** -/
theorem job_agrees {cs : List Act} {r : Option (Store × Nat)} (h : Job s k clock finds f j a w K m cs r S) : ∀ {K' : String → Option Columns}, Agree m.tables K K' → Job s k clock finds f j a w K' m cs r S := by
  induction h with
  | @done a w K C m m' ha hC =>
    intro K' h
    cases e : m.saved with
    | some x => exact .done ha fun hs => by rw [e] at hs; cases hs
    | none =>
      obtain ⟨C', h1, h2⟩ := h.keeps hC
      have e2 : m.settled = m := by unfold Memory.settled; rw [e]
      rw [← h2 _ fun n => by rw [kept_lookup ha n, e2]]
      exact .done ha h1
  | next g hc hr ih => intro K' h; exact .next g (h.carries hc) hr
  | returned g hc hC ha => intro K' h; exact .returned g (h.carries hc) hC ha
  | stops g h1 h2 => intro K' _; exact .stops g h1 h2
  | endless g => intro K' _; exact .endless g
  | clash h1 h2 => intro K' _; exact .clash h1 h2
  | «open» h1 h2 => intro K' _; exact .open h1 h2
  | view hs ha hC hr ih =>
    intro K' h
    obtain ⟨C', h1, h2⟩ := h.keeps hC
    have := ih (h.moved ha)
    rw [← h2 _ (kept_lookup ha)] at this
    exact .view hs ha h1 this
  | kind h1 h2 h3 => exact fun _ => .kind h1 h2 h3
  | drop hs ha hC h3 hr ih =>
    intro K' h
    obtain ⟨C', h1, h2⟩ := h.keeps hC
    have := ih (h.moved ha)
    rw [← h2 _ (kept_lookup ha)] at this h3
    exact .drop hs ha h1 h3 this
  | other h1 h2 h3 => exact fun _ => .other h1 h2 h3
  | delete hs ha hC hr ih =>
    intro K' h
    obtain ⟨C', h1, h2⟩ := h.keeps hC
    have := ih (h.moved ha)
    rw [← h2 _ (kept_lookup ha)] at this
    exact .delete hs ha h1 this

/-- 題名: データセットを作る文を先に置いたジョブは、その文で失敗するか、残りだけを送ったときと同じことをする。残りが何を作るものでもよい

ビューを作る文と、別の種類のものを消す文が残りにあるときも述べる。名前の下に何も無いデータセットで、初めに作るものがビューである場合が、これに当たる。ツールは、残りをブロックに入れて送る。変数の宣言も、エラーの受け手も無いブロックが、中の文を順に行うことは、文字列の受け取り方（`Speech`）の側で述べる。

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock` — 文の番号ごとの時刻
* `finds` — 文の番号ごとの、見つけるもの
* `f` — ジョブが始めに見つけたもの
* `j` — ジョブの番号
* `a` — ジョブの中の番号
* `w` — それまでに書いたもの
* `K` — ジョブがそれまでに書いたテーブルの列
* `m` — 始まりの状態
* `cs` — 残りの働き
* `what` — データセットを作る文の種類の名前
* `d` — データセット
* `r` — 結果
* `S` — いつどの文が行われたか -/
theorem dataset_first {what d : String} {r : Option (Store × Nat)} (h : Job s k clock finds f j a w K m (.code (.passed what d) :: cs) r S) :
    (r = none ∧ (m.saved.isSome = true ∨ (s.around k clock finds w).refuses m (.passed what d)) ∧ ∀ x i, ¬ S x i) ∨ Job s k clock finds f j (a + 1) w K m cs r S := by
  have key : ∀ {n o l}, (Code.passed what d).Walk (s.around k clock finds w) n [] m o l → (((m.saved.isSome = true ∨ (s.around k clock finds w).refuses m (.passed what d)) ∧ o = .failed m) ∨ o = .on m) ∧ l = [] := fun {n o l} g => by
    cases n <;> exact g
  cases h with
  | next g hc hr =>
    obtain ⟨⟨-, e⟩ | e, rfl⟩ := key g
    · cases e
    · cases e
      right
      have e3 : ∀ {A : Marks}, (marks j a []).and A = A := fun {A} => by funext x i; simp [Marks.and, marks]
      rw [e3]
      refine job_agrees hr fun n hn => ?_
      obtain ⟨b, h1, h2⟩ := hc n
      rw [ite_eq_left hn] at h1
      subst h1
      rcases h2 with h2 | h2
      · cases h2
      · exact h2
  | returned g => obtain ⟨⟨-, e⟩ | e, -⟩ := key g <;> cases e
  | stops g h1 h2 =>
    obtain ⟨⟨e, -⟩ | rfl, rfl⟩ := key g
    · exact .inl ⟨rfl, e, fun x i h => by simp [marks] at h⟩
    · exact absurd rfl (h1 m).1
  | endless g => obtain ⟨⟨-, e⟩ | e, -⟩ := key (g 0) <;> cases e
  | «open» _ h2 => exact absurd rfl (h2 _)
  | clash h1 => obtain ⟨_, h1, -⟩ := h1; cases h1

/-! ### The query does not see the drop -/

/-- 意味: 名前の集まり `rd` にテーブル `T` は無く、`rd` の中のビューは、どれも、`rd` の中の名前だけを読むこと。`st` は、置いてあるもの。 -/
structure Apart (rd : String → Prop) (T : String) (st : Store) : Prop where
  not : ¬ rd T
  views : ∀ n q, rd n → st (.table n) = some (some (.view q)) → q.scan.Meets (.within rd)

/-- 意味: 名前 `n` に、`a` と `st` が述べるものと、`b` と `st'` が述べるものが、同じであること。書いた行は、置いてあるものの方（`a`）にあってもよい。 -/
def Beside (a b : Store) (st st' : State) (n : String) : Prop :=
  (st.lookup n = st'.lookup n ∧ a (.table n) = b (.table n)) ∨ (st.lookup n = none ∧ ∃ x c, st'.lookup n = some x ∧ a (.table n) = some (x.map (.rows c)))

theorem seen_beside {rd : String → Prop} {outer : Tables} {a b : Store} {st st' : State} {M : Meaning} (h : Apart rd T b) (hs : ∀ n, rd n → Beside a b st st' n) :
    ∀ d n r, rd n → (st.tables (seen outer a st M d) n r → st'.tables (seen outer b st' M d) n r) ∧ (st'.tables (seen outer b st' M d) n r → st.tables (seen outer a st M (d + 1)) n r) := by
  intro d
  induction d with
  | zero =>
    intro n r hn
    unfold State.tables
    rcases hs n hn with ⟨e, -⟩ | ⟨e1, x, c, e2, e3⟩
    · rw [← e]; cases st.lookup n with
      | none => exact ⟨False.elim, False.elim⟩
      | some x => cases x <;> exact ⟨id, id⟩
    · rw [e1, e2]; refine ⟨False.elim, fun h1 => ?_⟩
      show seen _ _ _ _ 1 n r; unfold seen; rw [e3]; cases x <;> exact h1
  | succ d ih =>
    intro n r hn
    unfold State.tables
    rcases hs n hn with ⟨e, e'⟩ | ⟨e1, x, c, e2, e3⟩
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
              | rows | function | procedure | other => exact h1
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
              | rows | function | procedure | other => exact h1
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

/-- What the jobs before have left does not change with time where no row goes. -/
theorem aged_lasts {u : Nat} {x : Key} (hx : Lasts s x) : s.aged u w x = w x := by
  cases x with
  | table n =>
    unfold Site.aged
    dsimp only
    split
    · rename_i cs l e
      rw [e, (s.left u n l).2.same fun r _ ⟨j, _, h⟩ => hx j r h]
    · rfl
  | function | procedure => rfl

/-- 題名: 作り直す問い合わせが、そのテーブルを、ビューを通しても読まず、読むテーブルの行が期限で消えることも無いなら、別の種類のものを先に消しても消さなくても、問い合わせに許される結果は同じである

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock` — 文の番号ごとの時刻
* `finds` — 文の番号ごとの、見つけるもの
* `w` — それまでに書いたもの
* `C` — ジョブがそれまでに書いたテーブルの列
* `m` — 消す前の状態
* `T` — テーブル
* `q` — 問い合わせ
* `rd` — 問い合わせが、ビューを通して読むものも含めて、読む名前
* `M` — 関数の意味
* `m'` — 消した後、作り直す文が始まるときの状態
* `i` — 文の番号
* `res` — 問い合わせの結果 -/
theorem drop_unread {C : String → Columns} {rd : String → Prop} {M : Meaning} {i : Nat} {res} (hq : q.scan.Meets (.within rd)) (h : Apart rd T (w.over (finds i))) (hg : ∀ n, rd n → Lasts s (.table n))
    {m' : Memory} (hm : m'.zone = m.zone) (hr : ∀ n, rd n → m'.tables.lookup n = (Memory.moved m).tables.lookup n) :
    Stmt.Ev M (reading s k clock finds (((written C m.tables).over w).put (.table T) none) m' i) q res ↔ Stmt.Ev M (reading s k clock finds w m i) q res := by
  have hs : ∀ n, rd n → Beside ((s.aged (clock i) (((written C m.tables).over w).put (.table T) none)).over (finds i)) ((s.aged (clock i) w).over (finds i)) m'.tables m.tables n := fun n hn => by
    have h1 : n ≠ T := fun e => h.not (e ▸ hn)
    unfold Beside
    rw [hr n hn]
    simp only [Store.over, aged_lasts (hg n hn)]
    simp only [Memory.moved, lookup_kept, Store.over, Store.put, written, Key.table.injEq, h1]
    cases lasting n with
    | false => simp
    | true =>
      cases e : m.tables.lookup n with
      | none => simp
      | some x => exact .inr ⟨by simp, x, C n, rfl, by simp⟩
  have h' : Apart rd T ((s.aged (clock i) w).over (finds i)) := ⟨h.not, fun n q hn e => h.views n q hn (by simpa only [Store.over, aged_lasts (hg n hn)] using e)⟩
  unfold reading World.before Site.around
  rw [hm]
  have key := seen_beside (outer := s.outer (clock i)) (M := { (s.world k).meaning (clock i) (clock i) m.zone with moment := i }) h' hs
  constructor <;> intro h1 <;> refine h1.still (.refl rd M) (fun n r hn h2 => ?_) hq
  · obtain ⟨d, h2⟩ := tables_sees.1 h2; exact tables_sees.2 ⟨d, (key d n r hn).1 h2⟩
  · obtain ⟨d, h2⟩ := tables_sees.1 h2; exact tables_sees.2 ⟨d + 1, (key d n r hn).2 h2⟩

end
end Flowtract.Whole
