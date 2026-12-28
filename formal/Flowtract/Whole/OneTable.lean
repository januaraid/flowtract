import Flowtract.Whole.RunExists
import Flowtract.GoogleSql.Tree.Script.WiderStep

/-!
# Flowtract.Whole.OneTable — a node that makes one table anew, in one statement

What the record of a run says of a node that sends `CREATE OR REPLACE TABLE T AS query`, behind a statement that drops a view of that name where there is one: the statement ran once, at the moment and over the content the record names,
and either its rows are what the node leaves, or it had an error, or its meaning permits nothing. The last case is not hidden: whoever claims that the node ended has to exclude it.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Value Err Table)
open GoogleSql.Tree (Stmt Meaning Tables State store Command Put)
open GoogleSql.Tree.Reference (Code World Outcome Memory Thinned Trail answered told wrote answeredBy idle ages_still)

/-- 意味: テーブル `T` を、問い合わせ `q` から作り直すジョブ。`view` が真なら、先に、その名前のビューを消す。 -/
def making (view : Bool) (T : String) (q : Stmt) : List Act := (if view then [.drop true T] else []) ++ [.code (.tables [.create T .replace false q])]

variable {W : World} {T : String} {q : Stmt} {m : Memory} {n : Nat} {o : Outcome}

theorem ages_kept (hg : ∀ j n r, ¬ W.gone j n r) {m' : Memory} (h : W.Ages m m') : ∃ s, m.now ≤ s ∧ m' = m.at s := by
  have e : W.still = W := by unfold World.still; congr; funext j n r; exact (propext ⟨False.elim, hg j n r⟩)
  rw [← e] at h; exact ages_still.1 h

/-- 意味: 期限によって消えてよい行が無ければ、前のジョブが残したものは、いつも、残したときのままである。 -/
theorem aged_same {s : Site} (hg : ∀ j n r, ¬ s.gone j n r) (u : Nat) (w : Store) : s.aged u w = w := by
  have none_lost : ∀ {g : List Value → Prop} {l l' : List (List Value)}, (∀ r, ¬ g r) → Thinned g l l' → l' = l := fun hn h => by
    induction h with
    | nil => rfl
    | keep _ ih => rw [ih]
    | lose h _ _ => exact absurd h (hn _)
  funext k
  unfold Site.aged
  split
  · split
    · next cs l e => rw [e, none_lost (fun r ⟨j, _, h⟩ => hg j _ r h) (s.left u _ l).2]
    · rfl
  · rfl

/-- One statement that makes a table anew, in a world in which no row goes by its age. -/
theorem create_walk {l : Trail} (hg : ∀ j n r, ¬ W.gone j n r) (hs : m.saved = none) (h : (Code.tables [.create T .replace false q]).Walk W n [] m o l) : ∃ i M, m.now ≤ i ∧ l = [([], i)] ∧ M = W.meaning i i m.zone ∧
    ((∃ rows, Put q.types (Stmt.Ev (m.meaning M) (m.tables.tables (W.before m.tables M)) q) (.ok rows) ∧ o = .on { m with tables := (T, some rows) :: m.tables, now := i }) ∨
      (∃ e, Put q.types (Stmt.Ev (m.meaning M) (m.tables.tables (W.before m.tables M)) q) (.error e) ∧ o = .failed (m.at i)) ∨
      (¬ ∃ r, Put q.types (Stmt.Ev (m.meaning M) (m.tables.tables (W.before m.tables M)) q) r) ∧ o = .unknown) := by
  have key : W.DuringAt [] m (fun m M => answeredBy (W.Steps M m [.create T .replace false q] m.tables) fun r => idle fun o => o = wrote m r) o l := by
    cases n <;> exact h.elim (fun h => by rw [hs] at h; cases h.1) (·.2)
  obtain ⟨m', M, l', hi', hM, ha', el⟩ := key
  obtain ⟨i, hi, rfl⟩ := ages_kept hg hi'
  obtain ⟨ha, rfl⟩ : answered (W.Steps M (m.at i) [.create T .replace false q] m.tables) (fun r o => o = wrote (m.at i) r) o ∧ l' = [] := by
    rcases ha' with ⟨r, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨.inl ⟨r, h1, h2⟩, h3⟩
    · exact ⟨.inr ⟨h1, h2⟩, h3⟩
  have hM' : M = W.meaning i i m.zone := by
    have : M = W.meaning ((m.at i).saved.elim (m.at i).now (·.time)) (m.at i).now (m.at i).zone := hM
    rw [this]; simp [Memory.at, hs]
  refine ⟨i, M, hi, el, hM', ?_⟩
  have runs : ∀ r, Put q.types (Stmt.Ev (m.meaning M) (m.tables.tables (W.before m.tables M)) q) r → ∃ x, GoogleSql.Tree.Step.Ev (m.meaning M) W.there (W.before m.tables M) m.tables (.create T .replace false q) x := by
    intro r hr
    cases r with
    | ok rows => exact ⟨_, .run (.inl rfl) (.create hr)⟩
    | error e => exact ⟨_, .fail (.inl rfl) (.createErr hr)⟩
  rcases ha with ⟨r, ⟨x, hx, hr⟩, ho⟩ | ⟨⟨x, hx, hr⟩, rfl⟩
  · cases x with
    | none => cases hr
    | some x =>
      cases x with
      | error e =>
        cases hr
        cases hx with
        | fail _ h => cases h with | createErr h => exact .inr (.inl ⟨_, h, ho⟩)
        | there hc hk => cases hc
      | ok st =>
        cases hr
        generalize e : Except.ok st = y at hx
        cases hx with
        | run _ h => cases h with | create h => cases e; exact .inl ⟨_, h, ho⟩
        | keep hc => cases hc
        | fail => cases e
        | there => cases e
  · cases x with
    | none => exact .inr (.inr ⟨fun ⟨r, hr⟩ => hx (runs r hr), rfl⟩)
    | some x =>
      cases x with
      | error e => cases hr
      | ok st => cases hr

theorem tables_nil (T : Tables) : State.tables T [] = T := rfl

theorem written_nil (C : String → Columns) (w : Store) : (written C []).over w = w := by
  funext x
  cases x with
  | table n =>
    show ((if lasting n = true then _ else none : Option (Option Thing))).or _ = _
    split <;> rfl
  | function | procedure => rfl

theorem none_over (s : Store) : Store.none.over s = s := rfl

/-- 意味: `making view T q` の中の、テーブルを作る文。 -/
def maker (view : Bool) : Mark := ⟨0, if view then 1 else 0, []⟩

/-- 意味: テーブルを作り直す文の、番号 `i` での結果。`m` はジョブの始まり、`S` は文の見つけたもの。 -/
def Making (s : Site) (k : String) (clock : Nat → Nat) (m : Memory) (q : Stmt) (i : Nat) (S : Store) : Except Err Table → Prop :=
  let M : Meaning := { (s.world k).meaning (clock i) (clock i) none with moment := i }
  Put q.types (Stmt.Ev (m.meaning M) (Sees (s.outer (clock i)) S [] M) q)

/-- **The job of a node that makes one table anew.** `F` is what was there before the node; `i` is the number of the statement, and nothing else is recorded. `S` is what the statement finds, but for the name of the table itself.

意味: テーブルを作り直すジョブの結果。文は、番号 `i` の時刻と内容で、1 度だけ行われ、行を書き込んで、それがノードの残すテーブルになるか、エラーになるか、意味がどの結果も許さない。 -/
theorem making_job {s : Site} {k : String} {clock : Nat → Nat} {finds : Nat → Store} {view : Bool} {t : Nat} {r : Option (Store × Nat)} {St : Marks} {F : Store}
    (hg : ∀ j n r, ¬ s.gone j n r) (hF : ∀ i, (∀ l e, r = some (l, e) → i ≤ e) → finds i = F) (hl : lasting T = true) (hv : F.isView T ↔ view = true)
    (hot : F (.table T) ≠ some (some .other)) (hb : Begins (Store.none.over (finds t)) t m) {K₀ : String → Option Columns} (job : Job s k clock finds (Store.none.over (finds t)) 0 0 .none K₀ m (making view T q) r St) :
    ∃ (i : Nat) (S : Store), (∀ l e, r = some (l, e) → i ≤ e) ∧ (∀ x u, St x u ↔ x = maker view ∧ u = i) ∧ (∀ x, x ≠ .table T → S x = F x) ∧
      ((∃ rows l e, Making s k clock m q i S (.ok rows) ∧ r = some (l, e) ∧ l (.table T) = some (some (.rows q.shown rows))) ∨
        (r = none ∧ ((∃ e, Making s k clock m q i S (.error e)) ∨ ¬ ∃ x, Making s k clock m q i S x))) := by
  have stopped : ∀ i, r = none → finds i = F := fun i h => hF i fun _ _ h' => by rw [h] at h'; cases h'
  -- the statement itself, from the state the drop leaves
  have last : ∀ (a : Nat) (w : Store) (m' : Memory), a = (maker view).act → m'.tables = [] → m'.saved = none → m'.zone = none → (∀ M, m'.meaning M = m.meaning M) → (∀ x, x ≠ .table T → w x = none) →
      ¬ (w.over F).isView T → (w.over F) (.table T) ≠ some (some .other) → Job s k clock finds (Store.none.over (finds t)) 0 a w K₀ m' [.code (.tables [.create T .replace false q])] r St →
      ∃ (i : Nat) (S : Store), (∀ l e, r = some (l, e) → i ≤ e) ∧ (∀ x u, St x u ↔ x = maker view ∧ u = i) ∧ (∀ x, x ≠ .table T → S x = F x) ∧
        ((∃ rows l e, Making s k clock m q i S (.ok rows) ∧ r = some (l, e) ∧ l (.table T) = some (some (.rows q.shown rows))) ∨
          (r = none ∧ ((∃ e, Making s k clock m q i S (.error e)) ∨ ¬ ∃ x, Making s k clock m q i S x))) := by
    intro a w m' ha ht hs hz hm hw hnv hno rest
    have one : ∀ {j o l}, (Code.tables [.create T .replace false q]).Walk (s.around k clock finds w) j [] m' o l → ∃ i, l = [([], i)] ∧
        let R := Making s k clock m q i (w.over (finds i))
        ((∃ rows, R (.ok rows) ∧ o = .on { m' with tables := [(T, some rows)], now := i }) ∨ (∃ e, R (.error e) ∧ o = .failed (m'.at i)) ∨ ((¬ ∃ x, R x) ∧ o = .unknown)) := by
      intro j o l h
      obtain ⟨i, M, -, el, e, h⟩ := create_walk (W := s.around k clock finds w) (fun i => hg (clock i)) hs h
      have e' : M = { (s.world k).meaning (clock i) (clock i) none with moment := i } := by rw [e, hz]; rfl
      subst e'
      rw [ht, hm, tables_nil] at h
      simp only [Site.around, aged_same hg] at h
      exact ⟨i, el, h⟩
    have off : ∀ x, x ≠ .table T → (w.over F) x = F x := fun x hx => by simp [Store.over, hw x hx]
    have mark : ∀ (i : Nat) (x : Mark) (u : Nat), marks 0 a [([], i)] x u ↔ x = maker view ∧ u = i := fun i x u => by
      obtain ⟨j, b, p⟩ := x
      simp only [marks, List.mem_singleton, Prod.mk.injEq, maker, Mark.mk.injEq] at ha ⊢
      subst ha
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
    cases rest with
    | next g hK hr =>
      obtain ⟨i, rfl, h | h | h⟩ := one g
      · obtain ⟨rows, h1, e⟩ := h
        cases e
        cases hr with
        | done ha hC =>
          obtain ⟨u, hu, rfl⟩ := ages_kept (fun i => hg (clock i)) ha
          have hi : i ≤ u := by simpa [Memory.settled, hs] using hu
          rw [hF i fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2 ▸ hi] at h1
          refine ⟨i, _, fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2 ▸ hi, fun x u => ?_, off, .inl ⟨rows, _, _, h1, rfl, ?_⟩⟩
          · rw [← mark]; simp [Marks.and, Marks.none]
          · obtain ⟨_, -, hK⟩ := hK T
            simp [Store.over, Memory.settled, Memory.at, hs, written, hl, hC hs T _ (columns_made hK)]
      · obtain ⟨_, _, e⟩ := h; cases e
      · cases h.2
    | returned g _ _ _ =>
      obtain ⟨i, -, h | h | h⟩ := one g
      · obtain ⟨_, _, e⟩ := h; cases e
      · obtain ⟨_, _, e⟩ := h; cases e
      · cases h.2
    | stops g h1 h2 =>
      obtain ⟨i, rfl, h⟩ := one g
      rw [stopped i rfl] at h
      rcases h with h | h | h
      · obtain ⟨_, _, e⟩ := h; exact absurd e (h1 _).1
      · obtain ⟨e, h, _⟩ := h; exact ⟨i, _, nofun, mark i, off, .inr ⟨rfl, .inl ⟨e, h⟩⟩⟩
      · exact ⟨i, _, nofun, mark i, off, .inr ⟨rfl, .inr h.1⟩⟩
    | endless g =>
      obtain ⟨i, -, h | h | h⟩ := one (g 0)
      · obtain ⟨_, _, e⟩ := h; cases e
      · obtain ⟨_, _, e⟩ := h; cases e
      · cases h.2
    | clash h1 h2 =>
      obtain ⟨_, h1, hw⟩ := h1
      cases h1
      obtain ⟨_, hm, hw⟩ := hw
      cases List.mem_singleton.1 hm
      rcases hw with hw | ⟨_, hw⟩
      · cases List.mem_singleton.1 hw
        rw [stopped _ rfl] at h2; exact absurd h2 (not_or.2 ⟨hnv, hno⟩)
      · cases hw
    | «open» g => rw [hs] at g; cases g
  cases view with
  | false => exact last 0 _ m rfl hb.tables hb.saved hb.zone (fun _ => rfl) (fun _ _ => rfl) (fun h => nomatch hv.1 h) hot job
  | true =>
    have h' : Job s k clock finds (Store.none.over (finds t)) 0 0 .none K₀ m (.drop true T :: [.code (.tables [.create T .replace false q])]) r St := job
    cases h' with
    | @drop _ _ _ C _ _ _ _ _ _ _ h1 h2 hC h3 h4 =>
      obtain ⟨u, -, rfl⟩ := ages_kept (fun i => hg (clock i)) h2
      refine last 1 _ { m.at u with tables := (m.at u).tables.filter fun x => !lasting x.1 } rfl (by simp [Memory.at, hb.tables]) hb.saved hb.zone (fun _ => rfl) (fun x hx => ?_) ?_ ?_ h4
      · show ((written C m.tables).over Store.none).put _ _ x = none
        rw [hb.tables, written_nil]; exact ite_eq_right hx
      · rintro ⟨q', e⟩
        have : ((((written C (m.at u).tables).over Store.none).put (.table T) none).over F) (.table T) = some none := by simp [Store.over, Store.put]
        rw [this] at e; cases e
      · intro e
        have : ((((written C (m.at u).tables).over Store.none).put (.table T) none).over F) (.table T) = some none := by simp [Store.over, Store.put]
        rw [this] at e; cases e
    | other h1 h2 h3 =>
      rw [hb.tables, written_nil, none_over, stopped _ rfl] at h3
      exact absurd (hv.2 rfl) h3
    | «open» g => rw [hb.saved] at g; cases g

/-- 意味: 1 つのノードの、テーブルを作り直す文が、始まってからしたこと。`c` はノードの記録、`i` は文の番号。

* 文は、時刻 `c.clock i` に、周りの内容 `S` の上で行われ、書き込んだ行がノードの残すテーブルになって、ノードは終わる
* そうでなければ、エラーになったか、意味がどの結果も許さず、ノードは止まる -/
def Remade (s : Site) (T : String) (q : Stmt) (c : Course) (m : Memory) (i : Nat) (S : Store) : Prop :=
  (∃ rows l e, Making s T c.clock m q i S (.ok rows) ∧ c.fate = .ended e l ∧ l (.table T) = some (some (.rows q.shown rows))) ∨
    (c.fate = .stopped ∧ ((∃ e, Making s T c.clock m q i S (.error e)) ∨ ¬ ∃ x, Making s T c.clock m q i S x))

theorem unfaded {s : Site} (hg : ∀ j x r, ¬ s.gone j x r) {r : Record} {u : Nat} {x : Key} {h : Option (Option Thing)} (hh : r.Holds s u x h) : r.Last s.start u x h := by
  obtain ⟨h0, h1, rfl | ⟨_, _, l, l', -, rfl, rfl, h2⟩⟩ := hh
  · exact h1
  · rw [h2.same fun _ _ ⟨_, _, h⟩ => hg _ _ _ h]; exact h1

/-- 意味: ノード `n` の送るものが、自分のテーブルを問い合わせ `q` から作り直すジョブ 1 つであること。実行の前に見たものがビューなら、先に、同じジョブの中で、それを消す。 -/
def Node.Anew (look : Look) (n : Node) (q : Stmt) : Prop := ∃ ls, n.sends look = .job ls .done ∧ actsOf ls = some (making (decide (look.object n.name = .view)) n.name q)

theorem Node.Anew.only {look : Look} {n : Node} (h : n.Anew look q) : (n.sends look).Only (.code (.tables [.create n.name .replace false q])) := by
  obtain ⟨ls, h1, h2⟩ := h
  intro js hj
  rw [h1] at hj
  cases hj with
  | job hj =>
    cases hj
    refine ⟨_, by simpa using h2, ?_⟩
    unfold making; split <;> rfl

/-- 題名: 1 つのテーブルを作り直すノードだけの、どの実行でも、そのノードは始まり、文が書き込んだ行を残して終わるか、文がエラーになるか、文の意味がどの結果も許さない

**Every run of one node that makes its table anew.** Nothing is supposed of the outcome. The record says of exactly one statement when it stood.

変数:
* `s` — 実行の周り
* `look` — ツールが実行の前に見たもの
* `n` — ノード
* `r` — 実行の記録
* `q` — テーブルを作り直す問い合わせ -/
theorem one_remade {s : Site} {look : Look} {n : Node} {r : Record} (hg : ∀ j x r, ¬ s.gone j x r) (hr : IsRun s look [n] r) (hl : lasting n.name = true)
    (hs : n.Anew look q) (hv : s.start.isView n.name ↔ look.object n.name = .view) (hot : s.start (.table n.name) ≠ some (some .other)) :
    ∃ c i, r n.name = some c ∧ c.begins ≤ c.clock i ∧ (∀ e l, c.fate = .ended e l → c.clock i < e) ∧ (∀ x u, c.stood x u ↔ x = maker (decide (look.object n.name = .view)) ∧ u = i) ∧
      ∃ (m : Memory) (S : Store), m.vars = [] ∧ (∀ x d, m.funs.lookup x = some d ↔ s.start (.function x) = some (some (.function d))) ∧ (∀ x, x ≠ .table n.name → S x = s.start x) ∧ Remade s n.name q c m i S := by
  have hn : n ∈ [n] := List.mem_singleton.2 rfl
  have began : ∃ c, r n.name = some c ∧ c.fate ≠ .underway := by
    by_cases h : r.Stopped n.name
    · obtain ⟨c, h1, h2⟩ := h; exact ⟨c, h1, by rw [h2]; exact nofun⟩
    · obtain ⟨c, e, l, h1, h2⟩ := hr.whole (fun m hm => List.mem_singleton.1 hm ▸ h) n hn
      exact ⟨c, h1, by rw [h2]; exact nofun⟩
  obtain ⟨c, hc, hf⟩ := began
  have o := hr.each n hn c hc
  -- until the node has ended, everything is as it was
  have finds : ∀ i, (∀ e l, c.fate = .ended e l → c.clock i < e) → c.finds i = s.start := by
    intro i hi
    funext x
    rcases o.sees i x with h | ⟨m, hm, hne, -⟩
    · replace h := unfaded hg h
      rcases h with ⟨k, e, t, ⟨c', l, h1, h2, h3, -⟩, -⟩ | ⟨-, h⟩
      · obtain ⟨m, hm, e1⟩ := hr.named k c' h1
        rw [← e1, List.mem_singleton.1 hm, hc] at h1
        cases h1
        exact absurd h3 (Nat.not_le.2 (hi _ _ h2))
      · exact h
    · exact absurd (congrArg Node.name (List.mem_singleton.1 hm)) hne
  have go : ∀ r', n.Did s look c r' → (∀ i, (∀ l e, r' = some (l, e) → i ≤ e) → c.finds i = s.start) → ∃ (i : Nat) (m : Memory) (S : Store), (∀ l e, r' = some (l, e) → i ≤ e) ∧
      (∀ x u, c.stood x u ↔ x = maker (decide (look.object n.name = .view)) ∧ u = i) ∧ m.vars = [] ∧
      (∀ x d, m.funs.lookup x = some d ↔ s.start (.function x) = some (some (.function d))) ∧ (∀ x, x ≠ .table n.name → S x = s.start x) ∧
      ((∃ rows l e, Making s n.name c.clock m q i S (.ok rows) ∧ r' = some (l, e) ∧ l (.table n.name) = some (some (.rows q.shown rows))) ∨
        (r' = none ∧ ((∃ e, Making s n.name c.clock m q i S (.error e)) ∨ ¬ ∃ x, Making s n.name c.clock m q i S x))) := by
    intro r' h hF
    unfold Node.Did at h
    obtain ⟨ls, hs, ha⟩ := hs
    rw [hs] at h
    obtain ⟨m, j, St, h1, h2, rfl, hSt⟩ : ∃ (m : Memory) (j : Option (Store × Nat)) (St : Marks), Begins (Store.none.over (c.finds 0)) 0 m ∧
        Job s n.name c.clock c.finds (Store.none.over (c.finds 0)) 0 0 .none (fun _ => none) m (making (decide (look.object n.name = .view)) n.name q) j St ∧ r' = j ∧ ∀ x u, c.stood x u ↔ St x u := by
      generalize c.stood = St at h
      cases h with
      | cons h0 h1 h2 h3 => cases ha.symm.trans h0; cases h3; exact ⟨_, _, _, h1, h2, rfl, fun _ _ => by simp [Marks.and, Marks.none]⟩
      | stops h0 h1 h2 => cases ha.symm.trans h0; exact ⟨_, _, _, h1, h2, rfl, fun _ _ => .rfl⟩
      | mute h0 => cases ha.symm.trans h0
    obtain ⟨i, S, h3, h4, h5, h6⟩ := making_job (F := s.start) hg hF hl (by rw [hv]; simp) hot h1 h2
    refine ⟨i, m, S, h3, fun x u => (hSt x u).trans (h4 x u), h1.vars, fun x d => ?_, h5, h6⟩
    rw [h1.funs, none_over, hF 0 fun _ _ _ => Nat.zero_le _]
  have did := o.did
  have from_ : ∀ i, c.begins ≤ c.clock i := fun i => Nat.le_trans o.from_ (o.forward 0 i (Nat.zero_le _))
  cases e : c.fate with
  | underway => exact absurd e hf
  | stopped =>
    rw [e] at did
    obtain ⟨i, m, S, -, h0, h1, h2, h3, h | h⟩ := go _ did fun i _ => finds i fun _ _ h => by rw [e] at h; cases h
    · obtain ⟨_, _, _, _, h, _⟩ := h; cases h
    · exact ⟨c, i, hc, from_ i, fun _ _ h => (by rw [e] at h; cases h), h0, m, S, h1, h2, h3, .inr ⟨e, h.2⟩⟩
  | ended u l =>
    rw [e] at did
    obtain ⟨j, did, hj⟩ := did
    have before : ∀ i, i ≤ j → ∀ e' l', c.fate = .ended e' l' → c.clock i < e' := fun i hi e' l' h => by
      rw [e] at h; cases h; exact Nat.lt_of_le_of_lt (o.forward _ _ hi) hj
    obtain ⟨i, m, S, hi, h0, h1, h2, h3, h | h⟩ := go _ did fun i hi => finds i (before i (hi _ _ rfl))
    · obtain ⟨rows, l', _, h4, h5, h6⟩ := h
      cases h5
      exact ⟨c, i, hc, from_ i, before i (hi _ _ rfl), h0, m, S, h1, h2, h3, .inl ⟨rows, l, u, h4, e, h6⟩⟩
    · cases h.1

end Flowtract.Whole
