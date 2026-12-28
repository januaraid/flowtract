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
open GoogleSql.Tree.Reference (Code World Outcome Memory answered told wrote)

/-- 意味: テーブル `T` を、問い合わせ `q` から作り直すジョブ。`view` が真なら、先に、その名前のビューを消す。 -/
def making (view : Bool) (T : String) (q : Stmt) : List Act := (if view then [.drop true T] else []) ++ [.code (.tables [.create T .replace false q])]

variable {W : World} {T : String} {q : Stmt} {m : Memory} {n : Nat} {o : Outcome}

/-- One statement that makes a table anew. -/
theorem create_run (hs : m.saved = none) (h : (Code.tables [.create T .replace false q]).Run W n m o) : ∃ i M, m.now ≤ i ∧ M = W.meaning i i m.zone ∧
    ((∃ rows, Put q.types (Stmt.Ev (m.meaning M) (m.tables.tables (W.before m.tables M)) q) (.ok rows) ∧ o = .on { m with tables := (T, some rows) :: m.tables, now := i }) ∨
      (∃ e, Put q.types (Stmt.Ev (m.meaning M) (m.tables.tables (W.before m.tables M)) q) (.error e) ∧ o = .failed (m.at i)) ∨
      (¬ ∃ r, Put q.types (Stmt.Ev (m.meaning M) (m.tables.tables (W.before m.tables M)) q) r) ∧ o = .unknown) := by
  have key : W.During m (fun m M => answered (W.Steps M m [.create T .replace false q] m.tables) fun r o => o = wrote m r) o := by
    cases n <;> exact h.elim (fun h => by rw [hs] at h; cases h.1) (·.2)
  obtain ⟨i, M, hi, hM, ha⟩ := key
  have hM' : M = W.meaning i i m.zone := by
    have : M = W.meaning ((m.at i).saved.elim (m.at i).now (·.time)) (m.at i).now (m.at i).zone := hM
    rw [this]; simp [Memory.at, hs]
  refine ⟨i, M, hi, hM', ?_⟩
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

theorem written_nil (w : Store) : (written []).over w = w := by
  funext x
  cases x with
  | table n =>
    show ((if lasting n = true then _ else none : Option (Option Thing))).or _ = _
    split <;> rfl
  | function | procedure => rfl

theorem none_over (s : Store) : Store.none.over s = s := rfl

/-- **The job of a node that makes one table anew.** `S` is what the statement finds, but for the name of the table itself.

意味: テーブルを作り直すジョブの結果。文は、記録の述べる時刻と内容で、1 度だけ行われ、行を書き込んで、それがノードの残すテーブルになるか、エラーになるか、意味がどの結果も許さない。 -/
theorem making_job {s : Site} {k : String} {clock : Nat → Nat} {finds : Nat → Store} {view : Bool} {t : Nat} {r : Option (Store × Nat)}
    (hc : ∀ i, clock i = clock 0 ∧ finds i = finds 0) (hl : lasting T = true) (hv : (finds 0).isView T ↔ view = true)
    (hb : Begins (Store.none.over (finds t)) t m) (job : Job s k clock finds (Store.none.over (finds t)) .none m (making view T q) r) :
    ∃ (i : Nat) (S : Store), (∀ x, x ≠ .table T → S x = finds 0 x) ∧
      let M : Meaning := { (s.world k).meaning (clock 0) (clock 0) none with moment := i }
      let R := Put q.types (Stmt.Ev (m.meaning M) (Sees (s.outer (clock 0)) S [] M) q)
      (∃ rows l e, R (.ok rows) ∧ r = some (l, e) ∧ l (.table T) = some (some (.rows rows))) ∨ (r = none ∧ ((∃ e, R (.error e)) ∨ ¬ ∃ x, R x)) := by
  -- the statement itself, from the state the drop leaves
  have last : ∀ (w : Store) (m' : Memory), m'.tables = [] → m'.saved = none → m'.zone = none → (∀ M, m'.meaning M = m.meaning M) → (∀ x, x ≠ .table T → w x = none) →
      ¬ (w.over (finds 0)).isView T → Job s k clock finds (Store.none.over (finds t)) w m' [.code (.tables [.create T .replace false q])] r →
      ∃ (i : Nat) (S : Store), (∀ x, x ≠ .table T → S x = finds 0 x) ∧
        let M : Meaning := { (s.world k).meaning (clock 0) (clock 0) none with moment := i }
        let R := Put q.types (Stmt.Ev (m.meaning M) (Sees (s.outer (clock 0)) S [] M) q)
        (∃ rows l e, R (.ok rows) ∧ r = some (l, e) ∧ l (.table T) = some (some (.rows rows))) ∨ (r = none ∧ ((∃ e, R (.error e)) ∨ ¬ ∃ x, R x)) := by
    intro w m' ht hs hz hm hw hnv rest
    have one : ∀ {j o}, (Code.tables [.create T .replace false q]).Run (s.around k clock finds w) j m' o → ∃ i,
        let M : Meaning := { (s.world k).meaning (clock 0) (clock 0) none with moment := i }
        let R := Put q.types (Stmt.Ev (m.meaning M) (Sees (s.outer (clock 0)) (w.over (finds 0)) [] M) q)
        (∃ rows, R (.ok rows) ∧ o = .on { m' with tables := [(T, some rows)], now := i }) ∨ (∃ e, R (.error e) ∧ o = .failed (m'.at i)) ∨ ((¬ ∃ x, R x) ∧ o = .unknown) := by
      intro j o h
      obtain ⟨i, M, -, e, h⟩ := create_run hs h
      have e' : M = { (s.world k).meaning (clock 0) (clock 0) none with moment := i } := by
        rw [e, hz]; show { (s.world k).meaning (clock i) (clock i) none with moment := i } = _; rw [(hc i).1]
      have b : (s.around k clock finds w).before m'.tables M = Sees (s.outer (clock 0)) (w.over (finds 0)) [] M := by
        rw [ht]; show Sees (s.outer (clock M.moment)) (w.over (finds M.moment)) [] M = _
        rw [(hc _).1, (hc _).2]
      rw [b, ht, hm M, tables_nil] at h
      subst e'
      exact ⟨i, h⟩
    have off : ∀ x, x ≠ .table T → (w.over (finds 0)) x = finds 0 x := fun x hx => by simp [Store.over, hw x hx]
    cases rest with
    | next g hr =>
      obtain ⟨i, h | h | h⟩ := one g
      · obtain ⟨rows, h1, e⟩ := h
        cases e
        cases hr
        refine ⟨i, _, off, .inl ⟨rows, _, _, h1, rfl, ?_⟩⟩
        simp [Store.over, Memory.settled, hs, written, hl]
      · obtain ⟨_, _, e⟩ := h; cases e
      · cases h.2
    | returned g =>
      obtain ⟨i, h | h | h⟩ := one g
      · obtain ⟨_, _, e⟩ := h; cases e
      · obtain ⟨_, _, e⟩ := h; cases e
      · cases h.2
    | stops g h1 h2 =>
      obtain ⟨i, h | h | h⟩ := one g
      · obtain ⟨_, _, e⟩ := h; exact absurd e (h1 _).1
      · obtain ⟨e, h, _⟩ := h; exact ⟨i, _, off, .inr ⟨rfl, .inl ⟨e, h⟩⟩⟩
      · exact ⟨i, _, off, .inr ⟨rfl, .inr h.1⟩⟩
    | endless g =>
      obtain ⟨i, h | h | h⟩ := one (g 0)
      · obtain ⟨_, _, e⟩ := h; cases e
      · obtain ⟨_, _, e⟩ := h; cases e
      · cases h.2
    | clash h1 h2 =>
      cases h1 with
      | tables hm hw =>
        cases List.mem_singleton.1 hm
        rcases hw with hw | ⟨_, hw⟩
        · cases List.mem_singleton.1 hw
          rw [(hc _).2] at h2; exact absurd h2 hnv
        · cases hw
    | «open» g => rw [hs] at g; cases g
  cases view with
  | false => exact last _ m hb.tables hb.saved hb.zone (fun _ => rfl) (fun _ _ => rfl) (fun h => nomatch hv.1 h) job
  | true =>
    have h' : Job s k clock finds (Store.none.over (finds t)) .none m (.drop true T :: [.code (.tables [.create T .replace false q])]) r := job
    have clear : ∀ i, (((written m.tables).over Store.none).over (finds i)) = finds 0 := fun i => by rw [hb.tables, written_nil, none_over, (hc i).2]
    cases h' with
    | drop h1 h2 h3 h4 =>
      refine last _ { m with tables := m.tables.filter fun x => !lasting x.1, now := _ } (by simp [hb.tables]) hb.saved hb.zone (fun _ => rfl) (fun x hx => ?_) ?_ h4
      · rw [hb.tables, written_nil]; exact ite_eq_right hx
      · rintro ⟨q', e⟩
        have : ((((written m.tables).over Store.none).put (.table T) none).over (finds 0)) (.table T) = some none := by simp [Store.over, Store.put]
        rw [this] at e; cases e
    | other h1 h2 h3 =>
      rw [clear] at h3
      exact absurd (hv.2 rfl) h3
    | «open» g => rw [hb.saved] at g; cases g

/-- 意味: 1 つのノードの、テーブルを作り直す文が、始まってからしたこと。`s0` は始まりの倉庫、`c` はノードの記録。

* 文は、時刻 `c.clock 0` に、周りの内容の上で行われ、書き込んだ行がノードの残すテーブルになって、ノードは終わる
* そうでなければ、エラーになったか、意味がどの結果も許さず、ノードは止まる -/
def Remade (s : Site) (T : String) (q : Stmt) (c : Course) (m : Memory) (i : Nat) (S : Store) : Prop :=
  let M : Meaning := { (s.world T).meaning (c.clock 0) (c.clock 0) none with moment := i }
  let R := Put q.types (Stmt.Ev (m.meaning M) (Sees (s.outer (c.clock 0)) S [] M) q)
  (∃ rows l e, R (.ok rows) ∧ c.fate = .ended e l ∧ l (.table T) = some (some (.rows rows))) ∨ (c.fate = .stopped ∧ ((∃ e, R (.error e)) ∨ ¬ ∃ x, R x))

theorem making_once {view : Bool} : Once [making view T q] := .inl ⟨.create T .replace false q, by cases view <;> rfl⟩

/-- 題名: 1 つのテーブルを作り直すノードだけの、どの実行でも、そのノードは始まり、文が書き込んだ行を残して終わるか、文がエラーになるか、文の意味がどの結果も許さない

**Every run of one node that makes its table anew.** Nothing is supposed of the outcome.

変数:
* `s` — 実行の周り
* `look` — ツールが実行の前に見たもの
* `n` — ノード
* `r` — 実行の記録
* `q` — テーブルを作り直す問い合わせ -/
theorem one_remade {s : Site} {look : Look} {n : Node} {r : Record} (hr : IsRun s look [n] r) (hl : lasting n.name = true)
    (hs : n.sends look = some [making (decide (look.object n.name = .view)) n.name q]) (hv : s.start.isView n.name ↔ look.object n.name = .view) :
    ∃ c, r n.name = some c ∧ c.begins ≤ c.clock 0 ∧ (∀ e l, c.fate = .ended e l → c.clock 0 < e) ∧ ∃ (m : Memory) (i : Nat) (S : Store), m.vars = [] ∧
      (∀ x d, m.funs.lookup x = some d ↔ s.start (.function x) = some (some (.function d))) ∧ (∀ x, x ≠ .table n.name → S x = s.start x) ∧ Remade s n.name q c m i S := by
  have hn : n ∈ [n] := List.mem_singleton.2 rfl
  have began : ∃ c, r n.name = some c ∧ c.fate ≠ .underway := by
    by_cases h : r.Stopped n.name
    · obtain ⟨c, h1, h2⟩ := h; exact ⟨c, h1, by rw [h2]; exact nofun⟩
    · obtain ⟨c, e, l, h1, h2⟩ := hr.whole (fun m hm => List.mem_singleton.1 hm ▸ h) n hn
      exact ⟨c, h1, by rw [h2]; exact nofun⟩
  obtain ⟨c, hc, hf⟩ := began
  have o := hr.each n hn c hc
  have still := o.still _ hs making_once
  have after : ∀ e l, c.fate = .ended e l → c.clock 0 < e := fun e l h => by
    have := o.did; rw [h] at this; obtain ⟨i, -, h⟩ := this; rw [(still i).1] at h; exact h
  have finds : ∀ x, c.finds 0 x = s.start x := by
    intro x
    rcases o.sees 0 x with h | ⟨m, hm, hne, -⟩
    · rcases h with ⟨k, e, t, ⟨c', l, h1, h2, h3, -⟩, -⟩ | ⟨-, h⟩
      · obtain ⟨m, hm, e1⟩ := hr.named k c' h1
        rw [← e1, List.mem_singleton.1 hm, hc] at h1
        cases h1
        exact absurd h3 (Nat.not_le.2 (after _ _ h2))
      · exact h
    · exact absurd (congrArg Node.name (List.mem_singleton.1 hm)) hne
  have shown : c.finds 0 = s.start := funext finds
  have job : ∀ r', Jobs s n.name c.clock c.finds .none 0 [making (decide (look.object n.name = .view)) n.name q] r' → ∃ (m : Memory) (j : Option (Store × Nat)),
      Begins (Store.none.over (c.finds 0)) 0 m ∧ Job s n.name c.clock c.finds (Store.none.over (c.finds 0)) .none m (making (decide (look.object n.name = .view)) n.name q) j ∧ r' = j := by
    intro r' h
    cases h with
    | cons h1 h2 h3 => cases h3; exact ⟨_, _, h1, h2, rfl⟩
    | stops h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
  have go : ∀ r', n.Did s look c r' → ∃ (m : Memory) (i : Nat) (S : Store), m.vars = [] ∧
      (∀ x d, m.funs.lookup x = some d ↔ s.start (.function x) = some (some (.function d))) ∧ (∀ x, x ≠ .table n.name → S x = s.start x) ∧
      let M : Meaning := { (s.world n.name).meaning (c.clock 0) (c.clock 0) none with moment := i }
      let R := Put q.types (Stmt.Ev (m.meaning M) (Sees (s.outer (c.clock 0)) S [] M) q)
      (∃ rows l e, R (.ok rows) ∧ r' = some (l, e) ∧ l (.table n.name) = some (some (.rows rows))) ∨ (r' = none ∧ ((∃ e, R (.error e)) ∨ ¬ ∃ x, R x)) := by
    intro r' h
    unfold Node.Did at h
    rw [hs] at h
    obtain ⟨m, j, h1, h2, rfl⟩ := job _ h
    obtain ⟨i, S, h3, h4⟩ := making_job still hl (by rw [shown, hv]; simp) h1 h2
    refine ⟨m, i, S, h1.vars, fun x d => ?_, fun x hx => by rw [h3 x hx, finds], h4⟩
    rw [h1.funs, none_over, finds]
  refine ⟨c, hc, o.from_, after, ?_⟩
  have did := o.did
  cases e : c.fate with
  | underway => exact absurd e hf
  | stopped =>
    rw [e] at did
    obtain ⟨m, i, S, h1, h2, h3, h | h⟩ := go _ did
    · obtain ⟨_, _, _, _, h, _⟩ := h; cases h
    · exact ⟨m, i, S, h1, h2, h3, .inr ⟨e, h.2⟩⟩
  | ended u l =>
    rw [e] at did
    obtain ⟨j, did, -⟩ := did
    obtain ⟨m, i, S, h1, h2, h3, h | h⟩ := go _ did
    · obtain ⟨rows, l', _, h4, h5, h6⟩ := h
      cases h5
      exact ⟨m, i, S, h1, h2, h3, .inl ⟨rows, l, u, h4, e, h6⟩⟩
    · cases h.1

end Flowtract.Whole
