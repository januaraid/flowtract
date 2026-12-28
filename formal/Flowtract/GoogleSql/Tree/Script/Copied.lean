import Flowtract.GoogleSql.Tree.Script.Both
import Flowtract.GoogleSql.Tree.Script.Placed
import Flowtract.GoogleSql.Tree.Script.Shared

/-!
# Flowtract.GoogleSql.Tree.Script.Copied — a whole script on tables that others change meanwhile

`onCopies` lets each statement that changes a table somebody else writes too work on a copy. Here a run of the statements as they were read
(`Script.Among`) is compared with the run of what was written: the first finds the shared table at every statement as it is outside at that moment,
and what a statement of it does to that table is not kept, because the next one finds what the others left. Rows that go by age are in it as well.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-! ## One statement on the copy -/

theorem Command.renamed_twice {p : String → Bool} {σ τ : String → String} {c : Command} (h : c.only p = true) : (c.rename σ).rename τ = c.rename (τ ∘ σ) := by
  have hb : ∀ hd n a is, p n = true → ((Swap.names σ).scan hd n a is).rename (Swap.names τ) = (Swap.names (τ ∘ σ)).scan hd n a is := by
    intro hd n a is _; simp only [Swap.names_scan, Scan.rename, Function.comp]
  have q : ∀ {s : Stmt}, s.scan.only p = true → (s.rename σ).rename τ = s.rename (τ ∘ σ) := fun {s} h =>
    congrArg (fun x => { s with scan := x }) (Scan.rename_twice hb (Swap.names_over σ) (Swap.names_lone σ) rfl rfl s.scan h)
  induction c with
  | dml t d =>
    simp only [Command.only, Bool.and_eq_true] at h
    have : (d.rename σ).rename τ = d.rename (τ ∘ σ) := Dml.swap_twice hb (Swap.names_over σ) (Swap.names_lone σ) rfl rfl h.2
    simp only [Command.rename, this]; rfl
  | create n m p q0 => exact congrArg _ (q h)
  | set ns q0 =>
    simp only [Command.rename, List.map_map]
    exact congrArg _ (q h)
  | assert q0 => exact congrArg _ (q h)
  | query b q0 => exact congrArg _ (q h)
  | empty | drop => rfl
  | gated f c ih =>
    simp only [Command.only, Bool.and_eq_true] at h
    exact congrArg _ (ih h.1.2)

theorem Command.itself_only {p : String → Bool} {c : Command} (h : c.only p = true) : ∀ m ∈ c.itself, p m = true := by
  induction c with
  | dml t d => intro m hm; cases List.mem_singleton.1 hm; exact (Bool.and_eq_true_iff.1 h).1
  | gated f c ih =>
    simp only [Command.only, Bool.and_eq_true, List.all_eq_true] at h
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1.1
    · rcases List.mem_append.1 hm with hm | hm
      · exact ih h.1.2 m hm
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm; exact h.2 t ht
  | _ => intro m hm; cases hm

/-- 意味: 走査で行が欠けていてもよいテーブルの並び `ess` で、テーブル `w` の写しが、`w` と同じに挙がっていること。 -/
def Mirrors (ess : List (List Fading)) (w : String) : Prop :=
  ess.flatten.filter (·.table = copyName w) = (ess.flatten.filter (·.table = w)).map fun f => { f with table := copyName w }

theorem Mirrors.find {ess : List (List Fading)} {w : String} (h : Mirrors ess w) :
    ess.flatten.find? (·.table = copyName w) = (ess.flatten.find? (·.table = w)).map fun f => { f with table := copyName w } := by
  rw [← List.head?_filter, h, List.head?_map, List.head?_filter]

theorem Mirrors.mem {ess : List (List Fading)} {w : String} (h : Mirrors ess w) {g : Fading} (hg : g ∈ ess.flatten) (e : g.table = copyName w) :
    ∃ f ∈ ess.flatten, f.table = w ∧ g = { f with table := copyName w } := by
  have : g ∈ ess.flatten.filter (·.table = copyName w) := List.mem_filter.2 ⟨hg, by simpa using e⟩
  rw [h] at this
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 this
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
  exact ⟨f, h1, by simpa using h2, rfl⟩

section
variable {M : Meaning} {now : Int} {ess : List (List Fading)} {T T'' : Tables} {w : String} {c : Command}

theorem Command.Worn.copied {res} (h : c.Worn M now ess T res) (hw : w ≠ Core.workName) (hn : copyName w ≠ Core.workName) (hm : Mirrors ess w)
    (hc : ∀ r, T w r ↔ T'' (copyName w) r) {q : String → Bool} (hk : q Core.workName = true)
    (ho : ∀ n, n ≠ w → q n = true → ∀ r, T n r ↔ T'' n r) (hs : c.only q = true) :
    (c.rename (toCopy w)).Worn M now ess T'' res := by
  obtain ⟨p, base, c', T', rfl, h1, h2, h3, h4⟩ := h
  have h5 : c'.only (fun n => p n && q (base n)) = true :=
    Command.rename_both (r := fun n => p n && q (base n)) (fun n h k => Bool.and_eq_true_iff.2 ⟨h, k⟩) h1 hs
  have look : ∀ {n}, q (base n) = true → ∀ r, T (base n) r ↔ T'' (toCopy w (base n)) r := by
    intro n hb r
    unfold toCopy
    split
    · rename_i e; rw [e]; exact hc r
    · rename_i e; exact ho _ e hb r
  refine ⟨_, toCopy w ∘ base, c', T', Command.renamed_twice h1, h5, ⟨fun n hp r hr => ?_, fun n hp g hg e t ht => ?_, fun r hr => ?_, fun n hp => ?_, h2.whole⟩, fun m hm r hr => ?_, h4⟩
  · simp only [Bool.and_eq_true] at hp
    have h6 := h2.tables n hp.1 r hr
    by_cases e : base n = w
    · have e' : (toCopy w ∘ base) n = copyName w := by simp only [Function.comp, toCopy, e, ite_true]
      rw [e] at h6
      rw [e', hm.find]
      cases h7 : ess.flatten.find? (·.table = w) with
      | none => rw [h7] at h6; exact (hc r).1 h6
      | some f =>
        rw [h7] at h6
        cases r with
        | error _ => exact (hc _).1 h6
        | ok t' =>
          obtain ⟨t, h8, h9, h10⟩ := h6
          refine ⟨t, (hc _).1 h8, fun g hg e => ?_, h10⟩
          obtain ⟨f', hf', e1, rfl⟩ := hm.mem hg e
          exact h9 f' hf' e1
    · have e' : (toCopy w ∘ base) n = base n := by simp only [Function.comp, toCopy, ite_eq_right e]
      rw [e']
      have h7 := look hp.2
      rw [show toCopy w (base n) = base n from e'] at h7
      cases h8 : ess.flatten.find? (·.table = base n) with
      | none => rw [h8] at h6; exact (h7 r).1 h6
      | some f =>
        rw [h8] at h6
        cases r with
        | error _ => exact (h7 _).1 h6
        | ok t' => obtain ⟨t, h9, h10⟩ := h6; exact ⟨t, (h7 _).1 h9, h10⟩
  · simp only [Bool.and_eq_true] at hp
    have h6 := (look hp.2 _).2 ht
    by_cases e1 : base n = w
    · have e' : (toCopy w ∘ base) n = copyName w := by simp only [Function.comp, toCopy, e1, ite_true]
      obtain ⟨f', hf', e2, rfl⟩ := hm.mem hg (e.trans e')
      exact h2.full n hp.1 f' hf' (e2.trans e1.symm) t h6
    · have e' : (toCopy w ∘ base) n = base n := by simp only [Function.comp, toCopy, ite_eq_right e1]
      exact h2.full n hp.1 g hg (e.trans e') t h6
  · exact (ho _ hw.symm hk r).1 (h2.work r hr)
  · simp only [Bool.and_eq_true] at hp
    rw [← h2.apart n hp.1]
    simp only [Function.comp, toCopy]
    split
    · rename_i e; rw [e]; exact ⟨fun h => absurd h hn, fun h => absurd h hw⟩
    · exact .rfl
  · have := Command.itself_only h5 m hm
    simp only [Bool.and_eq_true] at this
    exact (look this.2 r).1 (h3 m hm r hr)

/-- Tables that a statement does not read do not matter to it. -/
theorem Command.Worn.alike {res} (h : c.Worn M now ess T res) {q : String → Bool} (hk : q Core.workName = true) (ho : ∀ n, q n = true → ∀ r, T n r ↔ T'' n r)
    (hs : c.only q = true) : c.Worn M now ess T'' res := by
  obtain ⟨p, base, c', T', rfl, h1, h2, h3, h4⟩ := h
  have h5 : c'.only (fun n => p n && q (base n)) = true :=
    Command.rename_both (r := fun n => p n && q (base n)) (fun n h k => Bool.and_eq_true_iff.2 ⟨h, k⟩) h1 hs
  refine ⟨_, base, c', T', rfl, h5, ⟨fun n hp r hr => ?_, fun n hp g hg e t ht => ?_, fun r hr => (ho _ hk r).1 (h2.work r hr), fun n hp => ?_, h2.whole⟩, fun m hm r hr => ?_, h4⟩
  · simp only [Bool.and_eq_true] at hp
    have h6 := h2.tables n hp.1 r hr
    have h7 := ho _ hp.2
    cases h8 : ess.flatten.find? (·.table = base n) with
    | none => rw [h8] at h6; exact (h7 r).1 h6
    | some f =>
      rw [h8] at h6
      cases r with
      | error _ => exact (h7 _).1 h6
      | ok t' => obtain ⟨t, h9, h10⟩ := h6; exact ⟨t, (h7 _).1 h9, h10⟩
  · simp only [Bool.and_eq_true] at hp
    exact h2.full n hp.1 g hg e t ((ho _ hp.2 _).2 ht)
  · simp only [Bool.and_eq_true] at hp
    exact h2.apart n hp.1
  · have := Command.itself_only h5 m hm
    simp only [Bool.and_eq_true] at this
    exact (ho _ this.2 r).1 (h3 m hm r hr)
end

/-! ## The copy is made -/

/-- 意味: テーブルの内容 `C` が、行 `rows` の 1 つだけで、行が、列の型 `ts` のテーブルに書き込んだとおりのものであること。 -/
structure Held (ts : List SqlType) (C : Except Err (List Stored) → Prop) (rows : List (List Value)) : Prop where
  only : ∀ r, C r ↔ r = .ok (rows.map store)
  typed : ∀ u ∈ rows, u.length = ts.length ∧ Core.Row.write u ts = some u

theorem Target.all_held {M : Meaning} {T : Tables} {t : Target} {rows : List (List Value)} (ht : t.Sound) (h : Held t.types (T t.name) rows) :
    Put t.all.types (Stmt.Ev M T t.all) (.ok rows) := by
  have e1 : t.all.types = t.types := by simp only [Target.all, Stmt.types, Target.types, List.filterMap_map]; rfl
  have hlen : ∀ u ∈ rows, u.length = t.cols.length := fun u hu => (h.typed u hu).1.trans (allKept_types ht.types)
  have hids : Head.ids ⟨t.cols, false, []⟩ = t.ids := ht.types.ids
  rw [e1]
  refine put_ok.2 ⟨rows, .rows (l := rows.map (Asn.of t.ids)) ?_ ?_ (.refl _), ?_⟩
  · refine .table ((h.only _).2 rfl) (rows := rows) (mapM_back fun u hu => ?_) (by rw [hids])
    rw [table_at ht.types]
    rw [← hlen u hu]; exact store_range
  · have : t.all.output.map (·.2.id) = t.ids := by simp [Target.all, Target.ids, Function.comp_def]
    rw [this]
    exact mapM_back fun u hu => vals_of ht.nodup (by simp [Target.ids, hlen u hu])
  · have := mapM_back (g := id) (f := (Core.Row.write · t.types)) fun u hu => (h.typed u hu).2
    rwa [List.map_id] at this

/-! ## The run in which others change the table -/

/-- 意味: SQL の文 1 つを、時点とともに置いたもの。`moment` は、文がほかの者も書くテーブルを見つける時点の名前。`before` は、その前に消える行、`parts` は、文の一部である計算（`Command.isBeside`）、`main` は、文そのもの。`main.after` は、その後に消える行。 -/
structure Turn where
  moment : String
  before : List Loss
  parts : List Block
  main : Block

/-- 意味: 文が、`ws` のテーブルの行を変えるなら、その対象。 -/
def Turn.shared (ws : List String) (t : Turn) : Option Target := t.main.read.target?.filter fun u => ws.contains u.name

/-- 意味: 文が `ws` のテーブルの行を変えるなら、状態 `st` で、その文のどの計算も、対象の、1 つの同じ内容（`t.moment` の内容）を見つけること。行は、対象の列の型の値で、期限のあるテーブルでは、分割の列に日付か時刻の値を持つ（`Fading.Full`）。 -/
def Turn.Finds (S : String → Tables) (ws : List String) (t : Turn) (st : State) : Prop :=
  ∀ u, t.shared ws = some u → ∃ rows, Held u.types (st.tables (S t.moment) u.name) rows ∧ (∀ b ∈ t.parts ++ [t.main], ∀ r, S b.node u.name r ↔ S t.moment u.name r) ∧
    ∀ f ∈ t.main.within.flatten, f.table = u.name → f.Full (rows.map store)

/-- **A run of the statements as they were read, where others change the tables `ws` meanwhile and rows go by age.** What a statement does to such a
table is not in the state: the next statement finds the table as it is outside then, whatever this one and the others did to it.

意味: 読んだ文を順に行う実行。`ws` のテーブルの行を変える文の結果は、状態に残さない。次の文は、その時点に外に在る内容（`S`）を見つけるので、この文のしたことも、ほかの者のしたことも、その内容の側に入る。`tail` は、最後の文の後に
残る計算で、書かれたスクリプトには無い。 -/
inductive Script.Among (D : Decls) (E : String → Option Bool) (S : String → Tables) (ws : List String) (tail : List Block) : State → List Turn → State × Option Err → Prop
  | done {st res} : Script.Worn D E S st tail res → Script.Among D E S ws tail st [] res
  | next {st : State} {t ts st0 st1 st2 st3 res} : Losses D S st t.before st0 → t.Finds S ws st0 → Script.Worn D E S st0 t.parts (st1, none) → Step.Worn D E S st1 t.main (.ok st2) →
      Losses D S (if (t.shared ws).isSome then st1 else st2) t.main.after st3 → Script.Among D E S ws tail st3 ts res → Script.Among D E S ws tail st (t :: ts) res
  | part {st : State} {t ts st0 st1 e} : Losses D S st t.before st0 → t.Finds S ws st0 → Script.Worn D E S st0 t.parts (st1, some e) → Script.Among D E S ws tail st (t :: ts) (st1, some e)
  | stop {st : State} {t ts st0 st1 e} : Losses D S st t.before st0 → t.Finds S ws st0 → Script.Worn D E S st0 t.parts (st1, none) → Step.Worn D E S st1 t.main (.error e) →
      Script.Among D E S ws tail st (t :: ts) (st1, some e)

/-! ## What is written for it -/

/-- 意味: `ws` のどのテーブルの写しの名前でもないこと。 -/
def noCopy (ws : List String) (n : String) : Bool := ws.all fun w => n != copyName w

/-- 意味: 文が、写しの名前を、読みも、書きも、消しもしないこと。後に消える行も、写しのものでないこと。 -/
structure Block.Plain (ws : List String) (b : Block) : Prop where
  reads : b.read.only (noCopy ws) = true
  writes : ∀ n ∈ b.read.writes, noCopy ws n = true
  makes : ∀ n m p, b.read.creates = some (n, m, p) → noCopy ws n = true
  drops : ∀ n ∈ b.read.dropped, noCopy ws n = true
  loses : ∀ x ∈ b.after, noCopy ws x.table.name = true

/-- 意味: 文の読むテーブルの名前だけを替えたもの。 -/
def Block.renamed (σ : String → String) (b : Block) : Block := { b with read := b.read.rename σ }

/-- 意味: SQL の文 1 つ `t` の代わりに書いたものが、並び `bs` であること。
* `plain` — `ws` のテーブルの行を変えない文は、そのままである。その前に消える行は、前の文の後に置く。
* `copy` — `ws` のテーブルの行を変える文では、まず写しを作り（`k`）、その後に消える行 `t.before` を挟んで、文と、その一部である計算を、写しについて行う。写しを作る計算は、文の見つける内容を見つける。 -/
inductive Turn.Written (ws : List String) (t : Turn) : List Block → Prop
  | plain : t.shared ws = none → t.before = [] → Turn.Written ws t (t.parts ++ [t.main])
  | copy {u k} : t.shared ws = some u → u.Sound → (∀ f ∈ k.within.flatten, f.table ≠ Core.workName) → k.read = .create (copyName u.name) .replace true u.all → k.after = t.before → (∀ f ∈ k.within.flatten, f.table = u.name → f ∈ t.main.within.flatten) → (∀ x ∈ t.before, x.table.name ≠ u.name) →
      k.node = t.moment → (∀ b ∈ t.parts ++ [t.main], Mirrors b.within u.name) →
      Turn.Written ws t (k :: (t.parts ++ [t.main]).map (·.renamed (toCopy u.name)))

/-- 意味: 文の並びの、どの文も、写しの名前を使わず（`Block.Plain`）、文の一部である計算は、何も書かず、後に行を消さず、代わりに書いたものが、並び `bs` をなすこと。 -/
inductive Turns.Written (ws : List String) : List Turn → List Block → Prop
  | nil : Turns.Written ws [] []
  | cons {t ts bs cs} : t.Written ws bs → (∀ b ∈ t.parts ++ [t.main], b.Plain ws) → (∀ b ∈ t.parts, b.read.isBeside = true ∧ b.after = []) →
      (∀ x ∈ t.before, noCopy ws x.table.name = true) → Turns.Written ws ts cs → Turns.Written ws (t :: ts) (bs ++ cs)

/-- 意味: 2 つの状態が、写しのほかでは同じであること。 -/
def SameBut (ws : List String) (st st' : State) : Prop := ∀ n, noCopy ws n = true → st'.lookup n = st.lookup n

section
variable {D : Decls} {E : String → Option Bool} {S : String → Tables} {ws : List String} {st st' : State}

theorem SameBut.tables (h : SameBut ws st st') {T : Tables} {n : String} (hn : noCopy ws n = true) (r) : st.tables T n r ↔ st'.tables T n r := by
  simp only [State.tables, h n hn]

theorem SameBut.has (h : SameBut ws st st') {n : String} (hn : noCopy ws n = true) (p : Bool) : st'.has E n p = st.has E n p := by
  simp only [State.has, h n hn]

theorem SameBut.append (h : SameBut ws st st') (l : State) : SameBut ws (l ++ st) (l ++ st') := by
  intro n hn
  induction l with
  | nil => exact h n hn
  | cons a l ih =>
    obtain ⟨m, c⟩ := a
    show List.lookup n ((m, c) :: (l ++ st')) = List.lookup n ((m, c) :: (l ++ st))
    rw [List.lookup_cons, List.lookup_cons, ih]

theorem SameBut.copy (h : SameBut ws st st') {w : String} (hw : w ∈ ws) (c) : SameBut ws st ((copyName w, c) :: st') := by
  intro n hn
  have : n ≠ copyName w := by simpa using List.all_eq_true.1 hn w hw
  rw [List.lookup_cons, beq_eq_false_iff_ne.2 this]
  exact h n hn

theorem Loss.Leaves.alike {T T'' : Tables} {x : Loss} {rows} (h : x.Leaves D T rows) (ho : ∀ r, T x.table.name r ↔ T'' x.table.name r) : x.Leaves D T'' rows := by
  obtain ⟨ts, ks, h1, h2⟩ := h
  refine ⟨ts, ks, ?_, h2⟩
  cases h1 with
  | table a b c => exact .table ((ho _).1 a) b c

/-- Losses are the same in two states that are alike; they leave the copies as they are. -/
theorem Losses.alike {xs : List Loss} {st1 : State} (h : Losses D S st xs st1) : ∀ {st' : State}, SameBut ws st st' → (∀ x ∈ xs, noCopy ws x.table.name = true) →
    ∃ st1', Losses D S st' xs st1' ∧ SameBut ws st1 st1' ∧ ∀ w ∈ ws, st1'.lookup (copyName w) = st'.lookup (copyName w) := by
  induction h with
  | nil => intro st' h _; exact ⟨st', .nil, h, fun _ _ => rfl⟩
  | @cons st x xs rows _ h1 _ ih =>
    intro st' ha hx
    obtain ⟨st1', h2, h3, h4⟩ := ih (ha.append [(x.table.name, some rows)]) fun y hy => hx y (.tail _ hy)
    have hx := hx x (.head _)
    refine ⟨st1', .cons (h1.alike fun r => ha.tables hx r) h2, h3, fun w hw => ?_⟩
    rw [h4 w hw, List.singleton_append, List.lookup_cons, beq_eq_false_iff_ne.2 fun e => ?_]
    have := List.all_eq_true.1 hx w hw
    simp [e] at this

theorem Losses.apart {xs : List Loss} {st1 : State} (h : Losses D S st xs st1) {w : String} (hw : ∀ x ∈ xs, x.table.name ≠ w) : st1.lookup w = st.lookup w := by
  induction h with
  | nil => rfl
  | cons _ _ ih =>
    rw [ih fun x h => hw x (.tail _ h), List.lookup_cons, beq_eq_false_iff_ne.2 (hw _ (.head _)).symm]

/-- One statement that does not name a copy does the same in two states that are alike. -/
theorem Step.Worn.alike {b : Block} {res} (h : Step.Worn D E S st b res) (ha : SameBut ws st st') (hb : b.Plain ws) (hk : noCopy ws Core.workName = true) :
    match res with
    | .ok st1 => ∃ st1', Step.Worn D E S st' b (.ok st1') ∧ SameBut ws st1 st1'
    | .error e => Step.Worn D E S st' b (.error e) := by
  have runs : b.read.runs E st' ↔ b.read.runs E st := by
    have : ∀ c : Command, (∀ n m p, c.creates = some (n, m, p) → noCopy ws n = true) → (c.runs E st' ↔ c.runs E st) := by
      intro c hc
      by_cases hd : ∃ n q, c = .drop n q
      · obtain ⟨n, q, rfl⟩ := hd; exact .rfl
      · rw [runs_iff fun n q e => hd ⟨n, q, e⟩, runs_iff fun n q e => hd ⟨n, q, e⟩]
        refine forall_congr' fun n => forall_congr' fun m => forall_congr' fun p => forall_congr' fun e => ?_
        rw [ha.has (hc n m p e)]
    exact this _ hb.makes
  have worn : ∀ {r}, b.read.Worn (meaning D b.world b.node) b.world.env.now b.within (st.tables (S b.node)) r →
      b.read.Worn (meaning D b.world b.node) b.world.env.now b.within (st'.tables (S b.node)) r :=
    fun h => h.alike hk (fun n hn r => ha.tables hn r) hb.reads
  cases h with
  | run h1 h2 => exact ⟨_, .run (runs.2 h1) (worn h2), ha.append _⟩
  | fail h1 h2 => exact .fail (runs.2 h1) (worn h2)
  | idle h1 h2 =>
    have h1' := fun h => h1 (runs.1 h)
    obtain ⟨bw, bn, read, within, after⟩ := b
    cases h2 with
    | run h3 => exact absurd h3 h1
    | fail h3 => exact absurd h3 h1
    | there h3 h4 => exact .idle h1' (.there h3 (by rw [ha.has (hb.makes _ _ _ h3)]; exact h4))
    | keep h3 h4 => exact ⟨_, .idle h1' (.keep h3 (by rw [ha.has (hb.makes _ _ _ h3)]; exact h4)), ha⟩
    | drop h3 =>
      rename_i n quiet
      exact ⟨_, .idle h1' (.drop (h3.imp id fun h => by rw [ha.has (hb.drops n (.head _))]; exact h)), ha.append [(n, none)]⟩
    | dropErr h3 => exact .idle h1' (.dropErr (by rw [ha.has (hb.drops _ (.head _))]; exact h3))

/-- The same for a whole list. -/
theorem Script.Worn.alike {bs : List Block} {res : State × Option Err} (h : Script.Worn D E S st bs res) : ∀ {st' : State}, SameBut ws st st' → (∀ b ∈ bs, b.Plain ws) →
    noCopy ws Core.workName = true → ∃ st1', Script.Worn D E S st' bs (st1', res.2) ∧ SameBut ws res.1 st1' := by
  induction h with
  | done => intro st' h _ _; exact ⟨st', .done, h⟩
  | next h1 h2 _ ih =>
    intro st' ha hb hk
    obtain ⟨s1, a1, a2⟩ := h1.alike ha (hb _ (.head _)) hk
    obtain ⟨s2, b1, b2, -⟩ := h2.alike a2 (hb _ (.head _)).loses
    obtain ⟨s3, c1, c2⟩ := ih b2 (fun b h => hb b (.tail _ h)) hk
    exact ⟨s3, .next a1 b1 c1, c2⟩
  | stop h1 => intro st' ha hb hk; exact ⟨st', .stop (h1.alike ha (hb _ (.head _)) hk), ha⟩

theorem Command.beside_writes {c : Command} (h : c.isBeside = true) : c.writes = [] ∧ c.creates = none := by
  induction c with
  | gated f c ih => exact ⟨(ih h).1, rfl⟩
  | query => exact ⟨rfl, rfl⟩
  | _ => cases h

theorem Command.target_writes {c : Command} {t : Target} (h : c.target? = some t) : c.writes = [t.name] ∧ c.creates = none := by
  induction c with
  | gated f c ih => exact ⟨(ih h).1, rfl⟩
  | dml => cases h; exact ⟨rfl, rfl⟩
  | _ => cases h

theorem Command.runs_plain {c : Command} (h : c.creates = none) (hd : ∀ n q, c ≠ .drop n q) : c.runs E st := by
  rw [runs_iff hd]; intro n m p e; rw [h] at e; cases e

/-- A statement that makes no table is carried out, and leaves what it wrote. -/
theorem Step.Worn.ran {b : Block} {res} (h : Step.Worn D E S st b res) (hr : b.read.runs E st) :
    (∃ rs, b.read.Worn (meaning D b.world b.node) b.world.env.now b.within (st.tables (S b.node)) (.ok rs) ∧ res = .ok (b.read.writes.zip (rs.map some) ++ st)) ∨
      ∃ e, b.read.Worn (meaning D b.world b.node) b.world.env.now b.within (st.tables (S b.node)) (.error e) ∧ res = .error e := by
  cases h with
  | run _ h2 => exact .inl ⟨_, h2, rfl⟩
  | fail _ h2 => exact .inr ⟨_, h2, rfl⟩
  | idle h1 _ => exact absurd hr h1

section
variable {w : String} {u : Target} {rows : List (List Value)}

/-- 意味: 状態 `st'` に、`w` の写しが、行 `rows` を持って在り、ほかは、`st` と同じであること。 -/
structure Copied (ws : List String) (w : String) (rows : List (List Value)) (st st' : State) : Prop where
  same : SameBut ws st st'
  copy : st'.lookup (copyName w) = some (some rows)

/-- One command of a statement that changes a shared table, done on the copy. -/
theorem Step.Worn.onCopy {b : Block} {ts : List SqlType} {res} (h : Step.Worn D E S st b res) (hc : Copied ws w rows st st') (hh : Held ts (st.tables (S b.node) w) rows)
    (hm : Mirrors b.within w) (hw : w ≠ Core.workName) (hn : copyName w ≠ Core.workName) (hb : b.Plain ws) (hk : noCopy ws Core.workName = true)
    (hr : b.read.creates = none) (hd : ∀ n q, b.read ≠ .drop n q) :
    match res with
    | .ok st1 => ∃ rs : List (List (List Value)), st1 = b.read.writes.zip (rs.map some) ++ st ∧ Step.Worn D E S st' (b.renamed (toCopy w)) (.ok ((b.read.rename (toCopy w)).writes.zip (rs.map some) ++ st'))
    | .error e => Step.Worn D E S st' (b.renamed (toCopy w)) (.error e) := by
  have key : ∀ {r}, b.read.Worn (meaning D b.world b.node) b.world.env.now b.within (st.tables (S b.node)) r →
      (b.read.rename (toCopy w)).Worn (meaning D b.world b.node) b.world.env.now b.within (st'.tables (S b.node)) r := fun h =>
    h.copied hw hn hm (fun r => (hh.only r).trans (by simp only [State.tables, hc.copy])) hk (fun n _ hn r => hc.same.tables hn r) hb.reads
  have run : (b.read.rename (toCopy w)).runs E st' := by
    refine Command.runs_plain ?_ ?_
    · revert hr; cases b.read <;> simp [Command.rename, Command.creates]
    · intro n q e
      cases h1 : b.read with
      | drop n q => exact hd _ _ h1
      | _ => rw [h1] at e; cases e
  rcases h.ran (Command.runs_plain hr hd) with ⟨rs, h1, rfl⟩ | ⟨e, h1, rfl⟩
  · exact ⟨rs, rfl, .run run (key h1)⟩
  · exact .fail run (key h1)

/-- The queries that belong to a statement find the copy, and leave the state as it is. -/
theorem parts_onCopy {ps : List Block} (hw : w ≠ Core.workName) (hn : copyName w ≠ Core.workName) (hk : noCopy ws Core.workName = true) (hc : Copied ws w rows st st') :
    ∀ {res : State × Option Err}, (∀ b ∈ ps, Held u.types (st.tables (S b.node) w) rows) → (∀ b ∈ ps, Mirrors b.within w) → (∀ b ∈ ps, b.Plain ws) →
      (∀ b ∈ ps, b.read.isBeside = true ∧ b.after = []) → Script.Worn D E S st ps res → res.1 = st ∧ ∀ {rest res'}, (res.2 = none → Script.Worn D E S st' rest res') →
        (∀ e, res.2 = some e → res' = (st', some e)) → Script.Worn D E S st' (ps.map (·.renamed (toCopy w)) ++ rest) res' := by
  induction ps with
  | nil => intro res _ _ _ _ h; cases h; exact ⟨rfl, fun h _ => h rfl⟩
  | cons b ps ih =>
    intro res h1 h2 h3 h4 h
    obtain ⟨hb, ha⟩ := h4 b (.head _)
    obtain ⟨hb1, hb2⟩ := Command.beside_writes hb
    have hd : ∀ n q, b.read ≠ .drop n q := fun n q e => by rw [e] at hb; cases hb
    have one := fun {r} (h : Step.Worn D E S st b r) => h.onCopy hc (h1 b (.head _)) (h2 b (.head _)) hw hn (h3 b (.head _)) hk hb2 hd
    cases h with
    | next a1 a2 a3 =>
      obtain ⟨rs, rfl, a4⟩ := one a1
      rw [hb1] at a2
      rw [show (b.read.rename (toCopy w)).writes = [] from ?_] at a4
      · rw [ha] at a2
        cases a2
        obtain ⟨e, h5⟩ := ih (fun b h => h1 b (.tail _ h)) (fun b h => h2 b (.tail _ h)) (fun b h => h3 b (.tail _ h)) (fun b h => h4 b (.tail _ h)) a3
        exact ⟨e, fun h6 h7 => .next a4 (by show Losses D S _ b.after _; rw [ha]; exact .nil) (h5 h6 h7)⟩
      · revert hb1
        induction b.read with
        | gated f c ih => exact ih
        | _ => simp [Command.rename, Command.writes, Target.rename]
    | stop a1 =>
      refine ⟨rfl, fun _ h7 => ?_⟩
      cases h7 _ rfl
      exact .stop (one a1)
end

/-- **What was written for a statement that others can come between permits what the statement does.**

題名: ほかの者も変えるテーブルを、文のそれぞれが、その時点の内容で見つけ、期限で消えうる行がいつ消えた実行でも、その結果は、写しに替えた並びに許される

`ts` は読んだ文で、`Script.Among` が、書き加える前の意味を与える。結論の状態は、写しのほかでは同じで、エラーも同じである。`Script.worn_ev` と合わせると、書き加えたすべての文の並びに許される。条件の付いた文、取り消し（ROLLBACK）のために行を取っておく文、外部の契約で
答えられる文も、`ts` に在ってよい。

述べていないこと: スクリプト自身が作り直した後の `ws` のテーブルを、ほかの者が変えること。そのとき、後の文は、スクリプトの残した行を見つけるとする。変換は、作り直した後にそれを読むものを断る（`Translate.besideText?`）。

変数:
* `D` — 解析木の宣言
* `E` — スクリプトの前にテーブルが在るかどうかについて、分かっていること
* `S` — 文ごとの、スクリプトの外の内容。ほかの者も変えるテーブルでは、文ごとに違ってよい
* `ws` — ほかの者も変えるテーブル。例: `p.log.runs`
* `ts`、`tail` — 読んだ文
* `bs` — 代わりに書いたもの。`h`: 文ごとに `Turn.Written` のとおりである
* `st`、`st'` — 最初の文の前の状態。写しのほかでは同じ
* `res` — 後の状態と、エラーで終わったときはそのエラー -/
theorem Script.among_worn {tail : List Block} (hk : noCopy ws Core.workName = true) (hw : ∀ w ∈ ws, w ≠ Core.workName) (ht : ∀ b ∈ tail, b.Plain ws) {ts : List Turn} {res : State × Option Err}
    (h : Script.Among D E S ws tail st ts res) : ∀ {bs : List Block} {st' : State}, Turns.Written ws ts bs → SameBut ws st st' →
      ∃ st1', Script.Worn D E S st' (bs ++ tail) (st1', res.2) ∧ SameBut ws res.1 st1' := by
  have split : ∀ {st st1 : State} {as bs : List Block} {res}, Script.Worn D E S st as (st1, none) → Script.Worn D E S st1 bs res → Script.Worn D E S st (as ++ bs) res := by
    intro st st1 as bs res h
    generalize hr : (st1, (none : Option Err)) = r at h
    induction h with
    | done => cases hr; exact id
    | next h1 h2 _ ih => intro h; exact .next h1 h2 (ih hr h)
    | stop => cases hr
  have fails : ∀ {st st1 : State} {as bs : List Block} {e}, Script.Worn D E S st as (st1, some e) → Script.Worn D E S st (as ++ bs) (st1, some e) := by
    intro st st1 as bs e h
    generalize hr : (st1, some e) = r at h
    induction h with
    | done => cases hr
    | next h1 h2 _ ih => exact .next h1 h2 (ih hr)
    | stop h1 => cases hr; exact .stop h1
  -- making the copy
  have make : ∀ {t : Turn} {u : Target} {k : Block} {st st0 st' : State}, t.shared ws = some u → u.Sound → (∀ f ∈ k.within.flatten, f.table ≠ Core.workName) → k.read = .create (copyName u.name) .replace true u.all → k.after = t.before →
      (∀ f ∈ k.within.flatten, f.table = u.name → f ∈ t.main.within.flatten) → (∀ x ∈ t.before, x.table.name ≠ u.name) → k.node = t.moment →
      (∀ x ∈ t.before, noCopy ws x.table.name = true) → noCopy ws u.name = true → SameBut ws st st' → Losses D S st t.before st0 → t.Finds S ws st0 →
      ∃ rows st0', (∀ b ∈ t.parts ++ [t.main], Held u.types (st0.tables (S b.node) u.name) rows) ∧ Copied ws u.name rows st0 st0' ∧
        ∀ {rest res}, Script.Worn D E S st0' rest res → Script.Worn D E S st' (k :: rest) res := by
    intro t u k st st0 st' h1 h2 h9 h3 h4 h5 h6 h7 h8 hu ha hl hf
    obtain ⟨rows, f0, f3, f2⟩ := hf u h1
    have f1 : ∀ b ∈ t.parts ++ [t.main], Held u.types (st0.tables (S b.node) u.name) rows := fun b hb =>
      ⟨fun r => .trans (by simp only [State.tables]; split; exact .rfl; exact .rfl; exact f3 b hb r) (f0.only r), f0.typed⟩
    have huw : u.name ∈ ws := List.contains_iff_mem.1 (Option.filter_eq_some_iff.1 h1).2
    obtain ⟨st0', l1, l2, l3⟩ := hl.alike (ha.copy huw (some rows)) h8
    have hheld : Held u.types (st'.tables (S k.node) u.name) rows := by
      refine ⟨fun r => .trans ?_ (f0.only r), f0.typed⟩
      simp only [State.tables, ha u.name hu, hl.apart h6, h7]
    refine ⟨rows, st0', f1, ⟨l2, (l3 _ huw).trans (by rw [List.lookup_cons, beq_self_eq_true])⟩, fun hrest => .next (st1 := (copyName u.name, some rows) :: st') ?_ (h4 ▸ l1) hrest⟩
    have hrun : k.read.runs E st' := by rw [h3]; exact .inl rfl
    have : k.read.writes.zip ([rows].map some) ++ st' = (copyName u.name, some rows) :: st' := by rw [h3]; rfl
    rw [← this]
    refine .run hrun ⟨(· == u.name), id, k.read, st'.tables (S k.node), ?_, ?_, ⟨fun n hn r hr => ?_, fun n hn f hf e t' ht => ?_, fun _ h => h, fun _ _ => .rfl, ?_⟩, fun _ _ _ h => h, ?_⟩
    · rw [h3]; exact (congrArg (Command.create _ _ _) (by simp only [Stmt.rename, Scan.rename_id])).symm
    · rw [h3]; exact beq_self_eq_true _
    · cases hff : k.within.flatten.find? (·.table = id n) with
      | none => exact hr
      | some f =>
        cases r with
        | error _ => exact hr
        | ok t' =>
          refine ⟨t', hr, fun g hg e => ?_, .none _⟩
          have hn : n = u.name := by simpa using hn
          subst hn
          cases (hheld.only _).1 hr
          exact f2 g (h5 g hg e) e
    · have hn : n = u.name := by simpa using hn
      subst hn
      cases (hheld.only _).1 ht
      exact f2 f (h5 f hf e) e
    · exact h9
    · rw [h3]; exact .create (Target.all_held h2 hheld)
  -- the statement and its queries, on the copy
  have moved : ∀ {t : Turn} {u : Target} {rows} {st0 st0' : State}, t.shared ws = some u → (∀ b ∈ t.parts ++ [t.main], Mirrors b.within u.name) → (∀ b ∈ t.parts ++ [t.main], b.Plain ws) →
      (∀ b ∈ t.parts, b.read.isBeside = true ∧ b.after = []) → (∀ b ∈ t.parts ++ [t.main], Held u.types (st0.tables (S b.node) u.name) rows) →
      Copied ws u.name rows st0 st0' → ∀ {res : State × Option Err}, Script.Worn D E S st0 t.parts res → res.1 = st0 ∧
        (∀ e, res.2 = some e → ∀ rest, Script.Worn D E S st0' ((t.parts ++ [t.main]).map (·.renamed (toCopy u.name)) ++ rest) (st0', some e)) ∧
        (res.2 = none → ∀ {r}, Step.Worn D E S st0 t.main r →
          (∀ e, r = .error e → ∀ rest, Script.Worn D E S st0' ((t.parts ++ [t.main]).map (·.renamed (toCopy u.name)) ++ rest) (st0', some e)) ∧
          ∀ st2, r = .ok st2 → ∀ {st3 : State}, Losses D S st0 t.main.after st3 → ∃ st3', SameBut ws st3 st3' ∧
            ∀ {rest res'}, Script.Worn D E S st3' rest res' → Script.Worn D E S st0' ((t.parts ++ [t.main]).map (·.renamed (toCopy u.name)) ++ rest) res') := by
    intro t u rows st0 st0' hs hm hp hq hh hc res h
    obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 hs
    have huw : u.name ∈ ws := List.contains_iff_mem.1 e2
    have hn : copyName u.name ≠ Core.workName := fun e => by
      have := List.all_eq_true.1 hk u.name huw; simp [e] at this
    have mem := fun b (h : b ∈ t.parts) => List.mem_append_left [t.main] h
    have last : t.main ∈ t.parts ++ [t.main] := List.mem_append_right _ (.head _)
    have cat : ∀ rest, (t.parts ++ [t.main]).map (·.renamed (toCopy u.name)) ++ rest = t.parts.map (·.renamed (toCopy u.name)) ++ (t.main.renamed (toCopy u.name) :: rest) := by
      intro rest; simp
    obtain ⟨g1, g2⟩ := parts_onCopy (u := u) (hw _ huw) hn hk hc (fun b h => hh b (mem b h)) (fun b h => hm b (mem b h)) (fun b h => hp b (mem b h)) hq h
    refine ⟨g1, fun e he rest => ?_, fun he r hr => ?_⟩
    · rw [cat]
      exact g2 (fun h => by rw [he] at h; cases h) fun e' h => by rw [he] at h; cases h; rfl
    · obtain ⟨-, hcr⟩ := Command.target_writes e1
      have hd : ∀ n q, t.main.read ≠ .drop n q := fun n q e => by rw [e] at e1; cases e1
      have one := hr.onCopy hc (hh _ last) (hm _ last) (hw _ huw) hn (hp _ last) hk hcr hd
      have via : ∀ {rest res'}, Script.Worn D E S st0' (t.main.renamed (toCopy u.name) :: rest) res' →
          Script.Worn D E S st0' ((t.parts ++ [t.main]).map (·.renamed (toCopy u.name)) ++ rest) res' := by
        intro rest res' h
        rw [cat]
        exact g2 (fun _ => h) fun e' h => by rw [he] at h; cases h
      refine ⟨fun e h rest => ?_, fun st2 h st3 hl => ?_⟩
      · subst h; exact via (.stop one)
      · subst h
        obtain ⟨rs, -, h1⟩ := one
        have hwr : (t.main.read.rename (toCopy u.name)).writes = [copyName u.name] := by
          rw [(Command.target_writes ((Command.target_rename (toCopy u.name) _).trans (congrArg _ e1))).1]; simp [Target.rename, toCopy]
        rw [hwr] at h1
        have h2 : SameBut ws st0 ([copyName u.name].zip (rs.map some) ++ st0') := by
          cases rs with
          | nil => exact hc.same
          | cons a rs => simpa using hc.same.copy huw (some a)
        obtain ⟨st3', l1, l2, -⟩ := hl.alike h2 (hp _ last).loses
        exact ⟨st3', l2, fun h => via (.next h1 l1 h)⟩
  have named : ∀ {t : Turn} {u : Target}, t.shared ws = some u → (∀ b ∈ t.parts ++ [t.main], b.Plain ws) → noCopy ws u.name = true := by
    intro t u hs hp
    refine (hp t.main (List.mem_append_right _ (.head _))).writes _ ?_
    rw [(Command.target_writes (Option.filter_eq_some_iff.1 hs).1).1]; exact .head _
  induction h with
  | done h => intro bs st' hb ha; cases hb; exact h.alike ha ht hk
  | @next st t ts st0 st1 st2 st3 res h1 h2 h3 h4 h5 _ ih =>
    intro bs st' hb ha
    cases hb with
    | @cons _ _ bs cs hw1 hp hq hx hrest =>
      cases hw1 with
      | plain hs hbf =>
        rw [hbf] at h1; cases h1
        have last : t.main ∈ t.parts ++ [t.main] := List.mem_append_right _ (.head _)
        obtain ⟨s1, a1, a2⟩ := h3.alike ha (fun b h => hp b (List.mem_append_left _ h)) hk
        obtain ⟨s2, b1, b2⟩ := h4.alike a2 (hp _ last) hk
        rw [hs] at h5
        obtain ⟨s3, c1, c2, -⟩ := h5.alike b2 (hp _ last).loses
        obtain ⟨s4, d1, d2⟩ := ih hrest c2
        refine ⟨s4, ?_, d2⟩
        rw [List.append_assoc, List.append_assoc]
        exact split a1 (.next b1 c1 d1)
      | @copy u k hs hu hwh hr hka hkw hne hsame hm =>
        obtain ⟨rows, st0', m1, m2, m3⟩ := make hs hu hwh hr hka hkw hne hsame hx (named hs hp) ha h1 h2
        obtain ⟨g1, -, g2⟩ := moved hs hm hp hq m1 m2 h3
        cases g1
        rw [hs] at h5
        obtain ⟨st3', a1, a2⟩ := (g2 rfl h4).2 _ rfl h5
        obtain ⟨st1', b1, b2⟩ := ih hrest a1
        refine ⟨st1', ?_, b2⟩
        rw [List.cons_append, List.cons_append, List.append_assoc]
        exact m3 (a2 b1)
  | part h1 h2 h3 =>
    intro bs st' hb ha
    cases hb with
    | @cons _ _ bs cs hw1 hp hq hx hrest =>
      cases hw1 with
      | plain hs hbf =>
        rw [hbf] at h1; cases h1
        obtain ⟨s1, a1, a2⟩ := h3.alike ha (fun b h => hp b (List.mem_append_left _ h)) hk
        refine ⟨s1, ?_, a2⟩
        rw [List.append_assoc, List.append_assoc]
        exact fails a1
      | @copy u k hs hu hwh hr hka hkw hne hsame hm =>
        obtain ⟨rows, st0', m1, m2, m3⟩ := make hs hu hwh hr hka hkw hne hsame hx (named hs hp) ha h1 h2
        obtain ⟨g1, g2, -⟩ := moved hs hm hp hq m1 m2 h3
        cases g1
        refine ⟨st0', ?_, m2.same⟩
        rw [List.cons_append, List.cons_append, List.append_assoc]
        exact m3 (g2 _ rfl _)
  | @stop st t ts st0 st1 e h1 h2 h3 h4 =>
    intro bs st' hb ha
    cases hb with
    | @cons _ _ bs cs hw1 hp hq hx hrest =>
      cases hw1 with
      | plain hs hbf =>
        rw [hbf] at h1; cases h1
        have last : t.main ∈ t.parts ++ [t.main] := List.mem_append_right _ (.head _)
        obtain ⟨s1, a1, a2⟩ := h3.alike ha (fun b h => hp b (List.mem_append_left _ h)) hk
        refine ⟨s1, ?_, a2⟩
        rw [List.append_assoc, List.append_assoc]
        exact split a1 (.stop (h4.alike a2 (hp _ last) hk))
      | @copy u k hs hu hwh hr hka hkw hne hsame hm =>
        obtain ⟨rows, st0', m1, m2, m3⟩ := make hs hu hwh hr hka hkw hne hsame hx (named hs hp) ha h1 h2
        obtain ⟨g1, -, g2⟩ := moved hs hm hp hq m1 m2 h3
        cases g1
        refine ⟨st0', ?_, m2.same⟩
        rw [List.cons_append, List.cons_append, List.append_assoc]
        exact m3 ((g2 rfl h4).1 _ rfl _)
end

/-! ## `onCopies` writes this -/

/-- 意味: 書き加えるもののうち、`ws` のテーブルについて求めること。どの文でも同じに挙がり、写しにも同じ期限があり、後に消える行は、`ws` のテーブルのものでも、写しのものでもなく、次の文の一部である計算の後には無い。 -/
structure Placings (ws : List String) (all : List (List (List Fading))) (b : Block) : Prop where
  mirrors : ∀ w ∈ ws, Mirrors b.within w
  whole : ∀ f ∈ b.within.flatten, f.table ≠ Core.workName
  alike : ∀ f ∈ b.within.flatten, f.table ∈ ws → ∀ ess ∈ all, f ∈ ess.flatten
  listed : b.within ∈ all
  own : ∀ x ∈ b.after, noCopy ws x.table.name = true ∧ x.table.name ∉ ws
  beside : b.read.isBeside = true → b.after = []

/-- 意味: 文が、写しの名前を使わず、行を変える対象は、列の重ならないテーブルであること。 -/
structure Command.Plain (ws : List String) (c : Command) : Prop where
  reads : c.only (noCopy ws) = true
  writes : ∀ n ∈ c.writes, noCopy ws n = true
  makes : ∀ n m p, c.creates = some (n, m, p) → noCopy ws n = true
  drops : ∀ n ∈ c.dropped, noCopy ws n = true
  target : ∀ u, c.target? = some u → u.Sound

theorem Command.rename_beside (σ : String → String) (c : Command) : (c.rename σ).isBeside = c.isBeside := by
  induction c with
  | gated f c ih => exact ih
  | _ => rfl

/-- Blocks whose statements were renamed, with the statements as they were. -/
theorem Block.unrenamed {σ : String → String} {bs : List Block} {cs : List Command} (h : bs.map (·.read) = cs.map (·.rename σ)) :
    ∃ as : List Block, as.map (·.read) = cs ∧ as.map (·.renamed σ) = bs ∧ ∀ a ∈ as, a.renamed σ ∈ bs := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨[], rfl, rfl, fun _ h => (by cases h)⟩
    | cons => cases h
  | cons b bs ih =>
    cases cs with
    | nil => cases h
    | cons c cs =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      obtain ⟨as, h1, h2, h3⟩ := ih h.2
      have e : ({ b with read := c } : Block).renamed σ = b := by
        have h0 := h.1
        cases b
        simp only [Block.renamed] at h0 ⊢
        rw [← h0]
      refine ⟨{ b with read := c } :: as, by rw [List.map_cons, h1], by rw [List.map_cons, h2, e], fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with ha | ha
      · rw [ha, e]; exact .head _
      · exact .tail _ (h3 a ha)

/-- 意味: 文の並び `ts` と、その後に残る計算 `tail` の、読んだ文。 -/
def Turn.reads (ts : List Turn) (tail : List Block) : List Command := (ts.flatMap fun t => t.parts ++ [t.main]).map (·.read) ++ tail.map (·.read)

/-- **The list that `onCopies` writes is made of such statements**, whatever the moments are.

題名: ほかの者も書くテーブルを変える文を、写しに替えた並びは、読んだ文のそれぞれの代わりに書いたものの並びである

変数:
* `ws` — ほかの者も書くテーブル
* `all` — 文ごとの、走査で行が欠けていてもよいとするもの
* `cs` — 読んだ文。`part`: 次の文の一部である計算のうち、すでに見たもの
* `bs` — 時点の付いた、書いた文 -/
theorem onCopies_turns {ws : List String} {all : List (List (List Fading))} : ∀ {cs part : List Command} {bs : List Block}, bs.map (·.read) = onCopies ws part cs →
    (∀ c ∈ part, c.isBeside = true) → (∀ c ∈ part ++ cs, c.Plain ws) → (∀ b ∈ bs, Placings ws all b) →
    ∃ ts tail as, Turns.Written ws ts as ∧ bs = as ++ tail ∧ (∀ b ∈ tail, b.Plain ws) ∧ Turn.reads ts tail = part ++ cs
  | [], part, bs, h, _, hc, hb => by
    rw [List.append_nil] at hc
    refine ⟨[], bs, [], .nil, rfl, fun b hm => ?_, by rw [List.append_nil]; exact h⟩
    have := hc b.read (by have := List.mem_map_of_mem (f := (·.read)) hm; rw [h] at this; exact this)
    exact ⟨this.reads, this.writes, this.makes, this.drops, fun x hx => ((hb b hm).own x hx).1⟩
  | c :: cs, part, bs, h, hp, hc, hb => by
    have plain : ∀ {b : Block}, b.read ∈ part ++ c :: cs → (∀ x ∈ b.after, noCopy ws x.table.name = true) → b.Plain ws := fun hm h =>
      let k := hc _ hm; ⟨k.reads, k.writes, k.makes, k.drops, h⟩
    have mid : ∀ {x}, x ∈ part ++ [c] → x ∈ part ++ c :: cs := fun h => (List.mem_append.1 h).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_singleton.1 h ▸ .head _)
    rw [onCopies] at h
    split at h
    · rename_i hbs
      obtain ⟨ts, tail, as, h1, h2, h3, h4⟩ := onCopies_turns h (fun x hx => (List.mem_append.1 hx).elim (hp x) fun h => List.mem_singleton.1 h ▸ hbs)
        (by rw [List.append_assoc]; exact hc) hb
      exact ⟨ts, tail, as, h1, h2, h3, by rw [h4, List.append_assoc]; rfl⟩
    · rename_i hbs
      split at h
      · rename_i u hu
        obtain ⟨k, bs, rfl, hk, h⟩ := List.map_eq_cons_iff.1 h
        obtain ⟨b1, b2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 h
        obtain ⟨a1, e1, e2, e3⟩ := Block.unrenamed h1
        obtain ⟨parts, l, rfl, e4, e5⟩ := List.map_eq_append_iff.1 e1
        obtain ⟨main, l, rfl, e6, e7⟩ := List.map_eq_cons_iff.1 e5
        cases List.map_eq_nil_iff.1 e7
        obtain ⟨ts, tail, as, i1, i2, i3, i4⟩ := onCopies_turns h2 nofun (fun x hx => hc x (List.mem_append_right _ (.tail _ hx))) fun b hm => hb b (.tail _ (List.mem_append_right _ hm))
        have hk1 := hb k (.head _)
        have old := fun {a} (ha : a ∈ parts ++ [main]) => hb _ (.tail _ (List.mem_append_left b2 (e3 a ha)))
        obtain ⟨t1, t2⟩ := Option.filter_eq_some_iff.1 hu
        have huw : u.name ∈ ws := List.contains_iff_mem.1 t2
        have hmem : ∀ b ∈ parts ++ [main], b.read ∈ part ++ [c] := fun b hm => by rw [← e1]; exact List.mem_map_of_mem hm
        have written : Turn.Written ws ⟨k.node, k.after, parts, main⟩ (k :: (parts ++ [main]).map (·.renamed (toCopy u.name))) :=
          .copy (by unfold Turn.shared; rw [e6]; exact hu) ((hc c (List.mem_append_right _ (.head _))).target u t1) hk1.whole hk rfl
            (fun f hf e => hk1.alike f hf (e ▸ huw) _ (old (List.mem_append_right _ (.head _))).listed) (fun x hx e => (hk1.own x hx).2 (e ▸ huw)) rfl fun b hm => (old hm).mirrors _ huw
        refine ⟨⟨k.node, k.after, parts, main⟩ :: ts, tail, _, .cons written (fun b hm => plain (mid (hmem b hm)) fun x hx => ((old hm).own x hx).1) (fun b hm => ?_) (fun x hx => (hk1.own x hx).1) i1, ?_, i3, ?_⟩
        · have h5 : b.read.isBeside = true := hp _ (by rw [← e4]; exact List.mem_map_of_mem hm)
          exact ⟨h5, (old (List.mem_append_left _ hm)).beside ((Command.rename_beside _ _).trans h5)⟩
        · rw [e2, i2]; simp
        · unfold Turn.reads at i4 ⊢
          rw [List.flatMap_cons, List.map_append, List.append_assoc, i4, e1]; simp
      · rename_i hu
        obtain ⟨parts, bs, rfl, h1, h⟩ := List.map_eq_append_iff.1 h
        obtain ⟨main, b2, rfl, h3, h2⟩ := List.map_eq_cons_iff.1 h
        obtain ⟨ts, tail, as, i1, i2, i3, i4⟩ := onCopies_turns h2 nofun (fun x hx => hc x (List.mem_append_right _ (.tail _ hx))) fun b hm => hb b (List.mem_append_right _ (.tail _ hm))
        have old := fun {a} (ha : a ∈ parts ++ [main]) => hb a ((List.mem_append.1 ha).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_singleton.1 h ▸ .head _))
        have hmem : ∀ b ∈ parts ++ [main], b.read ∈ part ++ [c] := fun b hm => by rw [← h1, ← h3, ← List.map_singleton, ← List.map_append]; exact List.mem_map_of_mem hm
        refine ⟨⟨main.node, [], parts, main⟩ :: ts, tail, _, .cons (.plain (by unfold Turn.shared; rw [h3]; exact hu) rfl) (fun b hm => plain (mid (hmem b hm)) fun x hx => ((old hm).own x hx).1) (fun b hm => ?_) (fun _ h => (by cases h)) i1, ?_, i3, ?_⟩
        · have h5 : b.read.isBeside = true := hp _ (by rw [← h1]; exact List.mem_map_of_mem hm)
          exact ⟨h5, (old (List.mem_append_left _ hm)).beside h5⟩
        · rw [i2]; simp
        · unfold Turn.reads at i4 ⊢
          rw [List.flatMap_cons, List.map_append, List.append_assoc, i4]; simp [h1, h3]

end Flowtract.GoogleSql.Tree
