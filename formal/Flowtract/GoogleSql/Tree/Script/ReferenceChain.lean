import Flowtract.GoogleSql.Tree.Script.ReferenceJoin

/-!
# Several jobs, as they are written and as they were read

A tool can send the statements of one node as several jobs. A job begins with no variable, no temporary table, no open transaction and no function of the job before; the tables of a dataset stay, with the functions and procedures that are there by then, and time goes on (`Memory.Next`). `Chained` is the run of
written jobs one after the other in one world. `jobs_permit` is `job_permits` for such a list: one time and one meaning for every statement of all jobs, where the times do not go back.

**What the read side keeps.** It has one state for all jobs, so the values of ended variables and the rows of ended temporary tables stay in it. They are no harm as long as no later statement speaks of them: `Between.left` puts these names among those
that the next job does not write (`P`). So a temporary table whose name a later job makes again has no proof here.

Not said here: that the jobs of `Whole.Jobs` are such a chain. There the tables that an earlier job left belong to what the next job finds outside, and here they stay in its state.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err)
open Control (Flow Out)

variable {α : Type} {W : World}

/-! ## Written jobs, one after the other -/

/-- **One job as it is written, and the functions and procedures that stand in the datasets when the next one begins.** What the job has made there is among them; so is what others have made or replaced in the meantime, and nothing is supposed of it here.

意味: 書かれたジョブ 1 つと、次のジョブが始めに見つける、データセットの関数と手続き。最後のジョブでは、それを誰も読まない。 -/
structure Leg where
  code : Code
  funs : List (String × FunDef) := []
  procs : List (String × Procedure) := []

/-- **What the next job begins with.** A transaction that is open at the end is rolled back (`Memory.settled`), and rows can be gone by then.

意味: 前のジョブ `c` が `m` で終わったとき、次のジョブが `m'` で始まりうること。`lasts` は、ジョブの後に残るものの名前。残るのは、その名前のテーブルだけで、内容は、期限によって消えてよい行のほかは、同じである。変数も、既定の時間帯も、開いたトランザクションも、残らない。 -/
def Memory.Next (W : World) (lasts : String → Bool) (c : Leg) (m m' : Memory) : Prop :=
  ∃ u T, W.Ages m.settled u ∧ (∀ n, T.lookup n = if lasts n = true then u.tables.lookup n else none) ∧ m' = { tables := T, funs := c.funs, procs := c.procs, now := u.now }

/-- 意味: 書かれたジョブの並びを、`m` から、順にどれも成功して行い、最後のジョブが残すものが `t` であること。追う深さは、ジョブごとに違ってよい。 -/
def Chained (W : World) (lasts : String → Bool) : List Leg → Memory → Memory → Prop
  | [], m, t => t = m
  | c :: cs, m, t => ∃ k u v, c.code.Succeeds W k m u ∧ u.Next W lasts c v ∧ Chained W lasts cs v t

/-- **A job that does not succeed**, for one of the reasons that what was read answers with a failure. A place without a meaning (`unknown`) is not among them.

意味: 状態 `m` から始めたスクリプト `p` が、失敗しうるか、繰り返しの外の BREAK か CONTINUE で終わりうるか、どれだけ深く追っても終わらないことがあること。 -/
def Code.Breaks (W : World) (p : Code) (m : Memory) : Prop :=
  (∃ k t, p.Run W k m (.failed t)) ∨ (∃ k t, p.Run W k m (.broke t) ∨ p.Run W k m (.again t)) ∨ ∀ d, ∃ k, d ≤ k ∧ p.Run W k m .going

theorem Code.Forever.breaks {p : Code} {m : Memory} (h : p.Forever W m) : p.Breaks W m := .inr (.inr fun d => ⟨d, Nat.le_refl _, h d⟩)

/-- What breaks off behind a part that ended normally breaks off the whole. -/
theorem Code.Breaks.seq {c q : Code} {d : Nat} {m u : Memory} (h : c.Run W d m (.on u)) (h' : q.Breaks W u) : (Code.seq c q).Breaks W m := by
  have one : ∀ {k o}, q.Run W k u o → o ≠ .going → (Code.seq c q).Run W (d + k) m o := fun {k o} hq ho =>
    run_seq.2 (.inl ⟨u, run_deeper k h nofun, Nat.add_comm k d ▸ run_deeper d hq ho⟩)
  rcases h' with ⟨k, t, h1⟩ | ⟨k, t, h1⟩ | h1
  · exact .inl ⟨_, t, one h1 nofun⟩
  · exact .inr (.inl ⟨_, t, h1.imp (one · nofun) (one · nofun)⟩)
  · refine .inr (.inr fun e => ?_)
    obtain ⟨k, hk, h2⟩ := h1 (e + d)
    exact ⟨k, by omega, run_seq.2 (.inl ⟨u, by have := run_deeper (k - d) h nofun; rwa [show d + (k - d) = k by omega] at this, h2⟩)⟩

/-- What breaks off a part breaks off the whole, whatever stands behind it. -/
theorem Code.Breaks.first {c q : Code} {m : Memory} (h : c.Breaks W m) : (Code.seq c q).Breaks W m :=
  h.imp (fun ⟨k, t, h⟩ => ⟨k, t, run_seq.2 (.inr ⟨h, trivial⟩)⟩) fun h => h.imp (fun ⟨k, t, h⟩ => ⟨k, t, h.imp (run_seq.2 <| .inr ⟨·, trivial⟩) (run_seq.2 <| .inr ⟨·, trivial⟩)⟩)
    fun h d => let ⟨k, hk, h⟩ := h d; ⟨k, hk, run_seq.2 (.inr ⟨h, trivial⟩)⟩

/-- 意味: 書かれたジョブの並びを、`m` から順に行って、どれかのジョブが、成功せずに失敗しうるか、終わらないことがあること（`Code.Breaks`）。 -/
def ChainFails (W : World) (lasts : String → Bool) : List Leg → Memory → Prop
  | [], _ => False
  | c :: cs, m => c.code.Breaks W m ∨ ∃ k u v, c.code.Succeeds W k m u ∧ u.Next W lasts c v ∧ ChainFails W lasts cs v

/-! ## From one job to the next -/

/-- **From the place behind a job to the place before the next one.**

意味: ジョブ `c` の終わり `Γ`（使わない名前は `P`）と、次のジョブの始まり `Γ'`（使わない名前は `P'`）の関係。

* `closed` — 開いたトランザクションが無い
* `vars`、`funs`、`procs`、`zone`、`depth`、`callers`、`saved` — 次のジョブの始まりに見えるもの
* `more`、`same` — 使わない名前は、増えるだけで、増えるのは、ジョブとともに終わるものの名前だけである
* `left` — ジョブとともに終わる名前で、テーブルを書いたかもしれないものは、どれも、次のジョブが使わない名前である
* `holds` — 残るテーブルについて分かっていること -/
structure Between (lasts : String → Bool) (c : Leg) (P : String → Bool) (Γ : Scene) (P' : String → Bool) (Γ' : Scene) : Prop where
  closed : Γ.saved = none
  vars : Γ'.vars = []
  funs : Γ'.funs = c.funs
  procs : Γ'.procs = c.procs
  zone : Γ'.zone = none
  depth : Γ'.depth = 0
  callers : Γ'.callers = []
  saved : Γ'.saved = none
  more : ∀ n, P n = true → P' n = true
  same : ∀ n, lasts n = true → P' n = true → P n = true
  left : ∀ n x, lasts n = false → Γ.holds n (some x) → P' n = true
  holds : ∀ n x, Γ.holds n x → Γ'.holds n (if lasts n = true then x else none)

open Classical in
/-- After any job that leaves no transaction open there are such names and such a scene: the names of the temporary tables the job can have left are used up, so that the only thing asked of the next job is that it does not make them again.

題名: 開いたトランザクションを残さないどのジョブの後にも、次のジョブの前に見えるものを定められる

変数:
* `P` — ジョブの使わない名前
* `c` — 書かれたジョブと、次のジョブが見つける関数と手続き
* `Γ` — ジョブの後に見えるもの
* `lasts` — ジョブが終わっても残る名前 -/
theorem between_some (lasts P : String → Bool) (c : Leg) {Γ : Scene} (h : Γ.saved = none) : ∃ P' Γ', Between lasts c P Γ P' Γ' :=
  ⟨fun n => P n || (!lasts n && decide (∃ x, Γ.holds n (some x))),
    { Γ with vars := [], funs := c.funs, procs := c.procs, zone := none, depth := 0, callers := [], saved := none, holds := ⟨fun n y => ∃ x, Γ.holds n x ∧ y = if lasts n = true then x else none, fun {n _ _ _} hg ⟨x, hx, e⟩ => by
      by_cases hl : lasts n = true
      · rw [ite_eq_left hl] at e; subst e; exact ⟨_, Γ.holds.fewer hg hx, by rw [ite_eq_left hl]⟩
      · rw [ite_eq_right hl] at e; cases e⟩ },
    { closed := h, vars := rfl, funs := rfl, procs := rfl, zone := rfl, depth := rfl, callers := rfl, saved := rfl
      more := fun n hn => by simp [hn]
      same := fun n hl hn => by simpa [hl] using hn
      left := fun n x hl hx => by simp only [hl, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; exact .inr ⟨x, hx⟩
      holds := fun _ x hx => ⟨x, hx, by rfl⟩ }⟩

theorem lookup_filter {β : Type} {f : String → Bool} {n : String} : ∀ {l : List (String × β)}, (l.filter (f ·.1)).lookup n = if f n = true then l.lookup n else none
  | [] => by split <;> rfl
  | (m, x) :: l => by
    have ih := lookup_filter (f := f) (n := n) (l := l)
    rw [List.filter_cons]
    by_cases hm : f m = true
    · rw [ite_eq_left hm]
      by_cases e : n = m
      · subst e; simp [hm]
      · have e' : (n == m) = false := beq_false_of_ne e
        simp only [List.lookup_cons, e', ih]
    · rw [ite_eq_right hm, ih]
      by_cases e : n = m
      · subst e; simp [hm]
      · have e' : (n == m) = false := beq_false_of_ne e
        simp only [List.lookup_cons, e']

/-- 題名: ジョブの終わりで読んだ文の状態が書かれたスクリプトの状態に対応するなら、次のジョブの始まりでも、同じ読んだ文の状態が対応する

変数:
* `lasts` — ジョブの後に残るものの名前
* `c` — 前のジョブと、次のジョブが見つける関数と手続き
* `P`、`P'` — 前のジョブと次のジョブが使わない名前
* `Γ`、`Γ'` — 前のジョブの終わりと、次のジョブの始まりに見えるもの
* `m`、`m'` — 前のジョブの終わりと、次のジョブの始まりの状態
* `s` — 読んだ文の状態と時刻 -/
theorem Level.handed {S : Meaning → Tables} {P P' : String → Bool} {wr : String → Prop} {lasts : String → Bool} {c : Leg} {Γ Γ' : Scene} (h : Between lasts c P Γ P' Γ') {m m' : Memory} {s : State × Nat}
    (hl : Level W S P wr Γ m s) (hn : m.Next W lasts c m') : Level W S P' wr Γ' m' s := by
  obtain ⟨u, T, hu, hT, rfl⟩ := hn
  have hs : m.saved = none := by obtain ⟨⟨_, _, h1⟩, _⟩ := hl; exact h1.saved.trans h.closed
  have e : m.settled = m := by unfold Memory.settled; rw [hs]
  rw [e] at hu
  have hl := hl.ages hu
  have hus : u.saved = none := by obtain ⟨_, _, _, _, _, rfl⟩ := hu; exact hs
  have hc : u.clock = u.now := by unfold Memory.clock; rw [hus]; rfl
  obtain ⟨⟨st, h1, h2⟩, h3⟩ := hl
  rw [hc] at h1
  have look : ∀ n, (s.1.filter (P' ·.1) ++ st.filter (fun x => !P' x.1)).lookup n = if P' n = true then s.1.lookup n else st.lookup n := fun n => by
    rw [List.lookup_append, lookup_filter, lookup_filter (f := fun n => !P' n)]
    cases P' n <;> simp
  refine ⟨⟨s.1.filter (P' ·.1) ++ st.filter (fun x => !P' x.1), fun n => ?_, fun n => ?_, fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [look n]
    cases hn : P' n with
    | true => exact .inl rfl
    | false =>
      refine (h1 n).imp id ?_
      rintro ⟨A, B, a1, a2, ⟨r, a3, a4⟩, a5⟩
      exact ⟨A, B, a1, a2, ⟨r, a3, hn, a4.2⟩, a5.mono fun _ _ hg => ⟨hn, hg.2⟩⟩
  · show _ = T.lookup n ∨ (T.lookup n = none ∧ _) ∨ T.lookup n = none ∧ _
    rw [look n, hT]
    cases hp : P' n with
    | true =>
      refine .inr (.inl ⟨?_, rfl⟩)
      split
      · exact h2.clean n (h.same n ‹_› hp)
      · rfl
    | false =>
      cases hq : lasts n with
      | true =>
        rcases h2.tables n with a | ⟨a, b⟩ | a
        · exact .inl (by simpa using a)
        · rw [h.more n b] at hp; cases hp
        · exact .inr (.inr (by simpa using a))
      | false =>
        have a : u.tables.lookup n = none := Option.eq_none_iff_forall_ne_some.2 fun x hx => by
          have := h.left n x hq (hx ▸ h2.holds n)
          rw [hp] at this; cases this
        rcases h2.tables n with b | ⟨_, b⟩ | ⟨_, b⟩
        · exact .inl (by simpa using b.trans a)
        · rw [h.more n b] at hp; cases hp
        · exact .inr (.inr ⟨by simp, by simpa using b⟩)
  · show T.lookup n = none
    rw [hT]
    split
    · exact h2.clean n (h.same n ‹_› hn)
    · rfl
  · exact h.vars.symm
  · rw [h.vars]; exact .nil
  · exact nofun
  · exact h.funs.symm
  · show (c.procs, 0, []) = _
    rw [h.procs, h.depth, h.callers]
  · exact h.saved.symm
  · exact h.zone.symm
  · refine ⟨fun n hn => h2.wrote.1 n fun e => hn ?_, nofun⟩
    show T.lookup n = none
    rw [hT, e]; split <;> rfl
  · intro n
    show Γ'.holds n (T.lookup n)
    rw [hT]; exact h.holds n _ (h2.holds n)
  · exact ⟨hc ▸ h3.1, Nat.le_refl _⟩

/-! ## The read jobs -/

/-- 題名: 印を付けて読めるスクリプトは、どの意味を付けても読める -/
theorem reads_any {p : Flow α} {gs : List (List ReadStmt)} {n : Nat} {r : Flow (Reading α)} (hr : p.Reads (mark 0) false (withMeanings (marks n) gs) r) (μ : Nat → Meaning) :
    ∃ r', p.Reads (mark 0) false (withMeanings ((List.range n).map μ) gs) r' := by
  have := Reads.moved (unmark μ) hr
  rw [← withMeanings_moved, marks_moved, unmark_none] at this
  exact ⟨_, this⟩

/-- **The written jobs and the read ones, job by job.** `o`: how many statements were read for the jobs before.

意味: 書かれたジョブ `codes` が、読んだジョブ `js`（文字列から作ったスクリプトは `ps`）と、ジョブごとに `Matched` の対応をし、ジョブの間が `Between` でつながること。`o` は、前のジョブのために読んだ文の数、`P` と `Γ` は、ここで使わない名前と、見えるもの。 -/
inductive JobsMatched (W : World) (S : Meaning → Tables) (rd wr : String → Prop) (lasts : String → Bool) (Can : Nat → Nat → Meaning → Prop) :
    Nat → (String → Bool) → Scene → List Leg → List (Flow α) → List (ReadJob α) → Prop
  | nil {o P Γ} : JobsMatched W S rd wr lasts Can o P Γ [] [] []
  | cons {o P Γ c p x r Γ' P' Γ'' cs ps js} : (∀ M n r, P n = true → ¬ S M n r) → p.Reads (mark 0) false (withMeanings (marks x.2.flatten.length) x.2) r →
      Matched W S P rd wr (Placed fun i => Can (o + i)) (places α) Γ c.code.trail r.numbered Γ' → Between lasts c P Γ' P' Γ'' →
      JobsMatched W S rd wr lasts Can (o + x.2.flatten.length) P' Γ'' cs ps js → JobsMatched W S rd wr lasts Can o P Γ (c :: cs) (p :: ps) (x :: js)

/-- 意味: 前の `n` 個には `κ`、その後には `κ'` を選ぶこと。 -/
def joined (n : Nat) (κ κ' : Nat → Nat × Meaning) (i : Nat) : Nat × Meaning := if i < n then κ i else κ' (i - n)

theorem joined_map {β : Type} (n n' : Nat) (κ κ' : Nat → Nat × Meaning) (f : Nat × Meaning → β) :
    (List.range (n + n')).map (fun i => f (joined n κ κ' i)) = (List.range n).map (fun i => f (κ i)) ++ (List.range n').map fun i => f (κ' i) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun i hi => by unfold joined; rw [ite_eq_left (List.mem_range.1 hi)]
  · exact List.map_congr_left fun i _ => by
      show f (joined n κ κ' (n + i)) = _
      unfold joined
      rw [ite_eq_right (Nat.not_lt.2 (Nat.le_add_right n i)), Nat.add_sub_cancel_left]

theorem Timed.joined {Can : Nat → Nat → Meaning → Prop} {s j n n' : Nat} {κ κ' : Nat → Nat × Meaning} (h : Timed Can s n κ) (h' : Timed (fun i => Can (n + i)) j n' κ') (hs : s ≤ j) (hj : ∀ i < n, (κ i).1 ≤ j) :
    Timed Can s (n + n') (joined n κ κ') := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold Reference.joined
    split
    · exact h.can i
    · have := h'.can (i - n)
      rwa [show n + (i - n) = i by omega] at this
  · rw [joined_map n n' κ κ' (·.1), ← List.cons_append]
    refine List.pairwise_append.2 ⟨h.ordered, (List.pairwise_cons.1 h'.ordered).2, fun a ha b hb => ?_⟩
    have hb := (List.pairwise_cons.1 h'.ordered).1 b hb
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Nat.le_trans hs hb
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact Nat.le_trans (hj i (List.mem_range.1 hi)) hb

theorem times_bound (f : Nat → Nat) (s : Nat) : ∀ n, ∃ e, s ≤ e ∧ ∀ i < n, f i ≤ e
  | 0 => ⟨s, Nat.le_refl _, nofun⟩
  | n + 1 => by
    obtain ⟨e, h0, h⟩ := times_bound f s n
    refine ⟨max e (f n), by omega, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have := h i hi; omega
    · omega

theorem jobsRead_joined {x : ReadJob α} {js : List (ReadJob α)} {p : Flow α} {ps : List (Flow α)} {κ κ' : Nat → Nat × Meaning} {r : Flow (Reading α)} {rs : List (Flow (Reading α))}
    (h : p.Reads (mark 0) false (withMeanings ((List.range x.2.flatten.length).map fun i => (κ i).2) x.2) r) (h' : JobsRead (mark 0) ((List.range (stmtsOf js).length).map fun i => (κ' i).2) ps js rs) :
    JobsRead (mark 0) ((List.range (stmtsOf (x :: js)).length).map fun i => (joined x.2.flatten.length κ κ' i).2) (p :: ps) (x :: js) (r :: rs) := by
  have e : (stmtsOf (x :: js)).length = x.2.flatten.length + (stmtsOf js).length := by simp [stmtsOf]
  rw [e, joined_map _ _ _ _ (·.2)]
  refine ⟨r, rs, rfl, ?_, ?_⟩
  · rw [List.take_left' (by simp)]; exact h
  · rw [List.drop_left' (by simp)]; exact h'

/-- Whatever happened before, the later jobs can be read, at any one time. -/
theorem JobsMatched.reads {S : Meaning → Tables} {rd wr : String → Prop} {lasts : String → Bool} {Can : Nat → Nat → Meaning → Prop} (hC : ∀ i k, ∃ M, Can i k M) {o : Nat} {P : String → Bool} {Γ : Scene} {codes : List Leg} {ps : List (Flow α)}
    {js : List (ReadJob α)} (h : JobsMatched W S rd wr lasts Can o P Γ codes ps js) (e : Nat) : ∃ κ rs, Timed (fun i => Can (o + i)) e (stmtsOf js).length κ ∧ JobsRead (mark 0) ((List.range (stmtsOf js).length).map fun i => (κ i).2) ps js rs := by
  have start : ∀ (o n : Nat), ∃ κ, Timed (fun i => Can (o + i)) e n κ ∧ ∀ i, (κ i).1 = e := fun o n =>
    ⟨fun i => (e, (hC (o + i) e).choose), ⟨fun i => (hC (o + i) e).choose_spec, List.pairwise_cons.2 ⟨fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; exact Nat.le_refl _,
      List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun _ _ _ _ _ => Nat.le_refl _)⟩⟩, fun _ => rfl⟩
  induction h with
  | nil => obtain ⟨κ, h, _⟩ := start _ 0; exact ⟨κ, [], h, rfl⟩
  | @cons o _ _ _ _ x _ _ _ _ _ _ js _ hr _ _ _ ih =>
    obtain ⟨κ', rs, h1, h2⟩ := ih
    obtain ⟨κ, h3, h4⟩ := start o x.2.flatten.length
    obtain ⟨r', h5⟩ := reads_any hr fun i => (κ i).2
    refine ⟨joined x.2.flatten.length κ κ', _, ?_, jobsRead_joined h5 h2⟩
    have := h3.joined (n' := (stmtsOf js).length) (κ' := κ') (j := e) (by simpa only [Nat.add_assoc] using h1) (Nat.le_refl _) fun i _ => Nat.le_of_eq (h4 i)
    simpa [stmtsOf] using this

/-- **From the written jobs of a node to the statements that were read for them.** Nothing is said of a written job that has an outcome without a meaning.

題名: 書かれたジョブの 1 つずつが、読んだジョブと対応し、ジョブとともに終わるテーブルの名前を後のジョブが使わないなら、書かれたジョブを順に行うどの実行にも、読んだ文ごとに 1 つずつの、ジョブをまたいで後戻りしない時刻と、その時刻に選べる意味があって、
その意味の下で、読んだジョブを順に行っても、同じテーブルで終わりうるか、失敗しうる。書かれたどれかのジョブが、失敗するか、いつまでも終わらないとき、読んだものは失敗しうる

変数:
* `W` — ジョブの周り
* `S` — 前から在るテーブルとビューの内容
* `rd`、`wr` — 読んでよい名前と、書いてよい名前
* `lasts` — ジョブの後に残るものの名前。例: データセットの名前が付いたテーブル
* `Can` — 文の番号と時刻ごとの、選べる意味。番号は、ジョブをまたいで数える
* `P0`、`G` — 値を持つためだけの名前と、文と条件の始まる前に消えていてよい行
* `o` — 前のジョブのために読んだ文の数。最初のジョブでは 0
* `P`、`Γ` — 最初のジョブが使わない名前と、その前に見えるもの
* `codes` — 書かれたジョブ
* `ps`、`js` — ジョブの文字列から作ったスクリプトと、ジョブごとに読んだ文
* `m` — 始まりの状態
* `s` — 読んだものの始まりの状態と時刻 -/
theorem jobs_permit {S : Meaning → Tables} {rd wr : String → Prop} {lasts : String → Bool} {Can : Nat → Nat → Meaning → Prop} {P0 : String → Bool} {G : Meaning → String → List Value → Prop}
    (hG : ∀ i k M, Can i k M → ∀ n r, W.Off P0 k n r → G M n r) (hC : ∀ i k, ∃ M, Can i k M) (hS : W.Still rd wr S) {o : Nat} {P : String → Bool} {Γ : Scene} {codes : List Leg} {ps : List (Flow α)} {js : List (ReadJob α)}
    (h : JobsMatched W S rd wr lasts Can o P Γ codes ps js) (h0 : ∀ n, P0 n = true → P n = true) {m : Memory} {s : State × Nat} (hl : Level W S P wr Γ m s) :
    (∀ t, Chained W lasts codes m t → ∃ κ, Timed (fun i => Can (o + i)) s.2 (stmtsOf js).length κ ∧ ∃ rs, JobsRead (mark 0) ((List.range (stmtsOf js).length).map fun i => (κ i).2) ps js rs ∧
        ((∃ u, endsAll (losing G (readings α) W.there S) rs s.1 (.on u) ∧ ∃ j Q Δ, Level W S Q wr Δ t (u, j) ∧ (∀ n, P0 n = true → Q n = true) ∧ s.2 ≤ j ∧ ∀ i < (stmtsOf js).length, (κ i).1 ≤ j) ∨
          ∃ u, endsAll (losing G (readings α) W.there S) rs s.1 (.fail u))) ∧
      (ChainFails W lasts codes m → ∃ κ, Timed (fun i => Can (o + i)) s.2 (stmtsOf js).length κ ∧ ∃ rs, JobsRead (mark 0) ((List.range (stmtsOf js).length).map fun i => (κ i).2) ps js rs ∧
        ∃ u, endsAll (losing G (readings α) W.there S) rs s.1 (.fail u)) := by
  induction h generalizing m s with
  | nil =>
    refine ⟨fun t ht => ?_, nofun⟩
    cases ht
    obtain ⟨κ, rs, h1, h2⟩ := (JobsMatched.nil (W := W) (S := S) (rd := rd) (wr := wr) (lasts := lasts) (Can := Can) (o := _) (P := P) (Γ := Γ) (α := α)).reads hC s.2
    cases h2
    exact ⟨κ, h1, [], rfl, .inl ⟨s.1, rfl, s.2, _, _, hl, h0, Nat.le_refl _, nofun⟩⟩
  | @cons o P Γ c p x r Γ' P' Γ'' cs ps js hP hr hm hb hrest ih =>
    have total : (stmtsOf (x :: js)).length = x.2.flatten.length + (stmtsOf js).length := by simp [stmtsOf]
    have one := fun k => job_permits (fun i k M hM n r hg => hG _ k M hM n r ⟨Bool.eq_false_iff.2 fun e => (by have := h0 n e; rw [hg.1] at this; cases this), hg.2⟩) (fun i k => hC (o + i) k) hS hP hr hm hl k
    -- a failure of this job is one of all, whatever the later ones would be
    have fails : ∀ {κ r'}, Timed (fun i => Can (o + i)) s.2 x.2.flatten.length κ → p.Reads (mark 0) false (withMeanings ((List.range x.2.flatten.length).map fun i => (κ i).2) x.2) r' →
        (∃ u, r'.Ends (losing G (readings α) W.there S) s.1 (.fail u)) → ∃ κ, Timed (fun i => Can (o + i)) s.2 (stmtsOf (x :: js)).length κ ∧ ∃ rs, JobsRead (mark 0) ((List.range (stmtsOf (x :: js)).length).map fun i => (κ i).2) (p :: ps) (x :: js) rs ∧
        ∃ u, endsAll (losing G (readings α) W.there S) rs s.1 (.fail u) := by
      rintro κ r' h1 h2 ⟨u, h3⟩
      obtain ⟨e, he, he'⟩ := times_bound (fun i => (κ i).1) s.2 x.2.flatten.length
      obtain ⟨κ', rs, h4, h5⟩ := hrest.reads hC e
      refine ⟨joined x.2.flatten.length κ κ', ?_, _, jobsRead_joined h2 h5, u, .inl ⟨u, rfl, h3⟩⟩
      rw [total]; exact h1.joined (by simpa only [Nat.add_assoc] using h4) he he'
    refine ⟨fun t ht => ?_, fun ht => ?_⟩
    · obtain ⟨k, v, w, h1, h2, h3⟩ := ht
      obtain ⟨κ, h4, r', h5, h6 | h6⟩ := (one k).1 v h1
      · obtain ⟨u, h7, j, h8, h9, h10⟩ := h6
        obtain ⟨κ', g1, rs, g2, g3⟩ := (ih (fun n hn => hb.more n (h0 n hn)) (h8.handed hb h2)).1 t h3
        refine ⟨joined x.2.flatten.length κ κ', ?_, _, jobsRead_joined h5 g2, ?_⟩
        · rw [total]; exact h4.joined (by simpa only [Nat.add_assoc] using g1) h9 h10
        · rcases g3 with ⟨u', g4, j', Q, Δ, g5, g6, g7, g8⟩ | ⟨u', g4⟩
          · refine .inl ⟨u', .inr ⟨u, h7, g4⟩, j', Q, Δ, g5, g6, Nat.le_trans h9 g7, fun i hi => ?_⟩
            unfold joined
            split
            · exact Nat.le_trans (h10 i ‹_›) g7
            · exact g8 _ (by omega)
          · exact .inr ⟨u', .inr ⟨u, h7, g4⟩⟩
      · obtain ⟨κ, h1, rs, h2, h3⟩ := fails h4 h5 h6
        exact ⟨κ, h1, rs, h2, .inr h3⟩
    · rcases ht with ht | ⟨k, v, w, h1, h2, h3⟩
      · obtain ⟨k, z, h1, h2, h3⟩ : ∃ k o, c.code.Run W k m o ∧ o.halts (deep r.numbered m ≤ k) ∧ ∀ t, o ≠ .returned t := by
          rcases ht with ⟨k, t, h⟩ | ⟨k, t, h | h⟩ | h
          · exact ⟨k, _, h, trivial, nofun⟩
          · exact ⟨k, _, h, trivial, nofun⟩
          · exact ⟨k, _, h, trivial, nofun⟩
          · obtain ⟨k, hk, h⟩ := h (deep r.numbered m); exact ⟨k, _, h, hk, nofun⟩
        obtain ⟨κ, h4, r', h5, h6⟩ := job_halts (fun i k M hM n r hg => hG _ k M hM n r ⟨Bool.eq_false_iff.2 fun e => (by have := h0 n e; rw [hg.1] at this; cases this), hg.2⟩) (fun i k => hC (o + i) k) hS hP hr hm hl k _ h1 h2 h3
        exact fails h4 h5 h6
      · obtain ⟨κ, h4, r', h5, h6 | h6⟩ := (one k).1 v h1
        · obtain ⟨u, h7, j, h8, h9, h10⟩ := h6
          obtain ⟨κ', g1, rs, g2, u', g4⟩ := (ih (fun n hn => hb.more n (h0 n hn)) (h8.handed hb h2)).2 h3
          refine ⟨joined x.2.flatten.length κ κ', ?_, _, jobsRead_joined h5 g2, u', .inr ⟨u, h7, g4⟩⟩
          rw [total]; exact h4.joined (by simpa only [Nat.add_assoc] using g1) h9 h10
        · exact fails h4 h5 h6

end Flowtract.GoogleSql.Tree.Reference
