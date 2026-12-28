import Flowtract.GoogleSql.Tree.Script.Opens

/-!
# Flowtract.GoogleSql.Tree.Script.Outside — a table that a script never changes

`Script.Free` is told by a `Wear` which tables can lose rows and which others write. The declarations say it of every table; the proofs about the written list need it only of those the script
changes. For the rest it makes no difference: such a table is never in the state of the run (`Script.Free.under`), so every statement finds it as it is outside at that moment.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A B : Wear}

/-- 意味: 文 `c` が、テーブル `n` に何も残さないこと。`n` に触れないか、ほかの者も書く `n` の行を変えるか、在ると分かっている `n` に `CREATE TABLE IF NOT EXISTS` を送るかの、どれか。 -/
def Command.LeavesOut (E : String → Option Bool) (shared : List String) (n : String) (c : Command) : Prop :=
  c.touches n = false ∨ (∃ u, c.target? = some u ∧ u.name = n ∧ n ∈ shared) ∨ ∃ p, c.creates = some (n, .keep, p) ∧ E n = some true

theorem Step.Free.leavesOut {st st' : State} {C C' : Shapes} {x : Timed} {n : String} (hx : x.read.LeavesOut E A.shared n) (h : Step.Free D W E S A st C x (.ok (st', C'))) (h0 : st.lookup n = none) :
    st'.lookup n = none := by
  have skips : ∀ {p}, x.read.creates = some (n, .keep, p) → E n = some true → ¬ x.read.runs E st := fun {p} hc hE hr => by
    have : st.has E n p = some true := by simp only [State.has, h0, hE]; rfl
    cases hc' : x.read with
    | create | empty => rw [hc'] at hc hr; cases hc; exact hr.elim nofun fun h => h this
    | _ => rw [hc'] at hc; cases hc
  cases h with
  | @run rs a b =>
    split
    · exact h0
    · rename_i hs
      have hn : n ∉ x.read.writes := fun hw => by
        rcases hx with h | ⟨u, h1, h2, h3⟩ | ⟨p, h1, h2⟩
        · simp [Command.touches, hw] at h
        · exact hs (by unfold Wear.shares; rw [h1, Option.filter_some, ite_eq_left (by simpa [h2] using h3)]; rfl)
        · exact skips h1 h2 a
      have : ∀ (ws : List String) (rs : List (Option (List (List Value)))), n ∉ ws → (ws.zip rs ++ st).lookup n = st.lookup n := by
        intro ws
        induction ws with
        | nil => intro _ _; rfl
        | cons w ws ih =>
          intro rs h
          cases rs with
          | nil => rfl
          | cons r rs =>
            rw [List.zip_cons_cons, List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.2 fun e => h (List.mem_cons.2 (.inl e))]
            exact ih rs fun h' => h (.tail _ h')
      rw [this _ _ hn]; exact h0
  | idle a b =>
    generalize hc : x.read = c at a b hx
    cases b with
    | run h => exact absurd h a
    | keep => exact h0
    | @drop m q _ =>
      have : m ≠ n := fun e => by
        rcases hx with h | ⟨u, h1, -⟩ | ⟨p, h1, -⟩
        · simp [Command.touches, Command.dropped, e] at h
        · cases h1
        · cases h1
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm this)]; exact h0

/-- **Two accounts of which rows can go give the same runs**, if they agree on every table as long as the run is where it can be.

題名: 消えうる行の述べ方が 2 つあっても、実行の途中のどの状態でも同じ行を挙げ、行を変えるどの文についても、対象をほかの者も書くかどうかが同じなら、一方の実行は、他方の実行である

変数:
* `A`、`B` — どのテーブルの行が消えうるか
* `I` — 実行の途中の状態の性質。読んだ文と、行が消えることが保つ -/
theorem Script.Free.swap {I : State → Shapes → Prop} (hn : ∀ st C, I st C → B.now C st = A.now C st) (hg : ∀ n, A.given n → B.given n) (hs : ∀ w ∈ A.shared, w ∈ B.shared) {xs : List Timed}
    (h : ∀ x ∈ xs, (∀ u, x.read.target? = some u → u.name ∈ B.shared → u.name ∈ A.shared) ∧ ∀ u, x.changes = some u → u.name ∈ B.shared → u.name ∈ A.shared)
    (h1 : ∀ x ∈ xs, ∀ st C st' C', I st C → Step.Free D W E S A st C x (.ok (st', C')) → I st' C') (h2 : ∀ x st C st', I st C → A.Gap W C x st st' → I st' C)
    {st : State} {C : Shapes} {res : State × Option Err} (h0 : I st C) (hr : Script.Free D W E S A st C xs res) : Script.Free D W E S B st C xs res := by
  have dated : ∀ {st : State} {C : Shapes} {T}, I st C → A.Dated C st T → B.Dated C st T := fun {st C T} h0 h n f t a b c =>
    h n f t (fun e g => a e (hg n g)) (hn st C h0 ▸ b) c
  have meets : ∀ {st : State} {x : Timed}, (∀ u, x.changes = some u → u.name ∈ B.shared → u.name ∈ A.shared) → A.Meets S st x → B.Meets S st x := fun hx h u a b => h u a (hx u a b)
  have shares : ∀ {c : Command}, (∀ u, c.target? = some u → u.name ∈ B.shared → u.name ∈ A.shared) → B.shares c = A.shares c := fun {c} hc => by
    unfold Wear.shares
    cases hu : c.target? with
    | none => rfl
    | some u =>
      have : B.shared.contains u.name = A.shared.contains u.name := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact ⟨hc u hu, hs _⟩
      rw [Option.filter_some, Option.filter_some, this]
  have step : ∀ {st : State} {C : Shapes} {x : Timed} {r}, I st C → (∀ u, x.read.target? = some u → u.name ∈ B.shared → u.name ∈ A.shared) →
      Step.Free D W E S A st C x r → Step.Free D W E S B st C x r := fun h0 hx h => by
    cases h with
    | run a b => rw [← shares hx]; exact .run a (hn _ _ h0 ▸ b)
    | fail a b => exact .fail a (hn _ _ h0 ▸ b)
    | idle a b => exact .idle a b
    | refused a b => exact .refused a b
  induction hr with
  | done => exact .done
  | @next st C x xs st1 C1 st2 res a b c d e _ ih =>
    obtain ⟨k1, k2⟩ := h x (.head _)
    have i1 := h1 x (.head _) _ _ _ _ h0 c
    have i2 := h2 _ _ _ _ i1 e
    refine .next (dated h0 a) (meets k2 b) (step h0 k1 c) (dated i1 d) ?_ (ih (fun x hx => h x (.tail _ hx)) (fun x hx => h1 x (.tail _ hx)) i2)
    unfold Wear.Gap at e ⊢
    rw [hn _ _ i1]; exact e
  | stop a b c =>
    obtain ⟨k1, k2⟩ := h _ (.head _)
    exact .stop (dated h0 a) (meets k2 b) (step h0 k1 c)

theorem Wear.Gap.none {C : Shapes} {x : Timed} {st st' : State} (h : A.Gap W C x st st') {n : String} (h0 : st.lookup n = none) : st'.lookup n = none := by
  unfold Wear.Gap at h
  split at h
  · rw [h]; exact h0
  · rcases h n with e | ⟨_, _, _, _, e, _⟩
    · rw [e]; exact h0
    · rw [h0] at e; cases e

/-- 題名: スクリプトが何も残さないテーブルの期限が何であっても、読んだとおりの文の実行は同じである

変数:
* `A`、`B` — どのテーブルの行が消えうるか。違うのは、スクリプトが何も残さないテーブル `still` の期限と、行を変えないテーブルを、ほかの者も書くとするかどうかだけである
* `h` — 文のどれも、`still` のテーブルに何も残さず、`B.shared` だけに在るテーブルの行を変えない -/
theorem Script.Free.under {still : String → Prop} (ho : B.out = A.out) (hg : ∀ n, A.given n → B.given n) (hs : ∀ w ∈ A.shared, w ∈ B.shared) (ha : ∀ n, ¬ still n → B.age n = A.age n) {xs : List Timed}
    (h : ∀ x ∈ xs, (∀ n, still n → x.read.LeavesOut E A.shared n) ∧ (∀ u, x.read.target? = some u → u.name ∈ B.shared → u.name ∈ A.shared) ∧ ∀ u, x.changes = some u → u.name ∈ B.shared → u.name ∈ A.shared)
    {st : State} {C : Shapes} {res : State × Option Err} (h0 : ∀ n, still n → st.lookup n = none) (hr : Script.Free D W E S A st C xs res) : Script.Free D W E S B st C xs res :=
  hr.swap (I := fun st _ => ∀ n, still n → st.lookup n = none) (fun st C h0 => funext fun n => by
      unfold Wear.now
      by_cases hn : still n
      · rw [h0 n hn, ho]; rfl
      · rw [ha n hn, ho]) hg hs (fun x hx => (h x hx).2)
    (fun x hx _ _ _ _ h0 c n hn => c.leavesOut ((h x hx).1 n hn) (h0 n hn)) (fun _ _ _ _ h0 e n hn => e.none (h0 n hn)) h0

/-- 題名: 操作がどの文でも書かないテーブルの期限が何であっても、読んだとおりの文の実行は同じである。消すだけのテーブルについても成り立つ

変数:
* `A`、`B` — どのテーブルの行が消えうるか。違うのは、どの文も書かないテーブル `still` の期限だけである -/
theorem Script.Free.unwritten {still : String → Prop} (ho : B.out = A.out) (hg : ∀ n, A.given n → B.given n) (hs : B.shared = A.shared) (ha : ∀ n, ¬ still n → B.age n = A.age n) {xs : List Timed}
    (h : ∀ x ∈ xs, ∀ n, still n → n ∉ x.read.writes) {st : State} {C : Shapes} {res : State × Option Err} (h0 : ∀ n, still n → C n = none) (hr : Script.Free D W E S A st C xs res) :
    Script.Free D W E S B st C xs res :=
  hr.swap (I := fun _ C => ∀ n, still n → C n = none) (fun st C h0 => funext fun n => by
      unfold Wear.now
      by_cases hn : still n
      · rw [h0 n hn, ho]; rfl
      · rw [ha n hn, ho]) hg (fun _ h => hs ▸ h) (fun _ _ => ⟨fun _ _ h => hs ▸ h, fun _ _ h => hs ▸ h⟩)
    (fun x hx _ _ _ _ h0 c n hn => by
      cases c with
      | idle => exact h0 n hn
      | run =>
        unfold Shapes.after
        cases hc : x.read.shape? with
        | none => exact h0 n hn
        | some s => exact (ite_eq_right (Command.shape_apart (h x hx n hn) hc)).trans (h0 n hn)) (fun _ _ _ _ h0 _ => h0) h0
end

/-- The table that a computation is marked with is the target of a statement of the list. -/
theorem Grouped.changes : ∀ {xs : List Timed}, Grouped xs → ∀ {x : Timed}, x ∈ xs → ∀ {u}, x.changes = some u → ∃ m ∈ xs, m.read.target? = some u
  | _, .rest h, x, hx, u, hu => by rw [(h x hx).2] at hu; cases hu
  | _, .statement (ps := ps) (m := m) (xs := xs) _ h _ hg, x, hx, u, hu => by
    rcases List.mem_append.1 hx with h1 | h1
    · exact ⟨m, List.mem_append_right _ (.head _), ((h x (List.mem_append_left _ h1)).1).symm.trans hu⟩
    · rcases List.mem_cons.1 h1 with rfl | h1
      · exact ⟨x, hx, ((h x (List.mem_append_right _ (.head _))).1).symm.trans hu⟩
      · obtain ⟨n, a, b⟩ := hg.changes h1 hu
        exact ⟨n, List.mem_append_right _ (.tail _ a), b⟩

theorem planFits_all {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} {E : String → Option Bool} : ∀ {cs : List Command} {k : Known}, planFits ws names age outs E k cs = true →
    ∀ c ∈ cs, ∃ k, c.placeable ws names outs E k = true
  | c :: cs, k, h, d, hd => by
    simp only [planFits, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨k, h.1.1.1⟩
    · exact planFits_all h.2 d hd

end Flowtract.GoogleSql.Tree
