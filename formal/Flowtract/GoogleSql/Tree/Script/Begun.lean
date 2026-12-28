import Flowtract.GoogleSql.Tree.Script.Equiv

/-!
# Flowtract.GoogleSql.Tree.Script.Begun — a statement that makes a missing table without rows

`CREATE TABLE IF NOT EXISTS t (…)` before the first statement that reads `t`. Where there is no table `t`, the script has the outcomes that the same script without the statement has
where `t` is there and has no rows; where `t` is there, those of the script without it. So the pipeline can be stated with the contents that `t` has from then on, and
the statement leaves nothing to convert (`Scope.beginOf`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

variable {E E' : String → Option Bool} {S S' : Meaning → Tables} {t : String}

/-- 意味: 2 つの状態で、テーブル `n` を読んだ結果も、在るかどうかも同じこと。`E` と `S` は、それぞれのスクリプトの前に在るかどうかと、その内容。 -/
def State.Alike (E E' : String → Option Bool) (S S' : Meaning → Tables) (st st' : State) (n : String) : Prop :=
  (∀ M, st.tables (S M) n = st'.tables (S' M) n) ∧ ∀ p, st.has E n p = st'.has E' n p

theorem State.Alike.symm {st st' : State} {n : String} (h : State.Alike E E' S S' st st' n) : State.Alike E' E S' S st' st n := ⟨fun M => (h.1 M).symm, fun p => (h.2 p).symm⟩

/-- What a statement writes is what both states have from then on. -/
theorem State.Alike.append {st st' : State} {n : String} (h : State.Alike E E' S S' st st' n) (new : State) : State.Alike E E' S S' (new ++ st) (new ++ st') n := by
  unfold State.Alike State.tables State.has at h ⊢
  simp only [List.lookup_append]
  cases new.lookup n with
  | none => simpa using h
  | some v => exact ⟨fun _ => by cases v <;> rfl, fun _ => rfl⟩

theorem Command.runs_alike {st st' : State} {c : Command} (h : ∀ n p m, c.creates = some (n, m, p) → st.has E n p = st'.has E' n p) (hr : c.runs E st) : c.runs E' st' := by
  cases c with
  | create n m p q => exact hr.imp id fun hr => by rwa [← h n p m rfl]
  | empty n m p cs => exact hr.imp id fun hr => by rwa [← h n p m rfl]
  | drop => exact hr
  | _ => trivial

/-- 意味: 文 `c` が、テーブル `t` を読まず、変えず、作らず、消しもしないこと。 -/
def Command.spares (t : String) (c : Command) : Bool := c.only (· != t) && !(c.writes ++ c.dropped).contains t

theorem step_alike {M : Meaning} {T T' : Tables} {st st' : State} {c : Command} (hT : ∀ res, Command.Ev M (st.tables T) c res → Command.Ev M (st'.tables T') c res)
    (hE : ∀ n p, n ∈ c.writes ++ c.dropped → st.has E n p = st'.has E' n p) : ∀ {res}, Step.Ev M E T st c res →
      ∃ res', Step.Ev M E' T' st' c res' ∧ ((∃ new, res = .ok (new ++ st) ∧ res' = .ok (new ++ st') ∧ ∀ x ∈ new, x.1 ∈ c.writes ++ c.dropped) ∨ ∃ e, res = .error e ∧ res' = .error e) := by
  have made : ∀ {n p m}, c.creates = some (n, m, p) → n ∈ c.writes ++ c.dropped := by
    intro n p m h; cases c <;> cases h <;> simp [Command.writes]
  have hr := Command.runs_alike (E := E) (E' := E') (st := st) (st' := st') (c := c) fun n p m h => hE n p (made h)
  intro res h
  cases h with
  | @run _ rs h1 h2 => exact ⟨_, .run (hr h1) (hT _ h2), .inl ⟨_, rfl, rfl, fun x hx => List.mem_append_left _ (List.of_mem_zip hx).1⟩⟩
  | fail h1 h2 => exact ⟨_, .fail (hr h1) (hT _ h2), .inr ⟨_, rfl, rfl⟩⟩
  | there h1 h2 => exact ⟨_, .there h1 (by rwa [← hE _ _ (made h1)]), .inr ⟨_, rfl, rfl⟩⟩
  | keep h1 h2 => exact ⟨_, .keep h1 (by rwa [← hE _ _ (made h1)]), .inl ⟨[], rfl, rfl, by simp⟩⟩
  | @drop n quiet h1 =>
    exact ⟨_, .drop (h1.imp id fun h => by rwa [← hE n false (by simp [Command.dropped])]), .inl ⟨[(n, none)], rfl, rfl, by simp [Command.dropped]⟩⟩
  | @dropErr n h1 => exact ⟨_, .dropErr (by rwa [← hE n false (by simp [Command.dropped])]), .inr ⟨_, rfl, rfl⟩⟩

/-- Where all that a statement can see is alike, so are the outcomes. -/
theorem script_alike {cs : List (Meaning × Command)} {st st' : State} {out : State × Option Err} (h : Script.Ev E S st cs out) (hs : ∀ n, State.Alike E E' S S' st st' n) :
    ∃ out', Script.Ev E' S' st' cs out' ∧ out'.2 = out.2 ∧ ∀ n, State.Alike E E' S S' out.1 out'.1 n := by
  induction h generalizing st' with
  | done => exact ⟨_, .done, rfl, hs⟩
  | @next st M c st1 cs out h1 _ ih =>
    obtain ⟨r, h3, ⟨new, h4, rfl, -⟩ | ⟨e, h4, -⟩⟩ := step_alike (E' := E') (st' := st') (T' := S' M) (fun res h => by rwa [← funext fun n => (hs n).1 M]) (fun n p _ => (hs n).2 p) h1
    · cases h4
      obtain ⟨out', h5, h6⟩ := ih fun n => (hs n).append new
      exact ⟨out', .next h3 h5, h6⟩
    · cases h4
  | @stop st M c cs e h1 =>
    obtain ⟨r, h3, ⟨_, h4, -⟩ | ⟨e, h4, rfl⟩⟩ := step_alike (E' := E') (st' := st') (T' := S' M) (fun res h => by rwa [← funext fun n => (hs n).1 M]) (fun n p _ => (hs n).2 p) h1
    · cases h4
    · cases h4; exact ⟨_, .stop h3, rfl, hs⟩

/-- 意味: 2 つのスクリプトの結果が、終わり方も、`t` のほかのテーブルの内容も同じで、エラーで終わったのでなければ、`t` の内容も同じこと。 -/
def SameEnd (E E' : String → Option Bool) (S S' : Meaning → Tables) (t : String) (out out' : State × Option Err) : Prop :=
  out'.2 = out.2 ∧ (∀ n, n ≠ t → State.Alike E E' S S' out.1 out'.1 n) ∧ (out.2 = none → State.Alike E E' S S' out.1 out'.1 t)

theorem SameEnd.symm {out out' : State × Option Err} (h : SameEnd E E' S S' t out out') : SameEnd E' E S' S t out' out :=
  ⟨h.1.symm, fun n hn => (h.2.1 n hn).symm, fun he => (h.2.2 (h.1 ▸ he)).symm⟩

theorem spared_ev {M : Meaning} {T T' : Tables} {c : Command} (hw : t ≠ Core.workName) (hc : c.only (· != t) = true) (h : ∀ n, n ≠ t → T n = T' n) {res} (he : Command.Ev M T c res) :
    Command.Ev M T' c res := by
  have hs : ∀ {T : Tables}, (∀ n, n ≠ t → T n = T' n) → SameTables (· != t) id T T' := fun h => ⟨fun n hn r => by rw [h n (by simpa using hn)]; rfl, by simpa using hw.symm, rfl⟩
  exact (Command.ev_rename (hs fun _ _ => rfl) (τ := id) (fun _ _ => rfl) hc).2 ((Command.ev_rename (hs h) (τ := id) (fun _ _ => rfl) hc).1 he)

/-- The part before the statement does nothing with the table, so that it does not matter whether it is there. -/
theorem script_before {cs1 cs2 cs3 : List (Meaning × Command)} (hw : t ≠ Core.workName) (hc : ∀ x ∈ cs1, x.2.spares t = true) {st st' : State}
    (hs : ∀ n, n ≠ t → State.Alike E E' S S' st st' n) (h1 : st.lookup t = none) (h1' : st'.lookup t = none)
    (hr : ∀ {st st' : State} {out}, (∀ n, n ≠ t → State.Alike E E' S S' st st' n) → st.lookup t = none → st'.lookup t = none → Script.Ev E S st cs2 out →
      ∃ out', Script.Ev E' S' st' cs3 out' ∧ SameEnd E E' S S' t out out') {out} (h : Script.Ev E S st (cs1 ++ cs2) out) :
    ∃ out', Script.Ev E' S' st' (cs1 ++ cs3) out' ∧ SameEnd E E' S S' t out out' := by
  induction cs1 generalizing st st' with
  | nil => exact hr hs h1 h1' h
  | cons x cs1 ih =>
    obtain ⟨M, c⟩ := x
    obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.1 (hc _ List.mem_cons_self)
    have hn : t ∉ c.writes ++ c.dropped := by simpa using hc2
    have step := fun {res} => step_alike (M := M) (E := E) (E' := E') (st := st) (st' := st') (T := S M) (T' := S' M) (c := c) (fun _ => spared_ev hw hc1 fun n hn => (hs n hn).1 M)
      (fun n p hm => (hs n (fun e => hn (e ▸ hm))).2 p) (res := res)
    have away : ∀ {new st : State}, (∀ x ∈ new, x.1 ∈ c.writes ++ c.dropped) → st.lookup t = none → (new ++ st).lookup t = none := by
      intro new st h h0
      rw [List.lookup_append, h0, List.lookup_eq_none_iff.2 fun x hx => ?_]; · rfl
      exact bne_iff_ne.2 fun (e : t = x.1) => hn (by rw [e]; exact h x hx)
    cases h with
    | next h2 h3 =>
      obtain ⟨r, h4, ⟨new, h5, rfl, h6⟩ | ⟨e, h5, -⟩⟩ := step h2
      · cases h5
        obtain ⟨out', h7, h8⟩ := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (fun n hn => (hs n hn).append new) (away h6 h1) (away h6 h1') h3
        exact ⟨out', .next h4 h7, h8⟩
      · cases h5
    | stop h2 =>
      obtain ⟨r, h4, ⟨_, h5, -⟩ | ⟨e, h5, rfl⟩⟩ := step h2
      · cases h5
      · cases h5; exact ⟨_, .stop h4, rfl, hs, nofun⟩

/-- **The safeguard of a first run.** A reader that makes the table where it is missing, before it reads it, finds a table without rows. This is what the pipeline states for the contents of
earlier runs in that case (`Adapter.emptyQuery`); in the pipeline these contents have a name of their own.

題名: `CREATE TABLE IF NOT EXISTS t (…)` より前の文が `t` に触れないスクリプトは、`t` が無いときには、`t` が在って行が無いときの、その文を除いたスクリプトと同じ結果になり、`t` が在るときには、その文を除いたスクリプトと同じ結果になる

結果とは、エラーで終わるかどうかと、テーブルの内容である。許される結果の、どちらの向きにも言える。`t` が無いときに、その文に着く前にエラーで終われば、`t` は無いままなので、`t` の内容だけは比べない。

述べていないこと: 分割とクラスタ化、列の制限と既定の値。文が、それを変えうるものを書いていないことは、読み取りが確かめる（`Scope.beginOf`）。

変数:
* `E`、`E'` — スクリプトの前に、テーブルが在るかどうか
* `S`、`S'` — スクリプトの前の、テーブルの内容
* `t` — 前までの実行が残した内容を読むテーブル。例: `p.mart.final`
* `M` — 文が使う関数の意味
* `cols` — 文に書かれた列
* `cs1`、`cs2` — 前の文と、後の文 -/
theorem begun_script {M : Meaning} {cols : List Col} {cs1 cs2 : List (Meaning × Command)} (hw : t ≠ Core.workName) (hc : ∀ x ∈ cs1, x.2.spares t = true) :
    (E t = some false → E' t = some true → (∀ n, n ≠ t → E n = E' n ∧ ∀ M, S M n = S' M n) → (∀ M, S' M t = fun r => r = .ok []) →
      (∀ out, Script.Ev E S [] (cs1 ++ (M, .empty t .keep false cols) :: cs2) out → ∃ out', Script.Ev E' S' [] (cs1 ++ cs2) out' ∧ SameEnd E E' S S' t out out') ∧
        ∀ out', Script.Ev E' S' [] (cs1 ++ cs2) out' → ∃ out, Script.Ev E S [] (cs1 ++ (M, .empty t .keep false cols) :: cs2) out ∧ SameEnd E E' S S' t out out') ∧
    (E t = some true →
      (∀ out, Script.Ev E S [] (cs1 ++ (M, .empty t .keep false cols) :: cs2) out → ∃ out', Script.Ev E S [] (cs1 ++ cs2) out' ∧ SameEnd E E S S t out out') ∧
        ∀ out', Script.Ev E S [] (cs1 ++ cs2) out' → ∃ out, Script.Ev E S [] (cs1 ++ (M, .empty t .keep false cols) :: cs2) out ∧ SameEnd E E S S t out out') := by
  have lift : ∀ {E E' : String → Option Bool} {S S' : Meaning → Tables} {st st' : State} {cs out}, (∀ n, State.Alike E E' S S' st st' n) → Script.Ev E S st cs out →
      ∃ out', Script.Ev E' S' st' cs out' ∧ SameEnd E E' S S' t out out' := fun hs h => by
    obtain ⟨out', h1, h2, h3⟩ := script_alike h hs
    exact ⟨out', h1, h2, fun n _ => h3 n, fun _ => h3 t⟩
  have runs : ∀ {E : String → Option Bool} {st : State} {T : Tables}, E t = some false → st.lookup t = none →
      Step.Ev M E T st (.empty t .keep false cols) (.ok ((t, some []) :: st)) := fun {E st T} h h1 =>
    .run (c := .empty t .keep false cols) (rs := [[]]) (.inr (by simp [State.has, h1, h])) .empty
  have only : ∀ {E : String → Option Bool} {st : State} {T : Tables} {res}, E t = some false → st.lookup t = none →
      Step.Ev M E T st (.empty t .keep false cols) res → res = .ok ((t, some []) :: st) := fun {E st T res} h h1 h2 => by
    cases h2 with
    | run _ h3 => cases h3; rfl
    | fail _ h3 => cases h3
    | there h3 => cases h3
    | keep h3 h4 => cases h3; exact absurd (by simp [State.has, h1, h]) h4
  have keeps : ∀ {E : String → Option Bool} {st : State} {T : Tables} {res}, E t = some true → st.lookup t = none →
      (Step.Ev M E T st (.empty t .keep false cols) res ↔ res = .ok st) := fun {E st T res} h h1 => by
    constructor
    · intro h2
      cases h2 with
      | run h3 => exact absurd h3 (by simp [Command.runs, State.has, h1, h])
      | fail _ h3 => cases h3
      | there h3 => cases h3
      | keep => rfl
    · rintro rfl; exact .keep rfl (by simp [State.has, h1, h])
  constructor
  · intro h1 h2 h3 h4
    have start : ∀ n, n ≠ t → State.Alike E E' S S' [] [] n := fun n hn => ⟨fun M => (h3 n hn).2 M, fun p => by simp [State.has, (h3 n hn).1]⟩
    have made : ∀ {st st' : State}, (∀ n, n ≠ t → State.Alike E E' S S' st st' n) → st'.lookup t = none → ∀ n, State.Alike E E' S S' ((t, some []) :: st) st' n := by
      intro st st' hs h0 n
      by_cases hn : n = t
      · subst hn
        exact ⟨fun M => by funext r; simp [State.tables, h0, h4], fun p => by simp [State.has, h0, h2]⟩
      · have hb : (n == t) = false := beq_false_of_ne hn
        exact ⟨fun M => by rw [← (hs n hn).1 M]; funext r; simp only [State.tables, List.lookup_cons, hb], fun p => by rw [← (hs n hn).2 p]; simp only [State.has, List.lookup_cons, hb]⟩
    refine ⟨fun out h => script_before hw hc start rfl rfl (fun hs a a' h => ?_) h, fun out' h => ?_⟩
    · cases h with
      | next h5 h6 => cases only h1 a h5; exact lift (made hs a') h6
      | stop h5 => cases only h1 a h5
    · obtain ⟨out, h5, h6⟩ := script_before (E := E') (E' := E) (S := S') (S' := S) hw hc (fun n hn => (start n hn).symm) rfl rfl (cs3 := (M, .empty t .keep false cols) :: cs2)
        (fun hs a a' h => by
          obtain ⟨out, h5, h6⟩ := lift (fun n => (made (fun n hn => (hs n hn).symm) a n).symm) h
          exact ⟨out, .next (runs h1 a') h5, h6⟩) h
      exact ⟨out, h5, h6.symm⟩
  · intro h1
    have refl : ∀ n, n ≠ t → State.Alike E E S S [] [] n := fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
    have whole : ∀ {st st' : State}, (∀ n, n ≠ t → State.Alike E E S S st st' n) → st.lookup t = none → st'.lookup t = none → ∀ n, State.Alike E E S S st st' n := by
      intro st st' hs a a' n
      by_cases hn : n = t
      · subst hn; exact ⟨fun M => by funext r; simp [State.tables, a, a'], fun p => by simp [State.has, a, a']⟩
      · exact hs n hn
    refine ⟨fun out h => script_before hw hc refl rfl rfl (fun hs a a' h => ?_) h, fun out' h => ?_⟩
    · cases h with
      | next h5 h6 => cases (keeps h1 a).1 h5; exact lift (whole hs a a') h6
      | stop h5 => cases (keeps h1 a).1 h5
    · obtain ⟨out, h5, h6⟩ := script_before hw hc refl rfl rfl (cs3 := (M, .empty t .keep false cols) :: cs2)
        (fun hs a a' h => by
          obtain ⟨out, h5, h6⟩ := lift (whole hs a a') h
          exact ⟨out, .next ((keeps h1 a').2 rfl) h5, h6⟩) h
      exact ⟨out, h5, h6.symm⟩

end Flowtract.GoogleSql.Tree
