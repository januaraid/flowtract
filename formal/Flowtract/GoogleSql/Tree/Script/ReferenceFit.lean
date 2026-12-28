import Flowtract.GoogleSql.Tree.Script.ReferenceStraight
import Flowtract.GoogleSql.Tree.Script.Followed

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceFit — the written rows fit the columns that a table has at the place

The columns of a table can change on the way through a script: CREATE OR REPLACE makes it again, ALTER TABLE adds or drops a column. That the rows a script wrote fit the columns of their table is therefore a condition on a place
of the script (`Scene.holds`), not one on the whole script. This module gives that condition (`Laid`), shows that a statement that writes rows of the columns keeps it (`command_laid`), and how it is put anew where a statement
changes the columns (`Matched.made`, `Matched.altered`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

theorem Thinned.of_mem {g : List Value → Prop} {l l' : List (List Value)} (h : Thinned g l l') {r : List Value} (hr : r ∈ l') : r ∈ l := by
  induction h with
  | nil => exact hr
  | keep _ ih => exact (List.mem_cons.1 hr).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (ih h)
  | lose _ _ ih => exact List.mem_cons_of_mem _ (ih hr)

/-- `made` tells the tables that the script has written on every way to the place. Of those, the content from before the script is not asked about (`Undoes.before`): after ALTER TABLE it does not have the columns the table has now.

意味: `ts` のテーブルの、列とともに分かっていること。スクリプトが書いたなら、行はその列に合い、2 番目が真なら、スクリプトがそこまでに書いている。ほかのテーブルについては、何も言わない。 -/
def Laid (ts : List (Target × Bool)) : AtPlace where
  of n x := ∀ t ∈ ts, t.1.name = n → (t.2 = true → x ≠ none) ∧ ∀ K, x = some (some K) → t.1.Fits K
  fewer h h1 t ht hn := ⟨fun _ => nofun, fun K e r hr => by cases e; exact (h1 t ht hn).2 _ rfl r (h.of_mem hr)⟩

/-- 意味: `J` のうち、名前が `n` でないテーブルについての部分。 -/
def AtPlace.except (J : AtPlace) (n : String) : AtPlace := ⟨fun k x => k ≠ n → J k x, fun h h1 hk => J.fewer h (h1 hk)⟩

theorem writes_name {t : Target} : ∀ {c : Command}, c.Writes t → c.writes = [t.name] ∧ c.dropped = [] ∧ ∀ n p, c.creates ≠ some (n, .keep, p)
  | .dml .., h => ⟨by rw [← h.1]; rfl, rfl, nofun⟩
  | .create .., h => ⟨by rw [← h.1]; rfl, rfl, fun _ _ e => by cases e; exact h.2.1 rfl⟩
  | .empty .., h => ⟨by rw [← h.1]; rfl, rfl, fun _ _ e => by cases e; exact h.2 rfl⟩
  | .gated _ c, h => ⟨(writes_name (c := c) h).1, (writes_name (c := c) h).2.1, nofun⟩
  | .drop .., h | .set .., h | .assert _, h | .query .., h => h.elim

/-- 題名: 列の値の行だけを書く文が残す行は、いつもテーブルの列に合う

変数:
* `c` — 文
* `t` — 書くテーブルと、その列
* `J` — 内容の条件。`t` に合う行なら、どの内容でも当たる -/
theorem command_leaves {c : Command} {t : Target} {J : String → Option (List (List Value)) → Prop} (h : c.Writes t) (hJ : ∀ K, t.Fits K → J t.name (some K)) : c.Leaves J := by
  obtain ⟨h1, h2, _⟩ := writes_name h
  refine ⟨fun n hn => (by rw [h2] at hn; cases hn), fun M T rs he p hp => ?_⟩
  obtain ⟨K, rfl, h3⟩ := command_fits he h
  rw [h1] at hp
  cases List.mem_singleton.1 hp
  exact hJ K h3

/-- 題名: 同じ名前のテーブルが同じ列を持つなら、列の値の行だけを書く文は、書いた行が列に合うことを保つ -/
theorem command_laid {c : Command} {t : Target} {ts : List (Target × Bool)} (h : c.Writes t) (hu : ∀ u ∈ ts, u.1.name = t.name → u.1.cols.length = t.cols.length ∧ u.1.types = t.types) : c.Leaves (Laid ts).written :=
  command_leaves h fun K hK u hm hn => ⟨fun _ => nofun, fun K' e r hr => by
    cases e; obtain ⟨h1, h2⟩ := hu u hm hn
    rw [h1, h2]; exact hK r hr⟩

/-- 題名: `DROP TABLE` は、書いた行が列に合うことを保つ。消した後には、合わない行も無い -/
theorem drop_laid {n : String} {quiet : Bool} {ts : List (Target × Bool)} : (Command.drop n quiet).Leaves (Laid ts).written :=
  ⟨fun _ _ _ _ _ => ⟨fun _ => nofun, nofun⟩, fun _ _ _ _ _ hx => nomatch hx⟩

/-- 題名: 同じ名前のテーブルが同じ列を持つなら、`CREATE TABLE IF NOT EXISTS` も、書いた行が列に合うことを保つ。テーブルが在って何もしないときには、前のままである -/
theorem keep_laid {c : Command} {t : Target} {ts : List (Target × Bool)} (h : c.Keeps t) (hu : ∀ u ∈ ts, u.1.name = t.name → u.1.cols.length = t.cols.length ∧ u.1.types = t.types) : c.Leaves (Laid ts).written := by
  match c, h with
  | .create n .keep b q, ⟨h1, h2, h3⟩ =>
    refine ⟨nofun, fun M T rs he p hp u hm hn => ⟨fun _ => nofun, fun K' e r hr => ?_⟩⟩
    cases he with
    | create he =>
      cases List.mem_singleton.1 hp
      cases e
      obtain ⟨g1, g2⟩ := hu u hm (hn.trans h1)
      rw [g1, g2, ← h2, ← h3]
      exact put_fits he (fun _ => stmt_len) r hr
  | .empty n .keep b cs, h =>
    refine ⟨nofun, fun M T rs he p hp u hm hn => ⟨fun _ => nofun, fun K' e r hr => ?_⟩⟩
    cases he
    cases List.mem_singleton.1 hp
    cases e; cases hr

/-- 補助定理: テーブル `t` に、列に合う行を書いた後の状態では、`t` は書いてあり、行は列に合う。 -/
theorem laid_over {t : Target} {ts : List (Target × Bool)} {st : State} {K : List (List Value)} (h : t.Fits K) (hs : ((Laid ts).except t.name).Met st) : (Laid ((t, true) :: ts.filter (·.1.name ≠ t.name))).Met ((t.name, some K) :: st) := by
  intro k u hu hn
  rw [List.lookup_cons]
  split
  · rename_i e1
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨fun _ => nofun, fun K' e => by cases e; exact h⟩
    · exact absurd (hn.trans (beq_iff_eq.1 e1)) (by simpa using (List.mem_filter.1 hu).2)
  · rename_i e1
    have e1 : k ≠ t.name := by simpa using e1
    rcases List.mem_cons.1 hu with rfl | hu
    · exact absurd hn.symm e1
    · exact hs k e1 u (List.mem_filter.1 hu).1 hn

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Can : α → Nat → Meaning → Prop} {R : Parts α} {Γ Γ' : Scene}

/-- **The condition is put anew where a statement changes the columns.** Before the statement it is weakened to what the statement cannot break, and after it what the statement leaves is added.

題名: 書いたテーブルの内容の条件は、文が破らないところまで弱めてから、文の後に成り立つものに置き直してよい

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書く名前
* `Can` — 場所ごとの、選べる意味
* `R` — 読んだ部分
* `Γ`、`Γ'` — 前と後に見えるもの
* `I`、`J` — 弱めた条件と、置き直した条件
* `p` — 書かれた文
* `f` — 読んだ文 -/
theorem Matched.anew {p : Code} {f : Flow α} {I J : AtPlace} (hw : ∀ n x, Γ.holds n x → I n x) (h : Matched W S P rd wr Can R { Γ with holds := I } p f Γ')
    (hj : ∀ {n m t}, p.Run W n m (.on t) → I.Met m.tables → J.Met t.tables) : Matched W S P rd wr Can R Γ p f { Γ' with holds := J } :=
  .holds (h.weaker hw) fun hm hr _ _ => hj hr fun n => hw n _ (hm.holds n)

theorem steps_one {M : Meaning} {m : Memory} {c : Command} {st t : State} (h : W.Steps M m [c] st (some (.ok t))) : Step.Ev (m.meaning M) W.there (W.before st M) st c (.ok t) := by
  obtain ⟨x, h1, h2⟩ := h
  match x, h1, h2 with
  | some (.ok _), h1, h2 => cases h2; exact h1
  | some (.error _), _, h2 => cases h2
  | none, _, h2 => cases h2

/-- **CREATE makes the table with other columns.** The script may have written the table before, with the columns it had then.

題名: テーブルを作り直す文の後では、書いた行は、新しい列に合う

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書く名前
* `Can` — 場所ごとの、選べる意味
* `R` — 読んだ部分
* `Γ`、`Γ'` — 前と後に見えるもの
* `c` — 書かれた文
* `t` — 文の後の、テーブルの列
* `ts` — そのほかのテーブルの、分かっていること
* `f` — 読んだ文 -/
theorem Matched.made {c : Command} {t : Target} {ts : List (Target × Bool)} {f : Flow α} (hc : c.Writes t) (hw : ∀ n x, n ≠ t.name → Γ.holds n x → Laid ts n x)
    (h : Matched W S P rd wr Can R { Γ with holds := (Laid ts).except t.name } (.tables [c]) f Γ') : Matched W S P rd wr Can R Γ (.tables [c]) f { Γ' with holds := Laid ((t, true) :: ts.filter (·.1.name ≠ t.name)) } := by
  refine .anew (fun n x hx hn => hw n x hn hx) h fun {n m t'} hr hm => ?_
  have key : ∀ {st st' : State} {M : Meaning} {T : Tables}, ((Laid ts).except t.name).Met st → Step.Ev M W.there T st c (.ok st') → (Laid ((t, true) :: ts.filter (·.1.name ≠ t.name))).Met st' := by
    intro st st' M T hs he
    obtain ⟨h1, h2, h3⟩ := writes_name hc
    cases he with
    | run _ he =>
      obtain ⟨K, rfl, h4⟩ := command_fits he hc
      rw [h1]; exact laid_over h4 hs
    | keep h4 => exact absurd h4 (h3 _ _)
    | drop => exact hc.elim
  have run : ∀ {m : Memory} {M : Meaning} {r : Option (Except Err State)}, ((Laid ts).except t.name).Met m.tables → W.Steps M m [c] m.tables r → ∀ st, r = some (.ok st) → (Laid ((t, true) :: ts.filter (·.1.name ≠ t.name))).Met st :=
    fun hs h4 st e => by subst e; exact key hs (steps_one h4)
  have h5 : (Code.tables [c]).Step W (fun _ _ _ => False) m (.on t') := by cases n <;> exact hr
  rcases h5 with ⟨_, _, h6⟩ | ⟨_, k, M, ha, _, ⟨r, h7, h8⟩ | ⟨_, h8⟩⟩
  · cases h6
  · cases r <;> cases h8
    exact run (m := k) (hm.ages ha) h7 _ rfl
  · cases h8

/-- **ALTER TABLE changes the columns.** Where the statement changes nothing, the rows are those of before, and the condition of before has to give that of after (`hsame`).

題名: 列を変える文の後では、書いた行は、変えた後の列に合う

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書く名前
* `Can` — 場所ごとの、選べる意味
* `R` — 読んだ部分
* `Γ`、`Γ'` — 前と後に見えるもの
* `name`、`before`、`acts` — テーブル、文の前の列、書かれた操作
* `t` — 文の後の、テーブルの列
* `ts` — そのほかのテーブルの、分かっていること
* `f` — 読んだ文 -/
theorem Matched.altered {before : List HeldColumn} {acts : List Alteration} {t : Target} {ts : List (Target × Bool)} {f : Flow α} (hc : ∀ cs, Alters before acts (some cs) → ¬ Unchanged before cs ∧ cs.length = t.cols.length ∧ heldTypes cs = t.types)
    (hw : ∀ n x, n ≠ t.name → Γ.holds n x → Laid ts n x) (h : Matched W S P rd wr Can R { Γ with holds := (Laid ts).except t.name } (.alter t.name before acts) f Γ') :
    Matched W S P rd wr Can R Γ (.alter t.name before acts) f { Γ' with holds := Laid ((t, true) :: ts.filter (·.1.name ≠ t.name)) } := by
  refine .anew (fun n x hx hn => hw n x hn hx) h fun {n m t'} hr hm => ?_
  have h5 : (Code.alter t.name before acts).Step W (fun _ _ _ => False) m (.on t') := by cases n <;> exact hr
  rcases h5 with ⟨_, h6⟩ | ⟨k, M, ha, _, ⟨r, h7, h8⟩ | ⟨_, h8⟩⟩
  · cases h6
  · cases r <;> cases h8
    rcases h7 with ⟨_, _, h8⟩ | ⟨_, h8⟩ | ⟨cs, h9, h8⟩
    · cases h8
    · cases h8
    · obtain ⟨h10, h11, h12⟩ := hc cs h9
      rcases h8 with ⟨h8, _⟩ | ⟨_, rows, _, _, ⟨news, out, out', h13, h14, h15, h16⟩ | ⟨_, _, _, _, _, _, h16⟩⟩
      · exact absurd h8 h10
      · cases h16
        have fit : t.Fits out' := fun r hr => by
          have := put_fits (A := (· = .ok news)) (n := t.cols.length) (K := out) (ts := t.types) ⟨_, rfl, by rw [← h12]; exact h14.symm⟩ (fun res e r hr => by
            cases e
            obtain ⟨_, _, h17⟩ := Tree.Each.of_mem h13 _ hr
            rw [← Core.Each.length h17]; exact h11) r (h15.mem_iff.1 hr)
          exact this
        exact laid_over fit (hm.ages ha)
      · cases h16
  · cases h8

end Flowtract.GoogleSql.Tree.Reference
