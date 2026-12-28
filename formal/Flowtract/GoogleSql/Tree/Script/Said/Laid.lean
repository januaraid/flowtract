import Flowtract.GoogleSql.Tree.Script.ReferenceFit
import Flowtract.GoogleSql.Tree.Script.Checked
import Flowtract.GoogleSql.Tree.Script.Said.Checks

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Laid — written rows keep fitting the columns through a script, and the checks of keys have an outcome

* `laidAfter` computes what is known of the columns after a statement from what was known before it (`Laid`), and `did_laid` shows that it holds in every state the statements lead to.
* `coversB` is the test for a branch, a loop and the end of a block: what one list says follows from the other.
* `full_laid` and `around_laid` give what the checks of keys ask (`Weighs`): the debt `Owed.around` of a statement is met where the list known at its place says enough (`fullB`).

**What this does not do**: `Seen` says nothing of the contents of written tables (`Seen.Is.holds`), so `follow` has no such list yet. With the empty list, `fullB` accepts the scripts without a key.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err)

/-! ## What is known after a statement -/

theorem laid_each {ts : List (Target × Bool)} {st : State} : (Laid ts).Met st ↔ ∀ u ∈ ts, (Laid [u]).Met st :=
  ⟨fun h u hu n t ht hn => by cases List.mem_singleton.1 ht; exact h n u hu hn, fun h n u hu hn => h u hu n u (List.mem_singleton.2 rfl) hn⟩

/-- `known`: the tables with their columns as the script sees them after the statement.

意味: 書いたテーブルの列について `ts` が分かっているとき、文 `c` の後に分かっていること。`known` のうち、`c` が自分の列の行だけを書くテーブルが加わり、列の分からない行を書いたテーブルは除く。計算できる。 -/
def laidAfter (known : List Target) (ts : List (Target × Bool)) (c : Command) : List (Target × Bool) :=
  match known.find? (c.writesB ·) with
  | some t => (t, true) :: ts.filter (·.1.name ≠ t.name)
  | none => ts.filter fun u => !c.writes.contains u.1.name || c.keepsB u.1

/-- 題名: 書いた行が列に合うことは、文が 1 つ終わった後も、計算したとおりに成り立つ

変数:
* `M` — 関数の意味
* `E` — テーブルが前からあるか
* `T` — 前からあるものの内容
* `st`、`st'` — 文の前と後の状態
* `known` — 文の後に見えるテーブル
* `ts` — 文の前に分かっていること
* `c` — 文 -/
theorem step_laid {M : Meaning} {E : String → Option Bool} {T : Tables} {st st' : State} {known : List Target} {ts : List (Target × Bool)} {c : Command} (hs : (Laid ts).Met st) (h : Step.Ev M E T st c (.ok st')) :
    (Laid (laidAfter known ts c)).Met st' := by
  unfold laidAfter
  split
  · rename_i t ht
    have hc : c.Writes t := command_writesB (List.find?_some (p := fun t => c.writesB t) ht)
    obtain ⟨h1, h2, h3⟩ := writes_name hc
    cases h with
    | run _ he =>
      obtain ⟨K, rfl, h4⟩ := command_fits he hc
      rw [h1]; exact laid_over h4 fun n _ => hs n
    | keep h4 => exact absurd h4 (h3 _ _)
    | drop => exact hc.elim
  · refine laid_each.2 fun u hu => ?_
    obtain ⟨hu, ht⟩ := List.mem_filter.1 hu
    refine command_met (laid_each.1 hs u hu) ?_ h
    rcases Bool.or_eq_true_iff.1 ht with ht | ht
    · refine ⟨fun n _ v hv _ => ⟨fun _ => nofun, nofun⟩, fun M T rs _ p hp v hv hn => ?_⟩
      cases List.mem_singleton.1 hv
      have := (List.of_mem_zip hp).1
      simp [hn, this] at ht
    · exact keep_laid (command_keepsB ht) fun v hv _ => by cases List.mem_singleton.1 hv; exact ⟨rfl, rfl⟩

/-- **Written rows keep fitting the columns through a list of statements.**

題名: 書いた行が列に合うことは、文の並びが終わった後も、文ごとに計算したとおりに成り立つ

変数:
* `E` — テーブルが前からあるか
* `S` — 前からあるものの内容
* `M`、`N` — 関数の意味と、前からあるものを読む時の、関数の意味
* `known` — 見えるテーブル
* `cs` — 文の並び
* `ts` — 前に分かっていること
* `st`、`st'` — 前と後の状態 -/
theorem did_laid {E : String → Option Bool} {S : Meaning → Tables} {M N : Meaning} {known : List Target} : ∀ {cs : List Command} {ts : List (Target × Bool)} {st st' : State},
    (Laid ts).Met st → Did E S M N st cs (.ok st') → (Laid (cs.foldl (laidAfter known) ts)).Met st'
  | [], _, _, _, hs, h => by cases h; exact hs
  | c :: cs, _, _, _, hs, .inl ⟨_, h1, h2⟩ => did_laid (cs := cs) (step_laid hs h1) h2
  | _ :: _, _, _, _, _, .inr ⟨_, h, _⟩ => nomatch h

/-! ## Branches and loops -/

/-- 意味: `ts` のとおりなら `us` のとおりでもあることの検査。`us` のどれも、`ts` に、同じか、もっと言うものとしてある。計算できる。 -/
def coversB (ts us : List (Target × Bool)) : Bool := us.all fun u => decide (u ∈ ts) || decide ((u.1, true) ∈ ts)

/-- 題名: 検査を通った 2 つの並びでは、前の並びの言うことから、後の並びの言うことが出る

IF の 2 つの道の後では、どちらの道の並びからも検査を通る並びを使ってよい。繰り返しでは、始まりと 1 回分の終わりの並びが、始まりの並びについて検査を通ればよい。

変数:
* `ts` — 前の並び
* `us` — 後の並び
* `n` — テーブルの名前
* `x` — 書いた内容 -/
theorem coversB_ok {ts us : List (Target × Bool)} (h : coversB ts us = true) {n : String} {x} (hx : Laid ts n x) : Laid us n x := fun u hu hn => by
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 h u hu) with h1 | h1
  · exact hx u (of_decide_eq_true h1) hn
  · exact ⟨fun _ => (hx _ (of_decide_eq_true h1) hn).1 rfl, (hx _ (of_decide_eq_true h1) hn).2⟩

/-- 意味: `ts` と `us` のどちらからも出ること。IF の後に分かっていること。 -/
def laidMeet (ts us : List (Target × Bool)) : List (Target × Bool) := (ts ++ ts.map fun t => (t.1, false)).filter fun t => decide (t ∈ us) || decide ((t.1, true) ∈ us)

theorem laidMeet_covers (ts us : List (Target × Bool)) (h : ∀ t ∈ ts, t.2 = true) : coversB ts (laidMeet ts us) = true ∧ coversB us (laidMeet ts us) = true := by
  constructor <;> refine List.all_eq_true.2 fun t ht => ?_ <;> obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
  · rcases List.mem_append.1 h1 with h1 | h1
    · simp [h1]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h1
      have := h u hu
      simp [show (u.1, true) ∈ ts by rw [← this]; exact hu]
  · exact h2

/-! ## The checks of keys -/

/-- 意味: 列が `cols` のテーブル `n` の行に、どの列の値もあると、`ts` から分かること。スクリプトがまだ書いていないかもしれないものは、`base` に挙げてある場合に限る。計算できる。 -/
def stockedB (base : List (String × List (String × Option Ty))) (ts : List (Target × Bool)) (n : String) (cols : List (String × Option Ty)) : Bool :=
  ts.any fun u => decide (u.1.name = n) && decide (cols.length ≤ u.1.cols.length) && (u.2 || decide ((n, cols) ∈ base))

theorem stockedB_ok {base : List (String × List (String × Option Ty))} {ts : List (Target × Bool)} {n : String} {cols : List (String × Option Ty)} {st : State} {T : Tables} (h : stockedB base ts n cols = true) (hs : (Laid ts).Met st)
    (hb : ∀ x ∈ base, Stocked T x.1 x.2) : Stocked (st.tables T) n cols := by
  obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine stocked_state hs (fun K hK r hr i ⟨c, t, hi, _⟩ => ?_) fun hn => ?_
  · rw [((hK u hu h1).2 K rfl r hr).1]
    exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hi).1 h2
  · rcases Bool.or_eq_true_iff.1 h3 with h3 | h3
    · exact absurd rfl ((hn u hu h1).1 h3)
    · exact hb _ (of_decide_eq_true h3)

/-- 意味: `s` で見える、キーのあるどのテーブルと、キーの指すどのテーブルについても、行にどの列の値もあると分かること（`stockedB`）。計算できる。 -/
def fullB (base : List (String × List (String × Option Ty))) (ts : List (Target × Bool)) (s : Tree.Scope) : Bool :=
  s.tables.all fun t => (s.mayHave t).eraseDups.all fun k => stockedB base ts t.name (t.cols.map fun c => (c.1, some c.2)) &&
    k.refers.all fun r => (s.columns? r.1).all fun cols => stockedB base ts r.1 cols

/-- 題名: 検査を通ったスクリプトの場所では、どの状態でも、キーの確かめが読むテーブルの行に、値の意味を持つどの列の値もある

変数:
* `base` — スクリプトの前のテーブルのうち、行にどの列の値もあるもの
* `ts` — 書いたテーブルの列について分かっていること
* `s` — 見えるもの
* `st` — 状態
* `T` — スクリプトの前のテーブルの内容 -/
theorem full_laid {base : List (String × List (String × Option Ty))} {ts : List (Target × Bool)} {s : Tree.Scope} {st : State} {T : Tables} (h : fullB base ts s = true) (hs : (Laid ts).Met st) (hb : ∀ x ∈ base, Stocked T x.1 x.2) :
    Tree.Scope.Full s (st.tables T) := fun t ht k hk => by
  have h1 := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 h t ht) k hk)
  refine ⟨stockedB_ok h1.1 hs hb, fun r hr cols hc => ?_⟩
  have h2 := h1.2
  rw [show k.refers = some r from hr] at h2
  have h3 : (s.columns? r.1).all (fun cols => stockedB base ts r.1 cols) = true := h2
  rw [hc] at h3
  exact stockedB_ok h3 hs hb

/-- **Where the rows of before have every column.** `Tree.TablesRun` is what the conversion asks of the contents of before.

題名: 前からあるテーブルに内容かエラーが 1 つだけあり、変換がどの列の値も読めるとするなら、行には、値の意味を持つどの列の値もある -/
theorem stocked_run {D : Decls} {T : Tables} {n : String} {cols : List (String × Option Ty)} {l : Layout} (h : TablesRun D T) (hu : ∀ r r', T n r → T n r' → r = r') (hl : D.tables n = some l)
    (hc : ∀ i, Valued cols i → ∃ p, l.pos[i]? = some (some p)) : Stocked T n cols := by
  obtain ⟨r, h1, h2⟩ := h n l hl
  exact ⟨⟨r, h1⟩, fun K hK x hx i hi => let ⟨p, hp⟩ := hc i hi; h2 K (hu _ _ h1 hK) x hx i p hp⟩

variable {W : World} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Any : Nat → Meaning → Prop}

/-- **The debt of the checks around a statement is met.** The conclusion is what `Owed.Met` asks for `Owed.around`, for the scenes `At` of the place.

題名: 書いたテーブルの列について分かっていることが足りれば、文の前の既定の値の確かめと、文の後のキーの確かめには、いつも結果がある

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `wr` — 書く名前
* `Any` — 時刻ごとの、選べる意味
* `At` — 場所で見えうるもの
* `base` — スクリプトの前のテーブルのうち、行にどの列の値もあるもの
* `known` — 文の後に見えるテーブル
* `ts` — 文の前に、書いたテーブルの列について分かっていること
* `ks` — 前の確かめ
* `cs` — 文
* `s`、`s'` — 文の前と後に見えるもの -/
theorem around_laid {At : Scene → Prop} {base : List (String × List (String × Option Ty))} {known : List Target} {ts : List (Target × Bool)} {ks cs : List Command} {s s' : Tree.Scope}
    (hh : ∀ Γ, At Γ → ∀ n x, Γ.holds n x → Laid ts n x) (hM : ∀ k M, Any k M → Totals M) (hb : ∀ N, ∀ x ∈ base, Stocked (S N) x.1 x.2) (hk : ∀ m k M, Any k M → ∀ T, ∀ c ∈ ks, Weighs (Memory.meaning m M) T c)
    (hf : fullB base (cs.foldl (laidAfter known) ts) s' = true) :
    ∃ I : Meaning → Meaning → State → Prop, (∀ Γ, At Γ → ∀ {m st} k M, Like (W.frozen S) S P wr Γ m st → Any k M → I (m.meaning M) M m.tables) ∧ (∀ M N st, I M N st → ∀ c ∈ ks, Weighs M (st.tables (S N)) c) ∧
      ∀ M N st t, I M N st → Did W.there S M N st cs (.ok t) → ∀ c ∈ s.keyChecks s' cs, Weighs M (t.tables (S N)) c :=
  ⟨fun M N st => (∃ m k, Any k N ∧ M = Memory.meaning m N) ∧ (Laid ts).Met st, fun Γ hg m _ k _ hl ha => ⟨⟨m, k, ha, rfl⟩, fun n => hh Γ hg n _ (hl.holds n)⟩, fun _ N _ ⟨⟨m, k, ha, e⟩, _⟩ c hc => e ▸ hk m k N ha _ c hc,
    fun _ N _ _ ⟨⟨m, k, ha, e⟩, hs⟩ hd => keyChecks_weigh (e ▸ (hM k N ha).meaning m) (full_laid hf (did_laid hs hd) (hb N))⟩

end Flowtract.GoogleSql.Tree.Reference
