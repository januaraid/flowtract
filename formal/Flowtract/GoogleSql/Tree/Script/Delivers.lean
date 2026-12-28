import Flowtract.GoogleSql.Tree.Script.Unlost
import Flowtract.GoogleSql.Tree.Script.Opens

/-!
# Flowtract.GoogleSql.Tree.Script.Delivers — a script as it was read, against the list with everything Flowtract wrote into it

`Script.read_written`: every run of the statements as they were read is one of the written list, or the written list can fail, also where statements for expiring rows stand among them. In the
run of the statements as read, a statement that changes no table may be passed over: a query that nobody reads, or a check of keys. In the written list it is carried out, and there it has an outcome (`Script.LivesAt`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World Row)

/-- 意味: どのテーブルも書かず、消さない文であること。結果を誰も読まない問い合わせと、条件の確認である。 -/
def Command.Quiet (c : Command) : Prop := c.writes = [] ∧ c.dropped = []

/-- 意味: 文と次の文の間に消えていてよい行。`g n r` は、テーブル `n` の行 `r` が消えていてよいこと。 -/
abbrev Perish := String → List Value → Prop

/-- **What an expiration takes away between two statements**, from the tables that the script holds. Nothing is lost between a computation and the statement it is a part of.

意味: 文 `c` の後、次の文までに、状態 `st` の持つテーブルのいくつかから、`g` の許す行のいくつかが消えて、`st'` になること。1 つの SQL の文の一部である計算（`Command.isBeside`）の後では、何も変わらない。 -/
def Command.Fades (c : Command) (g : Perish) (st st' : State) : Prop :=
  if c.isBeside then st' = st else ∀ n, st'.lookup n = st.lookup n ∨
    ∃ rows rows', st.lookup n = some (some rows) ∧ st'.lookup n = some (some rows') ∧ (∃ r ∈ rows, g n r) ∧ Lost (g n) rows rows'

theorem Command.Fades.refl {c : Command} {g : Perish} {st : State} : c.Fades g st st := by
  unfold Command.Fades; split
  · rfl
  · exact fun _ => .inl rfl

/-- Where no row can go, nothing changes. -/
theorem Command.Fades.none {c : Command} {g : Perish} {st st' : State} (hg : ∀ n r, ¬ g n r) (h : c.Fades g st st') : ∀ n, st'.lookup n = st.lookup n := by
  unfold Command.Fades at h
  split at h
  · intro n; rw [h]
  · exact fun n => (h n).resolve_right fun ⟨_, _, _, _, ⟨r, _, x⟩, _⟩ => hg n r x

/-- **A run in which rows can expire between the statements, and a statement that changes no table may be passed over**, such as a query or a check that Flowtract put among the statements.

意味: `Script.EvAt` と同じ。ただし、文のそれぞれの後に、`gs` の、その文の所の許す行のいくつかが、スクリプトの持つテーブルから消えてよい（`Command.Fades`）。また、どのテーブルも変えない文（`Command.Quiet`）は、行わずに先へ進んでもよい。そのときも、行は消えてよい。 -/
inductive Script.Skips (E : String → Option Bool) : State → List (Tables × Meaning × Command) → List Perish → State × Option Err → Prop
  | done {st gs} : Script.Skips E st [] gs (st, none)
  | next {st T M c g st1 st2 cs gs res} : Step.Ev M E T st c (.ok st1) → c.Fades g st1 st2 → Script.Skips E st2 cs gs res → Script.Skips E st ((T, M, c) :: cs) (g :: gs) res
  | stop {st T M c cs gs e} : Step.Ev M E T st c (.error e) → Script.Skips E st ((T, M, c) :: cs) gs (st, some e)
  | pass {st T M c g st1 cs gs res} : c.Quiet → c.Fades g st st1 → Script.Skips E st1 cs gs res → Script.Skips E st ((T, M, c) :: cs) (g :: gs) res

/-- 意味: 並び `l` の、普通に終わったどの始まりの部分の後にも、次の文に、許される結果かエラーがあること。外の内容は、文ごとのもの。 -/
def Script.LivesAt (E : String → Option Bool) (st : State) (l : List (Tables × Meaning × Command)) : Prop :=
  ∀ pre x post st', l = pre ++ x :: post → Script.EvAt E st pre (st', none) → ∃ res, Step.Ev x.2.1 E x.1 st' x.2.2 res

section
variable {E : String → Option Bool} {st st' : State} {l l' : List (Tables × Meaning × Command)}

theorem Script.EvAt.append (h : Script.EvAt E st l (st', none)) {res} (h' : Script.EvAt E st' l' res) : Script.EvAt E st (l ++ l') res := by
  generalize hr : ((st', none) : State × Option Err) = r at h
  induction h with
  | done => cases hr; exact h'
  | next h1 _ ih => exact .next h1 (ih hr)
  | stop => cases hr

theorem Script.LivesAt.after (h : Script.LivesAt E st (l ++ l')) (h1 : Script.EvAt E st l (st', none)) : Script.LivesAt E st' l' :=
  fun pre x post s e h2 => h (l ++ pre) x post s (by rw [e, List.append_assoc]) (h1.append h2)

/-- The same rows go from both of two states that hold the same. -/
theorem SameState.fades {s : State} (h : SameState st s) {c : Command} {g : Perish} (h1 : c.Fades g st st') : ∃ s', c.Fades g s s' ∧ SameState st' s' := by
  unfold Command.Fades at h1 ⊢
  split at h1
  · rename_i hb; subst h1; exact ⟨s, by rw [ite_eq_left hb], h⟩
  · rename_i hb
    exact ⟨st', by rw [ite_eq_right hb]; intro n; rw [h n]; exact h1 n, fun _ => rfl⟩

/-- A table that a state holds stays one that it holds, with rows or without. -/
theorem Step.Ev.holds {M : Meaning} {T : Tables} {c : Command} (h : Step.Ev M E T st c (.ok st')) {n : String} (hn : st.lookup n ≠ none) : st'.lookup n ≠ none := by
  have key : ∀ l : State, (l ++ st).lookup n ≠ none := fun l => by
    rw [List.lookup_append]; cases l.lookup n with
    | some => exact nofun
    | none => exact hn
  cases h with
  | run => exact key _
  | keep => exact hn
  | drop => exact key [_]

theorem Command.Fades.holds {c : Command} {g : Perish} (h : c.Fades g st st') {n : String} (hn : st.lookup n ≠ Option.none) : st'.lookup n ≠ Option.none := by
  unfold Command.Fades at h
  split at h
  · rw [h]; exact hn
  · rcases h n with e | ⟨_, _, _, e, _⟩ <;> rw [e]
    · exact hn
    · exact nofun

/-! ## Tables from before the script, put into the state -/

theorem lookup_held {O : State} {n : String} : (st ++ O).lookup n = (st.lookup n).or (O.lookup n) := List.lookup_append

/-- **A run is one of a script that holds tables of before from the start**, where every statement finds them outside with the same rows.

題名: 前からあるテーブルのいくつかを、初めから状態に持つとしても、文が見つけるものは同じである

変数:
* `O` — 状態に加える、前からあるテーブルの内容
* `h1` — 在ると分かっているテーブルである
* `h2` — どの文も、外に、`O` の内容を見つける -/
theorem Script.Skips.holding {l : List (Tables × Meaning × Command)} {gs : List Perish} {res : State × Option Err} (h : Script.Skips E st l gs res) {O : State} (h1 : ∀ n c, O.lookup n = some c → E n = some true ∧ c.isSome = true)
    (h2 : ∀ x ∈ l, ∀ n rows, st.lookup n = none → O.lookup n = some (some rows) → ∀ r, x.1 n r ↔ r = .ok (rows.map store)) : Script.Skips E (st ++ O) l gs (res.1 ++ O, res.2) := by
  -- a statement finds the same, and leaves the same
  have step : ∀ {st : State} {T : Tables} {M : Meaning} {c : Command} {res}, (∀ n rows, st.lookup n = none → O.lookup n = some (some rows) → ∀ r, T n r ↔ r = .ok (rows.map store)) →
      Step.Ev M E T st c res → match res with
        | .ok st1 => Step.Ev M E T (st ++ O) c (.ok (st1 ++ O))
        | .error e => Step.Ev M E T (st ++ O) c (.error e) := by
    intro st T M c res h2 h
    have tables : (st ++ O).tables T = st.tables T := by
      funext n r
      simp only [State.tables, lookup_held]
      cases hl : st.lookup n with
      | some c => rfl
      | none =>
        cases ho : O.lookup n with
        | none => rfl
        | some c =>
          obtain ⟨-, h3⟩ := h1 n c ho
          cases c with
          | none => cases h3
          | some rows => exact propext (h2 n rows hl ho r).symm
    have has : ∀ n p, (st ++ O).has E n p = st.has E n p := fun n p => by
      simp only [State.has, lookup_held]
      cases hl : st.lookup n with
      | some c => rfl
      | none =>
        cases ho : O.lookup n with
        | none => rfl
        | some c =>
          obtain ⟨h3, h4⟩ := h1 n c ho
          simp [h3, h4]
    have runs : c.runs E st → c.runs E (st ++ O) := by cases c <;> simp only [Command.runs, has] <;> exact id
    cases h with
    | run a b => have := Step.Ev.run (M := M) (T := T) (runs a) (tables ▸ b); rwa [← List.append_assoc] at this
    | fail a b => exact .fail (runs a) (tables ▸ b)
    | there a b => exact .there a (by rw [has]; exact b)
    | keep a b => exact .keep a (by rw [has]; exact b)
    | drop a => exact .drop (by rw [has]; exact a)
    | dropErr a => exact .dropErr (by rw [has]; exact a)
  have fades : ∀ {st st' : State} {c : Command} {g : Perish}, c.Fades g st st' → c.Fades g (st ++ O) (st' ++ O) := by
    intro st st' c g h
    unfold Command.Fades at h ⊢
    split at h
    · rename_i hb; rw [ite_eq_left hb, h]
    · rename_i hb
      rw [ite_eq_right hb]
      intro n
      rw [lookup_held, lookup_held]
      rcases h n with e | ⟨rows, rows', a, b, c⟩
      · rw [e]; exact .inl rfl
      · rw [a, b]; exact .inr ⟨rows, rows', rfl, rfl, c⟩
  induction h with
  | done => exact .done
  | next a b _ ih => exact .next (step (h2 _ (.head _)) a) (fades b) (ih fun x hx n rows hn => h2 x (.tail _ hx) n rows (Classical.byContradiction fun h => b.holds (a.holds h) hn))
  | stop a => exact .stop (step (h2 _ (.head _)) a)
  | pass a b _ ih => exact .pass a (fades b) (ih fun x hx n rows hn => h2 x (.tail _ hx) n rows (Classical.byContradiction fun h => b.holds h hn))

/-- 意味: 名前 `ms` に、文 `cs` を順に割り当て、その名前の、関数の意味 `M` と、番号ごとの、外の内容 `Ts` を付けたもの。 -/
def withTables (Ts : List Tables) (M : String → Meaning) (ms : List String) (cs : List Command) : List (Tables × Meaning × Command) := (Ts.zip (ms.zip cs)).map fun x => (x.1, M x.2.1, x.2.2)
end

section
variable {E : String → Option Bool}

theorem Command.Made.quiet {c : Command} (h : c.Made) : c.Quiet := by cases h <;> exact ⟨rfl, rfl⟩

theorem Command.Quiet.stays {c : Command} (h : c.Quiet) {M : Meaning} {T : Tables} {st st' : State} (h1 : Step.Ev M E T st c (.ok st')) : st' = st := by
  cases h1 with
  | run => rw [h.1]; rfl
  | keep => rfl
  | drop => cases h.2

/-- What a statement that changes no table leaves is what was known before it. -/
theorem Known.quiet {A : Wear} {b : Block} (h : b.read.Quiet) (k : Known) : k.after A.shared b.read = k ∧ ∀ n, k.table n = b.read.leaves n (k.table n) := by
  have hw : ∀ n, n ∉ b.read.writes := fun n => by rw [h.1]; exact nofun
  have hd : ∀ n, n ∉ b.read.dropped := fun n => by rw [h.2]; exact nofun
  refine ⟨?_, fun n => (Command.leaves_apart (hw n) (hd n)).symm⟩
  have key := fun n => k.left (A := A) (b := b) (hw n) (hd n)
  cases k
  simp only [Known.after, Known.mk.injEq] at key ⊢
  exact ⟨funext fun n => (key n).1, funext fun n => (key n).2.1, funext fun n => (key n).2.2⟩

theorem Command.Quiet.lossyAll {c : Command} (h : c.Quiet) (ess : List (List Fading)) : (c.lossyAll ess).Quiet :=
  ⟨(c.lossyAll_writes).trans h.1, (c.lossyAll_ind (f := Command.dropped) fun es c => by
    induction c with
    | gated f c ih => exact ih
    | _ => rfl).trans h.2⟩
end

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear}

theorem Firm.same {k : Known} {s s' : State} (h : Firm A k s) (h1 : SameState s s') : Firm A k s' :=
  ⟨h.sound, fun n ha rows t hr => h.spans n ha rows t ((h1 n).symm.trans hr)⟩

theorem Target.fading_some {t : Target} {e : Schema.Expiry} (h : e ≠ .never) : ∃ f, t.fading e = some f := by
  cases e with
  | never => exact absurd rfl h
  | anyRow | partitions => exact ⟨_, rfl⟩

/-- 意味: 文 `b` の後に消えていてよい行 `g` が、期限のあるテーブルのもので、書き加えた DELETE のうち、そのテーブルのもののどれも消してよいものであること。 -/
def Block.Takes (A : Wear) (b : Block) (g : Perish) : Prop := ∀ n r, g n r → A.age n ≠ .never ∧ ∀ l ∈ b.after, l.table.name = n → l.fading.May l.world.env.now (store r)

/-- What goes between two statements goes in a gap of the plan. -/
theorem Knows.fades {k k' : Known} {C : Shapes} {s s' : State} {b : Block} {g : Perish} (h : Knows A E k' C s) (hb : EnoughAt A E k b) (hk : ∀ n, k'.table n = b.read.leaves n (k.table n)) (hW : b.On W) (hg : b.Takes A g)
    (h1 : b.read.Fades g s s') : A.Gap W C (b.timed none []) s s' := by
  unfold Command.Fades at h1
  unfold Wear.Gap
  show if b.read.isBeside = true then _ else _
  split at h1
  · rename_i hs; rw [ite_eq_left hs]; exact h1
  · rename_i hs
    rw [ite_eq_right hs]
    intro n
    refine (h1 n).imp id fun ⟨rows, rows', a, b1, ⟨r, hr, gr⟩, d⟩ => ?_
    have ha := (hg n r gr).1
    obtain ⟨t, ht, -⟩ := (h.tracks n ha).made rows a
    have hn := h.calls n t ht
    obtain ⟨f, hf⟩ := Target.fading_some (t := t) ha
    have hf' : A.goes t = some f := by rw [Wear.goes, hn]; exact hf
    refine ⟨f, rows, rows', ?_, a, b1, d.mono fun r _ hr m hm => ?_⟩
    · simp only [Wear.now, a, Option.isSome_some, ite_true, h.shape n rows t ha a ht]
      rw [Target.fading, hn] at hf; exact hf
    · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hm
      have h3 : l.table.name = n := by simpa using List.find?_some hl
      have hl := List.mem_of_find?_eq_some hl
      obtain ⟨g1, g2, -⟩ := hb.loses l hl
      rw [h3, ← hk, ht] at g1; cases g1
      cases g2.symm.trans hf'
      rw [← hW.2 l hl]
      exact (hg n r hr).2 l hl h3

theorem Firm.gone {k : Known} {C : Shapes} {x : Timed} {s s' s2 : State} (h : Firm A k s) (h1 : A.Gap W C x s s') (h2 : SameState s' s2) : Firm A k s2 := by
  refine Firm.same ⟨h.sound, fun n ha rows t hr ht r hm => ?_⟩ h2
  unfold Wear.Gap at h1
  split at h1
  · rw [h1] at hr; exact h.spans n ha rows t hr ht r hm
  · rcases h1 n with e | ⟨_, all, kept, -, x, y, z⟩
    · exact h.spans n ha rows t (e ▸ hr) ht r hm
    · cases y.symm.trans hr
      exact h.spans n ha all t x ht r (z.mem hm)

/-- **A run of the statements as they were read is a run of the written list, or the written list can fail.**

題名: 読んだ文の並びのどの実行も、期限で消えうる行のために書き加えた並びの実行であるか、書き加えた並びが、エラーで終わりうる

「か」の後が成り立つのは、何も変えない文を飛ばした所で、書き加えた並びのその文がエラーになるときだけである。エラーを許さないと分かっている並びでは、起きない。

変数:
* `A` — どのテーブルの行が消えうるか。スクリプトは、ほかの者も書くテーブルを変えない
* `bs` — 読んだ文のそれぞれに、書き加えたものと、時点の名前を付けたもの
* `k`、`C`、`s` — 最初の文の前に分かっていることと、テーブルの列と、書き加えた並びの状態
* `st` — 読んだ並びの状態。`s` と同じものを持つ
* `Ts` — 読んだ文のそれぞれが外に見つける内容。状態の持つテーブルのほかでは、その文の時点の内容 `S` から、期限を過ぎた行のいくつかを除いたものでよい
* `hl` — 書き加えた並びの、どの文にも、許される結果かエラーがある
* `gs` — 読んだ文のそれぞれの後に消えていてよい行。どれも、書き加えた DELETE が消してよいもの
* `res` — 読んだ並びの後の状態と、エラーで終わったときはそのエラー -/
theorem Script.read_written (hD : Aging.Free D) (hA : A.Fair S) (hwork : A.out Core.workName = none) : ∀ {bs : List Block} {k : Known} {C : Shapes} {st s : State} {gs : List Perish} {Ts : List Tables} {res}, Knows A E k C s → Firm A k s → Enough A E k bs →
    (∀ b ∈ bs, b.On W ∧ b.read.only (noCopy A.shared) = true ∧ A.shares b.read = false ∧ A.Outer (S b.node)) → SameState st s → Ts.length = bs.length →
    (∀ p ∈ Ts.zip bs, ∀ n, st.lookup n ≠ none ∨ Thins A.out (W p.2.node).env.now p.2.read (S p.2.node) p.1 n) → Script.LivesAt E s (bs.flatMap (·.written D S)) → (∀ p ∈ bs.zip gs, p.1.Takes A p.2) →
    Script.Skips E st (withTables Ts (fun m => meaning D (W m) m) (bs.map (·.node)) (bs.map (·.read))) gs res →
    (∃ s', Script.EvAt E s (bs.flatMap (·.written D S)) (s', res.2) ∧ SameState res.1 s') ∨ ∃ s' e, Script.EvAt E s (bs.flatMap (·.written D S)) (s', some e)
  | [], _, _, _, s, _, Ts, _, _, _, _, _, hs, hn, _, _, _, h1 => by cases List.length_eq_zero_iff.1 hn; cases h1; exact .inl ⟨s, .done, hs⟩
  | b :: bs, _, _, _, _, _, [], _, _, _, _, _, _, hn, _, _, _, _ => by cases hn
  | b :: bs, k, C, st, s, gs, T :: Ts, res, h, hf, ⟨hb, he⟩, hp, hs, hlen, hT, hl, ht0, h1 => by
    have thins : ∀ n, s.lookup n = none → Thins A.out (W b.node).env.now b.read (S b.node) T n := fun n hn => (hT (T, b) (.head _) n).resolve_left fun h => h ((hs n).symm.trans hn)
    obtain ⟨hW, ho, hn, hO⟩ := hp b (.head _)
    have d1 := h.dated hf hO
    rw [List.flatMap_cons] at hl ⊢
    cases h1 with
    | next h2 hg h3 =>
      have more := fun n (hn : st.lookup n ≠ none) => hg.holds (h2.holds hn)
      obtain ⟨s1, h2, hs1⟩ := hs.step h2
      obtain ⟨s1', hg, hs1⟩ := hs1.fades hg
      obtain ⟨C1, h4⟩ := Step.Ev.free (x := b.timed none []) (A := A) (C := C) (S := S) hn thins hwork h2
      obtain ⟨_, a1, a2, a3, -⟩ := h.step hD hA hb hW ho d1 h4
      simp only [hn, Bool.false_eq_true, ite_false] at a2
      subst a2
      have f1 := hf.after hD h hb a1
      obtain ⟨s2, b1, b2, b3⟩ := a3.gap (D := D) (S := S) (st' := s1') (to := none) (also := []) hb (fun _ => rfl) hW (a3.dated f1 hO) (a3.fades hb (fun _ => rfl) hW (ht0 _ (.head _)) hg)
      have f2 : Firm A (k.after A.shared b.read) s2 := f1.gone (a3.fades hb (fun _ => rfl) hW (ht0 _ (.head _)) hg) b2
      have one : Script.EvAt E s (b.written D S) (s2, none) := by
        have := b1.ev (E := E) hD .done
        rw [List.append_nil] at this
        exact .next (Step.worn_ev hD a1) this
      rcases Script.read_written hD hA hwork b3 f2 he (fun y h => hp y (.tail _ h)) (hs1.trans' b2) (Nat.succ.inj hlen) (fun p hp n => (hT p (.tail _ hp) n).imp_left (more n)) (hl.after one) (fun p hp => ht0 p (.tail _ hp)) h3 with ⟨r, c1, c2⟩ | ⟨r, e, c1⟩
      · exact .inl ⟨r, one.append c1, c2⟩
      · exact .inr ⟨r, e, one.append c1⟩
    | stop h2 =>
      have h2 := hs.step h2
      exact .inl ⟨s, .stop (Step.worn_ev hD (h.step hD hA hb hW ho d1 (Step.Ev.free (x := b.timed none []) (A := A) (C := C) (S := S) hn thins hwork h2))), hs⟩
    | pass hc hg h3 =>
      have more := fun n (hn : st.lookup n ≠ none) => hg.holds hn
      obtain ⟨r, h4⟩ := hl [] _ _ s rfl .done
      obtain ⟨ka, kl⟩ := Known.quiet (A := A) hc k
      rw [ka] at he
      cases r with
      | error e => exact .inr ⟨s, e, .stop h4⟩
      | ok s1 =>
        obtain rfl := (hc.lossyAll _).stays h4
        obtain ⟨s1', hg, hs1⟩ := hs.fades hg
        obtain ⟨s2, b1, b2, b3⟩ := h.gap (D := D) (S := S) (st' := s1') (to := none) (also := []) hb kl hW d1 (h.fades hb kl hW (ht0 _ (.head _)) hg)
        have one : Script.EvAt E s1 (b.written D S) (s2, none) := by
          have := b1.ev (E := E) hD .done
          rw [List.append_nil] at this
          exact .next h4 this
        rcases Script.read_written hD hA hwork b3 (hf.gone (h.fades hb kl hW (ht0 _ (.head _)) hg) b2) he (fun y h => hp y (.tail _ h)) (hs1.trans' b2) (Nat.succ.inj hlen) (fun p hp n => (hT p (.tail _ hp) n).imp_left (more n)) (hl.after one) (fun p hp => ht0 p (.tail _ hp)) h3 with ⟨r, c1, c2⟩ | ⟨r, e, c1⟩
        · exact .inl ⟨r, one.append c1, c2⟩
        · exact .inr ⟨r, e, one.append c1⟩
end

/-! ## The whole script -/

/-- The rows of a table of the script have a value place for every column. -/
theorem HeldBy.full {u : Target} {f : Fading} {e : Schema.Expiry} {C : Except Err (List Stored) → Prop} {rows : List (List Value)} (h : HeldBy u.types C rows) (hs : u.Sound) (hf : u.fading e = some f) :
    f.Full (rows.map store) := by
  intro r hr i
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
  rw [Fading.of_places hs.types hf i, ← (h.typed v hv).1.trans (allKept_types hs.types)]
  by_cases hi : i < v.length <;> simp [store, hi]

theorem picked_lookup {R : String → Option (List (List Value))} {n : String} : ∀ {ns : List String}, (R n ≠ none → n ∈ ns) →
    List.lookup n (ns.filterMap fun m => (R m).map fun rows => (m, some rows)) = (R n).map some
  | [], h => by
    cases hr : R n with
    | none => rfl
    | some _ => exact absurd (h (by rw [hr]; nofun)) nofun
  | m :: ns, h => by
    rw [List.filterMap_cons]
    by_cases e : n = m
    · subst e
      cases hr : R n with
      | none =>
        have := picked_lookup (R := R) (n := n) (ns := ns) (fun hne => absurd hr hne)
        rw [hr] at this; simpa using this
      | some rows => simp
    · have ih := picked_lookup (R := R) (n := n) (ns := ns) fun hr => (List.mem_cons.1 (h hr)).resolve_left e
      cases hr : R m with
      | none => simpa using ih
      | some rows => simp only [Option.map_some, List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact ih

/-- 意味: 番号 `is` の指す、`names` の中の名前。 -/
def picksOf (names : List String) (is : List Nat) : List String := is.map (names.getD · "")

/-- **What may go between the statements that were read, where the written list has a place for it.** `is`: where the statements that were read stand in the written list. A table for which no DELETE stands there is one that the script does not hold there.

意味: 読んだ文のそれぞれの後に消えていてよい行 `gs` が、`L` に当たるテーブルのもので、書いた並び `all` の、その文と、読んだ文の次のものとの間に立つ DELETE のうち、そのテーブルのもののどれも、その時点に消してよいものであること。
`is` は、読んだ文のそれぞれの、`all` の中の番号、`names` は、`all` の文のそれぞれの名前、`W` は、名前ごとの時点。 -/
def MayGo (L : String → Prop) (W : String → World) (names : List String) (all : List Command) (is : List Nat) (gs : List Perish) : Prop :=
  ∀ (i : Nat) (g : Perish), gs[i]? = some g → ∀ n r, g n r → L n ∧ ∀ p, is[i]? = some p → ∀ j, p < j → (∀ m ∈ is, p < m → j < m) →
    ∀ (t : Target) (f : Fading), all[j]? = some (t.loseRows f) → t.name = n → f.May (W (names.getD j "")).env.now (store r)

/-- **The rows that can be gone where a script starts.**

意味: 最初の読んだ文までに消えていてよい行 `g` が、書いた並び `all` で最初の読んだ文より前に立つ DELETE のうち、そのテーブルのもののどれも、その時点に消してよいものであること。 -/
def MayOpen (W : String → World) (names : List String) (all : List Command) (is : List Nat) (g : Perish) : Prop :=
  ∀ n r, g n r → ∀ j, (∀ p ∈ is, j < p) → ∀ (t : Target) (f : Fading), all[j]? = some (t.loseRows f) → t.name = n → f.May (W (names.getD j "")).env.now (store r)

/-- **What the statements that were read find, when rows of before go too.** A table that only is read can lack rows at every statement for itself. A table of the script whose rows can go is in the state from the start (`st`): it loses rows there like what the script wrote.

意味: 読んだ文 `cs` のそれぞれが外に見つける内容 `Ts` が、同じ時点の、パイプラインの見つける内容 `S` から、期限を過ぎた行のいくつかを除いたものであり、始まりの状態 `st` が、前からあるテーブルのいくつかの、最初の文までに残っている行であること。`is` は、読んだ文のそれぞれの、書いた並び `all` の中の番号、`names` は、`all` の文のそれぞれの名前、`W` は、名前ごとの時点。
* `out` — 読むだけのテーブルから消えうる行。文ごとに、違う行が欠けていてよい（`Thins`）
* `there` — 最初の文の前に在ると分かっている、スクリプトのテーブル。`L` は、そのうち、行が期限で消えうるもの
* `own` — `there` と `L` に当たるテーブルは、1 つの内容 `K` を持つ。`st` にあれば、`K` から消えている行は、最初の読んだ文の前に立つ DELETE のどれも消してよいものである。`st` に無ければ、どの文も `K` を見つける -/
structure Passes (out : String → Option Fading) (there : String → Option Target) (L : String → Prop) (names : List String) (all cs : List Command) (is : List Nat) (W : String → World) (S : String → Tables) (st : State) (Ts : List Tables) : Prop where
  length : Ts.length = cs.length
  away : ∀ (i : Nat) (T : Tables) (m : String) (c : Command), Ts[i]? = some T → (picksOf names is)[i]? = some m → cs[i]? = some c → ∀ n, (there n ≠ none ∧ L n) ∨ Thins out (W m).env.now c (S m) T n
  starts : ∀ n, st.lookup n ≠ none → there n ≠ none ∧ L n
  own : ∀ n u, there n = some u → L n → ∃ K : List (List Value), (∀ j, HeldBy u.types (S j n) K) ∧
    ((∃ rows, st.lookup n = some (some rows) ∧
        Lost (fun r => ∀ j, (∀ p ∈ is, j < p) → ∀ (t : Target) (f : Fading), all[j]? = some (t.loseRows f) → t.name = n → f.May (W (names.getD j "")).env.now (store r)) K rows) ∨
      (st.lookup n = none ∧ ∀ T ∈ Ts, ∀ r, T n r ↔ r = .ok (K.map store)))

/-- 意味: 文のそれぞれの、書いた並びの中の番号。`p` は、最初の文のもの。 -/
def Block.starts : Nat → List Block → List Nat
  | _, [] => []
  | p, b :: bs => p :: Block.starts (p + b.names.length) bs

theorem Block.starts_within : ∀ {bs : List Block} {p m : Nat}, m ∈ Block.starts p bs → p ≤ m ∧ m < p + (bs.flatMap Block.names).length
  | [], _, _, h => by cases h
  | b :: bs, p, m, h => by
    rw [List.flatMap_cons, List.length_append]
    have hb : 0 < b.names.length := Nat.succ_pos _
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := Block.starts_within h; omega

theorem Block.starts_rise : ∀ {bs : List Block} {p : Nat}, (Block.starts p bs).Pairwise (· < ·)
  | [], _ => .nil
  | b :: bs, p => .cons (fun m hm => by have := Block.starts_within hm; have hb : 0 < b.names.length := Nat.succ_pos _; omega) Block.starts_rise

theorem Block.starts_length : ∀ {bs : List Block} {p : Nat}, (Block.starts p bs).length = bs.length
  | [], _ => rfl
  | _ :: _, _ => congrArg Nat.succ Block.starts_length

theorem Block.starts_picks : ∀ {bs : List Block} {pre : List String}, picksOf (pre ++ bs.flatMap Block.names) (Block.starts pre.length bs) = bs.map (·.node)
  | [], _ => rfl
  | b :: bs, pre => by
    have := Block.starts_picks (bs := bs) (pre := pre ++ b.names)
    rw [List.length_append, List.append_assoc] at this
    rw [List.flatMap_cons, Block.starts, picksOf, List.map_cons, List.map_cons]
    refine congr (congrArg _ ?_) this
    simp [List.getD, Block.names]

/-- The DELETE of a statement stands right behind it, before the next one that was read. -/
theorem Block.starts_after : ∀ {bs : List Block} {pre : List String} {cs : List Command} {i : Nat} {b : Block}, cs.length = pre.length → bs[i]? = some b → ∃ p, (Block.starts pre.length bs)[i]? = some p ∧
    ∀ l ∈ b.after, ∃ j, p < j ∧ (∀ m ∈ Block.starts pre.length bs, p < m → j < m) ∧ (cs ++ (bs.map Block.frame).flatMap Frame.written)[j]? = some (l.table.loseRows l.fading) ∧ (pre ++ bs.flatMap Block.names).getD j "" = l.node
  | [], _, _, _, _, _, h => by cases h
  | b :: bs, pre, cs, 0, _, hl, h => by
    cases h
    refine ⟨pre.length, rfl, fun l hl' => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    refine ⟨pre.length + (k + 1), by omega, fun m hm h1 => ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · have := (Block.starts_within hm).1
        simp only [Block.names, List.length_cons, List.length_map] at this; omega
    · rw [← hl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.map_cons, List.flatMap_cons, List.getElem?_append_left (by simp [Frame.written, Block.frame]; omega)]
      simp [Frame.written, Block.frame, hk]
    · rw [List.getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.flatMap_cons, List.getElem?_append_left (by simp [Block.names]; omega)]
      simp [Block.names, hk]
  | b0 :: bs, pre, cs, i + 1, b, hl, h => by
    have hn : (b0.frame.written).length = b0.names.length := by simp [Frame.written, Block.frame, Block.names]
    obtain ⟨p, h1, h2⟩ := Block.starts_after (bs := bs) (pre := pre ++ b0.names) (cs := cs ++ b0.frame.written) (i := i) (b := b) (by simp [hl, hn]) (by simpa using h)
    rw [List.length_append] at h1 h2
    refine ⟨p, by simpa [Block.starts] using h1, fun l hl' => ?_⟩
    obtain ⟨j, a1, a2, a3, a4⟩ := h2 l hl'
    refine ⟨j, a1, fun m hm h3 => ?_, by rw [List.map_cons, List.flatMap_cons, ← List.append_assoc]; exact a3, by rw [List.flatMap_cons, ← List.append_assoc]; exact a4⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · have := (Block.starts_within (List.mem_of_getElem? h1)).1; omega
    · exact a2 m hm h3

/-- A statement that was read stands at its place, and only what it reads can have lost rows. -/
theorem Block.starts_read : ∀ {bs : List Block} {pre cs : List Command} {i : Nat} {c : Command}, bs.map (·.read) = cs → cs[i]? = some c → ∃ p ess, (Block.starts pre.length bs)[i]? = some p ∧
    (pre ++ (bs.map Block.frame).flatMap Frame.written)[p]? = some (c.lossyAll ess)
  | [], _, _, _, _, rfl, h => by cases h
  | b :: _, pre, _, 0, _, rfl, h => by cases h; exact ⟨pre.length, b.within, rfl, by simp [Frame.written, Block.frame]⟩
  | b :: bs, pre, _, i + 1, _, rfl, h => by
    obtain ⟨p, ess, h1, h2⟩ := Block.starts_read (bs := bs) (pre := pre ++ b.frame.written) rfl h
    refine ⟨p, ess, ?_, by rw [List.map_cons, List.flatMap_cons, ← List.append_assoc]; exact h2⟩
    have e : (pre ++ b.frame.written).length = pre.length + b.names.length := by simp [Frame.written, Block.frame, Block.names]
    rw [e] at h1; exact h1

/-- **A script as it was read, against everything that was written for it.** The moments of the statements that were read are moments of the written list, in the same order.

題名: 読んだ文のそれぞれに、書いた並びの中の、同じ文か、そこから期限を過ぎた行を除いて読む文の、時点の名前が、順のとおりに付き、読んだ文のどの実行も、書いた並びの実行であるか、書いた並びが、エラーで終わりうる

ほかの者も書くテーブルを変えない並びについて述べる。

変数:
* `W0` — どの時点でもよい
* `names`、`age`、`there` — スクリプトの作るか変えるテーブルと、その期限と、最初の文の前に在るもの。`outs`: 読むだけのテーブルの消えうる行
* `cs` — 読んだ文。`ms`: 書いた文のそれぞれの名前
* `hf` — 変換が、書き加えるものが足りるために確かめたこと
* `st`、`Ts` — 始まりの状態と、読んだ文のそれぞれが外に見つける内容。`S` から、期限を過ぎた行のいくつかを除いたもの（`Passes`）
* `hl` — 書いた並びのどの文にも、許される結果かエラーがある -/
theorem script_read (W0 : String → World) {names : List String} {age : String → Schema.Expiry} {outs : List Fading} {there : String → Option Target} {cs : List Command} {ms : List String} {E : String → Option Bool}
    (h1 : ms.length = (plannedOf [] names age outs (.first there E) cs).length) (hn : ∀ n, Calls n (there n))
    (hf : planFits [] names age outs E (.first there E) cs = true) (hg : (addedFirst names age there).all (·.1.sound) = true) (hnn : names.Nodup) (hin : ∀ n, there n ≠ none → n ∈ names)
    (he1 : ∀ n t, there n = some t → E n = some true) (he2 : ∀ n ∈ names, there n = none → age n ≠ .never → E n ≠ some true) :
    ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < ms.length) ∧ is.length = cs.length ∧
      (∀ (i : Nat) (c : Command), cs[i]? = some c → ∃ p ess, is[i]? = some p ∧ (plannedOf [] names age outs (.first there E) cs)[p]? = some (c.lossyAll ess)) ∧
      ∀ (D : Decls) (W : String → World) (S : String → Tables) (A : Wear), Aging.Free D → A.Matches [] names age outs → (∀ n, A.out n ≠ none → there n ≠ none → age n ≠ .never) → A.Fair S → (∀ j, A.Outer (S j)) →
        Script.LivesAt E [] (withMoment S (fun m => meaning D (W m) m) ms (plannedOf [] names age outs (.first there E) cs)) →
        ∀ {st Ts gs res}, MayGo (fun n => A.age n ≠ .never) W ms (plannedOf [] names age outs (.first there E) cs) is gs → Passes A.out there (fun n => A.age n ≠ .never) ms (plannedOf [] names age outs (.first there E) cs) cs is W S st Ts →
          Script.Skips E st (withTables Ts (fun m => meaning D (W m) m) (picksOf ms is) cs) gs res →
          (∃ s, Script.EvAt E [] (withMoment S (fun m => meaning D (W m) m) ms (plannedOf [] names age outs (.first there E) cs)) (s, res.2) ∧ ∀ n c, res.1.lookup n = some c → s.lookup n = some c) ∨
            ∃ s e, Script.EvAt E [] (withMoment S (fun m => meaning D (W m) m) ms (plannedOf [] names age outs (.first there E) cs)) (s, some e) := by
  have hplan : plannedOf [] names age outs (.first there E) cs = (addedFirst names age there).map (fun x => x.1.loseRows x.2) ++ (planOf [] names age outs (.first there E) cs).flatMap Frame.written := by
    rw [plannedOf, onCopies_none, List.nil_append]; rfl
  rw [hplan] at h1 ⊢
  have hfirst : (ms.take (addedFirst names age there).length).length = (addedFirst names age there).length := by simp at h1 ⊢; omega
  obtain ⟨bs, b1, b2, b3⟩ := Frame.timed W0 (fs := planOf [] names age outs (.first there E) cs) (ms := ms.drop (addedFirst names age there).length) (by simp at h1 ⊢; omega)
  have reads : bs.map (·.read) = cs := by rw [← planOf_read (ws := []) (names := names) (age := age) (outs := outs) cs, ← b1, List.map_map]; rfl
  have cut : ms = ms.take (addedFirst names age there).length ++ bs.flatMap Block.names := by rw [b2, List.take_append_drop]
  have picked : picksOf ms (Block.starts (addedFirst names age there).length bs) = bs.map (·.node) := by
    conv => lhs; rw [cut]
    have := Block.starts_picks (bs := bs) (pre := ms.take (addedFirst names age there).length)
    rwa [hfirst] at this
  refine ⟨Block.starts (addedFirst names age there).length bs, Block.starts_rise, fun i hi => ?_, by rw [Block.starts_length, ← reads, List.length_map], fun i c hc => ?_, fun D W S A hD hA hAo hAf hO hl st0 Ts gs res hfit hpass hrun => ?_⟩
  · have := (Block.starts_within hi).2
    rw [cut, List.length_append, hfirst]; exact this
  · have := Block.starts_read (pre := (addedFirst names age there).map fun x => x.1.loseRows x.2) reads hc
    rw [List.length_map, b1] at this; exact this
  have hpicks := picked
  rw [picked] at hrun
  · let before := timedLosses W (ms.take (addedFirst names age there).length) (addedFirst names age there)
    obtain ⟨t1, t2⟩ := timedLosses_written (D := D) (S := S) (W := W) hfirst
    have parts : withMoment S (fun m => meaning D (W m) m) ms ((addedFirst names age there).map (fun x => x.1.loseRows x.2) ++ (planOf [] names age outs (.first there E) cs).flatMap Frame.written) =
        before.map (·.written D S) ++ (bs.map (·.at W)).flatMap (·.written D S) := by
      rw [withMoment_append h1, b3 D W S, t1, List.length_map]
    rw [parts] at hl ⊢
    let k : String → String := fun n => ((before.find? fun l => l.table.name = n).map (·.node)).getD ""
    have named : ∀ l ∈ before, l.node = k l.table.name ∧ l.world = W l.node := fun l hl => by
      refine ⟨?_, by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hl; rfl⟩
      cases hx : before.find? fun x => x.table.name = l.table.name with
      | none => exact absurd (List.find?_eq_none.1 hx l hl) (by simp)
      | some x =>
        have := addedFirst_one hn hnn t2 l hl x (List.mem_of_find?_eq_some hx) (by have h := List.find?_some hx; exact (of_decide_eq_true h).symm)
        simp only [k, hx, ← this]; rfl
    -- the tables that are there, with the rows they have at the first statement
    have pick : ∀ n, ∃ r : Option (List (List Value)), (r = none ∧ (there n).bind (·.fading (age n)) = none ∧ st0.lookup n = none) ∨
        ∃ u f K rows, r = some rows ∧ there n = some u ∧ u.fading (age n) = some f ∧ (∀ j, HeldBy u.types (S j n) K) ∧
          Lost (fun r => ∀ j, (∀ p ∈ Block.starts (addedFirst names age there).length bs, j < p) → ∀ (t : Target) (f : Fading), ((addedFirst names age there).map (fun x => x.1.loseRows x.2) ++ (planOf [] names age outs (.first there E) cs).flatMap Frame.written)[j]? = some (t.loseRows f) → t.name = n →
            f.May (W (ms.getD j "")).env.now (store r)) K rows ∧
          (st0.lookup n = some (some rows) ∨ (st0.lookup n = none ∧ ∀ T ∈ Ts, ∀ r, T n r ↔ r = .ok (rows.map store))) := fun n => by
      have at0 : ∀ {q : Prop}, (there n ≠ none ∧ A.age n ≠ .never → q) → (st0.lookup n = none → q) → q := fun h1 h2 => by
        cases hl : st0.lookup n with
        | none => exact h2 hl
        | some => exact h1 (hpass.starts n (by rw [hl]; nofun))
      cases hu : there n with
      | none => exact ⟨none, .inl ⟨rfl, rfl, at0 (fun h => absurd hu h.1) id⟩⟩
      | some u =>
        cases hx : u.fading (age n) with
        | none =>
          refine ⟨none, .inl ⟨rfl, hx, at0 (fun h => ?_) id⟩⟩
          obtain ⟨f, hf⟩ := Target.fading_some (t := u) (hA.ages n (hin n h.1) ▸ h.2)
          rw [hx] at hf; cases hf
        | some f =>
          have ha : A.age n ≠ .never := by
            rw [hA.ages n (hin n (by rw [hu]; nofun))]; intro e; rw [e, Target.fading, Fading.of_never] at hx; cases hx
          obtain ⟨K, h1, ⟨rows, h2, h3⟩ | ⟨h2, h3⟩⟩ := hpass.own n u hu ha
          · exact ⟨some rows, .inr ⟨u, f, K, rows, rfl, rfl, hx, h1, h3, .inl h2⟩⟩
          · exact ⟨some K, .inr ⟨u, f, K, K, rfl, rfl, hx, h1, Lost.none _, .inr ⟨h2, h3⟩⟩⟩
    obtain ⟨R, hR⟩ := Classical.axiomOfChoice pick
    let O : State := names.filterMap fun m => (R m).map fun rows => (m, some rows)
    have look' : ∀ n, O.lookup n = (R n).map some := fun n => picked_lookup fun hne => by
      rcases hR n with ⟨h, -⟩ | ⟨u, _, _, _, -, h, -⟩
      · exact absurd h hne
      · exact hin n (by rw [h]; nofun)
    have look : ∀ n, (st0 ++ O).lookup n = (R n).map some := fun n => by
      rw [lookup_held, look']
      rcases hR n with ⟨h, -, e⟩ | ⟨_, _, _, _, h, -, -, -, -, e | ⟨e, -⟩⟩ <;> rw [e, h] <;> rfl
    have opens : ∃ C, Opens W S age there k (st0 ++ O) C ∧ Firm A (.first there E) (st0 ++ O) := by
      have sound : ∀ n u f, there n = some u → u.fading (age n) = some f → u.Sound := fun n u f a b =>
        Target.sound_iff.1 (List.all_eq_true.1 hg (u, f) (List.mem_flatMap.2 ⟨n, hin n (by rw [a]; nofun), goes_mem.2 ⟨a, b⟩⟩))
      refine ⟨fun n => (R n).bind fun _ => (there n).map fun u => u.cols.map fun c => (c.name, c.type), fun n => ?_, ⟨fun n u f a b => ?_, fun n ha rows u a b r hr => ?_⟩⟩
      · rcases hR n with ⟨a, b, -⟩ | ⟨u, f, K, rows, a, b, c, d, e, -⟩
        · exact .inl ⟨b, by rw [look, a]; rfl, by show (R n).bind _ = none; rw [a]; rfl⟩
        · refine .inr ⟨u, f, K, rows, b, c, d _, (d "").full (sound n u f b c) c, e.mono fun r _ hr => ?_, by rw [look, a]; rfl, by show (R n).bind _ = _; rw [a, b]; rfl⟩
          -- the DELETE of the table, with its place and its name
          have hx : (u, f) ∈ addedFirst names age there := List.mem_flatMap.2 ⟨n, hin n (by rw [b]; nofun), goes_mem.2 ⟨b, c⟩⟩
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
          have hj' : j < (addedFirst names age there).length := (List.getElem?_eq_some_iff.1 hj).1
          have hms : j < ms.length := by simp at h1; omega
          have hl0 : (⟨W ms[j], ms[j], u, f⟩ : Loss) ∈ before := List.mem_map.2 ⟨(ms[j], (u, f)), List.mem_iff_getElem?.2 ⟨j, by
            rw [List.getElem?_zip_eq_some]; exact ⟨by rw [List.getElem?_take, ite_eq_left hj', List.getElem?_eq_getElem hms], hj⟩⟩, rfl⟩
          have e1 : ms[j] = k n := by have := (named _ hl0).1; rw [hn n u b] at this; exact this
          have := hr j (fun p hp => Nat.lt_of_lt_of_le hj' (Block.starts_within hp).1) u f (by rw [List.getElem?_append_left (by simpa using hj'), List.getElem?_map, hj]; rfl) (hn n u b)
          rwa [List.getD, List.getElem?_eq_getElem hms, Option.getD_some, e1] at this
      · have hu : u.name = n := hn n u a
        have hm : n ∈ names := hin n (by rw [show there n = some u from a]; nofun)
        exact sound n u f a (by rw [Wear.goes, hu, hA.ages n hm] at b; exact b)
      · rw [look] at a
        rcases hR n with ⟨x, -⟩ | ⟨v, f, K, rows, x, y, z, w, e, -⟩
        · rw [x] at a; cases a
        · rw [x] at a; cases a
          cases y.symm.trans (show there n = some u from b)
          exact ((w "").typed r (e.mem hr)).1.trans (allKept_types (sound n u f b z).types)
    obtain ⟨C, o1, o2⟩ := opens
    -- the tables that lose rows are in the state from the start
    have hrun := hrun.holding (O := O) (fun n c hc => by
      rw [look'] at hc
      rcases hR n with ⟨x, -⟩ | ⟨u, _, _, _, x, y, -⟩
      · rw [x] at hc; cases hc
      · rw [x] at hc; cases hc; exact ⟨he1 n u y, rfl⟩) fun x hx n rows hn hc => by
      rw [look'] at hc
      rcases hR n with ⟨y, -⟩ | ⟨_, _, _, _, y, -, -, -, -, z | ⟨-, z⟩⟩
      · rw [y] at hc; cases hc
      · rw [z] at hn; cases hn
      · rw [y] at hc; cases hc
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact z _ (List.of_mem_zip hy).1
    have own : ∀ {n c}, res.1.lookup n = some c → (res.1 ++ O).lookup n = some c := fun hc => by rw [lookup_held, hc]; rfl
    obtain ⟨st', l1, l2, l3⟩ := o1.losses (D := D) (E := E) (before := before) hA hn t2 named he1 he2 hAo hin hg hnn
    have first : ∀ {l res}, Script.EvAt E st' l res → Script.EvAt E [] (before.map (·.written D S) ++ l) res := fun h => l1.ev hD h
    have went := first .done
    rw [List.append_nil] at went
    have frames : (bs.map (·.at W)).map Block.frame = planOf [] names age outs (.first there E) cs := by
      rw [List.map_map, ← b1]; exact List.map_congr_left fun b _ => b.at_frame
    have hnode : (bs.map (·.at W)).map (·.node) = bs.map (·.node) := by rw [List.map_map]; rfl
    have hread : (bs.map (·.at W)).map (·.read) = cs := by rw [List.map_map]; exact reads
    rcases Script.read_written hD hAf (by
      cases hw : A.out Core.workName with
      | none => rfl
      | some f => obtain ⟨a, b⟩ := hA.lists.out _ f hw; exact absurd a (hA.work f b)) (l3.same l2) (o2.same l2) (plan_enough hA frames hn hf) (fun b hb => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
      refine ⟨b.at_on, by rw [hA.shared]; exact Command.only_true _, ?_, hO _⟩
      unfold Wear.shares; rw [hA.shared]; cases (b.at W).read.target? <;> rfl) l2 (hpass.length.trans (by rw [← hread, List.length_map])) (fun x hx n => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      obtain ⟨h5, h6⟩ := List.getElem?_zip_eq_some.1 hi
      rw [List.getElem?_map, Option.map_eq_some_iff] at h6
      obtain ⟨b, h6, h7⟩ := h6
      refine (hpass.away i x.1 b.node b.read h5 (by rw [hpicks, List.getElem?_map, h6]; rfl) (by rw [← reads, List.getElem?_map, h6]; rfl) n).imp (fun ⟨a, b⟩ => ?_) fun h => h7 ▸ h
      show (st0 ++ O).lookup n ≠ none
      rw [look]
      rcases hR n with ⟨-, z, -⟩ | ⟨_, _, _, _, y, -⟩
      · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 a
        obtain ⟨f, hf⟩ := Target.fading_some (t := u) (hA.ages n (hin n a) ▸ b)
        rw [hu, Option.bind_some, hf] at z; cases z
      · rw [y]; exact nofun) (hl.after went) (fun x hx n r hr => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      obtain ⟨h5, h6⟩ := List.getElem?_zip_eq_some.1 hi
      rw [List.getElem?_map, Option.map_eq_some_iff] at h5
      obtain ⟨b, h5, h7⟩ := h5
      obtain ⟨c1, c2⟩ := hfit i x.2 h6 n r hr
      refine ⟨c1, fun l hl hn' => ?_⟩
      rw [← h7] at hl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨p, d1, d2⟩ := Block.starts_after (pre := ms.take (addedFirst names age there).length) (cs := (addedFirst names age there).map fun x => x.1.loseRows x.2) (by rw [List.length_map, hfirst]) h5
      rw [hfirst] at d1 d2
      obtain ⟨j, e1, e2, e3, e4⟩ := d2 l0 hl0
      have := c2 p d1 j e1 e2 l0.table l0.fading (by rw [← b1]; exact e3) hn'
      rw [cut, e4] at this
      exact this) (by rw [hnode, hread]; exact hrun) with ⟨s, c1, c2⟩ | ⟨s, e, c1⟩
    · exact .inl ⟨s, first c1, fun n c hc => (c2 n).trans (own hc)⟩
    · exact .inr ⟨s, e, first c1⟩

end Flowtract.GoogleSql.Tree
