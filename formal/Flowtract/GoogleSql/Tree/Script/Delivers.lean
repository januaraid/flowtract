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

意味: `Script.EvAt` と同じ。ただし、文のそれぞれの後に、`gs` の、その文の所の許す行のいくつかが、スクリプトの持つテーブルから消えてよい（`Command.Fades`）。また、どのテーブルも変えない文（`Command.Quiet`）は、行わずに先へ進んでもよい。 -/
inductive Script.Skips (E : String → Option Bool) : State → List (Tables × Meaning × Command) → List Perish → State × Option Err → Prop
  | done {st gs} : Script.Skips E st [] gs (st, none)
  | next {st T M c g st1 st2 cs gs res} : Step.Ev M E T st c (.ok st1) → c.Fades g st1 st2 → Script.Skips E st2 cs gs res → Script.Skips E st ((T, M, c) :: cs) (g :: gs) res
  | stop {st T M c cs gs e} : Step.Ev M E T st c (.error e) → Script.Skips E st ((T, M, c) :: cs) gs (st, some e)
  | pass {st T M c g cs gs res} : c.Quiet → Script.Skips E st cs gs res → Script.Skips E st ((T, M, c) :: cs) (g :: gs) res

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

/-- 意味: 2 つの状態の下で、どの時点の外の内容についても、文が同じものを見つけ、`st` の持つものを `s` も持つこと。外に在るままの内容を、`s` だけが、自分の書いたものとして持っていてもよい。 -/
structure State.Like (E : String → Option Bool) (S : String → Tables) (st s : State) : Prop where
  tables : ∀ j, s.tables (S j) = st.tables (S j)
  has : ∀ n p, s.has E n p = st.has E n p
  own : ∀ n c, st.lookup n = some c → s.lookup n = some c

variable {S : String → Tables} {s s' : State}

theorem State.Like.same (h : State.Like E S st s) (h1 : SameState s s') : State.Like E S st s' :=
  ⟨fun j => (h1.tables _).trans (h.tables j), fun n p => (h1.has n p).trans (h.has n p), fun n c hc => (h1 n).trans (h.own n c hc)⟩

theorem State.Like.append (h : State.Like E S st s) (l : State) : State.Like E S (l ++ st) (l ++ s) := by
  refine ⟨fun j => ?_, fun n p => ?_, fun n c => ?_⟩
  · funext n r
    have := congrFun (congrFun (h.tables j) n) r
    simp only [State.tables, List.lookup_append] at this ⊢
    cases l.lookup n with
    | some => rfl
    | none => simpa using this
  · have := h.has n p
    simp only [State.has, List.lookup_append] at this ⊢
    cases l.lookup n with
    | some => rfl
    | none => simpa using this
  · have := h.own n c
    simp only [List.lookup_append]
    cases l.lookup n with
    | some => exact id
    | none => simpa using this

theorem State.Like.step (h : State.Like E S st s) {M : Meaning} {j : String} {c : Command} {res} (h1 : Step.Ev M E (S j) st c res) :
    match res with
    | .ok st1 => ∃ s1, Step.Ev M E (S j) s c (.ok s1) ∧ State.Like E S st1 s1
    | .error e => Step.Ev M E (S j) s c (.error e) := by
  have runs : c.runs E st → c.runs E s := by cases c <;> simp only [Command.runs, h.has] <;> exact id
  cases h1 with
  | run a b => exact ⟨_, .run (runs a) (h.tables j ▸ b), h.append _⟩
  | fail a b => exact .fail (runs a) (h.tables j ▸ b)
  | there a b => exact .there a (by rw [h.has]; exact b)
  | keep a b => exact ⟨_, .keep a (by rw [h.has]; exact b), h⟩
  | drop a => exact ⟨_, .drop (by rw [h.has]; exact a), h.append [_]⟩
  | dropErr a => exact .dropErr (by rw [h.has]; exact a)

/-- The same rows go from both. -/
theorem State.Like.fades (h : State.Like E S st s) {c : Command} {g : Perish} (h1 : c.Fades g st st') : ∃ s', c.Fades g s s' ∧ State.Like E S st' s' := by
  unfold Command.Fades at h1 ⊢
  split at h1
  · rename_i hb
    exact ⟨s, by rw [ite_eq_left hb], h1 ▸ h⟩
  · rename_i hb
    have look : ∀ n, (st' ++ s).lookup n = (st'.lookup n).or (s.lookup n) := fun n => List.lookup_append
    have kept : ∀ n c, st'.lookup n = some c → (st' ++ s).lookup n = some c := fun n c hc => by rw [look, hc]; rfl
    have gone : ∀ n, st'.lookup n = none → st.lookup n = none ∧ (st' ++ s).lookup n = s.lookup n := fun n hn => by
      refine ⟨?_, by rw [look, hn]; rfl⟩
      rcases h1 n with e | ⟨_, _, _, e, _⟩
      · rw [← e]; exact hn
      · rw [hn] at e; cases e
    refine ⟨st' ++ s, by
      rw [ite_eq_right hb]
      intro n
      rcases h1 n with e | ⟨rows, rows', a, b, c, d⟩
      · refine .inl ?_
        cases hn : st'.lookup n with
        | none => exact (gone n hn).2
        | some c => rw [kept n c hn, h.own n c (e ▸ hn)]
      · exact .inr ⟨rows, rows', h.own n _ a, kept n _ b, c, d⟩, fun j => ?_, fun n p => ?_, kept⟩
    · funext n r
      cases hn : st'.lookup n with
      | none =>
        obtain ⟨a, b⟩ := gone n hn
        have := congrFun (congrFun (h.tables j) n) r
        simp only [State.tables, a, b, hn] at this ⊢
        exact this
      | some c => simp only [State.tables, kept n c hn, hn]
    · cases hn : st'.lookup n with
      | none =>
        obtain ⟨a, b⟩ := gone n hn
        have := h.has n p
        simp only [State.has, a, b, hn] at this ⊢
        exact this
      | some c => simp only [State.has, kept n c hn, hn]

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

/-- **A run of the statements as they were read is a run of the written list, or the written list can fail.**

題名: 読んだ文の並びのどの実行も、期限で消えうる行のために書き加えた並びの実行であるか、書き加えた並びが、エラーで終わりうる

「か」の後が成り立つのは、何も変えない文を飛ばした所で、書き加えた並びのその文がエラーになるときだけである。エラーを許さないと分かっている並びでは、起きない。

変数:
* `A` — どのテーブルの行が消えうるか。スクリプトは、ほかの者も書くテーブルを変えない
* `bs` — 読んだ文のそれぞれに、書き加えたものと、時点の名前を付けたもの
* `k`、`C`、`s` — 最初の文の前に分かっていることと、テーブルの列と、書き加えた並びの状態
* `st` — 読んだ並びの状態。どの文も、`s` の下と同じものを見つける
* `hl` — 書き加えた並びの、どの文にも、許される結果かエラーがある
* `gs` — 読んだ文のそれぞれの後に消えていてよい行。どれも、書き加えた DELETE が消してよいもの
* `res` — 読んだ並びの後の状態と、エラーで終わったときはそのエラー -/
theorem Script.read_written (hD : Aging.Free D) (hA : A.Fair S) : ∀ {bs : List Block} {k : Known} {C : Shapes} {st s : State} {gs : List Perish} {res}, Knows A E k C s → Firm A k s → Enough A E k bs →
    (∀ b ∈ bs, b.On W ∧ b.read.only (noCopy A.shared) = true ∧ A.shares b.read = false ∧ A.Outer (S b.node)) → State.Like E S st s → Script.LivesAt E s (bs.flatMap (·.written D S)) → (∀ p ∈ bs.zip gs, p.1.Takes A p.2) →
    Script.Skips E st (withMoment S (fun m => meaning D (W m) m) (bs.map (·.node)) (bs.map (·.read))) gs res →
    (∃ s', Script.EvAt E s (bs.flatMap (·.written D S)) (s', res.2) ∧ State.Like E S res.1 s') ∨ ∃ s' e, Script.EvAt E s (bs.flatMap (·.written D S)) (s', some e)
  | [], _, _, _, s, _, _, _, _, _, _, hs, _, _, h1 => by cases h1; exact .inl ⟨s, .done, hs⟩
  | b :: bs, k, C, st, s, gs, res, h, hf, ⟨hb, he⟩, hp, hs, hl, ht0, h1 => by
    obtain ⟨hW, ho, hn, hO⟩ := hp b (.head _)
    have d1 := h.dated hf hO
    rw [List.flatMap_cons] at hl ⊢
    cases h1 with
    | next h2 hg h3 =>
      obtain ⟨s1, h2, hs1⟩ := hs.step h2
      obtain ⟨s1', hg, hs1⟩ := hs1.fades hg
      obtain ⟨C1, h4⟩ := Step.Ev.free (x := b.timed none []) (A := A) (C := C) hn h2
      obtain ⟨_, a1, a2, a3, -⟩ := h.step hD hA hb hW ho d1 h4
      simp only [hn, Bool.false_eq_true, ite_false] at a2
      subst a2
      have f1 := hf.after hD h hb a1
      obtain ⟨s2, b1, b2, b3⟩ := a3.gap (D := D) (S := S) (st' := s1') (to := none) (also := []) hb (fun _ => rfl) hW (a3.dated f1 hO) (a3.fades hb (fun _ => rfl) hW (ht0 _ (.head _)) hg)
      have f2 : Firm A (k.after A.shared b.read) s2 := by
        refine Firm.same ⟨f1.sound, fun n ha rows t hr ht r hm => ?_⟩ b2
        have h5 := a3.fades hb (fun _ => rfl) hW (ht0 _ (.head _)) hg
        unfold Wear.Gap at h5
        split at h5
        · rw [h5] at hr; exact f1.spans n ha rows t hr ht r hm
        · rcases h5 n with e | ⟨_, all, kept, -, x, y, z⟩
          · exact f1.spans n ha rows t (e ▸ hr) ht r hm
          · cases y.symm.trans hr
            exact f1.spans n ha all t x ht r (z.mem hm)
      have one : Script.EvAt E s (b.written D S) (s2, none) := by
        have := b1.ev (E := E) hD .done
        rw [List.append_nil] at this
        exact .next (Step.worn_ev hD a1) this
      rcases Script.read_written hD hA b3 f2 he (fun y h => hp y (.tail _ h)) (hs1.same b2) (hl.after one) (fun p hp => ht0 p (.tail _ hp)) h3 with ⟨r, c1, c2⟩ | ⟨r, e, c1⟩
      · exact .inl ⟨r, one.append c1, c2⟩
      · exact .inr ⟨r, e, one.append c1⟩
    | stop h2 =>
      have h2 := hs.step h2
      exact .inl ⟨s, .stop (Step.worn_ev hD (h.step hD hA hb hW ho d1 (Step.Ev.free (x := b.timed none []) (A := A) (C := C) hn h2))), hs⟩
    | pass hc h3 =>
      obtain ⟨r, h4⟩ := hl [] _ _ s rfl .done
      obtain ⟨ka, kl⟩ := Known.quiet (A := A) hc k
      rw [ka] at he
      cases r with
      | error e => exact .inr ⟨s, e, .stop h4⟩
      | ok s1 =>
        obtain rfl := (hc.lossyAll _).stays h4
        obtain ⟨s2, b1, b2, b3⟩ := h.gap (D := D) (S := S) (st' := s1) (to := none) (also := []) hb kl hW d1 (by
          unfold Wear.Gap
          split
          · rfl
          · exact fun _ => .inl rfl)
        have one : Script.EvAt E s1 (b.written D S) (s2, none) := by
          have := b1.ev (E := E) hD .done
          rw [List.append_nil] at this
          exact .next h4 this
        rcases Script.read_written hD hA b3 (hf.same b2) he (fun y h => hp y (.tail _ h)) (hs.same b2) (hl.after one) (fun p hp => ht0 p (.tail _ hp)) h3 with ⟨r, c1, c2⟩ | ⟨r, e, c1⟩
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

/-- **A script as it was read, against everything that was written for it.** The moments of the statements that were read are moments of the written list, in the same order.

題名: 読んだ文のそれぞれに、書いた並びの時点の名前が、順のとおりに付き、読んだ文のどの実行も、書いた並びの実行であるか、書いた並びが、エラーで終わりうる

ほかの者も書くテーブルを変えない並びについて述べる。

変数:
* `W0` — どの時点でもよい
* `names`、`age`、`there` — スクリプトの作るか変えるテーブルと、その期限と、最初の文の前に在るもの。`outs`: 読むだけのテーブルの消えうる行
* `cs` — 読んだ文。`ms`: 書いた文のそれぞれの名前
* `hf` — 変換が、書き加えるものが足りるために確かめたこと
* `hS` — 最初の文の前に在るテーブルの内容は 1 つで、どの時点にも同じである
* `hl` — 書いた並びのどの文にも、許される結果かエラーがある -/
theorem script_read (W0 : String → World) {names : List String} {age : String → Schema.Expiry} {outs : List Fading} {there : String → Option Target} {cs : List Command} {ms : List String} {E : String → Option Bool}
    (h1 : ms.length = (plannedOf [] names age outs (.first there E) cs).length) (hn : ∀ n, Calls n (there n))
    (hf : planFits [] names age outs E (.first there E) cs = true) (hg : (addedFirst names age there).all (·.1.sound) = true) (hnn : names.Nodup) (hin : ∀ n, there n ≠ none → n ∈ names)
    (he1 : ∀ n t, there n = some t → E n = some true) (he2 : ∀ n ∈ names, there n = none → age n ≠ .never → E n ≠ some true) :
    ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < ms.length) ∧ is.length = cs.length ∧
      ∀ (D : Decls) (W : String → World) (S : String → Tables) (A : Wear), Aging.Free D → A.Matches [] names age outs → (∀ n, A.out n ≠ none → there n ≠ none → age n ≠ .never) → A.Fair S → (∀ j, A.Outer (S j)) →
        (∀ n u, there n = some u → ∃ rows, ∀ j, HeldBy u.types (S j n) rows) → Script.LivesAt E [] (withMoment S (fun m => meaning D (W m) m) ms (plannedOf [] names age outs (.first there E) cs)) →
        ∀ {gs res}, MayGo (fun n => A.age n ≠ .never) W ms (plannedOf [] names age outs (.first there E) cs) is gs → Script.Skips E [] (withMoment S (fun m => meaning D (W m) m) (picksOf ms is) cs) gs res →
          (∃ s, Script.EvAt E [] (withMoment S (fun m => meaning D (W m) m) ms (plannedOf [] names age outs (.first there E) cs)) (s, res.2) ∧ State.Like E S res.1 s) ∨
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
  refine ⟨Block.starts (addedFirst names age there).length bs, Block.starts_rise, fun i hi => ?_, by rw [Block.starts_length, ← reads, List.length_map], fun D W S A hD hA hAo hAf hO hS hl gs res hfit hrun => ?_⟩
  · have := (Block.starts_within hi).2
    rw [cut, List.length_append, hfirst]; exact this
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
    -- the tables that are there, with all their rows
    have opens : ∃ st C, Opens W S age there k st C ∧ Firm A (.first there E) st ∧ State.Like E S [] st := by
      have pick : ∀ n, ∃ r : Option (List (List Value)), (r = none ∧ (there n).bind (·.fading (age n)) = none) ∨
          ∃ u f rows, r = some rows ∧ there n = some u ∧ u.fading (age n) = some f ∧ ∀ j, HeldBy u.types (S j n) rows := fun n => by
        cases hu : there n with
        | none => exact ⟨none, .inl ⟨rfl, rfl⟩⟩
        | some u =>
          cases hx : u.fading (age n) with
          | none => exact ⟨none, .inl ⟨rfl, hx⟩⟩
          | some f => obtain ⟨rows, h⟩ := hS n u hu; exact ⟨some rows, .inr ⟨u, f, rows, rfl, rfl, hx, h⟩⟩
      obtain ⟨R, hR⟩ := Classical.axiomOfChoice pick
      have look : ∀ n, List.lookup n (names.filterMap fun m => (R m).map fun rows => (m, some rows)) = (R n).map some := fun n => picked_lookup fun hne => by
        rcases hR n with ⟨h, -⟩ | ⟨u, _, _, -, h, -⟩
        · exact absurd h hne
        · exact hin n (by rw [h]; nofun)
      have sound : ∀ n u f, there n = some u → u.fading (age n) = some f → u.Sound := fun n u f a b =>
        Target.sound_iff.1 (List.all_eq_true.1 hg (u, f) (List.mem_flatMap.2 ⟨n, hin n (by rw [a]; nofun), goes_mem.2 ⟨a, b⟩⟩))
      refine ⟨names.filterMap fun m => (R m).map fun rows => (m, some rows), fun n => (R n).bind fun _ => (there n).map fun u => u.cols.map fun c => (c.name, c.type), fun n => ?_, ⟨fun n u f a b => ?_, fun n ha rows u a b r hr => ?_⟩,
        ⟨fun j => ?_, fun n p => ?_, nofun⟩⟩
      · rcases hR n with ⟨a, b⟩ | ⟨u, f, rows, a, b, c, d⟩
        · exact .inl ⟨b, by rw [look, a]; rfl, by show (R n).bind _ = none; rw [a]; rfl⟩
        · exact .inr ⟨u, f, rows, rows, b, c, d _, (d "").full (sound n u f b c) c, .none _, by rw [look, a]; rfl, by show (R n).bind _ = _; rw [a, b]; rfl⟩
      · have hu : u.name = n := hn n u a
        have hm : n ∈ names := hin n (by rw [show there n = some u from a]; nofun)
        exact sound n u f a (by rw [Wear.goes, hu, hA.ages n hm] at b; exact b)
      · rw [look] at a
        rcases hR n with ⟨x, -⟩ | ⟨v, f, rows', x, y, z, w⟩
        · rw [x] at a; cases a
        · rw [x] at a; cases a
          cases y.symm.trans (show there n = some u from b)
          exact ((w "").typed r hr).1.trans (allKept_types (sound n u f b z).types)
      · funext n r
        simp only [State.tables, look, List.lookup_nil]
        rcases hR n with ⟨x, -⟩ | ⟨v, f, rows', x, y, z, w⟩
        · rw [x]; rfl
        · rw [x]; exact propext ((w j).only r).symm
      · simp only [State.has, look, List.lookup_nil]
        rcases hR n with ⟨x, -⟩ | ⟨v, f, rows', x, y, z, w⟩
        · rw [x]; rfl
        · rw [x, he1 n v y]; rfl
    obtain ⟨st, C, o1, o2, o3⟩ := opens
    obtain ⟨st', l1, l2, l3⟩ := o1.losses (D := D) (E := E) (before := before) hA hn t2 named he1 he2 hAo hin hg hnn
    have first : ∀ {l res}, Script.EvAt E st' l res → Script.EvAt E [] (before.map (·.written D S) ++ l) res := fun h => l1.ev hD h
    have went := first .done
    rw [List.append_nil] at went
    have frames : (bs.map (·.at W)).map Block.frame = planOf [] names age outs (.first there E) cs := by
      rw [List.map_map, ← b1]; exact List.map_congr_left fun b _ => b.at_frame
    have hnode : (bs.map (·.at W)).map (·.node) = bs.map (·.node) := by rw [List.map_map]; rfl
    have hread : (bs.map (·.at W)).map (·.read) = cs := by rw [List.map_map]; exact reads
    rcases Script.read_written hD hAf (l3.same l2) (o2.same l2) (plan_enough hA frames hn hf) (fun b hb => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
      refine ⟨b.at_on, by rw [hA.shared]; exact Command.only_true _, ?_, hO _⟩
      unfold Wear.shares; rw [hA.shared]; cases (b.at W).read.target? <;> rfl) (o3.same l2) (hl.after went) (fun x hx n r hr => by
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
    · exact .inl ⟨s, first c1, c2⟩
    · exact .inr ⟨s, e, first c1⟩

end Flowtract.GoogleSql.Tree
