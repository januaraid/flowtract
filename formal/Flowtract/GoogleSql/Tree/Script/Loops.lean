import Flowtract.GoogleSql.Tree.Script.Control

/-!
# Flowtract.GoogleSql.Tree.Script.Loops — loops whose rounds are counted before the script runs

`Prog` is a script with loops, `Prog.Ends` its meaning, `Prog.unroll` the script without loops (`Control.Flow`) that is written for it. From there `Flow.flat` goes on.

* `each` — FOR over a constant array: the row variable gets one value after the other, and the statements are repeated for each. The number of rounds is in the script.
* `loop` — WHILE, REPEAT, and LOOP with one `IF c THEN BREAK; END IF;` among its own statements. All three are the same: the statements before the test, the
  test, and, if it does not leave the loop, the statements behind it (`Loop`).

**The number of rounds is a guess that no established verification rests on.** `loop k …` is written as `k + 1` rounds. In the first `k` rounds leaving the loop is written as RAISE, and in the
last one going on is. So no statement of the loop needs a flag, and any statement may stand in it. If the guess is wrong, the written script fails, and normal
execution cannot be proved. `unroll_ok`: if the written script cannot fail, no loop starts a further round (`Prog.Over`), and both have the same results.
A run without end starts a further round of some loop, so there is none either.

What is said of a script that can fail is less: with a wrong guess the written script fails although the script itself might end successfully, in a state the written script
never reaches. So a statement about all successful runs of the written script says something about the script only together with the proof that the written script cannot fail. Only FOR over a constant array has no
such gap (`unroll_exact`).

BREAK and CONTINUE at other places, and loops whose number of rounds depends on data, are not here (`Script.Items` refuses them).
-/

namespace Flowtract.GoogleSql.Tree.Control

variable {α σ : Type}

/-! ## Scripts with loops -/

/-- 意味: 1 つの検査で抜ける繰り返しの、検査とその場所。

* `c` — 条件
* `want` — 条件が TRUE のときに抜ける（REPEAT、`IF c THEN BREAK`）なら真。TRUE でないときに抜ける（WHILE）なら偽
* `out` — 抜けるときの文。何もしない（BREAK）
* `back` — 続けるときの文の場所 -/
structure Loop (α : Type) where
  c : α
  want : Bool
  out : α
  back : α

/-- 意味: 分岐とハンドラーと繰り返しのあるスクリプト。`each` と `loop` のほかは、`Flow` と同じ。

* `each` — FOR。`rows` の 1 つずつについて、それ（行の変数に値を入れる文）と `body` を実行する
* `loop` — `before`、検査、`after` の繰り返し。`k` は、最後まで実行する回数の見込みで、意味には使わない -/
inductive Prog (α : Type) where
  | done
  | stmt (a : α) (rest : Prog α)
  | raise (a : α) (rest : Prog α)
  | ifs (c y n : α) (yes no rest : Prog α)
  | guarded (body : Prog α) (h : α) (handler rest : Prog α)
  | each (rows : List α) (body rest : Prog α)
  | loop (k : Nat) (d : Loop α) (before after rest : Prog α)

/-- 意味: スクリプト `p` の後に `q` を続けたもの。 -/
def Prog.append : Prog α → Prog α → Prog α
  | .done, q => q
  | .stmt a r, q => .stmt a (r.append q)
  | .raise a r, q => .raise a (r.append q)
  | .ifs c y n yes no r, q => .ifs c y n yes no (r.append q)
  | .guarded b h hd r, q => .guarded b h hd (r.append q)
  | .each rows b r, q => .each rows b (r.append q)
  | .loop k d a b r, q => .loop k d a b (r.append q)

/-! ## The meaning -/

/-- 意味: 状態 `s` から始めた 1 回が、抜けずに状態 `v` で終わること。 -/
def Loop.Round (W : World α σ) (d : Loop α) (A B : σ → Out σ → Prop) (s v : σ) : Prop :=
  ∃ u w, A s (.on u) ∧ W.test d.c u (some !d.want) w ∧ B w (.on v)

/-- 意味: 状態 `s` から始めて、抜けずに `n` 回終えたときの状態が `t` でありうること。 -/
def Loop.Goes (W : World α σ) (d : Loop α) (A B : σ → Out σ → Prop) : Nat → σ → σ → Prop
  | 0, s, t => t = s
  | n + 1, s, t => ∃ v, d.Round W A B s v ∧ Loop.Goes W d A B n v t

/-- 意味: 状態 `s` から始めた 1 回の中で、繰り返しが `o` で終わること。抜けるか、失敗する。 -/
def Loop.Stops (W : World α σ) (d : Loop α) (A B : σ → Out σ → Prop) (s : σ) (o : Out σ) : Prop :=
  (∃ t, o = .fail t ∧ A s (.fail t)) ∨ ∃ u, A s (.on u) ∧
    ((∃ w, W.test d.c u none w ∧ o = .fail w) ∨ (∃ w, W.test d.c u (some d.want) w ∧ W.step d.out w o) ∨
      (∃ w, W.test d.c u (some !d.want) w ∧ ∃ t, o = .fail t ∧ B w (.fail t)))

/-- 意味: 状態 `s` から始めた繰り返しが、何回かの後に `o` で終わること。 -/
def Loop.Ends (W : World α σ) (d : Loop α) (A B : σ → Out σ → Prop) (s : σ) (o : Out σ) : Prop :=
  ∃ n t, d.Goes W A B n s t ∧ d.Stops W A B t o

/-- 意味: `rows` の 1 つずつについて、それと `B` を順に実行した結果が、`o` でありうること。 -/
def eachEnds (W : World α σ) (B : σ → Out σ → Prop) : List α → σ → Out σ → Prop
  | [], s, o => o = .on s
  | a :: as, s, o => andThen (W.step a s) (fun t => andThen (B t) (fun u => eachEnds W B as u)) o

/-- **The meaning of a script with loops.** A run that does not end has no result here; `Prog.Over` speaks about those.

意味: スクリプトを状態 `s` から実行した結果が、`o` でありうること。繰り返しは、終わるまでに何回かかってもよい。 -/
def Prog.Ends (W : World α σ) : Prog α → σ → Out σ → Prop
  | .done, s, o => o = .on s
  | .stmt a r, s, o => andThen (W.step a s) (fun t => Prog.Ends W r t) o
  | .raise _ _, s, o => o = .fail s
  | .ifs c _ _ yes no r, s, o => andThen (choice W c (fun t => Prog.Ends W yes t) (fun t => Prog.Ends W no t) s) (fun t => Prog.Ends W r t) o
  | .guarded b _ h r, s, o => andThen (caught (Prog.Ends W b s) fun t => Prog.Ends W h t) (fun t => Prog.Ends W r t) o
  | .each rows b r, s, o => andThen (eachEnds W (fun t => Prog.Ends W b t) rows s) (fun t => Prog.Ends W r t) o
  | .loop _ d a b r, s, o => andThen (d.Ends W (fun t => Prog.Ends W a t) (fun t => Prog.Ends W b t) s) (fun t => Prog.Ends W r t) o

/-- 意味: FOR の中の文 `V` について `Prog.Over` のことが起こりうること。 -/
def eachOver (W : World α σ) (B : σ → Out σ → Prop) (V : σ → Prop) : List α → σ → Prop
  | [], _ => False
  | a :: as, s => ∃ t, W.step a s (.on t) ∧ (V t ∨ ∃ u, B t (.on u) ∧ eachOver W B V as u)

/-- 意味: 繰り返しが、見込みの `k` 回を超えて続くか、その中の文 `VA` か `VB` について `Prog.Over` のことが起こりうること。 -/
def Loop.Over (W : World α σ) (d : Loop α) (A B : σ → Out σ → Prop) (VA VB : σ → Prop) (k : Nat) (s : σ) : Prop :=
  (∃ t, d.Goes W A B (k + 1) s t) ∨ ∃ n t, d.Goes W A B n s t ∧ (VA t ∨ ∃ u w, A t (.on u) ∧ W.test d.c u (some !d.want) w ∧ VB w)

/-- **Some run starts more rounds than were counted.** A run without end is one of them: only a loop can go on for ever, and it then starts every round.

意味: スクリプトを状態 `s` から実行して、どこかの繰り返しが、見込みの回数を超えて続きうること。終わらない実行があれば、これが成り立つ。 -/
def Prog.Over (W : World α σ) : Prog α → σ → Prop
  | .done, _ => False
  | .stmt a r, s => False ∨ ∃ t, W.step a s (.on t) ∧ Prog.Over W r t
  | .raise _ _, _ => False
  | .ifs c _ _ yes no r, s => ((∃ t, W.test c s (some true) t ∧ Prog.Over W yes t) ∨ (∃ t, W.test c s (some false) t ∧ Prog.Over W no t)) ∨
      ∃ t, choice W c (fun t => Prog.Ends W yes t) (fun t => Prog.Ends W no t) s (.on t) ∧ Prog.Over W r t
  | .guarded b _ h r, s => (Prog.Over W b s ∨ ∃ t, Prog.Ends W b s (.fail t) ∧ Prog.Over W h t) ∨
      ∃ t, caught (Prog.Ends W b s) (fun t => Prog.Ends W h t) (.on t) ∧ Prog.Over W r t
  | .each rows b r, s => eachOver W (fun t => Prog.Ends W b t) (fun t => Prog.Over W b t) rows s ∨
      ∃ t, eachEnds W (fun t => Prog.Ends W b t) rows s (.on t) ∧ Prog.Over W r t
  | .loop k d a b r, s => d.Over W (fun t => Prog.Ends W a t) (fun t => Prog.Ends W b t) (fun t => Prog.Over W a t) (fun t => Prog.Over W b t) k s ∨
      ∃ t, d.Ends W (fun t => Prog.Ends W a t) (fun t => Prog.Ends W b t) s (.on t) ∧ Prog.Over W r t

/-! ## Without loops -/

/-- 意味: `rows` の 1 つずつについて、それと `B` を並べたもの。 -/
def copies (B : Flow α) : List α → Flow α
  | [] => .done
  | a :: as => .stmt a (B.append (copies B as))

/-- 意味: 繰り返しの検査。抜けるなら `leave`、続けるなら `go`。 -/
def Loop.test (d : Loop α) (leave go : Flow α) : Flow α :=
  match d.want with
  | true => .ifs d.c d.out d.back leave go .done
  | false => .ifs d.c d.back d.out go leave .done

/-- 意味: 繰り返しを `k + 1` 回分並べたもの。初めの `k` 回では抜けることを、最後の回では続けることを、失敗にする。 -/
def Loop.turns (d : Loop α) (A B : Flow α) : Nat → Flow α
  | 0 => A.append (d.test (.stmt d.out .done) (.raise d.back .done))
  | k + 1 => A.append (d.test (.raise d.out .done) (B.append (Loop.turns d A B k)))

/-- 意味: 繰り返しを、見込みの回数だけ並べて書いたスクリプト。 -/
def Prog.unroll : Prog α → Flow α
  | .done => .done
  | .stmt a r => .stmt a r.unroll
  | .raise a r => .raise a r.unroll
  | .ifs c y n yes no r => .ifs c y n yes.unroll no.unroll r.unroll
  | .guarded b h hd r => .guarded b.unroll h hd.unroll r.unroll
  | .each rows b r => (copies b.unroll rows).append r.unroll
  | .loop k d a b r => (d.turns a.unroll b.unroll k).append r.unroll

/-- 意味: 回数を見込んだ繰り返し（`loop`）があること。 -/
def Prog.loose : Prog α → Bool
  | .done => false
  | .stmt _ r => r.loose
  | .raise _ r => r.loose
  | .ifs _ _ _ yes no r => yes.loose || (no.loose || r.loose)
  | .guarded b _ hd r => b.loose || (hd.loose || r.loose)
  | .each _ b r => b.loose || r.loose
  | .loop .. => true

/-- A handler that can end successfully would take the failure that a wrong count is written as for one of the script.

意味: ハンドラーのあるブロックごとに、ハンドラーが決して成功して終わらないか、ブロックとハンドラーに、回数を見込んだ繰り返しが無いこと。 -/
def Prog.closed : Prog α → Bool
  | .done => true
  | .stmt _ r => r.closed
  | .raise _ r => r.closed
  | .ifs _ _ _ yes no r => yes.closed && (no.closed && r.closed)
  | .guarded b _ hd r => (hd.unroll.fails || (!b.loose && !hd.loose)) && (b.closed && (hd.closed && r.closed))
  | .each _ b r => b.closed && r.closed
  | .loop _ _ a b r => a.closed && (b.closed && r.closed)

/-- 意味: 部分のうち `f` が何かを返すものが、`each` の行としてだけ現れ、どの `each` の行も `good` に当たること。 -/
def Prog.counts {μ : Type} (f : α → Option μ) (good : List α → Bool) : Prog α → Bool
  | .done => true
  | .stmt a r => (f a).isNone && r.counts f good
  | .raise _ r => r.counts f good
  | .ifs _ y n yes no r => (f y).isNone && (f n).isNone && yes.counts f good && no.counts f good && r.counts f good
  | .guarded b h hd r => (f h).isNone && b.counts f good && hd.counts f good && r.counts f good
  | .each rows b r => good rows && b.counts f good && r.counts f good
  | .loop _ d a b r => (f d.out).isNone && (f d.back).isNone && a.counts f good && b.counts f good && r.counts f good

/-- 意味: 繰り返しがあること。 -/
def Prog.repeats : Prog α → Bool
  | .done => false
  | .stmt _ r => r.repeats
  | .raise _ r => r.repeats
  | .ifs _ _ _ yes no r => yes.repeats || (no.repeats || r.repeats)
  | .guarded b _ hd r => b.repeats || (hd.repeats || r.repeats)
  | .each .. | .loop .. => true

/-- 意味: 繰り返しを並べて書いたときの、文と条件の数。並べる前に数える。 -/
def Prog.size : Prog α → Nat
  | .done => 0
  | .stmt _ r => 1 + r.size
  | .raise _ r => 1 + r.size
  | .ifs _ _ _ yes no r => 1 + yes.size + no.size + r.size
  | .guarded b _ hd r => 1 + b.size + hd.size + r.size
  | .each rows b r => rows.length * (1 + b.size) + r.size
  | .loop k _ a b r => (k + 1) * (1 + a.size + b.size) + r.size

/-! ## Results in a row -/

theorem on_andThen {s : σ} {Q : σ → Out σ → Prop} {o : Out σ} : andThen (fun o => o = .on s) Q o ↔ Q s o := by
  constructor
  · rintro (⟨t, _, h⟩ | ⟨t, h, h2⟩)
    · cases h
    · cases h; exact h2
  · intro h; exact .inr ⟨s, rfl, h⟩

theorem fail_andThen {s : σ} {Q : σ → Out σ → Prop} {o : Out σ} : andThen (fun o => o = .fail s) Q o ↔ o = .fail s := by
  constructor
  · rintro (⟨t, rfl, h⟩ | ⟨t, h, _⟩)
    · exact h
    · cases h
  · rintro rfl; exact .inl ⟨s, rfl, rfl⟩

theorem andThen_pure {R : Out σ → Prop} {o : Out σ} : andThen R (fun t o => o = .on t) o ↔ R o := by
  constructor
  · rintro (⟨t, rfl, h⟩ | ⟨t, h, rfl⟩)
    · exact h
    · exact h
  · intro h
    cases o with
    | on t => exact .inr ⟨t, h, rfl⟩
    | fail t => exact .inl ⟨t, rfl, h⟩

theorem andThen_congr {R R' : Out σ → Prop} {Q Q' : σ → Out σ → Prop} {o : Out σ} (h1 : ∀ o, R o ↔ R' o) (h2 : ∀ t o, Q t o ↔ Q' t o) :
    andThen R Q o ↔ andThen R' Q' o :=
  or_congr (exists_congr fun _ => and_congr Iff.rfl (h1 _)) (exists_congr fun t => and_congr (h1 _) (h2 t o))

theorem andThen_assoc {R : Out σ → Prop} {Q P : σ → Out σ → Prop} {o : Out σ} :
    andThen (andThen R Q) P o ↔ andThen R (fun t => andThen (Q t) P) o := by
  constructor
  · rintro (⟨t, rfl, ⟨u, e, h⟩ | ⟨u, h1, h2⟩⟩ | ⟨t, ⟨u, e, _⟩ | ⟨u, h1, h2⟩, h3⟩)
    · exact .inl ⟨u, e, h⟩
    · exact .inr ⟨u, h1, .inl ⟨t, rfl, h2⟩⟩
    · cases e
    · exact .inr ⟨u, h1, .inr ⟨t, h2, h3⟩⟩
  · rintro (⟨t, rfl, h⟩ | ⟨u, h1, ⟨t, rfl, h2⟩ | ⟨t, h2, h3⟩⟩)
    · exact .inl ⟨t, rfl, .inl ⟨t, rfl, h⟩⟩
    · exact .inl ⟨t, rfl, .inr ⟨u, h1, h2⟩⟩
    · exact .inr ⟨t, .inr ⟨u, h1, h2⟩, h3⟩

theorem seq_append {R : Out σ → Prop} {Q Q' P : σ → Out σ → Prop} {o : Out σ} (h : ∀ t o, Q' t o ↔ andThen (Q t) P o) :
    andThen R Q' o ↔ andThen (andThen R Q) P o := (andThen_congr (fun _ => Iff.rfl) h).trans andThen_assoc.symm

/-- One script behind the other. -/
theorem ends_append {W : World α σ} : ∀ {p q : Flow α} {s : σ} {o : Out σ}, (p.append q).Ends W s o ↔ andThen (p.Ends W s) (fun t => q.Ends W t) o
  | .done, q, s, _ => (on_andThen (s := s) (Q := fun t => q.Ends W t)).symm
  | .stmt a r, q, s, o => by
    show andThen (W.step a s) (fun t => (r.append q).Ends W t) o ↔ andThen (andThen (W.step a s) fun t => r.Ends W t) (fun t => q.Ends W t) o
    exact seq_append fun _ _ => ends_append
  | .raise _ _, q, s, _ => (fail_andThen (s := s) (Q := fun t => q.Ends W t)).symm
  | .ifs c _ _ yes no r, q, s, o => by
    show andThen (choice W c (yes.Ends W) (no.Ends W) s) (fun t => (r.append q).Ends W t) o ↔
      andThen (andThen (choice W c (yes.Ends W) (no.Ends W) s) fun t => r.Ends W t) (fun t => q.Ends W t) o
    exact seq_append fun _ _ => ends_append
  | .guarded b _ hd r, q, s, o => by
    show andThen (caught (b.Ends W s) fun t => hd.Ends W t) (fun t => (r.append q).Ends W t) o ↔
      andThen (andThen (caught (b.Ends W s) fun t => hd.Ends W t) fun t => r.Ends W t) (fun t => q.Ends W t) o
    exact seq_append fun _ _ => ends_append

theorem stmt_ends {W : World α σ} {a : α} {s : σ} {o : Out σ} : (Flow.stmt a .done).Ends W s o ↔ W.step a s o := by
  show andThen (W.step a s) (fun t => (Flow.done : Flow α).Ends W t) o ↔ W.step a s o
  exact andThen_pure

theorem test_ends {W : World α σ} {d : Loop α} {L G : Flow α} {t : σ} {o : Out σ} : (d.test L G).Ends W t o ↔
    (∃ w, W.test d.c t none w ∧ o = .fail w) ∨ (∃ w, W.test d.c t (some d.want) w ∧ L.Ends W w o) ∨ (∃ w, W.test d.c t (some !d.want) w ∧ G.Ends W w o) := by
  obtain ⟨c, want, out, back⟩ := d
  cases want with
  | true =>
    have h : andThen (choice W c (L.Ends W) (G.Ends W) t) (fun t => (Flow.done : Flow α).Ends W t) o ↔ choice W c (L.Ends W) (G.Ends W) t o := andThen_pure
    exact h
  | false =>
    have h : andThen (choice W c (G.Ends W) (L.Ends W) t) (fun t => (Flow.done : Flow α).Ends W t) o ↔ choice W c (G.Ends W) (L.Ends W) t o := andThen_pure
    exact h.trans (or_congr Iff.rfl Or.comm)

/-- A script that never ends successfully has a failure. -/
theorem fail_of_fails {W : World α σ} (hW : W.Total) {p : Flow α} (h : p.fails = true) (t : σ) : ∃ u, p.Ends W t (.fail u) := by
  obtain ⟨o, ho⟩ := ends_some hW p t
  cases o with
  | on u => exact absurd ho (fails_never_on W p h t u)
  | fail u => exact ⟨u, ho⟩

/-! ## The same results, unless the written script can fail -/

/-- `R` are the results of the written script, `R'` those of the script itself, `V` says that a loop goes on for longer than was counted. If `R` has no failure, or if
`strict` is set, then `V` is false and the results are the same. -/
def Same (strict : Bool) (R R' : Out σ → Prop) (V : Prop) : Prop := (strict = true ∨ ∀ t, ¬ R (.fail t)) → ¬ V ∧ ∀ o, R o ↔ R' o

theorem same_refl {x : Bool} {R : Out σ → Prop} : Same x R R False := fun _ => ⟨fun h => h, fun _ => Iff.rfl⟩

theorem same_of {x : Bool} {R R1 R' R1' : Out σ → Prop} {V V1 : Prop} (h : Same x R1 R1' V1) (e : ∀ o, R o ↔ R1 o) (e' : ∀ o, R1' o ↔ R' o) (v : V → V1) :
    Same x R R' V := fun hx =>
  have k := h (hx.imp (fun h => h) fun n t ht => n t ((e _).2 ht))
  ⟨fun hv => k.1 (v hv), fun o => (e o).trans ((k.2 o).trans (e' o))⟩

theorem same_seq {x : Bool} {R R' : Out σ → Prop} {V : Prop} {Q Q' : σ → Out σ → Prop} {V' : σ → Prop} (h1 : Same x R R' V)
    (h2 : ∀ t, Same x (Q t) (Q' t) (V' t)) : Same x (andThen R Q) (andThen R' Q') (V ∨ ∃ t, R' (.on t) ∧ V' t) := by
  intro h
  have a1 : x = true ∨ ∀ t, ¬ R (.fail t) := h.imp (fun h => h) fun n t ht => n t (.inl ⟨t, rfl, ht⟩)
  have a2 : ∀ t, R (.on t) → (x = true ∨ ∀ u, ¬ Q t (.fail u)) := fun t ht => h.imp (fun h => h) fun n u hu => n u (.inr ⟨t, ht, hu⟩)
  obtain ⟨v, e⟩ := h1 a1
  refine ⟨?_, fun o => ⟨?_, ?_⟩⟩
  · rintro (hv | ⟨t, ht, hv⟩)
    · exact v hv
    · exact (h2 t (a2 t ((e _).2 ht))).1 hv
  · rintro (⟨t, rfl, ht⟩ | ⟨t, ht, hq⟩)
    · exact .inl ⟨t, rfl, (e _).1 ht⟩
    · exact .inr ⟨t, (e _).1 ht, ((h2 t (a2 t ht)).2 o).1 hq⟩
  · rintro (⟨t, rfl, ht⟩ | ⟨t, ht, hq⟩)
    · exact .inl ⟨t, rfl, (e _).2 ht⟩
    · exact .inr ⟨t, (e _).2 ht, ((h2 t (a2 t ((e _).2 ht))).2 o).2 hq⟩

theorem same_choice {x : Bool} {W : World α σ} {c : α} {s : σ} {Y Y' N N' : σ → Out σ → Prop} {V V' : σ → Prop} (hY : ∀ t, Same x (Y t) (Y' t) (V t)) (hN : ∀ t, Same x (N t) (N' t) (V' t)) :
    Same x (choice W c Y N s) (choice W c Y' N' s) ((∃ t, W.test c s (some true) t ∧ V t) ∨ (∃ t, W.test c s (some false) t ∧ V' t)) := by
  intro h
  have a : ∀ {u}, W.test c s (some true) u → (x = true ∨ ∀ t, ¬ Y u (.fail t)) := fun ht => h.imp (fun h => h) fun n t hy => n t (.inr (.inl ⟨_, ht, hy⟩))
  have b : ∀ {u}, W.test c s (some false) u → (x = true ∨ ∀ t, ¬ N u (.fail t)) := fun ht => h.imp (fun h => h) fun n t hy => n t (.inr (.inr ⟨_, ht, hy⟩))
  refine ⟨?_, fun o => ⟨?_, ?_⟩⟩
  · rintro (⟨_, ht, hv⟩ | ⟨_, ht, hv⟩)
    · exact (hY _ (a ht)).1 hv
    · exact (hN _ (b ht)).1 hv
  · rintro (h0 | ⟨_, ht, hy⟩ | ⟨_, ht, hn⟩)
    · exact .inl h0
    · exact .inr (.inl ⟨_, ht, ((hY _ (a ht)).2 o).1 hy⟩)
    · exact .inr (.inr ⟨_, ht, ((hN _ (b ht)).2 o).1 hn⟩)
  · rintro (h0 | ⟨_, ht, hy⟩ | ⟨_, ht, hn⟩)
    · exact .inl h0
    · exact .inr (.inl ⟨_, ht, ((hY _ (a ht)).2 o).2 hy⟩)
    · exact .inr (.inr ⟨_, ht, ((hN _ (b ht)).2 o).2 hn⟩)

/-- A block whose parts have no counted loop. -/
theorem same_caught_exact {x : Bool} {B B' : Out σ → Prop} {H H' : σ → Out σ → Prop} {V : Prop} {V' : σ → Prop} (hB : Same true B B' V)
    (hH : ∀ t, Same true (H t) (H' t) (V' t)) : Same x (caught B H) (caught B' H') (V ∨ ∃ t, B' (.fail t) ∧ V' t) := by
  intro _
  obtain ⟨v, e⟩ := hB (.inl rfl)
  refine ⟨?_, fun o => or_congr (exists_congr fun _ => and_congr (e _) Iff.rfl) (exists_congr fun t => and_congr (e _) ((hH t (.inl rfl)).2 o))⟩
  rintro (h | ⟨t, _, h⟩)
  · exact v h
  · exact (hH t (.inl rfl)).1 h

/-- A block whose handler always fails: if the block cannot fail, the handler is never run. -/
theorem same_caught_fails {B B' : Out σ → Prop} {H H' : σ → Out σ → Prop} {V : Prop} {V' : σ → Prop} (hB : Same false B B' V)
    (hf : ∀ t, ∃ u, H t (.fail u)) : Same false (caught B H) (caught B' H') (V ∨ ∃ t, B' (.fail t) ∧ V' t) := by
  intro h
  have n : ∀ t, ¬ caught B H (.fail t) := h.resolve_left (by decide)
  have nb : ∀ t, ¬ B (.fail t) := fun t ht => let ⟨u, hu⟩ := hf t; n u (.inr ⟨t, ht, hu⟩)
  obtain ⟨v, e⟩ := hB (.inr nb)
  have nb' : ∀ t, ¬ B' (.fail t) := fun t ht => nb t ((e _).2 ht)
  refine ⟨?_, fun o => ⟨?_, ?_⟩⟩
  · rintro (h | ⟨t, ht, _⟩)
    · exact v h
    · exact nb' t ht
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, _⟩)
    · exact .inl ⟨t, (e _).1 ht, rfl⟩
    · exact absurd ht (nb t)
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, _⟩)
    · exact .inl ⟨t, (e _).2 ht, rfl⟩
    · exact absurd ht (nb' t)

theorem same_each {x : Bool} {W : World α σ} {b : Flow α} {B' : σ → Out σ → Prop} {V : σ → Prop} (hB : ∀ t, Same x (b.Ends W t) (B' t) (V t)) :
    ∀ (rows : List α) (s : σ), Same x ((copies b rows).Ends W s) (eachEnds W B' rows s) (eachOver W B' V rows s)
  | [], _ => fun _ => ⟨fun h => h, fun _ => Iff.rfl⟩
  | a :: as, s => by
    have h := same_seq (same_refl (x := x) (R := W.step a s)) fun t => same_seq (hB t) fun u => same_each hB as u
    refine same_of h (fun o => ?_) (fun _ => Iff.rfl) (fun v => .inr v)
    have e : (copies b (a :: as)).Ends W s o ↔ andThen (W.step a s) (fun t => (b.append (copies b as)).Ends W t) o := Iff.rfl
    exact e.trans (andThen_congr (fun _ => Iff.rfl) fun _ _ => ends_append)

/-- `k + 1` rounds of a loop that cannot fail are the loop. -/
theorem same_turns {W : World α σ} {d : Loop α} {a b : Flow α} {A' B' : σ → Out σ → Prop} {VA VB : σ → Prop}
    (hA : ∀ t, Same false (a.Ends W t) (A' t) (VA t)) (hB : ∀ t, Same false (b.Ends W t) (B' t) (VB t)) :
    ∀ (k : Nat) (s : σ), Same false ((d.turns a b k).Ends W s) (d.Ends W A' B' s) (d.Over W A' B' VA VB k s)
  | 0, s => by
    intro h
    have n : ∀ t, ¬ (a.append (d.test (.stmt d.out .done) (.raise d.back .done))).Ends W s (.fail t) := h.resolve_left (by decide)
    have fa : ∀ t, ¬ a.Ends W s (.fail t) := fun t ht => n t (ends_append.2 (.inl ⟨t, rfl, ht⟩))
    obtain ⟨va, ea⟩ := hA s (.inr fa)
    have tn : ∀ u w, A' s (.on u) → ¬ W.test d.c u none w := fun u w hu ht => n w (ends_append.2 (.inr ⟨u, (ea _).2 hu, test_ends.2 (.inl ⟨w, ht, rfl⟩)⟩))
    have tg : ∀ u w, A' s (.on u) → ¬ W.test d.c u (some !d.want) w := fun u w hu ht =>
      n w (ends_append.2 (.inr ⟨u, (ea _).2 hu, test_ends.2 (.inr (.inr ⟨w, ht, rfl⟩))⟩))
    have nr : ∀ v, ¬ d.Round W A' B' s v := fun _ ⟨u, _, hu, ht, _⟩ => tg u _ hu ht
    refine ⟨?_, fun o => ⟨fun ho => ?_, ?_⟩⟩
    · rintro (⟨t, v, hr, _⟩ | ⟨m, t, hg, hv⟩)
      · exact nr v hr
      · cases m with
        | zero =>
          have hg : t = s := hg
          subst hg
          rcases hv with hv | ⟨u, _, hu, ht, _⟩
          · exact va hv
          · exact tg u _ hu ht
        | succ m => obtain ⟨v, hr, _⟩ := hg; exact nr v hr
    · have ho : (a.append (d.test (.stmt d.out .done) (.raise d.back .done))).Ends W s o := ho
      rcases ends_append.1 ho with ⟨t, _, ht⟩ | ⟨u, hu, ht⟩
      · exact absurd ht (fa t)
      · have hu' := (ea _).1 hu
        rcases test_ends.1 ht with ⟨_, ht, _⟩ | ⟨w, ht, hs⟩ | ⟨_, ht, _⟩
        · exact absurd ht (tn u _ hu')
        · exact ⟨0, s, rfl, .inr ⟨u, hu', .inr (.inl ⟨w, ht, stmt_ends.1 hs⟩)⟩⟩
        · exact absurd ht (tg u _ hu')
    · rintro ⟨m, t, hg, hs⟩
      show (a.append (d.test (.stmt d.out .done) (.raise d.back .done))).Ends W s o
      cases m with
      | zero =>
        have hg : t = s := hg
        subst hg
        rcases hs with ⟨v, _, hv⟩ | ⟨u, hu, ⟨_, ht, _⟩ | ⟨w, ht, hs⟩ | ⟨_, ht, _⟩⟩
        · exact absurd ((ea _).2 hv) (fa v)
        · exact absurd ht (tn u _ hu)
        · exact ends_append.2 (.inr ⟨u, (ea _).2 hu, test_ends.2 (.inr (.inl ⟨w, ht, stmt_ends.2 hs⟩))⟩)
        · exact absurd ht (tg u _ hu)
      | succ m => obtain ⟨v, hr, _⟩ := hg; exact absurd hr (nr v)
  | k + 1, s => by
    intro h
    have n : ∀ t, ¬ (a.append (d.test (.raise d.out .done) (b.append (d.turns a b k)))).Ends W s (.fail t) := h.resolve_left (by decide)
    have fa : ∀ t, ¬ a.Ends W s (.fail t) := fun t ht => n t (ends_append.2 (.inl ⟨t, rfl, ht⟩))
    obtain ⟨va, ea⟩ := hA s (.inr fa)
    have tn : ∀ u w, A' s (.on u) → ¬ W.test d.c u none w := fun u w hu ht => n w (ends_append.2 (.inr ⟨u, (ea _).2 hu, test_ends.2 (.inl ⟨w, ht, rfl⟩)⟩))
    have tl : ∀ u w, A' s (.on u) → ¬ W.test d.c u (some d.want) w := fun u w hu ht =>
      n w (ends_append.2 (.inr ⟨u, (ea _).2 hu, test_ends.2 (.inr (.inl ⟨w, ht, rfl⟩))⟩))
    have fb : ∀ u w, A' s (.on u) → W.test d.c u (some !d.want) w → ∀ t, ¬ b.Ends W w (.fail t) := fun u w hu ht t hb =>
      n t (ends_append.2 (.inr ⟨u, (ea _).2 hu, test_ends.2 (.inr (.inr ⟨w, ht, ends_append.2 (.inl ⟨t, rfl, hb⟩)⟩))⟩))
    -- the rounds behind the first one
    have later : ∀ v, d.Round W A' B' s v → ¬ d.Over W A' B' VA VB k v ∧ ∀ o, (d.turns a b k).Ends W v o ↔ d.Ends W A' B' v o := fun v ⟨u, w, hu, ht, hv⟩ =>
      same_turns hA hB k v (.inr fun t hk =>
        n t (ends_append.2 (.inr ⟨u, (ea _).2 hu, test_ends.2 (.inr (.inr ⟨w, ht, ends_append.2 (.inr ⟨v, ((hB w (.inr (fb u w hu ht))).2 _).2 hv, hk⟩)⟩))⟩)))
    refine ⟨?_, fun o => ⟨fun ho => ?_, ?_⟩⟩
    · rintro (⟨t, v, hr, hg⟩ | ⟨m, t, hg, hv⟩)
      · exact (later v hr).1 (.inl ⟨t, hg⟩)
      · cases m with
        | zero =>
          have hg : t = s := hg
          subst hg
          rcases hv with hv | ⟨u, w, hu, ht, hv⟩
          · exact va hv
          · exact (hB w (.inr (fb u w hu ht))).1 hv
        | succ m => obtain ⟨v, hr, hg⟩ := hg; exact (later v hr).1 (.inr ⟨m, t, hg, hv⟩)
    · have ho : (a.append (d.test (.raise d.out .done) (b.append (d.turns a b k)))).Ends W s o := ho
      rcases ends_append.1 ho with ⟨t, _, ht⟩ | ⟨u, hu, ht⟩
      · exact absurd ht (fa t)
      · have hu' := (ea _).1 hu
        rcases test_ends.1 ht with ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨w, ht, hs⟩
        · exact absurd ht (tn u _ hu')
        · exact absurd ht (tl u _ hu')
        · rcases ends_append.1 hs with ⟨t, _, hb⟩ | ⟨v, hv, hk⟩
          · exact absurd hb (fb u w hu' ht t)
          · have hr : d.Round W A' B' s v := ⟨u, w, hu', ht, ((hB w (.inr (fb u w hu' ht))).2 _).1 hv⟩
            obtain ⟨m, t, hg, hs⟩ := ((later v hr).2 o).1 hk
            exact ⟨m + 1, t, ⟨v, hr, hg⟩, hs⟩
    · rintro ⟨m, t, hg, hs⟩
      show (a.append (d.test (.raise d.out .done) (b.append (d.turns a b k)))).Ends W s o
      cases m with
      | zero =>
        have hg : t = s := hg
        subst hg
        rcases hs with ⟨v, _, hv⟩ | ⟨u, hu, ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨w, ht, v, _, hv⟩⟩
        · exact absurd ((ea _).2 hv) (fa v)
        · exact absurd ht (tn u _ hu)
        · exact absurd ht (tl u _ hu)
        · exact absurd (((hB w (.inr (fb u w hu ht))).2 _).2 hv) (fb u w hu ht v)
      | succ m =>
        obtain ⟨v, hr, hg⟩ := hg
        have hk := ((later v hr).2 o).2 ⟨m, t, hg, hs⟩
        obtain ⟨u, w, hu, ht, hv⟩ := hr
        exact ends_append.2 (.inr ⟨u, (ea _).2 hu, test_ends.2 (.inr (.inr ⟨w, ht, ends_append.2 (.inr ⟨v, ((hB w (.inr (fb u w hu ht))).2 _).2 hv, hk⟩)⟩))⟩)

theorem unroll_same {W : World α σ} (hW : W.Total) : ∀ (p : Prog α), p.closed = true → ∀ (x : Bool), (x = true → p.loose = false) → ∀ s,
    Same x (p.unroll.Ends W s) (p.Ends W s) (p.Over W s)
  | .done, _, _, _, _ => fun _ => ⟨fun h => h, fun _ => Iff.rfl⟩
  | .raise _ _, _, _, _, _ => fun _ => ⟨fun h => h, fun _ => Iff.rfl⟩
  | .stmt a r, hc, x, hx, s => by
    have h := same_seq (same_refl (x := x) (R := W.step a s)) fun t => unroll_same hW r hc x hx t
    exact same_of h (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun v => v)
  | .ifs c _ _ yes no r, hc, x, hx, s => by
    simp only [Prog.closed, Bool.and_eq_true] at hc
    simp only [Prog.loose, Bool.or_eq_false_iff] at hx
    have h := same_seq (same_choice (W := W) (c := c) (s := s) (unroll_same hW yes hc.1 x (fun e => (hx e).1)) (unroll_same hW no hc.2.1 x (fun e => (hx e).2.1)))
      fun t => unroll_same hW r hc.2.2 x (fun e => (hx e).2.2) t
    exact same_of h (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun v => v)
  | .guarded b _ hd r, hc, x, hx, s => by
    simp only [Prog.closed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
    simp only [Prog.loose, Bool.or_eq_false_iff] at hx
    obtain ⟨hf, hb, hh, hr⟩ := hc
    have key : Same x (caught (b.unroll.Ends W s) fun t => hd.unroll.Ends W t) (caught (b.Ends W s) fun t => hd.Ends W t)
        (b.Over W s ∨ ∃ t, b.Ends W s (.fail t) ∧ hd.Over W t) := by
      have exact_ (h1 : b.loose = false) (h2 : hd.loose = false) : Same x (caught (b.unroll.Ends W s) fun t => hd.unroll.Ends W t)
          (caught (b.Ends W s) fun t => hd.Ends W t) (b.Over W s ∨ ∃ t, b.Ends W s (.fail t) ∧ hd.Over W t) :=
        same_caught_exact (unroll_same hW b hb true (fun _ => h1) s) fun t => unroll_same hW hd hh true (fun _ => h2) t
      rcases hf with hf | hf
      · cases x with
        | true => exact exact_ (hx rfl).1 (hx rfl).2.1
        | false => exact same_caught_fails (unroll_same hW b hb false (fun e => by cases e) s) (fail_of_fails hW hf)
      · exact exact_ hf.1 hf.2
    have h := same_seq key fun t => unroll_same hW r hr x (fun e => (hx e).2.2) t
    exact same_of h (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun v => v)
  | .each rows b r, hc, x, hx, s => by
    simp only [Prog.closed, Bool.and_eq_true] at hc
    simp only [Prog.loose, Bool.or_eq_false_iff] at hx
    have h := same_seq (same_each (fun t => unroll_same hW b hc.1 x (fun e => (hx e).1) t) rows s) fun t => unroll_same hW r hc.2 x (fun e => (hx e).2) t
    exact same_of h (fun _ => ends_append (p := copies b.unroll rows) (q := r.unroll)) (fun _ => Iff.rfl) (fun v => v)
  | .loop k d a b r, hc, x, hx, s => by
    simp only [Prog.closed, Bool.and_eq_true] at hc
    cases x with
    | true => exact absurd (hx rfl) (by simp [Prog.loose])
    | false =>
      have no {p : Prog α} : false = true → p.loose = false := fun e => by cases e
      have h := same_seq (same_turns (d := d) (fun t => unroll_same hW a hc.1 false no t) (fun t => unroll_same hW b hc.2.1 false no t) k s)
        fun t => unroll_same hW r hc.2.2 false no t
      exact same_of h (fun _ => ends_append (p := d.turns a.unroll b.unroll k) (q := r.unroll)) (fun _ => Iff.rfl) (fun v => v)

/-- 題名: どの文と条件にもどの状態でも結果があり、見込みの回数だけ並べて書いたスクリプトが失敗しえないなら、どの繰り返しも見込みの回数を超えて続かず、書いたスクリプトの結果は、元のスクリプトの結果と同じである

変数:
* `W` — 文と条件がすること
* `p` — 繰り返しのあるスクリプト
* `s` — 始まりの状態 -/
theorem unroll_ok {W : World α σ} (hW : W.Total) {p : Prog α} (hc : p.closed = true) {s : σ} (hn : ∀ t, ¬ p.unroll.Ends W s (.fail t)) :
    ¬ p.Over W s ∧ ∀ o, p.unroll.Ends W s o ↔ p.Ends W s o :=
  unroll_same hW p hc false (fun e => by cases e) s (.inr hn)

/-- 題名: どの文と条件にもどの状態でも結果があり、繰り返しが定数の配列についての FOR だけなら、並べて書いたスクリプトの結果は、失敗も含めて、元のスクリプトの結果と同じである

変数:
* `W` — 文と条件がすること
* `p` — 繰り返しのあるスクリプト
* `s` — 始まりの状態
* `o` — 結果 -/
theorem unroll_exact {W : World α σ} (hW : W.Total) {p : Prog α} (hc : p.closed = true) (hl : p.loose = false) (s : σ) (o : Out σ) :
    p.unroll.Ends W s o ↔ p.Ends W s o :=
  (unroll_same hW p hc true (fun _ => hl) s (.inl rfl)).2 o

/-! ## Statements without an outcome in some state -/

/-- 意味: `W` で許される結果は、`W'` でも許されること。 -/
structure World.Within (W W' : World α σ) : Prop where
  step : ∀ {a s o}, W.step a s o → W'.step a s o
  test : ∀ {c s b t}, W.test c s b t → W'.test c s b t

theorem World.within_filled (W : World α σ) : W.Within W.filled := ⟨.inl, .inl⟩

section
variable {W W' : World α σ} (hw : W.Within W')
include hw

theorem within_goes {d : Loop α} {A A' B B' : σ → Out σ → Prop} (hA : ∀ s o, A s o → A' s o) (hB : ∀ s o, B s o → B' s o) :
    ∀ {n : Nat} {s t : σ}, d.Goes W A B n s t → d.Goes W' A' B' n s t
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨v, ⟨u, w, h1, h2, h3⟩, h⟩ => ⟨v, ⟨u, w, hA _ _ h1, hw.test h2, hB _ _ h3⟩, within_goes hA hB h⟩

theorem within_loop {d : Loop α} {A A' B B' : σ → Out σ → Prop} (hA : ∀ s o, A s o → A' s o) (hB : ∀ s o, B s o → B' s o) {s : σ} {o : Out σ}
    (h : d.Ends W A B s o) : d.Ends W' A' B' s o := by
  obtain ⟨n, t, h1, h2⟩ := h
  refine ⟨n, t, within_goes hw hA hB h1, ?_⟩
  rcases h2 with ⟨u, e, h⟩ | ⟨u, h, ⟨w, h2, e⟩ | ⟨w, h2, h3⟩ | ⟨w, h2, v, e, h3⟩⟩
  · exact .inl ⟨u, e, hA _ _ h⟩
  · exact .inr ⟨u, hA _ _ h, .inl ⟨w, hw.test h2, e⟩⟩
  · exact .inr ⟨u, hA _ _ h, .inr (.inl ⟨w, hw.test h2, hw.step h3⟩)⟩
  · exact .inr ⟨u, hA _ _ h, .inr (.inr ⟨w, hw.test h2, v, e, hB _ _ h3⟩)⟩

omit hw in
theorem within_then {R R' : Out σ → Prop} {Q Q' : σ → Out σ → Prop} (h1 : ∀ o, R o → R' o) (h2 : ∀ t o, Q t o → Q' t o) {o : Out σ} :
    andThen R Q o → andThen R' Q' o
  | .inl ⟨t, e, h⟩ => .inl ⟨t, e, h1 _ h⟩
  | .inr ⟨t, h, h3⟩ => .inr ⟨t, h1 _ h, h2 _ _ h3⟩

theorem within_choice {c : α} {Y Y' N N' : σ → Out σ → Prop} (h1 : ∀ t o, Y t o → Y' t o) (h2 : ∀ t o, N t o → N' t o) {s : σ} {o : Out σ} :
    choice W c Y N s o → choice W' c Y' N' s o
  | .inl ⟨t, h, e⟩ => .inl ⟨t, hw.test h, e⟩
  | .inr (.inl ⟨t, h, h3⟩) => .inr (.inl ⟨t, hw.test h, h1 _ _ h3⟩)
  | .inr (.inr ⟨t, h, h3⟩) => .inr (.inr ⟨t, hw.test h, h2 _ _ h3⟩)

omit hw in
theorem within_caught {B B' : Out σ → Prop} {H H' : σ → Out σ → Prop} (h1 : ∀ o, B o → B' o) (h2 : ∀ t o, H t o → H' t o) {o : Out σ} :
    caught B H o → caught B' H' o
  | .inl ⟨t, h, e⟩ => .inl ⟨t, h1 _ h, e⟩
  | .inr ⟨t, h, h3⟩ => .inr ⟨t, h1 _ h, h2 _ _ h3⟩

theorem within_each {B B' : σ → Out σ → Prop} (h : ∀ t o, B t o → B' t o) : ∀ {rows : List α} {s : σ} {o : Out σ}, eachEnds W B rows s o → eachEnds W' B' rows s o
  | [], _, _, h1 => h1
  | _ :: _, _, _, h1 => within_then (fun _ => hw.step) (fun _ _ => within_then (h _) fun _ _ => within_each h) h1

/-- What a script can do, it can do where more is permitted. -/
theorem within_ends : ∀ (p : Prog α) (s : σ) (o : Out σ), p.Ends W s o → p.Ends W' s o
  | .done, _, _, h => h
  | .stmt _ r, _, _, h => within_then (fun _ => hw.step) (within_ends r) h
  | .raise _ _, _, _, h => h
  | .ifs _ _ _ yes no r, _, _, h => within_then (fun _ => within_choice hw (within_ends yes) (within_ends no)) (within_ends r) h
  | .guarded b _ hd r, s, _, h => within_then (fun _ => within_caught (within_ends b s) (within_ends hd)) (within_ends r) h
  | .each _ b r, _, _, h => within_then (fun _ => within_each hw (within_ends b)) (within_ends r) h
  | .loop _ _ a b r, _, _, h => within_then (fun _ => within_loop hw (within_ends a) (within_ends b)) (within_ends r) h

theorem within_each_over {B B' : σ → Out σ → Prop} {V V' : σ → Prop} (h : ∀ t o, B t o → B' t o) (hv : ∀ t, V t → V' t) :
    ∀ {rows : List α} {s : σ}, eachOver W B V rows s → eachOver W' B' V' rows s
  | [], _, h1 => h1
  | _ :: _, _, ⟨t, h1, h2⟩ => ⟨t, hw.step h1, h2.imp (hv t) fun ⟨u, h3, h4⟩ => ⟨u, h _ _ h3, within_each_over h hv h4⟩⟩

theorem within_over : ∀ (p : Prog α) (s : σ), p.Over W s → p.Over W' s
  | .done, _, h => h
  | .stmt _ r, _, h => h.imp id fun ⟨t, h1, h2⟩ => ⟨t, hw.step h1, within_over r t h2⟩
  | .raise _ _, _, h => h
  | .ifs _ _ _ yes no r, _, h => h.imp (Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, hw.test h1, within_over yes t h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, hw.test h1, within_over no t h2⟩)
      fun ⟨t, h1, h2⟩ => ⟨t, within_choice hw (within_ends hw yes) (within_ends hw no) h1, within_over r t h2⟩
  | .guarded b _ hd r, s, h => h.imp (Or.imp (within_over b s) fun ⟨t, h1, h2⟩ => ⟨t, within_ends hw b s _ h1, within_over hd t h2⟩)
      fun ⟨t, h1, h2⟩ => ⟨t, within_caught (within_ends hw b s) (within_ends hw hd) h1, within_over r t h2⟩
  | .each _ b r, _, h => h.imp (within_each_over hw (within_ends hw b) (within_over b)) fun ⟨t, h1, h2⟩ => ⟨t, within_each hw (within_ends hw b) h1, within_over r t h2⟩
  | .loop _ _ a b r, _, h => h.imp
      (Or.imp (fun ⟨t, h1⟩ => ⟨t, within_goes hw (within_ends hw a) (within_ends hw b) h1⟩) fun ⟨n, t, h1, h2⟩ =>
        ⟨n, t, within_goes hw (within_ends hw a) (within_ends hw b) h1, h2.imp (within_over a t) fun ⟨u, w, h3, h4, h5⟩ => ⟨u, w, within_ends hw a t _ h3, hw.test h4, within_over b w h5⟩⟩)
      fun ⟨t, h1, h2⟩ => ⟨t, within_loop hw (within_ends hw a) (within_ends hw b) h1, within_over r t h2⟩

end

/-- **The list of statements and the script with loops.** Whoever proves that the list cannot fail, and that every statement it reaches has a result, has proved that the
script ends, that it does not fail, and that its results are those of the list. No statement and no condition has to have a result in every state.

題名: 繰り返しのあるスクリプトから作った文の並びが、失敗しえず、結果の無い文にも行き着かないなら、元のスクリプトは、見込みの回数を超えて続かず、失敗せず、
文の並びも終わる状態で終わる。どの文と条件にもどの状態でも結果があるなら、文の並びも、元のスクリプトの終わる状態でだけ終わる

変数:
* `W` — 文と条件がすること
* `p` — 繰り返しのあるスクリプト
* `ops` — 作った文の並び
* `n` — 次に使えるフラグの番号
* `s` — 始まりの状態
* `f` — 始まりのフラグの値 -/
theorem loops_ok {W : World α σ} {p : Prog α} {ops : List (Op α)} {n : Nat} (hc : p.closed = true) (h : p.unroll.flat none 0 = .ok (ops, n)) (s : σ) (f : Flags)
    (hn : ¬ Op.Run W.filled ops (s, f) none) :
    ¬ p.Over W s ∧ (∀ t, ¬ p.Ends W s (.fail t)) ∧ (∀ t, p.Ends W s (.on t) → ∃ f', Op.Run W ops (s, f) (some (t, f'))) ∧
      (W.Total → ∀ t f', Op.Run W ops (s, f) (some (t, f')) → p.Ends W s (.on t)) := by
  have hw := W.within_filled
  have hW := W.filled_total
  obtain ⟨h1, h2⟩ := flat_ok hW h s f
  have hf : ∀ t, ¬ p.unroll.Ends W.filled s (.fail t) := fun t ht => hn (h2.2 ⟨t, ht⟩)
  obtain ⟨hv, e⟩ := unroll_ok hW hc hf
  refine ⟨fun h => hv (within_over hw p s h), fun t ht => hf t ((e _).2 (within_ends hw p s _ ht)), fun t ht => ?_, fun hT t f' ht => ?_⟩
  · obtain ⟨f', h3⟩ := (h1 t).2 ((e _).2 (within_ends hw p s _ ht))
    exact ⟨f', run_unfilled h3⟩
  · rw [hT.filled] at h1 e
    exact (e _).1 ((h1 t).1 ⟨f', ht⟩)

end Flowtract.GoogleSql.Tree.Control
