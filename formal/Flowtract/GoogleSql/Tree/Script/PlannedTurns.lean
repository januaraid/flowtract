import Flowtract.GoogleSql.Tree.Script.Planned

/-!
# Flowtract.GoogleSql.Tree.Script.PlannedTurns — the same where others write tables of the script

`Script.free_among`: every run of `Script.Free` is one of `Script.Among`, the run by turns for which `Script.among_worn` says that the statements on copies permit it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-- 意味: 文の並び `bs` の後に分かっていること。 -/
def Known.through (ws : List String) (k : Known) (bs : List Block) : Known := bs.foldl (fun k b => k.after ws b.read) k

/-- 意味: SQL の文のそれぞれと、最後に残る計算に、書き加えるものが、足りていて、余計でないこと。 -/
def EnoughTurns (A : Wear) (E : String → Option Bool) (tail : List Block) : Known → List Turn → Prop
  | k, [] => Enough A E k tail
  | k, t :: ts => (∀ l ∈ t.before, k.table l.table.name = some l.table ∧ A.goes l.table = some l.fading ∧ l.table.Sound) ∧ Enough A E k t.parts ∧
      EnoughAt A E (k.through A.shared t.parts) t.main ∧ EnoughTurns A E tail ((k.through A.shared t.parts).after A.shared t.main.read) ts

/-- 意味: SQL の文 1 つを、読んだとおりの文の並びとしたもの。同じ SQL の文の計算は、どれも、`t.moment` の内容を見つける。 -/
def Turn.timed (t : Turn) : List Timed := t.parts.map (·.timed []) ++ [t.main.timed (t.moment :: (t.parts ++ [t.main]).map (·.node))]

/-- 意味: 文の並び `ts` と、最後に残る計算 `tail` を、読んだとおりの文の並びとしたもの。 -/
def Turn.allTimed (ts : List Turn) (tail : List Block) : List Timed := ts.flatMap Turn.timed ++ tail.map (·.timed [])

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear} {k : Known} {C : Shapes} {st st' : State}

theorem Known.beside {b : Block} (h : b.read.isBeside = true) : k.after A.shared b.read = k := by
  have hw := (Command.beside_writes h).1
  have hd : b.read.dropped = [] := by
    cases hr : b.read with
    | gated f c =>
      rw [hr] at h
      generalize c = c at h
      induction c with
      | gated f c ih => exact ih h
      | drop => cases h
      | _ => rfl
    | drop => rw [hr] at h; cases h
    | _ => rfl
  have key := fun n => k.left (A := A) (b := b) (n := n) (by rw [hw]; exact nofun) (by rw [hd]; exact nofun)
  cases k
  simp only [Known.after, Known.mk.injEq] at key ⊢
  exact ⟨funext fun n => (key n).1, funext fun n => (key n).2.1, funext fun n => (key n).2.2⟩

/-- The parts of a statement change nothing: they run to their end, or one of them fails. -/
theorem parts_free (hD : Aging.Free D) (hA : A.Fair S) {ys : List Timed} : ∀ {ps : List Block} {C : Shapes} {st : State} {res}, Knows A E k C st → Enough A E k ps →
    (∀ b ∈ ps, b.On W ∧ b.read.only (noCopy A.shared) = true ∧ b.read.isBeside = true) → Script.Free D W E S A st C (ps.map (·.timed []) ++ ys) res →
    (Script.Worn D E S st ps (st, none) ∧ Script.Free D W E S A st C ys res) ∨ ∃ e, Script.Worn D E S st ps (st, some e) ∧ res = (st, some e)
  | [], _, _, _, _, _, _, h => .inl ⟨.done, h⟩
  | b :: ps, C, st, res, h, ⟨hb, he⟩, hp, h1 => by
    obtain ⟨hW, ho, hs⟩ := hp b (.head _)
    have hn : A.shares b.read = false := by
      unfold Wear.shares
      cases hu : b.read.target? with
      | none => rfl
      | some u => have := (Command.target_writes hu).1.symm.trans (Command.beside_writes hs).1; cases this
    cases h1 with
    | next d1 h2 d2 h3 h4 =>
      obtain ⟨s, a1, a2, -, a4⟩ := h.step hD hA hb hW ho d1 h2
      obtain ⟨e1, e2⟩ := a4 hs
      simp only [hn, Bool.false_eq_true, ite_false] at a2
      subst a2; subst e2
      unfold Wear.Gap at h3
      rw [ite_eq_left (by exact hs)] at h3
      cases h3.trans e1
      cases e1
      rw [Known.beside hs] at he
      have go : ∀ {r}, Script.Worn D E S st ps r → Script.Worn D E S st (b :: ps) r := fun h => .next a1 (hb.beside hs ▸ .nil) h
      rcases parts_free hD hA h he (fun b h => hp b (.tail _ h)) h4 with ⟨x, y⟩ | ⟨e, x, y⟩
      · exact .inl ⟨go x, y⟩
      · exact .inr ⟨e, go x, y⟩
    | stop d1 h2 => exact .inr ⟨_, .stop (h.step hD hA hb hW ho d1 h2), rfl⟩

theorem Known.parts : ∀ {ps : List Block}, (∀ b ∈ ps, b.read.isBeside = true) → k.through A.shared ps = k
  | [], _ => rfl
  | b :: ps, h => by
    show Known.through A.shared (k.after A.shared b.read) ps = k
    rw [Known.beside (h b (.head _))]; exact Known.parts fun b hb => h b (.tail _ hb)

theorem SameState.trans' {st st1 st2 : State} (h : SameState st st1) (h1 : SameState st1 st2) : SameState st st2 := fun n => (h1 n).trans (h n)

/-- **Wherever rows go, and whatever the others write, the plan has a place for it.**

題名: 行がどこで消えてもよく、ほかの者がテーブルを変えてよい実行のどれも、書き加えたところでだけ行が消える実行である。書き加えたものが足りていれば（`EnoughTurns`）

変数:
* `A` — どのテーブルの行が消えうるか。`A.shared` は、ほかの者も書くテーブル
* `ts`、`tail` — 読んだ SQL の文のそれぞれと、最後に残る計算に、書き加えたものを付けたもの
* `k`、`C`、`st` — 最初の文の前に分かっていることと、テーブルの列と、状態
* `hm` — ほかの者も書くテーブルの行を変える文は、そのどの計算も、同じ内容を見つける -/
theorem Script.free_among (hD : Aging.Free D) (hA : A.Fair S) {tail : List Block} (ht : ∀ b ∈ tail, b.On W ∧ b.read.only (noCopy A.shared) = true ∧ b.read.isBeside = true) :
    ∀ {ts : List Turn} {k : Known} {C : Shapes} {st : State} {res}, Knows A E k C st → EnoughTurns A E tail k ts →
    (∀ t ∈ ts, (∀ b ∈ t.parts, b.On W ∧ b.read.only (noCopy A.shared) = true ∧ b.read.isBeside = true) ∧ t.main.On W ∧ t.main.read.only (noCopy A.shared) = true ∧ ∀ l ∈ t.before, l.world = W l.node) →
    (∀ x ∈ Turn.allTimed ts tail, A.Meets S x) → (∀ w ∈ A.shared, noCopy A.shared w = true) → Script.Free D W E S A st C (Turn.allTimed ts tail) res →
    ∃ s, Script.Among D E S A.shared tail st ts (s, res.2) ∧ SameState res.1 s
  | [], k, C, st, res, h, he, _, _, _, h1 => by
    obtain ⟨s, a, b⟩ := Script.free_worn hD hA h he (fun b hb => by
      obtain ⟨x, y, z⟩ := ht b hb
      refine ⟨x, y, ?_⟩
      unfold Wear.shares
      cases hu : b.read.target? with
      | none => rfl
      | some u => have := (Command.target_writes hu).1.symm.trans (Command.beside_writes z).1; cases this) h1
    exact ⟨s, .done a, b⟩
  | t :: ts, k, C, st, res, h, ⟨h0, hp, hb, he⟩, hW, hm, hw, h1 => by
    obtain ⟨w1, w2, w3, w4⟩ := hW t (.head _)
    have through := Known.parts (k := k) (A := A) fun b hb => (w1 b hb).2.2
    rw [through] at hb he
    have shape : Turn.allTimed (t :: ts) tail = t.parts.map (·.timed []) ++ (t.main.timed (t.moment :: (t.parts ++ [t.main]).map (·.node)) :: Turn.allTimed ts tail) := by
      simp [Turn.allTimed, Turn.timed]
    rw [shape] at h1 hm
    -- the rows before the first statement are those the first statement finds
    obtain ⟨j, hj, dj⟩ : ∃ j ∈ (t.parts ++ [t.main]).map (·.node), A.Dated C st (S j) := by
      cases hps : t.parts with
      | nil => rw [hps] at h1; cases h1 with | next d | stop d => exact ⟨_, .head _, d⟩
      | cons => rw [hps] at h1; cases h1 with | next d | stop d => exact ⟨_, .head _, d⟩
    obtain ⟨st0, l1, l2⟩ := losses_fill (D := D) (S := S) (xs := t.before) (st := st) (st' := st) (fun l hl => by
      obtain ⟨a, b, c⟩ := h0 l hl
      obtain ⟨rows, x, y, -⟩ := h.meets dj a b c
      exact ⟨rows, x, y⟩) (fun _ => .inl rfl)
    have k0 := h.same l2
    obtain ⟨s1, r1, r2⟩ := l2.run h1
    obtain ⟨res, err⟩ := res
    dsimp only at r1 r2 ⊢
    have finds : t.Finds S A.shared st0 := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Option.filter_eq_some_iff.1 hu
      have hus : u.name ∈ A.shared := List.contains_iff_mem.1 hu2
      obtain ⟨rows, m1, m2⟩ := hm _ (List.mem_append_right _ (.head _)) u hu1 hus
      have hl := k0.shared _ hus
      have m3 : ∀ {j}, j ∈ t.moment :: (t.parts ++ [t.main]).map (·.node) → ∀ r, S j u.name r ↔ S t.main.node u.name r := fun hj => m2 _ hj
      have look : ∀ m r, st0.tables (S m) u.name r ↔ S m u.name r := fun m r => by simp only [State.tables, hl]
      refine ⟨rows, ⟨fun r => ?_, m1.typed⟩, fun b hb r => ?_, fun f hf e => ?_⟩
      · rw [look, m3 (.head _)]; exact m1.only r
      · rw [m3 (.head _)]; exact m3 (.tail _ (List.mem_map_of_mem hb)) r
      · have hok : st0.tables (S j) u.name (.ok (rows.map store)) := (look _ _).2 ((m3 (.tail _ hj) _).2 ((m1.only _).2 rfl))
        have hf' := (k0.agree hb hA.named (hw _ hus) hok).1 f hf e
        by_cases hg : A.given u.name
        · simp only [Wear.now, hl, Option.isSome_none, Bool.false_eq_true, ite_false] at hf'
          exact hA.given _ _ _ _ hg hf' ((look _ _).1 hok)
        · exact l2.dated dj _ _ _ (fun _ => hg) hf' hok
    rcases parts_free hD hA k0 hp w1 r1 with ⟨p1, p2⟩ | ⟨e, p1, p2⟩
    · cases p2 with
      | next d1 g1 d2 g2 g3 =>
        obtain ⟨s, a1, a2, a3, -⟩ := k0.step hD hA hb w2 w3 d1 g1
        obtain ⟨s2, b1, b2, b3⟩ := a3.gap (D := D) (S := S) hb (fun _ => rfl) w2 d2 g2
        obtain ⟨r, c1, c2⟩ := b2.run g3
        obtain ⟨r', e1, e2⟩ := Script.free_among hD hA ht b3 he (fun t h => hW t (.tail _ h)) (fun x hx => hm x (List.mem_append_right _ (.tail _ hx))) hw c1
        subst a2
        exact ⟨r', .next l1 finds p1 a1 b1 e1, r2.trans' (c2.trans' e2)⟩
      | stop d1 g1 => exact ⟨_, .stop l1 finds p1 (k0.step hD hA hb w2 w3 d1 g1), r2⟩
    · cases p2; exact ⟨_, .part l1 finds p1, r2⟩
end

end Flowtract.GoogleSql.Tree
