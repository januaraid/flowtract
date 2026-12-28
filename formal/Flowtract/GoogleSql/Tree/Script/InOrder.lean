import Flowtract.GoogleSql.Tree.Script.TextUnseen
import Flowtract.GoogleSql.Tree.Script.Listed

/-!
# Flowtract.GoogleSql.Tree.Script.InOrder — the rounds of every FOR stand in their order

`for_round` says which value one round gives its variable. Here: the list a script is written out to holds, for every FOR it comes to, the rounds 0, 1, … up to the last, each once, in this order, and between two of them only what the
body is written out to (`InTurns`). A FOR in a FOR, in a loop or in a procedure stands there as often as the body around it.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: FOR の回の並びが、次のようにできていること。FOR のどの 1 つについても、0 回目から最後の回までが順に 1 度ずつあり、回と回の間には、中の文にある FOR の、同じようにできている並びだけがある。 -/
inductive InTurns : List ForTurn → Prop
  | nil : InTurns []
  | loop {name : String} {q : Nat × Nat} {bodies : List (List ForTurn)} {rest : List ForTurn} (h : ∀ b ∈ bodies, InTurns b) (hr : InTurns rest) :
      InTurns ((bodies.zipIdx.flatMap fun x => (name, q, x.2, bodies.length) :: x.1) ++ rest)

theorem InTurns.append {a b : List ForTurn} (h : InTurns a) (hb : InTurns b) : InTurns (a ++ b) := by
  induction h with
  | nil => exact hb
  | loop h _ _ ih => rw [List.append_assoc]; exact .loop h ih

namespace Control

/-- 意味: 並びの 1 つが、文か、何もしない部分なら、その `f`。 -/
def Op.mark {α μ : Type} (f : α → Option μ) : Op α → Option μ
  | .run _ a | .skip a => f a
  | _ => none

theorem mark_raise {α μ : Type} {f : α → Option μ} {g : Option Nat} {a : α} : (Op.raise g a).mark f = none := rfl
theorem mark_ask {α μ : Type} {f : α → Option μ} {g : Option Nat} {a : α} {b : Bool} : (Op.ask g a b).mark f = none := rfl
theorem mark_flag {α μ : Type} {f : α → Option μ} {g : Option Nat} {k : Nat} {a : α} : (Op.flag g k a).mark f = none := rfl
theorem mark_skip {α μ : Type} {f : α → Option μ} {a : α} : (Op.skip a).mark f = f a := rfl

variable {α : Type} {f : α → Option ForTurn} {good : List α → Bool}

theorem flat_append : ∀ {a b : Flow α} {g : Option Nat} {k : Nat} {x : List (Op α) × Nat}, (a.append b).flat g k = .ok x →
    ∃ y z, a.flat g k = .ok y ∧ b.flat g y.2 = .ok z ∧ x.1 = y.1 ++ z.1
  | .done, _, _, k, x, h => ⟨([], k), x, rfl, h, rfl⟩
  | .stmt a r, b, g, k, x, h | .raise a r, b, g, k, x, h => by
    simp only [Flow.append, Flow.flat] at h ⊢
    obtain ⟨u, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨y, z, h2, h3, e⟩ := flat_append h1
    exact ⟨_, z, bind_ok.2 ⟨y, h2, rfl⟩, h3, by simp [e]⟩
  | .ifs c yy nn yes no r, b, g, k, x, h => by
    simp only [Flow.append, Flow.flat] at h ⊢
    split at h
    · obtain ⟨v, h0, h⟩ := bind_ok.1 h
      obtain ⟨u, h1, h⟩ := bind_ok.1 h
      cases h
      obtain ⟨y, z, h2, h3, e⟩ := flat_append h1
      rw [ite_eq_left ‹_›]
      exact ⟨_, z, bind_ok.2 ⟨v, h0, bind_ok.2 ⟨y, h2, rfl⟩⟩, h3, by simp [e]⟩
    · rw [ite_eq_right ‹_›]
      split at h
      · obtain ⟨v, h0, h⟩ := bind_ok.1 h
        obtain ⟨u, h1, h⟩ := bind_ok.1 h
        cases h
        obtain ⟨y, z, h2, h3, e⟩ := flat_append h1
        rw [ite_eq_left ‹_›]
        exact ⟨_, z, bind_ok.2 ⟨v, h0, bind_ok.2 ⟨y, h2, rfl⟩⟩, h3, by simp [e]⟩
      · obtain ⟨v, h0, h⟩ := bind_ok.1 h
        obtain ⟨w, h4, h⟩ := bind_ok.1 h
        obtain ⟨u, h1, h⟩ := bind_ok.1 h
        cases h
        obtain ⟨y, z, h2, h3, e⟩ := flat_append h1
        rw [ite_eq_right ‹_›]
        exact ⟨_, z, bind_ok.2 ⟨v, h0, bind_ok.2 ⟨w, h4, bind_ok.2 ⟨y, h2, rfl⟩⟩⟩, h3, by simp [e]⟩
  | .guarded bb hh hd r, b, g, k, x, h => by
    simp only [Flow.append, Flow.flat] at h ⊢
    split at h
    · obtain ⟨v, h0, h⟩ := bind_ok.1 h
      obtain ⟨u, h1, h⟩ := bind_ok.1 h
      cases h
      obtain ⟨y, z, h2, h3, e⟩ := flat_append h1
      rw [ite_eq_left ‹_›]
      exact ⟨_, z, bind_ok.2 ⟨v, h0, bind_ok.2 ⟨y, h2, rfl⟩⟩, h3, by simp [e]⟩
    · cases h

/-- 意味: `p` をどの条件の下で並べても、FOR の回が順に並ぶこと。 -/
def Flow.Turns (f : α → Option ForTurn) (p : Flow α) : Prop := ∀ g k x, p.flat g k = .ok x → InTurns (x.1.filterMap (Op.mark f))

theorem turns_append {a b : Flow α} (ha : a.Turns f) (hb : b.Turns f) : (a.append b).Turns f := fun g k x h => by
  obtain ⟨y, z, h1, h2, e⟩ := flat_append h
  rw [e, List.filterMap_append]
  exact (ha _ _ _ h1).append (hb _ _ _ h2)

theorem turns_done : (Flow.done : Flow α).Turns f := fun g k x h => by cases h; exact .nil

theorem turns_stmt {a : α} {r : Flow α} (ha : f a = none) (h : r.Turns f) : (Flow.stmt a r).Turns f := fun g k x hx => by
  simp only [Flow.flat] at hx
  obtain ⟨y, h1, hx⟩ := bind_ok.1 hx
  cases hx
  simpa [Op.mark, ha] using h _ _ _ h1

theorem turns_raise {a : α} {r : Flow α} (h : r.Turns f) : (Flow.raise a r).Turns f := fun g k x hx => by
  simp only [Flow.flat] at hx
  obtain ⟨y, h1, hx⟩ := bind_ok.1 hx
  cases hx
  simpa [List.filterMap_cons, mark_raise] using h _ _ _ h1

theorem turns_ifs {c y n : α} {yes no r : Flow α} (hy : f y = none) (hn : f n = none) (h1 : yes.Turns f) (h2 : no.Turns f) (h : r.Turns f) : (Flow.ifs c y n yes no r).Turns f := fun g k x hx => by
  simp only [Flow.flat] at hx
  split at hx
  · obtain ⟨v, h0, hx⟩ := bind_ok.1 hx
    obtain ⟨u, h3, hx⟩ := bind_ok.1 hx
    cases hx
    simpa [List.filterMap_cons, mark_ask, mark_skip, hy, List.filterMap_append] using (h2 _ _ _ h0).append (h _ _ _ h3)
  · split at hx
    · obtain ⟨v, h0, hx⟩ := bind_ok.1 hx
      obtain ⟨u, h3, hx⟩ := bind_ok.1 hx
      cases hx
      simpa [List.filterMap_cons, mark_ask, mark_skip, hn, List.filterMap_append] using (h1 _ _ _ h0).append (h _ _ _ h3)
    · obtain ⟨v, h0, hx⟩ := bind_ok.1 hx
      obtain ⟨w, h4, hx⟩ := bind_ok.1 hx
      obtain ⟨u, h3, hx⟩ := bind_ok.1 hx
      cases hx
      simpa [List.filterMap_cons, mark_flag, List.filterMap_append] using (h1 _ _ _ h0).append ((h2 _ _ _ h4).append (h _ _ _ h3))

theorem turns_guarded {b hd r : Flow α} {a : α} (ha : f a = none) (h1 : b.Turns f) (h : r.Turns f) : (Flow.guarded b a hd r).Turns f := fun g k x hx => by
  simp only [Flow.flat] at hx
  split at hx
  · obtain ⟨v, h0, hx⟩ := bind_ok.1 hx
    obtain ⟨u, h3, hx⟩ := bind_ok.1 hx
    cases hx
    simpa [List.filterMap_cons, mark_skip, ha, List.filterMap_append] using (h1 _ _ _ h0).append (h _ _ _ h3)
  · cases hx

theorem turns_test {d : Loop α} (h1 : f d.out = none) (h2 : f d.back = none) {leave go : Flow α} (h3 : leave.Turns f) (h4 : go.Turns f) : (d.test leave go).Turns f := by
  unfold Loop.test
  split
  · exact turns_ifs h1 h2 h3 h4 turns_done
  · exact turns_ifs h2 h1 h4 h3 turns_done

theorem turns_loop {d : Loop α} (h1 : f d.out = none) (h2 : f d.back = none) {a b : Flow α} (ha : a.Turns f) (hb : b.Turns f) : ∀ k, (d.turns a b k).Turns f
  | 0 => turns_append ha (turns_test h1 h2 (turns_stmt h1 turns_done) (turns_raise turns_done))
  | k + 1 => turns_append ha (turns_test h1 h2 (turns_raise turns_done) (turns_append hb (turns_loop h1 h2 ha hb k)))

/-- The marks of the copies: the mark of a row, and then what the body is written out to. -/
theorem copies_marks {B : Flow α} (hB : B.Turns f) : ∀ {rows : List α} {ms : List ForTurn} {g : Option Nat} {k : Nat} {x : List (Op α) × Nat}, rows.map f = ms.map some →
    (copies B rows).flat g k = .ok x → ∃ bodies : List (List ForTurn), bodies.length = rows.length ∧ (∀ b ∈ bodies, InTurns b) ∧ x.1.filterMap (Op.mark f) = (ms.zip bodies).flatMap fun z => z.1 :: z.2
  | [], ms, _, _, _, hm, h => by
    cases h
    exact ⟨[], rfl, nofun, by simp⟩
  | a :: rows, [], _, _, _, hm, _ => by cases hm
  | a :: rows, m :: ms, g, k, x, hm, h => by
    simp only [List.map_cons, List.cons.injEq] at hm
    simp only [copies, Flow.flat] at h
    obtain ⟨u, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨y, z, h2, h3, e⟩ := flat_append h1
    obtain ⟨bodies, l, hb, e2⟩ := copies_marks hB hm.2 h3
    refine ⟨y.1.filterMap (Op.mark f) :: bodies, by simp [l], fun b h => ?_, ?_⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact hB _ _ _ h2
      · exact hb b h
    · simp [Op.mark, hm.1, e, e2]

/-- 意味: `rows` が、1 つの FOR の回を、0 回目から順に並べたものであること。 -/
def InOrder (f : α → Option ForTurn) (rows : List α) : Prop := ∃ name q, rows.map f = ((List.range rows.length).map fun k => ((name, q, k, rows.length) : ForTurn)).map some

theorem range_zip (name : String) (q : Nat × Nat) (n : Nat) (bodies : List (List ForTurn)) : ∀ (i : Nat), (((List.range' i bodies.length).map fun k => ((name, q, k, n) : ForTurn)).zip bodies).flatMap (fun z => z.1 :: z.2) =
    (bodies.zipIdx i).flatMap fun x => (name, q, x.2, n) :: x.1 := by
  induction bodies with
  | nil => intro i; rfl
  | cons b bodies ih => intro i; simp [List.range'_succ, ih]

theorem turns_unroll (hg : ∀ rows, good rows = true → InOrder f rows) : ∀ {p : Prog α}, p.counts f good = true → p.unroll.Turns f
  | .done, _ => turns_done
  | .stmt a r, h => by
    simp only [Prog.counts, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact turns_stmt h.1 (turns_unroll hg h.2)
  | .raise a r, h => turns_raise (turns_unroll hg h)
  | .ifs c y n yes no r, h => by
    simp only [Prog.counts, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact turns_ifs h.1.1.1.1 h.1.1.1.2 (turns_unroll hg h.1.1.2) (turns_unroll hg h.1.2) (turns_unroll hg h.2)
  | .guarded b a hd r, h => by
    simp only [Prog.counts, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact turns_guarded h.1.1.1 (turns_unroll hg h.1.1.2) (turns_unroll hg h.2)
  | .loop k d a b r, h => by
    simp only [Prog.counts, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact turns_append (turns_loop h.1.1.1.1 h.1.1.1.2 (turns_unroll hg h.1.1.2) (turns_unroll hg h.1.2) k) (turns_unroll hg h.2)
  | .each rows b r, h => by
    simp only [Prog.counts, Bool.and_eq_true] at h
    refine turns_append (fun g k x hx => ?_) (turns_unroll hg h.2)
    obtain ⟨name, q, e⟩ := hg rows h.1.1
    obtain ⟨bodies, l, hb, e2⟩ := copies_marks (turns_unroll hg h.1.2) e hx
    rw [e2, ← l, List.range_eq_range', range_zip name q _ bodies 0]
    simpa using InTurns.loop (name := name) (q := q) hb .nil

end Control

theorem everyTurn_ok {rows : List Part} (h : everyTurn rows = true) : Control.InOrder (·.shape.turn?) rows := by
  unfold everyTurn at h
  split at h
  · rename_i name q _ _ _
    exact ⟨name, q, by rw [of_decide_eq_true h, List.map_map]; rfl⟩
  · cases rows with
    | nil => exact ⟨"", (0, 0), rfl⟩
    | cons => cases h

/-! ## The statements that are cut -/

/-- 意味: 切り出すものが、FOR の 1 回分なら、どの FOR の何回目か。 -/
def Cut.turn? (c : Cut) : Option ForTurn :=
  match c.duty with
  | .plain s => s.turn?
  | _ => none

theorem cutsOf_marks {o : Control.Op Part} {cs : List Cut} (h : cutsOf o = .ok cs) : cs.filterMap Cut.turn? = (o.mark (·.shape.turn?)).toList := by
  unfold cutsOf at h
  split at h
  · cases h; simp only [List.filterMap_cons, List.filterMap_nil, Cut.turn?, Control.Op.mark]; split <;> simp_all
  · cases h; rfl
  · rename_i p
    cases h
    obtain ⟨s, span, away⟩ := p
    cases s <;> rfl
  · split at h <;> cases h <;> rfl
  · split at h <;> cases h <;> rfl

theorem parts_marks : ∀ {os : List (Control.Op Part)} {parts : List (List Cut)}, mapV cutsOf os = .ok parts → parts.flatten.filterMap Cut.turn? = os.filterMap (Control.Op.mark (·.shape.turn?))
  | [], _, h => by cases h; rfl
  | o :: os, _, h => by
    obtain ⟨p, h1, rfl⟩ := map_ok.1 h
    obtain ⟨h2, h3⟩ := both_ok.1 h1
    simp only [List.flatten_cons, List.filterMap_append, cutsOf_marks h2, parts_marks h3]
    rw [List.filterMap_cons]
    split <;> simp_all

theorem undone_marks {sql : String} : ∀ {cs : List Cut} {open? : Option (List String)} {r : List Cut}, undoneTransactions sql open? cs = .ok r → r.filterMap Cut.turn? = cs.filterMap Cut.turn?
  | [], _, _, h => by cases h; rfl
  | c :: cs, open?, r, h => by
    simp only [undoneTransactions] at h
    split at h
    · rename_i hd
      obtain ⟨ts, -, h⟩ := bind_ok.1 h
      obtain ⟨r', h', rfl⟩ := map_ok.1 h
      simp [List.filterMap_cons, Cut.turn?, hd, Shape.turn?, undone_marks h']
    · rename_i hd
      obtain ⟨r', h', rfl⟩ := map_ok.1 h
      simp [List.filterMap_cons, Cut.turn?, hd, Shape.turn?, undone_marks h']
    · obtain ⟨r', h', rfl⟩ := map_ok.1 h
      simp [List.filterMap_cons, undone_marks h']

/-- 意味: 切り出したものが FOR の 1 回分なら、それから作った文の組 `g` が、FOR の問い合わせと、そのすぐ後の、行の変数を宣言して値を入れる文の 2 つであること。問い合わせの文は、何回目かと、全部の回数を持つ。 -/
def WrittenTurn (sql : String) (c : Cut) (g : List Script.Item) : Prop :=
  ∀ name q k n, c.turn? = some (name, q, k, n) → ∃ i j, g = [i, j] ∧ i.kind = .listed k n ∧ textAt sql q = some i.sql ∧ j.kind = .declare [name] true

theorem pieces_turn {served : List Served} {sql whole shown : String} {place : Option Spot} {st : Cutting} {c : Cut} {y} (h : c.pieces served sql whole st = .ok y) :
    WrittenTurn sql c (c.items shown place y.1 y.2.1) := by
  intro name q k n ht
  have hd : ∃ fields, c.duty = .plain (.row name fields q k n) := by
    unfold Cut.turn? at ht
    split at ht
    · rename_i s hs
      unfold Shape.turn? at ht
      split at ht
      · cases ht; exact ⟨_, hs⟩
      · cases ht
    · cases ht
  obtain ⟨fields, hd⟩ := hd
  obtain ⟨h1, h2, p, h3, h4⟩ := row_pieces h hd
  exact ⟨_, _, by unfold Cut.items; rw [h3]; rfl, h1, h2, h4⟩

theorem cutGroups_turns {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} : ∀ {cs : List Cut} {st : Cutting} {pos : Nat} {xs : List Char} {gs : List (List Script.Item)},
    cutGroups served w sql loops st pos xs cs = .ok gs → Core.Each (WrittenTurn sql) cs gs
  | [], _, _, _, _, h => by
    unfold cutGroups at h
    split at h <;> cases h; trivial
  | c :: cs, st, pos, xs, gs, h => by
    unfold cutGroups at h
    split at h
    · rename_i names hc
      obtain ⟨rest, h1, rfl⟩ := map_ok.1 h
      refine ⟨fun name q k n ht => ?_, cutGroups_turns h1⟩
      unfold Cut.closes at hc
      split at hc
      · rename_i hd; simp [Cut.turn?, hd, Shape.turn?] at ht
      · cases hc
    · split at h
      · obtain ⟨y, h1, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h1⟩ := bind_ok.1 h1
        obtain ⟨rest, h2, h⟩ := bind_ok.1 h
        cases h
        exact ⟨pieces_turn h1, cutGroups_turns h2⟩
      · dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · obtain ⟨y, h1, h⟩ := bind_ok.1 h
                obtain ⟨rest, h2, h⟩ := bind_ok.1 h
                cases h
                exact ⟨pieces_turn h1, cutGroups_turns h2⟩

/-- 意味: スクリプトの構文木 `m` から切り出したものの並びの中で、FOR の回が順に 1 度ずつ並び（`InTurns`）、切り出したもののそれぞれから作った文の組 `gs` を順に並べたものが、読んだ文の並び `its` で、
FOR の 1 回分の組が、問い合わせと、行の変数に値を入れる文の 2 つであること（`WrittenTurn`）。 -/
def TurnsWritten (served : List Served) (w : JobTexts) (sql : String) (m : Msg) (its : List Script.Item) : Prop :=
  ∃ p ops cuts undone gs, Script.Made served w sql m its p ops cuts ∧ undoneTransactions sql none cuts = .ok undone ∧ cutGroups served w sql p.repeats {} 0 sql.toList undone = .ok gs ∧
    gs.flatten = its ∧ InTurns (undone.filterMap Cut.turn?) ∧ Core.Each (WrittenTurn sql) undone gs

theorem items_turns {served : List Served} {w : JobTexts} {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items served w sql m = .ok its) :
    TurnsWritten served w sql m its := by
  obtain ⟨p, ops, cuts, hm⟩ := items_made h
  obtain ⟨undone, hu, hi⟩ := hm.items
  obtain ⟨gs, hg, rfl⟩ := map_ok.1 hi
  refine ⟨p, ops, cuts, undone, gs, hm, hu, hg, rfl, ?_, cutGroups_turns hg⟩
  obtain ⟨parts, h5, rfl⟩ := hm.cut
  obtain ⟨n, h4⟩ := hm.flat
  rw [undone_marks hu, parts_marks h5]
  exact Control.turns_unroll (fun _ => everyTurn_ok) hm.counted _ _ _ h4

end Flowtract.GoogleSql.Tree
