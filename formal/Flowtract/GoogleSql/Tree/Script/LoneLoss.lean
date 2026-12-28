import Flowtract.GoogleSql.Tree.Script.LoneQuery

/-!
# Flowtract.GoogleSql.Tree.Script.LoneLoss — the one query that is left of a script, and the statement it was read from

`paired` compares two readings of a script. Here only the delivered one is looked at: its one node is one statement that was read, with the losses of the tables
it reads written in; and if the statement makes the table of the node, no rows of that table can go by its own setting, because a statement that takes them
away would have been left.
-/

namespace Flowtract.GoogleSql.Tree

/-- A table that is made by a query loses rows where the result of the query does. -/
theorem fading_made {n : String} {q : Stmt} {e : Schema.Expiry} (h : (⟨n, fresh 1 (q.output.map fun c => { c.2 with name := c.1 }), []⟩ : Target).fading e = none) :
    Fading.of "" (q.output.map fun c => (c.1, c.2.type)) e = none := by
  have hc : (fresh 1 (q.output.map fun c => { c.2 with name := c.1 })).map (fun c => (c.name, c.type)) = q.output.map fun c => (c.1, c.2.type) := by
    unfold fresh
    rw [List.map_map, show ((fun c : Col => (c.name, c.type)) ∘ fun c : Col × Nat => Build.new (1 + c.2) c.1.name c.1.type) = (fun c : Col => (c.name, c.type)) ∘ Prod.fst from rfl, ← List.map_map,
      List.zipIdx_map_fst, List.map_map]
    rfl
  unfold Target.fading at h
  dsimp only at h
  rw [hc] at h
  cases e with
  | never => rfl
  | anyRow => cases h
  | partitions => cases h

theorem fading_empty {n : String} {cs : List Col} {e : Schema.Expiry} (h : (⟨n, fresh 1 cs, []⟩ : Target).fading e = none) : e = .never := by
  cases e with
  | never => rfl
  | anyRow => cases h
  | partitions => cases h

/-- A statement after which no rows of the table it makes can go. -/
theorem Command.leaves_fades {n : String} {e : Schema.Expiry} {q : Stmt} : ∀ {c : Command}, c.asks = some q → c.target? = none → (c.leaves n none).isSome = true → goes e (c.leaves n none) = [] →
    Fading.of "" (q.output.map fun c => (c.1, c.2.type)) e = none
  | .create m mode _ q', h, _, hs, hg => by
    cases h
    unfold Command.leaves at hs hg
    by_cases hm : m = n
    · simp only [hm, ↓reduceIte, Option.isSome_none, Bool.and_false, Bool.false_eq_true, goes, Option.bind_some, Option.toList_eq_nil_iff, Option.map_eq_none_iff] at hg
      exact fading_made hg
    · simp [hm] at hs
  | .empty m mode _ cs, h, _, hs, hg => by
    unfold Command.leaves at hs hg
    by_cases hm : m = n
    · simp only [hm, ↓reduceIte, Option.isSome_none, Bool.and_false, Bool.false_eq_true, goes, Option.bind_some, Option.toList_eq_nil_iff, Option.map_eq_none_iff] at hg
      rw [fading_empty hg]; rfl
    · simp [hm] at hs
  | .gated _ c, h, ht, hs, hg => Command.leaves_fades (c := c) h ht hs hg
  | .dml .., _, ht, _, _ => by cases ht
  | .set .., _, _, hs, _ | .assert _, _, _, hs, _ | .query .., _, _, hs, _ | .drop .., _, _, hs, _ => by simp [Command.leaves] at hs

section
variable {may : List String} {others : List (String × String)} {target final : String}

/-- The one node that is left is one statement of the script, with the losses of the tables it reads. -/
theorem lone_lossy {ws : List String} {age : String → Schema.Expiry} {outs : List Fading} : ∀ {cs : List Command} {k : Known} {j : Nat} {s s2 : Names} {c : Node} {ms : List String},
    Script.steps may others target final j s ((planOf ws [target] age outs k cs).map Frame.kept) = .ok ([c], ms, s2) →
    (∀ x ∈ cs, x.target? = none) → (∀ x ∈ cs, ∀ f ∈ outs, x.touches f.table = true → ws.contains f.table = true) → k.table target = none → s.has.lookup target ≠ some true →
    (∀ f ∈ outs, k.used f.table = false) → (∀ f ∈ planOf ws [target] age outs k cs, f.after = []) →
    ∃ x ∈ cs, ∃ q, x.asks = some q ∧ c.stmt = (q.lossy outs).rename s.now ∧ (x.isBeside = false → (x.leaves target none).isSome = true → Fading.of "" (q.output.map fun c => (c.1, c.2.type)) (age target) = none)
  | [], _, _, _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | z :: cs, k, j, s, s2, c, ms, h2, ht, hw, hk, hh, hu, ha => by
    have hin : addedIn [target] age outs k = outs := by
      unfold addedIn
      rw [List.flatMap_cons, List.flatMap_nil, hk, List.filter_eq_self.2 fun f hf => by simp [hu f hf]]; rfl
    have hz1 := ha ⟨z, [addedIn [target] age outs k], addedAfter [target] age k z⟩ (by rw [planOf]; exact .head _)
    have hrest : ∀ f ∈ planOf ws [target] age outs (k.after ws z) cs, f.after = [] := fun f hf => ha f (by rw [planOf]; exact .tail _ hf)
    rw [planOf, List.map_cons, hin] at h2
    have hz : (Frame.kept ⟨z, [outs], addedAfter [target] age k z⟩) = z.lossy outs := rfl
    rw [hz] at h2
    obtain ⟨_, _, _, t2, ns2, ns2', _, b1, b2, e2⟩ := steps_cons h2
    obtain ⟨p1, p2, p3, -⟩ := z.lossy_kind outs
    have hsil : (z.lossy outs).silent s = z.silent s := by unfold Command.silent; rw [p1, p2]
    have hpass : (z.lossy outs).passed s = z.passed s := by cases z <;> rfl
    rcases step_silent b1 with ⟨hs, rfl, rfl⟩ | ⟨-, hn', hw2⟩
    · rw [hsil] at hs
      cases e2
      rw [hpass] at b2
      obtain ⟨x, hx, q, r1, r3, r4⟩ := lone_lossy b2 (fun x hx => ht x (.tail _ hx)) (fun x hx => hw x (.tail _ hx)) (by show z.leaves target (k.table target) = none; rw [hk]; exact Command.silent_leaves hs hh)
        (Command.passed_has hh z) (fun f hf => by
          show (k.used f.table || z.touches f.table && !ws.contains f.table) = false
          rw [hu f hf]
          cases e : z.touches f.table with
          | false => rfl
          | true => rw [hw z (.head _) f hf e]; rfl) hrest
      have hnow : (z.passed s).now = s.now := by funext n; unfold Names.now; rw [(z.passed_same s).1]
      exact ⟨x, .tail _ hx, q, r1, hnow ▸ r3, r4⟩
    · obtain rfl : ns2 = [c] := by
        rcases List.append_eq_singleton_iff.1 e2.symm with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hn'
        · exact h
      obtain ⟨q', r3, r4⟩ := Command.asks_node (p3.trans (ht z (.head _))) (write_spec hw2).1.symm
      rw [Command.asks_lossy] at r3
      obtain ⟨q, r1, rfl⟩ := Option.map_eq_some_iff.1 r3
      refine ⟨z, .head _, q, r1, r4, fun hb hl => ?_⟩
      dsimp only at hz1
      unfold addedAfter at hz1
      rw [hb] at hz1
      simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, hk] at hz1
      exact Command.leaves_fades r1 (ht z (.head _)) hl hz1

end

end Flowtract.GoogleSql.Tree
