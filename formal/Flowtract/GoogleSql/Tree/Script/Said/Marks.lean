import Flowtract.GoogleSql.Tree.Script.ReferenceTables

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Marks — the tables a written script can leave

`run_marks`: behind a script there is no table but those that were there before it and those that its text writes or drops (`Code.marks`). It is what the next job of a node needs to know of the job before it (`Between`).

External processing writes the tables that its contracts name. A CALL of a procedure of the script and the EXECUTE IMMEDIATE of a text that is known are not followed (`Code.plain`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

variable {W : World} {wr : String → Prop}

/-- 意味: スクリプトの文に、書くか消すと書かれた、テーブルの名前。 -/
def Code.marks : Code → List String
  | .seq p q | .guarded p q | .ifs _ p q => p.marks ++ q.marks
  | .tables cs => cs.flatMap fun c => c.writes ++ c.dropped
  | .alter n _ _ => [n]
  | .outside _ _ _ ts _ => ts
  | .hold _ _ p | .block p | .loop p | .whilst _ p | .repeats p _ | .each _ _ p => p.marks
  | _ => []

/-- 意味: スクリプトに、スクリプトの手続きの CALL と、中身の分かる EXECUTE IMMEDIATE が無いこと。 -/
def Code.plain : Code → Bool
  | .seq p q | .guarded p q | .ifs _ p q => p.plain && q.plain
  | .hold _ _ p | .block p | .loop p | .whilst _ p | .repeats p _ | .each _ _ p => p.plain
  | .call .. | .execute .. => false
  | _ => true

/-- 意味: スクリプトが書くテーブルの名前が、どれも `wr` に当たり、スクリプトの手続きの CALL と、中身の分かる EXECUTE IMMEDIATE が無いこと。 -/
def Code.Within (wr : String → Prop) (p : Code) : Prop := p.plain = true ∧ ∀ n ∈ p.marks, wr n

theorem Code.Within.left {p q : Code} {k : Code} (h : k.Within wr) (e : k.plain = (p.plain && q.plain)) (e' : k.marks = p.marks ++ q.marks) : p.Within wr ∧ q.Within wr := by
  obtain ⟨h1, h2⟩ := h
  rw [e, Bool.and_eq_true] at h1
  rw [e'] at h2
  exact ⟨⟨h1.1, fun n hn => h2 n (List.mem_append_left _ hn)⟩, ⟨h1.2, fun n hn => h2 n (List.mem_append_right _ hn)⟩⟩

theorem steps_wrote {m : Memory} {M : Meaning} : ∀ {cs : List Command} {st t : State}, (∀ c ∈ cs, ∀ n ∈ c.writes ++ c.dropped, wr n) → Reference.Wrote wr st → W.Steps M m cs st (some (.ok t)) → Reference.Wrote wr t
  | [], _, _, _, hs, h => by cases h; exact hs
  | c :: cs, _, _, hc, hs, ⟨x, h1, h2⟩ => by
    match x, h1, h2 with
    | some (.ok u), h1, h2 => exact steps_wrote (fun c h => hc c (List.mem_cons_of_mem _ h)) (command_wrote hs (hc c List.mem_cons_self) h1) h2
    | some (.error e), _, h2 => cases h2
    | none, _, h2 => cases h2

namespace Carried
variable {m : Memory}

theorem time {Q : Memory → Meaning → Outcome → Prop} (hm : m.Wrote wr) (h : ∀ m, m.Wrote wr → ∀ M, Carried wr (Q m M) (Q m M)) : Carried wr (W.During m Q) (W.During m Q) :=
  .self fun o ⟨m', M, h0, _, h2⟩ => (h m' (hm.ages h0) M o h2).2

theorem either {e : Expr} (hm : m.Wrote wr) {Y N : Memory → Outcome → Prop} (h : ∀ t, t.Wrote wr → Carried wr (Y t) (Y t)) (h' : ∀ t, t.Wrote wr → Carried wr (N t) (N t)) : Carried wr (W.Choice m e Y N) (W.Choice m e Y N) := by
  refine time hm fun m hm M => answered fun b _ => ?_
  match b with
  | some true => exact h m hm
  | some false => exact h' m hm
  | none => rintro _ rfl; exact ⟨rfl, hm⟩

end Carried

theorem step_marks {B : Code → Memory → Outcome → Prop} (hb : ∀ p, p.Within wr → ∀ m, m.Wrote wr → Carried wr (B p m) (B p m)) :
    ∀ (p : Code), p.Within wr → ∀ m, m.Wrote wr → Carried wr (p.Step W B m) (p.Step W B m)
  | .skip, _, _, hm | .raise _, _, _, hm | .leave, _, _, hm | .next, _, _, hm | .return, _, _, hm => by rintro _ rfl; exact ⟨rfl, hm⟩
  | .seq p q, h, m, hm => .andThen (step_marks hb p (h.left rfl rfl).1 m hm) (step_marks hb q (h.left rfl rfl).2)
  | .tables cs, h, m, hm => .self fun o ho => by
    rcases ho with ⟨_, _, rfl⟩ | ⟨_, s, M, h0, _, h4⟩
    · exact hm
    · have h7 := hm.ages h0
      rcases h4 with ⟨r, h5, rfl⟩ | ⟨_, rfl⟩
      · cases r with
        | ok t => exact ⟨steps_wrote (fun c hc n hn => h.2 n (List.mem_flatMap.2 ⟨c, hc, hn⟩)) h7.1 h5, h7.2⟩
        | error e => exact h7
      · trivial
  | .function .., _, m, hm | .procedure .., _, m, hm => by
    have made : ∀ {b k mode t o}, Memory.Wrote wr t → Made b k mode m t o → o.Wrote wr := by
      rintro b k mode t o ht (⟨_, rfl⟩ | h)
      · exact hm
      · cases mode with
        | replace => cases h; exact ht
        | _ => rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    refine .self fun o ho => ?_
    simp only [Code.Step] at ho
    split at ho
    · cases ho; exact hm
    · refine made ?_ ho; exact ⟨hm.1, hm.2⟩
  | .declare ns t l v, _, m, hm => .self fun o ho => by
    simp only [Code.Step] at ho
    split at ho
    · cases ho; trivial
    split at ho
    · cases ho; exact hm
    · obtain ⟨ms, k, _, h4, ho⟩ := ho
      have h7 := hm.ages h4.ages.2
      rcases ho with ⟨r, _, ho⟩ | ⟨_, rfl⟩
      · cases r <;> cases ho <;> exact h7
      · trivial
  | .set n e, _, m, hm => by
    simp only [Code.Step]
    split
    · rintro _ rfl; exact ⟨rfl, hm⟩
    · exact .time hm fun m hm M => .answered fun r _ => .self fun o ho => assigned_wrote hm ho
  | .fields ns e, _, m, hm => by
    simp only [Code.Step]
    split
    · exact .time hm fun m hm M => .answered fun r _ => .self fun o ho => assigned_wrote hm ho
    · rintro _ rfl; exact ⟨rfl, hm⟩
  | .ifs c p q, h, m, hm => .either hm (step_marks hb p (h.left rfl rfl).1) (step_marks hb q (h.left rfl rfl).2)
  | .hold n e p, h, m, hm => .time hm fun m hm M => .answered fun r _ => by
    cases r with
    | ok v => exact .bound hm fun w => .withVar hm (step_marks hb p h)
    | error e => rintro _ rfl; exact ⟨rfl, hm⟩
  | .block p, h, m, hm => .after (step_marks hb p h m hm)
  | .guarded p q, h, m, hm => .after (.caught (.after (step_marks hb p (h.left rfl rfl).1 m hm)) (step_marks hb q (h.left rfl rfl).2))
  | .whilst c p, h, m, hm => .either hm (fun m hm => .turn (.after (step_marks hb p h m hm)) (hb (.whilst c p) h)) (by rintro _ hm _ rfl; exact ⟨rfl, hm⟩)
  | .repeats p c, h, m, hm => .self fun o ho => by
    have h1 := Carried.after (k := m.vars.length) (step_marks hb p h m hm)
    rcases ho with h2 | ⟨t, h2, h3⟩
    · exact (Carried.turn h1 (fun t ht => .either ht (by rintro _ ht _ rfl; exact ⟨rfl, ht⟩) (hb (.repeats p c) h)) o h2).2
    · exact (hb (.repeats p c) h t (h1 _ h2).2 o h3).2
  | .loop p, h, m, hm => .turn (.after (step_marks hb p h m hm)) (hb (.loop p) h)
  | .each n rows p, h, m, hm => by
    refine .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.time hm fun m hm M => .answered fun r _ => ?_)
    cases r with
    | ok l => exact .rounds (fun _ _ ht => .bound ht fun _ => .withVar ht (step_marks hb p h)) l hm
    | error e => rintro _ rfl; exact ⟨rfl, hm⟩
  | .start, _, m, hm => .self fun o ho => by
    simp only [Code.Step, World.Started] at ho
    split at ho
    · cases ho; exact hm
    · obtain ⟨t, h1, rfl⟩ := ho; have h2 := hm.ages h1; exact ⟨h2.1, fun s hs => by cases hs; exact h2.1⟩
  | .alter n before as, h, m, hm => by
    refine .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.time hm fun m hm M => .answered fun r hr => .self fun o ho => ?_)
    subst ho
    cases r with
    | ok t => exact ⟨altered_wrote hm.1 (h.2 n List.mem_cons_self) hr, hm.2⟩
    | error e => exact hm
  | .passed .., _, m, hm => .self fun o ho => by rcases ho with ⟨_, rfl⟩ | rfl <;> exact hm
  | .commit, _, m, hm => .self fun o ho => by
    simp only [Code.Step] at ho
    split at ho <;> cases ho
    · exact ⟨hm.1, nofun⟩
    · exact hm
  | .rollback, _, m, hm => .self fun o ho => by
    simp only [Code.Step, RolledBack] at ho
    split at ho
    · cases ho; exact hm
    · rename_i s hs; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ho; exact ⟨hm.2 s hs, nofun⟩
  | .zone e, _, m, hm => .time hm fun m hm M => .answered fun r _ => .self fun o ho => by
    cases r with
    | ok v => rcases ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hm
    | error e => cases ho; exact hm
  | .outside name text args ts ns, h, m, hm => by
    have spoilt : ∀ {m : Memory} {o}, m.Wrote wr → Spoilt m ts ns o → o.Wrote wr := fun hm ⟨cs, t, ⟨_, e, _⟩, ho⟩ => by
      subst e ho; exact ⟨put_wrote h.2 hm.1, hm.2⟩
    refine .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.time hm fun m hm M => .answered fun r _ => ?_)
    match r with
    | .error _ => rintro _ rfl; exact ⟨rfl, hm⟩
    | .ok false => exact .or (by rintro _ rfl; exact ⟨rfl, hm⟩) (.or (by rintro _ rfl; exact ⟨rfl, hm⟩) (.answered fun r _ => .self fun o ho => assigned_wrote hm ho))
    | .ok true =>
      refine .answered fun r _ => ?_
      match r with
      | .error _ => rintro _ rfl; exact ⟨rfl, hm⟩
      | .ok vs =>
        refine .answered fun x _ => ?_
        match x with
        | .error _ => exact .self fun o ho => spoilt hm ho
        | .ok x =>
          refine .answered fun r _ => .self fun o ho => ?_
          match r, ho with
          | .ok _, ho => cases ho; exact ⟨put_wrote h.2 hm.1, hm.2⟩
          | .error _, ho => exact spoilt hm ho
  | .call .., h, _, _ | .execute .., h, _, _ => by cases h.1
where
  put_wrote {ts : List String} {st : State} (h : ∀ n ∈ ts, wr n) (hs : Reference.Wrote wr st) {cs : List (Option (List (List Value)))} : Reference.Wrote wr (ts.zip cs ++ st) := fun k hk => by
    rw [List.lookup_append] at hk
    by_cases h1 : (ts.zip cs).lookup k = none
    · rw [h1] at hk; exact hs k hk
    · obtain ⟨⟨a, _⟩, h3, rfl⟩ := List.mem_map.1 (lookup_mem.1 (Option.isSome_iff_ne_none.2 h1))
      exact h a (List.of_mem_zip h3).1
  assigned_wrote {m : Memory} (hm : m.Wrote wr) {ns : List String} : ∀ {r : Except Err (List Value)} {o : Outcome}, Assigned m ns r o → o.Wrote wr
    | .ok _, _, rfl => hm
    | .error _, _, ⟨_, ⟨_, rfl, _⟩, rfl⟩ => hm

theorem run_carries : ∀ (n : Nat) (p : Code), p.Within wr → ∀ m, m.Wrote wr → Carried wr (p.Run W n m) (p.Run W n m)
  | 0 => step_marks fun _ _ _ _ => by rintro _ rfl; exact ⟨rfl, trivial⟩
  | n + 1 => step_marks (run_carries n)

/-- 題名: 書かれたスクリプトが普通に終わった後に、スクリプトが持つテーブルは、前から持っていたものか、書くか消すと書かれたものである

変数:
* `W` — スクリプトの周り
* `p` — 書かれたスクリプト
* `n` — 追う深さ
* `m`、`t` — 前と後の状態
* `k` — テーブルの名前 -/
theorem run_marks {n : Nat} {p : Code} (hp : p.plain = true) {m t : Memory} (hs : m.saved = none) (h : p.Run W n m (.on t)) {k : String} (hk : t.tables.lookup k ≠ none) : m.tables.lookup k ≠ none ∨ k ∈ p.marks :=
  (run_carries (wr := fun k => m.tables.lookup k ≠ none ∨ k ∈ p.marks) n p ⟨hp, fun _ => .inr⟩ m ⟨fun _ => .inl, fun s hs' => by rw [hs] at hs'; cases hs'⟩ _ h).2.1 k hk

end Flowtract.GoogleSql.Tree.Reference
