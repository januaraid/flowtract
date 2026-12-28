import Flowtract.GoogleSql.Tree.Script.ReferenceRun

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceDepth — a script ends as deep in calls as it began

`run_depth`: whatever a script does, the depth of its calls is the same at its end. With the limit of the depth (`depthLimit`) this bounds how deep the calls of a script can go, and so how deep it has to be followed until it has ended (`Sim`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

/-- 意味: 終わり方の状態の、呼び出しの深さが `d` であること。 -/
def Outcome.At (d : Nat) : Outcome → Prop
  | .on m | .failed m | .returned m | .broke m | .again m => m.depth = d
  | .unknown | .going => True

/-- 意味: `R` のどの終わり方も、呼び出しの深さが `d` であること。 -/
def SameDepth (d : Nat) (R : Outcome → Prop) : Prop := ∀ o, R o → o.At d

variable {W : World} {d : Nat} {R : Outcome → Prop} {Q : Memory → Outcome → Prop} {m : Memory}

namespace SameDepth

theorem one {o : Outcome} (h : o.At d) : SameDepth d (fun x => x = o) := fun _ e => e ▸ h

theorem ages {m' : Memory} (h : W.Ages m m') : m'.depth = m.depth := by obtain ⟨_, _, _, _, _, rfl⟩ := h; rfl

theorem answered {β : Type} {S : Option β → Prop} {Q : β → Outcome → Prop} (h : ∀ b, SameDepth d (Q b)) : SameDepth d (answered S Q) := by
  rintro o (⟨b, _, hq⟩ | ⟨_, rfl⟩)
  · exact h b o hq
  · trivial

theorem during {Q : Memory → Meaning → Outcome → Prop} (hm : m.depth = d) (h : ∀ m, m.depth = d → ∀ M, SameDepth d (Q m M)) : SameDepth d (W.During m Q) := fun o ⟨_, M, ha, _, hq⟩ => h _ ((ages ha).trans hm) M o hq

theorem touched {ns : List String} {t : Memory} (h : Touched ns m t) : t.depth = m.depth := by obtain ⟨_, rfl, _⟩ := h; rfl

theorem andThen (h : SameDepth d R) (hq : ∀ t, t.depth = d → SameDepth d (Q t)) : SameDepth d (andThen R Q) := by
  rintro o (⟨t, h1, h2⟩ | ⟨h1, _⟩)
  · exact hq t (h _ h1) o h2
  · exact h o h1

theorem caught (h : SameDepth d R) (hq : ∀ t, t.depth = d → SameDepth d (Q t)) : SameDepth d (caught R Q) := by
  rintro o (⟨t, h1, h2⟩ | ⟨h1, _⟩)
  · exact hq t (h _ h1) o h2
  · exact h o h1

theorem turn (h : SameDepth d R) (hq : ∀ t, t.depth = d → SameDepth d (Q t)) : SameDepth d (turn R Q) := by
  rintro o (⟨t, h1 | h1, h2⟩ | ⟨t, h1, rfl⟩ | ⟨h1, _⟩)
  · exact hq t (h _ h1) o h2
  · exact hq t (h _ h1) o h2
  · exact (h _ h1 : (Outcome.broke t).At d)
  · exact h o h1

theorem within {k : Nat} (h : SameDepth d R) : SameDepth d (after (Memory.within k) R) := by
  rintro _ ⟨x, hx, rfl⟩
  have := h x hx
  cases x <;> exact this

theorem bound {u : Ty} {v : Value} {K : Value → Outcome → Prop} (hm : m.depth = d) (h : ∀ w, SameDepth d (K w)) : SameDepth d (bound u v K m) := by
  rintro o (⟨w, _, h1⟩ | ⟨_, _, rfl⟩)
  · exact h w o h1
  · exact hm

theorem rounds {F : List Value → Memory → Outcome → Prop} (h : ∀ r t, t.depth = d → SameDepth d (F r t)) : ∀ (l : List (List Value)) (m : Memory), m.depth = d → SameDepth d (rounds F l m)
  | [], _, hm => one hm
  | r :: rs, m, hm => turn (h r m hm) (rounds h rs)

theorem assigned {ns : List String} (hm : m.depth = d) : ∀ r, SameDepth d (Assigned m ns r)
  | .ok _ => one hm
  | .error _ => by rintro _ ⟨_, ht, rfl⟩; exact (touched ht).trans hm

theorem spoilt {ts ns : List String} (hm : m.depth = d) : SameDepth d (Spoilt m ts ns) := by rintro _ ⟨_, _, ht, rfl⟩; exact (touched ht).trans hm

theorem choice {e : Expr} {Y N : Memory → Outcome → Prop} (hm : m.depth = d) (hy : ∀ t, t.depth = d → SameDepth d (Y t)) (hn : ∀ t, t.depth = d → SameDepth d (N t)) : SameDepth d (W.Choice m e Y N) :=
  during hm fun t ht _ => answered fun
    | some true => hy t ht
    | some false => hn t ht
    | none => one ht

theorem made {checked : Prop} {known : Option Bool} {mode : CreateMode} {t : Memory} (hm : m.depth = d) (ht : t.depth = d) : SameDepth d (Made checked known mode m t) := by
  intro o h
  cases mode with
  | replace => rcases h with ⟨_, rfl⟩ | rfl <;> assumption
  | _ => rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption

theorem returns {own : Bool} {l : List (String × String)} (hm : m.depth = d) : SameDepth d (W.Returns own m l R) := by
  rintro o ⟨k, z, _, ⟨t, t', _, _, h⟩ | ⟨t, t', _, _, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, t', _, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨_, h⟩⟩
  · obtain ⟨_, _, _, _, h⟩ := h
    exact SameDepth.answered (fun r => assigned (m := m.back k z _) (d := d) hm r) o h
  · exact hm
  · exact hm
  · exact hm
  · trivial
  · cases o <;> first | trivial | exact h.elim

end SameDepth

theorem step_depth {below : Code → Memory → Outcome → Prop} (hb : ∀ p m, SameDepth m.depth (below p m)) : ∀ (p : Code) (m : Memory) (d : Nat), m.depth = d → SameDepth d (p.Step W below m)
  | .skip, _, _, hm | .raise _, _, _, hm | .leave, _, _, hm | .next, _, _, hm | .return, _, _, hm => .one hm
  | .function _ _ temp _, m, d, hm => by
    simp only [Code.Step, SameDepth]
    split
    · exact SameDepth.one hm
    · exact SameDepth.made hm hm
  | .procedure .., m, d, hm => by
    simp only [Code.Step, SameDepth]
    split
    · exact SameDepth.one hm
    · exact SameDepth.made hm hm
  | .commit, m, d, hm => by simp only [Code.Step, SameDepth]; rintro _ rfl; split <;> exact hm
  | .alter .., m, d, hm => by
    rintro o (⟨_, rfl⟩ | h)
    · exact hm
    · exact SameDepth.during hm (fun t ht _ => SameDepth.answered fun r => by cases r <;> exact SameDepth.one ht) o h
  | .passed .., _, _, hm => by rintro _ (⟨_, rfl⟩ | rfl) <;> exact hm
  | .tables _, _, _, hm => by
    rintro o (⟨_, _, rfl⟩ | ⟨_, h⟩)
    · exact hm
    · exact SameDepth.during hm (fun t ht _ => SameDepth.answered fun r => by cases r <;> exact SameDepth.one ht) o h
  | .declare .., m, d, hm => by
    simp only [Code.Step, SameDepth]
    split
    · exact SameDepth.one trivial
    split
    · exact SameDepth.one hm
    · rintro o ⟨ms, k, _, hp, h⟩
      have hk : k.depth = d := by
        have : ∀ (ms : List Memory) (m : Memory), W.Passing m ms k → k.depth = m.depth := by
          intro ms
          induction ms with
          | nil => rintro m rfl; rfl
          | cons x ms ih => exact fun m h => (ih x h.2).trans (SameDepth.ages h.1)
        exact (this ms m hp).trans hm
      exact SameDepth.answered (fun r => by cases r <;> exact SameDepth.one hk) o h
  | .set .., m, d, hm => by
    simp only [Code.Step, SameDepth]
    split
    · exact SameDepth.one hm
    · exact SameDepth.during hm fun t ht _ => SameDepth.answered fun _ => SameDepth.assigned ht _
  | .fields .., m, d, hm => by
    simp only [Code.Step, SameDepth]
    split
    · exact SameDepth.during hm fun t ht _ => SameDepth.answered (SameDepth.assigned ht)
    · exact SameDepth.one hm
  | .outside .., m, d, hm => by
    rintro o (⟨_, rfl⟩ | h)
    · exact hm
    · exact SameDepth.during hm (fun t ht _ => SameDepth.answered fun
        | .error _ => SameDepth.one ht
        | .ok false => by
          rintro o (rfl | rfl | h)
          · exact ht
          · exact ht
          · exact SameDepth.answered (fun r => SameDepth.assigned ht r) o h
        | .ok true => SameDepth.answered fun
          | .error _ => SameDepth.one ht
          | .ok _ => SameDepth.answered fun
            | .ok _ => SameDepth.answered fun
              | .ok _ => SameDepth.one ht
              | .error _ => SameDepth.spoilt ht
            | .error _ => SameDepth.spoilt ht) o h
  | .start, m, d, hm => by
    show SameDepth d (W.Started m)
    unfold World.Started
    split
    · exact SameDepth.one hm
    · rintro _ ⟨_, h, rfl⟩; exact (SameDepth.ages h).trans hm
  | .rollback, m, d, hm => by
    show SameDepth d (RolledBack m)
    unfold RolledBack
    split
    · exact SameDepth.one hm
    · rintro _ ⟨_, _, _, _, _, _, _, _, rfl⟩; exact hm
  | .zone _, m, d, hm => SameDepth.during hm fun t ht _ => SameDepth.answered fun
      | .ok _ => by rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact ht
      | .error _ => SameDepth.one ht
  | .seq p q, m, d, hm => SameDepth.andThen (step_depth hb p m d hm) fun t => step_depth hb q t d
  | .ifs _ p q, m, d, hm => SameDepth.choice hm (fun t => step_depth hb p t d) fun t => step_depth hb q t d
  | .hold _ _ p, m, d, hm => SameDepth.during hm fun t ht _ => SameDepth.answered fun
      | .ok _ => SameDepth.bound ht fun _ => SameDepth.within (step_depth hb p _ d ht)
      | .error _ => SameDepth.one ht
  | .block p, m, d, hm => SameDepth.within (step_depth hb p m d hm)
  | .guarded p q, m, d, hm => SameDepth.within (SameDepth.caught (SameDepth.within (step_depth hb p m d hm)) fun t => step_depth hb q t d)
  | .each _ _ p, m, d, hm => by
    rintro o (⟨_, rfl⟩ | h1)
    · exact hm
    · exact SameDepth.during hm (fun t ht _ => SameDepth.answered fun
        | .ok l => by
          refine SameDepth.rounds (fun vs u hu => ?_) l t ht
          exact SameDepth.bound hu fun w => SameDepth.within (step_depth hb p _ d hu)
        | .error _ => SameDepth.one ht) o h1
  | .whilst c p, m, d, hm => SameDepth.choice hm (fun t ht => SameDepth.turn (SameDepth.within (step_depth hb p t d ht)) fun u hu => hu ▸ hb _ u) fun _ ht => SameDepth.one ht
  | .repeats p c, m, d, hm => by
    have h1 : SameDepth d (after (Memory.within m.vars.length) (p.Step W below m)) := SameDepth.within (step_depth hb p m d hm)
    rintro o (h | ⟨t, h, h2⟩)
    · exact SameDepth.turn h1 (fun t ht => SameDepth.choice (Y := fun t o => o = .on t) ht (fun _ ht => SameDepth.one ht) fun u hu => hu ▸ hb _ u) o h
    · have : t.depth = d := h1 _ h
      exact (this ▸ hb _ t) o h2
  | .loop p, m, d, hm => SameDepth.turn (SameDepth.within (step_depth hb p m d hm)) fun u hu => hu ▸ hb _ u
  | .call .., m, d, hm => by
    rintro o (⟨_, rfl⟩ | ⟨_, h⟩)
    · exact hm
    · split at h
      · subst h; trivial
      split at h
      · rcases h with ⟨_, rfl⟩ | h
        · exact hm
        · exact SameDepth.during hm (fun t ht _ => SameDepth.answered fun
            | .ok _ => fun o ⟨_, _, h⟩ => SameDepth.returns ht o h
            | .error _ => SameDepth.one ht) o h
      · subst h; exact hm
  | .execute .., m, d, hm => by
    rintro o (⟨_, rfl⟩ | ⟨_, rfl⟩ | h)
    · exact hm
    · exact hm
    refine SameDepth.during hm (fun t ht M => SameDepth.answered fun r => ?_) o h
    match r with
    | .error _ => exact SameDepth.one ht
    | .ok (none, _) =>
      rintro o (rfl | rfl | h)
      · exact ht
      · exact ht
      · exact SameDepth.answered (SameDepth.assigned ht) o h
    | .ok (some s, vs) =>
      dsimp only
      split
      · exact SameDepth.one ht
      · exact SameDepth.one trivial
      · refine SameDepth.during ht fun u hu N => ?_
        split
        · exact SameDepth.answered fun r => by cases r <;> exact SameDepth.one hu
        split
        · exact SameDepth.answered (SameDepth.assigned hu)
        · exact SameDepth.one hu
      · split
        · exact SameDepth.returns ht
        · exact SameDepth.one ht

/-- 題名: スクリプトの終わりの、呼び出しの深さは、始まりと同じである

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `p` — 書かれたスクリプト
* `m` — 始まりの状態 -/
theorem run_depth (W : World) : ∀ (n : Nat) (p : Code) (m : Memory), SameDepth m.depth (p.Run W n m)
  | 0, p, m => step_depth (below := fun _ _ o => o = .going) (fun _ _ => SameDepth.one trivial) p m _ rfl
  | n + 1, p, m => step_depth (run_depth W n) p m _ rfl

end Flowtract.GoogleSql.Tree.Reference
