import Flowtract.GoogleSql.Tree.Script.ReferenceAges

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceRun — every written script has a run, and runs can be put together

About `Code.Run` alone, without any rewriting:

* `run_some` — however deep a script is followed, there is an outcome; so the meaning is never empty, and a statement about all runs is never true only because there is none.
* `run_deeper` — an outcome other than "still running" stays an outcome when the script is followed deeper.
* `ends_or_forever` — a script has a run that ends, or one that never does.
* `straight_ends` — a script without loops, calls and computed texts always ends.
* `seq_assoc`, `skip_seq`, `seq_skip` — the meaning of a sequence is put together from the meanings of its parts, in whatever way they are grouped.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

variable {W : World} {R R' : Outcome → Prop} {Q Q' : Memory → Outcome → Prop} {o : Outcome} {β : Type}

/-! ## There is always an outcome -/

theorem told_some (R : β → Prop) : ∃ r, told R r := (Classical.em (∃ b, R b)).elim (fun ⟨b, h⟩ => ⟨some b, h⟩) fun h => ⟨none, h⟩

theorem next_some {α : Type} {R : Answer α} {F : α → Answer β} (h : ∃ r, R r) (hF : ∀ v, ∃ r, F v r) : ∃ r, R.next F r := by
  obtain ⟨r, h⟩ := h
  match r with
  | some (.ok v) => obtain ⟨r, h2⟩ := hF v; exact ⟨r, _, h, h2⟩
  | some (.error e) => exact ⟨_, _, h, rfl⟩
  | none => exact ⟨_, _, h, rfl⟩

theorem all_some {α : Type} {R : α → Answer β} (h : ∀ a, ∃ r, R a r) (l : List α) : ∃ r, All R l r := by
  have pick : ∀ l : List α, ∃ xs, Each R l xs := by
    intro l
    induction l with
    | nil => exact ⟨[], trivial⟩
    | cons a l ih => obtain ⟨xs, h1⟩ := ih; obtain ⟨r, h2⟩ := h a; exact ⟨r :: xs, h2, h1⟩
  obtain ⟨xs, hx⟩ := pick l
  by_cases h1 : none ∈ xs
  · exact ⟨_, xs, hx, .inr (.inr ⟨h1, rfl⟩)⟩
  by_cases h2 : ∃ e, some (.error e) ∈ xs
  · obtain ⟨e, h2⟩ := h2; exact ⟨_, xs, hx, .inr (.inl ⟨e, h2, rfl⟩)⟩
  have h3 : ∃ vs : List β, xs = vs.map fun v => some (.ok v) := by
    clear hx
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨vs, h3⟩ := ih (fun h => h1 (List.mem_cons_of_mem _ h)) fun ⟨e, h⟩ => h2 ⟨e, List.mem_cons_of_mem _ h⟩
      match x, h1, h2 with
      | none, h1, _ => exact absurd List.mem_cons_self h1
      | some (.error e), _, h2 => exact absurd ⟨e, List.mem_cons_self⟩ h2
      | some (.ok v), _, _ => exact ⟨v :: vs, by rw [h3]; rfl⟩
  obtain ⟨vs, h3⟩ := h3
  exact ⟨_, xs, hx, .inl ⟨vs, h3, rfl⟩⟩

theorem answered_some {R : Option β → Prop} {Q : β → Outcome → Prop} (hR : ∃ r, R r) (h : ∀ b, ∃ o, Q b o) : ∃ o, answered R Q o := by
  obtain ⟨r, hr⟩ := hR
  cases r with
  | some b => obtain ⟨o, ho⟩ := h b; exact ⟨o, .inl ⟨b, hr, ho⟩⟩
  | none => exact ⟨_, .inr ⟨hr, rfl⟩⟩

theorem at_some (W : World) (m : Memory) : ∃ M, W.At m M := ⟨_, rfl⟩

theorem during_some {m : Memory} {Q : Memory → Meaning → Outcome → Prop} (h : ∀ m M, ∃ o, Q m M o) : ∃ o, W.During m Q o := by
  obtain ⟨M, hM⟩ := at_some W (m.at m.now)
  obtain ⟨o, ho⟩ := h _ M
  exact ⟨o, _, M, .at (Nat.le_refl _), hM, ho⟩

/-! ### The values -/

theorem coerced_some (M : Meaning) (k : Coercion) (t u : Ty) (v : Value) : ∃ r, Coerced M k t u v r := by
  cases k with
  | same => exact ⟨_, rfl⟩
  | cast => exact told_some _
  | never => exact ⟨_, rfl⟩
  | unlike => exact ⟨_, .inl rfl⟩
  | «open» => exact ⟨_, .inr (.inl rfl)⟩

theorem kept_some (u : Ty) (l : Core.Conv) (v : Value) : ∃ r, Kept u l v r := by
  unfold Kept
  split
  · exact ⟨_, .inl rfl⟩
  · exact ⟨_, rfl⟩

theorem converts_some (M : Meaning) (k : Coercion) (t u : Ty) (l : Core.Conv) (v : Value) : ∃ r, Converts M k t u l v r :=
  next_some (coerced_some M k t u v) fun w => (kept_some u l w).elim fun x h => ⟨_, x, h, rfl⟩

theorem given_some (M : Meaning) (m : Memory) (u : Ty) (l : Core.Conv) (e : Expr) : ∃ r, W.Given M m u l e r :=
  next_some (told_some _) fun _ => converts_some ..

theorem steps_some (M : Meaning) (m : Memory) : ∀ (cs : List Command) (st : State), ∃ r, W.Steps M m cs st r
  | [], _ => ⟨_, rfl⟩
  | _ :: cs, _ => next_some (told_some _) (steps_some M m cs)

theorem convert_some (M : Meaning) (ks : List (Ty × (Ty → Coercion))) (vs : List Value) (xs : List Var) : ∃ r, AllConvert M ks vs xs r := all_some (fun _ => converts_some ..) _

theorem fields_some (M : Meaning) (m : Memory) (ns : List String) (e : Expr) : ∃ r, W.Fields M m ns e r := next_some (told_some _) fun v => by
  cases h1 : fieldValues ns.length v <;> cases h2 : m.found ns
  case some.some vs xs => obtain ⟨r, h⟩ := convert_some M (fieldKinds e) vs xs; exact ⟨r, .inr h⟩
  all_goals exact ⟨_, .inr rfl⟩

theorem passing_self (m : Memory) : ∀ k : Nat, W.Passing m (List.replicate k m) m
  | 0 => rfl
  | k + 1 => ⟨.refl, passing_self m k⟩

theorem declared_some (ns : List String) (ms : List Memory) (t : Option Ty) (l : Core.Conv) (v : Option Expr) : ∃ r, W.Declared ns ms t l v r :=
  all_some (fun _ => match v with
    | none => ⟨_, _, .inl rfl, rfl⟩
    | some _ => (at_some W _).elim fun M hM => (given_some ..).elim fun r h => ⟨r, M, hM, h⟩) _

theorem held_some (m : Memory) (ns : List String) (vs : List Value) : ∃ r, Held m ns vs r := by
  cases h : m.found ns with
  | none => exact ⟨none, by simp only [Held, h]⟩
  | some xs =>
    simp only [Held, h]
    exact all_some (fun _ => (kept_some ..).elim fun x h => ⟨_, true, x, h, rfl⟩) _

theorem listed_some (M : Meaning) (m : Memory) : ∀ rows : Rows, ∃ r, W.Listed M m rows r
  | .query _ false => told_some _
  | .query _ true => next_some (told_some _) fun _ => ⟨_, rfl⟩

theorem outs_some (M : Meaning) (m t : Memory) (l : List (String × String)) : ∃ r, Outs M m t l r := by
  unfold Outs
  cases t.found (l.map (·.1)) <;> cases m.found (l.map (·.2))
  case some.some xs ys => exact all_some (fun _ => (converts_some ..).elim fun r h => ⟨r, true, h⟩) _
  all_goals exact ⟨_, rfl⟩

theorem passes_some (M : Meaning) (m : Memory) : ∀ a : Param × Argument, ∃ r, W.Passes M m a r
  | (p, .value e) => by
    simp only [World.Passes]
    cases p.gives with
    | true => exact ⟨_, rfl⟩
    | false => exact next_some (given_some ..) fun _ => ⟨_, rfl⟩
  | (p, .variable n) => by
    simp only [World.Passes]
    cases m.var? n with
    | none => exact ⟨_, rfl⟩
    | some y =>
      refine next_some ?_ fun _ => ⟨_, rfl⟩
      cases p.reads with
      | true => exact converts_some ..
      | false => exact ⟨_, _, .inl rfl, rfl⟩

theorem text_some (M : Meaning) (m : Memory) (e : Expr) (us : List (String × Expr)) : ∃ r, W.Text M m e us r :=
  next_some (all_some (fun _ => next_some (told_some _) fun _ => ⟨_, _, .inl rfl, rfl⟩) _) fun vs => by split <;> exact ⟨_, rfl⟩

theorem into_some (M : Meaning) (m f : Memory) (q : Stmt) (ns : List String) : ∃ r, W.Into M m f q ns r := next_some (told_some _) fun rows => by
  split
  · exact held_some ..
  · exact convert_some ..
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-! ### The forms -/

theorem andThen_some (h : ∃ o, R o) (hq : ∀ t, ∃ o, Q t o) : ∃ o, andThen R Q o := by
  obtain ⟨o, h⟩ := h
  cases o with
  | on t => obtain ⟨o, h2⟩ := hq t; exact ⟨o, .inl ⟨t, h, h2⟩⟩
  | _ => exact ⟨_, .inr ⟨h, trivial⟩⟩

theorem caught_some (h : ∃ o, R o) (hq : ∀ t, ∃ o, Q t o) : ∃ o, caught R Q o := by
  obtain ⟨o, h⟩ := h
  cases o with
  | failed t => obtain ⟨o, h2⟩ := hq t; exact ⟨o, .inl ⟨t, h, h2⟩⟩
  | _ => exact ⟨_, .inr ⟨h, nofun⟩⟩

theorem turn_some (h : ∃ o, R o) (hq : ∀ t, ∃ o, Q t o) : ∃ o, turn R Q o := by
  obtain ⟨o, h⟩ := h
  cases o with
  | on t => obtain ⟨o, h2⟩ := hq t; exact ⟨o, .inl ⟨t, .inl h, h2⟩⟩
  | again t => obtain ⟨o, h2⟩ := hq t; exact ⟨o, .inl ⟨t, .inr h, h2⟩⟩
  | broke t => exact ⟨_, .inr (.inl ⟨t, h, rfl⟩)⟩
  | _ => exact ⟨_, .inr (.inr ⟨h, trivial⟩)⟩

theorem after_some {f : Memory → Memory} (h : ∃ o, R o) : ∃ o, after f R o := h.elim fun o h => ⟨o.map f, o, h, rfl⟩

theorem withVar_some {x : Var} {m : Memory} (h : ∀ t, ∃ o, Q t o) : ∃ o, withVar Q x m o := after_some (h _)

theorem rounds_some {F : List Value → Memory → Outcome → Prop} (h : ∀ r t, ∃ o, F r t o) : ∀ (l : List (List Value)) (m : Memory), ∃ o, rounds F l m o
  | [], _ => ⟨_, rfl⟩
  | r :: rs, m => turn_some (h r m) (rounds_some h rs)

theorem choice_some {Y N : Memory → Outcome → Prop} {m : Memory} {e : Expr} (h : ∀ m, ∃ o, Y m o) (h' : ∀ m, ∃ o, N m o) : ∃ o, W.Choice m e Y N o :=
  during_some fun m M => answered_some ((told_some (W.Eval M m e)).elim fun r h => ⟨_, r, h, rfl⟩) fun
    | some true => h m
    | some false => h' m
    | none => ⟨_, rfl⟩

theorem bound_some {u : Ty} {v : Value} {K : Value → Outcome → Prop} {m : Memory} (h : ∀ w, ∃ o, K w o) : ∃ o, bound u v K m o :=
  (h v).elim fun o ho => ⟨o, .inl ⟨v, .inl rfl, ho⟩⟩

theorem made_some (checked : Prop) (known : Option Bool) (mode : CreateMode) (m t : Memory) : ∃ o, Made checked known mode m t o := by
  suffices h : ∃ o, Made False known mode m t o from h.imp fun o ho => .inr (ho.resolve_left fun h => h.1)
  cases mode with
  | new => cases known with
    | none => exact ⟨_, .inr (.inl ⟨nofun, rfl⟩)⟩
    | some b => cases b with
      | true => exact ⟨_, .inr (.inl ⟨nofun, rfl⟩)⟩
      | false => exact ⟨_, .inr (.inr ⟨nofun, rfl⟩)⟩
  | replace => exact ⟨_, .inr rfl⟩
  | keep => cases known with
    | none => exact ⟨_, .inr (.inl ⟨nofun, rfl⟩)⟩
    | some b => cases b with
      | true => exact ⟨_, .inr (.inl ⟨nofun, rfl⟩)⟩
      | false => exact ⟨_, .inr (.inr ⟨nofun, rfl⟩)⟩

theorem touched_self (ns : List String) (m : Memory) : Touched ns m m := ⟨m.vars, rfl, each_self (fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩) _⟩

theorem assigned_some {m : Memory} {ns : List String} : ∀ r, ∃ o, Assigned m ns r o
  | .ok _ => ⟨_, rfl⟩
  | .error _ => ⟨_, m, touched_self ns m, rfl⟩

theorem returns_some {own : Bool} {m : Memory} {l : List (String × String)} (h : ∃ o, R o) : ∃ o, W.Returns own m l R o := by
  obtain ⟨o, h⟩ := h
  have go : ∀ t, R (.on t) ∨ R (.returned t) → ∃ o, W.Returns own m l R o := fun t h =>
    (during_some (W := W) (m := t) fun t M => answered_some (outs_some M (m.back true true t) t l) (assigned_some (m := m.back true true t) (ns := l.map (·.2)))).elim
      fun o h2 => ⟨o, true, true, .inr rfl, .inl ⟨t, t, h, .inl rfl, h2⟩⟩
  cases o with
  | on t => exact go t (.inl h)
  | returned t => exact go t (.inr h)
  | failed t => exact ⟨_, true, true, .inr rfl, .inr (.inr (.inr (.inl ⟨t, t, h, .inl rfl, rfl⟩)))⟩
  | broke t => exact ⟨_, true, true, .inr rfl, .inr (.inr (.inr (.inr (.inl ⟨t, .inl h, rfl⟩))))⟩
  | again t => exact ⟨_, true, true, .inr rfl, .inr (.inr (.inr (.inr (.inl ⟨t, .inr h, rfl⟩))))⟩
  | unknown => exact ⟨_, true, true, .inr rfl, .inr (.inr (.inr (.inr (.inr ⟨h, trivial⟩))))⟩
  | going => exact ⟨_, true, true, .inr rfl, .inr (.inr (.inr (.inr (.inr ⟨h, trivial⟩))))⟩

theorem calls_some {below : Code → Memory → Outcome → Prop} (hb : ∀ p m, ∃ o, below p m o) (m : Memory) (n : String) (as : List Argument) :
    ∃ o, W.Calls below m n as o := by
  by_cases hd : m.depth < depthLimit
  · unfold World.Calls
    cases hp : m.procs.lookup n with
    | none => exact ⟨_, .inr ⟨hd, rfl⟩⟩
    | some p =>
      by_cases hl : p.params.length = as.length ∧ ((givesBack p.params as).map (·.2)).Nodup
      · simp only [ite_eq_left hl]
        obtain ⟨o, ho⟩ := during_some (W := W) (m := m) fun m M => answered_some (all_some (passes_some (W := W) M m) (p.params.zip as)) (Q := fun r o => match r with
          | .ok vs => ∃ z, (z = m.zone ∨ z = none) ∧ W.Returns true m (givesBack p.params as) (below p.body { m.enter vs with zone := z, depth := m.depth + 1 }) o
          | .error _ => o = .failed m) fun
            | .ok _ => (returns_some (hb _ _)).elim fun o h => ⟨o, m.zone, .inl rfl, h⟩
            | .error _ => ⟨_, rfl⟩
        exact ⟨o, .inr ⟨hd, .inr ho⟩⟩
      · simp only [ite_eq_right hl]; exact ⟨_, .inr ⟨hd, rfl⟩⟩
  · exact ⟨_, .inl ⟨by omega, rfl⟩⟩

theorem executes_some {below : Code → Memory → Outcome → Prop} (hb : ∀ p m, ∃ o, below p m o) (m : Memory) (e : Expr) (ns : List String)
    (us : List (String × Expr)) : ∃ o, W.Executes below m e ns us o := by
  have key := during_some (W := W) (m := m) fun m M => answered_some (text_some (W := W) M m e us) (Q := fun r o => match r with
    | .error _ => o = .failed m
    | .ok (none, _) => o = .failed m ∨ o = .on m ∨ answered (Held m ns (ns.map fun _ => none)) (Assigned m ns) o
    | .ok (some s, vs) => match W.read (m.enter vs) s with
      | .refused => o = .failed m
      | .unknown => o = .unknown
      | .query q => W.During m (fun m N => if ns.length = 0 then answered (told (W.Query N (m.enter vs) q)) fun r o => o = match r with
            | .ok _ => .on m
            | .error _ => .failed m
          else if ns.length = q.output.length then answered (W.Into N m (m.enter vs) q ns) (Assigned m ns)
          else fun o => o = .failed m) o
      | .other p => if ns.length = 0 then W.Returns false m [] (below p (m.enter vs)) o else o = .failed m) fun r => by
    match r with
    | .error _ => exact ⟨_, rfl⟩
    | .ok (none, _) => exact ⟨_, .inl rfl⟩
    | .ok (some s, vs) =>
      dsimp only
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · refine during_some fun m N => ?_
        split
        · exact answered_some (told_some _) fun _ => ⟨_, rfl⟩
        · split
          · exact answered_some (into_some ..) assigned_some
          · exact ⟨_, rfl⟩
      · split
        · exact returns_some (hb _ _)
        · exact ⟨_, rfl⟩
  exact key.elim fun o h => ⟨o, .inr (.inr h)⟩

theorem step_some {below : Code → Memory → Outcome → Prop} (hb : ∀ p m, ∃ o, below p m o) : ∀ (p : Code) (m : Memory), ∃ o, p.Step W below m o
  | .skip, _ | .raise _, _ | .leave, _ | .next, _ | .return, _ | .commit, _ => ⟨_, rfl⟩
  | .seq p q, m => andThen_some (step_some hb p m) (step_some hb q)
  | .tables cs, m => by
    by_cases h : m.saved.isSome = true ∧ cs.any (fun c => c.barred == some true) = true
    · refine ⟨_, .inl ⟨h.1, ?_, rfl⟩⟩
      obtain ⟨c, h1, h2⟩ := List.any_eq_true.1 h.2
      exact List.any_eq_true.2 ⟨c, h1, by rw [beq_iff_eq.1 h2]; rfl⟩
    · obtain ⟨o, ho⟩ := during_some (W := W) (m := m) (Q := fun m M => answered (W.Steps M m cs m.tables) fun r o => o = wrote m r) fun m M =>
        answered_some (steps_some M m cs m.tables) fun _ => ⟨_, rfl⟩
      exact ⟨o, .inr ⟨h, ho⟩⟩
  | .function n mode temp d, m => by
    by_cases h : temp = false ∧ m.saved.isSome = true
    · exact ⟨_, by simp only [Code.Step]; rw [ite_eq_left h]⟩
    · obtain ⟨o, ho⟩ := made_some ((temp = false ∨ mode ≠ .new ∨ d.body.mentions ≠ [] ∨ ¬ d.body.Meets (.known m.funs)) ∧ W.refuses m (.function n d)) (if (m.funs.lookup n).isSome then some true else if temp then some false else none) mode m { m with funs := (n, d) :: m.funs }
      exact ⟨o, by simp only [Code.Step]; rw [ite_eq_right h]; exact ho⟩
  | .procedure .., m => by
    simp only [Code.Step]
    split
    · exact ⟨_, rfl⟩
    · exact made_some ..
  | .alter n before as, m => by
    obtain ⟨o, ho⟩ := during_some (W := W) (m := m) (Q := fun m M => answered (told (Altered (m.meaning M) (W.before m.tables M) n before as m.tables)) fun r o => o = wrote m r) fun m M =>
      answered_some (told_some _) fun _ => ⟨_, rfl⟩
    exact ⟨o, .inr ho⟩
  | .passed .., _ => ⟨_, .inr rfl⟩
  | .declare ns t l v, m => by
    simp only [Code.Step]
    split
    · exact ⟨_, rfl⟩
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨o, h⟩ := answered_some (declared_some (W := W) ns (List.replicate ns.length m) t l v) (Q := fun r o => match r with
        | .ok vs => o = .on (m.declare ((t.or (v.map (·.type))).getD default) l (ns.zip vs))
        | .error _ => o = .failed m) fun
        | .ok _ => ⟨_, rfl⟩
        | .error _ => ⟨_, rfl⟩
      exact ⟨o, _, _, List.length_replicate, passing_self _ _, h⟩
  | .set n e, m => by
    simp only [Code.Step]
    split
    · exact ⟨_, rfl⟩
    · exact during_some fun _ M => answered_some (given_some ..) fun _ => assigned_some _
  | .fields ns e, m => by
    simp only [Code.Step]
    split
    · exact during_some fun _ M => answered_some (fields_some ..) assigned_some
    · exact ⟨_, rfl⟩
  | .ifs _ p q, m => choice_some (step_some hb p) (step_some hb q)
  | .hold _ _ p, m => during_some fun _ _ => answered_some (told_some _) fun
      | .ok _ => bound_some fun _ => withVar_some (step_some hb p)
      | .error _ => ⟨_, rfl⟩
  | .block p, m => after_some (step_some hb p m)
  | .guarded p h, m => after_some (caught_some (after_some (step_some hb p m)) (step_some hb h))
  | .whilst _ p, m => choice_some (fun m => turn_some (after_some (step_some hb p m)) (hb _)) fun _ => ⟨_, rfl⟩
  | .repeats p c, m =>
    have ⟨o, h⟩ := turn_some (after_some (f := Memory.within m.vars.length) (step_some hb p m)) (Q := fun t => W.Choice t c (fun t o => o = .on t) (below (.repeats p c)))
      fun t => choice_some (fun _ => ⟨_, rfl⟩) (hb _)
    ⟨o, .inl h⟩
  | .loop p, m => turn_some (after_some (step_some hb p m)) (hb _)
  | .each n rows p, m => by
    obtain ⟨o, h⟩ := during_some (W := W) (m := m) (Q := fun m M => answered (W.Listed M m rows) fun r o => match r with
      | .ok l => rounds (fun vs t => bound (.struct rows.fields) (some (.struct vs))
          (fun w => withVar (fun u => Code.Step W below p u) { name := n, type := .struct rows.fields, value := w } t) t) l m o
      | .error _ => o = .failed m) fun m M => answered_some (listed_some M m rows) fun
        | .ok l => rounds_some (fun _ _ => bound_some fun _ => withVar_some (step_some hb p)) l m
        | .error _ => ⟨_, rfl⟩
    exact ⟨o, .inr h⟩
  | .call n as, m => calls_some hb m n as
  | .execute e ns us, m => executes_some hb m e ns us
  | .outside n e as ts ns, m => by
    have spoilt : ∀ m, ∃ o, Spoilt m ts ns o := fun m => ⟨_, [], m, touched_self ns m, rfl⟩
    have worded : ∀ M m, ∃ r, W.Worded M m e r := fun M m => match e with
      | none => ⟨_, rfl⟩
      | some _ => next_some (told_some _) fun _ => ⟨_, rfl⟩
    exact (during_some (W := W) (m := m) fun m M => answered_some (worded M m) fun
      | .error _ => ⟨_, rfl⟩
      | .ok false => ⟨_, .inl rfl⟩
      | .ok true => answered_some (all_some (fun _ => told_some _) _) fun
      | .error _ => ⟨_, rfl⟩
      | .ok _ => answered_some (told_some _) fun
        | .ok x => answered_some (held_some m ns x.2) fun
          | .ok _ => ⟨_, rfl⟩
          | .error _ => spoilt m
        | .error _ => spoilt m).elim fun o h => ⟨o, .inr h⟩
  | .start, m => by
    show ∃ o, W.Started m o
    unfold World.Started
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, m, .refl, rfl⟩
  | .rollback, m => by
    show ∃ o, RolledBack m o
    unfold RolledBack
    split
    · exact ⟨_, rfl⟩
    · have h : ∀ l : List Var, ∀ x, Undone l x x := fun _ _ => ⟨rfl, rfl, rfl, .inl rfl⟩
      exact ⟨_, _, _, _, _, each_self (h _) _, each_self (fun _ => each_self (h _) _) _, .inl rfl, .inl rfl, rfl⟩
  | .zone _, m => during_some fun _ _ => answered_some (told_some _) fun
      | .ok v => (Classical.em (W.isZone v)).elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩
      | .error _ => ⟨_, rfl⟩

/-- 題名: 書かれたどのスクリプトにも、どこまで追っても、許される終わり方がある

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `p` — 書かれたスクリプト
* `m` — 始まりの状態 -/
theorem run_some (W : World) : ∀ (n : Nat) (p : Code) (m : Memory), ∃ o, p.Run W n m o
  | 0, p, m => step_some (below := fun _ _ o => o = .going) (fun _ _ => ⟨_, rfl⟩) p m
  | n + 1, p, m => step_some (run_some W n) p m

/-- 題名: 書かれたどのスクリプトにも、終わる実行か、いつまでも終わらない実行がある

変数:
* `W` — スクリプトの周り
* `p` — 書かれたスクリプト
* `m` — 始まりの状態 -/
theorem ends_or_forever (W : World) (p : Code) (m : Memory) : (∃ r, p.Ends W m r) ∨ p.Forever W m := by
  by_cases h : p.Forever W m
  · exact .inr h
  · obtain ⟨n, h⟩ := Classical.not_forall.1 h
    obtain ⟨o, ho⟩ := run_some W n p m
    cases o with
    | going => exact absurd ho h
    | on m | failed m | returned m => exact .inl ⟨_, n, _, ho, m.settled, .refl, rfl⟩
    | _ => exact .inl ⟨_, n, _, ho, rfl⟩

/-! ## Following a script deeper -/

/-- 意味: `R` の終わり方のうち、まだ終わっていないもののほかは、どれも `R'` にもあること。 -/
def Within (R R' : Outcome → Prop) : Prop := ∀ o, o ≠ .going → R o → R' o

theorem Within.refl : Within R R := fun _ _ h => h

theorem Within.answered {S : Option β → Prop} {Q Q' : β → Outcome → Prop} (h : ∀ b, Within (Q b) (Q' b)) : Within (answered S Q) (answered S Q') :=
  fun o ho => Or.imp_left fun ⟨b, hb, hq⟩ => ⟨b, hb, h b o ho hq⟩

theorem Within.during {m : Memory} {Q Q' : Memory → Meaning → Outcome → Prop} (h : ∀ m M, Within (Q m M) (Q' m M)) : Within (W.During m Q) (W.During m Q') :=
  fun o ho ⟨s, M, hs, hM, hq⟩ => ⟨s, M, hs, hM, h _ M o ho hq⟩

theorem Within.bound {u : Ty} {v : Value} {K K' : Value → Outcome → Prop} {m : Memory} (h : ∀ w, Within (K w) (K' w)) : Within (bound u v K m) (bound u v K' m) :=
  fun o ho => Or.imp_left fun ⟨w, hw, hq⟩ => ⟨w, hw, h w o ho hq⟩

theorem Within.andThen (h : Within R R') (hq : ∀ t, Within (Q t) (Q' t)) : Within (andThen R Q) (andThen R' Q') := fun o ho =>
  Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h _ nofun h1, hq t o ho h2⟩) fun ⟨h1, h2⟩ => ⟨h o ho h1, h2⟩

theorem Within.caught (h : Within R R') (hq : ∀ t, Within (Q t) (Q' t)) : Within (caught R Q) (caught R' Q') := fun o ho =>
  Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h _ nofun h1, hq t o ho h2⟩) fun ⟨h1, h2⟩ => ⟨h o ho h1, h2⟩

theorem Within.turn (h : Within R R') (hq : ∀ t, Within (Q t) (Q' t)) : Within (turn R Q) (turn R' Q') := fun o ho =>
  Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1.imp (h _ nofun) (h _ nofun), hq t o ho h2⟩) (Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h _ nofun h1, h2⟩) fun ⟨h1, h2⟩ => ⟨h o ho h1, h2⟩)

theorem Within.after {f : Memory → Memory} (h : Within R R') : Within (after f R) (after f R') := by
  rintro _ ho ⟨x, hx, rfl⟩
  exact ⟨x, h x (by rintro rfl; exact ho rfl) hx, rfl⟩

theorem Within.rounds {F F' : List Value → Memory → Outcome → Prop} (h : ∀ r t, Within (F r t) (F' r t)) : ∀ (l : List (List Value)) (m : Memory),
    Within (rounds F l m) (rounds F' l m)
  | [], _ => .refl
  | r :: rs, m => .turn (h r m) (Within.rounds h rs)

theorem Within.choice {m : Memory} {e : Expr} {Y Y' N N' : Memory → Outcome → Prop} (h : ∀ m, Within (Y m) (Y' m)) (h' : ∀ m, Within (N m) (N' m)) : Within (W.Choice m e Y N) (W.Choice m e Y' N') :=
  .during fun m _ => .answered fun
    | some true => h m
    | some false => h' m
    | none => .refl

theorem Within.returns {own : Bool} {m : Memory} {l : List (String × String)} (h : Within R R') : Within (W.Returns own m l R) (W.Returns own m l R') := by
  have h1 : ∀ t, R (.on t) ∨ R (.returned t) → R' (.on t) ∨ R' (.returned t) := fun _ => Or.imp (h _ nofun) (h _ nofun)
  rintro o ho ⟨k, z, hz, ⟨t, t', h2, h3⟩ | ⟨t, t', h2, h3⟩ | ⟨t, h2, h3⟩ | ⟨t, t', h2, h3⟩ | ⟨t, h2, h3⟩ | ⟨h2, h3⟩⟩
  · exact ⟨k, z, hz, .inl ⟨t, t', h1 t h2, h3⟩⟩
  · exact ⟨k, z, hz, .inr (.inl ⟨t, t', h1 t h2, h3⟩)⟩
  · exact ⟨k, z, hz, .inr (.inr (.inl ⟨t, h _ nofun h2, h3⟩))⟩
  · exact ⟨k, z, hz, .inr (.inr (.inr (.inl ⟨t, t', h _ nofun h2, h3⟩)))⟩
  · exact ⟨k, z, hz, .inr (.inr (.inr (.inr (.inl ⟨t, h2.imp (h _ nofun) (h _ nofun), h3⟩))))⟩
  · exact ⟨k, z, hz, .inr (.inr (.inr (.inr (.inr ⟨h o ho h2, h3⟩))))⟩

theorem step_within {B B' : Code → Memory → Outcome → Prop} (hb : ∀ p m, Within (B p m) (B' p m)) : ∀ (p : Code) (m : Memory), Within (p.Step W B m) (p.Step W B' m)
  | .skip, _ | .function .., _ | .raise _, _ | .leave, _ | .next, _ | .return, _ | .procedure .., _ | .commit, _ | .tables _, _ | .declare .., _ | .set .., _
  | .fields .., _ | .outside .., _ | .start, _ | .rollback, _ | .zone _, _ | .alter .., _ | .passed .., _ => .refl
  | .seq p q, m => .andThen (step_within hb p m) (step_within hb q)
  | .ifs _ p q, m => .choice (step_within hb p) (step_within hb q)
  | .hold _ _ p, m => .during fun _ _ => .answered fun
      | .ok _ => .bound fun _ => .after (step_within hb p _)
      | .error _ => .refl
  | .block p, m => .after (step_within hb p m)
  | .guarded p h, m => .after (.caught (.after (step_within hb p m)) (step_within hb h))
  | .whilst _ p, m => .choice (fun m => .turn (.after (step_within hb p m)) (hb _)) fun _ => .refl
  | .repeats p c, m => fun o ho => Or.imp (Within.turn (.after (step_within hb p m)) (fun t => .choice (fun _ => .refl) (hb _)) o ho)
      fun ⟨t, h1, h2⟩ => ⟨t, Within.after (step_within hb p m) _ nofun h1, hb _ t o ho h2⟩
  | .loop p, m => .turn (.after (step_within hb p m)) (hb _)
  | .each _ _ p, m => fun o ho => Or.imp_right (Within.during (fun m _ => .answered fun
      | .ok l => .rounds (fun _ _ => .bound fun _ => .after (step_within hb p _)) l m
      | .error _ => .refl) o ho)
  | .call n as, m => fun o ho => Or.imp_right fun ⟨h1, h2⟩ => ⟨h1, by
      split at h2
      · exact h2
      · split at h2
        · rename_i p _ hl
          simp only [ite_eq_left hl]
          refine h2.imp_right (Within.during (fun _ M => .answered fun r => ?_) o ho)
          cases r with
          | ok vs => exact fun o ho ⟨z, h3, h4⟩ => ⟨z, h3, Within.returns (hb _ _) o ho h4⟩
          | error e => exact .refl
        · rename_i hl; simp only [ite_eq_right hl]; exact h2⟩
  | .execute e ns us, m => fun o ho => Or.imp_right (Or.imp_right (Within.during (fun _ _ => .answered fun r => by
      match r with
      | .error _ => exact .refl
      | .ok (none, _) => exact .refl
      | .ok (some s, vs) =>
        dsimp only
        split
        · exact .refl
        · exact .refl
        · exact .refl
        · split
          · exact .returns (hb _ _)
          · exact .refl) o ho))

theorem run_within (W : World) : ∀ (n : Nat) (p : Code) (m : Memory), Within (p.Run W n m) (p.Run W (n + 1) m)
  | 0, p, m => step_within (fun _ _ _ ho h => absurd h ho) p m
  | n + 1, p, m => step_within (run_within W n) p m

/-- 題名: スクリプトをもっと深く追っても、終わった実行は、そのまま許される

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `k` — もっと深く追う分
* `p` — 書かれたスクリプト
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem run_deeper {n : Nat} (k : Nat) {p : Code} {m : Memory} (h : p.Run W n m o) (ho : o ≠ .going) : p.Run W (n + k) m o := by
  induction k with
  | zero => exact h
  | succ k ih => exact run_within W _ p m o ho ih

/-! ## Scripts that always end -/

/-- 意味: 繰り返しの回数を実行しないと分からない繰り返しも、呼び出しも、計算した文字列も無いこと。FOR はあってもよい。 -/
def Code.straight : Code → Bool
  | .seq p q | .ifs _ p q | .guarded p q => p.straight && q.straight
  | .hold _ _ p | .block p | .each _ _ p => p.straight
  | .whilst .. | .repeats .. | .loop _ | .call .. | .execute .. => false
  | _ => true

/-- 意味: まだ終わっていないものが、`R` の終わり方に無いこと。 -/
def Ended (R : Outcome → Prop) : Prop := ¬ R .going

theorem ended_answered {S : Option β → Prop} {Q : β → Outcome → Prop} (h : ∀ b, Ended (Q b)) : Ended (answered S Q) := by
  rintro (⟨b, _, hq⟩ | ⟨_, e⟩)
  · exact h b hq
  · cases e

theorem ended_during {m : Memory} {Q : Memory → Meaning → Outcome → Prop} (h : ∀ m M, Ended (Q m M)) : Ended (W.During m Q) := fun ⟨_, M, _, _, hq⟩ => h _ M hq

theorem ended_bound {u : Ty} {v : Value} {K : Value → Outcome → Prop} {m : Memory} (h : ∀ w, Ended (K w)) : Ended (bound u v K m) := by
  rintro (⟨w, _, hq⟩ | ⟨_, _, e⟩)
  · exact h w hq
  · cases e

theorem ended_made {checked : Prop} {known : Option Bool} {mode : CreateMode} {m t : Memory} : Ended (Made checked known mode m t) := by
  cases mode with
  | replace => rintro (⟨_, e⟩ | e) <;> cases e
  | _ => rintro (⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩) <;> cases e

theorem ended_spoilt {m : Memory} {ts ns : List String} : Ended (Spoilt m ts ns) := by rintro ⟨_, _, _, e⟩; cases e

theorem ended_after {f : Memory → Memory} (h : Ended R) : Ended (after f R) := by
  rintro ⟨x, hx, e⟩
  cases x <;> cases e
  exact h hx

theorem ended_rounds {F : List Value → Memory → Outcome → Prop} (h : ∀ r t, Ended (F r t)) : ∀ (l : List (List Value)) (m : Memory), Ended (rounds F l m)
  | [], _ => nofun
  | r :: rs, m => by
    rintro (⟨t, _, h2⟩ | ⟨_, _, e⟩ | ⟨h1, _⟩)
    · exact ended_rounds h rs t h2
    · cases e
    · exact h r m h1

theorem ended_assigned {m : Memory} {ns : List String} : ∀ r, Ended (Assigned m ns r)
  | .ok _ => nofun
  | .error _ => by rintro ⟨_, _, e⟩; cases e

theorem step_ended {below : Code → Memory → Outcome → Prop} : ∀ (p : Code), p.straight = true → ∀ m : Memory, Ended (p.Step W below m)
  | .skip, _, _ | .raise _, _, _ | .leave, _, _ | .next, _, _ | .return, _, _ => nofun
  | .function _ _ temp _, _, m => by
    simp only [Ended, Code.Step]
    split
    · nofun
    · exact ended_made
  | .procedure .., _, m => by
    simp only [Ended, Code.Step]
    split
    · nofun
    · exact ended_made
  | .commit, _, m => by simp only [Ended, Code.Step]; split <;> nofun
  | .alter .., _, _ => by
    rintro (⟨_, e⟩ | h)
    · cases e
    · exact ended_during (fun _ _ => ended_answered fun r => by cases r <;> nofun) h
  | .passed .., _, _ => by rintro (⟨_, e⟩ | e) <;> cases e
  | .tables _, _, _ => by
    rintro (⟨_, _, e⟩ | ⟨_, h⟩)
    · cases e
    · exact ended_during (fun _ _ => ended_answered fun r h => by cases r <;> cases h) h
  | .declare .., _, m => by
    simp only [Ended, Code.Step]
    split
    · nofun
    split
    · nofun
    · rintro ⟨_, _, _, _, h⟩
      exact ended_answered (fun r h => by cases r <;> cases h) h
  | .set .., _, m => by
    simp only [Ended, Code.Step]
    split
    · nofun
    · exact ended_during fun _ _ => ended_answered fun _ => ended_assigned _
  | .fields .., _, m => by
    simp only [Ended, Code.Step]
    split
    · exact ended_during fun _ _ => ended_answered ended_assigned
    · nofun
  | .outside .., _, _ => by
    rintro (⟨_, e⟩ | h)
    · cases e
    · exact ended_during (fun _ _ => ended_answered fun
        | .error _ => nofun
        | .ok false => by
          rintro (e | e | h)
          · cases e
          · cases e
          · exact ended_answered ended_assigned h
        | .ok true => ended_answered fun
        | .error _ => nofun
        | .ok _ => ended_answered fun
          | .ok _ => ended_answered fun
            | .ok _ => nofun
            | .error _ => ended_spoilt
          | .error _ => ended_spoilt) h
  | .start, _, m => by
    show ¬ W.Started m .going
    unfold World.Started
    split
    · nofun
    · rintro ⟨_, _, e⟩; cases e
  | .rollback, _, m => by
    show ¬ RolledBack m .going
    unfold RolledBack
    split
    · nofun
    · rintro ⟨_, _, _, _, _, _, _, _, e⟩; cases e
  | .zone _, _, _ => ended_during fun _ _ => ended_answered fun
      | .ok _ => by rintro (⟨_, e⟩ | ⟨_, e⟩) <;> cases e
      | .error _ => nofun
  | .seq p q, h, m => by
    simp only [Code.straight, Bool.and_eq_true] at h
    rintro (⟨t, _, h2⟩ | ⟨h1, _⟩)
    · exact step_ended q h.2 t h2
    · exact step_ended p h.1 m h1
  | .ifs _ p q, h, m => by
    simp only [Code.straight, Bool.and_eq_true] at h
    show Ended (W.Choice m _ (Code.Step W below p) (Code.Step W below q))
    refine ended_during fun m _ => ended_answered fun b => ?_
    match b with
    | some true => exact step_ended p h.1 m
    | some false => exact step_ended q h.2 m
    | none => nofun
  | .hold _ _ p, h, m => ended_during fun _ _ => ended_answered fun
      | .ok _ => ended_bound fun _ => ended_after (step_ended p h _)
      | .error _ => nofun
  | .block p, h, m => ended_after (step_ended p h m)
  | .guarded p q, h, m => by
    simp only [Code.straight, Bool.and_eq_true] at h
    refine ended_after ?_
    rintro (⟨t, _, h2⟩ | ⟨h1, _⟩)
    · exact step_ended q h.2 t h2
    · exact ended_after (step_ended p h.1 m) h1
  | .each _ _ p, h, m => by
    rintro (⟨_, e⟩ | h1)
    · cases e
    · refine ended_during (fun m _ => ended_answered fun r => ?_) h1
      cases r with
      | ok l => exact ended_rounds (fun _ _ => ended_bound fun _ => ended_after (step_ended p h _)) l m
      | error _ => nofun

/-- 題名: WHILE、REPEAT、LOOP、CALL、EXECUTE IMMEDIATE の無いスクリプトには、終わらない実行が無い

変数:
* `W` — スクリプトの周り
* `p` — 書かれたスクリプト
* `m` — 始まりの状態 -/
theorem straight_ends (W : World) {p : Code} (h : p.straight = true) (m : Memory) : ¬ p.Forever W m := fun hf => step_ended p h m (hf 0)

/-! ## Putting scripts together -/

theorem run_step (W : World) (n : Nat) : ∃ below, ∀ p, Code.Run W n p = p.Step W below := by
  cases n with
  | zero => exact ⟨_, fun _ => rfl⟩
  | succ n => exact ⟨_, fun _ => rfl⟩

/-- 題名: 2 つの部分を続けたスクリプトの終わり方は、前の部分が普通に終わればその状態からの後の部分の終わり方、そうでなければ前の部分の終わり方である

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `p` — 前の部分
* `q` — 後の部分
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem run_seq {n : Nat} {p q : Code} {m : Memory} : (Code.seq p q).Run W n m o ↔ (∃ t, p.Run W n m (.on t) ∧ q.Run W n t o) ∨ (p.Run W n m o ∧ o.stops) := by
  cases n <;> exact Iff.rfl

theorem skip_seq {n : Nat} {p : Code} {m : Memory} : (Code.seq .skip p).Run W n m o ↔ p.Run W n m o := by
  have hs : ∀ x, Code.skip.Run W n m x ↔ x = .on m := by cases n <;> exact fun _ => Iff.rfl
  rw [run_seq]
  constructor
  · rintro (⟨t, h1, h2⟩ | ⟨h1, h2⟩)
    · cases (hs _).1 h1; exact h2
    · cases (hs _).1 h1; exact h2.elim
  · exact fun h => .inl ⟨m, (hs _).2 rfl, h⟩

theorem seq_skip {n : Nat} {p : Code} {m : Memory} : (Code.seq p .skip).Run W n m o ↔ p.Run W n m o := by
  have hs : ∀ t x, Code.skip.Run W n t x ↔ x = .on t := by cases n <;> exact fun _ _ => Iff.rfl
  rw [run_seq]
  constructor
  · rintro (⟨t, h1, h2⟩ | ⟨h1, _⟩)
    · cases (hs _ _).1 h2; exact h1
    · exact h1
  · intro h
    cases o with
    | on t => exact .inl ⟨t, h, (hs _ _).2 rfl⟩
    | _ => exact .inr ⟨h, trivial⟩

/-- 題名: 文の並びの意味は、どこで区切っても同じである

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `p` — 前の部分
* `q` — 中の部分
* `r` — 後の部分
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem seq_assoc {n : Nat} {p q r : Code} {m : Memory} : (Code.seq (.seq p q) r).Run W n m o ↔ (Code.seq p (.seq q r)).Run W n m o := by
  simp only [run_seq]
  constructor
  · rintro (⟨t, ⟨u, h1, h2⟩ | ⟨_, h2⟩, h3⟩ | ⟨⟨u, h1, h2⟩ | ⟨h1, _⟩, h3⟩)
    · exact .inl ⟨u, h1, .inl ⟨t, h2, h3⟩⟩
    · exact h2.elim
    · exact .inl ⟨u, h1, .inr ⟨h2, h3⟩⟩
    · exact .inr ⟨h1, h3⟩
  · rintro (⟨u, h1, ⟨t, h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨t, .inl ⟨u, h1, h2⟩, h3⟩
    · exact .inr ⟨.inl ⟨u, h1, h2⟩, h3⟩
    · exact .inr ⟨.inr ⟨h1, h2⟩, h2⟩

end Flowtract.GoogleSql.Tree.Reference
