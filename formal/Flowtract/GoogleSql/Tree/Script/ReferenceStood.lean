import Flowtract.GoogleSql.Tree.Script.ReferenceRun

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceStood — which statement of a script stood at which time

`Code.Run` says how a script can end. What a person confirms about a run — that an input was there, that an external call kept its contract — is said of the moments at which its statements stood, and for that a run has to
say which these were. `Code.Walk` is `Code.Run` with this record: the same rules, and for every statement, condition and value that was computed its place in the script and the number of its time.

**It is no second meaning.** `walk_run`: a script can end in a way exactly if some walk through it ends in that way. So a rule that is changed in one of the two and not in the other makes this file fail.

A place is a list of numbers, read from the outside. Which part of a statement a number names is said at `Code.StepWalk`. A round of a loop has a place of its own, and so has a statement in the body of a procedure for every call.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

/-- 意味: スクリプトの中の場所。外側から順に、何番目の部分かを並べたもの。繰り返しの回ごとに違う。 -/
abbrev Place := List Nat

/-- 意味: 行った文、条件、値の計算の、場所と、時刻の番号。行った順に並ぶ。 -/
abbrev Trail := List (Place × Nat)

/-- 意味: 終わり方と、そこまでに行ったもの。 -/
abbrev Walks := Outcome → Trail → Prop

/-- 意味: 何も行わずに `Q` のように終わること。 -/
def idle (Q : Outcome → Prop) : Walks := fun o l => Q o ∧ l = []

/-- 意味: `World.During` と同じ。場所 `π` のものが、選んだ時刻に行われる。 -/
def World.DuringAt (W : World) (π : Place) (m : Memory) (Q : Memory → Meaning → Walks) : Walks := fun o l => ∃ m' M l', W.Ages m m' ∧ W.At m' M ∧ Q m' M o l' ∧ l = (π, m'.now) :: l'

/-- 意味: `answered` と同じ。 -/
def answeredBy {β : Type} (R : Option β → Prop) (Q : β → Walks) : Walks := fun o l => (∃ b, R (some b) ∧ Q b o l) ∨ (R none ∧ o = .unknown ∧ l = [])

/-- 意味: `World.Choice` と同じ。条件を、場所 `π` で計算する。 -/
def World.ChoiceAt (W : World) (π : Place) (m : Memory) (e : Expr) (Y N : Memory → Walks) : Walks := W.DuringAt π m fun m M => answeredBy (W.Test M m e) fun b => match b with
  | some true => Y m
  | some false => N m
  | none => idle fun o => o = .failed m

/-- 意味: `bound` と同じ。 -/
def boundBy (u : Ty) (v : Value) (K : Value → Walks) (m : Memory) : Walks := fun o l => (∃ w, Stored u v (.ok w) ∧ K w o l) ∨ ∃ e, Stored u v (.error e) ∧ o = .failed m ∧ l = []

/-- 意味: `andThen` と同じ。 -/
def andThenBy (R : Walks) (Q : Memory → Walks) : Walks := fun o l => (∃ t l₁ l₂, R (.on t) l₁ ∧ Q t o l₂ ∧ l = l₁ ++ l₂) ∨ (R o l ∧ o.stops)

/-- 意味: `caught` と同じ。 -/
def caughtBy (R : Walks) (H : Memory → Walks) : Walks := fun o l => (∃ t l₁ l₂, R (.failed t) l₁ ∧ H t o l₂ ∧ l = l₁ ++ l₂) ∨ (R o l ∧ ∀ t, o ≠ .failed t)

/-- 意味: `turn` と同じ。 -/
def turnBy (R : Walks) (Q : Memory → Walks) : Walks := fun o l =>
  (∃ t l₁ l₂, (R (.on t) l₁ ∨ R (.again t) l₁) ∧ Q t o l₂ ∧ l = l₁ ++ l₂) ∨ (∃ t, R (.broke t) l ∧ o = .on t) ∨ (R o l ∧ o.escapes)

/-- 意味: `after` と同じ。 -/
def afterBy (f : Memory → Memory) (R : Walks) : Walks := fun o l => ∃ x, R x l ∧ o = x.map f

/-- 意味: `rounds` と同じ。`i` は、何回目かの番号。 -/
def roundsBy (R : Nat → List Value → Memory → Walks) : Nat → List (List Value) → Memory → Walks
  | _, [], m => idle fun o => o = .on m
  | i, r :: rs, m => turnBy (R i r m) (roundsBy R (i + 1) rs)

/-- 意味: `withVar` と同じ。 -/
def withVarBy (R : Memory → Walks) (x : Var) (m : Memory) : Walks := afterBy (Memory.within m.vars.length) (R { m with vars := x :: m.vars })

/-- 意味: `World.Returns` と同じ。返す値は、場所 `π` で計算する。 -/
def World.ReturnsAt (W : World) (π : Place) (own : Bool) (m : Memory) (gives : List (String × String)) (R : Walks) : Walks := fun o l => ∃ k z, (own = true ∨ z = true) ∧
  ((∃ t t' l₁ l₂, (R (.on t) l₁ ∨ R (.returned t) l₁) ∧ Closes m t t' ∧
      W.DuringAt π t' (fun t' M => answeredBy (Outs M (m.back k z t') t' gives) fun r => idle (Assigned (m.back k z t') (gives.map (·.2)) r)) o l₂ ∧ l = l₁ ++ l₂) ∨
    (∃ t t', (R (.on t) l ∨ R (.returned t) l) ∧ Unclosed m t ∧ Closes m t t' ∧ o = .failed (m.back k z t')) ∨ (∃ t, R (.returned t) l ∧ o = .returned (m.back k z t)) ∨
    (∃ t t', R (.failed t) l ∧ Closes m t t' ∧ o = .failed (m.back k z t')) ∨ (∃ t, (R (.broke t) l ∨ R (.again t) l) ∧ o = .unknown) ∨ (R o l ∧ o.open))

/-- 意味: `World.Calls` と同じ。引数は場所 `π`、本体は `π` の 0 番目、返す値は 1 番目。 -/
def World.CallsAt (W : World) (below : Code → Place → Memory → Walks) (π : Place) (m : Memory) (name : String) (args : List Argument) : Walks := fun o l =>
  (depthLimit ≤ m.depth + 1 ∧ o = .failed m ∧ l = []) ∨ (m.depth < depthLimit ∧ match m.procs.lookup name with
    | none => o = .unknown ∧ l = []
    | some p => if p.params.length = args.length ∧ ((givesBack p.params args).map (·.2)).Nodup then
        (Unmatched m (p.params.zip args) ∧ o = .failed m ∧ l = []) ∨ W.DuringAt π m (fun m M => answeredBy (All (W.Passes M m) (p.params.zip args)) fun r => match r with
          | .ok vs => fun o l => ∃ z, (z = m.zone ∨ z = none) ∧
              W.ReturnsAt (π ++ [1]) true m (givesBack p.params args) (below p.body (π ++ [0]) { m.enter vs with zone := z, depth := m.depth + 1 }) o l
          | .error _ => idle fun o => o = .failed m) o l
      else o = .failed m ∧ l = [])

/-- 意味: `World.Executes` と同じ。文字列は場所 `π`、その中の文は `π` の 0 番目、問い合わせは 1 番目。 -/
def World.ExecutesAt (W : World) (below : Code → Place → Memory → Walks) (π : Place) (m : Memory) (e : Expr) (ns : List String) (us : List (String × Expr)) : Walks := fun o l =>
  (depthLimit ≤ m.depth + 1 ∧ o = .failed m ∧ l = []) ∨ (¬ ns.Nodup ∧ o = .failed m ∧ l = []) ∨ W.DuringAt π m (fun m M => answeredBy (W.Text M m e us) fun r => match r with
    | .error _ => idle fun o => o = .failed m
    | .ok (none, _) => idle fun o => o = .failed m ∨ o = .on m ∨ answered (Held m ns (ns.map fun _ => none)) (Assigned m ns) o
    | .ok (some s, vs) => match W.read (m.enter vs) s with
      | .refused => idle fun o => o = .failed m
      | .unknown => idle fun o => o = .unknown
      | .query q => W.DuringAt (π ++ [1]) m (fun m N => idle (if ns.length = 0 then answered (told (W.Query N (m.enter vs) q)) fun r o => o = match r with
            | .ok _ => .on m
            | .error _ => .failed m
          else if ns.length = q.output.length then answered (W.Into N m (m.enter vs) q ns) (Assigned m ns)
          else fun o => o = .failed m))
      | .other p => if ns.length = 0 then W.ReturnsAt (π ++ [1]) false m [] (below p (π ++ [0]) (m.enter vs)) else idle fun o => o = .failed m) o l

/-- 意味: FOR の、行を計算した後の部分。`F` は、本体。回の番号が、本体の場所になる。 -/
def eachRowBy (F : Place → Memory → Walks) (π : Place) (n : String) (fs : List (String × Ty)) (m : Memory) : Except Err (List (List Value)) → Walks
  | .ok l => roundsBy (fun i vs t => boundBy (.struct fs) (some (.struct vs)) (fun w => withVarBy (F (π ++ [i])) { name := n, type := .struct fs, value := w } t) t) 0 l m
  | .error _ => idle fun o => o = .failed m

/-- **`Code.Step` with the record of what stood when.** The parts of a statement have these numbers behind its own place:

* a sequence: 0 the first part, 1 the rest
* IF: 0 and 1 the two branches; the condition has the place of the IF itself
* a block, a value that is held, a loop: 0 the body; 1 what follows the first round, which is the loop again
* BEGIN … EXCEPTION: 0 the statements, 1 the handler
* FOR: the number of the round; CALL and EXECUTE IMMEDIATE: at their definitions

意味: `Code.Step` と同じ終わり方と、そこまでに行ったものの場所と時刻。時刻の無い文（変数だけの文、BREAK など）は、並びに入らない。 -/
def Code.StepWalk (W : World) (below : Code → Place → Memory → Walks) : Code → Place → Memory → Walks
  | .seq p q, π, m => andThenBy (Code.StepWalk W below p (π ++ [0]) m) fun t => Code.StepWalk W below q (π ++ [1]) t
  | .tables cs, π, m => fun o l => (m.saved.isSome = true ∧ cs.any (fun c => c.barred != some false) = true ∧ o = .failed m ∧ l = []) ∨
      (¬ (m.saved.isSome = true ∧ cs.any (fun c => c.barred == some true) = true) ∧ W.DuringAt π m (fun m M => answeredBy (W.Steps M m cs m.tables) fun r => idle fun o => o = wrote m r) o l)
  | .declare ns t l v, π, m => fun o tr => if IsLimit l = false then o = .unknown ∧ tr = [] else if ns.any (fun n => (m.var? n).isSome) = true ∨ ¬ ns.Nodup then o = .failed m ∧ tr = [] else
      ∃ ms k, ms.length = ns.length ∧ W.Passing m ms k ∧ answered (W.Declared ns ms t l v) (fun r o => match r with
        | .ok vs => o = .on (k.declare ((t.or (v.map (·.type))).getD default) l (ns.zip vs))
        | .error _ => o = .failed k) o ∧ tr = ms.map fun s => (π, s.now)
  | .set n e, π, m => fun o l => match m.var? n with
      | none => o = .failed m ∧ l = []
      | some x => W.DuringAt π m (fun m M => answeredBy (W.Given M m x.type x.limit e) fun r => idle (Assigned m [n] (r.map fun v => [v]))) o l
  | .fields ns e, π, m => fun o l => if ns.Nodup then W.DuringAt π m (fun m M => answeredBy (W.Fields M m ns e) fun r => idle (Assigned m ns r)) o l else o = .failed m ∧ l = []
  | .ifs c yes no, π, m => W.ChoiceAt π m c (Code.StepWalk W below yes (π ++ [0])) (Code.StepWalk W below no (π ++ [1]))
  | .hold n e p, π, m => W.DuringAt π m fun m M => answeredBy (told (W.Eval M m e)) fun r => match r with
      | .ok v => boundBy e.type v (fun w => withVarBy (fun t => Code.StepWalk W below p (π ++ [0]) t) { name := n, type := e.type, value := w } m) m
      | .error _ => idle fun o => o = .failed m
  | .block p, π, m => afterBy (Memory.within m.vars.length) (Code.StepWalk W below p (π ++ [0]) m)
  | .guarded p h, π, m => afterBy (Memory.within m.vars.length) (caughtBy (afterBy (Memory.within m.vars.length) (Code.StepWalk W below p (π ++ [0]) m)) fun t => Code.StepWalk W below h (π ++ [1]) t)
  | .whilst c p, π, m => W.ChoiceAt π m c (fun m => turnBy (afterBy (Memory.within m.vars.length) (Code.StepWalk W below p (π ++ [0]) m)) (below (.whilst c p) (π ++ [1]))) fun m => idle fun o => o = .on m
  | .repeats p c, π, m => fun o l =>
      turnBy (afterBy (Memory.within m.vars.length) (Code.StepWalk W below p (π ++ [0]) m)) (fun t => W.ChoiceAt π t c (fun t => idle fun o => o = .on t) (below (.repeats p c) (π ++ [1]))) o l ∨
      ∃ t l₁ l₂, afterBy (Memory.within m.vars.length) (Code.StepWalk W below p (π ++ [0]) m) (.again t) l₁ ∧ below (.repeats p c) (π ++ [1]) t o l₂ ∧ l = l₁ ++ l₂
  | .loop p, π, m => turnBy (afterBy (Memory.within m.vars.length) (Code.StepWalk W below p (π ++ [0]) m)) (below (.loop p) (π ++ [1]))
  | .each n rows p, π, m => fun o l => ((m.var? n).isSome = true ∧ o = .failed m ∧ l = []) ∨
      W.DuringAt π m (fun m M => answeredBy (W.Listed M m rows) (eachRowBy (fun π u => Code.StepWalk W below p π u) π n rows.fields m)) o l
  | .call n as, π, m => W.CallsAt below π m n as
  | .execute e ns us, π, m => W.ExecutesAt below π m e ns us
  | .outside n e as ts ns, π, m => fun o l => (m.saved.isSome = true ∧ o = .failed m ∧ l = []) ∨
      W.DuringAt π m (fun m M => idle (answered (W.Worded M m e) fun r o => match r with
        | .error _ => o = .failed m
        | .ok false => o = .failed m ∨ o = .on m ∨ answered (Held m ns (ns.map fun _ => none)) (Assigned m ns) o
        | .ok true => answered (All (fun e => told (W.Eval M m e)) as) (fun r o => match r with
          | .error _ => o = .failed m
          | .ok vs => answered (told (W.outside n vs (m.tables.tables (W.before m.tables M)))) (fun x o => match x with
            | .ok x => answered (Held m ns x.2) (fun r o => match r with
              | .ok vs => o = .on ({ m with tables := ts.zip x.1 ++ m.tables }.put (ns.zip vs))
              | .error _ => Spoilt m ts ns o) o
            | .error _ => Spoilt m ts ns o) o) o)) o l
  | .start, π, m => fun o l => match m.saved with
      | some _ => o = .failed m ∧ l = []
      | none => ∃ m', W.Ages m m' ∧ o = .on m'.begun ∧ l = [(π, m'.now)]
  | .alter n before as, π, m => fun o l => ((m.saved.isSome = true ∨ W.refuses m (.altered n as)) ∧ o = .failed m ∧ l = []) ∨
      W.DuringAt π m (fun m M => answeredBy (told (Altered (m.meaning M) (W.before m.tables M) n before as m.tables)) fun r => idle fun o => o = wrote m r) o l
  | .zone e, π, m => W.DuringAt π m fun m M => answeredBy (told (W.Eval M m e)) fun r => match r with
      | .ok v => idle fun o => (W.isZone v ∧ o = .on { m with zone := v }) ∨ (¬ W.isZone v ∧ o = .failed m)
      | .error _ => idle fun o => o = .failed m
  | p@(.skip), _, m | p@(.function ..), _, m | p@(.raise _), _, m | p@(.leave), _, m | p@(.next), _, m | p@(.return), _, m | p@(.procedure ..), _, m | p@(.commit), _, m | p@(.rollback), _, m
  | p@(.passed ..), _, m => idle (Code.Step W (fun _ _ _ => False) p m)

/-- 意味: `Code.Run` と同じ終わり方と、そこまでに行ったものの場所と時刻。 -/
def Code.Walk (W : World) : Nat → Code → Place → Memory → Walks
  | 0 => Code.StepWalk W fun _ _ _ => idle fun o => o = .going
  | n + 1 => Code.StepWalk W (Code.Walk W n)

/-! ## The walks are the runs -/

/-- 意味: `R` が、終わり方だけを見れば `Q` であること。 -/
def Forgets (R : Walks) (Q : Outcome → Prop) : Prop := ∀ o, (∃ l, R o l) ↔ Q o

section
variable {W : World} {R R' : Walks} {Q Q' : Outcome → Prop} {K K' : Memory → Walks} {P P' : Memory → Outcome → Prop} {m : Memory} {π : Place} {β : Type}

theorem Forgets.idle (Q : Outcome → Prop) : Forgets (idle Q) Q := fun _ => ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem Forgets.during {F : Memory → Meaning → Walks} {G : Memory → Meaning → Outcome → Prop} (h : ∀ m M, Forgets (F m M) (G m M)) : Forgets (W.DuringAt π m F) (W.During m G) := fun o =>
  ⟨fun ⟨_, m', M, l, h1, h2, h3, _⟩ => ⟨m', M, h1, h2, (h m' M o).1 ⟨l, h3⟩⟩, fun ⟨m', M, h1, h2, h3⟩ => by obtain ⟨l, h3⟩ := (h m' M o).2 h3; exact ⟨_, m', M, l, h1, h2, h3, rfl⟩⟩

theorem Forgets.answered {A : Option β → Prop} {F : β → Walks} {G : β → Outcome → Prop} (h : ∀ b, Forgets (F b) (G b)) : Forgets (answeredBy A F) (answered A G) := fun o => by
  constructor
  · rintro ⟨l, ⟨b, h1, h2⟩ | ⟨h1, h2, -⟩⟩
    · exact .inl ⟨b, h1, (h b o).1 ⟨l, h2⟩⟩
    · exact .inr ⟨h1, h2⟩
  · rintro (⟨b, h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨l, h2⟩ := (h b o).2 h2; exact ⟨l, .inl ⟨b, h1, h2⟩⟩
    · exact ⟨[], .inr ⟨h1, h2, rfl⟩⟩

theorem Forgets.choice {e : Expr} {N : Memory → Walks} {N' : Memory → Outcome → Prop} (h : ∀ m, Forgets (K m) (P m)) (h' : ∀ m, Forgets (N m) (N' m)) : Forgets (W.ChoiceAt π m e K N) (W.Choice m e P N') :=
  .during fun m _ => .answered fun b => match b with
    | some true => h m
    | some false => h' m
    | none => .idle _

theorem Forgets.bound {u : Ty} {v : Value} {F : Value → Walks} {G : Value → Outcome → Prop} (h : ∀ w, Forgets (F w) (G w)) : Forgets (boundBy u v F m) (bound u v G m) := fun o => by
  constructor
  · rintro ⟨l, ⟨w, h1, h2⟩ | ⟨e, h1, h2, -⟩⟩
    · exact .inl ⟨w, h1, (h w o).1 ⟨l, h2⟩⟩
    · exact .inr ⟨e, h1, h2⟩
  · rintro (⟨w, h1, h2⟩ | ⟨e, h1, h2⟩)
    · obtain ⟨l, h2⟩ := (h w o).2 h2; exact ⟨l, .inl ⟨w, h1, h2⟩⟩
    · exact ⟨[], .inr ⟨e, h1, h2, rfl⟩⟩

theorem Forgets.andThen (h : Forgets R Q) (h' : ∀ t, Forgets (K t) (P t)) : Forgets (andThenBy R K) (andThen Q P) := fun o => by
  constructor
  · rintro ⟨l, ⟨t, l1, l2, h1, h2, -⟩ | ⟨h1, h2⟩⟩
    · exact .inl ⟨t, (h _).1 ⟨_, h1⟩, (h' t o).1 ⟨_, h2⟩⟩
    · exact .inr ⟨(h _).1 ⟨_, h1⟩, h2⟩
  · rintro (⟨t, h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨l1, h1⟩ := (h _).2 h1; obtain ⟨l2, h2⟩ := (h' t o).2 h2; exact ⟨_, .inl ⟨t, l1, l2, h1, h2, rfl⟩⟩
    · obtain ⟨l, h1⟩ := (h _).2 h1; exact ⟨l, .inr ⟨h1, h2⟩⟩

theorem Forgets.caught (h : Forgets R Q) (h' : ∀ t, Forgets (K t) (P t)) : Forgets (caughtBy R K) (caught Q P) := fun o => by
  constructor
  · rintro ⟨l, ⟨t, l1, l2, h1, h2, -⟩ | ⟨h1, h2⟩⟩
    · exact .inl ⟨t, (h _).1 ⟨_, h1⟩, (h' t o).1 ⟨_, h2⟩⟩
    · exact .inr ⟨(h _).1 ⟨_, h1⟩, h2⟩
  · rintro (⟨t, h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨l1, h1⟩ := (h _).2 h1; obtain ⟨l2, h2⟩ := (h' t o).2 h2; exact ⟨_, .inl ⟨t, l1, l2, h1, h2, rfl⟩⟩
    · obtain ⟨l, h1⟩ := (h _).2 h1; exact ⟨l, .inr ⟨h1, h2⟩⟩

theorem Forgets.turn (h : Forgets R Q) (h' : ∀ t, Forgets (K t) (P t)) : Forgets (turnBy R K) (turn Q P) := fun o => by
  constructor
  · rintro ⟨l, ⟨t, l1, l2, h1, h2, -⟩ | ⟨t, h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact .inl ⟨t, h1.imp (fun h1 => (h _).1 ⟨_, h1⟩) fun h1 => (h _).1 ⟨_, h1⟩, (h' t o).1 ⟨_, h2⟩⟩
    · exact .inr (.inl ⟨t, (h _).1 ⟨_, h1⟩, h2⟩)
    · exact .inr (.inr ⟨(h _).1 ⟨_, h1⟩, h2⟩)
  · rintro (⟨t, h1, h2⟩ | ⟨t, h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨l2, h2⟩ := (h' t o).2 h2
      rcases h1 with h1 | h1 <;> obtain ⟨l1, h1⟩ := (h _).2 h1
      · exact ⟨_, .inl ⟨t, l1, l2, .inl h1, h2, rfl⟩⟩
      · exact ⟨_, .inl ⟨t, l1, l2, .inr h1, h2, rfl⟩⟩
    · obtain ⟨l, h1⟩ := (h _).2 h1; exact ⟨l, .inr (.inl ⟨t, h1, h2⟩)⟩
    · obtain ⟨l, h1⟩ := (h _).2 h1; exact ⟨l, .inr (.inr ⟨h1, h2⟩)⟩

theorem Forgets.after {f : Memory → Memory} (h : Forgets R Q) : Forgets (afterBy f R) (after f Q) := fun _ =>
  ⟨fun ⟨_, x, h1, h2⟩ => ⟨x, (h x).1 ⟨_, h1⟩, h2⟩, fun ⟨x, h1, h2⟩ => by obtain ⟨l, h1⟩ := (h x).2 h1; exact ⟨l, x, h1, h2⟩⟩

theorem Forgets.withVar {x : Var} (h : ∀ t, Forgets (K t) (P t)) : Forgets (withVarBy K x m) (withVar P x m) := .after (h _)

theorem Forgets.rounds {F : Nat → List Value → Memory → Walks} {G : List Value → Memory → Outcome → Prop} (h : ∀ i r t, Forgets (F i r t) (G r t)) :
    ∀ (rs : List (List Value)) (i : Nat) (m : Memory), Forgets (roundsBy F i rs m) (rounds G rs m)
  | [], _, _ => .idle _
  | r :: rs, i, m => .turn (h i r m) fun t => Forgets.rounds h rs (i + 1) t

theorem Forgets.returns {own : Bool} {gives : List (String × String)} (h : Forgets R Q) : Forgets (W.ReturnsAt π own m gives R) (W.Returns own m gives Q) := fun o => by
  have outs : ∀ k z t', Forgets (W.DuringAt π t' (fun t' M => answeredBy (Outs M (m.back k z t') t' gives) fun r => Reference.idle (Assigned (m.back k z t') (gives.map (·.2)) r)))
      (W.During t' fun t' M => Reference.answered (Outs M (m.back k z t') t' gives) (Assigned (m.back k z t') (gives.map (·.2)))) := fun _ _ _ => .during fun _ _ => .answered fun _ => .idle _
  have to : ∀ {x l}, R x l → Q x := fun h1 => (h _).1 ⟨_, h1⟩
  constructor
  · rintro ⟨l, k, z, h0, ⟨t, t', l1, l2, h1, h2, h3, -⟩ | ⟨t, t', h1, h2⟩ | ⟨t, h1, h2⟩ | ⟨t, t', h1, h2⟩ | ⟨t, h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨k, z, h0, .inl ⟨t, t', h1.imp to to, h2, (outs k z t' o).1 ⟨_, h3⟩⟩⟩
    · exact ⟨k, z, h0, .inr (.inl ⟨t, t', h1.imp to to, h2⟩)⟩
    · exact ⟨k, z, h0, .inr (.inr (.inl ⟨t, to h1, h2⟩))⟩
    · exact ⟨k, z, h0, .inr (.inr (.inr (.inl ⟨t, t', to h1, h2⟩)))⟩
    · exact ⟨k, z, h0, .inr (.inr (.inr (.inr (.inl ⟨t, h1.imp to to, h2⟩))))⟩
    · exact ⟨k, z, h0, .inr (.inr (.inr (.inr (.inr ⟨to h1, h2⟩))))⟩
  · have either : ∀ {x y}, Q x ∨ Q y → ∃ l, R x l ∨ R y l := fun h1 => h1.elim (fun h1 => ((h _).2 h1).imp fun _ => .inl) fun h1 => ((h _).2 h1).imp fun _ => .inr
    rintro ⟨k, z, h0, ⟨t, t', h1, h2, h3⟩ | ⟨t, t', h1, h2⟩ | ⟨t, h1, h2⟩ | ⟨t, t', h1, h2⟩ | ⟨t, h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨l1, h1⟩ := either h1; obtain ⟨l2, h3⟩ := (outs k z t' o).2 h3
      exact ⟨_, k, z, h0, .inl ⟨t, t', l1, l2, h1, h2, h3, rfl⟩⟩
    · obtain ⟨l, h1⟩ := either h1; exact ⟨l, k, z, h0, .inr (.inl ⟨t, t', h1, h2⟩)⟩
    · obtain ⟨l, h1⟩ := (h _).2 h1; exact ⟨l, k, z, h0, .inr (.inr (.inl ⟨t, h1, h2⟩))⟩
    · obtain ⟨l, h1⟩ := (h _).2 h1; exact ⟨l, k, z, h0, .inr (.inr (.inr (.inl ⟨t, t', h1, h2⟩)))⟩
    · obtain ⟨l, h1⟩ := either h1; exact ⟨l, k, z, h0, .inr (.inr (.inr (.inr (.inl ⟨t, h1, h2⟩))))⟩
    · obtain ⟨l, h1⟩ := (h _).2 h1; exact ⟨l, k, z, h0, .inr (.inr (.inr (.inr (.inr ⟨h1, h2⟩))))⟩

/-- One of two ways, the first without anything done. -/
theorem Forgets.first {A : Outcome → Prop} (h : Forgets R Q) : Forgets (fun o l => (A o ∧ l = []) ∨ R o l) fun o => A o ∨ Q o := fun o => by
  constructor
  · rintro ⟨l, ⟨h1, -⟩ | h1⟩
    · exact .inl h1
    · exact .inr ((h o).1 ⟨l, h1⟩)
  · rintro (h1 | h1)
    · exact ⟨[], .inl ⟨h1, rfl⟩⟩
    · obtain ⟨l, h1⟩ := (h o).2 h1; exact ⟨l, .inr h1⟩

theorem Forgets.guard {A : Prop} (h : A → Forgets R Q) : Forgets (fun o l => A ∧ R o l) fun o => A ∧ Q o := fun o =>
  ⟨fun ⟨l, h1, h2⟩ => ⟨h1, (h h1 o).1 ⟨l, h2⟩⟩, fun ⟨h1, h2⟩ => by obtain ⟨l, h2⟩ := (h h1 o).2 h2; exact ⟨l, h1, h2⟩⟩

theorem Forgets.congr (h : Forgets R Q) (h1 : ∀ o l, R' o l ↔ R o l) (h2 : ∀ o, Q' o ↔ Q o) : Forgets R' Q' := fun o => by simp only [h1, h2]; exact h o

end

variable {W : World} {below : Code → Memory → Outcome → Prop} {belowAt : Code → Place → Memory → Walks}

theorem Forgets.calls (hb : ∀ c π m, Forgets (belowAt c π m) (below c m)) (π : Place) (m : Memory) (n : String) (as : List Argument) : Forgets (W.CallsAt belowAt π m n as) (W.Calls below m n as) := by
  refine .congr (.first (A := fun o => depthLimit ≤ m.depth + 1 ∧ o = .failed m) (.guard fun _ => ?_)) (fun o l => by unfold World.CallsAt; rw [and_assoc]) fun o => Iff.rfl
  cases m.procs.lookup n with
  | none => exact .idle _
  | some p =>
    dsimp only
    by_cases h : p.params.length = as.length ∧ ((givesBack p.params as).map (·.2)).Nodup
    · simp only [h, and_self, ↓reduceIte]
      refine .congr (.first (A := fun o => Unmatched m (p.params.zip as) ∧ o = .failed m) (.during (W := W) (π := π) (m := m) fun m M => .answered fun r => ?_)) (fun o l => by rw [and_assoc]) fun o => Iff.rfl
      cases r with
      | error e => exact .idle _
      | ok vs => exact fun o => ⟨fun ⟨l, z, h1, h2⟩ => ⟨z, h1, (Forgets.returns (hb _ _ _) o).1 ⟨l, h2⟩⟩, fun ⟨z, h1, h2⟩ => by obtain ⟨l, h2⟩ := (Forgets.returns (hb _ (π ++ [0]) _) o).2 h2; exact ⟨l, z, h1, h2⟩⟩
    · simp only [h, ↓reduceIte]
      exact .idle _

theorem Forgets.executes (hb : ∀ c π m, Forgets (belowAt c π m) (below c m)) (π : Place) (m : Memory) (e : Expr) (ns : List String) (us : List (String × Expr)) :
    Forgets (W.ExecutesAt belowAt π m e ns us) (W.Executes below m e ns us) := by
  refine .congr (.first (A := fun o => depthLimit ≤ m.depth + 1 ∧ o = .failed m) (.first (A := fun o => ¬ ns.Nodup ∧ o = .failed m) (.during (F := _) (G := _) fun m M => .answered fun r => ?_)))
    (fun o l => by unfold World.ExecutesAt; rw [and_assoc, and_assoc]) fun o => Iff.rfl
  match r with
  | .error _ => exact .idle _
  | .ok (none, _) => exact .idle _
  | .ok (some s, vs) =>
    dsimp only
    cases W.read (m.enter vs) s with
    | refused => exact .idle _
    | unknown => exact .idle _
    | query q => exact .during fun _ _ => .idle _
    | other p =>
      by_cases h : ns.length = 0
      · simp only [h, ↓reduceIte]; exact .returns (hb _ _ _)
      · simp only [h, ↓reduceIte]; exact .idle _

/-- 意味: `eachRowBy` と同じ。`G` は、本体。 -/
def eachRow (G : Memory → Outcome → Prop) (n : String) (fs : List (String × Ty)) (m : Memory) (r : Except Err (List (List Value))) (o : Outcome) : Prop := match r with
  | .ok l => rounds (fun vs t => bound (.struct fs) (some (.struct vs)) (fun w => withVar G { name := n, type := .struct fs, value := w } t) t) l m o
  | .error _ => o = .failed m

theorem Forgets.eachRow {F : Place → Memory → Walks} {G : Memory → Outcome → Prop} (h : ∀ π m, Forgets (F π m) (G m)) (π : Place) (n : String) (fs : List (String × Ty)) (m : Memory) :
    ∀ r, Forgets (eachRowBy F π n fs m r) (Reference.eachRow G n fs m r)
  | .ok l => Forgets.rounds (F := fun i vs t => boundBy (.struct fs) (some (.struct vs)) (fun w => withVarBy (F (π ++ [i])) { name := n, type := .struct fs, value := w } t) t)
      (G := fun vs t => Reference.bound (.struct fs) (some (.struct vs)) (fun w => Reference.withVar G { name := n, type := .struct fs, value := w } t) t) (fun _ _ _ => .bound fun _ => .withVar (h _)) l 0 m
  | .error _ => .idle _

theorem Forgets.step (hb : ∀ c π m, Forgets (belowAt c π m) (below c m)) : ∀ (c : Code) (π : Place) (m : Memory), Forgets (c.StepWalk W belowAt π m) (c.Step W below m)
  | .seq p q, _, _ => .andThen (Forgets.step hb p _ _) fun _ => Forgets.step hb q _ _
  | .tables cs, π, m => .congr (.first (A := fun o => m.saved.isSome = true ∧ cs.any (fun c => c.barred != some false) = true ∧ o = .failed m)
      (.guard fun _ => .during (π := π) fun _ _ => .answered fun _ => .idle _)) (fun o l => by simp only [Code.StepWalk, and_assoc]) fun o => Iff.rfl
  | .declare ns t l v, π, m => by
    unfold Code.StepWalk Code.Step
    intro o
    dsimp only
    split
    · simp
    · split
      · simp
      · constructor
        · rintro ⟨_, ms, k, h1, h2, h3, -⟩; exact ⟨ms, k, h1, h2, h3⟩
        · rintro ⟨ms, k, h1, h2, h3⟩; exact ⟨_, ms, k, h1, h2, h3, rfl⟩
  | .set n e, π, m => by
    unfold Code.StepWalk Code.Step
    cases h : m.var? n with
    | none => exact .idle _
    | some x => exact .during fun _ _ => .answered fun _ => .idle _
  | .fields ns e, π, m => by
    unfold Code.StepWalk Code.Step
    by_cases h : ns.Nodup
    · simp only [h, ↓reduceIte]; exact .during fun _ _ => .answered fun _ => .idle _
    · simp only [h, ↓reduceIte]; exact .idle _
  | .ifs _ p q, _, _ => .choice (fun _ => Forgets.step hb p _ _) fun _ => Forgets.step hb q _ _
  | .hold _ _ p, _, _ => .during fun _ _ => .answered fun r => match r with
      | .ok _ => .bound fun _ => .withVar fun _ => Forgets.step hb p _ _
      | .error _ => .idle _
  | .block p, _, _ => .after (Forgets.step hb p _ _)
  | .guarded p h, _, _ => .after (.caught (.after (Forgets.step hb p _ _)) fun _ => Forgets.step hb h _ _)
  | .whilst _ p, _, _ => .choice (fun _ => .turn (.after (Forgets.step hb p _ _)) fun _ => hb _ _ _) fun _ => .idle _
  | .loop p, _, _ => .turn (.after (Forgets.step hb p _ _)) fun _ => hb _ _ _
  | .repeats p c, π, m => fun o => by
    have h1 : Forgets _ _ := .turn (.after (f := Memory.within m.vars.length) (Forgets.step hb p (π ++ [0]) m)) fun t => .choice (W := W) (m := t) (π := π) (e := c) (fun t => .idle fun o => o = .on t) fun t => hb (.repeats p c) (π ++ [1]) t
    have h2 : Forgets _ _ := .after (f := Memory.within m.vars.length) (Forgets.step hb p (π ++ [0]) m)
    constructor
    · rintro ⟨l, h | ⟨t, l1, l2, h3, h4, -⟩⟩
      · exact .inl ((h1 o).1 ⟨l, h⟩)
      · exact .inr ⟨t, (h2 _).1 ⟨_, h3⟩, (hb _ _ _ o).1 ⟨_, h4⟩⟩
    · rintro (h | ⟨t, h3, h4⟩)
      · obtain ⟨l, h⟩ := (h1 o).2 h; exact ⟨l, .inl h⟩
      · obtain ⟨l1, h3⟩ := (h2 _).2 h3; obtain ⟨l2, h4⟩ := (hb _ (π ++ [1]) _ o).2 h4; exact ⟨_, .inr ⟨t, l1, l2, h3, h4, rfl⟩⟩
  | .each n rows p, π, m => .congr (.first (A := fun o => (m.var? n).isSome = true ∧ o = .failed m) (.during (W := W) (m := m) (π := π) fun m M => .answered (A := W.Listed M m rows) (Forgets.eachRow (Forgets.step hb p) π n rows.fields m)))
      (fun o l => by simp only [Code.StepWalk, and_assoc]) fun o => Iff.rfl
  | .call .., _, _ => .calls hb _ _ _ _
  | .execute .., _, _ => .executes hb _ _ _ _ _
  | .outside n e as ts ns, π, m => .congr (.first (A := fun o => m.saved.isSome = true ∧ o = .failed m) (.during fun _ _ => .idle _)) (fun o l => by simp only [Code.StepWalk, and_assoc]; rfl) fun o => Iff.rfl
  | .start, π, m => fun o => by
    simp only [Code.StepWalk, Code.Step, World.Started]
    cases m.saved with
    | some _ => simp
    | none =>
      constructor
      · rintro ⟨_, m', h1, h2, -⟩; exact ⟨m', h1, h2⟩
      · rintro ⟨m', h1, h2⟩; exact ⟨_, m', h1, h2, rfl⟩
  | .alter n b as, π, m => .congr (.first (A := fun o => (m.saved.isSome = true ∨ W.refuses m (.altered n as)) ∧ o = .failed m) (.during (π := π) fun _ _ => .answered fun _ => .idle _))
      (fun o l => by simp only [Code.StepWalk, and_assoc]) fun o => Iff.rfl
  | .zone _, _, _ => .during fun _ _ => .answered fun r => match r with
      | .ok _ => .idle _
      | .error _ => .idle _
  | .skip, _, _ | .function .., _, _ | .raise _, _, _ | .leave, _, _ | .next, _, _ | .return, _, _ | .procedure .., _, _ | .commit, _, _ | .rollback, _, _ | .passed .., _, _ => .idle _

/-- 題名: スクリプトの終わり方は、いつ何を行ったかの記録を付けても、変わらない。どの終わり方にも、その記録がある

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `c` — スクリプト
* `π` — スクリプトの場所
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem walk_run {W : World} : ∀ {n : Nat} {c : Code} {π : Place} {m : Memory} {o : Outcome}, (∃ l, c.Walk W n π m o l) ↔ c.Run W n m o
  | 0, c, π, m, o => Forgets.step (W := W) (belowAt := fun _ _ _ => idle fun o => o = .going) (below := fun _ _ o => o = .going) (fun _ _ _ => .idle _) c π m o
  | n + 1, c, π, m, o => Forgets.step (W := W) (belowAt := Code.Walk W n) (below := Code.Run W n) (fun _ _ _ _ => walk_run) c π m o

end Flowtract.GoogleSql.Tree.Reference
