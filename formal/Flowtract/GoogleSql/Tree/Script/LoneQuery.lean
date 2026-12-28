import Flowtract.GoogleSql.Tree.Script.Enough
import Flowtract.GoogleSql.Tree.Script.Targets
import Flowtract.GoogleSql.Tree.Script.Touched

/-!
# Flowtract.GoogleSql.Tree.Script.LoneQuery — a script that leaves one query

A view that is sent with other SQL is read as a script, and accepted if one query is left of it. The conversion reads it twice: with the rows that an expiration can take away, and without
(`Translate.lastingPlan`). Here: both nodes come from the same statement of the script, and the first differs from the second only by `Stmt.lossy` (`paired`).
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 文が計算する問い合わせ。行を変える文と DROP TABLE では「なし」。条件の付いた文では、元の文のもの。空のテーブルを作る文では、行の無い問い合わせ。 -/
def Command.asks : Command → Option Stmt
  | .create _ _ _ q | .set _ q | .assert q | .query _ q => some q
  | .empty _ _ _ cs => some (stmtOf cs (noRows cs))
  | .gated _ c => c.asks
  | .dml .. | .drop .. => none

/-- 意味: 文が、ノードを 1 つも作らないもの、つまり DROP TABLE であること。条件の付いたものを含む。 -/
def Command.hollow : Command → Bool
  | .drop .. => true
  | .gated _ c => c.hollow
  | .create .. | .set .. | .assert _ | .query .. | .empty .. | .dml .. => false

theorem Command.hollow_nodes {vers : List String} {h : String} {σ : String → String} : ∀ c : Command, ((c.rename σ).nodes vers h).1 = [] ↔ c.hollow = true
  | .dml t d => by cases d <;> simp [Command.rename, Dml.rename, Command.nodes, Dml.nodes, Command.hollow]
  | .create .. | .assert _ | .query .. | .empty .. => by simp [Command.rename, Command.nodes, Command.hollow]
  | .set ns q => by
    match ns with
    | [] | [_] | _ :: _ :: _ => simp [Command.rename, Command.nodes, Command.hollow]
  | .drop .. => by simp [Command.rename, Command.nodes, Command.hollow]
  | .gated f c => by simp only [Command.rename, Command.nodes, List.map_eq_nil_iff, Command.hollow]; exact Command.hollow_nodes c

theorem noRows_kept {σ : Swap} (ho : ∀ s, σ.over s = s) (cs : List Col) : (stmtOf cs (noRows cs)).rename σ = stmtOf cs (noRows cs) := by
  have h : ∀ l : List Col, Expr.columns σ (l.map fun c => (c, Build.nullOf c)) = l.map fun c => (c, Build.nullOf c) := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.map_cons, Expr.columns, ih]; rfl
  simp only [Stmt.rename, stmtOf, noRows, Scan.rename, h, ho]
  rfl

theorem Command.asks_node {vers : List String} {h : String} {σ : String → String} {x : Node} : ∀ {c : Command}, c.target? = none → ((c.rename σ).nodes vers h).1 = [x] →
    ∃ q, c.asks = some q ∧ x.stmt = q.rename σ
  | .dml .., ht, _ => by cases ht
  | .create _ _ _ q, _, hx | .query _ q, _, hx => by cases hx; exact ⟨q, rfl, rfl⟩
  | .empty _ _ _ cs, _, hx => by cases hx; exact ⟨_, rfl, (noRows_kept (fun _ => rfl) _).symm⟩
  | .assert _, _, hx => by cases hx
  | .set ns q, _, hx => by
    refine ⟨q, rfl, ?_⟩
    match ns with
    | [_] => cases hx; rfl
    | [] | _ :: _ :: _ => exact (List.cons.inj hx).1 ▸ rfl
  | .drop .., _, hx => by cases hx
  | .gated f c, ht, hx => by
    simp only [Command.rename, Command.nodes, List.map_eq_singleton_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨q, h1, h2⟩ := Command.asks_node (c := c) ht hy
    exact ⟨q, h1, h2⟩

section
variable (es : List Fading)

theorem Command.asks_lossy : ∀ c : Command, (c.lossy es).asks = c.asks.map (·.lossy es)
  | .dml .. | .drop .. | .create .. | .set .. | .assert _ | .query .. => rfl
  | .empty _ _ _ cs => by
    simp only [Command.lossy, Command.asks, Option.map_some, Stmt.lossy_eq, noRows_kept (σ := losses es) fun _ => rfl]
  | .gated _ c => Command.asks_lossy c

theorem Command.lossy_kind : ∀ c : Command, (c.lossy es).hollow = c.hollow ∧ (c.lossy es).creates = c.creates ∧ ((c.lossy es).target? = c.target?) ∧ (c.lossy es).writes = c.writes ∧
    (c.lossy es).dropped = c.dropped
  | .dml .. | .drop .. | .create .. | .set .. | .assert _ | .query .. | .empty .. => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .gated _ c => let ⟨a, _, b, c, d⟩ := Command.lossy_kind c; ⟨a, rfl, b, c, d⟩
end

theorem Command.hollow_writes : ∀ {c : Command}, c.hollow = true → c.writes = [] ∧ c.creates = none ∧ ∀ n, c.leaves n none = none
  | .drop .., _ => ⟨rfl, rfl, fun n => by simp [Command.leaves]⟩
  | .gated _ c, h => let ⟨a, _, b⟩ := Command.hollow_writes (c := c) h; ⟨a, rfl, b⟩

/-- 意味: 文の前に分かっていることが `s` のとき、文がノードを作らないこと。DROP TABLE と、在ると分かっているテーブルの `CREATE TABLE IF NOT EXISTS`。 -/
def Command.silent (s : Names) (c : Command) : Bool :=
  c.hollow || match c.creates with
    | some (n, .keep, p) => s.there n p == some true
    | _ => false

/-- 意味: ノードを作らない文の後に、分かっていること。 -/
def Command.passed (s : Names) : Command → Names
  | .drop n _ => { s with has := (n, false) :: s.has }
  | _ => s

theorem step_silent {may : List String} {s s' : Names} {v : String → String} {h m : String} {c : Command} {ns : List Node} (hs : c.step may s v h = .ok (ns, m, s')) :
    (c.silent s = true ∧ ns = [] ∧ s' = c.passed s) ∨
      (c.silent s = false ∧ ns ≠ [] ∧ c.write may s v h = .ok (ns, m, s')) := by
  have write : (∀ n q, c ≠ .drop n q) → (∀ n p, c.creates = some (n, .keep, p) → s.there n p ≠ some true) → c.write may s v h = .ok (ns, m, s') →
      (c.silent s = true ∧ ns = [] ∧ s' = c.passed s) ∨ (c.silent s = false ∧ ns ≠ [] ∧ c.write may s v h = .ok (ns, m, s')) := by
    intro hd hc hw
    have hsil : c.silent s = c.hollow := by
      unfold Command.silent
      split
      · rename_i n p e; simp [hc n p e]
      · simp
    obtain ⟨rfl, -, rfl, -⟩ := write_spec hw
    by_cases hh : c.hollow = true
    · refine .inl ⟨hsil.trans hh, (Command.hollow_nodes c).2 hh, ?_⟩
      obtain ⟨e1, e2, -⟩ := Command.hollow_writes hh
      have e3 : c.passed s = s := by
        unfold Command.passed
        split
        · exact absurd rfl (hd _ _)
        · rfl
      rw [e3]
      simp [Names.after, e1, e2, (Command.hollow_nodes (vers := []) (h := h) (σ := s.now) c).2 hh]
    · exact .inr ⟨by rw [hsil]; simpa using hh, fun e => hh ((Command.hollow_nodes c).1 e), hw⟩
  unfold Command.step at hs
  split at hs
  · split at hs
    · cases hs
    · split at hs
      · cases hs; exact .inl ⟨rfl, rfl, rfl⟩
      · cases hs
  all_goals
    split at hs
    · rename_i n mode p hc
      split at hs
      · rename_i hm
        refine write (fun _ _ => nofun) (fun n' p' e ht => ?_) hs
        cases hc.symm.trans e
        simp [ht] at hm
      · split at hs
        · rename_i hm
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
          obtain ⟨rfl, hm⟩ := hm
          cases hs
          exact .inl ⟨by unfold Command.silent; rw [hc]; simp [hm], rfl, rfl⟩
        · cases hs
    · rename_i hc
      exact write (fun _ _ => nofun) (fun n' p' e => by rw [hc] at e; cases e) hs

theorem Command.silent_target {s : Names} {c : Command} (h : c.silent s = true) : c.target? = none := by
  unfold Command.silent at h
  have key : ∀ c : Command, c.hollow = true → c.target? = none := by
    intro c
    induction c with
    | gated f c ih => exact ih
    | drop => exact fun _ => rfl
    | _ => exact nofun
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact key c h
  · cases c <;> first | rfl | cases h

theorem Command.passed_same (s : Names) (c : Command) : (c.passed s).cur = s.cur ∧ (c.passed s).types = s.types := by
  unfold Command.passed; split <;> exact ⟨rfl, rfl⟩

theorem Command.passed_has {s : Names} {n : String} (h : s.has.lookup n ≠ some true) (c : Command) : (c.passed s).has.lookup n ≠ some true := by
  unfold Command.passed
  split
  · dsimp only
    rw [List.lookup_cons]
    split
    · nofun
    · exact h
  · exact h

theorem Command.silent_leaves {s : Names} {c : Command} {n : String} (h : c.silent s = true) (hn : s.has.lookup n ≠ some true) : c.leaves n none = none := by
  unfold Command.silent at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact (Command.hollow_writes h).2.2 n
  · split at h
    · rename_i m p hc
      have hm : m ≠ n := by
        rintro rfl
        unfold Names.there at h
        split at h
        · rename_i b hb; exact hn (hb.trans (congrArg some (by simpa using h)))
        · split at h <;> cases h
      cases c <;> cases hc <;> simp [Command.leaves, hm]
    · cases h

theorem Command.target_fits {s : Names} : ∀ {c : Command} {t : Target}, c.target? = some t → c.fits s = true → s.types.lookup t.name = some t.types
  | .dml .., _, h, hf => by cases h; simpa [Command.fits] using hf
  | .gated _ c, _, h, hf => Command.target_fits (c := c) h (by simp only [Command.fits, Bool.and_eq_true] at hf; exact hf.1.2)

/-! ## One node -/

section
variable {may : List String} {others : List (String × String)} {target final : String}

theorem steps_cons {i : Nat} {s s' : Names} {z : Command} {cs : List Command} {ns : List Node} {ms : List String} (h : Script.steps may others target final i s (z :: cs) = .ok (ns, ms, s')) :
    ∃ v h' m s1 ns1 ns2 ms', z.step may s v h' = .ok (ns1, m, s1) ∧ Script.steps may others target final (i + 1) s1 cs = .ok (ns2, ms', s') ∧ ns = ns1 ++ ns2 := by
  simp only [Script.steps, bind, Except.bind] at h
  split at h
  · cases h
  rename_i v h1
  split at h
  · cases h
  rename_i v' h2
  cases h
  exact ⟨_, _, _, _, _, _, _, h1, h2, rfl⟩

theorem steps_silent : ∀ {cs : List Command} {i : Nat} {s s' : Names} {ms : List String}, Script.steps may others target final i s cs = .ok ([], ms, s') →
    s'.cur = s.cur ∧ ∀ x ∈ cs, x.target? = none
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, nofun⟩
  | z :: cs, i, s, s', ms, h => by
    obtain ⟨_, _, _, s1, ns1, ns2, _, h1, h2, e⟩ := steps_cons h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    obtain ⟨a, b⟩ := steps_silent h2
    rcases step_silent h1 with ⟨hs, -, rfl⟩ | ⟨-, hn, -⟩
    · exact ⟨a.trans (z.passed_same s).1, List.forall_mem_cons.2 ⟨Command.silent_target hs, b⟩⟩
    · exact absurd rfl hn

theorem steps_targets_none : ∀ {cs : List Command} {i : Nat} {s s' : Names} {c : Node} {ms : List String}, Script.steps may others target final i s cs = .ok ([c], ms, s') →
    s.cur.lookup target ≠ some final → s.types.lookup target = none → s'.cur.lookup target = some final → ∀ x ∈ cs, x.target? = none
  | [], _, _, _, _, _, h, _, _, _ => by cases h
  | z :: cs, i, s, s', c, ms, h, hc, ht, hf => by
    obtain ⟨_, _, _, s1, ns1, ns2, _, h1, h2, e⟩ := steps_cons h
    rcases step_silent h1 with ⟨hs, rfl, rfl⟩ | ⟨-, hn, hw⟩
    · cases e
      obtain ⟨a, b⟩ := z.passed_same s
      exact List.forall_mem_cons.2 ⟨Command.silent_target hs, steps_targets_none h2 (a ▸ hc) (b ▸ ht) hf⟩
    · obtain rfl : ns2 = [] := by
        rcases List.append_eq_singleton_iff.1 e.symm with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hn
        · exact h
      obtain ⟨a, b⟩ := steps_silent h2
      refine List.forall_mem_cons.2 ⟨?_, b⟩
      obtain ⟨-, -, rfl, hfit, -⟩ := write_spec hw
      rw [a] at hf
      cases hz : z.target? with
      | none => rfl
      | some t =>
        exfalso
        have hm : target ∈ z.writes := Classical.byContradiction fun hm => hc ((lookup_zip_out hm).symm.trans hf)
        rw [(Command.target_writes hz).1] at hm
        cases List.mem_singleton.1 hm
        cases ht.symm.trans (Command.target_fits hz hfit)

/-- **The one statement that leaves a query makes the target**: every other one makes no table, or finds it there. -/
theorem steps_makes : ∀ {cs : List Command} {i : Nat} {s s' : Names} {c : Node} {ms : List String}, Script.steps may others target final i s cs = .ok ([c], ms, s') →
    s.cur.lookup target ≠ some final → s'.cur.lookup target = some final → ∀ x ∈ cs, ∀ n m p, x.creates = some (n, m, p) → m ≠ .keep → n = target
  | [], _, _, _, _, _, h, _, _ => by cases h
  | z :: cs, i, s, s', c, ms, h, hc, hf => by
    have quiet : ∀ {s : Names} {x : Command}, x.silent s = true → ∀ n m p, x.creates = some (n, m, p) → m ≠ .keep → n = target := fun {s x} hs n m p e hm => by
      unfold Command.silent at hs
      rw [e] at hs
      rcases Bool.or_eq_true_iff.1 hs with h | h
      · rw [(Command.hollow_writes h).2.1] at e; cases e
      · cases m <;> first | exact absurd rfl hm | cases h
    have all : ∀ {cs : List Command} {i : Nat} {s s' : Names} {ms : List String}, Script.steps may others target final i s cs = .ok ([], ms, s') →
        ∀ x ∈ cs, ∀ n m p, x.creates = some (n, m, p) → m ≠ .keep → n = target := by
      intro cs
      induction cs with
      | nil => exact fun _ => nofun
      | cons y cs ih =>
        intro i s s' ms h
        obtain ⟨_, _, _, s1, ns1, ns2, _, h1, h2, e⟩ := steps_cons h
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
        rcases step_silent h1 with ⟨hs, -, -⟩ | ⟨-, hn, -⟩
        · exact List.forall_mem_cons.2 ⟨quiet hs, ih h2⟩
        · exact absurd rfl hn
    obtain ⟨_, _, _, s1, ns1, ns2, _, h1, h2, e⟩ := steps_cons h
    rcases step_silent h1 with ⟨hs, rfl, rfl⟩ | ⟨-, hn, hw⟩
    · cases e
      exact List.forall_mem_cons.2 ⟨quiet hs, steps_makes h2 ((z.passed_same s).1 ▸ hc) hf⟩
    · obtain rfl : ns2 = [] := by
        rcases List.append_eq_singleton_iff.1 e.symm with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hn
        · exact h
      refine List.forall_mem_cons.2 ⟨fun n m p e _ => ?_, all h2⟩
      obtain ⟨-, -, rfl, -, -⟩ := write_spec hw
      rw [(steps_silent h2).1] at hf
      have hm : target ∈ z.writes := Classical.byContradiction fun hm => hc ((lookup_zip_out hm).symm.trans hf)
      cases z <;> cases e <;> exact (List.mem_singleton.1 hm).symm

end

/-! ## What is written, where one query is left -/

theorem Command.rename_target {σ : String → String} : ∀ c : Command, (c.rename σ).target?.isSome = c.target?.isSome
  | .dml .. | .drop .. | .create .. | .set .. | .assert _ | .query .. | .empty .. => rfl
  | .gated _ c => Command.rename_target c

theorem onCopies_lone {ws : List String} : ∀ {cs part : List Command}, (∀ x ∈ onCopies ws part cs, x.target? = none) → onCopies ws part cs = part ++ cs
  | [], part, _ => (List.append_nil part).symm
  | c :: cs, part, h => by
    unfold onCopies at h ⊢
    split at h
    · rename_i hb
      rw [ite_eq_left hb, onCopies_lone h, List.append_assoc]; rfl
    · rename_i hb
      rw [ite_eq_right hb]
      split at h
      · rename_i t ht
        have hc := h (c.rename (toCopy t.name)) (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (by simp))))
        have := (Option.filter_eq_some_iff.1 ht).1
        have := c.rename_target (σ := toCopy t.name)
        simp_all
      · rename_i ht
        rw [onCopies_lone fun x hx => h x (by simp [hx])]; rfl

/-- 意味: 書き加えた後の文。後に続くものを除く。 -/
def Frame.kept (f : Frame) : Command := f.read.lossyAll f.within

theorem written_lone : ∀ {fs : List Frame}, (∀ x ∈ fs.flatMap Frame.written, x.target? = none) → fs.flatMap Frame.written = fs.map Frame.kept
  | [], _ => rfl
  | f :: fs, h => by
    rw [List.flatMap_cons] at h ⊢
    rw [written_lone fun x hx => h x (List.mem_append_right _ hx)]
    unfold Frame.written at h ⊢
    cases ha : f.after with
    | nil => rfl
    | cons a as => rw [ha] at h; exact absurd (h (a.1.loseRows a.2) (by simp)) nofun

/-- **Where no statement that changes rows is left, nothing is written but the losses inside the queries.** -/
theorem plannedOf_lone {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} {k : Known} {cs : List Command}
    (h : ∀ x ∈ plannedOf ws names age outs k cs, x.target? = none) :
    plannedOf ws names age outs k cs = (planOf (aside ws) names age outs k cs).map Frame.kept ∧ ∀ x ∈ cs, x.target? = none := by
  unfold plannedOf at h ⊢
  have h1 : (addedFirst names age k.table).map (fun x => x.1.loseRows x.2) = [] := by
    cases ha : addedFirst names age k.table with
    | nil => rfl
    | cons a as => rw [ha] at h; exact absurd (h (a.1.loseRows a.2) (by simp)) nofun
  rw [h1, List.nil_append] at h ⊢
  have h2 := written_lone h
  rw [h2] at h
  have h3 : ∀ x ∈ onCopies ws [] cs, x.target? = none := fun x hx => by
    rw [← planOf_read (onCopies ws [] cs) k (ws := aside ws) (names := names) (age := age) (outs := outs)] at hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    exact (Command.lossyAll_target _ _).symm.trans (h _ (List.mem_map_of_mem hf))
  have h4 : onCopies ws [] cs = cs := onCopies_lone h3
  rw [h4] at h2 h3
  rw [h4]
  exact ⟨h2, h3⟩

theorem planOf_lasting {ws names : List String} {age : String → Schema.Expiry} (h : ∀ n ∈ names, age n = .never) : ∀ (cs : List Command) (k : Known), (planOf ws names age [] k cs).map Frame.kept = cs
  | [], _ => rfl
  | c :: cs, k => by
    have e1 : addedIn names age [] k = [] := by
      rw [addedIn, List.filter_nil, List.append_nil]
      exact List.flatMap_eq_nil_iff.2 fun n hn => by rw [h n hn]; cases k.table n <;> rfl
    rw [planOf, List.map_cons, planOf_lasting h cs, Frame.kept, e1]
    simp [Command.lossyAll, Command.lossy_nil]

section
variable {may : List String} {others : List (String × String)} {target final : String}

/-- The same statement of the script gives the node in both readings. -/
theorem paired {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} : ∀ {cs : List Command} {k : Known} {i j : Nat} {s s1 s2 : Names} {c c' : Node} {ms ms' : List String},
    Script.steps may others target final i s cs = .ok ([c'], ms', s1) → Script.steps may others target final j s ((planOf ws names age outs k cs).map Frame.kept) = .ok ([c], ms, s2) →
    (∀ x ∈ cs, x.target? = none) → (∀ x ∈ cs, ∀ f ∈ outs, x.touches f.table = true → ws.contains f.table = true) → (∀ n ∈ names, k.table n = none) → (∀ n ∈ names, s.has.lookup n ≠ some true) →
    (∀ f ∈ outs, k.used f.table = false) → ∃ x ∈ cs, ∃ q, x.asks = some q ∧ c'.stmt = q.rename s.now ∧ c.stmt = (q.lossy outs).rename s.now
  | [], _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | z :: cs, k, i, j, s, s1, s2, c, c', ms, ms', h1, h2, ht, hw, hk, hh, hu => by
    have hin : addedIn names age outs k = outs := by
      unfold addedIn
      rw [List.flatMap_eq_nil_iff.2 fun n hn => by rw [hk n hn]; rfl, List.filter_eq_self.2 fun f hf => by simp [hu f hf]]; rfl
    rw [planOf, List.map_cons, hin] at h2
    have hz : (Frame.kept ⟨z, [outs], addedAfter names age k z⟩) = z.lossy outs := rfl
    rw [hz] at h2
    obtain ⟨_, _, _, t1, ns1, ns1', _, a1, a2, e1⟩ := steps_cons h1
    obtain ⟨_, _, _, t2, ns2, ns2', _, b1, b2, e2⟩ := steps_cons h2
    obtain ⟨p1, p2, p3, -⟩ := z.lossy_kind outs
    have hsil : (z.lossy outs).silent s = z.silent s := by unfold Command.silent; rw [p1, p2]
    have hpass : (z.lossy outs).passed s = z.passed s := by cases z <;> rfl
    have one : ∀ {a b : List Node} {x : Node}, [x] = a ++ b → a ≠ [] → a = [x] := fun e hn => by
      rcases List.append_eq_singleton_iff.1 e.symm with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hn
      · exact h
    rcases step_silent a1 with ⟨hs, rfl, rfl⟩ | ⟨hs, hn, hw1⟩
    · rcases step_silent b1 with ⟨-, rfl, rfl⟩ | ⟨hs', -⟩
      · cases e1; cases e2
        rw [hpass] at b2
        obtain ⟨x, hx, q, r1, r2, r3⟩ := paired a2 b2 (fun x hx => ht x (.tail _ hx)) (fun x hx => hw x (.tail _ hx)) (fun n hn => by show z.leaves n (k.table n) = none; rw [hk n hn]; exact Command.silent_leaves hs (hh n hn))
          (fun n hn => Command.passed_has (hh n hn) z) fun f hf => by
            show (k.used f.table || z.touches f.table && !ws.contains f.table) = false
            rw [hu f hf]
            cases e : z.touches f.table with
            | false => rfl
            | true => rw [hw z (.head _) f hf e]; rfl
        have hnow : (z.passed s).now = s.now := by funext n; unfold Names.now; rw [(z.passed_same s).1]
        exact ⟨x, .tail _ hx, q, r1, hnow ▸ r2, hnow ▸ r3⟩
      · rw [hsil, hs] at hs'; cases hs'
    · rcases step_silent b1 with ⟨hs', -⟩ | ⟨-, hn', hw2⟩
      · rw [hsil, hs] at hs'; cases hs'
      · obtain rfl := one e1 hn
        obtain rfl := one e2 hn'
        obtain ⟨q, r1, r2⟩ := Command.asks_node (ht z (.head _)) (write_spec hw1).1.symm
        obtain ⟨q', r3, r4⟩ := Command.asks_node (p3.trans (ht z (.head _))) (write_spec hw2).1.symm
        rw [Command.asks_lossy, r1] at r3
        cases r3
        exact ⟨z, .head _, q, r1, r2, r4⟩

end

theorem nodes_ends {helpers : List String} {start : Names} {target final : String} {cs : List Command} {ns : List Node} {ms : List String} (h : Script.nodes helpers start target final cs = .ok (ns, ms)) :
    ∃ s', Script.steps (target :: helpers) [] target final 0 start cs = .ok (ns, ms, s') ∧ (∀ c ∈ start.cur, c.2 ≠ final) ∧ (∀ c ∈ start.types, (start.cur.lookup c.1).isSome = true) ∧
      s'.cur.lookup target = some final := by
  unfold Script.nodes at h
  simp only [bind, Except.bind, noScript, refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  cases h
  rename_i h1 _ v h2 h3 _ _
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h1
  exact ⟨_, h2, fun c hc => (h1.1.1.2 c hc).2, fun c hc => h1.1.2 c hc, Classical.not_not.1 h3⟩

end Flowtract.GoogleSql.Tree
