import Flowtract.GoogleSql.Tree.Script.PlannedTurns
import Flowtract.GoogleSql.Tree.Script.Followed
import Flowtract.GoogleSql.Tree.Script.OnlyTrue

/-!
# Flowtract.GoogleSql.Tree.Script.Unlost — a statement that loses nothing is one of those in which rows can go

`Step.Ev.free`: a step of the statements as they were read is a step of `Script.Free`. `Knows.dated`: the rows that it finds have the form which the rule of an expiration needs, because
every row has a place for every column (`Firm`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World Row)

/-! ## The rows that a statement leaves have a value place for every column -/

section
variable {M : Meaning} {E : String → Option Bool} {T : Tables} {st st' : State} {n : String} {now : Option Target}

theorem Dml.sound_whole {t : Target} {d : Dml} (h : d.sound t = true) : d.Whole t := by
  cases d with
  | insert src => exact fun s hs => by simpa using List.all_eq_true.1 h s hs
  | update c sets => simp only [Dml.sound, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2
  | merge s on cs =>
    intro c hc es he
    simp only [Dml.sound, Bool.and_eq_true] at h
    have := List.all_eq_true.1 h.2 c hc
    simp only [he, Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at this
    exact this.2.1
  | _ => trivial

/-- What a statement writes under a name that is no variable is one table, of the columns that are known after it. -/
theorem Command.wrote {t : Target} : ∀ {c : Command}, c.sound = true → c.assigns n = false → (∀ p, c.creates = some (n, .keep, p) → now = none) → n ∈ c.writes → c.leaves n now = some t →
    c.writes = [n] ∧ (c.Writes t ∨ c.Keeps t)
  | .dml u d, hs, _, _, hw, hl => by
    obtain rfl := List.mem_singleton.1 hw
    simp only [Command.leaves, ite_true, Option.some.injEq] at hl
    subst hl
    simp only [Command.sound, Bool.and_eq_true] at hs
    exact ⟨rfl, .inl ⟨rfl, rfl, rfl, Dml.sound_whole hs.2⟩⟩
  | .create m mode p q, _, _, hk, hw, hl => by
    obtain rfl := List.mem_singleton.1 hw
    by_cases hm : mode = .keep
    · subst hm
      rw [hk p rfl] at hl
      simp only [Command.leaves, ite_true, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false, Option.some.injEq] at hl
      subst hl
      exact ⟨rfl, .inr ⟨rfl, by simp only [Target.types, fresh_types, Stmt.types, List.filterMap_map]; rfl, by simp [fresh_length]⟩⟩
    · simp only [Command.leaves, ite_true, hm, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, Option.some.injEq] at hl
      subst hl
      exact ⟨rfl, .inl ⟨rfl, hm, by simp only [Target.types, fresh_types, Stmt.types, List.filterMap_map]; rfl, by simp [fresh_length]⟩⟩
  | .empty m mode p cs, _, _, hk, hw, hl => by
    obtain rfl := List.mem_singleton.1 hw
    by_cases hm : mode = .keep
    · subst hm
      rw [hk p rfl] at hl
      simp only [Command.leaves, ite_true, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false, Option.some.injEq] at hl
      subst hl
      exact ⟨rfl, .inr rfl⟩
    · simp only [Command.leaves, ite_true, hm, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, Option.some.injEq] at hl
      subst hl
      exact ⟨rfl, .inl ⟨rfl, hm⟩⟩
  | .set ns q, _, ha, _, hw, _ => by
    have hw : n ∈ ns := hw
    simp [Command.assigns, hw] at ha
  | .gated f c, hs, ha, _, hw, hl => by
    simp only [Command.sound, Bool.and_eq_true] at hs
    have hk : ∀ p, c.creates = some (n, .keep, p) → now = none := fun p h => by
      cases c <;> cases h <;> simp [Command.kept] at hs
    obtain ⟨a, b⟩ := Command.wrote hs.1 ha hk hw hl
    exact ⟨a, .inl (b.resolve_right fun h => by cases c <;> first | exact h | simp [Command.kept] at hs)⟩
  | .drop .., _, _, _, hw, _ | .assert _, _, _, _, hw, _ | .query .., _, _, _, hw, _ => by cases hw

/-- 意味: 状態 `st` のテーブル `n` の行の長さが、知っている列 `now` の数と同じであること。 -/
def Spans (n : String) (now : Option Target) (st : State) : Prop := ∀ rows t, st.lookup n = some (some rows) → now = some t → ∀ r ∈ rows, r.length = t.cols.length

theorem Command.leaves_spans {c : Command} (hs : c.sound = true) (ha : c.assigns n = false) (h : Step.Ev M E T st c (.ok st')) (ht : Tracks E n now st) (hw : Spans n now st) :
    Spans n (c.leaves n now) st' := by
  cases h with
  | run h1 h2 =>
    rename_i rs
    by_cases hn : n ∈ c.writes
    · intro rows t hr hl
      obtain ⟨a, b⟩ := Command.wrote hs ha (fun p hp => by
        cases hno : now with
        | none => rfl
        | some t =>
          exfalso
          have h3 := ht.there t hno p
          cases c <;> cases hp
          all_goals exact h1.elim nofun fun h => h h3) hn hl
      have : ∃ K, rs = [K] ∧ ∀ r ∈ K, r.length = t.cols.length := by
        rcases b with b | b
        · obtain ⟨K, e, k⟩ := command_fits h2 b; exact ⟨K, e, fun r h => (k r h).1⟩
        · obtain ⟨-, K, e, k⟩ := command_keeps h2 b; exact ⟨K, e, fun r h => (k r h).1⟩
      obtain ⟨K, rfl, k⟩ := this
      rw [a] at hr
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hr
      exact hr ▸ k
    · have hd : n ∉ c.dropped := fun h => by
        cases c with
        | drop => exact h1
        | gated f c =>
          simp only [Command.sound, Bool.and_eq_true] at hs
          cases c <;> first | (cases h; done) | exact absurd hs.2 (by simp [Command.kept])
        | _ => cases h
      rw [Command.leaves_apart hn hd]
      have key : ∀ (ws : List String) (rs : List (Option (List (List Value)))), n ∉ ws → (ws.zip rs ++ st).lookup n = st.lookup n := by
        intro ws
        induction ws with
        | nil => intro _ _; rfl
        | cons w ws ih =>
          intro rs h
          cases rs with
          | nil => rfl
          | cons r rs =>
            rw [List.zip_cons_cons, List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.2 fun e => h (List.mem_cons.2 (.inl e))]
            exact ih rs fun h' => h (.tail _ h')
      exact fun rows t hr => hw rows t (key _ _ hn ▸ hr)
  | @keep _ m p h1 h2 =>
    intro rows t hr hl
    obtain ⟨u, hu, -⟩ := ht.made rows hr
    refine hw rows t hr ?_
    rw [hu] at hl ⊢
    cases c <;> cases h1
    all_goals
      simp only [Command.leaves, decide_true, Option.isSome_some, Bool.and_self, ite_true, ite_self] at hl
      exact hl
  | @drop m q h1 =>
    intro rows t hr hl
    by_cases e : m = n
    · subst e; simp [List.lookup] at hr
    · simp only [Command.leaves, ite_eq_right e] at hl
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm e)] at hr
      exact hw rows t hr hl
end

/-! ## The run -/

theorem Target.rename_id (t : Target) : t.rename (id : String → String) = t := rfl

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear} {k : Known} {C : Shapes} {st : State}

/-- 意味: スクリプトの外のテーブルの行が、期限で消えうるなら、どの文の時点でも、期限の規則に使える形をしていること。ほかから分かるもの（`A.given`）は除く。 -/
def Wear.Outer (A : Wear) (T : Tables) : Prop := ∀ n f t, ¬ A.given n → A.out n = some f → T n (.ok t) → f.Full t

/-- 意味: 分かっているテーブルのうち、行の消えうるものの列が、どれも値を持つ列で、行の長さが列の数と同じであること。 -/
structure Firm (A : Wear) (k : Known) (st : State) : Prop where
  sound : ∀ n t g, k.table n = some t → A.goes t = some g → t.Sound
  spans : ∀ n, A.age n ≠ .never → Spans n (k.table n) st

/-- What is known of the tables of the script says that their rows can be read by the rule of the age. -/
theorem Knows.dated (h : Knows A E k C st) (hf : Firm A k st) {T : Tables} (ho : A.Outer T) : A.Dated C st T := by
  intro n f t hg hnow hT
  cases hl : st.lookup n with
  | none =>
    simp only [Wear.now, hl, Option.isSome_none, Bool.false_eq_true, ite_false] at hnow
    simp only [State.tables, hl] at hT
    exact ho n f t (hg hl) hnow hT
  | some c =>
    cases c with
    | none => simp only [State.tables, hl] at hT; cases hT
    | some rows =>
      simp only [State.tables, hl] at hT
      cases hT
      have ha : A.age n ≠ .never := fun e => by
        simp only [Wear.now, hl, Option.isSome_some, ite_true, e] at hnow; cases hC : C n <;> simp [hC, Fading.of_never] at hnow
      obtain ⟨u, h4, -⟩ := (h.tracks n ha).made rows hl
      have hn : u.name = n := (h.calls n u h4)
      simp only [Wear.now, hl, Option.isSome_some, ite_true, h.shape n rows u ha hl h4] at hnow
      have hnow : Fading.of n (u.cols.map fun c => (c.name, c.type)) (A.age n) = some f := hnow
      have hs := hf.sound n u f h4 (by unfold Wear.goes Target.fading; rw [hn]; exact hnow)
      intro r hr i
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
      rw [Fading.of_places hs.types hnow i, ← hf.spans n ha rows u hl h4 v hv]
      by_cases hi : i < v.length <;> simp [store, hi]

/-- **What a statement finds of a table outside, when some of its rows are gone already.** Rows can be gone only from a table that expires and that the statement does not name as one it changes.

意味: 時点 `now` の文 `c` の見つけるテーブル `n` の内容 `T'` が、内容 `T` のとおりであるか、`out` によって消えうる行のいくつかを除いたものであること。除いてよいのは、文がそれ自身で読むもの（`Command.itself`）のほかである。 -/
def Thins (out : String → Option Fading) (now : Int) (c : Command) (T T' : Tables) (n : String) : Prop :=
  (∀ r, T' n r ↔ T n r) ∨ ∃ f, out n = some f ∧ n ∉ c.itself ∧ ∀ r, T' n r → T n r ∨ ∃ t t', r = .ok t' ∧ T n (.ok t) ∧ Lost (f.May now) t t'

/-- One statement that finds the tables outside with every row, or without some that can be gone, is one of those that can miss some. -/
theorem Step.Ev.free {x : Timed} {T' : Tables} (hs : A.shares x.read = false) (hT : ∀ n, st.lookup n = none → Thins A.out (W x.node).env.now x.read (S x.node) T' n) (hw : A.out Core.workName = none) {res}
    (h : Step.Ev (meaning D (W x.node) x.node) E T' st x.read res) :
    match res with
    | .ok s => ∃ C1, Step.Free D W E S A st C x (.ok (s, C1))
    | .error e => Step.Free D W E S A st C x (.error e) := by
  have all : ∀ {r}, Command.Ev (meaning D (W x.node) x.node) (st.tables T') x.read r → x.read.Free (meaning D (W x.node) x.node) (W x.node).env.now (A.now C st) (st.tables (S x.node)) r := fun h1 => by
    refine ⟨fun _ => true, id, x.read, _, (Command.rename_id _).symm, Command.only_true _, ⟨fun n _ r h2 => ?_, fun r h2 => ?_, fun _ _ => .rfl⟩, fun m hm r h2 => ?_, h1⟩
    · cases hl : st.lookup n with
      | some c => exact .inl (by simp only [State.tables, id, hl] at h2 ⊢; cases c <;> exact h2)
      | none =>
        simp only [State.tables, hl, id, Wear.now, Option.isSome_none, Bool.false_eq_true, ite_false] at h2 ⊢
        rcases hT n hl with h3 | ⟨f, h3, -, h4⟩
        · exact .inl ((h3 r).1 h2)
        · exact (h4 r h2).imp id fun ⟨t, t', a, b, c⟩ => ⟨f, t, t', h3, a, b, c⟩
    · cases hl : st.lookup Core.workName with
      | some c => simp only [State.tables, hl] at h2 ⊢; cases c <;> exact h2
      | none =>
        simp only [State.tables, hl] at h2 ⊢
        rcases hT _ hl with h3 | ⟨f, h3, -⟩
        · exact (h3 r).1 h2
        · rw [hw] at h3; cases h3
    · cases hl : st.lookup m with
      | some c => simp only [State.tables, id, hl] at h2 ⊢; cases c <;> exact h2
      | none =>
        simp only [State.tables, hl, id] at h2 ⊢
        rcases hT m hl with h3 | ⟨_, -, h3, -⟩
        · exact (h3 r).1 h2
        · exact absurd hm h3
  rcases h.parts with ⟨rs, h1, h2, rfl⟩ | ⟨e, h1, h2, rfl⟩ | h1
  · exact ⟨_, by have := Step.Free.run (S := S) (A := A) (C := C) h1 (all h2); rwa [hs] at this⟩
  · exact .fail h1 (all h2)
  · cases res with
    | ok s => exact ⟨_, .idle h1⟩
    | error e => exact .refused h1

theorem Firm.after (hD : Aging.Free D) {b : Block} (h : Knows A E k C st) (hf : Firm A k st) (hb : EnoughAt A E k b) {s : State}
    (h1 : Step.Worn D E S st b (.ok s)) : Firm A (k.after A.shared b.read) s := by
  refine ⟨fun n t g ht hg => ?_, fun n ha => ?_⟩
  · by_cases hs : b.read.isBeside = true
    · rw [Known.beside hs] at ht; exact hf.sound n t g ht hg
    · obtain ⟨l, h2, rfl⟩ := hb.goes (Bool.eq_false_iff.2 hs) n t g ht hg
      exact (hb.loses l h2).2.2
  · have := Command.leaves_spans hb.sound (Command.lossyAll_assigns.trans (hb.assigns n ha)) (Step.worn_ev hD h1) (h.tracks n ha) (hf.spans n ha)
    rwa [Command.lossyAll_leaves] at this
end

end Flowtract.GoogleSql.Tree
