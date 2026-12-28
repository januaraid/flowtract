import Flowtract.GoogleSql.Tree.Script.PlannedTurns
import Flowtract.GoogleSql.Tree.Script.Followed
import Flowtract.GoogleSql.Tree.Script.OnlyTrue

/-!
# Flowtract.GoogleSql.Tree.Script.Unlost — a run in which nothing is lost is one of the runs in which rows can go

`Script.free_of`: where the script changes no table that others write, every run of the statements as they were read is a run of `Script.Free`. With `script_free` and `plan_free`, the
written statements permit it although Flowtract wrote statements for expiring rows among them.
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

theorem Command.rename_id : ∀ c : Command, c.rename (id : String → String) = c
  | .dml t d => by simp only [Command.rename, Dml.rename_id]; rfl
  | .create .. | .assert _ | .query .. => by simp only [Command.rename, Stmt.rename, Scan.rename_id]
  | .set .. => by simp only [Command.rename, Stmt.rename, Scan.rename_id]; exact congrArg (Command.set · _) (List.map_id _)
  | .empty .. | .drop .. => rfl
  | .gated f c => by simp only [Command.rename, Command.rename_id c, id]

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

/-- One statement that finds every row is one of those that can miss some. -/
theorem Step.Ev.free {x : Timed} (hs : A.shares x.read = false) {res} (h : Step.Ev (meaning D (W x.node) x.node) E (S x.node) st x.read res) :
    match res with
    | .ok s => ∃ C1, Step.Free D W E S A st C x (.ok (s, C1))
    | .error e => Step.Free D W E S A st C x (.error e) := by
  have all : ∀ {T : Tables} {r}, Command.Ev (meaning D (W x.node) x.node) T x.read r → x.read.Free (meaning D (W x.node) x.node) (W x.node).env.now (A.now C st) T r := fun h1 =>
    ⟨fun _ => true, id, x.read, _, (Command.rename_id _).symm, Command.only_true _, ⟨fun _ _ _ h => .inl h, fun _ h => h, fun _ _ => .rfl⟩, fun _ _ _ h => h, h1⟩
  rcases h.parts with ⟨rs, h1, h2, rfl⟩ | ⟨e, h1, h2, rfl⟩ | h1
  · exact ⟨_, by have := Step.Free.run (S := S) (A := A) (C := C) h1 (all h2); rwa [hs] at this⟩
  · exact .fail h1 (all h2)
  · cases res with
    | ok s => exact ⟨_, .idle h1⟩
    | error e => exact .refused h1

theorem Known.through_append (ws : List String) (k : Known) (as bs : List Block) : k.through ws (as ++ bs) = (k.through ws as).through ws bs := List.foldl_append

/-- 意味: 文の並びが、読んだ文に付けた時点の名前と、属する SQL の文。 -/
abbrev Standing := Block × Option Target × List String

abbrev Standing.timed (x : Standing) : Timed := x.1.timed x.2.1 x.2.2

theorem Firm.after (hD : Aging.Free D) {b : Block} (h : Knows A E k C st) (hf : Firm A k st) (hb : EnoughAt A E k b) {s : State}
    (h1 : Step.Worn D E S st b (.ok s)) : Firm A (k.after A.shared b.read) s := by
  refine ⟨fun n t g ht hg => ?_, fun n ha => ?_⟩
  · by_cases hs : b.read.isBeside = true
    · rw [Known.beside hs] at ht; exact hf.sound n t g ht hg
    · obtain ⟨l, h2, rfl⟩ := hb.goes (Bool.eq_false_iff.2 hs) n t g ht hg
      exact (hb.loses l h2).2.2
  · have := Command.leaves_spans hb.sound (Command.lossyAll_assigns.trans (hb.assigns n ha)) (Step.worn_ev hD h1) (h.tracks n ha) (hf.spans n ha)
    rwa [Command.lossyAll_leaves] at this

/-- **A run in which nothing is lost is one of those in which rows can go anywhere**, where the script changes no table that others write.

題名: 読んだ文の並びの、行が 1 つも消えない実行は、どれも、行がどこで消えてもよい実行の 1 つである。書き加えたものが足りていて、ほかの者も書くテーブルの行を、スクリプトが変えなければ

変数:
* `A` — どのテーブルの行が消えうるか
* `xs` — 読んだ文のそれぞれに、書き加えるものと、時点の名前と、属する SQL の文を付けたもの
* `k`、`C`、`st` — 最初の文の前に分かっていることと、テーブルの列と、状態
* `hf` — 分かっているテーブルの行の長さが、列の数と同じである
* `ho` — スクリプトの外のテーブルの行は、期限の規則に使える形をしている -/
theorem Script.free_of (hD : Aging.Free D) (hA : A.Fair S) : ∀ {xs : List Standing} {k : Known} {C : Shapes} {st : State} {res}, Knows A E k C st → Firm A k st → Enough A E k (xs.map (·.1)) →
    (∀ x ∈ xs, x.1.On W ∧ x.1.read.only (noCopy A.shared) = true ∧ A.shares x.1.read = false ∧ (∀ u, x.2.1 = some u → u.name ∉ A.shared) ∧ A.Outer (S x.1.node)) →
    Script.EvAt E st (withMoment S (fun m => meaning D (W m) m) (xs.map (·.1.node)) (xs.map (·.1.read))) res → Script.Free D W E S A st C (xs.map Standing.timed) res
  | [], _, _, _, _, _, _, _, _, h => by cases h; exact .done
  | x :: xs, k, C, st, res, h, hf, ⟨hb, he⟩, hp, h1 => by
    obtain ⟨hW, ho, hs, hu, hO⟩ := hp x (.head _)
    have d1 := h.dated hf hO
    have meets : A.Meets S st x.timed := fun u a b => absurd b (hu u a)
    cases h1 with
    | next h2 h3 =>
      obtain ⟨C1, h4⟩ := Step.Ev.free (x := x.timed) (A := A) (C := C) hs h2
      obtain ⟨s, a1, a2, a3, -⟩ := h.step hD hA hb hW ho d1 h4
      simp only [hs, Bool.false_eq_true, ite_false] at a2
      subst a2
      have f1 := hf.after hD h hb a1
      refine .next d1 meets h4 (a3.dated f1 hO) ?_ (Script.free_of hD hA a3 f1 he (fun y h => hp y (.tail _ h)) h3)
      unfold Wear.Gap
      split
      · rfl
      · exact fun _ => .inl rfl
    | stop h2 => exact .stop d1 meets (Step.Ev.free (x := x.timed) (A := A) (C := C) hs h2)
end

end Flowtract.GoogleSql.Tree
