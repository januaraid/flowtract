import Flowtract.GoogleSql.Tree.Script.Free

/-!
# Flowtract.GoogleSql.Tree.Script.Planned — what is written is enough for a run in which rows go wherever they can

`Enough` is what has to be true of the additions to a list of statements so that nothing is left out. `Script.free_worn`: with such a plan, every run of `Script.Free` is one of
`Script.Worn`, for which `Script.worn_ev` says that the written statements permit it; `Script.free_among` is the same with tables that others write.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-! ## The plan -/

/-- 意味: 期限 `e` のテーブル `now` から消えうる行。 -/
abbrev Wear.goes (A : Wear) (t : Target) : Option Fading := t.fading (A.age t.name)

/-- 意味: 文が、テーブル `n` を書くか消すこと。 -/
def Command.touches (c : Command) (n : String) : Bool := c.writes.contains n || c.dropped.contains n

/-- What is known of the tables before a statement.

意味: 文の前に分かっていること。
* `table` — スクリプトが作るか変えたか、初めから在ると分かっているテーブル
* `used` — スクリプトが書いたか消したこと
* `has` — テーブルが在るかどうか。分からなければ「なし」 -/
structure Known where
  table : String → Option Target
  used : String → Bool
  has : String → Option Bool

/-- 意味: 文の後に、テーブル `n` が在るかどうか。`h` は、文の前のもの。 -/
def Command.stands (n : String) (h : Option Bool) (c : Command) : Option Bool :=
  if c.dropped.contains n then some false else if c.writes.contains n then some true else h

/-- 意味: 文の後に分かっていること。ほかの者も書くテーブルは、スクリプトの中に残らない。 -/
def Known.after (ws : List String) (k : Known) (c : Command) : Known where
  table n := c.leaves n (k.table n)
  used n := k.used n || c.touches n && !ws.contains n
  has n := if ws.contains n then k.has n else c.stands n (k.has n)

/-- 意味: スクリプトの中で行が消えうるか、外でその行が消えうるテーブル。 -/
def Wear.minds (A : Wear) (n : String) : Prop := A.age n ≠ .never ∨ A.out n ≠ none

/-- 意味: 読んだ文 1 つに書き加えるものが、分かっていること `k` について、足りていて、余計でないこと。 -/
structure EnoughAt (A : Wear) (E : String → Option Bool) (k : Known) (b : Block) : Prop where
  only : ∀ g ∈ b.within.flatten, noCopy A.shared g.table = true → (∃ t, k.table g.table = some t ∧ A.goes t = some g) ∨ (k.used g.table = false ∧ A.out g.table = some g)
  mine : ∀ n t g, k.table n = some t → A.goes t = some g → g ∈ b.within.flatten
  theirs : ∀ n g, k.used n = false → A.out n = some g → g ∈ b.within.flatten
  whole : ∀ g ∈ b.within.flatten, g.table ≠ Core.workName
  sound : (b.read.lossyAll b.within).sound = true
  beside : b.read.isBeside = true → b.after = []
  goes : b.read.isBeside = false → ∀ n t g, b.read.leaves n (k.table n) = some t → A.goes t = some g → ∃ l ∈ b.after, l.table = t
  loses : ∀ l ∈ b.after, b.read.leaves l.table.name (k.table l.table.name) = some l.table ∧ A.goes l.table = some l.fading ∧ l.table.Sound
  assigns : ∀ n, A.age n ≠ .never → b.read.assigns n = false
  known : ∀ n p, b.read.creates = some (n, .keep, p) → A.minds n → n ∉ A.shared → (k.has n).or (if p then some false else none) ≠ none
  outer : ∀ n p, b.read.creates = some (n, .keep, p) → A.out n ≠ none → n ∉ A.shared → k.has n = some false ∨ k.used n = true
  shared : ∀ n ∈ A.shared, A.out n ≠ none → b.read.touches n = true → (∃ u, b.read.target? = some u ∧ u.name = n) ∨ ∃ p, b.read.creates = some (n, .keep, p) ∧ E n = some true

/-- 意味: 読んだ文のどれについても、書き加えるものが、足りていて、余計でないこと。 -/
def Enough (A : Wear) (E : String → Option Bool) : Known → List Block → Prop
  | _, [] => True
  | k, b :: bs => EnoughAt A E k b ∧ Enough A E (k.after A.shared b.read) bs

/-! ## What is known is so -/

/-- 意味: 分かっていること `k` が、実行の状態 `st` と、スクリプトの作ったテーブルの列 `C` に合うこと。 -/
structure Knows (A : Wear) (E : String → Option Bool) (k : Known) (C : Shapes) (st : State) : Prop where
  tracks : ∀ n, A.age n ≠ .never → Tracks E n (k.table n) st
  calls : ∀ n, Calls n (k.table n)
  shape : ∀ n rows t, A.age n ≠ .never → st.lookup n = some (some rows) → k.table n = some t → C n = some (t.cols.map fun c => (c.name, c.type))
  still : ∀ n t, st.lookup n = none → k.table n = some t → A.goes t = none
  start : ∀ n, A.age n ≠ .never → E n = some true → st.lookup n = none → k.table n ≠ none
  has : ∀ n, A.minds n → n ∉ A.shared → ((st.lookup n).map (·.isSome)).or (E n) = k.has n
  used : ∀ n, A.out n ≠ none → (k.used n = false ↔ st.lookup n = none)
  shared : ∀ n ∈ A.shared, A.out n ≠ none → st.lookup n = none

section
variable {A : Wear} {E : String → Option Bool} {k : Known} {C : Shapes} {st : State} {b : Block}

theorem Wear.goes_age {t : Target} {g : Fading} (h : A.goes t = some g) : A.age t.name ≠ .never := fun e => by
  rw [Wear.goes, e] at h; exact absurd h (by simp [Target.fading, Fading.of_never])

theorem Fading.of_table {n : String} {cols} {e} {f : Fading} (h : Fading.of n cols e = some f) : f.table = n := by
  unfold Fading.of at h; split at h <;> cases h <;> rfl

/-- **The additions to a statement name exactly the rows that can go.** Only tables with rows are spoken of. -/
theorem Knows.agree (h : Knows A E k C st) (hb : EnoughAt A E k b) (ho : ∀ n f, A.out n = some f → f.table = n) {T : Tables} {n : String} (hn : noCopy A.shared n = true) {t} (ht : st.tables T n (.ok t)) :
    (∀ g ∈ b.within.flatten, g.table = n → A.now C st n = some g) ∧ ∀ f, A.now C st n = some f → f ∈ b.within.flatten ∧ f.table = n := by
  cases hl : st.lookup n with
  | none =>
    have hnow : A.now C st n = A.out n := by simp [Wear.now, hl]
    rw [hnow]
    refine ⟨fun g hg e => ?_, fun f hf => ⟨hb.theirs n f ((h.used n (by rw [hf]; exact nofun)).2 hl) hf, ho n f hf⟩⟩
    subst e
    rcases hb.only g hg hn with ⟨u, h1, h2⟩ | ⟨-, h2⟩
    · rw [h.still _ u hl h1] at h2; cases h2
    · exact h2
  | some c =>
    cases c with
    | none => simp only [State.tables, hl] at ht; cases ht
    | some rows =>
      have hnow : A.now C st n = (C n).bind fun cols => Fading.of n cols (A.age n) := by simp [Wear.now, hl]
      have key : ∀ {u}, A.age n ≠ .never → k.table n = some u → A.now C st n = A.goes u := fun {u} ha hu => by
        rw [hnow, h.shape n rows u ha hl hu, Wear.goes, h.calls n u hu]
        show Fading.of n _ _ = Fading.of u.name _ _
        rw [h.calls n u hu]
      refine ⟨fun g hg e => ?_, fun f hf => ?_⟩
      · subst e
        rcases hb.only g hg hn with ⟨u, h1, h2⟩ | ⟨h1, h2⟩
        · have ha := Wear.goes_age h2
          rw [h.calls _ u h1] at ha
          rw [key ha h1, h2]
        · rw [(h.used _ (by rw [h2]; exact nofun)).1 h1] at hl; cases hl
      · have ha : A.age n ≠ .never := fun e => by rw [hnow, e] at hf; cases hC : C n <;> simp [hC, Fading.of_never] at hf
        obtain ⟨u, hu, -⟩ := (h.tracks n ha).made rows hl
        have h2 := (key ha hu).symm.trans hf
        exact ⟨hb.mine n u f hu h2, (Target.fading_table h2).trans (h.calls n u hu)⟩
end

/-! ## One statement -/

section
variable {M : Meaning} {now : Int} {L : String → Option Fading} {T : Tables} {c : Command} {ess : List (List Fading)}

/-- 題名: どの走査も、消えうる行を欠いてよい実行の文は、書き加えたところで行を欠いてよい文である

変数:
* `L` — テーブルごとの、消えうる行
* `ess` — 書き加えたもの
* `h1` — 読むテーブルのどれについても、書き加えたものは、消えうる行と同じである
* `h2` — 行は、分割の列に日付か時刻を持つ -/
theorem Command.Free.worn {res} (h : c.Free M now L T res) {q : String → Bool} (hq : c.only q = true) (h1 : ∀ n t, q n = true → T n (.ok t) →
      (∀ g ∈ ess.flatten, g.table = n → L n = some g) ∧ ∀ f, L n = some f → f ∈ ess.flatten ∧ f.table = n)
    (h2 : ∀ n t f, q n = true → L n = some f → T n (.ok t) → f.Full t) (h3 : ∀ g ∈ ess.flatten, g.table ≠ Core.workName) : c.Worn M now ess T res := by
  obtain ⟨p, base, c', T', rfl, k1, k2, k3, k4⟩ := h
  have k5 : c'.only (fun n => p n && q (base n)) = true := Command.rename_both (r := fun n => p n && q (base n)) (fun n h k => Bool.and_eq_true_iff.2 ⟨h, k⟩) k1 hq
  have full : ∀ n, (p n && q (base n)) = true → ∀ g ∈ ess.flatten, g.table = base n → ∀ t, T (base n) (.ok t) → g.Full t := by
    intro n hn g hg e t ht
    simp only [Bool.and_eq_true] at hn
    exact h2 _ t g hn.2 ((h1 _ t hn.2 ht).1 g hg e) ht
  refine ⟨_, base, c', T', rfl, k5, ⟨fun n hn r hr => ?_, full, k2.work, fun n hn => ?_, h3⟩, k3, k4⟩
  · have hn' := hn
    simp only [Bool.and_eq_true] at hn'
    have find : ∀ {t}, T (base n) (.ok t) → ess.flatten.find? (·.table = base n) = L (base n) := by
      intro t ht
      obtain ⟨a, b⟩ := h1 _ t hn'.2 ht
      cases h4 : ess.flatten.find? (·.table = base n) with
      | some g => exact (a g (List.mem_of_find?_eq_some h4) (by simpa using List.find?_some h4)).symm
      | none =>
        cases h5 : L (base n) with
        | none => rfl
        | some f => obtain ⟨b1, b2⟩ := b f h5; exact absurd b2 (by simpa using List.find?_eq_none.1 h4 f b1)
    rcases k2.tables n hn'.1 r hr with h4 | ⟨f, t, t', h4, rfl, h5, h6⟩
    · cases r with
      | error e => split <;> simp_all
      | ok t =>
        rw [find h4]
        cases h7 : L (base n) with
        | none => exact h4
        | some f => exact ⟨t, h4, fun g hg e => full n hn g hg e t h4, .none t⟩
    · rw [find h5, h4]
      exact ⟨t, h5, fun g hg e => full n hn g hg e t h5, h6⟩
  · simp only [Bool.and_eq_true] at hn
    exact k2.apart n hn.1
end

/-! ## What a statement changes -/

theorem Command.shape_apart {c : Command} {n : String} (h : n ∉ c.writes) {x} (hx : c.shape? = some x) : x.1 ≠ n := by
  induction c with
  | gated f c ih => exact ih h hx
  | dml | create | empty => cases hx; exact fun e => h (by simp [Command.writes, ← e])
  | _ => cases hx

theorem Command.leaves_made {c : Command} {n : String} {now : Option Target} (hc : c.sound = true) (hw : n ∈ c.writes) (ha : c.assigns n = false)
    (hk : ∀ p, c.creates = some (n, .keep, p) → now = none) : ∃ t, c.leaves n now = some t ∧ c.shape? = some (n, t.cols.map fun c => (c.name, c.type)) := by
  have fresh_shape : ∀ cs : List Col, (fresh 1 cs).map (fun c => (c.name, c.type)) = cs.map fun c => (c.name, c.type) := by
    intro cs
    simp only [fresh, List.map_map]
    conv => rhs; rw [← List.zipIdx_map_fst 0 cs, List.map_map]
    rfl
  induction c with
  | gated f c ih =>
    simp only [Command.sound, Bool.and_eq_true] at hc
    refine ih hc.1 hw ha fun p h => ?_
    cases c <;> first | (cases h; done) | exact absurd hc.2 (by simp [Command.kept])
  | dml t d => cases List.mem_singleton.1 hw; exact ⟨t, by simp [Command.leaves], rfl⟩
  | create m mode p q =>
    cases List.mem_singleton.1 hw
    have h2 : (decide (mode = .keep) && now.isSome) = false := by
      by_cases hm : mode = .keep
      · subst hm; rw [hk p rfl]; rfl
      · simp [hm]
    refine ⟨_, by simp only [Command.leaves, ite_true, h2]; rfl, ?_⟩
    rw [fresh_shape, List.map_map]; rfl
  | empty m mode p cs =>
    cases List.mem_singleton.1 hw
    have h2 : (decide (mode = .keep) && now.isSome) = false := by
      by_cases hm : mode = .keep
      · subst hm; rw [hk p rfl]; rfl
      · simp [hm]
    refine ⟨_, by simp only [Command.leaves, ite_true, h2]; rfl, ?_⟩
    rw [fresh_shape]; rfl
  | drop | assert | query => cases hw
  | set ns q => simp only [Command.assigns, List.contains_eq_mem, decide_eq_false_iff_not] at ha; exact absurd hw ha

theorem Command.leaves_some {c : Command} {n : String} {now : Option Target} (hd : n ∉ c.dropped) (h : now ≠ none) : c.leaves n now ≠ none := by
  induction c with
  | gated f c ih => exact ih hd
  | dml | create | empty => simp only [Command.leaves]; repeat' split
                            all_goals first | exact h | exact nofun
  | drop m q => simp only [Command.leaves]; rw [ite_eq_right fun e => hd (by simp [Command.dropped, e])]; exact h
  | _ => exact h

section
variable {D : Decls} {E : String → Option Bool} {S : String → Tables} {st s : State} {b : Block}

/-- 意味: 文の後の、テーブル `n`。書いたか、触れていないか、消したか、在るので作らなかったかの、どれか。 -/
inductive Changed (E : String → Option Bool) (st : State) (c : Command) (n : String) (s : State) : Prop
  | wrote {rows} : n ∈ c.writes → n ∉ c.dropped → c.runs E st → s.lookup n = some (some rows) → Changed E st c n s
  | left : n ∉ c.writes → n ∉ c.dropped → s.lookup n = st.lookup n → Changed E st c n s
  | gone : n ∈ c.dropped → n ∉ c.writes → s.lookup n = some none → Changed E st c n s
  | there {p} : c.creates = some (n, .keep, p) → n ∈ c.writes → n ∉ c.dropped → st.has E n p ≠ some false → s = st → Changed E st c n s

theorem Step.Worn.changed (hD : Aging.Free D) (hc : (b.read.lossyAll b.within).sound = true) (h : Step.Worn D E S st b (.ok s)) (n : String) : Changed E st b.read n s := by
  have drops : ∀ {c : Command}, c.sound = true → n ∈ c.dropped → ∃ q, c = .drop n q := by
    intro c hc h
    cases c with
    | drop m q => cases List.mem_singleton.1 h; exact ⟨q, rfl⟩
    | gated f c =>
      simp only [Command.sound, Bool.and_eq_true] at hc
      cases c <;> first | (cases h; done) | exact absurd hc.2 (by simp [Command.kept])
    | _ => cases h
  have dropped : (b.read.lossyAll b.within).dropped = b.read.dropped := Command.lossyAll_ind (f := Command.dropped) (fun es c => by
    induction c with
    | gated f c ih => exact ih
    | _ => rfl) _
  obtain ⟨bw, bn, read, within, after⟩ := b
  dsimp only at hc dropped ⊢
  cases h with
  | @run rs h1 h2 =>
    dsimp only at h1 h2 ⊢
    have hd : n ∉ read.dropped := fun h => by
      obtain ⟨q, e⟩ := drops hc (dropped ▸ h)
      cases hr : read with
      | drop => rw [hr] at h1; exact h1
      | gated f c =>
        have : ∀ (ess : List (List Fading)) (c : Command), ∃ c', (Command.gated f c).lossyAll ess = .gated f c' := by
          intro ess
          induction ess with
          | nil => exact fun c => ⟨c, rfl⟩
          | cons es ess ih => exact fun c => ih (c.lossy es)
        obtain ⟨c', h⟩ := this within c
        rw [hr, h] at e; cases e
      | _ => rw [hr] at h; cases h
    obtain ⟨ks, k1, -, k3, -⟩ := command_typed hc (Command.worn_ev hD h2) (names := read.writes) (by rw [Command.lossyAll_writes])
    have e1 : read.writes.zip (rs.map some) = ks.map fun k => (k.1, some k.2.2) := by rw [← k1, ← k3, List.map_map, List.zip_map']; rfl
    have l1 := lookup_map_append (f := fun k : String × List SqlType × List (List Value) => some k.2.2) (g := (·.1)) (n := n) (l := st) (ks := ks)
    rw [← e1] at l1
    cases h3 : ks.find? (fun k => k.1 = n) with
    | some k =>
      rw [h3] at l1
      refine .wrote (k1 ▸ ?_) hd h1 l1
      have h5 : k.1 = n := by simpa using List.find?_some h3
      exact h5 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some h3)
    | none =>
      rw [h3] at l1
      refine .left (fun h => ?_) hd l1
      rw [← k1] at h
      obtain ⟨k, h5, h6⟩ := List.mem_map.1 h
      simpa [h6] using List.find?_eq_none.1 h3 k h5
  | idle h1 h2 =>
    cases h2 with
    | run h3 => exact absurd h3 h1
    | @keep _ m p h3 h4 =>
      have hd : ∀ n, n ∉ read.dropped := fun n => by cases hr : read <;> rw [hr] at h3 <;> cases h3 <;> exact nofun
      have hw : read.writes = [m] := by cases hr : read <;> rw [hr] at h3 <;> cases h3 <;> rfl
      by_cases e : m = n
      · subst e; exact .there h3 (hw ▸ .head _) (hd _) h4 rfl
      · exact .left (by rw [hw]; exact fun h => e (List.mem_singleton.1 h).symm) (hd _) rfl
    | @drop m q h3 =>
      by_cases e : m = n
      · subst e; exact .gone (.head _) nofun (by simp [List.lookup])
      · refine .left nofun (fun h => e (List.mem_singleton.1 h).symm) ?_
        rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm e)]

theorem Command.target_apart {c : Command} {u : Target} {n : String} (h : c.target? = some u) (hn : n ≠ u.name) :
    n ∉ c.writes ∧ n ∉ c.dropped := by
  induction c with
  | gated f c ih => exact ih h
  | dml => cases h; exact ⟨fun e => hn (List.mem_singleton.1 e), nofun⟩
  | _ => cases h

theorem Shapes.after_apart {C : Shapes} {c : Command} {n : String} (h : n ∉ c.writes) : C.after c n = C n := by
  unfold Shapes.after
  split
  · rename_i x hx; exact ite_eq_right (Command.shape_apart h hx)
  · rfl

theorem Command.stands_apart {c : Command} {n : String} {v : Option Bool} (hw : n ∉ c.writes) (hd : n ∉ c.dropped) : c.stands n v = v := by
  simp [Command.stands, hw, hd]

theorem Command.touches_apart {c : Command} {n : String} (hw : n ∉ c.writes) (hd : n ∉ c.dropped) : c.touches n = false := by
  simp [Command.touches, hw, hd]

variable {A : Wear} {k : Known} {C C1 : Shapes}

theorem Command.lossyAll_assigns {ess : List (List Fading)} {c : Command} {n : String} : (c.lossyAll ess).assigns n = c.assigns n :=
  c.lossyAll_ind (f := fun c => c.assigns n) fun es c => by
    induction c with
    | gated f c ih => exact ih
    | _ => rfl

theorem Command.lossyAll_shape {ess : List (List Fading)} {c : Command} : (c.lossyAll ess).shape? = c.shape? :=
  c.lossyAll_ind (f := Command.shape?) fun es c => by
    have out : ∀ q : Stmt, (q.lossy es).output = q.output := fun q => by unfold Stmt.lossy; split <;> rfl
    induction c with
    | gated f c ih => exact ih
    | create n m p q => simp only [Command.lossy, Command.shape?, out]
    | _ => rfl

/-- What is known stays so for a table that the statement does not touch. -/
theorem Known.left (k : Known) {n : String} (hw : n ∉ b.read.writes) (hd : n ∉ b.read.dropped) :
    (k.after A.shared b.read).table n = k.table n ∧ (k.after A.shared b.read).used n = k.used n ∧ (k.after A.shared b.read).has n = k.has n := by
  refine ⟨Command.leaves_apart hw hd, by simp [Known.after, Command.touches_apart hw hd], ?_⟩
  simp only [Known.after, Command.stands_apart hw hd, ite_self]

/-- 題名: 分かっていることは、文の後も、実行の状態に合う

変数:
* `h1` — 文は、`s` を残す
* `hC` — 文を行ったときだけ、テーブルの列が変わる -/
theorem Knows.after (hD : Aging.Free D) (hs : ∀ n ∈ A.shared, A.age n = .never) (h : Knows A E k C st) (hb : EnoughAt A E k b) (h1 : Step.Worn D E S st b (.ok s))
    (hC : b.read.runs E st ∧ C1 = C.after b.read ∨ ¬ b.read.runs E st ∧ C1 = C) : Knows A E (k.after A.shared b.read) C1 (if A.shares b.read then st else s) := by
  have calls : ∀ n, Calls n ((k.after A.shared b.read).table n) := fun n => (h.calls n).leaves _
  have never : ∀ {n t}, A.age n = .never → (k.after A.shared b.read).table n = some t → A.goes t = none := fun {n t} ha ht => by
    rw [Wear.goes, calls n t ht, ha]; exact Fading.of_never ..
  have sC : ∀ {n}, n ∉ b.read.writes → C1 n = C n := fun {n} hn => by
    rcases hC with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exact Shapes.after_apart hn
  cases hsh : A.shares b.read with
  | true =>
    simp only [ite_true]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsh
    obtain ⟨hu1, hu2⟩ := Option.filter_eq_some_iff.1 hu
    have huw : u.name ∈ A.shared := List.contains_iff_mem.1 hu2
    have away : ∀ {n}, A.age n ≠ .never → n ∉ b.read.writes ∧ n ∉ b.read.dropped := fun ha => Command.target_apart hu1 fun e => ha (by rw [e]; exact hs _ huw)
    refine ⟨fun n ha => ?_, calls, fun n rows t ha hl ht => ?_, fun n t hl ht => ?_, fun n ha hE hl => ?_, fun n hm hn => ?_, fun n ho => ?_, h.shared⟩
    · rw [(k.left (away ha).1 (away ha).2).1]; exact h.tracks n ha
    · rw [(k.left (away ha).1 (away ha).2).1] at ht; rw [sC (away ha).1]; exact h.shape n rows t ha hl ht
    · by_cases ha : A.age n = .never
      · exact never ha ht
      · rw [(k.left (away ha).1 (away ha).2).1] at ht; exact h.still n t hl ht
    · rw [(k.left (away ha).1 (away ha).2).1]; exact h.start n ha hE hl
    · obtain ⟨a, c⟩ := Command.target_apart (n := n) hu1 fun e => hn (e ▸ huw)
      rw [(k.left a c).2.2]; exact h.has n hm hn
    · by_cases e : n = u.name
      · rw [← h.used n ho]; simp [Known.after, e, huw]
      · obtain ⟨a, c⟩ := Command.target_apart hu1 e
        rw [(k.left a c).2.1]; exact h.used n ho
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have ch := Step.Worn.changed hD hb.sound h1
    have has : ∀ {n p}, A.minds n → n ∉ A.shared → st.has E n p = (k.has n).or (if p then some false else none) := fun {n p} hm hn => by
      rw [← h.has n hm hn]
      unfold State.has
      cases st.lookup n <;> rfl
    -- a table that is there already is known to be there
    have there : ∀ {n p}, A.minds n → n ∉ A.shared → b.read.creates = some (n, .keep, p) → st.has E n p ≠ some false → st.has E n p = some true := by
      intro n p hm hn hc hf
      have := hb.known n p hc hm hn
      rw [← has hm hn] at this
      cases h2 : st.has E n p with
      | none => exact absurd h2 this
      | some v => cases v with | true => rfl | false => exact absurd h2 hf
    have aged : ∀ {n}, A.age n ≠ .never → n ∉ A.shared := fun ha h => ha (hs _ h)
    -- the shared tables are only skipped
    have shared : ∀ n ∈ A.shared, A.out n ≠ none → s.lookup n = st.lookup n := by
      intro n hn ho
      have skip : b.read.touches n = true → ∃ p, b.read.creates = some (n, .keep, p) ∧ E n = some true := fun ht =>
        (hb.shared n hn ho ht).resolve_left fun ⟨u, hu, e⟩ => by
          have : A.shares b.read = true := by unfold Wear.shares; rw [hu, Option.filter_some, ite_eq_left (by simpa [e] using hn)]; rfl
          rw [hsh] at this; cases this
      have hl := h.shared n hn ho
      cases ch n with
      | wrote a1 a2 a3 a4 =>
        obtain ⟨p, c1, c2⟩ := skip (by simp [Command.touches, a1])
        have : st.has E n p = some true := by simp only [State.has, hl, c2]; rfl
        exfalso
        cases hr : b.read with
        | drop => rw [hr] at c1; cases c1
        | create | empty => rw [hr] at c1 a3; cases c1; exact a3.elim nofun fun h => h this
        | _ => rw [hr] at c1; cases c1
      | left _ _ e => exact e
      | gone a1 a2 a3 =>
        obtain ⟨p, c1, -⟩ := skip (by simp [Command.touches, a1])
        cases hr : b.read <;> rw [hr] at c1 a2 <;> cases c1 <;> exact absurd (List.mem_singleton.2 rfl) a2
      | there _ _ _ _ e => rw [e]
    -- what a statement that ran made
    have made : ∀ {n}, A.age n ≠ .never → n ∈ b.read.writes → b.read.runs E st → ∃ t, (k.after A.shared b.read).table n = some t ∧ C1 n = some (t.cols.map fun c => (c.name, c.type)) := by
      intro n ha hw hr
      obtain ⟨t, h2, h3⟩ := Command.leaves_made (now := k.table n) hb.sound ((Command.lossyAll_writes _).symm ▸ hw) (by rw [Command.lossyAll_assigns]; exact hb.assigns n ha) fun p hp => by
        rw [Command.lossyAll_creates] at hp
        cases h8 : k.table n with
        | none => rfl
        | some t =>
          have h9 := (h.tracks n ha).there t h8 p
          exfalso
          cases hr' : b.read with
          | create | empty => rw [hr'] at hp hr; cases hp; exact hr.elim nofun fun h => h h9
          | _ => rw [hr'] at hp; cases hp
      rw [Command.lossyAll_leaves] at h2
      rw [Command.lossyAll_shape] at h3
      refine ⟨t, h2, ?_⟩
      rw [(hC.resolve_right fun e => e.1 hr).2]
      simp only [Shapes.after, h3, ite_true]
    refine ⟨fun n ha => ?_, calls, fun n rows t ha hl ht => ?_, fun n t hl ht => ?_, fun n ha hE hl => ?_, fun n hm hn => ?_, fun n ho => ?_, fun n hn ho => (shared n hn ho).trans (h.shared n hn ho)⟩
    · have h2' : (b.read.lossyAll b.within).assigns n = false := by
        rw [Command.lossyAll_assigns]; exact hb.assigns n ha
      have := Command.leaves_tracks hb.sound h2' (fun p hp => by
        rw [has (.inl ha) (aged ha)]
        exact hb.known n p ((Command.lossyAll_creates _).symm.trans hp) (.inl ha) (aged ha)) (Step.worn_ev hD h1) (h.tracks n ha)
      rwa [Command.lossyAll_leaves] at this
    · cases ch n with
      | wrote a1 a2 a3 a4 => obtain ⟨u, e1, e2⟩ := made ha a1 a3; cases ht.symm.trans e1; exact e2
      | left a1 a2 a3 => rw [(k.left a1 a2).1] at ht; rw [sC a1]; exact h.shape n rows t ha (a3 ▸ hl) ht
      | gone _ _ a3 => rw [a3] at hl; cases hl
      | @there p a1 a2 a3 a4 a5 =>
        rw [a5] at hl
        obtain ⟨u, hu, -⟩ := (h.tracks n ha).made rows hl
        have e1 : (k.after A.shared b.read).table n = k.table n := by
          show b.read.leaves n (k.table n) = _
          rw [hu]
          cases hr : b.read <;> rw [hr] at a1 <;> cases a1 <;> simp [Command.leaves]
        rw [e1] at ht
        have hr : ¬ b.read.runs E st := by
          have := there (.inl ha) (aged ha) a1 a4
          cases hr : b.read <;> rw [hr] at a1 <;> cases a1 <;> exact fun h => h.elim nofun fun h => h this
        rw [(hC.resolve_left fun e => hr e.1).2]
        exact h.shape n rows t ha hl ht
    · by_cases ha : A.age n = .never
      · exact never ha ht
      cases ch n with
      | wrote _ _ _ a4 => rw [a4] at hl; cases hl
      | left a1 a2 a3 => rw [(k.left a1 a2).1] at ht; exact h.still n t (a3 ▸ hl) ht
      | gone _ _ a3 => rw [a3] at hl; cases hl
      | @there p a1 a2 a3 a4 a5 =>
        rw [a5] at hl
        have h2 := there (.inl ha) (aged ha) a1 a4
        have hE : E n = some true := by
          simp only [State.has, hl] at h2
          cases h3 : E n with
          | none => rw [h3] at h2; cases p <;> cases h2
          | some v => rw [h3] at h2; exact h2
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (h.start n ha hE hl)
        have e1 : (k.after A.shared b.read).table n = k.table n := by
          show b.read.leaves n (k.table n) = _
          rw [hu]
          cases hr : b.read <;> rw [hr] at a1 <;> cases a1 <;> simp [Command.leaves]
        exact h.still n t hl (e1 ▸ ht)
    · cases ch n with
      | wrote _ _ _ a4 => rw [a4] at hl; cases hl
      | left a1 a2 a3 => rw [(k.left a1 a2).1]; exact h.start n ha hE (a3 ▸ hl)
      | gone _ _ a3 => rw [a3] at hl; cases hl
      | there _ _ a3 _ a5 => exact Command.leaves_some a3 (h.start n ha hE (a5 ▸ hl))
    · cases ch n with
      | wrote a1 a2 a3 a4 => simp [Known.after, hn, Command.stands, a1, a2, a4]
      | left a1 a2 a3 => rw [(k.left a1 a2).2.2, a3]; exact h.has n hm hn
      | gone a1 a2 a3 => simp [Known.after, hn, Command.stands, a1, a3]
      | @there p a1 a2 a3 a4 a5 =>
        have h2 := there hm hn a1 a4
        subst a5
        simp only [Known.after, hn, Command.stands, a2, a3, List.contains_eq_mem, decide_false, decide_true, ite_true, Bool.false_eq_true, ite_false]
        simp only [State.has] at h2
        cases h3 : s.lookup n with
        | some c => rw [h3] at h2; simpa using h2
        | none =>
          rw [h3] at h2
          cases h4 : E n with
          | none => rw [h4] at h2; cases p <;> cases h2
          | some v => rw [h4] at h2; exact h2
    · by_cases hn : n ∈ A.shared
      · have : (k.after A.shared b.read).used n = k.used n := by simp [Known.after, hn]
        rw [this, shared n hn ho]; exact h.used n ho
      cases ch n with
      | wrote a1 a2 a3 a4 => simp [Known.after, hn, Command.touches, a1, a4]
      | left a1 a2 a3 => rw [(k.left a1 a2).2.1, a3]; exact h.used n ho
      | gone a1 a2 a3 => simp [Known.after, hn, Command.touches, a1, a3]
      | @there p a1 a2 a3 a4 a5 =>
        have h2 := there (.inr ho) hn a1 a4
        subst a5
        have : s.lookup n ≠ none := fun hl => by
          simp only [State.has, hl] at h2
          rcases hb.outer n p a1 ho hn with e | e
          · rw [← h.has n (.inr ho) hn, hl] at e
            rw [show E n = some false from e] at h2; cases h2
          · rw [(h.used n ho).2 hl] at e; cases e
        simp [Known.after, hn, Command.touches, a2, this]

end

/-! ## Rows that go between two statements -/

theorem of_get : ∀ {is : List ColId} {vs : List Value} {i : Nat} {c : ColId}, is.Nodup → is[i]? = some c → Asn.of is vs c = if is.length ≤ i then none else vs[i]?
  | [], _, _, _, _, h => by simp at h
  | a :: is, [], i, c, _, h => by
    split
    · rfl
    · simp [Asn.of, Asn.empty]
  | a :: is, v :: vs, 0, c, _, h => by cases Option.some.inj h; simp [Asn.of]
  | a :: is, v :: vs, i + 1, c, hn, h => by
    have h' : is[i]? = some c := h
    have hc : c ≠ a := fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_of_getElem? h')
    simp only [Asn.of, ite_eq_right hc, of_get (List.nodup_cons.1 hn).2 h', List.length_cons, Nat.add_le_add_iff_right, List.getElem?_cons_succ]

theorem Lost.map {α β : Type} {f : α → β} {may : α → Prop} {may' : β → Prop} {t t' : List α} (h : Lost may t t') (hm : ∀ r ∈ t, may r → may' (f r)) : Lost may' (t.map f) (t'.map f) := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨g.map f, by rw [← List.map_append]; exact h1.map f, fun r hr => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  exact hm x (h1.mem_iff.2 (List.mem_append_right _ hx)) (h2 x hx)

theorem Fading.of_places {n : String} {cs : List Col} (hk : AllKept cs) {e} {f : Fading} (h : Fading.of n (cs.map fun c => (c.name, c.type)) e = some f) (i : Nat) :
    f.places.contains i = decide (i < cs.length) := by
  have : f.places = (((cs.map fun c => (c.name, c.type)).zipIdx.filter fun c => c.1.2.sql?.isSome).map (·.2)) := by
    unfold Fading.of at h; split at h <;> cases h <;> rfl
  rw [this, List.filter_eq_self.2, List.zipIdx_map_snd, List.length_map]
  · rw [Bool.eq_iff_iff]; simp
  · intro c hc
    have := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hc)
    obtain ⟨c', h1, h2⟩ := this
    rw [← h2]; exact hk c' h1

/-- 意味: 消える行 `l` の挙げるテーブルが、行 `rows` を持つとき、その行が、テーブルの列の値で、期限の規則に使える形をしていること。 -/
structure Loss.Meets (l : Loss) (rows : List (List Value)) : Prop where
  sound : l.table.Sound
  fading : ∃ e, l.table.fading e = some l.fading
  typed : ∀ u ∈ rows, Core.Row.write u l.table.types = some u
  full : l.fading.Full (rows.map store)

theorem Loss.Meets.sub {l : Loss} {rows rows' : List (List Value)} (h : l.Meets rows) (hs : ∀ u ∈ rows', u ∈ rows) : l.Meets rows' :=
  ⟨h.sound, h.fading, fun u hu => h.typed u (hs u hu), fun r hr => let ⟨u, hu, e⟩ := List.mem_map.1 hr; h.full r (e ▸ List.mem_map_of_mem (hs u hu))⟩

theorem Loss.Meets.leaves {D : Decls} {T : Tables} {l : Loss} {rows rows' : List (List Value)} (h : l.Meets rows) (hT : T l.table.name (.ok (rows.map store)))
    (hl : Lost (fun r => l.fading.May l.world.env.now (store r)) rows rows') : l.Leaves D T rows' := by
  obtain ⟨e, he⟩ := h.fading
  have hp := Fading.of_places h.sound.types he
  have full := fun u (hu : u ∈ rows) => h.full (store u) (List.mem_map_of_mem hu)
  have len : ∀ u ∈ rows, u.length = l.table.cols.length := by
    intro u hu
    have hi : ∀ i : Nat, i < u.length ↔ i < l.table.cols.length := fun i => by
      have := (full u hu).1 i
      rw [hp, Bool.eq_iff_iff] at this
      simpa [store] using this
    have a := hi u.length
    have b := hi l.table.cols.length
    omega
  have hids : Head.ids ⟨l.table.cols, false, []⟩ = l.table.ids := h.sound.types.ids
  -- the partition column of a row
  have at_ : ∀ u ∈ rows, ∀ a c, l.fading.rule = some a → l.table.cols[a.at]? = some c → Asn.of l.table.ids u c.id = store u a.at := by
    intro u hu a c ha hc
    have hc' : l.table.ids[a.at]? = some c.id := by simp [Target.ids, hc]
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    rw [of_get h.sound.nodup hc', ite_eq_right (by simpa [Target.ids] using hlt)]; rfl
  refine ⟨rows.map (Asn.of l.table.ids), rows'.map (Asn.of l.table.ids), ?_, fun r hr a c ha hc => ?_, hl.map fun u hu hm a c ha hc v hv => ?_, ?_, fun r hr => h.typed r (hl.mem hr)⟩
  · refine .table (rows := rows) hT (mapM_back fun u hu => ?_) (by rw [hids])
    rw [table_at h.sound.types, ← len u hu]; exact store_range
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
    rw [at_ u hu a c ha hc]
    have h1 := (full u hu).1 a.at
    rw [hp, decide_eq_true (List.getElem?_eq_some_iff.1 hc).1] at h1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
    exact ⟨v, hv, (full u hu).2 a ha v hv⟩
  · rw [at_ u hu a c ha hc] at hv
    exact hm a ha v hv
  · refine mapM_some.1 (mapM_back fun u hu => ?_)
    exact vals_of h.sound.nodup (by simp [Target.ids, len u (hl.mem hu)])

/-- **What goes at one gap, the written losses take away**, in whatever order they stand, and where a table is named more than once.

題名: 文と文の間に、テーブルのそれぞれから消えうる行が消えた後の状態は、書いた DELETE の並びが残しうる状態である -/
theorem losses_fill {D : Decls} {S : String → Tables} : ∀ {xs : List Loss} {st st' : State}, (∀ l ∈ xs, ∃ rows, st.lookup l.table.name = some (some rows) ∧ l.Meets rows) →
    (∀ n, st'.lookup n = st.lookup n ∨ ∃ l rows rows', xs.find? (·.table.name = n) = some l ∧ st.lookup n = some (some rows) ∧ st'.lookup n = some (some rows') ∧
      Lost (fun r => l.fading.May l.world.env.now (store r)) rows rows') → ∃ s, Losses D S st xs s ∧ SameState st' s
  | [], st, st', _, h => ⟨st, .nil, fun n => by
      rcases h n with e | ⟨l, _, _, hl, _⟩
      · exact e.symm
      · cases hl⟩
  | x :: xs, st, st', hx, h => by
    obtain ⟨rows, h1, h2⟩ := hx x (.head _)
    have hT : st.tables (S x.node) x.table.name (.ok (rows.map store)) := by simp only [State.tables, h1]
    -- the rows of its table after the gap
    obtain ⟨rows', h3, h4⟩ : ∃ rows', st'.lookup x.table.name = some (some rows') ∧ Lost (fun r => x.fading.May x.world.env.now (store r)) rows rows' := by
      rcases h x.table.name with e | ⟨l, r1, r2, hl, e1, e2, e3⟩
      · exact ⟨rows, e.trans h1, .none _⟩
      · rw [List.find?_cons_of_pos (by simp)] at hl
        cases hl; cases h1.symm.trans e1
        exact ⟨r2, e2, e3⟩
    have look : ∀ n, List.lookup n ((x.table.name, some rows') :: st) = if n = x.table.name then some (some rows') else st.lookup n := fun n => by
      rw [List.lookup_cons]
      by_cases e : n = x.table.name
      · simp [e]
      · rw [beq_eq_false_iff_ne.2 e, ite_eq_right e]
    obtain ⟨s, i1, i2⟩ := losses_fill (D := D) (S := S) (xs := xs) (st := (x.table.name, some rows') :: st) (st' := st') (fun l hl => by
        rw [look]
        obtain ⟨r, a, b⟩ := hx l (.tail _ hl)
        split
        · rename_i e
          rw [e, h1] at a; cases a
          exact ⟨rows', rfl, b.sub fun u hu => h4.mem hu⟩
        · exact ⟨r, a, b⟩) (fun n => by
        rw [look]
        split
        · rename_i e; exact .inl (e ▸ h3)
        · rename_i e
          refine (h n).imp id fun ⟨l, r, r', a, b⟩ => ⟨l, r, r', ?_, b⟩
          rwa [List.find?_cons_of_neg (by simpa using Ne.symm e)] at a)
    exact ⟨s, .cons (h2.leaves hT h4) i1, i2⟩

/-! ## The whole script -/

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear} {k : Known} {C : Shapes} {st st' : State} {b : Block}

/-- What is known stays so when rows go. -/
theorem Knows.lost (h : Knows A E k C st) (hl : ∀ n, st'.lookup n = st.lookup n ∨ ∃ rows rows', st.lookup n = some (some rows) ∧ st'.lookup n = some (some rows') ∧ ∀ u ∈ rows', u ∈ rows) :
    Knows A E k C st' := by
  have none_ : ∀ {n}, st'.lookup n = none → st.lookup n = none := fun {n} e => by
    rcases hl n with h | ⟨_, _, _, h, _⟩
    · exact h ▸ e
    · rw [h] at e; cases e
  have some_ : ∀ n, (st'.lookup n).map (·.isSome) = (st.lookup n).map (·.isSome) := fun n => by
    rcases hl n with h | ⟨_, _, h1, h2, _⟩
    · rw [h]
    · rw [h1, h2]; rfl
  refine ⟨fun n ha => ?_, h.calls, fun n rows t ha h1 h2 => ?_, fun n t h1 => h.still n t (none_ h1), fun n ha hE h1 => h.start n ha hE (none_ h1), fun n hm hn => by rw [some_]; exact h.has n hm hn,
    fun n ho => (h.used n ho).trans ⟨fun e => ?_, none_⟩, fun n hn ho => ?_⟩
  · have ht := h.tracks n ha
    rcases hl n with e | ⟨r, r', e1, e2, e3⟩
    · exact ⟨fun rows hr => ht.made rows (e ▸ hr), fun hr => ht.gone (e ▸ hr), fun t h p => by have := ht.there t h p; simp only [State.has, e] at this ⊢; exact this⟩
    · refine ⟨fun rows hr => ?_, fun hr => (by rw [e2] at hr; cases hr), fun _ _ p => by simp only [State.has, e2, Option.isSome_some]⟩
      rw [e2] at hr; cases hr
      obtain ⟨t, h1, h2⟩ := ht.made r e1
      exact ⟨t, h1, fun u hu => h2 u (e3 u hu)⟩
  · rcases hl n with e | ⟨r, r', e1, _⟩
    · exact h.shape n rows t ha (e ▸ h1) h2
    · exact h.shape n r t ha e1 h2
  · rcases hl n with h1 | ⟨_, _, h1, _⟩
    · exact h1.trans e
    · rw [e] at h1; cases h1
  · rcases hl n with h1 | ⟨_, _, h1, _⟩
    · exact h1.trans (h.shared n hn ho)
    · rw [h.shared n hn ho] at h1; cases h1

theorem Knows.same (h : Knows A E k C st) (hs : SameState st st') : Knows A E k C st' := h.lost fun n => .inl (hs n)

/-- 意味: 書き加えた並びの時点が、名前ごとの時点 `W` のとおりであること。 -/
def Block.On (W : String → World) (b : Block) : Prop := b.world = W b.node ∧ ∀ l ∈ b.after, l.world = W l.node

/-- 意味: 文 `b` を、読んだとおりの文としたもの。後にテーブルの行が消える時点は、そのテーブルについて最初に書いた DELETE の時点である。`changes` と `also` は、`Timed` のもの。 -/
def Block.timed (changes : Option Target) (also : List String) (b : Block) : Timed := ⟨b.read, b.node, fun n => (b.after.find? (·.table.name = n)).map (·.node), changes, also⟩

/-- 意味: `Wear` の、テーブルごとの消えうる行と、ほかの者も書くテーブルが、矛盾なく書かれ、中身を求めないテーブルの内容（`A.given`）が、期限の規則に使える形をしていること。 -/
structure Wear.Fair (A : Wear) (S : String → Tables) : Prop where
  named : ∀ n f, A.out n = some f → f.table = n
  shared : ∀ n ∈ A.shared, A.age n = .never
  given : ∀ m n f t, A.given n → A.out n = some f → S m n (.ok t) → f.Full t

/-- One statement, wherever rows go, is one of the plan. -/
theorem Knows.step (hD : Aging.Free D) (hA : A.Fair S) (h : Knows A E k C st) (hb : EnoughAt A E k b) (hW : b.On W) (ho : b.read.only (noCopy A.shared) = true) {to also} (hd : A.Dated C st (S b.node)) {res}
    (h1 : Step.Free D W E S A st C (b.timed to also) res) :
    match res with
    | .ok (st1, C1) => ∃ s, Step.Worn D E S st b (.ok s) ∧ st1 = (if A.shares b.read then st else s) ∧ Knows A E (k.after A.shared b.read) C1 st1 ∧ (b.read.isBeside = true → st1 = st ∧ C1 = C)
    | .error e => Step.Worn D E S st b (.error e) := by
  have worn : ∀ {r}, b.read.Free (meaning D (W b.node) b.node) (W b.node).env.now (A.now C st) (st.tables (S b.node)) r →
      b.read.Worn (meaning D b.world b.node) b.world.env.now b.within (st.tables (S b.node)) r := fun h2 => by
    rw [hW.1]
    refine h2.worn ho (fun n t hn ht => h.agree hb hA.named hn ht) (fun n t f _ hf ht => ?_) hb.whole
    by_cases hg : st.lookup n = none ∧ A.given n
    · simp only [Wear.now, hg.1, Option.isSome_none, Bool.false_eq_true, ite_false] at hf
      simp only [State.tables, hg.1] at ht
      exact hA.given _ n f t hg.2 hf ht
    · exact hd n f t (fun e hg' => hg ⟨e, hg'⟩) hf ht
  have beside : b.read.isBeside = true → b.read.writes = [] ∧ b.read.creates = none ∧ C.after b.read = C ∧ ∀ n q, b.read ≠ .drop n q := by
    intro hs
    obtain ⟨a, c⟩ := Command.beside_writes hs
    exact ⟨a, c, funext fun n => Shapes.after_apart (by rw [a]; exact nofun), fun n q e => by rw [e] at hs; cases hs⟩
  cases h1 with
  | @run rs h2 h3 =>
    refine ⟨_, .run h2 (worn h3), rfl, h.after hD hA.shared hb (.run h2 (worn h3)) (.inl ⟨h2, rfl⟩), fun hs => ?_⟩
    obtain ⟨a, -, c, -⟩ := beside hs
    refine ⟨?_, c⟩
    show (if A.shares b.read then st else b.read.writes.zip (rs.map some) ++ st) = st
    rw [a]; split <;> rfl
  | fail h2 h3 => exact .fail h2 (worn h3)
  | @idle st1 h2 h3 =>
    have h2 : ¬ b.read.runs E st := h2
    have h3' : Step.Worn D E S st b (.ok st1) := .idle h2 (by rw [hW.1]; exact h3)
    have hs : A.shares b.read = false := by
      cases hs : A.shares b.read with
      | false => rfl
      | true =>
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
        have hu := (Option.filter_eq_some_iff.1 hu).1
        exact absurd (Command.runs_plain (Command.target_writes hu).2 fun n q e => by rw [e] at hu; cases hu) h2
    refine ⟨_, h3', by rw [hs]; rfl, ?_, fun hs => ?_⟩
    · have := h.after hD hA.shared hb h3' (.inr ⟨h2, rfl⟩)
      rwa [hs] at this
    · obtain ⟨-, a, -, c⟩ := beside hs
      exact absurd (Command.runs_plain a c) h2
  | refused h2 h3 => exact .idle h2 (by rw [hW.1]; exact h3)

/-- What a written loss takes rows from has rows, of its columns. -/
theorem Knows.meets (h : Knows A E k C st) {T : Tables} (hd : A.Dated C st T) {l : Loss} (h1 : k.table l.table.name = some l.table) (h2 : A.goes l.table = some l.fading) (h3 : l.table.Sound) :
    ∃ rows, st.lookup l.table.name = some (some rows) ∧ l.Meets rows ∧ A.now C st l.table.name = some l.fading := by
  have ha := Wear.goes_age h2
  cases hl : st.lookup l.table.name with
  | none => rw [h.still _ _ hl h1] at h2; cases h2
  | some c =>
    cases c with
    | none => rw [(h.tracks _ ha).gone hl] at h1; cases h1
    | some rows =>
      obtain ⟨t, h4, h5⟩ := (h.tracks _ ha).made rows hl
      cases h1.symm.trans h4
      have h6 : A.now C st l.table.name = some l.fading := by
        simp only [Wear.now, hl, Option.isSome_some, ite_true, h.shape _ rows _ ha hl h1]; exact h2
      exact ⟨rows, rfl, ⟨h3, ⟨_, h2⟩, h5, hd _ _ _ (fun e => by rw [hl] at e; cases e) h6 (by simp only [State.tables, hl])⟩, h6⟩

/-- The gap after a statement, wherever rows go, is one of the plan. -/
theorem Knows.gap {k' : Known} (h : Knows A E k' C st) (hb : EnoughAt A E k b) (hk : ∀ n, k'.table n = b.read.leaves n (k.table n)) (hW : b.On W) {T : Tables} (hd : A.Dated C st T) {to also}
    (h1 : A.Gap W C (b.timed to also) st st') : ∃ s, Losses D S st b.after s ∧ SameState st' s ∧ Knows A E k' C s := by
  unfold Wear.Gap at h1
  split at h1
  · rename_i hs
    subst h1
    rw [hb.beside hs]
    exact ⟨_, .nil, fun _ => rfl, h⟩
  · rename_i hs
    have hs : b.read.isBeside = false := Bool.eq_false_iff.2 hs
    have h1 : ∀ n, st'.lookup n = st.lookup n ∨ ∃ l rows rows', b.after.find? (·.table.name = n) = some l ∧ st.lookup n = some (some rows) ∧ st'.lookup n = some (some rows') ∧
        Lost (fun r => l.fading.May l.world.env.now (store r)) rows rows' := by
      intro n
      refine (h1 n).imp id fun ⟨f, rows, rows', a, b1, c, d⟩ => ?_
      have ha : A.age n ≠ .never := fun e => by simp only [Wear.now, b1, Option.isSome_some, ite_true, e] at a; cases hC : C n <;> simp [hC, Fading.of_never] at a
      obtain ⟨t, ht, -⟩ := (h.tracks n ha).made rows b1
      have hn := h.calls n t ht
      have hf : A.goes t = some f := by
        simp only [Wear.now, b1, Option.isSome_some, ite_true, h.shape n rows t ha b1 ht] at a
        rw [Wear.goes, hn]; show Fading.of t.name _ _ = _; rw [hn]; exact a
      obtain ⟨l, hl, e⟩ := hb.goes hs n t f ((hk n).symm.trans ht) hf
      cases h2 : b.after.find? (·.table.name = n) with
      | none => exact absurd ((congrArg Target.name e).trans hn) (by simpa using List.find?_eq_none.1 h2 l hl)
      | some l' =>
        have h3 : l'.table.name = n := by simpa using List.find?_some h2
        have hl' := List.mem_of_find?_eq_some h2
        obtain ⟨g1, g2, -⟩ := hb.loses l' hl'
        rw [h3, ← hk, ht] at g1; cases g1
        cases g2.symm.trans hf
        refine ⟨l', rows, rows', rfl, b1, c, d.mono fun r _ hr => ?_⟩
        rw [hW.2 l' hl']
        exact hr l'.node (by simp only [Block.timed, h2, Option.map_some])
    obtain ⟨s, h2, h3⟩ := losses_fill (D := D) (S := S) (xs := b.after) (fun l hl => by
      obtain ⟨g1, g2, g3⟩ := hb.loses l hl
      obtain ⟨rows, a, b, -⟩ := h.meets hd ((hk _).trans g1) g2 g3
      exact ⟨rows, a, b⟩) h1
    exact ⟨s, h2, h3, (h.lost fun n => (h1 n).imp id fun ⟨_, r, r', _, a, b, c⟩ => ⟨r, r', a, b, fun u hu => c.mem hu⟩).same h3⟩

/-- **Wherever rows go, the plan has a place for it.**

題名: 行がどこで消えてもよい実行のどれも、書き加えたところでだけ行が消える実行である。書き加えたものが足りていれば（`Enough`）

変数:
* `D` — 解析木の宣言
* `W` — 名前ごとの、文を行う時点
* `E` — スクリプトの前にテーブルが在るかどうかについて、分かっていること
* `S` — 文ごとの、スクリプトの前のテーブルの内容
* `A` — どのテーブルの行が消えうるか
* `bs` — 読んだ文と、書き加えたもの
* `k`、`C`、`st` — 最初の文の前に分かっていることと、テーブルの列と、状態 -/
theorem Script.free_worn (hD : Aging.Free D) (hA : A.Fair S) : ∀ {bs : List Block} {k : Known} {C : Shapes} {st : State} {res}, Knows A E k C st → Enough A E k bs →
    (∀ b ∈ bs, b.On W ∧ b.read.only (noCopy A.shared) = true ∧ A.shares b.read = false) → Script.Free D W E S A st C (bs.map (·.timed none [])) res →
    ∃ s, Script.Worn D E S st bs (s, res.2) ∧ SameState res.1 s
  | [], _, _, st, _, _, _, _, h => by cases h; exact ⟨st, .done, fun _ => rfl⟩
  | b :: bs, k, C, st, res, h, ⟨hb, he⟩, hp, h1 => by
    obtain ⟨hW, ho, hs⟩ := hp b (.head _)
    cases h1 with
    | next d1 _ h2 d2 h3 h4 =>
      obtain ⟨s, a1, a2, a3, -⟩ := h.step hD hA hb hW ho d1 h2
      rw [hs] at a2
      cases a2
      obtain ⟨s2, b1, b2, b3⟩ := a3.gap (D := D) (S := S) hb (fun _ => rfl) hW d2 h3
      obtain ⟨r, c1, c2⟩ := b2.run h4
      obtain ⟨r2, e1, e2⟩ := Script.free_worn hD hA b3 he (fun b h => hp b (.tail _ h)) c1
      exact ⟨r2, .next a1 b1 e1, fun n => (e2 n).trans (c2 n)⟩
    | stop d1 _ h2 => exact ⟨st, .stop (h.step hD hA hb hW ho d1 h2), fun _ => rfl⟩
end

end Flowtract.GoogleSql.Tree
