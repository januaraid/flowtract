import Flowtract.GoogleSql.Tree.Script.PlannedTurns

/-!
# Flowtract.GoogleSql.Tree.Script.Enough — what `planOf` and `onCopies` write leaves nothing out

`planOf` adds the losses, `onCopies` the copies, and both compute what they add from the statements before. Here: the additions are sufficient in the sense of `Enough` (`turns_enough` for a script with
copies, `plan_enough` for an operation), for every list of statements that passes `planFits`: what is asked there of a statement is about the statement alone, and a script that the conversion can write in
nodes passes it, but for the cases named there.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-! ## What is asked of a statement -/

/-- 意味: `Wear` が、名前 `names` のテーブルの期限と、外で消えうる行 `outs` のとおりであること。 -/
structure Wear.Lists (A : Wear) (names : List String) (outs : List Fading) : Prop where
  age : ∀ n, A.age n ≠ .never → n ∈ names
  out : ∀ n f, A.out n = some f → f.table = n ∧ f ∈ outs
  only : ∀ f ∈ outs, noCopy A.shared f.table = true → A.out f.table = some f

section
variable {A : Wear} {E : String → Option Bool} {k : Known} {names : List String} {outs : List Fading} {b : Block}

/-- What is added to a statement, table by table, is enough for it. -/
theorem EnoughAt.of (hA : A.Lists names outs) (hc : ∀ n, Calls n (k.table n)) (hf : b.read.placeable A.shared names outs E k = true)
    (h1 : ∀ g, noCopy A.shared g.table = true → (g ∈ b.within.flatten ↔ (∃ n ∈ names, ∃ t, k.table n = some t ∧ t.fading (A.age n) = some g) ∨ (g ∈ outs ∧ k.used g.table = false)))
    (hn : ∀ n ∈ names, noCopy A.shared n = true) (ho : ∀ n, A.out n ≠ none → noCopy A.shared n = true)
    (h2 : ∀ g ∈ b.within.flatten, g.table ≠ Core.workName) (h3 : (b.read.lossyAll b.within).sound = true) (h4 : b.read.isBeside = true → b.after = [])
    (h5 : ∀ x : Target × Fading, b.read.isBeside = false → (x ∈ b.after.map (fun l => (l.table, l.fading)) ↔ ∃ n ∈ names, x ∈ Tree.goes (A.age n) (b.read.leaves n (k.table n))))
    (h6 : ∀ l ∈ b.after, l.table.sound = true) : EnoughAt A E k b := by
  simp only [Command.placeable, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.any_eq_true, beq_iff_eq, bne_iff_ne,
    Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not, List.any_eq_false, decide_eq_true_eq] at hf
  obtain ⟨⟨f1, f2⟩, f3⟩ := hf
  have goes_of : ∀ {n t g}, k.table n = some t → (A.goes t = some g ↔ t.fading (A.age n) = some g) := fun {n t g} h => by rw [Wear.goes, hc n t h]
  refine ⟨fun g hg hw => ?_, fun n t g ht hg => ?_, fun n g hu hg => ?_, h2, h3, h4, fun hb n t g ht hg => ?_, fun l hl => ?_, fun n hn => f1 n (hA.age n hn), fun n p hp hm hs => ?_, fun n p hp hm hs => ?_, fun n hs hm ht => ?_⟩
  · rcases (h1 g hw).1 hg with ⟨n, -, t, a, b⟩ | ⟨a, b⟩
    · have e : g.table = n := (Target.fading_table b).trans (hc n t a)
      exact .inl ⟨t, e ▸ a, (goes_of a).2 b⟩
    · exact .inr ⟨b, hA.only g a hw⟩
  · have ha := Wear.goes_age hg
    rw [hc n t ht] at ha
    have hm := hA.age n ha
    have e : g.table = n := (Target.fading_table hg).trans (hc n t ht)
    exact (h1 g (e ▸ hn n hm)).2 (.inl ⟨n, hm, t, ht, (goes_of ht).1 hg⟩)
  · obtain ⟨a, b⟩ := hA.out n g hg
    subst a
    exact (h1 g (ho _ (by rw [hg]; exact nofun))).2 (.inr ⟨b, hu⟩)
  · have hl := (hc n).leaves b.read
    have hm := hA.age n (by have := Wear.goes_age hg; rwa [hl t ht] at this)
    obtain ⟨l, h, e⟩ := List.mem_map.1 ((h5 (t, g) hb).2 ⟨n, hm, by
      rw [ht]; simp only [Tree.goes, Option.bind_some, Option.mem_toList]
      rw [show t.fading (A.age n) = some g by rw [← hl t ht]; exact hg]; rfl⟩)
    exact ⟨l, h, congrArg Prod.fst e⟩
  · have hb : b.read.isBeside = false := by
      cases h : b.read.isBeside with
      | false => rfl
      | true => rw [h4 h] at hl; cases hl
    obtain ⟨n, -, h⟩ := (h5 (l.table, l.fading) hb).1 (List.mem_map_of_mem hl)
    obtain ⟨a, b, c⟩ := ((hc n).leaves _).goes h
    subst b
    exact ⟨a, c, Target.sound_iff.1 (h6 l hl)⟩
  · have := f2 _ hp
    simp only at this
    rcases this with (h | h) | ⟨h, -⟩
    · exact absurd rfl h
    · exact absurd h hs
    · rcases h with ⟨a, b⟩ | h
      · rcases hm with hm | hm
        · exact absurd (hA.age n hm) a
        · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hm
          obtain ⟨x, y⟩ := hA.out n f hf
          exact absurd x (b f y)
      · exact Option.isSome_iff_ne_none.1 h
  · have := f2 _ hp
    simp only at this
    rcases this with (h | h) | ⟨-, h⟩
    · exact absurd rfl h
    · exact absurd h hs
    · rcases h with (h | h) | h
      · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hm
        obtain ⟨x, y⟩ := hA.out n f hf
        exact absurd x (h f y)
      · exact .inl h
      · exact .inr h
  · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hm
    obtain ⟨x, y⟩ := hA.out n f hf
    subst x
    rcases f3 f y with ((h | h) | h) | ⟨z, h, ⟨e1, e2⟩, e3⟩
    · exact absurd hs h
    · rw [h] at ht; cases ht
    · exact .inl h
    · obtain ⟨m, q, p⟩ := z
      cases e1; cases e2
      exact .inr ⟨p, h, e3⟩
end

/-! ## What is added, along the statements that were read -/

theorem flatMap_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h a (.head _), flatMap_congr fun a ha => h a (.tail _ ha)]

section
variable {A : Wear} {E : String → Option Bool} {k k' : Known} {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} {n : String} {b : Block}

/-- 意味: 文 `b` に書き加えたものが、文の前に分かっていること `k` のときの、`planOf` のとおりであること。 -/
def Block.Follows (names : List String) (age : String → Schema.Expiry) (outs : List Fading) (k : Known) (b : Block) : Prop :=
  b.within = [addedIn names age outs k] ∧ b.after.map (fun l => (l.table, l.fading)) = addedAfter names age k b.read

/-- 意味: 読んだ文の並びのどれについても、書き加えたものが `Block.Follows` のとおりであること。 -/
def Added (ws names : List String) (age : String → Schema.Expiry) (outs : List Fading) : Known → List Block → Prop
  | _, [] => True
  | k, b :: bs => b.Follows names age outs k ∧ Added ws names age outs (k.after ws b.read) bs

/-- 意味: `A` が、`names`、`age`、`outs` と、ほかの者も書くテーブル `ws` のとおりであること。 -/
structure Wear.Matches (A : Wear) (ws names : List String) (age : String → Schema.Expiry) (outs : List Fading) : Prop where
  lists : A.Lists names outs
  shared : A.shared = ws
  ages : ∀ n ∈ names, A.age n = age n
  apart : ∀ n ∈ names, noCopy ws n = true ∧ n ∉ ws ∧ n ≠ Core.workName
  away : ∀ n, A.out n ≠ none → noCopy ws n = true
  work : ∀ f ∈ outs, f.table ≠ Core.workName

theorem Block.Follows.enough (h : b.Follows names age outs k) (hA : A.Matches ws names age outs) (hc : ∀ n, Calls n (k.table n)) (h1 : b.read.placeable ws names outs E k = true)
    (h2 : (b.read.lossyAll [addedIn names age outs k]).sound = true) (h3 : (addedAfter names age k b.read).all (·.1.sound) = true) : EnoughAt A E k b := by
  obtain ⟨w, a⟩ := h
  have hs := hA.shared
  have mem : ∀ g, g ∈ b.within.flatten ↔ (∃ n ∈ names, ∃ t, k.table n = some t ∧ t.fading (A.age n) = some g) ∨ (g ∈ outs ∧ k.used g.table = false) := fun g => by
    rw [w, List.flatten_cons, List.flatten_nil, List.append_nil, addedIn, List.mem_append, List.mem_flatMap, List.mem_filter]
    refine or_congr ⟨fun ⟨n, hn, h⟩ => ?_, fun ⟨n, hn, t, x, y⟩ => ⟨n, hn, ?_⟩⟩ (and_congr .rfl (by simp))
    · rw [Option.mem_toList, Option.bind_eq_some_iff] at h
      obtain ⟨t, x, y⟩ := h
      exact ⟨n, hn, t, x, hA.ages n hn ▸ y⟩
    · rw [Option.mem_toList, Option.bind_eq_some_iff]
      exact ⟨t, x, hA.ages n hn ▸ y⟩
  refine EnoughAt.of hA.lists hc (hs ▸ h1) (fun g _ => mem g) (fun n hn => hs ▸ (hA.apart n hn).1) (fun n hn => hs ▸ hA.away n hn) (fun g hg => ?_) (w ▸ h2) (fun hb => ?_) (fun x hb => ?_) (fun l hl => ?_)
  · rcases (mem g).1 hg with ⟨n, hn, t, x, y⟩ | ⟨h, -⟩
    · rw [Target.fading_table y, hc n t x]; exact (hA.apart n hn).2.2
    · exact hA.work g h
  · rw [addedAfter, ite_eq_left hb] at a; exact List.map_eq_nil_iff.1 a
  · rw [a, addedAfter, ite_eq_right (by rw [hb]; decide), List.mem_flatMap]
    exact ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, hA.ages n hn ▸ h⟩, fun ⟨n, hn, h⟩ => ⟨n, hn, hA.ages n hn ▸ h⟩⟩
  · have : (l.table, l.fading) ∈ b.after.map (fun l => (l.table, l.fading)) := List.mem_map_of_mem hl
    rw [a] at this
    exact List.all_eq_true.1 h3 _ this

theorem planFits_cons {c : Command} {cs : List Command} (h : planFits ws names age outs E k (c :: cs) = true) : c.placeable ws names outs E k = true ∧ (c.lossyAll [addedIn names age outs k]).sound = true ∧
    (addedAfter names age k c).all (·.1.sound) = true ∧ planFits ws names age outs E (k.after ws c) cs = true := by
  simp only [planFits, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem Added.enough (hA : A.Matches ws names age outs) : ∀ {bs : List Block} {k : Known}, Added ws names age outs k bs → (∀ n, Calls n (k.table n)) → planFits ws names age outs E k (bs.map (·.read)) = true → Enough A E k bs
  | [], _, _, _, _ => trivial
  | b :: bs, k, ⟨h, h'⟩, hc, hf => by
    obtain ⟨x, y, z, r⟩ := planFits_cons hf
    have h2 := Added.enough hA h' (fun n => (hc n).leaves _) r
    exact ⟨h.enough hA hc x y z, hA.shared.symm ▸ h2⟩

theorem Known.through_snoc : ∀ {bs : List Block} {k : Known}, k.through ws (bs ++ [b]) = (k.through ws bs).after ws b.read
  | [], _ => rfl
  | _ :: bs, _ => Known.through_snoc (bs := bs)

theorem Known.through_append : ∀ {as bs : List Block} {k : Known}, k.through ws (as ++ bs) = (k.through ws as).through ws bs
  | [], _, _ => rfl
  | _ :: as, _, _ => Known.through_append (as := as)

theorem planFits_append : ∀ {bs : List Block} {cs : List Command} {k : Known}, planFits ws names age outs E k (bs.map (·.read) ++ cs) = true →
    planFits ws names age outs E k (bs.map (·.read)) = true ∧ planFits ws names age outs E (k.through ws bs) cs = true ∧ ((∀ n, Calls n (k.table n)) → ∀ n, Calls n ((k.through ws bs).table n))
  | [], _, _, h => ⟨rfl, h, id⟩
  | b :: bs, cs, k, h => by
    have h0 := h
    obtain ⟨-, -, -, r⟩ := planFits_cons h
    obtain ⟨h1, h2, h3⟩ := planFits_append (bs := bs) (k := k.after ws b.read) r
    refine ⟨?_, h2, fun hc => h3 fun n => (hc n).leaves _⟩
    simp only [List.map_cons, List.cons_append, planFits, Bool.and_eq_true] at h0 ⊢
    exact ⟨h0.1, h1⟩

/-! ## The list that is written, and the statements that were read -/

/-- 意味: 書いた並びの側で分かっていること `k'` と、読んだ文の側で分かっていること `k` が、`names` のテーブルと、`outs` のテーブルが書かれたかどうかについて、同じこと。 -/
structure AgreeOn (names : List String) (outs : List Fading) (k' k : Known) : Prop where
  table : ∀ n ∈ names, k'.table n = k.table n
  used : ∀ f ∈ outs, k'.used f.table = k.used f.table

theorem AgreeOn.within (h : AgreeOn names outs k' k) : addedIn names age outs k' = addedIn names age outs k := by
  unfold addedIn
  congr 1
  · exact flatMap_congr fun n hn => by rw [h.table n hn]
  · exact List.filter_congr fun f hf => by rw [h.used f hf]

/-- 意味: 文 `c'` が、`names` のテーブルに残すものと、`ws` とその写しのほかのテーブルを書くかどうかについて、文 `c` と同じであること。`c` は、写しを書かない。 -/
structure ActsAs (ws names : List String) (c' c : Command) : Prop where
  leaves : ∀ n ∈ names, ∀ now, c'.leaves n now = c.leaves n now
  touches : ∀ n, n ∉ aside ws → c'.touches n = c.touches n
  plain : ∀ n, noCopy ws n = false → c.touches n = false
  beside : c'.isBeside = c.isBeside

theorem AgreeOn.after (h : AgreeOn names outs k' k) {c' c : Command} (hs : ActsAs ws names c' c) : AgreeOn names outs (k'.after (aside ws) c') (k.after ws c) := by
  refine ⟨fun n hn => ?_, fun f hf => ?_⟩
  · simp only [Known.after]; rw [h.table n hn, hs.leaves n hn]
  · simp only [Known.after, h.used f hf]
    congr 1
    by_cases h1 : f.table ∈ ws
    · have h2 : f.table ∈ aside ws := aside_iff.2 (.inl h1)
      simp [h1, h2]
    · cases h2 : noCopy ws f.table with
      | false => have h3 : f.table ∈ aside ws := aside_iff.2 (.inr h2); simp [h3, hs.plain _ h2]
      | true =>
        have h3 : f.table ∉ aside ws := fun h => (aside_iff.1 h).elim h1 fun h => by rw [h2] at h; cases h
        simp [h1, h3, hs.touches _ h3]

theorem AgreeOn.follows (h : AgreeOn names outs k' k) {b' : Block} (h1 : b'.Follows names age outs k') (hs : ActsAs ws names b'.read b.read) (hw : b'.within = b.within) (ha : b'.after = b.after) : b.Follows names age outs k := by
  refine ⟨by rw [← hw, h1.1, h.within], ?_⟩
  rw [← ha, h1.2]
  unfold addedAfter
  rw [hs.beside]
  split
  · rfl
  · exact flatMap_congr fun n hn => by rw [h.table n hn, hs.leaves n hn]

theorem planOf_cons {bs : List Block} {xs : List Command} (h : (b :: bs).map Block.frame = planOf ws names age outs k xs) :
    b.Follows names age outs k ∧ ∃ ys, bs.map Block.frame = planOf ws names age outs (k.after ws b.read) ys := by
  cases xs with
  | nil => cases h
  | cons c cs =>
    rw [planOf, List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : b.read = c := congrArg Frame.read h1
    subst h3
    exact ⟨⟨congrArg Frame.within h1, congrArg Frame.after h1⟩, cs, h2⟩

/-- What is written for the statements `bs`, each perhaps with another name of a table in it (`f`), is what `planOf` adds to the statements themselves. -/
theorem planOf_added (f : Block → Block) (hw : ∀ b, (f b).within = b.within) (ha : ∀ b, (f b).after = b.after) : ∀ {bs cs : List Block} {k' k : Known} {xs : List Command},
    (bs.map f ++ cs).map Block.frame = planOf (aside ws) names age outs k' xs → AgreeOn names outs k' k → (∀ b ∈ bs, ActsAs ws names (f b).read b.read) →
    Added ws names age outs k bs ∧ ∃ k2 ys, cs.map Block.frame = planOf (aside ws) names age outs k2 ys ∧ AgreeOn names outs k2 (k.through ws bs)
  | [], _, k', _, xs, h, hk, _ => ⟨trivial, k', xs, h, hk⟩
  | b :: bs, cs, k', k, xs, h, hk, hs => by
    obtain ⟨h1, ys, h2⟩ := planOf_cons (b := f b) (bs := bs.map f ++ cs) h
    obtain ⟨h3, h4⟩ := planOf_added f hw ha (bs := bs) h2 (hk.after (hs b (.head _))) fun b hb => hs b (.tail _ hb)
    exact ⟨⟨hk.follows h1 (hs b (.head _)) (hw b) (ha b), h3⟩, h4⟩

theorem Command.leaves_rename {w : String} {c : Command} {now : Option Target} (h : n ≠ w) (h1 : n ≠ copyName w) : (c.rename (toCopy w)).leaves n now = c.leaves n now := by
  induction c with
  | gated f c ih => exact ih
  | dml t d =>
    simp only [Command.rename, Command.leaves, Target.rename, toCopy]
    by_cases e : t.name = w
    · rw [ite_eq_left e, ite_eq_right (Ne.symm h1), ite_eq_right fun x => h (x.symm.trans e)]
    · rw [ite_eq_right e]
  | _ => rfl

theorem Command.touches_rename {w m : String} {c : Command} (h : m ≠ w) (h1 : m ≠ copyName w) : (c.rename (toCopy w)).touches m = c.touches m := by
  have hw : ∀ c : Command, (c.rename (toCopy w)).writes.contains m = c.writes.contains m := by
    intro c
    induction c with
    | gated f c ih => exact ih
    | dml t d =>
      simp only [Command.rename, Command.writes, Target.rename, toCopy]
      by_cases e : t.name = w
      · rw [ite_eq_left e, Bool.eq_iff_iff]; simp [h1, e, h]
      · rw [ite_eq_right e]
    | set ns q =>
      rw [Bool.eq_iff_iff]
      simp only [Command.rename, Command.writes, List.contains_iff_mem, List.mem_map, toCopy]
      refine ⟨fun ⟨x, h2, h3⟩ => ?_, fun h2 => ⟨m, h2, ite_eq_right h⟩⟩
      split at h3
      · exact absurd h3.symm h1
      · exact h3 ▸ h2
    | _ => rfl
  have hd : ∀ c : Command, (c.rename (toCopy w)).dropped = c.dropped := by
    intro c
    induction c with
    | gated f c ih => exact ih
    | _ => rfl
  unfold Command.touches; rw [hw, hd]

theorem Block.Plain.stands (h : b.Plain ws) : ActsAs ws names b.read b.read where
  leaves _ _ _ := rfl
  touches _ _ := rfl
  plain n hn := by
    simp only [Command.touches, Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
    exact ⟨fun hm => absurd (hn.symm.trans (h.writes n hm)) nofun, fun hm => absurd (hn.symm.trans (h.drops n hm)) nofun⟩
  beside := rfl

theorem Block.Plain.stands_renamed (h : b.Plain ws) {w : String} (hw : w ∈ ws) (hn : ∀ n ∈ names, noCopy ws n = true ∧ n ∉ ws) : ActsAs ws names (b.renamed (toCopy w)).read b.read where
  leaves n hm now := Command.leaves_rename (fun e => (hn n hm).2 (e ▸ hw)) (by simpa using List.all_eq_true.1 (hn n hm).1 _ hw)
  touches n hm := Command.touches_rename (fun e => hm (aside_iff.2 (.inl (e ▸ hw)))) fun e => hm (List.mem_append_right _ (List.mem_map.2 ⟨w, hw, e.symm⟩))
  plain := (h.stands (names := names)).plain
  beside := Command.rename_beside _ _

/-- **What is written for a script, copies included, leaves nothing out.**

題名: スクリプトの書いた並びは、行がどこで消えてもよい実行のために足りている

変数:
* `names`、`age`、`outs` — スクリプトの作るか変えるテーブルとその期限と、読むだけのテーブルの消えうる行。`ws`: ほかの者も書くテーブル
* `ts`、`tail` — 読んだ SQL の文のそれぞれと、最後に残る計算
* `as` — 代わりに書いたもの。`h`: 文ごとに `Turn.Written` のとおりである
* `k'`、`k` — 最初の文の前に分かっていること。書いた並びの側と、読んだ文の側
* `hg` — `names` の、在ると分かっているテーブルは、直せる形をしている -/
theorem turns_enough (hA : A.Matches ws names age outs) {tail : List Block} (ht : ∀ b ∈ tail, b.Plain ws) {ts : List Turn} {as : List Block} (h : Turns.Written ws ts as) : ∀ {k' k : Known} {xs : List Command},
    (as ++ tail).map Block.frame = planOf (aside ws) names age outs k' xs → AgreeOn names outs k' k → (∀ n, Calls n (k.table n)) →
    (∀ n ∈ names, (goes (age n) (k.table n)).all (·.1.sound) = true) → planFits ws names age outs E k (Turn.reads ts tail) = true → EnoughTurns A E tail k ts := by
  have hs := hA.shared
  subst hs
  induction h with
  | nil =>
    intro k' k xs h ha hc hg hf
    obtain ⟨h1, -⟩ := planOf_added id (fun _ => rfl) (fun _ => rfl) (bs := tail) (cs := []) (by simpa using h) ha fun b hb => (ht b hb).stands
    exact h1.enough hA hc (by simpa [Turn.reads] using hf)
  | @cons t ts bs cs hw hp hq hx _ ih =>
    intro k' k xs h ha hc hg hf
    have shape : Turn.reads (t :: ts) tail = (t.parts ++ [t.main]).map (·.read) ++ Turn.reads ts tail := by simp [Turn.reads]
    rw [shape] at hf
    obtain ⟨f1, f2, f3⟩ := planFits_append hf
    have hb : ∀ b ∈ t.parts, b.read.isBeside = true := fun b h => (hq b h).1
    have e1 : k.through A.shared (t.parts ++ [t.main]) = (k.through A.shared t.parts).after A.shared t.main.read := Known.through_snoc
    have hg2 : ∀ n ∈ names, (goes (age n) ((k.through A.shared (t.parts ++ [t.main])).table n)).all (·.1.sound) = true := fun n hn => by
      rw [e1, Known.parts hb]
      obtain ⟨-, f4, -⟩ := planFits_append (bs := t.parts) (cs := [t.main.read]) (by simpa using f1)
      rw [Known.parts hb] at f4
      obtain ⟨-, -, f5, -⟩ := planFits_cons f4
      cases hm : t.main.read.isBeside with
      | true =>
        show (goes _ (t.main.read.leaves n (k.table n))).all _ = true
        have := congrArg (fun k => k.table n) (Known.beside (A := A) (k := k) hm)
        rw [show t.main.read.leaves n (k.table n) = k.table n from this]; exact hg n hn
      | false =>
        rw [addedAfter, ite_eq_right (by rw [hm]; decide)] at f5
        exact List.all_eq_true.2 fun x hx => List.all_eq_true.1 f5 x (List.mem_flatMap.2 ⟨n, hn, hx⟩)
    -- the statement itself, wherever its additions are written
    have go : Added A.shared names age outs k (t.parts ++ [t.main]) → (∃ k2 ys, (cs ++ tail).map Block.frame = planOf (aside A.shared) names age outs k2 ys ∧ AgreeOn names outs k2 (k.through A.shared (t.parts ++ [t.main]))) →
        (∀ l ∈ t.before, k.table l.table.name = some l.table ∧ A.goes l.table = some l.fading ∧ l.table.Sound) → EnoughTurns A E tail k (t :: ts) := by
      intro g1 ⟨k2, ys, g2, g5⟩ g3
      have g4 := g1.enough hA hc f1
      have split : ∀ {ps : List Block} {k : Known}, Enough A E k (ps ++ [t.main]) → Enough A E k ps ∧ EnoughAt A E (k.through A.shared ps) t.main := by
        intro ps
        induction ps with
        | nil => exact fun h => ⟨trivial, h.1⟩
        | cons p ps ih => exact fun h => let ⟨x, y⟩ := ih h.2; ⟨⟨h.1, x⟩, y⟩
      obtain ⟨x, y⟩ := split g4
      exact ⟨g3, x, y, e1 ▸ ih g2 g5 (f3 hc) hg2 f2⟩
    rw [List.append_assoc] at h
    cases hw with
    | plain hs hb =>
      obtain ⟨g1, g2⟩ := planOf_added id (fun _ => rfl) (fun _ => rfl) (bs := t.parts ++ [t.main]) (cs := cs ++ tail) (by simpa using h) ha fun b hb => (hp b hb).stands
      exact go g1 g2 fun l hl => by rw [hb] at hl; cases hl
    | @copy u c hs hsu hwh hr hb hkw hne hm hmi =>
      have huw : u.name ∈ A.shared := by have := (Option.filter_eq_some_iff.1 hs).2; simpa using this
      obtain ⟨⟨-, a2⟩, zs, h2⟩ := planOf_cons (b := c) (bs := (t.parts ++ [t.main]).map (·.renamed (toCopy u.name)) ++ (cs ++ tail)) h
      have away : ∀ n ∈ names, copyName u.name ≠ n := fun n hn => by simpa [ne_comm] using List.all_eq_true.1 (hA.apart n hn).1 _ huw
      have l0 : ∀ n ∈ names, ∀ now, c.read.leaves n now = now := fun n hn now => by rw [hr]; simp only [Command.leaves, ite_eq_right (away n hn)]
      have b0 : c.read.isBeside = false := by rw [hr]; rfl
      have ha2 : AgreeOn names outs (k'.after (aside A.shared) c.read) k := by
        refine ⟨fun n hn => ?_, fun f hf => ?_⟩
        · simp only [Known.after]; rw [l0 n hn]; exact ha.table n hn
        · have mm : copyName u.name ∈ aside A.shared := List.mem_append_right _ (List.mem_map_of_mem huw)
          have : (c.read.touches f.table && !(aside A.shared).contains f.table) = false := by
            by_cases e : f.table = copyName u.name
            · simp [e, mm]
            · rw [hr]; simp [Command.touches, Command.writes, Command.dropped, e]
          simp only [Known.after, this, Bool.or_false]; exact ha.used f hf
      obtain ⟨g1, g2⟩ := planOf_added (·.renamed (toCopy u.name)) (fun _ => rfl) (fun _ => rfl) h2 ha2 fun b hb => (hp b hb).stands_renamed huw fun n hn => ⟨(hA.apart n hn).1, (hA.apart n hn).2.1⟩
      refine go g1 g2 fun l hl => ?_
      have : (l.table, l.fading) ∈ c.after.map (fun l => (l.table, l.fading)) := List.mem_map_of_mem (hb ▸ hl)
      rw [a2, addedAfter, ite_eq_right (by rw [b0]; decide), List.mem_flatMap] at this
      obtain ⟨n, hn, h3⟩ := this
      rw [l0 n hn, ha.table n hn] at h3
      obtain ⟨x1, x2, x3⟩ := (hc n).goes h3
      refine ⟨by rw [show l.table.name = n from x2]; exact x1, by rw [Wear.goes, show l.table.name = n from x2, hA.ages n hn]; exact x3, ?_⟩
      exact Target.sound_iff.1 (List.all_eq_true.1 (hg n hn) _ h3)

/-- **What is written for an operation leaves nothing out.**

題名: 操作の書いた並びは、行がどこで消えてもよい実行のために足りている

変数:
* `names`、`age`、`outs` — 期限のあるかもしれないテーブルとその期限と、読むだけのテーブルの消えうる行
* `bs` — 読んだ文と、書き加えたもの。`h`: `planOf` のとおりである。`hf`: `planFits` が確かめた
* `k` — 最初の文の前に分かっていること -/
theorem plan_enough (hA : A.Matches [] names age outs) {bs : List Block} {cs : List Command} (h : bs.map Block.frame = planOf [] names age outs k cs) (hc : ∀ n, Calls n (k.table n))
    (hf : planFits [] names age outs E k cs = true) : Enough A E k bs := by
  have hr : bs.map (·.read) = cs := by rw [← planOf_read (ws := []) (names := names) (age := age) (outs := outs) cs k, ← h, List.map_map]; rfl
  obtain ⟨h1, -⟩ := planOf_added id (fun _ => rfl) (fun _ => rfl) (ws := []) (bs := bs) (cs := []) (k := k) (xs := cs) (by rw [List.append_nil, List.map_id]; exact h) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    fun _ _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl, nofun, rfl⟩
  exact h1.enough hA hc (hr ▸ hf)
end

end Flowtract.GoogleSql.Tree
