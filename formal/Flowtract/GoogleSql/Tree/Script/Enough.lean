import Flowtract.GoogleSql.Tree.Script.PlannedTurns

/-!
# Flowtract.GoogleSql.Tree.Script.Enough — what `withLoss` and `onCopies` write leaves nothing out

`withLoss` adds the losses of one table to a list, `onCopies` the copies, and both compute what they add from the statements before. Here: the additions are sufficient in the sense
of `Enough` (`turns_enough` for a script with copies, `again_enough` for an operation, where one table after another is added), for every list of statements that passes
`Command.placeable`: what is asked there of a statement is about the statement alone, and a script that the conversion can write in nodes passes it, but for the cases named there.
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

/-! ## A script -/

section
variable {A : Wear} {E : String → Option Bool} {k : Known} {es : List Fading} {e : Schema.Expiry} {n : String} {b : Block}

/-- 意味: 文 `b` に書き加えたものが、`framesOf` のとおりであること。`now` は、その前のテーブル `n`。 -/
def Block.Follows (es : List Fading) (e : Schema.Expiry) (n : String) (now : Option Target) (b : Block) : Prop :=
  b.within = [(now.bind (Target.fading e)).toList ++ es] ∧ b.after.map (fun l => (l.table, l.fading)) = if b.read.isBeside then [] else goes e (b.read.leaves n now)

theorem framesOf_cons {now : Option Target} {bs : List Block} {xs : List Command} (h : (b :: bs).map Block.frame = framesOf es e n now xs) :
    b.Follows es e n now ∧ ∃ ys, bs.map Block.frame = framesOf es e n (b.read.leaves n now) ys := by
  cases xs with
  | nil => cases h
  | cons c cs =>
    rw [framesOf, List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : b.read = c := congrArg Frame.read h1
    subst h3
    exact ⟨⟨congrArg Frame.within h1, congrArg Frame.after h1⟩, cs, h2⟩

/-- 意味: 期限が 1 つのスクリプトの `Wear` であること。 -/
structure Wear.One (A : Wear) (e : Schema.Expiry) (n : String) (es : List Fading) : Prop where
  own : A.age n = e
  other : ∀ m, m ≠ n → A.age m = .never
  out : ∀ n f, A.out n = some f → f.table = n ∧ f ∈ es
  only : ∀ f ∈ es, noCopy A.shared f.table = true → A.out f.table = some f
  name : noCopy A.shared n = true
  names : ∀ n, A.out n ≠ none → noCopy A.shared n = true
  work : n ≠ Core.workName ∧ ∀ f ∈ es, f.table ≠ Core.workName

theorem Block.Follows.enough (h : b.Follows es e n (k.table n)) (hA : A.One e n es) (hc : ∀ n, Calls n (k.table n)) (hu : ∀ f ∈ es, noCopy A.shared f.table = true → k.used f.table = false)
    (h1 : b.read.placeable A.shared (if e = .never then [] else [n]) es E k = true) (h2 : (b.read.lossyAll [((k.table n).bind (Target.fading e)).toList ++ es]).sound = true)
    (h3 : (Tree.goes e (b.read.leaves n (k.table n))).all (·.1.sound) = true) : EnoughAt A E k b := by
  obtain ⟨w, a⟩ := h
  have mem : ∀ {m}, m ∈ (if e = .never then [] else [n]) → m = n := fun {m} h => by
    split at h
    · cases h
    · exact List.mem_singleton.1 h
  have own : e ≠ .never → n ∈ (if e = .never then [] else [n]) := fun h => by rw [ite_eq_right h]; exact .head _
  have never : ∀ {t : Target} {g}, t.fading e = some g → e ≠ .never := fun h h' => by rw [h', Target.fading, Fading.of_never] at h; cases h
  refine EnoughAt.of ⟨fun m hm => ?_, hA.out, hA.only⟩ hc h1 (fun g hg => ?_) (fun m hm => mem hm ▸ hA.name) hA.names (fun g hg => ?_) (w ▸ h2) (fun hb => ?_) (fun x hb => ?_) (fun l hl => ?_)
  · have : m = n := Classical.byContradiction fun h => hm (hA.other m h)
    subst this
    exact own (hA.own ▸ hm)
  · rw [w, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, Option.mem_toList, Option.bind_eq_some_iff]
    constructor
    · rintro (⟨t, a, b⟩ | h)
      · exact .inl ⟨n, own (never b), t, a, hA.own.symm ▸ b⟩
      · exact .inr ⟨h, hu g h hg⟩
    · rintro (⟨m, hm, t, a, b⟩ | ⟨h, -⟩)
      · cases mem hm; exact .inl ⟨t, a, hA.own ▸ b⟩
      · exact .inr h
  · rw [w, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, Option.mem_toList, Option.bind_eq_some_iff] at hg
    rcases hg with ⟨t, a, b⟩ | h
    · rw [Target.fading_table b, hc n t a]; exact hA.work.1
    · exact hA.work.2 g h
  · rw [hb] at a; exact List.map_eq_nil_iff.1 a
  · rw [a, hb]
    constructor
    · intro h
      have := ((hc n).leaves b.read).goes h
      exact ⟨n, own (never this.2.2), hA.own.symm ▸ h⟩
    · rintro ⟨m, hm, h⟩
      cases mem hm
      rw [hA.own] at h; exact h
  · have : (l.table, l.fading) ∈ b.after.map (fun l => (l.table, l.fading)) := List.mem_map_of_mem hl
    rw [a] at this
    split at this
    · cases this
    · exact List.all_eq_true.1 h3 _ this

theorem Command.leaves_rename {w : String} {c : Command} {now : Option Target} (h : n ≠ w) (h1 : n ≠ copyName w) : (c.rename (toCopy w)).leaves n now = c.leaves n now := by
  induction c with
  | gated f c ih => exact ih
  | dml t d =>
    simp only [Command.rename, Command.leaves, Target.rename, toCopy]
    by_cases e : t.name = w
    · rw [ite_eq_left e, ite_eq_right (Ne.symm h1), ite_eq_right fun x => h (x.symm.trans e)]
    · rw [ite_eq_right e]
  | _ => rfl

/-- 意味: `scriptFits` が、文の並びのうちの 1 つと、残りについて確かめること。 -/
theorem scriptFits_cons {ws : List String} {c : Command} {cs : List Command} (h : scriptFits ws es e n E k (c :: cs) = true) :
    c.placeable ws (if e = .never then [] else [n]) es E k = true ∧ (c.lossyAll [((k.table n).bind (Target.fading e)).toList ++ es]).sound = true ∧ (goes e (c.leaves n (k.table n))).all (·.1.sound) = true ∧
      (∀ f ∈ es, f.table ∈ ws ∨ noCopy ws f.table = false ∨ c.touches f.table = false) ∧ scriptFits ws es e n E (k.after ws c) cs = true := by
  simp only [scriptFits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  refine ⟨a, b, c, fun f hf => ?_, e⟩
  have := List.all_eq_true.1 d f hf
  simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true', or_assoc] at this
  exact this

theorem Known.unused {ws : List String} {c : Command} (h : ∀ f ∈ es, noCopy ws f.table = true → k.used f.table = false) (h1 : ∀ f ∈ es, f.table ∈ ws ∨ noCopy ws f.table = false ∨ c.touches f.table = false) :
    ∀ f ∈ es, noCopy ws f.table = true → (k.after ws c).used f.table = false := by
  intro f hf hn
  simp only [Known.after, h f hf hn, Bool.false_or]
  rcases h1 f hf with a | a | a
  · simp [a]
  · rw [hn] at a; cases a
  · rw [a]; rfl

/-- 意味: 並び `bs` に書き加えたものが、`framesOf` のとおりであること。 -/
def Following (es : List Fading) (e : Schema.Expiry) (n : String) (now : Option Target) (bs : List Block) : Prop := ∃ xs, bs.map Block.frame = framesOf es e n now xs

theorem following_enough (hA : A.One e n es) : ∀ {bs : List Block} {k : Known}, Following es e n (k.table n) bs → (∀ n, Calls n (k.table n)) →
    (∀ f ∈ es, noCopy A.shared f.table = true → k.used f.table = false) → scriptFits A.shared es e n E k (bs.map (·.read)) = true → Enough A E k bs
  | [], _, _, _, _, _ => trivial
  | b :: bs, k, ⟨xs, h⟩, hc, hu, hf => by
    obtain ⟨h1, h2⟩ := framesOf_cons h
    obtain ⟨x, y, z, d, r⟩ := scriptFits_cons hf
    exact ⟨h1.enough hA hc hu x y z, following_enough hA (k := k.after A.shared b.read) h2 (fun n => (hc n).leaves _) (Known.unused hu d) r⟩

theorem following_append {now : Option Target} : ∀ {as bs : List Block}, Following es e n now (as ++ bs) → Following es e n now as ∧ Following es e n (as.foldl (fun now b => b.read.leaves n now) now) bs
  | [], _, h => ⟨⟨[], rfl⟩, h⟩
  | a :: as, bs, ⟨xs, h⟩ => by
    cases xs with
    | nil => cases h
    | cons c cs =>
      have h0 := (framesOf_cons (b := a) h).1
      obtain ⟨-, ys, h2⟩ := framesOf_cons (b := a) h
      obtain ⟨⟨zs, h3⟩, h4⟩ := following_append (as := as) ⟨ys, h2⟩
      refine ⟨⟨a.read :: zs, ?_⟩, h4⟩
      rw [List.map_cons, h3, framesOf]
      congr 1
      cases a
      simp only [Block.frame]
      rw [← h0.1, ← h0.2]

/-- The statements on a copy have the additions of the statements. -/
theorem following_renamed {w : String} (h : n ≠ w) (h1 : n ≠ copyName w) : ∀ {bs : List Block} {now : Option Target}, Following es e n now (bs.map (·.renamed (toCopy w))) →
    Following es e n now bs ∧ (bs.map (·.renamed (toCopy w))).foldl (fun now b => b.read.leaves n now) now = bs.foldl (fun now b => b.read.leaves n now) now
  | [], _, _ => ⟨⟨[], rfl⟩, rfl⟩
  | b :: bs, now, ⟨xs, hx⟩ => by
    obtain ⟨⟨a1, a2⟩, h2⟩ := framesOf_cons (b := b.renamed (toCopy w)) hx
    have hl : (b.renamed (toCopy w)).read.leaves n now = b.read.leaves n now := Command.leaves_rename h h1
    rw [hl] at h2 a2
    obtain ⟨⟨zs, h3⟩, h4⟩ := following_renamed h h1 (bs := bs) h2
    refine ⟨⟨b.read :: zs, ?_⟩, by simp only [List.map_cons, List.foldl_cons, hl]; exact h4⟩
    rw [List.map_cons, h3, framesOf]
    congr 1
    have a3 : b.after.map (fun l => (l.table, l.fading)) = if b.read.isBeside then [] else goes e (b.read.leaves n now) := by
      rw [← Command.rename_beside (toCopy w) b.read]; exact a2
    have a1 : b.within = _ := a1
    cases b
    simp only [Block.frame]
    rw [← a1, ← a3]

theorem Known.through_snoc {ws : List String} : ∀ {bs : List Block} {k : Known}, k.through ws (bs ++ [b]) = (k.through ws bs).after ws b.read
  | [], _ => rfl
  | _ :: bs, _ => Known.through_snoc (bs := bs)

theorem Known.through_table {ws : List String} : ∀ {bs : List Block} {k : Known}, (k.through ws bs).table n = bs.foldl (fun now b => b.read.leaves n now) (k.table n)
  | [], _ => rfl
  | b :: bs, k => Known.through_table (bs := bs) (k := k.after ws b.read)

theorem scriptFits_append {ws : List String} : ∀ {bs : List Block} {cs : List Command} {k : Known}, scriptFits ws es e n E k (bs.map (·.read) ++ cs) = true →
    scriptFits ws es e n E k (bs.map (·.read)) = true ∧ scriptFits ws es e n E (k.through ws bs) cs = true ∧
      ((∀ f ∈ es, noCopy ws f.table = true → k.used f.table = false) → ∀ f ∈ es, noCopy ws f.table = true → (k.through ws bs).used f.table = false) ∧
      ((∀ n, Calls n (k.table n)) → ∀ n, Calls n ((k.through ws bs).table n)) ∧
      ((goes e (k.table n)).all (·.1.sound) = true → (goes e ((k.through ws bs).table n)).all (·.1.sound) = true)
  | [], _, _, h => ⟨rfl, h, id, id, id⟩
  | b :: bs, cs, k, h => by
    have h0 := h
    obtain ⟨-, -, g, d, r⟩ := scriptFits_cons h
    obtain ⟨h1, h2, h3, h4, h5⟩ := scriptFits_append (bs := bs) (k := k.after ws b.read) r
    refine ⟨?_, h2, fun hu => h3 (Known.unused hu d), fun hc => h4 fun n => (hc n).leaves _, fun _ => h5 g⟩
    simp only [List.map_cons, List.cons_append, scriptFits, Bool.and_eq_true] at h0 ⊢
    exact ⟨h0.1, h1⟩

/-- **What is written for a script, copies included, leaves nothing out.**

題名: スクリプトの書いた並びは、行がどこで消えてもよい実行のために足りている

変数:
* `ts`、`tail` — 読んだ SQL の文のそれぞれと、最後に残る計算
* `as` — 代わりに書いたもの。`h`: 文ごとに `Turn.Written` のとおりである
* `k` — 最初の文の前に分かっていること -/
theorem turns_enough (hA : A.One e n es) (hn : n ∉ A.shared) {tail : List Block} {ts : List Turn} {as : List Block} (h : Turns.Written A.shared ts as) : ∀ {k : Known},
    Following es e n (k.table n) (as ++ tail) → (∀ n, Calls n (k.table n)) → (∀ f ∈ es, noCopy A.shared f.table = true → k.used f.table = false) →
    (goes e (k.table n)).all (·.1.sound) = true → scriptFits A.shared es e n E k (Turn.reads ts tail) = true → EnoughTurns A E tail k ts := by
  induction h with
  | nil => intro k h hc hu hg hf; exact following_enough hA h hc hu (by simpa [Turn.reads] using hf)
  | @cons t ts bs cs hw hp hq hx _ ih =>
    intro k h hc hu hg hf
    have shape : Turn.reads (t :: ts) tail = (t.parts ++ [t.main]).map (·.read) ++ Turn.reads ts tail := by simp [Turn.reads]
    rw [shape] at hf
    obtain ⟨f1, f2, f3, f4, f5⟩ := scriptFits_append hf
    -- the statement itself, wherever its additions are written
    have go : Following es e n (k.table n) (t.parts ++ [t.main]) → Following es e n ((t.parts ++ [t.main]).foldl (fun now b => b.read.leaves n now) (k.table n)) (cs ++ tail) →
        (∀ l ∈ t.before, k.table l.table.name = some l.table ∧ A.goes l.table = some l.fading ∧ l.table.Sound) → EnoughTurns A E tail k (t :: ts) := by
      intro g1 g2 g3
      have g4 := following_enough hA g1 hc hu f1
      have split : ∀ {ps : List Block} {k : Known}, Enough A E k (ps ++ [t.main]) → Enough A E k ps ∧ EnoughAt A E (k.through A.shared ps) t.main := by
        intro ps
        induction ps with
        | nil => exact fun h => ⟨trivial, h.1⟩
        | cons p ps ih => exact fun h => let ⟨x, y⟩ := ih h.2; ⟨⟨h.1, x⟩, y⟩
      have e1 : k.through A.shared (t.parts ++ [t.main]) = (k.through A.shared t.parts).after A.shared t.main.read := Known.through_snoc
      obtain ⟨x, y⟩ := split g4
      rw [e1] at f2 f3 f4 f5
      refine ⟨g3, x, y, ih ?_ (f4 hc) (f3 hu) (f5 hg) f2⟩
      rw [← e1, Known.through_table]; exact g2
    rw [List.append_assoc] at h
    cases hw with
    | plain hs hb =>
      obtain ⟨g1, g2⟩ := following_append h
      exact go g1 g2 fun l hl => by rw [hb] at hl; cases hl
    | @copy u c hs hsu hwh hr ha hkw hne hm hmi =>
      have huw : u.name ∈ A.shared := by have := (Option.filter_eq_some_iff.1 hs).2; simpa using this
      obtain ⟨xs, h⟩ := h
      rw [List.cons_append, List.map_cons, ← List.map_cons] at h
      obtain ⟨⟨-, a2⟩, h2⟩ := framesOf_cons h
      have away : n ≠ copyName u.name := by simpa using List.all_eq_true.1 hA.name _ huw
      have l0 : c.read.leaves n (k.table n) = k.table n := by rw [hr]; simp only [Command.leaves, ite_eq_right (Ne.symm away)]
      have b0 : c.read.isBeside = false := by rw [hr]; rfl
      rw [l0] at h2 a2
      obtain ⟨g1, g2⟩ := following_append h2
      obtain ⟨g3, g4⟩ := following_renamed (w := u.name) (fun e => hn (by rw [e]; exact huw)) away g1
      rw [g4] at g2
      refine go g3 g2 fun l hl => ?_
      have : (l.table, l.fading) ∈ c.after.map (fun l => (l.table, l.fading)) := List.mem_map_of_mem (ha ▸ hl)
      rw [a2, b0] at this
      obtain ⟨x1, x2, x3⟩ := (hc n).goes this
      refine ⟨by rw [show l.table.name = n from x2]; exact x1, by rw [Wear.goes, show l.table.name = n from x2, hA.own]; exact x3, ?_⟩
      exact Target.sound_iff.1 (List.all_eq_true.1 hg _ this)
end

/-! ## An operation -/

section
variable {A : Wear} {E : String → Option Bool} {names : List String} {age : String → Schema.Expiry} {outs : List Fading}

/-- **What is written for an operation leaves nothing out.**

題名: 操作の書いた並びは、行がどこで消えてもよい実行のために足りている

変数:
* `names`、`outs` — 期限のあるかもしれないテーブルと、読むだけのテーブルの消えうる行
* `bs` — 読んだ文と、書き加えたもの。`h`: `planOf` のとおりである。`hf`: `planFits` が確かめた
* `k` — 最初の文の前に分かっていること -/
theorem plan_enough (hA : A.Lists names outs) (hs : A.shared = []) (ha : ∀ n ∈ names, A.age n = age n) (hw : (∀ n ∈ names, n ≠ Core.workName) ∧ ∀ f ∈ outs, f.table ≠ Core.workName) :
    ∀ {bs : List Block} {k : Known} {cs : List Command}, bs.map Block.frame = planOf names age outs k cs → (∀ n, Calls n (k.table n)) → planFits names outs E k (planOf names age outs k cs) = true → Enough A E k bs
  | [], _, _, _, _, _ => trivial
  | b :: bs, k, [], h, _, _ => by cases h
  | b :: bs, k, c :: cs, h, hc, hf => by
    have free : ∀ n, noCopy A.shared n = true := fun n => by rw [hs]; rfl
    rw [planOf, List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : b.read = c := congrArg Frame.read h1
    subst e1
    have e2 := congrArg Frame.within h1
    have e3 := congrArg Frame.after h1
    simp only [Block.frame] at e2 e3
    rw [planOf, planFits] at hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := hf
    refine ⟨EnoughAt.of hA hc (hs.symm ▸ f1) (fun g _ => ?_) (fun n _ => free n) (fun n _ => free n) (fun g hg => ?_) (e2 ▸ f2) (fun hb => ?_) (fun x hb => ?_) (fun l hl => ?_), ?_⟩
    · rw [e2, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, List.mem_flatMap, List.mem_filter]
      refine or_congr ⟨fun ⟨n, hn, h⟩ => ?_, fun ⟨n, hn, t, x, y⟩ => ⟨n, hn, ?_⟩⟩ (and_congr .rfl (by simp))
      · rw [Option.mem_toList, Option.bind_eq_some_iff] at h
        obtain ⟨t, x, y⟩ := h
        exact ⟨n, hn, t, x, ha n hn ▸ y⟩
      · rw [Option.mem_toList, Option.bind_eq_some_iff]
        exact ⟨t, x, ha n hn ▸ y⟩
    · rw [e2, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, List.mem_flatMap, List.mem_filter] at hg
      rcases hg with ⟨n, hn, h⟩ | ⟨h, -⟩
      · rw [Option.mem_toList, Option.bind_eq_some_iff] at h
        obtain ⟨t, x, y⟩ := h
        rw [Target.fading_table y, hc n t x]; exact hw.1 n hn
      · exact hw.2 g h
    · rw [hb] at e3; exact List.map_eq_nil_iff.1 e3
    · rw [e3, hb]
      show x ∈ names.flatMap _ ↔ _
      rw [List.mem_flatMap]
      exact ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, ha n hn ▸ h⟩, fun ⟨n, hn, h⟩ => ⟨n, hn, ha n hn ▸ h⟩⟩
    · have : (l.table, l.fading) ∈ b.after.map (fun l => (l.table, l.fading)) := List.mem_map_of_mem hl
      rw [e3] at this
      exact List.all_eq_true.1 f3 _ this
    · rw [hs]
      exact plan_enough hA hs ha hw h2 (fun n => (hc n).leaves _) f4

theorem planOf_read {names : List String} {age : String → Schema.Expiry} {outs : List Fading} : ∀ (cs : List Command) (k : Known), (planOf names age outs k cs).map (·.read) = cs
  | [], _ => rfl
  | c :: cs, k => by rw [planOf, List.map_cons, planOf_read cs]

/-- 題名: 期限で行が消えるテーブルが無ければ、何も書き加えない -/
theorem planOf_none {age : String → Schema.Expiry} : ∀ (cs : List Command) (k : Known), (planOf [] age [] k cs).flatMap Frame.written = cs
  | [], _ => rfl
  | c :: cs, k => by
    rw [planOf, List.flatMap_cons, planOf_none cs]
    simp [Frame.written, Command.lossyAll, Command.lossy_nil]
end

end Flowtract.GoogleSql.Tree
