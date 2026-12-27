import Flowtract.Reading.Parse

/-!
# Flowtract.Reading.Document — a reading as a whole: nested blocks, lines, characters

A reading is a nested list of blocks (`Blocks`). A block is one line — a tree of the
grammar — with the blocks below it. Blocks at one level that belong together (the variables,
the premises, the conclusion of one statement) follow each other; a new entry of a list
begins with the sign `・`. The nesting is the nesting of the logic, and it is written with
indentation only.

`Blocks.text` writes the characters. **`read` takes nothing but characters and the grammar**
and gives the nested structure back, if there is exactly one:

* `read_sound`, `read_unique` — what `read` gives has exactly these characters, and no
  other nested structure of the grammar has them;
* `same_text` — so two readings that were accepted (`read` gives them back) and have the
  same characters are the same structure;
* `segments_text` — the pieces handed to the browser, joined, are exactly these characters,
  with indentation, entry signs and line breaks.

Which lines are premises, which is the conclusion, what a "for all" or a branch covers is
read from the blocks in `Flowtract.Reading.Logic`.

What these theorems are about is the structure and the characters. That the structure is
the one of a Lean proposition is compared on every run by the generator, and that a person
understands the words as they are meant is not a matter of proof.
-/

namespace Flowtract.Reading

/-- 意味: 読み下しの 1 行。字下げの数、一覧の項目の始まりかどうか、行の構造。 -/
structure Line where
  lead : Nat
  bullet : Bool
  tree : Tree
  deriving Inhabited

def indent : Nat → Txt → Txt
  | 0, cs => cs
  | n + 1, cs => '　' :: indent n cs

/-- The characters of a line. -/
def Line.text (l : Line) : Txt := indent l.lead (if l.bullet then '・' :: l.tree.text else l.tree.text)

/-- Lines, in order: a name may be used on the lines after the one that introduces it. Which
part of the reading a name is meant for (its scope) is decided where the structure is turned
into a Lean term. -/
def LinesOk (G : Grammar) : List Txt → List Line → Prop
  | _, [] => True
  | scope, l :: ls => l.tree.Ok G scope .line ∧ LinesOk G (l.tree.names ++ scope) ls

/-- Lines joined with line breaks. -/
def joinLines : List Txt → Txt
  | [] => []
  | [a] => a
  | a :: b :: rest => a ++ '\n' :: joinLines (b :: rest)

/-- A text cut at its line breaks. -/
def cutLines : Txt → Txt × List Txt
  | [] => ([], [])
  | c :: cs =>
    let (a, rest) := cutLines cs
    if c = '\n' then ([], a :: rest) else (c :: a, rest)

theorem cut_nobreak : ∀ (a : Txt), '\n' ∉ a → cutLines a = (a, [])
  | [], _ => rfl
  | c :: cs, h => by
    have hc : c ≠ '\n' := fun e => h (by simp [e])
    have := cut_nobreak cs (fun hm => h (.tail _ hm))
    simp [cutLines, this, hc]

theorem cut_append : ∀ (a b : Txt), '\n' ∉ a → cutLines (a ++ '\n' :: b) = (a, (cutLines b).1 :: (cutLines b).2)
  | [], b, _ => by simp [cutLines]
  | c :: cs, b, h => by
    have hc : c ≠ '\n' := fun e => h (by simp [e])
    have := cut_append cs b (fun hm => h (.tail _ hm))
    simp [cutLines, this, hc]

/-- Cutting undoes joining, for lines without a line break inside. -/
theorem cut_join : ∀ (a : Txt) (ls : List Txt), (∀ l ∈ a :: ls, '\n' ∉ l) →
    cutLines (joinLines (a :: ls)) = (a, ls)
  | a, [], h => cut_nobreak a (h a (.head _))
  | a, b :: rest, h => by
    have := cut_join b rest (fun l hl => h l (.tail _ hl))
    rw [joinLines, cut_append _ _ (h a (.head _)), this]

theorem join_cut : ∀ (cs : Txt), joinLines ((cutLines cs).1 :: (cutLines cs).2) = cs
  | [] => rfl
  | c :: cs => by
    have ih := join_cut cs
    simp only [cutLines]
    split
    · next e => subst e; simpa [joinLines] using ih
    · cases hr : (cutLines cs).2 with
      | nil => rw [hr] at ih; simpa [joinLines] using ih
      | cons b rest => rw [hr] at ih; simpa [joinLines] using ih

/-! ## A line has no line break inside -/

theorem visible_ne {c : Char} (h : visible c = true) : c ≠ '\n' := by
  rintro rfl; revert h; decide

theorem strRest_nobreak : ∀ (cs : Txt), strRest cs = true → '\n' ∉ cs
  | [], _ => by simp
  | [c], h => by
    intro hm
    have : c = '\n' := (List.mem_singleton.1 hm).symm
    subst this; revert h; decide
  | c :: d :: cs, h => by
    by_cases hb : c = '\\'
    · subst hb
      simp only [strRest, Bool.and_eq_true] at h
      have := strRest_nobreak cs h.2
      simp [this, Ne.symm (visible_ne h.1)]
    · have h' : visible c = true ∧ strRest (d :: cs) = true := by
        unfold strRest at h
        split at h
        · next e => cases e
        · next e => cases e
        · next e => injection e with e1 _; exact absurd e1 hb
        · next e =>
          injection e with e1 e2; subst e1 e2
          simp only [Bool.and_eq_true] at h
          exact ⟨h.1.2, h.2⟩
      have := strRest_nobreak (d :: cs) h'.2
      intro hm
      rcases List.mem_cons.1 hm with e | hm
      · exact visible_ne h'.1 e.symm
      · exact this hm

theorem leanRest_nobreak : ∀ (cs : Txt), leanRest cs = true → '\n' ∉ cs
  | [], _ => by simp
  | c :: cs, h => by
    unfold leanRest at h
    split at h
    · next e => cases e
    · next e => injection e with e1 e2; subst e1 e2; decide
    · next e =>
      injection e with e1 e2; subst e1 e2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have := leanRest_nobreak _ h.2
      simp [this, Ne.symm h.1.2]

theorem name_nobreak {cs : Txt} (h : nameOk cs = true) : '\n' ∉ cs := by
  simp only [nameOk, Bool.and_eq_true, List.all_eq_true] at h
  intro hm; exact absurd (h.1.1.2 _ hm) (by decide)

theorem tok_nobreak (G : Grammar) {scope : List Txt} {k : Tok} {cs : Txt}
    (h : G.tokOk scope k cs = true) : '\n' ∉ cs := by
  simp only [Grammar.tokOk, Bool.and_eq_true] at h
  replace h := h.2
  cases k with
  | var =>
    simp only [Grammar.tokOk.kindOk, Bool.and_eq_true] at h
    exact name_nobreak h.2
  | const =>
    simp only [Grammar.tokOk.kindOk, Bool.and_eq_true] at h
    exact name_nobreak h.1.2
  | field =>
    simp only [Grammar.tokOk.kindOk, Bool.and_eq_true] at h
    exact name_nobreak h.2
  | name => exact name_nobreak h
  | num =>
    simp only [Grammar.tokOk.kindOk, numOk, Bool.and_eq_true, List.all_eq_true] at h
    intro hm; exact absurd (h.1.2 _ hm) (by decide)
  | str =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [Grammar.tokOk.kindOk] at h
      unfold strOk at h
      split at h
      · next heq => injection heq with e1 e2; subst e1 e2; simp [strRest_nobreak _ h]
      · cases h
  | lean =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [Grammar.tokOk.kindOk] at h
      unfold leanOk at h
      split at h
      · next heq => injection heq with e1 e2; subst e1 e2; simp [leanRest_nobreak _ h]
      · cases h

mutual
theorem tree_nobreak (G : Grammar) : ∀ (t : Tree) (scope : List Txt) (c : Cat), t.Ok G scope c → '\n' ∉ t.text
  | .tok k cs, scope, _, h => tok_nobreak G (scope := scope) h.2
  | .node r ks, scope, _, h => by
    have hr := List.all_eq_true.1 G.drawn r h.1.1
    simp only [Rule.drawn, Bool.and_eq_true, List.all_eq_true] at hr
    have hh : '\n' ∉ r.head := fun hm => visible_ne (hr.1 _ hm) rfl
    have hk := kids_nobreak G ks scope r.holes h.2.2 (fun x hx hm => visible_ne (hr.2 x hx _ hm) rfl)
    simp [Tree.text, hh, hk]
theorem kids_nobreak (G : Grammar) : ∀ (ks : Kids) (scope : List Txt) (hs : List (Cat × Txt)),
    ks.Ok G scope hs → (∀ h ∈ hs, '\n' ∉ h.2) → '\n' ∉ ks.fill hs
  | .nil, _, _, _, _ => by simp [Kids.fill]
  | .cons _ _, _, [], h, _ => absurd h (by simp [Kids.Ok])
  | .cons t ks, scope, (c, a) :: hs, h, hb => by
    have h1 := tree_nobreak G t scope c h.1
    have h2 := kids_nobreak G ks _ hs h.2 (fun x hx => hb x (.tail _ hx))
    have h3 : '\n' ∉ a := hb (c, a) (.head _)
    simp [Kids.fill, h1, h2, h3]
end

theorem indent_nobreak : ∀ (n : Nat) (cs : Txt), '\n' ∉ cs → '\n' ∉ indent n cs
  | 0, _, h => h
  | n + 1, cs, h => by simp [indent, indent_nobreak n cs h]

theorem line_nobreak (G : Grammar) {l : Line} {scope : List Txt} (h : l.tree.Ok G scope .line) :
    '\n' ∉ l.text := by
  have := tree_nobreak G _ _ _ h
  refine indent_nobreak _ _ ?_
  split <;> simp [this]

theorem lines_nobreak (G : Grammar) : ∀ (ls : List Line) (scope : List Txt), LinesOk G scope ls →
    ∀ l ∈ ls.map Line.text, '\n' ∉ l
  | [], _, _ => by simp
  | l :: ls, scope, h => by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact line_nobreak G h.1
    · exact lines_nobreak G ls _ h.2 x hx

/-! ## One line from its characters -/

variable {G : Grammar}

/-- A line with exactly these characters. -/
def CandL (G : Grammar) (scope : List Txt) (cs : Txt) (l : Line) : Prop :=
  l.tree.Ok G scope .line ∧ l.text = cs

/-- How deep the search for a structure goes; a deeper structure is not looked for and ends
in `unsure`. -/
def searchDepth : Nat := 400

/-- A line without indentation that does not begin an entry. -/
def parsePlain (ix : Index G) (scope : List Txt) (cs : Txt) (tab : Tab G) :
    { r : Res Line // r.Says (fun l => CandL G scope cs l ∧ l.lead = 0 ∧ l.bullet = false) } × Tab G :=
  match parse ix searchDepth scope .line cs tab with
  | (⟨.none, h⟩, tab) => (⟨.none, by
      rintro ⟨_, _, t⟩ ⟨⟨ho, ht⟩, rfl, rfl⟩; exact h t ⟨ho, ht⟩⟩, tab)
  | (⟨.unsure, _⟩, tab) => (⟨.unsure, trivial⟩, tab)
  | (⟨.one t, h⟩, tab) => (⟨.one ⟨0, false, t⟩, ⟨⟨h.1.1, h.1.2⟩, rfl, rfl⟩, by
      rintro ⟨_, _, t'⟩ ⟨⟨ho, ht⟩, rfl, rfl⟩; rw [h.2 t' ⟨ho, ht⟩]⟩, tab)

/-- A line with any indentation. -/
def parseLead (ix : Index G) (scope : List Txt) : (cs : Txt) → (tab : Tab G) →
    { r : Res Line // r.Says (CandL G scope cs) } × Tab G
  | [], tab =>
    let (plain, tab) := parsePlain ix scope [] tab
    (⟨plain.1, by
        refine plain.2.congr fun l => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        obtain ⟨n, b, t⟩ := l
        have ht := h.2
        cases n with
        | succ n => simp [Line.text, indent] at ht
        | zero => cases b with
          | true => simp [Line.text, indent] at ht
          | false => exact ⟨rfl, rfl⟩⟩, tab)
  | c :: rest, tab =>
      let (plain, tab) := parsePlain ix scope (c :: rest) tab
      -- an entry begins here
      let (b, tab) : { r : Res Line // r.Says (fun l => CandL G scope (c :: rest) l ∧ l.lead = 0 ∧ l.bullet = true) } × Tab G :=
        if hc : c = '・' then
          let (b, tab) := parse ix searchDepth scope .line rest tab
          (match b with
          | ⟨.none, h⟩ => ⟨.none, by
              rintro ⟨_, _, t⟩ ⟨⟨ho, ht⟩, rfl, rfl⟩
              exact h t ⟨ho, by simpa [Line.text, indent, hc] using ht⟩⟩
          | ⟨.unsure, _⟩ => ⟨.unsure, trivial⟩
          | ⟨.one t, h⟩ => ⟨.one ⟨0, true, t⟩,
              ⟨⟨h.1.1, by simpa [Line.text, indent, hc] using h.1.2⟩, rfl, rfl⟩, by
              rintro ⟨_, _, t'⟩ ⟨⟨ho, ht⟩, rfl, rfl⟩
              rw [h.2 t' ⟨ho, by simpa [Line.text, indent, hc] using ht⟩]⟩, tab)
        else (⟨.none, by
          rintro ⟨_, _, t⟩ ⟨⟨_, ht⟩, rfl, rfl⟩
          simp [Line.text, indent] at ht; exact hc ht.1.symm⟩, tab)
      -- one more sign of indentation
      let (d, tab) : { r : Res Line // r.Says (fun l => CandL G scope (c :: rest) l ∧ l.lead ≠ 0) } × Tab G :=
        if hc : c = '　' then
          let (d, tab) := parseLead ix scope rest tab
          (match d with
          | ⟨.none, h⟩ => ⟨.none, by
              rintro ⟨n, b, t⟩ ⟨⟨ho, ht⟩, hn⟩
              cases n with
              | zero => exact hn rfl
              | succ n => exact h ⟨n, b, t⟩ ⟨ho, by simpa [Line.text, indent, hc] using ht⟩⟩
          | ⟨.unsure, _⟩ => ⟨.unsure, trivial⟩
          | ⟨.one l, h⟩ => ⟨.one { l with lead := l.lead + 1 },
              ⟨⟨h.1.1, by simpa [Line.text, indent, hc] using h.1.2⟩, by simp⟩, by
              rintro ⟨n, b, t⟩ ⟨⟨ho, ht⟩, hn⟩
              cases n with
              | zero => exact absurd rfl hn
              | succ n =>
                have := h.2 ⟨n, b, t⟩ ⟨ho, by simpa [Line.text, indent, hc] using ht⟩
                rw [← this]⟩, tab)
        else (⟨.none, by
          rintro ⟨n, b, t⟩ ⟨⟨_, ht⟩, hn⟩
          cases n with
          | zero => exact hn rfl
          | succ n => simp [Line.text, indent] at ht; exact hc ht.1.symm⟩, tab)
      (⟨(plain.1.or b.1).or d.1, by
        refine Res.or_says (P := fun l => CandL G scope (c :: rest) l ∧ l.lead = 0)
          (Res.or_says plain.2 b.2 (fun l => ?_)) d.2 (fun l => ?_)
        · cases l.bullet <;> simp
        · constructor
          · intro h
            rcases Nat.eq_zero_or_pos l.lead with h0 | h0
            · exact .inl ⟨h, h0⟩
            · exact .inr ⟨h, by omega⟩
          · rintro (h | h) <;> exact h.1⟩, tab)

/-- All lines, each with the names introduced before it. -/
def parseLines (ix : Index G) : (scope : List Txt) → Tab G → (cs : List Txt) →
    { r : Res (List Line) // r.Says (fun ls => LinesOk G scope ls ∧ ls.map Line.text = cs) }
  | _, _, [] => ⟨.one [], ⟨trivial, rfl⟩, by rintro ls ⟨_, h⟩; simpa using h⟩
  | scope, tab, c :: cs =>
    match parseLead ix scope c tab with
    | (⟨.none, h⟩, _) => ⟨.none, by
        rintro ls ⟨ho, ht⟩
        cases ls with
        | nil => cases ht
        | cons l ls => injection ht with h1 h2; exact h l ⟨ho.1, h1⟩⟩
    | (⟨.unsure, _⟩, _) => ⟨.unsure, trivial⟩
    | (⟨.one l, h⟩, tab) =>
      let more : { r : Res (List Line) // r.Says (fun ls => LinesOk G (l.tree.names ++ scope) ls ∧ ls.map Line.text = cs) } :=
        if hn : l.tree.names = [] then
          let f := parseLines ix scope tab cs
          ⟨f.1, by rw [hn]; exact f.2⟩
        else parseLines ix (l.tree.names ++ scope) tab cs
      match more with
      | ⟨.none, hm⟩ => ⟨.none, by
          rintro ls ⟨ho, ht⟩
          cases ls with
          | nil => cases ht
          | cons l' ls =>
            injection ht with h1 h2
            have e := h.2 l' ⟨ho.1, h1⟩
            subst e
            exact hm ls ⟨ho.2, h2⟩⟩
      | ⟨.unsure, _⟩ => ⟨.unsure, trivial⟩
      | ⟨.one ls, hm⟩ => ⟨.one (l :: ls), ⟨⟨h.1.1, hm.1.1⟩, by simp [hm.1.2, h.1.2]⟩, by
          rintro ls' ⟨ho, ht⟩
          cases ls' with
          | nil => cases ht
          | cons l' ls' =>
            injection ht with h1 h2
            have e := h.2 l' ⟨ho.1, h1⟩
            subst e
            rw [hm.2 ls' ⟨ho.2, h2⟩]⟩

/-! ## The nested blocks -/

mutual
/-- 意味: 読み下しのまとまり 1 つ。1 行と、その下に字下げして並ぶまとまり。`bullet` は、一覧の項目の
始まりであることを表す。 -/
inductive Block where
  | mk (bullet : Bool) (head : Tree) (below : Blocks)
inductive Blocks where
  | nil
  | cons (b : Block) (rest : Blocks)
end

instance : Inhabited Blocks := ⟨.nil⟩
instance : Inhabited Block := ⟨.mk false default .nil⟩

mutual
/-- The lines of blocks at a level of nesting. The sign of an entry takes the place of the
last sign of indentation. -/
def Block.lines : Block → Nat → List Line
  | .mk b t below, n => ⟨if b then n - 1 else n, b, t⟩ :: below.lines (n + 1)
def Blocks.lines : Blocks → Nat → List Line
  | .nil, _ => []
  | .cons b rest, n => b.lines n ++ rest.lines n
end

/-- No block of the outermost level is an entry of a list. -/
def Blocks.plain : Blocks → Bool
  | .nil => true
  | .cons (.mk b _ _) rest => !b && rest.plain

/-- **The characters of a reading.** -/
def Blocks.text (bs : Blocks) : Txt := joinLines ((bs.lines 0).map Line.text)

/-- **The readings of a grammar.** -/
def Blocks.Ok (G : Grammar) (bs : Blocks) : Prop :=
  bs.plain = true ∧ bs.lines 0 ≠ [] ∧ LinesOk G [] (bs.lines 0)

/-- The level of nesting a line stands at. -/
def Line.level (l : Line) : Nat := l.lead + (if l.bullet then 1 else 0)

/-- Lines from the first one that is not deeper than `n - 1` on; nothing about the rest. -/
def Below (n : Nat) (ls : List Line) : Prop := ∀ l ∈ ls.head?, l.level < n

mutual
/-- The blocks are determined by their lines (with what follows them). -/
theorem block_lines_inj : ∀ (b b' : Block) (n : Nat) (r r' : List Line), (0 < n ∨ (∃ t k t' k', b = .mk false t k ∧ b' = .mk false t' k')) →
    Below (n + 1) r → Below (n + 1) r' → b.lines n ++ r = b'.lines n ++ r' → b = b' ∧ r = r'
  | .mk b t ks, .mk b' t' ks', n, r, r', hn, hr, hr', h => by
    simp only [Block.lines, List.cons_append] at h
    injection h with h1 h2
    injection h1 with h3 h4 h5
    obtain ⟨e1, e2⟩ := blocks_lines_inj ks ks' (n + 1) r r' (.inl (Nat.succ_pos _)) hr hr' h2
    subst h4 h5 e1 e2
    exact ⟨rfl, rfl⟩
theorem blocks_lines_inj : ∀ (bs bs' : Blocks) (n : Nat) (r r' : List Line),
    (0 < n ∨ (bs.plain = true ∧ bs'.plain = true)) → Below n r → Below n r' →
    bs.lines n ++ r = bs'.lines n ++ r' → bs = bs' ∧ r = r'
  | .nil, .nil, n, r, r', _, _, _, h => ⟨rfl, by simpa [Blocks.lines] using h⟩
  | .nil, .cons (.mk b t ks) rest, n, r, r', hn, hr, _, h => by
    exfalso
    simp only [Blocks.lines, Block.lines, List.nil_append, List.cons_append] at h
    subst h
    have := hr _ rfl
    cases b with
    | false => simp [Line.level] at this
    | true =>
      rcases hn with hn | hn
      · simp [Line.level] at this; omega
      · simp [Blocks.plain] at hn
  | .cons (.mk b t ks) rest, .nil, n, r, r', hn, _, hr', h => by
    exfalso
    simp only [Blocks.lines, Block.lines, List.nil_append, List.cons_append] at h
    subst h
    have := hr' _ rfl
    cases b with
    | false => simp [Line.level] at this
    | true =>
      rcases hn with hn | hn
      · simp [Line.level] at this; omega
      · simp [Blocks.plain] at hn
  | .cons b rest, .cons b' rest', n, r, r', hn, hr, hr', h => by
    simp only [Blocks.lines, List.append_assoc] at h
    have low : ∀ (x : Blocks) (s : List Line), (0 < n ∨ x.plain = true) → Below n s → Below (n + 1) (x.lines n ++ s) := by
      intro x s hx hs l hl
      cases x with
      | nil => exact Nat.lt_succ_of_lt (hs l (by simpa [Blocks.lines] using hl))
      | cons y ys =>
        obtain ⟨b, t, ks⟩ := y
        simp only [Blocks.lines, Block.lines, List.cons_append, List.head?_cons, Option.mem_some_iff] at hl
        subst hl
        cases b with
        | false => simp [Line.level]
        | true =>
          rcases hx with hx | hx
          · simp [Line.level]; omega
          · simp [Blocks.plain] at hx
    have hp : (0 < n ∨ (rest.plain = true ∧ rest'.plain = true)) := by
      rcases hn with hn | ⟨h1, h2⟩
      · exact .inl hn
      · obtain ⟨_, _, _⟩ := b; obtain ⟨_, _, _⟩ := b'
        simp only [Blocks.plain, Bool.and_eq_true] at h1 h2
        exact .inr ⟨h1.2, h2.2⟩
    have hb : (0 < n ∨ (∃ t k t' k', b = .mk false t k ∧ b' = .mk false t' k')) := by
      rcases hn with hn | ⟨h1, h2⟩
      · exact .inl hn
      · obtain ⟨x, t, k⟩ := b; obtain ⟨x', t', k'⟩ := b'
        simp only [Blocks.plain, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
        exact .inr ⟨t, k, t', k', by rw [h1.1], by rw [h2.1]⟩
    obtain ⟨e1, e2⟩ := block_lines_inj b b' n _ _ hb (low rest r (hp.imp id And.left) hr)
      (low rest' r' (hp.imp id And.right) hr') h
    obtain ⟨e3, e4⟩ := blocks_lines_inj rest rest' n r r' hp hr hr' e2
    exact ⟨by rw [e1, e3], e4⟩
end

/-- Lines back to blocks: those at the level `n` with what is below each, and the lines that
are left. -/
def gather : Nat → Nat → List Line → Blocks × List Line
  | 0, _, ls => (.nil, ls)
  | _ + 1, _, [] => (.nil, [])
  | fuel + 1, n, l :: ls =>
    if l.level = n then
      let (ks, r1) := gather fuel (n + 1) ls
      let (rs, r2) := gather fuel n r1
      (.cons (.mk l.bullet l.tree ks) rs, r2)
    else (.nil, l :: ls)

theorem gather_lines : ∀ (fuel n : Nat) (ls : List Line),
    (gather fuel n ls).1.lines n ++ (gather fuel n ls).2 = ls
  | 0, _, _ => by simp [gather, Blocks.lines]
  | _ + 1, _, [] => by simp [gather, Blocks.lines]
  | fuel + 1, n, l :: ls => by
    simp only [gather]
    split
    · next h =>
      have h1 := gather_lines fuel (n + 1) ls
      have h2 := gather_lines fuel n (gather fuel (n + 1) ls).2
      simp only [Blocks.lines, Block.lines, List.cons_append, List.append_assoc]
      rw [h2, h1]
      obtain ⟨lead, b, t⟩ := l
      cases b <;> simp [Line.level] at h ⊢ <;> omega
    · simp [Blocks.lines]

/-! ## From the characters to the reading -/

/-- 意味: **読み下しの文字列だけから、論理の構造を読み戻す。** 構造が 1 つに決まらなければ、何も返さない。
使うのは、文字列と、語彙（文法）だけである。 -/
def read (ix : Index G) (cs : Txt) : Option Blocks :=
  let (a, rest) := cutLines cs
  match parseLines ix [] {} (a :: rest) with
  | ⟨.one ls, _⟩ =>
    match gather (ls.length + 1) 0 ls with
    | (bs, []) => if bs.plain then some bs else none
    | _ => none
  | _ => none

theorem read_spec {ix : Index G} {cs : Txt} {bs : Blocks} (h : read ix cs = some bs) :
    (bs.Ok G ∧ bs.text = cs) ∧ ∀ bs', bs'.Ok G → bs'.text = cs → bs' = bs := by
  simp only [read] at h
  split at h
  · next ls hls heq =>
    split at h
    · next bs0 hg =>
      split at h
      · next hp =>
        injection h with h; subst h
        have hl : bs0.lines 0 = ls := by
          have := gather_lines (ls.length + 1) 0 ls
          rw [hg] at this; simpa using this
        obtain ⟨⟨hok, hmap⟩, huniq⟩ := hls
        have hne : ls ≠ [] := by rintro rfl; cases hmap
        refine ⟨⟨⟨hp, by rw [hl]; exact hne, by rw [hl]; exact hok⟩, ?_⟩, ?_⟩
        · rw [Blocks.text, hl, hmap]; exact join_cut cs
        · rintro bs' ⟨hp', hne', hok'⟩ ht'
          have hlines : (bs'.lines 0).map Line.text = (cutLines cs).1 :: (cutLines cs).2 := by
            cases hm : (bs'.lines 0).map Line.text with
            | nil => exact absurd (List.map_eq_nil_iff.1 hm) hne'
            | cons a rest =>
              have := cut_join a rest (fun l hl' => lines_nobreak G _ _ hok' l (by rw [hm]; exact hl'))
              rw [Blocks.text, hm] at ht'
              rw [ht'] at this
              rw [this]
          have e := huniq _ ⟨hok', hlines⟩
          rw [← hl] at e
          exact (blocks_lines_inj bs' bs0 0 [] [] (.inr ⟨hp', hp⟩) (by simp [Below]) (by simp [Below])
            (by simpa using e)).1
      · cases h
    · cases h
  · cases h

/-- 題名: 読み戻せた構造は、文法に合い、読んだ文字列とちょうど同じ文字列になる

**What is read back has exactly the characters that were read.** -/
theorem read_sound {ix : Index G} {cs : Txt} {bs : Blocks} (h : read ix cs = some bs) :
    bs.Ok G ∧ bs.text = cs := (read_spec h).1

/-- 題名: 読み戻せた文字列について、同じ文字列になる文法に合う構造は、読み戻したもの以外に無い

**A text that can be read back is the text of one structure only.** No other nested
structure that can be written with the words of the grammar has the same characters. -/
theorem read_unique {ix : Index G} {cs : Txt} {bs bs' : Blocks} (h : read ix cs = some bs)
    (hok : bs'.Ok G) (ht : bs'.text = cs) : bs' = bs := (read_spec h).2 bs' hok ht

/-- 意味: 読み下しとして出してよいこと。自分の文字列から、自分自身だけが読み戻されること。 -/
def Accepted (ix : Index G) (bs : Blocks) : Prop := read ix bs.text = some bs

/-- 題名: 示してよいとされた 2 つの読み下しの構造が同じ文字列になるなら、2 つは同じ構造である

**Two structures that were accepted and have the same characters are the same
structure** (the same templates in the same nesting, with the same names and words in their
places). It is a statement about structures of the grammar, not about Lean terms: which term a
structure stands for is decided outside this theorem, by the types and by Lean's inference
when the generator turns it back into a term (one template can stand for operations on several
types, and arguments the words do not show are inferred). -/
theorem same_text {ix : Index G} {bs bs' : Blocks} (h : Accepted ix bs) (h' : Accepted ix bs')
    (ht : bs.text = bs'.text) : bs = bs' := by
  unfold Accepted at h h'
  rw [ht, h'] at h
  exact (Option.some.inj h).symm

/-! ## The pieces handed to the browser -/

/-- 意味: 画面に渡す文字の断片の種類。 -/
inductive Piece where
  /-- 行の始まりの字下げと「・」。 -/
  | lead
  /-- 行の終わりの改行。 -/
  | newline
  /-- 型板の決まった語。 -/
  | words
  /-- それ以上分けない部品。 -/
  | part (kind : Tok)
  deriving DecidableEq, Repr, Inhabited

/-- 意味: 画面に渡す文字の断片。何行目の、どの部品（`path`、穴の番号の並び）の、どの種類の文字かを添える。 -/
structure Segment where
  line : Nat
  /-- Where in the tree of its line the piece stands: numbers of places from the root. -/
  path : List Nat
  kind : Piece
  text : Txt
  deriving Inhabited

def Segment.words (line : Nat) (path : List Nat) (cs : Txt) : List Segment :=
  if cs.isEmpty then [] else [⟨line, path, .words, cs⟩]

mutual
def Tree.segments (line : Nat) : Tree → List Nat → List Segment
  | .tok k cs, p => [⟨line, p, .part k, cs⟩]
  | .node r ks, p => Segment.words line p r.head ++ ks.segments line p 0 r.holes
def Kids.segments (line : Nat) : Kids → List Nat → Nat → List (Cat × Txt) → List Segment
  | .nil, _, _, _ => []
  | .cons _ _, _, _, [] => []
  | .cons t ks, p, i, (_, after) :: hs =>
    t.segments line (p ++ [i]) ++ (Segment.words line p after ++ ks.segments line p (i + 1) hs)
end

/-- The signs before the words of a line. -/
def Line.sign (l : Line) : Txt := indent l.lead (if l.bullet then ['・'] else [])

def Line.segments (l : Line) (line : Nat) : List Segment :=
  (if l.sign.isEmpty then [] else [⟨line, [], .lead, l.sign⟩]) ++ l.tree.segments line []

def lineSegments : Nat → List Line → List Segment
  | _, [] => []
  | n, [l] => l.segments n
  | n, l :: m :: ls => l.segments n ++ (⟨n, [], .newline, ['\n']⟩ :: lineSegments (n + 1) (m :: ls))

/-- 意味: 読み下し全体の断片。字下げ、「・」、改行も含む。 -/
def Blocks.segments (bs : Blocks) : List Segment := lineSegments 0 (bs.lines 0)

def joined (ss : List Segment) : Txt := ss.flatMap Segment.text

theorem joined_append (a b : List Segment) : joined (a ++ b) = joined a ++ joined b := by
  simp [joined]

theorem joined_words (n : Nat) (p : List Nat) (cs : Txt) : joined (Segment.words n p cs) = cs := by
  cases cs <;> simp [Segment.words, joined]

mutual
theorem tree_segments_text (n : Nat) : ∀ (t : Tree) (p : List Nat), joined (t.segments n p) = t.text
  | .tok _ _, _ => by simp [Tree.segments, Tree.text, joined]
  | .node r ks, p => by
    rw [Tree.segments, joined_append, joined_words, Tree.text, kids_segments_text n ks p 0 r.holes]
theorem kids_segments_text (n : Nat) : ∀ (ks : Kids) (p : List Nat) (i : Nat) (hs : List (Cat × Txt)),
    joined (ks.segments n p i hs) = ks.fill hs
  | .nil, _, _, _ => by simp [Kids.segments, Kids.fill, joined]
  | .cons _ _, _, _, [] => by simp [Kids.segments, Kids.fill, joined]
  | .cons t ks, p, i, (_, after) :: hs => by
    rw [Kids.segments, joined_append, joined_append, joined_words, tree_segments_text n t,
      kids_segments_text n ks p (i + 1) hs, Kids.fill]
end

theorem indent_append : ∀ (n : Nat) (a b : Txt), indent n a ++ b = indent n (a ++ b)
  | 0, _, _ => rfl
  | n + 1, a, b => by simp [indent, indent_append n a b]

theorem line_segments_text (l : Line) (n : Nat) : joined (l.segments n) = l.text := by
  have h : joined (if l.sign.isEmpty then [] else [⟨n, [], .lead, l.sign⟩]) = l.sign := by
    cases l.sign <;> simp [joined]
  rw [Line.segments, joined_append, h, tree_segments_text, Line.sign, indent_append, Line.text]
  cases l.bullet <;> simp

theorem lineSegments_text : ∀ (ls : List Line) (n : Nat), joined (lineSegments n ls) = joinLines (ls.map Line.text)
  | [], _ => rfl
  | [l], n => by simp [lineSegments, joinLines, line_segments_text]
  | l :: m :: ls, n => by
    have ih := lineSegments_text (m :: ls) (n + 1)
    simp only [List.map_cons] at ih
    rw [lineSegments, joined_append, line_segments_text, List.map_cons, List.map_cons, joinLines, ← ih]
    simp [joined]

/-- 題名: 画面に渡す断片をつなぐと、読み下しの文字列にちょうど等しい

**The pieces handed to the browser, joined, are exactly the characters of the reading**,
the indentation, the signs of the entries and the line breaks included. With `read_sound`:
exactly the characters the structure was read back from. -/
theorem segments_text (bs : Blocks) : joined bs.segments = bs.text := lineSegments_text _ 0

end Flowtract.Reading
