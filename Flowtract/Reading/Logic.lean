import Flowtract.Reading.Document

/-!
# Flowtract.Reading.Logic — the logic a reading states

`Blocks` is the shape of a reading: lines, entries, nesting. `Logic` is what they say: what
a "for all" covers, which lines are premises and which the conclusion, what has to hold
together and what is a choice, which lines belong to a branch, how far a name reaches.

`Blocks.logic` is the only function that decides this. It is total and uses **every** line or
gives nothing (`logic_lossless`: the blocks can be written down again from the logic). It
refuses a reading whose words and lines do not fit: a conclusion line with nothing below it,
a negation over two entries, a premise without a conclusion, an unmarked conclusion after
premises, a branch outside a case distinction. `Logic.scoped` refuses a name used outside the
part it was introduced for, a name that looks like one that is still in use, and a short name
that is never used.

`understand` is the whole way from the characters to the logic. The generator turns the
result into a Lean term with the dictionary of the catalog, and compares it with the
proposition; it uses nothing else of the proposition.
-/

namespace Flowtract.Reading

/-- 意味: 行の役目。 -/
inductive Role where
  /-- 1 つの文で言い切る。 -/
  | claim
  /-- 以下のすべてに効く対象を置く（∀）。 -/
  | quantifier
  /-- 以下で使う名前を付ける。 -/
  | naming
  /-- 値があることを述べ、その値に名前を付ける（∃ x, t は x を値に持つ ∧ 残り）。残りの行も、あわせて成り立つ。 -/
  | introduction
  /-- 前提。続く行が結論である。 -/
  | premises
  /-- 前提の後の結論 1 つ。 -/
  | conclusion
  /-- すべて成り立つ。 -/
  | allOf
  /-- 少なくとも 1 つ成り立つ。 -/
  | anyOf
  | negation
  | equivalence
  /-- 項目を満たすものが存在する。 -/
  | existence
  /-- 項目を満たすものが存在しない。 -/
  | absence
  | cases
  | branch
  | definition
  deriving DecidableEq, Repr, Inhabited

/-- 意味: 行の下に並ぶ項目の数。 -/
inductive Count where
  | zero | one | two | several | any
  deriving DecidableEq, Repr, Inhabited

def Count.ok : Count → Nat → Bool
  | .zero, n => n == 0
  | .one, n => n == 1
  | .two, n => n == 2
  | .several, n => 2 ≤ n
  | .any, n => 1 ≤ n

/-- 意味: 行の規則の識別子ごとの、役目と項目の数。ここに無い識別子の行は、読み下しに使えない。 -/
def lineRoles : List (String × Role × Count) := [
  ("all", .quantifier, .zero), ("allIn", .quantifier, .zero),
  ("alias", .naming, .zero), ("let", .quantifier, .zero), ("columnNames", .naming, .zero),
  ("introValue", .introduction, .zero), ("introContent", .introduction, .zero),
  ("given", .premises, .one), ("givenAll", .premises, .several), ("givenNamed", .premises, .one),
  ("claim", .claim, .zero), ("thus", .conclusion, .one),
  ("every", .allOf, .several), ("some", .anyOf, .several),
  ("not", .negation, .one), ("notAll", .negation, .one), ("notGiven", .negation, .one),
  ("notEvery", .negation, .several),
  ("iff", .equivalence, .two),
  ("exists", .existence, .one), ("existsAll", .existence, .several),
  ("existsMany", .existence, .one), ("existsManyAll", .existence, .several),
  ("existsNone", .absence, .one), ("existsNoneAll", .absence, .several),
  ("cases", .cases, .any), ("casesFirst", .cases, .any),
  ("case", .branch, .one), ("caseWith", .branch, .one), ("caseOther", .branch, .one),
  ("define", .definition, .one), ("defineAll", .definition, .several), ("defineValue", .claim, .zero)]

/-- The role of a line and the number of its entries. -/
def Tree.role : Tree → Option (Role × Count)
  | .tok _ _ => none
  | .node r _ => (lineRoles.find? (·.1 == r.id)).map (·.2)

mutual
/-- 意味: **読み下しが述べる論理。** どの行がどこまで効くかが、形に現れる。`line` は、その行の語と部品で
ある。 -/
inductive Logic where
  /-- 言い切り。 -/
  | claim (line : Tree)
  /-- 対象や名前を置く行と、それが効く残り。 -/
  | within (line : Tree) (rest : Logic)
  /-- 前提と、その結論。 -/
  | implies (line : Tree) (premises : Logics) (conclusion : Logic)
  /-- 項目をまとめる行（すべて、いずれか、否定、同値、存在、場合分け、枝、定義）。 -/
  | gather (line : Tree) (parts : Logics)
inductive Logics where
  | nil
  | cons (l : Logic) (rest : Logics)
end

instance : Inhabited Logic := ⟨.claim default⟩
instance : Inhabited Logics := ⟨.nil⟩

def Logics.length : Logics → Nat
  | .nil => 0
  | .cons _ r => r.length + 1

def Logic.line : Logic → Tree
  | .claim l | .within l _ | .implies l _ _ | .gather l _ => l

def Logic.role (l : Logic) : Role := (l.line.role.map (·.1)).getD .claim

/-- Whether a statement ends in a claim that no word marks as a conclusion. A line that states
that there is a value and names it is a claim itself. -/
def Logic.bare : Logic → Bool
  | .claim _ => true
  | .within l r => (l.role.map (·.1)) == some .introduction || r.bare
  | .implies _ _ _ => false
  | .gather _ _ => false

def Logics.branches : Logics → Bool
  | .nil => true
  | .cons l r => l.role == .branch && r.branches

def Logics.noBranch : Logics → Bool
  | .nil => true
  | .cons l r => l.role != .branch && r.noBranch

/-- What the lines from a place on say: the statement that begins there, if it does not begin
with the sign of an entry, and the entries after it. -/
structure Level where
  open_ : Option Logic
  entries : Logics

mutual
/-- The statement that begins with a block, given the statement that continues it. -/
def Block.logic : Block → Option Logic → Option Logic
  | .mk _ line below, next => do
    let (role, count) ← line.role
    let inner ← below.level
    if inner.open_.isSome then none
    if !count.ok inner.entries.length then none
    match role, next with
    | .claim, none => some (.claim line)
    | .quantifier, some r => if r.role == .branch then none else some (.within line r)
    | .naming, some r => if r.role == .branch then none else some (.within line r)
    | .introduction, some r => if r.role == .branch then none else some (.within line r)
    | .premises, some r =>
      if r.bare || r.role == .branch || !inner.entries.noBranch then none
      else some (.implies line inner.entries r)
    | .cases, none => if inner.entries.branches then some (.gather line inner.entries) else none
    | .conclusion, none | .allOf, none | .anyOf, none | .negation, none | .equivalence, none
    | .existence, none | .absence, none | .branch, none | .definition, none =>
      if inner.entries.noBranch then some (.gather line inner.entries) else none
    | _, _ => none
def Blocks.level : Blocks → Option Level
  | .nil => some ⟨none, .nil⟩
  | .cons (.mk bullet line below) rest => do
    let r ← rest.level
    let l ← (Block.mk bullet line below).logic r.open_
    if bullet then some ⟨none, .cons l r.entries⟩ else some ⟨some l, r.entries⟩
end

/-- 意味: まとまりの列が述べる論理。1 行でも使われずに残れば、何も返さない。 -/
def Blocks.logic (bs : Blocks) : Option Logic := do
  let l ← bs.level
  match l.entries with
  | .nil => l.open_
  | .cons _ _ => none

mutual
/-- The blocks of a logic, followed by `rest`; `bullet` is the sign at the first line. -/
def Logic.put : Logic → Bool → Blocks → Blocks
  | .claim line, b, rest => .cons (.mk b line .nil) rest
  | .within line r, b, rest => .cons (.mk b line .nil) (r.put false rest)
  | .implies line ps c, b, rest => .cons (.mk b line (ps.put .nil)) (c.put false rest)
  | .gather line ps, b, rest => .cons (.mk b line (ps.put .nil)) rest
def Logics.put : Logics → Blocks → Blocks
  | .nil, rest => rest
  | .cons l r, rest => l.put true (r.put rest)
end

/-- 意味: 論理を書き表すまとまりの列。 -/
def Logic.blocks (l : Logic) : Blocks := l.put false .nil

def Level.put (l : Level) : Blocks :=
  match l.open_ with
  | none => l.entries.put .nil
  | some s => s.put false (l.entries.put .nil)

theorem count_zero {l : Logics} (h : Count.ok .zero l.length = true) : l = .nil := by
  cases l with
  | nil => rfl
  | cons _ _ => simp [Count.ok, Logics.length] at h

/-- The lines that hold a place open have no entries below them. -/
theorem role_zero {t : Tree} {r : Role} {c : Count} (h : t.role = some (r, c))
    (hr : r = .claim ∨ r = .quantifier ∨ r = .naming ∨ r = .introduction) : c = .zero := by
  cases t with
  | tok => cases h
  | node n _ =>
    simp only [Tree.role, Option.map_eq_some_iff] at h
    obtain ⟨⟨i, r', c'⟩, hf, he⟩ := h
    cases he
    have hm := List.mem_of_find?_eq_some hf
    have key : ∀ x ∈ lineRoles, (x.2.1 = .claim ∨ x.2.1 = .quantifier ∨ x.2.1 = .naming ∨
        x.2.1 = .introduction) → x.2.2 = .zero := by
      decide
    exact key _ hm hr

mutual
theorem block_lossless : ∀ (b : Block) (next : Option Logic) (l : Logic) (r : Blocks),
    b.logic next = some l →
    l.put (match b with | .mk b _ _ => b) r = .cons b (match next with | none => r | some n => n.put false r)
  | .mk b line below, next, l, r, h => by
    simp only [Block.logic, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨role, count⟩, hrole, inner, hin, h⟩ := h
    have ih := blocks_lossless below inner hin
    split at h
    · cases h
    next hopen =>
    split at h
    · cases h
    next hcount =>
    have hopen : inner.open_ = none := by simpa using hopen
    simp only [Level.put, hopen] at ih
    have hcount : count.ok inner.entries.length = true := by simpa using hcount
    have empty (hz : role = .claim ∨ role = .quantifier ∨ role = .naming ∨ role = .introduction) : below = .nil := by
      rw [role_zero hrole hz] at hcount
      rw [← ih, count_zero hcount]; rfl
    split at h
    · next e => cases h; simp [Logic.put, empty (.inl e)]
    · next e =>
      split at h
      · cases h
      · cases h; simp [Logic.put, empty (.inr (.inl e))]
    · next e =>
      split at h
      · cases h
      · cases h; simp [Logic.put, empty (.inr (.inr (.inl e)))]
    · next e =>
      split at h
      · cases h
      · cases h; simp [Logic.put, empty (.inr (.inr (.inr e)))]
    · split at h
      · cases h
      · cases h; simp [Logic.put, ih]
    all_goals first
      | cases h; done
      | (split at h
         · cases h; simp [Logic.put, ih]
         · cases h)
theorem blocks_lossless : ∀ (bs : Blocks) (l : Level), bs.level = some l → l.put = bs
  | .nil, l, h => by cases h; rfl
  | .cons (.mk b line below) rest, l, h => by
    simp only [Blocks.level, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, s, hs, h⟩ := h
    have ih := blocks_lossless rest r hr
    have hb := block_lossless (.mk b line below) r.open_ s (r.entries.put .nil) hs
    have e : (match r.open_ with | none => r.entries.put .nil | some n => n.put false (r.entries.put .nil)) = rest := ih
    split at h
    · next hbt =>
      cases h; subst hbt
      simp only [Level.put, Logics.put]
      rw [hb, e]
    · next hbf =>
      cases h
      have hbf : b = false := by simpa using hbf
      subst hbf
      simp only [Level.put]
      rw [hb, e]
end

/-- **Every line is used**: the lines of a reading can be written down again from the logic
that was taken from them. So two readings with the same logic have the same lines. -/
theorem logic_lossless {bs : Blocks} {l : Logic} (h : bs.logic = some l) : l.blocks = bs := by
  simp only [Blocks.logic, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨o, es⟩, hl, h⟩ := h
  have := blocks_lossless bs _ hl
  cases es with
  | cons _ _ => cases h
  | nil =>
    simp only at h
    subst h
    simpa [Logic.blocks, Level.put, Logics.put] using this

/-! ## How far a name reaches -/

/-- A sign for a character that looks much like it, for the comparison of names. -/
def lookalike (c : Char) : Char :=
  match [('一', 'ー'), ('二', 'ニ'), ('口', 'ロ'), ('力', 'カ'), ('夕', 'タ'), ('卜', 'ト'), ('工', 'エ'),
      ('八', 'ハ'), ('へ', 'ヘ'), ('べ', 'ベ'), ('ぺ', 'ペ'), ('り', 'リ'), ('三', 'ミ'), ('千', 'チ'), ('才', 'オ'),
      ('I', 'l'), ('1', 'l'), ('|', 'l'), ('0', 'O'), ('′', '\'')].find? (·.1 == c) with
  | some p => p.2
  | none => c

/-- What is compared to tell whether two names look alike. -/
def skeleton (cs : Txt) : Txt := cs.map lookalike

/-- Whether a name may be introduced where `scope` is in use. -/
def newName (scope : List Txt) (n : Txt) : Bool := !(scope.map skeleton).contains (skeleton n)

mutual
/-- The names introduced by a part for what follows it, if every name inside it is used in
the part it was introduced for. A name introduced in a phrase, a clause or a branch ends with
it. -/
def Tree.reach : Tree → List Txt → Option (List Txt)
  | .tok .var cs, scope => if scope.contains cs then some [] else none
  | .tok .name cs, scope => if newName scope cs then some [cs] else none
  | .tok _ _, _ => some []
  | .node r ks, scope => do
    let ns ← ks.reach scope
    some (if r.cat == .line || r.cat == .binders || r.cat == .binder then ns else [])
def Kids.reach : Kids → List Txt → Option (List Txt)
  | .nil, _ => some []
  | .cons t ks, scope => do
    let a ← t.reach scope
    let b ← ks.reach (a ++ scope)
    some (b ++ a)
end

mutual
def Tree.uses (n : Txt) : Tree → Bool
  | .tok k cs => k == .var && cs == n
  | .node _ ks => ks.uses n
def Kids.uses (n : Txt) : Kids → Bool
  | .nil => false
  | .cons t ks => t.uses n || ks.uses n
end

mutual
def Logic.uses (n : Txt) : Logic → Bool
  | .claim l => l.uses n
  | .within l r => l.uses n || r.uses n
  | .implies l ps c => l.uses n || ps.uses n || c.uses n
  | .gather l ps => l.uses n || ps.uses n
def Logics.uses (n : Txt) : Logics → Bool
  | .nil => false
  | .cons l r => l.uses n || r.uses n
end

mutual
/-- 意味: どの名前も、それを置いた部分の中だけで使われ、使われている間は似た名前が付けられず、短い名前
（別名）は必ず使われていること。 -/
def Logic.scoped : Logic → List Txt → Bool
  | .claim l, scope => (l.reach scope).isSome
  | .within l r, scope =>
    match l.reach scope with
    | none => false
    | some ns => r.scoped (ns ++ scope) &&
        ((l.role.map (·.1)) != some .naming || ns.all fun n => r.uses n)
  | .implies l ps c, scope =>
    match l.reach scope with
    | none => false
    -- the name of a premise is for the conclusion
    | some ns => ps.scoped scope && c.scoped (ns ++ scope)
  | .gather l ps, scope =>
    match l.reach scope with
    | none => false
    | some ns => ps.scoped (ns ++ scope)
def Logics.scoped : Logics → List Txt → Bool
  | .nil, _ => true
  | .cons l r, scope => l.scoped scope && r.scoped scope
end

/-! ## From the characters to the logic -/

variable {G : Grammar}

/-- 意味: **読み下しの文字列だけから、それが述べる論理を読み取る。** 構造が 1 つに決まらない、使われない行
がある、名前の使い方が範囲に合わない、のどれかなら、何も返さない。 -/
def understand (ix : Index G) (cs : Txt) : Option Logic := do
  let bs ← read ix cs
  let l ← bs.logic
  if l.scoped [] then some l else none

theorem understand_spec {ix : Index G} {cs : Txt} {l : Logic} (h : understand ix cs = some l) :
    read ix cs = some l.blocks ∧ l.blocks.logic = some l ∧ l.scoped [] = true := by
  simp only [understand, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨bs, hr, l', hl, h⟩ := h
  split at h
  · next hs =>
    cases h
    have e := logic_lossless hl
    exact ⟨by rw [e]; exact hr, by rw [e]; exact hl, hs⟩
  · cases h

/-- **The logic that is understood is written with exactly the characters that were read**,
all of them, in words of the grammar. -/
theorem understand_sound {ix : Index G} {cs : Txt} {l : Logic} (h : understand ix cs = some l) :
    l.blocks.Ok G ∧ l.blocks.text = cs := read_sound (understand_spec h).1

/-- **A text that is understood states one logic only**: whatever structure of the grammar
has the same characters, the logic taken from it is this one. -/
theorem understand_unique {ix : Index G} {cs : Txt} {l l' : Logic} {bs : Blocks}
    (h : understand ix cs = some l) (hok : bs.Ok G) (ht : bs.text = cs) (hl : bs.logic = some l') :
    l' = l := by
  have s := understand_spec h
  have := read_unique s.1 hok ht
  subst this
  rw [s.2.1] at hl
  exact (Option.some.inj hl).symm

/-- 意味: 読み下しとして出してよいこと。自分の文字列から、自分自身だけが読み取られること。 -/
def Shown (ix : Index G) (l : Logic) : Prop := understand ix l.blocks.text = some l

/-- **Different logics are never shown with the same characters.** -/
theorem same_text_logic {ix : Index G} {l l' : Logic} (h : Shown ix l) (h' : Shown ix l')
    (ht : l.blocks.text = l'.blocks.text) : l = l' := by
  unfold Shown at h h'
  rw [ht, h'] at h
  exact (Option.some.inj h).symm

end Flowtract.Reading
