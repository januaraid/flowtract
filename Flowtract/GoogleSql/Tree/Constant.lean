import Flowtract.GoogleSql.Tree.Rule

/-!
# Flowtract.GoogleSql.Tree.Constant — which written constants are accepted

The analyzer computes constant expressions while it reads a statement: a cast of a constant, and
an array of such casts, arrive as one constant. A cast that goes through a time of day depends on
the time zone data of the module, which differ from those of BigQuery, and nothing in the answer
tells such a constant from any other.

So a constant is accepted by **how it is written**. The request asks for the place of every node in
the statement. The text at the place of a constant must have one of the forms of `ConstantText`; every
other text is refused, whatever it says. The forms name every type they go through, without quotes,
escapes or comments, so no form goes through a time of day. That a text is a constant at all is
the analyzer's judgement; the forms are wider than the syntax in places.

* `constants_ok`: if there is no reason to refuse, every constant of the answer, at any depth, is
  written in one of the forms (or has no text and a type that no date or time enters).

Trusted: that the place the analyzer states is the place of the constant.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-! ## The forms -/

def isBlank (c : Char) : Bool := c = ' ' || c = '\n' || c = '\t' || c = '\r'

/-- The type names a cast of a constant may name, in capitals. -/
def castTypes : List String :=
  ["BOOL", "BOOLEAN", "INT64", "INT", "INTEGER", "BIGINT", "SMALLINT", "TINYINT", "BYTEINT", "FLOAT64", "STRING", "DATE"]

/-- 意味: 引用符 `q` で閉じる前の、文字列の中身。引用符も改行も、`\` の後にだけ現れる。 -/
inductive Body (q : Char) : List Char → Prop
  | nil : Body q []
  | char {c cs} : c ≠ q → c ≠ '\\' → c ≠ '\n' → Body q cs → Body q (c :: cs)
  | escape {c cs} : Body q cs → Body q ('\\' :: c :: cs)

/-- ConstantText `w`, in any letter case. -/
def Word (w : String) (cs : List Char) : Prop := cs.map Char.toUpper = w.toList

/-- 意味: 文字列の定数。`dates` なら、中身は数字とハイフンだけ。 -/
inductive Quoted (dates : Bool) : List Char → Prop
  | mk {r q body} : (r = [] ∨ r = ['r'] ∨ r = ['R']) → (q = '\'' ∨ q = '"') → Body q body →
      (dates = true → ∀ c ∈ body, c.isDigit ∨ c = '-') → Quoted dates (r ++ q :: (body ++ [q]))

/-- 意味: 計算を含まない定数: NULL、TRUE、FALSE、数、文字列。 -/
inductive Bare (dates : Bool) : List Char → Prop
  | word {w cs} : w ∈ ["NULL", "TRUE", "FALSE"] → Word w cs → Bare dates cs
  | number {c cs} : (c.isDigit ∨ c ∈ ['-', '+', '.']) → (∀ x ∈ cs, x.isDigit ∨ x ∈ ['-', '+', '.', 'e', 'E', ' ']) → Bare dates (c :: cs)
  | quoted {cs} : Quoted dates cs → Bare dates cs

/-- 意味: 1 つの値の定数の書き方。計算を含まない定数、`DATE '2024-01-31'`、計算を含まない定数 1 つの、`castTypes` の型への
キャスト。NULL は TIMESTAMP へのキャストでもよい（値は NULL のまま）。DATE へのキャストの文字列は、日付だけを書いたもの。 -/
inductive Single (dates : Bool) : List Char → Prop
  | bare {cs} : Bare dates cs → Single dates cs
  | date {k b cs} : Word "DATE" k → b.all isBlank → Quoted true cs → Single dates (k ++ b ++ cs)
  | cast {k b1 b2 a b3 as b4 t b5 u} : (Word "CAST" k ∨ Word "SAFE_CAST" k) → b1.all isBlank → b2.all isBlank →
      Bare (dates || u = "DATE") a → b3 ≠ [] → b3.all isBlank → Word "AS" as → b4 ≠ [] → b4.all isBlank →
      Word u t → (u ∈ castTypes ∨ u = "TIMESTAMP" ∧ Word "NULL" a) → b5.all isBlank →
      Single dates (k ++ b1 ++ ['('] ++ b2 ++ a ++ b3 ++ as ++ b4 ++ t ++ b5 ++ [')'])

/-- 意味: `[` と `]`（または丸括弧）の間に、1 つの値の定数をコンマで区切って並べたもの。 -/
inductive Items (dates : Bool) : List Char → Prop
  | last {b cs b'} : b.all isBlank → Single dates cs → b'.all isBlank → Items dates (b ++ cs ++ b')
  | more {b cs b' rest} : b.all isBlank → Single dates cs → b'.all isBlank → Items dates rest → Items dates (b ++ cs ++ b' ++ [','] ++ rest)

/-- 意味: 1 つの値か、その配列。 -/
inductive Part (dates : Bool) : List Char → Prop
  | single {cs} : Single dates cs → Part dates cs
  | empty {b} : b.all isBlank → Part dates (['['] ++ b ++ [']'])
  | array {cs} : Items dates cs → Part dates (['['] ++ cs ++ [']'])

def isIdChar (c : Char) : Bool := c.isAlphanum || c = '_'

/-- 意味: `STRUCT(` と `)` の間に、値をコンマで区切って並べたもの。値には `AS 名前` を付けてもよい。 -/
inductive StructFields (dates : Bool) : List Char → Prop
  | nil : StructFields dates []
  | plain {b cs b' rest} : b.all isBlank → Part dates cs → b'.all isBlank → StructFields dates rest → StructFields dates (b ++ cs ++ b' ++ rest)
  | named {b cs b1 as b2 n b' rest} : b.all isBlank → Part dates cs → b1.all isBlank → Word "AS" as → b2.all isBlank → n.all isIdChar →
      b'.all isBlank → StructFields dates rest → StructFields dates (b ++ cs ++ b1 ++ as ++ b2 ++ n ++ b' ++ rest)
  | comma {rest} : StructFields dates rest → StructFields dates (',' :: rest)

/-- **The forms of a constant that is accepted.** `dates`: every string in it holds digits and
hyphens only.

意味: 受け入れる定数の書き方。1 つの値、その配列、それらを並べた STRUCT（表関数の選択肢に使う）。`dates` なら、書かれたどの文字列も、
数字とハイフンだけでできている。構文として正しいことは、解析器が確かめている。 -/
inductive ConstantText (dates : Bool) : List Char → Prop
  | part {cs} : Part dates cs → ConstantText dates cs
  | struct {k b cs} : Word "STRUCT" k → b.all isBlank → StructFields dates cs → ConstantText dates (k ++ b ++ ['('] ++ cs ++ [')'])

/-! ## Recognising them

Each recogniser takes a form from the front of the text and returns what follows. -/

/-- 意味: 前から形 `G` を 1 つ読み取る関数と、読み取ったものがその形であることの証明。 -/
structure Front (G : List Char → Prop) where
  run : List Char → Option (List Char)
  sound : ∀ {s r}, run s = some r → ∃ p, s = p ++ r ∧ G p

/-- One form after the other. -/
def Front.then {G H : List Char → Prop} (f : Front G) (g : Front H) : Front fun cs => ∃ a b, cs = a ++ b ∧ G a ∧ H b where
  run s := (f.run s).bind g.run
  sound h := by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, rfl, hp⟩ := f.sound h1
    obtain ⟨q, rfl, hq⟩ := g.sound h2
    exact ⟨p ++ q, by simp, p, q, rfl, hp, hq⟩

/-- The first of two that fits. -/
def Front.or {G H : List Char → Prop} (f : Front G) (g : Front H) : Front fun cs => G cs ∨ H cs where
  run s := (f.run s).or (g.run s)
  sound {s r} h := by
    rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
    · obtain ⟨p, h1, h2⟩ := f.sound h; exact ⟨p, h1, .inl h2⟩
    · obtain ⟨p, h1, h2⟩ := g.sound h; exact ⟨p, h1, .inr h2⟩

def Front.weaken {G H : List Char → Prop} (f : Front G) (h : ∀ {cs}, G cs → H cs) : Front H where
  run := f.run
  sound e := let ⟨p, h1, h2⟩ := f.sound e; ⟨p, h1, h h2⟩

/-- The longest front of characters that satisfy `ok`. -/
def Front.while (ok : Char → Bool) : Front fun cs => cs.all ok where
  run s := some (s.dropWhile ok)
  sound {s r} h := by
    cases h
    exact ⟨s.takeWhile ok, List.takeWhile_append_dropWhile.symm, List.all_takeWhile⟩

def Front.char (c : Char) : Front (· = [c]) where
  run
    | [] => none
    | x :: r => if x = c then some r else none
  sound {s r} h := by
    cases s with
    | nil => cases h
    | cons x s =>
      dsimp only at h
      split at h
      · cases h; exact ⟨[c], by simp_all, rfl⟩
      · cases h

/-- At least one blank. -/
def Front.blanks : Front fun cs => cs ≠ [] ∧ cs.all isBlank where
  run
    | [] => none
    | x :: r => if isBlank x then some (r.dropWhile isBlank) else none
  sound {s r} h := by
    cases s with
    | nil => cases h
    | cons x s =>
      dsimp only at h
      split at h
      · cases h
        refine ⟨x :: s.takeWhile isBlank, by simp [List.takeWhile_append_dropWhile], by simp, ?_⟩
        rw [List.all_cons, List.all_takeWhile, Bool.and_true]; assumption
      · cases h

/-- 意味: 識別子に使う文字の、いちばん長い並びが、`ws` のどれか（大文字と小文字は区別しない）。 -/
def Front.word (ws : List String) : Front fun cs => ∃ w ∈ ws, Word w cs where
  run s :=
    let isId := fun c : Char => c.isAlphanum || c = '_'
    if ws.any fun w => (s.takeWhile isId).map Char.toUpper = w.toList then some (s.dropWhile isId) else none
  sound {s r} h := by
    dsimp only at h
    split at h
    · rename_i hw
      cases h
      obtain ⟨w, h1, h2⟩ := List.any_eq_true.1 hw
      exact ⟨_, List.takeWhile_append_dropWhile.symm, w, h1, by simpa [Word] using h2⟩
    · cases h

/-- 意味: 文字列の中身と、それを閉じる引用符 `q` の後。 -/
def afterBody (q : Char) : List Char → Option (List Char)
  | [] => none
  | [c] => if c = q then some [] else none
  | c :: d :: r =>
    if c = q then some (d :: r)
    else if c = '\\' then afterBody q r
    else if c = '\n' then none
    else afterBody q (d :: r)

theorem afterBody_sound {q : Char} : ∀ s {r}, afterBody q s = some r → ∃ p, s = p ++ r ∧ ∃ b, p = b ++ [q] ∧ Body q b
  | [], _, h => by simp [afterBody] at h
  | [c], r, h => by
    simp only [afterBody] at h
    split at h
    · cases h; exact ⟨[c], by simp, [], by simp_all, .nil⟩
    · cases h
  | c :: d :: s, r, h => by
    unfold afterBody at h
    split at h
    · cases h; exact ⟨[c], by simp, [], by simp_all, .nil⟩
    · split at h
      · rename_i e; subst e
        obtain ⟨p, h1, b, h2, h3⟩ := afterBody_sound s h
        exact ⟨'\\' :: d :: p, by simp [h1], '\\' :: d :: b, by simp [h2], .escape h3⟩
      · split at h
        · cases h
        · obtain ⟨p, h1, b, h2, h3⟩ := afterBody_sound (d :: s) h
          exact ⟨c :: p, by simp [h1], c :: b, by simp [h2], .char ‹_› ‹_› ‹_› h3⟩

def Front.body (q : Char) : Front fun cs => ∃ b, cs = b ++ [q] ∧ Body q b := ⟨afterBody q, afterBody_sound _⟩

/-- A form with a condition on the text taken. -/
def Front.check {G : List Char → Prop} (f : Front G) (p : List Char → Bool) : Front fun cs => G cs ∧ p cs where
  run s := (f.run s).bind fun r => if p (s.take (s.length - r.length)) then some r else none
  sound {s r} h := by
    obtain ⟨r', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split at h2
    · cases h2
      obtain ⟨q, rfl, hq⟩ := f.sound h1
      rename_i hp
      refine ⟨q, rfl, hq, ?_⟩
      simpa using hp
    · cases h2

def Front.nothing : Front (· = []) := ⟨some, fun h => ⟨[], by cases h; rfl, rfl⟩⟩

def dateChar (c : Char) : Bool := c.isDigit || c = '-'

def Front.quoted (dates : Bool) : Front (Quoted dates) :=
  let quote (q : Char) := (Front.char q).then ((Front.body q).check fun cs => !dates || cs.dropLast.all dateChar)
  let raw := (Front.char 'r').or ((Front.char 'R').or .nothing)
  (raw.then ((quote '\'').or (quote '"'))).weaken fun {cs} h => by
    obtain ⟨r, b, rfl, hr, h⟩ := h
    have hr : r = [] ∨ r = ['r'] ∨ r = ['R'] := by rcases hr with h | h | h <;> simp [h]
    have key : ∀ {q : Char}, (q = '\'' ∨ q = '"') → (∃ a c, b = a ++ c ∧ a = [q] ∧ (∃ x, c = x ++ [q] ∧ Body q x) ∧
        (!dates || c.dropLast.all dateChar) = true) → Quoted dates (r ++ b) := by
      rintro q hq ⟨_, _, rfl, rfl, ⟨x, rfl, hx⟩, hd⟩
      refine .mk hr hq hx fun e c hc => ?_
      subst e
      simp only [Bool.not_true, Bool.false_or, List.dropLast_concat, List.all_eq_true] at hd
      simpa [dateChar] using hd c hc
    exact h.elim (key (.inl rfl)) (key (.inr rfl))

def Front.number : Front fun cs => ∃ c d, cs = c :: d ∧ (c.isDigit ∨ c ∈ ['-', '+', '.']) ∧
    ∀ x ∈ d, x.isDigit ∨ x ∈ ['-', '+', '.', 'e', 'E', ' '] where
  run
    | [] => none
    | c :: s =>
      -- a blank only between a sign and its number
      let s' := if c = '-' || c = '+' then s.dropWhile (· = ' ') else s
      if c.isDigit || c ∈ ['-', '+', '.'] then some (s'.dropWhile fun x => x.isDigit || x ∈ ['-', '+', '.', 'e', 'E']) else none
  sound {s r} h := by
    cases s with
    | nil => cases h
    | cons c s =>
      dsimp only at h
      split at h
      · rename_i hc
        cases h
        have key : ∀ s : List Char, ∃ p, s = p ++ s.dropWhile (fun x => x.isDigit || x ∈ ['-', '+', '.', 'e', 'E']) ∧
            ∀ x ∈ p, x.isDigit ∨ x ∈ ['-', '+', '.', 'e', 'E', ' '] := fun s =>
          ⟨_, List.takeWhile_append_dropWhile.symm, fun x hx => by
            have := List.all_eq_true.1 (List.all_takeWhile (p := fun x : Char => x.isDigit || x ∈ ['-', '+', '.', 'e', 'E']) (l := s)) x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, decide_eq_true_eq] at this ⊢
            rcases this with h | h | h | h | h | h <;> simp [h]⟩
        split
        · obtain ⟨p, h1, h2⟩ := key (s.dropWhile (· = ' '))
          refine ⟨c :: (s.takeWhile (· = ' ') ++ p), ?_, c, _, rfl, by simpa using hc, fun x hx => ?_⟩
          · rw [List.cons_append, List.append_assoc, ← h1, List.takeWhile_append_dropWhile]
          · rcases List.mem_append.1 hx with hx | hx
            · have := List.all_eq_true.1 (List.all_takeWhile (p := fun x : Char => decide (x = ' ')) (l := s)) x hx
              simp at this; simp [this]
            · exact h2 x hx
        · obtain ⟨p, h1, h2⟩ := key s
          exact ⟨c :: p, by rw [List.cons_append, ← h1], c, p, rfl, by simpa using hc, h2⟩
      · cases h

def Front.bare (dates : Bool) : Front (Bare dates) :=
  ((Front.word ["NULL", "TRUE", "FALSE"]).or (Front.number.or (.quoted dates))).weaken fun h => by
    rcases h with ⟨w, h1, h2⟩ | ⟨c, d, rfl, h1, h2⟩ | h
    · exact .word h1 h2
    · exact .number h1 h2
    · exact .quoted h

/-- A cast of what `f` takes to one of the types. -/
def Front.cast {G : List Char → Prop} (f : Front G) (types : List String) : Front fun cs => ∃ k b1 b2 a b3 as b4 t b5 u,
    cs = k ++ b1 ++ ['('] ++ b2 ++ a ++ b3 ++ as ++ b4 ++ t ++ b5 ++ [')'] ∧ (Word "CAST" k ∨ Word "SAFE_CAST" k) ∧ b1.all isBlank ∧
      b2.all isBlank ∧ G a ∧ b3 ≠ [] ∧ b3.all isBlank ∧ Word "AS" as ∧ b4 ≠ [] ∧ b4.all isBlank ∧ u ∈ types ∧ Word u t ∧ b5.all isBlank :=
  ((Front.word ["CAST", "SAFE_CAST"]).then <| (Front.while isBlank).then <| (Front.char '(').then <| (Front.while isBlank).then <|
    f.then <| Front.blanks.then <| (Front.word ["AS"]).then <| Front.blanks.then <| (Front.word types).then <|
    (Front.while isBlank).then <| Front.char ')').weaken fun h => by
  obtain ⟨k, _, rfl, ⟨w, hw, hk⟩, b1, _, rfl, h1, _, _, rfl, rfl, b2, _, rfl, h2, a, _, rfl, ha, b3, _, rfl, ⟨h3, h3'⟩, as, _, rfl, ⟨w', hw', has⟩,
    b4, _, rfl, ⟨h4, h4'⟩, t, _, rfl, ⟨u, hu, ht⟩, b5, _, rfl, h5, rfl⟩ := h
  refine ⟨k, b1, b2, a, b3, as, b4, t, b5, u, by simp, ?_, h1, h2, ha, h3, h3', ?_, h4, h4', hu, ht, h5⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .inl hk
    · exact .inr hk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    exact hw' ▸ has

def Front.single (dates : Bool) : Front (Single dates) :=
  let date := (Front.word ["DATE"]).then <| (Front.while isBlank).then <| Front.quoted true
  ((date.or <| ((Front.bare true).cast ["DATE"]).or <| ((Front.bare dates).cast (castTypes.erase "DATE")).or <|
    ((Front.word ["NULL"]).cast ["TIMESTAMP"])).or (.bare dates)).weaken fun {cs} h => by
  rcases h with (h | h | h | h) | h
  · obtain ⟨k, _, rfl, ⟨w, hw, hk⟩, b, q, rfl, hb, hq⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
    rw [← List.append_assoc]; exact .date hk hb hq
  · obtain ⟨k, b1, b2, a, b3, as, b4, t, b5, u, rfl, hk, h1, h2, ha, h3, h3', has, h4, h4', hu, ht, h5⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu
    exact .cast hk h1 h2 (by simpa using ha) h3 h3' has h4 h4' ht (.inl (by decide)) h5
  · obtain ⟨k, b1, b2, a, b3, as, b4, t, b5, u, rfl, hk, h1, h2, ha, h3, h3', has, h4, h4', hu, ht, h5⟩ := h
    have hn : u ≠ "DATE" := fun e => absurd (e ▸ hu) (by decide)
    exact .cast hk h1 h2 (by simpa [hn] using ha) h3 h3' has h4 h4' ht (.inl (List.mem_of_mem_erase hu)) h5
  · obtain ⟨k, b1, b2, a, b3, as, b4, t, b5, u, rfl, hk, h1, h2, ⟨w, hw, ha⟩, h3, h3', has, h4, h4', hu, ht, h5⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hw; subst hu; subst hw
    exact .cast hk h1 h2 (.word (by decide) ha) h3 h3' has h4 h4' ht (.inr ⟨rfl, ha⟩) h5
  · exact .bare h

/-- `n`: how many constants the list may have at most. -/
def Front.items (dates : Bool) : Nat → Front (Items dates)
  | 0 => ⟨fun _ => none, nofun⟩
  | n + 1 =>
    let one := (Front.while isBlank).then <| (Front.single dates).then <| Front.while isBlank
    ((one.then <| (Front.char ',').then (Front.items dates n)).or one).weaken fun {cs} h => by
    rcases h with ⟨_, _, rfl, ⟨b, _, rfl, hb, c, b', rfl, hc, hb'⟩, _, r, rfl, rfl, hr⟩ | ⟨b, _, rfl, hb, c, b', rfl, hc, hb'⟩
    · have := Items.more hb hc hb' hr; simpa using this
    · have := Items.last hb hc hb'; simpa using this

def Front.part (dates : Bool) (n : Nat) : Front (Part dates) :=
  ((Front.single dates).or <| ((Front.char '[').then <| (Front.while isBlank).then <| Front.char ']').or <|
    ((Front.char '[').then <| (Front.items dates n).then <| Front.char ']')).weaken fun h => by
  rcases h with h | ⟨_, _, rfl, rfl, b, _, rfl, hb, rfl⟩ | ⟨_, _, rfl, rfl, b, _, rfl, hb, rfl⟩
  · exact .single h
  · have := Part.empty (dates := dates) hb; simpa using this
  · have := Part.array hb; simpa using this

/-- `n`: how many fields and commas there may be at most. -/
def Front.fields (dates : Bool) : Nat → Front (StructFields dates)
  | 0 => Front.nothing.weaken fun h => h ▸ .nil
  | n + 1 =>
    let rest := Front.fields dates n
    let sp := Front.while isBlank
    let named := sp.then <| (Front.part dates n).then <| sp.then <| (Front.word ["AS"]).then <| sp.then <|
      (Front.while isIdChar).then <| sp.then rest
    let plain := sp.then <| (Front.part dates n).then <| sp.then rest
    (((Front.char ',').then rest).or <| named.or <| plain.or .nothing).weaken fun {cs} h => by
    rcases h with ⟨_, r, rfl, rfl, hr⟩ | ⟨b, _, rfl, hb, c, _, rfl, hc, b1, _, rfl, h1, as, _, rfl, ⟨w, hw, has⟩, b2, _, rfl, h2, m, _, rfl, hm, b', r,
      rfl, hb', hr⟩ | ⟨b, _, rfl, hb, c, _, rfl, hc, b', r, rfl, hb', hr⟩ | rfl
    · exact .comma hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      have := StructFields.named hb hc h1 has h2 hm hb' hr; simpa using this
    · have := StructFields.plain hb hc hb' hr; simpa using this
    · exact .nil

def Front.written (dates : Bool) (n : Nat) : Front (ConstantText dates) :=
  (((Front.word ["STRUCT"]).then <| (Front.while isBlank).then <| (Front.char '(').then <| (Front.fields dates n).then <| Front.char ')').or
    (Front.part dates n)).weaken fun h => by
  rcases h with ⟨k, _, rfl, ⟨w, hw, hk⟩, b, _, rfl, hb, _, _, rfl, rfl, c, _, rfl, hc, rfl⟩ | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
    have := ConstantText.struct hk hb hc; simpa using this
  · exact .part h

/-- 意味: 文字列の全体が、受け入れる書き方か。 -/
def isWritten (dates : Bool) (t : String) : Bool := (Front.written dates t.length).run t.toList = some []

/-- 題名: 定数の書き方の検査に通った文字列は、受け入れる書き方の定数である -/
theorem isWritten_sound {dates : Bool} {t : String} (h : isWritten dates t = true) : ConstantText dates t.toList := by
  obtain ⟨p, h1, h2⟩ := (Front.written dates t.length).sound (of_decide_eq_true h)
  rw [h1, List.append_nil]; exact h2

/-! ## The constants of an answer -/

/-- The only message in a field. -/
def oneMsg (m : Msg) (f : String) : Option Msg := match m.get? f with
  | some [.msg x] => some x
  | _ => none

/-- 意味: 定数（`ResolvedLiteralProto`）が書かれている場所。文の UTF-8 のバイトの位置で、始まりと終わり。 -/
def placeOf (l : Msg) : Option (Nat × Nat) := do
  let e ← oneMsg l "parent"
  let node ← oneMsg e "parent"
  let r ← oneMsg node "parse_location_range"
  match r.get? "start", r.get? "end" with
  | some [.int a], some [.int b] => if 0 ≤ a ∧ a ≤ b then some (a.toNat, b.toNat) else none
  | _, _ => none

/-- 意味: 文の、その場所に書かれている文字列。 -/
def textAt (sql : String) (p : Nat × Nat) : Option String :=
  if p.2 ≤ sql.toUTF8.size then String.fromUTF8? (sql.toUTF8.extract p.1 p.2) else none

def simpleType (t : Msg) : Bool := match t.get? "type_kind" with
  | some [.enum k] => k ∈ ["TYPE_BOOL", "TYPE_INT64", "TYPE_DOUBLE", "TYPE_STRING", "TYPE_ENUM"]
  | _ => false

/-- One of these types, or an array of one. -/
def undatedPart (t : Msg) : Bool :=
  simpleType t || (match (oneMsg t "array_type").bind (oneMsg · "element_type") with
    | some e => simpleType e
    | none => false)

/-- 意味: 日付も時刻も入らない型。BOOL、INT64、FLOAT64、STRING、列挙型、その配列、それらを項目とする STRUCT。 -/
def undated (t : Msg) : Bool :=
  undatedPart t || (match (oneMsg t "struct_type").bind (·.get? "field") with
    | some fs => fs.all fun
      | .msg f => match oneMsg f "field_type" with
        | some t => undatedPart t
        | none => false
      | _ => false
    | none => false)

/-- The type of a constant. -/
def undatedLiteral (l : Msg) : Bool := match (oneMsg l "value").bind (oneMsg · "type") with
  | some t => undated t
  | none => false

/-- **What is accepted of one constant.**

意味: 定数 `l` が、文 `sql` の中で受け入れる書き方をしていること。場所を持たない定数は、解析器が自分で補ったもので、
型が書かれたものでなく、日付も時刻も入らない型のときだけ受け入れる。 -/
inductive PermittedConstant (sql : String) (l : Msg) : Prop
  | written {p t} : placeOf l = some p → textAt sql p = some t → ConstantText (!undatedLiteral l) t.toList → PermittedConstant sql l
  | supplied : placeOf l = none → l.get? "has_explicit_type" ≠ some [.bool true] → undatedLiteral l = true → PermittedConstant sql l

/-- 意味: 1 つの定数を断る理由。受け入れるなら「なし」。 -/
def constantReason (sql : String) (l : Msg) : List ReadRefusal :=
  match placeOf l with
  | none => if l.get? "has_explicit_type" ≠ some [.bool true] ∧ undatedLiteral l = true then [] else [.constant ""]
  | some p => match textAt sql p with
    | none => [.constant ""]
    | some t => if isWritten (!undatedLiteral l) t then [] else [.constant t]

mutual
/-- 意味: 答えの中の、どの深さにあるものも含めた、すべての定数。 -/
def literals : Msg → List Msg
  | .mk t fs => (if t = "googlesql.ResolvedLiteralProto" then [.mk t fs] else []) ++ literalsF fs
def literalsF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => literalsV vs ++ literalsF rest
def literalsV : List Val → List Msg
  | [] => []
  | .msg m :: vs => literals m ++ literalsV vs
  | _ :: vs => literalsV vs
end

/-- 意味: 答えの中の定数を断る理由の、すべて。 -/
def constantReasons (sql : String) (m : Msg) : List ReadRefusal := (literals m).flatMap (constantReason sql)

/-- 題名: 断る理由が無ければ、答えの中のどの定数も、受け入れる書き方をしている

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `l` — その中の、どの深さかにある定数 -/
theorem constants_ok {sql : String} {m : Msg} (h : constantReasons sql m = []) : ∀ l ∈ literals m, PermittedConstant sql l := by
  intro l hl
  have h := List.flatMap_eq_nil_iff.1 h l hl
  unfold constantReason at h
  split at h
  · split at h
    · rename_i h1 h2; exact .supplied h1 h2.1 h2.2
    · cases h
  · split at h
    · cases h
    · split at h
      · exact .written ‹_› ‹_› (isWritten_sound ‹_›)
      · cases h

/-! ## The places are for the constants only -/

mutual
/-- A parent node that says nothing but where it is. -/
def placeOnly : Msg → Bool
  | .mk t fs => (t = "googlesql.ResolvedNodeProto" || t = "googlesql.ResolvedArgumentProto") && placeOnlyF fs
def placeOnlyF : List (String × List Val) → Bool
  | [] => true
  | (f, vs) :: rest => (f = "parse_location_range" || (f = "parent" && placeOnlyV vs)) && placeOnlyF rest
def placeOnlyV : List Val → Bool
  | [.msg m] => placeOnly m
  | _ => false
end

mutual
/-- 意味: 答えから、文の中での場所を除いたもの。場所だけを持っていた親のメッセージも除く。場所は問い合わせの意味に関わらず、
定数の書き方を調べるためだけに使う。 -/
def unplaced : Msg → Msg
  | .mk t fs => .mk t (unplacedF fs)
def unplacedF : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest => if f = "parse_location_range" || (f = "parent" && placeOnlyV vs) then unplacedF rest else (f, unplacedV vs) :: unplacedF rest
def unplacedV : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (unplaced m) :: unplacedV vs
  | v :: vs => v :: unplacedV vs
end

/-! ## Cases -/

example : isWritten true "DATE '2024-01-31'" ∧ isWritten true "cast('2024-01-31' as date)" ∧ isWritten false "CAST(NULL AS STRING)" ∧
    isWritten true "CAST(NULL AS TIMESTAMP)" ∧ isWritten false "SAFE_CAST('x' AS INT64)" ∧ isWritten false "- 5" ∧ isWritten false "1.5e3" ∧
    isWritten false "'it\\'s'" ∧ isWritten false "['a', \"b\" ]" ∧ isWritten false "[]" ∧ isWritten true "[DATE '2024-01-31', '2024-02-01']" := by
  decide +kernel

example : isWritten false "STRUCT(0.5 AS threshold, 'x y' AS task_type,TRUE, ['a','b'] AS stop)" ∧
    ¬ isWritten true "STRUCT(CAST(TIMESTAMP '2020-01-01 00:00:00 Asia/Tokyo' AS DATE) AS d)" := by
  decide +kernel

/-- What goes through a time of day is not written in any of the forms. -/
example : ¬ (isWritten true "CAST(CAST('2020-01-01 00:00:00 Asia/Tokyo' AS `TIMEST\\x41MP`) AS DATE)" ∨
    isWritten true "CAST(TIMESTAMP '2020-01-01 00:00:00 Asia/Tokyo' AS DATE)" ∨ isWritten true "CAST('2020-01-01 00:00:00 Asia/Tokyo' AS DATE)" ∨
    isWritten false "CAST(SAFE_CAST('2020-01-01 00:00:00 Asia/Nowhere' AS TIMESTAMP) AS STRING)" ∨
    isWritten true "[CAST(TIMESTAMP '2020-01-01 00:00:00 Asia/Tokyo' AS DATE)]" ∨ isWritten true "'2020-01-01 00:00:00 Factory'" ∨
    isWritten true "'2024-01-01'::DATE" ∨ isWritten true "CAST('2020-01-01' AS TIMESTAMP)") := by
  decide +kernel

end Flowtract.GoogleSql.Tree
