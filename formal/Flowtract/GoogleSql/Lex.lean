/-!
# Flowtract.GoogleSql.Lex — the pieces of a text of GoogleSQL

Where a comment, a quoted name or a string ends is decided here. The readers of SQL text in this specification take the pieces of `lex` and look at them only.

Some readers do not cut the text, each with a reason of its own: two count the words of comments and strings too, because one word too many is on their safe side
(`Translate.mentions`, `Translate.readsNoTable`); some accept a closed small grammar and refuse every other text, a comment included (the clauses of a policy, a key of
Dataform, the time expression of a snapshot, the spelling of a name in `Tree.Named`); some only shorten a text for display.

**Where the rules come from.** They are the rules of the lexer of the pinned analyzer (`googlesql/parser/googlesql.tm`, section `lexer`; the revision is
named in `analyzer/`), as far as the ends of the pieces are concerned:

* White space (`whitespace_character`) is the space, LF, CR, TAB, backspace (U+0008), form feed, vertical tab, and U+00A0, U+2000 to U+200A, U+202F, U+205F, U+3000.
  It is **not** U+0085, U+1680, U+180E, U+200B or U+FEFF: with these the analyzer refuses the statement.
* `--` and `#` begin a comment that ends with LF, CR or CR LF, or with the text. `/*` begins one that ends at the first `*/`; a backslash means nothing in it, and
  comments are not nested.
* A string stands in one or three quotes `'` or `"`, with one of the prefixes `r`, `b`, `rb`, `br` (letter case does not matter) directly before it. A backslash takes the next
  character with it, also in a raw string, and CR LF as one. A line break without a backslash ends the statement with an error if the string has one quote.
* A name in backquotes is read like a string in one quote.
* Names are made of ASCII letters, digits and `_`.

**What is not told apart.** The analyzer joins and splits signs and numbers further (`<=`, `1.5`). Here every sign is a piece of its own, and
digits with the letters and digits that stand directly behind them are one word; the analyzer takes `1a` for one name behind a point only, and refuses it elsewhere.

`lex_text`: nothing is lost. `lex_cut`: the pieces are what the rules above say. That the analyzer cuts a text in the same way is trusted
(`Flowtract.TrustBoundary`).
-/

namespace Flowtract.GoogleSql.Lex

/-! ## Characters -/

/-- 意味: GoogleSQL の空白の文字。 -/
def blanks : List Char :=
  [' ', '\n', '\r', '\t', '\x08', '\x0c', '\x0b', '\u00a0', '\u2000', '\u2001', '\u2002', '\u2003', '\u2004', '\u2005', '\u2006', '\u2007',
    '\u2008', '\u2009', '\u200a', '\u202f', '\u205f', '\u3000']

/-- 意味: 文字が、GoogleSQL の空白であること。 -/
def isBlank (c : Char) : Bool := blanks.contains c

/-- 意味: 名前に使う文字であること。英字と数字と `_`。 -/
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- 意味: 改行の文字であること。 -/
def isBreak (c : Char) : Bool := c == '\n' || c == '\r'

/-! ## Pieces -/

/-- 意味: 文字列の部分の種類。

* `blank` — 空白の文字 1 つ
* `comment` — 注釈。行末までの注釈は、改行を含む
* `word` — 英数字と `_` の並び
* `text` — 引用符で囲んだ文字列。前に付く `r`、`b`、`rb`、`br` を含む
* `name` — 逆引用符で囲んだ名前
* `sign` — そのほかの文字 1 つ
* `broken` — 閉じていない引用符か注釈から後ろの全部 -/
inductive Kind where
  | blank
  | comment
  | word
  | text
  | name
  | sign
  | broken
  deriving DecidableEq, Repr

/-- 意味: 文字列の部分 1 つ。`chars` は、書かれたままの文字の並び。 -/
structure Piece where
  kind : Kind
  chars : List Char
  deriving DecidableEq, Repr

/-- 意味: 引用符 `q`（`triple` なら 3 つ続き）で閉じるまでの文字数に、`n` を足したもの。閉じる引用符を含む。`\` の次の文字は、引用符とみなさない。閉じなければ「なし」。 -/
def closeAt (q : Char) (triple : Bool) : Nat → List Char → Option Nat
  | _, [] => none
  | n, '\\' :: '\r' :: '\n' :: r => closeAt q triple (n + 3) r
  | n, '\\' :: _ :: r => closeAt q triple (n + 2) r
  | n, c :: r =>
    if triple then (if c == q && [q, q].isPrefixOf r then some (n + 3) else closeAt q triple (n + 1) r)
    else if c == q then some (n + 1)
    else if isBreak c then none
    else closeAt q triple (n + 1) r

/-- 意味: 最初の `*/` までの文字数に、`n` を足したもの。無ければ「なし」。 -/
def commentAt : Nat → List Char → Option Nat
  | _, [] => none
  | n, '*' :: '/' :: _ => some (n + 2)
  | n, _ :: r => commentAt (n + 1) r

/-- 意味: 文字の並びの先頭にある改行の文字数。CR LF は 2 文字で 1 つの改行である。 -/
def breakAt : List Char → Nat
  | '\r' :: '\n' :: _ => 2
  | '\r' :: _ | '\n' :: _ => 1
  | _ => 0

/-- 意味: 行末までの注釈の文字数。改行を含む。 -/
def lineAt (cs : List Char) : Nat :=
  let n := (cs.takeWhile (!isBreak ·)).length
  n + breakAt (cs.drop n)

/-- 意味: 文字列の前に付けられる語。大文字で書いたもの。 -/
def prefixes : List (List Char) := [[], ['R'], ['B'], ['R', 'B'], ['B', 'R']]

/-- 意味: `skip` 文字の後の引用符から始まる文字列の種類と、文字数。 -/
def quoted (skip : Nat) (cs : List Char) : Kind × Nat :=
  match cs.drop skip with
  | q :: r =>
    let triple := [q, q].isPrefixOf r
    let marks := if triple then 3 else 1
    match closeAt q triple (skip + marks) (r.drop (marks - 1)) with
    | some n => (.text, n)
    | none => (.broken, cs.length)
  | [] => (.broken, cs.length)

/-- 意味: 文字の並びの最初の部分の、種類と文字数。 -/
def first (cs : List Char) : Kind × Nat :=
  match cs with
  | [] => (.broken, 0)
  | c :: r =>
    if isBlank c then (.blank, 1)
    else if isNameChar c then
      let w := (cs.takeWhile isNameChar).length
      let quote := (cs.drop w).head?
      if (quote == some '\'' || quote == some '"') && prefixes.contains ((cs.take w).map Char.toUpper) then quoted w cs
      else (.word, w)
    else if c == '#' || ['-', '-'].isPrefixOf cs then (.comment, lineAt cs)
    else if ['/', '*'].isPrefixOf cs then
      match commentAt 2 (cs.drop 2) with
      | some n => (.comment, n)
      | none => (.broken, cs.length)
    else if c == '\'' || c == '"' then quoted 0 cs
    else if c == '`' then
      match closeAt '`' false 1 r with
      | some n => (.name, n)
      | none => (.broken, cs.length)
    else (.sign, 1)

/-- 意味: 文字の並びを部分に切る。`fuel` は残りの歩数。足りなければ、残りを `broken` にする。 -/
def lexed : (fuel : Nat) → List Char → List Piece
  | _, [] => []
  | 0, cs => [⟨.broken, cs⟩]
  | n + 1, cs => ⟨(first cs).1, cs.take (first cs).2⟩ :: lexed n (cs.drop (first cs).2)

/-- The same with the pieces found so far in `acc`, the last one first: a long text needs no deep stack. -/
def lexedOnto : (fuel : Nat) → List Char → List Piece → List Piece
  | _, [], acc => acc.reverse
  | 0, c :: cs, acc => (⟨.broken, c :: cs⟩ :: acc).reverse
  | n + 1, c :: cs, acc =>
    let x := first (c :: cs)
    lexedOnto n ((c :: cs).drop x.2) (⟨x.1, (c :: cs).take x.2⟩ :: acc)

theorem lexedOnto_eq : ∀ (n : Nat) (cs : List Char) (acc : List Piece), lexedOnto n cs acc = acc.reverse ++ lexed n cs
  | 0, [], acc => by simp [lexedOnto, lexed]
  | _ + 1, [], acc => by simp [lexedOnto, lexed]
  | 0, c :: cs, acc => by simp [lexedOnto, lexed]
  | n + 1, c :: cs, acc => by simp [lexedOnto, lexed, lexedOnto_eq n]

/-- `lexed`, as it is run. -/
def lexedFast (fuel : Nat) (cs : List Char) : List Piece := lexedOnto fuel cs []

@[csimp] theorem lexed_fast : @lexed = @lexedFast := by
  funext n cs
  simp [lexedFast, lexedOnto_eq]

/-- **The pieces of a text.**

意味: SQL の文字の並びを、GoogleSQL の字句の規則で部分に切ったもの。

例: ``a--b`` は、語 `a` と注釈 `--b`。 -/
def lex (cs : List Char) : List Piece := lexed cs.length cs

/-! ## Nothing is lost -/

theorem lexed_text : ∀ {n : Nat} {cs : List Char}, (lexed n cs).flatMap (·.chars) = cs
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, c :: cs => by simp [lexed]
  | n + 1, c :: cs => by
    have h := lexed_text (n := n) (cs := (c :: cs).drop (first (c :: cs)).2)
    simp only [lexed, List.flatMap_cons, h, List.take_append_drop]

/-- 題名: 部分に切った文字列をつなぐと、元の文字列に戻る

変数:
* `cs` — 文字列 -/
theorem lex_text (cs : List Char) : (lex cs).flatMap (·.chars) = cs := lexed_text

/-! ## What the pieces are -/

/-- 意味: 文字の並び `cs` が、行末までの注釈であること。`rest` は、その後の文字の並び。改行で終わるのでなければ、文字列の終わりまで続く。 -/
def LineComment (cs rest : List Char) : Prop :=
  ∃ mark body stop, cs = mark ++ body ++ stop ∧ mark ∈ [['#'], ['-', '-']] ∧ (∀ c ∈ body, isBreak c = false) ∧
    (stop ∈ [['\n'], ['\r'], ['\r', '\n']] ∨ stop = [] ∧ rest = [])

/-- 意味: 文字の並び `cs` が、`/*` から、その後の最初の `*/` までの注釈であること。 -/
def BlockComment (cs : List Char) : Prop :=
  ∃ body, cs = ['/', '*'] ++ body ++ ['*', '/'] ∧ ¬ ['*', '/'] <:+: body ++ ['*']

/-- 意味: 文字の並び `cs` が、種類 `k` の部分として、規則どおりであること。`rest` は、その後の文字の並び。 -/
def Reads (cs rest : List Char) : Kind → Prop
  | .blank => ∃ c, cs = [c] ∧ isBlank c = true
  | .comment => LineComment cs rest ∨ BlockComment cs
  | .word => cs ≠ [] ∧ (∀ c ∈ cs, isNameChar c = true) ∧ ∀ c, rest.head? = some c → isNameChar c = false
  | .text => ∃ before mark body, cs = before ++ mark ++ body ++ mark ∧ before.map Char.toUpper ∈ prefixes ∧
      mark ∈ [['\''], ['"'], ['\'', '\'', '\''], ['"', '"', '"']]
  | .name => ∃ body, cs = ['`'] ++ body ++ ['`']
  | .sign => ∃ c, cs = [c] ∧ isBlank c = false ∧ isNameChar c = false ∧ c ∉ ['\'', '"', '`', '#'] ∧
      ¬ ['-', '-'] <+: cs ++ rest ∧ ¬ ['/', '*'] <+: cs ++ rest
  | .broken => rest = []

/-- 意味: 部分の並びが、文字の並びを、先頭から順に、規則どおりに切ったものであること。 -/
inductive Cut : List Char → List Piece → Prop
  | nil : Cut [] []
  | cons {p : Piece} {rest : List Char} {ps : List Piece} : Reads p.chars rest p.kind → Cut rest ps → Cut (p.chars ++ rest) (p :: ps)

theorem closeAt_marks {q : Char} {triple : Bool} : ∀ {n : Nat} {cs : List Char} {m : Nat}, closeAt q triple n cs = some m →
    ∃ body rest, cs = body ++ (if triple then [q, q, q] else [q]) ++ rest ∧ m = n + (body ++ (if triple then [q, q, q] else [q])).length := by
  intro n cs
  fun_induction closeAt q triple n cs with
  | case1 => intro m h; cases h
  | case2 n r ih =>
    intro m h
    obtain ⟨b, t, rfl, rfl⟩ := ih h
    exact ⟨'\\' :: '\r' :: '\n' :: b, t, by simp, by simp; omega⟩
  | case3 n d r _ ih =>
    intro m h
    obtain ⟨b, t, rfl, rfl⟩ := ih h
    exact ⟨'\\' :: d :: b, t, by simp, by simp; omega⟩
  | case4 n c r _ _ ht hq =>
    intro m h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at hq
    obtain ⟨rfl, t, rfl⟩ := hq
    cases h
    exact ⟨[], t, by simp [ht], by simp [ht]⟩
  | case5 n c r _ _ ht _ ih =>
    intro m h
    obtain ⟨b, t, rfl, rfl⟩ := ih h
    exact ⟨c :: b, t, by simp, by simp; omega⟩
  | case6 n c r _ _ ht hq =>
    intro m h
    simp only [beq_iff_eq] at hq
    subst hq; cases h
    exact ⟨[], r, by simp [ht], by simp [ht]⟩
  | case7 => intro m h; cases h
  | case8 n c r _ _ ht _ _ ih =>
    intro m h
    obtain ⟨b, t, rfl, rfl⟩ := ih h
    exact ⟨c :: b, t, by simp, by simp; omega⟩

theorem commentAt_marks : ∀ {n : Nat} {cs : List Char} {m : Nat}, commentAt n cs = some m →
    ∃ body rest, cs = body ++ ['*', '/'] ++ rest ∧ m = n + (body ++ ['*', '/']).length ∧ ¬ ['*', '/'] <:+: body ++ ['*'] := by
  intro n cs
  fun_induction commentAt n cs with
  | case1 => intro m h; cases h
  | case2 n r => intro m h; cases h; exact ⟨[], r, by simp, by simp, by decide⟩
  | case3 n c r hc ih =>
    intro m h
    obtain ⟨b, t, rfl, rfl, hb⟩ := ih h
    refine ⟨c :: b, t, by simp, by simp; omega, ?_⟩
    rw [List.cons_append, List.infix_cons_iff]
    rintro (hp | hi)
    · obtain ⟨u, hu⟩ := hp
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
      obtain ⟨rfl, hu⟩ := hu
      cases b with
      | nil => simp at hu
      | cons d b => simp only [List.cons_append, List.cons.injEq] at hu; obtain ⟨rfl, _⟩ := hu; exact hc _ rfl rfl
    · exact hb hi

theorem breakAt_stop (cs : List Char) (h : ∀ c, cs.head? = some c → isBreak c = true) :
    cs.take (breakAt cs) ∈ [['\n'], ['\r'], ['\r', '\n']] ∨ cs.take (breakAt cs) = [] ∧ cs.drop (breakAt cs) = [] := by
  fun_cases breakAt cs with
  | case1 => simp
  | case2 => simp
  | case3 => simp
  | case4 _ h1 h2 h3 =>
    cases cs with
    | nil => simp
    | cons c r =>
      have := h c rfl
      simp only [isBreak, Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | rfl
      · exact absurd rfl (h3 r)
      · exact absurd rfl (h2 r)

theorem head_dropWhile {p : Char → Bool} : ∀ {cs : List Char} {c : Char}, (cs.dropWhile p).head? = some c → p c = false
  | [], c, h => by simp at h
  | d :: cs, c, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact head_dropWhile h
    · simp only [List.head?_cons, Option.some.injEq] at h; subst h; simpa using ‹¬ p d = true›

theorem take_takeWhile (p : Char → Bool) : ∀ cs : List Char,
    cs.take (cs.takeWhile p).length = cs.takeWhile p ∧ cs.drop (cs.takeWhile p).length = cs.dropWhile p
  | [] => ⟨rfl, rfl⟩
  | c :: cs => by
    obtain ⟨h1, h2⟩ := take_takeWhile p cs
    by_cases h : p c = true
    · simp [h, h1, h2]
    · simp [h]

theorem mem_takeWhile {p : Char → Bool} : ∀ {cs : List Char} {c : Char}, c ∈ cs.takeWhile p → p c = true
  | [], c, h => by simp at h
  | d :: cs, c, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact mem_takeWhile h
    · simp at h

theorem at_split {P : List Char → List Char → Prop} {cs a t : List Char} {n : Nat} (e : cs = a ++ t) (h : n = a.length) (hp : P a t) :
    P (cs.take n) (cs.drop n) := by
  subst e; subst h; simpa using hp

theorem lineAt_reads {mark r : List Char} (hm : mark ∈ [['#'], ['-', '-']]) :
    LineComment ((mark ++ r).take (lineAt (mark ++ r))) ((mark ++ r).drop (lineAt (mark ++ r))) := by
  have hw : (mark ++ r).takeWhile (!isBreak ·) = mark ++ r.takeWhile (!isBreak ·) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [isBreak]
  obtain ⟨h1, h2⟩ := take_takeWhile (!isBreak ·) (mark ++ r)
  have hs := breakAt_stop ((mark ++ r).dropWhile (!isBreak ·)) fun c hc => by simpa using head_dropWhile hc
  refine ⟨mark, r.takeWhile (!isBreak ·), ((mark ++ r).dropWhile (!isBreak ·)).take (breakAt ((mark ++ r).dropWhile (!isBreak ·))), ?_, hm, ?_, ?_⟩
  · simp only [lineAt, h2]
    rw [List.take_add, h1, h2, hw]
  · intro c hc; simpa using mem_takeWhile hc
  · refine hs.imp id fun h => ⟨h.1, ?_⟩
    simp only [lineAt, h2]
    rw [← List.drop_drop, h2]; exact h.2

theorem quoted_reads {before r : List Char} {q : Char} (hq : q = '\'' ∨ q = '"') (hp : before.map Char.toUpper ∈ prefixes) :
    Reads ((before ++ q :: r).take (quoted before.length (before ++ q :: r)).2) ((before ++ q :: r).drop (quoted before.length (before ++ q :: r)).2)
      (quoted before.length (before ++ q :: r)).1 := by
  unfold quoted
  rw [List.drop_left]
  dsimp only
  split
  · rename_i n hn
    cases ht : [q, q].isPrefixOf r with
    | true =>
      rw [ht] at hn
      obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.1 ht
      obtain ⟨b, t', he, rfl⟩ := closeAt_marks hn
      have he : t = b ++ [q, q, q] ++ t' := he
      subst he
      exact at_split (P := fun a t => Reads a t .text) (a := before ++ [q, q, q] ++ b ++ [q, q, q]) (t := t') (by simp) (by simp; omega)
        ⟨before, [q, q, q], b, rfl, hp, by rcases hq with rfl | rfl <;> simp⟩
    | false =>
      rw [ht] at hn
      obtain ⟨b, t', he, rfl⟩ := closeAt_marks hn
      have he : r = b ++ [q] ++ t' := he
      subst he
      exact at_split (P := fun a t => Reads a t .text) (a := before ++ [q] ++ b ++ [q]) (t := t') (by simp) (by simp; omega)
        ⟨before, [q], b, rfl, hp, by rcases hq with rfl | rfl <;> simp⟩
  · simp [Reads]

theorem quoted_pos (before r : List Char) (q : Char) : 0 < (quoted before.length (before ++ q :: r)).2 := by
  unfold quoted
  rw [List.drop_left]
  dsimp only
  split
  · rename_i n hn
    obtain ⟨b, t', _, rfl⟩ := closeAt_marks hn
    split <;> simp <;> omega
  · simp; omega

/-- The first piece is what the rules say, and it is not empty. -/
theorem first_reads (c : Char) (r : List Char) :
    Reads ((c :: r).take (first (c :: r)).2) ((c :: r).drop (first (c :: r)).2) (first (c :: r)).1 ∧ 0 < (first (c :: r)).2 := by
  obtain ⟨hw1, hw2⟩ := take_takeWhile isNameChar (c :: r)
  unfold first
  dsimp only
  split
  · exact ⟨⟨c, rfl, ‹_›⟩, by decide⟩
  rename_i hb
  split
  · rename_i hc
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, hw1, hw2] at h
      obtain ⟨hq, hp⟩ := h
      have hs := List.takeWhile_append_dropWhile (p := isNameChar) (l := c :: r)
      cases hd : (c :: r).dropWhile isNameChar with
      | nil => rw [hd] at hq; simp at hq
      | cons q t =>
        rw [hd] at hq hs
        have := quoted_reads (r := t) (q := q) (by simpa using hq) hp
        have hn := quoted_pos ((c :: r).takeWhile isNameChar) t q
        rw [hs] at this hn
        exact ⟨this, hn⟩
    · refine ⟨?_, by simp [hc]⟩
      dsimp only
      rw [hw1, hw2]
      exact ⟨by simp [hc], fun d hd => mem_takeWhile hd, fun d hd => head_dropWhile hd⟩
  rename_i hc
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at h
    rcases h with rfl | ⟨t, ht⟩
    · exact ⟨.inl (lineAt_reads (mark := ['#']) (by simp)), by simp [lineAt, isBreak]; omega⟩
    · rw [← ht]
      exact ⟨.inl (lineAt_reads (mark := ['-', '-']) (by simp)), by simp [lineAt, isBreak]; omega⟩
  rename_i hl
  simp only [Bool.or_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix, not_or] at hl
  split
  · rename_i h
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 h
    rw [← ht]
    split
    · rename_i n hn
      obtain ⟨b, t', he, rfl, hb⟩ := commentAt_marks hn
      have he : t = b ++ ['*', '/'] ++ t' := he
      subst he
      exact ⟨at_split (P := fun a t => Reads a t .comment) (a := ['/', '*'] ++ b ++ ['*', '/']) (t := t') (by simp) (by simp; omega)
        (.inr ⟨b, rfl, hb⟩), by simp; omega⟩
    · simp [Reads]
  rename_i hk
  rw [List.isPrefixOf_iff_prefix] at hk
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨quoted_reads (before := []) h (by decide), quoted_pos [] r c⟩
  rename_i hq
  split
  · rename_i h
    simp only [beq_iff_eq] at h; subst h
    split
    · rename_i n hn
      obtain ⟨b, t', he, rfl⟩ := closeAt_marks hn
      have he : r = b ++ ['`'] ++ t' := he
      subst he
      exact ⟨at_split (P := fun a t => Reads a t .name) (a := ['`'] ++ b ++ ['`']) (t := t') (by simp) (by simp; omega) ⟨b, rfl⟩, by simp; omega⟩
    · simp [Reads]
  · rename_i hn
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hq hn
    exact ⟨⟨c, rfl, by simpa using hb, by simpa using hc, by simp [hq.1, hq.2, hn, hl.1], hl.2, hk⟩, by decide⟩

theorem lexed_cut : ∀ {n : Nat} {cs : List Char}, cs.length ≤ n → Cut cs (lexed n cs)
  | 0, [], _ => .nil
  | _ + 1, [], _ => .nil
  | 0, c :: cs, h => by simp at h
  | n + 1, c :: cs, h => by
    obtain ⟨hr, hp⟩ := first_reads c cs
    have := Cut.cons (p := ⟨(first (c :: cs)).1, (c :: cs).take (first (c :: cs)).2⟩) hr
      (lexed_cut (n := n) (by simp only [List.length_drop, List.length_cons] at h ⊢; omega))
    simpa only [List.take_append_drop, lexed] using this

/-- **The pieces are what the rules of GoogleSQL say.**

題名: 部分に切った並びは、注釈、文字列、名前、空白、語、記号の規則どおりに、文字列を先頭から順に切ったものである

変数:
* `cs` — 文字列 -/
theorem lex_cut (cs : List Char) : Cut cs (lex cs) := lexed_cut (Nat.le_refl _)

theorem Cut.reads {cs : List Char} {ps : List Piece} (h : Cut cs ps) : ∀ p ∈ ps, ∃ rest, Reads p.chars rest p.kind := by
  induction h with
  | nil => intro p hp; cases hp
  | cons hr _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, hr⟩
    · exact ih p hp

/-! ## What the readers take of the pieces -/

/-- 意味: 部分が、空白か注釈であること。 -/
def Piece.isGap (p : Piece) : Bool := p.kind == .blank || p.kind == .comment

/-- 意味: 空白と注釈のほかの部分。 -/
def solid (ps : List Piece) : List Piece := ps.filter (!·.isGap)

/-- 意味: 引用符か注釈が閉じていない部分があること。 -/
def isOpen (ps : List Piece) : Bool := ps.any (·.kind == .broken)

/-- 意味: 文字列に付いた `r`、`b`、`rb`、`br`。書かれたまま。付いていなければ空。 -/
def Piece.before (p : Piece) : List Char := p.chars.takeWhile isNameChar

/-- 意味: 文字列か、逆引用符で囲んだ名前の、引用符の中に書かれた文字の並び。`\` で始まる書き方は、直さない。 -/
def Piece.body (p : Piece) : List Char :=
  let inner := p.chars.dropWhile isNameChar
  let marks := match inner with
    | a :: b :: c :: _ :: _ => if a == b && b == c && a != '`' then 3 else 1
    | _ => 1
  (inner.drop marks).take (inner.length - 2 * marks)

/-- 意味: 部分が語なら、大文字にしたもの。そうでなければ、空。 -/
def Piece.upper (p : Piece) : String := if p.kind == .word then String.ofList (p.chars.map Char.toUpper) else ""

/-- 意味: 部分が、記号 `c` であること。 -/
def Piece.is (p : Piece) (c : Char) : Bool := p.kind == .sign && p.chars == [c]

/-! ## Examples -/

/-- The kinds of the pieces that are no single white space character, with their text. -/
example : ((lex "a -- x\r, `b``c`# y\r\nr'\\'' /* \\*/'''it's'''\x0c/* open".toList).filter (·.kind != .blank)).map (fun p => (p.kind, String.ofList p.chars)) =
    [(.word, "a"), (.comment, "-- x\r"), (.sign, ","), (.name, "`b`"), (.name, "`c`"), (.comment, "# y\r\n"), (.text, "r'\\''"), (.comment, "/* \\*/"),
      (.text, "'''it's'''"), (.broken, "/* open")] := by decide +kernel

example : (lex "Rb'''a''b''' '' `c d`".toList).map (fun p => (String.ofList p.before, String.ofList p.body)) =
    [("Rb", "a''b"), ("", ""), ("", ""), ("", ""), ("", "c d")] := by decide +kernel

example : isOpen (lex "'a\nb'".toList) = true ∧ isOpen (lex "'''a\nb'''".toList) = false ∧ isOpen (lex "/*/".toList) = true := by decide +kernel

end Flowtract.GoogleSql.Lex
