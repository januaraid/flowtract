/-!
# Flowtract.GoogleSql.Lex — the pieces of a text of GoogleSQL

Where a comment, a quoted name or a string ends is decided here. The readers of SQL text in this specification take the pieces of `lex` and look at them only.

Some readers do not cut the text, each with a reason of its own: one counts the words of comments and strings too, because one word too many is on its safe side
(`Translate.mentions`); some accept a closed small grammar and refuse every other text, a comment included (the clauses of a policy, a key of
Dataform, the time expression of a snapshot, the spelling of a name in `Tree.Named`); some only shorten a text for display.

**Texts written into a statement.** A setting of a project that a tool writes into its statement as it is must pass `standsAlone`. By `stands_alone` the pieces of the statement are then those
before the text, those of the text and those behind it, and no bracket of the statement is closed or left open by the text.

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

/-- A backslash in a quoted name begins an escape, which another character replaces. Which one is not decided here.

意味: 逆引用符で囲んだ名前が表す名前。`\` で始まる書き方があれば「なし」。例: `` `p.d.t` `` では `p.d.t`。 -/
def Piece.denotes? (p : Piece) : Option String :=
  if p.kind == .name && !p.body.contains '\\' then some (String.ofList p.body) else none

/-- 意味: 部分が語なら、大文字にしたもの。そうでなければ、空。 -/
def Piece.upper (p : Piece) : String := if p.kind == .word then String.ofList (p.chars.map Char.toUpper) else ""

/-- 意味: 部分が、記号 `c` であること。 -/
def Piece.is (p : Piece) (c : Char) : Bool := p.kind == .sign && p.chars == [c]

/-! ## What stands between the quotation marks

The rules are those of `CUnescape` of the pinned source (`googlesql/public/strings.cc`). BigQuery refuses the other escapes at every run (observed 2026-12-26). -/

/-- 意味: 16 進数の数字 1 つの値。数字でなければ「なし」。 -/
def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none

/-- 意味: `base` 進数の数字の並びの値。`base` は 16 以下。数字でないものがあれば「なし」。 -/
def digits? (base : Nat) (cs : List Char) : Option Nat :=
  cs.foldl (fun n c => n.bind fun n => ((hexDigit? c).filter (· < base)).map (n * base + ·)) (some 0)

/-- 意味: `\` の後に 1 文字だけ書くもの（`\n` など）が表す文字。そうでない文字では「なし」。 -/
def plainEscape? (c : Char) : Option Char :=
  ([('a', '\x07'), ('b', '\x08'), ('f', '\x0c'), ('n', '\n'), ('r', '\r'), ('t', '\t'), ('v', '\x0b'), ('\\', '\\'), ('?', '?'), ('\'', '\''), ('"', '"'), ('`', '`')] : List (Char × Char)).lookup c

/-- 意味: 番号 `n` の文字。サロゲートと、U+10FFFF より後ろでは「なし」。 -/
def codePoint? (n : Nat) : Option Char := if n.isValidChar then some (Char.ofNat n) else none

/-- **The value of what is written between quotation marks**, or none where the lexer refuses the text.

意味: 引用符の中に書かれた文字の並びの、`\` で始まる書き方を直したもの。`bytes` なら BYTES で、`\u` と `\U` は書けない。受け付けられない書き方があれば「なし」。書けるのは、`plainEscape?` のものと、
`\` の後の 8 進数 3 桁（377 まで）、`\x` か `\X` の後の 16 進数 2 桁、`\u` の後の 4 桁、`\U` の後の 8 桁である。

例: `a\x62` は `ab`。`a\8`、`a\400`、`a\ud800`、`a\q` は「なし」。 -/
def unescaped (bytes : Bool) : List Char → Option (List Char)
  | [] => some []
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
    if bytes then none else (digits? 16 [a, b, c, d, e, f, g, h] >>= codePoint?).bind fun x => (unescaped bytes r).map (x :: ·)
  | '\\' :: 'u' :: a :: b :: c :: d :: r => if bytes then none else (digits? 16 [a, b, c, d] >>= codePoint?).bind fun x => (unescaped bytes r).map (x :: ·)
  | '\\' :: 'x' :: a :: b :: r | '\\' :: 'X' :: a :: b :: r => (digits? 16 [a, b] >>= codePoint?).bind fun x => (unescaped bytes r).map (x :: ·)
  | '\\' :: '0' :: a :: b :: r => (digits? 8 ['0', a, b] >>= codePoint?).bind fun x => (unescaped bytes r).map (x :: ·)
  | '\\' :: '1' :: a :: b :: r => (digits? 8 ['1', a, b] >>= codePoint?).bind fun x => (unescaped bytes r).map (x :: ·)
  | '\\' :: '2' :: a :: b :: r => (digits? 8 ['2', a, b] >>= codePoint?).bind fun x => (unescaped bytes r).map (x :: ·)
  | '\\' :: '3' :: a :: b :: r => (digits? 8 ['3', a, b] >>= codePoint?).bind fun x => (unescaped bytes r).map (x :: ·)
  | '\\' :: c :: r => (plainEscape? c).bind fun x => (unescaped bytes r).map (x :: ·)
  | ['\\'] => none
  | c :: r => (unescaped bytes r).map (c :: ·)

/-- 意味: 改行を 1 つの書き方にそろえたもの。CR LF と、LF の続かない CR は、LF になる。`\` のすぐ後の文字は、そのまま。 -/
def newlines : List Char → List Char
  | '\\' :: c :: r => '\\' :: c :: newlines r
  | '\r' :: '\n' :: r | '\r' :: r => '\n' :: newlines r
  | c :: r => c :: newlines r
  | [] => []

/-- 意味: 引用符で囲んだ部分が表す文字の並び。改行は LF になる（`newlines`）。`r` の付いた文字列では、ほかは書かれたまま。解析器が受け付けない書き方があれば「なし」。引用符の無い部分では、その文字の並び。 -/
def Piece.value? (p : Piece) : Option (List Char) :=
  let before := p.before.map Char.toUpper
  match p.kind with
  | .text => if before.contains 'R' then some (newlines p.body) else unescaped (before.contains 'B') (newlines p.body)
  | .name => unescaped false p.body
  | _ => some p.chars

/-! ## One text inside another

Tools write texts of an author into their statements as they are. What stands in such a place is one value only if nothing in the text ends the place: no
open quotation or comment, no bracket it did not open, no `;`. `stands_alone` says that then the pieces of the whole statement are those before, those of the text, and those
after. -/

/-- 意味: 部分の並びが、後に続く文字を注釈や引用符の中に入れないこと。開いた引用符と注釈が無く、行末までの注釈で終わるなら、改行（LF）まで書かれている。 -/
def isSealed (ps : List Piece) : Bool :=
  !isOpen ps && match ps.getLast? with
    | some p => p.kind != .comment || p.chars.head? == some '/' || p.chars.getLast? == some '\n'
    | none => true

/-- 意味: 部分の並びの後で、開いている括弧の数。`n` は、その前に開いている数。開いていない括弧を閉じるか、`;` があれば「なし」。 -/
def depth : Nat → List Piece → Option Nat
  | n, [] => some n
  | n, p :: ps =>
    if p.is ';' then none
    else if p.is '(' || p.is '[' || p.is '{' then depth (n + 1) ps
    else if p.is ')' || p.is ']' || p.is '}' then
      match n with
      | 0 => none
      | m + 1 => depth m ps
    else depth n ps

/-- **A text that closes nothing the tool opened and starts no statement of its own.** It may still end a place no bracket stands around: `x when matched then delete` in the
condition of a MERGE. That is no fault where the model has the same text at the same place.

意味: 文の途中にそのまま書かれても、前にある括弧や引用符を閉じず、新しい文を始めない文字列であること。空白と注釈のほかに何かがあり、引用符・注釈・括弧が中で閉じ、`;` が無い。
引用符の中には、解析器が受け付ける書き方だけがある（`Piece.value?`）。

例: `"a)"` と `f(x) -- 注\n` は真。`a) or (b`、`x; select 1`、`"""a"b""") as select 2 --"`、改行の無い `x -- 注` は偽。 -/
def standsAlone (s : String) : Bool :=
  let ps := lex s.toList
  !(solid ps).isEmpty && isSealed ps && depth 0 ps == some 0 && ps.all (·.value?.isSome)

/-- 題名: 単独で書ける文字列の中の、引用符で囲んだどの部分も、解析器が受け付ける書き方だけからなり、表す文字の並びが決まる

変数:
* `s` — ツールが文に書き入れる文字列。例: `"a\x62"`。`"a\q"` は、単独で書ける文字列ではない
* `p` — その部分 -/
theorem alone_values {s : String} (h : standsAlone s = true) : ∀ p ∈ lex s.toList, ∃ v, p.value? = some v := fun p hp =>
  Option.isSome_iff_exists.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 p hp)

/-- 意味: 部分 `p` の直後に文字 `d` が続いても、`p` がそこで終わること。 -/
def Piece.endsBefore (p : Piece) (d : Char) : Bool :=
  match p.kind with
  | .word | .text => !isNameChar d && d != '\'' && d != '"'
  | .sign => !(p.chars == ['-'] && d == '-') && !(p.chars == ['/'] && d == '*')
  | _ => true

theorem closeAt_plain {q : Char} {triple : Bool} {n : Nat} {c : Char} {r : List Char} (hc : c ≠ '\\') : closeAt q triple n (c :: r) =
    if triple then (if c == q && [q, q].isPrefixOf r then some (n + 3) else closeAt q triple (n + 1) r)
    else if c == q then some (n + 1) else if isBreak c then none else closeAt q triple (n + 1) r := by
  rw [closeAt] <;> intros <;> contradiction

theorem closeAt_pair {q : Char} {triple : Bool} {n : Nat} {d : Char} {r : List Char} (h : ¬ (d = '\r' ∧ r.head? = some '\n')) :
    closeAt q triple n ('\\' :: d :: r) = closeAt q triple (n + 2) r := by
  rw [closeAt]
  rintro r' rfl rfl
  exact h ⟨rfl, rfl⟩

/-- What closes a quotation closes it whatever follows. -/
theorem closeAt_append {q : Char} {triple : Bool} (hq : q ≠ '\\') (b : List Char) : ∀ (k : Nat) {n : Nat} {cs : List Char} {m : Nat}, cs.length ≤ k →
    closeAt q triple n cs = some m → closeAt q triple n (cs ++ b) = some m
  | _, _, [], _, _, h => by simp [closeAt] at h
  | 0, _, c :: r, _, hk, _ => by simp at hk
  | k + 1, n, c :: r, m, hk, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hk
    by_cases hc : c = '\\'
    · subst hc
      match r, hk, h with
      | [], _, h => rw [closeAt] at h <;> simp_all [closeAt, Ne.symm hq, isBreak]
      | [d], _, h => rw [closeAt_pair (by simp)] at h; simp [closeAt] at h
      | d :: e :: r, hk, h =>
        simp only [List.length_cons] at hk
        by_cases hd : d = '\r' ∧ e = '\n'
        · obtain ⟨rfl, rfl⟩ := hd
          simp only [closeAt, List.cons_append] at h ⊢
          exact closeAt_append hq b k (by omega) h
        · rw [closeAt_pair (by simpa using hd)] at h
          rw [List.cons_append, List.cons_append, closeAt_pair (by simpa using hd)]
          exact closeAt_append hq b k (by simp; omega) h
    · rw [closeAt_plain hc] at h
      rw [List.cons_append, closeAt_plain hc]
      cases triple with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h ⊢
        split at h
        · simp [*]
        split at h
        · cases h
        simp only [*]
        exact closeAt_append hq b k hk h
      | true =>
        simp only [ite_true] at h ⊢
        split at h
        · rename_i hp
          have : (c == q && [q, q].isPrefixOf (r ++ b)) = true := by
            simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix] at hp ⊢
            exact ⟨hp.1, hp.2.trans (List.prefix_append _ _)⟩
          rw [ite_eq_left this]; exact h
        · rename_i hp
          have hl : 2 ≤ r.length := by
            match r, h with
            | [], h => simp [closeAt] at h
            | [x], h =>
              by_cases hx : x = '\\'
              · subst hx; rw [closeAt] at h <;> simp_all [closeAt]
              · rw [closeAt_plain hx] at h; simp [closeAt] at h
            | _ :: _ :: _, _ => simp
          have : (c == q && [q, q].isPrefixOf (r ++ b)) = false := by
            match r, hl, hp with
            | x :: y :: t, _, hp => simpa [List.isPrefixOf] using hp
          rw [this]
          simp only [Bool.false_eq_true, ite_false]
          exact closeAt_append hq b k hk h

theorem commentAt_append (b : List Char) : ∀ {n : Nat} {cs : List Char} {m : Nat}, commentAt n cs = some m → commentAt n (cs ++ b) = some m := by
  intro n cs
  fun_induction commentAt n cs with
  | case1 => intro m h; cases h
  | case2 n r => intro m h; simpa [commentAt] using h
  | case3 n c r hc ih =>
    intro m h
    rw [List.cons_append, commentAt]
    · exact ih h
    · rintro r' rfl hr
      cases r with
      | nil => simp [commentAt] at h
      | cons d r => simp only [List.cons_append, List.cons.injEq] at hr; exact hc r rfl (by rw [hr.1])

theorem quoted_append {before r : List Char} {q : Char} (hq : q = '\'' ∨ q = '"') (b : List Char) (h : (quoted before.length (before ++ q :: r)).1 ≠ .broken)
    (hb : (quoted before.length (before ++ q :: r)).2 = (before ++ q :: r).length → b.head? ≠ some q) :
    quoted before.length (before ++ q :: r ++ b) = quoted before.length (before ++ q :: r) := by
  have hs : q ≠ '\\' := by rcases hq with rfl | rfl <;> decide
  unfold quoted at h hb ⊢
  rw [List.append_assoc, List.drop_left, List.cons_append]
  rw [List.drop_left] at h hb ⊢
  dsimp only at h hb ⊢
  cases ht : [q, q].isPrefixOf r with
  | true =>
    have ht' : [q, q].isPrefixOf (r ++ b) = true := by
      rw [List.isPrefixOf_iff_prefix] at ht ⊢; exact ht.trans (List.prefix_append _ _)
    rw [ht] at h; rw [ht']
    simp only [ite_true] at h ⊢
    have hl : 2 ≤ r.length := (List.isPrefixOf_iff_prefix.1 ht).length_le
    split at h
    · rename_i n hn
      rw [show (r ++ b).drop (3 - 1) = r.drop (3 - 1) ++ b from List.drop_append_of_le_length (by simpa using hl), closeAt_append hs b _ (Nat.le_refl _) hn]
    · exact absurd rfl h
  | false =>
    rw [ht] at h hb
    simp only [Bool.false_eq_true, ite_false, Nat.sub_self, List.drop_zero] at h hb ⊢
    split at h
    · rename_i n hn
      have ht' : [q, q].isPrefixOf (r ++ b) = false := by
        match r, hn, hb, ht with
        | [], hn, _, _ => simp [closeAt] at hn
        | [x], hn, hb, _ =>
          by_cases hx : x = q
          · subst hx
            rw [closeAt_plain hs] at hn
            simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, Option.some.injEq] at hn
            rw [closeAt_plain hs] at hb
            cases b with
            | nil => simp [List.isPrefixOf]
            | cons y b =>
              have := hb (by simp)
              simp only [List.head?_cons, ne_eq, Option.some.injEq] at this
              simp [List.isPrefixOf, Ne.symm this]
          · simp [List.isPrefixOf, Ne.symm hx]
        | x :: y :: t, _, _, ht => simpa [List.isPrefixOf] using ht
      rw [ht']
      simp only [Bool.false_eq_true, ite_false, Nat.sub_self, List.drop_zero, closeAt_append hs b _ (Nat.le_refl _) hn]
    · exact absurd rfl h

theorem quoted_kind {n : Nat} {cs : List Char} (h : (quoted n cs).1 ≠ .broken) : (quoted n cs).1 = .text := by
  revert h
  unfold quoted
  split
  · dsimp only
    split
    · intro _; rfl
    · intro h; exact absurd rfl h
  · intro h; exact absurd rfl h

theorem first_word {c : Char} (h1 : isBlank c = false) (h2 : isNameChar c = true) (x : List Char) : first (c :: x) =
    if ((((c :: x).drop ((c :: x).takeWhile isNameChar).length).head? == some '\'' || ((c :: x).drop ((c :: x).takeWhile isNameChar).length).head? == some '"') &&
      prefixes.contains (((c :: x).take ((c :: x).takeWhile isNameChar).length).map Char.toUpper)) = true then quoted ((c :: x).takeWhile isNameChar).length (c :: x)
    else (.word, ((c :: x).takeWhile isNameChar).length) := by
  simp only [first, h1, h2, ite_true, Bool.false_eq_true, ite_false]

/-- The first piece is the same whatever follows, if it is closed and does not run on into what follows. -/
theorem first_append {cs b : List Char} (hne : cs ≠ []) (hk : (first cs).1 ≠ .broken)
    (he : (first cs).2 = cs.length → ∀ d, b.head? = some d → Piece.endsBefore ⟨(first cs).1, cs⟩ d = true ∧ isSealed [⟨(first cs).1, cs⟩] = true) :
    first (cs ++ b) = first cs := by
  obtain ⟨c, r, rfl⟩ : ∃ c r, cs = c :: r := by cases cs with
    | nil => exact absurd rfl hne
    | cons c r => exact ⟨c, r, rfl⟩
  rw [List.cons_append]
  by_cases h1 : isBlank c = true
  · simp [first, h1]
  by_cases h2 : isNameChar c = true
  · have hw := List.takeWhile_append (p := isNameChar) (xs := c :: r) (ys := b)
    obtain ⟨hw1, hw2⟩ := take_takeWhile isNameChar (c :: r)
    have hs := List.takeWhile_append_dropWhile (p := isNameChar) (l := c :: r)
    have e1 := first_word (by simpa using h1) h2 r
    have e2 : first (c :: r ++ b) = _ := first_word (by simpa using h1) h2 (r ++ b)
    rw [show c :: (r ++ b) = c :: r ++ b from rfl] at e2 ⊢
    rw [hw1, hw2] at e1
    cases hd : (c :: r).dropWhile isNameChar with
    | nil =>
      rw [hd, List.append_nil] at hs
      rw [hd, hs] at e1
      have e1 : first (c :: r) = (.word, (c :: r).length) := e1
      rw [e1] at he ⊢
      cases b with
      | nil => rw [List.append_nil, e1]
      | cons d b =>
        have := (he rfl d rfl).1
        simp only [Piece.endsBefore, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at this
        obtain ⟨⟨ha, hq1⟩, hq2⟩ := this
        have hn : (d :: b).takeWhile isNameChar = [] := by simp [ha]
        rw [ite_eq_left (by rw [hs]), hn, List.append_nil] at hw
        rw [hw, List.drop_left] at e2
        rw [e2, ite_eq_right (by simp [hq1, hq2])]
    | cons q t =>
      rw [hd] at hs e1
      have hlen := congrArg List.length hs
      simp only [List.length_append, List.length_cons] at hlen
      have hl : ¬ ((c :: r).takeWhile isNameChar).length = (c :: r).length := by simp only [List.length_cons]; omega
      rw [ite_eq_right hl] at hw
      have hdrop : (c :: r ++ b).drop ((c :: r).takeWhile isNameChar).length = q :: t ++ b := by
        rw [List.drop_append_of_le_length (by simp only [List.length_cons]; omega), hw2, hd]
      have htake : (c :: r ++ b).take ((c :: r).takeWhile isNameChar).length = (c :: r).takeWhile isNameChar := by
        rw [List.take_append_of_le_length (by simp only [List.length_cons]; omega), hw1]
      rw [hw, hdrop, htake] at e2
      by_cases hq : ((some q == some '\'' || some q == some '"') && prefixes.contains (((c :: r).takeWhile isNameChar).map Char.toUpper)) = true
      · have e1 : first (c :: r) = quoted ((c :: r).takeWhile isNameChar).length (c :: r) := e1.trans (ite_eq_left hq)
        have e2 : first (c :: r ++ b) = quoted ((c :: r).takeWhile isNameChar).length (c :: r ++ b) := e2.trans (ite_eq_left hq)
        rw [e1] at hk he ⊢
        rw [e2]
        have hkind := quoted_kind hk
        rw [hkind] at he
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.some.injEq] at hq
        have h := quoted_append (before := (c :: r).takeWhile isNameChar) (r := t) hq.1 b
        rw [hs] at h
        refine h hk fun hl hb => ?_
        have := (he hl q hb).1
        rcases hq.1 with rfl | rfl <;> simp [Piece.endsBefore] at this
      · rw [e1.trans (ite_eq_right hq), e2.trans (ite_eq_right hq)]
  have h1' : isBlank c = false := by simpa using h1
  have h2' : isNameChar c = false := by simpa using h2
  by_cases h3 : (c == '#' || ['-', '-'].isPrefixOf (c :: r)) = true
  · have h3' : (c == '#' || ['-', '-'].isPrefixOf (c :: (r ++ b))) = true := by
      simp only [Bool.or_eq_true, List.isPrefixOf_iff_prefix] at h3 ⊢
      exact h3.imp id fun h => h.trans (List.prefix_append (c :: r) b)
    have e1 : first (c :: r) = (.comment, lineAt (c :: r)) := by simp only [first, h1', h2', h3, ite_true, Bool.false_eq_true, ite_false]
    have e2 : first (c :: (r ++ b)) = (.comment, lineAt (c :: r ++ b)) := by
      simp only [first, h1', h2', h3', ite_true, Bool.false_eq_true, ite_false, List.cons_append]
    rw [e1] at he ⊢
    rw [e2]
    congr 1
    have hw := List.takeWhile_append (p := (!isBreak ·)) (xs := c :: r) (ys := b)
    obtain ⟨hw1, hw2⟩ := take_takeWhile (!isBreak ·) (c :: r)
    have hs := List.takeWhile_append_dropWhile (p := (!isBreak ·)) (l := c :: r)
    have hlen := congrArg List.length hs
    simp only [List.length_append] at hlen
    cases b with
    | nil => rw [List.append_nil]
    | cons d b =>
      have hseal : lineAt (c :: r) = (c :: r).length → (c :: r).getLast? = some '\n' := by
        intro hl
        have := (he hl d rfl).2
        have hc : c ≠ '/' := by
          rintro rfl
          simp [List.isPrefixOf] at h3
        simpa [isSealed, isOpen, hc] using this
      cases hd : (c :: r).dropWhile (!isBreak ·) with
      | nil =>
        rw [hd, List.append_nil] at hs
        have hl : lineAt (c :: r) = (c :: r).length := by simp only [lineAt, hs, List.drop_length]; rfl
        have hm : '\n' ∈ (c :: r).takeWhile (!isBreak ·) := by rw [hs]; exact List.mem_of_getLast? (hseal hl)
        have := mem_takeWhile hm
        simp [isBreak] at this
      | cons q t =>
        have hq : isBreak q = true := by simpa using head_dropWhile (p := (!isBreak ·)) (cs := c :: r) (c := q) (by rw [hd]; rfl)
        rw [hd] at hlen hs hw2
        have hl : ¬ ((c :: r).takeWhile (!isBreak ·)).length = (c :: r).length := by simp only [List.length_cons] at hlen ⊢; omega
        rw [ite_eq_right hl] at hw
        have e1 : lineAt (c :: r) = ((c :: r).takeWhile (!isBreak ·)).length + breakAt (q :: t) := by simp only [lineAt, hw2]
        have e2 : lineAt (c :: r ++ d :: b) = ((c :: r).takeWhile (!isBreak ·)).length + breakAt (q :: t ++ d :: b) := by
          simp only [lineAt, hw]
          rw [List.drop_append_of_le_length (by omega), hw2]
        rw [e1] at hseal
        rw [e1, e2]
        congr 1
        simp only [isBreak, Bool.or_eq_true, beq_iff_eq] at hq
        rcases hq with rfl | rfl
        · rfl
        · cases t with
          | cons x t => by_cases hx : x = '\n'
                        · subst hx; rfl
                        · simp [breakAt, hx]
          | nil =>
            have := hseal (by simp only [breakAt, List.length_cons, List.length_nil] at hlen ⊢; omega)
            rw [← hs] at this
            simp at this
  have h3' : (c == '#' || ['-', '-'].isPrefixOf (c :: r)) = false := Bool.eq_false_iff.2 h3
  -- Behind this point the first piece of `c :: r ++ b` is no line comment either, if one more character does not make it one.
  have hdash : r ≠ [] ∨ (∀ d, b.head? = some d → ¬ (c = '-' ∧ d = '-')) → (c == '#' || ['-', '-'].isPrefixOf (c :: (r ++ b))) = false := by
    intro h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h3' ⊢
    refine ⟨h3'.1, ?_⟩
    cases r with
    | cons x r => simpa [List.isPrefixOf] using h3'.2
    | nil =>
      cases b with
      | nil => simp [List.isPrefixOf]
      | cons d b =>
        have := (h.resolve_left (by simp)) d rfl
        simp only [List.nil_append, List.isPrefixOf, Bool.and_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        by_cases hc : '-' = c
        · right; intro hd; exact this ⟨hc.symm, hd.symm⟩
        · exact .inl hc
  by_cases h4 : ['/', '*'].isPrefixOf (c :: r) = true
  · obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 h4
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    have e1 : first ('/' :: '*' :: t) = match commentAt 2 t with
      | some n => (.comment, n)
      | none => (.broken, ('/' :: '*' :: t).length) := rfl
    have e2 : first ('/' :: ('*' :: t ++ b)) = match commentAt 2 (t ++ b) with
      | some n => (.comment, n)
      | none => (.broken, ('/' :: ('*' :: t ++ b)).length) := rfl
    rw [e1] at hk
    cases hn : commentAt 2 t with
    | none => rw [hn] at hk; exact absurd rfl hk
    | some n => rw [e1, e2, hn, commentAt_append b hn]
  have h4' : ['/', '*'].isPrefixOf (c :: r) = false := Bool.eq_false_iff.2 h4
  have hstar : r ≠ [] ∨ (∀ d, b.head? = some d → ¬ (c = '/' ∧ d = '*')) → ['/', '*'].isPrefixOf (c :: (r ++ b)) = false := by
    intro h
    cases r with
    | cons x r => simpa [List.isPrefixOf] using h4'
    | nil =>
      cases b with
      | nil => simp [List.isPrefixOf]
      | cons d b =>
        have := (h.resolve_left (by simp)) d rfl
        simp only [List.nil_append, List.isPrefixOf, Bool.and_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        by_cases hc : '/' = c
        · right; intro hd; exact this ⟨hc.symm, hd.symm⟩
        · exact .inl hc
  by_cases h5 : (c == '\'' || c == '"') = true
  · have hc : c = '\'' ∨ c = '"' := by simpa using h5
    have hD := hdash (.inr fun d _ h => by rcases hc with rfl | rfl <;> exact absurd h.1 (by decide))
    have hS := hstar (.inr fun d _ h => by rcases hc with rfl | rfl <;> exact absurd h.1 (by decide))
    have e1 : first (c :: r) = quoted 0 (c :: r) := by simp only [first, h1', h2', h3', h4', h5, ite_true, Bool.false_eq_true, ite_false]
    have e2 : first (c :: (r ++ b)) = quoted 0 (c :: (r ++ b)) := by simp only [first, h1', h2', hD, hS, h5, ite_true, Bool.false_eq_true, ite_false]
    rw [e1] at hk he ⊢
    rw [e2]
    refine quoted_append (before := []) hc b hk fun hl hb => ?_
    have := (he hl c hb).1
    rw [quoted_kind hk] at this
    rcases hc with rfl | rfl <;> simp [Piece.endsBefore] at this
  have h5' : (c == '\'' || c == '"') = false := by simpa using h5
  by_cases h6 : c = '`'
  · subst h6
    have hD := hdash (.inr fun d _ h => absurd h.1 (by decide))
    have hS := hstar (.inr fun d _ h => absurd h.1 (by decide))
    have e1 : first ('`' :: r) = match closeAt '`' false 1 r with
      | some n => (.name, n)
      | none => (.broken, ('`' :: r).length) := by simp only [first, h1', h2', h3', h4', h5', beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
    have e2 : first ('`' :: (r ++ b)) = match closeAt '`' false 1 (r ++ b) with
      | some n => (.name, n)
      | none => (.broken, ('`' :: (r ++ b)).length) := by
        simp only [first, h1', h2', hD, hS, h5', beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
    rw [e1] at hk
    cases hn : closeAt '`' false 1 r with
    | none => rw [hn] at hk; exact absurd rfl hk
    | some n => rw [e1, e2, hn, closeAt_append (by decide) b _ (Nat.le_refl _) hn]
  have h6' : (c == '`') = false := by simpa using h6
  have e1 : first (c :: r) = (.sign, 1) := by simp only [first, h1', h2', h3', h4', h5', h6', Bool.false_eq_true, ite_false]
  rw [e1] at he ⊢
  have hends : r ≠ [] ∨ ∀ d, b.head? = some d → Piece.endsBefore ⟨.sign, [c]⟩ d = true := by
    cases r with
    | cons => exact .inl (by simp)
    | nil => exact .inr fun d hd => (he rfl d hd).1
  have hD := hdash (hends.imp id fun h d hd hc => by have := h d hd; rw [hc.1, hc.2] at this; exact absurd this (by decide))
  have hS := hstar (hends.imp id fun h d hd hc => by have := h d hd; rw [hc.1, hc.2] at this; exact absurd this (by decide))
  simp only [first, h1', h2', hD, hS, h5', h6', Bool.false_eq_true, ite_false]

theorem closeAt_le {q : Char} {triple : Bool} {n m : Nat} {cs : List Char} (h : closeAt q triple n cs = some m) : m ≤ n + cs.length := by
  obtain ⟨x, y, rfl, rfl⟩ := closeAt_marks h
  simp only [List.length_append]; omega

theorem breakAt_le : ∀ cs : List Char, breakAt cs ≤ cs.length := by
  intro cs
  fun_cases breakAt cs <;> simp

theorem quoted_le {before r : List Char} {q : Char} : (quoted before.length (before ++ q :: r)).2 ≤ (before ++ q :: r).length := by
  unfold quoted
  rw [List.drop_left]
  dsimp only
  split
  · rename_i n hn
    have := closeAt_le hn
    cases ht : [q, q].isPrefixOf r with
    | true =>
      have := (List.isPrefixOf_iff_prefix.1 ht).length_le
      simp only [ht, ite_true, List.length_drop, List.length_append, List.length_cons, List.length_nil] at *; omega
    | false => simp only [ht, Bool.false_eq_true, ite_false, List.length_drop, List.length_append, List.length_cons] at *; omega
  · exact Nat.le_refl _

/-- The first piece ends inside the text. -/
theorem first_le (cs : List Char) : (first cs).2 ≤ cs.length := by
  cases cs with
  | nil => exact Nat.le_refl _
  | cons c r =>
    have hs := List.takeWhile_append_dropWhile (p := isNameChar) (l := c :: r)
    have hl := congrArg List.length hs
    simp only [List.length_append] at hl
    unfold first
    dsimp only
    split
    · simp
    split
    · split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, (take_takeWhile isNameChar (c :: r)).2] at h
        cases hd : (c :: r).dropWhile isNameChar with
        | nil => rw [hd] at h; simp at h
        | cons q t =>
          have := quoted_le (before := (c :: r).takeWhile isNameChar) (r := t) (q := q)
          rw [← hd, hs] at this
          exact this
      · dsimp only; omega
    split
    · have := breakAt_le ((c :: r).drop ((c :: r).takeWhile (!isBreak ·)).length)
      have h2 := congrArg List.length (List.takeWhile_append_dropWhile (p := (!isBreak ·)) (l := c :: r))
      simp only [List.length_append, List.length_drop] at this h2
      dsimp only [lineAt]; omega
    split
    · split
      · rename_i h _ n hn
        obtain ⟨x, y, hx, rfl, _⟩ := commentAt_marks hn
        have h1 := (List.isPrefixOf_iff_prefix.1 h).length_le
        have h2 := congrArg List.length hx
        simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil] at *; omega
      · exact Nat.le_refl _
    split
    · exact quoted_le (before := [])
    split
    · split
      · rename_i n hn
        have := closeAt_le hn
        simp only [List.length_cons]; omega
      · exact Nat.le_refl _
    · simp

theorem lexed_more : ∀ {n m : Nat} {cs : List Char}, cs.length ≤ n → cs.length ≤ m → lexed n cs = lexed m cs
  | n, m, [], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, c :: cs, h, _ => by simp at h
  | _ + 1, 0, c :: cs, _, h => by simp at h
  | n + 1, m + 1, c :: cs, h1, h2 => by
    have hp := (first_reads c cs).2
    simp only [lexed]
    rw [lexed_more (n := n) (m := m)] <;> simp only [List.length_drop, List.length_cons] at h1 h2 ⊢ <;> omega

theorem lex_cons (c : Char) (r : List Char) :
    lex (c :: r) = ⟨(first (c :: r)).1, (c :: r).take (first (c :: r)).2⟩ :: lex ((c :: r).drop (first (c :: r)).2) := by
  have hp := (first_reads c r).2
  have h : lexed (c :: r).length (c :: r) = ⟨(first (c :: r)).1, (c :: r).take (first (c :: r)).2⟩ :: lexed r.length ((c :: r).drop (first (c :: r)).2) := rfl
  rw [lex, h, lex]
  congr 1
  apply lexed_more <;> simp only [List.length_drop, List.length_cons] <;> omega

theorem lex_eq_nil {cs : List Char} (h : lex cs = []) : cs = [] := by rw [← lex_text cs, h]; rfl

/-- **Two texts one behind the other.** The pieces are those of the first and those of the second, if the first is closed and its last piece does not run on.

題名: 引用符と注釈が閉じた文字列の後に別の文字列を続けても、部分の並びは、それぞれの部分をつないだものである

変数:
* `a` — 前の文字列
* `b` — 後の文字列 -/
theorem lex_append {b : List Char} : ∀ (k : Nat) {a : List Char}, a.length ≤ k → isSealed (lex a) = true →
    (∀ p d, (lex a).getLast? = some p → b.head? = some d → p.endsBefore d = true) → lex (a ++ b) = lex a ++ lex b
  | _, [], _, _, _ => by simp [lex, lexed]
  | 0, c :: r, h, _, _ => by simp at h
  | k + 1, c :: r, h, hs, he => by
    have hp := (first_reads c r).2
    rw [lex_cons] at hs he
    have hk : (first (c :: r)).1 ≠ .broken := by
      intro hk; simp [isSealed, isOpen, hk] at hs
    have hle := first_le (c :: r)
    have hf : first (c :: r ++ b) = first (c :: r) := by
      refine first_append (by simp) hk fun hl d hd => ?_
      rw [hl, List.drop_length, List.take_length] at hs he
      exact ⟨he _ d (by simp [lex, lexed]) hd, by simpa [lex, lexed] using hs⟩
    rw [List.cons_append, lex_cons, ← List.cons_append, hf, List.take_append_of_le_length hle, List.drop_append_of_le_length hle, lex_cons c r, List.cons_append]
    congr 1
    refine lex_append k (by simp only [List.length_drop, List.length_cons] at h ⊢; omega) ?_ ?_
    · cases hd : lex ((c :: r).drop (first (c :: r)).2) with
      | nil => rfl
      | cons q ps => rw [hd] at hs; simpa [isSealed, isOpen, hk] using hs
    · intro p d hl hd
      refine he p d ?_ hd
      rw [List.getLast?_cons, hl]; rfl

theorem depth_cons (n : Nat) (p : Piece) (ps : List Piece) : depth n (p :: ps) =
    if p.is ';' then none else if p.is '(' || p.is '[' || p.is '{' then depth (n + 1) ps
    else if p.is ')' || p.is ']' || p.is '}' then (match n with
      | 0 => none
      | m + 1 => depth m ps) else depth n ps := by cases n <;> rfl

theorem depth_append : ∀ (ps qs : List Piece) (n : Nat), depth n (ps ++ qs) = (depth n ps).bind fun m => depth m qs
  | [], _, _ => rfl
  | p :: ps, qs, n => by
    rw [List.cons_append, depth_cons, depth_cons]
    split
    · rfl
    split
    · exact depth_append ps qs _
    split
    · cases n with
      | zero => rfl
      | succ m => exact depth_append ps qs m
    · exact depth_append ps qs n

theorem depth_more (k : Nat) : ∀ {ps : List Piece} {n m : Nat}, depth n ps = some m → depth (n + k) ps = some (m + k)
  | [], n, m, h => by simp only [depth, Option.some.injEq] at h ⊢; omega
  | p :: ps, n, m, h => by
    rw [depth_cons] at h ⊢
    split at h
    · cases h
    split at h
    · simp only [*]; rw [Nat.add_right_comm]; exact depth_more k h
    split at h
    · cases n with
      | zero => cases h
      | succ j => simp only [*, Bool.false_eq_true, ite_false, ite_true]; rw [Nat.add_right_comm]; exact depth_more k h
    · simp only [*, Bool.false_eq_true, ite_false]; exact depth_more k h

/-- **A text that stands alone cannot end the place it is written into.** `before` and `after` are the texts of the tool around the place.

題名: 単独で書ける文字列（`standsAlone`）を文の途中に書いても、文の部分は、前の部分、その文字列の部分、後の部分をつないだものであり、開いている括弧の数は変わらない

変数:
* `before` — 場所の前に書かれる文字の並び。引用符と注釈は閉じている
* `v` — 書き入れる文字列
* `after` — 場所の後に書かれる文字の並び -/
theorem stands_alone {before after : List Char} {v : String} (hv : standsAlone v = true) (hs : isSealed (lex before) = true)
    (hb : ∀ p d, (lex before).getLast? = some p → v.toList.head? = some d → p.endsBefore d = true)
    (ha : ∀ p d, (lex v.toList).getLast? = some p → after.head? = some d → p.endsBefore d = true) :
    lex (before ++ v.toList ++ after) = lex before ++ lex v.toList ++ lex after ∧ ∀ n, depth n (lex v.toList) = some n := by
  simp only [standsAlone, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hv
  obtain ⟨⟨⟨hne, hv⟩, hd⟩, -⟩ := hv
  refine ⟨?_, fun n => by simpa using depth_more n hd⟩
  have hn : v.toList ≠ [] := by intro h; rw [h] at hne; simp [lex, lexed, solid] at hne
  rw [List.append_assoc, lex_append _ (Nat.le_refl _) hs ?_, lex_append _ (Nat.le_refl _) hv ha, List.append_assoc]
  intro p d hp hd
  refine hb p d hp ?_
  cases h : v.toList with
  | nil => exact absurd h hn
  | cons x xs => rw [h] at hd; simpa using hd

#guard ["a)", "a) or (b", "x; select 1", "", " -- a\n", "x -- a", "x -- a\r", "'a", "/* a", "\"\"\"a\"b\"\"\") as select 2 --\""].all (!standsAlone ·)
#guard ["\"a\\x\"", "\"a\\8\"", "\"a\\400\"", "\"a\\ud800\"", "\"a\\q\"", "\"\\U00110000\"", "b'\\u0041'", "\"\"\"a\\\n\"\"\"", "`a\\q`"].all (!standsAlone ·)
#guard (lex "'\\x62\\142\\u0062\\U00000062\\\\n\\n'".toList).map (·.value?) == [some "bbbb\\n\n".toList] && standsAlone "r'\\q'"
#guard (lex "'''a\r\nb\rc\n\\r''' r'''a\r\nb\rc\n\\r''' '''\\\r\n'''".toList).filterMap (fun p => if p.kind == .text then some p.value? else none) ==
  [some "a\nb\nc\n\r".toList, some "a\nb\nc\n\\r".toList, none]
#guard ["a", "f(x)[0] -- a)\n", "x -- a\n", "x /* ; */", "'a)'", "`a)`.b", "\"\"\"a\"b)\"\"\""].all standsAlone

/-! ## Examples -/

/-- The kinds of the pieces that are no single white space character, with their text. -/
example : ((lex "a -- x\r, `b``c`# y\r\nr'\\'' /* \\*/'''it's'''\x0c/* open".toList).filter (·.kind != .blank)).map (fun p => (p.kind, String.ofList p.chars)) =
    [(.word, "a"), (.comment, "-- x\r"), (.sign, ","), (.name, "`b`"), (.name, "`c`"), (.comment, "# y\r\n"), (.text, "r'\\''"), (.comment, "/* \\*/"),
      (.text, "'''it's'''"), (.broken, "/* open")] := by decide +kernel

example : (lex "Rb'''a''b''' '' `c d`".toList).map (fun p => (String.ofList p.before, String.ofList p.body)) =
    [("Rb", "a''b"), ("", ""), ("", ""), ("", ""), ("", "c d")] := by decide +kernel

example : isOpen (lex "'a\nb'".toList) = true ∧ isOpen (lex "'''a\nb'''".toList) = false ∧ isOpen (lex "/*/".toList) = true := by decide +kernel

end Flowtract.GoogleSql.Lex
