/-!
# Flowtract.GoogleSql.Core.Builtin.Text.Regexp — the regular expressions of RE2 that Flowtract reads

BigQuery matches regular expressions with the library RE2. Two things are written here:

* `Regexp.parse?` reads a part of the syntax of RE2 (`doc/syntax.txt` of its repository). **What it reads, RE2 accepts**; about a
  pattern it does not read nothing is said, it may be valid or not. Not read, among others: `\Q…\E`, a `{` that begins no count, octal
  and long hexadecimal codes, `(?<name>…)` without the `P`, flags that are switched off (`(?-i)`), and patterns whose repetitions,
  written out, have more than `sizeLimit` places.
* `Regexp.firstMatch` finds the match RE2 finds: the first place from the left, and there the first of the choices the
  pattern prefers. It is used only for patterns that are `simple`: without flags, `\b` or Unicode classes, and without a repetition
  of something that can be empty, where libraries differ.

A pattern and a text are lists of characters. RE2 reads a BYTES value as Latin-1, so there a byte is the character with its number.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 文字の集まりの部品。文字コードの範囲（両端を含む）の並び。`negated` なら、そのどれにも入らない文字。 -/
structure CharItem where
  negated : Bool
  ranges : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- 意味: 正規表現。
* `empty` — 何も読まずに合う。`set` — 1 文字。部品のどれかに入る文字、`negated` なら、どれにも入らない文字。
* `start`、`stop` — 文字列の先頭と末尾。`seq` — 続き。`alt` — どちらか。左を先に試す。
* `rep` — 繰り返し。`atLeast` 回以上、`atMost` 回以下（「なし」なら限りなし）。`greedy` なら、多い回数から試す。
* `group` — 番号の付いた括弧。
* `opaque` — RE2 は受け付けるが、何に合うかを定めていない部分。数は、繰り返しの大きさの見積もり。 -/
inductive Regexp where
  | empty
  | set (negated : Bool) (items : List CharItem)
  | start
  | stop
  | opaque (size : Nat)
  | seq (a b : Regexp)
  | alt (a b : Regexp)
  | rep (a : Regexp) (atLeast : Nat) (atMost : Option Nat) (greedy : Bool)
  | group (number : Nat) (a : Regexp)
  deriving Repr

namespace Regexp

/-! ## Reading a pattern -/

/-- A part of a pattern: something that can be repeated or not, a repetition, or a sign of the structure. -/
inductive Token where
  | one (r : Regexp) (repeatable : Bool)
  | rep (atLeast : Nat) (atMost : Option Nat) (greedy : Bool)
  | bar
  | openGroup (capturing : Bool)
  /-- `(?P<name>`: a capturing group. -/
  | openNamed (name : List Char)
  /-- `(?i:` and the like: a group without a number. -/
  | openFlags
  | closeGroup

def digits : List (Nat × Nat) := [(48, 57)]
def spaces : List (Nat × Nat) := [(9, 10), (12, 13), (32, 32)]
def wordChars : List (Nat × Nat) := [(48, 57), (65, 90), (95, 95), (97, 122)]

/-- `\d`, `\s`, `\w` and their negations. -/
def perlClass : Char → Option CharItem
  | 'd' => some ⟨false, digits⟩
  | 'D' => some ⟨true, digits⟩
  | 's' => some ⟨false, spaces⟩
  | 'S' => some ⟨true, spaces⟩
  | 'w' => some ⟨false, wordChars⟩
  | 'W' => some ⟨true, wordChars⟩
  | _ => none

/-- The classes `[:name:]`. -/
def namedClass (name : String) : Option (List (Nat × Nat)) :=
  [("alnum", [(48, 57), (65, 90), (97, 122)]), ("alpha", [(65, 90), (97, 122)]), ("ascii", [(0, 127)]), ("blank", [(9, 9), (32, 32)]),
   ("cntrl", [(0, 31), (127, 127)]), ("digit", digits), ("graph", [(33, 126)]), ("lower", [(97, 122)]), ("print", [(32, 126)]),
   ("punct", [(33, 47), (58, 64), (91, 96), (123, 126)]), ("space", [(9, 13), (32, 32)]), ("upper", [(65, 90)]), ("word", wordChars),
   ("xdigit", [(48, 57), (65, 70), (97, 102)])].lookup name

/-- Names `\p{…}` takes that are read here: categories of Unicode and a few scripts. -/
def unicodeNames : List String :=
  ["C", "Cc", "Cf", "Co", "L", "Ll", "Lm", "Lo", "Lt", "Lu", "M", "Mc", "Me", "Mn", "N", "Nd", "Nl", "No", "P", "Pc", "Pd", "Pe", "Pf",
   "Pi", "Po", "Ps", "S", "Sc", "Sk", "Sm", "So", "Z", "Zl", "Zp", "Zs", "Latin", "Greek", "Cyrillic", "Han", "Hiragana", "Katakana",
   "Hangul", "Arabic", "Hebrew", "Thai"]

def isAlnum (c : Char) : Bool := (48 ≤ c.toNat && c.toNat ≤ 57) || (65 ≤ c.toNat && c.toNat ≤ 90) || (97 ≤ c.toNat && c.toNat ≤ 122)

def hexValue (c : Char) : Option Nat := "0123456789abcdef".toList.idxOf? c.toLower

/-- One character written after a backslash, and the rest: a control character, `\xHH`, or any ASCII character that is no letter and
no digit. -/
def escaped : List Char → Option (Nat × List Char)
  | 'n' :: s => some (10, s)
  | 'r' :: s => some (13, s)
  | 't' :: s => some (9, s)
  | 'a' :: s => some (7, s)
  | 'f' :: s => some (12, s)
  | 'v' :: s => some (11, s)
  | 'x' :: a :: b :: s => match hexValue a, hexValue b with
    | some a, some b => some (16 * a + b, s)
    | _, _ => none
  | c :: s => if c.toNat < 128 && !isAlnum c then some (c.toNat, s) else none
  | [] => none

/-- The rest after `\p`: the letter or the name in braces. -/
def afterUnicodeName (s : List Char) : Option (List Char) :=
  match s with
  | '{' :: s =>
    let name := s.takeWhile (· ≠ '}')
    if String.ofList name ∈ unicodeNames then
      match s.dropWhile (· ≠ '}') with
      | '}' :: rest => some rest
      | _ => none
    else none
  | c :: s => if String.ofList [c] ∈ unicodeNames then some s else none
  | [] => none

/-- One character of a class, written as itself or with a backslash. -/
def classChar : List Char → Option (Nat × List Char)
  | '\\' :: s => escaped s
  | c :: s => some (c.toNat, s)
  | [] => none

/-- What a character class has in it. -/
inductive ClassPart where
  | item (i : CharItem)
  | unicode

/-- One part of a character class: `[:name:]`, a class with a backslash, a character or a range. -/
def classPart (s : List Char) : Option (ClassPart × List Char) :=
  match s with
  | '[' :: ':' :: s =>
    match namedClass (String.ofList (s.takeWhile (· ≠ ':'))), s.dropWhile (· ≠ ':') with
    | some rs, ':' :: ']' :: rest => some (.item ⟨false, rs⟩, rest)
    | _, _ => none
  | '\\' :: 'p' :: s => (afterUnicodeName s).map (.unicode, ·)
  | '\\' :: 'P' :: s => (afterUnicodeName s).map (.unicode, ·)
  | _ =>
    match s with
    | '\\' :: c :: rest => match perlClass c with
      | some i => some (.item i, rest)
      | none => range s
    | _ => range s
where
  /-- A character, or two with `-` between them. A `-` before `]` is a character. -/
  range (s : List Char) : Option (ClassPart × List Char) :=
    match classChar s with
    | none => none
    | some (lo, '-' :: ']' :: rest) => some (.item ⟨false, [(lo, lo)]⟩, '-' :: ']' :: rest)
    | some (lo, '-' :: rest) => match classChar rest with
      | some (hi, rest) => if lo ≤ hi then some (.item ⟨false, [(lo, hi)]⟩, rest) else none
      | none => none
    | some (lo, rest) => some (.item ⟨false, [(lo, lo)]⟩, rest)

/-- The parts of a class up to its `]`. The number bounds the steps. -/
def classParts : Nat → List Char → Option (List ClassPart × List Char)
  | 0, _ => none
  | _ + 1, ']' :: s => some ([], s)
  | n + 1, s => match classPart s with
    | none => none
    | some (p, s) => match classParts n s with
      | none => none
      | some (ps, s) => some (p :: ps, s)

/-- A character class, from after its `[`. A class that begins with `]` is not read. -/
def charClass (s : List Char) : Option (Regexp × List Char) :=
  let (negated, s) := match s with | '^' :: s => (true, s) | s => (false, s)
  match classParts (s.length + 1) s with
  | some (p :: ps, rest) =>
    let items := (p :: ps).filterMap fun | .item i => some i | .unicode => none
    if items.length = ps.length + 1 then some (.set negated items, rest)
    else some (.opaque ((p :: ps).map fun | .item i => i.ranges.length + 1 | .unicode => 100).sum, rest)
  | _ => none

/-- A number of a repetition. With a 0 before another digit it is none for RE2, which then takes the braces for ordinary characters;
such a pattern is not read here. -/
def number? (s : List Char) : Option Nat :=
  if s ≠ [] ∧ s.length ≤ 4 ∧ s.all (fun c => 48 ≤ c.toNat && c.toNat ≤ 57) ∧ (s.length = 1 ∨ s.head? ≠ some '0') then
    some (s.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
  else none

/-- `n`, `n,` or `n,m` between braces; no number is above 1000. -/
def counts (s : List Char) : Option (Nat × Option Nat) :=
  let r := match s.dropWhile (· ≠ ',') with
    | [] => (number? s).map fun n => (n, some n)
    | [_] => (number? (s.takeWhile (· ≠ ','))).map fun n => (n, none)
    | _ :: m => match number? (s.takeWhile (· ≠ ',')), number? m with
      | some n, some m => if n ≤ m then some (n, some m) else none
      | _, _ => none
  r.filter fun (n, m) => n ≤ 1000 && m.all (· ≤ 1000)

/-- A repetition; a `?` behind it makes it prefer fewer. -/
def repetition (atLeast : Nat) (atMost : Option Nat) : List Char → Token × List Char
  | '?' :: s => (.rep atLeast atMost false, s)
  | s => (.rep atLeast atMost true, s)

/-- The next part of a pattern. -/
def token : List Char → Option (Token × List Char)
  | [] => none
  | '.' :: s => some (.one (.set true [⟨false, [(10, 10)]⟩]) true, s)
  | '^' :: s => some (.one .start false, s)
  | '$' :: s => some (.one .stop false, s)
  | '|' :: s => some (.bar, s)
  | ')' :: s => some (.closeGroup, s)
  | '(' :: '?' :: ':' :: s => some (.openGroup false, s)
  | '(' :: '?' :: s =>
    match s with
    | 'P' :: '<' :: s =>
      let name := s.takeWhile (· ≠ '>')
      match s.drop name.length with
      | _ :: rest => if name ≠ [] ∧ name.all (fun c => isAlnum c || c = '_') then some (.openNamed name, rest) else none
      | [] => none
    | _ =>
      let flags := s.takeWhile fun c => "imsU".toList.contains c
      match s.drop flags.length with
      | ')' :: rest => if flags ≠ [] then some (.one (.opaque 1) false, rest) else none
      | ':' :: rest => if flags ≠ [] then some (.openFlags, rest) else none
      | _ => none
  | '(' :: s => some (.openGroup true, s)
  | '*' :: s => some (repetition 0 none s)
  | '+' :: s => some (repetition 1 none s)
  | '?' :: s => some (repetition 0 (some 1) s)
  | '{' :: s => match counts (s.takeWhile (· ≠ '}')), s.dropWhile (· ≠ '}') with
    | some (n, m), _ :: rest => some (repetition n m rest)
    | _, _ => none
  | '[' :: s => (charClass s).map fun (r, s) => (.one r true, s)
  | ']' :: _ => none
  | '\\' :: 'b' :: s => some (.one (.opaque 1) false, s)
  | '\\' :: 'B' :: s => some (.one (.opaque 1) false, s)
  | '\\' :: 'A' :: s => some (.one .start false, s)
  | '\\' :: 'z' :: s => some (.one .stop false, s)
  | '\\' :: 'p' :: s => (afterUnicodeName s).map (.one (.opaque 100) true, ·)
  | '\\' :: 'P' :: s => (afterUnicodeName s).map (.one (.opaque 100) true, ·)
  | '\\' :: s => match s with
    | [] => none
    | c :: rest => match perlClass c with
      | some i => some (.one (.set false [i]) true, rest)
      | none => (escaped s).map fun (c, s) => (.one (.set false [⟨false, [(c, c)]⟩]) true, s)
  | c :: s => some (.one (.set false [⟨false, [(c.toNat, c.toNat)]⟩]) true, s)

/-- All parts. The number bounds the steps. -/
def tokens : Nat → List Char → Option (List Token)
  | _, [] => some []
  | 0, _ => none
  | n + 1, s => match token s with
    | none => none
    | some (t, s) => (tokens n s).map (t :: ·)

/-- An open group while the parts are put together: its number if it has one, the alternatives before the last `|`, and the
sequence since, in reverse, each part with whether a repetition can follow it. -/
structure Level where
  number : Option Nat
  before : Option Regexp := none
  parts : List (Regexp × Bool) := []

/-- What the level stands for: its alternatives in their order. -/
def Level.close (l : Level) : Regexp :=
  let last := match l.parts with
    | [] => .empty
    | (p, _) :: ps => ps.foldl (fun r p => .seq p.1 r) p
  match l.before with
  | none => last
  | some r => .alt r last

/-- Puts the parts together. `count` is the number of capturing groups so far; the first level is the innermost open group. -/
def build (count : Nat) (level : Level) (outer : List Level) : List Token → Option (Regexp × Nat)
  | [] => if outer.isEmpty then some (level.close, count) else none
  | .one r b :: ts => build count { level with parts := (r, b) :: level.parts } outer ts
  | .rep n m g :: ts => match level.parts with
    | (r, true) :: ps => build count { level with parts := (.rep r n m g, false) :: ps } outer ts
    | _ => none
  | .bar :: ts => build count { level with before := some level.close, parts := [] } outer ts
  | .openGroup true :: ts => build (count + 1) { number := some (count + 1) } (level :: outer) ts
  | .openGroup false :: ts => build count { number := none } (level :: outer) ts
  | .openNamed _ :: ts => build (count + 1) { number := some (count + 1) } (level :: outer) ts
  -- what the flags change is left open, by a part that nothing is said about
  | .openFlags :: ts => build count { number := none, parts := [(.opaque 1, false)] } (level :: outer) ts
  | .closeGroup :: ts => match outer with
    | [] => none
    | up :: outer =>
      let r := match level.number with
        | some n => .group n level.close
        | none => level.close
      build count { up with parts := (r, true) :: up.parts } outer ts

/-- How many places the pattern has when its repetitions are written out (`x{n,}` is `n` times `x`, the last one repeated). A
Unicode class counts as 100, for its many ranges. -/
def size : Regexp → Nat
  | .empty | .start | .stop => 1
  | .set _ items => 1 + (items.map (·.ranges.length)).sum
  | .opaque n => n
  | .seq a b | .alt a b => a.size + b.size
  | .rep a n m _ => a.size * max 1 (m.getD n)
  | .group _ a => a.size + 1

/-- RE2 refuses a pattern with repetitions of more than 1000 in all, and one that needs too much memory. With 1000 places both
bounds are far away. -/
def sizeLimit : Nat := 1000

/-- Whether every name of a group is given once. A pattern that gives one twice is not read. -/
def namedOnce : List Token → Bool
  | [] => true
  | .openNamed n :: ts => !(ts.any fun | .openNamed m => m = n | _ => false) && namedOnce ts
  | _ :: ts => namedOnce ts

/-- 意味: 正規表現の文字列を読んだもの。式と、番号の付いた括弧の数。読めたパターンは、RE2 が受け付ける。読めなければ「なし」で、そのパターンが正しいかどうか
については何も言わない。 -/
def parse? (s : List Char) : Option (Regexp × Nat) :=
  match tokens s.length s with
  | none => none
  | some ts => if namedOnce ts then (build 0 { number := none } [] ts).filter fun r => r.1.size ≤ sizeLimit else none

/-! ## Matching -/

/-- 意味: 文字列のどこまで読んだか。読んだ文字の数、残りの文字、番号の付いた括弧が最後に合ったところ（番号、始まり、終わり）。 -/
structure Place where
  pos : Nat
  rest : List Char
  groups : List (Nat × Nat × Nat) := []

def CharItem.has (i : CharItem) (c : Nat) : Bool := i.negated != i.ranges.any fun (a, b) => a ≤ c && c ≤ b

/-- `f` exactly `n` times, one after the other. -/
def times {α : Type} (f : α → List α) : Nat → α → List α
  | 0, p => [p]
  | n + 1, p => (f p).flatMap (times f n)

/-- `f` up to `n` times, the preferred number first. -/
def upTo {α : Type} (f : α → List α) (greedy : Bool) : Nat → α → List α
  | 0, p => [p]
  | n + 1, p => if greedy then (f p).flatMap (upTo f greedy n) ++ [p] else p :: (f p).flatMap (upTo f greedy n)

/-- 意味: ある場所から式に合わせて読み進んだときの、行き着く場所のすべて。式が優先する順に並べる。 -/
def run : Regexp → Place → List Place
  | .empty, p => [p]
  | .set neg items, p => match p.rest with
    | c :: s => if neg != items.any (CharItem.has · c.toNat) then [{ p with pos := p.pos + 1, rest := s }] else []
    | [] => []
  | .start, p => if p.pos = 0 then [p] else []
  | .stop, p => if p.rest = [] then [p] else []
  | .opaque _, _ => []
  | .seq a b, p => (a.run p).flatMap b.run
  | .alt a b, p => a.run p ++ b.run p
  | .rep a n m g, p => (times a.run n p).flatMap fun q => upTo a.run g (match m with | some m => m - n | none => q.rest.length) q
  | .group k a, p => (a.run p).map fun q => { q with groups := (k, p.pos, q.pos) :: q.groups }

/-- 意味: 何も読まずに合うことがありうる式。 -/
def canBeEmpty : Regexp → Bool
  | .set .. => false
  | .seq a b => a.canBeEmpty && b.canBeEmpty
  | .alt a b => a.canBeEmpty || b.canBeEmpty
  | .rep a n _ _ => n = 0 || a.canBeEmpty
  | .group _ a => a.canBeEmpty
  | _ => true

/-- 意味: 何に合うかを、ここで定めている式。定めていない部分が無く、何も読まずに合いうるものの繰り返しも無いもの。 -/
def simple : Regexp → Bool
  | .opaque _ => false
  | .seq a b | .alt a b => a.simple && b.simple
  | .rep a _ _ _ => a.simple && !a.canBeEmpty
  | .group _ a => a.simple
  | _ => true

/-- 意味: 式が、文字列の先頭を指す部分を持つこと。 -/
def usesStart : Regexp → Bool
  | .start => true
  | .seq a b | .alt a b => a.usesStart || b.usesStart
  | .rep a _ _ _ | .group _ a => a.usesStart
  | _ => false

/-- 意味: 1 つの一致。始まりと終わり（読んだ文字の数で表す）と、括弧の合ったところ。 -/
structure Match where
  start : Nat
  stop : Nat
  groups : List (Nat × Nat × Nat)

/-- 意味: 位置 `pos` から後ろの `s` の中で、いちばん左の一致。同じ場所から始まるものの中では、式が優先するもの。 -/
def firstMatch (r : Regexp) (pos : Nat) (s : List Char) : Option Match :=
  match r.run { pos := pos, rest := s } with
  | p :: _ => some ⟨pos, p.pos, p.groups⟩
  | [] => match s with
    | [] => none
    | _ :: s => firstMatch r (pos + 1) s

/-- 意味: 位置 `pos` から後ろの一致を、左から重ならないように順に並べたもの。空の一致があるパターンについては定めず、「なし」になる。最初の数は、手順の数の限り。 -/
def allMatches (r : Regexp) : Nat → Nat → List Char → Option (List Match)
  | 0, _, _ => none
  | n + 1, pos, s => match r.firstMatch pos s with
    | none => some []
    | some m =>
      if m.stop = m.start then none
      else if m.stop = pos + s.length then some [m]
      else (allMatches r n m.stop (s.drop (m.stop - pos))).map (m :: ·)

/-- The text between two places. -/
def between (s : List Char) (a b : Nat) : List Char := (s.drop a).take (b - a)

/-- 意味: 一致のうち、番号 `k` の括弧の合ったところ。0 は一致の全体。その括弧が使われなければ「なし」。 -/
def Match.span (m : Match) (k : Nat) : Option (Nat × Nat) := if k = 0 then some (m.start, m.stop) else m.groups.lookup k

-- Read, or not: the second list has patterns RE2 refuses, and some it accepts.
example : ["", "a|", "(a)|b", "^[a-zA-Z0-9_.+-]+@[a-zA-Z0-9-]+\\.([a-zA-Z0-9-.]+$)", "^([\\p{L}\\x27-]+)\\s+([\\p{L}\\x27-]+)$", "(?i)abc", "a{2,}?",
    "\\bfoo\\b", "[^[:space:]]{1,64}", "(?:a*)*", "[a\\]]", "[-a]", "`(.+?)`", "()"].all (fun s => (parse? s.toList).isSome) = true := by decide
example : ["(", ")", "(a", "a)", "[a-z", "[z-a]", "*a", "a**", "a+*", "a{2,1}", "x{1001}", "(((x{7}){11}){13})", "\\", "\\q", "[a-\\d]", "(?=a)",
    "(?P<name", "[[:foo:]]", "\\p{Foo}", "]", "a{,2}", "a{02}", "a{1,02}", "\\1", "|*", "(*a)", "(?)"].all (fun s => (parse? s.toList).isNone) = true := by decide

end Regexp

end Flowtract.GoogleSql.Core
