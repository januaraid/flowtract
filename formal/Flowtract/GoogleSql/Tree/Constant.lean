import Flowtract.GoogleSql.Lex
import Flowtract.GoogleSql.Tree.Marks
import Flowtract.GoogleSql.Core.Builtin.Time.Format

/-!
# Flowtract.GoogleSql.Tree.Constant — which written constants are accepted

The analyzer computes casts of constants while it reads a statement, and an array or a struct of such casts arrives as one
constant. What it computes is what is trusted of the analyzer anyway, with one known exception: a time of day in a named time
zone. The time zone data of the module differ from those of BigQuery for some names (a name that only the host knows, the
zone `Factory`, the years before 1970 of some places), and rules of years to come change. Nothing in the answer tells such a constant from any other.

So the text a constant is written with is looked at. The request asks for the place of every node in the statement.

* A text in which no date or time occurs, neither as the type of the constant nor as a type that it names, is accepted.
* In every other text, each quoted string has to be harmless (`harmless`): it names no time zone other than UTC (the words in it are `T`, `Z`, `UTC`, a
  last `Etc/UTC` and the words of a range), or Asia/Tokyo in a year from 1952 on, or it is a date with or without a time and a time zone for which
  the model has rules at that time (`Core.namedText`, `Core.zoneOf`), or it does not begin like a date at all. The edition of the data in the module is one
  of those of which the rules were taken because they agree (`Core.zoneRows`).

`constants_ok`: if there is no reason to refuse, every constant of the answer, at any depth, is written so (or has no text
and either a type without dates and times, or no type written and the value NULL).

The analyzer adds a NULL without a place where a CASE has no ELSE. No date was computed for it. A NULL that a failed SAFE_CAST left always has an explicit type,
which every later conversion keeps (`resolver_expr.cc`, `function_resolver.cc`: `ConvertLiteralToType`), so it stays refused.

A constant that a set operation widens is written twice into the answer: the converted one with the place, the first one without. Where a place
is missing, every text counts that a conversion of the statement can have made it from (`castTexts`): the casts, the constants written with a type and the typed constructors of the syntax tree
that reach a written value without a function or a column between (`Tree.conversions`). A constant that the analyzer computes comes from such a node, because it computes conversions only, no calls. What else the
statement says does not count, a cast of a column or a time zone in a function among it.

The place of a constant does not show the casts of a STRUCT around it. A STRUCT with a field that is no constant is cast field by field, and a field that is
a constant keeps the place of its own text through all these casts. `CAST(CAST(STRUCT('2026-01-01 Factory', id) AS STRUCT<a TIMESTAMP, b INT64>) AS
STRUCT<a STRING, b INT64>)` holds a STRING with the place of `'2026-01-01 Factory'`. A type on such a way is always written as a STRUCT type. So each conversion
around a constant with an explicit type inside `STRUCT(…)` that names a STRUCT type is looked at as a whole (`aroundTexts`, `struct_constants_ok`).

Trusted: that the place the analyzer states is the place of the constant, and that its text shows every conversion but those of a STRUCT around it; that
a conversion of a constant that is not to be seen in its type nor in its text names a STRUCT type and stands around it; that a NULL without an explicit type is no result of a cast; that a constant without a place and with an explicit type comes from a
conversion of the statement; that a string that does not begin with a digit, a sign, a bracket or a blank is no date and no time in any cast; that a string that
begins with digits is a time with a zone only if they are four or five and a hyphen follows; that the place of a constant computed from a cast covers the cast. A cast with
FORMAT may fill in the year and the month of the moment at which the analyzer runs. The analyzer does not compute one (`function_resolver.cc`: a cast is computed only without a
format), and a constant whose text has the word FORMAT is refused all the same.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-! ## The words of a text -/

/-- 意味: 定数の文字列を区切ったもの 1 つ。引用符の中身、語（大文字にしたもの。逆引用符の中の名前も）、それ以外の 1 文字。空白と注釈は
残さない。 -/
inductive Token where
  | quoted (body : List Char)
  | word (w : String)
  | sign (c : Char)
  deriving DecidableEq, Repr

/-- 意味: 部分（`Lex.lex`）1 つを、定数の字句として見たもの。空白、注釈、閉じていない部分では「なし」。 -/
def token? (p : Lex.Piece) : Option Token :=
  match p.kind with
  | .text => some (.quoted p.body)
  | .name => some (.word (String.ofList (p.body.map Char.toUpper)))
  | .word => some (.word (String.ofList (p.chars.map Char.toUpper)))
  | .sign => p.chars.head?.map .sign
  | .blank | .comment | .broken => none

/-- 意味: 文字列にある字句の並び。閉じていない引用符か注釈から後ろは、入らない。 -/
def tokensSeen (s : List Char) : List Token := (Lex.lex s).filterMap token?

/-- 意味: 文字列を区切ったもの。引用符か注釈が閉じていないか、逆引用符の中に `\` があれば「なし」。 -/
def tokens (s : List Char) : Option (List Token) :=
  let ps := Lex.lex s
  if ps.any fun p => p.kind == .broken || p.kind == .name && p.chars.contains '\\' then none else some (ps.filterMap token?)

/-- 題名: 空白と注釈のほかには、区切った文字列のどの部分も、検査から漏れない

変数:
* `s` — 文字列
* `ts` — 検査が見る字句の並び
* `p` — 文字列の部分 -/
theorem tokens_all {s : List Char} {ts : List Token} (h : tokens s = some ts) :
    ∀ p ∈ Lex.lex s, p.isGap = true ∨ ∃ t ∈ ts, token? p = some t := by
  intro p hp
  unfold tokens at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hn
    cases h
    have hb : p.kind ≠ .broken := fun e => hn (List.any_eq_true.2 ⟨p, hp, by simp [e]⟩)
    have hs : p.kind = .sign → ∃ c, p.chars = [c] := fun e => by
      have := (Lex.lex_cut s).reads p hp
      rw [e] at this
      obtain ⟨_, c, hc, _⟩ := this
      exact ⟨c, hc⟩
    cases ht : token? p with
    | some t => exact .inr ⟨t, List.mem_filterMap.2 ⟨p, hp, ht⟩, rfl⟩
    | none =>
      left
      unfold token? at ht
      split at ht <;> simp_all [Lex.Piece.isGap]

/-- 意味: 続けて書かれた引用符の中身を、つないで 1 つにする。GoogleSQL では、続けて書いた文字列は 1 つの文字列である。

例: `'2020-01-01 00:00:00 ' 'Asia/Tokyo'` は、`'2020-01-01 00:00:00 Asia/Tokyo'` と同じ。 -/
def joinedQuotes : List Token → List Token
  | [] => []
  | t :: ts => match t, joinedQuotes ts with
    | .quoted a, .quoted b :: rest => .quoted (a ++ b) :: rest
    | t, rest => t :: rest

/-- 意味: 文字列を区切ったもの。続けて書いた引用符は、つないで 1 つとみる。 -/
def textTokens (s : List Char) : Option (List Token) := (tokens s).map joinedQuotes

/-! ## What is accepted -/

/-- A cast reads a date from the first character on: four or five digits and a hyphen. A backslash may stand for any of them.

意味: 数字で始まる文字列が、日付の始まり方をしているか、エスケープのためにそうでないと言えないこと。 -/
def dateLike (body : List Char) : Bool :=
  let n := (body.takeWhile Char.isDigit).length
  match body.dropWhile Char.isDigit with
  | '-' :: _ => n == 4 || n == 5
  | '\\' :: _ => true
  | _ => false

/-- The words among the characters, in capitals. -/
def lettersOf : (fuel : Nat) → List Char → List String
  | 0, _ => []
  | _, [] => []
  | fuel + 1, c :: s =>
    if c.isAlpha then String.ofList (((c :: s).takeWhile Char.isAlpha).map Char.toUpper) :: lettersOf fuel (s.dropWhile Char.isAlpha)
    else lettersOf fuel s

/-- 意味: 文字列の終わりに、UTC の別名 `Etc/UTC` があれば、それを除いたもの。 -/
def withoutEtc (body : List Char) : List Char :=
  if [' ', 'E', 't', 'c', '/', 'U', 'T', 'C'].isSuffixOf body then body.take (body.length - 8) else body

/-- 意味: 文字列が、1952 年以後の年で始まり、終わりに ` Asia/Tokyo` があれば、それを除いたもの。1952 年からは、東京の時刻は、いつも UTC より 9 時間
進んでいるので、時間帯のデータの版によらない。 -/
def withoutTokyo (body : List Char) : List Char :=
  if [' ', 'A', 's', 'i', 'a', '/', 'T', 'o', 'k', 'y', 'o'].isSuffixOf body && (body.takeWhile Char.isDigit).length == 4 &&
    decide (1952 ≤ (body.takeWhile Char.isDigit).foldl (fun n c => n * 10 + (c.toNat - 48)) 0) then body.take (body.length - 11) else body

/-- 意味: 文字列の終わりから、時刻との差が確かな時間帯の名前（`withoutEtc`、`withoutTokyo`）を 1 つ除いたもの。 -/
def withoutZone (body : List Char) : List Char := if withoutEtc body = body then withoutTokyo body else withoutEtc body

/-- 意味: 文字列が、日付（と時刻）に時間帯の名前を続けたもので、その時刻の UTC との差がモデルの規則（`Core.zoneOf`）で決まること。 -/
def zoneSettled (body : List Char) : Bool :=
  (Core.namedText (String.ofList body)).any fun x => ((Core.zoneOf x.2).bind (·.toUtc x.1)).isSome

/-- 意味: 文字列の中身が、時刻の決まらない日時ではありえないこと。次のどれかである。

* UTC と、1952 年以後の `Asia/Tokyo` のほかの時間帯を名指さない。終わりのその名前を除いて、使われている文字が、数字、日時の区切り、`T`、`Z`、`UTC`、範囲の端を表す語だけである
* 時間帯の名前があり、その時刻の UTC との差が決まっている（`zoneSettled`）
* 日付の始まり方をしていない -/
def harmless (body : List Char) : Bool :=
  ((withoutZone body).all (fun c => c.isDigit || c.isAlpha || c ∈ [' ', '-', ':', '.', '+', ',', '[', ']', '(', ')']) &&
    (lettersOf body.length (withoutZone body)).all (· ∈ ["T", "Z", "UTC", "UNBOUNDED", "NULL"])) || zoneSettled body ||
  (match body with
    | [] => true
    | c :: _ => if c.isDigit then !dateLike body else !(c.isWhitespace || c ∈ ['-', '+', '[', '(', '\\', '\'', '"']))

/-- The types whose values are dates and times, as they are named in a statement; `ZONE` is a word of `AT TIME ZONE`. -/
def timeWords : List String := ["DATE", "TIME", "DATETIME", "TIMESTAMP", "RANGE", "ZONE"]

/-- **How a constant that is accepted is written.** `dated`: a date or a time occurs in its type.

意味: 受け入れる定数の書き方。`FORMAT` の語は無い（書式を指定した CAST は、足りない年と月を、解析した時点から補うことがあるため）。続けて書いた文字列は、つないだもので調べる。日付も時刻も出てこないなら、どの書き方でもよい。日付か時刻が、定数の型（`dated`）か、書かれた型の名前に
出てくるなら、引用符の中身はどれも、時刻の決まらない日時ではありえないもの（`harmless`）で、`AT TIME ZONE` は無い。構文として正しいことは、
解析器が確かめている。 -/
def ConstantText (dated : Bool) (s : List Char) : Prop :=
  ∃ ts, textTokens s = some ts ∧ .word "FORMAT" ∉ ts ∧ ((dated = true ∨ ∃ w ∈ timeWords, .word w ∈ ts) →
    .word "ZONE" ∉ ts ∧ ∀ b, .quoted b ∈ ts → harmless b = true)

/-- 意味: 文字列の全体が、受け入れる書き方か。 -/
def isWritten (dated : Bool) (t : String) : Bool := match textTokens t.toList with
  | none => false
  | some ts => (!(dated || ts.any fun | .word w => w ∈ timeWords | _ => false) ||
      ts.all fun
        | .word w => w ≠ "ZONE"
        | .quoted b => harmless b
        | .sign _ => true) && !ts.contains (.word "FORMAT")

/-- 題名: 定数の書き方の検査に通った文字列は、受け入れる書き方の定数である -/
theorem isWritten_sound {dated : Bool} {t : String} (h : isWritten dated t = true) : ConstantText dated t.toList := by
  unfold isWritten at h
  split at h
  · cases h
  · rename_i ts ht
    obtain ⟨h, hf⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨ts, ht, by simpa using hf, fun hd => ?_⟩
    · have hd : (dated || ts.any fun | .word w => decide (w ∈ timeWords) | _ => false) = true := by
        rcases hd with hd | ⟨w, hw, hm⟩
        · simp [hd]
        · rw [Bool.or_eq_true]; exact .inr (List.any_eq_true.2 ⟨_, hm, by simpa using hw⟩)
      rw [hd] at h
      have h : ∀ x ∈ ts, _ := List.all_eq_true.1 (by simpa using h)
      exact ⟨fun hz => by simpa using h _ hz, fun b hb => h _ hb⟩

/-- 題名: 定数の書き方の検査は、受け入れる書き方の文字列を、断らない

変数:
* `dated` — 定数の型に、日付か時刻が入ること
* `t` — 文字列 -/
theorem isWritten_complete {dated : Bool} {t : String} (h : ConstantText dated t.toList) : isWritten dated t = true := by
  obtain ⟨ts, ht, hf, hh⟩ := h
  unfold isWritten
  rw [ht]
  refine Bool.and_eq_true_iff.2 ⟨?_, by simpa using hf⟩
  cases hd : (dated || ts.any fun | .word w => decide (w ∈ timeWords) | _ => false) with
  | false => rfl
  | true =>
    have hd : dated = true ∨ ∃ w ∈ timeWords, Token.word w ∈ ts := by
      rcases Bool.or_eq_true_iff.1 hd with hd | hd
      · exact .inl hd
      · obtain ⟨x, hx, hw⟩ := List.any_eq_true.1 hd
        cases x with
        | word w => exact .inr ⟨w, by simpa using hw, hx⟩
        | _ => cases hw
    obtain ⟨hz, hb⟩ := hh hd
    refine Bool.or_eq_true_iff.2 (.inr (List.all_eq_true.2 fun x hx => ?_))
    cases x with
    | word w => exact decide_eq_true fun e => hz (e ▸ hx)
    | quoted b => exact hb b hx
    | sign _ => rfl

theorem isWritten_iff {dated : Bool} {t : String} : isWritten dated t = true ↔ ConstantText dated t.toList := ⟨isWritten_sound, isWritten_complete⟩

/-! ## The constants of an answer -/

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

mutual
/-- The names of the enum values in a message, at any depth. -/
def enumsIn : Msg → List String
  | .mk _ fs => enumsInF fs
def enumsInF : List (String × List Val) → List String
  | [] => []
  | (_, vs) :: rest => enumsInV vs ++ enumsInF rest
def enumsInV : List Val → List String
  | [] => []
  | .enum e :: vs => e :: enumsInV vs
  | .msg m :: vs => enumsIn m ++ enumsInV vs
  | _ :: vs => enumsInV vs
end

/-- 意味: 型（`TypeProto`）のどの深さにも、日付、時刻、その範囲の型が無いこと。 -/
def undated (t : Msg) : Bool :=
  (enumsIn t).all (· ∉ ["TYPE_DATE", "TYPE_TIME", "TYPE_DATETIME", "TYPE_TIMESTAMP", "TYPE_TIMESTAMP_PICOS", "TYPE_RANGE"])

/-- The type of a constant. -/
def undatedLiteral (l : Msg) : Bool := match (oneMsg l "value").bind (oneMsg · "type") with
  | some t => undated t
  | none => false

/-- 意味: 定数（`ResolvedLiteralProto`）の値が NULL であること。答えでは、値の入る項目が一つも無い。 -/
def nullLiteral (l : Msg) : Bool := match (oneMsg l "value").bind (oneMsg · "value") with
  | some (.mk _ fs) => fs.isEmpty
  | none => false

/-- A cast of a constant that the analyzer computed leaves no place where the constant is; which text it came from is then not known, and all of them count. Where the tree has no conversion at all, the constant came from
something the tree does not say, and the whole statement counts.

意味: 答え `m` の定数がどれか分からないときに、もとの文字列でありうるもの。文 `sql` の、書かれた値を変換しうる節（`conversions`）の文字列のすべてで、そのような節が無ければ文の全体。場所が文に合わないものは「なし」。 -/
def castTexts (sql : String) (m : Msg) : List (Option String) := match conversions m with
  | [] => [some sql]
  | qs => qs.map (·.bind (textAt sql))

/-- 意味: 書かれた値を変換しうる節の場所が `qs` である文で、定数 `l` を、欄ごとに変換しうる節の文字列。定数の場所を含む節のものだけで、定数の場所が分からなければ、すべてのもの。書かれた値を変換しうる節が無ければ、文の全体。 -/
def aroundAmong (qs : List (Option (Nat × Nat))) (sql : String) (l : Msg) : List (Option String) := match qs with
  | [] => [some sql]
  | qs => (qs.filter fun q => (placeOf l).all fun p => q.all (insideOf p)).map (·.bind (textAt sql))

/-- 意味: 答え `m` の定数 `l` を、欄ごとに変換しうる節の文字列（`aroundAmong`）。 -/
def aroundTexts (sql : String) (m l : Msg) : List (Option String) := aroundAmong (conversions m) sql l

/-- **What is accepted of one constant.**

意味: 答え `m` の定数 `l` が、文 `sql` の中で受け入れる書き方をしていること。場所を持たない定数は、型の書かれていない NULL か、日付も時刻も入らない型の定数のときだけ受け入れる。型の書かれていない NULL は、
ELSE の無い CASE に解析器が補ったものか、書かれた NULL で、日時の計算を経ていない（失敗した SAFE_CAST の NULL には、型が書かれている）。日付も時刻も入らない型の定数は、解析器が自分で補った、型の
書かれていないものか、型を書いた定数を解析器が別の型に変えたときに残った、元の定数である。元の定数は、書かれた値を変換する節のどれかに書かれているので、そのどれもが（`castTexts`）、定数に求める書き方をしていることを求める。 -/
inductive PermittedConstant (sql : String) (m l : Msg) : Prop
  | written {p t} : placeOf l = some p → textAt sql p = some t → ConstantText (!undatedLiteral l) t.toList → PermittedConstant sql m l
  | supplied : placeOf l = none → undatedLiteral l = true →
      (l.get? "has_explicit_type" ≠ some [.bool true] ∨ ∀ t ∈ castTexts sql m, ∃ s, t = some s ∧ ConstantText false s.toList) → PermittedConstant sql m l
  | null : placeOf l = none → nullLiteral l = true → l.get? "has_explicit_type" ≠ some [.bool true] → PermittedConstant sql m l

/-- 意味: 1 つの定数を断る理由。受け入れるなら「なし」。`casts` は、文の中の、書かれた値を変換するどの文字列（`castTexts`）も、受け入れる書き方であること。 -/
def constantReason (sql : String) (casts : Thunk Bool) (l : Msg) : List ReadRefusal :=
  match placeOf l with
  | none => if undatedLiteral l = true ∧ (l.get? "has_explicit_type" ≠ some [.bool true] ∨ casts.get = true) ∨
      nullLiteral l = true ∧ l.get? "has_explicit_type" ≠ some [.bool true] then [] else [.constant ""]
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

mutual
/-- 意味: 答えの中の、`STRUCT(…)` を作る式（`ResolvedMakeStructProto`）の中にある、すべての定数。 -/
def structLiterals : Msg → List Msg
  | .mk t fs => if t = "googlesql.ResolvedMakeStructProto" then literalsF fs else structLiteralsF fs
def structLiteralsF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => structLiteralsV vs ++ structLiteralsF rest
def structLiteralsV : List Val → List Msg
  | [] => []
  | .msg m :: vs => structLiterals m ++ structLiteralsV vs
  | _ :: vs => structLiteralsV vs
end

/-- 意味: 文に、STRUCT の型（`STRUCT<…>`）が書かれていること。文字列を区切れないときも、書かれているとみる。 -/
def namesStruct (s : List Char) : Bool := match textTokens s with
  | none => true
  | some ts => (ts.zip ts.tail).contains (Token.word "STRUCT", Token.sign '<')

/-- **What is asked in addition of a constant inside `STRUCT(…)`.**

意味: `STRUCT(…)` の中の定数 `l` に型が書かれているなら、それを変換しうる節（`aroundTexts`）のうち STRUCT の型が書かれているどれもが、定数に求める書き方をしていること。STRUCT の型の変換は欄ごとに計算され、
途中の型が、定数の型にも、定数の場所の文字列にも現れないからである。 -/
def StructConstant (sql : String) (m l : Msg) : Prop :=
  l.get? "has_explicit_type" = some [.bool true] → ∀ t ∈ aroundTexts sql m l, ∃ s, t = some s ∧ (namesStruct s.toList = true → ConstantText false s.toList)

/-- 意味: `STRUCT(…)` の中の定数のうち、型が書かれたもの。 -/
def typedInStruct (m : Msg) : List Msg := (structLiterals m).filter fun l => decide (l.get? "has_explicit_type" = some [.bool true])

/-- 意味: `STRUCT(…)` の中の定数を断る理由。 -/
def structReasons (sql : String) (m : Msg) : List ReadRefusal :=
  let qs := conversions m
  (typedInStruct m).flatMap fun l => if (aroundAmong qs sql l).all (·.any fun s => !namesStruct s.toList || isWritten false s) then [] else
    [.constant (((placeOf l).bind (textAt sql)).getD "without a place" ++ " (inside a STRUCT, in a conversion that names a type STRUCT<…>)")]

/-- 意味: 答えの中の定数を断る理由の、すべて。 -/
def constantReasons (sql : String) (m : Msg) : List ReadRefusal :=
  let casts := Thunk.mk fun _ => (castTexts sql m).all (·.any (isWritten false))
  (literals m).flatMap (constantReason sql casts) ++ structReasons sql m

theorem all_any {α : Type} {P : α → Bool} {l : List (Option α)} : l.all (·.any P) = true ↔ ∀ t ∈ l, ∃ s, t = some s ∧ P s = true := by
  rw [List.all_eq_true]
  exact forall_congr' fun t => forall_congr' fun _ => by cases t <;> simp

theorem constantReason_nil {sql : String} {m l : Msg} : constantReason sql (Thunk.mk fun _ => (castTexts sql m).all (·.any (isWritten false))) l = [] ↔ PermittedConstant sql m l := by
  have hc : (castTexts sql m).all (·.any (isWritten false)) = true ↔ ∀ t ∈ castTexts sql m, ∃ s, t = some s ∧ ConstantText false s.toList := by
    rw [all_any]
    exact forall_congr' fun t => forall_congr' fun _ => exists_congr fun s => and_congr_right fun _ => isWritten_iff
  unfold constantReason
  constructor
  · intro h
    split at h
    · split at h
      · rename_i h1 h2
        rcases h2 with h2 | h2
        · exact .supplied h1 h2.1 (h2.2.imp id hc.1)
        · exact .null h1 h2.1 h2.2
      · cases h
    · split at h
      · cases h
      · split at h
        · exact .written ‹_› ‹_› (isWritten_iff.1 ‹_›)
        · cases h
  · intro h
    cases h with
    | written h1 h2 h3 => simp only [h1, h2]; exact ite_eq_left (isWritten_iff.2 h3)
    | supplied h1 h2 h3 => simp only [h1]; exact ite_eq_left (.inl ⟨h2, h3.imp id hc.2⟩)
    | null h1 h2 h3 => simp only [h1]; exact ite_eq_left (.inr ⟨h2, h3⟩)

theorem structReasons_nil {sql : String} {m : Msg} : structReasons sql m = [] ↔ ∀ l ∈ structLiterals m, StructConstant sql m l := by
  have hs (l : Msg) : (aroundTexts sql m l).all (·.any fun s => !namesStruct s.toList || isWritten false s) = true ↔
      ∀ t ∈ aroundTexts sql m l, ∃ s, t = some s ∧ (namesStruct s.toList = true → ConstantText false s.toList) := by
    rw [all_any]
    refine forall_congr' fun t => forall_congr' fun _ => exists_congr fun s => and_congr_right fun _ => ?_
    rw [← isWritten_iff]
    cases namesStruct s.toList <;> simp
  unfold structReasons typedInStruct
  rw [List.flatMap_eq_nil_iff]
  constructor
  · intro h l hl he
    have h := h l (List.mem_filter.2 ⟨hl, decide_eq_true he⟩)
    split at h
    · exact (hs l).1 ‹_›
    · cases h
  · intro h l hl
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hl
    exact ite_eq_left ((hs l).2 (h l h1 (of_decide_eq_true h2)))

/-- 題名: 定数の検査が断らないのは、どの定数も受け入れる書き方をしているとき、そのときに限る

書き方の決まり（`PermittedConstant`、`StructConstant`）は、検査とは別に述べてある。

変数:
* `sql` — 解析した文
* `m` — 解析器の答え -/
theorem constants_iff {sql : String} {m : Msg} :
    constantReasons sql m = [] ↔ (∀ l ∈ literals m, PermittedConstant sql m l) ∧ ∀ l ∈ structLiterals m, StructConstant sql m l := by
  unfold constantReasons
  dsimp only
  rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff, structReasons_nil]
  exact and_congr_left fun _ => forall_congr' fun _ => forall_congr' fun _ => constantReason_nil

/-- 題名: 断る理由が無ければ、答えの中のどの定数も、受け入れる書き方をしている

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `l` — その中の、どの深さかにある定数 -/
theorem constants_ok {sql : String} {m : Msg} (h : constantReasons sql m = []) : ∀ l ∈ literals m, PermittedConstant sql m l := (constants_iff.1 h).1

/-- 題名: 断る理由が無ければ、`STRUCT(…)` の中の定数は、STRUCT の型の変換を経ていても、それを変換しうるどの節も受け入れる書き方をしている

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `l` — その中の、`STRUCT(…)` の中にある定数 -/
theorem struct_constants_ok {sql : String} {m : Msg} (h : constantReasons sql m = []) : ∀ l ∈ structLiterals m, StructConstant sql m l := (constants_iff.1 h).2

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

/-- The fields that say only how something was written, and nothing about its value or its rows (IGNORABLE in the resolved AST):
that a literal must not become a parameter when the analyzer takes literals out of a statement; that a field of a STRUCT was
chosen by its position (`s[OFFSET(0)]`), where `field_idx` says which field it is.

意味: 書き方だけを表す印の項目。定数をパラメータに置き換えてはならないという印と、STRUCT のフィールドを位置で選んだという印。 -/
def notationFields : List String := ["preserve_in_literal_remover", "field_expr_is_positional"]

mutual
/-- 意味: 答えから、文の中での場所と、書き方だけを表す印（`notationFields`）を除いたもの。場所だけを持っていた親のメッセージと、添えた構文木（`syntaxField`）も除く。どちらも問い合わせの
意味に関わらない。場所は、定数の書き方と、宣言した外部の関数の名前の書き方を調べるためだけに使う。 -/
def unplaced : Msg → Msg
  | .mk t fs => .mk t (unplacedF fs)
def unplacedF : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest =>
    if f = "parse_location_range" || f = syntaxField || notationFields.contains f || (f = "parent" && placeOnlyV vs) then unplacedF rest
    else (f, unplacedV vs) :: unplacedF rest
def unplacedV : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (unplaced m) :: unplacedV vs
  | v :: vs => v :: unplacedV vs
end

/-! ## Cases -/

example : ["DATE '2024-01-31'", "cast('2024-01-31' as date)", "CAST(NULL AS TIMESTAMP)", "[DATE '2024-01-31', '2024-02-01']",
    "TIMESTAMP '2024-01-31 00:00:00+09:00'", "TIMESTAMP '2024-01-31T00:00:00Z'", "DATETIME \"2024-01-31 00:00:00\"",
    "TIMESTAMP '2024-01-31T12:30:00.45 Etc/UTC'", "TIMESTAMP '2024-01-31 12:30:00 Asia/Tokyo'", "TIMESTAMP '1952-01-01 00:00:00 Asia/Tokyo'",
    "RANGE<DATE> '[2024-01-31, UNBOUNDED)'", "STRUCT(DATE '2024-01-31' AS d, 'Asia/Tokyo' AS zone_name)", "DATE /* first */ '2024-01-31'"].all
      (isWritten true) := by
  decide +kernel

example : ["CAST(NULL AS STRING)", "SAFE_CAST('x' AS INT64)", "- 5", "1.5e3", "'it\\'s'", "['a', -- first\n \"b\" ]", "[]", "r'^\\d+$'",
    "'''two\nlines'''", "b'\\x00'", "NUMERIC '1.5'", "INTERVAL 1 DAY", "JSON '{\"a\": 1}'",
    "STRUCT(0.5 AS threshold, 'x y' AS task_type,TRUE, ['a','b'] AS stop)", "'2020-01-01 00:00:00 Factory'"].all (isWritten false) := by
  decide +kernel

/-- A named time zone in a year of which the rules are known, and in one of which they are not. -/
example : ["TIMESTAMP '2024-07-01 00:00:00 America/New_York'", "CAST(CAST('2020-01-01 00:00:00 Europe/Paris' AS TIMESTAMP) AS DATE)", "'2024-01-01T00:00:00 Etc/GMT+9'"].all
      (isWritten true) ∧
    ["TIMESTAMP '1960-07-01 00:00:00 America/New_York'", "TIMESTAMP '2045-07-01 00:00:00 America/New_York'"].all (!isWritten true ·) := by
  decide +kernel

/-- Strings beside a date that are no date themselves. -/
example : ["[('2024-01-01', '1st campaign'), ('2024-02-01', '10%')]", "('2024-01-01', '5-10 items')", "TIMESTAMP '2020-01-01 ' /* and */ '00:00:00Z'"].all
    (isWritten true) := by
  decide +kernel

/-- What stands in several strings, or behind an escape. -/
example : ["TIMESTAMP '2045-01-01 00:00:00 ' 'America/New_York'", "TIMESTAMP '1950-07-0' -- first\n '1 00:00:00 Asia/Tokyo'", "'2\\x3020-01-01 Factory'",
    "'2020\\x2d01-01 Factory'"].all (!isWritten true ·) := by
  decide +kernel

/-- A whole statement, for a constant without a place. -/
example : isWritten false "SELECT amount FROM t WHERE note = '1/2 Europe/Paris' UNION ALL SELECT CAST(0 AS INT64)" = true ∧
    isWritten false "SELECT 1.5 UNION ALL SELECT CAST(CAST(CAST('2045-01-01 00:00:00 Europe/Paris' AS TIMESTAMP) AS STRING) AS INT64)" = false := by
  decide +kernel

/-- A constant of type TIMESTAMP without a place: the NULL that stands for a missing ELSE, the NULL of a cast, and a value. -/
example :
    let l (value explicit : List (String × List Val)) : Msg := .mk "googlesql.ResolvedLiteralProto" ([("value", [.msg (.mk "googlesql.ValueWithTypeProto"
      [("type", [.msg (.mk "googlesql.TypeProto" [("type_kind", [.enum "TYPE_TIMESTAMP"])])]), ("value", [.msg (.mk "googlesql.ValueProto" value)])])])] ++ explicit)
    constantReason "" (isWritten false "") (l [] []) = [] ∧ constantReason "" (isWritten false "") (l [] [("has_explicit_type", [.bool true])]) ≠ [] ∧
      constantReason "" (isWritten false "") (l [("timestamp_value", [.msg (.mk "google.protobuf.Timestamp" [])])] []) ≠ [] := by
  decide +kernel

/-- What may go through a cast of a STRUCT, field by field: the statement names the type in between. -/
example :
    ["SELECT CAST(CAST(STRUCT(TIMESTAMP '2045-01-01 00:00:00 Europe/Paris', id) AS STRUCT<a DATETIME, b INT64>) AS STRUCT<a STRING, b INT64>).a FROM t",
      "SELECT CAST(CAST(STRUCT('2020-01-01 00:00:00 Factory', id) AS struct <a TIMESTAMP, b INT64>) AS STRUCT<a STRING, b INT64>).a FROM t"].all
      (fun s => namesStruct s.toList && !isWritten false s) = true ∧
    namesStruct "SELECT STRUCT(DATE '2026-01-01' AS d, id), DATETIME(ts) FROM t WHERE id < 3".toList = false := by
  decide +kernel

/-- What may go through a time of day in a named time zone. -/
example : ["CAST(CAST('2045-01-01 00:00:00 Europe/Paris' AS TIMESTAMP) AS DATE)", "CAST(CAST('2045-01-01 00:00:00 Europe/Paris' AS `Timestamp`) AS STRING)",
    "CAST(CAST('x' AS `TIMEST\\x41MP`) AS STRING)", "CAST(SAFE_CAST('2020-01-01 00:00:00 Asia/Nowhere' AS TIMESTAMP) AS STRING)",
    "CAST(TIMESTAMP '2020-01-01 00:00:00 \\x45urope/Paris' AS STRING)", "CAST('2020-01-01' AS TIMESTAMP FORMAT 'YYYY-MM-DD' AT TIME ZONE 'Europe/Paris')",
    "RANGE<TIMESTAMP> '[2045-01-01 00:00:00 Europe/Paris, UNBOUNDED)'", "'unclosed"].all (!isWritten false ·) ∧
    ["'2020-01-01 00:00:00 Factory'", "TIMESTAMP '2020-01-01 00:00:00 Etc/GMT+15'", "TIMESTAMP '2020-01-01 00:00:00 Asia/Tokyo Etc/UTC'",
      "'2020-01-01 00:00:00 etc/utc'"].all (!isWritten true ·) := by
  decide +kernel

end Flowtract.GoogleSql.Tree
