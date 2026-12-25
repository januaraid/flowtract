import Flowtract.GoogleSql.Tree.Rule

/-!
# Flowtract.GoogleSql.Tree.Script.Dynamic — a text of SQL inside a script

`EXECUTE IMMEDIATE e USING …` runs the value of `e`. Three small functions on characters are needed for it.

* `lex` cuts a text into words, quoted strings, white space with comments, and single signs. Nothing is lost by it (`lex_text`).
* `guessText` computes the value of `e` where it is built from string constants, whole numbers, variables whose value is written in the script, `||`, `CONCAT` and
  `FORMAT` with `%s`. **It is a guess that no established verification relies on**: `Script.items` writes `ASSERT (e) = '<guess>'` before the statement, so that a wrong guess makes a
  failing run, which the goal of normal execution excludes. A counterexample does rely on it, and so does a postcondition that is proved while normal execution is not. This is why it may be simple, and why it may go wrong where a variable was changed on some paths only.
* `fill` replaces the parameters `?` and `@name` of the text by the variables that hold the values of USING. Without parameters the text stays as
  it is (`fill_nil`).

Trusted: that `lex` finds the ends of quoted strings and comments as BigQuery does. It matters for `fill` only, where it decides whether a `?` is a parameter
or a character of a string.
-/

namespace Flowtract.GoogleSql.Tree.Dynamic

/-! ## Pieces of a text -/

/-- 意味: 文字列の部分の種類。

* `space` — 空白か注釈
* `word` — 英数字と `_` の並び
* `text` — 引用符で囲んだ文字列。`value` は、その値。分からなければ「なし」
* `name` — 逆引用符で囲んだ名前
* `sign` — そのほかの文字 1 つ
* `broken` — 閉じていない引用符か注釈から後ろの全部 -/
inductive Kind where
  | space
  | word
  | text (value : Option (List Char))
  | name
  | sign
  | broken
  deriving DecidableEq, Repr

/-- 意味: 文字列の部分 1 つ。 -/
structure Token where
  kind : Kind
  chars : List Char
  deriving DecidableEq, Repr

/-- 意味: 名前に使う文字であること。 -/
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- 意味: 引用符 `q`（`triple` なら 3 つ続き）で閉じるまでの文字数。閉じる引用符を含む。`\` の次の文字は、引用符とみなさない。閉じなければ「なし」。 -/
def closeAt (q : Char) (triple : Bool) : Nat → List Char → Option Nat
  | _, [] => none
  | n, '\\' :: _ :: r => closeAt q triple (n + 2) r
  | n, c :: r =>
    if triple then (if c == q && [q, q].isPrefixOf r then some (n + 3) else closeAt q triple (n + 1) r)
    else if c == q then some (n + 1)
    else if c == '\n' || c == '\r' then none
    else closeAt q triple (n + 1) r

/-- 意味: `*/` までの文字数。無ければ「なし」。 -/
def commentAt : Nat → List Char → Option Nat
  | _, [] => none
  | n, '*' :: '/' :: _ => some (n + 2)
  | n, _ :: r => commentAt (n + 1) r

/-- 意味: `\` で始まる書き方を直した文字の並び。ここで扱わない書き方なら「なし」。 -/
def unescaped : List Char → Option (List Char)
  | [] => some []
  | '\r' :: _ => none
  | '\\' :: 'n' :: r => (unescaped r).map ('\n' :: ·)
  | '\\' :: 't' :: r => (unescaped r).map ('\t' :: ·)
  | '\\' :: 'r' :: r => (unescaped r).map ('\r' :: ·)
  | '\\' :: c :: r => if ['\\', '\'', '"', '`', '?'].contains c then (unescaped r).map (c :: ·) else none
  | ['\\'] => none
  | c :: r => (unescaped r).map (c :: ·)

/-- 意味: `skip` 文字の後の引用符から始まる部分の種類と、長さ。`raw` なら、`\` をそのまま残す。`known` が偽なら、値を求めない。 -/
def quoted (skip : Nat) (raw known : Bool) (cs : List Char) : Kind × Nat :=
  match cs.drop skip with
  | q :: r =>
    let triple := [q, q].isPrefixOf r
    let marks := if triple then 3 else 1
    match closeAt q triple 0 (r.drop (marks - 1)) with
    | some n =>
      let body := (cs.drop (skip + marks)).take (n - marks)
      (.text (if !known || body.contains '\r' then none else if raw then some body else unescaped body), skip + marks + n)
    | none => (.broken, cs.length)
  | [] => (.broken, cs.length)

/-- 意味: 文字の並びの最初の部分の、種類と文字数。 -/
def first (cs : List Char) : Kind × Nat :=
  match cs with
  | [] => (.sign, 1)
  | c :: r =>
    if c.isWhitespace then (.space, 1)
    else if c == '#' || ['-', '-'].isPrefixOf cs then (.space, (cs.takeWhile fun x => x != '\n' && x != '\r').length)
    else if ['/', '*'].isPrefixOf cs then
      match commentAt 2 (cs.drop 2) with
      | some n => (.space, n)
      | none => (.broken, cs.length)
    else if c == '\'' || c == '"' then quoted 0 false true cs
    else if c == '`' then
      match closeAt '`' false 1 r with
      | some n => (.name, n)
      | none => (.broken, cs.length)
    else if isNameChar c then
      let w := (cs.takeWhile isNameChar).length
      let upper := (cs.take w).map Char.toUpper
      let quote := (cs.drop w).head?
      if (quote == some '\'' || quote == some '"') && [['R'], ['B'], ['R', 'B'], ['B', 'R']].contains upper then quoted w (upper.contains 'R') (upper == ['R']) cs
      else (.word, w)
    else (.sign, 1)

/-- 意味: 文字の並びを部分に切る。`fuel` は残りの歩数。足りなければ、残りを `broken` にする。 -/
def lexed : (fuel : Nat) → List Char → List Token
  | _, [] => []
  | 0, cs => [⟨.broken, cs⟩]
  | n + 1, cs =>
    ⟨(first cs).1, cs.take (first cs).2⟩ :: lexed n (cs.drop (first cs).2)

/-- 意味: 文字列を部分に切ったもの。 -/
def lex (cs : List Char) : List Token := lexed cs.length cs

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

/-- 意味: 空白と注釈のほかの部分。 -/
def solid (ts : List Token) : List Token := ts.filter (·.kind != .space)

/-- 意味: 部分が語なら、大文字にしたもの。そうでなければ、空。 -/
def Token.upper (t : Token) : String := if t.kind == .word then String.ofList (t.chars.map Char.toUpper) else ""

/-- 意味: 部分が、記号 `c` であること。 -/
def Token.is (t : Token) (c : Char) : Bool := t.kind == .sign && t.chars == [c]

/-- 意味: 変数の名前を書いた部分なら、小文字にした名前。 -/
def Token.variable? (t : Token) : Option String :=
  match t.kind with
  | .word => some (String.ofList (t.chars.map Char.toLower))
  | .name => some (String.ofList ((t.chars.filter (· != '`')).map Char.toLower))
  | _ => none

/-! ## The value of an expression that gives a text -/

/-- The variables whose value is written in the script, with this value. The names are in lower case. `x.f` is the field `f` of the variable `x` of a FOR. -/
abbrev Texts := List (String × String)

/-- 意味: 名前 `x.f` の `x`。`.` が無ければ、名前の全体。 -/
def owner (n : String) : String := String.ofList (n.toList.takeWhile (· != '.'))

/-- 意味: 整数を 10 進数で書いた文字の並びであること。 -/
def integral : List Char → Bool
  | '-' :: c :: r => (c :: r).all Char.isDigit
  | c :: r => (c :: r).all Char.isDigit
  | [] => false

/-- 意味: `FORMAT` の `%s`、`%d`（整数の値だけ）、`%%` を、値で置き換えたもの。ほかの指定があるか、値の数が合わなければ「なし」。 -/
def formatted : List Char → List String → Option (List Char)
  | [], [] => some []
  | [], _ :: _ => none
  | '%' :: '%' :: r, vs => (formatted r vs).map ('%' :: ·)
  | '%' :: 's' :: r, v :: vs => (formatted r vs).map (v.toList ++ ·)
  | '%' :: 'd' :: r, v :: vs => if integral v.toList then (formatted r vs).map (v.toList ++ ·) else none
  | '%' :: _, _ => none
  | c :: r, vs => (formatted r vs).map (c :: ·)

mutual
/-- 意味: 式の値の推測と、残りの部分。`||` でつないだものの全体を読む。分からなければ「なし」。 -/
def guessSum (known : Texts) : (fuel : Nat) → List Token → Option (String × List Token)
  | 0, _ => none
  | n + 1, ts => do
    let x ← guessOne known n ts
    match x.2 with
    | a :: b :: rest =>
      if a.is '|' && b.is '|' then (guessSum known n rest).map fun y => (x.1 ++ y.1, y.2)
      else some x
    | _ => some x
/-- 意味: `||` の無い式 1 つの値の推測と、残りの部分。 -/
def guessOne (known : Texts) : (fuel : Nat) → List Token → Option (String × List Token)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | [] => none
    | t :: rest =>
      match t.kind with
      | .text (some v) => some (String.ofList v, rest)
      | .word | .name =>
        if t.upper == "CONCAT" || t.upper == "FORMAT" then
          match rest with
          | b :: inner =>
            if b.is '(' then
              (guessList known n inner).bind fun x =>
                if t.upper == "CONCAT" then some (String.join x.1, x.2)
                else match x.1 with
                  | f :: vs => (formatted f.toList vs).map fun s => (String.ofList s, x.2)
                  | [] => none
            else none
          | [] => none
        else if t.kind == .word && t.chars.all Char.isDigit then
          -- 007 is the number 7, whose text is another one
          if t.chars.length == 1 || t.chars.head? != some '0' then some (String.ofList t.chars, rest) else none
        else match rest with
          | b :: f :: after =>
            if b.is '.' then ((t.variable?.bind fun x => f.variable?.map fun y => x ++ "." ++ y).bind (known.lookup ·)).map (·, after)
            else (t.variable?.bind (known.lookup ·)).map (·, rest)
          | _ => (t.variable?.bind (known.lookup ·)).map (·, rest)
      | .sign =>
        if t.is '(' then
          (guessSum known n rest).bind fun x => match x.2 with
            | b :: after => if b.is ')' then some (x.1, after) else none
            | [] => none
        else none
      | _ => none
/-- 意味: `,` で区切った式の値の推測と、閉じ括弧の後の部分。 -/
def guessList (known : Texts) : (fuel : Nat) → List Token → Option (List String × List Token)
  | 0, _ => none
  | n + 1, ts => do
    let x ← guessSum known n ts
    match x.2 with
    | t :: rest =>
      if t.is ',' then (guessList known n rest).map fun y => (x.1 :: y.1, y.2)
      else if t.is ')' then some ([x.1], rest)
      else none
    | [] => none
end

/-- **A guess of the value of an expression.** No established verification relies on it (see the head of this file).

意味: 文字列を作る式 `e` の値の推測。`known` は、値がスクリプトに書かれている変数。式の全体が、扱う形でなければ「なし」。 -/
def guessText (known : Texts) (e : String) : Option String :=
  let ts := solid (lex e.toList)
  match guessSum known (4 * ts.length + 4) ts with
  | some (v, []) => some v
  | _ => none

/-- 意味: 文字列 `s` を、GoogleSQL の文字列の定数として書いたもの。 -/
def literal (s : String) : String :=
  "'" ++ String.ofList (s.toList.flatMap fun c =>
    if c == '\\' then ['\\', '\\'] else if c == '\'' then ['\\', '\''] else if c == '\n' then ['\\', 'n'] else if c == '\r' then ['\\', 'r'] else [c]) ++ "'"

/-! ## Parameters -/

/-- 意味: `@` をどう読んだか。`plain` は、`@` の後でないこと。`skipped` は、パラメーターでない `@` の後（`@@` のような書き方）。`named` は、
パラメーターの名前の前の `@` の後。 -/
inductive At where
  | plain
  | skipped
  | named
  deriving DecidableEq, Repr

/-- **The parameters of a text, replaced.** `ps` are the values of USING: the name each one has (none: a positional one) and the variable that holds it.

意味: 文字列の部分の並びのパラメーターを、値を持つ変数の名前で置き換えた文字の並び。`n` は、次の `?` の番号。値の無いパラメーターか、余る `?` の値が
あれば「なし」。 -/
def fill (ps : List (Option String × String)) : At → Nat → List Token → Option (List Char)
  | _, n, [] => if ps.all (·.1.isSome) || n == ps.length then some [] else none
  | st, n, t :: ts =>
    match st with
    | .named =>
      match ps.find? fun p => p.1 == t.variable? with
      | some p => (fill ps .plain n ts).map ((" `" ++ p.2 ++ "` ").toList ++ ·)
      | none => none
    | .skipped => (fill ps (if t.is '@' then .skipped else .plain) n ts).map (t.chars ++ ·)
    | .plain =>
      if t.is '?' then
        match ps[n]? with
        | some (none, v) => (fill ps .plain (n + 1) ts).map ((" `" ++ v ++ "` ").toList ++ ·)
        | _ => none
      else if t.is '@' then
        if (ts.head?.map (·.kind)).any fun k => k == .word || k == .name then fill ps .named n ts
        else (fill ps .skipped n ts).map (t.chars ++ ·)
      else (fill ps .plain n ts).map (t.chars ++ ·)

theorem fill_none : ∀ {ts : List Token} {st : At} {n : Nat} {r : List Char}, fill [] st n ts = some r → r = ts.flatMap (·.chars)
  | [], st, n, r, h => by
    simp [fill] at h
    subst h; rfl
  | t :: ts, .named, n, r, h => by simp [fill] at h
  | t :: ts, .skipped, n, r, h => by
    simp only [fill] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.flatMap_cons, fill_none hx]
  | t :: ts, .plain, n, r, h => by
    simp only [fill] at h
    split at h
    · simp at h
    · split at h
      · split at h
        · -- a name follows, and no value has it
          rename_i hk
          cases ts with
          | nil => simp at hk
          | cons u us => simp [fill] at h
        · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
          rw [List.flatMap_cons, fill_none hx]
      · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [List.flatMap_cons, fill_none hx]

/-- 題名: USING の無い文の文字列は、パラメーターの置き換えで変わらない

変数:
* `s` — 実行する文字列
* `r` — 置き換えた後の文字の並び -/
theorem fill_nil {s : String} {r : List Char} (h : fill [] .plain 0 (lex s.toList) = some r) : r = s.toList := by
  rw [fill_none h, lex_text]

/-! ## What a text may be -/

/-- 意味: Flowtract が作る変数と一時テーブルの名前か、その名前を途中に含む名前であること。`n` は、小文字にした名前。 -/
def isOwn (n : String) : Bool :=
  ["flowtract_if_", "flowtract_case_", "flowtract_using_", "flowtract_arg_", "flowtract_into_", "flowtract_saved_"].any fun p => (n.splitOn p).length != 1

/-- 意味: 括弧がすべて閉じていて、閉じ括弧が先に来ないこと。`n` は、開いている括弧の数。 -/
def balanced : Nat → List Token → Bool
  | n, [] => n == 0
  | n, t :: ts => if t.is '(' then balanced (n + 1) ts else if t.is ')' then (match n with
    | 0 => false
    | m + 1 => balanced m ts) else balanced n ts

/-- 意味: 終わりの `;` を 1 つ除いた部分の並び。 -/
def withoutEnd (ts : List Token) : List Token :=
  match (ts.reverse.dropWhile (·.kind == .space)) with
  | t :: r => if t.is ';' then r.reverse else ts
  | [] => ts

/-- 意味: 文字列が、関数か手続きを作る文であること。`solid` を通した部分の並びで調べる。 -/
def makesRoutine (ts : List Token) : Bool :=
  (ts.head?.map (·.upper)) == some "CREATE" && ((ts.take 6).any fun t => t.upper == "FUNCTION" || t.upper == "PROCEDURE")

/-- 意味: 文字列が、一時テーブルを作る文であること。 -/
def makesTemporary (ts : List Token) : Bool :=
  match (ts.take 4).map (·.upper) with
  | "CREATE" :: "OR" :: "REPLACE" :: t :: _ | "CREATE" :: t :: _ => t == "TEMP" || t == "TEMPORARY"
  | _ => false

/-- 意味: 文字列が、部分 1 つの名前のテーブルを消す文であること。そのような名前のテーブルは、一時テーブルだけである。 -/
def dropsTemporary (ts : List Token) : Bool :=
  let name : List Token := match (ts.take 4).map (·.upper) with
    | "DROP" :: "TABLE" :: "IF" :: "EXISTS" :: _ => ts.drop 4
    | "DROP" :: "TABLE" :: _ => ts.drop 2
    | _ => []
  match name with
  | [t] => t.variable?.any fun n => !n.toList.contains '.'
  | _ => false

/-- 意味: `.` でつないだ名前を、並びの始まりから読んだもの。引用符の無い `-` があれば、どこまでが名前か決めずに「なし」。 -/
def pathAt : List Token → Option String
  | t :: d :: rest =>
    match t.kind with
    | .word | .name =>
      if d.is '.' then (pathAt rest).map fun r => String.ofList (t.chars.filter (· != '`')) ++ "." ++ r
      else if d.is '-' then none
      else some (String.ofList (t.chars.filter (· != '`')))
    | _ => none
  | [t] => match t.kind with
    | .word | .name => some (String.ofList (t.chars.filter (· != '`')))
    | _ => none
  | [] => none

/-- 意味: 行を変える文が書くテーブルの名前。ほかの文では空。名前を読めなければ「なし」。`ts` は、`solid` を通した部分の並び。 -/
def writes (ts : List Token) : Option (List String) :=
  match (ts.take 2).map (·.upper) with
  | ["INSERT", "INTO"] | ["DELETE", "FROM"] | ["MERGE", "INTO"] | ["TRUNCATE", "TABLE"] => (pathAt (ts.drop 2)).map ([·])
  | "INSERT" :: _ | "UPDATE" :: _ | "DELETE" :: _ | "MERGE" :: _ => (pathAt (ts.drop 1)).map ([·])
  | "TRUNCATE" :: _ => none
  | _ => some []

/-- 意味: `SELECT AS STRUCT` か `SELECT AS VALUE` があること。行が、列の並びでなく 1 つの値になる。 -/
def givesValue : List Token → Bool
  | [] => false
  | t :: ts => (t.upper == "SELECT" && (match (ts.take 3).map (·.upper) with
    | "AS" :: _ | "DISTINCT" :: "AS" :: _ | "ALL" :: "AS" :: _ => true
    | _ => false)) || givesValue ts

/-- 意味: 文字列を実行できない理由。無ければ「なし」。 -/
def problem? (ts : List Token) : Option String :=
  let ss := solid ts
  if ss.isEmpty then some "an empty text"
  else if ts.any (·.kind == .broken) then some "a text with a quotation mark or a comment that is not closed"
  else if ss.any fun t => t.variable?.any isOwn then some "a name that Flowtract uses itself (flowtract_if_, flowtract_case_, flowtract_using_, flowtract_arg_, flowtract_into_, flowtract_saved_)"
  else if makesRoutine ss then some "a statement that makes a function or a procedure"
  else none

/-! ## Examples -/

example : writes (solid (lex "MERGE `p.d.t` AS a USING s ON a.k = s.k WHEN MATCHED THEN DELETE".toList)) = some ["p.d.t"] ∧
    writes (solid (lex "delete p.d.`t` WHERE x".toList)) = some ["p.d.t"] ∧ writes (solid (lex "SELECT 1".toList)) = some [] ∧
    writes (solid (lex "INSERT a-b.d.t VALUES (1)".toList)) = none := by decide +kernel

example : guessText [("t", "p.d.orders")] "'SELECT * FROM `' || t || \"` WHERE a = 'x'\"" = some "SELECT * FROM `p.d.orders` WHERE a = 'x'" := by decide +kernel
example : guessText [("t", "orders")] "FORMAT('DELETE FROM %s WHERE n %% 2 = ?', CONCAT('p.', T))" = some "DELETE FROM p.orders WHERE n % 2 = ?" := by decide +kernel
example : guessText [("r.t", "a")] "FORMAT('x_%s_%d', R.t, 3)" = some "x_a_3" := by decide +kernel
example : guessText [] "(SELECT s FROM t)" = none := by decide +kernel
example : guessText [] "CONCAT('t', 7)" = some "t7" ∧ guessText [] "CONCAT('t', 007)" = none := by decide +kernel
example : dropsTemporary (solid (lex "DROP TABLE IF EXISTS tmp".toList)) = true ∧ dropsTemporary (solid (lex "DROP TABLE `p.d.t`".toList)) = false ∧
    dropsTemporary (solid (lex "DROP TABLE d.t".toList)) = false := by decide +kernel
example : (fill [(none, "v1"), (none, "v2")] .plain 0 (lex "SELECT '?', ? -- ?\n, @@x, ?".toList)).map String.ofList =
    some "SELECT '?',  `v1`  -- ?\n, @@x,  `v2` " := by decide +kernel
example : fill [(none, "v1")] .plain 0 (lex "SELECT 1".toList) = none := by decide +kernel

end Flowtract.GoogleSql.Tree.Dynamic
