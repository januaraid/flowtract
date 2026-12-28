import Flowtract.GoogleSql.Lex
import Flowtract.GoogleSql.Tree.Rule

/-!
# Flowtract.GoogleSql.Tree.Script.Dynamic — a text of SQL inside a script

`EXECUTE IMMEDIATE e USING …` runs the value of `e`. Two small functions on the pieces of a text (`Lex.lex`) are needed for it.

* `guessText` computes the value of `e` where it is built from string constants, whole numbers, variables whose value is written in the script, `||`, `CONCAT`, `+` and `-` between whole numbers,
  `CAST` of a whole number or a string to STRING, and `FORMAT` with `%s` and `%d`. **It is a guess that no established verification relies on**: `Script.items` writes `ASSERT (e) = '<guess>'` before the statement, so that a wrong guess makes a
  failing run, which the goal of normal execution excludes. A counterexample does rely on it, and so does a postcondition that is proved while normal execution is not. This is why it may be simple, and why it may go wrong where a variable was changed on some paths only.
* `fill` replaces the parameters `?` and `@name` of the text by the variables that hold the values of USING. Without parameters the text stays as
  it is (`fill_nil`). `unnamed` and `counted` then change where such a variable stands: alone as a column or a field of a STRUCT, and behind LIMIT or OFFSET.

Where strings and comments end (`Lex.lex`) decides whether a `?` is a parameter or a character of a string.
-/

namespace Flowtract.GoogleSql.Tree.Dynamic

open Lex (Piece lex solid lex_text)

/-! ## Pieces of a text -/

/-- 意味: 文字列の部分の値。値を求めない書き方（`b` が付くもの）と、文字列でない部分では「なし」。 -/
def value? (t : Piece) : Option (List Char) :=
  if t.kind != .text || (t.before.map Char.toUpper).contains 'B' then none else t.value?

/-- 意味: 変数の名前を書いた部分なら、小文字にした名前。 -/
def variable? (t : Piece) : Option String :=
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

/-- 意味: `FORMAT` の `%s`、`%d` と `%03d`（どちらも整数の値だけ。幅は 1 桁）、`%%` を、値で置き換えたもの。ほかの指定があるか、値の数が合わなければ「なし」。 -/
def formatted : List Char → List String → Option (List Char)
  | [], [] => some []
  | [], _ :: _ => none
  | '%' :: '%' :: r, vs => (formatted r vs).map ('%' :: ·)
  | '%' :: 's' :: r, v :: vs => (formatted r vs).map (v.toList ++ ·)
  | '%' :: 'd' :: r, v :: vs => if integral v.toList then (formatted r vs).map (v.toList ++ ·) else none
  | '%' :: '0' :: w :: 'd' :: r, v :: vs =>
    if integral v.toList && w.isDigit && w != '0' then
      let (sign, ds) := match v.toList with | '-' :: ds => (['-'], ds) | ds => ([], ds)
      (formatted r vs).map ((sign ++ List.replicate (w.toNat - '0'.toNat - sign.length - ds.length) '0' ++ ds) ++ ·)
    else none
  | '%' :: _, _ => none
  | c :: r, vs => (formatted r vs).map (c :: ·)

/-- 意味: 整数を 10 進数で書いた文字列なら、その整数。 -/
def whole? (v : String) : Option Int :=
  let number (ds : List Char) : Nat := ds.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  if integral v.toList then some (match v.toList with | '-' :: ds => -(number ds : Int) | ds => number ds) else none

mutual
/-- 意味: 式の値の推測と、残りの部分。整数の和と差の全体を読む。分からなければ「なし」。 -/
def guessSum (known : Texts) : (fuel : Nat) → List Piece → Option (String × List Piece)
  | 0, _ => none
  | n + 1, ts => (guessJoined known n ts).bind fun x => guessRest known n x.1 x.2
/-- `||` binds more tightly than `+` and `-`, and these are read from the left.

意味: 値が `v` の部分の後に、`+` か `-` で続くものを読んだ、値の推測と、残りの部分。 -/
def guessRest (known : Texts) : (fuel : Nat) → (v : String) → List Piece → Option (String × List Piece)
  | 0, _, _ => none
  | n + 1, v, ts =>
    match ts with
    | [] => some (v, [])
    | a :: rest =>
      if a.is '+' || a.is '-' then
        (guessJoined known n rest).bind fun y => (whole? v).bind fun i => (whole? y.1).bind fun j =>
          guessRest known n (toString (if a.is '+' then i + j else i - j)) y.2
      else some (v, a :: rest)
/-- 意味: 式の値の推測と、残りの部分。`||` でつないだものの全体を読む。分からなければ「なし」。 -/
def guessJoined (known : Texts) : (fuel : Nat) → List Piece → Option (String × List Piece)
  | 0, _ => none
  | n + 1, ts => do
    let x ← guessOne known n ts
    match x.2 with
    | a :: b :: rest =>
      if a.is '|' && b.is '|' then (guessJoined known n rest).map fun y => (x.1 ++ y.1, y.2)
      else some x
    | _ => some x
/-- 意味: `||` の無い式 1 つの値の推測と、残りの部分。 -/
def guessOne (known : Texts) : (fuel : Nat) → List Piece → Option (String × List Piece)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | [] => none
    | t :: rest =>
      match t.kind with
      | .text => (value? t).map fun v => (String.ofList v, rest)
      | .word | .name =>
        if t.upper == "CONCAT" || t.upper == "FORMAT" || t.upper == "REPLACE" then
          match rest with
          | b :: inner =>
            if b.is '(' then
              (guessList known n inner).bind fun x =>
                if t.upper == "CONCAT" then some (String.join x.1, x.2)
                else if t.upper == "REPLACE" then match x.1 with
                  | [s, a, b] => some (if a.isEmpty then s else s.replace a b, x.2)
                  | _ => none
                else match x.1 with
                  | f :: vs => (formatted f.toList vs).map fun s => (String.ofList s, x.2)
                  | [] => none
            else none
          | [] => none
        else if t.upper == "CAST" then
          match rest with
          | b :: inner =>
            if b.is '(' then
              (guessSum known n inner).bind fun x => match x.2 with
                | a :: s :: c :: after => if a.upper == "AS" && s.upper == "STRING" && c.is ')' then some (x.1, after) else none
                | _ => none
            else none
          | [] => none
        else if t.kind == .word && t.chars.all Char.isDigit then
          -- 007 is the number 7, whose text is another one
          if t.chars.length == 1 || t.chars.head? != some '0' then some (String.ofList t.chars, rest) else none
        else match rest with
          | b :: f :: after =>
            if b.is '.' then (((variable? t).bind fun x => (variable? f).map fun y => x ++ "." ++ y).bind (known.lookup ·)).map (·, after)
            else ((variable? t).bind (known.lookup ·)).map (·, rest)
          | _ => ((variable? t).bind (known.lookup ·)).map (·, rest)
      | .sign =>
        if t.is '(' then
          -- `(SELECT x)`: one row with one column, read from no table
          (guessSum known n (match rest with | s :: more => if s.upper == "SELECT" then more else rest | [] => [])).bind fun x => match x.2 with
            | b :: after => if b.is ')' then some (x.1, after) else none
            | [] => none
        else if t.is '-' then (guessOne known n rest).bind fun x => (whole? x.1).map fun i => (toString (-i), x.2)
        else none
      | _ => none
/-- 意味: `,` で区切った式の値の推測と、閉じ括弧の後の部分。 -/
def guessList (known : Texts) : (fuel : Nat) → List Piece → Option (List String × List Piece)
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
  match guessSum known (5 * ts.length + 5) ts with
  | some (v, []) => some v
  | _ => none

/-- 意味: `(x, y, …)` と書いた式の、値の並びの推測。1 つでも分からないか、ほかの形なら「なし」。 -/
def guessRow (known : Texts) (e : String) : Option (List String) :=
  match solid (lex e.toList) with
  | t :: ts => if t.is '(' then (match guessList known (5 * ts.length + 5) ts with | some (vs, []) => some vs | _ => none) else none
  | [] => none

/-- 意味: `SELECT` の後の列の並び `x AS a, y, …` の、値の推測。`FROM` などが続くか、1 つでも分からなければ「なし」。 -/
def guessColumns (known : Texts) : (fuel : Nat) → List Piece → Option (List String)
  | 0, _ => none
  | n + 1, ts => (guessSum known (5 * ts.length + 5) ts).bind fun x =>
    match (match x.2 with | a :: _ :: rest => if a.upper == "AS" then rest else x.2 | _ => x.2) with
    | [] => some [x.1]
    | c :: rest => if c.is ',' then (guessColumns known n rest).map (x.1 :: ·) else none

/-- 意味: テーブルを読まない `SELECT x, y, …` の、ただ 1 つの行の値の推測。 -/
def guessSelect (known : Texts) (q : List Char) : Option (List String) :=
  match solid (lex q) with
  | t :: ts => if t.upper == "SELECT" then guessColumns known (ts.length + 1) ts else none
  | [] => none

/-- 意味: 式 `e` にある名前のうち、宣言された変数で、値が `known` に無いもの。 -/
def unknownIn (known : Texts) (declared : List String) (e : String) : List String :=
  ((solid (lex e.toList)).filterMap variable?).eraseDups.filter fun n => declared.contains n && !known.any (owner ·.1 == n)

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
def fill (ps : List (Option String × String)) : At → Nat → List Piece → Option (List Char)
  | _, n, [] => if ps.all (·.1.isSome) || n == ps.length then some [] else none
  | st, n, t :: ts =>
    match st with
    | .named =>
      match ps.find? fun p => p.1 == (variable? t) with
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

theorem fill_none : ∀ {ts : List Piece} {st : At} {n : Nat} {r : List Char}, fill [] st n ts = some r → r = ts.flatMap (·.chars)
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

/-- 意味: `SELECT` の列の並びの中で、別名の無い式の終わりの次に来うる部分であること。 -/
def endsItem (t : Option Piece) : Bool := t.all fun t =>
  t.is ',' || t.is ')' || t.is '|' || ["FROM", "WHERE", "GROUP", "HAVING", "QUALIFY", "WINDOW", "ORDER", "LIMIT", "UNION", "INTERSECT", "EXCEPT"].contains t.upper

/-- **A column without a name.** A parameter that is a column by itself, as in `SELECT ?`, gives the column no name. The variable in its place would give the column its own name, and
a query around it that has the same parameter would then read the column. A call of COALESCE with one argument has the value of the argument and no name.
The same holds for a field of `STRUCT(?)` (observed). `STRUCT<…>(?)` takes its names from the type.

意味: パラメーターを変数で置き換えた後の文字列の部分の並びのうち、`own` の名前が、それだけで `SELECT` の列か、`STRUCT( )` のフィールドになっている所を、`COALESCE(名前)` にした文字の並び。`selects` は、
開いている括弧ごとに、`SELECT` の列か `STRUCT( )` のフィールドの並びの中であること。`fresh` は、列の始まりであること。`fields` は、すぐ前が `STRUCT` であること。 -/
def unnamed (own : String → Bool) : (selects : List Bool) → (fresh fields : Bool) → List Piece → List Char
  | _, _, _, [] => []
  | selects, fresh, fields, t :: ts =>
    if t.isGap then t.chars ++ unnamed own selects fresh fields ts
    else if t.is '(' then t.chars ++ unnamed own (fields :: selects) fields false ts
    else if t.is ')' then t.chars ++ unnamed own (selects.drop 1) false false ts
    else if t.upper == "SELECT" then t.chars ++ unnamed own (true :: selects.drop 1) true false ts
    else if t.upper == "FROM" then t.chars ++ unnamed own (false :: selects.drop 1) false false ts
    else
      let inside := selects.headD false
      if inside && fresh && (variable? t).any own && endsItem (ts.dropWhile (·.isGap)).head? then
        "COALESCE(".toList ++ t.chars ++ ')' :: unnamed own selects false false ts
      else t.chars ++ unnamed own selects (inside && (t.is ',' || (fresh && ["ALL", "DISTINCT", "AS", "STRUCT"].contains t.upper))) (t.upper == "STRUCT") ts

/-- **A parameter behind LIMIT or OFFSET.** There a number has to stand. `values` are the variables with a guess of their value. The statement that is written then rests on the guess, so
`Script.items` writes an ASSERT that the variable has this value before it.

意味: パラメーターを変数で置き換えた後の文字列の部分の並びのうち、`LIMIT` か `OFFSET` のすぐ後にある変数を、`values` にある 0 以上の整数で置き換えた文字の並びと、置き換えた変数と
その整数。`counts` は、すぐ前が `LIMIT` か `OFFSET` であること。 -/
def counted (values : Texts) : (counts : Bool) → List Piece → List Char × Texts
  | _, [] => ([], [])
  | counts, t :: ts =>
    let y := counted values ((t.isGap && counts) || t.upper == "LIMIT" || t.upper == "OFFSET") ts
    match (if counts then (variable? t).bind fun n => (values.lookup n).bind fun v => if !v.isEmpty && v.toList.all Char.isDigit then some (n, v) else none else none) with
    | some x => (x.2.toList ++ y.1, x :: y.2)
    | none => (t.chars ++ y.1, y.2)

/-- 意味: 文字列の部分の並びのうち、`LIMIT` か `OFFSET` のすぐ後に残っている名前。`counts` は、すぐ前が `LIMIT` か `OFFSET` であること。 -/
def uncounted : (counts : Bool) → List Piece → List String
  | _, [] => []
  | counts, t :: ts => (if counts && !t.chars.all Char.isDigit then (variable? t).toList else []) ++ uncounted ((t.isGap && counts) || t.upper == "LIMIT" || t.upper == "OFFSET") ts

/-! ## What a text may be -/

/-- 意味: 文字の並びの途中に、並び `p` があること。 -/
def holdsPart (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || holdsPart p cs

/-- 意味: Flowtract が作る変数と一時テーブルの名前か、その名前を途中に含む名前であること。`n` は、小文字にした名前。 -/
def isOwn (n : String) : Bool :=
  ["flowtract_if_", "flowtract_case_", "flowtract_using_", "flowtract_arg_", "flowtract_into_", "flowtract_saved_"].any fun p => holdsPart p.toList n.toList

theorem holdsPart_prefix {p l : List Char} (h : p.isPrefixOf l = true) : holdsPart p l = true := by
  cases l with
  | nil => cases p with
    | nil => rfl
    | cons => cases h
  | cons c l => simp [holdsPart, h]

/-- A name that begins with one of the parts is a name of Flowtract's own. -/
theorem isOwn_of {p n : String} (hp : p ∈ ["flowtract_if_", "flowtract_case_", "flowtract_using_", "flowtract_arg_", "flowtract_into_", "flowtract_saved_"]) (h : p.toList.isPrefixOf n.toList = true) : isOwn n = true :=
  List.any_eq_true.2 ⟨p, hp, holdsPart_prefix h⟩

#guard isOwn "flowtract_if_1" && isOwn "a_flowtract_arg_b" && !isOwn "flowtract" && !isOwn "x" && !isOwn ""

/-- 意味: 書かれた部分が、Flowtract が作る名前（`isOwn`）でありうること。逆引用符の名前にエスケープがあれば、何という名前かをここでは決めないので、ありうるとする。 -/
def maybeOwn (t : Piece) : Bool := (t.kind == .name && t.chars.contains '\\') || (variable? t).any isOwn

/-- 意味: 括弧がすべて閉じていて、閉じ括弧が先に来ないこと。`n` は、開いている括弧の数。 -/
def balanced : Nat → List Piece → Bool
  | n, [] => n == 0
  | n, t :: ts => if t.is '(' then balanced (n + 1) ts else if t.is ')' then (match n with
    | 0 => false
    | m + 1 => balanced m ts) else balanced n ts

/-! ## Whether a condition holds -/

/-- 意味: 部分の並びを、括弧の外の語 `w` で分けたもの。`n` は、開いている括弧の数、`cur` は、いまの部分（逆順）。 -/
def splitAtWord (w : String) : (n : Nat) → (cur : List Piece) → List Piece → List (List Piece)
  | _, cur, [] => [cur.reverse]
  | n, cur, t :: ts =>
    if n == 0 && t.upper == w then cur.reverse :: splitAtWord w 0 [] ts
    else splitAtWord w (if t.is '(' then n + 1 else if t.is ')' then n - 1 else n) (t :: cur) ts

/-- Texts are compared for equality only. An order is read only where a number is written beside variables and signs, so that both sides are INT64.

意味: 2 つの式の比較の結果の推測。 -/
def guessCompare (known : Texts) (ts : List Piece) : Option Bool :=
  (guessSum known (5 * ts.length + 5) ts).bind fun x =>
    let right (rest : List Piece) : Option String := (guessSum known (5 * rest.length + 5) rest).bind fun y => if y.2.isEmpty then some y.1 else none
    let digits (t : Piece) : Bool := t.kind == .word && t.chars.all Char.isDigit
    let order (f : Int → Int → Bool) (rest : List Piece) : Option Bool :=
      if ts.any digits && ts.all fun t => t.kind == .sign || digits t || (t.kind == .word || t.kind == .name) && (variable? t).any fun n => (known.lookup n).isSome then
        (whole? x.1).bind fun a => (right rest).bind fun s => (whole? s).map fun b => f a b
      else none
    match x.2 with
    | a :: b :: rest =>
      if a.is '<' && b.is '=' then order (fun a b => decide (a ≤ b)) rest
      else if a.is '>' && b.is '=' then order (fun a b => decide (b ≤ a)) rest
      else if (a.is '<' && b.is '>') || (a.is '!' && b.is '=') then (right rest).map fun y => x.1 != y
      else if a.is '=' then (right (b :: rest)).map fun y => x.1 == y
      else if a.is '<' then order (fun a b => decide (a < b)) (b :: rest)
      else if a.is '>' then order (fun a b => decide (b < a)) (b :: rest)
      else none
    | _ => none

/-- 意味: 条件が TRUE かどうかの推測。TRUE、FALSE、値の分かっている式の比較と、それを NOT、AND、OR、括弧でつないだものだけを読む。分からない部分があれば「なし」。 -/
def guessHolds (known : Texts) : (fuel : Nat) → List Piece → Option Bool
  | 0, _ => none
  | n + 1, ts =>
    match splitAtWord "OR" 0 [] ts with
    | a :: b :: r => ((a :: b :: r).mapM (guessHolds known n)).map (·.any id)
    | _ => match splitAtWord "AND" 0 [] ts with
      | a :: b :: r => ((a :: b :: r).mapM (guessHolds known n)).map (·.all id)
      | _ => match ts with
        | [] => none
        | [t] => if t.upper == "TRUE" then some true else if t.upper == "FALSE" then some false else none
        | t :: rest =>
          if t.upper == "NOT" then (guessHolds known n rest).map (!·)
          else if t.is '(' && rest.getLast?.any (·.is ')') && balanced 0 rest.dropLast then guessHolds known n rest.dropLast
          else guessCompare known ts

/-- 意味: 書かれた条件 `e` が TRUE かどうかの推測。 -/
def guessTruth (known : Texts) (e : String) : Option Bool :=
  let ts := solid (lex e.toList)
  guessHolds known (ts.length + 1) ts

/-- 意味: 終わりの `;` を 1 つ除いた部分の並び。 -/
def withoutEnd (ts : List Piece) : List Piece :=
  match (ts.reverse.dropWhile (·.isGap)) with
  | t :: r => if t.is ';' then r.reverse else ts
  | [] => ts

/-- 意味: 文字列が、関数か手続きを作る文であること。`solid` を通した部分の並びで調べる。 -/
def makesRoutine (ts : List Piece) : Bool :=
  (ts.head?.map (·.upper)) == some "CREATE" && ((ts.take 6).any fun t => t.upper == "FUNCTION" || t.upper == "PROCEDURE")

/-- 意味: 文字列が、一時テーブルを作る文であること。 -/
def makesTemporary (ts : List Piece) : Bool :=
  match (ts.take 4).map (·.upper) with
  | "CREATE" :: "OR" :: "REPLACE" :: t :: _ | "CREATE" :: t :: _ => t == "TEMP" || t == "TEMPORARY"
  | _ => false

/-- 意味: 文字列が、部分 1 つの名前のテーブルを消す文であること。そのような名前のテーブルは、一時テーブルだけである。 -/
def dropsTemporary (ts : List Piece) : Bool :=
  let name : List Piece := match (ts.take 4).map (·.upper) with
    | "DROP" :: "TABLE" :: "IF" :: "EXISTS" :: _ => ts.drop 4
    | "DROP" :: "TABLE" :: _ => ts.drop 2
    | _ => []
  match name with
  | [t] => (variable? t).any fun n => !n.toList.contains '.'
  | _ => false

/-- 意味: `.` でつないだ名前を、並びの始まりから読んだもの。引用符の無い `-` があれば、どこまでが名前か決めずに「なし」。 -/
def pathAt : List Piece → Option String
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

/-- What is neither known to change rows nor known to change none is not guessed at: a statement can begin with a hint, and a pipe query can end with `|> INSERT INTO`.

意味: 行を変える文が書くテーブルの名前。行を変えないと分かる文（`SELECT`、`WITH`、括弧、`ASSERT` で始まるものと、`INSERT` の語の無い `FROM` で始まるもの）では空。名前を読めないか、
どちらとも分からなければ「なし」。`ts` は、`solid` を通した部分の並び。 -/
def writes (ts : List Piece) : Option (List String) :=
  match (ts.take 2).map (·.upper) with
  | ["INSERT", "INTO"] | ["DELETE", "FROM"] | ["MERGE", "INTO"] | ["TRUNCATE", "TABLE"] => (pathAt (ts.drop 2)).map ([·])
  | "INSERT" :: _ | "UPDATE" :: _ | "DELETE" :: _ | "MERGE" :: _ => (pathAt (ts.drop 1)).map ([·])
  | "SELECT" :: _ | "WITH" :: _ | "ASSERT" :: _ => some []
  | "FROM" :: _ => if ts.any (·.upper == "INSERT") then none else some []
  | _ => if ts.head?.any (·.is '(') then some [] else none

/-- 意味: `SELECT AS STRUCT` か `SELECT AS VALUE` があること。行が、列の並びでなく 1 つの値になる。 -/
def givesValue : List Piece → Bool
  | [] => false
  | t :: ts => (t.upper == "SELECT" && (match (ts.take 3).map (·.upper) with
    | "AS" :: _ | "DISTINCT" :: "AS" :: _ | "ALL" :: "AS" :: _ => true
    | _ => false)) || givesValue ts

/-- 意味: 文字列を実行できない理由。無ければ「なし」。 -/
def problem? (ts : List Piece) : Option String :=
  let ss := solid ts
  if ss.isEmpty then some "an empty text"
  else if Lex.isOpen ts then some "a text with a quotation mark or a comment that is not closed"
  else if ss.any maybeOwn then some "a name in backquotes with an escape, or a name that Flowtract uses itself (flowtract_if_, flowtract_case_, flowtract_using_, flowtract_arg_, flowtract_into_, flowtract_saved_)"
  else if makesRoutine ss then some "a statement that makes a function or a procedure"
  else none

/-! ## Examples -/

example : writes (solid (lex "MERGE `p.d.t` AS a USING s ON a.k = s.k WHEN MATCHED THEN DELETE".toList)) = some ["p.d.t"] ∧
    writes (solid (lex "delete p.d.`t` WHERE x".toList)) = some ["p.d.t"] ∧ writes (solid (lex "SELECT 1".toList)) = some [] ∧
    writes (solid (lex "INSERT a-b.d.t VALUES (1)".toList)) = none := by decide +kernel
example : writes (solid (lex "@{h=1} UPDATE t SET a = 1 WHERE TRUE".toList)) = none ∧ writes (solid (lex "FROM t |> INSERT INTO u".toList)) = none ∧
    writes (solid (lex "FROM t |> WHERE a = 1".toList)) = some [] ∧ writes (solid (lex "/* x */ (SELECT 1)".toList)) = some [] := by decide +kernel

example : guessText [("t", "p.d.orders")] "'SELECT * FROM `' || t || \"` WHERE a = 'x'\"" = some "SELECT * FROM `p.d.orders` WHERE a = 'x'" := by decide +kernel
example : guessText [("t", "orders")] "FORMAT('DELETE FROM %s WHERE n %% 2 = ?', CONCAT('p.', T))" = some "DELETE FROM p.orders WHERE n % 2 = ?" := by decide +kernel
example : guessText [("n", "-2")] "FORMAT('%d,%d', n, -3) || CAST(-4 AS STRING)" = some "-2,-3-4" := by decide +kernel
example : guessText [("r.t", "a")] "FORMAT('x_%s_%d', R.t, 3)" = some "x_a_3" := by decide +kernel
example : guessText [("i", "3")] "'t_' || CAST(i AS STRING)" = some "t_3" := by decide +kernel
example : String.ofList (unnamed (· == "p") [false] false false (lex "SELECT p , (SELECT DISTINCT p), f(p, p), p AS a, p b, p+1, p FROM t".toList)) =
    "SELECT COALESCE(p) , (SELECT DISTINCT COALESCE(p)), f(p, p), p AS a, p b, p+1, COALESCE(p) FROM t" := by decide +kernel
example : String.ofList (unnamed (· == "p") [false] false false (lex "SELECT STRUCT(p, p AS b, f(p)), struct (p), (p, 1)".toList)) =
    "SELECT STRUCT(COALESCE(p), p AS b, f(p)), struct (COALESCE(p)), (p, 1)" := by decide +kernel
example : ((counted [("p", "10"), ("q", "3")] false (lex "SELECT p FROM t LIMIT `p` OFFSET q".toList)).1, (counted [("p", "10")] false (lex "LIMIT p".toList)).2) =
    ("SELECT p FROM t LIMIT 10 OFFSET 3".toList, [("p", "10")]) := by decide +kernel
example : guessText [] "(SELECT s FROM t)" = none := by decide +kernel
example : guessText [("i", "3")] "'t_' || CAST(10 - i - 2 AS STRING)" = some "t_5" ∧ guessText [("i", "3")] "i + -4" = some "-1" ∧ guessText [] "'a' + 1" = none := by decide +kernel
example : guessRow [("a", "x")] "(a || 'y', 2)" = some ["xy", "2"] ∧ guessSelect [("p", "5")] "SELECT p AS u, 'v'".toList = some ["5", "v"] ∧
    guessSelect [] "SELECT 'v' FROM t".toList = none := by decide +kernel
example : guessTruth [] "FALSE" = some false ∧ guessTruth [("n", "2")] "(n > 1) AND NOT (n = 3 OR n <> 2)" = some true ∧ guessTruth [("s", "10")] "s < '9'" = none ∧
    guessTruth [("m", "a")] "m = 'a'" = some true ∧ guessTruth [("n", "2")] "n BETWEEN 1 AND 3" = none ∧ guessTruth [] "RAND() < 1" = none := by decide +kernel
#guard guessText [("d", "2024-01-02")] "REPLACE(d, '-', '')" = some "20240102" && guessText [] "REPLACE('a', '', 'b')" = some "a"
-- as observed on BigQuery
#guard guessText [("x", "ab")] "REPLACE(x, '', 'z')" = some "ab" && guessText [] "REPLACE('aaa', 'aa', 'b')" = some "ba"
#guard guessText [] "FORMAT('%03d', -5)" = some "-05" && guessText [] "FORMAT('%03d', -1234)" = some "-1234"
example : guessText [] "FORMAT('t_%02d_%03d', 7, -5)" = some "t_07_-05" ∧ guessText [] "FORMAT('%03d', 12345)" = some "12345" := by decide +kernel
example : guessText [] "(SELECT 4)" = some "4" ∧ guessText [] "(SELECT 4 FROM t)" = none ∧ uncounted false (lex "LIMIT 2 OFFSET `q`".toList) = ["q"] := by decide +kernel
example : unknownIn [("b", "1")] ["a", "b"] "'a' || A || b || c" = ["a"] := by decide +kernel
example : guessText [] "CONCAT('t', 7)" = some "t7" ∧ guessText [] "CONCAT('t', 007)" = none := by decide +kernel
example : dropsTemporary (solid (lex "DROP TABLE IF EXISTS tmp".toList)) = true ∧ dropsTemporary (solid (lex "DROP TABLE `p.d.t`".toList)) = false ∧
    dropsTemporary (solid (lex "DROP TABLE d.t".toList)) = false := by decide +kernel
example : (fill [(none, "v1"), (none, "v2")] .plain 0 (lex "SELECT '?', ? -- ?\n, @@x, ?".toList)).map String.ofList =
    some "SELECT '?',  `v1`  -- ?\n, @@x,  `v2` " := by decide +kernel
example : fill [(none, "v1")] .plain 0 (lex "SELECT 1".toList) = none := by decide +kernel
#guard (lex "SELECT `flowtract_i\\x66_1`".toList).any maybeOwn && !(lex "SELECT `a b`, '\\n', x".toList).any maybeOwn

end Flowtract.GoogleSql.Tree.Dynamic
