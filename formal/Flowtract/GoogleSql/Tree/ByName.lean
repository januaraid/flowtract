import Flowtract.GoogleSql.Tree.Constant

/-!
# Flowtract.GoogleSql.Tree.ByName — a statement that reads the result of a call by the names of its columns

The documentation of ML.PREDICT and of the functions like it names the columns of the result and says nothing
about their order. A contract can leave the order open, too (no `placement`). Then the analyzer is told one order,
and the statement must give the same result in every other one.

The order of the columns of a result reaches a statement in two ways only: by a query that lists them without
naming them (`SELECT *`, `SELECT x.*`, a query without SELECT, a pipe operator, INSERT ROW), and by a row that is
used as one value (`TO_JSON_STRING(x)`), which the analyzer writes as a struct of all columns, also behind an operator that hands columns on (PIVOT). `byName` looks at the
words of the statement for the first, `wholeRow` at the answer of the analyzer for the second.

**What is looked at.** The words are sorted by the parentheses they stand in. Only the level that holds the call in its
own FROM clause can see its result: its star, the star with a qualifier (`x.*`) also inside the subqueries of
that level. A level that lists its columns by name hands on an order of its own, so the levels around it are free.
Whatever is not understood counts as a use of the order. That nothing else in GoogleSQL depends on the order
of the columns of a range variable is trusted (`Flowtract.TrustBoundary`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: 文の、1 組の括弧の中。`own` はその中に直接ある語（後ろから）、`calls` はその中の FROM 句に、列の順序の決まっていない呼び出しが直接あるか、
`star` は `x.*` がその中（内側の括弧も含む）にあるか、`argument` は、括弧の中身がそのような呼び出しの引数か。 -/
structure Paren where
  own : List Token := []
  calls : Bool := false
  star : Bool := false
  argument : Bool := false

/-- A word that cannot be a keyword is marked, so that no comparison with a keyword finds it.

意味: 文の字句の並び。逆引用符で囲んだ名前と、`.` の直後の語は、キーワードではないので、頭に `` ` `` を付ける。引用符か注釈が閉じていないか、逆引用符の中に `\` があれば「なし」。
`point` は、直前の字句が `.` であるか。

例: ``x.select, `from` `` の語は、`X`、`` `SELECT ``、`` `FROM ``。 -/
def marked (point : Bool) : List Lex.Piece → Option (List Token)
  | [] => some []
  | p :: ps =>
    if p.kind == .broken || p.kind == .name && p.chars.contains '\\' then none
    else match token? p with
      | none => marked point ps
      | some (.word w) => (marked false ps).map (.word (if point || p.kind == .name then "`" ++ w else w) :: ·)
      | some t => (marked (t == .sign '.') ps).map (t :: ·)

/-- 意味: 印（`marked`）を除いた語。 -/
def unmarked (w : String) : String := if w.startsWith "`" then (w.drop 1).toString else w

/-- 意味: 開き括弧の直前に書かれた名前を、大文字で。語は後ろから並ぶ。 -/
def nameBefore : List Token → String
  | .word w :: .sign '.' :: rest => nameBefore rest ++ "." ++ unmarked w
  | .word w :: _ => unmarked w
  | _ => ""

/-- 意味: `*` が掛け算の記号であること。直前の語（`before`、後ろから）が値の終わりである。`@` の後の語は、パラメーターともヒントとも決めない。 -/
def isTimes : List Token → Bool
  | .word _ :: .sign '@' :: _ => false
  | .word w :: _ => w ∉ ["SELECT", "DISTINCT", "ALL", "STRUCT", "VALUE", "AS"]
  | .quoted _ :: _ | .sign ')' :: _ | .sign ']' :: _ => true
  | _ => false

/-- 意味: 列を名前で挙げずに並べる `*` があること。語は後ろから並ぶ。 -/
def hasStar : List Token → Bool
  | [] => false
  | .sign '*' :: before => !isTimes before || hasStar before
  | _ :: before => hasStar before

/-- 意味: パイプ演算子 `|>` か、`SELECT WITH`、`SELECT AS 型名` があること。語は後ろから並ぶ。 -/
def hasOther : List Token → Bool
  | [] => false
  | .sign '>' :: .sign '|' :: _ => true
  | .word "WITH" :: .word "SELECT" :: _ => true
  | .word w :: .word "AS" :: .word "SELECT" :: before => w ∉ ["STRUCT", "VALUE"] || hasOther before
  | _ :: before => hasOther before

/-- 意味: FROM 句の数。`IS DISTINCT FROM` は数えない。語は後ろから並ぶ。 -/
def fromClauses : List Token → Nat
  | [] => 0
  | .word "FROM" :: .word "DISTINCT" :: before => fromClauses before
  | .word "FROM" :: before => fromClauses before + 1
  | _ :: before => fromClauses before

/-- 意味: 括弧の中が、その中の呼び出しの列を名前だけで読む問い合わせであること。 -/
def Paren.named (p : Paren) : Bool :=
  let selects := p.own.count (.word "SELECT")
  0 < selects && fromClauses p.own ≤ selects && !p.star && !hasStar p.own && !hasOther p.own

/-- 意味: 文を左から読む途中の状態。開いている括弧（内側から）、見つけた呼び出しの数、順序に依る所が無かったか。 -/
structure Levels where
  opened : List Paren := []
  here : Paren := {}
  found : Nat := 0
  ok : Bool := true

/-- 意味: 語を 1 つ読む。`fns` は、列の順序の決まっていない関数の名前（大文字）。 -/
def Levels.step (fns : List String) (l : Levels) : Token → Levels
  | .sign '(' =>
    if nameBefore l.here.own ∈ fns then
      { l with opened := { l.here with calls := true } :: l.opened, here := { argument := true }, found := l.found + 1 }
    else { l with opened := l.here :: l.opened, here := {} }
  | .sign ')' =>
    match l.opened with
    | [] => { l with ok := false }
    | outer :: rest =>
      -- a join in parentheses has neither SELECT nor FROM: its columns are seen by the query around it
      let join := l.here.calls && !l.here.own.contains (.word "SELECT") && !l.here.own.contains (.word "FROM") && !l.here.argument
      { l with
        opened := rest
        here := { outer with own := .sign ')' :: outer.own, calls := outer.calls || join, star := outer.star || (l.here.star && !l.here.argument) }
        ok := l.ok && (!l.here.calls || join || l.here.named) }
  | t =>
    let star := match t, l.here.own with
      | .sign '*', .sign '.' :: _ => true
      | _, _ => false
    { l with here := { l.here with own := t :: l.here.own, star := l.here.star || star } }

/-- 意味: 文 `sql` が、`fns` の関数の呼び出し `n` 個の結果を、列の名前だけで読むこと。呼び出しを `n` 個見つけられなければ偽。 -/
def byName (fns : List String) (n : Nat) (sql : String) : Bool :=
  match marked false (Lex.lex sql.toList) with
  | none => false
  | some ts =>
    let l := ts.foldl (Levels.step (fns.map (·.toUpper))) {}
    l.ok && l.opened.isEmpty && l.found = n && (!l.here.calls || l.here.named)

mutual
/-- 意味: 答えの中の、どの深さにあるものも含めた、型 `k` のメッセージのすべて。例: 構造体を作る式。 -/
def messagesOf (k : String) : Msg → List Msg
  | .mk t fs => (if t = k then [.mk t fs] else []) ++ messagesOfF k fs
def messagesOfF (k : String) : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => messagesOfV k vs ++ messagesOfF k rest
def messagesOfV (k : String) : List Val → List Msg
  | [] => []
  | .msg m :: vs => messagesOf k m ++ messagesOfV k vs
  | _ :: vs => messagesOfV k vs
end

/-- 意味: 列（`ResolvedColumnProto`）の名前。小文字にそろえる。 -/
def columnName (m : Msg) : Option String := match m.get? "name" with
  | some [.str s] => some s.toLower
  | _ => none

/-- 意味: 走査が並べる列の名前。読めなければ「なし」。 -/
def scanColumns (c : Msg) : Option (List String) := do
  let p ← oneMsg c "parent"
  ((p.get? "column_list").getD []).mapM fun | .msg m => columnName m | _ => none

/-- 意味: 構造体を作る式 `s` の要素ごとの名前。型が述べる要素の名前と、要素が列そのものなら、その列の名前。どちらも小文字にそろえる。 -/
def fieldNames (s : Msg) : List (List String) :=
  let typed := ((((oneMsg s "parent").bind (oneMsg · "type")).bind (oneMsg · "struct_type")).bind (·.get? "field")).getD []
  let named := typed.map fun
    | .msg f => (match f.get? "field_name" with
      | some [.str n] => [n.toLower]
      | _ => [])
    | _ => []
  let columns := ((s.get? "field_list").getD []).map fun
    | .msg e => ((oneMsg e "resolved_column_ref_node").bind (oneMsg · "column") |>.bind columnName).toList
    | _ => []
  (List.range (max named.length columns.length)).map fun i => named.getD i [] ++ columns.getD i []

/-- 意味: 列（`ResolvedColumnProto`）の番号。 -/
def columnNumber (m : Msg) : Option Int := match m.get? "column_id" with
  | some [.int i] => some i
  | _ => none

/-- 意味: `WITH` の問い合わせの結果を読む走査の、列の番号のすべて。そのような走査は、読むたびに新しい番号の列を、問い合わせの SELECT に書かれた順に作る。 -/
def writtenOrder (m : Msg) : List Int := (messagesOf "googlesql.ResolvedWithRefScanProto" m).flatMap fun r =>
  ((((oneMsg r "parent").bind (·.get? "column_list")).getD []).filterMap fun | .msg c => columnNumber c | _ => none)

/-- 意味: 構造体を作る式 `s` の要素ごとに、番号が `ids` にある列そのものであること。 -/
def plainFields (ids : List Int) (s : Msg) : List Bool := ((s.get? "field_list").getD []).map fun
  | .msg e => ((oneMsg e "resolved_column_ref_node").bind (oneMsg · "column") |>.bind columnNumber).any ids.contains
  | _ => false

/-- **No operator is named here.** Whatever hands on the columns of a call without listing them (a range variable, PIVOT, UNPIVOT) keeps their names, and the order of the call can
be seen in a struct only if two of them are in it. So a struct with two such names is refused, also one the author wrote field by field. Only a column of a `WITH` query does not count: where a
statement shows no star of the call (`byName`), the select list of that query, and so the order of its columns, is written by the author.

意味: 答え `m` の中に、呼び出し `c` の結果の 2 つ以上の列の名前を要素に持つ構造体を作る式があること。その要素の順序は、結果の列の順序でありうる。`WITH` の問い合わせの結果の列は数えない。その順序は、書いた人の SELECT が決める。 -/
def wholeRow (m c : Msg) : Bool := match scanColumns c with
  | none => true
  | some cols =>
    let ids := writtenOrder m
    (messagesOf "googlesql.ResolvedMakeStructProto" m).any fun s =>
      2 ≤ (((fieldNames s).zipIdx).filter fun l => l.1.any cols.contains && !(plainFields ids s)[l.2]?.getD false).length

/-! ## Cases -/

private def reads (sql : String) (n : Nat := 1) : Bool := byName ["ML.PREDICT"] n sql

example : reads "SELECT id, score FROM ML.PREDICT(MODEL m, (SELECT * FROM t))" = true := by decide +kernel
example : reads "SELECT * FROM ML.PREDICT(MODEL m, TABLE t)" = false := by decide +kernel
example : reads "SELECT id, * EXCEPT (id) FROM ML.PREDICT(MODEL m, TABLE t)" = false := by decide +kernel
example : reads "SELECT p.* FROM ml.predict(MODEL m, TABLE t) AS p" = false := by decide +kernel
example : reads "SELECT id, (SELECT AS STRUCT p.*) FROM ML.PREDICT(MODEL m, TABLE t) AS p" = false := by decide +kernel
example : reads "WITH p AS (SELECT id, score FROM `ML`.PREDICT(MODEL m, TABLE t)) SELECT * FROM p" = true := by decide +kernel
example : reads "WITH p AS (SELECT * FROM ML.PREDICT(MODEL m, TABLE t)) SELECT id FROM p" = false := by decide +kernel
example : reads "SELECT * FROM (ML.PREDICT(MODEL m, TABLE t) AS p JOIN u ON p.id = u.id)" = false := by decide +kernel
example : reads "SELECT u.id FROM (ML.PREDICT(MODEL m, TABLE t) AS p JOIN u ON p.id = u.id)" = true := by decide +kernel
example : reads "SELECT id, 2 * score * 100, COUNT(*) FROM ML.PREDICT(MODEL m, TABLE t) GROUP BY 1, 2" = true := by decide +kernel
example : reads "FROM ML.PREDICT(MODEL m, TABLE t)" = false := by decide +kernel
example : reads "SELECT a, b FROM t UNION ALL (FROM ML.PREDICT(MODEL m, TABLE t))" = false := by decide +kernel
example : reads "SELECT a FROM t UNION ALL FROM ML.PREDICT(MODEL m, TABLE t)" = false := by decide +kernel
example : reads "SELECT id FROM t WHERE id IN (SELECT id FROM ML.PREDICT(MODEL m, TABLE t)) -- SELECT *" = true := by decide +kernel
example : reads "SELECT a, b AS `SELECT` FROM t UNION ALL FROM ML.PREDICT(MODEL m, TABLE t)" = false := by decide +kernel
example : reads "SELECT a, u.select FROM u UNION ALL FROM ML.PREDICT(MODEL m, TABLE t)" = false := by decide +kernel
example : reads "SELECT a, b `distinct` FROM t UNION ALL FROM ML.PREDICT(MODEL m, TABLE t)" = false := by decide +kernel
example : reads "SELECT @5 * FROM ML.PREDICT(MODEL m, TABLE t)" = false := by decide +kernel
example : reads "SELECT AS STRUCT * FROM ML.PREDICT(MODEL m, TABLE t)" = false := by decide +kernel
example : reads "MERGE d.t USING ML.PREDICT(MODEL m, TABLE t) p ON FALSE WHEN NOT MATCHED THEN INSERT ROW" = false := by decide +kernel
example : reads "SELECT id FROM ML.PREDICT(MODEL m, (SELECT * FROM ML.PREDICT(MODEL n, TABLE t)))" 2 = false := by decide +kernel

end Flowtract.GoogleSql.Tree
