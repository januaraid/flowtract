import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.GoogleSql.Tree.Rule
import Flowtract.GoogleSql.Tree.Constant
import Flowtract.GoogleSql.Tree.Script.Flag
import Flowtract.GoogleSql.Tree.Script.Loops
import Flowtract.GoogleSql.Tree.Script.Dynamic
import Flowtract.GoogleSql.Core.Contract
import Flowtract.GoogleSql.Routine
import Flowtract.Schema
import Flowtract.GoogleSql.Core.Builtin.Time.Zone

/-!
# Flowtract.GoogleSql.Tree.Script.Items — the statements of a script, one by one

The analyzer resolves one statement at a time and knows no script variable. It also parses a whole script
(`Analyzer.scriptRequest`); the answer is the syntax tree, with the place of every node in the text, in bytes. `Script.items`
cuts the text at these places. The text of a statement goes to the analyzer as it is written; for DECLARE and SET a SELECT is
written that computes the value.

* `DECLARE x T DEFAULT e` and `SET x = e` become `SELECT CAST(e AS T), (e)`. The documents say that the value is coerced to the type of
  the variable. CAST converts more than coercion does, so the last column says which type `e` has by itself (`measuredText`), and a value of a
  type that is not coerced to T is refused (`Stmt.measured`). A constant without a type of its own is coerced to more types: '2020-01-01' to DATE, 1.6 to NUMERIC, [] to every array, the
  fields of a STRUCT one by one (`Lit.adapts`; observed). A computed STRUCT goes by the places of its fields, whatever their names are, and their types have to agree (`alike`). BigQuery refuses `SET a = '5'` and `SET a = 1.6` for an INT64 as well, but only when the statement is run
  (observed), so the validity of the script does not exclude them. Where both convert, they give the same value.
* A length, a precision or a scale in T limits every value that is assigned: a value that is too long or too large is an error, and decimals are
  rounded. CAST to T does the same. BigQuery takes no such type in a CAST, but the analyzer does, and this SELECT is made for the
  analyzer. `SET (a, b) = e` is refused for such a variable. Where `e` lists its fields it is computed with a CAST to the STRUCT of the types, and every
  field is coerced by itself (`Expr.assignable`); any other `e` is computed without one.
* `SET @@time_zone = e` changes the default time zone for the statements behind it (`Script.Zoned`). Written as one text that is certainly a name it is read from the text;
  every other `e` is refused for now (`zoneComputed`): no theorem says yet that the statements behind it mean what is written. An EXECUTE IMMEDIATE whose text is such a SET is read as this SET. It is refused in a procedure, and so is a CALL of a procedure of the script behind it: the
  documents do not say which zone holds inside and afterwards. Every other system variable is refused.
* `DECLARE x T` gives NULL; the SELECT is asked for the type only.
* `DECLARE x, y T DEFAULT e` computes `e` once for every variable. The documents do not say how often it is computed; for an
  expression with an open value (RAND) this permits also different values, which is the safe side for proofs. BigQuery was seen to give one value to
  all (a finite observation), so a counterexample that needs different ones may not happen there.
* **IF, CASE, RAISE and blocks with a handler** become a list of statements by `Control.Flow.flat`, which is proved to permit every outcome of the script
  (`Control.flat_permits`; `Control.flat_ok` for the other direction). A condition is written as `ASSERT NOT ((c) IS TRUE)` before a branch that ends with RAISE, and otherwise as two variables,
  `flowtract_if_<n>` for THEN and `flowtract_if_<n+1>` for ELSE. Under such a variable g every statement keeps its text and becomes a command
  under g (`Script.Item.gate`, `Script.Item.behind`, `Command.gated`): where g is not TRUE, no part of it is computed, a subquery in it included. A DECLARE with a value and the `x` of `CASE x`
  give NULL first (nothing that is run there reads it), unless the variable is there already, as in the second round of a loop. CREATE, DROP, ALTER, `SET @@time_zone`, an EXECUTE IMMEDIATE whose text is
  one of these or cannot be computed, a CALL that contracts describe and transactions are refused there. A
  column named like such a variable would hide it in a value; `Script.Item.read` refuses that (`hidesFlag`). The message of RAISE is not computed: the script
  fails with it or without it.
* `CASE x WHEN v THEN …` computes `x` once, into the variable `flowtract_case_<n>`, and then `v`, in the order of the clauses, as long as none was equal.
* **A part that never belongs to a successful run is not read** (a branch or a handler that ends with RAISE): the text is an item without effect, and `skippedNote` says so. For the statements of a FOR that does not turn, `unturnedNote` does.
* **Loops whose number of rounds is written in the script** are written out round by round (`Control.Prog.unroll`; `Control.unroll_ok`, `Control.loops_ok`): the text of a
  round is given to the analyzer once for every round.
  * `FOR x IN (SELECT … FROM UNNEST([…])) DO`: the elements are constants (`constantRows`). Every round begins with `SELECT STRUCT(v AS n, …)`, the value of `x`. No page
    says in which order UNNEST gives the elements, so two or more rounds are accepted only with `WITH OFFSET o ORDER BY o`, which fixes the order in the query (`unordered`, `rounds_order`).
  * WHILE, REPEAT, and LOOP with one `IF c THEN BREAK; END IF;` among its own statements, where `c` compares variables and whole numbers. How many rounds they take is computed
    from the text (`withRounds`), knowing DECLARE and SET of whole numbers only. **No established verification rests on this number**: the condition is asked in every round, as an ASSERT, and with a
    wrong number one of them fails, so that normal execution cannot be proved. A postcondition that is proved while normal execution is not does rest on it.
  * Every other loop is refused, and so are BREAK at another place, CONTINUE, labels, and RETURN in a loop.
* RETURN is accepted where nothing stands behind it in the script that it would skip; there it does nothing. What stands behind an IF or a CASE without an operand whose THEN part returns goes into its ELSE part (`onward`), so that
  a RETURN on the way is accepted, too, as long as one path only goes on, by the ELSE part. In a procedure that is called it is refused: BigQuery was seen to go on behind the CALL, but no page says so,
  and the written script may end there too (`Reference.World.Returns`); that both are covered is not finished.
* `BEGIN … END` without a handler is the same as its statements. The variables of a block end with it (`Shape.close`), so that a later
  block can declare the name again. A second declaration in the same block or in one inside it is refused, as in BigQuery, so that no
  name ever stands for two variables at one place. Behind the END no statement sees the variable until the name is declared again (`Cutting.ended`, `ended_hidden`), so a
  statement that reads it is refused, also in a branch that no run takes, where BigQuery does not look at it.
* **EXECUTE IMMEDIATE e USING …** whose text T can be computed from the script (`Dynamic.guessText`) becomes: `ASSERT (e) = 'T'`; one variable for every value of
  USING; and T itself, given to the analyzer like a statement that is written there. The assertion stands beside T always. So the run that goes on is one in which `e` has this value,
  and a wrong guess of Flowtract makes a proof of normal execution impossible. A counterexample, and a postcondition that is proved while normal execution is not, rest on the guess. T sees no variable of the script but those values (`Script.Item.hides`), as in BigQuery. With INTO,
  `SET x = (T)`; for several variables a temporary table takes the result of T first, which is read once for every variable. No row gives NULL and a second row is
  an error in both. A value of USING that is a column or a field of a STRUCT by itself is written so that the column has no name (`Dynamic.unnamed`), and one behind LIMIT or OFFSET as its number, with an ASSERT
  that it is this number (`Dynamic.counted`). BigQuery looks at T only when it runs it, so its validity is said again as a premise (`textNote`).
* **CREATE OR REPLACE PROCEDURE and CALL in one script.** The parser gives the statements of the body with their places in the text. A CALL becomes a DECLARE for every parameter
  (OUT: without a value), the statements of the body as they are written in the procedure, a SET of every OUT and INOUT argument to the parameter, and the end of
  these variables. The variables of the caller are hidden between them. The documents say that the caller sees the last value if the procedure ends successfully,
  and a run that does not has no result here. They also say that a temporary table made in the body stays visible to the caller, and that a temporary function
  ends with the procedure: the body may make the first and not the second.
* **A name of the caller in the body.** A parameter, or a variable the body declares, may have the name of a variable of the caller, which BigQuery leaves as it was (observed). The text of
  the body stays as it is written, so that the analyzer decides what a name means, a column before a variable. Before the body starts the value of the caller's variable is kept in a variable
  of Flowtract's own, and behind it the variable is declared anew with this value (`callPieces`, `backPieces`; `call_restores`). The value of such a parameter is computed before any of them
  is declared, and what an OUT parameter gives is taken before the variables of the caller come back.
* **CALL of a procedure that the script does not make, and a text that cannot be computed,** are external processing. They are refused unless the project declares **every effect** in contracts
  (`Core.Contract.effect`): which table gets which content, which variable which value. Before an EXECUTE IMMEDIATE of this kind, `ASSERT (e) IS NOT NULL` computes the text,
  so that a failure of `e` is not lost. The text is the first argument of the function of the contract, before the values of USING. `effectPieces` writes for each a statement that calls the function of the contract, so that nothing is
  known of the effect but what the contract says. An effect that is not declared cannot be seen here; that there is none is said as a premise with the names (`effectNote`).
* **BEGIN TRANSACTION and COMMIT** do nothing in a run that succeeds; between them only queries, statements that change rows, variables and temporary tables
  are accepted (`transactions`). A run that ends without COMMIT is rolled back, so every transaction has to be closed in the same script.
* **ROLLBACK** outside a branch: the rows of every table that the statements since BEGIN name as their target are kept in a temporary table at BEGIN and put back at ROLLBACK
  (`Saved`); the statements between them run and can fail. The names are found in the text; that no other table is written is checked when the statements are read (`Scope.undoing`). A transaction that makes, changes or drops a table or sets a variable before its ROLLBACK is refused (the documents do not say what becomes of the variable), and so is a
  ROLLBACK that is run on some paths only, unless its branch ends with RAISE. That the rows are the whole of what ROLLBACK puts back is trusted.

**What is proved and what is trusted.** The statements and conditions occur in the script in their order, and nothing but white space, comments,
`;` and the words of `structureWords` stands before, between and behind them (`items_cover`). A lost word of these
would not be noticed there: the structure they write is taken from the syntax tree. The rounds of a loop behind the first one have no text of their own; that they
repeat the right statements is taken from the syntax tree as well. That the places in the answer
are the ends of the statements, that the kind of a node and the structure are right, that BigQuery divides the text in the same way, and that
the queries written above mean the statement they stand for is trusted. So is, for a CALL, that the body has the meaning of a block with its own variables, and that the text of the script holds what the
procedure is when it is called.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)
open _root_.Flowtract.GoogleSql.Tree.Dynamic (guessText)

/-! ## The syntax tree -/

/-- 意味: 構文木の節の、文字列の中での場所（バイト）。親の節に書かれている。`fuel` は、たどる親の数。 -/
def spanOf : (fuel : Nat) → Msg → V (Nat × Nat)
  | 0, m => refuse (.inconsistent m.type "no place in the text")
  | n + 1, m =>
    match oneMsg m "parse_location_range", oneMsg m "parent" with
    | some r, _ =>
      match r.get? "start", r.get? "end" with
      | some [.int a], some [.int b] =>
        if 0 ≤ a ∧ a ≤ b then .ok (a.toNat, b.toNat) else refuse (.inconsistent m.type "a place with its end before its start")
      | _, _ => refuse (.inconsistent m.type "no place in the text")
    | none, some p => spanOf n p
    | none, none => refuse (.inconsistent m.type "no place in the text")

/-- The place of the only node in a choice of node kinds, which may be nested. -/
def spanIn : (fuel : Nat) → Msg → V (Nat × Nat)
  | 0, m => refuse (.inconsistent m.type "no node")
  | n + 1, .mk t fs =>
    match fs with
    | [(f, [.msg x])] => if f = "parent" then spanOf 16 (.mk t fs) else spanIn n x
    | _ => spanOf 16 (.mk t fs)

/-- 意味: 手続きの引数の向き。`given` は IN、`out` は OUT、`inout` は INOUT。 -/
inductive ParamMode where
  | given
  | out
  | inout
  deriving DecidableEq, Repr

/-- 意味: 手続きの引数の宣言。`type` は、書かれた型の場所。 -/
structure ProcParam where
  name : String
  mode : ParamMode
  type : Nat × Nat

/-- 意味: `EXECUTE IMMEDIATE`。`text` は文字列の式の場所、`into` は INTO の変数、`values` は、USING の値の場所と名前（無ければ順番で使う）。`start` は、文の始まり。 -/
structure Execute where
  text : Nat × Nat
  into : List String
  values : List ((Nat × Nat) × Option String)
  start : Nat

/-- 意味: スクリプトが作った手続きの呼び出し。`args` は、引数の式の場所。引数の宣言と同じ数。`locals` は、本体が宣言する変数の名前。 -/
structure ProcCall where
  name : String
  params : List ProcParam
  args : List (Nat × Nat)
  locals : List String

/-- 意味: 手続きの引数と、本体が宣言する変数の名前。 -/
def ProcCall.names (c : ProcCall) : List String := c.params.map (·.name) ++ c.locals

/-- 意味: FOR の行の値 1 つ。`at_` は、書かれた定数の場所。`number` は、`GENERATE_ARRAY` の要素で、書かれていない整数。`null` は、型の書かれていない配列にある NULL で、`type` は、同じ項目のほかの値の型。 -/
inductive Cell where
  | at_ (place : Nat × Nat)
  | number (i : Int)
  | null (type : String)

/-- 意味: 関数の本体に書かれた名前。名前の指すものの種類と、名前の組（`bodyNames`）。例: `FROM p.raw.orders` では `table` と `p.raw.orders`。 -/
abbrev BodyNames := List (String × String)

/-- 意味: 文の種類。`declare` の `type` は書かれた型の場所、`value` は DEFAULT の式の場所。`fields` は `SET (a, b) = e`。

* `change` — 行を変える文と、問い合わせ。INSERT、UPDATE、DELETE、MERGE、TRUNCATE、SELECT
* `other` — 読まない種類の文。`arm` は、構文木での種類
* `leave` — スクリプトの中の RETURN。後ろに文があれば、それを続く分岐に移した後のもので（`onward`）、何もしない。手続きの本体の中の RETURN は断る
* `subject` — `CASE x` の `x`。`value` は、式の場所
* `test` — IF、ELSEIF、WHEN の条件。`subject` は、`CASE x` の `x` の場所の始まり。`x` が無ければ「なし」
* `turn` — 繰り返しを続けるか、抜けるかの条件。回数は Flowtract が数えたもの（`withRounds`）なので、条件を確かめる ASSERT は、その数え方を確かめる（`guessed`）
* `row` — FOR の `rounds` 回のうち、`round` 回目（0 から）の分。変数 `name` に、項目の名前と、書かれた型の場所と、値の並び `fields` の STRUCT を入れる。`query` は、FOR の問い合わせの場所
* `unturned` — 変数 `name` の、1 回も繰り返さない FOR。中の文は実行されないので、読まない。`query` は、FOR の問い合わせの場所
* `close` — ブロックの終わり。`names` は、そこで終わる変数
* `execute` — `EXECUTE IMMEDIATE`
* `call` — スクリプトが作った手続きの呼び出しの始まり。`back` は、その終わり
* `outside` — スクリプトが作っていない手続きの呼び出し。`args` は、引数の式の場所、`start` は、文の始まり
* `defined` — 手続きを作る文。何もしない
* `routine` — 関数を作る文（CREATE FUNCTION）。`body` は、その本体に書かれた名前（`bodyNames`）
* `tableFunction` — 表関数を作る文。行も列も変えない。`body` は、その問い合わせに書かれた名前
* `transaction` — `BEGIN TRANSACTION`（`begins` が真）か、`COMMIT` か `ROLLBACK`。`undone` は、`ROLLBACK` で終わるトランザクションで、元に戻すテーブル。`COMMIT` で終わるなら
  「なし」。構文木から取り出すときは、`ROLLBACK` だけを空の並びとし、`undoneTransactions` がテーブルを書き入れる
* `zone` — `SET @@time_zone = e`。`value` は、式 `e` の場所
* `region` — 文の並びの全体 -/
inductive Shape where
  | statement (ddl : Bool)
  | change
  | declare (names : List String) (type value : Option (Nat × Nat))
  | set (name : String) (value : Nat × Nat)
  | fields (names : List String) (value : Nat × Nat)
  | other (arm : String)
  | leave
  | subject (value : Nat × Nat)
  | test (subject : Option Nat) (value : Nat × Nat)
  | turn (value : Nat × Nat)
  | row (name : String) (fields : List (String × Option (Nat × Nat) × Cell)) (query : Nat × Nat) (round rounds : Nat)
  | unturned (name : String) (query : Nat × Nat)
  | close (names : List String)
  | execute (x : Execute)
  | call (c : ProcCall)
  | back (c : ProcCall)
  | outside (name : String) (args : List (Nat × Nat)) (start : Nat)
  | defined (name : String)
  | routine (body : BodyNames)
  | tableFunction (name : String) (body : BodyNames)
  | transaction (begins : Bool) (undone : Option (List String))
  | zone (value : Nat × Nat)
  | region

/-- 意味: 構文木から取り出した部分 1 つ。`span` は、文の全体の場所。条件では、IF、ELSEIF、WHEN の語から条件の式の終わりまで。
`away` は、手続きの本体の文で、その場所が、手続きを作る文の中にあること。 -/
structure Part where
  shape : Shape
  span : Nat × Nat
  away : Bool

/-- 意味: 文 1 つだけのスクリプト。 -/
def onePart (s : Shape) (span : Nat × Nat) (away : Bool := false) : Control.Prog Part := .stmt ⟨s, span, away⟩ .done

/-- 意味: 文の並び `p` が、外側の分岐でない所で宣言する変数の名前。 -/
def declaredBy : Control.Prog Part → List String
  | .done => []
  | .stmt p r => (match p.shape with
    | .declare names _ _ => names
    | _ => []) ++ declaredBy r
  | .raise _ r => declaredBy r
  | .ifs _ _ _ _ _ r => declaredBy r
  | .guarded _ _ _ r => declaredBy r
  | .each _ _ r => declaredBy r
  | .loop _ _ _ _ r => declaredBy r

/-- 意味: 文の並び `p` が、どこかで宣言する変数の名前。FOR の変数と、中で呼び出す手続きの本体のものも入る。 -/
def everDeclared : Control.Prog Part → List String
  | .done => []
  | .stmt p r => (match p.shape with
    | .declare names _ _ => names
    | .row name .. => [name]
    | _ => []) ++ everDeclared r
  | .raise _ r => everDeclared r
  | .ifs _ _ _ y n r => everDeclared y ++ (everDeclared n ++ everDeclared r)
  | .guarded b _ h r => everDeclared b ++ (everDeclared h ++ everDeclared r)
  | .each rows b r => (rows.flatMap fun p => match p.shape with
    | .row name .. => [name]
    | _ => []) ++ (everDeclared b ++ everDeclared r)
  | .loop _ _ a b r => everDeclared a ++ (everDeclared b ++ everDeclared r)

/-- 意味: 1 つのブロックの文の並びの後に、そこで宣言した変数の終わりを加えたもの。 -/
def blockEnd (p : Control.Prog Part) : Control.Prog Part := p.append (onePart (.close (declaredBy p)) (0, 0))

/-- The kinds of statements that are given to the analyzer. -/
def plainStatements : List String :=
  ["ast_query_statement_node", "ast_ddl_statement_node", "ast_assert_statement_node", "ast_delete_statement_node", "ast_insert_statement_node",
    "ast_update_statement_node", "ast_truncate_statement_node", "ast_merge_statement_node", "ast_grant_statement_node", "ast_revoke_statement_node"]

/-- 意味: `plainStatements` のうち、行だけを変える文と、何も変えない問い合わせ。条件が付いていれば、文ごと行わないことにできる（`Command.gated`）。 -/
def changingStatements : List String :=
  ["ast_query_statement_node", "ast_insert_statement_node", "ast_update_statement_node", "ast_delete_statement_node", "ast_truncate_statement_node", "ast_merge_statement_node"]

def identifier (m : Msg) : V String :=
  match m.get? "id_string" with
  | some [.str s] => .ok s
  | _ => refuse (.inconsistent m.type "a name without its text")

def identifiers (m : Option Msg) : V (List String) :=
  match m.bind (·.get? "identifier_list") with
  | some vs => mapV (fun | .msg x => identifier x | _ => refuse (.inconsistent "ASTIdentifierListProto" "a name that is no message")) vs
  | none => refuse (.inconsistent "ASTIdentifierListProto" "no names")

def spanIf (m : Option Msg) : V (Option (Nat × Nat)) :=
  match m with
  | some x => (spanIn 8 x).map some
  | none => .ok none

/-- 意味: 節 `m` の項目 `field` にある、文の並び。項目が無ければ、答えの不整合として断る。 -/
def bodyOf (m : Msg) (field : String) : V (List Val) :=
  match oneMsg m field with
  | some l => .ok ((l.get? "statement_list").getD [])
  | none => refuse (.inconsistent m.type "no statements")

/-- The place of a list of statements, from the first to the last. An empty list has none; its place is never used, because an empty list does not fail.

意味: 文の並びの、最初の文の始まりから最後の文の終わりまで。 -/
def regionOf (vs : List Val) (away : Bool) : V Part :=
  match vs.head?, vs.getLast? with
  | some (.msg a), some (.msg b) => do .ok ⟨.region, ((← spanIn 8 a).1, (← spanIn 8 b).2), away⟩
  | _, _ => .ok ⟨.region, (0, 0), away⟩

/-- 意味: 文の並び `p` に、RETURN があること。繰り返しの中では、RETURN を断るので、見ない。 -/
def returnsIn : Control.Prog Part → Bool
  | .done => false
  | .stmt p r => (p.shape matches .leave) || returnsIn r
  | .raise _ r | .each _ _ r | .loop _ _ _ _ r => returnsIn r
  | .ifs _ _ _ y n r => returnsIn y || returnsIn n || returnsIn r
  | .guarded b _ h r => returnsIn b || returnsIn h || returnsIn r

/-- A RAISE of a procedure that is called does not count (`Part.away`): on the written side the CALL is one statement (`Code.call`).

意味: 文の並び `p` が、分岐として、後ろの文に決して進まないと、形から分かること。どこかで必ず RETURN か RAISE に着く。書かれたスクリプトの側の `Reference.Code.quits` と同じである（`Reference.Gathers.quits`）。 -/
def quitsIn : Control.Prog Part → Bool
  | .stmt p r => p.shape matches .leave || quitsIn r
  | .raise p r => !p.away || quitsIn r
  | .ifs _ _ _ y n r => ((returnsIn y || returnsIn n) && quitsIn y && quitsIn n) || quitsIn r
  | .guarded _ _ _ r | .each _ _ r | .loop _ _ _ _ r => quitsIn r
  | .done => false

/-- 意味: 文の並び `p` の最初の文が、分岐に RETURN のある IF であること。`CASE x` の後にあれば、その `CASE x` の WHEN に RETURN がある。 -/
def turnsBack : Control.Prog Part → Bool
  | .ifs _ _ _ y n _ => returnsIn y || returnsIn n
  | _ => false

/-- 意味: 場所 `a` から、後ろの場所 `b` の終わりまで。`a` に文が無ければ `b`。 -/
def Part.upTo (a b : Part) : Part := if a.span == (0, 0) then b else { a with span := (a.span.1, b.span.2) }

/-- **The statements `q` behind `p`, where `p` has a RETURN on the way.** `IF c THEN RETURN; END IF; q` is `IF c THEN RETURN; ELSE q END IF`: `q` goes into the branch that goes on, which is the ELSE part, because the places of the statements stay in
the order of the text. `none`: another form, which is refused: no branch or two go on, the THEN part goes on, or the RETURN stands in a block, a handler or a `CASE x` with statements behind it (behind a `CASE x` its variable is gone, so what follows
cannot go into it). `Reference.gathers_trail`: where the written script has a RETURN on the way, what this makes has the shape of the script without RETURN (`Reference.Code.trail`), of which `Reference.run_trail` says that every run of the
written script is one of it.

意味: 途中に RETURN のある並び `p` の後に、`q`（その場所は `place`）を続けたもの。RETURN で終わらない ELSE の側に `q` を移す。RETURN が無ければ、そのまま続ける。 -/
def onward (place : Part) (q : Control.Prog Part) : Control.Prog Part → Option (Control.Prog Part)
  | .done => some q
  | .stmt a r => if a.shape matches .leave || (a.shape matches .subject _ && turnsBack r) then none else (onward place q r).map (.stmt a)
  | .raise a r => if a.away then (onward place q r).map (.raise a) else none
  | .ifs c y n yes no r =>
    if returnsIn yes || returnsIn no then
      match r with
      | .done => if quitsIn yes && !quitsIn no then (onward place q no).map fun k => .ifs c y (n.upTo place) yes k .done else none
      | _ => none
    else (onward place q r).map (.ifs c y n yes no)
  | .guarded b h hd r => if returnsIn b || returnsIn hd then none else (onward place q r).map (.guarded b h hd)
  | .each rows b r => (onward place q r).map (.each rows b)
  | .loop k d a b r => (onward place q r).map (.loop k d a b)

/-- 意味: 文の並びを、`read` で 1 つずつ読んで、つないだもの。`read` には、そこの RETURN がスクリプトを終わらせるだけかどうかも渡す。`last` は、並びが、繰り返しとハンドラーの中でも、手続きの本体でもないこと。
途中に RETURN のある文の後ろの文は、`onward` でつなぐ。つなげなければ断る。 -/
def listFlow (read : Bool → Msg → V (Control.Prog Part)) (last : Bool) : List Val → V (Control.Prog Part)
  | [] => .ok .done
  | .msg z :: vs => do
    let p ← read last z
    let q ← listFlow read last vs
    if vs.isEmpty || !returnsIn p then .ok (p.append q)
    else match onward (← regionOf vs false) q p with
      | some x => .ok x
      | none => refuse (.value "script" "RETURN" "a RETURN with statements behind it that it would skip, in this form"
          "IF … THEN RETURN; END IF; before these statements, with every path of the THEN part ending with RETURN or RAISE (turn the condition around if the ELSE part returns; write CASE WHEN x = … for CASE x WHEN …); or IF around the statements")
  | _ :: _ => refuse (.inconsistent "ASTStatementListProto" "a statement that is no message")

/-- 意味: 条件 1 つと、それが成り立つときに実行する文。`place` は、IF、ELSEIF、WHEN の語から始まる節。 -/
structure Branch where
  place : Msg
  condition : Msg
  body : List Val

def clauseOf (body : String) : Val → V Branch
  | .msg m =>
    match oneMsg m "condition" with
    | some c => (bodyOf m body).map fun b => (⟨m, c, b⟩ : Branch)
    | none => refuse (.inconsistent m.type "no condition")
  | _ => refuse (.inconsistent "ASTScriptStatementProto" "a clause that is no message")

/-- 意味: 条件を順に調べ、最初に成り立ったものの文を実行するスクリプト。どれも成り立たなければ `els` を実行する。2 つ目の結果は、その全体の場所。 -/
def ladder (read : Bool → Msg → V (Control.Prog Part)) (last away : Bool) (subject : Option Nat) (els : List Val) : List Branch → V (Control.Prog Part × Part)
  | [] => both (listFlow read last els) (regionOf els away)
  | c :: cs => do
    let start ← spanOf 16 c.place
    let value ← spanIn 8 c.condition
    let y ← regionOf c.body away
    let x ← both (listFlow read last c.body) (ladder read last away subject els cs)
    .ok (.ifs ⟨.test subject value, (start.1, value.2), away⟩ y x.2.2 x.1 x.2.1 .done,
      ⟨.region, (start.1, max value.2 (max y.span.2 x.2.2.span.2)), away⟩)

/-- 意味: 節 `m` の項目 `list` の中の、項目 `clauses` の並び。項目が無ければ、空。 -/
def clausesIn (m : Msg) (list clauses : String) : List Val := ((oneMsg m list).bind (·.get? clauses)).getD []

/-! ### Procedures and texts -/

/-- 意味: スクリプトが作る手続き。`start` は、作る文の始まり。`body` は、本体の文。 -/
structure Procedure where
  name : String
  params : List ProcParam
  body : List Val
  start : Nat

/-- 意味: 文を読むときに、周りについて知っていること。`procedures` は、スクリプトが作る手続きの全部。`call` は、手続きの本体を読んでいるとき、いちばん外側の
呼び出しの始まり。`stack` は、いま本体を読んでいる手続き。 -/
structure Around where
  procedures : List Procedure
  call : Option Nat
  stack : List String

/-- 意味: 手続きの本体を読んでいること。 -/
def Around.away (w : Around) : Bool := w.call.isSome

/-- 意味: 呼び出しのときに `name` である手続き。いちばん外側の呼び出しより前で、最後に作ったもの。`start` は、いま読んでいる呼び出しの始まり。 -/
def Around.find? (w : Around) (name : String) (start : Nat) : Option Procedure :=
  (w.procedures.filter fun q => q.name == name && q.start < w.call.getD start).getLast?

/-- 意味: 名前の、最後の `.` より後ろ。小文字にする。 -/
def lastName (n : String) : List Char := ((n.toList.reverse.takeWhile (· != '.')).reverse).map Char.toLower

/-- A name without a dataset goes to the default dataset, which is not known here. So it can be every procedure with this last name.

意味: 2 つの名前が、同じ手続きを指しうること（`mayName`）。データセットの無い名前は、最後の部分が同じ、どの名前とも同じでありうる。大文字と小文字は区別しない。 -/
def sameProcedure (a b : String) : Bool :=
  mayName a b || (lastName a == lastName b && ((routineParts a).length == 1 || (routineParts b).length == 1))

/-- 意味: `find?` が選ぶ範囲で、`name` と同じ手続きを指しうるのに、書き方が違う名前で作った手続きの名前。無ければ「なし」。 -/
def Around.respelled? (w : Around) (name : String) (start : Nat) : Option String :=
  (w.procedures.find? fun q => q.start < w.call.getD start && sameProcedure q.name name && q.name != name).map (·.name)

/-- 題名: 呼び出しより前に作った手続きのうち、呼び出しの名前と同じ手続きを指しうるものは、断られなければ、どれも呼び出しと同じ書き方の名前を持つ

変数:
* `w` — 周りについて知っていること
* `name` — 呼び出しに書かれた名前
* `start` — 呼び出しの始まり
* `q` — スクリプトが作る手続き -/
theorem respelled_none {w : Around} {name : String} {start : Nat} (h : w.respelled? name start = none) {q : Procedure} (hq : q ∈ w.procedures)
    (hs : q.start < w.call.getD start) (hn : sameProcedure q.name name = true) : q.name = name := by
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) q hq
  simpa [hs, hn] using this

example : sameProcedure "mart.p" "x.mart.P" = true ∧ sameProcedure "p" "mart.p" = true ∧ sameProcedure "a.mart.p" "b.mart.p" = false ∧ sameProcedure "mart.p" "mart.q" = false := by
  decide +kernel

/-- 意味: 手続き `q` の本体を読むときの周り。 -/
def Around.enter (w : Around) (q : Procedure) (start : Nat) : Around := { w with call := some (w.call.getD start), stack := q.name :: w.stack }

/-- 意味: `.` でつないだ名前。 -/
def pathText (m : Option Msg) : V String :=
  match m.bind (·.get? "names") with
  | some vs => (mapV (fun | .msg x => identifier x | _ => refuse (.inconsistent "ASTPathExpressionProto" "a name that is no message")) vs).map (".".intercalate ·)
  | none => refuse (.inconsistent "ASTPathExpressionProto" "no names")

/-- 意味: CALL の引数の式の場所。式でない引数（テーブルやモデル）は断る。 -/
def argumentOf : Val → V (Nat × Nat)
  | .msg m => match oneMsg m "expr" with
    | some e => spanIn 8 e
    | none => refuse (.value "script" "CALL" "an argument that is no expression" "expressions")
  | _ => refuse (.inconsistent "ASTCallStatementProto" "an argument that is no message")

/-- 意味: `EXECUTE IMMEDIATE` の部分を取り出す。 -/
def executeOf (m : Msg) (start : Nat) : V Execute :=
  match oneMsg m "sql" with
  | none => refuse (.inconsistent m.type "no text")
  | some e => do
    let into ← match oneMsg m "into_clause" with
      | some c => identifiers (oneMsg c "identifiers")
      | none => .ok []
    let values ← mapV (fun
      | .msg a => match oneMsg a "expression" with
        | some v => do
          let name ← match oneMsg a "alias" with
            | some n => match oneMsg n "identifier" with
              | some i => (identifier i).map some
              | none => refuse (.inconsistent n.type "no name")
            | none => .ok none
          .ok ((← spanIn 8 v, name) : (Nat × Nat) × Option String)
        | none => refuse (.inconsistent a.type "no expression")
      | _ => refuse (.inconsistent "ASTExecuteUsingClauseProto" "a value that is no message")) (((oneMsg m "using_clause").bind (·.get? "arguments")).getD [])
    .ok ⟨← spanIn 8 e, into, values, start⟩

/-- 意味: 手続きを作る文の節。ほかの文では「なし」。`m` は、DDL の文の節の中身。 -/
def procedureNode (m : Msg) : Option Msg := (oneMsg m "ast_create_statement_node").bind (oneMsg · "ast_create_procedure_statement_node")

/-- 意味: 表関数を作る文の節（`CREATE TABLE FUNCTION`）の、関数に共通の部分。ほかの文では「なし」。`m` は、DDL の文の節の中身。 -/
def tableFunctionNode (m : Msg) : Option Msg :=
  (((oneMsg m "ast_create_statement_node").bind (oneMsg · "ast_create_function_stmt_base_node")).bind (oneMsg · "ast_create_table_function_statement_node")).bind (oneMsg · "parent")

/-- 意味: 関数を作る文の節（`CREATE FUNCTION`）。ほかの文では「なし」。`m` は、DDL の文の節の中身。 -/
def functionNode (m : Msg) : Option Msg :=
  ((oneMsg m "ast_create_statement_node").bind (oneMsg · "ast_create_function_stmt_base_node")).bind (oneMsg · "ast_create_function_statement_node")

/-- 意味: 手続きの引数の宣言 1 つ。 -/
def paramOf : Val → V ProcParam
  | .msg m => do
    let mode ← match m.get? "procedure_parameter_mode" with
      | none | some [.enum "NOT_SET"] | some [.enum "IN"] => .ok ParamMode.given
      | some [.enum "OUT"] => .ok .out
      | some [.enum "INOUT"] => .ok .inout
      | _ => refuse (.inconsistent m.type "an unknown mode")
    match oneMsg m "name", oneMsg m "type" with
    | some i, some t => do .ok ⟨← identifier i, mode, ← spanIn 8 t⟩
    | _, _ => refuse (.value "script" "CREATE PROCEDURE" "a parameter without a name or with ANY TYPE" "parameters with a name and a type")
  | _ => refuse (.inconsistent "ASTFunctionParametersProto" "a parameter that is no message")

/-- 意味: 作る文の節 `m` に、`TEMP` か `TEMPORARY` が書いてあること。 -/
def temporary (m : Msg) : Bool := ((oneMsg m "parent").bind (·.get? "scope")) matches some [.enum "TEMPORARY"]

/-- 意味: スクリプトの並びの文 1 つが作る手続き。ほかの文では空。SQL で書かれていて、OR REPLACE の付いたものだけを受け付ける。 -/
def procedureOf : Val → V (List Procedure)
  | .msg z =>
    match oneMsg z "ast_ddl_statement_node" with
    | none => .ok []
    | some x =>
      match procedureNode x with
      | none => .ok []
      | some m =>
        if !(match (oneMsg m "parent").bind (·.get? "is_or_replace") with | some [.bool true] => true | _ => false) then
          refuse (.value "script" "CREATE PROCEDURE" "without OR REPLACE" "CREATE OR REPLACE PROCEDURE; it is not known whether the procedure exists")
        else match oneMsg m "language", oneMsg m "code", oneMsg m "with_connection_clause", (oneMsg m "body").bind (oneMsg · "statement_list_node") with
          | none, none, none, some l => do
            let params ← mapV paramOf (((oneMsg m "parameters").bind (·.get? "parameter_entries")).getD [])
            if temporary m && !(← pathText (oneMsg m "name")).contains '.' then
              refuse (.value "script" "CREATE PROCEDURE" "TEMP, and a name without a dataset; BigQuery refuses it" "a name with its dataset")
            .ok [⟨← pathText (oneMsg m "name"), params, (l.get? "statement_list").getD [], (← spanIn 8 x).1⟩]
          | _, _, _, _ => refuse (.value "script" "CREATE PROCEDURE" "a procedure in another language than SQL, or without a body" "a procedure in SQL")
  | _ => .ok []

/-! ### Loops -/

/-- 意味: 繰り返しを並べて書いたときの、文と条件の数の上限。1 つの繰り返しの回数の上限でもある。 -/
def writtenLimit : Nat := 500

/-- 意味: 対応する文字列の無い、何もしない部分。 -/
def noPart : Part := ⟨.close [], (0, 0), false⟩

/-- 意味: 節 `m` に、`names` のほかの項目が無いこと。偽の印は数えない。 -/
def onlyFields (names : List String) (m : Msg) : Bool :=
  m.fields.all fun f => names.contains f.1 || f.2.all fun v => v matches .bool false

/-- 意味: 節 `m` の項目 `field` にある節の並び。 -/
def nodesIn (m : Msg) (field : String) : Option (List Msg) :=
  ((m.get? field).getD []).mapM fun v => match v with
    | .msg x => some x
    | _ => none

/-- 意味: 節 `m` の種類が `arm` なら、その中の節。`t` は、種類の選択の型。 -/
def armNode (t arm : String) (m : Msg) : Option Msg :=
  match armOf t m with
  | .ok (a, x) => if a = arm then some x else none
  | .error _ => none

/-- 意味: 式の節 `e` が、`NULL` とだけ書いた定数であること。 -/
def isNull (e : Msg) : Bool :=
  (((armNode "AnyASTExpressionProto" "ast_leaf_node" e).bind (armNode "AnyASTLeafProto" "ast_printable_leaf_node")).bind
    (armNode "AnyASTPrintableLeafProto" "ast_null_literal_node")).isSome

/-- 意味: 節 `m` の項目 `field` に書かれた別名。 -/
def aliasIn (m : Msg) (field : String) : Option String :=
  (oneMsg m field).bind fun a => (oneMsg a "identifier").bind fun i => (identifier i).toOption

/-- 意味: 符号の無い定数の種類。`NULL` とほかの型の定数では「なし」。 -/
def unsignedKind (e : Msg) : Option String :=
  match armNode "AnyASTExpressionProto" "ast_date_or_time_literal_node" e with
  | some d => (match d.get? "type_kind" with
    | some [.enum k] => some k
    | _ => none)
  | none => (armNode "AnyASTExpressionProto" "ast_leaf_node" e).bind fun l =>
    if (armNode "AnyASTLeafProto" "ast_string_literal_node" l).isSome then some "STRING"
    else if (armNode "AnyASTLeafProto" "ast_numeric_literal_node" l).isSome then some "NUMERIC"
    else if (armNode "AnyASTLeafProto" "ast_bignumeric_literal_node" l).isSome then some "BIGNUMERIC"
    else (armNode "AnyASTLeafProto" "ast_printable_leaf_node" l).bind fun p =>
      if (armNode "AnyASTPrintableLeafProto" "ast_int_literal_node" p).isSome then some "INT64"
      else if (armNode "AnyASTPrintableLeafProto" "ast_boolean_literal_node" p).isSome then some "BOOL"
      else if (armNode "AnyASTPrintableLeafProto" "ast_float_literal_node" p).isSome then some "FLOAT64"
      else none

/-- 意味: FOR の行の値に書ける定数の種類。文字列、整数と小数（負の数を含む）、`NUMERIC '…'`、真偽値、日付と時刻の定数。 -/
def constantKind (e : Msg) : Option String :=
  match armNode "AnyASTExpressionProto" "ast_unary_expression_node" e with
  | some u => (match u.get? "op", (oneMsg u "operand").bind unsignedKind with
    | some [.enum "MINUS"], some "INT64" => some "INT64"
    | some [.enum "MINUS"], some "FLOAT64" => some "FLOAT64"
    | _, _ => none)
  | none => unsignedKind e

/-- 意味: 配列の要素 1 つの、名前と値の並び。1 つ目は、STRUCT であること。 -/
def rowCells (e : Msg) : Option (Bool × List (Option String × Msg)) :=
  match armNode "AnyASTExpressionProto" "ast_struct_constructor_with_parens_node" e with
  | some s => (nodesIn s "field_expressions").map fun vs => (true, vs.map fun v => (none, v))
  | none => match armNode "AnyASTExpressionProto" "ast_struct_constructor_with_keyword_node" e with
    | some s =>
      if (oneMsg s "struct_type").isSome then none
      else (nodesIn s "fields").bind fun fs => (fs.mapM fun f => (oneMsg f "expression").map fun x => (aliasIn f "alias", x)).map fun vs => (true, vs)
    | none => some (false, [(none, e)])

/-- 意味: 引数の無い、単純な型の名前の場所。ほかの型では「なし」。 -/
def simpleType (e : Msg) : Option (Nat × Nat) := do
  let y ← armNode "AnyASTTypeProto" "ast_simple_type_node" e
  guard (onlyFields ["parent", "type_name"] y)
  (spanIn 8 e).toOption

/-- 意味: `ARRAY<T>[…]` の `T`。`T` が単純な型の名前なら、名前の無い項目 1 つ。`STRUCT` なら、項目ごとの、名前と、単純な型の場所。型が書かれていなければ、値なし。ほかの `T` は、
扱わない。 -/
def elementType (a : Msg) : Option (Option (Bool × List (Option String × (Nat × Nat)))) :=
  match oneMsg a "type" with
  | none => some none
  | some t => do
    guard (onlyFields ["parent", "element_type"] t)
    let e ← oneMsg t "element_type"
    match armNode "AnyASTTypeProto" "ast_struct_type_node" e with
    | none => (simpleType e).map fun p => some (false, [(none, p)])
    | some s => do
      guard (onlyFields ["parent", "struct_fields"] s)
      let fs ← (← nodesIn s "struct_fields").mapM fun f => do
        guard (onlyFields ["parent", "name", "type"] f)
        let n ← (identifier (← oneMsg f "name")).toOption
        some (some n, ← simpleType (← oneMsg f "type"))
      some (some (true, fs))

/-- 意味: `GENERATE_ARRAY` に整数の引数 `ds` を渡したときの、要素の並び。引数が 2 つか 3 つでないか、失敗するなら「なし」。 -/
def generatedBy : List Int → Option (List Int)
  | [a, b] => Core.ArrFact.steps a b 1
  | [a, b, d] => Core.ArrFact.steps a b d
  | _ => none

/-- 意味: 符号の無い整数の定数の値。書かれた数字から読む。16 進の数では「なし」。 -/
def digitsOf (e : Msg) : Option Nat := do
  let l ← armNode "AnyASTExpressionProto" "ast_leaf_node" e
  let i ← armNode "AnyASTPrintableLeafProto" "ast_int_literal_node" (← armNode "AnyASTLeafProto" "ast_printable_leaf_node" l)
  match (← oneMsg i "parent").get? "image" with
  | some [.str s] => s.toNat?
  | _ => none

/-- 意味: 整数の定数の値。符号は `-` だけ。 -/
def wholeOf (e : Msg) : Option Int := do
  guard (constantKind e == some "INT64")
  match armNode "AnyASTExpressionProto" "ast_unary_expression_node" e with
  | some u => (digitsOf (← oneMsg u "operand")).map fun n => -(n : Int)
  | none => (digitsOf e).map fun n => (n : Int)

/-- **GENERATE_ARRAY over whole numbers.** What is computed here is compared with what the analyzer's answer says (`Stmt.rounds`), also that there is no element.

意味: 式が、整数の定数についての `GENERATE_ARRAY` で、要素が `writtenLimit` 個までなら、要素の並び。 -/
def generatedCells (e : Msg) : Option (List Int) := do
  let c ← armNode "AnyASTExpressionProto" "ast_function_call_node" e
  let p ← oneMsg c "function"
  let ns ← (← nodesIn p "names").mapM fun i => (identifier i).toOption
  guard (ns.map (·.map Char.toUpper) == ["GENERATE_ARRAY"])
  let ds ← (← nodesIn c "arguments").mapM wholeOf
  let l ← generatedBy ds
  guard (decide (l.length ≤ writtenLimit))
  some l

/-- A NULL takes the type of the other values, and INT64 if there is none.

意味: 要素の並びの `i` 番目の項目にある、NULL でない最初の定数の種類。無ければ、BigQuery が NULL に与える `INT64`。 -/
def kindAt (cells : List (Bool × List (Option String × Msg))) (i : Nat) : String :=
  (cells.findSome? fun c => (c.2[i]?).bind fun v => constantKind v.2).getD "INT64"

/-- 意味: 日付と時刻の定数の種類では、前に付く `TYPE_` を除いた、型の名前。 -/
def kindType (k : String) : String := if "TYPE_".toList.isPrefixOf k.toList then String.ofList (k.toList.drop 5) else k

/-- 意味: 式が列の名前だけなら、その名前の並び。 -/
def columnPath (e : Msg) : Option (List String) := do
  let g ← armNode "AnyASTExpressionProto" "ast_generalized_path_expression_node" e
  let p ← armNode "AnyASTGeneralizedPathExpressionProto" "ast_path_expression_node" g
  (← nodesIn p "names").mapM fun i => (identifier i).toOption

/-- 意味: 式が `*` であること。 -/
def isStar (e : Msg) : Bool :=
  (((armNode "AnyASTExpressionProto" "ast_leaf_node" e).bind (armNode "AnyASTLeafProto" "ast_printable_leaf_node")).bind
    (armNode "AnyASTPrintableLeafProto" "ast_star_node")).isSome

/-- The names in the result are put between backticks.

意味: SQL の逆引用符の中にそのまま書ける、空でない名前であること。 -/
def quotable (n : String) : Bool := Schema.columnName n

/-- 意味: SELECT の列 1 つの、名前と、配列の要素の何番目の項目か。`own` は項目の名前、`table` は UNNEST の別名、`structured` は要素が STRUCT であること。 -/
def pickedColumn (own : List String) (table : Option String) (structured : Bool) (c : Msg) : Option (String × Nat) := do
  guard (onlyFields ["parent", "expression", "alias"] c)
  let path ← columnPath (← oneMsg c "expression")
  let name ← match path with
    | [n] => if structured && (table.map (·.map Char.toLower)) = some (n.map Char.toLower) then none else some n
    | [t, n] => if structured && (table.map (·.map Char.toLower)) = some (t.map Char.toLower) then some n else none
    | _ => none
  let i ← own.findIdx? fun x => x.map Char.toLower == name.map Char.toLower
  some ((aliasIn c "alias").getD name, i)

/-- 意味: `UNNEST` に付いた `WITH OFFSET` の列の名前。書かれていなければ `offset`。`WITH OFFSET` が無ければ「なし」。 -/
def offsetName (t : Msg) : Option String := (oneMsg t "with_offset").map fun w => (aliasIn w "alias").getD "offset"

/-- 意味: 問い合わせの `ORDER BY` にただ 1 つある列の名前。`ORDER BY` が無ければ値なしで、ほかの書き方なら「なし」。 -/
def orderedBy (q : Msg) : Option (Option String) :=
  match oneMsg q "order_by" with
  | none => some none
  | some o => do
    guard (onlyFields ["parent", "ordering_expressions"] o)
    match ← nodesIn o "ordering_expressions" with
    | [i] => do
      guard (onlyFields ["parent", "expression", "ordering_spec"] i && !((i.get? "ordering_spec") matches some [.enum "DESC"]))
      match ← columnPath (← oneMsg i "expression") with
      | [n] => some (some n)
      | _ => none
    | _ => none

/-- **The rows of `SELECT … FROM UNNEST([…])` over constants**, in the order of the array. That this is the order of the rounds has to come from an ORDER BY (`unordered`).

意味: FOR の問い合わせが、定数の配列か、整数の定数についての `GENERATE_ARRAY` の UNNEST から列を選ぶだけのものなら、行ごとの、列の名前と、書かれた型の場所と、値。`WITH OFFSET` は、その列の昇順に並べるだけのときに限る。ほかの問い合わせでは「なし」。 -/
def constantRows (q : Msg) : Option (List (List (String × Option (Nat × Nat) × Cell))) := do
  guard (onlyFields ["parent", "query_expr", "order_by", "is_nested", "is_pivot_input"] q)
  let s ← armNode "AnyASTQueryExpressionProto" "ast_select_node" (← oneMsg q "query_expr")
  guard (onlyFields ["parent", "select_list", "from_clause"] s)
  let t ← armNode "AnyASTTableExpressionProto" "ast_table_path_expression_node" (← oneMsg (← oneMsg s "from_clause") "table_expression")
  guard (onlyFields ["parent", "unnest_expr", "alias", "with_offset"] t)
  -- an ORDER BY is read by the place in the array only; that the name means this place, and that the order is ascending, is what `Stmt.rounds` asks of the analyzer's answer
  guard ((offsetName t).map (·.map Char.toLower) == (← orderedBy q).map (·.map Char.toLower))
  -- the parser keeps PIVOT, UNPIVOT, TABLESAMPLE and MATCH_RECOGNIZE in the part that all table expressions share
  guard ((oneMsg t "parent").any (onlyFields ["parent"]))
  let u ← oneMsg t "unnest_expr"
  guard (onlyFields ["parent", "expressions"] u)
  let x ← oneMsg u "expressions"
  guard (onlyFields ["parent", "expression"] x)
  let e ← oneMsg x "expression"
  let table := aliasIn t "alias"
  let (structured, names, rows) ← (match generatedCells e with
    | some l => some (false, [none], l.map fun i => [(none, .number i)])
    | none => do
      let a ← armNode "AnyASTExpressionProto" "ast_array_constructor_node" e
      let type ← elementType a
      let cells ← (← nodesIn a "elements").mapM rowCells
      -- `[]` without a type is an array of INT64
      let first : Bool × List (Option String × Option (Nat × Nat)) := match type, cells with
        | some y, _ => (y.1, y.2.map fun f => (f.1, some f.2))
        | none, c :: _ => (c.1, c.2.map fun f => (f.1, none))
        | none, [] => (false, [(none, none)])
      guard (cells.all fun c => c.1 == first.1 && c.2.length == first.2.length && (c.2.zip first.2).zipIdx.all fun (y, i) =>
        (type.isSome || y.1.1.isNone || y.1.1 == y.2.1) && (isNull y.1.2 || (constantKind y.1.2).any fun k => type.isSome || k == kindAt cells i))
      let rows ← cells.mapM fun c => c.2.zipIdx.mapM fun (v, i) =>
        if type.isNone && isNull v.2 then some (Cell.null (kindType (kindAt cells i))) else (spanIn 8 v.2).toOption.map Cell.at_
      some (first.1, first.2.map (·.1), rows.map fun r => (first.2.map (·.2)).zip r) :
    Option (Bool × List (Option String) × List (List (Option (Nat × Nat) × Cell))))
  let own ← if structured then names.mapM id else table.map fun n => [n]
  guard (decide (own.map fun n => n.map Char.toLower).Nodup)
  let columns ← nodesIn (← oneMsg s "select_list") "columns"
  let star := match columns with
    | [c] => onlyFields ["parent", "expression"] c && (oneMsg c "expression").any isStar
    | _ => false
  guard (!star || (offsetName t).isNone)
  let picks ← if star then some own.zipIdx else columns.mapM (pickedColumn own table structured)
  guard (picks.all (fun p => quotable p.1) && decide (picks.map fun p => p.1.map Char.toLower).Nodup)
  rows.mapM fun r => picks.mapM fun p => (r[p.2]?).map (p.1, ·)

/-- What becomes of the rounds could depend on their order, and no page says which one it is.

意味: 行が `rows` の FOR の問い合わせ `q` が、行が 2 つ以上あって、その順を決めないこと。 -/
def unordered {β : Type} (q : Msg) (rows : List β) : Bool := decide (1 < rows.length) && (oneMsg q "order_by").isNone

/-- 意味: 文が `IF c THEN BREAK; END IF` だけなら、IF の節、条件、BREAK の節。 -/
def exitTest (v : Val) : Option (Msg × Msg × Msg) :=
  match v with
  | .msg z => do
    let y ← armNode "AnyASTScriptStatementProto" "ast_if_statement_node" (← armNode "AnyASTStatementProto" "ast_script_statement_node" z)
    guard ((clausesIn y "elseif_clauses" "elseif_clauses").isEmpty && (clausesIn y "else_list" "statement_list").isEmpty)
    let w ← (match clausesIn y "then_list" "statement_list" with
      | [.msg w] => some w
      | _ => none)
    let b ← armNode "AnyASTScriptStatementProto" "ast_break_continue_statement_node" (← armNode "AnyASTStatementProto" "ast_script_statement_node" w)
    let b ← armNode "AnyASTBreakContinueStatementProto" "ast_break_statement_node" b
    guard ((oneMsg b "parent").any fun p => (p.get? "label").isNone)
    some (y, ← oneMsg y "condition", b)
  | _ => none

/-- 意味: 文の並びを、最初の `IF c THEN BREAK; END IF` の前、それ、その後に分けたもの。 -/
def exitIn : List Val → Option (List Val × (Msg × Msg × Msg) × List Val)
  | [] => none
  | v :: vs => match exitTest v with
    | some x => some ([], x, vs)
    | none => (exitIn vs).map fun y => (v :: y.1, y.2.1, y.2.2)

/-- 意味: 繰り返しの文 1 つを、`read` で中の文を読んで、`Control.Prog` にする。`away` は、手続きの本体を読んでいること。`arm` は、構文木での種類。`Control.Prog.loop` の回数は、0 としておき、`withRounds` が決める。 -/
def loopFlow (read : Msg → V (Control.Prog Part)) (away : Bool) (arm : String) (z : Msg) : V (Control.Prog Part) :=
  let all (vs : List Val) : V (Control.Prog Part) := listFlow (fun _ => read) false vs
  match oneMsg z "parent" with
  | none => refuse (.inconsistent z.type "a loop without statements")
  | some p =>
    if (p.get? "label").isSome then refuse (.value "script" "a loop" "a label" "a loop without a label")
    else bodyOf p "body" >>= fun body =>
      match arm, oneMsg z "condition", oneMsg z "until_clause", oneMsg z "variable", oneMsg z "query" with
      | "ast_while_statement_node", some c, _, _, _ => do
        let start ← spanOf 16 z
        let v ← spanIn 8 c
        .ok (.loop 0 ⟨⟨.turn v, (start.1, v.2), away⟩, false, noPart, noPart⟩ .done (← all body) .done)
      | "ast_while_statement_node", none, _, _, _ =>
        (match exitIn body with
        | none => refuse (.value "script" "LOOP" "no statement IF … THEN BREAK; END IF; of its own" "exactly one, among the statements of the loop itself")
        | some (before, (y, c, b), after) => do
          let start ← spanOf 16 y
          let v ← spanIn 8 c
          .ok (.loop 0 ⟨⟨.turn v, (start.1, v.2), away⟩, true, ⟨.leave, ← spanOf 16 b, away⟩, noPart⟩ (← all before) (← all after) .done))
      | "ast_repeat_statement_node", _, some u, _, _ =>
        (match oneMsg u "condition" with
        | none => refuse (.inconsistent u.type "no condition")
        | some c => do
          let start ← spanOf 16 u
          let v ← spanIn 8 c
          .ok (.loop 0 ⟨⟨.turn v, (start.1, v.2), away⟩, true, noPart, noPart⟩ (← all body) .done .done))
      | "ast_for_in_statement_node", _, _, some x, some q =>
        (match constantRows q with
        | none => refuse (.value "script" "FOR" "a query whose rows are not written in the script"
            "SELECT * or names FROM UNNEST([…]) AS a over constants of one kind (strings, numbers, TRUE and FALSE, dates and times) and NULL, or over STRUCTs of them with names, or FROM UNNEST(GENERATE_ARRAY(…)) AS a over whole numbers, without anything else but WITH OFFSET AS o together with ORDER BY o, where o is not among the names")
        | some [] => do .ok (onePart (.unturned (← identifier x) (← spanOf 16 q)) (← spanOf 16 z) away)
        | some rows => if unordered q rows then refuse (.value "script" "FOR" "two or more rows FROM UNNEST in an order that nothing fixes"
              "SELECT names FROM UNNEST([…]) AS a WITH OFFSET AS o ORDER BY o, which fixes the order of the rounds, or an array with at most one element") else do
          let name ← identifier x
          let start ← spanOf 16 z
          let stop ← spanOf 16 q
          .ok (.each (rows.zipIdx.map fun (fields, k) => ⟨.row name fields stop k rows.length, (start.1, stop.2), away⟩) ((← all body).append (onePart (.close [name]) (0, 0))) .done))
      | _, _, _, _, _ => refuse (.inconsistent z.type "a loop of an unknown form")

mutual
/-- `field` is the field in which the node stands; the fields that only choose a kind of node (`ast_…`) are passed over.

意味: 節の中の名前。項目の名前と、そこに書かれた名前の組。`WITH` の付ける名前と、作る一時テーブル、一時関数の名前も、それぞれ `with`、`temp table`、`temp function` として入る。読めない名前は、入らない。 -/
def namesWithin (field : String) : Msg → List (String × String)
  | .mk t fs =>
    let m := Msg.mk t fs
    let made (kind : String) (name : Option Msg) : List (String × String) :=
      if temporary m then ((pathText name).toOption.map (kind, ·)).toList else []
    (match t with
      | "googlesql.ASTPathExpressionProto" => ((pathText (some m)).toOption.map (field, ·)).toList
      | "googlesql.ASTAliasedQueryProto" => (((oneMsg m "alias").bind fun i => (identifier i).toOption).map ("with", ·)).toList
      | "googlesql.ASTCreateTableStmtBaseProto" => made "temp table" (oneMsg m "name")
      | "googlesql.ASTCreateFunctionStmtBaseProto" => made "temp function" ((oneMsg m "function_declaration").bind (oneMsg · "name"))
      | _ => []) ++ namesInFields field fs
/-- 意味: 項目の並びについての `namesWithin`。 -/
def namesInFields (field : String) : List (String × List Val) → List (String × String)
  | [] => []
  | (f, vs) :: fs => namesInValues (if f.startsWith "ast_" then field else f) vs ++ namesInFields field fs
/-- 意味: 値の並びについての `namesWithin`。 -/
def namesInValues (field : String) : List Val → List (String × String)
  | [] => []
  | .msg m :: vs => namesWithin field m ++ namesInValues field vs
  | _ :: vs => namesInValues field vs
end

/-- 意味: 構文木の節 `x` に書かれた、テーブルの名前（`table`）、呼び出す関数と表関数の名前（`function`）、モデルの名前（`model`）。どの項目がそれを持つかは、`settledFields` による。
知らない節（`NodeKind.unknown`）、文字列で書いたテーブル、読めない名前は、`unclear` として入る。 -/
def nodeNames (x : Msg) : BodyNames :=
  let k := fieldKey x.type
  let held (u : FieldUse) (label : String) : BodyNames := ((placesOf u).filter (·.1 == k)).flatMap fun p => (namesAt x p.2).map fun w =>
    match w.name with
    | some n => (label, n)
    | none => ("unclear", "a name that cannot be read")
  (if nodeKind x = .unknown then [("unclear", "a part of the kind " ++ k ++ ", which Flowtract does not know to read no table")] else []) ++
    (if nodeKind x = .table && (x.get? "string_literal").isSome then [("unclear", "a table that is written as a string")] else []) ++
    held .table "table" ++ held .function "function" ++ held .model "model"

/-- 意味: 構文木の節 `m` の、どの深さにある節も含めた、そこに書かれた名前（`nodeNames`）。 -/
def partNames (m : Msg) : BodyNames := (subs m).flatMap nodeNames

/-- The parser reads the whole statement, also where the analyzer resolves no body (a parameter of `ANY TYPE`, a table function). The code in another language is a text for it.

意味: 関数か表関数を作る文の節 `m`（DDL の文の節の中身）の、引数の宣言と本体に書かれた名前（`partNames`）。
別の言語かリモートの関数では、本体の中が見えないので、`language` とその言語だけ。本体が見つからなければ、`unclear` だけ。 -/
def bodyNames (m : Msg) : BodyNames :=
  let given (base : Option Msg) : BodyNames := (((base.bind (oneMsg · "function_declaration")).bind (oneMsg · "parameters")).map partNames).getD []
  match functionNode m, tableFunctionNode m with
  | some f, _ =>
    let base := oneMsg f "parent"
    match base.bind (oneMsg · "language"), oneMsg f "sql_function_body" with
    | some l, _ => [("language", (identifier l).toOption.getD "that cannot be read")]
    | none, some b => given base ++ partNames b
    | none, none => if f.get? "is_remote" matches some [.bool true] then [("language", "of a remote service")] else [("unclear", "a body that the parser does not show")]
  | none, some base =>
    match (((oneMsg m "ast_create_statement_node").bind (oneMsg · "ast_create_function_stmt_base_node")).bind (oneMsg · "ast_create_table_function_statement_node")).bind (oneMsg · "query") with
    | some q => given (some base) ++ partNames q
    | none => [("unclear", "a query that the parser does not show")]
  | none, none => [("unclear", "a statement that makes no function")]

/-- 意味: 構文木の文 1 つを、分岐とハンドラーと繰り返しのあるスクリプトにする。ほかの扱わない種類の文は `Shape.other` にし、実行される所に
あれば `Cut.allowed` が断る。`fuel` は入れ子の深さ。`w` は、知っている手続きと、いま本体を読んでいる手続き。`last` は、この文が、繰り返しの中とハンドラーの中の
どちらにも無いこと。RETURN は、そのときだけ受け付け、後ろの文は `listFlow` が続く分岐に移す。呼び出した手続きの中の RETURN は断る。手続きだけを終わらせるのか、スクリプトの全体を終わらせるのかを、文書が述べないためである。 -/
def statementFlow : (fuel : Nat) → (w : Around) → (last : Bool) → Msg → V (Control.Prog Part)
  | 0, _, _, m => refuse (.inconsistent m.type "blocks nested too deeply")
  | n + 1, w, last, m => armOf "AnyASTStatementProto" m >>= fun (a, x) =>
    if a = "ast_script_statement_node" then armOf "AnyASTScriptStatementProto" x >>= fun (b, y) =>
      if b = "ast_begin_end_block_node" then do
        let body ← listFlow (statementFlow n w) last (← bodyOf y "statement_list_node")
        match oneMsg y "handler_list" with
        | none => .ok (blockEnd body)
        | some l =>
          match l.get? "exception_handler_list" with
          | some [.msg h] => do
            let vs ← bodyOf h "statement_list"
            .ok (.guarded (blockEnd body) (← regionOf vs w.away) (← listFlow (statementFlow n w) false vs) .done)
          | _ => refuse (.inconsistent l.type "not exactly one handler")
      else if b = "ast_if_statement_node" then do
        let first ← clauseOf "then_list" (.msg y)
        let more ← mapV (clauseOf "body") (clausesIn y "elseif_clauses" "elseif_clauses")
        .ok (← ladder (statementFlow n w) last w.away none (clausesIn y "else_list" "statement_list") (first :: more)).1
      else if b = "ast_case_statement_node" then do
        let cs ← mapV (clauseOf "body") (clausesIn y "when_then_clauses" "when_then_clauses")
        match oneMsg y "expression" with
        | none => .ok (← ladder (statementFlow n w) last w.away none (clausesIn y "else_list" "statement_list") cs).1
        | some e => if cs.isEmpty then refuse (.inconsistent y.type "a CASE without WHEN") else do
          let v ← spanIn 8 e
          .ok (.stmt ⟨.subject v, ((← spanOf 16 y).1, v.2), w.away⟩ (← ladder (statementFlow n w) last w.away (some v.1) (clausesIn y "else_list" "statement_list") cs).1)
      else if b = "ast_raise_statement_node" then do .ok (.raise ⟨.region, ← spanOf 16 y, w.away⟩ .done)
      else if b = "ast_return_statement_node" then
        if w.away then refuse (.value "script" "RETURN" "in a procedure that the script calls; the documentation does not say whether it ends the procedure or the whole script"
          "the procedure without it: leave it out where it is the last statement that is run there, and otherwise put IF around the statements that it would skip")
        else if last then do .ok (onePart .leave (← spanOf 16 y) w.away)
        else refuse (.value "script" "RETURN" "in a loop or in a handler" "RETURN outside loops and handlers, or IF around the statements that are not to be run")
      else if b = "ast_variable_declaration_node" then do
        let names ← identifiers (oneMsg y "variable_list")
        .ok (onePart (.declare names (← spanIf (oneMsg y "type")) (← spanIf (oneMsg y "default_value"))) (← spanOf 16 y) w.away)
      else if b = "ast_single_assignment_node" then
        match oneMsg y "variable", oneMsg y "expression" with
        | some v, some e => do .ok (onePart (.set (← identifier v) (← spanIn 8 e)) (← spanOf 16 y) w.away)
        | _, _ => refuse (.inconsistent y.type "no variable or no expression")
      else if b = "ast_assignment_from_struct_node" then
        match oneMsg y "struct_expression" with
        | some e => do .ok (onePart (.fields (← identifiers (oneMsg y "variables")) (← spanIn 8 e)) (← spanOf 16 y) w.away)
        | none => refuse (.inconsistent y.type "no expression")
      else if b = "ast_loop_statement_node" then armOf "AnyASTLoopStatementProto" y >>= fun (c, z) => loopFlow (statementFlow n w false) w.away c z
      else if b = "ast_break_continue_statement_node" then
        refuse (.value "script" "BREAK or CONTINUE" "at this place" "one IF … THEN BREAK; END IF; among the statements of a LOOP itself; for the rest IF around the statements that are not to be run")
      else refuse (.node "AnyASTScriptStatementProto" b)
    else do
      let p ← spanIn 8 x
      if a = "ast_call_statement_node" then do
        let name ← pathText (oneMsg x "procedure_name")
        let args ← mapV argumentOf ((x.get? "arguments").getD [])
        match w.find? name p.1 with
        | none =>
          if w.procedures.any fun q => lastName q.name == lastName name then
            refuse (.value "script" "CALL" (name ++ ", and the script makes a procedure of this name later or under another path") "the name exactly as in the CREATE OR REPLACE PROCEDURE before the CALL")
          else .ok (onePart (.outside name args p.1) p w.away)
        | some q =>
          if let some other := w.respelled? name p.1 then
            refuse (.value "script" "CALL" (name ++ ", and before it the script makes " ++ other ++ ", which can be the same procedure under another spelling") "one spelling of the name, everywhere in the script")
          else if w.stack.contains q.name then refuse (.value "script" "CALL" (name ++ ", from inside itself") "a procedure that does not call itself")
          else if q.params.length ≠ args.length then refuse (.value "script" "CALL" (name ++ " with " ++ toString args.length ++ " arguments") (toString q.params.length ++ " arguments"))
          else do
            let body ← listFlow (statementFlow n (w.enter q p.1)) true q.body
            let c : ProcCall := ⟨name, q.params, args, everDeclared body⟩
            .ok ((onePart (.call c) p w.away).append ((blockEnd body).append (onePart (.back c) p true)))
      else if a = "ast_execute_immediate_statement_node" then do .ok (onePart (.execute (← executeOf x p.1)) p w.away)
      else if a = "ast_begin_statement_node" then .ok (onePart (.transaction true none) p w.away)
      else if a = "ast_commit_statement_node" then .ok (onePart (.transaction false none) p w.away)
      else if a = "ast_rollback_statement_node" then .ok (onePart (.transaction false (some [])) p w.away)
      else if a = "ast_system_variable_assignment_node" then
        match oneMsg x "system_variable", oneMsg x "expression" with
        | some v, some e => do
          let name ← pathText (oneMsg v "path")
          if name.map Char.toLower ≠ "time_zone" then refuse (.value "script" "SET" ("the system variable @@" ++ name) "@@time_zone")
          else if isNull e then refuse (.value "script" "SET" "@@time_zone = NULL, which fails in BigQuery whenever it is run (Invalid timezone: NULL)" "the name of a time zone")
          else .ok (onePart (.zone (← spanIn 8 e)) p w.away)
        | _, _ => refuse (.inconsistent x.type "no variable or no expression")
      else if (procedureNode x).isSome then
        match w.procedures.find? (·.start == p.1) with
        | some q => .ok (onePart (.defined q.name) p w.away)
        | none => refuse (.value "script" "CREATE PROCEDURE" "inside a block, a branch or another procedure" "CREATE OR REPLACE PROCEDURE as a statement of the script itself")
      else if let some f := tableFunctionNode x then do
        if w.away then refuse (.value "script" "CREATE TABLE FUNCTION" "in a procedure" "a table function made by the script itself")
        if !((oneMsg f "parent").bind (·.get? "is_or_replace")) matches some [.bool true] then
          refuse (.value "script" "CREATE TABLE FUNCTION" "without OR REPLACE" "CREATE OR REPLACE TABLE FUNCTION, so that every run leaves this definition")
        let name ← pathText ((oneMsg f "function_declaration").bind (oneMsg · "name"))
        if ':' ∈ name.toList || (Analyzer.nameParts? name).isNone then
          refuse (.value "script" "CREATE TABLE FUNCTION" ("the function " ++ name) "a table function named project.dataset.name")
        .ok (onePart (.tableFunction name (bodyNames x)) p w.away)
      else if (functionNode x).isSome then .ok (onePart (.routine (bodyNames x)) p w.away)
      else .ok (onePart (if changingStatements.contains a then .change else if plainStatements.contains a then .statement (a == "ast_ddl_statement_node") else .other a) p w.away)

/-- 意味: 文の並びの 1 つが、`DECLARE` であること。 -/
def isDeclare : Val → Bool
  | .msg m => ((oneMsg m "ast_script_statement_node").bind (oneMsg · "ast_variable_declaration_node")).isSome
  | _ => false

mutual
/-- BigQuery refuses such a script as a whole, also where the statement is in a branch that is not taken (observed).

意味: 節 `m` のどこかに、書けない所の `DECLARE` があること。書けるのは、スクリプトと、`BEGIN … END` の、始めだけ。`head` は、`m` が、そのどちらかの文の並びであること。 -/
def lateDeclare (head : Bool) : Msg → Bool
  | .mk _ fs => lateFields head fs
/-- 意味: 項目の並びについての `lateDeclare`。 -/
def lateFields (head : Bool) : List (String × List Val) → Bool
  | [] => false
  | (f, vs) :: fs => (f == "statement_list" && (if head then vs.dropWhile isDeclare else vs).any isDeclare) || lateValues (f == "statement_list_node") vs || lateFields head fs
/-- 意味: 値の並びについての `lateDeclare`。 -/
def lateValues (head : Bool) : List Val → Bool
  | [] => false
  | .msg m :: vs => lateDeclare head m || lateValues head vs
  | _ :: vs => lateValues head vs
end

/-! ### What a procedure may name

BigQuery checks the body of a procedure when the procedure is made, unless `OPTIONS (strict_mode = false)` is written. The check fails for a temporary table, a temporary
function or a procedure of the script that is made later, and also for a temporary table made before ("must be qualified with a dataset"; observed). -/

/-- 意味: 手続きを作る文に、`strict_mode = false` と書いてあること。 -/
def uncheckedBody (m : Msg) : Bool :=
  (((oneMsg m "options_list").bind (nodesIn · "options_entries")).getD []).any fun o =>
    ((oneMsg o "name").bind fun i => (identifier i).toOption).map (·.map Char.toLower) == some "strict_mode" &&
    ((((oneMsg o "value").bind (armNode "AnyASTExpressionProto" "ast_leaf_node")).bind (armNode "AnyASTLeafProto" "ast_printable_leaf_node")).bind
      (armNode "AnyASTPrintableLeafProto" "ast_boolean_literal_node")).any fun b => (b.get? "value") matches none | some [.bool false]

/-- 意味: 並び `vs` の文 `v` が手続きを作り、その本体が、BigQuery が手続きを作るときに見つけられない名前を使っていれば、それを述べた文字列。`later` は、`v` より後の文。 -/
def unseenName (vs before later : List Val) (v : Val) : Option String := do
  let .msg z := v | none
  let m ← procedureNode (← oneMsg z "ast_ddl_statement_node")
  guard (!uncheckedBody m)
  let own := namesWithin "" (← oneMsg m "body")
  let every := namesInValues "" vs
  let procedures (l : List Val) : List String := l.filterMap fun
    | .msg y => ((oneMsg y "ast_ddl_statement_node").bind procedureNode).bind fun x => (pathText (oneMsg x "name")).toOption
    | _ => none
  let made (l : List (String × String)) (n : String) : Bool := l.any fun x => x.1 == "temp function" && x.2.map Char.toLower == n.map Char.toLower
  own.findSome? fun (field, n) =>
    if (field == "path_expr" || field == "target_path") && every.contains ("temp table", n) && !own.contains ("temp table", n) && !own.contains ("with", n) then
      some ("the temporary table " ++ n)
    else if field == "function" && made every n && !made own n then
      some ("the temporary function " ++ n)
    else if field == "procedure_name" && (procedures later).any (sameProcedure · n) && !(procedures before).any (sameProcedure · n) then
      some ("the procedure " ++ n ++ ", which the script makes later")
    else none

/-- 意味: スクリプトの文の並びで、最初に見つかる `unseenName`。 -/
def unseenIn (vs : List Val) : Option String :=
  vs.zipIdx.findSome? fun (v, k) => unseenName vs (vs.take k) (vs.drop (k + 1)) v

/-- 意味: スクリプトの構文木（`ft_parse_script` の答え）の表すスクリプト。 -/
def scriptFlow (m : Msg) : V (Control.Prog Part) :=
  match (oneMsg m "parsed_script").bind (oneMsg · "statement_list_node") with
  | some l => do
    if lateDeclare true l then refuse (.value "script" "DECLARE" "behind another statement, or directly in a branch, a loop or a handler" "DECLARE at the start of the script or of a BEGIN … END")
    let vs := (l.get? "statement_list").getD []
    if let some what := unseenIn vs then
      refuse (.value "script" "CREATE PROCEDURE" ("a body that uses " ++ what ++ "; BigQuery checks the body when the procedure is made and refuses it")
        "names BigQuery finds there: tables with their dataset, procedures made before; or OPTIONS (strict_mode = false) after the parameters, with which the body is not checked")
    let ps ← mapV procedureOf vs
    listFlow (statementFlow 64 ⟨ps.flatten, none, []⟩) true vs
  | none => refuse (.inconsistent m.type "no script")

/-! ## The pieces to cut -/

/-- What an ASSERT says that checks a guess of Flowtract. -/
def guessNote : String := "Flowtract read this script on the ground of this condition; the script itself does not ask it"

/-- **An ASSERT of Flowtract's own.** Flowtract computes the text of an EXECUTE IMMEDIATE, a number behind LIMIT and the number of turns of a loop from
the script, and checks each of them by an ASSERT. Where such a check fails, the script itself goes on: the reading does not hold for this input. The description
tells it from another ASSERT written at the same place; that the place is one of Flowtract's own says `Script.Item.guesses`, so an author's ASSERT with these words stays one of the author. The node that checks it gets a name of its own (`checkName`).

意味: Flowtract が、スクリプトから計算したこと（EXECUTE IMMEDIATE の文字列、LIMIT の数、繰り返しの回数）を確かめるために書く ASSERT の終わりに付ける説明。 -/
def guessed : String := " AS '" ++ guessNote ++ "'"

/-- 意味: 切り出す文字列でどんな文を作るか。

* `plain` — 書かれた文
* `ask` — 条件が TRUE かどうかが `want` と違えば失敗する ASSERT。`counted` なら、繰り返しの条件で、Flowtract の数えた回数を確かめるもの
* `flag` — 条件が TRUE かどうかを、変数 `openName k` に入れる
* `otherwise` — その否定を、変数 `openName (k + 1)` に入れる
* `raise` — いつも失敗する ASSERT
* `skip` — 何もしない -/
inductive Duty where
  | plain (s : Shape)
  | ask (subject : Option Nat) (value : Nat × Nat) (want counted : Bool)
  | flag (subject : Option Nat) (value : Nat × Nat) (k : Nat)
  | otherwise (k : Nat)
  | raise
  | skip

/-- 意味: 切り出すもの 1 つ。`gate` は、`Control.Op` と同じ。`span` が「なし」なら、対応する文字列は無い。`away` なら、`span` は手続きの本体の中の場所で、
切り出しの位置は進まない。 -/
structure Cut where
  gate : Option Nat
  duty : Duty
  span : Option (Nat × Nat)
  away : Bool

/-- 意味: 並びの文 1 つのために切り出すもの。`region` でない `skip` は、繰り返しの、何もしない部分（BREAK）である。 -/
def cutsOf : Control.Op Part → V (List Cut)
  | .run g p => .ok [⟨g, .plain p.shape, some p.span, p.away⟩]
  | .raise g p => .ok [⟨g, .raise, some p.span, p.away⟩]
  | .skip p => .ok [⟨none, (match p.shape with
    | .region => .skip
    | s => .plain s), some p.span, p.away⟩]
  | .ask g p want =>
    match p.shape with
    | .test x v => .ok [⟨g, .ask x v want false, some p.span, p.away⟩]
    | .turn v => .ok [⟨g, .ask none v want true, some p.span, p.away⟩]
    | _ => refuse (.inconsistent "script" "a condition that is none")
  | .flag g k p =>
    match p.shape with
    | .test x v => .ok [⟨g, .flag x v k, some p.span, p.away⟩, ⟨g, .otherwise k, none, p.away⟩]
    | .turn v => .ok [⟨g, .flag none v k, some p.span, p.away⟩, ⟨g, .otherwise k, none, p.away⟩]
    | _ => refuse (.inconsistent "script" "a condition that is none")

/-- 意味: 条件の下で実行する文として、断る理由に添えて書く、扱う文。 -/
def statementsBehind : String := "DECLARE, SET, INSERT, UPDATE, DELETE, MERGE, TRUNCATE, ASSERT, queries, RAISE, IF and CASE, and EXECUTE IMMEDIATE with a text of such a statement that can be computed; or a branch that ends with RAISE"

/-- 意味: 扱わない種類の文と、条件によって実行されたりされなかったりする所では扱えない文を断る。残りの文は、読んだ後に、行わないことにできるかを確かめる（`Script.Item.behind`）。 -/
def Cut.allowed (c : Cut) : V Unit :=
  let needsChoice (what : String) (also : String := "") : V Unit := refuse (.value "script" "IF or CASE" (what ++ " that is run on some paths only") (statementsBehind ++ also))
  match c.duty, c.gate with
  | .plain (.other arm), _ => refuse (.node "AnyASTStatementProto" arm)
  | .plain (.statement true), some _ | .plain (.routine _), some _ => needsChoice "CREATE, DROP or ALTER" "; or a CREATE TABLE IF NOT EXISTS outside the branches, where every run reaches it"
  | .plain (.outside ..), some _ => needsChoice "CALL of a procedure that the script does not make"
  | .plain (.transaction ..), some _ => needsChoice "BEGIN TRANSACTION, COMMIT or ROLLBACK"
  | .plain (.tableFunction ..), some _ => needsChoice "CREATE TABLE FUNCTION"
  | .plain (.zone _), some _ => refuse (.value "script" "IF or CASE" "SET @@time_zone that is run on some paths only"
      "one SET @@time_zone outside the branches, to the name of a time zone written as a constant, or the time zone written in each function that needs it, as in DATE(ts, zone)")
  | _, _ => .ok ()

/-! ## Cutting the text -/

/-- 意味: 文字の並びを、先頭の `n` バイトと残りに分ける。文字の途中なら「なし」。 -/
def takeBytes : Nat → List Char → Option (List Char × List Char)
  | 0, cs => some ([], cs)
  | _ + 1, [] => none
  | n + 1, c :: cs => if c.utf8Size ≤ n + 1 then (takeBytes (n + 1 - c.utf8Size) cs).map fun x => (c :: x.1, x.2) else none

theorem takeBytes_append : ∀ {cs : List Char} {n : Nat} {x : List Char × List Char}, takeBytes n cs = some x → cs = x.1 ++ x.2
  | cs, 0, x, h => by simp only [takeBytes, Option.some.injEq] at h; subst h; rfl
  | [], n + 1, x, h => by simp [takeBytes] at h
  | c :: cs, n + 1, x, h => by
    simp only [takeBytes] at h
    split at h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [← takeBytes_append hy]
    · cases h

/-- 意味: スクリプトの構造を書く語のうち、どの文にも条件にも含まれないもの。 -/
def structureWords : List String := ["BEGIN", "END", "IF", "THEN", "ELSE", "CASE", "EXCEPTION", "WHEN", "ERROR", "LOOP", "WHILE", "DO", "REPEAT", "FOR"]

/-- 意味: 文の間に書いてあってよい文字列であること。空白、注釈、`;` と、構造を書く語（`structureWords`）だけから成る。 -/
def silent (cs : List Char) : Bool :=
  (Lex.lex cs).all fun p => p.isGap || p.is ';' || structureWords.contains p.upper

/-- 意味: 結果を控えた、幅 `width` のテーブル `table` の、`k` 番目の列（先頭が 0）。 -/
structure Held where
  table : String
  k : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- 意味: スクリプトの文 1 つの種類。`statement` の `ddl` は、テーブルを作るか消す文かどうか。`declare` の `value` は、DEFAULT があるかどうか。`passed` は、
何もしない文。`unread` は、成功する実行では実行されないので、読まずに飛ばした部分であること。`noted` は、何もしないが、
モデルの外で確かめることがある文で、`made` は、その文が作る手続きの名前、`answered` は、契約の述べる効果で置き換えた処理の名前（手続きの名前か、書かれたままの EXECUTE IMMEDIATE の文）、`gives` は、その処理が書くテーブルで、代わりの CREATE が後に続く。`tableFunction` は、本体を読まない表関数を作る文。`transaction` は、トランザクションの始まり（真）か終わり（偽）で、`undone` は、`ROLLBACK` で終わるトランザクションなら、元に戻すテーブル。
`zone` は、既定のタイムゾーンを変える文。`name` は、式が名前の確かなタイムゾーンの定数なら、その名前。`into` は、問い合わせのただ 1 つの行の値を変数に入れる、Flowtract が書いた文。
`place` があれば、その場所を読む。`listed` は、`rounds` 回繰り返す FOR の問い合わせで、すぐ後に、`round` 回目（0 から）の値を変数に入れる文が続く。`rounds` が 0 なら、行が無いことを確かめるだけで、文は続かない。
何もしないが、その値が問い合わせの行と同じかどうかを確かめるために読む。`refill` は、契約の述べる処理が行だけを変えるテーブルの、いまの行をすべて除き、書かれた INSERT の行を入れる文で、
`columns` は、契約の関数の結果の列。テーブルのすべての列がそこに無ければ、断る。
`fits` は、2 つ以上の変数への INTO の問い合わせ。何もせず、列の型が、変数 `names` の型と同じことだけを確かめる。違えば、断る。 -/
inductive ItemKind where
  | statement (ddl : Bool)
  | declare (names : List String) (value : Bool)
  | set (name : String)
  | fields (names : List String)
  | passed (unread : Bool)
  | noted (note : String) (made answered gives : List String)
  | tableFunction (name : String)
  | transaction (begins : Bool) (undone : Option (List String))
  | zone (name : Option String)
  | listed (round rounds : Nat)
  | into (name : String) (place : Option Held)
  | refill (columns : List String)
  | fits (names : List String)
  deriving DecidableEq, Repr

/-- 意味: Flowtract が、スクリプトの条件か RAISE のために書いた文の役目。変数は、名前か、変数のテーブルの名前で書く。文を実行するかどうかは、役目ではなく、`Script.Item.gate` が決める。

* `ask` — 条件が TRUE かどうかが `want` と違えば、失敗する
* `raise` — 失敗する
* `flag` — 条件が TRUE かどうかを変数に入れる
* `otherwise` — 変数 `yes` の値の否定を変数に入れる -/
inductive Aim where
  | ask (want : Bool)
  | raise
  | flag
  | otherwise (yes : String)
  deriving DecidableEq, Repr

/-- 意味: 文の場所。`text` は、もとの文字列の呼び名。`start` は、その中の行と、行の中の文字の位置（どちらも 1 から数える）。Flowtract が書いた文なら「なし」で、`text` は、そのジョブの呼び名。 -/
structure Spot where
  text : String
  start : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- 意味: 場所を、人に見せる文にしたもの。 -/
def Spot.words (s : Spot) : String :=
  match s.start with
  | some (l, c) => "line " ++ toString l ++ ", column " ++ toString c ++ " of " ++ s.text
  | none => s.text

/-- **One statement of a script.**

意味: スクリプトの文か条件 1 つ。`whole` は、書かれたままの文。`sql` は、解析器に渡す文字列。DECLARE と SET では、値を計算する SELECT。条件では、
変数に値を入れる SELECT か、ASSERT。`hides` は、`sql` から見えない変数の名前（小文字）。文字列として
実行する文からは、スクリプトの変数が見えず、手続きの本体からは、呼び出し側の変数が見えない。`gate` は、IF や CASE の分岐の中の文なら、実行するかどうかを決める
変数の名前。その変数が TRUE のときだけ、文を実行する（`Script.Item.behind`）。`aim` は、Flowtract が条件のために書いた文なら、その役目。読んだ文がそのとおりの形でなければ断る。`spot` は、文の始まりの場所。
`guesses` は、文が、Flowtract が計算したことを確かめる ASSERT（`guessed`）を書く所のものであること。`body` は、関数を作る文なら、本体に書かれた名前。`EXECUTE IMMEDIATE` の文字列の中の文では、分からないので「なし」。 -/
structure Script.Item where
  kind : ItemKind
  whole : String
  sql : String
  hides : List String
  gate : Option String
  aim : Option Aim
  spot : Option Spot
  guesses : Bool
  body : Option BodyNames := none
  deriving DecidableEq, Repr

/-- 意味: 文の始まりの場所を書いたもの。 -/
def Script.Item.place (it : Script.Item) : Option String := it.spot.map Spot.words

/-- 意味: 文の後に、見えるテーブルか変数が変わりうること。変わらない文が続く間は、同じ `Scope` で、まとめて解析を求めてよい。 -/
def Script.Item.changesScope (it : Script.Item) : Bool :=
  match it.kind with
  | .statement ddl => ddl
  | .declare .. | .zone _ => true
  | .set _ | .fields _ | .into .. | .passed _ | .noted .. | .tableFunction _ | .transaction .. | .listed .. | .refill _ | .fits _ => false

/-- 意味: `SELECT 式, …` の値を、1 つずつ別の変数に入れる文であること。 -/
def ItemKind.assigns : ItemKind → Bool
  | .declare .. | .set _ | .fields _ => true
  | _ => false

/-- 意味: DEFAULT の無い DECLARE であること。値は NULL で、作者の書いた式は無い。`DEFAULT NULL` は、これに当たらない。 -/
def ItemKind.blank : ItemKind → Bool
  | .declare _ false => true
  | _ => false

/-- 意味: STRUCT の値のフィールドを、1 つずつ別の変数に入れる文であること。 -/
def ItemKind.takesFields : ItemKind → Bool
  | .fields _ => true
  | _ => false

/-- 意味: FOR の問い合わせであること。 -/
def ItemKind.lists : ItemKind → Bool
  | .listed .. => true
  | _ => false

/-- 意味: 既定のタイムゾーンを変える文であること。 -/
def ItemKind.setsZone : ItemKind → Bool
  | .zone _ => true
  | _ => false

/-- 意味: 変数の名前は、大文字と小文字を区別しない。 -/
def variableKey (n : String) : String := n.map Char.toLower

/-- The variables that exist at a place, with the type as it is written. -/
abbrev Declared := List (String × Option String)

/-- 意味: 書かれた型 `t` の変数に入れる、式 `e` の値を計算する文字列。型が書かれていなければ、式のまま。 -/
def valueText (t : Option String) (e : String) : String :=
  match t with
  | some t => "CAST(" ++ e ++ " AS " ++ t ++ ")"
  | none => "(" ++ e ++ ")"

/-- **The type before the CAST.** A CAST converts more than BigQuery does by itself for an assignment (`'5'` or 1.6 to INT64). So the expression stands a second time,
without the CAST, as the last column. This column is read for its type only and then taken away (`Stmt.measured`).

The analyzer gives `@@time_zone` as a constant, which would be coerced like one that is written. In a call it is no constant any more; its type is STRING either way.

意味: 式 `e` を、型に変換せずに計算する、最後の列の文字列。 -/
def measuredText (e : String) : String :=
  if ((Lex.solid (Lex.lex e.toList)).filter fun p => !(p.is '(' || p.is ')')).map (fun p => String.ofList (p.chars.map Char.toUpper)) = ["@", "@", "TIME_ZONE"] then ", CONCAT(" ++ e ++ ")" else ", (" ++ e ++ ")"

#guard measuredText "(@@time_zone)" = ", CONCAT((@@time_zone))" && measuredText "'@@time_zone'" = ", ('@@time_zone')"

/-- 意味: 書かれた型に、長さか桁数の制限があること。 -/
def limitedType (t : String) : Bool := t.toList.contains '('

/-- A name between back quotes, or a refusal of a name that would end them. -/
def quotedName (n : String) : V String :=
  if !n.toList.all Schema.quotedChar then refuse (.value "script" "a name" n "a name without backquotes, backslashes and control characters") else .ok ("`" ++ n ++ "`")

/-- The text at a place, or a refusal. -/
def spanText (sql : String) (p : Nat × Nat) : V String :=
  match textAt sql p with
  | some s => .ok s
  | none => refuse (.inconsistent "script" "a place that is not in the text")

/-- 意味: 書かれた型 `t` の中の型の名前（STRUCT の項目の名前は除く）で、BigQuery が `DECLARE` と手続きの引数では受け付けない別名。無ければ「なし」。 -/
def undeclarable? (t : String) : Option Schema.TypeAlias := go (tokensSeen t.toList)
where
  /-- A word before another word is the name of a field. -/
  go : List Token → Option Schema.TypeAlias
    | .word _ :: .word w :: ts => go (.word w :: ts)
    | .word w :: ts => (Schema.typeAliases.find? fun a => a.name == w && !a.declares).orElse fun _ => go ts
    | _ :: ts => go ts
    | [] => none

#guard ["int", "`INTEGER`", "ARRAY<BIGINT>", "STRUCT<a STRING(3), b ARRAY<STRUCT<c INT>>>"].all (undeclarable? · |>.isSome) &&
  ["INT64", "DECIMAL(5, 2)", "boolean", "STRUCT<int STRING, `bigint` ARRAY<BOOL>>"].all (undeclarable? · |>.isNone)

/-- 意味: `DECLARE` か、手続きの引数に書かれた型の文字列。BigQuery がそこでは受け付けない別名があれば断る。`what` は、断る理由に書く、文の種類。 -/
def declaredType (what sql : String) (p : Nat × Nat) : V String := do
  let t ← spanText sql p
  match undeclarable? t with
  | some a => refuse (.value "script" what ("the type " ++ a.name ++ ", which BigQuery does not find in a DECLARE or for a parameter of a procedure (it does in a CAST or for a column)") a.type.name)
  | none => .ok t

/-- 意味: FOR の行の値を、SQL として書いたもの。 -/
def Cell.written (sql : String) : Cell → V String
  | .at_ p => spanText sql p
  | .number i => .ok (toString i)
  | .null t => .ok ("CAST(NULL AS " ++ t ++ ")")

/-- 意味: `CASE x` の `x` の、値を持つ変数の名前。`n` は、`x` の始まりのバイト。 -/
def caseName (n : Nat) : String := "flowtract_case_" ++ toString n

/-- 意味: 場所 `v` の条件の文字列。`subject` があれば、その変数の値と `v` の式を `=` で比べる。 -/
def conditionText (sql : String) (subject : Option Nat) (v : Nat × Nat) : V String :=
  (spanText sql v).map fun e => match subject with
    | none => "(" ++ e ++ ")"
    | some n => "(" ++ caseName n ++ " = (" ++ e ++ "))"

/-- 意味: Flowtract が作る変数か FOR の変数 `name` を加えた、宣言された変数。スクリプトが同じ名前を使っていれば断る。 -/
def Declared.withOwn (known : Declared) (name : String) (type : Option String) : V Declared :=
  if (known.lookup (variableKey name)).isSome then refuse (.value "script" "DECLARE" ("the variable " ++ name) "another name; Flowtract uses this one for a condition, or a FOR declares it")
  else .ok ((variableKey name, type) :: known)

/-- 意味: 式 `e` が、文字列の定数 1 つで、確かにタイムゾーンの名前なら、その名前。 -/
def writtenZone (e : String) : Option String :=
  match textTokens e.toList with
  | some [.quoted b] => if !b.contains '\\' && Core.isZoneName (String.ofList b) then some (String.ofList b) else none
  | _ => none

/-- 意味: `@@time_zone` に式 `e` の値を入れる文の、種類と、解析器に渡す文字列。確かな名前の定数でなければ、NULL を断るエラーを式に添える。 -/
def zoneItem (e : String) : ItemKind × String :=
  match writtenZone e with
  | some z => (.zone (some z), "SELECT " ++ e)
  | none => (.zone none, "SELECT IFNULL((" ++ e ++ "), ERROR('@@time_zone is set to NULL'))")

/-- 意味: 文の文字列が `SET @@time_zone = 式` なら、その式の文字列。後ろの注釈は除く。式の後に括弧を続けて書くからである。 -/
def zoneText? (q : String) : Option String :=
  let next (ps : List Lex.Piece) := ps.dropWhile (·.isGap)
  let after (f : Lex.Piece → Bool) (ps : List Lex.Piece) : Option (List Lex.Piece) :=
    match next ps with
    | p :: ps => if f p then some ps else none
    | [] => none
  (((((after (·.upper == "SET") (Lex.lex q.toList)).bind (after (·.is '@'))).bind (after (·.is '@'))).bind (after (·.upper == "TIME_ZONE"))).bind
    (after (·.is '='))).map fun ps => String.ofList ((ps.reverse.dropWhile (·.isGap)).reverse.flatMap (·.chars))

/-- 意味: 代入先が、重ならないこと。 -/
def distinctTargets (what : String) (names : List String) : V Unit :=
  if (names.map variableKey).Nodup then .ok () else refuse (.value "script" what "a variable that is named twice" "a variable for each value")

/-- 意味: 式の、かっこ、負の符号、`,`、`STRUCT` のほかの部分が、どれも文字列か数か `NULL` か真偽値で、その中に、変数の型に合わせて別の型の値になりうるもの（数字で始まる文字列か、小数）が
あること。 -/
def adaptsText (e : String) : Bool :=
  let ps := Lex.solid (Lex.lex e.toList)
  let digits (p : Lex.Piece) : Bool := p.kind == .word && p.chars.head?.any (·.isDigit)
  ps.all (fun p => p.kind == .text || digits p || ["STRUCT", "NULL", "TRUE", "FALSE"].contains p.upper || p.is '(' || p.is ')' || p.is ',' || p.is '-' || p.is '.') &&
    ps.any (fun p => (p.kind == .text && p.before.isEmpty && p.body.head?.any (·.isDigit)) || p.is '.' || (digits p && p.chars.any fun c => c == 'e' || c == 'E' || c == '.'))

/-- 意味: 文字列を、名前と数はまとめて、記号は 1 文字ずつ、分けたもの。空白と注釈は除く。 -/
def wordsIn (cs : List Char) : List String := (Lex.solid (Lex.lex cs)).map (String.ofList ·.chars)

/-- 意味: 語の並びを、括弧の外の `,` で分けたもの。`depth` は、いま中にいる括弧の数、`cur` は、いまの部分の語（逆順）。 -/
def splitCommas : (depth : Nat) → (cur : List String) → List String → List (List String)
  | _, cur, [] => [cur.reverse]
  | 0, cur, "," :: ws => cur.reverse :: splitCommas 0 [] ws
  | d, cur, w :: ws =>
    splitCommas (if ["(", "[", "{"].contains w then d + 1 else if [")", "]", "}"].contains w then d - 1 else d) (w :: cur) ws

/-- 意味: `(e, …)` か `STRUCT(e, …)` と書かれた値の、式ごとの語の並び。ほかの書き方では「なし」。 -/
def rowParts (ws : List String) : Option (List (List String)) :=
  let ws := match ws with
    | w :: "(" :: r => if w.map Char.toUpper = "STRUCT" then "(" :: r else ws
    | ws => ws
  match ws with
  | "(" :: r => if r.getLast? = some ")" then some (splitCommas 0 [] r.dropLast) else none
  | _ => none

/-- 意味: 式 `e` が、`(a, b)` か `STRUCT(a, b)` のように、2 つ以上のフィールドを並べて書いたものであること。`(SELECT …)` は、そうでない。 -/
def listsFields (e : String) : Bool :=
  (rowParts (wordsIn e.toList)).any fun ps => 1 < ps.length && !((ps.head?.bind List.head?).any fun w => ["SELECT", "WITH"].contains (w.map Char.toUpper))

/-- 意味: `listsFields` が真の式の、フィールドごとの文字列。空白と注釈は空白 1 つにし、`STRUCT(e AS a)` の名前は除く。 -/
def fieldTexts (e : String) : List String :=
  let rec cut (depth : Nat) (cur : List Lex.Piece) : List Lex.Piece → List (List Lex.Piece)
    | [] => [cur.reverse]
    | p :: ps =>
      if depth = 0 && p.is ',' then cur.reverse :: cut 0 [] ps
      else cut (if p.is '(' || p.is '[' || p.is '{' then depth + 1 else if p.is ')' || p.is ']' || p.is '}' then depth - 1 else depth) (p :: cur) ps
  let back (ps : List Lex.Piece) := (ps.reverse.dropWhile (·.isGap)).reverse
  let inside := (back (((Lex.lex e.toList).dropWhile fun p => !p.is '(').drop 1)).dropLast
  (cut 0 [] inside).map fun ps =>
    let ps := back ps
    let named := match (Lex.solid ps).reverse with
      | _ :: a :: _ :: _ => a.upper == "AS"
      | _ => false
    let ps := if named then ((back ps.dropLast).dropLast) else ps
    String.ofList ((back (ps.dropWhile (·.isGap))).flatMap fun p => if p.isGap then [' '] else p.chars)

#guard fieldTexts "(n + 1, '2024-02-29')" = ["n + 1", "'2024-02-29'"] && fieldTexts "STRUCT(2 AS a, f(1, 2) /* , */ AS b)" = ["2", "f(1, 2)"]

/-- **An assignment to a variable whose type is not written.** The type is known to the analyzer only: IF gives a constant this type (`IF(TRUE, ('5'), n)`).

意味: 変数 `name`（型は `t`。書かれていなければ「なし」）に入れる式 `e` を計算する文字列。 -/
def givenText (name : String) (t : Option String) (e : String) : V String :=
  if t.isNone && adaptsText e then do .ok ("IF(TRUE, " ++ valueText none e ++ ", " ++ (← quotedName name) ++ ")") else .ok (valueText t e)

/-- **The type of a variable that is declared without one.** It is known here only where the DEFAULT is a constant of a type that its writing shows.

意味: 式 `e` が、文字列の定数か、10 進の整数の定数（`-` が付いてもよい）だけなら、その型。ほかの式では「なし」。 -/
def constantType (e : String) : Option String :=
  let whole (t : Lex.Piece) : Bool := t.kind == .word && t.chars.all Char.isDigit
  match Lex.solid (Lex.lex e.toList) with
  | [t] => if (Dynamic.value? t).isSome then some "STRING" else if whole t then some "INT64" else none
  | [s, t] => if s.is '-' && whole t then some "INT64" else none
  | _ => none

#guard constantType "'a'" = some "STRING" && constantType "-3" = some "INT64" && constantType "DATE '2020-01-01'" = none && constantType "1.5" = none && constantType "b'a'" = none

/-- 意味: 書かれた文 1 つの種類と、解析器に渡す文字列と、宣言された変数。条件の下の文でも同じである。 -/
def itemOf (sql whole : String) (known : Declared) : Shape → V (ItemKind × String × Declared)
  | .statement ddl => .ok (.statement ddl, whole, known)
  | .routine _ => .ok (.statement true, whole, known)
  | .change => .ok (.statement false, whole, known)
  | .leave | .close _ => .ok (.passed false, "SELECT 1", known)
  | .execute _ | .call _ | .back _ | .outside .. | .defined _ | .tableFunction .. | .transaction .. | .unturned .. => refuse (.inconsistent "script" "a statement that is written in another way")
  | .region => .ok (.passed true, "SELECT 1", known)
  | .zone v => do
    let x := zoneItem (← spanText sql v)
    .ok (x.1, x.2, known)
  | .subject v => do
    .ok (.declare [caseName v.1] true, "SELECT (" ++ (← spanText sql v) ++ ")", ← known.withOwn (caseName v.1) none)
  | .row name fields .. => do
    let vs ← mapV (fun (f : String × Option (Nat × Nat) × Cell) => do
      let t : Option String ← match f.2.1 with
        | some t => (spanText sql t).map some
        | none => .ok none
      .ok (valueText t (← f.2.2.written sql) ++ " AS " ++ (← quotedName f.1))) fields
    .ok (.declare [name] true, "SELECT " ++ "STRUCT(" ++ ", ".intercalate vs ++ ")", ← known.withOwn name none)
  | .other arm => refuse (.node "AnyASTStatementProto" arm)
  | .test .. | .turn _ => refuse (.inconsistent "script" "a condition without a use")
  | .declare names type value =>
    let keys := names.map variableKey
    if keys.any (fun k => (known.lookup k).isSome) || !decide keys.Nodup then
      refuse (.value "script" "DECLARE" ("a second variable with the name of an earlier one: " ++ ", ".intercalate names) "one variable of a name")
    else match type, value with
      | none, none => refuse (.inconsistent "ASTVariableDeclarationProto" "neither a type nor a value")
      | some t, v => do
        let t ← declaredType "DECLARE" sql t
        let e ← match v with
          | some v => spanText sql v
          | none => .ok "NULL"
        .ok (.declare names v.isSome, "SELECT " ++ ", ".intercalate (names.map fun _ => valueText (some t) e) ++ (if v.isSome then measuredText e else ""),
          keys.map (·, some t) ++ known)
      | none, some v => do
        let e ← spanText sql v
        .ok (.declare names true, "SELECT " ++ ", ".intercalate (names.map fun _ => valueText none e), keys.map (·, constantType e) ++ known)
  | .set name v =>
    match known.lookup (variableKey name) with
    | none => refuse (.value "script" "SET" name "a variable that the script declares")
    | some t => do
      let e ← spanText sql v
      .ok (.set name, "SELECT " ++ (← givenText name t e) ++ measuredText e, known)
  | .fields names v =>
    match names.find? fun n => (known.lookup (variableKey n)).isNone with
    | some n => refuse (.value "script" "SET" n "a variable that the script declares")
    | none =>
      match names.find? fun n => (known.lookup (variableKey n)).any fun t => t.any limitedType with
      | some n => refuse (.value "script" "SET" ("several variables at once, one of them " ++ n ++ ", whose type has a length or a precision") "SET of this variable alone")
      | none => do
        distinctTargets "SET" names
        let e ← spanText sql v
        match names.mapM fun n => (known.lookup (variableKey n)).join, adaptsText e || listsFields e with
        | some ts, true => .ok (.fields names, "SELECT " ++ valueText (some ("STRUCT<" ++ ", ".intercalate ts ++ ">")) e ++ measuredText e, known)
        | _, _ =>
          if listsFields e && (fieldTexts e).length == names.length then do
            let values ← mapV (fun (n, e) => givenText n (known.lookup (variableKey n)).join e) (names.zip (fieldTexts e))
            .ok (.fields names, "SELECT STRUCT(" ++ ", ".intercalate values ++ ")" ++ measuredText e, known)
          else .ok (.fields names, "SELECT " ++ valueText none e, known)

/-- 意味: 切り出すもの 1 つの種類と、解析器に渡す文字列と、その後に宣言されている変数。 -/
def Cut.item (sql whole : String) (known : Declared) (c : Cut) : V (ItemKind × String × Declared) :=
  c.allowed >>= fun _ =>
    match c.duty with
    | .plain s => itemOf sql whole known s
    | .skip => .ok (.passed true, "SELECT 1", known)
    | .raise => .ok (.statement false, "ASSERT FALSE", known)
    | .ask x v want counted => do
      let e := (← conditionText sql x v) ++ " IS TRUE"
      .ok (.statement false, "ASSERT " ++ (if want then e else "NOT (" ++ e ++ ")") ++ (if counted then guessed else ""), known)
    | .flag x v k => do
      .ok (.declare [openName k] true, "SELECT " ++ (← conditionText sql x v) ++ " IS TRUE", ← known.withOwn (openName k) (some "BOOL"))
    | .otherwise k => do
      .ok (.declare [openName (k + 1)] true, "SELECT NOT " ++ openName k, ← known.withOwn (openName (k + 1)) (some "BOOL"))

/-- 意味: 条件と、`CASE x` の `x` と、FOR の問い合わせであること。 -/
def Duty.isCondition : Duty → Bool
  | .ask .. | .flag .. | .plain (.subject _) | .plain (.row ..) => true
  | _ => false

/-- The parser leaves the brackets around an expression out of its place (`googlesql.tm`, `parenthesized_expression_not_a_query`). Those
behind a condition belong to it.

意味: 条件の後ろの、空白と閉じ括弧と、残り。条件でなければ、残りだけ。 -/
def closing (d : Duty) (cs : List Char) : List Char × List Char :=
  if d.isCondition then (cs.takeWhile fun c => Lex.isBlank c || c == ')', cs.dropWhile fun c => Lex.isBlank c || c == ')') else ([], cs)

theorem closing_append (d : Duty) (cs : List Char) : (closing d cs).1 ++ (closing d cs).2 = cs := by
  unfold closing
  split
  · exact List.takeWhile_append_dropWhile
  · rfl

/-- 意味: ブロックの終わりなら、そこで終わる変数。 -/
def Cut.closes (c : Cut) : Option (List String) :=
  match c.duty with
  | .plain (.close names) => some names
  | _ => none

/-! ## One statement written as several -/

/-- 意味: 契約が宣言した、スクリプトの外の処理の効果 1 つ。`fn` と `inputs` は、契約の関数の名前と入力の列の名前。`widths` は、関数の入力の
テーブルごとの列の数。`outputs` は、関数の結果の列の名前。定数の引数もモデルも無い表関数の契約でなければ「なし」で、その契約は、効果には使えない。 -/
structure Served where
  effect : Core.OutsideEffect
  fn : String
  inputs : List String
  widths : Option (List Nat)
  outputs : List String := []
  deriving DecidableEq, Repr

/-- 意味: 切り出しの途中で覚えておくこと。

* `known` — 宣言された変数。見えないものも含む
* `texts` — 値がスクリプトに書かれている変数と、その値の推測
* `frames` — 手続きの本体を読んでいるとき、呼び出しの前の `known` と `texts` と、値を別の変数に取っておいた変数（`ProcCall.kept`）。いちばん内側の呼び出しが先頭
* `zoned` — ここまでに `SET @@time_zone` があったこと
* `ended` — ブロックか手続きとともに終わった変数の名前。同じ名前が再び宣言されれば、除く。`Scope.vars` には残るので、文に見えないものとして渡す
* `gates` — 条件の番号（`Duty.flag`）ごとの、成り立つかどうかの推測。推測できない条件は、無い -/
structure Cutting where
  known : Declared := []
  texts : Dynamic.Texts := []
  frames : List (Declared × Dynamic.Texts × List String) := []
  zoned : Bool := false
  ended : List String := []
  gates : List (Nat × Bool) := []

/-- 意味: 条件 `gate` の付いた文を実行するかどうかの推測。条件が無ければ、実行する。分からなければ「なし」。 -/
def Cutting.runs (st : Cutting) : Option Nat → Option Bool
  | none => some true
  | some g => st.gates.lookup g

/-- An IF whose condition the script itself decides runs one of its sides only. What rests on this guess is confirmed where a text or a number that was computed with it is used.

意味: 条件を計算した後の、`gates`。`gate` は、その IF 自身に付いた条件。 -/
def Cutting.decided (st : Cutting) (sql : String) (gate : Option Nat) : Duty → List (Nat × Bool)
  | .flag x v k =>
    let rest := st.gates.filter fun g => g.1 != k && g.1 != k + 1
    match st.runs gate, if x.isNone then (textAt sql v).bind (Dynamic.guessTruth st.texts) else none with
    | some false, _ => (k, false) :: (k + 1, false) :: rest
    | some true, some b => (k, b) :: (k + 1, !b) :: rest
    -- inside an IF that is not known, one of the two sides is still known not to run
    | none, some b => (if b then k + 1 else k, false) :: rest
    | _, none => rest
  | _ => st.gates

/-- 意味: 1 つの文の代わりに書く文 1 つ。`hides` は、`Script.Item` と同じ。 -/
structure Piece where
  kind : ItemKind
  sql : String
  hides : List String

/-- 意味: 文に見えない変数の名前。終わった変数と、手続きの本体では、呼び出し側の変数。本体の引数か変数と同じ名前なら、本体のものが見える。Flowtract が作った変数は、条件のために
見えたままにする。 -/
def Cutting.hides (st : Cutting) : List String :=
  ((match st.frames with
    | [] => []
    | f :: _ => (f.1.map (·.1)).filter fun n => !(f.2.2.contains n && (st.known.lookup n).isSome)) ++ st.ended).filter (!Dynamic.isOwn ·)

/-- 意味: 変数 `n` が宣言されていて、見えること。 -/
def Cutting.sees (st : Cutting) (n : String) : Bool := (st.known.lookup (variableKey n)).isSome && !st.hides.contains (variableKey n)

/-- 意味: 変数 `names` の値の推測を忘れること。 -/
def Cutting.forget (st : Cutting) (names : List String) : Cutting :=
  { st with texts := st.texts.filter fun x => !(names.map variableKey).contains (Dynamic.owner x.1) }

/-- 意味: 変数の名前に `.` が無いこと。`.` のある名前は、FOR の変数のフィールドを表す（`Dynamic.Texts`）。 -/
def ownName (n : String) : Bool := !n.toList.contains '.'

/-- 意味: 変数 `names` に式 `e` の値が入った後の、値の推測。推測できなければ、忘れる。 -/
def Cutting.learn (st : Cutting) (names : List String) (e : String) : Cutting :=
  let st' := st.forget names
  match guessText st.texts e with
  | some v => { st' with texts := (names.filter ownName).map (fun n => (variableKey n, v)) ++ st'.texts }
  | none => st'

/-- 意味: 宣言された変数の並びから、名前が `names`（小文字）にあるものを除いたもの。 -/
def Declared.without (known : Declared) (names : List String) : Declared := known.filter fun k => !names.contains k.1

theorem Declared.lookup_without {known : Declared} {names : List String} {n : String} (h : n ∈ names) : (known.without names).lookup n = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  have h1 := (List.mem_filter.1 hp).2
  rw [bne_iff_ne]
  rintro rfl
  simp [h] at h1

/-- 意味: ブロックの終わりで、変数 `names` を除くこと。その名前は、再び宣言されるまで、どの文からも見えない。 -/
def Cutting.close (st : Cutting) (names : List String) : Cutting :=
  { st.forget names with known := st.known.without (names.map variableKey), ended := names.map variableKey ++ st.ended }

/-- 意味: 型 `t` の変数で、値の推測を使えること。型が分からないとき（書かれていず、`constantType` も分からない）と、ほかの型では、変数に入れた値の文字列が、書かれた式の文字列と違いうる（DATE の `'2020-1-1'` は `2020-01-01` になる）。 -/
def textType : Option String → Bool
  | none => false
  | some t => match Lex.solid (Lex.lex t.toList) with
    | k :: rest => k.upper == "STRING" || (rest.isEmpty && (k.upper == "INT64" || Schema.aliased? k.upper == some .int64))
    | [] => false

/-- 意味: 宣言された変数を `known` にしたもの。値の推測は、`textType` の型の変数のものと、FOR の変数のフィールドのものだけを残す。`known` にある名前は、終わった変数から除く。 -/
def Cutting.typed (st : Cutting) (known : Declared) : Cutting :=
  { st with known := known, texts := st.texts.filter fun x => (known.lookup (Dynamic.owner x.1)).any fun t => !ownName x.1 || textType t, ended := st.ended.filter fun n => (known.lookup n).isNone }

/-- 意味: 場所 `v` の式の値が、変数 `names` に入った後の、値の推測。実行されないと推測した代入の後では、変わらない。実行されるかどうかを推測できない代入の後では、分からない。 -/
def Cutting.value (st : Cutting) (sql : String) (gate : Option Nat) (names : List String) (v : Nat × Nat) : Cutting :=
  match st.runs gate, textAt sql v with
  | some true, some e => st.learn names e
  | some false, _ => st
  | _, _ => st.forget names

/-- The variables have to be forgotten before.

意味: 変数の値の推測 `vs` を加えたもの。値の推測を使えない型の変数（`textType`）のものは、加えない。条件 `gate` があり、実行されると推測できない代入の後では、何も加えない。2 度書かれた変数は、どの値が残るかを決めないので、加えない。 -/
def Cutting.note (st : Cutting) (gate : Option Nat) (vs : List (String × String)) : Cutting :=
  { st with texts := ((if st.runs gate = some true then vs else []).filter fun x => ownName x.1 && (st.known.lookup (variableKey x.1)).any textType && (vs.filter fun y => variableKey y.1 == variableKey x.1).length == 1).map (fun x => (variableKey x.1, x.2)) ++ st.texts }

/-- 意味: 場所 `v` の値の組が、変数 `names` に入った後の、値の推測。どの値も、代入の前の値で計算する。 -/
def Cutting.row (st : Cutting) (sql : String) (gate : Option Nat) (names : List String) (v : Nat × Nat) : Cutting :=
  if st.runs gate = some false then st else (st.forget names).note gate (match (textAt sql v).bind (Dynamic.guessRow st.texts) with
    | some vs => if vs.length = names.length then names.zip vs else []
    | none => [])

/-- 意味: 書かれた文の後の、値の推測。 -/
def Cutting.after (st : Cutting) (sql : String) (gate : Option Nat) : Shape → Cutting
  | .declare names _ (some v) => st.value sql gate names v
  | .set name v => st.value sql gate [name] v
  | .fields names v => st.row sql gate names v
  | .declare names _ none => st.forget names
  | .row name fields .. =>
    let st' := st.forget [name]
    { st' with texts := ((fields.filter fun f => f.2.1.all fun t => textType (textAt sql t)).filterMap fun f => ((f.2.2.written sql).toOption.bind (guessText [])).map fun v => (variableKey name ++ "." ++ variableKey f.1, v)) ++ st'.texts }
  | _ => st

/-- A statement of a loop is written once for every round, with the same names of Flowtract.

意味: 前の回に、同じ場所の文のために Flowtract が作った変数を除いたもの。 -/
def Cutting.again (st : Cutting) (d : Duty) : Cutting :=
  let begins (p n : String) : Bool := p.toList.isPrefixOf n.toList
  let old (n : String) : Bool := match d with
    | .plain (.subject v) => n == caseName v.1
    | .plain (.execute x) => begins ("flowtract_using_" ++ toString x.start ++ "_") n || begins ("flowtract_arg_" ++ toString x.start ++ "_") n
    | .plain (.outside _ _ start) => begins ("flowtract_arg_" ++ toString start ++ "_") n
    | _ => false
  { st with known := st.known.filter fun k => !old k.1 }

/-- 意味: 文の無い所に置く、何もしない文。 -/
def idle : Piece := ⟨.passed false, "SELECT 1", []⟩

/-- 意味: 代入先の変数 `n` に、`EXECUTE IMMEDIATE … INTO`、`CALL` の結果を入れられること。`what` は文の種類。 -/
def Cutting.target (st : Cutting) (what n : String) : V Unit :=
  if !st.sees n then refuse (.value "script" what ("a result for " ++ n) "a variable that the script declares")
  else if ((st.known.lookup (variableKey n)).bind id).any limitedType then
    refuse (.value "script" what ("a result for the variable " ++ n ++ ", whose type has a length or a precision") "a variable without such a limit; SET it afterwards")
  else .ok ()

/-- 意味: 式 `es` の値を持つ、Flowtract の変数を宣言する文と、その後に宣言されている変数。`base` は変数の名前の始まり、`hides` は、式に見えない変数。 -/
def holders (hides : List String) (base : String) : Nat → Declared → List String → V (List Piece × Declared)
  | _, known, [] => .ok ([], known)
  | i, known, e :: es => do
    let name := base ++ toString i
    let known ← known.withOwn name none
    let r ← holders hides base (i + 1) known es
    .ok (⟨.declare [name] true, "SELECT (" ++ e ++ ")", hides⟩ :: r.1, r.2)

/-! ### EXECUTE IMMEDIATE -/

/-- 意味: `EXECUTE IMMEDIATE` で実行する文字列について、外で確かめること。 -/
def textNote (t : String) : String :=
  "EXECUTE IMMEDIATE runs a text that Flowtract computed from the script: " ++ t ++
    " BigQuery looks at this text only when it runs it, so compiling the script does not show that it is valid. Confirm outside that it is."

/-- 意味: 問い合わせ `q` のただ 1 つの行を、変数 `names` に入れる文。行が無ければ NULL、2 行以上ならエラー。変数が 2 つ以上なら、問い合わせを 1 回だけ実行するために、
一時テーブルに入れてから読む。テーブルの列の型は、変数の型。問い合わせの列の型も同じことを、先に確かめる（`ItemKind.fits`）。 -/
def intoPieces (st : Cutting) (hides : List String) (start : Nat) (q : String) (names : List String) : V (List Piece) := do
  let _ ← mapV (st.target "EXECUTE IMMEDIATE") names
  distinctTargets "EXECUTE IMMEDIATE" names
  match names with
  | [n] => .ok [⟨.into n none, "SELECT (\n" ++ q ++ "\n)", hides⟩]
  | _ => do
    let types ← mapV (fun n => match (st.known.lookup (variableKey n)).bind id with
      | some t => if ((Lex.lex t.toList).any (·.upper == "ARRAY")) then refuse (.value "script" "EXECUTE IMMEDIATE" ("INTO with the array " ++ n ++ " and other variables") "INTO this variable alone") else .ok t
      | none => refuse (.value "script" "EXECUTE IMMEDIATE" ("INTO with several variables, one of them " ++ n ++ ", which was declared without a type") "DECLARE with a type")) names
    let name := "flowtract_into_" ++ toString start
    let table := "`" ++ name ++ "`"
    let columns := types.zipIdx.map fun (t, i) => "c" ++ toString (i + 1) ++ " " ++ t
    .ok (⟨.fits names, q, hides⟩ :: ⟨.statement true, "CREATE OR REPLACE TEMP TABLE " ++ table ++ " (" ++ ", ".intercalate columns ++ ") AS (\n" ++ q ++ "\n)", hides⟩ ::
      names.zipIdx.map fun (n, i) => ⟨.into n (some ⟨name, i, names.length⟩), "SELECT (SELECT c" ++ toString (i + 1) ++ " FROM " ++ table ++ ")", hides⟩)

/-- 意味: 実行する文字列の式 `e` の値が、スクリプトだけからは分からないことの、理由になる変数を挙げる文。そのような変数が無ければ、空。 -/
def Cutting.unknown (st : Cutting) (e : String) : String :=
  match Dynamic.unknownIn st.texts ((st.known.map (·.1)).filter fun n => !st.hides.contains n && !Dynamic.isOwn n) e with
  | [] => ""
  | ns => " (the script alone does not determine the value here of: " ++ ", ".intercalate ns ++ ")"

/-- **EXECUTE IMMEDIATE with a text that was computed.** The first statement asserts that the text is `t`, so no established verification rests on how `t` was found.

意味: 実行する文字列の推測が `t` であるときの、`EXECUTE IMMEDIATE` の代わりの文。`e` は、文字列の式。`gate` は、文に付いた条件。実行されないと推測した文では、`LIMIT` か `OFFSET` の後の値が分からないか、0 以上の整数でなければ 0 と書き、
そうであることを確かめる ASSERT も、文と同じ条件の下に置く。 -/
def textPieces (sql : String) (st : Cutting) (gate : Option Nat) (x : Execute) (e t : String) : V (Piece × List Piece × Cutting) := do
  let ts := Dynamic.withoutEnd (Lex.lex t.toList)
  match Dynamic.problem? ts with
  | some why => refuse (.value "script" "EXECUTE IMMEDIATE" why "a text with one statement")
  | none => do
    let values ← mapV (fun u => spanText sql u.1) x.values
    let base := "flowtract_using_" ++ toString x.start ++ "_"
    let h ← holders st.hides base 0 st.known values
    match Dynamic.fill (x.values.zipIdx.map fun (u, i) => (u.2.map variableKey, base ++ toString i)) .plain 0 ts with
    | none => refuse (.value "script" "EXECUTE IMMEDIATE" "parameters of the text and values of USING that do not fit" "one value for every ?, or a name for every @name")
    | some q => do
      let q := String.ofList (if values.isEmpty then q else Dynamic.unnamed Dynamic.isOwn [false] false false (Lex.lex q))
      -- the text sees none of the variables that were there before its values
      let hides := st.known.map (·.1) ++ st.hides
      let off := st.runs gate = some false
      let guesses := values.zipIdx.filterMap fun (v, i) => ((if off then some (((guessText st.texts v).filter fun g => !g.isEmpty && g.toList.all Char.isDigit).getD "0") else guessText st.texts v)).map (base ++ toString i, ·)
      let numbers := Dynamic.counted guesses false (Lex.lex q.toList)
      let q := String.ofList numbers.1
      let open' := (values.zipIdx.filter fun (_, i) => (Dynamic.uncounted false (Lex.lex numbers.1)).contains (base ++ toString i)).map (·.1)
      let sure := numbers.2.eraseDups.map fun (n, v) => (⟨.statement false, "ASSERT " ++ n ++ " = " ++ v ++ guessed, hides⟩ : Piece)
      let zone := if x.into.isEmpty then zoneText? q else none
      let body ← if !open'.isEmpty then refuse (.value "script" "EXECUTE IMMEDIATE"
            ("a parameter behind LIMIT or OFFSET for which the script alone does not determine a whole number from 0 on: " ++ ", ".intercalate open' ++ st.unknown (", ".intercalate open'))
            "a value that the script itself computes from written constants, or an integer literal behind LIMIT or OFFSET")
        else if let some v := zone then let y := zoneItem v; .ok [(⟨y.1, y.2, hides⟩ : Piece)]
        else if x.into.isEmpty then .ok [(⟨.statement true, q, hides⟩ : Piece)]
        else if !Dynamic.balanced 0 ts || Dynamic.givesValue (Lex.solid ts) then
          refuse (.value "script" "EXECUTE IMMEDIATE" "INTO with a text that is no query of columns" "a query without AS STRUCT and AS VALUE")
        else intoPieces st hides x.start q x.into
      .ok (⟨.statement false, "ASSERT (" ++ e ++ ") = " ++ Dynamic.literal t ++ guessed, st.hides⟩, h.1 ++ (sure ++ body) ++ [⟨.noted (textNote t) [] [] [], "SELECT 1", []⟩],
        { st.forget (if off then [] else x.into) with known := h.2, zoned := st.zoned || zone.isSome })

/-- 意味: 文字列 `t` を実行する `EXECUTE IMMEDIATE … INTO` の後の、変数の値の推測。文字列が、テーブルを読まない `SELECT` で、どの列の値も分かるときだけ。 -/
def Execute.gives (sql : String) (st : Cutting) (x : Execute) (t : String) : List (String × String) :=
  let name (i : Nat) : String := "flowtract_using_" ++ toString i
  let known : Dynamic.Texts := x.values.zipIdx.filterMap fun (u, i) => ((textAt sql u.1).bind (guessText st.texts)).map (name i, ·)
  match (Dynamic.fill (x.values.zipIdx.map fun (u, i) => (u.2.map variableKey, name i)) .plain 0 (Dynamic.withoutEnd (Lex.lex t.toList))).bind (Dynamic.guessSelect known) with
  | some vs => if vs.length = x.into.length then x.into.zip vs else []
  | none => []

/-! ### Processing that is known by a contract -/

/-- 意味: 宣言された効果について、外で確かめること。`tables` は、行だけを変えるテーブル、`made` は、作るか作り直すテーブル、`variables` は、値を受け取る変数。それぞれに、契約の関数の名前を付ける。`kept` は、引数に書かれた変数のうち、どの契約も値を与えないもの。 -/
def effectNote (what : String) (tables made variables kept : List String) : String :=
  "The outside processing " ++ what ++ " has only the effects that the contracts of the project declare for it, each under the name of a function of the project: it changes the rows of the tables [" ++ ", ".intercalate tables ++
    "], makes or replaces the tables [" ++ ", ".intercalate made ++ "] and gives the variables [" ++ ", ".intercalate variables ++
    "] new values. These variables are handed over and keep their value, because no contract gives them one: [" ++ ", ".intercalate kept ++ "]; confirm that none of them stands at an OUT or INOUT parameter that the processing sets. (For EXECUTE IMMEDIATE this list is empty: it hands over values, not variables, and gives new values only to the variables behind INTO.) Confirm outside that this list is complete: the processing changes nothing else that the pipeline reads or calls, no other variable of the script and no system variable (a time zone set with @@time_zone would hold for the statements after it). The result of the function named with a table is every row that the table has after the processing, not only the rows that it adds: rows that were there before and stay are among them. The processing does not drop a table whose rows it changes, make it anew or alter it: the columns, generated columns, NOT NULL, lengths, precisions, default values, rounding modes, collations, partitioning, clustering, options and keys stay as they are. A table that it makes or replaces has the declared columns in the declared order afterwards, without generated columns, NOT NULL, lengths, precisions, default values, rounding modes, collations, partitioning, clustering, a required partition filter, an expiration or another option, and with no primary or foreign key that the SQL of the project does not declare. The tables that it reads can change while it runs, and the model gives each one content, those of all of them at one moment: confirm that what the contracts promise also holds then, for contents that all these tables had together at one moment of that time. Confirm as well that every table or view that this pipeline writes and that the processing reads, also through what it calls, stands in the `reads` of each contract whose result depends on it: Flowtract does not see what the processing reads, and nothing may be assumed about data that the pipeline makes itself without naming the table. The processing begins no transaction that is still open when it ends, and ends none that was open before: a transaction left open is rolled back at the end of the script, and with it what later statements write. The pages of BigQuery do not say whether a procedure can do either."

/-- 意味: 幅の並び `ws` のとおりに、名前の並びをテーブルごとに切ったもの。 -/
def cutNames : List Nat → List String → List (List String)
  | [], _ => []
  | w :: ws, ns => ns.take w :: cutNames ws (ns.drop w)

/-- 意味: 契約の関数の入力が、処理に渡すものと合わないときに断る理由。 -/
def Served.misfit {α : Type} (s : Served) (what : String) : V α :=
  refuse (.value "script" what ("the input of the contract of " ++ s.fn)
    "the tables it reads, in the order of `reads`, and then, if there are arguments, one table of their own with one column for each argument, also for the only table that is read (for EXECUTE IMMEDIATE the first argument is the text that is run, a STRING, and the values of USING follow). For example `form := .tables [[.int64], [.string]] …` for one column of the table and one argument; `.table` does only for one table without arguments, and for arguments without a table")

/-- 意味: 契約の関数に渡す表 1 つ。`columns` は、テーブル `source` の列、`values` は、変数と、その値を入れる列の名前。`source` が無ければ、ちょうど 1 行の表である。 -/
def Served.handed (s : Served) (what : String) (columns : List String) (values : List (String × String)) (source : Option String) : V String := do
  if columns.isEmpty && values.isEmpty then s.misfit what else
    let cs ← mapV quotedName columns
    let vs ← mapV (fun (x : String × String) => do .ok ((← quotedName x.1) ++ " AS " ++ (← quotedName x.2))) values
    let t ← match source with
      | none => .ok ""
      | some t => (quotedName t).map (" FROM " ++ ·)
    .ok ("(SELECT " ++ ", ".intercalate (cs ++ vs) ++ t ++ ")")

/-- 意味: 効果 `s` の契約の関数に渡す表の並び。`ws` は、表ごとの列の数、`args` は、引数の値を持つ変数。

引数は、読むテーブルとは別の、1 行の表だけで渡す（`call_hands`）。読むテーブルの列の後に並べる形は断る。契約の書き手がテーブルの列として挙げた名前に、引数が
黙って入りうるためと、テーブルに行が無いとき、引数の値がどこにも残らないためである。 -/
def Served.parts (s : Served) (what : String) (args : List String) (ws : List Nat) : V (List String) :=
  let ts := s.effect.reads
  let cut := cutNames ws s.inputs
  let last := cut.drop ts.length
  if ws.length ≠ ts.length + (if args.isEmpty then 0 else 1) || (last.head?.any fun l => l.length ≠ args.length) then s.misfit what
  else (mapV (fun (x : List String × String) => s.handed what x.1 [] (some x.2)) (cut.zip ts)).bind fun tables =>
    (mapV (fun l => s.handed what [] (args.zip l) none) last).map (tables ++ ·)

/-- 意味: 効果 `s` の契約の関数の呼び出し。`args` は、引数の値を持つ変数。入力の並びは、`Core.OutsideEffect` が述べるとおり。 -/
def Served.call (s : Served) (what : String) (args : List String) : V String :=
  match s.widths with
  | none => refuse (.value "script" what ("the contract of " ++ s.fn) "a contract of the form table or tables, without a model and without constant arguments")
  | some ws =>
    if ws.sum ≠ s.inputs.length then s.misfit what
    else (s.parts what args ws).bind fun parts => (quotedName s.fn).map fun fn => fn ++ "(" ++ ", ".intercalate parts ++ ")"

theorem mapV_to {α β : Type} {f : α → V β} : ∀ {l : List α} {m : List β}, mapV f l = .ok m → ∀ a ∈ l, ∃ b ∈ m, f a = .ok b
  | [], _, _, _, ha => by cases ha
  | x :: xs, m, h, a, ha => by
    obtain ⟨p, h1, rfl⟩ := map_ok.1 h
    obtain ⟨h2, h3⟩ := both_ok.1 h1
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨p.1, by simp, h2⟩
    · obtain ⟨b, hb, h4⟩ := mapV_to h3 a ha
      exact ⟨b, by simp [hb], h4⟩

theorem mapV_length {α β : Type} {f : α → V β} : ∀ {l : List α} {m : List β}, mapV f l = .ok m → m.length = l.length
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    obtain ⟨p, h1, rfl⟩ := map_ok.1 h
    simp [mapV_length (both_ok.1 h1).2]

/-- **Everything that is handed over is an argument of the call.** The function of the contract gets the columns the contract names of each table that is read, one table after the other, and
every argument in a table without FROM, which has one row whatever the tables hold.

題名: 処理に渡す引数のすべてが、テーブルを読まない 1 行の表として、契約の関数に渡る。引数が無ければ、その表も無い。その前に、契約の読むテーブルが、契約の挙げる列とともに順に並ぶ。引数が、読むテーブルの列の名前で渡ることも、テーブルの行の数によって消えることも無い

述べていないこと: 書いた文を解析器が読み、変換した計画が、この順の表を渡すこと。そこは、解析器の答えを信頼する。変換した計画については、`handed_apart` が述べる。

変数:
* `s` — 契約が述べる効果
* `what` — 文の種類
* `args` — 引数の値を持つ変数
* `q` — 契約の関数の呼び出し
* `ws` — 契約の形の、表ごとの列の数
* `ts` — 読むテーブルの部分
* `rest` — 引数の部分。引数が無ければ空
* `ls` — 引数の値を入れる列の名前
* `row` — 引数の行 -/
theorem call_hands {s : Served} {what : String} {args : List String} {q : String} (h : s.call what args = .ok q) :
    ∃ fn ws ts rest, quotedName s.fn = .ok fn ∧ s.widths = some ws ∧ ts.length = s.effect.reads.length ∧
      mapV (fun (x : List String × String) => s.handed what x.1 [] (some x.2)) ((cutNames ws s.inputs).zip s.effect.reads) = .ok ts ∧
      (args = [] ∧ rest = [] ∨ args ≠ [] ∧ ∃ ls row, rest = [row] ∧ ls.length = args.length ∧ s.handed what [] (args.zip ls) none = .ok row) ∧
      q = fn ++ "(" ++ ", ".intercalate (ts ++ rest) ++ ")" := by
  have hcut : ∀ (ws : List Nat) (ns : List String), (cutNames ws ns).length = ws.length := by
    intro ws
    induction ws with
    | nil => intro; rfl
    | cons w ws ih => intro ns; simp [cutNames, ih]
  unfold Served.call at h
  split at h
  · cases h
  rename_i ws hws
  split at h
  · cases h
  obtain ⟨parts, hp, h⟩ := bind_ok.1 h
  obtain ⟨fn, hfn, rfl⟩ := map_ok.1 h
  unfold Served.parts at hp
  dsimp only at hp
  generalize hx : (if args.isEmpty = true then 0 else 1) = extra at hp
  split at hp
  · cases hp
  rename_i hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Decidable.not_not] at hc
  obtain ⟨tables, h1, hp⟩ := bind_ok.1 hp
  obtain ⟨rows, h2, rfl⟩ := map_ok.1 hp
  have ht : tables.length = s.effect.reads.length := by
    rw [mapV_length h1, List.length_zip, hcut, hc.1]; omega
  by_cases ha : args = []
  · subst ha
    have hd : (cutNames ws s.inputs).drop s.effect.reads.length = [] := List.drop_eq_nil_iff.2 (by rw [hcut, hc.1, ← hx]; simp)
    rw [hd] at h2
    cases h2
    exact ⟨fn, ws, tables, [], hfn, hws, ht, h1, .inl ⟨rfl, rfl⟩, rfl⟩
  have hne : extra = 1 := by rw [← hx]; cases args <;> simp_all
  subst hne
  obtain ⟨l, hl⟩ := List.length_eq_one_iff.1 (show ((cutNames ws s.inputs).drop s.effect.reads.length).length = 1 by rw [List.length_drop, hcut, hc.1]; simp)
  rw [hl] at h2 hc
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (mapV_length h2)
  obtain ⟨z, hz, h4⟩ := mapV_to h2 l (by simp)
  cases List.mem_singleton.1 hz
  exact ⟨fn, ws, tables, [y], hfn, hws, ht, h1, .inr ⟨ha, l, y, rfl, by simpa using hc.2, h4⟩, rfl⟩

/-- 題名: 契約の関数の呼び出しには、契約の書くとおりの関数の名前が、引用符の間に現れる -/
theorem call_names {s : Served} {what : String} {args : List String} {q : String} (h : s.call what args = .ok q) : ("`" ++ s.fn ++ "`").toList <:+: q.toList := by
  obtain ⟨fn, _, ts, rest, hfn, -, -, -, -, rfl⟩ := call_hands h
  unfold quotedName at hfn
  split at hfn
  · cases hfn
  cases hfn
  simp only [String.toList_append, List.append_assoc]
  exact ⟨[], _, by simp; rfl⟩

/-- 意味: 契約 `s` の述べるテーブル `name`（引用符を付けたもの）の新しい行を、関数の呼び出し `q` から書く文と、処理のどのテーブルに書くよりも前に置く文。作り直すと述べていれば、作り直す文 1 つ。行だけを変えると述べていれば、行を入れ替える文 1 つ
（`ItemKind.refill`）で、テーブルのほかの性質は変わらない。関数がそのテーブル自身を読むときは、入れ替える前に、結果を一時テーブル `temp` に入れておく。 -/
def Served.pieces (s : Served) (what name q temp : String) (own : Bool) (hides : List String) : V (List Piece × Piece) :=
  if s.effect.gives.makes then .ok ([], ⟨.statement true, "CREATE OR REPLACE TABLE " ++ name ++ " AS SELECT * FROM " ++ q, hides⟩)
  else if s.outputs.isEmpty then refuse (.value "script" what ("the contract of " ++ s.fn) "a contract of the form table or tables whose result has the columns of the table")
  else (mapV quotedName s.outputs).map fun cs =>
    let into (source : String) : Piece := ⟨.refill s.outputs, "INSERT INTO " ++ name ++ " (" ++ ", ".intercalate cs ++ ") SELECT * FROM " ++ source, hides⟩
    if own then ([⟨.statement true, "CREATE OR REPLACE TEMP TABLE " ++ temp ++ " AS SELECT * FROM " ++ q, hides⟩], into temp) else ([], into q)

/-- 意味: テーブルに書く効果の文と、そのどれよりも前に置く、結果を取っておく文。`base` は、一時テーブルの名前の初めの部分。順に実行する。前の効果が書いたテーブルを読む効果は断る。どの効果も、処理の前の内容から決まるためである。 -/
def writtenPieces (what base : String) (args hides : List String) : (written : List String) → List (String × Served) → V (List Piece × List Piece)
  | _, [] => .ok ([], [])
  | written, (t, s) :: rest => do
    if written.contains t then refuse (.value "script" what ("two contracts for the content of " ++ t) "one contract for each table")
    if s.effect.reads.any written.contains then
      refuse (.value "script" what ("a contract that reads a table that another contract of the same processing writes: " ++ s.fn) "effects that depend on the tables before the processing; list the one that reads first")
    let q ← s.call what args
    let name ← quotedName t
    let ps ← s.pieces what name q ("`" ++ base ++ toString written.length ++ "`") (s.effect.reads.contains t) hides
    let r ← writtenPieces what base args hides (t :: written) rest
    .ok (ps.1 ++ r.1, ps.2 :: r.2)

/-- 意味: 書かれるテーブルのうち、作るか作り直すと述べられたもの（`made` が偽なら、行だけを変えると述べられたもの）に、契約の関数の名前を付けたもの。 -/
def namedWrites (made : Bool) (tables : List (String × Served)) : List String :=
  (tables.filter fun x => x.2.effect.gives.makes == made).map fun x => x.1 ++ " (" ++ x.2.fn ++ ")"

/-- 意味: 本体の分からない処理を受け付けるために要ること。 -/
def effectsRule : String :=
  "a text or a procedure that the script itself determines, or contracts whose effect names exactly this statement and that together declare everything it does (the function of such a contract gets the tables of `reads` and then a table of one row with the arguments; for EXECUTE IMMEDIATE the text that is run is the first of them, a STRING, and the values of USING follow); for a procedure that a node of the pipeline makes no contract is accepted"

/-- 意味: 処理 `statement` の `n` 個の引数のうち、変数だけが書かれていて、どの契約も新しい値を与えないもの。`all` があれば（`INTO`）、結果の行き先は引数ではないので、無い。 -/
def keptVariables (served : List Served) (statement : String) (n : Nat) (variable? : Nat → Option String) (all : Option (List String)) : List String :=
  if all.isSome then [] else
    ((List.range n).filter fun i => !(served.any fun s => s.effect.statement == statement && s.effect.gives == .result i)).filterMap variable?

/-- **Processing that Flowtract does not know**: refused, or replaced by what the contracts of the project say of it.

意味: 本体の分からない処理 `what`（契約での名前は `statement`）の代わりの文。`args` は、引数の式。`variable?` は、`i` 番目の結果が入る変数。
`all` は、結果の入る変数の全部が分かっているとき、その並び（`INTO`）。効果を宣言した契約が無ければ断る。 -/
def effectPieces (served : List Served) (st : Cutting) (what statement : String) (args : List String) (variable? : Nat → Option String)
    (all : Option (List String)) (start : Nat) : V (Piece × List Piece × Cutting) :=
  match served.filter (·.effect.statement == statement) with
  | [] =>
    refuse (.value "script" "effects of outside processing" (if what.toList.isPrefixOf statement.toList then statement else what ++ " " ++ statement)
      effectsRule)
  | m :: ms => do
    let mine := m :: ms
    let base := "flowtract_arg_" ++ toString start ++ "_"
    let h ← holders st.hides base 0 st.known args
    let names := (List.range args.length).map fun i => base ++ toString i
    let hides := st.known.map (·.1) ++ st.hides
    let results ← mapV (fun (x : Nat × Served) => match variable? x.1 with
        | some v => .ok (v, x.2)
        | none => refuse (.value "script" what ("a result at place " ++ toString x.1) "the place of a variable, counted from 0"))
      (mine.filterMap fun s => match s.effect.gives with | .result i => some (i, s) | _ => none)
    let _ ← mapV (fun r => st.target what r.1) results
    distinctTargets what (results.map (·.1))
    if (all.getD []).any fun v => !(results.map fun r => variableKey r.1).contains (variableKey v) then
      refuse (.value "script" what "a variable of INTO without a contract" "a contract for the result at the place of each variable")
    let sets ← mapV (fun r => (r.2.call what names).map fun q => (⟨.set r.1, "SELECT (SELECT * FROM " ++ q ++ ")", hides⟩ : Piece)) results
    let tables := mine.filterMap fun s => s.effect.gives.table?.map (·, s)
    let quiet ← mapV (fun s => (s.call what names).map fun q => (⟨.statement false, "ASSERT EXISTS (SELECT * FROM " ++ q ++ ") IS NOT NULL", hides⟩ : Piece))
      (mine.filter (·.effect.gives == .nothing))
    let writes ← writtenPieces what ("flowtract_into_" ++ toString start ++ "_") names hides [] tables
    .ok (idle, h.1 ++ quiet ++ sets ++ [⟨.noted (effectNote statement (namedWrites false tables) (namedWrites true tables) (results.map fun r => r.1 ++ " (" ++ r.2.fn ++ ")") (keptVariables served statement args.length variable? all)) [] [statement] (tables.map (·.1)), "SELECT 1", []⟩] ++ (writes.1 ++ writes.2),
      { st.forget (results.map (·.1)) with known := h.2 })

/-! ### CALL of a procedure of the script -/

/-- 意味: 引数の式が、変数の名前だけから成るなら、その名前。 -/
def variableOf (e : String) : Option String :=
  match Lex.solid (Lex.lex e.toList) with
  | [t] => (Dynamic.variable? t)
  | _ => none

/-- 意味: 深さ `d` の呼び出しで、同じ名前の `i` 番目の変数の、呼び出し側の値を取っておく変数の名前。 -/
def keptName (d i : Nat) : String := "flowtract_arg_kept_" ++ toString d ++ "_" ++ toString i

/-- 意味: 深さ `d` の呼び出しで、呼び出し側の変数と同じ名前の、`i` 番目（後ろから数える）の引数に入れる値を、先に計算しておく変数の名前。 -/
def givenName (d i : Nat) : String := "flowtract_arg_given_" ++ toString d ++ "_" ++ toString i

/-- 意味: 深さ `d` の呼び出しで、呼び出し側の変数と同じ名前の引数の結果を、呼び出し側に渡すまで入れておく変数の名前。 -/
def resultName (d i : Nat) : String := "flowtract_arg_result_" ++ toString d ++ "_" ++ toString i

/-- 意味: 呼び出し側の変数 `known` のうち、手続きの引数か、本体が宣言する変数と、同じ名前のもの。 -/
def ProcCall.kept (c : ProcCall) (known : Declared) : List String :=
  (known.map (·.1)).eraseDups.filter (c.names.map variableKey).contains

/-- 意味: 手続きの引数を、変数として宣言する文。`known` は、それまでに宣言されている変数。`kept` にある名前の引数の値は、呼び出し側の変数がまだ要るので、変数 `givenName d` に入れる。前の引数は、後の引数の式からは見えない。IN と INOUT には引数の値、OUT には NULL を入れる。値は、SET と同じ暗黙の変換だけで、書かれた型にする。 -/
def paramPieces (sql : String) (kept : List String) (d : Nat) (hides : List String) : Declared → List (ProcParam × String) → V (List Piece × Declared)
  | known, [] => .ok ([], known)
  | known, (p, e) :: rest => do
    let key := variableKey p.name
    if (known.lookup key).isSome then
      refuse (.value "script" "CALL" ("a procedure whose parameter " ++ p.name ++ " has the name of an earlier parameter") "another name")
    let t ← declaredType "CREATE PROCEDURE" sql p.type
    let value := if p.mode = .out then "CAST(NULL AS " ++ t ++ ")" else valueText (some t) e ++ measuredText e
    let again := kept.contains key
    let r ← paramPieces sql kept d (if again then hides else key :: hides) ((key, some t) :: known) rest
    .ok (⟨.declare [if again then givenName d rest.length else p.name] true, "SELECT " ++ value, hides⟩ :: r.1, r.2)

/-- 意味: `paramPieces` が変数 `givenName d` に入れた値を、引数に入れる文。 -/
def renewedPieces (kept : List String) (d : Nat) (hides : List String) : List (ProcParam × String) → List Piece
  | [] => []
  | (p, _) :: rest =>
    (if kept.contains (variableKey p.name) then [⟨.declare [p.name] true, "SELECT " ++ givenName d rest.length ++ " AS v", hides⟩] else []) ++ renewedPieces kept d hides rest

/-- 意味: 変数 `kept` の値を、`keptName d` の変数に取っておく文。いつも行う。 -/
def keepPieces (d : Nat) (hides kept : List String) : V (List Piece) :=
  mapV (fun (x : String × Nat) => (quotedName x.1).map fun q => ⟨.declare [keptName d x.2] true, "SELECT " ++ q, hides.filter (· != x.1)⟩) kept.zipIdx

/-- The column gets a name of its own: a column with a name of Flowtract's is refused (`hidesFlag`).

意味: 変数 `kept` を、取っておいた値で宣言し直す文。いつも行う。 -/
def restorePieces (d : Nat) (hides kept : List String) : List Piece :=
  kept.zipIdx.map fun x => ⟨.declare [x.1] true, "SELECT " ++ keptName d x.2 ++ " AS v", hides⟩

/-- 意味: 手続きの引数と、その式の文字列。 -/
def ProcCall.pairs (c : ProcCall) (sql : String) : V (List (ProcParam × String)) :=
  mapV (fun (x : ProcParam × (Nat × Nat)) => (spanText sql x.2).map (x.1, ·)) (c.params.zip c.args)

/-- 意味: OUT と INOUT の引数と、値を受け取る変数。 -/
def outsOf (ps : List (ProcParam × String)) : V (List (ProcParam × String)) :=
  mapV (fun (x : ProcParam × String) => match variableOf x.2 with
    | some v => .ok (x.1, v)
    | none => refuse (.value "script" "CALL" ("the argument for " ++ x.1.name) "a variable, because the parameter is OUT or INOUT")) (ps.filter (·.1.mode != .given))

/-- Refused for now. The documentation does not say whether a variable keeps a NULL array or holds an empty one, so both are permitted, for the written script (`Reference.Stored`) and for what is read (`Rests`). At the end of a CALL
the array is copied from one variable to another, and no theorem says yet that what is read for it permits what the written CALL does.

意味: OUT と INOUT の引数の型が、配列でないこと。配列なら断る。 -/
def scalarOut (sql : String) (p : ProcParam) : V Unit := do
  let t ← spanText sql p.type
  if ((Lex.solid (Lex.lex t.toList)).head?.map (·.upper)) == some "ARRAY" then
    refuse (.value "script" "CALL" ("the parameter " ++ p.name ++ ", which is OUT or INOUT and an array; Flowtract has no proof yet for an array that a procedure hands back")
      "a parameter that is no array for each value, or a temporary table that the procedure fills")
  else .ok ()

theorem mapV_from {α β : Type} {f : α → V β} : ∀ {l : List α} {m : List β}, mapV f l = .ok m → ∀ b ∈ m, ∃ a ∈ l, f a = .ok b
  | [], _, h, _, hb => by cases h; cases hb
  | x :: xs, m, h, b, hb => by
    obtain ⟨p, h1, rfl⟩ := map_ok.1 h
    obtain ⟨h2, h3⟩ := both_ok.1 h1
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨x, by simp, h2⟩
    · obtain ⟨a, ha, h4⟩ := mapV_from h3 b hb
      exact ⟨a, by simp [ha], h4⟩

theorem paramPieces_others {sql : String} {kept : List String} {d : Nat} {n : String} : ∀ {ps : List (ProcParam × String)} {hides : List String}
    {known : Declared} {r : List Piece × Declared}, paramPieces sql kept d hides known ps = .ok r → (∀ p ∈ ps, n ≠ variableKey p.1.name) → r.2.lookup n = known.lookup n
  | [], _, _, _, h, _ => by cases h; rfl
  | (p, e) :: ps, hides, known, r, h, hn => by
    unfold paramPieces at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨t, -, h⟩ := bind_ok.1 h
      obtain ⟨r', h2, h⟩ := bind_ok.1 h
      cases h
      rw [paramPieces_others h2 fun q hq => hn q (List.mem_cons_of_mem _ hq), List.lookup_cons, beq_eq_false_iff_ne.2 (hn (p, e) (List.mem_cons_self ..))]

/-- **The names of the body.** A parameter, or a variable of the body, can have the name of a variable of the caller, which the CALL leaves as it is. The text of the body is not
changed: the analyzer decides what a name means, a column before a variable. The value of the caller's variable is kept under a name of Flowtract's own instead, the variable is
declared anew for the body, and `backPieces` declares it with the kept value. The values of all arguments are computed before that.

A variable of the caller whose name the body declares later counts as ended until then: a CALL that the body makes before that declaration must not see it either.

意味: 手続きの呼び出しの始まり。引数を宣言し、呼び出し側の変数を見えなくする。同じ名前の変数の値は、その前に取っておき、本体が宣言するまでは、終わった変数として扱う。 -/
def callPieces (sql : String) (st : Cutting) (c : ProcCall) : V (Piece × List Piece × Cutting) := do
  let ps ← c.pairs sql
  let outs ← outsOf ps
  let _ ← mapV (fun o => scalarOut sql o.1 >>= fun _ => st.target "CALL" o.2) outs
  distinctTargets "CALL" (outs.map (·.2))
  let kept := c.kept st.known
  let d := st.frames.length
  let r ← paramPieces sql kept d st.hides (st.known.without kept) ps
  let saves ← keepPieces d st.hides kept
  let texts := ps.filterMap fun x => if x.1.mode = .out then none else (guessText st.texts x.2).map (variableKey x.1.name, ·)
  .ok (idle, r.1 ++ saves ++ renewedPieces kept d st.hides ps, (⟨r.2, texts, (st.known, st.texts, kept) :: st.frames, false, kept ++ st.ended, st.gates⟩ : Cutting).typed r.2)

/-- 題名: 手続きの呼び出しの始まりを書き直した後の文には、呼び出しの前に宣言されていた変数は、Flowtract が作ったものを除き、どれも見えない

引数と同じ名前の変数については述べない。その名前では、引数が見える。

変数:
* `sql` — スクリプト
* `st` — 呼び出しの前に覚えていること
* `c` — 手続きの呼び出し
* `r` — 書き直した文と、その後に覚えていること
* `n` — 変数の名前 -/
theorem call_hides {sql : String} {st : Cutting} {c : ProcCall} {r : Piece × List Piece × Cutting} (h : callPieces sql st c = .ok r) :
    ∀ n ∈ st.known.map (·.1), n ∉ c.params.map (variableKey ·.name) → Dynamic.isOwn n = false → n ∈ r.2.2.hides := by
  unfold callPieces at h
  obtain ⟨ps, h0, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨q, h1, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  cases h
  intro n hn hp ho
  refine List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_filter.2 ⟨hn, ?_⟩), by simp [ho]⟩
  by_cases hk : n ∈ c.kept st.known
  · have e : (q.2 : Declared).lookup n = none := by
      rw [paramPieces_others h1 fun p hq => ?_]
      · exact Declared.lookup_without hk
      · obtain ⟨x, hx, e⟩ := mapV_from h0 p hq
        obtain ⟨_, _, rfl⟩ := map_ok.1 e
        exact fun e => hp (List.mem_map.2 ⟨x.1, (List.of_mem_zip hx).1, e.symm⟩)
    show (!((c.kept st.known).contains n && ((q.2 : Declared).lookup n).isSome)) = true
    simp [e]
  · show (!((c.kept st.known).contains n && ((q.2 : Declared).lookup n).isSome)) = true
    simp [hk]

/-- 意味: 呼び出しの前に `known` が宣言されていた手続きの中の変数で、呼び出しとともに終わるもの。引数と、本体が宣言した変数である。 -/
def Cutting.bodyOnly (st : Cutting) (known : Declared) : List String := (st.known.map (·.1)).filter fun n => (known.lookup n).isNone

/-- 意味: 手続きの呼び出しの終わり。取っておいた値の変数を元に戻し、OUT と INOUT の引数の値を、呼び出し側の変数に入れ、手続きの変数を終わらせる。 -/
def backPieces (sql : String) (st : Cutting) (c : ProcCall) : V (Piece × List Piece × Cutting) :=
  match st.frames with
  | [] => refuse (.inconsistent "script" "the end of a CALL without its start")
  | (known, texts, kept) :: frames => do
    let outs ← outsOf (← c.pairs sql)
    let ended := st.ended.filter (!(kept.map variableKey).contains ·)
    let before : Cutting := ⟨known.without ended, texts, frames, false, ended, st.gates⟩
    let results ← mapV (fun (o : (ProcParam × String) × Nat) => (quotedName (variableKey o.1.1.name)).map fun q =>
      (⟨.declare [resultName frames.length o.2] true, "SELECT " ++ q, st.hides⟩ : Piece)) (outs.zipIdx.filter fun o => kept.contains (variableKey o.1.1.name))
    let sets ← mapV (fun (o : (ProcParam × String) × Nat) => do
      let value ← (if kept.contains (variableKey o.1.1.name) then .ok (resultName frames.length o.2) else quotedName (variableKey o.1.1.name) : V String)
      .ok (⟨.set o.1.2, "SELECT " ++ value ++ " AS v", before.hides⟩ : Piece)) outs.zipIdx
    .ok (idle, results ++ restorePieces frames.length st.hides kept ++ sets, { before.forget (outs.map (·.2)) with ended := st.bodyOnly known ++ ended })

/-- **What the caller had comes back.**

題名: 手続きの引数か本体の変数と同じ名前の変数の値は、呼び出しの始まりに別の変数に取っておき、終わりに、その値で宣言し直す

取っておく変数の名前は Flowtract が作るもので、スクリプトには書けない（`ownNames`）。同じ深さの呼び出しは重ならず、深さの違う呼び出しは別の名前を使う（`keptName`）。

変数:
* `sql` — スクリプト
* `st` — 呼び出しの前に覚えていること
* `st'` — 呼び出しの終わりの前に覚えていること
* `c` — 手続きの呼び出し
* `r` — 始まりを書き直した文と、その後に覚えていること
* `r'` — 終わりを書き直した文と、その後に覚えていること
* `n` — 変数の名前
* `i` — その番号
* `q` — 引用した名前 -/
theorem call_restores {sql : String} {st st' : Cutting} {c : ProcCall} {r r' : Piece × List Piece × Cutting}
    (h : callPieces sql st c = .ok r) (h' : backPieces sql st' c = .ok r') (hf : st'.frames = r.2.2.frames) {n : String} (hn : n ∈ st.known.map (·.1))
    (hc : n ∈ c.names.map variableKey) :
    ∃ i q, quotedName n = .ok q ∧ (∃ p ∈ r.2.1, p.kind = .declare [keptName st.frames.length i] true ∧ p.sql = "SELECT " ++ q) ∧
      ∃ p ∈ r'.2.1, p.kind = .declare [n] true ∧ p.sql = "SELECT " ++ keptName st.frames.length i ++ " AS v" := by
  have hk : n ∈ c.kept st.known := List.mem_filter.2 ⟨List.mem_eraseDups.2 hn, List.contains_iff_mem.2 hc⟩
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hk
  have hz : (n, i) ∈ (c.kept st.known).zipIdx := List.mem_zipIdx_iff_getElem?.2 (by simp [← e, hi])
  unfold callPieces at h
  obtain ⟨ps, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨saves, h1, h⟩ := bind_ok.1 h
  cases h
  obtain ⟨p, hp, e⟩ := mapV_to h1 _ hz
  obtain ⟨q, hq, rfl⟩ := map_ok.1 e
  refine ⟨i, q, hq, ⟨_, List.mem_append_left _ (List.mem_append_right _ hp), rfl, rfl⟩, ?_⟩
  unfold backPieces at h'
  rw [hf] at h'
  obtain ⟨_, _, h'⟩ := bind_ok.1 h'
  obtain ⟨_, _, h'⟩ := bind_ok.1 h'
  obtain ⟨_, _, h'⟩ := bind_ok.1 h'
  obtain ⟨_, _, h'⟩ := bind_ok.1 h'
  cases h'
  exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hz, rfl⟩)), rfl, rfl⟩

/-- 意味: 手続き `c` の終わりに、呼び出し側の変数に入る値の推測。`texts` は、本体の終わりでの推測。 -/
def ProcCall.gives (sql : String) (texts : Dynamic.Texts) (c : ProcCall) : List (String × String) :=
  (c.params.zip c.args).filterMap fun x =>
    if x.1.mode = .given then none
    else ((textAt sql x.2).bind variableOf).bind fun v => (texts.lookup (variableKey x.1.name)).map (v, ·)

/-! ### All of them -/

/-- 意味: 手続きを作る文について、外で確かめること。 -/
def procedureNote (name : String) : String :=
  "The script creates or replaces the procedure " ++ name ++ ", which stays after the run. The calls in this script were read with the body written here; a body that no call runs was not read, and BigQuery refuses to create a procedure with a mistake in its body. Confirm outside that no other processing changes the procedure during the run."

/-- 意味: `SET` が値を入れる変数。 -/
def Shape.sets : Shape → List String
  | .set n _ => [n]
  | .fields ns _ => ns
  | _ => []

/-- 意味: 書かれたままの文 `whole` が、関数を作る文であること。 -/
def Shape.makesFunction : Shape → (whole : String) → Bool
  | .routine _, _ => true
  | .statement true, t => Dynamic.makesRoutine (Lex.solid (Lex.lex t.toList))
  | _, _ => false

/-- 意味: 切り出すもの 1 つから作る文。最初の文と、残りの文と、その後に覚えておくこと。`whole` は、書かれたままの文。 -/
def Cut.pieces (served : List Served) (sql whole : String) (st : Cutting) (c : Cut) : V (Piece × List Piece × Cutting) :=
  c.allowed >>= fun _ =>
    match c.duty with
    | .plain (.execute x) => do
      let e ← spanText sql x.text
      match guessText st.texts e with
      | some t =>
        if (zoneText? t).isSome && (c.away || !st.frames.isEmpty) then
          refuse (.value "script" "SET" "@@time_zone in a procedure" "SET @@time_zone in the script itself; the documents do not say which time zone holds after the CALL")
        else do
          let y ← textPieces sql st c.gate x e t
          -- a time zone has no condition
          if c.gate.isSome && y.2.1.any (·.kind.setsZone) then
            refuse (.value "script" "IF or CASE" "SET @@time_zone in EXECUTE IMMEDIATE that is run on some paths only" "one SET @@time_zone outside the branches, to the name of a time zone written as a constant, or the time zone written in each function that needs it, as in DATE(ts, zone)")
          .ok (y.1, y.2.1, y.2.2.note c.gate (x.gives sql st t))
      | none => do
        if c.gate.isSome || !(served.any (·.effect.statement == whole)) && st.unknown e != "" then
          refuse (if c.gate.isSome then
              .value "script" "IF or CASE" ("EXECUTE IMMEDIATE that is run on some paths only, with a text whose value Flowtract cannot compute" ++ st.unknown e) statementsBehind
            else .value "script" "effects of outside processing" (whole ++ st.unknown e) effectsRule)
        let es ← mapV (fun u => spanText sql u.1) x.values
        -- the text is handed over like the arguments of a CALL, so that `same` speaks of equal texts
        let y ← effectPieces served st "EXECUTE IMMEDIATE" whole (e :: es) (x.into[·]?) (some x.into) x.start
        -- the text itself is computed in every run: this can fail, and a NULL is no statement
        .ok (⟨.statement false, "ASSERT (" ++ e ++ ") IS NOT NULL", st.hides⟩, y.2)
    | .plain (.outside name args start) => do
      let es ← mapV (spanText sql) args
      effectPieces served st "CALL" name es (fun i => (es[i]?).bind variableOf) none start
    | .plain (.call p) =>
      if st.zoned then refuse (.value "script" "CALL" (p.name ++ ", behind SET @@time_zone") "the CALL before the SET; the documents do not say which time zone holds in the procedure")
      else callPieces sql st p
    | .plain (.back p) => do
      let y ← backPieces sql st p
      -- a CALL that is not run leaves the variables of the caller as they were
      let after := if st.runs c.gate = some false then { y.2.2 with texts := (st.frames.head?.map (·.2.1)).getD [] } else y.2.2
      .ok (y.1, y.2.1, after.note c.gate (p.gives sql st.texts))
    | .plain (.defined name) => .ok (⟨.noted (procedureNote name) [name] [] [], "SELECT 1", []⟩, [], st)
    | .plain (.tableFunction name _) => .ok (⟨.tableFunction name, "SELECT 1", []⟩, [], st)
    | .plain (.transaction begins undone) => .ok (⟨.transaction begins undone, "SELECT 1", []⟩, [], st)
    | .plain (.zone _) => do
      if c.away || !st.frames.isEmpty then
        refuse (.value "script" "SET" "@@time_zone in a procedure" "SET @@time_zone in the script itself; the documents do not say which time zone holds after the CALL")
      let y ← c.item sql whole st.known
      .ok (⟨y.1, y.2.1, st.hides⟩, [], { st with zoned := true })
    | .plain (.row name fields q k n) => do
      let y ← c.item sql whole st.known
      .ok (⟨.listed k n, ← spanText sql q, st.hides⟩, [⟨y.1, y.2.1, st.hides⟩], (st.after sql c.gate (.row name fields q k n)).typed y.2.2)
    | .plain (.unturned name q) => do
      -- the variable has to be a new one, as for a FOR that turns
      let _ ← st.known.withOwn name none
      .ok (⟨.listed 0 0, ← spanText sql q, st.hides⟩, [], st)
    | .plain s => do
      if s.sets.any fun n => st.hides.contains (variableKey n) then
        refuse (.value "script" "SET" "a variable that is not visible here: its block or procedure has ended, or it belongs to the script and this is a procedure" "a variable that is declared for this place")
      if c.away && s.makesFunction whole then
        refuse (.value "script" "CREATE FUNCTION" "in a procedure" "a function made by the script itself; a temporary function made in a procedure ends with the procedure")
      let y ← c.item sql whole st.known
      .ok (⟨y.1, y.2.1, st.hides⟩, [], (st.after sql c.gate s).typed y.2.2)
    | _ => do
      let y ← c.item sql whole st.known
      .ok (⟨y.1, y.2.1, st.hides⟩, [], { st with known := y.2.2, gates := st.decided sql c.gate c.duty })

/-- 意味: 切り出すもの 1 つから作る文が、条件か RAISE のためのものなら、その役目。 -/
def Cut.aim? (c : Cut) : Option Aim :=
  match c.duty with
  | .ask _ _ want _ => some (.ask want)
  | .raise => some .raise
  | .flag .. => some .flag
  | .otherwise k => some (.otherwise (openName k))
  | .skip | .plain _ => none

/-- 意味: 切り出すもの `c` から作った、種類 `k` の文を、条件によらず行うこと。CALL の終わりの宣言と、CALL の始まりの、値を取っておく宣言である。 -/
def Cut.always (c : Cut) (k : ItemKind) : Bool :=
  match c.duty, k with
  | .plain (.back _), .declare .. => true
  | .plain (.call _), .declare [n] _ => "flowtract_arg_kept_".toList.isPrefixOf n.toList
  | _, _ => false

/-- The texts one job was joined from. What stands between the texts before and those after is written by Flowtract, and its length is not known here.

意味: 1 つのジョブの文字列をつないだもとの文字列。`before` は、ジョブの始めから順に並ぶもの、`after` は、ジョブの終わりまで順に並ぶもので、どちらも、つないだ後のバイト数と呼び名の組。
`between` は、その間にあるものの呼び名。その文字列は、成果物に無い。 -/
structure JobTexts where
  before : List (Nat × String) := []
  between : Option String := none
  after : List (Nat × String) := []
  deriving DecidableEq, Repr

/-- 意味: バイト `start` から並ぶ文字列 `ts` のうち、バイト `p` を含むものの、始まりと呼び名。 -/
def joinedAt : List (Nat × String) → Nat → Nat → Option (Nat × String)
  | [], _, _ => none
  | t :: ts, start, p => if p < start + t.1 then some (start, t.2) else joinedAt ts (start + t.1) p

/-- 意味: 文字の並びの、始めから `p` 文字目の、行と、行の中の文字の位置。どちらも 1 から数える。行は、解析器と同じに、LF、CR、CR と LF の組で終わる。`l` と `c` は、並びの始まりの行と位置。 -/
def lineColumn (cs : List Char) (p : Nat) (l c : Nat := 1) : Nat × Nat :=
  match cs, p with
  | x :: cs, p + 1 => if x == '\n' || x == '\r' && cs.head? != some '\n' then lineColumn cs p (l + 1) 1 else lineColumn cs p l (c + 1)
  | _, _ => (l, c)

#guard [1, 2, 3, 5].map (lineColumn "\ra\r\nb".toList) == [(2, 1), (2, 2), (2, 3), (3, 2)]

/-- Between the texts of the artifact there is no line to count: a reader does not see that text.

意味: ジョブの文字列 `sql` の、バイト `p` の場所。それを含むもとの文字列の中で数える。
Flowtract が書いた文の中なら、そのジョブの呼び名だけ。分からなければ「なし」。 -/
def lineSpot (w : JobTexts) (sql : String) (p : Nat) : Option Spot :=
  let last := sql.utf8ByteSize - (w.after.map (·.1)).sum
  match (joinedAt w.before 0 p).orElse fun _ => if p < last then none else joinedAt w.after last p with
  | none => w.between.map (⟨·, none⟩)
  | some t => (String.fromUTF8? (sql.toUTF8.extract t.1 p)).map fun s =>
    ⟨t.2, some (lineColumn (s.toList ++ if sql.toUTF8[p]? == some 10 then ['\n'] else []) s.length)⟩

/-- The texts of the author that these statements hold are a condition, an expression, and the text of an EXECUTE IMMEDIATE, which has another kind.

意味: 切り出すもの `c` から作った、種類 `k` の文が、Flowtract が計算したことを確かめる ASSERT を書く所のものであること。作者の書いた ASSERT は、`EXECUTE IMMEDIATE` の文字列の中のものも、当たらない。 -/
def Cut.guesses (c : Cut) (k : ItemKind) : Bool :=
  match c.duty, k with
  | .ask _ _ _ counted, _ => counted
  | .plain (.execute _), .statement false => true
  | _, _ => false

/-- 意味: 切り出すもの `c` が関数か表関数を作る文なら、その本体に書かれた名前。 -/
def Cut.body? (c : Cut) : Option BodyNames :=
  match c.duty with
  | .plain (.routine b) | .plain (.tableFunction _ b) => some b
  | _ => none

/-- 意味: 書いた文 `p` 1 つを、スクリプトの文にしたもの。もとの文が条件の下にあれば、同じ条件が付く。
呼び出し側の変数の値を取っておく文と、戻す文には付かない（`Cut.always`）。その値は、呼び出しが行われない経路でも要る。 -/
def Cut.itemFor (c : Cut) (whole : String) (place : Option Spot) (p : Piece) : Script.Item :=
  ⟨p.kind, whole, p.sql, p.hides, if c.always p.kind then none else c.gate.map openName, c.aim?, place, c.guesses p.kind, c.body?⟩

/-- 意味: 作った文を、スクリプトの文にしたもの。書かれたままの文 `whole` は、最初の文が持つ。どの文の場所も、書かれた文の場所 `place`。 -/
def Cut.items (c : Cut) (whole : String) (place : Option Spot) (p : Piece) (ps : List Piece) : List Script.Item :=
  c.itemFor whole place p :: ps.map (c.itemFor "" place)

/-- 意味: トランザクションの始まり（真）か終わり（偽）なら、そのどちらか。 -/
def Cut.begins? (c : Cut) : Option Bool :=
  match c.duty with
  | .plain (.transaction b _) => some b
  | _ => none

/-- 意味: トランザクションの中で実行できない文なら、その種類。テーブルを作る文と消す文では、一時テーブルだけを受け入れる。 -/
def Cut.outsideOnly? (sql : String) (c : Cut) : Option String :=
  match c.duty with
  | .plain (.statement ddl) =>
    let ts := ((c.span.bind (textAt sql)).map fun t => Lex.solid (Lex.lex t.toList)).getD []
    if ddl then (if Dynamic.makesTemporary ts || Dynamic.dropsTemporary ts then none else some "CREATE, DROP or ALTER of a table that stays")
    else match ts.head? with
      | none => some "a statement whose text cannot be read"
      | some t => if ["GRANT", "REVOKE"].contains t.upper then some "GRANT or REVOKE" else none
  | .plain (.execute _) => some "EXECUTE IMMEDIATE"
  | .plain (.outside ..) => some "CALL of a procedure that the script does not make"
  | .plain (.defined _) => some "CREATE PROCEDURE"
  | .plain (.tableFunction ..) => some "CREATE TABLE FUNCTION"
  | .plain (.routine _) =>
    let ts := ((c.span.bind (textAt sql)).map fun t => Lex.solid (Lex.lex t.toList)).getD []
    if Dynamic.makesTemporary ts then none else some "CREATE, DROP or ALTER of a table that stays"
  | _ => none

/-- 意味: トランザクションの中で実行できる文だけがあり、どのトランザクションも閉じていることを確かめる。`inside` は、始まっていること。 -/
def transactions (sql : String) : (inside : Bool) → List Cut → V Unit
  | inside, [] =>
    if inside then refuse (.value "script" "BEGIN TRANSACTION" "no COMMIT behind it" "COMMIT TRANSACTION or ROLLBACK TRANSACTION; what is not committed is rolled back") else .ok ()
  | inside, c :: cs =>
    match c.begins? with
    | some b =>
      if c.away then refuse (.value "script" "BEGIN TRANSACTION" "in a procedure" "a transaction in the script itself")
      else if b = inside then refuse (.value "script" "BEGIN TRANSACTION" "a transaction in another one, or COMMIT without one" "BEGIN TRANSACTION and COMMIT TRANSACTION in turn")
      else transactions sql b cs
    | none =>
      if inside && (c.outsideOnly? sql).isSome then
        refuse (.value "script" "BEGIN TRANSACTION" ((c.outsideOnly? sql).getD "" ++ " between it and COMMIT") "queries, statements that change rows, variables, and CREATE and DROP of temporary tables")
      else transactions sql inside cs

/-- 意味: 語の並びが `@@row_count` を読むこと。大文字と小文字は区別しない。 -/
def readsRowCount : List String → Bool
  | "@" :: "@" :: w :: ws => w.map Char.toLower = "row_count" || readsRowCount ws
  | _ :: ws => readsRowCount ws
  | [] => false

/-- The analyzer does not know the name and calls the statement invalid. It is valid; what is missing is its meaning here (docs/row-count-design.md).

意味: スクリプトが `@@row_count` を読まないことを確かめる。 -/
def noRowCount (sql : String) : V Unit :=
  if readsRowCount (wordsIn sql.toList) then
    refuse (.value "script" "a system variable" "@@row_count, the number of rows the statement before it changed"
      "a variable that is set before that statement, for example SET n = (SELECT COUNT(*) FROM t WHERE c) before DELETE FROM t WHERE c")
  else .ok ()

/-- 意味: スクリプトのどこにも、Flowtract が作る名前（`Dynamic.maybeOwn`）と `@@row_count` が書かれていないことを確かめる。テーブルの名前では、その名前の一時テーブルと取り違えないためのもの。 -/
def ownNames (sql : String) : V Unit :=
  if (Lex.lex sql.toList).any Dynamic.maybeOwn then
    refuse (.value "script" "a name" "a name in backquotes with an escape, or a name that contains flowtract_if_, flowtract_case_, flowtract_using_, flowtract_arg_, flowtract_into_ or flowtract_saved_"
      "a name without an escape, and another name; Flowtract uses these names for conditions and for values it hands on")
  else noRowCount sql

/-! ## How many rounds a loop takes

A guess, made from the text. If it is wrong, the script that is written with it fails (`Control.unroll_ok`), and normal execution cannot be proved. Nothing is proved about the
guess itself: a counterexample, and a postcondition that is proved while normal execution is not, rest on it. -/

/-- 意味: 値の分かっている変数。 -/
abbrev Numbers := List (String × Int)

/-- 意味: 変数 `ns` の値を、分からないものにする。 -/
def Numbers.forget (e : Numbers) (ns : List String) : Numbers := e.filter fun x => !ns.any fun n => variableKey n == x.1

def Numbers.word (e : Numbers) (w : String) : Option Int :=
  match w.toNat? with
  | some n => some n
  | none => e.lookup (variableKey w)

/-- 意味: 語の並びの表す整数。1 つの数か変数、その符号を変えたもの、2 つの和か差だけを読む。 -/
def Numbers.amount (e : Numbers) : List String → Option Int
  | [a] => e.word a
  | ["-", a] => (e.word a).map fun x => -x
  | [a, "+", b] => (e.word a).bind fun x => (e.word b).map fun y => x + y
  | [a, "-", b] => (e.word a).bind fun x => (e.word b).map fun y => x - y
  | _ => none

/-- 意味: 語の並びの表す比較の結果。2 つの整数の比較だけを読む。 -/
def Numbers.truth (e : Numbers) (ws : List String) : Option Bool :=
  let plain (w : String) : Bool := !(["<", ">", "=", "!"].contains w)
  let compare (f : Int → Int → Bool) (b : List String) : Option Bool := (e.amount (ws.takeWhile plain)).bind fun x => (e.amount b).map fun y => f x y
  match ws.dropWhile plain with
  | "<" :: "=" :: b => compare (fun x y => decide (x ≤ y)) b
  | ">" :: "=" :: b => compare (fun x y => decide (y ≤ x)) b
  | "<" :: ">" :: b => compare (fun x y => x != y) b
  | "!" :: "=" :: b => compare (fun x y => x != y) b
  | "<" :: b => compare (fun x y => decide (x < y)) b
  | ">" :: b => compare (fun x y => decide (y < x)) b
  | "=" :: b => compare (fun x y => x == y) b
  | _ => none

/-- 意味: スクリプト `sql` の場所 `p` にある語の並び。 -/
def wordsAt (sql : String) (p : Nat × Nat) : List String := ((textAt sql p).map fun t => wordsIn t.toList).getD []

/-- 意味: 引数に書かれた変数の名前。`args` は、引数の式の場所。 -/
def argumentVariables (sql : String) (args : List (Nat × Nat)) : List String := args.filterMap fun a => (textAt sql a).bind variableOf

/-- 意味: 文が値を変えうる変数。スクリプトの作っていない手続きの引数の変数は、すべて数える。 -/
def Shape.assigns (sql : String) : Shape → List String
  | .declare names .. => names
  | .set name _ => [name]
  | .fields names _ => names
  | .row name .. => [name]
  | .close names => names
  | .execute x => x.into
  | .call c => c.params.map (·.name)
  | .back c => argumentVariables sql (((c.params.zip c.args).filter (·.1.mode != .given)).map (·.2))
  | .outside _ args _ => argumentVariables sql args
  | _ => []

/-- 意味: 文の並びが値を変えうる変数。 -/
def assignedBy (sql : String) : Control.Prog Part → List String
  | .done => []
  | .stmt p r => p.shape.assigns sql ++ assignedBy sql r
  | .raise _ r => assignedBy sql r
  | .ifs _ _ _ y n r => assignedBy sql y ++ (assignedBy sql n ++ assignedBy sql r)
  | .guarded b _ h r => assignedBy sql b ++ (assignedBy sql h ++ assignedBy sql r)
  | .each _ b r => assignedBy sql b ++ assignedBy sql r
  | .loop _ _ a b r => assignedBy sql a ++ (assignedBy sql b ++ assignedBy sql r)

/-- 意味: 手続きの呼び出しの始まりで、本体の変数 `ns` と同じ名前の変数の値を、別の名前（前に `@` を加えたもの）で覚えておくこと。 -/
def Numbers.enter (e : Numbers) (ns : List String) : Numbers :=
  e.map fun x => if (ns.map variableKey).contains (String.ofList (x.1.toList.dropWhile (· == '@'))) then ("@" ++ x.1, x.2) else x

/-- 意味: 手続きの呼び出しの終わりで、`Numbers.enter` の逆を行うこと。本体の変数の値は、忘れる。 -/
def Numbers.leave (e : Numbers) (ns : List String) : Numbers :=
  (e.forget ns).map fun x => if (ns.map variableKey).contains (String.ofList (x.1.toList.dropWhile (· == '@'))) then (String.ofList (x.1.toList.drop 1), x.2) else x

/-- 意味: `SET (n, …) = v` の後に、値の分かる変数。どの式も、代入の前の値 `e` で計算する。式の数が変数の数と違えば、どれも分からない。 -/
def Numbers.fields (e : Numbers) (names ws : List String) : Numbers :=
  match rowParts ws with
  | some ps => if ps.length = names.length then (names.zip ps).filterMap fun x => (e.amount x.2).map fun v => (variableKey x.1, v) else []
  | none => []

/-- 意味: 文 1 つの後の、変数の値。 -/
def Numbers.after (sql : String) (e : Numbers) (s : Shape) : Numbers :=
  let e := match s with
    | .call c => e.enter c.names
    | .back c => e.leave c.names
    | _ => e
  let rest := e.forget (s.assigns sql)
  match s with
  | .declare names _ (some v) => ((e.amount (wordsAt sql v)).map fun x => (names.map fun n => (variableKey n, x)) ++ rest).getD rest
  | .set name v => ((e.amount (wordsAt sql v)).map fun x => (variableKey name, x) :: rest).getD rest
  | .fields names v => e.fields names (wordsAt sql v) ++ rest
  | _ => rest

/-- 意味: 条件の値。`CASE x` の条件と、整数の比較でない条件では「なし」。 -/
def Numbers.holds (sql : String) (e : Numbers) (s : Shape) : Option Bool :=
  match s with
  | .test none v | .turn v => e.truth (wordsAt sql v)
  | _ => none

/-- 意味: 文の並びの後の、変数の値。中の繰り返しが変えうる変数の値は、分からないものにする。 -/
def numbersAfter (sql : String) : Control.Prog Part → Numbers → Numbers
  | .done, e => e
  | .stmt p r, e => numbersAfter sql r (e.after sql p.shape)
  | .raise _ _, e => e
  | .ifs c _ _ y n r, e => numbersAfter sql r (match e.holds sql c.shape with
    | some true => numbersAfter sql y e
    | some false => numbersAfter sql n e
    | none => e.forget (assignedBy sql y ++ assignedBy sql n))
  | .guarded b _ h r, e => numbersAfter sql r (e.forget (assignedBy sql b ++ assignedBy sql h))
  | .each _ b r, e => numbersAfter sql r (e.forget (assignedBy sql b))
  | .loop _ _ a b r, e => numbersAfter sql r (e.forget (assignedBy sql a ++ assignedBy sql b))

/-- 意味: 繰り返しが、抜けずに終える回数と、抜けるときの変数の値。`fuel` 回のうちに抜けないか、条件の値が分からなければ「なし」。 -/
def roundsOf (sql : String) (d : Control.Loop Part) (a b : Control.Prog Part) : (fuel : Nat) → (k : Nat) → Numbers → Option (Nat × Numbers)
  | 0, _, _ => none
  | n + 1, k, e =>
    let e := numbersAfter sql a e
    match e.holds sql d.c.shape with
    | none => none
    | some t => if t == d.want then some (k, e) else roundsOf sql d a b n (k + 1) (numbersAfter sql b e)

/-- 意味: 繰り返しのそれぞれに、文字列から数えた回数を書き入れたもの。`e` は、始まりの変数の値。数えられない繰り返しと、後ろの文が 1 度も実行されない繰り返しは断る。 -/
def withRounds (sql : String) : Control.Prog Part → Numbers → V (Control.Prog Part)
  | .done, _ => .ok .done
  | .stmt p r, e => (withRounds sql r (e.after sql p.shape)).map fun r => (.stmt p r : Control.Prog Part)
  | .raise p r, e => (withRounds sql r e).map fun r => (.raise p r : Control.Prog Part)
  | .ifs c y n yes no r, e => do
    let u ← withRounds sql yes e
    let v ← withRounds sql no e
    let w ← withRounds sql r (numbersAfter sql (.ifs c y n yes no .done) e)
    .ok (.ifs c y n u v w)
  | .guarded b h hd r, e => do
    let inner := e.forget (assignedBy sql b ++ assignedBy sql hd)
    let u ← withRounds sql b e
    let v ← withRounds sql hd inner
    let w ← withRounds sql r inner
    .ok (.guarded u h v w)
  | .each rows b r, e => do
    let inner := e.forget (assignedBy sql b)
    let u ← withRounds sql b inner
    let w ← withRounds sql r inner
    .ok (.each rows u w)
  | .loop _ d a b r, e => do
    let inner := e.forget (assignedBy sql a ++ assignedBy sql b)
    let u ← withRounds sql a inner
    let v ← withRounds sql b (numbersAfter sql a inner)
    match roundsOf sql d a b writtenLimit 0 e with
    | none => refuse (.value "script" "a loop" "a number of rounds that cannot be computed from the script, or is too large"
        ("a condition that compares whole numbers and variables; DECLARE and SET, also SET (a, b) = (…, …), give each of them a number, a variable, or the sum or difference of two of these, with no other operator and no brackets; and at most " ++ toString writtenLimit ++ " rounds"))
    | some (k, e') =>
      if k == 0 && !(b matches .done) then refuse (.value "script" "a loop" "statements that are never run" "a loop without them")
      else do
        let w ← withRounds sql r e'
        .ok (.loop k d u v w)

/-- One round of a FOR: its variable, the place of its query, which round it is, counted from 0, and how many there are. -/
abbrev ForTurn := String × (Nat × Nat) × Nat × Nat

/-- 意味: FOR の 1 回分の、行の変数に値を入れる文なら、どの FOR の何回目か。 -/
def Shape.turn? : Shape → Option ForTurn
  | .row name _ q k n => some (name, q, k, n)
  | _ => none

/-- 意味: 部分の並び `rows` が、1 つの FOR の、0 回目から最後の回までを、順に 1 度ずつ並べたものであること。 -/
def everyTurn (rows : List Part) : Bool :=
  match rows.head?.bind (·.shape.turn?) with
  | some (name, q, _, _) => decide (rows.map (·.shape.turn?) = (List.range rows.length).map fun k => some (name, q, k, rows.length))
  | none => rows.isEmpty

/-- 意味: 繰り返しを並べて書けることを確かめる。 -/
def roundsFit (p : Control.Prog Part) : V Unit :=
  if p.repeats && decide (writtenLimit < p.size) then
    refuse (.value "script" "a loop" (toString p.size ++ " statements and conditions, counted for every round") ("at most " ++ toString writtenLimit))
  else if p.closed then
    if p.counts (·.shape.turn?) everyTurn then .ok () else refuse (.inconsistent "script" "the rounds of a FOR are not in their order")
  else refuse (.value "script" "EXCEPTION WHEN ERROR" "a loop with a condition, in a block whose handler can end without an error, or in this handler" "a handler that ends with RAISE")

/-- 意味: トランザクションの中の文 `c` が書くテーブル。テーブルを作るか消す文と、変数の値を変える文は、`ROLLBACK` の後の状態が分からないので、断る。 -/
def Cut.written (sql : String) (c : Cut) : V (List String) :=
  let ts := ((c.span.bind (textAt sql)).map fun t => Lex.solid (Lex.lex t.toList)).getD []
  let named : V (List String) := match Dynamic.writes ts with
    | some ns => .ok ns
    | none => refuse (.value "script" "ROLLBACK" "a statement before it whose table cannot be read from the text" "statements that name their table by a path")
  match c.duty with
  | .plain (.statement true) | .plain (.routine _) => refuse (.value "script" "ROLLBACK" "a transaction in which a table is made, changed or dropped" "statements that change rows, and queries")
  | .plain (.statement false) | .plain .change => named
  | .plain (.back p) =>
    if p.params.all (·.mode = .given) then .ok []
    else refuse (.value "script" "ROLLBACK" ("a transaction in which a variable gets the result of CALL " ++ p.name) "a procedure without OUT and INOUT; the documents do not say which value the variable has behind ROLLBACK")
  | .plain (.set ..) | .plain (.fields ..) =>
    refuse (.value "script" "ROLLBACK" "a transaction in which a variable gets a value" "a transaction that changes rows only; the documents do not say which value the variable has behind ROLLBACK")
  | .plain (.zone _) =>
    refuse (.value "script" "ROLLBACK" "a transaction in which @@time_zone is set" "SET @@time_zone before the transaction; the documents do not say which time zone holds behind ROLLBACK")
  | _ => .ok []

/-- 意味: 並びの最初のトランザクションの終わりまでに書かれるテーブル。`ROLLBACK` で終わらなければ「なし」。 -/
def undoneTables (sql : String) : List Cut → V (Option (List String))
  | [] => .ok none
  | c :: cs =>
    match c.duty with
    | .plain (.transaction _ undone) => .ok (undone.map fun _ => [])
    | _ => do
      match ← undoneTables sql cs with
      | none => .ok none
      | some ts => (c.written sql).map fun ns => some (ns ++ ts)

/-- 意味: `ROLLBACK` で終わるトランザクションの始まりと終わりに、元に戻すテーブルを書き入れたもの。`open?` は、始まっているトランザクションのテーブル。 -/
def undoneTransactions (sql : String) : (open? : Option (List String)) → List Cut → V (List Cut)
  | _, [] => .ok []
  | open?, c :: cs =>
    match c.duty with
    | .plain (.transaction true _) => do
      let ts ← undoneTables sql cs
      let names := ts.map fun ns => ns.eraseDups
      (undoneTransactions sql names cs).map ({ c with duty := .plain (.transaction true names) } :: ·)
    | .plain (.transaction false (some _)) => (undoneTransactions sql none cs).map ({ c with duty := .plain (.transaction false open?) } :: ·)
    | _ => (undoneTransactions sql open? cs).map (c :: ·)

/-! ## The statements of the text -/

/-- 意味: 文字の並び `cs`（`pos` バイト目から後ろ）から、文と条件を順に切り出す。ブロックの終わりでは、何も切り出さず、変数の名前を除く。手続きの本体の文は、
`cs` から切り出すのでなく、`sql` の中のその場所から読む。`loops` は、スクリプトに繰り返しがあること。そのときに限り、既に切り出した所にある文は、繰り返しの 2 回目からの文として、
同じように読む。 -/
def cutGroups (served : List Served) (w : JobTexts) (sql : String) (loops : Bool) : Cutting → Nat → List Char → List Cut → V (List (List Script.Item))
  | _, _, cs, [] =>
    if silent cs then .ok [] else refuse (.inconsistent "script" "text behind the last statement")
  | st, pos, cs, c :: rest =>
    match c.closes with
    | some names => (cutGroups served w sql loops (st.close names) pos cs rest).map ([] :: ·)
    | none =>
      if c.away || (loops && decide ((c.span.getD (pos, pos)).1 < pos) && decide ((c.span.getD (pos, pos)).2 ≤ pos)) then do
        let y ← (spanText sql (c.span.getD (0, 0)) >>= fun t => c.pieces served sql t (st.again c.duty))
        let its ← cutGroups served w sql loops y.2.2 pos cs rest
        .ok (c.items "" (c.span.bind fun s => lineSpot w sql s.1) y.1 y.2.1 :: its)
      else
      let span := c.span.getD (pos, pos)
      if span.1 < pos then refuse (.inconsistent "script" "statements out of order")
      else match takeBytes (span.1 - pos) cs with
        | none => refuse (.inconsistent "script" "a place that is not in the text")
        | some (gap, cs) =>
          if !silent gap then refuse (.value "script" "text between two statements" (String.ofList gap) "white space, comments and the words of IF, CASE, loops and blocks")
          else match takeBytes (span.2 - span.1) cs with
            | none => refuse (.inconsistent "script" "a place that is not in the text")
            | some (whole, cs) => do
              let x := closing c.duty cs
              let y ← c.pieces served sql (String.ofList whole) st
              let its ← cutGroups served w sql loops y.2.2 (span.2 + x.1.length) x.2 rest
              .ok (c.items (String.ofList (whole ++ x.1)) (c.span.bind fun s => lineSpot w sql s.1) y.1 y.2.1 :: its)

/-- 意味: `cutGroups` の文を、1 つの並びにしたもの。 -/
def cutItems (served : List Served) (w : JobTexts) (sql : String) (loops : Bool) (st : Cutting) (pos : Nat) (cs : List Char) (ps : List Cut) : V (List Script.Item) :=
  (cutGroups served w sql loops st pos cs ps).map List.flatten

theorem cutItems_nil {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} {st : Cutting} {pos : Nat} {cs : List Char} :
    cutItems served w sql loops st pos cs [] = if silent cs then .ok [] else refuse (.inconsistent "script" "text behind the last statement") := by
  unfold cutItems cutGroups; split <;> rfl

theorem cutItems_cons {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} {st : Cutting} {pos : Nat} {cs : List Char} {c : Cut} {rest : List Cut} :
    cutItems served w sql loops st pos cs (c :: rest) =
    (match c.closes with
    | some names => cutItems served w sql loops (st.close names) pos cs rest
    | none =>
      if c.away || (loops && decide ((c.span.getD (pos, pos)).1 < pos) && decide ((c.span.getD (pos, pos)).2 ≤ pos)) then do
        let y ← (spanText sql (c.span.getD (0, 0)) >>= fun t => c.pieces served sql t (st.again c.duty))
        let its ← cutItems served w sql loops y.2.2 pos cs rest
        .ok (c.items "" (c.span.bind fun s => lineSpot w sql s.1) y.1 y.2.1 ++ its)
      else
      let span := c.span.getD (pos, pos)
      if span.1 < pos then refuse (.inconsistent "script" "statements out of order")
      else match takeBytes (span.1 - pos) cs with
        | none => refuse (.inconsistent "script" "a place that is not in the text")
        | some (gap, cs) =>
          if !silent gap then refuse (.value "script" "text between two statements" (String.ofList gap) "white space, comments and the words of IF, CASE, loops and blocks")
          else match takeBytes (span.2 - span.1) cs with
            | none => refuse (.inconsistent "script" "a place that is not in the text")
            | some (whole, cs) => do
              let x := closing c.duty cs
              let y ← c.pieces served sql (String.ofList whole) st
              let its ← cutItems served w sql loops y.2.2 (span.2 + x.1.length) x.2 rest
              .ok (c.items (String.ofList (whole ++ x.1)) (c.span.bind fun s => lineSpot w sql s.1) y.1 y.2.1 ++ its)) := by
  have put : ∀ {r : V (List (List Script.Item))} {l : List Script.Item}, (r >>= fun its => (.ok (l :: its) : V _)).map List.flatten =
      (r.map List.flatten >>= fun its => .ok (l ++ its)) := fun {r _} => by cases r <;> rfl
  conv => lhs; unfold cutItems cutGroups
  split
  · unfold cutItems; cases cutGroups served w sql loops _ pos cs rest <;> rfl
  · split
    · cases (spanText sql (c.span.getD (0, 0)) >>= fun t => c.pieces served sql t (st.again c.duty)) with
      | error => rfl
      | ok y => exact put
    · dsimp only
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rename_i whole cs' _
              cases c.pieces served sql (String.ofList whole) st with
              | error => rfl
              | ok y => exact put

/-- 意味: 並びを、`ns` の数ずつに分けたもの。 -/
def chunks {β : Type} : List Nat → List β → List (List β)
  | [], _ => []
  | n :: ns, l => l.take n :: chunks ns (l.drop n)

theorem chunks_flatten {β : Type} : ∀ {ns : List Nat} {l : List β}, l.length = ns.sum → (chunks ns l).flatten = l
  | [], _, h => (List.length_eq_zero_iff.1 h).symm ▸ rfl
  | n :: ns, l, h => by
    rw [chunks, List.flatten_cons, chunks_flatten (by simp only [List.length_drop, List.sum_cons] at h ⊢; omega), List.take_append_drop]

/-- 意味: スクリプトの文字列 `sql` と、その構文木 `m` から作る、分岐の無い並び（`Control.Op`）と、その要素ごとの、解析器に渡す文。扱わない文があれば、理由をつけて断る。 -/
def Script.grouped (served : List Served) (w : JobTexts) (sql : String) (m : Msg) : V (List (Control.Op Part) × List (List (List Script.Item))) := do
  let q ← scriptFlow m
  let p ← withRounds sql q []
  let _ ← roundsFit p
  let x ← p.unroll.flat none 0
  let cs ← mapV cutsOf x.1
  let _ ← mapV Cut.allowed cs.flatten
  let _ ← transactions sql false cs.flatten
  let _ ← ownNames sql
  let undone ← undoneTransactions sql none cs.flatten
  let gs ← cutGroups served w sql p.repeats {} 0 sql.toList undone
  .ok (x.1, chunks (cs.map (·.length)) gs)

/-- **The statements of a script.** `m` is the answer to `Analyzer.scriptRequest` for the text `sql`. The refusals of all statements are collected before
the text is cut.

意味: スクリプトの文字列 `sql` と、その構文木 `m` から作る、文の並び。`served` は、契約が宣言した、スクリプトの外の処理の効果。扱わない文があれば、理由をつけて断る。 -/
def Script.items (served : List Served) (w : JobTexts) (sql : String) (m : Msg) : V (List Script.Item) :=
  (Script.grouped served w sql m).map fun x => (x.2.map List.flatten).flatten

theorem cutGroups_length {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} : ∀ {ps : List Cut} {st : Cutting} {pos : Nat} {cs : List Char}
    {gs : List (List Script.Item)}, cutGroups served w sql loops st pos cs ps = .ok gs → gs.length = ps.length
  | [], _, _, _, gs, h => by
    unfold cutGroups at h
    split at h <;> cases h; rfl
  | c :: ps, st, pos, cs, gs, h => by
    unfold cutGroups at h
    split at h
    · obtain ⟨x, h9, rfl⟩ := map_ok.1 h; simp [cutGroups_length h9]
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok.1 h
        obtain ⟨_, h1, h⟩ := bind_ok.1 h
        cases h; simp [cutGroups_length h1]
      · dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · obtain ⟨_, _, h⟩ := bind_ok.1 h
                obtain ⟨_, h1, h⟩ := bind_ok.1 h
                cases h; simp [cutGroups_length h1]

theorem undoneTransactions_length {sql : String} : ∀ {cs : List Cut} {o : Option (List String)} {us : List Cut}, undoneTransactions sql o cs = .ok us → us.length = cs.length
  | [], _, _, h => by unfold undoneTransactions at h; cases h; rfl
  | c :: cs, _, _, h => by
    unfold undoneTransactions at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨x, h9, rfl⟩ := map_ok.1 h; simp [undoneTransactions_length h9]
    · obtain ⟨x, h9, rfl⟩ := map_ok.1 h; simp [undoneTransactions_length h9]
    · obtain ⟨x, h9, rfl⟩ := map_ok.1 h; simp [undoneTransactions_length h9]

/-- The statements are those that were cut one after the other. -/
theorem items_steps {served : List Served} {w : JobTexts} {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items served w sql m = .ok its) :
    ∃ q p ops n parts undone gs, scriptFlow m = .ok q ∧ withRounds sql q [] = .ok p ∧ roundsFit p = .ok () ∧ p.unroll.flat none 0 = .ok (ops, n) ∧ mapV cutsOf ops = .ok parts ∧
      transactions sql false parts.flatten = .ok () ∧ undoneTransactions sql none parts.flatten = .ok undone ∧ cutItems served w sql p.repeats {} 0 sql.toList undone = .ok its ∧
      Script.grouped served w sql m = .ok (ops, gs) ∧ (gs.map List.flatten).flatten = its := by
  obtain ⟨x, hg, rfl⟩ := map_ok.1 h
  have h := hg
  obtain ⟨q, h1, h⟩ := bind_ok.1 h
  obtain ⟨p, h2, h⟩ := bind_ok.1 h
  obtain ⟨_, h3, h⟩ := bind_ok.1 h
  obtain ⟨y, h4, h⟩ := bind_ok.1 h
  obtain ⟨cs, h5, h⟩ := bind_ok.1 h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  obtain ⟨_, h6, h⟩ := bind_ok.1 h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  obtain ⟨u, h7, h⟩ := bind_ok.1 h
  obtain ⟨gs, h8, h⟩ := bind_ok.1 h
  cases h
  have e : (((chunks (cs.map (·.length)) gs).map List.flatten).flatten) = gs.flatten := by
    rw [← List.flatten_flatten, chunks_flatten (by rw [cutGroups_length h8, undoneTransactions_length h7, List.length_flatten])]
  exact ⟨q, p, y.1, y.2, cs, u, _, h1, h2, h3, h4, h5, h6, h7, by unfold cutItems; rw [h8]; exact congrArg _ e.symm, hg, rfl⟩

/-! ## No text is skipped -/

/-- A statement that Flowtract writes beside the one in the text has the empty text as `whole`.

意味: 文字の並びが、文と条件 `its` を順に含み、その前後と間に、空白、注釈、`;` と、構造を書く語（`structureWords`）しか無いこと。 -/
inductive Covers : List Char → List Script.Item → Prop
  | nil {cs} : silent cs = true → Covers cs []
  | cons {gap cs it its} : silent gap = true → Covers cs its → Covers (gap ++ it.whole.toList ++ cs) (it :: its)

theorem covers_blank {cs : List Char} {its : List Script.Item} : ∀ {bs : List Script.Item}, (∀ b ∈ bs, b.whole = "") → Covers cs its → Covers cs (bs ++ its)
  | [], _, h => h
  | b :: bs, hb, h => by
    have e : b.whole.toList = [] := by simp [hb b (by simp)]
    have := Covers.cons (gap := []) (it := b) (by decide +kernel) (covers_blank (fun x hx => hb x (List.mem_cons_of_mem _ hx)) h)
    simpa only [e, List.nil_append, List.cons_append] using this

theorem blank_items (c : Cut) (place : Option Spot) (ps : List Piece) : ∀ b ∈ ps.map (c.itemFor "" place), b.whole = "" := by
  intro b hb
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 hb
  rfl

/-- 題名: スクリプトの文字列は、文として取り出した部分と、その間の空白・注釈・区切りとで、過不足なく覆われる

変数:
* `cs` — スクリプトの残りの文字
* `its` — 取り出した項目 -/
theorem cutItems_cover {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} : ∀ {ps : List Cut} {st : Cutting} {pos : Nat} {cs : List Char} {its : List Script.Item},
    cutItems served w sql loops st pos cs ps = .ok its → Covers cs its
  | [], st, pos, cs, its, h => by
    rw [cutItems_nil] at h
    split at h
    · cases h; exact .nil ‹_›
    · cases h
  | c :: ps, st, pos, cs, its, h => by
    simp only [cutItems_cons] at h
    split at h
    · exact cutItems_cover h
    · split at h
      · -- a statement of a procedure: nothing is cut here
        obtain ⟨y, _, h⟩ := bind_ok.1 h
        obtain ⟨rest, h3, h⟩ := bind_ok.1 h
        cases h
        refine covers_blank (fun b hb => ?_) (cutItems_cover h3)
        rcases List.mem_cons.1 hb with rfl | hb
        · rfl
        · exact blank_items _ _ _ b hb
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i gap cs1 h1
            split at h
            · cases h
            · rename_i hg
              split at h
              · cases h
              · rename_i whole cs2 h2
                obtain ⟨y, _, h⟩ := bind_ok.1 h
                obtain ⟨rest, h3, h⟩ := bind_ok.1 h
                cases h
                have e1 := takeBytes_append h1
                have e2 := takeBytes_append h2
                simp only at e1 e2
                have e : cs = gap ++ (String.ofList (whole ++ (closing c.duty cs2).1)).toList ++ (closing c.duty cs2).2 := by
                  rw [e1, e2, String.toList_ofList, List.append_assoc, List.append_assoc, closing_append]
                rw [e]
                have h4 := covers_blank (blank_items c (c.span.bind fun s => lineSpot w sql s.1) y.2.1) (cutItems_cover h3)
                have h5 := Covers.cons (it := c.itemFor (String.ofList (whole ++ (closing c.duty cs2).1)) (c.span.bind fun s => lineSpot w sql s.1) y.1)
                  (by simpa using hg) h4
                exact h5

/-- 題名: スクリプトから取り出した文と条件は、スクリプトの文字列を順に覆う。その外にあるのは、空白、注釈、`;` と、スクリプトの構造を書く語だけである

構造を書く語は、BEGIN、END、IF、THEN、ELSE、CASE、EXCEPTION、WHEN、ERROR、LOOP、WHILE、DO、REPEAT、FOR。繰り返しの 2 回目からの文は、文字列を持たない。

変数:
* `served` — 契約が宣言した、スクリプトの外の処理の効果
* `sql` — スクリプトの文字列
* `m` — その構文木
* `its` — 取り出した文と条件。1 つの文を、いくつかの文に書き直すときは、書かれたままの文字列は最初のものが持つ -/
theorem items_cover {served : List Served} {w : JobTexts} {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items served w sql m = .ok its) : Covers sql.toList its := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := items_steps h
  exact cutItems_cover h

/-! ## What is not known is refused -/

/-- 題名: 効果を宣言した契約が 1 つも無い、本体の分からない処理は、断られる

変数:
* `served` — 契約が宣言した、スクリプトの外の処理の効果
* `st` — 切り出しの途中で覚えておくこと
* `what` — 文の種類
* `statement` — 手続きの名前か、書かれた文
* `args` — 引数の式
* `v` — 結果の入る変数
* `all` — INTO の変数
* `start` — 文の始まり -/
theorem undeclared_refused {served : List Served} {st : Cutting} {what statement : String} {args : List String} {v : Nat → Option String}
    {all : Option (List String)} {start : Nat} (h : ∀ s ∈ served, s.effect.statement ≠ statement) :
    ∃ e, effectPieces served st what statement args v all start = .error e := by
  have hn : served.filter (·.effect.statement == statement) = [] :=
    List.filter_eq_nil_iff.2 fun s hs hc => h s hs (by simpa using hc)
  unfold effectPieces
  rw [hn]
  exact ⟨_, rfl⟩

/-- 意味: 始まりと終わりの並びが交互で、終わりで閉じていること。最初の引数は、並びの前にトランザクションが始まっていること。 -/
inductive Closed : Bool → List Bool → Prop
  | done : Closed false []
  | step {b bs} : Closed b bs → Closed (!b) (b :: bs)

/-- 題名: 受け入れたスクリプトでは、トランザクションの始まりと終わりが交互に現れ、どれも同じスクリプトの中で終わる

変数:
* `sql` — スクリプトの文字列
* `cs` — 切り出すもの
* `inside` — 並びの前に、トランザクションが始まっていること -/
theorem transactions_closed {sql : String} : ∀ {cs : List Cut} {inside : Bool}, transactions sql inside cs = .ok () → Closed inside (cs.filterMap Cut.begins?)
  | [], false, _ => .done
  | [], true, h => by simp [transactions, refuse] at h
  | c :: cs, inside, h => by
    simp only [transactions] at h
    split at h
    · rename_i b hb
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hn
          have e : inside = !b := by
            revert hn
            cases b <;> cases inside <;> simp
          rw [List.filterMap_cons_some hb, e]
          exact .step (transactions_closed h)
    · rename_i hb
      split at h
      · cases h
      · rw [List.filterMap_cons_none hb]
        exact transactions_closed h

/-- 意味: トランザクションについて、外で確かめること。 -/
def transactionNote : String :=
  "A part of the script runs in a transaction. The formal model runs its statements in order, like others. A run in which the transaction is aborted (for example by a conflict with other processing) fails and is outside the model. Where one of its statements uses the current time, the moment meant is the beginning of the transaction for CURRENT_TIMESTAMP, CURRENT_DATE and CURRENT_TIME, and the beginning of the statement for CURRENT_DATETIME. That no row of a table disappears by its age between the statements of the transaction is taken from the snapshot isolation BigQuery states for transactions; its documentation does not name this case."

/-! ## What the statements were made from -/

/-- 意味: スクリプトの文字列 `sql` とその構文木 `m` から、文の並び `its` を作ったときの途中のもの。`p` は、繰り返しに計算した回数を書き入れたスクリプト、`ops` は、繰り返しと分岐を 1 つの並びに
書き並べたもの、`cuts` は、そこから切り出すもの。 -/
structure Script.Made (served : List Served) (w : JobTexts) (sql : String) (m : Msg) (its : List Script.Item) (p : Control.Prog Part) (ops : List (Control.Op Part))
    (cuts : List Cut) : Prop where
  flow : ∃ q, scriptFlow m = .ok q ∧ withRounds sql q [] = .ok p
  closed : p.closed = true
  counted : p.counts (·.shape.turn?) everyTurn = true
  flat : ∃ n, p.unroll.flat none 0 = .ok (ops, n)
  cut : ∃ parts, mapV cutsOf ops = .ok parts ∧ parts.flatten = cuts
  transactions : transactions sql false cuts = .ok ()
  items : ∃ undone, undoneTransactions sql none cuts = .ok undone ∧ cutItems served w sql p.repeats {} 0 sql.toList undone = .ok its

theorem items_made {served : List Served} {w : JobTexts} {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items served w sql m = .ok its) :
    ∃ p ops cuts, Script.Made served w sql m its p ops cuts := by
  obtain ⟨q, p, ops, n, cs, u, _, h1, h2, h3, h4, h5, h6, h7, h, _⟩ := items_steps h
  have hf : p.closed = true ∧ p.counts (·.shape.turn?) everyTurn = true := by
    unfold roundsFit at h3
    split at h3
    · cases h3
    · split at h3
      · split at h3
        · exact ⟨‹_›, ‹_›⟩
        · cases h3
      · cases h3
  exact ⟨p, ops, cs.flatten, ⟨q, h1, h2⟩, hf.1, hf.2, ⟨n, h4⟩, ⟨cs, h5, rfl⟩, h6, u, h7, h⟩

/-- 意味: スクリプトから切り出したものの並びで、トランザクションの始まりと終わりが交互に現れ、どれも並びの中で終わること（`Closed`）。 -/
def TransactionsEnd (served : List Served) (w : JobTexts) (sql : String) (m : Msg) (its : List Script.Item) : Prop :=
  ∃ p ops cuts, Script.Made served w sql m its p ops cuts ∧ Closed false (cuts.filterMap Cut.begins?)

theorem items_transactions {served : List Served} {w : JobTexts} {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items served w sql m = .ok its) :
    TransactionsEnd served w sql m its :=
  let ⟨p, ops, cuts, hm⟩ := items_made h
  ⟨p, ops, cuts, hm, transactions_closed hm.transactions⟩

/-- 意味: 文の並び `its` が、書き並べたもの `ops` から作ってあり、文と条件の働き `W` がどうであっても、`ops` が失敗しえず、結果の無い文にも行き着かないなら、繰り返しのあるスクリプト `p` は、計算した回数を超えて続かず、
失敗せず、`ops` も終わる状態で終わること。どの文と条件にもどの状態でも結果があるなら、`ops` も、`p` の終わる状態でだけ終わる。 -/
def LoopsWritten (served : List Served) (w : JobTexts) (sql : String) (m : Msg) (its : List Script.Item) : Prop :=
  ∃ p ops cuts, Script.Made served w sql m its p ops cuts ∧ ∀ (σ : Type) (W : Control.World Part σ) (s : σ) (f : Control.Flags), ¬ Control.Op.Run W.filled ops (s, f) none →
    ¬ p.Over W s ∧ (∀ t, ¬ p.Ends W s (.fail t)) ∧ (∀ t, p.Ends W s (.on t) → ∃ f', Control.Op.Run W ops (s, f) (some (t, f'))) ∧
      (W.Total → ∀ t f', Control.Op.Run W ops (s, f) (some (t, f')) → p.Ends W s (.on t))

theorem items_loops {served : List Served} {w : JobTexts} {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items served w sql m = .ok its) :
    LoopsWritten served w sql m its :=
  let ⟨p, ops, cuts, hm⟩ := items_made h
  ⟨p, ops, cuts, hm, fun _ _ s f hn => let ⟨_, hf⟩ := hm.flat; Control.loops_ok hm.closed hf s f hn⟩

/-- 意味: 切り出すもの `c` の、書かれたままの文字列が `whole` であること。文字列 `sql` の一部であるか、手続きの本体や繰り返しの 2 回目からの文では、`sql` の中のその場所にある。 -/
def Cut.Reads (sql : String) (c : Cut) (whole : String) : Prop := whole.toList <:+: sql.toList ∨ spanText sql (c.span.getD (0, 0)) = .ok whole

theorem cutItems_pieces {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} : ∀ {ps : List Cut} {st : Cutting} {pos : Nat} {cs : List Char} {its : List Script.Item},
    cs <:+ sql.toList → cutItems served w sql loops st pos cs ps = .ok its → ∀ c ∈ ps, c.closes = none →
      ∃ whole st y shown place, c.Reads sql whole ∧ c.pieces served sql whole st = .ok y ∧ c.items shown place y.1 y.2.1 <:+: its
  | [], _, _, _, _, _, _ => fun _ hc => nomatch hc
  | c :: ps, st, pos, cs, its, hs, h => by
    intro c' hc hn
    simp only [cutItems_cons] at h
    split at h
    · rename_i hcl
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [hn] at hcl; cases hcl
      · exact cutItems_pieces hs h c' hc hn
    · split at h
      · obtain ⟨y, h1, h⟩ := bind_ok.1 h
        obtain ⟨rest, h3, h⟩ := bind_ok.1 h
        cases h
        rcases List.mem_cons.1 hc with rfl | hc
        · obtain ⟨t, h4, h5⟩ := bind_ok.1 h1
          exact ⟨t, _, y, _, _, .inr h4, h5, (List.prefix_append _ _).isInfix⟩
        · obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3⟩ := cutItems_pieces hs h3 c' hc hn
          exact ⟨a1, a2, a3, a4, a5, b1, b2, b3.trans (List.suffix_append _ _).isInfix⟩
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i gap cs1 h1
            split at h
            · cases h
            · split at h
              · cases h
              · rename_i whole cs2 h2
                obtain ⟨y, h5, h⟩ := bind_ok.1 h
                obtain ⟨rest, h3, h⟩ := bind_ok.1 h
                cases h
                have e1 := takeBytes_append h1
                have e2 := takeBytes_append h2
                simp only at e1 e2
                have hw : whole ++ cs2 <:+ sql.toList := (e2 ▸ e1 ▸ List.suffix_append gap cs1 : whole ++ cs2 <:+ cs).trans hs
                rcases List.mem_cons.1 hc with rfl | hc
                · refine ⟨_, _, y, _, _, .inl ?_, h5, (List.prefix_append _ _).isInfix⟩
                  rw [String.toList_ofList]
                  obtain ⟨a, ha⟩ := hw
                  exact ⟨a, cs2, by rw [List.append_assoc]; exact ha⟩
                · have ht : (closing c.duty cs2).2 <:+ sql.toList := by
                    refine List.IsSuffix.trans ?_ ((List.suffix_append whole cs2).trans hw)
                    exact ⟨_, closing_append _ _⟩
                  obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3⟩ := cutItems_pieces ht h3 c' hc hn
                  exact ⟨a1, a2, a3, a4, a5, b1, b2, b3.trans (List.suffix_append _ _).isInfix⟩

theorem undoneTransactions_keep {sql : String} : ∀ {cs : List Cut} {open? : Option (List String)} {r : List Cut}, undoneTransactions sql open? cs = .ok r →
    ∀ c ∈ cs, c.begins? = none → c ∈ r
  | [], _, _, _ => fun _ hc => nomatch hc
  | c :: cs, open?, r, h => by
    intro c' hc hn
    simp only [undoneTransactions] at h
    split at h
    · rename_i hd
      obtain ⟨ts, -, h⟩ := bind_ok.1 h
      obtain ⟨r', h', rfl⟩ := map_ok.1 h
      rcases List.mem_cons.1 hc with rfl | hc
      · simp [Cut.begins?, hd] at hn
      · exact List.mem_cons_of_mem _ (undoneTransactions_keep h' c' hc hn)
    · rename_i hd
      obtain ⟨r', h', rfl⟩ := map_ok.1 h
      rcases List.mem_cons.1 hc with rfl | hc
      · simp [Cut.begins?, hd] at hn
      · exact List.mem_cons_of_mem _ (undoneTransactions_keep h' c' hc hn)
    · obtain ⟨r', h', rfl⟩ := map_ok.1 h
      rcases List.mem_cons.1 hc with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (undoneTransactions_keep h' c' hc hn)

/-- 意味: `served` のうち、処理 `statement` の内容を書くテーブルと、それを述べる効果。書かれた順。 -/
def declaredWrites (served : List Served) (statement : String) : List (String × Served) :=
  (served.filter (·.effect.statement == statement)).filterMap fun s => s.effect.gives.table?.map (·, s)

/-- 意味: `served` のうち、処理 `statement` の結果の場所と、それを述べる効果。書かれた順。 -/
def declaredResults (served : List Served) (statement : String) : List (Nat × Served) :=
  (served.filter (·.effect.statement == statement)).filterMap fun s => match s.effect.gives with | .result i => some (i, s) | _ => none

/-- 意味: `served` のうち、処理 `statement` について、テーブルも結果も挙げない契約。書かれた順。 -/
def declaredQuiet (served : List Served) (statement : String) : List Served :=
  (served.filter (·.effect.statement == statement)).filter (·.effect.gives == .nothing)

/-- 意味: 文の並び `own` が、処理 `statement` の代わりに、契約の宣言した効果を置いたものであること。`what` は、文の種類。`exprs` は、書かれた引数の式。`variable?` は、`i` 番目の結果が入る変数。

* 効果を宣言した契約が、`served` にある
* 書かれた引数のどれにも、その値で変数 `args` を宣言する文がある。下の契約の関数は、どれも、この変数を引数にして呼ぶ
* 宣言されたテーブルのどれにも、契約の関数の結果を書く文（`Served.pieces`）がある。作り直すと述べられたテーブルには作り直す文、行だけを変えると述べられたテーブルには行を入れ替える文である
* 宣言された結果のどれにも、その場所の変数 `variable?` があり、そこへ契約の関数の結果を入れる文がある
* テーブルも結果も挙げない契約のどれにも、その関数を呼ぶ ASSERT がある
* 宣言が効果の全部であることを確かめる前提（`effectNote`）がある。それが挙げるのは、ちょうど、行だけを変えると宣言されたテーブルの全部と、作り直すと宣言されたテーブルの全部と、結果を受け取る変数の全部で、どれも契約の関数の名前が付く。引数に書かれた変数のうち、どの契約も値を与えないものの全部も挙げる（`keptVariables`）。`all` は、INTO の変数

述べていないこと: 置いた文の順序。効果のどれもが処理の前の内容から決まるのは、書き直す規則（`effectPieces`）が、契約の関数の結果の写しのすべてを、どのテーブルに書く文よりも前に置くからで、
そのことは定義から読む。 -/
def Declares (served : List Served) (own : List Script.Item) (what statement : String) (exprs : List String) (variable? : Nat → Option String) (all : Option (List String)) : Prop :=
  (∃ s ∈ served, s.effect.statement = statement) ∧ ∃ (args hides : List String) (results : List (String × Served)),
    args.length = exprs.length ∧
    (∀ (i : Nat) (e : String), exprs[i]? = some e → ∃ n, args[i]? = some n ∧ ∃ it ∈ own, it.kind = .declare [n] true ∧ it.sql = "SELECT (" ++ e ++ ")") ∧
    results.map (fun x => (some x.1, x.2)) = (declaredResults served statement).map (fun x => (variable? x.1, x.2)) ∧
    (∀ s ∈ declaredQuiet served statement, ∃ q, s.call what args = .ok q ∧ ∃ it ∈ own, it.kind = .statement false ∧ it.sql = "ASSERT EXISTS (SELECT * FROM " ++ q ++ ") IS NOT NULL") ∧
    (∀ x ∈ declaredWrites served statement, ∃ name q, quotedName x.1 = .ok name ∧ x.2.call what args = .ok q ∧
      ∃ temp ps, x.2.pieces what name q temp (x.2.effect.reads.contains x.1) hides = .ok ps ∧ ∀ p ∈ ps.1 ++ [ps.2], ∃ it ∈ own, it.kind = p.kind ∧ it.sql = p.sql) ∧
    (∀ x ∈ results, ∃ q, x.2.call what args = .ok q ∧ ∃ it ∈ own, it.kind = .set x.1 ∧ it.sql = "SELECT (SELECT * FROM " ++ q ++ ")") ∧
    ∃ it ∈ own, it.kind = .noted (effectNote statement (namedWrites false (declaredWrites served statement)) (namedWrites true (declaredWrites served statement))
      (results.map fun x => x.1 ++ " (" ++ x.2.fn ++ ")") (keptVariables served statement exprs.length variable? all)) [] [statement] ((declaredWrites served statement).map (·.1))

/-- **No declared effect is without its call.**

題名: 書き直した文の並びには、処理について宣言した契約のどれについても、その契約の関数を、契約の書くとおりの名前で呼ぶ文がある

変数:
* `served` — 契約が述べる効果
* `own` — 書き直した文の並び
* `what`、`statement` — 文の種類と、処理
* `exprs` — 引数の式
* `variable?`、`all` — 結果を受け取る変数
* `s` — 契約が述べる効果の 1 つ -/
theorem Declares.called {served : List Served} {own : List Script.Item} {what statement : String} {exprs : List String} {variable? : Nat → Option String} {all : Option (List String)}
    (h : Declares served own what statement exprs variable? all) {s : Served} (hs : s ∈ served) (he : s.effect.statement = statement) :
    ∃ it ∈ own, ("`" ++ s.fn ++ "`").toList <:+: it.sql.toList := by
  obtain ⟨-, args, hides, results, -, -, hr, hq, hw, hv, -⟩ := h
  have hf : s ∈ served.filter (·.effect.statement == statement) := List.mem_filter.2 ⟨hs, beq_iff_eq.2 he⟩
  have within : ∀ {q : String} (a b : String) {what : String} {args : List String}, s.call what args = .ok q → ("`" ++ s.fn ++ "`").toList <:+: (a ++ q ++ b).toList := fun {q} a b {_ _} hc => by
    refine (call_names hc).trans ⟨a.toList, b.toList, ?_⟩
    rw [String.toList_append, String.toList_append]
  have written : ∀ t, s.effect.gives.table? = some t → ∃ it ∈ own, ("`" ++ s.fn ++ "`").toList <:+: it.sql.toList := fun t ht => by
    obtain ⟨name, q, -, hc, temp, ps, hp, hi⟩ := hw (t, s) (List.mem_filterMap.2 ⟨s, hf, by rw [ht]; rfl⟩)
    unfold Served.pieces at hp
    split at hp
    · cases hp
      obtain ⟨it, h1, -, h2⟩ := hi _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
      refine ⟨it, h1, ?_⟩
      rw [h2]
      simpa using within ("CREATE OR REPLACE TABLE " ++ name ++ " AS SELECT * FROM ") "" hc
    split at hp
    · cases hp
    obtain ⟨cs, -, rfl⟩ := map_ok.1 hp
    dsimp only at hi
    split at hi
    · obtain ⟨it, h1, -, h2⟩ := hi _ (List.mem_append_left _ (List.mem_singleton.2 rfl))
      refine ⟨it, h1, ?_⟩
      rw [h2]
      simpa using within ("CREATE OR REPLACE TEMP TABLE " ++ temp ++ " AS SELECT * FROM ") "" hc
    · obtain ⟨it, h1, -, h2⟩ := hi _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
      refine ⟨it, h1, ?_⟩
      rw [h2]
      simpa using within ("INSERT INTO " ++ name ++ " (" ++ ", ".intercalate cs ++ ") SELECT * FROM ") "" hc
  cases hg : s.effect.gives with
  | nothing =>
    obtain ⟨q, hc, it, h1, -, h2⟩ := hq s (List.mem_filter.2 ⟨hf, by rw [hg]; rfl⟩)
    exact ⟨it, h1, by rw [h2]; exact within _ _ hc⟩
  | result i =>
    have hm : (variable? i, s) ∈ (declaredResults served statement).map (fun x => (variable? x.1, x.2)) :=
      List.mem_map.2 ⟨(i, s), List.mem_filterMap.2 ⟨s, hf, by rw [hg]⟩, rfl⟩
    rw [← hr] at hm
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
    cases (Prod.mk.inj hxe).2
    obtain ⟨q, hc, it, h1, -, h2⟩ := hv x hx
    exact ⟨it, h1, by rw [h2]; exact within _ _ hc⟩
  | table t => exact written t (by rw [hg]; rfl)
  | newTable t => exact written t (by rw [hg]; rfl)

theorem writtenPieces_all {what base : String} {args hides : List String} : ∀ {ts : List (String × Served)} {written : List String} {ps : List Piece × List Piece},
    writtenPieces what base args hides written ts = .ok ps → ∀ x ∈ ts, ∃ name q, quotedName x.1 = .ok name ∧ x.2.call what args = .ok q ∧
      ∃ temp qs, x.2.pieces what name q temp (x.2.effect.reads.contains x.1) hides = .ok qs ∧ qs.1 ++ [qs.2] ⊆ ps.1 ++ ps.2
  | [], _, _, _ => fun _ hx => nomatch hx
  | (t, s) :: rest, written, ps, h => by
    simp only [writtenPieces] at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨q, h1, h⟩ := bind_ok.1 h
    obtain ⟨name, h2, h⟩ := bind_ok.1 h
    obtain ⟨qs, h4, h⟩ := bind_ok.1 h
    obtain ⟨r, h3, h⟩ := bind_ok.1 h
    cases h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨name, q, h2, h1, _, qs, h4, fun p hp => (List.mem_append.1 hp).elim (fun hp => List.mem_append_left _ (List.mem_append_left _ hp))
        fun hp => List.mem_append_right _ (List.mem_cons.2 (.inl (List.mem_singleton.1 hp)))⟩
    · obtain ⟨n, q, a, b, temp, zs, c, hz⟩ := writtenPieces_all h3 x hx
      exact ⟨n, q, a, b, temp, zs, c, fun p hp => (List.mem_append.1 (hz hp)).elim (fun hp => List.mem_append_left _ (List.mem_append_right _ hp))
        fun hp => List.mem_append_right _ (List.mem_cons_of_mem _ hp)⟩

theorem mapV_same {α β γ : Type} {f : α → V β} {g : β → γ} {k : α → γ} (hf : ∀ a b, f a = .ok b → g b = k a) :
    ∀ {l : List α} {m : List β}, mapV f l = .ok m → m.map g = l.map k
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    obtain ⟨p, h1, rfl⟩ := map_ok.1 h
    obtain ⟨h2, h3⟩ := both_ok.1 h1
    simp only [List.map_cons, hf _ _ h2, mapV_same hf h3]

theorem holders_all {hides : List String} {base : String} : ∀ {es : List String} {i : Nat} {known : Declared} {r},
    holders hides base i known es = .ok r → ∀ (j : Nat) e, es[j]? = some e →
      ∃ p ∈ r.1, p.kind = .declare [base ++ toString (i + j)] true ∧ p.sql = "SELECT (" ++ e ++ ")"
  | [], _, _, _, _ => fun _ _ h => nomatch h
  | x :: es, i, known, r, h => by
    simp only [holders] at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨z, h1, h⟩ := bind_ok.1 h
    cases h
    intro j e hj
    cases j with
    | zero => cases hj; exact ⟨_, List.mem_cons_self, rfl, rfl⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      obtain ⟨p, hp, k⟩ := holders_all h1 j e hj
      exact ⟨p, List.mem_cons_of_mem _ hp, by rw [show i + (j + 1) = i + 1 + j by omega]; exact k⟩

theorem effectPieces_declared {served : List Served} {st : Cutting} {what statement : String} {args : List String} {v : Nat → Option String}
    {all : Option (List String)} {start : Nat} {y} (h : effectPieces served st what statement args v all start = .ok y) {own : List Script.Item}
    (hown : ∀ p ∈ y.2.1, ∃ it ∈ own, it.kind = p.kind ∧ it.sql = p.sql) : Declares served own what statement args v all := by
  unfold effectPieces at h
  split at h
  · cases h
  · rename_i m ms hm
    have hs : m ∈ served.filter (·.effect.statement == statement) := hm ▸ List.mem_cons_self
    refine ⟨⟨m, (List.mem_filter.1 hs).1, by simpa using (List.mem_filter.1 hs).2⟩, ?_⟩
    dsimp only at h
    rw [← hm] at h
    obtain ⟨_, hh, h⟩ := bind_ok.1 h
    obtain ⟨results, hr, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    split at h
    · cases h
    · obtain ⟨sets, hsets, h⟩ := bind_ok.1 h
      obtain ⟨quiet, hq, h⟩ := bind_ok.1 h
      obtain ⟨writes, hw, h⟩ := bind_ok.1 h
      cases h
      refine ⟨(List.range args.length).map fun i => "flowtract_arg_" ++ toString start ++ "_" ++ toString i, st.known.map (·.1) ++ st.hides, results, by simp, fun i e he => ?_, ?_, fun s hs => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
      · obtain ⟨p, hp, k1, k2⟩ := holders_all hh i e he
        obtain ⟨it, hi, e1, e2⟩ := hown p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))))
        rw [Nat.zero_add] at k1
        exact ⟨_, by simp [(List.getElem?_eq_some_iff.1 he).1], it, hi, e1.trans k1, e2.trans k2⟩
      · refine mapV_same (fun a b hab => ?_) hr
        split at hab
        · rename_i hv; cases hab; rw [hv]
        · cases hab
      · obtain ⟨p, hp, e⟩ := mapV_to hq s hs
        obtain ⟨q, a, rfl⟩ := map_ok.1 e
        obtain ⟨it, hi, e1, e2⟩ := hown _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))))
        exact ⟨q, a, it, hi, e1, e2⟩
      · obtain ⟨name, q, a, b, temp, ps, k, hs⟩ := writtenPieces_all hw x hx
        exact ⟨name, q, a, b, temp, ps, k, fun p hp => hown p (List.mem_append_right _ (hs hp))⟩
      · obtain ⟨p, hp, e⟩ := mapV_to hsets x hx
        obtain ⟨q, a, rfl⟩ := map_ok.1 e
        obtain ⟨it, hi, e1, e2⟩ := hown _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))
        exact ⟨q, a, it, hi, e1, e2⟩
      · obtain ⟨it, hi, e1, -⟩ := hown _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
        exact ⟨it, hi, e1⟩

/-- 意味: スクリプトから切り出したもののうち、
* スクリプトの作らない手続きの呼び出しのどれについても、書き直す規則（`effectPieces`）がその呼び出しから作った文の全部 `c.items …` が、順に、文の並びの中に続いてある。
  それは、その手続きの代わりに、書かれた引数 `es` で、宣言された効果を置いたもので、結果は、同じ場所の引数に書かれた変数に入る（`Declares`）
* `EXECUTE IMMEDIATE` のどれについても、文の並びの中の続いた一部 `own` が、その代わりのものである。`own` は、実行する文字列の式 `e` が、計算した文字列 `t` と同じであることを確かめる ASSERT に始まり、
  残りは `t` から書いた文（`textPieces`）である。そうでなければ、`e` が NULL でないことを確かめる ASSERT に始まり、書かれた文 `whole` の宣言された効果を、
  書き直す規則（`effectPieces`）が作った順に、その全部だけ置いたものが続く。その引数は、`e` と、USING の値である -/
def EffectsDeclared (served : List Served) (w : JobTexts) (sql : String) (m : Msg) (its : List Script.Item) : Prop :=
  ∃ p ops cuts, Script.Made served w sql m its p ops cuts ∧ ∀ c ∈ cuts,
    (∀ name args start, c.duty = .plain (.outside name args start) → ∃ es st y shown place, mapV (spanText sql) args = .ok es ∧
        effectPieces served st "CALL" name es (fun i => (es[i]?).bind variableOf) none start = .ok y ∧ c.items shown place y.1 y.2.1 <:+: its ∧
        Declares served (c.items shown place y.1 y.2.1) "CALL" name es (fun i => (es[i]?).bind variableOf) none) ∧
      ∀ x, c.duty = .plain (.execute x) → ∃ e first rest, spanText sql x.text = .ok e ∧ first :: rest <:+: its ∧ first.kind = .statement false ∧
        ((∃ t st y shown place, textPieces sql st c.gate x e t = .ok y ∧ first :: rest = c.items shown place y.1 y.2.1 ∧ first.sql = "ASSERT (" ++ e ++ ") = " ++ Dynamic.literal t ++ guessed) ∨
          ∃ whole, c.Reads sql whole ∧ first.sql = "ASSERT (" ++ e ++ ") IS NOT NULL" ∧ ∃ es st y shown place, mapV (fun u => spanText sql u.1) x.values = .ok es ∧
            effectPieces served st "EXECUTE IMMEDIATE" whole (e :: es) (x.into[·]?) (some x.into) x.start = .ok y ∧
            first :: rest = c.items shown place ⟨.statement false, "ASSERT (" ++ e ++ ") IS NOT NULL", st.hides⟩ y.2.1 ∧ Declares served rest "EXECUTE IMMEDIATE" whole (e :: es) (x.into[·]?) (some x.into))

theorem textPieces_asserts {sql : String} {st : Cutting} {gate : Option Nat} {x : Execute} {e t : String} {y} (h : textPieces sql st gate x e t = .ok y) :
    y.1.kind = .statement false ∧ y.1.sql = "ASSERT (" ++ e ++ ") = " ++ Dynamic.literal t ++ guessed := by
  unfold textPieces at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    split at h
    · cases h
    · repeat' split at h
      all_goals
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h
        exact ⟨rfl, rfl⟩

theorem items_effects {served : List Served} {w : JobTexts} {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items served w sql m = .ok its) :
    EffectsDeclared served w sql m its := by
  obtain ⟨p, ops, cuts, hm⟩ := items_made h
  obtain ⟨undone, hu, hi⟩ := hm.items
  have hp := cutItems_pieces (List.suffix_refl _) hi
  have same : ∀ {c : Cut} {place} {ps : List Piece}, ∀ p ∈ ps, ∃ it ∈ ps.map (c.itemFor "" place), it.kind = p.kind ∧ it.sql = p.sql :=
    fun p hp => ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl⟩
  refine ⟨p, ops, cuts, hm, fun c hc => ⟨fun name args start hd => ?_, fun x hd => ?_⟩⟩
  · obtain ⟨whole, st, y, shown, place, -, h1, h2⟩ := hp c (undoneTransactions_keep hu c hc (by simp [Cut.begins?, hd])) (by simp [Cut.closes, hd])
    unfold Cut.pieces at h1
    obtain ⟨_, -, h1⟩ := bind_ok.1 h1
    simp only [hd] at h1
    obtain ⟨es, hes, h1⟩ := bind_ok.1 h1
    exact ⟨es, st, y, shown, place, hes, h1, h2, effectPieces_declared h1 fun p hp => let ⟨it, hi, e⟩ := same p hp; ⟨it, List.mem_cons_of_mem _ hi, e⟩⟩
  · obtain ⟨whole, st, y, shown, place, hr, h1, h2⟩ := hp c (undoneTransactions_keep hu c hc (by simp [Cut.begins?, hd])) (by simp [Cut.closes, hd])
    unfold Cut.pieces at h1
    obtain ⟨_, -, h1⟩ := bind_ok.1 h1
    simp only [hd] at h1
    obtain ⟨e, he, h1⟩ := bind_ok.1 h1
    split at h1
    · rename_i t _
      split at h1
      · cases h1
      · obtain ⟨z, h3, h5⟩ := bind_ok.1 h1
        split at h5
        · cases h5
        cases h5
        obtain ⟨k1, k2⟩ := textPieces_asserts h3
        exact ⟨e, _, _, he, h2, k1, .inl ⟨t, _, z, _, _, h3, rfl, k2⟩⟩
    · split at h1
      · cases h1
      obtain ⟨es, hes, h1⟩ := bind_ok.1 h1
      obtain ⟨z, h3, h1⟩ := bind_ok.1 h1
      cases h1
      exact ⟨e, _, _, he, h2, rfl, .inr ⟨whole, hr, rfl, es, st, z, shown, place, hes, h3, rfl, effectPieces_declared h3 same⟩⟩

end Flowtract.GoogleSql.Tree
