import Flowtract.GoogleSql.Tree.Script.VariablesScript
import Flowtract.GoogleSql.Tree.Script.Read
import Flowtract.GoogleSql.Tree.Script.ReferenceAlter
import Flowtract.GoogleSql.Tree.Script.Asks
import Flowtract.GoogleSql.Tree.Mentions

/-!
# Flowtract.GoogleSql.Tree.Script.Reference — the meaning of a script as it is written

`Code` is a script as its author wrote it, `Code.Run` what it may do. Nothing here knows how Flowtract rewrites a script: no flags for conditions, no rounds that are
counted beforehand, no body of a procedure in the place of its CALL, no guess of a computed text. The files that rewrite are compared with this one; this one is compared
with the documentation only. A statement on tables has the meaning of `Step.Ev`, an expression that of `Expr.Ev`: those are about one statement and are the same everywhere.

**The rule of this file**: a run that BigQuery can make must be permitted. Where its pages do not say what happens, the definitions permit every behaviour in question.

**Sources**, all below docs.cloud.google.com/bigquery/docs (read in December 2026): [PL] reference/standard-sql/procedural-language. [TX] transactions. [DDL]
reference/standard-sql/data-definition-language. [DT] reference/standard-sql/data-types. [CR] reference/standard-sql/conversion_rules. [SV] reference/system-variables. [DBG]
reference/standard-sql/debugging-statements. [FN] the pages of the date, time and timestamp functions below reference/standard-sql. [EX] is the public script executor (googlesql/scripting/script_executor_impl.cc, control_flow_graph.cc); it is used only where it is named, and only for something
the pages do not contradict.

| Form | Rule | Ground |
|---|---|---|
| sequence | the next statement runs only if the one before ended normally | [PL] |
| DECLARE | DEFAULT, otherwise NULL; a name of this block or a containing one cannot be declared again | [PL] DECLARE |
| an assigned value | it is coerced to the type of the variable (`Coercion`), and the length, precision and scale of a parameterized type are enforced (`fitted`) | [PL] DECLARE; [CR] Coercion; [DT] Parameterized data types |
| SET | one value, or several "at the same time": all values are computed before any is assigned | [PL] SET |
| IF, ELSEIF, CASE | the first list whose condition is TRUE; FALSE and NULL are not | [PL] IF, CASE |
| CASE x | x is evaluated once (`hold`) | [PL] CASE search_expression |
| LOOP, WHILE, REPEAT | WHILE tests before every round, REPEAT behind it | [PL] |
| FOR | the query is evaluated once at the start; the variable is a STRUCT of the columns and lives in the body | [PL] FOR...IN |
| BREAK, CONTINUE | leave the loop; go on with the next round | [PL] |
| BEGIN...END | the variables end with the block | [PL] BEGIN |
| EXCEPTION | the rest of the block is passed over, and the handler runs without the variables of the block | [PL] BEGIN...EXCEPTION |
| RAISE | always fails | [PL] RAISE |
| RETURN | stops the execution of the script | [PL] RETURN |
| a call of a temporary function | the outcomes of its body on the values of the arguments; besides, a subquery or an external call in the body may fail although its place is not reached, as one in the statement itself may, also through functions that call functions (`Meaning.define`, `Meaning.inside`) | observed on 2026-12-28: `IF(k = 0, 0, f(k))` over an array with the row k = 0 failed with the error of a subquery in the body of f, directly and through a second function, and gave 0 over a temporary table |
| CREATE FUNCTION, CREATE PROCEDURE | an existing name fails, is replaced (OR REPLACE) or is kept (IF NOT EXISTS); BigQuery checks the body and may refuse it (`Made`, `World.refuses`) | [DDL]; observed on 2026-12-28 |
| GRANT, REVOKE, SET OPTIONS and the forms of ALTER that change neither rows nor columns | fail or do nothing; in a transaction they may always fail (`Code.passed`). **One exception is not said here**: SET OPTIONS with a time after which partitions or the table go away changes no row at once, but rows can be missing later. The premise for such a statement says so (`fadeNote`), and no run here loses a row by it | [DDL]; [DCL] |
| CALL | the body sees its parameters and not the variables of the caller; OUT and INOUT are written when it ends without an error; no variable twice as OUT or INOUT; a variable whose type is not that of its parameter may be refused before the body runs (`Unmatched`); at most 50 frames | [PL] CALL; [DDL] CREATE PROCEDURE; observed on 2026-12-28 |
| EXECUTE IMMEDIATE | the text sees the values of USING and no variable; INTO: no row NULL, one row its values, more an error | [PL] EXECUTE IMMEDIATE |
| transactions | ROLLBACK, and an end without COMMIT, bring the tables back; COMMIT and ROLLBACK without BEGIN fail; they are not nested; DDL on what is permanent fails | [PL]; [TX]; that temporary tables come back too was observed on 2026-12-28 |
| SET @@time_zone | the default zone of the statements behind it, also behind an EXECUTE IMMEDIATE whose text sets it ("If @@time_zone has been set earlier in the multi-statement query, the chosen time zone will apply to all date/time expressions"); it has to be the name of a zone | [SV]; observed on 2026-12-28 |
| ALTER TABLE that adds, drops, renames or converts columns | `Altered` in ReferenceAlter.lean, with its own table of rules | [DDL] |
| ASSERT | FALSE and NULL fail | [DBG]; `Command.Ev` |

**Where the pages are silent**, each of these is permitted by a definition:
* The order of the rows of FOR, unless the query fixes it ([PL]: "isn't defined, unless").
* A conversion of which [CR] does not say whether it is a coercion, STRUCT and ARRAY among them: the converted value or an error (`Coercion.open`).
* An array with a NULL element in a variable: it is kept or an error. A NULL array: it stays NULL or becomes empty (`Stored`).
* How often the DEFAULT of `DECLARE a, b` is computed: each variable may have a value and a time of its own, the times in the order of the names.
* SET of several variables from a NULL STRUCT: NULL for each, or an error (`World.Fields`).
* When the argument of a SQL function of the script is computed: once, before the body, whose every use of the parameter has that one value. This is the choice of the model alone; no other reading is permitted beside it.
* What variables hold after an assignment that failed (`Touched`); only a handler could see it.
* The name of a FOR variable is visible already: an error, or the new one hides the old one.
* CONTINUE in REPEAT: the condition is tested first, or not.
* RETURN in a procedure: it ends the procedure, or the whole script (`World.Returns`).
* The limit of a variable that is given for OUT or INOUT: it is enforced or not (`Outs`).
* `@@time_zone` in a procedure and behind it, and whether a temporary function made in a procedure or a computed text is there behind it (`World.Calls`, `Memory.back`).
* A transaction that is open when the procedure ends in which it began: it stays open, is rolled back, or the CALL fails (`World.Returns`).
* What ROLLBACK does to variables, those of the callers included, to temporary functions and to `@@time_zone`: what they are now, or what they were at BEGIN (`RolledBack`).
* DROP in a transaction of a table that is named with a dataset, which may be `_SESSION`: it runs or fails (`Command.barred`).
* A temporary function with OR REPLACE or IF NOT EXISTS: as written, or an error.
* **What BigQuery checks of the body of a function or a procedure when it is created is not modelled**: which names it looks up, and what `strict_mode` changes. So such a statement may fail, whatever the body is (`Made`),
  and which ones do is a part of the surroundings (`World.refuses`).
  Only a new temporary function whose body names no table and calls no function but built-in ones and those the script has made (`Asks.known`) does not: its body was read as an expression, and there is nothing
  outside it to look up.
* A type that is not that of the parameter, for OUT and INOUT: the CALL fails before the body, or when it ends; where the type is coerced, it may succeed (`World.Calls`, `Outs`).
* What external processing gives a variable: its length and precision are enforced or not, and a NULL array stays NULL or becomes empty (`Held`). Whether it may run in a transaction: it runs or fails.
* EXECUTE IMMEDIATE of NULL: an error, or nothing is run. INTO with one variable twice: an error, or the last value stays. EXECUTE IMMEDIATE in the last permitted frame: it may fail.
* The time of a statement, but not before the time of a statement that ran before it: the clock does not go back. This is the premise about the clock that the goals have (`Core.MomentsFit.ordered`), and the
  only one here; that a run takes place between 2000 and 2100 (`Core.MomentsFit.inService`) is not said here. A transaction has one time of its beginning.
* What external processing did before it failed, within what its contract names.

**Runs that do not end.** `Code.Run n` follows a script for `n` rounds, calls and computed texts deep; what is still running then has the outcome `going`. `Code.Ends` is a run
that ends.

**What has no meaning here** has the outcome `unknown`: an expression or statement whose meaning permits no outcome (a column that does not exist), a CALL of a procedure the script did
not make, a computed text for which there is no form. It is neither success nor failure, and no handler catches it. Every choice — the time, a value, a content, the order of rows — is made first, and
`unknown` is permitted if there is **one** choice after which nothing is permitted (`told`, `World.During`), also where another choice has an outcome. A statement about all runs therefore has to show an outcome for each of
them. **This ends at a single expression**: inside `Expr.Ev`, `Stmt.Ev` and `Step.Ev`, a value of a part for which the rest has no outcome is still dropped silently beside one for which it has. What is proved
about the reading of a script has to show there, too, that every value of the parts leads to an outcome. For an expression and a query the condition is stated and suffices: `Expr.Meets (.answered M T)` for the functions and tables, `Expr.Fits`
and `Scan.Fits` for all other parts (`Expr.outcome`, `Stmt.outcome`), and `define_answered` for calls of functions of the script. For INSERT, UPDATE, DELETE and MERGE it is proved of their queries and expressions only, not of the statement.

**Left out**, because the reader refuses it or it belongs to the environment: labels; `@@row_count`, `@@error`, `@@script` and the other system variables that a script reads or sets (`@@dataset_id`,
`@@dataset_project_id`, `@@location`, `@@max_staleness_override`, `@@query_label` among them) other than `@@time_zone`; RAISE without a text is a failure like any other, because the kind of an error is not kept; DROP FUNCTION and DROP PROCEDURE;
which definition the body of an older function calls after OR REPLACE of the function it names (`Memory.meaning`); bodies of stored procedures and functions
(`unknown`, or the meaning of the function in `World.meaning`); sessions, so that every script starts anew; the size limits of variables and the nesting limit of blocks; quota, rights, cancellation and conflicts with other transactions.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

/-! ## Scripts as they are written -/

/-- 意味: 手続きの引数の宣言。`type` が「なし」なら ANY TYPE。`reads` は値を受け取ること（IN と INOUT）、`gives` は値を返すこと（OUT と INOUT）。 -/
structure Param where
  name : String
  type : Option Ty
  reads : Bool
  gives : Bool

/-- 意味: CALL の引数。値の式か、値を返す引数に渡す変数。 -/
inductive Argument where
  | value (e : Expr)
  | variable (name : String)

/-- The order of the rounds "isn't defined, unless the table expression has a top-level ORDER BY clause or UNNEST array operator" ([PL] FOR...IN). Which order an `UNNEST` gives, no page says: the pages on the query syntax and on arrays
say that `UNNEST` destroys the order of the elements, and that `WITH OFFSET` with ORDER BY restores it. So every order is permitted for `SELECT … FROM UNNEST(e)`, as for any query without ORDER BY.

意味: FOR の行。問い合わせの結果。`sorted` のとき（一番外側に ORDER BY があるとき）だけ順序が決まる。ORDER BY の無い `UNNEST` では、公式文書が順序を述べないので、どの順も許す。 -/
inductive Rows where
  | query (q : Stmt) (sorted : Bool)

/-- **A script as it is written.** A name of a variable is the written name in small letters (names do not depend on the case, [PL] DECLARE). An expression reads a variable by
this name (`Fn.variable?`).

意味: 書かれたままのスクリプト。

* `tables` — テーブルについての文 1 つ（問い合わせ、DML、DDL、ASSERT）。1 つの文が複数の働きを持つときは、その並び
* `function` — 関数を作る文。`temp` は、一時的なもの。`mode` は、OR REPLACE、IF NOT EXISTS の別。`temp` でない関数の名前は、データセットの名前を含む
* `declare` — `type` は書かれた型で、無ければ値の型になる。`limit` は、型に書かれた長さ、桁数の制限。無ければ `keep`。値を別の型に変えるもの（`IsLimit` でないもの）は、制限ではなく、意味を定めない
* `set`、`fields` — `SET x = e` と `SET (x, y) = e`
* `ifs` — ELSEIF と、値の無い CASE は、`no` の中の `ifs` になる
* `hold` — `CASE x`。`x` の値を 1 度だけ計算し、`body` の間、名前 `name` で読めるようにする
* `block`、`guarded` — `BEGIN … END` と、`EXCEPTION WHEN ERROR THEN` のあるもの
* `whilst`、`repeats`、`loop`、`each` — WHILE、REPEAT、LOOP、FOR
* `leave`、`next`、`return` — BREAK、CONTINUE、RETURN
* `procedure`、`call` — 手続きを作る文と、呼び出す文
* `execute` — `EXECUTE IMMEDIATE text INTO into USING values`。値には、文字列を読んだ文がそれを読む名前（`usingVars`）を付ける
* `outside` — スクリプトの外の処理。`text` は、`EXECUTE IMMEDIATE` なら、その文字列の式。CALL では、無い。`tables` と `vars` は、契約が、書くと述べるテーブルと変数
* `start`、`commit`、`rollback` — トランザクション
* `zone` — `SET @@time_zone = e`
* `alter` — 列を加えるか、消すか、名前か型を変える `ALTER TABLE`。`before` は、文の前の列
* `passed` — 行も列もすぐには変えない文（GRANT、`SET OPTIONS` など）。`what` は、文の言うこと、`name` は、その対象。期限を付ける `SET OPTIONS` の後に、行が後から消えることは、ここには無い -/
inductive Code where
  | skip
  | seq (p q : Code)
  | tables (cs : List Command)
  | function (name : String) (mode : CreateMode) (temp : Bool) (d : FunDef)
  | declare (names : List String) (type : Option Ty) (limit : Core.Conv) (value : Option Expr)
  | set (name : String) (e : Expr)
  | fields (names : List String) (e : Expr)
  | ifs (c : Expr) (yes no : Code)
  | hold (name : String) (e : Expr) (body : Code)
  | raise (message : Option Expr)
  | block (body : Code)
  | guarded (body handler : Code)
  | whilst (c : Expr) (body : Code)
  | repeats (body : Code) (c : Expr)
  | loop (body : Code)
  | each (name : String) (rows : Rows) (body : Code)
  | leave
  | next
  | return
  | procedure (name : String) (mode : CreateMode) (params : List Param) (body : Code)
  | call (name : String) (args : List Argument)
  | execute (text : Expr) (into : List String) (values : List (String × Expr))
  | outside (name : String) (text : Option Expr) (args : List Expr) (tables vars : List String)
  | start
  | commit
  | rollback
  | zone (e : Expr)
  | alter (name : String) (before : List HeldColumn) (actions : List Alteration)
  | passed (what name : String)

/-- **A statement as it is written**, not one the reader makes. `Command` serves both, so that a `Code` could hold what no script says: a statement under a flag, an assignment to variables that are kept as tables,
and a query whose rows belong to the next statement. A claim about scripts as they are written takes `Code.Written` as a premise.

意味: 文が、書かれたままのものであること。条件の印の付いたもの、テーブルとして持つ変数への代入、次の文の一部は、読み取りが作るもので、当たらない。 -/
def _root_.Flowtract.GoogleSql.Tree.Command.Written : Command → Prop
  | .dml .. | .create .. | .empty .. | .drop .. | .assert _ => True
  | .query beside _ => beside = false
  | .set .. | .gated .. => False

/-- 意味: スクリプトの、テーブルについての文が、手続きの本体の中のものも、どれも、書かれたままのものであること。 -/
def Code.Written : Code → Prop
  | .tables cs => ∀ c ∈ cs, c.Written
  | .seq p q | .ifs _ p q | .guarded p q => p.Written ∧ q.Written
  | .hold _ _ p | .block p | .whilst _ p | .repeats p _ | .loop p | .each _ _ p | .procedure _ _ _ p => p.Written
  | .skip | .function .. | .declare .. | .set .. | .fields .. | .raise _ | .leave | .next | .return | .call .. | .execute .. | .outside .. | .start | .commit | .rollback | .zone _ | .alter .. | .passed .. => True

/-! ## The state of a run -/

/-- 意味: 変数 1 つ。`limit` は、宣言した型に書かれた長さ、桁数の制限。 -/
structure Var where
  name : String
  type : Ty
  limit : Core.Conv := .keep
  value : Value

/-- 意味: 手続き。 -/
structure Procedure where
  params : List Param
  body : Code

/-- 意味: トランザクションの始まりのもの。`vars` は、そのときの変数で、呼び出した側のものも含む。`time` は、始まった時刻の番号（`Memory.now`）。 -/
structure Saved where
  tables : State
  vars : List Var
  funs : List (String × FunDef)
  zone : Value
  time : Nat

/-- 意味: 実行の途中の状態。`tables` は、スクリプトが書いたテーブル。`vars` は、見える変数で、新しいものが先。`callers` は、呼び出した側の、ここからは見えない変数で、近いものが先。`funs` と
`procs` は、作った関数と手続き。`zone` は、既定の時間帯で、設定していなければ「なし」。`saved` は、開いているトランザクション。`depth` は、呼び出しの深さ。`now` は、最も後に始まった文の、時刻の番号。
番号の大きい時刻は、小さい時刻より早くない。 -/
structure Memory where
  tables : State := []
  vars : List Var := []
  callers : List (List Var) := []
  funs : List (String × FunDef) := []
  procs : List (String × Procedure) := []
  zone : Value := none
  saved : Option Saved := none
  depth : Nat := 0
  now : Nat := 0

/-- 意味: 次の文が、時刻 `s` に始まる状態。 -/
def Memory.at (m : Memory) (s : Nat) : Memory := { m with now := s }

/-- 意味: 見える変数のうち、名前が `n` のもの。 -/
def Memory.var? (m : Memory) (n : String) : Option Var := m.vars.find? (·.name = n)

/-- 意味: 式が読む、変数の値と関数の定義。 -/
def Memory.values (m : Memory) : Values := ⟨fun n => (m.var? n).map fun v => (v.type, v.value), m.funs⟩

/-- **A function of the script may call others of the script.** The pages do not say which definition a body calls when the function it names is replaced later (OR REPLACE): that case is left out.

意味: 状態 `m` での、変数と、スクリプトが作った関数を含む、関数の意味。作った関数の本体の中の、ほかの作った関数の呼び出しも、その定義の意味を持つ。 -/
def Memory.meaning (m : Memory) (M : Meaning) : Meaning := (M.define m.funs).reading m.values

/-- 意味: 名前 `n` の変数のうち、一番新しいものの値を `v` にした並び。 -/
def assign (n : String) (v : Value) : List Var → List Var
  | [] => []
  | x :: xs => if x.name = n then { x with value := v } :: xs else x :: assign n v xs

/-- 意味: 変数の値を、並びの順に入れた状態。 -/
def Memory.put (m : Memory) (l : List (String × Value)) : Memory := { m with vars := l.foldl (fun vs x => assign x.1 x.2 vs) m.vars }

/-- 意味: ブロックに入ったとき変数が `k` 個だった状態に戻すこと。後から宣言した変数が終わる。 -/
def Memory.within (k : Nat) (m : Memory) : Memory := { m with vars := m.vars.drop (m.vars.length - k) }

/-- 意味: `m'` が `m` から、`ns` の名前の変数の値だけで違いうること。 -/
def Touched (ns : List String) (m m' : Memory) : Prop :=
  ∃ vs, m' = { m with vars := vs } ∧ Each (fun a b => b.name = a.name ∧ b.type = a.type ∧ b.limit = a.limit ∧ (a.name ∉ ns → b.value = a.value)) m.vars vs

/-- 意味: 実行の終わり方。

* `on` — 普通に終わり、次の文に続く
* `failed` — エラー
* `returned`、`broke`、`again` — RETURN、BREAK、CONTINUE に行き着いた
* `unknown` — 式か文の意味が、どの結果も許さない
* `going` — 見た範囲では、まだ終わっていない -/
inductive Outcome where
  | on (m : Memory)
  | failed (m : Memory)
  | returned (m : Memory)
  | broke (m : Memory)
  | again (m : Memory)
  | unknown
  | going

/-- 意味: 終わり方はそのままで、状態を `f` で変えたもの。 -/
def Outcome.map (f : Memory → Memory) : Outcome → Outcome
  | .on m => .on (f m)
  | .failed m => .failed (f m)
  | .returned m => .returned (f m)
  | .broke m => .broke (f m)
  | .again m => .again (f m)
  | .unknown => .unknown
  | .going => .going

/-- 意味: 普通に終わったのではないこと。 -/
def Outcome.stops : Outcome → Prop
  | .on _ => False
  | _ => True

/-- 意味: 繰り返しも抜ける終わり方であること。 -/
def Outcome.escapes : Outcome → Prop
  | .on _ | .broke _ | .again _ => False
  | _ => True

/-- 意味: 失敗でも、普通の終わりでもなく、BREAK や CONTINUE が手続きや文字列の外へ出ることも無い、呼び出しの途中の終わり方。 -/
def Outcome.open : Outcome → Prop
  | .unknown | .going => True
  | _ => False

/-! ## The world around a script -/

/-- 意味: 計算した文字列を、文として読んだもの。

* `query` — 結果の列を持つ問い合わせ
* `other` — ほかの文
* `refused` — BigQuery が、文として受け付けない
* `unknown` — 何の文か、ここでは分からない -/
inductive Read where
  | query (q : Stmt)
  | other (p : Code)
  | refused
  | unknown

/-- **Statements on which something outside the script has a say.** What the script itself decides, such as a name that it has made before, stands in the rules (`Made`).

意味: 成功するかどうかを、スクリプトの外のことも決める文。

* `function`、`procedure` — 関数か手続きを作ること。BigQuery は、作るときに本体を調べる
* `altered` — 列を変える文
* `passed` — 行も列も変えない文 -/
inductive Judged where
  | function (name : String) (d : FunDef)
  | procedure (name : String) (p : Procedure)
  | altered (name : String) (actions : List Alteration)
  | passed (what name : String)

/-- 意味: スクリプトの周り。

* `there` — テーブルが前からあるか（分からなければ「なし」）
* `before` — スクリプトがテーブルを `State` のように書いた時点での、前からあるテーブルとビューの内容。前からあるビューは、スクリプトが書いたテーブルを読むことがあるので、書いたものによって変わりうる
* `meaning` — 関数の意味。トランザクションの始まりの時刻、文の始まりの時刻、既定の時間帯で決まる。時刻は番号で表し、番号の大きい時刻は、小さい時刻より早くない
* `isZone` — 時間帯の名前であること
* `read` — 計算した文字列を、BigQuery が、そのときの状態で何の文として読むか
* `outside` — 外の処理が、引数の値と、始まる前のテーブルの内容から、してよいこと。テーブルごとの新しい内容（消すなら「なし」）と変数ごとの値か、失敗
* `refuses` — BigQuery が、その状態で、その文を断るかもしれないこと。権限や、本体の検査のように、スクリプトの外で決まること
* `gone` — その時刻に、テーブルのその行が、期限によって消えていてよいこと -/
structure World where
  there : String → Option Bool
  before : State → Meaning → Tables
  meaning : (transaction statement : Nat) → Value → Meaning
  isZone : Value → Prop
  read : Memory → String → Read
  outside : String → List Value → Tables → Except Err (List (Option (List (List Value))) × List Value) → Prop
  refuses : Memory → Judged → Prop
  gone : Nat → String → List Value → Prop

/-- 意味: 計算した文字列も、書かれたままの文として読むこと。`Code.Written` とともに、`EXECUTE IMMEDIATE` のあるスクリプトの前提になる。 -/
def World.Written (W : World) : Prop := ∀ m s p, W.read m s = .other p → p.Written

variable (W : World)

/-- Outside a transaction every statement is one of its own, and all functions of the current time give its start ([FN] CURRENT_TIMESTAMP, CURRENT_DATE, CURRENT_DATETIME, CURRENT_TIME).

意味: 時刻 `m.now` に始まる文の、関数の意味。トランザクションの中では、始まりの時刻は 1 つに決まっている。外では、文の始まりの時刻である。 -/
def World.At (m : Memory) (M : Meaning) : Prop := M = W.meaning (m.saved.elim m.now (·.time)) m.now m.zone

/-- 意味: 状態 `m` で、式 `e` に許される結果。 -/
def World.Eval (M : Meaning) (m : Memory) (e : Expr) (r : Except Err Value) : Prop :=
  Expr.Ev (m.meaning M) (.mk (m.tables.tables (W.before m.tables M)) []) .empty .empty e r

/-- 意味: 状態 `m` で、問い合わせ `q` に許される結果。 -/
def World.Query (M : Meaning) (m : Memory) (q : Stmt) (r : Except Err (List (List Value))) : Prop :=
  Stmt.Ev (m.meaning M) (m.tables.tables (W.before m.tables M)) q r

/-! ### Choices, and choices without an outcome -/

/-- **What is permitted, or that nothing is.**

意味: `R` が許すもののどれか。`R` が何も許さなければ「なし」。 -/
def told {β : Type} (R : β → Prop) : Option β → Prop
  | some b => R b
  | none => ¬ ∃ b, R b

/-- 意味: 値かエラーで、許されるもの。「なし」は、意味がどの結果も許さない選び方があること。 -/
abbrev Answer (α : Type) := Option (Except Err α) → Prop

/-- 意味: `R` の値のそれぞれについて `F` を続けたもの。エラーと「なし」は、そのまま。 -/
def Answer.next {α β : Type} (R : Answer α) (F : α → Answer β) (r : Option (Except Err β)) : Prop := ∃ x, R x ∧ match x with
  | some (.ok v) => F v r
  | some (.error e) => r = some (.error e)
  | none => r = none

/-- 意味: 並びのそれぞれについて許されるものを 1 つずつ選んだ結果。どれも値なら、値の並び。どれかがエラーなら、そのエラー。どれかが「なし」なら「なし」。 -/
def All {α β : Type} (R : α → Answer β) (l : List α) (r : Option (Except Err (List β))) : Prop := ∃ xs, Each R l xs ∧
  ((∃ vs, xs = vs.map (fun v => some (.ok v)) ∧ r = some (.ok vs)) ∨ (∃ e, some (.error e) ∈ xs ∧ r = some (.error e)) ∨ (none ∈ xs ∧ r = none))

/-- 意味: 許されるものが決まれば、続きは `Q`。「なし」なら `unknown`。 -/
def answered {β : Type} (R : Option β → Prop) (Q : β → Outcome → Prop) (o : Outcome) : Prop := (∃ b, R (some b) ∧ Q b o) ∨ (R none ∧ o = .unknown)

/-! ### Rows that disappear by their age

A partition whose expiration has passed is deleted "after a delay" ([DDL] `partition_expiration_days`; the page on managing partitioned tables), so a row of a table can disappear at any moment, also between two
statements and between a condition and the statements below it. What a table loses stays lost.

**Not between the statements of an open transaction.** [TX] says that a transaction ensures "data integrity through snapshot isolation": its statements find the tables as they were when it began, with what the
transaction wrote itself. That this holds of a partition that expires meanwhile, too, is what the word says, but no page names the case; `transactionNote` has it for confirmation. The rows can be gone when the
transaction begins (`World.Started`) and as soon as it has ended. -/

/-- 意味: 行の並びから、`gone` に当たる行のいくつかが消えて、残りが順のとおりに残ること。 -/
inductive Thinned (gone : List Value → Prop) : List (List Value) → List (List Value) → Prop
  | nil : Thinned gone [] []
  | keep {r l l'} : Thinned gone l l' → Thinned gone (r :: l) (r :: l')
  | lose {r l l'} : gone r → Thinned gone l l' → Thinned gone (r :: l) l'

/-- 意味: 時刻 `k` までのどこかで、テーブル `n` の行 `r` が、期限によって消えていてよいこと。 -/
def World.Gone (k : Nat) (n : String) (r : List Value) : Prop := ∃ j, j ≤ k ∧ W.gone j n r

/-- 意味: テーブルの内容 `a` が、時刻 `k` に `b` になっていてよいこと。在るか無いかは変わらない。 -/
def World.Aged (k : Nat) (a b : String × Option (List (List Value))) : Prop := a = b ∨ ∃ l l', a.2 = some l ∧ b = (a.1, some l') ∧ Thinned (W.Gone k a.1) l l'

/-- 意味: 状態 `m` から時間がたって、`m'` になること。時刻は後戻りせず、期限によって消えてよい行のいくつかが消える。
開いているトランザクションの中では、消えない（[TX] の snapshot isolation から）。ほかは変わらない。 -/
def World.Ages (m m' : Memory) : Prop := ∃ s T, m.now ≤ s ∧ Each (W.Aged s) m.tables T ∧ (m.saved.isSome = true → T = m.tables) ∧ m' = { m with tables := T, now := s }

/-- **The time is chosen first**, before it is asked whether anything is permitted at that time.

**No statement starts before the one before it.** This is the premise of the goals about the clock (`Core.MomentsFit.ordered`), for the statements of one script, and no more than it: two statements may start at the same time.

**Rows can have disappeared by then** (`World.Ages`): before every statement, every condition and every value that is computed at a time of its own.

意味: 状態 `m` の次の文が、これまでに始まったどの文よりも早くない、ある時刻に始まるとして、その時刻の状態と、関数の意味について、`Q` であること。その時刻までに、期限によって消えてよい行のいくつかが消えていてもよい。 -/
def World.During (m : Memory) (Q : Memory → Meaning → Outcome → Prop) (o : Outcome) : Prop := ∃ m' M, W.Ages m m' ∧ W.At m' M ∧ Q m' M o

/-- 意味: `ms` が、状態 `m` から時間がたつにつれて順にとる状態の並びで、最後が `k` であること。空なら、`k` は `m`。 -/
def World.Passing : Memory → List Memory → Memory → Prop
  | m, [], k => k = m
  | m, s :: ss, k => W.Ages m s ∧ World.Passing s ss k

/-! ### Values that are put into variables -/

/-- 意味: ある型の値を、別の型の変数に入れるときの扱い。

* `same` — 値をそのまま入れる
* `cast` — 文書が、暗黙に変換すると述べる
* `never` — 文書が、暗黙に変換すると述べるものに入っていない。エラーになる
* `unlike` — `never` と同じだが、値が NULL なら入りうる。「同じ型の値」を求める所で使う
* `open` — 文書からは決まらない。変換した値と、エラーの、どちらも許す -/
inductive Coercion where
  | same | cast | never | unlike | open
  deriving DecidableEq, Repr

/-- [CR], the column "Coerce to".

意味: 暗黙に変換される型の組。 -/
def coercions : List (String × String) :=
  [("INT64", "NUMERIC"), ("INT64", "BIGNUMERIC"), ("INT64", "FLOAT64"), ("NUMERIC", "BIGNUMERIC"), ("NUMERIC", "FLOAT64"), ("BIGNUMERIC", "FLOAT64"), ("DATE", "DATETIME")]

/-- [CR] Literal coercion, and Query parameter coercion for STRING.

意味: 定数だけが、暗黙に変換される型の組。 -/
def literalCoercions : List (String × String) :=
  [("FLOAT64", "NUMERIC"), ("STRING", "DATE"), ("STRING", "DATETIME"), ("STRING", "TIME"), ("STRING", "TIMESTAMP")]

/-- 意味: 型 `t` の値を、型 `u` の変数に入れるときの扱い。STRUCT や ARRAY などを含む組は、文書からは決まらない。 -/
def coercion (t u : Ty) : Coercion := if t = u then .same else match t, u with
  | .simple a, .simple b => if (a, b) ∈ coercions then .cast else .never
  | _, _ => .open

/-- FLOAT64 literals coerce to BIGNUMERIC in the analyzer too; [CR] names NUMERIC only, so that pair is open for a literal.

意味: 定数の、型 `a` から型 `b` への扱い。 -/
def literalCoercion (a b : String) : Option Coercion :=
  if (a, b) ∈ literalCoercions then some .cast else if (a, b) = ("FLOAT64", "BIGNUMERIC") then some .open else none

/-- 意味: 式 `e` の値を、型 `u` の変数に入れるときの扱い。型を書かない NULL は、どの型の変数にも入る。定数だけの変換は、定数であると言い切れない式（型を書いた定数、定数だけからなる呼び出し、
`EXECUTE IMMEDIATE` の引数）では、決まらない。 -/
def _root_.Flowtract.GoogleSql.Tree.Expr.coercion (e : Expr) (u : Ty) : Coercion := match e, e.type, u with
  | .lit _ .null false _, _, _ => .same
  | .lit _ _ typed _, .simple a, .simple b => match literalCoercion a b with
    | some k => if typed then .open else k
    | none => Reference.coercion e.type u
  | .call f _ as, .simple a, .simple b =>
    let constant : Bool := match f.variable? with
      | some n => n.startsWith "@" || n.startsWith "?"
      | none => as.all fun | .lit .. => true | _ => false
    if constant && (literalCoercion a b).isSome then .open else Reference.coercion e.type u
  | _, _, _ => Reference.coercion e.type u

/-- [PL]: the values for INTO must be "of the same type", a variable for OUT or INOUT "must have the proper GoogleSQL type". Whether a type that is coerced counts is not said.

意味: 同じ型の値を求める所での扱い。 -/
def sameType (t u : Ty) : Coercion := match coercion t u with
  | .cast => .open
  | .never => .unlike
  | k => k

/-- 意味: STRUCT の値のフィールドを 1 つずつ変数に入れるときの扱い。フィールドの元の式は見えないので、変換しないとは言い切れない。 -/
def fieldCoercion (t u : Ty) : Coercion := match coercion t u with
  | .never => .open
  | k => k

/-- 意味: 型 `t` の値 `v` を、型 `u` にしたもの。`k` は、その扱い。 -/
def Coerced (M : Meaning) (k : Coercion) (t u : Ty) (v : Value) (r : Option (Except Err Value)) : Prop := match k with
  | .same => r = some (.ok v)
  | .cast => told (M.cast t u false v) r
  | .never => r = some (.error .argument)
  | .unlike => r = some (.error .argument) ∨ (v = none ∧ r = some (.ok none))
  | .open => told (M.cast t u false v) r ∨ r = some (.error .argument) ∨ ((v = none ∨ t.nameless = u.nameless) ∧ r = some (.ok v))

/-- **The limit of a parameterized type** ([DT]): a STRING or BYTES that is too long is an error, a NUMERIC or BIGNUMERIC is rounded to its scale and is an error where it has too many digits. NULL fits.

意味: 値 `v` に、変数の型に書かれた制限 `l` を当てはめた結果。 -/
def fitted (l : Core.Conv) (v : Value) : Except Err Value := Core.strict1 l.run [v]

/-- 意味: 変換 `l` が、長さと桁数の制限だけであること。型も、NULL の扱いも変えない。 -/
def IsLimit : Core.Conv → Bool
  | .keep | .limited .. | .empty => true
  | .elems c | .struct c => IsLimit c
  | .field _ c rest => IsLimit c && IsLimit rest
  | .toFloat | .by _ | .needed .. | .full _ => false

/-- 意味: 型 `u` の値 `v` を、テーブルに書き込むときと同じに扱った結果。NULL の配列は空の配列になり、NULL の要素のある配列はエラーになる。 -/
def writtenAs (u : Ty) (v : Value) : Except Err Value := match u.sql? with
  | none => .ok v
  | some s => match Core.Row.write [v] [s] with
    | some vs => .ok (vs.headD v)
    | none => .error .nullElement

/-- The pages say what becomes of a NULL array and of a NULL element in a result and in a table ([DT] "NULLs and the ARRAY type"), and not what a variable holds.

意味: 型 `u` の変数に入れた値 `v` が、変数の中でなっていてよいもの。そのままか、テーブルに書き込むときと同じか。 -/
def Stored (u : Ty) (v : Value) (r : Except Err Value) : Prop := r = .ok v ∨ r = writtenAs u v

/-- 意味: 値 `v` に制限 `l` を当てはめ、型 `u` の変数に入れたもの。 -/
def Kept (u : Ty) (l : Core.Conv) (v : Value) (r : Except Err Value) : Prop := match fitted l v with
  | .ok w => Stored u w r
  | .error e => r = .error e

/-- **The conversion of a value that is assigned.**

意味: 型 `t` の値 `v` を、型 `u`、制限 `l` の変数に入れるときの、許される値かエラー。先に型を変換し、次に制限を当てはめる。 -/
def Converts (M : Meaning) (k : Coercion) (t u : Ty) (l : Core.Conv) (v : Value) : Answer Value :=
  Answer.next (Coerced M k t u v) fun w r => ∃ x, Kept u l w x ∧ r = some x

/-- 意味: 式 `e` の値を、型 `u`、制限 `l` の変数に入れるときの、許される値かエラー。 -/
def World.Given (M : Meaning) (m : Memory) (u : Ty) (l : Core.Conv) (e : Expr) : Answer Value :=
  Answer.next (told (W.Eval M m e)) (Converts M (e.coercion u) e.type u l)

/-! ## Statements without other statements inside -/

/-- 意味: 書かれた文 1 つの、テーブルについての働きを順に行った結果。どれかが失敗すれば、文の全体が何も変えない。 -/
def World.Steps (M : Meaning) (m : Memory) : List Command → State → Answer State
  | [], st => fun r => r = some (.ok st)
  | c :: cs, st => Answer.next (told (Step.Ev (m.meaning M) W.there (W.before st M) st c)) fun t => World.Steps M m cs t

/-- [TX]: "Transactions can't use DDL statements that affect permanent entities"; CREATE TEMP TABLE, DROP TABLE of a temporary table and DML with TRUNCATE are supported.
A table name of one part is that of a temporary table: BigQuery refuses such a name for another table unless a default dataset is set, which no tool does and no statement of a script here can.

意味: 開いているトランザクションの中で、失敗する文であること。どちらとも分からない文では「なし」。`DROP TABLE` は、名前が 1 つの部分だけなら一時テーブルのもので、失敗しない。ほかの名前（`_SESSION.t` もありうる）では、決めない。 -/
def _root_.Flowtract.GoogleSql.Tree.Command.barred : Command → Option Bool
  | .create _ _ temp _ | .empty _ _ temp _ => some !temp
  | .drop n _ => if n.toList.contains '.' then none else some false
  | .gated _ c => c.barred
  | .dml .. | .set .. | .assert _ | .query .. => some false

/-- 意味: テーブルについての結果から、文の終わり方。 -/
def wrote (m : Memory) : Except Err State → Outcome
  | .ok st => .on { m with tables := st }
  | .error _ => .failed m

/-- Observed on 2026-12-28 with invented names: CREATE OR REPLACE PROCEDURE with a body that names a missing table fails at the CREATE, and a handler catches it. The check itself is not modelled.

意味: 関数か手続きを作る文の終わり方。`t` は、作った後の状態。`known` は、その名前のものがすでにあるか（分からなければ「なし」）。`checked` は、BigQuery が本体を調べて断るかもしれないこと。 -/
def Made (checked : Prop) (known : Option Bool) (mode : CreateMode) (m t : Memory) (o : Outcome) : Prop := (checked ∧ o = .failed m) ∨ match mode with
  | .new => (known ≠ some false ∧ o = .failed m) ∨ (known ≠ some true ∧ o = .on t)
  | .replace => o = .on t
  | .keep => (known ≠ some false ∧ o = .on m) ∨ (known ≠ some true ∧ o = .on t)

/-- 意味: 変数 `ns` に入れる値が `r` のときの、文の終わり方。失敗したとき `ns` の変数が何を持つかは、決めない。 -/
def Assigned (m : Memory) (ns : List String) : Except Err (List Value) → Outcome → Prop
  | .ok vs, o => o = .on (m.put (ns.zip vs))
  | .error _, o => ∃ t, Touched ns m t ∧ o = .failed t

/-- 意味: STRUCT の値 `v` の、`n` 個のフィールドの値。NULL の STRUCT では、どれも NULL。 -/
def fieldValues (n : Nat) (v : Value) : Option (List Value) := match v with
  | none => some (List.replicate n none)
  | some (.struct vs) => if vs.length = n then some vs else none
  | some _ => none

/-- 意味: STRUCT の型の、フィールドの型。 -/
def fieldTypes : Ty → List Ty
  | .struct fs => fs.map (·.2)
  | _ => []

/-- 意味: STRUCT の式 `e` の、フィールドごとの型と、変数の型ごとの扱い。`(x, y)` と書かれていれば、それぞれの式で決まる。 -/
def fieldKinds (e : Expr) : List (Ty × (Ty → Coercion)) := match e with
  | .makeStruct _ es => es.map fun a => (a.type, a.coercion)
  | _ => (fieldTypes e.type).map fun t => (t, fieldCoercion t)

/-- 意味: `ns` の名前の変数が、どれも見えて、`xs` であること。 -/
def Memory.found (m : Memory) (ns : List String) : Option (List Var) := ns.mapM m.var?

/-- 意味: 値 `vs` を、変数 `xs` に 1 つずつ入れるときの、許される値の並びかエラー。`ks` は、値ごとの型と扱い。 -/
def AllConvert (M : Meaning) (ks : List (Ty × (Ty → Coercion))) (vs : List Value) (xs : List Var) : Answer (List Value) :=
  All (fun (a : ((Ty × (Ty → Coercion)) × Value) × Var) => Converts M (a.1.1.2 a.2.type) a.1.1.1 a.2.type a.2.limit a.1.2) ((ks.zip vs).zip xs)

/-- 意味: `SET (x, y) = e` の、変数ごとの値かエラー。値は、どの変数にも入れないうちに、すべて計算する。NULL の STRUCT では、どれも NULL になるか、エラーになる。 -/
def World.Fields (M : Meaning) (m : Memory) (ns : List String) (e : Expr) : Answer (List Value) := Answer.next (told (W.Eval M m e)) fun v r =>
  (v = none ∧ r = some (.error .argument)) ∨ match fieldValues ns.length v, m.found ns with
    | some vs, some xs => AllConvert M (fieldKinds e) vs xs r
    | _, _ => r = none

/-- 意味: 条件の値から分かること。TRUE なら真、FALSE か NULL なら偽、エラーなら内側の「なし」。BOOL でない値と、許される結果が無いときは、外側の「なし」。 -/
def metBy : Option (Except Err Value) → Option (Option Bool)
  | some (.ok v) => if v.isBoolish = true then some (some (decide (v = some (.bool true)))) else none
  | some (.error _) => some none
  | none => none

/-- 意味: 条件 `e` の値を、条件として見たもの。 -/
def World.Test (M : Meaning) (m : Memory) (e : Expr) (b : Option (Option Bool)) : Prop := ∃ r, told (W.Eval M m e) r ∧ b = metBy r

/-- 意味: 条件 `e` が真なら `Y`、偽なら `N`、エラーなら失敗。 -/
def World.Choice (m : Memory) (e : Expr) (Y N : Memory → Outcome → Prop) : Outcome → Prop := W.During m fun m M => answered (W.Test M m e) fun b o => match b with
  | some true => Y m o
  | some false => N m o
  | none => o = .failed m

/-- 意味: DECLARE の、変数ごとの値かエラー。DEFAULT が無ければ NULL。変数ごとに、別の時刻に計算してもよい。`ms` は、変数ごとの、計算する時刻の状態。 -/
def World.Declared (ns : List String) (ms : List Memory) (type : Option Ty) (l : Core.Conv) (value : Option Expr) : Answer (List Value) :=
  All (fun (a : String × Memory) r => match value with
    | none => ∃ x, Stored (type.getD default) none x ∧ r = some x
    | some e => ∃ M, W.At a.2 M ∧ W.Given M a.2 (type.getD e.type) l e r) (ns.zip ms)

/-- 意味: DECLARE の後の状態。 -/
def Memory.declare (m : Memory) (t : Ty) (l : Core.Conv) (xs : List (String × Value)) : Memory :=
  { m with vars := (xs.map fun x => { name := x.1, type := t, limit := l, value := x.2 }).reverse ++ m.vars }

/-- 意味: FOR の行の並びでありうるものか、エラー。順序が決まっていない問い合わせでは、どの順の並びも許す。 -/
def World.Listed (M : Meaning) (m : Memory) (rows : Rows) : Answer (List (List Value)) := match rows with
  | .query q false => told (W.Query M m q)
  | .query q true => Answer.next (told (Scan.Ev (m.meaning M) (.mk (m.tables.tables (W.before m.tables M)) []) .empty q.scan)) fun l r =>
      r = (l.mapM (Asn.vals · (q.output.map (·.2.id)))).map .ok

/-- 意味: FOR の行の、項目の名前と型。 -/
def Rows.fields : Rows → List (String × Ty)
  | .query q _ => q.output.map fun c => (c.1, c.2.type)

/-- 意味: `ROLLBACK` の後の変数 `y` の値として許されるもの。いまの値か、トランザクションの始まりの値。 -/
def Undone (l : List Var) (x y : Var) : Prop := y.name = x.name ∧ y.type = x.type ∧ y.limit = x.limit ∧
  (y.value = x.value ∨ ∃ z ∈ l, z.name = x.name ∧ z.type = x.type ∧ y.value = z.value)

/-- 意味: `ROLLBACK` の終わり方。開いているトランザクションが無ければ、失敗。変数（呼び出した側のものも）、関数、既定の時間帯は、いまのものでも、始まりのものでもよい。テーブルは、一時テーブルも、始まりの中身に戻る（公式文書の一般の文と、観測による。research/googlesql-full/bigquery-d20/rollback-temporary-tables.md）。 -/
def RolledBack (m : Memory) (o : Outcome) : Prop := match m.saved with
  | none => o = .failed m
  | some s => ∃ vs cs fs z, Each (Undone s.vars) m.vars vs ∧ Each (Each (Undone s.vars)) m.callers cs ∧ (fs = m.funs ∨ fs = s.funs) ∧ (z = m.zone ∨ z = s.zone) ∧
      o = .on { m with tables := s.tables, vars := vs, callers := cs, funs := fs, zone := z, saved := none }

/-- 意味: 状態 `m` から、その時刻に、トランザクションが始まった状態。 -/
def Memory.begun (m : Memory) : Memory := { m with saved := some ⟨m.tables, m.vars ++ m.callers.flatten, m.funs, m.zone, m.now⟩ }

/-- 意味: `BEGIN TRANSACTION` の終わり方。開いているものがあれば、失敗。始まりの時刻は、これまでに始まった文より早くない。その時刻までに、期限によって消えてよい行のいくつかが消えていてもよい。 -/
def World.Started (m : Memory) (o : Outcome) : Prop := match m.saved with
  | some _ => o = .failed m
  | none => ∃ m', W.Ages m m' ∧ o = .on m'.begun

/-- 意味: 型を確かめ終わった値 `vs` を、変数 `ns` に 1 つずつ入れるときの、許される値の並びかエラー。制限は、当てはめても、当てはめなくてもよい。 -/
def Held (m : Memory) (ns : List String) (vs : List Value) : Answer (List Value) := match m.found ns with
  | some xs => All (fun (a : Var × Value) r => ∃ (b : Bool) (x : Except Err Value), Kept a.1.type (if b then a.1.limit else .keep) a.2 x ∧ r = some x) (xs.zip vs)
  | none => fun r => r = none

/-- 意味: 呼び出しの深さの上限。[PL] CALL: 50。 -/
def depthLimit : Nat := 50

/-- 意味: 外の処理が、契約が述べるテーブルと変数の内容を決めずに、失敗すること。 -/
def Spoilt (m : Memory) (ts ns : List String) (o : Outcome) : Prop :=
  ∃ (cs : List (Option (List (List Value)))) (t : Memory), Touched ns m t ∧ o = .failed { t with tables := ts.zip cs ++ m.tables }

/-- 意味: 外の処理が、`EXECUTE IMMEDIATE` の文字列 `e` を実行するものなら、その値があるか（NULL でないか）、エラー。CALL では、文字列は無く、いつも「ある」。 -/
def World.Worded (M : Meaning) (m : Memory) : Option Expr → Answer Bool
  | none => fun r => r = some (.ok true)
  | some e => Answer.next (told (W.Eval M m e)) fun v r => r = some (.ok v.isSome)

/-- 意味: 外の処理の終わり方。文字列の計算がエラーなら、失敗。文字列が NULL なら、`EXECUTE IMMEDIATE` と同じく、失敗するか、何も行わないか、INTO の変数が NULL になる（`World.Executes`）。どれになるかを、ページは書いていない。結果は、始まる前の内容から決まり、すべて一緒に書かれる。失敗したときは、契約が述べるテーブルと変数の内容を決めない。
開いているトランザクションの中では、失敗してもよい。`EXECUTE IMMEDIATE` は、深さの上限の 1 つ手前でも、失敗してもよい。 -/
def World.Outside (m : Memory) (name : String) (text : Option Expr) (args : List Expr) (ts ns : List String) (o : Outcome) : Prop := ((m.saved.isSome = true ∨ (text.isSome = true ∧ depthLimit ≤ m.depth + 1)) ∧ o = .failed m) ∨
  W.During m (fun m M => answered (W.Worded M m text) fun r o => match r with
  | .error _ => o = .failed m
  | .ok false => o = .failed m ∨ o = .on m ∨ answered (Held m ns (ns.map fun _ => none)) (Assigned m ns) o
  | .ok true => answered (All (fun e => told (W.Eval M m e)) args) (fun r o => match r with
    | .error _ => o = .failed m
    | .ok vs => answered (told (W.outside name vs (m.tables.tables (W.before m.tables M)))) (fun x o => match x with
      | .ok x => answered (Held m ns x.2) (fun r o => match r with
        | .ok vs => o = .on ({ m with tables := ts.zip x.1 ++ m.tables }.put (ns.zip vs))
        | .error _ => Spoilt m ts ns o) o
      | .error _ => Spoilt m ts ns o) o) o) o

/-! ## Procedures and computed texts -/

/-- 意味: 引数 1 つの、手続きの始まりの値かエラー。OUT は NULL。変数を渡した INOUT は、その変数の値を、引数の型にしたもの。OUT と INOUT に変数でない式を渡すことと、見えない変数を渡すことには、意味を
定めない。 -/
def World.Passes (M : Meaning) (m : Memory) (a : Param × Argument) : Answer Var := match a.2 with
  | .value e => if a.1.gives then fun r => r = none else
      let t := a.1.type.getD e.type
      Answer.next (W.Given M m t .keep e) fun v r => r = some (.ok { name := a.1.name, type := t, value := v })
  | .variable n => match m.var? n with
    | none => fun r => r = none
    | some y =>
      let t := a.1.type.getD y.type
      Answer.next (if a.1.reads then Converts M (sameType y.type t) y.type t .keep y.value else fun r => ∃ x, Stored t none x ∧ r = some x) fun v r =>
        r = some (.ok { name := a.1.name, type := t, value := v })

/-- 意味: 手続きが値を返す引数と、受け取る変数の名前。 -/
def givesBack (ps : List Param) (as : List Argument) : List (String × String) := (ps.zip as).filterMap fun a => match a.2 with
  | .variable n => if a.1.gives then some (a.1.name, n) else none
  | .value _ => none

/-- Observed on 2026-12-28 with invented names: `CALL p(a)` with an INT64 variable `a` for `OUT r STRING` fails before the first statement of the body ("... STRING cannot be coerced to variable type INT64 when
procedure exits"), and so does INOUT with a NULL variable.

意味: 値を返す引数のどれかで、引数の型と、受け取る変数の型が違うこと。 -/
def Unmatched (m : Memory) (as : List (Param × Argument)) : Prop := ∃ a ∈ as, a.1.gives = true ∧ ∃ n y, a.2 = .variable n ∧ m.var? n = some y ∧ sameType (a.1.type.getD y.type) y.type ≠ .same

/-- 意味: 呼び出した側 `m` から、変数が `vs` だけの所に入った状態。 -/
def Memory.enter (m : Memory) (vs : List Var) : Memory := { m with vars := vs, callers := m.vars :: m.callers }

/-- 意味: 手続きが状態 `t` で終わった後、呼び出した側 `m` に戻った状態。変数は呼び出した側のもの。手続きの中で作った一時的な関数は、`k` が真なら残り、偽なら終わる。既定の時間帯は、`z` が真なら手続きの
終わりのもの、偽なら呼び出したときのもの。 -/
def Memory.back (k z : Bool) (m t : Memory) : Memory :=
  { t with vars := t.callers.headD m.vars, callers := t.callers.tail, funs := if k then t.funs else m.funs, zone := if z then t.zone else m.zone, depth := m.depth }

/-- 意味: 状態 `t` の手続きの引数の終わりの値を、呼び出した側 `m` の変数に入れるときの、許される値の並びかエラー。受け取る変数の制限は、当てはめても、当てはめなくてもよい。 -/
def Outs (M : Meaning) (m t : Memory) (l : List (String × String)) : Answer (List Value) := match t.found (l.map (·.1)), m.found (l.map (·.2)) with
  | some xs, some ys => All (fun (a : Var × Var) r => ∃ b : Bool, Converts M (sameType a.1.type a.2.type) a.1.type a.2.type (if b then a.2.limit else .keep) a.1.value r) (xs.zip ys)
  | _, _ => fun r => r = none

/-- 意味: 状態 `t` に、`m` から始まった手続きの中で始まったトランザクションが、開いたままであること。 -/
def Unclosed (m t : Memory) : Prop := t.saved.isSome = true ∧ t.saved ≠ m.saved

/-- 意味: `m` から始まった手続きが状態 `t` で終わった後の状態。中で始まったトランザクションが開いていれば、開いたままでも、元に戻ってもよい。 -/
def Closes (m t t' : Memory) : Prop := t' = t ∨ (Unclosed m t ∧ RolledBack t (.on t'))

/-- 意味: 手続きの本体が `R` のように終わるときの、CALL の終わり方。

* 普通に終われば、値を返して続く。RETURN は、普通の終わりと同じでも、スクリプトの全体を終えてもよい
* 失敗すれば、値を返さずに失敗する
* 中で始まったトランザクションが開いていれば、CALL が失敗してもよい
* 既定の時間帯は、`own` が真なら、呼び出したときのものに戻っても、本体の終わりのものでもよい。偽なら、本体の終わりのもの -/
def World.Returns (own : Bool) (m : Memory) (l : List (String × String)) (R : Outcome → Prop) (o : Outcome) : Prop := ∃ k z, (own = true ∨ z = true) ∧
  ((∃ t t', (R (.on t) ∨ R (.returned t)) ∧ Closes m t t' ∧ W.During t' (fun t' M => answered (Outs M (m.back k z t') t' l) (Assigned (m.back k z t') (l.map (·.2)))) o) ∨
    (∃ t t', (R (.on t) ∨ R (.returned t)) ∧ Unclosed m t ∧ Closes m t t' ∧ o = .failed (m.back k z t')) ∨ (∃ t, R (.returned t) ∧ o = .returned (m.back k z t)) ∨
    (∃ t t', R (.failed t) ∧ Closes m t t' ∧ o = .failed (m.back k z t')) ∨ (∃ t, (R (.broke t) ∨ R (.again t)) ∧ o = .unknown) ∨ (R o ∧ o.open))

/-- A procedure the script did not make may be a stored one, so a CALL of it is `unknown` and not a failure, which a handler would turn into a success.

意味: CALL の終わり方。`below` は、本体のすること。深すぎる呼び出しは失敗する。一番外側を数えるかどうかは書かれていないので、上限の 1 つ手前では、どちらも許す。スクリプトが作っていない手続きの
することは、分からない。値を返す引数の型が変数の型と違えば、本体を実行せずに失敗してもよい。既定の時間帯は、呼び出した側のものでも、設定する前のものでもよい。 -/
def World.Calls (below : Code → Memory → Outcome → Prop) (m : Memory) (name : String) (args : List Argument) (o : Outcome) : Prop :=
  (depthLimit ≤ m.depth + 1 ∧ o = .failed m) ∨ (m.depth < depthLimit ∧ match m.procs.lookup name with
    | none => o = .unknown
    | some p => if p.params.length = args.length ∧ ((givesBack p.params args).map (·.2)).Nodup then
        (Unmatched m (p.params.zip args) ∧ o = .failed m) ∨ W.During m (fun m M => answered (All (W.Passes M m) (p.params.zip args)) fun r o => match r with
          | .ok vs => ∃ z, (z = m.zone ∨ z = none) ∧ W.Returns true m (givesBack p.params args) (below p.body { m.enter vs with zone := z, depth := m.depth + 1 }) o
          | .error _ => o = .failed m) o
      else o = .failed m)

/-- The name in the code is the one by which the answer for the text (`World.read`) reads the value: which `?` or `@name` that is belongs to the parse, like every other name. It begins with `@` or `?`, which is how
`Expr.coercion` knows a parameter.

意味: USING の値 `vs` を持つ、文字列から見える変数。名前は、文字列を読んだ文が、その値を読む名前。 -/
def usingVars (us : List (String × Expr)) (vs : List Value) : List Var :=
  (us.zip vs).map fun u => { name := u.1.1, type := u.1.2.type, value := u.2 }

/-- 意味: `EXECUTE IMMEDIATE` の、文字列と USING の値かエラー。文字列が NULL なら、内側の「なし」。 -/
def World.Text (M : Meaning) (m : Memory) (e : Expr) (us : List (String × Expr)) : Answer (Option String × List Var) :=
  Answer.next (All (fun (a : Expr) => Answer.next (told (W.Eval M m a)) fun v r => ∃ x, Stored a.type v x ∧ r = some x) (e :: us.map (·.2))) fun vs r => match vs with
    | none :: vs => r = some (.ok (none, usingVars us vs))
    | some (.str t) :: vs => r = some (.ok (some t, usingVars us vs))
    | _ => r = none

/-- 意味: INTO のある `EXECUTE IMMEDIATE` の問い合わせの、変数ごとの値かエラー。`f` は、文字列から見える状態。行が無ければ NULL、1 行ならその値、2 行以上はエラー。 -/
def World.Into (M : Meaning) (m f : Memory) (q : Stmt) (ns : List String) : Answer (List Value) := Answer.next (told (W.Query M f q)) fun rows r => match rows, m.found ns with
  | [], _ => Held m ns (ns.map fun _ => none) r
  | [vs], some xs => AllConvert M (q.output.map fun c => (c.2.type, sameType c.2.type)) vs xs r
  | [_], none => r = none
  | _ :: _ :: _, _ => r = some (.error .manyRows)

/-- 意味: `EXECUTE IMMEDIATE` の終わり方。文字列は、USING の値と一時テーブルだけを見て、変数を見ない。NULL では、失敗するか、何も行わない。文として読めない文字列は、失敗する。INTO があるのに問い合わせで
なければ、失敗する。 -/
def World.Executes (below : Code → Memory → Outcome → Prop) (m : Memory) (e : Expr) (ns : List String) (us : List (String × Expr)) (o : Outcome) : Prop :=
  (depthLimit ≤ m.depth + 1 ∧ o = .failed m) ∨ (¬ ns.Nodup ∧ o = .failed m) ∨ W.During m (fun m M => answered (W.Text M m e us) fun r o => match r with
    | .error _ => o = .failed m
    | .ok (none, _) => o = .failed m ∨ o = .on m ∨ answered (Held m ns (ns.map fun _ => none)) (Assigned m ns) o
    | .ok (some s, vs) => match W.read (m.enter vs) s with
      | .refused => o = .failed m
      | .unknown => o = .unknown
      | .query q => W.During m (fun m N => if ns.length = 0 then answered (told (W.Query N (m.enter vs) q)) fun r o => o = match r with
            | .ok _ => .on m
            | .error _ => .failed m
          else if ns.length = q.output.length then answered (W.Into N m (m.enter vs) q ns) (Assigned m ns)
          else fun o => o = .failed m) o
      | .other p => if ns.length = 0 then W.Returns false m [] (below p (m.enter vs)) o else o = .failed m) o

/-! ## Statements with other statements inside -/

/-- 意味: 値 `v` を持つ、型 `u` の変数について、変数の中の値で `K` を行うこと。変数に入れられなければ、失敗。 -/
def bound (u : Ty) (v : Value) (K : Value → Outcome → Prop) (m : Memory) (o : Outcome) : Prop := (∃ w, Stored u v (.ok w) ∧ K w o) ∨ ∃ e, Stored u v (.error e) ∧ o = .failed m

/-- 意味: `R` が普通に終われば `Q` を続ける。ほかの終わり方なら、そこで終わる。 -/
def andThen (R : Outcome → Prop) (Q : Memory → Outcome → Prop) (o : Outcome) : Prop := (∃ t, R (.on t) ∧ Q t o) ∨ (R o ∧ o.stops)

/-- 意味: 失敗したら `H` を続ける。失敗のほかは、そのまま。 -/
def caught (R : Outcome → Prop) (H : Memory → Outcome → Prop) (o : Outcome) : Prop := (∃ t, R (.failed t) ∧ H t o) ∨ (R o ∧ ∀ t, o ≠ .failed t)

/-- 意味: 繰り返しの 1 回が `R` のように終わるときの、続き。普通に終わるか CONTINUE なら `Q`。BREAK なら、繰り返しが普通に終わる。 -/
def turn (R : Outcome → Prop) (Q : Memory → Outcome → Prop) (o : Outcome) : Prop :=
  (∃ t, (R (.on t) ∨ R (.again t)) ∧ Q t o) ∨ (∃ t, R (.broke t) ∧ o = .on t) ∨ (R o ∧ o.escapes)

/-- 意味: `R` の終わり方の、状態を `f` で変えたもの。 -/
def after (f : Memory → Memory) (R : Outcome → Prop) (o : Outcome) : Prop := ∃ x, R x ∧ o = x.map f

/-- 意味: 行 `l` の 1 つずつについて、`R` を順に行うこと。 -/
def rounds (R : List Value → Memory → Outcome → Prop) : List (List Value) → Memory → Outcome → Prop
  | [], m, o => o = .on m
  | r :: rs, m, o => turn (R r m) (rounds R rs) o

/-- 意味: 変数 `x` が見える間だけ `R` を行うこと。 -/
def withVar (R : Memory → Outcome → Prop) (x : Var) (m : Memory) : Outcome → Prop := after (Memory.within m.vars.length) (R { m with vars := x :: m.vars })

/-- **What a script may do from the state `m`.** `below`: what is said of a further round of a loop, of the body of a procedure and of a computed text.

意味: スクリプトを状態 `m` から実行した終わり方として、許されるもの。 -/
def Code.Step (below : Code → Memory → Outcome → Prop) : Code → Memory → Outcome → Prop
  | .skip, m => fun o => o = .on m
  | .seq p q, m => andThen (Code.Step below p m) fun t => Code.Step below q t
  | .tables cs, m => fun o => (m.saved.isSome = true ∧ cs.any (fun c => c.barred != some false) = true ∧ o = .failed m) ∨
      (¬ (m.saved.isSome = true ∧ cs.any (fun c => c.barred == some true) = true) ∧ W.During m (fun m M => answered (W.Steps M m cs m.tables) fun r o => o = wrote m r) o)
  | .function n mode temp d, m => fun o =>
      if temp = false ∧ m.saved.isSome = true then o = .failed m
      else Made ((temp = false ∨ mode ≠ .new ∨ d.body.mentions ≠ [] ∨ ¬ d.body.Meets (.known m.funs)) ∧ W.refuses m (.function n d)) (if (m.funs.lookup n).isSome then some true else if temp then some false else none) mode m { m with funs := (n, d) :: m.funs } o
  | .declare ns t l v, m => fun o => if IsLimit l = false then o = .unknown else if ns.any (fun n => (m.var? n).isSome) = true ∨ ¬ ns.Nodup then o = .failed m else
      ∃ ms k, ms.length = ns.length ∧ W.Passing m ms k ∧ answered (W.Declared ns ms t l v) (fun r o => match r with
        | .ok vs => o = .on (k.declare ((t.or (v.map (·.type))).getD default) l (ns.zip vs))
        | .error _ => o = .failed k) o
  | .set n e, m => fun o => match m.var? n with
      | none => o = .failed m
      | some x => W.During m (fun m M => answered (W.Given M m x.type x.limit e) fun r => Assigned m [n] (r.map fun v => [v])) o
  | .fields ns e, m => fun o => if ns.Nodup then W.During m (fun m M => answered (W.Fields M m ns e) (Assigned m ns)) o else o = .failed m
  | .ifs c yes no, m => W.Choice m c (Code.Step below yes) (Code.Step below no)
  | .hold n e p, m => W.During m fun m M => answered (told (W.Eval M m e)) fun r o => match r with
      | .ok v => bound e.type v (fun w => withVar (fun t => Code.Step below p t) { name := n, type := e.type, value := w } m) m o
      | .error _ => o = .failed m
  | .raise _, m => fun o => o = .failed m
  | .block p, m => after (Memory.within m.vars.length) (Code.Step below p m)
  | .guarded p h, m => after (Memory.within m.vars.length) (caught (after (Memory.within m.vars.length) (Code.Step below p m)) fun t => Code.Step below h t)
  | .whilst c p, m => W.Choice m c (fun m => turn (after (Memory.within m.vars.length) (Code.Step below p m)) (below (.whilst c p))) fun m o => o = .on m
  | .repeats p c, m => fun o => turn (after (Memory.within m.vars.length) (Code.Step below p m)) (fun t => W.Choice t c (fun t o => o = .on t) (below (.repeats p c))) o ∨
      ∃ t, after (Memory.within m.vars.length) (Code.Step below p m) (.again t) ∧ below (.repeats p c) t o
  | .loop p, m => turn (after (Memory.within m.vars.length) (Code.Step below p m)) (below (.loop p))
  | .each n rows p, m => fun o => ((m.var? n).isSome = true ∧ o = .failed m) ∨ W.During m (fun m M => answered (W.Listed M m rows) fun r o => match r with
      | .ok l => rounds (fun vs t => bound (.struct rows.fields) (some (.struct vs))
          (fun w => withVar (fun u => Code.Step below p u) { name := n, type := .struct rows.fields, value := w } t) t) l m o
      | .error _ => o = .failed m) o
  | .leave, m => fun o => o = .broke m
  | .next, m => fun o => o = .again m
  | .return, m => fun o => o = .returned m
  | .procedure n mode ps p, m => fun o => if m.saved.isSome then o = .failed m
      else Made (W.refuses m (.procedure n ⟨ps, p⟩)) (if (m.procs.lookup n).isSome then some true else none) mode m { m with procs := (n, ⟨ps, p⟩) :: m.procs } o
  | .call n as, m => W.Calls below m n as
  | .execute e ns us, m => W.Executes below m e ns us
  | .outside n e as ts ns, m => W.Outside m n e as ts ns
  | .start, m => W.Started m
  | .commit, m => fun o => o = if m.saved.isSome then .on { m with saved := none } else .failed m
  | .rollback, m => RolledBack m
  | .alter n before as, m => fun o => ((m.saved.isSome = true ∨ W.refuses m (.altered n as)) ∧ o = .failed m) ∨
      W.During m (fun m M => answered (told (Altered (m.meaning M) (W.before m.tables M) n before as m.tables)) fun r o => o = wrote m r) o
  | .passed what name, m => fun o => ((m.saved.isSome = true ∨ W.refuses m (.passed what name)) ∧ o = .failed m) ∨ o = .on m
  | .zone e, m => W.During m fun m M => answered (told (W.Eval M m e)) fun r o => match r with
      | .ok v => (W.isZone v ∧ o = .on { m with zone := v }) ∨ (¬ W.isZone v ∧ o = .failed m)
      | .error _ => o = .failed m

/-- **The meaning of a script, followed `n` deep.**

意味: 繰り返しの回数と、呼び出しと、計算した文字列を、合わせて `n` 段まで追ったときの終わり方。その先は `going`。 -/
def Code.Run : Nat → Code → Memory → Outcome → Prop
  | 0 => Code.Step W fun _ _ o => o = .going
  | n + 1 => Code.Step W (Code.Run n)

/-! ## The end of a whole script -/

/-- 意味: スクリプト全体の結果。成功か失敗の、後のテーブル。`unknown` は、意味が結果を述べないこと。 -/
inductive Result where
  | ok (tables : State)
  | error (tables : State)
  | unknown

/-- 意味: スクリプトが終わったときの状態。開いたままのトランザクションは、元に戻る。 -/
def Memory.settled (m : Memory) : Memory := match m.saved with
  | some s => { m with tables := s.tables, saved := none }
  | none => m

/-- After the end the tables go on losing rows, so whoever reads them behind the script can find fewer.

意味: 一番外側での終わり方から、スクリプトの結果。RETURN は成功である。テーブルは、終わりより後のある時刻のもので、それまでに、期限によって消えてよい行のいくつかが消えていてよい。まだ終わっていなければ、結果は無い。 -/
def World.Leaves : Outcome → Result → Prop
  | .on m, r | .returned m, r => ∃ m', W.Ages m.settled m' ∧ r = .ok m'.tables
  | .failed m, r => ∃ m', W.Ages m.settled m' ∧ r = .error m'.tables
  | .broke _, r | .again _, r | .unknown, r => r = .unknown
  | .going, _ => False

/-- **A run that ends.**

意味: スクリプトが、状態 `m` から始めて、結果 `r` で終わりうること。 -/
def Code.Ends (p : Code) (m : Memory) (r : Result) : Prop := ∃ n o, p.Run W n m o ∧ W.Leaves o r

/-- For every depth there is a run that is still going there. That one single run goes on for ever is not said: the runs of different depths may be different ones.

意味: どの深さまで追っても、まだ終わっていない実行が許されること。 -/
def Code.Forever (p : Code) (m : Memory) : Prop := ∀ n, p.Run W n m .going

end Flowtract.GoogleSql.Tree.Reference
